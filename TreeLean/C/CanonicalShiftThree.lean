import TreeLean.C.CanonicalShiftPairs
import TreeLean.C.CanonicalShiftFour

/-! # Shift five at the three-label input

The third limit step leaves a descent below the square of the double-chain
ordinal. A bad prefix on two colours pays for coding its pairs.
-/
open Ordinal
namespace TreeLean.GapOne.Three
open OrdinaryDiagonal C C.FiniteLabel

private abbrev z2 : Tr := T.node 0 [z]
private abbrev z3 : Tr := T.node 0 [z2]
private abbrev o : Tr := T.leaf 1
private abbrev a : Tr := top [o,o]
private abbrev b : Tr := top [o,z,z]
private abbrev c : Tr := top [o,z3]
private def g (i : Fin 2) : Fin 3 := i.castSucc
private def body (u : T (Fin 2)) : Tr := .node 1 [T.map g u]
private def fill (u : T (Fin 2)) : Tr := top [z2,body u]
private def headList : List Tr := [initial,a,b,c]
private theorem absent (u : T (Fin 2)) : cnt 2 (T.map g u) = 0 :=
  cnt_map_avoid g 2 (fun i he => by have := congrArg Fin.val he; change i.val = 2 at this; omega) u

private theorem root_at_top {S D : List Tr} (hD : ∀ t ∈ D, cnt 2 t = 0)
    (he : T.Emb (top S) (top D)) :
    ∃ f : Fin S.length → Fin D.length, Function.Injective f ∧ ∀ i, T.Emb (S.get i) (D.get (f i)) := by
  cases he with
  | sub hm he =>
    have hc := cnt_mono 2 he
    rw [hD _ hm] at hc
    simp [cnt] at hc
  | root _ _ _ f hf he => exact ⟨f,hf,he⟩

private theorem pairs {w x y z : Tr} (hy : cnt 2 y = 0) (hz : cnt 2 z = 0)
    (h : T.Emb (top [w,x]) (top [y,z])) :
    (T.Emb w y ∧ T.Emb x z) ∨ (T.Emb w z ∧ T.Emb x y) := by
  obtain ⟨f,hf,hh⟩ := root_at_top (by simpa using And.intro hy hz) h
  have h0 := hh 0
  have h1 := hh 1
  have ne : f 0 ≠ f 1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (hf e)
  generalize hzero : f 0 = i at h0 ne
  generalize hone : f 1 = j at h1 ne
  fin_cases i <;> fin_cases j <;> simp_all

private theorem too_wide {y z : Tr} (hy : cnt 2 y = 0) (hz : cnt 2 z = 0) :
    ¬ T.Emb b (top [y,z]) := by
  intro h
  obtain ⟨f,hf,_⟩ := root_at_top (by simpa using And.intro hy hz) h
  have hc := Fintype.card_le_of_injective f hf
  simp at hc

private theorem head_bad : BadWL 1 headList := by
  constructor
  · intro i hi
    have hi4 : i < 4 := hi
    interval_cases i <;> norm_num [headList,T.size,T.sizeL]
  · intro i j hj hij
    have hj4 : j < 4 := hj
    have hi4 := hij.trans hj4
    interval_cases j <;> interval_cases i <;> intro he
    all_goals first
      | exact too_wide (by decide) (by decide) he
      | solve | have hc := cnt_mono 2 he; norm_num [headList,cnt,cntL] at hc
      | have hc := cnt_mono 1 he; norm_num [headList,cnt,cntL] at hc

private theorem wrap_reflect' {s t : T (Fin 2)} (he : T.Emb (body s) (body t)) : T.Emb s t := by
  apply (not_imp_not.mp (not_emb_map g (Function.invFun g)
    (Function.leftInverse_invFun (by intro i j h; exact Fin.ext (congrArg (fun x : Fin 3 => x.val) h)))))
  exact OrdinaryDiagonal.wrap_reflect 1 he

private theorem prefix_three :
    ∃ P : List Tr, 2000000 ≤ P.length ∧ BadWL 1 (initial :: P) ∧
      ∀ s ∈ P, ∃ cs, s = top cs ∧ 2 ≤ cs.length ∧ 1 ≤ cnt 1 s := by
  obtain ⟨xs,hxs,hlen⟩ := TREE3_gt_graham
  have hlo : 2000001 ≤ TreeLean.a 2 3 := by norm_num [TreeLean.a,arrow]
  have hh := a_level_mono (k := 2) (k' := grahamSeq 63) (w := 3)
    ((by decide : 2 ≤ 4).trans (four_le_grahamSeq 63)) (by decide)
  change _ ≤ graham at hh
  have hlen' := (hlo.trans hh).trans_lt hlen
  let m := xs.length-1
  obtain ⟨us,hu,hus⟩ := (C.treege_succ_iff 2 m).1 ⟨xs,hxs,by dsimp [m]; omega⟩
  have hfill (t : T (Fin 2)) : cnt 2 (body t) = 0 := by simp [body,cnt,cntL,absent]
  have cross (s) (hs : s ∈ headList) (u) : ¬ T.Emb s (fill u) := by
    simp only [headList,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · intro h; have hc := cnt_mono 2 h; simp [fill,cnt,cntL,body,absent] at hc
    · intro h; rcases pairs (by decide) (hfill u) h with ⟨h,_⟩ | ⟨_,h⟩ <;>
        have hc := cnt_mono 1 h <;> norm_num [cnt,cntL] at hc
    · exact too_wide (by decide) (hfill u)
    · intro h; rcases pairs (by decide) (hfill u) h with ⟨h,_⟩ | ⟨_,h⟩
      · have hc := cnt_mono 1 h; norm_num [cnt,cntL] at hc
      · have hc := cnt_mono 0 h; norm_num [cnt,cntL] at hc
  have hbody : BadWL (1+headList.length) (us.map fill) := by
    constructor
    · intro i hi
      have h := hu.size_le i (by simpa using hi)
      simp only [List.getElem_map,fill,body,T.size,T.sizeL,size_map]
      change _ ≤ i+1+5; omega
    · intro i j hj hij he
      simp only [List.getElem_map] at he
      rcases pairs (by decide) (hfill _) he with ⟨_,h⟩ | ⟨_,h⟩
      · exact hu.no_emb i j (by simpa using hj) hij (wrap_reflect' h)
      · have hc := cnt_mono 1 h; simp [body,cnt,cntL] at hc
  refine ⟨[a,b,c]++us.map fill,?_,append_badWL head_bad hbody ?_,?_⟩
  · simp [m] at hus ⊢; omega
  · intro s hs t ht
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht; exact cross _ hs _
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> exact ⟨_,rfl,by decide,by decide⟩
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      exact ⟨_,rfl,by simp,by simp [fill,body,cnt,cntL]⟩

private abbrev Q := ph 2 (th 2).succ
private theorem lt_cap_Q : Q.repr < (cap 2 0).repr := by
  rw [repr_ph]
  apply phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp)
  change (VT.add _ VT.one).repr < _
  rw [repr_add,repr_one1]
  apply succ_lt_fix (cap_fix ..)
  rw [repr_th]
  exact phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp) (cap_pos ..)

private theorem small_lt_q {u : VT} (hu : NF u) (hb : u.repr < (cap 2 0).repr) (hw : ts u < 18) :
    u.repr < q.repr := (double_chain_window 1 u hu hb (by omega)).resolve_right (by omega)

private theorem window_Q {s : VT} (hs : NF s) (hb : s.repr < Q.repr) (hw : ts s ≤ 30) :
    s.repr < q.repr*2 := by
  have fixq : ω^q.repr = q.repr := by rw [repr_ph]; exact levelBase_eps 1 _
  have posq := (opow_pos _ omega0_pos).trans_eq fixq
  have hcap := hb.trans lt_cap_Q
  have high l A g (hn : NF (.phi l A g)) (hc : (VT.phi l A g).repr < Q.repr)
      (hw : ts (.phi l A g) ≤ 30) (hhi : q.repr ≤ (VT.phi l A g).repr) : VT.phi l A g = q := by
    obtain ⟨ha,hg,hgt,hhead⟩ := (NF_phi_iff ..).1 hn
    have hcap := hc.trans lt_cap_Q
    have hl := ((levOK_phi_iff 2 l A g).1 (levOK_of_repr_lt 2 _ hn (hcap.trans (cap_lt_level ..)))).1
    rcases hl.lt_or_eq with hl | rfl
    · apply False.elim (hhi.not_gt ?_)
      rw [ts_phi] at hw
      have hbase : 2*(1+l+(A.map ts).sum+ts g) ≤
          (A.length+2)*(1+l+(A.map ts).sum+ts g) := Nat.mul_le_mul_right _ (by omega)
      apply repr_lt_cross hl
      · intro a hm
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) hm)
        exact small_lt_q (ha a hm).1 ((ha a hm).2.trans hcap) (by omega)
      · exact small_lt_q hg (hgt.trans hcap) (by omega)
    · cases A with
      | cons a A => exact False.elim (hcap.not_ge (first_cap_le_phi _ (NF_repr_pos
          (ha a (by simp)).1 (by simpa using hhead)) _ _))
      | nil =>
        change (ph 2 g).repr < _ at hc
        rw [repr_ph,repr_ph,VT.succ,repr_add,repr_one1] at hc
        change (ph 2 (th 2)).repr ≤ (ph 2 g).repr at hhi
        rw [repr_ph 2 (th 2),repr_ph 2 g] at hhi
        have eq : g.repr = (th 2).repr := le_antisymm
          (Order.lt_add_one_iff.1 ((nf_levelBase 2).1.strictMono.lt_iff_lt.1 hc))
          ((nf_levelBase 2).1.strictMono.le_iff_le.1 hhi)
        rw [NF_unique hg (NF_th _) eq]
  rw [Ordinal.mul_two]
  by_cases h : s.repr < q.repr
  · exact h.trans_le (le_add_right le_rfl)
  obtain ⟨r,hr,he,hsz⟩ := principal_window fixq posq high s hs hb hw (le_of_not_gt h)
  have hnq : ts q = 18 := by norm_num [q,w0,th,ph,ts_phi,ts]
  rw [he]
  apply (add_lt_add_iff_left _).2
  exact small_lt_q hr ((le_add_left le_rfl).trans_lt (he ▸ hcap)) (by omega)

private theorem below_square : ∃ s, NF s ∧ ts s ≤ 30 ∧ (Mt s).repr*2 ≤ q.repr*q.repr ∧
    fghS canFS (levelIndex 3) 8 = fghS canFS s 8 := by
  have hp : 0 < Q.repr := by rw [repr_ph]; exact lb_pos _ _
  obtain ⟨hs,hw,hb,_⟩ := canFS_spec hp 8
  let s := canFS Q 8
  have hwQ : ts Q = 22 := by norm_num [Q,th,ph,VT.succ,ts_add,ts_one,ts_phi,ts]
  have h30 : ts s ≤ 30 := by dsimp [s]; omega
  refine ⟨s,hs,h30,?_,small_shift_five_values.2.trans (fghS_lim canFS rfl rfl 8 hb)⟩
  have h := window_Q hs hb h30
  have fixq : ω^q.repr = q.repr := by rw [repr_ph]; exact levelBase_eps 1 _
  have hω : ω ≤ q.repr := (left_le_opow _ ((opow_pos _ omega0_pos).trans_eq fixq)).trans_eq fixq
  have hLt : 3+s.repr < q.repr*2 := by
    by_cases hsmall : s.repr < ω
    · apply lt_of_lt_of_le _ (hω.trans (by rw [Ordinal.mul_two]; exact le_add_right le_rfl))
      exact isPrincipal_add_omega0 (by norm_num) hsmall
    · rwa [three_add_inf hsmall]
  have hle : ω^(3+s.repr) * 2 ≤ ω^(q.repr*2) := by
    calc
      _ ≤ ω^(3+s.repr) * ω := mul_le_mul_right (natCast_lt_omega0 2).le _
      _ = ω^(3+s.repr+1) := (opow_add_one ..).symm
      _ ≤ _ := by gcongr <;> first | exact omega0_pos | exact Order.add_one_le_iff.2 hLt
  rw [Ordinal.mul_two q.repr,opow_add ω q.repr q.repr,fixq] at hle
  rwa [repr_Mt]
theorem same_chain_three {d : ℕ} (hd : d ≤ 5) :
    SecondBranch 4 (fghS canFS (levelIndex 3) (3+d)) SameChain := by
  obtain ⟨s,hs,hw,hsq,he⟩ := below_square
  let X := ρ7 (ts s) + 8/8
  have hX : X+7 ≤ 2000000 := by have := log_lin (ts s); dsimp [X,ρ7]; omega
  have hf := hardy7 canFS admissible_canFS s hs 8 X le_rfl
  obtain ⟨⟨l,hl,hb,hlen⟩,_⟩ := Gc_eq_max 7 X ((Mt s).repr*2)
  obtain ⟨P,hP,hinit,hshape⟩ := prefix_three
  obtain ⟨tail,hbad,ht⟩ := pair_descent P hP hinit hshape hX hl (fun u hu => (hb u hu).trans_le hsq)
  let f := (0 : Fin 4).succAbove
  refine ⟨0,T.node (f 2) [T.leaf (f 2)],tail.map (T.map f),⟨_,rfl⟩,?_,?_⟩
  · simpa only [initial,top,T.leaf,List.map_cons,List.map_nil,T.map_node,f] using (C.bad_leaf_lift_iff (0 : Fin 4) _).2 hbad
  · rw [List.length_map]
    have hm := canonical_input_mono (levelIndex 3) (levelIndex_nf _) (by omega : 2 ≤ 3+d) (by omega : 3+d ≤ 8)
    exact hm.trans (he ▸ hf.trans (hlen ▸ ht))

end TreeLean.GapOne.Three

namespace TreeLean.GapOne
open OrdinaryDiagonal

theorem same_chain_of_three_le {n d : ℕ} (hn : 3 ≤ n) (hd : d ≤ 5) :
    SecondBranch (n+1) (fghS canFS (levelIndex n) (n+d)) SameChain := by
  rcases hn.eq_or_lt with rfl | h
  · exact Three.same_chain_three hd
  · exact same_chain_of_four_le h hd

theorem coveringShift_eq_six_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    coveringShift n (by omega) = 6 := by
  apply (coveringShift_eq_six_iff (by omega)).2
  have h := (treeNumber_second_branches _ _).2 (.inr (.inl
    (same_chain_of_three_le hn (d := 5) le_rfl)))
  omega

/-- The least positive label count from which the covering shift stays six. -/
noncomputable def sixThreshold : ℕ := by
  classical
  exact Nat.find (p := fun N => ∃ hp : 1 ≤ N, ∀ n (h : N ≤ n), coveringShift n (hp.trans h) = 6)
    ⟨3, by decide, fun _ hn => coveringShift_eq_six_of_three_le hn⟩

/-- The least threshold exists, and lies between two and three. -/
theorem sixThreshold_spec :
    IsLeast {N : ℕ | ∃ hp : 1 ≤ N, ∀ n (h : N ≤ n), coveringShift n (hp.trans h) = 6}
      sixThreshold ∧ 2 ≤ sixThreshold ∧ sixThreshold ≤ 3 := by
  classical
  let P := fun N => ∃ hp : 1 ≤ N, ∀ n (h : N ≤ n), coveringShift n (hp.trans h) = 6
  have h3 : P 3 := ⟨by decide, fun _ hn => coveringShift_eq_six_of_three_le hn⟩
  have ex : ∃ N, P N := ⟨3,h3⟩
  have hleast : IsLeast {N | P N} sixThreshold :=
    ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩
  refine ⟨hleast, ?_, hleast.2 h3⟩
  by_contra! h
  obtain ⟨hp,hs⟩ := hleast.1
  have h1 := hs 1 (by omega)
  rw [coveringShift_one] at h1
  omega

/-- The last numerical choice for the least threshold. -/
theorem sixThreshold_last_comparison :
    sixThreshold = if (fghS canFS (ph 1 (th 1).succ))^[7] 7 < treeNumber 3 then 2 else 3 := by
  obtain ⟨least,hl,hu⟩ := sixThreshold_spec
  have test : coveringShift 2 (by decide) = 6 ↔
      (fghS canFS (ph 1 (th 1).succ))^[7] 7 < treeNumber 3 := by
    simpa only [Nat.reduceAdd, small_shift_five_values.1] using
      (coveringShift_eq_six_iff (n := 2) (by decide))
  split
  · rename_i h
    apply le_antisymm _ hl
    apply least.2
    refine ⟨by decide, fun n hn => ?_⟩
    rcases hn.eq_or_lt with rfl | hn
    · exact test.2 h
    · exact coveringShift_eq_six_of_three_le hn
  · rename_i h
    obtain ⟨hp,hs⟩ := least.1
    have hgt : ¬ sixThreshold ≤ 2 := fun he => h (test.1 (hs 2 he))
    omega

end TreeLean.GapOne
