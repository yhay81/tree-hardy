import TreeLean.C.CanonicalShiftSix

/-! # Small label counts for the canonical shift

A fork with the highest label at its root can carry an entire ordinary bad
sequence on three lower labels. This supplies the numerical offset for the
descent while the two-vertex monochromatic chain stays forbidden.
-/

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C.FiniteLabel

/-- At the minimum norm of a new level, only its initial term reaches the level. -/
theorem level_at_min {J : ℕ} {g : VT} (hg : NF g) (hs : ts g ≤ 2*(J+2)) :
    g.repr ≤ levelBase (J+1) 0 := by
  by_cases h : g.repr < levelBase (J+1) 0
  · exact h.le
  obtain ⟨d,u,r,hu,hr,_,_,he,hw⟩ := level_window J g hg (le_of_not_gt h) (by omega)
  have hd : d = 0 := by omega
  have zero {v : VT} (hv : NF v) (hn : ts v = 0) : v = VT.zero := by
    by_contra! h; have := two_le_ts hv h; omega
  simpa only [hd, Nat.add_zero, zero hu (by omega), zero hr (by omega), repr_zero, add_zero] using he.le

/-- At most one spare norm unit above the cost of the double top chain allows
the chain itself; every strictly larger normal form is too expensive. -/
theorem double_chain_window (J : ℕ) :
    ∀ t : VT, NF t → t.repr < (cap (J+1) 0).repr → ts t ≤ 6*(J+2)+1 →
      t.repr < (w0 (J+1)).repr ∨ (t = w0 (J+1) ∧ 6*(J+2) ≤ ts t) := by
  let K := J+1
  have hfix : ω ^ (w0 K).repr = (w0 K).repr := by rw [repr_ph]; exact levelBase_eps J _
  intro t
  induction t using VT.ind with
  | hz => intro _ _ _; left; rw [repr_zero,repr_ph]; exact lb_pos _ _
  | ha p r ihp ihr =>
    intro ht hc hs
    obtain ⟨_,hp,hr,hr0,_⟩ := (NF_add_iff ..).1 ht
    have hpn : p ≠ VT.zero := by have := ((NF_add_iff ..).1 ht).1; rintro rfl; cases this
    have hps := two_le_ts hp hpn
    have hrs := two_le_ts hr hr0
    rw [ts_add] at hs
    rw [repr_add] at hc
    have ha := ihp hp ((le_add_right le_rfl).trans_lt hc) (by omega)
    have hb := ihr hr ((le_add_left le_rfl).trans_lt hc) (by omega)
    rcases ha with ha | ⟨_, h⟩ <;> try omega
    rcases hb with hb | ⟨_, h⟩ <;> try omega
    left
    rw [repr_add]
    change p.repr + r.repr < (w0 K).repr
    change p.repr < (w0 K).repr at ha
    change r.repr < (w0 K).repr at hb
    rw [← hfix] at ha hb ⊢
    exact isPrincipal_add_omega0_opow _ ha hb
  | hp L A g ihA ihg =>
    intro ht hc hs
    obtain ⟨ha,hg,hgv,hhead⟩ := (NF_phi_iff ..).1 ht
    have hL := ((levOK_phi_iff (J+1) L A g).1
      (levOK_of_repr_lt (J+1) _ ht (hc.trans (cap_lt_level ..)))).1
    rw [ts_phi] at hs
    have hbase : 2*(1+L+(A.map ts).sum+ts g) ≤
        (A.length+2)*(1+L+(A.map ts).sum+ts g) := Nat.mul_le_mul_right _ (by omega)
    rcases hL.lt_or_eq with hl | rfl
    · left
      apply repr_lt_cross hl
      · intro a h
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) h)
        rcases ihA a h (ha a h).1 ((ha a h).2.trans hc) (by omega) with h | ⟨_,h⟩
        · exact h
        · omega
      · rcases ihg hg (hgv.trans hc) (by omega) with h | ⟨_,h⟩
        · exact h
        · omega
    · cases A with
      | cons a A =>
        have ha0 := NF_repr_pos (ha a (by simp)).1 (fun hz => hhead (by simp [hz]))
        exact False.elim (hc.not_ge (first_cap_le_phi _ ha0 _ _))
      | nil =>
        simp only [List.length_nil,List.map_nil,List.sum_nil] at hs
        have h := level_at_min (J := J) hg (by omega)
        rcases h.lt_or_eq with h | h
        · left; rw [repr_ph,repr_ph,repr_th]; exact lb_lt h
        · have he := NF_unique hg (NF_th (J+1)) (h.trans (repr_th _).symm)
          subst g
          right
          refine ⟨rfl, ?_⟩
          simp only [ts_phi, List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add]
          rw [show ts VT.zero = 0 by rw [ts]]; omega

private theorem reduce_below_double_chain {K x : ℕ} (hK : 4 ≤ K) (hx : x ≤ K+6) :
    ∃ t, NF t ∧ t.repr < (w0 K).repr ∧ ts t ≤ 7*K+20 ∧
      fghS canFS (levelIndex (K+1)) x = fghS canFS t x := by
  obtain ⟨J,rfl⟩ : ∃ J, K = J+1 := ⟨K-1, by omega⟩
  obtain ⟨s,hs,hc,hw,he⟩ := reduce_below_first_cap (J+1) x hx
  rcases double_chain_window J s hs hc (by omega) with h | ⟨rfl,_⟩
  · exact ⟨_,hs,h,by omega,he⟩
  have hp : 0 < (w0 (J+1)).repr := by rw [repr_ph]; exact lb_pos _ _
  obtain ⟨hu,hn,hlt,_⟩ := canFS_spec hp x
  exact ⟨_,hu,hlt,by omega,he.trans (fghS_lim canFS rfl rfl x hlt)⟩

def fork {L : Type} (a b : L) (t : T L) := T.node a [T.leaf b, t]

private theorem eq_leaf_of_emb {L : Type} {s : T L} {b : L} (h : T.Emb s (T.leaf b)) :
    s = T.leaf b := by
  cases h with
  | sub hm _ => simp at hm
  | root _ ss _ f _ _ =>
    cases ss with
    | nil => rfl
    | cons t ts => exact Fin.elim0 (f 0)

private theorem fork_reflect {L : Type} [DecidableEq L] {a b : L} (hab : a ≠ b)
    {s t : T L} (ht : cnt a t = 0) (he : T.Emb (fork a b s) (fork a b t)) : T.Emb s t := by
  cases he with
  | sub hm h =>
    have hcnt := cnt_mono a h
    rcases List.mem_cons.1 hm with rfl | hm
    · simp [fork, T.leaf,cnt,cntL, Ne.symm hab] at hcnt
    · obtain rfl := List.mem_singleton.1 hm
      simp [fork,cnt,cntL,ht] at hcnt
  | root _ _ _ f hf hh =>
    have h0 := hh 0
    have h1 := hh 1
    by_cases h : f 1 = 1
    · simpa [h] using h1
    · have he0 : f 1 = 0 := by
        generalize hf1 : f 1 = j at *
        fin_cases j <;> simp_all
      have he1 : f 0 = 1 := by
        have hn : f 0 ≠ 0 := fun e => (by decide : (0 : Fin 2) ≠ 1) (hf (e.trans he0.symm))
        generalize hf0 : f 0 = j at *
        fin_cases j <;> simp_all
      have hs := eq_leaf_of_emb (show T.Emb s (T.leaf b) by simpa [he0] using h1)
      simpa [hs,he1] using h0

private theorem pair_value {a b : Ordinal.{0}} {K : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (cap K 0).repr ≤ phiVal (levelBase K) [a,b] := by
  have pair {u v : Ordinal.{0}} (hu : 1 ≤ u) (hv : 1 ≤ v) (h : u ≥ v) :
      (cap K 0).repr ≤ phiVal (levelBase K) [u,v] := by
    rw [phiVal,sortDesc_eq_of_pairwise (by simpa using h : [u,v].Pairwise (· ≥ ·)), cap_repr]
    exact Phi_mono (nf_levelBase K) (.cons hv .nil) zero_le
  rcases le_total b a with h | h
  · exact pair ha hb h
  · rw [phiVal,sortDesc_congr (List.Perm.swap b a [])]
    exact pair hb ha h

theorem high_leaf_val (K : ℕ) {a : Fin (K+1)} (ha : a.val ≠ 0) :
    1 ≤ v2 K (T.leaf a) := by
  rw [T.leaf,v2_node,S_step2_pos ha]
  simp only [List.map_nil,phiVal_nil]
  exact Order.one_le_iff_pos.2 (lb_pos _ _)

theorem fork_high {K : ℕ} {a b : Fin (K+1)} (ha : a.val = K) (hK : 0 < K)
    (hb : b.val ≠ 0) {t : T (Fin (K+1))} (ht : 1 ≤ v2 K t) :
    (cap K 0).repr ≤ v2 K (fork a b t) := by
  rw [fork,v2_node,S_step2_pos (by omega : a.val ≠ 0),map_S_X2,ha]
  exact pair_value (high_leaf_val K hb) ht

/-- The opening chain has its ordinary Veblen value; a fork with two
positive children lies strictly above it. -/
theorem chain_below_fork {K : ℕ} (hK : 0 < K) :
    wv (w0 K) < (cap K 0).repr := by
  have h := v2_cc_w0 K hK
  rw [← h]
  change v2 K (T.node (lab1 K K) [T.leaf (lab1 K K)]) < _
  have hk := lab1_val K (le_refl K)
  have unary (cs : List (T (Fin (K+1)))) : v2 K (T.node (lab1 K K) cs) =
      phiVal (levelBase K) (cs.map (v2 K)) := by
    rw [v2_node, hk, S_step2_pos hK.ne', map_S_X2]
  simp only [T.leaf,unary,List.map_cons,List.map_nil,phiVal_single,phiVal_nil]
  apply phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp)
  exact phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp) (cap_pos K 0)

private theorem positive_nonleaf {K : ℕ} (b : Fin (K+1)) (c : T (Fin (K+1))) (cs : List (T (Fin (K+1)))) :
    1 ≤ v2 K (T.node b (c::cs)) := by
  by_cases h : b.val = 0
  · rw [v2_node,h]
    by_cases hsize : ((c::cs).map (X2 K)).length ≤ 2
    · exact Order.one_le_iff_pos.2 (zero_le.trans_lt ((S_step2_small hsize).1 (X2 K c) (by simp)))
    · rw [S_step2_big (by omega)]
      apply le_trans _ (le_max_left _ _)
      exact Order.one_le_iff_pos.2 (Order.lt_add_one_iff.2 zero_le)
  · exact (high_leaf_val K h).trans (v2_mono K (T.emb_leaf_root b _))

/-- Before the last tree, its root colour cannot appear as a singleton. -/
theorem long_prefix_omitting_leaf {K : ℕ} (hK : 3 ≤ K) :
    ∃ c : Fin K, ∃ xs : List (T (Fin K)), Bad xs ∧ 2000000+64*K ≤ xs.length ∧ T.leaf c ∉ xs := by
  have reach : ∃ m, TREEge K m ∧ 2000000+64*K < m := by
    induction K, hK using Nat.le_induction with
    | base =>
      obtain ⟨zs,hzs,hlen⟩ := TREE3_gt_graham
      have hlo : 2000000+64*3 ≤ TreeLean.a 2 3 := by norm_num [TreeLean.a,arrow]
      have hh := a_level_mono (k := 2) (k' := grahamSeq 63) (w := 3)
        ((by decide : 2 ≤ 4).trans (four_le_grahamSeq 63)) (by decide)
      exact ⟨zs.length,⟨zs,hzs,rfl⟩,(hlo.trans hh).trans_lt hlen⟩
    | succ k hk ih =>
      obtain ⟨m,hm,large⟩ := ih
      obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
      exact ⟨_,double_length hm,by omega⟩
  obtain ⟨m,⟨zs,hzs,rfl⟩,hlen'⟩ := reach
  let i := zs.length-1
  have hi : i < zs.length := by dsimp [i]; omega
  obtain ⟨c,cs,he⟩ : ∃ c cs, zs[i] = .node c cs := by cases zs[i] with | node c cs => exact ⟨_,_,rfl⟩
  refine ⟨c,zs.take i,⟨?_,?_⟩,?_,?_⟩
  · intro j hj; rw [List.getElem_take]; exact hzs.size_le _ _
  · intro j k hk hjk; rw [List.getElem_take,List.getElem_take]; exact hzs.no_emb _ _ _ hjk
  · simp [i]; omega
  · intro hm
    obtain ⟨j,hj,hv⟩ := List.getElem_of_mem hm
    rw [List.getElem_take] at hv
    have hj' : j < i := by simp at hj; omega
    apply hzs.no_emb j i hi hj'
    rw [he,hv]; exact T.emb_leaf_root _ _

/-- A long prefix with exactly one top-colour vertex per fork. The body of
each fork is copied from an attained three-colour bad sequence. -/
theorem fork_prefix_linear {K : ℕ} (hK : 3 ≤ K) :
    ∃ P : List (T (Fin (K+1))), 2000000+64*K ≤ P.length ∧
      BadWL 1 (cc K (w0 K) :: P) ∧ ∀ t ∈ P, (cap K 0).repr ≤ v2 K t ∧
        ∃ u, t = fork (lab1 K K) (lab1 K 2) u := by
  obtain ⟨c,xs,hxs,hlen,hmiss⟩ := long_prefix_omitting_leaf hK
  letI : NeZero K := ⟨by omega⟩
  let a := lab1 K K
  let b := lab1 K 2
  let perm := Equiv.swap c (0 : Fin K)
  let g (i : Fin K) : Fin (K+1) := ⟨(perm i).val, by have := (perm i).isLt; omega⟩
  have ha : a.val = K := lab1_val K le_rfl
  have hb : b.val = 2 := lab1_val K (by omega)
  have hab : a ≠ b := by intro he; have := congrArg Fin.val he; omega
  have hg (i : Fin K) : g i ≠ a := by intro he; have := congrArg Fin.val he; change (perm i).val = a.val at this; have := (perm i).isLt; omega
  have hinj : Function.Injective g := by
    intro i j e; exact perm.injective (Fin.ext (congrArg (fun i : Fin (K+1) => i.val) e))
  let pack := fun t => fork a b (T.map g t)
  let P := xs.map pack
  have absent (t : T (Fin K)) := cnt_map_avoid g a hg t
  have hP : BadWL 2 P := by
    constructor
    · intro i hi
      have hs := hxs.size_le i (by simpa [P] using hi)
      simp only [P,pack,List.getElem_map,fork,T.leaf,T.size,T.sizeL,size_map]; omega
    · intro i j hj hij he
      have hj' : j < xs.length := by simpa [P] using hj
      simp only [P,List.getElem_map] at he
      have hh := fork_reflect hab (absent xs[j]) (show T.Emb (pack xs[i]) (pack xs[j]) from he)
      exact not_emb_map g (Function.invFun g) (Function.leftInverse_invFun hinj) (hxs.no_emb i j hj' hij) hh
  have hstart : BadWL 1 [cc K (w0 K)] := by
    constructor
    · rintro (_ | i) hi
      · exact (size_cc_w0 K).le
      · simp at hi
    · intro i j hj hij; simp at hj; omega
  refine ⟨P, ?_, ?_, ?_⟩
  · simpa [P] using hlen
  · apply append_badWL (xs := [cc K (w0 K)]) hstart hP
    intro s hs t ht he
    obtain rfl := List.mem_singleton.1 hs
    obtain ⟨u,_,rfl⟩ := List.mem_map.1 ht
    have hc := cnt_mono a he
    change cnt a (T.node a [T.leaf a]) ≤ cnt a (fork a b (T.map g u)) at hc
    simp [fork, T.leaf,cnt,cntL, Ne.symm hab, absent] at hc
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ht
    refine ⟨?_,T.map g u,rfl⟩
    apply fork_high ha (by omega) (by omega : b.val ≠ 0)
    obtain ⟨z,cs⟩ := u
    cases cs with
    | nil =>
      apply high_leaf_val
      intro hz
      have hzc : z = c := perm.injective (by
        have hh : perm z = 0 := Fin.ext hz
        simpa [perm] using hh)
      subst z; exact hmiss hu
    | cons v vs =>
      rw [T.map_node,List.map_cons]
      exact positive_nonleaf _ _ _

theorem fork_prefix {K : ℕ} (hK : 3 ≤ K) :
    ∃ P : List (T (Fin (K+1))), 2000000 ≤ P.length ∧
      BadWL 1 (cc K (w0 K) :: P) ∧ ∀ t ∈ P, (cap K 0).repr ≤ v2 K t ∧
        ∃ u, t = fork (lab1 K K) (lab1 K 2) u := by
  obtain ⟨P,h,bad,high⟩ := fork_prefix_linear hK
  exact ⟨P,by omega,bad,high⟩

theorem fork_descent_linear {K X : ℕ} (hK : 3 ≤ K) (hX : X ≤ 2000000+64*K) {l : List VT}
    (hl : CtrlDescC 7 X l) (hb : ∀ u ∈ l, u.repr < (w0 K).repr) :
    ∃ tail, BadWL 1 (cc K (w0 K) :: tail) ∧ l.length ≤ tail.length := by
  obtain ⟨P, hlen, hp, hv⟩ := fork_prefix_linear (by omega : 3 ≤ K)
  have hlevel : (w0 K).repr < levelBase (K+1) 0 := by
    rw [repr_ph, repr_th]; exact lb_cross (by omega) (lb_cross (by omega) (lb_pos _ _))
  let ys := l.map (E2 K)
  have hn (u) (hu : u ∈ l) : NF u := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hu; exact (hl.1 i hi).1
  have low (u) (hu : u ∈ l) : v2 K (E2 K u) < wv (w0 K) := by
    rw [v2_E2 K u (hn u hu) (levOK_of_repr_lt K _ (hn u hu) ((hb u hu).trans hlevel))]
    exact wv_strictMono_NF (hn u hu) (NF_w0 K) (hb u hu)
  have hy : BadWL (1+(cc K (w0 K) :: P).length) ys := by
    constructor
    · intro i hi
      have hi' : i < l.length := by simpa [ys] using hi
      have h1 := size_E2_le K l[i]
      have h2 := (hl.1 i hi').2
      have h3 := Nat.div_le_self i 7
      simp only [ys,List.getElem_map,List.length_cons]; omega
    · intro i j hj hij he
      have hj' : j < l.length := by simpa [ys] using hj
      have hi := hij.trans hj'
      simp only [ys,List.getElem_map] at he
      have h := E2_reflect K (hl.1 i hi).1 (hl.1 j hj').1
        ((hb _ (List.getElem_mem hi)).trans hlevel) ((hb _ (List.getElem_mem hj')).trans hlevel) he
      exact (hl.2 i j hij hj').not_ge h
  refine ⟨P ++ ys, append_badWL hp hy ?_, by simp [ys]⟩
  intro s hs y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.1 hy
  apply not_emb_of_v2_lt
  rcases List.mem_cons.1 hs with rfl | hs
  · rw [v2_cc_w0 K (by omega)]; exact low _ hu
  · exact (low _ hu).trans ((chain_below_fork (by omega)).trans_le (hv s hs).1)

theorem fork_descent {K X : ℕ} (hK : 3 ≤ K) (hX : X ≤ 2000000) {l : List VT}
    (hl : CtrlDescC 7 X l) (hb : ∀ u ∈ l, u.repr < (w0 K).repr) :
    ∃ tail, BadWL 1 (cc K (w0 K) :: tail) ∧ l.length ≤ tail.length :=
  fork_descent_linear hK (by omega) hl hb

/-- At bounded colour counts the fork prefix pays for every such descent. -/
theorem same_chain_below_double_of_budget {K x : ℕ} (hK : 3 ≤ K) {t : VT}
    (ht : NF t) (hb : t.repr < (w0 K).repr) (hX : ρ7 (ts t)+x/8 ≤ 2000000+64*K) :
    SecondBranch (K+1+1) (fghS canFS t x) SameChain := by
  let X := ρ7 (ts t) + x/8
  have hlen := hardy7 canFS admissible_canFS t ht x X le_rfl
  obtain ⟨⟨l,hl,hb',hlen'⟩,_⟩ := Gc_eq_max 7 X ((Mt t).repr*2)
  have hMt := TreeLean.Mt_two_le hb
  have hfix : (Mt (w0 K)).repr = (w0 K).repr := by
    obtain ⟨J,rfl⟩ : ∃ J, K = J+1 := ⟨K-1, by omega⟩
    have h := levelBase_eps J (th (J+1)).repr
    rw [repr_Mt,repr_ph,three_add_inf (not_lt.2 ((left_le_opow _ (lb_pos _ _)).trans_eq h)),h]
  rw [hfix] at hMt
  obtain ⟨tail, hbad, htail⟩ := fork_descent_linear (by omega : 3 ≤ K) hX hl
    (fun u hu => (hb' u hu).trans_le hMt)
  let a : Fin (K+1+1) := 0
  let b := lab1 K K
  have hz := (C.bad_leaf_lift_iff a _).2 hbad
  refine ⟨a, T.node (a.succAbove b) [T.leaf (a.succAbove b)], tail.map (T.map a.succAbove),
    ⟨_,rfl⟩, ?_, ?_⟩
  · simpa only [w0,th,ph,cc,b,T.leaf,List.map_cons,List.map_nil,T.map_node] using hz
  · rw [List.length_map]; exact hlen.trans (hlen' ▸ htail)

theorem same_chain_below_double {K x : ℕ} (hK : 3 ≤ K) (upper : K < 2200)
    (hx : x ≤ K+7) {t : VT} (ht : NF t) (hb : t.repr < (w0 K).repr) (hw : ts t ≤ 7*K+23) :
    SecondBranch (K+1+1) (fghS canFS t x) SameChain := by
  apply same_chain_below_double_of_budget hK ht hb
  have := log_lin (ts t)
  unfold ρ7; omega

/-- At five or more labels, the monochromatic second chain still works at every shift through five. -/
theorem same_chain_of_five_le {n d : ℕ} (hn : 5 ≤ n) (hd : d ≤ 5) :
    SecondBranch (n+1) (fghS canFS (levelIndex n) (n+d)) SameChain := by
  by_cases hlarge : 2201 ≤ n
  · exact canonical_same_chain hlarge hd
  obtain ⟨K,rfl⟩ : ∃ K, n = K+1 := ⟨n-1,by omega⟩
  let x := K+1+d
  obtain ⟨t, ht, hb, hw, he⟩ := reduce_below_double_chain (K := K) (x := x)
    (by omega) (by dsimp [x]; omega)
  rw [he]
  exact same_chain_below_double (by omega) (by omega) (by dsimp [x]; omega) ht hb (by omega)

/-- With at least seven labels a single cap application at the shift-six input
still fits in the tail of a bad sequence starting with a monochromatic chain. -/
theorem same_chain_cap_once {K : ℕ} (hK : 5 ≤ K) :
    SecondBranch (K+1+1) (fghS canFS (cap K 0) (K+1+6)) SameChain := by
  obtain ⟨J,rfl⟩ : ∃ J, K = J+1 := ⟨K-1,by omega⟩
  let x := J+1+1+6
  obtain ⟨hs,hw,hc,_⟩ := canFS_spec (cap_pos (J+1) 0) x
  have he := fghS_lim canFS rfl (by rfl : (cap (J+1) 0).lastS.isOne = false) x hc
  rw [cap_norm] at hw
  change SecondBranch _ (fghS canFS _ x) _
  rw [he]
  by_cases large : 2200 ≤ J+1
  · exact same_chain_subcap large (by rfl) hs hc (by dsimp [x] at hw ⊢; omega)
  rcases double_chain_window J _ hs hc (by dsimp [x] at hw ⊢; omega) with low | ⟨eq,_⟩
  · exact same_chain_below_double (by omega) (by omega) (by rfl) hs low (by dsimp [x] at hw ⊢; omega)
  rw [eq]
  have hp : 0 < (w0 (J+1)).repr := by rw [repr_ph]; exact lb_pos _ _
  obtain ⟨hu,hn,huLt,_⟩ := canFS_spec hp x
  rw [fghS_lim canFS rfl rfl x huLt]
  rw [eq] at hw
  exact same_chain_below_double (by omega) (by omega) (by rfl) hu huLt (by dsimp [x] at hn hw ⊢; omega)

/-- A constant number of reserved colours suffices at large K. With sixteen
reserved colours the argument can grow all the way to 3K−75. -/
theorem cap_input_three_mul_lower {K x : ℕ} (hK : 500000 ≤ K) (hx : x+75 ≤ 3*K) :
    fghS canFS (cap K 0) x + 2 ≤ treeNumber (K+1+1) := by
  obtain ⟨J,rfl⟩ : ∃ J, K = J+1 := ⟨K-1,by omega⟩
  obtain ⟨hs,hw,hc,_⟩ := canFS_spec (cap_pos (J+1) 0) x
  rw [cap_norm] at hw
  rw [fghS_lim canFS rfl (by rfl : (cap (J+1) 0).lastS.isOne = false) x hc]
  apply (treeNumber_second_branches _ _).2
  apply Or.inr ∘ Or.inl
  apply same_chain_subcap_budget (m := J+1-16) hs hc (by omega) (by omega) (by omega)
  rw [show J+1-(J+1-16) = 16 by omega]
  have := log_lin (ts (canFS (cap (J+1) 0) x))
  unfold ρ7; omega

/-- Two is the exact minimum iterate count at input K+7 for every K ≥ 5. -/
theorem cap_iterates_cover_iff {K q : ℕ} (hK : 5 ≤ K) :
    treeNumber (K+1+1) ≤ (fghS canFS (cap K 0))^[q] (K+1+6) ↔ 2 ≤ q := by
  have mono := canonical_iter_mono (canonical_infl _ (cap_nf K 0)) (by omega : 2 ≤ K+1+6)
  constructor
  · intro hit
    by_contra! small
    have one := mono (show q ≤ 1 by omega)
    have lower := (treeNumber_second_branches _ _).2 (.inr (.inl (same_chain_cap_once hK)))
    change (fghS canFS (cap K 0))^[q] (K+1+6) ≤ fghS canFS (cap K 0) (K+1+6) at one
    omega
  · exact fun h => (treeNumber_le_cap_twice (by omega)).trans (mono h)

theorem coveringShift_eq_six_of_five_le {n : ℕ} (hn : 5 ≤ n) : coveringShift n (by omega) = 6 := by
  classical
  refine le_antisymm (coveringShift_le_six (by omega)) ?_
  by_contra! hsmall
  have hhit := coveringShift_spec (n := n) (by omega)
  have hbranch := same_chain_of_five_le hn (Nat.le_of_lt_succ hsmall)
  have := (treeNumber_second_branches _ _).2 (.inr (.inl hbranch))
  omega

theorem coveringShift_one : coveringShift 1 (by decide) = 1 := by
  classical
  apply le_antisymm
  · unfold coveringShift
    apply Nat.find_min'
    rw [show 1+1 = 2 by rfl, treeNumber_two]
    exact canonical_infl _ (levelIndex_nf 1) 2 (by decide)
  · by_contra! h
    have h0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    have hs := coveringShift_spec (n := 1) (by decide)
    rw [h0, Nat.add_zero, fghS_at_one, show 1+1 = 2 by rfl, treeNumber_two] at hs
    omega

end TreeLean.GapOne
