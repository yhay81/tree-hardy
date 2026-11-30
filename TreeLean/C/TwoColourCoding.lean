import TreeLean.C.TwoColourPrefix
import TreeLean.C.CanonicalShiftSmall

/-! The canonical step at input five uses at most two terminal shapes.
Below the three-terminal index, deleting one zero from each terminal chain
lets all three shapes fit behind the same long two-colour prefix. -/
open Ordinal
namespace TreeLean.GapOne.Two
open OrdinaryDiagonal C.FiniteLabel

private abbrev two := VT.add VT.one VT.one
private abbrev bound := ph 1 two

private theorem two_value : two.repr = 2 := by rw [repr_add,repr_one1,one_add_one_eq_two]
theorem norm_eleven_window {s : VT} (hn : NF s) (hb : s.repr < levelBase 2 0) (hw : ts s ≤ 11) :
    s.repr < bound.repr := by
  have fixB : ω^bound.repr = bound.repr := by rw [repr_ph]; exact levelBase_eps 0 _
  induction s using VT.ind with
  | hz => rw [repr_zero,repr_ph]; exact lb_pos ..
  | ha a b ia ib =>
    obtain ⟨_,ha,hb',_,_⟩ := (NF_add_iff ..).1 hn
    rw [ts_add] at hw; rw [repr_add] at hb ⊢
    have h1 := ia ha ((le_add_right le_rfl).trans_lt hb) (by omega)
    have h2 := ib hb' ((le_add_left le_rfl).trans_lt hb) (by omega)
    rw [←fixB] at h1 h2 ⊢
    exact isPrincipal_add_omega0_opow _ h1 h2
  | hp l A g ia ig =>
    obtain ⟨ha,hg,hgt,hhead⟩ := (NF_phi_iff ..).1 hn
    have hl := ((levOK_phi_iff 1 l A g).1 (levOK_of_repr_lt 1 _ hn hb)).1
    rw [ts_phi] at hw
    have cost : 2*(1+l+(A.map ts).sum+ts g) ≤ 11 :=
      (Nat.mul_le_mul_right _ (show 2 ≤ A.length+2 by omega)).trans hw
    rcases hl.lt_or_eq with hl | rfl
    · apply repr_lt_cross hl
      · intro a h; have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) h)
        exact ia a h (ha a h).1 ((ha a h).2.trans hb) (by omega)
      · exact ig hg (hgt.trans hb) (by omega)
    · rcases A with _ | ⟨a,A⟩
      · rw [repr_ph,repr_ph,two_value]; apply lb_lt
        rcases zero_or_one_of_norm_le_three hg (by omega) with rfl | rfl <;> norm_num [repr_zero,repr_one1]
      · have hw' := two_le_ts (ha a (by simp)).1 (by simpa using hhead)
        simp only [List.map_cons,List.sum_cons,List.length_cons] at hw
        have := Nat.mul_le_mul (show 3 ≤ A.length+1+2 by omega)
          (show 4 ≤ 1+1+(ts a+(A.map ts).sum)+ts g by omega)
        omega

/-- Insert one zero vertex below each colour-one root. This restores the
original ordinal code after its three terminal chains have been shortened. -/
private def inflate : Tree → Tree
  | .node a cs =>
    let ds := cs.attach.map fun c => inflate c.val
    .node a (if a = 1 then [.node 0 ds] else ds)
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem c.property; simp_wf; omega

private theorem inflate_node (a : Fin 2) (cs : List Tree) :
    inflate (.node a cs) = .node a (if a = 1 then [.node 0 (cs.map inflate)] else cs.map inflate) := by
  simp [inflate]

private theorem inflate_mono {s t : Tree} (h : T.Emb s t) : T.Emb (inflate s) (inflate t) := by
  induction h with
  | @sub s b ts t hm _ ih =>
    rw [inflate_node]
    have mem := List.mem_map_of_mem (f := inflate) hm
    split
    · exact .sub (List.mem_singleton_self _) (.sub (b := 0) mem ih)
    · exact .sub mem ih
  | root a ss ts f hf _ ih =>
    let g (i : Fin (ss.map inflate).length) : Fin (ts.map inflate).length :=
      Fin.cast (by simp) (f (Fin.cast (by simp) i))
    have mapped (b : Fin 2) : T.Emb (.node b (ss.map inflate)) (.node b (ts.map inflate)) := by
      apply T.Emb.root _ _ _ g
      · intro i j eq
        have e := (Fin.cast_injective _) eq
        exact (Fin.cast_injective _) (hf e)
      · intro i; simpa [g] using ih (Fin.cast (by simp) i)
    rw [inflate_node,inflate_node]
    split
    · exact .root _ _ _ id Function.injective_id (fun i => by fin_cases i; exact mapped 0)
    · exact mapped a

private def Packed (t : Tree) := ∃ c : Tree, Low c ∧ inflate c = t ∧ c.size ≤ t.size

private theorem packed_node {a : Fin 2} (h : a ≠ 1) {cs : List Tree} (hc : ∀ c ∈ cs, Packed c) :
    Packed (.node a cs) := by
  have forest : ∃ ds : List Tree, (∀ c ∈ ds, Low c) ∧ ds.map inflate = cs ∧ T.sizeL ds ≤ T.sizeL cs := by
    induction cs with
    | nil => exact ⟨[],by simp, rfl,le_rfl⟩
    | cons c cs ih =>
      obtain ⟨d,hd,ed,wd⟩ := hc c (by simp)
      obtain ⟨ds,hs,es,ws⟩ := ih (fun x hx => hc x (by simp [hx]))
      exact ⟨d::ds,by simpa using And.intro hd hs,by simp [ed,es], Nat.add_le_add wd ws⟩
  obtain ⟨ds,hs,es,ws⟩ := forest
  exact ⟨.node a ds,.node _ _ (fun e => (h e).elim) hs,by simp [inflate_node,h,es],Nat.add_le_add_left ws 1⟩

private theorem packed_tag (k : ℕ) (hk : k < 3) : Packed (top (path k)) := by
  have zlow : Low z := .node _ _ (fun e => ((by decide : (0 : Fin 2) ≠ 1) e).elim) (by simp)
  have plow : Low (path 1) := .node _ _ (fun e => ((by decide : (0 : Fin 2) ≠ 1) e).elim) (by simpa [path,path2,succ2] using zlow)
  interval_cases k
  · exact ⟨T.leaf 1,.node _ _ (fun _ => .inr (.inr rfl)) (by simp),by simp [inflate_node,top,path,path2,z,T.leaf],by decide⟩
  · exact ⟨token₀,.node _ _ (fun _ => .inl rfl) (by simpa using zlow),by simp [token₀,inflate_node,top,path,path2,z,T.leaf,succ2],by decide⟩
  · exact ⟨token₁,.node _ _ (fun _ => .inr (.inl rfl)) (by simpa using plow),by simp [token₁,inflate_node,top,path,path2,z,T.leaf,succ2],by decide⟩

private theorem zero_leaf : Packed (leaf1 1) := packed_node (by decide) (by simp)

private def All (L : List (Option Tree)) := ∀ u, some u ∈ L → Packed u

private theorem combLow : ∀ cs : List Tree, (∀ c ∈ cs, Packed c) → Packed (comb2 1 cs)
  | [], _ => zero_leaf
  | [u], hu => by simpa only [comb2] using hu u (by simp)
  | u :: v :: vs, hu => packed_node (by decide) (by
      simpa using And.intro (hu u (by simp)) (combLow (v::vs) (fun c hc => hu c (by simp [hc]))))

private theorem sw {L : List (Option Tree)} (h : All L) : Packed (SW2 1 L) := by
  have path (n : ℕ) (c : Tree) (hc : Packed c) : Packed (path2 1 n c) := by
    induction n with
    | zero => exact hc
    | succ n ih => exact packed_node (by decide) (by simpa using ih)
  apply path
  apply combLow
  intro c hc
  obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hc
  exact h c (he ▸ ho)

private theorem appAll {A B} (ha : All A) (hb : All B) : All (A++B) := by
  intro t ht; exact (List.mem_append.mp ht).elim (ha t) (hb t)

private theorem partials {Cs : List (List (Option Tree))} (h : ∀ C ∈ Cs, All C) {acc} (ha : All acc) :
    ∀ u ∈ pn2 1 acc Cs, Packed u := by
  induction Cs generalizing acc with
  | nil => simp [pn2]
  | cons C Cs ih =>
    have ha' := appAll ha (h C (by simp))
    simpa [pn2] using And.intro (sw ha') (ih (fun c hc => h c (by simp [hc])) ha')

abbrev threeBound := ph 1 (cpy VT.one 3)

private theorem three_lt_cap : threeBound.repr < (cap 1 0).repr := by
  rw [repr_ph]; apply phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp)
  rw [repr_cpy,repr_one1,one_mul]
  exact (natCast_lt_omega0 3).trans_le ((left_le_opow _ (cap_pos ..)).trans_eq (cap_fix ..))

private theorem low_code {u : VT} (hn : NF u) (hb : u.repr < threeBound.repr) : Packed (E2 1 u) := by
  apply sw
  induction u using VT.ind with
  | hz => simp [All,cl2]
  | ha a b ia ib =>
    obtain ⟨_,ha,hb',_,_⟩ := (NF_add_iff ..).1 hn
    rw [repr_add] at hb
    rw [cl2_add]; exact appAll (ia ha ((le_add_right le_rfl).trans_lt hb)) (ib hb' ((le_add_left le_rfl).trans_lt hb))
  | hp l A g iha ihg =>
    obtain ⟨ha,hg,hgt,hhead⟩ := (NF_phi_iff ..).1 hn
    have hcs : ∀ C ∈ A.map (cl2 1), All C := by
      intro C hc
      obtain ⟨a,hm,rfl⟩ := List.mem_map.mp hc
      exact iha a hm (ha a hm).1 ((ha a hm).2.trans hb)
    have hflat : All (A.map (cl2 1)).flatten := by
      intro z hz; obtain ⟨C,hm,hu⟩ := List.mem_flatten.mp hz; exact hcs C hm z hu
    have hg' := ihg hg (hgt.trans hb)
    rw [cl2_phi]; split
    · split
      · simp [All]
      · intro u hu; obtain rfl : u = W1 1 (SW2 1 (cl2 1 g)) := by simpa using hu
        apply packed_node (by decide); simpa using And.intro zero_leaf (And.intro zero_leaf (sw hg'))
    · intro u hu
      simp only [List.mem_singleton,Option.some.injEq] at hu
      subst u
      by_cases htop : lab1 1 l = 1
      · have hle := ((levOK_phi_iff 1 l A g).1 (levOK_of_repr_lt 1 _ hn (hb.trans (three_lt_cap.trans (cap_lt_level ..))))).1
        have hl : l = 1 := by have := congrArg Fin.val htop; rw [lab1_val _ hle] at this; exact this
        subst l
        cases A with
        | cons a A => exact False.elim ((hb.trans three_lt_cap).not_ge (first_cap_le_phi 1
            (NF_repr_pos (ha a (by simp)).1 (by simpa using hhead)) A g))
        | nil =>
          rw [repr_ph,repr_ph,repr_cpy,repr_one1,one_mul] at hb
          have harg := (nf_levelBase 1).1.strictMono.lt_iff_lt.mp hb
          obtain ⟨k,hk⟩ := lt_omega0.1 (harg.trans (natCast_lt_omega0 3))
          have small : k < 3 := by rw [hk] at harg; exact_mod_cast harg
          have eg := NF_unique hg (NF_cpy NF_one1 rfl k) (by simpa [repr_cpy,repr_one1] using hk)
          subst g
          have tag := packed_tag k small
          interval_cases k <;>
            simpa [pad1,pn2,cpy,pre,VT.one,cl2_add,cl2_phi,cl2_zero,VT.isZ,SW2,nNone,comb2,path2,
              leaf1,top,path,z,lab1] using tag
      · apply packed_node htop
        intro c hc
        rcases List.mem_append.1 hc with hm | hm
        · rcases List.mem_append.1 hm with hp | hp
          · unfold pad1 at hp; split at hp <;> simp_all [zero_leaf]
          · exact partials hcs (by simp [All]) c hp
        · obtain rfl := List.mem_singleton.mp hm
          exact sw (appAll hflat hg')

/-- A size-controlled, order-reflecting two-colour code below the third
terminal index. The token restrictions persist for every value in the domain. -/
theorem low_realization :
    ∃ code : VT → Tree,
      (∀ u, NF u → u.repr < threeBound.repr → Low (code u) ∧ (code u).size ≤ ts u+1) ∧
      ∀ u v, NF u → NF v → u.repr < threeBound.repr → v.repr < threeBound.repr →
        T.Emb (code u) (code v) → u.repr ≤ v.repr := by
  classical
  let code (u : VT) := if h : Packed (E2 1 u) then h.choose else z
  have spec u (hn : NF u) (hb : u.repr < threeBound.repr) :
      Low (code u) ∧ inflate (code u) = E2 1 u ∧ (code u).size ≤ (E2 1 u).size := by
    have hp := low_code hn hb
    simpa only [code,dite_eq_left hp] using hp.choose_spec
  refine ⟨code,fun u hn hb => ⟨(spec u hn hb).1,(spec u hn hb).2.2.trans (size_E2_le 1 u)⟩,?_⟩
  intro u v nu nv hu hv he
  have h := inflate_mono he
  rw [(spec u nu hu).2.1,(spec v nv hv).2.1] at h
  exact E2_reflect 1 nu nv (hu.trans (three_lt_cap.trans (cap_lt_level ..)))
    (hv.trans (three_lt_cap.trans (cap_lt_level ..))) h

private theorem low_sequence {s : VT} (hs : NF s) (hsmall : s.repr < threeBound.repr) (x : ℕ) :
    ∃ xs : List Tree, BadWL (ρ7 (ts s) + x/8) xs ∧ (∀ c ∈ xs, Low c) ∧ fghS canFS s x ≤ xs.length := by
  have mt := TreeLean.Mt_two_le hsmall
  have hfix : ω^threeBound.repr = threeBound.repr := by rw [repr_ph]; exact levelBase_eps 0 _
  have hω : ω ≤ threeBound.repr := (left_le_opow _ ((opow_pos _ omega0_pos).trans_eq hfix)).trans_eq hfix
  rw [repr_Mt (t := threeBound),three_add_inf hω.not_gt,hfix] at mt
  let X := ρ7 (ts s) + x/8
  have hf := hardy7 canFS admissible_canFS s hs x X le_rfl
  obtain ⟨⟨l,hl,hu,hlen⟩,_⟩ := Gc_eq_max 7 X ((Mt s).repr*2)
  have low (w) (hw : w ∈ l) : w.repr < threeBound.repr := (hu _ hw).trans_le mt
  obtain ⟨code,realize,reflect⟩ := low_realization
  have nf (w) (hw : w ∈ l) : NF w := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hw; exact (hl.1 i hi).1
  have spec (w) (hw : w ∈ l) := realize w (nf w hw) (low w hw)
  have hd : BadWL X (l.map code) := by
    constructor
    · intro i hi
      have hi' : i < l.length := by simpa using hi
      have h1 := (spec _ (List.getElem_mem hi')).2
      have h2 := (hl.1 i hi').2
      have h3 := Nat.div_le_self i 7
      rw [List.getElem_map]; omega
    · intro i j hj hij he'
      simp only [List.length_map] at hj
      simp only [List.getElem_map] at he'
      have hh := reflect _ _ (hl.1 i (hij.trans hj)).1 (hl.1 j hj).1
        (low _ (List.getElem_mem _)) (low _ (List.getElem_mem _)) he'
      exact (hl.2 i j hij hj).not_ge hh
  refine ⟨l.map code,hd,?_,by simp; omega⟩
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact (spec w hw).1

theorem three_terminal_sequence (x : ℕ) :
    ∃ xs : List Tree, BadWL (ρ7 (16+x) + x/8) xs ∧ (∀ c ∈ xs, Low c) ∧ fghS canFS threeBound x ≤ xs.length := by
  obtain ⟨ns,ws,hs,_⟩ := canFS_spec (t := threeBound) (repr_phi_pos ..) x
  obtain ⟨xs,hb,low,len⟩ := low_sequence ns hs x
  have norm : ts threeBound = 16 := by change ts (VT.phi 1 [] (cpy VT.one 3)) = 16; rw [ts_phi,ts_cpy_one]; decide
  rw [norm] at ws
  refine ⟨xs,⟨fun i hi => (hb.size_le i hi).trans (by have := ρ7_mono ws; omega),hb.no_emb⟩,low,?_⟩
  rwa [fghS_lim canFS rfl rfl _ hs]

private theorem coded_lower {s : VT} (hs : NF s) (hsmall : s.repr < threeBound.repr) (x : ℕ)
    (budget : ρ7 (ts s) + x/8 ≤ 2000000) : fghS canFS s x < treeNumber 3 := by
  obtain ⟨P,hsize,hP,hcross⟩ := long_prefix
  obtain ⟨xs,hb,low,len⟩ := low_sequence hs hsmall x
  have hd : BadWL (1+P.length) xs := ⟨fun i hi => (hb.size_le i hi).trans (by omega),hb.no_emb⟩
  have hall := append_badWL hP hd (fun p hp c hc => hcross _ hp _ (low _ hc))
  have lifted := (C.treege_succ_iff 2 _).2 ⟨_,hall,rfl⟩
  obtain ⟨ls,hls,hslen⟩ := lifted
  have hm := (treeNumber_spec 3).2 _ hls
  simp only [List.length_append,List.length_map] at hslen
  omega

theorem input_five_lower : fghS canFS (levelIndex 2) 5 < treeNumber 3 := by
  have hp : 0 < (levelIndex 2).repr := by rw [levelIndex_repr]; exact lb_pos ..
  let s := canFS (levelIndex 2) 5
  obtain ⟨hs,hw,hb,_⟩ := canFS_spec hp 5
  have he := fghS_lim canFS (by rfl : (levelIndex 2).isZ = false)
    (by rfl : (levelIndex 2).lastS.isOne = false) 5 hb
  rw [levelIndex_repr] at hb
  rw [levelIndex_norm] at hw
  have hsmall := norm_eleven_window hs hb (by omega)
  have ws : ts s ≤ 11 := hw
  rw [he]
  have gap : bound.repr < threeBound.repr := by
    rw [repr_ph,repr_ph,two_value,repr_cpy,repr_one1,one_mul]; exact lb_lt (show (2 : Ordinal.{0}) < 3 by exact_mod_cast (by decide : 2 < 3))
  exact coded_lower hs (hsmall.trans gap) 5 (by
    have hlog := log_lin (ts s)
    change 11760*Nat.log 2 (ts s+3)+2*ts s+1000000+0 ≤ 2000000
    omega)

/-- A concrete index reached on the fixed-input descent whose first value is already too small. -/
theorem two_terminal_six_lower : fghS canFS (ph 1 (cpy VT.one 2)) 6 < treeNumber 3 := by
  have pos : 0 < (ph 1 (cpy VT.one 2)).repr := repr_phi_pos ..
  obtain ⟨ns,ws,hs,_⟩ := canFS_spec pos 6
  rw [fghS_lim canFS rfl rfl _ hs]
  apply coded_lower ns (hs.trans (by rw [repr_ph,repr_ph,repr_cpy,repr_cpy,repr_one1,one_mul,one_mul]; exact lb_lt (show (2 : Ordinal.{0}) < 3 by exact_mod_cast (by decide : 2 < 3))))
  have w : ts (ph 1 (cpy VT.one 2)) = 12 := by rw [ph,ts_phi,ts_cpy_one]; decide
  rw [w] at ws
  exact (ρ7_mono ws).trans (by decide : ρ7 18 ≤ 2000000)

theorem three_terminal_lower (x : ℕ) (budget : ρ7 (4*3+4+x) + x/8 ≤ 2000000) :
    fghS canFS threeBound x < treeNumber 3 := by
  obtain ⟨ns,ws,hs,_⟩ := canFS_spec (t := threeBound) (repr_phi_pos ..) x
  rw [fghS_lim canFS rfl rfl _ hs]
  apply coded_lower ns hs
  have norm : ts threeBound = 16 := by change ts (VT.phi 1 [] (cpy VT.one 3)) = 16; rw [ts_phi,ts_cpy_one]; decide
  rw [norm] at ws
  exact (Nat.add_le_add_right (ρ7_mono ws) _).trans budget

end TreeLean.GapOne.Two
