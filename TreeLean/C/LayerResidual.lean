import TreeLean.C.ChainLayers

namespace TreeLean.GapOne.Layers
open C C.FiniteLabel C.OneLabel OrdinaryDiagonal Ordinal

noncomputable abbrev theta := levelBase 1 0
abbrev target := ph 1 (th 1).succ
noncomputable abbrev ceiling := oT 1 [theta]

theorem ceiling_eq : ceiling = target.repr := by
  simp [ceiling,oT,Phi,naddL,nadd_zero,repr_ph,VT.succ,repr_add,repr_one1,repr_zero,theta]

private theorem inner_fix (δ : Ordinal.{0}) : ω^(levelBase 1 δ) = (levelBase 1 δ) := by
  exact levelBase_eps 0 _

/-- The smaller index is already closed under every level-zero tree constructor. -/
theorem zero_tree_below {δ : Ordinal.{0}} {xs : List Ordinal.{0}} (hs : ∀ x ∈ xs, x < (levelBase 1 δ)) :
    oT 0 xs < (levelBase 1 δ) := by
  apply Phi_lt_of_fp _ (nf_levelBase 0) (by exact lift_fix_of_lt (by decide : 0 < 1) _ _)
  · exact fun _ hx => hs _ (List.mem_of_mem_drop (List.mem_reverse.1 hx))
  · exact succ_lt_fix (inner_fix δ) (naddL_lt_fix (inner_fix δ) hs)

private theorem var_below {δ : Ordinal.{0}} {A : Nm} (hA : o A < (levelBase 1 δ)) {zs : List C.U} {Z : ℕ → Nm}
    (hZ : ∀ i, i < zs.length → o (Z i) < (levelBase 1 δ)) :
    o (.tree (({0} : Finset ℕ).erase 0) (YsV [A] zs Z)) < (levelBase 1 δ) := by
  have hR : ω ^ (levelBase 1 δ) = (levelBase 1 δ) := inner_fix δ
  have hget (p : ℕ) : o ([A].getD p default) < (levelBase 1 δ) := by
    cases p with
    | zero => exact hA
    | succ p => exact zero_le.trans_lt (one_lt_of_fix hR)
  rw [o_tree]
  rw [show (({0} : Finset ℕ).erase 0).card = 0 by simp]
  apply zero_tree_below
  intro x hx
  rw [oL_eq,List.mem_map] at hx
  obtain ⟨Y,hY,rfl⟩ := hx
  rw [YsV,List.mem_ofFn] at hY
  obtain ⟨p,rfl⟩ := hY
  split_ifs with hp
  · rw [o_sumL]
    apply naddL_lt_fix hR
    intro y hy
    simp only [oL,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact hget _
    · rw [Lp,o_prodL]
      apply opow_lt_fix hR
      apply naddL_lt_fix hR
      intro c hc
      rw [oL_ofFn,List.mem_map] at hc
      obtain ⟨d,hd,rfl⟩ := hc
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hd
      apply opow_lt_fix hR
      rw [o_wordN]
      apply zero_tree_below
      simpa using And.intro (one_lt_of_fix hR) (hZ k (by have := k.isLt; omega))
  · exact hget _

theorem name_below {δ : Ordinal.{0}} (hd : 1 < δ) (a b : Fin 2) : o (labelName a b) < (levelBase 1 δ) := by
  have h : o pureName < (levelBase 1 δ) := by
    rw [o_tree_range 1]
    exact lb_lt hd
  unfold labelName; split
  · rw [o_wordN]; apply zero_tree_below
    simpa using And.intro (one_lt_of_fix (inner_fix δ)) h
  · exact h

/-- A certificate at a cut vertex; the residual of its terminal label lies below the one-colour level. -/
def TerminalBound (δ : Ordinal.{0}) (A : Nm) (L : List Tree → C.U) (cs : List Tree) : Prop :=
  ∃ B e, C.Good A (L cs) B e ∧ SmallImage e ∧
    o B < δ ∧ nameSize B ≤ 200

/-- Only cut vertices that the forbidden tree itself reaches need certificates. -/
inductive CutReady (a : Fin 2) (P : List Tree → Prop) : Tree → Prop
  | cut (cs) : P cs → CutReady a P (.node a cs)
  | branch (d cs) : d ≠ a → (∀ t ∈ cs, CutReady a P t) → CutReady a P (.node d cs)

abbrev ReadyAt (δ : Ordinal.{0}) (a : Fin 2) (A : Nm) (L : List Tree → C.U) :=
  CutReady a (TerminalBound δ A L)

/-- Lift terminal residual certificates through the variadic vertices. The
predicate on the receiving name may depend on the size of the original subtree. -/
theorem layer_step_with (a : Fin 2) (A : Nm) (L : List Tree → C.U)
    (P : List Tree → Prop) (Q : Tree → Nm → Prop)
    (cutBound : ∀ cs, P cs → ∃ F e, C.Good A (L cs) F e ∧ SmallImage e ∧
      Q (.node a cs) (outer F) ∧ nameSize F ≤ 200)
    (branchBound : ∀ d cs, d ≠ a → ∀ (Z : ℕ → Nm), (∀ i (hi : i < cs.length), Q cs[i] (Z i)) →
      Q (.node d cs) (.tree (({0} : Finset ℕ).erase 0) (YsV [A] (cs.map (paint a L)) Z)))
    (hsize : nameSize A ≤ 250) (t : Tree) (ht : CutReady a P t) (h : ℕ) (hs : t.size ≤ h) :
    ∃ B e, C.Good (outer A) (paint a L t) B e ∧ SmallImage e ∧
      Q t B ∧ nameSize B ≤ stepBudget 256 h := by
  induction h generalizing t with
  | zero => have := T.size_pos t; omega
  | succ h ih =>
    cases ht with
    | cut cs hc =>
      obtain ⟨F,e,hF,he,hlt,hw⟩ := cutBound cs hc
      rw [paint_node, if_pos rfl]
      let ys := [A]
      have hg := good_fix (Ys := ys) (V := ({0} : Finset ℕ)) (j := 0) (zs := [])
        (Z' := fun _ => default) (eZ := fun _ => id) (by simp [ys]) rfl hF (by simp)
      refine ⟨_,_,hg,small_eFix _ _ _ _ _ _ he (fun _ => small_id),hlt,?_⟩
      · change nameSize (.tree {0} [F]) ≤ _
        have := base_le_stepBudget 256 (h+1) (by omega)
        simp only [nameSize,namesSize,Finset.card_singleton]; omega
    | branch d cs hd hcs =>
      let zs := cs.map (paint a L)
      have bounds := forest_size cs
      have hlen : zs.length ≤ h := by have := bounds.1; simp [zs,T.size] at *; omega
      obtain ⟨Z,e,he,hg⟩ := indexed_witness (n := zs.length) (Q := stepBudget 256 h)
        (P := fun i B f => C.Good (outer A) (zs.getD i default) B f ∧ Q (cs.getD i (.leaf 0)) B) (by
          intro i hi
          have hi' : i < cs.length := by simpa [zs] using hi
          have hm := List.getElem_mem hi'
          obtain ⟨B,f,hg,hf,hβ,hw⟩ := ih cs[i] (hcs _ hm) (by have := bounds.2 _ hm; simp [T.size] at hs; omega)
          exact ⟨B,f,⟨by rw [List.getD_eq_getElem _ _ hi]; simpa [zs] using hg,by simpa only [List.getD_eq_getElem _ _ hi'] using hβ⟩,hf,hw⟩)
      rw [paint_node,if_neg hd]
      refine ⟨_,_,good_var (V := ({0} : Finset ℕ)) (by simp) (fun i hi => (hg i hi).1.1),
        small_eVar _ _ _ _ he,branchBound d cs hd Z (fun i hi => by
          simpa only [List.getD_eq_getElem _ _ hi] using (hg i (by simpa [zs] using hi)).1.2),?_⟩
      apply weight_var (K := 256) _ hlen fun i hi => (hg i hi).2
      simp [nameSize,namesSize]; omega

theorem layer_step_at {δ : Ordinal.{0}}
    (hδ : ∀ x, x < δ → x+1 < δ) (a : Fin 2) (A : Nm) (L : List Tree → C.U)
    (hA : o A < levelBase 1 δ) (hsize : nameSize A ≤ 250) (t : Tree) (ht : ReadyAt δ a A L t) (h : ℕ) (hs : t.size ≤ h) :
    ∃ B e, C.Good (outer A) (paint a L t) B e ∧ SmallImage e ∧
      o B < levelBase 1 δ ∧ nameSize B ≤ stepBudget 256 h := by
  apply layer_step_with a A L _ (fun _ B => o B < levelBase 1 δ) _ _ hsize t ht h hs
  · intro cs hc
    obtain ⟨F,e,hF,he,hlt,hw⟩ := hc
    refine ⟨F,e,hF,he,?_,hw⟩
    simp only [outer,o_tree,Finset.card_singleton,oL,oT,List.drop_succ_cons,List.drop_zero,
      List.reverse_nil,naddL,nadd_zero,Phi]
    exact lb_lt (hδ _ hlt)
  · intro d cs _ Z hZ
    exact var_below hA (fun i hi => hZ i (by simpa using hi))

abbrev CutOK (a b : Fin 2) := TerminalBound theta (labelName a b) (label a b)
abbrev Ready (a b : Fin 2) := ReadyAt theta a (labelName a b) (label a b)

theorem layer_step_inner (a b : Fin 2) (t : Tree) (ht : Ready a b t) (h : ℕ) (hs : t.size ≤ h) :
    ∃ B e, C.Good (outer (labelName a b)) (code a b t) B e ∧ SmallImage e ∧
      o B < (w0 1).repr ∧ nameSize B ≤ stepBudget 256 h := by
  rw [repr_ph,repr_th]
  apply layer_step_at (fun _ hx => succ_lt_fix (levelBase_eps 0 0) hx) a _ _
    (name_below (one_lt_of_fix (levelBase_eps 0 0)) a b) _ t ht h hs
  unfold labelName; split <;> decide

theorem layer_step (a b : Fin 2) (t : Tree) (ht : Ready a b t) (h : ℕ) (hs : t.size ≤ h) :
    ∃ B e, C.Good (outer (labelName a b)) (code a b t) B e ∧ SmallImage e ∧
      o B < ceiling ∧ nameSize B ≤ stepBudget 256 h := by
  obtain ⟨B,e,hg,he,hB,hw⟩ := layer_step_inner a b t ht h hs
  refine ⟨B,e,hg,he,hB.trans ?_,hw⟩
  rw [ceiling_eq,repr_ph 1 (th 1),repr_ph 1 (th 1).succ,VT.succ,repr_add,repr_one1]
  exact lb_lt (Order.lt_add_one_iff.2 le_rfl)

theorem mixed_cut {a b : Fin 2} (hab : a ≠ b) {cs : List Tree}
    (hs : (T.node a cs).size ≤ 4) : CutOK a b cs := by
  let t := erase (.node a cs)
  obtain ⟨e,he,hsmall⟩ := FiniteLabel.residual_good_small t
  obtain ⟨_,_,_,_,_,hw,_,_,_,hlt,hθ⟩ := FiniteLabel.first_residual (by decide : 0 < 1) t
  have ht : t.size ≤ 4 := by simpa [t,erase,size_map] using hs
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ht
  exact ⟨_,e,by simpa [labelName,label,hab,t,pureName] using he,hsmall,hlt.trans hθ,by omega⟩

end TreeLean.GapOne.Layers
