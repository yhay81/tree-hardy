import TreeLean.C.ChainLayers

namespace TreeLean.GapOne.Layers
open C C.FiniteLabel C.OneLabel OrdinaryDiagonal Ordinal

private theorem inner_fix (δ : Ordinal.{0}) : ω^(levelBase 1 δ) = (levelBase 1 δ) := by
  exact levelBase_eps 0 _

/-- The smaller index is already closed under every level-zero tree constructor. -/
theorem zero_tree_below {δ : Ordinal.{0}} {xs : List Ordinal.{0}} (hs : ∀ x ∈ xs, x < (levelBase 1 δ)) :
    oT 0 xs < (levelBase 1 δ) := by
  apply Phi_lt_of_fp _ (nf_levelBase 0) (by exact lift_fix_of_lt (by decide : 0 < 1) _ _)
  · exact fun _ hx => hs _ (List.mem_of_mem_drop (List.mem_reverse.1 hx))
  · exact succ_lt_fix (inner_fix δ) (naddL_lt_fix (inner_fix δ) hs)

/-- Only cut vertices that the forbidden tree itself reaches need certificates. -/
inductive CutReady (a : Fin 2) (P : List Tree → Prop) : Tree → Prop
  | cut (cs) : P cs → CutReady a P (.node a cs)
  | branch (d cs) : d ≠ a → (∀ t ∈ cs, CutReady a P t) → CutReady a P (.node d cs)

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

end TreeLean.GapOne.Layers
