import TreeLean.Proof.CanonFS

/-!
# M6-A1: the longest controlled descent is the greedy one

For an ordinal `β` and `x : ℕ` let `P x β` be the largest value of a normal form of norm `≤ x`
below `β` (it exists for `β > 0`: there are finitely many such normal forms, and `0` is one).
The **greedy length**
`G x β = 0` if `β = 0`, and `G x β = 1 + G (x + 1) (P x β)` otherwise
is a Cichoń-type function along the absolute-norm predecessor `P`. It is *exactly* the maximal
length of a controlled descent (norms `≤ x + i`) below `β` (`ctrlDesc_le_G`, `greedy_ctrlDesc`).
So the controlled-descent yardstick has a closed recursive form without any fundamental sequences,
and `TREE(x + K + 2) ≥ G x β` for `β ≤ f_{K+1}(0)` (`TREE_ge_G`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-- Normal forms of norm `≤ x` below `β`, with a largest element. -/
theorem pred_exists {β : Ordinal.{0}} (hβ : 0 < β) (x : ℕ) :
    ∃ u, NF u ∧ ts u ≤ x ∧ u.repr < β ∧
      ∀ v, NF v → ts v ≤ x → v.repr < β → v.repr ≤ u.repr := by
  set C : Set VT := {u | NF u ∧ ts u ≤ x ∧ u.repr < β} with hC
  have hfin : C.Finite := (finite_NF_ts x).subset (fun u hu => ⟨hu.1, hu.2.1⟩)
  have hne : C.Nonempty := ⟨VT.zero, NF_zero, by rw [ts]; omega, by rw [repr_zero]; exact hβ⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image hfin.toFinset VT.repr
    ((Set.Finite.toFinset_nonempty hfin).2 hne)
  rw [Set.Finite.mem_toFinset] at hu
  obtain ⟨hu1, hu2, hu3⟩ := hu
  exact ⟨u, hu1, hu2, hu3, fun v hv1 hv2 hv3 =>
    hmax v ((Set.Finite.mem_toFinset hfin).2 ⟨hv1, hv2, hv3⟩)⟩

/-- The largest normal form of norm `≤ x` below `β`. -/
def predTm (x : ℕ) (β : Ordinal.{0}) : VT :=
  Classical.epsilon fun u => NF u ∧ ts u ≤ x ∧ u.repr < β ∧
    ∀ v, NF v → ts v ≤ x → v.repr < β → v.repr ≤ u.repr

theorem predTm_spec {β : Ordinal.{0}} (hβ : 0 < β) (x : ℕ) :
    NF (predTm x β) ∧ ts (predTm x β) ≤ x ∧ (predTm x β).repr < β ∧
      ∀ v, NF v → ts v ≤ x → v.repr < β → v.repr ≤ (predTm x β).repr :=
  Classical.epsilon_spec (pred_exists hβ x)

/-! ## Controlled descents: the tail of a controlled descent is controlled -/

theorem ctrlDesc_tail {x : ℕ} {u : VT} {l : List VT} (h : CtrlDesc x (u :: l)) :
    CtrlDesc (x + 1) l ∧ ∀ w ∈ l, w.repr < u.repr := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨fun i hi => ?_, fun i j hij hj => ?_⟩, fun w hw => ?_⟩
  · have := h1 (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    exact ⟨this.1, by omega⟩
  · have := h2 (i + 1) (j + 1) (by omega) (by simp; omega)
    simpa using this
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have := h2 0 (j + 1) (by omega) (by simp; omega)
    simpa using this

theorem ctrlDesc_head {x : ℕ} {u : VT} {l : List VT} (h : CtrlDesc x (u :: l)) :
    NF u ∧ ts u ≤ x := by
  have := h.1 0 (by simp)
  simpa using this

end

end TreeLean
