import TreeLean.Proof.CtrlDesc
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

/-- **The greedy length** (a Cichoń function along the absolute-norm predecessor). -/
def G (x : ℕ) (β : Ordinal.{0}) : ℕ :=
  if h : β = 0 then 0 else 1 + G (x + 1) (predTm x β).repr
termination_by β
decreasing_by exact (predTm_spec (pos_iff_ne_zero.2 h) x).2.2.1

/-- The greedy descent itself. -/
def greedy (x : ℕ) (β : Ordinal.{0}) : List VT :=
  if h : β = 0 then [] else predTm x β :: greedy (x + 1) (predTm x β).repr
termination_by β
decreasing_by exact (predTm_spec (pos_iff_ne_zero.2 h) x).2.2.1

theorem G_zero (x : ℕ) : G x 0 = 0 := by rw [G]; simp

theorem G_pos {x : ℕ} {β : Ordinal.{0}} (h : β ≠ 0) :
    G x β = 1 + G (x + 1) (predTm x β).repr := by rw [G]; simp [h]

theorem greedy_zero (x : ℕ) : greedy x 0 = [] := by rw [greedy]; simp

theorem greedy_pos {x : ℕ} {β : Ordinal.{0}} (h : β ≠ 0) :
    greedy x β = predTm x β :: greedy (x + 1) (predTm x β).repr := by rw [greedy]; simp [h]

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

/-- **Upper half**: every controlled descent below `β` has length `≤ G x β`. -/
theorem ctrlDesc_le_G : ∀ (l : List VT) (x : ℕ) (β : Ordinal.{0}), CtrlDesc x l →
    (∀ u ∈ l, u.repr < β) → l.length ≤ G x β
  | [], _, _, _, _ => by simp
  | u :: l, x, β, hl, hb => by
    have huβ : u.repr < β := hb u (by simp)
    have hβ0 : β ≠ 0 := (lt_of_le_of_lt zero_le huβ).ne'
    obtain ⟨hNF, hts⟩ := ctrlDesc_head hl
    obtain ⟨htl, hlt⟩ := ctrlDesc_tail hl
    have hle : u.repr ≤ (predTm x β).repr :=
      (predTm_spec (pos_iff_ne_zero.2 hβ0) x).2.2.2 u hNF hts huβ
    have IH := ctrlDesc_le_G l (x + 1) (predTm x β).repr htl
      (fun w hw => (hlt w hw).trans_le hle)
    rw [G_pos hβ0, List.length_cons]
    omega

theorem greedy_length : ∀ (x : ℕ) (β : Ordinal.{0}), (greedy x β).length = G x β := by
  intro x β
  induction β using WellFoundedLT.induction generalizing x with
  | _ β IH =>
    by_cases hβ : β = 0
    · subst hβ; rw [greedy_zero, G_zero]; rfl
    · rw [greedy_pos hβ, G_pos hβ, List.length_cons,
        IH _ (predTm_spec (pos_iff_ne_zero.2 hβ) x).2.2.1]
      omega

theorem greedy_lt : ∀ (x : ℕ) (β : Ordinal.{0}), ∀ u ∈ greedy x β, u.repr < β := by
  intro x β
  induction β using WellFoundedLT.induction generalizing x with
  | _ β IH =>
    by_cases hβ : β = 0
    · subst hβ; simp [greedy_zero]
    · intro u hu
      have hs := predTm_spec (pos_iff_ne_zero.2 hβ) x
      rw [greedy_pos hβ, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hs.2.2.1
      · exact (IH _ hs.2.2.1 (x + 1) u hu).trans hs.2.2.1

/-- **Lower half**: the greedy descent is a controlled descent. -/
theorem greedy_ctrlDesc : ∀ (x : ℕ) (β : Ordinal.{0}), CtrlDesc x (greedy x β) := by
  intro x β
  induction β using WellFoundedLT.induction generalizing x with
  | _ β IH =>
    by_cases hβ : β = 0
    · subst hβ; rw [greedy_zero]
      exact ⟨fun i hi => by simp at hi, fun i j _ hj => by simp at hj⟩
    · have hs := predTm_spec (pos_iff_ne_zero.2 hβ) x
      obtain ⟨h1, h2⟩ := IH _ hs.2.2.1 (x + 1)
      have hlt := greedy_lt (x + 1) (predTm x β).repr
      rw [greedy_pos hβ]
      refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
      · cases i with
        | zero => simpa using ⟨hs.1, hs.2.1⟩
        | succ i =>
          simp only [List.getElem_cons_succ]
          have := h1 i (by simpa using hi)
          exact ⟨this.1, by omega⟩
      · cases j with
        | zero => omega
        | succ j =>
          simp only [List.getElem_cons_succ]
          cases i with
          | zero => simpa using hlt _ (List.getElem_mem _)
          | succ i => simpa using h2 i j (by omega) (by simpa using hj)

/-- **`G` is exactly the maximal controlled-descent length.** -/
theorem G_eq_max (x : ℕ) (β : Ordinal.{0}) :
    (∃ l, CtrlDesc x l ∧ (∀ u ∈ l, u.repr < β) ∧ l.length = G x β) ∧
      ∀ l, CtrlDesc x l → (∀ u ∈ l, u.repr < β) → l.length ≤ G x β :=
  ⟨⟨greedy x β, greedy_ctrlDesc x β, greedy_lt x β, greedy_length x β⟩, fun l hl hb => ctrlDesc_le_G l x β hl hb⟩

/-- **`TREE(x + K + 2) ≥ G x β`** for every `β ≤ f_{K+1}(0)`. -/
theorem TREE_ge_G (K x : ℕ) {β : Ordinal.{0}} (hβ : β ≤ levelBase (K + 1) 0) :
    ∃ seq : List (T (Fin (x + K + 2))), Bad seq ∧ G x β ≤ seq.length := by
  obtain ⟨seq, hbad, hlen⟩ := TREE_ge_ctrlDesc K x (greedy x β) (greedy_ctrlDesc x β)
    (fun u hu => (greedy_lt x β u hu).trans_le hβ)
  exact ⟨seq, hbad, (greedy_length x β).symm.le.trans hlen⟩

end

end TreeLean
