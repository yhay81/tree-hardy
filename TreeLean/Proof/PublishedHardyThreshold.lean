import TreeLean.Proof.PublishedHardyExact

/-! Sharp adjacent inputs for `n ≥ 3`, obtained directly from the unified upper
and lower bounds. -/

namespace TreeLean.FDW
open Ordinal Order OrdinaryDiagonal PublishedHardy Codes
noncomputable section

theorem TREE_three_lt_hardy_two : treeNumber 3 < hardy buchholzSteps limitOrdinal 2 :=
  ordinary_TREE_lt_buchholz_pred (by decide)

/-- Sharp adjacent inputs for every `n ≥ 3`. -/
theorem adjacent_hardy_inputs {n : ℕ} (hn : 3 ≤ n) :
    hardy buchholzSteps limitOrdinal (n-2) < treeNumber n ∧
      treeNumber n < hardy buchholzSteps limitOrdinal (n-1) :=
  ⟨(hardy_lower_iff n).2 (by omega), ordinary_TREE_lt_buchholz_pred hn⟩

/-- With natural subtraction the weak upper comparison has exactly one
exception. At one colour the comparison is an equality. -/
theorem pred_covers_iff (n : ℕ) :
    treeNumber n ≤ hardy buchholzSteps limitOrdinal (n-1) ↔ n ≠ 2 := by
  by_cases h : 3 ≤ n
  · exact iff_of_true (adjacent_hardy_inputs h).2.le (by omega)
  · interval_cases n <;> simp [treeNumber_zero,treeNumber_one,treeNumber_two,
      hardy_endpoint_zero,hardy_endpoint_one]

theorem least_hardy_input_from_three {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {i | treeNumber n ≤ hardy buchholzSteps limitOrdinal i} (n-1) :=
  (least_hardy_pred_iff (by omega)).2 (adjacent_hardy_inputs hn).2.le

/-- The least starting point of the permanent predecessor formula is three. -/
theorem least_hardy_pred_stabilization (N : ℕ) :
    (∀ n ≥ N, IsLeast {i | treeNumber n ≤ hardy buchholzSteps limitOrdinal i} (n-1)) ↔ 3 ≤ N := by
  constructor
  · intro all
    by_contra! h
    exact (pred_covers_iff 2).1 ((all 2 (by omega)).1) rfl
  · intro h n hn
    exact least_hardy_input_from_three (h.trans hn)

end
end TreeLean.FDW
