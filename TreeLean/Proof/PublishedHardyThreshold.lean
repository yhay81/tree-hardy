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

/-- Dual bracketing: for every `i ≥ 2`, `H_Λ(i)` sits strictly between `TREE(i+1)` and `TREE(i+2)`. -/
theorem dual_bracketing {i : ℕ} (hi : 2 ≤ i) :
    treeNumber (i + 1) < hardy buchholzSteps limitOrdinal i ∧
      hardy buchholzSteps limitOrdinal i < treeNumber (i + 2) :=
  ⟨by simpa only [Nat.add_sub_cancel] using (adjacent_hardy_inputs (by omega : 3 ≤ i + 1)).2,
    hardy_lt_TREE_add_two i⟩

/-- Dual least-label formula: for `i ≥ 2`, the least `n` with `H_Λ(i) ≤ TREE(n)` is `i + 2`. -/
theorem least_labels_from_two {i : ℕ} (hi : 2 ≤ i) :
    IsLeast {n | hardy buchholzSteps limitOrdinal i ≤ treeNumber n} (i + 2) := by
  refine ⟨(hardy_lt_TREE_add_two i).le, fun n hn => ?_⟩
  by_contra! small
  have hle : treeNumber n ≤ treeNumber (i + 1) := treeNumber_strictMono.monotone (by omega)
  exact ((dual_bracketing hi).1.trans_le hn).not_ge hle

theorem least_labels_zero :
    IsLeast {n | hardy buchholzSteps limitOrdinal 0 ≤ treeNumber n} 1 := by
  refine ⟨by simp [hardy_endpoint_zero, treeNumber_one], fun n hn => ?_⟩
  by_contra! small
  obtain rfl : n = 0 := by omega
  simp [hardy_endpoint_zero, treeNumber_zero] at hn

theorem least_labels_one :
    IsLeast {n | hardy buchholzSteps limitOrdinal 1 ≤ treeNumber n} 2 := by
  refine ⟨by simp [hardy_endpoint_one, treeNumber_two], fun n hn => ?_⟩
  by_contra! small
  interval_cases n <;> simp [hardy_endpoint_one, treeNumber_zero, treeNumber_one] at hn

/-- Strict monotonicity of `H_Λ` follows immediately from interleaving with `TREE`,
without using the Bachmann property. -/
theorem hardy_endpoint_strictMono : StrictMono (hardy buchholzSteps limitOrdinal) := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => simp [hardy_endpoint_zero, hardy_endpoint_one]
  | succ i =>
    have h := adjacent_hardy_inputs (n := i + 3) (by omega)
    exact h.1.trans h.2

end
end TreeLean.FDW
