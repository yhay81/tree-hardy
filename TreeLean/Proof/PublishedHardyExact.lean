import TreeLean.Proof.PublishedHardyDiagonal
import TreeLean.Proof.PublishedHardyStartup
import TreeLean.Proof.PublishedHardyFirstMember

/-! Numerical bounds on the least input for the concrete endpoint hierarchy. -/

namespace TreeLean.FDW
open Ordinal Order OrdinaryDiagonal PublishedHardy Codes
noncomputable section

/-- Two additional labels suffice at every input, including zero and one. -/
theorem hardy_lt_TREE_add_two (i : ℕ) : hardy buchholzSteps limitOrdinal i < treeNumber (i+2) := by
  match i with
  | 0 => simp only [Nat.zero_add,hardy_endpoint_zero,treeNumber_two]; decide
  | 1 =>
    rw [hardy_endpoint_one]
    exact (by decide : 2 < 3).trans_le (treeNumber_two ▸ treeNumber_le_succ 2)
  | k+2 => exact Startup.lower _ (by omega)

/-- The concrete lower bound starts exactly at two, using natural subtraction. -/
theorem hardy_lower_iff (n : ℕ) :
    hardy buchholzSteps limitOrdinal (n-2) < treeNumber n ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra! small
    interval_cases n <;> simp_all [hardy_endpoint_zero,treeNumber_zero,treeNumber_one]
  · intro h
    simpa only [Nat.sub_add_cancel h] using hardy_lt_TREE_add_two (n-2)

/-- For n at least two, the least input reaching `TREE(n)` is at least `n - 1`,
and equals `n - 1` whenever `H_Λ(n - 1)` already covers `TREE(n)`. -/
theorem least_hardy_pred_iff {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {i | treeNumber n ≤ hardy buchholzSteps limitOrdinal i} (n-1) ↔
      treeNumber n ≤ hardy buchholzSteps limitOrdinal (n-1) := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun i hi => ?_⟩⟩
  by_contra! small
  exact (hardy_lt_TREE_add_two i).not_ge
    ((treeNumber_strictMono.monotone (by omega : i+2 ≤ n)).trans hi)

end
end TreeLean.FDW
