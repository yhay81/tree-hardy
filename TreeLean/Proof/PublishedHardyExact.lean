import TreeLean.Proof.PublishedHardyDiagonal
import TreeLean.Proof.PublishedHardyStartup
import TreeLean.Proof.PublishedHardyFirstMember
import TreeLean.Proof.PublishedHardyPrecision

/-! Numerical bounds on the least input for the concrete endpoint hierarchy.
The two historical implications at the end take a premise refuted by
`not_bachmann_below_endpoint`. -/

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

/-- This bound on the minimum uses TREE monotonicity and requires no Hardy
input monotonicity. -/
theorem least_hardy_input_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ x, IsLeast {i | treeNumber n ≤ hardy buchholzSteps limitOrdinal i} x ∧
      n-1 ≤ x ∧ x ≤ 3*n+16 := by
  classical
  have hi := (ordinary_TREE_lt_buchholz hn).le
  have ex : ∃ i, treeNumber n ≤ hardy buchholzSteps limitOrdinal i := ⟨_,hi⟩
  let x := Nat.find ex
  have hx : treeNumber n ≤ hardy buchholzSteps limitOrdinal x := Nat.find_spec ex
  refine ⟨x,⟨hx,fun _ h => Nat.find_min' ex h⟩,?_,Nat.find_min' ex hi⟩
  by_contra! small
  exact (hardy_lt_TREE_add_two x).not_ge
    ((treeNumber_strictMono.monotone (by omega : x+2 ≤ n)).trans hx)

/-- For n at least two the only remaining pointwise comparison needed for
the proposed exact minimum is coverage at n−1 itself. -/
theorem least_hardy_pred_iff {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {i | treeNumber n ≤ hardy buchholzSteps limitOrdinal i} (n-1) ↔
      treeNumber n ≤ hardy buchholzSteps limitOrdinal (n-1) := by
  obtain ⟨x,hx,lo,_⟩ := least_hardy_input_bounds hn
  exact ⟨fun h => h.1, fun h => ⟨h,fun _ hi => lo.trans (hx.2 hi)⟩⟩

end
end TreeLean.FDW
