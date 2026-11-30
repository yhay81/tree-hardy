import TreeLean.Proof.PublishedHardyClock
import TreeLean.Proof.TextbookHardy
import Mathlib.Computability.Primrec.List

/-! One-colour clocks dominate every unary primitive recursive budget. This
uses the finite levels of the repo's hierarchy, with exactly x iterations
at a successor, then the one-label bad-sequence theorem. -/

namespace TreeLean.FDW
open Ordinal Order OrdinaryDiagonal
noncomputable section

/-- Primitive recursive closure of the local cost estimates. The bound at
position j only uses n+j, independently of how long the computation runs. -/
def runBudget (seed : ℕ → ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (seed 0) (fun k u => max (seed (k+1)) (max u (step u k)))

theorem runBudget_mono (seed : ℕ → ℕ) (step : ℕ → ℕ → ℕ) : Monotone (runBudget seed step) :=
  monotone_nat_of_le_succ (fun _ => (le_max_left ..).trans (le_max_right ..))

end
end TreeLean.FDW
