import TreeLean.Proof.FGH
import TreeLean.Proof.Levels
import TreeLean.Proof.ONoteTree
import TreeLean.Proof.Descent
import TreeLean.Proof.Invariants
import Mathlib.Tactic.IntervalCases
import TreeLean.C.OrdinaryGrowth

/-! # Hardy evaluation with a stationary clock at limits

The recursion is Definition 10.1 of Fernández-Duque and Weiermann (2024).
Below `ω^ω` Lemma 6.9 gives an explicit machine on Cantor sums. Its stack
is stored least exponent first, so the rightmost summand is popped first.
-/

namespace TreeLean.FDW
open Ordinal Order

structure LimitSteps where
  bracket : Ordinal.{0} → ℕ → Ordinal.{0}
  lt : ∀ a, IsSuccLimit a → ∀ n, bracket a n < a

noncomputable def hardy (s : LimitSteps) (a : Ordinal.{0}) : ℕ → ℕ :=
  a.limitRecOn (motive := fun _ => ℕ → ℕ) id (fun _ f n => f (n+1))
    (fun a ha ih n => ih _ (s.lt a ha n) n)

@[simp] theorem hardy_zero (s : LimitSteps) (n : ℕ) : hardy s 0 n = n := by
  simp [hardy]

theorem hardy_succ (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) :
    hardy s (a+1) n = hardy s a (n+1) := by simp [hardy]

theorem hardy_limit (s : LimitSteps) {a : Ordinal.{0}} (ha : IsSuccLimit a) (n : ℕ) :
    hardy s a n = hardy s (s.bracket a n) n := by
  simp [hardy, ha]

theorem le_hardy (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) : n ≤ hardy s a n := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simp
  | add_one a ih => rw [hardy_succ]; exact (Nat.le_succ n).trans (ih _)
  | limit a ha ih => rw [hardy_limit s ha]; exact ih _ (s.lt _ ha _) _

end TreeLean.FDW
