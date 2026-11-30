import TreeLean.C.VariableTowerComparison

/-! # Tower heights for the number of iterations of log-star -/

namespace TreeLean.C.OneLabel

/-- A height-`h` tower of binary exponentials, starting at one. -/
def binaryTower (h : ℕ) : ℕ := (fun a : ℕ => 2^a)^[h] 1

theorem binaryTower_zero : binaryTower 0 = 1 := rfl

theorem binaryTower_succ (h : ℕ) : binaryTower (h+1) = 2^(binaryTower h) :=
  Function.iterate_succ_apply' _ _ _

theorem binaryTower_strictMono : StrictMono binaryTower :=
  strictMono_nat_of_lt_succ fun h => by rw [binaryTower_succ]; exact Nat.lt_two_pow_self

/-- The height of a tower is strictly smaller than its value. -/
theorem height_lt_binaryTower (h : ℕ) : h < binaryTower h := by
  change h+1 ≤ binaryTower h
  simpa only [Nat.add_zero, binaryTower_zero] using binaryTower_strictMono.add_le_nat h 0

theorem two_pow_le_binaryTower (n : ℕ) : 2^n ≤ binaryTower n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [binaryTower_succ]
    exact Nat.pow_le_pow_right (by decide) (height_lt_binaryTower n)

/-- The depth counts the least number of applications of `binaryTower`
to one needed to reach the input. -/
theorem logStarDepth_le_iff (n h : ℕ) :
    logStarDepth n ≤ h ↔ n ≤ binaryTower^[h] 1 := by
  induction h generalizing n with
  | zero =>
    rw [logStarDepth]
    split <;> simp_all
  | succ h ih =>
    rw [logStarDepth, Function.iterate_succ_apply']
    split
    · have := height_lt_binaryTower (binaryTower^[h] 1)
      exact iff_of_true (by omega) (by omega)
    · rw [Nat.succ_le_succ_iff, ih]
      exact logStar_le_iff n _

end TreeLean.C.OneLabel
