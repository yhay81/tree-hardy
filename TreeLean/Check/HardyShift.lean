import TreeLean.Semantic.Lower

/-! # Uniformly shifting fundamental sequences

Dropping the first `c` entries of each limit row translates the Hardy clock by `c`.
The endpoint separation then determines exactly which inputs pass a given TREE value.
-/

namespace TreeLean.FDW

/-- Shift the index of each fundamental sequence by the same constant. -/
def LimitSteps.shift (s : LimitSteps) (c : ℕ) : LimitSteps where
  bracket a n := s.bracket a (n + c)
  lt a ha n := s.lt a ha (n + c)

/-- Translating the initial input translates every input along the Hardy computation. -/
theorem hardy_shift (s : LimitSteps) (c : ℕ) (a : Ordinal.{0}) (x : ℕ) :
    hardy (s.shift c) a x + c = hardy s a (x + c) := by
  induction a using Ordinal.limitRecOn generalizing x with
  | zero => simp
  | add_one a ih =>
    rw [hardy_succ, hardy_succ, ih]
    congr 1
    omega
  | limit a ha ih =>
    rw [hardy_limit _ ha, hardy_limit s ha]
    exact ih _ (s.lt a ha (x + c)) x

end TreeLean.FDW

namespace TreeLean.Semantic
open Ordinal TreeLean.FDW TreeLean.Theta

/-- Uniform index shifts give the same TREE cut after translating the input. -/
theorem treeNumber_lt_shifted_endpoint_iff {n : ℕ} (hn : 3 ≤ n) (c x : ℕ) :
    treeNumber n < hardy (semSteps.shift c) limitOrdinal x ↔ n - 1 ≤ x + c := by
  have shift := hardy_shift semSteps c limitOrdinal x
  constructor
  · intro h
    by_contra! hlt
    have ht := treeNumber_strictMono.monotone (show x + c + 2 ≤ n by omega)
    have lower := hardy_lt_TREE_add_two (x + c)
    omega
  · intro hx
    let m := x + c
    have hm : 2 ≤ m := by dsimp [m]; omega
    have htree := treeNumber_strictMono.monotone (show n ≤ m + 1 by dsimp [m]; omega)
    have hsize : m + 1 ≤ treeNumber (m + 1) := treeNumber_strictMono.id_le _
    have hdiag := fgh_mono_level (i := 1) (j := treeNumber (m + 1)) (z := treeNumber (m + 1))
      (by omega) (by omega)
    rw [fgh_one, ← omega_omega_eval] at hdiag
    have gap : hardy semSteps (ω ^ (ω : Ordinal.{0})) (treeNumber (m + 1)) <
        hardy semSteps limitOrdinal m := by
      rw [hardy_limit _ (eps_limit top_epsilon), sem_top]
      simpa using ackermann_treeNumber_lt_hardy_level (n := m + 1) (x := m) (by omega) hm
    change hardy (semSteps.shift c) limitOrdinal x + c = hardy semSteps limitOrdinal m at shift
    have : c ≤ m := Nat.le_add_left _ _
    omega

/-- For all the smaller inputs the shifted endpoint is strictly below TREE as well. -/
theorem least_input_shifted_endpoint {n : ℕ} (hn : 3 ≤ n) (c : ℕ) :
    IsLeast {x : ℕ | treeNumber n ≤ hardy (semSteps.shift c) limitOrdinal x} (n - 1 - c) := by
  refine ⟨((treeNumber_lt_shifted_endpoint_iff hn c _).2 (by omega)).le, ?_⟩
  intro x hx
  change treeNumber n ≤ hardy (semSteps.shift c) limitOrdinal x at hx
  by_contra! h
  have ht := treeNumber_strictMono.monotone (show x + c + 2 ≤ n by omega)
  have lower := hardy_lt_TREE_add_two (x + c)
  have shift := hardy_shift semSteps c limitOrdinal x
  omega

end TreeLean.Semantic
