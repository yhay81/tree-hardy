import TreeLean.C.WeakTreeComparison

/-! # Iterating the input comparison at successive arities

Each additional cap costs three norm units and removes two exponentials
from the bound on the remaining parameter. We stop when that parameter is
at most one, before passing to the small Veblen ordinal. -/

namespace TreeLean.C.OneLabel

private theorem clog_lt {n : ℕ} (hn : 1 < n) : Nat.clog 2 n < n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := m)))

/-- Binary iterated logarithm, counting ceiling logarithms down to 1.
Both 0 and 1 have height zero. -/
def logStar (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 0 else logStar (Nat.clog 2 n) + 1
termination_by n
decreasing_by exact clog_lt (by omega)

/-- Equivalently, the height is the least number of binary exponentials
starting from 1 that reach the input. -/
theorem logStar_le_iff (n h : ℕ) :
    logStar n ≤ h ↔ n ≤ (fun a : ℕ => 2^a)^[h] 1 := by
  induction h generalizing n with
  | zero =>
    rw [logStar]
    split <;> simp_all
  | succ h ih =>
    rw [logStar, Function.iterate_succ_apply']
    split
    · have := Nat.one_le_two_pow (n := (fun a : ℕ => 2^a)^[h] 1)
      exact iff_of_true (by omega) (by omega)
    · rw [Nat.succ_le_succ_iff, ih, Nat.clog_le_iff_le_pow (by decide)]

theorem padT_mono {q r : ℕ} (h : q ≤ r) : padT q ≤ padT r := by
  unfold padT padΛ
  gcongr

/-- The padding available at scale `m` covers an inner parameter up to
`2^(2^m)`. The estimate is independent of the arity. -/
theorem pad_cost {n m : ℕ} (hn : n ≤ 2^(2^m)) :
    7 * padT (128*(n+2)) ≤ 2^(128*(m+2)) := by
  have hpow := Nat.one_le_two_pow (n := 2^m)
  have hlog : Nat.log 2 (128*(n+2)+1) ≤ 2^m+9 := calc
    _ ≤ Nat.log 2 (2^(2^m+9)) := by
      apply Nat.log_mono_right
      rw [pow_add]
      norm_num
      omega
    _ = _ := Nat.log_pow (by decide : 1 < 2) _
  have hpad := padT_le (128*(n+2))
  calc
    7 * padT (128*(n+2)) ≤ 2^(m+22) := by
      rw [pow_add]
      norm_num
      have := Nat.one_le_two_pow (n := m)
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- After `r` arity increases, any parameter bounded by a tower of height
`2*r` over `m` can be replaced by `m` in the padding exponent. -/
theorem capLength_iterate (r k n m : ℕ) (hn : n ≤ (fun a : ℕ => 2^a)^[2*r] m) :
    capLength k (128*(n+2)) ≤ capLength (k+r) (128*(m+2)) := by
  induction r generalizing k n with
  | zero =>
    change n ≤ m at hn
    apply Gc_mono_x
    have := padT_mono (show 128*(n+2) ≤ 128*(m+2) by omega)
    omega
  | succ r ih =>
    let s := (fun a : ℕ => 2^a)^[2*r] m
    have hns : n ≤ 2^(2^s) := by
      rw [Nat.mul_succ, Nat.add_comm (2*r) 2, Function.iterate_add_apply] at hn
      exact hn
    have step := capLength_step k (128*(n+2)) (128*(s+2)) (by have := pad_cost hns; omega)
    rw [show k+(r+1) = (k+1)+r by omega]
    exact step.trans (ih (k+1) s le_rfl)

/-- Each pair of tower levels uses one arity increase. The terminal padding
is the fixed value `padT 384 = 235650`. -/
theorem residualUpper_le_logStar_pairs (N : ℕ) :
    residualUpper N ≤ svoLength (3*N + 3*((logStar N+1)/2) + 235665) := by
  let r := (logStar N+1)/2
  have hN := (logStar_le_iff N (2*r)).1 (by dsimp [r]; omega)
  have h := (residualUpper_le_first N).trans (capLength_iterate r (N+2) N 1 hN)
  have htop := Mt_two_lt_levelBase 0 (cap_lt_svo (N+2+r))
  apply h.trans
  unfold capLength svoLength
  apply (Gc_mono_right 7 _ 0 htop).trans
  apply Gc_mono_x
  have hpad : padT (128*(1+2)) = 235650 := by decide
  rw [hpad]
  dsimp [r]
  omega

/-- An integer choice of constants for the correction `A*logStar N + B`. -/
theorem residualUpper_le_logStar (N : ℕ) :
    residualUpper N ≤ svoLength (3*N + 2*logStar N + 235666) := by
  apply (residualUpper_le_logStar_pairs N).trans
  apply Gc_mono_x
  omega

end TreeLean.C.OneLabel
