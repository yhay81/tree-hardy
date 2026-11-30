import TreeLean.C.FiniteLabelOffset
import TreeLean.C.LogStarComparison

/-!
# A log-star correction at every finite label count

Fix `k+1` labels and the residual upper bound `U(N)`. At level `k` one more
cap argument costs `k+3` norm units. As in the one-label case, each arity
increase lets the padding exponent drop by two binary exponentials. Starting
from the clock input `W = (k+4)(N+4)` and stopping at parameter one gives

```text
U(N) ≤ H((k+3)(N+6) + (k+3)⌈log* W / 2⌉ + 235650),
U(N) ≤ H((k+3)(N+7) + (k+3)⌊log*(N+k+8) / 2⌋ + 235650).
```

The obstruction in `FiniteLabelOffset` shows that the excess over `(k+3)N`
must still tend to infinity.
-/

namespace TreeLean.C.FiniteLabel
open Ordinal OneLabel

noncomputable section

/-- Length available below two copies of the level-`k` cap of arity `d+1`,
with enough spare norm to run the padding of exponent `q`. -/
def capLength (k d q : ℕ) := Gc 7 ((k+3)*(d+3) + padT q) 0 ((Mt (cap k d)).repr*2)

/-- One more argument of the cap costs `k+3` norm units. -/
theorem capLength_step (k d q r : ℕ) (h : padT q ≤ (k+3) + padT r + 2^r/7) :
    capLength k d q ≤ capLength k (d+1) r := by
  have hp := paid_step (cap_nf k (d+1)) (Mt_two_le (cap_lt_next k d))
    (X := (k+3)*(d+1+3)+padT r) (Y := (k+3)*(d+3)+padT q) (Q := r)
    (by rw [Mt_cap, cap_norm]) (by
      have : (k+3)*(d+1+3) = (k+3)*(d+3)+(k+3) := by ring
      omega)
  exact (Nat.le_add_left _ 1).trans hp

/-- After `r` arity increases, a parameter bounded by a tower of height `2r`
over `m` is replaced by `m` in the padding exponent. -/
theorem capLength_iterate (k r d n m : ℕ) (hn : n ≤ (fun a : ℕ => 2^a)^[2*r] m) :
    capLength k d (128*(n+2)) ≤ capLength k (d+r) (128*(m+2)) := by
  induction r generalizing d n with
  | zero =>
    change n ≤ m at hn
    apply Gc_mono_x
    simp only [Nat.add_zero]
    have := padT_mono (show 128*(n+2) ≤ 128*(m+2) by omega)
    omega
  | succ r ih =>
    let s := (fun a : ℕ => 2^a)^[2*r] m
    have hns : n ≤ 2^(2^s) := by
      rw [Nat.mul_succ, Nat.add_comm (2*r) 2, Function.iterate_add_apply] at hn
      exact hn
    have step := capLength_step k d (128*(n+2)) (128*(s+2)) (by have := pad_cost hns; omega)
    rw [show d+(r+1) = (d+1)+r by omega]
    exact step.trans (ih (d+1) s le_rfl)

/-- The residual upper bound enters at the cap of arity `N+4`, with padding
exponent given by the clock input. -/
theorem residualUpper_le_first (k N : ℕ) :
    residualUpper k N ≤ capLength k (N+3) (128*(clockInput k N+2)) := by
  let W := clockInput k N
  have hc : ts (cap k (N+2)) ≤ OneLabel.clock W 0 := by
    rw [cap_norm]
    apply (show (k+3)*(N+2+3) ≤ 32*(W+2) by dsimp [W, clockInput]; nlinarith).trans
    exact Nat.lt_two_pow_self.le
  have h := OneLabel.controlled_le_padded W _ (OneLabel.weakControl_le_clock W)
    (cap_nf k (N+2)) (cap_nf k (N+3)) hc (cap_lt_next k (N+2))
  simpa only [residualUpper, capLength, Mt_cap, cap_norm] using h

/-- Each pair of tower levels of the clock input uses one arity increase. -/
theorem residualUpper_le_logStar_clock (k N : ℕ) :
    residualUpper k N ≤
      hardy k ((k+3)*(N+6) + (k+3)*((logStar (clockInput k N)+1)/2) + 235650) := by
  let r := (logStar (clockInput k N)+1)/2
  have hN := (logStar_le_iff (clockInput k N) (2*r)).1 (by dsimp [r]; omega)
  have h := (residualUpper_le_first k N).trans (capLength_iterate k r (N+3) _ 1 hN)
  have htop := Mt_two_lt_levelBase k (cap_lt_level k (N+3+r))
  apply h.trans
  unfold capLength hardy
  apply (Gc_mono_right 7 _ 0 htop).trans
  apply Gc_mono_x
  have hpad : padT (128*(1+2)) = 235650 := by decide
  rw [hpad]
  have : (k+3)*(N+3+r+3) = (k+3)*(N+6) + (k+3)*((logStar (clockInput k N)+1)/2) := by
    dsimp only [r]; ring
  omega

theorem logStar_mono {m n : ℕ} (h : m ≤ n) : logStar m ≤ logStar n :=
  (logStar_le_iff m _).2 (h.trans ((logStar_le_iff n _).1 le_rfl))

/-- One binary exponential raises the height by at most one. -/
theorem logStar_le_of_le_two_pow {n m : ℕ} (h : n ≤ 2^m) : logStar n ≤ logStar m + 1 := by
  apply (logStar_le_iff n _).2
  rw [Function.iterate_succ_apply']
  exact h.trans (Nat.pow_le_pow_right (by decide) ((logStar_le_iff m _).1 le_rfl))

private theorem clockInput_le_two_pow (k N : ℕ) : clockInput k N ≤ 2^(N+k+8) := by
  unfold clockInput
  have h1 : N+4 ≤ 2^(N+4) := (Nat.lt_two_pow_self).le
  have h2 : k+4 ≤ 2^(k+4) := (Nat.lt_two_pow_self).le
  calc (k+4)*(N+4) ≤ 2^(k+4)*2^(N+4) := Nat.mul_le_mul h2 h1
    _ = 2^(N+k+8) := by rw [← pow_add]; ring_nf

/-- The same bound with the height taken of `N+k+8`. -/
theorem residualUpper_le_logStar (k N : ℕ) :
    residualUpper k N ≤ hardy k ((k+3)*(N+7) + (k+3)*(logStar (N+k+8)/2) + 235650) := by
  apply (residualUpper_le_logStar_clock k N).trans
  apply hardy_mono
  have hl := logStar_le_of_le_two_pow (clockInput_le_two_pow k N)
  have hr : (logStar (clockInput k N)+1)/2 ≤ logStar (N+k+8)/2 + 1 := by omega
  have := Nat.mul_le_mul_left (k+3) hr
  have e : (k+3)*(N+7) = (k+3)*(N+6) + (k+3) := by ring
  have e2 : (k+3)*(logStar (N+k+8)/2 + 1) = (k+3)*(logStar (N+k+8)/2) + (k+3) := by ring
  omega

/-- For `N ≥ k+8`, the height of `N` itself suffices up to one unit. -/
theorem residualUpper_le_logStar_large {k N : ℕ} (hN : k+8 ≤ N) :
    residualUpper k N ≤ hardy k ((k+3)*(N+8) + (k+3)*(logStar N/2) + 235650) := by
  apply (residualUpper_le_logStar k N).trans
  apply hardy_mono
  have h2 : 2*N ≤ 2^N := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := M)
    omega
  have hl : logStar (N+k+8) ≤ logStar N + 1 :=
    logStar_le_of_le_two_pow ((show N+k+8 ≤ 2*N by omega).trans h2)
  have hr : logStar (N+k+8)/2 ≤ logStar N/2 + 1 := by omega
  have := Nat.mul_le_mul_left (k+3) hr
  have e : (k+3)*(N+8) = (k+3)*(N+7) + (k+3) := by ring
  have e2 : (k+3)*(logStar N/2 + 1) = (k+3)*(logStar N/2) + (k+3) := by ring
  omega

end
end TreeLean.C.FiniteLabel
