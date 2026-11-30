import TreeLean.C.LogStarComparison
import TreeLean.C.ConstantOffset
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Data.Nat.Sqrt

/-! # Variable-height towers inside one increase of cap arity

A pair of copies of `ω^3` can exponentiate its input. We concatenate enough
pairs to realize a tower with the prescribed height, while remaining below
the next cap. This replaces a parameter by its entire binary log-star in
one arity increase. -/

namespace TreeLean.C.OneLabel
open Ordinal Filter Asymptotics

private abbrev exp₂ (n : ℕ) := 2^n
private def allowance (n : ℕ) := 520000 + 32*n

/-- Length below two copies of a cap with a given extra norm allowance. -/
noncomputable def capBudgetLength (k budget : ℕ) :=
  Gc 7 (budget + ts (cap k)) 0 ((cap k).repr * 2)

/-- Length below two copies of the cap, reserving a linear allowance for
blocks that generate a tower of variable height. -/
noncomputable def towerCapLength (k n : ℕ) :=
  capBudgetLength k (allowance n)

theorem exponential_block (m X : ℕ) (hX : 500000 + m/8 ≤ X) :
    2^m ≤ Gc 7 X 0 ((Mt VT.zero).repr * 2) := by
  have hp := padT_le m
  have hl := Nat.log_mono_right (b := 2) (show m+1 ≤ m+3 by omega)
  have := log_lin m
  apply (pad_big (X := X) (i := 0) (Q := m) (by omega)).trans
  apply Gc_mono_right
  rw [← le_two_mul]
  exact (omega3_le_Mt _).trans (le_add_right le_rfl)

private theorem seed_gap (h : ℕ) : exp₂^[h] 1 + 24 ≤ exp₂^[h] 32 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ih
    rw [pow_add] at hh
    have := Nat.one_le_two_pow (n := exp₂^[h] 1)
    dsimp only [exp₂] at *
    omega

private theorem blocks_below_cap (h k : ℕ) :
    (cpy (Mt VT.zero) (2*(h+1))).repr ≤ (cap k).repr := by
  have h01 : VT.one.repr = VT.zero.repr + 1 := by rw [repr_one1,repr_zero,zero_add]
  have hone : VT.one.repr < (cap k).repr := by
    rw [repr_one1]; exact one_lt_omega0.trans_le (omega_le_of_eps (cap_fix k))
  have htop := Mt_two_le hone
  rw [Mt_cap, ← le_two_mul] at htop
  exact (cpy_Mt_lt_succ h01 _).le.trans ((le_add_right le_rfl).trans htop)

/-- A descent of length at least `7*x` below the next cap pays for the old
allowance `x`. The construction of that descent can be chosen separately. -/
theorem capBudgetLength_step (k x y : ℕ) (q : VT) (hq : q.repr ≤ (cap (k+1)).repr)
    (hpay : 7*x ≤ Gc 7 y 0 q.repr) :
    capBudgetLength k x ≤ capBudgetLength (k+1) y := by
  let p := cap (k+1)
  let L := Gc 7 y 0 q.repr
  let X := y + ts p
  have hc := Gc_compose (c := 7) (x := y) (i := 0) (q := q) (cap_nf (k+1)) (by rfl) hq
  change L + Gc 7 X (0+L) p.repr ≤ Gc 7 X 0 (p.repr+q.repr) at hc
  have hord := Mt_two_le (cap_lt_next k)
  simp only [Mt_cap] at hord
  have hx : x + ts (cap k) ≤ X + L/7 := by
    change 7*x ≤ L at hpay
    dsimp only [X,p]
    rw [cap_norm,cap_norm]
    omega
  calc
    capBudgetLength k x ≤ Gc 7 (X + L/7) 0 p.repr :=
      (Gc_mono_x 7 0 hx _).trans (Gc_mono_right 7 _ 0 hord)
    _ ≤ Gc 7 X (0+L) p.repr := Gc_after (by decide) _
    _ ≤ Gc 7 X 0 (p.repr+q.repr) := (Nat.le_add_left _ _).trans hc
    _ ≤ capBudgetLength (k+1) y := Gc_mono_right 7 X 0 (by
      rw [← le_two_mul]
      exact add_le_add_right hq _)

/-- At the end of the compression, the cap norm and its remaining allowance
give an input to the canonical comparison at the small Veblen ordinal. -/
theorem capBudgetLength_le_svoLength (k x : ℕ) :
    capBudgetLength k x ≤ svoLength (3*k + 9 + x) := by
  apply (Gc_mono_right 7 _ 0 (β := (cap k).repr*2) (β' := levelBase 1 0)
    (by simpa only [Mt_cap] using Mt_two_lt_levelBase 0 (cap_lt_svo k))).trans
  apply Gc_mono_x
  rw [cap_norm]
  omega

/-- One cap arity increase absorbs a tower of any height `h`. Its cost
apart from the cap norm is linear in `h`, uniformly in `k` and `n`. -/
theorem towerCap_step (k n h : ℕ) (hn : n ≤ (fun a : ℕ => 2^a)^[h] 1) :
    towerCapLength k n ≤ towerCapLength (k+1) h := by
  let q := cpy (Mt VT.zero) (2*(h+1))
  let L := Gc 7 (allowance h) 0 q.repr
  have ht := ts_Mt NF_zero
  rw [show ts VT.zero = 0 by rw [ts]] at ht
  have big : exp₂^[h+1] 32 ≤ L :=
    blocks NF_zero exponential_block h 32 (allowance h) (by
      unfold allowance
      have := Nat.mul_le_mul_left (2*h) ht
      omega)
  have hpay : 7*allowance n ≤ L := by
    apply le_trans _ big
    rw [Function.iterate_succ_apply']
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (seed_gap h)
    rw [pow_add] at hh
    have := Nat.lt_two_pow_self (n := exp₂^[h] 1)
    change n ≤ exp₂^[h] 1 at hn
    unfold allowance
    change 7*(520000+32*n) ≤ 2^(exp₂^[h] 32)
    omega
  exact capBudgetLength_step k _ _ q (blocks_below_cap h (k+1)) hpay

/-- Initial cap and allowance for the explicit residual upper bound. -/
theorem residualUpper_le_towerCap (N : ℕ) :
    residualUpper N ≤ capBudgetLength (N+2) (520000 + 32*N) := by
  apply (residualUpper_le_first N).trans
  unfold capLength capBudgetLength
  rw [Mt_cap, cap_norm]
  apply Gc_mono_x
  have hlog : Nat.log 2 (128*(N+2)+1) ≤ Nat.log 2 (N+3) + 7 := by
    rw [← log_mul_two_pow (N+3) (by omega) 7]
    apply Nat.log_mono_right
    omega
  have := padT_le (128*(N+2))
  have := log_lin N
  omega

private theorem height_le_tower (h : ℕ) : h+1 ≤ exp₂^[h] 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans_lt Nat.lt_two_pow_self

private theorem logStar_lt {n : ℕ} (hn : 1 < n) : logStar n < n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact Nat.lt_succ_of_le ((logStar_le_iff _ _).2 (height_le_tower m))

/-- Number of applications of binary log-star until the value is at most one. -/
def logStarDepth (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 0 else logStarDepth (logStar n) + 1
termination_by n
decreasing_by exact logStar_lt (by omega)

/-- The terminal allowance is `520032` and the first cap costs `3*N+15`. -/
def variableCorrection (N : ℕ) := 3*logStarDepth N + 520047

/-- Starting at any arity, iterated log-star compression ends with the
allowance at parameter one. -/
theorem towerCap_finish (n k : ℕ) :
    towerCapLength k n ≤ svoLength (3*k + 9 + 3*logStarDepth n + 520032) := by
  by_cases hn : n ≤ 1
  · rw [logStarDepth, dite_eq_left hn]
    apply (capBudgetLength_le_svoLength k (allowance n)).trans
    apply Gc_mono_x
    unfold allowance
    omega
  · have step := towerCap_step k n (logStar n) ((logStar_le_iff n _).1 le_rfl)
    apply step.trans
    rw [logStarDepth, dite_eq_right hn]
    have h := towerCap_finish (logStar n) (k+1)
    exact h.trans (Gc_mono_x 7 0 (by omega) _)
termination_by n
decreasing_by exact logStar_lt (by omega)

/-- Unrestricted one-label residuals admit the correction obtained by
iterating log-star itself. -/
theorem residualUpper_le_variableCorrection (N : ℕ) :
    residualUpper N ≤ svoLength (3*N + variableCorrection N) := by
  apply (residualUpper_le_towerCap N).trans
  apply (towerCap_finish N (N+2)).trans
  apply Gc_mono_x
  unfold variableCorrection
  omega

/-- The proposed correction tends to infinity, as required by the
fixed-offset obstruction. -/
theorem variableCorrection_tendsto : Tendsto variableCorrection atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro b
  obtain ⟨M,hM⟩ := correction_must_diverge (N₀ := 0)
    (fun N _ => residualUpper_le_variableCorrection N) b
  exact ⟨M,fun N hn => (hM N hn).le⟩

private theorem logStar_tendsto : Tendsto logStar atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro b
  refine ⟨exp₂^[b] 1 + 1,fun n hn => ?_⟩
  by_contra! h
  have := (logStar_le_iff n b).1 h.le
  change n ≤ exp₂^[b] 1 at this
  omega

private theorem depth_le_self (n : ℕ) : logStarDepth n ≤ n := by
  rw [logStarDepth]
  split
  · omega
  · have := depth_le_self (logStar n)
    have := logStar_lt (n := n) (by omega)
    omega
termination_by n
decreasing_by exact logStar_lt (by omega)

private theorem depth_le_logStar (n : ℕ) : logStarDepth n ≤ logStar n + 1 := by
  rw [logStarDepth]
  split
  · omega
  · exact Nat.add_le_add_right (depth_le_self _) 1

theorem logStar_le_sqrt (n : ℕ) : logStar n ≤ n.sqrt + 4 := by
  have sq (r : ℕ) : (r+4)^2 ≤ 2^(r+4) := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [show r+1+4 = (r+4)+1 by omega, pow_succ 2]
      calc
        (r+4+1)^2 ≤ (r+4)^2 * 2 := by nlinarith [Nat.zero_le (r*r)]
        _ ≤ 2^(r+4) * 2 := Nat.mul_le_mul_right 2 ih
  apply (logStar_le_iff ..).2
  let r := n.sqrt
  change n ≤ exp₂^[r+4] 1
  rw [Function.iterate_succ_apply']
  have hr : r+4 ≤ exp₂^[r+3] 1 := height_le_tower (r+3)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr)
  apply le_trans _ (sq r)
  have hn : n < (r+1)^2 := Nat.lt_succ_sqrt' n
  nlinarith

/-- The full correction, including the terminal constant, is little-o of
the binary iterated logarithm as the original input tends to infinity. -/
theorem variableCorrection_isLittleO :
    (fun n : ℕ => (variableCorrection n : ℝ)) =o[atTop] (fun n => (logStar n : ℝ)) := by
  apply isLittleO_iff_nat_mul_le.2
  intro m
  let b := 520065*m + 3*m + 1
  filter_upwards [logStar_tendsto.eventually_ge_atTop (b*b)] with n hn
  have hs : b ≤ (logStar n).sqrt := Nat.le_sqrt.2 hn
  have hd : logStarDepth n ≤ (logStar n).sqrt + 6 := by
    rw [logStarDepth]
    split
    · omega
    · have := depth_le_logStar (logStar n)
      have := logStar_le_sqrt (logStar n)
      omega
  have hg : variableCorrection n ≤ 3*(logStar n).sqrt + 520065 := by
    unfold variableCorrection; omega
  have hsmall : 520065*m ≤ (logStar n).sqrt := by dsimp [b] at hs; omega
  have hcoef : 3*m+1 ≤ (logStar n).sqrt := by dsimp [b] at hs; omega
  have hnat : m * variableCorrection n ≤ logStar n := calc
    _ ≤ m * (3*(logStar n).sqrt + 520065) := Nat.mul_le_mul_left _ hg
    _ ≤ (3*m+1) * (logStar n).sqrt := by nlinarith
    _ ≤ (logStar n).sqrt * (logStar n).sqrt := Nat.mul_le_mul_right _ hcoef
    _ ≤ _ := Nat.sqrt_le _
  simp only [Real.norm_natCast]
  exact_mod_cast hnat

end TreeLean.C.OneLabel
