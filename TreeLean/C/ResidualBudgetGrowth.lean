import TreeLean.C.IteratedResidual

/-! # Growth of the numerical control for one-label residuals

One double exponential bounds one update, including the normal-form norm.
The estimate is uniform in the index and can be iterated. -/

namespace TreeLean.C.OneLabel

private theorem small_factor (b : ℕ) : 2*b+16 ≤ 2^(b+8) := by
  have := Nat.lt_two_pow_self (n := b)
  rw [pow_add]
  norm_num
  omega

/-- A product bound before conversion to a normal form. -/
theorem step_estimate {K b h : ℕ} (hK : K ≤ b) (hh : h ≤ b) :
    stepBudget K h ≤ 2^(4*(b+8)^2) := by
  let A := 2^(b+8)
  have hA := small_factor b
  change 2*b+16 ≤ A at hA
  have aux (j : ℕ) (hj : j ≤ b) : stepBudget K j ≤ (A^4)^(j+1) := by
    induction j with
    | zero =>
      simp only [stepBudget, zero_add, pow_one]
      exact Nat.succ_le_of_lt (by dsimp [A]; positivity)
    | succ j ih =>
      have hi := ih (by omega)
      let v := (A^4)^(j+1)
      have hv : 1 ≤ v := Nat.succ_le_of_lt (by dsimp [v,A]; positivity)
      have hsum : K + stepBudget K j + 5 ≤ A*v := calc
        _ ≤ (K+5)*v + v := by
          have := Nat.mul_le_mul_left (K+5) hv
          change stepBudget K j ≤ v at hi
          omega
        _ = (K+6)*v := by ring
        _ ≤ A*v := Nat.mul_le_mul_right _ (by omega)
      rw [stepBudget, pow_succ (A^4) (j+1)]
      calc
        _ ≤ A^3 * (A*v) := Nat.mul_le_mul
          (Nat.pow_le_pow_left (by omega) _) hsum
        _ = v * A^4 := by ring
  apply (aux h hh).trans
  dsimp [A]
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_left (b+8) hh]

theorem form_estimate (s : ℕ) : formBudget s ≤ 2^(4*(s+8)^2) := by
  let A := 2^(s+8)
  have hA := small_factor s
  change 2*s+16 ≤ A at hA
  have aux (j : ℕ) (hj : j ≤ s) : formBudget j ≤ (A^4)^(j+1) := by
    induction j with
    | zero =>
      simp only [formBudget, zero_add, pow_one]
      exact Nat.succ_le_of_lt (by dsimp [A]; positivity)
    | succ j ih =>
      have hi := ih (by omega)
      let v := (A^4)^(j+1)
      have hv : 1 ≤ v := Nat.succ_le_of_lt (by dsimp [v,A]; positivity)
      change formBudget j ≤ v at hi
      rw [formBudget, pow_succ (A^4) (j+1)]
      have h16 : 32 ≤ A := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 5 ≤ s+8 by omega)
      calc
        _ ≤ 16 * A^2 * (2*v) := Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
        _ = (32*A^2)*v := by ring
        _ ≤ (A*A^2)*v := by gcongr
        _ ≤ (A*A^2*A)*v := by
          have := Nat.mul_le_mul_left (A*A^2) (show 1 ≤ A by omega)
          exact Nat.mul_le_mul_right _ (by simpa using this)
        _ = v*A^4 := by ring
  apply (aux s le_rfl).trans
  dsimp [A]
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

/-- Exponent used to bound one residual update. -/
def growthExponent (b : ℕ) := 16*(b+16)^2

/-- Uniform bound for the next constructor count, image cost and term norm. -/
def nextBound (b : ℕ) := 2^(2^(growthExponent b))

theorem one_update {b K h : ℕ} (hK : K ≤ b) (hh : h ≤ b) :
    stepBudget K h ≤ nextBound b ∧ formBudget (stepBudget K h) ≤ nextBound b := by
  let e := 4*(b+8)^2
  let a := 2^e
  have hd : stepBudget K h ≤ a := step_estimate hK hh
  have ha : 8 ≤ a := by
    change 2^(3:ℕ) ≤ 2^e
    apply Nat.pow_le_pow_right (by decide)
    dsimp [e]; nlinarith
  have hex : 4*(stepBudget K h+8)^2 ≤ 2^(growthExponent b) := calc
    _ ≤ 4*(2*a)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^(4+e*2) := by simp only [pow_add, pow_mul]; dsimp [a]; ring
    _ ≤ _ := by apply Nat.pow_le_pow_right (by decide); dsimp [e,growthExponent]; nlinarith
  constructor
  · change stepBudget K h ≤ 2^(2^growthExponent b)
    apply hd.trans
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.lt_two_pow_self (n := growthExponent b)
    have : e ≤ growthExponent b := by dsimp [e,growthExponent]; nlinarith
    omega
  · exact (form_estimate _).trans (Nat.pow_le_pow_right (by decide) hex)

def seedBound (N : ℕ) := 2^(32*(N+2))

def clock (N : ℕ) : ℕ → ℕ
  | 0 => seedBound N
  | i+1 => nextBound (clock N i)

def weakBudget (N i : ℕ) := budgets (firstBudget (N+1)) (fun j => N+j+2) i

/-- The control used in the residual upper bound. -/
def weakControl (N i : ℕ) := formBudget (weakBudget N (i+1)).constructors

theorem budget_invariant_from (N : ℕ) (seed : Budget)
    (start : seed.constructors ≤ clock N 0 ∧ seed.factor * (N+0+3) ≤ clock N 0) (i : ℕ) :
    let p := budgets seed (fun j => N+j+2) i
    p.constructors ≤ clock N i ∧ p.factor * (N+i+3) ≤ clock N i := by
  induction i with
  | zero => exact start
  | succ i ih =>
    let p := budgets seed (fun j => N+j+2) i
    let b := clock N i
    have hk : p.constructors ≤ b := ih.1
    have hl : p.factor*(N+i+3) ≤ b := ih.2
    have hh : p.factor*(N+i+2) ≤ b := (Nat.mul_le_mul_left p.factor (by omega)).trans hl
    refine ⟨(one_update hk hh).1, ?_⟩
    change 8*p.factor*(N+(i+1)+3) ≤ 2^(2^(growthExponent b))
    have hfactor : p.factor*(N+(i+1)+3) ≤ 2*(p.factor*(N+i+3)) := by
      calc
        _ ≤ p.factor*(2*(N+i+3)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have hg : 16*b ≤ growthExponent b := by dsimp [growthExponent]; nlinarith
    have hpow := (Nat.lt_two_pow_self (n := growthExponent b)).trans
      (Nat.lt_two_pow_self (n := 2^growthExponent b))
    rw [Nat.mul_assoc]
    omega

private theorem budget_invariant (N i : ℕ) :
    (weakBudget N i).constructors ≤ clock N i ∧
      (weakBudget N i).factor * (N+i+3) ≤ clock N i := by
  apply budget_invariant_from N (firstBudget (N+1)) _ i
  change 2^(26*(N+1)-20) ≤ 2^(32*(N+2)) ∧ 16*(N+0+3) ≤ 2^(32*(N+2))
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),
      (show 16*(N+0+3) ≤ 32*(N+2) by omega).trans (Nat.lt_two_pow_self).le⟩

theorem weakControl_le_clock (N i : ℕ) : weakControl N i ≤ clock N (i+1) := by
  obtain ⟨hk,hl⟩ := budget_invariant N i
  exact (one_update hk ((Nat.mul_le_mul_left _ (show N+i+2 ≤ N+i+3 by omega)).trans hl)).2

end TreeLean.C.OneLabel
