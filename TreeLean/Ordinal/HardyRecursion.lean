import TreeLean.Spec

/-! # Hardy evaluation with a stationary clock at limits

The recursion is equation (2.1) of the paper.
* `H_0(n) = n`,
* `H_{α+1}(n) = H_α(n + 1)`,
* `H_λ(n) = H_{λ{n}}(n)` at limits `λ`.

The limit rows through an ordinal determine its Hardy values. This gives an evaluation
rule for replacing one row. A uniform shift of every row translates the clock.
-/

namespace TreeLean.FDW
open Ordinal Order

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

/-- The recursive evaluator satisfies the Hardy equations on every initial segment. -/
theorem hardyOn (s : LimitSteps) (top : Ordinal.{0}) : TreeLean.Semantic.HardyOn (hardy s) s top :=
  ⟨hardy_zero s, fun a _ => hardy_succ s a, fun _ _ hl => hardy_limit s hl⟩

end TreeLean.FDW

namespace TreeLean.Semantic
open Ordinal Order TreeLean.FDW

/-- The limit rows through `a` determine all Hardy evaluations at `a`. -/
theorem HardyOn.eq_hardy_of_bracket_eq {H : Ordinal.{0} → ℕ → ℕ} {s t : LimitSteps}
    {top a : Ordinal.{0}} (R : HardyOn H s top) (ha : a ≤ top)
    (rows : ∀ b ≤ a, IsSuccLimit b → ∀ x, s.bracket b x = t.bracket b x) (n : ℕ) :
    H a n = hardy t a n := by
  suffices agree : ∀ b ≤ a, ∀ x, H b x = hardy t b x from agree a le_rfl n
  intro b
  induction b using Ordinal.limitRecOn with
  | zero => intro _ x; rw [R.zero, hardy_zero]
  | add_one b ih =>
    intro hb x
    rw [R.succ b (hb.trans ha), hardy_succ]
    exact ih ((lt_add_one b).le.trans hb) _
  | limit b hl ih =>
    intro hb x
    rw [R.limit b (hb.trans ha) hl, hardy_limit t hl, rows b hb hl]
    exact ih _ (t.lt b hl x) ((t.lt b hl x).le.trans hb) x

end TreeLean.Semantic

namespace TreeLean.FDW
open Ordinal Order

/-- Two fundamental-sequence systems agreeing at limits through `a` give the same Hardy value. -/
theorem hardy_congr {s t : LimitSteps} {a : Ordinal.{0}}
    (rows : ∀ b ≤ a, IsSuccLimit b → ∀ x, s.bracket b x = t.bracket b x) (n : ℕ) :
    hardy s a n = hardy t a n :=
  (hardyOn s a).eq_hardy_of_bracket_eq le_rfl rows n

/-! ## Replacing one fundamental sequence -/

/-- Replace the row at `a` by `row`, whose entries lie below `a`. -/
noncomputable def LimitSteps.replaceRow (s : LimitSteps) (a : Ordinal.{0}) (row : ℕ → Ordinal.{0})
    (hrow : ∀ n, row n < a) : LimitSteps where
  bracket b n := if b = a then row n else s.bracket b n
  lt b hb n := by
    by_cases h : b = a
    · subst b
      simpa using hrow n
    · simpa [h] using s.lt b hb n

namespace LimitSteps

variable (s : LimitSteps) {a b : Ordinal.{0}} (row : ℕ → Ordinal.{0}) (hrow : ∀ n, row n < a)

@[simp] theorem replaceRow_bracket_self (n : ℕ) :
    (s.replaceRow a row hrow).bracket a n = row n := ite_eq_left rfl

@[simp] theorem replaceRow_bracket_of_ne (h : b ≠ a) (n : ℕ) :
    (s.replaceRow a row hrow).bracket b n = s.bracket b n := ite_eq_right h

/-- Below the replaced row every Hardy run has its original value. -/
theorem hardy_replaceRow_of_lt (hb : b < a) (n : ℕ) :
    hardy (s.replaceRow a row hrow) b n = hardy s b n :=
  hardy_congr (fun _ hc _ => s.replaceRow_bracket_of_ne row hrow (hc.trans_lt hb).ne) n

/-- At the replaced limit, take its new first step and evaluate in the original system. -/
theorem hardy_replaceRow (ha : IsSuccLimit a) (n : ℕ) :
    hardy (s.replaceRow a row hrow) a n = hardy s (row n) n := by
  rw [hardy_limit _ ha, replaceRow_bracket_self]
  exact s.hardy_replaceRow_of_lt row hrow (hrow n) n

end LimitSteps

/-! ## Uniform shifts of every fundamental sequence -/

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
