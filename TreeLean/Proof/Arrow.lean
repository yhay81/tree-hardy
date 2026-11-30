import TreeLean.Spec.Graham
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Order.Monotone.Basic

/-!
# Elementary inequalities for `3 ↑^m y`
-/

namespace TreeLean

/-- `a m y = 3 ↑^m y` (with `m = 0` meaning `3 * y`). -/
abbrev a (m y : Nat) : Nat := arrow 3 m y

@[simp] theorem a_zero (y : Nat) : a 0 y = 3 * y := by simp [a, arrow]
@[simp] theorem a_succ_zero (m : Nat) : a (m + 1) 0 = 1 := by simp [a, arrow]
theorem a_succ_succ (m y : Nat) : a (m + 1) (y + 1) = a m (a (m + 1) y) := by simp [a, arrow]

theorem a_one (y : Nat) : a 1 y = 3 ^ y := arrow_one 3 y

theorem three_mul_le_a : ∀ k w, 3 * w ≤ a k w
  | 0, w => by simp
  | k + 1, 0 => by simp
  | k + 1, w + 1 => by
    rw [a_succ_succ]
    have h1 := three_mul_le_a k (a (k + 1) w)
    have h2 := three_mul_le_a (k + 1) w
    have h3 : 1 ≤ a (k + 1) w := by
      cases w with
      | zero => simp
      | succ w => have := three_mul_le_a (k + 1) w; omega
    omega

theorem succ_le_a_succ (k w : Nat) : w + 1 ≤ a (k + 1) w := by
  cases w with
  | zero => simp
  | succ w => have := three_mul_le_a (k + 1) (w + 1); omega

theorem a_mono : ∀ k, Monotone (a k)
  | 0 => fun x y h => by simp; omega
  | k + 1 => by
    apply monotone_nat_of_le_succ
    intro w
    rw [a_succ_succ]
    have := three_mul_le_a k (a (k + 1) w)
    omega

theorem a_succ_ge_three_mul (k u : Nat) : 3 * a (k + 1) u ≤ a (k + 1) (u + 1) := by
  rw [a_succ_succ]; exact three_mul_le_a k _

theorem pow_mul_le_a (k u : Nat) : ∀ d, 3 ^ d * a (k + 1) u ≤ a (k + 1) (u + d)
  | 0 => by simp
  | d + 1 => by
    have ih := pow_mul_le_a k u d
    have := a_succ_ge_three_mul k (u + d)
    rw [pow_succ, show u + (d + 1) = u + d + 1 by ring]
    calc 3 ^ d * 3 * a (k + 1) u = 3 * (3 ^ d * a (k + 1) u) := by ring
      _ ≤ 3 * a (k + 1) (u + d) := by omega
      _ ≤ _ := this

theorem a_one_arg : ∀ k, a k 1 = 3
  | 0 => by simp
  | k + 1 => by rw [show (1 : Nat) = 0 + 1 from rfl, a_succ_succ, a_succ_zero]; exact a_one_arg k

theorem a_succ_three (x : Nat) : a (x + 1) 3 = a x (a x 3) := by
  rw [show (3 : Nat) = 2 + 1 from rfl, a_succ_succ, show (2 : Nat) = 1 + 1 from rfl, a_succ_succ,
    a_one_arg]

theorem a_level_succ_le (k w : Nat) (hw : 1 ≤ w) : a k w ≤ a (k + 1) w := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [a_succ_succ]
  exact a_mono k (succ_le_a_succ k v)

theorem a_level_mono {k k' w : Nat} (h : k ≤ k') (hw : 1 ≤ w) : a k w ≤ a k' w := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (a_level_succ_le _ _ hw)

theorem a_two_succ (w : Nat) : a 2 (w + 1) = 3 ^ (a 2 w) := by
  rw [a_succ_succ, a_one]

theorem twentyseven_pow (Y : Nat) : 3 * Y ^ 2 ≤ 27 ^ Y := by
  induction Y with
  | zero => norm_num
  | succ Y ih =>
    rcases Nat.eq_zero_or_pos Y with rfl | hY
    · norm_num
    · have h1 : (Y + 1) ^ 2 ≤ 4 * Y ^ 2 := by nlinarith
      have h2 : 27 ^ (Y + 1) = 27 ^ Y * 27 := pow_succ 27 Y
      rw [h2]
      nlinarith

/-- `3 ↑↑ w ≥ 3 · 2^(2^(w+3))` for `w ≥ 4`. -/
theorem a_two_big : ∀ w, 4 ≤ w → 3 * 2 ^ (2 ^ (w + 3)) ≤ a 2 w := by
  intro w hw
  induction w, hw using Nat.le_induction with
  | base =>
    have h1 : a 2 1 = 3 := a_one_arg 2
    have h2 : a 2 2 = 27 := by rw [show (2 : Nat) = 1 + 1 from rfl, a_two_succ, h1]; norm_num
    have h3 : a 2 3 = 3 ^ 27 := by rw [show (3 : Nat) = 2 + 1 from rfl, a_two_succ, h2]
    have h4 : a 2 4 = 3 ^ (a 2 3) := by rw [show (4 : Nat) = 3 + 1 from rfl, a_two_succ]
    rw [h4]
    calc 3 * 2 ^ (2 ^ (4 + 3)) ≤ 3 ^ 90 := by norm_num
      _ ≤ 3 ^ (a 2 3) := Nat.pow_le_pow_right (by norm_num) (by rw [h3]; norm_num)
  | succ w hw ih =>
    rw [a_two_succ]
    set X := 2 ^ (w + 3)
    have hX : 2 ^ (w + 1 + 3) = 2 * X := by rw [show w + 1 + 3 = (w + 3) + 1 by ring, pow_succ]; ring
    rw [hX]
    set Y := 2 ^ X
    have hY : 2 ^ (2 * X) = Y ^ 2 := by rw [mul_comm, pow_mul]
    rw [hY]
    have h1 : 3 * Y ^ 2 ≤ 27 ^ Y := twentyseven_pow Y
    calc 3 * Y ^ 2 ≤ 27 ^ Y := h1
      _ = 3 ^ (3 * Y) := by rw [pow_mul]; norm_num
      _ ≤ 3 ^ (a 2 w) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem a_big (x w : Nat) (hx : 2 ≤ x) (hw : 4 ≤ w) : 3 * 2 ^ (2 ^ (w + 3)) ≤ a x w :=
  (a_two_big w hw).trans (a_level_mono hx (by omega))

/-! ## Graham's number -/

theorem grahamSeq_succ (k : Nat) : grahamSeq (k + 1) = a (grahamSeq k) 3 := rfl

theorem four_le_grahamSeq : ∀ k, 4 ≤ grahamSeq k
  | 0 => le_rfl
  | k + 1 => by
    rw [grahamSeq_succ]
    have := three_mul_le_a (grahamSeq k) 3
    omega

end TreeLean
