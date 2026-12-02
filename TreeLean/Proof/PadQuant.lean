import TreeLean.Proof.Padding

/-!
# M7-A2: the padding grows doubly exponentially (slope `1/7`)

For `c = 7`: `Bit 7 g1 0 m ≥ 2^{m/28}`, hence `g2 7 y ≥ 2^{(y/6 - 1)/28}`, and below `ω^3`
the yardstick is at least `2^Q` as soon as `y ≥ padT Q`, where `padT Q = O(log Q)` (`pad_big`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## Level `ω^2` -/

theorem a_growth : ∀ k t : ℕ,
    Bit 7 g1 0 k + t * ((Bit 7 g1 0 k / 7) / 2 + 1) ≤ Bit 7 g1 0 (k + t)
  | k, 0 => by simp
  | k, t + 1 => by
    have IH := a_growth k t
    have hmono := Bit_monotone 7 g1 0 (show k ≤ k + t by omega)
    have h2 : (Bit 7 g1 0 k / 7) / 2 ≤ (Bit 7 g1 0 (k + t) / 7) / 2 :=
      Nat.div_le_div_right (Nat.div_le_div_right hmono)
    show _ ≤ Bit 7 g1 0 (k + t) + g1 (0 + Bit 7 g1 0 (k + t) / 7)
    simp only [g1, Nat.zero_add]
    rw [Nat.succ_mul]; omega

theorem a_pow : ∀ j : ℕ, 2 ^ j ≤ Bit 7 g1 0 (28 * j)
  | 0 => by simp [Bit, g1]
  | j + 1 => by
    have IH := a_pow j
    have hg := a_growth (28 * j) 28
    rw [show 28 * j + 28 = 28 * (j + 1) by ring] at hg
    rw [pow_succ]
    set a := Bit 7 g1 0 (28 * j)
    have : a ≤ 28 * ((a / 7) / 2 + 1) := by omega
    omega

theorem a_ge (m : ℕ) : 2 ^ (m / 28) ≤ Bit 7 g1 0 m :=
  (a_pow (m / 28)).trans (Bit_monotone 7 g1 0 (Nat.mul_div_le m 28))

theorem g2_ge (y : ℕ) : 2 ^ ((y / 6 - 1) / 28) ≤ g2 7 y := by
  simp only [g2, gNext]
  split_ifs with h
  · have : (y / 6 - 1) / 28 = 0 := by omega
    rw [this]; simp
  · have := a_ge (y / (4 * 1 + 2) - 1)
    norm_num at this ⊢; omega

/-! ## Level `ω^3` -/

theorem b_ge_succ (m : ℕ) : m + 1 ≤ Bit 7 (g2 7) 0 m := by
  induction m with
  | zero => simp only [Bit]; have := g2_ge 0; simp at this ⊢; omega
  | succ m ih =>
    simp only [Bit]
    have := g2_ge (0 + Bit 7 (g2 7) 0 m / 7)
    have : 1 ≤ g2 7 (0 + Bit 7 (g2 7) 0 m / 7) := le_trans (Nat.one_le_two_pow) this
    omega

theorem b_step (m : ℕ) : g2 7 (Bit 7 (g2 7) 0 m / 7) ≤ Bit 7 (g2 7) 0 (m + 1) := by
  simp only [Bit, Nat.zero_add]; omega

/-- The padding threshold: below `ω^3`, offsets `≥ padT Q` give at least `2^Q` steps. -/
def padΛ (Q : ℕ) : ℕ := Nat.log 2 (42 * (28 * Q + 2)) + 1

def padT (Q : ℕ) : ℕ := 10 * (42 * (28 * padΛ Q + 29) + 3)

theorem g3_ge_of {y Q : ℕ} (hy : padT Q ≤ y) : 2 ^ Q ≤ g3 7 y := by
  have hy10 : ¬ y < 4 * 2 + 2 := by unfold padT at hy; omega
  simp only [g3, gNext, ite_eq_right hy10]
  norm_num
  set M := y / 10 - 1 with hM
  have hM2 : 2 ≤ M := by unfold padT at hy; omega
  -- two jumps after `M - 2` unit steps
  have hb0 := b_ge_succ (M - 2)
  have hb1 := b_step (M - 2)
  have hb2 := b_step (M - 2 + 1)
  have hmono := Bit_monotone 7 (g2 7) 0 (show M - 2 + 1 + 1 ≤ M by omega)
  -- the inner exponent
  set E := (((M - 2 + 1) / 7) / 6 - 1) / 28 with hE
  have hE1 : padΛ Q ≤ E := by unfold padT at hy; omega
  have hpow1 : 2 ^ E ≤ Bit 7 (g2 7) 0 (M - 2 + 1) := by
    refine le_trans ?_ hb1
    refine le_trans ?_ (g2_ge _)
    exact Nat.pow_le_pow_right (by norm_num) (by
      have := Nat.div_le_div_right (c := 7) hb0
      have := Nat.div_le_div_right (c := 6) this
      omega)
  have hlog : 42 * (28 * Q + 2) < 2 ^ padΛ Q := by
    unfold padΛ; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hpowΛ : 2 ^ padΛ Q ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE1
  have hQ : Q ≤ (((Bit 7 (g2 7) 0 (M - 2 + 1) / 7) / 6 - 1) / 28) := by
    have : 42 * (28 * Q + 2) < Bit 7 (g2 7) 0 (M - 2 + 1) := by omega
    omega
  have h2 := g2_ge (Bit 7 (g2 7) 0 (M - 2 + 1) / 7)
  have h3 : 2 ^ Q ≤ 2 ^ ((Bit 7 (g2 7) 0 (M - 2 + 1) / 7 / 6 - 1) / 28) :=
    Nat.pow_le_pow_right (by norm_num) hQ
  omega

/-- **The padding.** Below `ω^3`, at offset `X` and index `i` with `X + i/7 ≥ padT Q`, there are
controlled descents of length `≥ 2^Q`. -/
theorem pad_big {X i Q : ℕ} (h : padT Q ≤ X + i / 7) : 2 ^ Q ≤ Gc 7 X i (wk 3).repr :=
  (g3_ge_of h).trans ((lb3 (by norm_num)).2 X i)

theorem log_mul_two_pow (n : ℕ) (hn : n ≠ 0) : ∀ k, Nat.log 2 (n * 2 ^ k) = Nat.log 2 n + k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ← mul_assoc, Nat.log_mul_base (by norm_num) (by positivity),
      log_mul_two_pow n hn k]; ring

/-- `padT` is logarithmic. -/
theorem padT_le (Q : ℕ) : padT Q ≤ 11760 * Nat.log 2 (Q + 1) + 2 * 11760 * 7 + 12210 := by
  unfold padT padΛ
  have : Nat.log 2 (42 * (28 * Q + 2)) ≤ Nat.log 2 (Q + 1) + 11 := by
    calc Nat.log 2 (42 * (28 * Q + 2)) ≤ Nat.log 2 ((Q + 1) * 2 ^ 11) :=
          Nat.log_mono_right (by nlinarith)
      _ = Nat.log 2 (Q + 1) + 11 := by
          exact log_mul_two_pow (Q + 1) (by omega) 11
  omega

end

end TreeLean
