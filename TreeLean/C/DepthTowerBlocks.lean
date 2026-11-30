import TreeLean.C.DepthTowerHeight

/-! # Concatenating tower-producing descents

Below two copies of `ω⁴`, an initial exponential padding pays for a
variable number of `ω³` blocks. This builds an entire binary tower.
Concatenating the resulting `ω⁴` blocks iterates the tower function. -/

namespace TreeLean.C.OneLabel
open Ordinal

/-- Spare norm for the parameter and for the outer blocks. -/
def depthAllowance (n : ℕ) := 520100 + 40*n

private theorem zero_to_one : VT.one.repr = VT.zero.repr + 1 := by
  rw [repr_one1, repr_zero, zero_add]

/-- One pair of `ω⁴` terms generates a tower whose height is the parameter. -/
theorem binaryTower_block (m X : ℕ) (hX : 520000 + m/8 ≤ X) :
    binaryTower m ≤ Gc 7 X 0 ((Mt VT.one).repr * 2) := by
  let q := cpy (Mt VT.zero) (2*(m+1))
  let Q := m+30
  have hpad : ts (Mt VT.one) + padT Q ≤ X := by
    have ht := ts_Mt NF_one1
    rw [ts_one] at ht
    have hp := padT_le (m+30)
    have hl := Nat.log_mono_right (b := 2) (show (m+30)+1 ≤ (m+30)+3 by omega)
    have := log_lin (m+30)
    dsimp [Q]
    omega
  -- At slope one seventh, the prefix buys the norm of all inner blocks.
  have htime : 32*m ≤ 2^Q / 7 := by
    apply le_div7
    dsimp [Q]
    rw [pow_add]
    have := Nat.lt_two_pow_self (n := m)
    omega
  have hbl : binaryTower (m+1) ≤ Gc 7 (X+2^Q/7) 0 q.repr := by
    apply blocks NF_zero exponential_block
    have ht := ts_Mt NF_zero
    rw [show ts VT.zero = 0 by rw [ts]] at ht
    have := Nat.mul_le_mul_left (2*m) ht
    omega
  have hb := boost NF_one1 (cpy_Mt_lt_succ zero_to_one (2*(m+1))).le hpad
  have ha := Gc_after (c := 7) (x := X) (i := 0) (L := 2^Q) (by decide) q.repr
  rw [Nat.zero_add] at ha
  exact (binaryTower_strictMono.monotone (Nat.le_succ m)).trans
    ((hbl.trans ha).trans ((Nat.le_add_left _ _).trans hb))

/-- For a parameter bounded by an `h`-fold iterate of the binary tower,
the padding at `h` buys the entire earlier allowance below any cap. -/
theorem depth_blocks_pay (k n h : ℕ) (hn : n ≤ binaryTower^[h] 1) :
    ∃ q : VT, q.repr ≤ (cap k).repr ∧
      7 * depthAllowance n ≤ Gc 7 (depthAllowance h) 0 q.repr := by
  let q := cpy (Mt VT.one) (2*(h+1))
  refine ⟨q, ?_, ?_⟩
  · let two := cpy VT.one 2
    have htwo : two.repr = VT.one.repr + 1 := by
      rw [repr_one1, show two.repr = (2 : ℕ) by exact repr_cpy_one 2]
      norm_num
    have hlt : two.repr < (cap k).repr := by
      change (cpy VT.one 2).repr < _
      rw [repr_cpy_one]
      exact (natCast_lt_omega0 2).trans_le (omega_le_of_eps (cap_fix k))
    have hc := Mt_two_le hlt
    rw [Mt_cap, ← le_two_mul] at hc
    exact (cpy_Mt_lt_succ htwo _).le.trans ((le_add_right le_rfl).trans hc)
  · have hbl : binaryTower^[h+1] 32 ≤ Gc 7 (depthAllowance h) 0 q.repr := by
      apply blocks NF_one1 binaryTower_block
      have ht := ts_Mt NF_one1
      rw [ts_one] at ht
      have := Nat.mul_le_mul_left (2*h) ht
      unfold depthAllowance
      omega
    apply le_trans _ hbl
    rw [Function.iterate_succ_apply']
    apply le_trans _ (two_pow_le_binaryTower _)
    -- Changing the seed from 1 to 32 retains a gap of 31 at every iterate.
    have hgap := (binaryTower_strictMono.iterate h).add_le_nat 31 1
    change 31 + binaryTower^[h] 1 ≤ binaryTower^[h] 32 at hgap
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hgap
    rw [pow_add] at hpow
    have := Nat.lt_two_pow_self (n := binaryTower^[h] 1)
    unfold depthAllowance
    omega

end TreeLean.C.OneLabel
