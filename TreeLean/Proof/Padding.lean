import TreeLean.Proof.Copies

/-!
# M7-A2: the padding levels `ω^0, ω^1, ω^2, ω^3`

`wk k = ω^k`. Lower bounds for the yardstick below `ω^k`, `k ≤ 3`:
`g0 = 1`, `g1 y = y/2 + 1`, and `g2`, `g3` obtained by jumping into copies (`Gc_jump_copies`).
Below `ω^3` the yardstick grows at least doubly exponentially (`Padding` quantitative part); it
serves as the *padding* that boosts the offset before a large jump.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-- `ω^k`. -/
def wk (k : ℕ) : VT := VT.phi 0 [] (cpy VT.one k)

theorem isPhi_one : VT.one.isPhi = true := rfl

theorem repr_one1 : VT.one.repr = 1 := by
  rw [VT.one, repr_phi]; simp [Phi, levelBase, repr_zero]

theorem NF_one1 : NF VT.one := by
  rw [VT.one, NF_phi_iff]
  refine ⟨by simp, NF_zero, ?_, by simp⟩
  rw [repr_zero]; exact repr_phi_pos _ _ _

theorem repr_cpy_one (k : ℕ) : (cpy VT.one k).repr = k := by
  rw [repr_cpy, repr_one1, one_mul]

theorem repr_wk (k : ℕ) : (wk k).repr = ω ^ (k : Ordinal.{0}) := by
  rw [wk, repr_phi]; simp [Phi, levelBase, repr_cpy_one]

theorem isPhi_wk (k : ℕ) : (wk k).isPhi = true := rfl

theorem nat_lt_opow (k : ℕ) : (k : Ordinal.{0}) < ω ^ (k : Ordinal.{0}) := by
  rcases k with _ | k
  · simp
  · exact (natCast_lt_omega0 _).trans_le (left_le_opow _ (by exact_mod_cast Nat.succ_pos k))

theorem NF_wk (k : ℕ) : NF (wk k) := by
  rw [wk, NF_phi_iff]
  refine ⟨by simp, NF_cpy NF_one1 isPhi_one k, ?_, by simp⟩
  rw [← wk, repr_wk, repr_cpy_one]; exact nat_lt_opow k

theorem ts_cpy_one (k : ℕ) : ts (cpy VT.one k) = 2 * k := by
  rw [ts_cpy, ts_one]; ring

theorem ts_wk (k : ℕ) : ts (wk k) = 4 * k + 2 := by
  rw [wk, ts_phi, ts_cpy_one]; simp; ring

theorem cpy_wk_lt (k m : ℕ) : (cpy (wk k) m).repr < (wk (k + 1)).repr := by
  rw [repr_cpy, repr_wk, repr_wk, Nat.cast_succ, opow_add, opow_one]
  exact (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 m)

/-- The base: below any positive bound there is at least one step (to `0`). -/
theorem one_le_Gc (c X i : ℕ) {β : Ordinal.{0}} (hβ : 0 < β) : 1 ≤ Gc c X i β := by
  have := Gc_step (c := c) (x := X) (i := i) NF_zero (by simp [ts]) (by rwa [repr_zero])
  omega

theorem Bit_ge_step (c : ℕ) (g : ℕ → ℕ) (x m : ℕ) : Bit c g x m ≤ Bit c g x (m + 1) := by
  simp only [Bit]; omega

theorem Bit_monotone (c : ℕ) (g : ℕ → ℕ) (x : ℕ) : Monotone (Bit c g x) :=
  monotone_nat_of_le_succ (Bit_ge_step c g x)

/-! ## The four levels -/

/-- Level `ω^0 = 1`. -/
theorem lb0 (c : ℕ) : LowerBd c (wk 0) (fun _ => 1) :=
  ⟨fun _ _ _ => le_rfl, fun X i => one_le_Gc c X i (by rw [repr_wk]; simp)⟩

theorem Bit_const_one (c x : ℕ) : ∀ m, Bit c (fun _ => 1) x m = m + 1
  | 0 => rfl
  | m + 1 => by simp only [Bit]; rw [Bit_const_one c x m]

/-- Level `ω`. -/
def g1 (y : ℕ) : ℕ := y / 2 + 1

theorem lb1 {c : ℕ} (hc : 0 < c) : LowerBd c (wk 1) g1 := by
  refine ⟨fun a b h => by simp only [g1]; have := Nat.div_le_div_right (c := 2) h; omega,
    fun X i => ?_⟩
  by_cases hy : X + i / c < 2
  · have := one_le_Gc c X i (show (0 : Ordinal) < (wk 1).repr by rw [repr_wk]; simp)
    simp only [g1]; omega
  · set m := (X + i / c) / 2 - 1 with hm
    have hjump := Gc_jump_copies (c := c) hc (p := wk 0) (z := 0) (NF_wk 0) (isPhi_wk 0)
      (by rw [repr_wk]; simp) (lb0 c) (P := (wk 1).repr) (X := X) (i := i) (m := m)
      (cpy_wk_lt 0 (m + 1)) (by rw [ts_wk]; omega)
    rw [Bit_const_one] at hjump
    simp only [g1]; omega

/-- A level obtained by jumping into copies of `ω^k` (norm `4k + 2`). -/
def gNext (c k : ℕ) (g : ℕ → ℕ) (y : ℕ) : ℕ :=
  if y < 4 * k + 2 then 1 else 1 + Bit c g 0 (y / (4 * k + 2) - 1)

theorem lbNext {c : ℕ} (hc : 0 < c) {k : ℕ} {g : ℕ → ℕ} (hg : LowerBd c (wk k) g) :
    LowerBd c (wk (k + 1)) (gNext c k g) := by
  refine ⟨fun a b h => ?_, fun X i => ?_⟩
  · simp only [gNext]
    split_ifs with ha hb hb
    · exact le_rfl
    · omega
    · omega
    · have := Bit_monotone c g 0 (show a / (4 * k + 2) - 1 ≤ b / (4 * k + 2) - 1 by
        have := Nat.div_le_div_right (c := 4 * k + 2) h; omega)
      omega
  · simp only [gNext]
    split_ifs with hy
    · exact one_le_Gc c X i (by rw [repr_wk]; exact opow_pos _ omega0_pos)
    · set m := (X + i / c) / (4 * k + 2) - 1 with hm
      have hpos : 1 ≤ (X + i / c) / (4 * k + 2) := (Nat.one_le_div_iff (by omega)).2 (by omega)
      have hjump := Gc_jump_copies (c := c) hc (p := wk k) (z := k) (NF_wk k) (isPhi_wk k)
        (repr_wk k) hg (P := (wk (k + 1)).repr) (X := X) (i := i) (m := m)
        (cpy_wk_lt k (m + 1)) (by
          rw [ts_wk, show m + 1 = (X + i / c) / (4 * k + 2) by omega]
          exact Nat.div_mul_le_self _ _)
      have := Bit_mono (c := c) hg.1 (Nat.zero_le (X + i / c - m * ts (wk k))) m
      omega

/-- Level `ω^2`. -/
def g2 (c : ℕ) : ℕ → ℕ := gNext c 1 g1

/-- Level `ω^3`: the padding. -/
def g3 (c : ℕ) : ℕ → ℕ := gNext c 2 (g2 c)

theorem lb2 {c : ℕ} (hc : 0 < c) : LowerBd c (wk 2) (g2 c) := lbNext hc (lb1 hc)

theorem lb3 {c : ℕ} (hc : 0 < c) : LowerBd c (wk 3) (g3 c) := lbNext hc (lb2 hc)

end

end TreeLean
