import TreeLean.Proof.Boost

/-!
# M7-A2: controlled descents realise the fast-growing hierarchy

**Theorem** (`hardy7`). For every admissible assignment `S` of fundamental sequences, every
normal form `t` and every `n`, at offset `X ≥ ρ7 (ts t) + n/8` the slope-`1/7` yardstick below
`ω^{3+t}·2` is at least `f^S_t(n)`.

The proof is the ordinal-side analogue of `HSys.hardy`: before every jump the booster runs a
padding below `ω^3`, which is long enough (`pad_big`) to afford even the exponentially large norms
of `S t n`; successors are consumed block by block (`blocks`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## Arithmetic -/

/-- The requirement on the offset. -/
def ρ7 (a : ℕ) : ℕ := 11760 * Nat.log 2 (a + 3) + 2 * a + 1000000

theorem ρ7_mono {a b : ℕ} (h : a ≤ b) : ρ7 a ≤ ρ7 b := by
  unfold ρ7
  have := Nat.log_mono_right (b := 2) (show a + 3 ≤ b + 3 by omega)
  omega

theorem big_pow : ∀ L, 22 ≤ L → 94080 * L ≤ 2 ^ L
  | L, h => by
    induction L, h using Nat.le_induction with
    | base => norm_num
    | succ L hL ih => rw [pow_succ]; omega

theorem log_lin (n : ℕ) : 11760 * Nat.log 2 (n + 3) ≤ n / 8 + 258721 := by
  set L := Nat.log 2 (n + 3) with hL
  by_cases h : L ≤ 22
  · omega
  · have h1 := big_pow L (by omega)
    have h2 : 2 ^ L ≤ n + 3 := Nat.pow_log_le_self 2 (by omega)
    omega

theorem log_pow_add (z : ℕ) : Nat.log 2 (2 ^ z + 3) ≤ z + 2 := by
  have : 2 ^ z + 3 < 2 ^ (z + 3) := by
    have := Nat.one_le_two_pow (n := z)
    rw [pow_add]; norm_num; omega
  have := Nat.log_lt_of_lt_pow (b := 2) (y := 2 ^ z + 3) (by positivity) this
  omega

theorem log_Q (n a : ℕ) :
    Nat.log 2 ((n + 2) * (a + 1) + 30 + 1) ≤ Nat.log 2 (n + 3) + Nat.log 2 (a + 3) + 6 := by
  have hA := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 3)
  have hB := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (a + 3)
  have hAB := Nat.mul_lt_mul'' hA hB
  have h32 := Nat.mul_lt_mul_of_pos_right hAB (show 0 < 2 ^ 5 by positivity)
  have hle : (n + 2) * (a + 1) + 30 + 1 ≤ (n + 3) * (a + 3) * 2 ^ 5 := by norm_num; nlinarith
  have hprod : (n + 2) * (a + 1) + 30 + 1 <
      2 ^ ((Nat.log 2 (n + 3)).succ + (Nat.log 2 (a + 3)).succ + 5) := by
    rw [pow_add, pow_add]; exact hle.trans_lt h32
  have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hprod
  omega

/-- (I1) the booster precondition. -/
theorem I1 {n a X : ℕ} (hX : ρ7 a + n / 8 ≤ X) :
    2 * a + 16 + padT ((n + 2) * (a + 1) + 30) ≤ X := by
  have h1 := padT_le ((n + 2) * (a + 1) + 30)
  have h2 := log_Q n a
  have h3 := log_lin n
  unfold ρ7 at hX
  omega

/-- (I2) the booster is long enough for the jumps. -/
theorem I2 (n a : ℕ) :
    7 * (ρ7 (2 ^ ((n + 2) * (a + 1))) + n + 2 * n * (2 * a + 16)) ≤
      2 ^ ((n + 2) * (a + 1) + 30) := by
  set z := (n + 2) * (a + 1) with hz
  have hE : z < 2 ^ z := Nat.lt_two_pow_self
  have hlog := log_pow_add z
  have hnz : n * (a + 1) ≤ z := by rw [hz]; nlinarith
  have hn : n ≤ z := by nlinarith
  have hna : 2 * n * (2 * a + 16) ≤ 32 * z := by nlinarith
  unfold ρ7
  rw [pow_add]
  have h1 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  nlinarith

/-! ## Ordinal facts -/

theorem opow_succ_eq (x : Ordinal.{0}) : ω ^ (x + 1) = ω ^ x * ω := by
  rw [opow_add, opow_one]

theorem cpy_Mt_lt_succ {s t : VT} (h : t.repr = s.repr + 1) (m : ℕ) :
    (cpy (Mt s) m).repr < (Mt t).repr := by
  rw [repr_cpy, repr_Mt, repr_Mt, h, ← add_assoc, opow_succ_eq]
  exact (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 m)

theorem Mt_two_le {s t : VT} (h : s.repr < t.repr) : (Mt s).repr * 2 ≤ (Mt t).repr := by
  have h1 : (Mt s).repr * 2 < ω ^ (3 + s.repr + 1) := by
    rw [repr_Mt, opow_succ_eq]
    exact (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 2)
  refine h1.le.trans ?_
  rw [repr_Mt, add_assoc]
  exact (opow_le_opow_iff_right one_lt_omega0).2
    ((add_le_add_iff_left _).2 (Order.add_one_le_of_lt h))

theorem le_div7 {x y : ℕ} (h : 7 * x ≤ y) : x ≤ y / 7 :=
  (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)

/-! ## The theorem -/

/-- **Controlled descents realise `f^S_t` for every admissible `S`.** -/
theorem hardy7 (S : VT → ℕ → VT) (hS : AdmissibleFS S) :
    ∀ t : VT, NF t → ∀ n X, ρ7 (ts t) + n / 8 ≤ X →
      fghS S t n ≤ Gc 7 X 0 ((Mt t).repr * 2) := by
  suffices key : ∀ α : Ordinal.{0}, ∀ t : VT, t.repr = α → NF t → ∀ n X,
      ρ7 (ts t) + n / 8 ≤ X → fghS S t n ≤ Gc 7 X 0 ((Mt t).repr * 2) from
    fun t ht => key _ t rfl ht
  intro α
  induction α using WellFoundedLT.induction with
  | _ α IH =>
  intro t hα ht n X hX
  obtain ⟨a, ha⟩ : ∃ a, a = ts t := ⟨_, rfl⟩
  rw [← ha] at hX
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (n + 2) * (a + 1) + 30 := ⟨_, rfl⟩
  have hI1 : 2 * a + 16 + padT Q ≤ X := by rw [hQ]; exact I1 hX
  have hMt : ts (Mt t) ≤ 2 * a + 16 := by rw [ha]; exact ts_Mt ht
  have hI2 : 7 * (ρ7 (2 ^ ((n + 2) * (a + 1))) + n + 2 * n * (2 * a + 16)) ≤ 2 ^ Q := by
    rw [hQ]; exact I2 n a
  have hρa : ρ7 a ≤ ρ7 (2 ^ ((n + 2) * (a + 1))) :=
    ρ7_mono (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))
  have hQn : n + 1 ≤ 2 ^ Q := by
    have : n + 1 ≤ Q := by rw [hQ]; nlinarith
    exact this.trans Nat.lt_two_pow_self.le
  have hboost : ∀ β, β ≤ (Mt t).repr → 2 ^ Q + Gc 7 X (2 ^ Q) β ≤ Gc 7 X 0 ((Mt t).repr * 2) :=
    fun β hβ => boost ht hβ (by omega)
  by_cases hz : t.isZ = true
  · -- zero
    rw [fghS_zero S hz]
    have := hboost 0 zero_le
    simp only [Nat.succ_eq_add_one]; omega
  · have hz' : t.isZ = false := by simpa using hz
    by_cases hs : t.lastS.isOne = true
    · -- successor
      obtain ⟨-, -, hts, hrepr⟩ := succ_struct 0 t hs
      have hsNF := NF_predT ht hs
      rw [fghS_succ S hz' hs n]
      rcases n with _ | j
      · simp
      · have hMs : ts (Mt t.predT) ≤ 2 * a + 16 := by have := ts_Mt hsNF; omega
        have hb := hboost _ le_rfl
        have hnorm : 2 * (j + 1) * (2 * a + 16) ≤ (2 ^ Q) / 7 := le_div7 (by nlinarith)
        have hstep := Gc_step (c := 7) (x := X) (i := 2 ^ Q)
          (NF_cpy (NF_Mt hsNF) (isPhi_Mt hsNF) (2 * (j + 1))) (by
            rw [ts_cpy]
            have : 2 * (j + 1) * ts (Mt t.predT) ≤ 2 * (j + 1) * (2 * a + 16) :=
              Nat.mul_le_mul_left _ hMs
            omega) (cpy_Mt_lt_succ hrepr _)
        have hafter := Gc_after (c := 7) (x := X) (i := 0) (L := 2 ^ Q + 1) (by norm_num)
          (cpy (Mt t.predT) (2 * (j + 1))).repr
        rw [Nat.zero_add] at hafter
        have hIHs : ∀ m Y, ρ7 (ts t.predT) + m / 8 ≤ Y →
            fghS S t.predT m ≤ Gc 7 Y 0 ((Mt t.predT).repr * 2) :=
          fun m Y hY => IH _ (hα ▸ predT_lt hs) t.predT rfl hsNF m Y hY
        have hρs : ρ7 (ts t.predT) ≤ ρ7 a := ρ7_mono (by omega)
        have h2 : 2 * j * ts (Mt t.predT) ≤ 2 * (j + 1) * (2 * a + 16) := by
          have := Nat.mul_le_mul_left (2 * j) hMs
          nlinarith
        have hbig : ρ7 a + (j + 1) + 2 * (j + 1) * (2 * a + 16) ≤ (2 ^ Q + 1) / 7 :=
          le_div7 (by nlinarith)
        have hbl := blocks hsNF hIHs j (j + 1) (X + (2 ^ Q + 1) / 7) (by
          have h8 : (j + 1) / 8 ≤ j + 1 := Nat.div_le_self _ _
          omega)
        omega
    · -- limit
      have hs' : t.lastS.isOne = false := by simpa using hs
      obtain ⟨hNF', hlt', hts'⟩ := hS t ⟨ht, hz', hs'⟩ n
      rw [fghS_lim S hz' hs' n hlt']
      have hb := hboost _ (Mt_two_le hlt')
      have hafter := Gc_after (c := 7) (x := X) (i := 0) (L := 2 ^ Q) (by norm_num)
        ((Mt (S t n)).repr * 2)
      rw [Nat.zero_add] at hafter
      have hρ' : ρ7 (ts (S t n)) ≤ ρ7 (2 ^ ((n + 2) * (a + 1))) := by
        apply ρ7_mono
        refine hts'.trans (Nat.pow_le_pow_right (by norm_num) ?_)
        rw [← ha]
      have hbig : ρ7 (2 ^ ((n + 2) * (a + 1))) + n ≤ 2 ^ Q / 7 := le_div7 (by nlinarith)
      have hIH := IH _ (hα ▸ hlt') (S t n) rfl hNF' n (X + 2 ^ Q / 7) (by
        have h8 : n / 8 ≤ n := Nat.div_le_self _ _
        omega)
      omega

end

end TreeLean
