import TreeLean.Proof.Exponents
import TreeLean.Proof.Arrow
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Lower bounds for consuming `ω^{n+2}`, `ω^ω`, `ω^{ω+1}` and `ω^{ω+2}`
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## Finite levels -/

/-- Budget constants: `ω^{n+2}` is consumed in at least `3 ↑^{n+1} y` steps once the offset
exceeds `Cc n * y`. -/
def Cc : Nat → Nat
  | 0 => 4
  | n + 1 => n + 3 + Cc n * (1 + Cc n)

theorem Cc_ge : ∀ n, n + 4 ≤ Cc n
  | 0 => le_rfl
  | n + 1 => by
    have := Cc_ge n
    simp only [Cc]
    nlinarith

theorem Cc_bound : ∀ n, Cc n + 1 ≤ 2 ^ (2 ^ (n + 3))
  | 0 => by simp [Cc]
  | n + 1 => by
    have ih := Cc_bound n
    have hge := Cc_ge n
    have h1 : Cc (n + 1) + 1 ≤ (Cc n + 1) ^ 2 := by simp only [Cc]; nlinarith
    have h2 : (Cc n + 1) ^ 2 ≤ (2 ^ (2 ^ (n + 3))) ^ 2 := Nat.pow_le_pow_left ih 2
    have h3 : (2 ^ (2 ^ (n + 3))) ^ 2 = 2 ^ (2 ^ (n + 1 + 3)) := by
      have : 2 ^ (n + 1 + 3) = 2 ^ (n + 3) * 2 := by
        rw [show n + 1 + 3 = (n + 3) + 1 by ring]; exact pow_succ 2 (n + 3)
      rw [this, pow_mul]
    omega

theorem Cc_pos (n : Nat) : 0 < Cc n := by have := Cc_ge n; omega

/-- **Finite levels.** -/
theorem V : ∀ n y M, 1 ≤ y → Cc n * y ≤ M + 1 → Good (star (n + 2)) M (a (n + 1) y)
  | 0, y, M, hy, h => by
    rw [a_one]; exact good_star2 M y hy (by simpa [Cc] using h)
  | n + 1, y, M, hy, h => by
    set C := Cc n with hC
    have hCpos : 0 < C := Cc_pos n
    have hC4 : 4 ≤ C := by have := Cc_ge n; omega
    -- the copies are `star (n+2)`
    have e : star (n + 1 + 2) = .node () (lf :: List.replicate (n + 2) lf) := star_succ (n + 2)
    have e' : (T.node () (List.replicate (n + 2) lf) : U) = star (n + 2) := rfl
    have hs : (T.node () (List.replicate (n + 2) lf) : U).size = n + 3 := by
      rw [e', size_star]
    let φ : Nat → Nat := fun O => a (n + 1) ((O + 1) / C)
    have hφ : Monotone φ := fun x z hxz =>
      a_mono _ (Nat.div_le_div_right (by omega))
    have H : ∀ O, C - 1 ≤ O → Good (T.node () (List.replicate (n + 2) lf)) O (φ O) := by
      intro O hO
      rw [e']
      apply V n ((O + 1) / C) O
      · exact (Nat.le_div_iff_mul_le hCpos).2 (by omega)
      · rw [mul_comm]; exact Nat.div_mul_le_self _ _
    -- arithmetic consequences of the budget
    set P := C * (1 + C) with hP
    have hCc : Cc (n + 1) = n + 3 + P := rfl
    have hP20 : C ≤ P := by rw [hP]; nlinarith
    have hPy : P ≤ P * y := Nat.le_mul_of_pos_right _ hy
    have hny : n + 3 ≤ (n + 3) * y := Nat.le_mul_of_pos_right _ hy
    have hsplit : (y - 1) * (n + 3) + (n + 3) = (n + 3) * y := by
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      simp; ring
    have hbud : (n + 3) * y + P * y ≤ M + 1 := by
      have : Cc (n + 1) * y = (n + 3) * y + P * y := by rw [hCc]; ring
      omega
    set B := M + 1 - (y - 1) * (n + 3) with hB
    have hB1 : P + n + 3 ≤ B := by omega
    have hg := succ_good (List.replicate (n + 2) lf) (C - 1) B φ hφ (by omega) H y M
      (by rw [hs]; have : y * (n + 3) = (n + 3) * y := by ring
          omega)
      (by rw [hs]; omega)
      (by rw [hs]; have : y * (n + 3) = (n + 3) * y := by ring
          omega)
    rw [e]
    refine hg.le ?_
    -- analysis of the iteration
    set ψ := psi φ B
    have inv : ∀ i, C * (a (n + 2) i + C) ≤ B + ψ^[i] 0 + 1 := by
      intro i
      induction i with
      | zero =>
        simp only [Function.iterate_zero, id, a_succ_zero]
        have : C * (1 + C) = P := rfl
        omega
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        have hz : a (n + 2) i + C ≤ (B + ψ^[i] 0 + 1) / C :=
          (Nat.le_div_iff_mul_le hCpos).2 (by rw [mul_comm]; exact ih)
        have h1 : 3 ^ C * a (n + 1) (a (n + 2) i) ≤ a (n + 1) (a (n + 2) i + C) :=
          pow_mul_le_a n _ C
        have h2 : a (n + 1) (a (n + 2) i + C) ≤ φ (B + ψ^[i] 0) := a_mono _ hz
        have h3 : C ≤ 3 ^ C := (Nat.lt_pow_self (by norm_num)).le
        have h4 : a (n + 2) (i + 1) = a (n + 1) (a (n + 2) i) := a_succ_succ _ _
        have h5 : C * a (n + 2) (i + 1) ≤ 3 ^ C * a (n + 2) (i + 1) :=
          Nat.mul_le_mul_right _ h3
        rw [h4] at h5 ⊢
        have h6 : C * C ≤ P := by rw [hP]; nlinarith
        simp only [ψ, psi]
        nlinarith
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    have hz : a (n + 2) y' + C ≤ (B + ψ^[y'] 0 + 1) / C :=
      (Nat.le_div_iff_mul_le hCpos).2 (by rw [mul_comm]; exact inv y')
    have h2 : a (n + 1) (a (n + 2) y') ≤ φ (B + ψ^[y'] 0) := a_mono _ (by omega)
    show a (n + 2) (y' + 1) ≤ 1 + ψ (ψ^[y'] 0)
    rw [show a (n + 2) (y' + 1) = a (n + 1) (a (n + 2) y') from a_succ_succ _ _]
    have hs : ψ (ψ^[y'] 0) = ψ^[y'] 0 + φ (B + ψ^[y'] 0) := rfl
    omega

/-! ## The limit `ω^ω` -/

theorem good_P3_boot (O : Nat) (hO : 3 ≤ O) : Good P3 O (1 + 3 ^ ((O + 2) / 4)) := by
  apply lim_good 2 O _ (by omega) hO
  exact good_star2 (O + 1) ((O + 2) / 4) (by omega) (by omega)

theorem good_P3_level (O n : Nat) (h1 : Cc n * 3 ≤ O + 2) (h2 : n + 2 ≤ O) :
    Good P3 O (1 + a (n + 1) 3) := by
  have hc := Cc_ge n
  apply lim_good (n + 2) O _ h2 (by omega)
  exact V n 3 (O + 1) (by norm_num) (by omega)

/-- The admissible levels at offset `O`. -/
def levels (O : Nat) : Finset Nat :=
  (Finset.range (O + 1)).filter (fun n => Cc n * 3 ≤ O + 2 ∧ n + 2 ≤ O)

def lb (O : Nat) : Nat := (levels O).sup (fun n => a (n + 1) 3)

theorem levels_mono {O O' : Nat} (h : O ≤ O') : levels O ⊆ levels O' := by
  intro n hn
  simp only [levels, Finset.mem_filter, Finset.mem_range] at hn ⊢
  omega

theorem lb_mono : Monotone lb := fun _ _ h => Finset.sup_mono (levels_mono h)

theorem le_lb {O n : Nat} (h1 : Cc n * 3 ≤ O + 2) (h2 : n + 2 ≤ O) : a (n + 1) 3 ≤ lb O :=
  Finset.le_sup (f := fun n => a (n + 1) 3) (by simp [levels]; omega)

/-- The guaranteed length for consuming `ω^ω`. -/
def φP3 (O : Nat) : Nat := 1 + max (3 ^ ((O + 2) / 4)) (lb O)

theorem φP3_mono : Monotone φP3 := fun x y h => by
  unfold φP3
  have h1 : 3 ^ ((x + 2) / 4) ≤ 3 ^ ((y + 2) / 4) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (by omega))
  have h2 := lb_mono h
  omega

theorem good_P3 (O : Nat) (hO : 3 ≤ O) : Good P3 O (φP3 O) := by
  unfold φP3
  rcases le_total (3 ^ ((O + 2) / 4)) (lb O) with h | h
  · rw [max_eq_right h]
    by_cases hne : (levels O).Nonempty
    · obtain ⟨n, hn, hval⟩ := Finset.exists_mem_eq_sup _ hne (fun n => a (n + 1) 3)
      simp only [levels, Finset.mem_filter, Finset.mem_range] at hn
      unfold lb; rw [hval]
      exact good_P3_level O n hn.2.1 hn.2.2
    · have : lb O = 0 := by
        unfold lb; rw [Finset.not_nonempty_iff_eq_empty.1 hne]; rfl
      rw [this]; exact (good_P3_boot O hO).le (Nat.add_le_add_left (Nat.zero_le _) 1)
  · rw [max_eq_left h]; exact good_P3_boot O hO

/-! ## `ω^{ω+1}` -/

theorem D1_eq : D 1 = .node () (lf :: [star 1]) := by simp [D]

/-- Large offset for `ω^{ω+1}`. -/
def Mbig : Nat := 3 * 2 ^ 128 + 200

theorem good_D1_small (M : Nat) (hM : 4 ≤ M) : Good (D 1) M (2 + 3 ^ ((M + 3) / 4)) := by
  have h := succ_good [star 1] 3 (M + 1) φP3 φP3_mono (by omega)
    (fun O hO => good_P3 O hO) 1 M (by simp [T.size, T.sizeL]; omega)
    (by simp [T.size, T.sizeL]; omega) (by simp [T.size, T.sizeL])
  rw [D1_eq]
  refine h.le ?_
  simp only [Function.iterate_one, psi, φP3, Nat.add_zero, zero_add]
  have : (M + 1 + 2) / 4 = (M + 3) / 4 := by ring_nf
  rw [this]
  omega

theorem good_D1_big (M : Nat) (hM : Mbig ≤ M) : Good (D 1) M graham := by
  set B := M - 188 with hB
  have hB' : 3 * 2 ^ 128 + 12 ≤ B := by unfold Mbig at hM; omega
  have h := succ_good [star 1] 3 B φP3 φP3_mono (by omega)
    (fun O hO => good_P3 O hO) 64 M (by simp [T.size, T.sizeL]; unfold Mbig at hM; omega)
    (by simp [T.size, T.sizeL]; unfold Mbig at hM; omega)
    (by simp [T.size, T.sizeL]; unfold Mbig at hM; omega)
  rw [D1_eq]
  refine h.le ?_
  set ψ := psi φP3 B
  have hg4 := four_le_grahamSeq
  have inv : ∀ i, Cc (grahamSeq i) * 3 ≤ B + ψ^[i] 0 + 2 ∧ grahamSeq i + 2 ≤ B + ψ^[i] 0 := by
    intro i
    induction i with
    | zero =>
      simp only [Function.iterate_zero, id, Nat.add_zero]
      have := Cc_bound 4
      have h4 : grahamSeq 0 = 4 := rfl
      rw [h4]
      have : (2 : Nat) ^ (2 ^ (4 + 3)) = 2 ^ 128 := by norm_num
      omega
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hl := le_lb ih.1 ih.2
      have hs : ψ (ψ^[i] 0) = ψ^[i] 0 + φP3 (B + ψ^[i] 0) := rfl
      have hφ : lb (B + ψ^[i] 0) + 1 ≤ φP3 (B + ψ^[i] 0) := by unfold φP3; omega
      rw [a_succ_three, ← grahamSeq_succ] at hl
      have hbig := a_big (grahamSeq i) (grahamSeq (i + 1)) (by have := hg4 i; omega) (hg4 _)
      have hcb := Cc_bound (grahamSeq (i + 1))
      have hlt : grahamSeq (i + 1) + 3 < 2 ^ (grahamSeq (i + 1) + 3) := Nat.lt_two_pow_self
      have hlt2 : 2 ^ (grahamSeq (i + 1) + 3) < 2 ^ (2 ^ (grahamSeq (i + 1) + 3)) :=
        Nat.lt_two_pow_self
      omega
  rw [show (64 : Nat) = 63 + 1 from rfl, Function.iterate_succ_apply']
  have hl := le_lb (inv 63).1 (inv 63).2
  have hφ : lb (B + ψ^[63] 0) + 1 ≤ φP3 (B + ψ^[63] 0) := by unfold φP3; omega
  rw [a_succ_three, ← grahamSeq_succ] at hl
  have := three_mul_le_a (grahamSeq 63) (grahamSeq (63 + 1))
  have hs : ψ (ψ^[63] 0) = ψ^[63] 0 + φP3 (B + ψ^[63] 0) := rfl
  have e64 : graham = grahamSeq (63 + 1) := rfl
  rw [e64]
  omega

/-- The guaranteed length for consuming `ω^{ω+1}`. -/
def Φ1 (M : Nat) : Nat := max (2 + 3 ^ ((M + 3) / 4)) (if Mbig ≤ M then graham else 0)

theorem Φ1_mono : Monotone Φ1 := fun x y h => by
  unfold Φ1
  have h1 : 3 ^ ((x + 3) / 4) ≤ 3 ^ ((y + 3) / 4) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (by omega))
  by_cases hx : Mbig ≤ x
  · have hy : Mbig ≤ y := hx.trans h
    simp [hx, hy]; omega
  · simp only [hx, ite_false]
    split_ifs <;> omega

theorem good_D1 (M : Nat) (hM : 4 ≤ M) : Good (D 1) M (Φ1 M) := by
  unfold Φ1
  rcases le_total (2 + 3 ^ ((M + 3) / 4)) (if Mbig ≤ M then graham else 0) with h | h
  · rw [max_eq_right h]
    split_ifs with hb
    · exact good_D1_big M hb
    · exact (good_D1_small M hM).le (Nat.zero_le _)
  · rw [max_eq_left h]; exact good_D1_small M hM

/-! ## `ω^{ω+2}` -/

theorem D2_eq : D 2 = .node () (lf :: [lf, star 1]) := by simp [D, List.replicate_succ]
theorem D1_eq' : D 1 = .node () [lf, star 1] := by simp [D]

theorem psi2_big : graham ≤ (psi Φ1 6)^[5] 0 := by
  set ψ := psi Φ1 6
  have hmono := psi_mono Φ1_mono 6
  have hΦ : ∀ T, 2 + 3 ^ ((6 + T + 3) / 4) ≤ ψ T - T := fun T => by
    have := le_max_left (2 + 3 ^ ((6 + T + 3) / 4)) (if Mbig ≤ 6 + T then graham else 0)
    simp only [ψ, psi, Φ1] at this ⊢; omega
  have hψ : ∀ T, T ≤ ψ T := le_psi Φ1 6
  have L1 : 11 ≤ ψ 0 := by
    have h := hΦ 0
    have : 3 ^ 2 ≤ 3 ^ ((6 + 0 + 3) / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have L2 : ∀ T, 11 ≤ T → 256 ≤ ψ T := fun T hT => by
    have h := hΦ T; have h' := hψ T
    have : 3 ^ 5 ≤ 3 ^ ((6 + T + 3) / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have L3 : ∀ T, 256 ≤ T → 400 ≤ ψ T := fun T hT => by
    have h := hΦ T; have h' := hψ T
    have : 3 ^ 6 ≤ 3 ^ ((6 + T + 3) / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have L4 : ∀ T, 400 ≤ T → Mbig ≤ ψ T := fun T hT => by
    have h := hΦ T; have h' := hψ T
    have h1 : 3 ^ 100 ≤ 3 ^ ((6 + T + 3) / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : Mbig ≤ 3 ^ 100 := by unfold Mbig; norm_num
    omega
  have L5 : ∀ T, Mbig ≤ T → graham ≤ ψ T := fun T hT => by
    have hif : (if Mbig ≤ 6 + T then graham else 0) = graham := ite_eq_left (by omega)
    simp only [ψ, psi, Φ1]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  exact L5 _ (L4 _ (L3 _ (L2 _ L1)))

theorem good_D2 (M : Nat) (hM : 21 ≤ M) : Good (D 2) M graham := by
  have h := succ_good [lf, star 1] 4 6 Φ1 Φ1_mono (by omega)
    (fun O hO => by rw [← D1_eq']; exact good_D1 O hO) 5 M
    (by simp [T.size, T.sizeL]; omega) (by simp [T.size, T.sizeL]; omega)
    (by simp [T.size, T.sizeL]; omega)
  rw [D2_eq]
  exact h.le (by have := psi2_big; omega)

end

end TreeLean
