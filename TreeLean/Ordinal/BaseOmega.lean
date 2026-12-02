import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Base-`Ω` positional arithmetic on `[0, Ω^ω · ω]`

Elementary ordinal arithmetic for the first uncountable ordinal `Ω = ω₁`:
epsilon-number closure properties, base-`Ω` digits `dig Ω m x`, the additive-exponential
closure `DD Ω β`, and positional decomposition below `Ω^ω · ω`.
-/

open Ordinal Order Set

namespace TreeLean.Theta

noncomputable section

/-- The closure of `β ∪ {0, Ω}` under `+` and `ξ ↦ ω^ξ`. -/
inductive DD (Ω β : Ordinal.{0}) : Ordinal.{0} → Prop
  | base {γ : Ordinal.{0}} : γ < β → DD Ω β γ
  | zero : DD Ω β 0
  | omega : DD Ω β Ω
  | add {ξ η : Ordinal.{0}} : DD Ω β ξ → DD Ω β η → DD Ω β (ξ + η)
  | opow {ξ : Ordinal.{0}} : DD Ω β ξ → DD Ω β (ω ^ ξ)

/-- Assumption on `Ω`: an epsilon number. -/
structure GoodOmega (Ω : Ordinal.{0}) : Prop where
  opow_eq : ω ^ Ω = Ω

/-! ## Epsilon numbers -/

theorem eps_pos {β : Ordinal.{0}} (hβ : ω ^ β = β) : 0 < β := hβ ▸ opow_pos _ omega0_pos

theorem eps_principal {β : Ordinal.{0}} (hβ : ω ^ β = β) : IsPrincipal (· + ·) β :=
  hβ ▸ isPrincipal_add_omega0_opow β

theorem eps_one_lt {β : Ordinal.{0}} (hβ : ω ^ β = β) : 1 < β :=
  one_lt_omega0.trans (omega0_lt_of_omega0_opow_eq_self hβ)

theorem eps_limit {β : Ordinal.{0}} (hβ : ω ^ β = β) : IsSuccLimit β :=
  isSuccLimit_of_isPrincipal_add (eps_one_lt hβ) (eps_principal hβ)

theorem add_one_lt_of_limit {β x : Ordinal.{0}} (hl : IsSuccLimit β) (h : x < β) : x + 1 < β := by
  rw [← Order.succ_eq_add_one]; exact hl.succ_lt h

theorem eps_opow_lt {β x : Ordinal.{0}} (hβ : ω ^ β = β) (h : x < β) : ω ^ x < β :=
  calc ω ^ x < ω ^ β := (opow_lt_opow_iff_right one_lt_omega0).2 h
    _ = β := hβ

theorem eps_of_closed {β : Ordinal.{0}} (h0 : 0 < β) (hadd : ∀ x < β, x + 1 < β)
    (hop : ∀ x < β, ω ^ x < β) : ω ^ β = β := by
  have hl : IsSuccLimit β := by
    rw [isSuccLimit_iff, isSuccPrelimit_iff_succ_lt]
    exact ⟨h0.ne', fun x hx => by simpa [Order.succ_eq_add_one] using hadd x hx⟩
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  exact ((isNormal_opow one_lt_omega0).le_iff_forall_le hl).2 fun x hx => (hop x hx).le

/-! ## Ordinal division and remainder by additively principal ordinals -/

theorem add_div_mod_of_lt {P x y : Ordinal.{0}} (hP : IsPrincipal (· + ·) P) (hP0 : P ≠ 0)
    (hy : y < P) : (x + y) / P = x / P ∧ (x + y) % P = x % P + y := by
  have hr : x % P + y < P := hP (mod_lt x hP0) hy
  have he : x + y = P * (x / P) + (x % P + y) := by rw [← add_assoc, div_add_mod]
  rw [he, mul_add_div _ hP0, div_eq_zero_of_lt hr, add_zero, mul_add_mod_self, mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

theorem add_div_mod_of_le {P x y : Ordinal.{0}} (hP : IsPrincipal (· + ·) P) (hP0 : P ≠ 0)
    (hy : P ≤ y) : (x + y) / P = x / P + y / P ∧ (x + y) % P = y % P := by
  have hb : 1 ≤ y / P := one_le_iff_pos.2 ((div_pos hP0).2 hy)
  have habs : x % P + P * (y / P) = P * (y / P) := by
    obtain ⟨c, hc⟩ : ∃ c, y / P = 1 + c := ⟨_, (Ordinal.add_sub_cancel_of_le hb).symm⟩
    rw [hc, mul_add, mul_one, ← add_assoc, hP.add_eq_right (mod_lt x hP0)]
  have hs := mod_lt y hP0
  have he : x + y = P * (x / P + y / P) + y % P := by
    calc x + y = (P * (x / P) + x % P) + (P * (y / P) + y % P) := by rw [div_add_mod, div_add_mod]
      _ = P * (x / P) + (x % P + P * (y / P)) + y % P := by simp only [add_assoc]
      _ = _ := by rw [habs, mul_add]
  rw [he, mul_add_div _ hP0, div_eq_zero_of_lt hs, add_zero, mul_add_mod_self, mod_eq_of_lt hs]
  exact ⟨rfl, rfl⟩

/-! ## Base-`Ω` digits -/

section Digits

variable {Ω : Ordinal.{0}} (hΩ : GoodOmega Ω)
include hΩ

theorem Omega_pos : 0 < Ω := eps_pos hΩ.opow_eq
theorem one_lt_Omega : 1 < Ω := eps_one_lt hΩ.opow_eq
theorem Omega_limit : IsSuccLimit Ω := eps_limit hΩ.opow_eq

theorem pow_pos' (k : ℕ) : 0 < Ω ^ k := by
  rw [← opow_natCast]; exact opow_pos _ (Omega_pos hΩ)

theorem pow_ne_zero' (k : ℕ) : Ω ^ k ≠ 0 := (pow_pos' hΩ k).ne'

theorem pow_eq_opow (k : ℕ) : Ω ^ k = ω ^ (Ω * k) := by
  rw [opow_mul, hΩ.opow_eq, opow_natCast]

theorem pow_principal (k : ℕ) : IsPrincipal (· + ·) (Ω ^ k) := by
  rw [pow_eq_opow hΩ]; exact isPrincipal_add_omega0_opow _

theorem pow_le_pow' {k m : ℕ} (h : k ≤ m) : Ω ^ k ≤ Ω ^ m := by
  rw [← opow_natCast, ← opow_natCast]
  exact opow_le_opow_right (Omega_pos hΩ) (by exact_mod_cast h)

theorem pow_lt_pow' {k m : ℕ} (h : k < m) : Ω ^ k < Ω ^ m := by
  rw [← opow_natCast, ← opow_natCast]
  exact (opow_lt_opow_iff_right (one_lt_Omega hΩ)).2 (by exact_mod_cast h)

theorem one_lt_pow' {k : ℕ} (hk : 1 ≤ k) : 1 < Ω ^ k :=
  (pow_zero Ω) ▸ pow_lt_pow' hΩ (by omega)

theorem pow_lt_W (n : ℕ) : Ω ^ n < Ω ^ ω := by
  rw [← opow_natCast]; exact (opow_lt_opow_iff_right (one_lt_Omega hΩ)).2 (natCast_lt_omega0 n)

omit hΩ in
theorem pow_mul_W (k : ℕ) : Ω ^ k * Ω ^ ω = Ω ^ ω := by
  rw [← opow_natCast, ← opow_add, natCast_add_omega0]

theorem W_ne_zero : Ω ^ ω ≠ 0 := (opow_pos _ (Omega_pos hΩ)).ne'

theorem exists_lt_pow_of_lt_W {η : Ordinal.{0}} (h : η < Ω ^ ω) : ∃ n : ℕ, η < Ω ^ (n + 1) := by
  obtain ⟨c, hc, hη⟩ := (lt_opow_of_isSuccLimit (Omega_pos hΩ).ne' isSuccLimit_omega0).1 h
  obtain ⟨k, rfl⟩ := lt_omega0.1 hc
  rw [opow_natCast] at hη
  exact ⟨k, hη.trans_le (pow_le_pow' hΩ (by omega))⟩

variable (Ω) in
omit hΩ in
/-- The base-`Ω` digit at position `m`. -/
def dig (m : ℕ) (x : Ordinal.{0}) : Ordinal.{0} := x % Ω ^ (m + 1) / Ω ^ m

variable (Ω) in
omit hΩ in
/-- The digits at positions `n, …, 1`, most significant first. -/
def digs : ℕ → Ordinal.{0} → List Ordinal.{0}
  | 0, _ => []
  | n + 1, x => dig Ω (n + 1) x :: digs n x

omit hΩ in
theorem digs_length (n : ℕ) (x : Ordinal.{0}) : (digs Ω n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digs, ih]

omit hΩ in
theorem mem_digs {n : ℕ} {x v : Ordinal.{0}} (h : v ∈ digs Ω n x) :
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ v = dig Ω m x := by
  induction n with
  | zero => simp [digs] at h
  | succ n ih =>
    simp only [digs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨n + 1, by omega, le_rfl, rfl⟩
    · obtain ⟨m, h1, h2, h3⟩ := ih h; exact ⟨m, h1, by omega, h3⟩

omit hΩ in
theorem digs_congr {n : ℕ} {x y : Ordinal.{0}}
    (h : ∀ m, 1 ≤ m → m ≤ n → dig Ω m x = dig Ω m y) : digs Ω n x = digs Ω n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [digs]
    rw [h (n + 1) (by omega) le_rfl, ih fun m h1 h2 => h m h1 (by omega)]

omit hΩ in
theorem dig_zero (x : Ordinal.{0}) : dig Ω 0 x = x % Ω := by simp [dig]

theorem dig_lt (m : ℕ) (x : Ordinal.{0}) : dig Ω m x < Ω := by
  have h := mod_lt x (pow_ne_zero' hΩ (m + 1))
  rw [pow_succ, lt_mul_iff_div_lt (pow_ne_zero' hΩ m)] at h
  exact h

omit hΩ in
theorem dig_of_lt_succ {m : ℕ} {x : Ordinal.{0}} (h : x < Ω ^ (m + 1)) :
    dig Ω m x = x / Ω ^ m := by rw [dig, mod_eq_of_lt h]

theorem dig_eq_zero_of_lt {m : ℕ} {x : Ordinal.{0}} (h : x < Ω ^ m) : dig Ω m x = 0 := by
  rw [dig_of_lt_succ (h.trans_le (pow_le_pow' hΩ (by omega))), div_eq_zero_of_lt h]

omit hΩ in
theorem dig_mod {m k : ℕ} (h : m < k) (x : Ordinal.{0}) : dig Ω m (x % Ω ^ k) = dig Ω m x := by
  have hd : Ω ^ (m + 1) ∣ Ω ^ k := ⟨Ω ^ (k - (m + 1)), by rw [← pow_add]; congr 1; omega⟩
  rw [dig, dig, mod_mod_of_dvd _ hd]

omit hΩ in
theorem dig_mul_add {m k : ℕ} (h : m < k) (a x : Ordinal.{0}) :
    dig Ω m (Ω ^ k * a + x) = dig Ω m x := by
  have he : Ω ^ k * a = Ω ^ (m + 1) * (Ω ^ (k - (m + 1)) * a) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [dig, dig, he, mul_add_mod_self]

omit hΩ in
theorem lt_pow_succ_of {k : ℕ} {a x : Ordinal.{0}} (ha : a < Ω) (hx : x < Ω ^ k) :
    Ω ^ k * a + x < Ω ^ (k + 1) :=
  calc Ω ^ k * a + x < Ω ^ k * a + Ω ^ k := (add_lt_add_iff_left _).2 hx
    _ = Ω ^ k * succ a := (mul_succ _ _).symm
    _ ≤ Ω ^ k * Ω := mul_le_mul_right (Order.succ_le_of_lt ha) _
    _ = Ω ^ (k + 1) := (pow_succ _ _).symm

theorem dig_top {k : ℕ} {a x : Ordinal.{0}} (ha : a < Ω) (hx : x < Ω ^ k) :
    dig Ω k (Ω ^ k * a + x) = a := by
  rw [dig_of_lt_succ (lt_pow_succ_of ha hx), mul_add_div _ (pow_ne_zero' hΩ k),
    div_eq_zero_of_lt hx, add_zero]

theorem dig_above {k m : ℕ} (h : k < m) {a x : Ordinal.{0}} (ha : a < Ω) (hx : x < Ω ^ k) :
    dig Ω m (Ω ^ k * a + x) = 0 :=
  dig_eq_zero_of_lt hΩ ((lt_pow_succ_of ha hx).trans_le (pow_le_pow' hΩ h))

omit hΩ in
@[simp] theorem dig_zero_arg (m : ℕ) : dig Ω m 0 = 0 := by simp [dig]

/-- Digits of a member of `DD β` lie below `β`. -/
theorem dig_lt_of_DD {β ξ : Ordinal.{0}} (hβ : ω ^ β = β) (hβΩ : β ≤ Ω) (h : DD Ω β ξ) :
    ∀ m, dig Ω m ξ < β := by
  induction h with
  | @base γ hγ =>
    intro m
    have hγΩ := hγ.trans_le hβΩ
    rcases m with _ | m
    · rw [dig_zero, mod_eq_of_lt hγΩ]; exact hγ
    · rw [dig_eq_zero_of_lt hΩ (hγΩ.trans_le ((pow_one Ω).symm.trans_le (pow_le_pow' hΩ (by omega))))]
      exact eps_pos hβ
  | zero => intro m; rw [dig_zero_arg]; exact eps_pos hβ
  | omega =>
    intro m
    have key : dig Ω m Ω = dig Ω m (Ω ^ 1 * 1 + 0) := by rw [pow_one, mul_one, add_zero]
    rw [key]
    rcases lt_trichotomy m 1 with h | rfl | h
    · rw [dig_mul_add h, dig_zero_arg]; exact eps_pos hβ
    · rw [dig_top hΩ (one_lt_Omega hΩ) (pow_pos' hΩ 1)]; exact eps_one_lt hβ
    · rw [dig_above hΩ h (one_lt_Omega hΩ) (pow_pos' hΩ 1)]; exact eps_pos hβ
  | @add ξ η _ _ ih1 ih2 =>
    intro m
    have hP := pow_principal hΩ (m + 1)
    have hP0 := pow_ne_zero' hΩ (m + 1)
    by_cases hη : Ω ^ (m + 1) ≤ η
    · rw [dig, (add_div_mod_of_le hP hP0 hη).2]; exact ih2 m
    · push Not at hη
      rw [dig, (add_div_mod_of_lt hP hP0 hη).2]
      have hQ := pow_principal hΩ m
      have hQ0 := pow_ne_zero' hΩ m
      by_cases hη' : Ω ^ m ≤ η
      · rw [(add_div_mod_of_le hQ hQ0 hη').1]
        have h2 := ih2 m
        rw [dig_of_lt_succ hη] at h2
        exact eps_principal hβ (ih1 m) h2
      · push Not at hη'
        rw [(add_div_mod_of_lt hQ hQ0 hη').1]; exact ih1 m
  | @opow ξ _ ih =>
    intro m
    by_cases hξ : ξ < Ω * ω
    · obtain ⟨k, hk⟩ := lt_omega0.1 ((lt_mul_iff_div_lt (Omega_pos hΩ).ne').1 hξ)
      have hs : ξ % Ω < Ω := mod_lt _ (Omega_pos hΩ).ne'
      have hsβ : ξ % Ω < β := by have := ih 0; rwa [dig_zero] at this
      have he : ω ^ ξ = Ω ^ k * ω ^ (ξ % Ω) + 0 := by
        conv_lhs => rw [← div_add_mod ξ Ω]
        rw [opow_add, hk, ← pow_eq_opow hΩ, add_zero]
      have ha : ω ^ (ξ % Ω) < Ω := eps_opow_lt hΩ.opow_eq hs
      rw [he]
      rcases lt_trichotomy m k with h | rfl | h
      · rw [dig_mul_add h, dig_zero_arg]; exact eps_pos hβ
      · rw [dig_top hΩ ha (pow_pos' hΩ m)]; exact eps_opow_lt hβ hsβ
      · rw [dig_above hΩ h ha (pow_pos' hΩ k)]; exact eps_pos hβ
    · push Not at hξ
      have he : ω ^ ξ = Ω ^ (m + 1) * (Ω ^ ω * ω ^ (ξ - Ω * ω)) := by
        have hW : Ω ^ ω = ω ^ (Ω * ω) := by rw [opow_mul, hΩ.opow_eq]
        rw [← mul_assoc, pow_mul_W, hW, ← opow_add, Ordinal.add_sub_cancel_of_le hξ]
      rw [dig, he, mul_mod, zero_div]; exact eps_pos hβ

/-! ### Generating ordinals in `DD` -/

omit hΩ in
theorem DD.mul_nat {β x : Ordinal.{0}} (h : DD Ω β x) : ∀ n : ℕ, DD Ω β (x * n)
  | 0 => by simpa using DD.zero
  | n + 1 => by rw [Nat.cast_succ, mul_add, mul_one]; exact .add (h.mul_nat n) h

omit hΩ in
theorem DD.one {β : Ordinal.{0}} : DD Ω β 1 := by simpa using (DD.zero (Ω := Ω) (β := β)).opow

omit hΩ in
theorem DD.opow_mul {β y : Ordinal.{0}} (hy : DD Ω β y) : ∀ a < β, DD Ω β (ω ^ y * a) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a IH =>
  intro ha
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using DD.zero
  · obtain ⟨k, hk⟩ := lt_omega0.1 (div_opow_log_lt a one_lt_omega0)
    have hr := mod_opow_log_lt_self ω ha0
    have he : ω ^ y * a = ω ^ (y + log ω a) * k + ω ^ y * (a % ω ^ log ω a) := by
      conv_lhs => rw [← div_add_mod a (ω ^ log ω a)]
      rw [mul_add, ← mul_assoc, ← opow_add, hk]
    rw [he]
    exact .add ((DD.opow (.add hy (.base ((log_le_self _ _).trans_lt ha)))).mul_nat k)
      (IH _ hr (hr.trans ha))

theorem DD.pow_mul {β a : Ordinal.{0}} (k : ℕ) (ha : a < β) : DD Ω β (Ω ^ k * a) := by
  rw [pow_eq_opow hΩ]; exact (DD.omega.mul_nat k).opow_mul _ ha

theorem W_eq_opow : Ω ^ ω = ω ^ (Ω * ω) := by rw [opow_mul, hΩ.opow_eq]

theorem Omega_mul_omega : Ω * ω = ω ^ (Ω + 1) := by rw [opow_add, opow_one, hΩ.opow_eq]

theorem DD.W {β : Ordinal.{0}} : DD Ω β (Ω ^ ω) := by
  rw [W_eq_opow hΩ, Omega_mul_omega hΩ]; exact .opow (.opow (.add .omega .one))

theorem DD.W_mul {β : Ordinal.{0}} (i : ℕ) : DD Ω β (Ω ^ ω * i) := (DD.W hΩ).mul_nat i

theorem W_mul_omega : Ω ^ ω * ω = ω ^ (Ω * ω + 1) := by
  rw [opow_add, opow_one, W_eq_opow hΩ]

theorem DD.W_omega {β : Ordinal.{0}} : DD Ω β (Ω ^ ω * ω) := by
  rw [W_mul_omega hΩ, Omega_mul_omega hΩ]; exact .opow (.add (.opow (.add .omega .one)) .one)

theorem DD.of_digs {β : Ordinal.{0}} : ∀ (n : ℕ) {η : Ordinal.{0}}, η < Ω ^ (n + 1) →
    (∀ m ≤ n, dig Ω m η < β) → DD Ω β η
  | 0, η, hη, hd => by
    have h := hd 0 le_rfl
    rw [dig_zero, mod_eq_of_lt (by simpa using hη)] at h
    exact .base h
  | n + 1, η, hη, hd => by
    rw [← div_add_mod η (Ω ^ (n + 1))]
    have h1 := hd (n + 1) le_rfl
    rw [dig_of_lt_succ hη] at h1
    refine .add (DD.pow_mul hΩ _ h1) (DD.of_digs n (mod_lt _ (pow_ne_zero' hΩ _)) fun m hm => ?_)
    rw [dig_mod (by omega)]; exact hd m (by omega)

/-! ### Splitting at multiples of `Ω^ω` -/

omit hΩ in
theorem dig_W_mul_add (m i : ℕ) (η : Ordinal.{0}) : dig Ω m (Ω ^ ω * i + η) = dig Ω m η := by
  rw [dig, dig, ← pow_mul_W (m + 1), mul_assoc, mul_add_mod_self]

omit hΩ in
theorem W_mul_add_lt_succ {i : ℕ} {η : Ordinal.{0}} (h : η < Ω ^ ω) :
    Ω ^ ω * i + η < Ω ^ ω * ↑(i + 1) := by
  rw [Nat.cast_succ, mul_add, mul_one]; exact (add_lt_add_iff_left _).2 h

omit hΩ in
theorem W_mul_add_lt {i j : ℕ} {η : Ordinal.{0}} (h : η < Ω ^ ω) (hij : i < j) :
    Ω ^ ω * i + η < Ω ^ ω * j :=
  (W_mul_add_lt_succ h).trans_le (mul_le_mul_right (by exact_mod_cast hij) _)

omit hΩ in
theorem W_mul_add_lt_omega {i : ℕ} {η : Ordinal.{0}} (h : η < Ω ^ ω) :
    Ω ^ ω * i + η < Ω ^ ω * ω :=
  (W_mul_add_lt_succ h).trans_le (mul_le_mul_right (natCast_lt_omega0 _).le _)

theorem exists_decomp {ξ : Ordinal.{0}} (h : ξ < Ω ^ ω * ω) :
    ∃ (i : ℕ) (η : Ordinal.{0}), η < Ω ^ ω ∧ ξ = Ω ^ ω * i + η := by
  obtain ⟨i, hi⟩ := lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero hΩ)).1 h)
  exact ⟨i, ξ % Ω ^ ω, mod_lt _ (W_ne_zero hΩ), by rw [← hi, div_add_mod]⟩

theorem dd_iff_finite_digits {β ξ : Ordinal.{0}} (he : ω ^ β = β) (hb : β ≤ Ω)
    (hx : ξ ≤ Ω ^ ω * ω) : DD Ω β ξ ↔ ∀ m : ℕ, dig Ω m ξ < β := by
  refine ⟨dig_lt_of_DD hΩ he hb, fun hd => ?_⟩
  rcases hx.lt_or_eq with h | rfl
  · obtain ⟨i, η, hη, rfl⟩ := exists_decomp hΩ h
    obtain ⟨n, hn⟩ := exists_lt_pow_of_lt_W hΩ hη
    exact .add (DD.W_mul hΩ i) (DD.of_digs hΩ n hn fun m _ => by
      simpa only [dig_W_mul_add] using hd m)
  · exact DD.W_omega hΩ

end Digits

/-! ## The first uncountable ordinal -/

/-- The first uncountable ordinal `ω₁`. -/
abbrev omegaOne : Ordinal.{0} := (Cardinal.aleph 1).ord

/-- Functions sending countable ordinals to countable ordinals. -/
def Pres (F : Ordinal.{0} → Ordinal.{0}) : Prop := ∀ x < omegaOne, F x < omegaOne

theorem omega0_lt_omegaOne : ω < omegaOne := by
  rw [omegaOne, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]; exact Cardinal.aleph0_lt_aleph_one

theorem pres_opow : Pres fun x => ω ^ x := fun _ hx =>
  Ordinal.isPrincipal_opow_ord Cardinal.aleph0_lt_aleph_one.le omega0_lt_omegaOne hx

/-- `ω₁` is an epsilon number. -/
theorem goodOmega_omegaOne : GoodOmega omegaOne where
  opow_eq := eps_of_closed (Cardinal.ord_pos.2 (Cardinal.aleph_pos 1))
    (fun _ hx => add_one_lt_of_limit (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le) hx)
    pres_opow

end

end TreeLean.Theta
