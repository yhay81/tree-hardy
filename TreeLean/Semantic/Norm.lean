import TreeLean.Semantic.Sequence
import TreeLean.Ordinal.HardyRun

/-!
# Intrinsic ordinal norm, global strict regularity, and regular descent to Hardy

This module establishes Section 5 directly on `Ordinal.{0}` with zero auxiliary syntax trees:
* unfolding and algebraic laws for the intrinsic ordinal norm `norm` (`N(α)`);
* the syntax-free principal budget (`norm_collapse_ge_two`, `norm_collapse_degree`,
  `norm_collapse_digit`);
* **Global Strict Regularity** (`sem_strict_regular`): for every limit `α < Λ`,
  `β < α ∧ norm β ≤ x → β < semSteps.bracket α x`;
* the standalone Bachmann-free **Regular Descent-to-Hardy Theorem** (`regular_descent_below`),
  stated purely in terms of `norm (collapse (big + α i))`.
-/

namespace TreeLean.Semantic
open Ordinal Order TreeLean.Theta TreeLean.FDW
noncomputable section
open Classical

/-! ## 1. Unfolding and basic bounds for `norm` -/

private theorem sup_range_eq_of_zero {f : ℕ → ℕ} {m₁ m₂ : ℕ}
    (h₁ : ∀ j ≥ m₁, f j = 0) (h₂ : ∀ j ≥ m₂, f j = 0) :
    (Finset.range m₁).sup f = (Finset.range m₂).sup f := by
  refine le_antisymm (Finset.sup_le fun j hj => ?_) (Finset.sup_le fun j hj => ?_)
  · by_cases hlt : j < m₂
    · exact Finset.le_sup (f := f) (Finset.mem_range.2 hlt)
    · rw [h₂ j (not_lt.1 hlt)]; exact Nat.zero_le _
  · by_cases hlt : j < m₁
    · exact Finset.le_sup (f := f) (Finset.mem_range.2 hlt)
    · rw [h₁ j (not_lt.1 hlt)]; exact Nat.zero_le _

theorem norm_zero : norm 0 = 1 := by
  rw [norm]; simp

theorem norm_pos (a : Ordinal.{0}) : 1 ≤ norm a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [norm]
    dsimp only
    split_ifs with ha htail
    · omega
    · have h1 := ih (a - ω ^ Ordinal.log ω a) (Ordinal.sub_omega0_opow_log_lt ha)
      omega
    · omega
    · omega

theorem norm_sum_cnf {e r : Ordinal.{0}} (hr0 : r ≠ 0) (hp : ω ^ e + r < ω ^ e * ω) :
    norm (ω ^ e + r) = norm (ω ^ e) + norm r := by
  have hne : ω ^ e + r ≠ 0 := ((opow_pos e omega0_pos).trans_le le_self_add).ne'
  have hlog : Ordinal.log ω (ω ^ e + r) = e := by
    refine le_antisymm ?_ (le_log_of_opow_le one_lt_omega0 le_self_add)
    rw [← Order.lt_add_one_iff, ← opow_lt_opow_iff_right one_lt_omega0, opow_add_one]
    exact (Ordinal.opow_log_le_self ω hne).trans_lt hp
  conv_lhs => rw [norm]
  dsimp only
  rw [dite_eq_right hne]
  simp only [hlog, Ordinal.add_sub_cancel]
  rw [dite_eq_left hr0]

def normDigFn (ξ : Ordinal.{0}) (j : ℕ) : ℕ :=
  let c := dig big j ξ
  if c = 0 then 0
  else max j (if 1 ≤ ξ / weight ∧ c = 1 then 0 else norm c)

private theorem normDigFn_zero_of_bound {ξ : Ordinal.{0}} {m j : ℕ}
    (hm : ξ % weight < big ^ m) (hj : m ≤ j) : normDigFn ξ j = 0 := by
  have hdiv := div_add_mod ξ weight
  have hdig0 : dig big j ξ = 0 := by
    conv_lhs => rw [← hdiv]
    unfold dig
    have hpow_dvd : big ^ (j + 1) ∣ weight * (ξ / weight) :=
      dvd_mul_of_dvd_left (pow_dvd_weight (j + 1)) _
    obtain ⟨k, hk⟩ := hpow_dvd
    rw [hk, mul_add_mod_self]
    have hlt1 : ξ % weight < big ^ (j + 1) :=
      hm.trans_le (pow_le_pow' goodOmega_omegaOne (hj.trans (Nat.le_succ j)))
    rw [mod_eq_of_lt hlt1]
    exact div_eq_zero_of_lt (hm.trans_le (pow_le_pow' goodOmega_omegaOne hj))
  unfold normDigFn
  dsimp only
  rw [hdig0, ite_eq_left rfl]

theorem norm_principal_ge_limit {a : Ordinal.{0}} (ha : limitOrdinal ≤ a)
    (hp : ∃ e : Ordinal.{0}, a = ω ^ e) : norm a = 1 := by
  obtain ⟨e, rfl⟩ := hp
  have hne0 : ω ^ e ≠ 0 := (opow_pos e omega0_pos).ne'
  have hlog : ω ^ Ordinal.log ω (ω ^ e) = ω ^ e := by rw [log_opow one_lt_omega0]
  have htail : ¬ ω ^ e - ω ^ Ordinal.log ω (ω ^ e) ≠ 0 := by rw [hlog, Ordinal.sub_self]; simp
  have hnotlt : ¬ (ω ^ e < limitOrdinal ∧ ∃ (ξ : Ordinal.{0}) (m : ℕ),
      ξ < endpoint ∧ ξ % weight < big ^ m ∧ collapse ξ = ω ^ e ∧ affordable ξ (ω ^ e)) :=
    fun h => ha.not_gt h.1
  conv_lhs => rw [norm]
  dsimp only
  rw [dite_eq_right hne0, dite_eq_right htail, dite_eq_right hnotlt]

theorem norm_collapse {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    (hcol : collapse ξ < limitOrdinal) {m : ℕ}
    (hm : ξ % weight < big ^ m) :
    norm (collapse ξ) = 1 + ((Finset.range m).sup (normDigFn ξ) ⊔ 1) := by
  have hc := (collapse_isLeast hξ.le).1
  obtain ⟨e, he⟩ := hc.2.1
  have hpos : 0 < collapse ξ := hc.2.2.1.1
  have hne0 : collapse ξ ≠ 0 := pos_iff_ne_zero.1 hpos
  have hlog : ω ^ Ordinal.log ω (collapse ξ) = collapse ξ := by
    rw [he, log_opow one_lt_omega0]
  have htail0 : collapse ξ - ω ^ Ordinal.log ω (collapse ξ) = 0 := by
    rw [hlog, Ordinal.sub_self]
  have hex : collapse ξ < limitOrdinal ∧ ∃ (ξ' : Ordinal.{0}) (m' : ℕ),
      ξ' < endpoint ∧ ξ' % weight < big ^ m' ∧ collapse ξ' = collapse ξ ∧
      affordable ξ' (collapse ξ) := ⟨hcol, ξ, m, hξ, hm, rfl, hc.2.2.1⟩
  conv_lhs => rw [norm]
  dsimp only
  rw [dite_eq_right hne0]
  have hnot_tail : ¬ collapse ξ - ω ^ Ordinal.log ω (collapse ξ) ≠ 0 := not_not.2 htail0
  rw [dite_eq_right hnot_tail, dite_eq_left hex]
  let ξ' := Classical.choose hex.2
  let m' := Classical.choose (Classical.choose_spec hex.2)
  have hspec := Classical.choose_spec (Classical.choose_spec hex.2)
  have hξ_eq : ξ' = ξ := collapse_injective_on hspec.1.le hξ.le hspec.2.2.1
  have hfn_eq : (Finset.range m').sup (normDigFn ξ') = (Finset.range m).sup (normDigFn ξ) := by
    rw [hξ_eq]
    exact sup_range_eq_of_zero
      (fun j hj => normDigFn_zero_of_bound (hξ_eq ▸ hspec.2.1) hj)
      (fun j hj => normDigFn_zero_of_bound hm hj)
  exact congrArg (fun k => 1 + (k ⊔ 1)) hfn_eq

theorem norm_collapse_le {ξ : Ordinal.{0}} (hξ : ξ < endpoint) {m : ℕ}
    (hm : ξ % weight < big ^ m) :
    norm (collapse ξ) ≤ 1 + ((Finset.range m).sup (normDigFn ξ) ⊔ 1) := by
  by_cases hcol : collapse ξ < limitOrdinal
  · exact (norm_collapse hξ hcol hm).le
  · rw [norm_principal_ge_limit (not_lt.1 hcol) (collapse_isLeast hξ.le).1.2.1]
    omega

theorem exists_mod_lt_pow (ξ : Ordinal.{0}) : ∃ m : ℕ, ξ % weight < big ^ m := by
  have hmod : ξ % weight < weight := mod_lt ξ (opow_pos ω (Omega_pos goodOmega_omegaOne)).ne'
  obtain ⟨d, hd⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne hmod
  exact ⟨d + 1, hd⟩

/-! ## 2. Concrete values and principal budget of `norm` -/

theorem norm_collapse_ge_two {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    (hcol : collapse ξ < limitOrdinal) :
    2 ≤ norm (collapse ξ) := by
  obtain ⟨m, hm⟩ := exists_mod_lt_pow ξ
  rw [norm_collapse hξ hcol hm]
  omega

theorem norm_ne_zero_ge_two {a : Ordinal.{0}} (ha0 : a ≠ 0) (ha : a < limitOrdinal) :
    2 ≤ norm a := by
  by_cases htail : a - ω ^ Ordinal.log ω a ≠ 0
  · rw [norm]
    dsimp only
    rw [dite_eq_right ha0, dite_eq_left htail]
    have h1 := norm_pos (ω ^ Ordinal.log ω a)
    have h2 := norm_pos (a - ω ^ Ordinal.log ω a)
    omega
  · push Not at htail
    have hp_eq : ω ^ Ordinal.log ω a = a := by
      have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω ha0)
      rwa [htail, add_zero] at h
    obtain ⟨ξ, hξ_lt, rfl⟩ := principal_preimage ha ⟨Ordinal.log ω a, hp_eq.symm⟩
    exact norm_collapse_ge_two hξ_lt ha

private theorem lt_pow_of_dig_zero : ∀ (d : ℕ) {k : ℕ} {r : Ordinal.{0}},
    r < big ^ d → (∀ j ≥ k, dig big j r = 0) → r < big ^ k
  | 0, k, r, hr, _ => hr.trans_le (pow_le_pow' goodOmega_omegaOne (Nat.zero_le k))
  | d + 1, k, r, hr, hall => by
    by_cases hdk : d < k
    · exact hr.trans_le (pow_le_pow' goodOmega_omegaOne (by omega : d + 1 ≤ k))
    · have hd0 : dig big d r = 0 := hall d (not_lt.1 hdk)
      rw [dig, mod_eq_of_lt hr] at hd0
      have hdiv := div_add_mod r (big ^ d)
      rw [hd0, mul_zero, zero_add] at hdiv
      have hr' : r < big ^ d := hdiv ▸ mod_lt r (pow_ne_zero' goodOmega_omegaOne d)
      exact lt_pow_of_dig_zero d hr' hall

theorem norm_collapse_degree {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    (hcol : collapse ξ < limitOrdinal) :
    ξ % weight < big ^ norm (collapse ξ) := by
  obtain ⟨m, hm⟩ := exists_mod_lt_pow ξ
  obtain ⟨q, r, hr, hξ_eq⟩ := exists_decomp goodOmega_omegaOne hξ
  have hrmod : ξ % weight = r := by rw [hξ_eq, mul_add_mod_self, mod_eq_of_lt hr]
  rw [hrmod]
  refine lt_pow_of_dig_zero m (hrmod ▸ hm) fun j hj => ?_
  by_cases hjm : m ≤ j
  · exact dig_eq_zero_of_lt goodOmega_omegaOne ((hrmod ▸ hm).trans_le (pow_le_pow' goodOmega_omegaOne hjm))
  · by_contra hne
    have hdig_ξ : dig big j ξ ≠ 0 := by rwa [hξ_eq, dig_W_mul_add]
    have hle_fn : j ≤ normDigFn ξ j := by
      unfold normDigFn; dsimp only; rw [ite_eq_right hdig_ξ]; exact le_max_left _ _
    have hle_sup : j ≤ (Finset.range m).sup (normDigFn ξ) :=
      hle_fn.trans (Finset.le_sup (f := normDigFn ξ) (Finset.mem_range.2 (not_le.1 hjm)))
    have hnorm_eq := norm_collapse hξ hcol hm
    omega

theorem norm_collapse_digit {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    (hcol : collapse ξ < limitOrdinal) (j : ℕ) :
    norm (dig big j ξ) < norm (collapse ξ) ∨ (dig big j ξ = 1 ∧ weight ≤ ξ) := by
  by_cases hc0 : dig big j ξ = 0
  · left
    rw [hc0, norm_zero]
    exact norm_collapse_ge_two hξ hcol
  · obtain ⟨m, hm⟩ := exists_mod_lt_pow ξ
    have hj_lt_m : j < m := by
      by_contra! hge
      have hz := normDigFn_zero_of_bound hm hge
      unfold normDigFn at hz; dsimp only at hz
      rw [ite_eq_right hc0] at hz
      by_cases h1 : 1 ≤ ξ / weight ∧ dig big j ξ = 1
      · rw [ite_eq_left h1] at hz
        have hj0 : j = 0 := by omega
        have hm0 : m = 0 := by omega
        subst hm0; simp only [pow_zero] at hm
        have hrm0 : ξ % weight = 0 := Order.lt_one_iff.1 hm
        obtain ⟨q, r, hr, hξ_eq⟩ := exists_decomp goodOmega_omegaOne hξ
        rw [hξ_eq, mul_add_mod_self, mod_eq_of_lt hr] at hrm0
        rw [hξ_eq, dig_W_mul_add, hrm0, dig_zero_arg] at hc0
        exact hc0 rfl
      · rw [ite_eq_right h1] at hz
        have hp := norm_pos (dig big j ξ)
        omega
    by_cases hunit : 1 ≤ ξ / weight ∧ dig big j ξ = 1
    · right
      have h1 : (1 : Ordinal.{0}) ≤ ξ / weight := hunit.1
      refine ⟨hunit.2, ?_⟩
      have hdiv := div_add_mod ξ weight
      calc weight = weight * 1 := (mul_one weight).symm
        _ ≤ weight * (ξ / weight) := mul_le_mul_right h1 weight
        _ ≤ weight * (ξ / weight) + ξ % weight := le_self_add
        _ = ξ := hdiv
    · left
      have hle_fn : norm (dig big j ξ) ≤ normDigFn ξ j := by
        unfold normDigFn; dsimp only; rw [ite_eq_right hc0, ite_eq_right hunit]; exact le_max_right _ _
      have hle_sup : norm (dig big j ξ) ≤ (Finset.range m).sup (normDigFn ξ) :=
        hle_fn.trans (Finset.le_sup (f := normDigFn ξ) (Finset.mem_range.2 hj_lt_m))
      rw [norm_collapse hξ hcol hm]
      omega

theorem norm_one : norm 1 = 2 := by
  have h0_ep : (0 : Ordinal.{0}) < endpoint :=
    mul_pos (opow_pos _ (Omega_pos goodOmega_omegaOne)) omega0_pos
  have h0_lt : collapse 0 < limitOrdinal := by
    rw [collapse_zero]; exact eps_one_lt top_epsilon
  have hm : (0 : Ordinal.{0}) % weight < big ^ 0 := by simp
  have h := norm_collapse h0_ep h0_lt hm
  simpa [collapse_zero] using h

theorem norm_collapse_level (n : ℕ) : norm (collapse (weight * (n : Ordinal.{0}))) = 2 := by
  cases n with
  | zero => simp [collapse_zero, norm_one]
  | succ q =>
    have hlt : weight * ((q + 1 : ℕ) : Ordinal.{0}) < endpoint :=
      mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos ω (Omega_pos goodOmega_omegaOne))
    have hm : (weight * ((q + 1 : ℕ) : Ordinal.{0})) % weight < big ^ 0 := by
      rw [Ordinal.mul_mod, pow_zero]; exact zero_lt_one
    rw [norm_collapse hlt (collapse_level_lt_top (q + 1)) hm]
    simp

theorem norm_nat : ∀ {k : ℕ}, 1 ≤ k → norm (k : Ordinal.{0}) = 2 * k
  | 0, hk => by omega
  | 1, _ => by simpa using norm_one
  | k + 2, _ => by
    have heq : ((k + 2 : ℕ) : Ordinal.{0}) = ω ^ (0 : Ordinal.{0}) + ((k + 1 : ℕ) : Ordinal.{0}) := by
      have h1 : ((k + 2 : ℕ) : Ordinal.{0}) = (((1 + (k + 1) : ℕ)) : Ordinal.{0}) := by
        congr 1; omega
      rw [h1, Nat.cast_add, Nat.cast_one, opow_zero]
    have hr0 : ((k + 1 : ℕ) : Ordinal.{0}) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hp : ω ^ (0 : Ordinal.{0}) + ((k + 1 : ℕ) : Ordinal.{0}) < ω ^ (0 : Ordinal.{0}) * ω := by
      rw [← heq, opow_zero, one_mul]
      exact natCast_lt_omega0 (k + 2)
    rw [heq, norm_sum_cnf hr0 hp, opow_zero, norm_one, norm_nat (Nat.succ_pos k)]
    omega

theorem norm_omega_pow (d : ℕ) : norm (ω ^ (d : Ordinal.{0})) = if d = 0 then 2 else 2 * d + 1 := by
  have hd_ep : (d : Ordinal.{0}) < endpoint :=
    (natCast_lt_omega0 d).trans (omega0_lt_omegaOne.trans_le
      (big_le_weight.trans (le_mul_left weight omega0_pos)))
  have hd_w : (d : Ordinal.{0}) < weight :=
    (natCast_lt_omega0 d).trans (omega0_lt_omegaOne.trans_le big_le_weight)
  have hd_big : (d : Ordinal.{0}) < big := (natCast_lt_omega0 d).trans omega0_lt_omegaOne
  have hm : (d : Ordinal.{0}) % weight < big ^ 1 := by
    rw [mod_eq_of_lt hd_w, pow_one]; exact hd_big
  have hd_col : collapse (d : Ordinal.{0}) < limitOrdinal := by
    rw [collapse_nat d]
    exact eps_opow_lt top_epsilon ((natCast_lt_omega0 d).trans (omega0_lt_of_omega0_opow_eq_self top_epsilon))
  rw [← collapse_nat d, norm_collapse hd_ep hd_col hm]
  have hq0 : (d : Ordinal.{0}) / weight = 0 := div_eq_zero_of_lt hd_w
  have hd0 : dig big 0 (d : Ordinal.{0}) = d := by rw [dig_zero, mod_eq_of_lt hd_big]
  by_cases h0 : d = 0
  · subst h0; simp [Finset.range_one, normDigFn]
  · have hpos : 1 ≤ d := Nat.pos_of_ne_zero h0
    have hnd : (d : Ordinal.{0}) ≠ 0 := by exact_mod_cast h0
    simp only [Finset.range_one, Finset.sup_singleton, normDigFn, hd0, hnd, ite_false,
      hq0, nonpos_iff_eq_zero, one_ne_zero, false_and, Nat.zero_max, norm_nat hpos, h0]
    omega

private theorem collapse_omega : collapse (ω : Ordinal.{0}) = ω ^ (ω : Ordinal.{0}) := by
  have hωp : (ω : Ordinal.{0}) < ω ^ (ω : Ordinal.{0}) := by
    simpa only [opow_one] using
      (isNormal_opow (a := (ω : Ordinal.{0})) one_lt_omega0).strictMono one_lt_omega0
  refine le_antisymm ((small_spec omega0_lt_omegaOne).2 ?_) (small_bounds omega0_lt_omegaOne).1
  refine ⟨pres_opow _ omega0_lt_omegaOne, ⟨_, rfl⟩, (affordable_small omega0_lt_omegaOne).2 hωp,
    fun z hz _ => ?_⟩
  obtain ⟨m, rfl⟩ := lt_omega0.1 hz
  rw [collapse_nat m]
  exact (isNormal_opow one_lt_omega0).strictMono hz

theorem norm_omega_omega : norm ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) = 4 := by
  have hωw := omega0_lt_omegaOne.trans_le big_le_weight
  have hωep := hωw.trans_le (le_mul_left weight omega0_pos)
  have hm : (ω : Ordinal.{0}) % weight < big ^ 1 := by
    rw [mod_eq_of_lt hωw, pow_one]; exact omega0_lt_omegaOne
  have hnω : norm (ω : Ordinal.{0}) = 3 := by simpa using norm_omega_pow 1
  have hd0 : dig big 0 (ω : Ordinal.{0}) = ω := by rw [dig_zero, mod_eq_of_lt omega0_lt_omegaOne]
  have hω_col : collapse (ω : Ordinal.{0}) < limitOrdinal := by
    rw [collapse_omega]
    exact eps_opow_lt top_epsilon (omega0_lt_of_omega0_opow_eq_self top_epsilon)
  rw [← collapse_omega, norm_collapse hωep hω_col hm]
  simp only [Finset.range_one, Finset.sup_singleton, normDigFn, hd0, omega0_ne_zero, ite_false,
    div_eq_zero_of_lt hωw, nonpos_iff_eq_zero, one_ne_zero, false_and, Nat.zero_max, hnω]
  decide

/-! ## 3. Global Strict Regularity of `semSteps` on `[0, Λ)` -/

private theorem mul_omega_regular {e : Ordinal.{0}} (hlim : ω ^ e * ω < limitOrdinal) :
    ∀ (x : ℕ) {β : Ordinal.{0}}, β < ω ^ e * ω → norm β ≤ x → β < ω ^ e * x
  | 0, β, _, hx => absurd hx (not_le.2 (norm_pos β))
  | 1, β, hβ, hx => by
    by_cases h0 : β = 0
    · subst h0; simpa using opow_pos e omega0_pos
    · exact absurd hx (not_le.2 (norm_ne_zero_ge_two h0 (hβ.trans hlim)))
  | m + 2, β, hβ, hx => by
    by_cases hlt : β < ω ^ e
    · exact hlt.trans_le (le_mul_left (ω ^ e) (by exact_mod_cast Nat.succ_pos (m + 1)))
    · push Not at hlt
      let r := β - ω ^ e
      have hβ_eq : ω ^ e + r = β := Ordinal.add_sub_cancel_of_le hlt
      by_cases hr0 : r = 0
      · calc β = ω ^ e * 1 := by rw [← hβ_eq, hr0, add_zero, mul_one]
          _ < ω ^ e * ((m + 2 : ℕ) : Ordinal.{0}) :=
              (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2
                (show (1 : Ordinal.{0}) < ((m + 2 : ℕ) : Ordinal.{0}) by
                  exact_mod_cast (by omega : 1 < m + 2))
      · have hp : ω ^ e + r < ω ^ e * ω := hβ_eq.symm ▸ hβ
        have hnorm_eq := norm_sum_cnf hr0 hp
        rw [hβ_eq] at hnorm_eq
        have he_lt : ω ^ e < limitOrdinal :=
          (lt_mul_of_one_lt_right (opow_pos e omega0_pos) one_lt_omega0).trans hlim
        have hne_ge : 2 ≤ norm (ω ^ e) := norm_ne_zero_ge_two (opow_pos e omega0_pos).ne' he_lt
        have hr_norm : norm r ≤ m + 1 := by omega
        have hr_lt : r < ω ^ e * ((m + 1 : ℕ) : Ordinal.{0}) :=
          mul_omega_regular hlim (m + 1) (le_add_self.trans_lt hp) hr_norm
        have hmul_eq : ω ^ e + ω ^ e * ((m + 1 : ℕ) : Ordinal.{0}) =
            ω ^ e * ((m + 2 : ℕ) : Ordinal.{0}) := by
          calc ω ^ e + ω ^ e * ((m + 1 : ℕ) : Ordinal.{0})
              = ω ^ e * 1 + ω ^ e * ((m + 1 : ℕ) : Ordinal.{0}) := by rw [mul_one]
            _ = ω ^ e * (1 + ((m + 1 : ℕ) : Ordinal.{0})) := (mul_add _ _ _).symm
            _ = ω ^ e * ((m + 2 : ℕ) : Ordinal.{0}) := by
                congr 1; exact_mod_cast (by omega : 1 + (m + 1) = m + 2)
        rw [← hβ_eq, ← hmul_eq]
        exact (add_lt_add_iff_left (ω ^ e)).2 hr_lt

private theorem regular_of_key {α : Ordinal.{0}} (hα : α < limitOrdinal) (key : ℕ → Ordinal.{0})
    (hk : ∀ m ≥ 1, key m < endpoint)
    (hstep : ∀ m ≥ 1, semSteps.bracket α m = collapse (key m))
    (hgap : ∀ ξ < endpoint, collapse ξ < α → ∀ m : ℕ, 2 ≤ m → norm (collapse ξ) ≤ m →
      (∀ δ < α, norm δ < norm (collapse ξ) → ∀ n : ℕ, norm δ ≤ n → δ < semSteps.bracket α n) →
      ξ < key m ∨ collapse ξ < collapse (key m)) :
    ∀ {β : Ordinal.{0}}, β < α → ∀ {x : ℕ}, norm β ≤ x → β < semSteps.bracket α x := by
  intro β
  induction hsz : norm β using Nat.strong_induction_on generalizing β with
  | ind k ih_k =>
    intro hβ x hx
    rw [← hsz] at hx
    have hx1 : 1 ≤ x := (norm_pos β).trans hx
    have hc := (collapse_isLeast (hk x hx1).le).1
    obtain ⟨e, he⟩ := hc.2.1
    rw [hstep x hx1]
    by_cases hβ0 : β = 0
    · subst hβ0; exact hc.2.2.1.1
    · by_cases htail : β - ω ^ Ordinal.log ω β ≠ 0
      · set d := Ordinal.log ω β
        set r := β - ω ^ d
        have hβ_eq : ω ^ d + r = β :=
          Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hβ0)
        have hp : ω ^ d + r < ω ^ d * ω := by
          rw [hβ_eq, ← opow_add_one]; exact lt_opow_succ_log_self one_lt_omega0 β
        have hn_eq : norm β = norm (ω ^ d) + norm r := hβ_eq ▸ norm_sum_cnf htail hp
        have hn_d : norm (ω ^ d) < k := by have := norm_pos r; omega
        have hn_r : norm r < k := by have := norm_pos (ω ^ d); omega
        have hd_lt : ω ^ d < collapse (key x) := by
          rw [← hstep x hx1]
          exact ih_k _ hn_d rfl
            (((lt_add_of_pos_right _ (pos_iff_ne_zero.2 htail)).trans_eq hβ_eq).trans hβ)
            (by omega)
        have hr_lt : r < collapse (key x) := by
          rw [← hstep x hx1]
          exact ih_k _ hn_r rfl ((Ordinal.sub_omega0_opow_log_lt hβ0).trans hβ) (by omega)
        rw [← hβ_eq, he]
        exact isPrincipal_add_omega0_opow e (he ▸ hd_lt) (he ▸ hr_lt)
      · push Not at htail
        have hp_eq : ω ^ Ordinal.log ω β = β := by
          have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hβ0)
          rwa [htail, add_zero] at h
        obtain ⟨ξ, hξ_lt, rfl⟩ := principal_preimage (hβ.trans hα) ⟨Ordinal.log ω β, hp_eq.symm⟩
        have hx2 : 2 ≤ x := (norm_collapse_ge_two hξ_lt (hβ.trans hα)).trans hx
        have ih_shorter : ∀ δ < α, norm δ < norm (collapse ξ) → ∀ n : ℕ, norm δ ≤ n →
            δ < semSteps.bracket α n :=
          fun δ hδ hnd n hdn => ih_k (norm δ) (hsz ▸ hnd) rfl hδ hdn
        rcases hgap ξ hξ_lt hβ x hx2 hx ih_shorter with hkey | hcol
        · refine (collapse_lt_iff hkey (hk x hx1).le).2 ?_
          rcases lt_or_ge (key x) big with hlo | hhi
          · exact (affordable_small (hkey.trans hlo)).2
              (hkey.trans ((affordable_small hlo).1 hc.2.2.1))
          · have ep := high_candidate_epsilon hhi hc
            refine (affordable_epsilon (hkey.le.trans (hk x hx1).le) ep).2 fun j => ?_
            have hdj_α : dig big j ξ < α :=
              (((collapse_isLeast hξ_lt.le).1.2.2.1.2.2.2 j).1).trans hβ
            rcases norm_collapse_digit hξ_lt (hβ.trans hα) j with hlt_n | ⟨h1, _⟩
            · rw [← hstep x hx1]
              exact ih_shorter _ hdj_α hlt_n x (hlt_n.le.trans hx)
            · rw [h1]; exact eps_one_lt ep
        · exact hcol

private theorem z_le_step_one {U : Multiple} (hu : U.valid) {g z : Ordinal.{0}}
    (hg0 : g ≠ 0) (room : U.value + g < endpoint) (hne : U ≠ .level 0) (hz_big : z < big) :
    z ≤ U.step semSteps (Set.Iic endpoint) collapse collapse g z 1 := by
  cases U with
  | level q =>
    cases q with
    | zero => exact (hne rfl).elim
    | succ q =>
      simp only [Multiple.step, pow_one]
      have hbz : big + z < weight := by
        simpa only [pow_one] using (pow_principal goodOmega_omegaOne 2
          (pow_lt_pow' goodOmega_omegaOne (by decide : 1 < 2))
          (hz_big.trans_le (by simpa using pow_le_pow' goodOmega_omegaOne (by decide : 1 ≤ 2)))).trans
          (pow_lt_W goodOmega_omegaOne 2)
      have harg : weight * q + big + z < endpoint := by rw [add_assoc]; exact W_mul_add_lt_omega hbz
      have hdvd : big ∣ weight * q + big :=
        ord_dvd_add (dvd_mul_of_dvd_left (by simpa using pow_dvd_weight 1) _) (dvd_refl big)
      have h0 := ((collapse_isLeast harg.le).1.2.2.1.2.2.2 0).1
      rw [dig_add_small_zero hdvd hz_big] at h0
      exact h0.le
  | digit V d c =>
    have hV_lt : V < endpoint := (le_self_add : V ≤ V + big ^ (d + 1) * c).trans_lt
      ((le_self_add : _ ≤ _ + g).trans_lt room)
    by_cases pr : ∃ v, c = v + 1
    · simp only [Multiple.step, dite_eq_left pr, Function.iterate_one]
      have hv_big : pr.choose < big := (lt_add_one pr.choose).trans (pr.choose_spec ▸ hu.2.2)
      have harg := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
        (power_digit_lt_weight d hz_big)
      have hdvd_mid : big ^ (d + 1) ∣ V + big ^ (d + 1) * pr.choose :=
        ord_dvd_add ((pow_dvd_pow big (by omega : d + 1 ≤ d + 2)).trans hu.1) (dvd_mul_right _ _)
      have h0 := ((collapse_isLeast harg.le).1.2.2.1.2.2.2 d).1
      rw [(dig_add_pow_cases hdvd_mid hz_big d).2.1 rfl] at h0
      exact h0.le
    · have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hu.2.1.ne' pr
      have hsc1_big : semSteps.bracket c 1 < big := (semSteps.lt c hc_lim 1).trans hu.2.2
      have hfalse : ¬ (g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c) :=
        fun h => hg0 h.1
      simp only [Multiple.step, dite_eq_right pr, ite_eq_right hfalse]
      have harg := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hsc1_big))
        (hz_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
      have hdvd : big ∣ V + big ^ (d + 1) * semSteps.bracket c 1 :=
        big_dvd_digit_any (semSteps.bracket c 1) hu.1
      have h0 := ((collapse_isLeast harg.le).1.2.2.1.2.2.2 0).1
      rw [dig_add_small_zero hdvd hz_big] at h0
      exact h0.le

private theorem seed_step_regular {U : Multiple} (hu : U.valid) {g z : Ordinal.{0}}
    (hg : g < big) (room : U.value + g < endpoint) (hlt_top : collapse (U.value + g) < limitOrdinal)
    (hne : U ≠ .level 0) (hz_big : z < big)
    (hz_zero : g = 0 → z = 0) (hz_dom : g ≠ 0 → affordable U.value z)
    (hseed_dic : ∀ ξ < endpoint, collapse ξ < collapse (U.value + g) → U.value ≤ ξ →
      affordable U.value (collapse ξ) → collapse ξ ≤ z)
    (hstep_eq : ∀ n, semSteps.bracket (collapse (U.value + g)) n =
      U.step semSteps (Set.Iic endpoint) collapse collapse g z n)
    (hrec : ∀ c < collapse (U.value + g), IsSuccLimit c →
      ∀ {β : Ordinal.{0}}, β < c → ∀ {x : ℕ}, norm β ≤ x → β < semSteps.bracket c x) :
    ∀ {β : Ordinal.{0}}, β < collapse (U.value + g) → ∀ {x : ℕ}, norm β ≤ x →
      β < semSteps.bracket (collapse (U.value + g)) x := by
  intro β hβ x hx
  let α := collapse (U.value + g)
  have hU_lt : U.value < endpoint := (le_self_add : U.value ≤ U.value + g).trans_lt room
  have hs_mono : StrictMono (fun n => U.step semSteps (Set.Iic endpoint) collapse collapse g z n) :=
    step_strictMono semSteps hu hg room hne hz_big
      (fun c hc hcl => sem_strictMono (hc.trans hlt_top).le hcl)
  have hz_lt_step : ∀ {m : ℕ}, 2 ≤ m → g ≠ 0 →
      z < U.step semSteps (Set.Iic endpoint) collapse collapse g z m := fun {m} hm hg0 =>
    (z_le_step_one hu hg0 room hne hz_big).trans_lt (hs_mono (by omega : 1 < m))
  cases U with
  | level q =>
    cases q with
    | zero => exact (hne rfl).elim
    | succ q =>
      let key : ℕ → Ordinal.{0} := fun m => weight * q + big ^ m + z
      have hk : ∀ m ≥ 1, key m < endpoint := fun m _ => by
        dsimp only [key]; rw [add_assoc]
        exact W_mul_add_lt_omega ((pow_principal goodOmega_omegaOne (m + 1)
          (pow_lt_pow' goodOmega_omegaOne (Nat.lt_succ_self m))
          (hz_big.trans_le (by simpa using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos m)))).trans
          (pow_lt_W goodOmega_omegaOne (m + 1)))
      refine regular_of_key hlt_top key hk (fun m _ => hstep_eq m)
        (fun ξ hξ hξ_α m hm2 hnorm _ => ?_) hβ hx
      by_cases hge_U : (Multiple.level (q + 1)).value ≤ ξ
      · have hξ_eps : ω ^ collapse ξ = collapse ξ := high_candidate_epsilon
          ((big_le_weight_mul_succ q).trans hge_U) (collapse_isLeast hξ.le).1
        have hU_aff : affordable (Multiple.level (q + 1)).value (collapse ξ) :=
          (affordable_epsilon hU_lt.le hξ_eps).2 fun j => by
            have hz0_d : dig big j (weight * ((q + 1 : ℕ) : Ordinal.{0})) = 0 := by
              simpa only [add_zero, dig_zero_arg] using dig_W_mul_add (Ω := big) j (q + 1 : ℕ) 0
            simp only [Multiple.value, hz0_d]; exact eps_pos hξ_eps
        have hle_z := hseed_dic ξ hξ hξ_α hge_U hU_aff
        by_cases hg0 : g = 0
        · rw [hz_zero hg0] at hle_z; exact absurd hle_z (not_le.2 (eps_pos hξ_eps))
        · exact Or.inr (hle_z.trans_lt (hz_lt_step hm2 hg0))
      · push Not at hge_U
        simp only [Multiple.value] at hge_U
        obtain ⟨q', r, hr, rfl⟩ := exists_decomp goodOmega_omegaOne hξ
        have hqq' : q' ≤ q := by
          by_contra! hgt
          exact hge_U.not_ge ((mul_le_mul_right (by exact_mod_cast hgt) weight).trans le_self_add)
        left
        dsimp only [key]
        rcases hqq'.lt_or_eq with hltq | rfl
        · exact (W_mul_add_lt hr hltq).trans_le (le_self_add.trans le_self_add)
        · have hrmod : (weight * q' + r) % weight = r := by
            rw [mul_add_mod_self, mod_eq_of_lt hr]
          have hr_lt : r < big ^ m :=
            (hrmod ▸ norm_collapse_degree hξ (hξ_α.trans hlt_top)).trans_le (pow_le_pow' goodOmega_omegaOne hnorm)
          rw [add_assoc]
          exact (add_lt_add_iff_left _).2 (hr_lt.trans_le le_self_add)
  | digit V d c =>
    obtain ⟨hdvdV, hc_pos, hc_big⟩ := hu
    have hV_lt : V < endpoint := (le_self_add : V ≤ V + big ^ (d + 1) * c).trans_lt hU_lt
    by_cases pr : ∃ v, c = v + 1
    · let v := pr.choose
      have hv_eq : c = v + 1 := pr.choose_spec
      have hv_big : v < big := (lt_add_one v).trans (hv_eq ▸ hc_big)
      let F : Ordinal.{0} → Ordinal.{0} := fun u => collapse (V + big ^ (d + 1) * v + big ^ d * u)
      have hu_big_iter : ∀ k, F^[k] z < big := by
        intro k; induction k with
        | zero => exact hz_big
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact collapse_countable _ (add_lt_endpoint
            (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
            (power_digit_lt_weight d ih)).le
      let key : ℕ → Ordinal.{0} := fun m => V + big ^ (d + 1) * v + big ^ d * F^[m - 1] z
      have hk : ∀ m ≥ 1, key m < endpoint := fun m _ =>
        add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
          (power_digit_lt_weight d (hu_big_iter (m - 1)))
      have hstep_m : ∀ m ≥ 1, semSteps.bracket α m = collapse (key m) := fun m hm1 => by
        rw [hstep_eq m]
        simp only [Multiple.step, dite_eq_left pr]
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel, Function.iterate_succ_apply', F, key, v]
      have hdvd_mid : big ^ (d + 1) ∣ V + big ^ (d + 1) * v :=
        ord_dvd_add ((pow_dvd_pow big (by omega : d + 1 ≤ d + 2)).trans hdvdV) (dvd_mul_right _ _)
      refine regular_of_key hlt_top key hk hstep_m
        (fun ξ hξ hξ_α m hm2 hnorm ih_shorter => ?_) hβ hx
      by_cases hge_U : (Multiple.digit V d c).value ≤ ξ
      · have hξ_eps : ω ^ collapse ξ = collapse ξ := high_candidate_epsilon
          ((multiple_ne_level_zero_ge_big (U := .digit V d c) ⟨hdvdV, hc_pos, hc_big⟩ hne).trans hge_U)
          (collapse_isLeast hξ.le).1
        by_cases hU_aff : affordable (Multiple.digit V d c).value (collapse ξ)
        · have hle_z := hseed_dic ξ hξ hξ_α hge_U hU_aff
          by_cases hg0 : g = 0
          · rw [hz_zero hg0] at hle_z; exact absurd hle_z (not_le.2 (eps_pos hξ_eps))
          · right
            have hstep_eq_m : (Multiple.digit V d c).step semSteps (Set.Iic endpoint) collapse collapse g z m =
                collapse (key m) := by rw [← hstep_eq m, hstep_m m (by omega)]
            exact hle_z.trans_lt (hstep_eq_m ▸ hz_lt_step hm2 hg0)
        · right
          have hex_j : ∃ j, collapse ξ ≤ dig big j (Multiple.digit V d c).value := by
            by_contra! hall
            exact hU_aff ((affordable_epsilon hU_lt.le hξ_eps).2 hall)
          obtain ⟨j, hj⟩ := hex_j
          simp only [Multiple.value] at hj
          have hk_aff := (collapse_isLeast (hk m (by omega)).le).1.2.2.1
          rcases lt_trichotomy j (d + 1) with hlt | rfl | hgt
          · rw [(dig_add_pow_cases hdvdV hc_big j).1 hlt] at hj
            exact absurd hj (not_le.2 (eps_pos hξ_eps))
          · rw [(dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl, hv_eq] at hj
            have hle_v : collapse ξ ≤ v := by
              by_contra! hgt_v
              exact (add_one_lt_of_limit (eps_limit hξ_eps) hgt_v).not_ge hj
            have hv_lt : v < collapse (key m) := by
              have h0 := (hk_aff.2.2.2 (d + 1)).1
              dsimp only [key] at h0
              rwa [(dig_add_pow_cases hdvd_mid (hu_big_iter (m - 1)) (d + 1)).2.2 le_rfl,
                (dig_add_pow_cases hdvdV hv_big (d + 1)).2.1 rfl] at h0
            exact hle_v.trans_lt hv_lt
          · rw [(dig_add_pow_cases hdvdV hc_big j).2.2 hgt] at hj
            have hV_lt_k : dig big j V < collapse (key m) := by
              have h0 := (hk_aff.2.2.2 j).1
              dsimp only [key] at h0
              rwa [(dig_add_pow_cases hdvd_mid (hu_big_iter (m - 1)) j).2.2 (by omega),
                (dig_add_pow_cases hdvdV hv_big j).2.2 hgt] at h0
            exact hj.trans_lt hV_lt_k
      · push Not at hge_U
        simp only [Multiple.value] at hge_U
        left
        dsimp only [key]
        by_cases hlt_mid : ξ < V + big ^ (d + 1) * v
        · exact hlt_mid.trans_le le_self_add
        · push Not at hlt_mid
          let rem := ξ - (V + big ^ (d + 1) * v)
          have hrem_eq : V + big ^ (d + 1) * v + rem = ξ := Ordinal.add_sub_cancel_of_le hlt_mid
          have hrem_lt : rem < big ^ (d + 1) := by
            have h1 : V + big ^ (d + 1) * v + rem < V + big ^ (d + 1) * v + big ^ (d + 1) := by
              rw [hrem_eq]; simpa only [hv_eq, mul_add, mul_one, add_assoc] using hge_U
            exact (add_lt_add_iff_left _).1 h1
          have hdig_d : dig big d ξ = rem / big ^ d := by
            obtain ⟨w, hw⟩ := hdvd_mid
            rw [← hrem_eq, hw, dig_mul_add (by omega : d < d + 1), dig, mod_eq_of_lt hrem_lt]
          let a := dig big d ξ
          have ha_α : a < α := (((collapse_isLeast hξ.le).1.2.2.1.2.2.2 d).1).trans hξ_α
          have ha_lt_iter : a < F^[m - 1] z := by
            rcases norm_collapse_digit hξ (hξ_α.trans hlt_top) d with hna | ⟨ha1, hw_le⟩
            · have hm1_eq : semSteps.bracket α (m - 1) = F^[m - 1] z := by
                rw [hstep_eq (m - 1)]; simp [Multiple.step, pr, F, v]
              rw [← hm1_eq]
              have hna_m1 : norm a ≤ m - 1 := by dsimp only [a]; omega
              exact ih_shorter a ha_α hna (m - 1) hna_m1
            · have hV_ge_w : weight ≤ V := by
                by_contra! hV_lt_w
                have hlt_w : V + big ^ (d + 1) * c < weight :=
                  weight_principal hV_lt_w (power_digit_lt_weight (d + 1) hc_big)
                exact (hge_U.trans hlt_w).not_ge hw_le
              obtain ⟨k, hk_eq⟩ : ∃ k, m - 1 = k + 1 := ⟨m - 2, by omega⟩
              rw [hk_eq, Function.iterate_succ_apply']
              have harg_k := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
                (power_digit_lt_weight d (hu_big_iter k))
              have heps_k := high_candidate_epsilon
                ((big_le_weight.trans hV_ge_w).trans (le_self_add.trans le_self_add))
                (collapse_isLeast harg_k.le).1
              change a < collapse _
              rw [show a = 1 from ha1]
              exact eps_one_lt heps_k
          have hrem_lt' : rem < big ^ d * F^[m - 1] z := by
            calc rem = big ^ d * (rem / big ^ d) + rem % big ^ d := (div_add_mod rem _).symm
              _ < big ^ d * (rem / big ^ d) + big ^ d :=
                  (add_lt_add_iff_left _).2 (mod_lt rem (pow_ne_zero' goodOmega_omegaOne d))
              _ = big ^ d * (a + 1) := by rw [← hdig_d, mul_add, mul_one]
              _ ≤ big ^ d * F^[m - 1] z := mul_le_mul_right (Order.add_one_le_of_lt ha_lt_iter) _
          rw [← hrem_eq]
          exact (add_lt_add_iff_left _).2 hrem_lt'
    · have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hc_pos.ne' pr
      have hc_α : c < α := by
        have hd1 := dig_add_small_pos (big_dvd_digit_any c hdvdV) hg (by omega : 1 ≤ d + 1)
        have hd2 := (dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl
        have h0 := ((collapse_isLeast room.le).1.2.2.1.2.2.2 (d + 1)).1
        simp only [Multiple.value, hd1, hd2] at h0
        exact h0
      let z' := if g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c then c else z
      have hz'_big : z' < big := by dsimp only [z']; split_ifs <;> assumption
      let key : ℕ → Ordinal.{0} := fun m => V + big ^ (d + 1) * semSteps.bracket c m + z'
      have hk : ∀ m ≥ 1, key m < endpoint := fun m _ =>
        add_lt_endpoint (add_lt_endpoint hV_lt
          (power_digit_lt_weight (d + 1) ((semSteps.lt c hc_lim m).trans hc_big)))
          (hz'_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
      have hstep_m : ∀ m ≥ 1, semSteps.bracket α m = collapse (key m) := fun m _ => by
        rw [hstep_eq m]; simp [Multiple.step, pr, z', key]
      refine regular_of_key hlt_top key hk hstep_m
        (fun ξ hξ hξ_α m hm2 hnorm _ => ?_) hβ hx
      have hscm_big : semSteps.bracket c m < big := (semSteps.lt c hc_lim m).trans hc_big
      have hdvd_km : big ∣ V + big ^ (d + 1) * semSteps.bracket c m :=
        big_dvd_digit_any (semSteps.bracket c m) hdvdV
      have hk_aff := (collapse_isLeast (hk m (by omega)).le).1.2.2.1
      by_cases hge_U : (Multiple.digit V d c).value ≤ ξ
      · have hξ_eps : ω ^ collapse ξ = collapse ξ := high_candidate_epsilon
          ((multiple_ne_level_zero_ge_big (U := .digit V d c) ⟨hdvdV, hc_pos, hc_big⟩ hne).trans hge_U)
          (collapse_isLeast hξ.le).1
        by_cases hU_aff : affordable (Multiple.digit V d c).value (collapse ξ)
        · have hle_z := hseed_dic ξ hξ hξ_α hge_U hU_aff
          by_cases hg0 : g = 0
          · rw [hz_zero hg0] at hle_z; exact absurd hle_z (not_le.2 (eps_pos hξ_eps))
          · right
            have hstep_eq_m : (Multiple.digit V d c).step semSteps (Set.Iic endpoint) collapse collapse g z m =
                collapse (key m) := by rw [← hstep_eq m, hstep_m m (by omega)]
            exact hle_z.trans_lt (hstep_eq_m ▸ hz_lt_step hm2 hg0)
        · right
          by_cases hV_aff : ∀ j ≥ d + 2, dig big j V < collapse ξ
          · have hex_j : ∃ j, collapse ξ ≤ dig big j (Multiple.digit V d c).value := by
              by_contra! hall
              exact hU_aff ((affordable_epsilon hU_lt.le hξ_eps).2 hall)
            obtain ⟨j, hj⟩ := hex_j
            simp only [Multiple.value] at hj
            rcases lt_trichotomy j (d + 1) with hlt | rfl | hgt
            · rw [(dig_add_pow_cases hdvdV hc_big j).1 hlt] at hj
              exact absurd hj (not_le.2 (eps_pos hξ_eps))
            · rw [(dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl] at hj
              rcases hj.lt_or_eq with hlt_c | heq_c
              · have hlt_sc := hrec c hc_α hc_lim hlt_c hnorm
                have h0 := (hk_aff.2.2.2 (d + 1)).1
                dsimp only [key] at h0
                rw [dig_add_small_pos hdvd_km hz'_big (by omega),
                  (dig_add_pow_cases hdvdV hscm_big (d + 1)).2.1 rfl] at h0
                exact hlt_sc.trans h0
              · by_cases hg0 : g = 0
                · have haffV : affordable V c := (affordable_epsilon hV_lt.le (heq_c ▸ hξ_eps)).2 fun i => by
                    by_cases hi : i < d + 2
                    · rw [dig_dvd_zero hdvdV hi]; exact hc_lim.bot_lt
                    · exact heq_c ▸ hV_aff i (not_lt.1 hi)
                  have hlt_ξ : V + big ^ (d + 1) * c < ξ :=
                    (show V + big ^ (d + 1) * c ≤ ξ from hge_U).lt_of_ne fun he => by
                      have h1 : collapse ξ < collapse (V + big ^ (d + 1) * c) := by
                        simpa [α, Multiple.value, hg0] using hξ_α
                      exact h1.ne (congrArg collapse he.symm)
                  have hfx_c : g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c :=
                    ⟨hg0, hc_lim, haffV, ξ, hξ.le, hlt_ξ, heq_c⟩
                  have hz'_eq : z' = c := ite_eq_left hfx_c
                  have h0 := (hk_aff.2.2.2 0).1
                  have hdig0 : dig big 0 (key m) = c := by
                    dsimp only [key]
                    rw [dig_add_small_zero hdvd_km hz'_big, hz'_eq]
                  rwa [hdig0, ← heq_c] at h0
                · have hc_lt_z : c < z := by
                    have h0 := ((hz_dom hg0).2.2.2 (d + 1)).1
                    simp only [Multiple.value, (dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl] at h0
                    exact h0
                  have hstep_eq_m : (Multiple.digit V d c).step semSteps (Set.Iic endpoint) collapse collapse g z m =
                      collapse (key m) := by rw [← hstep_eq m, hstep_m m (by omega)]
                  exact heq_c ▸ hc_lt_z.trans (hstep_eq_m ▸ hz_lt_step hm2 hg0)
            · exact absurd (hV_aff j hgt) (not_lt.2 ((dig_add_pow_cases hdvdV hc_big j).2.2 hgt ▸ hj))
          · push Not at hV_aff
            obtain ⟨j, hj_ge, hj_le⟩ := hV_aff
            have h0 := (hk_aff.2.2.2 j).1
            dsimp only [key] at h0
            rw [dig_add_small_pos hdvd_km hz'_big (by omega),
              (dig_add_pow_cases hdvdV hscm_big j).2.2 (by omega)] at h0
            exact hj_le.trans_lt h0
      · push Not at hge_U
        simp only [Multiple.value] at hge_U
        left
        dsimp only [key]
        by_cases hltV : ξ < V
        · exact hltV.trans_le (le_self_add.trans le_self_add)
        · push Not at hltV
          let rem := ξ - V
          have hrem_eq : V + rem = ξ := Ordinal.add_sub_cancel_of_le hltV
          have hrem_lt : rem < big ^ (d + 1) * c := (add_lt_add_iff_left V).1 (hrem_eq.symm ▸ hge_U)
          have hrem_lt_pow : rem < big ^ (d + 2) := hrem_lt.trans (digit_lt_pow d hc_big)
          have hdig_d1 : dig big (d + 1) ξ = rem / big ^ (d + 1) := by
            obtain ⟨w, hw⟩ := hdvdV
            rw [← hrem_eq, hw, dig_mul_add (by omega : d + 1 < d + 2), dig, mod_eq_of_lt hrem_lt_pow]
          let a := dig big (d + 1) ξ
          have ha_lt_c : a < c := by
            rw [show a = rem / big ^ (d + 1) from hdig_d1]
            exact (lt_mul_iff_div_lt (pow_ne_zero' goodOmega_omegaOne (d + 1))).1 hrem_lt
          have ha_lt_sc : a < semSteps.bracket c m := by
            rcases norm_collapse_digit hξ (hξ_α.trans hlt_top) (d + 1) with hna | ⟨ha1, _⟩
            · exact hrec c hc_α hc_lim ha_lt_c (hna.le.trans hnorm)
            · have h1_lt_c : (1 : Ordinal.{0}) < c :=
                (Order.one_le_iff_pos.2 hc_lim.bot_lt).lt_of_ne fun he1 =>
                  not_isSuccLimit_one (he1 ▸ hc_lim)
              rw [show a = 1 from ha1]
              exact hrec c hc_α hc_lim h1_lt_c (norm_one.symm ▸ hm2)
          have hrem_lt' : rem < big ^ (d + 1) * semSteps.bracket c m := by
            calc rem = big ^ (d + 1) * (rem / big ^ (d + 1)) + rem % big ^ (d + 1) :=
                  (div_add_mod rem _).symm
              _ < big ^ (d + 1) * (rem / big ^ (d + 1)) + big ^ (d + 1) :=
                  (add_lt_add_iff_left _).2 (mod_lt rem (pow_ne_zero' goodOmega_omegaOne (d + 1)))
              _ = big ^ (d + 1) * (a + 1) := by rw [← hdig_d1, mul_add, mul_one]
              _ ≤ big ^ (d + 1) * semSteps.bracket c m :=
                  mul_le_mul_right (Order.add_one_le_of_lt ha_lt_sc) _
          rw [← hrem_eq]
          exact ((add_lt_add_iff_left V).2 hrem_lt').trans_le le_self_add

/-- **Global Strict Regularity**: for every limit ordinal `α < Λ`, every `β < α`, and every
`x : ℕ` with `norm β ≤ x`, `β < semSteps.bracket α x`. -/
theorem sem_strict_regular {α : Ordinal.{0}} (hα : α < limitOrdinal) (hl : IsSuccLimit α) :
    ∀ {β : Ordinal.{0}}, β < α → ∀ {x : ℕ}, norm β ≤ x → β < semSteps.bracket α x := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro β hβ x hx
    have hx1 : 1 ≤ x := (norm_pos β).trans hx
    by_cases hr0 : α - ω ^ Ordinal.log ω α = 0
    · have hp_eq : ω ^ Ordinal.log ω α = α := by
        have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hl.bot_lt.ne')
        rwa [hr0, add_zero] at h
      obtain ⟨ξ₀, hξ₀_lt, hξ₀_eq⟩ := principal_preimage hα ⟨Ordinal.log ω α, hp_eq.symm⟩
      obtain ⟨U, g, hu, hg, rfl⟩ := decomp_multiple hξ₀_lt
      rw [← hξ₀_eq] at hα hl hβ ⊢
      have hprin_n (n : ℕ) : semSteps.bracket (collapse (U.value + g)) n =
          principalStep semSteps (Set.Iic endpoint) collapse collapse U g n :=
        sem_principal U hu g hg hξ₀_lt hα hl n
      have hrec : ∀ c < collapse (U.value + g), IsSuccLimit c →
          ∀ {δ : Ordinal.{0}}, δ < c → ∀ {m : ℕ}, norm δ ≤ m → δ < semSteps.bracket c m :=
        fun c hc hcl _ hδ _ hm => ih c (hc.trans_eq hξ₀_eq) (hc.trans hα) hcl hδ hm
      have hg_α : g < collapse (U.value + g) := by
        have h0 := ((collapse_isLeast hξ₀_lt.le).1.2.2.1.2.2.2 0).1
        rwa [dig_add_small_zero (big_dvd_multiple hu) hg] at h0
      by_cases pr : ∃ v, g = v + 1
      · let v := pr.choose
        have hv_eq : g = v + 1 := pr.choose_spec
        have hv_big : v < big := (lt_add_one v).trans (hv_eq ▸ hg)
        have harg_v : U.value + v < endpoint :=
          ((add_lt_add_iff_left U.value).2 (hv_eq ▸ lt_add_one v)).trans hξ₀_lt
        by_cases hU0 : U = .level 0
        · subst hU0
          have hval0 : (Multiple.level 0).value + g = g := by simp [Multiple.value]
          have hstep_x : semSteps.bracket (collapse ((Multiple.level 0).value + g)) x =
              collapse v * x := by
            rw [hprin_n x]
            simp [principalStep, pr, Multiple.step, Multiple.value, v]
          rw [hval0] at hα hβ
          rw [hv_eq, collapse_succ_small hv_big] at hα hβ
          obtain ⟨e, he⟩ := (small_spec hv_big).1.2.1
          rw [hstep_x, he]
          rw [he] at hα hβ
          exact mul_omega_regular hα x hβ hx
        · let z := collapse (U.value + v)
          have hz_big : z < big := collapse_countable _ harg_v.le
          have hz_eps : ω ^ z = z := high_candidate_epsilon
            ((multiple_ne_level_zero_ge_big hu hU0).trans le_self_add)
            (collapse_isLeast harg_v.le).1
          have hz_aff := (collapse_isLeast harg_v.le).1.2.2.1
          have hz_dom : affordable U.value z :=
            (affordable_epsilon ((le_self_add : U.value ≤ U.value + v).trans harg_v.le) hz_eps).2 fun j => by
              by_cases hj0 : j = 0
              · subst hj0; rw [dig_dvd_zero (by simpa using big_dvd_multiple hu) Nat.zero_lt_one]
                exact eps_pos hz_eps
              · rw [← dig_add_small_pos (big_dvd_multiple hu) hv_big (by omega)]
                exact (hz_aff.2.2.2 j).1
          refine seed_step_regular hu hg hξ₀_lt hα hU0 hz_big
            (fun hg0 => absurd (hv_eq.symm.trans hg0) (fun h => (bot_le.trans_lt (lt_add_one v)).ne' h))
            (fun _ => hz_dom) (fun ξ hξ hξ_lt_α hge_U hU_aff => ?_)
            (fun n => by rw [hprin_n n]; simp only [principalStep, dite_eq_left pr, z, v]) hrec hβ hx
          rcases lt_trichotomy ξ (U.value + g) with hlt_ug | rfl | hgt_ug
          · let rem := ξ - U.value
            have hrem_eq : U.value + rem = ξ := Ordinal.add_sub_cancel_of_le hge_U
            have hrem_lt : rem < g := (add_lt_add_iff_left U.value).1 (hrem_eq.symm ▸ hlt_ug)
            have hrem_le : rem ≤ v := Order.lt_add_one_iff.1 (hv_eq ▸ hrem_lt)
            rcases hrem_le.lt_or_eq with hrv | hrv
            · have hζ_v : ξ < U.value + v := hrem_eq ▸ (add_lt_add_iff_left U.value).2 hrv
              have hrem_big : rem < big := hrv.trans hv_big
              have hv_z : v < z := by
                have h0 := (hz_aff.2.2.2 0).1
                rwa [dig_add_small_zero (big_dvd_multiple hu) hv_big] at h0
              have haff_z : affordable ξ z :=
                (affordable_epsilon (hζ_v.le.trans harg_v.le) hz_eps).2 fun j => by
                  rw [← hrem_eq]
                  by_cases hj0 : j = 0
                  · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hrem_big]
                    exact hrv.trans hv_z
                  · rw [dig_add_small_pos (big_dvd_multiple hu) hrem_big (by omega)]
                    exact (hz_dom.2.2.2 j).1
              exact ((collapse_lt_iff hζ_v harg_v.le).2 haff_z).le
            · rw [hrv] at hrem_eq; rw [← hrem_eq]
          · exact (lt_irrefl _ hξ_lt_α).elim
          · have hξ_eps : ω ^ collapse ξ = collapse ξ := high_candidate_epsilon
              ((multiple_ne_level_zero_ge_big hu hU0).trans hge_U) (collapse_isLeast hξ.le).1
            by_contra! hgt_z
            have hv_z : v < z := by
              have h0 := (hz_aff.2.2.2 0).1
              rwa [dig_add_small_zero (big_dvd_multiple hu) hv_big] at h0
            have hg_lt_cξ : g < collapse ξ :=
              hv_eq ▸ add_one_lt_of_limit (eps_limit hξ_eps) (hv_z.trans hgt_z)
            have haff_ug : affordable (U.value + g) (collapse ξ) :=
              (affordable_epsilon hξ₀_lt.le hξ_eps).2 fun j => by
                by_cases hj0 : j = 0
                · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hg]; exact hg_lt_cξ
                · rw [dig_add_small_pos (big_dvd_multiple hu) hg (by omega)]
                  exact (hU_aff.2.2.2 j).1
            exact hξ_lt_α.not_gt ((collapse_lt_iff hgt_ug hξ.le).2 haff_ug)
      · by_cases hz0 : g = 0
        · by_cases hU0 : U = .level 0
          · subst hU0 hz0
            simp only [Multiple.value, Nat.cast_zero, mul_zero, add_zero, collapse_zero] at hl
            exact (not_isSuccLimit_one hl).elim
          · refine seed_step_regular hu hg hξ₀_lt hα hU0 (Omega_pos goodOmega_omegaOne)
              (fun _ => rfl) (fun h => absurd hz0 h)
              (fun ξ hξ hξ_lt_α hge_U hU_aff => ?_)
              (fun n => by rw [hprin_n n]; simp only [principalStep, dite_eq_right pr, ite_eq_left hz0])
              hrec hβ hx
            have hlt_ξ : U.value + g < ξ := by
              rw [hz0, add_zero] at hξ_lt_α ⊢
              exact hge_U.lt_of_ne fun he => hξ_lt_α.ne (congrArg collapse he.symm)
            rw [hz0, add_zero] at hlt_ξ hξ_lt_α
            exact (hξ_lt_α.not_gt ((collapse_lt_iff hlt_ξ hξ.le).2 hU_aff)).elim
        · by_cases hfx : Fixed (Set.Iic endpoint) collapse (U.value + g) U.value g
          · by_cases hU0 : U = .level 0
            · subst hU0
              have hval0 : (Multiple.level 0).value + g = g := by simp [Multiple.value]
              have hstep_x : semSteps.bracket (collapse ((Multiple.level 0).value + g)) x = g * x := by
                rw [hprin_n x]
                simp only [principalStep, dite_eq_right pr, ite_eq_right hz0, ite_eq_left hfx, Multiple.step]
              simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add] at hfx
              obtain ⟨_, -, γ₀, hγ₀_le, hlt_γ₀, hcγ₀⟩ := hfx
              have hγ₀_ge : big ≤ γ₀ := by
                by_contra! hγ₀_lt
                have h1 : γ₀ < collapse γ₀ := (affordable_small hγ₀_lt).1 (small_spec hγ₀_lt).1.2.2.1
                exact lt_irrefl g (hlt_γ₀.trans (hcγ₀ ▸ h1))
              obtain ⟨heps_γ₀, hmul_γ₀⟩ := collapse_high_value hγ₀_ge hγ₀_le
              rw [hcγ₀] at heps_γ₀ hmul_γ₀
              rw [hval0, hmul_γ₀, ← heps_γ₀] at hα hβ
              rw [hstep_x, ← heps_γ₀]
              exact mul_omega_regular hα x hβ hx
            · obtain ⟨_, hU_aff_g, γ₀, hγ₀_le, hlt_γ₀, hcγ₀⟩ := id hfx
              have hg_eps : ω ^ g = g := hcγ₀ ▸ high_candidate_epsilon
                (((multiple_ne_level_zero_ge_big hu hU0).trans le_self_add).trans hlt_γ₀.le)
                (collapse_isLeast hγ₀_le).1
              refine seed_step_regular hu hg hξ₀_lt hα hU0 hg
                (fun h => absurd h hz0) (fun _ => hU_aff_g)
                (fun ξ hξ hξ_lt_α hge_U hU_aff => ?_)
                (fun n => by
                  rw [hprin_n n]
                  simp only [principalStep, dite_eq_right pr, ite_eq_right hz0, ite_eq_left hfx])
                hrec hβ hx
              rcases lt_trichotomy ξ (U.value + g) with hlt_ug | rfl | hgt_ug
              · let rem := ξ - U.value
                have hrem_eq : U.value + rem = ξ := Ordinal.add_sub_cancel_of_le hge_U
                have hrem_lt : rem < g := (add_lt_add_iff_left U.value).1 (hrem_eq.symm ▸ hlt_ug)
                have hrem_big : rem < big := hrem_lt.trans hg
                have haff_g : affordable ξ g :=
                  (affordable_epsilon (hlt_ug.le.trans hξ₀_lt.le) hg_eps).2 fun j => by
                    rw [← hrem_eq]
                    by_cases hj0 : j = 0
                    · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hrem_big]; exact hrem_lt
                    · rw [dig_add_small_pos (big_dvd_multiple hu) hrem_big (by omega)]
                      exact (hU_aff_g.2.2.2 j).1
                have hcol_lt : collapse ξ < collapse γ₀ :=
                  (collapse_lt_iff (hlt_ug.trans hlt_γ₀) hγ₀_le).2 (hcγ₀.symm ▸ haff_g)
                exact (hcγ₀ ▸ hcol_lt).le
              · exact (lt_irrefl _ hξ_lt_α).elim
              · have hξ_eps : ω ^ collapse ξ = collapse ξ := high_candidate_epsilon
                  ((multiple_ne_level_zero_ge_big hu hU0).trans hge_U) (collapse_isLeast hξ.le).1
                by_contra! hgt_g
                have haff_ug : affordable (U.value + g) (collapse ξ) :=
                  (affordable_epsilon hξ₀_lt.le hξ_eps).2 fun j => by
                    by_cases hj0 : j = 0
                    · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hg]; exact hgt_g
                    · rw [dig_add_small_pos (big_dvd_multiple hu) hg (by omega)]
                      exact (hU_aff.2.2.2 j).1
                exact hξ_lt_α.not_gt ((collapse_lt_iff hgt_ug hξ.le).2 haff_ug)
          · have hg_lim : IsSuccLimit g := limit_of_ne_zero_succ hz0 pr
            let key : ℕ → Ordinal.{0} := fun m => U.value + semSteps.bracket g m
            have hk : ∀ m ≥ 1, key m < endpoint := fun m _ =>
              ((add_lt_add_iff_left U.value).2 (semSteps.lt g hg_lim m)).trans hξ₀_lt
            have hstep_m : ∀ m ≥ 1, semSteps.bracket (collapse (U.value + g)) m = collapse (key m) :=
              fun m _ => by
                rw [hprin_n m]
                simp only [principalStep, dite_eq_right pr, ite_eq_right hz0, ite_eq_right hfx,
                  Multiple.step, key]
            refine regular_of_key hα key hk hstep_m (fun ξ hξ hξ_lt_α m hm2 hnorm _ => ?_) hβ hx
            rcases lt_trichotomy ξ (U.value + g) with hlt_ug | rfl | hgt_ug
            · by_cases hltU : ξ < U.value
              · exact Or.inl (hltU.trans_le le_self_add)
              · push Not at hltU
                let rem := ξ - U.value
                have hrem_eq : U.value + rem = ξ := Ordinal.add_sub_cancel_of_le hltU
                have hrem_lt : rem < g := (add_lt_add_iff_left U.value).1 (hrem_eq.symm ▸ hlt_ug)
                have hrem_big : rem < big := hrem_lt.trans hg
                have hd0 : dig big 0 ξ = rem := by
                  rw [← hrem_eq, dig_add_small_zero (big_dvd_multiple hu) hrem_big]
                have hrem_sc : rem < semSteps.bracket g m := by
                  rcases norm_collapse_digit hξ (hξ_lt_α.trans hα) 0 with hna | ⟨ha1, _⟩
                  · rw [hd0] at hna
                    exact hrec g hg_α hg_lim hrem_lt (hna.le.trans hnorm)
                  · rw [hd0] at ha1
                    have h1_lt_g : (1 : Ordinal.{0}) < g :=
                      (Order.one_le_iff_pos.2 hg_lim.bot_lt).lt_of_ne fun he1 =>
                        not_isSuccLimit_one (he1 ▸ hg_lim)
                    rw [ha1]
                    exact hrec g hg_α hg_lim h1_lt_g (norm_one.symm ▸ hm2)
                left
                rw [← hrem_eq]
                exact (add_lt_add_iff_left U.value).2 hrem_sc
            · exact (lt_irrefl _ hξ_lt_α).elim
            · have hξ_ge_big : big ≤ ξ := by
                by_contra! hξ_small
                have hcol_mono : collapse (U.value + g) < collapse ξ := by
                  have h1 := (affordable_small hξ_small).1 (small_spec hξ_small).1.2.2.1
                  exact (collapse_lt_iff hgt_ug (lt_big_le_endpoint hξ_small)).2
                    ((affordable_small (hgt_ug.trans hξ_small)).2 (hgt_ug.trans h1))
                exact hξ_lt_α.not_gt hcol_mono
              have hξ_eps : ω ^ collapse ξ = collapse ξ :=
                high_candidate_epsilon hξ_ge_big (collapse_isLeast hξ.le).1
              have hU_le_ep : U.value ≤ endpoint := (le_self_add : U.value ≤ U.value + g).trans hξ₀_lt.le
              by_cases hU_aff : affordable U.value (collapse ξ)
              · rcases lt_trichotomy (collapse ξ) g with hlt_g | heq_g | hgt_g
                · right
                  have hlt_sc := hrec g hg_α hg_lim hlt_g hnorm
                  have hgm_big : semSteps.bracket g m < big := (semSteps.lt g hg_lim m).trans hg
                  have hk_aff := (collapse_isLeast (hk m (by omega)).le).1.2.2.1
                  have h0 := (hk_aff.2.2.2 0).1
                  dsimp only [key] at h0
                  rw [dig_add_small_zero (big_dvd_multiple hu) hgm_big] at h0
                  exact hlt_sc.trans h0
                · exact (hfx ⟨hg_lim, heq_g ▸ hU_aff, ξ, hξ.le, hgt_ug, heq_g⟩).elim
                · have haff_ug : affordable (U.value + g) (collapse ξ) :=
                    (affordable_epsilon hξ₀_lt.le hξ_eps).2 fun j => by
                      by_cases hj0 : j = 0
                      · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hg]; exact hgt_g
                      · rw [dig_add_small_pos (big_dvd_multiple hu) hg (by omega)]
                        exact (hU_aff.2.2.2 j).1
                  exact (hξ_lt_α.not_gt ((collapse_lt_iff hgt_ug hξ.le).2 haff_ug)).elim
              · right
                have hex_j : ∃ j, collapse ξ ≤ dig big j U.value := by
                  by_contra! hall
                  exact hU_aff ((affordable_epsilon hU_le_ep hξ_eps).2 hall)
                obtain ⟨j, hj⟩ := hex_j
                have hj_pos : 1 ≤ j := by
                  by_contra! hj0
                  have hjz : j = 0 := by omega
                  subst hjz
                  rw [dig_dvd_zero (by simpa using big_dvd_multiple hu) Nat.zero_lt_one] at hj
                  exact (eps_pos hξ_eps).not_ge hj
                have hgm_big : semSteps.bracket g m < big := (semSteps.lt g hg_lim m).trans hg
                have hk_aff := (collapse_isLeast (hk m (by omega)).le).1.2.2.1
                have h0 := (hk_aff.2.2.2 j).1
                dsimp only [key] at h0
                rw [dig_add_small_pos (big_dvd_multiple hu) hgm_big hj_pos] at h0
                exact hj.trans_lt h0
    · set e := Ordinal.log ω α
      set r := α - ω ^ e
      have ha_eq : ω ^ e + r = α :=
        Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hl.bot_lt.ne')
      have hr_lim : IsSuccLimit r := by
        have hl' : IsSuccLimit (ω ^ e + r) := ha_eq.symm ▸ hl
        exact (isSuccLimit_add_iff.1 hl').resolve_right fun h => hr0 h.1
      have hp_lt : ω ^ e + r < ω ^ e * ω := by
        rw [ha_eq, ← opow_add_one]; exact lt_opow_succ_log_self one_lt_omega0 α
      have hr_lt : r < α := Ordinal.sub_omega0_opow_log_lt hl.bot_lt.ne'
      have hlt_top : ω ^ e + r < limitOrdinal := ha_eq.symm ▸ hα
      rw [← ha_eq, sem_sum e r hr_lim hp_lt hlt_top x]
      by_cases hβp : β < ω ^ e
      · exact hβp.trans_le le_self_add
      · push Not at hβp
        let β' := β - ω ^ e
        have hβ_eq : ω ^ e + β' = β := Ordinal.add_sub_cancel_of_le hβp
        have hβ'_lt : β' < r := (add_lt_add_iff_left (ω ^ e)).1 (hβ_eq.symm ▸ ha_eq.symm ▸ hβ)
        by_cases hβ'0 : β' = 0
        · rw [← hβ_eq, hβ'0, add_zero]
          have hrx_pos : 0 < semSteps.bracket r x :=
            bot_le.trans_lt ((sem_strictMono (hr_lt.trans hα).le hr_lim Nat.zero_lt_one).trans_le
              ((sem_strictMono (hr_lt.trans hα).le hr_lim).monotone hx1))
          exact lt_add_of_pos_right (ω ^ e) hrx_pos
        · have hp_β : ω ^ e + β' < ω ^ e * ω := (hβ_eq.symm ▸ hβ).trans_eq ha_eq.symm |>.trans hp_lt
          have hnorm_eq := norm_sum_cnf hβ'0 hp_β
          rw [hβ_eq] at hnorm_eq
          have hβ'_norm : norm β' ≤ x := by omega
          rw [← hβ_eq]
          exact (add_lt_add_iff_left (ω ^ e)).2
            (ih r hr_lt (hr_lt.trans hα) hr_lim hβ'_lt hβ'_norm)

/-- Proposition 2.7: `(α{n})_{n ∈ ℕ}` is cofinal in `α` at every limit `α ≤ Λ`,
obtained directly as a one-line corollary of global strict regularity (`norm β`) below `Λ`
and `Λ = ⨆ n, Θ_n` at the top. -/
theorem sem_cofinal {α : Ordinal.{0}} (hα : α ≤ limitOrdinal) (hl : IsSuccLimit α)
    {β : Ordinal.{0}} (hβ : β < α) : ∃ n, β < semSteps.bracket α n := by
  rcases hα.lt_or_eq with hlt | rfl
  · exact ⟨norm β, sem_strict_regular hlt hl hβ le_rfl⟩
  · rw [collapse_endpoint_eq_sup, Ordinal.lt_iSup_iff] at hβ
    obtain ⟨n, hn⟩ := hβ
    exact ⟨n, by simpa only [sem_top] using hn⟩

/-! ## 4. Checkpoint hitting, `Hits` prefix evaluation, and Regular Descent-to-Hardy -/

/-- Operational reduction relation along the Hardy evaluation path `(a, x) ↠ (b, y)`. -/
inductive Hits (s : LimitSteps) : Ordinal.{0} → ℕ → Ordinal.{0} → ℕ → Prop where
  | refl (a : Ordinal.{0}) (n : ℕ) : Hits s a n a n
  | succ {a b : Ordinal.{0}} {n m : ℕ} : Hits s a (n + 1) b m → Hits s (a + 1) n b m
  | limit {a b : Ordinal.{0}} {n m : ℕ} :
      IsSuccLimit a → Hits s (s.bracket a n) n b m → Hits s a n b m

theorem Hits.trans {s : LimitSteps} {a b c : Ordinal.{0}} {x y z : ℕ}
    (h₁ : Hits s a x b y) (h₂ : Hits s b y c z) : Hits s a x c z := by
  induction h₁ with
  | refl => exact h₂
  | succ _ ih => exact .succ (ih h₂)
  | limit hl _ ih => exact .limit hl (ih h₂)

theorem Hits.same_output {s : LimitSteps} {a b : Ordinal.{0}} {x y : ℕ}
    (h : Hits s a x b y) : hardy s a x = hardy s b y := by
  induction h with
  | refl => rfl
  | succ _ ih => rw [hardy_succ, ih]
  | limit hl _ ih => rw [hardy_limit _ hl, ih]

/-- Hitting any ordinal `β < a < Λ` with `norm β ≤ x` increases the Hardy input strictly. -/
theorem hit_norm {a β : Ordinal.{0}} {x : ℕ}
    (ha : a < limitOrdinal) (hlt : β < a) (hbudget : norm β ≤ x) :
    ∃ y > x, Hits semSteps a x β y := by
  induction a using Ordinal.limitRecOn generalizing x with
  | zero => exact (not_lt_zero hlt).elim
  | add_one a ih =>
    rcases (Order.lt_succ_iff.1 (Order.succ_eq_add_one a ▸ hlt)).lt_or_eq with h | rfl
    · obtain ⟨y, hy, go⟩ := ih ((lt_add_one _).trans ha) h (hbudget.trans (Nat.le_succ _))
      exact ⟨y, by omega, .succ go⟩
    · exact ⟨x + 1, Nat.lt_succ_self x, .succ (Hits.refl ..)⟩
  | limit a hl ih =>
    have step := semSteps.lt a hl x
    obtain ⟨y, hy, go⟩ := ih _ step (step.trans ha) (sem_strict_regular ha hl hlt hbudget) hbudget
    exact ⟨y, hy, .limit hl go⟩

theorem sem_succ_power (e : Ordinal.{0}) (hp : ω ^ e * ω < limitOrdinal) (n : ℕ) :
    semSteps.bracket (ω ^ e * ω) n = ω ^ e * n := by
  have he_lt : ω ^ e < limitOrdinal :=
    (lt_mul_of_one_lt_right (opow_pos e omega0_pos) one_lt_omega0).trans hp
  obtain ⟨ξ, hξ_lt, hcξ⟩ := principal_preimage he_lt ⟨e, rfl⟩
  have hlim_pw : IsSuccLimit (ω ^ e * ω) := isSuccLimit_mul_right (opow_pos e omega0_pos) isSuccLimit_omega0
  by_cases hsmall : ξ < big
  · have hξ1_big : ξ + 1 < big := add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) hsmall
    have hξ1_ep : (Multiple.level 0).value + (ξ + 1) < endpoint := by
      simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add]
      exact hξ1_big.trans_le (big_le_weight.trans (le_mul_left weight omega0_pos))
    have hcξ1 : collapse ((Multiple.level 0).value + (ξ + 1)) = ω ^ e * ω := by
      simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add]
      rw [collapse_succ_small hsmall, hcξ]
    have h := sem_principal (.level 0) trivial (ξ + 1) hξ1_big hξ1_ep (hcξ1 ▸ hp) (hcξ1 ▸ hlim_pw) n
    have hpr : ∃ v, ξ + 1 = v + 1 := ⟨ξ, rfl⟩
    have hch : hpr.choose = ξ :=
      Order.succ_injective ((Order.succ_eq_add_one hpr.choose).trans
        (hpr.choose_spec.symm.trans (Order.succ_eq_add_one ξ).symm))
    rw [hcξ1] at h
    simpa only [principalStep, dite_eq_left hpr, Multiple.step, Multiple.value,
      Nat.cast_zero, mul_zero, zero_add, hch, hcξ] using h
  · push Not at hsmall
    obtain ⟨heps, hmul⟩ := collapse_high_value hsmall hξ_lt.le
    rw [hcξ] at heps hmul
    let g := ω ^ e
    have hg_big : g < big := he_lt.trans top_lt_big
    have hg_ep : (Multiple.level 0).value + g < endpoint := by
      simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add]
      exact hg_big.trans_le (big_le_weight.trans (le_mul_left weight omega0_pos))
    have hcg : collapse ((Multiple.level 0).value + g) = ω ^ e * ω := by
      simpa [Multiple.value, g] using hmul
    have hg_lim : IsSuccLimit g := eps_limit heps
    have hg_ne0 : g ≠ 0 := pos_iff_ne_zero.1 hg_lim.bot_lt
    have hnot_pr : ¬ ∃ v, g = v + 1 := fun ⟨v, hv⟩ =>
      not_isSuccLimit_succ v (Order.succ_eq_add_one v ▸ hv ▸ hg_lim)
    have hfx : Fixed (Set.Iic endpoint) collapse ((Multiple.level 0).value + g) (Multiple.level 0).value g := by
      refine ⟨hg_lim, ?_, ξ, hξ_lt.le, ?_, hcξ⟩
      · simpa [Multiple.value] using (affordable_small (Omega_pos goodOmega_omegaOne)).2 hg_lim.bot_lt
      · simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add]
        exact hg_big.trans_le hsmall
    have h := sem_principal (.level 0) trivial g hg_big hg_ep (hcg ▸ hp) (hcg ▸ hlim_pw) n
    rw [hcg] at h
    simpa only [principalStep, dite_eq_right hnot_pr, ite_eq_right hg_ne0,
      ite_eq_left hfx, Multiple.step, g] using h

theorem hits_power_prefix {e a b : Ordinal.{0}} {n m : ℕ} (hp : ω ^ e < limitOrdinal)
    (h : Hits semSteps a n b m) (ha : a < limitOrdinal) (small : a < ω ^ (e + 1)) :
    Hits semSteps (ω ^ e + a) n (ω ^ e + b) m := by
  induction h with
  | refl => exact .refl ..
  | @succ v u i j _ ih =>
    rw [← add_assoc]
    exact .succ (ih ((lt_add_one _).trans ha) ((lt_add_one _).trans small))
  | @limit v u i j hl _ ih =>
    apply Hits.limit (isSuccLimit_add _ hl)
    have hp_sum : ω ^ e + v < ω ^ e * ω := by
      rw [← opow_add_one]
      exact isPrincipal_add_omega0_opow (e + 1)
        ((isNormal_opow one_lt_omega0).strictMono (lt_add_one e)) small
    have hb_sum : ω ^ e + v < limitOrdinal := eps_principal top_epsilon hp ha
    rw [sem_sum e v hl hp_sum hb_sum i]
    exact ih ((semSteps.lt v hl i).trans ha) ((semSteps.lt v hl i).trans small)

private theorem hits_multiple_prefix {e a b : Ordinal.{0}} {n m : ℕ} (he : ω ^ e < limitOrdinal)
    (h : Hits semSteps a n b m) (small : a ≤ ω ^ e) :
    ∀ (v : Ordinal.{0}), ω ^ e * v < limitOrdinal →
      Hits semSteps (ω ^ e * v + a) n (ω ^ e * v + b) m := by
  have below : a < limitOrdinal := small.trans_lt he
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro cap
    by_cases hv0 : v = 0
    · subst hv0; simpa using h
    · set z := Ordinal.log ω v
      set r := v - ω ^ z
      have hv_eq : ω ^ z + r = v :=
        Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hv0)
      have hr_lt_v : r < v := Ordinal.sub_omega0_opow_log_lt hv0
      have hr_lt_pow : r < ω ^ (z + 1) := by
        have hlt_v : ω ^ z + r < ω ^ (z + 1) := by
          rw [hv_eq, ← Order.succ_eq_add_one]
          exact lt_opow_succ_log_self one_lt_omega0 v
        exact le_add_self.trans_lt hlt_v
      rw [← hv_eq, mul_add, ← opow_add, add_assoc, add_assoc]
      have cap' : ω ^ (e + z) + ω ^ e * r < limitOrdinal := by
        rwa [← hv_eq, mul_add, ← opow_add] at cap
      have hq := ih r hr_lt_v (le_add_self.trans_lt cap')
      have hlt_mul : ω ^ e * r < ω ^ (e + z + 1) := by
        have h1 := (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 hr_lt_pow
        rwa [← opow_add, ← add_assoc] at h1
      have ha' : a < ω ^ (e + z + 1) := small.trans_lt ((isNormal_opow one_lt_omega0).strictMono
        (lt_of_le_of_lt le_self_add (lt_add_one _)))
      exact hits_power_prefix (le_self_add.trans_lt cap') hq
        (eps_principal top_epsilon (le_add_self.trans_lt cap') below)
        (isPrincipal_add_omega0_opow _ hlt_mul ha')

theorem finishes (a : Ordinal.{0}) (n : ℕ) :
    Hits semSteps a n 0 (hardy semSteps a n) := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simpa using Hits.refl (s := semSteps) 0 n
  | add_one a ih => rw [hardy_succ]; exact .succ (ih _)
  | limit a hl ih => rw [hardy_limit _ hl]; exact .limit hl (ih _ (semSteps.lt _ hl _) _)

theorem hits_block {e a v : Ordinal.{0}} (he : ω ^ e < limitOrdinal)
    (cap : ω ^ e * v < limitOrdinal) (h : a ≤ ω ^ e) (n : ℕ) :
    Hits semSteps (ω ^ e * v + a) n (ω ^ e * v) (hardy semSteps a n) := by
  simpa only [add_zero] using hits_multiple_prefix he (finishes a n) h v cap

theorem omega_lt_top : ω < limitOrdinal := by
  simpa only [opow_one] using eps_opow_lt top_epsilon (eps_one_lt top_epsilon)

theorem finite_power_lt_top (d : ℕ) : ω ^ (d : Ordinal.{0}) < limitOrdinal :=
  eps_opow_lt top_epsilon ((natCast_lt_omega0 _).trans omega_lt_top)

theorem copies_eval {e : Ordinal.{0}} (hp : ω ^ e * ω < limitOrdinal) (k x : ℕ) :
    hardy semSteps (ω ^ e * k) x = (hardy semSteps (ω ^ e))^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hl : ω ^ e * k < ω ^ e * ω :=
      (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 k)
    have pp : ω ^ e < ω ^ e * ω := by
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 one_lt_omega0
    rw [Nat.cast_succ, mul_add, mul_one,
      (hits_block (pp.trans hp) (hl.trans hp) le_rfl x).same_output, ih,
      Function.iterate_succ_apply]

theorem finite_power_eval (k : ℕ) : hardy semSteps (ω ^ (k : Ordinal.{0})) = fgh k := by
  induction k with
  | zero =>
    funext n
    simp only [Nat.cast_zero, opow_zero, fgh]
    simpa only [zero_add, hardy_zero] using hardy_succ semSteps 0 n
  | succ k ih =>
    have hp := finite_power_lt_top (k + 1)
    rw [Nat.cast_succ, opow_add_one] at hp ⊢
    funext n
    rw [hardy_limit _ (isSuccLimit_mul_right (opow_pos _ omega0_pos) isSuccLimit_omega0),
      sem_succ_power _ hp, copies_eval hp, ih]
    rfl

/-- The Hardy function at `ω^ω` is the diagonal of the finite fast-growing hierarchy. -/
theorem omega_omega_eval (n : ℕ) :
    hardy semSteps ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) n = fgh n n := by
  have hlam : IsSuccLimit ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) :=
    isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0
  have htop := eps_opow_lt top_epsilon omega_lt_top
  have hroom : (ω : Ordinal.{0}) < endpoint :=
    omega0_lt_omegaOne.trans_le (big_le_weight.trans (le_mul_left weight omega0_pos))
  have hU : (Multiple.level 0).value = 0 := by simp [Multiple.value]
  have hh := sem_principal (.level 0) trivial (ω : Ordinal.{0}) omega0_lt_omegaOne
    (by rwa [hU, zero_add]) (by rwa [hU, zero_add, collapse_omega])
    (by rwa [hU, zero_add, collapse_omega]) n
  have hnot : ¬ ∃ v : Ordinal.{0}, (ω : Ordinal.{0}) = v + 1 :=
    fun ⟨v, he⟩ => isSuccLimit_omega0.succ_ne v (by rw [Order.succ_eq_add_one]; exact he.symm)
  have hfix : ¬ Fixed (Set.Iic endpoint) collapse (ω : Ordinal.{0}) 0 ω := by
    rintro ⟨_, _, γ, hγ, hωγ, he⟩
    have h1 : collapse 1 = (ω : Ordinal.{0}) := by simpa using collapse_nat 1
    have hone_ep := (one_lt_omega0.trans hroom).le
    have hγ1 := collapse_injective_on hγ hone_ep (he.trans h1.symm)
    rw [hγ1] at hωγ
    exact (not_lt_of_ge one_lt_omega0.le) hωγ
  have hωn : semSteps.bracket (ω : Ordinal.{0}) n = n := by
    simpa using sem_succ_power 0 (by simpa using omega_lt_top) n
  simp only [hU, zero_add, principalStep, dite_eq_right hnot, omega0_ne_zero, ite_false,
    hfix, collapse_omega, hωn, collapse_nat] at hh
  rw [hardy_limit _ hlam, hh, finite_power_eval]

/-! ## 5. Shifted epsilon checkpoints and the Regular Descent-to-Hardy Theorem -/

/-- The shifted epsilon checkpoint `ϑ(Ω + α)` associated with an ordinal `α < Λ`. -/
def checkpoint (α : Ordinal.{0}) : Ordinal.{0} := collapse (big + α)

theorem big_add_lt_endpoint {α : Ordinal.{0}} (hα : α < big) : big + α < endpoint := by
  have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  exact (weight_principal hbw (hα.trans hbw)).trans_le (le_mul_left _ omega0_pos)

theorem checkpoint_eps {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    ω ^ checkpoint α = checkpoint α :=
  high_candidate_epsilon le_self_add (collapse_isLeast (big_add_lt_endpoint (hα.trans top_lt_big)).le).1

private theorem affordable_big_add {α γ : Ordinal.{0}} (hα_big : α < big)
    (heps : ω ^ γ = γ) (hα_γ : α < γ) : affordable (big + α) γ := by
  refine (affordable_epsilon (big_add_lt_endpoint hα_big).le heps).2 fun j => ?_
  by_cases hj0 : j = 0
  · subst hj0; rw [dig_add_small_zero (dvd_refl big) hα_big]; exact hα_γ
  · rw [dig_add_small_pos (dvd_refl big) hα_big (by omega)]
    by_cases hj1 : j = 1
    · subst hj1
      have hd1 : dig big 1 big = 1 := by
        simpa using dig_top goodOmega_omegaOne (k := 1) (one_lt_Omega goodOmega_omegaOne)
          (pow_pos' goodOmega_omegaOne 1)
      rw [hd1]; exact eps_one_lt heps
    · rw [dig_eq_zero_of_lt goodOmega_omegaOne
        (by simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (by omega : 1 < j))]
      exact eps_pos heps

theorem checkpoint_lt_top {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    checkpoint α < limitOrdinal :=
  (collapse_lt_iff (big_add_lt_endpoint (hα.trans top_lt_big)) le_rfl).2
    (affordable_big_add (hα.trans top_lt_big) top_epsilon hα)

theorem ord_mul_two (a : Ordinal.{0}) : a * 2 = a + a := by
  rw [← one_add_one_eq_two, mul_add, mul_one]

theorem checkpoint_two_lt_top {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    checkpoint α * 2 < limitOrdinal := by
  rw [ord_mul_two]
  exact eps_principal top_epsilon (checkpoint_lt_top hα) (checkpoint_lt_top hα)

theorem checkpoint_strictMono {α β : Ordinal.{0}} (h : α < β) (hβ : β < limitOrdinal) :
    checkpoint α < checkpoint β := by
  have hβb : β < big := hβ.trans top_lt_big
  have hle : big + β ≤ endpoint := (big_add_lt_endpoint hβb).le
  have hc := (collapse_isLeast hle).1
  have he := high_candidate_epsilon le_self_add hc
  have hβ_lt : β < collapse (big + β) := by
    have h0 := (hc.2.2.1.2.2.2 0).1
    rwa [dig_add_small_zero (dvd_refl big) hβb] at h0
  exact (collapse_lt_iff ((add_lt_add_iff_left big).2 h) hle).2
    (affordable_big_add (h.trans hβb) he (h.trans hβ_lt))

theorem norm_checkpoint_two {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    norm (checkpoint α * 2) = 2 * norm (checkpoint α) := by
  have he := checkpoint_eps hα
  have hne : checkpoint α ≠ 0 := (eps_pos he).ne'
  have hp : ω ^ checkpoint α + checkpoint α < ω ^ checkpoint α * ω := by
    rw [he, ← ord_mul_two]
    exact (mul_lt_mul_iff_right₀ (eps_pos he)).2 (natCast_lt_omega0 2)
  have h := norm_sum_cnf hne hp
  rw [he, ← ord_mul_two] at h
  omega

/-- Single syntax-free `ω³`-padded Hardy transition between two checkpoints `α' < α < Λ`. -/
theorem regular_descent_step {α α' : Ordinal.{0}} {B B' x : ℕ}
    (hα : α < limitOrdinal) (hlt : α' < α)
    (hB : 2 * norm (checkpoint α) + 7 ≤ B) (hB' : 2 * norm (checkpoint α') + 7 ≤ B')
    (hstep : ∀ y, B < y → B' ≤ fgh 3 y) (hx : B ≤ x) :
    ∃ x', Hits semSteps (checkpoint α * 2) x (checkpoint α' * 2) x' ∧
      x + 1 ≤ x' ∧ B' ≤ x' := by
  have he := checkpoint_eps hα
  have hω_lt : ω < checkpoint α := by simpa only [opow_one] using eps_opow_lt he (eps_one_lt he)
  have hcube_lt_cp : ω ^ (3 : Ordinal.{0}) < checkpoint α :=
    eps_opow_lt he ((natCast_lt_omega0 3).trans hω_lt)
  have hsum_lt : checkpoint α + ω ^ (3 : Ordinal.{0}) < checkpoint α * 2 := by
    rw [ord_mul_two]; exact (add_lt_add_iff_left _).2 hcube_lt_cp
  have hnorm1 : norm (checkpoint α + ω ^ (3 : Ordinal.{0})) ≤ x := by
    have hp : ω ^ checkpoint α + ω ^ (3 : Ordinal.{0}) < ω ^ checkpoint α * ω := by
      rw [he]
      exact hsum_lt.trans ((mul_lt_mul_iff_right₀ (eps_pos he)).2 (natCast_lt_omega0 2))
    have hc0 : ω ^ (3 : Ordinal.{0}) ≠ 0 := (opow_pos _ omega0_pos).ne'
    have h := norm_sum_cnf hc0 hp
    have h7 : norm (ω ^ (3 : Ordinal.{0})) = 7 := by
      simpa using norm_omega_pow 3
    have hpos_cp := norm_pos (checkpoint α)
    rw [he] at h
    omega
  obtain ⟨y, hy, hgo1⟩ := hit_norm (checkpoint_two_lt_top hα) hsum_lt hnorm1
  have hgo2 : Hits semSteps (checkpoint α + ω ^ (3 : Ordinal.{0})) y (checkpoint α) (fgh 3 y) := by
    have hcube_lt : ω ^ (3 : Ordinal.{0}) < ω ^ (checkpoint α + 1) :=
      (hcube_lt_cp.trans_eq he.symm).trans ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _))
    have hp := hits_power_prefix (e := checkpoint α) (by rw [he]; exact checkpoint_lt_top hα)
      (finishes (ω ^ (3 : Ordinal.{0})) y) (finite_power_lt_top 3) hcube_lt
    have heval : hardy semSteps (ω ^ (3 : Ordinal.{0})) y = fgh 3 y := by
      simpa only [Nat.cast_ofNat] using congrFun (finite_power_eval 3) y
    rw [he, add_zero, heval] at hp
    exact hp
  have hfuel : B' ≤ fgh 3 y := hstep y (by omega)
  have hy_le : y ≤ fgh 3 y := iter_mono (fun _ hz => fgh_two_infl hz) (by omega) (Nat.zero_le y)
  have ht2_lt : checkpoint α' * 2 < checkpoint α := by
    rw [ord_mul_two]
    exact eps_principal he (checkpoint_strictMono hlt hα) (checkpoint_strictMono hlt hα)
  have ht2_norm : norm (checkpoint α' * 2) ≤ fgh 3 y := by
    rw [norm_checkpoint_two (hlt.trans hα)]
    omega
  obtain ⟨x', hx', hgo3⟩ := hit_norm (checkpoint_lt_top hα) ht2_lt ht2_norm
  exact ⟨x', (hgo1.trans hgo2).trans hgo3, by omega, by omega⟩

/-- **Regular Descent-to-Hardy Theorem (hits form).** -/
theorem regular_descent_hits : ∀ {L : ℕ} (α : Fin (L + 1) → Ordinal.{0}) (B : Fin (L + 1) → ℕ),
    (∀ i, α i < limitOrdinal) →
    (∀ i (hi : i < L), α ⟨i + 1, by omega⟩ < α ⟨i, by omega⟩) →
    (∀ i, 2 * norm (checkpoint (α i)) + 7 ≤ B i) →
    (∀ i (hi : i < L) y, B ⟨i, by omega⟩ < y → B ⟨i + 1, by omega⟩ ≤ fgh 3 y) →
    ∀ {x₀ : ℕ}, B ⟨0, Nat.succ_pos L⟩ ≤ x₀ →
      ∃ xL, Hits semSteps (checkpoint (α ⟨0, Nat.succ_pos L⟩) * 2) x₀
          (checkpoint (α ⟨L, Nat.lt_succ_self L⟩) * 2) xL ∧
        x₀ + L ≤ xL
  | 0, _, _, _, _, _, _, x₀, _ => ⟨x₀, Hits.refl .., by simp⟩
  | L + 1, α, B, hbound, hdesc, hnorm, hstep, x₀, hx₀ => by
    obtain ⟨x₁, hgo1, hx1, hB1_le⟩ := regular_descent_step
      (hbound ⟨0, Nat.succ_pos _⟩) (hdesc 0 (Nat.succ_pos L))
      (hnorm ⟨0, Nat.succ_pos _⟩) (hnorm ⟨1, by omega⟩)
      (hstep 0 (Nat.succ_pos L)) hx₀
    let α' : Fin (L + 1) → Ordinal.{0} := fun i => α ⟨i.val + 1, by omega⟩
    let B' : Fin (L + 1) → ℕ := fun i => B ⟨i.val + 1, by omega⟩
    obtain ⟨xL, hgo2, hxL⟩ := regular_descent_hits α' B'
      (fun i => hbound ⟨i.val + 1, by omega⟩)
      (fun i hi => hdesc (i + 1) (by omega))
      (fun i => hnorm ⟨i.val + 1, by omega⟩)
      (fun i hi y hy => hstep (i + 1) (by omega) y hy)
      hB1_le
    exact ⟨xL, hgo1.trans hgo2, by omega⟩

/-- **Regular Descent-to-Hardy Theorem (numeric upper bound below any `β ∈ (M₀ · 2, Λ)`).** -/
theorem regular_descent_below {L : ℕ} {β : Ordinal.{0}}
    (α : Fin (L + 1) → Ordinal.{0}) (B : Fin (L + 1) → ℕ)
    (hβ_lt : β < limitOrdinal)
    (hα_lt : checkpoint (α ⟨0, Nat.succ_pos L⟩) * 2 < β)
    (hbound : ∀ i, α i < limitOrdinal)
    (hdesc : ∀ i (hi : i < L), α ⟨i + 1, by omega⟩ < α ⟨i, by omega⟩)
    (hnorm : ∀ i, 2 * norm (checkpoint (α i)) + 7 ≤ B i)
    (hstep : ∀ i (hi : i < L) y, B ⟨i, by omega⟩ < y → B ⟨i + 1, by omega⟩ ≤ fgh 3 y)
    {w : ℕ} (hw : B ⟨0, Nat.succ_pos L⟩ ≤ w) :
    w + L < hardy semSteps β w := by
  have hB0 := hnorm ⟨0, Nat.succ_pos L⟩
  have hnorm0 : norm (checkpoint (α ⟨0, Nat.succ_pos L⟩) * 2) ≤ w := by
    rw [norm_checkpoint_two (hbound ⟨0, Nat.succ_pos L⟩)]; omega
  obtain ⟨x₀, hx₀, hgo₀⟩ := hit_norm hβ_lt hα_lt hnorm0
  obtain ⟨xL, hgo_tail, hxL⟩ :=
    regular_descent_hits α B hbound hdesc hnorm hstep (x₀ := x₀) (by omega)
  have hfinal : xL ≤ hardy semSteps β w := by
    rw [(hgo₀.trans hgo_tail).same_output]
    exact le_hardy _ _ _
  omega

/-! ## 7. $\vartheta$-free fuel pad `ω^d · α + ω^d`, `GoodFS` laws, and `regular_descent_pad` -/

private theorem norm_omega_pow_add_le (d : ℕ) (e : Ordinal.{0}) :
    norm (ω ^ ((d : Ordinal.{0}) + e)) ≤ (d + 1) * norm (ω ^ e) := by
  by_cases he : e < ω
  · obtain ⟨m, rfl⟩ := lt_omega0.1 he
    rw [← Nat.cast_add, norm_omega_pow (d + m), norm_omega_pow m]
    split_ifs <;> (try omega)
    have hm1 : 1 ≤ m := by omega
    have hmul : 2 * d ≤ d * (2 * m) := by
      have : 1 * d ≤ m * d := Nat.mul_le_mul_right d hm1
      have : 2 * (1 * d) ≤ 2 * (m * d) := Nat.mul_le_mul_left 2 this
      rw [Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm (2 * m) d] at this
      exact this
    have hexp : (d + 1) * (2 * m + 1) = d * (2 * m) + d + 2 * m + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  · push Not at he
    have hadd : (d : Ordinal.{0}) + e = e := by
      have : ∀ k : ℕ, (k : Ordinal.{0}) + e = e := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_succ, add_assoc, Ordinal.one_add_of_omega0_le he, ih]
      exact this d
    rw [hadd]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos d)

/-- **$\vartheta$-free fuel-pad norm bound**: for every `d : ℕ` and every ordinal `α`,
`norm (ω^d · α + ω^d) ≤ (d + 1) · norm α + norm (ω^d)`. -/
theorem norm_omega_pow_mul_add (d : ℕ) : ∀ α : Ordinal.{0},
    norm (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) ≤
      (d + 1) * norm α + norm (ω ^ (d : Ordinal.{0})) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h0 : α = 0
    · subst h0; simp only [mul_zero, zero_add]; omega
    · set e := Ordinal.log ω α
      set r := α - ω ^ e
      have hα_eq : ω ^ e + r = α := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0)
      have hr_lt : r < α := Ordinal.sub_omega0_opow_log_lt h0
      have hα_lt : α < ω ^ e * ω := by
        rw [← opow_add_one, ← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 α
      have hα1_lt : α + 1 < ω ^ e * ω :=
        (isSuccLimit_mul_right (opow_pos e omega0_pos) isSuccLimit_omega0).succ_lt hα_lt
      have hmul_eq : ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0}) =
          ω ^ ((d : Ordinal.{0}) + e) + (ω ^ (d : Ordinal.{0}) * r + ω ^ (d : Ordinal.{0})) := by
        rw [← hα_eq, mul_add, ← opow_add, add_assoc]
      have hne_tail : ω ^ (d : Ordinal.{0}) * r + ω ^ (d : Ordinal.{0}) ≠ 0 :=
        ((opow_pos (d : Ordinal.{0}) omega0_pos).trans_le le_add_self).ne'
      have hcnf : ω ^ ((d : Ordinal.{0}) + e) +
          (ω ^ (d : Ordinal.{0}) * r + ω ^ (d : Ordinal.{0})) <
          ω ^ ((d : Ordinal.{0}) + e) * ω := by
        rw [← hmul_eq, show ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0}) =
          ω ^ (d : Ordinal.{0}) * (α + 1) by rw [mul_add, mul_one], opow_add, mul_assoc]
        exact (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 hα1_lt
      rw [hmul_eq, norm_sum_cnf hne_tail hcnf]
      have hhead := norm_omega_pow_add_le d e
      by_cases hr0 : r = 0
      · rw [hr0, add_zero] at hα_eq
        rw [hr0, mul_zero, zero_add, ← hα_eq]; omega
      · have hnorm_α : norm α = norm (ω ^ e) + norm r := by
          rw [← hα_eq]; exact norm_sum_cnf hr0 (hα_eq.symm ▸ hα_lt)
        have htail := ih r hr_lt
        rw [hnorm_α, Nat.mul_add]; omega

/-- Global regularity for `semSteps` in Hardy-hit form (`GoodFS.hit_norm`). -/
theorem sem_hit_hardy {α β : Ordinal.{0}} {x : ℕ}
    (hα : α < limitOrdinal) (hlt : β < α) (hbudget : norm β ≤ x) :
    ∃ w > x, hardy semSteps α x = hardy semSteps β w :=
  let ⟨w, hw, hgo⟩ := hit_norm hα hlt hbudget
  ⟨w, hw, hgo.same_output⟩

/-- Additive `ω^d`-padding law for `semSteps` (`GoodFS.add_block`). -/
theorem sem_add_block {d : ℕ} {α : Ordinal.{0}}
    (h : ω ^ (d : Ordinal.{0}) * α < limitOrdinal) (x : ℕ) :
    hardy semSteps (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
      hardy semSteps (ω ^ (d : Ordinal.{0}) * α) (fgh d x) := by
  have hb := (hits_block (finite_power_lt_top d) h le_rfl x).same_output
  rwa [congrFun (finite_power_eval d) x] at hb

/-- Epsilon-number iteration law for `semSteps` (`GoodFS.eps_mul_omega`). -/
theorem sem_eps_mul_omega {e : Ordinal.{0}} (he : ω ^ e = e) (hlt : e < limitOrdinal) (n : ℕ) :
    hardy semSteps (e * ω) n = (hardy semSteps e)^[n] n := by
  have hlt_mul : e * ω < limitOrdinal := by
    have hm := isPrincipal_mul_omega0_opow_opow limitOrdinal
    rw [top_epsilon, top_epsilon] at hm
    exact hm hlt omega_lt_top
  have hp : ω ^ e * ω < limitOrdinal := by rwa [he]
  rw [hardy_limit _ (isSuccLimit_mul_right (eps_pos he) isSuccLimit_omega0)]
  have hs := sem_succ_power e hp n
  rw [he] at hs
  rw [hs]
  have hc := copies_eval hp n n
  rwa [he] at hc

/-- Specializing `add_block` to `α = 0` gives `H_{ω^d}(x) = f_d(x)` for any `GoodFS` system. -/
theorem hardy_omega_pow_of_add_block {s : LimitSteps}
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy s (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy s (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    (d x : ℕ) : hardy s (ω ^ (d : Ordinal.{0})) x = fgh d x := by
  have h0 : ω ^ (d : Ordinal.{0}) * (0 : Ordinal.{0}) < limitOrdinal := by
    simpa only [mul_zero] using eps_pos top_epsilon
  simpa only [mul_zero, zero_add, hardy_zero] using hadd h0 x

theorem hardy_omega_pow_of_goodFS {s : LimitSteps} (hs : GoodFS s) (d x : ℕ) :
    hardy s (ω ^ (d : Ordinal.{0})) x = fgh d x :=
  hardy_omega_pow_of_add_block hs.add_block d x

private theorem norm_omega_pow_ge_two (d : ℕ) : 2 ≤ norm (ω ^ (d : Ordinal.{0})) := by
  rw [norm_omega_pow d]; split_ifs <;> omega

private theorem regular_descent_pad_step {s : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy s α x = hardy s β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy s (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy s (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {d : ℕ} {α α' : Ordinal.{0}} {B B' x : ℕ}
    (hα : α < limitOrdinal) (hlt : α' < α)
    (hB : (d + 1) * norm α + norm (ω ^ (d : Ordinal.{0})) ≤ B)
    (hB' : (d + 1) * norm α' + norm (ω ^ (d : Ordinal.{0})) ≤ B')
    (hstep : B' ≤ fgh d B) (hx : B ≤ x) :
    ∃ x', hardy s (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy s (ω ^ (d : Ordinal.{0}) * α' + ω ^ (d : Ordinal.{0})) x' ∧
      x + 1 ≤ x' ∧ B' ≤ x' := by
  have hmul : ω ^ (d : Ordinal.{0}) * α < limitOrdinal := by
    have hm := isPrincipal_mul_omega0_opow_opow limitOrdinal
    rw [top_epsilon, top_epsilon] at hm
    exact hm (finite_power_lt_top d) hα
  have hblock := hadd hmul x
  have h2_le : 2 ≤ x := (norm_omega_pow_ge_two d).trans (by omega)
  have hinfl : x + 1 ≤ fgh d x := fgh_infl d x h2_le
  have hB'_le : B' ≤ fgh d x := hstep.trans (fgh_mono d hx)
  have hpad_le : ω ^ (d : Ordinal.{0}) * α' + ω ^ (d : Ordinal.{0}) ≤
      ω ^ (d : Ordinal.{0}) * α := by
    rw [show ω ^ (d : Ordinal.{0}) * α' + ω ^ (d : Ordinal.{0}) =
      ω ^ (d : Ordinal.{0}) * (α' + 1) by rw [mul_add, mul_one]]
    exact mul_le_mul_right (Order.add_one_le_of_lt hlt) _
  rcases hpad_le.eq_or_lt with heq | hlt_pad
  · exact ⟨fgh d x, by rw [hblock, heq], hinfl, hB'_le⟩
  · have hnorm_pad : norm (ω ^ (d : Ordinal.{0}) * α' + ω ^ (d : Ordinal.{0})) ≤ fgh d x :=
      (norm_omega_pow_mul_add d α').trans (hB'.trans hB'_le)
    obtain ⟨w, hw, hhit_eq⟩ := hhit hmul hlt_pad hnorm_pad
    exact ⟨w, hblock.trans hhit_eq, by omega, by omega⟩

private theorem regular_descent_pad_chain {s : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy s α x = hardy s β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy s (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy s (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {d : ℕ} : ∀ {L : ℕ} (α : Fin (L + 1) → Ordinal.{0}) (B : Fin (L + 1) → ℕ),
    (∀ i, α i < limitOrdinal) →
    (∀ i (hi : i < L), α ⟨i + 1, by omega⟩ < α ⟨i, by omega⟩) →
    (∀ i, (d + 1) * norm (α i) + norm (ω ^ (d : Ordinal.{0})) ≤ B i) →
    (∀ i (hi : i < L), B ⟨i + 1, by omega⟩ ≤ fgh d (B ⟨i, by omega⟩)) →
    ∀ {x₀ : ℕ}, B ⟨0, Nat.succ_pos L⟩ ≤ x₀ →
      ∃ xL, hardy s (ω ^ (d : Ordinal.{0}) * α ⟨0, Nat.succ_pos L⟩ + ω ^ (d : Ordinal.{0})) x₀ =
          hardy s (ω ^ (d : Ordinal.{0}) * α ⟨L, Nat.lt_succ_self L⟩ + ω ^ (d : Ordinal.{0})) xL ∧
        x₀ + L ≤ xL
  | 0, _, _, _, _, _, _, x₀, _ => ⟨x₀, rfl, by simp⟩
  | L + 1, α, B, hbound, hdesc, hnorm, hstep, x₀, hx₀ => by
    obtain ⟨x₁, heq1, hx1, hB1⟩ := regular_descent_pad_step hhit hadd
      (hbound ⟨0, Nat.succ_pos _⟩) (hdesc 0 (Nat.succ_pos L))
      (hnorm ⟨0, Nat.succ_pos _⟩) (hnorm ⟨1, by omega⟩)
      (hstep 0 (Nat.succ_pos L)) hx₀
    let α' : Fin (L + 1) → Ordinal.{0} := fun i => α ⟨i.val + 1, by omega⟩
    let B' : Fin (L + 1) → ℕ := fun i => B ⟨i.val + 1, by omega⟩
    obtain ⟨xL, heq2, hxL⟩ := regular_descent_pad_chain hhit hadd α' B'
      (fun i => hbound ⟨i.val + 1, by omega⟩)
      (fun i hi => hdesc (i + 1) (by omega))
      (fun i => hnorm ⟨i.val + 1, by omega⟩)
      (fun i hi => hstep (i + 1) (by omega))
      hB1
    exact ⟨xL, heq1.trans heq2, by omega⟩

/-- **$\vartheta$-free Regular Descent-to-Hardy Theorem (for any `GoodFS` system and any `d : ℕ`).**
Uses the pure ordinal fuel pad `ω^d · α_i + ω^d` with zero collapsing function `ϑ`. -/
theorem regular_descent_pad_of_step {s : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy s α x = hardy s β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy s (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy s (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {d L : ℕ} {β : Ordinal.{0}}
    (α : Fin (L + 1) → Ordinal.{0}) (B : Fin (L + 1) → ℕ)
    (hβ_lt : β < limitOrdinal)
    (hα_lt : ω ^ (d : Ordinal.{0}) * α ⟨0, Nat.succ_pos L⟩ + ω ^ (d : Ordinal.{0}) < β)
    (hbound : ∀ i, α i < limitOrdinal)
    (hdesc : ∀ i (hi : i < L), α ⟨i + 1, by omega⟩ < α ⟨i, by omega⟩)
    (hnorm : ∀ i, (d + 1) * norm (α i) + norm (ω ^ (d : Ordinal.{0})) ≤ B i)
    (hstep : ∀ i (hi : i < L), B ⟨i + 1, by omega⟩ ≤ fgh d (B ⟨i, by omega⟩))
    {w : ℕ} (hw : B ⟨0, Nat.succ_pos L⟩ ≤ w) :
    w + L < hardy s β w := by
  have hnorm0 : norm (ω ^ (d : Ordinal.{0}) * α ⟨0, Nat.succ_pos L⟩ + ω ^ (d : Ordinal.{0})) ≤ w :=
    (norm_omega_pow_mul_add d _).trans ((hnorm ⟨0, Nat.succ_pos L⟩).trans hw)
  obtain ⟨x₀, hx₀, heq₀⟩ := hhit hβ_lt hα_lt hnorm0
  obtain ⟨xL, heq_tail, hxL⟩ :=
    regular_descent_pad_chain hhit hadd α B hbound hdesc hnorm hstep (x₀ := x₀) (by omega)
  have hfinal : xL ≤ hardy s β w := by
    rw [heq₀.trans heq_tail]
    exact le_hardy s _ _
  omega

/-- **$\vartheta$-free Regular Descent-to-Hardy Theorem** for any `GoodFS` fundamental-sequence system. -/
theorem regular_descent_pad_of_goodFS {s : LimitSteps} (hs : GoodFS s)
    {d L : ℕ} {β : Ordinal.{0}}
    (α : Fin (L + 1) → Ordinal.{0}) (B : Fin (L + 1) → ℕ)
    (hβ_lt : β < limitOrdinal)
    (hα_lt : ω ^ (d : Ordinal.{0}) * α ⟨0, Nat.succ_pos L⟩ + ω ^ (d : Ordinal.{0}) < β)
    (hbound : ∀ i, α i < limitOrdinal)
    (hdesc : ∀ i (hi : i < L), α ⟨i + 1, by omega⟩ < α ⟨i, by omega⟩)
    (hnorm : ∀ i, (d + 1) * norm (α i) + norm (ω ^ (d : Ordinal.{0})) ≤ B i)
    (hstep : ∀ i (hi : i < L), B ⟨i + 1, by omega⟩ ≤ fgh d (B ⟨i, by omega⟩))
    {w : ℕ} (hw : B ⟨0, Nat.succ_pos L⟩ ≤ w) :
    w + L < hardy s β w :=
  regular_descent_pad_of_step hs.hit_norm hs.add_block α B hβ_lt hα_lt hbound hdesc hnorm hstep hw

/-- **$\vartheta$-free Regular Descent-to-Hardy Theorem** instantiated at `semSteps`. -/
theorem regular_descent_pad {d L : ℕ} {β : Ordinal.{0}}
    (α : Fin (L + 1) → Ordinal.{0}) (B : Fin (L + 1) → ℕ)
    (hβ_lt : β < limitOrdinal)
    (hα_lt : ω ^ (d : Ordinal.{0}) * α ⟨0, Nat.succ_pos L⟩ + ω ^ (d : Ordinal.{0}) < β)
    (hbound : ∀ i, α i < limitOrdinal)
    (hdesc : ∀ i (hi : i < L), α ⟨i + 1, by omega⟩ < α ⟨i, by omega⟩)
    (hnorm : ∀ i, (d + 1) * norm (α i) + norm (ω ^ (d : Ordinal.{0})) ≤ B i)
    (hstep : ∀ i (hi : i < L), B ⟨i + 1, by omega⟩ ≤ fgh d (B ⟨i, by omega⟩))
    {w : ℕ} (hw : B ⟨0, Nat.succ_pos L⟩ ≤ w) :
    w + L < hardy semSteps β w :=
  regular_descent_pad_of_step sem_hit_hardy sem_add_block α B hβ_lt hα_lt hbound hdesc hnorm hstep hw

end
end TreeLean.Semantic
