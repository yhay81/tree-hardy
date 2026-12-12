import TreeLean.Semantic.Upper
import TreeLean.Semantic.Countermodel
import TreeLean.Proof.OneLabelClock

/-!
# Syntax-free Hardy lower bound `H_Λ(n - 2) < TREE(n)` and ordinal minimality

1. At fixed input the one-step norm bound is linear:
   `norm (semSteps.bracket α x) ≤ (x + 2) * norm α + x + 4` (`norm_sem_bracket_le`).
2. The direct compiler `psi k` maps ordinals below `Θ_{k+1}` to trees on `k+1` labels.
   Embedding of the outputs reflects ordinal comparison (`psi_le_of_emb`), and
   their size is bounded by `sizeBound (norm α)`.
3. A one-label clock and a two-label opening turn the Hardy trace into a bad sequence.
   The last clock block gives the uniform level lower bound (`level_lt_TREE_window`)
   and ordinal minimality on the full input range (`below_limitOrdinal_lt_TREE_window`).
-/

namespace TreeLean.Semantic
open Ordinal Order Theta FDW OrdinaryDiagonal C
noncomputable section

/-! ## 1. Subadditivity, successor growth, and one-step bracket bound for `norm` -/

theorem norm_add_le (x y : Ordinal.{0}) : norm (x + y) ≤ norm x + norm y := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0; rw [zero_add, norm_zero]; omega
    · by_cases hy0 : y = 0
      · subst hy0; rw [add_zero, norm_zero]; omega
      · set d := Ordinal.log ω x
        set r := x - ω ^ d
        set e := Ordinal.log ω y
        have hx_eq : ω ^ d + r = x :=
          Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hx0)
        have hx_lt_succ : x < ω ^ (d + 1) := by
          rw [← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 x
        have hr_lt_x : r < x := Ordinal.sub_omega0_opow_log_lt hx0
        rcases lt_or_ge d e with hd_lt_e | he_le_d
        · have hx_lt_pe : x < ω ^ e :=
            hx_lt_succ.trans_le (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hd_lt_e))
          have hxy_eq : x + y = y :=
            (isPrincipal_add_omega0_opow e).add_eq_right_of_le hx_lt_pe
              (Ordinal.opow_log_le_self ω hy0)
          rw [hxy_eq]; omega
        · have hy_lt_succ : y < ω ^ (e + 1) := by
            rw [← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 y
          have hy_lt_d1 : y < ω ^ (d + 1) :=
            hy_lt_succ.trans_le (opow_le_opow_right omega0_pos
              (by simpa only [Order.succ_eq_add_one] using Order.succ_le_succ he_le_d))
          have hr_lt_d1 : r < ω ^ (d + 1) := (le_add_self.trans_eq hx_eq).trans_lt hx_lt_succ
          have hry_lt_d1 : r + y < ω ^ (d + 1) :=
            isPrincipal_add_omega0_opow (d + 1) hr_lt_d1 hy_lt_d1
          have hp : ω ^ d + (r + y) < ω ^ d * ω := by
            rw [← opow_add_one]
            exact isPrincipal_add_omega0_opow (d + 1)
              ((isNormal_opow one_lt_omega0).strictMono (lt_add_one d)) hry_lt_d1
          have hry_ne0 : r + y ≠ 0 :=
            pos_iff_ne_zero.1 ((pos_iff_ne_zero.2 hy0).trans_le le_add_self)
          have hxy_norm : norm (x + y) = norm (ω ^ d) + norm (r + y) := by
            rw [← hx_eq, add_assoc]
            exact norm_sum_cnf hry_ne0 hp
          by_cases hr0 : r = 0
          · have hxd : ω ^ d = x := by rwa [hr0, add_zero] at hx_eq
            rw [hxy_norm, hr0, zero_add, hxd]
          · have hx_norm : norm x = norm (ω ^ d) + norm r := by
              rw [← hx_eq]
              exact norm_sum_cnf hr0 (by rwa [hx_eq, ← opow_add_one])
            have hih := ih r hr_lt_x
            omega

theorem norm_mul_nat_le (z : Ordinal.{0}) : ∀ x : ℕ, norm (z * x) ≤ x * norm z + 1
  | 0 => by simp [norm_zero]
  | x + 1 => by
    rw [Nat.cast_succ, mul_add, mul_one, Nat.succ_mul]
    have ih := norm_mul_nat_le z x
    have h := norm_add_le (z * x) z
    omega

theorem norm_lt_succ (v : Ordinal.{0}) : norm v < norm (v + 1) := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases hv0 : v = 0
    · subst hv0; rw [zero_add, norm_zero, norm_one]; omega
    · set d := Ordinal.log ω v
      set r := v - ω ^ d
      have hv_eq : ω ^ d + r = v :=
        Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hv0)
      have hv_lt_succ : v < ω ^ (d + 1) := by
        rw [← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 v
      by_cases hd0 : d = 0
      · rw [hd0, zero_add, opow_one] at hv_lt_succ
        obtain ⟨m, rfl⟩ := lt_omega0.1 hv_lt_succ
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h => hv0 (by simp [h])
        have hcast : (m : Ordinal.{0}) + 1 = ((m + 1 : ℕ) : Ordinal.{0}) := by norm_cast
        rw [hcast, norm_nat hm1, norm_nat (Nat.succ_pos m)]
        omega
      · have hd_pos : 0 < d := pos_iff_ne_zero.2 hd0
        have h1_lt : (1 : Ordinal.{0}) < ω ^ (d + 1) :=
          calc (1 : Ordinal.{0}) = ω ^ (0 : Ordinal.{0}) := (opow_zero ω).symm
            _ < ω ^ (d + 1) := (isNormal_opow one_lt_omega0).strictMono (hd_pos.trans (lt_add_one d))
        have hr_lt_d1 : r < ω ^ (d + 1) := (le_add_self.trans_eq hv_eq).trans_lt hv_lt_succ
        have hr1_lt : r + 1 < ω ^ (d + 1) := isPrincipal_add_omega0_opow (d + 1) hr_lt_d1 h1_lt
        have hp : ω ^ d + (r + 1) < ω ^ d * ω := by
          rw [← opow_add_one]
          exact isPrincipal_add_omega0_opow (d + 1)
            ((isNormal_opow one_lt_omega0).strictMono (lt_add_one d)) hr1_lt
        have hr1_ne0 : r + 1 ≠ 0 := pos_iff_ne_zero.1 (zero_lt_one.trans_le le_add_self)
        have hv1_norm : norm (v + 1) = norm (ω ^ d) + norm (r + 1) := by
          rw [← hv_eq, add_assoc]
          exact norm_sum_cnf hr1_ne0 hp
        by_cases hr0 : r = 0
        · have hvd : ω ^ d = v := by rwa [hr0, add_zero] at hv_eq
          rw [hv1_norm, hr0, zero_add, norm_one, hvd]; omega
        · have hv_norm : norm v = norm (ω ^ d) + norm r := by
            rw [← hv_eq]; exact norm_sum_cnf hr0 (by rwa [hv_eq, ← opow_add_one])
          have hih := ih r (Ordinal.sub_omega0_opow_log_lt hv0)
          omega

private theorem norm_collapse_le_of_digits {ζ : Ordinal.{0}} (hζ : ζ < endpoint)
    {m M : ℕ} (hM1 : 1 ≤ M) (hm : ζ % weight < big ^ m) (hmM : m ≤ M + 1)
    (hdig : ∀ j < m, norm (dig big j ζ) ≤ M) :
    norm (collapse ζ) ≤ M + 1 := by
  have hle := norm_collapse_le hζ hm
  have hsup : (Finset.range m).sup (normDigFn ζ) ≤ M := by
    refine Finset.sup_le fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.1 hj
    have hd := hdig j hj_lt
    unfold normDigFn; dsimp only
    split_ifs <;> omega
  omega

/-- Linear one-step budget for `norm (semSteps.bracket α x)` in `norm α`. -/
def stepNorm (k x : ℕ) : ℕ := (x + 2) * k + x + 4

theorem stepNorm_mono {k₁ k₂ x₁ x₂ : ℕ} (hk : k₁ ≤ k₂) (hx : x₁ ≤ x₂) :
    stepNorm k₁ x₁ ≤ stepNorm k₂ x₂ := by
  unfold stepNorm
  have := Nat.mul_le_mul (by omega : x₁ + 2 ≤ x₂ + 2) hk
  omega

private theorem multiple_mod_add_lt_pow {U : Multiple} {g u : Ordinal.{0}} {k : ℕ}
    (hk1 : 1 ≤ k) (hg : g < big) (hu_big : u < big)
    (hmod : (U.value + g) % weight < big ^ k) :
    (U.value + u) % weight < big ^ k := by
  have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  have hP : IsPrincipal (· + ·) weight := weight_principal
  have hW0 : weight ≠ 0 := W_ne_zero goodOmega_omegaOne
  have h1 := (add_div_mod_of_lt (x := U.value) hP hW0 (hg.trans hbw)).2
  have h2 := (add_div_mod_of_lt (x := U.value) hP hW0 (hu_big.trans hbw)).2
  have hU_lt : U.value % weight < big ^ k :=
    le_self_add.trans_lt (h1 ▸ hmod)
  have hu_pow : u < big ^ k :=
    hu_big.trans_le (by simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne hk1)
  rw [h2]
  exact pow_principal goodOmega_omegaOne k hU_lt hu_pow

private theorem norm_dig_collapse_le {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    (hcol : collapse ξ < limitOrdinal) (j : ℕ) :
    norm (dig big j ξ) ≤ norm (collapse ξ) := by
  have hk2 := norm_collapse_ge_two hξ hcol
  rcases norm_collapse_digit hξ hcol j with hlt | ⟨h1, _⟩
  · omega
  · rw [h1, norm_one]; omega

private theorem norm_multiple_step_le {U : Multiple} (hu : U.valid) {g z : Ordinal.{0}}
    (hg : g < big) (hξ : U.value + g < endpoint) (hcol : collapse (U.value + g) < limitOrdinal)
    (hz_big : z < big)
    (hz_norm : norm z ≤ norm (collapse (U.value + g)) + 1)
    (hc_rec : ∀ c < collapse (U.value + g), IsSuccLimit c → norm c < norm (collapse (U.value + g)) →
      ∀ x, norm (semSteps.bracket c x) ≤ stepNorm (norm c) x)
    (x : ℕ) :
    norm (U.step semSteps (Set.Iic endpoint) collapse collapse g z x) ≤
      stepNorm (norm (collapse (U.value + g))) x := by
  set k := norm (collapse (U.value + g))
  have hk2 : 2 ≤ k := norm_collapse_ge_two hξ hcol
  have hmod_ξ : (U.value + g) % weight < big ^ k := norm_collapse_degree hξ hcol
  have hU_lt : U.value < endpoint := (le_self_add : U.value ≤ U.value + g).trans_lt hξ
  cases U with
  | level q =>
    cases q with
    | zero =>
      simp only [Multiple.step]
      have hmul := norm_mul_nat_le z x
      have hroom : x * (k + 1) + 1 ≤ stepNorm k x := by dsimp only [stepNorm]; nlinarith
      exact hmul.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left x hz_norm) 1).trans hroom)
    | succ q =>
      simp only [Multiple.step]
      let ζ := weight * (q : Ordinal.{0}) + big ^ x + z
      have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
      have hpow_z_lt : big ^ x + z < big ^ (x + 1) := by
        cases x with
        | zero =>
          simp only [pow_zero, zero_add, pow_one]
          exact eps_principal goodOmega_omegaOne.opow_eq (one_lt_Omega goodOmega_omegaOne) hz_big
        | succ d' =>
          simpa only [mul_one] using lt_pow_succ_of (one_lt_Omega goodOmega_omegaOne)
            (hz_big.trans_le (by simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos d')))
      have hpow_z_w : big ^ x + z < weight :=
        hpow_z_lt.trans (pow_lt_W goodOmega_omegaOne (x + 1))
      have hζ_eq : ζ = weight * (q : Ordinal.{0}) + (big ^ x + z) := by simp [ζ, add_assoc]
      have hζ_ep : ζ < endpoint := hζ_eq ▸ W_mul_add_lt_omega hpow_z_w
      have hm_mod : ζ % weight < big ^ (x + 1) := by
        rw [hζ_eq, mul_add_mod_self, mod_eq_of_lt hpow_z_w]; exact hpow_z_lt
      let M := k + x + 3
      have hcol : norm (collapse ζ) ≤ M + 1 := by
        refine norm_collapse_le_of_digits hζ_ep (by dsimp [M]; omega) hm_mod
          (by dsimp [M]; omega) fun j hj => ?_
        rw [hζ_eq, dig_W_mul_add]
        cases x with
        | zero =>
          obtain rfl : j = 0 := by omega
          have h1z_big : 1 + z < big := by simpa using hpow_z_lt
          rw [pow_zero, dig_zero, mod_eq_of_lt h1z_big]
          have hadd := norm_add_le 1 z
          rw [norm_one] at hadd; dsimp [M]; omega
        | succ d' =>
          have hdvd_pow : big ∣ big ^ (d' + 1) := dvd_pow_self big (Nat.succ_ne_zero d')
          by_cases hj0 : j = 0
          · subst hj0; rw [dig_add_small_zero hdvd_pow hz_big]; dsimp [M]; omega
          · rw [dig_add_small_pos hdvd_pow hz_big (by omega)]
            by_cases hjeq : j = d' + 1
            · subst hjeq
              have hd_one : dig big (d' + 1) (big ^ (d' + 1)) = 1 := by
                simpa using dig_top goodOmega_omegaOne (k := d' + 1) (one_lt_Omega goodOmega_omegaOne)
                  (pow_pos' goodOmega_omegaOne (d' + 1))
              rw [hd_one, norm_one]; dsimp [M]; omega
            · have h0_eq : dig big j (big ^ (d' + 1)) = 0 := by
                simpa using (dig_add_pow_cases (W := 0) (m := d' + 1) (u := 1)
                  (dvd_zero _) (one_lt_Omega goodOmega_omegaOne) j).1 (by omega : j < d' + 1)
              rw [h0_eq, norm_zero]
              dsimp [M]; omega
      have hroom : M + 1 ≤ stepNorm k x := by dsimp only [M, stepNorm]; nlinarith
      exact hcol.trans hroom
  | digit V d c =>
    obtain ⟨hdvdV, hc_pos, hc_big⟩ := hu
    have hV_lt : V < endpoint := (le_self_add : V ≤ V + big ^ (d + 1) * c).trans_lt hU_lt
    have hd_c : dig big (d + 1) ((Multiple.digit V d c).value + g) = c := by
      simp only [Multiple.value]
      rw [dig_add_small_pos (big_dvd_digit_any c hdvdV) hg (by omega),
        (dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl]
    have hd1_lt_k : d + 1 < k := by
      by_contra! hge
      obtain ⟨q', r', hr', hξ_eq⟩ := exists_decomp goodOmega_omegaOne hξ
      have hrmod : ((Multiple.digit V d c).value + g) % weight = r' := by
        rw [hξ_eq, mul_add_mod_self, mod_eq_of_lt hr']
      have hr'_lt : r' < big ^ (d + 1) :=
        (hrmod ▸ hmod_ξ).trans_le (pow_le_pow' goodOmega_omegaOne hge)
      have hc0 : dig big (d + 1) ((Multiple.digit V d c).value + g) = 0 := by
        rw [hξ_eq, dig_W_mul_add]
        exact dig_eq_zero_of_lt goodOmega_omegaOne hr'_lt
      exact hc_pos.ne' (hd_c.symm.trans hc0)
    have hV_mod : V % weight < big ^ k := by
      have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
      have h1 := (add_div_mod_of_lt (x := (Multiple.digit V d c).value) weight_principal
        (W_ne_zero goodOmega_omegaOne) (hg.trans hbw)).2
      have h2 := (add_div_mod_of_lt (x := V) weight_principal (W_ne_zero goodOmega_omegaOne)
        (power_digit_lt_weight (d + 1) hc_big)).2
      simp only [Multiple.value] at h1
      exact le_self_add.trans_lt (h2 ▸ le_self_add.trans_lt (h1 ▸ hmod_ξ))
    have hdigV_le : ∀ j ≥ d + 2, norm (dig big j V) ≤ k := fun j hj => by
      have heq_j : dig big j ((Multiple.digit V d c).value + g) = dig big j V := by
        simp only [Multiple.value]
        rw [dig_add_small_pos (big_dvd_digit_any c hdvdV) hg (by omega),
          (dig_add_pow_cases hdvdV hc_big j).2.2 (by omega)]
      rw [← heq_j]
      exact norm_dig_collapse_le hξ hcol j
    by_cases pr : ∃ v, c = v + 1
    · simp only [Multiple.step, dite_eq_left pr]
      let v := pr.choose
      have hv_eq : c = v + 1 := pr.choose_spec
      have hv_big : v < big := (lt_add_one v).trans (hv_eq ▸ hc_big)
      have hv_norm : norm v ≤ k := by
        have hlt_v : norm v < norm c := hv_eq ▸ norm_lt_succ v
        have hc_norm : norm c ≤ k := hd_c ▸ norm_dig_collapse_le hξ hcol (d + 1)
        omega
      let F : Ordinal.{0} → Ordinal.{0} := fun u => collapse (V + big ^ (d + 1) * v + big ^ d * u)
      have hdvd_mid : big ^ (d + 1) ∣ V + big ^ (d + 1) * v :=
        ord_dvd_add ((pow_dvd_pow big (by omega : d + 1 ≤ d + 2)).trans hdvdV) (dvd_mul_right _ _)
      have hiter : ∀ m : ℕ, F^[m] z < big ∧ norm (F^[m] z) ≤ k + m + 1 := by
        intro m; induction m with
        | zero => exact ⟨hz_big, by simpa using hz_norm⟩
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          let ζ := V + big ^ (d + 1) * v + big ^ d * F^[m] z
          have hζ_ep : ζ < endpoint :=
            add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
              (power_digit_lt_weight d ih.1)
          have hζ_mod : ζ % weight < big ^ k := by
            have h1 := (add_div_mod_of_lt (x := V) weight_principal (W_ne_zero goodOmega_omegaOne)
              (power_digit_lt_weight (d + 1) hv_big)).2
            have h2 := (add_div_mod_of_lt (x := V + big ^ (d + 1) * v) weight_principal
              (W_ne_zero goodOmega_omegaOne) (power_digit_lt_weight d ih.1)).2
            dsimp only [ζ]
            rw [h2, h1]
            have hp1 : big ^ (d + 1) * v < big ^ k :=
              (digit_lt_pow d hv_big).trans_le (pow_le_pow' goodOmega_omegaOne hd1_lt_k)
            have hp2' : big ^ d * F^[m] z < big ^ (d + 1) := by
              simpa only [add_zero] using lt_pow_succ_of ih.1 (pow_pos' goodOmega_omegaOne d)
            have hp2 : big ^ d * F^[m] z < big ^ k :=
              hp2'.trans_le (pow_le_pow' goodOmega_omegaOne hd1_lt_k.le)
            exact pow_principal goodOmega_omegaOne k
              (pow_principal goodOmega_omegaOne k hV_mod hp1) hp2
          have hfn : norm (F (F^[m] z)) ≤ (k + m + 1) + 1 := by
            refine norm_collapse_le_of_digits hζ_ep (by omega) hζ_mod (by omega) fun j _ => ?_
            dsimp only [ζ]
            rcases lt_trichotomy j d with hlt | rfl | hgt
            · rw [(dig_add_pow_cases hdvd_mid ih.1 j).1 hlt, norm_zero]; omega
            · rw [(dig_add_pow_cases hdvd_mid ih.1 j).2.1 rfl]; exact ih.2
            · rw [(dig_add_pow_cases hdvd_mid ih.1 j).2.2 hgt]
              rcases (by omega : j = d + 1 ∨ d + 2 ≤ j) with rfl | hj2
              · rw [(dig_add_pow_cases hdvdV hv_big (d + 1)).2.1 rfl]; omega
              · rw [(dig_add_pow_cases hdvdV hv_big j).2.2 (by omega)]
                have := hdigV_le j hj2; omega
          exact ⟨collapse_countable _ hζ_ep.le, by omega⟩
      have hlast := (hiter x).2
      have hroom : k + x + 1 ≤ stepNorm k x := by dsimp only [stepNorm]; nlinarith
      exact hlast.trans hroom
    · simp only [Multiple.step, dite_eq_right pr]
      have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hc_pos.ne' pr
      have hc_α : c < collapse ((Multiple.digit V d c).value + g) := by
        have h0 := ((collapse_isLeast hξ.le).1.2.2.1.2.2.2 (d + 1)).1
        rwa [hd_c] at h0
      have hc_norm_lt : norm c < k := by
        rcases norm_collapse_digit hξ hcol (d + 1) with hlt | ⟨h1, _⟩
        · rwa [hd_c] at hlt
        · rw [hd_c] at h1; exact (not_isSuccLimit_one (h1 ▸ hc_lim)).elim
      have hsc_norm : norm (semSteps.bracket c x) ≤ stepNorm (k - 1) x :=
        (hc_rec c hc_α hc_lim hc_norm_lt x).trans (stepNorm_mono (by omega) le_rfl)
      have hsc_big : semSteps.bracket c x < big := (semSteps.lt c hc_lim x).trans hc_big
      suffices hmain : ∀ z', z' < big → norm z' ≤ k + 1 →
          norm (collapse (V + big ^ (d + 1) * semSteps.bracket c x + z')) ≤ stepNorm k x by
        split_ifs
        · exact hmain c hc_big (by omega)
        · exact hmain z hz_big hz_norm
      intro z' hz'_big hz'_norm
      let ζ := V + big ^ (d + 1) * semSteps.bracket c x + z'
      have hζ_ep : ζ < endpoint :=
        add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hsc_big))
          (hz'_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
      have hζ_mod : ζ % weight < big ^ k := by
        have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
        have h1 := (add_div_mod_of_lt (x := V) weight_principal (W_ne_zero goodOmega_omegaOne)
          (power_digit_lt_weight (d + 1) hsc_big)).2
        have h2 := (add_div_mod_of_lt (x := V + big ^ (d + 1) * semSteps.bracket c x)
          weight_principal (W_ne_zero goodOmega_omegaOne) (hz'_big.trans hbw)).2
        dsimp only [ζ]
        rw [h2, h1]
        have hp1 : big ^ (d + 1) * semSteps.bracket c x < big ^ k :=
          (digit_lt_pow d hsc_big).trans_le (pow_le_pow' goodOmega_omegaOne hd1_lt_k)
        have hp2 : z' < big ^ k :=
          hz'_big.trans_le (by simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (by omega : 1 ≤ k))
        exact pow_principal goodOmega_omegaOne k
          (pow_principal goodOmega_omegaOne k hV_mod hp1) hp2
      have hdvd_km : big ∣ V + big ^ (d + 1) * semSteps.bracket c x :=
        big_dvd_digit_any (semSteps.bracket c x) hdvdV
      let M := max (k + 1) (stepNorm (k - 1) x)
      have hcol : norm (collapse ζ) ≤ M + 1 := by
        refine norm_collapse_le_of_digits hζ_ep (by dsimp [M]; omega) hζ_mod
          (by dsimp [M]; omega) fun j _ => ?_
        dsimp only [ζ]
        by_cases hj0 : j = 0
        · subst hj0
          rw [dig_add_small_zero hdvd_km hz'_big]; dsimp [M]; omega
        · rw [dig_add_small_pos hdvd_km hz'_big (by omega)]
          rcases lt_trichotomy j (d + 1) with hlt | rfl | hgt
          · rw [(dig_add_pow_cases hdvdV hsc_big j).1 hlt, norm_zero]; dsimp [M]; omega
          · rw [(dig_add_pow_cases hdvdV hsc_big (d + 1)).2.1 rfl]; dsimp [M]; omega
          · rw [(dig_add_pow_cases hdvdV hsc_big j).2.2 hgt]
            have := hdigV_le j hgt; dsimp [M]; omega
      have hroom : M + 1 ≤ stepNorm k x := by
        dsimp only [M, stepNorm]
        have hsub : (x + 2) * (k - 1) + x + 4 + 1 ≤ (x + 2) * k + x + 4 := by
          obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [hk']; simp only [Nat.add_sub_cancel]; nlinarith
        have hlin : k + 2 ≤ (x + 2) * k + x + 4 := by nlinarith
        omega
      exact hcol.trans hroom

/-- **Linear One-Step Norm Bound** on `[0, Λ)`: for every limit ordinal `α < Λ` and `x : ℕ`,
`norm (semSteps.bracket α x) ≤ stepNorm (norm α) x := (x + 2) * norm α + x + 4`. -/
theorem norm_sem_bracket_le {α : Ordinal.{0}} (hα : α < limitOrdinal) (hl : IsSuccLimit α)
    (x : ℕ) : norm (semSteps.bracket α x) ≤ stepNorm (norm α) x := by
  revert x
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro x
    by_cases hr0 : α - ω ^ Ordinal.log ω α = 0
    · have hp_eq : ω ^ Ordinal.log ω α = α := by
        have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hl.bot_lt.ne')
        rwa [hr0, add_zero] at h
      obtain ⟨ξ₀, hξ₀_lt, hξ₀_eq⟩ := principal_preimage hα ⟨Ordinal.log ω α, hp_eq.symm⟩
      obtain ⟨U, g, hu, hg, rfl⟩ := decomp_multiple hξ₀_lt
      rw [← hξ₀_eq] at hα hl ⊢
      rw [sem_principal U hu g hg hξ₀_lt hα hl x]
      set k := norm (collapse (U.value + g))
      have hk2 : 2 ≤ k := norm_collapse_ge_two hξ₀_lt hα
      have hmod_ξ : (U.value + g) % weight < big ^ k := norm_collapse_degree hξ₀_lt hα
      have hrec : ∀ c < collapse (U.value + g), IsSuccLimit c → norm c < k →
          ∀ m, norm (semSteps.bracket c m) ≤ stepNorm (norm c) m :=
        fun c hc hcl _ m => ih c (hc.trans_eq hξ₀_eq) (hc.trans hα) hcl m
      have hd0 : dig big 0 (U.value + g) = g := dig_add_small_zero (big_dvd_multiple hu) hg
      by_cases pr : ∃ v, g = v + 1
      · simp only [principalStep, dite_eq_left pr]
        let v := pr.choose
        have hv_eq : g = v + 1 := pr.choose_spec
        have hv_big : v < big := (lt_add_one v).trans (hv_eq ▸ hg)
        have harg_v : U.value + v < endpoint :=
          ((add_lt_add_iff_left U.value).2 (hv_eq ▸ lt_add_one v)).trans hξ₀_lt
        have hv_norm : norm v ≤ k := by
          have hlt_v : norm v < norm g := hv_eq ▸ norm_lt_succ v
          have hg_norm : norm g ≤ k := hd0 ▸ norm_dig_collapse_le hξ₀_lt hα 0
          omega
        have hz_norm : norm (collapse (U.value + v)) ≤ k + 1 := by
          refine norm_collapse_le_of_digits harg_v (by omega)
            (multiple_mod_add_lt_pow (by omega) hg hv_big hmod_ξ) (by omega) fun j _ => ?_
          by_cases hj0 : j = 0
          · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hv_big]; exact hv_norm
          · rw [dig_add_small_pos (big_dvd_multiple hu) hv_big (by omega),
              ← dig_add_small_pos (big_dvd_multiple hu) hg (by omega)]
            exact norm_dig_collapse_le hξ₀_lt hα j
        exact norm_multiple_step_le hu hg hξ₀_lt hα (collapse_countable _ harg_v.le) hz_norm hrec x
      · by_cases hz0 : g = 0
        · simp only [principalStep, dite_eq_right pr, ite_eq_left hz0]
          exact norm_multiple_step_le hu hg hξ₀_lt hα (Omega_pos goodOmega_omegaOne)
            (by rw [norm_zero]; omega) hrec x
        · by_cases hfx : Fixed (Set.Iic endpoint) collapse (U.value + g) U.value g
          · simp only [principalStep, dite_eq_right pr, ite_eq_right hz0, ite_eq_left hfx]
            have hg_norm : norm g ≤ k + 1 :=
              (hd0 ▸ norm_dig_collapse_le hξ₀_lt hα 0).trans (Nat.le_succ k)
            exact norm_multiple_step_le hu hg hξ₀_lt hα hg hg_norm hrec x
          · simp only [principalStep, dite_eq_right pr, ite_eq_right hz0, ite_eq_right hfx,
              Multiple.step]
            have hg_lim : IsSuccLimit g := limit_of_ne_zero_succ hz0 pr
            have hg_α : g < collapse (U.value + g) := by
              have h0 := ((collapse_isLeast hξ₀_lt.le).1.2.2.1.2.2.2 0).1
              rwa [hd0] at h0
            have hg_norm_lt : norm g < k := by
              rcases norm_collapse_digit hξ₀_lt hα 0 with hlt | ⟨h1, _⟩
              · rwa [hd0] at hlt
              · rw [hd0] at h1; exact (not_isSuccLimit_one (h1 ▸ hg_lim)).elim
            have hsg_norm : norm (semSteps.bracket g x) ≤ stepNorm (k - 1) x :=
              (hrec g hg_α hg_lim hg_norm_lt x).trans (stepNorm_mono (by omega) le_rfl)
            have hsg_big : semSteps.bracket g x < big := (semSteps.lt g hg_lim x).trans hg
            have harg_sg : U.value + semSteps.bracket g x < endpoint :=
              ((add_lt_add_iff_left U.value).2 (semSteps.lt g hg_lim x)).trans hξ₀_lt
            let M := max k (stepNorm (k - 1) x)
            have hcol : norm (collapse (U.value + semSteps.bracket g x)) ≤ M + 1 := by
              refine norm_collapse_le_of_digits harg_sg (by dsimp [M]; omega)
                (multiple_mod_add_lt_pow (by omega) hg hsg_big hmod_ξ) (by dsimp [M]; omega)
                fun j _ => ?_
              by_cases hj0 : j = 0
              · subst hj0
                rw [dig_add_small_zero (big_dvd_multiple hu) hsg_big]; dsimp [M]; omega
              · rw [dig_add_small_pos (big_dvd_multiple hu) hsg_big (by omega),
                  ← dig_add_small_pos (big_dvd_multiple hu) hg (by omega)]
                have := norm_dig_collapse_le hξ₀_lt hα j; dsimp [M]; omega
            have hroom : M + 1 ≤ stepNorm k x := by
              dsimp only [M, stepNorm]
              have hsub : (x + 2) * (k - 1) + x + 4 + 1 ≤ (x + 2) * k + x + 4 := by
                obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                rw [hk']; simp only [Nat.add_sub_cancel]; nlinarith
              have hlin : k + 1 ≤ (x + 2) * k + x + 4 := by nlinarith
              omega
            exact hcol.trans hroom
    · set d := Ordinal.log ω α
      set r := α - ω ^ d
      have hα_eq : ω ^ d + r = α :=
        Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hl.bot_lt.ne')
      have hr_lt_α : r < α := Ordinal.sub_omega0_opow_log_lt hl.bot_lt.ne'
      have hp : ω ^ d + r < ω ^ d * ω := by
        rw [hα_eq, ← opow_add_one, ← Order.succ_eq_add_one]
        exact lt_opow_succ_log_self one_lt_omega0 α
      have hα_norm : norm α = norm (ω ^ d) + norm r := by
        rw [← hα_eq]; exact norm_sum_cnf hr0 hp
      have hr_lim : IsSuccLimit r := by
        rcases zero_or_succ_or_isSuccLimit r with hr_z | ⟨v, hv⟩ | hrl
        · exact (hr0 hr_z).elim
        · rw [Order.succ_eq_add_one] at hv
          have hα_succ : α = Order.succ (ω ^ d + v) := by
            rw [Order.succ_eq_add_one, add_assoc, hv, hα_eq]
          exact (not_isSuccLimit_succ _ (hα_succ ▸ hl)).elim
        · exact hrl
      have hsum_step : semSteps.bracket α x = ω ^ d + semSteps.bracket r x := by
        rw [← hα_eq]
        exact sem_sum d r hr_lim hp (hα_eq.symm ▸ hα) x
      rw [hsum_step]
      have hih_r : norm (semSteps.bracket r x) ≤ stepNorm (norm r) x :=
        ih r hr_lt_α (hr_lt_α.trans hα) hr_lim x
      have hadd := norm_add_le (ω ^ d) (semSteps.bracket r x)
      rw [hα_norm]; dsimp only [stepNorm] at hih_r ⊢; nlinarith

/-! ## 2. Trace states and cumulative `norm` budget along a Hardy run -/

/-- Nonterminal states along the Hardy computation from `(a, n)`. -/
def states (s : LimitSteps) (a : Ordinal.{0}) : ℕ → List Ordinal.{0} :=
  a.limitRecOn (motive := fun _ => ℕ → List Ordinal.{0}) (fun _ => [])
    (fun b f n => (b + 1) :: f (n + 1))
    (fun b hb ih n => b :: ih _ (s.lt b hb n) n)

/-- Including the terminal zero gives a nonempty descending trace even at initial ordinal zero. -/
private theorem full_states_spec (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) :
    hardy s a n < n + (states s a n ++ [0]).length ∧ (states s a n ++ [0]).Pairwise (· > ·) ∧
    ∀ b ∈ states s a n ++ [0], b ≤ a := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simp [states]
  | add_one a ih =>
    obtain ⟨hh, hp, hb⟩ := ih (n + 1)
    simp only [states, limitRecOn_add_one, List.cons_append] at *
    rw [hardy_succ]
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using hh,
      List.pairwise_cons.2 ⟨fun b h => (hb b h).trans_lt (lt_add_one a), hp⟩, ?_⟩
    intro b h; rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · exact (hb b h).trans (lt_add_one a).le
  | limit a hl ih =>
    obtain ⟨hh, hp, hb⟩ := ih _ (s.lt a hl n) n
    simp only [states, limitRecOn_limit _ _ _ _ hl, List.cons_append] at *
    rw [hardy_limit s hl]
    refine ⟨hh.trans_le (Nat.add_le_add_left (Nat.le_succ _) _),
      List.pairwise_cons.2 ⟨fun b h => (hb b h).trans_lt (s.lt a hl n), hp⟩, ?_⟩
    intro b h; rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · exact (hb b h).trans (s.lt a hl n).le

theorem states_spec (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) :
    hardy s a n ≤ n + (states s a n).length ∧ (states s a n).Pairwise (· > ·) ∧
    ∀ b ∈ states s a n, b ≤ a := by
  obtain ⟨hh, hp, hb⟩ := full_states_spec s a n
  exact ⟨by simpa [← Nat.add_assoc] using hh, (List.pairwise_append.1 hp).1,
    fun b h => hb b (List.mem_append_left _ h)⟩

/-- Cumulative norm budget along a Hardy run. -/
def runNorm : ℕ → ℕ
  | 0 => 6
  | m + 1 => stepNorm (runNorm m) (m + 2)

theorem base_le_runNorm : ∀ m : ℕ, m + 6 ≤ runNorm m
  | 0 => le_rfl
  | m + 1 => by
    rw [runNorm]
    have ih := base_le_runNorm m
    dsimp only [stepNorm]; nlinarith

theorem runNorm_mono : Monotone runNorm := by
  apply monotone_nat_of_le_succ
  intro m
  rw [runNorm]
  dsimp only [stepNorm]; nlinarith

theorem states_add_one (s : LimitSteps) (b : Ordinal.{0}) (n : ℕ) :
    states s (b + 1) n = (b + 1) :: states s b (n + 1) := by
  rw [states, limitRecOn_add_one]; rfl

theorem states_limit (s : LimitSteps) {b : Ordinal.{0}} (hb : IsSuccLimit b) (n : ℕ) :
    states s b n = b :: states s (s.bracket b n) n := by
  rw [states, limitRecOn_limit _ _ _ _ hb]; rfl

/-- The paper's canonical fundamental-sequence system `semSteps` satisfies all 5 axioms of `GoodFS`. -/
theorem semSteps_goodFS : GoodFS semSteps where
  top := sem_top
  norm_step := fun hα hl n => norm_sem_bracket_le hα hl n
  hit_norm := sem_hit_hardy
  add_block := sem_add_block
  eps_mul_omega := sem_eps_mul_omega

/-- The norm of every state, including the terminal zero, under (G2) alone (Lemma 6.2(3)). -/
theorem full_states_norm_le {s : LimitSteps} (hstep : NormStep s)
    {a : Ordinal.{0}} (ha : a < limitOrdinal) :
    ∀ {x m : ℕ}, norm a ≤ runNorm m → x ≤ m + 2 →
      ∀ j (hj : j < (states s a x ++ [0]).length),
        norm ((states s a x ++ [0])[j]) ≤ runNorm (m + j) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    intro x m _ _ j hj
    simp [states, norm_zero]
    exact (by omega : 1 ≤ m + j + 6).trans (base_le_runNorm _)
  | add_one b ih =>
    intro x m hnorm hx j hj
    have heq := states_add_one s b x
    cases j with
    | zero => simp [heq, hnorm]
    | succ j =>
      have hb_lt : b < limitOrdinal := (lt_add_one b).trans ha
      have hb_norm : norm b ≤ runNorm (m + 1) :=
        (norm_lt_succ b).le.trans (hnorm.trans (runNorm_mono (Nat.le_succ m)))
      have hj' : j < (states s b (x + 1) ++ [0]).length := by rw [heq] at hj; simpa using hj
      simpa only [heq, List.cons_append, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using
        ih hb_lt hb_norm (by omega : x + 1 ≤ (m + 1) + 2) j hj'
  | limit b hb ih =>
    intro x m hnorm hx j hj
    have heq := states_limit s hb x
    cases j with
    | zero => simp [heq, hnorm]
    | succ j =>
      have hsb_lt : s.bracket b x < limitOrdinal := (s.lt b hb x).trans ha
      have hsb_norm : norm (s.bracket b x) ≤ runNorm (m + 1) :=
        (hstep ha hb x).trans (stepNorm_mono hnorm hx)
      have hj' : j < (states s (s.bracket b x) x ++ [0]).length := by
        rw [heq] at hj; simpa using hj
      simpa only [heq, List.cons_append, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using
        ih (s.bracket b x) (s.lt b hb x) hsb_lt hsb_norm
          (by omega : x ≤ (m + 1) + 2) j hj'

theorem states_norm_le {s : LimitSteps} (hs : GoodFS s)
    {a : Ordinal.{0}} (ha : a < limitOrdinal) :
    ∀ {x m : ℕ}, norm a ≤ runNorm m → x ≤ m + 2 →
      ∀ j (hj : j < (states s a x).length),
        norm ((states s a x)[j]) ≤ runNorm (m + j) := by
  intro x m hn hx j hj
  rw [List.getElem_append_left' hj [0]]
  exact full_states_norm_le hs.norm_step ha hn hx j (by simp; omega)

private theorem positive_level_bracket {s : LimitSteps} (hstep : NormStep s) {i k x : ℕ}
    (hi : 1 ≤ i) (hx : x ≤ k + 2) :
    IsSuccLimit (collapse (weight * (i : Ordinal.{0}))) ∧
      norm (s.bracket (collapse (weight * (i : Ordinal.{0}))) x) ≤ runNorm (k + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
  have hlim := eps_limit (collapse_level_eps q)
  have hnorm := hstep (collapse_level_lt_top (q + 1)) hlim x
  rw [norm_collapse_level] at hnorm
  have hbase : 2 ≤ runNorm k := by have := base_le_runNorm k; omega
  exact ⟨hlim, hnorm.trans (stepNorm_mono hbase hx)⟩

/-- At a positive finite level the bracket is at a limit. Its full trace remains below
that level and satisfies the bound in Lemma 6.2(3), using (G2) alone. -/
theorem level_bracket_states {s : LimitSteps} (hstep : NormStep s) {i : ℕ} (hi : 1 ≤ i) :
    let level := collapse (weight * (i : Ordinal.{0}))
    let run := states s (s.bracket level i) i ++ [0]
    ∀ j (hj : j < run.length),
      run[j] < level ∧ norm run[j] ≤ runNorm (i + j + 1) := by
  let level := collapse (weight * (i : Ordinal.{0}))
  let a := s.bracket level i
  obtain ⟨hlim, hnorm⟩ := positive_level_bracket hstep hi (by omega : i ≤ i + 2)
  have htop : level < limitOrdinal := collapse_level_lt_top i
  have ha : a < level := s.lt _ hlim i
  dsimp only
  intro j hj
  have hjle := (full_states_spec s a i).2.2 _ (List.getElem_mem hj)
  have hbound := full_states_norm_le hstep (ha.trans htop) hnorm (by omega : i ≤ (i + 1) + 2) j hj
  exact ⟨hjle.trans_lt ha, by simpa only [Nat.add_right_comm i 1 j] using hbound⟩

/-! ## 3. Canonical base-`Ω` digits and direct ordinal-to-tree compiler `psi` -/

/-- Degree of `ξ % Ω^ω`: `0` if `ξ % Ω^ω < Ω`, else the unique `d` with `Ω^d ≤ ξ % Ω^ω < Ω^(d+1)`. -/
def polyDeg (ξ : Ordinal.{0}) : ℕ :=
  Nat.find (exists_lt_pow_of_lt_W goodOmega_omegaOne (mod_lt ξ (W_ne_zero goodOmega_omegaOne)))

theorem polyDeg_spec (ξ : Ordinal.{0}) : ξ % weight < big ^ (polyDeg ξ + 1) :=
  Nat.find_spec (exists_lt_pow_of_lt_W goodOmega_omegaOne (mod_lt ξ (W_ne_zero goodOmega_omegaOne)))

theorem polyDeg_pos_le {ξ : Ordinal.{0}} (h : 0 < polyDeg ξ) : big ^ polyDeg ξ ≤ ξ % weight := by
  by_contra! hlt
  have hmin := Nat.find_min
    (exists_lt_pow_of_lt_W goodOmega_omegaOne (mod_lt ξ (W_ne_zero goodOmega_omegaOne)))
    (show polyDeg ξ - 1 < polyDeg ξ by omega)
  exact hmin (by rwa [show polyDeg ξ - 1 + 1 = polyDeg ξ by omega])

theorem polyDeg_le_of_lt {ξ : Ordinal.{0}} {d : ℕ} (h : ξ % weight < big ^ (d + 1)) :
    polyDeg ξ ≤ d :=
  Nat.find_min' (exists_lt_pow_of_lt_W goodOmega_omegaOne (mod_lt ξ (W_ne_zero goodOmega_omegaOne))) h

private theorem dig_mod_weight (j : ℕ) (ξ : Ordinal.{0}) : dig big j (ξ % weight) = dig big j ξ := by
  conv_rhs => rw [← div_add_mod ξ weight]
  obtain ⟨k, hk⟩ := dvd_mul_of_dvd_left (pow_dvd_weight (j + 1)) (ξ / weight)
  unfold dig
  rw [hk, mul_add_mod_self]

private theorem dig_mod_pow_lt {m d : ℕ} (hmd : m < d) (r : Ordinal.{0}) :
    dig big m (r % big ^ d) = dig big m r := by
  conv_rhs => rw [← div_add_mod r (big ^ d)]
  obtain ⟨k, hk⟩ := dvd_mul_of_dvd_left (pow_dvd_pow big (by omega : m + 1 ≤ d)) (r / big ^ d)
  unfold dig
  rw [hk, mul_add_mod_self]

private theorem dig_top_of_lt {d : ℕ} {r : Ordinal.{0}} (hr : r < big ^ (d + 1)) :
    dig big d r = r / big ^ d := by
  unfold dig
  rw [mod_eq_of_lt hr]

private theorem mod_eq_of_dig_eq : ∀ (d : ℕ) {r₁ r₂ : Ordinal.{0}},
    r₁ < big ^ (d + 1) → r₂ < big ^ (d + 1) →
    (∀ j ≤ d, dig big j r₁ = dig big j r₂) → r₁ = r₂
  | 0, r₁, r₂, h₁, h₂, hdig => by
    have hd := hdig 0 le_rfl
    rw [dig_top_of_lt h₁, dig_top_of_lt h₂, pow_zero, div_one, div_one] at hd
    exact hd
  | d + 1, r₁, r₂, h₁, h₂, hdig => by
    have hq : r₁ / big ^ (d + 1) = r₂ / big ^ (d + 1) := by
      have hd := hdig (d + 1) le_rfl
      rwa [dig_top_of_lt h₁, dig_top_of_lt h₂] at hd
    have hrem : r₁ % big ^ (d + 1) = r₂ % big ^ (d + 1) :=
      mod_eq_of_dig_eq d (mod_lt r₁ (pow_ne_zero' goodOmega_omegaOne _))
        (mod_lt r₂ (pow_ne_zero' goodOmega_omegaOne _)) fun j hj => by
          rw [dig_mod_pow_lt (by omega), dig_mod_pow_lt (by omega)]
          exact hdig j (by omega)
    rw [← div_add_mod r₁ (big ^ (d + 1)), ← div_add_mod r₂ (big ^ (d + 1)), hq, hrem]

private theorem mod_lt_of_top_diff : ∀ (d : ℕ) {r₁ r₂ : Ordinal.{0}} {j : ℕ},
    r₁ < big ^ (d + 1) → r₂ < big ^ (d + 1) → j ≤ d →
    (∀ m, j < m → m ≤ d → dig big m r₁ = dig big m r₂) →
    dig big j r₁ < dig big j r₂ → r₁ < r₂
  | 0, r₁, r₂, j, h₁, h₂, hj, _, hlt => by
    obtain rfl : j = 0 := by omega
    rwa [dig_top_of_lt h₁, dig_top_of_lt h₂, pow_zero, div_one, div_one] at hlt
  | d + 1, r₁, r₂, j, h₁, h₂, hj, heq, hlt => by
    by_cases hjd : j = d + 1
    · subst hjd
      rw [dig_top_of_lt h₁, dig_top_of_lt h₂] at hlt
      calc r₁ = big ^ (d + 1) * (r₁ / big ^ (d + 1)) + r₁ % big ^ (d + 1) := (div_add_mod _ _).symm
        _ < big ^ (d + 1) * (r₁ / big ^ (d + 1)) + big ^ (d + 1) :=
            (add_lt_add_iff_left _).2 (mod_lt _ (pow_ne_zero' goodOmega_omegaOne _))
        _ = big ^ (d + 1) * (r₁ / big ^ (d + 1) + 1) := by rw [mul_add, mul_one]
        _ ≤ big ^ (d + 1) * (r₂ / big ^ (d + 1)) :=
            mul_le_mul_right (Order.add_one_le_of_lt hlt) _
        _ ≤ r₂ := by
            conv_rhs => rw [← div_add_mod r₂ (big ^ (d + 1))]
            exact le_self_add
    · have hq : r₁ / big ^ (d + 1) = r₂ / big ^ (d + 1) := by
        have hd := heq (d + 1) (by omega) le_rfl
        rwa [dig_top_of_lt h₁, dig_top_of_lt h₂] at hd
      have hrem : r₁ % big ^ (d + 1) < r₂ % big ^ (d + 1) :=
        mod_lt_of_top_diff d (j := j) (mod_lt _ (pow_ne_zero' goodOmega_omegaOne (d + 1)))
          (mod_lt _ (pow_ne_zero' goodOmega_omegaOne (d + 1))) (by omega)
          (fun m hm1 hm2 => by
            rw [dig_mod_pow_lt (by omega), dig_mod_pow_lt (by omega)]
            exact heq m hm1 (by omega))
          (by rwa [dig_mod_pow_lt (by omega), dig_mod_pow_lt (by omega)])
      rw [← div_add_mod r₁ (big ^ (d + 1)), ← div_add_mod r₂ (big ^ (d + 1)), hq]
      exact (add_lt_add_iff_left _).2 hrem

/-- Canonical base-`Ω` digit list `[c_d, …, c_0]` of `ξ % Ω^ω` (highest power first, nonempty). -/
def canonDigits (ξ : Ordinal.{0}) : List Ordinal.{0} :=
  List.ofFn fun i : Fin (polyDeg ξ + 1) => dig big (polyDeg ξ - i.val) ξ

theorem canonDigits_length (ξ : Ordinal.{0}) : (canonDigits ξ).length = polyDeg ξ + 1 := by
  simp [canonDigits]

private theorem canonDigits_nonempty (ξ : Ordinal.{0}) : canonDigits ξ ≠ [] := by
  intro h; have := congrArg List.length h; rw [canonDigits_length] at this; simp at this

theorem canonDigits_mem_dig {ξ c : Ordinal.{0}} (hc : c ∈ canonDigits ξ) :
    ∃ j : ℕ, c = dig big j ξ := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
  exact ⟨polyDeg ξ - i.val, rfl⟩

theorem canonDigits_lt_collapse {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    {c : Ordinal.{0}} (hc : c ∈ canonDigits ξ) : c < collapse ξ := by
  obtain ⟨j, rfl⟩ := canonDigits_mem_dig hc
  exact ((collapse_isLeast hξ.le).1.2.2.1.2.2.2 j).1

theorem canonDigits_length_le_norm {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    (hcol : collapse ξ < limitOrdinal) :
    (canonDigits ξ).length ≤ norm (collapse ξ) := by
  have hk2 := norm_collapse_ge_two hξ hcol
  obtain ⟨m, hm⟩ : ∃ m, norm (collapse ξ) = m + 1 := ⟨norm (collapse ξ) - 1, by omega⟩
  have hdeg : polyDeg ξ ≤ m := polyDeg_le_of_lt (hm ▸ norm_collapse_degree hξ hcol)
  rw [canonDigits_length, hm]; omega

def psums {k : ℕ} (acc : T (Fin (k + 1))) : List (T (Fin (k + 1))) → List (T (Fin (k + 1)))
  | [] => [acc]
  | t :: ts => acc :: psums (T.node 0 [acc, t]) ts

theorem psums_length {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    (psums acc ts).length = ts.length + 1 := by
  induction ts generalizing acc with
  | nil => rfl
  | cons _ ts ih => simp [psums, ih]

private theorem psums_getElem_zero {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    (psums acc ts)[0]'(by rw [psums_length]; omega) = acc := by
  cases ts <;> rfl

private theorem psums_getElem_succ {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1))))
    (i : ℕ) (hi : i < ts.length) :
    (psums acc ts)[i + 1]'(by rw [psums_length]; omega) =
      T.node 0 [(psums acc ts)[i]'(by rw [psums_length]; omega), ts[i]] := by
  induction ts generalizing acc i with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero =>
      simp only [psums, List.getElem_cons_succ, List.getElem_cons_zero]
      exact psums_getElem_zero (T.node 0 [acc, t]) ts
    | succ i =>
      simp only [psums, List.getElem_cons_succ]
      exact ih (T.node 0 [acc, t]) i (by simp at hi; omega)

open Classical in
/-- Direct syntax-free ordinal-to-tree compiler `psi k : Ordinal.{0} → T (Fin (k + 1))`
defined by well-founded recursion on `Ordinal.{0}` via Cantor normal form and `ϑ⁻¹`. -/
def psi (k : ℕ) (α : Ordinal.{0}) : T (Fin (k + 1)) :=
  if h0 : α = 0 then
    T.leaf 0
  else
    let p := ω ^ Ordinal.log ω α
    let r := α - p
    if hr : r ≠ 0 then
      have _hp_lt : p < α :=
        (lt_add_of_pos_right p (pos_iff_ne_zero.2 hr)).trans_eq
          (Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0))
      have _hr_lt : r < α := Ordinal.sub_omega0_opow_log_lt h0
      T.node 0 [psi k p, psi k r]
    else if hex : ∃ ξ < endpoint, collapse ξ = α then
      let ξ := Classical.choose hex
      have hξ : ξ < endpoint := (Classical.choose_spec hex).1
      have hcξ : collapse ξ = α := (Classical.choose_spec hex).2
      let q := Classical.choose
        (lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hξ))
      let lbl : Fin (k + 1) := if hq : q ≤ k then ⟨q, Nat.lt_succ_of_le hq⟩ else 0
      let cs := (canonDigits ξ).attach.map fun ⟨c, hc⟩ =>
        have _hc_lt : c < α := hcξ ▸ canonDigits_lt_collapse hξ hc
        psi k c
      match cs with
      | [] => T.node lbl [T.leaf 0, T.leaf 0, T.leaf 0]
      | t0 :: ts => T.node lbl (T.leaf 0 :: T.leaf 0 :: psums t0 ts)
    else
      T.leaf 0
termination_by α

theorem psi_zero (k : ℕ) : psi k 0 = T.leaf 0 := by
  rw [psi]; simp

theorem psi_sum (k : ℕ) {α : Ordinal.{0}} (h0 : α ≠ 0)
    (hr : α - ω ^ Ordinal.log ω α ≠ 0) :
    psi k α = T.node 0 [psi k (ω ^ Ordinal.log ω α), psi k (α - ω ^ Ordinal.log ω α)] := by
  conv_lhs => rw [psi]
  dsimp only
  rw [dite_eq_right h0, dite_eq_left hr]

theorem psi_collapse (k : ℕ) {ξ : Ordinal.{0}} (hξ : ξ < endpoint) {q : ℕ}
    (hq_eq : ξ / weight = q) :
    psi k (collapse ξ) =
      let lbl : Fin (k + 1) := if hq : q ≤ k then ⟨q, Nat.lt_succ_of_le hq⟩ else 0
      match (canonDigits ξ).map (psi k) with
      | [] => T.node lbl [T.leaf 0, T.leaf 0, T.leaf 0]
      | t0 :: ts => T.node lbl (T.leaf 0 :: T.leaf 0 :: psums t0 ts) := by
  have hc := (collapse_isLeast hξ.le).1
  obtain ⟨e, he⟩ := hc.2.1
  have hne0 : collapse ξ ≠ 0 := hc.2.2.1.1.ne'
  have hlog : ω ^ Ordinal.log ω (collapse ξ) = collapse ξ := by
    rw [he, log_opow one_lt_omega0]
  have hnot_r : ¬ collapse ξ - ω ^ Ordinal.log ω (collapse ξ) ≠ 0 := by
    rw [hlog, Ordinal.sub_self]; exact not_not.2 rfl
  have hex : ∃ ξ' < endpoint, collapse ξ' = collapse ξ := ⟨ξ, hξ, rfl⟩
  conv_lhs => rw [psi]
  dsimp only
  rw [dite_eq_right hne0, dite_eq_right hnot_r, dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have hξ_eq : Classical.choose hex = ξ := collapse_injective_on hspec.1.le hξ.le hspec.2
  let hq_ex := lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hspec.1)
  have hdiv : Classical.choose hex / weight = ξ / weight := congrArg (· / weight) hξ_eq
  have hq'_eq : Classical.choose hq_ex = q :=
    Nat.cast_injective ((Classical.choose_spec hq_ex).symm.trans (hdiv.trans hq_eq))
  have hcs_eq : ((canonDigits (Classical.choose hex)).attach.map fun ⟨c, _⟩ => psi k c) =
      (canonDigits ξ).map (psi k) := by
    calc ((canonDigits (Classical.choose hex)).attach.map fun ⟨c, _⟩ => psi k c)
        = (canonDigits (Classical.choose hex)).map (psi k) := by
            conv_rhs => rw [← List.attach_map_subtype_val (canonDigits (Classical.choose hex))]
            rw [List.map_map]; rfl
      _ = (canonDigits ξ).map (psi k) := by rw [hξ_eq]
  rw [hq'_eq, hcs_eq]

/-! ## 4. Direct structural reflection `psi_reflect` (no auxiliary tree valuation) -/

private theorem size_pos {L : Type} (t : T L) : 1 ≤ t.size := by
  cases t; simp [T.size]

private theorem size_le_sizeL {L : Type} {t : T L} {ts : List (T L)} (hm : t ∈ ts) :
    t.size ≤ T.sizeL ts := (forest_vertex_bounds ts).2 t hm

private theorem emb_refl {L : Type} : ∀ t : T L, T.Emb t t
  | .node a ts =>
      T.Emb.root a ts ts id Function.injective_id fun i => emb_refl (ts.get i)
termination_by t => t.size
decreasing_by
  have := size_le_sizeL (List.get_mem ts i)
  simp only [T.size]; omega

private theorem emb_trans {L : Type} {r s t : T L} (h₁ : T.Emb r s) (h₂ : T.Emb s t) :
    T.Emb r t := by
  induction h₂ generalizing r with
  | sub hm _ ih => exact T.Emb.sub hm (ih h₁)
  | root a ss ts f hf _ ih =>
    cases h₁ with
    | sub hm h1 =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact T.Emb.sub (List.getElem_mem (f ⟨i, hi⟩).isLt) (ih ⟨i, hi⟩ h1)
    | root _ rs _ g hg hsub1 =>
      exact T.Emb.root a rs ts (f ∘ g) (hf.comp hg) fun i => ih (g i) (hsub1 i)

/-- With all vertices relabelled by the sole element of `Unit`, its count is the tree size. -/
private theorem count_relabel_unit {L : Type} (t : T L) :
    cnt () (T.map (fun _ => ()) t) = t.size := by
  induction t using T.rec (motive_2 := fun ts =>
    cntL () (T.mapL (fun _ => ()) ts) = T.sizeL ts) with
  | node _ ts ih => simp [T.map, cnt, T.size, ih]
  | nil => rfl
  | cons t ts ht hts => simp [T.mapL, cntL, T.sizeL, ht, hts]

private theorem emb_size_le {L : Type} {s t : T L} (h : T.Emb s t) : s.size ≤ t.size := by
  simpa only [count_relabel_unit] using cnt_mono () (emb_map (fun _ => ()) h)

/-- **Chain Pigeonhole Lemma.** Any injective domination between two equal-length chains
yields pointwise domination. -/
private theorem chain_pigeonhole {α : Type*} {R : α → α → Prop}
    (hR_trans : ∀ {x y z}, R x y → R y z → R x z)
    {m : ℕ} {a b : Fin m → α}
    (ha : ∀ i j : Fin m, i ≤ j → R (a i) (a j))
    (hb : ∀ i j : Fin m, i ≤ j → R (b i) (b j))
    {f : Fin m → Fin m} (hf : Function.Injective f)
    (h : ∀ i, R (a i) (b (f i))) (i : Fin m) : R (a i) (b i) := by
  let S : Finset (Fin m) := Finset.univ.filter fun j => i ≤ j
  let U : Finset (Fin m) := Finset.univ.filter fun k => i < k
  have hUS : U ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun k hk => ?_, fun heq => ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2.le⟩
    · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩
      rw [← heq] at hiS
      exact lt_irrefl i (Finset.mem_filter.1 hiS).2
  have hnot : ¬ S.image f ⊆ U := by
    intro hsub
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective S hf] at h1
    exact (Finset.card_lt_card hUS).not_ge h1
  obtain ⟨y, hy_img, hy_notU⟩ := Finset.not_subset.1 hnot
  obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 hy_img
  have hij : i ≤ j := (Finset.mem_filter.1 hjS).2
  have hfji : f j ≤ i := not_lt.1 fun hlt => hy_notU (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
  exact hR_trans (ha i j hij) (hR_trans (h j) (hb (f j) i hfji))

private theorem fin2_cases (x : Fin 2) : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- **Binary-Node Cancellation Lemma.** For arbitrary trees `A, B', B`,
`node a [A, B'] ↪ node a [A, B]` implies `B' ↪ B`. -/
private theorem node_pair_cancel {L : Type} {a : L} {A B' B : T L}
    (h : T.Emb (T.node a [A, B']) (T.node a [A, B])) : T.Emb B' B := by
  cases h with
  | sub hm hsub =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hsz := emb_size_le hsub
      have hB' := size_pos B'
      simp [T.size, T.sizeL] at hsz; omega
    · exact emb_trans (T.Emb.sub (by simp) (emb_refl B')) hsub
  | root _ _ _ f hf hsub =>
    have h0 := hsub ⟨0, by simp⟩
    have h1 := hsub ⟨1, by simp⟩
    rcases fin2_cases (f ⟨1, by simp⟩) with hf1 | hf1
    · have hf0 : f ⟨0, by simp⟩ = ⟨1, by simp⟩ := by
        rcases fin2_cases (f ⟨0, by simp⟩) with h00 | h01
        · exact absurd (congrArg Fin.val (hf (h00.trans hf1.symm))) (by simp)
        · exact h01
      rw [hf1] at h1; rw [hf0] at h0
      exact emb_trans h1 h0
    · rw [hf1] at h1; exact h1

private theorem psums_mem_head {k : ℕ} (t0 : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    t0 ∈ psums t0 ts := by cases ts <;> simp [psums]

private theorem psums_chain {k : ℕ} (t0 : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < (psums t0 ts).length),
      T.Emb ((psums t0 ts)[i]'(Nat.lt_of_le_of_lt hij hj)) (psums t0 ts)[j] := by
  intro i j hij hj
  induction hij with
  | refl => exact emb_refl _
  | @step m him ih =>
    have hm : m < ts.length := by rw [psums_length] at hj; omega
    rw [psums_getElem_succ t0 ts m hm]
    exact emb_trans (ih (by rw [psums_length]; omega))
      (T.Emb.sub (by simp) (emb_refl _))

private theorem psums_elem_emb {k : ℕ} (t0 : T (Fin (k + 1))) (ts : List (T (Fin (k + 1))))
    (i : ℕ) (hi : i < ts.length) :
    T.Emb ts[i] ((psums t0 ts)[i + 1]'(by rw [psums_length]; omega)) := by
  rw [psums_getElem_succ t0 ts i hi]
  exact T.Emb.sub (by simp) (emb_refl _)

private theorem psums_eq_of_prefix {k : ℕ} {t0' t0 : T (Fin (k + 1))}
    {ts' ts : List (T (Fin (k + 1)))} (ht0 : t0' = t0) :
    ∀ (i : ℕ) (hi' : i < (psums t0' ts').length) (hi : i < (psums t0 ts).length),
      (∀ r (hr' : r < ts'.length) (hr : r < ts.length), r < i → ts'[r] = ts[r]) →
      (psums t0' ts')[i] = (psums t0 ts)[i]
  | 0, _, _, _ => by rw [psums_getElem_zero, psums_getElem_zero, ht0]
  | i + 1, hi', hi, hpre => by
    have h1 : i < ts'.length := by rw [psums_length] at hi'; omega
    have h2 : i < ts.length := by rw [psums_length] at hi; omega
    rw [psums_getElem_succ t0' ts' i h1, psums_getElem_succ t0 ts i h2,
      psums_eq_of_prefix ht0 i (by rw [psums_length]; omega) (by rw [psums_length]; omega)
        (fun r hr' hr hri => hpre r hr' hr (by omega)),
      hpre i h1 h2 (Nat.lt_succ_self i)]

private theorem principal_emb_psums {k : ℕ} {a : Fin (k + 1)} {cs : List (T (Fin (k + 1)))}
    (hpr : a ≠ 0 ∨ 3 ≤ cs.length) (t0 : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    ∀ (i : ℕ) (hi : i < (psums t0 ts).length),
      T.Emb (T.node a cs) (psums t0 ts)[i] →
      T.Emb (T.node a cs) t0 ∨ ∃ r, ∃ (hr : r < ts.length), T.Emb (T.node a cs) ts[r]
  | 0, _, h => Or.inl (by rwa [psums_getElem_zero] at h)
  | i + 1, hi, h => by
    have hi' : i < ts.length := by rw [psums_length] at hi; omega
    rw [psums_getElem_succ t0 ts i hi'] at h
    cases h with
    | sub hm hsub =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact principal_emb_psums hpr t0 ts i (by rw [psums_length]; omega) hsub
      · exact Or.inr ⟨i, hi', hsub⟩
    | root _ _ _ f hf _ =>
      rcases hpr with ha0 | hlen
      · exact absurd rfl ha0
      · have hle : cs.length ≤ 2 := by
          simpa using Fintype.card_le_of_injective f hf
        omega

private theorem lf_emb_psi (k : ℕ) (α : Ordinal.{0}) : T.Emb (T.leaf 0) (psi k α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    conv_rhs => rw [psi]
    dsimp only
    by_cases h0 : α = 0
    · simp only [dite_eq_left h0]; exact emb_refl _
    · simp only [dite_eq_right h0]
      by_cases hr : α - ω ^ Ordinal.log ω α ≠ 0
      · simp only [dite_eq_left hr]
        have hp_lt : ω ^ Ordinal.log ω α < α :=
          (lt_add_of_pos_right _ (pos_iff_ne_zero.2 hr)).trans_eq
            (Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0))
        exact T.Emb.sub (by simp) (ih _ hp_lt)
      · simp only [dite_eq_right hr]
        by_cases hex : ∃ ξ < endpoint, collapse ξ = α
        · simp only [dite_eq_left hex]
          generalize ((canonDigits (Classical.choose hex)).attach.map fun ⟨c, _⟩ => psi k c) = cs
          cases cs <;> exact T.Emb.sub (by simp) (emb_refl _)
        · simp only [dite_eq_right hex]; exact emb_refl _

private theorem level_index_le_of_lt_level {k q : ℕ} {ξ : Ordinal.{0}}
    (hξ : ξ < endpoint) (hq_eq : ξ / weight = q)
    (hlt : collapse ξ < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0}))) : q ≤ k := by
  by_contra! hgt
  have hle_ep : weight * ((k + 1 : ℕ) : Ordinal.{0}) ≤ endpoint :=
    mul_le_mul_right (natCast_lt_omega0 _).le _
  have harg_le : weight * ((k + 1 : ℕ) : Ordinal.{0}) ≤ ξ := by
    have hdiv := div_add_mod ξ weight
    calc weight * ((k + 1 : ℕ) : Ordinal.{0})
        ≤ weight * (q : Ordinal.{0}) := mul_le_mul_right (by exact_mod_cast hgt) weight
      _ = weight * (ξ / weight) := by rw [hq_eq]
      _ ≤ weight * (ξ / weight) + ξ % weight := le_self_add
      _ = ξ := hdiv
  rcases harg_le.eq_or_lt with rfl | harg_lt
  · exact lt_irrefl _ hlt
  · have hge_big : big ≤ ξ :=
      (big_le_weight_mul_succ k).trans harg_lt.le
    have hξ_eps : ω ^ collapse ξ = collapse ξ :=
      high_candidate_epsilon hge_big (collapse_isLeast hξ.le).1
    have hcol_lt : collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) < collapse ξ := by
      refine (collapse_lt_iff harg_lt hξ.le).2 ((affordable_epsilon hle_ep hξ_eps).2 fun j => ?_)
      have hz0 : dig big j (weight * ((k + 1 : ℕ) : Ordinal.{0})) = 0 := by
        simpa only [add_zero, dig_zero_arg] using dig_W_mul_add (Ω := big) j (k + 1) 0
      rw [hz0]; exact eps_pos hξ_eps
    exact lt_irrefl _ (hlt.trans hcol_lt)

/-- **Direct structural reflection.** `psi k β ↪ psi k α` implies `β ≤ α` on `[0, Θ_{k+1})`,
proved directly by strong induction on `(psi k β).size + (psi k α).size` via Chain Pigeonhole
and Binary-Node Cancellation. -/
private theorem psi_le_of_emb (k : ℕ) : ∀ (N : ℕ) {α β : Ordinal.{0}},
    (psi k β).size + (psi k α).size ≤ N →
    α < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) →
    β < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) →
    T.Emb (psi k β) (psi k α) → β ≤ α
  | N, α, β, hN, hα_lt, hβ_lt, hemb => by
    have hα_top : α < limitOrdinal := hα_lt.trans (collapse_level_lt_top (k + 1))
    have hβ_top : β < limitOrdinal := hβ_lt.trans (collapse_level_lt_top (k + 1))
    have hsz_le : (psi k β).size ≤ (psi k α).size := emb_size_le hemb
    -- Helper: proper subtree of `psi k β` embedding into `psi k α` yields strict `< α`.
    have strict_of_sub : ∀ {γ : Ordinal.{0}}, γ < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) →
        (psi k γ).size < (psi k β).size → T.Emb (psi k γ) (psi k α) → γ < α := by
      intro γ hγ hsz hge
      have hle := psi_le_of_emb k (N - 1) (by omega) hα_lt hγ hge
      rcases hle.lt_or_eq with hlt | rfl
      · exact hlt
      · omega
    by_cases hβ0 : β = 0
    · rw [hβ0]; exact bot_le
    by_cases hα0 : α = 0
    · exfalso
      subst hα0; rw [psi_zero] at hsz_le
      by_cases hβr : β - ω ^ Ordinal.log ω β ≠ 0
      · rw [psi_sum k hβ0 hβr] at hsz_le
        have h1 := size_pos (psi k (ω ^ Ordinal.log ω β))
        have h2 := size_pos (psi k (β - ω ^ Ordinal.log ω β))
        simp [T.size, T.sizeL] at hsz_le; omega
      · push Not at hβr
        have hp_eq : ω ^ Ordinal.log ω β = β := by
          have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hβ0)
          rwa [hβr, add_zero] at h
        obtain ⟨ζ, hζ, rfl⟩ := principal_preimage hβ_top ⟨Ordinal.log ω β, hp_eq.symm⟩
        obtain ⟨q', r', hr', hζ_eq⟩ := exists_decomp goodOmega_omegaOne hζ
        have hq'_eq : ζ / weight = q' := by
          rw [hζ_eq, mul_add_div _ (W_ne_zero goodOmega_omegaOne), div_eq_zero_of_lt hr', add_zero]
        rw [psi_collapse k hζ hq'_eq] at hsz_le; dsimp only at hsz_le
        cases hmap0 : (canonDigits ζ).map (psi k) with
        | nil => rw [hmap0] at hsz_le; simp [T.size, T.sizeL] at hsz_le
        | cons t0 ts => rw [hmap0] at hsz_le; simp [T.size, T.sizeL] at hsz_le
    -- Now both `α ≠ 0` and `β ≠ 0`. Split on Cantor sum vs principal for each.
    by_cases hβr : β - ω ^ Ordinal.log ω β ≠ 0
    · -- `β = pβ + rβ` is a Cantor sum.
      set pβ := ω ^ Ordinal.log ω β
      set rβ := β - pβ
      have hβ_eq : pβ + rβ = β := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hβ0)
      have hpβ_lt : pβ < β := (lt_add_of_pos_right pβ (pos_iff_ne_zero.2 hβr)).trans_eq hβ_eq
      have hrβ_lt : rβ < β := Ordinal.sub_omega0_opow_log_lt hβ0
      have hψβ : psi k β = T.node 0 [psi k pβ, psi k rβ] := psi_sum k hβ0 hβr
      have hsz_pβ : (psi k pβ).size < (psi k β).size := by
        rw [hψβ]; have := size_pos (psi k rβ); simp [T.size, T.sizeL]; omega
      have hsz_rβ : (psi k rβ).size < (psi k β).size := by
        rw [hψβ]; have := size_pos (psi k pβ); simp [T.size, T.sizeL]; omega
      by_cases hαr : α - ω ^ Ordinal.log ω α ≠ 0
      · -- Both `β` and `α` are Cantor sums.
        set pα := ω ^ Ordinal.log ω α
        set rα := α - pα
        have hα_eq : pα + rα = α := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hα0)
        have hpα_lt : pα < α := (lt_add_of_pos_right pα (pos_iff_ne_zero.2 hαr)).trans_eq hα_eq
        have hrα_lt : rα < α := Ordinal.sub_omega0_opow_log_lt hα0
        have hψα : psi k α = T.node 0 [psi k pα, psi k rα] := psi_sum k hα0 hαr
        have hsz_pα : (psi k pα).size < (psi k α).size := by
          rw [hψα]; have := size_pos (psi k rα); simp [T.size, T.sizeL]; omega
        have hsz_rα : (psi k rα).size < (psi k α).size := by
          rw [hψα]; have := size_pos (psi k pα); simp [T.size, T.sizeL]; omega
        rw [hψβ, hψα] at hemb
        cases hemb with
        | sub hm hsub =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact (psi_le_of_emb k (N - 1) (by omega) (hpα_lt.trans hα_lt) hβ_lt (hψβ ▸ hsub)).trans hpα_lt.le
          · exact (psi_le_of_emb k (N - 1) (by omega) (hrα_lt.trans hα_lt) hβ_lt (hψβ ▸ hsub)).trans hrα_lt.le
        | root _ _ _ f hf hsub =>
          have h0 := hsub ⟨0, by simp⟩
          have h1 := hsub ⟨1, by simp⟩
          rcases fin2_cases (f ⟨0, by simp⟩) with hf0 | hf0
          · have hf1 : f ⟨1, by simp⟩ = ⟨1, by simp⟩ := by
              rcases fin2_cases (f ⟨1, by simp⟩) with h10 | h11
              · exact absurd (congrArg Fin.val (hf (hf0.trans h10.symm))) (by simp)
              · exact h11
            rw [hf0] at h0; rw [hf1] at h1
            have hp_le : pβ ≤ pα :=
              psi_le_of_emb k (N - 1) (by omega) (hpα_lt.trans hα_lt) (hpβ_lt.trans hβ_lt) h0
            have hr_le : rβ ≤ rα :=
              psi_le_of_emb k (N - 1) (by omega) (hrα_lt.trans hα_lt) (hrβ_lt.trans hβ_lt) h1
            rcases hp_le.lt_or_eq with hp_lt | hp_eq
            · have hlog_lt : Ordinal.log ω β < Ordinal.log ω α :=
                (opow_lt_opow_iff_right one_lt_omega0).1 hp_lt
              have hβ_le_pα : β < pα :=
                (lt_opow_succ_log_self one_lt_omega0 β).trans_le
                  ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hlog_lt))
              exact (hβ_le_pα.trans hpα_lt).le
            · rw [← hβ_eq, ← hα_eq, hp_eq]
              exact add_le_add_right hr_le pα
          · have hf1 : f ⟨1, by simp⟩ = ⟨0, by simp⟩ := by
              rcases fin2_cases (f ⟨1, by simp⟩) with h10 | h11
              · exact h10
              · exact absurd (congrArg Fin.val (hf (hf0.trans h11.symm))) (by simp)
            rw [hf0] at h0; rw [hf1] at h1
            have hp_le_r : pβ ≤ rα :=
              psi_le_of_emb k (N - 1) (by omega) (hrα_lt.trans hα_lt) (hpβ_lt.trans hβ_lt) h0
            have hr_le_p : rβ ≤ pα :=
              psi_le_of_emb k (N - 1) (by omega) (hpα_lt.trans hα_lt) (hrβ_lt.trans hβ_lt) h1
            have hlog_le : Ordinal.log ω β ≤ Ordinal.log ω α := by
              have h1' : pβ < ω ^ (Ordinal.log ω α + 1) :=
                (hp_le_r.trans_lt hrα_lt).trans (lt_opow_succ_log_self one_lt_omega0 α)
              exact Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 h1')
            rcases hlog_le.lt_or_eq with hlog_lt | hlog_eq
            · have hβ_lt_pα : β < pα :=
                (lt_opow_succ_log_self one_lt_omega0 β).trans_le
                  ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hlog_lt))
              exact (hβ_lt_pα.trans hpα_lt).le
            · have hp_eq : pβ = pα := by dsimp only [pβ, pα]; rw [hlog_eq]
              rw [← hβ_eq, ← hα_eq, hp_eq]
              exact add_le_add_right (hr_le_p.trans (hp_eq ▸ hp_le_r)) pα
      · -- `β` is a Cantor sum, `α` is additively principal: 4-line proper-subtree argument!
        push Not at hαr
        have hα_pr : ω ^ Ordinal.log ω α = α := by
          have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hα0)
          rwa [hαr, add_zero] at h
        have hp_lt_α : pβ < α := strict_of_sub (hpβ_lt.trans hβ_lt) hsz_pβ
          (emb_trans (by rw [hψβ]; exact T.Emb.sub (by simp) (emb_refl _)) hemb)
        have hr_lt_α : rβ < α := strict_of_sub (hrβ_lt.trans hβ_lt) hsz_rβ
          (emb_trans (by rw [hψβ]; exact T.Emb.sub (by simp) (emb_refl _)) hemb)
        rw [← hβ_eq]
        rw [← hα_pr] at hp_lt_α hr_lt_α ⊢
        exact (isPrincipal_add_omega0_opow (Ordinal.log ω α) hp_lt_α hr_lt_α).le
    · -- `β` is additively principal: `β = ϑ(ζ)`.
      push Not at hβr
      have hβ_pr : ω ^ Ordinal.log ω β = β := by
        have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hβ0)
        rwa [hβr, add_zero] at h
      obtain ⟨ζ, hζ, hcol_ζ⟩ := principal_preimage hβ_top ⟨Ordinal.log ω β, hβ_pr.symm⟩
      obtain ⟨q', r', hr', hζ_eq⟩ := exists_decomp goodOmega_omegaOne hζ
      have hq'_eq : ζ / weight = q' := by
        rw [hζ_eq, mul_add_div _ (W_ne_zero goodOmega_omegaOne), div_eq_zero_of_lt hr', add_zero]
      have hq'_le : q' ≤ k := level_index_le_of_lt_level hζ hq'_eq (hcol_ζ ▸ hβ_lt)
      have hcan'_ne : (canonDigits ζ).map (psi k) ≠ [] :=
        fun h => canonDigits_nonempty ζ (List.map_eq_nil_iff.1 h)
      obtain ⟨t0', ts', hmap'⟩ := List.exists_cons_of_ne_nil hcan'_ne
      have hψβ : psi k β = T.node ⟨q', Nat.lt_succ_of_le hq'_le⟩ (T.leaf 0 :: T.leaf 0 :: psums t0' ts') := by
        rw [← hcol_ζ, psi_collapse k hζ hq'_eq]; simp [hq'_le, hmap']
      have hβ_shape : (⟨q', Nat.lt_succ_of_le hq'_le⟩ : Fin (k + 1)) ≠ 0 ∨
          3 ≤ (T.leaf 0 :: T.leaf 0 :: psums t0' ts').length :=
        Or.inr (by simp [psums_length])
      by_cases hαr : α - ω ^ Ordinal.log ω α ≠ 0
      · -- `β` is principal, `α = pα + rα` is a Cantor sum: `root` is impossible!
        set pα := ω ^ Ordinal.log ω α
        set rα := α - pα
        have hα_eq : pα + rα = α := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hα0)
        have hpα_lt : pα < α := (lt_add_of_pos_right pα (pos_iff_ne_zero.2 hαr)).trans_eq hα_eq
        have hrα_lt : rα < α := Ordinal.sub_omega0_opow_log_lt hα0
        have hψα : psi k α = T.node 0 [psi k pα, psi k rα] := psi_sum k hα0 hαr
        have hsz_pα : (psi k pα).size < (psi k α).size := by
          rw [hψα]; have := size_pos (psi k rα); simp only [T.size, T.sizeL]; omega
        have hsz_rα : (psi k rα).size < (psi k α).size := by
          rw [hψα]; have := size_pos (psi k pα); simp only [T.size, T.sizeL]; omega
        rw [hψβ, hψα] at hemb
        cases hemb with
        | sub hm hsub =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact (psi_le_of_emb k (N - 1) (by omega) (hpα_lt.trans hα_lt) hβ_lt (hψβ ▸ hsub)).trans hpα_lt.le
          · exact (psi_le_of_emb k (N - 1) (by omega) (hrα_lt.trans hα_lt) hβ_lt (hψβ ▸ hsub)).trans hrα_lt.le
        | root _ _ _ f hf _ =>
          have hle : (T.leaf 0 :: T.leaf 0 :: psums t0' ts').length ≤ 2 := by
            simpa using Fintype.card_le_of_injective f hf
          simp [psums_length] at hle
      · -- Both `β = ϑ(ζ)` and `α = ϑ(ξ)` are additively principal!
        push Not at hαr
        have hα_pr : ω ^ Ordinal.log ω α = α := by
          have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hα0)
          rwa [hαr, add_zero] at h
        obtain ⟨ξ, hξ, hcol_ξ⟩ := principal_preimage hα_top ⟨Ordinal.log ω α, hα_pr.symm⟩
        obtain ⟨q, r, hr, hξ_eq⟩ := exists_decomp goodOmega_omegaOne hξ
        have hq_eq : ξ / weight = q := by
          rw [hξ_eq, mul_add_div _ (W_ne_zero goodOmega_omegaOne), div_eq_zero_of_lt hr, add_zero]
        have hq_le : q ≤ k := level_index_le_of_lt_level hξ hq_eq (hcol_ξ ▸ hα_lt)
        have hcan_ne : (canonDigits ξ).map (psi k) ≠ [] :=
          fun h => canonDigits_nonempty ξ (List.map_eq_nil_iff.1 h)
        obtain ⟨t0, ts, hmap⟩ := List.exists_cons_of_ne_nil hcan_ne
        have hψα : psi k α = T.node ⟨q, Nat.lt_succ_of_le hq_le⟩ (T.leaf 0 :: T.leaf 0 :: psums t0 ts) := by
          rw [← hcol_ξ, psi_collapse k hξ hq_eq]; simp [hq_le, hmap]
        have hemb' : T.Emb (T.node ⟨q', Nat.lt_succ_of_le hq'_le⟩ (T.leaf 0 :: T.leaf 0 :: psums t0' ts'))
            (T.node ⟨q, Nat.lt_succ_of_le hq_le⟩ (T.leaf 0 :: T.leaf 0 :: psums t0 ts)) :=
          hψβ ▸ hψα ▸ hemb
        cases hemb' with
        | sub hm hsub =>
          simp only [List.mem_cons] at hm
          rcases hm with rfl | rfl | hm_ps
          · have hsz := emb_size_le hsub
            simp [T.size, T.sizeL] at hsz
          · have hsz := emb_size_le hsub
            simp [T.size, T.sizeL] at hsz
          · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm_ps
            have hmem_can : ∃ c ∈ canonDigits ξ, T.Emb (psi k β) (psi k c) := by
              rcases principal_emb_psums hβ_shape t0 ts idx hidx hsub with h0 | ⟨r_i, hr_i, hr_emb⟩
              · have h0_mem : t0 ∈ (canonDigits ξ).map (psi k) := by rw [hmap]; simp
                obtain ⟨c, hc, hct⟩ := List.mem_map.1 h0_mem
                exact ⟨c, hc, by rw [hct, hψβ]; exact h0⟩
              · have hr_mem : ts[r_i] ∈ (canonDigits ξ).map (psi k) := by
                  rw [hmap]; exact List.mem_cons_of_mem _ (List.getElem_mem hr_i)
                obtain ⟨c, hc, hct⟩ := List.mem_map.1 hr_mem
                exact ⟨c, hc, by rw [hct, hψβ]; exact hr_emb⟩
            obtain ⟨c, hc, hce⟩ := hmem_can
            have hc_lt_α : c < α := hcol_ξ ▸ canonDigits_lt_collapse hξ hc
            have hsz_c : (psi k c).size < (psi k α).size := by
              have h_sub_child : ∃ ch ∈ (T.leaf 0 :: T.leaf 0 :: psums t0 ts), (psi k c).size ≤ ch.size := by
                have hc_in : psi k c ∈ t0 :: ts := hmap ▸ List.mem_map_of_mem hc
                rcases List.mem_cons.1 hc_in with hct0 | hcts
                · exact ⟨t0, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (psums_mem_head t0 ts)), by rw [hct0]⟩
                · obtain ⟨ri, hri, hreq⟩ := List.getElem_of_mem hcts
                  refine ⟨(psums t0 ts)[ri + 1]'(by rw [psums_length]; omega),
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _)),
                    emb_size_le (hreq ▸ psums_elem_emb t0 ts ri hri)⟩
              obtain ⟨ch, hch, hch_le⟩ := h_sub_child
              rw [hψα]; have := size_le_sizeL hch; simp only [T.size]; omega
            exact (psi_le_of_emb k (N - 1) (by omega) (hc_lt_α.trans hα_lt) hβ_lt hce).trans hc_lt_α.le
        | root _ _ _ f hf hsub =>
          -- Root labels already unified `q = q'`!
          -- First: every digit `c` of `ζ` has `c < α` (proper subtree of `psi k β` + `strict_of_sub`).
          have hdig_lt_α : ∀ j : ℕ, dig big j ζ < α := by
            intro j
            by_cases hj : j ≤ polyDeg ζ
            · have hmem : dig big j ζ ∈ canonDigits ζ := by
                refine List.mem_ofFn.2 ⟨⟨polyDeg ζ - j, by omega⟩, ?_⟩
                simp [show polyDeg ζ - (polyDeg ζ - j) = j by omega]
              have hψc_in : psi k (dig big j ζ) ∈ t0' :: ts' := hmap' ▸ List.mem_map_of_mem hmem
              have hψc_sub : ∃ ch ∈ (T.leaf 0 :: T.leaf 0 :: psums t0' ts'),
                  T.Emb (psi k (dig big j ζ)) ch := by
                rcases List.mem_cons.1 hψc_in with hct0 | hcts
                · exact ⟨t0', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (psums_mem_head t0' ts')),
                    by rw [hct0]; exact emb_refl _⟩
                · obtain ⟨ri, hri, hreq⟩ := List.getElem_of_mem hcts
                  exact ⟨(psums t0' ts')[ri + 1]'(by rw [psums_length]; omega),
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _)),
                    hreq ▸ psums_elem_emb t0' ts' ri hri⟩
              obtain ⟨ch, hch, hce⟩ := hψc_sub
              have hsz_c : (psi k (dig big j ζ)).size < (psi k β).size := by
                rw [hψβ]; have := (emb_size_le hce).trans (size_le_sizeL hch); simp only [T.size]; omega
              exact strict_of_sub ((hcol_ζ ▸ canonDigits_lt_collapse hζ hmem).trans hβ_lt) hsz_c
                (emb_trans (by rw [hψβ]; exact T.Emb.sub hch hce) hemb)
            · have hd0 : dig big j ζ = 0 := by
                rw [← dig_mod_weight]
                exact dig_eq_zero_of_lt goodOmega_omegaOne
                  ((polyDeg_spec ζ).trans_le (pow_le_pow' goodOmega_omegaOne (by omega)))
              rw [hd0]; exact pos_iff_ne_zero.2 hα0
          -- Helper: `ζ < ξ → β ≤ α` via `collapse_lt_iff` and `hdig_lt_α`.
          have lt_of_arg_lt : ζ < ξ → β ≤ α := fun hζξ => by
            rw [← hcol_ζ, ← hcol_ξ]
            refine ((collapse_lt_iff hζξ hξ.le).2 ?_).le
            by_cases hbig_ξ : big ≤ ξ
            · have hα_eps : ω ^ collapse ξ = collapse ξ :=
                high_candidate_epsilon hbig_ξ (collapse_isLeast hξ.le).1
              exact (affordable_epsilon hζ.le hα_eps).2 fun j => hcol_ξ.symm ▸ hdig_lt_α j
            · push Not at hbig_ξ
              have hζ_big : ζ < big := hζξ.trans hbig_ξ
              rw [affordable_small hζ_big]
              have hd0 : dig big 0 ζ = ζ := by rw [dig_zero, mod_eq_of_lt hζ_big]
              exact hd0 ▸ hcol_ξ.symm ▸ hdig_lt_α 0
          -- Compare lengths: `polyDeg ζ ≤ polyDeg ξ`.
          have hlen' : ts'.length = polyDeg ζ := by
            have := congrArg List.length hmap'; simp [canonDigits_length] at this; omega
          have hlen : ts.length = polyDeg ξ := by
            have := congrArg List.length hmap; simp [canonDigits_length] at this; omega
          have hdeg_le : polyDeg ζ ≤ polyDeg ξ := by
            have hcard := Fintype.card_le_of_injective f hf
            simp only [Fintype.card_fin, List.length_cons, psums_length, hlen', hlen] at hcard
            omega
          rcases hdeg_le.lt_or_eq with hdeg_lt | hdeg_eq
          · -- `polyDeg ζ < polyDeg ξ`, so `ζ % weight < ξ % weight`, hence `ζ < ξ`!
            have hmod_lt : ζ % weight < ξ % weight :=
              (polyDeg_spec ζ).trans_le ((pow_le_pow' goodOmega_omegaOne hdeg_lt).trans
                (polyDeg_pos_le (by omega)))
            have hζξ : ζ < ξ := by
              rw [← div_add_mod ζ weight, ← div_add_mod ξ weight, hq'_eq, hq_eq]
              exact (add_lt_add_iff_left _).2 hmod_lt
            exact lt_of_arg_lt hζξ
          · -- `polyDeg ζ = polyDeg ξ`: apply Chain Pigeonhole to the `(d + 3)`-element chains!
            let L' := T.leaf 0 :: T.leaf 0 :: psums t0' ts'
            let L := T.leaf 0 :: T.leaf 0 :: psums t0 ts
            have hL_len : L'.length = L.length := by
              simp [L', L, psums_length, hlen', hlen, hdeg_eq]
            have hchain : ∀ (a0 : T (Fin (k + 1))) (as : List (T (Fin (k + 1))))
                (hlf : T.Emb (T.leaf 0) a0) (i j : Fin (T.leaf 0 :: T.leaf 0 :: psums a0 as).length),
                i ≤ j → T.Emb ((T.leaf 0 :: T.leaf 0 :: psums a0 as).get i)
                  ((T.leaf 0 :: T.leaf 0 :: psums a0 as).get j) := by
              intro a0 as hlf i j hij
              rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
              change i ≤ j at hij
              simp only [List.get_eq_getElem]
              match i, j with
              | 0, 0 => exact emb_refl _
              | 0, 1 => exact emb_refl _
              | 1, 1 => exact emb_refl _
              | 0, j + 2 =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                have h0 := psums_chain a0 as (Nat.zero_le j) (by simp at hj; omega)
                rw [psums_getElem_zero] at h0
                exact emb_trans hlf h0
              | 1, j + 2 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                have h0 := psums_chain a0 as (Nat.zero_le j) (by simp at hj; omega)
                rw [psums_getElem_zero] at h0
                exact emb_trans hlf h0
              | i + 2, j + 2 =>
                simp only [List.getElem_cons_succ]
                exact psums_chain a0 as (by omega) (by simp at hj; omega)
            have hlf0' : T.Emb (T.leaf 0) t0' := by
              have h0_mem : t0' ∈ (canonDigits ζ).map (psi k) := by rw [hmap']; simp
              obtain ⟨c, _, rfl⟩ := List.mem_map.1 h0_mem; exact lf_emb_psi k c
            have hlf0 : T.Emb (T.leaf 0) t0 := by
              have h0_mem : t0 ∈ (canonDigits ξ).map (psi k) := by rw [hmap]; simp
              obtain ⟨c, _, rfl⟩ := List.mem_map.1 h0_mem; exact lf_emb_psi k c
            have hps_emb : ∀ i (hi' : i < (psums t0' ts').length) (hi : i < (psums t0 ts).length),
                T.Emb (psums t0' ts')[i] (psums t0 ts)[i] := by
              intro i hi' hi
              let g : Fin L'.length → Fin L'.length := fun x => Fin.cast hL_len.symm (f x)
              have hg_inj : Function.Injective g := (Fin.cast_injective _).comp hf
              have hpt := chain_pigeonhole (R := T.Emb)
                (a := fun x => L'.get x)
                (b := fun x => L.get (Fin.cast hL_len x)) emb_trans
                (hchain t0' ts' hlf0')
                (fun x y hxy => hchain t0 ts hlf0 (Fin.cast hL_len x) (Fin.cast hL_len y) hxy)
                hg_inj
                (fun x => by
                  have hx := hsub x
                  simpa only [g, Fin.cast_cast, Fin.cast_eq_self] using hx)
                ⟨i + 2, by simp [L']; omega⟩
              simpa [L', L] using hpt
            -- Check if all canonical digits agree!
            by_cases hall : ∀ i : ℕ, i ≤ polyDeg ζ → dig big (polyDeg ζ - i) ζ = dig big (polyDeg ξ - i) ξ
            · have hdig_all : ∀ j ≤ polyDeg ζ, dig big j (ζ % weight) = dig big j (ξ % weight) := by
                intro j hj
                rw [dig_mod_weight, dig_mod_weight]
                have := hall (polyDeg ζ - j) (by omega)
                rwa [show polyDeg ζ - (polyDeg ζ - j) = j by omega,
                  show polyDeg ξ - (polyDeg ζ - j) = j by omega] at this
              have hmod_eq : ζ % weight = ξ % weight :=
                mod_eq_of_dig_eq (polyDeg ζ) (polyDeg_spec ζ) (hdeg_eq ▸ polyDeg_spec ξ) hdig_all
              have hζξ : ζ = ξ := by
                rw [← div_add_mod ζ weight, ← div_add_mod ξ weight, hq'_eq, hq_eq, hmod_eq]
              rw [← hcol_ζ, ← hcol_ξ, hζξ]
            · push Not at hall
              let i₀ := Nat.find hall
              have hi₀_le : i₀ ≤ polyDeg ζ := (Nat.find_spec hall).1
              have hi₀_ne : dig big (polyDeg ζ - i₀) ζ ≠ dig big (polyDeg ξ - i₀) ξ := (Nat.find_spec hall).2
              have hi₀_pre : ∀ r < i₀, dig big (polyDeg ζ - r) ζ = dig big (polyDeg ξ - r) ξ := fun r hr => by
                by_contra hne
                exact Nat.find_min hall hr ⟨by omega, hne⟩
              -- Extract `psi k (dig ζ) ↪ psi k (dig ξ)` at `i₀` via `node_pair_cancel`!
              have hget_map' : ∀ r (hr : r ≤ polyDeg ζ),
                  (t0' :: ts')[r]'(by simp [hlen']; omega) = psi k (dig big (polyDeg ζ - r) ζ) := by
                intro r hr
                have h1 : (t0' :: ts')[r]'(by simp [hlen']; omega) =
                    ((canonDigits ζ).map (psi k))[r]'(by simp [canonDigits_length]; omega) := by
                  simp [hmap']
                rw [h1, List.getElem_map]
                simp only [canonDigits, List.getElem_ofFn]
              have hget_map : ∀ r (hr : r ≤ polyDeg ξ),
                  (t0 :: ts)[r]'(by simp [hlen]; omega) = psi k (dig big (polyDeg ξ - r) ξ) := by
                intro r hr
                have h1 : (t0 :: ts)[r]'(by simp [hlen]; omega) =
                    ((canonDigits ξ).map (psi k))[r]'(by simp [canonDigits_length]; omega) := by
                  simp [hmap]
                rw [h1, List.getElem_map]
                simp only [canonDigits, List.getElem_ofFn]
              have hψ_emb : T.Emb (psi k (dig big (polyDeg ζ - i₀) ζ))
                  (psi k (dig big (polyDeg ξ - i₀) ξ)) := by
                cases hi₀_eq : i₀ with
                | zero =>
                  have h0 := hps_emb 0 (by rw [psums_length]; omega) (by rw [psums_length]; omega)
                  rw [psums_getElem_zero, psums_getElem_zero] at h0
                  have ht0' := hget_map' 0 (Nat.zero_le _)
                  have ht0 := hget_map 0 (Nat.zero_le _)
                  simp only [List.getElem_cons_zero] at ht0' ht0
                  simpa only [hi₀_eq, ht0', ht0] using h0
                | succ m =>
                  have hm' : m < ts'.length := by omega
                  have hm : m < ts.length := by omega
                  have hstep := hps_emb (m + 1) (by rw [psums_length]; omega) (by rw [psums_length]; omega)
                  rw [psums_getElem_succ t0' ts' m hm', psums_getElem_succ t0 ts m hm] at hstep
                  have ht0_eq : t0' = t0 := by
                    have h1 := hget_map' 0 (Nat.zero_le _)
                    have h2 := hget_map 0 (Nat.zero_le _)
                    simp only [List.getElem_cons_zero] at h1 h2
                    rw [h1, h2, hi₀_pre 0 (by omega)]
                  have hpre_eq : (psums t0' ts')[m]'(by rw [psums_length]; omega) =
                      (psums t0 ts)[m]'(by rw [psums_length]; omega) :=
                    psums_eq_of_prefix ht0_eq m (by rw [psums_length]; omega) (by rw [psums_length]; omega)
                      fun r hr' hr hrm => by
                        have h1 := hget_map' (r + 1) (by omega)
                        have h2 := hget_map (r + 1) (by omega)
                        simp only [List.getElem_cons_succ] at h1 h2
                        rw [h1, h2, hi₀_pre (r + 1) (by omega)]
                  rw [hpre_eq] at hstep
                  have hcan := node_pair_cancel hstep
                  have h1 := hget_map' (m + 1) (by omega)
                  have h2 := hget_map (m + 1) (by omega)
                  simp only [List.getElem_cons_succ] at h1 h2
                  simpa only [hi₀_eq, h1, h2] using hcan
              have hd_lt_β : dig big (polyDeg ζ - i₀) ζ < β :=
                hcol_ζ ▸ canonDigits_lt_collapse hζ (List.mem_ofFn.2 ⟨⟨i₀, by omega⟩, rfl⟩)
              have hd_lt_α : dig big (polyDeg ξ - i₀) ξ < α :=
                hcol_ξ ▸ canonDigits_lt_collapse hξ (List.mem_ofFn.2 ⟨⟨i₀, by omega⟩, rfl⟩)
              have hsz_in : ∀ (a0 : T (Fin (k + 1))) (as : List (T (Fin (k + 1))))
                  (lbl : Fin (k + 1)) (u : T (Fin (k + 1))),
                  u ∈ a0 :: as → u.size < (T.node lbl (T.leaf 0 :: T.leaf 0 :: psums a0 as)).size := by
                intro a0 as lbl u hu
                rcases List.mem_cons.1 hu with heq | hus
                · have hle := size_le_sizeL (t := a0) (ts := T.leaf 0 :: T.leaf 0 :: psums a0 as)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (psums_mem_head a0 as)))
                  rw [heq]; simp only [T.size]; omega
                · obtain ⟨ri, hri, rfl⟩ := List.getElem_of_mem hus
                  have hle := (emb_size_le (psums_elem_emb a0 as ri hri)).trans
                    (size_le_sizeL (ts := T.leaf 0 :: T.leaf 0 :: psums a0 as)
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _))))
                  simp only [T.size]; omega
              have hsz_d' : (psi k (dig big (polyDeg ζ - i₀) ζ)).size < (psi k β).size := by
                rw [hψβ]
                exact hsz_in t0' ts' _ _ (by rw [← hget_map' i₀ hi₀_le]; exact List.getElem_mem _)
              have hsz_d : (psi k (dig big (polyDeg ξ - i₀) ξ)).size < (psi k α).size := by
                rw [hψα]
                exact hsz_in t0 ts _ _ (by rw [← hget_map i₀ (by omega)]; exact List.getElem_mem _)
              have hd_le := psi_le_of_emb k (N - 1) (by omega) (hd_lt_α.trans hα_lt) (hd_lt_β.trans hβ_lt) hψ_emb
              have hd_lt : dig big (polyDeg ζ - i₀) ζ < dig big (polyDeg ξ - i₀) ξ :=
                lt_of_le_of_ne hd_le hi₀_ne
              have hmod_lt : ζ % weight < ξ % weight := by
                refine mod_lt_of_top_diff (polyDeg ζ) (polyDeg_spec ζ) (hdeg_eq ▸ polyDeg_spec ξ)
                  (j := polyDeg ζ - i₀) (by omega) (fun m hm1 hm2 => ?_) ?_
                · rw [dig_mod_weight, dig_mod_weight]
                  have := hi₀_pre (polyDeg ζ - m) (by omega)
                  rwa [show polyDeg ζ - (polyDeg ζ - m) = m by omega,
                    show polyDeg ξ - (polyDeg ζ - m) = m by omega] at this
                · rw [dig_mod_weight, dig_mod_weight]
                  simpa only [hdeg_eq] using hd_lt
              have hζξ : ζ < ξ := by
                rw [← div_add_mod ζ weight, ← div_add_mod ξ weight, hq'_eq, hq_eq]
                exact (add_lt_add_iff_left _).2 hmod_lt
              exact lt_of_arg_lt hζξ

theorem psi_reflect (k : ℕ) {u v : Ordinal.{0}}
    (hu : u < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})))
    (hlt : v < u) : ¬ T.Emb (psi k u) (psi k v) :=
  fun hemb => hlt.not_ge (psi_le_of_emb k _ le_rfl (hlt.trans hu) hu hemb)

/-- Cubic tree-size bound as a function of `norm α`. -/
def grow (n v : ℕ) : ℕ := (n + 4) * (n + 4) * (n + 4) * (v + 4)
def sizeBound : ℕ → ℕ := Nat.rec 1 grow

theorem sizeBound_pos (n : ℕ) : 1 ≤ sizeBound n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change 1 ≤ grow n (sizeBound n)
    unfold grow
    exact Nat.mul_pos (by positivity) (by omega)

theorem sizeBound_mono : Monotone sizeBound := by
  apply monotone_nat_of_le_succ
  intro n
  change sizeBound n ≤ grow n (sizeBound n)
  unfold grow
  exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem psums_size {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    T.sizeL (psums acc ts) ≤ (ts.length + 1) * (acc.size + T.sizeL ts + ts.length) := by
  induction ts generalizing acc with
  | nil => simp [psums, T.sizeL]
  | cons t ts ih =>
    have hacc : (T.node (0 : Fin (k + 1)) [acc, t]).size = 1 + acc.size + t.size := by
      simp [T.size, T.sizeL]; omega
    have hstep := ih (T.node 0 [acc, t])
    rw [hacc] at hstep
    simp only [psums, T.sizeL, List.length_cons] at hstep ⊢
    nlinarith

private theorem sizeL_map_le {α : Type*} {L : Type} (f : α → T L) (l : List α) (M : ℕ)
    (h : ∀ x ∈ l, (f x).size ≤ M) : T.sizeL (l.map f) ≤ l.length * M := by
  induction l with
  | nil => simp [T.sizeL]
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, T.sizeL, List.length_cons, Nat.succ_mul]
    omega

private theorem psi_one_size (k : ℕ) : (psi k 1).size = 4 := by
  have h0_ep : (0 : Ordinal.{0}) < endpoint :=
    mul_pos (opow_pos ω (Omega_pos goodOmega_omegaOne)) omega0_pos
  have hq0 : (0 : Ordinal.{0}) / weight = (0 : ℕ) := by simp
  have hdeg0 : polyDeg 0 = 0 :=
    Nat.le_zero.1 (polyDeg_le_of_lt (by rw [zero_mod, pow_one]; exact Omega_pos goodOmega_omegaOne))
  have hcan0 : canonDigits 0 = [0] := by
    simp [canonDigits, hdeg0]
  rw [← collapse_zero, psi_collapse k h0_ep hq0, hcan0]
  simp [psi_zero, psums, T.leaf, T.size, T.sizeL]

/-- **Tree-size bound** for `psi k` in terms of `norm α` on `[0, Λ)`. -/
theorem psi_size_le (k : ℕ) : ∀ (n : ℕ) {α : Ordinal.{0}},
    α < limitOrdinal → norm α ≤ n → (psi k α).size ≤ sizeBound n
  | 0, α, _, hn => absurd hn (not_le.2 (norm_pos α))
  | n + 1, α, hα, hn => by
    by_cases h0 : α = 0
    · subst h0; rw [psi_zero]
      simpa [T.leaf, T.size, T.sizeL] using sizeBound_pos (n + 1)
    · by_cases hr : α - ω ^ Ordinal.log ω α ≠ 0
      · set p := ω ^ Ordinal.log ω α
        set r := α - p
        have hα_eq : p + r = α :=
          Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0)
        have hp_lt_w : p + r < p * ω := by
          rw [hα_eq, ← opow_add_one, ← Order.succ_eq_add_one]
          exact lt_opow_succ_log_self one_lt_omega0 α
        have hn_eq : norm α = norm p + norm r := hα_eq ▸ norm_sum_cnf hr hp_lt_w
        have hp_pos := norm_pos p
        have hr_pos := norm_pos r
        have hp_sz : (psi k p).size ≤ sizeBound n :=
          psi_size_le k n (α := p) ((le_self_add.trans_eq hα_eq).trans_lt hα) (by omega)
        have hr_sz : (psi k r).size ≤ sizeBound n :=
          psi_size_le k n (α := r) ((Ordinal.sub_omega0_opow_log_lt h0).trans hα) (by omega)
        rw [psi_sum k h0 hr]
        change 1 + ((psi k p).size + ((psi k r).size + 0)) ≤ grow n (sizeBound n)
        unfold grow
        have hfac : 2 ≤ (n + 4) * (n + 4) * (n + 4) := by nlinarith
        have hmul : 2 * (sizeBound n + 4) ≤ (n + 4) * (n + 4) * (n + 4) * (sizeBound n + 4) :=
          Nat.mul_le_mul_right _ hfac
        omega
      · push Not at hr
        have hp_eq : ω ^ Ordinal.log ω α = α := by
          have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0)
          rwa [hr, add_zero] at h
        obtain ⟨ξ, hξ, rfl⟩ := principal_preimage hα ⟨Ordinal.log ω α, hp_eq.symm⟩
        obtain ⟨q, r_w, hr_w, hξ_eq⟩ := exists_decomp goodOmega_omegaOne hξ
        have hq_eq : ξ / weight = q := by
          rw [hξ_eq, mul_add_div _ (W_ne_zero goodOmega_omegaOne),
            div_eq_zero_of_lt hr_w, add_zero]
        have hlen_can : (canonDigits ξ).length ≤ n + 1 :=
          (canonDigits_length_le_norm hξ hα).trans hn
        have hmem_sz : ∀ c ∈ canonDigits ξ, (psi k c).size ≤ sizeBound n + 3 := fun c hc => by
          obtain ⟨j, hcj⟩ := canonDigits_mem_dig hc
          rcases norm_collapse_digit hξ hα j with hlt_n | ⟨h1, _⟩
          · rw [← hcj] at hlt_n
            have hc_lt : c < limitOrdinal := (canonDigits_lt_collapse hξ hc).trans hα
            exact (psi_size_le k n hc_lt (by omega)).trans (by omega)
          · rw [hcj, h1, psi_one_size]
            have := sizeBound_pos n; omega
        rw [psi_collapse k hξ hq_eq]; dsimp only
        cases heq : (canonDigits ξ).map (psi k) with
        | nil => exact absurd (List.map_eq_nil_iff.1 heq) (canonDigits_nonempty ξ)
        | cons t0 ts =>
          have htot_len : ts.length + 1 = (canonDigits ξ).length := by
            have := congrArg List.length heq; simpa using this.symm
          have htot_sz : t0.size + T.sizeL ts ≤ (ts.length + 1) * (sizeBound n + 3) := by
            have h1 : T.sizeL (t0 :: ts) = T.sizeL ((canonDigits ξ).map (psi k)) :=
              congrArg T.sizeL heq.symm
            have h2 := sizeL_map_le (psi k) (canonDigits ξ) (sizeBound n + 3) hmem_sz
            simp only [T.sizeL] at h1
            rw [← htot_len] at h2
            omega
          have hps := psums_size t0 ts
          change 1 + (1 + (1 + T.sizeL (psums t0 ts))) ≤ grow n (sizeBound n)
          unfold grow
          have htsn : ts.length + 1 ≤ n + 1 := by omega
          have hinner : t0.size + T.sizeL ts + ts.length ≤ (n + 1) * (sizeBound n + 4) := by
            have h1 : (ts.length + 1) * (sizeBound n + 3) ≤ (n + 1) * (sizeBound n + 3) :=
              Nat.mul_le_mul_right _ htsn
            nlinarith
          have houter : (ts.length + 1) * (t0.size + T.sizeL ts + ts.length) ≤
              (n + 1) * ((n + 1) * (sizeBound n + 4)) :=
            Nat.mul_le_mul htsn hinner
          have hcube : (n + 1) * (n + 1) ≤ (n + 4) * (n + 4) := by nlinarith
          have h2 : (n + 1) * ((n + 1) * (sizeBound n + 4)) ≤
              (n + 4) * (n + 4) * (sizeBound n + 4) := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hcube
          have h3 : (n + 4) * (n + 4) * (sizeBound n + 4) * 4 ≤
              (n + 4) * (n + 4) * (n + 4) * (sizeBound n + 4) := by
            have h4 : (n + 4) * (n + 4) * 4 ≤ (n + 4) * (n + 4) * (n + 4) :=
              Nat.mul_le_mul_left _ (by omega)
            nlinarith
          have hpos_sb := sizeBound_pos n
          nlinarith

/-! ## 6. Uniform clock pacing and case-split-free openings -/

private theorem clock_blocks_of_pair {L K : Type} (pair : T L → T Unit → T K)
    (size_pair : ∀ t c, (pair t c).size = 1 + t.size + c.size)
    (reflect_pair : ∀ {t u c d}, T.Emb (pair t c) (pair u d) → T.Emb t u ∧ T.Emb c d)
    (g A : ℕ → ℕ) (hA : Monotone A)
    (hroom : ∀ k, 4 * (g k + k + 10) ≤ A k) (n : ℕ)
    (hclock : ∀ M ≥ n, ∃ cs : List (T Unit), BadWL M cs ∧ A (M + 1) ≤ cs.length)
    (xs : List (T L)) (k b : ℕ) (hn : n ≤ k) (hb : A k ≤ b)
    (hsize : ∀ j (hj : j < xs.length), xs[j].size ≤ g (k + j))
    (hbad : ∀ i j (hj : j < xs.length) (hij : i < j),
      ¬ T.Emb (xs[i]'(hij.trans hj)) xs[j]) :
    ∃ ys, BadWL b ys ∧ (xs ≠ [] → A (b / 2 + xs.length) ≤ ys.length) ∧
      ∀ y ∈ ys, ∃ t ∈ xs, ∃ c, y = pair t c := by
  induction xs generalizing k b with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, by simp, by simp⟩
  | cons t ts ih =>
    have ht : t.size ≤ g k := by
      have hh := hsize 0 (by simp)
      simpa using hh
    have hr := hroom k
    let M := b / 2
    have hkm : k ≤ M := by dsimp [M]; omega
    obtain ⟨cs, hcs, hc⟩ := hclock M (hn.trans hkm)
    let block := cs.map (pair t)
    have hlen : block.length = cs.length := by simp [block]
    have block_ok : BadWL b block := by
      constructor
      · intro j hj
        have h := hcs.size_le j (hlen ▸ hj)
        simp only [block, List.getElem_map, size_pair]
        dsimp [M] at *; omega
      · intro i j hj hij he
        simp only [block, List.getElem_map] at he
        exact hcs.no_emb i j (hlen ▸ hj) hij (reflect_pair he).2
    have hnext : A (k + 1) ≤ b + block.length :=
      (hA (Nat.add_le_add_right hkm 1)).trans (by omega)
    obtain ⟨tail, htail, htail_len, hkeys⟩ := ih (k + 1) (b + block.length)
      (by omega) hnext (fun j hj => by
        have hh := hsize (j + 1) (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hh)
      (fun i j hj hij => hbad (i + 1) (j + 1) (by simpa using hj) (by omega))
    have hcross : ∀ u ∈ block, ∀ v ∈ tail, ¬ T.Emb u v := by
      intro u hu v hv he
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hu
      obtain ⟨t', ht', c', rfl⟩ := hkeys v hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
      exact hbad 0 (j + 1) (by simpa using hj) (by omega) (reflect_pair he).1
    refine ⟨block ++ tail, append_badWL block_ok htail hcross, ?_, ?_⟩
    · intro _
      have hroom_next := hroom (M + 1)
      simp only [List.length_cons, List.length_append]
      by_cases hempty : ts = []
      · subst ts
        change A (M + 1) ≤ _
        omega
      · have hnext_half : b / 2 + 1 ≤ (b + block.length) / 2 := by omega
        have hlen_tail := (hA (show b / 2 + (ts.length + 1) ≤
          (b + block.length) / 2 + ts.length by omega)).trans (htail_len hempty)
        omega
    · intro y hy
      rcases List.mem_append.1 hy with h | h
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h
        exact ⟨t, by simp, c, rfl⟩
      · obtain ⟨w, hw, c, rfl⟩ := hkeys y h
        exact ⟨w, List.mem_cons_of_mem _ hw, c, rfl⟩

private abbrev clockMap {L : Type} : Unit → Option L := fun _ => none

def timed {L : Type} (root : L) (t : T L) (c : T Unit) : T (Option L) :=
  .node (some root) [T.map some t, T.map clockMap c]

private theorem data_clock {L : Type} (t : T L) (c : T Unit) :
    ¬ T.Emb (T.map some t) (T.map clockMap c) := by
  classical
  obtain ⟨a, _⟩ := t
  intro he
  have count := cnt_mono (some a) he
  rw [cnt_map_avoid clockMap (some a) (by simp [clockMap]) c, T.map_node] at count
  simp [cnt] at count

private theorem clock_data {L : Type} (c : T Unit) (t : T L) :
    ¬ T.Emb (T.map clockMap c) (T.map some t) := by
  classical
  obtain ⟨a, _⟩ := c
  intro he
  have count := cnt_mono none he
  rw [cnt_map_avoid some none (by simp) t, T.map_node] at count
  simp [clockMap, cnt] at count

theorem timed_reflect {L : Type} (a : L) {t u : T L} {c d : T Unit}
    (he : T.Emb (timed a t c) (timed a u d)) : T.Emb t u ∧ T.Emb c d := by
  cases he with
  | sub hm hh =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (clock_data c u (child_emb hh _ _ rfl _ (by simp))).elim
    · exact (data_clock t d (child_emb hh _ _ rfl _ (by simp))).elim
  | root _ _ _ f inj hh =>
    have hz := hh 0
    have ho := hh 1
    have zero : f 0 = 0 := by
      by_contra h
      have one : f 0 = 1 := by
        apply Fin.ext
        have nb := (f 0).isLt
        have ne : (f 0).val ≠ 0 := fun q => h (Fin.ext q)
        change (f 0).val < 2 at nb; change (f 0).val = 1; omega
      rw [one] at hz
      exact data_clock t d hz
    have one : f 1 = 1 := by
      have ne : (f 1).val ≠ 0 := fun h => (by decide : (1 : Fin 2) ≠ 0)
        (inj ((Fin.ext h).trans zero.symm))
      apply Fin.ext
      have nb := (f 1).isLt
      change (f 1).val < 2 at nb; change (f 1).val = 1; omega
    rw [zero] at hz; rw [one] at ho
    exact ⟨of_not_not (fun h => not_emb_map some (fun z => z.getD a) (by simp) h hz),
      of_not_not (fun h => not_emb_map clockMap (fun _ => ()) (by simp) h ho)⟩

private theorem prepend_disjoint_opening {r b : ℕ} {ys pre : List (T (Option (Fin r)))}
    (hp : BadWL 1 pre) (legal : BadWL b ys) (room : b ≤ pre.length + 1)
    (avoid : ∀ s ∈ pre, ∀ t ∈ ys, ¬ T.Emb s t) :
    pre.length + ys.length < treeNumber (r + 2) := by
  have ht : BadWL (1 + pre.length) ys :=
    ⟨fun i hi => (legal.size_le i hi).trans (by omega), legal.no_emb⟩
  have ok := append_badWL hp ht avoid
  let e : Option (Fin r) ≃ Fin (r + 1) := Fintype.equivFinOfCardEq (by simp)
  have body := FDW.mapped_bad e e.symm e.symm_apply_apply ok
  obtain ⟨zs, hzs, hz⟩ := (treege_succ_iff (r + 1) _).2 ⟨_, body, rfl⟩
  have bound := (treeNumber_spec (r + 2)).2 zs hzs
  simp only [List.length_map, List.length_append] at hz
  omega

private theorem lift_badWL_succ {k m : ℕ} (hk : 1 ≤ k) {xs : List (T (Fin k))}
    (h : BadWL (m + 1) xs) :
    ∃ ys : List (T (Fin (k + 1))), BadWL m ys ∧ ys.length = xs.length + 1 := by
  let a : Fin (k + 1) := 0
  let pre : List (T (Fin (k + 1))) := [T.leaf a]
  let tail : List (T (Fin (k + 1))) := xs.map (T.map a.succAbove)
  have hpre : BadWL m pre := ⟨fun i hi => by
    obtain rfl : i = 0 := by simp [pre] at hi; omega
    simp [pre, T.leaf, T.size, T.sizeL],
    fun i j hj hij => by simp [pre] at hj; omega⟩
  have htail : BadWL (m + pre.length) tail := by
    have h1 : m + pre.length = m + 1 := rfl
    rw [h1]
    exact FDW.mapped_bad a.succAbove (a.insertNth ⟨0, hk⟩ id) (by simp) h
  have hcross : ∀ s ∈ pre, ∀ t ∈ tail, ¬ T.Emb s t := by
    intro s hs t ht he
    obtain rfl := List.mem_singleton.1 hs
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 ht
    have hc := cnt_mono a he
    rw [cnt_map_avoid a.succAbove a (Fin.succAbove_ne a)] at hc
    simp [cnt, cntL] at hc
  exact ⟨pre ++ tail, append_badWL hpre htail hcross, by simp [pre, tail, Nat.add_comm]⟩

private theorem lift_badWL_add : ∀ (d : ℕ) {k m : ℕ}, 1 ≤ k →
    ∀ {xs : List (T (Fin k))}, BadWL (m + d) xs →
      ∃ ys : List (T (Fin (k + d))), BadWL m ys ∧ ys.length = xs.length + d
  | 0, _, _, _, xs, h => ⟨xs, by simpa using h, by simp⟩
  | d + 1, k, m, hk, xs, h => by
    have h' : BadWL ((m + 1) + d) xs := by
      refine ⟨fun i hi => ?_, h.no_emb⟩
      have := h.size_le i hi; omega
    obtain ⟨ys', hys', hlen'⟩ := lift_badWL_add d hk h'
    obtain ⟨ys, hys, hlen⟩ := lift_badWL_succ (by omega : 1 ≤ k + d) hys'
    exact ⟨ys, hys, by omega⟩

/-- **Uniform `fgh 3` lower bound for `TREE(n)` (`n ≥ 3`)**: prepending `n - 3` fresh leaves to
the shifted 12-tree `TREE(3)` + `fgh 3` clock sequence yields `n + 9 + fgh 3 (n + 18) ≤ treeNumber n`
for all `n ≥ 3` uniformly, with zero `n ≤ 12` vs `n ≥ 13` case split. -/
theorem treeNumber_ge_fgh3 {n : ℕ} (hn : 3 ≤ n) :
    n + 9 + fgh 3 (n + 18) ≤ treeNumber n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 3 + d := ⟨n - 3, by omega⟩
  have hM : 12 ≤ 3 + d + 9 := by omega
  obtain ⟨cs, hcs, hlen⟩ := clock_uniform (3 + d + 9) hM
  have hcs' : BadWL (d + 12) cs :=
    ⟨fun i hi => (hcs.size_le i hi).trans (by omega), hcs.no_emb⟩
  obtain ⟨ts3, hts3, hlen3⟩ := bad_three_of_badWL_add12 hcs'
  have hts3' : BadWL (0 + d) ts3 :=
    ⟨fun i hi => (hts3.size_le i hi).trans (by omega), hts3.no_emb⟩
  obtain ⟨ts, hts, hlents⟩ := lift_badWL_add d (by decide : 1 ≤ 3) hts3'
  have hbad : Bad ts := ⟨fun i hi => by simpa using hts.size_le i hi, hts.no_emb⟩
  have hcap := (treeNumber_spec (3 + d)).2 ts hbad
  rw [show 3 + d + 9 + 9 = 3 + d + 18 by omega] at hlen
  omega

private theorem mixed_avoids {r : ℕ} (z d : Fin r) {t : T (Option (Fin r))}
    (hd : 0 < cnt (some d) t) (u : T (Fin r)) (c : T Unit) :
    ¬ T.Emb (wrap none t) (timed z u c) := by
  intro he
  cases he with
  | sub hm h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hc := cnt_mono none h
      rw [cnt_map_avoid some none (by simp)] at hc
      simp [wrap, cnt] at hc
    · have hc := cnt_mono (some d) (child_emb h _ _ rfl t (by simp))
      have hz : cnt (some d) (T.map clockMap c) = 0 :=
        cnt_map_avoid clockMap (some d) (by simp [clockMap]) c
      omega

/-- **Amplifier tree** `j⟨none⟨j⟩, c̄⟩`: a data root `j` above the clock-over-data stub `none⟨j⟩`
and a clock copy `c̄` of the one-label tree `c`. A block of these trees, paced by a one-label bad
sequence, raises the size budget of the opening from `TREE(r + 1)` to `fgh 3 (TREE(r + 1) + 8)`. -/
private def ampTree {r : ℕ} (j : Fin r) (c : T Unit) : T (Option (Fin r)) :=
  .node (some j) [wrap none (T.leaf (some j)), T.map clockMap c]

private theorem ampTree_size {r : ℕ} (j : Fin r) (c : T Unit) :
    (ampTree j c).size = 3 + c.size := by
  simp only [ampTree, wrap, T.leaf, T.size, T.sizeL, size_map]
  omega

private theorem clock_avoids_data {r : ℕ} (j : Fin r) (c : T Unit) :
    cnt (some j) (T.map clockMap c) = 0 :=
  cnt_map_avoid clockMap (some j) (by simp [clockMap]) c

private theorem ampTree_reflect {r : ℕ} (j : Fin r) {c d : T Unit}
    (he : T.Emb (ampTree j c) (ampTree j d)) : T.Emb c d := by
  cases he with
  | sub hm hh =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hs := emb_size_le hh
      rw [ampTree_size] at hs
      simp only [wrap, T.leaf, T.size, T.sizeL] at hs
      omega
    · have hc := cnt_mono (some j) hh
      rw [clock_avoids_data] at hc
      simp [ampTree, cnt, cntL] at hc
  | root _ _ _ f inj hh =>
    have hz := hh 0
    have ho := hh 1
    have zero : f 0 = 0 := by
      by_contra h
      have one : f 0 = 1 := by
        apply Fin.ext
        have nb := (f 0).isLt
        have ne : (f 0).val ≠ 0 := fun q => h (Fin.ext q)
        change (f 0).val < 2 at nb; change (f 0).val = 1; omega
      rw [one] at hz
      change T.Emb (wrap none (T.leaf (some j))) (T.map clockMap d) at hz
      have hc := cnt_mono (some j) hz
      rw [clock_avoids_data] at hc
      simp [wrap, T.leaf, cnt, cntL] at hc
    have one : f 1 = 1 := by
      have ne : (f 1).val ≠ 0 := fun h => (by decide : (1 : Fin 2) ≠ 0)
        (inj ((Fin.ext h).trans zero.symm))
      apply Fin.ext
      have nb := (f 1).isLt
      change (f 1).val < 2 at nb; change (f 1).val = 1; omega
    rw [one] at ho
    exact of_not_not (fun h => not_emb_map clockMap (fun _ => ()) (by simp) h ho)

/-- A clock vertex above a data vertex `j` above a nonempty subtree cannot enter an amplifier
tree: there the only clock vertex with a data descendant has a single leaf below it. -/
private theorem fill_avoids_amp {r : ℕ} (j : Fin r) (u : T (Option (Fin r))) (c : T Unit) :
    ¬ T.Emb (wrap none (wrap (some j) u)) (ampTree j c) := by
  intro he
  cases he with
  | sub hm hh =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hs := emb_size_le hh
      have hu := size_pos u
      simp only [wrap, T.leaf, T.size, T.sizeL] at hs
      omega
    · have hc := cnt_mono (some j) hh
      rw [clock_avoids_data] at hc
      simp [wrap, cnt, cntL] at hc

/-- Amplifier trees contain a clock vertex above a data vertex, so they never embed into the
clocked Hardy codes `timed z u d`. -/
private theorem amp_avoids_timed {r : ℕ} (z j : Fin r) (c : T Unit) (u : T (Fin r))
    (d : T Unit) : ¬ T.Emb (ampTree j c) (timed z u d) := by
  intro he
  exact mixed_avoids z j (t := T.leaf (some j)) (by simp [cnt, cntL]) u d
    (child_emb he _ _ rfl (wrap none (T.leaf (some j))) (by simp))

/-- **Uniform mixed data+clock opening** for all `r ≥ 2`: uses `Option (Fin r)` (`r + 1 ≥ 3`
labels) to embed a maximal `TREE(r + 1)` sequence (minus its first leaf) under two wrappers after
a 2-tree tag-excluding header, achieving opening length `treeNumber (r + 1) + 1` uniformly
without splitting `r = 2` vs `r ≥ 3`. No tree of the opening embeds into a clocked code or into
an amplifier tree. -/
private theorem mixed_opening {r : ℕ} (hr : 2 ≤ r) :
    ∃ pre : List (T (Option (Fin r))), BadWL 1 pre ∧ pre.length = treeNumber (r + 1) + 1 ∧
      (∀ s ∈ pre, ∀ (u : T (Fin r)) (c : T Unit), ¬ T.Emb s (timed ⟨0, by omega⟩ u c)) ∧
      (∀ s ∈ pre, ∀ c : T Unit, ¬ T.Emb s (ampTree ⟨1, by omega⟩ c)) := by
  let z0 : Fin r := ⟨0, by omega⟩
  let z1 : Fin r := ⟨1, by omega⟩
  let tag : Option (Fin r) := some z0
  let blue : Option (Fin r) := some z1
  have htb : tag ≠ blue := by simp [tag, blue, z0, z1]
  let mix (c : Option (Fin r)) : T (Option (Fin r)) := wrap none (T.leaf c)
  let firstPair : List (T (Option (Fin r))) := [mix tag, wrap tag (mix blue)]
  have pair_bad : BadWL 1 firstPair := by
    constructor
    · intro i hi
      have hi2 : i < 2 := by simpa [firstPair] using hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp [firstPair, mix, wrap, T.leaf, T.size, T.sizeL]
      · simp [firstPair, mix, wrap, T.leaf, T.size, T.sizeL]
    · intro i j hj hij he
      have hj2 : j < 2 := by simpa [firstPair] using hj
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      simp only [firstPair, List.getElem_cons_zero, List.getElem_cons_succ] at he
      dsimp only [mix, wrap, tag] at he
      cases he with
      | sub hm h =>
        obtain rfl := List.mem_singleton.1 hm
        have bad := cnt_mono tag (wrap_reflect none h)
        simp [cnt, cntL, tag, blue, z0, z1] at bad
  have htr_pos : 1 ≤ treeNumber (r + 1) := by
    rw [← treeNumber_one]
    exact treeNumber_strictMono.monotone (by omega)
  obtain ⟨ts, hts, hlents⟩ := (treeNumber_spec (r + 1)).1
  obtain ⟨xs, hxs, hlenxs⟩ := (treege_succ_iff r (treeNumber (r + 1) - 1)).1
    ⟨ts, hts, by omega⟩
  let f (j : Fin r) : Option (Fin r) := if j.val = 0 then none else some j
  let g : Option (Fin r) → Fin r
    | none => z0
    | some j => j
  have hgf : ∀ j : Fin r, g (f j) = j := fun j => by
    simp only [f]
    split_ifs with hj0
    · exact Fin.ext hj0.symm
    · rfl
  have hf_ne_tag : ∀ j : Fin r, f j ≠ tag := fun j => by
    simp only [f, tag]
    split_ifs with hj0
    · simp
    · simp [Fin.ext_iff, z0, hj0]
  let fill (t : T (Fin r)) : T (Option (Fin r)) := wrap none (wrap blue (T.map f t))
  let body := xs.map fill
  have hb : BadWL (1 + firstPair.length) body := by
    constructor
    · intro i hi
      have hi' : i < xs.length := by simpa [body] using hi
      have h := hxs.size_le i hi'
      simp only [body, List.getElem_map, fill, wrap, T.size, T.sizeL, size_map,
        firstPair, List.length_cons, List.length_nil]
      omega
    · intro i j hj hij e
      simp only [body, List.getElem_map] at e
      exact hxs.no_emb i j (by simpa [body] using hj) hij
        (of_not_not fun no => not_emb_map f g hgf no
          (wrap_reflect blue (wrap_reflect none e)))
  let pre := firstPair ++ body
  have hp : BadWL 1 pre := append_badWL pair_bad hb fun s hs t ht he => by
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 ht
    have hc := cnt_mono tag he
    have hz := cnt_map_avoid f tag hf_ne_tag v
    have htn : (none : Option (Fin r)) ≠ tag := by simp [tag]
    simp only [firstPair, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;>
      simp [fill, wrap, mix, T.leaf, cnt, cntL, hz, htb.symm, htn] at hc
  have hpre_len : pre.length = treeNumber (r + 1) + 1 := by
    simp only [pre, firstPair, body, List.length_append, List.length_cons, List.length_nil,
      List.length_map, hlenxs]
    omega
  refine ⟨pre, hp, hpre_len, ?_, ?_⟩
  · intro s hs u c he
    rcases List.mem_append.1 hs with h | h
    · simp only [firstPair, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact mixed_avoids z0 z0 (t := T.leaf tag) (by simp [tag, cnt, cntL]) u c he
      · exact mixed_avoids z0 z1 (t := T.leaf blue) (by simp [blue, cnt, cntL]) u c
          (child_emb he _ _ rfl (mix blue) (by simp))
    · obtain ⟨v, _, rfl⟩ := List.mem_map.1 h
      exact mixed_avoids z0 z1 (t := wrap blue (T.map f v)) (by simp [wrap, blue, cnt]) u c he
  · intro s hs c he
    rcases List.mem_append.1 hs with h | h
    · have hcl : cnt tag (T.map clockMap c) = 0 :=
        cnt_map_avoid clockMap tag (by simp [clockMap, tag]) c
      have hz : cnt tag (ampTree z1 c) = 0 := by
        simp [ampTree, wrap, T.leaf, cnt, cntL, hcl, tag, z0, z1]
      have hc := cnt_mono tag he
      rw [hz] at hc
      simp only [firstPair, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [mix, wrap, T.leaf, cnt, cntL, tag] at hc
    · obtain ⟨v, _, rfl⟩ := List.mem_map.1 h
      exact fill_avoids_amp z1 (T.map f v) c he

private theorem prepend_mixed_opening {r b : ℕ} (hr : 2 ≤ r)
    {ys : List (T (Option (Fin r)))} (legal : BadWL b ys)
    (shape : ∀ y ∈ ys, ∃ t c, y = timed ⟨0, by omega⟩ t c)
    (hroom : b ≤ treeNumber (r + 1) + 2) :
    treeNumber (r + 1) + 1 + ys.length < treeNumber (r + 2) := by
  obtain ⟨pre, hp, hlen, hav, -⟩ := mixed_opening hr
  rw [← hlen]
  refine prepend_disjoint_opening hp legal (by omega) fun s hs y hy he => ?_
  obtain ⟨u, c, rfl⟩ := shape y hy
  exact hav s hs u c he

/-- **Amplified opening.** After the mixed opening of length `TREE(r + 1) + 1`, a block of
amplifier trees paced by a `(TREE(r + 1) - 1)`-controlled one-label bad sequence raises the size
budget available to the clocked Hardy codes to `TREE(r + 1) + 2 + fgh 3 (TREE(r + 1) + 8)`. -/
theorem prepend_amplified_opening {r b : ℕ} (hr : 2 ≤ r)
    {ys : List (T (Option (Fin r)))} (legal : BadWL b ys)
    (shape : ∀ y ∈ ys, ∃ t c, y = timed ⟨0, by omega⟩ t c)
    (hroom : b ≤ treeNumber (r + 1) + 2 + fgh 3 (treeNumber (r + 1) + 8)) :
    ys.length < treeNumber (r + 2) := by
  obtain ⟨pre, hp, hlen, hav, hamp⟩ := mixed_opening hr
  have hT := treeNumber_ge_fgh3 (n := r + 1) (by omega)
  have hf := fgh_infl 3 (r + 1 + 18) (by omega)
  obtain ⟨cs, hcs, hcslen⟩ := clock_uniform (treeNumber (r + 1) - 1) (by omega)
  let z1 : Fin r := ⟨1, by omega⟩
  let amp := cs.map (ampTree z1)
  have hampBad : BadWL (1 + pre.length) amp := by
    constructor
    · intro i hi
      have hi' : i < cs.length := by simpa [amp] using hi
      have h := hcs.size_le i hi'
      simp only [amp, List.getElem_map, ampTree_size]
      omega
    · intro i j hj hij e
      simp only [amp, List.getElem_map] at e
      exact hcs.no_emb i j (by simpa [amp] using hj) hij (ampTree_reflect z1 e)
  have hp' : BadWL 1 (pre ++ amp) := append_badWL hp hampBad fun s hs t ht => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ht
    exact hamp s hs c
  have hlen' : (pre ++ amp).length = treeNumber (r + 1) + 1 + cs.length := by
    simp [amp, hlen]
  have hcs9 : fgh 3 (treeNumber (r + 1) + 8) ≤ cs.length := by
    have e : treeNumber (r + 1) - 1 + 9 = treeNumber (r + 1) + 8 := by omega
    rw [e] at hcslen
    exact hcslen
  have htotal := prepend_disjoint_opening hp' legal (by omega) fun s hs y hy he => by
    obtain ⟨u, c, rfl⟩ := shape y hy
    rcases List.mem_append.1 hs with h | h
    · exact hav s h u c he
    · obtain ⟨c', _, rfl⟩ := List.mem_map.1 h
      exact amp_avoids_timed _ z1 c' u c he
  omega

/-! ### Two-label opening for `TREE(3)` (`r = 1`, level `Θ₁ = SVO`) -/

private abbrev T1 := T (Option (Fin 1))
private abbrev d0 : Option (Fin 1) := some 0
private def ckLf : T1 := T.leaf none
private def ckStar (k : ℕ) : T1 := T.node none (List.replicate k ckLf)
private def ckPath3 : T1 := T.node none [T.node none [ckLf]]
private def r0 (cs : List T1) : T1 := T.node d0 cs

private def wrap2 (c : T Unit) : T1 :=
  r0 [ckLf, T.node none [T.map clockMap c]]

private def openTail12 : List T1 :=
  [r0 [ckLf, ckLf, ckPath3],
   r0 [ckLf, ckLf, ckStar 3],
   r0 (List.replicate 4 ckLf ++ [ckStar 2]),
   r0 (List.replicate 3 ckLf ++ [ckStar 2]),
   r0 (List.replicate 2 ckLf ++ [ckStar 2]),
   r0 (List.replicate 8 ckLf ++ [ckStar 1]),
   r0 (List.replicate 7 ckLf ++ [ckStar 1]),
   r0 (List.replicate 6 ckLf ++ [ckStar 1]),
   r0 (List.replicate 5 ckLf ++ [ckStar 1]),
   r0 (List.replicate 4 ckLf ++ [ckStar 1]),
   r0 (List.replicate 3 ckLf ++ [ckStar 1]),
   r0 (List.replicate 2 ckLf ++ [ckStar 1])]

private def open16 : List T1 :=
  [T.node none [T.leaf d0],
   r0 [r0 [ckLf]],
   r0 [T.leaf d0, ckLf, ckLf],
   r0 [ckStar 1, ckStar 1]] ++ openTail12

private theorem open16_get_tail {i : ℕ} (hi : i < open16.length) (hi4 : 4 ≤ i) :
    open16[i] = openTail12[i - 4]'(by
      have hi16 : i < 16 := hi
      change i - 4 < 12; omega) := by
  have hi16 : i < 16 := hi
  interval_cases i <;> rfl

private theorem cnt_d0_replicate_ckLf (k : ℕ) : cntL d0 (List.replicate k ckLf) = 0 := by
  induction k with
  | zero => simp [cntL]
  | succ k ih => rw [List.replicate_succ, cntL, ih]; simp [ckLf, T.leaf, cnt, cntL]

private theorem cnt_d0_ckStar (k : ℕ) : cnt d0 (ckStar k) = 0 := by
  simp [ckStar, cnt, cnt_d0_replicate_ckLf]

private theorem cnt_d0_ckPath3 : cnt d0 ckPath3 = 0 := by
  simp [ckPath3, ckLf, T.leaf, cnt, cntL]

private theorem ck_d0_avoids_r0_pure {cs : List T1} (hp : ∀ c ∈ cs, cnt d0 c = 0) :
    ¬ T.Emb (T.node none [T.leaf d0]) (r0 cs) := by
  intro he
  cases he with
  | sub hm h =>
    have hc := cnt_mono d0 h
    rw [hp _ hm] at hc
    simp [cnt, cntL] at hc

private theorem two_clock_children_avoids_timed {cs : List T1}
    (h2 : ∃ i j : Fin cs.length, i ≠ j ∧ 0 < cnt none (cs.get i) ∧ 0 < cnt none (cs.get j))
    (u : T (Fin 1)) (c : T Unit) :
    ¬ T.Emb (r0 cs) (timed (0 : Fin 1) u c) := by
  obtain ⟨i, j, hij, hi, hj⟩ := h2
  intro he
  cases he with
  | sub hm h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hci := cnt_mono none (child_emb h _ _ rfl (cs.get i) (List.get_mem cs i))
      rw [cnt_map_avoid some none (by simp)] at hci
      omega
    · have hc0 := cnt_mono d0 h
      have hz : cnt d0 (T.map clockMap c) = 0 :=
        cnt_map_avoid clockMap d0 (by simp [clockMap]) c
      rw [hz] at hc0
      simp only [r0, cnt, ite_true] at hc0
      omega
  | root _ _ _ f inj hh =>
    have hfi : (f i).val = 1 := by
      have hi' := cnt_mono none (hh i)
      by_contra hne
      have hlt : (f i).val < 2 := (f i).isLt
      have h0 : f i = ⟨0, by simp⟩ := Fin.ext (by change (f i).val = 0; omega)
      rw [h0] at hi'
      change cnt none (cs.get i) ≤ cnt none (T.map some u) at hi'
      rw [cnt_map_avoid some none (by simp)] at hi'
      omega
    have hfj : (f j).val = 1 := by
      have hj' := cnt_mono none (hh j)
      by_contra hne
      have hlt : (f j).val < 2 := (f j).isLt
      have h0 : f j = ⟨0, by simp⟩ := Fin.ext (by change (f j).val = 0; omega)
      rw [h0] at hj'
      change cnt none (cs.get j) ≤ cnt none (T.map some u) at hj'
      rw [cnt_map_avoid some none (by simp)] at hj'
      omega
    exact hij (inj (Fin.ext (hfi.trans hfj.symm)))

private theorem p2_avoids_timed (u : T (Fin 1)) (c : T Unit) :
    ¬ T.Emb (r0 [r0 [ckLf]]) (timed (0 : Fin 1) u c) := by
  intro he
  cases he with
  | sub hm h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hc := cnt_mono none h
      rw [cnt_map_avoid some none (by simp)] at hc
      simp [r0, ckLf, T.leaf, cnt, cntL] at hc
    · have hc := cnt_mono d0 h
      rw [cnt_map_avoid clockMap d0 (by simp [clockMap])] at hc
      simp [r0, cnt] at hc
  | root _ _ _ f _ hh =>
    have h0 := hh 0
    have hlt : (f 0).val < 2 := (f 0).isLt
    rcases (by omega : (f 0).val = 0 ∨ (f 0).val = 1) with hv | hv
    · have hf0 : f 0 = 0 := Fin.ext hv; rw [hf0] at h0
      change T.Emb (r0 [ckLf]) (T.map some u) at h0
      have hc := cnt_mono none h0
      rw [cnt_map_avoid some none (by simp)] at hc
      simp [r0, ckLf, T.leaf, cnt, cntL] at hc
    · have hf0 : f 0 = 1 := Fin.ext hv; rw [hf0] at h0
      change T.Emb (r0 [ckLf]) (T.map clockMap c) at h0
      have hc := cnt_mono d0 h0
      rw [cnt_map_avoid clockMap d0 (by simp [clockMap])] at hc
      simp [r0, cnt] at hc

private theorem p5_avoids_one_big {cs : List T1} (hp : ∀ c ∈ cs, cnt d0 c = 0)
    (hbig : ∀ i j : Fin cs.length, 2 ≤ (cs.get i).size → 2 ≤ (cs.get j).size → i = j) :
    ¬ T.Emb (r0 [ckStar 1, ckStar 1]) (r0 cs) := by
  intro he
  cases he with
  | sub hm h =>
    have hc := cnt_mono d0 h
    rw [hp _ hm] at hc
    simp [r0, cnt] at hc
  | root _ _ _ f inj hh =>
    have h0 := emb_size_le (hh 0)
    have h1 := emb_size_le (hh 1)
    change 2 ≤ (cs.get (f 0)).size at h0
    change 2 ≤ (cs.get (f 1)).size at h1
    exact (by decide : (0 : Fin 2) ≠ 1) (inj (hbig (f 0) (f 1) h0 h1))

private theorem many_children_avoids_wrap2 {cs : List T1} (h3 : 3 ≤ cs.length) (c : T Unit) :
    ¬ T.Emb (r0 cs) (wrap2 c) := by
  intro he
  cases he with
  | sub hm h =>
    have hc := cnt_mono d0 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp [ckLf, T.leaf, r0, cnt, cntL] at hc
    · have hz := cnt_map_avoid clockMap d0 (by simp [clockMap]) c
      simp [r0, cnt, cntL, hz] at hc
  | root _ _ _ f inj _ =>
    have hcard := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin, List.length_cons, List.length_nil] at hcard
    omega

private theorem wrap2_reflect {c d : T Unit} (he : T.Emb (wrap2 c) (wrap2 d)) : T.Emb c d := by
  cases he with
  | sub hm h =>
    have hc := cnt_mono d0 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp [ckLf, T.leaf, wrap2, r0, cnt, cntL] at hc
    · have hz := cnt_map_avoid clockMap d0 (by simp [clockMap]) d
      simp [wrap2, r0, cnt, cntL, hz] at hc
  | root _ _ _ f _ hh =>
    have h1 := hh 1
    have hf1 : f 1 = ⟨1, by simp⟩ := by
      by_contra hne
      have hlt : (f 1).val < 2 := (f 1).isLt
      have hf1_ne : (f 1).val ≠ 1 := fun hv => hne (Fin.ext hv)
      have hf10 : f 1 = ⟨0, by simp⟩ := Fin.ext (by change (f 1).val = 0; omega)
      rw [hf10] at h1
      have hs := emb_size_le h1
      have hpos := size_pos c
      simp [ckLf, T.leaf, T.size, T.sizeL, size_map] at hs
      omega
    rw [hf1] at h1
    change T.Emb (wrap none (T.map clockMap c)) (wrap none (T.map clockMap d)) at h1
    exact of_not_not fun hno =>
      not_emb_map clockMap (fun _ => ()) (fun _ => rfl) hno (wrap_reflect none h1)

private theorem ov_ckLf : ov ckLf = 0 := by simp [ckLf, T.leaf, ov_node]

private theorem sumW_replicate_zero_T1 : ∀ k : ℕ, sumW (List.replicate k (0 : Ordinal.{0})) = (k : Ordinal.{0})
  | 0 => by simp [sumW]
  | k + 1 => by
    rw [List.replicate_succ, sumW_cons, sumW_replicate_zero_T1 k, opow_zero]
    have h : (1 : Ordinal.{0}) + (k : Ordinal.{0}) = ((1 + k : ℕ) : Ordinal.{0}) := by norm_cast
    rw [h, Nat.add_comm]

private theorem ov_ckStar (k : ℕ) : ov (ckStar k) = (k : Ordinal.{0}) := by
  rw [ckStar, ov_node, List.map_replicate, ov_ckLf, S]
  have hp : (List.replicate k (0 : Ordinal.{0})).Pairwise (· ≥ ·) :=
    List.pairwise_replicate.2 (Or.inr le_rfl)
  rw [sortDesc_eq_of_pairwise hp, sumW_replicate_zero_T1]

private theorem ov_ckPath3 : ov ckPath3 = ω := by
  have h1 : ov (T.node none [ckLf]) = 1 := by
    rw [ov_node, List.map_singleton, ov_ckLf, S, sortDesc_eq_of_pairwise (List.pairwise_singleton _ _)]
    simp [sumW]
  rw [ckPath3, ov_node, List.map_singleton, h1, S, sortDesc_eq_of_pairwise (List.pairwise_singleton _ _)]
  simp [sumW]

private theorem ov_r0_leaves_star (m : ℕ) {t : T1} (ht : 0 < ov t) :
    ov (r0 (List.replicate m ckLf ++ [t])) = ω ^ ov t + (m : Ordinal.{0}) := by
  have hp : (ov t :: List.replicate m (0 : Ordinal.{0})).Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    exact ⟨fun y hy => by rw [List.eq_of_mem_replicate hy]; exact ht.le,
      List.pairwise_replicate.2 (Or.inr le_rfl)⟩
  have hperm : (List.replicate m (0 : Ordinal.{0}) ++ [ov t]).Perm
      (ov t :: List.replicate m (0 : Ordinal.{0})) := List.perm_append_singleton (ov t) _
  rw [r0, ov_node, List.map_append, List.map_replicate, ov_ckLf, List.map_singleton,
    S_congr hperm, S, sortDesc_eq_of_pairwise hp, sumW_cons, sumW_replicate_zero_T1]

private def openTail12Ov : ℕ → Ordinal.{0}
  | 0 => ω ^ (ω : Ordinal.{0}) + 2
  | 1 => ω ^ (3 : Ordinal.{0}) + 2
  | 2 => ω ^ (2 : Ordinal.{0}) + 4
  | 3 => ω ^ (2 : Ordinal.{0}) + 3
  | 4 => ω ^ (2 : Ordinal.{0}) + 2
  | 5 => ω + 8 | 6 => ω + 7 | 7 => ω + 6
  | 8 => ω + 5 | 9 => ω + 4 | 10 => ω + 3 | _ => ω + 2

private theorem openTail12_ov (i : ℕ) (hi : i < openTail12.length) :
    ov openTail12[i] = openTail12Ov i := by
  have hi12 : i < 12 := by simpa [openTail12] using hi
  have h2 : List.replicate 2 ckLf ++ [ckPath3] = [ckLf, ckLf, ckPath3] := rfl
  have h2s : List.replicate 2 ckLf ++ [ckStar 3] = [ckLf, ckLf, ckStar 3] := rfl
  interval_cases i
  · change ov (r0 [ckLf, ckLf, ckPath3]) = _
    rw [← h2, ov_r0_leaves_star 2 (ov_ckPath3 ▸ omega0_pos), ov_ckPath3]; simp [openTail12Ov]
  · change ov (r0 [ckLf, ckLf, ckStar 3]) = _
    rw [← h2s, ov_r0_leaves_star 2 (ov_ckStar 3 ▸ (by norm_cast)), ov_ckStar 3]; simp [openTail12Ov]
  · change ov (r0 (List.replicate 4 ckLf ++ [ckStar 2])) = _
    rw [ov_r0_leaves_star 4 (ov_ckStar 2 ▸ (by norm_cast)), ov_ckStar 2]; simp [openTail12Ov]
  · change ov (r0 (List.replicate 3 ckLf ++ [ckStar 2])) = _
    rw [ov_r0_leaves_star 3 (ov_ckStar 2 ▸ (by norm_cast)), ov_ckStar 2]; simp [openTail12Ov]
  · change ov (r0 (List.replicate 2 ckLf ++ [ckStar 2])) = _
    rw [ov_r0_leaves_star 2 (ov_ckStar 2 ▸ (by norm_cast)), ov_ckStar 2]; simp [openTail12Ov]
  · change ov (r0 (List.replicate 8 ckLf ++ [ckStar 1])) = _
    rw [ov_r0_leaves_star 8 (ov_ckStar 1 ▸ (by norm_cast)), ov_ckStar 1, Nat.cast_one, opow_one]; simp [openTail12Ov]
  · change ov (r0 (List.replicate 7 ckLf ++ [ckStar 1])) = _
    rw [ov_r0_leaves_star 7 (ov_ckStar 1 ▸ (by norm_cast)), ov_ckStar 1, Nat.cast_one, opow_one]; simp [openTail12Ov]
  · change ov (r0 (List.replicate 6 ckLf ++ [ckStar 1])) = _
    rw [ov_r0_leaves_star 6 (ov_ckStar 1 ▸ (by norm_cast)), ov_ckStar 1, Nat.cast_one, opow_one]; simp [openTail12Ov]
  · change ov (r0 (List.replicate 5 ckLf ++ [ckStar 1])) = _
    rw [ov_r0_leaves_star 5 (ov_ckStar 1 ▸ (by norm_cast)), ov_ckStar 1, Nat.cast_one, opow_one]; simp [openTail12Ov]
  · change ov (r0 (List.replicate 4 ckLf ++ [ckStar 1])) = _
    rw [ov_r0_leaves_star 4 (ov_ckStar 1 ▸ (by norm_cast)), ov_ckStar 1, Nat.cast_one, opow_one]; simp [openTail12Ov]
  · change ov (r0 (List.replicate 3 ckLf ++ [ckStar 1])) = _
    rw [ov_r0_leaves_star 3 (ov_ckStar 1 ▸ (by norm_cast)), ov_ckStar 1, Nat.cast_one, opow_one]; simp [openTail12Ov]
  · change ov (r0 (List.replicate 2 ckLf ++ [ckStar 1])) = _
    rw [ov_r0_leaves_star 2 (ov_ckStar 1 ▸ (by norm_cast)), ov_ckStar 1, Nat.cast_one, opow_one]; simp [openTail12Ov]

private theorem openTail12_ov_strictAnti {i j : ℕ} (hi : i < openTail12.length)
    (hj : j < openTail12.length) (hij : i < j) :
    ov openTail12[j] < ov openTail12[i] := by
  have hj12 : j < 12 := by simpa [openTail12] using hj
  rw [openTail12_ov i hi, openTail12_ov j hj]
  have h12 : (ω : Ordinal.{0}) + 8 < ω ^ (2 : Ordinal.{0}) + 2 := by
    have hω2 : (ω : Ordinal.{0}) < ω ^ (2 : Ordinal.{0}) := by
      simpa only [opow_one] using (isNormal_opow one_lt_omega0).strictMono (by norm_cast : (1 : Ordinal.{0}) < 2)
    have hlt : (ω : Ordinal.{0}) + 8 < ω ^ (2 : Ordinal.{0}) :=
      isPrincipal_add_omega0_opow 2 hω2 ((natCast_lt_omega0 8).trans hω2)
    exact hlt.trans (lt_add_of_pos_right _ (by norm_cast))
  have h23 : ω ^ (2 : Ordinal.{0}) + 4 < ω ^ (3 : Ordinal.{0}) + 2 := by
    have hω3 : (ω : Ordinal.{0}) < ω ^ (3 : Ordinal.{0}) := by
      simpa only [opow_one] using (isNormal_opow one_lt_omega0).strictMono (by norm_cast : (1 : Ordinal.{0}) < 3)
    have hlt : ω ^ (2 : Ordinal.{0}) + 4 < ω ^ (3 : Ordinal.{0}) :=
      isPrincipal_add_omega0_opow 3
        ((isNormal_opow one_lt_omega0).strictMono (by norm_cast : (2 : Ordinal.{0}) < 3))
        ((natCast_lt_omega0 4).trans hω3)
    exact hlt.trans (lt_add_of_pos_right _ (by norm_cast))
  have h3ω : ω ^ (3 : Ordinal.{0}) + 2 < ω ^ (ω : Ordinal.{0}) + 2 := by
    have hωω : (ω : Ordinal.{0}) < ω ^ (ω : Ordinal.{0}) := by
      simpa only [opow_one] using (isNormal_opow one_lt_omega0).strictMono one_lt_omega0
    have hlt : ω ^ (3 : Ordinal.{0}) + 2 < ω ^ (ω : Ordinal.{0}) :=
      isPrincipal_add_omega0_opow ω
        ((isNormal_opow one_lt_omega0).strictMono (natCast_lt_omega0 3))
        ((natCast_lt_omega0 2).trans hωω)
    exact hlt.trans (lt_add_of_pos_right _ (by norm_cast))
  have hstep : ∀ k < 11, openTail12Ov (k + 1) < openTail12Ov k := by
    intro k hk
    interval_cases k
    · exact h3ω
    · exact h23
    · exact (add_lt_add_iff_left _).2 (by norm_cast)
    · exact (add_lt_add_iff_left _).2 (by norm_cast)
    · exact h12
    · exact (add_lt_add_iff_left _).2 (by norm_cast)
    · exact (add_lt_add_iff_left _).2 (by norm_cast)
    · exact (add_lt_add_iff_left _).2 (by norm_cast)
    · exact (add_lt_add_iff_left _).2 (by norm_cast)
    · exact (add_lt_add_iff_left _).2 (by norm_cast)
    · exact (add_lt_add_iff_left _).2 (by norm_cast)
  have hchain : ∀ {a b : ℕ}, a < b → b < 12 → openTail12Ov b < openTail12Ov a := by
    intro a b hab
    induction hab with
    | refl => intro hb; exact hstep a (by omega)
    | @step m _ ih => intro hb; exact (hstep m (by omega)).trans (ih (by omega))
  exact hchain hij hj12

private theorem cntL_zero_of_all {cs : List T1} (hp : ∀ c ∈ cs, cnt d0 c = 0) :
    cntL d0 cs = 0 := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
    simp only [cntL, hp a (by simp), zero_add]
    exact ih fun b hb => hp b (List.mem_cons_of_mem _ hb)

private theorem openTail12_shape (t : T1) (ht : t ∈ openTail12) :
    ∃ cs : List T1, t = r0 cs ∧ 3 ≤ cs.length ∧
      (∀ c ∈ cs, cnt d0 c = 0) ∧
      (∀ i j : Fin cs.length, 2 ≤ (cs.get i).size → 2 ≤ (cs.get j).size → i = j) ∧
      (∃ i j : Fin cs.length, i ≠ j ∧ 0 < cnt none (cs.get i) ∧ 0 < cnt none (cs.get j)) := by
  have hrep : ∀ (m : ℕ) (b : T1), 2 ≤ m → cnt d0 b = 0 → 0 < cnt none b →
      ∃ cs : List T1, r0 (List.replicate m ckLf ++ [b]) = r0 cs ∧ 3 ≤ cs.length ∧
        (∀ c ∈ cs, cnt d0 c = 0) ∧
        (∀ i j : Fin cs.length, 2 ≤ (cs.get i).size → 2 ≤ (cs.get j).size → i = j) ∧
        (∃ i j : Fin cs.length, i ≠ j ∧ 0 < cnt none (cs.get i) ∧ 0 < cnt none (cs.get j)) := by
    intro m b hm hbd0 hbck
    refine ⟨List.replicate m ckLf ++ [b], rfl, by simp; omega, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.1 hc with h1 | h2
      · rw [List.eq_of_mem_replicate h1]; simp [ckLf, T.leaf, cnt, cntL]
      · obtain rfl := List.mem_singleton.1 h2; exact hbd0
    · intro i j hi hj
      have hne : ∀ x : Fin (List.replicate m ckLf ++ [b]).length,
          2 ≤ ((List.replicate m ckLf ++ [b]).get x).size → x.val = m := by
        intro x hx
        by_cases hxm : x.val < m
        · have heq : (List.replicate m ckLf ++ [b]).get x = ckLf := by
            simp [List.getElem_append_left, hxm]
          rw [heq] at hx
          simp [ckLf, T.leaf, T.size, T.sizeL] at hx
        · have hlen : (List.replicate m ckLf ++ [b]).length = m + 1 := by simp
          omega
      exact Fin.ext ((hne i hi).trans (hne j hj).symm)
    · refine ⟨⟨0, by simp⟩, ⟨1, by simp; omega⟩, by simp,
        by simp [List.getElem_append_left, show 0 < m by omega, ckLf, T.leaf, cnt, cntL],
        by simp [List.getElem_append_left, show 1 < m by omega, ckLf, T.leaf, cnt, cntL]⟩
  have h2p : r0 [ckLf, ckLf, ckPath3] = r0 (List.replicate 2 ckLf ++ [ckPath3]) := rfl
  have h2s : r0 [ckLf, ckLf, ckStar 3] = r0 (List.replicate 2 ckLf ++ [ckStar 3]) := rfl
  simp only [openTail12, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2p ▸ hrep 2 ckPath3 le_rfl cnt_d0_ckPath3 (by simp [ckPath3, cnt])
  · exact h2s ▸ hrep 2 (ckStar 3) le_rfl (cnt_d0_ckStar 3) (by simp [ckStar, cnt])
  · exact hrep 4 (ckStar 2) (by decide) (cnt_d0_ckStar 2) (by simp [ckStar, cnt])
  · exact hrep 3 (ckStar 2) (by decide) (cnt_d0_ckStar 2) (by simp [ckStar, cnt])
  · exact hrep 2 (ckStar 2) le_rfl (cnt_d0_ckStar 2) (by simp [ckStar, cnt])
  · exact hrep 8 (ckStar 1) (by decide) (cnt_d0_ckStar 1) (by simp [ckStar, cnt])
  · exact hrep 7 (ckStar 1) (by decide) (cnt_d0_ckStar 1) (by simp [ckStar, cnt])
  · exact hrep 6 (ckStar 1) (by decide) (cnt_d0_ckStar 1) (by simp [ckStar, cnt])
  · exact hrep 5 (ckStar 1) (by decide) (cnt_d0_ckStar 1) (by simp [ckStar, cnt])
  · exact hrep 4 (ckStar 1) (by decide) (cnt_d0_ckStar 1) (by simp [ckStar, cnt])
  · exact hrep 3 (ckStar 1) (by decide) (cnt_d0_ckStar 1) (by simp [ckStar, cnt])
  · exact hrep 2 (ckStar 1) le_rfl (cnt_d0_ckStar 1) (by simp [ckStar, cnt])

/-- **Two-label opening for `TREE(3)`** (`r = 1`): 16 explicit trees plus a `14`-controlled
one-label clock block `wrap2 c` give a `1`-controlled bad sequence in `Option (Fin 1)` of length
at least `16 + fgh 3 23`, none of whose trees embeds into any clocked code `timed 0 u c`. -/
private theorem one_label_opening :
    ∃ pre : List T1, BadWL 1 pre ∧ 16 + fgh 3 23 ≤ pre.length ∧
      ∀ s ∈ pre, ∀ (u : T (Fin 1)) (c : T Unit), ¬ T.Emb s (timed (0 : Fin 1) u c) := by
  obtain ⟨cs, hcs, hcslen⟩ := clock_uniform 14 (by decide)
  have h16_len : open16.length = 16 := rfl
  have h16_bad : BadWL 1 open16 := by
    constructor
    · intro i hi
      have hi16 : i < 16 := h16_len ▸ hi
      interval_cases i <;>
        simp [open16, openTail12, r0, ckPath3, ckStar, ckLf, T.leaf, T.size, T.sizeL,
          List.replicate]
    · intro i j hj hij he
      have hj16 : j < 16 := h16_len ▸ hj
      have hi16 : i < 16 := hij.trans hj16
      have hcnt1 : ∀ t ∈ openTail12, cnt d0 t = 1 := fun t ht => by
        obtain ⟨cs', rfl, _, hp, _, _⟩ := openTail12_shape t ht
        simp [r0, cnt, cntL_zero_of_all hp]
      have hj_tail : ∀ (hj4 : 4 ≤ j), open16[j]'hj ∈ openTail12 := fun hj4 => by
        rw [open16_get_tail hj hj4]; exact List.getElem_mem _
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with
        rfl | rfl | rfl | rfl | hi4
      · rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | rfl | hj4
        · change T.Emb (T.node none [T.leaf d0]) (r0 [r0 [ckLf]]) at he
          cases he with
          | sub hm h =>
            obtain rfl := List.mem_singleton.1 hm
            exact ck_d0_avoids_r0_pure (fun c hc => by
              obtain rfl := List.mem_singleton.1 hc; simp [ckLf, T.leaf, cnt, cntL]) h
        · change T.Emb (T.node none [T.leaf d0]) (r0 [T.leaf d0, ckLf, ckLf]) at he
          cases he with
          | sub hm h =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl
            · have hs := emb_size_le h; simp [T.size, T.sizeL] at hs
            · have hc := cnt_mono d0 h; simp [ckLf, T.leaf, cnt, cntL] at hc
            · have hc := cnt_mono d0 h; simp [ckLf, T.leaf, cnt, cntL] at hc
        · change T.Emb (T.node none [T.leaf d0]) (r0 [ckStar 1, ckStar 1]) at he
          exact ck_d0_avoids_r0_pure (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> exact cnt_d0_ckStar 1) he
        · obtain ⟨cs', hcs', _, hp, _, _⟩ := openTail12_shape _ (hj_tail hj4)
          change T.Emb (T.node none [T.leaf d0]) (open16[j]'hj) at he
          rw [hcs'] at he
          exact ck_d0_avoids_r0_pure hp he
      · rcases (show j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | hj4
        · change T.Emb (r0 [r0 [ckLf]]) (r0 [T.leaf d0, ckLf, ckLf]) at he
          cases he with
          | sub hm h =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl
            · have hs := emb_size_le h; simp [r0, ckLf, T.leaf, T.size, T.sizeL] at hs
            · have hc := cnt_mono d0 h; simp [r0, ckLf, T.leaf, cnt, cntL] at hc
            · have hc := cnt_mono d0 h; simp [r0, ckLf, T.leaf, cnt, cntL] at hc
          | root _ _ _ f _ hh =>
            have h0 := hh 0
            have hlt : (f 0).val < 3 := (f 0).isLt
            rcases (by omega : (f 0).val = 0 ∨ (f 0).val = 1 ∨ (f 0).val = 2) with hv | hv | hv
            · have hf : f 0 = 0 := Fin.ext hv; rw [hf] at h0
              have hs := emb_size_le h0; simp [r0, ckLf, T.leaf, T.size, T.sizeL] at hs
            · have hf : f 0 = 1 := Fin.ext hv; rw [hf] at h0
              have hc := cnt_mono d0 h0; simp [r0, ckLf, T.leaf, cnt, cntL] at hc
            · have hf : f 0 = 2 := Fin.ext hv; rw [hf] at h0
              have hc := cnt_mono d0 h0; simp [r0, ckLf, T.leaf, cnt, cntL] at hc
        · have hc := cnt_mono d0 he
          change cnt d0 (r0 [r0 [ckLf]]) ≤ cnt d0 (r0 [ckStar 1, ckStar 1]) at hc
          simp [r0, ckLf, ckStar, T.leaf, cnt, cntL, List.replicate] at hc
        · have hc := cnt_mono d0 he
          have h1 := hcnt1 _ (hj_tail hj4)
          change cnt d0 (r0 [r0 [ckLf]]) ≤ cnt d0 (open16[j]'hj) at hc
          rw [h1] at hc
          simp [r0, ckLf, T.leaf, cnt, cntL] at hc
      · rcases (show j = 3 ∨ 4 ≤ j by omega) with rfl | hj4
        · have hc := cnt_mono d0 he
          change cnt d0 (r0 [T.leaf d0, ckLf, ckLf]) ≤ cnt d0 (r0 [ckStar 1, ckStar 1]) at hc
          simp [r0, ckLf, ckStar, T.leaf, cnt, cntL, List.replicate] at hc
        · have hc := cnt_mono d0 he
          have h1 := hcnt1 _ (hj_tail hj4)
          change cnt d0 (r0 [T.leaf d0, ckLf, ckLf]) ≤ cnt d0 (open16[j]'hj) at hc
          rw [h1] at hc
          simp [r0, ckLf, T.leaf, cnt, cntL] at hc
      · obtain ⟨cs', hcs', _, hp, hbig, _⟩ := openTail12_shape _ (hj_tail (by omega))
        change T.Emb (r0 [ckStar 1, ckStar 1]) (open16[j]'hj) at he
        rw [hcs'] at he
        exact p5_avoids_one_big hp hbig he
      · have hi' := open16_get_tail (hij.trans hj) hi4
        have hj' := open16_get_tail hj (by omega : 4 ≤ j)
        rw [hi', hj'] at he
        exact (ov_mono he).not_gt
          (openTail12_ov_strictAnti (by change i - 4 < 12; omega) (by change j - 4 < 12; omega) (by omega))
  let blk := cs.map wrap2
  have hblk_bad : BadWL (1 + open16.length) blk := by
    constructor
    · intro i hi
      have hi' : i < cs.length := by simpa [blk] using hi
      have h := hcs.size_le i hi'
      simp only [blk, List.getElem_map, wrap2, r0, ckLf, T.leaf, T.size, T.sizeL, size_map, h16_len]
      omega
    · intro i j hj hij e
      simp only [blk, List.getElem_map] at e
      exact hcs.no_emb i j (by simpa [blk] using hj) hij (wrap2_reflect e)
  have hwrap2_pure : ∀ c : T Unit, ∀ t ∈ [ckLf, T.node none [T.map clockMap c]], cnt d0 t = 0 := by
    intro c t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp [ckLf, T.leaf, cnt, cntL]
    · have hz := cnt_map_avoid clockMap d0 (by simp [clockMap]) c
      simp [cnt, cntL, hz]
  have hcross : ∀ s ∈ open16, ∀ t ∈ blk, ¬ T.Emb s t := by
    intro s hs t ht he
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hi16 : i < 16 := h16_len ▸ hi
    have hcnt_w : cnt d0 (wrap2 c) = 1 := by
      have hz := cnt_map_avoid clockMap d0 (by simp [clockMap]) c
      simp [wrap2, r0, ckLf, T.leaf, cnt, cntL, hz]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with
      rfl | rfl | rfl | rfl | hi4
    · exact ck_d0_avoids_r0_pure (hwrap2_pure c) he
    · have hc := cnt_mono d0 he; rw [hcnt_w] at hc
      change cnt d0 (r0 [r0 [ckLf]]) ≤ 1 at hc
      simp [r0, ckLf, T.leaf, cnt, cntL] at hc
    · have hc := cnt_mono d0 he; rw [hcnt_w] at hc
      change cnt d0 (r0 [T.leaf d0, ckLf, ckLf]) ≤ 1 at hc
      simp [r0, ckLf, T.leaf, cnt, cntL] at hc
    · refine p5_avoids_one_big (hwrap2_pure c) (fun a b ha hb => ?_) he
      have hne0 : ∀ x : Fin [ckLf, T.node none [T.map clockMap c]].length,
          2 ≤ ([ckLf, T.node none [T.map clockMap c]].get x).size → x.val = 1 := by
        intro x hx
        have hlt : x.val < 2 := x.isLt
        by_cases hx0 : x.val = 0
        · have hx' : x = 0 := Fin.ext hx0; rw [hx'] at hx
          simp [ckLf, T.leaf, T.size, T.sizeL] at hx
        · omega
      exact Fin.ext ((hne0 a ha).trans (hne0 b hb).symm)
    · have hmem : open16[i]'hi ∈ openTail12 := by
        rw [open16_get_tail hi hi4]; exact List.getElem_mem _
      obtain ⟨cs', hcs', hlen3, _, _, _⟩ := openTail12_shape _ hmem
      rw [hcs'] at he
      exact many_children_avoids_wrap2 hlen3 c he
  refine ⟨open16 ++ blk, append_badWL h16_bad hblk_bad hcross, ?_, ?_⟩
  · simp only [List.length_append, h16_len, blk, List.length_map]
    change fgh 3 23 ≤ cs.length at hcslen
    omega
  · intro s hs u c he
    rcases List.mem_append.1 hs with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
      have hi16 : i < 16 := h16_len ▸ hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with
        rfl | rfl | rfl | rfl | hi4
      · exact mixed_avoids (0 : Fin 1) (0 : Fin 1) (t := T.leaf d0) (by simp [cnt, cntL]) u c he
      · exact p2_avoids_timed u c he
      · exact two_clock_children_avoids_timed (cs := [T.leaf d0, ckLf, ckLf])
          ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide,
            by simp [ckLf, T.leaf, cnt, cntL], by simp [ckLf, T.leaf, cnt, cntL]⟩ u c he
      · exact two_clock_children_avoids_timed (cs := [ckStar 1, ckStar 1])
          ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide,
            by simp [ckStar, cnt], by simp [ckStar, cnt]⟩ u c he
      · have hmem : open16[i]'hi ∈ openTail12 := by
          rw [open16_get_tail hi hi4]; exact List.getElem_mem _
        obtain ⟨cs', hcs', _, _, _, h2ck⟩ := openTail12_shape _ hmem
        rw [hcs'] at he
        exact two_clock_children_avoids_timed h2ck u c he
    · obtain ⟨c', _, rfl⟩ := List.mem_map.1 h2
      exact two_clock_children_avoids_timed (cs := [ckLf, T.node none [T.map clockMap c']])
        ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by simp,
          by simp [ckLf, T.leaf, cnt, cntL], by simp [cnt]⟩ u c he

private theorem prepend_one_label_opening {b : ℕ}
    {ys : List (T (Option (Fin 1)))} (legal : BadWL b ys)
    (shape : ∀ y ∈ ys, ∃ t c, y = timed (0 : Fin 1) t c)
    (hroom : b ≤ 17 + fgh 3 23) :
    ys.length < treeNumber 3 := by
  obtain ⟨pre, hp, hlen, hav⟩ := one_label_opening
  have htotal := prepend_disjoint_opening hp legal (by omega) fun s hs y hy he => by
    obtain ⟨u, c, rfl⟩ := shape y hy
    exact hav s hs u c he
  change pre.length + ys.length + 1 ≤ treeNumber 3 at htotal
  omega

/-! ## 7. Fast-growing dominance (`fgh 3`), main lower bound, and ordinal minimality -/

private def A_fgh (k : ℕ) : ℕ := fgh 3 (k + 8)
private def g_fgh (k : ℕ) : ℕ := sizeBound (runNorm (k + 1)) + 1

private theorem linear_le_pow (n : ℕ) : n + 4 ≤ 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ']; omega

private theorem sq_le_pow (n : ℕ) : (n + 4) ^ 2 ≤ 2 ^ (n + 4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 2 ^ (n + 1 + 4) = 2 * 2 ^ (n + 4) := by
      rw [show n + 1 + 4 = (n + 4) + 1 by omega, Nat.pow_succ']
    have hlin : 2 * (n + 4) + 1 ≤ (n + 4) ^ 2 := by nlinarith
    have hsq : (n + 1 + 4) ^ 2 = (n + 4) ^ 2 + (2 * (n + 4) + 1) := by ring
    omega

private theorem runNorm_le_pow (k : ℕ) : runNorm k ≤ 2 ^ ((k + 3) ^ 2) := by
  induction k with
  | zero => rw [runNorm]; decide
  | succ k ih =>
    rw [runNorm]; dsimp only [stepNorm]
    have hbase := base_le_runNorm k
    have hstep : (k + 2 + 2) * runNorm k + (k + 2) + 4 ≤ (k + 6) * runNorm k := by nlinarith
    have hfac : k + 6 ≤ 2 ^ (2 * k + 7) :=
      (Nat.lt_two_pow_self (n := 2 * k + 7)).le.trans' (by omega)
    have hexp : (k + 1 + 3) ^ 2 = (k + 3) ^ 2 + (2 * k + 7) := by ring
    calc (k + 2 + 2) * runNorm k + (k + 2) + 4
        ≤ (k + 6) * runNorm k := hstep
      _ ≤ 2 ^ (2 * k + 7) * 2 ^ ((k + 3) ^ 2) := Nat.mul_le_mul hfac ih
      _ = 2 ^ ((k + 1 + 3) ^ 2) := by rw [← Nat.pow_add, hexp, Nat.add_comm]

private theorem sizeBound_le_pow (n : ℕ) : sizeBound n ≤ 2 ^ (4 * (n + 4) ^ 2) := by
  induction n with
  | zero =>
    change 1 ≤ 2 ^ (4 * (0 + 4) ^ 2)
    exact Nat.one_le_two_pow
  | succ n ih =>
    change (n + 4) * (n + 4) * (n + 4) * (sizeBound n + 4) ≤ 2 ^ (4 * (n + 1 + 4) ^ 2)
    have hpos := sizeBound_pos n
    have h1 := linear_le_pow n
    have hcube : (n + 4) * (n + 4) * (n + 4) ≤ 2 ^ (3 * n + 6) := by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1
      have heq : 2 ^ (n + 2) * 2 ^ (n + 2) * 2 ^ (n + 2) = 2 ^ (3 * n + 6) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      exact hmul.trans_eq heq
    have hfive : 5 * ((n + 4) * (n + 4) * (n + 4)) ≤ 2 ^ (8 * n + 36) := by
      have h8 : 5 * 2 ^ (3 * n + 6) ≤ 2 ^ 3 * 2 ^ (3 * n + 6) := Nat.mul_le_mul_right _ (by decide)
      have h2 := (Nat.mul_le_mul_left 5 hcube).trans h8
      rw [← Nat.pow_add] at h2
      exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hsb : sizeBound n + 4 ≤ 5 * sizeBound n := by omega
    have hexp : 4 * (n + 1 + 4) ^ 2 = 4 * (n + 4) ^ 2 + (8 * n + 36) := by ring
    calc (n + 4) * (n + 4) * (n + 4) * (sizeBound n + 4)
        ≤ (n + 4) * (n + 4) * (n + 4) * (5 * sizeBound n) := Nat.mul_le_mul_left _ hsb
      _ = 5 * ((n + 4) * (n + 4) * (n + 4)) * sizeBound n := by ring
      _ ≤ 2 ^ (8 * n + 36) * 2 ^ (4 * (n + 4) ^ 2) := Nat.mul_le_mul hfive ih
      _ = 2 ^ (4 * (n + 1 + 4) ^ 2) := by rw [← Nat.pow_add, hexp, Nat.add_comm]

private theorem two_pow_le_fgh2 (n : ℕ) (hn : 1 ≤ n) : 2 ^ n ≤ fgh 2 n := by
  rw [fgh_two]; exact Nat.le_mul_of_pos_right _ hn

private theorem sixteen_sq_le_fgh2 : ∀ w : ℕ, 16 ≤ w → 16 * w ^ 2 ≤ fgh 2 w
  | 0, h => by omega
  | w + 1, h => by
    by_cases hw : w = 15
    · subst hw; rw [fgh_two]; decide
    · have ih := sixteen_sq_le_fgh2 w (by omega)
      rw [fgh_two] at ih ⊢
      rw [Nat.pow_succ' (m := 2) (n := w)]
      have hw16 : 16 ≤ w := by omega
      have hstep : 16 * (w + 1) ^ 2 ≤ 2 * (16 * w ^ 2) := by nlinarith
      have hmul : 2 * (2 ^ w * w) ≤ 2 * 2 ^ w * (w + 1) := by nlinarith
      exact hstep.trans ((Nat.mul_le_mul_left 2 ih).trans hmul)

private theorem fgh_room (k : ℕ) : 4 * (g_fgh k + k + 10) ≤ A_fgh k := by
  let x := k + 4
  have hx4 : 4 ≤ x := by omega
  have hf2x_ge : 16 ≤ fgh 2 x := by
    rw [fgh_two]
    have hp : 16 ≤ 2 ^ x := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hx4)
    nlinarith
  have hu : runNorm (k + 1) ≤ (fgh 2)^[2] x := by
    have h1 := runNorm_le_pow (k + 1)
    have hsq : (k + 1 + 3) ^ 2 ≤ fgh 2 x :=
      (sq_le_pow k).trans (two_pow_le_fgh2 x (by omega))
    exact h1.trans ((Nat.pow_le_pow_right (by decide) hsq).trans (two_pow_le_fgh2 _ (by omega)))
  let w := (fgh 2)^[2] x
  have hw16 : 16 ≤ w := hf2x_ge.trans (Nat.le_of_succ_le (fgh_infl 2 (fgh 2 x) (by omega)))
  have hxk : k + 10 ≤ w := by
    have h1 : x + 1 ≤ fgh 2 x := fgh_infl 2 x (by omega)
    have h2 : 2 * fgh 2 x ≤ w := by
      change 2 * fgh 2 x ≤ fgh 2 (fgh 2 x)
      conv_rhs => rw [fgh_two]
      have hp : 2 ≤ 2 ^ fgh 2 x := (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
      nlinarith
    omega
  have h4sq : 4 * (runNorm (k + 1) + 4) ^ 2 ≤ (fgh 2)^[3] x := by
    have hle : 4 * (runNorm (k + 1) + 4) ^ 2 ≤ 16 * w ^ 2 := by nlinarith
    exact hle.trans (sixteen_sq_le_fgh2 w hw16)
  have h3ge : 16 ≤ (fgh 2)^[3] x := hw16.trans (Nat.le_of_succ_le (fgh_infl 2 w (by omega)))
  have hsb : sizeBound (runNorm (k + 1)) ≤ (fgh 2)^[4] x := by
    have h1 := sizeBound_le_pow (runNorm (k + 1))
    exact h1.trans ((Nat.pow_le_pow_right (by decide) h4sq).trans (two_pow_le_fgh2 _ (by omega)))
  let z := (fgh 2)^[4] x
  have h3le4 : (fgh 2)^[3] x ≤ z := Nat.le_of_succ_le (fgh_infl 2 ((fgh 2)^[3] x) (by omega))
  have hz16 : 16 ≤ z := h3ge.trans h3le4
  have hwk : k + 10 ≤ z := hxk.trans ((Nat.le_of_succ_le (fgh_infl 2 w (by omega))).trans h3le4)
  have hfin : 4 * (g_fgh k + k + 10) ≤ (fgh 2)^[5] x := by
    change 4 * (sizeBound (runNorm (k + 1)) + 1 + k + 10) ≤ fgh 2 z
    rw [fgh_two]
    have hp : 16 ≤ 2 ^ z := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hm : 16 * z ≤ 2 ^ z * z := Nat.mul_le_mul_right z hp
    omega
  have hto3 : (fgh 2)^[5] x ≤ fgh 3 (k + 8) := by
    rw [fgh_succ]
    calc (fgh 2)^[5] x ≤ (fgh 2)^[5] (k + 8) := iter_mono_arg (fgh_mono 2) 5 (by dsimp [x]; omega)
      _ ≤ (fgh 2)^[k + 8] (k + 8) := iter_mono (fgh_infl 2) (by omega) (by omega)
  exact hfin.trans hto3

/-- The last clock block bounds the clock function evaluated at the entire Hardy output
under (G2), given an opening that accepts the clocked codes
at size budget `A_fgh k`. -/
private theorem clocked_lower_core {s : LimitSteps} (hstep : NormStep s)
    {r k x : ℕ} (hr : 1 ≤ r) (hk : 12 ≤ k) {a : Ordinal.{0}}
    (ha : a < collapse (weight * (r : Ordinal.{0})))
    (hnorm : norm a ≤ runNorm (k + 1)) (hx : x ≤ k)
    (opening : ∀ ys : List (T (Option (Fin r))), BadWL (A_fgh k) ys →
      (∀ y ∈ ys, ∃ t c, y = timed (⟨0, by omega⟩ : Fin r) t c) →
        ys.length < treeNumber (r + 2)) :
    A_fgh (hardy s a x) < treeNumber (r + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have ha_top : a < limitOrdinal := ha.trans (collapse_level_lt_top (m + 1))
  let stList := states s a x ++ [0]
  let xs := stList.map (psi m)
  have mon : Monotone A_fgh := fun _ _ h => fgh_mono 3 (by omega)
  have st := full_states_spec s a x
  obtain ⟨ys, legal, len, shape⟩ := clock_blocks_of_pair (timed (⟨0, by omega⟩ : Fin (m + 1)))
    (fun t c => by simp [timed, T.size, T.sizeL, size_map, Nat.add_assoc]) (timed_reflect _)
    g_fgh A_fgh mon fgh_room 12 (fun M h => clock_uniform M h) xs k (A_fgh k) hk le_rfl
    (fun j hj => by
      have hj' : j < stList.length := by simpa [xs] using hj
      have hst_top : stList[j] < limitOrdinal :=
        (st.2.2 _ (List.getElem_mem hj')).trans_lt ha_top
      have hst_norm : norm stList[j] ≤ runNorm ((k + 1) + j) :=
        full_states_norm_le hstep ha_top hnorm (by omega : x ≤ (k + 1) + 2) j hj'
      have hsz := psi_size_le m (runNorm (k + j + 1)) hst_top
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hst_norm)
      simpa only [xs, stList, List.getElem_map, g_fgh] using Nat.le_trans hsz (Nat.le_succ _))
    (fun i j hj hij => by
      have hj' : j < stList.length := by simpa [xs] using hj
      have hi' : i < stList.length := hij.trans hj'
      have hlt : stList[j] < stList[i] := List.pairwise_iff_getElem.1 st.2.1 i j hi' hj' hij
      have hcap : stList[i] < collapse (weight * ((m + 1 : ℕ) : Ordinal.{0})) :=
        (st.2.2 _ (List.getElem_mem hi')).trans_lt ha
      simpa only [xs, List.getElem_map] using psi_reflect m hcap hlt)
  have hs : hardy s a x < x + xs.length := by
    simpa only [xs, stList, List.length_map] using st.1
  have shape' : ∀ y ∈ ys, ∃ t c, y = timed ⟨0, by omega⟩ t c := by
    intro y hy; obtain ⟨t, _, c, h⟩ := shape y hy; exact ⟨t, c, h⟩
  have hx_half : x ≤ A_fgh k / 2 := by have := fgh_room k; omega
  have hlen := (mon (hs.le.trans (Nat.add_le_add_right hx_half xs.length))).trans
    (len (by simp [xs, stList]))
  have htotal := opening ys legal shape'
  omega


/-- Lower-bound simulation under (G2) with the mixed opening. Its hypothesis
`f_3(k + 8) ≤ TREE(r + 1) + 2` implies `k ≤ TREE(r + 1)`, so Proposition 6.8 contains it. -/
theorem clocked_lower_below {s : LimitSteps} (hstep : NormStep s)
    {r k x : ℕ} (hr : 2 ≤ r) (hk : 12 ≤ k) {a : Ordinal.{0}}
    (ha : a < collapse (weight * (r : Ordinal.{0})))
    (hnorm : norm a ≤ runNorm (k + 1)) (hx : x ≤ k)
    (hopen : fgh 3 (k + 8) ≤ treeNumber (r + 1) + 2) :
    fgh 3 (hardy s a x + 8) < treeNumber (r + 2) :=
  clocked_lower_core hstep (by omega) hk ha hnorm hx fun _ legal shape => by
    have := prepend_mixed_opening hr legal shape hopen
    omega

/-- Amplified simulation under (G2) for Hardy inputs up to `TREE(r + 1)` (Proposition 6.8). -/
theorem clocked_lower_below_amp {s : LimitSteps} (hstep : NormStep s)
    {r k x : ℕ} (hr : 2 ≤ r) (hk : 12 ≤ k) {a : Ordinal.{0}}
    (ha : a < collapse (weight * (r : Ordinal.{0})))
    (hnorm : norm a ≤ runNorm (k + 1)) (hx : x ≤ k) (hkT : k ≤ treeNumber (r + 1)) :
    fgh 3 (hardy s a x + 8) < treeNumber (r + 2) :=
  clocked_lower_core hstep (by omega) hk ha hnorm hx fun _ legal shape =>
    prepend_amplified_opening hr legal shape (by
      have := fgh_mono 3 (show k + 8 ≤ treeNumber (r + 1) + 8 by omega)
      unfold A_fgh
      omega)

/-- Unified trace simulation below `Θ_r` for any `GoodFS` fundamental-sequence system. -/
theorem lower_below_of_goodFS {s : LimitSteps} (hs : GoodFS s)
    {r k x : ℕ} (hr : 2 ≤ r) (hk : 12 ≤ k) {a : Ordinal.{0}}
    (ha : a < collapse (weight * (r : Ordinal.{0})))
    (hnorm : norm a ≤ runNorm (k + 1)) (hx : x ≤ k)
    (hopen : fgh 3 (k + 8) ≤ treeNumber (r + 1) + 2) :
    hardy s a x < treeNumber (r + 2) := by
  have hlarge := fgh_room (hardy s a x)
  have hclock := clocked_lower_below hs.norm_step hr hk ha hnorm hx hopen
  change A_fgh (hardy s a x) < _ at hclock
  omega

private theorem clocked_level_below {s : LimitSteps} (hstep : NormStep s)
    {r k x : ℕ} (hr : 2 ≤ r) (hk : 12 ≤ k) (hx : x ≤ k)
    (hopen : A_fgh k ≤ treeNumber (r + 1) + 2) :
    A_fgh (hardy s (collapse (weight * (r : Ordinal.{0}))) x) < treeNumber (r + 2) := by
  obtain ⟨hlim, hnorm⟩ := positive_level_bracket hstep (by omega : 1 ≤ r) (by omega : x ≤ k + 2)
  rw [hardy_limit _ hlim]
  exact clocked_lower_below hstep hr hk (s.lt _ hlim x) hnorm hx hopen

/-- The diagonal lower bound (6.3) uses only the top row (G1) and norm control (G2). -/
theorem clocked_endpoint {s : LimitSteps}
    (htop : ∀ n : ℕ, s.bracket limitOrdinal n = collapse (weight * n))
    (hstep : NormStep s) {n : ℕ} (hn : 2 ≤ n) :
    fgh 3 (hardy s limitOrdinal n + 8) < treeNumber (n + 2) := by
  rw [hardy_limit _ (eps_limit top_epsilon), htop]
  apply clocked_level_below hstep hn (k := n + 10) (by omega) (by omega)
  have hf := treeNumber_ge_fgh3 (n := n + 1) (by omega)
  have hmono : A_fgh (n + 10) ≤ fgh 3 (n + 1 + 18) := fgh_mono 3 (by omega)
  omega

/-- Level bound after the amplified opening, for any input `x ≤ k ≤ TREE(r + 1)`. -/
private theorem clocked_level_below_amp {s : LimitSteps} (hstep : NormStep s)
    {r k x : ℕ} (hr : 2 ≤ r) (hk : 12 ≤ k) (hx : x ≤ k) (hkT : k ≤ treeNumber (r + 1)) :
    A_fgh (hardy s (collapse (weight * (r : Ordinal.{0}))) x) < treeNumber (r + 2) := by
  obtain ⟨hlim, hnorm⟩ := positive_level_bracket hstep (by omega : 1 ≤ r) (by omega : x ≤ k + 2)
  rw [hardy_limit _ hlim]
  exact clocked_lower_below_amp hstep hr hk (s.lt _ hlim x) hnorm hx hkT

/-- **Small Veblen Ordinal (`Θ₁`) lower bound for `TREE(3)` under `(G2)`.**
Using the 16-tree two-label opening plus the `14`-controlled one-label clock block,
`f₃(H^s_{Θ₁}(x) + 8) < TREE(3)` holds for every input `x ≤ 15` (and in particular at
`x = TREE(2) = 3`). -/
theorem clocked_lower_three {s : LimitSteps} (hstep : NormStep s)
    {x : ℕ} (hx : x ≤ 15) :
    fgh 3 (hardy s (collapse (weight * (1 : Ordinal.{0}))) x + 8) < treeNumber 3 := by
  obtain ⟨hlim, hnorm⟩ := positive_level_bracket hstep (i := 1) (k := 15) (x := x)
    le_rfl (by omega)
  rw [← Nat.cast_one, hardy_limit _ hlim]
  exact clocked_lower_core hstep (r := 1) (k := 15) le_rfl (by decide)
    (s.lt _ hlim x) hnorm hx fun _ legal shape =>
      prepend_one_label_opening legal shape (by change fgh 3 23 ≤ 17 + fgh 3 23; omega)

/-- Direct `Θ₁ = SVO` lower bound for `TREE(3)` at every input `x ≤ 15` under `(G2)`. -/
theorem level_lt_TREE_three_of_norm_step {s : LimitSteps} (hstep : NormStep s)
    {x : ℕ} (hx : x ≤ 15) :
    hardy s (collapse (weight * (1 : Ordinal.{0}))) x < treeNumber 3 := by
  have h := clocked_lower_three hstep hx
  have hroom := fgh_room (hardy s (collapse (weight * (1 : Ordinal.{0}))) x)
  change A_fgh _ < _ at h
  omega

/-- **One Hardy step below the next value of `TREE`.** For every `r ≥ 1` (including `r = 1`,
`TREE(3)` at `Θ₁ = SVO`), every input up to `TREE(r + 1)` keeps the Hardy function at `Θ_r`
below `TREE(r + 2)` under `(G2)`. -/
theorem level_lt_TREE_of_le_TREE_succ_of_norm_step {s : LimitSteps} (hstep : NormStep s)
    {r x : ℕ} (hr : 1 ≤ r) (hx : x ≤ treeNumber (r + 1)) :
    hardy s (collapse (weight * (r : Ordinal.{0}))) x < treeNumber (r + 2) := by
  rcases hr.eq_or_lt with rfl | hr2
  · rw [treeNumber_two] at hx
    simpa only [Nat.cast_one] using level_lt_TREE_three_of_norm_step hstep (by omega)
  · have hT := treeNumber_ge_fgh3 (n := r + 1) (by omega)
    have h := clocked_level_below_amp hstep hr2 (k := treeNumber (r + 1)) (by omega) hx le_rfl
    have hroom := fgh_room (hardy s (collapse (weight * (r : Ordinal.{0}))) x)
    omega

theorem level_lt_TREE_of_le_TREE_succ_of_goodFS {s : LimitSteps} (hs : GoodFS s)
    {r x : ℕ} (hr : 1 ≤ r) (hx : x ≤ treeNumber (r + 1)) :
    hardy s (collapse (weight * (r : Ordinal.{0}))) x < treeNumber (r + 2) :=
  level_lt_TREE_of_le_TREE_succ_of_norm_step hs.norm_step hr hx

/-- **One Hardy step below the next value of `TREE`** for the canonical fundamental sequences
(for every `r ≥ 1`, including `r = 1`, `TREE(3)`). -/
theorem level_lt_TREE_of_le_TREE_succ {r x : ℕ} (hr : 1 ≤ r) (hx : x ≤ treeNumber (r + 1)) :
    hardy semSteps (collapse (weight * (r : Ordinal.{0}))) x < treeNumber (r + 2) :=
  level_lt_TREE_of_le_TREE_succ_of_goodFS semSteps_goodFS hr hx

/-- Main lower bound for arguments at least two under any `GoodFS` system. -/
theorem lower_ge_two_of_goodFS {s : LimitSteps} (hs : GoodFS s) {n : ℕ} (hn : 2 ≤ n) :
    hardy s limitOrdinal n < treeNumber (n + 2) := by
  have h := clocked_endpoint hs.top hs.norm_step hn
  change A_fgh (hardy s limitOrdinal n) < _ at h
  have := fgh_room (hardy s limitOrdinal n)
  omega

/-- Two-sided adjacent-input sandwich for any `GoodFS` fundamental-sequence system (`n ≥ 4`). -/
theorem main_of_goodFS {s : LimitSteps} (hs : GoodFS s) {n : ℕ} (hn : 4 ≤ n) :
    hardy s limitOrdinal (n - 2) < treeNumber n ∧ treeNumber n < hardy s limitOrdinal (n - 1) :=
  ⟨by simpa only [show n - 2 + 2 = n by omega] using lower_ge_two_of_goodFS hs (by omega : 2 ≤ n - 2),
   treeNumber_lt_hardy_pred_of_goodFS hs (by omega)⟩

/-- Main lower bound for arguments at least two. -/
theorem lower_ge_two {n : ℕ} (hn : 2 ≤ n) :
    hardy semSteps limitOrdinal n < treeNumber (n + 2) :=
  lower_ge_two_of_goodFS semSteps_goodFS hn

/-- **Main Lower Bound** for all `i : ℕ`: `H_Λ(i) < TREE(i + 2)`. -/
theorem hardy_lt_TREE_add_two (i : ℕ) : hardy semSteps limitOrdinal i < treeNumber (i + 2) := by
  match i with
  | 0 => simp only [Nat.zero_add, sem_endpoint_zero, treeNumber_two]; decide
  | 1 =>
    rw [sem_endpoint_one]
    exact (by decide : 2 < 3).trans_le (treeNumber_two ▸ treeNumber_le_succ 2)
  | k + 2 => exact lower_ge_two (by omega)

/-- Exact threshold characterization of the lower bound: `H_Λ(n - 2) < TREE(n) ↔ 2 ≤ n`. -/
theorem hardy_lower_iff (n : ℕ) :
    hardy semSteps limitOrdinal (n - 2) < treeNumber n ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra! small
    interval_cases n <;> simp_all [sem_endpoint_zero, treeNumber_zero, treeNumber_one]
  · intro h
    simpa only [Nat.sub_add_cancel h] using hardy_lt_TREE_add_two (n - 2)

/-- Main two-sided sandwich for `n ≥ 3`: `H_Λ(n - 2) < TREE(n) < H_Λ(n - 1)`. -/
theorem hardy_sandwich {n : ℕ} (hn : 3 ≤ n) :
    hardy semSteps limitOrdinal (n - 2) < treeNumber n ∧
      treeNumber n < hardy semSteps limitOrdinal (n - 1) :=
  ⟨(hardy_lower_iff n).2 (by omega), treeNumber_lt_hardy_pred hn⟩

private theorem fgh_le_hardy_endpoint {s : LimitSteps} (hs : GoodFS s)
    (m n : ℕ) (hn : 2 * m + 2 ≤ n) :
    fgh m (n + 1) ≤ hardy s limitOrdinal n := by
  let b := collapse (weight * (n : Ordinal.{0}))
  have hn1 : 1 ≤ n := by omega
  have he : ω ^ b = b := by
    simpa only [Nat.sub_add_cancel hn1] using collapse_level_eps (n - 1)
  have hb_top : b < limitOrdinal := collapse_level_lt_top n
  have hω : ω < b := by simpa only [opow_one] using eps_opow_lt he (eps_one_lt he)
  have ht_lt : ω ^ (m : Ordinal.{0}) < b :=
    eps_opow_lt he ((natCast_lt_omega0 m).trans hω)
  have ht_norm : norm (ω ^ (m : Ordinal.{0})) ≤ n := by
    have h := norm_omega_pow m
    split_ifs at h <;> omega
  obtain ⟨y, hy, hgo⟩ := hs.hit_norm hb_top ht_lt ht_norm
  rw [hardy_limit _ (eps_limit top_epsilon), hs.top, hgo, hardy_omega_pow_of_goodFS hs m y]
  exact fgh_mono m (by omega : n + 1 ≤ y)

private theorem level_lt_TREE_small_input {r x : ℕ} (hr : 2 ≤ r) (hx : x ≤ 12) :
    hardy semSteps (collapse (weight * (r : Ordinal.{0}))) x < treeNumber (r + 2) := by
  have hf := treeNumber_ge_fgh3 (n := r + 1) (by omega)
  have hmono : A_fgh 12 ≤ fgh 3 (r + 1 + 18) := fgh_mono 3 (by omega)
  have hclock := clocked_level_below semSteps_goodFS.norm_step hr (k := 12) (by decide) hx (by omega)
  have hsize := fgh_room (hardy semSteps (collapse (weight * (r : Ordinal.{0}))) x)
  omega

/-- Two fewer labels leave every input through `H_Λ(n-3)` below `TREE(n)`. -/
theorem level_lt_TREE_window {n x : ℕ} (hn : 3 ≤ n) (hx : x ≤ hardy semSteps limitOrdinal (n - 3)) :
    hardy semSteps (collapse (weight * ((n - 2 : ℕ) : Ordinal.{0}))) x < treeNumber n := by
  by_cases hthree : n = 3
  · subst n
    have hx1 : x ≤ 1 := by simpa [sem_endpoint_zero] using hx
    have htree := treeNumber_ge_fgh3 (n := 3) (by decide)
    interval_cases x
    · have hlim := eps_limit (collapse_level_eps 0)
      rw [hardy_limit _ hlim, sem_level 0 0]
      simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero]
      have hone : collapse 1 = ω ^ ((1 : ℕ) : Ordinal.{0}) := by
        simpa only [Nat.cast_one] using collapse_nat 1
      rw [hone, finite_power_eval 1, fgh_one]
      omega
    · rw [hardy_level_one]
      omega
  let r := n - 2
  have hr : 2 ≤ r := by omega
  suffices hardy semSteps (collapse (weight * (r : Ordinal.{0}))) x < treeNumber (r + 2) by
    simpa only [show r + 2 = n by omega] using this
  by_cases hsmall : x ≤ 12
  · exact level_lt_TREE_small_input hr hsmall
  have hn5 : 5 ≤ n := by
    by_contra! h
    obtain rfl : n = 4 := by omega
    simp [sem_endpoint_one] at hx
    omega
  have hopen := clocked_endpoint sem_top semSteps_goodFS.norm_step (n := n - 3) (by omega)
  change A_fgh (hardy semSteps limitOrdinal (n - 3)) < _ at hopen
  rw [show n - 3 + 2 = r + 1 by omega] at hopen
  have hclock := clocked_level_below semSteps_goodFS.norm_step hr
    (by omega : 12 ≤ hardy semSteps limitOrdinal (n - 3)) hx (by omega)
  have hsize := fgh_room (hardy semSteps (collapse (weight * (r : Ordinal.{0}))) x)
  omega

/-- `TREE(n-2)` also works as an input bound, including the exceptional input `3` at `n = 4`. -/
theorem level_lt_TREE_of_le_two_labels_back {n x : ℕ} (hn : 3 ≤ n) (hx : x ≤ treeNumber (n - 2)) :
    hardy semSteps (collapse (weight * ((n - 2 : ℕ) : Ordinal.{0}))) x < treeNumber n := by
  rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | hn5
  · exact level_lt_TREE_window (by decide) (by simpa [treeNumber_one, sem_endpoint_zero] using hx)
  · have hx3 : x ≤ 3 := by simpa [treeNumber_two] using hx
    exact level_lt_TREE_small_input (r := 2) (by decide) (by omega)
  · apply level_lt_TREE_window hn
    have h := treeNumber_lt_hardy_pred (n := n - 2) (by omega)
    simpa only [show n - 2 - 1 = n - 3 by omega] using hx.trans h.le

/-- Ordinal minimality at inputs up to the endpoint value three arguments earlier,
for any `GoodFS` fundamental-sequence system. -/
theorem below_limitOrdinal_lt_TREE_window_of_goodFS {s : LimitSteps} (hs : GoodFS s)
    {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ≤ hardy s limitOrdinal (n - 3),
      hardy s α x < treeNumber n := by
  obtain ⟨r₀, hr₀⟩ := sem_cofinal le_rfl (eps_limit top_epsilon) hα
  rw [sem_top] at hr₀
  refine ⟨max (r₀ + 4) (norm α + 20), fun n hn x hx => ?_⟩
  let r := n - 2
  let k := hardy s limitOrdinal (n - 3)
  have hr : 2 ≤ r := by omega
  have ht := sem_strictMono le_rfl (eps_limit top_epsilon) (show r₀ < r by omega)
  rw [sem_top, sem_top] at ht
  have hk := fgh_le_hardy_endpoint hs 0 (n - 3) (by omega)
  change n - 3 + 1 + 1 ≤ k at hk
  have hnorm := base_le_runNorm (k + 1)
  have hopen := clocked_endpoint hs.top hs.norm_step (n := n - 3) (by omega)
  change A_fgh k < _ at hopen
  rw [show n - 3 + 2 = r + 1 by omega] at hopen
  have res := lower_below_of_goodFS hs hr (k := k) (by omega) (hr₀.trans ht) (by omega) hx (by
    change A_fgh k ≤ _
    omega)
  simpa only [show r + 2 = n by omega] using res

/-- Ordinal minimality at inputs up to the endpoint value three arguments earlier. -/
theorem below_limitOrdinal_lt_TREE_window {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ≤ hardy semSteps limitOrdinal (n - 3),
      hardy semSteps α x < treeNumber n :=
  below_limitOrdinal_lt_TREE_window_of_goodFS semSteps_goodFS hα

/-- Every fixed finite composition below `Λ` is eventually below every fixed shift of `H_Λ`
for any `GoodFS` fundamental-sequence system. -/
theorem finite_composition_lt_endpoint_of_goodFS {s : LimitSteps} (hs : GoodFS s)
    (l : List Ordinal.{0}) (hlt : ∀ α ∈ l, α < limitOrdinal) (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, l.foldr (fun α y => hardy s α y) n <
        hardy s limitOrdinal (n - c) := by
  induction l generalizing c with
  | nil =>
    refine ⟨2 * c + 6, fun n hn => ?_⟩
    have h := fgh_le_hardy_endpoint hs 1 (n - c) (by omega)
    rw [fgh_one] at h
    simpa only [List.foldr_nil] using (show n < hardy s limitOrdinal (n - c) by omega)
  | cons a as ih =>
    obtain ⟨N, hN⟩ := below_limitOrdinal_lt_TREE_window_of_goodFS hs (hlt a (by simp))
    obtain ⟨M, hM⟩ := ih (fun α h => hlt α (by simp [h])) (c + 2)
    refine ⟨max M (N + c + 5), fun n hn => ?_⟩
    have hprior := hM n (by omega)
    rw [show n - (c + 2) = n - c + 1 - 3 by omega] at hprior
    have hbelow := hN (n - c + 1) (by omega) _ hprior.le
    have hupper := treeNumber_lt_hardy_pred_of_goodFS hs (n := n - c + 1) (by omega)
    rw [show n - c + 1 - 1 = n - c by omega] at hupper
    exact hbelow.trans hupper

/-- Every fixed finite composition below `Λ` is eventually below every fixed shift of `H_Λ`. -/
theorem finite_composition_lt_endpoint (l : List Ordinal.{0}) (hlt : ∀ α ∈ l, α < limitOrdinal) (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, l.foldr (fun α y => hardy semSteps α y) n <
        hardy semSteps limitOrdinal (n - c) :=
  finite_composition_lt_endpoint_of_goodFS semSteps_goodFS l hlt c

/-- The finite-hierarchy input bound follows by specializing to a one-element composition. -/
theorem below_limitOrdinal_lt_TREE {α : Ordinal.{0}} (hα : α < limitOrdinal) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ≤ hardy semSteps (ω ^ (d : Ordinal.{0})) n,
      hardy semSteps α x < treeNumber n := by
  obtain ⟨N, hN⟩ := below_limitOrdinal_lt_TREE_window hα
  obtain ⟨M, hM⟩ := finite_composition_lt_endpoint [ω ^ (d : Ordinal.{0})] (by
    simpa using finite_power_lt_top d) 3
  exact ⟨max N M, fun n hn x hx => hN n (by omega) x (hx.trans (hM n (by omega)).le)⟩

end
end TreeLean.Semantic
