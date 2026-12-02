import TreeLean.Semantic.Upper
import TreeLean.Semantic.Cofinal
import TreeLean.Semantic.Countermodel
import TreeLean.Proof.OneLabelClock

/-!
# Syntax-free Hardy lower bound `H_Λ(n - 2) < TREE(n)` and ordinal minimality

This module completes the Zero-Syntax lower bound directly on `Ordinal.{0}`, eliminating
`Codes.VT`, `stripZeros` on syntax trees, `PrincipalClause`, `Correction`, `exists_normal_name`,
and all combinatorial case splits (`i = 2` vs `i ≥ 3` and `3 ≤ n ≤ 12` vs `n ≥ 13`):

1. **Quadratic One-Step Norm Bound** (`norm_sem_bracket_le`): using the *same* intrinsic ordinal
   norm `norm` from `Clauses.lean`/`Norm.lean`, every limit ordinal `α < Λ` and `x : ℕ` satisfies
   `norm (semSteps.bracket α x) ≤ stepNorm (norm α) x := (norm α + 4) * (norm α + x + 4)`.
2. **Direct Ordinal-to-Tree Valuation & Compiler** (`valT`, `psi`): `psi k : Ordinal.{0} → T (Fin (k + 1))`
   compiles ordinals in `[0, Θ_{k+1})` directly by well-founded recursion on `Ordinal.{0}`,
   strictly preserving order under `valT` (`psi_strictMono`) with `(psi k α).size ≤ sizeBound (norm α)`.
3. **Uniform Opening & Main Theorems** (`hardy_lt_TREE_add_two`, `below_limitOrdinal_lt_TREE`):
   prepending `n - 3` fresh leaves to the 12-tree `TREE(3)` clock sequence yields
   `fgh 4 (n + 26) ≤ treeNumber n` for *all* `n ≥ 3` uniformly, and a single mixed data+clock
   opening of length `treeNumber (r + 1) + 1` handles *all* `r ≥ 2` without splitting `r = 2` vs `r ≥ 3`.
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

theorem norm_collapse_level (n : ℕ) : norm (collapse (weight * (n : Ordinal.{0}))) = 2 := by
  cases n with
  | zero => simp [collapse_zero, norm_one]
  | succ q =>
    have hlt : weight * ((q + 1 : ℕ) : Ordinal.{0}) < endpoint :=
      mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos ω (Omega_pos goodOmega_omegaOne))
    have hm : (weight * ((q + 1 : ℕ) : Ordinal.{0})) % weight < big ^ 0 := by
      rw [Ordinal.mul_mod, pow_zero]; exact zero_lt_one
    rw [norm_collapse hlt hm]
    simp

private theorem norm_collapse_le_of_digits {ζ : Ordinal.{0}} (hζ : ζ < endpoint)
    {m M : ℕ} (hM1 : 1 ≤ M) (hm : ζ % weight < big ^ m) (hmM : m ≤ M + 1)
    (hdig : ∀ j < m, norm (dig big j ζ) ≤ M) :
    norm (collapse ζ) ≤ M + 1 := by
  rw [norm_collapse hζ hm]
  have hsup : (Finset.range m).sup (normDigFn ζ) ≤ M := by
    refine Finset.sup_le fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.1 hj
    have hd := hdig j hj_lt
    unfold normDigFn; dsimp only
    split_ifs <;> omega
  omega

/-- Quadratic one-step budget for `norm (semSteps.bracket α x)`. -/
def stepNorm (k x : ℕ) : ℕ := (k + 4) * (k + x + 4)

theorem stepNorm_mono {k₁ k₂ x₁ x₂ : ℕ} (hk : k₁ ≤ k₂) (hx : x₁ ≤ x₂) :
    stepNorm k₁ x₁ ≤ stepNorm k₂ x₂ :=
  Nat.mul_le_mul (by omega) (by omega)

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

private theorem norm_dig_collapse_le {ξ : Ordinal.{0}} (hξ : ξ < endpoint) (j : ℕ) :
    norm (dig big j ξ) ≤ norm (collapse ξ) := by
  have hk2 := norm_collapse_ge_two hξ
  rcases norm_collapse_digit hξ j with hlt | ⟨h1, _⟩
  · omega
  · rw [h1, norm_one]; omega

private theorem norm_multiple_step_le {U : Multiple} (hu : U.valid) {g z : Ordinal.{0}}
    (hg : g < big) (hξ : U.value + g < endpoint) (hz_big : z < big)
    (hz_norm : norm z ≤ norm (collapse (U.value + g)) + 1)
    (hc_rec : ∀ c < collapse (U.value + g), IsSuccLimit c → norm c < norm (collapse (U.value + g)) →
      ∀ x, norm (semSteps.bracket c x) ≤ stepNorm (norm c) x)
    (x : ℕ) :
    norm (U.step semSteps (Set.Iic endpoint) collapse collapse g z x) ≤
      stepNorm (norm (collapse (U.value + g))) x := by
  set k := norm (collapse (U.value + g))
  have hk2 : 2 ≤ k := norm_collapse_ge_two hξ
  have hmod_ξ : (U.value + g) % weight < big ^ k := norm_collapse_degree hξ
  have hU_lt : U.value < endpoint := (le_self_add : U.value ≤ U.value + g).trans_lt hξ
  cases U with
  | level q =>
    cases q with
    | zero =>
      simp only [Multiple.step]
      have hmul := norm_mul_nat_le z x
      have hroom : x * (k + 1) + 1 ≤ (k + 4) * (k + x + 4) := by nlinarith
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
      exact norm_dig_collapse_le hξ j
    by_cases pr : ∃ v, c = v + 1
    · simp only [Multiple.step, dite_eq_left pr]
      let v := pr.choose
      have hv_eq : c = v + 1 := pr.choose_spec
      have hv_big : v < big := (lt_add_one v).trans (hv_eq ▸ hc_big)
      have hv_norm : norm v ≤ k := by
        have hlt_v : norm v < norm c := hv_eq ▸ norm_lt_succ v
        have hc_norm : norm c ≤ k := hd_c ▸ norm_dig_collapse_le hξ (d + 1)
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
      have hroom : k + x + 1 ≤ (k + 4) * (k + x + 4) := by nlinarith
      exact hlast.trans hroom
    · simp only [Multiple.step, dite_eq_right pr]
      have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hc_pos.ne' pr
      have hc_α : c < collapse ((Multiple.digit V d c).value + g) := by
        have h0 := ((collapse_isLeast hξ.le).1.2.2.1.2.2.2 (d + 1)).1
        rwa [hd_c] at h0
      have hc_norm_lt : norm c < k := by
        rcases norm_collapse_digit hξ (d + 1) with hlt | ⟨h1, _⟩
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
        have hsub : (k - 1 + 4) * (k - 1 + x + 4) + 1 ≤ (k + 4) * (k + x + 4) := by
          obtain ⟨k', hk'⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
          rw [hk']
          change (k' + 1 + 4) * (k' + 1 + x + 4) + 1 ≤ (k' + 2 + 4) * (k' + 2 + x + 4)
          nlinarith
        have hlin : k + 2 ≤ (k + 4) * (k + x + 4) := by nlinarith
        omega
      exact hcol.trans hroom

/-- **Quadratic One-Step Norm Bound** on `[0, Λ)`: for every limit ordinal `α < Λ` and `x : ℕ`,
`norm (semSteps.bracket α x) ≤ stepNorm (norm α) x`. -/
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
      have hk2 : 2 ≤ k := norm_collapse_ge_two hξ₀_lt
      have hmod_ξ : (U.value + g) % weight < big ^ k := norm_collapse_degree hξ₀_lt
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
          have hg_norm : norm g ≤ k := hd0 ▸ norm_dig_collapse_le hξ₀_lt 0
          omega
        have hz_norm : norm (collapse (U.value + v)) ≤ k + 1 := by
          refine norm_collapse_le_of_digits harg_v (by omega)
            (multiple_mod_add_lt_pow (by omega) hg hv_big hmod_ξ) (by omega) fun j _ => ?_
          by_cases hj0 : j = 0
          · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hv_big]; exact hv_norm
          · rw [dig_add_small_pos (big_dvd_multiple hu) hv_big (by omega),
              ← dig_add_small_pos (big_dvd_multiple hu) hg (by omega)]
            exact norm_dig_collapse_le hξ₀_lt j
        exact norm_multiple_step_le hu hg hξ₀_lt (collapse_countable _ harg_v.le) hz_norm hrec x
      · by_cases hz0 : g = 0
        · simp only [principalStep, dite_eq_right pr, ite_eq_left hz0]
          exact norm_multiple_step_le hu hg hξ₀_lt (Omega_pos goodOmega_omegaOne)
            (by rw [norm_zero]; omega) hrec x
        · by_cases hfx : Fixed (Set.Iic endpoint) collapse (U.value + g) U.value g
          · simp only [principalStep, dite_eq_right pr, ite_eq_right hz0, ite_eq_left hfx]
            have hg_norm : norm g ≤ k + 1 :=
              (hd0 ▸ norm_dig_collapse_le hξ₀_lt 0).trans (Nat.le_succ k)
            exact norm_multiple_step_le hu hg hξ₀_lt hg hg_norm hrec x
          · simp only [principalStep, dite_eq_right pr, ite_eq_right hz0, ite_eq_right hfx,
              Multiple.step]
            have hg_lim : IsSuccLimit g := limit_of_ne_zero_succ hz0 pr
            have hg_α : g < collapse (U.value + g) := by
              have h0 := ((collapse_isLeast hξ₀_lt.le).1.2.2.1.2.2.2 0).1
              rwa [hd0] at h0
            have hg_norm_lt : norm g < k := by
              rcases norm_collapse_digit hξ₀_lt 0 with hlt | ⟨h1, _⟩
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
                have := norm_dig_collapse_le hξ₀_lt j; dsimp [M]; omega
            have hroom : M + 1 ≤ stepNorm k x := by
              dsimp only [M, stepNorm]
              have hsub : (k - 1 + 4) * (k - 1 + x + 4) + 1 ≤ (k + 4) * (k + x + 4) := by
                obtain ⟨k', hk'⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
                rw [hk']
                change (k' + 1 + 4) * (k' + 1 + x + 4) + 1 ≤ (k' + 2 + 4) * (k' + 2 + x + 4)
                nlinarith
              have hlin : k + 1 ≤ (k + 4) * (k + x + 4) := by nlinarith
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
      have hd_pos : 1 ≤ norm (ω ^ d) := norm_pos _
      have hr_norm_lt : norm r ≤ norm α - 1 := by omega
      have hih_r : norm (semSteps.bracket r x) ≤ stepNorm (norm α - 1) x :=
        (ih r hr_lt_α (hr_lt_α.trans hα) hr_lim x).trans (stepNorm_mono hr_norm_lt le_rfl)
      have hadd := norm_add_le (ω ^ d) (semSteps.bracket r x)
      have hk1 : 1 ≤ norm α := norm_pos α
      obtain ⟨k', hk'_eq⟩ : ∃ k', norm α = k' + 1 := ⟨norm α - 1, by omega⟩
      have hroom : norm (ω ^ d) + stepNorm k' x ≤ stepNorm (k' + 1) x := by
        have hd_le : norm (ω ^ d) ≤ k' + 1 := by omega
        dsimp only [stepNorm]; nlinarith
      rw [hk'_eq] at hih_r ⊢
      simp only [Nat.add_sub_cancel] at hih_r
      omega

/-! ## 2. Trace states and cumulative `norm` budget along a Hardy run -/

/-- Nonterminal states along the Hardy computation from `(a, n)`. -/
def states (s : LimitSteps) (a : Ordinal.{0}) : ℕ → List Ordinal.{0} :=
  a.limitRecOn (motive := fun _ => ℕ → List Ordinal.{0}) (fun _ => [])
    (fun b f n => (b + 1) :: f (n + 1))
    (fun b hb ih n => b :: ih _ (s.lt b hb n) n)

theorem states_spec (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) :
    hardy s a n ≤ n + (states s a n).length ∧ (states s a n).Pairwise (· > ·) ∧
    ∀ b ∈ states s a n, b ≤ a := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simp [states]
  | add_one a ih =>
    obtain ⟨hh, hp, hb⟩ := ih (n + 1)
    simp only [states, limitRecOn_add_one] at *
    rw [hardy_succ]
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using hh,
      List.pairwise_cons.2 ⟨fun b h => (hb b h).trans_lt (lt_add_one a), hp⟩, ?_⟩
    intro b h; rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · exact (hb b h).trans (lt_add_one a).le
  | limit a hl ih =>
    obtain ⟨hh, hp, hb⟩ := ih _ (s.lt a hl n) n
    simp only [states, limitRecOn_limit _ _ _ _ hl] at *
    rw [hardy_limit s hl]
    refine ⟨hh.trans (Nat.add_le_add_left (Nat.le_succ _) _),
      List.pairwise_cons.2 ⟨fun b h => (hb b h).trans_lt (s.lt a hl n), hp⟩, ?_⟩
    intro b h; rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · exact (hb b h).trans (s.lt a hl n).le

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

theorem states_norm_le {a : Ordinal.{0}} (ha : a < limitOrdinal) :
    ∀ {x m : ℕ}, norm a ≤ runNorm m → x ≤ m + 2 →
      ∀ j (hj : j < (states semSteps a x).length),
        norm ((states semSteps a x)[j]) ≤ runNorm (m + j) := by
  induction a using Ordinal.limitRecOn with
  | zero => intro _ _ _ _ j hj; simp [states] at hj
  | add_one b ih =>
    intro x m hnorm hx j hj
    have heq := states_add_one semSteps b x
    cases j with
    | zero => simp [heq, hnorm]
    | succ j =>
      have hb_lt : b < limitOrdinal := (lt_add_one b).trans ha
      have hb_norm : norm b ≤ runNorm (m + 1) :=
        (norm_lt_succ b).le.trans (hnorm.trans (runNorm_mono (Nat.le_succ m)))
      have hj' : j < (states semSteps b (x + 1)).length := by rw [heq] at hj; simpa using hj
      simpa only [heq, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using
        ih hb_lt hb_norm (by omega : x + 1 ≤ (m + 1) + 2) j hj'
  | limit b hb ih =>
    intro x m hnorm hx j hj
    have heq := states_limit semSteps hb x
    cases j with
    | zero => simp [heq, hnorm]
    | succ j =>
      have hsb_lt : semSteps.bracket b x < limitOrdinal := (semSteps.lt b hb x).trans ha
      have hsb_norm : norm (semSteps.bracket b x) ≤ runNorm (m + 1) :=
        (norm_sem_bracket_le ha hb x).trans (stepNorm_mono hnorm hx)
      have hj' : j < (states semSteps (semSteps.bracket b x) x).length := by
        rw [heq] at hj; simpa using hj
      simpa only [heq, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using
        ih (semSteps.bracket b x) (semSteps.lt b hb x) hsb_lt hsb_norm
          (by omega : x ≤ (m + 1) + 2) j hj'

/-! ## 3. Direct `ϑ`-only tree valuation `valT` on `T (Fin k)` -/

def sortAsc (l : List Ordinal.{0}) : List Ordinal.{0} :=
  l.mergeSort (fun a b => decide (a ≤ b))

theorem sortAsc_perm (l : List Ordinal.{0}) : (sortAsc l).Perm l := List.mergeSort_perm _ _

theorem sortAsc_length (l : List Ordinal.{0}) : (sortAsc l).length = l.length :=
  (sortAsc_perm l).length_eq

theorem sortAsc_pairwise (l : List Ordinal.{0}) : (sortAsc l).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Ordinal.{0} => decide (a ≤ b))
    (fun a b c hab hbc => by simp at *; exact le_trans hab hbc)
    (fun a b => by simpa using le_total a b) l
  exact h.imp (fun h => by simpa using h)

theorem sortAsc_eq_of_pairwise {l : List Ordinal.{0}} (h : l.Pairwise (· ≤ ·)) :
    sortAsc l = l :=
  List.Perm.eq_of_pairwise' (sortAsc_pairwise l) h (sortAsc_perm l)

private theorem pack_le_of_forall₂ : ∀ {xs ys : List Ordinal.{0}},
    List.Forall₂ (· ≤ ·) xs ys → (∀ x ∈ xs, x < big) → pack xs ≤ pack ys
  | [], [], .nil, _ => le_rfl
  | x :: xs, y :: ys, .cons hxy hrest, hlt => by
    rcases hxy.lt_or_eq with hlt' | rfl
    · exact (pack_prefix [] xs ys x y hlt' hrest.length_eq
        (fun a ha => hlt a (List.mem_cons_of_mem _ ha))).le
    · simp only [pack, hrest.length_eq]
      exact add_le_add_right (pack_le_of_forall₂ hrest fun a ha => hlt a (List.mem_cons_of_mem _ ha)) _

private theorem pack_pos_ge_pow {xs : List Ordinal.{0}} (hne : xs ≠ [])
    (h1 : ∀ x ∈ xs, 1 ≤ x) : big ^ (xs.length - 1) ≤ pack xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [pack, List.length_cons, Nat.add_sub_cancel]
    exact (le_mul_left _ (zero_lt_one.trans_le (h1 x (by simp)))).trans le_self_add

private theorem sorted_le_of_inj {xs ys : List Ordinal.{0}}
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·))
    (hlen : xs.length = ys.length)
    (f : Fin xs.length → Fin ys.length) (hf : Function.Injective f)
    (hdom : ∀ i, xs.get i ≤ ys.get (f i)) :
    List.Forall₂ (· ≤ ·) xs ys := by
  rw [List.forall₂_iff_get]
  refine ⟨hlen, fun i hi hi' => ?_⟩
  let S : Finset (Fin xs.length) := Finset.univ.filter fun j => i ≤ j.val
  let T : Finset (Fin ys.length) := Finset.univ.filter fun k => i < k.val
  have hS : S.card = xs.length - i := by
    have e : S ≃ Fin (xs.length - i) :=
      { toFun := fun ⟨j, hj⟩ => ⟨j.val - i, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩
        invFun := fun k => ⟨⟨i + k.val, by omega⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
        left_inv := fun ⟨j, hj⟩ => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          ext; dsimp; omega
        right_inv := fun k => by ext; dsimp; omega }
    simpa using Fintype.card_congr e
  have hT : T.card = ys.length - (i + 1) := by
    have e : T ≃ Fin (ys.length - (i + 1)) :=
      { toFun := fun ⟨k, hk⟩ => ⟨k.val - (i + 1), by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩
        invFun := fun k => ⟨⟨i + 1 + k.val, by omega⟩, by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
        left_inv := fun ⟨k, hk⟩ => by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          ext; dsimp; omega
        right_inv := fun k => by ext; dsimp; omega }
    simpa using Fintype.card_congr e
  have hcard : T.card < (S.image f).card := by
    rw [Finset.card_image_of_injective S hf, hS, hT]; omega
  obtain ⟨k, hk_im, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 hk_im
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_not
  have h1 : xs[i] ≤ xs[j.val] := by
    rcases hjS.lt_or_eq with hlt | heq
    · exact List.pairwise_iff_getElem.1 hx i j.val hi j.isLt hlt
    · simp [heq]
  have h2 : xs[j.val] ≤ ys[(f j).val] := by simpa using hdom j
  have h3 : ys[(f j).val] ≤ ys[i] := by
    rcases hk_not.lt_or_eq with hlt | heq
    · exact List.pairwise_iff_getElem.1 hy (f j).val i (f j).isLt hi' hlt
    · simp [heq]
  simpa only [List.get_eq_getElem] using h1.trans (h2.trans h3)

private theorem perm_exists_inj {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ f : Fin l₁.length → Fin l₂.length, Function.Injective f ∧ ∀ i, l₁[i.val] = l₂[(f i).val] := by
  induction h with
  | nil => exact ⟨id, Function.injective_id, fun i => i.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨f, hf, hfe⟩ := ih
    refine ⟨fun i => match i with
      | ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
      | ⟨j + 1, hj⟩ => ⟨(f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).val + 1,
          Nat.succ_lt_succ (f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).isLt⟩, ?_, ?_⟩
    · rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ heq
      · rfl
      · simp at heq
      · simp at heq
      · simp only [Fin.mk.injEq, Nat.add_right_cancel_iff] at heq
        have := hf (Fin.ext heq)
        simp only [Fin.mk.injEq] at this
        exact Fin.ext (congrArg Nat.succ this)
    · rintro ⟨_ | j, hj⟩
      · rfl
      · exact hfe ⟨j, Nat.lt_of_succ_lt_succ hj⟩
  | @swap x y l =>
    refine ⟨fun i => match i with
      | ⟨0, _⟩ => ⟨1, by simp⟩
      | ⟨1, _⟩ => ⟨0, by simp⟩
      | ⟨j + 2, hj⟩ => ⟨j + 2, hj⟩, ?_, ?_⟩
    · rintro ⟨_ | _ | i, hi⟩ ⟨_ | _ | j, hj⟩ heq <;> simp_all [Fin.ext_iff]
    · rintro ⟨_ | _ | j, hj⟩ <;> rfl
  | trans _ _ ih1 ih2 =>
    obtain ⟨f1, hf1, hfe1⟩ := ih1
    obtain ⟨f2, hf2, hfe2⟩ := ih2
    exact ⟨f2 ∘ f1, hf2.comp hf1, fun i => (hfe1 i).trans (hfe2 (f1 i))⟩

theorem pack_sortAsc_mono {xs ys : List Ordinal.{0}}
    (hx_lt : ∀ x ∈ xs, x < big) (hy1 : ∀ y ∈ ys, 1 ≤ y)
    (f : Fin xs.length → Fin ys.length) (hf : Function.Injective f)
    (hdom : ∀ i, xs.get i ≤ ys.get (f i)) :
    pack (sortAsc xs) ≤ pack (sortAsc ys) := by
  have hlen : xs.length ≤ ys.length := by simpa using Fintype.card_le_of_injective f hf
  rcases hlen.lt_or_eq with hlt | heq
  · have hy_ne : sortAsc ys ≠ [] := by
      intro h0; have := sortAsc_length ys; rw [h0] at this; simp at this; omega
    have h1 : pack (sortAsc xs) < big ^ xs.length := by
      rw [← sortAsc_length xs]
      exact pack_bound fun x hx => hx_lt x ((sortAsc_perm xs).subset hx)
    have h2 : big ^ xs.length ≤ big ^ ((sortAsc ys).length - 1) := by
      rw [sortAsc_length]; exact pow_le_pow' goodOmega_omegaOne (by omega)
    have h3 : big ^ ((sortAsc ys).length - 1) ≤ pack (sortAsc ys) :=
      pack_pos_ge_pow hy_ne fun y hy => hy1 y ((sortAsc_perm ys).subset hy)
    exact (h1.trans_le (h2.trans h3)).le
  · obtain ⟨px, hpx_inj, hpx⟩ := perm_exists_inj (sortAsc_perm xs)
    obtain ⟨py, hpy_inj, hpy⟩ := perm_exists_inj (sortAsc_perm ys).symm
    let g : Fin (sortAsc xs).length → Fin (sortAsc ys).length := fun i => py (f (px i))
    have hg : Function.Injective g := hpy_inj.comp (hf.comp hpx_inj)
    have hgdom : ∀ i, (sortAsc xs).get i ≤ (sortAsc ys).get (g i) := fun i => by
      have h1 := hpx i
      have h2 := hpy (f (px i))
      dsimp only [g]
      rw [List.get_eq_getElem, List.get_eq_getElem, h1, ← h2]
      exact hdom (px i)
    exact pack_le_of_forall₂
      (sorted_le_of_inj (sortAsc_pairwise xs) (sortAsc_pairwise ys)
        (by rw [sortAsc_length, sortAsc_length, heq]) g hg hgdom)
      (fun x hx => hx_lt x ((sortAsc_perm xs).subset hx))

private theorem affordable_poly' (q : ℕ) {l : List Ordinal.{0}} {b : Ordinal.{0}}
    (h : ∀ x ∈ l, x < b) (he : ω ^ b = b) (hb : b ≤ big) :
    affordable (weight * q + pack l) b := by
  have hlt : weight * q + pack l < endpoint :=
    W_mul_add_lt_omega ((pack_bound fun x hx => (h x hx).trans_le hb).trans
      (pow_lt_W goodOmega_omegaOne _))
  exact (affordable_epsilon hlt.le he).2
    (dig_lt_of_DD goodOmega_omegaOne he hb (.add (DD.W_mul goodOmega_omegaOne _) (pack_dd h)))

def thetaStar (b : ℕ) (xs : List Ordinal.{0}) : Ordinal.{0} :=
  collapse (weight * b + pack (sortAsc xs))

theorem thetaStar_arg_lt (b : ℕ) {xs : List Ordinal.{0}} (h : ∀ x ∈ xs, x < big) :
    weight * b + pack (sortAsc xs) < endpoint :=
  W_mul_add_lt_omega ((pack_bound fun x hx => h x ((sortAsc_perm xs).subset hx)).trans
    (pow_lt_W goodOmega_omegaOne _))

theorem thetaStar_ge_big {b : ℕ} {xs : List Ordinal.{0}}
    (hb : 1 ≤ b ∨ (3 ≤ xs.length ∧ ∀ x ∈ xs, 1 ≤ x)) :
    big ≤ weight * b + pack (sortAsc xs) := by
  rcases hb with hb | ⟨hlen, h1⟩
  · obtain ⟨q, rfl⟩ : ∃ q, b = q + 1 := ⟨b - 1, by omega⟩
    exact (big_le_weight.trans (le_mul_left _ (by exact_mod_cast Nat.succ_pos q))).trans le_self_add
  · have hne : sortAsc xs ≠ [] := by
      intro h0; have := sortAsc_length xs; rw [h0] at this; simp at this; omega
    have hpow : big ≤ big ^ ((sortAsc xs).length - 1) := by
      rw [sortAsc_length]
      simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1 ≤ xs.length - 1 by omega)
    exact (hpow.trans (pack_pos_ge_pow hne fun x hx => h1 x ((sortAsc_perm xs).subset hx))).trans
      le_add_self

theorem thetaStar_eps {b : ℕ} {xs : List Ordinal.{0}}
    (h : ∀ x ∈ xs, x < big) (hb : 1 ≤ b ∨ (3 ≤ xs.length ∧ ∀ x ∈ xs, 1 ≤ x)) :
    ω ^ thetaStar b xs = thetaStar b xs :=
  high_candidate_epsilon (thetaStar_ge_big hb)
    (collapse_isLeast (thetaStar_arg_lt b h).le).1

private theorem collapse_level_lt_top' (n : ℕ) :
    collapse (weight * (n : Ordinal.{0})) < limitOrdinal := by
  have h := semSteps.lt limitOrdinal (eps_limit top_epsilon) n
  rwa [sem_top] at h

theorem thetaStar_lt_level {b k : ℕ} (hbk : b < k) {xs : List Ordinal.{0}}
    (h : ∀ x ∈ xs, x < collapse (weight * (k : Ordinal.{0}))) :
    thetaStar b xs < collapse (weight * (k : Ordinal.{0})) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hlt_big : ∀ x ∈ xs, x < big := fun x hx =>
    (h x hx).trans ((collapse_level_lt_top' (r + 1)).trans top_lt_big)
  have harg : weight * b + pack (sortAsc xs) < weight * ((r + 1 : ℕ) : Ordinal.{0}) :=
    W_mul_add_lt ((pack_bound fun x hx => hlt_big x ((sortAsc_perm xs).subset hx)).trans
      (pow_lt_W goodOmega_omegaOne _)) hbk
  have hle : weight * ((r + 1 : ℕ) : Ordinal.{0}) ≤ endpoint :=
    mul_le_mul_right (natCast_lt_omega0 _).le _
  have he := collapse_level_eps r
  refine (collapse_lt_iff harg hle).2 ?_
  exact affordable_poly' b (fun x hx => h x ((sortAsc_perm xs).subset hx)) he
    ((collapse_level_lt_top' (r + 1)).trans top_lt_big).le

theorem mem_lt_thetaStar {b : ℕ} {xs : List Ordinal.{0}}
    (h : ∀ x ∈ xs, x < big) {y : Ordinal.{0}} (hy : y ∈ xs) :
    y < thetaStar b xs := by
  have hy' : y ∈ sortAsc xs := (sortAsc_perm xs).symm.subset hy
  obtain ⟨j, _, hd⟩ := mem_digit (fun x hx => h x ((sortAsc_perm xs).subset hx)) hy'
  have hc := (collapse_isLeast (thetaStar_arg_lt b h).le).1.2.2.1
  simpa only [thetaStar, dig_W_mul_add, hd] using (hc.2.2.2 j).1

theorem naddL_lt_thetaStar {b : ℕ} {xs : List Ordinal.{0}}
    (h : ∀ x ∈ xs, x < big) (hb : 1 ≤ b ∨ (3 ≤ xs.length ∧ ∀ x ∈ xs, 1 ≤ x)) :
    naddL xs < thetaStar b xs :=
  naddL_lt_fix (thetaStar_eps h hb) fun _ hx => mem_lt_thetaStar h hx

theorem thetaStar_mono {b : ℕ} {xs ys : List Ordinal.{0}}
    (hx_lt : ∀ x ∈ xs, x < big) (hy_lt : ∀ y ∈ ys, y < big) (hy1 : ∀ y ∈ ys, 1 ≤ y)
    (hb : 1 ≤ b ∨ (3 ≤ ys.length ∧ ∀ y ∈ ys, 1 ≤ y))
    (f : Fin xs.length → Fin ys.length) (hf : Function.Injective f)
    (hdom : ∀ i, xs.get i ≤ ys.get (f i)) :
    thetaStar b xs ≤ thetaStar b ys := by
  have hpack := pack_sortAsc_mono hx_lt hy1 f hf hdom
  have harg : weight * b + pack (sortAsc xs) ≤ weight * b + pack (sortAsc ys) :=
    add_le_add_right hpack _
  rcases harg.lt_or_eq with hlt | heq
  · refine ((collapse_lt_iff hlt (thetaStar_arg_lt b hy_lt).le).2 ?_).le
    have he := thetaStar_eps hy_lt hb
    have hlt_ys : ∀ x ∈ sortAsc xs, x < thetaStar b ys := fun x hx => by
      obtain ⟨i, rfl⟩ := List.get_of_mem ((sortAsc_perm xs).subset hx)
      exact (hdom i).trans_lt (mem_lt_thetaStar hy_lt (List.get_mem _ _))
    exact affordable_poly' b hlt_ys he (collapse_isLeast (thetaStar_arg_lt b hy_lt).le).1.1.le
  · simp only [thetaStar, heq, le_rfl]

/-- Direct `ϑ`-only valuation on `T (Fin k)`. -/
def valT {k : ℕ} : T (Fin k) → Ordinal.{0}
  | .node a cs =>
    let xs := cs.attach.map fun ⟨c, _⟩ => valT c
    if a.val = 0 then
      match xs with
      | [] => 1
      | [x] => x
      | [x, y] => nadd x y
      | _ => thetaStar 0 xs
    else
      thetaStar a.val xs
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ cs›
  simp_wf; omega

theorem valT_node {k : ℕ} (a : Fin k) (cs : List (T (Fin k))) :
    valT (.node a cs) =
      let xs := cs.map valT
      if a.val = 0 then
        match xs with
        | [] => 1
        | [x] => x
        | [x, y] => nadd x y
        | _ => thetaStar 0 xs
      else
        thetaStar a.val xs := by
  rw [valT]
  have hm : (cs.attach.map fun ⟨c, _⟩ => valT c) = cs.map valT := by
    conv_rhs => rw [← List.attach_map_subtype_val cs]
    rw [List.map_map]; rfl
  simp only [hm]

theorem valT_bounds {k : ℕ} : ∀ t : T (Fin k),
    1 ≤ valT t ∧ valT t < collapse (weight * (k : Ordinal.{0}))
  | .node a cs => by
    have hk : 0 < k := Nat.zero_lt_of_lt a.isLt
    have hkeq : k = (k - 1) + 1 := by omega
    have he : ω ^ collapse (weight * (k : Ordinal.{0})) = collapse (weight * (k : Ordinal.{0})) := by
      rw [hkeq]; exact collapse_level_eps (k - 1)
    have ih : ∀ c ∈ cs, 1 ≤ valT c ∧ valT c < collapse (weight * (k : Ordinal.{0})) :=
      fun c hc =>
        have : sizeOf c < sizeOf (T.node a cs) := by
          have := List.sizeOf_lt_of_mem hc; simp only [T.node.sizeOf_spec]; omega
        valT_bounds c
    have hxs_lt : ∀ x ∈ cs.map valT, x < collapse (weight * (k : Ordinal.{0})) := by
      intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (ih c hc).2
    have hxs_big : ∀ x ∈ cs.map valT, x < big := fun x hx =>
      (hxs_lt x hx).trans ((collapse_level_lt_top' k).trans top_lt_big)
    have hxs_one : ∀ x ∈ cs.map valT, 1 ≤ x := by
      intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (ih c hc).1
    rw [valT_node]; dsimp only
    split_ifs with h0
    · cases hcs : cs.map valT with
      | nil => exact ⟨le_rfl, eps_one_lt he⟩
      | cons x xs =>
        cases xs with
        | nil =>
          have hx := hcs ▸ List.mem_cons_self (a := x) (l := [])
          exact ⟨hxs_one x hx, hxs_lt x hx⟩
        | cons y ys =>
          cases ys with
          | nil =>
            have hx : x ∈ cs.map valT := hcs ▸ by simp
            have hy : y ∈ cs.map valT := hcs ▸ by simp
            exact ⟨(hxs_one x hx).trans (le_nadd_left x y),
              by rw [← he]; exact nadd_lt_opow (he.symm ▸ hxs_lt x hx) (he.symm ▸ hxs_lt y hy)⟩
          | cons z zs =>
            have h3 : 3 ≤ (x :: y :: z :: zs).length := by simp
            have h1' : ∀ u ∈ x :: y :: z :: zs, 1 ≤ u := fun u hu => hxs_one u (hcs ▸ hu)
            have hlt' : ∀ u ∈ x :: y :: z :: zs, u < big := fun u hu => hxs_big u (hcs ▸ hu)
            exact ⟨(eps_one_lt (thetaStar_eps hlt' (Or.inr ⟨h3, h1'⟩))).le,
              thetaStar_lt_level (b := 0) hk (fun u hu => hxs_lt u (hcs ▸ hu))⟩
    · exact ⟨(eps_one_lt (thetaStar_eps hxs_big (Or.inl (by omega)))).le,
        thetaStar_lt_level a.isLt hxs_lt⟩
termination_by t => sizeOf t

theorem valT_one_le {k : ℕ} (t : T (Fin k)) : 1 ≤ valT t := (valT_bounds t).1
theorem valT_lt_level {k : ℕ} (t : T (Fin k)) : valT t < collapse (weight * (k : Ordinal.{0})) :=
  (valT_bounds t).2
theorem valT_lt_big {k : ℕ} (t : T (Fin k)) : valT t < big :=
  (valT_lt_level t).trans ((collapse_level_lt_top' k).trans top_lt_big)

theorem valT_mono {k : ℕ} {s t : T (Fin k)} (e : T.Emb s t) : valT s ≤ valT t := by
  induction e with
  | @sub s a cs c hc _ ih =>
    apply ih.trans
    have hmem : valT c ∈ cs.map valT := List.mem_map_of_mem hc
    have hbig : ∀ x ∈ cs.map valT, x < big := fun x hx => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx; exact valT_lt_big d
    rw [valT_node]; dsimp only
    split_ifs with h0
    · cases hcs : cs.map valT with
      | nil => rw [hcs] at hmem; simp at hmem
      | cons x xs =>
        cases xs with
        | nil => rw [hcs] at hmem; obtain rfl := List.mem_singleton.1 hmem; exact le_rfl
        | cons y ys =>
          cases ys with
          | nil =>
            rw [hcs, List.mem_cons, List.mem_singleton] at hmem
            rcases hmem with hx | hy
            · rw [hx]; exact le_nadd_left x y
            · rw [hy]; exact le_nadd_right x y
          | cons z zs =>
            exact (mem_lt_thetaStar (fun u hu => hbig u (hcs ▸ hu)) (hcs ▸ hmem)).le
    · exact (mem_lt_thetaStar hbig hmem).le
  | root a ss ts f hf _ ih =>
    have hxs_big : ∀ x ∈ ss.map valT, x < big := fun x hx => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx; exact valT_lt_big d
    have hys_big : ∀ y ∈ ts.map valT, y < big := fun y hy => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hy; exact valT_lt_big d
    have hys_one : ∀ y ∈ ts.map valT, 1 ≤ y := fun y hy => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hy; exact valT_one_le d
    let f' : Fin (ss.map valT).length → Fin (ts.map valT).length :=
      fun i => Fin.cast (by simp) (f (Fin.cast (by simp) i))
    have hf' : Function.Injective f' := fun i j hij =>
      Fin.cast_injective _ (hf (Fin.cast_injective _ hij))
    have hdom : ∀ i, (ss.map valT).get i ≤ (ts.map valT).get (f' i) := fun i => by
      simpa [f'] using ih (Fin.cast (by simp) i)
    have hlen : (ss.map valT).length ≤ (ts.map valT).length := by
      simpa using Fintype.card_le_of_injective f' hf'
    have hnadd_le : naddL (ss.map valT) ≤ naddL (ts.map valT) := naddL_le_of_inj f' hf' hdom
    rw [valT_node, valT_node]; dsimp only
    split_ifs with h0
    · have hss_eq : ∀ L : List Ordinal.{0}, (match L with
        | [] => (1 : Ordinal.{0}) | [x] => x | [x, y] => nadd x y | _ => thetaStar 0 L) =
        if L.length = 0 then 1 else if L.length ≤ 2 then naddL L else thetaStar 0 L := by
        intro L; rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [naddL]
      rw [hss_eq, hss_eq]
      by_cases hs0 : (ss.map valT).length = 0
      · rw [ite_eq_left hs0]
        have := valT_one_le (.node a ts)
        rw [valT_node] at this; dsimp only at this; rw [ite_eq_left h0, hss_eq] at this
        exact this
      · rw [ite_eq_right hs0, ite_eq_right (by omega : (ts.map valT).length ≠ 0)]
        by_cases hs2 : (ss.map valT).length ≤ 2
        · rw [ite_eq_left hs2]
          by_cases ht2 : (ts.map valT).length ≤ 2
          · rw [ite_eq_left ht2]; exact hnadd_le
          · rw [ite_eq_right ht2]
            exact hnadd_le.trans (naddL_lt_thetaStar hys_big (Or.inr ⟨by omega, hys_one⟩)).le
        · rw [ite_eq_right hs2, ite_eq_right (by omega : ¬ (ts.map valT).length ≤ 2)]
          exact thetaStar_mono hxs_big hys_big hys_one (Or.inr ⟨by omega, hys_one⟩) f' hf' hdom
    · exact thetaStar_mono hxs_big hys_big hys_one (Or.inl (by omega)) f' hf' hdom

theorem not_emb_of_valT_lt {k : ℕ} {s t : T (Fin k)} (h : valT t < valT s) : ¬ T.Emb s t :=
  fun e => h.not_ge (valT_mono e)

/-! ## 4. Direct ordinal-to-tree compiler `psi (k : ℕ) : Ordinal.{0} → T (Fin (k + 1))` -/

def stripZeroOrds : List Ordinal.{0} → List Ordinal.{0}
  | [] => []
  | a :: xs => if a = 0 then stripZeroOrds xs else a :: xs

private theorem stripZeroOrds_zero (xs : List Ordinal.{0}) :
    stripZeroOrds (0 :: xs) = stripZeroOrds xs := by simp [stripZeroOrds]

private theorem stripZeroOrds_ne_zero {a : Ordinal.{0}} (ha : a ≠ 0) (xs : List Ordinal.{0}) :
    stripZeroOrds (a :: xs) = a :: xs := by simp [stripZeroOrds, ha]

private theorem stripZeroOrds_mem {xs : List Ordinal.{0}} {x : Ordinal.{0}}
    (h : x ∈ stripZeroOrds xs) : x ∈ xs := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    simp only [stripZeroOrds] at h
    split_ifs at h with ha
    · exact List.mem_cons_of_mem _ (ih h)
    · exact h

private theorem stripZeroOrds_length_le (xs : List Ordinal.{0}) :
    (stripZeroOrds xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    simp only [stripZeroOrds]
    split_ifs
    · exact ih.trans (Nat.le_succ _)
    · exact le_rfl

private theorem stripZeroOrds_head_pos {xs : List Ordinal.{0}} {a : Ordinal.{0}}
    {rest : List Ordinal.{0}} (h : stripZeroOrds xs = a :: rest) : 0 < a := by
  induction xs with
  | nil => simp [stripZeroOrds] at h
  | cons x xs ih =>
    simp only [stripZeroOrds] at h
    split_ifs at h with hx
    · exact ih h
    · simp only [List.cons.injEq] at h
      exact pos_iff_ne_zero.2 (h.1 ▸ hx)

private theorem pack_stripZeroOrds (xs : List Ordinal.{0}) (g : Ordinal.{0}) :
    pack (stripZeroOrds xs ++ [g]) = pack (xs ++ [g]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [stripZeroOrds]
    split_ifs with ha
    · subst ha
      simp only [List.cons_append, pack, mul_zero, zero_add, ih]
    · rfl

private theorem stripZeroOrds_digs_eq_of_lt {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (hm₁ : ξ % weight < big ^ (n₁ + 1)) :
    stripZeroOrds (digs big n₁ ξ) = stripZeroOrds (digs big n₂ ξ) := by
  induction hn with
  | refl => rfl
  | @step m hnm ih =>
    have hnm_nat : n₁ ≤ m := hnm
    obtain ⟨q, r, hr, hξ_eq⟩ := exists_decomp goodOmega_omegaOne hξ
    have hrmod : ξ % weight = r := by rw [hξ_eq, mul_add_mod_self, mod_eq_of_lt hr]
    have hd0 : dig big (m + 1) ξ = 0 := by
      rw [hξ_eq, dig_W_mul_add]
      exact dig_eq_zero_of_lt goodOmega_omegaOne
        ((hrmod ▸ hm₁).trans_le (pow_le_pow' goodOmega_omegaOne (by omega : n₁ + 1 ≤ m + 1)))
    rw [digs, hd0, stripZeroOrds_zero]
    exact ih

/-- Canonical non-leading-zero base-`Ω` digit list `[c_m, …, c_0]` of `ξ % Ω^ω` for `ξ < Ω^ω · ω`. -/
def canonDigits (ξ : Ordinal.{0}) : List Ordinal.{0} :=
  let n := Classical.choose
    (exists_lt_pow_of_lt_W goodOmega_omegaOne (mod_lt ξ (W_ne_zero goodOmega_omegaOne)))
  stripZeroOrds (digs big n ξ) ++ [dig big 0 ξ]

theorem canonDigits_eq_of_bound {ξ : Ordinal.{0}} (hξ : ξ < endpoint) {n : ℕ}
    (hm : ξ % weight < big ^ (n + 1)) :
    canonDigits ξ = stripZeroOrds (digs big n ξ) ++ [dig big 0 ξ] := by
  unfold canonDigits
  dsimp only
  set n₀ := Classical.choose
    (exists_lt_pow_of_lt_W goodOmega_omegaOne (mod_lt ξ (W_ne_zero goodOmega_omegaOne)))
  have hm₀ : ξ % weight < big ^ (n₀ + 1) :=
    Classical.choose_spec
      (exists_lt_pow_of_lt_W goodOmega_omegaOne (mod_lt ξ (W_ne_zero goodOmega_omegaOne)))
  rcases le_total n₀ n with hle | hle
  · rw [stripZeroOrds_digs_eq_of_lt hξ hle hm₀]
  · rw [← stripZeroOrds_digs_eq_of_lt hξ hle hm]

theorem pack_canonDigits {ξ : Ordinal.{0}} (hξ : ξ < endpoint) :
    pack (canonDigits ξ) = ξ % weight := by
  obtain ⟨q, r, hr, hξ_eq⟩ := exists_decomp goodOmega_omegaOne hξ
  have hrmod : ξ % weight = r := by rw [hξ_eq, mul_add_mod_self, mod_eq_of_lt hr]
  obtain ⟨n, hn⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne hr
  rw [canonDigits_eq_of_bound hξ (hrmod ▸ hn), pack_stripZeroOrds]
  have hd_eq : digs big n ξ = digs big n r :=
    digs_congr fun m _ _ => by rw [hξ_eq, dig_W_mul_add]
  have hd0 : dig big 0 ξ = dig big 0 r := by rw [hξ_eq, dig_W_mul_add]
  rw [hd_eq, hd0, pack_digs n hn, hrmod]

theorem canonDigits_mem_dig {ξ c : Ordinal.{0}} (hc : c ∈ canonDigits ξ) :
    ∃ j : ℕ, c = dig big j ξ := by
  unfold canonDigits at hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨m, _, _, rfl⟩ := mem_digs (stripZeroOrds_mem h)
    exact ⟨m, rfl⟩
  · obtain rfl := List.mem_singleton.1 h
    exact ⟨0, rfl⟩

theorem canonDigits_lt_collapse {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    {c : Ordinal.{0}} (hc : c ∈ canonDigits ξ) : c < collapse ξ := by
  obtain ⟨j, rfl⟩ := canonDigits_mem_dig hc
  exact ((collapse_isLeast hξ.le).1.2.2.1.2.2.2 j).1

theorem canonDigits_length_le_norm {ξ : Ordinal.{0}} (hξ : ξ < endpoint) :
    (canonDigits ξ).length ≤ norm (collapse ξ) := by
  have hk2 := norm_collapse_ge_two hξ
  obtain ⟨n, hn_eq⟩ : ∃ n, norm (collapse ξ) = n + 1 := ⟨norm (collapse ξ) - 1, by omega⟩
  have hm : ξ % weight < big ^ (n + 1) := hn_eq ▸ norm_collapse_degree hξ
  rw [canonDigits_eq_of_bound hξ hm, List.length_append, List.length_singleton, hn_eq]
  exact Nat.add_le_add_right ((stripZeroOrds_length_le _).trans_eq (digs_length n ξ)) 1

def psums {k : ℕ} (acc : T (Fin (k + 1))) : List (T (Fin (k + 1))) → List (T (Fin (k + 1)))
  | [] => [acc]
  | t :: ts => acc :: psums (T.node 0 [acc, t]) ts

theorem psums_length {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    (psums acc ts).length = ts.length + 1 := by
  induction ts generalizing acc with
  | nil => rfl
  | cons _ ts ih => simp [psums, ih]

theorem valT_sum_node {k : ℕ} (s t : T (Fin (k + 1))) :
    valT (T.node (0 : Fin (k + 1)) [s, t]) = nadd (valT s) (valT t) := by
  rw [valT_node]; simp

theorem psums_valT {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    (psums acc ts).map valT =
      List.ofFn fun i : Fin (ts.length + 1) =>
        nadd (valT acc) (naddL ((ts.take i.val).map valT)) := by
  induction ts generalizing acc with
  | nil =>
    ext i; cases i with
    | zero => simp [psums, naddL]
    | succ i => simp [psums]
  | cons t ts ih =>
    rw [psums, List.map_cons, ih (T.node 0 [acc, t])]
    apply List.ext_getElem
    · simp
    · intro i _ _
      cases i with
      | zero => simp [naddL]
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn, valT_sum_node,
          List.take_succ_cons, List.map_cons, naddL, nadd_assoc]

theorem psums_pairwise {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    ((psums acc ts).map valT).Pairwise (· ≤ ·) := by
  rw [psums_valT, List.pairwise_iff_getElem]
  intro i j _ _ hij
  simp only [List.getElem_ofFn]
  have htake : ts.take i = (ts.take j).take i := by rw [List.take_take, Nat.min_eq_left hij.le]
  have hsplit : (ts.take j).map valT = (ts.take i).map valT ++ ((ts.take j).drop i).map valT := by
    conv_lhs => rw [← List.take_append_drop i (ts.take j), ← htake, List.map_append]
  rw [hsplit, naddL_append]
  exact nadd_le_nadd le_rfl (le_nadd_left _ _)

theorem psums_mem_le {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1))))
    {x : Ordinal.{0}} (hx : x ∈ (psums acc ts).map valT) :
    x ≤ nadd (valT acc) (naddL (ts.map valT)) := by
  rw [psums_valT] at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  have htake : ts = ts.take i.val ++ ts.drop i.val := (List.take_append_drop i.val ts).symm
  conv_rhs => rw [htake, List.map_append, naddL_append]
  exact nadd_le_nadd le_rfl (le_nadd_left _ _)

theorem psums_head_mem {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    valT acc ∈ (psums acc ts).map valT := by cases ts <;> simp [psums]

theorem psums_elem_le {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1))))
    {t : T (Fin (k + 1))} (ht : t ∈ ts) :
    ∃ x ∈ (psums acc ts).map valT, valT t ≤ x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  rw [psums_valT]
  refine ⟨nadd (valT acc) (naddL ((ts.take (i + 1)).map valT)),
    List.mem_ofFn.2 ⟨⟨i + 1, by omega⟩, rfl⟩, ?_⟩
  have hm : valT ts[i] ∈ (ts.take (i + 1)).map valT :=
    List.mem_map_of_mem (List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩)
  exact (le_naddL hm).trans (le_nadd_right _ _)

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

/-! ## 5. Strict order preservation and tree-size bound for `psi` -/

private def ordDigitPsums (k : ℕ) (ξ : Ordinal.{0}) : List Ordinal.{0} :=
  List.ofFn fun i : Fin (canonDigits ξ).length =>
    naddL (((canonDigits ξ).take (i.val + 1)).map (fun c => valT (psi k c)))

private theorem canonDigits_nonempty (ξ : Ordinal.{0}) : canonDigits ξ ≠ [] := by
  unfold canonDigits; simp

private theorem ordDigitPsums_length (k : ℕ) (ξ : Ordinal.{0}) :
    (ordDigitPsums k ξ).length = (canonDigits ξ).length := by simp [ordDigitPsums]

private theorem ordDigitPsums_eq_psums (k : ℕ) (ξ : Ordinal.{0}) :
    (match (canonDigits ξ).map (psi k) with
    | [] => [1]
    | t0 :: ts => (psums t0 ts).map valT) = ordDigitPsums k ξ := by
  cases heq : (canonDigits ξ).map (psi k) with
  | nil => exact absurd (List.map_eq_nil_iff.1 heq) (canonDigits_nonempty ξ)
  | cons t0 ts =>
    dsimp only [ordDigitPsums]
    have hlen : (canonDigits ξ).length = ts.length + 1 := by
      have := congrArg List.length heq; simpa using this
    rw [psums_valT]
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ _
      simp only [List.getElem_ofFn]
      have htake : ((canonDigits ξ).take (i + 1)).map (fun c => valT (psi k c)) =
          valT t0 :: (ts.take i).map valT := by
        have h1 : ((canonDigits ξ).take (i + 1)).map (psi k) = t0 :: ts.take i := by
          rw [List.map_take, heq, List.take_succ_cons]
        calc ((canonDigits ξ).take (i + 1)).map (fun c => valT (psi k c))
            = (((canonDigits ξ).take (i + 1)).map (psi k)).map valT := by
                rw [List.map_map]; rfl
          _ = (t0 :: ts.take i).map valT := by rw [h1]
          _ = valT t0 :: (ts.take i).map valT := rfl
      rw [htake, naddL]

private theorem ordDigitPsums_pairwise (k : ℕ) (ξ : Ordinal.{0}) :
    (1 :: 1 :: ordDigitPsums k ξ).Pairwise (· ≤ ·) := by
  rw [← ordDigitPsums_eq_psums]
  cases heq : (canonDigits ξ).map (psi k) with
  | nil => exact absurd (List.map_eq_nil_iff.1 heq) (canonDigits_nonempty ξ)
  | cons t0 ts =>
    have h1 : ∀ x ∈ (psums t0 ts).map valT, 1 ≤ x := fun x hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact valT_one_le t
    exact List.pairwise_cons.2 ⟨fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_rfl
        · exact h1 x hx,
      List.pairwise_cons.2 ⟨h1, psums_pairwise t0 ts⟩⟩

private theorem valT_psi_collapse {k q : ℕ} (hq : q ≤ k) {ξ : Ordinal.{0}}
    (hξ : ξ < endpoint) (hq_eq : ξ / weight = q) :
    valT (psi k (collapse ξ)) =
      collapse (weight * q + pack (1 :: 1 :: ordDigitPsums k ξ)) := by
  rw [psi_collapse k hξ hq_eq]; dsimp only; rw [dite_eq_left hq]
  have hsort := sortAsc_eq_of_pairwise (ordDigitPsums_pairwise k ξ)
  have hp_eq := ordDigitPsums_eq_psums k ξ
  cases heq : (canonDigits ξ).map (psi k) with
  | nil => exact absurd (List.map_eq_nil_iff.1 heq) (canonDigits_nonempty ξ)
  | cons t0 ts =>
    rw [heq] at hp_eq
    dsimp only at hp_eq
    rw [valT_node]
    have hleaf : valT (T.leaf (0 : Fin (k + 1))) = 1 := by rw [T.leaf, valT_node]; simp
    have hps_ne : (psums t0 ts).map valT ≠ [] := by cases ts <;> simp [psums]
    obtain ⟨x0, xs0, hxs0⟩ := List.exists_cons_of_ne_nil hps_ne
    have hord : 1 :: 1 :: x0 :: xs0 = 1 :: 1 :: ordDigitPsums k ξ := by rw [← hxs0, hp_eq]
    dsimp only
    simp only [List.map_cons, hleaf]
    split_ifs with h0
    · rw [hxs0]
      dsimp only
      rw [hord, thetaStar, hsort, h0, Nat.cast_zero, mul_zero, zero_add]
    · simp only [thetaStar, hp_eq, hsort]

private theorem ordDigitPsums_all_lt_big (k : ℕ) (ξ : Ordinal.{0}) :
    ∀ u ∈ 1 :: 1 :: ordDigitPsums k ξ, u < big := by
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · exact one_lt_Omega goodOmega_omegaOne
  · rcases List.mem_cons.1 hu with rfl | hu
    · exact one_lt_Omega goodOmega_omegaOne
    · rw [← ordDigitPsums_eq_psums] at hu
      cases heq : (canonDigits ξ).map (psi k) with
      | nil => exact absurd (List.map_eq_nil_iff.1 heq) (canonDigits_nonempty ξ)
      | cons t0 ts =>
        rw [heq] at hu
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hu; exact valT_lt_big t

private theorem ordDigitPsums_all_ge_one (k : ℕ) (ξ : Ordinal.{0}) :
    ∀ u ∈ 1 :: 1 :: ordDigitPsums k ξ, 1 ≤ u := by
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · exact le_rfl
  · rcases List.mem_cons.1 hu with rfl | hu
    · exact le_rfl
    · rw [← ordDigitPsums_eq_psums] at hu
      cases heq : (canonDigits ξ).map (psi k) with
      | nil => exact absurd (List.map_eq_nil_iff.1 heq) (canonDigits_nonempty ξ)
      | cons t0 ts =>
        rw [heq] at hu
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hu; exact valT_one_le t

private theorem valT_psi_collapse_eps {k q : ℕ} (hq : q ≤ k) {ξ : Ordinal.{0}}
    (hξ : ξ < endpoint) (hq_eq : ξ / weight = q) :
    ω ^ valT (psi k (collapse ξ)) = valT (psi k (collapse ξ)) := by
  rw [valT_psi_collapse hq hξ hq_eq]
  have hsort := sortAsc_eq_of_pairwise (ordDigitPsums_pairwise k ξ)
  have hge : big ≤ weight * q + pack (1 :: 1 :: ordDigitPsums k ξ) := by
    have hlen3 : 3 ≤ (1 :: 1 :: ordDigitPsums k ξ).length := by
      have hpos := List.length_pos_iff.2 (canonDigits_nonempty ξ)
      simp only [List.length_cons, ordDigitPsums_length]; omega
    simpa only [hsort] using thetaStar_ge_big (b := q) (xs := 1 :: 1 :: ordDigitPsums k ξ)
      (Or.inr ⟨hlen3, ordDigitPsums_all_ge_one k ξ⟩)
  have hlt : weight * q + pack (1 :: 1 :: ordDigitPsums k ξ) < endpoint :=
    W_mul_add_lt_omega ((pack_bound (ordDigitPsums_all_lt_big k ξ)).trans
      (pow_lt_W goodOmega_omegaOne _))
  exact high_candidate_epsilon hge (collapse_isLeast hlt.le).1

private theorem valT_psi_child_lt {k q : ℕ} (hq : q ≤ k) {ξ c : Ordinal.{0}}
    (hξ : ξ < endpoint) (hq_eq : ξ / weight = q) (hc : c ∈ canonDigits ξ) :
    valT (psi k c) < valT (psi k (collapse ξ)) := by
  rw [valT_psi_collapse hq hξ hq_eq]
  have hsort := sortAsc_eq_of_pairwise (ordDigitPsums_pairwise k ξ)
  have hmem_enc : psi k c ∈ (canonDigits ξ).map (psi k) := List.mem_map_of_mem hc
  have hex : ∃ y ∈ ordDigitPsums k ξ, valT (psi k c) ≤ y := by
    rw [← ordDigitPsums_eq_psums]
    cases heq : (canonDigits ξ).map (psi k) with
    | nil => exact absurd (List.map_eq_nil_iff.1 heq) (canonDigits_nonempty ξ)
    | cons t0 ts =>
      rw [heq, List.mem_cons] at hmem_enc
      rcases hmem_enc with hhead | hm
      · rw [hhead]; exact ⟨valT t0, psums_head_mem t0 ts, le_rfl⟩
      · exact psums_elem_le t0 ts hm
  obtain ⟨y, hy, hle⟩ := hex
  have hlt := mem_lt_thetaStar (b := q) (xs := 1 :: 1 :: ordDigitPsums k ξ)
    (ordDigitPsums_all_lt_big k ξ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
  rw [thetaStar, hsort] at hlt
  exact hle.trans_lt hlt

private theorem ordDigitPsums_lt_of_digits {k : ℕ} {ξ R : Ordinal.{0}}
    (hR : ω ^ R = R) (h : ∀ c ∈ canonDigits ξ, valT (psi k c) < R) :
    ∀ u ∈ 1 :: 1 :: ordDigitPsums k ξ, u < R := by
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · exact eps_one_lt hR
  · rcases List.mem_cons.1 hu with rfl | hu
    · exact eps_one_lt hR
    · rw [← ordDigitPsums_eq_psums] at hu
      cases heq : (canonDigits ξ).map (psi k) with
      | nil => exact absurd (List.map_eq_nil_iff.1 heq) (canonDigits_nonempty ξ)
      | cons t0 ts =>
        rw [heq] at hu
        have hle := psums_mem_le t0 ts hu
        have hsum_eq : nadd (valT t0) (naddL (ts.map valT)) =
            naddL ((canonDigits ξ).map (fun c => valT (psi k c))) := by
          have : (t0 :: ts).map valT = (canonDigits ξ).map (fun c => valT (psi k c)) := by
            rw [← heq, List.map_map]; rfl
          simpa only [List.map_cons, naddL] using congrArg naddL this
        rw [hsum_eq] at hle
        exact hle.trans_lt (naddL_lt_fix hR fun v hv => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv; exact h c hc)

private theorem level_index_le_of_lt_level {k q : ℕ} {ξ : Ordinal.{0}}
    (hξ : ξ < endpoint) (hq_eq : ξ / weight = q)
    (hlt : collapse ξ < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0}))) :
    q ≤ k := by
  by_contra! hgt
  have hge_w : weight * ((k + 1 : ℕ) : Ordinal.{0}) ≤ ξ := by
    have hdiv := div_add_mod ξ weight
    calc weight * ((k + 1 : ℕ) : Ordinal.{0})
        ≤ weight * (q : Ordinal.{0}) := mul_le_mul_right (by exact_mod_cast hgt) weight
      _ = weight * (ξ / weight) := by rw [hq_eq]
      _ ≤ weight * (ξ / weight) + ξ % weight := le_self_add
      _ = ξ := hdiv
  have hbig_le : big ≤ ξ :=
    (big_le_weight.trans (le_mul_left weight (by exact_mod_cast Nat.succ_pos k))).trans hge_w
  have heps : ω ^ collapse ξ = collapse ξ :=
    high_candidate_epsilon hbig_le (collapse_isLeast hξ.le).1
  rcases hge_w.lt_or_eq with hlt_w | heq_w
  · have haff : affordable (weight * ((k + 1 : ℕ) : Ordinal.{0})) (collapse ξ) := by
      simpa only [pack, add_zero] using affordable_poly' (k + 1) (l := []) (by simp) heps
        (collapse_isLeast hξ.le).1.1.le
    exact hlt.asymm ((collapse_lt_iff hlt_w hξ.le).2 haff)
  · exact hlt.ne (congrArg collapse heq_w.symm)

private theorem psums_lex_lt (k : ℕ) {L1 L2 : List Ordinal.{0}}
    (hlen : L1.length = L2.length)
    (hb1 : ∀ x ∈ L1, x < big) (hb2 : ∀ y ∈ L2, y < big)
    (ih : ∀ x ∈ L1, ∀ y ∈ L2, x < y → valT (psi k x) < valT (psi k y))
    (hlt : pack L1 < pack L2) :
    pack (List.ofFn fun i : Fin L1.length => naddL ((L1.take (i.val + 1)).map (fun c => valT (psi k c)))) <
      pack (List.ofFn fun i : Fin L2.length => naddL ((L2.take (i.val + 1)).map (fun c => valT (psi k c)))) := by
  have hbig_eps : ω ^ big = big := goodOmega_omegaOne.opow_eq
  have aux : ∀ (acc : Ordinal.{0}), acc < big → ∀ (X Y : List Ordinal.{0}),
      X.length = Y.length → (∀ x ∈ X, x < big) → (∀ y ∈ Y, y < big) →
      (∀ x ∈ X, ∀ y ∈ Y, x < y → valT (psi k x) < valT (psi k y)) →
      pack X < pack Y →
      pack (List.ofFn fun i : Fin X.length =>
          nadd acc (naddL ((X.take (i.val + 1)).map (fun c => valT (psi k c))))) <
        pack (List.ofFn fun i : Fin Y.length =>
          nadd acc (naddL ((Y.take (i.val + 1)).map (fun c => valT (psi k c))))) := by
    intro acc hacc X
    induction X generalizing acc with
    | nil =>
      intro Y hlen' _ _ _ hlt'
      obtain rfl : Y = [] := List.length_eq_zero_iff.1 hlen'.symm
      exact (lt_irrefl _ hlt').elim
    | cons a X ihX =>
      intro Y hlen' hbX hbY ihY hlt'
      cases Y with
      | nil => simp at hlen'
      | cons b Y =>
        have hlenXY : X.length = Y.length := Nat.succ.inj hlen'
        have hQX : (List.ofFn fun i : Fin (a :: X).length =>
            nadd acc (naddL (((a :: X).take (i.val + 1)).map (fun c => valT (psi k c))))) =
            nadd acc (valT (psi k a)) ::
              List.ofFn fun i : Fin X.length =>
                nadd (nadd acc (valT (psi k a)))
                  (naddL ((X.take (i.val + 1)).map (fun c => valT (psi k c)))) := by
          apply List.ext_getElem
          · simp
          · intro i _ _; cases i <;> simp [naddL, nadd_assoc]
        have hQY : (List.ofFn fun i : Fin (b :: Y).length =>
            nadd acc (naddL (((b :: Y).take (i.val + 1)).map (fun c => valT (psi k c))))) =
            nadd acc (valT (psi k b)) ::
              List.ofFn fun i : Fin Y.length =>
                nadd (nadd acc (valT (psi k b)))
                  (naddL ((Y.take (i.val + 1)).map (fun c => valT (psi k c)))) := by
          apply List.ext_getElem
          · simp
          · intro i _ _; cases i <;> simp [naddL, nadd_assoc]
        rw [hQX, hQY]
        have hacc' : nadd acc (valT (psi k a)) < big := by
          rw [← hbig_eps]; exact nadd_lt_opow (hbig_eps.symm ▸ hacc) (hbig_eps.symm ▸ valT_lt_big _)
        rcases lt_trichotomy a b with hab | rfl | hba
        · have hev : nadd acc (valT (psi k a)) < nadd acc (valT (psi k b)) :=
            nadd_lt_right (ihY a (by simp) b (by simp) hab)
          refine pack_prefix [] _ _ _ _ hev (by simp [hlenXY]) fun u hu => ?_
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
          rw [← hbig_eps]
          refine nadd_lt_opow (hbig_eps.symm ▸ hacc') (naddL_lt_opow fun v hv => ?_)
          obtain ⟨z, _, rfl⟩ := List.mem_map.1 hv
          exact hbig_eps.symm ▸ valT_lt_big _
        · have hltXY : pack X < pack Y := by
            simpa only [pack, hlenXY, add_lt_add_iff_left] using hlt'
          have hsub := ihX (nadd acc (valT (psi k a))) hacc' Y hlenXY
            (fun x hx => hbX x (List.mem_cons_of_mem _ hx))
            (fun y hy => hbY y (List.mem_cons_of_mem _ hy))
            (fun x hx y hy => ihY x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
            hltXY
          have hpow : big ^ X.length = big ^ Y.length := congrArg (big ^ ·) hlenXY
          rw [pack, pack, List.length_ofFn, List.length_ofFn, hpow, add_lt_add_iff_left]
          exact hsub
        · have hrev : pack (b :: Y) < pack (a :: X) :=
            pack_prefix [] Y X b a hba hlenXY.symm (fun y hy => hbY y (List.mem_cons_of_mem _ hy))
          exact (hlt'.asymm hrev).elim
  simpa only [zero_nadd] using aux 0 (Omega_pos goodOmega_omegaOne) L1 L2 hlen hb1 hb2 ih hlt

private theorem valT_psi_gt_one {k : ℕ} {β : Ordinal.{0}} (hβ0 : β ≠ 0)
    (hβ : β < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0}))) :
    1 < valT (psi k β) := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases hr : β - ω ^ Ordinal.log ω β ≠ 0
    · rw [psi_sum k hβ0 hr, valT_sum_node]
      have hp_pos : ω ^ Ordinal.log ω β ≠ 0 := (opow_pos _ omega0_pos).ne'
      have hp_lt : ω ^ Ordinal.log ω β < β :=
        (lt_add_of_pos_right _ (pos_iff_ne_zero.2 hr)).trans_eq
          (Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hβ0))
      exact (ih _ hp_lt hp_pos (hp_lt.trans hβ)).trans_le (le_nadd_left _ _)
    · push Not at hr
      have hp_eq : ω ^ Ordinal.log ω β = β := by
        have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hβ0)
        rwa [hr, add_zero] at h
      obtain ⟨ξ, hξ, rfl⟩ := principal_preimage
        (hβ.trans (collapse_level_lt_top' (k + 1))) ⟨Ordinal.log ω β, hp_eq.symm⟩
      obtain ⟨q, r, hr_w, hξ_eq⟩ := exists_decomp goodOmega_omegaOne hξ
      have hq_eq : ξ / weight = q := by
        rw [hξ_eq, mul_add_div _ (W_ne_zero goodOmega_omegaOne), div_eq_zero_of_lt hr_w, add_zero]
      have hq_le : q ≤ k := level_index_le_of_lt_level hξ hq_eq hβ
      exact eps_one_lt (valT_psi_collapse_eps hq_le hξ hq_eq)

private theorem dig_mem_digs {j : ℕ} (hj1 : 1 ≤ j) :
    ∀ {n : ℕ}, j ≤ n → ∀ (ξ : Ordinal.{0}), dig big j ξ ∈ digs big n ξ
  | 0, hjn, _ => by omega
  | n + 1, hjn, ξ => by
    rw [digs]
    by_cases hjeq : j = n + 1
    · subst hjeq; simp
    · exact List.mem_cons_of_mem _ (dig_mem_digs hj1 (by omega) ξ)

private theorem mem_stripZeroOrds_of_ne_zero {x : Ordinal.{0}} (hx : x ≠ 0) :
    ∀ {xs : List Ordinal.{0}}, x ∈ xs → x ∈ stripZeroOrds xs
  | [], hm => by simp at hm
  | z :: zs, hm => by
    simp only [stripZeroOrds]
    split_ifs with hz0
    · rcases List.mem_cons.1 hm with rfl | hm'
      · exact (hx hz0).elim
      · exact mem_stripZeroOrds_of_ne_zero hx hm'
    · exact hm

/-- **Strict order preservation** of the direct ordinal-to-tree compiler `psi k` on `[0, Θ_{k+1})`. -/
theorem psi_strictMono (k : ℕ) {α β : Ordinal.{0}}
    (hβ : β < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})))
    (hlt : α < β) : valT (psi k α) < valT (psi k β) := by
  have main : ∀ (γ : Ordinal.{0}) {α β : Ordinal.{0}}, nadd α β = γ →
      β < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) → α < β →
      valT (psi k α) < valT (psi k β) := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro α β hγ hβ_lt hαβ
      have hβ0 : β ≠ 0 := ((bot_le : 0 ≤ α).trans_lt hαβ).ne'
      by_cases hα0 : α = 0
      · subst hα0
        rw [psi_zero, T.leaf, valT_node]; simp only [List.map_nil, Fin.val_zero]
        exact valT_psi_gt_one hβ0 hβ_lt
      · by_cases hrβ : β - ω ^ Ordinal.log ω β ≠ 0
        · set dβ := Ordinal.log ω β
          set pβ := ω ^ dβ
          set rβ := β - pβ
          have hβ_eq : pβ + rβ = β :=
            Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hβ0)
          have hpβ_lt : pβ < β :=
            (lt_add_of_pos_right pβ (pos_iff_ne_zero.2 hrβ)).trans_eq hβ_eq
          have hrβ_lt : rβ < β := Ordinal.sub_omega0_opow_log_lt hβ0
          have hval_β : valT (psi k β) = nadd (valT (psi k pβ)) (valT (psi k rβ)) := by
            rw [psi_sum k hβ0 hrβ, valT_sum_node]
          have hp_lt_sum : valT (psi k pβ) < valT (psi k β) := by
            rw [hval_β]; exact lt_nadd_left (zero_lt_one.trans_le (valT_one_le _))
          rcases lt_trichotomy α pβ with hlt_p | rfl | hgt_p
          · exact (ih _ (hγ ▸ nadd_lt_right hpβ_lt) rfl (hpβ_lt.trans hβ_lt) hlt_p).trans hp_lt_sum
          · exact hp_lt_sum
          · set dα := Ordinal.log ω α
            set pα := ω ^ dα
            set rα := α - pα
            have hα_eq : pα + rα = α :=
              Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hα0)
            have hd_eq : dα = dβ := by
              apply le_antisymm
              · by_contra! hd_gt
                have hβ_lt_d1 : β < ω ^ (dβ + 1) := by
                  rw [← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 β
                have hle_pα : ω ^ (dβ + 1) ≤ pα :=
                  opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hd_gt)
                exact hαβ.not_ge ((hβ_lt_d1.le.trans hle_pα).trans (le_self_add.trans_eq hα_eq))
              · by_contra! hd_lt
                have hα_lt_d1 : α < ω ^ (dα + 1) := by
                  rw [← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 α
                have hle_pβ : ω ^ (dα + 1) ≤ pβ :=
                  opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hd_lt)
                exact hgt_p.not_ge (hα_lt_d1.le.trans hle_pβ)
            have hp_eq : pα = pβ := congrArg (ω ^ ·) hd_eq
            have hrα_pos : rα ≠ 0 := fun h0 => hgt_p.ne' (by rw [← hα_eq, h0, add_zero, hp_eq])
            have hrα_lt_rβ : rα < rβ :=
              (add_lt_add_iff_left pβ).1 (by rwa [← hp_eq, hα_eq, hp_eq, hβ_eq])
            have hrα_lt_α : rα < α := Ordinal.sub_omega0_opow_log_lt hα0
            have hval_α : valT (psi k α) = nadd (valT (psi k pβ)) (valT (psi k rα)) := by
              rw [psi_sum k hα0 hrα_pos, valT_sum_node]
              dsimp only [pα, dα, rα] at hp_eq ⊢
              rw [hp_eq]
            rw [hval_α, hval_β]
            have hγ_sub : nadd rα rβ < γ :=
              hγ ▸ (nadd_lt_left hrα_lt_α).trans (nadd_lt_right hrβ_lt)
            exact nadd_lt_right (ih _ hγ_sub rfl (hrβ_lt.trans hβ_lt) hrα_lt_rβ)
        · push Not at hrβ
          have hpβ_eq : ω ^ Ordinal.log ω β = β := by
            have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hβ0)
            rwa [hrβ, add_zero] at h
          obtain ⟨ξβ, hξβ, hcol_β⟩ := principal_preimage
            (hβ_lt.trans (collapse_level_lt_top' (k + 1))) ⟨Ordinal.log ω β, hpβ_eq.symm⟩
          obtain ⟨qβ, r_β, hr_β_w, hξβ_eq⟩ := exists_decomp goodOmega_omegaOne hξβ
          have hqβ_eq : ξβ / weight = qβ := by
            rw [hξβ_eq, mul_add_div _ (W_ne_zero goodOmega_omegaOne),
              div_eq_zero_of_lt hr_β_w, add_zero]
          have hqβ_le : qβ ≤ k := level_index_le_of_lt_level hξβ hqβ_eq (hcol_β.symm ▸ hβ_lt)
          have heps_β : ω ^ valT (psi k β) = valT (psi k β) :=
            hcol_β ▸ valT_psi_collapse_eps hqβ_le hξβ hqβ_eq
          by_cases hrα : α - ω ^ Ordinal.log ω α ≠ 0
          · set pα := ω ^ Ordinal.log ω α
            set rα := α - pα
            have hα_eq : pα + rα = α :=
              Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hα0)
            have hpα_lt_α : pα < α :=
              (lt_add_of_pos_right pα (pos_iff_ne_zero.2 hrα)).trans_eq hα_eq
            have hrα_lt_α : rα < α := Ordinal.sub_omega0_opow_log_lt hα0
            have hvp : valT (psi k pα) < valT (psi k β) :=
              ih _ (hγ ▸ nadd_lt_left hpα_lt_α) rfl hβ_lt (hpα_lt_α.trans hαβ)
            have hvr : valT (psi k rα) < valT (psi k β) :=
              ih _ (hγ ▸ nadd_lt_left hrα_lt_α) rfl hβ_lt (hrα_lt_α.trans hαβ)
            rw [psi_sum k hα0 hrα, valT_sum_node, ← heps_β]
            exact nadd_lt_opow (heps_β.symm ▸ hvp) (heps_β.symm ▸ hvr)
          · push Not at hrα
            have hpα_eq : ω ^ Ordinal.log ω α = α := by
              have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hα0)
              rwa [hrα, add_zero] at h
            obtain ⟨ξα, hξα, hcol_α⟩ := principal_preimage
              ((hαβ.trans hβ_lt).trans (collapse_level_lt_top' (k + 1)))
              ⟨Ordinal.log ω α, hpα_eq.symm⟩
            obtain ⟨qα, r_α, hr_α_w, hξα_eq⟩ := exists_decomp goodOmega_omegaOne hξα
            have hqα_eq : ξα / weight = qα := by
              rw [hξα_eq, mul_add_div _ (W_ne_zero goodOmega_omegaOne),
                div_eq_zero_of_lt hr_α_w, add_zero]
            have hqα_le : qα ≤ k :=
              level_index_le_of_lt_level hξα hqα_eq (hcol_α.symm ▸ hαβ.trans hβ_lt)
            by_cases hdom_β : ∀ y ∈ canonDigits ξβ, y < α
            · have hξ_lt : ξα < ξβ := by
                by_contra! hξ_ge
                rcases hξ_ge.eq_or_lt with heq_ξ | hlt_ξ
                · exact hαβ.ne (hcol_α.symm.trans ((congrArg collapse heq_ξ.symm).trans hcol_β))
                · have haff_β : affordable ξβ α := by
                    rcases lt_or_ge ξα big with hsmall_α | hhigh_α
                    · have hsmall_β : ξβ < big := hlt_ξ.trans hsmall_α
                      have h0_mem : ξβ ∈ canonDigits ξβ := by
                        have hd0 : dig big 0 ξβ = ξβ := by rw [dig_zero, mod_eq_of_lt hsmall_β]
                        unfold canonDigits; rw [hd0]; simp
                      exact (affordable_small hsmall_β).2 (hdom_β ξβ h0_mem)
                    · have heps_α : ω ^ α = α :=
                        hcol_α ▸ high_candidate_epsilon hhigh_α (collapse_isLeast hξα.le).1
                      refine (affordable_epsilon (hlt_ξ.le.trans hξα.le) heps_α).2 fun j => ?_
                      by_cases hj0 : j = 0
                      · subst hj0
                        exact hdom_β _ (by unfold canonDigits; simp)
                      · obtain ⟨n, hn⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne hr_β_w
                        have hrmod : ξβ % weight = r_β := by
                          rw [hξβ_eq, mul_add_mod_self, mod_eq_of_lt hr_β_w]
                        by_cases hjn : j ≤ n
                        · by_cases hdz : dig big j ξβ = 0
                          · rw [hdz]; exact eps_pos heps_α
                          · have hm_dig : dig big j ξβ ∈ digs big n ξβ :=
                              dig_mem_digs (by omega) hjn ξβ
                            have hm_strip : dig big j ξβ ∈ stripZeroOrds (digs big n ξβ) :=
                              mem_stripZeroOrds_of_ne_zero hdz hm_dig
                            have hm_can : dig big j ξβ ∈ canonDigits ξβ := by
                              rw [canonDigits_eq_of_bound hξβ (hrmod ▸ hn)]
                              exact List.mem_append_left _ hm_strip
                            exact hdom_β _ hm_can
                        · rw [hξβ_eq, dig_W_mul_add,
                            dig_eq_zero_of_lt goodOmega_omegaOne
                              (hn.trans_le (pow_le_pow' goodOmega_omegaOne (by omega : n + 1 ≤ j)))]
                          exact eps_pos heps_α
                  rw [← hcol_α] at haff_β
                  have hlt_col : collapse ξβ < collapse ξα := (collapse_lt_iff hlt_ξ hξα.le).2 haff_β
                  rw [hcol_α, hcol_β] at hlt_col
                  exact hαβ.asymm hlt_col
              have hcoeff_lt : ∀ x ∈ canonDigits ξα, valT (psi k x) < valT (psi k β) := fun x hx => by
                have hx_α : x < α := hcol_α ▸ canonDigits_lt_collapse hξα hx
                exact ih _ (hγ ▸ nadd_lt_left hx_α) rfl hβ_lt (hx_α.trans hαβ)
              have harg_β_lt : weight * qβ + pack (1 :: 1 :: ordDigitPsums k ξβ) < endpoint :=
                W_mul_add_lt_omega ((pack_bound (ordDigitPsums_all_lt_big k ξβ)).trans
                  (pow_lt_W goodOmega_omegaOne _))
              rw [← hcol_α, ← hcol_β, valT_psi_collapse hqα_le hξα hqα_eq,
                valT_psi_collapse hqβ_le hξβ hqβ_eq]
              rcases lt_trichotomy qα qβ with hq_lt | hq_eq_q | hq_gt
              · have harg_lt : weight * qα + pack (1 :: 1 :: ordDigitPsums k ξα) <
                    weight * qβ + pack (1 :: 1 :: ordDigitPsums k ξβ) :=
                  (W_mul_add_lt ((pack_bound (ordDigitPsums_all_lt_big k ξα)).trans
                    (pow_lt_W goodOmega_omegaOne _)) hq_lt).trans_le le_self_add
                refine (collapse_lt_iff harg_lt harg_β_lt.le).2 ?_
                rw [← valT_psi_collapse hqβ_le hξβ hqβ_eq, hcol_β]
                exact affordable_poly' qα (ordDigitPsums_lt_of_digits heps_β hcoeff_lt)
                  heps_β (valT_lt_big _).le
              · subst hq_eq_q
                have hrem_lt : pack (canonDigits ξα) < pack (canonDigits ξβ) := by
                  rw [pack_canonDigits hξα, pack_canonDigits hξβ]
                  have hrm_α : ξα % weight = r_α := by
                    rw [hξα_eq, mul_add_mod_self, mod_eq_of_lt hr_α_w]
                  have hrm_β : ξβ % weight = r_β := by
                    rw [hξβ_eq, mul_add_mod_self, mod_eq_of_lt hr_β_w]
                  rw [hrm_α, hrm_β]
                  exact (add_lt_add_iff_left (weight * qα)).1 (by rwa [← hξα_eq, ← hξβ_eq])
                have hlen_le : (canonDigits ξα).length ≤ (canonDigits ξβ).length := by
                  by_contra! hlen_gt
                  obtain ⟨nα, hnα⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne
                    (mod_lt ξα (W_ne_zero goodOmega_omegaOne))
                  have hcan_eq := canonDigits_eq_of_bound hξα hnα
                  let Aα := stripZeroOrds (digs big nα ξα)
                  have hlen_Aα : (canonDigits ξα).length = Aα.length + 1 := by
                    rw [hcan_eq, List.length_append, List.length_singleton]
                  have hAα_ne : Aα ≠ [] := fun h0 => by
                    rw [h0, List.length_nil] at hlen_Aα
                    have := canonDigits_nonempty ξβ
                    have : 1 ≤ (canonDigits ξβ).length := List.length_pos_iff.2 this
                    omega
                  obtain ⟨a0, restA, hAα_cons⟩ := List.exists_cons_of_ne_nil hAα_ne
                  have ha0_pos : 0 < a0 := stripZeroOrds_head_pos hAα_cons
                  have hlo : big ^ Aα.length ≤ pack (canonDigits ξα) := by
                    rw [hcan_eq, show stripZeroOrds (digs big nα ξα) = Aα from rfl, hAα_cons]
                    simp only [List.cons_append, pack, List.length_append, List.length_cons]
                    exact (le_mul_left _ ha0_pos).trans le_self_add
                  have hhi : pack (canonDigits ξβ) < big ^ (canonDigits ξβ).length :=
                    pack_bound fun c hc => (canonDigits_lt_collapse hξβ hc).trans
                      (collapse_isLeast hξβ.le).1.1
                  have hpow : big ^ (canonDigits ξβ).length ≤ big ^ Aα.length :=
                    pow_le_pow' goodOmega_omegaOne (by omega)
                  exact hrem_lt.not_gt (hhi.trans_le (hpow.trans hlo))
                have hpack_11_lt : pack (1 :: 1 :: ordDigitPsums k ξα) <
                    pack (1 :: 1 :: ordDigitPsums k ξβ) := by
                  rcases hlen_le.lt_or_eq with hlen_lt | hlen_eq
                  · have h1 : pack (1 :: 1 :: ordDigitPsums k ξα) <
                        big ^ (1 :: 1 :: ordDigitPsums k ξα).length :=
                      pack_bound (ordDigitPsums_all_lt_big k ξα)
                    have h2 : big ^ (1 :: 1 :: ordDigitPsums k ξα).length ≤
                        big ^ ((1 :: 1 :: ordDigitPsums k ξβ).length - 1) := by
                      apply pow_le_pow' goodOmega_omegaOne
                      simp only [List.length_cons, ordDigitPsums_length]; omega
                    exact h1.trans_le (h2.trans
                      (pack_pos_ge_pow (by simp) (ordDigitPsums_all_ge_one k ξβ)))
                  · have hp := psums_lex_lt k hlen_eq
                      (fun x hx => (canonDigits_lt_collapse hξα hx).trans (collapse_isLeast hξα.le).1.1)
                      (fun y hy => (canonDigits_lt_collapse hξβ hy).trans (collapse_isLeast hξβ.le).1.1)
                      (fun x hx y hy hxy => by
                        have hx_α : x < α := hcol_α ▸ canonDigits_lt_collapse hξα hx
                        have hy_β : y < β := hcol_β ▸ canonDigits_lt_collapse hξβ hy
                        have hγ_xy : nadd x y < γ :=
                          hγ ▸ (nadd_lt_left hx_α).trans (nadd_lt_right hy_β)
                        exact ih _ hγ_xy rfl (hy_β.trans hβ_lt) hxy)
                      hrem_lt
                    change pack (1 :: 1 :: ordDigitPsums k ξα) < pack (1 :: 1 :: ordDigitPsums k ξβ)
                    simp only [pack, List.length_cons, ordDigitPsums_length, hlen_eq,
                      add_lt_add_iff_left]
                    exact hp
                have harg_lt : weight * qα + pack (1 :: 1 :: ordDigitPsums k ξα) <
                    weight * qα + pack (1 :: 1 :: ordDigitPsums k ξβ) :=
                  (add_lt_add_iff_left _).2 hpack_11_lt
                refine (collapse_lt_iff harg_lt harg_β_lt.le).2 ?_
                rw [← valT_psi_collapse hqβ_le hξβ hqβ_eq, hcol_β]
                exact affordable_poly' qα (ordDigitPsums_lt_of_digits heps_β hcoeff_lt)
                  heps_β (valT_lt_big _).le
              · have hrev : ξβ < ξα := by
                  rw [hξα_eq, hξβ_eq]
                  exact (W_mul_add_lt hr_β_w hq_gt).trans_le le_self_add
                exact (hξ_lt.asymm hrev).elim
            · push Not at hdom_β
              obtain ⟨y, hy_mem, hα_le_y⟩ := hdom_β
              have hy_β : y < β := hcol_β ▸ canonDigits_lt_collapse hξβ hy_mem
              have hy_val : valT (psi k y) < valT (psi k β) := by
                rw [← hcol_β]
                exact valT_psi_child_lt hqβ_le hξβ hqβ_eq hy_mem
              rcases hα_le_y.eq_or_lt with rfl | hα_lt_y
              · exact hy_val
              · exact (ih _ (hγ ▸ nadd_lt_right hy_β) rfl (hy_β.trans hβ_lt) hα_lt_y).trans hy_val
  exact main (nadd α β) rfl hβ hlt

theorem psi_reflect (k : ℕ) {u v : Ordinal.{0}}
    (hu : u < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})))
    (hlt : v < u) : ¬ T.Emb (psi k u) (psi k v) :=
  not_emb_of_valT_lt (psi_strictMono k hu hlt)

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
  have h0_mod : (0 : Ordinal.{0}) % weight < big ^ 1 := by
    rw [zero_mod, pow_one]; exact Omega_pos goodOmega_omegaOne
  have hcan0 : canonDigits 0 = [0] := by
    rw [canonDigits_eq_of_bound h0_ep h0_mod]
    simp [digs, stripZeroOrds]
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
          (canonDigits_length_le_norm hξ).trans hn
        have hmem_sz : ∀ c ∈ canonDigits ξ, (psi k c).size ≤ sizeBound n + 3 := fun c hc => by
          obtain ⟨j, hcj⟩ := canonDigits_mem_dig hc
          rcases norm_collapse_digit hξ j with hlt_n | ⟨h1, _⟩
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
    ∃ ys, BadWL b ys ∧ xs.length ≤ ys.length ∧
      ∀ y ∈ ys, ∃ t ∈ xs, ∃ c, y = pair t c := by
  induction xs generalizing k b with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, le_rfl, by simp⟩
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
    · have := hroom (M + 1)
      simp only [List.length_cons, List.length_append]; omega
    · intro y hy
      rcases List.mem_append.1 hy with h | h
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h
        exact ⟨t, by simp, c, rfl⟩
      · obtain ⟨w, hw, c, rfl⟩ := hkeys y h
        exact ⟨w, List.mem_cons_of_mem _ hw, c, rfl⟩

private theorem mapped_bad' {L K : Type} (f : L → K) (g : K → L) (h : ∀ x, g (f x) = x)
    {m : ℕ} {xs : List (T L)} (hx : BadWL m xs) : BadWL m (xs.map (T.map f)) := by
  constructor
  · intro i hi; simpa only [List.getElem_map, size_map] using hx.size_le i (by simpa using hi)
  · intro i j hj hij
    simp only [List.getElem_map]
    exact not_emb_map f g h (hx.no_emb i j (by simpa using hj) hij)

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
  have body := mapped_bad' e e.symm e.symm_apply_apply ok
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
    exact mapped_bad' a.succAbove (a.insertNth ⟨0, hk⟩ id) (by simp) h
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

/-- **Uniform `fgh 4` lower bound for `TREE(n)` (`n ≥ 3`)**: prepending `n - 3` fresh leaves to
the shifted 12-tree `TREE(3)` + clock sequence yields `n + 9 + fgh 4 (n + 26) ≤ treeNumber n`
for all `n ≥ 3` uniformly, with zero `n ≤ 12` vs `n ≥ 13` case split. -/
theorem treeNumber_ge_fgh4 {n : ℕ} (hn : 3 ≤ n) :
    n + 9 + fgh 4 (n + 26) ≤ treeNumber n := by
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
  rw [show 3 + d + 9 + 17 = 3 + d + 26 by omega] at hlen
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

/-- **Uniform mixed data+clock opening** for all `r ≥ 2`: uses `Option (Fin r)` (`r + 1 ≥ 3`
labels) to embed a maximal `TREE(r + 1)` sequence (minus its first leaf) under two wrappers after
a 2-tree tag-excluding header, achieving opening length `treeNumber (r + 1) + 1` uniformly
without splitting `r = 2` vs `r ≥ 3`. -/
private theorem prepend_mixed_opening {r b : ℕ} (hr : 2 ≤ r)
    {ys : List (T (Option (Fin r)))} (legal : BadWL b ys)
    (shape : ∀ y ∈ ys, ∃ t c, y = timed ⟨0, by omega⟩ t c)
    (hroom : b ≤ treeNumber (r + 1) + 2) :
    treeNumber (r + 1) + 1 + ys.length < treeNumber (r + 2) := by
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
  rw [← hpre_len]
  refine prepend_disjoint_opening hp legal (by omega) fun s hs y hy he => ?_
  obtain ⟨u, c, rfl⟩ := shape y hy
  rcases List.mem_append.1 hs with h | h
  · simp only [firstPair, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact mixed_avoids z0 z0 (t := T.leaf tag) (by simp [tag, cnt, cntL]) u c he
    · exact mixed_avoids z0 z1 (t := T.leaf blue) (by simp [blue, cnt, cntL]) u c
        (child_emb he _ _ rfl (mix blue) (by simp))
  · obtain ⟨v, _, rfl⟩ := List.mem_map.1 h
    exact mixed_avoids z0 z1 (t := wrap blue (T.map f v)) (by simp [wrap, blue, cnt]) u c he

/-! ## 7. Fast-growing dominance, main lower bound, and ordinal minimality -/

private def S_fgh (k : ℕ) : ℕ := (fgh 2)^[k] 30
private def A_fgh (k : ℕ) : ℕ := fgh 4 (k + 16)
private def g_fgh (k : ℕ) : ℕ := sizeBound (runNorm (k + 1)) + 1

private theorem S_fgh_succ (k : ℕ) : S_fgh (k + 1) = fgh 2 (S_fgh k) :=
  Function.iterate_succ_apply' (fgh 2) k 30

private theorem S_fgh_base (k : ℕ) : k + 30 ≤ S_fgh k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [S_fgh_succ]
    have := fgh_infl 2 (S_fgh k) (by omega)
    omega

private theorem S_fgh_mono : Monotone S_fgh :=
  fun _ _ h => iter_mono (fgh_infl 2) (by decide : 2 ≤ 30) h

private theorem pow_four_le_fgh_two : ∀ z : ℕ, 16 ≤ z → (2 * z) ^ 4 ≤ fgh 2 z
  | 0, h => by omega
  | z + 1, h => by
    by_cases hz : z = 15
    · subst hz; rw [fgh_two]; decide
    · have ih := pow_four_le_fgh_two z (by omega)
      rw [fgh_two] at ih ⊢
      rw [Nat.pow_succ' (m := 2) (n := z)]
      have hz16 : 16 ≤ z := by omega
      have hz2 : 16 * z ≤ z * z := Nat.mul_le_mul_right z hz16
      have hz3 : 16 * (z * z) ≤ z * (z * z) := Nat.mul_le_mul_right (z * z) hz16
      have hz4 : 16 * (z * (z * z)) ≤ z * (z * (z * z)) :=
        Nat.mul_le_mul_right (z * (z * z)) hz16
      have hstep : (2 * (z + 1)) ^ 4 ≤ 2 * (2 * z) ^ 4 := by nlinarith
      have hmul : 2 * (2 ^ z * z) ≤ 2 * 2 ^ z * (z + 1) := by nlinarith
      exact hstep.trans ((Nat.mul_le_mul_left 2 ih).trans hmul)

private theorem fourth_step (k : ℕ) : (2 * S_fgh k) ^ 4 ≤ S_fgh (k + 1) := by
  rw [S_fgh_succ]
  exact pow_four_le_fgh_two (S_fgh k) (by have := S_fgh_base k; omega)

private theorem runNorm_le_S (k : ℕ) : runNorm k ≤ S_fgh k := by
  induction k with
  | zero => exact (by decide : 6 ≤ 30).trans (S_fgh_base 0)
  | succ k ih =>
    rw [runNorm]
    apply le_trans _ (fourth_step k)
    dsimp only [stepNorm]
    have b := S_fgh_base k
    have h1 : runNorm k + 4 ≤ 2 * S_fgh k := by omega
    have h2 : runNorm k + (k + 2) + 4 ≤ 2 * S_fgh k := by omega
    have hmul := Nat.mul_le_mul h1 h2
    have hp : 1 ≤ (2 * S_fgh k) * (2 * S_fgh k) := by nlinarith
    nlinarith [Nat.mul_le_mul_left ((2 * S_fgh k) * (2 * S_fgh k)) hp]

private theorem sizeBound_le_S (k : ℕ) : sizeBound k ≤ S_fgh k := by
  induction k with
  | zero => exact (by decide : 1 ≤ 30).trans (S_fgh_base 0)
  | succ k ih =>
    apply le_trans _ (fourth_step k)
    change (k + 4) * (k + 4) * (k + 4) * (sizeBound k + 4) ≤ _
    have b := S_fgh_base k
    have h : k + 4 ≤ 2 * S_fgh k := by omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h) h)
      (by omega : sizeBound k + 4 ≤ 2 * S_fgh k)).trans (le_of_eq (by ring))

private theorem fgh_room (k : ℕ) : 4 * (g_fgh k + k + 10) ≤ A_fgh k := by
  have h30 : 30 ≤ fgh 2 16 := by rw [fgh_two]; decide
  have hS1 : S_fgh (k + 1) ≤ fgh 3 (k + 16) := by
    calc S_fgh (k + 1) = (fgh 2)^[k + 1] 30 := rfl
      _ ≤ (fgh 2)^[k + 1] (fgh 2 16) := iter_mono_arg (fgh_mono 2) (k + 1) h30
      _ = (fgh 2)^[k + 2] 16 := (Function.iterate_succ_apply (fgh 2) (k + 1) 16).symm
      _ ≤ (fgh 2)^[k + 2] (k + 16) := iter_mono_arg (fgh_mono 2) (k + 2) (by omega)
      _ ≤ (fgh 2)^[k + 16] (k + 16) := iter_mono (fgh_infl 2) (by omega) (by omega)
      _ = fgh 3 (k + 16) := rfl
  let u := runNorm (k + 1)
  let z := fgh 3 (k + 16)
  have hu : u ≤ z := (runNorm_le_S (k + 1)).trans hS1
  have hz30 : 30 ≤ z := (by have := S_fgh_base (k + 1); omega : 30 ≤ S_fgh (k + 1)).trans hS1
  have hzk : k + 10 ≤ z := (by have := S_fgh_base (k + 1); omega : k + 10 ≤ S_fgh (k + 1)).trans hS1
  have hS2 : S_fgh u ≤ (fgh 3)^[2] (k + 16) := by
    calc S_fgh u ≤ S_fgh z := S_fgh_mono hu
      _ = (fgh 2)^[z] 30 := rfl
      _ ≤ (fgh 2)^[z] z := iter_mono_arg (fgh_mono 2) z hz30
      _ = fgh 3 z := rfl
  let w := (fgh 3)^[2] (k + 16)
  have hzw : z ≤ w := Nat.le_of_succ_le (fgh_infl 3 z (by omega))
  have hsz : sizeBound u ≤ w := (sizeBound_le_S u).trans hS2
  have hw2 : 4 * (g_fgh k + k + 10) ≤ fgh 2 w := by
    rw [fgh_two]
    have hpow : 16 ≤ 2 ^ w :=
      (by decide : 16 ≤ 2 ^ 30).trans (Nat.pow_le_pow_right (by decide) (hz30.trans hzw))
    have hmul : 16 * w ≤ 2 ^ w * w := Nat.mul_le_mul_right w hpow
    unfold g_fgh
    change 4 * (sizeBound u + 1 + k + 10) ≤ 2 ^ w * w
    omega
  have hw3 : fgh 2 w ≤ fgh 3 w := by
    rw [fgh_succ 2 w]
    simpa only [Function.iterate_one] using iter_mono (fgh_infl 2) (by omega) (by omega : 1 ≤ w)
  have hw4 : fgh 3 w ≤ A_fgh k := by
    change (fgh 3)^[3] (k + 16) ≤ (fgh 3)^[k + 16] (k + 16)
    exact iter_mono (fgh_infl 3) (by omega) (by omega)
  exact hw2.trans (hw3.trans hw4)

/-- **Unified trace simulation below `Θ_r`** (`r ≥ 2`): serves both the main lower bound
`H_Λ(n - 2) < TREE(n)` and ordinal minimality (`below_limitOrdinal_lt_TREE`). -/
theorem lower_below {r k x : ℕ} (hr : 2 ≤ r) (hk : 12 ≤ k) {a : Ordinal.{0}}
    (ha : a < collapse (weight * (r : Ordinal.{0})))
    (hnorm : norm a ≤ runNorm (k + 1)) (hx : x ≤ k)
    (hopen : fgh 4 (k + 16) ≤ treeNumber (r + 1) + 2) :
    hardy semSteps a x < treeNumber (r + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have ha_top : a < limitOrdinal := ha.trans (collapse_level_lt_top' (m + 1))
  let stList := states semSteps a x
  let xs := stList.map (psi m)
  have mon : Monotone A_fgh := fun _ _ h => fgh_mono 4 (by omega)
  have st := states_spec semSteps a x
  obtain ⟨ys, legal, len, shape⟩ := clock_blocks_of_pair (timed (⟨0, by omega⟩ : Fin (m + 1)))
    (fun t c => by simp [timed, T.size, T.sizeL, size_map, Nat.add_assoc]) (timed_reflect _)
    g_fgh A_fgh mon fgh_room 12 (fun M h => clock_uniform M h) xs k (A_fgh k) hk le_rfl
    (fun j hj => by
      have hj' : j < stList.length := by simpa [xs] using hj
      have hst_top : stList[j] < limitOrdinal :=
        (st.2.2 _ (List.getElem_mem hj')).trans_lt ha_top
      have hst_norm : norm stList[j] ≤ runNorm ((k + 1) + j) :=
        states_norm_le ha_top hnorm (by omega : x ≤ (k + 1) + 2) j hj'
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
  have hs : hardy semSteps a x ≤ x + xs.length := by
    simpa only [xs, stList, List.length_map] using st.1
  have shape' : ∀ y ∈ ys, ∃ t c, y = timed ⟨0, by omega⟩ t c := by
    intro y hy; obtain ⟨t, _, c, h⟩ := shape y hy; exact ⟨t, c, h⟩
  have hroom := fgh_room k
  have hAk : A_fgh k = fgh 4 (k + 16) := rfl
  have hle_tot : hardy semSteps a x ≤ treeNumber (m + 1 + 1) + 1 + ys.length := by
    have : x < A_fgh k := by omega
    omega
  exact hle_tot.trans_lt (prepend_mixed_opening hr legal shape' (hAk ▸ hopen))

/-- **Main Lower Bound** for `i ≥ 2`: `H_Λ(i) < TREE(i + 2)` with zero `i = 2` vs `i ≥ 3` split. -/
theorem lower_ge_two {n : ℕ} (hn : 2 ≤ n) :
    hardy semSteps limitOrdinal n < treeNumber (n + 2) := by
  let b := collapse (weight * (n : Ordinal.{0}))
  have hlim_b : IsSuccLimit b := by
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    exact eps_limit (collapse_level_eps q)
  have hb_top : b < limitOrdinal := collapse_level_lt_top' n
  let a := semSteps.bracket b n
  have ha_b : a < b := semSteps.lt b hlim_b n
  let k := n + 10
  have ha_norm : norm a ≤ runNorm (k + 1) := by
    have h1 := norm_sem_bracket_le hb_top hlim_b n
    rw [norm_collapse_level n] at h1
    have h2 : 2 ≤ runNorm k := (by decide : 2 ≤ 6).trans (runNorm_mono (Nat.zero_le k))
    exact h1.trans (stepNorm_mono h2 (by dsimp [k]; omega))
  have hopen : fgh 4 (k + 16) ≤ treeNumber (n + 1) + 2 := by
    have hf := treeNumber_ge_fgh4 (n := n + 1) (by omega)
    have hmono : fgh 4 (k + 16) ≤ fgh 4 (n + 1 + 26) := fgh_mono 4 (by dsimp [k]; omega)
    omega
  rw [hardy_limit _ (eps_limit top_epsilon), sem_top, hardy_limit _ hlim_b]
  exact lower_below hn (by dsimp [k]; omega) ha_b ha_norm (by dsimp [k]; omega) hopen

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

private theorem fgh_mono_level {i j z : ℕ} (hij : i ≤ j) (hz : 2 ≤ z) : fgh i z ≤ fgh j z := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [fgh_succ]
    simpa only [Function.iterate_one] using iter_mono (fgh_infl m) hz (by omega : 1 ≤ z)

private theorem iter_fgh_add (D : ℕ) : ∀ m {z : ℕ}, 2 ≤ z → z + m ≤ (fgh D)^[m] z
  | 0, _, _ => le_rfl
  | m + 1, z, hz => by
    have ih := iter_fgh_add D m hz
    rw [Function.iterate_succ_apply']
    have hstep := fgh_infl D ((fgh D)^[m] z) (by omega)
    omega

private theorem fgh_le_hardy_endpoint (m n : ℕ) (hn : 2 * m + 2 ≤ n) :
    fgh m (n + 1) ≤ hardy semSteps limitOrdinal n := by
  let b := collapse (weight * (n : Ordinal.{0}))
  have hn1 : 1 ≤ n := by omega
  have he : ω ^ b = b := by
    simpa only [Nat.sub_add_cancel hn1] using collapse_level_eps (n - 1)
  have hb_top : b < limitOrdinal := collapse_level_lt_top' n
  have hω : ω < b := by simpa only [opow_one] using eps_opow_lt he (eps_one_lt he)
  have ht_lt : ω ^ (m : Ordinal.{0}) < b :=
    eps_opow_lt he ((natCast_lt_omega0 m).trans hω)
  have ht_norm : norm (ω ^ (m : Ordinal.{0})) ≤ n := by
    have h := norm_omega_pow m
    split_ifs at h <;> omega
  obtain ⟨y, hy, hgo⟩ := hit_norm hb_top ht_lt ht_norm
  rw [hardy_limit _ (eps_limit top_epsilon), sem_top, hgo.same_output, finite_power_eval m]
  exact fgh_mono m (by omega : n + 1 ≤ y)

/-- **Ordinal Minimality of `Λ` (Corollary 2.9)**: for every `α < Λ` and `d : ℕ`,
`H_α(x) < TREE(n)` for all sufficiently large `n` and all `x ≤ H_{ω^d}(n)`. -/
theorem below_limitOrdinal_lt_TREE {α : Ordinal.{0}} (hα : α < limitOrdinal) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ≤ hardy semSteps (ω ^ (d : Ordinal.{0})) n,
      hardy semSteps α x < treeNumber n := by
  obtain ⟨r₀, hr₀⟩ := sem_cofinal le_rfl (eps_limit top_epsilon) hα
  rw [sem_top] at hr₀
  let s₀ := norm α
  let D := d + 4
  refine ⟨max (r₀ + 4) (max (s₀ + 20) (2 * (D + 1) + 6)), fun n hn x hx => ?_⟩
  rw [finite_power_eval d] at hx
  let r := n - 2
  let k := max 12 (max s₀ (fgh d n))
  have hr2 : 2 ≤ r := by omega
  have hr0_le : r₀ ≤ r := by omega
  have hα_r : α < collapse (weight * (r : Ordinal.{0})) := by
    rcases hr0_le.eq_or_lt with h | h
    · rwa [← h]
    · have hmono := sem_strictMono le_rfl (eps_limit top_epsilon) h
      rw [sem_top, sem_top] at hmono
      exact hr₀.trans hmono
  have hfd_D : fgh d n ≤ fgh D n := fgh_mono_level (by omega) (by omega)
  have hn_lt_fD : n + 1 ≤ fgh D n := fgh_infl D n (by omega)
  have hk_le : k ≤ fgh D n := max_le (by omega) (max_le (by omega) hfd_D)
  have hk16 : k + 16 ≤ fgh D (fgh D n) := by
    have h2 : k + 16 ≤ fgh 1 (fgh D n) := by rw [fgh_one]; omega
    exact h2.trans (fgh_mono_level (by omega : 1 ≤ D) (by omega))
  have hA_le : fgh 4 (k + 16) ≤ (fgh D)^[3] n := by
    have h4 : fgh 4 (k + 16) ≤ fgh D (k + 16) := fgh_mono_level (by omega) (by omega)
    have hstep : fgh D (k + 16) ≤ fgh D (fgh D (fgh D n)) := fgh_mono D hk16
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h4.trans hstep
  have hn_iter : n ≤ (fgh D)^[3] (n - 3) := by
    have h := iter_fgh_add D 3 (z := n - 3) (by omega)
    omega
  have h3_le : (fgh D)^[3] n ≤ fgh (D + 1) (n - 3) := by
    have h6 : (fgh D)^[3] n ≤ (fgh D)^[6] (n - 3) := by
      simpa only [← Function.iterate_add_apply] using iter_mono_arg (fgh_mono D) 3 hn_iter
    rw [fgh_succ]
    exact h6.trans (iter_mono (fgh_infl D) (by omega) (by omega : 6 ≤ n - 3))
  have hopen : fgh 4 (k + 16) ≤ treeNumber (r + 1) + 2 := by
    have h1 : fgh (D + 1) (n - 3) ≤ hardy semSteps limitOrdinal (n - 4) := by
      simpa only [show n - 4 + 1 = n - 3 by omega] using
        fgh_le_hardy_endpoint (D + 1) (n - 4) (by omega)
    have h2 : hardy semSteps limitOrdinal (n - 4) < treeNumber r := by
      simpa only [show n - 4 + 2 = r by omega] using hardy_lt_TREE_add_two (n - 4)
    have h3 : treeNumber r ≤ treeNumber (r + 1) := treeNumber_le_succ r
    omega
  have hnorm_α : norm α ≤ runNorm (k + 1) := by
    have hs0_k : s₀ ≤ k := (le_max_left ..).trans (le_max_right ..)
    have hb := base_le_runNorm (k + 1)
    dsimp [s₀] at hs0_k
    omega
  have hres := lower_below hr2 (le_max_left ..) hα_r hnorm_α
    (hx.trans ((le_max_right ..).trans (le_max_right ..))) hopen
  simpa only [show r + 2 = n by omega] using hres

end
end TreeLean.Semantic

