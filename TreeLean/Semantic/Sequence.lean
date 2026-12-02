import TreeLean.Semantic.Clauses

/-!
# Direct `VT`-free construction and uniqueness of fundamental sequences on `[0, Λ]`

This module establishes Proposition 2.7 (existence, uniqueness, extension invariance, and strict
monotonicity) and Corollary 2.12 directly on `Ordinal.{0}` without auxiliary notation trees:
* `semSteps`: constructed directly by transfinite recursion on `a : Ordinal.{0}`;
* `sem_brackets` and `sem_hardyOn`: existence in Proposition 2.7;
* `brackets_agree` and `hardy_agrees`: uniqueness and extension invariance;
* `strictMono_of_clauses` and `sem_strictMono`: strict monotonicity at every limit `α ≤ Λ`.
-/

namespace TreeLean.Semantic
open Ordinal Order TreeLean.Theta TreeLean.FDW
noncomputable section
open Classical

/-! ## 1. Base-`Ω` digit helpers for `Multiple` and `principalStep` -/

theorem not_isSuccLimit_one : ¬ IsSuccLimit (1 : Ordinal.{0}) := by
  have h : (1 : Ordinal.{0}) = 0 + 1 := by simp
  rw [h]
  exact not_isSuccLimit_succ 0

theorem lt_big_le_endpoint {x : Ordinal.{0}} (hx : x < big) : x ≤ endpoint :=
  hx.le.trans (big_le_weight.trans (le_mul_left weight omega0_pos))

theorem big_dvd_digit_any {V : Ordinal.{0}} {d : ℕ} (u : Ordinal.{0}) (hdvd : big ^ (d + 2) ∣ V) :
    big ∣ V + big ^ (d + 1) * u :=
  ord_dvd_add (by simpa using (pow_dvd_pow big (by omega : 1 ≤ d + 2)).trans hdvd)
    (dvd_mul_of_dvd_left (by simpa using pow_dvd_pow big (Nat.succ_pos d)) u)

theorem weight_principal : IsPrincipal (· + ·) weight := by
  change IsPrincipal (· + ·) (omegaOne ^ ω)
  rw [← goodOmega_omegaOne.opow_eq, ← opow_mul]
  exact isPrincipal_add_omega0_opow _

theorem dig_dvd_zero {W : Ordinal.{0}} {k j : ℕ} (hdvd : big ^ k ∣ W) (hj : j < k) :
    dig big j W = 0 := by
  have hj1 : big ^ (j + 1) ∣ W := (pow_dvd_pow big (by omega : j + 1 ≤ k)).trans hdvd
  rw [dig, mod_eq_zero_of_dvd hj1, zero_div]

theorem dig_add_pow_cases {W u : Ordinal.{0}} {m : ℕ}
    (hdvd : big ^ (m + 1) ∣ W) (hu : u < big) (j : ℕ) :
    (j < m → dig big j (W + big ^ m * u) = 0) ∧
    (j = m → dig big j (W + big ^ m * u) = u) ∧
    (m + 1 ≤ j → dig big j (W + big ^ m * u) = dig big j W) := by
  refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
  · have hd1 : big ^ (j + 1) ∣ W := (pow_dvd_pow big (by omega : j + 1 ≤ m + 1)).trans hdvd
    have hd2 : big ^ (j + 1) ∣ big ^ m * u :=
      dvd_mul_of_dvd_left (pow_dvd_pow big (by omega : j + 1 ≤ m)) u
    rw [dig, mod_eq_zero_of_dvd (ord_dvd_add hd1 hd2), zero_div]
  · subst hj
    obtain ⟨w, rfl⟩ := hdvd
    rw [dig_mul_add (by omega : j < j + 1)]
    simpa only [add_zero] using dig_top goodOmega_omegaOne (k := j) hu (pow_pos' goodOmega_omegaOne j)
  · have hsmall : big ^ m * u < big ^ j := by
      have h1 : big ^ m * u < big ^ (m + 1) := by
        rw [pow_succ]
        exact (mul_lt_mul_iff_right₀ (pow_pos' goodOmega_omegaOne m)).2 hu
      exact h1.trans_le (pow_le_pow' goodOmega_omegaOne hj)
    have hsmall' := hsmall.trans_le (pow_le_pow' goodOmega_omegaOne (Nat.le_succ j))
    rw [dig, (add_div_mod_of_lt (pow_principal goodOmega_omegaOne _)
        (pow_ne_zero' goodOmega_omegaOne _) hsmall').2,
      (add_div_mod_of_lt (pow_principal goodOmega_omegaOne _)
        (pow_ne_zero' goodOmega_omegaOne _) hsmall).1]
    rfl

theorem dig_add_small_zero {W g : Ordinal.{0}} (hdvd : big ∣ W) (hg : g < big) :
    dig big 0 (W + g) = g := by
  have hd1 : big ^ (0 + 1) ∣ W := by simpa using hdvd
  simpa only [pow_zero, one_mul] using (dig_add_pow_cases hd1 hg 0).2.1 rfl

theorem dig_add_small_pos {W g : Ordinal.{0}} (hdvd : big ∣ W) (hg : g < big) {j : ℕ}
    (hj : 1 ≤ j) : dig big j (W + g) = dig big j W := by
  have hd1 : big ^ (0 + 1) ∣ W := by simpa using hdvd
  simpa only [pow_zero, one_mul] using (dig_add_pow_cases hd1 hg j).2.2 hj

theorem limit_of_ne_zero_succ {v : Ordinal.{0}} (hz : v ≠ 0) (hp : ¬ ∃ u, v = u + 1) :
    IsSuccLimit v := by
  rcases zero_or_succ_or_isSuccLimit v with h | ⟨u, h⟩ | h
  · exact (hz h).elim
  · exact (hp ⟨u, h.symm⟩).elim
  · exact h

/-- For every `v < Ω`, `ϑ(v + 1) = ϑ(v) · ω`. -/
theorem collapse_succ_small {v : Ordinal.{0}} (hv : v < big) :
    collapse (v + 1) = collapse v * ω := by
  have hv1 : v + 1 < big := add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) hv
  obtain ⟨hb_lt, ⟨e, he⟩, haff_v, _⟩ := (small_spec hv).1
  have hvb : v < collapse v := (affordable_small hv).1 haff_v
  have hb_pos : 0 < collapse v := (bot_le : 0 ≤ v).trans_lt hvb
  refine le_antisymm ?_ ?_
  · have hbw_eq : collapse v * ω = ω ^ (e + 1) := by rw [he, opow_add_one]
    have he_lt : e < big := (right_le_opow e one_lt_omega0).trans_lt (he ▸ hb_lt)
    have hbw_lt : collapse v * ω < big := hbw_eq ▸
      pres_opow (e + 1) (add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) he_lt)
    have hv1_lt : v + 1 < collapse v * ω :=
      (Order.add_one_le_of_lt hvb).trans_lt (lt_mul_of_one_lt_right hb_pos one_lt_omega0)
    refine (small_spec hv1).2 ⟨hbw_lt, ⟨e + 1, hbw_eq⟩, (affordable_small hv1).2 hv1_lt,
      fun z hzv1 _ => ?_⟩
    have hzv : z ≤ v := Order.lt_add_one_iff.1 hzv1
    rcases hzv.lt_or_eq with hlt | rfl
    · have hc := (collapse_lt_iff hlt (lt_big_le_endpoint hv)).2
        ((affordable_small (hlt.trans hv)).2 (hlt.trans hvb))
      exact hc.trans (lt_mul_of_one_lt_right hb_pos one_lt_omega0)
    · exact lt_mul_of_one_lt_right hb_pos one_lt_omega0
  · obtain ⟨_, ⟨e', he'⟩, haff_v1, _⟩ := (small_spec hv1).1
    have hv_lt1 : v < collapse (v + 1) := (lt_add_one v).trans ((affordable_small hv1).1 haff_v1)
    have hlt : collapse v < collapse (v + 1) :=
      (collapse_lt_iff (lt_add_one v) (lt_big_le_endpoint hv1)).2 ((affordable_small hv).2 hv_lt1)
    have hexp : e + 1 ≤ e' :=
      Order.add_one_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).1 (he ▸ he' ▸ hlt))
    calc collapse v * ω = ω ^ (e + 1) := by rw [he, opow_add_one]
      _ ≤ ω ^ e' := (isNormal_opow one_lt_omega0).monotone hexp
      _ = collapse (v + 1) := he'.symm

theorem multiple_ne_level_zero_ge_big {U : Multiple} (hu : U.valid) (hne : U ≠ .level 0) :
    big ≤ U.value := by
  cases U with
  | level q =>
    cases q with
    | zero => exact (hne rfl).elim
    | succ q => exact big_le_weight_mul_succ q
  | digit V d c =>
    have h1 : big ≤ big ^ (d + 1) * c := by
      calc big = big ^ 1 * 1 := by simp
        _ ≤ big ^ (d + 1) * 1 := mul_le_mul_left (pow_le_pow' goodOmega_omegaOne (by omega)) 1
        _ ≤ big ^ (d + 1) * c := mul_le_mul_right (Order.one_le_iff_pos.2 hu.2.1) _
    exact h1.trans le_add_self

/-! ## 2. Strictly descending bound `principalStep ... < collapse (U.value + g)` -/

theorem step_lt_collapse (s : LimitSteps) {U : Multiple} (hu : U.valid) {g z : Ordinal.{0}}
    (hg : g < big) (room : U.value + g < endpoint) (hne : U ≠ .level 0)
    (hz_lt : z < collapse (U.value + g)) (hz_big : z < big) (n : ℕ) :
    U.step s (Set.Iic endpoint) collapse collapse g z n < collapse (U.value + g) := by
  let α := collapse (U.value + g)
  have hU_ge : big ≤ U.value := multiple_ne_level_zero_ge_big hu hne
  have hα_eps : ω ^ α = α :=
    high_candidate_epsilon (hU_ge.trans le_self_add) (collapse_isLeast room.le).1
  have hα_aff : affordable (U.value + g) α := (collapse_isLeast room.le).1.2.2.1
  cases U with
  | level q =>
    cases q with
    | zero => exact (hne rfl).elim
    | succ q =>
      simp only [Multiple.step]
      have harg_lt : weight * q + big ^ n + z < weight * ((q + 1 : ℕ) : Ordinal.{0}) + g := by
        have h1 : big ^ n + z < weight :=
          (pow_principal goodOmega_omegaOne (n + 1)
            (pow_lt_pow' goodOmega_omegaOne (Nat.lt_succ_self n))
            (hz_big.trans_le (by simpa using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos n)))).trans
          (pow_lt_W goodOmega_omegaOne (n + 1))
        rw [add_assoc]
        exact (W_mul_add_lt_succ h1).trans_le le_self_add
      refine (collapse_lt_iff harg_lt room.le).2
        ((affordable_epsilon (harg_lt.le.trans room.le) hα_eps).2 fun j => ?_)
      rw [add_assoc, dig_W_mul_add]
      by_cases hn0 : n = 0
      · subst hn0; simp only [pow_zero]
        have h1z_lt : 1 + z < big := (eps_principal goodOmega_omegaOne.opow_eq)
          (one_lt_Omega goodOmega_omegaOne) hz_big
        by_cases hj : j = 0
        · subst hj
          rw [dig_zero, mod_eq_of_lt (by simpa using h1z_lt)]
          exact (eps_principal hα_eps) (eps_one_lt hα_eps) hz_lt
        · rw [dig_eq_zero_of_lt goodOmega_omegaOne
            (h1z_lt.trans_le (by simpa using pow_le_pow' goodOmega_omegaOne (by omega : 1 ≤ j)))]
          exact eps_pos hα_eps
      · have hdvd : big ∣ big ^ n := by simpa using pow_dvd_pow big (by omega : 1 ≤ n)
        by_cases hj0 : j = 0
        · subst hj0; rw [dig_add_small_zero hdvd hz_big]; exact hz_lt
        · rw [dig_add_small_pos hdvd hz_big (by omega)]
          by_cases hjn : j = n
          · subst hjn
            have hd : dig big j (big ^ j) = 1 := by
              simpa using dig_top goodOmega_omegaOne (k := j) (one_lt_Omega goodOmega_omegaOne)
                (pow_pos' goodOmega_omegaOne j)
            rw [hd]; exact eps_one_lt hα_eps
          · rcases lt_or_gt_of_ne hjn with hlt | hgt
            · rw [dig_dvd_zero (dvd_refl (big ^ n)) hlt]; exact eps_pos hα_eps
            · rw [dig_eq_zero_of_lt goodOmega_omegaOne (pow_lt_pow' goodOmega_omegaOne hgt)]
              exact eps_pos hα_eps
  | digit V d c =>
    obtain ⟨hdvdV, hc_pos, hc_big⟩ := hu
    have hc_α : c < α := by
      have hd1 := dig_add_small_pos (big_dvd_digit_any c hdvdV) hg (by omega : 1 ≤ d + 1)
      have hd2 := (dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl
      have h0 := (hα_aff.2.2.2 (d + 1)).1
      simp only [Multiple.value, hd1, hd2] at h0
      exact h0
    have hV_dig (j : ℕ) : dig big j V < α := by
      by_cases hj : j < d + 2
      · rw [dig_dvd_zero hdvdV hj]; exact eps_pos hα_eps
      · have hd1 := dig_add_small_pos (big_dvd_digit_any c hdvdV) hg (by omega : 1 ≤ j)
        have hd2 := (dig_add_pow_cases hdvdV hc_big j).2.2 (by omega : d + 1 + 1 ≤ j)
        have h0 := (hα_aff.2.2.2 j).1
        simp only [Multiple.value, hd1, hd2] at h0
        exact h0
    by_cases pr : ∃ v, c = v + 1
    · simp only [Multiple.step, dite_eq_left pr]
      let v := pr.choose
      have hv_eq : c = v + 1 := pr.choose_spec
      have hv_α : v < α := (lt_add_one v).trans (hv_eq ▸ hc_α)
      have hv_big : v < big := (lt_add_one v).trans (hv_eq ▸ hc_big)
      have hF : ∀ u < α, collapse (V + big ^ (d + 1) * v + big ^ d * u) < α := by
        intro u hu_α
        have hu_big : u < big := hu_α.trans (collapse_countable _ room.le)
        have hlt_arg : V + big ^ (d + 1) * v + big ^ d * u < V + big ^ (d + 1) * c + g := by
          have h1 : big ^ (d + 1) * v + big ^ d * u < big ^ (d + 1) * (v + 1) := by
            rw [mul_add, mul_one, add_lt_add_iff_left, pow_succ]
            exact (mul_lt_mul_iff_right₀ (pow_pos' goodOmega_omegaOne d)).2 hu_big
          rw [add_assoc V, hv_eq]
          exact ((add_lt_add_iff_left V).2 h1).trans_le le_self_add
        refine (collapse_lt_iff hlt_arg room.le).2
          ((affordable_epsilon (hlt_arg.le.trans room.le) hα_eps).2 fun j => ?_)
        have hdvd_mid : big ^ (d + 1) ∣ V + big ^ (d + 1) * v :=
          ord_dvd_add ((pow_dvd_pow big (by omega : d + 1 ≤ d + 2)).trans hdvdV) (dvd_mul_right _ _)
        rcases lt_trichotomy j d with hlt | heq | hgt
        · rw [(dig_add_pow_cases hdvd_mid hu_big j).1 hlt]; exact eps_pos hα_eps
        · rw [(dig_add_pow_cases hdvd_mid hu_big j).2.1 heq]; exact hu_α
        · rw [(dig_add_pow_cases hdvd_mid hu_big j).2.2 hgt]
          by_cases hjd1 : j = d + 1
          · subst hjd1; rw [(dig_add_pow_cases hdvdV hv_big (d + 1)).2.1 rfl]; exact hv_α
          · have hj2 : d + 2 ≤ j := by omega
            rw [(dig_add_pow_cases hdvdV hv_big j).2.2 hj2]; exact hV_dig j
      induction n with
      | zero => simpa using hz_lt
      | succ n ih => rw [Function.iterate_succ_apply']; exact hF _ ih
    · simp only [Multiple.step, dite_eq_right pr]
      have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hc_pos.ne' pr
      have hsc_lt : s.bracket c n < c := s.lt c hc_lim n
      have hsc_big : s.bracket c n < big := hsc_lt.trans hc_big
      let z' := if g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c then c else z
      have hz'_α : z' < α := by dsimp only [z']; split_ifs <;> assumption
      have hz'_big : z' < big := by dsimp only [z']; split_ifs <;> assumption
      have hlt_arg : V + big ^ (d + 1) * s.bracket c n + z' < V + big ^ (d + 1) * c + g := by
        have h1 : big ^ (d + 1) * s.bracket c n + z' < big ^ (d + 1) * c := by
          calc big ^ (d + 1) * s.bracket c n + z'
              < big ^ (d + 1) * s.bracket c n + big ^ (d + 1) :=
                (add_lt_add_iff_left _).2 (hz'_big.trans_le
                  (by simpa using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos d)))
            _ = big ^ (d + 1) * (s.bracket c n + 1) := by rw [mul_add, mul_one]
            _ ≤ big ^ (d + 1) * c := mul_le_mul_right (Order.add_one_le_of_lt hsc_lt) _
        rw [add_assoc V]
        exact ((add_lt_add_iff_left V).2 h1).trans_le le_self_add
      refine (collapse_lt_iff hlt_arg room.le).2
        ((affordable_epsilon (hlt_arg.le.trans room.le) hα_eps).2 fun j => ?_)
      have hdvd1 : big ^ (0 + 1) ∣ V + big ^ (d + 1) * s.bracket c n := by
        simpa using big_dvd_digit_any (s.bracket c n) hdvdV
      by_cases hj0 : j = 0
      · subst hj0
        simpa only [pow_zero, one_mul] using
          ((dig_add_pow_cases hdvd1 hz'_big 0).2.1 rfl).trans_lt hz'_α
      · have hd1 : dig big j (V + big ^ (d + 1) * s.bracket c n + z') =
            dig big j (V + big ^ (d + 1) * s.bracket c n) := by
          simpa only [pow_zero, one_mul] using (dig_add_pow_cases hdvd1 hz'_big j).2.2 (by omega)
        rw [hd1]
        rcases lt_trichotomy j (d + 1) with hlt | rfl | hgt
        · rw [(dig_add_pow_cases hdvdV hsc_big j).1 hlt]; exact eps_pos hα_eps
        · rw [(dig_add_pow_cases hdvdV hsc_big (d + 1)).2.1 rfl]; exact hsc_lt.trans hc_α
        · rw [(dig_add_pow_cases hdvdV hsc_big j).2.2 hgt]; exact hV_dig j

theorem principalStep_lt (s : LimitSteps) {U : Multiple} (hu : U.valid) {g : Ordinal.{0}}
    (hg : g < big) (room : U.value + g < endpoint) (hl : IsSuccLimit (collapse (U.value + g)))
    (n : ℕ) :
    principalStep s (Set.Iic endpoint) collapse collapse U g n < collapse (U.value + g) := by
  have hα_aff : affordable (U.value + g) (collapse (U.value + g)) := (collapse_isLeast room.le).1.2.2.1
  have hg_α : g < collapse (U.value + g) := by
    have h0 := (hα_aff.2.2.2 0).1
    rwa [dig_add_small_zero (big_dvd_multiple hu) hg] at h0
  have hsmall_step : ∀ {v : Ordinal.{0}}, v < g → collapse (U.value + v) < collapse (U.value + g) := by
    intro v hvg
    have hv_big : v < big := hvg.trans hg
    have hlt_arg : U.value + v < U.value + g := (add_lt_add_iff_left U.value).2 hvg
    by_cases hU0 : U = .level 0
    · subst hU0
      simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add] at hlt_arg room hg_α ⊢
      exact (collapse_lt_iff hvg room.le).2 ((affordable_small hv_big).2 (hvg.trans hg_α))
    · have hα_eps : ω ^ collapse (U.value + g) = collapse (U.value + g) :=
        high_candidate_epsilon ((multiple_ne_level_zero_ge_big hu hU0).trans le_self_add)
          (collapse_isLeast room.le).1
      refine (collapse_lt_iff hlt_arg room.le).2
        ((affordable_epsilon (hlt_arg.le.trans room.le) hα_eps).2 fun j => ?_)
      by_cases hj0 : j = 0
      · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hv_big]; exact hvg.trans hg_α
      · rw [dig_add_small_pos (big_dvd_multiple hu) hv_big (by omega),
          ← dig_add_small_pos (big_dvd_multiple hu) hg (by omega)]
        exact (hα_aff.2.2.2 j).1
  by_cases pr : ∃ v, g = v + 1
  · simp only [principalStep, dite_eq_left pr]
    let v := pr.choose
    have hv_eq : g = v + 1 := pr.choose_spec
    have hvg : v < g := hv_eq ▸ lt_add_one v
    have hz_lt : collapse (U.value + v) < collapse (U.value + g) := hsmall_step hvg
    have hz_big : collapse (U.value + v) < big :=
      collapse_countable _ (((add_lt_add_iff_left _).2 hvg).trans room).le
    by_cases hU0 : U = .level 0
    · subst hU0
      simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add, Multiple.step] at hl hz_lt ⊢
      have hv_big : v < big := hvg.trans hg
      have hα_eq : collapse g = collapse v * ω := by rw [hv_eq, collapse_succ_small hv_big]
      have hz_pos : 0 < collapse v :=
        (bot_le : 0 ≤ v).trans_lt ((affordable_small hv_big).1 (small_spec hv_big).1.2.2.1)
      rw [hα_eq]
      exact mul_lt_mul_of_pos_left (natCast_lt_omega0 n) hz_pos
    · exact step_lt_collapse s hu hg room hU0 hz_lt hz_big n
  · by_cases hz0 : g = 0
    · simp only [principalStep, dite_eq_right pr, ite_eq_left hz0]
      by_cases hU0 : U = .level 0
      · subst hU0 hz0
        simp only [Multiple.value, Nat.cast_zero, mul_zero, add_zero, collapse_zero] at hl
        exact (not_isSuccLimit_one hl).elim
      · exact step_lt_collapse s hu hg room hU0 hl.bot_lt (Omega_pos goodOmega_omegaOne) n
    · simp only [principalStep, dite_eq_right pr, ite_eq_right hz0]
      by_cases hfx : Fixed (Set.Iic endpoint) collapse (U.value + g) U.value g
      · rw [ite_eq_left hfx]
        by_cases hU0 : U = .level 0
        · subst hU0
          simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add, Multiple.step] at hfx ⊢
          obtain ⟨hglim, -, γ, hγ_le, hlt_γ, hcγ⟩ := hfx
          have hγ_ge : big ≤ γ := by
            by_contra! hγ_lt
            have h1 : γ < collapse γ := (affordable_small hγ_lt).1 (small_spec hγ_lt).1.2.2.1
            exact lt_irrefl g (hlt_γ.trans (hcγ ▸ h1))
          have hα_eq : collapse g = g * ω := by rw [← hcγ, (collapse_high_value hγ_ge hγ_le).2]
          rw [hα_eq]
          exact mul_lt_mul_of_pos_left (natCast_lt_omega0 n) hglim.bot_lt
        · exact step_lt_collapse s hu hg room hU0 hg_α hg n
      · rw [ite_eq_right hfx]
        exact hsmall_step (s.lt g (limit_of_ne_zero_succ hz0 pr) n)

theorem principalStep_local_s {s₁ s₂ : LimitSteps} {U : Multiple} (hu : U.valid)
    {g : Ordinal.{0}} (hg : g < big) (room : U.value + g < endpoint) (n : ℕ)
    (hagree : ∀ b < collapse (U.value + g), s₁.bracket b n = s₂.bracket b n) :
    principalStep s₁ (Set.Iic endpoint) collapse collapse U g n =
      principalStep s₂ (Set.Iic endpoint) collapse collapse U g n := by
  have hα_aff : affordable (U.value + g) (collapse (U.value + g)) := (collapse_isLeast room.le).1.2.2.1
  have hg_α : g < collapse (U.value + g) := by
    have h0 := (hα_aff.2.2.2 0).1
    rwa [dig_add_small_zero (big_dvd_multiple hu) hg] at h0
  have hstep_eq : ∀ z, U.step s₁ (Set.Iic endpoint) collapse collapse g z n =
      U.step s₂ (Set.Iic endpoint) collapse collapse g z n := by
    intro z
    cases U with
    | level q => cases q <;> rfl
    | digit V d c =>
      by_cases pr : ∃ v, c = v + 1
      · simp [Multiple.step, pr]
      · have hc_α : c < collapse ((Multiple.digit V d c).value + g) := by
          have hd1 := dig_add_small_pos (big_dvd_digit_any c hu.1) hg (by omega : 1 ≤ d + 1)
          have hd2 := (dig_add_pow_cases hu.1 hu.2.2 (d + 1)).2.1 rfl
          have h0 := (hα_aff.2.2.2 (d + 1)).1
          simp only [Multiple.value, hd1, hd2] at h0
          exact h0
        simp only [Multiple.step, dite_eq_right pr, hagree c hc_α]
  unfold principalStep
  split_ifs with h1 h2 h3
  · exact hstep_eq _
  · exact hstep_eq _
  · exact hstep_eq _
  · rw [hagree g hg_α]

/-! ## 3. Direct transfinite recursion on `Ordinal.{0}` for `semSteps` -/

abbrev Descending (a : Ordinal.{0}) := {v : Ordinal.{0} // IsSuccLimit a → v < a}

def restricted (a : Ordinal.{0}) (ih : ∀ b < a, ℕ → Descending b) : LimitSteps where
  bracket b x := if h : b < a then (ih b h x).1 else 0
  lt b hb x := by
    by_cases h : b < a
    · simpa only [dite_eq_left h] using (ih b h x).2 hb
    · simpa [h] using hb.bot_lt

def assemble (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) : Descending a := by
  by_cases ha : a < limitOrdinal
  · by_cases hl : IsSuccLimit a
    · by_cases hr : a - ω ^ Ordinal.log ω a = 0
      · have hp_eq : ω ^ Ordinal.log ω a = a := by
          have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hl.bot_lt.ne')
          rwa [hr, add_zero] at h
        have hpre := principal_preimage ha ⟨Ordinal.log ω a, hp_eq.symm⟩
        let ξ := hpre.choose
        have hξ_lt : ξ < endpoint := hpre.choose_spec.1
        have hξ_eq : collapse ξ = a := hpre.choose_spec.2
        let dec := decomp_multiple hξ_lt
        let U := dec.choose
        let g := dec.choose_spec.choose
        have hdec := dec.choose_spec.choose_spec
        have hval : collapse (U.value + g) = a := hdec.2.2 ▸ hξ_eq
        exact ⟨principalStep s (Set.Iic endpoint) collapse collapse U g n,
          fun _ => (principalStep_lt s hdec.1 hdec.2.1 (hdec.2.2 ▸ hξ_lt) (hval ▸ hl) n).trans_eq hval⟩
      · have hle : ω ^ Ordinal.log ω a ≤ a := Ordinal.opow_log_le_self ω hl.bot_lt.ne'
        have ha_eq : ω ^ Ordinal.log ω a + (a - ω ^ Ordinal.log ω a) = a :=
          Ordinal.add_sub_cancel_of_le hle
        have hr_lim : IsSuccLimit (a - ω ^ Ordinal.log ω a) := by
          have hl' : IsSuccLimit (ω ^ Ordinal.log ω a + (a - ω ^ Ordinal.log ω a)) := ha_eq.symm ▸ hl
          exact (isSuccLimit_add_iff.1 hl').resolve_right fun h => hr h.1
        exact ⟨ω ^ Ordinal.log ω a + s.bracket (a - ω ^ Ordinal.log ω a) n,
          fun _ => ((add_lt_add_iff_left _).2 (s.lt _ hr_lim n)).trans_eq ha_eq⟩
    · by_cases hs : ∃ b, a = b + 1
      · exact ⟨hs.choose, fun h => (hl h).elim⟩
      · exact ⟨0, fun h => (hl h).elim⟩
  · by_cases he : a = limitOrdinal
    · exact ⟨collapse (weight * n), fun _ => he ▸ collapse_level_lt_top n⟩
    · exact ⟨0, fun h => h.bot_lt⟩

private def atOrdinal (a : Ordinal.{0}) : ℕ → Descending a :=
  assemble (restricted a fun b _ => atOrdinal b) a
termination_by a

/-- The fundamental sequences of Definition 2.6, constructed directly on `Ordinal.{0}`. -/
def semSteps : LimitSteps where
  bracket a n := (atOrdinal a n).1
  lt a hl n := (atOrdinal a n).2 hl

theorem unfold_semSteps (a : Ordinal.{0}) (n : ℕ) :
    semSteps.bracket a n = (assemble semSteps a n).1 := by
  change (atOrdinal a n).1 = _
  rw [atOrdinal]
  unfold assemble
  by_cases ha : a < limitOrdinal
  · by_cases hl : IsSuccLimit a
    · simp only [dite_eq_left ha, dite_eq_left hl]
      split_ifs with hr
      · have hp_eq : ω ^ Ordinal.log ω a = a := by
          have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hl.bot_lt.ne')
          rwa [hr, add_zero] at h
        let hpre := principal_preimage ha ⟨Ordinal.log ω a, hp_eq.symm⟩
        let dec := decomp_multiple hpre.choose_spec.1
        have hdec := dec.choose_spec.choose_spec
        have hval : collapse (dec.choose.value + dec.choose_spec.choose) = a :=
          hdec.2.2 ▸ hpre.choose_spec.2
        refine principalStep_local_s hdec.1 hdec.2.1 (hdec.2.2 ▸ hpre.choose_spec.1) n ?_
        intro b hb
        have hba : b < a := hb.trans_eq hval
        simp [restricted, hba, semSteps]
      · have hr_lt : a - ω ^ Ordinal.log ω a < a := Ordinal.sub_omega0_opow_log_lt hl.bot_lt.ne'
        simp [restricted, hr_lt, semSteps]
    · simp only [dite_eq_left ha, dite_eq_right hl]
  · simp only [dite_eq_right ha]

/-! ## 4. Defining clauses `BracketsOn`, `HardyOn`, and extension invariance -/

theorem sem_zero (n : ℕ) : semSteps.bracket 0 n = 0 := by
  rw [unfold_semSteps]
  have ha : (0 : Ordinal.{0}) < limitOrdinal := eps_pos top_epsilon
  have notSucc : ¬ ∃ b : Ordinal.{0}, 0 = b + 1 := fun ⟨b, e⟩ => (bot_le.trans_lt (lt_add_one b)).ne e
  simp [assemble, ha, notSucc]

theorem sem_succ (a : Ordinal.{0}) (ha : a + 1 < limitOrdinal) (n : ℕ) :
    semSteps.bracket (a + 1) n = a := by
  rw [unfold_semSteps]
  have neg : ¬ IsSuccLimit (a + 1) := not_isSuccLimit_succ a
  have hs : ∃ b : Ordinal.{0}, a + 1 = b + 1 := ⟨a, rfl⟩
  simp only [assemble, dite_eq_left ha, dite_eq_right neg, dite_eq_left hs]
  exact Order.succ_injective hs.choose_spec.symm

theorem sem_top (n : ℕ) : semSteps.bracket limitOrdinal n = collapse (weight * n) := by
  rw [unfold_semSteps]; simp [assemble]

theorem sem_sum (e r : Ordinal.{0}) (hl : IsSuccLimit r) (hp : ω ^ e + r < ω ^ e * ω)
    (hb : ω ^ e + r < limitOrdinal) (n : ℕ) :
    semSteps.bracket (ω ^ e + r) n = ω ^ e + semSteps.bracket r n := by
  rw [unfold_semSteps]
  have hlim : IsSuccLimit (ω ^ e + r) := isSuccLimit_add (ω ^ e) hl
  have hlog : Ordinal.log ω (ω ^ e + r) = e := by
    refine le_antisymm ?_ (le_log_of_opow_le one_lt_omega0 le_self_add)
    rw [← Order.lt_add_one_iff, ← opow_lt_opow_iff_right one_lt_omega0, opow_add_one]
    exact (Ordinal.opow_log_le_self ω hlim.bot_lt.ne').trans_lt hp
  simp only [assemble, dite_eq_left hb, dite_eq_left hlim, hlog, Ordinal.add_sub_cancel]
  split_ifs with hr
  · exact (hl.bot_lt.ne' hr).elim
  · rfl

theorem sem_principal (U : Multiple) (hu : U.valid) (g : Ordinal.{0}) (hg : g < big)
    (room : U.value + g < endpoint) (hlt : collapse (U.value + g) < limitOrdinal)
    (hl : IsSuccLimit (collapse (U.value + g))) (n : ℕ) :
    semSteps.bracket (collapse (U.value + g)) n =
      principalStep semSteps (Set.Iic endpoint) collapse collapse U g n := by
  let a := collapse (U.value + g)
  rw [unfold_semSteps]
  obtain ⟨e, he⟩ := (collapse_isLeast room.le).1.2.1
  have hlog : ω ^ Ordinal.log ω a = a := by
    dsimp only [a]; rw [he, log_opow one_lt_omega0]
  have hr0 : a - ω ^ Ordinal.log ω a = 0 := by rw [hlog, Ordinal.sub_self]
  simp only [a, assemble, dite_eq_left hlt, dite_eq_left hl, hr0, dite_true]
  let hpre := principal_preimage hlt ⟨Ordinal.log ω a, hlog.symm⟩
  let dec := decomp_multiple hpre.choose_spec.1
  have hsame_ξ : dec.choose.value + dec.choose_spec.choose = U.value + g := by
    rw [← dec.choose_spec.choose_spec.2.2]
    exact collapse_injective_on hpre.choose_spec.1.le room.le hpre.choose_spec.2
  obtain ⟨hU, hg_eq⟩ := multiple_unique dec.choose_spec.choose_spec.1 hu
    dec.choose_spec.choose_spec.2.1 hg hsame_ξ
  rw [hg_eq, hU]

/-- Proposition 2.7 (existence): `semSteps` satisfies every clause of `BracketsOn`. -/
theorem sem_brackets : BracketsOn semSteps (Set.Iic endpoint) collapse :=
  ⟨sem_zero, sem_succ, sem_sum, sem_top, sem_principal⟩

theorem sem_hardyOn : HardyOn (hardy semSteps) semSteps limitOrdinal :=
  ⟨hardy_zero _, fun a _ n => hardy_succ _ a n, fun _ _ hl n => hardy_limit _ hl n⟩

private theorem step_ext_local {D f} (F : CollapseOn D f) (s : LimitSteps) (U : Multiple)
    (hu : U.valid) {g : Ordinal.{0}} (room : U.value + g < endpoint)
    (hlt : collapse (U.value + g) < limitOrdinal)
    (hg : g < big) (z : Ordinal.{0}) (small : z < big) (n : ℕ) :
    U.step s D f f g z n = U.step s (Set.Iic endpoint) collapse collapse g z n := by
  have eq := agrees_of_least_candidates F.least
  have bigW : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  have hU_room : U.value < endpoint := (le_self_add : U.value ≤ U.value + g).trans_lt room
  cases U with
  | level q =>
    cases q with
    | zero => rfl
    | succ q =>
      apply eq
      rw [add_assoc]
      exact (W_mul_add_lt_omega (weight_principal (pow_lt_W goodOmega_omegaOne n) (small.trans bigW))).le
  | digit V d c =>
    obtain ⟨hdvd, pos, hc⟩ := hu
    have hV := (le_self_add : V ≤ V + big ^ (d + 1) * c).trans_lt hU_room
    by_cases pr : ∃ u, c = u + 1
    · simp only [Multiple.step, dite_eq_left pr]
      have pred : pr.choose < big := (lt_add_one pr.choose).trans (pr.choose_spec ▸ hc)
      induction n generalizing z with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        have hk := add_lt_endpoint (add_lt_endpoint hV (power_digit_lt_weight (d + 1) pred))
          (power_digit_lt_weight d small)
        rw [eq _ hk.le]
        exact ih _ (collapse_countable _ hk.le)
    · have lim := limit_of_ne_zero_succ pos.ne' pr
      have hs := (s.lt _ lim n).trans hc
      have hc_top : c < limitOrdinal := by
        have haff := (collapse_isLeast room.le).1.2.2.1
        have hd1 := dig_add_small_pos (big_dvd_digit_any c hdvd) hg (by omega : 1 ≤ d + 1)
        have hd2 := (dig_add_pow_cases hdvd hc (d + 1)).2.1 rfl
        have h0 := (haff.2.2.2 (d + 1)).1
        simp only [Multiple.value, hd1, hd2] at h0
        exact h0.trans hlt
      have hfx := fixed_iff_local F (ξ := V + big ^ (d + 1) * c) (prefixVal := V) hc_top
      simp only [Multiple.step, dite_eq_right pr, hfx]
      apply eq
      refine (add_lt_endpoint (add_lt_endpoint hV (power_digit_lt_weight _ hs)) ?_).le
      split_ifs <;> first | exact hc.trans bigW | exact small.trans bigW

theorem principal_ext_local {D f} (F : CollapseOn D f) (s : LimitSteps) (U : Multiple)
    (hu : U.valid) (g : Ordinal.{0}) (hg : g < big) (room : U.value + g < endpoint)
    (hlt : collapse (U.value + g) < limitOrdinal) (n : ℕ) :
    principalStep s D f f U g n = principalStep s (Set.Iic endpoint) collapse collapse U g n := by
  have eq := agrees_of_least_candidates F.least
  by_cases pr : ∃ v, g = v + 1
  · have hk := ((add_lt_add_iff_left U.value).2 ((lt_add_one pr.choose).trans_eq pr.choose_spec.symm)).trans room
    simp only [principalStep, dite_eq_left pr, eq _ hk.le]
    exact step_ext_local F s U hu room hlt hg _ (collapse_countable _ hk.le) n
  · by_cases zero : g = 0
    · simp only [principalStep, dite_eq_right pr, ite_eq_left zero]
      exact step_ext_local F s U hu room hlt hg _ (Omega_pos goodOmega_omegaOne) n
    · have hg_top : g < limitOrdinal := by
        have haff := (collapse_isLeast room.le).1.2.2.1
        have h0 := (haff.2.2.2 0).1
        rw [dig_add_small_zero (big_dvd_multiple hu) hg] at h0
        exact h0.trans hlt
      have hfx := fixed_iff_local F (ξ := U.value + g) (prefixVal := U.value) hg_top
      simp only [principalStep, dite_eq_right pr, ite_eq_right zero, hfx]
      split_ifs
      · exact step_ext_local F s U hu room hlt hg _ hg n
      · exact eq _ (((add_lt_add_iff_left U.value).2
          (s.lt _ (limit_of_ne_zero_succ zero pr) n)).trans room).le

/-- Uniqueness of fundamental sequences on `[0, Λ]` (Proposition 2.7 & Corollary 2.12). -/
theorem brackets_agree {s D f} (F : CollapseOn D f) (S : BracketsOn s D f) :
    ∀ {a : Ordinal.{0}}, a ≤ limitOrdinal → ∀ n, s.bracket a n = semSteps.bracket a n := by
  have eq := agrees_of_least_candidates F.least
  have topEq : f endpoint = limitOrdinal := eq endpoint le_rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha n
    rcases ha.lt_or_eq with hlt | rfl
    · rcases zero_or_succ_or_isSuccLimit a with rfl | ⟨b, hb⟩ | hlim
      · rw [S.zero, sem_zero]
      · have hba : a = b + 1 := hb.symm.trans (Order.succ_eq_add_one b)
        subst hba
        rw [S.succ b (topEq.symm ▸ hlt), sem_succ b hlt]
      · by_cases hr0 : a - ω ^ Ordinal.log ω a = 0
        · have hp_eq : ω ^ Ordinal.log ω a = a := by
            have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hlim.bot_lt.ne')
            rwa [hr0, add_zero] at h
          obtain ⟨ξ, hξ_lt, hξ_eq⟩ := principal_preimage hlt ⟨Ordinal.log ω a, hp_eq.symm⟩
          obtain ⟨U, g, hu, hg, rfl⟩ := decomp_multiple hξ_lt
          have hf_eq : f (U.value + g) = collapse (U.value + g) := eq _ hξ_lt.le
          have hlaw := S.principal U hu g hg hξ_lt (hf_eq ▸ topEq ▸ hξ_eq ▸ hlt)
            (hf_eq ▸ hξ_eq ▸ hlim) n
          rw [← hξ_eq, ← hf_eq, hlaw, hf_eq,
            principal_ext_local F s U hu g hg hξ_lt (hξ_eq ▸ hlt) n,
            sem_principal U hu g hg hξ_lt (hξ_eq ▸ hlt) (hξ_eq ▸ hlim) n]
          exact principalStep_local_s hu hg hξ_lt n fun b hb =>
            ih b (hb.trans_eq hξ_eq) (hb.trans (hξ_eq ▸ hlt)).le n
        · set e := Ordinal.log ω a
          set r := a - ω ^ e
          have ha_eq : ω ^ e + r = a :=
            Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hlim.bot_lt.ne')
          have hr_lim : IsSuccLimit r := by
            have hl' : IsSuccLimit (ω ^ e + r) := ha_eq.symm ▸ hlim
            exact (isSuccLimit_add_iff.1 hl').resolve_right fun h => hr0 h.1
          have hp_lt : ω ^ e + r < ω ^ e * ω := by
            rw [ha_eq, ← opow_add_one]
            exact lt_opow_succ_log_self one_lt_omega0 a
          have hr_lt : r < a := Ordinal.sub_omega0_opow_log_lt hlim.bot_lt.ne'
          have hlt_f : ω ^ e + r < f endpoint := by rw [ha_eq, topEq]; exact hlt
          have hlt_top : ω ^ e + r < limitOrdinal := by rw [ha_eq]; exact hlt
          rw [← ha_eq, S.sum e r hr_lim hp_lt hlt_f n,
            sem_sum e r hr_lim hp_lt hlt_top n,
            ih r hr_lt (hr_lt.trans hlt).le n]
    · have h := S.top n
      rw [topEq, eq _ (mul_le_mul_right (natCast_lt_omega0 n).le _)] at h
      rw [h, sem_top]

theorem hardy_agrees {s D f H} (F : CollapseOn D f) (S : BracketsOn s D f)
    (R : HardyOn H s (f endpoint)) {a : Ordinal.{0}} (ha : a ≤ limitOrdinal) (n : ℕ) :
    H a n = hardy semSteps a n := by
  have topEq : f endpoint = limitOrdinal := agrees_of_least_candidates F.least endpoint le_rfl
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => rw [R.zero, hardy_zero]
  | add_one a ih =>
    rw [R.succ a (topEq.symm ▸ ha), hardy_succ]
    exact ih ((lt_add_one a).le.trans ha) _
  | limit a lim ih =>
    rw [R.limit a (topEq.symm ▸ ha) lim, hardy_limit _ lim, brackets_agree F S ha]
    exact ih _ (semSteps.lt _ lim _) ((semSteps.lt _ lim _).le.trans ha) _

/-! ## 5. Strict monotonicity at every limit `α ≤ Λ` -/

theorem step_strictMono (fs : LimitSteps) {U : Multiple} (hu : U.valid) {g z : Ordinal.{0}}
    (hg : g < big) (room : U.value + g < endpoint) (hne : U ≠ .level 0)
    (hz_big : z < big)
    (hrec : ∀ c < collapse (U.value + g), IsSuccLimit c → StrictMono (fs.bracket c)) :
    StrictMono (fun n => U.step fs (Set.Iic endpoint) collapse collapse g z n) := by
  let α := collapse (U.value + g)
  have hα_aff : affordable (U.value + g) α := (collapse_isLeast room.le).1.2.2.1
  have hU_lt : U.value < endpoint := (le_self_add : U.value ≤ U.value + g).trans_lt room
  apply strictMono_nat_of_lt_succ
  intro n
  cases U with
  | level q =>
    cases q with
    | zero => exact (hne rfl).elim
    | succ q =>
      simp only [Multiple.step]
      have harg_hi : weight * q + big ^ (n + 1) + z < endpoint := by
        have h1 : big ^ (n + 1) + z < weight :=
          (pow_principal goodOmega_omegaOne (n + 2)
            (pow_lt_pow' goodOmega_omegaOne (Nat.lt_succ_self (n + 1)))
            (hz_big.trans_le (by simpa using pow_le_pow' goodOmega_omegaOne (by omega : 1 ≤ n + 2)))).trans
          (pow_lt_W goodOmega_omegaOne (n + 2))
        rw [add_assoc]
        exact W_mul_add_lt_omega h1
      have harg_lt : weight * q + big ^ n + z < weight * q + big ^ (n + 1) + z := by
        have h1 : big ^ n + z < big ^ (n + 1) :=
          pow_principal goodOmega_omegaOne (n + 1)
            (pow_lt_pow' goodOmega_omegaOne (Nat.lt_succ_self n))
            (hz_big.trans_le (by simpa using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos n)))
        rw [add_assoc, add_assoc]
        exact (add_lt_add_iff_left _).2 (h1.trans_le le_self_add)
      let b := collapse (weight * q + big ^ (n + 1) + z)
      have hb_eps : ω ^ b = b := high_candidate_epsilon
        ((by simpa using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos n) : big ≤ big ^ (n + 1)).trans
          (le_add_self.trans le_self_add))
        (collapse_isLeast harg_hi.le).1
      have hb_aff := (collapse_isLeast harg_hi.le).1.2.2.1
      have hz_b : z < b := by
        have hdvd : big ∣ weight * q + big ^ (n + 1) :=
          ord_dvd_add (dvd_mul_of_dvd_left (by simpa using pow_dvd_weight 1) _)
            (by simpa using pow_dvd_pow big (Nat.succ_pos n))
        rw [← dig_add_small_zero hdvd hz_big]
        exact (hb_aff.2.2.2 0).1
      refine (collapse_lt_iff harg_lt harg_hi.le).2
        ((affordable_epsilon (harg_lt.le.trans harg_hi.le) hb_eps).2 fun j => ?_)
      rw [add_assoc, dig_W_mul_add]
      by_cases hn0 : n = 0
      · subst hn0; simp only [pow_zero]
        have h1z_lt : 1 + z < big := (eps_principal goodOmega_omegaOne.opow_eq)
          (one_lt_Omega goodOmega_omegaOne) hz_big
        by_cases hj : j = 0
        · subst hj; rw [dig_zero, mod_eq_of_lt (by simpa using h1z_lt)]
          exact (eps_principal hb_eps) (eps_one_lt hb_eps) hz_b
        · rw [dig_eq_zero_of_lt goodOmega_omegaOne
            (h1z_lt.trans_le (by simpa using pow_le_pow' goodOmega_omegaOne (by omega : 1 ≤ j)))]
          exact eps_pos hb_eps
      · have hdvd : big ∣ big ^ n := by simpa using pow_dvd_pow big (by omega : 1 ≤ n)
        by_cases hj0 : j = 0
        · subst hj0; rw [dig_add_small_zero hdvd hz_big]; exact hz_b
        · rw [dig_add_small_pos hdvd hz_big (by omega)]
          by_cases hjn : j = n
          · subst hjn
            have hd : dig big j (big ^ j) = 1 := by
              simpa using dig_top goodOmega_omegaOne (k := j) (one_lt_Omega goodOmega_omegaOne)
                (pow_pos' goodOmega_omegaOne j)
            rw [hd]; exact eps_one_lt hb_eps
          · rcases lt_or_gt_of_ne hjn with hlt | hgt
            · rw [dig_dvd_zero (dvd_refl (big ^ n)) hlt]; exact eps_pos hb_eps
            · rw [dig_eq_zero_of_lt goodOmega_omegaOne (pow_lt_pow' goodOmega_omegaOne hgt)]
              exact eps_pos hb_eps
  | digit V d c =>
    obtain ⟨hdvdV, hc_pos, hc_big⟩ := hu
    have hV_lt : V < endpoint := (le_self_add : V ≤ V + big ^ (d + 1) * c).trans_lt hU_lt
    by_cases pr : ∃ v, c = v + 1
    · simp only [Multiple.step, dite_eq_left pr]
      let v := pr.choose
      have hv_big : v < big := (lt_add_one v).trans (pr.choose_spec ▸ hc_big)
      let F : Ordinal.{0} → Ordinal.{0} := fun u => collapse (V + big ^ (d + 1) * v + big ^ d * u)
      have harg_F : ∀ {u}, u < big → V + big ^ (d + 1) * v + big ^ d * u < endpoint := fun hu_b =>
        add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
          (power_digit_lt_weight d hu_b)
      have hu_big_iter : ∀ k, F^[k] z < big := by
        intro k; induction k with
        | zero => exact hz_big
        | succ k ih => rw [Function.iterate_succ_apply']; exact collapse_countable _ (harg_F ih).le
      have hlt_F : ∀ {u}, u < big → u < F u := by
        intro u hu_b
        have hdvd_mid : big ^ (d + 1) ∣ V + big ^ (d + 1) * v :=
          ord_dvd_add ((pow_dvd_pow big (by omega : d + 1 ≤ d + 2)).trans hdvdV) (dvd_mul_right _ _)
        have h0 := ((collapse_isLeast (harg_F hu_b).le).1.2.2.1.2.2.2 d).1
        rwa [(dig_add_pow_cases hdvd_mid hu_b d).2.1 rfl] at h0
      rw [Function.iterate_succ_apply']
      exact hlt_F (hu_big_iter n)
    · simp only [Multiple.step, dite_eq_right pr]
      have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hc_pos.ne' pr
      have hc_α : c < α := by
        have hd1 := dig_add_small_pos (big_dvd_digit_any c hdvdV) hg (by omega : 1 ≤ d + 1)
        have hd2 := (dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl
        have h0 := (hα_aff.2.2.2 (d + 1)).1
        simp only [Multiple.value, hd1, hd2] at h0
        exact h0
      have hsc_lt : fs.bracket c n < fs.bracket c (n + 1) :=
        hrec c hc_α hc_lim (Nat.lt_succ_self n)
      have hsc0_big : fs.bracket c n < big := (fs.lt c hc_lim n).trans hc_big
      have hsc1_big : fs.bracket c (n + 1) < big := (fs.lt c hc_lim (n + 1)).trans hc_big
      have hsc1_pos : 0 < fs.bracket c (n + 1) := bot_le.trans_lt hsc_lt
      let z' := if g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c then c else z
      have hz'_big : z' < big := by dsimp only [z']; split_ifs <;> assumption
      have harg_hi : V + big ^ (d + 1) * fs.bracket c (n + 1) + z' < endpoint :=
        add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hsc1_big))
          (hz'_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
      have harg_lt : V + big ^ (d + 1) * fs.bracket c n + z' <
          V + big ^ (d + 1) * fs.bracket c (n + 1) + z' := by
        have h1 : big ^ (d + 1) * fs.bracket c n + z' < big ^ (d + 1) * fs.bracket c (n + 1) := by
          calc big ^ (d + 1) * fs.bracket c n + z'
              < big ^ (d + 1) * fs.bracket c n + big ^ (d + 1) :=
                (add_lt_add_iff_left _).2 (hz'_big.trans_le
                  (by simpa using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos d)))
            _ = big ^ (d + 1) * (fs.bracket c n + 1) := by rw [mul_add, mul_one]
            _ ≤ big ^ (d + 1) * fs.bracket c (n + 1) :=
                mul_le_mul_right (Order.add_one_le_of_lt hsc_lt) _
        rw [add_assoc V, add_assoc V]
        exact (add_lt_add_iff_left V).2 (h1.trans_le le_self_add)
      let b := collapse (V + big ^ (d + 1) * fs.bracket c (n + 1) + z')
      have hb_eps : ω ^ b = b := high_candidate_epsilon
        ((multiple_ne_level_zero_ge_big (U := .digit V d _) ⟨hdvdV, hsc1_pos, hsc1_big⟩
          (by simp)).trans le_self_add)
        (collapse_isLeast harg_hi.le).1
      have hb_aff := (collapse_isLeast harg_hi.le).1.2.2.1
      have hdvd_hi : big ∣ V + big ^ (d + 1) * fs.bracket c (n + 1) :=
        big_dvd_digit_any (fs.bracket c (n + 1)) hdvdV
      have hdvd_lo : big ∣ V + big ^ (d + 1) * fs.bracket c n :=
        big_dvd_digit_any (fs.bracket c n) hdvdV
      refine (collapse_lt_iff harg_lt harg_hi.le).2
        ((affordable_epsilon (harg_lt.le.trans harg_hi.le) hb_eps).2 fun j => ?_)
      by_cases hj0 : j = 0
      · subst hj0
        rw [dig_add_small_zero hdvd_lo hz'_big, ← dig_add_small_zero hdvd_hi hz'_big]
        exact (hb_aff.2.2.2 0).1
      · rw [dig_add_small_pos hdvd_lo hz'_big (by omega)]
        rcases lt_trichotomy j (d + 1) with hlt | rfl | hgt
        · rw [(dig_add_pow_cases hdvdV hsc0_big j).1 hlt]; exact eps_pos hb_eps
        · rw [(dig_add_pow_cases hdvdV hsc0_big (d + 1)).2.1 rfl]
          have hd_hi : dig big (d + 1) (V + big ^ (d + 1) * fs.bracket c (n + 1) + z') =
              fs.bracket c (n + 1) := by
            rw [dig_add_small_pos hdvd_hi hz'_big (by omega),
              (dig_add_pow_cases hdvdV hsc1_big (d + 1)).2.1 rfl]
          have h0 := (hb_aff.2.2.2 (d + 1)).1
          rw [hd_hi] at h0
          exact hsc_lt.trans h0
        · rw [(dig_add_pow_cases hdvdV hsc0_big j).2.2 hgt]
          have hd_hi : dig big j (V + big ^ (d + 1) * fs.bracket c (n + 1) + z') =
              dig big j V := by
            rw [dig_add_small_pos hdvd_hi hz'_big (by omega),
              (dig_add_pow_cases hdvdV hsc1_big j).2.2 hgt]
          have h0 := (hb_aff.2.2.2 j).1
          rwa [hd_hi] at h0

theorem strictMono_of_clauses (fs : LimitSteps) (Ex : Ordinal.{0} → Prop)
    (htop : ∀ n, fs.bracket limitOrdinal n = collapse (weight * n))
    (hsum : ∀ e r : Ordinal.{0}, IsSuccLimit r → ω ^ e + r < ω ^ e * ω →
      ω ^ e + r < limitOrdinal → ∀ n, fs.bracket (ω ^ e + r) n = ω ^ e + fs.bracket r n)
    (hprin : ∀ U, U.valid → ∀ g < big, U.value + g < endpoint →
      collapse (U.value + g) < limitOrdinal → IsSuccLimit (collapse (U.value + g)) →
      ¬ Ex (collapse (U.value + g)) → ∀ n,
      fs.bracket (collapse (U.value + g)) n =
        principalStep fs (Set.Iic endpoint) collapse collapse U g n)
    (hex : ∀ a, Ex a → StrictMono (fs.bracket a)) :
    ∀ {α : Ordinal.{0}}, α ≤ limitOrdinal → IsSuccLimit α → StrictMono (fs.bracket α) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hl
    rcases hα.lt_or_eq with hlt | rfl
    · by_cases hr0 : α - ω ^ Ordinal.log ω α = 0
      · by_cases hEx : Ex α
        · exact hex α hEx
        · have hp_eq : ω ^ Ordinal.log ω α = α := by
            have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hl.bot_lt.ne')
            rwa [hr0, add_zero] at h
          obtain ⟨ξ, hξ_lt, hξ_eq⟩ := principal_preimage hlt ⟨Ordinal.log ω α, hp_eq.symm⟩
          obtain ⟨U, g, hu, hg, rfl⟩ := decomp_multiple hξ_lt
          have hfn : fs.bracket α = fun n =>
              principalStep fs (Set.Iic endpoint) collapse collapse U g n :=
            funext fun n => hξ_eq ▸ hprin U hu g hg hξ_lt (hξ_eq ▸ hlt) (hξ_eq ▸ hl)
              (hξ_eq ▸ hEx) n
          rw [hfn]
          have hrec : ∀ c < collapse (U.value + g), IsSuccLimit c → StrictMono (fs.bracket c) :=
            fun c hc hclim => ih c (hc.trans_eq hξ_eq) (hc.trans (hξ_eq ▸ hlt)).le hclim
          by_cases pr : ∃ v, g = v + 1
          · simp only [principalStep, dite_eq_left pr]
            have hk := ((add_lt_add_iff_left U.value).2
              ((lt_add_one pr.choose).trans_eq pr.choose_spec.symm)).trans hξ_lt
            by_cases hU0 : U = .level 0
            · subst hU0
              simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add, Multiple.step]
              have hv_big : pr.choose < big := (lt_add_one pr.choose).trans (pr.choose_spec ▸ hg)
              have hz_pos : 0 < collapse pr.choose :=
                (bot_le : 0 ≤ pr.choose).trans_lt
                  ((affordable_small hv_big).1 (small_spec hv_big).1.2.2.1)
              exact fun i j hij => (mul_lt_mul_iff_right₀ hz_pos).2 (by exact_mod_cast hij)
            · exact step_strictMono fs hu hg hξ_lt hU0 (collapse_countable _ hk.le) hrec
          · by_cases hz0 : g = 0
            · simp only [principalStep, dite_eq_right pr, ite_eq_left hz0]
              by_cases hU0 : U = .level 0
              · subst hU0 hz0
                simp only [Multiple.value, Nat.cast_zero, mul_zero, add_zero, collapse_zero] at hξ_eq
                exact (not_isSuccLimit_one (hξ_eq ▸ hl)).elim
              · exact step_strictMono fs hu hg hξ_lt hU0 (Omega_pos goodOmega_omegaOne) hrec
            · simp only [principalStep, dite_eq_right pr, ite_eq_right hz0]
              by_cases hfx : Fixed (Set.Iic endpoint) collapse (U.value + g) U.value g
              · simp only [ite_eq_left hfx]
                by_cases hU0 : U = .level 0
                · subst hU0
                  simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add, Multiple.step] at hfx ⊢
                  exact fun i j hij => (mul_lt_mul_iff_right₀ hfx.1.bot_lt).2 (by exact_mod_cast hij)
                · exact step_strictMono fs hu hg hξ_lt hU0 hg hrec
              · simp only [ite_eq_right hfx]
                have hg_lim : IsSuccLimit g := limit_of_ne_zero_succ hz0 pr
                have hg_α : g < collapse (U.value + g) := by
                  have h0 := ((collapse_isLeast hξ_lt.le).1.2.2.1.2.2.2 0).1
                  rwa [dig_add_small_zero (big_dvd_multiple hu) hg] at h0
                have hg_mono := hrec g hg_α hg_lim
                apply strictMono_nat_of_lt_succ
                intro n
                have hgn_lt : fs.bracket g n < fs.bracket g (n + 1) :=
                  hg_mono (Nat.lt_succ_self n)
                have hgn0_big : fs.bracket g n < big := (fs.lt g hg_lim n).trans hg
                have hgn1_big : fs.bracket g (n + 1) < big := (fs.lt g hg_lim (n + 1)).trans hg
                have harg_hi : U.value + fs.bracket g (n + 1) < endpoint :=
                  ((add_lt_add_iff_left U.value).2 (fs.lt g hg_lim (n + 1))).trans hξ_lt
                have harg_lt : U.value + fs.bracket g n < U.value + fs.bracket g (n + 1) :=
                  (add_lt_add_iff_left U.value).2 hgn_lt
                by_cases hU0 : U = .level 0
                · subst hU0
                  simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add] at harg_hi ⊢
                  have h1 := (affordable_small hgn1_big).1 (small_spec hgn1_big).1.2.2.1
                  exact (collapse_lt_iff hgn_lt harg_hi.le).2
                    ((affordable_small hgn0_big).2 (hgn_lt.trans h1))
                · let b := collapse (U.value + fs.bracket g (n + 1))
                  have hb_eps : ω ^ b = b := high_candidate_epsilon
                    ((multiple_ne_level_zero_ge_big hu hU0).trans le_self_add)
                    (collapse_isLeast harg_hi.le).1
                  have hb_aff := (collapse_isLeast harg_hi.le).1.2.2.1
                  refine (collapse_lt_iff harg_lt harg_hi.le).2
                    ((affordable_epsilon (harg_lt.le.trans harg_hi.le) hb_eps).2 fun j => ?_)
                  by_cases hj0 : j = 0
                  · subst hj0
                    rw [dig_add_small_zero (big_dvd_multiple hu) hgn0_big]
                    have h0 := (hb_aff.2.2.2 0).1
                    rw [dig_add_small_zero (big_dvd_multiple hu) hgn1_big] at h0
                    exact hgn_lt.trans h0
                  · rw [dig_add_small_pos (big_dvd_multiple hu) hgn0_big (by omega),
                      ← dig_add_small_pos (big_dvd_multiple hu) hgn1_big (by omega)]
                    exact (hb_aff.2.2.2 j).1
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
        have hlt_top : ω ^ e + r < limitOrdinal := by rw [ha_eq]; exact hlt
        have hrm := ih r hr_lt (hr_lt.trans hlt).le hr_lim
        intro i j hij
        rw [← ha_eq, hsum e r hr_lim hp_lt hlt_top i, hsum e r hr_lim hp_lt hlt_top j]
        exact (add_lt_add_iff_left (ω ^ e)).2 (hrm hij)
    · intro i j hij
      rw [htop, htop]
      exact collapse_level_strictMono hij

/-- Proposition 2.7: `(α{n})_{n ∈ ℕ}` is strictly increasing at every limit `α ≤ Λ`. -/
theorem sem_strictMono {α : Ordinal.{0}} (hα : α ≤ limitOrdinal) (hl : IsSuccLimit α) :
    StrictMono (semSteps.bracket α) :=
  strictMono_of_clauses semSteps (fun _ => False) sem_top sem_sum
    (fun U hu g hg room hlt hlim _ n => sem_principal U hu g hg room hlt hlim n)
    (fun _ h => h.elim) hα hl

end
end TreeLean.Semantic
