import TreeLean.Semantic.Sequence

/-!
# Cofinality of semantic fundamental sequences on `[0, Λ]`

This module proves cofinality (`cofinal_of_clauses` and `sem_cofinal`) directly on `Ordinal.{0}`
by characterizing `sup_n α{n}` via candidate minimality (`collapse_isLeast`) and showing that a
non-fixed limit digit or tail cannot equal the supremum (`not_eq_sup_of_not_fixed`).
-/

namespace TreeLean.Semantic
open Ordinal Order TreeLean.Theta TreeLean.FDW
noncomputable section
open Classical

private theorem sup_strictMono_limit {s : ℕ → Ordinal.{0}} (hs : StrictMono s) :
    IsSuccLimit (⨆ n : ℕ, s n) := by
  have hpos : 0 < ⨆ n : ℕ, s n :=
    (bot_le.trans_lt (hs Nat.zero_lt_one)).trans_le (Ordinal.le_iSup s 1)
  rw [isSuccLimit_iff, isSuccPrelimit_iff_succ_lt]
  refine ⟨hpos.ne', fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
  exact (Order.succ_le_of_lt (hn.trans (hs (Nat.lt_succ_self n)))).trans_lt
    ((hs (Nat.lt_succ_self (n + 1))).trans_le (Ordinal.le_iSup s (n + 2)))

private theorem fin_digits_below_sup {s : ℕ → Ordinal.{0}} (hs : StrictMono s)
    {ζ : Ordinal.{0}} (hζ : ζ < endpoint) (hd : ∀ j : ℕ, dig big j ζ < ⨆ n, s n) :
    ∃ N : ℕ, ∀ j : ℕ, dig big j ζ < s N := by
  obtain ⟨q, r, hr, rfl⟩ := exists_decomp goodOmega_omegaOne hζ
  obtain ⟨d, hpow⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne hr
  have hfin : ∀ m : ℕ, ∃ N : ℕ, ∀ j < m, dig big j r < s N := by
    intro m; induction m with
    | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ihm =>
      obtain ⟨N₁, hN₁⟩ := ihm
      have hdm : dig big m r < ⨆ n, s n := by simpa only [dig_W_mul_add] using hd m
      obtain ⟨N₂, hN₂⟩ := Ordinal.lt_iSup_iff.1 hdm
      refine ⟨max N₁ N₂, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact (hN₁ j hj).trans_le (hs.monotone (le_max_left _ _))
      · exact hN₂.trans_le (hs.monotone (le_max_right _ _))
  obtain ⟨N₀, hN₀⟩ := hfin (d + 1)
  refine ⟨max N₀ 1, fun j => ?_⟩
  rw [dig_W_mul_add]
  by_cases hj : j < d + 1
  · exact (hN₀ j hj).trans_le (hs.monotone (le_max_left _ _))
  · rw [dig_eq_zero_of_lt goodOmega_omegaOne (hpow.trans_le (pow_le_pow' goodOmega_omegaOne (by omega)))]
    exact bot_le.trans_lt ((hs Nat.zero_lt_one).trans_le (hs.monotone (le_max_right _ _)))

private theorem step_eps_at_pos (fs : LimitSteps) {U : Multiple} (hu : U.valid) {g z : Ordinal.{0}}
    (hg : g < big) (room : U.value + g < endpoint) (hne : U ≠ .level 0)
    (hz_big : z < big)
    (hrec_mono : ∀ c < collapse (U.value + g), IsSuccLimit c → StrictMono (fs.bracket c))
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ x < U.step fs (Set.Iic endpoint) collapse collapse g z n,
      ω ^ x < U.step fs (Set.Iic endpoint) collapse collapse g z (n + 1) := by
  let α := collapse (U.value + g)
  have hα_aff : affordable (U.value + g) α := (collapse_isLeast room.le).1.2.2.1
  have hU_lt : U.value < endpoint := (le_self_add : U.value ≤ U.value + g).trans_lt room
  have hs_mono : StrictMono (fun k => U.step fs (Set.Iic endpoint) collapse collapse g z k) :=
    step_strictMono fs hu hg room hne hz_big hrec_mono
  cases U with
  | level q =>
    cases q with
    | zero => exact (hne rfl).elim
    | succ q =>
      intro x hx
      simp only [Multiple.step] at hx ⊢
      have harg : weight * q + big ^ n + z < endpoint := by
        rw [add_assoc]
        exact W_mul_add_lt_omega ((pow_principal goodOmega_omegaOne (n + 1)
          (pow_lt_pow' goodOmega_omegaOne (Nat.lt_succ_self n))
          (hz_big.trans_le (by simpa using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos n)))).trans
          (pow_lt_W goodOmega_omegaOne (n + 1)))
      have heps : ω ^ collapse (weight * q + big ^ n + z) = collapse (weight * q + big ^ n + z) :=
        high_candidate_epsilon
          ((by simpa using pow_le_pow' goodOmega_omegaOne hn : big ≤ big ^ n).trans
            (le_add_self.trans le_self_add))
          (collapse_isLeast harg.le).1
      exact (eps_opow_lt heps hx).trans (hs_mono (Nat.lt_succ_self n))
  | digit V d c =>
    obtain ⟨hdvdV, hc_pos, hc_big⟩ := hu
    have hV_lt : V < endpoint := (le_self_add : V ≤ V + big ^ (d + 1) * c).trans_lt hU_lt
    by_cases pr : ∃ v, c = v + 1
    · intro x hx
      simp only [Multiple.step, dite_eq_left pr] at hx ⊢
      let v := pr.choose
      have hv_big : v < big := (lt_add_one v).trans (pr.choose_spec ▸ hc_big)
      let F : Ordinal.{0} → Ordinal.{0} := fun u => collapse (V + big ^ (d + 1) * v + big ^ d * u)
      have hu_big_iter : ∀ k, F^[k] z < big := by
        intro k; induction k with
        | zero => exact hz_big
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact collapse_countable _ (add_lt_endpoint
            (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
            (power_digit_lt_weight d ih)).le
      let u := F^[n] z
      have hu_big : u < big := hu_big_iter n
      have hx_u : x < u := hx
      rw [Function.iterate_succ_apply']
      change ω ^ x < collapse (V + big ^ (d + 1) * v + big ^ d * u)
      have harg := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
        (power_digit_lt_weight d hu_big)
      by_cases hhi : big ≤ V + big ^ (d + 1) * v + big ^ d * u
      · have heps := high_candidate_epsilon hhi (collapse_isLeast harg.le).1
        have hdvd_mid : big ^ (d + 1) ∣ V + big ^ (d + 1) * v :=
          ord_dvd_add ((pow_dvd_pow big (by omega : d + 1 ≤ d + 2)).trans hdvdV) (dvd_mul_right _ _)
        have hu_lt_F : u < collapse (V + big ^ (d + 1) * v + big ^ d * u) := by
          have h0 := ((collapse_isLeast harg.le).1.2.2.1.2.2.2 d).1
          rwa [(dig_add_pow_cases hdvd_mid hu_big d).2.1 rfl] at h0
        exact eps_opow_lt heps (hx_u.trans hu_lt_F)
      · push Not at hhi
        have hu_le : u ≤ V + big ^ (d + 1) * v + big ^ d * u :=
          (le_mul_right u (pow_pos' goodOmega_omegaOne d)).trans le_add_self
        exact ((isNormal_opow one_lt_omega0).strictMono (hx_u.trans_le hu_le)).trans_le
          (small_bounds hhi).1
    · intro x hx
      simp only [Multiple.step, dite_eq_right pr] at hx ⊢
      have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hc_pos.ne' pr
      have hc_α : c < α := by
        have hd1 := dig_add_small_pos (big_dvd_digit_any c hdvdV) hg (by omega : 1 ≤ d + 1)
        have hd2 := (dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl
        have h0 := (hα_aff.2.2.2 (d + 1)).1
        simp only [Multiple.value, hd1, hd2] at h0
        exact h0
      have hsc_pos : 0 < fs.bracket c n :=
        bot_le.trans_lt ((hrec_mono c hc_α hc_lim Nat.zero_lt_one).trans_le
          ((hrec_mono c hc_α hc_lim).monotone hn))
      have hsc_big : fs.bracket c n < big := (fs.lt c hc_lim n).trans hc_big
      let z' := if g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c then c else z
      have hz'_big : z' < big := by dsimp only [z']; split_ifs <;> assumption
      have harg := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hsc_big))
        (hz'_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
      have heps := high_candidate_epsilon
        ((multiple_ne_level_zero_ge_big (U := .digit V d _) ⟨hdvdV, hsc_pos, hsc_big⟩
          (by simp)).trans le_self_add)
        (collapse_isLeast harg.le).1
      exact (eps_opow_lt heps hx).trans (by
        have hstep := hs_mono (Nat.lt_succ_self n)
        simpa only [Multiple.step, dite_eq_right pr] using hstep)

private theorem not_eq_sup_of_not_fixed (fs : LimitSteps) {m : ℕ} {W τ : Ordinal.{0}}
    (hdvd : big ^ (m + 1) ∣ W) (hW_pos : m = 0 → W ≠ 0)
    (hτ_lim : IsSuccLimit τ) (hτ_big : τ < big)
    (hτ_top : τ < limitOrdinal) (hroom : W + big ^ m * τ < endpoint)
    (hnot_fx : ¬ Fixed (Set.Iic endpoint) collapse (W + big ^ m * τ) W τ)
    {s : ℕ → Ordinal.{0}} (hs_mono : StrictMono s)
    (hs_arg : ∀ n ≥ 1, ∃ r < big ^ m,
      s n = collapse (W + big ^ m * fs.bracket τ n + r) ∧
      W + big ^ m * fs.bracket τ n + r < endpoint)
    (hτ_mono : StrictMono (fs.bracket τ))
    (hτ_cof : ∀ b < τ, ∃ n, b < fs.bracket τ n)
    (hγ_eps : ω ^ (⨆ n, s n) = ⨆ n, s n) :
    τ < ⨆ n, s n := by
  let γ := ⨆ n, s n
  have hlt_γ (n : ℕ) : s n < γ := (hs_mono (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup s (n + 1))
  have hb_le_γ : ∀ b < τ, b ≤ γ := by
    intro b hb
    obtain ⟨n₀, hn₀⟩ := hτ_cof b hb
    let n := max n₀ 1
    have hbn : b < fs.bracket τ n := hn₀.trans_le (hτ_mono.monotone (le_max_left _ _))
    obtain ⟨r, hr_lt, hsn_eq, hsn_room⟩ := hs_arg n (le_max_right _ _)
    have hsc_big : fs.bracket τ n < big := (fs.lt τ hτ_lim n).trans hτ_big
    have haff := (collapse_isLeast hsn_room.le).1.2.2.1
    have hd : dig big m (W + big ^ m * fs.bracket τ n + r) = fs.bracket τ n := by
      by_cases hm0 : m = 0
      · subst hm0; simp only [pow_zero] at hr_lt
        have hr0 : r = 0 := Order.lt_one_iff.1 hr_lt
        rw [hr0, add_zero, pow_zero, one_mul]
        exact dig_add_small_zero (by simpa using hdvd) hsc_big
      · have hr_small : r < big ^ m := hr_lt
        have hr_small' : r < big ^ (m + 1) :=
          hr_lt.trans (pow_lt_pow' goodOmega_omegaOne (Nat.lt_succ_self m))
        rw [dig, (add_div_mod_of_lt (pow_principal goodOmega_omegaOne _)
            (pow_ne_zero' goodOmega_omegaOne _) hr_small').2,
          (add_div_mod_of_lt (pow_principal goodOmega_omegaOne _)
            (pow_ne_zero' goodOmega_omegaOne _) hr_small).1]
        change dig big m (W + big ^ m * fs.bracket τ n) = _
        exact (dig_add_pow_cases hdvd hsc_big m).2.1 rfl
    have h0 := (haff.2.2.2 m).1
    rw [hd] at h0
    exact (hbn.trans h0).le.trans (hsn_eq ▸ (hlt_γ n).le)
  have hτ_le_γ : τ ≤ γ := by
    by_contra! hgt
    exact (lt_add_one γ).not_ge (hb_le_γ (γ + 1) (add_one_lt_of_limit hτ_lim hgt))
  rcases hτ_le_γ.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hτ_eps : ω ^ τ = τ := heq ▸ hγ_eps
    obtain ⟨γ₀, hγ₀_lt, hcγ₀⟩ := principal_preimage hτ_top ⟨τ, hτ_eps.symm⟩
    have hW_lt : W ≤ endpoint := (le_self_add : W ≤ W + big ^ m * τ).trans hroom.le
    have hW_aff : affordable W τ := by
      refine (affordable_epsilon hW_lt hτ_eps).2 fun j => ?_
      by_cases hj : j < m + 1
      · rw [dig_dvd_zero hdvd hj]; exact eps_pos hτ_eps
      · obtain ⟨r, hr_lt, hs1_eq, hs1_room⟩ := hs_arg 1 le_rfl
        have hsc1_big : fs.bracket τ 1 < big := (fs.lt τ hτ_lim 1).trans hτ_big
        have hsmall : big ^ m * fs.bracket τ 1 + r < big ^ j := by
          have h1 : big ^ m * fs.bracket τ 1 + r < big ^ (m + 1) := by
            calc big ^ m * fs.bracket τ 1 + r
                < big ^ m * fs.bracket τ 1 + big ^ m := (add_lt_add_iff_left _).2 hr_lt
              _ = big ^ m * (fs.bracket τ 1 + 1) := by rw [mul_add, mul_one]
              _ ≤ big ^ m * big := mul_le_mul_right (Order.add_one_le_of_lt hsc1_big) _
              _ = big ^ (m + 1) := (pow_succ big m).symm
          exact h1.trans_le (pow_le_pow' goodOmega_omegaOne (not_lt.1 hj))
        have hsmall' := hsmall.trans_le (pow_le_pow' goodOmega_omegaOne (Nat.le_succ j))
        have hdig_eq : dig big j (W + (big ^ m * fs.bracket τ 1 + r)) = dig big j W := by
          rw [dig, (add_div_mod_of_lt (pow_principal goodOmega_omegaOne _)
              (pow_ne_zero' goodOmega_omegaOne _) hsmall').2,
            (add_div_mod_of_lt (pow_principal goodOmega_omegaOne _)
              (pow_ne_zero' goodOmega_omegaOne _) hsmall).1]
          rfl
        rw [← add_assoc] at hdig_eq
        have h0 := ((collapse_isLeast hs1_room.le).1.2.2.1.2.2.2 j).1
        rw [hdig_eq] at h0
        exact h0.trans (hs1_eq ▸ heq ▸ hlt_γ 1)
    rcases lt_trichotomy γ₀ (W + big ^ m * τ) with hlt_arg | rfl | hgt_arg
    · have hγ₀_aff : affordable γ₀ γ := heq ▸ hcγ₀ ▸ (collapse_isLeast hγ₀_lt.le).1.2.2.1
      obtain ⟨N₁, hN₁⟩ := fin_digits_below_sup hs_mono hγ₀_lt fun j => (hγ₀_aff.2.2.2 j).1
      have hex_N₂ : ∃ N₂ ≥ 1, ∀ r < big ^ m, γ₀ < W + big ^ m * fs.bracket τ N₂ + r := by
        by_cases hltW : γ₀ < W
        · exact ⟨1, le_rfl, fun r _ => hltW.trans_le (le_self_add.trans le_self_add)⟩
        · push Not at hltW
          let rem := γ₀ - W
          have hrem_eq : W + rem = γ₀ := Ordinal.add_sub_cancel_of_le hltW
          have hrem_lt : rem < big ^ m * τ := (add_lt_add_iff_left W).1 (hrem_eq.symm ▸ hlt_arg)
          have hdiv_lt : rem / big ^ m < τ :=
            (lt_mul_iff_div_lt (pow_ne_zero' goodOmega_omegaOne m)).1 hrem_lt
          obtain ⟨N₀, hN₀⟩ := hτ_cof _ hdiv_lt
          refine ⟨max N₀ 1, le_max_right _ _, fun r _ => ?_⟩
          have hsc_gt : rem / big ^ m < fs.bracket τ (max N₀ 1) :=
            hN₀.trans_le (hτ_mono.monotone (le_max_left _ _))
          have hrem_lt' : rem < big ^ m * fs.bracket τ (max N₀ 1) := by
            calc rem = big ^ m * (rem / big ^ m) + rem % big ^ m := (div_add_mod rem _).symm
              _ < big ^ m * (rem / big ^ m) + big ^ m :=
                  (add_lt_add_iff_left _).2 (mod_lt rem (pow_ne_zero' goodOmega_omegaOne m))
              _ = big ^ m * (rem / big ^ m + 1) := by rw [mul_add, mul_one]
              _ ≤ big ^ m * fs.bracket τ (max N₀ 1) :=
                  mul_le_mul_right (Order.add_one_le_of_lt hsc_gt) _
          rw [← hrem_eq]
          exact ((add_lt_add_iff_left W).2 hrem_lt').trans_le le_self_add
      obtain ⟨N₂, hN₂_pos, hN₂⟩ := hex_N₂
      let N := max N₁ N₂
      obtain ⟨r, hr_lt, hsN_eq, hsN_room⟩ := hs_arg N (hN₂_pos.trans (le_max_right _ _))
      have hsN_eps : ω ^ s N = s N := high_candidate_epsilon
        (by
          have hpos_sc : 0 < fs.bracket τ N := bot_le.trans_lt
            ((hτ_mono Nat.zero_lt_one).trans_le
              (hτ_mono.monotone (hN₂_pos.trans (le_max_right _ _))))
          by_cases hm0 : m = 0
          · have hW_ne0 : W ≠ 0 := hW_pos hm0
            subst hm0
            obtain ⟨k, hk⟩ := hdvd
            have hk_pos : 0 < k := pos_iff_ne_zero.2 fun hk0 => hW_ne0 (by simp [hk, hk0])
            simp only [pow_zero, pow_one, zero_add] at hk ⊢
            rw [hk]
            exact (le_mul_left big hk_pos).trans (le_self_add.trans le_self_add)
          · have h1 : big ≤ big ^ m * fs.bracket τ N := by
              calc big = big ^ 1 * 1 := by simp
                _ ≤ big ^ m * 1 := mul_le_mul_left (pow_le_pow' goodOmega_omegaOne (by omega)) 1
                _ ≤ big ^ m * fs.bracket τ N :=
                    mul_le_mul_right (Order.one_le_iff_pos.2 hpos_sc) _
            exact h1.trans (le_add_self.trans le_self_add))
        (hsN_eq ▸ (collapse_isLeast hsN_room.le).1)
      have haff_N : affordable γ₀ (s N) := (affordable_epsilon hγ₀_lt.le hsN_eps).2 fun j =>
        (hN₁ j).trans_le (hs_mono.monotone (le_max_left _ _))
      have hγ₀_N : γ₀ < W + big ^ m * fs.bracket τ N + r :=
        (hN₂ r hr_lt).trans_le (add_le_add_left
          (add_le_add_right (mul_le_mul_right (hτ_mono.monotone (le_max_right _ _)) _) W) r)
      have hcol_lt : collapse γ₀ < s N := by
        rw [hsN_eq] at haff_N ⊢
        exact (collapse_lt_iff hγ₀_N hsN_room.le).2 haff_N
      rw [hcγ₀, heq] at hcol_lt
      exact lt_irrefl γ (hcol_lt.trans (hlt_γ N))
    · have h0 := ((collapse_isLeast hroom.le).1.2.2.1.2.2.2 m).1
      rw [(dig_add_pow_cases hdvd hτ_big m).2.1 rfl, hcγ₀] at h0
      exact lt_irrefl τ h0
    · exact hnot_fx ⟨hτ_lim, hW_aff, γ₀, hγ₀_lt.le, hgt_arg, hcγ₀⟩

private theorem step_sup_ge (fs : LimitSteps) {U : Multiple} (hu : U.valid) {g z : Ordinal.{0}}
    (hg : g < big) (room : U.value + g < endpoint) (hlt_top : collapse (U.value + g) < limitOrdinal)
    (hne : U ≠ .level 0) (hz_lt : z < collapse (U.value + g)) (hz_big : z < big)
    (hz_zero : g = 0 → z = 0) (hz_dom : g ≠ 0 → affordable U.value z)
    (hrec_mono : ∀ c < collapse (U.value + g), IsSuccLimit c → StrictMono (fs.bracket c))
    (hrec_cof : ∀ c < collapse (U.value + g), IsSuccLimit c → ∀ b < c, ∃ n, b < fs.bracket c n)
    (hg_tail : ∀ (γ : Ordinal.{0}), ω ^ γ = γ → z < γ →
      dig big 0 (U.value + g) < γ ∧
      ∀ ζ, U.value ≤ ζ → ζ < U.value + g → affordable ζ γ → collapse ζ < γ) :
    collapse (U.value + g) ≤ ⨆ n : ℕ, U.step fs (Set.Iic endpoint) collapse collapse g z n := by
  let s : ℕ → Ordinal.{0} := fun n => U.step fs (Set.Iic endpoint) collapse collapse g z n
  have hs_mono : StrictMono s := step_strictMono fs hu hg room hne hz_big hrec_mono
  let γ := ⨆ n : ℕ, s n
  have hlt_γ (n : ℕ) : s n < γ := (hs_mono (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup s (n + 1))
  have hγ_le_α : γ ≤ collapse (U.value + g) :=
    Ordinal.iSup_le fun n => (step_lt_collapse fs hu hg room hne hz_lt hz_big n).le
  have hγ_lt_big : γ < big := hγ_le_α.trans_lt (collapse_countable _ room.le)
  have hγ_lim : IsSuccLimit γ := sup_strictMono_limit hs_mono
  have hγ_eps : ω ^ γ = γ := by
    refine eps_of_closed hγ_lim.bot_lt (fun x hx => add_one_lt_of_limit hγ_lim hx) fun x hx => ?_
    obtain ⟨n₀, hn₀⟩ := Ordinal.lt_iSup_iff.1 hx
    let n := max n₀ 1
    have hxn : x < s n := hn₀.trans_le (hs_mono.monotone (le_max_left _ _))
    exact (step_eps_at_pos fs hu hg room hne hz_big hrec_mono (le_max_right _ _) x hxn).trans
      (hlt_γ (n + 1))
  have hz_lt_γ : z < γ := by
    by_cases hg0 : g = 0
    · rw [hz_zero hg0]; exact eps_pos hγ_eps
    · refine lt_of_le_of_lt ?_ (hlt_γ 1)
      cases U with
      | level q =>
        cases q with
        | zero => exact (hne rfl).elim
        | succ q =>
          simp only [s, Multiple.step, pow_one]
          have harg : weight * q + big + z < endpoint := by
            rw [add_assoc]
            have hbz : big + z < weight := by
              simpa only [pow_one] using (pow_principal goodOmega_omegaOne 2
                (pow_lt_pow' goodOmega_omegaOne (by decide : 1 < 2))
                (hz_big.trans_le (by simpa using pow_le_pow' goodOmega_omegaOne (by decide : 1 ≤ 2)))).trans
                (pow_lt_W goodOmega_omegaOne 2)
            exact W_mul_add_lt_omega hbz
          have hdvd : big ∣ weight * q + big :=
            ord_dvd_add (dvd_mul_of_dvd_left (by simpa using pow_dvd_weight 1) _) (dvd_refl big)
          have h0 := ((collapse_isLeast harg.le).1.2.2.1.2.2.2 0).1
          rw [dig_add_small_zero hdvd hz_big] at h0
          exact h0.le
      | digit V d c =>
        have hV_lt : V < endpoint := (le_self_add : V ≤ V + big ^ (d + 1) * c).trans_lt
          ((le_self_add : _ ≤ _ + g).trans_lt room)
        by_cases pr : ∃ v, c = v + 1
        · simp only [s, Multiple.step, dite_eq_left pr, Function.iterate_one]
          have hv_big : pr.choose < big := (lt_add_one pr.choose).trans (pr.choose_spec ▸ hu.2.2)
          have harg := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
            (power_digit_lt_weight d hz_big)
          have hdvd_mid : big ^ (d + 1) ∣ V + big ^ (d + 1) * pr.choose :=
            ord_dvd_add ((pow_dvd_pow big (by omega : d + 1 ≤ d + 2)).trans hu.1) (dvd_mul_right _ _)
          have h0 := ((collapse_isLeast harg.le).1.2.2.1.2.2.2 d).1
          rw [(dig_add_pow_cases hdvd_mid hz_big d).2.1 rfl] at h0
          exact h0.le
        · have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hu.2.1.ne' pr
          have hsc1_big : fs.bracket c 1 < big := (fs.lt c hc_lim 1).trans hu.2.2
          have hfalse : ¬ (g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c) :=
            fun h => hg0 h.1
          simp only [s, Multiple.step, dite_eq_right pr, ite_eq_right hfalse]
          have harg := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hsc1_big))
            (hz_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
          have hdvd : big ∣ V + big ^ (d + 1) * fs.bracket c 1 :=
            big_dvd_digit_any (fs.bracket c 1) hu.1
          have h0 := ((collapse_isLeast harg.le).1.2.2.1.2.2.2 0).1
          rw [dig_add_small_zero hdvd hz_big] at h0
          exact h0.le
  obtain ⟨hg_dig0, hg_close⟩ := hg_tail γ hγ_eps hz_lt_γ
  apply (collapse_isLeast room.le).2
  have hU_lt : U.value < endpoint := (le_self_add : U.value ≤ U.value + g).trans_lt room
  refine ⟨hγ_lt_big, ⟨γ, hγ_eps.symm⟩, (affordable_epsilon room.le hγ_eps).2 fun j => ?_,
    fun ζ hζ_lt hζ_aff => ?_⟩
  · by_cases hj0 : j = 0
    · subst hj0; exact hg_dig0
    · rw [dig_add_small_pos (big_dvd_multiple hu) hg (by omega)]
      cases U with
      | level q =>
        have hz_dig : dig big j (weight * q) = 0 := by
          simpa only [add_zero, dig_zero_arg] using dig_W_mul_add (Ω := big) j q 0
        rw [Multiple.value, hz_dig]; exact eps_pos hγ_eps
      | digit V d c =>
        obtain ⟨hdvdV, hc_pos, hc_big⟩ := hu
        have hV_lt : V < endpoint := (le_self_add : V ≤ V + big ^ (d + 1) * c).trans_lt hU_lt
        simp only [Multiple.value]
        rcases lt_trichotomy j (d + 1) with hlt | rfl | hgt
        · rw [(dig_add_pow_cases hdvdV hc_big j).1 hlt]; exact eps_pos hγ_eps
        · rw [(dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl]
          by_cases pr : ∃ v, c = v + 1
          · let v := pr.choose
            have hv_big : v < big := (lt_add_one v).trans (pr.choose_spec ▸ hc_big)
            have harg1 := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
              (power_digit_lt_weight d hz_big)
            have hdvd_mid : big ^ (d + 1) ∣ V + big ^ (d + 1) * v :=
              ord_dvd_add ((pow_dvd_pow big (by omega : d + 1 ≤ d + 2)).trans hdvdV) (dvd_mul_right _ _)
            have hd_v : dig big (d + 1) (V + big ^ (d + 1) * v + big ^ d * z) = v := by
              rw [(dig_add_pow_cases hdvd_mid hz_big (d + 1)).2.2 le_rfl,
                (dig_add_pow_cases hdvdV hv_big (d + 1)).2.1 rfl]
            have hv_lt_s1 : v < s 1 := by
              simp only [s, Multiple.step, dite_eq_left pr, Function.iterate_one]
              have h0 := ((collapse_isLeast harg1.le).1.2.2.1.2.2.2 (d + 1)).1
              rwa [hd_v] at h0
            rw [pr.choose_spec]
            exact add_one_lt_of_limit hγ_lim (hv_lt_s1.trans (hlt_γ 1))
          · have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hc_pos.ne' pr
            have hc_α : c < collapse (V + big ^ (d + 1) * c + g) := by
              have hd1 := dig_add_small_pos (big_dvd_digit_any c hdvdV) hg (by omega : 1 ≤ d + 1)
              have hd2 := (dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl
              have h0 := ((collapse_isLeast room.le).1.2.2.1.2.2.2 (d + 1)).1
              simp only [Multiple.value, hd1, hd2] at h0
              exact h0
            by_cases hg0 : g = 0
            · by_cases hfx_c : g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c
              · have hsc1_big : fs.bracket c 1 < big := (fs.lt c hc_lim 1).trans hc_big
                have harg1 := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hsc1_big))
                  (hc_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
                have hdvd1 : big ∣ V + big ^ (d + 1) * fs.bracket c 1 :=
                  big_dvd_digit_any (fs.bracket c 1) hdvdV
                have hc_lt_s1 : c < s 1 := by
                  simp only [s, Multiple.step, dite_eq_right pr, ite_eq_left hfx_c]
                  have h0 := ((collapse_isLeast harg1.le).1.2.2.1.2.2.2 0).1
                  rwa [dig_add_small_zero hdvd1 hc_big] at h0
                exact hc_lt_s1.trans (hlt_γ 1)
              · have hnot_fx : ¬ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c :=
                  fun h => hfx_c ⟨hg0, h⟩
                exact not_eq_sup_of_not_fixed fs hdvdV (by simp) hc_lim hc_big
                  (hc_α.trans hlt_top) hU_lt hnot_fx hs_mono
                  (fun n _ => ⟨z, hz_big.trans_le (by simpa using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos d)),
                    by simp only [s, Multiple.step, dite_eq_right pr, ite_eq_right hfx_c],
                    add_lt_endpoint (add_lt_endpoint hV_lt
                      (power_digit_lt_weight (d + 1) ((fs.lt c hc_lim n).trans hc_big)))
                      (hz_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))⟩)
                  (hrec_mono c hc_α hc_lim) (hrec_cof c hc_α hc_lim) hγ_eps
            · have hc_lt_z : c < z := by
                have hd := (dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl
                have h0 := ((hz_dom hg0).2.2.2 (d + 1)).1
                simp only [Multiple.value, hd] at h0
                exact h0
              exact hc_lt_z.trans hz_lt_γ
        · rw [(dig_add_pow_cases hdvdV hc_big j).2.2 hgt]
          by_cases pr : ∃ v, c = v + 1
          · let v := pr.choose
            have hv_big : v < big := (lt_add_one v).trans (pr.choose_spec ▸ hc_big)
            have harg1 := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
              (power_digit_lt_weight d hz_big)
            have hdvd_mid : big ^ (d + 1) ∣ V + big ^ (d + 1) * v :=
              ord_dvd_add ((pow_dvd_pow big (by omega : d + 1 ≤ d + 2)).trans hdvdV) (dvd_mul_right _ _)
            have hd_V : dig big j (V + big ^ (d + 1) * v + big ^ d * z) = dig big j V := by
              rw [(dig_add_pow_cases hdvd_mid hz_big j).2.2 (by omega),
                (dig_add_pow_cases hdvdV hv_big j).2.2 hgt]
            have hV_s1 : dig big j V < s 1 := by
              simp only [s, Multiple.step, dite_eq_left pr, Function.iterate_one]
              have h0 := ((collapse_isLeast harg1.le).1.2.2.1.2.2.2 j).1
              rwa [hd_V] at h0
            exact hV_s1.trans (hlt_γ 1)
          · have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hc_pos.ne' pr
            have hsc1_big : fs.bracket c 1 < big := (fs.lt c hc_lim 1).trans hc_big
            let z' := if g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c then c else z
            have hz'_big : z' < big := by dsimp only [z']; split_ifs <;> assumption
            have harg1 := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hsc1_big))
              (hz'_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
            have hdvd1 : big ∣ V + big ^ (d + 1) * fs.bracket c 1 :=
              big_dvd_digit_any (fs.bracket c 1) hdvdV
            have hd_V : dig big j (V + big ^ (d + 1) * fs.bracket c 1 + z') = dig big j V := by
              rw [dig_add_small_pos hdvd1 hz'_big (by omega),
                (dig_add_pow_cases hdvdV hsc1_big j).2.2 hgt]
            have hV_s1 : dig big j V < s 1 := by
              simp only [s, Multiple.step, dite_eq_right pr]
              have h0 := ((collapse_isLeast harg1.le).1.2.2.1.2.2.2 j).1
              rwa [hd_V] at h0
            exact hV_s1.trans (hlt_γ 1)
  · by_cases hζ_ge : U.value ≤ ζ
    · exact hg_close ζ hζ_ge hζ_lt hζ_aff
    · push Not at hζ_ge
      have hζ_ep : ζ < endpoint := hζ_ge.trans hU_lt
      obtain ⟨N₁, hN₁⟩ := fin_digits_below_sup hs_mono hζ_ep fun j => (hζ_aff.2.2.2 j).1
      cases U with
      | level q =>
        cases q with
        | zero => exact (hne rfl).elim
        | succ q =>
          simp only [Multiple.value] at hζ_ge
          obtain ⟨q', r, hr, rfl⟩ := exists_decomp goodOmega_omegaOne hζ_ep
          obtain ⟨d₀, hd₀⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne hr
          have hqq' : q' ≤ q := by
            by_contra! hgt
            have hle : weight * ((q + 1 : ℕ) : Ordinal.{0}) ≤ weight * q' :=
              mul_le_mul_right (by exact_mod_cast hgt) _
            exact hζ_ge.not_ge (hle.trans le_self_add)
          let N := max N₁ (d₀ + 1)
          have hN_pos : 1 ≤ N := (Nat.succ_pos d₀).trans_le (le_max_right _ _)
          have hargN : weight * q + big ^ N + z < endpoint := by
            rw [add_assoc]
            exact W_mul_add_lt_omega ((pow_principal goodOmega_omegaOne (N + 1)
              (pow_lt_pow' goodOmega_omegaOne (Nat.lt_succ_self N))
              (hz_big.trans_le (by simpa using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos N)))).trans
              (pow_lt_W goodOmega_omegaOne (N + 1)))
          have hlt_argN : weight * q' + r < weight * q + big ^ N + z := by
            rcases hqq'.lt_or_eq with hltq | rfl
            · exact (W_mul_add_lt hr hltq).trans_le (le_self_add.trans le_self_add)
            · have hrN : r < big ^ N := hd₀.trans_le (pow_le_pow' goodOmega_omegaOne (le_max_right _ _))
              rw [add_assoc]
              exact (add_lt_add_iff_left _).2 (hrN.trans_le le_self_add)
          have hsN_eps : ω ^ s N = s N := high_candidate_epsilon
            ((by simpa using pow_le_pow' goodOmega_omegaOne hN_pos : big ≤ big ^ N).trans
              (le_add_self.trans le_self_add))
            (by simpa [s, Multiple.step] using (collapse_isLeast hargN.le).1)
          have haff_sN : affordable (weight * q' + r) (s N) :=
            (affordable_epsilon hζ_ep.le hsN_eps).2 fun j =>
              (hN₁ j).trans_le (hs_mono.monotone (le_max_left _ _))
          have hcol_lt : collapse (weight * q' + r) < s N := by
            simpa only [s, Multiple.step] using (collapse_lt_iff hlt_argN hargN.le).2 haff_sN
          exact hcol_lt.trans (hlt_γ N)
      | digit V d c =>
        obtain ⟨hdvdV, hc_pos, hc_big⟩ := hu
        have hV_lt : V < endpoint := (le_self_add : V ≤ V + big ^ (d + 1) * c).trans_lt hU_lt
        simp only [Multiple.value] at hζ_ge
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
          have hs_eq (k : ℕ) : s k = F^[k] z := by
            simp only [s, Multiple.step, dite_eq_left pr]
            rfl
          have hd_lt_γ : dig big d ζ < γ := (hζ_aff.2.2.2 d).1
          obtain ⟨N₂, hN₂⟩ := Ordinal.lt_iSup_iff.1 (add_one_lt_of_limit hγ_lim hd_lt_γ)
          let N := max (max N₁ N₂) 1
          have hζ_lt_arg : ζ < V + big ^ (d + 1) * v + big ^ d * s N := by
            by_cases hlt_mid : ζ < V + big ^ (d + 1) * v
            · exact hlt_mid.trans_le le_self_add
            · push Not at hlt_mid
              let rem := ζ - (V + big ^ (d + 1) * v)
              have hrem_eq : V + big ^ (d + 1) * v + rem = ζ := Ordinal.add_sub_cancel_of_le hlt_mid
              have hrem_lt : rem < big ^ (d + 1) := by
                have h1 : V + big ^ (d + 1) * v + rem < V + big ^ (d + 1) * v + big ^ (d + 1) := by
                  rw [hrem_eq]
                  simpa only [hv_eq, mul_add, mul_one, add_assoc] using hζ_ge
                exact (add_lt_add_iff_left _).1 h1
              have hdvd_mid : big ^ (d + 1) ∣ V + big ^ (d + 1) * v :=
                ord_dvd_add ((pow_dvd_pow big (by omega : d + 1 ≤ d + 2)).trans hdvdV) (dvd_mul_right _ _)
              have hdig_d : dig big d ζ = rem / big ^ d := by
                obtain ⟨w, hw⟩ := hdvd_mid
                rw [← hrem_eq, hw, dig_mul_add (by omega : d < d + 1), dig, mod_eq_of_lt hrem_lt]
              have hdiv_le : rem / big ^ d + 1 ≤ s N := by
                rw [← hdig_d]
                exact hN₂.le.trans (hs_mono.monotone ((le_max_right _ _).trans (le_max_left _ _)))
              have hrem_lt' : rem < big ^ d * s N := by
                calc rem = big ^ d * (rem / big ^ d) + rem % big ^ d := (div_add_mod rem _).symm
                  _ < big ^ d * (rem / big ^ d) + big ^ d :=
                      (add_lt_add_iff_left _).2 (mod_lt rem (pow_ne_zero' goodOmega_omegaOne d))
                  _ = big ^ d * (rem / big ^ d + 1) := by rw [mul_add, mul_one]
                  _ ≤ big ^ d * s N := mul_le_mul_right hdiv_le _
              rw [← hrem_eq]
              exact (add_lt_add_iff_left _).2 hrem_lt'
          have huN_big : s N < big := hs_eq N ▸ hu_big_iter N
          have harg_sN1 := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hv_big))
            (power_digit_lt_weight d huN_big)
          have hsN1_eq : s (N + 1) = collapse (V + big ^ (d + 1) * v + big ^ d * s N) := by
            rw [hs_eq (N + 1), Function.iterate_succ_apply', ← hs_eq N]
          have haff_sN1 : affordable ζ (s (N + 1)) := by
            by_cases hlow : ζ < big
            · rw [affordable_small hlow]
              have h0 := hN₁ 0
              rw [dig_zero, mod_eq_of_lt hlow] at h0
              exact h0.trans_le
                (hs_mono.monotone (((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_succ N)))
            · push Not at hlow
              have hhi : big ≤ V + big ^ (d + 1) * v + big ^ d * s N := hlow.trans hζ_lt_arg.le
              have heps1 : ω ^ s (N + 1) = s (N + 1) :=
                hsN1_eq ▸ high_candidate_epsilon hhi (collapse_isLeast harg_sN1.le).1
              exact (affordable_epsilon hζ_ep.le heps1).2 fun j =>
                (hN₁ j).trans_le
                  (hs_mono.monotone (((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_succ N)))
          have hcol_lt : collapse ζ < s (N + 1) := by
            rw [hsN1_eq] at haff_sN1 ⊢
            exact (collapse_lt_iff hζ_lt_arg harg_sN1.le).2 haff_sN1
          exact hcol_lt.trans (hlt_γ (N + 1))
        · have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hc_pos.ne' pr
          have hc_α : c < collapse (V + big ^ (d + 1) * c + g) := by
            have hd1 := dig_add_small_pos (big_dvd_digit_any c hdvdV) hg (by omega : 1 ≤ d + 1)
            have hd2 := (dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl
            have h0 := ((collapse_isLeast room.le).1.2.2.1.2.2.2 (d + 1)).1
            simp only [Multiple.value, hd1, hd2] at h0
            exact h0
          have hex_N₂ : ∃ N₂ ≥ 1, ζ < V + big ^ (d + 1) * fs.bracket c N₂ := by
            by_cases hltV : ζ < V
            · exact ⟨1, le_rfl, hltV.trans_le le_self_add⟩
            · push Not at hltV
              let rem := ζ - V
              have hrem_eq : V + rem = ζ := Ordinal.add_sub_cancel_of_le hltV
              have hrem_lt : rem < big ^ (d + 1) * c := (add_lt_add_iff_left V).1 (hrem_eq.symm ▸ hζ_ge)
              have hdiv_lt : rem / big ^ (d + 1) < c :=
                (lt_mul_iff_div_lt (pow_ne_zero' goodOmega_omegaOne (d + 1))).1 hrem_lt
              obtain ⟨N₀, hN₀⟩ := hrec_cof c hc_α hc_lim _ hdiv_lt
              refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
              have hsc_gt : rem / big ^ (d + 1) < fs.bracket c (max N₀ 1) :=
                hN₀.trans_le ((hrec_mono c hc_α hc_lim).monotone (le_max_left _ _))
              have hrem_lt' : rem < big ^ (d + 1) * fs.bracket c (max N₀ 1) := by
                calc rem = big ^ (d + 1) * (rem / big ^ (d + 1)) + rem % big ^ (d + 1) :=
                      (div_add_mod rem _).symm
                  _ < big ^ (d + 1) * (rem / big ^ (d + 1)) + big ^ (d + 1) :=
                      (add_lt_add_iff_left _).2 (mod_lt rem (pow_ne_zero' goodOmega_omegaOne (d + 1)))
                  _ = big ^ (d + 1) * (rem / big ^ (d + 1) + 1) := by rw [mul_add, mul_one]
                  _ ≤ big ^ (d + 1) * fs.bracket c (max N₀ 1) :=
                      mul_le_mul_right (Order.add_one_le_of_lt hsc_gt) _
              rw [← hrem_eq]
              exact (add_lt_add_iff_left V).2 hrem_lt'
          obtain ⟨N₂, hN₂_pos, hN₂⟩ := hex_N₂
          let N := max N₁ N₂
          have hN_pos : 1 ≤ N := hN₂_pos.trans (le_max_right _ _)
          have hscN_big : fs.bracket c N < big := (fs.lt c hc_lim N).trans hc_big
          have hscN_pos : 0 < fs.bracket c N := bot_le.trans_lt
            ((hrec_mono c hc_α hc_lim Nat.zero_lt_one).trans_le
              ((hrec_mono c hc_α hc_lim).monotone hN_pos))
          let z' := if g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c then c else z
          have hz'_big : z' < big := by dsimp only [z']; split_ifs <;> assumption
          have hargN := add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hscN_big))
            (hz'_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
          have hsN_eq : s N = collapse (V + big ^ (d + 1) * fs.bracket c N + z') := by
            simp [s, Multiple.step, pr, z']
          have hsN_eps : ω ^ s N = s N := hsN_eq ▸ high_candidate_epsilon
            ((multiple_ne_level_zero_ge_big (U := .digit V d _) ⟨hdvdV, hscN_pos, hscN_big⟩
              (by simp)).trans le_self_add)
            (collapse_isLeast hargN.le).1
          have hζ_lt_argN : ζ < V + big ^ (d + 1) * fs.bracket c N + z' := by
            have h1 : V + big ^ (d + 1) * fs.bracket c N₂ ≤
                V + big ^ (d + 1) * fs.bracket c N :=
              add_le_add_right (mul_le_mul_right
                ((hrec_mono c hc_α hc_lim).monotone (le_max_right _ _)) _) V
            exact (hN₂.trans_le h1).trans_le le_self_add
          have haff_sN : affordable ζ (s N) := (affordable_epsilon hζ_ep.le hsN_eps).2 fun j =>
            (hN₁ j).trans_le (hs_mono.monotone (le_max_left _ _))
          have hcol_lt : collapse ζ < s N :=
            hsN_eq ▸ (collapse_lt_iff hζ_lt_argN hargN.le).2 (hsN_eq ▸ haff_sN)
          exact hcol_lt.trans (hlt_γ N)

theorem cofinal_of_clauses (fs : LimitSteps) (Ex : Ordinal.{0} → Prop)
    (htop : ∀ n, fs.bracket limitOrdinal n = collapse (weight * n))
    (hsum : ∀ e r : Ordinal.{0}, IsSuccLimit r → ω ^ e + r < ω ^ e * ω →
      ω ^ e + r < limitOrdinal → ∀ n, fs.bracket (ω ^ e + r) n = ω ^ e + fs.bracket r n)
    (hprin : ∀ U, U.valid → ∀ g < big, U.value + g < endpoint →
      collapse (U.value + g) < limitOrdinal → IsSuccLimit (collapse (U.value + g)) →
      ¬ Ex (collapse (U.value + g)) → ∀ n,
      fs.bracket (collapse (U.value + g)) n =
        principalStep fs (Set.Iic endpoint) collapse collapse U g n)
    (hmono : ∀ {α : Ordinal.{0}}, α ≤ limitOrdinal → IsSuccLimit α → StrictMono (fs.bracket α))
    (hex : ∀ a, Ex a → ∀ {β : Ordinal.{0}}, β < a → ∃ n, β < fs.bracket a n) :
    ∀ {α : Ordinal.{0}}, α ≤ limitOrdinal → IsSuccLimit α →
      ∀ {β : Ordinal.{0}}, β < α → ∃ n, β < fs.bracket α n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hl β hβα
    rcases hα.lt_or_eq with hlt | rfl
    · by_cases hr0 : α - ω ^ Ordinal.log ω α = 0
      · by_cases hEx : Ex α
        · exact hex α hEx hβα
        · have hp_eq : ω ^ Ordinal.log ω α = α := by
            have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hl.bot_lt.ne')
            rwa [hr0, add_zero] at h
          obtain ⟨ξ, hξ_lt, hξ_eq⟩ := principal_preimage hlt ⟨Ordinal.log ω α, hp_eq.symm⟩
          obtain ⟨U, g, hu, hg, rfl⟩ := decomp_multiple hξ_lt
          have hfn : fs.bracket α = fun n =>
              principalStep fs (Set.Iic endpoint) collapse collapse U g n :=
            funext fun n => hξ_eq ▸ hprin U hu g hg hξ_lt (hξ_eq ▸ hlt) (hξ_eq ▸ hl)
              (hξ_eq ▸ hEx) n
          suffices hsup : α ≤ ⨆ n : ℕ, fs.bracket α n from
            Ordinal.lt_iSup_iff.1 (hβα.trans_le hsup)
          rw [hfn, ← hξ_eq]
          have hrec_mono : ∀ c < collapse (U.value + g), IsSuccLimit c → StrictMono (fs.bracket c) :=
            fun c hc hclim => hmono (hc.trans (hξ_eq ▸ hlt)).le hclim
          have hrec_cof : ∀ c < collapse (U.value + g), IsSuccLimit c → ∀ b < c, ∃ n, b < fs.bracket c n :=
            fun c hc hclim b hbc => ih c (hc.trans_eq hξ_eq) (hc.trans (hξ_eq ▸ hlt)).le hclim hbc
          have hg_α : g < collapse (U.value + g) := by
            have h0 := ((collapse_isLeast hξ_lt.le).1.2.2.1.2.2.2 0).1
            rwa [dig_add_small_zero (big_dvd_multiple hu) hg] at h0
          by_cases pr : ∃ v, g = v + 1
          · simp only [principalStep, dite_eq_left pr]
            let v := pr.choose
            have hv_eq : g = v + 1 := pr.choose_spec
            have hv_big : v < big := (lt_add_one v).trans (hv_eq ▸ hg)
            have harg_v : U.value + v < endpoint :=
              ((add_lt_add_iff_left U.value).2 (hv_eq ▸ lt_add_one v)).trans hξ_lt
            by_cases hU0 : U = .level 0
            · subst hU0
              simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add, Multiple.step]
              have hcg : collapse g = collapse v * ω := by rw [hv_eq, collapse_succ_small hv_big]
              rw [hcg]
              change collapse v * ω ≤ ⨆ n : ℕ, collapse v * n
              have hz_pos : 0 < collapse v :=
                (bot_le : 0 ≤ v).trans_lt ((affordable_small hv_big).1 (small_spec hv_big).1.2.2.1)
              rw [(isNormal_mul_right hz_pos).le_iff_forall_le isSuccLimit_omega0]
              intro m hm
              obtain ⟨k, rfl⟩ := lt_omega0.1 hm
              exact Ordinal.le_iSup (fun k : ℕ => collapse v * k) k
            · let z := collapse (U.value + v)
              have hz_big : z < big := collapse_countable _ harg_v.le
              have hz_eps : ω ^ z = z := high_candidate_epsilon
                ((multiple_ne_level_zero_ge_big hu hU0).trans le_self_add)
                (collapse_isLeast harg_v.le).1
              have hz_aff := (collapse_isLeast harg_v.le).1.2.2.1
              have hz_lt : z < collapse (U.value + g) := by
                have hα_eps := high_candidate_epsilon
                  ((multiple_ne_level_zero_ge_big hu hU0).trans le_self_add)
                  (collapse_isLeast hξ_lt.le).1
                have hα_aff := (collapse_isLeast hξ_lt.le).1.2.2.1
                refine (collapse_lt_iff ((add_lt_add_iff_left U.value).2 (hv_eq ▸ lt_add_one v)) hξ_lt.le).2
                  ((affordable_epsilon harg_v.le hα_eps).2 fun j => ?_)
                by_cases hj0 : j = 0
                · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hv_big]
                  exact (hv_eq ▸ lt_add_one v).trans hg_α
                · rw [dig_add_small_pos (big_dvd_multiple hu) hv_big (by omega),
                    ← dig_add_small_pos (big_dvd_multiple hu) hg (by omega)]
                  exact (hα_aff.2.2.2 j).1
              have hz_dom : affordable U.value z :=
                (affordable_epsilon ((le_self_add : U.value ≤ U.value + v).trans harg_v.le) hz_eps).2 fun j => by
                  by_cases hj0 : j = 0
                  · subst hj0; rw [dig_dvd_zero (by simpa using big_dvd_multiple hu) Nat.zero_lt_one]
                    exact eps_pos hz_eps
                  · rw [← dig_add_small_pos (big_dvd_multiple hu) hv_big (by omega)]
                    exact (hz_aff.2.2.2 j).1
              refine step_sup_ge fs hu hg hξ_lt (hξ_eq ▸ hlt) hU0 hz_lt hz_big
                (fun hg0 => absurd (hv_eq.symm.trans hg0)
                  (fun h => (bot_le.trans_lt (lt_add_one v)).ne' h))
                (fun _ => hz_dom) hrec_mono hrec_cof fun γ hγ_eps hz_γ => ⟨?_, ?_⟩
              · rw [dig_add_small_zero (big_dvd_multiple hu) hg, hv_eq]
                have hv_z : v < z := by
                  have h0 := (hz_aff.2.2.2 0).1
                  rwa [dig_add_small_zero (big_dvd_multiple hu) hv_big] at h0
                exact add_one_lt_of_limit (eps_limit hγ_eps) (hv_z.trans hz_γ)
              · intro ζ hζ_ge hζ_lt _
                let rem := ζ - U.value
                have hrem_eq : U.value + rem = ζ := Ordinal.add_sub_cancel_of_le hζ_ge
                have hrem_lt : rem < g := (add_lt_add_iff_left U.value).1 (hrem_eq.symm ▸ hζ_lt)
                have hrem_le : rem ≤ v := Order.lt_add_one_iff.1 (hv_eq ▸ hrem_lt)
                rcases hrem_le.lt_or_eq with hrv | hrv
                · have hζ_v : ζ < U.value + v := hrem_eq ▸ (add_lt_add_iff_left U.value).2 hrv
                  have hrem_big : rem < big := hrv.trans hv_big
                  have hv_z : v < z := by
                    have h0 := (hz_aff.2.2.2 0).1
                    rwa [dig_add_small_zero (big_dvd_multiple hu) hv_big] at h0
                  have haff_z : affordable ζ z :=
                    (affordable_epsilon (hζ_v.le.trans harg_v.le) hz_eps).2 fun j => by
                      rw [← hrem_eq]
                      by_cases hj0 : j = 0
                      · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hrem_big]
                        exact hrv.trans hv_z
                      · rw [dig_add_small_pos (big_dvd_multiple hu) hrem_big (by omega)]
                        exact (hz_dom.2.2.2 j).1
                  exact ((collapse_lt_iff hζ_v harg_v.le).2 haff_z).trans hz_γ
                · rw [hrv] at hrem_eq
                  rw [← hrem_eq]; exact hz_γ
          · by_cases hz0 : g = 0
            · simp only [principalStep, dite_eq_right pr, ite_eq_left hz0]
              by_cases hU0 : U = .level 0
              · subst hU0 hz0
                simp only [Multiple.value, Nat.cast_zero, mul_zero, add_zero, collapse_zero] at hξ_eq
                exact (not_isSuccLimit_one (hξ_eq ▸ hl)).elim
              · refine step_sup_ge fs hu hg hξ_lt (hξ_eq ▸ hlt) hU0 (hξ_eq ▸ hl).bot_lt
                  (Omega_pos goodOmega_omegaOne) (fun _ => rfl) (fun h => absurd hz0 h)
                  hrec_mono hrec_cof fun γ hγ_eps _ => ⟨?_, ?_⟩
                · rw [hz0, add_zero, dig_dvd_zero (by simpa using big_dvd_multiple hu) Nat.zero_lt_one]
                  exact eps_pos hγ_eps
                · intro ζ hζ_ge hζ_lt _
                  rw [hz0, add_zero] at hζ_lt
                  exact absurd hζ_lt (not_lt.2 hζ_ge)
            · simp only [principalStep, dite_eq_right pr, ite_eq_right hz0]
              by_cases hfx : Fixed (Set.Iic endpoint) collapse (U.value + g) U.value g
              · simp only [ite_eq_left hfx]
                by_cases hU0 : U = .level 0
                · subst hU0
                  simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add, Multiple.step] at hfx ⊢
                  obtain ⟨hglim, -, γ₀, hγ₀_le, hlt_γ₀, hcγ₀⟩ := hfx
                  have hγ₀_ge : big ≤ γ₀ := by
                    by_contra! hγ₀_lt
                    have h1 : γ₀ < collapse γ₀ := (affordable_small hγ₀_lt).1 (small_spec hγ₀_lt).1.2.2.1
                    exact lt_irrefl g (hlt_γ₀.trans (hcγ₀ ▸ h1))
                  have hcg : collapse g = g * ω := by
                    rw [← hcγ₀, (collapse_high_value hγ₀_ge hγ₀_le).2]
                  rw [hcg, (isNormal_mul_right hglim.bot_lt).le_iff_forall_le isSuccLimit_omega0]
                  intro m hm
                  obtain ⟨k, rfl⟩ := lt_omega0.1 hm
                  exact Ordinal.le_iSup (fun k : ℕ => g * k) k
                · obtain ⟨_, hU_aff_g, γ₀, hγ₀_le, hlt_γ₀, hcγ₀⟩ := hfx
                  have hg_eps : ω ^ g = g := hcγ₀ ▸ high_candidate_epsilon
                    (((multiple_ne_level_zero_ge_big hu hU0).trans le_self_add).trans hlt_γ₀.le)
                    (collapse_isLeast hγ₀_le).1
                  refine step_sup_ge fs hu hg hξ_lt (hξ_eq ▸ hlt) hU0 hg_α hg
                    (fun h => absurd h hz0) (fun _ => hU_aff_g) hrec_mono hrec_cof fun γ hγ_eps hz_γ => ⟨?_, ?_⟩
                  · rw [dig_add_small_zero (big_dvd_multiple hu) hg]; exact hz_γ
                  · intro ζ hζ_ge hζ_lt _
                    let rem := ζ - U.value
                    have hrem_eq : U.value + rem = ζ := Ordinal.add_sub_cancel_of_le hζ_ge
                    have hrem_lt : rem < g := (add_lt_add_iff_left U.value).1 (hrem_eq.symm ▸ hζ_lt)
                    have hrem_big : rem < big := hrem_lt.trans hg
                    have haff_g : affordable ζ g :=
                      (affordable_epsilon (hζ_lt.le.trans hξ_lt.le) hg_eps).2 fun j => by
                        rw [← hrem_eq]
                        by_cases hj0 : j = 0
                        · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hrem_big]; exact hrem_lt
                        · rw [dig_add_small_pos (big_dvd_multiple hu) hrem_big (by omega)]
                          exact (hU_aff_g.2.2.2 j).1
                    have hcol_g : collapse ζ < g :=
                      hcγ₀ ▸ (collapse_lt_iff (hζ_lt.trans hlt_γ₀) hγ₀_le).2 (hcγ₀.symm ▸ haff_g)
                    exact hcol_g.trans hz_γ
              · simp only [ite_eq_right hfx]
                have hg_lim : IsSuccLimit g := limit_of_ne_zero_succ hz0 pr
                let s : ℕ → Ordinal.{0} := fun n => collapse (U.value + fs.bracket g n)
                have hs_mono : StrictMono s := by
                  have hfull := hmono hlt.le hl
                  rw [hfn] at hfull
                  simpa only [principalStep, dite_eq_right pr, ite_eq_right hz0,
                    ite_eq_right hfx] using hfull
                let γ := ⨆ n : ℕ, s n
                have hlt_γ (n : ℕ) : s n < γ :=
                  (hs_mono (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup s (n + 1))
                have hγ_le_α : γ ≤ collapse (U.value + g) := Ordinal.iSup_le fun n => by
                  have hlt_n := principalStep_lt fs hu hg hξ_lt (hξ_eq ▸ hl) n
                  simpa only [principalStep, dite_eq_right pr, ite_eq_right hz0, ite_eq_right hfx]
                    using hlt_n.le
                have hγ_lt_big : γ < big := hγ_le_α.trans_lt (collapse_countable _ hξ_lt.le)
                have hγ_lim : IsSuccLimit γ := sup_strictMono_limit hs_mono
                by_cases hU0 : U = .level 0
                · subst hU0
                  have hs_simp (n : ℕ) : s n = collapse (fs.bracket g n) := by
                    simp [s, Multiple.value]
                  simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add] at hfx hξ_lt
                  have hval0 : (Multiple.level 0).value + g = g := by simp [Multiple.value]
                  change collapse ((Multiple.level 0).value + g) ≤ γ
                  rw [hval0]
                  apply (small_spec hg).2
                  have hexp : ∀ n, ∃ e : Ordinal.{0}, s n = ω ^ e := fun n => by
                    rw [hs_simp n]
                    exact (small_spec ((fs.lt g hg_lim n).trans hg)).1.2.1
                  choose e he using hexp
                  let E := ⨆ n : ℕ, e n
                  have hγ_pow : γ = ω ^ E := by
                    refine le_antisymm
                      (Ordinal.iSup_le fun n => by
                        rw [he n]; exact (isNormal_opow one_lt_omega0).monotone (Ordinal.le_iSup e n))
                      ?_
                    rcases zero_or_succ_or_isSuccLimit E with hE0 | ⟨u, huE⟩ | hElim
                    · rw [hE0, opow_zero]; exact Order.one_le_iff_pos.2 hγ_lim.bot_lt
                    · have hu_lt : u < E := huE ▸ Order.lt_succ u
                      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hu_lt
                      have hEn : E ≤ e n := huE ▸ Order.succ_le_of_lt hn
                      exact ((isNormal_opow one_lt_omega0).monotone hEn).trans
                        ((he n).symm ▸ Ordinal.le_iSup s n)
                    · rw [(isNormal_opow one_lt_omega0).le_iff_forall_le hElim]
                      intro x hxE
                      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hxE
                      exact ((isNormal_opow one_lt_omega0).monotone hn.le).trans
                        ((he n).symm ▸ Ordinal.le_iSup s n)
                  have hωg_le_γ : ω ^ g ≤ γ := by
                    rw [(isNormal_opow one_lt_omega0).le_iff_forall_le hg_lim]
                    intro x hxg
                    obtain ⟨n, hn⟩ := hrec_cof g hg_α hg_lim x hxg
                    have h1 : ω ^ x < ω ^ fs.bracket g n :=
                      (opow_lt_opow_iff_right one_lt_omega0).2 hn
                    have h2 : ω ^ fs.bracket g n ≤ s n := by
                      rw [hs_simp n]
                      exact (small_bounds ((fs.lt g hg_lim n).trans hg)).1
                    exact ((h1.trans_le h2).trans (hlt_γ n)).le
                  have hg_lt_ωg : g < ω ^ g := by
                    refine (right_le_opow g one_lt_omega0).lt_of_ne fun h_eps => ?_
                    obtain ⟨γ₀, hγ₀_lt, hcγ₀⟩ := principal_preimage (hg_α.trans (hξ_eq ▸ hlt)) ⟨g, h_eps⟩
                    have hgt_g : g < γ₀ := by
                      by_contra! hle_g
                      have hbnd := (small_bounds (hle_g.trans_lt hg)).2
                      have hne_g : γ₀ ≠ g := fun heq_g => by
                        rw [heq_g] at hcγ₀
                        have h0 := (affordable_small hg).1 (small_spec hg).1.2.2.1
                        rw [hcγ₀] at h0
                        exact lt_irrefl g h0
                      have hlt_eps : ω ^ (γ₀ + 1) < g :=
                        h_eps ▸ (opow_lt_opow_iff_right one_lt_omega0).2
                          (add_one_lt_of_limit (eps_limit h_eps.symm) (hle_g.lt_of_ne hne_g))
                      exact (hcγ₀ ▸ hbnd).not_gt hlt_eps
                    have haff0 : affordable 0 g :=
                      (affordable_small (Omega_pos goodOmega_omegaOne)).2 hg_lim.bot_lt
                    exact hfx ⟨hg_lim, haff0, γ₀, hγ₀_lt.le, hgt_g, hcγ₀⟩
                  refine ⟨hγ_lt_big, ⟨E, hγ_pow⟩, (affordable_small hg).2 (hg_lt_ωg.trans_le hωg_le_γ),
                    fun z hzg _ => ?_⟩
                  obtain ⟨n, hn⟩ := hrec_cof g hg_α hg_lim z hzg
                  have hgn_big := (fs.lt g hg_lim n).trans hg
                  have hz_sn : z < collapse (fs.bracket g n) :=
                    hn.trans ((affordable_small hgn_big).1 (small_spec hgn_big).1.2.2.1)
                  exact ((collapse_lt_iff hn (lt_big_le_endpoint hgn_big)).2
                    ((affordable_small (hzg.trans hg)).2 hz_sn)).trans
                    ((hs_simp n).symm ▸ hlt_γ n)
                · have hU_ge : big ≤ U.value := multiple_ne_level_zero_ge_big hu hU0
                  have harg_n (n : ℕ) : U.value + fs.bracket g n < endpoint :=
                    ((add_lt_add_iff_left U.value).2 (fs.lt g hg_lim n)).trans hξ_lt
                  have hs_eps (n : ℕ) : ω ^ s n = s n :=
                    high_candidate_epsilon (hU_ge.trans le_self_add) (collapse_isLeast (harg_n n).le).1
                  have hγ_eps : ω ^ γ = γ := by
                    refine eps_of_closed hγ_lim.bot_lt (fun x hx => add_one_lt_of_limit hγ_lim hx) fun x hx => ?_
                    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
                    exact (eps_opow_lt (hs_eps n) hn).trans (hlt_γ n)
                  have hdvd1 : big ^ (0 + 1) ∣ U.value := by simpa using big_dvd_multiple hu
                  have hU_ne0 : U.value ≠ 0 :=
                    bot_lt_iff_ne_bot.1 ((Omega_pos goodOmega_omegaOne).trans_le hU_ge)
                  have hg_lt_γ : g < γ := not_eq_sup_of_not_fixed fs hdvd1 (fun _ => hU_ne0)
                    hg_lim hg (hg_α.trans (hξ_eq ▸ hlt))
                    (by simpa only [pow_zero, one_mul] using hξ_lt)
                    (by simpa only [pow_zero, one_mul] using hfx) hs_mono
                    (fun n _ => ⟨0, by simp, by simp [s], by simpa using harg_n n⟩)
                    (hrec_mono g hg_α hg_lim) (hrec_cof g hg_α hg_lim) hγ_eps
                  apply (collapse_isLeast hξ_lt.le).2
                  refine ⟨hγ_lt_big, ⟨γ, hγ_eps.symm⟩,
                    (affordable_epsilon hξ_lt.le hγ_eps).2 fun j => ?_, fun ζ hζ_lt hζ_aff => ?_⟩
                  · by_cases hj0 : j = 0
                    · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hg]; exact hg_lt_γ
                    · rw [dig_add_small_pos (big_dvd_multiple hu) hg (by omega),
                        ← dig_add_small_pos (big_dvd_multiple hu)
                          ((fs.lt g hg_lim 0).trans hg) (by omega)]
                      exact (((collapse_isLeast (harg_n 0).le).1.2.2.1.2.2.2 j).1).trans (hlt_γ 0)
                  · have hζ_ep : ζ < endpoint := hζ_lt.trans hξ_lt
                    obtain ⟨N₁, hN₁⟩ := fin_digits_below_sup hs_mono hζ_ep fun j => (hζ_aff.2.2.2 j).1
                    have hex_N₂ : ∃ N₂, ζ < U.value + fs.bracket g N₂ := by
                      by_cases hltU : ζ < U.value
                      · exact ⟨0, hltU.trans_le le_self_add⟩
                      · push Not at hltU
                        let rem := ζ - U.value
                        have hrem_eq : U.value + rem = ζ := Ordinal.add_sub_cancel_of_le hltU
                        have hrem_lt : rem < g := (add_lt_add_iff_left U.value).1 (hrem_eq.symm ▸ hζ_lt)
                        obtain ⟨N₂, hN₂⟩ := hrec_cof g hg_α hg_lim rem hrem_lt
                        exact ⟨N₂, hrem_eq ▸ (add_lt_add_iff_left U.value).2 hN₂⟩
                    obtain ⟨N₂, hN₂⟩ := hex_N₂
                    let N := max N₁ N₂
                    have hζ_N : ζ < U.value + fs.bracket g N :=
                      hN₂.trans_le (add_le_add_right ((hrec_mono g hg_α hg_lim).monotone (le_max_right _ _)) _)
                    have haff_N : affordable ζ (s N) :=
                      (affordable_epsilon hζ_ep.le (hs_eps N)).2 fun j =>
                        (hN₁ j).trans_le (hs_mono.monotone (le_max_left _ _))
                    exact ((collapse_lt_iff hζ_N (harg_n N).le).2 haff_N).trans (hlt_γ N)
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
        by_cases hβp : β < ω ^ e
        · refine ⟨0, ?_⟩
          rw [← ha_eq, hsum e r hr_lim hp_lt hlt_top 0]
          exact hβp.trans_le le_self_add
        · push Not at hβp
          let β' := β - ω ^ e
          have hβ_eq : ω ^ e + β' = β := Ordinal.add_sub_cancel_of_le hβp
          have hβ'_lt : β' < r := (add_lt_add_iff_left (ω ^ e)).1 (hβ_eq.symm ▸ ha_eq.symm ▸ hβα)
          obtain ⟨n, hn⟩ := ih r hr_lt (hr_lt.trans hlt).le hr_lim hβ'_lt
          refine ⟨n, ?_⟩
          rw [← ha_eq, hsum e r hr_lim hp_lt hlt_top n, ← hβ_eq]
          exact (add_lt_add_iff_left (ω ^ e)).2 hn
    · rw [collapse_endpoint_eq_sup] at hβα
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβα
      exact ⟨n, (htop n).symm ▸ hn⟩

/-- Proposition 2.7: `(α{n})_{n ∈ ℕ}` is cofinal in `α` at every limit `α ≤ Λ`. -/
theorem sem_cofinal {α : Ordinal.{0}} (hα : α ≤ limitOrdinal) (hl : IsSuccLimit α) :
    ∀ {β : Ordinal.{0}}, β < α → ∃ n, β < semSteps.bracket α n :=
  cofinal_of_clauses semSteps (fun _ => False) sem_top sem_sum
    (fun U hu g hg room hlt hlim _ n => sem_principal U hu g hg room hlt hlim n)
    sem_strictMono (fun _ h => h.elim) hα hl

end
end TreeLean.Semantic
