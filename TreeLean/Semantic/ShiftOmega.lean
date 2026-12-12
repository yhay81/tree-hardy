import TreeLean.Semantic.Lower

/-!
# Second `GoodFS` system: 1-step shifted `(H4e)` (`τ = Ω` iteration)

This module constructs `semStepsShiftOmega`, the fundamental-sequence system obtained from
`semSteps` (Definition 2.6) by shifting only clause `(H4e)` from `F^[n] z` to `F^[n + 1] z`
(the 1-step shift of the `τ = Ω` iteration discussed in Section 2.5 and verified in
Proposition 5.5).

Main results:
* `semStepsShiftOmega_strictMono`, `semStepsShiftOmega_cofinal`: strictly increasing and cofinal
  at every limit `α ≤ Λ`.
* `sem_le_shiftOmega`: pointwise dominance `semSteps.bracket α n ≤ semStepsShiftOmega.bracket α n`
  at every limit `α ≤ Λ`, yielding global strict regularity and `(G3)` directly from `semSteps`.
* `semStepsShiftOmega_goodFS : GoodFS semStepsShiftOmega`: a second, genuinely distinct `GoodFS`
  instance (so every `*_of_goodFS` theorem applies verbatim to both `semSteps` and
  `semStepsShiftOmega`).
* `shiftOmega_theta_Omega_one`, `hardy_sem_theta_Omega_two`, `hardy_shiftOmega_theta_Omega_two`,
  `semStepsShiftOmega_ne_semSteps`: `semStepsShiftOmega` differs from `semSteps` both in its
  fundamental sequences (`ϑ(Ω){1} = ω ≠ 1`) and in its Hardy outputs
  (`H'_{ϑ(Ω)}(2) = 8 ≠ 4 = H_{ϑ(Ω)}(2)`).
* `sem_second_step_ge` and `shiftOmega_no_first_overshoot`: in `semSteps` the Proposition 2.13
  overshoot already disappears at index `2` (`α{i+1} ≤ γ{2}`), and in `semStepsShiftOmega` it
  disappears at index `1` (`α{i+1} ≤ γ{1}`).
-/

namespace TreeLean.Semantic
open Ordinal Order TreeLean.Theta TreeLean.FDW
noncomputable section
open Classical

/-! ## 1. Shifted `(H4e)` step and transfinite construction of `semStepsShiftOmega` -/

/-- Clause `(H4b)`–`(H4e)` with `(H4e)` shifted by one iteration (`F^[n + 1] z`). -/
def Multiple.stepShiftOmega (U : Multiple) (s : LimitSteps) (g z : Ordinal.{0}) (n : ℕ) :
    Ordinal.{0} :=
  match U with
  | .level 0 => z * n
  | .level (q + 1) => collapse (weight * q + big ^ n + z)
  | .digit V d c =>
    if h : ∃ v, c = v + 1 then
      (fun u => collapse (V + big ^ (d + 1) * h.choose + big ^ d * u))^[n + 1] z
    else
      let z' := if g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c
        then c else z
      collapse (V + big ^ (d + 1) * s.bracket c n + z')

/-- Clause `(H4)` with `(H4e)` shifted by one iteration. -/
def principalStepShiftOmega (s : LimitSteps) (U : Multiple) (g : Ordinal.{0}) (n : ℕ) :
    Ordinal.{0} :=
  if h : ∃ v, g = v + 1 then
    U.stepShiftOmega s g (collapse (U.value + h.choose)) n
  else if g = 0 then
    U.stepShiftOmega s g 0 n
  else if Fixed (Set.Iic endpoint) collapse (U.value + g) U.value g then
    U.stepShiftOmega s g g n
  else
    collapse (U.value + s.bracket g n)

private theorem stepShiftOmega_eq_step (U : Multiple) (s : LimitSteps) (g z : Ordinal.{0}) (n : ℕ) :
    U.stepShiftOmega s g z n =
      match U with
      | .digit _ _ c =>
        if ∃ v, c = v + 1 then U.step s (Set.Iic endpoint) collapse collapse g z (n + 1)
        else U.step s (Set.Iic endpoint) collapse collapse g z n
      | _ => U.step s (Set.Iic endpoint) collapse collapse g z n := by
  cases U with
  | level q => cases q <;> rfl
  | digit V d c =>
    by_cases pr : ∃ v, c = v + 1
    · simp [Multiple.stepShiftOmega, Multiple.step, pr]
    · simp [Multiple.stepShiftOmega, Multiple.step, pr]

private theorem stepShiftOmega_lt_collapse (s : LimitSteps) {U : Multiple} (hu : U.valid)
    {g z : Ordinal.{0}} (hg : g < big) (room : U.value + g < endpoint) (hne : U ≠ .level 0)
    (hz_lt : z < collapse (U.value + g)) (hz_big : z < big) (n : ℕ) :
    U.stepShiftOmega s g z n < collapse (U.value + g) := by
  rw [stepShiftOmega_eq_step]
  cases U with
  | level q => exact step_lt_collapse s hu hg room hne hz_lt hz_big n
  | digit V d c =>
    dsimp only
    split_ifs
    · exact step_lt_collapse s hu hg room hne hz_lt hz_big (n + 1)
    · exact step_lt_collapse s hu hg room hne hz_lt hz_big n

private theorem principalStepShiftOmega_lt (s : LimitSteps) {U : Multiple} (hu : U.valid)
    {g : Ordinal.{0}} (hg : g < big) (room : U.value + g < endpoint)
    (hl : IsSuccLimit (collapse (U.value + g))) (n : ℕ) :
    principalStepShiftOmega s U g n < collapse (U.value + g) := by
  by_cases hU0 : U = .level 0
  · subst hU0
    have heq : principalStepShiftOmega s (.level 0) g n =
        principalStep s (Set.Iic endpoint) collapse collapse (.level 0) g n := by
      unfold principalStepShiftOmega principalStep
      split_ifs <;> rfl
    rw [heq]
    exact principalStep_lt s hu hg room hl n
  · have hα_aff : affordable (U.value + g) (collapse (U.value + g)) :=
      (collapse_isLeast room.le).1.2.2.1
    have hg_α : g < collapse (U.value + g) := by
      have h0 := (hα_aff.2.2.2 0).1
      rwa [dig_add_small_zero (big_dvd_multiple hu) hg] at h0
    have hsmall_step : ∀ {v : Ordinal.{0}}, v < g → collapse (U.value + v) < collapse (U.value + g) := by
      intro v hvg
      have hv_big : v < big := hvg.trans hg
      have hlt_arg : U.value + v < U.value + g := (add_lt_add_iff_left U.value).2 hvg
      have hα_eps : ω ^ collapse (U.value + g) = collapse (U.value + g) :=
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
    · simp only [principalStepShiftOmega, dite_eq_left pr]
      have hvg : pr.choose < g := (lt_add_one pr.choose).trans_eq pr.choose_spec.symm
      exact stepShiftOmega_lt_collapse s hu hg room hU0 (hsmall_step hvg)
        (collapse_countable _ (((add_lt_add_iff_left _).2 hvg).trans room).le) n
    · by_cases hz0 : g = 0
      · simp only [principalStepShiftOmega, dite_eq_right pr, ite_eq_left hz0]
        exact stepShiftOmega_lt_collapse s hu hg room hU0 hl.bot_lt (Omega_pos goodOmega_omegaOne) n
      · simp only [principalStepShiftOmega, dite_eq_right pr, ite_eq_right hz0]
        by_cases hfx : Fixed (Set.Iic endpoint) collapse (U.value + g) U.value g
        · rw [ite_eq_left hfx]
          exact stepShiftOmega_lt_collapse s hu hg room hU0 hg_α hg n
        · rw [ite_eq_right hfx]
          exact hsmall_step (s.lt g (limit_of_ne_zero_succ hz0 pr) n)

private theorem principalStepShiftOmega_local_s {s₁ s₂ : LimitSteps} {U : Multiple} (hu : U.valid)
    {g : Ordinal.{0}} (hg : g < big) (room : U.value + g < endpoint) (n : ℕ)
    (hagree : ∀ b < collapse (U.value + g), s₁.bracket b n = s₂.bracket b n) :
    principalStepShiftOmega s₁ U g n = principalStepShiftOmega s₂ U g n := by
  have hα_aff : affordable (U.value + g) (collapse (U.value + g)) := (collapse_isLeast room.le).1.2.2.1
  have hg_α : g < collapse (U.value + g) := by
    have h0 := (hα_aff.2.2.2 0).1
    rwa [dig_add_small_zero (big_dvd_multiple hu) hg] at h0
  have hstep_eq : ∀ z, U.stepShiftOmega s₁ g z n = U.stepShiftOmega s₂ g z n := by
    intro z
    cases U with
    | level q => cases q <;> rfl
    | digit V d c =>
      by_cases pr : ∃ v, c = v + 1
      · simp [Multiple.stepShiftOmega, pr]
      · have hc_α : c < collapse ((Multiple.digit V d c).value + g) := by
          have hd1 := dig_add_small_pos (big_dvd_digit_any c hu.1) hg (by omega : 1 ≤ d + 1)
          have hd2 := (dig_add_pow_cases hu.1 hu.2.2 (d + 1)).2.1 rfl
          have h0 := (hα_aff.2.2.2 (d + 1)).1
          simp only [Multiple.value, hd1, hd2] at h0
          exact h0
        simp only [Multiple.stepShiftOmega, dite_eq_right pr, hagree c hc_α]
  unfold principalStepShiftOmega
  split_ifs
  · exact hstep_eq _
  · exact hstep_eq _
  · exact hstep_eq _
  · rw [hagree g hg_α]

private def assembleShiftOmega (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) : Descending a := by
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
        exact ⟨principalStepShiftOmega s U g n,
          fun _ => (principalStepShiftOmega_lt s hdec.1 hdec.2.1 (hdec.2.2 ▸ hξ_lt)
            (hval ▸ hl) n).trans_eq hval⟩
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

private def atOrdinalShiftOmega (a : Ordinal.{0}) : ℕ → Descending a :=
  assembleShiftOmega (restricted a fun b _ => atOrdinalShiftOmega b) a
termination_by a

/-- Fundamental sequences obtained from `semSteps` by shifting only clause `(H4e)`
(`τ = Ω` iteration) from `F^[n] z` to `F^[n + 1] z`. -/
def semStepsShiftOmega : LimitSteps where
  bracket a n := (atOrdinalShiftOmega a n).1
  lt a hl n := (atOrdinalShiftOmega a n).2 hl

private theorem unfold_shiftOmega (a : Ordinal.{0}) (n : ℕ) :
    semStepsShiftOmega.bracket a n = (assembleShiftOmega semStepsShiftOmega a n).1 := by
  change (atOrdinalShiftOmega a n).1 = _
  rw [atOrdinalShiftOmega]
  unfold assembleShiftOmega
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
        refine principalStepShiftOmega_local_s hdec.1 hdec.2.1 (hdec.2.2 ▸ hpre.choose_spec.1) n ?_
        intro b hb
        have hba : b < a := hb.trans_eq hval
        simp [restricted, hba, semStepsShiftOmega]
      · have hr_lt : a - ω ^ Ordinal.log ω a < a := Ordinal.sub_omega0_opow_log_lt hl.bot_lt.ne'
        simp [restricted, hr_lt, semStepsShiftOmega]
    · simp only [dite_eq_left ha, dite_eq_right hl]
  · simp only [dite_eq_right ha]

theorem shiftOmega_top (n : ℕ) : semStepsShiftOmega.bracket limitOrdinal n = collapse (weight * n) := by
  rw [unfold_shiftOmega]; simp [assembleShiftOmega]

theorem shiftOmega_sum (e r : Ordinal.{0}) (hl : IsSuccLimit r) (hp : ω ^ e + r < ω ^ e * ω)
    (hb : ω ^ e + r < limitOrdinal) (n : ℕ) :
    semStepsShiftOmega.bracket (ω ^ e + r) n = ω ^ e + semStepsShiftOmega.bracket r n := by
  rw [unfold_shiftOmega]
  have hlim : IsSuccLimit (ω ^ e + r) := isSuccLimit_add (ω ^ e) hl
  have hlog : Ordinal.log ω (ω ^ e + r) = e := by
    refine le_antisymm ?_ (le_log_of_opow_le one_lt_omega0 le_self_add)
    rw [← Order.lt_add_one_iff, ← opow_lt_opow_iff_right one_lt_omega0, opow_add_one]
    exact (Ordinal.opow_log_le_self ω hlim.bot_lt.ne').trans_lt hp
  simp only [assembleShiftOmega, dite_eq_left hb, dite_eq_left hlim, hlog, Ordinal.add_sub_cancel]
  split_ifs with hr
  · exact (hl.bot_lt.ne' hr).elim
  · rfl

theorem shiftOmega_principal (U : Multiple) (hu : U.valid) (g : Ordinal.{0}) (hg : g < big)
    (room : U.value + g < endpoint) (hlt : collapse (U.value + g) < limitOrdinal)
    (hl : IsSuccLimit (collapse (U.value + g))) (n : ℕ) :
    semStepsShiftOmega.bracket (collapse (U.value + g)) n =
      principalStepShiftOmega semStepsShiftOmega U g n := by
  let a := collapse (U.value + g)
  rw [unfold_shiftOmega]
  obtain ⟨e, he⟩ := (collapse_isLeast room.le).1.2.1
  have hlog : ω ^ Ordinal.log ω a = a := by
    dsimp only [a]; rw [he, log_opow one_lt_omega0]
  have hr0 : a - ω ^ Ordinal.log ω a = 0 := by rw [hlog, Ordinal.sub_self]
  simp only [a, assembleShiftOmega, dite_eq_left hlt, dite_eq_left hl, hr0, dite_true]
  let hpre := principal_preimage hlt ⟨Ordinal.log ω a, hlog.symm⟩
  let dec := decomp_multiple hpre.choose_spec.1
  have hsame_ξ : dec.choose.value + dec.choose_spec.choose = U.value + g := by
    rw [← dec.choose_spec.choose_spec.2.2]
    exact collapse_injective_on hpre.choose_spec.1.le room.le hpre.choose_spec.2
  obtain ⟨hU, hg_eq⟩ := multiple_unique dec.choose_spec.choose_spec.1 hu
    dec.choose_spec.choose_spec.2.1 hg hsame_ξ
  rw [hg_eq, hU]

/-! ## 2. Strict monotonicity, pointwise dominance over `semSteps`, and `(G3)` -/

/-- `semStepsShiftOmega` is strictly increasing at every limit `α ≤ Λ`. -/
theorem semStepsShiftOmega_strictMono {α : Ordinal.{0}} (hα : α ≤ limitOrdinal)
    (hl : IsSuccLimit α) : StrictMono (semStepsShiftOmega.bracket α) := by
  let Ex : Ordinal.{0} → Prop := fun a =>
    ∃ (V c g : Ordinal.{0}) (d : ℕ),
      (Multiple.digit V d c).valid ∧ g < big ∧ (Multiple.digit V d c).value + g < endpoint ∧
      collapse ((Multiple.digit V d c).value + g) = a ∧ a < limitOrdinal ∧ IsSuccLimit a ∧
      (∃ v, c = v + 1) ∧
      ((∃ v, g = v + 1) ∨ g = 0 ∨
        Fixed (Set.Iic endpoint) collapse ((Multiple.digit V d c).value + g)
          (Multiple.digit V d c).value g)
  refine strictMono_of_clauses semStepsShiftOmega Ex shiftOmega_top shiftOmega_sum ?_ ?_ hα hl
  · intro U hu g hg room hlt hlim hnotEx n
    rw [shiftOmega_principal U hu g hg room hlt hlim n]
    unfold principalStepShiftOmega principalStep
    cases U with
    | level q => split_ifs <;> cases q <;> rfl
    | digit V d c =>
      by_cases prc : ∃ v, c = v + 1
      · split_ifs with h1 h2 h3
        · exact (hnotEx ⟨V, c, g, d, hu, hg, room, rfl, hlt, hlim, prc, Or.inl h1⟩).elim
        · exact (hnotEx ⟨V, c, g, d, hu, hg, room, rfl, hlt, hlim, prc, Or.inr (Or.inl h2)⟩).elim
        · exact (hnotEx ⟨V, c, g, d, hu, hg, room, rfl, hlt, hlim, prc, Or.inr (Or.inr h3)⟩).elim
        · rfl
      · split_ifs <;> simp [Multiple.stepShiftOmega, Multiple.step, prc]
  · intro a ⟨V, c, g, d, hu, hg, room, heq_a, hlt, hlim, prc, hcase⟩
    subst heq_a
    have hstep_mono : ∀ z < big,
        StrictMono (fun n => (Multiple.digit V d c).stepShiftOmega semStepsShiftOmega g z n) := by
      intro z hz_big
      have hm := step_strictMono semSteps hu hg room (by simp) hz_big
        (fun c' hc' hcl' => sem_strictMono (hc'.trans hlt).le hcl')
      have heq : (fun n => (Multiple.digit V d c).stepShiftOmega semStepsShiftOmega g z n) =
          (fun n => (Multiple.digit V d c).step semSteps (Set.Iic endpoint) collapse collapse g z (n + 1)) := by
        funext n; simp [Multiple.stepShiftOmega, Multiple.step, prc]
      rw [heq]
      exact fun i j hij => hm (Nat.add_lt_add_right hij 1)
    have hfn : semStepsShiftOmega.bracket (collapse ((Multiple.digit V d c).value + g)) =
        fun n => principalStepShiftOmega semStepsShiftOmega (.digit V d c) g n :=
      funext fun n => shiftOmega_principal (.digit V d c) hu g hg room hlt hlim n
    rw [hfn]
    by_cases h1 : ∃ v, g = v + 1
    · simp only [principalStepShiftOmega, dite_eq_left h1]
      have hk := ((add_lt_add_iff_left _).2 ((lt_add_one h1.choose).trans_eq h1.choose_spec.symm)).trans room
      exact hstep_mono _ (collapse_countable _ hk.le)
    · by_cases h2 : g = 0
      · simp only [principalStepShiftOmega, dite_eq_right h1, ite_eq_left h2]
        exact hstep_mono 0 (Omega_pos goodOmega_omegaOne)
      · have h3 : Fixed (Set.Iic endpoint) collapse ((Multiple.digit V d c).value + g)
            (Multiple.digit V d c).value g := by
          rcases hcase with h | h | h
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact h
        simp only [principalStepShiftOmega, dite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        exact hstep_mono g hg

private theorem collapse_add_mono {U : Multiple} (hu : U.valid) {a₁ a₂ : Ordinal.{0}}
    (ha₁ : a₁ < big) (ha₂ : a₂ < big) (hroom₂ : U.value + a₂ < endpoint) (hlt : a₁ ≤ a₂) :
    collapse (U.value + a₁) ≤ collapse (U.value + a₂) := by
  rcases hlt.eq_or_lt with rfl | hlt'
  · exact le_rfl
  · have harg_lt : U.value + a₁ < U.value + a₂ := (add_lt_add_iff_left U.value).2 hlt'
    by_cases hU0 : U = .level 0
    · subst hU0
      simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add] at hroom₂ ⊢
      have h1 := (affordable_small ha₂).1 (small_spec ha₂).1.2.2.1
      exact ((collapse_lt_iff hlt' hroom₂.le).2 ((affordable_small ha₁).2 (hlt'.trans h1))).le
    · let b := collapse (U.value + a₂)
      have hb_eps : ω ^ b = b := high_candidate_epsilon
        ((multiple_ne_level_zero_ge_big hu hU0).trans le_self_add)
        (collapse_isLeast hroom₂.le).1
      have hb_aff := (collapse_isLeast hroom₂.le).1.2.2.1
      refine ((collapse_lt_iff harg_lt hroom₂.le).2
        ((affordable_epsilon (harg_lt.le.trans hroom₂.le) hb_eps).2 fun j => ?_)).le
      by_cases hj0 : j = 0
      · subst hj0
        rw [dig_add_small_zero (big_dvd_multiple hu) ha₁]
        have h0 := (hb_aff.2.2.2 0).1
        rw [dig_add_small_zero (big_dvd_multiple hu) ha₂] at h0
        exact hlt'.trans h0
      · rw [dig_add_small_pos (big_dvd_multiple hu) ha₁ (by omega),
          ← dig_add_small_pos (big_dvd_multiple hu) ha₂ (by omega)]
        exact (hb_aff.2.2.2 j).1

private theorem collapse_digit_mono {V c₁ c₂ z' : Ordinal.{0}} {d : ℕ}
    (hdvdV : big ^ (d + 2) ∣ V) (hc₁ : c₁ < big) (hc₂ : c₂ < big) (hz' : z' < big)
    (hroom₂ : V + big ^ (d + 1) * c₂ + z' < endpoint) (hlt : c₁ ≤ c₂) :
    collapse (V + big ^ (d + 1) * c₁ + z') ≤ collapse (V + big ^ (d + 1) * c₂ + z') := by
  rcases hlt.eq_or_lt with rfl | hlt'
  · exact le_rfl
  · have hc₂_pos : 0 < c₂ := bot_le.trans_lt hlt'
    have harg_lt : V + big ^ (d + 1) * c₁ + z' < V + big ^ (d + 1) * c₂ + z' := by
      have h1 : big ^ (d + 1) * c₁ + z' < big ^ (d + 1) * c₂ := by
        calc big ^ (d + 1) * c₁ + z'
            < big ^ (d + 1) * c₁ + big ^ (d + 1) :=
              (add_lt_add_iff_left _).2 (hz'.trans_le
                (by simpa using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos d)))
          _ = big ^ (d + 1) * (c₁ + 1) := by rw [mul_add, mul_one]
          _ ≤ big ^ (d + 1) * c₂ := mul_le_mul_right (Order.add_one_le_of_lt hlt') _
      rw [add_assoc V, add_assoc V]
      exact (add_lt_add_iff_left V).2 (h1.trans_le le_self_add)
    let b := collapse (V + big ^ (d + 1) * c₂ + z')
    have hb_eps : ω ^ b = b := high_candidate_epsilon
      ((multiple_ne_level_zero_ge_big (U := .digit V d c₂) ⟨hdvdV, hc₂_pos, hc₂⟩
        (by simp)).trans le_self_add)
      (collapse_isLeast hroom₂.le).1
    have hb_aff := (collapse_isLeast hroom₂.le).1.2.2.1
    have hdvd₁ : big ∣ V + big ^ (d + 1) * c₁ := big_dvd_digit_any c₁ hdvdV
    have hdvd₂ : big ∣ V + big ^ (d + 1) * c₂ := big_dvd_digit_any c₂ hdvdV
    refine ((collapse_lt_iff harg_lt hroom₂.le).2
      ((affordable_epsilon (harg_lt.le.trans hroom₂.le) hb_eps).2 fun j => ?_)).le
    by_cases hj0 : j = 0
    · subst hj0
      rw [dig_add_small_zero hdvd₁ hz', ← dig_add_small_zero hdvd₂ hz']
      exact (hb_aff.2.2.2 0).1
    · rw [dig_add_small_pos hdvd₁ hz' (by omega)]
      rcases lt_trichotomy j (d + 1) with hltj | rfl | hgtj
      · rw [(dig_add_pow_cases hdvdV hc₁ j).1 hltj]; exact eps_pos hb_eps
      · rw [(dig_add_pow_cases hdvdV hc₁ (d + 1)).2.1 rfl]
        have h0 := (hb_aff.2.2.2 (d + 1)).1
        rw [dig_add_small_pos hdvd₂ hz' (by omega),
          (dig_add_pow_cases hdvdV hc₂ (d + 1)).2.1 rfl] at h0
        exact hlt'.trans h0
      · rw [(dig_add_pow_cases hdvdV hc₁ j).2.2 hgtj]
        have h0 := (hb_aff.2.2.2 j).1
        rwa [dig_add_small_pos hdvd₂ hz' (by omega),
          (dig_add_pow_cases hdvdV hc₂ j).2.2 hgtj] at h0

/-- Pointwise dominance: every limit row of `semStepsShiftOmega` dominates `semSteps` entrywise. -/
theorem sem_le_shiftOmega {α : Ordinal.{0}} (hα : α ≤ limitOrdinal) (hl : IsSuccLimit α) (n : ℕ) :
    semSteps.bracket α n ≤ semStepsShiftOmega.bracket α n := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases hα.lt_or_eq with hlt | rfl
    · by_cases hr0 : α - ω ^ Ordinal.log ω α = 0
      · have hp_eq : ω ^ Ordinal.log ω α = α := by
          have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hl.bot_lt.ne')
          rwa [hr0, add_zero] at h
        obtain ⟨ξ, hξ_lt, hξ_eq⟩ := principal_preimage hlt ⟨Ordinal.log ω α, hp_eq.symm⟩
        obtain ⟨U, g, hu, hg, rfl⟩ := decomp_multiple hξ_lt
        rw [← hξ_eq] at hlt hl ⊢
        rw [sem_principal U hu g hg hξ_lt hlt hl n, shiftOmega_principal U hu g hg hξ_lt hlt hl n]
        have hrec : ∀ c < collapse (U.value + g), IsSuccLimit c →
            semSteps.bracket c n ≤ semStepsShiftOmega.bracket c n :=
          fun c hc hcl => ih c (hc.trans_eq hξ_eq) (hc.trans hlt).le hcl
        have hstep_le : ∀ z < big,
            U.step semSteps (Set.Iic endpoint) collapse collapse g z n ≤
              U.stepShiftOmega semStepsShiftOmega g z n := by
          intro z hz_big
          cases U with
          | level q => cases q <;> exact le_rfl
          | digit V d c =>
            obtain ⟨hdvdV, hc_pos, hc_big⟩ := hu
            have hV_lt : V < endpoint := (le_self_add : V ≤ V + big ^ (d + 1) * c).trans_lt
              ((le_self_add : _ ≤ _ + g).trans_lt hξ_lt)
            by_cases prc : ∃ v, c = v + 1
            · simp only [Multiple.step, Multiple.stepShiftOmega, dite_eq_left prc]
              have hm := step_strictMono semSteps (U := .digit V d c) ⟨hdvdV, hc_pos, hc_big⟩ hg hξ_lt (by simp) hz_big
                (fun c' hc' hcl' => sem_strictMono (hc'.trans hlt).le hcl')
              have hm' := hm (Nat.lt_succ_self n)
              simp only [Multiple.step, dite_eq_left prc] at hm'
              exact hm'.le
            · simp only [Multiple.step, Multiple.stepShiftOmega, dite_eq_right prc]
              have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hc_pos.ne' prc
              have hc_α : c < collapse ((Multiple.digit V d c).value + g) := by
                have hd1 := dig_add_small_pos (big_dvd_digit_any c hdvdV) hg (by omega : 1 ≤ d + 1)
                have hd2 := (dig_add_pow_cases hdvdV hc_big (d + 1)).2.1 rfl
                have h0 := ((collapse_isLeast hξ_lt.le).1.2.2.1.2.2.2 (d + 1)).1
                simp only [Multiple.value, hd1, hd2] at h0
                exact h0
              have hc₁ : semSteps.bracket c n < big := (semSteps.lt c hc_lim n).trans hc_big
              have hc₂ : semStepsShiftOmega.bracket c n < big :=
                (semStepsShiftOmega.lt c hc_lim n).trans hc_big
              let z' := if g = 0 ∧ Fixed (Set.Iic endpoint) collapse (V + big ^ (d + 1) * c) V c
                then c else z
              have hz'_big : z' < big := by dsimp only [z']; split_ifs <;> assumption
              have hroom₂ : V + big ^ (d + 1) * semStepsShiftOmega.bracket c n + z' < endpoint :=
                add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hc₂))
                  (hz'_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
              exact collapse_digit_mono hdvdV hc₁ hc₂ hz'_big hroom₂ (hrec c hc_α hc_lim)
        unfold principalStep principalStepShiftOmega
        by_cases pr : ∃ v, g = v + 1
        · simp only [dite_eq_left pr]
          have hk := ((add_lt_add_iff_left U.value).2
            ((lt_add_one pr.choose).trans_eq pr.choose_spec.symm)).trans hξ_lt
          exact hstep_le _ (collapse_countable _ hk.le)
        · by_cases hz0 : g = 0
          · simp only [dite_eq_right pr, ite_eq_left hz0]
            exact hstep_le 0 (Omega_pos goodOmega_omegaOne)
          · by_cases hfx : Fixed (Set.Iic endpoint) collapse (U.value + g) U.value g
            · simp only [dite_eq_right pr, ite_eq_right hz0, ite_eq_left hfx]
              exact hstep_le g hg
            · simp only [dite_eq_right pr, ite_eq_right hz0, ite_eq_right hfx]
              have hg_lim : IsSuccLimit g := limit_of_ne_zero_succ hz0 pr
              have hg_α : g < collapse (U.value + g) := by
                have h0 := ((collapse_isLeast hξ_lt.le).1.2.2.1.2.2.2 0).1
                rwa [dig_add_small_zero (big_dvd_multiple hu) hg] at h0
              have hg₁ : semSteps.bracket g n < big := (semSteps.lt g hg_lim n).trans hg
              have hg₂ : semStepsShiftOmega.bracket g n < big :=
                (semStepsShiftOmega.lt g hg_lim n).trans hg
              have hroom₂ : U.value + semStepsShiftOmega.bracket g n < endpoint :=
                ((add_lt_add_iff_left U.value).2 (semStepsShiftOmega.lt g hg_lim n)).trans hξ_lt
              exact collapse_add_mono hu hg₁ hg₂ hroom₂ (hrec g hg_α hg_lim)
      · set e := Ordinal.log ω α
        set r := α - ω ^ e
        have hα_eq : ω ^ e + r = α :=
          Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hl.bot_lt.ne')
        have hr_lim : IsSuccLimit r := by
          have hl' : IsSuccLimit (ω ^ e + r) := hα_eq.symm ▸ hl
          exact (isSuccLimit_add_iff.1 hl').resolve_right fun h => hr0 h.1
        have hp_lt : ω ^ e + r < ω ^ e * ω := by
          rw [hα_eq, ← opow_add_one]; exact lt_opow_succ_log_self one_lt_omega0 α
        have hr_lt : r < α := Ordinal.sub_omega0_opow_log_lt hl.bot_lt.ne'
        rw [← hα_eq, sem_sum e r hr_lim hp_lt (hα_eq.symm ▸ hlt) n,
          shiftOmega_sum e r hr_lim hp_lt (hα_eq.symm ▸ hlt) n]
        exact (add_le_add_iff_left (ω ^ e)).2 (ih r hr_lt (hr_lt.trans hlt).le hr_lim)
    · rw [sem_top, shiftOmega_top]

/-- Global strict regularity for `semStepsShiftOmega` (immediate from `semSteps` + dominance). -/
theorem shiftOmega_strict_regular {α β : Ordinal.{0}} {x : ℕ}
    (hα : α < limitOrdinal) (hl : IsSuccLimit α) (hβ : β < α) (hx : norm β ≤ x) :
    β < semStepsShiftOmega.bracket α x :=
  (sem_strict_regular hα hl hβ hx).trans_le (sem_le_shiftOmega hα.le hl x)

/-- `semStepsShiftOmega` is cofinal at every limit `α ≤ Λ`. -/
theorem semStepsShiftOmega_cofinal {α : Ordinal.{0}} (hα : α ≤ limitOrdinal) (hl : IsSuccLimit α)
    {β : Ordinal.{0}} (hβ : β < α) : ∃ n, β < semStepsShiftOmega.bracket α n := by
  obtain ⟨n, hn⟩ := sem_cofinal hα hl hβ
  exact ⟨n, hn.trans_le (sem_le_shiftOmega hα hl n)⟩

/-- `(G3)` (`HitNorm`) for `semStepsShiftOmega`. -/
theorem shiftOmega_hit_hardy : HitNorm semStepsShiftOmega := by
  intro α β x hα hlt hbudget
  suffices h : ∃ y > x, Hits semStepsShiftOmega α x β y by
    obtain ⟨y, hy, hgo⟩ := h
    exact ⟨y, hy, hgo.same_output⟩
  induction α using Ordinal.limitRecOn generalizing x with
  | zero => exact (not_lt_zero hlt).elim
  | add_one a ih =>
    rcases (Order.lt_succ_iff.1 (Order.succ_eq_add_one a ▸ hlt)).lt_or_eq with h | rfl
    · obtain ⟨y, hy, go⟩ := ih ((lt_add_one _).trans hα) h (hbudget.trans (Nat.le_succ _))
      exact ⟨y, by omega, .succ go⟩
    · exact ⟨x + 1, Nat.lt_succ_self x, .succ (Hits.refl ..)⟩
  | limit a hl ih =>
    have step := semStepsShiftOmega.lt a hl x
    obtain ⟨y, hy, go⟩ := ih _ step (step.trans hα)
      (shiftOmega_strict_regular hα hl hlt hbudget) hbudget
    exact ⟨y, hy, .limit hl go⟩

/-! ## 3. `(G4)` (`AddBlock`) and `(G5)` (`eps_mul_omega`) for `semStepsShiftOmega` -/

theorem shiftOmega_succ_power (e : Ordinal.{0}) (hp : ω ^ e * ω < limitOrdinal) (n : ℕ) :
    semStepsShiftOmega.bracket (ω ^ e * ω) n = ω ^ e * n := by
  have he_lt : ω ^ e < limitOrdinal :=
    (lt_mul_of_one_lt_right (opow_pos e omega0_pos) one_lt_omega0).trans hp
  obtain ⟨ξ, hξ_lt, hcξ⟩ := principal_preimage he_lt ⟨e, rfl⟩
  have hlim_pw : IsSuccLimit (ω ^ e * ω) :=
    isSuccLimit_mul_right (opow_pos e omega0_pos) isSuccLimit_omega0
  by_cases hsmall : ξ < big
  · have hξ1_big : ξ + 1 < big := add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) hsmall
    have hξ1_ep : (Multiple.level 0).value + (ξ + 1) < endpoint := by
      simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add]
      exact hξ1_big.trans_le (big_le_weight.trans (le_mul_left weight omega0_pos))
    have hcξ1 : collapse ((Multiple.level 0).value + (ξ + 1)) = ω ^ e * ω := by
      simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add]
      rw [collapse_succ_small hsmall, hcξ]
    have h := shiftOmega_principal (.level 0) trivial (ξ + 1) hξ1_big hξ1_ep
      (hcξ1 ▸ hp) (hcξ1 ▸ hlim_pw) n
    have hpr : ∃ v, ξ + 1 = v + 1 := ⟨ξ, rfl⟩
    have hch : hpr.choose = ξ :=
      Order.succ_injective ((Order.succ_eq_add_one hpr.choose).trans
        (hpr.choose_spec.symm.trans (Order.succ_eq_add_one ξ).symm))
    rw [hcξ1] at h
    simpa only [principalStepShiftOmega, dite_eq_left hpr, Multiple.stepShiftOmega, Multiple.value,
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
    have hfx : Fixed (Set.Iic endpoint) collapse ((Multiple.level 0).value + g)
        (Multiple.level 0).value g := by
      refine ⟨hg_lim, ?_, ξ, hξ_lt.le, ?_, hcξ⟩
      · simpa [Multiple.value] using (affordable_small (Omega_pos goodOmega_omegaOne)).2 hg_lim.bot_lt
      · simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add]
        exact hg_big.trans_le hsmall
    have h := shiftOmega_principal (.level 0) trivial g hg_big hg_ep
      (hcg ▸ hp) (hcg ▸ hlim_pw) n
    rw [hcg] at h
    simpa only [principalStepShiftOmega, dite_eq_right hnot_pr, ite_eq_right hg_ne0,
      ite_eq_left hfx, Multiple.stepShiftOmega, g] using h

private theorem shiftOmega_hits_power_prefix {e a b : Ordinal.{0}} {n m : ℕ}
    (hp : ω ^ e < limitOrdinal) (h : Hits semStepsShiftOmega a n b m)
    (ha : a < limitOrdinal) (small : a < ω ^ (e + 1)) :
    Hits semStepsShiftOmega (ω ^ e + a) n (ω ^ e + b) m := by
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
    rw [shiftOmega_sum e v hl hp_sum hb_sum i]
    exact ih ((semStepsShiftOmega.lt v hl i).trans ha)
      ((semStepsShiftOmega.lt v hl i).trans small)

private theorem shiftOmega_hits_multiple_prefix {e a b : Ordinal.{0}} {n m : ℕ}
    (he : ω ^ e < limitOrdinal) (h : Hits semStepsShiftOmega a n b m) (small : a ≤ ω ^ e) :
    ∀ (v : Ordinal.{0}), ω ^ e * v < limitOrdinal →
      Hits semStepsShiftOmega (ω ^ e * v + a) n (ω ^ e * v + b) m := by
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
      exact shiftOmega_hits_power_prefix (le_self_add.trans_lt cap') hq
        (eps_principal top_epsilon (le_add_self.trans_lt cap') below)
        (isPrincipal_add_omega0_opow _ hlt_mul ha')

private theorem shiftOmega_finishes (a : Ordinal.{0}) (n : ℕ) :
    Hits semStepsShiftOmega a n 0 (hardy semStepsShiftOmega a n) := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simpa using Hits.refl (s := semStepsShiftOmega) 0 n
  | add_one a ih => rw [hardy_succ]; exact .succ (ih _)
  | limit a hl ih => rw [hardy_limit _ hl]; exact .limit hl (ih _ (semStepsShiftOmega.lt _ hl _) _)

private theorem shiftOmega_hits_block {e a v : Ordinal.{0}} (he : ω ^ e < limitOrdinal)
    (cap : ω ^ e * v < limitOrdinal) (h : a ≤ ω ^ e) (n : ℕ) :
    Hits semStepsShiftOmega (ω ^ e * v + a) n (ω ^ e * v) (hardy semStepsShiftOmega a n) := by
  simpa only [add_zero] using shiftOmega_hits_multiple_prefix he (shiftOmega_finishes a n) h v cap

private theorem shiftOmega_copies_eval {e : Ordinal.{0}} (hp : ω ^ e * ω < limitOrdinal) (k x : ℕ) :
    hardy semStepsShiftOmega (ω ^ e * k) x = (hardy semStepsShiftOmega (ω ^ e))^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hl : ω ^ e * k < ω ^ e * ω :=
      (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 k)
    have pp : ω ^ e < ω ^ e * ω := by
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 one_lt_omega0
    rw [Nat.cast_succ, mul_add, mul_one,
      (shiftOmega_hits_block (pp.trans hp) (hl.trans hp) le_rfl x).same_output, ih,
      Function.iterate_succ_apply]

theorem shiftOmega_finite_power_eval (k : ℕ) :
    hardy semStepsShiftOmega (ω ^ (k : Ordinal.{0})) = fgh k := by
  induction k with
  | zero =>
    funext n
    simp only [Nat.cast_zero, opow_zero, fgh]
    simpa only [zero_add, hardy_zero] using hardy_succ semStepsShiftOmega 0 n
  | succ k ih =>
    have hp := finite_power_lt_top (k + 1)
    rw [Nat.cast_succ, opow_add_one] at hp ⊢
    funext n
    rw [hardy_limit _ (isSuccLimit_mul_right (opow_pos _ omega0_pos) isSuccLimit_omega0),
      shiftOmega_succ_power _ hp, shiftOmega_copies_eval hp, ih]
    rfl

/-- `(G4)` (`AddBlock`) for `semStepsShiftOmega`. -/
theorem shiftOmega_add_block : AddBlock semStepsShiftOmega := by
  intro d α h x
  have hb := (shiftOmega_hits_block (finite_power_lt_top d) h le_rfl x).same_output
  rwa [congrFun (shiftOmega_finite_power_eval d) x] at hb

/-- `(G5)` (`eps_mul_omega`) for `semStepsShiftOmega`. -/
theorem shiftOmega_eps_mul_omega {e : Ordinal.{0}} (he : ω ^ e = e) (hlt : e < limitOrdinal)
    (n : ℕ) : hardy semStepsShiftOmega (e * ω) n = (hardy semStepsShiftOmega e)^[n] n := by
  have hp : ω ^ e * ω < limitOrdinal := by
    rw [he]
    have hm := isPrincipal_mul_omega0_opow_opow limitOrdinal
    rw [top_epsilon, top_epsilon] at hm
    exact hm hlt omega_lt_top
  rw [hardy_limit _ (isSuccLimit_mul_right (eps_pos he) isSuccLimit_omega0)]
  have hs := shiftOmega_succ_power e hp n
  rw [he] at hs
  rw [hs]
  have hc := shiftOmega_copies_eval hp n n
  rwa [he] at hc

/-! ## 4. `(G2)` (`NormStep`) and `GoodFS semStepsShiftOmega` -/

private theorem shiftOmega_norm_collapse_le_of_digits {ζ : Ordinal.{0}} (hζ : ζ < endpoint)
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

private theorem shiftOmega_multiple_mod_add_lt_pow {U : Multiple} {g u : Ordinal.{0}} {k : ℕ}
    (hk1 : 1 ≤ k) (hg : g < big) (hu_big : u < big)
    (hmod : (U.value + g) % weight < big ^ k) :
    (U.value + u) % weight < big ^ k := by
  have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  have h1 := (add_div_mod_of_lt (x := U.value) weight_principal
    (W_ne_zero goodOmega_omegaOne) (hg.trans hbw)).2
  have h2 := (add_div_mod_of_lt (x := U.value) weight_principal
    (W_ne_zero goodOmega_omegaOne) (hu_big.trans hbw)).2
  have hU_lt : U.value % weight < big ^ k := le_self_add.trans_lt (h1 ▸ hmod)
  have hu_pow : u < big ^ k :=
    hu_big.trans_le (by simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne hk1)
  rw [h2]
  exact pow_principal goodOmega_omegaOne k hU_lt hu_pow

private theorem shiftOmega_norm_dig_collapse_le {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    (hcol : collapse ξ < limitOrdinal) (j : ℕ) :
    norm (dig big j ξ) ≤ norm (collapse ξ) := by
  have hk2 := norm_collapse_ge_two hξ hcol
  rcases norm_collapse_digit hξ hcol j with hlt | ⟨h1, _⟩
  · omega
  · rw [h1, norm_one]; omega

private theorem norm_multiple_stepShiftOmega_le {U : Multiple} (hu : U.valid) {g z : Ordinal.{0}}
    (hg : g < big) (hξ : U.value + g < endpoint) (hcol : collapse (U.value + g) < limitOrdinal)
    (hz_big : z < big)
    (hz_norm : norm z ≤ norm (collapse (U.value + g)) + 1)
    (hc_rec : ∀ c < collapse (U.value + g), IsSuccLimit c → norm c < norm (collapse (U.value + g)) →
      ∀ x, norm (semStepsShiftOmega.bracket c x) ≤ stepNorm (norm c) x)
    (x : ℕ) :
    norm (U.stepShiftOmega semStepsShiftOmega g z x) ≤
      stepNorm (norm (collapse (U.value + g))) x := by
  set k := norm (collapse (U.value + g))
  have hk2 : 2 ≤ k := norm_collapse_ge_two hξ hcol
  have hmod_ξ : (U.value + g) % weight < big ^ k := norm_collapse_degree hξ hcol
  have hU_lt : U.value < endpoint := (le_self_add : U.value ≤ U.value + g).trans_lt hξ
  cases U with
  | level q =>
    cases q with
    | zero =>
      simp only [Multiple.stepShiftOmega]
      have hmul := norm_mul_nat_le z x
      have hroom : x * (k + 1) + 1 ≤ stepNorm k x := by dsimp only [stepNorm]; nlinarith
      exact hmul.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left x hz_norm) 1).trans hroom)
    | succ q =>
      simp only [Multiple.stepShiftOmega]
      let ζ := weight * (q : Ordinal.{0}) + big ^ x + z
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
      have hcol' : norm (collapse ζ) ≤ M + 1 := by
        refine shiftOmega_norm_collapse_le_of_digits hζ_ep (by dsimp [M]; omega) hm_mod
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
              rw [h0_eq, norm_zero]; dsimp [M]; omega
      have hroom : M + 1 ≤ stepNorm k x := by dsimp only [M, stepNorm]; nlinarith
      exact hcol'.trans hroom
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
        rw [hξ_eq, dig_W_mul_add]; exact dig_eq_zero_of_lt goodOmega_omegaOne hr'_lt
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
      exact shiftOmega_norm_dig_collapse_le hξ hcol j
    by_cases pr : ∃ v, c = v + 1
    · simp only [Multiple.stepShiftOmega, dite_eq_left pr]
      let v := pr.choose
      have hv_eq : c = v + 1 := pr.choose_spec
      have hv_big : v < big := (lt_add_one v).trans (hv_eq ▸ hc_big)
      have hv_norm : norm v ≤ k := by
        have hlt_v : norm v < norm c := hv_eq ▸ norm_lt_succ v
        have hc_norm : norm c ≤ k := hd_c ▸ shiftOmega_norm_dig_collapse_le hξ hcol (d + 1)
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
            refine shiftOmega_norm_collapse_le_of_digits hζ_ep (by omega) hζ_mod (by omega) fun j _ => ?_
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
      have hlast := (hiter (x + 1)).2
      have hroom : k + (x + 1) + 1 ≤ stepNorm k x := by dsimp only [stepNorm]; nlinarith
      exact hlast.trans hroom
    · simp only [Multiple.stepShiftOmega, dite_eq_right pr]
      have hc_lim : IsSuccLimit c := limit_of_ne_zero_succ hc_pos.ne' pr
      have hc_α : c < collapse ((Multiple.digit V d c).value + g) := by
        have h0 := ((collapse_isLeast hξ.le).1.2.2.1.2.2.2 (d + 1)).1
        rwa [hd_c] at h0
      have hc_norm_lt : norm c < k := by
        rcases norm_collapse_digit hξ hcol (d + 1) with hlt | ⟨h1, _⟩
        · rwa [hd_c] at hlt
        · rw [hd_c] at h1; exact (not_isSuccLimit_one (h1 ▸ hc_lim)).elim
      have hsc_norm : norm (semStepsShiftOmega.bracket c x) ≤ stepNorm (k - 1) x :=
        (hc_rec c hc_α hc_lim hc_norm_lt x).trans (stepNorm_mono (by omega) le_rfl)
      have hsc_big : semStepsShiftOmega.bracket c x < big :=
        (semStepsShiftOmega.lt c hc_lim x).trans hc_big
      suffices hmain : ∀ z', z' < big → norm z' ≤ k + 1 →
          norm (collapse (V + big ^ (d + 1) * semStepsShiftOmega.bracket c x + z')) ≤ stepNorm k x by
        split_ifs
        · exact hmain c hc_big (by omega)
        · exact hmain z hz_big hz_norm
      intro z' hz'_big hz'_norm
      let ζ := V + big ^ (d + 1) * semStepsShiftOmega.bracket c x + z'
      have hζ_ep : ζ < endpoint :=
        add_lt_endpoint (add_lt_endpoint hV_lt (power_digit_lt_weight (d + 1) hsc_big))
          (hz'_big.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
      have hζ_mod : ζ % weight < big ^ k := by
        have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
        have h1 := (add_div_mod_of_lt (x := V) weight_principal (W_ne_zero goodOmega_omegaOne)
          (power_digit_lt_weight (d + 1) hsc_big)).2
        have h2 := (add_div_mod_of_lt (x := V + big ^ (d + 1) * semStepsShiftOmega.bracket c x)
          weight_principal (W_ne_zero goodOmega_omegaOne) (hz'_big.trans hbw)).2
        dsimp only [ζ]
        rw [h2, h1]
        have hp1 : big ^ (d + 1) * semStepsShiftOmega.bracket c x < big ^ k :=
          (digit_lt_pow d hsc_big).trans_le (pow_le_pow' goodOmega_omegaOne hd1_lt_k)
        have hp2 : z' < big ^ k :=
          hz'_big.trans_le (by simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (by omega : 1 ≤ k))
        exact pow_principal goodOmega_omegaOne k
          (pow_principal goodOmega_omegaOne k hV_mod hp1) hp2
      have hdvd_km : big ∣ V + big ^ (d + 1) * semStepsShiftOmega.bracket c x :=
        big_dvd_digit_any (semStepsShiftOmega.bracket c x) hdvdV
      let M := max (k + 1) (stepNorm (k - 1) x)
      have hcol' : norm (collapse ζ) ≤ M + 1 := by
        refine shiftOmega_norm_collapse_le_of_digits hζ_ep (by dsimp [M]; omega) hζ_mod
          (by dsimp [M]; omega) fun j _ => ?_
        dsimp only [ζ]
        by_cases hj0 : j = 0
        · subst hj0; rw [dig_add_small_zero hdvd_km hz'_big]; dsimp [M]; omega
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
      exact hcol'.trans hroom

/-- `(G2)` (`NormStep`) for `semStepsShiftOmega`. -/
theorem norm_shiftOmega_bracket_le : NormStep semStepsShiftOmega := by
  intro α hα hl x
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
      rw [shiftOmega_principal U hu g hg hξ₀_lt hα hl x]
      set k := norm (collapse (U.value + g))
      have hk2 : 2 ≤ k := norm_collapse_ge_two hξ₀_lt hα
      have hmod_ξ : (U.value + g) % weight < big ^ k := norm_collapse_degree hξ₀_lt hα
      have hrec : ∀ c < collapse (U.value + g), IsSuccLimit c → norm c < k →
          ∀ m, norm (semStepsShiftOmega.bracket c m) ≤ stepNorm (norm c) m :=
        fun c hc hcl _ m => ih c (hc.trans_eq hξ₀_eq) (hc.trans hα) hcl m
      have hd0 : dig big 0 (U.value + g) = g := dig_add_small_zero (big_dvd_multiple hu) hg
      by_cases pr : ∃ v, g = v + 1
      · simp only [principalStepShiftOmega, dite_eq_left pr]
        let v := pr.choose
        have hv_eq : g = v + 1 := pr.choose_spec
        have hv_big : v < big := (lt_add_one v).trans (hv_eq ▸ hg)
        have harg_v : U.value + v < endpoint :=
          ((add_lt_add_iff_left U.value).2 (hv_eq ▸ lt_add_one v)).trans hξ₀_lt
        have hv_norm : norm v ≤ k := by
          have hlt_v : norm v < norm g := hv_eq ▸ norm_lt_succ v
          have hg_norm : norm g ≤ k := hd0 ▸ shiftOmega_norm_dig_collapse_le hξ₀_lt hα 0
          omega
        have hz_norm : norm (collapse (U.value + v)) ≤ k + 1 := by
          refine shiftOmega_norm_collapse_le_of_digits harg_v (by omega)
            (shiftOmega_multiple_mod_add_lt_pow (by omega) hg hv_big hmod_ξ) (by omega) fun j _ => ?_
          by_cases hj0 : j = 0
          · subst hj0; rw [dig_add_small_zero (big_dvd_multiple hu) hv_big]; exact hv_norm
          · rw [dig_add_small_pos (big_dvd_multiple hu) hv_big (by omega),
              ← dig_add_small_pos (big_dvd_multiple hu) hg (by omega)]
            exact shiftOmega_norm_dig_collapse_le hξ₀_lt hα j
        exact norm_multiple_stepShiftOmega_le hu hg hξ₀_lt hα (collapse_countable _ harg_v.le)
          hz_norm hrec x
      · by_cases hz0 : g = 0
        · simp only [principalStepShiftOmega, dite_eq_right pr, ite_eq_left hz0]
          exact norm_multiple_stepShiftOmega_le hu hg hξ₀_lt hα (Omega_pos goodOmega_omegaOne)
            (by rw [norm_zero]; omega) hrec x
        · by_cases hfx : Fixed (Set.Iic endpoint) collapse (U.value + g) U.value g
          · simp only [principalStepShiftOmega, dite_eq_right pr, ite_eq_right hz0, ite_eq_left hfx]
            have hg_norm : norm g ≤ k + 1 :=
              (hd0 ▸ shiftOmega_norm_dig_collapse_le hξ₀_lt hα 0).trans (Nat.le_succ k)
            exact norm_multiple_stepShiftOmega_le hu hg hξ₀_lt hα hg hg_norm hrec x
          · simp only [principalStepShiftOmega, dite_eq_right pr, ite_eq_right hz0, ite_eq_right hfx]
            have hg_lim : IsSuccLimit g := limit_of_ne_zero_succ hz0 pr
            have hg_α : g < collapse (U.value + g) := by
              have h0 := ((collapse_isLeast hξ₀_lt.le).1.2.2.1.2.2.2 0).1
              rwa [hd0] at h0
            have hg_norm_lt : norm g < k := by
              rcases norm_collapse_digit hξ₀_lt hα 0 with hlt | ⟨h1, _⟩
              · rwa [hd0] at hlt
              · rw [hd0] at h1; exact (not_isSuccLimit_one (h1 ▸ hg_lim)).elim
            have hsg_norm : norm (semStepsShiftOmega.bracket g x) ≤ stepNorm (k - 1) x :=
              (hrec g hg_α hg_lim hg_norm_lt x).trans (stepNorm_mono (by omega) le_rfl)
            have hsg_big : semStepsShiftOmega.bracket g x < big :=
              (semStepsShiftOmega.lt g hg_lim x).trans hg
            have harg_sg : U.value + semStepsShiftOmega.bracket g x < endpoint :=
              ((add_lt_add_iff_left U.value).2 (semStepsShiftOmega.lt g hg_lim x)).trans hξ₀_lt
            let M := max k (stepNorm (k - 1) x)
            have hcol' : norm (collapse (U.value + semStepsShiftOmega.bracket g x)) ≤ M + 1 := by
              refine shiftOmega_norm_collapse_le_of_digits harg_sg (by dsimp [M]; omega)
                (shiftOmega_multiple_mod_add_lt_pow (by omega) hg hsg_big hmod_ξ)
                (by dsimp [M]; omega) fun j _ => ?_
              by_cases hj0 : j = 0
              · subst hj0
                rw [dig_add_small_zero (big_dvd_multiple hu) hsg_big]; dsimp [M]; omega
              · rw [dig_add_small_pos (big_dvd_multiple hu) hsg_big (by omega),
                  ← dig_add_small_pos (big_dvd_multiple hu) hg (by omega)]
                have := shiftOmega_norm_dig_collapse_le hξ₀_lt hα j; dsimp [M]; omega
            have hroom : M + 1 ≤ stepNorm k x := by
              dsimp only [M, stepNorm]
              have hsub : (x + 2) * (k - 1) + x + 4 + 1 ≤ (x + 2) * k + x + 4 := by
                obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                rw [hk']; simp only [Nat.add_sub_cancel]; nlinarith
              have hlin : k + 1 ≤ (x + 2) * k + x + 4 := by nlinarith
              omega
            exact hcol'.trans hroom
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
      have hsum_step : semStepsShiftOmega.bracket α x =
          ω ^ d + semStepsShiftOmega.bracket r x := by
        rw [← hα_eq]
        exact shiftOmega_sum d r hr_lim hp (hα_eq.symm ▸ hα) x
      rw [hsum_step]
      have hih_r : norm (semStepsShiftOmega.bracket r x) ≤ stepNorm (norm r) x :=
        ih r hr_lt_α (hr_lt_α.trans hα) hr_lim x
      have hadd := norm_add_le (ω ^ d) (semStepsShiftOmega.bracket r x)
      rw [hα_norm]; dsimp only [stepNorm] at hih_r ⊢; nlinarith

/-- The 1-step `τ = Ω`-shifted system `semStepsShiftOmega` satisfies all five axioms of `GoodFS`. -/
theorem semStepsShiftOmega_goodFS : GoodFS semStepsShiftOmega where
  top := shiftOmega_top
  norm_step := norm_shiftOmega_bracket_le
  hit_norm := shiftOmega_hit_hardy
  add_block := shiftOmega_add_block
  eps_mul_omega := shiftOmega_eps_mul_omega

/-! ## 5. Concrete evaluations, separation from `semSteps`, and index-1/index-2 comparisons -/

theorem shiftOmega_level (q n : ℕ) :
    semStepsShiftOmega.bracket (collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))) n =
      collapse (weight * q + big ^ n) := by
  have hlt : collapse (weight * ((q + 1 : ℕ) : Ordinal.{0})) < limitOrdinal :=
    collapse_level_lt_top (q + 1)
  have hlim : IsSuccLimit (collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))) :=
    eps_limit (collapse_level_eps q)
  have hroom : (Multiple.level (q + 1)).value + 0 < endpoint := by
    simp only [Multiple.value, add_zero]
    exact (mul_lt_mul_iff_right₀ (opow_pos _ (Omega_pos goodOmega_omegaOne))).2
      (natCast_lt_omega0 (q + 1))
  have h := shiftOmega_principal (.level (q + 1)) trivial 0 (Omega_pos goodOmega_omegaOne) hroom
    (by simpa [Multiple.value] using hlt) (by simpa [Multiple.value] using hlim) n
  have hnot : ¬ ∃ v : Ordinal.{0}, (0 : Ordinal.{0}) = v + 1 :=
    fun ⟨v, e⟩ => (bot_le.trans_lt (lt_add_one v)).ne e
  simpa only [Multiple.value, add_zero, principalStepShiftOmega, dite_eq_right hnot, ite_true,
    Multiple.stepShiftOmega] using h

theorem shiftOmega_monomial (q d n : ℕ) :
    semStepsShiftOmega.bracket (collapse (weight * q + big ^ (d + 1))) n =
      (fun u => collapse (weight * q + big ^ d * u))^[n + 1] 0 := by
  let U : Multiple := .digit (weight * q) d 1
  have hu : U.valid := ⟨dvd_mul_of_dvd_left (pow_dvd_weight (d + 2)) _,
    zero_lt_one, one_lt_Omega goodOmega_omegaOne⟩
  have hval : U.value + 0 = weight * q + big ^ (d + 1) := by simp [U, Multiple.value]
  have hroom : U.value + 0 < endpoint :=
    hval ▸ W_mul_add_lt_omega (pow_lt_W goodOmega_omegaOne (d + 1))
  have hlt : collapse (U.value + 0) < limitOrdinal := hval ▸ monomial_lt_top q d
  have hlim : IsSuccLimit (collapse (U.value + 0)) := hval ▸ eps_limit (monomial_eps q d)
  have h := shiftOmega_principal U hu 0 (Omega_pos goodOmega_omegaOne) hroom hlt hlim n
  have hnot0 : ¬ ∃ v : Ordinal.{0}, (0 : Ordinal.{0}) = v + 1 :=
    fun ⟨v, e⟩ => (bot_le.trans_lt (lt_add_one v)).ne e
  have hc1 : ∃ v : Ordinal.{0}, (1 : Ordinal.{0}) = v + 1 := ⟨0, by simp⟩
  have hc1_choose : hc1.choose = 0 := by
    have := hc1.choose_spec
    simpa using Order.succ_injective (by simpa [Order.succ_eq_add_one] using this.symm)
  rw [hval] at h
  simpa only [U, principalStepShiftOmega, dite_eq_right hnot0, ite_true, Multiple.stepShiftOmega,
    dite_eq_left hc1, hc1_choose, mul_zero, add_zero] using h

private theorem monomial_lt_collapse_mul_level_succ (q' d : ℕ) :
    collapse (weight * ((q' + 1 : ℕ) : Ordinal.{0}) + big ^ (d + 1)) <
      collapse (weight * ((q' + 1 : ℕ) : Ordinal.{0}) +
        big ^ (d + 1) * collapse (weight * ((q' + 1 : ℕ) : Ordinal.{0}))) := by
  have hq_lt : weight * ((q' + 1 : ℕ) : Ordinal.{0}) < endpoint :=
    mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos ω (Omega_pos goodOmega_omegaOne))
  have hθ_big : collapse (weight * ((q' + 1 : ℕ) : Ordinal.{0})) < big :=
    collapse_countable _ hq_lt.le
  have h1_lt : (1 : Ordinal.{0}) < collapse (weight * ((q' + 1 : ℕ) : Ordinal.{0})) :=
    eps_one_lt (collapse_level_eps q')
  have harg_hi : weight * ((q' + 1 : ℕ) : Ordinal.{0}) +
      big ^ (d + 1) * collapse (weight * ((q' + 1 : ℕ) : Ordinal.{0})) < endpoint :=
    W_mul_add_lt_omega (power_digit_lt_weight (d + 1) hθ_big)
  have harg_lt : weight * ((q' + 1 : ℕ) : Ordinal.{0}) + big ^ (d + 1) <
      weight * ((q' + 1 : ℕ) : Ordinal.{0}) +
        big ^ (d + 1) * collapse (weight * ((q' + 1 : ℕ) : Ordinal.{0})) := by
    refine (add_lt_add_iff_left _).2 ?_
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ (pow_pos' goodOmega_omegaOne (d + 1))).2 h1_lt
  have heps : ω ^ collapse (weight * ((q' + 1 : ℕ) : Ordinal.{0}) +
        big ^ (d + 1) * collapse (weight * ((q' + 1 : ℕ) : Ordinal.{0}))) =
      collapse (weight * ((q' + 1 : ℕ) : Ordinal.{0}) +
        big ^ (d + 1) * collapse (weight * ((q' + 1 : ℕ) : Ordinal.{0}))) :=
    high_candidate_epsilon
      ((big_le_weight_mul_succ q').trans le_self_add)
      (collapse_isLeast harg_hi.le).1
  refine (collapse_lt_iff harg_lt harg_hi.le).2
    ((affordable_epsilon (harg_lt.le.trans harg_hi.le) heps).2 fun j => ?_)
  rw [dig_W_mul_add]
  by_cases hjd : j = d + 1
  · subst hjd
    have hd1 : dig big (d + 1) (big ^ (d + 1)) = 1 := by
      simpa using dig_top goodOmega_omegaOne (k := d + 1) (one_lt_Omega goodOmega_omegaOne)
        (pow_pos' goodOmega_omegaOne (d + 1))
    rw [hd1]; exact eps_one_lt heps
  · rcases lt_or_gt_of_ne hjd with hlt' | hgt'
    · rw [dig_dvd_zero (dvd_refl _) hlt']; exact eps_pos heps
    · rw [dig_eq_zero_of_lt goodOmega_omegaOne (pow_lt_pow' goodOmega_omegaOne hgt')]
      exact eps_pos heps

private theorem monomial_le_collapse_mul_level (q d : ℕ) :
    collapse (weight * q + big ^ (d + 1)) ≤
      collapse (weight * q + big ^ (d + 1) * collapse (weight * q)) := by
  cases q with
  | zero => simp [collapse_zero]
  | succ q' => exact (monomial_lt_collapse_mul_level_succ q' d).le

/-- In `semSteps`, the Proposition 2.13 overshoot at index `1` already reverses at index `2`:
for `α = Θ_{q+1}`, `x = i + 1`, and `γ = α{i+2}`, we have
`γ{2} = ϑ(Ω^ω q + Ω^{i+1} Θ_q) ≥ α{x}`, with exact equality at `q = 0` and strict inequality
for `q ≥ 1`. -/
theorem sem_second_step_ge (q i : ℕ) :
    let p := collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))
    let u := semSteps.bracket p (i + 1)
    let v := semSteps.bracket p (i + 2)
    semSteps.bracket v 2 = collapse (weight * q + big ^ (i + 1) * collapse (weight * q)) ∧
      u ≤ semSteps.bracket v 2 ∧
      (q = 0 → u = semSteps.bracket v 2) ∧
      (1 ≤ q → u < semSteps.bracket v 2) := by
  dsimp only
  have hv : semSteps.bracket (semSteps.bracket (collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))) (i + 2)) 2 =
      collapse (weight * q + big ^ (i + 1) * collapse (weight * q)) := by
    rw [sem_level q (i + 2), sem_monomial q (i + 1) 2]
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, mul_zero, add_zero]
  refine ⟨hv, ?_, ?_, ?_⟩
  · rw [sem_level q (i + 1), hv]; exact monomial_le_collapse_mul_level q i
  · rintro rfl
    rw [sem_level 0 (i + 1), hv]
    simp [collapse_zero]
  · intro hq
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [sem_level (q' + 1) (i + 1), hv]
    exact monomial_lt_collapse_mul_level_succ q' i

/-- In `semStepsShiftOmega`, the index-1 Bachmann inequality holds at every finite level
counterexample of Proposition 2.13: `α{i+1} ≤ γ{1} = ϑ(Ω^ω q + Ω^{i+1} Θ_q)`. -/
theorem shiftOmega_no_first_overshoot (q i : ℕ) :
    let p := collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))
    let u := semStepsShiftOmega.bracket p (i + 1)
    let v := semStepsShiftOmega.bracket p (i + 2)
    semStepsShiftOmega.bracket v 1 =
        collapse (weight * q + big ^ (i + 1) * collapse (weight * q)) ∧
      u ≤ semStepsShiftOmega.bracket v 1 := by
  dsimp only
  have hv : semStepsShiftOmega.bracket
        (semStepsShiftOmega.bracket (collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))) (i + 2)) 1 =
      collapse (weight * q + big ^ (i + 1) * collapse (weight * q)) := by
    rw [shiftOmega_level q (i + 2), shiftOmega_monomial q (i + 1) 1]
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, mul_zero, add_zero]
  refine ⟨hv, ?_⟩
  rw [shiftOmega_level q (i + 1), hv]
  exact monomial_le_collapse_mul_level q i

private theorem collapse_omega_eq : collapse (ω : Ordinal.{0}) = ω ^ (ω : Ordinal.{0}) := by
  have hωp : (ω : Ordinal.{0}) < ω ^ (ω : Ordinal.{0}) := by
    simpa only [opow_one] using
      (isNormal_opow (a := (ω : Ordinal.{0})) one_lt_omega0).strictMono one_lt_omega0
  refine le_antisymm ((small_spec omega0_lt_omegaOne).2 ?_) (small_bounds omega0_lt_omegaOne).1
  refine ⟨pres_opow _ omega0_lt_omegaOne, ⟨_, rfl⟩, (affordable_small omega0_lt_omegaOne).2 hωp,
    fun z hz _ => ?_⟩
  obtain ⟨m, rfl⟩ := lt_omega0.1 hz
  rw [collapse_nat m]
  exact (isNormal_opow one_lt_omega0).strictMono hz

theorem shiftOmega_theta_Omega_zero : semStepsShiftOmega.bracket (collapse big) 0 = 1 := by
  have h := shiftOmega_monomial 0 0 0
  simpa [Function.iterate_succ_apply', collapse_zero] using h

theorem shiftOmega_theta_Omega_one : semStepsShiftOmega.bracket (collapse big) 1 = ω := by
  have h := shiftOmega_monomial 0 0 1
  have h1 : collapse (1 : Ordinal.{0}) = ω := by simpa using collapse_nat 1
  simpa [Function.iterate_succ_apply', collapse_zero, h1] using h

theorem sem_theta_Omega_one : semSteps.bracket (collapse big) 1 = 1 := by
  have h := sem_monomial 0 0 1
  simpa [Function.iterate_succ_apply', collapse_zero] using h

theorem hardy_sem_theta_Omega_two : hardy semSteps (collapse big) 2 = 4 := by
  have hlim : IsSuccLimit (collapse big) := by
    simpa using eps_limit (monomial_eps 0 0)
  rw [hardy_limit _ hlim]
  have hb : semSteps.bracket (collapse big) 2 = ω := by
    have h := sem_monomial 0 0 2
    have h1 : collapse (1 : Ordinal.{0}) = ω := by simpa using collapse_nat 1
    simpa [Function.iterate_succ_apply', collapse_zero, h1] using h
  rw [hb]
  simpa [fgh_one] using congrFun (finite_power_eval 1) 2

theorem hardy_shiftOmega_theta_Omega_two : hardy semStepsShiftOmega (collapse big) 2 = 8 := by
  have hlim : IsSuccLimit (collapse big) := by
    simpa using eps_limit (monomial_eps 0 0)
  rw [hardy_limit _ hlim]
  have hb : semStepsShiftOmega.bracket (collapse big) 2 = ω ^ (ω : Ordinal.{0}) := by
    have h := shiftOmega_monomial 0 0 2
    have h1 : collapse (1 : Ordinal.{0}) = ω := by simpa using collapse_nat 1
    simpa [Function.iterate_succ_apply', collapse_zero, h1, collapse_omega_eq] using h
  rw [hb]
  have hlim2 : IsSuccLimit ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) :=
    isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0
  rw [hardy_limit _ hlim2]
  have hstep2 : semStepsShiftOmega.bracket ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) 2 =
      ω ^ (2 : Ordinal.{0}) := by
    have htop := eps_opow_lt top_epsilon omega_lt_top
    have hroom : (Multiple.level 0).value + (ω : Ordinal.{0}) < endpoint := by
      simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add]
      exact omega0_lt_omegaOne.trans_le (big_le_weight.trans (le_mul_left weight omega0_pos))
    have hh := shiftOmega_principal (.level 0) trivial (ω : Ordinal.{0}) omega0_lt_omegaOne hroom
      (by simpa [Multiple.value, collapse_omega_eq] using htop)
      (by simpa [Multiple.value, collapse_omega_eq] using hlim2) 2
    have hnot : ¬ ∃ v : Ordinal.{0}, (ω : Ordinal.{0}) = v + 1 :=
      fun ⟨v, he⟩ => isSuccLimit_omega0.succ_ne v (by rw [Order.succ_eq_add_one]; exact he.symm)
    have hnotfx : ¬ Fixed (Set.Iic endpoint) collapse (ω : Ordinal.{0}) 0 (ω : Ordinal.{0}) := by
      rintro ⟨-, -, γ, hγ, hlt, hcγ⟩
      have h1_lt : (1 : Ordinal.{0}) < γ := by
        simpa only [Nat.cast_one] using (natCast_lt_omega0 1).trans hlt
      have h1_eq : collapse (1 : Ordinal.{0}) = ω := by simpa using collapse_nat 1
      have h1_ep : (1 : Ordinal.{0}) ≤ endpoint := by
        have h : ((1 : ℕ) : Ordinal.{0}) ≤ endpoint :=
          (natCast_lt_omega0 1).le.trans (omega0_lt_omegaOne.le.trans
            (big_le_weight.trans (le_mul_left weight omega0_pos)))
        simpa only [Nat.cast_one] using h
      exact h1_lt.ne (collapse_injective_on h1_ep hγ (h1_eq.trans hcγ.symm))
    have hω2 : semStepsShiftOmega.bracket (ω : Ordinal.{0}) 2 = 2 := by
      have hp : ω ^ (0 : Ordinal.{0}) * ω < limitOrdinal := by
        simpa using omega_lt_top
      simpa using shiftOmega_succ_power 0 hp 2
    simp only [Multiple.value, Nat.cast_zero, mul_zero, zero_add, collapse_omega_eq,
      principalStepShiftOmega, dite_eq_right hnot, ite_eq_right omega0_ne_zero,
      ite_eq_right hnotfx, hω2] at hh
    have h2 : collapse (2 : Ordinal.{0}) = ω ^ (2 : Ordinal.{0}) := by
      simpa using collapse_nat 2
    exact hh.trans h2
  rw [hstep2]
  simpa [fgh_two] using congrFun (shiftOmega_finite_power_eval 2) 2

theorem semStepsShiftOmega_ne_semSteps : semStepsShiftOmega ≠ semSteps := by
  intro h
  have h1 := hardy_sem_theta_Omega_two
  have h2 := hardy_shiftOmega_theta_Omega_two
  rw [h] at h2
  omega

end
end TreeLean.Semantic
