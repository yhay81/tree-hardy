import TreeLean.Semantic.Norm

/-!
# Proposition 2.13 and the realization statement after Convention 2.12, on `Ordinal.{0}`

* `sem_first_overshoot`: failure of the index-1 Bachmann inequality `α{x} ≤ γ{1}` at every finite
  level `Θ_{q+1}` (`γ = Θ_{q+1}{i+2}`, `γ{1} = Θ_q < Θ_{q+1}{i+1}`).
* `sem_endpoint_zero` and `sem_endpoint_one`: `H_Λ(0) = 1` and `H_Λ(1) = 2`.
* `realizes_profile`: without Convention 2.12 (i.e., omitting (H4e) at the diagonal ordinals
  `ϑ(Ω^ω · q + Ω^{q+1})`), every `h : ℕ → ℕ` with `h 0 = 1` and `h n ≥ 2n` (`n > 0`) is realized
  as `H_Λ` by a strictly increasing cofinal system satisfying all remaining clauses.
-/

namespace TreeLean.Semantic
open Ordinal Order TreeLean.Theta TreeLean.FDW
noncomputable section
open Classical

/-! ## 1. Finite-level evaluations and Proposition 2.13 -/

theorem sem_level (q n : ℕ) :
    semSteps.bracket (collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))) n =
      collapse (weight * q + big ^ n) := by
  have hlt : collapse (weight * ((q + 1 : ℕ) : Ordinal.{0})) < limitOrdinal :=
    collapse_level_lt_top (q + 1)
  have hlim : IsSuccLimit (collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))) :=
    eps_limit (collapse_level_eps q)
  have hroom : (Multiple.level (q + 1)).value + 0 < endpoint := by
    simp only [Multiple.value, add_zero]
    exact (mul_lt_mul_iff_right₀ (opow_pos _ (Omega_pos goodOmega_omegaOne))).2
      (natCast_lt_omega0 (q + 1))
  have h := sem_principal (.level (q + 1)) trivial 0 (Omega_pos goodOmega_omegaOne) hroom
    (by simpa [Multiple.value] using hlt) (by simpa [Multiple.value] using hlim) n
  have hnot : ¬ ∃ v : Ordinal.{0}, (0 : Ordinal.{0}) = v + 1 :=
    fun ⟨v, e⟩ => (bot_le.trans_lt (lt_add_one v)).ne e
  simpa only [Multiple.value, add_zero, principalStep, dite_eq_right hnot, ite_true,
    Multiple.step] using h

theorem monomial_lt_top (q d : ℕ) :
    collapse (weight * q + big ^ (d + 1)) < limitOrdinal := by
  have hlt : weight * q + big ^ (d + 1) < weight * ((q + 1 : ℕ) : Ordinal.{0}) :=
    W_mul_add_lt_succ (pow_lt_W goodOmega_omegaOne (d + 1))
  have hle : weight * ((q + 1 : ℕ) : Ordinal.{0}) ≤ endpoint :=
    mul_le_mul_right (natCast_lt_omega0 _).le _
  have heps := collapse_level_eps q
  have hcol : collapse (weight * q + big ^ (d + 1)) < collapse (weight * ((q + 1 : ℕ) : Ordinal.{0})) := by
    refine (collapse_lt_iff hlt hle).2 ((affordable_epsilon (hlt.le.trans hle) heps).2 fun j => ?_)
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
  exact hcol.trans (collapse_level_lt_top (q + 1))

theorem monomial_eps (q d : ℕ) :
    ω ^ collapse (weight * q + big ^ (d + 1)) = collapse (weight * q + big ^ (d + 1)) := by
  have hroom : weight * q + big ^ (d + 1) < endpoint :=
    W_mul_add_lt_omega (pow_lt_W goodOmega_omegaOne (d + 1))
  have hge : big ≤ weight * q + big ^ (d + 1) :=
    (by simpa using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos d) : big ≤ big ^ (d + 1)).trans
      le_add_self
  exact high_candidate_epsilon hge (collapse_isLeast hroom.le).1

/-- The fundamental sequence at a single positive-power digit iterates from zero. -/
theorem sem_monomial (q d n : ℕ) :
    semSteps.bracket (collapse (weight * q + big ^ (d + 1))) n =
      (fun u => collapse (weight * q + big ^ d * u))^[n] 0 := by
  let U : Multiple := .digit (weight * q) d 1
  have hu : U.valid := ⟨dvd_mul_of_dvd_left (pow_dvd_weight (d + 2)) _,
    zero_lt_one, one_lt_Omega goodOmega_omegaOne⟩
  have hval : U.value + 0 = weight * q + big ^ (d + 1) := by
    simp [U, Multiple.value]
  have hroom : U.value + 0 < endpoint := hval ▸ W_mul_add_lt_omega (pow_lt_W goodOmega_omegaOne (d + 1))
  have hlt : collapse (U.value + 0) < limitOrdinal := hval ▸ monomial_lt_top q d
  have hlim : IsSuccLimit (collapse (U.value + 0)) := hval ▸ eps_limit (monomial_eps q d)
  have h := sem_principal U hu 0 (Omega_pos goodOmega_omegaOne) hroom hlt hlim n
  have hnot0 : ¬ ∃ v : Ordinal.{0}, (0 : Ordinal.{0}) = v + 1 :=
    fun ⟨v, e⟩ => (bot_le.trans_lt (lt_add_one v)).ne e
  have hc1 : ∃ v : Ordinal.{0}, (1 : Ordinal.{0}) = v + 1 := ⟨0, by simp⟩
  have hc1_choose : hc1.choose = 0 := by
    have := hc1.choose_spec
    simpa using Order.succ_injective (by simpa [Order.succ_eq_add_one] using this.symm)
  rw [hval] at h
  simpa only [U, principalStep, dite_eq_right hnot0, ite_true, Multiple.step,
    dite_eq_left hc1, hc1_choose, mul_zero, add_zero] using h

theorem sem_monomial_one (q d : ℕ) :
    semSteps.bracket (collapse (weight * q + big ^ (d + 1))) 1 = collapse (weight * q) := by
  simpa using sem_monomial q d 1

/-- At input one, two limit steps reduce each finite level to its predecessor. -/
theorem hardy_level_one (q : ℕ) : hardy semSteps (collapse (weight * q)) 1 = 2 := by
  induction q with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, collapse_zero]
    simpa only [zero_add, hardy_zero] using hardy_succ semSteps 0 1
  | succ q ih =>
    rw [hardy_limit _ (eps_limit (collapse_level_eps q)), sem_level q 1,
      hardy_limit _ (eps_limit (monomial_eps q 0)), sem_monomial_one q 0]
    exact ih

/-- Proposition 2.13: at every finite level `Θ_{q+1}`, `γ = Θ_{q+1}{i+2}` is a limit with
`γ{1} = Θ_q < Θ_{q+1}{i+1} < γ < Θ_{q+1}`. -/
theorem sem_first_overshoot (q i : ℕ) :
    let p := collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))
    let u := semSteps.bracket p (i + 1)
    let v := semSteps.bracket p (i + 2)
    IsSuccLimit v ∧ semSteps.bracket v 1 = collapse (weight * q) ∧
      semSteps.bracket v 1 < u ∧ u < v ∧ v < p := by
  dsimp only
  let p := collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))
  have hp_lim : IsSuccLimit p := eps_limit (collapse_level_eps q)
  have hp_lt : p < limitOrdinal := collapse_level_lt_top (q + 1)
  have hu_eq : semSteps.bracket p (i + 1) = collapse (weight * q + big ^ (i + 1)) := sem_level q (i + 1)
  have hv_eq : semSteps.bracket p (i + 2) = collapse (weight * q + big ^ (i + 2)) := sem_level q (i + 2)
  have hv_lim : IsSuccLimit (semSteps.bracket p (i + 2)) := hv_eq ▸ eps_limit (monomial_eps q (i + 1))
  have hv1 : semSteps.bracket (semSteps.bracket p (i + 2)) 1 = collapse (weight * q) := by
    rw [hv_eq]; exact sem_monomial_one q (i + 1)
  have hu1 : semSteps.bracket (semSteps.bracket p (i + 1)) 1 = collapse (weight * q) := by
    rw [hu_eq]; exact sem_monomial_one q i
  have hu_lim : IsSuccLimit (semSteps.bracket p (i + 1)) := hu_eq ▸ eps_limit (monomial_eps q i)
  refine ⟨hv_lim, hv1, ?_, sem_strictMono hp_lt.le hp_lim (Nat.lt_succ_self (i + 1)),
    semSteps.lt p hp_lim (i + 2)⟩
  rw [hv1, ← hu1]
  exact semSteps.lt _ hu_lim 1

theorem hardy_nat (s : LimitSteps) (m k : ℕ) : hardy s (m : Ordinal.{0}) k = m + k := by
  induction m generalizing k with
  | zero => simp [hardy_zero]
  | succ m ih =>
    rw [Nat.cast_succ, hardy_succ, ih (k + 1)]
    omega

theorem sem_endpoint_zero : hardy semSteps limitOrdinal 0 = 1 := by
  rw [hardy_limit _ (eps_limit top_epsilon), sem_top]
  simp only [Nat.cast_zero, mul_zero, collapse_zero]
  simpa only [zero_add, hardy_zero] using hardy_succ semSteps 0 0

theorem sem_endpoint_one : hardy semSteps limitOrdinal 1 = 2 := by
  have h1 : IsSuccLimit (collapse (weight * (1 : ℕ))) := eps_limit (collapse_level_eps 0)
  have h2 : IsSuccLimit (collapse (weight * (0 : ℕ) + big ^ 1)) := eps_limit (monomial_eps 0 0)
  rw [hardy_limit _ (eps_limit top_epsilon), sem_top, hardy_limit _ h1, sem_level 0 1,
    hardy_limit _ h2, sem_monomial_one 0 0]
  simp only [Nat.cast_zero, mul_zero, collapse_zero]
  simpa only [zero_add, hardy_zero] using hardy_succ semSteps 0 1

/-! ## 2. Countermodels without Convention 2.12 -/

namespace Countermodel

private def key (q : ℕ) : Ordinal.{0} := weight * q + big ^ (q + 1)

private theorem key_room (q : ℕ) : key q < endpoint :=
  W_mul_add_lt_omega (pow_lt_W goodOmega_omegaOne _)
private theorem key_low (q : ℕ) : weight * q < key q :=
  lt_add_of_pos_right _ (pow_pos' goodOmega_omegaOne _)
private theorem key_high (q : ℕ) : key q < weight * ((q + 1 : ℕ) : Ordinal.{0}) :=
  W_mul_add_lt_succ (pow_lt_W goodOmega_omegaOne _)

private theorem key_strict : StrictMono key :=
  strictMono_nat_of_lt_succ fun q => (key_high q).trans (key_low _)

private theorem diagonal_inj : Function.Injective diagonal := fun {q r} h =>
  key_strict.injective (collapse_injective_on (key_room q).le (key_room r).le h)

private theorem diag_lt (q : ℕ) : diagonal q < limitOrdinal := monomial_lt_top q q
private theorem diag_lim (q : ℕ) : IsSuccLimit (diagonal q) := eps_limit (monomial_eps q q)
private theorem omega_lt_diag (q : ℕ) : ω < diagonal q :=
  omega0_lt_of_omega0_opow_eq_self (monomial_eps q q)

private def cutoff (q : ℕ) : ℕ := q + 3

private theorem cutoff_gt (q : ℕ) : q + 1 < cutoff q := by unfold cutoff; omega

private theorem cutoff_infinite (q : ℕ) : ω < semSteps.bracket (diagonal q) (cutoff q) := by
  have hnorm : norm (ω : Ordinal.{0}) = 3 := by
    have h := norm_omega_pow 1
    simpa only [Nat.cast_one, opow_one, one_ne_zero, ite_false] using h
  exact sem_strict_regular (diag_lt q) (diag_lim q) (omega_lt_diag q) (by unfold cutoff; omega)

private def front (extra : ℕ → ℕ) (q n : ℕ) : ℕ :=
  n + if n < q + 1 then 0 else extra (q + 1)

private def initial (extra : ℕ → ℕ) (q n : ℕ) : Ordinal.{0} :=
  if n < cutoff q then (front extra q n : ℕ) else semSteps.bracket (diagonal q) n

private theorem initial_lt (extra : ℕ → ℕ) (q n : ℕ) : initial extra q n < diagonal q := by
  unfold initial
  split_ifs
  · exact (natCast_lt_omega0 _).trans (omega_lt_diag q)
  · exact semSteps.lt _ (diag_lim q) n

private theorem initial_strictMono (extra : ℕ → ℕ) (q : ℕ) : StrictMono (initial extra q) := by
  intro i j hij
  by_cases hj : j < cutoff q
  · simp only [initial, ite_eq_left hj, ite_eq_left (hij.trans hj)]
    have hf : front extra q i < front extra q j := by unfold front; split_ifs <;> omega
    exact_mod_cast hf
  · by_cases hi : i < cutoff q
    · simp only [initial, ite_eq_left hi, ite_eq_right hj]
      exact (natCast_lt_omega0 _).trans ((cutoff_infinite q).trans_le
        ((sem_strictMono (diag_lt q).le (diag_lim q)).monotone (not_lt.1 hj)))
    · simpa only [initial, ite_eq_right hi, ite_eq_right hj] using
        sem_strictMono (diag_lt q).le (diag_lim q) hij

private def evaluate (extra : ℕ → ℕ) (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) : Descending a :=
  if e : ∃ q, a = diagonal q then
    ⟨initial extra e.choose n, fun _ => (initial_lt extra e.choose n).trans_eq e.choose_spec.symm⟩
  else assemble s a n

private def row (extra : ℕ → ℕ) (a : Ordinal.{0}) : ℕ → Descending a :=
  evaluate extra (restricted a fun b _ => row extra b) a
termination_by a

def steps (extra : ℕ → ℕ) : LimitSteps where
  bracket a n := (row extra a n).1
  lt a hl n := (row extra a n).2 hl

private theorem unfold_steps (extra : ℕ → ℕ) (a : Ordinal.{0}) (n : ℕ) :
    (steps extra).bracket a n = (evaluate extra (steps extra) a n).1 := by
  change (row extra a n).1 = _
  rw [row]
  unfold evaluate
  split_ifs with he
  · rfl
  · unfold assemble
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
          simp [restricted, hba, steps]
        · have hr_lt : a - ω ^ Ordinal.log ω a < a := Ordinal.sub_omega0_opow_log_lt hl.bot_lt.ne'
          simp [restricted, hr_lt, steps]
      · simp only [dite_eq_left ha, dite_eq_right hl]
    · simp only [dite_eq_right ha]

private theorem diag_row (extra : ℕ → ℕ) (q n : ℕ) :
    (steps extra).bracket (diagonal q) n = initial extra q n := by
  rw [unfold_steps]
  have he : ∃ r, diagonal q = diagonal r := ⟨q, rfl⟩
  simp only [evaluate, dite_eq_left he, diagonal_inj he.choose_spec.symm]

private theorem non_diag_row (extra : ℕ → ℕ) {a : Ordinal.{0}} (hnd : ∀ q, a ≠ diagonal q) (n : ℕ) :
    (steps extra).bracket a n = (assemble (steps extra) a n).1 := by
  rw [unfold_steps]
  have hne : ¬ ∃ q, a = diagonal q := fun ⟨q, h⟩ => hnd q h
  simp [evaluate, hne]

private theorem level_ne_diag (n q : ℕ) : collapse (weight * n) ≠ diagonal q := by
  intro h
  have hln : weight * (n : Ordinal.{0}) ≤ endpoint := mul_le_mul_right (natCast_lt_omega0 n).le _
  have eq := collapse_injective_on hln (key_room q).le h
  by_cases hle : n ≤ q
  · exact (key_low q).not_ge (eq ▸ mul_le_mul_right (by exact_mod_cast hle) weight)
  · have hge : q + 1 ≤ n := by omega
    exact (key_high q).not_ge ((mul_le_mul_right (by exact_mod_cast hge) weight).trans eq.le)

private theorem sum_ne_diag {e r : Ordinal.{0}} (hl : IsSuccLimit r) (hp : ω ^ e + r < ω ^ e * ω)
    (q : ℕ) : ω ^ e + r ≠ diagonal q := by
  intro h
  obtain ⟨f, hf⟩ := (collapse_isLeast (key_room q).le).1.2.1
  change ω ^ e + r = collapse (key q) at h
  have lt : ω ^ f < ω ^ (e + 1) := by rw [← hf, ← h, opow_add_one]; exact hp
  have gt : ω ^ e < ω ^ f := by rw [← hf, ← h]; exact lt_add_of_pos_right _ hl.bot_lt
  rw [opow_lt_opow_iff_right one_lt_omega0] at lt gt
  exact (Order.add_one_le_of_lt gt).not_gt lt

private theorem top_ne_diag (q : ℕ) : limitOrdinal ≠ diagonal q := (diag_lt q).ne'

theorem steps_bracketsAway (extra : ℕ → ℕ) : BracketsAway (steps extra) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hnd : ∀ q, (0 : Ordinal.{0}) ≠ diagonal q := fun q h => (diag_lim q).bot_lt.ne h
    have ha : (0 : Ordinal.{0}) < limitOrdinal := eps_pos top_epsilon
    have notSucc : ¬ ∃ b : Ordinal.{0}, 0 = b + 1 := fun ⟨b, e⟩ => (bot_le.trans_lt (lt_add_one b)).ne e
    rw [non_diag_row extra hnd]; simp [assemble, ha, notSucc]
  · intro a ha n
    have hnd : ∀ q, a + 1 ≠ diagonal q := fun q h => by
      rw [← Order.succ_eq_add_one] at h
      exact not_isSuccLimit_succ a (h ▸ diag_lim q)
    have neg : ¬ IsSuccLimit (a + 1) := not_isSuccLimit_succ a
    have hs : ∃ b : Ordinal.{0}, a + 1 = b + 1 := ⟨a, rfl⟩
    rw [non_diag_row extra hnd]
    simp only [assemble, dite_eq_left ha, dite_eq_right neg, dite_eq_left hs]
    exact Order.succ_injective hs.choose_spec.symm
  · intro n
    rw [non_diag_row extra top_ne_diag]; simp [assemble]
  · intro e r hl hp hb n
    rw [non_diag_row extra (sum_ne_diag hl hp)]
    have hlim : IsSuccLimit (ω ^ e + r) := isSuccLimit_add (ω ^ e) hl
    have hlog : Ordinal.log ω (ω ^ e + r) = e := by
      refine le_antisymm ?_ (le_log_of_opow_le one_lt_omega0 le_self_add)
      rw [← Order.lt_add_one_iff, ← opow_lt_opow_iff_right one_lt_omega0, opow_add_one]
      exact (Ordinal.opow_log_le_self ω hlim.bot_lt.ne').trans_lt hp
    simp only [assemble, dite_eq_left hb, dite_eq_left hlim, hlog, Ordinal.add_sub_cancel]
    split_ifs with hr
    · exact (hl.bot_lt.ne' hr).elim
    · rfl
  · intro U hu g hg room hlt hl hnd n
    let a := collapse (U.value + g)
    rw [non_diag_row extra hnd]
    obtain ⟨e, he⟩ := (collapse_isLeast room.le).1.2.1
    have hlog : ω ^ Ordinal.log ω a = a := by dsimp only [a]; rw [he, log_opow one_lt_omega0]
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

theorem steps_strictMono (extra : ℕ → ℕ) {a : Ordinal.{0}} (ha : a ≤ limitOrdinal)
    (hl : IsSuccLimit a) : StrictMono ((steps extra).bracket a) := by
  have B := steps_bracketsAway extra
  refine strictMono_of_clauses (steps extra) (fun x => ∃ q, x = diagonal q) B.top B.sum
    (fun U hu g hg room hlt hlim hne n => B.principal U hu g hg room hlt hlim
      (fun q h => hne ⟨q, h⟩) n)
    (fun x ⟨q, hq⟩ => ?_) ha hl
  subst hq
  have hfn : (steps extra).bracket (diagonal q) = initial extra q :=
    funext (diag_row extra q)
  rw [hfn]
  exact initial_strictMono extra q

private theorem level_lt_diagonal (q : ℕ) : collapse (weight * (q : Ordinal.{0})) < diagonal q := by
  have hle : key q ≤ endpoint := (key_room q).le
  have heps : ω ^ diagonal q = diagonal q := monomial_eps q q
  refine (collapse_lt_iff (key_low q) hle).2 ((affordable_epsilon ((key_low q).le.trans hle) heps).2 fun j => ?_)
  have hz0 : dig big j (weight * (q : Ordinal.{0})) = 0 := by
    simpa only [add_zero, dig_zero_arg] using dig_W_mul_add (Ω := big) j q 0
  rw [hz0]; exact eps_pos heps

private theorem diagonal_lt_level_imp {q q₀ : ℕ}
    (h : diagonal q < collapse (weight * (q₀ : Ordinal.{0}))) : q < q₀ := by
  by_contra! hge
  have hmono : collapse (weight * (q₀ : Ordinal.{0})) ≤ collapse (weight * (q : Ordinal.{0})) := by
    rcases hge.lt_or_eq with hlt | rfl
    · have hle : weight * (q : Ordinal.{0}) ≤ endpoint := mul_le_mul_right (natCast_lt_omega0 q).le _
      have harg : weight * (q₀ : Ordinal.{0}) < weight * (q : Ordinal.{0}) :=
        (mul_lt_mul_iff_right₀ (opow_pos _ (Omega_pos goodOmega_omegaOne))).2 (by exact_mod_cast hlt)
      have hq1 : 1 ≤ q := by omega
      have heps : ω ^ collapse (weight * (q : Ordinal.{0})) = collapse (weight * (q : Ordinal.{0})) := by
        obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
        exact collapse_level_eps r
      refine ((collapse_lt_iff harg hle).2 ((affordable_epsilon (harg.le.trans hle) heps).2 fun j => ?_)).le
      have hz0 : dig big j (weight * (q₀ : Ordinal.{0})) = 0 := by
        simpa only [add_zero, dig_zero_arg] using dig_W_mul_add (Ω := big) j q₀ 0
      rw [hz0]; exact eps_pos heps
    · exact le_rfl
  exact h.not_ge (hmono.trans (level_lt_diagonal q).le)

private theorem steps_eq_semSteps_of_ge (extra : ℕ → ℕ) (q₀ : ℕ) :
    ∀ a < collapse (weight * (q₀ : Ordinal.{0})), ∀ n ≥ q₀ + 3,
      (steps extra).bracket a n = semSteps.bracket a n := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha n hn
    by_cases he : ∃ q, a = diagonal q
    · obtain ⟨q, rfl⟩ := he
      have hq : q < q₀ := diagonal_lt_level_imp ha
      rw [diag_row, initial, ite_eq_right (by unfold cutoff; omega)]
    · have hnd : ∀ q, a ≠ diagonal q := fun q h => he ⟨q, h⟩
      rw [non_diag_row extra hnd, unfold_semSteps]
      have ha_top : a < limitOrdinal := ha.trans (collapse_level_lt_top q₀)
      unfold assemble
      by_cases hl : IsSuccLimit a
      · simp only [dite_eq_left ha_top, dite_eq_left hl]
        split_ifs with hr
        · have hp_eq : ω ^ Ordinal.log ω a = a := by
            have h := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hl.bot_lt.ne')
            rwa [hr, add_zero] at h
          let hpre := principal_preimage ha_top ⟨Ordinal.log ω a, hp_eq.symm⟩
          let dec := decomp_multiple hpre.choose_spec.1
          have hdec := dec.choose_spec.choose_spec
          have hval : collapse (dec.choose.value + dec.choose_spec.choose) = a :=
            hdec.2.2 ▸ hpre.choose_spec.2
          exact principalStep_local_s hdec.1 hdec.2.1 (hdec.2.2 ▸ hpre.choose_spec.1) n
            fun b hb => ih b (hb.trans_eq hval) ((hb.trans_eq hval).trans ha) n hn
        · have hr_lt : a - ω ^ Ordinal.log ω a < a := Ordinal.sub_omega0_opow_log_lt hl.bot_lt.ne'
          dsimp only
          rw [ih _ hr_lt (hr_lt.trans ha) n hn]
      · simp only [dite_eq_left ha_top, dite_eq_right hl]

theorem steps_cofinal (extra : ℕ → ℕ) {a : Ordinal.{0}} (ha : a ≤ limitOrdinal)
    (hl : IsSuccLimit a) {b : Ordinal.{0}} (hb : b < a) :
    ∃ n, b < (steps extra).bracket a n := by
  rcases ha.lt_or_eq with hlt | rfl
  · have hlt' := hlt
    rw [collapse_endpoint_eq_sup, Ordinal.lt_iSup_iff] at hlt'
    obtain ⟨q₀, hq₀⟩ := hlt'
    let n := max (q₀ + 3) (norm b)
    refine ⟨n, ?_⟩
    rw [steps_eq_semSteps_of_ge extra q₀ a hq₀ n (le_max_left _ _)]
    exact sem_strict_regular hlt hl hb (le_max_right _ _)
  · rw [collapse_endpoint_eq_sup, Ordinal.lt_iSup_iff] at hb
    obtain ⟨n, hn⟩ := hb
    exact ⟨n, by simpa only [(steps_bracketsAway extra).top] using hn⟩

private theorem steps_level (extra : ℕ → ℕ) (q n : ℕ) :
    (steps extra).bracket (collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))) n =
      collapse (weight * q + big ^ n) := by
  have B := steps_bracketsAway extra
  have hlt : collapse (weight * ((q + 1 : ℕ) : Ordinal.{0})) < limitOrdinal :=
    collapse_level_lt_top (q + 1)
  have hlim : IsSuccLimit (collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))) :=
    eps_limit (collapse_level_eps q)
  have hroom : (Multiple.level (q + 1)).value + 0 < endpoint := by
    simp only [Multiple.value, add_zero]
    exact (mul_lt_mul_iff_right₀ (opow_pos _ (Omega_pos goodOmega_omegaOne))).2
      (natCast_lt_omega0 (q + 1))
  have h := B.principal (.level (q + 1)) trivial 0 (Omega_pos goodOmega_omegaOne) hroom
    (by simpa [Multiple.value] using hlt) (by simpa [Multiple.value] using hlim)
    (by simpa [Multiple.value] using level_ne_diag (q + 1)) n
  have hnot : ¬ ∃ v : Ordinal.{0}, (0 : Ordinal.{0}) = v + 1 :=
    fun ⟨v, e⟩ => (bot_le.trans_lt (lt_add_one v)).ne e
  simpa only [Multiple.value, add_zero, principalStep, dite_eq_right hnot, ite_true,
    Multiple.step] using h

private theorem endpoint_eval (extra : ℕ → ℕ) :
    ∀ n, hardy (steps extra) limitOrdinal n =
      if n = 0 then 1 else 2 * n + extra n
  | 0 => by
    have B := steps_bracketsAway extra
    rw [hardy_limit _ (eps_limit top_epsilon), B.top 0]
    simp only [Nat.cast_zero, mul_zero, collapse_zero, ite_true]
    simpa only [zero_add, hardy_zero] using hardy_succ (steps extra) 0 0
  | q + 1 => by
    have B := steps_bracketsAway extra
    have hlim_lvl : IsSuccLimit (collapse (weight * ((q + 1 : ℕ) : Ordinal.{0}))) :=
      eps_limit (collapse_level_eps q)
    rw [hardy_limit _ (eps_limit top_epsilon), B.top (q + 1),
      hardy_limit _ hlim_lvl, steps_level extra q (q + 1)]
    change hardy (steps extra) (diagonal q) (q + 1) = _
    rw [hardy_limit _ (diag_lim q), diag_row extra q (q + 1)]
    have hlt_cut : q + 1 < cutoff q := cutoff_gt q
    have hnot_lt : ¬ q + 1 < q + 1 := lt_irrefl _
    simp only [initial, ite_eq_left hlt_cut, front, ite_eq_right hnot_lt,
      Nat.succ_ne_zero, ite_false]
    rw [hardy_nat]
    omega

theorem realizes_profile (h : ℕ → ℕ) (hz : h 0 = 1) (lo : ∀ n > 0, 2 * n ≤ h n) :
    ∃ s : LimitSteps,
      (∀ a ≤ limitOrdinal, IsSuccLimit a → StrictMono (s.bracket a)) ∧
      (∀ a ≤ limitOrdinal, IsSuccLimit a → ∀ b < a, ∃ n, b < s.bracket a n) ∧
      BracketsAway s ∧
      hardy s limitOrdinal = h := by
  let extra : ℕ → ℕ := fun n => h n - 2 * n
  refine ⟨steps extra, fun a ha hl => steps_strictMono extra ha hl,
    fun a ha hl b hb => steps_cofinal extra ha hl hb,
    steps_bracketsAway extra, funext fun n => ?_⟩
  rw [endpoint_eval extra n]
  by_cases hn0 : n = 0
  · subst hn0; simp [hz]
  · have hge : 2 * n ≤ h n := lo n (Nat.pos_of_ne_zero hn0)
    simp only [hn0, ite_false, extra]
    omega

private theorem natCast_le_row {f : ℕ → Ordinal.{0}} (hf : StrictMono f) (n : ℕ) :
    (n : Ordinal) ≤ f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (ih.trans_lt (hf (Nat.lt_succ_self n)))

private theorem add_le_hardy_of_strict_rows {s : LimitSteps}
    (strict : ∀ a ≤ limitOrdinal, IsSuccLimit a → StrictMono (s.bracket a))
    (a : Ordinal.{0}) (ha : a ≤ limitOrdinal) (n k : ℕ) (hkn : k ≤ n) (hka : (k : Ordinal) ≤ a) :
    n + k ≤ hardy s a n := by
  induction a using Ordinal.limitRecOn generalizing n k with
  | zero =>
    have hk : k = 0 := by exact_mod_cast (le_antisymm hka bot_le)
    simp [hk]
  | add_one a ih =>
    rw [hardy_succ]
    cases k with
    | zero => simpa using (Nat.le_succ n).trans (le_hardy s a (n + 1))
    | succ k =>
      rw [Nat.cast_succ, ← Order.succ_eq_add_one, ← Order.succ_eq_add_one,
        Order.succ_le_succ_iff] at hka
      have := ih ((le_self_add : a ≤ a + 1).trans ha) (n + 1) k (by omega) hka
      omega
  | limit a hl ih =>
    rw [hardy_limit s hl]
    have step := s.lt a hl n
    have hrow := natCast_le_row (strict a ha hl) n
    exact ih _ step (step.le.trans ha) n k hkn ((Nat.cast_le.mpr hkn).trans hrow)

/-- The endpoint profiles admitted when (H4e) is omitted at the diagonal ordinals. -/
theorem realizes_profile_iff (h : ℕ → ℕ) :
    (∃ s : LimitSteps,
      (∀ a ≤ limitOrdinal, IsSuccLimit a → StrictMono (s.bracket a)) ∧
      (∀ a ≤ limitOrdinal, IsSuccLimit a → ∀ b < a, ∃ n, b < s.bracket a n) ∧
      BracketsAway s ∧ hardy s limitOrdinal = h) ↔
    h 0 = 1 ∧ ∀ n > 0, 2 * n ≤ h n := by
  constructor
  · rintro ⟨s, strict, _, away, rfl⟩
    constructor
    · rw [hardy_limit s (eps_limit top_epsilon), away.top]
      simpa [collapse_zero] using hardy_succ s 0 0
    · intro n _
      have hω : ω < limitOrdinal := by
        simpa only [opow_one] using eps_opow_lt top_epsilon (eps_one_lt top_epsilon)
      have hn := ((natCast_lt_omega0 n).trans hω).le
      simpa only [two_mul] using add_le_hardy_of_strict_rows strict limitOrdinal le_rfl n n le_rfl hn
  · rintro ⟨hz, lo⟩
    exact realizes_profile h hz lo

end Countermodel
end
end TreeLean.Semantic
