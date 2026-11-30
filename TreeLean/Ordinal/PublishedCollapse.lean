import TreeLean.Ordinal.ThetaCandidates
import TreeLean.Proof.OrdinaryLimit

/-! # The FDW Section 3 collapse on the TREE interval

For ξ ≤ Ω^ω · ω the hereditary exponents of a base-Ω monomial are
natural numbers or ω. Test their coefficients, as well as those exponents
themselves when the monomial is present. The value at a countable argument
is determined by the paper's recursion, including ϑ(0) = 1.
-/

namespace TreeLean.FDW
open Ordinal Order Theta
noncomputable section

abbrev big : Ordinal.{0} := omegaOne
abbrev weight : Ordinal.{0} := big ^ ω
abbrev endpoint : Ordinal.{0} := weight * ω

/-- The test ξ* < b on this interval, in positional notation. The coefficient
of Ω^ω is ξ / Ω^ω and all other positions are finite. Missing digits introduce
no exponent into the hereditary coefficient set. -/
def affordable (a b : Ordinal.{0}) : Prop :=
  0 < b ∧ a / weight < b ∧ (a / weight ≠ 0 → ω < b) ∧
    ∀ j : ℕ, dig big j a < b ∧ (dig big j a ≠ 0 → (j : Ordinal.{0}) < b)

def candidates (f : Ordinal.{0} → Ordinal.{0}) (a : Ordinal.{0}) : Set Ordinal.{0} :=
  {b | b < big ∧ (∃ e : Ordinal.{0}, b = ω ^ e) ∧ affordable a b ∧
    ∀ z < a, affordable z b → f z < b}

/-- Only values on [0, Ω^ω · ω] are used or identified with the paper. -/
def collapse (a : Ordinal.{0}) : Ordinal.{0} :=
  sInf (candidates (fun z => if _h : z < a then collapse z else 0) a)
termination_by a

theorem collapse_eq (a : Ordinal.{0}) : collapse a = sInf (candidates collapse a) := by
  rw [collapse]
  congr 1
  ext b
  simp only [candidates, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨hb, he, ha, h⟩ <;> refine ⟨hb, he, ha, fun z hz hd => ?_⟩
  · simpa [hz] using h z hz hd
  · simpa [hz] using h z hz hd

private theorem big_le_weight : big ≤ weight := by
  simpa only [weight, pow_one] using (pow_lt_W goodOmega_omegaOne 1).le

theorem affordable_small {a b : Ordinal.{0}} (ha : a < big) : affordable a b ↔ a < b := by
  have hd : a / weight = 0 := div_eq_zero_of_lt (ha.trans_le big_le_weight)
  have h0 : dig big 0 a = a := by rw [dig_zero, mod_eq_of_lt ha]
  constructor
  · intro h; simpa only [h0] using (h.2.2.2 0).1
  · intro h
    have hb := (show 0 ≤ a from bot_le).trans_lt h
    refine ⟨hb, hd ▸ hb, by simp [hd], fun j => ?_⟩
    cases j with
    | zero => rw [h0]; exact ⟨h, fun _ => hb⟩
    | succ j =>
      have hj : big ≤ big ^ (j+1) := by
        simpa using pow_le_pow' goodOmega_omegaOne (show 1 ≤ j+1 by omega)
      rw [dig_eq_zero_of_lt goodOmega_omegaOne (ha.trans_le hj)]; exact ⟨hb, fun h => (h rfl).elim⟩

private theorem small_upper_aux (a : Ordinal.{0}) (ha : a < big) :
    (candidates collapse a).Nonempty ∧ collapse a ≤ ω^(a+1) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have hs := add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) ha
    have h : ω^(a+1) ∈ candidates collapse a := by
      refine ⟨pres_opow _ hs, ⟨_, rfl⟩, (affordable_small ha).2 ?_, fun z hz _ => ?_⟩
      · exact (lt_add_one a).trans_le (right_le_opow _ one_lt_omega0)
      · exact (ih z hz (hz.trans ha)).2.trans_lt
          ((isNormal_opow one_lt_omega0).strictMono (by simpa only [← succ_eq_add_one] using (succ_lt_succ hz)))
    exact ⟨⟨_, h⟩, (collapse_eq a) ▸ csInf_le' h⟩

theorem small_spec {a : Ordinal.{0}} (ha : a < big) :
    IsLeast (candidates collapse a) (collapse a) := by
  have h := (small_upper_aux a ha).1
  exact ⟨(collapse_eq a) ▸ csInf_mem h, fun _ hb => (collapse_eq a) ▸ csInf_le' hb⟩

theorem small_bounds {a : Ordinal.{0}} (ha : a < big) :
    ω^a ≤ collapse a ∧ collapse a ≤ ω^(a+1) := by
  refine ⟨?_, (small_upper_aux a ha).2⟩
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨_, ⟨e, he⟩, hcost, hclose⟩ := (small_spec ha).1
    by_contra! h
    have hea : e < a := (opow_lt_opow_iff_right one_lt_omega0).1 (he ▸ h)
    have hlt := hclose e hea ((affordable_small (hea.trans ha)).2
      (hea.trans ((affordable_small ha).1 hcost)))
    exact hlt.not_ge (he ▸ ih e hea (hea.trans ha))

theorem high_candidate_epsilon {a b : Ordinal.{0}} (ha : big ≤ a)
    (h : b ∈ candidates collapse a) : ω^b = b := by
  obtain ⟨hb, ⟨e, he⟩, _, hc⟩ := h
  have heb : e ≤ b := he ▸ right_le_opow _ one_lt_omega0
  rcases heb.lt_or_eq with hlt | rfl
  · have heΩ := hlt.trans hb
    have h1 := hc e (heΩ.trans_le ha) ((affordable_small heΩ).2 hlt)
    exact (h1.not_ge (he ▸ (small_bounds heΩ).1)).elim
  · exact he.symm

theorem collapse_zero : collapse 0 = 1 := by
  have hΩ := Omega_pos goodOmega_omegaOne
  apply le_antisymm
  · apply (small_spec hΩ).2
    exact ⟨one_lt_Omega goodOmega_omegaOne, ⟨0, by simp⟩, (affordable_small hΩ).2 zero_lt_one,
      by simp⟩
  · simpa using (small_bounds hΩ).1

theorem collapse_nat (n : ℕ) : collapse n = ω^(n : Ordinal.{0}) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := (natCast_lt_omega0 n).trans omega0_lt_omegaOne
    refine le_antisymm ((small_spec hn).2 ?_) (small_bounds hn).1
    refine ⟨pres_opow _ hn, ⟨_, rfl⟩, (affordable_small hn).2 ?_, fun z hz _ => ?_⟩
    · cases n with
      | zero => simp
      | succ k =>
        exact (natCast_lt_omega0 _).trans_le (by
          simpa using (isNormal_opow one_lt_omega0).monotone
            (show (1 : Ordinal.{0}) ≤ ((k+1 : ℕ) : Ordinal.{0}) by exact_mod_cast Nat.succ_pos k))
    · obtain ⟨m, rfl⟩ := lt_omega0.1 (hz.trans (natCast_lt_omega0 _))
      rw [ih m (by exact_mod_cast hz)]
      exact (isNormal_opow one_lt_omega0).strictMono hz

private theorem theta_lt_big {a : Ordinal.{0}} (ha : a ≤ endpoint) : theta big a < big := by
  rcases ha.lt_or_eq with ha | rfl
  · obtain ⟨i, r, hr, rfl⟩ := exists_decomp goodOmega_omegaOne ha
    obtain ⟨d, hd⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne hr
    exact theta_lt_Omega goodOmega_omegaOne hd
  · rw [show theta big endpoint = _ from theta_omegaOne_omega]
    apply Ordinal.iSup_lt_of_lt_cof _ (fun k => levelBase_pres k 0 (Omega_pos goodOmega_omegaOne))
    exact Cardinal.mk_nat ▸ Cardinal.isRegular_aleph_one.cof_ord.symm ▸ Cardinal.aleph0_lt_aleph_one

theorem affordable_epsilon {a b : Ordinal.{0}} (ha : a ≤ endpoint) (he : ω^b = b) :
    affordable a b ↔ ∀ j : ℕ, dig big j a < b := by
  refine ⟨fun h j => (h.2.2.2 j).1, fun h => ?_⟩
  have hw := omega0_lt_of_omega0_opow_eq_self he
  refine ⟨eps_pos he, (div_le_of_le_mul ha).trans_lt hw, fun _ => hw, fun j => ⟨h j, ?_⟩⟩
  exact fun _ => (natCast_lt_omega0 j).trans hw

theorem shift_endpoint : big + endpoint = endpoint := by
  apply (pow_principal goodOmega_omegaOne 2).add_eq_right_of_le
  · simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
  · exact (pow_lt_W goodOmega_omegaOne 2).le.trans (le_mul_left _ omega0_pos)

private theorem two_digits {k r b : Ordinal.{0}} (hk : k < big) (hr : r < big) (hb : 0 < b) :
    (∀ j : ℕ, dig big j (big*k+r) < b) ↔ k < b ∧ r < b := by
  have h0 : dig big 0 (big*k+r) = r := by rw [dig_zero, mul_add_mod_self, mod_eq_of_lt hr]
  have h1 : dig big 1 (big*k+r) = k := by
    simpa only [pow_one] using dig_top goodOmega_omegaOne (k := 1) hk (by simpa only [pow_one] using hr)
  refine ⟨fun h => ⟨h1 ▸ h 1, h0 ▸ h 0⟩, fun ⟨hkb, hrb⟩ j => ?_⟩
  match j with
  | 0 => rwa [h0]
  | 1 => rwa [h1]
  | j+2 =>
    have hz := dig_above goodOmega_omegaOne (k := 1) (m := j+2) (by omega) hk
      (by simpa only [pow_one] using hr : r < big^1)
    simpa only [pow_one] using hz.trans_lt hb

/-- Adding Ω on the left changes no epsilon-candidate coefficient test. -/
theorem affordable_shift {a b : Ordinal.{0}} (ha : a ≤ endpoint) (he : ω^b = b) :
    affordable (big+a) b ↔ ∀ j : ℕ, dig big j a < b := by
  rw [affordable_epsilon ((add_le_add_right ha big).trans_eq shift_endpoint) he]
  by_cases hlarge : big^2 ≤ a
  · have h1 : big < big^2 := by
      simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
    rw [(pow_principal goodOmega_omegaOne 2).add_eq_right_of_le h1 hlarge]
  · set k := a / big
    set r := a % big
    have hr : r < big := mod_lt _ (Omega_pos goodOmega_omegaOne).ne'
    have hk : k < big := (lt_mul_iff_div_lt (Omega_pos goodOmega_omegaOne).ne').1
      (by simpa only [pow_two] using lt_of_not_ge hlarge)
    have hk' : 1+k < big := (eps_principal goodOmega_omegaOne.opow_eq)
      (one_lt_Omega goodOmega_omegaOne) hk
    have hb := eps_pos he
    have hv : a = big*k+r := (div_add_mod _ _).symm
    nth_rw 1 [hv]
    rw [← add_assoc, show big+big*k = big*(1+k) by rw [mul_add, mul_one], two_digits hk' hr hb]
    nth_rw 1 [hv]
    rw [two_digits hk hr hb]
    exact and_congr_left fun _ => ⟨fun h => (show k ≤ 1+k from le_add_self).trans_lt h,
      fun h => (eps_principal he) (eps_one_lt he) h⟩

/-- Section 3 candidates coincide with the closure candidates after the change
of variable. This proof compares *all* smaller arguments of both recursions. -/
private theorem collapse_shift_spec (a : Ordinal.{0}) (ha : a ≤ endpoint) :
    collapse (big+a) = theta big a ∧ theta big a ∈ candidates collapse (big+a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have hbθ := theta_lt_big ha
    have dd : DD big big a := by
      apply (dd_iff_finite_digits goodOmega_omegaOne goodOmega_omegaOne.opow_eq le_rfl ha).2
      exact fun j => dig_lt goodOmega_omegaOne j a
    have hm : theta big a ∈ Theta.S big a := by
      rw [theta_eq]; exact csInf_mem ⟨big, Omega_mem_S dd⟩
    have equiv (b : Ordinal.{0}) (hb : b < big) :
        b ∈ candidates collapse (big+a) ↔ b ∈ Theta.S big a := by
      constructor
      · intro h
        have he := high_candidate_epsilon (show big ≤ big+a from le_self_add) h
        refine (mem_S_iff_finite_digits goodOmega_omegaOne hb ha).2
          ⟨he, (affordable_shift ha he).1 h.2.2.1, fun z hz hd => ?_⟩
        rw [← (ih z hz (hz.le.trans ha)).1]
        exact h.2.2.2 _ ((add_lt_add_iff_left _).2 hz) ((affordable_shift (hz.le.trans ha) he).2 hd)
      · intro h
        obtain ⟨he, hd, hc⟩ := (mem_S_iff_finite_digits goodOmega_omegaOne hb ha).1 h
        refine ⟨hb, ⟨b, he.symm⟩, (affordable_shift ha he).2 hd, fun z hz hzcost => ?_⟩
        rcases lt_or_ge z big with hlo | hhi
        · have hzb := (affordable_small hlo).1 hzcost
          exact (small_bounds hlo).2.trans_lt
            (eps_opow_lt he (add_one_lt_of_limit (eps_limit he) hzb))
        · obtain ⟨x, rfl⟩ : ∃ x, z = big+x := ⟨_, (Ordinal.add_sub_cancel_of_le hhi).symm⟩
          have hx := (add_lt_add_iff_left _).1 hz
          rw [(ih _ hx (hx.le.trans ha)).1]
          exact hc _ hx ((affordable_shift (hx.le.trans ha) he).1 hzcost)
    have hcan := (equiv _ hbθ).2 hm
    refine ⟨?_, hcan⟩
    rw [collapse_eq]
    apply le_antisymm (csInf_le' hcan)
    have hmin := csInf_mem (s := candidates collapse (big+a)) ⟨_, hcan⟩
    have hmem := (equiv _ hmin.1).1 hmin
    rw [theta_eq]
    exact csInf_le' hmem

theorem collapse_shift (a : Ordinal.{0}) (ha : a ≤ endpoint) :
    collapse (big+a) = theta big a := (collapse_shift_spec a ha).1

theorem collapse_isLeast {a : Ordinal.{0}} (ha : a ≤ endpoint) :
    IsLeast (candidates collapse a) (collapse a) := by
  rcases lt_or_ge a big with h | h
  · exact small_spec h
  · obtain ⟨z,rfl⟩ : ∃ z, a = big+z := ⟨_, (Ordinal.add_sub_cancel_of_le h).symm⟩
    have hz : z ≤ endpoint := le_add_self.trans ha
    obtain ⟨he, hm⟩ := collapse_shift_spec z hz
    exact ⟨he ▸ hm, fun _ hb => (collapse_eq _) ▸ csInf_le' hb⟩

theorem affordable_mono {a b c : Ordinal.{0}} (h : affordable a b) (hbc : b ≤ c) :
    affordable a c :=
  ⟨h.1.trans_le hbc, h.2.1.trans_le hbc, fun hn => (h.2.2.1 hn).trans_le hbc,
    fun j => ⟨(h.2.2.2 j).1.trans_le hbc, fun hn => ((h.2.2.2 j).2 hn).trans_le hbc⟩⟩

/-- FDW Lemma 3.3 on the whole interval used by the simulations. -/
theorem collapse_lt_iff {a b : Ordinal.{0}} (hab : a < b) (hb : b ≤ endpoint) :
    collapse a < collapse b ↔ affordable a (collapse b) :=
  ⟨fun h => affordable_mono (collapse_isLeast (hab.le.trans hb)).1.2.2.1 h.le,
    (collapse_isLeast hb).1.2.2.2 a hab⟩

theorem collapse_injective_on : Set.InjOn collapse (Set.Iic endpoint) := by
  intro a ha b hb he
  rcases lt_trichotomy a b with h | h | h
  · exact ((collapse_lt_iff h hb).2 (he ▸ (collapse_isLeast ha).1.2.2.1)).ne.elim he
  · exact h
  · exact ((collapse_lt_iff h ha).2 (he ▸ (collapse_isLeast hb).1.2.2.1)).ne.elim he.symm

theorem collapse_endpoint : collapse endpoint = OrdinaryDiagonal.limitOrdinal := by
  rw [← shift_endpoint, collapse_shift _ le_rfl]
  exact theta_omegaOne_omega

theorem collapse_level (q : ℕ) : collapse (weight*q) = levelBase q 0 := by
  cases q with
  | zero => simpa only [Nat.cast_zero, mul_zero, levelBase, opow_zero] using collapse_zero
  | succ q =>
    have hw : big + weight*(q+1 : ℕ) = weight*(q+1 : ℕ) := by
      apply (pow_principal goodOmega_omegaOne 2).add_eq_right_of_le
      · simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
      · exact (pow_lt_W goodOmega_omegaOne 2).le.trans (le_mul_left _ (by positivity))
    rw [← hw, collapse_shift _ (mul_le_mul_right (natCast_lt_omega0 _).le _)]
    exact theta_omegaOne_level (by omega)

end
end TreeLean.FDW
