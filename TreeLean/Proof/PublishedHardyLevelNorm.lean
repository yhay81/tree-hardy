import TreeLean.Proof.PublishedHardyCantorNorm

/-! Theorem 9.6 at every finite Ω^ω level visited after the endpoint.
Bounding the degree uses all written terms in the norm, without a
normal-form assumption on the exponent, coefficient, or tail. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

theorem principal_weight : IsPrincipal (·+·) weight := by
  change IsPrincipal (·+·) (omegaOne^ω)
  rw [← goodOmega_omegaOne.opow_eq,← opow_mul]; exact isPrincipal_add_omega0_opow _

private theorem degree_add {u v : Ordinal.{0}} {k : ℕ}
    (hu : u%weight < big^k) (hv : v%weight < big^k) : (u+v)%weight < big^k := by
  by_cases h : weight ≤ v
  · rwa [(add_div_mod_of_le principal_weight (W_ne_zero goodOmega_omegaOne) h).2]
  · have h' := lt_of_not_ge h
    rw [(add_div_mod_of_lt principal_weight (W_ne_zero goodOmega_omegaOne) h').2]
    rw [mod_eq_of_lt h'] at hv; exact pow_principal goodOmega_omegaOne k hu hv

theorem written_degree {f : Ordinal.{0} → Ordinal.{0}} (small : ∀ a, f a < big)
    (finite : ∀ a, f a < ω → f a ≤ 1) (t : Term) :
    termValue f t % weight < big^(cost t) := by
  have lift {v : Ordinal.{0}} {k m : ℕ} (h : v<big^k) (hm : k≤m) : v<big^m :=
    h.trans_le (pow_le_pow' goodOmega_omegaOne hm)
  induction t with
  | marker _ _ _ => contradiction
  | row h _ _ _ _ _ => contradiction
  | zero => simpa only [termValue,cost,zero_mod,pow_one] using Omega_pos goodOmega_omegaOne
  | theta t _ =>
    have h := small (termValue f t)
    rw [termValue,mod_eq_of_lt (h.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))]
    exact lift (k := 1) (by simpa using h) (cost_pos _)
  | add a b ia ib => exact degree_add (lift ia (by simp only [cost]; omega)) (lift ib (by simp only [cost]; omega))
  | digit e c r ie ic ir =>
    rw [termValue]
    apply degree_add _ (lift ir (by simp only [cost]; omega))
    by_cases he : termValue f e < ω
    · obtain ⟨k,hk⟩ := lt_omega0.1 he
      have hs := finite_written_bound finite e he
      rw [hk] at hs
      have hk' : k ≤ cost e := by exact_mod_cast hs
      rw [hk,opow_natCast]
      have hm := mul_lt_mul_of_pos_left ic (pow_pos' goodOmega_omegaOne k)
      rw [← pow_add] at hm
      conv_lhs => rw [← div_add_mod (termValue f c) weight,mul_add,← mul_assoc,pow_mul_W,Ordinal.mul_add_mod_self]
      rw [mod_eq_of_lt (hm.trans (pow_lt_W goodOmega_omegaOne _))]
      exact lift hm (by simp only [cost]; omega)
    · have hv := (Ordinal.add_sub_cancel_of_le (le_of_not_gt he)).symm
      conv_lhs => rw [hv,opow_add,mul_assoc,Ordinal.mul_mod]
      exact pow_pos' goodOmega_omegaOne _

theorem relative_written_degree {rel : Bool} {f : Ordinal.{0} → Ordinal.{0}} (small : ∀ a, f a < big)
    (finite : ∀ a, f a < ω → f a ≤ 1) (t : Term rel) :
    termValue f t % weight < big^(cost t + 1) := by
  have lift {v : Ordinal.{0}} {k m : ℕ} (h : v<big^k) (hm : k≤m) : v<big^m :=
    h.trans_le (pow_le_pow' goodOmega_omegaOne hm)
  induction t with
  | row en q d flag c _ =>
    rw [termValue,Ordinal.mul_add_mod_self]
    have hc : (if termValue f c < big then termValue f c else 0) < big := by split <;> first | assumption | exact Omega_pos goodOmega_omegaOne
    have hh := mul_lt_mul_of_pos_left hc (pow_pos' goodOmega_omegaOne (d+1))
    rw [← pow_succ] at hh
    have tail : (if flag then (if termValue f c < big then termValue f c else 0) else 0) < big := by
      split <;> first | exact hc | exact Omega_pos goodOmega_omegaOne
    have total := pow_principal goodOmega_omegaOne (d+2) hh (tail.trans_le (by
      simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1 ≤ d+2 by omega)))
    rw [mod_eq_of_lt (total.trans (pow_lt_W goodOmega_omegaOne _))]
    exact lift total (Nat.succ_le_succ (Nat.le_max_left ..))
  | zero => simpa only [termValue,cost,zero_mod] using pow_pos' goodOmega_omegaOne 2
  | marker en q flag =>
    have h := small (markerArg f q flag)
    rw [termValue,mod_eq_of_lt (h.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))]
    exact lift (k := 1) (by simpa using h) (by change 1 ≤ 2+1; decide)
  | theta t _ =>
    have h := small (termValue f t)
    rw [termValue,mod_eq_of_lt (h.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))]
    exact lift (k := 1) (by simpa using h) (by have := cost_pos t; simp only [cost]; omega)
  | add a b ia ib => exact degree_add (lift ia (by simp only [cost]; omega)) (lift ib (by simp only [cost]; omega))
  | digit e c r ie ic ir =>
    rw [termValue]
    apply degree_add _ (lift ir (by simp only [cost]; omega))
    by_cases he : termValue f e < ω
    · obtain ⟨k,hk⟩ := lt_omega0.1 he
      have hs := finite_written_bound finite e he
      rw [hk] at hs
      have hk' : k ≤ cost e := by exact_mod_cast hs
      rw [hk,opow_natCast]
      have hm := mul_lt_mul_of_pos_left ic (pow_pos' goodOmega_omegaOne k)
      rw [← pow_add] at hm
      conv_lhs => rw [← div_add_mod (termValue f c) weight,mul_add,← mul_assoc,pow_mul_W,Ordinal.mul_add_mod_self]
      rw [mod_eq_of_lt (hm.trans (pow_lt_W goodOmega_omegaOne _))]
      exact lift hm (by simp only [cost]; omega)
    · have hv := (Ordinal.add_sub_cancel_of_le (le_of_not_gt he)).symm
      conv_lhs => rw [hv,opow_add,mul_assoc,Ordinal.mul_mod]
      exact pow_pos' goodOmega_omegaOne _

theorem level_arg_below {a : Ordinal.{0}} {q n : ℕ} (ha : a < weight*(q+1 : ℕ))
    (hd : a%weight < big^n) : a < weight*q+big^n := by
  rw [← div_add_mod a weight]
  have hv := (lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 ha
  rw [Nat.cast_succ] at hv
  exact (add_le_add_left (mul_le_mul_right (lt_succ_iff.1 hv) _) _).trans_lt ((add_lt_add_iff_left _).2 hd)

theorem buchholz_level (q n : ℕ) :
    buchholzSteps.bracket (collapse (weight*(q+1 : ℕ))) n = collapse (weight*q+big^n) := by
  let t := VT.phi (q+1) [] .zero
  have ht : Normal t := by simp [t,Normal]
  have he : raw t=collapse (weight*(q+1 : ℕ)) := by simp [t,raw,pack]
  have hl : IsSuccLimit (raw t) := by rw [he,collapse_level]; exact eps_limit (levelBase_eps q 0)
  rw [← he,buchholz_principal _ _ _ ht hl,level_output_eq]

/-- Strict written-term form of regularity, at every positive finite level. -/
theorem written_below_level_step (q : ℕ) (t : Term) (h : termValue collapse t < collapse (weight*(q+1 : ℕ)))
    (n : ℕ) (hn : cost t ≤ n) : termValue collapse t < collapse (weight*q+big^n) := by
  have hn' := (cost_pos t).trans_le hn
  let K := weight*q+big^n
  have hk : K < endpoint := W_mul_add_lt_omega (pow_lt_W goodOmega_omegaOne n)
  have hkΩ : big ≤ K := (show big ≤ big^n by
    simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1≤n from hn')).trans le_add_self
  have ep := high_candidate_epsilon hkΩ (collapse_isLeast hk.le).1
  have htop : weight*(q+1 : ℕ) ≤ endpoint := mul_le_mul_right (natCast_lt_omega0 _).le _
  have hlim := (collapse_isLeast htop).1.1
  have ih (u : Term) (hs : cost u < cost t) (hu : termValue collapse u < collapse (weight*(q+1 : ℕ))) :
      termValue collapse u < collapse K := written_below_level_step q u hu n (hs.le.trans hn)
  cases t with
  | marker _ _ _ => contradiction
  | row h _ _ _ _ => contradiction
  | zero => exact eps_pos ep
  | add a b =>
    exact eps_principal ep (ih a (by simp only [cost]; omega) (le_self_add.trans_lt h))
      (ih b (by simp only [cost]; omega) (le_add_self.trans_lt h))
  | digit e c r =>
    rw [termValue] at h ⊢
    rcases digit_below_big (h.trans hlim) with he|hc
    · rw [he,opow_zero,one_mul] at h ⊢
      exact eps_principal ep (ih c (by simp only [cost]; omega) (le_self_add.trans_lt h))
        (ih r (by simp only [cost]; omega) (le_add_self.trans_lt h))
    · rw [hc,mul_zero,zero_add] at h ⊢
      exact ih _ (by simp only [cost]; omega) h
  | theta p =>
    let a := termValue collapse p
    change collapse a < _ at h ⊢
    by_cases hz : collapse a=0
    · rw [hz]; exact eps_pos ep
    have ha : a < weight*(q+1 : ℕ) := by
      by_contra! hv
      rcases hv.eq_or_lt with he|hh
      · exact h.ne (congrArg collapse he.symm)
      · have hc := (collapse_candidate_or_zero a).resolve_right hz
        have hb : big ≤ a := ((show big ≤ weight by simpa only [pow_one] using
          (pow_lt_W goodOmega_omegaOne 1).le).trans (le_mul_left _ (by positivity))).trans hh.le
        have eh := high_candidate_epsilon hb hc
        have haff := Codes.affordable_poly (q+1) (l := []) (by simp : ∀ v ∈ ([] : List Ordinal.{0}), v < collapse a) eh hc.1.le
        exact h.not_ge (hc.2.2.2 _ hh (by simpa [pack] using haff)).le
    have hd := written_degree collapse_countable (fun _ => collapse_finite) p
    have leCost : cost p ≤ n := by simp only [cost] at hn; omega
    have haK := level_arg_below ha (hd.trans_le (pow_le_pow' goodOmega_omegaOne leCost))
    apply (collapse_lt_iff haK hk.le).2
    apply (affordable_epsilon (ha.le.trans htop) ep).2
    intro j
    obtain ⟨u,hu,hs⟩ := written_digit collapse_countable p j
    have hsmall := ((collapse_isLeast (ha.le.trans htop)).1.2.2.1.2.2.2 j).1
    rw [← hu]
    exact ih u (by simp only [cost]; omega) (hu.trans_lt (hsmall.trans h))
termination_by cost t

theorem regularAt_level (q : ℕ) : RegularAt (collapse (weight*(q+1 : ℕ))) := by
  intro b hb n hs
  obtain ⟨t,rfl,ht⟩ := writtenNorm_le_iff.1 hs
  rw [buchholz_level]
  exact (written_below_level_step q t hb n ht).le

end
end TreeLean.FDW
