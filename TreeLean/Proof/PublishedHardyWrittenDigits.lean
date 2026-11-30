import TreeLean.Proof.PublishedHardyEquations

/-! Extracting positional coefficients from unrestricted written terms of
Definition 9.4, including products whose coefficient is uncountable. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy
noncomputable section

theorem cost_pos {rel : Bool} (t : Term rel) : 0 < cost t := by cases t <;> simp [cost] <;> omega

/-- A level row can occur inside a countable expression only through a collapse,
unless the whole row vanishes. -/
theorem row_zero_of_countable {rel : Bool} (f : Ordinal.{0} → Ordinal.{0}) (h : rel=true)
    (q d : ℕ) (flag : Bool) (c : Term rel) (small : termValue f (.row h q d flag c) < big) :
    termValue f (.row h q d flag c) = 0 := by
  rw [termValue] at small ⊢
  have high : big ≤ weight := by simpa only [pow_one] using (pow_lt_W goodOmega_omegaOne 1).le
  have positive : big ≤ big^(d+1) := by
    simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1 ≤ d+1 by omega)
  cases q with
  | succ q => exact (small.not_ge ((high.trans (le_mul_left _ (by positivity))).trans le_self_add)).elim
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_add] at small ⊢
    by_cases z : (if termValue f c < big then termValue f c else 0) = 0
    · simp only [z,mul_zero,ite_self,add_zero]
    · exact (small.not_ge ((positive.trans (le_mul_left _ (pos_iff_ne_zero.2 z))).trans le_self_add)).elim

theorem digit_add_cases (j : ℕ) (u v : Ordinal.{0}) :
    dig big j (u+v) = dig big j v ∨ dig big j (u+v) = dig big j u ∨
      dig big j (u+v) = dig big j u + dig big j v := by
  by_cases hv : big^(j+1) ≤ v
  · left; rw [dig,(add_div_mod_of_le (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _) hv).2]; rfl
  have h := lt_of_not_ge hv
  rw [dig,(add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _) h).2]
  by_cases hv' : big^j ≤ v
  · right; right
    rw [(add_div_mod_of_le (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _) hv').1,
      dig_of_lt_succ h]; rfl
  · right; left
    rw [(add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _) (lt_of_not_ge hv')).1]; rfl

theorem digit_opow_mul_cases (j : ℕ) (e c : Ordinal.{0}) :
    dig big j (big^e*c)=0 ∨ ∃ i : ℕ, dig big j (big^e*c)=dig big i c := by
  by_cases he : (j : Ordinal.{0}) < e
  · left
    have hk : (↑(j+1) : Ordinal.{0}) ≤ e := by rw [Nat.cast_succ]; exact succ_le_iff.2 he
    obtain ⟨v,hv⟩ : ∃ v, e=(j+1 : ℕ)+v := ⟨_,(Ordinal.add_sub_cancel_of_le hk).symm⟩
    rw [hv,opow_add,opow_natCast,mul_assoc,dig,Ordinal.mul_mod,zero_div]
  · have he' := (le_of_not_gt he).trans_lt (natCast_lt_omega0 j)
    obtain ⟨k,rfl⟩ := lt_omega0.1 he'
    have hkj : k≤j := by exact_mod_cast le_of_not_gt he
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hkj
    right; refine ⟨i,?_⟩
    simp only [opow_natCast,dig,Nat.add_assoc,pow_add,Ordinal.mul_mod_mul,
      Ordinal.mul_div_mul_cancel (pow_ne_zero' goodOmega_omegaOne _)]

/-- A digit of a written ordinal itself has a written name of at most the
original cost. This does not require the original term to be in normal form. -/
theorem written_digit {rel : Bool} {f : Ordinal.{0} → Ordinal.{0}} (small : ∀ v, f v < big) (t : Term rel) (j : ℕ) :
    ∃ v : Term rel, termValue f v = dig big j (termValue f t) ∧ cost v ≤ cost t := by
  have sum {a b : Ordinal.{0}} {i k : ℕ} (j : ℕ)
      (ha : ∃ v : Term rel, termValue f v = dig big j a ∧ cost v ≤ i)
      (hb : ∃ v : Term rel, termValue f v = dig big j b ∧ cost v ≤ k) :
      ∃ v : Term rel, termValue f v = dig big j (a+b) ∧ cost v ≤ 1+i+k := by
    obtain ⟨u,hu,hs⟩ := ha
    obtain ⟨v,hv,ht⟩ := hb
    rcases digit_add_cases j a b with h|h|h
    · exact ⟨v,hv.trans h.symm,by omega⟩
    · exact ⟨u,hu.trans h.symm,by omega⟩
    · exact ⟨.add u v,by simp only [termValue,hu,hv,h],by simp only [cost]; omega⟩
  induction t generalizing j with
  | row h q d flag c ih =>
    rw [termValue,dig_W_mul_add]
    by_cases hc : termValue f c < big
    · rw [ite_eq_left hc]
      let v := termValue f c
      have high : ∃ u : Term rel, termValue f u = dig big j (big^(d+1)*v) ∧ cost u ≤ cost c := by
        rw [← opow_natCast]
        rcases digit_opow_mul_cases j (d+1 : ℕ) v with hz | ⟨i,hi⟩
        · exact ⟨.zero,hz.symm,cost_pos _⟩
        · obtain ⟨u,hu,hs⟩ := ih i
          exact ⟨u,hu.trans hi.symm,hs⟩
      obtain ⟨u,hu,hs⟩ := high
      cases flag with
      | false => exact ⟨u,by simpa only [Bool.false_eq_true,ite_false,add_zero] using hu,hs.trans (Nat.le_max_right ..)⟩
      | true =>
        simp only [ite_true]
        cases j with
        | zero =>
          exact ⟨c,by rw [dig_mul_add (show 0 < d+1 by omega),dig_zero,mod_eq_of_lt hc],Nat.le_max_right ..⟩
        | succ j =>
          have hpow : v < big^(j+1) := hc.trans_le (by
            simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1 ≤ j+1 by omega))
          have eq : dig big (j+1) (big^(d+1)*v + v) = dig big (j+1) (big^(d+1)*v) := by
            rw [dig,(add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _)
              (hpow.trans_le (pow_le_pow' goodOmega_omegaOne (Nat.le_succ _)))).2,
              (add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _) hpow).1]
            rfl
          exact ⟨u,hu.trans eq.symm,hs.trans (Nat.le_max_right ..)⟩
    · exact ⟨.zero,by simp only [ite_eq_right hc,mul_zero,ite_self,add_zero,dig_zero_arg,termValue],cost_pos _⟩
  | zero => exact ⟨.zero,by simp [termValue],le_rfl⟩
  | add a b ia ib => exact sum j (ia j) (ib j)
  | marker en q flag =>
    cases j with
    | zero => exact ⟨.marker en q flag,by rw [termValue,dig_zero,mod_eq_of_lt (small _)],le_rfl⟩
    | succ j =>
      have h : f (markerArg f q flag) < big^(j+1) := (small _).trans_le (by
        simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1 ≤ j+1 by omega))
      exact ⟨.zero,(dig_eq_zero_of_lt goodOmega_omegaOne h).symm,by simp [cost]⟩
  | theta t ih =>
    cases j with
    | zero => exact ⟨.theta t,by rw [termValue,dig_zero,mod_eq_of_lt (small _)],le_rfl⟩
    | succ j =>
      have h : f (termValue f t) < big^(j+1) := (small _).trans_le (by
        simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1 ≤ j+1 by omega))
      exact ⟨.zero,(dig_eq_zero_of_lt goodOmega_omegaOne h).symm,by simp [cost]⟩
  | digit e c t ie ic it =>
    have hc : ∃ v : Term rel, termValue f v = dig big j (big^termValue f e*termValue f c) ∧ cost v ≤ cost c := by
      rcases digit_opow_mul_cases j (termValue f e) (termValue f c) with hz|⟨k,hk⟩
      · exact ⟨.zero,hz.symm,cost_pos c⟩
      · rw [hk]; exact ic k
    obtain ⟨v,hv,hn⟩ := sum j hc (it j)
    exact ⟨v,hv,by simp only [cost]; omega⟩

theorem collapse_candidate_or_zero (a : Ordinal.{0}) :
    collapse a ∈ candidates collapse a ∨ collapse a=0 := by
  by_cases h : (candidates collapse a).Nonempty
  · left; rw [collapse_eq]; exact csInf_mem h
  · right; simp [collapse_eq a,Set.not_nonempty_iff_eq_empty.1 h]

theorem collapse_countable (a : Ordinal.{0}) : collapse a < big := by
  rcases collapse_candidate_or_zero a with h|h
  · exact h.1
  · rw [h]; exact Omega_pos goodOmega_omegaOne

theorem collapse_finite {a : Ordinal.{0}} (h : collapse a < ω) : collapse a ≤ 1 := by
  rcases collapse_candidate_or_zero a with hh|hh
  · obtain ⟨e,he⟩ := hh.2.1
    by_cases hz : e=0
    · simp [he,hz]
    · exact (h.not_ge (he ▸ (by simpa only [opow_one] using
        (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 (pos_iff_ne_zero.2 hz))))).elim
  · simp [hh]

theorem collapse_arg_below {a : Ordinal.{0}} (h : collapse a < limitOrdinal) (hz : collapse a ≠ 0) :
    a < endpoint := by
  rcases collapse_candidate_or_zero a with hc|hc
  · by_contra! hle
    rcases hle.eq_or_lt with eq|gt
    · simp [← eq,collapse_endpoint] at h
    · have ho : ω < collapse a := ((mul_le_iff_le_div (W_ne_zero goodOmega_omegaOne)).1 hle).trans_lt hc.2.2.1.2.1
      exact h.not_ge (collapse_endpoint ▸ (hc.2.2.2 endpoint gt (Codes.affordable_endpoint ho)).le)
  · exact (hz hc).elim

/-- How a full Section 3 interpretation can enter the written-norm proof.
Only agreement for countable outputs below L is needed; high values can
be different outside the interval. -/
class WrittenExtension (F : Ordinal.{0} → Ordinal.{0}) : Prop where
  countable : ∀ a, F a < big
  range_shape : ∀ a, (∃ e : Ordinal.{0}, F a=ω^e) ∨ F a=0
  agrees_low : ∀ a, F a < limitOrdinal → F a=collapse a

instance : WrittenExtension collapse where
  countable := collapse_countable
  range_shape a := (collapse_candidate_or_zero a).imp (fun h => h.2.1) id
  agrees_low _ _ := rfl

theorem WrittenExtension.finite {F} [WrittenExtension F] (a) (h : F a < ω) : F a ≤ 1 := by
  have hl : ω < limitOrdinal := (by simpa only [opow_one] using
    (isNormal_opow one_lt_omega0).strictMono (eps_one_lt top_epsilon) : ω < ω^limitOrdinal).trans_eq top_epsilon
  have eq := WrittenExtension.agrees_low a (h.trans hl)
  exact eq.trans_le (collapse_finite (eq.symm.trans_lt h))

end
end TreeLean.FDW
