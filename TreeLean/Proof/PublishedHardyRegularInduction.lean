import TreeLean.Proof.PublishedHardyLevelNorm

/-! Written-term induction for a principal-valued approximation. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

def StrictAt (a : Ordinal.{0}) (F : Ordinal.{0} → Ordinal.{0} := collapse) (rel : Bool := false) : Prop :=
  ∀ t : Term rel, termValue F t < a → ∀ n : ℕ, cost t ≤ n →
    termValue F t < buchholzSteps.bracket a n

theorem StrictAt.regular {a : Ordinal.{0}} (h : StrictAt a) : RegularAt a := by
  intro b hb n hn
  obtain ⟨t,rfl,ht⟩ := writtenNorm_le_iff.1 hn
  exact (h t hb n ht).le

/-- In this induction hypothesis both the input and the written term may
change. Iteration uses it with the preceding input on a digit of an argument. -/
def ShorterAt (a : Ordinal.{0}) (k : ℕ) (F : Ordinal.{0} → Ordinal.{0} := collapse) (rel : Bool := false) : Prop :=
  ∀ u : Term rel, cost u < k → termValue F u < a → ∀ m : ℕ, cost u ≤ m →
    termValue F u < buchholzSteps.bracket a m

/-- Information used about the raw argument of a principal checkpoint.
A unit digit may be implicit at a positive level. Its lower bound on the
raw argument prevents a first-iterate reset in the monomial case. -/
structure PrincipalBudget {rel : Bool} (F : Ordinal.{0} → Ordinal.{0}) (t : Term rel)
    (a : Ordinal.{0}) : Prop where
  value : termValue F t = F a
  two : 2 ≤ cost t
  degree : a % weight < big^(cost t)
  digit : ∀ j : ℕ, (∃ v : Term rel, termValue F v = dig big j a ∧ cost v < cost t) ∨
    (dig big j a = 1 ∧ weight ≤ a ∧ F 0 = 1)

private theorem thetaBudget {rel F} [WrittenExtension F] (p : Term rel) :
    PrincipalBudget F (.theta p) (termValue F p) := by
  refine ⟨rfl,by have := cost_pos p; simp [cost]; omega,?_,?_⟩
  · simpa only [cost,Nat.add_comm] using relative_written_degree (WrittenExtension.countable (F := F)) WrittenExtension.finite p
  · intro j
    obtain ⟨u,hu,hs⟩ := written_digit (WrittenExtension.countable (F := F)) p j
    exact Or.inl ⟨u,hu,by simp [cost]; omega⟩

private theorem markerBudget {rel} (F : Ordinal.{0} → Ordinal.{0}) (en : rel=true) (q : ℕ) (f : Bool) :
    PrincipalBudget F (.marker en q f) (markerArg F q f) := by
  let u : Ordinal.{0} := if f then 1 else 0
  have us : u < big := by cases f <;> first | exact Omega_pos goodOmega_omegaOne | exact one_lt_Omega goodOmega_omegaOne
  have small : big+u < big^2 := by
    apply (pow_principal goodOmega_omegaOne 2) _ (us.trans _)
    all_goals simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
  have high : weight ≤ markerArg F q f := (le_mul_left _ (by positivity : (0 : Ordinal.{0}) < (q+1 : ℕ))).trans le_self_add
  refine ⟨rfl,le_rfl,?_,?_⟩
  · rw [markerArg,Ordinal.mul_add_mod_self]
    by_cases h : F 0=1
    · rw [ite_eq_left h,mod_eq_of_lt (small.trans (pow_lt_W goodOmega_omegaOne 2))]; exact small
    · rw [ite_eq_right h,zero_mod]; exact pow_pos' goodOmega_omegaOne _
  · intro j
    have zero (hz : dig big j (markerArg F q f)=0) :
        ∃ v : Term rel, termValue F v=dig big j (markerArg F q f) ∧ cost v < cost (.marker en q f) :=
      ⟨.zero,hz.symm,by change 1<2; decide⟩
    by_cases h : F 0=1
    · have eq : dig big j (markerArg F q f) = dig big j (big+u) := by rw [markerArg,dig_W_mul_add,ite_eq_left h]
      cases j with
      | zero =>
        have e : dig big 0 (big+u)=u := by
          simpa only [dig_zero,mul_one] using (Ordinal.mul_add_mod_self big 1 u).trans (mod_eq_of_lt us)
        cases f with
        | false => exact Or.inl (zero (eq.trans e))
        | true => exact Or.inr ⟨eq.trans e,high,h⟩
      | succ j =>
        cases j with
        | zero =>
          have e := dig_top goodOmega_omegaOne (one_lt_Omega goodOmega_omegaOne) (k := 1) (x := u) (by simpa only [pow_one] using us)
          right
          refine ⟨eq.trans ?_,high,h⟩
          simpa only [pow_one,mul_one] using e
        | succ j => exact Or.inl (zero (eq.trans (dig_eq_zero_of_lt goodOmega_omegaOne
            (small.trans_le (pow_le_pow' goodOmega_omegaOne (by omega))))))
    · exact Or.inl (zero (by rw [markerArg,dig_W_mul_add,ite_eq_right h,dig_zero_arg]))

/-- Once the numerical gap between two raw arguments is controlled, the
constructor induction handles arbitrary terms, including uncountable products
inside the outermost collapse. -/
theorem strictAt_of_gap {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] {P : Ordinal.{0}} (hP : P ≤ endpoint) (hL : collapse P ≤ limitOrdinal) (key : ℕ → Ordinal.{0})
    (hk : ∀ n > 0, key n ≤ endpoint)
    (step : ∀ n > 0, buchholzSteps.bracket (collapse P) n = collapse (key n))
    (gap : ∀ (t : Term rel) (a : Ordinal.{0}), PrincipalBudget F t a → ∀ n : ℕ, cost t ≤ n →
      termValue F t=collapse a → collapse a < collapse P → collapse a ≠ 0 →
      ShorterAt (collapse P) (cost t) F rel →
      a < key n ∨ collapse a < collapse (key n)) :
    StrictAt (collapse P) F rel := by
  intro t
  induction hsz : cost t using Nat.strong_induction_on generalizing t with
  | ind k rec =>
    have shorter : ShorterAt (collapse P) (cost t) F rel := fun u hu => rec _ (hsz ▸ hu) u rfl
    intro h n hn
    rw [← hsz] at hn
    have hn' := (cost_pos t).trans_le hn
    have hc := (collapse_isLeast (hk n hn')).1
    obtain ⟨e,he⟩ := hc.2.1
    have lower (u : Term rel) (hs : cost u < cost t) (hu : termValue F u < collapse P) :
        termValue F u < ω^e := by
      rw [← he,← step n hn']; exact shorter u hs hu n (hs.le.trans hn)
    rw [step n hn']
    have principal (a : Ordinal.{0}) (info : PrincipalBudget F t a) : termValue F t < collapse (key n) := by
      have actual := info.value.trans (WrittenExtension.agrees_low a (info.value ▸ h.trans_le hL))
      rw [actual] at h ⊢
      by_cases hz : collapse a=0
      · rw [hz]; exact hc.2.2.1.1
      rcases gap t a info n hn actual h hz shorter with hkey|hh
      · apply (collapse_lt_iff hkey (hk n hn')).2
        rcases lt_or_ge (key n) big with hlo|hhi
        · exact (affordable_small (hkey.trans hlo)).2 (hkey.trans ((affordable_small hlo).1 hc.2.2.1))
        · have ep := high_candidate_epsilon hhi hc
          apply (affordable_epsilon (hkey.le.trans (hk n hn')) ep).2
          intro j
          rcases info.digit j with ⟨u,hu,hs⟩ | ⟨hu,_,_⟩
          · rw [← hu,he]
            apply lower u hs
            exact hu.trans_lt (((collapse_isLeast (hkey.le.trans (hk n hn'))).1.2.2.1.2.2.2 j).1.trans h)
          · rw [hu]; exact eps_one_lt ep
      · exact hh
    cases t with
    | row en q d flag c =>
      rw [row_zero_of_countable _ en q d flag c (h.trans (collapse_isLeast hP).1.1)]
      exact hc.2.2.1.1
    | zero => exact hc.2.2.1.1
    | add a b =>
      rw [he]; exact isPrincipal_add_omega0_opow _ (lower a (by simp only [cost]; omega) (le_self_add.trans_lt h))
        (lower b (by simp only [cost]; omega) (le_add_self.trans_lt h))
    | digit e c r =>
      rw [termValue] at h ⊢
      rcases digit_below_big (h.trans (collapse_isLeast hP).1.1) with hz|hz
      · rw [hz,opow_zero,one_mul] at h ⊢
        rw [he]; exact isPrincipal_add_omega0_opow _ (lower c (by simp only [cost]; omega) (le_self_add.trans_lt h))
          (lower r (by simp only [cost]; omega) (le_add_self.trans_lt h))
      · rw [hz,mul_zero,zero_add] at h ⊢
        rw [he]; exact lower r (by simp only [cost]; omega) h
    | theta p => exact principal _ (thetaBudget p)
    | marker en q f => exact principal _ (markerBudget F en q f)

/-- In the interval between two adjacent multiples, the varied digit can
be recovered even when the lower ordinal has additional smaller terms. -/
theorem digit_interval {d : ℕ} {V a c b : Ordinal.{0}} (multiple : big^(d+1) ∣ V)
    (h : V+big^d*a ≤ b) (h' : b < V+big^d*c) (hc : c ≤ big) :
    a ≤ dig big d b ∧ dig big d b < c := by
  have hV : V ≤ b := le_self_add.trans h
  let r := b-V
  have he : V+r=b := Ordinal.add_sub_cancel_of_le hV
  rw [← he,add_le_add_iff_left] at h
  rw [← he,add_lt_add_iff_left] at h'
  obtain ⟨w,hw⟩ := multiple
  rw [← he,hw,dig_mul_add (by omega : d<d+1),dig_of_lt_succ (h'.trans_le (by
    rw [pow_succ]; exact mul_le_mul_right hc _))]
  exact ⟨(mul_le_iff_le_div (pow_ne_zero' goodOmega_omegaOne _)).1 h,
    (lt_mul_iff_div_lt (pow_ne_zero' goodOmega_omegaOne _)).1 h'⟩

theorem digit_at {d : ℕ} {V u : Ordinal.{0}} (multiple : big^(d+1) ∣ V) (hu : u < big) :
    dig big d (V+big^d*u)=u := by
  obtain ⟨w,rfl⟩ := multiple
  rw [dig_mul_add (by omega : d<d+1)]
  simpa only [add_zero] using dig_top goodOmega_omegaOne (k := d) hu (pow_pos' goodOmega_omegaOne d)

theorem affordable_prefix {d : ℕ} {V u b : Ordinal.{0}} (multiple : big^(d+1) ∣ V) (hu : u < big)
    (hv : V+big^d*u ≤ endpoint) (hb : ω^b=b) (hbig : b≤big) (ha : affordable (V+big^d*u) b) : DD big b V := by
  apply (dd_iff_finite_digits goodOmega_omegaOne hb hbig (le_self_add.trans hv)).2
  intro j
  by_cases hj : j < d+1
  · obtain ⟨w,rfl⟩ := multiple
    simpa only [add_zero,dig_zero_arg] using
      ((dig_mul_add (Ω := big) hj w 0).trans_lt (by simpa using eps_pos hb))
  · have hpow := pow_le_pow' goodOmega_omegaOne (le_of_not_gt hj)
    have hsmall : big^d*u < big^j := (by
      rw [pow_succ] at hpow
      exact (mul_lt_mul_of_pos_left hu (pow_pos' goodOmega_omegaOne d)).trans_le hpow)
    have he : dig big j (V+big^d*u) = dig big j V := by
      have hsmall' := hsmall.trans_le (pow_le_pow' goodOmega_omegaOne (Nat.le_succ j))
      rw [dig,(add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _) hsmall').2,
        (add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _) hsmall).1]
      rfl
    rw [← he]; exact (ha.2.2.2 j).1

end
end TreeLean.FDW
