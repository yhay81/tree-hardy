import TreeLean.Proof.PublishedHardyIteratedNorm

/-! The norm induction at a countable terminal coefficient of any finite
positive power (and at the constant coefficient). -/
namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

theorem dd_prefix_of_tail {k : ℕ} {V r b : Ordinal.{0}} (mult : big^k ∣ V) (hr : r < big^k)
    (hP : V+r ≤ endpoint) (he : ω^b=b) (hb : b≤big) (ha : affordable (V+r) b) : DD big b V := by
  apply (dd_iff_finite_digits goodOmega_omegaOne he hb (le_self_add.trans hP)).2
  intro j
  by_cases hj : j < k
  · obtain ⟨w,rfl⟩ := mult
    simpa only [add_zero,dig_zero_arg] using ((dig_mul_add (Ω := big) hj w 0).trans_lt (by simpa using eps_pos he))
  · have hsmall := hr.trans_le (pow_le_pow' goodOmega_omegaOne (le_of_not_gt hj))
    have hh : dig big j (V+r) = dig big j V := by
      rw [dig,(add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _)
        (hsmall.trans_le (pow_le_pow' goodOmega_omegaOne (Nat.le_succ j)))).2,
        (add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _) hsmall).1]
      rfl
    rw [← hh]; exact (ha.2.2.2 j).1

theorem later_epsilon {P a : Ordinal.{0}} (ha : P < a) (h : collapse a < collapse P) (nz : collapse a≠0) :
    ω^collapse a = collapse a := by
  have hc := (collapse_candidate_or_zero a).resolve_right nz
  by_cases hi : big ≤ a
  · exact high_candidate_epsilon hi hc
  · have hlo := lt_of_not_ge hi
    exact (h.not_ge (hc.2.2.2 _ ha ((affordable_small (ha.trans hlo)).2
      (ha.trans ((affordable_small hlo).1 hc.2.2.1)))).le).elim

theorem dd_affordable {a b : Ordinal.{0}} (ha : a ≤ endpoint) (he : ω^b=b) (hb : b≤big) (h : DD big b a) :
    affordable a b := (affordable_epsilon ha he).2 (dig_lt_of_DD goodOmega_omegaOne he hb h)

/-- The last hypothesis describes the FIX test at the distinguished digit.
A larger collapse having exactly that value forces the correction, if the
other digits are affordable. -/
theorem strictAt_substitution {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] {d : ℕ} {V c g z : Ordinal.{0}} (mult : big^(d+1) ∣ V)
    (hc : c<big) (lim : IsSuccLimit c) (smaller : StrictAt c F rel)
    (tail : ControlsTail (V+big^d*c) g z) (hzb : z < big) (hz : z < big^d)
    (hP : V+big^d*c+g ≤ endpoint)
    (hL : collapse (V+big^d*c+g) ≤ limitOrdinal)
    (step : ∀ n, buchholzSteps.bracket (collapse (V+big^d*c+g)) n =
      collapse (V+big^d*buchholzSteps.bracket c n+z))
    (fix : ∀ a > V+big^d*c+g, collapse a=c → affordable (V+big^d) c → c ≤ z) :
    StrictAt (collapse (V+big^d*c+g)) F rel := by
  let U := V+big^d*c
  let P := U+g
  let f := buchholzSteps.bracket c
  let K := fun n => V+big^d*f n+z
  have hU : U≤P := le_self_add
  have fs (n : ℕ) : f n<c := buchholzSteps.lt _ lim n
  have small (n : ℕ) : big^d*f n+z < big^(d+1) := lt_pow_succ_of ((fs n).trans hc) hz
  have before (n : ℕ) : K n<U := by
    rw [show K n=V+(big^d*f n+z) by simp [K,add_assoc]]
    apply (add_lt_add_iff_left V).2
    exact ((add_lt_add_iff_left _).2 hz).trans_le (by rw [← mul_succ]; exact mul_le_mul_right (succ_le_iff.2 (fs n)) _)
  have hK (n : ℕ) := (before n).le.trans (hU.trans hP)
  have dz (n : ℕ) : z < collapse (K n) := by
    by_cases hd : d=0
    · subst d
      rw [pow_zero,lt_one_iff] at hz
      rw [hz]; exact (collapse_isLeast (hK n)).1.2.2.1.1
    · -- z is the final countable correction.
      have hdiv : big ∣ V+big^d*f n := by
          have hpow {k : ℕ} (hk : 0<k) : big ∣ big^k := by
            obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
            exact ⟨big^m,pow_succ' ..⟩
          obtain ⟨b,hb⟩ := (hpow (Nat.zero_lt_succ d)).trans mult
          obtain ⟨a,ha⟩ := hpow (Nat.pos_of_ne_zero hd)
          exact ⟨b+a*f n,by rw [mul_add,hb,← mul_assoc,← ha]⟩
      obtain ⟨b,hb⟩ := hdiv
      have eg : dig big 0 (K n)=z := by dsimp only [K]; rw [hb,dig_zero,Ordinal.mul_add_mod_self,mod_eq_of_lt hzb]
      exact eg ▸ ((collapse_isLeast (hK n)).1.2.2.1.2.2.2 0).1
  apply strictAt_of_gap hP hL K (fun n _ => hK n) (fun n _ => step n)
  intro t a info n hn actual ht nz shorter
  have hC := (collapse_candidate_or_zero a).resolve_right nz
  by_cases below : a<U
  · left; by_contra! lower
    have inGap := digit_interval mult (le_self_add.trans lower : V+big^d*f n ≤ a) below hc.le
    rcases info.digit d with ⟨v,hv,hs⟩ | ⟨hv,_,one⟩
    · have hit := smaller v (hv.trans_lt inGap.2) n (hs.le.trans hn)
      exact inGap.1.not_gt (hv ▸ hit)
    · have unit : termValue F (.theta (.zero : Term rel))=1 := one
      have hit := smaller (.theta .zero) (unit.trans_lt (hv ▸ inGap.2)) n (info.two.trans hn)
      exact inGap.1.not_gt (hv ▸ unit ▸ hit)
  · right
    rcases lt_trichotomy a P with h|h|h
    · exact (tail.2 a (le_of_not_gt below) h).trans_lt (dz n)
    · exact (ht.ne (congrArg collapse h)).elim
    · by_contra! hle
      let b := collapse a
      have ep := later_epsilon h ht nz
      have aff := affordable_mono (collapse_isLeast (hK n)).1.2.2.1 hle
      have hv : DD big b V := dd_prefix_of_tail mult (small n) (by rw [← add_assoc]; exact hK n)
        ep hC.1.le (by rw [← add_assoc]; exact aff)
      have h1 : V+big^d ≤ endpoint := by
        have hpos : (1 : Ordinal.{0}) ≤ c := one_le_iff_pos.2 lim.bot_lt
        exact (add_le_add_right (by simpa using mul_le_mul_right hpos (big^d)) V).trans (hU.trans hP)
      have haff1 : affordable (V+big^d) b := dd_affordable h1 ep hC.1.le
        (.add hv (by simpa only [mul_one] using DD.pow_mul goodOmega_omegaOne d (eps_one_lt ep)))
      have hfc : f n < b := by
        have he : dig big d (K n)=f n := by
          obtain ⟨w,hw⟩ := mult
          dsimp only [K]; rw [hw,add_assoc,dig_mul_add (by omega : d<d+1),dig_top goodOmega_omegaOne ((fs n).trans hc) hz]
        exact he ▸ (aff.2.2.2 d).1
      have hcb : c < b := by
        rcases lt_trichotomy c b with hlt|eq|hlt
        · exact hlt
        · exact (fix a h eq.symm (by rwa [eq])).trans_lt ((dz n).trans_le hle)
        · exact ((smaller t (actual.trans_lt hlt) n hn).not_ge (hfc.le.trans_eq actual.symm)).elim
      have gSmall := (tail.1.trans_lt (dz n)).trans_le hle
      exact ht.not_ge (hC.2.2.2 P h (dd_affordable hP ep hC.1.le
        (.add (.add hv (DD.pow_mul goodOmega_omegaOne d hcb)) (.base gSmall)))).le

end
end TreeLean.FDW
