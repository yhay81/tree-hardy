import TreeLean.Proof.PublishedHardySubstitutionNorm

/-! The predecessor and FIX corrections control the entire discarded
constant interval in the Section 9 induction. -/
namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

theorem low_digit {U g : Ordinal.{0}} (mult : big ∣ U) (hg : g<big) : dig big 0 (U+g)=g := by
  obtain ⟨v,rfl⟩ := mult
  rw [dig_zero,Ordinal.mul_add_mod_self,mod_eq_of_lt hg]

theorem unchanged_digit {U g : Ordinal.{0}} {j : ℕ} (hj : 0<j) (hg : g<big) :
    dig big j (U+g) = dig big j U := by
  have low : g<big^j := hg.trans_le (by simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne hj)
  rw [dig,(add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _)
    (low.trans_le (pow_le_pow' goodOmega_omegaOne (Nat.le_succ j)))).2,
    (add_div_mod_of_lt (pow_principal goodOmega_omegaOne _) (pow_ne_zero' goodOmega_omegaOne _) low).1]; rfl

/-- The extra digit inequality is needed when the raw checked argument has
a terminal limit coefficient and the original constant digit was corrected. -/
structure Corrected (U g z : Ordinal.{0}) : Prop where
  tail : ControlsTail U g z
  small : z<big
  digit : g≠0 → ∀ j : ℕ, 0<j → dig big j U ≤ z
  principal : g≠0 → ∃ e : Ordinal.{0}, z=ω^e

theorem corrected_zero (U : Ordinal.{0}) : Corrected U 0 0 :=
  ⟨controls_zero U,Omega_pos goodOmega_omegaOne,fun h => (h rfl).elim,fun h => (h rfl).elim⟩

theorem corrected_pred {U v : Ordinal.{0}} (mult : big ∣ U) (hv : v<big) (hk : U+v ≤ endpoint) :
    Corrected U (v+1) (collapse (U+v)) := by
  let z := collapse (U+v)
  have hc := (collapse_isLeast hk).1
  have last : v<z := low_digit mult hv ▸ (hc.2.2.1.2.2.2 0).1
  refine ⟨⟨succ_le_iff.2 last,?_⟩,hc.1,fun _ j hj => ?_,fun _ => hc.2.1⟩
  · intro a hlo hhi
    obtain ⟨b,rfl⟩ : ∃ b, a=U+b := ⟨_,(Ordinal.add_sub_cancel_of_le hlo).symm⟩
    have hb := lt_succ_iff.1 ((add_lt_add_iff_left U).1 hhi)
    rcases hb.lt_or_eq with hh|rfl
    · have hcmp := (add_lt_add_iff_left U).2 hh
      apply ((collapse_lt_iff hcmp hk).2 _).le
      rcases lt_or_ge (U+v) big with low|high
      · exact (affordable_small (hcmp.trans low)).2 (hcmp.trans ((affordable_small low).1 hc.2.2.1))
      · have ep := high_candidate_epsilon high hc
        have dv := dd_prefix_of_tail (k := 1) (by simpa using mult) (by simpa using hv) hk ep hc.1.le hc.2.2.1
        exact dd_affordable (hcmp.le.trans hk) ep hc.1.le (.add dv (.base (hh.trans last)))
    · exact le_rfl
  · rw [← unchanged_digit (U := U) hj hv]; exact (hc.2.2.1.2.2.2 j).1.le

theorem corrected_fix {U g : Ordinal.{0}} (mult : big ∣ U) (hg : g<big) (hk : U+g ≤ endpoint)
    (h1 : affordable (U+1) g) (hmax : affordable (U+g) (g+1))
    (witness : ∃ a ≤ endpoint, U+g<a ∧ collapse a=g) : Corrected U g g := by
  obtain ⟨v,hv,hh,he⟩ := witness
  have hc := (collapse_isLeast hv).1
  have hbig : big≤v := by
    by_contra! low
    exact ((hh.trans ((affordable_small low).1 hc.2.2.1)).not_ge (he ▸ le_add_self))
  have ep := high_candidate_epsilon hbig hc
  rw [he] at ep
  have hsmall := eps_one_lt ep
  have hpre := dd_prefix_of_tail (k := 1) (by simpa using mult) (by simpa using one_lt_Omega goodOmega_omegaOne)
    (by exact (add_le_add_right hsmall.le U).trans hk) ep hg.le h1
  refine ⟨⟨le_rfl,?_⟩,hg,fun _ j hj => ?_,fun _ => ⟨_,ep.symm⟩⟩
  · intro a hU ha
    obtain ⟨b,rfl⟩ : ∃ b, a=U+b := ⟨_,(Ordinal.add_sub_cancel_of_le hU).symm⟩
    have hb := (add_lt_add_iff_left U).1 ha
    rw [← he]; exact (hc.2.2.2 _ (ha.trans hh) (he ▸
      dd_affordable (ha.le.trans hk) ep hg.le (.add hpre (.base hb)))).le
  · rw [← unchanged_digit (U := U) hj hg]
    exact lt_succ_iff.1 (hmax.2.2.2 j).1

theorem strictAt_corrected_level {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] (q : ℕ) {g z : Ordinal.{0}}
    (tail : Corrected (weight*(q+1 : ℕ)) g z) (hP : weight*(q+1 : ℕ)+g ≤ endpoint)
    (hL : collapse (weight*(q+1 : ℕ)+g) ≤ limitOrdinal)
    (step : ∀ n : ℕ, buchholzSteps.bracket (collapse (weight*(q+1 : ℕ)+g)) n =
      collapse (weight*q+big^n+z)) : StrictAt (collapse (weight*(q+1 : ℕ)+g)) F rel := by
  let U := weight*(q+1 : ℕ)
  let P := U+g
  let K := fun n : ℕ => weight*q+big^n+z
  have hw := W_ne_zero goodOmega_omegaOne
  have small : z < weight := tail.small.trans (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1)
  have bound (n : ℕ) : K n < U := by
    simpa only [K,add_assoc] using (W_mul_add_lt
      (principal_weight (pow_lt_W goodOmega_omegaOne n) small) (Nat.lt_succ_self q))
  have before (n : ℕ) := (bound n).le.trans (le_self_add.trans hP)
  have mult (n : ℕ) (hn : n>0) : big ∣ weight*q+big^n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine ⟨weight*q+big^j,?_⟩
    rw [mul_add,← mul_assoc,← pow_one big,pow_mul_W,pow_one,pow_succ']
  apply strictAt_of_gap hP hL K (fun n _ => before n) (fun n _ => step n)
  intro t a info n hn _ ht nz _
  have hpos := (cost_pos _).trans_le hn
  have hC := (collapse_candidate_or_zero a).resolve_right nz
  have lk := (collapse_isLeast (before n)).1
  have dz : z < collapse (K n) := (low_digit (mult n hpos) tail.small) ▸ (lk.2.2.1.2.2.2 0).1
  by_cases low : a<U
  · left
    exact (level_arg_below low (info.degree.trans_le (pow_le_pow' goodOmega_omegaOne hn))).trans_le le_self_add
  · right
    rcases lt_trichotomy a P with h|h|h
    · exact (tail.tail.2 _ (le_of_not_gt low) h).trans_lt dz
    · exact (ht.ne (congrArg collapse h)).elim
    · by_contra! hle
      have ep := later_epsilon h ht nz
      have aff := dd_affordable hP ep hC.1.le (.add (DD.W_mul goodOmega_omegaOne _) (.base
        ((tail.tail.1.trans_lt dz).trans_le hle)))
      exact ht.not_ge (hC.2.2.2 P h aff).le

end
end TreeLean.FDW
