import TreeLean.Proof.PublishedHardyFixNorm

/-! Regularity for the complete principal output selector of Section 6. -/
namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy
noncomputable section
open Classical

private theorem copies_regular {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] {g z : Ordinal.{0}} (hg : g<big) (hl : IsSuccLimit (collapse g))
    (corr : Corrected 0 g z) (step : ∀ n : ℕ, buchholzSteps.bracket (collapse g) n=z*n) :
    StrictAt (collapse g) F rel := by
  have ng : g≠0 := by rintro rfl; rw [collapse_zero] at hl; exact hl.isSuccPrelimit 0 (by simpa using covBy_succ (0 : Ordinal.{0}))
  obtain ⟨e,he⟩ := corr.principal ng
  have hp : z < z*ω := by simpa only [mul_one] using
    (mul_lt_mul_iff_right₀ (he ▸ opow_pos e omega0_pos)).2 one_lt_omega0
  have hb : collapse g ≤ z*ω := by
    apply (small_spec hg).2
    refine ⟨?_,⟨e+1,by rw [he,opow_add_one]⟩,(affordable_small hg).2 (corr.tail.1.trans_lt hp),?_⟩
    · rw [he,← opow_add_one]; exact eps_opow_lt goodOmega_omegaOne.opow_eq (add_one_lt_of_limit (Omega_limit goodOmega_omegaOne)
        ((right_le_opow e one_lt_omega0).trans_lt (he ▸ corr.small)))
    · intro a ha _
      exact (corr.tail.2 a zero_le (by simpa using ha)).trans_lt hp
  intro t ht n hn
  rw [step,he] at *
  exact (written_copies_strict e t (ht.trans (small_spec hg).1.1) (ht.trans_le hb)).trans_le
    (mul_le_mul_right (by exact_mod_cast hn) _)

private theorem upper_regular {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] {q A g z} (hn : Normal (.phi q A g)) (hl : IsSuccLimit (raw (.phi q A g)))
    (ih : ∀ a < raw (.phi q A g), IsSuccLimit a → StrictAt a F rel) (cr : Correction q A g z)
    (corr : Corrected (highPart q 1 (A.map raw)) (raw g) z) (tail : PolynomialTail A)
    (eq : ∀ n, buchholzSteps.bracket (raw (.phi q A g)) n = (upperPart buchholzSteps q n A g hn z cr tail).1) :
    StrictAt (raw (.phi q A g)) F rel := by
  cases tail with
  | empty d =>
    have U : highPart q 1 ((List.replicate d VT.zero).map raw)=weight*q := by
      have h (k : ℕ) : pack (List.replicate k 0)=0 := by
        induction k with
        | zero => rfl
        | succ k ih => simp only [List.replicate_succ,pack,mul_zero,zero_add,ih]
      simp only [highPart,List.map_replicate,show raw .zero=0 by rw [raw],h,mul_zero,add_zero]
    have key : arg q (List.replicate d .zero) g=weight*q+raw g := by rw [poly_arg,highPart_const,U]
    have he : raw (.phi q (List.replicate d .zero) g)=collapse (weight*q+raw g) := by rw [raw_phi,key]
    rw [U] at corr
    rw [he] at hl ⊢
    cases q with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,zero_add] at he corr hl ⊢
      apply copies_regular ((raw_below _).trans top_lt_big) hl corr
      intro n; rw [← he,eq]; simp [upperPart]
    | succ q =>
      apply strictAt_corrected_level q corr (key ▸ (below _ small).le) (he ▸ (raw_below _).le)
      intro n; rw [← he,eq]; simp [upperPart]
  | digit P c d hne =>
    let V := highPart q (d+2) (P.map raw)
    let U := V+big^(d+1)*raw c
    let W := U+raw g
    have hkey : arg q (P++c::List.replicate d .zero) g=W := arg_position ..
    have hU : highPart q 1 ((P++c::List.replicate d VT.zero).map raw)=U := by
      have h := arg_position q d P c .zero
      rwa [poly_arg,highPart_const,raw,add_zero,add_zero] at h
    have he : raw (.phi q (P++c::List.replicate d .zero) g)=collapse W := by rw [raw_phi,hkey]
    have bound : W<endpoint := hkey ▸ below _ small
    have hmult : big^(d+2) ∣ V := prefix_multiple ..
    have hnorm := hn
    rw [Normal] at hnorm
    have hc := hnorm.1 c (by simp)
    have nonzero := (positive hc hne).1.ne'
    have cb := (raw_below c).trans top_lt_big
    rw [hU] at corr
    rw [he] at hl ⊢
    by_cases succ : ∃ v, raw c=v+1
    · let v := succ.choose
      let B := V+big^(d+1)*v
      have ueq : U=B+big^(d+1) := by simp only [U,B,show raw c=v+1 from succ.choose_spec,mul_add,mul_one,add_assoc]
      have mult : big^(d+1) ∣ B := by
        obtain ⟨a,ha⟩ := hmult
        exact ⟨big*a+v,by simp only [B,ha,pow_succ big (d+1),mul_add,mul_assoc]⟩
      have seq (n : ℕ) : buchholzSteps.bracket (collapse W) n = (iterValue q d P v)^[n] z := by
        rw [← he,eq]; simp only [upperPart,dite_eq_left succ,v]
      change StrictAt (collapse (U+raw g)) F rel
      rw [ueq]
      apply strictAt_iteration mult (ueq ▸ bound.le) (ueq ▸ he ▸ (raw_below _).le) (ueq ▸ hl) (ueq ▸ corr.tail)
      · simpa only [← ueq,Function.iterate_zero_apply] using seq 0
      · intro n
        rw [← ueq]
        change buchholzSteps.bracket (collapse W) (n+1)=collapse (B+big^d*buchholzSteps.bracket (collapse W) n)
        rw [seq,seq,Function.iterate_succ_apply',iter_position]
    · have lim : IsSuccLimit (raw c) := by
        rcases zero_or_succ_or_isSuccLimit (raw c) with h|⟨a,h⟩|h
        · exact (nonzero h).elim
        · exact (succ ⟨a,h.symm⟩).elim
        · exact h
      have sm := ih (raw c) (coefficient_lt (by simp)) lim
      let one := polyValue q (P.map raw++1::List.replicate d 0) 0
      have oneEq : one=V+big^(d+1) := by simp only [one,prefix_value,mul_one,add_zero,V]
      let test := fixTest (arg q (P++c::List.replicate d .zero) g) one c
      have big_le : big ≤ big^(d+1) := by simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1≤d+1 by omega)
      have applyRule (w : Ordinal.{0}) (ct : ControlsTail U (raw g) w) (wb : w<big)
          (f : ∀ a > W, collapse a=raw c → affordable (V+big^(d+1)) (raw c) → raw c≤w)
          (eqn : ∀ n, buchholzSteps.bracket (collapse W) n =
            collapse (V+big^(d+1)*buchholzSteps.bracket (raw c) n+w)) : StrictAt (collapse W) F rel :=
        strictAt_substitution hmult cb lim sm ct wb (wb.trans_le big_le) bound.le (he ▸ (raw_below _).le) eqn f
      by_cases hfix : g=.zero ∧ test
      · apply applyRule (raw c) (by rw [hfix.1,raw]; exact ⟨zero_le,fun _ h e => ((add_zero U ▸ e).not_ge h).elim⟩)
          cb (fun _ _ _ _ => le_rfl)
        intro n; rw [← he,eq]
        dsimp only [test,one] at hfix
        simp only [upperPart,dite_eq_right succ,dite_eq_left hfix]
        rw [prefix_value]
      · apply applyRule z corr.tail corr.small
        · intro a ha hw haff
          by_cases gz : g=.zero
          · have hw0 : W=V+big^(d+1)*raw c := by simp only [W,U,gz,raw,add_zero]
            exact (hfix ⟨gz,by
              change fixTest _ one c
              rw [hkey,hw0,oneEq]
              exact position_fix hmult hc (hw0 ▸ bound) (hw0 ▸ ha) hw nonzero haff⟩).elim
          · have g0 : raw g ≠ 0 := (positive hnorm.2 gz).1.ne'
            exact digit_at hmult cb ▸ corr.digit g0 (d+1) (Nat.zero_lt_succ d)
        · intro n; rw [← he,eq]
          dsimp only [test,one] at hfix
          simp only [upperPart,dite_eq_right succ,dite_eq_right hfix]
          rw [prefix_value]

theorem principal_regular {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] (q : ℕ) (A : List VT) (g : VT) (hn : Normal (.phi q A g))
    (hl : IsSuccLimit (raw (.phi q A g)))
    (ih : ∀ a < raw (.phi q A g), IsSuccLimit a → StrictAt a F rel) : StrictAt (raw (.phi q A g)) F rel := by
  let U := highPart q 1 (A.map raw)
  let P := arg q A g
  have key : P=U+raw g := by rw [show P=arg q A g from rfl,poly_arg,highPart_const]
  have bound : P<endpoint := below _ small
  have gb := (raw_below g).trans top_lt_big
  have mult : big ∣ U := by simpa only [pow_one] using prefix_multiple q 1 (A.map raw)
  have hg := hn
  rw [Normal] at hg
  have useUpper {z : Ordinal.{0}} (cr : Correction q A g z) (cor : Corrected U (raw g) z)
      (rule : ∀ n, (principalOutput buchholzSteps q A g hn n).1 =
        (upperPart buchholzSteps q n A g hn z cr (polynomialTail A)).1) : StrictAt (raw (.phi q A g)) F rel :=
    upper_regular hn hl ih cr cor (polynomialTail A) (fun n => (buchholz_principal _ _ _ hn hl n).trans (rule n))
  by_cases hp : ∃ v, raw g=v+1
  · have hv : hp.choose < raw g := (lt_add_one _).trans_eq hp.choose_spec.symm
    have hb := ((add_lt_add_iff_left U).2 hv).trans (key ▸ bound)
    apply useUpper (.pred hp.choose_spec)
    · rw [highPart_const]
      exact (congrArg (fun b => Corrected U b (collapse (U+hp.choose))) hp.choose_spec).mpr (corrected_pred mult (hv.trans gb) hb.le)
    · intro n; simp only [principalOutput,dite_eq_left hp]
  · by_cases gz : g=.zero
    · apply useUpper .zero
      · rw [gz,raw]; exact corrected_zero U
      · intro n; simp only [principalOutput,dite_eq_right hp,dite_eq_left gz]
    · have lim : IsSuccLimit (raw g) := by
        rcases zero_or_succ_or_isSuccLimit (raw g) with h|⟨a,h⟩|h
        · exact ((positive hg.2 gz).1.ne' h).elim
        · exact (hp ⟨a,h.symm⟩).elim
        · exact h
      by_cases fx : fixTest P (polyValue q (A.map raw) 1) g
      · apply useUpper (.digit (by simp : g ∈ A++[g]))
        · obtain ⟨h1,_,hm,hw⟩ := (fixTest_iff g hg.2 _ _).1 fx
          rw [key] at hm hw
          rw [highPart_const] at h1
          exact corrected_fix mult gb (key ▸ bound.le) h1 hm hw
        · intro n; dsimp only [P] at fx
          simp only [principalOutput,dite_eq_right hp,dite_eq_right gz,dite_eq_left fx]
      · have sub := ih _ (coefficient_lt (by simp : g ∈ A++[g])) lim
        have hg0 := (positive hg.2 gz).1.ne'
        have he : raw (.phi q A g)=collapse (U+raw g) := by rw [raw_phi,← key]
        rw [he]
        have shape : U+big^0*raw g+0 = P := by simp only [pow_zero,one_mul,add_zero,key]
        rw [← key,← shape]
        apply strictAt_substitution (d := 0) (V := U) (c := raw g) (g := 0) (z := 0)
          (by simpa using mult) gb lim sub (controls_zero _) (Omega_pos goodOmega_omegaOne) (by simp)
          (shape ▸ bound.le) (by rw [shape,key,← he]; exact (raw_below _).le)
        · intro n
          rw [shape,show collapse P=raw (.phi q A g) by rw [raw_phi],buchholz_principal _ _ _ hn hl]
          dsimp only [P] at fx
          simp only [principalOutput,dite_eq_right hp,dite_eq_right gz,dite_eq_right fx]
          simp only [add_zero,highPart_const,pow_zero,one_mul,U]
        · intro a ha hw haff
          apply (fx _).elim
          rw [highPart_const,← shape,add_zero]
          have test := position_fix (k := 0) (by simpa using mult) hg.2
            (by simpa only [pow_zero,one_mul,key] using bound) (by simpa only [add_zero] using ha) hw hg0 haff
          simpa only [pow_zero] using test

end
end TreeLean.FDW.Codes
