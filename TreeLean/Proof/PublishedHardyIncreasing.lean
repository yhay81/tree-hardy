import TreeLean.Proof.PublishedHardyInterval

/-! Strict increase with the natural input, including input zero. -/
namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy
noncomputable section

private theorem position_increasing {k : ℕ} {V u v z : Ordinal.{0}} (mult : big^(k+1) ∣ V)
    (huv : u<v) (hv : v<big) (hz : z<big^k) (zb : z<big)
    (top : V+big^k*v+z ≤ endpoint) :
    collapse (V+big^k*u+z) < collapse (V+big^k*v+z) := by
  let R := V+big^k*v+z
  have less : V+big^k*u+z < R := by
    apply lt_of_lt_of_le _ (le_self_add : V+big^k*v ≤ R)
    rw [add_assoc]; apply (add_lt_add_iff_left V).2
    exact ((add_lt_add_iff_left _).2 hz).trans_le (by rw [← mul_succ]; exact mul_le_mul_right (succ_le_iff.2 huv) _)
  apply (collapse_lt_iff less top).2
  have hc := (collapse_isLeast top).1
  rcases lt_or_ge R big with lo|hi
  · exact (affordable_small (less.trans lo)).2 (less.trans ((affordable_small lo).1 hc.2.2.1))
  have ep := high_candidate_epsilon hi hc
  have pre := dd_prefix_of_tail mult (lt_pow_succ_of hv hz) (by rw [← add_assoc]; exact top) ep hc.1.le
    (by rw [← add_assoc]; exact hc.2.2.1)
  have eq : dig big k R=v := by
    obtain ⟨b,hb⟩ := mult
    dsimp only [R]; rw [hb,add_assoc,dig_mul_add (by omega : k<k+1),dig_top goodOmega_omegaOne hv hz]
  have vu := eq ▸ (hc.2.2.1.2.2.2 k).1
  have zlo : z<collapse R := by
    cases k with
    | zero => rw [pow_zero,lt_one_iff] at hz; rw [hz]; exact hc.2.2.1.1
    | succ k =>
      obtain ⟨a,ha⟩ := mult
      have dvd : big ∣ V+big^(k+1)*v := ⟨big^(k+1)*a+big^k*v,by rw [ha,pow_succ' big (k+1),mul_add,mul_assoc,← mul_assoc big _ v,← pow_succ']⟩
      exact low_digit dvd zb ▸ (hc.2.2.1.2.2.2 0).1
  exact dd_affordable (less.le.trans top) ep hc.1.le (.add (.add pre (DD.pow_mul goodOmega_omegaOne _ (huv.trans vu))) (.base zlo))

private theorem level_increasing (q n : ℕ) {z : Ordinal.{0}} (hz : z<big) :
    collapse (weight*q+big^n+z) < collapse (weight*q+big^(n+1)+z) := by
  have hpow : big ≤ big^(n+1) := by simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (Nat.zero_lt_succ _)
  have bigW : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  have hk : weight*q+big^(n+1)+z ≤ endpoint := by
    rw [add_assoc]; exact (W_mul_add_lt_omega (principal_weight (pow_lt_W goodOmega_omegaOne _) (hz.trans bigW))).le
  have hd : weight*q+big^n+z < weight*q+big^(n+1)+z := by
    apply lt_of_lt_of_le _ (le_self_add : weight*q+big^(n+1) ≤ _)
    rw [add_assoc]; exact (add_lt_add_iff_left _).2 (pow_principal goodOmega_omegaOne _
      (pow_lt_pow' goodOmega_omegaOne (Nat.lt_succ_self n)) (hz.trans_le hpow))
  have hc := (collapse_isLeast hk).1
  have ep := high_candidate_epsilon ((hpow.trans le_add_self).trans le_self_add) hc
  have mult : big ∣ weight*q+big^(n+1) := ⟨weight*q+big^n,by rw [mul_add,← mul_assoc,
    ← pow_one big,pow_mul_W,pow_one,pow_succ']⟩
  have zlo := low_digit mult hz ▸ (hc.2.2.1.2.2.2 0).1
  exact (collapse_lt_iff hd hk).2 (dd_affordable (hd.le.trans hk) ep hc.1.le (.add (.add
    (DD.W_mul goodOmega_omegaOne _) (by simpa using DD.pow_mul goodOmega_omegaOne n (eps_one_lt ep))) (.base zlo)))

private theorem upper_increasing (s : LimitSteps) {q A g z} (hn : Normal (.phi q A g)) (hl : IsSuccLimit (raw (.phi q A g)))
    (cr : Correction q A g z) (below : z<raw (.phi q A g)) (g_le : raw g≤z)
    (ih : ∀ a < raw (.phi q A g), IsSuccLimit a → StrictMono (s.bracket a))
    (tail : PolynomialTail A) (n : ℕ) :
    (upperPart s q n A g hn z cr tail).1 < (upperPart s q (n+1) A g hn z cr tail).1 := by
  have zb := below.trans ((raw_below _).trans top_lt_big)
  cases tail with
  | empty d =>
    by_cases hq : 0<q
    · simp only [upperPart,dite_eq_left hq]; exact level_increasing _ _ zb
    · obtain rfl : q=0 := by omega
      have pos : 0<z := by
        by_contra! h
        have eg := le_zero_iff.1 (g_le.trans h)
        have empty (k : ℕ) : pack (List.replicate k 0++[(0 : Ordinal.{0})])=0 := by
          induction k with
          | zero => simp [pack]
          | succ k ih => simpa only [List.replicate_succ,List.cons_append,pack,mul_zero,zero_add] using ih
        have eq : raw (.phi 0 (List.replicate d .zero) g)=1 := by
          simp only [raw,List.map_replicate,eg,empty,Nat.cast_zero,mul_zero,zero_add,collapse_zero]
        rw [eq] at hl; exact hl.isSuccPrelimit 0 (by simpa using covBy_succ (0 : Ordinal.{0}))
      simp only [upperPart,dite_eq_right hq]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self n) pos
  | digit P c d hne =>
    by_cases hp : ∃ v, raw c=v+1
    · let V := highPart q (d+2) (P.map raw)+big^(d+1)*hp.choose
      have mult : big^(d+1) ∣ V := by
        obtain ⟨a,ha⟩ := prefix_multiple q (d+2) (P.map raw)
        exact ⟨big*a+hp.choose,by simp only [V,ha,pow_succ big (d+1),mul_add,mul_assoc]⟩
      let f := fun j : ℕ => (iterValue q d P hp.choose)^[j] z
      have vals (j : ℕ) : (upperPart s q j _ g hn z cr (.digit P c d hne)).1=f j := by
        simp only [upperPart,dite_eq_left hp,f]
      have fs (j : ℕ) : f j<big := (vals j ▸ upperPart_lt s q j _ g hn z cr below (.digit P c d hne)).trans ((raw_below _).trans top_lt_big)
      rw [vals,vals]
      have eq : f (n+1)=collapse (V+big^d*f n) := by simp only [f,Function.iterate_succ_apply',iter_position,V]
      rw [eq]
      have hb : V+big^d*f n ≤ endpoint := by
        have less : V+big^d*f n < V+big^(d+1) := (add_lt_add_iff_left _).2 (by
          rw [pow_succ]; exact mul_lt_mul_of_pos_left (fs n) (pow_pos' goodOmega_omegaOne _))
        have top := (Codes.below q (small (l := (P++c::List.replicate d VT.zero)++[g]))).le
        change arg q (P++c::List.replicate d .zero) g ≤ endpoint at top
        rw [arg_position,hp.choose_spec,mul_add,mul_one,← add_assoc] at top
        exact less.le.trans (le_self_add.trans top)
      exact (digit_at mult (fs n)).symm.trans_lt ((collapse_isLeast hb).1.2.2.1.2.2.2 d).1
    · have ht := hn
      rw [Normal] at ht
      have cb := (raw_below c).trans top_lt_big
      have lim : IsSuccLimit (raw c) := by
        rcases zero_or_succ_or_isSuccLimit (raw c) with h|⟨v,h⟩|h
        · exact ((positive (ht.1 c (by simp)) hne).1.ne' h).elim
        · exact (hp ⟨v,h.symm⟩).elim
        · exact h
      have mono := ih _ (coefficient_lt (by simp)) lim (Nat.lt_succ_self n)
      have cmp (w : Ordinal.{0}) (hw : w<big) :
          collapse (polyValue q (P.map raw++s.bracket (raw c) n::List.replicate d 0) w) <
          collapse (polyValue q (P.map raw++s.bracket (raw c) (n+1)::List.replicate d 0) w) := by
        have smallV := (s.lt _ lim (n+1)).trans cb
        rw [prefix_value,prefix_value]
        have bound : w<big^(d+1) := hw.trans_le (by simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (show 1≤d+1 by omega))
        apply position_increasing (prefix_multiple ..) mono smallV bound hw
        · rw [← prefix_value]
          apply le_of_lt; apply Codes.below
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
          intro v h
          rcases h with (hv|rfl|hz)|rfl
          · exact small v hv
          · exact smallV
          · exact (List.mem_replicate.1 hz).2 ▸ Omega_pos goodOmega_omegaOne
          · exact hw
      simp only [upperPart,dite_eq_right hp]
      split <;> first | exact cmp _ cb | exact cmp _ zb

theorem principalOutput_increasing (s : LimitSteps) {q A g} (hn : Normal (.phi q A g)) (hl : IsSuccLimit (raw (.phi q A g)))
    (ih : ∀ a < raw (.phi q A g), IsSuccLimit a → StrictMono (s.bracket a)) :
    StrictMono (fun n => (principalOutput s q A g hn n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let U := highPart q 1 (A.map raw)
  have key : arg q A g=U+raw g := by rw [poly_arg,highPart_const]
  have bound := (Codes.below q (small (l := A++[g])))
  change arg q A g < endpoint at bound
  have hg := hn
  rw [Normal] at hg
  have gb := (raw_below g).trans top_lt_big
  by_cases hp : ∃ v, raw g=v+1
  · simp only [principalOutput,dite_eq_left hp]
    have hv := (lt_add_one _).trans_eq hp.choose_spec.symm
    have ek := ((add_lt_add_iff_left U).2 hv).trans (key ▸ bound)
    apply upper_increasing s hn hl _ (last_lt hv) _ ih
    have mult := prefix_multiple q 1 (A.map raw)
    have hh := (corrected_pred (by simpa only [pow_one] using mult) (hv.trans gb) ek.le).tail.1
    rw [highPart_const]; exact hp.choose_spec.trans_le hh
  · by_cases gz : g=.zero
    · simp only [principalOutput,dite_eq_right hp,dite_eq_left gz]
      apply upper_increasing s hn hl _ (raw_candidate ..).2.2.1.1 _ ih
      simp only [gz,raw,le_refl]
    · have lim : IsSuccLimit (raw g) := by
        rcases zero_or_succ_or_isSuccLimit (raw g) with h|⟨a,h⟩|h
        · exact ((positive hg.2 gz).1.ne' h).elim
        · exact (hp ⟨a,h.symm⟩).elim
        · exact h
      by_cases fx : fixTest (arg q A g) (polyValue q (A.map raw) 1) g
      · simp only [principalOutput,dite_eq_right hp,dite_eq_right gz,dite_eq_left fx]
        exact upper_increasing s hn hl _ (coefficient_lt (by simp)) le_rfl ih _ _
      · simp only [principalOutput,dite_eq_right hp,dite_eq_right gz,dite_eq_right fx]
        simp only [add_zero,highPart_const]
        have sm := (s.lt _ lim (n+1)).trans gb
        have top : U+s.bracket (raw g) (n+1) ≤ endpoint :=
          (((add_lt_add_iff_left U).2 (s.lt _ lim _)).trans (key ▸ bound)).le
        have h := position_increasing (k := 0) (V := U) (z := 0) (by simpa using prefix_multiple q 1 (A.map raw))
          (ih _ (coefficient_lt (by simp)) lim (Nat.lt_succ_self n)) sm (by simp) (Omega_pos goodOmega_omegaOne) (by simpa using top)
        simpa only [pow_zero,one_mul,add_zero] using h

theorem buchholz_increasing {a : Ordinal.{0}} (ha : a≤limitOrdinal) (hl : IsSuccLimit a) :
    StrictMono (buchholzSteps.bracket a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases ha.lt_or_eq with ha|rfl
    · obtain ⟨t,ht,rfl⟩ := exists_normal_name ha
      cases t with
      | zero => exact (hl.ne_bot (by simp [raw])).elim
      | add p r =>
        have hs := ht
        rw [Normal] at hs
        rw [raw,isSuccLimit_add_iff] at hl
        have lim := hl.resolve_right (fun h => (positive hs.2.2.1 hs.2.2.2.1).1.ne' h.1)
        intro m n h
        simp only [raw,buchholz_sum p r ht lim]
        exact (add_lt_add_iff_left _).2 (ih _ (right_lt ht) (raw_below _).le lim h)
      | phi q A g =>
        intro i j hij
        rw [buchholz_principal _ _ _ ht hl,buchholz_principal _ _ _ ht hl]
        exact principalOutput_increasing buchholzSteps ht hl (fun a h => ih a h (h.trans ha).le) hij
    · apply strictMono_nat_of_lt_succ
      intro n
      rw [buchholz_top,buchholz_top]
      have hb : weight*(n+1 : ℕ) ≤ endpoint := mul_le_mul_right (natCast_lt_omega0 _).le _
      apply (collapse_lt_iff (mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self n) (opow_pos _ (Omega_pos goodOmega_omegaOne))) hb).2
      have ep : ω^collapse (weight*(n+1 : ℕ))=collapse (weight*(n+1 : ℕ)) := by rw [collapse_level]; exact levelBase_eps _ _
      exact dd_affordable (mul_le_mul_right (natCast_lt_omega0 _).le _) ep (collapse_isLeast hb).1.1.le (DD.W_mul goodOmega_omegaOne _)

end
end TreeLean.FDW.Codes
