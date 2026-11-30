import TreeLean.Proof.PublishedHardyPolynomial

/-! Strict decrease of the actual FDW polynomial selector. Only the recursive
calls on countable coefficients require previously established descent. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section

theorem poly_arg (q : ℕ) (A : List VT) (g : VT) :
    arg q A g = polyValue q (A.map raw) (raw g) := by simp [arg,polyValue]

private theorem collapse_poly_lt {q A g} {m : ℕ} {l} (hk : weight*m+pack l < arg q A g)
    (h : ∀ v ∈ l, v < raw (.phi q A g)) : collapse (weight*m+pack l) < raw (.phi q A g) := by
  have hc := raw_candidate q A g
  rw [raw_phi]
  apply (collapse_lt_iff hk (below q small).le).2
  rw [← raw_phi]
  rcases lt_or_ge (arg q A g) big with hlo | hhi
  · exact (affordable_small (hk.trans hlo)).2 (hk.trans ((affordable_small hlo).1 hc.2.2.1))
  · exact affordable_poly m h (high_candidate_epsilon hhi hc) hc.1.le

theorem last_lt {q A g u} (hu : u < raw g) :
    collapse (polyValue q (A.map raw) u) < raw (.phi q A g) := by
  apply collapse_poly_lt
  · rw [poly_arg]; exact (add_lt_add_iff_left _).2 (pack_prefix _ [] [] u (raw g) hu rfl (by simp))
  · intro w hw; rcases List.mem_append.1 hw with h | h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.1 h
      exact coefficient_lt (List.mem_append_left _ ht)
    · obtain rfl := List.mem_singleton.1 h
      exact hu.trans (coefficient_lt (by simp))

private theorem finite_copies_lt {q A g z} (hz : z < raw (.phi q A g)) (x : ℕ) :
    z*x < raw (.phi q A g) := by
  obtain ⟨e,he⟩ := (raw_candidate q A g).2.1
  rw [he] at hz ⊢
  induction x with
  | zero => simpa using opow_pos e omega0_pos
  | succ x ih => rw [Nat.cast_succ,mul_add,mul_one]; exact isPrincipal_add_omega0_opow e ih hz

private theorem coefficient_step_lt {q P c d g z u} (hu : u < raw c)
    (hz : z < raw (parent q d P c g)) :
    collapse (polyValue q (P.map raw++u::List.replicate d 0) z) < raw (parent q d P c g) := by
  let t := parent q d P c g
  have hc : raw c < raw t := coefficient_lt (by simp)
  have hb := (raw_candidate q (P++c::List.replicate d .zero) g).1
  have h0 : 0 < raw t := (raw_candidate ..).2.2.1.1
  have sm : ∀ w ∈ List.replicate d (0 : Ordinal.{0})++[z], w < big := by
    intro w hw; rcases List.mem_append.1 hw with h | h
    · obtain rfl := List.eq_of_mem_replicate h; exact Omega_pos goodOmega_omegaOne
    · obtain rfl := List.mem_singleton.1 h; exact hz.trans hb
  apply collapse_poly_lt
  · simp only [poly_arg,polyValue,List.map_append,List.map_cons,List.map_replicate,
      show raw VT.zero = 0 by rw [raw],List.append_assoc,List.cons_append]
    apply (add_lt_add_iff_left _).2
    exact pack_prefix _ _ _ _ _ hu (by simp) sm
  · intro w hw
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with (hp|rfl|hd)|rfl
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hp
      exact coefficient_lt (List.mem_append_left _ (List.mem_append_left _ ha))
    · exact hu.trans hc
    · obtain rfl := List.eq_of_mem_replicate hd; exact h0
    · exact hz

private theorem level_step_lt {q A g z} (hq : 0 < q) (hz : z < raw (.phi q A g)) (x : ℕ) :
    collapse (weight*(q-1 : ℕ)+big^x+z) < raw (.phi q A g) := by
  have hc := raw_candidate q A g
  have e : q-1+1=q := by omega
  have hbig : big ≤ arg q A g := by
    simpa only [argument,arg,e] using argument_ge_big (q-1) ((A++[g]).map raw)
  have he := high_candidate_epsilon hbig hc
  have hw : big ≤ weight := by simpa only [weight,pow_one] using (pow_lt_W goodOmega_omegaOne 1).le
  have hp : IsPrincipal (·+·) weight := by
    change IsPrincipal (·+·) (omegaOne^ω)
    rw [← goodOmega_omegaOne.opow_eq,← opow_mul]
    exact isPrincipal_add_omega0_opow _
  have hr := hp (pow_lt_W goodOmega_omegaOne x) (hz.trans_le (hc.1.le.trans hw))
  have hk : weight*(q-1 : ℕ)+big^x+z < arg q A g := by
    rw [add_assoc]; exact (W_mul_add_lt hr (show q-1 < q by omega)).trans_le le_self_add
  rw [raw_phi]
  apply (collapse_lt_iff hk (below q small).le).2
  rw [← raw_phi]
  apply (affordable_epsilon (hk.le.trans (below q small).le) he).2
  apply dig_lt_of_DD goodOmega_omegaOne he hc.1.le
  have hd : DD big (raw (.phi q A g)) (big^x) := by
    simpa using DD.pow_mul goodOmega_omegaOne x (eps_one_lt he)
  exact .add (.add (DD.W_mul goodOmega_omegaOne _) hd) (.base hz)

private theorem iterate_step_lt {q d P c v g z} (hn : Normal (parent q d P c g))
    (hv : raw c=v+1) (hc : Correction q (P++c::List.replicate d .zero) g z)
    (hz : z < raw (parent q d P c g)) (x : ℕ) :
    (iterValue q d P v)^[x] z < raw (parent q d P c g) := by
  have hm := hn
  rw [parent,Normal] at hm
  obtain ⟨p,_,hp,_,_⟩ := pred_name c (hm.1 c (by simp)) hv
  obtain ⟨w,_,hw,_⟩ := correction_name hn hc
  rw [← hp,← hw,← block_value]
  exact block_below (hp.trans_lt ((lt_add_one _).trans_eq hv.symm)) (hw.trans_lt hz) x

theorem upperPart_lt (s : LimitSteps) (q x : ℕ) (A : List VT) (g : VT) (hn : Normal (.phi q A g))
    (z : Ordinal.{0}) (hc : Correction q A g z) (hz : z < raw (.phi q A g)) (tail : PolynomialTail A) :
    (upperPart s q x A g hn z hc tail).1 < raw (.phi q A g) := by
  classical
  cases tail with
  | empty d =>
    by_cases hq : 0<q
    · simpa only [upperPart,dite_eq_left hq] using level_step_lt hq hz x
    · simpa only [upperPart,dite_eq_right hq] using finite_copies_lt hz x
  | digit P c d hne =>
    by_cases hp : ∃ v, raw c=v+1
    · simp only [upperPart,dite_eq_left hp]
      apply iterate_step_lt hn _ hc hz
      exact hp.choose_spec
    · have ht := hn
      rw [Normal] at ht
      have hm : IsSuccLimit (raw c) := by
        rcases zero_or_succ_or_isSuccLimit (raw c) with h | ⟨b,h⟩ | h
        · exact ((positive (ht.1 c (by simp)) hne).1.ne' h).elim
        · exact (hp ⟨b,h.symm⟩).elim
        · exact h
      simp only [upperPart,dite_eq_right hp]
      split
      · exact coefficient_step_lt (s.lt _ hm x) (coefficient_lt (by simp))
      · exact coefficient_step_lt (s.lt _ hm x) hz

theorem principalOutput_lt (s : LimitSteps) (q : ℕ) (A : List VT) (g : VT)
    (hn : Normal (.phi q A g)) (x : ℕ) :
    (principalOutput s q A g hn x).1 < raw (.phi q A g) := by
  classical
  unfold principalOutput
  split
  · rename_i h
    apply upperPart_lt
    exact last_lt ((lt_add_one _).trans_eq h.choose_spec.symm)
  split
  · apply upperPart_lt; exact (raw_candidate ..).2.2.1.1
  split
  · apply upperPart_lt; exact coefficient_lt (by simp)
  · simp only [add_zero]; apply last_lt
    apply s.lt
    rename_i h _
    rw [Normal] at hn
    rcases zero_or_succ_or_isSuccLimit (raw g) with he | ⟨p,he⟩ | he
    · exact ((positive hn.2 h).1.ne' he).elim
    · exact (‹¬ ∃ v, raw g = v+1› ⟨p,he.symm⟩).elim
    · exact he

end
end TreeLean.FDW.Codes
