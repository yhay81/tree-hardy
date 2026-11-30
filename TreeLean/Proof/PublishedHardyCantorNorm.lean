import TreeLean.Proof.PublishedHardyEndpointNorm

/-! The written norm at Cantor sums and successor powers of ω. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

private theorem principal_le_of_lt_mul {a b : Ordinal.{0}} (h : ω^a < (ω^b)*ω) : ω^a ≤ ω^b := by
  rw [← opow_add_one] at h
  exact (isNormal_opow one_lt_omega0).monotone (lt_succ_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 h))

/-- Removing the first principal summand of a written countable ordinal
uses at most the original number of function symbols. -/
theorem written_drop_head {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] (e : Ordinal.{0}) (t : Term rel)
    (ht : termValue F t < big) (h : termValue F t < ω^e*ω) :
    ∃ v : Term rel, termValue F v = termValue F t - ω^e ∧ cost v ≤ cost t := by
  let P := ω^e
  let D (t : Term rel) := ∃ v : Term rel, termValue F v=termValue F t-P ∧ cost v ≤ cost t
  have addcase (u v : Term rel) (iu : D u) (iv : D v) : D (.add u v) := by
    change ∃ w, termValue F w=termValue F u+termValue F v-P ∧ _
    by_cases hu : P ≤ termValue F u
    · obtain ⟨w,hw,hs⟩ := iu
      refine ⟨.add w v,?_,by simp only [cost]; omega⟩
      rw [termValue,hw]
      conv_rhs => rw [← Ordinal.add_sub_cancel_of_le hu,add_assoc,Ordinal.add_sub_cancel]
    · have hu' := lt_of_not_ge hu
      by_cases hv : P ≤ termValue F v
      · obtain ⟨w,hw,hs⟩ := iv
        exact ⟨w,by rwa [(isPrincipal_add_omega0_opow e).add_eq_right_of_le hu' hv],by simp only [cost]; omega⟩
      · have hh := (isPrincipal_add_omega0_opow e) hu' (lt_of_not_ge hv)
        exact ⟨.zero,(Ordinal.sub_eq_zero_iff_le.2 hh.le).symm,cost_pos _⟩
  change D t
  induction t with
  | row en q d flag c _ =>
    exact ⟨.zero,by rw [row_zero_of_countable _ en q d flag c ht,Ordinal.zero_sub]; rfl,cost_pos _⟩
  | zero => exact ⟨.zero,(Ordinal.sub_eq_zero_iff_le.2 zero_le).symm,le_rfl⟩
  | marker en q flag =>
    rcases WrittenExtension.range_shape (F := F) (markerArg F q flag) with hc|hz
    · obtain ⟨b,he⟩ := hc
      change F _ < _ at h
      rw [he] at h
      exact ⟨.zero,(Ordinal.sub_eq_zero_iff_le.2 (he.trans_le (principal_le_of_lt_mul h))).symm,cost_pos _⟩
    · exact ⟨.zero,(Ordinal.sub_eq_zero_iff_le.2 (hz.trans_le zero_le)).symm,cost_pos _⟩
  | theta t _ =>
    rcases WrittenExtension.range_shape (F := F) (termValue F t) with hc|hz
    · obtain ⟨b,he⟩ := hc
      change F _ < _ at h
      rw [he] at h
      exact ⟨.zero,(Ordinal.sub_eq_zero_iff_le.2 (he.trans_le (principal_le_of_lt_mul h))).symm,cost_pos _⟩
    · exact ⟨.zero,(Ordinal.sub_eq_zero_iff_le.2 (hz.trans_le zero_le)).symm,cost_pos _⟩
  | add a b ia ib =>
    exact addcase _ _ (ia (le_self_add.trans_lt ht) (le_self_add.trans_lt h)) (ib (le_add_self.trans_lt ht) (le_add_self.trans_lt h))
  | digit e c r ie ic ir =>
    rw [termValue] at ht h
    rcases digit_below_big ht with he|hc
    · rw [he,opow_zero,one_mul] at ht h
      obtain ⟨v,hv,hs⟩ := addcase c r (ic (le_self_add.trans_lt ht) (le_self_add.trans_lt h))
        (ir (le_add_self.trans_lt ht) (le_add_self.trans_lt h))
      exact ⟨v,by simpa only [termValue,he,opow_zero,one_mul] using hv,by simp only [cost] at *; omega⟩
    · rw [hc,mul_zero,zero_add] at ht h
      obtain ⟨v,hv,hs⟩ := ir ht h
      exact ⟨v,by simpa only [termValue,hc,mul_zero,zero_add] using hv,by simp only [cost]; omega⟩

def RegularAt (a : Ordinal.{0}) : Prop :=
  ∀ b < a, ∀ n : ℕ, writtenNorm collapse b ≤ (n : WithTop ℕ) → b ≤ buchholzSteps.bracket a n

theorem regularAt_sum {p r : VT} (hn : Normal (.add p r)) (hl : IsSuccLimit (raw r)) (hr : RegularAt (raw r)) :
    RegularAt (raw (.add p r)) := by
  have hs := hn
  rw [Normal] at hs
  obtain ⟨e,he⟩ : ∃ e : Ordinal.{0}, raw p = ω^e := by
    cases p with
    | phi q A g => exact (raw_candidate ..).2.1
    | _ => cases hs.1
  have hb : raw (.add p r) < ω^e*ω := by
    rw [← opow_add_one]; exact leading hn (by simp) (by
      simp only [VT.lead,he]; exact (isNormal_opow one_lt_omega0).strictMono (lt_add_one _))
  intro b h n hs
  rw [raw,buchholz_sum p r hn hl]
  by_cases hp : raw p ≤ b
  · obtain ⟨t,rfl,ht⟩ := writtenNorm_le_iff.1 hs
    obtain ⟨v,hv,hv'⟩ := written_drop_head e t (h.trans ((raw_below _).trans top_lt_big)) (h.trans hb)
    rw [← he] at hv
    have eh := Ordinal.add_sub_cancel_of_le hp
    apply eh ▸ add_le_add_right (hr _ _ n (writtenNorm_le_iff.2 ⟨v,hv,hv'.trans ht⟩)) (raw p)
    apply (add_lt_add_iff_left (raw p)).1
    rwa [eh,← raw]
  · exact (le_of_not_ge hp).trans le_self_add

/-- A written ordinal below a successor power of ω contains at most one
copy of its leading principal for each symbol in the expression. -/
theorem written_copies {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] (e : Ordinal.{0}) (t : Term rel) (ht : termValue F t < big)
    (h : termValue F t < ω^e*ω) : termValue F t ≤ ω^e*(cost t : Ordinal.{0}) := by
  have addcase {a b : Ordinal.{0}} {i j k : ℕ} (ha : a ≤ ω^e*i) (hb : b ≤ ω^e*j) (hh : i+j≤k) :
      a+b ≤ ω^e*k := by
    apply (add_le_add ha hb).trans; rw [← mul_add,← Nat.cast_add]; exact mul_le_mul_right (by exact_mod_cast hh) _
  induction t with
  | row en q d flag c _ => rw [row_zero_of_countable _ en q d flag c ht]; exact zero_le
  | zero => exact zero_le
  | add a b ia ib =>
    exact addcase (ia (le_self_add.trans_lt ht) (le_self_add.trans_lt h))
      (ib (le_add_self.trans_lt ht) (le_add_self.trans_lt h)) (by simp only [cost]; omega)
  | marker en q flag =>
    rcases WrittenExtension.range_shape (F := F) (markerArg F q flag) with hc|hz
    · obtain ⟨d,hd⟩ := hc
      change F _ < _ at h
      rw [hd] at h
      exact (hd.trans_le (principal_le_of_lt_mul h)).trans (le_mul_left _ (by exact_mod_cast cost_pos (.marker en q flag)))
    · exact hz.trans_le zero_le
  | theta t _ =>
    rcases WrittenExtension.range_shape (F := F) (termValue F t) with hc|hz
    · obtain ⟨d,hd⟩ := hc
      change F _ < _ at h
      rw [hd] at h
      exact (hd.trans_le (principal_le_of_lt_mul h)).trans (le_mul_left _ (by exact_mod_cast cost_pos (.theta t)))
    · exact hz.trans_le zero_le
  | digit e c r ie ic ir =>
    rw [termValue] at ht h ⊢
    rcases digit_below_big ht with he|hc
    · rw [he,opow_zero,one_mul] at ht h ⊢
      exact addcase (ic (le_self_add.trans_lt ht) (le_self_add.trans_lt h))
        (ir (le_add_self.trans_lt ht) (le_add_self.trans_lt h)) (by simp only [cost]; omega)
    · rw [hc,mul_zero,zero_add] at ht h ⊢
      apply (ir ht h).trans (mul_le_mul_right _ _)
      exact_mod_cast (show cost r ≤ cost (.digit e c r) by simp [cost])

private theorem next_principal {a e : Ordinal.{0}} (ha : a < big) (hp : ω^e < big)
    (harg : a < ω^e*ω) (hlo : ω^e < collapse a) (bound : ∀ v < a, collapse v ≤ ω^e) :
    collapse a=ω^e*ω := by
  have hr := (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 one_lt_omega0
  rw [mul_one] at hr
  apply le_antisymm
  · apply (small_spec ha).2
    refine ⟨?_,⟨e+1,(opow_add_one ..).symm⟩,(affordable_small ha).2 harg,fun z hz _ => (bound z hz).trans_lt hr⟩
    rw [← opow_add_one]
    exact eps_opow_lt goodOmega_omegaOne.opow_eq (add_one_lt_of_limit (Omega_limit goodOmega_omegaOne)
      ((right_le_opow e one_lt_omega0).trans_lt hp))
  · obtain ⟨d,hd⟩ := (small_spec ha).1.2.1
    rw [hd] at hlo ⊢
    rw [← opow_add_one]
    exact (isNormal_opow one_lt_omega0).monotone (succ_le_iff.2 ((opow_lt_opow_iff_right one_lt_omega0).1 hlo))

/-- Collapsing an epsilon number with an uncountable preimage below the
endpoint gives the next additive principal, its product by ω. -/
theorem collapse_high_value {a : Ordinal.{0}} (h : big ≤ a) (ha : a ≤ endpoint) :
    collapse (collapse a) = collapse a * ω := by
  let b := collapse a
  have c := (collapse_isLeast ha).1
  have ep : ω^b = b := high_candidate_epsilon h c
  have grow : b < b*ω := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 (eps_pos ep)
  change collapse b = b*ω
  conv_rhs => rw [← ep]
  apply next_principal c.1 (ep.trans_lt c.1) (grow.trans_eq (congrArg (·*ω) ep.symm))
  · rw [ep]; exact (affordable_small c.1).1 (small_spec c.1).1.2.2.1
  · intro v hv
    rw [ep]
    exact (c.2.2.2 v ((hv.trans c.1).trans_le h) ((affordable_small (hv.trans c.1)).2 hv)).le

private theorem next_at_succ {a e : Ordinal.{0}} (ha : a < big) (he : collapse a=ω^e) :
    collapse (a+1)=ω^e*ω := by
  have hl := (affordable_small ha).1 (small_spec ha).1.2.2.1
  have ha' := add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) ha
  have hp := (small_spec ha).1.1
  rw [he] at hl hp
  apply next_principal ha' hp
  · have hh := (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 one_lt_omega0
    rw [mul_one] at hh
    exact (succ_le_iff.2 hl).trans_lt hh
  · rw [← he]
    exact (small_spec ha').1.2.2.2 _ (lt_add_one _) ((affordable_small ha).2
      ((lt_add_one _).trans ((affordable_small ha').1 (small_spec ha').1.2.2.1)))
  · intro v hv
    rw [← he]
    rcases (lt_succ_iff.1 hv).lt_or_eq with hh|rfl
    · exact ((small_spec ha).1.2.2.2 _ hh ((affordable_small (hh.trans ha)).2 (hh.trans (he ▸ hl)))).le
    · exact le_rfl

/-- Definition 6.6 on every successor power of ω below the endpoint,
including powers obtained from a FIX correction. -/
theorem buchholz_succ_power (e : Ordinal.{0}) (hl : ω^e*ω < limitOrdinal) (n : ℕ) :
    buchholzSteps.bracket (ω^e*ω) n = ω^e*n := by
  let p := ω^e
  have hp : p < p*ω := by simpa only [mul_one] using
    (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 one_lt_omega0
  have pl := hp.trans hl
  have pb := pl.trans top_lt_big
  have lim : IsSuccLimit (p*ω) := isSuccLimit_mul_right (opow_pos _ omega0_pos) isSuccLimit_omega0
  obtain ⟨a,ha,hp'⟩ := principal_preimage pl ⟨_,rfl⟩
  by_cases low : a < big
  · have hsucc := next_at_succ low hp'
    have hs : a+1 < limitOrdinal := (succ_le_iff.2
      (((affordable_small low).1 (small_spec low).1.2.2.1).trans_eq hp')).trans_lt pl
    obtain ⟨g,hg,hv⟩ := exists_normal_name hs
    have hn : Normal (.phi 0 [] g) := by simp [Normal,hg]
    have he : raw (.phi 0 [] g)=p*ω := by simpa only [raw,List.map_nil,List.nil_append,pack,
      List.length_nil,pow_zero,one_mul,add_zero,Nat.cast_zero,mul_zero,zero_add,hv] using hsucc
    have hpred : ∃ v, raw g=v+1 := ⟨a,hv⟩
    have hh : hpred.choose=a := succ_injective (hpred.choose_spec.symm.trans hv)
    rw [← he,buchholz_principal _ _ _ hn (he ▸ lim)]
    simp only [principalOutput,dite_eq_left hpred]
    change collapse (polyValue 0 ([].map raw) hpred.choose)*n = _
    simp only [
      polyValue,List.map_nil,List.nil_append,pack,List.length_nil,pow_zero,one_mul,
      add_zero,Nat.cast_zero,mul_zero,zero_add,hh,hp',p]
  · have hi := le_of_not_gt low
    have ep := high_candidate_epsilon hi (collapse_isLeast ha.le).1
    rw [hp'] at ep
    have hclose (v) (hv : v<p) : collapse v < p := by
      rw [← hp']; exact (collapse_isLeast ha.le).1.2.2.2 _ ((hv.trans pb).trans_le hi)
        ((affordable_small (hv.trans pb)).2 (hv.trans_eq hp'.symm))
    have hfix := next_principal pb pb hp ((affordable_small pb).1 (small_spec pb).1.2.2.1)
      (fun v hv => (hclose v hv).le)
    obtain ⟨g,hg,hv⟩ := exists_normal_name pl
    have hn : Normal (.phi 0 [] g) := by simp [Normal,hg]
    have hex : arg 0 [] g=p := by simp [arg,pack,hv]
    have he : raw (.phi 0 [] g)=p*ω := by rw [raw_phi,hex,hfix]
    have pr : ¬∃ v, raw g=v+1 := by
      rintro ⟨b,hb⟩; exact (eps_limit ep).isSuccPrelimit b ((hv.symm.trans hb).symm ▸ (covBy_succ b))
    have ng : g≠.zero := fun h => (eps_pos ep).ne' (by simpa only [h,raw] using hv.symm)
    have fx : fixTest (arg 0 [] g) (polyValue 0 ([].map raw) 1) g := by
      rw [fixTest_iff _ hg,hex,hv]
      have h1 : polyValue 0 ([].map raw) 1=1 := by simp [polyValue,pack]
      rw [h1,affordable_small (one_lt_Omega goodOmega_omegaOne),affordable_small pb,affordable_small pb]
      exact ⟨eps_one_lt ep,lt_irrefl _,lt_add_one _,a,ha.le,pb.trans_le hi,hp'⟩
    rw [← he,buchholz_principal _ _ _ hn (he ▸ lim)]
    simp only [principalOutput,dite_eq_right pr,dite_eq_right ng,dite_eq_left fx]
    change raw g*n = _
    rw [hv]

theorem regularAt_succ_power (e : Ordinal.{0}) (hl : ω^e*ω < limitOrdinal) : RegularAt (ω^e*ω) := by
  intro b hb n hs
  obtain ⟨t,rfl,ht⟩ := writtenNorm_le_iff.1 hs
  rw [buchholz_succ_power e hl]
  exact (written_copies e t ((hb.trans hl).trans top_lt_big) hb).trans (mul_le_mul_right (by exact_mod_cast ht) _)

end
end TreeLean.FDW
