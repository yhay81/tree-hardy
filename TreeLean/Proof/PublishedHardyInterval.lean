import TreeLean.Proof.PublishedHardyTREE

/-! Cofinality, agreement of full interpretations on the interval, and
uniqueness of the hierarchy specified by the polynomial equations. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section
open Classical

/-- Interpret terms with an argument outside the domain of a partial collapse
by the endpoint. This makes its written norm a total function. -/
def extendAtEndpoint (D : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) (a : Ordinal.{0}) :=
  if a ∈ D then f a else limitOrdinal

theorem norm_regular_full_interval {D : Set Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}}
    (domain : Set.Iic endpoint ⊆ D) (least : ∀ a ≤ endpoint, IsLeast (candidates f a) (f a))
    (inj : Set.InjOn f D)
    (range : ∀ a ∈ D, f a < big ∧ ∃ e : Ordinal.{0}, f a=ω^e) :
    NormRegular buchholzSteps (extendAtEndpoint D f) := by
  have agrees := agrees_of_least_candidates least
  let _ : WrittenExtension (extendAtEndpoint D f) := {
    countable a := by by_cases ha : a∈D <;> simp only [extendAtEndpoint,ha,ite_true,ite_false]
                      · exact (range _ ha).1
                      · exact top_lt_big
    range_shape a := by
      left; by_cases ha : a∈D
      · simpa only [extendAtEndpoint,ite_eq_left ha] using (range _ ha).2
      · exact ⟨limitOrdinal,by simp [extendAtEndpoint,ha,top_epsilon]⟩
    agrees_low a ha := by
      by_cases h : a∈D
      · rw [extendAtEndpoint,ite_eq_left h] at ha ⊢
        obtain ⟨b,hb,he⟩ := principal_preimage ha (range _ h).2
        have eq : b=a := inj (domain hb.le) h ((agrees _ hb.le).trans he)
        exact eq ▸ agrees b hb.le
      · simp [extendAtEndpoint,h] at ha }
  exact buchholz_extension_regular

private theorem termValue_eq_denote (t : Term) : termValue collapse t=denote t := by
  induction t <;> first | contradiction | simp_all only [termValue,denote]

/-- A written FDW expression for the raw ordinal of a hereditary name.
The coefficient of Ω^ω is exactly the stored level. -/
def writeRaw : VT → Term
  | .zero => .zero
  | .add p r => .add (writeRaw p) (writeRaw r)
  | .phi q A g => .theta (.digit (.theta (.theta .zero)) (numeral q) (poly (A.map writeRaw++[writeRaw g])))
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

theorem writeRaw_value (t : VT) : denote (writeRaw t) = raw t := by
  induction t using VT.ind with
  | hz => rw [writeRaw,denote,raw]
  | ha p r hp hr => rw [writeRaw,denote,raw,hp,hr]
  | hp q A g ih hg =>
    have h1 : collapse 1=ω := by simpa only [Nat.cast_one,opow_one] using collapse_nat 1
    have hm : (A.map writeRaw).map denote = A.map raw := by
      rw [List.map_map]; exact List.map_congr_left ih
    simp only [writeRaw,denote,collapse_zero,h1,denote_numeral,denote_poly,List.map_append,
      List.map_cons,List.map_nil,hm,hg,raw,weight]

theorem buchholz_cofinal {a : Ordinal.{0}} (ha : a ≤ limitOrdinal) (hl : IsSuccLimit a) {b : Ordinal.{0}} (hb : b<a) :
    ∃ n, b < buchholzSteps.bracket a n := by
  obtain ⟨t,_,rt⟩ := exists_normal_name (hb.trans_le ha)
  have he := (termValue_eq_denote (writeRaw t)).trans ((writeRaw_value t).trans rt)
  refine ⟨cost (writeRaw t),?_⟩
  rcases ha.lt_or_eq with h|rfl
  · exact he ▸ buchholz_strict_below h hl (writeRaw t) (he.trans_lt hb) _ le_rfl
  · rw [buchholz_top,collapse_level,← he]
    exact written_below_level collapse_countable (fun _ => collapse_finite)
      (fun _ h nz => ⟨collapse_arg_below h nz,rfl⟩) _ (he.trans_lt hb)

/-- The polynomial equation also gives the predecessor at the sole
successor principal, namely one. -/
theorem buchholz_principal_all (q : ℕ) (A : List VT) (g : VT) (hn : Normal (.phi q A g)) (n : ℕ) :
    buchholzSteps.bracket (raw (.phi q A g)) n = (principalOutput buchholzSteps q A g hn n).1 := by
  by_cases hl : IsSuccLimit (raw (.phi q A g))
  · exact buchholz_principal _ _ _ hn hl n
  obtain ⟨e,he⟩ := (raw_candidate q A g).2.1
  have h1 : raw (.phi q A g)=1 := by
    by_cases hz : e=0
    · simpa only [hz,opow_zero] using he
    · exact (hl (he ▸ isSuccLimit_opow_left isSuccLimit_omega0 hz)).elim
  have out := principalOutput_lt buchholzSteps q A g hn n
  have ho := lt_one_iff.1 (out.trans_eq h1)
  rw [h1,ho]
  simpa only [zero_add] using buchholz_succ (a := 0) (by simpa only [zero_add,← h1] using raw_below (.phi q A g)) n

/-- At the raw endpoint the generic uncorrected expression evaluates to
the actual bracket, including input zero. -/
theorem buchholz_endpoint_raw (n : ℕ) :
    buchholzSteps.bracket (collapse OmegaForm.topForm.value) n =
      collapse (OmegaForm.topForm.angle (buchholzSteps.bracket OmegaForm.topForm.terminal n)) := by
  have omegaStep : buchholzSteps.bracket ω n=n := by
    simpa only [opow_zero,one_mul] using buchholz_succ_power 0 (by
      simp only [opow_zero,one_mul]
      exact (by simpa only [opow_one] using (isNormal_opow one_lt_omega0).strictMono (eps_one_lt top_epsilon) : ω<ω^limitOrdinal).trans_eq top_epsilon) n
  rw [OmegaForm.top_value,collapse_endpoint,OmegaForm.top_terminal,omegaStep,OmegaForm.top_angle,buchholz_top]

/-- Uniqueness on the interval. Only the two rules for nonlimits are needed
away from the proper limits in the well-founded induction. -/
theorem buchholz_unique (s : LimitSteps)
    (zero : ∀ n, s.bracket 0 n=0)
    (pred : ∀ a, a+1<limitOrdinal → ∀ n, s.bracket (a+1) n=a)
    (top : ∀ n, s.bracket limitOrdinal n=collapse (weight*n))
    (sumLaw : CantorSumLaw s) (principal : PrincipalEquation s)
    (a : Ordinal.{0}) (ha : a≤limitOrdinal) (n : ℕ) :
    s.bracket a n=buchholzSteps.bracket a n := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => rw [zero,buchholz_zero]
  | add_one a _ =>
    have h : a+1<limitOrdinal := (eps_limit top_epsilon).succ_lt (lt_of_lt_of_le (lt_add_one _) ha)
    rw [pred _ h,buchholz_succ h]
  | limit a hl ih =>
    rcases ha.lt_or_eq with ha|rfl
    · obtain ⟨t,ht,rfl⟩ := exists_normal_name ha
      have rule : s.bracket (raw t) n=nameOutput s n t ht := by
        cases t with
        | zero => exact (hl.ne_bot (by simp [raw])).elim
        | add p r =>
          rw [Normal] at ht
          rw [raw,isSuccLimit_add_iff] at hl
          simpa only [raw,nameOutput] using sumLaw p r ‹Normal (.add p r)›
            (hl.resolve_right (fun h => (positive ht.2.2.1 ht.2.2.2.1).1.ne' h.1)) n
        | phi q A g => exact principal q A g ht hl n
      rw [rule,buchholz_rule ht hl]
      exact nameOutput_local _ _ _ (fun b h => ih b h (h.le.trans ha.le) n)
    · rw [top,buchholz_top]

/-- Any presentation of the published rules gives identical Hardy values at
all indices in the closed interval, with the stationary limit clock. -/
theorem buchholz_hardy_unique (s : LimitSteps) (zero : ∀ n, s.bracket 0 n=0)
    (pred : ∀ a, a+1<limitOrdinal → ∀ n, s.bracket (a+1) n=a)
    (top : ∀ n, s.bracket limitOrdinal n=collapse (weight*n))
    (sumLaw : CantorSumLaw s) (principal : PrincipalEquation s)
    (a : Ordinal.{0}) (ha : a≤limitOrdinal) (n : ℕ) :
    hardy s a n=hardy buchholzSteps a n := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simp
  | add_one a ih => rw [hardy_succ,hardy_succ]; exact ih ((lt_add_one a).le.trans ha) _
  | limit a hl ih =>
    rw [hardy_limit s hl,hardy_limit buchholzSteps hl,← buchholz_unique s zero pred top sumLaw principal a ha n]
    exact ih _ (s.lt _ hl n) ((s.lt _ hl n).le.trans ha) n

end
end TreeLean.FDW
