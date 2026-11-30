import TreeLean.Proof.PublishedHardyTREE

/-! Cofinality, agreement of full interpretations on the interval, and
uniqueness of the hierarchy specified by the polynomial equations. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section
open Classical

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

end
end TreeLean.FDW
