import TreeLean.Proof.PublishedHardyPrincipalNorm
import TreeLean.Proof.PublishedHardyTop

/-! Both comparisons for ordinary TREE and the fixed FDW endpoint hierarchy. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

/-- The induction over all limits below the endpoint. The inner induction at
a principal collapse ranges over the cost of unrestricted written expressions. -/
theorem buchholz_strict_below {rel : Bool} {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] {a : Ordinal.{0}} (ha : a<limitOrdinal) (hl : IsSuccLimit a) : StrictAt a F rel := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨t,ht,rfl⟩ := exists_normal_name ha
    cases t with
    | zero => exact (hl.ne_bot (by simp [raw])).elim
    | add p r =>
      have hs := ht
      rw [Normal] at hs
      rw [raw,isSuccLimit_add_iff] at hl
      have lim := hl.resolve_right (fun h => (positive hs.2.2.1 hs.2.2.2.1).1.ne' h.1)
      exact strict_of_sum ht lim (ih _ (right_lt ht) (raw_below _) lim)
    | phi q A g => exact principal_regular q A g ht hl (fun a h => ih a h (h.trans ha))

/-- The written norm may use any full interpretation of Section 3 agreeing at
outputs below L. In particular, high subexpressions are allowed in a minimal
name, even if their contributions disappear under ordinal arithmetic. -/
theorem buchholz_extension_regular {F : Ordinal.{0} → Ordinal.{0}} [WrittenExtension F] :
    NormRegular buchholzSteps F := by
  intro a ha hl b hb n hn
  obtain ⟨t,rfl,ht⟩ := writtenNorm_le_iff.1 hn
  rcases ha.lt_or_eq with h|rfl
  · exact (buchholz_strict_below h hl t hb n ht).le
  · rw [buchholz_top,collapse_level]
    apply (written_below_level (WrittenExtension.countable (F := F)) WrittenExtension.finite _ t hb).le.trans
      (levelBase_zero_mono ht)
    intro v h nz
    have e := WrittenExtension.agrees_low v h
    exact ⟨collapse_arg_below (e.symm.trans_lt h) (e.symm.trans_ne nz),e⟩

/-- FDW 9.6 on the closed interval of countable limits used by TREE. -/
theorem buchholz_norm_regular : NormRegular buchholzSteps collapse := buchholz_extension_regular

theorem buchholz_local_regular : LocalRegular buchholzSteps :=
  localRegular_of_writtenNorm (fun _ ha => collapse_isLeast ha) buchholz_norm_regular

/-- The full checkpoint simulation on the concrete sequence, with a single
input budget for the prescribed list of checkpoints. -/
theorem buchholz_visits {x i : ℕ} {l : List VT} (h : CtrlFrom 7 x i l) (a : Ordinal.{0}) (ha : a ≤ limitOrdinal)
    (hb : ∀ t ∈ l, imageOf t+32 < a) (n : ℕ) (hn : 32*x+100+32*i ≤ n) :
    ∃ z, Visits buchholzSteps a n l z :=
  visits_controlled _ buchholz_local_regular h a ha hb n hn

/-- A single primitive recursive size bound for every position of every
endpoint descent after the first limit step. -/
theorem buchholz_state_codes :
    ∃ g : ℕ → ℕ, Primrec g ∧ Monotone g ∧ ∀ n : ℕ,
      ∃ code : Ordinal.{0} → T (Fin (n+2)), let xs := states buchholzSteps (collapse (weight*n)) n
        (∀ j (hj : j < xs.length), (code xs[j]).size ≤ g (n+j)) ∧
        ∀ u ∈ xs, ∀ v ∈ xs, v < u → ¬ T.Emb (code u) (code v) :=
  uniform_state_codes _ clauseBudget clauseBudget_primrec clauseBudget_mono
    (name_bound_of_clauses _ buchholz_sum (cover_of_equation buchholz_principal))

/-- A single input shift in each direction for ordinary label-preserving TREE. -/
theorem ordinary_TREE_buchholz :
    ∀ᶠ n in Filter.atTop, treeNumber n ≤ hardy buchholzSteps limitOrdinal (96*n+100) ∧
      hardy buchholzSteps limitOrdinal n ≤ treeNumber (n+6) :=
  ordinary_TREE_of_polynomial_equations _ buchholz_local_regular buchholz_top buchholz_sum buchholz_principal

/-- Two bounds on the same ordinary TREE input. -/
theorem ordinary_TREE_between_hardy :
    ∀ᶠ n in Filter.atTop, hardy buchholzSteps limitOrdinal (n-6) ≤ treeNumber n ∧
      treeNumber n ≤ hardy buchholzSteps limitOrdinal (96*n+100) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ordinary_TREE_buchholz
  filter_upwards [Filter.eventually_ge_atTop (N+6)] with n hn
  exact ⟨by simpa only [Nat.sub_add_cancel (by omega : 6≤n)] using (hN (n-6) (by omega)).2,
    (hN n (by omega)).1⟩

theorem ordinary_TREE_buchholz_all :
    ∃ b d : ℕ, ∀ n : ℕ, treeNumber n ≤ hardy buchholzSteps limitOrdinal (96*n+b) ∧
      hardy buchholzSteps limitOrdinal n ≤ treeNumber (n+d) :=
  all_inputs_of_eventual _ ordinary_TREE_buchholz

end
end TreeLean.FDW
