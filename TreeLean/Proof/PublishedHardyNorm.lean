import TreeLean.Proof.PublishedHardySyntax

/-! Transfer FDW Theorem 9.6, stated with its minimum written-term norm,
to every checkpoint in the TREE simulation. A global collapse can be used
even though only its Section 3 minimum on the TREE interval is formalized. -/

namespace TreeLean.FDW
open Ordinal Order PublishedHardy OrdinaryDiagonal
noncomputable section

/-- Uniqueness of the FDW minimum on the initial segment, irrespective of
the domain used to continue the collapse above that segment. -/
theorem agrees_of_least_candidates {f : Ordinal.{0} → Ordinal.{0}}
    (least : ∀ a ≤ endpoint, IsLeast (candidates f a) (f a)) :
    ∀ a ≤ endpoint, f a = collapse a := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha
    have he : candidates f a = candidates collapse a := by
      ext b
      unfold candidates
      simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;> refine ⟨h1,h2,h3,fun z hz hb => ?_⟩
      · rw [← ih z hz (hz.le.trans ha)]; exact h4 z hz hb
      · rw [ih z hz (hz.le.trans ha)]; exact h4 z hz hb
    exact (he ▸ least a ha).unique (collapse_isLeast ha)

/-- A positive level with a single first-power digit, and optionally a unit
tail. In the ordinary collapse the unit is Θ(0). -/
def markerArg (F : Ordinal.{0} → Ordinal.{0}) (q : ℕ) (tail : Bool) : Ordinal.{0} :=
  weight*(q+1 : ℕ) + (if F 0 = 1 then big + (if tail then 1 else 0) else 0)

def termValue {relative : Bool} (f : Ordinal.{0} → Ordinal.{0}) : Term relative → Ordinal.{0}
  | .marker _ q flag => f (markerArg f q flag)
  | .row _ q d flag c =>
    let v := if termValue f c < big then termValue f c else 0
    weight*q + (big^(d+1)*v + (if flag then v else 0))
  | .zero => 0
  | .add p r => termValue f p + termValue f r
  | .theta p => f (termValue f p)
  | .digit e c t => big ^ termValue f e * termValue f c + termValue f t

theorem termValue_local {f : Ordinal.{0} → Ordinal.{0}}
    (agrees : ∀ a ≤ endpoint, f a = collapse a) (t : Term) (h : localTerm t) :
    termValue f t = denote t := by
  induction t with
  | marker _ _ _ => contradiction
  | row h _ _ _ _ _ => contradiction
  | zero => rfl
  | add p r ih ir => simp only [termValue,denote,ih h.1,ir h.2]
  | theta p ih => simp only [termValue,denote,ih h.1,agrees _ h.2]
  | digit e c t ie ic it => simp only [termValue,denote,ie h.1,ic h.2.1,it h.2.2]

/-- Definition 9.4, including infinity when the ordinal has no written name. -/
def writtenNorm (f : Ordinal.{0} → Ordinal.{0}) (a : Ordinal.{0}) : WithTop ℕ :=
  sInf {k | ∃ t : Term, termValue f t = a ∧ k = (cost t : WithTop ℕ)}

theorem writtenNorm_le (f : Ordinal.{0} → Ordinal.{0}) (t : Term) :
    writtenNorm f (termValue f t) ≤ (cost t : WithTop ℕ) :=
  sInf_le ⟨t,rfl,rfl⟩

/-- Theorem 9.6 restricted to countable limits at or below L. -/
def NormRegular (s : LimitSteps) (f : Ordinal.{0} → Ordinal.{0}) : Prop :=
  ∀ a ≤ limitOrdinal, IsSuccLimit a → ∀ b < a, ∀ n : ℕ,
    writtenNorm f b ≤ (n : WithTop ℕ) → b ≤ s.bracket a n

theorem localRegular_of_writtenNorm {s f}
    (least : ∀ a ≤ endpoint, IsLeast (candidates f a) (f a))
    (reg : NormRegular s f) : LocalRegular s := by
  intro t ht a ha hl h n hn
  have he := termValue_local (agrees_of_least_candidates least) t ht
  apply reg a ha hl _ h n
  rw [← he]
  exact (writtenNorm_le f t).trans (by exact_mod_cast hn)

end
end TreeLean.FDW
