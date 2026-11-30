import TreeLean.Proof.PublishedHardyFix
import TreeLean.Proof.PublishedHardyNorm

/-! Evaluation of the principal-term equations on hereditary Ω-polynomials.
Only recursive calls on terminal coefficients use the input bracket.
The selector implements the successor, FIX, and zero corrections separately. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section

/-- Locate the least positive power whose coefficient is nonzero. -/
inductive PolynomialTail : List VT → Type
  | empty (d : ℕ) : PolynomialTail (List.replicate d .zero)
  | digit (P : List VT) (c : VT) (d : ℕ) (hne : c ≠ .zero) :
      PolynomialTail (P++c::List.replicate d .zero)

def polynomialTail : (A : List VT) → PolynomialTail A
  | [] => .empty 0
  | a::l => by
    cases polynomialTail l with
    | empty d =>
      by_cases hz : a=.zero
      · subst a; exact .empty (d+1)
      · exact .digit [] a d hz
    | digit P c d hne => exact .digit (a::P) c d hne

private theorem limit_of_nonzero {t : VT} (hn : Normal t) (hz : t ≠ .zero)
    (h : ¬ ∃ v, raw t=v+1) : IsSuccLimit (raw t) := by
  rcases zero_or_succ_or_isSuccLimit (raw t) with he | ⟨v,he⟩ | he
  · exact ((positive hn hz).1.ne' he).elim
  · exact (h ⟨v,he.symm⟩).elim
  · exact he

/-- Evaluate 6.2(4,5) on the positive-power part, after checking the
constant digit. If the original argument ended in a positive-power
limit coefficient, that coefficient supplies the possible FIX correction. -/
def upperPart (s : LimitSteps) (q x : ℕ) (A : List VT) (g : VT)
    (hn : Normal (.phi q A g)) (z : Ordinal.{0}) (hc : Correction q A g z)
    (tail : PolynomialTail A) :
    {v : Ordinal.{0} // PrincipalClause s q A g x v} := by
  classical
  cases tail with
  | empty d =>
    by_cases hq : 0<q
    · exact ⟨_,.level hq hc⟩
    · exact ⟨_,.copies hc⟩
  | digit P c d hne =>
    by_cases hp : ∃ v, raw c=v+1
    · exact ⟨_,.iterate rfl hp.choose_spec hc⟩
    · have hnormal := hn
      rw [Normal] at hnormal
      have hm := limit_of_nonzero (hnormal.1 c (by simp)) hne hp
      let oneStep := polyValue q (P.map raw++1::List.replicate d 0) 0
      by_cases hf : g = .zero ∧ fixTest (arg q (P++c::List.replicate d .zero) g) oneStep c
      · exact ⟨_,.coefficient rfl (.digit (by simp : c ∈ (P++c::List.replicate d .zero)++[g])) hm⟩
      · exact ⟨_,.coefficient rfl hc hm⟩

/-- The principal-term formula; the supplied bracket is invoked only at a
strict subterm. The rightmost nonzero digit determines the raw substitution. -/
def principalOutput (s : LimitSteps) (q : ℕ) (A : List VT) (g : VT)
    (hn : Normal (.phi q A g)) (x : ℕ) :
    {v : Ordinal.{0} // PrincipalClause s q A g x v} := by
  classical
  by_cases hp : ∃ v, raw g=v+1
  · exact upperPart s q x A g hn _ (.pred hp.choose_spec) (polynomialTail A)
  by_cases hz : g=.zero
  · exact upperPart s q x A g hn 0 .zero (polynomialTail A)
  have hg := hn
  rw [Normal] at hg
  have hm := limit_of_nonzero hg.2 hz hp
  by_cases hf : fixTest (arg q A g) (polyValue q (A.map raw) 1) g
  · exact upperPart s q x A g hn _ (.digit (by simp : g ∈ A++[g])) (polynomialTail A)
  · exact ⟨_,.constant .zero hm⟩

/-- Equality with the concrete one-step formula on normal principal terms. -/
def PrincipalEquation (s : LimitSteps) : Prop :=
  ∀ q A g (hn : Normal (.phi q A g)), IsSuccLimit (raw (.phi q A g)) → ∀ x,
    s.bracket (raw (.phi q A g)) x = (principalOutput s q A g hn x).1

/-- The level formula has no recursive calls, for every index and input. -/
theorem level_output_eq (s : LimitSteps) (q x : ℕ)
    (hn : Normal (.phi (q+1) [] .zero)) :
    (principalOutput s (q+1) [] .zero hn x).1 = collapse (weight*q+big^x) := by
  have hz : ¬ ∃ v : Ordinal.{0}, raw .zero=v+1 := by
    rintro ⟨v,h⟩
    rw [raw] at h
    exact (zero_le.trans_lt (lt_add_one v)).ne h
  have hempty : polynomialTail [] = .empty 0 := rfl
  simp only [principalOutput,dite_eq_right hz,hempty]
  simp [upperPart]

/-- The first two limit transitions in one trajectory keep the same clock. -/
theorem hits_level_monomial (s : LimitSteps)
    (top : ∀ n, s.bracket limitOrdinal n = collapse (weight*n))
    (eqn : PrincipalEquation s) (q : ℕ) :
    Hits s limitOrdinal (q+1) (collapse (weight*q+big^(q+1))) (q+1) := by
  have hn : Normal (.phi (q+1) [] .zero) := by simp [Normal]
  have he : raw (.phi (q+1) [] .zero) = collapse (weight*(q+1 : ℕ)) := by
    simp [raw_phi,arg,pack,raw]
  have hl : IsSuccLimit (raw (.phi (q+1) [] .zero)) := by
    rw [he,collapse_level]; exact eps_limit (levelBase_eps q 0)
  apply Hits.limit (eps_limit top_epsilon)
  rw [top,← he]
  apply Hits.limit hl
  rw [eqn _ _ _ hn hl,level_output_eq]
  exact .refl ..

theorem cover_of_equation {s : LimitSteps} (eqn : PrincipalEquation s) : PrincipalCover s := by
  intro q A g hn hl x
  rw [eqn q A g hn hl x]
  exact (principalOutput s q A g hn x).2

theorem ordinary_TREE_of_polynomial_equations (s : LimitSteps) (reg : LocalRegular s)
    (top : ∀ n, s.bracket limitOrdinal n = collapse (weight*n))
    (sumLaw : CantorSumLaw s) (eqn : PrincipalEquation s) :
    ∀ᶠ n in Filter.atTop, treeNumber n ≤ hardy s limitOrdinal (96*n+100) ∧
      hardy s limitOrdinal n ≤ treeNumber (n+6) :=
  tree_sandwich_of_clauses s reg top sumLaw (cover_of_equation eqn)

end
end TreeLean.FDW.Codes
