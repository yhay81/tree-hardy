import TreeLean.C.OrdinaryGrowthTail
import TreeLean.C.OrdinaryHierarchy
import TreeLean.C.TextbookHierarchy
import TreeLean.Proof.Code1Tree
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# What the diagonal yardstick can resolve

Write `D = limitLength` and `J = leastInput` for the least input with `D(J(m)) ≥ m`.
`comparisonIndex n = J(TREE(n))` satisfies `J(TREE(n))/n → 2` and `J(TREE(n)) − 2n → ∞`.

Every function `F` with `TREE(n) ≤ F(n) ≤ TREE(n+2)` inherits both properties. Such functions
include `TREE(n+1)` and the canonical and textbook diagonals `f_{Θ_n}(n)`. So all of them
have `D`-input `2n + o(n)` with an unbounded excess, so `D` cannot tell one label from two.
The direct canonical comparison gives `f_{Θ_n}(n) < TREE(n+1)` for `n ≥ 3`
(`main_canonical_gap_one`). The textbook diagonal reaches `TREE(n+1)` exactly from
`n = 2` onward (`textbook_gap_two_iff`).
-/

namespace TreeLean.OrdinaryDiagonal
open Filter

theorem leastInput_mono {m m' : ℕ} (h : m ≤ m') : leastInput m ≤ leastInput m' :=
  leastInput_min (h.trans (leastInput_spec m'))

/-- **The common diagonal input of everything between `TREE(n)` and `TREE(n+2)`.** -/
theorem sandwiched_diagonal (F : ℕ → ℕ) (hlo : ∀ n, treeNumber n ≤ F n)
    (hhi : ∀ n, F n ≤ treeNumber (n+2)) :
    Tendsto (fun n : ℕ => (leastInput (F n) : ℝ) / n) atTop (nhds 2) ∧
      Tendsto (fun n => leastInput (F n) - 2*n) atTop atTop ∧
      (∀ C, ∀ᶠ n in atTop, limitLength (2*n+C) < F n) := by
  have hJlo (n : ℕ) : comparisonIndex n ≤ leastInput (F n) := leastInput_mono (hlo n)
  have hJhi (n : ℕ) : leastInput (F n) ≤ comparisonIndex (n+2) := leastInput_mono (hhi n)
  refine ⟨?_, ?_, ?_⟩
  · have hup : Tendsto (fun n : ℕ => (comparisonIndex (n+2) : ℝ) / n) atTop (nhds 2) := by
      have h1 := comparisonIndex_ratio.comp (tendsto_add_atTop_nat 2)
      have h2 : Tendsto (fun n : ℕ => ((n+2 : ℕ) : ℝ) / n) atTop (nhds 1) := by
        have : Tendsto (fun n : ℕ => 1 + 2 / (n : ℝ)) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)
        rw [add_zero] at this
        apply this.congr'
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        push_cast; field_simp
      have h3 := h1.mul h2
      rw [mul_one] at h3
      apply h3.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : ((n+2 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Function.comp]
      field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le comparisonIndex_ratio hup
      (fun n => ?_) (fun n => ?_)
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hJlo n) (Nat.cast_nonneg n)
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hJhi n) (Nat.cast_nonneg n)
  · exact tendsto_atTop_mono (fun n => Nat.sub_le_sub_right (hJlo n) _)
      comparisonIndex_excess_tendsto
  · intro C
    filter_upwards [fixed_offset_lt C] with n hn
    exact hn.trans_le (hlo n)

/-- **Resolution of the diagonal yardstick.** `TREE(n+1)`, the canonical diagonal and the
textbook diagonal all have `D`-input `J(·)/n → 2` and `J(·) − 2n → ∞`. So the yardstick cannot
tell a gap of one label from a gap of two. -/
theorem diagonal_resolution :
    (Tendsto (fun n : ℕ => (leastInput (treeNumber (n+1)) : ℝ) / n) atTop (nhds 2) ∧
      Tendsto (fun n => leastInput (treeNumber (n+1)) - 2*n) atTop atTop) ∧
    (Tendsto (fun n : ℕ => (leastInput (canonicalDiagonal n) : ℝ) / n) atTop (nhds 2) ∧
      Tendsto (fun n => leastInput (canonicalDiagonal n) - 2*n) atTop atTop) ∧
    (Tendsto (fun n : ℕ => (leastInput (fghT (levelIndex n) n) : ℝ) / n) atTop (nhds 2) ∧
      Tendsto (fun n => leastInput (fghT (levelIndex n) n) - 2*n) atTop atTop) := by
  have h1 := sandwiched_diagonal (fun n => treeNumber (n+1)) treeNumber_le_succ
    (fun n => treeNumber_le_succ (n+1))
  have h2 := sandwiched_diagonal canonicalDiagonal treeNumber_le_canonical
    (fun n => (canonical_level_diagonal_lt n _ (treeNumber_spec _)).le)
  have h3 := sandwiched_diagonal (fun n => fghT (levelIndex n) n)
    (fun n => (textbook_sandwich n).1) (fun n => (textbook_sandwich n).2.le)
  exact ⟨⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩, ⟨h3.1, h3.2.1⟩⟩

end TreeLean.OrdinaryDiagonal
