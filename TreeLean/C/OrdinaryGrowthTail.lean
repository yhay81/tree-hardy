import TreeLean.C.OrdinaryGrowth
import TreeLean.C.OrdinaryOffset

/-!
# Ordinary TREE eventually exceeds every fixed additive shift

At input `2*n+C` the limit descent spends only a bounded number of steps
above the finite level used in the marker construction. Ordinary TREE can
pay for that initial segment and the remaining descent.
-/

namespace TreeLean.OrdinaryDiagonal
open Filter

/-- Every fixed excess over twice the label count eventually gives a
strict lower bound for the ordinary tree function. -/
theorem fixed_offset_lt (C : ℕ) : ∀ᶠ n in atTop,
    limitLength (2*n+C) < treeNumber n := by
  obtain ⟨N, hN⟩ := limitLength_fixed_offset_lt_tree C
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN n hn _ (treeNumber_spec n)

/-- The least sufficient excess tends to infinity along the whole sequence. -/
theorem comparisonIndex_excess_tendsto :
    Tendsto (fun n => comparisonIndex n - 2*n) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  filter_upwards [fixed_offset_lt C] with n hn
  have h : 2*n+C < comparisonIndex n := by
    by_contra! he
    exact hn.not_ge ((comparisonIndex_spec n).trans (limitLength_mono he))
  omega

/-- At every fixed excess the lower inequality is eventually strict. For
the upper inequality an inverse limit length at an affine input suffices. -/
theorem treeNumber_diagonal (C : ℕ) : ∀ᶠ n in atTop,
    limitLength (2*n+C) < treeNumber n ∧
      treeNumber n ≤ limitLength (2*n + leastInput (84*n+3626169)) := by
  filter_upwards [fixed_offset_lt C, extra_eq_leastInput, eventually_ge_atTop (2 : ℕ)]
    with n hlow hex hn
  exact ⟨hlow, hex ▸ treeNumber_le_limitLength hn⟩

end TreeLean.OrdinaryDiagonal
