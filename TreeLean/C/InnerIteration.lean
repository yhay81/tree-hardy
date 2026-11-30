import TreeLean.C.CanonicalShiftSix
import TreeLean.C.CanonicalShiftSmall

/-! The largest normal form below φ₁(Θ₁) at the norm budget for input six
is φ₁(ω) + 1. The successor equation then gives an exact iteration count. -/

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel

abbrev omegaIndex := ph 0 VT.one

theorem repr_omegaIndex : omegaIndex.repr = ω := by
  rw [repr_ph, repr_one1]; exact opow_one _

end TreeLean.GapOne
