import TreeLean.Proof.DescAlg

/-! # The controlled length at the limit of the finite Veblen levels

A term reaching level `k` costs at least `2(k+1)` units of norm. Thus the
first element available under budget `x` lies below level `⌊x/2⌋`. All
later elements lie below the first, even as their budgets increase.
-/

namespace TreeLean.OrdinaryDiagonal
open Ordinal

/-- The initial term of the level-`n` Veblen function. -/
def levelIndex (n : ℕ) := VT.phi n [] VT.zero

theorem levelIndex_repr (n : ℕ) : (levelIndex n).repr = levelBase n 0 := by
  simp [levelIndex, repr_phi, repr_zero, Phi]

theorem levelIndex_norm (n : ℕ) : ts (levelIndex n) = 2*(n+1) := by
  simp [levelIndex, ts_phi, ts, Nat.add_comm]

theorem levelIndex_nf (n : ℕ) : NF (levelIndex n) := by
  apply (NF_phi_iff ..).mpr
  exact ⟨by simp, NF_zero, by rw [repr_zero]; exact (levelIndex_repr n) ▸ (nf_levelBase n).2,
    by simp⟩

/-- The supremum of the initial ordinals of the finite Veblen levels. -/
noncomputable def limitOrdinal : Ordinal.{0} := ⨆ k : ℕ, levelBase k 0

end TreeLean.OrdinaryDiagonal
