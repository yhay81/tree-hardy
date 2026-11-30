import TreeLean.C.OrdinaryCanonDiagonal

/-! # Ordinary TREE and the canonical fast-growing hierarchy

Deleting the first leaf lets the finite-level upper bound use the remaining
alphabet.  Converting the controlled length into the canonical hierarchy
costs only a linear argument in the original number of colours.
-/

namespace TreeLean.OrdinaryDiagonal
open C.FiniteLabel

/-- For every alphabet with at least two colours, one level below its label
count suffices when the numerical argument is enlarged linearly. -/
theorem treeNumber_le_canonical_finite (k : ℕ) :
    treeNumber (k+2) ≤ fghS canFS (levelIndex (k+1)) (12*(k+4)+518000) := by
  let x := 12*(k+4)+518000
  obtain ⟨m, hm, _, hu⟩ := weak_tree_sandwich k 1
  have heq : maxLength (k+1) 1 = m := hm.csSup_eq
  rw [treeNumber_succ, heq]
  have hc := canonical_Gc_le (levelIndex (k+1)) (levelIndex_nf _) x (by dsimp [x]; omega)
  rw [levelIndex_repr] at hc
  change m ≤ Gc 7 (2*(k+4)*1+(10*(k+4)+518000)) 0 (levelBase (k+1) 0) at hu
  rw [show 2*(k+4)*1+(10*(k+4)+518000) = x by dsimp [x]; omega] at hu
  change 1 + m ≤ fghS canFS (levelIndex (k+1)) x
  have hx : 1 ≤ x := by dsimp [x]; omega
  exact (Nat.add_le_add hx hu).trans hc

private theorem canonical_small {k : ℕ} (hk : k < 3) :
    treeNumber k ≤ fghS canFS (levelIndex k) k := by
  interval_cases k
  · simp only [treeNumber_zero, Nat.zero_le]
  · rw [treeNumber_one, fghS_at_one]
    decide
  · rw [treeNumber_two]
    exact canonical_infl _ (levelIndex_nf _) 2 le_rfl

/-- The canonical fast-growing hierarchy evaluated on its moving level. -/
noncomputable def canonicalDiagonal (k : ℕ) : ℕ := fghS canFS (levelIndex k) k

/-- The level and numerical argument of the canonical upper bound are
both the original label count, including at zero, one, and two labels. -/
theorem treeNumber_le_canonical (k : ℕ) : treeNumber k ≤ canonicalDiagonal k := by
  rcases lt_or_ge k 3 with h | h
  · exact canonical_small h
  · exact treeNumber_le_canonical_of_three_le h

end TreeLean.OrdinaryDiagonal
