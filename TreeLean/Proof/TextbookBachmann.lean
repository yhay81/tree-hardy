import TreeLean.Proof.VTNF
import TreeLean.Proof.TextbookOrd

/-!
# The Bachmann property of the textbook sequences

For every term `t` (normal form or not) with `vfs t = inr f` and every `n ≥ 1`, each normal form
`a < t` with `tn a ≤ n` lies below `t[n] = f n`. The norm `tn` ignores levels.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## The step `φ(s, β', X, z)` -/

theorem levelBase_mono_level {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') (x : Ordinal.{0}) :
    levelBase ℓ x ≤ levelBase ℓ' x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d IH => exact (IH (Nat.le_add_right _ _)).trans (levelBase_le_succ _ x)

end

end TreeLean
