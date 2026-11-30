import TreeLean.C.Rank
import TreeLean.C.OneLabelResidual
import TreeLean.C.FiniteLabelCap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TreeLean.Spec.Defs

/-!
# B2, upper half, step 1: the first residual of trees with labels in `ℕ`

Trees with natural-number labels live on the carrier `U = T ℕ` itself. Their order `LeN` is
the ordered (Higman) homeomorphic embedding in which labels may increase. It implies the spec
embedding `T.EmbR (· ≤ ·)` (`embR_of_leN`), so a bad sequence for the spec stays bad for `LeN`.

Forbidding `z = node a zs` gives a residual that is an ordinary name, `tree (range a) (YsN …)`.

* A vertex of an avoider with label `b < a` stays variadic, with flat label `b`. Equal labels
  are finer than `≤`, so reflection survives.
* A vertex with label `b ≥ a` cannot host `zs` among its children. As in the variadic case of
  the bounding lemma (`C/BoundVar.lean`), the greedy split turns it into a fixed-arity node with
  fewer than `|zs|` pivots. Its label is a pair: a word of length `b`, which records the label
  for `≤`, and the tuple of words over the residuals of the children of `z`.

When all labels of `z` are at most `M`, the residual's ordinal lies below
`o (tree (range (M+1)) []) = levelBase (M+1) 1` (`nat_residual`). So one forbidden tree drops
the unbounded label set to a finite level.
-/

open Ordinal Classical

namespace TreeLean.C

open TreeLean

noncomputable section

namespace NatRes

theorem HigI.length_le {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : HigI R xs ys) : xs.length ≤ ys.length := by
  induction h with
  | nil => simp
  | keep _ _ ih => simpa using ih
  | skip _ ih => simp; omega

section Res

variable (a : ℕ) (zs : List U) (Z' : ℕ → Nm) (eZ : ℕ → U → U)

/-- The label `b` as a word of length `b`. -/
def unitW (b : ℕ) : U := chain (List.replicate b (T.node 0 []))

variable {a zs Z' eZ}

theorem mem_unitW (b : ℕ) : mem (wordN (.prodL [])) (unitW b) :=
  mem_chain _ _ fun x hx => by rw [List.eq_of_mem_replicate hx]; simp [mem, memP]

theorem le_unitW {b b' : ℕ} (h : le (wordN (.prodL [])) (unitW b) (unitW b')) : b ≤ b' := by
  rw [le_wordN] at h
  have := HigI.length_le (higI_of_le_chain _ _ _ h _ _ rfl rfl)
  simpa using this

/-! ## Sizes -/

theorem size_chain : ∀ w : List U, (chain w).size = 2 + (w.map fun x => x.size + 1).sum
  | [] => by simp [chain, T.size, T.sizeL]
  | x :: w => by
    have ih := size_chain w
    rw [chain]
    simp only [T.size, T.sizeL, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem size_unitW (b : ℕ) : (unitW b).size = 2 * b + 2 := by
  rw [unitW, size_chain, List.map_replicate, List.sum_replicate]
  simp [T.size, T.sizeL]; ring

end Res

end NatRes

end

end TreeLean.C
