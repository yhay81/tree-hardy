import TreeLean.Proof.DescAlg

/-!
# The yardstick is a Hardy hierarchy along a canonical fundamental sequence

For an ordinal `β > 0` and `x : ℕ`, `P_x(β) = (predTm x β).repr` is the largest value of a normal
form of norm `≤ x` below `β`. This is a *canonical* assignment: no choice is made, only the norm
`ts` enters. The Hardy hierarchy along it,
`H^P_0(x) = x`, `H^P_β(x) = H^P_{P_x(β)}(x + 1)` (successors and limits alike),
is exactly the greedy yardstick shifted by the argument: `H^P_β(x) = x + G x β` (`HP_eq`).
With slope `1/c` the norm bound grows every `c` steps (`HPc_eq`).

So `TREE(x+K+2) ≥ H^P_β(x) − x` for `β ≤ f_{K+1}(0)`, and with `K + 1` labels
`TREE_{K+1}(7x) ≥ H^{P,7}_β − ⋯` (Main), without any arbitrary choice of fundamental sequences.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-- **The Hardy hierarchy along the canonical sequence `P`.** -/
def HP (x : ℕ) (β : Ordinal.{0}) : ℕ :=
  if h : β = 0 then x else HP (x + 1) (predTm x β).repr
termination_by β
decreasing_by exact (predTm_spec (pos_iff_ne_zero.2 h) x).2.2.1

theorem HP_eq : ∀ (β : Ordinal.{0}) (x : ℕ), HP x β = x + G x β := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β IH =>
    intro x
    by_cases hβ : β = 0
    · subst hβ; rw [HP, G_zero]; simp
    · rw [HP, dif_neg hβ, G_pos hβ, IH _ (predTm_spec (pos_iff_ne_zero.2 hβ) x).2.2.1]
      omega

/-- The slope-`1/c` variant: the norm bound is `x + ⌊i / c⌋` at step `i`. -/
def HPc (c x i : ℕ) (β : Ordinal.{0}) : ℕ :=
  if _h : β = 0 then i else HPc c x (i + 1) (predTm (x + i / c) β).repr
termination_by β
decreasing_by exact (predTm_spec (pos_iff_ne_zero.2 _h) _).2.2.1

theorem HPc_eq (c x : ℕ) : ∀ (β : Ordinal.{0}) (i : ℕ), HPc c x i β = i + Gc c x i β := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β IH =>
    intro i
    by_cases hβ : β = 0
    · subst hβ; rw [HPc, Gc_zero]; simp
    · rw [HPc, dif_neg hβ, Gc_pos hβ, IH _ (predTm_spec (pos_iff_ne_zero.2 hβ) _).2.2.1]
      omega

/-- **`TREE` dominates the canonical Hardy hierarchy** (`K + 2` labels, offset `x`). -/
theorem TREE_ge_HP (K x : ℕ) {β : Ordinal.{0}} (hβ : β ≤ levelBase (K + 1) 0) :
    ∃ seq : List (T (Fin (x + K + 2))), Bad seq ∧ HP x β ≤ x + seq.length := by
  obtain ⟨seq, hbad, hlen⟩ := TREE_ge_G K x hβ
  exact ⟨seq, hbad, by rw [HP_eq]; omega⟩

/-- **`K + 1` labels**: `TREE_{K+1}(7x) ≥ H^{P,7}_β`, i.e. `HPc 7 x 0 β`, for `β ≤ f_{K+1}(0)`. -/
theorem TREEk_ge_HPc (K x : ℕ) {β : Ordinal.{0}} (hβ : β ≤ levelBase (K + 1) 0) :
    ∃ seq : List (T (Fin (K + 1))), BadWL x seq ∧ seq.length = HPc 7 x 0 β := by
  obtain ⟨seq, hbad, hlen⟩ := TREEk_ge_Gc K x hβ
  exact ⟨seq, hbad, by rw [HPc_eq]; omega⟩

/-- **One label**: `tree(7x) ≥ H^{P,7}_β` below the small Veblen ordinal. -/
theorem tree_ge_HPc (x : ℕ) {β : Ordinal.{0}} (hβ : β ≤ levelBase 1 0) :
    ∃ seq : List (T Unit), BadW x seq ∧ seq.length = HPc 7 x 0 β := by
  obtain ⟨seq, hbad, hlen⟩ := tree_ge_Gc x hβ
  exact ⟨seq, hbad, by rw [HPc_eq]; omega⟩

end

end TreeLean
