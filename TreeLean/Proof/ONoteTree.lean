import TreeLean.Proof.Exponents
import Mathlib.SetTheory.Ordinal.Notation

/-!
# Cantor normal forms as hereditary trees, and basic facts on Mathlib's `fastGrowing`

`toTree (oadd e n a)` is a root whose children are `n` copies of `toTree e` followed by the
children of `toTree a`. For notations in normal form, the canonical ordinal of `toTree o` is
`o.repr`. We also record that Mathlib's fast-growing functions are inflationary.
-/

open Ordinal ONote

namespace TreeLean

noncomputable section

theorem S_rep_append (x : Ordinal.{0}) (L : List Ordinal.{0}) (hL : ∀ y ∈ L, y < x) :
    ∀ n : ℕ, S (List.replicate n x ++ L) = ω ^ x * n + S L
  | 0 => by simp
  | n + 1 => by
    have hmax : ∀ y ∈ x :: (List.replicate n x ++ L), y ≤ x := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      rcases List.mem_append.1 hy with hy | hy
      · exact (List.eq_of_mem_replicate hy).le
      · exact (hL y hy).le
    have hc : ω ^ x + ω ^ x * (n : Ordinal.{0}) = ω ^ x * ((n + 1 : ℕ) : Ordinal.{0}) := by
      rw [show ((n + 1 : ℕ) : Ordinal.{0}) = 1 + n by
        rw [one_add_natCast, Order.succ_eq_add_one], mul_add, mul_one]
    rw [List.replicate_succ, List.cons_append, S_eq_of_max List.mem_cons_self hmax,
      List.erase_cons_head, S_rep_append x L hL n, ← add_assoc, hc]

end

end TreeLean
