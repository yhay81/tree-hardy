import TreeLean.C.OrdinaryGapOne
import TreeLean.C.SecondTree
import TreeLean.C.FiniteLabelComparison
import TreeLean.C.CapWindow
import TreeLean.Spec.FinVeblenFS
import TreeLean.Proof.VTValue
import TreeLean.Proof.TREEM5

/-!
# The canonical input shift for the next ordinary TREE value

For shifts zero through five, one or two canonical limit steps give an index
strictly below the first cap. A small index there cannot use a nonempty argument
list at the top level. Unary chains above that index supply a long bad sequence
in the same-colour branch of the second-tree classification.
-/

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C.FiniteLabel

/-- A nonzero leading argument at level `K` reaches the first cap. -/
theorem first_cap_le_phi (K : ℕ) {a : VT} (ha : 0 < a.repr) (A : List VT) (g : VT) :
    (cap K 0).repr ≤ (VT.phi K (a :: A) g).repr := by
  have mono : Monotone (fun d => (cap K d).repr) :=
    monotone_nat_of_le_succ (fun d => (cap_lt_next K d).le)
  apply (mono (Nat.zero_le A.length)).trans
  change (cap K A.length).repr ≤ _
  rw [cap_repr, repr_phi, List.map_cons]
  have hz : List.Forall₂ (· ≤ ·) (List.replicate A.length (0 : Ordinal.{0})) (A.map VT.repr) := by
    induction A with
    | nil => exact .nil
    | cons b bs ih => simpa only [List.length_cons, List.replicate_succ, List.map_cons] using
        (List.Forall₂.cons (show (0 : Ordinal.{0}) ≤ b.repr from zero_le) ih)
  exact Phi_mono (nf_levelBase K) (.cons (Order.one_le_iff_pos.mpr ha) hz) zero_le

end TreeLean.GapOne
