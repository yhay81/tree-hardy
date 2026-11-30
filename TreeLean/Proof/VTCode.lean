import TreeLean.Spec.FinVeblenFS
import TreeLean.Proof.VTValue
import TreeLean.Proof.LabelN
import TreeLean.Proof.FGH

/-!
# M4b: coding terms as `K + 2`-labelled trees

Label `0` is a sum vertex (value `S` of the children), label `ℓ + 1` a level-`ℓ` finitary Veblen
vertex (value `φ^{(ℓ)}` of the sorted children). A term `t` is coded by `E K t = node 0 (cl K t)`,
where `cl` mirrors the exponent list `ex` of `Proof/VTValue.lean`: a Veblen term gets one vertex
whose children are the partial sums `node 0 (C₁ ++ ⋯ ++ C_i)` of its arguments and the full sum
`node 0 (C₁ ++ ⋯ ++ C_k ++ cl γ)`. Then the value of `E K t` is `wv t` (`voK_E`), provided all
levels of `t` are `≤ K` (`levOK`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-- All levels occurring in the term are `≤ K`. -/
def levOK (K : ℕ) : VT → Bool
  | VT.zero => true
  | VT.add p r => levOK K p && levOK K r
  | VT.phi ℓ args γ => decide (ℓ ≤ K) && (args.map (levOK K)).all id && levOK K γ

/-- The label of a level-`ℓ` vertex. -/
def labL (K ℓ : ℕ) : Fin (K + 2) := ⟨min (ℓ + 1) (K + 1), by omega⟩

/-- Partial-sum vertices. -/
def pnodes (K : ℕ) : List (T (Fin (K + 2))) → List (List (T (Fin (K + 2)))) →
    List (T (Fin (K + 2)))
  | _, [] => []
  | acc, C :: rest => T.node 0 (acc ++ C) :: pnodes K (acc ++ C) rest

/-- The exponent trees of a term. -/
def cl (K : ℕ) : VT → List (T (Fin (K + 2)))
  | VT.zero => []
  | VT.add p r => cl K p ++ cl K r
  | VT.phi ℓ args γ =>
    if ℓ = 0 ∧ args.all VT.isZ = true then [T.node 0 (cl K γ)]
    else [T.node (labL K ℓ) (pnodes K [] (args.map (cl K)) ++
      [T.node 0 ((args.map (cl K)).flatten ++ cl K γ)])]

/-- The code of a term: a sum vertex over its exponent trees. -/
def E (K : ℕ) (t : VT) : T (Fin (K + 2)) := T.node 0 (cl K t)

/-- Unlabelled gadgets as sum-only trees. -/
def embK (K : ℕ) (u : U) : T (Fin (K + 2)) := u.map (fun _ => 0)

variable (K : ℕ)

theorem cl_zero : cl K VT.zero = [] := by rw [cl]

theorem cl_add (p r : VT) : cl K (VT.add p r) = cl K p ++ cl K r := by rw [cl]

theorem cl_phi (ℓ : ℕ) (args : List VT) (γ : VT) : cl K (VT.phi ℓ args γ) =
    if ℓ = 0 ∧ args.all VT.isZ = true then [T.node 0 (cl K γ)]
    else [T.node (labL K ℓ) (pnodes K [] (args.map (cl K)) ++
      [T.node 0 ((args.map (cl K)).flatten ++ cl K γ)])] := by
  rw [cl]

/-! ## Values -/

theorem psum_pairwise : ∀ (acc : List Ordinal.{0}) (L : List (List Ordinal.{0})),
    (psum acc L).Pairwise (· ≤ ·) ∧ ∀ v ∈ psum acc L, S acc ≤ v
  | _, [] => by simp [psum]
  | acc, E :: rest => by
    obtain ⟨h1, h2⟩ := psum_pairwise (acc ++ E) rest
    refine ⟨List.pairwise_cons.2 ⟨h2, h1⟩, fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact S_le_append _ _
    · exact (S_le_append _ _).trans (h2 v hv)

theorem psum_le_last : ∀ (acc : List Ordinal.{0}) (L : List (List Ordinal.{0}))
    (R : List Ordinal.{0}), ∀ v ∈ psum acc L, v ≤ S (acc ++ L.flatten ++ R)
  | _, [], _, v, hv => by simp [psum] at hv
  | acc, E :: rest, R, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · rw [List.flatten_cons, List.append_assoc, List.append_assoc, ← List.append_assoc acc]
      exact S_le_append _ _
    · have := psum_le_last (acc ++ E) rest R v hv
      rwa [List.flatten_cons, ← List.append_assoc acc]

/-- The value of a vertex with ascending children. -/
theorem phiVal_sorted {g : Ordinal.{0} → Ordinal.{0}} {l : List Ordinal.{0}} {x : Ordinal.{0}}
    (hl : l.Pairwise (· ≤ ·)) (hx : ∀ y ∈ l, y ≤ x) : phiVal g (l ++ [x]) = Phi g l x := by
  have hp : List.Perm (l ++ [x]) (x :: l.reverse) :=
    (List.perm_append_singleton x l).trans (List.Perm.cons x (List.reverse_perm l).symm)
  have hs : sortDesc (l ++ [x]) = x :: l.reverse := by
    rw [sortDesc_congr hp]
    apply sortDesc_eq_of_pairwise
    refine List.pairwise_cons.2 ⟨fun y hy => hx y (List.mem_reverse.1 hy), ?_⟩
    rw [List.pairwise_reverse]
    exact hl
  rw [phiVal, hs]
  simp

end

end TreeLean
