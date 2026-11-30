import TreeLean.Spec.FinVeblenFGH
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

/-- The valuation on `K + 2`-labelled trees. -/
abbrev voK (K : ℕ) : T (Fin (K + 2)) → Ordinal.{0} :=
  voN (fun a : Fin (K + 2) => a.val = 0) (fun a => levelBase (a.val - 1))

theorem hbaseK (K : ℕ) : ∀ a : Fin (K + 2), ¬ (a.val = 0) → Nf (levelBase (a.val - 1)) :=
  fun _ _ => nf_levelBase _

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

theorem cl_of_isZ : ∀ t : VT, t.isZ = true → cl K t = []
  | VT.zero, _ => cl_zero K
  | VT.add p r, h => by
    simp only [isZ, Bool.and_eq_true] at h
    rw [cl_add, cl_of_isZ p h.1, cl_of_isZ r h.2]; rfl
  | VT.phi _ _ _, h => by simp [isZ] at h

/-! ## Values -/

theorem voK_sum (C : List (T (Fin (K + 2)))) : voK K (T.node 0 C) = S (C.map (voK K)) := by
  rw [voK, voN_node, if_pos (by simp)]

theorem voK_embK : ∀ u : U, voK K (embK K u) = ov u
  | .node a ts => by
    rw [embK, T.map, T.mapL_eq, voK_sum, ov_node, List.map_map]
    congr 1
    exact List.map_congr_left (fun t _ => voK_embK t)

theorem pnodes_map : ∀ (acc : List (T (Fin (K + 2)))) (L : List (List (T (Fin (K + 2))))),
    (pnodes K acc L).map (voK K) = psum (acc.map (voK K)) (L.map (List.map (voK K)))
  | _, [] => rfl
  | acc, C :: rest => by
    rw [pnodes, List.map_cons, voK_sum, pnodes_map (acc ++ C) rest, List.map_cons, psum,
      List.map_append]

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

theorem voK_cl : ∀ t : VT, levOK K t = true → (cl K t).map (voK K) = ex t := by
  intro t
  induction t using VT.ind with
  | hz => intro; rw [cl_zero, ex_zero]; rfl
  | ha p r ihp ihr =>
    intro h
    simp only [levOK, Bool.and_eq_true] at h
    rw [cl_add, ex_add, List.map_append, ihp h.1, ihr h.2]
  | hp ℓ args γ iha ihγ =>
    intro h
    simp only [levOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
      id_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
    obtain ⟨⟨hℓ, hargs⟩, hγ⟩ := h
    have hE : (args.map (cl K)).map (List.map (voK K)) = args.map ex := by
      rw [List.map_map]
      exact List.map_congr_left (fun a ha => iha a ha (hargs a ha))
    have hF : ((args.map (cl K)).flatten ++ cl K γ).map (voK K) =
        (args.map ex).flatten ++ ex γ := by
      rw [List.map_append, List.map_flatten, hE, ihγ hγ]
    rw [cl_phi, ex_phi]
    split_ifs with hc
    · rw [List.map_singleton, voK_sum, ihγ hγ]
    · rw [List.map_singleton]
      congr 1
      rw [voK, voN_node]
      have hlab : (labL K ℓ).val = ℓ + 1 := by simp [labL]; omega
      rw [if_neg (by rw [hlab]; omega), hlab, Nat.add_sub_cancel, List.map_append,
        List.map_singleton]
      change phiVal (levelBase ℓ) ((pnodes K [] (args.map (cl K))).map (voK K) ++
        [voK K (T.node 0 ((args.map (cl K)).flatten ++ cl K γ))]) = _
      rw [pnodes_map, voK_sum, hF, hE, List.map_nil]
      congr 1
      exact phiVal_sorted (psum_pairwise _ _).1
        (fun y hy => by simpa using psum_le_last [] (args.map ex) (ex γ) y hy)

/-- **The code carries the natural value.** -/
theorem voK_E (t : VT) (h : levOK K t = true) : voK K (E K t) = wv t := by
  rw [E, voK_sum, voK_cl K t h]; rfl

end

end TreeLean
