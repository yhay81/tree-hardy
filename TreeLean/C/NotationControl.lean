import TreeLean.C.OneLabelResidual

/-!
# Size of the expanded first residual

The [forward estimate for Theorem T3(iii)](https://github.com/yhay81/natural-well-orderings/blob/4c5eb956d4801426013bfb96e495fdc9fd77e867/docs/results/proof-T3-EA-descent.md)
counts disjoint input subtrees separately when a constructor duplicates their images.
Here the repeated pieces are prefixes of the children of the forbidden tree.
Counting their uses directly bounds the fully expanded name in the vertex
norm used by the tree function.
-/

namespace TreeLean.C.OneLabel

private theorem prefix_cost_append (pre : List Nm) (rest : List Nm) :
    ∀ ws : List Nm, namesSize (prefixLabels (pre ++ ws) rest) =
      namesSize (prefixLabels ws rest) + rest.length * namesSize pre := by
  induction rest with
  | nil => simp [prefixLabels, namesSize]
  | cons w rest ih =>
    intro ws
    simp only [prefixLabels, namesSize, nameSize, List.append_assoc,
      ih (ws ++ [w]), namesSize_append, List.length_cons, Nat.succ_mul]
    omega

private def forestCost {L : Type} (cs : List (T L)) :=
  namesSize (prefixLabels [] (cs.map fun c => wordN (residual c)))

/-- The first child occurs once in each of the remaining prefix labels. -/
private theorem forestCost_cons {L : Type} (c : T L) (cs : List (T L)) :
    forestCost (c :: cs) =
      (cs.length + 1) * (nameSize (residual c) + 2) + 3 + forestCost cs := by
  let w := wordN (residual c)
  let ws := cs.map fun child => wordN (residual child)
  have h := prefix_cost_append [w] ws []
  simp only [List.append_nil] at h
  change namesSize (.sumL [default, .prodL [w]] :: prefixLabels [w] ws) = _
  simp only [namesSize, nameSize, h]
  change 1 + (namesSize [w] + 1 + 0) + 1 +
      (forestCost cs + ws.length * namesSize [w]) = _
  have hw : namesSize [w] = nameSize (residual c) + 2 := by
    simp [w, wordN, namesSize, nameSize]; omega
  rw [hw, show ws.length = cs.length by simp [ws], Nat.add_mul]
  omega

private theorem forest_count {L : Type} (cs : List (T L)) : cs.length ≤ T.sizeL cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : 0 < c.size := by cases c; simp [T.size]
    simp only [List.length_cons, T.sizeL]; omega

mutual
  /-- Every forbidden tree has an expanded first residual of size at most
  `3 * 2^t.size - 5`. A leaf and its unary extension attain equality. -/
  theorem residual_size_shifted {L : Type} : ∀ t : T L,
      nameSize (residual t) + 5 ≤ 3 * 2 ^ t.size
    | .node a cs => by
      rw [residual_eq, nameSize, Finset.card_empty, Nat.add_zero, T.size, pow_add]
      change forestCost cs + 1 + 5 ≤ _
      have h := forestCost_bound cs
      omega

  private theorem forestCost_bound {L : Type} : ∀ cs : List (T L),
      forestCost cs + 6 ≤ 6 * 2 ^ T.sizeL cs
    | [] => by rfl
    | c :: cs => by
      have hc := residual_size_shifted c
      have hs := forestCost_bound cs
      have hcopies : cs.length + 1 ≤ 2 ^ T.sizeL cs :=
        (Nat.succ_le_succ (forest_count cs)).trans Nat.lt_two_pow_self
      have hroot : 2 ≤ 2 ^ c.size := by
        have hp : 1 ≤ c.size := by cases c; simp [T.size]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hp
      have hmul := Nat.mul_le_mul hcopies hc
      have hpad := Nat.mul_le_mul_left (2 ^ T.sizeL cs) hroot
      rw [forestCost_cons, T.sizeL, pow_add]
      nlinarith
end

end TreeLean.C.OneLabel
