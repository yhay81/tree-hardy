import TreeLean.Spec.Defs

/-!
# Specification: trees whose labels form a chain

Kruskal's theorem with labels from a quasi-order `r`: a vertex may be sent to a vertex whose
label is `r`-above its own. With `r = Eq` this is Friedman's embedding `T.Emb`
(`C.embR_eq_iff`); with `r = chainLe` the `k` labels form the chain `0 < 1 < ⋯ < k-1`.
Trees with labels in `ℕ` and their weight (vertices plus labels) close the file. No Mathlib.
-/

namespace TreeLean

namespace T
variable {L : Type}

/-- Inf-preserving embedding in which labels may increase along `r`: `s` embeds in `t` iff
`s` embeds in the subtree at some child of `t`, or the root label of `s` is `r`-below that of
`t` and the children of `s` embed into the subtrees at pairwise distinct children of `t`. -/
inductive EmbR (r : L → L → Prop) : T L → T L → Prop where
  | sub {s : T L} {b : L} {ts : List (T L)} {t : T L} :
      t ∈ ts → EmbR r s t → EmbR r s (node b ts)
  | root (a b : L) (ss ts : List (T L)) (f : Fin ss.length → Fin ts.length) :
      r a b → Function.Injective f → (∀ i, EmbR r (ss.get i) (ts.get (f i))) →
      EmbR r (node a ss) (node b ts)

end T

/-- The labels `Fin k` ordered as the chain `0 < 1 < ⋯ < k-1`. -/
def chainLe {k : Nat} (a b : Fin k) : Prop := a.val ≤ b.val

/-- A bad sequence for the weak function with labels ordered by `r`: the `i`-th tree
(1-indexed) has at most `i + n` vertices, none embedding into a later one. -/
structure BadWLR {L : Type} (r : L → L → Prop) (n : Nat) (seq : List (T L)) : Prop where
  size_le : ∀ (i : Nat) (h : i < seq.length), (seq[i]).size ≤ i + 1 + n
  no_emb : ∀ (i j : Nat) (hj : j < seq.length) (hij : i < j),
      ¬ T.EmbR r (seq[i]'(Nat.lt_trans hij hj)) seq[j]

/-! ## Natural-number labels -/

namespace T

mutual
  /-- Sum of the labels of a tree with natural-number labels. -/
  def labSum : T Nat → Nat
    | node a ts => a + labSumL ts
  /-- Sum of the labels of a forest. -/
  def labSumL : List (T Nat) → Nat
    | [] => 0
    | t :: ts => labSum t + labSumL ts
end

/-- The weight of a tree with labels in `ℕ`: each vertex costs one plus its label, i.e. the
labels are written in unary. -/
def weight (t : T Nat) : Nat := size t + labSum t

end T

/-- A bad sequence of trees with labels in `ℕ`, ordered as usual: the `i`-th tree (1-indexed)
has weight at most `i + n`, and none embeds into a later one with labels allowed to increase. -/
structure BadNat (n : Nat) (seq : List (T Nat)) : Prop where
  weight_le : ∀ (i : Nat) (h : i < seq.length), (seq[i]).weight ≤ i + 1 + n
  no_emb : ∀ (i j : Nat) (hj : j < seq.length) (hij : i < j),
      ¬ T.EmbR (fun a b : Nat => a ≤ b) (seq[i]'(Nat.lt_trans hij hj)) seq[j]

end TreeLean
