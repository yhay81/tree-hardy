/-!
# Specification: trees, embeddings, `TREE` and `tree`

This file and `Spec/Graham.lean` are the trusted base: the main theorems in `Main.lean` are
stated only in terms of these definitions. No Mathlib.

The recursive embedding `Emb` is shown equivalent to Friedman's inf-preserving embedding in
`Check/InfEmb.lean`.
-/

namespace TreeLean

/-- Finite rooted trees with vertex labels in `L`.
Children are stored as a list; the embedding relation below does not depend on their order. -/
inductive T (L : Type) : Type where
  | node : L → List (T L) → T L

namespace T
variable {L : Type}

/-- A single vertex. -/
abbrev leaf (a : L) : T L := node a []

mutual
  /-- Number of vertices. -/
  def size : T L → Nat
    | node _ ts => 1 + sizeL ts
  /-- Total number of vertices of a forest. -/
  def sizeL : List (T L) → Nat
    | [] => 0
    | t :: ts => size t + sizeL ts
end

/-- Label- and inf-preserving embedding (Friedman's `≤` on labelled trees), in its
recursive form: `s` embeds in `t` iff `s` embeds in the subtree at some child of `t`,
or the roots carry the same label and the children of `s` embed into the subtrees at
pairwise distinct children of `t`. -/
inductive Emb : T L → T L → Prop where
  | sub {s : T L} {b : L} {ts : List (T L)} {t : T L} :
      t ∈ ts → Emb s t → Emb s (node b ts)
  | root (a : L) (ss ts : List (T L)) (f : Fin ss.length → Fin ts.length) :
      Function.Injective f → (∀ i, Emb (ss.get i) (ts.get (f i))) →
      Emb (node a ss) (node a ts)

end T

/-- A *bad sequence* for `TREE`: the `i`-th tree (1-indexed) has at most `i` vertices and
no tree embeds into a later one. -/
structure Bad {L : Type} (seq : List (T L)) : Prop where
  size_le : ∀ (i : Nat) (h : i < seq.length), (seq[i]).size ≤ i + 1
  no_emb : ∀ (i j : Nat) (hj : j < seq.length) (hij : i < j),
      ¬ T.Emb (seq[i]'(Nat.lt_trans hij hj)) seq[j]

/-- `IsTREE n m`: the longest bad sequence over `n` labels has length exactly `m`,
i.e. `TREE(n) = m`. -/
def IsTREE (n m : Nat) : Prop :=
  (∃ seq : List (T (Fin n)), Bad seq ∧ seq.length = m) ∧
  ∀ seq : List (T (Fin n)), Bad seq → seq.length ≤ m

/-- `TREE(n) ≥ m`. -/
def TREEge (n m : Nat) : Prop :=
  ∃ seq : List (T (Fin n)), Bad seq ∧ seq.length = m

/-- A bad sequence for `tree(n)`: unlabelled trees, the `i`-th (1-indexed) with at most
`i + n` vertices, none embedding into a later one. -/
structure BadW (n : Nat) (seq : List (T Unit)) : Prop where
  size_le : ∀ (i : Nat) (h : i < seq.length), (seq[i]).size ≤ i + 1 + n
  no_emb : ∀ (i j : Nat) (hj : j < seq.length) (hij : i < j),
      ¬ T.Emb (seq[i]'(Nat.lt_trans hij hj)) seq[j]

/-- A bad sequence for the weak function with labels in `L`: the `i`-th tree (1-indexed) has
at most `i + n` vertices, none embedding into a later one. For `L = Unit` this is `BadW`;
for `L = Fin k` it defines `TREE_k(n)`, the growth of `TREE` with a fixed number of labels. -/
structure BadWL {L : Type} (n : Nat) (seq : List (T L)) : Prop where
  size_le : ∀ (i : Nat) (h : i < seq.length), (seq[i]).size ≤ i + 1 + n
  no_emb : ∀ (i j : Nat) (hj : j < seq.length) (hij : i < j),
      ¬ T.Emb (seq[i]'(Nat.lt_trans hij hj)) seq[j]

/-- `tree(n) ≥ m`. -/
def WeakTreeGe (n m : Nat) : Prop := ∃ seq : List (T Unit), BadW n seq ∧ seq.length = m

/-- `tree(n) = m`. -/
def IsWeakTree (n m : Nat) : Prop :=
  WeakTreeGe n m ∧ ∀ seq : List (T Unit), BadW n seq → seq.length ≤ m

end TreeLean
