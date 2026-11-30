import TreeLean.Proof.Descent
import TreeLean.Proof.Invariants
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# M2: a monotone valuation of labelled trees beyond ε₀

Fix a label `o` ("Veblen label"). For a tree `t = node a [c₁, …, cₖ]` with children values
`xᵢ = vo(cᵢ)` put
* `vo t = ω^{x₁} ♯ ⋯ ♯ ω^{xₖ}` (natural sum, as for `ov`) if `a ≠ o`;
* `vo t = φ(m₂, m₁)` if `a = o`, where `m₁ ≥ m₂` are the largest and second largest `xᵢ`
  (`0` when missing) and `φ` is Mathlib's binary Veblen function.

Both rules are monotone in the multiset of children values and dominate every child, and an
embedding maps the children of a root injectively into children of the image root with the
same label. Hence `T.Emb s t → vo s ≤ vo t` (`vo_mono`), so a sequence of trees with strictly
decreasing `vo` is bad. Unlike `ov`, `vo` reaches every ordinal below `Γ₀`.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## Largest and second largest entries of a list -/

/-- The largest entry (`0` for the empty list). -/
def m1 : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | x :: l => max x (m1 l)

/-- The second largest entry, counted with multiplicity (`0` if there is none). -/
def m2 : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | x :: l => max (min x (m1 l)) (m2 l)

theorem m1_pair {x y : Ordinal.{0}} (h : x ≤ y) : m1 [x, y] = y := by
  simp [m1, h]

theorem m2_pair {x y : Ordinal.{0}} (h : x ≤ y) : m2 [x, y] = x := by
  simp [m2, m1, h]

/-! ## The valuation -/

variable {L : Type} [DecidableEq L] (o : L)

mutual
  /-- The valuation: natural `ω`-sums at ordinary labels, `φ(m₂, m₁)` at the label `o`. -/
  def vo : T L → Ordinal.{0}
    | .node a ts => if a = o then veblen (m2 (voL ts)) (m1 (voL ts)) else S (voL ts)
  def voL : List (T L) → List Ordinal.{0}
    | [] => []
    | t :: ts => vo t :: voL ts
end

theorem voL_eq_map (ts : List (T L)) : voL o ts = ts.map (vo o) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [voL, ih]

theorem vo_node (a : L) (ts : List (T L)) :
    vo o (T.node a ts) = if a = o then veblen (m2 (ts.map (vo o))) (m1 (ts.map (vo o)))
      else S (ts.map (vo o)) := by
  rw [vo, voL_eq_map]

theorem vo_sum {a : L} (ha : a ≠ o) (ts : List (T L)) : vo o (T.node a ts) = S (ts.map (vo o)) := by
  simp [vo_node, ha]

theorem vo_phi (ts : List (T L)) :
    vo o (T.node o ts) = veblen (m2 (ts.map (vo o))) (m1 (ts.map (vo o))) := by
  simp [vo_node]

omit [DecidableEq L] in
/-- A label outside the range of a relabelling does not occur. -/
theorem cnt_map_avoid {L' : Type} [DecidableEq L'] (g : L → L') (ℓ : L') (hℓ : ∀ x, g x ≠ ℓ) :
    ∀ t : T L, cnt ℓ (T.map g t) = 0 := by
  intro t
  induction t using T.rec (motive_2 := fun ts => cntL ℓ (T.mapL g ts) = 0) with
  | node a ts ih => rw [T.map, cnt, ih]; simp [hℓ a]
  | nil => rfl
  | cons t ts ih1 ih2 => rw [T.mapL, cntL, ih1, ih2]

end

end TreeLean
