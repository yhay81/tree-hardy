import TreeLean.C.OrdinaryLeaf
import TreeLean.Proof.DescAlg
import TreeLean.Proof.Ordinal
import TreeLean.Proof.TREE3

/-!
# Ordinary TREE with a growing diagonal and only two reserved labels

After the first leaf, wrap a whole ordinary bad sequence in unary nodes with
one marker label. That label may already occur in the wrapped sequence. Its
leaf can follow all wrappers, and trees omitting the marker can follow that
leaf. Thus a prefix for `k+2` labels can fund a weak `k`-label descent with
initial budget `TREE(k+1)+2`.
-/

namespace TreeLean.OrdinaryDiagonal

theorem append_badWL {L : Type} {n : ℕ} {xs ys : List (T L)}
    (hx : BadWL n xs) (hy : BadWL (n + xs.length) ys)
    (hcross : ∀ s ∈ xs, ∀ t ∈ ys, ¬ T.Emb s t) : BadWL n (xs ++ ys) := by
  constructor
  · intro i hi
    by_cases hi' : i < xs.length
    · rw [List.getElem_append_left hi']; exact hx.size_le i hi'
    · simp only [List.length_append] at hi
      rw [List.getElem_append_right (by omega)]
      have := hy.size_le (i-xs.length) (by omega)
      omega
  · intro i j hj hij
    simp only [List.length_append] at hj
    by_cases hj' : j < xs.length
    · rw [List.getElem_append_left (hij.trans hj'), List.getElem_append_left hj']
      exact hx.no_emb i j hj' hij
    · rw [List.getElem_append_right (by omega : xs.length ≤ j)]
      by_cases hi' : i < xs.length
      · rw [List.getElem_append_left hi']
        exact hcross _ (List.getElem_mem _) _ (List.getElem_mem _)
      · rw [List.getElem_append_right (by omega : xs.length ≤ i)]
        exact hy.no_emb _ _ (by omega) (by omega)

/-- Each child of an embedded root embeds into the receiving tree. -/
theorem child_emb {L : Type} {s t : T L} (h : T.Emb s t) :
    ∀ a cs, s = .node a cs → ∀ c ∈ cs, T.Emb c t := by
  induction h with
  | sub hm _ ih => exact fun a cs he c hc => .sub hm (ih a cs he c hc)
  | root a ss ts f _ he _ =>
    rintro _ _ heq c hc
    cases heq
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    exact .sub (List.get_mem _ _) (he i)

def wrap {L : Type} (a : L) (s : T L) : T L := .node a [s]

theorem wrap_reflect {L : Type} (a : L) {s t : T L}
    (h : T.Emb (wrap a s) (wrap a t)) : T.Emb s t := by
  cases h with
  | sub hm he =>
    obtain rfl := List.mem_singleton.mp hm
    exact child_emb he _ _ rfl _ (by simp)
  | root _ _ _ f _ he =>
    have h := he 0
    rw [Fin.eq_zero (f 0)] at h
    exact h

end TreeLean.OrdinaryDiagonal
