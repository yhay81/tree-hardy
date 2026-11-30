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

/-- The children of a tree. -/
def kids : U → List U
  | .node _ cs => cs

theorem node_kids (t : U) : T.node () (kids t) = t := by cases t; rfl

theorem ov_eq_kids (t : U) : ov t = S ((kids t).map ov) := by
  cases t with | node _ cs => rw [ov_node]; rfl

/-- Hereditary-tree coding of ordinal notations. -/
def toTree : ONote → U
  | .zero => lf
  | .oadd e n a => .node () (List.replicate n (toTree e) ++ kids (toTree a))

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

theorem ov_toTree_aux : ∀ {o : ONote} {b : Ordinal.{0}}, NFBelow o b →
    ov (toTree o) = ONote.repr o ∧ ∀ c ∈ kids (toTree o), ov c < b
  | _, _, .zero => ⟨by simp [toTree], fun c hc => by simp [toTree, kids, lf] at hc⟩
  | _, _, @NFBelow.oadd' e n a eb b he ha hlt => by
    obtain ⟨ie, _⟩ := ov_toTree_aux he
    obtain ⟨ia, ka⟩ := ov_toTree_aux ha
    refine ⟨?_, ?_⟩
    · rw [toTree, ov_node, List.map_append, List.map_replicate, ie, S_rep_append]
      · rw [ONote.repr, ← ia, ov_eq_kids (toTree a)]
      · intro y hy
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        exact ka c hc
    · intro c hc
      simp only [toTree, kids] at hc
      rcases List.mem_append.1 hc with hc | hc
      · rw [List.eq_of_mem_replicate hc, ie]; exact hlt
      · exact (ka c hc).trans hlt

/-- The canonical ordinal of the coding tree is the ordinal denoted. -/
theorem ov_toTree (o : ONote) [h : NF o] : ov (toTree o) = ONote.repr o := by
  obtain ⟨b, hb⟩ := h.out
  exact (ov_toTree_aux hb).1

theorem size_toTree_oadd (e : ONote) (n : ℕ+) (a : ONote) :
    (toTree (.oadd e n a)).size = n * (toTree e).size + (toTree a).size := by
  conv_rhs => rw [← node_kids (toTree a)]
  simp only [toTree, T.size, sizeL_append, sizeL_replicate]
  omega

/-! ## Mathlib's fast-growing hierarchy is inflationary -/

theorem iterate_infl (g : ℕ → ℕ) (hg : ∀ m, m ≤ g m ∧ (1 ≤ m → m < g m)) :
    ∀ k n, n + (if 1 ≤ n then k else 0) ≤ g^[k] n := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply']
    have h1 := ih n
    have h2 := hg (g^[k] n)
    split_ifs at h1 ⊢ with hn
    · have := h2.2 (by omega); omega
    · omega

theorem fastGrowing_infl (o : ONote) :
    ∀ n, n ≤ fastGrowing o n ∧ (1 ≤ n → n < fastGrowing o n) := by
  have hp := fundamentalSequence_has_prop o
  rcases e : fundamentalSequence o with (_ | a) | f
  · rw [fastGrowing_zero' o e]; intro n; simp
  · rw [e] at hp
    have ha : a < o := by rw [lt_def, hp.1]; exact Order.lt_succ _
    have IH := fastGrowing_infl a
    rw [fastGrowing_succ o e]
    intro n
    have := iterate_infl _ IH n n
    show n ≤ (fastGrowing a)^[n] n ∧ (1 ≤ n → n < (fastGrowing a)^[n] n)
    split_ifs at this <;> exact ⟨by omega, fun _ => by omega⟩
  · rw [e] at hp
    rw [fastGrowing_limit o e]
    intro n
    have hf : f n < o := (hp.2.1 n).2.1
    exact fastGrowing_infl (f n) n
termination_by o

end

end TreeLean
