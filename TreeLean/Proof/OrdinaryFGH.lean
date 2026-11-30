import TreeLean.Proof.OrdinaryDiagonalLower
import TreeLean.Proof.OrdinaryLimit
import TreeLean.Proof.TREEkFGH

/-!
# Prefix bounds and textbook descents for ordinary TREE

An attained long prefix can pay the initial budget of a weak descent.
The textbook descent below is encoded using only its own alphabet so
that the marker construction can append it to an ordinary prefix.
-/

namespace TreeLean.OrdinaryDiagonal

/-- At numerical input one, every guarded branch of the hierarchy returns two. -/
theorem fghS_at_one (S : VT → ℕ → VT) (t : VT) : fghS S t 1 = 2 := by
  rw [fghS]
  split
  · rfl
  · split
    · split
      · simpa only [Function.iterate_one] using fghS_at_one S t.predT
      · rfl
    · dsimp only
      split
      · exact fghS_at_one S (S t 1)
      · rfl
termination_by t.repr

/-- An attained ordinary prefix long enough to fund linear starting budgets. -/
theorem initial_prefix : ∀ k : ℕ, ∃ p, TREEge (k+3) p ∧ 9000100 + 35*k ≤ p
  | 0 => by
    obtain ⟨xs, hx, hlen⟩ := TREE3_gt_graham
    have hg : 9000100 ≤ graham := by
      change 9000100 ≤ a (grahamSeq 63) 3
      calc 9000100 ≤ a 2 3 := by simp [a, arrow]
           _ ≤ _ := a_level_mono (by have := four_le_grahamSeq 63; omega) (by decide)
    exact ⟨xs.length, ⟨xs, hx, rfl⟩, by omega⟩
  | k+1 => by
    obtain ⟨p, hp, h⟩ := initial_prefix k
    exact ⟨_, double_length hp, by omega⟩

/-- After the initial budget, each step of a textbook descent is witnessed
by a tree in the original `K+2` labels. -/
private theorem weak_of_desc {K N m : ℕ} {x y : T (Fin (K+2))}
    (h : DescV (voK K) N x y m) (hx : ∃ cs, x = .node 0 cs) :
    ∃ xs : List (T (Fin (K+2))), BadWL N xs ∧ xs.length = m+1 := by
  obtain ⟨f, _, hsize, hdec⟩ := h.pairwise (fun cs => voK_sum K cs) hx
  let xs := List.ofFn (fun i : Fin (m+1) => f i)
  refine ⟨xs, ⟨?_, ?_⟩, by simp [xs]⟩
  · intro i hi
    have hi' : i < m+1 := by simpa only [xs, List.length_ofFn] using hi
    simp only [xs, List.getElem_ofFn]
    have := hsize i (by omega)
    omega
  · intro i j hj hij
    have hj' : j < m+1 := by simpa only [xs, List.length_ofFn] using hj
    simp only [xs, List.getElem_ofFn]
    exact not_emb_of_voN_lt (hbaseK K) (hdec i j hij (by omega))

/-- First consume the `ω^3` booster beside the code of `t`, then consume the
code at the Hardy budget. Including the initial offset and both endpoints
gives a strict length comparison. -/
theorem textbook_tail (K : ℕ) (t : VT) (hok : levOK K t = true) (n N : ℕ)
    (hN : 2*(ts t+1) + n + 200 ≤ N) :
    ∃ xs : List (T (Fin (K+2))), BadWL N xs ∧ fghT t n < N + xs.length := by
  let s := ts t + 1
  let z := (E K t).size
  let O := N-z
  have hsize : z ≤ s := size_E_le K t
  change 2*s+n+200 ≤ N at hN
  have hO : O + T.sizeL [E K t] = N := by simp [O, T.sizeL]; change N-z+z = N; omega
  obtain ⟨m₁, hm₁, d₁⟩ := good_embK K (good_star3 O (by dsimp [O]; omega))
  have d := d₁.ctx [E K t]
  rw [hO] at d
  simp only [ctx, List.cons_append, List.nil_append] at d
  have hb := booster_ΨM s n O (by dsimp [O]; omega) (by dsimp [O]; omega) (by dsimp [O]; omega)
  have hbudget : ΨM s n ≤ N+m₁ := by have : O ≤ N := Nat.sub_le _ _; omega
  obtain ⟨m₂, hm₂, d₂⟩ := (hardy_vt K t hok n).mono hbudget
  obtain ⟨xs, hx, hlen⟩ := weak_of_desc (d.trans d₂) ⟨_, rfl⟩
  change fghT t n - ΨM s n ≤ m₂ at hm₂
  exact ⟨xs, hx, by omega⟩

end TreeLean.OrdinaryDiagonal
