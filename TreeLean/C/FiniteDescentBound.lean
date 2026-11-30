import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.ChainOfFn

/-! # A uniform length bound for descents with finite choices at each position -/

namespace TreeLean.C

/-- If the choices at position `j` form a finite set, all descending lists
have a common finite length bound. The allowed set may grow arbitrarily with
`j`. The relation need only be well founded. -/
theorem finite_descent_length_bound {X : Type*} {r : X → X → Prop}
    (wf : WellFounded r) (F : ℕ → Finset X) :
    ∃ M, ∀ xs : List X, xs.IsChain (fun a b => r b a) →
      (∀ j (hj : j < xs.length), xs[j] ∈ F j) → xs.length ≤ M := by
  classical
  let allowed (i : ℕ) (xs : List X) := ∀ j (hj : j < xs.length), xs[j] ∈ F (i+j)
  have tail {i : ℕ} {x : X} {xs : List X} (h : allowed i (x :: xs)) : allowed (i+1) xs := by
    intro j hj
    have hpos := h (j+1) (by simpa using hj)
    change xs[j] ∈ F (i+(j+1)) at hpos
    exact (show i+(j+1) = i+1+j by omega) ▸ hpos
  have boundsFrom (x : X) : ∀ i, ∃ M, ∀ xs : List X,
      (x :: xs).IsChain (fun a b => r b a) → allowed i xs → xs.length ≤ M := by
    induction x using wf.induction with
    | h x ih =>
      intro i
      let B (y : X) := if hy : r y x then (ih y hy (i+1)).choose else 0
      refine ⟨(F i).sup B + 1, ?_⟩
      rintro (_ | ⟨y, ys⟩) hc ha
      · simp
      obtain ⟨hy, hys⟩ := List.isChain_cons_cons.1 hc
      have hb : ys.length ≤ B y := by
        simpa only [B, dite_eq_left hy] using (ih y hy (i+1)).choose_spec ys hys (tail ha)
      have hmem := ha 0 (by simp)
      change y ∈ F (i+0) at hmem
      rw [Nat.add_zero] at hmem
      exact Nat.succ_le_succ (hb.trans (Finset.le_sup hmem))
  choose B hB using fun x => boundsFrom x 1
  refine ⟨(F 0).sup B + 1, ?_⟩
  rintro (_ | ⟨x, xs⟩) hc ha
  · simp
  have hx := ha 0 (by simp)
  change x ∈ F 0 at hx
  have h : allowed 0 (x :: xs) := by simpa [allowed] using ha
  exact Nat.succ_le_succ ((hB x xs hc (tail h)).trans (Finset.le_sup hx))

/-- The same bound for a family indexed by a finite initial segment. -/
theorem finite_descent_family_bound {X : Type*} {r : X → X → Prop}
    (wf : WellFounded r) (F : ℕ → Finset X) :
    ∃ M, ∀ n (f : Fin n → X), (∀ i j, i < j → r (f j) (f i)) →
      (∀ i, f i ∈ F i.val) → n ≤ M := by
  obtain ⟨M, hm⟩ := finite_descent_length_bound wf F
  refine ⟨M, fun n f hf hmem => ?_⟩
  have hc : (List.ofFn f).IsChain (fun a b => r b a) := by
    apply List.isChain_ofFn.2
    intro i hi
    exact hf _ _ (Nat.lt_succ_self i)
  have h := hm (List.ofFn f) hc (fun j hj => by
    simpa using hmem ⟨j, by simpa using hj⟩)
  simpa using h

end TreeLean.C
