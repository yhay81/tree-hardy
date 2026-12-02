import TreeLean.Semantic.Lower

/-! # Sampling the finite levels at the Hardy endpoint

Below Λ the fundamental sequences are unchanged. At Λ, input x selects the finite level
Θ_{f(x)}. The fixed-level bounds determine exactly which inputs reach TREE(n).
-/
namespace TreeLean.Semantic.LevelSampling

open Ordinal Order TreeLean.Theta TreeLean.FDW

noncomputable section

/-- Install the sampled sequence at Λ, retaining the chosen system at every other ordinal. -/
def steps (f : ℕ → ℕ) (below : LimitSteps := semSteps) : LimitSteps :=
  below.replaceRow limitOrdinal (fun n => collapse (weight * f n)) (fun n => collapse_level_lt_top (f n))

theorem strictMono {f : ℕ → ℕ} (hf : StrictMono f) {a : Ordinal.{0}}
    (ha : a ≤ limitOrdinal) (hl : IsSuccLimit a) : StrictMono ((steps f).bracket a) := by
  intro i j hij
  by_cases h : a = limitOrdinal
  · subst a
    simpa [steps, sem_top] using sem_strictMono ha hl (hf hij)
  · simpa [steps, h] using sem_strictMono ha hl hij

theorem cofinal {f : ℕ → ℕ} (hf : StrictMono f) {a b : Ordinal.{0}}
    (ha : a ≤ limitOrdinal) (hl : IsSuccLimit a) (hb : b < a) :
    ∃ n, b < (steps f).bracket a n := by
  obtain ⟨n, hn⟩ := sem_cofinal ha hl hb
  refine ⟨n, ?_⟩
  by_cases h : a = limitOrdinal
  · subst a
    simpa [steps, sem_top] using hn.trans_le ((sem_strictMono ha hl).monotone (hf.id_le n))
  · simpa [steps, h] using hn

/-- A run below Λ never uses its resampled endpoint sequence. -/
theorem hardy_below (f : ℕ → ℕ) {a : Ordinal.{0}} (ha : a < limitOrdinal) (x : ℕ)
    (below : LimitSteps := semSteps) : hardy (steps f below) a x = hardy below a x :=
  below.hardy_replaceRow_of_lt _ _ ha x

/-- At Λ the resampling changes the level and preserves the numerical input. -/
theorem hardy_endpoint (f : ℕ → ℕ) (x : ℕ) (below : LimitSteps := semSteps) :
    hardy (steps f below) limitOrdinal x = hardy below (collapse (weight * f x)) x :=
  below.hardy_replaceRow _ _ (eps_limit top_epsilon) x

/-- The endpoint at input x lies between the next two TREE values after level f(x). -/
theorem between {f : ℕ → ℕ} (hf : StrictMono f) {x : ℕ} (hx : 2 ≤ x) :
    treeNumber (f x + 1) < hardy (steps f) limitOrdinal x ∧
    hardy (steps f) limitOrdinal x < treeNumber (f x + 2) := by
  rw [hardy_endpoint]
  have hxf : x ≤ f x := hf.id_le x
  have htx : x ≤ treeNumber (f x) := hxf.trans (treeNumber_strictMono.id_le _)
  constructor
  · simpa using treeNumber_lt_hardy_level (n := f x + 1) (by omega) hx
  · simpa using level_lt_TREE_of_le_two_labels_back (n := f x + 2) (x := x)
      (by omega) (by simpa using htx)

/-- For n ≥ 3, the covering inputs are exactly the x ≥ 2 with f(x) ≥ n−1. -/
theorem reaches_iff {f : ℕ → ℕ} (hf : StrictMono f) (hzero : f 0 = 0) {n x : ℕ} (hn : 3 ≤ n) :
    treeNumber n ≤ hardy (steps f) limitOrdinal x ↔ 2 ≤ x ∧ n ≤ f x + 1 := by
  by_cases hx : 2 ≤ x
  · obtain ⟨lo, hi⟩ := between hf hx
    constructor
    · intro h
      refine ⟨hx, ?_⟩
      by_contra! hn'
      exact hi.not_ge ((treeNumber_strictMono.monotone (by omega : f x + 2 ≤ n)).trans h)
    · intro h
      exact (treeNumber_strictMono.monotone h.2).trans lo.le
  · have ht := treeNumber_strictMono.monotone (by omega : 2 ≤ n)
    rw [treeNumber_two] at ht
    have hsmall : hardy (steps f) limitOrdinal x ≤ 2 := by
      rw [hardy_endpoint]
      interval_cases x
      · rw [hzero]
        simp only [Nat.cast_zero, mul_zero, collapse_zero]
        simpa using (le_of_eq (hardy_succ semSteps 0 0)).trans (show hardy semSteps 0 1 ≤ 2 by simp)
      · rw [hardy_level_one]
    omega

/-- Sampling even levels gives the exact least input max(2, floor(n/2)). -/
theorem even_levels_isLeast {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {x : ℕ | treeNumber n ≤ hardy (steps (fun i => 2 * i)) limitOrdinal x}
      (max 2 (n / 2)) := by
  have h x := reaches_iff (f := fun i => 2 * i) (fun i j hij => by dsimp; omega) rfl (x := x) hn
  refine ⟨(h _).2 ⟨le_max_left .., by omega⟩, ?_⟩
  intro x hx
  obtain ⟨hx, hn'⟩ := (h x).1 hx
  omega

end
end TreeLean.Semantic.LevelSampling
