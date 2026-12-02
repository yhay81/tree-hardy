import TreeLean.Check.HardyShift
import TreeLean.Check.LevelSampling

/-! # Stability under a finite change of index below the endpoint

Read the finite levels at indices `f x` and uniformly drop the first `c` entries of
each limit row strictly below the endpoint. The eventual TREE cut depends only on `f`.
-/

namespace TreeLean.Semantic.LevelSampling

open Ordinal Order TreeLean.Theta TreeLean.FDW
noncomputable section

/-- Sampling the endpoint after a uniform shift below it translates the clock at the sampled level. -/
theorem hardy_endpoint_shift (f : ℕ → ℕ) (c x : ℕ) (below : LimitSteps := semSteps) :
    hardy (steps f (below.shift c)) limitOrdinal x + c = hardy below (collapse (weight * f x)) (x + c) := by
  rw [hardy_endpoint f x (below.shift c)]
  exact hardy_shift below c _ x

/-- Once the input pays for the finite shift, the two neighboring TREE bounds still hold. -/
theorem shifted_between {f : ℕ → ℕ} (hf : StrictMono f) {c x : ℕ}
    (hx : 3 ≤ x) (hc : c ≤ x) :
    treeNumber (f x + 1) < hardy (steps f (semSteps.shift c)) limitOrdinal x ∧
      hardy (steps f (semSteps.shift c)) limitOrdinal x < treeNumber (f x + 2) := by
  have shift := hardy_endpoint_shift f c x
  have hfx : x ≤ f x := hf.id_le x
  constructor
  · have hsize : f x + 1 ≤ treeNumber (f x + 1) := treeNumber_strictMono.id_le _
    have hdiag := fgh_mono_level (i := 1) (j := treeNumber (f x + 1)) (z := treeNumber (f x + 1))
      (by omega) (by omega)
    rw [fgh_one, ← omega_omega_eval] at hdiag
    have gap := ackermann_treeNumber_lt_hardy_level (n := f x + 1) (x := x + c) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at gap
    omega
  · have hl := treeNumber_ge_fgh3 (n := f x) (by omega)
    have hg := fgh_infl 3 (f x + 18) (by omega)
    have cap : x + c ≤ treeNumber (f x) := by omega
    have upper := level_lt_TREE_of_le_two_labels_back (n := f x + 2) (x := x + c)
      (by omega) (by simpa only [Nat.add_sub_cancel] using cap)
    simp only [Nat.add_sub_cancel] at upper
    omega

/-- With any strictly increasing endpoint sampling, every fixed shift below Λ leaves the
eventual cutoff in the sampled level unchanged. This includes the original levels `f x = x`. -/
theorem eventually_shifted_reaches_iff {f : ℕ → ℕ} (hf : StrictMono f) (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℕ,
      treeNumber n ≤ hardy (steps f (semSteps.shift c)) limitOrdinal x ↔ n ≤ f x + 1 := by
  let small := Finset.range (max 3 c)
  let bound := small.sup (fun x => max (f x + 1) (hardy (steps f (semSteps.shift c)) limitOrdinal x))
  refine ⟨bound + 1, ?_⟩
  intro n hn x
  by_cases hsmall : x ∈ small
  · have hb : max (f x + 1) (hardy (steps f (semSteps.shift c)) limitOrdinal x) ≤ bound :=
      Finset.le_sup (s := small) (f := fun x => max (f x + 1) (hardy (steps f (semSteps.shift c)) limitOrdinal x)) hsmall
    have ht : n ≤ treeNumber n := treeNumber_strictMono.id_le _
    omega
  · have hx : max 3 c ≤ x := by simpa [small] using hsmall
    obtain ⟨lo, hi⟩ := shifted_between hf (le_trans (le_max_left ..) hx) (le_trans (le_max_right ..) hx)
    constructor
    · intro h
      by_contra! hgt
      exact hi.not_ge ((treeNumber_strictMono.monotone (show f x + 2 ≤ n by omega)).trans h)
    · intro h
      exact (treeNumber_strictMono.monotone h).trans lo.le

private theorem first_level_two : hardy semSteps (collapse (weight * (1 : ℕ))) 2 = 4 := by
  rw [hardy_limit _ (eps_limit (collapse_level_eps 0)), sem_level 0 2,
    hardy_limit _ (eps_limit (monomial_eps 0 1)), sem_monomial 0 1 2]
  have ht := hardy_limit semSteps (eps_limit (monomial_eps 0 0)) 2
  rw [sem_monomial 0 0 2] at ht
  simp [Function.iterate_succ_apply', collapse_zero] at ht ⊢
  rw [ht]
  have h : collapse 1 = ω := by simpa using collapse_nat 1
  rw [h]
  simpa [fgh, Function.iterate_succ_apply'] using congrFun (finite_power_eval 1) 2

/-- Keeping the endpoint row fixes the exact least input, even at the first target TREE(3). -/
theorem interior_shift_one_isLeast {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {x : ℕ | treeNumber n ≤ hardy (steps id (semSteps.shift 1)) limitOrdinal x}
      (n - 1) := by
  refine ⟨?_, ?_⟩
  · have h := treeNumber_lt_hardy_level (n := n) (x := n - 1 + 1) (by omega) (by omega)
    have e := hardy_endpoint_shift id 1 (n - 1)
    simp only [id_eq] at e
    change treeNumber n ≤ hardy (steps id (semSteps.shift 1)) limitOrdinal (n - 1)
    omega
  · intro x hx
    change treeNumber n ≤ hardy (steps id (semSteps.shift 1)) limitOrdinal x at hx
    have e := hardy_endpoint_shift id 1 x
    simp only [id_eq] at e
    by_contra! hlt
    have upper := treeNumber_strictMono.monotone (show x + 2 ≤ n by omega)
    have ht := treeNumber_strictMono (show 2 < n by omega)
    rw [treeNumber_two] at ht
    by_cases hz : x = 0
    · subst x
      have low : hardy semSteps (collapse (weight * (0 : ℕ))) 1 = 2 := by
        simp only [Nat.cast_zero, mul_zero, collapse_zero]
        simpa using hardy_succ semSteps 0 1
      change hardy (steps id (semSteps.shift 1)) limitOrdinal 0 + 1 =
          hardy semSteps (collapse (weight * (0 : ℕ))) 1 at e
      rw [low] at e
      omega
    by_cases ho : x = 1
    · subst x
      rw [first_level_two] at e
      omega
    have room : ∀ k : ℕ, 2 ≤ k → k + 1 ≤ treeNumber k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp [treeNumber_two]
      | succ k _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (treeNumber_strictMono (Nat.lt_succ_self k)))
    have h := level_lt_TREE_of_le_two_labels_back (n := x + 2) (x := x + 1)
      (by omega) (by simpa only [Nat.add_sub_cancel] using room x (by omega))
    simp only [Nat.add_sub_cancel] at h
    omega

end
end TreeLean.Semantic.LevelSampling
