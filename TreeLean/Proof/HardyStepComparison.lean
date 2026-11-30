import TreeLean.Ordinal.HardyRun
import TreeLean.C.RankLower
import TreeLean.Proof.OrdinaryCanonAccess
import TreeLean.Proof.OrdinaryAdmissibleLower

/-! # Reifying an entire Hardy computation below the finite Veblen limit

Only the successor clock is accelerated in the fast-growing hierarchy. Limit steps
in the two computations denote exactly the same ordinal. The numerical comparison
uses input monotonicity (FDW Theorem 10.2(1)). Size control is a separate hypothesis,
needed only to turn this comparison into one with ordinary TREE.
-/

namespace TreeLean.FDW
open Ordinal OrdinaryDiagonal
noncomputable section

theorem repr_lt_top (t : VT) (ht : NF t) : t.repr < limitOrdinal :=
  (repr_lt_of_levOK (maxLev t) t ht (levOK_maxLev t)).trans_le (level_le_limit _)

private theorem represented {a : Ordinal.{0}} (ha : a < limitOrdinal) :
    ∃ t : VT, NF t ∧ t.repr = a := by
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 ha
  exact C.normalForm_below_levelBase k a hk

/-- The unique normal-form representative of the bracket value at a limit. -/
def liftStep (s : LimitSteps) (t : VT) (n : ℕ) : VT := by
  classical
  exact if h : IsLimitNF t then
    (represented ((s.lt _ (repr_isSuccLimit t h) n).trans (repr_lt_top t h.1))).choose
  else VT.zero

theorem liftStep_spec (s : LimitSteps) {t : VT} (h : IsLimitNF t) (n : ℕ) :
    NF (liftStep s t n) ∧ (liftStep s t n).repr = s.bracket t.repr n := by
  classical
  simpa only [liftStep, dite_eq_left h] using
    (represented ((s.lt _ (repr_isSuccLimit t h) n).trans (repr_lt_top t h.1))).choose_spec

/-- This is the outstanding one-step size test, without a choice of representative. -/
def BracketBudget (s : LimitSteps) : Prop :=
  ∀ t, IsLimitNF t → ∀ n, ∃ u : VT, NF u ∧ u.repr = s.bracket t.repr n ∧
    ts u ≤ 2 ^ ((n+2)*(ts t+1))

theorem liftStep_admissible_iff (s : LimitSteps) : AdmissibleFS (liftStep s) ↔ BracketBudget s := by
  constructor
  · intro hs t ht n
    exact ⟨_, (liftStep_spec s ht n).1, (liftStep_spec s ht n).2, (hs t ht n).2.2⟩
  · intro hs t ht n
    obtain ⟨u, hu, he, hcost⟩ := hs t ht n
    obtain ⟨hv, hv'⟩ := liftStep_spec s ht n
    refine ⟨hv, hv' ▸ s.lt _ (repr_isSuccLimit t ht) n, ?_⟩
    rwa [NF_unique hv hu (hv'.trans he.symm)]

/-- At *every* intermediate normal form and input, the term hierarchy pays for
the Hardy recursion. No upper bound on the size of a bracket occurs in this induction. -/
theorem hardy_le_lift (s : LimitSteps)
    (hmono : ∀ a < limitOrdinal, MonotoneOn (hardy s a) (Set.Ici 2)) (t : VT) (ht : NF t)
    (n : ℕ) (hn : 2 ≤ n) :
    n+1 ≤ fghS (liftStep s) t n ∧ hardy s t.repr n ≤ fghS (liftStep s) t n := by
  by_cases hz : t.isZ = true
  · rw [fghS_zero _ hz, NF_isZ ht hz, repr_zero, hardy_zero]
    exact ⟨le_rfl, Nat.le_succ _⟩
  have hnz := Bool.eq_false_iff.mpr hz
  cases hs : t.lastS.isOne with
  | false =>
    have hm : IsLimitNF t := ⟨ht, hnz, hs⟩
    obtain ⟨hu, he⟩ := liftStep_spec s hm n
    have hl := repr_isSuccLimit t hm
    have hlt : (liftStep s t n).repr < t.repr := he ▸ s.lt _ hl n
    rw [fghS_lim _ hnz hs n hlt, hardy_limit s hl, ← he]
    exact hardy_le_lift s hmono _ hu n hn
  | true =>
    have hp := NF_predT ht hs
    have hlt := predT_lt hs
    let f := fghS (liftStep s) t.predT
    have ih (y : ℕ) (hy : 2 ≤ y) :
        y+1 ≤ f y ∧ hardy s t.predT.repr y ≤ f y :=
      hardy_le_lift s hmono _ hp y hy
    have hfirst := (ih n hn).1
    have hnext := (ih (f n) (by omega)).2
    have htwo : hardy s t.predT.repr (n+1) ≤ f (f n) :=
      ((hmono _ (repr_lt_top _ hp)) (show 2 ≤ n+1 by omega) (show 2 ≤ f n by omega) hfirst).trans hnext
    have hcount := canonical_iter_mono (fun y hy => (ih y hy).1) hn
    rw [fghS_succ _ hnz hs, (succ_struct 0 t hs).2.2.2, hardy_succ]
    exact ⟨hfirst.trans (hcount (show 1 ≤ n by omega)),
      htwo.trans (hcount (show 2 ≤ n by omega))⟩
termination_by t.repr

/-- One local representation-size estimate suffices for the whole lower side,
including the moving level. The top equation is FDW 6.2 at Ω^ω · ω. -/
theorem hardy_top_lt_TREE_of_budget (s : LimitSteps)
    (hmono : ∀ a < limitOrdinal, MonotoneOn (hardy s a) (Set.Ici 2)) (hbudget : BracketBudget s)
    (top : ∀ n, hardy s limitOrdinal n = hardy s (levelBase n 0) n)
    {n : ℕ} (hn : 2 ≤ n) : hardy s limitOrdinal n < treeNumber (n+2) := by
  rw [top, ← levelIndex_repr]
  exact ((hardy_le_lift s hmono _ (levelIndex_nf n) n hn).2).trans_lt
    (admissible_level_diagonal_lt _ ((liftStep_admissible_iff s).2 hbudget) n _ (treeNumber_spec _))

end
end TreeLean.FDW
