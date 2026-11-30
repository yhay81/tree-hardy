import TreeLean.C.FiniteTreeLength
import TreeLean.C.OrdinaryLeaf
import TreeLean.C.FiniteLabelComparison
import TreeLean.Proof.OrdinaryLimit
import TreeLean.Proof.OrdinaryDiagonalLower
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Sqrt

/-! # Ordinary TREE as the number of labels varies

The input of a single controlled length at the limit of all finite levels
measures ordinary TREE. The lower bound uses two marker colours and the
upper bound uses the exact deletion of the first leaf.
-/

namespace TreeLean.OrdinaryDiagonal
open C.FiniteLabel Filter Asymptotics

set_option maxRecDepth 8192

/-- The maximum specified by Friedman's ordinary, zero-offset size rule. -/
noncomputable def treeNumber (k : ℕ) : ℕ := (C.existsUnique_isTREE k).exists.choose

theorem treeNumber_spec (k : ℕ) : IsTREE k (treeNumber k) := (C.existsUnique_isTREE k).exists.choose_spec

@[simp] theorem treeNumber_zero : treeNumber 0 = 0 := by
  obtain ⟨xs, _, hlen⟩ := (treeNumber_spec 0).1
  cases xs with
  | nil => exact hlen.symm
  | cons t _ => cases t with | node a _ => exact a.elim0

@[simp] theorem treeNumber_one : treeNumber 1 = 1 :=
  (C.existsUnique_isTREE 1).unique (treeNumber_spec 1) TREE_one

@[simp] theorem treeNumber_two : treeNumber 2 = 3 :=
  (C.existsUnique_isTREE 2).unique (treeNumber_spec 2) TREE_two

/-- Removing the mandatory first leaf gives the exact numerical maximum
even when the remaining alphabet is empty. -/
theorem treeNumber_succ (k : ℕ) : treeNumber (k+1) = 1 + maxLength k 1 := by
  obtain ⟨xs, hx, hlen⟩ := (C.treege_succ_iff k 0).2 ⟨[], ⟨by simp, by simp⟩, rfl⟩
  have hpos := (treeNumber_spec (k+1)).2 xs hx
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : treeNumber (k+1) ≠ 0)
  have hspec := treeNumber_spec (k+1)
  rw [hm] at hspec
  have hg := (C.isTREE_succ_iff k m).1 hspec
  rw [hm, show maxLength k 1 = m from hg.csSup_eq]
  omega

/-- A fresh first leaf extends an attained bad sequence by one tree. -/
theorem treeNumber_strictMono : StrictMono treeNumber := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨xs, hbad, hlen⟩ := (treeNumber_spec n).1
  have tail : BadWL 1 xs :=
    ⟨fun i hi => (hbad.size_le i hi).trans (Nat.le_succ _), hbad.no_emb⟩
  obtain ⟨ys, hy, hlen'⟩ := (C.treege_succ_iff n (treeNumber n)).2 ⟨xs, tail, hlen⟩
  have hbound := (treeNumber_spec (n+1)).2 ys hy
  rw [hlen'] at hbound
  exact hbound

theorem treeNumber_le_succ (n : ℕ) : treeNumber n ≤ treeNumber (n+1) :=
  treeNumber_strictMono.monotone (Nat.le_succ n)

end TreeLean.OrdinaryDiagonal
