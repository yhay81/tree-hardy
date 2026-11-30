import TreeLean.C.FiniteTreeLength
import TreeLean.C.OrdinaryLeaf
import TreeLean.C.OrdinaryDiagonalUpper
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

/-- Uniform input from the fixed-label upper comparison at offset one. -/
private def weakInput (n : ℕ) := 12*(n+2)+518000

/-- Extra input sufficient to pay for the fixed-label estimate. -/
noncomputable def extra (n : ℕ) := payment (n-2) (weakInput n)

theorem treeNumber_le_limitLength {n : ℕ} (hn : 2 ≤ n) :
    treeNumber n ≤ limitLength (2*n + extra n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  obtain ⟨xs, hx, hlen⟩ := (treeNumber_spec (k+2)).1
  cases he : xs.length with
  | zero => omega
  | succ l =>
    obtain ⟨ys, hy, hly⟩ := (C.treege_succ_iff (k+1) l).1 ⟨xs, hx, he⟩
    have hu := weak_length_diagonal hy
    have hcost : 2*(k+4)*1+(10*(k+4)+518000) = weakInput (k+2) := by unfold weakInput; omega
    rw [hcost, hly] at hu
    have heq : treeNumber (k+2) = 1+l := by omega
    rw [heq]
    apply hu.trans
    exact Gc_mono_right 7 _ 0 (level_le_limit _)

theorem limitLength_lt_treeNumber {n : ℕ} (hn : 4 ≤ n) :
    limitLength (2*(n-2)) < treeNumber n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  have h := hardy_diagonal_lt k _ (by omega) (treeNumber_spec (k+2))
  simpa [limitLength_eq_level, HPc_eq] using h

/-- Explicit upper estimate for the correction at every input. -/
theorem extra_le_doubleLog (n : ℕ) : extra n ≤
    11760 * Nat.log 2 (Nat.log 2 (7*(12*(n+2)+518000)+1)+2) + 176850 := by
  have h := (payment_le_doubleLogBudget (n-2) (weakInput n)).trans (doubleLogBudget_le _)
  simpa only [weakInput, extra, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] using h

private theorem extra_le_sqrt (n : ℕ) : extra n ≤ 10*n.sqrt + 1000000 := by
  let b := 10*n.sqrt + 1000000
  have hb' : 1000000 ≤ b := Nat.le_add_left ..
  have hb : 4 ≤ b := by omega
  have ha : 7*(12*(n+2)+518000)+1 ≤ 2^b := by
    apply le_trans _ (sq_le_two_pow b hb)
    have h := Nat.lt_succ_sqrt' n
    dsimp [b]
    simp only [Nat.succ_eq_add_one] at h
    calc
      7*(12*(n+2)+518000)+1 ≤ 7*(12*((n.sqrt+1)^2+2)+518000)+1 := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (n.sqrt*n.sqrt)]
  have hlog : Nat.log 2 (7*(12*(n+2)+518000)+1) ≤ b :=
    (Nat.log_mono_right ha).trans_eq (Nat.log_pow (by decide) b)
  have hlog' := Nat.log_mono_right (b := 2) (show Nat.log 2 (7*(12*(n+2)+518000)+1)+2 ≤ b+3 by omega)
  have hlin := log_lin b
  have h := extra_le_doubleLog n
  change extra n ≤ b
  omega

/-- For any desired factor, the upper correction is eventually smaller than
that fraction of the label count. -/
theorem extra_sublinear (a : ℕ) : ∀ᶠ n in atTop, a * extra n ≤ n := by
  let threshold := 1000000*a + 10*a+1
  filter_upwards [eventually_ge_atTop (threshold*threshold)] with n hn
  have hs := Nat.le_sqrt.2 hn
  have h1 : 1000000*a ≤ n.sqrt := by dsimp [threshold] at hs; omega
  have h2 : 10*a+1 ≤ n.sqrt := by dsimp [threshold] at hs; omega
  calc
    a * extra n ≤ a * (10*n.sqrt+1000000) := Nat.mul_le_mul_left _ (extra_le_sqrt _)
    _ ≤ (10*a+1)*n.sqrt := by nlinarith
    _ ≤ n.sqrt*n.sqrt := Nat.mul_le_mul_right _ h2
    _ ≤ n := Nat.sqrt_le _

private theorem exists_input (m : ℕ) : ∃ x, m ≤ limitLength x := by
  refine ⟨doubleLogBudget m, (by omega : m ≤ 7*m+1).trans ((hardy_doubleLogBudget 0 m).trans ?_)⟩
  exact Gc_mono_right 7 _ 0 (level_le_limit _)

/-- Inverse of the monotone controlled length, rounded up at a skipped value. -/
noncomputable def leastInput (m : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_input m)

theorem leastInput_spec (m : ℕ) : m ≤ limitLength (leastInput m) := by
  classical
  exact Nat.find_spec (exists_input m)

theorem leastInput_min {m x : ℕ} (h : m ≤ limitLength x) : leastInput m ≤ x := by
  classical
  exact Nat.find_min' (exists_input m) h

/-- Once its budget fits, the upper correction is exactly the inverse of the
single limit length at an affine function of the label count. -/
theorem extra_eq_leastInput :
    ∀ᶠ n in atTop, extra n = leastInput (84*n+3626169) := by
  filter_upwards [extra_sublinear 1, eventually_ge_atTop (4 : ℕ)] with n hsmall hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  let A := weakInput (k+2)
  let target := 7*A+1
  have cost : target = 84*(k+2)+3626169 := by dsimp [target, A, weakInput]; omega
  rw [← cost]
  have hpay : target ≤ hardy k (extra (k+2)) := payment_spec k A
  have hmin : leastInput target ≤ extra (k+2) :=
    leastInput_min (hpay.trans (Gc_mono_right 7 _ 0 (level_le_limit _)))
  refine le_antisymm (payment_le_of_le ?_) hmin
  have heq := limitLength_eq_at_level (x := leastInput target) (k := k+1) (by omega)
  exact (leastInput_spec target).trans_eq heq

/-- Least input at which the limit descent reaches the original TREE value. -/
noncomputable def comparisonIndex (n : ℕ) := leastInput (treeNumber n)

theorem comparisonIndex_spec (n : ℕ) : treeNumber n ≤ limitLength (comparisonIndex n) :=
  leastInput_spec _

theorem comparisonIndex_bounds {n : ℕ} (hn : 4 ≤ n) :
    2*(n-2) < comparisonIndex n ∧ comparisonIndex n ≤ 2*n+extra n := by
  classical
  constructor
  · by_contra! h
    exact (limitLength_lt_treeNumber hn).not_ge ((comparisonIndex_spec n).trans (limitLength_mono h))
  · exact leastInput_min (treeNumber_le_limitLength (by omega))

/-- In this notation and vertex norm, the least necessary input has leading coefficient two. -/
theorem comparisonIndex_ratio :
    Tendsto (fun n : ℕ => (comparisonIndex n : ℝ) / n) atTop (nhds 2) := by
  have hsmall : (fun n : ℕ => (comparisonIndex n : ℝ) - 2*n) =o[atTop] (fun n => (n : ℝ)) := by
    apply isLittleO_iff_nat_mul_le.2
    intro a
    filter_upwards [extra_sublinear a, eventually_ge_atTop (4*a+4)] with n hex hn
    obtain ⟨hl, hu⟩ := comparisonIndex_bounds (n := n) (by omega)
    have hlo : (2*n : ℕ) ≤ comparisonIndex n + 4 := by omega
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have habs : |(comparisonIndex n : ℝ) - 2*n| ≤ max (4:ℝ) (extra n) := by
      apply abs_le.2
      constructor
      · have h : (2:ℝ)*n ≤ comparisonIndex n + 4 := by exact_mod_cast hlo
        linarith [le_max_left (4:ℝ) (extra n)]
      · have h : (comparisonIndex n : ℝ) ≤ 2*n+extra n := by exact_mod_cast hu
        linarith [le_max_right (4:ℝ) (extra n)]
    apply (mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg a)).trans
    rcases le_total (4:ℝ) (extra n) with he | he
    · rw [max_eq_right he]; exact_mod_cast hex
    · rw [max_eq_left he]; exact_mod_cast (by omega : a*4 ≤ n)
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ) = 0 → (comparisonIndex n : ℝ) - 2*n = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun h => ((Nat.cast_ne_zero.2 hn.ne') h).elim
  have h := (isLittleO_iff_tendsto' hz).1 hsmall
  have hh := h.add_const 2
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  field_simp [hn']
  ring

end TreeLean.OrdinaryDiagonal
