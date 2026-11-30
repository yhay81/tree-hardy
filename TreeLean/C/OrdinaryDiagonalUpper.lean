import TreeLean.C.FiniteLabelComparison
import TreeLean.Proof.OrdinaryLimit

/-! # Paying for an initial vertex budget with one extra Veblen level

At the first value of level `k+1`, the notation for the whole preceding
descent costs just `2*(k+2)`. Under that term as a prefix one can run a
second descent. Its length pays for the larger input to the first descent.
-/

namespace TreeLean.C.FiniteLabel

open Ordinal OrdinaryDiagonal

/-- For `k+1` labels, spending a descent of length at least `7*A+1`
at input `y` covers a previous input `A`, with a step to spare. -/
theorem hardy_lift_input (k A y : ℕ) (h : 7*A+1 ≤ hardy k y) :
    1 + hardy k A ≤ hardy (k+1) (2*(k+2)+y) := by
  let p := levelIndex (k+1)
  let L := hardy k y
  let X := y + ts p
  have hp : NF p := levelIndex_nf (k+1)
  have hsum := Gc_compose (c := 7) (x := y) (i := 0) (p := p) (q := p) hp rfl le_rfl
  rw [show p.repr = levelBase (k+1) 0 from levelIndex_repr (k+1)] at hsum
  change L + Gc 7 X (0+L) (levelBase (k+1) 0) ≤
    Gc 7 X 0 (levelBase (k+1) 0 + levelBase (k+1) 0) at hsum
  have ht := (Gc_mono_x 7 0 (show A ≤ X+L/7 by change 7*A+1 ≤ L at h; omega)
    (levelBase (k+1) 0)).trans (Gc_after (c := 7) (i := 0) (by decide) _)
  have hbelow : p.repr < levelBase (k+2) 0 :=
    repr_lt_of_levOK (k+1) p hp (by simp [p, levelIndex, levOK])
  have hrepr : levelBase (k+1) 0 < levelBase (k+2) 0 := (levelIndex_repr (k+1)) ▸ hbelow
  obtain ⟨e, he⟩ := levelBase_opow (k+2) 0
  have hboth := isPrincipal_add_omega0_opow e (hrepr.trans_eq he) (hrepr.trans_eq he)
  rw [← he] at hboth
  have hi := hsum.trans (Gc_mono_right 7 X 0 hboth.le)
  change 7*A+1 ≤ L at h
  have hx : X = 2*(k+2)+y := by
    change y + ts (levelIndex (k+1)) = _
    rw [levelIndex_norm, Nat.add_comm y]
  change 1 + Gc 7 A 0 (levelBase (k+1) 0) ≤ Gc 7 (2*(k+2)+y) 0 (levelBase (k+2) 0)
  rw [← hx]
  omega

private theorem wk_three_le_level (k : ℕ) : (wk 3).repr ≤ levelBase (k+1) 0 := by
  apply (repr_lt_of_levOK 0 (wk 3) (NF_wk 3) (by simp [wk, levOK, cpy, VT.one, pre])).le.trans
  exact levelBase_zero_le (by omega)

/-- Explicit padding norm that pays the previous input even at one label.
This is bounded by a constant times the iterated binary logarithm of `A`
with two logarithms. -/
def doubleLogBudget (A : ℕ) := padT (Nat.log 2 (7*A+1)+1)

theorem hardy_doubleLogBudget (k A : ℕ) : 7*A+1 ≤ hardy k (doubleLogBudget A) := by
  let q := Nat.log 2 (7*A+1)+1
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (7*A+1)
  have hpad := pad_big (X := doubleLogBudget A) (i := 0) (Q := q) (by simp [doubleLogBudget, q])
  exact h.le.trans (hpad.trans (Gc_mono_right 7 _ 0 (wk_three_le_level k)))

theorem doubleLogBudget_le (A : ℕ) :
    doubleLogBudget A ≤ 11760 * Nat.log 2 (Nat.log 2 (7*A+1)+1+1) + 2*11760*7 + 12210 :=
  padT_le _

/-- The least input whose descent covers the required number of steps. -/
noncomputable def payment (k A : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ y, 7*A+1 ≤ hardy k y from ⟨_, hardy_doubleLogBudget k A⟩)

theorem payment_spec (k A : ℕ) : 7*A+1 ≤ hardy k (payment k A) := by
  classical
  unfold payment
  exact Nat.find_spec (p := fun y => 7*A+1 ≤ hardy k y) _

theorem payment_le_of_le {k A y : ℕ} (h : 7*A+1 ≤ hardy k y) : payment k A ≤ y := by
  classical
  unfold payment
  exact Nat.find_min' _ h

theorem payment_le_doubleLogBudget (k A : ℕ) : payment k A ≤ doubleLogBudget A :=
  payment_le_of_le (hardy_doubleLogBudget k A)

/-- One more level bounds the old length even after including one extra tree.
At `k+1` labels and offset zero the inherited upper argument is `10*(k+4)+518000`. -/
theorem weak_length_diagonal {k N : ℕ} {xs : List (T (Fin (k+1)))} (h : BadWL N xs) :
    1 + xs.length ≤ hardy (k+1)
      (2*(k+2) + payment k (2*(k+4)*N + (10*(k+4)+518000))) := by
  obtain ⟨m, hm, _, hup⟩ := weak_tree_sandwich k N
  have hlen := hm.2 (show ∃ ys, BadWL N ys ∧ ys.length = xs.length from ⟨xs,h,rfl⟩)
  exact (Nat.add_le_add_left (hlen.trans hup) 1).trans
    (hardy_lift_input k _ _ (payment_spec ..))

end TreeLean.C.FiniteLabel
