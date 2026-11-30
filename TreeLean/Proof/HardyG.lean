import TreeLean.Proof.FGH
import TreeLean.Proof.Levels
import TreeLean.Proof.ONoteTree
import TreeLean.Proof.Descent
import TreeLean.Proof.Invariants
import Mathlib.Tactic.IntervalCases

/-!
# M4b: the Hardy induction for an abstract notation system

M2's proof (`Proof/HardyV.lean`), made independent of the notation. A `HSys` packages a
valuation on labelled trees, a transport of the unlabelled gadgets of M1, and a notation with
fundamental sequences `fs`, its fast-growing hierarchy `F`, a coding `E`, a size measure `σ`
(an upper bound for code sizes) and a well-founded rank. The requirements are what the induction
uses: codes of successors have one more vertex and value `+ 1`, codes of limits have value
`≥ ω` and decrease along `fs`, `σ` grows at most like `2^((n+2)(σ+1))` along limits, and codes of
finite value are stars.

The budget is `ΨM s n = 4^((s+1)(n+10))` instead of M2's `4^(s+n+10)`, since sizes along
fundamental sequences may now grow exponentially in `n`; the tower booster absorbs this
(`booster_big2`).
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## Budget arithmetic -/

theorem sq_le_two_pow (Z : ℕ) (hZ : 4 ≤ Z) : Z ^ 2 ≤ 2 ^ Z := by
  induction Z, hZ using Nat.le_induction with
  | base => norm_num
  | succ Z hZ ih =>
    rw [pow_succ 2 Z]
    nlinarith

end

end TreeLean
