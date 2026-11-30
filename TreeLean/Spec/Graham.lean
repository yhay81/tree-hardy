/-!
# Specification: Knuth arrows and Graham's number
-/

namespace TreeLean

/-- `arrow a n b = a ↑ⁿ b`, with `n = 0` meaning multiplication, so `arrow a 1 b = a ^ b`. -/
def arrow (a : Nat) : Nat → Nat → Nat
  | 0, b => a * b
  | _ + 1, 0 => 1
  | n + 1, b + 1 => arrow a n (arrow a (n + 1) b)

theorem arrow_one (a b : Nat) : arrow a 1 b = a ^ b := by
  induction b with
  | zero => simp [arrow]
  | succ b ih => simp [arrow, ih, Nat.pow_succ, Nat.mul_comm]

/-- `g₀ = 4`, `g_{k+1} = 3 ↑^{g_k} 3`. -/
def grahamSeq : Nat → Nat
  | 0 => 4
  | k + 1 => arrow 3 (grahamSeq k) 3

/-- Graham's number `g₆₄`. -/
def graham : Nat := grahamSeq 64

/-- Sanity check: `3 ↑↑ 3 = 3^27`. -/
example : arrow 3 2 3 = 7625597484987 := by simp [arrow]

end TreeLean
