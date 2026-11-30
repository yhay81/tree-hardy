import TreeLean.Proof.OrdinaryDiagonalLower
import TreeLean.C.OrdinaryWindow

/-!
# Absorbing fixed shifts with an ordinary bad prefix

For `n = k+2` labels, the marked prefix contributes its length directly to
ordinary TREE and increases the available initial budget on the remaining
`k` labels. The same prefix therefore pays for both constants in a bound on
the length of a descent above level `k`.
-/

namespace TreeLean.OrdinaryDiagonal

private theorem pow_budget (k : ℕ) (hk : 6 ≤ k) : 21*k ≤ 2^(k+1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    calc 21*(i+1) ≤ 21*i*2 := by omega
         _ ≤ 2^(i+1)*2 := Nat.mul_le_mul_right _ ih
         _ = 2^(i+1+1) := (pow_succ ..).symm

/-- For every fixed shift, ordinary TREE eventually exceeds the limit length. -/
theorem limitLength_fixed_offset_lt_tree (C : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ m, IsTREE n m → limitLength (2*n+C) < m := by
  obtain ⟨b, hb⟩ := limitLength_fixed_window (C+4)
  refine ⟨max 6 (C+4+b) + 2, ?_⟩
  intro n hn m hm
  obtain ⟨j, rfl⟩ : ∃ j, n = (j+1)+2 := ⟨n-3, by omega⟩
  let k := j+1
  have hk : 6 ≤ k := by dsimp [k]; omega
  have hcost : C+4+b ≤ k := by dsimp [k]; omega
  obtain ⟨p, hp, hpower⟩ := power_lower k
  have hlinear := pow_budget k hk
  have hbudget : 7*(2*k+(C+4)+b) ≤ p+2 := by omega
  obtain ⟨xs, hbad, hlen⟩ := hardy_of_prefix j p (2*k+(C+4)+b) hp (by omega)
  have hmax := hm.2 xs hbad
  rw [hlen, HPc_eq, Nat.zero_add] at hmax
  have hwindow := hb k (by omega)
  change p + 2 + Gc 7 (2*k+(C+4)+b) 0 (levelBase k 0) ≤ m at hmax
  change limitLength (2*(k+2)+C) < m
  rw [show 2*(k+2)+C = 2*k+(C+4) by omega]
  omega

end TreeLean.OrdinaryDiagonal
