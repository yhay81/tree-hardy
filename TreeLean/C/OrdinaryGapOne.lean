import TreeLean.C.OrdinaryGrowth
import TreeLean.Proof.OrdinaryDiagonalLower
import TreeLean.Proof.OrdinaryLimit
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.ChainOfFn
import TreeLean.Proof.TREEkFGH
import TreeLean.Proof.OrdinaryCanonAccess
import TreeLean.Proof.TextbookHardy
import TreeLean.Proof.TextbookBachmann
import TreeLean.Proof.VTFacts
import TreeLean.Proof.GreedyDesc
import TreeLean.Proof.GreedyC
import TreeLean.Proof.Padding
import TreeLean.Proof.Code1Tree
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The canonical diagonal sits one label below TREE

`TREE(n+1) = 1 + W_n(1)`. A weak `n`-label sequence of budget `1` cannot start with the code of
`Θ_n[n]`, because that code is large. The marker method pays for the budget with an extra
label. This file pays for it with cheap trees instead.

A unary chain of labels `c₁, …, c_r` has `r` vertices and value `φ_{c₁}(φ_{c₂}(⋯ φ_{c_r}(0)))`.
Its cost does not depend on the levels `c_i`, while the norm `ts` charges `ℓ` for each level-`ℓ`
symbol. Chains `K, a, b` with `m ≤ a < K` and `1 ≤ b ≤ m` all have values above every term of
norm `≤ 3K+5` below `Θ_{K+1}` once `4m ≥ K+7`. There are `(K−m)·m` of them, enough to pay
for the whole budget of the descent simulating `f_{Θ_n}(n)`. The descent itself is coded by `E2` of `Proof/Code2.lean`, at
one vertex per norm unit, and the chains are read by the same valuation `v2`. With `m = ⌊K/2⌋`
there are about `K²/4` chains, so for every `n ≥ 2151`, `f_{Θ_n}(n) < TREE(n+1)` along the
canonical fundamental sequences.
-/

open Ordinal

namespace TreeLean.GapOne

open VT OrdinaryDiagonal

noncomputable section

/-! ## Unary chains and their values -/

/-- `φ_c(γ)` with no further arguments. -/
abbrev ph (c : ℕ) (γ : VT) : VT := VT.phi c [] γ

theorem repr_ph (c : ℕ) (γ : VT) : (ph c γ).repr = levelBase c γ.repr := by
  rw [repr_phi]; rfl

/-! ## The terms -/

theorem lb_pos (ℓ : ℕ) (x : Ordinal.{0}) : 0 < levelBase ℓ x :=
  (nf_levelBase ℓ).2.trans_le ((nf_levelBase ℓ).1.strictMono.monotone zero_le)

theorem lb_lt {ℓ : ℕ} {x y : Ordinal.{0}} (h : x < y) : levelBase ℓ x < levelBase ℓ y :=
  (nf_levelBase ℓ).1.strictMono h

theorem lb_le {ℓ : ℕ} {x y : Ordinal.{0}} (h : x ≤ y) : levelBase ℓ x ≤ levelBase ℓ y :=
  (nf_levelBase ℓ).1.strictMono.monotone h

theorem lb_self {b a : ℕ} (h : b ≤ a) : levelBase b 0 < levelBase a (levelBase b 0) :=
  (levelBase_mono_level h 0).trans_lt (lb_lt (lb_pos b 0))

theorem NF_ph {c : ℕ} {γ : VT} : NF (ph c γ) ↔ NF γ ∧ γ.repr < levelBase c γ.repr := by
  rw [NF_phi_iff, repr_ph]; simp

/-- `Θ_b = φ_b(0)`. -/
abbrev th (b : ℕ) : VT := ph b VT.zero

theorem repr_th (b : ℕ) : (th b).repr = levelBase b 0 := by rw [repr_ph, repr_zero]

theorem NF_th (b : ℕ) : NF (th b) := NF_ph.2 ⟨NF_zero, by rw [repr_zero]; exact lb_pos _ _⟩

theorem NF_ph_th {b a : ℕ} (h : b ≤ a) : NF (ph a (th b)) :=
  NF_ph.2 ⟨NF_th b, by rw [repr_th]; exact lb_self h⟩

/-- The opening tree's term `φ_K(Θ_K)`. -/
abbrev w0 (K : ℕ) : VT := ph K (th K)

theorem NF_w0 (K : ℕ) : NF (w0 K) := NF_ph_th le_rfl

/-! ## Terms of small norm below `Θ_{K+1}` -/

theorem two_le_ts {t : VT} (ht : NF t) (h0 : t ≠ VT.zero) : 2 ≤ ts t := by
  cases t with
  | zero => exact absurd rfl h0
  | add p r =>
    obtain ⟨hp, -⟩ := (NF_add_iff p r).1 ht
    rw [ts_add]
    cases p with
    | phi ℓ A γ =>
      rw [ts_phi]
      have : 2 * 1 ≤ (A.length + 2) * (1 + ℓ + (A.map ts).sum + ts γ) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    | _ => simp [VT.isPhi] at hp
  | phi ℓ A γ =>
    rw [ts_phi]
    have : 2 * 1 ≤ (A.length + 2) * (1 + ℓ + (A.map ts).sum + ts γ) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

end

end TreeLean.GapOne
