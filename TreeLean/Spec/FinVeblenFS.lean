import TreeLean.Ordinal.FinVeblen

/-!
# Specification: a notation below `ϑ(Ω^ω ω)` with its fundamental sequences

Terms: `zero`, `add p r` (value `p + r`) and `phi ℓ [a_k, …, a_1] γ`, the level-`ℓ` finitary
Veblen function `φ^{(ℓ)}(a_k, …, a_1, γ)` (most significant argument first) over the base
`levelBase ℓ` of `Ordinal/FinVeblen.lean`: `f₀ = ω^·`, and `f_{ℓ+1}` enumerates the common fixed
points of `ξ ↦ φ^{(ℓ)}(ξ, 0, …, 0)`. So `f₁(0)` is the small Veblen ordinal and the values of
terms are cofinal in `sup_ℓ f_ℓ(0)` (`= ϑ(Ω^ω ω)` in Rathjen's notation).

Fundamental sequences (`vfs`) are the textbook rules for finitary Veblen functions, at every
level. Write a principal term as `φ(s, β, z, γ)` with `β` its last nonzero argument before the
block `z` of zeros:
* `γ` limit: `φ(s, β, z, γ)[n] = φ(s, β, z, γ[n])`;
* `γ = 0`, `β = β' + 1`: `[0] = 0`, `[n+1] = φ(s, β', [n], z)`;
* `γ = γ' + 1`, `β = β' + 1`: `[0] = φ(s, β, z, γ') + 1`, `[n+1] = φ(s, β', [n], z)`;
* `β` limit: `φ(s, β, z, 0)[n] = φ(s, β[n], z, 0)` and
  `φ(s, β, z, γ'+1)[n] = φ(s, β[n], φ(s, β, z, γ') + 1, z)`.
(Here `φ(s, β', X, z)` with the shortened block `z` puts `X` in the position after `β'`; when `z`
is empty, `X` becomes the last argument.) With all arguments zero, `φ^{(ℓ)}(γ) = f_ℓ(γ)`:
* level 0 (Cantor): `1` has predecessor `0`, `ω^{γ'+1}[n] = ω^{γ'}·(n+1)`, `ω^λ[n] = ω^{λ[n]}`;
* level `ℓ+1`: `f(0)[n] = φ^{(ℓ)}(1, 0^{n+1})`, `f(γ'+1)[n] = φ^{(ℓ)}(f(γ')+1, 0^{n+1})`,
  `f(λ)[n] = f(λ[n])`.
Sums recurse into the last summand. "Zero" is tested semantically by the structural `isZ`
(`zero` and sums of zeros), so the rules are meaningful for every term, normal form or not.

Trusted: the definitions in this file. The fast-growing hierarchy `fghT` along `vfs` is defined in
`Spec/FinVeblenFGH.lean`.
-/

open Ordinal

namespace TreeLean

/-- Terms of the notation. -/
inductive VT : Type
  | zero : VT
  | add : VT → VT → VT
  | phi : ℕ → List VT → VT → VT
  deriving Inhabited

namespace VT

/-- The ordinal denoted by a term. -/
noncomputable def repr : VT → Ordinal.{0}
  | zero => 0
  | add p r => p.repr + r.repr
  | phi ℓ args γ => Phi (levelBase ℓ) (args.map repr) γ.repr

/-- Structural zero test: `zero` and sums of zeros (these are exactly the terms of value 0). -/
def isZ : VT → Bool
  | zero => true
  | add p r => p.isZ && r.isZ
  | phi _ _ _ => false

/-- `1 = φ^{(0)}(0) = ω^0`. -/
def one : VT := phi 0 [] zero

/-- `x + 1`. -/
def succ (x : VT) : VT := add x one

end VT

end TreeLean
