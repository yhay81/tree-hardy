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

/-- `p · k` as `p + (p + ⋯ + (p + 0))`. -/
def rep (p : VT) : ℕ → VT
  | 0 => zero
  | k + 1 => add p (rep p k)

end VT

open VT

/-- Strip leading zeros: `(number stripped, rest)`. -/
def dropZeros : List VT → ℕ × List VT
  | [] => (0, [])
  | t :: l => if t.isZ then ((dropZeros l).1 + 1, (dropZeros l).2) else (0, t :: l)

/-- `splitLast args = some (s, β, m)` iff `args = s ++ β :: z` with `β` nonzero and `z` a block of
`m` zeros; `none` iff all arguments are zero. -/
def splitLast (l : List VT) : Option (List VT × VT × ℕ) :=
  match dropZeros l.reverse with
  | (_, []) => none
  | (m, β :: rest) => some (rest.reverse, β, m)

/-- `φ(s, β', X, z)` where the block `z` has `m` zeros. -/
def stepT (ℓ : ℕ) (s : List VT) (β' : VT) : ℕ → VT → VT
  | 0, X => phi ℓ (s ++ [β']) X
  | m + 1, X => phi ℓ (s ++ β' :: X :: List.replicate m VT.zero) VT.zero

/-- The `add` case of `vfs`, from the sequences of the summands. -/
def vfsAdd (p : VT) (Fp Fr : Option VT ⊕ (ℕ → VT)) : Option VT ⊕ (ℕ → VT) :=
  match Fr with
  | .inl none => Fp
  | .inl (some r') => .inl (some (VT.add p r'))
  | .inr f => .inr fun n => VT.add p (f n)

/-- The `phi` case of `vfs`, from `vfs γ` and (unless all arguments are zero) the split
`args = s ++ β :: 0^m` together with `vfs β`. -/
def vfsPhi (ℓ : ℕ) (args : List VT) (Fγ : Option VT ⊕ (ℕ → VT)) :
    Option (List VT × VT × ℕ × (Option VT ⊕ (ℕ → VT))) → Option VT ⊕ (ℕ → VT)
  | none =>
    match ℓ, Fγ with
    | 0, .inl none => .inl (some VT.zero)
    | 0, .inl (some γ') => .inr fun n => VT.rep (VT.phi 0 [] γ') (n + 1)
    | 0, .inr g => .inr fun n => VT.phi 0 [] (g n)
    | ℓ + 1, .inl none => .inr fun n => VT.phi ℓ (VT.one :: List.replicate n VT.zero) VT.zero
    | ℓ + 1, .inl (some γ') =>
      .inr fun n => VT.phi ℓ (VT.succ (VT.phi (ℓ + 1) [] γ') :: List.replicate n VT.zero) VT.zero
    | ℓ + 1, .inr g => .inr fun n => VT.phi (ℓ + 1) [] (g n)
  | some (s, _, m, Fβ) =>
    match Fγ, Fβ with
    | .inr g, _ => .inr fun n => VT.phi ℓ args (g n)
    | .inl none, .inl (some β') => .inr fun n => (stepT ℓ s β' m)^[n] VT.zero
    | .inl none, .inr f => .inr fun n => VT.phi ℓ (s ++ f n :: List.replicate m VT.zero) VT.zero
    | .inl (some γ'), .inl (some β') =>
      .inr fun n => (stepT ℓ s β' m)^[n] (VT.succ (VT.phi ℓ args γ'))
    | .inl (some γ'), .inr f => .inr fun n => stepT ℓ s (f n) m (VT.succ (VT.phi ℓ args γ'))
    | _, .inl none => .inl none -- unreachable: `β` is nonzero

theorem mem_of_dropZeros : ∀ {l : List VT} {β : VT} {rest : List VT},
    (dropZeros l).2 = β :: rest → β ∈ l
  | [], _, _, h => by simp [dropZeros] at h
  | t :: l, β, rest, h => by
    unfold dropZeros at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_of_dropZeros h)
    · simp only [List.cons.injEq] at h; rw [h.1]; exact List.mem_cons_self

theorem mem_of_splitLast {l s : List VT} {β : VT} {m : ℕ} (h : splitLast l = some (s, β, m)) :
    β ∈ l := by
  unfold splitLast at h
  split at h
  · simp at h
  · rename_i m' β' rest hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    have : (dropZeros l.reverse).2 = β' :: rest := by rw [hd]
    exact List.mem_reverse.1 (mem_of_dropZeros this)

/-- Fundamental sequences: `.inl none` (value zero), `.inl (some t')` (`t = t' + 1`),
`.inr f` (limit with `t[n] = f n`). -/
def vfs : VT → Option VT ⊕ (ℕ → VT)
  | VT.zero => .inl none
  | VT.add p r => vfsAdd p (vfs p) (vfs r)
  | VT.phi ℓ args γ => vfsPhi ℓ args (vfs γ)
      (match h : splitLast args with
        | none => none
        | some (s, β, m) =>
          have := mem_of_splitLast h
          some (s, β, m, vfs β))
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem this; omega)

theorem vfs_zero : vfs VT.zero = .inl none := by rw [vfs]

theorem vfs_add (p r : VT) : vfs (VT.add p r) = vfsAdd p (vfs p) (vfs r) := by rw [vfs]

theorem vfs_phi (ℓ : ℕ) (args : List VT) (γ : VT) :
    vfs (VT.phi ℓ args γ) =
      vfsPhi ℓ args (vfs γ) ((splitLast args).map fun x => (x.1, x.2.1, x.2.2, vfs x.2.1)) := by
  rw [vfs]
  congr 1
  split <;> simp_all

end TreeLean
