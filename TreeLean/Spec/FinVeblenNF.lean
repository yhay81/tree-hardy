import TreeLean.Spec.FinVeblenFS

/-!
# Specification: normal forms, a norm, and arbitrary fundamental sequences (M5)

For the notation of `Spec/FinVeblenFS.lean`:

* `NF t`: the usual normal forms. Sums `p + r` have a principal first summand `p ≥` the first
  summand of `r ≠ 0`; a principal term `φ^{(ℓ)}(a_k, …, a_1, γ)` has normal-form arguments that
  are all smaller than its value, and no leading zero argument.
* `ts`: the norm (size weighted by arity, counting levels). There are finitely many terms of
  each norm.
* Zero and successors are canonical: `t = predT t + 1` when the last summand of `t` is `1`.
  The only freedom is at limits. `AdmissibleFS S` says that `S` assigns to every limit
  normal form `t` normal forms `S t n` below `t`, of norm at most `2^((n+2)(ts t + 1))`.
  Nothing else is required: neither convergence nor the Bachmann property.
* `fghS S` is the fast-growing hierarchy along `S`. The guards in its definition only ensure
  totality; for admissible `S` they always hold.

Trusted: the definitions in this file.
-/

open Ordinal

namespace TreeLean

open VT

namespace VT

/-- Principal terms. -/
def isPhi : VT → Bool
  | phi _ _ _ => true
  | _ => false

/-- The term `1`. -/
def isOne : VT → Bool
  | phi 0 [] zero => true
  | _ => false

/-- The first summand of a sum, or the term itself. -/
def lead : VT → VT
  | add p _ => p
  | t => t

/-- The last summand of a sum, or the term itself. -/
def lastS : VT → VT
  | add _ r => lastS r
  | t => t

/-- Removing a final summand `1`. -/
def predT : VT → VT
  | add p r => if r.isOne then p else add p (predT r)
  | _ => zero

end VT

/-- The norm: `ts (φ^{(ℓ)}(a_k, …, a_1, γ)) = (k + 2)(1 + ℓ + Σ ts a_i + ts γ)`. -/
def ts : VT → ℕ
  | VT.zero => 0
  | VT.add p r => ts p + ts r
  | VT.phi ℓ args γ => (args.length + 2) * (1 + ℓ + (args.map ts).sum + ts γ)

/-- Normal forms. -/
def NF : VT → Prop
  | VT.zero => True
  | VT.add p r => p.isPhi = true ∧ NF p ∧ NF r ∧ r ≠ VT.zero ∧ r.lead.repr ≤ p.repr
  | VT.phi ℓ args γ =>
    (∀ a ∈ args, NF a ∧ a.repr < (VT.phi ℓ args γ).repr) ∧ NF γ ∧
      γ.repr < (VT.phi ℓ args γ).repr ∧ args.head? ≠ some VT.zero
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)

/-- Limit normal forms: nonzero, and the last summand is not `1`. -/
def IsLimitNF (t : VT) : Prop := NF t ∧ t.isZ = false ∧ t.lastS.isOne = false

/-- **Admissible fundamental sequences**: normal forms below the limit, with at most exponential
growth of the norm. -/
def AdmissibleFS (S : VT → ℕ → VT) : Prop :=
  ∀ t, IsLimitNF t → ∀ n, NF (S t n) ∧ (S t n).repr < t.repr ∧
    ts (S t n) ≤ 2 ^ ((n + 2) * (ts t + 1))

open Classical in
/-- The fast-growing hierarchy along an assignment `S` of fundamental sequences:
`f_0(n) = n + 1`, `f_{t'+1}(n) = f_{t'}^n(n)`, `f_t(n) = f_{S t n}(n)` at limits. -/
noncomputable def fghS (S : VT → ℕ → VT) (t : VT) : ℕ → ℕ :=
  if t.isZ then fun n => n + 1
  else if t.lastS.isOne then
    if h : t.predT.repr < t.repr then fun n => (fghS S t.predT)^[n] n else fun n => n + 1
  else fun n => if h : (S t n).repr < t.repr then fghS S (S t n) n else n + 1
termination_by t.repr

/-- **The canonical fundamental sequences** (Buchholz–Cichoń–Weiermann, with the norm `ts`):
`t[n]` is the largest normal form below `t` of norm at most `ts t + n`. (Such a largest element
exists below every nonzero `t`: there are finitely many normal forms of bounded norm.) -/
noncomputable def canFS (t : VT) (n : ℕ) : VT :=
  Classical.epsilon fun u => NF u ∧ ts u ≤ ts t + n ∧ u.repr < t.repr ∧
    ∀ v, NF v → ts v ≤ ts t + n → v.repr < t.repr → v.repr ≤ u.repr

/-- **Controlled descents** (M6): normal forms, strictly decreasing, the `i`-th of norm at most
`x + i`. Their maximal length is a canonical yardstick for growth, defined without any
fundamental sequences. -/
def CtrlDesc (x : ℕ) (l : List VT) : Prop :=
  (∀ i (h : i < l.length), NF l[i] ∧ ts l[i] ≤ x + i) ∧
    ∀ i j (hij : i < j) (hj : j < l.length), l[j].repr < (l[i]'(hij.trans hj)).repr

/-- **Controlled descents with slope `1/c`**: as `CtrlDesc`, but the `i`-th norm is at most
`x + ⌊i / c⌋`. -/
def CtrlDescC (c x : ℕ) (l : List VT) : Prop :=
  (∀ i (h : i < l.length), NF l[i] ∧ ts l[i] ≤ x + i / c) ∧
    ∀ i j (hij : i < j) (hj : j < l.length), l[j].repr < (l[i]'(hij.trans hj)).repr

end TreeLean
