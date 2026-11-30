import TreeLean.Spec.FinVeblenFS
import TreeLean.Proof.VTValue

/-!
# Specification: the fast-growing hierarchy below `ϑ(Ω^ω ω)`

`fghT t` is the fast-growing hierarchy along the fundamental sequences `vfs` of
`Spec/FinVeblenFS.lean`, with the conventions of Mathlib's `Ordinal.fastGrowing` (and of `fgh`
in `Spec/Veblen.lean`):
`f_0(n) = n + 1`, `f_{t'+1}(n) = f_{t'}^n(n)`, `f_t(n) = f_{t[n]}(n)` for limits.

The definition is total for every term. Its termination proof uses the natural value `wv` of
`Proof/VTValue.lean`, which strictly decreases along `vfs`; the meaning of `fghT` is fixed by
the three defining equations alone, so that import is not part of the trusted text.
-/

namespace TreeLean

open VT

/-- The fast-growing hierarchy along `vfs`. -/
noncomputable def fghT (t : VT) : ℕ → ℕ :=
  match h : vfs t with
  | .inl none => fun n => n + 1
  | .inl (some t') => fun n => (fghT t')^[n] n
  | .inr f => fun n => fghT (f n) n
termination_by wv t
decreasing_by
  · exact wv_lt_of_some h
  · exact wv_lt_of_inr t f h n

end TreeLean
