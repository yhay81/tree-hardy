import TreeLean.Spec.FinVeblenFGH

/-!
# Checks: the M4 notation on familiar ordinals

The fundamental sequences of `vfs` on `ω`, `ε₀`, `Γ₀`, the small Veblen ordinal and the next
level, compared with the textbook ones, and the values `repr` of these terms.
-/

open Ordinal

namespace TreeLean

open VT

/-- `ω = φ(0, 1) = ω^1`. -/
def tω : VT := phi 0 [] VT.one
/-- `ε₀ = φ(1, 0)`. -/
def tε₀ : VT := phi 0 [VT.one] zero
/-- `Γ₀ = φ(1, 0, 0)`. -/
def tΓ₀ : VT := phi 0 [VT.one, zero] zero
/-- The small Veblen ordinal `f₁(0)`. -/
def tSVO : VT := phi 1 [] zero
/-- The base of level 2, `f₂(0)`. -/
def tL2 : VT := phi 2 [] zero

theorem vfs_one : vfs VT.one = .inl (some zero) := by
  simp [VT.one, vfs_phi, vfs_zero, splitLast, dropZeros, vfsPhi]

/-- `(t + 1)` has predecessor `t + 0`. -/
theorem vfs_succ (t : VT) : vfs (VT.succ t) = .inl (some (add t zero)) := by
  simp [VT.succ, vfs_add, vfs_one, vfsAdd]

/-- `ω[n] = 1 + ⋯ + 1` (`n + 1` ones). -/
theorem vfs_tω : vfs tω = .inr fun n => VT.rep (phi 0 [] zero) (n + 1) := by
  simp [tω, vfs_phi, vfs_one, splitLast, dropZeros, vfsPhi]

/-- `ε₀[n] = ω^ω^⋯^0` (`n` exponentials). -/
theorem vfs_tε₀ : vfs tε₀ = .inr fun n => (fun X => phi 0 [zero] X)^[n] zero := by
  simp [tε₀, vfs_phi, vfs_one, vfs_zero, splitLast, dropZeros, vfsPhi, VT.isZ, VT.one]
  rfl

/-- `Γ₀[n+1] = φ(Γ₀[n], 0)` (written `φ(0, Γ₀[n], 0)`). -/
theorem vfs_tΓ₀ : vfs tΓ₀ = .inr fun n => (fun X => phi 0 [zero, X] zero)^[n] zero := by
  simp [tΓ₀, vfs_phi, vfs_one, vfs_zero, splitLast, dropZeros, vfsPhi, VT.isZ, VT.one]
  rfl

/-- `SVO[n] = φ(1, 0^{n+1})`. -/
theorem vfs_tSVO : vfs tSVO = .inr fun n => phi 0 (VT.one :: List.replicate n zero) zero := by
  simp [tSVO, vfs_phi, vfs_zero, splitLast, dropZeros, vfsPhi]

/-- `f₁(1)[n] = φ(SVO + 1, 0^{n+1})`. -/
theorem vfs_tSVO_succ :
    vfs (phi 1 [] VT.one) = .inr fun n => phi 0 (VT.succ tSVO :: List.replicate n zero) zero := by
  simp [tSVO, vfs_phi, vfs_one, splitLast, dropZeros, vfsPhi]

/-- `f₂(0)[n] = φ^{(1)}(1, 0^{n+1})`. -/
theorem vfs_tL2 : vfs tL2 = .inr fun n => phi 1 (VT.one :: List.replicate n zero) zero := by
  simp [tL2, vfs_phi, vfs_zero, splitLast, dropZeros, vfsPhi]

/-! ## Values -/

theorem repr_one : repr VT.one = 1 := by
  simp [VT.one, VT.repr, Phi, levelBase]

theorem repr_tω : repr tω = ω := by
  simp [tω, VT.repr, repr_one, Phi, levelBase]

theorem repr_tε₀ : repr tε₀ = veblen 1 0 := by
  simp only [tε₀, VT.repr, List.map_cons, List.map_nil, repr_one]
  exact Phi_single_omega 1 0

theorem repr_tΓ₀ : repr tΓ₀ = Γ₀ := by
  simp only [tΓ₀, VT.repr, List.map_cons, List.map_nil, repr_one]
  exact Phi_one_zero 0

theorem repr_tSVO : repr tSVO = levelBase 1 0 := by
  simp [tSVO, VT.repr, Phi]

theorem repr_tL2 : repr tL2 = levelBase 2 0 := by
  simp [tL2, VT.repr, Phi]

end TreeLean
