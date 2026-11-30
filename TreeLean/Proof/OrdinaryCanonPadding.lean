import TreeLean.Proof.OrdinaryCanonAccess
import TreeLean.Proof.OrdinaryFGH

/-!
# Two canonical iterations pay for the finite-label upper bound

The normal form of `2` has norm four. It is affordable at every intervening
limit starting at input three, hence each positive Veblen level dominates
the explicit finite function `F₂(x) = 2^x * x` at that same input.
-/

namespace TreeLean.OrdinaryDiagonal
open Ordinal

theorem canonical_level_ge_two (k x : ℕ) (hx : 3 ≤ x) :
    2^x * x ≤ fghS canFS (levelIndex (k+1)) x := by
  let two := VT.add VT.one VT.one
  have hnf : NF two := (NF_add_iff ..).mpr ⟨rfl, NF_one1, NF_one1, by simp [VT.one], le_rfl⟩
  have hrepr : two.repr = 2 := by simp [two, repr_add, repr_one1, one_add_one_eq_two]
  have hsize : ts two = 4 := by simp [two, ts_add, ts_one]
  have hwv : wv two = 2 := by
    change S (ex (VT.add VT.one VT.one)) = 2
    rw [ex_add, ex_one, S_append_zero, S_singleton, opow_zero, one_add_one_eq_two]
  have hfinite : fghS canFS two = fgh 2 := (fin_NF canFS 0 2 two hnf hwv).2
  have room (u : VT) (hu : NF u) (h : two.repr < u.repr) : ts two ≤ ts u + x := by
    have hne : u ≠ VT.zero := by rintro rfl; simp [hrepr, repr_zero] at h
    have htwo := two_le_ts u (NF_ne_zero_isZ hu hne)
    omega
  have hω : ω ≤ levelBase (k+1) 0 :=
    (left_le_opow _ (nf_levelBase (k+1)).2).trans_eq (levelBase_eps k 0)
  have hle : two.repr ≤ (levelIndex (k+1)).repr := by
    rw [hrepr, levelIndex_repr]
    exact (natCast_lt_omega0 2).le.trans hω
  have access := canonical_access two hnf x (by omega) room _ (levelIndex_nf _) hle
  rwa [hfinite, fgh_two] at access

/-- Two calls at one positive Veblen level fund the numerical upper bound
at offset one for every input from three onwards. -/
theorem canonical_level_twice (k x : ℕ) (hx : 3 ≤ x) :
    12*(x+2)+518000 ≤ fghS canFS (levelIndex (k+1)) (fghS canFS (levelIndex (k+1)) x) := by
  let f := fghS canFS (levelIndex (k+1))
  have h1 := canonical_level_ge_two k x hx
  change 2^x*x ≤ f x at h1
  have h8 : 8 ≤ 2^x := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hx
  have hx8 := (Nat.mul_le_mul_right x h8).trans h1
  have h2 := canonical_level_ge_two k (f x) (by omega)
  change 2^(f x)*(f x) ≤ f (f x) at h2
  have h16 : 2^16 ≤ 2^(f x) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbig := (Nat.mul_le_mul_right (f x) h16).trans h2
  change _ ≤ f (f x)
  omega

end TreeLean.OrdinaryDiagonal
