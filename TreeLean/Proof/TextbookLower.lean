import TreeLean.Proof.OrdinaryLimitLower
import TreeLean.Proof.TextbookHardy

/-!
# The textbook diagonal fits below ordinary TREE with two extra labels

`TREEk_ge_fghT` codes the textbook hierarchy below `f_{K+1}(0)` with `K + 1` labels, the same
count as for admissible normal-form sequences. The first limit step from `Θ_n = f_n(0)` lands
below `f_n(0)`, with quadratic norm; a doubled ordinary prefix pays for it. So the textbook
diagonal satisfies the same bound as the canonical one: `f_{Θ_n}(n) < TREE(n+2)`.
-/

namespace TreeLean.OrdinaryDiagonal

/-- At argument one the hierarchy never exceeds two. -/
theorem fghT_one_le (t : VT) : fghT t 1 ≤ 2 := by
  rcases hv : vfs t with (_ | t') | f
  · rw [fghT_of_none hv]
  · rw [fghT_of_some hv, Function.iterate_one]; exact fghT_one_le t'
  · rw [fghT_of_inr hv]; exact fghT_one_le (f 1)
termination_by wv t
decreasing_by
  · exact wv_lt_of_some hv
  · exact wv_lt_of_inr t f hv 1

private theorem big_prefix : ∀ k : ℕ, ∃ p, TREEge (k+3) p ∧ 9000100 + 300*k + 20*(k*k) ≤ p
  | 0 => by
    obtain ⟨p, hp, h⟩ := initial_prefix 0
    exact ⟨p, hp, by omega⟩
  | k+1 => by
    obtain ⟨p, hp, h⟩ := big_prefix k
    exact ⟨_, double_length hp, by nlinarith⟩

/-- The same bad prefix pays for every input up to the level. -/
theorem textbook_level_input_lt2 (k x m : ℕ) (hx : x ≤ k+2) (hm : IsTREE (k+2+2) m) :
    fghT (levelIndex (k+2)) x < m := by
  let b := fun j => VT.phi (k+1) (VT.one :: List.replicate j VT.zero) VT.zero
  have hstep : vfs (levelIndex (k+2)) = .inr b := by
    simp [levelIndex, b, vfs_phi, vfs_zero, splitLast, dropZeros, vfsPhi]
  rw [fghT_of_inr hstep]
  have hlt : (b x).repr < levelBase (k+2) 0 := by
    have := vfs_lt _ _ hstep x
    rwa [levelIndex_repr] at this
  have hnorm : ts (b x) = (x+3)*(k+4) := by
    simp [b, ts_phi, ts_one, ts, Nat.add_assoc]
    ring
  obtain ⟨p, hp, hlarge⟩ := big_prefix k
  obtain ⟨xs, hbad, hlen⟩ := TREEk_ge_fghT (k+1) (b x) hlt x
  have hlog := log_lin (ts (b x))
  have hbudget : 7*(ρ7 (ts (b x)) + x/8) ≤ p+2 := by
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = k*k := ⟨_, rfl⟩
    have hsq : (k+5)*(k+4) = kk + 9*k + 20 := by rw [hkk]; ring
    have hsize := Nat.mul_le_mul_right (k+4) (show x+3 ≤ k+5 by omega)
    rw [hnorm] at hlog ⊢
    rw [hsq] at hsize
    rw [← hkk] at hlarge
    dsimp only [ρ7]
    omega
  obtain ⟨zs, hz, hzlen⟩ := marker_prefix hp hbad (by omega)
  have hmax := hm.2 zs hz
  rw [hzlen] at hmax
  omega

/-- **The textbook diagonal at level and argument `n` fits strictly below ordinary TREE at
`n+2` labels**, as the canonical one does. -/
theorem textbook_level_diagonal_lt2 (n m : ℕ) (hm : IsTREE (n+2) m) :
    fghT (levelIndex n) n < m := by
  match n with
  | 0 =>
    have h1 : vfs (levelIndex 0) = .inl (some VT.zero) := by
      simp [levelIndex, vfs_phi, vfs_zero, splitLast, dropZeros, vfsPhi]
    rw [fghT_of_some h1, Function.iterate_zero_apply]
    obtain ⟨xs, hx, hlen⟩ := TREE_two.1
    have := hm.2 xs hx
    omega
  | 1 =>
    have h1 := fghT_one_le (levelIndex 1)
    obtain ⟨p, ⟨xs, hx, hlen⟩, hlarge⟩ := initial_prefix 0
    have := hm.2 xs hx
    omega
  | k+2 => exact textbook_level_input_lt2 k (k+2) m le_rfl hm

end TreeLean.OrdinaryDiagonal
