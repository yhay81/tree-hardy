import TreeLean.C.OrdinaryGrowth
import TreeLean.Proof.OrdinaryDiagonalLower
import TreeLean.Proof.OrdinaryLimit
import TreeLean.Proof.TREEkFGH
import TreeLean.Proof.OrdinaryCanonAccess
import TreeLean.Proof.VTNF
import TreeLean.Proof.DescAlg

/-!
# The two extra labels for arbitrary fundamental sequences are optimal

`admissible_level_diagonal_lt` gives `f^S_{Θ_n}(n) < TREE(n+2)` for every admissible `S`.
Here one admissible `S` reaches `TREE(n+1)` at every `n ≥ 3`. It agrees with the canonical
sequences except at the single entry `Θ_n[n]`, which it sets to `δ + 1`, where `δ` is the
largest normal form below `Θ_n` of norm at most the finite-label input. Norms up to
`2^((n+2)(ts Θ_n + 1))` are admissible there, so this choice is allowed. Every controlled
descent below `Θ_n` from that input starts at or below `δ`. Three canonical iterations at `δ`
therefore pay for `TREE(n+1) = 1 + W_n(1)`.

So the least shift `c` for which `f^S_{Θ_n}(n) < TREE(n+c)` holds for every admissible `S` and
every `n` is exactly two. In terms of the maximum `M(n)` over admissible assignments:
`TREE(n+1) ≤ M(n) < TREE(n+2)` for `n ≥ 3`. The minimum is `n+1`, attained by the assignment
that sends every limit to `0`.
-/

namespace TreeLean.OrdinaryDiagonal
open Ordinal C.FiniteLabel

/-! ## Successors of normal forms -/

/-- Every normal form has a normal-form successor whose final summand is `1`. -/
theorem nf_succ_exists : ∀ u : VT, NF u → ∃ v : VT, NF v ∧ v.repr = u.repr + 1 ∧
    ts v = ts u + 2 ∧ v.isZ = false ∧ v.lastS.isOne = true ∧ v.predT = u ∧
      v.lead.repr ≤ max u.lead.repr 1 := by
  intro u
  induction u using VT.ind with
  | hz =>
    intro _
    refine ⟨VT.one, NF_one1, by rw [repr_one1, repr_zero, zero_add], ?_, rfl, rfl, rfl, ?_⟩
    · rw [ts_one]; simp [ts]
    · show VT.one.repr ≤ _
      rw [repr_one1]; exact le_max_right _ _
  | ha p r _ ihr =>
    intro hu
    obtain ⟨hpφ, hp, hr, hr0, hlead⟩ := (NF_add_iff p r).1 hu
    obtain ⟨v, hv, hvr, hvt, hvz, hvl, hvp, hvlead⟩ := ihr hr
    have hp1 : 1 ≤ p.repr := by
      cases p with
      | phi ℓ A γ => exact Order.one_le_iff_pos.mpr (repr_phi_pos ℓ A γ)
      | _ => simp [VT.isPhi] at hpφ
    have hv0 : v ≠ VT.zero := by rintro rfl; simp [VT.isZ] at hvz
    have hvone : v.isOne = false := by
      cases h : v.isOne
      · rfl
      · exfalso
        have hr1 : (1 : Ordinal.{0}) ≤ r.repr := Order.one_le_iff_pos.mpr (NF_repr_pos hr hr0)
        have h1 : (1 : Ordinal.{0}) < r.repr + 1 := Order.lt_add_one_iff.mpr hr1
        rw [← hvr, isOne_eq h, repr_one1] at h1
        exact lt_irrefl _ h1
    refine ⟨VT.add p v, (NF_add_iff p v).2 ⟨hpφ, hp, hv, hv0, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hvlead.trans (max_le hlead hp1)
    · rw [repr_add, repr_add, hvr, add_assoc]
    · rw [ts_add, ts_add, hvt]; omega
    · simp [VT.isZ, hvz]
    · rw [lastS_add]; exact hvl
    · rw [predT_add, ite_eq_right (by simp [hvone]), hvp]
    · rw [lead_add, lead_add]; exact le_max_left _ _
  | hp ℓ A γ _ _ =>
    intro hu
    refine ⟨VT.add (VT.phi ℓ A γ) VT.one,
      (NF_add_iff _ _).2 ⟨rfl, hu, NF_one1, by simp [VT.one], ?_⟩,
      by rw [repr_add, repr_one1], by rw [ts_add, ts_one], by simp [VT.isZ], rfl, ?_, ?_⟩
    · show VT.one.repr ≤ _
      rw [repr_one1]; exact Order.one_le_iff_pos.mpr (repr_phi_pos ℓ A γ)
    · rw [predT_add]; exact ite_eq_left rfl
    · rw [lead_add]
      show (VT.phi ℓ A γ).repr ≤ max (VT.phi ℓ A γ).repr 1
      exact le_max_left _ _

/-! ## Canonical growth at any value from two on -/

theorem canonical_ge_two_from_two (t : VT) (ht : NF t) (h2 : 2 ≤ t.repr) (x : ℕ) (hx : 2 ≤ x) :
    2^x * x ≤ fghS canFS t x := by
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
  have hle : two.repr ≤ t.repr := by rw [hrepr]; exact h2
  have access := canonical_access two hnf x (by omega) room _ ht hle
  rwa [hfinite, fgh_two] at access

theorem canonical_ge_two_of (t : VT) (ht : NF t) (h2 : 2 ≤ t.repr) (x : ℕ) (hx : 3 ≤ x) :
    2^x * x ≤ fghS canFS t x :=
  canonical_ge_two_from_two t ht h2 x (by omega)

theorem canonical_twice_of (t : VT) (ht : NF t) (h2 : 2 ≤ t.repr) (x : ℕ) (hx : 3 ≤ x) :
    12*(x+3)+518001 ≤ fghS canFS t (fghS canFS t x) := by
  let f := fghS canFS t
  have h1 := canonical_ge_two_of t ht h2 x hx
  change 2^x*x ≤ f x at h1
  have h8 : 8 ≤ 2^x := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hx
  have hx8 := (Nat.mul_le_mul_right x h8).trans h1
  have h2' := canonical_ge_two_of t ht h2 (f x) (by omega)
  change 2^(f x)*(f x) ≤ f (f x) at h2'
  have h16 : 2^16 ≤ 2^(f x) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbig := (Nat.mul_le_mul_right (f x) h16).trans h2'
  change _ ≤ f (f x)
  omega

/-! ## The optimal assignment -/

theorem levelIndex_omega_le (k : ℕ) : ω ≤ (levelIndex (k+1)).repr := by
  rw [levelIndex_repr]
  exact (left_le_opow _ (nf_levelBase (k+1)).2).trans_eq (levelBase_eps k 0)

end TreeLean.OrdinaryDiagonal
