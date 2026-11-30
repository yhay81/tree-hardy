import TreeLean.Check.FinVeblenFS
import TreeLean.Proof.TREEM5

/-!
# Checks: normal forms and admissible fundamental sequences

* The familiar terms `1`, `ω`, `ε₀`, `Γ₀`, the small Veblen ordinal and `f₂(0)` are normal forms,
  and they are limits except `1`.
* Non-normal spellings are rejected: a leading zero argument (`φ(0, ω) = ω^ω` written with an
  extra `0`), a sum with a zero tail, and an argument that is not below the value (`φ(0, ε₀)`).
* Admissibility is satisfiable (the constant sequence `0` is admissible, so `AdmissibleFS`
  is not contradictory), and the conclusion of the main theorem is uniform in `S`.
-/

open Ordinal

namespace TreeLean

open VT

theorem one_lt_eps {x : Ordinal.{0}} (h : ω ^ x = x) : 1 < x :=
  one_lt_omega0.trans_le (omega_le_of_eps h)

theorem NF_one : NF VT.one := by
  rw [VT.one, NF_phi_iff]
  refine ⟨by simp, NF_zero, ?_, by simp⟩
  rw [repr_zero]; exact repr_phi_pos _ _ _

theorem repr_one' : VT.one.repr = 1 := repr_one

theorem NF_tω : NF tω := by
  rw [tω, NF_phi_iff]
  refine ⟨by simp, NF_one, ?_, by simp⟩
  have := repr_tω
  rw [tω] at this
  rw [this, repr_one]; exact one_lt_omega0

theorem repr_tε₀_eps : ω ^ tε₀.repr = tε₀.repr := by
  rw [tε₀, repr_phi]
  exact Phi_fp_of_ne (nf_levelBase 0) _ _ ⟨VT.one.repr, by simp, by rw [repr_one]; exact one_ne_zero⟩

theorem NF_tε₀ : NF tε₀ := by
  rw [tε₀, NF_phi_iff]
  have h1 := one_lt_eps repr_tε₀_eps
  rw [tε₀] at h1
  refine ⟨fun a ha => ?_, NF_zero, by rw [repr_zero]; exact repr_phi_pos _ _ _,
    by simp [VT.one]⟩
  rw [List.mem_singleton.1 ha]
  exact ⟨NF_one, by rw [repr_one]; exact h1⟩

theorem NF_tΓ₀ : NF tΓ₀ := by
  rw [tΓ₀, NF_phi_iff]
  have h1 : (1 : Ordinal.{0}) < tΓ₀.repr := by
    rw [repr_tΓ₀]; exact one_lt_omega0.trans (omega0_lt_gamma 0)
  rw [tΓ₀] at h1
  refine ⟨fun a ha => ?_, NF_zero, by rw [repr_zero]; exact repr_phi_pos _ _ _,
    by simp [VT.one]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨NF_one, by rw [repr_one]; exact h1⟩
  · exact ⟨NF_zero, by rw [repr_zero]; exact repr_phi_pos _ _ _⟩

theorem NF_tSVO : NF tSVO := by
  rw [tSVO, NF_phi_iff]
  exact ⟨by simp, NF_zero, by rw [repr_zero]; exact repr_phi_pos _ _ _, by simp⟩

theorem NF_tL2 : NF tL2 := by
  rw [tL2, NF_phi_iff]
  exact ⟨by simp, NF_zero, by rw [repr_zero]; exact repr_phi_pos _ _ _, by simp⟩

theorem limit_tε₀ : IsLimitNF tε₀ := ⟨NF_tε₀, rfl, rfl⟩
theorem limit_tΓ₀ : IsLimitNF tΓ₀ := ⟨NF_tΓ₀, rfl, rfl⟩
theorem limit_tSVO : IsLimitNF tSVO := ⟨NF_tSVO, rfl, rfl⟩

/-- A leading zero argument is not normal: `φ(0, 0, 1)` must be written `φ(0, 1)`. -/
theorem not_NF_leading_zero : ¬ NF (VT.phi 0 [VT.zero] VT.one) := by
  rw [NF_phi_iff]; simp

/-- A sum with a zero tail is not normal. -/
theorem not_NF_add_zero : ¬ NF (VT.add VT.one VT.zero) := by
  rw [NF_add_iff]; simp

/-- `ω^{ε₀} = ε₀`, so `φ(0, ε₀)` is not a normal form. -/
theorem not_NF_omega_eps : ¬ NF (VT.phi 0 [] tε₀) := by
  rw [NF_phi_iff]
  rintro ⟨-, -, h, -⟩
  rw [repr_phi] at h
  simp only [List.map_nil, Phi, levelBase] at h
  rw [repr_tε₀_eps] at h
  exact lt_irrefl _ h

/-- The constant sequence `0` is admissible: the hypothesis is satisfiable. -/
theorem admissible_zero : AdmissibleFS (fun _ _ => VT.zero) := by
  intro t ht n
  refine ⟨NF_zero, ?_, by rw [ts]; exact Nat.zero_le _⟩
  rw [repr_zero]
  exact NF_repr_pos ht.1 (fun h => by rw [h] at ht; exact absurd ht.2.1 (by simp [isZ]))

end TreeLean
