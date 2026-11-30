import TreeLean.Proof.PublishedHardyIncreasing
import TreeLean.Proof.PublishedHardyPositions

/-! Direct checks at the first two positive members of the first endpoint
level. These tests concern the concrete bracket implemented in this library. -/
namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

private abbrev firstLevel := collapse (weight*(1 : ℕ))

private theorem firstLevel_limit : IsSuccLimit firstLevel := by
  rw [firstLevel,collapse_level]; exact eps_limit (levelBase_eps 0 0)

private theorem level_one_member (i : ℕ) :
    buchholzSteps.bracket firstLevel i = collapse (big^i) := by
  simpa only [Nat.cast_zero,mul_zero,zero_add] using buchholz_level 0 i

private theorem monomial_first_level (q d : ℕ) :
    buchholzSteps.bracket (collapse (weight*q+big^(d+1))) 1 = collapse (weight*q) := by
  simpa only [Function.iterate_one,iter_position,List.map_nil,highPart,pack,mul_zero,add_zero]
    using (monomial_brackets q d).2.2 1

private theorem monomial_first (d : ℕ) : buchholzSteps.bracket (collapse (big^(d+1))) 1 = 1 := by
  simpa only [Nat.cast_zero,mul_zero,zero_add,collapse_zero] using monomial_first_level 0 d

/-- At every finite level, the first step from the higher of two consecutive
positive members falls strictly below the lower member. -/
theorem finite_level_first_overshoot (q i : ℕ) :
    let p := collapse (weight*(q+1 : ℕ))
    let u := buchholzSteps.bracket p (i+1)
    let v := buchholzSteps.bracket p (i+2)
    IsSuccLimit v ∧ u < v ∧ v < p ∧ buchholzSteps.bracket v 1 < u := by
  dsimp only
  let p := collapse (weight*(q+1 : ℕ))
  have hp : IsSuccLimit p := by rw [show p=levelBase (q+1) 0 from collapse_level _]; exact eps_limit (levelBase_eps q _)
  have bound : p < limitOrdinal := by
    rw [show p=buchholzSteps.bracket limitOrdinal (q+1) from (buchholz_top _).symm]
    exact buchholzSteps.lt _ (eps_limit top_epsilon) _
  refine ⟨?_,buchholz_increasing bound.le hp (Nat.lt_succ_self _),buchholzSteps.lt _ hp _,?_⟩
  · rw [buchholz_level]; exact (monomial_brackets q (i+1)).1
  · rw [buchholz_level,buchholz_level,monomial_first_level q (i+1),← monomial_first_level q i]
    exact buchholzSteps.lt _ (monomial_brackets q i).1 1

private theorem epsilon_first : ω^(collapse (big^1))=collapse (big^1) := by
  apply high_candidate_epsilon (show big ≤ big^1 by simp)
  apply (collapse_isLeast _).1
  simpa only [Nat.cast_zero,mul_zero,zero_add] using
    (W_mul_add_lt_omega (i := 0) (pow_lt_W goodOmega_omegaOne 1)).le

/-- The intermediate-limit inequality with index one is incompatible with
the monomial brackets of the current concrete hierarchy. -/
theorem not_bachmann_below_endpoint : ¬ BachmannBelow buchholzSteps limitOrdinal := by
  intro B
  have level_lt : firstLevel < limitOrdinal := by
    rw [firstLevel,← buchholz_top]; exact buchholzSteps.lt _ (eps_limit top_epsilon) _
  let γ := buchholzSteps.bracket firstLevel 2
  have g_eq : γ = collapse (big^(1+1)) := level_one_member 2
  have g_lim : IsSuccLimit γ := by
    rw [g_eq]
    simpa only [Nat.cast_zero,mul_zero,zero_add] using (monomial_brackets 0 1).1
  have h := B.between firstLevel level_lt.le 1 (by decide) γ firstLevel_limit g_lim
    (buchholz_increasing level_lt.le firstLevel_limit (by decide : 1 < 2))
    (buchholzSteps.lt _ firstLevel_limit 2)
  rw [level_one_member,g_eq,monomial_first] at h
  exact (eps_one_lt epsilon_first).not_ge h

theorem hardy_endpoint_zero : hardy buchholzSteps limitOrdinal 0 = 1 := by
  rw [hardy_limit _ (eps_limit top_epsilon),buchholz_top]
  simp only [Nat.cast_zero,mul_zero,collapse_zero]
  simpa only [zero_add,hardy_zero] using hardy_succ buchholzSteps 0 0

theorem hardy_endpoint_one : hardy buchholzSteps limitOrdinal 1 = 2 := by
  rw [hardy_limit _ (eps_limit top_epsilon),buchholz_top,hardy_limit _ firstLevel_limit,
    level_one_member,hardy_limit _ (eps_limit epsilon_first)]
  rw [monomial_first 0]
  simpa only [zero_add,hardy_zero] using hardy_succ buchholzSteps 0 1

private theorem input_two_grows (a : Ordinal.{0}) (ha : a ≤ limitOrdinal) (pos : 0 < a) :
    2 < hardy buchholzSteps a 2 := by
  induction a using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl _ pos).elim
  | add_one a _ => rw [hardy_succ]; exact (Nat.lt_succ_self 2).trans_le (le_hardy _ _ _)
  | limit a lim ih =>
    rw [hardy_limit _ lim]
    have lt := buchholzSteps.lt a lim 2
    exact ih _ lt (lt.le.trans ha) (zero_le.trans_lt (buchholz_increasing ha lim (by decide : 0 < 2)))

theorem least_hardy_input_two :
    IsLeast {i | treeNumber 2 ≤ hardy buchholzSteps limitOrdinal i} 2 := by
  rw [treeNumber_two]
  refine ⟨input_two_grows _ le_rfl (eps_pos top_epsilon),?_⟩
  intro i hi
  by_contra! hh
  change 3 ≤ hardy buchholzSteps limitOrdinal i at hi
  interval_cases i <;> simp_all [hardy_endpoint_zero,hardy_endpoint_one]

end
end TreeLean.FDW
