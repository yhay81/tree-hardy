import TreeLean.Ordinal.Theta

/-! # A digit criterion for the collapse on the TREE interval

Below or at `Ω^ω * ω`, the only non-finite exponent that can appear in
base-`Ω` normal form is `ω`, whose coefficient is at most `ω`. Both fit
below a countable epsilon number. Thus only the finite-position digits
need to be tested. This expresses the closure used in `Theta` in terms
suited to comparison with a maximal-coefficient definition of collapse.
-/

namespace TreeLean.Theta
open Ordinal

variable {Ω : Ordinal.{0}} (hΩ : GoodOmega Ω)
include hΩ

theorem dd_iff_finite_digits {β ξ : Ordinal.{0}} (he : ω ^ β = β) (hb : β ≤ Ω)
    (hx : ξ ≤ Ω ^ ω * ω) :
    DD Ω β ξ ↔ ∀ m : ℕ, dig Ω m ξ < β := by
  refine ⟨dig_lt_of_DD hΩ he hb, fun hd => ?_⟩
  rcases hx.lt_or_eq with h | rfl
  · obtain ⟨i, η, hη, rfl⟩ := exists_decomp hΩ h
    obtain ⟨n, hn⟩ := exists_lt_pow_of_lt_W hΩ hη
    apply DD.of_level hΩ (n := n) hn
    intro m _
    simpa only [dig_W_mul_add] using hd m
  · exact DD.W_omega hΩ

/-- The candidate test does not call the closure construction recursively.
The earlier collapse values are tested on exactly the affordable digits. -/
theorem mem_S_iff_finite_digits {β α : Ordinal.{0}} (hb : β < Ω) (ha : α ≤ Ω ^ ω * ω) :
    β ∈ S Ω α ↔ ω ^ β = β ∧ (∀ m : ℕ, dig Ω m α < β) ∧
      ∀ ξ < α, (∀ m : ℕ, dig Ω m ξ < β) → theta Ω ξ < β := by
  constructor
  · intro h
    have he := eps_of_Cl hΩ hb h.1
    obtain ⟨hcl, hdd⟩ := (mem_S_iff he hb.le).1 h
    refine ⟨he, (dd_iff_finite_digits hΩ he hb.le ha).1 hdd, ?_⟩
    intro ξ hξ hd
    obtain ⟨i, η, hη, rfl⟩ := exists_decomp hΩ (hξ.trans_le ha)
    obtain ⟨n, hn⟩ := exists_lt_pow_of_lt_W hΩ hη
    exact hcl _ ((dd_iff_finite_digits hΩ he hb.le (hξ.le.trans ha)).2 hd)
      hξ (theta_lt_Omega hΩ (i := i) hn)
  · rintro ⟨he, hd, hcl⟩
    apply (mem_S_iff he hb.le).2
    exact ⟨fun ξ hξ hlt _ => hcl ξ hlt (dig_lt_of_DD hΩ he hb.le hξ),
      (dd_iff_finite_digits hΩ he hb.le ha).2 hd⟩

/-- An external collapse with the same least countable epsilon candidates
agrees with the closure collapse throughout the interval, including its endpoint. -/
theorem theta_eq_of_least_digit_candidate (F : Ordinal.{0} → Ordinal.{0})
    (hF : ∀ α ≤ Ω ^ ω * ω, IsLeast
      {β | β < Ω ∧ ω ^ β = β ∧ (∀ m : ℕ, dig Ω m α < β) ∧
        ∀ ξ < α, (∀ m : ℕ, dig Ω m ξ < β) → F ξ < β} (F α))
    (α : Ordinal.{0}) (ha : α ≤ Ω ^ ω * ω) : theta Ω α = F α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    obtain ⟨hmem, hmin⟩ := hF α ha
    obtain ⟨hb, he, hd, hcl⟩ := hmem
    have hcan : F α ∈ S Ω α :=
      (mem_S_iff_finite_digits hΩ hb ha).2 ⟨he, hd, fun ξ hξ hds =>
        (ih ξ hξ (hξ.le.trans ha)) ▸ hcl ξ hξ hds⟩
    have hle : theta Ω α ≤ F α := by rw [theta_eq]; exact csInf_le' hcan
    have ht := hle.trans_lt hb
    have hm : theta Ω α ∈ S Ω α := by rw [theta_eq]; exact csInf_mem ⟨_, hcan⟩
    obtain ⟨et, dt, ct⟩ := (mem_S_iff_finite_digits hΩ ht ha).1 hm
    exact le_antisymm hle (hmin ⟨ht, et, dt, fun ξ hξ hds =>
      (ih ξ hξ (hξ.le.trans ha)) ▸ ct ξ hξ hds⟩)

end TreeLean.Theta
