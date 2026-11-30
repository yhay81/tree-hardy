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

end TreeLean.Theta
