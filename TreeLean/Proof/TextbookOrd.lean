import TreeLean.Proof.VTNF

/-!
# Ordinal facts for the Bachmann property of the textbook sequences

Prefixes of argument lists, closure of fixed points in the last and in a middle position, and the
case split comparing a principal value with `φ_g(L, γ)`: lower level, equal arguments, first
difference in favour of `L`, or a *dominant* value, which is a fixed point of
`ξ ↦ φ_h(ξ, 0^{|W|})` for a tail `W` of `L`.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-- Every argument is at most the value. -/
theorem le_Phi_of_mem : ∀ (L : List Ordinal.{0}) {g : Ordinal.{0} → Ordinal.{0}}, Nf g →
    ∀ {c : Ordinal.{0}}, c ∈ L → ∀ x, c ≤ Phi g L x
  | [], _, _, _, h, _ => absurd h List.not_mem_nil
  | a :: L, g, hg, c, h, x => by
    rw [Phi]
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨y, hy⟩ := Phi_mem_range L (nf_vF (goodOp_lift L.length) hg c) x
      rw [← hy]
      calc c ≤ vF (lift L.length) g c 0 :=
            (isNormal_vF_zero (goodOp_lift _) hg).strictMono.le_apply
        _ ≤ vF (lift L.length) g c y := (nf_vF (goodOp_lift _) hg c).1.monotone zero_le
    · exact le_Phi_of_mem L (nf_vF (goodOp_lift _) hg a) h x

end

end TreeLean
