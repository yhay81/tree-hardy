import TreeLean.Proof.PublishedHardyClauses

/-! The higher-collapse witness in FDW Definition 4.1 can be recovered
from the terminal coefficient itself. No search above the TREE interval
is needed. The domain parameter also allows comparison with the paper's
collapse on its full domain. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta
noncomputable section

/-- The argument of a principal name, if present. -/
def collapseArgument : VT → Option Ordinal.{0}
  | .zero | .add _ _ => none
  | .phi q A g => some (arg q A g)

theorem collapseArgument_spec {D : Set Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}}
    (domain : Set.Iic endpoint ⊆ D) (agrees : ∀ a ≤ endpoint, f a = collapse a)
    (inj : Set.InjOn f D) (principal : ∀ b ∈ D, ∃ z : Ordinal.{0}, f b = ω^z)
    {t : VT} (hn : Normal t) {b} (hb : b ∈ D) :
    f b = raw t ↔ collapseArgument t = some b := by
  cases t with
  | zero =>
    obtain ⟨z,hz⟩ := principal b hb
    simp [raw,collapseArgument,hz,(opow_pos z omega0_pos).ne']
  | add p r =>
    simp [collapseArgument]
    intro he
    obtain ⟨z,hz⟩ := principal b hb
    have h := hn
    rw [Normal] at h
    have hp : raw p < raw (.add p r) := by
      rw [raw]; exact lt_add_of_pos_right _ (positive h.2.2.1 h.2.2.2.1).1
    have hs := leading hn (by simp) (z := z) (by simpa only [VT.lead,← hz,he] using hp)
    exact hs.ne (he.symm.trans hz)
  | phi q A g =>
    have harg : arg q A g ≤ endpoint := (below q (small (l := A++[g]))).le
    rw [raw_phi,← agrees _ harg]
    simp only [collapseArgument,Option.some.injEq]
    exact ⟨fun h => (inj hb (domain harg) h).symm, fun e => congrArg f e.symm⟩

/-- In the finite name, the candidate witness is unique, including when the
paper allows the quantifier to range above the formalized interval. -/
theorem later_witness {D : Set Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}}
    (domain : Set.Iic endpoint ⊆ D) (agrees : ∀ a ≤ endpoint, f a = collapse a)
    (inj : Set.InjOn f D) (principal : ∀ b ∈ D, ∃ z : Ordinal.{0}, f b = ω^z)
    (t : VT) (hn : Normal t) (a : Ordinal.{0}) :
    (∃ b ∈ D, a < b ∧ f b = raw t) ↔ ∃ b, collapseArgument t = some b ∧ a < b := by
  constructor
  · rintro ⟨b,hb,hab,he⟩
    exact ⟨b,(collapseArgument_spec domain agrees inj principal hn hb).1 he,hab⟩
  · rintro ⟨b,h,hab⟩
    have hb : b ∈ D := by
      cases t with
      | phi q A g =>
        simp only [collapseArgument,Option.some.injEq] at h
        exact h ▸ domain (below q (small (l := A++[g]))).le
      | zero | add => cases h
    exact ⟨b,hb,hab,(collapseArgument_spec domain agrees inj principal hn hb).2 h⟩

/-- FIX for a named terminal coefficient. The first argument is ξ, the
second is its raw approximation ξ[1]. The two tests at τ and τ+1 say ξ*=τ. -/
def fixTest (a oneStep : Ordinal.{0}) (t : VT) : Prop :=
  affordable oneStep (raw t) ∧ ¬ affordable a (raw t) ∧ affordable a (raw t+1) ∧
    ∃ b, collapseArgument t = some b ∧ a < b

theorem fixTest_iff (t : VT) (hn : Normal t) (a oneStep : Ordinal.{0}) :
    fixTest a oneStep t ↔
      affordable oneStep (raw t) ∧ ¬ affordable a (raw t) ∧ affordable a (raw t+1) ∧
        ∃ b ≤ endpoint, a < b ∧ collapse b = raw t := by
  unfold fixTest
  have h := later_witness (D := Set.Iic endpoint) (f := collapse)
    (by exact fun _ h => h) (fun _ _ => rfl) collapse_injective_on
    (fun b hb => (collapse_isLeast hb).1.2.1) t hn a
  rw [← h]
  rfl

end
end TreeLean.FDW.Codes
