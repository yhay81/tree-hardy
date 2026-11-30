import TreeLean.C.StarWidth
import TreeLean.C.NatResidual

/-! Inverting two controlled-length bounds with a sublinear change of input. -/

namespace TreeLean.C.OneLabel
open Filter
noncomputable section
/-- Appending one clock letter preserves reflection of the state prefix.
Within a fixed-length block the clock letters themselves must compare. -/
theorem clock_frame_reflect {α β : Type} {R : α → β → Prop} {x : α} {y : β}
    {u : List α} {v : List β} (h : HigI R (u ++ [x]) (v ++ [y])) :
    HigI R u v ∧ (u.length = v.length → R x y) := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil =>
      refine ⟨.nil _, fun _ => ?_⟩
      cases h with
      | keep r _ => exact r
      | skip h => cases h
    | cons z zs =>
      have := NatRes.HigI.length_le h
      simp at this
  | cons z zs ih =>
    cases u with
    | nil => exact ⟨.nil _, by simp⟩
    | cons a as =>
      cases h with
      | keep r h =>
        obtain ⟨hp, hc⟩ := ih h
        exact ⟨.keep r hp, fun he => hc (by simpa using he)⟩
      | skip h =>
        obtain ⟨hp, _⟩ := ih h
        have hl := NatRes.HigI.length_le hp
        exact ⟨.skip hp, by simp only [List.length_cons] at hl ⊢; omega⟩

open Classical in
/-- Least width whose available length reaches the target. -/
def firstWidth (F : ℕ → ℕ) (hf : ∀ m, ∃ q, m ≤ F q) (m : ℕ) :=
  Nat.find (hf m)

private theorem firstWidth_spec {F : ℕ → ℕ} (hf : ∀ m, ∃ q, m ≤ F q) (m : ℕ) :
    m ≤ F (firstWidth F hf m) := by
  classical
  exact Nat.find_spec (hf m)

private theorem firstWidth_le {F : ℕ → ℕ} (hf : ∀ m, ∃ q, m ≤ F q) {m q : ℕ}
    (h : m ≤ F q) : firstWidth F hf m ≤ q := by
  classical
  exact Nat.find_min' (hf m) h

theorem firstWidth_tendsto {F : ℕ → ℕ} (hf : ∀ m, ∃ q, m ≤ F q) (hm : Monotone F) :
    Tendsto (firstWidth F hf) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [eventually_ge_atTop (F b + 1)] with m h
  by_contra! he
  have := (firstWidth_spec hf m).trans (hm he.le)
  omega

/-- Both comparisons may start at an arbitrary finite threshold. -/
theorem firstWidth_bounds {L H : ℕ → ℕ} (hL : ∀ m, ∃ q, m ≤ L q)
    (hH : ∀ m, ∃ n, m ≤ H n) (mL : Monotone L) (mH : Monotone H) {C : ℕ}
    (upper : ∀ᶠ q in atTop, L q ≤ H (q+C))
    (lower : ∀ᶠ n in atTop, H n ≤ L (n+n.sqrt+C)) :
    ∀ᶠ m in atTop, let q := firstWidth L hL m
                    let h := firstWidth H hH m
                    h ≤ q+C ∧ q ≤ h+h.sqrt+C := by
  filter_upwards [(firstWidth_tendsto hL mL).eventually upper,
    (firstWidth_tendsto hH mH).eventually lower] with m hu hl
  exact ⟨firstWidth_le hH ((firstWidth_spec hL m).trans hu),
    firstWidth_le hL ((firstWidth_spec hH m).trans hl)⟩

/-- Transfer the inverse-width estimate to the signed deficit without
truncating the subtraction on naturals. -/
theorem deficit_inverse_bounds {N h C : ℕ} (hN : 2^40 ≤ N)
    (lo : h ≤ openingWidth N (openingTarget N)+C)
    (hi : openingWidth N (openingTarget N) ≤ h+h.sqrt+C) :
    let D : ℤ := (3*N+3*hardyClockIndex N : ℕ) - (FiniteLabel.leastMaxInput 1 N : ℤ)
    3*(h : ℤ)-(3*C+78 : ℕ) ≤ D ∧ D ≤ 3*(h : ℤ)+(3*h.sqrt+3*C+5 : ℕ) := by
  obtain ⟨hl,hu⟩ := deficit_width_bounds hN
  dsimp only at hl hu ⊢
  push_cast
  omega

end
end TreeLean.C.OneLabel
