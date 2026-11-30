import TreeLean.Proof.VTree

/-!
# Equations for the fast-growing hierarchy below `Γ₀`
-/

open Ordinal

namespace TreeLean

noncomputable section

theorem fgh_of_none {α : Ordinal.{0}} (h : fs α = .inl none) : fgh α = Nat.succ := by
  rw [fgh]; split <;> simp_all

theorem fgh_of_some {α β : Ordinal.{0}} (h : fs α = .inl (some β)) (n : ℕ) :
    fgh α n = (fgh β)^[n] n := by
  have : fgh α = fun n => (fgh β)^[n] n := by rw [fgh]; split <;> simp_all
  rw [this]

theorem fgh_of_inr {α : Ordinal.{0}} {f : ℕ → Ordinal.{0}} (h : fs α = .inr f) (n : ℕ) :
    fgh α n = fgh (f n) n := by
  have : fgh α = fun n => fgh (f n) n := by rw [fgh]; split <;> simp_all
  rw [this]

theorem fs_zero : fs 0 = .inl none := by rw [fs]; simp

/-- Finite successors have their predecessor as `fs`-predecessor. -/
theorem fs_nat_succ (k : ℕ) : fs ((k : Ordinal.{0}) + 1) = .inl (some k) := by
  have hΓ : (k : Ordinal.{0}) + 1 < Γ₀ := by exact_mod_cast natCast_lt_gamma (k + 1)
  obtain ⟨h1, h2, h3⟩ := fs_tree _ hΓ
  rcases hx : fs ((k : Ordinal.{0}) + 1) with (_ | β) | f
  · exact absurd (h1 hx) (by simp)
  · have := h2 β hx
    have hβ : β = k := Order.succ_injective (by simpa [Order.succ_eq_add_one] using this.symm)
    rw [hβ]
  · have := (h3 f hx).1
    rw [show (k : Ordinal.{0}) + 1 = ((k + 1 : ℕ) : Ordinal.{0}) by push_cast; rfl, gv_nat] at this
    exact absurd this (not_le.2 (natCast_lt_omega0 _))

theorem fgh_zero : fgh 0 = Nat.succ := fgh_of_none fs_zero

theorem fgh_nat_succ (k n : ℕ) : fgh ((k : Ordinal.{0}) + 1) n = (fgh k)^[n] n :=
  fgh_of_some (fs_nat_succ k) n

theorem fgh_one (n : ℕ) : fgh 1 n = 2 * n := by
  have := fgh_nat_succ 0 n
  simp only [Nat.cast_zero, zero_add] at this
  rw [this, fgh_zero, Nat.succ_iterate]; ring

theorem fgh_two (n : ℕ) : fgh 2 n = 2 ^ n * n := by
  have := fgh_nat_succ 1 n
  rw [show ((1 : ℕ) : Ordinal.{0}) + 1 = 2 by norm_num] at this
  rw [this, Nat.cast_one]
  have e : fgh 1 = fun x => 2 * x := funext fgh_one
  rw [e]
  have iter : ∀ k, (fun x : ℕ => 2 * x)^[k] n = 2 ^ k * n := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring
  exact iter n

end

end TreeLean
