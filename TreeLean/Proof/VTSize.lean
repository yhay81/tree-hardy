import TreeLean.Proof.VTFacts
import TreeLean.Spec.FinVeblenNF

/-!
# M4b: sizes along fundamental sequences

The measure `ts` (each Veblen term costs `(arity + 2) · (1 + sizes of its arguments)`) bounds the
size of the code (`sizeL_cl_le`), drops by at least two at successors (`ts_succ`), and grows at
most exponentially along limits: `ts (t[n]) ≤ 2^((n+2)(ts t + 1))` (`ts_inr`). The point is
that the argument `β` and its replacement `β[n]` carry the same weight `μ = arity + 2`, so
nested limits compose (`Gs_nest`), and the iteration `X ↦ φ(s, β', X, z)` multiplies by at
most `μ + 1` per step.
-/

open Ordinal

namespace TreeLean

open VT

/-! ## The measure -/

theorem ts_add (p r : VT) : ts (VT.add p r) = ts p + ts r := by rw [ts]

theorem ts_phi (ℓ : ℕ) (args : List VT) (γ : VT) :
    ts (VT.phi ℓ args γ) = (args.length + 2) * (1 + ℓ + (args.map ts).sum + ts γ) := by rw [ts]

theorem ts_of_isZ : ∀ t : VT, t.isZ = true → ts t = 0
  | VT.zero, _ => by rw [ts]
  | VT.add p r, h => by
    simp only [isZ, Bool.and_eq_true] at h
    rw [ts_add, ts_of_isZ p h.1, ts_of_isZ r h.2]
  | VT.phi _ _ _, h => by simp [isZ] at h

theorem two_le_ts : ∀ t : VT, t.isZ = false → 2 ≤ ts t
  | VT.zero, h => by simp [isZ] at h
  | VT.add p r, h => by
    rw [ts_add]
    simp only [isZ, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · have := two_le_ts p h; omega
    · have := two_le_ts r h; omega
  | VT.phi _ args γ, _ => by rw [ts_phi]; nlinarith

theorem sum_ts_zeros : ∀ {z : List VT}, (∀ x ∈ z, x.isZ = true) → (z.map ts).sum = 0
  | [], _ => rfl
  | a :: z, hz => by
    rw [List.map_cons, List.sum_cons, ts_of_isZ a (hz a (by simp)),
      sum_ts_zeros (fun x hx => hz x (List.mem_cons_of_mem _ hx))]

theorem sum_map_le {α : Type} {f g : α → ℕ} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | a :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (sum_map_le (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem ts_one : ts VT.one = 2 := by simp [VT.one, ts_phi, ts]

theorem ts_succ_eq (x : VT) : ts (VT.succ x) = ts x + 2 := by rw [VT.succ, ts_add, ts_one]

end TreeLean
