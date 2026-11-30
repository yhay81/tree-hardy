import TreeLean.C.OneLabelCap

/-!
# Finite-arity bounds at every Veblen level

At level `k`, a leading one followed by `d` zero arguments bounds tree names
with at most `d+1` fixed-arity constructors and smaller label ordinals. The
term lies below the next level and its norm is exactly `(k+3)*(d+3)`.
-/

open Ordinal
namespace TreeLean.C.FiniteLabel

/-- The arity bound at level `k`. At level zero this is `OneLabel.cap d`. -/
def cap (k d : ℕ) := VT.phi k (VT.one :: List.replicate d VT.zero) VT.zero

theorem cap_repr (k d : ℕ) :
    (cap k d).repr = Phi (levelBase k) (1 :: List.replicate d 0) 0 := by
  simp [cap, repr_phi, repr_one1, repr_zero]

theorem cap_fix (k d : ℕ) : ω ^ (cap k d).repr = (cap k d).repr := by
  cases k with
  | zero => exact OneLabel.cap_fix d
  | succ k =>
    rw [cap_repr]
    exact lift_fix_Phi (Nat.zero_lt_succ k) _ _ 0

theorem cap_pos (k d : ℕ) : 0 < (cap k d).repr := repr_phi_pos ..

theorem cap_nf (k d : ℕ) : NF (cap k d) := by
  apply (NF_phi_iff ..).2
  refine ⟨?_, NF_zero, ?_, by simp [VT.one]⟩
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨NF_one1, by rw [repr_one1]; exact one_lt_of_fix (cap_fix k d)⟩
    · obtain rfl := List.eq_of_mem_replicate ha
      exact ⟨NF_zero, by rw [repr_zero]; exact cap_pos k d⟩
  · rw [repr_zero]; exact cap_pos k d

theorem cap_norm (k d : ℕ) : ts (cap k d) = (k+3)*(d+3) := by
  simp [cap, ts_phi, ts_one, show ts VT.zero = 0 by rw [ts]]
  ring

theorem cap_lt_level (k d : ℕ) : (cap k d).repr < levelBase (k+1) 0 := by
  rw [cap_repr]
  apply Phi_lt_of_fp _ (nf_levelBase k) (lift_fix_of_lt (Nat.lt_succ_self k) 0 _)
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact one_lt_of_fix (levelBase_eps k 0)
    · obtain rfl := List.eq_of_mem_replicate ha
      exact (nf_levelBase (k+1)).2
  · exact (nf_levelBase (k+1)).2

/-- Inserting leading zeros compares every shorter argument list with the
leading one of the bound. -/
theorem phi_lt_cap {k d : ℕ} (as : List Ordinal.{0}) {γ : Ordinal.{0}}
    (hl : as.length ≤ d) (ha : ∀ a ∈ as, a < (cap k d).repr) (hg : γ < (cap k d).repr) :
    Phi (levelBase k) as γ < (cap k d).repr := by
  let padded := List.replicate (d - as.length) (0 : Ordinal.{0}) ++ as
  have h : Phi (levelBase k) (0 :: padded) γ < (cap k d).repr := by
    rw [cap_repr]
    apply Phi_lt_Phi_of_lt (nf_levelBase k) (zero_lt_one : (0 : Ordinal.{0}) < 1)
    · simp [padded]; omega
    · intro x hx
      rw [← cap_repr]
      rcases List.mem_append.1 hx with hx | hx
      · obtain rfl := List.eq_of_mem_replicate hx; exact cap_pos k d
      · exact ha _ hx
    · rwa [← cap_repr]
  simpa only [Phi_zero_cons, padded, Phi_replicate_zero] using h

theorem cap_lt_next (k d : ℕ) : (cap k d).repr < (cap k (d+1)).repr := by
  rw [cap_repr k d]
  apply phi_lt_cap
  · simp
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact one_lt_of_fix (cap_fix ..)
    · obtain rfl := List.eq_of_mem_replicate ha
      exact cap_pos ..
  · exact cap_pos ..

theorem Mt_cap (k d : ℕ) : Mt (cap k d) = cap k d := by
  have hω : ω ≤ (cap k d).repr := (left_le_opow _ (cap_pos k d)).trans_eq (cap_fix k d)
  simp [Mt, not_lt.mpr hω, cap_fix]

theorem tree_lt_cap {k d : ℕ} (as : List Ordinal.{0}) (hl : as.length ≤ d+1)
    (ha : ∀ a ∈ as, a < (cap k d).repr) : oT k as < (cap k d).repr := by
  apply phi_lt_cap
  · simp; omega
  · exact fun _ hx => ha _ (List.mem_of_mem_drop (List.mem_reverse.1 hx))
  · exact succ_lt_fix (cap_fix k d) (naddL_lt_fix (cap_fix k d) ha)

/-- At lower levels there is no arity restriction. -/
theorem lower_tree_lt_cap {j k d : ℕ} (hjk : j < k) (as : List Ordinal.{0})
    (ha : ∀ a ∈ as, a < (cap k d).repr) : oT j as < (cap k d).repr := by
  apply Phi_lt_of_fp _ (nf_levelBase j)
  · rw [cap_repr]; exact lift_fix_Phi hjk _ _ _
  · exact fun _ hx => ha _ (List.mem_of_mem_drop (List.mem_reverse.1 hx))
  · exact succ_lt_fix (cap_fix k d) (naddL_lt_fix (cap_fix k d) ha)

/-- Closure under the word order used by the residual construction. -/
theorem word_lt_cap {k d : ℕ} (hd : 1 ≤ d) {r : Ordinal.{0}} (hr : r < (cap k d).repr) :
    oT 0 [1, r] < (cap k d).repr := by
  have h : ∀ a ∈ [1, r], a < (cap k d).repr := by
    simpa using And.intro (one_lt_of_fix (cap_fix k d)) hr
  cases k with
  | zero => exact tree_lt_cap _ (by simp; omega) h
  | succ k => exact lower_tree_lt_cap (Nat.zero_lt_succ k) _ h

end TreeLean.C.FiniteLabel
