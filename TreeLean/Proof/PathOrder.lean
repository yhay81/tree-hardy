import TreeLean.Proof.Ordinal

/-!
# Two-labelled paths below `ω ^ ω`

For the two unary symbols of [Theorem T1](https://github.com/yhay81/natural-well-orderings/blob/4c5eb956d4801426013bfb96e495fdc9fd77e867/formal/NWO/Proofs/T1_UnaryLPO.lean), the ordinal
operations are successor and `α ↦ ω * (1 + α)`. Here words of unary symbols
are actual TREE paths, using an existing label for their terminal vertex.
-/

open Ordinal

namespace TreeLean.PathOrder

/-- A word as a path with the specified terminal label. -/
def path {L : Type} (last : L) : List L → T L
  | [] => .leaf last
  | a :: w => .node a [path last w]

@[simp] theorem size_path {L : Type} (last : L) (w : List L) :
    (path last w).size = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [path, T.size, T.sizeL, ih, Nat.add_comm]

/-- Deleting letters corresponds exactly to contracting edges of a path.
The terminal label may also occur in the word. -/
theorem emb_path_iff_sublist {L : Type} (last : L) (u v : List L) :
    T.Emb (path last u) (path last v) ↔ u.Sublist v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil =>
      simp only [List.Sublist.refl, iff_true]
      exact .root _ _ _ id (fun _ _ h => h) (fun i => Fin.elim0 i)
    | cons a u =>
      constructor
      · intro h
        cases h with
        | sub hm _ => simp at hm
        | root _ _ _ f _ _ => exact Fin.elim0 (f 0)
      · simp
  | cons b v ih =>
    constructor
    · intro h
      cases u with
      | nil => exact List.nil_sublist _
      | cons a u =>
        cases h with
        | sub hm he =>
          obtain rfl := List.mem_singleton.mp hm
          exact (ih _ |>.mp he).cons _
        | root _ _ _ f _ he =>
          have he0 := he 0
          rw [Fin.eq_zero (f 0)] at he0
          exact ((ih _).mp he0).cons_cons _
    · intro h
      cases h with
      | cons _ hs => exact .sub (by simp) ((ih _).mpr hs)
      | cons_cons _ hs =>
        refine .root _ _ _ id (fun _ _ h => h) (fun i => ?_)
        rw [Fin.eq_zero i]
        exact (ih _).mpr hs

/-- Unary T1 valuation for the alphabet `0, 1`. -/
noncomputable def value : List (Fin 2) → Ordinal.{0}
  | [] => 0
  | a :: w => if a = 0 then value w + 1 else ω * (1 + value w)

private theorem value_le_cons (a : Fin 2) (w : List (Fin 2)) :
    value w ≤ value (a :: w) := by
  rw [value]
  split
  · exact le_self_add
  · exact (le_add_left (le_refl (value w))).trans (Ordinal.le_mul_right _ omega0_pos)

/-- The ordinal value gives a monotone invariant of Friedman's embedding on paths. -/
theorem value_le_of_emb {u v : List (Fin 2)} (h : T.Emb (path 0 u) (path 0 v)) :
    value u ≤ value v := by
  have hs := (emb_path_iff_sublist 0 u v).mp h
  clear h
  induction hs with
  | slnil => exact le_rfl
  | cons a hs ih => exact ih.trans (value_le_cons _ _)
  | cons_cons a hs ih =>
    rw [value, value]
    split
    · exact add_le_add_left ih _
    · exact mul_le_mul_right (add_le_add_right ih _) _

private theorem omega_mul_pow (n : ℕ) :
    ω * ω ^ (n : Ordinal.{0}) = ω ^ ((n + 1 : ℕ) : Ordinal.{0}) := by
  rw [← opow_one_add, ← Nat.cast_add_one_comm, Nat.cast_add_one]

private theorem value_lt_ceiling (w : List (Fin 2)) : value w < ω ^ ω := by
  induction w with
  | nil => exact opow_pos _ omega0_pos
  | cons a w ih =>
    rw [value]
    split
    · exact isPrincipal_add_omega0_opow _ ih (one_lt_opow.mpr ⟨one_lt_omega0, omega0_ne_zero⟩)
    · have hsmall := isPrincipal_add_omega0_opow ω
          (one_lt_opow.mpr ⟨one_lt_omega0, omega0_ne_zero⟩) ih
      have heq : ω * (ω ^ (ω : Ordinal.{0})) = ω ^ (ω : Ordinal.{0}) := by
        rw [← opow_one_add, one_add_omega0]
      exact (mul_lt_mul_of_pos_left hsmall omega0_pos).trans_eq heq

private theorem value_pos_cons (a : Fin 2) (w : List (Fin 2)) : 0 < value (a :: w) := by
  rw [value]
  split
  · exact add_pos_of_right zero_lt_one _
  · exact mul_pos omega0_pos (add_pos_of_pos_of_nonneg zero_lt_one zero_le)

private theorem high_ne_low (u v : List (Fin 2)) : ω * (1 + value u) ≠ value v + 1 := by
  have h := isSuccLimit_mul_left isSuccLimit_omega0
    (add_pos_of_pos_of_nonneg zero_lt_one (show 0 ≤ value u from zero_le))
  exact fun he => h.succ_ne (value v) (by simpa [Order.succ_eq_add_one] using he.symm)

/-- Each ordinal in the range has a unique code: the lower symbol produces a
successor and the higher symbol produces a nonzero limit. -/
theorem value_injective : Function.Injective value := by
  intro u
  induction u with
  | nil =>
    rintro (_ | ⟨b, v⟩) h
    · rfl
    · exact ((value_pos_cons b v).ne' h.symm).elim
  | cons a u ih =>
    rintro (_ | ⟨b, v⟩) h
    · exact ((value_pos_cons a u).ne' h).elim
    · simp only [value] at h
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · simp [ha, hb] at h
        exact List.cons.injEq .. |>.mpr ⟨ha.trans hb.symm, ih h⟩
      · simp [ha, hb] at h
        exact (high_ne_low v u h.symm).elim
      · simp [ha, hb] at h
        exact (high_ne_low u v h).elim
      · simp only [ha, hb, ↓reduceIte] at h
        have hab : a = b := by omega
        have ht : 1 + value u = 1 + value v := by
          simpa only [mul_div_cancel _ omega0_ne_zero] using congrArg (· / ω) h
        exact List.cons.injEq .. |>.mpr ⟨hab, ih ((add_right_inj _).mp ht)⟩

private theorem value_prefix_zeros (w : List (Fin 2)) (n : ℕ) :
    value (List.replicate n 0 ++ w) = value w + n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, value, ih, add_assoc]

private theorem exists_word_of_lt_pow (n : ℕ) {α : Ordinal.{0}} (h : α < ω ^ (n : Ordinal)) :
    ∃ w, value w = α := by
  induction n generalizing α with
  | zero =>
    have : α = 0 := Order.lt_one_iff.mp (by simpa using h)
    exact ⟨[], this.symm⟩
  | succ n ih =>
    rw [← omega_mul_pow] at h
    have hq := (lt_mul_iff_div_lt omega0_ne_zero).mp h
    obtain ⟨r, hr⟩ := lt_omega0.mp (Ordinal.mod_lt α omega0_ne_zero)
    have hform := div_add_mod α ω
    rw [hr] at hform
    by_cases hz : α / ω = 0
    · exact ⟨List.replicate r 0 ++ [], by rw [value_prefix_zeros]; simpa [value, hz] using hform⟩
    · obtain ⟨w, hw⟩ := ih ((Ordinal.sub_le_self (α / ω) 1).trans_lt hq)
      refine ⟨List.replicate r 0 ++ 1 :: w, ?_⟩
      rw [value_prefix_zeros, value, ite_eq_right (by decide : ¬ (1 : Fin 2) = 0), hw,
        Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr hz), hform]

/-- These path values attain every ordinal below `ω ^ ω`. -/
theorem range_value : Set.range value = Set.Iio (ω ^ (ω : Ordinal.{0})) := by
  ext α
  constructor
  · rintro ⟨w, rfl⟩
    exact value_lt_ceiling w
  · intro h
    obtain ⟨b, hb, hα⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp h
    obtain ⟨n, rfl⟩ := lt_omega0.mp hb
    exact exists_word_of_lt_pow n hα

/-- A controlled descent of path values yields a bad sequence with exactly
one more vertex per word than its number of symbols. -/
theorem badWL_of_descending (n : ℕ) (words : List (List (Fin 2)))
    (sizes : ∀ i (hi : i < words.length), words[i].length ≤ n + i)
    (descends : ∀ i j (hj : j < words.length) (hij : i < j),
      value words[j] < value (words[i]'(hij.trans hj))) :
    BadWL n (words.map (path 0)) := by
  constructor
  · intro i hi
    have h := sizes i (by simpa using hi)
    rw [List.getElem_map, size_path]
    omega
  · intro i j hj hij he
    exact (descends i j (by simpa using hj) hij).not_ge (value_le_of_emb (by simpa using he))

end TreeLean.PathOrder
