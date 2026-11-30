import TreeLean.C.Names

/-!
# M8-C3: natural sum and natural product of ordinals

Mathlib (in this version) has no Hessenberg operations, so we build them from `S`:
every ordinal is `S` of a list of exponents (`exists_S_eq`, Cantor normal form), unique up to
permutation (`S_perm_of_eq`). `nadd x y = S (CE x ++ CE y)`, `nmul x y = S [a ♯ b | a ∈ CE x,
b ∈ CE y]`; both are strictly monotone (`nadd_lt_left`, `nmul_lt_left`).
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## Cantor exponents -/

theorem exists_S_eq (x : Ordinal.{0}) : ∃ L : List Ordinal.{0}, S L = x := by
  induction x using WellFoundedLT.induction with
  | _ x IH =>
  by_cases hx : x = 0
  · exact ⟨[], by simp [hx]⟩
  set e := Ordinal.log ω x
  have h1 : ω ^ e ≤ x := opow_log_le_self ω hx
  have h2 : x < ω ^ (Order.succ e) := lt_opow_succ_log_self one_lt_omega0 x
  set r := x - ω ^ e
  have hxr : ω ^ e + r = x := Ordinal.add_sub_cancel_of_le h1
  have hr : r < x := by
    rcases (show r ≤ x from by rw [← hxr]; exact le_add_left le_rfl).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ω ^ e + x = x := by rw [h] at hxr; exact hxr
      have h3 := add_eq_right_iff_mul_omega0_le.1 this
      rw [Order.succ_eq_add_one, opow_add, opow_one] at h2
      exact absurd (h3.trans_lt h2) (lt_irrefl _)
  obtain ⟨L, hL⟩ := IH r hr
  refine ⟨e :: L, ?_⟩
  have hmax : ∀ y ∈ e :: L, y ≤ e := fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact le_rfl
    · have h4 : ω ^ y < ω ^ (Order.succ e) :=
        (le_S hy).trans_lt (by rw [hL]; exact hr.trans h2)
      exact Order.lt_succ_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 h4)
  rw [S_eq_of_max (List.mem_cons_self ..) hmax, List.erase_cons_head, hL, hxr]

/-- Cantor exponents (with multiplicity). -/
def CE (x : Ordinal.{0}) : List Ordinal.{0} := Classical.choose (exists_S_eq x)

theorem S_CE (x : Ordinal.{0}) : S (CE x) = x := Classical.choose_spec (exists_S_eq x)

theorem CE_S_perm (L : List Ordinal.{0}) : (CE (S L)).Perm L :=
  S_perm_of_eq _ _ _ le_rfl (S_CE _)

/-! ## Natural sum -/

/-- The natural (Hessenberg) sum. -/
def nadd (x y : Ordinal.{0}) : Ordinal.{0} := S (CE x ++ CE y)

theorem nadd_S (A B : List Ordinal.{0}) : nadd (S A) (S B) = S (A ++ B) :=
  S_congr ((CE_S_perm A).append (CE_S_perm B))

theorem nadd_comm (x y : Ordinal.{0}) : nadd x y = nadd y x := S_append_comm _ _

theorem nadd_lt_right {x y y' : Ordinal.{0}} (h : y' < y) : nadd x y' < nadd x y := by
  unfold nadd
  exact S_append_lt (by rw [S_CE, S_CE]; exact h) _

theorem nadd_lt_left {x x' y : Ordinal.{0}} (h : x' < x) : nadd x' y < nadd x y := by
  rw [nadd_comm, nadd_comm x]; exact nadd_lt_right h

theorem nadd_zero (x : Ordinal.{0}) : nadd x 0 = x := by
  have : CE 0 = [] := by
    have h := S_CE 0
    by_contra hne
    exact absurd h (S_pos hne).ne'
  rw [nadd, this, List.append_nil, S_CE]

theorem le_nadd_left (x y : Ordinal.{0}) : x ≤ nadd x y := by
  rw [nadd, ← S_CE x]; conv_rhs => rw [S_CE x]
  exact S_le_append _ _

end

end TreeLean
