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

theorem nadd_mono {x x' y y' : Ordinal.{0}} (hx : x' ≤ x) (hy : y' ≤ y) :
    nadd x' y' ≤ nadd x y := by
  rcases hx.lt_or_eq with hx | rfl
  · rcases hy.lt_or_eq with hy | rfl
    · exact ((nadd_lt_left hx).trans (nadd_lt_right hy)).le
    · exact (nadd_lt_left hx).le
  · rcases hy.lt_or_eq with hy | rfl
    · exact (nadd_lt_right hy).le
    · exact le_rfl

theorem nadd_zero (x : Ordinal.{0}) : nadd x 0 = x := by
  have : CE 0 = [] := by
    have h := S_CE 0
    by_contra hne
    exact absurd h (S_pos hne).ne'
  rw [nadd, this, List.append_nil, S_CE]

theorem le_nadd_left (x y : Ordinal.{0}) : x ≤ nadd x y := by
  rw [nadd, ← S_CE x]; conv_rhs => rw [S_CE x]
  exact S_le_append _ _

/-! ## Natural product -/

/-- The natural (Hessenberg) product. -/
def nmul (x y : Ordinal.{0}) : Ordinal.{0} :=
  S ((CE x).flatMap fun a => (CE y).map fun b => nadd a b)

/-- The product list of exponents. -/
def pmul (A B : List Ordinal.{0}) : List Ordinal.{0} := A.flatMap fun a => B.map fun b => nadd a b

theorem pmul_perm {A A' B B' : List Ordinal.{0}} (hA : A.Perm A') (hB : B.Perm B') :
    (pmul A B).Perm (pmul A' B') := by
  unfold pmul
  exact (hA.flatMap_right _).trans (List.Perm.flatMap_left _ fun a _ => hB.map _)

theorem nmul_S (A B : List Ordinal.{0}) : nmul (S A) (S B) = S (pmul A B) :=
  S_congr (pmul_perm (CE_S_perm A) (CE_S_perm B))

theorem pmul_append_left (P Q B : List Ordinal.{0}) : pmul (P ++ Q) B = pmul P B ++ pmul Q B := by
  simp [pmul]

theorem S_sorted_cons {a : Ordinal.{0}} {L : List Ordinal.{0}} (h : (a :: L).Pairwise (· ≥ ·)) :
    S (a :: L) = ω ^ a + S L := by
  rw [S, sortDesc_eq_of_pairwise h, sumW_cons, S, sortDesc_eq_of_pairwise (List.pairwise_cons.1 h).2]

/-- **Lexicographic decomposition** of two sorted exponent lists. -/
theorem lex_decomp : ∀ (A A' : List Ordinal.{0}), A.Pairwise (· ≥ ·) → A'.Pairwise (· ≥ ·) →
    S A' < S A → ∃ P a R R', A = P ++ a :: R ∧ A' = P ++ R' ∧ ∀ r ∈ R', r < a
  | [], A', _, _, h => by simp at h
  | a :: As, [], _, _, _ => ⟨[], a, As, [], by simp, by simp, by simp⟩
  | a :: As, a' :: As', hA, hA', h => by
    rcases lt_trichotomy a' a with hlt | heq | hgt
    · refine ⟨[], a, As, a' :: As', by simp, by simp, fun r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hlt
      · exact ((List.pairwise_cons.1 hA').1 r hr).trans_lt hlt
    · subst heq
      rw [S_sorted_cons hA, S_sorted_cons hA'] at h
      obtain ⟨P, b, R, R', h1, h2, h3⟩ := lex_decomp As As' (List.pairwise_cons.1 hA).2
        (List.pairwise_cons.1 hA').2 ((add_lt_add_iff_left _).1 h)
      exact ⟨a' :: P, b, R, R', by rw [h1]; rfl, by rw [h2]; rfl, h3⟩
    · exfalso
      have h1 : S (a :: As) < ω ^ (a + 1) := S_lt fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Order.lt_add_one_iff.2 le_rfl
        · exact Order.lt_add_one_iff.2 ((List.pairwise_cons.1 hA).1 x hx)
      have h2 : ω ^ (a + 1) ≤ S (a' :: As') :=
        ((opow_le_opow_iff_right one_lt_omega0).2 (Order.add_one_le_of_lt hgt)).trans
          (le_S (List.mem_cons_self ..))
      exact absurd (h.trans (h1.trans_le h2)) (lt_irrefl _)

theorem CE_ne_nil {y : Ordinal.{0}} (hy : y ≠ 0) : CE y ≠ [] := fun h => by
  have := S_CE y; rw [h, S_nil] at this; exact hy this.symm

/-- **Strict monotonicity of the natural product.** -/
theorem nmul_lt_left {x x' y : Ordinal.{0}} (hy : y ≠ 0) (h : x' < x) : nmul x' y < nmul x y := by
  set A := sortDesc (CE x)
  set A' := sortDesc (CE x')
  set B := CE y
  have hx : S A = x := by rw [← S_CE x]; exact S_congr (sortDesc_perm _)
  have hx' : S A' = x' := by rw [← S_CE x']; exact S_congr (sortDesc_perm _)
  have e1 : nmul x y = S (pmul A B) := by
    rw [← hx, ← S_CE y, nmul_S]
  have e2 : nmul x' y = S (pmul A' B) := by
    rw [← hx', ← S_CE y, nmul_S]
  obtain ⟨P, a, R, R', hA, hA', hR'⟩ := lex_decomp A A' (sortDesc_pairwise _)
    (sortDesc_pairwise _) (by rw [hx, hx']; exact h)
  rw [e1, e2, hA, hA', pmul_append_left, pmul_append_left]
  apply S_append_lt
  have hB : B ≠ [] := CE_ne_nil hy
  set m := (sortDesc B).headD 0
  have hm : m ∈ B := by
    have hne : sortDesc B ≠ [] := fun h0 => hB (List.Perm.eq_nil ((sortDesc_perm B).symm.trans
      (by rw [h0])))
    obtain ⟨b, L, hbL⟩ := List.exists_cons_of_ne_nil hne
    have : m = b := by simp [m, hbL]
    rw [this]; exact (sortDesc_perm B).subset (by rw [hbL]; exact List.mem_cons_self ..)
  have hlt : S (pmul R' B) < ω ^ nadd a m := S_lt fun z hz => by
    simp only [pmul, List.mem_flatMap, List.mem_map] at hz
    obtain ⟨r, hr, b, hb, rfl⟩ := hz
    exact (nadd_mono le_rfl (le_head_sortDesc hb)).trans_lt (nadd_lt_left (hR' r hr))
  refine hlt.trans_le (le_S ?_)
  simp only [pmul, List.flatMap_cons, List.mem_append, List.mem_map]
  exact Or.inl ⟨m, hm, rfl⟩

theorem nmul_opow (a b : Ordinal.{0}) : nmul (ω ^ a) (ω ^ b) = ω ^ nadd a b := by
  rw [← S_singleton a, ← S_singleton b, nmul_S, ← S_singleton]
  simp [pmul]

end

end TreeLean
