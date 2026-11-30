import TreeLean.Spec.Defs

/-!
# Sanity checks: TREE(1) = 1 and TREE(2) = 3
-/

namespace TreeLean
open T

variable {L : Type}

theorem T.size_pos (t : T L) : 1 ≤ t.size := by
  cases t; simp [T.size]

theorem T.eq_nil_of_size_le_one {a : L} {ts : List (T L)} (h : (node a ts).size ≤ 1) :
    ts = [] := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    have := T.size_pos t
    simp [T.size, T.sizeL] at h
    omega

/-- A single vertex embeds into any tree whose root has the same label. -/
theorem T.emb_leaf_root (a : L) (ts : List (T L)) : Emb (leaf a) (node a ts) :=
  Emb.root a [] ts (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)

theorem T.ne_root {a c : L} {ts : List (T L)} (h : ¬ Emb (leaf a) (node c ts)) : c ≠ a := by
  intro hc; subst hc; exact h (T.emb_leaf_root _ _)

theorem T.ne_child {a c : L} {ts : List (T L)} {t : T L} (h : ¬ Emb (leaf a) (node c ts))
    (ht : t ∈ ts) : ¬ Emb (leaf a) t :=
  fun he => h (Emb.sub ht he)

/-- `b[b]` embeds into any tree with root `b` whose first child has root `b`. -/
theorem T.emb_edge (b : L) (vs r : List (T L)) :
    Emb (node b [leaf b]) (node b (node b vs :: r)) := by
  refine Emb.root b [leaf b] (node b vs :: r) (fun _ => ⟨0, by simp⟩) ?_ ?_
  · intro i j _
    apply Fin.ext
    have hi : i.val < 1 := i.isLt
    have hj : j.val < 1 := j.isLt
    omega
  · intro i
    match i with
    | ⟨0, _⟩ => exact T.emb_leaf_root b vs

theorem fin2_eq : ∀ a x y : Fin 2, x ≠ a → y ≠ a → x = y := by decide

/-! ## TREE(1) = 1 -/

theorem no_bad2_one (t0 t1 : T (Fin 1)) (rest : List (T (Fin 1))) :
    ¬ Bad (t0 :: t1 :: rest) := by
  intro h
  have s0 := h.size_le 0 (by simp)
  have e01 := h.no_emb 0 1 (by simp) (by omega)
  simp at s0 e01
  cases t0 with | node a ts0 =>
  cases t1 with | node c ts1 =>
  have := T.eq_nil_of_size_le_one s0; subst this
  exact T.ne_root e01 (Subsingleton.elim _ _)

theorem bad_singleton (t : T L) (ht : t.size ≤ 1) : Bad [t] where
  size_le := by
    intro i h
    have : i = 0 := by simp at h; omega
    subst this; simpa using ht
  no_emb := by
    intro i j hj hij
    simp at hj; omega

theorem TREE_one : IsTREE 1 1 := by
  refine ⟨⟨[leaf 0], bad_singleton _ (by simp [T.size, T.sizeL]), rfl⟩, ?_⟩
  intro seq h
  match seq, h with
  | [], _ => simp
  | [_], _ => simp
  | t0 :: t1 :: rest, h => exact absurd h (no_bad2_one t0 t1 rest)

/-! ## TREE(2) = 3 -/

theorem no_bad4_two (t0 t1 t2 t3 : T (Fin 2)) (rest : List (T (Fin 2))) :
    ¬ Bad (t0 :: t1 :: t2 :: t3 :: rest) := by
  intro h
  have s0 := h.size_le 0 (by simp)
  have s1 := h.size_le 1 (by simp)
  have e01 := h.no_emb 0 1 (by simp) (by omega)
  have e02 := h.no_emb 0 2 (by simp) (by omega)
  have e03 := h.no_emb 0 3 (by simp) (by omega)
  have e12 := h.no_emb 1 2 (by simp) (by omega)
  have e23 := h.no_emb 2 3 (by simp) (by omega)
  simp at s0 s1 e01 e02 e03 e12 e23
  cases t0 with | node a ts0 =>
  cases t1 with | node c1 ts1 =>
  cases t2 with | node c2 ts2 =>
  cases t3 with | node c3 ts3 =>
  have := T.eq_nil_of_size_le_one s0; subst this
  have h1 := T.ne_root e01
  have h2 := T.ne_root e02
  have h3 := T.ne_root e03
  have := fin2_eq a c2 c1 h2 h1; subst this
  have := fin2_eq a c3 c2 h3 h2; subst this
  cases ts1 with
  | nil => exact e12 (T.emb_leaf_root _ _)
  | cons u r =>
    cases u with | node d us =>
    have hu := T.size_pos (node d us)
    have hr : r = [] := by
      cases r with
      | nil => rfl
      | cons w r' =>
        have := T.size_pos w
        simp [T.size, T.sizeL] at s1 hu this
        omega
    subst hr
    have hus : us = [] := by
      apply T.eq_nil_of_size_le_one (a := d)
      simp [T.size, T.sizeL] at s1 ⊢
      omega
    subst hus
    have hd : d = c3 :=
      fin2_eq a d c3 (T.ne_root (T.ne_child e01 (List.mem_cons_self))) h3
    subst hd
    cases ts2 with
    | nil => exact e23 (T.emb_leaf_root _ _)
    | cons v r2 =>
      cases v with | node e vs =>
      have he : e = d :=
        fin2_eq a e d (T.ne_root (T.ne_child e02 (List.mem_cons_self))) h3
      subst he
      exact e12 (T.emb_edge _ _ _)

/-- The witness `1, 2[2], 2` (labels `0, 1` here). -/
def seq2 : List (T (Fin 2)) := [leaf 0, node 1 [leaf 1], leaf 1]

theorem T.not_emb_leaf_of_root_ne {a c : L} (hc : c ≠ a) :
    ¬ Emb (leaf a) (node c []) := by
  intro h
  cases h with
  | sub hm _ => simp at hm
  | root _ _ _ _ _ _ => exact hc rfl

theorem bad_seq2 : Bad seq2 where
  size_le := by
    intro i h
    simp [seq2] at h
    match i, h with
    | 0, _ => simp [seq2, T.size, T.sizeL]
    | 1, _ => simp [seq2, T.size, T.sizeL]
    | 2, _ => simp [seq2, T.size, T.sizeL]
  no_emb := by
    intro i j hj hij
    simp [seq2] at hj
    have key01 : ¬ Emb (leaf (0 : Fin 2)) (node 1 [leaf 1]) := by
      intro h
      cases h with
      | sub hm he =>
        simp at hm; subst hm
        exact T.not_emb_leaf_of_root_ne (by decide) he
    have key02 : ¬ Emb (leaf (0 : Fin 2)) (leaf 1) :=
      T.not_emb_leaf_of_root_ne (by decide)
    have key12 : ¬ Emb (node (1 : Fin 2) [leaf 1]) (leaf 1) := by
      intro h
      cases h with
      | sub hm _ => simp at hm
      | root _ _ _ f _ _ => exact (f ⟨0, by simp⟩).elim0
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [seq2] using key01
    · simpa [seq2] using key02
    · simpa [seq2] using key12

theorem TREE_two : IsTREE 2 3 := by
  refine ⟨⟨seq2, bad_seq2, rfl⟩, ?_⟩
  intro seq h
  match seq, h with
  | [], _ => simp
  | [_], _ => simp
  | [_, _], _ => simp
  | [_, _, _], _ => simp
  | t0 :: t1 :: t2 :: t3 :: rest, h => exact absurd h (no_bad4_two t0 t1 t2 t3 rest)

end TreeLean
