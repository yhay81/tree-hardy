import TreeLean.Proof.Reach
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# M2: a monotone valuation of labelled trees beyond ε₀

Fix a label `o` ("Veblen label"). For a tree `t = node a [c₁, …, cₖ]` with children values
`xᵢ = vo(cᵢ)` put
* `vo t = ω^{x₁} ♯ ⋯ ♯ ω^{xₖ}` (natural sum, as for `ov`) if `a ≠ o`;
* `vo t = φ(m₂, m₁)` if `a = o`, where `m₁ ≥ m₂` are the largest and second largest `xᵢ`
  (`0` when missing) and `φ` is Mathlib's binary Veblen function.

Both rules are monotone in the multiset of children values and dominate every child, and an
embedding maps the children of a root injectively into children of the image root with the
same label. Hence `T.Emb s t → vo s ≤ vo t` (`vo_mono`), so a sequence of trees with strictly
decreasing `vo` is bad. Unlike `ov`, `vo` reaches every ordinal below `Γ₀`.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## Largest and second largest entries of a list -/

/-- The largest entry (`0` for the empty list). -/
def m1 : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | x :: l => max x (m1 l)

/-- The second largest entry, counted with multiplicity (`0` if there is none). -/
def m2 : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | x :: l => max (min x (m1 l)) (m2 l)

theorem le_m1_of_mem {x : Ordinal.{0}} : ∀ {l : List Ordinal.{0}}, x ∈ l → x ≤ m1 l
  | [], h => by simp at h
  | y :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_m1_of_mem h).trans (le_max_right _ _)

theorem m1_spec : ∀ l : List Ordinal.{0}, m1 l = 0 ∨ ∃ i, ∃ h : i < l.length, m1 l = l[i]
  | [] => Or.inl rfl
  | x :: l => by
    rcases le_total (m1 l) x with h | h
    · exact Or.inr ⟨0, by simp, by simp [m1, max_eq_left h]⟩
    · rcases m1_spec l with h0 | ⟨i, hi, he⟩
      · exact Or.inr ⟨0, by simp, by simp [m1, h0]⟩
      · refine Or.inr ⟨i + 1, by simpa using hi, ?_⟩
        rw [m1, max_eq_right h, he]; rfl

theorem le_m2 : ∀ {l : List Ordinal.{0}} {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
    i ≠ j → min l[i] l[j] ≤ m2 l
  | [], _, _, hi, _, _ => by simp at hi
  | x :: l, 0, 0, _, _, h => absurd rfl h
  | x :: l, 0, j + 1, _, hj, _ => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, m2]
    exact (min_le_min le_rfl (le_m1_of_mem (List.getElem_mem _))).trans (le_max_left _ _)
  | x :: l, i + 1, 0, hi, _, _ => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, m2]
    rw [min_comm]
    exact (min_le_min le_rfl (le_m1_of_mem (List.getElem_mem _))).trans (le_max_left _ _)
  | x :: l, i + 1, j + 1, hi, hj, h => by
    simp only [List.getElem_cons_succ, m2]
    exact (le_m2 (by simpa using hi) (by simpa using hj) (by omega)).trans (le_max_right _ _)

theorem m2_spec : ∀ l : List Ordinal.{0}, m2 l = 0 ∨
    ∃ i j, ∃ (hi : i < l.length) (hj : j < l.length), i ≠ j ∧ m2 l = min l[i] l[j]
  | [] => Or.inl rfl
  | x :: l => by
    rcases le_total (m2 l) (min x (m1 l)) with h | h
    · rcases m1_spec l with h0 | ⟨k, hk, he⟩
      · refine Or.inl ?_
        rw [m2, max_eq_left h, h0, min_eq_right zero_le]
      · refine Or.inr ⟨0, k + 1, by simp, by simpa using hk, by omega, ?_⟩
        rw [m2, max_eq_left h, he]; rfl
    · rcases m2_spec l with h0 | ⟨i, j, hi, hj, hij, he⟩
      · exact Or.inl (by rw [m2, max_eq_right h, h0])
      · refine Or.inr ⟨i + 1, j + 1, by simpa using hi, by simpa using hj, by omega, ?_⟩
        rw [m2, max_eq_right h, he]; rfl

/-- Injective domination of entries raises the largest and second largest entries. -/
theorem m12_mono_inj {A B : Type} (p : A → Ordinal.{0}) (q : B → Ordinal.{0}) (ss : List A)
    (ts : List B) (f : Fin ss.length → Fin ts.length) (hf : Function.Injective f)
    (h : ∀ i, p (ss.get i) ≤ q (ts.get (f i))) :
    m1 (ss.map p) ≤ m1 (ts.map q) ∧ m2 (ss.map p) ≤ m2 (ts.map q) := by
  constructor
  · rcases m1_spec (ss.map p) with h0 | ⟨i, hi, he⟩
    · rw [h0]; exact zero_le
    · have hi' : i < ss.length := by simpa using hi
      rw [he, List.getElem_map]
      refine (h ⟨i, hi'⟩).trans (le_m1_of_mem ?_)
      exact List.mem_map_of_mem (List.get_mem _ _)
  · rcases m2_spec (ss.map p) with h0 | ⟨i, j, hi, hj, hij, he⟩
    · rw [h0]; exact zero_le
    · have hi' : i < ss.length := by simpa using hi
      have hj' : j < ss.length := by simpa using hj
      have hne : f ⟨i, hi'⟩ ≠ f ⟨j, hj'⟩ := fun e => hij (by simpa using hf e)
      rw [he, List.getElem_map, List.getElem_map]
      refine (min_le_min (h ⟨i, hi'⟩) (h ⟨j, hj'⟩)).trans ?_
      have := le_m2 (l := ts.map q) (i := (f ⟨i, hi'⟩).1) (j := (f ⟨j, hj'⟩).1)
        (by simp) (by simp) (fun e => hne (Fin.ext e))
      simpa using this

theorem m1_pair {x y : Ordinal.{0}} (h : x ≤ y) : m1 [x, y] = y := by
  simp [m1, h]

theorem m2_pair {x y : Ordinal.{0}} (h : x ≤ y) : m2 [x, y] = x := by
  simp [m2, m1, h]

/-! ## The valuation -/

variable {L : Type} [DecidableEq L] (o : L)

mutual
  /-- The valuation: natural `ω`-sums at ordinary labels, `φ(m₂, m₁)` at the label `o`. -/
  def vo : T L → Ordinal.{0}
    | .node a ts => if a = o then veblen (m2 (voL ts)) (m1 (voL ts)) else S (voL ts)
  def voL : List (T L) → List Ordinal.{0}
    | [] => []
    | t :: ts => vo t :: voL ts
end

theorem voL_eq_map (ts : List (T L)) : voL o ts = ts.map (vo o) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [voL, ih]

theorem vo_node (a : L) (ts : List (T L)) :
    vo o (T.node a ts) = if a = o then veblen (m2 (ts.map (vo o))) (m1 (ts.map (vo o)))
      else S (ts.map (vo o)) := by
  rw [vo, voL_eq_map]

theorem vo_sum {a : L} (ha : a ≠ o) (ts : List (T L)) : vo o (T.node a ts) = S (ts.map (vo o)) := by
  simp [vo_node, ha]

theorem vo_phi (ts : List (T L)) :
    vo o (T.node o ts) = veblen (m2 (ts.map (vo o))) (m1 (ts.map (vo o))) := by
  simp [vo_node]

/-- Every child lies below its parent. -/
theorem vo_child_le (a : L) {t : T L} {ts : List (T L)} (ht : t ∈ ts) :
    vo o t ≤ vo o (T.node a ts) := by
  rw [vo_node]
  split_ifs
  · exact (le_m1_of_mem (List.mem_map_of_mem ht)).trans (right_le_veblen _ _)
  · exact (right_le_opow _ one_lt_omega0).trans (le_S (List.mem_map_of_mem ht))

/-- **Monotonicity.** Embeddable labelled trees have non-decreasing values. -/
theorem vo_mono {s t : T L} (e : T.Emb s t) : vo o s ≤ vo o t := by
  induction e with
  | @sub s b ts t hm _ ih => exact ih.trans (vo_child_le o b hm)
  | root a ss ts f hf _ ih =>
    rw [vo_node, vo_node]
    split_ifs
    · obtain ⟨h1, h2⟩ := m12_mono_inj (vo o) (vo o) ss ts f hf ih
      exact (veblen_left_monotone _ h2).trans (veblen_le_veblen_iff_right.2 h1)
    · obtain ⟨R, hR⟩ := exists_perm_ofFn ts f hf
      rw [S_congr (hR.map (vo o)), List.map_append]
      apply S_le_of_dom
      rw [List.map_ofFn]
      have hss : ss.map (vo o) = List.ofFn (fun i => vo o (ss.get i)) := by
        conv_lhs => rw [← List.ofFn_get ss]
        rw [List.map_ofFn]; rfl
      rw [hss]
      exact List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => by
        simpa using ih ⟨i, by simpa using h1⟩⟩

theorem not_emb_of_vo_lt {s t : T L} (h : vo o t < vo o s) : ¬ T.Emb s t :=
  fun e => absurd (vo_mono o e) (not_le.2 h)

/-- On trees avoiding the label `o`, `vo` is the canonical ordinal `ov`. -/
theorem vo_map_eq_ov {L₀ : Type} (g : L₀ → L) (hg : ∀ a, g a ≠ o) :
    ∀ t : T L₀, vo o (t.map g) = ov t
  | .node a ts => by
    rw [T.map, vo_sum o (hg a), ov_node, T.mapL_eq, List.map_map]
    congr 1
    exact List.map_congr_left (fun t _ => vo_map_eq_ov g hg t)

/-- Relabelling that matches the Veblen labels preserves values. -/
theorem vo_map_label {L' : Type} [DecidableEq L'] (o' : L') (g : L → L')
    (hg : ∀ a, g a = o' ↔ a = o) : ∀ t : T L, vo o' (t.map g) = vo o t
  | .node a ts => by
    have hts : ts.map (fun t => vo o' (t.map g)) = ts.map (vo o) :=
      List.map_congr_left (fun t _ => vo_map_label o' g hg t)
    rw [T.map, vo_node, vo_node, T.mapL_eq, List.map_map]
    simp only [Function.comp_def, hts, hg a]

omit [DecidableEq L] in
/-- A label outside the range of a relabelling does not occur. -/
theorem cnt_map_avoid {L' : Type} [DecidableEq L'] (g : L → L') (ℓ : L') (hℓ : ∀ x, g x ≠ ℓ) :
    ∀ t : T L, cnt ℓ (T.map g t) = 0 := by
  intro t
  induction t using T.rec (motive_2 := fun ts => cntL ℓ (T.mapL g ts) = 0) with
  | node a ts ih => rw [T.map, cnt, ih]; simp [hℓ a]
  | nil => rfl
  | cons t ts ih1 ih2 => rw [T.mapL, cntL, ih1, ih2]

end

end TreeLean
