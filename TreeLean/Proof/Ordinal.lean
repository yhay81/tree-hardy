import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import TreeLean.Spec.Defs

/-!
# The canonical ordinal of a finite tree

For a finite rooted tree `t = node a [c₁, …, cₖ]` put
`o(t) = ω^{o(c₁)} ♯ ⋯ ♯ ω^{o(cₖ)}` (natural sum). We realise the natural sum of
`ω`-powers as the ordinary sum taken in decreasing order of exponents.

Main result: `T.Emb s t → ov s ≤ ov t`. Hence any sequence of trees whose ordinals strictly
decrease is a bad sequence.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## Natural sums of `ω`-powers -/

/-- Sort a list of ordinals in decreasing order. -/
def sortDesc (l : List Ordinal.{0}) : List Ordinal.{0} :=
  l.mergeSort (fun a b => decide (b ≤ a))

/-- `ω`-power sum of a list, in the given order. -/
def sumW (l : List Ordinal.{0}) : Ordinal.{0} := (l.map (fun x => ω ^ x)).sum

/-- The natural sum `ω^{x₁} ♯ ⋯ ♯ ω^{xₖ}`. -/
def S (l : List Ordinal.{0}) : Ordinal.{0} := sumW (sortDesc l)

theorem sortDesc_perm (l : List Ordinal.{0}) : List.Perm (sortDesc l) l := List.mergeSort_perm _ _

theorem sortDesc_pairwise (l : List Ordinal.{0}) : (sortDesc l).Pairwise (· ≥ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Ordinal.{0} => decide (b ≤ a))
    (fun a b c hab hbc => by simp at *; exact le_trans hbc hab)
    (fun a b => by simpa using le_total b a) l
  exact h.imp (fun h => by simpa using h)

theorem sortDesc_eq_of_pairwise {l : List Ordinal.{0}} (h : l.Pairwise (· ≥ ·)) :
    sortDesc l = l :=
  List.Perm.eq_of_pairwise' (sortDesc_pairwise l) h (sortDesc_perm l)

theorem sortDesc_congr {l l' : List Ordinal.{0}} (h : List.Perm l l') : sortDesc l = sortDesc l' :=
  List.Perm.eq_of_pairwise' (sortDesc_pairwise l) (sortDesc_pairwise l')
    ((sortDesc_perm l).trans (h.trans (sortDesc_perm l').symm))

theorem S_congr {l l' : List Ordinal.{0}} (h : List.Perm l l') : S l = S l' := by
  unfold S; rw [sortDesc_congr h]

@[simp] theorem S_nil : S [] = 0 := by
  simp [S, sortDesc, sumW]

theorem sumW_cons (x : Ordinal.{0}) (l : List Ordinal.{0}) : sumW (x :: l) = ω ^ x + sumW l := by
  simp [sumW]

theorem sumW_lt {a : Ordinal.{0}} : ∀ {l : List Ordinal.{0}}, (∀ x ∈ l, x < a) → sumW l < ω ^ a
  | [], _ => by simp [sumW]; exact opow_pos _ omega0_pos
  | x :: l, h => by
    rw [sumW_cons]
    exact isPrincipal_add_omega0_opow a
      ((opow_lt_opow_iff_right one_lt_omega0).2 (h x (by simp)))
      (sumW_lt (fun y hy => h y (by simp [hy])))

theorem le_sumW {x : Ordinal.{0}} : ∀ {l : List Ordinal.{0}}, x ∈ l → ω ^ x ≤ sumW l
  | [], h => by simp at h
  | y :: l, h => by
    rw [sumW_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_add_right le_rfl
    · exact (le_sumW h).trans (le_add_left le_rfl)

theorem S_lt {a : Ordinal.{0}} {l : List Ordinal.{0}} (h : ∀ x ∈ l, x < a) : S l < ω ^ a :=
  sumW_lt (fun x hx => h x ((sortDesc_perm l).subset hx))

theorem le_S {x : Ordinal.{0}} {l : List Ordinal.{0}} (h : x ∈ l) : ω ^ x ≤ S l :=
  le_sumW ((sortDesc_perm l).symm.subset h)

/-- Peeling off a largest exponent. -/
theorem S_eq_of_max {a : Ordinal.{0}} {l : List Ordinal.{0}} (ha : a ∈ l) (hmax : ∀ x ∈ l, x ≤ a) :
    S l = ω ^ a + S (l.erase a) := by
  have hp : List.Perm l (a :: sortDesc (l.erase a)) :=
    (List.perm_cons_erase ha).trans (List.Perm.cons a (sortDesc_perm _).symm)
  have hpw : (a :: sortDesc (l.erase a)).Pairwise (· ≥ ·) := by
    refine List.pairwise_cons.2 ⟨fun x hx => ?_, sortDesc_pairwise _⟩
    exact hmax x (List.erase_subset ((sortDesc_perm _).subset hx))
  unfold S
  rw [sortDesc_congr hp, sortDesc_eq_of_pairwise hpw, sumW_cons]

theorem exists_max : ∀ {l : List Ordinal.{0}}, l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, x ≤ m
  | [], h => absurd rfl h
  | [x], _ => ⟨x, by simp⟩
  | x :: y :: l, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_max (l := y :: l) (by simp)
    rcases le_total x m with h | h
    · exact ⟨m, List.mem_cons_of_mem _ hm, fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact h
        · exact hmax z hz⟩
    · exact ⟨x, by simp, fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact le_rfl
        · exact (hmax z hz).trans h⟩

/-- Dershowitz–Manna step: replacing a nonempty multiset `W` by a multiset `Y` all of whose
elements lie below some element of `W` strictly decreases the natural sum. -/
theorem S_lt_of_dm (Y W : List Ordinal.{0}) (hW : W ≠ []) (hY : ∀ y ∈ Y, ∃ w ∈ W, y < w) :
    ∀ (A : List Ordinal.{0}), S (A ++ Y) < S (A ++ W) := by
  obtain ⟨mW, hmW, hmaxW⟩ := exists_max hW
  have hYlt : ∀ y ∈ Y, y < mW := fun y hy => by
    obtain ⟨w, hw, hyw⟩ := hY y hy
    exact lt_of_lt_of_le hyw (hmaxW w hw)
  intro A
  induction h : A.length generalizing A with
  | zero =>
    have : A = [] := List.eq_nil_of_length_eq_zero h
    subst this
    simp only [List.nil_append]
    exact lt_of_lt_of_le (S_lt hYlt) (le_S hmW)
  | succ n ih =>
    have hA : A ≠ [] := by intro h'; subst h'; simp at h
    obtain ⟨mA, hmA, hmaxA⟩ := exists_max hA
    by_cases hlt : mA < mW
    · refine lt_of_lt_of_le (S_lt (a := mW) ?_) (le_S (List.mem_append_right _ hmW))
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact lt_of_le_of_lt (hmaxA x hx) hlt
      · exact hYlt x hx
    · have hle : mW ≤ mA := le_of_not_gt hlt
      have e1 : S (A ++ Y) = ω ^ mA + S (A.erase mA ++ Y) := by
        rw [S_eq_of_max (List.mem_append_left _ hmA), List.erase_append_left _ hmA]
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hmaxA x hx
        · exact (hYlt x hx).le.trans hle
      have e2 : S (A ++ W) = ω ^ mA + S (A.erase mA ++ W) := by
        rw [S_eq_of_max (List.mem_append_left _ hmA), List.erase_append_left _ hmA]
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hmaxA x hx
        · exact (hmaxW x hx).trans hle
      rw [e1, e2]
      apply (add_lt_add_iff_left _).2
      apply ih
      rw [List.length_erase_of_mem hmA, h]; rfl

theorem S_lt_cons (x : Ordinal.{0}) (l : List Ordinal.{0}) : S l < S (x :: l) := by
  have := S_lt_of_dm [] [x] (by simp) (by simp) l
  simpa [S_congr (List.perm_append_singleton x l)] using this

theorem S_le_append (l r : List Ordinal.{0}) : S l ≤ S (l ++ r) := by
  induction r generalizing l with
  | nil => simp
  | cons x r ih =>
    have h1 : S (l ++ x :: r) = S (x :: (l ++ r)) := S_congr List.perm_middle
    rw [h1]
    exact (ih l).trans (S_lt_cons x _).le

theorem S_cons_le_cons {a b : Ordinal.{0}} (h : a ≤ b) (l : List Ordinal.{0}) :
    S (a :: l) ≤ S (b :: l) := by
  rcases h.lt_or_eq with h | rfl
  · have := S_lt_of_dm [a] [b] (by simp) (by simpa using h) l
    rw [S_congr (List.perm_append_singleton a l).symm, S_congr (List.perm_append_singleton b l).symm]
    exact this.le
  · exact le_rfl

theorem S_le_of_forall₂ : ∀ {X Y : List Ordinal.{0}}, List.Forall₂ (· ≤ ·) X Y →
    ∀ C, S (X ++ C) ≤ S (Y ++ C)
  | _, _, .nil, C => le_rfl
  | x :: X, y :: Y, .cons hxy h, C => by
    calc S (x :: X ++ C) ≤ S (y :: X ++ C) := S_cons_le_cons hxy _
      _ = S (X ++ y :: C) := S_congr List.perm_middle.symm
      _ ≤ S (Y ++ y :: C) := S_le_of_forall₂ h _
      _ = S (y :: Y ++ C) := S_congr List.perm_middle

/-- Domination: if the entries of `X` are bounded pointwise by distinct entries of `Y`, then
`S X ≤ S Y`. -/
theorem S_le_of_dom {X Y R : List Ordinal.{0}} (h : List.Forall₂ (· ≤ ·) X Y) :
    S X ≤ S (Y ++ R) := by
  have := S_le_of_forall₂ h R
  exact (S_le_append X R).trans this

/-! ## The ordinal of a tree -/

variable {L : Type}

mutual
  /-- The canonical ordinal of a tree (labels are ignored). -/
  def ov : T L → Ordinal.{0}
    | .node _ ts => S (ovL ts)
  def ovL : List (T L) → List Ordinal.{0}
    | [] => []
    | t :: ts => ov t :: ovL ts
end

theorem ovL_eq_map (ts : List (T L)) : ovL ts = ts.map ov := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ovL, ih]

theorem ov_node (a : L) (ts : List (T L)) : ov (T.node a ts) = S (ts.map ov) := by
  rw [ov, ovL_eq_map]

/-- An injection `f : Fin m → Fin n` picks a sub-multiset of a list of length `n`. -/
theorem exists_perm_ofFn {α : Type} {m : Nat} (l : List α) (f : Fin m → Fin l.length)
    (hf : Function.Injective f) : ∃ R, List.Perm l (List.ofFn (fun i => l.get (f i)) ++ R) := by
  have hsub : List.Subperm (List.ofFn f) (List.finRange l.length) :=
    (List.nodup_ofFn.2 hf).subperm (fun x _ => List.mem_finRange x)
  obtain ⟨l1, hl1, hsl⟩ := hsub
  obtain ⟨R0, hR0⟩ := hsl.exists_perm_append
  have hR : List.Perm (List.finRange l.length) (List.ofFn f ++ R0) :=
    hR0.trans (hl1.append_right R0)
  refine ⟨R0.map l.get, ?_⟩
  have e1 : (List.finRange l.length).map l.get = l := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have := hR.map l.get
  rw [e1, List.map_append, List.map_ofFn] at this
  exact this

/-- **Monotonicity.** Embeddable trees have non-decreasing canonical ordinals. -/
theorem ov_mono {s t : T L} (e : T.Emb s t) : ov s ≤ ov t := by
  induction e with
  | @sub s b ts t hm _ ih =>
    rw [ov_node]
    have h1 : ov t ≤ ω ^ ov t := right_le_opow _ one_lt_omega0
    have h2 : ω ^ ov t ≤ S (ts.map ov) := le_S (List.mem_map_of_mem hm)
    exact ih.trans (h1.trans h2)
  | root a ss ts f hf _ ih =>
    rw [ov_node, ov_node]
    obtain ⟨R, hR⟩ := exists_perm_ofFn ts f hf
    rw [S_congr (hR.map ov), List.map_append]
    apply S_le_of_dom
    rw [List.map_ofFn]
    have hss : ss.map ov = List.ofFn (fun i => ov (ss.get i)) := by
      conv_lhs => rw [← List.ofFn_get ss]
      rw [List.map_ofFn]; rfl
    rw [hss]
    exact List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => by simpa using ih ⟨i, by simpa using h1⟩⟩

end

end TreeLean
