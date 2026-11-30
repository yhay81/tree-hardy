import TreeLean.Ordinal.FinVeblen
import TreeLean.Proof.Reach

/-!
# M4: a monotone valuation of trees with any number of Veblen levels

Each label is either a *sum* label (value: natural `ω`-sum of the children, as `ov`) or carries a
base function `base a` (normal, positive at `0`). At such a vertex the children values, sorted
in decreasing order `x₀ ≥ x₁ ≥ … ≥ x_k`, give the value
`φ_{base a}(x_k, …, x_1, x₀)` (`Phi`, most significant argument first), i.e. the smallest child
is the most significant argument. `voN_mono`: embeddable trees have non-decreasing values.

The only combinatorial input is `rank_mono`: under an injective domination of multisets the
`j`-th largest element does not decrease.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## Ranks under injective domination -/

/-- Number of entries `≥ t`. -/
def cntGe (t : Ordinal.{0}) (l : List Ordinal.{0}) : ℕ := l.countP fun x => decide (t ≤ x)

theorem cntGe_forall₂ {t : Ordinal.{0}} : ∀ {X Y : List Ordinal.{0}},
    List.Forall₂ (· ≤ ·) X Y → cntGe t X ≤ cntGe t Y
  | _, _, .nil => le_rfl
  | x :: X, y :: Y, .cons hxy h => by
    simp only [cntGe, List.countP_cons] at *
    have := cntGe_forall₂ (t := t) h
    unfold cntGe at this
    by_cases hx : t ≤ x
    · simp [hx, hx.trans hxy]; omega
    · by_cases hy : t ≤ y <;> simp [hx, hy] <;> omega

theorem cntGe_append_le (t : Ordinal.{0}) (X R : List Ordinal.{0}) :
    cntGe t X ≤ cntGe t (X ++ R) := by
  simp [cntGe, List.countP_append]

/-- In a decreasing list, `t ≤ s[j]` iff at least `j + 1` entries are `≥ t`. -/
theorem le_get_iff_cntGe : ∀ {s : List Ordinal.{0}}, s.Pairwise (· ≥ ·) → ∀ (t : Ordinal.{0}) (j : ℕ)
    (hj : j < s.length), t ≤ s[j] ↔ j + 1 ≤ cntGe t s
  | [], _, _, _, hj => by simp at hj
  | a :: s, hs, t, j, hj => by
    have hs' := (List.pairwise_cons.1 hs)
    by_cases ha : t ≤ a
    · have hc : cntGe t (a :: s) = cntGe t s + 1 := by simp [cntGe, List.countP_cons, ha]
      rw [hc]
      cases j with
      | zero => simp [ha]
      | succ j =>
        simp only [List.getElem_cons_succ]
        rw [le_get_iff_cntGe hs'.2 t j (by simpa using hj)]; omega
    · have hzero : cntGe t (a :: s) = 0 := by
        simp only [cntGe, List.countP_eq_zero, decide_eq_true_eq]
        intro x hx hle
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha hle
        · exact ha (hle.trans (hs'.1 x hx))
      rw [hzero]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, iff_false]
      intro hle
      cases j with
      | zero => exact ha hle
      | succ j =>
        simp only [List.getElem_cons_succ] at hle
        exact ha (hle.trans (hs'.1 _ (List.getElem_mem _)))

theorem cntGe_le_length (t : Ordinal.{0}) (l : List Ordinal.{0}) : cntGe t l ≤ l.length :=
  List.countP_le_length

/-- **Ranks are monotone under injective domination.** -/
theorem rank_mono {A B : Type} (p : A → Ordinal.{0}) (q : B → Ordinal.{0}) (ss : List A)
    (ts : List B) (f : Fin ss.length → Fin ts.length) (hf : Function.Injective f)
    (h : ∀ i, p (ss.get i) ≤ q (ts.get (f i))) :
    (sortDesc (ss.map p)).length ≤ (sortDesc (ts.map q)).length ∧
    ∀ j (hj : j < (sortDesc (ss.map p)).length) (hj' : j < (sortDesc (ts.map q)).length),
      (sortDesc (ss.map p))[j] ≤ (sortDesc (ts.map q))[j] := by
  have hlen : ss.length ≤ ts.length := by
    simpa using Fintype.card_le_of_injective f hf
  -- counting entries above any threshold
  have hcnt : ∀ t, cntGe t (ss.map p) ≤ cntGe t (ts.map q) := by
    intro t
    obtain ⟨R, hR⟩ := exists_perm_ofFn ts f hf
    have h1 : cntGe t (ts.map q) =
        cntGe t ((List.ofFn fun i => ts.get (f i)).map q ++ R.map q) := by
      unfold cntGe; rw [← List.map_append]; exact (hR.map q).countP_eq _
    have hss : ss.map p = List.ofFn (fun i => p (ss.get i)) := by
      conv_lhs => rw [← List.ofFn_get ss]
      rw [List.map_ofFn]; rfl
    have h2 : List.Forall₂ (· ≤ ·) (ss.map p) ((List.ofFn fun i => ts.get (f i)).map q) := by
      rw [hss, List.map_ofFn]
      exact List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => by simpa using h ⟨i, by simpa using h1⟩⟩
    rw [h1]; exact (cntGe_forall₂ h2).trans (cntGe_append_le _ _ _)
  have pX := sortDesc_perm (ss.map p)
  have pY := sortDesc_perm (ts.map q)
  refine ⟨by rw [pX.length_eq, pY.length_eq]; simpa using hlen, fun j hj hj' => ?_⟩
  set t := (sortDesc (ss.map p))[j]
  have a1 : j + 1 ≤ cntGe t (sortDesc (ss.map p)) :=
    (le_get_iff_cntGe (sortDesc_pairwise _) t j hj).1 le_rfl
  have a2 : cntGe t (sortDesc (ss.map p)) = cntGe t (ss.map p) := pX.countP_eq _
  have a3 : cntGe t (sortDesc (ts.map q)) = cntGe t (ts.map q) := pY.countP_eq _
  exact (le_get_iff_cntGe (sortDesc_pairwise _) t j hj').2 (by have := hcnt t; omega)

/-! ## The value of a Veblen vertex -/

/-- `φ_g(x_k, …, x_1, x₀)` for the children values sorted as `x₀ ≥ x₁ ≥ … ≥ x_k`. -/
def phiVal (g : Ordinal.{0} → Ordinal.{0}) (vals : List Ordinal.{0}) : Ordinal.{0} :=
  Phi g (sortDesc vals).tail.reverse ((sortDesc vals).headD 0)

theorem le_head_sortDesc {x : Ordinal.{0}} {l : List Ordinal.{0}} (hx : x ∈ l) :
    x ≤ (sortDesc l).headD 0 := by
  have hx' : x ∈ sortDesc l := (sortDesc_perm l).symm.subset hx
  have hs := sortDesc_pairwise l
  cases hd : sortDesc l with
  | nil => rw [hd] at hx'; simp at hx'
  | cons a r =>
    rw [hd] at hx' hs
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact le_rfl
    · exact (List.pairwise_cons.1 hs).1 x hx'

theorem le_phiVal {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) {x : Ordinal.{0}}
    {l : List Ordinal.{0}} (hx : x ∈ l) : x ≤ phiVal g l :=
  (le_head_sortDesc hx).trans (le_Phi hg _ _)

/-- Comparing two decreasing lists entrywise. -/
theorem Phi_sorted_mono {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) :
    ∀ (dX dY : List Ordinal.{0}), dX.length ≤ dY.length →
      (∀ j (hj : j < dX.length) (hj' : j < dY.length), dX[j] ≤ dY[j]) →
      Phi g dX.tail.reverse (dX.headD 0) ≤ Phi g dY.tail.reverse (dY.headD 0)
  | [], dY, _, _ => by
    simp only [List.tail_nil, List.reverse_nil, List.headD_nil, Phi]
    calc g 0 ≤ g (dY.headD 0) := hg.1.monotone zero_le
      _ = Phi g (List.replicate dY.tail.reverse.length 0 ++ []) (dY.headD 0) := by
          rw [Phi_replicate_zero]; rfl
      _ ≤ Phi g dY.tail.reverse (dY.headD 0) := by
          apply Phi_mono hg _ le_rfl
          rw [List.append_nil]
          exact List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by simp⟩
  | x :: rX, [], hl, _ => by simp at hl
  | x :: rX, y :: rY, hl, hr => by
    simp only [List.tail_cons, List.headD_cons]
    have hxy : x ≤ y := hr 0 (by simp) (by simp)
    simp only [List.length_cons] at hl
    set n := rY.length - rX.length
    have hpad : Phi g rX.reverse x = Phi g (rX ++ List.replicate n 0).reverse x := by
      rw [List.reverse_append, List.reverse_replicate, Phi_replicate_zero]
    rw [hpad]
    apply Phi_mono hg _ hxy
    rw [List.forall₂_reverse_iff]
    refine List.forall₂_iff_get.2 ⟨by simp; omega, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem]
    by_cases hi : i < rX.length
    · rw [List.getElem_append_left hi]
      have := hr (i + 1) (by simp; omega) (by simp; omega)
      simpa using this
    · rw [List.getElem_append_right (by omega)]
      simp

theorem phiVal_mono_inj {A B : Type} {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g)
    (p : A → Ordinal.{0}) (q : B → Ordinal.{0}) (ss : List A) (ts : List B)
    (f : Fin ss.length → Fin ts.length) (hf : Function.Injective f)
    (h : ∀ i, p (ss.get i) ≤ q (ts.get (f i))) :
    phiVal g (ss.map p) ≤ phiVal g (ts.map q) := by
  obtain ⟨hl, hr⟩ := rank_mono p q ss ts f hf h
  exact Phi_sorted_mono hg _ _ hl hr

/-! ## The valuation -/

variable {L : Type} (isSum : L → Prop) [DecidablePred isSum] (base : L → Ordinal.{0} → Ordinal.{0})

mutual
  /-- The valuation: natural `ω`-sums at sum labels, finitary Veblen values elsewhere. -/
  def voN : T L → Ordinal.{0}
    | .node a ts => if isSum a then S (voNL ts) else phiVal (base a) (voNL ts)
  def voNL : List (T L) → List Ordinal.{0}
    | [] => []
    | t :: ts => voN t :: voNL ts
end

theorem voNL_eq_map (ts : List (T L)) : voNL isSum base ts = ts.map (voN isSum base) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [voNL, ih]

theorem voN_node (a : L) (ts : List (T L)) :
    voN isSum base (T.node a ts) = if isSum a then S (ts.map (voN isSum base))
      else phiVal (base a) (ts.map (voN isSum base)) := by
  rw [voN, voNL_eq_map]

variable {isSum base} (hbase : ∀ a, ¬ isSum a → Nf (base a))
include hbase

theorem voN_child_le (a : L) {t : T L} {ts : List (T L)} (ht : t ∈ ts) :
    voN isSum base t ≤ voN isSum base (T.node a ts) := by
  rw [voN_node]
  split_ifs with ha
  · exact (right_le_opow _ one_lt_omega0).trans (le_S (List.mem_map_of_mem ht))
  · exact le_phiVal (hbase a ha) (List.mem_map_of_mem ht)

/-- **Monotonicity.** Embeddable trees have non-decreasing values, for any number of levels. -/
theorem voN_mono {s t : T L} (e : T.Emb s t) : voN isSum base s ≤ voN isSum base t := by
  induction e with
  | @sub s b ts t hm _ ih => exact ih.trans (voN_child_le hbase b hm)
  | root a ss ts f hf _ ih =>
    rw [voN_node, voN_node]
    split_ifs with ha
    · obtain ⟨R, hR⟩ := exists_perm_ofFn ts f hf
      rw [S_congr (hR.map _), List.map_append]
      apply S_le_of_dom
      rw [List.map_ofFn]
      have hss : ss.map (voN isSum base) = List.ofFn (fun i => voN isSum base (ss.get i)) := by
        conv_lhs => rw [← List.ofFn_get ss]
        rw [List.map_ofFn]; rfl
      rw [hss]
      exact List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => by
        simpa using ih ⟨i, by simpa using h1⟩⟩
    · exact phiVal_mono_inj (hbase a ha) _ _ ss ts f hf ih

theorem not_emb_of_voN_lt {s t : T L} (h : voN isSum base t < voN isSum base s) : ¬ T.Emb s t :=
  fun e => absurd (voN_mono hbase e) (not_le.2 h)

end

end TreeLean
