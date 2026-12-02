import TreeLean.Proof.Levels
import TreeLean.Proof.Invariants

/-!
# The two long bad sequences

* `weakTree12_gt_graham`: a bad sequence for `tree(12)` longer than Graham's number.
* `TREE3_gt_graham`: a bad sequence for `TREE(3)` longer than Graham's number.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## The weak tree function -/

theorem pure_desc : ∃ n, graham < n ∧ Desc 12 (T.node () [D 2, star 1] : U) lf n := by
  obtain ⟨n1, h9, d1⟩ := good_star1 7 (by omega)
  have d1' := d1.ctx [D 2]
  have hs : T.sizeL [D 2] = 5 := by simp [T.sizeL]
  rw [hs] at d1'
  have e1 : ctx [D 2] (T.node () [star 1]) = (T.node () [D 2, star 1] : U) := by simp [ctx]
  have e2 : ctx [D 2] lf = (T.node () [D 2] : U) := by simp [ctx, lf]
  rw [e1, e2] at d1'
  obtain ⟨n2, hg, d2⟩ := good_D2 (12 + n1) (by omega)
  exact ⟨n1 + n2, by have := hg; omega, d1'.trans d2⟩

/-- **`tree(12)` exceeds Graham's number.** -/
theorem weakTree12_gt_graham : ∃ seq : List U, BadW 12 seq ∧ graham < seq.length := by
  obtain ⟨n, hn, hd⟩ := pure_desc
  obtain ⟨F, _, hs, hlt⟩ := hd.pairwise
  refine ⟨List.ofFn (fun i : Fin (n + 1) => F i), ⟨?_, ?_⟩, by simp; omega⟩
  · intro i h
    simp only [List.getElem_ofFn]
    have := hs i (by simp at h; omega); omega
  · intro i j hj hij
    simp only [List.getElem_ofFn]
    exact not_emb_of_ov_lt (hlt i j hij (by simp at hj; omega))

/-! ## `TREE(3)` -/

/-- Relabel everything with `c = 2`. -/
def Pc (x : U) : T (Fin 3) := T.map (fun _ => (2 : Fin 3)) x

/-- Root labelled `b = 1`, everything else `c = 2`. -/
def bRoot : U → T (Fin 3)
  | .node _ cs => .node 1 (cs.map Pc)

def cv : T (Fin 3) := .node 2 []

def P1 (k : Nat) : T (Fin 3) := bRoot (if k = 0 then P3 else star (4 - k))

def P2 (k : Nat) : T (Fin 3) := .node 2 (.node 1 [] :: List.replicate k cv)

/-- The bad sequence: `a`, `b(b)`, four `b`-rooted trees, six trees with a single `b`-leaf,
then the long descent written in label `c`. -/
def Q (F : Nat → U) (i : Nat) : T (Fin 3) :=
  if i = 0 then .node 0 [] else
  if i = 1 then .node 1 [.node 1 []] else
  if i < 6 then P1 (i - 2) else
  if i < 12 then P2 (11 - i) else
  Pc (F (i - 12))

theorem sizeL_mapPc (cs : List U) : T.sizeL (cs.map Pc) = T.sizeL cs := by
  rw [show cs.map Pc = T.mapL (fun _ => (2 : Fin 3)) cs from (T.mapL_eq _ _).symm, sizeL_map]

theorem size_bRoot (x : U) : (bRoot x).size = x.size := by
  cases x with | node _ cs => simp only [bRoot, T.size, sizeL_mapPc]

theorem ov_bRoot (x : U) : ov (bRoot x) = ov x := by
  cases x with | node _ cs =>
  simp only [bRoot, ov_node, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [Pc, ov_map]

theorem ov_Pc (x : U) : ov (Pc x) = ov x := ov_map _ x

theorem size_Pc (x : U) : (Pc x).size = x.size := size_map _ x

theorem ov_star_lt {m m' : Nat} (h : m < m') : ov (star m) < ov (star m') := by
  induction h with
  | refl => rw [ov_star, ov_star, List.replicate_succ]; exact S_lt_cons _ _
  | step _ ih =>
    refine ih.trans ?_
    rw [ov_star, ov_star, List.replicate_succ]; exact S_lt_cons _ _

theorem ov_P2 (k : Nat) : ov (P2 k) = ov (star (k + 1)) := by
  simp [P2, cv, ov_node, ov_star, List.replicate_succ]

theorem cntL_map_zero (ℓ : Fin 3) (hℓ : ℓ ≠ 2) (cs : List U) : cntL ℓ (cs.map Pc) = 0 := by
  rw [cntL_eq, List.map_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
  exact cnt_map_ne _ 2 ℓ (fun _ => rfl) (Ne.symm hℓ) t

theorem cnt_bRoot (ℓ : Fin 3) (hℓ : ℓ ≠ 2) (x : U) :
    cnt ℓ (bRoot x) = if (1 : Fin 3) = ℓ then 1 else 0 := by
  cases x with | node _ cs => rw [bRoot, cnt, cntL_map_zero ℓ hℓ]; rfl

theorem cnt_cvs (ℓ : Fin 3) (hℓ : ℓ ≠ 2) (k : Nat) : cntL ℓ (List.replicate k cv) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, cntL, ih, cv, cnt]
    simp [cntL, Ne.symm hℓ]

theorem cnt_P2 (ℓ : Fin 3) (hℓ : ℓ ≠ 2) (k : Nat) :
    cnt ℓ (P2 k) = if (1 : Fin 3) = ℓ then 1 else 0 := by
  rw [P2, cnt, cntL, cnt_cvs ℓ hℓ, cnt]
  simp [cntL, Ne.symm hℓ]

theorem cnt_Pc (ℓ : Fin 3) (hℓ : ℓ ≠ 2) (x : U) : cnt ℓ (Pc x) = 0 :=
  cnt_map_ne _ 2 ℓ (fun _ => rfl) (Ne.symm hℓ) x

theorem nl_P1 (k : Nat) (hk : k ≤ 3) : nl 1 (P1 k) := by
  unfold P1
  split_ifs with h0
  · simp [P3, bRoot, nl_node]
  · simp [star, bRoot, nl_node, List.replicate_eq_nil_iff]; omega

theorem not_nl_P2 (k : Nat) : ¬ nl 1 (P2 k) := by
  rw [P2, nl_node]
  rintro (⟨h, _⟩ | ⟨t, ht, hn⟩)
  · exact absurd h (by decide)
  · rcases List.mem_cons.1 ht with rfl | ht
    · rw [nl_node] at hn; simp at hn
    · rw [List.eq_of_mem_replicate ht, cv, nl_node] at hn
      rcases hn with ⟨h, _⟩ | ⟨_, h, _⟩
      · exact absurd h (by decide)
      · simp at h

theorem ov_P1_lt {k k' : Nat} (h : k < k') (hk' : k' ≤ 3) : ov (P1 k') < ov (P1 k) := by
  unfold P1
  rw [ite_eq_right (by omega), ov_bRoot, ov_bRoot]
  split_ifs with hk
  · exact ov_star_lt_P3 _
  · exact ov_star_lt (by omega)

/-- **`TREE(3)` exceeds Graham's number.** -/
theorem TREE3_gt_graham : ∃ seq : List (T (Fin 3)), Bad seq ∧ graham < seq.length := by
  obtain ⟨n, hn, hd⟩ := pure_desc
  obtain ⟨F, _, hs, hlt⟩ := hd.pairwise
  have hQ0 : Q F 0 = .node 0 [] := by simp [Q]
  have hQ1 : Q F 1 = .node 1 [.node 1 []] := by simp [Q]
  have hQP1 : ∀ i, 2 ≤ i → i < 6 → Q F i = P1 (i - 2) := fun i h1 h2 => by
    simp [Q]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
  have hQP2 : ∀ i, 6 ≤ i → i < 12 → Q F i = P2 (11 - i) := fun i h1 h2 => by
    simp [Q]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
  have hQPc : ∀ i, 12 ≤ i → Q F i = Pc (F (i - 12)) := fun i h1 => by
    simp [Q]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  -- label counts
  have c0 : ∀ j, 1 ≤ j → j < 13 + n → cnt 0 (Q F j) = 0 := by
    intro j h1 h2
    rcases (show j = 1 ∨ (2 ≤ j ∧ j < 6) ∨ (6 ≤ j ∧ j < 12) ∨ 12 ≤ j by omega) with
      rfl | ⟨a1, a2⟩ | ⟨a1, a2⟩ | a1
    · rw [hQ1]; simp [cnt, cntL]
    · rw [hQP1 j a1 a2, P1, cnt_bRoot 0 (by decide)]; rfl
    · rw [hQP2 j a1 a2, cnt_P2 0 (by decide)]; rfl
    · rw [hQPc j a1, cnt_Pc 0 (by decide)]
  have c1 : ∀ j, 2 ≤ j → j < 12 → cnt 1 (Q F j) = 1 := by
    intro j h1 h2
    rcases (show (2 ≤ j ∧ j < 6) ∨ (6 ≤ j ∧ j < 12) by omega) with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [hQP1 j a1 a2, P1, cnt_bRoot 1 (by decide)]; rfl
    · rw [hQP2 j a1 a2, cnt_P2 1 (by decide)]; rfl
  have c1' : ∀ j, 12 ≤ j → cnt 1 (Q F j) = 0 := fun j h => by
    rw [hQPc j h, cnt_Pc 1 (by decide)]
  refine ⟨List.ofFn (fun i : Fin (13 + n) => Q F i), ⟨?_, ?_⟩, by simp; omega⟩
  · -- sizes
    intro i h
    simp only [List.getElem_ofFn]
    simp only [List.length_ofFn] at h
    rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < 6) ∨ (6 ≤ i ∧ i < 12) ∨ 12 ≤ i by omega) with
      rfl | rfl | ⟨a1, a2⟩ | ⟨a1, a2⟩ | a1
    · rw [hQ0]; simp [T.size, T.sizeL]
    · rw [hQ1]; simp [T.size, T.sizeL]
    · rw [hQP1 i a1 a2, P1, size_bRoot]
      split_ifs <;> simp <;> omega
    · rw [hQP2 i a1 a2, P2]
      simp [T.size, T.sizeL, cv]
      have : T.sizeL (List.replicate (11 - i) (T.node (2 : Fin 3) [])) = 11 - i := by
        have := sizeL_replicate (11 - i) (T.node (2 : Fin 3) [])
        simpa [T.size, T.sizeL] using this
      omega
    · rw [hQPc i a1, size_Pc]
      have := hs (i - 12) (by omega); omega
  · -- no embeddings
    intro i j hj hij he
    simp only [List.getElem_ofFn] at he
    simp only [List.length_ofFn] at hj
    rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < 6) ∨ (6 ≤ i ∧ i < 12) ∨ 12 ≤ i by omega) with
      rfl | rfl | ⟨a1, a2⟩ | ⟨a1, a2⟩ | a1
    · have h1 := cnt_mono 0 he
      rw [hQ0, c0 j (by omega) hj] at h1; simp [cnt, cntL] at h1
    · have h1 := cnt_mono 1 he
      rw [hQ1] at h1
      have h2 : cnt 1 (T.node (1 : Fin 3) [.node 1 []]) = 2 := by simp [cnt, cntL]
      rw [h2] at h1
      rcases (show j < 12 ∨ 12 ≤ j by omega) with hj' | hj'
      · rw [c1 j (by omega) hj'] at h1; omega
      · rw [c1' j hj'] at h1; omega
    · rcases (show j < 6 ∨ (6 ≤ j ∧ j < 12) ∨ 12 ≤ j by omega) with hj' | ⟨b1, b2⟩ | hj'
      · rw [hQP1 i a1 a2, hQP1 j (by omega) hj'] at he
        exact not_emb_of_ov_lt (ov_P1_lt (show i - 2 < j - 2 by omega) (by omega)) he
      · rw [hQP1 i a1 a2, hQP2 j b1 b2] at he
        exact not_nl_P2 _ (nl_mono 1 he (nl_P1 _ (by omega)))
      · have h1 := cnt_mono 1 he
        rw [c1 i a1 (by omega), c1' j hj'] at h1; omega
    · rcases (show j < 12 ∨ 12 ≤ j by omega) with hj' | hj'
      · rw [hQP2 i a1 a2, hQP2 j (by omega) hj'] at he
        apply not_emb_of_ov_lt _ he
        rw [ov_P2, ov_P2]; exact ov_star_lt (by omega)
      · have h1 := cnt_mono 1 he
        rw [c1 i (by omega) a2, c1' j hj'] at h1; omega
    · rw [hQPc i a1, hQPc j (by omega)] at he
      apply not_emb_of_ov_lt _ he
      rw [ov_Pc, ov_Pc]
      exact hlt (i - 12) (j - 12) (by omega) (by omega)

end

end TreeLean
