import TreeLean.Proof.CanonFS

/-!
# M6, stage 1: `TREE` bounds every controlled descent from below

A controlled descent (`Spec/FinVeblenNF.lean`) is a strictly decreasing list of normal forms
whose `i`-th member has norm `≤ x + i`. Its codes have strictly decreasing values
(`wv_strictMono_NF`) and sizes `≤ x + i + 1`, so after `x` single vertices with fresh labels they
form a bad sequence for `TREE(x + K + 2)` (`K` bounds the levels):

  `TREE(x + K + 2) ≥` the length of any controlled descent below `f_{K+1}(0)`.

The yardstick involves no fundamental sequences at all.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-- A family of `K + 2`-labelled trees with sizes `≤ N + j + 1` and strictly decreasing values
gives a bad sequence of length `N + m`. -/
theorem TREE_of_family {K N m : ℕ} (F : ℕ → T (Fin (K + 2)))
    (hs : ∀ j < m, (F j).size ≤ N + j + 1)
    (hlt : ∀ i j, i < j → j < m → voK K (F j) < voK K (F i)) :
    ∃ seq : List (T (Fin (N + K + 2))), Bad seq ∧ seq.length = N + m := by
  let pre : List (T (Fin (N + K + 2))) := List.ofFn fun i : Fin N => .node ⟨i + K + 2, by omega⟩ []
  let tail : List (T (Fin (N + K + 2))) := List.ofFn fun j : Fin m => (F j).map (liftK K N)
  have hpre : pre.length = N := by simp [pre]
  have htail : tail.length = m := by simp [tail]
  have gpre : ∀ i (hi : i < pre.length), pre[i] = .node ⟨i + K + 2, by omega⟩ [] := by
    intro i hi; simp only [pre, List.getElem_ofFn]
  have gtail : ∀ j (hj : j < tail.length), tail[j] = (F j).map (liftK K N) := by
    intro j hj; simp only [tail, List.getElem_ofFn]
  refine ⟨pre ++ tail, ⟨fun i hi => ?_, fun i j hj hij => ?_⟩, by simp [hpre, htail]⟩
  · rcases lt_or_ge i N with hiN | hiN
    · rw [List.getElem_append_left (by omega), gpre]; simp [T.size, T.sizeL]
    · rw [List.getElem_append_right (by omega), gtail, size_map]
      simp only [List.length_append, hpre, htail] at hi
      have := hs (i - pre.length) (by omega)
      rw [hpre] at this ⊢; omega
  · simp only [List.length_append, hpre, htail] at hj
    rcases lt_or_ge j N with hjN | hjN
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), gpre, gpre]
      intro e
      have := cnt_mono (⟨i + K + 2, by omega⟩ : Fin (N + K + 2)) e
      simp only [cnt, cntL, Fin.mk.injEq, add_zero] at this
      split_ifs at this with h1 h2 <;> omega
    · rcases lt_or_ge i N with hiN | hiN
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega), gpre,
          gtail]
        intro e
        have h1 := cnt_mono (⟨i + K + 2, by omega⟩ : Fin (N + K + 2)) e
        rw [cnt_map_avoid (liftK K N) _ (fun x hx => by
          have := x.2
          rw [Fin.ext_iff] at hx
          simp [liftK] at hx
          omega)] at h1
        simp [cnt, cntL] at h1
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega), gtail,
          gtail]
        apply not_emb_of_voN_lt (hbaseK (N + K))
        change voK (N + K) ((F (j - pre.length)).map (liftK K N)) <
          voK (N + K) ((F (i - pre.length)).map (liftK K N))
        rw [voK_liftK, voK_liftK]
        exact hlt _ _ (by rw [hpre]; omega) (by rw [hpre]; omega)

/-- **Controlled descents are bounded by `TREE`.** Any controlled descent below `f_{K+1}(0)`
with control `x` has length at most the length of some bad sequence for `TREE(x + K + 2)`. -/
theorem TREE_ge_ctrlDesc (K x : ℕ) (l : List VT) (hl : CtrlDesc x l)
    (hK : ∀ u ∈ l, u.repr < levelBase (K + 1) 0) :
    ∃ seq : List (T (Fin (x + K + 2))), Bad seq ∧ l.length ≤ seq.length := by
  obtain ⟨hnf, hdec⟩ := hl
  have hok : ∀ i (h : i < l.length), levOK K l[i] = true := fun i h =>
    levOK_of_repr_lt K _ (hnf i h).1 (hK _ (List.getElem_mem h))
  let F : ℕ → T (Fin (K + 2)) := fun j => if h : j < l.length then E K l[j] else T.node 0 []
  obtain ⟨seq, hbad, hlen⟩ := TREE_of_family (N := x) (m := l.length) F
    (fun j hj => by
      simp only [F, dif_pos hj]
      have := size_E_le K l[j]
      have := (hnf j hj).2
      omega)
    (fun i j hij hj => by
      simp only [F, dif_pos hj, dif_pos (hij.trans hj)]
      rw [voK_E K _ (hok j hj), voK_E K _ (hok i (hij.trans hj))]
      exact wv_strictMono_NF (hnf j hj).1 (hnf i (hij.trans hj)).1 (hdec i j hij hj))
  exact ⟨seq, hbad, by omega⟩

end

end TreeLean
