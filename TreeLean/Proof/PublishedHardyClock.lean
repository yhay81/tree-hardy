import TreeLean.Proof.PublishedHardyTranslation

/-! The clock argument of §5.4 for the ordinary (zero-offset) TREE. Both the
budget along a Hardy computation and the output clock are tracked at each step.
The code may be chosen separately at each starting level. -/

namespace TreeLean.FDW
open Ordinal Order OrdinaryDiagonal PublishedHardy
noncomputable section

/-- Nonterminal states, including the starting ordinal when it is nonzero. -/
def states (s : LimitSteps) (a : Ordinal.{0}) : ℕ → List Ordinal.{0} :=
  a.limitRecOn (motive := fun _ => ℕ → List Ordinal.{0}) (fun _ => [])
    (fun b f n => (b+1)::f (n+1))
    (fun b hb ih n => b::ih _ (s.lt b hb n) n)

theorem states_cost (s : LimitSteps) (cost : Ordinal.{0} → ℕ) (U : ℕ → ℕ)
    (cap : Ordinal.{0})
    (succCost : ∀ a, a+1 ≤ cap → ∀ k, cost (a+1) ≤ U k → cost a ≤ U (k+1))
    (limCost : ∀ a, a ≤ cap → IsSuccLimit a → ∀ n k, n ≤ k → cost a ≤ U k →
      cost (s.bracket a n) ≤ U (k+1))
    (a : Ordinal.{0}) (n k : ℕ) (hc : a ≤ cap) (hn : n ≤ k) (ha : cost a ≤ U k) :
    ∀ j (h : j < (states s a n).length), cost (states s a n)[j] ≤ U (k+j) := by
  induction a using Ordinal.limitRecOn generalizing n k with
  | zero => simp [states]
  | add_one a ih =>
    simp only [states,limitRecOn_add_one] at *
    rintro (_ | j) hj
    · simpa using ha
    · simpa only [List.getElem_cons_succ, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1 j] using
        ih (n+1) (k+1) ((lt_add_one a).le.trans hc) (by omega) (succCost a hc k ha) j (Nat.lt_of_succ_lt_succ hj)
  | limit a hl ih =>
    simp only [states,limitRecOn_limit _ _ _ _ hl] at *
    rintro (_ | j) hj
    · simpa using ha
    · simpa only [List.getElem_cons_succ, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1 j] using
        ih _ (s.lt a hl n) n (k+1) ((s.lt a hl n).le.trans hc) (by omega) (limCost a hc hl n k hn ha) j (Nat.lt_of_succ_lt_succ hj)

theorem states_spec (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) :
    hardy s a n ≤ n+(states s a n).length ∧ (states s a n).Pairwise (· > ·) ∧
    ∀ b ∈ states s a n, b ≤ a := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simp [states]
  | add_one a ih =>
    obtain ⟨hh,hp,hb⟩ := ih (n+1)
    simp only [states,limitRecOn_add_one] at *
    rw [hardy_succ]
    refine ⟨by simpa [Nat.add_assoc,Nat.add_comm 1] using hh,
      List.pairwise_cons.2 ⟨fun b h => (hb b h).trans_lt (lt_add_one a),hp⟩,?_⟩
    intro b h; rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · exact (hb b h).trans (lt_add_one a).le
  | limit a hl ih =>
    obtain ⟨hh,hp,hb⟩ := ih _ (s.lt a hl n) n
    simp only [states,limitRecOn_limit _ _ _ _ hl] at *
    rw [hardy_limit s hl]
    refine ⟨hh.trans (Nat.add_le_add_left (Nat.le_succ _) _),
      List.pairwise_cons.2 ⟨fun b h => (hb b h).trans_lt (s.lt a hl n),hp⟩,?_⟩
    intro b h; rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · exact (hb b h).trans (s.lt a hl n).le

theorem mapped_bad {L K : Type} (f : L → K) (g : K → L) (h : ∀ x, g (f x) = x)
    {m : ℕ} {xs : List (T L)} (hx : BadWL m xs) : BadWL m (xs.map (T.map f)) := by
  constructor
  · intro i hi; simpa only [List.getElem_map,size_map] using hx.size_le i (by simpa using hi)
  · intro i j hj hij
    simp only [List.getElem_map]
    exact not_emb_map f g h (hx.no_emb i j (by simpa using hj) hij)

theorem clock_prefix_with_labels {r : ℕ} (n : ℕ) (hr : n < r) {xs : List (T Unit)} (hx : BadWL n xs) :
    TREEge r (n+xs.length) := by
  let lab (i : Fin n) : Fin r := ⟨i.val,by omega⟩
  let clock : Unit → Fin r := fun _ => ⟨n,by omega⟩
  let pre := List.ofFn fun i : Fin n => T.leaf (lab i)
  have hp : BadWL 0 pre := by
    constructor
    · intro i hi; simp [pre,T.size,T.sizeL]
    · intro i j hj hij he
      have h := cnt_mono (lab ⟨i,by simpa [pre] using hij.trans hj⟩) he
      simp only [pre,List.getElem_ofFn,cnt,cntL,add_zero] at h
      have hne : lab ⟨i,by simpa [pre] using hij.trans hj⟩ ≠ lab ⟨j,by simpa [pre] using hj⟩ :=
        fun e => hij.ne (congrArg Fin.val e)
      simp [Ne.symm hne] at h
  have ht : BadWL (0+pre.length) (xs.map (T.map clock)) := by
    simpa only [pre,List.length_ofFn,Nat.zero_add] using mapped_bad clock (fun _ => ()) (by simp) hx
  have hh := append_badWL hp ht (fun u hu v hv he => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hu
    obtain ⟨x,_,rfl⟩ := List.mem_map.1 hv
    have hc := cnt_mono (lab i) he
    rw [cnt_map_avoid clock (lab i) (by intro a h; exact i.isLt.ne' (congrArg Fin.val h)) x] at hc
    simp [cnt,cntL] at hc)
  exact ⟨_,⟨fun i hi => by simpa using hh.size_le i hi,hh.no_emb⟩,by simp [pre]⟩

theorem clock_prefix (n : ℕ) {xs : List (T Unit)} (hx : BadWL n xs) :
    TREEge (n+5) (n+xs.length) :=
  clock_prefix_with_labels n (by omega) hx

/-- A simulation on n+2 state colours with one-colour clocks pays for all its
intermediate states, removes the initial slack, and bounds the final clock. -/
theorem hardy_le_TREE_of_trace_clock (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ)
    (code : Ordinal.{0} → T (Fin (n+2))) (g A : ℕ → ℕ) (hA : Monotone A)
    (room : ∀ k, 4*(g k+k+10) ≤ A k)
    (clock : ∀ m ≥ n, ∃ cs : List (T Unit), BadWL m cs ∧ A (m+1) ≤ cs.length)
    (size : ∀ j (hj : j < (states s a n).length), (code (states s a n)[j]).size ≤ g (n+j))
    (reflect : ∀ u ∈ states s a n, ∀ v ∈ states s a n, v < u → ¬ T.Emb (code u) (code v)) :
    hardy s a n ≤ treeNumber (n+6) := by
  obtain ⟨hv,hp,ha⟩ := states_spec s a n
  let xs := (states s a n).map code
  obtain ⟨ys,hy,hl,_⟩ := clock_blocks g A hA room n clock xs n (A n) le_rfl le_rfl
    (fun j hj => by simpa only [xs,List.getElem_map] using size j (by simpa [xs] using hj))
    (fun i j hj hij => by
      simp only [xs,List.getElem_map]
      exact reflect _ (List.getElem_mem _) _ (List.getElem_mem _) (List.pairwise_iff_getElem.1 hp _ _
        (by simpa [xs] using hij.trans hj) (by simpa [xs] using hj) hij))
  let e : (Fin (n+2) ⊕ Bool) ≃ Fin (n+4) := Fintype.equivFinOfCardEq (by simp)
  have hy' := mapped_bad e e.symm e.symm_apply_apply hy
  obtain ⟨cs,hcs,hcl⟩ := clock n le_rfl
  have he := marker_prefix (k := n+4) (clock_prefix n hcs) hy' (by have h := (hA (show n ≤ n+1 by omega)).trans hcl; omega)
  obtain ⟨zs,hzs,hz⟩ := he
  have hb := (treeNumber_spec (n+6)).2 zs hzs
  simp only [xs,List.length_map] at hl hz
  omega

/-- Interval-wide nonembedding also suffices for the trace clock. -/
theorem hardy_le_TREE_of_clock (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ)
    (code : Ordinal.{0} → T (Fin (n+2))) (g A : ℕ → ℕ) (hA : Monotone A)
    (room : ∀ k, 4*(g k+k+10) ≤ A k)
    (clock : ∀ m ≥ n, ∃ cs : List (T Unit), BadWL m cs ∧ A (m+1) ≤ cs.length)
    (size : ∀ j (hj : j < (states s a n).length), (code (states s a n)[j]).size ≤ g (n+j))
    (reflect : ∀ u ≤ a, ∀ v < u, ¬ T.Emb (code u) (code v)) :
    hardy s a n ≤ treeNumber (n+6) :=
  hardy_le_TREE_of_trace_clock s a n code g A hA room clock size
    (fun u hu v _ hvu => reflect u ((states_spec s a n).2.2 u hu) v hvu)

end
end TreeLean.FDW
