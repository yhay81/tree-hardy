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

end
end TreeLean.FDW
