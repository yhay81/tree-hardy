import TreeLean.C.FiniteCuts

namespace TreeLean.GapOne.Layers
open C C.OneLabel OrdinaryDiagonal Ordinal

private abbrev unit := T.leaf (0 : ℕ)
private abbrev letters := Nm.prodL []
private abbrev words := wordN letters
private abbrev tags (n : ℕ) := Nm.sumL (List.replicate n letters)

private theorem unitWord_cases {u : C.U} (hu : mem words u) :
    ∃ n, u = NatRes.unitW n := by
  obtain ⟨w,rfl,hw⟩ := word_cases letters hu
  refine ⟨w.length,congrArg chain ?_⟩
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl,?_⟩
  intro x hx
  obtain ⟨d,ds⟩ := x
  obtain ⟨rfl,h⟩ := hw _ hx
  cases ds with
  | nil => rfl
  | cons => exact h.elim

private theorem word_mono {m n : ℕ} (h : m ≤ n) : le words (NatRes.unitW m) (NatRes.unitW n) := by
  apply word_le
  induction m generalizing n with
  | zero => exact .nil _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.replicate_succ]
      exact .keep (by trivial) (ih (by omega))

private theorem tags_finite (n : ℕ) : o (tags n) < ω := by
  rw [o_sumL,← opow_one ω]
  apply naddL_lt_opow
  intro a ha
  rw [oL_eq,List.mem_map] at ha
  obtain ⟨b,hb,rfl⟩ := ha
  rw [List.eq_of_mem_replicate hb,o_prodL]
  simpa [oL,naddL] using (one_lt_omega0 : (1 : Ordinal.{0}) < ω)

private theorem tags_rank (n : ℕ) : FiniteLeaf.rank (tags n) = n := by
  induction n with
  | zero => simp [tags,FiniteLeaf.rank_sum,FiniteLeaf.ranks,naddL]
  | succ n ih =>
    simp only [tags,FiniteLeaf.rank_sum] at ih ⊢
    rw [List.replicate_succ,FiniteLeaf.ranks,naddL,ih]
    have h1 : FiniteLeaf.rank letters = 1 := by simp [letters,FiniteLeaf.rank_prod,FiniteLeaf.ranks,naddL]
    rw [h1,nadd_comm,nadd_one,Nat.cast_succ]

private theorem words_large : ω ≤ o words := by
  rw [o_wordN]
  apply omega_le_of_eps
  apply oT_fix (.inr ⟨1,?_,one_ne_zero⟩)
  simp [letters,o_prodL,oL,naddL]

private def tagOf (u : C.U) := T.node ((u.size-2)/2) [unit]

private theorem tag_word (n : ℕ) : tagOf (NatRes.unitW n) = T.node n [unit] := by
  simp [tagOf,NatRes.size_unitW]

private theorem tag_weight (n : ℕ) : nameSize (tags n) = n+1 := by
  have h : namesSize (List.replicate n letters) = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,namesSize,nameSize,letters] at *; omega
  simp [tags,nameSize,h]

private theorem word_residual (n : ℕ) : C.Good words (NatRes.unitW n) (tags n) tagOf := by
  refine ⟨(tags_finite n).trans_le words_large,?_,?_⟩
  · intro u hu ha
    obtain ⟨m,rfl⟩ := unitWord_cases hu
    have h : m < n := lt_of_not_ge fun hn => ha (word_mono hn)
    rw [tag_word,mem_sumL,memL_iff]
    exact ⟨by simpa using h,by simp [letters,unit,mem,memP]⟩
  · intro u v hu _ hv _ h
    obtain ⟨m,rfl⟩ := unitWord_cases hu
    obtain ⟨j,rfl⟩ := unitWord_cases hv
    rw [tag_word,tag_word,le_sumL] at h
    exact word_mono h.1.le

/-- After prohibiting a unary word, every remaining length has a distinct
finite tag. The rank used on the first step can thus be omega. -/
theorem word_residual_finite {x k : ℕ} (hx : 1 ≤ x) (hk : x ≤ k) (u : C.U)
    (hu : mem words u) (hw : u.size ≤ k) :
    ∃ E g, (C.Good words u E g ∧ FiniteLeaf.rank E < ω) ∧ SmallImage g ∧ nameSize E ≤ stepBudget x k := by
  obtain ⟨n,rfl⟩ := unitWord_cases hu
  refine ⟨_,_,⟨word_residual n,by rw [tags_rank]; exact natCast_lt_omega0 _⟩,?_,?_⟩
  · intro t; have := T.size_pos t; change 2+2 ≤ _; omega
  · rw [tag_weight]
    rw [NatRes.size_unitW] at hw
    cases k with
    | zero => omega
    | succ k =>
      rw [stepBudget]; have := Nat.le_self_pow (n := 3) (by decide) (x+k+4); nlinarith

private abbrev natLabel (cs : List Tree) := NatRes.unitW (T.sizeL cs)

private theorem nat_ready (a : Fin 2) : ∀ t : Tree, t.size ≤ 12 → SmallReady a words natLabel t
  | .node d cs, hs => by
    by_cases hd : d = a
    · subst d
      refine .cut _ ⟨_,_,word_residual _,?_,?_,?_⟩
      · intro u; have := T.size_pos u; change 2+2 ≤ _; omega
      · rw [tags_rank]; exact_mod_cast le_max_right 2 (T.sizeL cs)
      · rw [tag_weight]; simp only [T.size] at hs; omega
    · exact .branch _ _ hd fun c hc => nat_ready a c (by
        have := (forest_size cs).2 c hc; simp only [T.size] at hs; omega)
termination_by t _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hc; simp_wf; omega

/-- A class in which cut subtrees embed in order of size costs at most one inner iteration. -/
theorem tail_of_linear_cuts (d : ℕ) (hd : 3 ≤ d) (a : Fin 2) (P : Tree → Prop)
    (down : ∀ {d cs c}, P (.node d cs) → c ∈ cs → P c)
    (linear : ∀ {cs ds}, P (.node a cs) → P (.node a ds) → T.sizeL cs ≤ T.sizeL ds →
      T.Emb (.node a cs) (.node a ds)) {k : ℕ} {t : Tree} {ys : List Tree}
    (hk : k+1 ≤ 12) (room : CutRoom a d t) (hb : BadWL k (t::ys)) (valid : ∀ v ∈ t::ys, P v) :
    ys.length+12 < (fghS canFS (leafIndex d))^[2] 6 := by
  have hA : FiniteLeaf.rank words < levelBase 1 d := by
    rw [FiniteLeaf.rank_word,FiniteLeaf.treeRank_zero]
    apply zero_tree_below
    simp [letters,FiniteLeaf.rank_prod,FiniteLeaf.ranks,naddL,one_lt_of_fix (levelBase_eps 0 d)]
  apply tail_of_finite_cuts d hd hA (by decide) (fun cs => NatRes.mem_unitW (T.sizeL cs))
    (paint_size a _ (fun cs => by simp [natLabel,NatRes.size_unitW,T.size]; omega)) hk hb room
    (nat_ready a t ((hb.size_le 0 (by simp)).trans (by omega)))
  intro v hv w hw h
  exact paint_reflect_of a natLabel words P down
    (fun hs ht h => linear hs ht (NatRes.le_unitW h)) h v w (valid v hv) (valid w hw) rfl rfl

end TreeLean.GapOne.Layers
