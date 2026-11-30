import TreeLean.C.LayerResidual
import TreeLean.C.CutWord

namespace TreeLean.GapOne.Layers
open C C.OneLabel Ordinal OrdinaryDiagonal

private theorem word_below {F : Nm} (h : o F < theta) : o (wordN F) < theta := by
  rw [o_wordN]
  have hε := levelBase_eps 0 0
  have hall : ∀ a ∈ [1,o F], a < theta := by simpa using And.intro (one_lt_of_fix hε) h
  apply Phi_lt_of_fp _ (nf_levelBase 0) (lift_fix_of_lt (by decide : 0 < 1) 0 _)
  · exact fun _ hx => hall _ (List.mem_of_mem_drop (List.mem_reverse.1 hx))
  · exact succ_lt_fix hε (naddL_lt_fix hε hall)

private theorem theta_lt_word : theta < o (wordN pureName) := by
  have hp : theta < o pureName := by
    rw [o_tree_range 1]; exact lb_lt zero_lt_one
  rw [o_wordN]; exact hp.trans (lt_oT (by simp))

private theorem same_cut_empty (a : Fin 2) : CutOK a a [] := by
  refine ⟨.sumL [],id,?_,small_id,(nf_levelBase 1).2,by decide⟩
  simpa [labelName,label] using word_empty_good pureName (zero_le.trans_lt theta_lt_word)

private theorem same_cut_one (a : Fin 2) {x : Tree} (hs : x.size ≤ 3) : CutOK a a [x] := by
  obtain ⟨e,h,he⟩ := FiniteLabel.residual_good_small (erase x)
  obtain ⟨_,_,_,_,_,hw,_,_,_,hlt,hθ⟩ := FiniteLabel.first_residual (by decide : 0 < 1) (erase x)
  have hF := word_below (hlt.trans hθ)
  obtain ⟨f,hg,hsmall⟩ := word_singleton_good h he (hF.trans theta_lt_word)
  refine ⟨_,f,by simpa [labelName,label,pureName] using hg,hsmall,hF,?_⟩
  have hx : (erase x).size ≤ 3 := by simpa [erase,size_map] using hs
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hx
  simp only [wordN,nameSize,namesSize,Finset.card_empty] at *; omega

theorem mixed_ready {a b : Fin 2} (hab : a ≠ b) : ∀ t : Tree, t.size ≤ 4 → Ready a b t
  | .node d cs, hs => by
    by_cases hd : d = a
    · subst d; exact .cut _ (mixed_cut hab hs)
    · apply CutReady.branch _ _ hd
      intro c hc
      exact mixed_ready hab c (by have := (forest_size cs).2 c hc; simp only [T.size] at hs; omega)
termination_by t _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hc; simp_wf; omega

def fork (a : Fin 2) : Tree := .node a [T.leaf a.rev,T.leaf a.rev]

theorem other_leaf {a : Fin 2} {t : Tree} (h : t.size ≤ 1) (hne : ¬ T.Emb (T.leaf a) t) :
    t = T.leaf a.rev := by
  obtain ⟨d,ds⟩ := t
  obtain rfl := T.eq_nil_of_size_le_one h
  obtain rfl : d = a.rev := (show ∀ a d : Fin 2, d ≠ a → d = a.rev by decide) a d (T.ne_root hne)
  rfl

theorem same_ready (a : Fin 2) : ∀ t : Tree, t.size ≤ 3 → ¬ T.Emb (edge a a) t →
    t ≠ fork a → Ready a a t
  | .node d cs, hs, ha, hne => by
    by_cases hd : d = a
    · subst d
      apply CutReady.cut
      rcases cs with _ | ⟨x,cs⟩
      · exact same_cut_empty a
      rcases cs with _ | ⟨y,rest⟩
      · exact same_cut_one a (by simp only [T.size,T.sizeL] at hs; omega)
      have hx := T.size_pos x
      have hy := T.size_pos y
      simp only [T.size,T.sizeL] at hs
      have hrest : rest = [] := by
        have := (forest_size rest).1
        apply List.length_eq_zero_iff.mp; omega
      subst rest
      have avoid (z) (hz : z ∈ [x,y]) : ¬ T.Emb (T.leaf a) z := fun he => ha (edge_root.2 ⟨z,hz,he⟩)
      have h1 := other_leaf (by omega : x.size ≤ 1) (avoid x (by simp))
      have h2 := other_leaf (by omega : y.size ≤ 1) (avoid y (by simp))
      exact (hne (by simp [fork,h1,h2])).elim
    · apply CutReady.branch _ _ hd
      intro c hc
      have hsz : c.size ≤ 2 := by have := (forest_size cs).2 c hc; simp only [T.size] at hs; omega
      exact same_ready a c (by omega) (fun he => ha (.sub hc he)) (by
        rintro rfl; simp [fork,T.size,T.sizeL,T.leaf] at hsz)
termination_by t _ _ _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hc; simp_wf; omega

def ForkFree (a : Fin 2) (t : Tree) := ¬ T.Emb (edge a a) t ∧ ¬ T.Emb (fork a) t

theorem fork_arity {a : Fin 2} {cs : List Tree} (h : ForkFree a (.node a cs)) : cs.length ≤ 1 := by
  rcases cs with _ | ⟨x,cs⟩
  · decide
  rcases cs with _ | ⟨y,cs⟩
  · simp
  exfalso
  apply h.2
  have leafAt {t} (ht : t ∈ x :: y :: cs) : T.Emb (T.leaf a.rev) t := by
    obtain ⟨d,ds⟩ := t
    obtain rfl : d = a.rev := (show ∀ a d : Fin 2, d ≠ a → d = a.rev by decide) a d
      (T.ne_root (fun he => h.1 (edge_root.2 ⟨_,ht,he⟩)))
    exact T.emb_leaf_root _ _
  refine .root _ _ _ (fun i => ⟨i.val,by have := i.isLt; simp at *; omega⟩)
    (fun i j he => Fin.ext (congrArg (fun k : Fin (x :: y :: cs).length => k.val) he)) ?_
  intro i
  fin_cases i <;> apply leafAt <;> simp

/-- Once the binary fork has occurred, every cut has zero or one child. A unary
wrapper in the erased tree reflects the comparison of its unique children. -/
theorem fork_reflect (a : Fin 2) {s t : Tree} (hs : ForkFree a s) (ht : ForkFree a t)
    (h : le (outer (labelName a a.rev)) (code a a.rev s) (code a a.rev t)) : T.Emb s t := by
  apply code_reflect_of a a.rev (ForkFree a) (fun ht hc =>
    ⟨fun he => ht.1 (.sub hc he),fun he => ht.2 (.sub hc he)⟩) _ h s t hs ht rfl rfl
  intro cs ds hx hy hle
  have hab := (show ∀ a : Fin 2, a ≠ a.rev by decide) a
  simp only [labelName,label,if_neg hab] at hle
  have he := emb_of_leT_enc hle _ _ rfl rfl
  have lx := fork_arity hx
  have ly := fork_arity hy
  rcases cs with _ | ⟨x,cs⟩
  · exact T.emb_leaf_root _ _
  obtain rfl : cs = [] := by simpa using lx
  rcases ds with _ | ⟨y,ds⟩
  · simp [erase,T.map_node] at he
    cases he with
    | sub hm _ => simp at hm
    | root _ _ _ f _ _ => exact (f 0).elim0
  obtain rfl : ds = [] := by simpa using ly
  have hc := wrap_reflect (0 : Fin 1) (s := erase x) (t := erase y) (by simpa [wrap,erase,T.map_node] using he)
  have hh := emb_map (fun _ : Fin 1 => a.rev) hc
  rw [restore a x (fun he => hx.1 (edge_root.2 ⟨_,by simp,he⟩)),
      restore a y (fun he => hy.1 (edge_root.2 ⟨_,by simp,he⟩))] at hh
  exact .root _ _ _ id Function.injective_id fun i => by obtain rfl : i = 0 := Fin.eq_zero i; exact hh

end TreeLean.GapOne.Layers
