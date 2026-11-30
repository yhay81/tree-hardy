import TreeLean.C.ChainCutCases

namespace TreeLean.GapOne.Layers
open C OrdinaryDiagonal

private theorem two_children {b : Fin 2} {x y u v : Tree} {cs : List Tree}
    (hu : u ∈ cs) (hv : v ∈ cs) (hne : u ≠ v) (hx : T.Emb x u) (hy : T.Emb y v) :
    T.Emb (.node b [x,y]) (.node b cs) := by
  obtain ⟨i,hi⟩ := List.get_of_mem hu
  obtain ⟨j,hj⟩ := List.get_of_mem hv
  have hij : i ≠ j := by rintro rfl; exact hne (hi.symm.trans hj)
  refine .root _ _ _ (fun k => if k.val = 0 then i else j) ?_ ?_
  · intro k l he
    fin_cases k <;> fin_cases l <;> simp_all
  · intro k
    fin_cases k <;> simp_all

private theorem leaf_at_positive {a : Fin 2} {j : ℕ} {t : Tree} (d : Fin 2) (hj : 0 < j)
    (h : HasCut a j t) (ok : ¬ T.Emb (edge a a) t) : T.Emb (T.leaf d) t := by
  induction h with
  | here cs hw =>
    by_cases hda : d = a
    · subst d; exact T.emb_leaf_root _ _
    cases cs with
    | nil => simp [T.sizeL] at hw; omega
    | cons u us =>
      obtain ⟨e,es⟩ := u
      have hm : T.node e es ∈ T.node e es :: us := by simp
      have he := T.ne_root (no_below ok hm)
      obtain rfl : e = d := fin2_eq a e d he hda
      exact .sub hm (T.emb_leaf_root _ _)
  | child _ hm _ ih => exact .sub hm (ih (avoids_child ok hm))

/-- In a tree with a marker and a distinct positive terminal weight,
their paths diverge at a vertex of the other colour. Both sibling orders
at that vertex give embeddings of the forbidden sixth tree. -/
theorem sibling_embeds {a b : Fin 2} {z : Tree} {ds : List Tree} (hab : b ≠ a)
    (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z) (good : AfterUnary a z (.node a ds))
    (d : Fin 2) {j : ℕ} (hj : 0 < j) (hne : T.sizeL ds ≠ j)
    {t : Tree} (mark : HasCut a (T.sizeL ds) t) (other : HasCut a j t) (ok : AfterUnary a z t) :
    T.Emb (.node b [.node a ds,T.leaf d]) t ∧ T.Emb (.node b [T.leaf d,.node a ds]) t := by
  induction mark with
  | here cs hw =>
    cases other with
    | here _ h => exact False.elim (hne (hw.symm.trans h))
    | child h _ _ => exact False.elim (h rfl)
  | @child e cs x he hx hm ih =>
    obtain rfl : e = b := fin2_eq a e b he hab
    cases other with
    | here => contradiction
    | @child _ _ y _ hy hyc =>
      by_cases hxy : x = y
      · subst y
        obtain ⟨h1,h2⟩ := ih hyc (after_down ok hx)
        exact ⟨.sub hx h1,.sub hx h2⟩
      · have h1 := cut_embeds sz mz good hm (after_down ok hx)
        have h2 := leaf_at_positive d hj hyc (after_down ok hy).1.1
        exact ⟨two_children hx hy hxy h1 h2,two_children hy hx (Ne.symm hxy) h2 h1⟩

/-- A forbidden two-parent marker forces every nonroot marker to be
an immediate child, in every later tree of the sequence. -/
theorem chain_marker_depth {a b : Fin 2} {z : Tree} {ds : List Tree} (hab : b ≠ a)
    (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z) (good : AfterUnary a z (.node a ds))
    {e : Fin 2} {cs : List Tree} (ok : AfterUnary a z (.node e cs))
    (avoid : ¬ T.Emb (.node b [.node b [.node a ds]]) (.node e cs)) (he : e ≠ a)
    {u : Tree} (hu : u ∈ cs) (mark : HasCut a (T.sizeL ds) u) :
    ∃ kids, u = .node a kids ∧ T.sizeL kids = T.sizeL ds := by
  have heb : e = b := fin2_eq a e b he hab
  subst e
  cases mark with
  | here cs hw => exact ⟨cs,rfl,hw⟩
  | @child f fs y hf hy hm =>
    obtain rfl : f = b := fin2_eq a f b hf hab
    exact False.elim (avoid (unary hu (unary hy (cut_embeds sz mz good hm (after_down (after_down ok hu) hy)))))

end TreeLean.GapOne.Layers
