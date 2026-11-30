import TreeLean.C.LayerLength
import TreeLean.C.LayerShapes
import TreeLean.C.SixthChain

/-! # The least threshold for canonical shift six

With two colours after the first singleton, one more prohibition suffices to
start the ordinal descent below the iteration index. The binary fork needs
one additional prohibition because its unary cut labels can still be arbitrary
one-colour trees. -/

namespace TreeLean.GapOne
open C OrdinaryDiagonal Layers

private theorem sum_le_four : fghS canFS fourSum 6 ≤ fghS canFS fourIndex 6 := by
  rw [four_six_value]
  exact canonical_iter_mono (canonical_infl _ fourSum_nf) (by decide : 2 ≤ 6) (by decide : 1 ≤ 6)

/-- Once the two evaluations at the three-label residual index fit, the only
remaining prefix is a same-colour edge, a fork, and a unary cut at its root. -/
theorem treeNumber_three_le_iff_fork_unary {bound : ℕ}
    (hbase : (fghS canFS (leafIndex 3))^[2] 6 ≤ bound) :
    treeNumber 3 ≤ bound ↔ ∀ (a : Fin 2) (z : Layers.Tree) (ys : List Layers.Tree),
      z.size = 3 → BadWL 1 (edge a a :: Layers.fork a :: .node a [z] :: ys) → ys.length+4 ≤ bound := by
  constructor
  · intro h a z ys _ hb
    obtain ⟨ls,hls,hlen⟩ := (C.treege_succ_iff 2 _).2 ⟨_,hb,rfl⟩
    have := (treeNumber_spec 3).2 _ hls
    simp only [List.length_cons] at hlen; omega
  intro hard
  obtain ⟨m,hm,_,_⟩ := C.FiniteLabel.weak_tree_sandwich 1 1
  have he := hm.csSup_eq
  obtain ⟨xs,hb,hlen⟩ := hm.1
  rw [show 3 = 2+1 by rfl,treeNumber_succ,show C.FiniteLabel.maxLength 2 1 = m from he,← hlen]
  cases xs with
  | nil =>
    have h := canonical_infl (leafIndex 3) (leafIndex_nf 3) 6 (by decide)
    have h2 := canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 1 ≤ 2)
    exact (by decide : 1 ≤ 7).trans (h.trans (h2.trans hbase))
  | cons z ys =>
    have hz : z.size ≤ 2 := hb.size_le 0 (by simp)
    rcases second_shapes hz with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,b,hab,rfl⟩
    · let c : Fin 3 := 0
      have hs : SecondBranch 3 ys.length Singleton :=
        ⟨c,T.leaf (c.succAbove a),ys.map (T.map c.succAbove),⟨_,rfl⟩,
          by simpa only [T.leaf,List.map_cons,T.map_node,List.map_nil] using (C.bad_leaf_lift_iff c _).2 hb,by simp⟩
      have hi : (levelIndex 1).repr ≤ (leafIndex 3).repr := by
        rw [levelIndex_repr,leafIndex_repr]; exact lb_le zero_le
      have := (two_singletons_lt_two _ (leafIndex_nf 3) hi hs).le.trans hbase
      simp only [List.length_cons]; omega
    · have := same_chain_le hbase a hb (fun z us hz he => hard a z us hz (he ▸ hb))
      simp only [List.length_cons]; omega
    · have := (mixed_chain_bound hab hb).le.trans hbase
      simp only [List.length_cons]; omega

/-- After the first leaf is removed, a potentially maximizing prefix has
a monochromatic edge, a fork, two unary cuts and the six-vertex chain shape.
The first seven trees starting at that chain all have an internal cut of weight three. -/
def SixthChainBound (N : ℕ) : Prop :=
  ∀ (a b : Fin 2) (z c : Layers.Tree) (ds ys : List Layers.Tree), b ≠ a →
    z.size = 3 → c.size = 4 → T.sizeL ds = 3 →
    let v := T.node b [T.node b [T.node a ds]]
    BadWL 1 (edge a a :: Layers.fork a :: .node a [z] :: .node a [c] :: v :: ys) →
    (∀ i (hi : i < (v::ys).length), i ≤ 6 → HasInternalCut a 3 (v::ys)[i]) →
    ys.length+6 ≤ N

theorem treeNumber_three_le_iff_sixth_chain {N : ℕ} (reach : (fghS canFS (leafIndex 3))^[6] 6 ≤ N) :
    treeNumber 3 ≤ N ↔ SixthChainBound N := by
  have base := three_twice_lt_six.le.trans reach
  rw [treeNumber_three_le_iff_fork_unary base]
  constructor
  · intro h a b z c ds ys _ hz _ _
    dsimp only
    intro hb _
    exact h a z _ hz hb
  intro hard a z ys hz hb
  apply fork_unary_le_of_large_fifth base hb
  intro v vs he hv
  subst ys
  rcases hv with ⟨c,rfl,hc⟩ | ⟨b,c,hd,rfl,hc⟩
  · by_cases ok : ∃ (i : ℕ) (hi : i < vs.length), i ≤ 6 ∧ CutRoom a 3 vs[i]
    · obtain ⟨i,hi,early,cut⟩ := ok
      exact (early_room_after_root_cut hb hi early cut).le.trans reach
    have marked (i) (hi : i < vs.length) (early : i ≤ 6) : HasInternalCut a 3 vs[i] :=
      internal_cut_of_no_room hc hb (List.getElem_mem hi) (fun h => ok ⟨i,hi,early,h⟩)
    have room : 7 ≤ N := (canonical_infl _ (leafIndex_nf 3) 6 (by decide)).trans
      ((canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 1 ≤ 6)).trans reach)
    rcases vs with _ | ⟨w,ws⟩
    · simp; omega
    rcases ws with _ | ⟨u,us⟩
    · simp; omega
    obtain ⟨sz,mz,post,valid⟩ := fifth_context hc hb
    have h6 := marked 0 (by simp) (by decide)
    have h7 := marked 1 (by simp) (by decide)
    rcases sixth_shape (sixth_full_size hb h6 h7) h6 with ⟨b,ds,hab,hw,shape⟩
    rcases shape with rfl | ⟨d,shape⟩
    · exact hard a b z c ds (u::us) hab hz hc hw hb marked
    · have h := (sibling_length (k := 5) hab hw sz mz shape (by decide) post valid).le.trans reach
      simp only [List.length_cons] at h ⊢; omega
  · exact (fifth_with_parent hd hc hb).le.trans reach

/-- The chain branch is bounded by one forest application after the small-class prefix. -/
theorem treeNumber_three_lt_forest_bound : treeNumber 3 < forestBound := by
  have pos := three_six_lt_forest_bound
  have h := (treeNumber_three_le_iff_sixth_chain (Nat.le_sub_one_of_lt pos)).2 (by
    intro a b z c ds ys hab _ hc hw
    dsimp only
    intro hb marked
    cases ys with
    | nil =>
      have h := (canonical_infl _ (leafIndex_nf 3) 6 (by decide)).trans
        (canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 1 ≤ 2))
      simp only [List.length_nil,Nat.zero_add]
      exact Nat.le_sub_one_of_lt (((by decide : 6 < 7).trans_le h).trans three_twice_lt_forest_bound)
    | cons u us =>
      obtain ⟨sz,mz,post,valid⟩ := fifth_context hc hb
      have h := (chain_length_cases hab hw sz mz post (marked 1 (by simp) (by decide)) valid).1
      simp only [List.length_cons]; omega)
  omega

theorem treeNumber_three_lt_forest_ceiling : treeNumber 3 < forestCeiling :=
  treeNumber_three_lt_forest_bound.trans_le forest_bound_le_ceiling

theorem treeNumber_three_lt_sum_ceiling : treeNumber 3 < sumCeiling :=
  treeNumber_three_lt_forest_ceiling.trans_le forest_le_ceiling

theorem treeNumber_three_lt_sum_one : treeNumber 3 < fghS canFS fourSum 6 :=
  treeNumber_three_lt_sum_ceiling.trans_le sumBase_six_le

theorem treeNumber_three_lt_four_one : treeNumber 3 < fghS canFS fourIndex 6 :=
  treeNumber_three_lt_sum_one.trans_le sum_le_four

end TreeLean.GapOne
