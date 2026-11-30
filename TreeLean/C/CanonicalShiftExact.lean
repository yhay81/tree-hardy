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

/-- One evaluation suffices exactly when the two remaining fifth-tree shapes
satisfy the same bound. The initial singleton has already used one colour. -/
theorem four_one_iff_large_fifth :
    treeNumber 3 ≤ fghS canFS fourIndex 6 ↔
    ∀ (a : Fin 2) (z v : Layers.Tree) (ys : List Layers.Tree), z.size = 3 → LargeFifth a v →
      BadWL 1 (edge a a :: Layers.fork a :: .node a [z] :: v :: ys) →
      ys.length+5 ≤ fghS canFS fourIndex 6 := by
  rw [treeNumber_three_le_iff_fork_unary three_twice_le_four]
  constructor
  · intro h a z v ys hz _ hb; exact h a z (v :: ys) hz hb
  · intro h a z ys hz hb
    exact fork_unary_le_of_large_fifth three_twice_le_four hb (fun v vs he hv => h a z v vs hz hv (he ▸ hb))

/-- The single remaining fifth tree is itself a cut of weight four. -/
theorem four_one_iff_root_cut :
    treeNumber 3 ≤ fghS canFS fourIndex 6 ↔
    ∀ (a : Fin 2) (z c : Layers.Tree) (ys : List Layers.Tree), z.size = 3 → c.size = 4 →
      BadWL 1 (edge a a :: Layers.fork a :: .node a [z] :: .node a [c] :: ys) →
      ys.length+5 ≤ fghS canFS fourIndex 6 := by
  rw [four_one_iff_large_fifth]
  constructor
  · intro h a z c ys hz hc hb
    exact h a z _ ys hz (.inl ⟨c,rfl,hc⟩) hb
  · intro h a z v ys hz hv hb
    rcases hv with ⟨c,rfl,hc⟩ | ⟨b,c,hab,rfl,hc⟩
    · exact h a z c ys hz hc hb
    · exact (fifth_with_parent hab hc hb).le.trans (three_six_le_forest.trans (forest_le_ceiling.trans (sumBase_six_le.trans sum_le_four)))

/-- An equivalent test at one iteration. Every position from the sixth
through the twelfth in a counterexample must miss the three-label bound. -/
theorem four_one_iff_initial_cuts :
    treeNumber 3 ≤ fghS canFS fourIndex 6 ↔
    ∀ (a : Fin 2) (z c : Layers.Tree) (ys : List Layers.Tree), z.size = 3 → c.size = 4 →
      BadWL 1 (edge a a :: Layers.fork a :: .node a [z] :: .node a [c] :: ys) →
      (∀ i (hi : i < ys.length), i ≤ 6 → HasInternalCut a 3 ys[i]) →
      ys.length+5 ≤ fghS canFS fourIndex 6 := by
  rw [four_one_iff_root_cut]
  constructor
  · intro h a z c ys hz hc hb _; exact h a z c ys hz hc hb
  · intro h a z c ys hz hc hb
    by_cases all : ∀ i (hi : i < ys.length), i ≤ 6 → ¬ CutRoom a 3 ys[i]
    · exact h a z c ys hz hc hb (fun i hi he => internal_cut_of_no_room hc hb (List.getElem_mem hi) (all i hi he))
    · push Not at all
      obtain ⟨i,hi,he,room⟩ := all
      exact (early_room_after_root_cut hb hi he room).le.trans (three_six_le_forest.trans (forest_le_ceiling.trans (sumBase_six_le.trans sum_le_four)))

/-- Only two shapes of the sixth move remain, both using all six vertices. -/
theorem four_one_iff_full_sixth :
    treeNumber 3 ≤ fghS canFS fourIndex 6 ↔
    ∀ (a : Fin 2) (z c v : Layers.Tree) (vs : List Layers.Tree),
      z.size = 3 → c.size = 4 → SixthShape a v →
      BadWL 1 (edge a a :: Layers.fork a :: .node a [z] :: .node a [c] :: v :: vs) →
      (∀ i (hi : i < (v::vs).length), i ≤ 6 → HasInternalCut a 3 (v::vs)[i]) →
      vs.length+6 ≤ fghS canFS fourIndex 6 := by
  rw [four_one_iff_initial_cuts]
  constructor
  · intro h a z c v vs hz hc _ hb hall
    exact h a z c (v::vs) hz hc hb hall
  intro h a z c ys hz hc hb hall
  have hy : 7 ≤ fghS canFS fourIndex 6 := canonical_infl _ four_nf 6 (by decide)
  rcases ys with _ | ⟨v,vs⟩
  · simpa using (by omega : 5 ≤ fghS canFS fourIndex 6)
  rcases vs with _ | ⟨u,us⟩
  · simpa using hy.trans' (by decide : 6 ≤ 7)
  apply h a z c v (u::us) hz hc _ hb hall
  have hmark := hall 0 (by simp) (by decide)
  exact sixth_shape (sixth_full_size hb hmark (hall 1 (by simp) (by decide))) hmark

/-- Two evaluations at φ₁(4) suffice for every shape of the second tree. -/
theorem treeNumber_three_lt_four_two : treeNumber 3 < (fghS canFS fourIndex)^[2] 6 := by
  have hg := canonical_infl fourIndex four_nf (fghS canFS fourIndex 6)
    ((by decide : 2 ≤ 7).trans (canonical_infl fourIndex four_nf 6 (by decide)))
  change fghS canFS fourIndex 6 + 1 ≤ (fghS canFS fourIndex)^[2] 6 at hg
  have h := (treeNumber_three_le_iff_fork_unary (bound := (fghS canFS fourIndex)^[2] 6 - 1)
    (three_twice_le_four.trans (by omega))).2 fun a z ys _ hb => by have := fork_unary_two hb; omega
  omega

theorem four_iteration_cases :
    let K := fghS canFS fourIndex
    let counts := {k : ℕ | treeNumber 3 ≤ K^[k] 6}
    (IsLeast counts 1 ↔ treeNumber 3 ≤ K 6) ∧
    (IsLeast counts 2 ↔ K 6 < treeNumber 3) ∧ (IsLeast counts 1 ∨ IsLeast counts 2) := by
  dsimp only
  have hzero : 6 < treeNumber 3 :=
    (canonical_infl _ (levelIndex_nf 2) 5 (by decide)).trans_lt Two.input_five_lower
  have h1 : IsLeast {k : ℕ | treeNumber 3 ≤ (fghS canFS fourIndex)^[k] 6} 1 ↔
      treeNumber 3 ≤ fghS canFS fourIndex 6 := by
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    rintro (_|k) hk
    · exact (hzero.not_ge hk).elim
    · omega
  have h2 : IsLeast {k : ℕ | treeNumber 3 ≤ (fghS canFS fourIndex)^[k] 6} 2 ↔
      fghS canFS fourIndex 6 < treeNumber 3 := by
    refine ⟨fun h => lt_of_not_ge (fun hh => ?_),fun h => ⟨treeNumber_three_lt_four_two.le,?_⟩⟩
    · have hmem : (1 : ℕ) ∈ {k : ℕ | treeNumber 3 ≤ (fghS canFS fourIndex)^[k] 6} := hh
      exact (by decide : ¬ (2 : ℕ) ≤ 1) (h.2 hmem)
    · rintro (_|(_|k)) hk
      · exact (hzero.not_ge hk).elim
      · exact (h.not_ge hk).elim
      · omega
  exact ⟨h1,h2,(le_or_gt (treeNumber 3) (fghS canFS fourIndex 6)).imp h1.mpr h2.mpr⟩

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

/-- At and above the depth-213 lower bound, only the marked seventh tree
with two leaf siblings can witness a failure to cover TREE(3). -/
def SeventhForkBound (N : ℕ) : Prop :=
  ∀ (a b : Fin 2) (z c w : Layers.Tree) (ds ys : List Layers.Tree), b ≠ a →
    z.size = 3 → c.size = 4 → T.sizeL ds = 3 → SeventhFork a b z w →
    let v := T.node b [T.node b [T.node a ds]]
    BadWL 1 (edge a a :: Layers.fork a :: .node a [z] :: .node a [c] :: v :: w :: ys) →
    (∀ i (hi : i < (v::w::ys).length), i ≤ 6 → HasInternalCut a 3 (v::w::ys)[i]) →
    ys.length+7 ≤ N

theorem treeNumber_three_le_iff_seventh_fork {N : ℕ} (reach : nestedSix ≤ N) :
    treeNumber 3 ≤ N ↔ SeventhForkBound N := by
  have six : (fghS canFS (leafIndex 3))^[6] 6 ≤ nestedSix :=
    canonical_iter_mono threeSuccessor_grow (by decide : 2 ≤ 6) (by decide : 1 ≤ 6)
  rw [treeNumber_three_le_iff_sixth_chain (six.trans reach)]
  constructor
  · intro h a b z c w ds ys hab hz hc hw _
    dsimp only
    intro hb marked
    exact h a b z c ds (w::ys) hab hz hc hw hb marked
  intro h a b z c ds ys hab hz hc hw
  dsimp only
  intro hb marked
  cases ys with
  | nil =>
    have start : 6 ≤ (fghS canFS (leafIndex 3))^[6] 6 :=
      canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 0 ≤ 6)
    exact start.trans (six.trans reach)
  | cons w ws =>
    obtain ⟨sz,mz,post,valid⟩ := fifth_context hc hb
    rcases (chain_length_cases hab hw sz mz post (marked 1 (by simp) (by decide)) valid).2 with small | shape
    · exact small.le.trans reach
    · exact h a b z c w ds ws hab hz hc hw shape hb marked

/-- Only the two eighth-tree colour patterns with an unrestricted single
monochrome subtree remain at thresholds covering the flat-forest branch. -/
def EighthOpeningBound (N : ℕ) : Prop :=
  ∀ (a b : Fin 2) (z c w : Layers.Tree) (ds ys : List Layers.Tree), b ≠ a →
    z.size = 3 → c.size = 4 → T.sizeL ds = 3 → EighthOpening a b z w ys →
    let v := T.node b [T.node b [T.node a ds]]
    BadWL 1 (edge a a :: Layers.fork a :: .node a [z] :: .node a [c] :: v :: w :: ys) →
    (∀ i (hi : i < (v::w::ys).length), i ≤ 6 → HasInternalCut a 3 (v::w::ys)[i]) →
    ys.length+7 ≤ N

theorem treeNumber_three_le_iff_eighth_opening {N : ℕ} (reach : flatBound ≤ N) :
    treeNumber 3 ≤ N ↔ EighthOpeningBound N := by
  rw [treeNumber_three_le_iff_seventh_fork (nested_six_le_flat_bound.trans reach)]
  constructor
  · intro h a b z c w ds ys hab hz hc hw opening
    obtain ⟨cs,m,_,_,_,_,eq,perm,tm,_⟩ := opening
    exact h a b z c w ds ys hab hz hc hw ⟨cs,m,a,a,eq,perm,tm⟩
  intro h a b z c w ds ys hab hz hc hw _
  dsimp only
  intro hb marked
  obtain ⟨sz,mz,post,valid⟩ := fifth_context hc hb
  rcases (chain_length_eighth hab hw sz mz post (marked 1 (by simp) (by decide)) valid).2.2 with small | opening
  · exact small.le.trans reach
  · exact h a b z c w ds ys hab hz hc hw opening hb marked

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

theorem treeNumber_three_lt_forest_two : treeNumber 3 < (fghS canFS forestBase)^[2] 6 :=
  treeNumber_three_lt_forest_bound.trans_le forest_bound_le_two

theorem treeNumber_three_lt_forest_ceiling : treeNumber 3 < forestCeiling :=
  treeNumber_three_lt_forest_bound.trans_le forest_bound_le_ceiling

theorem treeNumber_three_lt_sum_ceiling : treeNumber 3 < sumCeiling :=
  treeNumber_three_lt_forest_ceiling.trans_le forest_le_ceiling

theorem treeNumber_three_lt_sum_one : treeNumber 3 < fghS canFS fourSum 6 :=
  treeNumber_three_lt_sum_ceiling.trans_le sumBase_six_le

theorem treeNumber_three_lt_four_one : treeNumber 3 < fghS canFS fourIndex 6 :=
  treeNumber_three_lt_sum_one.trans_le sum_le_four

theorem four_least_iteration :
    IsLeast {k : ℕ | treeNumber 3 ≤ (fghS canFS fourIndex)^[k] 6} 1 :=
  four_iteration_cases.1.mpr treeNumber_three_lt_four_one.le

theorem treeNumber_three_lt_omega_one : treeNumber 3 < fghS canFS innerStepIndex 6 := by
  rw [omega_six_value]
  exact treeNumber_three_lt_four_two.trans_le
    (canonical_iter_mono (canonical_infl _ four_nf) (by decide : 2 ≤ 6) (by decide : 2 ≤ 6))

theorem omega_least_iteration :
    IsLeast {k : ℕ | treeNumber 3 ≤ (fghS canFS innerStepIndex)^[k] 6} 1 := by
  refine ⟨treeNumber_three_lt_omega_one.le,?_⟩
  intro k hk
  cases k with
  | zero =>
    have h : 6 < treeNumber 3 :=
      (canonical_infl _ (levelIndex_nf 2) 5 (by decide)).trans_lt Two.input_five_lower
    exact (h.not_ge hk).elim
  | succ k => omega

theorem treeNumber_three_lt_omega_two : treeNumber 3 < (fghS canFS innerStepIndex)^[2] 6 :=
  treeNumber_three_lt_omega_one.trans_le
    (canonical_iter_mono (canonical_infl _ inner_step_nf) (by decide : 2 ≤ 6) (by decide : 1 ≤ 2))

theorem treeNumber_three_lt_inner_one : treeNumber 3 < fghS canFS (w0 1) 6 := by
  rw [inner_six_value]
  exact treeNumber_three_lt_omega_two.trans_le
    (canonical_iter_mono (canonical_infl _ inner_step_nf) (by decide : 2 ≤ 6) (by decide : 2 ≤ 6))

theorem treeNumber_three_lt_inner_two : treeNumber 3 < (fghS canFS (w0 1))^[2] 6 :=
  treeNumber_three_lt_inner_one.trans_le
    (canonical_iter_mono (canonical_infl _ (NF_w0 1)) (by decide : 2 ≤ 6) (by decide : 1 ≤ 2))

theorem inner_least_iteration :
    IsLeast {k : ℕ | treeNumber 3 ≤ (fghS canFS (w0 1))^[k] 6} 1 := by
  refine ⟨treeNumber_three_lt_inner_one.le,?_⟩
  intro k hk
  cases k with
  | zero =>
    have h : 6 < treeNumber 3 :=
      (canonical_infl _ (levelIndex_nf 2) 5 (by decide)).trans_lt Two.input_five_lower
    exact (h.not_ge hk).elim
  | succ k => omega

theorem treeNumber_three_lt_inner_six : treeNumber 3 < (fghS canFS (w0 1))^[6] 6 :=
  treeNumber_three_lt_inner_two.trans_le
    (canonical_iter_mono (canonical_infl _ (NF_w0 1)) (by decide : 2 ≤ 6) (by decide : 2 ≤ 6))

/-- The singleton branch cannot attain the ordinary maximum at three colours. -/
theorem singleton_not_maximal {m : ℕ} (hh : SecondBranch 3 m Singleton) :
    m+2 < treeNumber 3 := (two_singletons_lt_input_five hh).trans Two.input_five_lower

/-- A single application of the outer function at six exceeds ordinary TREE(3). -/
theorem treeNumber_three_lt_one_iterate : treeNumber 3 < fghS canFS (ph 1 (th 1).succ) 6 :=
  treeNumber_three_lt_inner_six.trans_le inner_six_le_outer

/-- Exactly the positive iteration counts reach TREE(3) when starting from six. -/
theorem treeNumber_three_iterates_iff (k : ℕ) :
    treeNumber 3 ≤ (fghS canFS (ph 1 (th 1).succ))^[k] 6 ↔ 1 ≤ k := by
  cases k with
  | zero =>
    have h : 6 < treeNumber 3 :=
      (canonical_infl _ (levelIndex_nf 2) 5 (by decide)).trans_lt Two.input_five_lower
    simp [h.not_ge]
  | succ k =>
    have h := canonical_iter_mono (canonical_infl _ target_nf) (by decide : 2 ≤ 6)
      (Nat.succ_le_succ (Nat.zero_le k))
    exact ⟨fun _ => by omega, fun _ => treeNumber_three_lt_one_iterate.le.trans h⟩

theorem treeNumber_three_lt_shift_four : treeNumber 3 < fghS canFS (levelIndex 2) 6 := by
  rw [two_input_six_value]
  exact treeNumber_three_lt_one_iterate.trans_le
    (canonical_iter_mono (canonical_infl _ target_nf) (by decide : 2 ≤ 6) (by decide : 1 ≤ 6))

theorem treeNumber_three_lt_shift_five : treeNumber 3 < fghS canFS (levelIndex 2) 7 :=
  treeNumber_three_lt_shift_four.trans_le
    (canonical_input_mono _ (levelIndex_nf 2) (by decide : 2 ≤ 6) (by decide : 6 ≤ 7))

/-- Three is the first label count from which every canonical covering shift equals six. -/
theorem sixThreshold_eq_three : sixThreshold = 3 := by
  have h := treeNumber_three_lt_shift_five
  rw [small_shift_five_values.1] at h
  simpa only [h.asymm,ite_false] using sixThreshold_last_comparison

/-- Input five falls short and input six exceeds TREE(3). -/
theorem coveringShift_two_eq_four : coveringShift 2 (by decide) = 4 := by
  have upper : coveringShift 2 (by decide) ≤ 4 := by
    unfold coveringShift
    exact Nat.find_min' _ treeNumber_three_lt_shift_four.le
  apply le_antisymm upper
  by_contra! h
  have hm := canonical_input_mono _ (levelIndex_nf 2) (by omega : 2 ≤ 2+coveringShift 2 (by decide))
    (by omega : 2+coveringShift 2 (by decide) ≤ 5)
  exact Two.input_five_lower.not_ge ((coveringShift_spec (n := 2) (by decide)).trans hm)

theorem coveringShift_two_le_five : coveringShift 2 (by decide) ≤ 5 := by
  unfold coveringShift
  exact Nat.find_min' _ treeNumber_three_lt_shift_five.le

end TreeLean.GapOne
