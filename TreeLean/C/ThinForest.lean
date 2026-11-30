import TreeLean.C.SixthView

namespace TreeLean.GapOne.Layers
open C C.OneLabel OrdinaryDiagonal Ordinal

private theorem leaves_hig {e : Fin 2} {fs gs : List Tree}
    (h : fs.length ≤ gs.length) (hf : ∀ t ∈ fs, t = T.leaf e) (hg : ∀ t ∈ gs, t = T.leaf e) :
    HigI T.Emb fs gs := by
  induction fs generalizing gs with
  | nil => exact .nil _
  | cons t fs ih =>
    cases gs with
    | nil => simp at h
    | cons u gs =>
      apply HigI.keep _ (ih (by simpa using h) (fun v hv => hf v (List.mem_cons_of_mem _ hv)) (fun v hv => hg v (List.mem_cons_of_mem _ hv)))
      rw [hf t (by simp),hg u (by simp)]; exact T.emb_leaf_root _ _

/-- A fixed seventh and eighth tree select one forest type for the whole tail. -/
def UniformForest (single : Bool) (e : Fin 2) (fs : List Tree) : Prop :=
  (∀ t ∈ fs, ¬ T.Emb (T.leaf e) t) ∧ (if single then fs.length ≤ 1 else ∀ t ∈ fs, t.size = 1)

private def forestCode (fs : List Tree) : C.U := enc (wrap (0 : Fin 1) (.node 0 (fs.map erase)))

private theorem monoForest (fs : List Tree) : T.sizeL (fs.map erase) = T.sizeL fs := by
  induction fs with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons,T.sizeL,erase,size_map,ih]

private def uniformAlphabet (single : Bool) (e : Fin 2) : ForestWithFree (UniformForest single e) where
  name := pureName
  code := forestCode
  small := by
    intro fs
    simp only [forestCode,wrap,size_enc,T.size,T.sizeL,monoForest]; omega
  mem := fun _ _ => mem_enc _
  reflect := by
    intro fs gs hf hg h
    have emb := wrap_reflect (0 : Fin 1) (emb_of_leT_enc h _ _ rfl rfl)
    change T.Emb (.node (0 : Fin 1) (fs.map erase)) (.node 0 (gs.map erase)) at emb
    cases single with
    | true =>
      have small : fs.length ≤ 1 := hf.2
      have small' : gs.length ≤ 1 := hg.2
      rcases fs with _ | ⟨s,_ | ⟨_,_⟩⟩
      · exact .nil _
      · rcases gs with _ | ⟨t,_ | ⟨_,_⟩⟩
        · cases emb with
          | sub hm => simp at hm
          | root _ _ _ f _ _ => exact (f ⟨0,by simp⟩).elim0
        · have st := wrap_reflect (0 : Fin 1) emb
          have out := emb_map (fun _ : Fin 1 => e.rev) st
          rw [restore e s (hf.1 _ (by simp)),restore e t (hg.1 _ (by simp))] at out
          exact .keep out (.nil _)
        · simp at small'
      · simp at small
    | false =>
      have flat (xs) (hx : UniformForest false e xs) (t) (hm : t ∈ xs) : t = T.leaf e.rev :=
        other_leaf ((hx.2 t hm).le) (hx.1 t hm)
      apply leaves_hig _ (flat fs hf) (flat gs hg)
      cases emb with
      | root _ _ _ f inj _ => simpa using Fintype.card_le_of_injective f inj
      | sub hm sub =>
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
        rw [flat gs hg u hu] at sub
        change T.Emb (.node (0 : Fin 1) (fs.map erase)) (T.leaf 0) at sub
        cases sub with
        | sub hn => simp at hn
        | root _ _ _ f inj _ =>
          have len : fs.length ≤ 0 := by simpa only [Fintype.card_fin,List.length_map,List.length_nil] using Fintype.card_le_of_injective f inj
          exact len.trans (Nat.zero_le _)

  free := enc (T.leaf (0 : Fin 1))
  free_mem := mem_enc _
  free_size := by rw [size_enc]; decide
  no_free := by
    intro fs _ h
    have emb := emb_of_leT_enc h _ _ rfl rfl
    change T.Emb (wrap (0 : Fin 1) (.node 0 (fs.map erase))) (T.leaf 0) at emb
    cases emb with
    | sub hm => simp at hm
    | root _ _ _ f _ _ => exact (f ⟨0,by simp⟩).elim0

private def flatAlphabet (e : Fin 2) : ForestWithFree (UniformForest false e) where
  name := wordN unitName
  code := fun fs => NatRes.unitW (fs.length+1)
  free := NatRes.unitW 0
  free_size := by decide
  free_mem := NatRes.mem_unitW _
  mem := fun _ _ => NatRes.mem_unitW _
  small := by intro fs; rw [NatRes.size_unitW]; have := (forest_size fs).1; omega
  no_free := by intro fs _ h; have := NatRes.le_unitW h; omega
  reflect := by
    intro fs gs hf hg h
    apply leaves_hig (e := e.rev) (by have := NatRes.le_unitW h; omega)
    · intro t ht; exact other_leaf ((hf.2 t ht).le) (hf.1 t ht)
    · intro t ht; exact other_leaf ((hg.2 t ht).le) (hg.1 t ht)

/-- In the leaf-only branch, the number of siblings is a natural coordinate.
After its first failure the surviving lengths have finite rank. -/
theorem flat_view_length {H M X b} (e : Fin 2) (A : SmallCode H) (B : ChildAlphabet X)
    (rh : FiniteLeaf.rank A.name ≤ (leafIndex 3).repr) (rs : FiniteLeaf.rank B.name < (leafIndex 3).repr)
    (width : nameSize B.name ≤ stepBudget 256 64 + 64)
    (tokens : ∀ s t, M s → M t → T.Emb s t) {xs : List Tree} {k : ℕ} (hk : k ≤ 12) (hb : BadWL k xs)
    (views : ∀ t ∈ xs, Nonempty (MarkedView H M X b (UniformForest false e) t)) : xs.length+k < flatBound := by
  obtain ⟨P,ph,ps,pl⟩ := view_product A B (flatAlphabet e) rh rs width tokens views
    (by change nameSize (wordN unitName) ≤ 128; decide)
  have hδ := SumExpansion.leaf_lt (by decide : 0 < 1)
  have rL : FiniteLeaf.rank P.L < (leafIndex 1).repr := by
    apply lt_trans _ hδ
    rw [pl]; change FiniteLeaf.rank (wordN unitName) < (leafIndex 0).repr
    rw [FiniteLeaf.rank_word,FiniteLeaf.treeRank_zero,leafIndex_repr]
    apply zero_tree_below
    have unit : FiniteLeaf.rank unitName = 1 := by simp [unitName,FiniteLeaf.rank_prod,FiniteLeaf.ranks,naddL]
    simp [unit,one_lt_of_fix (levelBase_eps 0 _)]
  obtain ⟨s,ns,_,_,zs,ss,pr,_⟩ := nf_succ_exists flatIndex flat_nf
  have room := seed_room
  apply (product_length_from_residual (by omega) (by omega) hb P ph ps rL omegaIndex omega_nf
    (repr_omegaIndex ▸ ((omega_le_of_eps SumExpansion.θfix).trans_lt hδ)) _ s ns zs ss pr).2
  intro k hk u hu hw
  rw [pl] at hu ⊢
  rw [repr_omegaIndex]
  exact word_residual_finite (by omega) hk u hu hw

theorem uniform_view_length {H M X b} (single : Bool) (e : Fin 2) (A : SmallCode H) (B : ChildAlphabet X)
    (rh : FiniteLeaf.rank A.name ≤ (leafIndex 3).repr) (rs : FiniteLeaf.rank B.name < (leafIndex 3).repr)
    (width : nameSize B.name ≤ stepBudget 256 64 + 64)
    (tokens : ∀ s t, M s → M t → T.Emb s t) {xs : List Tree} {k : ℕ} (hk : k ≤ 12) (hb : BadWL k xs)
    (views : ∀ t ∈ xs, Nonempty (MarkedView H M X b (UniformForest single e) t)) : xs.length+k < forestBound := by
  have weight : nameSize pureName ≤ 128 := by decide
  obtain ⟨P,ph,ps,pl⟩ := view_product A B (uniformAlphabet single e) rh rs width tokens views weight
  have ord : FiniteLeaf.rank pureName = (leafIndex 0).repr := by
    change FiniteLeaf.treeRank (Finset.range 1).card [] = _
    simp [FiniteLeaf.treeRank,FiniteLeaf.compact,leafIndex_repr,naddL]
  exact product_at_forest hk hb P ph ps (pl ▸ ord.le) (pl ▸ weight)

end TreeLean.GapOne.Layers
