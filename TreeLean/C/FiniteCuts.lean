import TreeLean.C.LayerShapes
import TreeLean.C.FourLeafLength

namespace TreeLean.GapOne.Layers
open C C.OneLabel OrdinaryDiagonal Ordinal

/-- A cut with m vertices below the root has residual rank at most max(2,m).
The two constant alternatives allow an optional monochromatic child. -/
def SmallTerminal (A : Nm) (L : List Tree → C.U) (cs : List Tree) : Prop :=
  ∃ F e, C.Good A (L cs) F e ∧ SmallImage e ∧
    FiniteLeaf.rank F ≤ ((max 2 (T.sizeL cs) : ℕ) : Ordinal.{0}) ∧ nameSize F ≤ 200

abbrev SmallReady (a : Fin 2) (A : Nm) (L : List Tree → C.U) := CutReady a (SmallTerminal A L)

theorem pure_below {d : ℕ} (hd : 0 < d) : FiniteLeaf.rank pureName < levelBase 1 d := by
  simp only [pureName,FiniteLeaf.rank_tree,Finset.card_range,FiniteLeaf.ranks]
  rw [FiniteLeaf.treeRank,if_pos (by simp [FiniteLeaf.compact,naddL])]
  exact lb_lt (by simpa [naddL] using hd)

theorem label_below {d : ℕ} (hd : 0 < d) (a b : Fin 2) : FiniteLeaf.rank (labelName a b) < levelBase 1 d := by
  unfold labelName; split
  · rw [FiniteLeaf.rank_word,FiniteLeaf.treeRank_zero]; apply zero_tree_below
    simpa using And.intro (one_lt_of_fix (levelBase_eps 0 d)) (pure_below hd)
  · exact (pure_below hd)

theorem pure_four : FiniteLeaf.rank pureName < levelBase 1 4 :=
  pure_below (by decide : 0 < 4)

theorem label_four (a b : Fin 2) : FiniteLeaf.rank (labelName a b) < levelBase 1 4 :=
  label_below (by decide : 0 < 4) a b

private theorem var_below_leaf {d : ℕ} {A : Nm} (hA : FiniteLeaf.rank A < (levelBase 1 d)) {zs : List C.U} {Z : ℕ → Nm}
    (hZ : ∀ i, i < zs.length → FiniteLeaf.rank (Z i) < (levelBase 1 d)) :
    FiniteLeaf.rank (.tree (({0} : Finset ℕ).erase 0) (YsV [A] zs Z)) < (levelBase 1 d) := by
  have hR : ω ^ (levelBase 1 d) = (levelBase 1 d) := levelBase_eps 0 d
  have hget (p : ℕ) : FiniteLeaf.rank ([A].getD p default) < (levelBase 1 d) := by
    cases p with
    | zero => exact hA
    | succ p => exact zero_le.trans_lt (one_lt_of_fix hR)
  rw [FiniteLeaf.rank_tree]
  rw [show (({0} : Finset ℕ).erase 0).card = 0 by simp]
  rw [FiniteLeaf.treeRank_zero]
  apply zero_tree_below
  intro x hx
  rw [FiniteLeaf.ranks_eq,List.mem_map] at hx
  obtain ⟨Y,hY,rfl⟩ := hx
  rw [YsV,List.mem_ofFn] at hY
  obtain ⟨p,rfl⟩ := hY
  split_ifs with hp
  · rw [FiniteLeaf.rank_sum]
    apply naddL_lt_fix hR
    intro y hy
    simp only [FiniteLeaf.ranks,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact hget _
    · rw [Lp,FiniteLeaf.rank_prod]
      apply opow_lt_fix hR
      apply naddL_lt_fix hR
      intro c hc
      rw [FiniteLeaf.ranks_ofFn,List.mem_map] at hc
      obtain ⟨d,hd,rfl⟩ := hc
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hd
      apply opow_lt_fix hR
      rw [FiniteLeaf.rank_word,FiniteLeaf.treeRank_zero]
      apply zero_tree_below
      simpa using And.intro (one_lt_of_fix hR) (hZ k (by have := k.isLt; omega))
  · exact hget _

private abbrev monoLeaf := enc (T.leaf (0 : Fin 1))

private theorem pure_cases {u : C.U} (hu : mem pureName u) :
    ∃ cs, u = T.node 0 (T.leaf 0 :: cs) ∧ ∀ c ∈ cs, mem pureName c := by
  rcases memT_inv hu with ⟨d,cs,rfl,hd,hc⟩ | ⟨_,_,_,_,hh,_⟩
  · obtain rfl : d = 0 := by simpa using hd
    exact ⟨cs,rfl,hc⟩
  · exact hh.elim

private theorem monoLeaf_le {u : C.U} (hu : mem pureName u) : le pureName monoLeaf u := by
  obtain ⟨cs,rfl,_⟩ := pure_cases hu
  simp only [monoLeaf,T.leaf,enc_node,List.map_nil,Fin.val_zero] at *
  exact .var (cs := []) (ds := cs) Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)

private theorem edge_le_nonleaf {u : C.U} (hu : mem pureName u) (hne : u ≠ monoLeaf) :
    le pureName (enc (T.node (0 : Fin 1) [T.leaf 0])) u := by
  obtain ⟨cs,rfl,hcs⟩ := pure_cases hu
  cases cs with
  | nil => exact (hne (by simp [monoLeaf,T.leaf,enc_node])).elim
  | cons x xs =>
    rw [enc_node]; simp only [List.map_cons,List.map_nil,Fin.val_zero]
    exact .var (cs := [monoLeaf]) (ds := x::xs) (fun _ => 0) (by intro i j hij; have := Fin.eq_zero i; have := Fin.eq_zero j; omega)
      (fun i => by obtain rfl := Fin.eq_zero i; exact monoLeaf_le (hcs x (by simp)))

/-- A cut of size at most two leaves at most one possible terminal label after exclusion. -/
theorem finite_cut_good {a b : Fin 2} {cs : List Tree} (hs : (T.node a cs).size ≤ 2) :
    C.Good (labelName a b) (label a b cs) (.prodL []) (fun _ => T.leaf 0) := by
  let A := labelName a b
  let bottom := if a = b then chain [] else monoLeaf
  have below {u : C.U} (hu : mem A u) : le A bottom u := by
    by_cases h : a = b
    · change mem (labelName a b) u at hu
      rw [labelName,if_pos h] at hu
      obtain ⟨w,rfl,_⟩ := word_cases _ hu
      simpa only [A,bottom,labelName,if_pos h] using word_le pureName (HigI.nil w)
    · simpa only [A,bottom,labelName,if_neg h] using monoLeaf_le (by simpa [A,labelName,h] using hu)
  have hsingle {u : C.U} (hu : mem A u) (ha : ¬ le A (label a b cs) u) : u = bottom := by
    rcases cs with _ | ⟨x,cs⟩
    · exact (ha (by simpa [label,bottom,erase,T.map_node,enc] using below hu)).elim
    obtain ⟨d,ds⟩ := x
    have hd := T.size_pos (T.node d ds)
    simp only [T.size,T.sizeL] at hs hd
    obtain rfl : cs = [] := List.length_eq_zero_iff.mp (by have := (forest_size cs).1; omega)
    obtain rfl : ds = [] := T.eq_nil_of_size_le_one (a := d) (by simp [T.size]; omega)
    by_cases h : a = b
    · simp only [A,labelName,label,if_pos h,List.map_cons,List.map_nil] at hu ha
      obtain ⟨w,rfl,hw⟩ := word_cases _ hu
      cases w with
      | nil => simp [bottom,h]
      | cons c w =>
        exact (ha (word_le _ (.keep (monoLeaf_le (hw _ (by simp))) (.nil _)))).elim
    · by_contra hn
      apply ha
      simpa only [A,labelName,label,if_neg h,erase,T.map_node,List.map_cons,List.map_nil,T.leaf] using edge_le_nonleaf
        (by simpa only [A,labelName,if_neg h] using hu) (by simpa [bottom,h] using hn)
  have hp : 1 < o pureName := by
    rw [o_tree_range 1]; exact one_lt_of_fix (levelBase_eps 0 1)
  have hA : 1 < o A := by
    unfold A labelName; split
    · rw [o_wordN]; exact hp.trans (lt_oT (by simp))
    · exact hp
  refine ⟨?_,fun _ _ _ => by trivial,?_⟩
  · simpa [o_prodL,oL,naddL] using hA
  · intro u v hu ha hv _ _
    rw [hsingle hu ha]; exact below hv

theorem finite_cut {a b : Fin 2} {cs : List Tree} (hs : (T.node a cs).size ≤ 2) :
    SmallTerminal (labelName a b) (label a b) cs := by
  refine ⟨_,_,finite_cut_good hs,?_,?_,by decide⟩
  · intro u; have := T.size_pos u; change 1+2 ≤ _; omega
  · simp [FiniteLeaf.rank_prod,FiniteLeaf.ranks,naddL]

theorem finite_ready_small (a b : Fin 2) : ∀ t : Tree, t.size ≤ 2 →
    SmallReady a (labelName a b) (label a b) t
  | .node d cs, hs => by
    by_cases hd : d = a
    · subst d; exact .cut _ (finite_cut hs)
    · exact .branch _ _ hd fun c hc => finite_ready_small a b c (by
        have := (forest_size cs).2 c hc; simp only [T.size] at hs; omega)
termination_by t _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hc; simp_wf; omega

/-- When the third tree has the other root colour, every cut in it has size at most two. -/
theorem finite_ready_branch {a b d : Fin 2} {cs : List Tree} (hd : d ≠ a)
    (hs : (T.node d cs).size ≤ 3) : SmallReady a (labelName a b) (label a b) (.node d cs) :=
  .branch _ _ hd fun c hc => finite_ready_small a b c (by
    have := (forest_size cs).2 c hc; simp only [T.size] at hs; omega)

theorem peel {k : ℕ} {t : Layers.Tree} {ys : List Layers.Tree} (hb : BadWL k (t::ys)) :
    BadWL (k+1) ys ∧ ∀ u ∈ ys, ¬ T.Emb t u := by
  have hr : BadR T.Emb (t::ys) := fun i j hij hj => hb.no_emb i j hj hij
  obtain ⟨ha,hd⟩ := badR_cons.mp hr
  refine ⟨⟨?_,fun i j hj hij => hd i j hij hj⟩,ha⟩
  intro i hi
  have hs := hb.size_le (i+1) (by simp; omega)
  simp only [List.getElem_cons_succ] at hs
  omega

abbrev StrictCuts (a : Fin 2) (d : ℕ) := CutReady a (fun cs => T.sizeL cs < d)

/-- A cut at the root can use the entire rank bound. Every cut below a
variadic root needs a strict bound for the variadic residual rule. -/
def CutRoom (a : Fin 2) (d : ℕ) (t : Tree) : Prop :=
  match t with
  | .node b cs => if b = a then T.sizeL cs ≤ d else ∀ c ∈ cs, StrictCuts a d c

theorem strictCuts_of_size (a : Fin 2) (d : ℕ) : ∀ t : Tree, t.size ≤ d → StrictCuts a d t
  | .node b cs, hs => by
    by_cases he : b = a
    · subst b; exact .cut _ (by simp only [T.size] at hs; omega)
    · exact .branch _ _ he fun c hc => strictCuts_of_size a d c (by
        have := (forest_size cs).2 c hc; simp only [T.size] at hs; omega)
termination_by t _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hc; simp_wf; omega

theorem cutRoom_of_size {a d} {t : Tree} (hs : t.size ≤ d+1) : CutRoom a d t := by
  obtain ⟨b,cs⟩ := t
  simp only [CutRoom]; split
  · simp only [T.size] at hs; omega
  · intro c hc; apply strictCuts_of_size; have := (forest_size cs).2 c hc; simp only [T.size] at hs; omega

/-- A finite residual at each cut puts the complete tail below one inner evaluation. -/
theorem tail_of_finite_cuts (d : ℕ) (hd : 3 ≤ d) {a : Fin 2} {A : Nm} {L : List Tree → C.U}
    (hA : FiniteLeaf.rank A < levelBase 1 d) (hwA : nameSize A ≤ 250) (hmem : ∀ cs, mem A (L cs))
    (hsize : ∀ t, (paint a L t).size ≤ 16*t.size)
    {t : Tree} {ys : List Tree} {k : ℕ} (hk : k+1 ≤ 12) (hb : BadWL k (t::ys))
    (room : CutRoom a d t) (hR : SmallReady a A L t)
    (reflect : ∀ v ∈ t::ys, ∀ w ∈ t::ys, le (outer A) (paint a L v) (paint a L w) → T.Emb v w) :
    ys.length+12 < (fghS canFS (leafIndex d))^[2] 6 := by
  have ht : t.size ≤ 12 := (hb.size_le 0 (by simp)).trans (by omega)
  let Q := fun (u : Tree) (B : Nm) => (CutRoom a d u → FiniteLeaf.rank B ≤ levelBase 1 d) ∧
    (StrictCuts a d u → FiniteLeaf.rank B < levelBase 1 d)
  have cutBound (cs) (hc : SmallTerminal A L cs) :
      ∃ F e, C.Good A (L cs) F e ∧ SmallImage e ∧ Q (.node a cs) (outer F) ∧ nameSize F ≤ 200 := by
    obtain ⟨F,e,hF,he,hf,hw⟩ := hc
    have hfin := hf.trans_lt (natCast_lt_omega0 _)
    have hv : FiniteLeaf.rank (outer F) = levelBase 1 (FiniteLeaf.rank F) := by
      simpa only [outer,FiniteLeaf.rank_tree,Finset.card_singleton,FiniteLeaf.ranks] using FiniteLeaf.finite_outer hfin
    have hQ : Q (.node a cs) (outer F) := by
      constructor <;> intro allowed <;> rw [hv]
      · have hsz : T.sizeL cs ≤ d := by simpa [CutRoom] using allowed
        exact lb_le (hf.trans (by exact_mod_cast (show max 2 (T.sizeL cs) ≤ d by omega)))
      · have hsz : T.sizeL cs < d := by cases allowed with
                                       | cut _ h => exact h
                                       | branch _ _ h _ => exact (h rfl).elim
        exact lb_lt (hf.trans_lt (by exact_mod_cast (show max 2 (T.sizeL cs) < d by omega)))
    exact ⟨F,e,hF,he,hQ,hw⟩
  have branchBound (b : Fin 2) (cs : List Tree) (hne : b ≠ a) (Z : ℕ → Nm) (hz : ∀ i (hi : i < cs.length), Q cs[i] (Z i)) :
      Q (.node b cs) (.tree (({0} : Finset ℕ).erase 0) (YsV [A] (cs.map (paint a L)) Z)) := by
    have strict (hu : ∀ c ∈ cs, StrictCuts a d c) :
        FiniteLeaf.rank (.tree (({0} : Finset ℕ).erase 0) (YsV [A] (cs.map (paint a L)) Z)) < levelBase 1 d := by
      apply var_below_leaf hA
      intro i hi
      have hi' : i < cs.length := by simpa using hi
      exact (hz i hi').2 (hu _ (List.getElem_mem hi'))
    refine ⟨fun hu => (strict (by simpa only [CutRoom,if_neg hne] using hu)).le,?_⟩
    intro hu; cases hu with
    | cut => exact (hne rfl).elim
    | branch _ _ _ hc => exact strict hc
  obtain ⟨B,e,hg,he,ho,hw⟩ := layer_step_with a A L _ Q cutBound branchBound hwA t hR 12 ht
  obtain ⟨hTail,ha⟩ := peel hb
  have avoid (v) (hv : v ∈ ys) : ¬ le (outer A) (paint a L t) (paint a L v) :=
    fun h => ha v hv (reflect _ (by simp) _ (List.mem_cons_of_mem _ hv) h)
  apply short_tail_leaf_index d (by omega) hk hTail B (e ∘ paint a L) hw (ho.1 room)
  · intro v; have := he (paint a L v); have := hsize v; dsimp; omega
  · exact fun v hv => hg.mem _ (paint_mem a L A hmem v) (avoid v hv)
  · exact fun v hv w hw h => reflect _ (List.mem_cons_of_mem _ hv) _ (List.mem_cons_of_mem _ hw)
      (hg.refl _ _ (paint_mem a L A hmem _) (avoid v hv) (paint_mem a L A hmem _) (avoid w hw) h)

/-- Both chain branches are below one iteration when the third root differs from the second root. -/
theorem other_root_bound {a b d : Fin 2} {cs : List Tree} {ys : List Tree}
    (hd : d ≠ a) (hb : BadWL 1 (edge a b :: .node d cs :: ys)) :
    ys.length+3 < (fghS canFS (leafIndex 3))^[2] 6 := by
  obtain ⟨ht,ha⟩ := peel hb
  apply lt_of_le_of_lt (by omega : ys.length+3 ≤ ys.length+12)
  apply tail_of_finite_cuts 3 (by decide) (label_below (by decide) a b) (by unfold labelName; split <;> decide)
    (label_mem a b) (fun t => (code_size a b t).trans (by omega)) (by decide) ht (cutRoom_of_size (ht.size_le 0 (by simp) |>.trans (by decide)))
    (finite_ready_branch hd (ht.size_le 0 (by simp)))
  exact fun v hv w hw => code_reflect a b (ha v hv) (ha w hw)

end TreeLean.GapOne.Layers
