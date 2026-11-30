import TreeLean.C.EighthForest

namespace TreeLean.GapOne.Layers
open C C.OneLabel Ordinal OrdinaryDiagonal

private noncomputable def add_tokens {a z} (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    {Y : Tree → Prop} (N : Nm) (f : Tree → C.U) (cost : ∀ t, (f t).size ≤ 140*t.size)
    (member : ∀ t, Y t → mem N (f t)) (reflect : ∀ s t, Y s → Y t → le N (f s) (f t) → T.Emb s t) :
    ChildAlphabet (fun t => Token a z t ∨ Y t) := by
  classical
  let c := fun t => if Token a z t then T.node 0 [unitCode] else T.node 1 [f t]
  refine ⟨.sumL [unitName,N],c,?_,?_,?_⟩
  · intro t; have := cost t; have := T.size_pos t
    dsimp [c]; split <;> simp [unitCode,T.leaf,T.size,T.sizeL] <;> omega
  · intro t ht; by_cases h : Token a z t
    · rw [show c t = _ from if_pos h]; exact (mem_sumL ..).2 ⟨rfl,trivial⟩
    · rw [show c t = _ from if_neg h]; exact (mem_sumL ..).2 (member _ (ht.resolve_left h))
  · intro s t hs ht he
    by_cases ps : Token a z s <;> by_cases pt : Token a z t <;> simp [c,ps,pt,le_sumL,leL] at he
    · exact token_reflect sz mz ps pt
    · exact reflect _ _ (hs.resolve_left ps) (ht.resolve_left pt) he

private theorem with_unit {N : Nm} (h : FiniteLeaf.rank N < (leafIndex 3).repr) :
    FiniteLeaf.rank (.sumL [unitName,N]) < (leafIndex 3).repr := by
  rw [leafIndex_repr] at h ⊢
  change naddL [FiniteLeaf.rank unitName,FiniteLeaf.rank N] < _
  have fix := levelBase_eps 0 (↑(3:ℕ):Ordinal.{0})
  apply naddL_lt_fix fix
  simpa [unitName,FiniteLeaf.rank_prod,FiniteLeaf.ranks,naddL] using And.intro (one_lt_of_fix fix) h

private theorem probe_children {a z} (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    (p : Tree) (hp : Plain a z p) (ps : p.size ≤ 4) :
    ∃ B : ChildAlphabet (fun t => Token a z t ∨ Monochrome t ∨ (Plain a z t ∧ ¬ T.Emb p t)),
      FiniteLeaf.rank B.name < (leafIndex 3).repr ∧ nameSize B.name ≤ stepBudget 256 64 + 64 := by
  classical
  let A := plainAlphabet sz mz
  have rh : FiniteLeaf.rank A.name ≤ (leafIndex 3).repr := by
    change FiniteLeaf.rank (outer (palette 3)) ≤ _; rw [outer_rank,leafIndex_repr]
  obtain ⟨D,f,⟨dg,rd⟩,df,dw⟩ := quantitative_step_with _ FiniteLeaf.rules 256 64 A.name (A.code p)
    A.weight ((A.small _).trans (by omega)) (A.mem _ hp)
  let Y := fun t => Monochrome t ∨ (Plain a z t ∧ ¬ T.Emb p t)
  let N := Nm.sumL [monoAlphabet.name,D]
  let c := fun t => if Monochrome t then T.node 0 [monoAlphabet.code t] else T.node 1 [f (A.code t)]
  have no (t) (h : Plain a z t ∧ ¬ T.Emb p t) : ¬ le A.name (A.code p) (A.code t) :=
    fun he => h.2 (A.reflect _ _ hp h.1 he)
  let B := add_tokens sz mz (Y := Y) N c (by
    intro t; have h := T.size_pos t; have h1 := df (A.code t); have h2 := A.small t
    have h3 : (monoAlphabet.code t).size ≤ 4*t.size := by
      change (T.node _ [enc (erase t)]).size ≤ _
      simp [T.size,T.sizeL,size_enc,erase,size_map]; omega
    dsimp only [c]; split <;> simp only [T.size,T.sizeL] <;> omega) (by
    intro t ht; dsimp only [c]; split
    · exact (mem_sumL ..).2 (monoAlphabet.mem _ ‹_›)
    · have ok := ht.resolve_left ‹_›
      exact (mem_sumL ..).2 (dg.mem _ (A.mem _ ok.1) (no _ ok))) (by
    intro s t hs ht he
    by_cases ms : Monochrome s <;> by_cases mt : Monochrome t <;> simp [c,N,ms,mt,le_sumL] at he
    · exact monoAlphabet.reflect _ _ ms mt he
    · have hs' := hs.resolve_left ms; have ht' := ht.resolve_left mt
      exact A.reflect _ _ hs'.1 ht'.1 (dg.refl _ _ (A.mem _ hs'.1) (no _ hs') (A.mem _ ht'.1) (no _ ht') he))
  refine ⟨B,with_unit ?_,?_⟩
  · change naddL [FiniteLeaf.rank monoAlphabet.name,FiniteLeaf.rank D] < _
    have hm := mono_small_rank.trans (show (leafIndex 1).repr < (leafIndex 3).repr by
      rw [leafIndex_repr,leafIndex_repr]; exact lb_lt (by exact_mod_cast (by decide : 1 < 3)))
    rw [leafIndex_repr] at hm rh ⊢
    apply naddL_lt_fix (levelBase_eps 0 _); simpa using And.intro hm (rd.trans_le rh)
  · change nameSize (.sumL [unitName,.sumL [monoAlphabet.name,D]]) ≤ _
    have h : nameSize monoAlphabet.name ≤ 32 := by decide
    simp [unitName,nameSize,namesSize]; omega

private theorem as_plain {a z t} (g : AfterUnary a z t) (cap : StrictCuts a 4 t) (hn : ¬ HasCut a 3 t) :
    Plain a z t := by
  refine ⟨g,fun j hj => ?_⟩
  have h := cut_weight_lt cap hj; have hne : j ≠ 3 := fun eq => hn (eq ▸ hj); omega

private theorem describe_internal {a b : Fin 2} {z : Tree} {ds : List Tree}
    (hab : b ≠ a) (hw : T.sizeL ds = 3) (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    (good : AfterUnary a z (.node a ds)) {t : Tree} (ok : AfterUnary a z t) (cap : StrictCuts a 4 t)
    (avoid : ¬ T.Emb (.node b [.node b [.node a ds]]) t) (h : HasInternalCut a 3 t) :
    ∃ cs m fs, t = .node b cs ∧ cs.Perm (m::fs) ∧ Token a z m ∧
      ∀ u ∈ fs, Token a z u ∨ Plain a z u := by
  obtain ⟨e,cs⟩ := t
  obtain ⟨he,m,hm,mark⟩ := h
  have eq := fin2_eq a e b he hab
  subst e
  have token (u) (hu : u ∈ cs) (mark : HasCut a 3 u) : Token a z u := by
    obtain ⟨ys,eq,w⟩ := chain_marker_depth hab sz mz good ok avoid hab hu (hw ▸ mark)
    exact ⟨after_down ok hu,ys,eq,w.trans hw⟩
  obtain ⟨fs,perm⟩ := split_child hm
  refine ⟨cs,m,fs,rfl,perm,token _ hm mark,fun u hu => ?_⟩
  have huc := perm.mem_iff.mpr (List.mem_cons_of_mem m hu)
  by_cases marked : HasCut a 3 u
  · exact .inl (token _ huc marked)
  · refine .inr (as_plain (after_down ok huc) ?_ marked)
    cases cap with
    | cut => contradiction
    | branch _ _ _ kids => exact kids _ huc

private theorem describe {a b : Fin 2} {z : Tree} {ds : List Tree}
    (hab : b ≠ a) (hw : T.sizeL ds = 3) (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    (good : AfterUnary a z (.node a ds)) {t : Tree} (ok : AfterUnary a z t) (cap : StrictCuts a 4 t)
    (avoid : ¬ T.Emb (.node b [.node b [.node a ds]]) t) :
    Plain a z t ∨ Token a z t ∨
    ∃ cs m fs, t = .node b cs ∧ cs.Perm (m::fs) ∧ Token a z m ∧
      ∀ u ∈ fs, Token a z u ∨ Plain a z u := by
  by_cases h : HasCut a 3 t
  · cases h with
    | here ys w => exact .inr (.inl ⟨ok,ys,rfl,w⟩)
    | child he hu mark => exact .inr (.inr (describe_internal hab hw sz mz good ok cap avoid ⟨he,_,hu,mark⟩))
  · exact .inl (as_plain ok cap h)

/-- The seventh tree has one child carrying the cut and two additional leaves.
The permutation allows every ordering of its children. -/
def SeventhFork (a b : Fin 2) (z v : Tree) : Prop :=
  ∃ cs m d e, v = T.node b cs ∧ cs.Perm [m,T.leaf d,T.leaf e] ∧ Token a z m

/-- With a monochromatic pair of a-leaves in position seven, position eight
has a marked child, two b-leaves, and a final leaf of either colour. -/
def EighthOpening (a b : Fin 2) (z v : Tree) (vs : List Tree) : Prop :=
  ∃ c7 m7 c8 m8 e ws, v = T.node b c7 ∧ c7.Perm [m7,T.leaf a,T.leaf a] ∧ Token a z m7 ∧
    vs = T.node b c8 :: ws ∧ c8.Perm [m8,T.leaf b,T.leaf b,T.leaf e] ∧ Token a z m8

private theorem three_leaf_colours {a b : Fin 2} (hab : b ≠ a) {fs : List Tree}
    (len : 3 ≤ fs.length) (sz : T.sizeL fs ≤ 3) (avoid : ¬ HigI T.Emb [T.leaf a,T.leaf a] fs) :
    ∃ e, fs.Perm [T.leaf b,T.leaf b,T.leaf e] := by
  have n := (forest_size fs).1
  obtain ⟨u,v,w,rfl⟩ : ∃ u v w, fs = [u,v,w] := by
    rcases fs with _ | ⟨u, _ | ⟨v, _ | ⟨w,rest⟩⟩⟩ <;> simp_all
    exact List.length_eq_zero_iff.mp (by omega)
  have one (t) (ht : t ∈ [u,v,w]) : t.size ≤ 1 := by
    have := T.size_pos u; have := T.size_pos v; have := T.size_pos w
    simp only [T.sizeL] at sz; simp at ht; rcases ht with rfl|rfl|rfl <;> omega
  obtain ⟨i,is⟩ := u; obtain ⟨j,js⟩ := v; obtain ⟨k,ks⟩ := w
  obtain rfl := T.eq_nil_of_size_le_one (one _ (List.mem_cons_self ..))
  obtain rfl := T.eq_nil_of_size_le_one (one _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain rfl := T.eq_nil_of_size_le_one (one _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have color (i : Fin 2) : i = a ∨ i = b := by
    by_cases h : i = a; exact .inl h; exact .inr (fin2_eq a i b h hab)
  have refl := T.emb_leaf_root a []
  rcases color i with rfl | rfl <;> rcases color j with rfl | rfl <;> rcases color k with rfl | rfl
  all_goals first
    | exact (avoid (.keep refl (.keep refl (.nil _)))).elim
    | exact (avoid (.keep refl (.skip (.keep refl (.nil _))))).elim
    | exact (avoid (.skip (.keep refl (.keep refl (.nil _))))).elim
    | exact ⟨_,List.Perm.refl _⟩
    | exact ⟨_,(List.Perm.swap _ _ []).cons _⟩
    | exact ⟨_,(List.Perm.swap _ _ [_]).trans ((List.Perm.swap _ _ []).cons _)⟩

/-- When the two ancestors occur at position six, all subsequent internal
markers are immediate children. At position seven at most two vertices
are left for siblings of such a marker. -/
theorem chain_length_eighth {a b : Fin 2} {z : Tree} {ds : List Tree} {v : Tree} {vs : List Tree}
    (hab : b ≠ a) (hw : T.sizeL ds = 3) (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    (hb : BadWL 5 (.node b [.node b [.node a ds]] :: v :: vs)) (mark : HasInternalCut a 3 v)
    (valid : ∀ t ∈ .node b [.node b [.node a ds]] :: v :: vs, AfterUnary a z t ∧ StrictCuts a 4 t) :
    vs.length+7 < forestBound ∧ (vs.length+7 < nestedSix ∨ SeventhFork a b z v) ∧
      (vs.length+7 < flatBound ∨ EighthOpening a b z v vs) := by
  let A := plainAlphabet sz mz
  have rh : FiniteLeaf.rank A.name ≤ (leafIndex 3).repr := by
    change FiniteLeaf.rank (outer (palette 3)) ≤ _; rw [outer_rank,leafIndex_repr]
  have tokens := fun (s t : Tree) => @token_reflect a z sz mz s t
  obtain ⟨post,h6⟩ := peel hb
  obtain ⟨tail,h7⟩ := peel post
  have initial := (valid (.node b [.node b [.node a ds]]) (by simp)).1
  have good : AfterUnary a z (.node a ds) :=
    after_down (after_down initial (List.mem_singleton_self _)) (List.mem_singleton_self _)
  have ok := valid v (by simp)
  obtain ⟨cs,m,ss,rfl,perm,tm,parts⟩ := describe_internal hab hw sz mz good ok.1 ok.2 (h6 _ (by simp)) mark
  have bound : T.sizeL ss ≤ 2 := by
    obtain ⟨_,ms,rfl,w⟩ := tm
    have hp := sizeL_perm perm
    have h := post.size_le 0 (by simp)
    simp only [List.getElem_cons_zero,T.size,T.sizeL,w] at hp h; omega
  have later (t) (ht : t ∈ vs) := describe hab hw sz mz good
    (valid t (by simp [ht])).1 (valid t (by simp [ht])).2 (h6 t (by simp [ht]))
  have monoCost (t : Tree) : (monoAlphabet.code t).size ≤ 140*t.size := by
    have pos := T.size_pos t
    change (T.node _ [enc (erase t)]).size ≤ _
    simp [T.size,T.sizeL,size_enc,erase,size_map]; omega
  let B := add_tokens sz mz monoAlphabet.name monoAlphabet.code monoCost monoAlphabet.mem monoAlphabet.reflect
  have br : FiniteLeaf.rank B.name < (leafIndex 3).repr := with_unit (mono_small_rank.trans (by
    rw [leafIndex_repr,leafIndex_repr]; exact lb_lt (by exact_mod_cast (by decide : 1 < 3))))
  have bw : nameSize B.name ≤ stepBudget 256 64 + 64 := by
    have h : nameSize B.name ≤ 64 := by change nameSize (.sumL [unitName,monoAlphabet.name]) ≤ 64; decide
    omega
  rcases ss with _ | ⟨s,ss⟩
  · suffices short : vs.length+7 < nestedSix from ⟨short.trans_le nested_six_le_forest_bound,.inl short,.inl (short.trans_le nested_six_le_flat_bound)⟩
    apply no_forest_view_length (b := b) A B rh br bw tokens (by decide : 7 ≤ 12) tail
    intro t ht
    rcases later t ht with free | tip | ⟨us,n,fs,rfl,hp,tn,_⟩
    · exact ⟨.free free⟩
    · exact ⟨.tip tip⟩
    · exact False.elim (h7 _ ht (root_perm_hig perm hp (.keep (tokens _ _ tm tn) (.nil fs))))
  rcases ss with _ | ⟨r,ss⟩
  · have ssize : s.size ≤ 2 := by simpa only [T.sizeL,Nat.add_zero] using bound
    have plain : Plain a z s := by
      rcases parts s (by simp) with ⟨_,ys,rfl,w⟩ | h
      · simp [T.size,w] at ssize
      · exact h
    obtain ⟨D,f,⟨dg,rd⟩,df,dw⟩ := quantitative_step_with _ FiniteLeaf.rules 256 64 A.name (A.code s)
      A.weight ((A.small _).trans (by omega)) (A.mem s plain)
    let Y := fun t => Plain a z t ∧ ¬ T.Emb s t
    have no (t) (h : Y t) : ¬ le A.name (A.code s) (A.code t) := fun he => h.2 (A.reflect _ _ plain h.1 he)
    let C := add_tokens sz mz (Y := Y) D (f ∘ A.code)
      (fun t => by have := df (A.code t); have := A.small t; dsimp; omega)
      (fun t h => dg.mem _ (A.mem _ h.1) (no _ h))
      (fun u t hu ht he => A.reflect _ _ hu.1 ht.1 (dg.refl _ _ (A.mem _ hu.1) (no _ hu) (A.mem _ ht.1) (no _ ht) he))
    have cr : FiniteLeaf.rank C.name < (leafIndex 3).repr := with_unit (rd.trans_le rh)
    have cw : nameSize C.name ≤ stepBudget 256 64+64 := by
      change nameSize (.sumL [unitName,D]) ≤ _; simp [unitName,nameSize,namesSize]; omega
    suffices short : vs.length+7 < nestedSix from ⟨short.trans_le nested_six_le_forest_bound,.inl short,.inl (short.trans_le nested_six_le_flat_bound)⟩
    apply no_forest_view_length (b := b) A C rh cr cw tokens (by decide : 7 ≤ 12) tail
    intro t ht
    rcases later t ht with free | tip | ⟨us,n,fs,rfl,hp,tn,all⟩
    · exact ⟨.free free⟩
    · exact ⟨.tip tip⟩
    · refine ⟨.branch n fs hp tn (fun u hu => (all u hu).imp_right fun pu => ⟨pu,fun he => ?_⟩)⟩
      exact h7 _ ht (root_perm_hig perm hp (.keep (tokens _ _ tm tn) (hig_single hu he)))
  · have h1 := T.size_pos s; have h2 := T.size_pos r
    simp only [T.sizeL] at bound
    obtain rfl : ss = [] := List.length_eq_zero_iff.mp (by have := (forest_size ss).1; omega)
    obtain ⟨d,ds'⟩ := s; obtain ⟨e,es⟩ := r
    obtain rfl := T.eq_nil_of_size_le_one (by omega : (T.node d ds').size ≤ 1)
    obtain rfl := T.eq_nil_of_size_le_one (by omega : (T.node e es).size ≤ 1)
    have sev : SeventhFork a b z (T.node b cs) := ⟨cs,m,d,e,rfl,perm,tm⟩
    cases vs with
    | nil =>
      have h := (canonical_infl _ (leafIndex_nf 3) 6 (by decide)).trans
        (canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 1 ≤ 2))
      have six : (fghS canFS (leafIndex 3))^[6] 6 ≤ nestedSix :=
        canonical_iter_mono threeSuccessor_grow (by decide : 2 ≤ 6) (by decide : 1 ≤ 6)
      have short := h.trans_lt (three_twice_lt_six.trans_le six)
      exact ⟨short.trans_le nested_six_le_forest_bound,.inr sev,.inl (short.trans_le nested_six_le_flat_bound)⟩
    | cons w ws =>
      have ok8 := valid w (by simp)
      by_cases room : CutRoom a 3 w
      · have bound8 := tail_of_linear_cuts 3 (by decide) a (AfterUnary a z) after_down (after_linear sz mz)
          (by decide : 7+1 ≤ 12) room tail (fun t ht => (valid t (by simp [ht])).1)
        have six : (fghS canFS (leafIndex 3))^[6] 6 ≤ nestedSix :=
          canonical_iter_mono threeSuccessor_grow (by decide : 2 ≤ 6) (by decide : 1 ≤ 6)
        have short : (w::ws).length+7 < nestedSix :=
          lt_of_le_of_lt (by simp) (bound8.trans_le (three_twice_lt_six.le.trans six))
        exact ⟨short.trans_le nested_six_le_forest_bound,.inr sev,.inl (short.trans_le nested_six_le_flat_bound)⟩
      have mark8 := internal_cut_of_strict ok8.2 room
      obtain ⟨last,h8⟩ := peel tail
      obtain ⟨cs8,m8,ss8,rfl,p8,tm8,parts8⟩ := describe_internal hab hw sz mz good ok8.1 ok8.2 (h6 _ (by simp)) mark8
      have bd : T.sizeL ss8 ≤ 3 := by
        obtain ⟨_,ms,rfl,w⟩ := tm8
        have hp := sizeL_perm p8
        have h := tail.size_le 0 (by simp)
        simp only [List.getElem_cons_zero,T.size,T.sizeL,w] at hp h; omega
      let probe : Tree := .node b ss8
      have pp : Plain a z probe := plain_probe hab (fun u hu => by
        rcases parts8 _ hu with ⟨_,ms,rfl,w⟩ | ok
        · have := (forest_size ss8).2 _ hu; simp only [T.size,w] at this; omega
        · exact ok)
      obtain ⟨C,cr,cw⟩ := probe_children sz mz probe pp (by change 1+T.sizeL ss8 ≤ 4; omega)
      let single := decide (d = a ∧ e = a ∧ 3 ≤ ss8.length)
      have views : ∀ t ∈ ws, Nonempty (MarkedView (Plain a z) (Token a z) (fun t => Token a z t ∨ Monochrome t ∨ (Plain a z t ∧ ¬ T.Emb probe t)) b (UniformForest single e) t) := by
        intro t ht
        rcases later t (List.mem_cons_of_mem _ ht) with free | tip | ⟨us,n,fs,rfl,hp,tn,all⟩
        · exact ⟨.free free⟩
        · exact ⟨.tip tip⟩
        · by_cases only : ∀ t ∈ fs, Monochrome t
          · exact ⟨.branch n fs hp tn (fun t hm => .inr (.inl (only t hm)))⟩
          push Not at only
          obtain ⟨u,hu,mixed⟩ := only
          obtain ⟨ls,reorder⟩ := split_child hu
          have order := hp.trans (reorder.cons n)
          have mono (y) (hy : y ∈ ls) : Monochrome y := by
            by_contra hyn
            obtain ⟨rest,py⟩ := split_child hy
            have hue : T.Emb (T.leaf d) u := Classical.byContradiction fun hh => mixed ⟨d,hh⟩
            have hye : T.Emb (T.leaf e) y := Classical.byContradiction fun hh => hyn ⟨e,hh⟩
            exact h7 _ (List.mem_cons_of_mem _ ht) (root_perm_hig perm (order.trans ((py.cons u).cons n))
              (.keep (tokens _ _ tm tn) (.keep hue (.keep hye (.nil rest)))))
          rcases all _ hu with tok | body
          · refine ⟨.branch n (u::ls) order tn ?_⟩
            intro w hw
            rcases List.mem_cons.1 hw with rfl | hw
            · exact .inl tok
            · exact .inr (.inl (mono w hw))
          · by_cases embeds : T.Emb probe u
            · have goodKids (y) (hy : y ∈ ls) : ¬ T.Emb (edge a a) y :=
                (after_down (valid (.node b us) (by simp [ht])).1 (order.mem_iff.mpr (by simp [hy]))).1.1
              exact ⟨.body n u ls order tn body (uniform_after_eighth perm p8 order (tokens _ _ tm tm8)
                (tokens _ _ tm tn) (tokens _ _ tm8 tn) (h7 _ (by simp)) (h7 _ (List.mem_cons_of_mem _ ht))
                (h8 _ ht) bd mixed (child_emb embeds _ _ rfl) goodKids)⟩
            · refine ⟨.branch n (u::ls) order tn ?_⟩
              intro y hy
              rcases List.mem_cons.1 hy with rfl | hy
              · exact .inr (.inr ⟨body,embeds⟩)
              · exact .inr (.inl (mono _ hy))
      have upper := uniform_view_length single e A C rh cr cw tokens (by decide : 8 ≤ 12) last views
      refine ⟨upper,.inr sev,?_⟩
      by_cases mode : d = a ∧ e = a ∧ 3 ≤ ss8.length
      · obtain ⟨hd,he,many⟩ := mode
        subst d; subst e
        have avoid : ¬ HigI T.Emb [T.leaf a,T.leaf a] ss8 := fun h =>
          h7 _ (by simp) (root_perm_hig perm p8 (.keep (tokens _ _ tm tm8) h))
        obtain ⟨c,pc⟩ := three_leaf_colours hab many bd avoid
        exact .inr ⟨cs,m,cs8,m8,c,ws,rfl,perm,tm,rfl,p8.trans (pc.cons m8),tm8⟩
      · have off : single = false := decide_eq_false mode
        rw [off] at views
        exact .inl (show ws.length+8 < flatBound from flat_view_length e A C rh cr cw tokens (by decide : 8 ≤ 12) last views)

theorem chain_length_cases {a b : Fin 2} {z : Tree} {ds : List Tree} {v : Tree} {vs : List Tree}
    (hab : b ≠ a) (hw : T.sizeL ds = 3) (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    (hb : BadWL 5 (.node b [.node b [.node a ds]] :: v :: vs)) (mark : HasInternalCut a 3 v)
    (valid : ∀ t ∈ .node b [.node b [.node a ds]] :: v :: vs, AfterUnary a z t ∧ StrictCuts a 4 t) :
    vs.length+7 < forestBound ∧ (vs.length+7 < nestedSix ∨ SeventhFork a b z v) := by
  have h := chain_length_eighth hab hw sz mz hb mark valid
  exact ⟨h.1,h.2.1⟩

theorem chain_length {a b : Fin 2} {z : Tree} {ds : List Tree} {v : Tree} {vs : List Tree}
    (hab : b ≠ a) (hw : T.sizeL ds = 3) (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    (hb : BadWL 5 (.node b [.node b [.node a ds]] :: v :: vs)) (mark : HasInternalCut a 3 v)
    (valid : ∀ t ∈ .node b [.node b [.node a ds]] :: v :: vs, AfterUnary a z t ∧ StrictCuts a 4 t) :
    vs.length+7 < forestCeiling :=
  (chain_length_cases hab hw sz mz hb mark valid).1.trans_le forest_bound_le_ceiling

end TreeLean.GapOne.Layers
