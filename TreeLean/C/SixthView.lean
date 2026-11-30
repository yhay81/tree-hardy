import TreeLean.C.SixthForest
import TreeLean.C.SixthSeed

namespace TreeLean.GapOne.Layers
open C C.OneLabel Ordinal OrdinaryDiagonal

abbrev unitName := Nm.prodL []
abbrev unitCode : C.U := T.leaf 0

/-- A small child alphabet may itself be the residual of a short tree. -/
structure ChildAlphabet (P : Tree → Prop) where
  name : Nm
  code : Tree → C.U
  small : ∀ t, (code t).size ≤ 144*t.size
  mem : ∀ t, P t → C.mem name (code t)
  reflect : ∀ s t, P s → P t → le name (code s) (code t) → T.Emb s t

def Monochrome (t : Tree) := ∃ d : Fin 2, ¬ T.Emb (T.leaf d) t

noncomputable def monoAlphabet : ChildAlphabet Monochrome := by
  classical
  let tag := fun t : Tree => if T.Emb (T.leaf 0) t then 1 else 0
  let code := fun t : Tree => T.node (tag t) [enc (erase t)]
  refine ⟨.sumL [pureName,pureName],code,?_,?_,?_⟩
  · intro t; have := T.size_pos t; simp [code,T.size,T.sizeL,size_enc,erase,size_map]; omega
  · intro t _
    simp only [code,tag]; split <;> rw [mem_sumL] <;> exact mem_enc _
  · intro s t hs ht h
    have hh := (le_sumL _ _ _ _ _).1 h
    obtain ⟨d,hd⟩ := hs; obtain ⟨e,he⟩ := ht
    have agree : d = e := by
      fin_cases d <;> fin_cases e <;> try rfl
      all_goals
        obtain ⟨p,ps⟩ := s; obtain ⟨q,qs⟩ := t
        have hp := T.ne_root hd; have hq := T.ne_root he
        fin_cases p <;> fin_cases q <;> simp_all [tag,T.emb_leaf_root]
    subst e
    have core : le pureName (enc (erase s)) (enc (erase t)) := by
      have hh' := hh.2
      dsimp [tag] at hh'; split at hh' <;> exact hh'
    have lift := emb_map (fun _ : Fin 1 => d.rev) (emb_of_leT_enc core _ _ rfl rfl)
    rwa [restore d s hd,restore d t he] at lift

theorem mono_small_rank : FiniteLeaf.rank monoAlphabet.name < (leafIndex 1).repr := by
  rw [leafIndex_repr]
  change naddL [FiniteLeaf.rank pureName,FiniteLeaf.rank pureName] < _
  apply naddL_lt_fix (levelBase_eps 0 (↑(1:ℕ):Ordinal.{0})); simpa using pure_below (by decide : 0 < 1)

def Token (a : Fin 2) (z t : Tree) := AfterUnary a z t ∧ ∃ ds, t = .node a ds ∧ T.sizeL ds = 3
abbrev Plain (a : Fin 2) (z : Tree) := allowed a z (fun w => w < 3)

def plainAlphabet {a z} (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z) : SmallCode (Plain a z) :=
  colourCode a z sz mz _ 3 (by decide) (fun j => min j 2) (by intro; omega) (by intro; omega)

theorem token_reflect {a z} (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z) {s t : Tree}
    (hs : Token a z s) (ht : Token a z t) : T.Emb s t := by
  obtain ⟨gs,cs,rfl,ws⟩ := hs; obtain ⟨gt,ds,rfl,wt⟩ := ht
  exact after_linear sz mz gs gt (by omega)

structure ForestAlphabet (Y : List Tree → Prop) where
  name : Nm
  code : List Tree → C.U
  small : ∀ fs, (code fs).size ≤ 4+145*T.sizeL fs
  mem : ∀ fs, Y fs → C.mem name (code fs)
  reflect : ∀ fs gs, Y fs → Y gs → le name (code fs) (code gs) → HigI T.Emb fs gs

/-- The lower coordinate can also mark an unwrapped tree. A forest-bearing
tree cannot be embedded in that special value in the coordinate order. -/
structure ForestWithFree (Y : List Tree → Prop) extends ForestAlphabet Y where
  free : C.U
  free_mem : C.mem name free
  free_size : free.size ≤ 4
  no_free : ∀ fs, Y fs → ¬ le name (code fs) free

inductive MarkedView (H M X : Tree → Prop) (b : Fin 2) (Y : List Tree → Prop) : Tree → Type
  | free {t} : H t → MarkedView H M X b Y t
  | tip {t} : M t → MarkedView H M X b Y t
  | branch {cs} (m : Tree) (fs : List Tree) : cs.Perm (m::fs) → M m → (∀ u ∈ fs, X u) →
      MarkedView H M X b Y (.node b cs)
  | body {cs} (m u : Tree) (fs : List Tree) : cs.Perm (m::u::fs) → M m → H u → Y fs →
      MarkedView H M X b Y (.node b cs)

private structure Packet where
  pair : Bool
  hi : C.U
  lo : C.U
  single : C.U

private def packet {H M X Y b t} (A : SmallCode H) (B : ChildAlphabet X) (m : ForestWithFree Y) :
    MarkedView H M X b Y t → Packet
  | .free _ => ⟨true,A.code t,m.free,unitCode⟩
  | .tip _ => ⟨false,unitCode,unitCode,.node 0 [unitCode]⟩
  | .branch _ fs _ _ _ => ⟨false,unitCode,unitCode,.node 1 [chain (fs.map B.code)]⟩
  | .body _ u fs _ _ _ _ => ⟨true,A.code u,m.code fs,unitCode⟩

private abbrev frame (N : Nm) := Nm.sumL [unitName,wordN N]

private theorem packet_cost {H M X Y b t} (A : SmallCode H) (B : ChildAlphabet X) (m : ForestWithFree Y)
    (v : MarkedView H M X b Y t) :
    let p := packet A B m v
    p.hi.size ≤ 1024*t.size ∧ p.lo.size ≤ 1024*t.size ∧ p.single.size ≤ 1024*t.size := by
  have pos := T.size_pos t
  cases v with
  | free => have := A.small t; have := m.free_size; simp [packet,unitCode,T.leaf,T.size,T.sizeL]; omega
  | tip => simp [packet,unitCode,T.leaf,T.size,T.sizeL]; omega
  | branch m' fs perm _ _ =>
    have h := forest_size_bound B.small fs; have hp := sizeL_perm perm
    simp only [T.sizeL] at hp
    simp only [packet,unitCode,T.leaf,T.size,T.sizeL]; omega
  | body m' u fs perm _ _ _ =>
    have h := m.small fs; have hp := sizeL_perm perm; have hi := A.small u
    simp only [T.sizeL] at hp
    simp only [packet,unitCode,T.leaf,T.size,T.sizeL]; omega

private theorem packet_mem {H M X Y b t} (A : SmallCode H) (B : ChildAlphabet X) (m : ForestWithFree Y)
    (v : MarkedView H M X b Y t) :
    let p := packet A B m v
    (p.pair = true → mem A.name p.hi ∧ mem m.name p.lo) ∧
    (p.pair ≠ true → mem (frame B.name) p.single) := by
  have word {Y : Tree → Prop} (B : ChildAlphabet Y) (fs : List Tree) (all : ∀ t ∈ fs, Y t) :
      mem (frame B.name) (.node 1 [chain (fs.map B.code)]) := by
    rw [mem_sumL]; apply mem_chain
    intro u hu; obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hu; exact B.mem _ (all _ hw)
  have zero (N) : mem (frame N) (.node 0 [unitCode]) := (mem_sumL ..).2 ⟨rfl,trivial⟩
  cases v with
  | free hh => exact ⟨fun _ => ⟨A.mem _ hh,m.free_mem⟩,by simp [packet]⟩
  | tip => exact ⟨by simp [packet],fun _ => zero _⟩
  | branch _ _ _ _ all => exact ⟨by simp [packet],fun _ => word _ _ all⟩
  | body _ _ _ _ _ hh all => exact ⟨fun _ => ⟨A.mem _ hh,m.mem _ all⟩,by simp [packet]⟩

private theorem packet_reflect {H M X Y b s t} (A : SmallCode H) (B : ChildAlphabet X) (m : ForestWithFree Y)
    (tokens : ∀ s t, M s → M t → T.Emb s t) (vs : MarkedView H M X b Y s) (vt : MarkedView H M X b Y t) :
    let p := packet A B m vs
    let q := packet A B m vt
    (p.pair = true → q.pair = true → le A.name p.hi q.hi → le m.name p.lo q.lo → T.Emb s t) ∧
    (p.pair ≠ true → q.pair ≠ true → le (frame B.name) p.single q.single → T.Emb s t) := by
  have trivialLe : le unitName unitCode unitCode := trivial
  cases vs <;> cases vt <;> simp [packet,frame,le_sumL,leL,trivialLe]
  · intro h _; exact A.reflect _ _ ‹_› ‹_› h
  · intro h _
    apply T.Emb.sub _ (A.reflect _ _ ‹_› ‹_› h)
    rename_i perm _ _ _ _
    exact perm.mem_iff.mpr (by simp)
  · exact tokens _ _ ‹_› ‹_›
  · intro h
    apply root_perm_hig ‹_› ‹_›
    apply HigI.keep (tokens _ _ ‹_› ‹_›)
    apply forest_reflect h
    exact fun u hu w hw => B.reflect _ _ (by solve_by_elim) (by solve_by_elim)
  · intro _ bad; exact (m.no_free _ ‹_› bad).elim
  · intro hi hl
    apply root_perm_hig ‹_› ‹_›
    apply HigI.keep (tokens _ _ ‹_› ‹_›)
    apply HigI.keep (A.reflect _ _ ‹_› ‹_› hi)
    exact m.reflect _ _ ‹_› ‹_› hl

theorem view_product {H M X Y b} (A : SmallCode H) (B : ChildAlphabet X)
    (m : ForestWithFree Y) (rh : FiniteLeaf.rank A.name ≤ (leafIndex 3).repr) (rs : FiniteLeaf.rank B.name < (leafIndex 3).repr)
    (width : nameSize B.name ≤ stepBudget 256 64 + 64)
    (tokens : ∀ s t, M s → M t → T.Emb s t) {xs : List Tree}
    (views : ∀ t ∈ xs, Nonempty (MarkedView H M X b Y t)) (lw : nameSize m.name ≤ 128) :
    ∃ P : PairCover xs seedInput, FiniteLeaf.rank P.H ≤ (leafIndex 3).repr ∧
      FiniteLeaf.rank P.S < (leafIndex 3).repr ∧ P.L = m.name := by
  classical
  let pkt := fun t => if h : t ∈ xs then packet A B m (Classical.choice (views t h))
    else ⟨false,unitCode,unitCode,unitCode⟩
  have hpk {t} (ht : t ∈ xs) : pkt t = packet A B m (Classical.choice (views t ht)) := dif_pos ht
  have room := seed_room
  let L := m.name
  let S := frame B.name
  have sw : nameSize S ≤ seedInput := by
    change nameSize (frame B.name) ≤ _
    simp [frame,unitName,wordN,nameSize,namesSize] at *; omega
  let P : PairCover xs seedInput := {
    H := A.name, L := L, S := S
    pair := fun t => (pkt t).pair = true
    hi := fun t => (pkt t).hi, lo := fun t => (pkt t).lo, single := fun t => (pkt t).single
    widths := ⟨A.weight.trans (by omega),lw.trans (by omega),sw⟩
    cost := by
      intro t; have big := Nat.mul_le_mul_right t.size (by omega : 1024 ≤ seedInput)
      by_cases ht : t ∈ xs
      · rw [hpk ht]; obtain ⟨h1,h2,h3⟩ := packet_cost A B m (Classical.choice (views t ht))
        exact ⟨h1.trans big,h2.trans big,h3.trans big⟩
      · have := T.size_pos t; simp [pkt,ht,unitCode,T.leaf,T.size,T.sizeL]; omega
    pair_mem := fun t ht => hpk ht ▸ (packet_mem A B m (Classical.choice (views t ht))).1
    single_mem := fun t ht => hpk ht ▸ (packet_mem A B m (Classical.choice (views t ht))).2
    pair_reflect := fun s hs t ht => hpk hs ▸ hpk ht ▸
      (packet_reflect A B m tokens (Classical.choice (views s hs)) (Classical.choice (views t ht))).1
    single_reflect := fun s hs t ht => hpk hs ▸ hpk ht ▸
      (packet_reflect A B m tokens (Classical.choice (views s hs)) (Classical.choice (views t ht))).2 }
  have below {Y d} (h : FiniteLeaf.rank Y < (leafIndex d).repr) : FiniteLeaf.rank (frame Y) < (leafIndex d).repr := by
    rw [leafIndex_repr] at h ⊢
    have fix := levelBase_eps 0 (d:Ordinal.{0})
    have h1 := one_lt_of_fix fix
    have hw : FiniteLeaf.rank (wordN Y) < levelBase 1 d := by
      rw [FiniteLeaf.rank_word,FiniteLeaf.treeRank_zero]; apply zero_tree_below; simpa using And.intro h1 h
    change naddL [FiniteLeaf.rank unitName,FiniteLeaf.rank (wordN Y)] < _
    apply naddL_lt_fix fix; simpa [unitName,FiniteLeaf.rank_prod,FiniteLeaf.ranks,naddL] using And.intro h1 hw
  exact ⟨P,rh,below rs,rfl⟩

/-- Without a forest-bearing case the low coordinate has one possible value. -/
theorem no_forest_view_length {H M X b} (A : SmallCode H) (B : ChildAlphabet X)
    (rh : FiniteLeaf.rank A.name ≤ (leafIndex 3).repr) (rs : FiniteLeaf.rank B.name < (leafIndex 3).repr)
    (width : nameSize B.name ≤ stepBudget 256 64 + 64) (tokens : ∀ s t, M s → M t → T.Emb s t)
    {xs : List Tree} {k : ℕ} (hk : k ≤ 12) (hb : BadWL k xs)
    (views : ∀ t ∈ xs, Nonempty (MarkedView H M X b (fun _ => False) t)) :
    xs.length+k < nestedSix := by
  let m : ForestWithFree (fun _ => False) := {
    name := unitName, code := fun _ => unitCode, small := by intro fs; change 1 ≤ 4+_; omega
    mem := fun _ _ => ⟨rfl,trivial⟩, reflect := fun _ _ h => h.elim
    free := unitCode, free_mem := ⟨rfl,trivial⟩, free_size := by decide, no_free := fun _ h => h.elim }
  obtain ⟨P,ph,ps,pl⟩ := view_product A B m rh rs width tokens views (by change nameSize unitName ≤ 128; decide)
  have val : VT.one.repr = FiniteLeaf.rank P.L := by
    rw [pl,repr_one1]; change 1 = FiniteLeaf.rank (.prodL []); simp [FiniteLeaf.rank_prod,FiniteLeaf.ranks,naddL]
  have rl : FiniteLeaf.rank P.L < (leafIndex 1).repr := by
    rw [← val,repr_one1,leafIndex_repr]; exact one_lt_of_fix (levelBase_eps 0 _)
  let p := pre (leafIndex 3) VT.one
  have np : NF p := SumExpansion.nf_succ_phi (leafIndex_nf 3) rfl (repr_phi_pos ..)
  obtain ⟨s,ns,_,_,zs,ss,ps',_⟩ := nf_succ_exists p np
  have room := seed_room
  have h := product_length_bounds (by omega) (by omega) hb P ph ps rl VT.one NF_one1 val s ns zs ss ps'
  exact h.2.trans_le unmarked_bound_le_nested

end TreeLean.GapOne.Layers
