import TreeLean.C.SmallMono
import TreeLean.C.NaturalCuts

/-! Quantitative bounds after the second tree is a chain. At a monochromatic
cut, a small prohibition leaves paths or stars. After a same-colour chain
and a binary fork, the cut has an optional monochromatic child. -/

namespace TreeLean.GapOne.Layers
open C OrdinaryDiagonal Ordinal

theorem avoids_child {d cs c} {z : Tree} (h : ¬ T.Emb z (.node d cs)) (hc : c ∈ cs) :
    ¬ T.Emb z c := fun he => h (.sub hc he)

theorem no_below {a b : Fin 2} {cs : List Tree} (h : ¬ T.Emb (edge a b) (.node a cs))
    {u} (hu : u ∈ cs) : ¬ T.Emb (T.leaf b) u := fun he => h (edge_root.2 ⟨_,hu,he⟩)

private theorem mono_cut {a b : Fin 2} (hab : a ≠ b) {cs : List Tree}
    (h : ¬ T.Emb (edge a b) (.node a cs)) : ¬ T.Emb (T.leaf b) (.node a cs) := by
  intro he
  cases he with
  | sub hm he => exact no_below h hm he
  | root => exact hab rfl

private theorem unmap {a : Fin 2} {s t : Tree} (hs : ¬ T.Emb (T.leaf a) s) (ht : ¬ T.Emb (T.leaf a) t)
    (he : T.Emb (erase s) (erase t)) : T.Emb s t := by
  have h := emb_map (fun _ : Fin 1 => a.rev) he
  rwa [restore a s hs,restore a t ht] at h

private theorem compare_mono {a : Fin 2} {z s t : Tree} (hz : z.size ≤ 3)
    (mz : ¬ T.Emb (T.leaf a) z) (ms : ¬ T.Emb (T.leaf a) s) (mt : ¬ T.Emb (T.leaf a) t)
    (hs : ¬ T.Emb z s) (ht : ¬ T.Emb z t) (hle : s.size ≤ t.size) : T.Emb s t := by
  apply unmap ms mt
  exact small_mono_compare (erase z) (by simpa [erase,size_map] using hz)
    (fun h => hs (unmap mz ms h)) (fun h => ht (unmap mz mt h)) (by simpa [erase,size_map] using hle)

theorem unary {a : Fin 2} {x y : Tree} {ds : List Tree} (hy : y ∈ ds) (he : T.Emb x y) :
    T.Emb (.node a [x]) (.node a ds) := by
  obtain ⟨i,rfl⟩ := List.get_of_mem hy
  exact .root _ _ _ (fun _ => i) (fun x y _ => (Fin.eq_zero x).trans (Fin.eq_zero y).symm)
    (fun j => by obtain rfl := Fin.eq_zero j; exact he)

private theorem six_small : 6 < (fghS canFS (leafIndex 3))^[2] 6 :=
  (canonical_infl (leafIndex 3) (leafIndex_nf 3) 6 (by decide)).trans (canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 1 ≤ 2))

/-- For a mixed second chain, a third tree rooted at its cut colour is monochromatic.
Avoiding it makes every later cut comparable by its size. -/
theorem mixed_root_bound {a b : Fin 2} {cs : List Tree} {ys : List Tree} (hab : a ≠ b)
    (hb : BadWL 1 (edge a b :: .node a cs :: ys)) : ys.length+3 < (fghS canFS (leafIndex 3))^[2] 6 := by
  obtain ⟨hd,ha⟩ := peel hb
  obtain ⟨ht,hz⟩ := peel hd
  have mz := mono_cut hab (ha (.node a cs) (by simp))
  cases ys with
  | nil => exact lt_of_le_of_lt (by decide) six_small
  | cons v vs =>
    let P := fun t : Tree => ¬ T.Emb (edge a b) t ∧ ¬ T.Emb (.node a cs) t
    have h := tail_of_linear_cuts 3 (by decide) a P (fun h hc => ⟨avoids_child h.1 hc,avoids_child h.2 hc⟩)
      (fun hs ht h => compare_mono (hd.size_le 0 (by simp)) mz (mono_cut hab hs.1)
        (mono_cut hab ht.1) hs.2 ht.2 (by simp only [T.size]; omega)) (by decide) (cutRoom_of_size ((ht.size_le 0 (by simp)).trans (by decide))) ht
      (fun u hu => ⟨ha u (List.mem_cons_of_mem _ hu),hz u hu⟩)
    simp only [List.length_cons]; omega

theorem mixed_chain_bound {a b : Fin 2} (hab : a ≠ b) {ys : List Tree}
    (hb : BadWL 1 (edge a b :: ys)) : ys.length+2 < (fghS canFS (leafIndex 3))^[2] 6 := by
  cases ys with
  | nil => exact lt_of_le_of_lt (by decide) six_small
  | cons t ys =>
    obtain ⟨d,cs⟩ := t
    by_cases hd : d = a
    · subst d; simpa only [List.length_cons,Nat.add_assoc] using mixed_root_bound hab hb
    · simpa only [List.length_cons,Nat.add_assoc] using other_root_bound hd hb

private theorem children_leaves {a : Fin 2} {x : Tree} (hx : x.size ≤ 2)
    (mx : ¬ T.Emb (T.leaf a) x) {cs : List Tree} (h : ¬ T.Emb (edge a a) (.node a cs))
    (hz : ¬ T.Emb (.node a [x]) (.node a cs)) : ∀ u ∈ cs, u = T.leaf a.rev := by
  intro u hu
  have mu := no_below h hu
  apply other_leaf _ mu
  by_contra! big
  apply hz (unary hu ?_)
  apply unmap mx mu
  have xsz : (erase x).size ≤ 2 := by simpa [erase,size_map] using hx
  have usz : 1 < (erase u).size := by simpa [erase,size_map] using big
  generalize erase x = p at *
  generalize erase u = q at *
  obtain ⟨d,ds⟩ := q; obtain rfl := Fin.eq_zero d
  cases ds with
  | nil => simp [T.size,T.sizeL] at usz
  | cons v vs =>
    rcases second_shapes xsz with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,j,hn,_⟩
    · obtain rfl := Fin.eq_zero k; exact T.emb_leaf_root _ _
    · obtain rfl := Fin.eq_zero k
      refine .root _ _ _ (fun _ => 0) (fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm) ?_
      intro i; obtain rfl := Fin.eq_zero i
      obtain ⟨c,cs⟩ := v; obtain rfl := Fin.eq_zero c; exact T.emb_leaf_root _ _
    · exact (hn (Subsingleton.elim ..)).elim

private theorem same_unary_bound {a : Fin 2} {x : Tree} {ys : List Tree}
    (hb : BadWL 1 (edge a a :: .node a [x] :: ys)) : ys.length+3 < (fghS canFS (leafIndex 3))^[2] 6 := by
  obtain ⟨hd,ha⟩ := peel hb
  obtain ⟨ht,hz⟩ := peel hd
  have mx := no_below (ha _ (by simp)) (by simp : x ∈ [x])
  have hx : x.size ≤ 2 := by have := hd.size_le 0 (by simp); simp [T.size,T.sizeL] at this; omega
  cases ys with
  | nil => exact lt_of_le_of_lt (by decide) six_small
  | cons v vs =>
    let P := fun t : Tree => ¬ T.Emb (edge a a) t ∧ ¬ T.Emb (.node a [x]) t
    have sz (cs : List Tree) (hs : ∀ c ∈ cs, c = T.leaf a.rev) : T.sizeL cs = cs.length := by
      induction cs with
      | nil => rfl
      | cons u us ih =>
        have h1 := hs u (by simp)
        have h2 := ih (fun w hw => hs w (by simp [hw]))
        simp [T.sizeL,h1,h2,T.leaf,T.size,Nat.add_comm]
    have linear {cs ds : List Tree} (hs : P (.node a cs)) (ht : P (.node a ds))
        (hle : T.sizeL cs ≤ T.sizeL ds) : T.Emb (.node a cs) (.node a ds) := by
      have hcs := children_leaves hx mx hs.1 hs.2
      have hds := children_leaves hx mx ht.1 ht.2
      rw [sz _ hcs,sz _ hds] at hle
      exact .root _ _ _ (Fin.castLE hle) (Fin.castLE_injective _) fun i => by
        rw [hcs _ (List.get_mem ..),hds _ (List.get_mem ..)]; exact T.emb_leaf_root _ _
    have HH := tail_of_linear_cuts 3 (by decide) a P (fun h hc => ⟨avoids_child h.1 hc,avoids_child h.2 hc⟩)
      linear (by decide) (cutRoom_of_size ((ht.size_le 0 (by simp)).trans (by decide))) ht (fun u hu => ⟨ha u (List.mem_cons_of_mem _ hu),hz u hu⟩)
    simp only [List.length_cons]; omega

private theorem standard_bound (a b : Fin 2) {k : ℕ} {t : Tree} {ys : List Tree}
    (hk : k+1 ≤ 4) (hb : BadWL k (t::ys)) (hr : SmallReady a (labelName a b) (label a b) t)
    (href : ∀ v ∈ t::ys, ∀ w ∈ t::ys, le (outer (labelName a b)) (code a b v) (code a b w) → T.Emb v w) :
    ys.length+5 < (fghS canFS (leafIndex 3))^[2] 6 :=
  lt_of_le_of_lt (by omega : ys.length+5 ≤ ys.length+12) <| tail_of_finite_cuts 3 (by decide) (label_below (by decide) a b) (by unfold labelName; split <;> decide)
    (label_mem a b) (fun v => (code_size a b v).trans (by omega)) (by omega) hb (cutRoom_of_size ((hb.size_le 0 (by simp)).trans (by omega))) hr href

/-- The only fifth trees whose terminal cuts exceed the three-label estimate.
The two alternatives use all five available vertices. -/
def LargeFifth (a : Fin 2) (t : Tree) : Prop :=
  (∃ x, t = .node a [x] ∧ x.size = 4) ∨
    ∃ b x, b ≠ a ∧ t = .node b [.node a [x]] ∧ x.size = 3

abbrev AfterUnary (a : Fin 2) (z t : Tree) := ForkFree a t ∧ ¬ T.Emb (.node a [z]) t

theorem after_down {a z b cs u} (h : AfterUnary a z (.node b cs)) (hu : u ∈ cs) :
    AfterUnary a z u := ⟨⟨avoids_child h.1.1 hu,avoids_child h.1.2 hu⟩,avoids_child h.2 hu⟩

theorem after_linear {a : Fin 2} {z : Tree} (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    {cs ds : List Tree} (hs : AfterUnary a z (.node a cs)) (ht : AfterUnary a z (.node a ds))
    (hle : T.sizeL cs ≤ T.sizeL ds) : T.Emb (.node a cs) (.node a ds) := by
  have hcs := fork_arity hs.1
  have hds := fork_arity ht.1
  rcases cs with _ | ⟨u,us⟩
  · exact T.emb_leaf_root _ _
  obtain rfl : us = [] := by simpa using hcs
  rcases ds with _ | ⟨w,ws⟩
  · have := T.size_pos u; simp [T.sizeL] at hle; omega
  obtain rfl : ws = [] := by simpa using hds
  exact unary (by simp : w ∈ [w]) (compare_mono sz mz
    (no_below hs.1.1 (by simp)) (no_below ht.1.1 (by simp))
    (fun h => hs.2 (unary (by simp) h)) (fun h => ht.2 (unary (by simp) h)) (by simpa [T.sizeL] using hle))

private theorem fork_unary_length {a : Fin 2} {z v : Tree} {vs : List Tree}
    (d : ℕ) (hd : 3 ≤ d) (room : CutRoom a d v)
    (hb : BadWL 3 (.node a [z] :: v :: vs))
    (valid : ∀ t ∈ .node a [z] :: v :: vs, ForkFree a t) :
    vs.length+5 < (fghS canFS (leafIndex d))^[2] 6 := by
  have vf := valid (.node a [z]) (by simp)
  have sz : z.size ≤ 3 := by have := hb.size_le 0 (by simp); simp [T.size,T.sizeL] at this; omega
  have mz := no_below vf.1 (by simp : z ∈ [z])
  obtain ⟨ht,ha⟩ := peel hb
  apply lt_of_le_of_lt (by omega : vs.length+5 ≤ vs.length+12)
  exact tail_of_linear_cuts d hd a (AfterUnary a z) after_down (after_linear sz mz)
    (by decide) room ht (fun w hw => ⟨valid w (List.mem_cons_of_mem _ hw),ha _ hw⟩)

private abbrev optName := Nm.sumL [.prodL [],pureName]
private def optLabel : List Tree → C.U
  | [] => .node 0 [T.leaf 0]
  | x::_ => .node 1 [enc (erase x)]

private theorem opt_mem (cs : List Tree) : mem optName (optLabel cs) := by
  cases cs with
  | nil => exact ⟨_,rfl,by trivial⟩
  | cons x _ => exact ⟨_,rfl,mem_enc (erase x)⟩

private theorem opt_reflect (a : Fin 2) {s t : Tree} (hs : ForkFree a s) (ht : ForkFree a t)
    (h : le (outer optName) (paint a optLabel s) (paint a optLabel t)) : T.Emb s t := by
  apply paint_reflect_of a optLabel optName (ForkFree a)
    (fun h hc => ⟨avoids_child h.1 hc,avoids_child h.2 hc⟩) _ h s t hs ht rfl rfl
  intro cs ds hx hy hle
  have lc := fork_arity hx; have ld := fork_arity hy
  rcases cs with _ | ⟨x,cs⟩
  · exact T.emb_leaf_root _ _
  obtain rfl : cs = [] := by simpa using lc
  rcases ds with _ | ⟨y,ds⟩
  · exact (Nat.one_ne_zero hle.1).elim
  obtain rfl : ds = [] := by simpa using ld
  have he := emb_of_leT_enc hle.2 (erase x) (erase y) rfl rfl
  exact unary (by simp) (unmap (no_below hx.1 (by simp)) (no_below hy.1 (by simp)) he)

private theorem opt_ready (a : Fin 2) (x : Tree) (hs : x.size ≤ 2) :
    SmallReady a optName optLabel (.node a [x]) := by
  obtain ⟨d,cs⟩ := x
  have hd := (show ∀ d : Fin 2, d ≠ d.rev by decide) d
  have good : C.Good pureName (enc (erase (.node d cs))) (.prodL []) (fun _ => T.leaf 0) := by
    simpa only [labelName,label,if_neg hd] using (finite_cut_good (b := d.rev) hs)
  have full := good_sumL (Bs := [.prodL [],pureName]) (i := 1) (by decide) good
  refine .cut _ ⟨_,_,full,small_eSum _ (fun u => by have := T.size_pos u; change 1+2 ≤ _; omega),?_,by decide⟩
  have h2 : FiniteLeaf.rank (.sumL [Nm.prodL [],Nm.prodL []]) = 2 := by
    simp [FiniteLeaf.rank_sum,FiniteLeaf.ranks,FiniteLeaf.rank_prod,naddL,nadd_zero,nadd_one,one_add_one_eq_two]
  change FiniteLeaf.rank (.sumL [Nm.prodL [],Nm.prodL []]) ≤ _
  rw [h2]; exact_mod_cast le_max_left 2 (T.sizeL [T.node d cs])

private theorem fork_optional {a : Fin 2} {t : Tree} {ys : List Tree}
    (hb : BadWL 3 (t :: ys)) (valid : ∀ v ∈ t :: ys, ForkFree a v)
    (ready : SmallReady a optName optLabel t) :
    ys.length+4 < (fghS canFS (leafIndex 3))^[2] 6 := by
  have hA : FiniteLeaf.rank optName < levelBase 1 3 := by
    rw [FiniteLeaf.rank_sum]; apply naddL_lt_fix (levelBase_eps 0 3)
    simpa [FiniteLeaf.ranks,FiniteLeaf.rank_prod,naddL,one_lt_of_fix (levelBase_eps 0 3)] using (pure_below (d := 3) (by decide))
  have small (ds : List Tree) : (optLabel ds).size+1 ≤ 16*(T.node a ds).size := by
    cases ds <;> simp [optLabel,T.size,T.sizeL,OneLabel.size_enc,erase,size_map] <;> omega
  have h := tail_of_finite_cuts 3 (by decide) hA (by decide) opt_mem (paint_size a _ small) (by decide) hb (cutRoom_of_size (hb.size_le 0 (by simp))) ready
    (fun v hv w hw => opt_reflect a (valid v hv) (valid w hw))
  omega

private theorem only_child {cs : List Tree} {x : Tree} (hx : x ∈ cs) (hs : T.sizeL cs ≤ x.size) :
    cs = [x] := by
  cases cs with
  | nil => simp at hx
  | cons v vs =>
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain rfl : vs = [] := List.length_eq_zero_iff.mp (by have := (forest_size vs).1; simp [T.sizeL] at hs; omega)
      rfl
    · have := (forest_size vs).2 _ hx; have := T.size_pos v; simp only [T.sizeL] at hs; omega

private theorem largeFifth_of_no_room {a : Fin 2} {t : Tree} (hf : ForkFree a t) (hs : t.size ≤ 5)
    (hn : ¬ CutRoom a 3 t) : LargeFifth a t := by
  obtain ⟨b,cs⟩ := t
  by_cases h : b = a
  · subst b
    simp [CutRoom] at hn
    have ar := fork_arity hf
    rcases cs with _ | ⟨x,cs⟩
    · simp [T.sizeL] at hn
    obtain rfl : cs = [] := by simpa using ar
    exact .inl ⟨x,rfl,by simp only [T.size,T.sizeL] at hs hn; omega⟩
  · simp only [CutRoom,if_neg h] at hn
    push Not at hn
    obtain ⟨u,hu,hn⟩ := hn
    have hbig : 3 < u.size := lt_of_not_ge fun he => hn (strictCuts_of_size a 3 u he)
    have he := (forest_size cs).2 u hu
    simp only [T.size] at hs
    obtain rfl := only_child hu (by omega)
    obtain ⟨c,ds⟩ := u
    have ha : c = a := by
      by_contra hc
      apply hn
      refine .branch _ _ hc fun w hw => strictCuts_of_size a 3 w ?_
      have := (forest_size ds).2 w hw
      simp only [T.sizeL,T.size] at hs; omega
    subst c
    have ar := fork_arity (a := a) (cs := ds)
      ⟨avoids_child hf.1 (by simp),avoids_child hf.2 (by simp)⟩
    rcases ds with _ | ⟨x,ds⟩
    · simp [T.size,T.sizeL] at hbig
    obtain rfl : ds = [] := by simpa using ar
    exact .inr ⟨b,x,h,rfl,by simp only [T.size,T.sizeL] at hs hbig; omega⟩

private theorem fork_fourth_le {bound : ℕ} (hbase : (fghS canFS (leafIndex 3))^[2] 6 ≤ bound) {a : Fin 2} {u : Tree} {ys : List Tree} (hb : BadWL 3 (u::ys))
    (unaryBound : ∀ z, z.size = 3 → u = .node a [z] → ys.length+4 ≤ bound)
    (valid : ∀ v ∈ u::ys, ForkFree a v) : ys.length+4 ≤ bound := by
  obtain ⟨d,cs⟩ := u
  by_cases hd : d = a
  · subst d
    have ar := fork_arity (valid (.node a cs) (by simp))
    rcases cs with _ | ⟨z,cs⟩
    · have h := standard_bound a a.rev (by decide) hb (finite_ready_small a a.rev (.node a []) (by simp [T.size,T.sizeL]))
        (fun v hv w hw => fork_reflect a (valid v hv) (valid w hw))
      omega
    · obtain rfl : cs = [] := by simpa using ar
      by_cases h : z.size ≤ 2
      · exact (fork_optional hb valid (opt_ready a z h)).le.trans hbase
      · apply unaryBound z _ rfl
        have := hb.size_le 0 (by simp); change (T.node a [z]).size ≤ 4 at this
        simp only [T.size,T.sizeL] at this; omega
  have hsize : (T.node d cs).size ≤ 4 := hb.size_le 0 (by simp)
  by_cases easy : ∀ v ∈ cs, SmallReady a (labelName a a.rev) (label a a.rev) v
  · have h := standard_bound a a.rev (by decide) hb (.branch _ _ hd easy)
      (fun v hv w hw => fork_reflect a (valid v hv) (valid w hw))
    omega
  push Not at easy
  obtain ⟨⟨e,es⟩,hv,he⟩ := easy
  have h3 : (T.node e es).size ≤ 3 := by have := (forest_size cs).2 _ hv; simp only [T.size] at hsize; omega
  have hgt : 2 < (T.node e es).size := lt_of_not_ge fun h => he (finite_ready_small _ _ _ h)
  obtain rfl : e = a := by by_contra hn; exact he (finite_ready_branch hn h3)
  obtain rfl := only_child hv (by simp only [T.size] at hsize; omega)
  have vf := valid (.node d [.node e es]) (by simp)
  have lc := fork_arity (a := e) (cs := es) ⟨avoids_child vf.1 (by simp),avoids_child vf.2 (by simp)⟩
  rcases es with _ | ⟨x,xs⟩
  · simp [T.size,T.sizeL] at hgt
  obtain rfl : xs = [] := by simpa using lc
  apply (fork_optional hb valid ?_).le.trans hbase
  refine .branch _ _ hd fun c hc => ?_
  obtain rfl := List.mem_singleton.mp hc
  exact opt_ready e x (by simp [T.size,T.sizeL] at h3; omega)

private theorem same_fork_le {bound : ℕ} (hbase : (fghS canFS (leafIndex 3))^[2] 6 ≤ bound) {a : Fin 2} {ys : List Tree}
    (hb : BadWL 1 (edge a a :: fork a :: ys))
    (unaryBound : ∀ (z : Tree) us, z.size = 3 → ys = .node a [z] :: us → us.length+4 ≤ bound) : ys.length+3 ≤ bound := by
  obtain ⟨hd,ha⟩ := peel hb
  obtain ⟨ht,hf⟩ := peel hd
  cases ys with
  | nil => have := six_small; simp; omega
  | cons u us =>
    exact fork_fourth_le hbase ht (fun z hz he => unaryBound z us hz (by rw [he])) (fun w hw => ⟨ha w (List.mem_cons_of_mem _ hw),hf _ hw⟩)

theorem same_chain_le {bound : ℕ} (hbase : (fghS canFS (leafIndex 3))^[2] 6 ≤ bound) (a : Fin 2) {ys : List Tree} (hb : BadWL 1 (edge a a :: ys))
    (unaryBound : ∀ (z : Tree) us, z.size = 3 → ys = fork a :: .node a [z] :: us → us.length+4 ≤ bound) :
    ys.length+2 ≤ bound := by
  obtain ⟨hd,ha⟩ := peel hb
  cases ys with
  | nil => have := six_small; simp; omega
  | cons t ys =>
    obtain ⟨d,cs⟩ := t
    by_cases he : d = a
    · subst d
      have hs : (T.node a cs).size ≤ 3 := hd.size_le 0 (by simp)
      rcases cs with _ | ⟨x,cs⟩
      · have h := standard_bound a a (by decide) hd (finite_ready_small _ _ _ (by simp [T.size,T.sizeL]))
          (fun v hv w hw => code_reflect a a (ha v hv) (ha w hw))
        simp only [List.length_cons]; omega
      rcases cs with _ | ⟨y,cs⟩
      · exact (same_unary_bound hb).le.trans hbase
      have hx := T.size_pos x; have hy := T.size_pos y
      simp only [T.size,T.sizeL] at hs
      obtain rfl : cs = [] := List.length_eq_zero_iff.mp (by have := (forest_size cs).1; omega)
      have hv := ha (.node a [x,y]) (by simp)
      have h1 := other_leaf (by omega : x.size ≤ 1) (no_below hv (by simp : x ∈ [x,y]))
      have h2 := other_leaf (by omega : y.size ≤ 1) (no_below hv (by simp : y ∈ [x,y]))
      rw [h1,h2] at hb
      apply same_fork_le hbase hb
      intro z us hz he
      apply unaryBound z us hz
      rw [h1,h2,he]; rfl
    · exact (other_root_bound he hb).le.trans hbase

theorem fork_unary_two {a : Fin 2} {z : Tree} {ys : List Tree}
    (hb : BadWL 1 (edge a a :: fork a :: .node a [z] :: ys)) :
    ys.length+4 < (fghS canFS fourIndex)^[2] 6 := by
  obtain ⟨hd,ha⟩ := peel hb
  obtain ⟨ht,hf⟩ := peel hd
  have valid : ∀ v ∈ .node a [z] :: ys, ForkFree a v :=
    fun w hw => ⟨ha w (List.mem_cons_of_mem _ hw),hf _ hw⟩
  cases ys with
  | nil => exact (by decide : 4 ≤ 6).trans_lt (six_small.trans_le (three_twice_le_four.trans four_one_le_two))
  | cons v vs =>
    have h := fork_unary_length 4 (by decide) (cutRoom_of_size
      ((ht.size_le 1 (by simp)).trans (by decide))) ht valid
    exact h

theorem same_chain_bound (a : Fin 2) {ys : List Tree} (hb : BadWL 1 (edge a a :: ys)) :
    ys.length+2 < fghS canFS innerStepIndex 6 := by
  let K := fghS canFS fourIndex
  have gain : K 6 < K^[2] 6 := canonical_infl _ four_nf (K 6)
    ((by decide : 2 ≤ 7).trans (canonical_infl _ four_nf 6 (by decide)))
  have h := same_chain_le (bound := K^[2] 6 - 1)
    (three_twice_le_four.trans (by change K 6 ≤ K^[2] 6 - 1; omega)) a hb (fun z us _ he => by
      have hz := fork_unary_two (he ▸ hb); change us.length+4 < K^[2] 6 at hz; omega)
  rw [omega_six_value]
  exact lt_of_lt_of_le (by omega : ys.length+2 < K^[2] 6)
    (canonical_iter_mono (canonical_infl _ four_nf) (by decide : 2 ≤ 6) (by decide : 2 ≤ 6))

theorem fork_unary_le_of_large_fifth {a : Fin 2} {z : Tree} {ys : List Tree} {bound : ℕ}
    (hbase : (fghS canFS (leafIndex 3))^[2] 6 ≤ bound)
    (hb : BadWL 1 (edge a a :: fork a :: .node a [z] :: ys))
    (hard : ∀ v vs, ys = v :: vs → LargeFifth a v → vs.length+5 ≤ bound) :
    ys.length+4 ≤ bound := by
  obtain ⟨hd,ha⟩ := peel hb
  obtain ⟨ht,hf⟩ := peel hd
  have valid : ∀ v ∈ .node a [z] :: ys, ForkFree a v :=
    fun w hw => ⟨ha w (List.mem_cons_of_mem _ hw),hf _ hw⟩
  cases ys with
  | nil => have := six_small; simp; omega
  | cons v vs =>
    by_cases room : CutRoom a 3 v
    · exact (fork_unary_length 3 (by decide) room ht valid).le.trans hbase
    · exact hard v vs rfl (largeFifth_of_no_room (valid v (by simp)) (ht.size_le 1 (by simp)) room)

/-- Avoiding a cut bounds the weight of every subsequent terminal strictly below its weight. -/
theorem strict_without_cut {a : Fin 2} {z c : Tree} (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    (pc : AfterUnary a z (.node a [c])) :
    ∀ t : Tree, AfterUnary a z t → ¬ T.Emb (.node a [c]) t → StrictCuts a c.size t
  | .node b cs, pt, hn => by
    by_cases he : b = a
    · subst b
      apply CutReady.cut
      exact lt_of_not_ge fun big => hn (after_linear sz mz pc pt (by simpa [T.sizeL] using big))
    · exact .branch _ _ he fun w hw => strict_without_cut sz mz pc w (after_down pt hw) (avoids_child hn hw)
termination_by t _ _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hw; simp_wf; omega

/-- For a fifth tree with the other root colour above a cut of weight three,
a later tree with that root has only small cuts. Consecutive large root cuts
have strictly decreasing weights, starting at most at five. -/
theorem fifth_with_parent {a b : Fin 2} {z c : Tree} {ys : List Tree}
    (hab : b ≠ a) (hc : c.size = 3)
    (hb : BadWL 1 (edge a a :: fork a :: .node a [z] :: .node b [.node a [c]] :: ys)) :
    ys.length+5 < (fghS canFS (leafIndex 3))^[6] 6 := by
  obtain ⟨hd,ha⟩ := peel hb
  obtain ⟨ht,hfork⟩ := peel hd
  have sz : z.size ≤ 3 := by have := ht.size_le 0 (by simp); simp [T.size,T.sizeL] at this; omega
  have mz := no_below (ha (.node a [z]) (by simp)) (by simp : z ∈ [z])
  obtain ⟨h4,hz⟩ := peel ht
  have p4 : ∀ v ∈ .node b [.node a [c]] :: ys, AfterUnary a z v := fun v hv =>
    ⟨⟨ha v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)),hfork v (List.mem_cons_of_mem _ hv)⟩,hz v hv⟩
  have pc := after_down (p4 (.node b [.node a [c]]) (by simp)) (List.mem_singleton_self (T.node a [c]))
  obtain ⟨h5,hp⟩ := peel h4
  have solve (xs : List Tree) (k : ℕ) (hk : k ≤ 7) (hx : BadWL k xs)
      (valid : ∀ w ∈ xs, AfterUnary a z w ∧ ¬ T.Emb (.node b [.node a [c]]) w)
      (cap : ∀ cs us, xs = .node a cs :: us → T.sizeL cs+k ≤ 10) :
      xs.length+k < (fghS canFS (leafIndex 3))^[6] 6 := by
    induction xs generalizing k with
    | nil =>
      have h := canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 1 ≤ 2)
      have hy := ((canonical_infl _ (leafIndex_nf 3) 6 (by decide)).trans h).trans_lt three_twice_lt_six
      exact lt_of_le_of_lt (by simpa only [List.length_nil,Nat.zero_add] using hk) hy
    | cons v vs ih =>
      by_cases room : CutRoom a 3 v
      · have h := tail_of_linear_cuts 3 (by decide) a (AfterUnary a z) after_down (after_linear sz mz)
          (by omega) room hx (fun w hw => (valid w hw).1)
        exact lt_of_le_of_lt (by simp; omega) (h.trans_le three_twice_lt_six.le)
      obtain ⟨d,cs⟩ := v
      have he : d = a := by
        by_contra hd
        have hdb : d = b := (show ∀ a b d : Fin 2, d ≠ a → b ≠ a → d = b by decide) a b d hd hab
        subst d; apply room
        simp only [CutRoom,if_neg hab]
        intro w hw
        rw [← hc]; exact strict_without_cut sz mz pc w (after_down (valid (T.node b cs) (by simp)).1 hw)
          (fun he => (valid (T.node b cs) (by simp)).2 (unary hw he))
      subst d
      have large : 3 < T.sizeL cs := by simpa [CutRoom] using room
      have hcap := cap cs vs rfl
      obtain ⟨hvs,havoid⟩ := peel hx
      have small (ds us) (h : vs = .node a ds :: us) : T.sizeL ds + (k+1) ≤ 10 := by
        have hm : T.node a ds ∈ vs := by simp [h]
        have hlt : T.sizeL ds < T.sizeL cs := lt_of_not_ge fun le =>
          havoid _ hm (after_linear sz mz (valid _ (by simp)).1 (valid _ (List.mem_cons_of_mem _ hm)).1 le)
        omega
      have := ih (k+1) (by omega) hvs (fun w hw => valid w (List.mem_cons_of_mem _ hw)) small
      simp only [List.length_cons]; omega
  apply solve ys 5 (by decide) h5 (fun w hw => ⟨p4 w (List.mem_cons_of_mem _ hw),hp w hw⟩)
  rintro cs us rfl
  have hs := h5.size_le 0 (by simp)
  simp only [List.getElem_cons_zero,T.size] at hs; omega

/-- A three-label cut anywhere from position six through position twelve
bounds the entire sequence, including the moves preceding that cut. -/
theorem early_room_after_root_cut {a : Fin 2} {z c : Tree} {ys : List Tree}
    (hb : BadWL 1 (edge a a :: fork a :: .node a [z] :: .node a [c] :: ys))
    {i : ℕ} (hi : i < ys.length) (he : i ≤ 6) (room : CutRoom a 3 ys[i]) :
    ys.length+5 < (fghS canFS (leafIndex 3))^[6] 6 := by
  obtain ⟨hd,ha⟩ := peel hb
  obtain ⟨ht,hfork⟩ := peel hd
  have sz : z.size ≤ 3 := by have := ht.size_le 0 (by simp); simp [T.size,T.sizeL] at this; omega
  have mz := no_below (ha (.node a [z]) (by simp)) (by simp : z ∈ [z])
  obtain ⟨h4,hz⟩ := peel ht
  obtain ⟨h5,_⟩ := peel h4
  have solve (j k : ℕ) (xs : List Tree) (hj : j < xs.length) (hk : k+j+1 ≤ 12)
      (hx : BadWL k xs) (good : ∀ w ∈ xs, AfterUnary a z w) (hroom : CutRoom a 3 xs[j]) :
      xs.length+k < (fghS canFS (leafIndex 3))^[6] 6 := by
    induction j generalizing k xs with
    | zero =>
      cases xs with
      | nil => simp at hj
      | cons v vs =>
        have h := tail_of_linear_cuts 3 (by decide) a (AfterUnary a z) after_down (after_linear sz mz)
          (by omega) hroom hx good
        exact lt_of_le_of_lt (by simp; omega) (h.trans_le three_twice_lt_six.le)
    | succ j ih =>
      cases xs with
      | nil => simp at hj
      | cons v vs =>
        have h := ih (k+1) vs (by simp at hj; omega) (by omega) (peel hx).1
          (fun w hw => good w (List.mem_cons_of_mem _ hw)) hroom
        simp only [List.length_cons]; omega
  exact solve i 5 ys hi (by omega) h5 (fun w hw => by
    refine ⟨⟨ha w ?_,hfork w ?_⟩,hz w ?_⟩ <;> simp [hw]) room

/-- A terminal of weight w at the first vertex of colour a along a branch. -/
inductive HasCut (a : Fin 2) (w : ℕ) : Tree → Prop
  | here (cs) : T.sizeL cs = w → HasCut a w (.node a cs)
  | child {b cs u} : b ≠ a → u ∈ cs → HasCut a w u → HasCut a w (.node b cs)

def HasInternalCut (a : Fin 2) (w : ℕ) : Tree → Prop
  | .node b cs => b ≠ a ∧ ∃ u ∈ cs, HasCut a w u

private theorem hasCut_of_boundary {a d t} (h : StrictCuts a (d+1) t) (hn : ¬ StrictCuts a d t) :
    HasCut a d t := by
  induction h with
  | cut cs hw =>
    apply HasCut.here
    have he : ¬ T.sizeL cs < d := fun h => hn (.cut _ h)
    change T.sizeL cs < d+1 at hw; omega
  | branch b cs he kids ih =>
    have missing : ¬ ∀ u ∈ cs, StrictCuts a d u := fun ok => hn (.branch _ _ he ok)
    push Not at missing
    obtain ⟨u,hu,hbad⟩ := missing
    exact .child he hu (ih u hu hbad)

theorem internal_cut_of_strict {a d v} (all : StrictCuts a (d+1) v) (hno : ¬ CutRoom a d v) :
    HasInternalCut a d v := by
  cases all with
  | cut cs h =>
    exact False.elim (hno (by simpa [CutRoom] using (show T.sizeL cs ≤ d by exact Nat.le_of_lt_succ h)))
  | branch b cs he kids =>
    simp only [CutRoom,if_neg he] at hno
    push Not at hno
    obtain ⟨u,hu,hbad⟩ := hno
    exact ⟨he,u,hu,hasCut_of_boundary (kids _ hu) hbad⟩

theorem internal_cut_of_no_room {a : Fin 2} {z c : Tree} {ys : List Tree}
    (hc : c.size = 4) (hb : BadWL 1 (edge a a :: fork a :: .node a [z] :: .node a [c] :: ys))
    {v : Tree} (hv : v ∈ ys) (hno : ¬ CutRoom a 3 v) : HasInternalCut a 3 v := by
  obtain ⟨hd,ha⟩ := peel hb
  obtain ⟨ht,hfork⟩ := peel hd
  have sz : z.size ≤ 3 := by have := ht.size_le 0 (by simp); simp [T.size,T.sizeL] at this; omega
  have mz := no_below (ha (.node a [z]) (by simp)) (by simp : z ∈ [z])
  obtain ⟨h4,hz⟩ := peel ht
  obtain ⟨_,havoid⟩ := peel h4
  have valid : ∀ w ∈ .node a [c] :: ys, AfterUnary a z w := fun w hw =>
    ⟨⟨ha w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)), hfork w (List.mem_cons_of_mem _ hw)⟩, hz w hw⟩
  have all := strict_without_cut sz mz (valid (.node a [c]) (by simp)) v
    (valid v (List.mem_cons_of_mem _ hv)) (havoid v hv)
  rw [hc] at all
  exact internal_cut_of_strict all hno

private theorem cut_size {a w t} (h : HasCut a w t) : w+1 ≤ t.size := by
  induction h with
  | here cs hw => simp [T.size,hw,Nat.add_comm]
  | child he hm _ ih => have := (forest_size _).2 _ hm; simp only [T.size]; omega

theorem cut_embeds {a z cs} (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    (good : AfterUnary a z (.node a cs)) {t : Tree} (ht : HasCut a (T.sizeL cs) t)
    (ok : AfterUnary a z t) : T.Emb (.node a cs) t := by
  induction ht with
  | here ds hw => exact after_linear sz mz good ok hw.ge
  | child he hm _ ih => exact .sub hm (ih (after_down ok hm))

/-- A counterexample needs the full six-vertex budget for its sixth move.
A four-vertex terminal with just one parent embeds in every subsequent
tree having a nonroot terminal of the same weight. -/
theorem sixth_full_size {a : Fin 2} {z c v u : Tree} {ys : List Tree}
    (hb : BadWL 1 (edge a a :: fork a :: .node a [z] :: .node a [c] :: v :: u :: ys))
    (hv : HasInternalCut a 3 v) (hu : HasInternalCut a 3 u) : v.size = 6 := by
  obtain ⟨hd,ha⟩ := peel hb
  obtain ⟨ht,hfork⟩ := peel hd
  have sz : z.size ≤ 3 := by have := ht.size_le 0 (by simp); simp [T.size,T.sizeL] at this; omega
  have mz := no_below (ha (.node a [z]) (by simp)) (by simp : z ∈ [z])
  obtain ⟨h4,hz⟩ := peel ht
  obtain ⟨h5,_⟩ := peel h4
  have hs : v.size ≤ 6 := h5.size_le 0 (by simp)
  apply le_antisymm hs
  by_contra! small
  have hbad := (peel h5).2 u (by simp)
  have gv : AfterUnary a z v := ⟨⟨ha _ (by simp),hfork _ (by simp)⟩,hz _ (by simp)⟩
  have gu : AfterUnary a z u := ⟨⟨ha _ (by simp),hfork _ (by simp)⟩,hz _ (by simp)⟩
  obtain ⟨b,bs⟩ := v
  obtain ⟨hb',x,hx,mark⟩ := hv
  have hxs := cut_size mark
  have hbs := (forest_size bs).2 _ hx
  simp only [T.size] at small
  obtain rfl := only_child hx (by omega)
  have gx := after_down gv (List.mem_singleton_self x)
  have wx : x.size = 4 := by simp only [T.sizeL] at small; omega
  cases mark with
  | child _ hkid mark =>
    have hchild := cut_size mark
    have hin := (forest_size _).2 _ hkid
    simp only [T.size] at wx
    omega
  | here cs he =>
    obtain ⟨d,ds⟩ := u
    obtain ⟨hd',w,hw,mark⟩ := hu
    obtain rfl : d = b := (show ∀ a d b : Fin 2, d ≠ a → b ≠ a → d = b by decide) a d b hd' hb'
    apply hbad (unary hw (cut_embeds sz mz gx (he.symm ▸ mark) (after_down gu hw)))

private theorem cut_at_min_size {a t} (h : HasCut a 3 t) (hs : t.size ≤ 4) :
    ∃ ds, t = .node a ds ∧ T.sizeL ds = 3 := by
  cases h with
  | here ds w => exact ⟨ds,rfl,w⟩
  | child _ hm hc =>
    have h1 := cut_size hc
    have h2 := (forest_size _).2 _ hm
    simp only [T.size] at hs; omega

/-- With six vertices and a weight-three cut, there are two extra vertices.
They either form a chain above the cut, or a parent and a sibling leaf. -/
def SixthShape (a : Fin 2) (t : Tree) : Prop :=
  ∃ b ds, b ≠ a ∧ T.sizeL ds = 3 ∧
    (t = .node b [.node b [.node a ds]] ∨
      ∃ d, t = .node b [.node a ds,T.leaf d] ∨ t = .node b [T.leaf d,.node a ds])

theorem sixth_shape {a : Fin 2} {t : Tree} (hs : t.size = 6) (h : HasInternalCut a 3 t) :
    SixthShape a t := by
  obtain ⟨b,cs⟩ := t
  obtain ⟨hne,x,hm,hc⟩ := h
  have hmin := cut_size hc
  have hmax := (forest_size _).2 _ hm
  simp only [T.size] at hs
  by_cases small : x.size ≤ 4
  · obtain ⟨ds,rfl,hw⟩ := cut_at_min_size hc small
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hm
    simp only [sizeL_append,T.sizeL,T.size,hw] at hs
    have hl := (forest_size l).1; have hr := (forest_size r).1
    refine ⟨b,ds,hne,hw,.inr ?_⟩
    rcases l with _ | ⟨⟨d,kids⟩,ls⟩
    · cases r with
      | nil => simp [T.sizeL] at hs
      | cons w ws =>
        obtain ⟨d,kids⟩ := w
        simp only [T.sizeL,T.size] at hs
        obtain rfl : ws = [] := List.length_eq_zero_iff.mp (by have := (forest_size ws).1; omega)
        obtain rfl : kids = [] := List.length_eq_zero_iff.mp (by have := (forest_size kids).1; omega)
        exact ⟨d,.inl rfl⟩
    · simp only [T.sizeL,T.size] at hs
      obtain rfl : r = [] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : ls = [] := List.length_eq_zero_iff.mp (by have := (forest_size ls).1; omega)
      obtain rfl : kids = [] := List.length_eq_zero_iff.mp (by have := (forest_size kids).1; omega)
      exact ⟨d,.inr rfl⟩
  · obtain rfl := only_child hm (by omega)
    simp only [T.sizeL] at hs
    cases hc with
    | here ds hw => simp [T.size,hw] at hs
    | @child d ds y hd hy hc =>
      have hmin' := cut_size hc
      have hmax' := (forest_size _).2 _ hy
      simp only [T.size] at hs
      obtain rfl := only_child hy (by omega)
      obtain ⟨es,rfl,hw⟩ := cut_at_min_size hc (by omega)
      obtain rfl : d = b := (show ∀ a d b : Fin 2, d ≠ a → b ≠ a → d = b by decide) a d b hd hne
      exact ⟨_,es,hne,hw,.inl rfl⟩

end TreeLean.GapOne.Layers
