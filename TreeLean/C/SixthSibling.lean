import TreeLean.C.SixthBranches
import TreeLean.C.SixthSplit

namespace TreeLean.GapOne.Layers
open C C.OneLabel Ordinal OrdinaryDiagonal

abbrev palette (n : ℕ) := Nm.sumL (List.replicate n (Nm.prodL []))
private def ink (j : ℕ) : C.U := .node j [T.leaf 0]

private theorem palette_rank (n : ℕ) : FiniteLeaf.rank (palette n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [palette,FiniteLeaf.rank_sum] at ih ⊢
    rw [List.replicate_succ,FiniteLeaf.ranks,naddL,ih]
    have h : FiniteLeaf.rank (.prodL []) = 1 := by simp [FiniteLeaf.rank_prod,FiniteLeaf.ranks,naddL]
    rw [h,nadd_comm,nadd_one,Nat.cast_succ]

theorem outer_rank (n) : FiniteLeaf.rank (outer (palette n)) = levelBase 1 n := by
  simp only [outer,FiniteLeaf.rank_tree,Finset.card_singleton,FiniteLeaf.ranks,palette_rank]
  exact FiniteLeaf.finite_outer (natCast_lt_omega0 n)

theorem has_colour {a w t} (h : HasCut a w t) : T.Emb (T.leaf a) t := by
  induction h with
  | here => exact T.emb_leaf_root _ _
  | child _ hm _ ih => exact .sub hm ih

def allowed (a : Fin 2) (z : Tree) (p : ℕ → Prop) (t : Tree) :=
  AfterUnary a z t ∧ ∀ j, HasCut a j t → p j

theorem allowed_down {a z p b cs u} (h : allowed a z p (.node b cs)) (hu : u ∈ cs) :
    allowed a z p u := by
  refine ⟨after_down h.1 hu,fun j hj => ?_⟩
  by_cases he : b = a
  · subst b; exact False.elim (no_below h.1.1.1 hu (has_colour hj))
  · exact h.2 j (.child he hu hj)

def colourCode (a : Fin 2) (z : Tree) (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    (p : ℕ → Prop) (n : ℕ) (hn : n ≤ 3) (tag : ℕ → ℕ) (bound : ∀ w, tag w < n)
    (reflect : ∀ w v, p w → p v → tag w = tag v → w = v) : SmallCode (allowed a z p) where
  name := outer (palette n)
  code := paint a (fun cs => ink (tag (T.sizeL cs)))
  weight := by interval_cases n <;> decide
  small := paint_size a _ (fun cs => by simp [ink,T.leaf,T.size,T.sizeL]; omega)
  mem := fun t _ => paint_mem a _ _ (fun cs => by
    rw [ink,mem_sumL,memL_iff]
    exact ⟨by simpa using bound _,by simp [T.leaf,mem,memP]⟩) t
  reflect := fun s t hs ht h => paint_reflect_of a _ _ (allowed a z p) allowed_down (fun {cs ds} h1 h2 hc => by
    have he := (le_sumL _ _ _ _ _).1 hc
    exact after_linear sz mz h1.1 h2.1
      (reflect _ _ (h1.2 _ (.here _ rfl)) (h2.2 _ (.here _ rfl)) he.1).le) h s t hs ht rfl rfl

theorem cut_weight_lt {a d t w} (h : StrictCuts a d t) (hw : HasCut a w t) : w < d := by
  induction hw with
  | here cs he =>
    cases h with
    | cut _ hc => exact he ▸ hc
    | branch _ _ hn _ => contradiction
  | child hn hm _ ih =>
    cases h with
    | cut => contradiction
    | branch _ _ _ hc => exact ih (hc _ hm)

/-- After the fifth tree, every terminal weighs at most three, and its
weight reflects comparison. This context is shared by the two sixth moves. -/
theorem fifth_context {a : Fin 2} {z c : Tree} {ys : List Tree} (hc : c.size = 4)
    (hb : BadWL 1 (edge a a :: fork a :: .node a [z] :: .node a [c] :: ys)) :
    z.size ≤ 3 ∧ (¬ T.Emb (T.leaf a) z) ∧ BadWL 5 ys ∧
    ∀ t ∈ ys, AfterUnary a z t ∧ StrictCuts a 4 t := by
  obtain ⟨hd,ha⟩ := peel hb
  obtain ⟨ht,hfork⟩ := peel hd
  have sz : z.size ≤ 3 := by have := ht.size_le 0 (by simp); simp [T.size,T.sizeL] at this; omega
  have mz := no_below (ha (.node a [z]) (by simp)) (by simp : z ∈ [z])
  obtain ⟨h4,hz⟩ := peel ht
  obtain ⟨h5,avoid⟩ := peel h4
  have ok : ∀ t ∈ .node a [c]::ys, AfterUnary a z t := fun t hm =>
    ⟨⟨ha _ (by simp [hm]),hfork _ (by simp [hm])⟩,hz _ hm⟩
  refine ⟨sz,mz,h5,fun t hm => ⟨ok _ (by simp [hm]),?_⟩⟩
  rw [← hc]; exact strict_without_cut sz mz (ok _ (by simp)) _ (ok _ (by simp [hm])) (avoid _ hm)

/-- The fork with a marker and an extra leaf stays strictly below G(6).
In a marked tree only weights zero and three coexist; all unmarked trees
use the three weights zero, one, two. -/
theorem sibling_length {a b d : Fin 2} {z : Tree} {ds : List Tree} {v : Tree} {vs : List Tree} {k : ℕ}
    (hab : b ≠ a) (hw : T.sizeL ds = 3) (sz : z.size ≤ 3) (mz : ¬ T.Emb (T.leaf a) z)
    (hv : v = .node b [.node a ds,T.leaf d] ∨ v = .node b [T.leaf d,.node a ds])
    (hk : k+1 ≤ 10) (hb : BadWL k (v::vs))
    (ok : ∀ t ∈ v::vs, AfterUnary a z t ∧ StrictCuts a 4 t) :
    vs.length+(k+1) < (fghS canFS (leafIndex 3))^[6] 6 := by
  let A := colourCode a z sz mz (fun w => w = 0 ∨ w = 3) 2 (by decide)
    (fun w => if w = 0 then 0 else 1) (by intro w; split <;> decide) (by
      rintro _ _ (rfl|rfl) (rfl|rfl) h <;> simp_all)
  let B := colourCode a z sz mz (fun w => w < 3) 3 (by decide)
    (fun w => min w 2) (by intro; omega) (by intro; omega)
  obtain ⟨tail,avoid⟩ := peel hb
  apply split_length A B (by change FiniteLeaf.rank (outer (palette 2)) < _; rw [outer_rank]; exact lb_lt (show (2:Ordinal.{0}) < 3 by exact_mod_cast (by decide : 2 < 3)))
    (by change FiniteLeaf.rank (outer (palette 3)) ≤ _; rw [outer_rank]; exact le_rfl) hk tail
  intro t ht
  obtain ⟨good,strict⟩ := ok t (by simp [ht])
  have bound (j) (h : HasCut a j t) := cut_weight_lt strict h
  by_cases mark : HasCut a 3 t
  · left; refine ⟨good,fun j hj => ?_⟩
    by_contra! h
    have hmark : HasCut a (T.sizeL ds) t := hw ▸ mark
    have pair (g : AfterUnary a z (.node a ds)) := sibling_embeds hab sz mz g d (by omega : 0 < j)
      (by omega : T.sizeL ds ≠ j) hmark hj good
    rcases hv with rfl | rfl
    · exact avoid t ht (pair (after_down (ok (.node b [.node a ds,T.leaf d]) (by simp)).1 (by simp))).1
    · exact avoid t ht (pair (after_down (ok (.node b [T.leaf d,.node a ds]) (by simp)).1 (by simp))).2
  · right; refine ⟨good,fun j hj => ?_⟩
    have h := bound _ hj
    have hn : j ≠ 3 := fun eq => mark (eq ▸ hj)
    omega

end TreeLean.GapOne.Layers
