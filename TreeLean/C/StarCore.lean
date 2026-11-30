import TreeLean.C.StarFirst
import TreeLean.C.NatComparison
import Mathlib.Logic.Equiv.Fintype

/-! # Uniform length of fixed-width, high-degree openings

At a vertex of degree greater than `d`, retain the nonleaf children and
store the degree excess as a positive natural label. All other labels are
zero. In the same game an embedding of codes lifts to an embedding of the
originals, even when deleted leaves have to use nonleaf target branches. -/

namespace TreeLean.C.OneLabel
noncomputable section
open Classical

private inductive Core (d : ℕ) : T Unit → T ℕ → Prop where
  | node {cs : List (T Unit)} {ds : List (T ℕ)} {a : ℕ}
      (f : Fin ds.length ↪ Fin cs.length)
      (deg : if a=0 then cs.length=ds.length else cs.length=d+a)
      (unused : ∀ i, i ∉ Set.range f → cs.get i = T.leaf ())
      (child : ∀ i, Core d (cs.get (f i)) (ds.get i)) :
      Core d (.node () cs) (.node a ds)

private theorem core_reflect {d : ℕ} {x y : T ℕ} (he : T.EmbR (· ≤ ·) x y) :
    ∀ {s t}, Core d s x → Core d t y → T.Emb s t := by
  induction he with
  | sub hm _ ih =>
    intro s t h1 h2
    cases h2 with
    | node f _ _ child =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
      exact .sub (List.get_mem _ _) (ih h1 (child i))
  | root a b xs ys g hab hg _ ih =>
    intro s t h1 h2
    cases h1 with
    | @node cs _ _ f hf unused hcs =>
      cases h2 with
      | @node ds _ _ f' hf' _ hds =>
        have hsize : cs.length ≤ ds.length := by
          by_cases h : a=0
          · simp only [h, ↓reduceIte] at hf
            have hh := Fintype.card_le_of_injective _ (f'.injective.comp hg)
            simpa [hf] using hh
          · simp only [h, ↓reduceIte] at hf
            simp only [show b ≠ 0 by omega, ↓reduceIte] at hf'
            omega
        let inc : Fin cs.length → Fin ds.length := Fin.castLE hsize
        have hin : Function.Injective inc := Fin.castLE_injective _
        obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (inc ∘ f) (f' ∘ g)
          (hin.comp f.injective) (f'.injective.comp hg)
        refine .root () cs ds (σ ∘ inc) (σ.injective.comp hin) (fun i => ?_)
        by_cases h : i ∈ Set.range f
        · obtain ⟨j,rfl⟩ := h
          change T.Emb _ (ds.get (σ (inc (f j))))
          rw [show σ (inc (f j)) = f' (g j) from hσ j]
          exact ih j (hcs j) (hds (g j))
        · rw [unused i h]
          cases ds.get ((σ ∘ inc) i)
          exact T.emb_leaf_root _ _

private theorem core_node {d : ℕ} (cs : List (T Unit)) (f : Fin cs.length → T ℕ)
    (hf : ∀ i, Core d (cs.get i) (f i)) :
    Core d (.node () cs) (.node 0 (List.ofFn f)) := by
  let inc := (finCongr (List.length_ofFn (f := f))).toEmbedding
  refine Core.node inc (by simp) ?_ ?_
  · intro i h
    exact (h ⟨(finCongr (List.length_ofFn (f := f))).symm i,by simp [inc]⟩).elim
  · intro j
    rw [List.get_ofFn]
    exact hf (inc j)

private theorem sum_sizes (cs : List (T Unit)) : ∑ i : Fin cs.length, (cs.get i).size = T.sizeL cs := by
  induction cs with
  | nil => simp [T.sizeL]
  | cons c cs ih =>
    change ∑ i : Fin (cs.length+1), _ = _
    rw [Fin.sum_univ_succ]; simpa [T.sizeL] using congrArg (c.size+·) ih

private theorem weight_node_fn {n : ℕ} (a : ℕ) (f : Fin n → T ℕ) :
    (T.node a (List.ofFn f)).weight = 1+a+∑ i, (f i).weight := by
  rw [NatRes.weight_node,List.map_ofFn,List.sum_ofFn]; rfl

private theorem plain (d : ℕ) : ∀ t : T Unit, ∃ x, Core d t x ∧ x.weight=t.size
  | .node _ cs => by
    choose f hf hw using fun i : Fin cs.length => plain d (cs.get i)
    refine ⟨_,core_node cs f hf,?_⟩
    rw [weight_node_fn]; simp only [hw,sum_sizes,T.size,Nat.add_zero]
termination_by t => sizeOf t
decreasing_by all_goals
  have hlt := List.sizeOf_get cs i
  simp only [List.get_eq_getElem] at hlt
  simp_wf
  omega

/-- Compress one qualifying vertex, wherever it lies. Writing its excess
in unary still leaves a code of weight at most twice the spare tree size. -/
private theorem compress (d : ℕ) : ∀ t : T Unit, ¬ ArityLE d t →
    ∃ x, Core d t x ∧ x.weight+2*d ≤ 2*t.size
  | .node _ cs, h => by
    classical
    by_cases wide : d < cs.length
    · let I := {i : Fin cs.length // 1 < (cs.get i).size}
      let e := (Fintype.equivFin I).symm
      choose f hf hw using fun i : I => plain d (cs.get i.val)
      let F := fun j => f (e j)
      let xs := List.ofFn F
      let pick : Fin xs.length ↪ Fin cs.length :=
        ((finCongr List.length_ofFn).trans e).toEmbedding.trans (Function.Embedding.subtype _)
      have hx : Core d (.node () cs) (.node (cs.length-d) xs) := by
        refine Core.node pick (by simp [show cs.length-d ≠ 0 by omega]; omega) ?_ ?_
        · intro i hi
          have hs : (cs.get i).size ≤ 1 := by
            by_contra! hh
            let u : I := ⟨i,hh⟩
            apply hi
            exact ⟨((finCongr List.length_ofFn).trans e).symm u,by simp [pick,u]; rfl⟩
          cases ht : cs.get i with
          | node a l => rw [ht] at hs; rw [T.eq_nil_of_size_le_one hs]
        · intro j
          change Core d _ ((List.ofFn F).get j)
          rw [List.get_ofFn]; exact hf _
      refine ⟨_,hx,?_⟩
      have he : (∑ j, (F j).weight) = ∑ i : I, (cs.get i.val).size := by
        simp only [F,hw]
        exact e.sum_comp (fun i : I => (cs.get i.val).size)
      have hsum : (∑ i : I, (cs.get i.val).size) + 2*cs.length ≤ 2*T.sizeL cs := by
        have hle := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin cs.length) _ =>
          (show (if 1 < (cs.get i).size then (cs.get i).size else 0)+2 ≤ 2*(cs.get i).size by
            have := T.size_pos (cs.get i); split <;> omega))
        rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_sizes] at hle
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hle
        rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin cs.length => 1 < (cs.get i).size)) (by simp) (fun i => (cs.get i).size), Finset.sum_filter]
        simpa [Nat.mul_comm 2 cs.length] using hle
      change (T.node _ (List.ofFn F)).weight+_ ≤ _
      rw [weight_node_fn,he,T.size]; omega
    · have hh : ∃ i : Fin cs.length, ¬ ArityLE d (cs.get i) := by
        by_contra! hh
        apply h
        exact .node _ _ (by omega) (fun c hc => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc; exact hh i)
      obtain ⟨i,hi⟩ := hh
      obtain ⟨v,hv,hsmall⟩ := compress d (cs.get i) hi
      choose g hg hw using fun j : Fin cs.length => plain d (cs.get j)
      let f := Function.update g i v
      have hf (j) : Core d (cs.get j) (f j) := by
        by_cases he : j=i
        · subst j; simpa [f] using hv
        · simpa [f,he] using hg j
      refine ⟨_,core_node cs f hf,?_⟩
      have hle := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin cs.length) _ =>
        (show (f j).weight+(if j=i then 2*d else 0) ≤ 2*(cs.get j).size by
          by_cases he : j=i
          · subst j; simpa [f] using hsmall
          · simp [f,he,hw]; omega))
      rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_sizes] at hle
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hle
      rw [weight_node_fn,T.size]; omega
termination_by t _ => sizeOf t
decreasing_by
  have hlt := List.sizeOf_get cs i
  simp only [List.get_eq_getElem] at hlt
  simp_wf
  omega

/-- Rank bound for natural-labelled codes under the doubled position budget.
It depends only on the spare width, not on the offset of the tree game. -/
private theorem code_bound (q : ℕ) : ∃ B, ∀ l : List (T ℕ),
    BadR (T.EmbR (fun a b : ℕ => a ≤ b)) l →
    (∀ i (hi : i < l.length), l[i].weight ≤ 2*(q+i+1)) → l.length ≤ B := by
  let n := 2*(q+1)
  let p := firstBudget (NatRes.natClock n+1)
  let lim := fun j => 2*(q+j+2)
  let φ := fun j => formBudget (budgets p lim (j+1)).constructors
  refine ⟨1+Gf φ 0 (FiniteLabel.cap n (n+1)).repr,?_⟩
  rintro (_ | ⟨z,xs⟩) hb hw
  · simp
  · have hz := hw 0 (by simp)
    change z.weight ≤ 2*(q+0+1) at hz
    obtain ⟨S,hs⟩ := NatRes.nat_first_state n z (by dsimp [n]; omega)
    obtain ⟨ha,ht⟩ := badR_cons.mp hb
    obtain ⟨l,hl,hc,ho⟩ := controlled_tail p lim xs 0 S ht
      (fun x hx => by simpa [Avoids] using ha x hx) (fun j hj => by
        have h := hw (j+1) (by simpa using hj)
        change xs[j].weight ≤ 2*(q+(j+1)+1) at h
        dsimp [lim]; omega)
    have hu := ctrlF_le_Gf l φ 0 (FiniteLabel.cap n (n+1)).repr hc
      (fun u hu => (ho u hu).trans hs)
    simp only [List.length_cons]
    omega

/-- A uniform bound for *all* plays that stay strictly above degree `N-q`
at every move, including those with a freely chosen first tree. -/
theorem high_prefix_bounded (q : ℕ) : ∃ B, ∀ N ≥ q, ∀ l : List (T Unit),
    BadW N l → (∀ t ∈ l, ¬ ArityLE (N-q) t) → l.length ≤ B := by
  obtain ⟨B,hB⟩ := code_bound q
  refine ⟨B,fun N hN l hb hh => ?_⟩
  choose c hc hw using fun i : Fin l.length =>
    compress (N-q) (l.get i) (hh _ (List.get_mem ..))
  have h := hB (List.ofFn c) (by
    intro i j hij hj
    have hj' : j < l.length := by simpa using hj
    simp only [List.getElem_ofFn]
    exact fun he => hb.no_emb _ _ hj' hij (core_reflect he (hc ⟨i,hij.trans hj'⟩) (hc ⟨j,hj'⟩))) (by
    intro i hi
    let j : Fin l.length := ⟨i,by simpa using hi⟩
    have hs := hb.size_le i j.isLt
    have h := hw j
    change (c j).weight+2*(N-q) ≤ 2*(l[i]'j.isLt).size at h
    simp only [List.getElem_ofFn]
    change (c j).weight ≤ _
    omega)
  simpa using h

end
end TreeLean.C.OneLabel
