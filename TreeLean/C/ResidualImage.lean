import TreeLean.C.BoundVar

/-! # The size of the images used to form the next residual

Each original child is processed once. In a greedy split it occurs either in a
word or at a pivot. Charging two vertices per pivot pays for its word terminator.
Sizes count vertices, including tag vertices, independently of the natural-number tags.
-/
namespace TreeLean.C
noncomputable section
open Classical

theorem sizeOf_lt_node {b : ℕ} {l : List U} {c : U} (h : c ∈ l) :
    sizeOf c < sizeOf (T.node b l) := by
  have := List.sizeOf_lt_of_mem h
  simp only [T.node.sizeOf_spec]; omega

theorem getD_mem_of_lt {l : List U} {i : ℕ} (h : i < l.length) : l.getD i default ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

/-- The additive reserve pays for a word terminator in an enclosing map. -/
def SmallImage (e : U → U) := ∀ t, (e t).size + 2 ≤ 8 * t.size

theorem small_id : SmallImage id := by
  intro t; cases t; simp [T.size]; omega

private theorem forest_map (E : U → U) (cs : List U)
    (h : ∀ c ∈ cs, (E c).size + 2 ≤ 8 * c.size) :
    T.sizeL (cs.map E) ≤ 8*T.sizeL cs := by
  induction cs with
  | nil => simp [T.sizeL]
  | cons c cs ih =>
    have := h c (by simp)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [T.sizeL]; omega

theorem small_eSum (i : ℕ) {e : U → U} (he : SmallImage e) : SmallImage (eSum i e) := by
  rintro ⟨a,cs⟩
  cases cs with
  | nil => simp [eSum,T.size,T.sizeL]
  | cons y cs =>
    cases cs with
    | nil =>
      have := he y
      simp only [eSum]; split <;> simp [T.size,T.sizeL] <;> omega
    | cons z zs => exact small_id _

private theorem set_cost (e : U → U) (h : SmallImage e) (cs : List U) (i : ℕ) :
    T.sizeL (cs.set i (e (cs.getD i default))) ≤ 8 * T.sizeL cs := by
  induction cs generalizing i with
  | nil => simp [T.sizeL]
  | cons c cs ih =>
    cases i with
    | zero => have := h c; simp [T.sizeL]; omega
    | succ i => have hh := ih i; simp [T.sizeL] at hh ⊢; omega

theorem small_eProd (n P e) (h : ∀ i, SmallImage (e i)) : SmallImage (eProd n P e) := by
  rintro ⟨a,cs⟩
  rw [eProd]; split
  · rename_i hex
    have hh := set_cost _ (h (Nat.find hex)) cs (Nat.find hex)
    simp only [T.size,T.sizeL] at *; omega
  · exact small_id _

private theorem erased_cost (E f : U → U) (cs : List U) (i : ℕ)
    (h : ∀ c ∈ cs, (E c).size + 2 ≤ 8*c.size) (hf : SmallImage f) :
    T.sizeL ((cs.map E).eraseIdx i) + (f (cs.getD i default)).size ≤ 8*T.sizeL cs + 6 := by
  induction cs generalizing i with
  | nil =>
    have := hf default
    simpa [T.sizeL, show (default : U).size = 1 from rfl] using (show (f default).size ≤ 6 by
      change _ + 2 ≤ 8*1 at this; omega)
  | cons c cs ih =>
    have ht := fun x hx => h x (List.mem_cons_of_mem c hx)
    cases i with
    | zero =>
      have := hf c
      have := forest_map E cs ht
      simp [T.sizeL]; omega
    | succ i =>
      have hh := ih i ht
      have := h c (by simp)
      simp [T.sizeL] at hh ⊢; omega

/-- Induction for the bottom-up rebuilding shared by both kinds of tree nodes. -/
private theorem small_rebuild (Fv Ff)
    (hv : ∀ g cs E, (∀ c ∈ cs, (E c : U).size+2 ≤ 8*c.size) →
      (Fv g cs (cs.map E) : U).size+2 ≤ 8*(T.node 0 (g::cs)).size)
    (hf : ∀ k g cs E, (∀ c ∈ cs, (E c : U).size+2 ≤ 8*c.size) →
      (Ff k g cs (cs.map E) : U).size+2 ≤ 8*(T.node (k+1) (g::cs)).size) :
    SmallImage (eG Fv Ff) := by
  intro t
  induction t using (inferInstance : WellFoundedRelation U).wf.induction with
  | h t ih =>
    obtain ⟨a,cs⟩ := t
    cases cs with
    | nil => cases a <;> exact small_id _
    | cons g cs =>
      have ht (c) (hc : c ∈ cs) := ih c (sizeOf_lt_node (List.mem_cons_of_mem g hc))
      cases a with
      | zero => rw [eG_var]; exact hv _ _ _ ht
      | succ k => rw [eG_fix]; exact hf _ _ _ _ ht

theorem small_eFix (Ys j f zs eF eZ) (hF : SmallImage eF) (hZ : ∀ i, SmallImage (eZ i)) :
    SmallImage (eFix Ys j f zs eF eZ) := by
  apply small_rebuild
  · intro g cs E h
    have := forest_map E cs h; simp [T.size,T.sizeL]; omega
  · intro k g cs E h
    have := forest_map E cs h
    have := hF g
    unfold Ffix
    split
    · split
      · split
        · rename_i hex
          have := erased_cost E (eZ (Nat.find hex)) cs (Nat.find hex) h (hZ _)
          have hp : 0 < g.size := by cases g; simp [T.size]
          simp only [T.size,T.sizeL] at *; omega
        · simp [T.size,T.sizeL]; omega
      · simp [T.size,T.sizeL]; omega
    · split <;> simp [T.size,T.sizeL] <;> omega

private def credits (w : List (U × U)) := (w.map fun p => 8*p.1.size).sum

private theorem credits_map (E : U → U) (cs : List U) :
    credits (cs.map fun c => (c,E c)) = 8*T.sizeL cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [credits,T.sizeL] at ih ⊢; omega

private theorem word_cost (e : U → U) (he : SmallImage e) (w : List (U × U)) :
    (chain (w.map fun p => e p.1)).size ≤ 2 + credits w := by
  induction w with
  | nil => simp [chain,T.size,T.sizeL,credits]
  | cons p w ih =>
    have := he p.1
    simp [chain,T.size,T.sizeL,credits] at *; omega

private theorem group_cost (es : ℕ → U → U) (he : ∀ i, SmallImage (es i))
    (gs : List ((U × U) × List (U × U))) (h : ∀ g ∈ gs, g.1.2.size+2 ≤ 8*g.1.1.size) :
    T.sizeL (gs.mapIdx fun k g => chain (g.2.map fun p => es k p.1)) +
      T.sizeL (gs.map fun g => g.1.2) ≤ credits (gs.flatMap fun g => g.1 :: g.2) := by
  induction gs generalizing es with
  | nil => simp [T.sizeL,credits]
  | cons g gs ih =>
    have hs := ih (fun k => es (k+1)) (fun k => he _) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hw := word_cost _ (he 0) g.2
    have hp := h g (by simp)
    simp only [List.mapIdx_cons,List.map_cons,T.sizeL,List.flatMap_cons] at *
    simp [credits] at hs hw ⊢; omega

theorem small_eVar (Ys a zs eZ) (hZ : ∀ i, SmallImage (eZ i)) :
    SmallImage (eVar Ys a zs eZ) := by
  apply small_rebuild
  · intro g cs E h
    rw [Fvar]; split
    · rw [zip_map_self]
      let l := cs.map fun c => (c,E c)
      let p := spV Ys zs l
      have hg := group_cost (fun k => eZ (k+1)) (fun _ => hZ _) p.2 (fun q hq => by
        obtain ⟨hc, he⟩ := mem_pairs ((spV_mem (Ys := Ys) (zs := zs)).2 q hq).1
        rw [he]; exact h _ hc)
      have hw := word_cost _ (hZ 0) p.1
      have hh : credits p.1 + credits (p.2.flatMap fun q => q.1 :: q.2) = 8*T.sizeL cs := by
        have hr := sp_recon (fun k q => Pz Ys zs k q.1) 0 l
        have eqc := congrArg credits hr
        change credits l = credits (p.1 ++ p.2.flatMap _) at eqc
        rw [show credits (p.1 ++ p.2.flatMap fun q => q.1 :: q.2) =
            credits p.1 + credits (p.2.flatMap fun q => q.1 :: q.2) by simp [credits]] at eqc
        rw [← eqc]
        exact credits_map E cs
      change (T.node _ (labV eZ p :: p.2.map _)).size + 2 ≤ _
      simp only [labV,T.size,T.sizeL] at *
      omega
    · have := forest_map E cs h; simp [T.size,T.sizeL]; omega
  · intro k g cs E h
    have := forest_map E cs h
    unfold Fvf; split <;> simp [T.size,T.sizeL] <;> omega

theorem size_enc {k : ℕ} : ∀ t : T (Fin k), (enc t).size = 2 * t.size
  | .node a cs => by
    have h (x) (_hx : x ∈ cs) := size_enc x
    have aux (l : List (T (Fin k))) (hl : ∀ x ∈ l, (enc x).size = 2 * x.size) :
        T.sizeL (l.map enc) = 2 * T.sizeL l := by
      induction l with
      | nil => rfl
      | cons c l ih =>
        have := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        simp [T.sizeL, hl c (by simp)]; omega
    rw [enc_node]; simp [T.size, T.sizeL, aux cs h]; omega
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem _hx; simp_wf; omega

mutual
  /-- Constructor count of an order name. -/
  def nameSize : Nm → ℕ
    | .sumL xs | .prodL xs => namesSize xs + 1
    | .tree v xs => namesSize xs + v.card + 1
  def namesSize : List Nm → ℕ
    | [] => 0
    | x :: xs => nameSize x + namesSize xs
end

theorem namesSize_append (xs ys : List Nm) :
    namesSize (xs ++ ys) = namesSize xs + namesSize ys := by
  induction xs with
  | nil => simp [namesSize]
  | cons x xs ih => simp [namesSize, ih, Nat.add_assoc]

theorem forest_weight (xs : List Nm) : xs.length ≤ namesSize xs ∧
    ∀ x ∈ xs, nameSize x ≤ namesSize xs := by
  induction xs with
  | nil => simp [namesSize]
  | cons x xs ih =>
    have hp : 0 < nameSize x := by cases x <;> simp [nameSize]
    simp only [List.length_cons, namesSize, List.mem_cons, forall_eq_or_imp]
    refine ⟨by omega, by omega, fun x hx => ?_⟩
    have := ih.2 x hx; omega

end
end TreeLean.C
