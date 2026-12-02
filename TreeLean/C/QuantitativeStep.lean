import TreeLean.C.ResidualImage

/-! # A quantitative residual step

The input budget `K` counts constructors of the order name; `h` counts vertices
of the element being forbidden. The output name, the order-reflecting map and
both estimates are obtained from the same construction.
-/
namespace TreeLean.C

/-- A conservative uniform budget. Each recursive call removes a vertex of
the forbidden element. Counting repeated labels gives a cubic factor. -/
def stepBudget (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => (K+h+4)^3 * (K+stepBudget K h+5)

private theorem weight_set (xs : List Nm) (i : ℕ) (v : Nm) :
    namesSize (xs.set i v) ≤ namesSize xs + nameSize v := by
  induction xs generalizing i with
  | nil => simp [namesSize]
  | cons x xs ih =>
    cases i with
    | zero => simp [namesSize]; omega
    | succ i => have := ih i; simp [namesSize]; omega

private theorem weight_getD (xs : List Nm) (i : ℕ) :
    nameSize (xs.getD i default) ≤ namesSize xs + 1 := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    have := (forest_weight xs).2 _ (List.getElem_mem hi); omega
  · rw [List.getD_eq_default _ _ (by omega : xs.length ≤ i)]
    change 1 ≤ _; omega

theorem namesSize_le_length_mul (xs : List Nm) (m : ℕ) (hw : ∀ x ∈ xs, nameSize x ≤ m) :
    namesSize xs ≤ xs.length * m := by
  induction xs with
  | nil => simp [namesSize]
  | cons x xs ih =>
    have h1 := hw x (by simp)
    have h2 := ih (fun y h => hw y (List.mem_cons_of_mem _ h))
    simp [namesSize,Nat.succ_mul]; omega

private theorem weight_ofFn {n : ℕ} (f : Fin n → Nm) (m : ℕ) (h : ∀ i, nameSize (f i) ≤ m) :
    namesSize (List.ofFn f) ≤ n*m := by
  simpa using namesSize_le_length_mul (List.ofFn f) m (by simpa using h)

theorem forest_vertex_bounds {L : Type} (xs : List (T L)) : xs.length ≤ T.sizeL xs ∧ ∀ x ∈ xs, x.size ≤ T.sizeL xs := by
  induction xs with
  | nil => simp [T.sizeL]
  | cons x xs ih =>
    have hp : 0 < x.size := by cases x; simp [T.size]
    simp only [T.sizeL,List.length_cons,List.mem_cons,forall_eq_or_imp]
    exact ⟨by omega, by omega, fun y hy => by have := ih.2 y hy; omega⟩

private theorem budget_room (K h : ℕ) :
    let Q := stepBudget K h
    2*K+Q+4 + K*(K+Q+2) + (K+h)*(K+3+h*(Q+2)) ≤ stepBudget K (h+1) := by
  dsimp only
  rw [stepBudget]
  ring_nf
  omega

theorem base_le_stepBudget (K h : ℕ) (hh : 0 < h) : K ≤ stepBudget K h := by
  cases h with
  | zero => omega
  | succ h => have room := budget_room K h; dsimp only at room; omega

private theorem weight_fixed {K h j : ℕ} {ys : List Nm} {v : Finset ℕ} {F : Nm} {Z : ℕ → Nm}
    (hY : nameSize (.tree v ys) ≤ K) (hj : j < ys.length)
    (hF : nameSize F ≤ stepBudget K h) (hZ : ∀ i, i < j → nameSize (Z i) ≤ stepBudget K h) :
    nameSize (.tree v (YsF ys j F Z)) ≤ stepBudget K (h+1) := by
  let Q := stepBudget K h
  have hys := (forest_weight ys).1
  simp only [nameSize] at hY ⊢
  have hbase := weight_set ys j F
  have hget := weight_getD ys j
  have hj' : j ≤ K := by omega
  have hprod (i : Fin j) : nameSize (.prodL [ys.getD j default, Z i]) ≤ K+Q+2 := by
    have := hZ i i.isLt; simp only [nameSize,namesSize,Nat.add_zero]; dsimp only [Q]; omega
  have hlen := weight_ofFn _ _ hprod
  have hmul := Nat.mul_le_mul_right (K+Q+2) hj'
  have hnew : nameSize (newL ys j Z) ≤ K + 3 + K*(K+Q+2) := by
    have := weight_getD ys (j-1)
    simp only [newL,nameSize,namesSize,Nat.add_zero]; omega
  have room := budget_room K h
  change 2*K+Q+4 + K*(K+Q+2) + (K+h)*(K+3+h*(Q+2)) ≤ _ at room
  unfold YsF; split
  · subst j; omega
  · have := weight_set (ys.set j F) (j-1) (newL ys j Z)
    change nameSize F ≤ Q at hF
    omega

theorem weight_var {K h : ℕ} {ys : List Nm} {v : Finset ℕ} {a : ℕ} {zs : List U} {Z : ℕ → Nm}
    (hY : nameSize (.tree v ys) ≤ K) (hr : zs.length ≤ h)
    (hZ : ∀ i, i < zs.length → nameSize (Z i) ≤ stepBudget K h) :
    nameSize (.tree (v.erase a) (YsV ys zs Z)) ≤ stepBudget K (h+1) := by
  let Q := stepBudget K h
  have hys := (forest_weight ys).1
  simp only [nameSize] at hY ⊢
  let m := K+3+h*(Q+2)
  have hentry (p : Fin (max ys.length zs.length)) :
      nameSize (if p.val < zs.length then Nm.sumL [ys.getD p default, Lp Z p] else ys.getD p default) ≤ m := by
    have hg := weight_getD ys p
    split
    · rename_i hp
      have hword (k : Fin (p.val+1)) : nameSize (wordN (Z k)) ≤ Q+2 := by
        have := hZ k (by have := k.isLt; omega)
        simp [wordN,nameSize,namesSize,Q]; omega
      have := weight_ofFn _ _ hword
      have := Nat.mul_le_mul_right (Q+2) (show p.val+1 ≤ h by omega)
      simp only [Lp,nameSize,namesSize,Nat.add_zero,m]; omega
    · dsimp [m]; omega
  have H := weight_ofFn _ _ hentry
  have hl : max ys.length zs.length ≤ K+h := by omega
  have H' := Nat.mul_le_mul_right m hl
  have hc : (v.erase a).card ≤ v.card := Finset.card_le_card (Finset.erase_subset _ _)
  change namesSize (List.ofFn _) + _ + 1 ≤ _
  have room := budget_room K h
  change 2*K+Q+4 + K*(K+Q+2) + (K+h)*m ≤ _ at room
  omega

theorem indexed_witness {n Q : ℕ} {P : ℕ → Nm → (U → U) → Prop}
    (h : ∀ i, i < n → ∃ B e, P i B e ∧ SmallImage e ∧ nameSize B ≤ Q) :
    ∃ (B : ℕ → Nm) (e : ℕ → U → U), (∀ i, SmallImage (e i)) ∧
      ∀ i, i < n → P i (B i) (e i) ∧ nameSize (B i) ≤ Q := by
  classical
  have aux (i : ℕ) : ∃ B e, SmallImage e ∧ (i < n → P i B e ∧ nameSize B ≤ Q) := by
    by_cases hi : i < n
    · obtain ⟨B,e,hg,he,hb⟩ := h i hi
      exact ⟨B,e,he,fun _ => ⟨hg,hb⟩⟩
    · exact ⟨default,id,small_id,fun hh => (hi hh).elim⟩
  choose B e he hp using aux
  exact ⟨B,e,he,hp⟩

/-- A decreasing residual name and a size-controlled map, uniformly for every order name. -/
theorem quantitative_step (K : ℕ) : ∀ (h : ℕ) (Y : Nm) (z : U),
    nameSize Y ≤ K → z.size ≤ h → mem Y z →
    ∃ B e, Good Y z B e ∧ SmallImage e ∧ nameSize B ≤ stepBudget K h
  | 0, _, .node _ _, _, hs, _ => by simp [T.size] at hs
  | h+1, Y, z, hY, hs, hz => by
    classical
    have kid {a : ℕ} {cs : List U} (hx : (T.node a cs).size ≤ h+1) (c : U) (hc : c ∈ cs) :
        c.size ≤ h := by have := (forest_vertex_bounds cs).2 c hc; simp only [T.size] at hx; omega
    cases Y with
    | sumL ys =>
      obtain ⟨i,x,rfl,hx⟩ := mem_sumL_inv hz
      obtain ⟨hi,hx⟩ := (memL_iff ..).1 hx
      have hw := (forest_weight ys).2 _ (List.getElem_mem hi)
      simp only [nameSize] at hY
      obtain ⟨B,e,hg,he,hb⟩ := quantitative_step K h _ x (by omega) (kid hs _ (by simp)) hx
      refine ⟨_,_,good_sumL hi hg,small_eSum i he,?_⟩
      have := weight_set ys i B
      rw [nameSize]; have := budget_room K h; dsimp only at this; omega
    | prodL ys =>
      obtain ⟨xs,rfl,hxs⟩ := mem_prodL_inv hz
      obtain ⟨hl,hk⟩ := (memP_iff ..).1 hxs
      simp only [nameSize] at hY
      obtain ⟨B,e,he,hg⟩ := indexed_witness (n := ys.length)
        (P := fun i B e => Good (ys.getD i default) (xs.getD i default) B e) (Q := stepBudget K h) (by
          intro i hi
          rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hl ▸ hi)]
          have hw := (forest_weight ys).2 _ (List.getElem_mem hi)
          exact quantitative_step K h _ _ (by omega) (kid hs _ (List.getElem_mem _)) (hk i hi))
      refine ⟨_,_,good_prodL hxs B e (fun i hi => by
        simpa only [List.getD_eq_getElem _ _ hi] using (hg i hi).1),small_eProd _ _ _ he,?_⟩
      have H (i : Fin ys.length) : nameSize (.prodL (ys.set i (B i))) ≤ K+stepBudget K h+2 := by
        have := (hg i i.isLt).2; have := weight_set ys i (B i); simp only [nameSize]; omega
      have := weight_ofFn _ _ H
      have := Nat.mul_le_mul_right (K+stepBudget K h+2) (show ys.length ≤ K by have := (forest_weight ys).1; omega)
      rw [nameSize]; have := budget_room K h; dsimp only at this; omega
    | tree v ys =>
      rw [mem_tree] at hz
      have children (zs : List U) (hc : ∀ c ∈ zs, MemT v (memL ys) c) (ht : ∀ c ∈ zs, c.size ≤ h) :
          ∃ (Z : ℕ → Nm) (e : ℕ → U → U), (∀ i, SmallImage (e i)) ∧ ∀ i, i < zs.length →
            Good (.tree v ys) (zs.getD i default) (Z i) (e i) ∧ nameSize (Z i) ≤ stepBudget K h := by
        apply indexed_witness (P := fun i B e => Good (.tree v ys) (zs.getD i default) B e)
        intro i hi
        have hm := getD_mem_of_lt (l := zs) hi
        exact quantitative_step K h _ _ hY (ht _ hm) (by rw [mem_tree]; exact hc _ hm)
      rcases memT_inv hz with ⟨a,zs,rfl,ha,hcs⟩ | ⟨j,f,zs,rfl,hp,hl,hcs⟩
      · obtain ⟨Z,e,he,hg⟩ := children zs hcs (fun c hc => kid hs c (List.mem_cons_of_mem _ hc))
        refine ⟨_,_,good_var ha (fun i hi => (hg i hi).1),small_eVar _ _ _ _ he,weight_var hY ?_ (fun i hi => (hg i hi).2)⟩
        have := (forest_vertex_bounds zs).1; simp only [T.size,T.sizeL] at hs; omega
      · obtain ⟨Z,e,he,hg⟩ := children zs hcs (fun c hc => kid hs c (List.mem_cons_of_mem _ hc))
        obtain ⟨hj,hf⟩ := (memL_iff ..).1 hp
        have hw := (forest_weight ys).2 _ (List.getElem_mem hj)
        obtain ⟨F,ef,hgf,hef,hbf⟩ := quantitative_step K h _ f
          (by simp only [nameSize] at hY; omega) (kid hs _ (by simp)) hf
        rw [← List.getD_eq_getElem _ default hj] at hgf
        exact ⟨_,_,good_fix hj hl hgf (fun i hi => (hg i (hl ▸ hi)).1),
          small_eFix _ _ _ _ _ _ hef he,
          weight_fixed hY hj hbf (fun i hi => (hg i (hl ▸ hi)).2)⟩

end TreeLean.C
