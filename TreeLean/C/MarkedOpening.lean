import TreeLean.C.StarWidth

/-! Leaf deletion keeps every internal vertex and charges its degree. The
positive weight at a wide vertex records its excess over the current cap. -/

namespace TreeLean.C.OneLabel.Marked
open Classical
noncomputable section

inductive Label where
  | plain (weight : ℕ)
  | wide (excess : ℕ)
  deriving DecidableEq

def Label.degree (d : ℕ) : Label → ℕ
  | .plain w => w
  | .wide e => d+e

def Label.weight : Label → ℕ
  | .plain w | .wide w => w

def Label.marks : Label → ℕ
  | .plain _ => 0
  | .wide _ => 1

def Label.LE : Label → Label → Prop
  | .plain w, .plain v | .wide w, .wide v => w ≤ v
  | .plain _, .wide _ => True
  | .wide _, .plain _ => False

abbrev Skeleton := T Label

def total (f : Label → ℕ) : Skeleton → ℕ
  | .node a cs => f a + ∑ i : Fin cs.length, total f (cs.get i)
termination_by t => sizeOf t
decreasing_by simpa only [List.get_eq_getElem] using (List.sizeOf_get cs i |>.trans (by simp))

abbrev cost := total Label.weight
abbrev marks := total Label.marks

inductive Valid : Skeleton → Prop where
  | node {a cs} (positive : 0 < a.weight)
      (ordinary : ∀ w, a = .plain w → cs.length ≤ w)
      (children : ∀ i : Fin cs.length, Valid (cs.get i)) : Valid (.node a cs)

theorem total_child (f : Label → ℕ) (a : Label) (cs : List Skeleton) (i : Fin cs.length) :
    total f (cs.get i) ≤ total f (.node a cs) := by
  rw [total]
  exact (Finset.single_le_sum (f := fun j : Fin cs.length => total f (cs.get j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left ..)

private theorem child_count {a cs} (v : Valid (.node a cs)) : cs.length ≤ cost (.node a cs) := by
  cases v with
  | node _ _ h =>
    have pos (x : Skeleton) (hx : Valid x) : 1 ≤ cost x := by
      cases hx with
      | node ha _ _ => rw [cost,total]; omega
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pos _ (h i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,mul_one] at hh
    exact hh.trans (by rw [cost,total]; omega)

private def fits (d : ℕ) : Label → Prop
  | .plain w => w ≤ d
  | .wide _ => True

private theorem degree_order {a b : Label} {d : ℕ}
    (ha : 0<a.weight) (hb : 0<b.weight) (fa : fits d a) (fb : fits d b) :
    a.degree d ≤ b.degree d ↔ a.LE b := by
  cases a <;> cases b <;> simp_all [Label.degree,Label.weight,Label.LE,fits] <;> omega

/-- Each represented vertex is internal. The omitted branches are exactly
leaves, and the selected branches carry the recursive representations. -/
inductive Rep (d : ℕ) : T Unit → Skeleton → Prop where
  | node {cs xs a} (f : Fin xs.length ↪ Fin cs.length)
      (positive : 0<a.weight) (bounded : fits d a)
      (deg : cs.length=a.degree d)
      (unused : ∀ i, i ∉ Set.range f → cs.get i=T.leaf ())
      (child : ∀ i, Rep d (cs.get (f i)) (xs.get i)) :
      Rep d (.node () cs) (.node a xs)

private theorem rep_nonleaf {d t x} (h : Rep d t x) : t ≠ T.leaf () := by
  cases h with
  | @node cs xs a f hp hf hd =>
    rintro h
    obtain rfl := T.node.inj h |>.2
    cases a <;> simp only [List.length_nil,Label.weight,Label.degree] at hp hd <;> omega

private theorem never_leaf {d s x} (hs : Rep d s x) : ¬ T.Emb s (T.leaf ()) := by
  intro e
  cases e with
  | sub hm _ => simp at hm
  | root _ ss _ f _ _ =>
    cases ss with
    | nil => exact rep_nonleaf hs rfl
    | cons _ _ => exact (f ⟨0,by simp⟩).elim0

theorem rep_reflect {d x y} (h : T.EmbR Label.LE x y) :
    ∀ {s t}, Rep d s x → Rep d t y → T.Emb s t := by
  induction h with
  | sub hm _ ih =>
    intro s t hs ht
    cases ht with
    | node f _ _ _ _ child =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
      exact .sub (List.get_mem _ _) (ih hs (child i))
  | root a b xs ys g hab hg _ ih =>
    intro s t hs ht
    cases hs with
    | @node cs _ _ f hp hf hd unused child =>
      cases ht with
      | @node ds _ _ k hp' hf' hd' _ child' =>
        have len : cs.length ≤ ds.length := hd ▸ hd' ▸ (degree_order hp hp' hf hf').2 hab
        let inc : Fin cs.length → Fin ds.length := Fin.castLE len
        have hin : Function.Injective inc := Fin.castLE_injective _
        obtain ⟨p,he⟩ := Equiv.Perm.exists_extending_pair (inc ∘ f) (k ∘ g)
          (hin.comp f.injective) (k.injective.comp hg)
        refine .root _ _ _ (p ∘ inc) (p.injective.comp hin) (fun i => ?_)
        by_cases hi : i ∈ Set.range f
        · obtain ⟨j,rfl⟩ := hi
          change T.Emb _ (ds.get (p (inc (f j))))
          rw [show p (inc (f j)) = k (g j) from he j]
          exact ih j (child j) (child' _)
        · rw [unused i hi]
          cases ds.get ((p ∘ inc) i)
          exact T.emb_leaf_root _ _

theorem rep_preserve {d s t} (h : T.Emb s t) :
    ∀ {x y}, Rep d s x → Rep d t y → T.EmbR Label.LE x y := by
  induction h with
  | sub hm e ih =>
    intro x y hs ht
    cases ht with
    | node f _ _ _ unused child =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
      have hi : i ∈ Set.range f := by
        by_contra hn
        exact never_leaf hs (unused i hn ▸ e)
      obtain ⟨j,rfl⟩ := hi
      exact .sub (List.get_mem _ _) (ih hs (child j))
  | root _ cs ds g hg he ih =>
    intro x y hs ht
    cases hs with
    | @node _ xs a f hp hf hd _ child =>
      cases ht with
      | @node _ ys b k hp' hf' hd' unused child' =>
        have hit (i : Fin xs.length) : ∃ j, k j = g (f i) := by
          by_contra h
          exact never_leaf (child i) (unused _ h ▸ he (f i))
        choose v hv using hit
        have len := Fintype.card_le_of_injective g hg
        simp only [Fintype.card_fin,hd,hd'] at len
        exact .root _ _ _ _ v ((degree_order hp hp' hf hf').1 len)
          (fun i j hij => f.injective (hg ((hv i).symm.trans ((congrArg k hij).trans (hv j)))))
          (fun i => ih (f i) (child i) (hv i ▸ child' (v i)))

private theorem sum_slots {cs : List (T Unit)} :
    ∑ i : Fin cs.length, (cs.get i).size = T.sizeL cs := by
  induction cs with
  | nil => simp [T.sizeL]
  | cons t ts ih =>
    change ∑ i : Fin (ts.length+1), _ = _
    rw [Fin.sum_univ_succ]
    simpa [T.sizeL] using congrArg (t.size+·) ih

private theorem selected_sum {n k : ℕ} (f : Fin n ↪ Fin k) (v : Fin k → ℕ)
    (hz : ∀ i, i ∉ Set.range f → v i = 0) :
    ∑ i, v (f i) = ∑ i, v i := by
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  apply hz
  rintro ⟨j,rfl⟩
  exact h (Finset.mem_map.mpr ⟨_,Finset.mem_univ j,rfl⟩)

theorem rep_size {d t x} (hr : Rep d t x) : t.size = 1 + cost x + d*marks x := by
  induction hr with
  | @node cs xs a f hp hf hd unused child ih =>
    let v := fun i : Fin cs.length => (cs.get i).size-1
    have sum := selected_sum f v (fun i hn => by dsimp only [v]; rw [unused i hn]; rfl)
    have each (i : Fin cs.length) : (cs.get i).size = 1 + v i := by
      dsimp only [v]; have := T.size_pos (cs.get i); omega
    have sub (i : Fin xs.length) : v (f i) = cost (xs.get i)+d*marks (xs.get i) := by
      dsimp only [v]; rw [ih]; omega
    have ss := @sum_slots cs
    simp only [each,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one,← sum,sub,← Finset.mul_sum] at ss
    have deg : a.degree d = a.weight+d*a.marks := by cases a <;> simp [Label.degree,Label.weight,Label.marks,Nat.add_comm]
    simp only [cost,marks,total,T.size,Nat.mul_add] at ss ⊢
    rw [← ss,hd,deg]
    omega

theorem rep_valid {d t x} (h : Rep d t x) : Valid x := by
  induction h with
  | node f hp _ hd _ _ ih =>
    refine .node hp (fun w he => ?_) ih
    subst he
    have := Fintype.card_le_of_injective f f.injective
    simpa [hd,Label.degree] using this

theorem rep_small_iff {d t x} (hr : Rep d t x) : ArityLE d t ↔ marks x=0 := by
  induction hr with
  | @node cs xs a f hp hf hd unused child ih =>
    have deg : cs.length ≤ d ↔ a.marks=0 := by
      rw [hd]; cases a <;> simp_all only [fits,Label.degree,Label.marks,Label.weight]; omega
    rw [marks,total,Nat.add_eq_zero_iff,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · rintro ⟨_,_,h,hc⟩
      exact ⟨deg.1 h,fun i _ => (ih i).1 (hc _ (List.get_mem _ _))⟩
    · rintro ⟨h,hh⟩
      refine .node _ _ (deg.2 h) ?_
      intro c hc
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
      by_cases hi : i ∈ Set.range f
      · obtain ⟨j,rfl⟩ := hi
        exact (ih j).2 (hh _ (Finset.mem_univ _))
      · rw [unused i hi]
        exact .node _ _ (by simp) (by simp)

theorem rep_widen_unmarked {d m t x} (hr : Rep d t x) (hm : d ≤ m) (hz : marks x = 0) :
    Rep m t x := by
  induction hr with
  | @node cs xs a f hp hf hd unused child ih =>
    have small := (rep_small_iff (.node f hp hf hd unused child)).2 hz
    cases small with
    | node _ _ hw hc =>
      cases a with
      | wide e =>
        simp only [Label.degree,Label.weight] at hd hp
        omega
      | plain w =>
        exact .node f hp (show w ≤ m from hf.trans hm) hd unused
          (fun i => ih i ((rep_small_iff (child i)).1 (hc _ (List.get_mem _ _))))

theorem extract (d : ℕ) : ∀ t : T Unit, t ≠ T.leaf () → ∃ x, Rep d t x
  | .node () cs, ht => by
    let I := {i : Fin cs.length // cs.get i ≠ T.leaf ()}
    let e := (Fintype.equivFin I).symm
    choose code rec using fun i : I => extract d (cs.get i.val) i.property
    let out := List.ofFn (fun i => code (e i))
    let f : Fin out.length ↪ Fin cs.length :=
      ((finCongr List.length_ofFn).trans e).toEmbedding.trans (Function.Embedding.subtype _)
    let a : Label := if cs.length ≤ d then .plain cs.length else .wide (cs.length-d)
    have hn : 0 < cs.length := List.length_pos_iff.mpr (fun hc => ht (hc ▸ rfl))
    refine ⟨.node a out,.node f ?_ ?_ ?_ ?_ ?_⟩
    · dsimp [a]; split <;> simp only [Label.weight] <;> omega
    · dsimp [a]; split <;> simp_all [fits]
    · dsimp [a]; split <;> simp only [Label.degree]; omega
    · intro i hi
      by_contra h
      exact hi ⟨((finCongr List.length_ofFn).trans e).symm ⟨i,h⟩,by simp [f]; rfl⟩
    · intro i
      change Rep d _ ((List.ofFn _).get i)
      rw [List.get_ofFn]; exact rec _
termination_by t _ => sizeOf t
decreasing_by
  all_goals exact (List.sizeOf_get cs i.val).trans (by simp)

theorem inflate {d x} (h : Valid x) (room : cost x ≤ d) : ∃ t, Rep d t x := by
  induction h with
  | @node a xs hp ordinary child ih =>
    choose t ht using fun i => ih i ((total_child _ a xs i).trans room)
    let kept := List.ofFn t
    let cs := kept ++ List.replicate (a.degree d-xs.length) (T.leaf ())
    have fit : fits d a := by
      have hw : a.weight ≤ cost (.node a xs) := by rw [cost,total]; omega
      cases a <;> simp_all only [fits,Label.weight]; omega
    have len : xs.length ≤ a.degree d := by
      cases a with
      | plain w => exact ordinary _ rfl
      | wide e => exact (child_count (.node hp ordinary child)).trans (room.trans (Nat.le_add_right ..))
    have lcs : cs.length = a.degree d := by simp [cs,kept]; omega
    let f : Fin xs.length ↪ Fin cs.length := Fin.castLEEmb (len.trans lcs.ge)
    refine ⟨.node () cs,.node f hp fit lcs ?_ ?_⟩
    · intro i hi
      have hn : xs.length ≤ i.val := by
        by_contra! h; exact hi ⟨⟨_,h⟩,Fin.ext rfl⟩
      change (kept ++ List.replicate _ (T.leaf ()))[i.val] = _
      rw [List.getElem_append_right (by simpa only [kept,List.length_ofFn] using hn),List.getElem_replicate]
    · intro i
      simpa [cs,kept,f,List.get_eq_getElem,List.getElem_append_left,Fin.castLEEmb] using ht i

/-- Width feasibility with zero-based cost control and exactly one mark. -/
def Feasible (q m : ℕ) : Prop :=
  ∃ l : List Skeleton, l.length = m ∧ BadR (T.EmbR Label.LE) l ∧
    ∀ i (hi : i < l.length), Valid l[i] ∧ marks l[i] = 1 ∧ cost l[i] ≤ q+i

theorem feasible_iff_opening {q m N : ℕ} (room : q+m < N-q) :
    Feasible q m ↔ HasOpening N q m := by
  constructor
  · rintro ⟨l,hl,hb,h⟩
    choose t ht using fun i : Fin l.length => inflate (d := N-q) (h i.val i.isLt).1
      ((h _ i.isLt).2.2.trans (by have := i.isLt; omega))
    refine ⟨List.ofFn t,⟨?_,?_⟩,by simpa only [List.length_ofFn] using hl,?_⟩
    · intro i hi
      have hi' : i < l.length := by simpa using hi
      simp only [List.getElem_ofFn]
      have hs := rep_size (ht ⟨i,hi'⟩)
      simp only [(h _ hi').2.1,Nat.mul_one] at hs
      have := (h _ hi').2.2
      omega
    · intro i j hj hij he
      have hj' : j < l.length := by simpa using hj
      simp only [List.getElem_ofFn] at he
      exact hb i j hij hj' (rep_preserve he (ht _) (ht _))
    · intro s hs ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      have := (rep_small_iff (ht i)).1 ha
      have := (h i i.isLt).2.1
      omega
  · rintro ⟨l,hl,hm,hw⟩
    have notLeaf (i : Fin l.length) : l.get i ≠ T.leaf () := by
      intro he
      have hs := hw _ (List.get_mem _ i)
      rw [he] at hs
      exact hs (.node _ _ (by simp) (by simp))
    choose code hc using fun i : Fin l.length => extract (N-q) (l.get i) (notLeaf i)
    refine ⟨List.ofFn code,by simpa only [List.length_ofFn] using hm,?_,?_⟩
    · intro i j hij hj he
      have hj' : j < l.length := by simpa using hj
      simp only [List.getElem_ofFn] at he
      exact hl.no_emb _ _ hj' hij (rep_reflect he (hc _) (hc _))
    · intro i hi
      let j : Fin l.length := ⟨i,by simpa using hi⟩
      have hj := j.isLt
      have hs := rep_size (hc j)
      have bound := hl.size_le i hj
      change (l.get j).size ≤ i+1+N at bound
      have pos : marks (code j) ≠ 0 := fun hz =>
        hw _ (List.get_mem _ j) ((rep_small_iff (hc j)).2 hz)
      have one : marks (code j) = 1 := by
        by_contra hn
        have h2 := Nat.mul_le_mul_left (N-q) (show 2 ≤ marks (code j) by omega)
        change i < l.length at hj
        omega
      simp only [one,Nat.mul_one] at hs
      simp only [List.getElem_ofFn]
      exact ⟨rep_valid (hc j),one,by change cost (code j) ≤ q+i; omega⟩

theorem feasible_mono {q r m : ℕ} (h : Feasible q m) (hr : q ≤ r) : Feasible r m := by
  obtain ⟨l,hl,hb,h⟩ := h
  exact ⟨l,hl,hb,fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.trans (by omega)⟩⟩

theorem feasible_take {q m k : ℕ} (h : Feasible q m) (hk : k ≤ m) : Feasible q k := by
  obtain ⟨l,hl,hb,h⟩ := h
  have len : (l.take k).length = k := by simp [hl,hk]
  refine ⟨l.take k,len,?_,?_⟩
  · intro i j hij hj
    simpa only [List.getElem_take] using hb i j hij (by omega)
  · intro i hi
    simpa only [List.getElem_take] using h i (by omega)

/-- Maximum controlled length, a finite natural for every starting width. -/
def L (q : ℕ) := sSup {m : ℕ | Feasible q m}

private theorem bounded (q : ℕ) : BddAbove {m : ℕ | Feasible q m} := by
  obtain ⟨B,hB⟩ := high_prefix_bounded q
  refine ⟨B,fun m hm => ?_⟩
  obtain ⟨l,hb,hl,hw⟩ := (feasible_iff_opening (N := 2*q+m+1) (by omega)).1 hm
  exact hl ▸ hB _ (by omega) l hb hw

theorem feasible_iff {q m : ℕ} : Feasible q m ↔ m ≤ L q := by
  have empty : Feasible q 0 := ⟨[],rfl,by simp [BadR],by simp⟩
  constructor
  · exact fun h => le_csSup (bounded q) h
  · exact feasible_take (Nat.sSup_mem ⟨0,empty⟩ (bounded q))

theorem L_mono : Monotone L := fun _ _ h => feasible_iff.mp (feasible_mono (feasible_iff.mpr le_rfl) h)

theorem diagonal (m : ℕ) : m ≤ L m :=
  feasible_iff.mp ((feasible_iff_opening (N := 4*m+1) (by omega)).2 (descending_stars (by omega)))

def Q (m : ℕ) := Nat.find (show ∃ q, m ≤ L q from ⟨m,diagonal m⟩)

theorem Q_spec (m : ℕ) : m ≤ L (Q m) := Nat.find_spec (p := fun q => m ≤ L q) _
theorem Q_min {q m : ℕ} (h : m ≤ L q) : Q m ≤ q := Nat.find_min' _ h

theorem width_eq_Q {N m : ℕ} (room : 3*m < N) : openingWidth N m = Q m := by
  have hw : openingWidth N m ≤ m := Nat.find_min' _ (Or.inl (descending_stars (by omega)))
  have h : HasOpening N (openingWidth N m) m ∨ openingWidth N m = m+1 := Nat.find_spec (p := fun q => HasOpening N q m ∨ q=m+1) _
  have hq := Q_min (diagonal m)
  exact le_antisymm (Nat.find_min' _ (Or.inl ((feasible_iff_opening (by omega)).1
    (feasible_iff.mpr (Q_spec m))))) (Q_min (feasible_iff.mp
      ((feasible_iff_opening (by omega)).2 (h.resolve_right (by omega)))))

theorem target_width_eq_Q {N : ℕ} (hN : 2^40 ≤ N) :
    openingWidth N (openingTarget N) = Q (openingTarget N) := by
  have := target_fits hN
  exact width_eq_Q (by omega)

end
end TreeLean.C.OneLabel.Marked
