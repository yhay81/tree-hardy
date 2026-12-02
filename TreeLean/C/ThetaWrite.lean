import TreeLean.C.QuantitativeStep
import TreeLean.Proof.PublishedHardyNorm

/-!
# Direct written-term compiler for quasi-order names

Every name `Y : Nm` compiles directly into an ordinary written term `writeName Y : Term false`
such that:
* `denote (writeName Y) = o Y`,
* `cost (writeName Y) ≤ 16 * (nameSize Y) ^ 2`, and
* `writeM Y : Term false` denotes `ϑ(Ω + o Y)` with `cost (writeM Y) ≤ 16 * (nameSize Y) ^ 2 + 6`.

Because every `prodL` and `tree` name has an epsilon-number ordinal, the natural sum `o (sumL Bs)`
equals the ordinary descending sum of its flattened non-`sumL` atoms (`naddL_eq_sum_of_eps`).
-/

open Ordinal

namespace TreeLean.C

open TreeLean FDW Theta PublishedHardy

noncomputable section

/-! ## Flattening `sumL` into epsilon-valued atoms -/

def flatten : Nm → List Nm
  | .sumL Bs => flattenL Bs
  | Y => [Y]
where
  flattenL : List Nm → List Nm
    | [] => []
    | B :: Bs => flatten B ++ flattenL Bs

theorem flatten_sumL (Bs : List Nm) : flatten (.sumL Bs) = Bs.flatMap flatten := by
  rw [flatten]
  induction Bs with
  | nil => rfl
  | cons B Bs ih => simp only [flatten.flattenL, List.flatMap_cons, ih]

theorem flatten_isEps : ∀ Y : Nm, ∀ A ∈ flatten Y, ω ^ o A = o A
  | .sumL Bs, A, hA => by
    rw [flatten_sumL, List.mem_flatMap] at hA
    obtain ⟨B, hB, hAB⟩ := hA
    have : sizeOf B < sizeOf (Nm.sumL Bs) := by
      have := List.sizeOf_lt_of_mem hB; simp only [Nm.sumL.sizeOf_spec]; omega
    exact flatten_isEps B A hAB
  | .prodL Bs, A, hA => by
    simp only [flatten, List.mem_singleton] at hA; subst hA; exact o_prodL_eps Bs
  | .tree V Ys, A, hA => by
    simp only [flatten, List.mem_singleton] at hA; subst hA
    rw [o_tree]
    exact oT_eps V.card fun a ha => by
      rw [oL_eq] at ha; obtain ⟨Z, _, rfl⟩ := List.mem_map.1 ha; exact o_lt_big Z
termination_by Y => sizeOf Y

theorem flatten_naddL : ∀ Y : Nm, naddL ((flatten Y).map o) = o Y
  | .sumL Bs => by
    rw [flatten_sumL, o_sumL, oL_eq]
    have ih : ∀ B ∈ Bs, naddL ((flatten B).map o) = o B := fun B hB =>
      have : sizeOf B < sizeOf (Nm.sumL Bs) := by
        have := List.sizeOf_lt_of_mem hB; simp only [Nm.sumL.sizeOf_spec]; omega
      flatten_naddL B
    induction Bs with
    | nil => rfl
    | cons B Bs ihBs =>
      simp only [List.flatMap_cons, List.map_append, naddL_append, List.map_cons, naddL]
      rw [ih B (by simp), ihBs (fun C hC => ih C (List.mem_cons_of_mem _ hC))]
  | .prodL Bs => by simp [flatten, naddL]
  | .tree V Ys => by simp [flatten, naddL]
termination_by Y => sizeOf Y

theorem flatten_size : ∀ Y : Nm, namesSize (flatten Y) ≤ nameSize Y
  | .sumL Bs => by
    rw [flatten_sumL]
    have ih : ∀ B ∈ Bs, namesSize (flatten B) ≤ nameSize B := fun B hB =>
      have : sizeOf B < sizeOf (Nm.sumL Bs) := by
        have := List.sizeOf_lt_of_mem hB; simp only [Nm.sumL.sizeOf_spec]; omega
      flatten_size B
    have hsum : namesSize (Bs.flatMap flatten) ≤ namesSize Bs := by
      induction Bs with
      | nil => simp [namesSize]
      | cons B Bs ihBs =>
        rw [List.flatMap_cons, namesSize_append, namesSize]
        exact Nat.add_le_add (ih B (by simp)) (ihBs fun C hC => ih C (List.mem_cons_of_mem _ hC))
    simp only [nameSize]; omega
  | .prodL Bs => by simp [flatten, namesSize]
  | .tree V Ys => by simp [flatten, namesSize]
termination_by Y => sizeOf Y

theorem flatten_sizeOf_le : ∀ Y : Nm, ∀ A ∈ flatten Y, sizeOf A ≤ sizeOf Y
  | .sumL Bs, A, hA => by
    rw [flatten_sumL, List.mem_flatMap] at hA
    obtain ⟨B, hB, hAB⟩ := hA
    have hlt : sizeOf B < sizeOf (Nm.sumL Bs) := by
      have := List.sizeOf_lt_of_mem hB; simp only [Nm.sumL.sizeOf_spec]; omega
    exact (flatten_sizeOf_le B A hAB).trans hlt.le
  | .prodL _, A, hA => by simp only [flatten, List.mem_singleton] at hA; subst hA; exact le_rfl
  | .tree _ _, A, hA => by simp only [flatten, List.mem_singleton] at hA; subst hA; exact le_rfl
termination_by Y => sizeOf Y

theorem flatten_sizeOf_lt_list {Bs : List Nm} {A : Nm} (hA : A ∈ Bs.flatMap flatten) :
    sizeOf A < sizeOf Bs := by
  rw [List.mem_flatMap] at hA
  obtain ⟨B, hB, hAB⟩ := hA
  exact (flatten_sizeOf_le B A hAB).trans_lt (List.sizeOf_lt_of_mem hB)

/-! ## Sorting atoms by descending ordinal value and compiling to `Term` -/

def sortByO (l : List Nm) : List Nm :=
  l.mergeSort (fun A B => decide (o B ≤ o A))

theorem sortByO_perm (l : List Nm) : (sortByO l).Perm l := List.mergeSort_perm _ _

theorem sortByO_pairwise (l : List Nm) : ((sortByO l).map o).Pairwise (· ≥ ·) := by
  have h := List.pairwise_mergeSort (le := fun A B : Nm => decide (o B ≤ o A))
    (fun a b c hab hbc => by simp at *; exact le_trans hbc hab)
    (fun a b => by simpa using le_total (o b) (o a)) l
  rw [List.pairwise_map]
  exact h.imp (fun h => by simpa using h)

theorem namesSize_perm {l l' : List Nm} (h : l.Perm l') : namesSize l = namesSize l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [namesSize, ih]
  | swap x y l => simp [namesSize]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def sumTerms : List Term → Term
  | [] => .zero
  | [t] => t
  | t :: ts => .add t (sumTerms ts)

theorem denote_sumTerms : ∀ ts : List Term, denote (sumTerms ts) = (ts.map denote).sum
  | [] => rfl
  | [t] => by simp [sumTerms]
  | t :: u :: ts => by
    simp only [sumTerms, denote, List.map_cons, List.sum_cons]
    rw [denote_sumTerms (u :: ts)]; simp

theorem cost_sumTerms : ∀ ts : List Term, cost (sumTerms ts) ≤ (ts.map cost).sum + ts.length + 1
  | [] => by simp [sumTerms, cost]
  | [t] => by simp [sumTerms]; omega
  | t :: u :: ts => by
    have ih := cost_sumTerms (u :: ts)
    simp only [sumTerms, cost, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- Compile any quasi-order name `Y` into an ordinary written term denoting `o Y`. -/
def writeName : Nm → Term
  | .sumL Bs =>
    let atoms := sortByO (Bs.flatMap flatten)
    sumTerms (atoms.attach.map fun ⟨A, hA⟩ =>
      have hlt : sizeOf A < sizeOf (Nm.sumL Bs) := by
        have := flatten_sizeOf_lt_list ((sortByO_perm _).subset hA)
        simp only [Nm.sumL.sizeOf_spec]; omega
      writeName A)
  | .prodL Bs =>
    let atoms := sortByO (Bs.flatMap flatten)
    .theta (.digit (.theta .zero) (.theta .zero)
      (sumTerms (atoms.attach.map fun ⟨A, hA⟩ =>
        have hlt : sizeOf A < sizeOf (Nm.prodL Bs) := by
          have := flatten_sizeOf_lt_list ((sortByO_perm _).subset hA)
          simp only [Nm.prodL.sizeOf_spec]; omega
        writeName A)))
  | .tree V Ys =>
    .theta (.add (.digit (.theta .zero) (.theta .zero) .zero)
      (.digit (.theta (.theta .zero)) (numeral V.card)
        (poly (Ys.reverse.attach.map fun ⟨Y, hY⟩ =>
          have hlt : sizeOf Y < sizeOf (Nm.tree V Ys) := by
            have := List.sizeOf_lt_of_mem (List.mem_reverse.1 hY)
            simp only [Nm.tree.sizeOf_spec]; omega
          writeName Y))))
termination_by Y => sizeOf Y
decreasing_by all_goals exact hlt

private theorem denote_sorted_atoms {Bs : List Nm}
    (ih : ∀ A ∈ sortByO (Bs.flatMap flatten), denote (writeName A) = o A) :
    denote (sumTerms ((sortByO (Bs.flatMap flatten)).map writeName)) = naddL (oL Bs) := by
  let atoms := sortByO (Bs.flatMap flatten)
  have hperm : atoms.Perm (Bs.flatMap flatten) := sortByO_perm _
  rw [denote_sumTerms, List.map_map]
  have hmap : atoms.map (denote ∘ writeName) = atoms.map o :=
    List.map_congr_left fun A hA => ih A hA
  rw [hmap]
  have heps : ∀ x ∈ atoms.map o, ω ^ x = x := by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
    exact flatten_isEps (.sumL Bs) A (by rw [flatten_sumL]; exact hperm.subset hA)
  rw [← naddL_eq_sum_of_eps heps (sortByO_pairwise _),
    naddL_perm (hperm.map o), ← flatten_sumL, flatten_naddL, o_sumL]

theorem denote_writeName : ∀ (n : ℕ) (Y : Nm), sizeOf Y ≤ n → denote (writeName Y) = o Y
  | 0, Y, h => by cases Y <;> simp at h
  | n + 1, .sumL Bs, h => by
    rw [writeName]
    have hmap : ((sortByO (Bs.flatMap flatten)).attach.map fun ⟨A, _⟩ => writeName A) =
        (sortByO (Bs.flatMap flatten)).map writeName := by
      conv_rhs => rw [← List.attach_map_subtype_val (sortByO (Bs.flatMap flatten))]
      rw [List.map_map]; rfl
    rw [hmap, o_sumL]
    refine denote_sorted_atoms fun A hA => denote_writeName n A ?_
    have := flatten_sizeOf_lt_list ((sortByO_perm _).subset hA)
    simp only [Nm.sumL.sizeOf_spec] at h; omega
  | n + 1, .prodL Bs, h => by
    rw [writeName]
    have hmap : ((sortByO (Bs.flatMap flatten)).attach.map fun ⟨A, _⟩ => writeName A) =
        (sortByO (Bs.flatMap flatten)).map writeName := by
      conv_rhs => rw [← List.attach_map_subtype_val (sortByO (Bs.flatMap flatten))]
      rw [List.map_map]; rfl
    rw [hmap, o_prodL]
    have hsum : denote (sumTerms ((sortByO (Bs.flatMap flatten)).map writeName)) = naddL (oL Bs) := by
      refine denote_sorted_atoms fun A hA => denote_writeName n A ?_
      have := flatten_sizeOf_lt_list ((sortByO_perm _).subset hA)
      simp only [Nm.prodL.sizeOf_spec] at h; omega
    simp only [denote, collapse_zero, opow_one, mul_one, hsum]
  | n + 1, .tree V Ys, h => by
    rw [writeName]
    have hmap : (Ys.reverse.attach.map fun ⟨Y, _⟩ => writeName Y) = Ys.reverse.map writeName := by
      conv_rhs => rw [← List.attach_map_subtype_val Ys.reverse]
      rw [List.map_map]; rfl
    rw [hmap, o_tree, oT]
    have h1 : collapse 1 = ω := by simpa only [Nat.cast_one, opow_one] using collapse_nat 1
    have hYs : (Ys.reverse.map writeName).map denote = (oL Ys).reverse := by
      rw [List.map_map, oL_eq, ← List.map_reverse]
      exact List.map_congr_left fun Y hY => denote_writeName n Y (by
        have := List.sizeOf_lt_of_mem (List.mem_reverse.1 hY)
        simp only [Nm.tree.sizeOf_spec] at h; omega)
    simp only [denote, collapse_zero, opow_one, mul_one, add_zero, h1, denote_numeral,
      denote_poly, hYs, weight, add_assoc]

theorem denote_writeName_eq (Y : Nm) : denote (writeName Y) = o Y :=
  denote_writeName (sizeOf Y) Y le_rfl

/-! ## Quadratic cost bound `cost (writeName Y) ≤ 16 * (nameSize Y) ^ 2` -/

private theorem cost_poly_le : ∀ ts : List Term,
    cost (poly ts) ≤ (ts.map cost).sum + 1 + 2 * ts.length * (ts.length + 1)
  | [] => by simp [poly, cost]
  | t :: ts => by
    have ih := cost_poly_le ts
    cases t with
    | marker h _ _ => nomatch h
    | row h _ _ _ _ => nomatch h
    | zero =>
      simp only [poly, List.map_cons, List.sum_cons, List.length_cons, cost] at ih ⊢
      nlinarith
    | add _ _ =>
      simp only [poly, List.map_cons, List.sum_cons, List.length_cons, cost, cost_numeral] at ih ⊢
      nlinarith
    | theta _ =>
      simp only [poly, List.map_cons, List.sum_cons, List.length_cons, cost, cost_numeral] at ih ⊢
      nlinarith
    | digit _ _ _ =>
      simp only [poly, List.map_cons, List.sum_cons, List.length_cons, cost, cost_numeral] at ih ⊢
      nlinarith

private theorem cost_poly_singleton (t : Term) : cost (poly [t]) ≤ cost t + 3 := by
  cases t with
  | marker h _ _ => nomatch h
  | row h _ _ _ _ => nomatch h
  | zero => simp [poly, cost]
  | add _ _ => simp [poly, cost, numeral]; omega
  | theta _ => simp [poly, cost, numeral]; omega
  | digit _ _ _ => simp [poly, cost, numeral]; omega

private theorem sum_sq_le_sq_sum : ∀ l : List ℕ, (l.map fun x => x ^ 2).sum ≤ l.sum ^ 2
  | [] => by simp
  | x :: l => by
    have ih := sum_sq_le_sq_sum l
    simp only [List.map_cons, List.sum_cons]
    have hsq : (x + l.sum) ^ 2 = x ^ 2 + 2 * x * l.sum + l.sum ^ 2 := by ring
    nlinarith

private theorem sum_sq_gap : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) →
    (l.map fun x => x ^ 2).sum + l.length * (l.length - 1) ≤ l.sum ^ 2
  | [], _ => by simp
  | x :: l, h => by
    have hx : 1 ≤ x := h x (by simp)
    have hl : ∀ y ∈ l, 1 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ih := sum_sq_gap l hl
    have hsum_ge : l.length ≤ l.sum := by
      clear ih hx h
      induction l with
      | nil => simp
      | cons y l' ih' =>
        have hy := hl y (by simp)
        have := ih' fun z hz => hl z (List.mem_cons_of_mem _ hz)
        simp only [List.length_cons, List.sum_cons]; omega
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
    have h1 : (x + l.sum) ^ 2 = x ^ 2 + 2 * x * l.sum + l.sum ^ 2 := by ring
    have h2 : (l.length + 1) * l.length ≤ l.length * (l.length - 1) + 2 * l.length := by
      cases l with
      | nil => simp
      | cons _ l' => simp only [List.length_cons, Nat.add_sub_cancel]; nlinarith
    have h3 : l.length ≤ x * l.sum := by nlinarith
    nlinarith

private theorem cost_sorted_atoms {Bs : List Nm}
    (ih : ∀ A ∈ sortByO (Bs.flatMap flatten), cost (writeName A) ≤ 16 * (nameSize A) ^ 2) :
    cost (sumTerms ((sortByO (Bs.flatMap flatten)).map writeName)) ≤
      16 * (namesSize Bs) ^ 2 + namesSize Bs + 1 := by
  let atoms := sortByO (Bs.flatMap flatten)
  have hsz : namesSize atoms ≤ namesSize Bs := by
    rw [namesSize_perm (sortByO_perm _)]
    clear ih atoms
    induction Bs with
    | nil => simp [namesSize]
    | cons B Bs ihBs =>
      rw [List.flatMap_cons, namesSize_append, namesSize]
      exact Nat.add_le_add (flatten_size B) ihBs
  have hlen : atoms.length ≤ namesSize atoms := (forest_weight atoms).1
  have hcsum : ((atoms.map writeName).map cost).sum ≤ 16 * (namesSize atoms) ^ 2 := by
    have h1 : ((atoms.map writeName).map cost).sum ≤ (atoms.map fun A => 16 * (nameSize A) ^ 2).sum := by
      have aux : ∀ as : List Nm, (∀ A ∈ as, cost (writeName A) ≤ 16 * (nameSize A) ^ 2) →
          ((as.map writeName).map cost).sum ≤ (as.map fun A => 16 * (nameSize A) ^ 2).sum := by
        intro as has
        induction as with
        | nil => simp
        | cons A as iha =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (has A (by simp)) (iha fun B hB => has B (List.mem_cons_of_mem _ hB))
      exact aux atoms ih
    have h2 : (atoms.map fun A => 16 * (nameSize A) ^ 2).sum =
        16 * ((atoms.map nameSize).map fun x => x ^ 2).sum := by
      have aux : ∀ as : List Nm, (as.map fun A => 16 * (nameSize A) ^ 2).sum =
          16 * ((as.map nameSize).map fun x => x ^ 2).sum := by
        intro as
        induction as with
        | nil => simp
        | cons A as iha => simp only [List.map_cons, List.sum_cons, iha, Nat.mul_add]
      exact aux atoms
    have h3 : (atoms.map nameSize).sum = namesSize atoms := by
      have aux : ∀ as : List Nm, (as.map nameSize).sum = namesSize as := by
        intro as
        induction as with
        | nil => rfl
        | cons A as iha => simp [namesSize, iha]
      exact aux atoms
    rw [h2] at h1
    have hsq := sum_sq_le_sq_sum (atoms.map nameSize)
    rw [h3] at hsq
    nlinarith
  have hst := cost_sumTerms (atoms.map writeName)
  simp only [List.length_map] at hst
  have hsq_le : (namesSize atoms) ^ 2 ≤ (namesSize Bs) ^ 2 := Nat.pow_le_pow_left hsz 2
  nlinarith

theorem cost_writeName_aux : ∀ (n : ℕ) (Y : Nm), sizeOf Y ≤ n → cost (writeName Y) ≤ 16 * (nameSize Y) ^ 2
  | 0, Y, h => by cases Y <;> simp at h
  | n + 1, .sumL Bs, h => by
    rw [writeName]
    have hmap : ((sortByO (Bs.flatMap flatten)).attach.map fun ⟨A, _⟩ => writeName A) =
        (sortByO (Bs.flatMap flatten)).map writeName := by
      conv_rhs => rw [← List.attach_map_subtype_val (sortByO (Bs.flatMap flatten))]
      rw [List.map_map]; rfl
    rw [hmap]
    have hc := @cost_sorted_atoms Bs fun A hA => cost_writeName_aux n A (by
      have := flatten_sizeOf_lt_list ((sortByO_perm _).subset hA)
      simp only [Nm.sumL.sizeOf_spec] at h; omega)
    simp only [nameSize]
    have hsq : (namesSize Bs + 1) ^ 2 = (namesSize Bs) ^ 2 + 2 * namesSize Bs + 1 := by ring
    nlinarith
  | n + 1, .prodL Bs, h => by
    rw [writeName]
    have hmap : ((sortByO (Bs.flatMap flatten)).attach.map fun ⟨A, _⟩ => writeName A) =
        (sortByO (Bs.flatMap flatten)).map writeName := by
      conv_rhs => rw [← List.attach_map_subtype_val (sortByO (Bs.flatMap flatten))]
      rw [List.map_map]; rfl
    rw [hmap]
    have hc := @cost_sorted_atoms Bs fun A hA => cost_writeName_aux n A (by
      have := flatten_sizeOf_lt_list ((sortByO_perm _).subset hA)
      simp only [Nm.prodL.sizeOf_spec] at h; omega)
    simp only [cost, nameSize]
    have hsq : (namesSize Bs + 1) ^ 2 = (namesSize Bs) ^ 2 + 2 * namesSize Bs + 1 := by ring
    nlinarith
  | n + 1, .tree V Ys, h => by
    rw [writeName]
    have hmap : (Ys.reverse.attach.map fun ⟨Y, _⟩ => writeName Y) = Ys.reverse.map writeName := by
      conv_rhs => rw [← List.attach_map_subtype_val Ys.reverse]
      rw [List.map_map]; rfl
    rw [hmap]
    have ih : ∀ Y ∈ Ys.reverse, cost (writeName Y) ≤ 16 * (nameSize Y) ^ 2 := fun Y hY =>
      cost_writeName_aux n Y (by
        have := List.sizeOf_lt_of_mem (List.mem_reverse.1 hY)
        simp only [Nm.tree.sizeOf_spec] at h; omega)
    have hcsum : ((Ys.reverse.map writeName).map cost).sum ≤
        16 * ((Ys.reverse.map nameSize).map fun x => x ^ 2).sum := by
      have aux : ∀ L : List Nm, (∀ Y ∈ L, cost (writeName Y) ≤ 16 * (nameSize Y) ^ 2) →
          ((L.map writeName).map cost).sum ≤ 16 * ((L.map nameSize).map fun x => x ^ 2).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons Y L ihL =>
          simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          exact Nat.add_le_add (hL Y (by simp)) (ihL fun Z hZ => hL Z (List.mem_cons_of_mem _ hZ))
      exact aux Ys.reverse ih
    have hsum_eq : (Ys.reverse.map nameSize).sum = namesSize Ys := by
      have hperm : Ys.reverse.Perm Ys := List.reverse_perm Ys
      have h1 : (Ys.reverse.map nameSize).sum = (Ys.map nameSize).sum := (hperm.map nameSize).sum_eq
      rw [h1]
      have aux : ∀ L : List Nm, (L.map nameSize).sum = namesSize L := by
        intro L
        induction L with
        | nil => rfl
        | cons Y L ihL => simp [namesSize, ihL]
      exact aux Ys
    have hpos : ∀ x ∈ Ys.reverse.map nameSize, 1 ≤ x := by
      intro x hx; obtain ⟨Y, _, rfl⟩ := List.mem_map.1 hx; cases Y <;> simp [nameSize]
    have hgap := sum_sq_gap (Ys.reverse.map nameSize) hpos
    simp only [List.length_map, List.length_reverse, hsum_eq] at hgap
    simp only [cost, cost_numeral, nameSize]
    cases hYs : Ys with
    | nil =>
      simp [poly, cost, namesSize]
      have hsq : (V.card + 1) ^ 2 = V.card ^ 2 + 2 * V.card + 1 := by ring
      nlinarith
    | cons Y0 Yt =>
      cases Yt with
      | nil =>
        have h1 : cost (poly [writeName Y0]) ≤ cost (writeName Y0) + 3 := cost_poly_singleton _
        have hY0 : cost (writeName Y0) ≤ 16 * (nameSize Y0) ^ 2 := ih Y0 (by simp [hYs])
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_singleton,
          namesSize, Nat.add_zero]
        have hsq : (nameSize Y0 + V.card + 1) ^ 2 =
            (nameSize Y0) ^ 2 + 2 * nameSize Y0 * V.card + 2 * nameSize Y0 +
              V.card ^ 2 + 2 * V.card + 1 := by ring
        nlinarith
      | cons Y1 Yt' =>
        have hp := cost_poly_le (Ys.reverse.map writeName)
        simp only [List.length_map, List.length_reverse] at hp
        have hm2 : 2 ≤ Ys.length := by rw [hYs]; simp
        have h4m : 2 * Ys.length * (Ys.length + 1) ≤ 16 * (Ys.length * (Ys.length - 1)) := by
          rw [hYs]; simp only [List.length_cons, Nat.add_sub_cancel]; nlinarith
        rw [← hYs]
        have hsq : (namesSize Ys + V.card + 1) ^ 2 =
            (namesSize Ys) ^ 2 + 2 * namesSize Ys * V.card + 2 * namesSize Ys +
              V.card ^ 2 + 2 * V.card + 1 := by ring
        nlinarith

theorem cost_writeName (Y : Nm) : cost (writeName Y) ≤ 16 * (nameSize Y) ^ 2 :=
  cost_writeName_aux (sizeOf Y) Y le_rfl

/-! ## Written terms for `M(Y) = ϑ(Ω + o Y)`, `M(Y) · 2`, and `M(Y) + ω^3` -/

def writeM (Y : Nm) : Term := .theta (.digit (.theta .zero) (.theta .zero) (writeName Y))

theorem denote_writeM (Y : Nm) : denote (writeM Y) = collapse (big + o Y) := by
  simp only [writeM, denote, collapse_zero, opow_one, mul_one, denote_writeName_eq]

theorem cost_writeM (Y : Nm) : cost (writeM Y) ≤ 16 * (nameSize Y) ^ 2 + 6 := by
  have h := cost_writeName Y
  simp only [writeM, cost]; omega

theorem termValue_lift (t : Term false) : termValue collapse (liftTerm t) = denote t := by
  induction t with
  | zero => rfl
  | add _ _ ia ib => simp only [liftTerm, termValue, denote, ia, ib]
  | theta _ ia => simp only [liftTerm, termValue, denote, ia]
  | digit _ _ _ ie ic it => simp only [liftTerm, termValue, denote, ie, ic, it]
  | marker h _ _ => nomatch h
  | row h _ _ _ _ => nomatch h

end
end TreeLean.C
