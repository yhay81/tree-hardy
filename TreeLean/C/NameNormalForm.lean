import TreeLean.C.OneLabelCap

/-! # Normal forms for the ordinal of an order name

Natural sum merges the Cantor summands. Tree constructors can discard leading
zero arguments and collapse a fixed point onto its last argument. Both
operations have explicit bounds in the project's weighted norm `ts`.
-/
open Ordinal
namespace TreeLean.C
noncomputable section

private def exponent (t : VT) := log ω t.repr

private theorem power_of_phi (t : VT) (h : t.isPhi = true) : ω ^ exponent t = t.repr := by
  cases t with
  | zero | add => simp [VT.isPhi] at h
  | phi l as g =>
    obtain ⟨e, he⟩ := repr_phi_opow l as g
    simp [exponent, he, log_opow one_lt_omega0]

private theorem repr_of_list (xs : List VT) : (ofList xs).repr = (xs.map VT.repr).sum := by
  match xs with
  | [] => simp [ofList, repr_zero]
  | [x] => simp [ofList]
  | x :: y :: ys => rw [ofList_cons_cons, repr_add, repr_of_list (y :: ys)]; rfl

private theorem repr_summands (t : VT) : ((summands t).map VT.repr).sum = t.repr := by
  cases t with
  | zero => simp [summands, repr_zero]
  | phi => simp [summands]
  | add p r => simp [summands, repr_summands r, repr_add]

private theorem repr_sorted {xs : List VT} (hp : ∀ x ∈ xs, x.isPhi = true)
    (hs : xs.Pairwise (fun a b => b.repr ≤ a.repr)) :
    (xs.map VT.repr).sum = S (xs.map exponent) := by
  have he : (xs.map exponent).Pairwise (· ≥ ·) := List.pairwise_map.2
    (hs.imp fun h => log_mono_right ω h)
  rw [S, sortDesc_eq_of_pairwise he, sumW, List.map_map]
  congr 1
  exact List.map_congr_left fun x hx => (power_of_phi x (hp x hx)).symm

/-- The ordinary ordinal value of the existing normal-form natural sum. -/
theorem repr_nsum {a b : VT} (ha : NF a) (hb : NF b) :
    (nsum a b).repr = nadd a.repr b.repr := by
  have term (x : VT) (h : NF x) : x.repr = S ((summands x).map exponent) :=
    (repr_summands x).symm.trans (repr_sorted (fun y hy => ((summands_spec x h).1 y hy).2)
      (summands_spec x h).2.1)
  let xs := summands a ++ summands b
  change (ofList (sortR xs)).repr = _
  rw [repr_of_list, repr_sorted _ (sortR_pairwise xs), term a ha, term b hb, nadd_S]
  · rw [← List.map_append]; exact S_congr ((sortR_perm xs).map _)
  · intro x hx
    rcases List.mem_append.1 ((sortR_perm xs).subset hx) with hx | hx
    · exact ((summands_spec _ ha).1 x hx).2
    · exact ((summands_spec _ hb).1 x hx).2

theorem nadd_one (x : Ordinal.{0}) : nadd x 1 = x + 1 := by
  obtain ⟨l, rfl⟩ := exists_S_eq x
  have h1 : S [0] = 1 := by simp [S, sortDesc, sumW]
  rw [← h1, nadd_S, h1]
  let s := sortDesc l
  have hp : (s ++ [0]).Pairwise (· ≥ ·) :=
    List.pairwise_append.2 ⟨sortDesc_pairwise _, by simp, by simp⟩
  rw [← S_congr ((sortDesc_perm l).append (List.Perm.refl [0])),
    S, sortDesc_eq_of_pairwise hp]
  simp [sumW, S, s]

/-- A normal form with exactly the given ordinal and norm at most the budget. -/
def HasForm (α : Ordinal.{0}) (n : ℕ) : Prop := ∃ t : VT, NF t ∧ t.repr = α ∧ ts t ≤ n

/-- A strict upper bound costs two additional norm units. -/
theorem HasForm.succ {α : Ordinal.{0}} {n : ℕ} (h : HasForm α n) : HasForm (α+1) (n+2) := by
  obtain ⟨t,ht,hv,hn⟩ := h
  refine ⟨nsum t VT.one, NF_nsum ht NF_one1, ?_, ?_⟩
  · rw [repr_nsum ht NF_one1, repr_one1, nadd_one, hv]
  · rw [ts_nsum ht NF_one1, ts_one]; omega

private theorem form_phi (l : ℕ) (as : List VT) (g : VT) (hg : NF g)
    (ha : ∀ a ∈ as, NF a ∧ a.repr < (VT.phi l as g).repr) :
    HasForm (VT.phi l as g).repr (ts (VT.phi l as g)) := by
  by_cases hz : as.head? = some VT.zero
  · obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.1 hz
    have eqv : (VT.phi l (VT.zero :: xs) g).repr = (VT.phi l xs g).repr := by
      simp [repr_phi, repr_zero, Phi_zero_cons]
    obtain ⟨b, hb, hv, hn⟩ := form_phi l xs g hg (fun a h => by
      simpa only [← eqv] using ha a (List.mem_cons_of_mem _ h))
    refine ⟨b, hb, hv.trans eqv.symm, hn.trans ?_⟩
    simp only [ts_phi, List.length_cons, List.map_cons, List.sum_cons, show ts VT.zero = 0 by rw [ts], zero_add]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hle : g.repr ≤ (VT.phi l as g).repr := by rw [repr_phi]; exact le_Phi (nf_levelBase l) _ _
    rcases hle.lt_or_eq with h | h
    · exact ⟨_, (NF_phi_iff ..).2 ⟨ha, hg, h, hz⟩, rfl, le_rfl⟩
    · refine ⟨g, hg, h, ?_⟩
      rw [ts_phi]; nlinarith
termination_by as.length

private theorem form_pow {a : Ordinal.{0}} {n : ℕ} (ha : HasForm a n) :
    HasForm (ω ^ a) (2*(1+n)) := by
  obtain ⟨t, ht, rfl, hn⟩ := ha
  obtain ⟨b, hb, hv, h⟩ := form_phi 0 [] t ht (by simp)
  refine ⟨b, hb, hv.trans (by rw [repr_phi]; rfl), ?_⟩
  simp [ts_phi] at h; omega

private theorem form_sum {xs : List VT} (hs : ∀ x ∈ xs, NF x) :
    HasForm (naddL (xs.map VT.repr)) ((xs.map ts).sum) := by
  induction xs with
  | nil => exact ⟨VT.zero, NF_zero, repr_zero, by rw [ts]; rfl⟩
  | cons x xs ih =>
    have hx := hs x (by simp)
    obtain ⟨b, hb, hv, hn⟩ := ih fun a h => hs a (List.mem_cons_of_mem _ h)
    exact ⟨_, NF_nsum hx hb, by simpa [naddL, hv] using repr_nsum hx hb,
      by simpa [ts_nsum hx hb] using Nat.add_le_add_left hn (ts x)⟩

private theorem list_forms {α : Type} (xs : List α) (f : α → Ordinal.{0}) (K : ℕ)
    (h : ∀ x ∈ xs, HasForm (f x) K) : ∃ bs : List VT,
    bs.map VT.repr = xs.map f ∧ (∀ b ∈ bs, NF b) ∧
    bs.length = xs.length ∧ (bs.map ts).sum ≤ xs.length * K := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb, hval, hnorm⟩ := h x (by simp)
    obtain ⟨bs, hvs, hns, hlen, hsum⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨b :: bs, by simp [hval, hvs], ?_, by simp [hlen], ?_⟩
    · simpa using And.intro hb hns
    · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

/-- A uniform numerical budget for the ordinal of a name with at most `s` constructors
(including its variadic label entries). -/
def formBudget : ℕ → ℕ
  | 0 => 1
  | s+1 => 16 * (s+2)^2 * (formBudget s + 1)

theorem forest_weight (xs : List Nm) : xs.length ≤ OneLabel.namesSize xs ∧
    ∀ x ∈ xs, OneLabel.nameSize x ≤ OneLabel.namesSize xs := by
  induction xs with
  | nil => simp [OneLabel.namesSize]
  | cons x xs ih =>
    have hp : 0 < OneLabel.nameSize x := by cases x <;> simp [OneLabel.nameSize]
    simp only [List.length_cons, OneLabel.namesSize, List.mem_cons, forall_eq_or_imp]
    refine ⟨by omega, by omega, fun x hx => ?_⟩
    have := ih.2 x hx; omega

/-- Normalize the exact ordinal of any order name, including names after arbitrary residual steps. -/
theorem name_hasForm_with (v : Nm → Ordinal.{0})
    (hsum : ∀ ys, v (.sumL ys) = naddL (ys.map v))
    (hprod : ∀ ys, v (.prodL ys) = ω ^ naddL ((ys.map v).map fun a => ω^a))
    (htree : ∀ V ys, let xs := ys.map v
      (∀ x ∈ xs, x < v (.tree V ys)) ∧
      ∃ g, (g = naddL xs ∨ g = naddL xs + 1) ∧
        Phi (levelBase V.card) (xs.drop 1).reverse g = v (.tree V ys)) : ∀ (s : ℕ) (Y : Nm), OneLabel.nameSize Y ≤ s → HasForm (v Y) (formBudget s)
  | 0, Y, hy => by cases Y <;> simp [OneLabel.nameSize] at hy
  | s+1, Y, hy => by
    have inputs (ys : List Nm) (hw : OneLabel.namesSize ys ≤ s) :
        ∀ y ∈ ys, HasForm (v y) (formBudget s) := fun y h =>
      name_hasForm_with v hsum hprod htree s y (((forest_weight ys).2 y h).trans hw)
    cases Y with
    | sumL ys =>
      simp only [OneLabel.nameSize] at hy
      have hw : OneLabel.namesSize ys ≤ s := by omega
      obtain ⟨bs,hv,hf,hl,hn⟩ := list_forms ys v _ (inputs ys hw)
      obtain ⟨b,hb,hval,hbnd⟩ := form_sum hf
      refine ⟨b,hb,by rwa [hv, ← hsum] at hval, ?_⟩
      have hh := (forest_weight ys).1.trans hw
      rw [formBudget]; nlinarith [Nat.mul_le_mul_right (formBudget s) hh]
    | prodL ys =>
      simp only [OneLabel.nameSize] at hy
      have hw : OneLabel.namesSize ys ≤ s := by omega
      obtain ⟨bs,hv,hf,hl,hn⟩ := list_forms ys (fun y => ω ^ v y) _ (fun y h => form_pow (inputs ys hw y h))
      obtain ⟨b,hb,hval,hbnd⟩ := form_pow (form_sum hf)
      refine ⟨b,hb,?_, ?_⟩
      · simpa [hprod, List.map_map, hv, Function.comp_def] using hval
      · have hh := (forest_weight ys).1.trans hw
        rw [formBudget]; nlinarith [Nat.mul_le_mul_right (2*(1+formBudget s)) hh]
    | tree V ys =>
      simp only [OneLabel.nameSize] at hy
      have hw : OneLabel.namesSize ys ≤ s := by omega
      have hh := (forest_weight ys).1.trans hw
      obtain ⟨bs,hv,hf,hl,hn⟩ := list_forms ys v _ (inputs ys hw)
      obtain ⟨b,hb,hval,hbnd⟩ := form_sum hf
      obtain ⟨hbelow,c,hc,heq⟩ := htree V ys
      have base : HasForm (naddL (ys.map v)) (ys.length * formBudget s) :=
        ⟨b,hb,hv ▸ hval,hbnd.trans hn⟩
      obtain ⟨g,hg,gv,gn⟩ : HasForm c (ys.length * formBudget s + 2) := by
        rcases hc with rfl | rfl
        · exact ⟨b,hb,hv ▸ hval,by omega⟩
        · exact base.succ
      let as := (bs.drop 1).reverse
      have he : (VT.phi V.card as g).repr = v (.tree V ys) := by
        simpa [repr_phi,as,← List.map_drop,hv,gv] using heq
      have ha : ∀ a ∈ as, NF a ∧ a.repr < (VT.phi V.card as g).repr := by
        intro a h
        have hm := List.mem_of_mem_drop (List.mem_reverse.1 h)
        refine ⟨hf _ hm, ?_⟩
        rw [he]; apply hbelow
        rw [← hv]; exact List.mem_map_of_mem hm
      obtain ⟨t,ht,htv,htn⟩ := form_phi V.card as g hg ha
      refine ⟨t,ht,htv.trans he,htn.trans ?_⟩
      have h_as : (as.map ts).sum ≤ (bs.map ts).sum := by
        simp only [as, List.map_reverse, List.sum_reverse]
        cases bs <;> simp
      have hal : as.length ≤ s := by simp [as,hl]; omega
      have hcard : V.card ≤ s := by omega
      rw [ts_phi, formBudget]
      have hterm : 1 + V.card + (as.map ts).sum + ts g ≤ 3 + s + 2 * (s * formBudget s) := by
        have := Nat.mul_le_mul_right (formBudget s) hh; omega
      calc _ ≤ (s+2) * (3+s+2*(s*formBudget s)) := Nat.mul_le_mul (by omega) hterm
           _ ≤ _ := by nlinarith

theorem name_hasForm (s : ℕ) (Y : Nm) (hw : OneLabel.nameSize Y ≤ s) : HasForm (o Y) (formBudget s) := by
  apply name_hasForm_with o (by simp [o_sumL,oL_eq]) (by simp [o_prodL,oL_eq]) _ s Y hw
  intro V ys
  rw [o_tree,← oL_eq]
  exact ⟨fun _ h => lt_oT h,_,Or.inr rfl,rfl⟩

end
end TreeLean.C
