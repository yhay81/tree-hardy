import TreeLean.C.SixthLength
import TreeLean.C.FiniteCuts

namespace TreeLean.GapOne.Layers
open C C.OneLabel Ordinal OrdinaryDiagonal

/-- A length estimate can use a different finite alphabet on each of two
subclasses. Membership and reflection are only needed on that subclass. -/
structure SmallCode (P : Tree → Prop) where
  name : Nm
  code : Tree → C.U
  weight : nameSize name ≤ 256
  small : ∀ t, (code t).size ≤ 16*t.size
  mem : ∀ t, P t → C.mem name (code t)
  reflect : ∀ s t, P s → P t → le name (code s) (code t) → T.Emb s t

theorem split_list (P : Tree → Prop) (xs : List Tree) :
    ∃ l r, xs = l ++ r ∧ (∀ t ∈ l, P t) ∧ (∀ t ts, r = t::ts → ¬ P t) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons u us ih =>
    by_cases h : P u
    · obtain ⟨l,r,he,hl,hr⟩ := ih
      exact ⟨u::l,r,by simp [he],by simpa using And.intro h hl,hr⟩
    · exact ⟨[],u::us,rfl,by simp,by rintro t ts eq; cases eq; exact h⟩

theorem split_bad {k : ℕ} {l r : List Tree} (hb : BadWL k (l++r)) :
    BadWL k l ∧ BadWL (k+l.length) r := by
  constructor
  · constructor
    · intro i hi
      have H := hb.size_le i (by simp; omega)
      rw [List.getElem_append_left hi] at H; exact H
    · intro i j hj hij
      have H := hb.no_emb i j (by simp; omega) hij
      rw [List.getElem_append_left (hij.trans hj),List.getElem_append_left hj] at H; exact H
  · induction l generalizing k with
    | nil => simpa using hb
    | cons v l ih =>
      have h := ih (peel hb).1
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

private noncomputable abbrev F := fghS canFS (leafIndex 3)
private theorem large_three (x : ℕ) (hx : 3 ≤ x) : 2^x*x ≤ F x :=
  canonical_ge_two_of _ (leafIndex_nf 3)
    ((natCast_lt_omega0 2).le.trans (by rw [leafIndex_repr]; exact omega_le_of_eps (levelBase_eps 0 _))) x hx

private theorem result_after_split {k : ℕ} {xs : List Tree} (hb : BadWL k xs)
    (cap : k ≤ F^[2] 6) (B : Nm) (e : Tree → C.U)
    (hw : nameSize B ≤ stepBudget 256 (16*k) + 257) (ho : FiniteLeaf.rank B ≤ levelBase 1 3)
    (hs : ∀ t, (e t).size ≤ 128*t.size) (hm : ∀ t ∈ xs, mem B (e t))
    (hr : ∀ s ∈ xs, ∀ t ∈ xs, le B (e s) (e t) → T.Emb s t) :
    xs.length+k < (fghS canFS (leafIndex 3))^[6] 6 := by
  let y := F^[2] 6
  let x := F (F y)
  have hy : 384 ≤ y := (large_three 6 (by decide)).trans (canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 1 ≤ 2))
  have fy := large_three y (by omega)
  have yfy : y ≤ F y := (canonical_infl _ (leafIndex_nf 3) _ (by omega : 2 ≤ y)).trans' (by omega)
  have fx := large_three (F y) (by omega)
  have yx : F y ≤ x := (canonical_infl _ (leafIndex_nf 3) _ (by omega : 2 ≤ F y)).trans' (by omega)
  have kbound : k ≤ y := cap
  have poly : 4*(16*y+8)^2 ≤ reserve y := by unfold reserve; nlinarith [Nat.zero_le (y*y)]
  have cost : stepBudget 256 (16*k) ≤ 2^(2^y) := (step_estimate (b := 16*y) (by omega) (by omega)).trans
    (Nat.pow_le_pow_right (by decide) (poly.trans (reserve_le_exp (by omega))))
  have exp1 : 2^y ≤ F y := (Nat.le_mul_of_pos_right _ (by omega : 0 < y)).trans fy
  have exp2 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) exp1
  have hplus : 257 ≤ 2^(F y) := (by decide : 257 ≤ 2^9).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hdouble := (Nat.mul_le_mul_left (2^(F y)) (by omega : 2 ≤ F y)).trans fx
  have hxw : nameSize B ≤ x := by change nameSize B ≤ F (F y); omega
  have bound := moving_tail (x := x) (by omega) (by omega) hb B e hxw ho (fun t => (hs t).trans (Nat.mul_le_mul_right _ (by omega))) hm hr
  exact bound

/-- The lower-rank class pays for the initial run. The first element of
the other class reduces its rank strictly, so their sum then fits below
the three-label index even at the increased offset. -/
theorem split_length {P Q : Tree → Prop} (A : SmallCode P) (B : SmallCode Q)
    (ha : FiniteLeaf.rank A.name < levelBase 1 3) (hb' : FiniteLeaf.rank B.name ≤ levelBase 1 3)
    {xs : List Tree} {k : ℕ} (hk : k ≤ 10) (hb : BadWL k xs) (valid : ∀ t ∈ xs, P t ∨ Q t) :
    xs.length+k < (fghS canFS (leafIndex 3))^[6] 6 := by
  classical
  obtain ⟨l,r,rfl,hl,hr⟩ := split_list P xs
  obtain ⟨pre,post⟩ := split_bad hb
  have h := short_tail_leaf_index 3 (by decide) (by omega) pre A.name A.code
    (A.weight.trans (base_le_stepBudget _ _ (by decide))) ha.le (fun t => (A.small t).trans (by omega))
    (fun t ht => A.mem t (hl _ ht)) (fun s hs t ht => A.reflect s t (hl _ hs) (hl _ ht))
  cases r with
  | nil =>
    simp only [List.append_nil]
    exact lt_of_le_of_lt (by omega : l.length+k ≤ l.length+12) (h.trans_le three_twice_lt_six.le)
  | cons v vs =>
    have hq := (valid v (by simp)).resolve_left (hr _ _ rfl)
    let j := k+l.length+1
    have hj : j ≤ F^[2] 6 := by change _ ≤ (fghS canFS (leafIndex 3))^[2] 6; dsimp only [j]; omega
    have hsize : (B.code v).size ≤ 16*j := (B.small _).trans (Nat.mul_le_mul_left 16 (by simpa [j,Nat.add_comm] using post.size_le 0 (by simp)))
    obtain ⟨D,f,⟨good,lt⟩,small,w⟩ := quantitative_step_with _ FiniteLeaf.rules 256 (16*j) _ _
      B.weight hsize (B.mem v hq)
    obtain ⟨tail,avoid⟩ := peel post
    let out := Nm.sumL [A.name,D]
    let e := fun t : Tree => if P t then T.node 0 [A.code t] else T.node 1 [f (B.code t)]
    have qok (t) (ht : t ∈ vs) (hp : ¬ P t) : Q t := (valid t (by simp [ht])).resolve_left hp
    have hno (t) (ht : t ∈ vs) (htq : Q t) : ¬ le B.name (B.code v) (B.code t) :=
      fun he => avoid _ ht (B.reflect v t hq htq he)
    have res := result_after_split (k := j) tail hj out e (by
      have := A.weight; simp [out,nameSize,namesSize]; omega) (by
      rw [show FiniteLeaf.rank out = naddL [FiniteLeaf.rank A.name,FiniteLeaf.rank D] from rfl]
      exact (naddL_lt_fix (levelBase_eps 0 3) (by simpa using And.intro ha (lt.trans_le hb'))).le) (by
      intro t; have ht := T.size_pos t; have h1 := A.small t; have h2 := B.small t
      have h3 := small (B.code t)
      dsimp [e]; split <;> simp only [T.size,T.sizeL] <;> omega) (by
      intro t ht; by_cases hp : P t
      · simpa [e,hp,out,mem_sumL,memL] using A.mem t hp
      · have hq' := qok _ ht hp
        simpa [e,hp,out,mem_sumL,memL] using good.mem _ (B.mem _ hq') (hno _ ht hq')) (by
      intro s hs t ht he
      by_cases ps : P s <;> by_cases pt : P t <;> simp [e,ps,pt,out,le_sumL,leL] at he
      · exact A.reflect _ _ ps pt he
      · have qs := qok s hs ps; have qt := qok t ht pt
        exact B.reflect _ _ qs qt (good.refl _ _ (B.mem _ qs) (hno _ hs qs) (B.mem _ qt) (hno _ ht qt) he))
    simp only [List.length_append,List.length_cons]
    dsimp only [j] at res; omega

end TreeLean.GapOne.Layers
