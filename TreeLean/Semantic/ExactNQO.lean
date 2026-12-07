import TreeLean.Semantic.NQO
import Mathlib.Data.Finsupp.Basic

/-!
# Exact-Order-Type Normed Quasi-Orders (`ExactNQO`)

Refines `TreeLean.Semantic.NQO` by replacing the Higman word proxy `ϑ(Ω · α)` and product proxy
`ϑ(Ω + α ⊕ β)` with the **exact** maximal order types:

* `ordE (.empty) = 0`
* `ordE (.sum A B) = nadd (ordE A) (ordE B)`
* `ordE (.prod A B) = nmul (ordE A) (ordE B)` (restricted to `Atomic` factors via distributive `smartProd`)
* `ordE (.word A) = ω ^ (ω ^ (ordE A + 1))`
* `ordE (.tree v Ys) = oT v (Ys.map ordE)`

In particular, the two-vertex residual `trimTree q [.word (.tree q [])]` receives the exact
maximal order type `τ_q = ϑ(Ω^ω · q + Θ_q^ω)` rather than the Higman proxy `R_q`.
-/

namespace TreeLean.Semantic.ExactNQO

open Ordinal Order TreeLean TreeLean.Theta TreeLean.FDW TreeLean.Semantic TreeLean.Semantic.NQO
open Classical

noncomputable section

/-! ## 1. Hessenberg natural product `nmul` via `Ordinal.CNF` and `ℕ`-valued `Finsupp` -/

/-- Extract the finite (`ℕ`) base-`ω` Cantor normal form coefficients of an ordinal. -/
def coeffNat (x : Ordinal.{0}) : Ordinal.{0} →₀ ℕ where
  support := (CNF.coeff ω x).support
  toFun e := Classical.choose (lt_omega0.1 (coeff_lt_omega0 x e))
  mem_support_toFun e := by
    have hspec := Classical.choose_spec (lt_omega0.1 (coeff_lt_omega0 x e))
    constructor
    · intro h heq
      rw [heq, Nat.cast_zero] at hspec
      exact Finsupp.mem_support_iff.1 h hspec
    · intro hne
      refine Finsupp.mem_support_iff.2 fun h0 => hne ?_
      exact Nat.cast_eq_zero.1 (hspec.symm.trans h0)

theorem coeffNat_cast (x e : Ordinal.{0}) : (coeffNat x e : Ordinal.{0}) = CNF.coeff ω x e :=
  (Classical.choose_spec (lt_omega0.1 (coeff_lt_omega0 x e))).symm

/-- Evaluate an `ℕ`-valued finitely supported base-`ω` CNF back to an ordinal. -/
def evalNat (f : Ordinal.{0} →₀ ℕ) : Ordinal.{0} :=
  CNF.eval ω (f.mapRange (Nat.cast : ℕ → Ordinal.{0}) Nat.cast_zero)

theorem mapRange_coeffNat (x : Ordinal.{0}) :
    (coeffNat x).mapRange (Nat.cast : ℕ → Ordinal.{0}) Nat.cast_zero = CNF.coeff ω x := by
  ext e; simp [coeffNat_cast]

@[simp] theorem evalNat_coeffNat (x : Ordinal.{0}) : evalNat (coeffNat x) = x := by
  rw [evalNat, mapRange_coeffNat, CNF.eval_coeff]

@[simp] theorem coeffNat_evalNat (f : Ordinal.{0} →₀ ℕ) : coeffNat (evalNat f) = f := by
  ext e
  apply Nat.cast_injective (R := Ordinal.{0})
  rw [coeffNat_cast, evalNat, CNF.coeff_eval one_lt_omega0]
  · simp
  · intro e'; simp [natCast_lt_omega0]

@[simp] theorem coeffNat_zero : coeffNat 0 = 0 := by
  ext e; apply Nat.cast_injective (R := Ordinal.{0}); simp [coeffNat_cast]

@[simp] theorem evalNat_zero : evalNat 0 = 0 := by
  rw [← coeffNat_zero, evalNat_coeffNat]

theorem coeffNat_nadd (x y : Ordinal.{0}) : coeffNat (nadd x y) = coeffNat x + coeffNat y := by
  ext e
  apply Nat.cast_injective (R := Ordinal.{0})
  simp [coeffNat_cast, coeff_nadd]

theorem evalNat_add (f g : Ordinal.{0} →₀ ℕ) : evalNat (f + g) = nadd (evalNat f) (evalNat g) := by
  rw [← evalNat_coeffNat (nadd (evalNat f) (evalNat g)), coeffNat_nadd, coeffNat_evalNat, coeffNat_evalNat]

theorem coeffNat_opow (a : Ordinal.{0}) : coeffNat (ω ^ a) = Finsupp.single a 1 := by
  ext e
  apply Nat.cast_injective (R := Ordinal.{0})
  rw [coeffNat_cast]
  have h : CNF.coeff ω (ω ^ a) = Finsupp.single a 1 := by
    have h1 : CNF.eval ω (Finsupp.single a (1 : Ordinal.{0})) = ω ^ a := by
      simp [CNF.eval_single]
    rw [← h1, CNF.coeff_eval one_lt_omega0]
    intro e'
    simp only [Finsupp.single_apply]
    split_ifs
    · exact one_lt_omega0
    · exact omega0_pos
  rw [h]
  simp only [Finsupp.single_apply]
  split_ifs <;> simp

theorem evalNat_single_one (a : Ordinal.{0}) : evalNat (Finsupp.single a 1) = ω ^ a := by
  rw [← coeffNat_opow, evalNat_coeffNat]

/-- Bilinear natural product on `ℕ`-valued CNF supports. -/
def nmulCoeff (f g : Ordinal.{0} →₀ ℕ) : Ordinal.{0} →₀ ℕ :=
  f.sum fun e₁ c₁ => g.sum fun e₂ c₂ => Finsupp.single (nadd e₁ e₂) (c₁ * c₂)

/-- Hessenberg natural product of ordinals. -/
def nmul (x y : Ordinal.{0}) : Ordinal.{0} :=
  evalNat (nmulCoeff (coeffNat x) (coeffNat y))

theorem coeffNat_nmul (x y : Ordinal.{0}) :
    coeffNat (nmul x y) = nmulCoeff (coeffNat x) (coeffNat y) :=
  coeffNat_evalNat _

theorem nmulCoeff_zero_left (g : Ordinal.{0} →₀ ℕ) : nmulCoeff 0 g = 0 := by
  simp [nmulCoeff]

theorem nmulCoeff_zero_right (f : Ordinal.{0} →₀ ℕ) : nmulCoeff f 0 = 0 := by
  simp [nmulCoeff]

@[simp] theorem zero_nmul (y : Ordinal.{0}) : nmul 0 y = 0 := by
  simp [nmul, nmulCoeff_zero_left]

@[simp] theorem nmul_zero (x : Ordinal.{0}) : nmul x 0 = 0 := by
  simp [nmul, nmulCoeff_zero_right]

theorem nmulCoeff_comm (f g : Ordinal.{0} →₀ ℕ) : nmulCoeff f g = nmulCoeff g f := by
  unfold nmulCoeff
  rw [Finsupp.sum_comm]
  congr 1; funext e₂ c₂; congr 1; funext e₁ c₁
  rw [nadd_comm, mul_comm]

theorem nmul_comm (x y : Ordinal.{0}) : nmul x y = nmul y x := by
  rw [nmul, nmul, nmulCoeff_comm]

theorem nmulCoeff_add_left (f₁ f₂ g : Ordinal.{0} →₀ ℕ) :
    nmulCoeff (f₁ + f₂) g = nmulCoeff f₁ g + nmulCoeff f₂ g := by
  unfold nmulCoeff
  refine Finsupp.sum_add_index' (fun _ => by simp) fun e c₁ c₂ => ?_
  rw [← Finsupp.sum_add]
  congr 1; funext e₂ d
  rw [add_mul, Finsupp.single_add]

theorem nmulCoeff_add_right (f g₁ g₂ : Ordinal.{0} →₀ ℕ) :
    nmulCoeff f (g₁ + g₂) = nmulCoeff f g₁ + nmulCoeff f g₂ := by
  rw [nmulCoeff_comm, nmulCoeff_add_left, nmulCoeff_comm, nmulCoeff_comm g₂]

theorem nadd_nmul (x y z : Ordinal.{0}) : nmul (nadd x y) z = nadd (nmul x z) (nmul y z) := by
  rw [nmul, coeffNat_nadd, nmulCoeff_add_left, evalNat_add, nmul, nmul]

theorem nmul_nadd (x y z : Ordinal.{0}) : nmul x (nadd y z) = nadd (nmul x y) (nmul x z) := by
  rw [nmul_comm, nadd_nmul, nmul_comm, nmul_comm z]

theorem nmul_opow (a b : Ordinal.{0}) : nmul (ω ^ a) (ω ^ b) = ω ^ (nadd a b) := by
  rw [nmul, coeffNat_opow, coeffNat_opow, nmulCoeff]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp [evalNat_single_one]

@[simp] theorem nmul_one (x : Ordinal.{0}) : nmul x 1 = x := by
  have h1 : (1 : Ordinal.{0}) = ω ^ (0 : Ordinal.{0}) := by simp
  rw [h1, nmul, coeffNat_opow, nmulCoeff]
  have : (coeffNat x).sum (fun e₁ c₁ => (Finsupp.single (0 : Ordinal.{0}) 1).sum
      fun e₂ c₂ => Finsupp.single (nadd e₁ e₂) (c₁ * c₂)) = coeffNat x := by
    trans (coeffNat x).sum (fun e₁ c₁ => Finsupp.single e₁ c₁)
    · congr 1; funext e₁ c₁
      rw [Finsupp.sum_single_index (by simp)]
      simp
    · exact Finsupp.sum_single (coeffNat x)
  rw [this, evalNat_coeffNat]

@[simp] theorem one_nmul (x : Ordinal.{0}) : nmul 1 x = x := by
  rw [nmul_comm, nmul_one]

private theorem finset_sum_finsupp_apply {ι : Type*} (s : Finset ι)
    (F : ι → Ordinal.{0} →₀ ℕ) (e : Ordinal.{0}) :
    (∑ i ∈ s, F i) e = ∑ i ∈ s, F i e := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private theorem nmulCoeff_apply (f g : Ordinal.{0} →₀ ℕ) (e : Ordinal.{0}) :
    nmulCoeff f g e =
      f.sum fun e₁ c₁ => g.sum fun e₂ c₂ => if nadd e₁ e₂ = e then c₁ * c₂ else 0 := by
  unfold nmulCoeff Finsupp.sum
  dsimp only
  rw [finset_sum_finsupp_apply]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [finset_sum_finsupp_apply]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  simp [Finsupp.single_apply]

private theorem mem_support_filter_prop' {p : Ordinal.{0} → Prop} [DecidablePred p]
    {f : Ordinal.{0} →₀ Ordinal.{0}} {e : Ordinal.{0}}
    (he : e ∈ (f.filter p).support) : p e := by
  by_contra h
  exact Finsupp.mem_support_iff.1 he (by simp [h])

private theorem eval_split_at' (f : Ordinal.{0} →₀ Ordinal.{0}) (e₀ : Ordinal.{0}) :
    CNF.eval ω f =
      CNF.eval ω (f.filter (e₀ < ·)) + ω ^ e₀ * f e₀ + CNF.eval ω (f.filter (· < e₀)) := by
  have hsplit : f = f.filter (e₀ < ·) + (Finsupp.single e₀ (f e₀) + f.filter (· < e₀)) := by
    ext e
    simp only [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.single_apply]
    rcases lt_trichotomy e e₀ with h | rfl | h
    · simp [h, h.not_gt, h.ne']
    · simp
    · simp [h, h.not_gt, h.ne]
  conv_lhs => rw [hsplit]
  rw [CNF.eval_add ω, CNF.eval_single_add' ω, add_assoc]
  · intro e he
    exact mem_support_filter_prop' (p := (· < e₀)) he
  · intro e₁ he₁ e₂ he₂
    have h₁ : e₀ < e₁ := mem_support_filter_prop' (p := (e₀ < ·)) he₁
    rcases Finset.mem_union.1 (Finsupp.support_add he₂) with h₂ | h₂
    · have : e₂ = e₀ := Finset.mem_singleton.1 (Finsupp.support_single_subset h₂)
      exact this ▸ h₁.le
    · exact ((mem_support_filter_prop' (p := (· < e₀)) h₂).trans h₁).le

private theorem evalNat_lt_of_hi_eq {f g : Ordinal.{0} →₀ ℕ} {e₀ : Ordinal.{0}}
    (hhi : ∀ e, e₀ < e → f e = g e) (hlt : f e₀ < g e₀) :
    evalNat f < evalNat g := by
  set F := f.mapRange (Nat.cast : ℕ → Ordinal.{0}) Nat.cast_zero
  set G := g.mapRange (Nat.cast : ℕ → Ordinal.{0}) Nat.cast_zero
  have hF_hi : F.filter (e₀ < ·) = G.filter (e₀ < ·) := by
    ext e; simp only [F, G, Finsupp.filter_apply, Finsupp.mapRange_apply]
    split_ifs with he
    · rw [hhi e he]
    · rfl
  change CNF.eval ω F < CNF.eval ω G
  rw [eval_split_at' F e₀, eval_split_at' G e₀, hF_hi, add_assoc, add_assoc, add_lt_add_iff_left]
  have hlo : CNF.eval ω (F.filter (· < e₀)) < ω ^ e₀ :=
    CNF.eval_lt (fun e => by
      by_cases h : e < e₀
      · simp [F, Finsupp.filter_apply, h, natCast_lt_omega0]
      · simp [h, omega0_pos])
      (fun e he => mem_support_filter_prop' (p := (· < e₀)) he)
  have h1 : ω ^ e₀ * F e₀ + CNF.eval ω (F.filter (· < e₀)) < ω ^ e₀ * (F e₀ + 1) := by
    rw [mul_add, mul_one]; exact (add_lt_add_iff_left _).2 hlo
  have h2 : ω ^ e₀ * (F e₀ + 1) ≤ ω ^ e₀ * G e₀ := by
    refine mul_le_mul_right (Order.add_one_le_of_lt ?_) _
    simp only [F, G, Finsupp.mapRange_apply, Nat.cast_lt]
    exact hlt
  exact (h1.trans_le h2).trans_le le_self_add

private theorem exists_max_diff_of_lt {y' y : Ordinal.{0}} (h : y' < y) :
    ∃ e₀, (∀ e, e₀ < e → coeffNat y' e = coeffNat y e) ∧ coeffNat y' e₀ < coeffNat y e₀ := by
  set g' := coeffNat y'
  set g := coeffNat y
  have hne : g' ≠ g := fun heq => h.ne (by rw [← evalNat_coeffNat y', ← evalNat_coeffNat y]; exact congrArg evalNat heq)
  let D := (g'.support ∪ g.support).filter (fun e => g' e ≠ g e)
  have hD : D.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne; ext e
    by_contra hne'
    have hmem : e ∈ g'.support ∪ g.support := by
      by_cases h0 : g' e = 0
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.2 (by omega))
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h0)
    have : e ∈ D := Finset.mem_filter.2 ⟨hmem, hne'⟩
    rw [hempty] at this; exact Finset.notMem_empty e this
  let e₀ := D.max' hD
  have he₀_ne : g' e₀ ≠ g e₀ := (Finset.mem_filter.1 (Finset.max'_mem D hD)).2
  have hhi : ∀ e, e₀ < e → g' e = g e := fun e he => by
    by_contra hne'
    have hmem : e ∈ g'.support ∪ g.support := by
      by_cases h0 : g' e = 0
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.2 (by omega))
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h0)
    exact he.not_ge (Finset.le_max' D e (Finset.mem_filter.2 ⟨hmem, hne'⟩))
  refine ⟨e₀, hhi, ?_⟩
  rcases lt_trichotomy (g' e₀) (g e₀) with hlt | heq | hgt
  · exact hlt
  · exact absurd heq he₀_ne
  · exfalso
    have hbad := evalNat_lt_of_hi_eq (fun e he => (hhi e he).symm) hgt
    rw [evalNat_coeffNat, evalNat_coeffNat] at hbad
    exact h.not_gt hbad

theorem nmul_lt_right {x y' y : Ordinal.{0}} (hx : 0 < x) (hy : y' < y) :
    nmul x y' < nmul x y := by
  obtain ⟨e₀, hhi, hlt⟩ := exists_max_diff_of_lt hy
  set f := coeffNat x
  set g' := coeffNat y'
  set g := coeffNat y
  have hf_ne : f.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
    have hx0 : x = 0 := by rw [← evalNat_coeffNat x]; exact (congrArg evalNat hempty).trans evalNat_zero
    exact hx.ne' hx0
  let a₀ := f.support.max' hf_ne
  have ha₀_mem : a₀ ∈ f.support := Finset.max'_mem _ hf_ne
  have ha₀_pos : 0 < f a₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ha₀_mem)
  have ha₀_max : ∀ a ∈ f.support, a ≤ a₀ := fun a ha => Finset.le_max' _ a ha
  refine evalNat_lt_of_hi_eq (e₀ := nadd a₀ e₀) ?_ ?_
  · intro e he
    rw [nmulCoeff_apply, nmulCoeff_apply]
    refine Finset.sum_congr rfl fun e₁ he₁ => ?_
    have he₁_le : e₁ ≤ a₀ := ha₀_max e₁ he₁
    have hsum_eq : ∀ (h : Ordinal.{0} →₀ ℕ),
        (h.sum fun e₂ c₂ => if nadd e₁ e₂ = e then c₂ * f e₁ else 0) =
        (h.sum fun e₂ c₂ => if nadd e₁ e₂ = e then f e₁ * c₂ else 0) := fun _ => by
      congr 1; funext e₂ c₂; split_ifs <;> [exact mul_comm _ _; rfl]
    -- Both sides sum over `e₂` with `nadd e₁ e₂ = e`; any such `e₂` satisfies `e₀ < e₂`
    have hgt : ∀ e₂, nadd e₁ e₂ = e → e₀ < e₂ := fun e₂ heq => by
      by_contra hle; push Not at hle
      have h1 : nadd e₁ e₂ ≤ nadd a₀ e₂ := by
        rcases he₁_le.lt_or_eq with hlt1 | rfl
        · exact (nadd_lt_left hlt1).le
        · exact le_rfl
      have h2 : nadd a₀ e₂ ≤ nadd a₀ e₀ := by
        rcases hle.lt_or_eq with hlt2 | rfl
        · exact (nadd_lt_right hlt2).le
        · exact le_rfl
      exact he.not_ge (heq ▸ h1.trans h2)
    -- Rewrite both Finsupp sums over `g'.support ∪ g.support`
    dsimp only
    change (g'.sum fun e₂ c₂ => if nadd e₁ e₂ = e then f e₁ * c₂ else 0) =
      (g.sum fun e₂ c₂ => if nadd e₁ e₂ = e then f e₁ * c₂ else 0)
    have hsub1 : g'.support ⊆ g'.support ∪ g.support := Finset.subset_union_left
    have hsub2 : g.support ⊆ g'.support ∪ g.support := Finset.subset_union_right
    rw [Finsupp.sum_of_support_subset g' hsub1 _ (fun _ _ => by simp),
        Finsupp.sum_of_support_subset g hsub2 _ (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    split_ifs with heq
    · rw [hhi e₂ (hgt e₂ heq)]
    · rfl
  · rw [nmulCoeff_apply, nmulCoeff_apply]
    have hle_all : ∀ e₁ ∈ f.support,
        (g'.sum fun e₂ c₂ => if nadd e₁ e₂ = nadd a₀ e₀ then f e₁ * c₂ else 0) ≤
        (g.sum fun e₂ c₂ => if nadd e₁ e₂ = nadd a₀ e₀ then f e₁ * c₂ else 0) := by
      intro e₁ he₁
      have hsub1 : g'.support ⊆ g'.support ∪ g.support := Finset.subset_union_left
      have hsub2 : g.support ⊆ g'.support ∪ g.support := Finset.subset_union_right
      rw [Finsupp.sum_of_support_subset g' hsub1 _ (fun _ _ => by simp),
          Finsupp.sum_of_support_subset g hsub2 _ (fun _ _ => by simp)]
      refine Finset.sum_le_sum fun e₂ _ => ?_
      split_ifs with heq
      · have he₁_le : e₁ ≤ a₀ := ha₀_max e₁ he₁
        rcases he₁_le.lt_or_eq with hlt1 | rfl
        · have he₂_gt : e₀ < e₂ := by
            by_contra hle; push Not at hle
            have h1 : nadd e₁ e₂ < nadd a₀ e₂ := nadd_lt_left hlt1
            have h2 : nadd a₀ e₂ ≤ nadd a₀ e₀ := by
              rcases hle.lt_or_eq with hlt2 | rfl
              · exact (nadd_lt_right hlt2).le
              · exact le_rfl
            exact (h1.trans_le h2).ne heq
          rw [hhi e₂ he₂_gt]
        · have he₂_eq : e₂ = e₀ := by
            rcases lt_trichotomy e₂ e₀ with hlt2 | rfl | hgt2
            · exact absurd heq (nadd_lt_right hlt2).ne
            · rfl
            · exact absurd heq.symm (nadd_lt_right hgt2).ne
          subst he₂_eq
          exact Nat.mul_le_mul_left _ hlt.le
      · exact le_rfl
    have hlt_a₀ :
        (g'.sum fun e₂ c₂ => if nadd a₀ e₂ = nadd a₀ e₀ then f a₀ * c₂ else 0) <
        (g.sum fun e₂ c₂ => if nadd a₀ e₂ = nadd a₀ e₀ then f a₀ * c₂ else 0) := by
      have heval : ∀ (h : Ordinal.{0} →₀ ℕ),
          (h.sum fun e₂ c₂ => if nadd a₀ e₂ = nadd a₀ e₀ then f a₀ * c₂ else 0) = f a₀ * h e₀ := by
        intro h
        have hsub : h.support ⊆ insert e₀ h.support := Finset.subset_insert _ _
        rw [Finsupp.sum_of_support_subset h hsub _ (fun _ _ => by simp)]
        rw [Finset.sum_eq_single e₀]
        · simp
        · intro e₂ _ hne
          have : nadd a₀ e₂ ≠ nadd a₀ e₀ := by
            rcases lt_trichotomy e₂ e₀ with h1 | rfl | h1
            · exact (nadd_lt_right h1).ne
            · exact (hne rfl).elim
            · exact (nadd_lt_right h1).ne'
          simp [this]
        · intro hmem; exact absurd (Finset.mem_insert_self _ _) hmem
      rw [heval g', heval g]
      exact Nat.mul_lt_mul_of_pos_left hlt ha₀_pos
    exact Finset.sum_lt_sum hle_all ⟨a₀, ha₀_mem, hlt_a₀⟩

theorem nmul_lt_left {x' x y : Ordinal.{0}} (hy : 0 < y) (hx : x' < x) :
    nmul x' y < nmul x y := by
  rw [nmul_comm, nmul_comm x]; exact nmul_lt_right hy hx

theorem nmul_lt_opow_opow {x y E : Ordinal.{0}}
    (hx : x < ω ^ (ω ^ E)) (hy : y < ω ^ (ω ^ E)) :
    nmul x y < ω ^ (ω ^ E) := by
  rw [nmul, evalNat]
  refine CNF.eval_lt (fun e => by simp [natCast_lt_omega0]) fun e he => ?_
  have he' : e ∈ (nmulCoeff (coeffNat x) (coeffNat y)).support := by
    have hnz : ((nmulCoeff (coeffNat x) (coeffNat y) e : ℕ) : Ordinal.{0}) ≠ 0 := by
      simpa using Finsupp.mem_support_iff.1 he
    exact Finsupp.mem_support_iff.2 (Nat.cast_ne_zero.1 hnz)
  have hpos : 0 < nmulCoeff (coeffNat x) (coeffNat y) e :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 he')
  rw [nmulCoeff_apply] at hpos
  obtain ⟨e₁, he₁, hpos1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨e₂, he₂, hpos2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos1
  have heq : nadd e₁ e₂ = e := by
    by_contra hne; simp [hne] at hpos2
  have he₁_lt : e₁ < ω ^ E := by
    by_contra! hge
    have h0 := CNF.coeff_eq_zero_of_lt (hx.trans_le ((isNormal_opow one_lt_omega0).monotone hge))
    exact Finsupp.mem_support_iff.1 he₁ (Nat.cast_eq_zero.1 (by rw [coeffNat_cast, h0]))
  have he₂_lt : e₂ < ω ^ E := by
    by_contra! hge
    have h0 := CNF.coeff_eq_zero_of_lt (hy.trans_le ((isNormal_opow one_lt_omega0).monotone hge))
    exact Finsupp.mem_support_iff.1 he₂ (Nat.cast_eq_zero.1 (by rw [coeffNat_cast, h0]))
  rw [← heq]
  exact nadd_lt_opow he₁_lt he₂_lt

theorem nmul_lt_fix {x y E : Ordinal.{0}} (hE : ω ^ E = E) (hx : x < E) (hy : y < E) :
    nmul x y < E := by
  have hEE : ω ^ (ω ^ E) = E := by rw [hE, hE]
  rw [← hEE] at hx hy ⊢
  exact nmul_lt_opow_opow hx hy

/-! ## 2. Small `collapse` values and intrinsic `norm` bounds for `ω ^ e` and `nmul` -/

theorem opow_le_collapse_small {v : Ordinal.{0}} (hv : v < big) : ω ^ v ≤ collapse v := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases zero_or_succ_or_isSuccLimit v with rfl | ⟨u, rfl⟩ | hlim
    · rw [opow_zero, collapse_zero]
    · have hu : u < big := (lt_succ u).trans hv
      rw [Order.succ_eq_add_one, collapse_succ_small hu, opow_add_one]
      exact mul_le_mul_left (ih u (lt_succ u) hu) ω
    · refine le_of_forall_lt fun x hx => ?_
      by_cases hx0 : x = 0
      · subst hx0; exact (bot_le : 0 ≤ v).trans_lt ((affordable_small hv).1 (small_spec hv).1.2.2.1)
      · set u := Ordinal.log ω x
        have hu_lt : u < v := by
          by_contra! hge
          have h1 : ω ^ v ≤ ω ^ u := (isNormal_opow one_lt_omega0).monotone hge
          exact hx.not_ge (h1.trans (Ordinal.opow_log_le_self ω hx0))
        have hu1_lt : u + 1 < v := hlim.succ_lt hu_lt
        have hx_lt : x < ω ^ (u + 1) := by
          rw [← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 x
        have hc_lt : collapse (u + 1) < collapse v :=
          (collapse_lt_iff hu1_lt (lt_big_le_endpoint hv)).2
            ((affordable_small (hu1_lt.trans hv)).2
              (hu1_lt.trans ((affordable_small hv).1 (small_spec hv).1.2.2.1)))
        exact hx_lt.trans ((ih (u + 1) hu1_lt (hu1_lt.trans hv)).trans_lt hc_lt)

theorem collapse_small_eq_opow_or_succ {v : Ordinal.{0}} (hv : v < big) :
    collapse v = ω ^ v ∨ collapse v = ω ^ (v + 1) := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases zero_or_succ_or_isSuccLimit v with rfl | ⟨u, rfl⟩ | hlim
    · left; rw [collapse_zero, opow_zero]
    · have hu : u < big := (lt_succ u).trans hv
      rw [Order.succ_eq_add_one, collapse_succ_small hu]
      rcases ih u (lt_succ u) hu with h | h
      · left; rw [h, ← opow_add_one]
      · right; rw [h, ← opow_add_one]
    · have hle_all : ∀ u < v, collapse u ≤ ω ^ (u + 1) := fun u hu => by
        rcases ih u hu (hu.trans hv) with h | h
        · rw [h]; exact (isNormal_opow one_lt_omega0).monotone (lt_add_one u).le
        · rw [h]
      by_cases heps : ω ^ v = v
      · right
        have hlt_v : v < collapse v := (affordable_small hv).1 (small_spec hv).1.2.2.1
        obtain ⟨e, he⟩ := (small_spec hv).1.2.1
        have hge : ω ^ (v + 1) ≤ collapse v := by
          rw [he]
          refine (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt ?_)
          rw [← opow_lt_opow_iff_right one_lt_omega0, heps, ← he]
          exact hlt_v
        have hle : collapse v ≤ ω ^ (v + 1) := by
          refine (small_spec hv).2 ⟨?_, ⟨v + 1, rfl⟩, ?_, ?_⟩
          · exact pres_opow (v + 1) (add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) hv)
          · exact (affordable_small hv).2
              (heps.symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one v)))
          · intro u hu _
            have hu1 : u + 1 < v := hlim.succ_lt hu
            exact (hle_all u hu).trans_lt
              ((opow_lt_opow_iff_right one_lt_omega0).2 (hu1.trans (lt_add_one v)))
        exact le_antisymm hle hge
      · left
        have hv_lt : v < ω ^ v := lt_of_le_of_ne (right_le_opow v one_lt_omega0) (Ne.symm heps)
        refine le_antisymm ?_ (opow_le_collapse_small hv)
        refine (small_spec hv).2 ⟨pres_opow v hv, ⟨v, rfl⟩, (affordable_small hv).2 hv_lt, ?_⟩
        intro u hu _
        exact (hle_all u hu).trans_lt
          ((opow_lt_opow_iff_right one_lt_omega0).2 (hlim.succ_lt hu))

theorem norm_collapse_small {v : Ordinal.{0}} (hv : v < limitOrdinal) :
    norm (collapse v) = norm v + 1 := by
  have hv_big : v < big := hv.trans top_lt_big
  have hv_w : v < weight := hv_big.trans_le big_le_weight
  have hv_ep : v < endpoint := hv_w.trans_le (le_mul_left weight omega0_pos)
  have hcol_lt : collapse v < limitOrdinal := by
    have hv1 : v + 1 < limitOrdinal := add_one_lt_of_limit (eps_limit top_epsilon) hv
    rcases collapse_small_eq_opow_or_succ hv_big with h | h
    · rw [h]; exact eps_opow_lt top_epsilon hv
    · rw [h]; exact eps_opow_lt top_epsilon hv1
  have hm : v % weight < big ^ 1 := by rw [mod_eq_of_lt hv_w, pow_one]; exact hv_big
  rw [norm_collapse hv_ep hcol_lt hm]
  have hd0 : dig big 0 v = v := by rw [dig_zero, mod_eq_of_lt hv_big]
  have hq0 : v / weight = 0 := div_eq_zero_of_lt hv_w
  simp only [Finset.range_one, Finset.sup_singleton, normDigFn, hd0, hq0]
  by_cases hv0 : v = 0
  · subst hv0; simp [norm_zero]
  · simp only [hv0, ite_false, nonpos_iff_eq_zero, one_ne_zero, false_and, Nat.zero_max]
    have := norm_pos v
    omega

theorem norm_add_one_le (e : Ordinal.{0}) : norm (e + 1) ≤ norm e + 2 := by
  by_cases h0 : e = 0
  · subst h0; simp [norm_zero, norm_one]
  · induction e using WellFoundedLT.induction with
    | ind e ih =>
      set a := Ordinal.log ω e
      set r := e - ω ^ a
      have he_eq : ω ^ a + r = e := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0)
      have hr_lt : r < e := Ordinal.sub_omega0_opow_log_lt h0
      have he_lt : e < ω ^ a * ω := by
        rw [← opow_add_one, ← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 e
      have he1_lt : e + 1 < ω ^ a * ω :=
        (isSuccLimit_mul_right (opow_pos a omega0_pos) isSuccLimit_omega0).succ_lt he_lt
      have hne1 : r + 1 ≠ 0 := by simp
      have hcnf : ω ^ a + (r + 1) < ω ^ a * ω := by rwa [← add_assoc, he_eq]
      rw [← he_eq, add_assoc, norm_sum_cnf hne1 hcnf]
      by_cases hr0 : r = 0
      · rw [hr0, add_zero, zero_add, norm_one]
      · have hnorm_e : norm (ω ^ a + r) = norm (ω ^ a) + norm r :=
          norm_sum_cnf hr0 (he_eq.symm ▸ he_lt)
        have hih := ih r hr_lt hr0
        rw [hnorm_e]; omega

theorem norm_opow_le {e : Ordinal.{0}} (he : e < limitOrdinal) : norm (ω ^ e) ≤ norm e + 1 := by
  have hlt : ω ^ e < limitOrdinal := eps_opow_lt top_epsilon he
  obtain ⟨ξ, hξ_ep, hξ_eq⟩ := principal_preimage hlt ⟨e, rfl⟩
  by_cases hbig : big ≤ ξ
  · have heps : ω ^ (ω ^ e) = ω ^ e :=
      hξ_eq ▸ high_candidate_epsilon hbig (collapse_isLeast hξ_ep.le).1
    have heq : ω ^ e = e := by
      by_contra hne
      have hlt' : e < ω ^ e := lt_of_le_of_ne (right_le_opow e one_lt_omega0) (Ne.symm hne)
      exact ((opow_lt_opow_iff_right one_lt_omega0).2 hlt').ne' heps
    rw [heq]; omega
  · push Not at hbig
    have hξ_lt : ξ < limitOrdinal :=
      ((affordable_small hbig).1 (small_spec hbig).1.2.2.1).trans (hξ_eq.symm ▸ hlt)
    rw [← hξ_eq, norm_collapse_small hξ_lt]
    rcases collapse_small_eq_opow_or_succ hbig with h | h
    · have : ξ = e := (isNormal_opow one_lt_omega0).strictMono.injective (h.symm.trans hξ_eq)
      subst this; omega
    · have hsucc : ξ + 1 = e := (isNormal_opow one_lt_omega0).strictMono.injective (h.symm.trans hξ_eq)
      subst hsucc
      by_cases hξ0 : ξ = 0
      · subst hξ0; rw [zero_add, norm_zero, norm_one]; omega
      · -- `norm (ξ + 1) = norm ξ + 2` for `ξ > 0`, in particular `norm ξ ≤ norm (ξ + 1)`
        have hle : norm ξ ≤ norm (ξ + 1) := by
          clear hξ_ep hξ_eq hbig hξ_lt hlt he h
          induction ξ using WellFoundedLT.induction with
          | ind x ih =>
            set a := Ordinal.log ω x
            set r := x - ω ^ a
            have hx_eq : ω ^ a + r = x := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hξ0)
            have hr_lt : r < x := Ordinal.sub_omega0_opow_log_lt hξ0
            have hx_lt : x < ω ^ a * ω := by
              rw [← opow_add_one, ← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 x
            have hx1_lt : x + 1 < ω ^ a * ω :=
              (isSuccLimit_mul_right (opow_pos a omega0_pos) isSuccLimit_omega0).succ_lt hx_lt
            have hcnf : ω ^ a + (r + 1) < ω ^ a * ω := by rwa [← add_assoc, hx_eq]
            rw [← hx_eq, add_assoc, norm_sum_cnf (by simp) hcnf]
            by_cases hr0 : r = 0
            · rw [hr0, add_zero, zero_add, norm_one]; omega
            · rw [norm_sum_cnf hr0 (hx_eq.symm ▸ hx_lt)]
              have := ih r hr_lt hr0; omega
        omega

theorem norm_le_norm_opow {e : Ordinal.{0}} (he : e < limitOrdinal) :
    norm e ≤ norm (ω ^ e) + 1 := by
  have hlt : ω ^ e < limitOrdinal := eps_opow_lt top_epsilon he
  obtain ⟨ξ, hξ_ep, hξ_eq⟩ := principal_preimage hlt ⟨e, rfl⟩
  by_cases hbig : big ≤ ξ
  · have heps : ω ^ (ω ^ e) = ω ^ e :=
      hξ_eq ▸ high_candidate_epsilon hbig (collapse_isLeast hξ_ep.le).1
    have heq : ω ^ e = e := by
      by_contra hne
      have hlt' : e < ω ^ e := lt_of_le_of_ne (right_le_opow e one_lt_omega0) (Ne.symm hne)
      exact ((opow_lt_opow_iff_right one_lt_omega0).2 hlt').ne' heps
    rw [heq]; omega
  · push Not at hbig
    have hξ_lt : ξ < limitOrdinal :=
      ((affordable_small hbig).1 (small_spec hbig).1.2.2.1).trans (hξ_eq.symm ▸ hlt)
    rw [← hξ_eq, norm_collapse_small hξ_lt]
    rcases collapse_small_eq_opow_or_succ hbig with h | h
    · have : ξ = e := (isNormal_opow one_lt_omega0).strictMono.injective (h.symm.trans hξ_eq)
      subst this; omega
    · have hsucc : ξ + 1 = e := (isNormal_opow one_lt_omega0).strictMono.injective (h.symm.trans hξ_eq)
      subst hsucc
      have := norm_add_one_le ξ
      omega

theorem norm_opow_opow_succ_le {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    norm (ω ^ (ω ^ (α + 1))) ≤ norm α + 4 := by
  have h1 : α + 1 < limitOrdinal := add_one_lt_of_limit (eps_limit top_epsilon) hα
  have h2 : ω ^ (α + 1) < limitOrdinal := eps_opow_lt top_epsilon h1
  have hn1 := norm_add_one_le α
  have hn2 := norm_opow_le h1
  have hn3 := norm_opow_le h2
  omega

theorem norm_nmul_le {x y : Ordinal.{0}} (hx : x < limitOrdinal) (hy : y < limitOrdinal) :
    norm (nmul x y) ≤ 2 * norm x * norm y := by
  induction x using WellFoundedLT.induction generalizing y with
  | ind x ihx =>
    by_cases hx0 : x = 0
    · subst hx0; rw [zero_nmul, norm_zero]; have := norm_pos y; omega
    · set a := Ordinal.log ω x
      set r := x - ω ^ a
      have hx_eq : ω ^ a + r = x := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hx0)
      have hr_lt : r < x := Ordinal.sub_omega0_opow_log_lt hx0
      have hx_lt : x < ω ^ a * ω := by
        rw [← opow_add_one, ← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 x
      have ha_lt : a < limitOrdinal := (right_le_opow a one_lt_omega0).trans_lt
        ((Ordinal.opow_log_le_self ω hx0).trans_lt hx)
      have hpa_lt : ω ^ a < limitOrdinal := (Ordinal.opow_log_le_self ω hx0).trans_lt hx
      by_cases hr0 : r = 0
      · -- `x = ω ^ a`: now induct on `y`
        have hx_pow : x = ω ^ a := by rw [← hx_eq, hr0, add_zero]
        rw [hx_pow]
        clear ihx hx_eq hr_lt hx_lt hx0 hr0 hx_pow hx
        induction y using WellFoundedLT.induction with
        | ind y ihy =>
          by_cases hy0 : y = 0
          · subst hy0; rw [nmul_zero, norm_zero]; have := norm_pos (ω ^ a); omega
          · set b := Ordinal.log ω y
            set s := y - ω ^ b
            have hy_eq : ω ^ b + s = y := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hy0)
            have hs_lt : s < y := Ordinal.sub_omega0_opow_log_lt hy0
            have hy_lt : y < ω ^ b * ω := by
              rw [← opow_add_one, ← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 y
            have hb_lt : b < limitOrdinal := (right_le_opow b one_lt_omega0).trans_lt
              ((Ordinal.opow_log_le_self ω hy0).trans_lt hy)
            have hpb_lt : ω ^ b < limitOrdinal := (Ordinal.opow_log_le_self ω hy0).trans_lt hy
            by_cases hs0 : s = 0
            · have hy_pow : y = ω ^ b := by rw [← hy_eq, hs0, add_zero]
              rw [hy_pow, nmul_opow]
              have hab_lt : nadd a b < limitOrdinal := by
                rw [← top_epsilon] at ha_lt hb_lt ⊢; exact nadd_lt_opow ha_lt hb_lt
              have h1 := norm_opow_le hab_lt
              have h2 := norm_nadd_le a b
              have h3 := norm_le_norm_opow ha_lt
              have h4 := norm_le_norm_opow hb_lt
              have h5 : 2 ≤ norm (ω ^ a) := norm_ne_zero_ge_two (opow_pos a omega0_pos).ne' hpa_lt
              have h6 : 2 ≤ norm (ω ^ b) := norm_ne_zero_ge_two (opow_pos b omega0_pos).ne' hpb_lt
              nlinarith
            · have hy_nadd : y = nadd (ω ^ b) s := by
                have h := CNF.eval_add ω (by
                  intro e₁ he₁ e₂ he₂
                  have he₁_eq : e₁ = b := by
                    have h1 := coeffNat_opow b
                    have h1' : e₁ ∈ (coeffNat (ω ^ b)).support := he₁
                    rw [h1] at h1'
                    exact Finset.mem_singleton.1 (Finsupp.support_single_subset h1')
                  subst he₁_eq
                  by_contra! hgt
                  have hle : ω ^ b ≤ s := by
                    have hmem : e₂ ∈ (CNF.coeff ω s).support := he₂
                    have hge := (isNormal_opow one_lt_omega0).monotone hgt.le
                    have hle_s : ω ^ e₂ ≤ s := by
                      have hpos : 0 < CNF.coeff ω s e₂ :=
                        pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hmem)
                      have hsp := eval_split_at' (CNF.coeff ω s) e₂
                      rw [CNF.eval_coeff] at hsp
                      calc ω ^ e₂ = ω ^ e₂ * 1 := (mul_one _).symm
                        _ ≤ ω ^ e₂ * CNF.coeff ω s e₂ :=
                            mul_le_mul_right (Order.one_le_iff_pos.2 hpos) _
                        _ ≤ s := by
                            conv_rhs => rw [hsp]
                            exact le_add_self.trans le_self_add
                    exact hge.trans hle_s
                  have hlt_s : s < ω ^ b * ω := hs_lt.trans hy_lt
                  have hlt_e₂ : e₂ < b + 1 := by
                    rw [Order.lt_add_one_iff]
                    by_contra! hgt'
                    have hge' : ω ^ (b + 1) ≤ s := by
                      have hpos : 0 < CNF.coeff ω s e₂ :=
                        pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he₂)
                      have hsp := eval_split_at' (CNF.coeff ω s) e₂
                      rw [CNF.eval_coeff] at hsp
                      calc ω ^ (b + 1) ≤ ω ^ e₂ :=
                            (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hgt')
                        _ = ω ^ e₂ * 1 := (mul_one _).symm
                        _ ≤ ω ^ e₂ * CNF.coeff ω s e₂ :=
                            mul_le_mul_right (Order.one_le_iff_pos.2 hpos) _
                        _ ≤ s := by
                            conv_rhs => rw [hsp]
                            exact le_add_self.trans le_self_add
                    rw [opow_add_one] at hge'
                    exact hlt_s.not_ge hge'
                  exact hgt.not_ge (Order.lt_add_one_iff.1 hlt_e₂))
                rw [CNF.eval_coeff, CNF.eval_coeff] at h
                rw [← hy_eq, nadd, ← h]
              rw [hy_nadd, nmul_nadd]
              have h1 := norm_nadd_le (nmul (ω ^ a) (ω ^ b)) (nmul (ω ^ a) s)
              have h2 := ihy (ω ^ b) (by rw [← hy_eq]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.2 hs0)) hpb_lt
              have h3 := ihy s hs_lt (hs_lt.trans hy)
              have hny : norm (nadd (ω ^ b) s) = norm (ω ^ b) + norm s := by
                rw [← hy_nadd, ← hy_eq]; exact norm_sum_cnf hs0 (hy_eq.symm ▸ hy_lt)
              rw [hny]; nlinarith
      · have hx_nadd : x = nadd (ω ^ a) r := by
          have h := CNF.eval_add ω (by
            intro e₁ he₁ e₂ he₂
            have he₁_eq : e₁ = a := by
              have h1 := coeffNat_opow a
              have h1' : e₁ ∈ (coeffNat (ω ^ a)).support := he₁
              rw [h1] at h1'
              exact Finset.mem_singleton.1 (Finsupp.support_single_subset h1')
            subst he₁_eq
            have hlt_r : r < ω ^ a * ω := hr_lt.trans hx_lt
            by_contra! hgt
            have hge' : ω ^ (a + 1) ≤ r := by
              have hpos : 0 < CNF.coeff ω r e₂ :=
                pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he₂)
              have hsp := eval_split_at' (CNF.coeff ω r) e₂
              rw [CNF.eval_coeff] at hsp
              calc ω ^ (a + 1) ≤ ω ^ e₂ :=
                    (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hgt)
                _ = ω ^ e₂ * 1 := (mul_one _).symm
                _ ≤ ω ^ e₂ * CNF.coeff ω r e₂ :=
                    mul_le_mul_right (Order.one_le_iff_pos.2 hpos) _
                _ ≤ r := by
                    conv_rhs => rw [hsp]
                    exact le_add_self.trans le_self_add
            rw [opow_add_one] at hge'
            exact hlt_r.not_ge hge')
          rw [CNF.eval_coeff, CNF.eval_coeff] at h
          rw [← hx_eq, nadd, ← h]
        rw [hx_nadd, nadd_nmul]
        have h1 := norm_nadd_le (nmul (ω ^ a) y) (nmul r y)
        have h2 := ihx (ω ^ a) (by rw [← hx_eq]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.2 hr0)) hpa_lt hy
        have h3 := ihx r hr_lt (hr_lt.trans hx) hy
        have hnx : norm (nadd (ω ^ a) r) = norm (ω ^ a) + norm r := by
          rw [← hx_nadd, ← hx_eq]; exact norm_sum_cnf hr0 (hx_eq.symm ▸ hx_lt)
        rw [hnx]; nlinarith

/-! ## 3. Exact-order-type QO (`Atomic`, `WFE`, `smartProd`, `sPair`, `ordE`, `qnorm`) -/

/-- Atomic QOs are non-empty and non-sum, so their exact maximal order type is additively principal. -/
def Atomic : QO → Prop
  | .empty => False
  | .sum _ _ => False
  | .prod _ _ => True
  | .word _ => True
  | .tree _ _ => True

/-- Well-formedness for exact-order-type QOs: `WF` plus `Atomic` factors inside `.prod`. -/
def WFE : QO → Prop
  | .empty => True
  | .sum A B => WFE A ∧ WFE B ∧ A ≠ .empty ∧ B ≠ .empty
  | .prod A B => WFE A ∧ WFE B ∧ Atomic A ∧ Atomic B
  | .word A => WFE A
  | .tree _ Ys => (∀ Y ∈ Ys, WFE Y) ∧ ∀ h : Ys ≠ [], Ys.getLast h ≠ .empty

theorem WFE.toWF : ∀ {Q : QO}, WFE Q → WF Q
  | .empty, _ => by rw [WF]; trivial
  | .sum A B, h => by rw [WFE] at h; rw [WF]; exact ⟨h.1.toWF, h.2.1.toWF, h.2.2.1, h.2.2.2⟩
  | .prod A B, h => by rw [WFE] at h; rw [WF]; exact ⟨h.1.toWF, h.2.1.toWF⟩
  | .word A, h => by rw [WFE] at h; rw [WF]; exact h.toWF
  | .tree _ Ys, h => by rw [WFE] at h; rw [WF]; exact ⟨fun Y hY => (h.1 Y hY).toWF, h.2⟩

theorem WFE_smartSum {A B : QO} (hA : WFE A) (hB : WFE B) : WFE (smartSum A B) := by
  unfold smartSum
  split_ifs with h1 h2
  · exact hB
  · exact hA
  · rw [WFE]; exact ⟨hA, hB, QO.isEmpty_eq_false.1 (by simpa using h1), QO.isEmpty_eq_false.1 (by simpa using h2)⟩

theorem WFE_trimTree {v : ℕ} {Ys : List QO} (h : ∀ Y ∈ Ys, WFE Y) : WFE (trimTree v Ys) := by
  unfold trimTree; rw [WFE]
  exact ⟨fun Y hY => h Y (trimEmpty_mem hY), trimEmpty_last_ne Ys⟩

theorem WFE_sumL : ∀ {Zs : List QO}, (∀ Z ∈ Zs, WFE Z) → WFE (sumL Zs)
  | [], _ => by simp [sumL, WFE]
  | Z :: Zs, h => WFE_smartSum (h Z (by simp)) (WFE_sumL fun W hW => h W (List.mem_cons_of_mem _ hW))

theorem WFE_wordsFrom {Z : ℕ → QO} (hZ : ∀ i, WFE (Z i)) :
    ∀ i k, WFE (wordsFrom Z i k) ∧ Atomic (wordsFrom Z i k)
  | i, 0 => ⟨by rw [wordsFrom, WFE]; exact hZ i, by rw [wordsFrom, Atomic]; trivial⟩
  | i, k + 1 =>
    let ih := WFE_wordsFrom hZ (i + 1) k
    ⟨by rw [wordsFrom, WFE]; exact ⟨by rw [WFE]; exact hZ i, ih.1, by simp [Atomic], ih.2⟩,
     by rw [wordsFrom, Atomic]; trivial⟩

/-- Distributive smart product keeping `.prod` restricted to `Atomic` factors. -/
def smartProdAtomic (A : QO) : QO → QO
  | .empty => .empty
  | .sum B₁ B₂ => smartSum (smartProdAtomic A B₁) (smartProdAtomic A B₂)
  | .prod B₁ B₂ => .prod A (.prod B₁ B₂)
  | .word B => .prod A (.word B)
  | .tree v Ys => .prod A (.tree v Ys)

def smartProd : QO → QO → QO
  | .empty, _ => .empty
  | .sum A₁ A₂, B => smartSum (smartProd A₁ B) (smartProd A₂ B)
  | .prod A₁ A₂, B => smartProdAtomic (.prod A₁ A₂) B
  | .word A, B => smartProdAtomic (.word A) B
  | .tree v Ys, B => smartProdAtomic (.tree v Ys) B

/-- Value pairing corresponding to `smartProd`, with exact weight `x.wt + y.wt`. -/
def sPairAtomic (A : QO) : QO → Val → Val → Val
  | .empty, x, y => .pair x y
  | .sum B₁ B₂, x, y =>
      match y with
      | .inl y₁ => sInl (smartProdAtomic A B₂) (sPairAtomic A B₁ x y₁)
      | .inr y₂ => sInr (smartProdAtomic A B₁) (sPairAtomic A B₂ x y₂)
      | _ => .pair x y
  | .prod _ _, x, y => .pair x y
  | .word _, x, y => .pair x y
  | .tree _ _, x, y => .pair x y

def sPair : QO → QO → Val → Val → Val
  | .empty, _, x, y => .pair x y
  | .sum A₁ A₂, B, x, y =>
      match x with
      | .inl x₁ => sInl (smartProd A₂ B) (sPair A₁ B x₁ y)
      | .inr x₂ => sInr (smartProd A₁ B) (sPair A₂ B x₂ y)
      | _ => .pair x y
  | .prod A₁ A₂, B, x, y => sPairAtomic (.prod A₁ A₂) B x y
  | .word A, B, x, y => sPairAtomic (.word A) B x y
  | .tree v Ys, B, x, y => sPairAtomic (.tree v Ys) B x y

private theorem WFE_smartProdAtomic {A : QO} (hA : WFE A) (hAt : Atomic A) :
    ∀ {B : QO}, WFE B → WFE (smartProdAtomic A B)
  | .empty, _ => by rw [smartProdAtomic, WFE]; trivial
  | .sum B₁ B₂, hB => by
    rw [WFE] at hB; rw [smartProdAtomic]
    exact WFE_smartSum (WFE_smartProdAtomic hA hAt hB.1) (WFE_smartProdAtomic hA hAt hB.2.1)
  | .prod _ _, hB => by rw [smartProdAtomic, WFE]; exact ⟨hA, hB, hAt, trivial⟩
  | .word _, hB => by rw [smartProdAtomic, WFE]; exact ⟨hA, hB, hAt, trivial⟩
  | .tree _ _, hB => by rw [smartProdAtomic, WFE]; exact ⟨hA, hB, hAt, trivial⟩

theorem WFE_smartProd : ∀ {A B : QO}, WFE A → WFE B → WFE (smartProd A B)
  | .empty, _, _, _ => by rw [smartProd, WFE]; trivial
  | .sum A₁ A₂, B, hA, hB => by
    rw [WFE] at hA; rw [smartProd]
    exact WFE_smartSum (WFE_smartProd hA.1 hB) (WFE_smartProd hA.2.1 hB)
  | .prod _ _, _, hA, hB => WFE_smartProdAtomic hA trivial hB
  | .word _, _, hA, hB => WFE_smartProdAtomic hA trivial hB
  | .tree _ _, _, hA, hB => WFE_smartProdAtomic hA trivial hB

private theorem wt_sPairAtomic (A : QO) : ∀ (B : QO) (x y : Val), (sPairAtomic A B x y).wt = x.wt + y.wt
  | .empty, _, _ => rfl
  | .sum B₁ B₂, x, y => by
    cases y with
    | inl y₁ => simp only [sPairAtomic, wt_sInl, Val.wt]; exact wt_sPairAtomic A B₁ x y₁
    | inr y₂ => simp only [sPairAtomic, wt_sInr, Val.wt]; exact wt_sPairAtomic A B₂ x y₂
    | _ => rfl
  | .prod _ _, _, _ => rfl
  | .word _, _, _ => rfl
  | .tree _ _, _, _ => rfl

theorem wt_sPair : ∀ (A B : QO) (x y : Val), (sPair A B x y).wt = x.wt + y.wt
  | .empty, _, _, _ => rfl
  | .sum A₁ A₂, B, x, y => by
    cases x with
    | inl x₁ => simp only [sPair, wt_sInl, Val.wt]; exact wt_sPair A₁ B x₁ y
    | inr x₂ => simp only [sPair, wt_sInr, Val.wt]; exact wt_sPair A₂ B x₂ y
    | _ => rfl
  | .prod _ _, B, x, y => wt_sPairAtomic _ B x y
  | .word _, B, x, y => wt_sPairAtomic _ B x y
  | .tree _ _, B, x, y => wt_sPairAtomic _ B x y

private theorem Mem_sPairAtomic {A : QO} {x : Val} (hx : Mem A x) :
    ∀ {B : QO} {y : Val}, Mem B y → Mem (smartProdAtomic A B) (sPairAtomic A B x y)
  | .empty, _, hy => by rw [Mem] at hy; exact hy.elim
  | .sum B₁ B₂, y, hy => by
    cases y with
    | inl y₁ => rw [Mem] at hy; exact Mem_sInl (Mem_sPairAtomic hx hy)
    | inr y₂ => rw [Mem] at hy; exact Mem_sInr (Mem_sPairAtomic hx hy)
    | _ => simp [Mem] at hy
  | .prod _ _, _, hy => by rw [smartProdAtomic, sPairAtomic, Mem]; exact ⟨hx, hy⟩
  | .word _, _, hy => by rw [smartProdAtomic, sPairAtomic, Mem]; exact ⟨hx, hy⟩
  | .tree _ _, _, hy => by rw [smartProdAtomic, sPairAtomic, Mem]; exact ⟨hx, hy⟩

theorem Mem_sPair : ∀ {A B : QO} {x y : Val}, Mem A x → Mem B y → Mem (smartProd A B) (sPair A B x y)
  | .empty, _, _, _, hx, _ => by rw [Mem] at hx; exact hx.elim
  | .sum A₁ A₂, B, x, y, hx, hy => by
    cases x with
    | inl x₁ => rw [Mem] at hx; exact Mem_sInl (Mem_sPair hx hy)
    | inr x₂ => rw [Mem] at hx; exact Mem_sInr (Mem_sPair hx hy)
    | _ => simp [Mem] at hx
  | .prod _ _, _, _, _, hx, hy => Mem_sPairAtomic hx hy
  | .word _, _, _, _, hx, hy => Mem_sPairAtomic hx hy
  | .tree _ _, _, _, _, hx, hy => Mem_sPairAtomic hx hy

private theorem le_sPairAtomic_reflect {A : QO} {x₁ x₂ : Val} (hx₁ : Mem A x₁) (hx₂ : Mem A x₂) :
    ∀ {B : QO} {y₁ y₂ : Val}, Mem B y₁ → Mem B y₂ →
    le (smartProdAtomic A B) (sPairAtomic A B x₁ y₁) (sPairAtomic A B x₂ y₂) →
    le A x₁ x₂ ∧ le B y₁ y₂
  | .empty, _, _, hy₁, _, _ => by rw [Mem] at hy₁; exact hy₁.elim
  | .sum B₁ B₂, y₁, y₂, hy₁, hy₂, hle => by
    cases y₁ with
    | inl b₁ =>
      cases y₂ with
      | inl b₂ =>
        simp only [Mem] at hy₁ hy₂; simp only [smartProdAtomic, sPairAtomic] at hle
        have := le_sPairAtomic_reflect hx₁ hx₂ hy₁ hy₂ ((le_sInl_iff (Mem_sPairAtomic hx₁ hy₁)).1 hle)
        exact ⟨this.1, by simp only [le]; exact this.2⟩
      | inr b₂ =>
        simp only [Mem] at hy₁ hy₂; simp only [smartProdAtomic, sPairAtomic] at hle
        exact absurd hle (not_le_sInl_sInr (Mem_sPairAtomic hx₁ hy₁) (Mem_sPairAtomic hx₂ hy₂))
      | _ => simp [Mem] at hy₂
    | inr b₁ =>
      cases y₂ with
      | inl b₂ =>
        simp only [Mem] at hy₁ hy₂; simp only [smartProdAtomic, sPairAtomic] at hle
        exact absurd hle (not_le_sInr_sInl (Mem_sPairAtomic hx₁ hy₁) (Mem_sPairAtomic hx₂ hy₂))
      | inr b₂ =>
        simp only [Mem] at hy₁ hy₂; simp only [smartProdAtomic, sPairAtomic] at hle
        have := le_sPairAtomic_reflect hx₁ hx₂ hy₁ hy₂ ((le_sInr_iff (Mem_sPairAtomic hx₁ hy₁)).1 hle)
        exact ⟨this.1, by simp only [le]; exact this.2⟩
      | _ => simp [Mem] at hy₂
    | _ => simp [Mem] at hy₁
  | .prod _ _, _, _, _, _, hle => by rw [smartProdAtomic, sPairAtomic, sPairAtomic, le] at hle; exact hle
  | .word _, _, _, _, _, hle => by rw [smartProdAtomic, sPairAtomic, sPairAtomic, le] at hle; exact hle
  | .tree _ _, _, _, _, _, hle => by rw [smartProdAtomic, sPairAtomic, sPairAtomic, le] at hle; exact hle

theorem le_sPair_reflect : ∀ {A B : QO} {x₁ y₁ x₂ y₂ : Val},
    Mem A x₁ → Mem B y₁ → Mem A x₂ → Mem B y₂ →
    le (smartProd A B) (sPair A B x₁ y₁) (sPair A B x₂ y₂) →
    le A x₁ x₂ ∧ le B y₁ y₂
  | .empty, _, _, _, _, _, hx₁, _, _, _, _ => by rw [Mem] at hx₁; exact hx₁.elim
  | .sum A₁ A₂, B, x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hle => by
    cases x₁ with
    | inl a₁ =>
      cases x₂ with
      | inl a₂ =>
        simp only [Mem] at hx₁ hx₂; simp only [smartProd, sPair] at hle
        have := le_sPair_reflect hx₁ hy₁ hx₂ hy₂ ((le_sInl_iff (Mem_sPair hx₁ hy₁)).1 hle)
        exact ⟨by simp only [le]; exact this.1, this.2⟩
      | inr a₂ =>
        simp only [Mem] at hx₁ hx₂; simp only [smartProd, sPair] at hle
        exact absurd hle (not_le_sInl_sInr (Mem_sPair hx₁ hy₁) (Mem_sPair hx₂ hy₂))
      | _ => simp [Mem] at hx₂
    | inr a₁ =>
      cases x₂ with
      | inl a₂ =>
        simp only [Mem] at hx₁ hx₂; simp only [smartProd, sPair] at hle
        exact absurd hle (not_le_sInr_sInl (Mem_sPair hx₁ hy₁) (Mem_sPair hx₂ hy₂))
      | inr a₂ =>
        simp only [Mem] at hx₁ hx₂; simp only [smartProd, sPair] at hle
        have := le_sPair_reflect hx₁ hy₁ hx₂ hy₂ ((le_sInr_iff (Mem_sPair hx₁ hy₁)).1 hle)
        exact ⟨by simp only [le]; exact this.1, this.2⟩
      | _ => simp [Mem] at hx₂
    | _ => simp [Mem] at hx₁
  | .prod _ _, _, _, _, _, _, hx₁, hy₁, hx₂, hy₂, hle => le_sPairAtomic_reflect hx₁ hx₂ hy₁ hy₂ hle
  | .word _, _, _, _, _, _, hx₁, hy₁, hx₂, hy₂, hle => le_sPairAtomic_reflect hx₁ hx₂ hy₁ hy₂ hle
  | .tree _ _, _, _, _, _, _, hx₁, hy₁, hx₂, hy₂, hle => le_sPairAtomic_reflect hx₁ hx₂ hy₁ hy₂ hle

/-- Exact maximal order type of a `QO`. -/
def ordE : QO → Ordinal.{0}
  | .empty => 0
  | .sum A B => nadd (ordE A) (ordE B)
  | .prod A B => nmul (ordE A) (ordE B)
  | .word A => ω ^ (ω ^ (ordE A + 1))
  | .tree v Ys => oT v (Ys.map ordE)

theorem ordE_smartSum (A B : QO) : ordE (smartSum A B) = nadd (ordE A) (ordE B) := by
  unfold smartSum; split_ifs with h1 h2
  · rw [QO.isEmpty_eq_true.1 h1]; simp [ordE]
  · rw [QO.isEmpty_eq_true.1 h2]; simp [ordE]
  · rw [ordE]

private theorem ordE_smartProdAtomic (A : QO) :
    ∀ B : QO, ordE (smartProdAtomic A B) = nmul (ordE A) (ordE B)
  | .empty => by simp [smartProdAtomic, ordE]
  | .sum B₁ B₂ => by
    rw [smartProdAtomic, ordE_smartSum, ordE_smartProdAtomic A B₁, ordE_smartProdAtomic A B₂, ordE, nmul_nadd]
  | .prod _ _ => by rw [smartProdAtomic, ordE]
  | .word _ => by rw [smartProdAtomic, ordE]
  | .tree _ _ => by rw [smartProdAtomic, ordE]

theorem ordE_smartProd : ∀ (A B : QO), ordE (smartProd A B) = nmul (ordE A) (ordE B)
  | .empty, _ => by simp [smartProd, ordE]
  | .sum A₁ A₂, B => by
    rw [smartProd, ordE_smartSum, ordE_smartProd A₁, ordE_smartProd A₂, ordE, nadd_nmul]
  | .prod _ _, B => ordE_smartProdAtomic _ B
  | .word _, B => ordE_smartProdAtomic _ B
  | .tree _ _, B => ordE_smartProdAtomic _ B

theorem ordE_lt_top : ∀ Q : QO, ordE Q < limitOrdinal
  | .empty => by rw [ordE]; exact eps_pos top_epsilon
  | .sum A B => by
    rw [ordE]; rw [← top_epsilon]
    exact nadd_lt_opow (top_epsilon.symm ▸ ordE_lt_top A) (top_epsilon.symm ▸ ordE_lt_top B)
  | .prod A B => by rw [ordE]; exact nmul_lt_fix top_epsilon (ordE_lt_top A) (ordE_lt_top B)
  | .word A => by
    rw [ordE]
    have h1 : ordE A + 1 < limitOrdinal := add_one_lt_of_limit (eps_limit top_epsilon) (ordE_lt_top A)
    exact eps_opow_lt top_epsilon (eps_opow_lt top_epsilon h1)
  | .tree v Ys => by
    rw [ordE]
    exact oT_lt_top v fun a ha => by
      obtain ⟨Y, _, rfl⟩ := List.mem_map.1 ha
      exact ordE_lt_top Y

theorem ordE_lt_big (Q : QO) : ordE Q < big := (ordE_lt_top Q).trans top_lt_big

theorem ordE_atomic_opow : ∀ {Q : QO}, WFE Q → Atomic Q → ∃ e : Ordinal.{0}, ordE Q = ω ^ e
  | .empty, _, h => h.elim
  | .sum _ _, _, h => h.elim
  | .prod A B, hW, _ => by
    rw [WFE] at hW
    obtain ⟨e₁, he₁⟩ := ordE_atomic_opow hW.1 hW.2.2.1
    obtain ⟨e₂, he₂⟩ := ordE_atomic_opow hW.2.1 hW.2.2.2
    exact ⟨nadd e₁ e₂, by rw [ordE, he₁, he₂, nmul_opow]⟩
  | .word A, _, _ => ⟨ω ^ (ordE A + 1), by rw [ordE]⟩
  | .tree v Ys, _, _ =>
    ⟨oT v (Ys.map ordE), by
      rw [ordE]
      exact (oT_eps v fun a ha => by
        obtain ⟨Y, _, rfl⟩ := List.mem_map.1 ha; exact ordE_lt_big Y).symm⟩

theorem ordE_zero_or_ge_omega : ∀ Q : QO, ordE Q = 0 ∨ ω ≤ ordE Q
  | .empty => Or.inl (by rw [ordE])
  | .sum A B => by
    rw [ordE]
    rcases ordE_zero_or_ge_omega A with hA | hA
    · rw [hA, zero_nadd]; exact ordE_zero_or_ge_omega B
    · exact Or.inr (hA.trans (le_nadd_left _ _))
  | .prod A B => by
    rw [ordE]
    rcases ordE_zero_or_ge_omega A with hA | hA
    · rw [hA, zero_nmul]; exact Or.inl rfl
    · rcases ordE_zero_or_ge_omega B with hB | hB
      · rw [hB, nmul_zero]; exact Or.inl rfl
      · right
        have h1 : (1 : Ordinal.{0}) ≤ ordE B := one_lt_omega0.le.trans hB
        have h2 : nmul (ordE A) 1 ≤ nmul (ordE A) (ordE B) := by
          rcases h1.lt_or_eq with hlt | heq
          · exact (nmul_lt_right (omega0_pos.trans_le hA) hlt).le
          · rw [heq]
        rw [nmul_one] at h2
        exact hA.trans h2
  | .word A => by
    right; rw [ordE]
    have h1 : (1 : Ordinal.{0}) ≤ ω ^ (ordE A + 1) :=
      opow_pos (ordE A + 1) omega0_pos |> Order.one_le_iff_pos.2
    simpa only [opow_one] using (isNormal_opow one_lt_omega0).monotone h1
  | .tree v Ys => by
    right; rw [ordE]
    have he := oT_eps v (as := Ys.map ordE) fun a ha => by
      obtain ⟨Y, _, rfl⟩ := List.mem_map.1 ha; exact ordE_lt_big Y
    calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one ω).symm
      _ ≤ ω ^ oT v (Ys.map ordE) := (isNormal_opow one_lt_omega0).monotone (eps_one_lt he).le
      _ = oT v (Ys.map ordE) := he

theorem ordE_pos_of_ne : ∀ {Q : QO}, WFE Q → Q ≠ .empty → 0 < ordE Q
  | .empty, _, h => (h rfl).elim
  | .sum A B, hW, _ => by
    rw [WFE] at hW; rw [ordE]
    exact (ordE_pos_of_ne hW.1 hW.2.2.1).trans_le (le_nadd_left _ _)
  | .prod A B, hW, _ => by
    obtain ⟨e, he⟩ := ordE_atomic_opow hW (by simp [Atomic])
    rw [he]; exact opow_pos e omega0_pos
  | .word A, _, _ => by rw [ordE]; exact opow_pos _ omega0_pos
  | .tree v Ys, hW, _ => by
    obtain ⟨e, he⟩ := ordE_atomic_opow hW (by simp [Atomic])
    rw [he]; exact opow_pos e omega0_pos

private theorem trimEmpty_append_replicate : ∀ Ys : List QO,
    ∃ k : ℕ, Ys = trimEmpty Ys ++ List.replicate k .empty
  | [] => ⟨0, rfl⟩
  | Y :: Ys => by
    obtain ⟨k, hk⟩ := trimEmpty_append_replicate Ys
    unfold trimEmpty; dsimp only
    split_ifs with h
    · simp only [Bool.and_eq_true, QO.isEmpty_eq_true, List.isEmpty_iff] at h
      rcases h with ⟨rfl, hr⟩
      rw [hr, List.nil_append] at hk
      exact ⟨k + 1, by simp [hk, List.replicate_succ]⟩
    · exact ⟨k, by simpa using congrArg (Y :: ·) hk⟩

private theorem pack_replicate_zero_append : ∀ (k : ℕ) (L : List Ordinal.{0}),
    pack (List.replicate k 0 ++ L) = pack L
  | 0, L => rfl
  | k + 1, L => by
    simp only [List.replicate_succ, List.cons_append, pack, mul_zero, zero_add]
    exact pack_replicate_zero_append k L

theorem ordE_trimTree (v : ℕ) (Ys : List QO) :
    ordE (trimTree v Ys) = oT v (Ys.map ordE) := by
  obtain ⟨k, hk⟩ := trimEmpty_append_replicate Ys
  unfold trimTree; rw [ordE, oT, oT]
  congr 2
  conv_rhs => rw [hk]
  rw [List.map_append, List.reverse_append, List.map_replicate, List.reverse_replicate]
  rw [show ordE QO.empty = 0 from by rw [ordE]]
  exact (pack_replicate_zero_append k _).symm

/-! ### Syntactic norm `qnorm` -/

/-- Syntactic norm upper-bounding `norm (ordE Q)` and strictly dominating every sub-QO. -/
def qnorm : QO → ℕ
  | .empty => 1
  | .sum A B => qnorm A + qnorm B
  | .prod A B => 2 * qnorm A * qnorm B
  | .word A => qnorm A + 4
  | .tree _ Ys => 3 + Ys.length + (Ys.map qnorm).foldl max 0
termination_by Q => sizeOf Q
decreasing_by
  all_goals (simp_wf; try omega)
  · have := List.sizeOf_lt_of_mem ‹_›; omega

theorem qnorm_pos : ∀ Q : QO, 1 ≤ qnorm Q
  | .empty => by rw [qnorm]
  | .sum A B => by rw [qnorm]; have := qnorm_pos A; omega
  | .prod A B => by rw [qnorm]; have := qnorm_pos A; have := qnorm_pos B; nlinarith
  | .word A => by rw [qnorm]; omega
  | .tree _ _ => by rw [qnorm]; omega

private theorem foldl_max_le : ∀ (L : List ℕ) (init M : ℕ),
    init ≤ M → (∀ x ∈ L, x ≤ M) → L.foldl max init ≤ M
  | [], _, _, hi, _ => hi
  | x :: xs, init, M, hi, hx =>
    foldl_max_le xs (max init x) M (max_le hi (hx x (by simp)))
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))

private theorem le_foldl_max_init : ∀ (L : List ℕ) (init : ℕ), init ≤ L.foldl max init
  | [], _ => le_rfl
  | x :: xs, init => (le_max_left init x).trans (le_foldl_max_init xs (max init x))

private theorem mem_le_foldl_max : ∀ {L : List ℕ} {x : ℕ} (init : ℕ),
    x ∈ L → x ≤ L.foldl max init
  | [], _, _, h => by simp at h
  | y :: ys, x, init, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact (le_max_right init x).trans (le_foldl_max_init ys (max init x))
    · exact mem_le_foldl_max (max init y) h'

theorem qnorm_lt_tree {v : ℕ} {Ys : List QO} {Y : QO} (hY : Y ∈ Ys) :
    qnorm Y < qnorm (.tree v Ys) := by
  rw [qnorm]
  have h1 : qnorm Y ≤ (Ys.map qnorm).foldl max 0 :=
    mem_le_foldl_max 0 (List.mem_map.2 ⟨Y, hY, rfl⟩)
  omega

theorem qnorm_smartSum_le (A B : QO) : qnorm (smartSum A B) ≤ qnorm A + qnorm B := by
  unfold smartSum; split_ifs
  · have := qnorm_pos A; omega
  · have := qnorm_pos B; omega
  · rw [qnorm]

private theorem qnorm_smartProdAtomic_le (A : QO) :
    ∀ B : QO, qnorm (smartProdAtomic A B) ≤ 2 * qnorm A * qnorm B
  | .empty => by rw [smartProdAtomic, qnorm]; have := qnorm_pos A; nlinarith
  | .sum B₁ B₂ => by
    rw [smartProdAtomic]
    have h0 := qnorm_smartSum_le (smartProdAtomic A B₁) (smartProdAtomic A B₂)
    have h1 := qnorm_smartProdAtomic_le A B₁
    have h2 := qnorm_smartProdAtomic_le A B₂
    have h3 : qnorm (.sum B₁ B₂) = qnorm B₁ + qnorm B₂ := by rw [qnorm]
    rw [h3]; nlinarith
  | .prod _ _ => by rw [smartProdAtomic, qnorm]
  | .word _ => by rw [smartProdAtomic, qnorm]
  | .tree _ _ => by rw [smartProdAtomic, qnorm]

theorem qnorm_smartProd_le : ∀ (A B : QO), qnorm (smartProd A B) ≤ 2 * qnorm A * qnorm B
  | .empty, B => by rw [smartProd, qnorm]; have := qnorm_pos B; nlinarith
  | .sum A₁ A₂, B => by
    rw [smartProd]
    have h0 := qnorm_smartSum_le (smartProd A₁ B) (smartProd A₂ B)
    have h1 := qnorm_smartProd_le A₁ B
    have h2 := qnorm_smartProd_le A₂ B
    have h3 : qnorm (.sum A₁ A₂) = qnorm A₁ + qnorm A₂ := by rw [qnorm]
    rw [h3]; nlinarith
  | .prod _ _, B => qnorm_smartProdAtomic_le _ B
  | .word _, B => qnorm_smartProdAtomic_le _ B
  | .tree _ _, B => qnorm_smartProdAtomic_le _ B

theorem norm_ordE_le_qnorm : ∀ Q : QO, norm (ordE Q) ≤ qnorm Q
  | .empty => by rw [ordE, norm_zero, qnorm]
  | .sum A B => by
    rw [ordE, qnorm]
    exact (norm_nadd_le _ _).trans (Nat.add_le_add (norm_ordE_le_qnorm A) (norm_ordE_le_qnorm B))
  | .prod A B => by
    rw [ordE, qnorm]
    have h1 := norm_nmul_le (ordE_lt_top A) (ordE_lt_top B)
    have h2 := norm_ordE_le_qnorm A
    have h3 := norm_ordE_le_qnorm B
    nlinarith
  | .word A => by
    rw [ordE, qnorm]
    exact (norm_opow_opow_succ_le (ordE_lt_top A)).trans (Nat.add_le_add_right (norm_ordE_le_qnorm A) 4)
  | .tree v Ys => by
    rw [ordE, qnorm]
    have hle := norm_oT_le v (as := Ys.map ordE) (M := (Ys.map qnorm).foldl max 0)
      (fun a ha => by obtain ⟨Y, _, rfl⟩ := List.mem_map.1 ha; exact ordE_lt_top Y)
      (fun a ha => by obtain ⟨Y, _, rfl⟩ := List.mem_map.1 ha; exact ordE_zero_or_ge_omega Y)
      (fun a ha => by
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 ha
        exact (norm_ordE_le_qnorm Y).trans (mem_le_foldl_max 0 (List.mem_map.2 ⟨Y, hY, rfl⟩)))
    rw [List.length_map] at hle
    omega

/-! ## 4. Weight-nonincreasing exact residuals `ResidualE` for all 5 QO constructors -/

/-- A weight-nonincreasing residual of `Q` at `z` respecting `WFE` and exact order type `ordE`. -/
structure ResidualE (Q : QO) (z : Val) where
  target : QO
  wfe : WFE target
  ord_lt : ordE target < ordE Q
  map : Val → Val
  mem : ∀ u, Mem Q u → ¬ le Q z u → Mem target (map u)
  wt_le : ∀ u, Mem Q u → ¬ le Q z u → (map u).wt ≤ u.wt
  reflect : ∀ u t, Mem Q u → ¬ le Q z u → Mem Q t → ¬ le Q z t →
    le target (map u) (map t) → le Q u t

private theorem nadd_lt_eps {E x y : Ordinal.{0}} (hE : ω ^ E = E) (hx : x < E) (hy : y < E) :
    nadd x y < E := by
  rw [← hE] at hx hy ⊢
  exact nadd_lt_opow hx hy

private theorem ordE_sumL_lt {R : Ordinal.{0}} (hR : ω ^ R = R) :
    ∀ {Zs : List QO}, (∀ Z ∈ Zs, ordE Z < R) → ordE (sumL Zs) < R
  | [], _ => by rw [sumL, ordE]; exact eps_pos hR
  | Z :: Zs, h => by
    rw [sumL, ordE_smartSum]
    exact nadd_lt_eps hR (h Z (by simp)) (ordE_sumL_lt hR fun X hX => h X (List.mem_cons_of_mem _ hX))

/-! ### 4.1 Sum and product residuals -/

def residualSumLeftE {A B : QO} (h : WFE (.sum A B)) {a : Val} (rA : ResidualE A a) :
    ResidualE (.sum A B) (.inl a) where
  target := smartSum rA.target B
  wfe := by rw [WFE] at h; exact WFE_smartSum rA.wfe h.2.1
  ord_lt := by rw [ordE_smartSum, ordE]; exact nadd_lt_left rA.ord_lt
  map := fun u => match u with
    | .inl x => sInl B (rA.map x)
    | .inr y => sInr rA.target y
    | _ => u
  mem := fun u hu hnot => by
    cases u with
    | inl x => simp only [Mem] at hu; simp only [le] at hnot; exact Mem_sInl (rA.mem x hu hnot)
    | inr y => simp only [Mem] at hu; exact Mem_sInr hu
    | _ => simp [Mem] at hu
  wt_le := fun u hu hnot => by
    cases u with
    | inl x =>
      simp only [Mem] at hu; simp only [le] at hnot
      exact (wt_sInl B _).trans_le (rA.wt_le x hu hnot)
    | inr y => exact (wt_sInr rA.target y).le
    | _ => simp [Mem] at hu
  reflect := fun u t hu hnu ht hnt hle => by
    cases u with
    | inl x₁ =>
      cases t with
      | inl x₂ =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnu hnt ⊢
        exact rA.reflect x₁ x₂ hu hnu ht hnt ((le_sInl_iff (rA.mem x₁ hu hnu)).1 hle)
      | inr y =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnu
        exact absurd hle (not_le_sInl_sInr (rA.mem x₁ hu hnu) ht)
      | _ => simp [Mem] at ht
    | inr y₁ =>
      cases t with
      | inl x =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnt
        exact absurd hle (not_le_sInr_sInl hu (rA.mem x ht hnt))
      | inr y₂ => dsimp only at hle; simp only [Mem] at hu ht; simp only [le]; exact (le_sInr_iff hu).1 hle
      | _ => simp [Mem] at ht
    | _ => simp [Mem] at hu

def residualSumRightE {A B : QO} (h : WFE (.sum A B)) {b : Val} (rB : ResidualE B b) :
    ResidualE (.sum A B) (.inr b) where
  target := smartSum A rB.target
  wfe := by rw [WFE] at h; exact WFE_smartSum h.1 rB.wfe
  ord_lt := by rw [ordE_smartSum, ordE]; exact nadd_lt_right rB.ord_lt
  map := fun u => match u with
    | .inl x => sInl rB.target x
    | .inr y => sInr A (rB.map y)
    | _ => u
  mem := fun u hu hnot => by
    cases u with
    | inl x => simp only [Mem] at hu; exact Mem_sInl hu
    | inr y => simp only [Mem] at hu; simp only [le] at hnot; exact Mem_sInr (rB.mem y hu hnot)
    | _ => simp [Mem] at hu
  wt_le := fun u hu hnot => by
    cases u with
    | inl x => exact (wt_sInl rB.target x).le
    | inr y =>
      simp only [Mem] at hu; simp only [le] at hnot
      exact (wt_sInr A _).trans_le (rB.wt_le y hu hnot)
    | _ => simp [Mem] at hu
  reflect := fun u t hu hnu ht hnt hle => by
    cases u with
    | inl x₁ =>
      cases t with
      | inl x₂ => dsimp only at hle; simp only [Mem] at hu ht; simp only [le]; exact (le_sInl_iff hu).1 hle
      | inr y =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnt
        exact absurd hle (not_le_sInl_sInr hu (rB.mem y ht hnt))
      | _ => simp [Mem] at ht
    | inr y₁ =>
      cases t with
      | inl x =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnu
        exact absurd hle (not_le_sInr_sInl (rB.mem y₁ hu hnu) ht)
      | inr y₂ =>
        dsimp only at hle; simp only [Mem] at hu ht; simp only [le] at hnu hnt ⊢
        exact rB.reflect y₁ y₂ hu hnu ht hnt ((le_sInr_iff (rB.mem y₁ hu hnu)).1 hle)
      | _ => simp [Mem] at ht
    | _ => simp [Mem] at hu

def residualProdE {A B : QO} (h : WFE (.prod A B)) {a b : Val}
    (rA : ResidualE A a) (rB : ResidualE B b) :
    ResidualE (.prod A B) (.pair a b) where
  target := smartSum (smartProd rA.target B) (smartProd A rB.target)
  wfe := by
    rw [WFE] at h
    exact WFE_smartSum (WFE_smartProd rA.wfe h.2.1) (WFE_smartProd h.1 rB.wfe)
  ord_lt := by
    obtain ⟨e, he⟩ := ordE_atomic_opow h (by simp [Atomic])
    rw [ordE_smartSum, ordE_smartProd, ordE_smartProd, he]
    rw [WFE] at h
    have hA_pos : 0 < ordE A := by
      obtain ⟨eA, heA⟩ := ordE_atomic_opow h.1 h.2.2.1; rw [heA]; exact opow_pos _ omega0_pos
    have hB_pos : 0 < ordE B := by
      obtain ⟨eB, heB⟩ := ordE_atomic_opow h.2.1 h.2.2.2; rw [heB]; exact opow_pos _ omega0_pos
    have h1 : nmul (ordE rA.target) (ordE B) < ω ^ e := by
      rw [← he, ordE]; exact nmul_lt_left hB_pos rA.ord_lt
    have h2 : nmul (ordE A) (ordE rB.target) < ω ^ e := by
      rw [← he, ordE]; exact nmul_lt_right hA_pos rB.ord_lt
    exact nadd_lt_opow h1 h2
  map := fun u => match u with
    | .pair x y =>
        if le A a x then sInr (smartProd rA.target B) (sPair A rB.target x (rB.map y))
        else sInl (smartProd A rB.target) (sPair rA.target B (rA.map x) y)
    | _ => u
  mem := fun u hu hnot => by
    cases u with
    | pair x y =>
      rw [Mem] at hu; rw [le] at hnot; dsimp only
      split_ifs with hx
      · exact Mem_sInr (Mem_sPair hu.1 (rB.mem y hu.2 fun hy => hnot ⟨hx, hy⟩))
      · exact Mem_sInl (Mem_sPair (rA.mem x hu.1 hx) hu.2)
    | _ => simp [Mem] at hu
  wt_le := fun u hu hnot => by
    cases u with
    | pair x y =>
      rw [Mem] at hu; rw [le] at hnot; dsimp only
      split_ifs with hx
      · rw [wt_sInr, wt_sPair, Val.wt]; have := rB.wt_le y hu.2 fun hy => hnot ⟨hx, hy⟩; omega
      · rw [wt_sInl, wt_sPair, Val.wt]; have := rA.wt_le x hu.1 hx; omega
    | _ => simp [Mem] at hu
  reflect := fun u t hu hnu ht hnt hle => by
    cases u with
    | pair x₁ y₁ =>
      cases t with
      | pair x₂ y₂ =>
        rw [Mem] at hu ht; rw [le] at hnu hnt ⊢; dsimp only at hle
        split_ifs at hle with h1 h2 h2
        · have hm1 := rB.mem y₁ hu.2 fun hy => hnu ⟨h1, hy⟩
          have hm2 := rB.mem y₂ ht.2 fun hy => hnt ⟨h2, hy⟩
          have hpair := le_sPair_reflect hu.1 hm1 ht.1 hm2 ((le_sInr_iff (Mem_sPair hu.1 hm1)).1 hle)
          exact ⟨hpair.1, rB.reflect y₁ y₂ hu.2 (fun hy => hnu ⟨h1, hy⟩) ht.2 (fun hy => hnt ⟨h2, hy⟩) hpair.2⟩
        · exact absurd hle (not_le_sInr_sInl
            (Mem_sPair hu.1 (rB.mem y₁ hu.2 fun hy => hnu ⟨h1, hy⟩))
            (Mem_sPair (rA.mem x₂ ht.1 h2) ht.2))
        · exact absurd hle (not_le_sInl_sInr
            (Mem_sPair (rA.mem x₁ hu.1 h1) hu.2)
            (Mem_sPair ht.1 (rB.mem y₂ ht.2 fun hy => hnt ⟨h2, hy⟩)))
        · have hm1 := rA.mem x₁ hu.1 h1
          have hm2 := rA.mem x₂ ht.1 h2
          have hpair := le_sPair_reflect hm1 hu.2 hm2 ht.2 ((le_sInl_iff (Mem_sPair hm1 hu.2)).1 hle)
          exact ⟨rA.reflect x₁ x₂ hu.1 h1 ht.1 h2 hpair.1, hpair.2⟩
      | _ => simp [Mem] at ht
    | _ => simp [Mem] at hu

/-! ### 4.2 Word (Higman) residual with exact order type `ω ^ (ω ^ (α + 1))` -/

def residualWordNilE (A : QO) (hA : WFE A) : ResidualE (.word A) (.word []) where
  target := .empty
  wfe := by rw [WFE]; trivial
  ord_lt := by rw [ordE, ordE]; exact opow_pos _ omega0_pos
  map := id
  mem := fun u hu hnot => by
    cases u with
    | word w => rw [le] at hnot; exact absurd (Hig.nil_left w) hnot
    | _ => simp [Mem] at hu
  wt_le := fun _ _ _ => le_rfl
  reflect := fun u _ hu hnot => by
    cases u with
    | word w => rw [le] at hnot; exact absurd (Hig.nil_left w) hnot
    | _ => simp [Mem] at hu

def residualWordConsE {A : QO} (hA : WFE A) {a : Val} (_ha : Mem A a) {zs : List Val}
    (rA : ResidualE A a) (rZ : ResidualE (.word A) (.word zs)) :
    ResidualE (.word A) (.word (a :: zs)) where
  target := smartSum (.word rA.target) (smartProd (.word rA.target) (smartProd A rZ.target))
  wfe := WFE_smartSum (by rw [WFE]; exact rA.wfe)
    (WFE_smartProd (by rw [WFE]; exact rA.wfe) (WFE_smartProd hA rZ.wfe))
  ord_lt := by
    rw [ordE_smartSum, ordE_smartProd, ordE_smartProd]
    conv_rhs => rw [ordE]
    set E := ordE A + 1
    have hW'_lt : ordE (.word rA.target) < ω ^ (ω ^ E) := by
      rw [ordE]
      have h1 : ordE rA.target + 1 < E :=
        (Order.add_one_le_of_lt rA.ord_lt).trans_lt (lt_add_one (ordE A))
      exact (opow_lt_opow_iff_right one_lt_omega0).2 ((opow_lt_opow_iff_right one_lt_omega0).2 h1)
    have hA_lt : ordE A < ω ^ (ω ^ E) := by
      have h1 : ordE A < ω ^ E :=
        (lt_add_one (ordE A)).trans_le (right_le_opow E one_lt_omega0)
      exact h1.trans_le (right_le_opow (ω ^ E) one_lt_omega0)
    have hZ_lt : ordE rZ.target < ω ^ (ω ^ E) := by
      have := rZ.ord_lt; rwa [ordE] at this
    have hprod1 : nmul (ordE A) (ordE rZ.target) < ω ^ (ω ^ E) :=
      nmul_lt_opow_opow hA_lt hZ_lt
    have hprod2 : nmul (ordE (.word rA.target)) (nmul (ordE A) (ordE rZ.target)) < ω ^ (ω ^ E) :=
      nmul_lt_opow_opow hW'_lt hprod1
    exact nadd_lt_opow hW'_lt hprod2
  map := fun u => match u with
    | .word w =>
        match splitFirst (le A a) w with
        | .inl _ => sInl (smartProd (.word rA.target) (smartProd A rZ.target)) (.word (w.map rA.map))
        | .inr ⟨⟨u', b, v⟩, _, _, _⟩ =>
            sInr (.word rA.target)
              (sPair (.word rA.target) (smartProd A rZ.target)
                (.word (u'.map rA.map)) (sPair A rZ.target b (rZ.map (.word v))))
    | _ => u
  mem := fun u hu hnot => by
    cases u with
    | word w =>
      rw [Mem] at hu; rw [le] at hnot; dsimp only
      cases hs : splitFirst (le A a) w with
      | inl hall =>
        refine Mem_sInl (by
          rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          exact rA.mem x (hu x hx) (hall x hx))
      | inr p =>
        rcases p with ⟨⟨u', b, v⟩, heq, hu', hb⟩
        dsimp only at heq hu' hb
        have hv_not : ¬ le (.word A) (.word zs) (.word v) := fun hv => by
          rw [le] at hv; exact hnot (Hig.cons_left_iff.2 ⟨u', b, v, heq, hb, hv⟩)
        have hmem_u' : ∀ x ∈ u', Mem A x := fun x hx => hu x (heq ▸ List.mem_append_left _ hx)
        have hmem_b : Mem A b := hu b (heq ▸ by simp)
        have hmem_v : Mem (.word A) (.word v) := by
          rw [Mem]; exact fun x hx => hu x (heq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        refine Mem_sInr (Mem_sPair ?_ (Mem_sPair hmem_b (rZ.mem (.word v) hmem_v hv_not)))
        rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact rA.mem x (hmem_u' x hx) (hu' x hx)
    | _ => simp [Mem] at hu
  wt_le := fun u hu hnot => by
    cases u with
    | word w =>
      rw [Mem] at hu; rw [le] at hnot; dsimp only
      cases hs : splitFirst (le A a) w with
      | inl hall =>
        rw [wt_sInl, Val.wt, Val.wt]
        have := Val.wtL_map_le rA.map fun x hx => rA.wt_le x (hu x hx) (hall x hx)
        omega
      | inr p =>
        rcases p with ⟨⟨u', b, v⟩, heq, hu', hb⟩
        dsimp only at heq hu' hb
        have hv_not : ¬ le (.word A) (.word zs) (.word v) := fun hv => by
          rw [le] at hv; exact hnot (Hig.cons_left_iff.2 ⟨u', b, v, heq, hb, hv⟩)
        have hmem_u' : ∀ x ∈ u', Mem A x := fun x hx => hu x (heq ▸ List.mem_append_left _ hx)
        have hmem_v : Mem (.word A) (.word v) := by
          rw [Mem]; exact fun x hx => hu x (heq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        rw [wt_sInr, wt_sPair, wt_sPair, Val.wt, Val.wt]
        have h1 := Val.wtL_map_le rA.map fun x hx => rA.wt_le x (hmem_u' x hx) (hu' x hx)
        have h2 := rZ.wt_le (.word v) hmem_v hv_not
        rw [Val.wt] at h2
        rw [heq, Val.wtL_append, Val.wtL]
        omega
    | _ => simp [Mem] at hu
  reflect := fun u t hu hnu ht hnt hle => by
    cases u with
    | word w₁ =>
      cases t with
      | word w₂ =>
        rw [Mem] at hu ht; rw [le] at hnu hnt ⊢; dsimp only at hle
        cases hs₁ : splitFirst (le A a) w₁ with
        | inl hall₁ =>
          cases hs₂ : splitFirst (le A a) w₂ with
          | inl hall₂ =>
            simp only [hs₁, hs₂] at hle
            have hm1 : Mem (.word rA.target) (.word (w₁.map rA.map)) := by
              rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
              exact rA.mem x (hu x hx) (hall₁ x hx)
            have h1 := (le_sInl_iff hm1).1 hle; rw [le] at h1
            exact Hig.map_reflect (P₁ := fun x => Mem A x ∧ ¬ le A a x)
              (P₂ := fun x => Mem A x ∧ ¬ le A a x) rA.map
              (fun x y hx hy hxy => rA.reflect x y hx.1 hx.2 hy.1 hy.2 hxy)
              (fun x hx => ⟨hu x hx, hall₁ x hx⟩) (fun x hx => ⟨ht x hx, hall₂ x hx⟩) h1
          | inr p₂ =>
            rcases p₂ with ⟨⟨u₂, b₂, v₂⟩, heq₂, hu₂, hb₂⟩
            simp only [hs₁, hs₂] at hle
            have hm1 : Mem (.word rA.target) (.word (w₁.map rA.map)) := by
              rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
              exact rA.mem x (hu x hx) (hall₁ x hx)
            have hv₂_not : ¬ le (.word A) (.word zs) (.word v₂) := fun hv => by
              rw [le] at hv; exact hnt (Hig.cons_left_iff.2 ⟨u₂, b₂, v₂, heq₂, hb₂, hv⟩)
            have hm2 : Mem (smartProd (.word rA.target) (smartProd A rZ.target)) _ :=
              Mem_sPair (by
                rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
                exact rA.mem x (ht x (heq₂ ▸ List.mem_append_left _ hx)) (hu₂ x hx))
                (Mem_sPair (ht b₂ (heq₂ ▸ by simp))
                  (rZ.mem (.word v₂)
                    (by rw [Mem]; exact fun x hx => ht x (heq₂ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
                    hv₂_not))
            exact absurd hle (not_le_sInl_sInr hm1 hm2)
        | inr p₁ =>
          rcases p₁ with ⟨⟨u₁, b₁, v₁⟩, heq₁, hu₁, hb₁⟩
          have hv₁_not : ¬ le (.word A) (.word zs) (.word v₁) := fun hv => by
            rw [le] at hv; exact hnu (Hig.cons_left_iff.2 ⟨u₁, b₁, v₁, heq₁, hb₁, hv⟩)
          have hmu₁ : Mem (.word rA.target) (.word (u₁.map rA.map)) := by
            rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
            exact rA.mem x (hu x (heq₁ ▸ List.mem_append_left _ hx)) (hu₁ x hx)
          have hmb₁ : Mem A b₁ := hu b₁ (heq₁ ▸ by simp)
          have hmv₁ : Mem (.word A) (.word v₁) := by
            rw [Mem]; exact fun x hx => hu x (heq₁ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
          have hmrv₁ : Mem rZ.target (rZ.map (.word v₁)) := rZ.mem (.word v₁) hmv₁ hv₁_not
          cases hs₂ : splitFirst (le A a) w₂ with
          | inl hall₂ =>
            simp only [hs₁, hs₂] at hle
            have hm2 : Mem (.word rA.target) (.word (w₂.map rA.map)) := by
              rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
              exact rA.mem x (ht x hx) (hall₂ x hx)
            exact absurd hle (not_le_sInr_sInl (Mem_sPair hmu₁ (Mem_sPair hmb₁ hmrv₁)) hm2)
          | inr p₂ =>
            rcases p₂ with ⟨⟨u₂, b₂, v₂⟩, heq₂, hu₂, hb₂⟩
            simp only [hs₁, hs₂] at hle
            have hv₂_not : ¬ le (.word A) (.word zs) (.word v₂) := fun hv => by
              rw [le] at hv; exact hnt (Hig.cons_left_iff.2 ⟨u₂, b₂, v₂, heq₂, hb₂, hv⟩)
            have hmu₂ : Mem (.word rA.target) (.word (u₂.map rA.map)) := by
              rw [Mem]; intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
              exact rA.mem x (ht x (heq₂ ▸ List.mem_append_left _ hx)) (hu₂ x hx)
            have hmb₂ : Mem A b₂ := ht b₂ (heq₂ ▸ by simp)
            have hmv₂ : Mem (.word A) (.word v₂) := by
              rw [Mem]; exact fun x hx => ht x (heq₂ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
            have hmrv₂ : Mem rZ.target (rZ.map (.word v₂)) := rZ.mem (.word v₂) hmv₂ hv₂_not
            have hp1 := le_sPair_reflect hmu₁ (Mem_sPair hmb₁ hmrv₁) hmu₂ (Mem_sPair hmb₂ hmrv₂)
              ((le_sInr_iff (Mem_sPair hmu₁ (Mem_sPair hmb₁ hmrv₁))).1 hle)
            have hp2 := le_sPair_reflect hmb₁ hmrv₁ hmb₂ hmrv₂ hp1.2
            have hu_hig : Hig (le A) u₁ u₂ := by
              have h1 := hp1.1; rw [le] at h1
              exact Hig.map_reflect (P₁ := fun x => Mem A x ∧ ¬ le A a x)
                (P₂ := fun x => Mem A x ∧ ¬ le A a x) rA.map
                (fun x y hx hy hxy => rA.reflect x y hx.1 hx.2 hy.1 hy.2 hxy)
                (fun x hx => ⟨hu x (heq₁ ▸ List.mem_append_left _ hx), hu₁ x hx⟩)
                (fun x hx => ⟨ht x (heq₂ ▸ List.mem_append_left _ hx), hu₂ x hx⟩) h1
            have hv_hig : Hig (le A) v₁ v₂ := by
              have h1 := rZ.reflect (.word v₁) (.word v₂) hmv₁ hv₁_not hmv₂ hv₂_not hp2.2
              rwa [le] at h1
            rw [heq₁, heq₂]
            exact hu_hig.append (.cons hp2.1 hv_hig)
      | _ => simp [Mem] at ht
    | _ => simp [Mem] at hu

/-! ### 4.3 Fixed-arity tree residual with `smartProd` -/

/-- Recursive map for `fix j f cs` using `sPair` / `smartProd`. -/
def fixMapE (Ys : List QO) (j : ℕ) (f : Val) (cs : List Val)
    (eF : Val → Val) (eC : ℕ → Val → Val) (Zs : List QO) : Val → Val
  | .var b ds => .var b (ds.map (fixMapE Ys j f cs eF eC Zs))
  | .fix k g ds =>
      if k = j then
        if le (Ys.getD j .empty) f g then
          match j with
          | 0 => .fix 0 g ds
          | m + 1 =>
              if hex : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds.length),
                  ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds.getD i (.var 0 [])) then
                let i := Classical.choose hex
                .fix m (sInr (Ys.getD m .empty)
                    (sPair (Ys.getD (m + 1) .empty) (sumL Zs) g
                      (sumLIn i Zs (eC i (ds.getD i (.var 0 []))))))
                  ((ds.eraseIdx i).attach.map fun x => fixMapE Ys (m + 1) f cs eF eC Zs x.1)
              else .fix k g ds
        else .fix j (eF g) (ds.map (fixMapE Ys j f cs eF eC Zs))
      else
        match j with
        | 0 => .fix k g (ds.map (fixMapE Ys 0 f cs eF eC Zs))
        | m + 1 =>
            if k = m then
              .fix m (sInl (smartProd (Ys.getD (m + 1) .empty) (sumL Zs)) g)
                (ds.map (fixMapE Ys (m + 1) f cs eF eC Zs))
            else .fix k g (ds.map (fixMapE Ys (m + 1) f cs eF eC Zs))
  | u => u
termination_by u => sizeOf u
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem (List.mem_of_mem_eraseIdx x.2)) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)

private theorem fixMapE_fix (Ys : List QO) (j : ℕ) (f : Val) (cs : List Val)
    (eF : Val → Val) (eC : ℕ → Val → Val) (Zs : List QO) (k : ℕ) (g : Val) (ds : List Val) :
    fixMapE Ys j f cs eF eC Zs (.fix k g ds) =
      if k = j then
        if le (Ys.getD j .empty) f g then
          match j with
          | 0 => .fix 0 g ds
          | m + 1 =>
              if hex : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds.length),
                  ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds.getD i (.var 0 [])) then
                let i := Classical.choose hex
                .fix m (sInr (Ys.getD m .empty)
                    (sPair (Ys.getD (m + 1) .empty) (sumL Zs) g
                      (sumLIn i Zs (eC i (ds.getD i (.var 0 []))))))
                  ((ds.eraseIdx i).map (fixMapE Ys (m + 1) f cs eF eC Zs))
              else .fix k g ds
        else .fix j (eF g) (ds.map (fixMapE Ys j f cs eF eC Zs))
      else
        match j with
        | 0 => .fix k g (ds.map (fixMapE Ys 0 f cs eF eC Zs))
        | m + 1 =>
            if k = m then
              .fix m (sInl (smartProd (Ys.getD (m + 1) .empty) (sumL Zs)) g)
                (ds.map (fixMapE Ys (m + 1) f cs eF eC Zs))
            else .fix k g (ds.map (fixMapE Ys (m + 1) f cs eF eC Zs)) := by
  conv_lhs => unfold fixMapE
  dsimp only
  by_cases hkj : k = j <;> simp only [hkj, ↓reduceIte]
  by_cases hfg : le (Ys.getD j .empty) f g <;> simp only [hfg, ↓reduceIte]
  cases j with
  | zero => rfl
  | succ m =>
    by_cases hex : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds.length),
        ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds.getD i (.var 0 []))
    · simp only [hex, ↓reduceDIte]
      congr 1
      have h : ∀ (l : List Val) (fn : Val → Val), (l.attach.map fun x => fn x.1) = l.map fn := by simp
      exact h (ds.eraseIdx (Classical.choose hex)) (fixMapE Ys (m + 1) f cs eF eC Zs)
    · simp only [hex, ↓reduceDIte]

/-- Updated arity list for a fixed-arity residual using `smartProd`. -/
def fixRawYsE (Ys : List QO) (j : ℕ) (Y' : QO) (Zs : List QO) : List QO :=
  match j with
  | 0 => Ys.set 0 Y'
  | m + 1 => (Ys.set (m + 1) Y').set m
      (smartSum (Ys.getD m .empty) (smartProd (Ys.getD (m + 1) .empty) (sumL Zs)))

private theorem fixRawYsE_length (Ys : List QO) (j : ℕ) (Y' : QO) (Zs : List QO) :
    (fixRawYsE Ys j Y' Zs).length = Ys.length := by cases j <;> simp [fixRawYsE]

private theorem fixRawYsE_getD_eq {Ys : List QO} {j : ℕ} (hj : j < Ys.length) (Y' : QO) (Zs : List QO) :
    (fixRawYsE Ys j Y' Zs).getD j .empty = Y' := by
  cases j with
  | zero => rw [fixRawYsE, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_set_self]
  | succ m =>
    rw [fixRawYsE, List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_set_ne (by omega), List.getElem_set_self]

private theorem fixRawYsE_getD_pred {Ys : List QO} {m : ℕ} (hj : m + 1 < Ys.length) (Y' : QO) (Zs : List QO) :
    (fixRawYsE Ys (m + 1) Y' Zs).getD m .empty =
      smartSum (Ys.getD m .empty) (smartProd (Ys.getD (m + 1) .empty) (sumL Zs)) := by
  rw [fixRawYsE, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self]

private theorem fixRawYsE_getD_other (Ys : List QO) (j : ℕ) (Y' : QO) (Zs : List QO)
    {k : ℕ} (hk1 : k ≠ j) (hk2 : ∀ m, j = m + 1 → k ≠ m) :
    (fixRawYsE Ys j Y' Zs).getD k .empty = Ys.getD k .empty := by
  cases j with
  | zero =>
    by_cases hk : k < Ys.length
    · rw [fixRawYsE, List.getD_eq_getElem _ _ (by simpa using hk),
        List.getElem_set_ne (Ne.symm hk1), List.getD_eq_getElem _ _ hk]
    · rw [fixRawYsE, List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (not_lt.1 hk)]
  | succ m =>
    have hkm : k ≠ m := hk2 m rfl
    by_cases hk : k < Ys.length
    · rw [fixRawYsE, List.getD_eq_getElem _ _ (by simpa using hk),
        List.getElem_set_ne (Ne.symm hkm), List.getElem_set_ne (Ne.symm hk1),
        List.getD_eq_getElem _ _ hk]
    · rw [fixRawYsE, List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (not_lt.1 hk)]

private theorem le_tree_sub_var {v : ℕ} {Ys : List QO} {u d : Val} {b : ℕ} {ds : List Val}
    (hd : d ∈ ds) (h : le (.tree v Ys) u d) : le (.tree v Ys) u (.var b ds) := by
  rw [le_tree_iff]; unfold TLe; exact Or.inl ⟨d, hd, le_tree_iff.1 h⟩

private theorem le_tree_sub_fix {v : ℕ} {Ys : List QO} {u d : Val} {k : ℕ} {g : Val} {ds : List Val}
    (hd : d ∈ ds) (h : le (.tree v Ys) u d) : le (.tree v Ys) u (.fix k g ds) := by
  rw [le_tree_iff]; unfold TLe; exact Or.inl ⟨d, hd, le_tree_iff.1 h⟩

private theorem le_tree_var_iff {v : ℕ} {Ys : List QO} {u : Val} {b : ℕ} {ds : List Val} :
    le (.tree v Ys) u (.var b ds) ↔
      (∃ d ∈ ds, le (.tree v Ys) u d) ∨
      match u with
      | .var a cs => a = b ∧ Hig (le (.tree v Ys)) cs ds
      | _ => False := by
  rw [le_tree_iff]; unfold TLe; rw [le_tree_eq_TLe]
  constructor
  · rintro (⟨d, hd, h⟩ | h)
    · exact Or.inl ⟨d, hd, h⟩
    · right; cases u with
      | var a cs => exact ⟨h.1, TLeHig_iff_Hig.1 h.2⟩
      | _ => exact h
  · rintro (⟨d, hd, h⟩ | h)
    · exact Or.inl ⟨d, hd, h⟩
    · right; cases u with
      | var a cs => exact ⟨h.1, TLeHig_iff_Hig.2 h.2⟩
      | _ => exact h

private theorem le_tree_fix_iff {v : ℕ} {Ys : List QO} {u : Val} {k : ℕ} {g : Val} {ds : List Val} :
    le (.tree v Ys) u (.fix k g ds) ↔
      (∃ d ∈ ds, le (.tree v Ys) u d) ∨
      match u with
      | .fix j f cs => j = k ∧ le (Ys.getD k .empty) f g ∧ List.Forall₂ (le (.tree v Ys)) cs ds
      | _ => False := by
  rw [le_tree_iff]; unfold TLe; rw [le_tree_eq_TLe]
  constructor
  · rintro (⟨d, hd, h⟩ | h)
    · exact Or.inl ⟨d, hd, h⟩
    · right; cases u with
      | fix j f cs => exact ⟨h.1, h.2.1, TLeAll_iff_Forall₂.1 h.2.2⟩
      | _ => exact h
  · rintro (⟨d, hd, h⟩ | h)
    · exact Or.inl ⟨d, hd, h⟩
    · right; cases u with
      | fix j f cs => exact ⟨h.1, h.2.1, TLeAll_iff_Forall₂.2 h.2.2⟩
      | _ => exact h

def residualFixE {v : ℕ} {Ys : List QO} (hWFE : WFE (.tree v Ys))
    {j : ℕ} {f : Val} {cs : List Val} (hz : Mem (.tree v Ys) (.fix j f cs))
    (rF : ResidualE (Ys.getD j .empty) f)
    (rC : ∀ i (hi : i < cs.length), ResidualE (.tree v Ys) cs[i]) :
    ResidualE (.tree v Ys) (.fix j f cs) := by
  have hz' := hz; rw [Mem] at hz'; rcases hz' with ⟨hj_len, _, hcs_len, _⟩
  let Zs : List QO := List.ofFn fun i : Fin cs.length => (rC i.val i.isLt).target
  let eC : ℕ → Val → Val := fun i u => if hi : i < cs.length then (rC i hi).map u else u
  let raw := fixRawYsE Ys j rF.target Zs
  let F := fixMapE Ys j f cs rF.map eC Zs
  have hZs_len : Zs.length = cs.length := by simp [Zs]
  have hZs_get : ∀ i (hi : i < Zs.length), Zs[i] = (rC i (by simpa [Zs] using hi)).target := by
    intro i hi; simp [Zs]
  have hWFT : ∀ Y ∈ Ys, WFE Y := by rw [WFE] at hWFE; exact hWFE.1
  have hWFE_Zs : ∀ Z ∈ Zs, WFE Z := fun Z hZ => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hZ
    rw [hZs_get i hi]; exact (rC i (by simpa [Zs] using hi)).wfe
  have hWFE_raw : ∀ Y ∈ raw, WFE Y := fun Y hY => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
    have hk_len : k < Ys.length := by simpa [raw, fixRawYsE_length] using hk
    by_cases hkj : k = j
    · subst hkj
      rw [← List.getD_eq_getElem _ .empty hk, fixRawYsE_getD_eq hj_len]
      exact rF.wfe
    · cases j with
      | zero =>
        rw [← List.getD_eq_getElem _ .empty hk, fixRawYsE_getD_other Ys 0 rF.target Zs hkj (fun _ h => by omega),
          List.getD_eq_getElem _ _ hk_len]
        exact hWFT _ (List.getElem_mem hk_len)
      | succ m =>
        by_cases hkm : k = m
        · subst k
          rw [← List.getD_eq_getElem _ .empty hk, fixRawYsE_getD_pred hj_len]
          have h1 : WFE (Ys.getD m .empty) := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact hWFT _ (List.getElem_mem (by omega))
          have h2 : WFE (Ys.getD (m + 1) .empty) := by
            rw [List.getD_eq_getElem _ _ hj_len]; exact hWFT _ (List.getElem_mem hj_len)
          exact WFE_smartSum h1 (WFE_smartProd h2 (WFE_sumL hWFE_Zs))
        · rw [← List.getD_eq_getElem _ .empty hk,
            fixRawYsE_getD_other Ys (m + 1) rF.target Zs hkj (fun _ h => by omega),
            List.getD_eq_getElem _ _ hk_len]
          exact hWFT _ (List.getElem_mem hk_len)
  have hle_v_indep : ∀ x y, le (.tree 0 Ys) x y ↔ le (.tree v Ys) x y := fun x y => by
    rw [le_tree_iff, le_tree_iff]
  have hmem_raw : ∀ u, Mem (.tree v Ys) u → ¬ le (.tree v Ys) (.fix j f cs) u → Mem (.tree v raw) (F u) := by
    intro u
    induction hn : sizeOf u using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      intro hu hnot
      cases u with
      | var b ds =>
        rw [Mem] at hu; rcases hu with ⟨hb_lt, hds⟩
        have hF : F (.var b ds) = .var b (ds.map F) := by unfold F; rw [fixMapE]
        rw [hF, Mem]
        refine ⟨hb_lt, fun c hc => ?_⟩
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
        have hnot_d : ¬ le (.tree v Ys) (.fix j f cs) d := fun hle =>
          hnot (le_tree_sub_var hd hle)
        exact ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
          d rfl (hds d hd) hnot_d
      | fix k g ds =>
        rw [Mem] at hu; rcases hu with ⟨hk_len, hg_mem, hds_len, hds⟩
        have hnot_d : ∀ d ∈ ds, ¬ le (.tree v Ys) (.fix j f cs) d := fun d hd hle =>
          hnot (le_tree_sub_fix hd hle)
        have hih_d : ∀ d ∈ ds, Mem (.tree v raw) (F d) := fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (hnot_d d hd)
        have hF := fixMapE_fix Ys j f cs rF.map eC Zs k g ds
        change F (.fix k g ds) = _ at hF
        rw [hF]
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]
          by_cases hfg : le (Ys.getD k .empty) f g
          · simp only [hfg, ↓reduceIte]
            cases k with
            | zero =>
              have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero hcs_len
              have hds0 : ds = [] := List.eq_nil_of_length_eq_zero hds_len
              exfalso; apply hnot
              rw [le_tree_iff, TLe]; right; refine ⟨rfl, hfg, ?_⟩
              rw [hcs0, hds0, TLeAll]; trivial
            | succ m =>
              have hex : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds.length),
                  ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds.getD i (.var 0 [])) := by
                by_contra hall; push Not at hall
                apply hnot; rw [le_tree_iff, TLe]; right
                refine ⟨rfl, hfg, TLeAll_iff_Forall₂.2 (forall₂_of_getElem (by omega) fun i h1 h2 => ?_)⟩
                have h := hall i h1 h2
                rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, hle_v_indep] at h
                exact le_tree_iff.1 h
              simp only [hex, ↓reduceDIte]
              set i := Classical.choose hex
              obtain ⟨hi_cs, hi_ds, hi_not⟩ := Classical.choose_spec hex
              change i < cs.length at hi_cs; change i < ds.length at hi_ds
              rw [List.getD_eq_getElem _ _ hi_cs, List.getD_eq_getElem _ _ hi_ds, hle_v_indep] at hi_not
              rw [Mem]
              refine ⟨by simp [raw, fixRawYsE_length]; omega, ?_,
                by change ((ds.eraseIdx i).map F).length = m
                   simp only [List.length_map, List.length_eraseIdx, hi_ds, ↓reduceIte]; omega, ?_⟩
              · rw [fixRawYsE_getD_pred hj_len]
                refine Mem_sInr (Mem_sPair hg_mem ?_)
                have hi_Zs : i < Zs.length := by simpa [Zs]
                refine Mem_sumLIn hi_Zs ?_
                rw [hZs_get i hi_Zs]
                dsimp only [eC]; rw [dite_eq_left hi_cs, List.getD_eq_getElem _ _ hi_ds]
                exact (rC i hi_cs).mem ds[i] (hds ds[i] (List.getElem_mem hi_ds)) hi_not
              · intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
                exact hih_d d (List.mem_of_mem_eraseIdx hd)
          · simp only [hfg, ↓reduceIte, Mem]
            refine ⟨by simpa [raw, fixRawYsE_length] using hk_len, ?_, by simp [hds_len], ?_⟩
            · rw [fixRawYsE_getD_eq hj_len]; exact rF.mem g hg_mem hfg
            · intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hih_d d hd
        · simp only [hkj, ↓reduceIte]
          cases j with
          | zero =>
            rw [Mem]
            refine ⟨by simpa [raw, fixRawYsE_length] using hk_len, ?_, by simp [hds_len], ?_⟩
            · rw [fixRawYsE_getD_other Ys 0 rF.target Zs hkj (fun _ h => by omega)]; exact hg_mem
            · intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hih_d d hd
          | succ m =>
            by_cases hkm : k = m
            · subst hkm; simp only [↓reduceIte, Mem]
              refine ⟨by simpa [raw, fixRawYsE_length] using hk_len, ?_, by simp [hds_len], ?_⟩
              · rw [fixRawYsE_getD_pred hj_len]; exact Mem_sInl hg_mem
              · intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hih_d d hd
            · simp only [hkm, ↓reduceIte, Mem]
              refine ⟨by simpa [raw, fixRawYsE_length] using hk_len, ?_, by simp [hds_len], ?_⟩
              · rw [fixRawYsE_getD_other Ys (m + 1) rF.target Zs hkj (fun _ h => by omega)]; exact hg_mem
              · intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hih_d d hd
      | _ => simp [Mem] at hu
  have hwt : ∀ u, Mem (.tree v Ys) u → ¬ le (.tree v Ys) (.fix j f cs) u → (F u).wt ≤ u.wt := by
    intro u
    induction hn : sizeOf u using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      intro hu hnot
      cases u with
      | var b ds =>
        rw [Mem] at hu; rcases hu with ⟨_, hds⟩
        have hF : F (.var b ds) = .var b (ds.map F) := by unfold F; rw [fixMapE]
        rw [hF, Val.wt, Val.wt]
        have := Val.wtL_map_le F fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (fun hle => hnot (le_tree_sub_var hd hle))
        omega
      | fix k g ds =>
        rw [Mem] at hu; rcases hu with ⟨_, hg_mem, hds_len, hds⟩
        have hih_d : ∀ d ∈ ds, (F d).wt ≤ d.wt := fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (fun hle => hnot (le_tree_sub_fix hd hle))
        have hF := fixMapE_fix Ys j f cs rF.map eC Zs k g ds
        change F (.fix k g ds) = _ at hF
        rw [hF]
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]
          by_cases hfg : le (Ys.getD k .empty) f g
          · simp only [hfg, ↓reduceIte]
            cases k with
            | zero => exact le_rfl
            | succ m =>
              by_cases hex : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds.length),
                  ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds.getD i (.var 0 []))
              · simp only [hex, ↓reduceDIte]
                set i := Classical.choose hex
                obtain ⟨hi_cs, hi_ds, hi_not⟩ := Classical.choose_spec hex
                change i < cs.length at hi_cs; change i < ds.length at hi_ds
                rw [List.getD_eq_getElem _ _ hi_cs, List.getD_eq_getElem _ _ hi_ds, hle_v_indep] at hi_not
                change ¬ le (.tree v Ys) cs[i] ds[i] at hi_not
                rw [Val.wt, Val.wt, wt_sInr, wt_sPair, wt_sumLIn]
                change 1 + (g.wt + (eC i (ds.getD i (.var 0 []))).wt) + Val.wtS ((ds.eraseIdx i).map F) ≤ 1 + g.wt + Val.wtS ds
                dsimp only [eC]; rw [dite_eq_left hi_cs, List.getD_eq_getElem _ _ hi_ds]
                have h1 := (rC i hi_cs).wt_le ds[i] (hds ds[i] (List.getElem_mem hi_ds)) hi_not
                have h2 := Val.wtS_map_le F (cs := ds.eraseIdx i) fun d hd => hih_d d (List.mem_of_mem_eraseIdx hd)
                have h3 := Val.wtS_eraseIdx hi_ds
                omega
              · simp only [hex, ↓reduceDIte]; exact le_rfl
          · simp only [hfg, ↓reduceIte, Val.wt]
            have h1 := rF.wt_le g hg_mem hfg
            have h2 := Val.wtS_map_le F hih_d
            dsimp only [F] at h2; omega
        · simp only [hkj, ↓reduceIte]
          cases j with
          | zero => rw [Val.wt, Val.wt]; have h2 := Val.wtS_map_le F hih_d; dsimp only [F] at h2; omega
          | succ m =>
            by_cases hkm : k = m
            · simp only [hkm, ↓reduceIte, Val.wt, wt_sInl]; have h2 := Val.wtS_map_le F hih_d; dsimp only [F] at h2; omega
            · simp only [hkm, ↓reduceIte, Val.wt]; have h2 := Val.wtS_map_le F hih_d; dsimp only [F] at h2; omega
      | _ => simp [Mem] at hu
  have hreflect_raw : ∀ u t, Mem (.tree v Ys) u → ¬ le (.tree v Ys) (.fix j f cs) u →
      Mem (.tree v Ys) t → ¬ le (.tree v Ys) (.fix j f cs) t →
      le (.tree v raw) (F u) (F t) → le (.tree v Ys) u t := by
    intro u t
    induction hn : sizeOf u + sizeOf t using Nat.strong_induction_on generalizing u t with
    | ind n ih =>
      intro hu hnu ht hnt hle
      have hsub_t : ∀ d ∈ (match t with | .var _ ds => ds | .fix _ _ ds => ds | _ => []),
          le (.tree v raw) (F u) (F d) → le (.tree v Ys) u t := by
        intro d hd hsub
        cases t with
        | var b ds =>
          dsimp only at hd; rw [Mem] at ht
          have hnd : ¬ le (.tree v Ys) (.fix j f cs) d := fun h => hnt (le_tree_sub_var hd h)
          have hlt := ih (sizeOf u + sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
            u d rfl hu hnu (ht.2 d hd) hnd hsub
          exact le_tree_sub_var hd hlt
        | fix k g ds =>
          dsimp only at hd; rw [Mem] at ht
          have hnd : ¬ le (.tree v Ys) (.fix j f cs) d := fun h => hnt (le_tree_sub_fix hd h)
          have hlt := ih (sizeOf u + sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            u d rfl hu hnu (ht.2.2.2 d hd) hnd hsub
          exact le_tree_sub_fix hd hlt
        | _ => simp [Mem] at ht
      cases t with
      | var b ds =>
        have hFt : F (.var b ds) = .var b (ds.map F) := by unfold F; rw [fixMapE]
        rw [hFt, le_tree_var_iff] at hle
        rcases hle with ⟨c, hc, hsub⟩ | hroot
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
          exact hsub_t d hd hsub
        · cases u with
          | var a cs' =>
            have hFu : F (.var a cs') = .var a (cs'.map F) := by unfold F; rw [fixMapE]
            rw [hFu] at hroot; rcases hroot with ⟨rfl, hhig⟩
            rw [Mem] at hu ht
            rw [le_tree_var_iff]; right; refine ⟨rfl, ?_⟩
            exact Hig.map_reflect
              (P₁ := fun x => x ∈ cs' ∧ Mem (.tree v Ys) x ∧ ¬ le (.tree v Ys) (.fix j f cs) x)
              (P₂ := fun y => y ∈ ds ∧ Mem (.tree v Ys) y ∧ ¬ le (.tree v Ys) (.fix j f cs) y) F
              (fun x y hx hy hxy => ih (sizeOf x + sizeOf y)
                (by have h1 := List.sizeOf_lt_of_mem hx.1; have h2 := List.sizeOf_lt_of_mem hy.1
                    simp only [Val.var.sizeOf_spec] at hn; omega)
                x y rfl hx.2.1 hx.2.2 hy.2.1 hy.2.2 hxy)
              (fun x hx => ⟨hx, hu.2 x hx, fun h => hnu (le_tree_sub_var hx h)⟩)
              (fun y hy => ⟨hy, ht.2 y hy, fun h => hnt (le_tree_sub_var hy h)⟩)
              hhig
          | fix k₁ g₁ ds₁ =>
            exfalso; have hFu := fixMapE_fix Ys j f cs rF.map eC Zs k₁ g₁ ds₁
            change F (.fix k₁ g₁ ds₁) = _ at hFu
            rw [hFu] at hroot
            cases j with
            | zero => simp only at hroot; split_ifs at hroot <;> exact hroot.elim
            | succ m =>
              simp only at hroot
              by_cases h1 : k₁ = m + 1
              · simp only [h1, ↓reduceIte] at hroot
                by_cases h2 : le (Ys.getD (m + 1) .empty) f g₁
                · simp only [h2, ↓reduceIte] at hroot
                  by_cases h3 : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds₁.length),
                      ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds₁.getD i (.var 0 []))
                  · simp only [h3, ↓reduceDIte] at hroot
                  · simp only [h3, ↓reduceDIte] at hroot
                · simp only [h2, ↓reduceIte] at hroot
              · simp only [h1, ↓reduceIte] at hroot
                by_cases h2 : k₁ = m
                · simp only [h2, ↓reduceIte] at hroot
                · simp only [h2, ↓reduceIte] at hroot
          | _ => simp [Mem] at hu
      | fix k₂ g₂ ds₂ =>
        rw [Mem] at ht; rcases ht with ⟨hk₂_len, hg₂_mem, hds₂_len, hds₂⟩
        have hFt := fixMapE_fix Ys j f cs rF.map eC Zs k₂ g₂ ds₂
        change F (.fix k₂ g₂ ds₂) = _ at hFt
        cases u with
        | var a cs' =>
          have hFu : F (.var a cs') = .var a (cs'.map F) := by unfold F; rw [fixMapE]
          rw [hFu, hFt] at hle
          have hchild_mem : ∃ d ∈ ds₂, le (.tree v raw) (F (.var a cs')) (F d) := by
            rw [hFu]
            by_cases hkj₂ : k₂ = j
            · subst hkj₂; simp only [↓reduceIte] at hle
              by_cases hfg₂ : le (Ys.getD k₂ .empty) f g₂
              · simp only [hfg₂, ↓reduceIte] at hle
                cases k₂ with
                | zero =>
                  have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero hcs_len
                  have hds0 : ds₂ = [] := List.eq_nil_of_length_eq_zero hds₂_len
                  exfalso; apply hnt; rw [le_tree_fix_iff]; right
                  exact ⟨rfl, hfg₂, by rw [hcs0, hds0]; exact .nil⟩
                | succ m =>
                  have hex₂ : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds₂.length),
                      ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds₂.getD i (.var 0 [])) := by
                    by_contra hall; push Not at hall; apply hnt; rw [le_tree_fix_iff]; right
                    refine ⟨rfl, hfg₂, forall₂_of_getElem (by omega) fun i h1 h2 => ?_⟩
                    have h := hall i h1 h2
                    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, hle_v_indep] at h
                  simp only [hex₂, ↓reduceDIte, le_tree_fix_iff, or_false] at hle
                  obtain ⟨c, hc, hsub⟩ := hle
                  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
                  exact ⟨d, List.mem_of_mem_eraseIdx hd, hsub⟩
              · simp only [hfg₂, ↓reduceIte, le_tree_fix_iff, or_false] at hle
                obtain ⟨c, hc, hsub⟩ := hle; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
                exact ⟨d, hd, hsub⟩
            · simp only [hkj₂, ↓reduceIte] at hle
              cases j with
              | zero =>
                simp only [le_tree_fix_iff, or_false] at hle
                obtain ⟨c, hc, hsub⟩ := hle; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
                exact ⟨d, hd, hsub⟩
              | succ m =>
                by_cases hkm₂ : k₂ = m
                · simp only [hkm₂, ↓reduceIte, le_tree_fix_iff, or_false] at hle
                  obtain ⟨c, hc, hsub⟩ := hle; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
                  exact ⟨d, hd, hsub⟩
                · simp only [hkm₂, ↓reduceIte, le_tree_fix_iff, or_false] at hle
                  obtain ⟨c, hc, hsub⟩ := hle; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
                  exact ⟨d, hd, hsub⟩
          obtain ⟨d, hd, hsub⟩ := hchild_mem
          exact hsub_t d hd hsub
        | fix k₁ g₁ ds₁ =>
          rw [Mem] at hu; rcases hu with ⟨hk₁_len, hg₁_mem, hds₁_len, hds₁⟩
          have hFu := fixMapE_fix Ys j f cs rF.map eC Zs k₁ g₁ ds₁
          change F (.fix k₁ g₁ ds₁) = _ at hFu
          have hih_pair : ∀ x ∈ ds₁, ∀ y ∈ ds₂, le (.tree v raw) (F x) (F y) → le (.tree v Ys) x y :=
            fun x hx y hy hxy => ih (sizeOf x + sizeOf y)
              (by have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
                  simp only [Val.fix.sizeOf_spec] at hn; omega)
              x y rfl (hds₁ x hx) (fun h => hnu (le_tree_sub_fix hx h))
              (hds₂ y hy) (fun h => hnt (le_tree_sub_fix hy h)) hxy
          have hroot_all : ∀ (hkl : k₁ = k₂), le (Ys.getD k₂ .empty) g₁ g₂ →
              List.Forall₂ (le (.tree v raw)) (ds₁.map F) (ds₂.map F) →
              le (.tree v Ys) (.fix k₁ g₁ ds₁) (.fix k₂ g₂ ds₂) := by
            intro hkl hgg hall
            rw [le_tree_fix_iff]; right
            refine ⟨hkl, hgg, ?_⟩
            exact forall₂_map_reflect (P₁ := (· ∈ ds₁)) (P₂ := (· ∈ ds₂)) F
              (fun x y hx hy hxy => hih_pair x hx y hy hxy)
              (fun _ h => h) (fun _ h => h) hall
          by_cases hkj₂ : k₂ = j
          · subst hkj₂; simp only [↓reduceIte] at hFt
            by_cases hfg₂ : le (Ys.getD k₂ .empty) f g₂
            · simp only [hfg₂, ↓reduceIte] at hFt
              cases k₂ with
              | zero =>
                have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero hcs_len
                have hds0 : ds₂ = [] := List.eq_nil_of_length_eq_zero hds₂_len
                exfalso; apply hnt; rw [le_tree_fix_iff]; right
                exact ⟨rfl, hfg₂, by rw [hcs0, hds0]; exact .nil⟩
              | succ m =>
                have hex₂ : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds₂.length),
                    ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds₂.getD i (.var 0 [])) := by
                  by_contra hall; push Not at hall; apply hnt; rw [le_tree_fix_iff]; right
                  refine ⟨rfl, hfg₂, forall₂_of_getElem (by omega) fun i h1 h2 => ?_⟩
                  have h := hall i h1 h2
                  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, hle_v_indep] at h
                simp only [hex₂, ↓reduceDIte] at hFt
                set i₂ := Classical.choose hex₂
                obtain ⟨hi₂_cs, hi₂_ds, hi₂_not⟩ := Classical.choose_spec hex₂
                change i₂ < cs.length at hi₂_cs; change i₂ < ds₂.length at hi₂_ds
                rw [List.getD_eq_getElem _ _ hi₂_cs, List.getD_eq_getElem _ _ hi₂_ds, hle_v_indep] at hi₂_not
                change ¬ le (.tree v Ys) cs[i₂] ds₂[i₂] at hi₂_not
                rw [hFt, le_tree_fix_iff] at hle
                rcases hle with ⟨c, hc, hsub⟩ | hroot
                · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
                  exact hsub_t d (List.mem_of_mem_eraseIdx hd) hsub
                · rw [hFu] at hroot
                  by_cases hkj₁ : k₁ = m + 1
                  · subst hkj₁; simp only [↓reduceIte] at hroot
                    by_cases hfg₁ : le (Ys.getD (m + 1) .empty) f g₁
                    · simp only [hfg₁, ↓reduceIte] at hroot
                      have hex₁ : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds₁.length),
                          ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds₁.getD i (.var 0 [])) := by
                        by_contra hall; push Not at hall; apply hnu; rw [le_tree_fix_iff]; right
                        refine ⟨rfl, hfg₁, forall₂_of_getElem (by omega) fun i h1 h2 => ?_⟩
                        have h := hall i h1 h2
                        rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, hle_v_indep] at h
                      simp only [hex₁, ↓reduceDIte] at hroot
                      set i₁ := Classical.choose hex₁
                      obtain ⟨hi₁_cs, hi₁_ds, hi₁_not⟩ := Classical.choose_spec hex₁
                      change i₁ < cs.length at hi₁_cs; change i₁ < ds₁.length at hi₁_ds
                      rw [List.getD_eq_getElem _ _ hi₁_cs, List.getD_eq_getElem _ _ hi₁_ds, hle_v_indep] at hi₁_not
                      change ¬ le (.tree v Ys) cs[i₁] ds₁[i₁] at hi₁_not
                      rcases hroot with ⟨_, hlbl, hall⟩
                      rw [fixRawYsE_getD_pred hj_len] at hlbl
                      have hi₁_Zs : i₁ < Zs.length := by simpa [Zs]
                      have hi₂_Zs : i₂ < Zs.length := by simpa [Zs]
                      have hm1_sum : Mem (sumL Zs) (sumLIn i₁ Zs (eC i₁ (ds₁.getD i₁ (.var 0 [])))) := by
                        refine Mem_sumLIn hi₁_Zs ?_
                        rw [hZs_get i₁ hi₁_Zs]; dsimp only [eC]; rw [dite_eq_left hi₁_cs, List.getD_eq_getElem _ _ hi₁_ds]
                        exact (rC i₁ hi₁_cs).mem ds₁[i₁] (hds₁ _ (List.getElem_mem hi₁_ds)) hi₁_not
                      have hm2_sum : Mem (sumL Zs) (sumLIn i₂ Zs (eC i₂ (ds₂.getD i₂ (.var 0 [])))) := by
                        refine Mem_sumLIn hi₂_Zs ?_
                        rw [hZs_get i₂ hi₂_Zs]; dsimp only [eC]; rw [dite_eq_left hi₂_cs, List.getD_eq_getElem _ _ hi₂_ds]
                        exact (rC i₂ hi₂_cs).mem ds₂[i₂] (hds₂ _ (List.getElem_mem hi₂_ds)) hi₂_not
                      have hpair := le_sPair_reflect hg₁_mem hm1_sum hg₂_mem hm2_sum
                        ((le_sInr_iff (Mem_sPair hg₁_mem hm1_sum)).1 hlbl)
                      obtain ⟨hi_eq, hz_le⟩ := le_sumLIn hi₁_Zs hi₂_Zs
                        (by rw [hZs_get i₁ hi₁_Zs]; dsimp only [eC]; rw [dite_eq_left hi₁_cs, List.getD_eq_getElem _ _ hi₁_ds]
                            exact (rC i₁ hi₁_cs).mem ds₁[i₁] (hds₁ _ (List.getElem_mem hi₁_ds)) hi₁_not)
                        (by rw [hZs_get i₂ hi₂_Zs]; dsimp only [eC]; rw [dite_eq_left hi₂_cs, List.getD_eq_getElem _ _ hi₂_ds]
                            exact (rC i₂ hi₂_cs).mem ds₂[i₂] (hds₂ _ (List.getElem_mem hi₂_ds)) hi₂_not)
                        hpair.2
                      have h12 : i₁ = i₂ := hi_eq
                      rw [hZs_get i₁ hi₁_Zs] at hz_le
                      dsimp only [eC] at hz_le
                      have hi₁_ds2 : i₁ < ds₂.length := h12 ▸ hi₂_ds
                      rw [dite_eq_left hi₁_cs, List.getD_eq_getElem _ _ hi₁_ds,
                        ← h12, dite_eq_left hi₁_cs, List.getD_eq_getElem _ _ hi₁_ds2] at hz_le
                      have hi₁_not2 : ¬ le (.tree v Ys) cs[i₁] ds₂[i₁] := by
                        simpa [h12] using hi₂_not
                      have hdi_le : le (.tree v Ys) ds₁[i₁] ds₂[i₁] :=
                        (rC i₁ hi₁_cs).reflect ds₁[i₁] ds₂[i₁]
                          (hds₁ _ (List.getElem_mem hi₁_ds)) hi₁_not
                          (hds₂ _ (List.getElem_mem hi₁_ds2)) hi₁_not2 hz_le
                      have her_le : List.Forall₂ (le (.tree v Ys))
                          (ds₁.eraseIdx i₁) (ds₂.eraseIdx i₁) :=
                        forall₂_map_reflect (P₁ := (· ∈ ds₁)) (P₂ := (· ∈ ds₂)) F
                          (fun x y hx hy hxy => hih_pair x hx y hy hxy)
                          (fun d hd => List.mem_of_mem_eraseIdx hd)
                          (fun d hd => List.mem_of_mem_eraseIdx hd) (by simpa [h12] using hall)
                      rw [le_tree_fix_iff]; right
                      exact ⟨rfl, hpair.1, forall₂_of_eraseIdx hi₁_ds hi₁_ds2 hdi_le her_le⟩
                    · simp only [hfg₁, ↓reduceIte] at hroot; rcases hroot with ⟨hEq, _, _⟩; omega
                  · simp only [hkj₁, ↓reduceIte] at hroot
                    by_cases hkm₁ : k₁ = m
                    · simp only [hkm₁, ↓reduceIte] at hroot
                      rcases hroot with ⟨_, hlbl, _⟩
                      rw [fixRawYsE_getD_pred hj_len] at hlbl
                      have hi₂_Zs : i₂ < Zs.length := by simpa [Zs]
                      have hm2_sum : Mem (sumL Zs) (sumLIn i₂ Zs (eC i₂ (ds₂.getD i₂ (.var 0 [])))) := by
                        refine Mem_sumLIn hi₂_Zs ?_
                        rw [hZs_get i₂ hi₂_Zs]; dsimp only [eC]; rw [dite_eq_left hi₂_cs, List.getD_eq_getElem _ _ hi₂_ds]
                        exact (rC i₂ hi₂_cs).mem ds₂[i₂] (hds₂ _ (List.getElem_mem hi₂_ds)) hi₂_not
                      exact absurd hlbl (not_le_sInl_sInr (hkm₁ ▸ hg₁_mem) (Mem_sPair hg₂_mem hm2_sum))
                    · simp only [hkm₁, ↓reduceIte] at hroot; rcases hroot with ⟨hEq, _, _⟩; exact hEq.elim
            · simp only [hfg₂, ↓reduceIte] at hFt
              rw [hFt, le_tree_fix_iff] at hle
              rcases hle with ⟨c, hc, hsub⟩ | hroot
              · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hsub_t d hd hsub
              · rw [hFu] at hroot
                by_cases hkj₁ : k₁ = k₂
                · subst hkj₁; simp only [↓reduceIte] at hroot
                  by_cases hfg₁ : le (Ys.getD k₁ .empty) f g₁
                  · simp only [hfg₁, ↓reduceIte] at hroot
                    cases k₁ with
                    | zero =>
                      have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero hcs_len
                      have hds0 : ds₁ = [] := List.eq_nil_of_length_eq_zero hds₁_len
                      exfalso; apply hnu; rw [le_tree_fix_iff]; right
                      exact ⟨rfl, hfg₁, by rw [hcs0, hds0]; exact .nil⟩
                    | succ m =>
                      have hex₁ : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds₁.length),
                          ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds₁.getD i (.var 0 [])) := by
                        by_contra hall; push Not at hall; apply hnu; rw [le_tree_fix_iff]; right
                        refine ⟨rfl, hfg₁, forall₂_of_getElem (by omega) fun i h1 h2 => ?_⟩
                        have h := hall i h1 h2
                        rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, hle_v_indep] at h
                      simp only [hex₁, ↓reduceDIte] at hroot; rcases hroot with ⟨hEq, _, _⟩; omega
                  · simp only [hfg₁, ↓reduceIte] at hroot
                    rcases hroot with ⟨_, hlbl, hall⟩
                    rw [fixRawYsE_getD_eq hj_len] at hlbl
                    exact hroot_all rfl (rF.reflect g₁ g₂ hg₁_mem hfg₁ hg₂_mem hfg₂ hlbl) hall
                · simp only [hkj₁, ↓reduceIte] at hroot
                  cases k₂ with
                  | zero => rcases hroot with ⟨hEq, _, _⟩; omega
                  | succ m =>
                    by_cases hkm₁ : k₁ = m
                    · simp only [hkm₁, ↓reduceIte] at hroot; rcases hroot with ⟨hEq, _, _⟩; omega
                    · simp only [hkm₁, ↓reduceIte] at hroot; rcases hroot with ⟨hEq, _, _⟩; omega
          · simp only [hkj₂, ↓reduceIte] at hFt
            cases j with
            | zero =>
              rw [hFt, le_tree_fix_iff] at hle
              rcases hle with ⟨c, hc, hsub⟩ | hroot
              · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hsub_t d hd hsub
              · rw [hFu] at hroot
                by_cases hkj₁ : k₁ = 0
                · subst hkj₁; simp only [↓reduceIte] at hroot
                  by_cases hfg₁ : le (Ys.getD 0 .empty) f g₁
                  · simp only [hfg₁, ↓reduceIte] at hroot; omega
                  · simp only [hfg₁, ↓reduceIte] at hroot; omega
                · simp only [hkj₁, ↓reduceIte] at hroot
                  rcases hroot with ⟨rfl, hlbl, hall⟩
                  rw [fixRawYsE_getD_other Ys 0 rF.target Zs hkj₂ (fun _ h => by omega)] at hlbl
                  exact hroot_all rfl hlbl hall
            | succ m =>
              by_cases hkm₂ : k₂ = m
              · simp only [hkm₂, ↓reduceIte] at hFt
                rw [hkm₂, hFt, le_tree_fix_iff] at hle
                rcases hle with ⟨c, hc, hsub⟩ | hroot
                · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hsub_t d hd hsub
                · rw [hFu] at hroot
                  by_cases hkj₁ : k₁ = m + 1
                  · simp only [hkj₁, ↓reduceIte] at hroot
                    by_cases hfg₁ : le (Ys.getD (m + 1) .empty) f g₁
                    · simp only [hfg₁, ↓reduceIte] at hroot
                      have hex₁ : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds₁.length),
                          ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds₁.getD i (.var 0 [])) := by
                        by_contra hall; push Not at hall; apply hnu; rw [le_tree_fix_iff]; right
                        refine ⟨hkj₁.symm, hkj₁.symm ▸ hfg₁, forall₂_of_getElem (by omega) fun i h1 h2 => ?_⟩
                        have h := hall i h1 h2
                        rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, hle_v_indep] at h
                      simp only [hex₁, ↓reduceDIte] at hroot
                      set i₁ := Classical.choose hex₁
                      obtain ⟨hi₁_cs, hi₁_ds, hi₁_not⟩ := Classical.choose_spec hex₁
                      change i₁ < cs.length at hi₁_cs; change i₁ < ds₁.length at hi₁_ds
                      rw [List.getD_eq_getElem _ _ hi₁_cs, List.getD_eq_getElem _ _ hi₁_ds, hle_v_indep] at hi₁_not
                      change ¬ le (.tree v Ys) cs[i₁] ds₁[i₁] at hi₁_not
                      rcases hroot with ⟨_, hlbl, _⟩
                      rw [fixRawYsE_getD_pred hj_len] at hlbl
                      have hi₁_Zs : i₁ < Zs.length := by simpa [Zs]
                      have hm1_sum : Mem (sumL Zs) (sumLIn i₁ Zs (eC i₁ (ds₁.getD i₁ (.var 0 [])))) := by
                        refine Mem_sumLIn hi₁_Zs ?_
                        rw [hZs_get i₁ hi₁_Zs]; dsimp only [eC]; rw [dite_eq_left hi₁_cs, List.getD_eq_getElem _ _ hi₁_ds]
                        exact (rC i₁ hi₁_cs).mem ds₁[i₁] (hds₁ _ (List.getElem_mem hi₁_ds)) hi₁_not
                      exact absurd hlbl (not_le_sInr_sInl (Mem_sPair (hkj₁ ▸ hg₁_mem) hm1_sum) (hkm₂ ▸ hg₂_mem))
                    · simp only [hfg₁, ↓reduceIte] at hroot; rcases hroot with ⟨hEq, _, _⟩; omega
                  · simp only [hkj₁, ↓reduceIte] at hroot
                    by_cases hkm₁ : k₁ = m
                    · simp only [hkm₁, ↓reduceIte] at hroot
                      rcases hroot with ⟨_, hlbl, hall⟩
                      rw [fixRawYsE_getD_pred hj_len] at hlbl
                      have hlbl' := (le_sInl_iff (hkm₁ ▸ hg₁_mem)).1 hlbl
                      exact hroot_all (hkm₁.trans hkm₂.symm) (hkm₂.symm ▸ hlbl') hall
                    · simp only [hkm₁, ↓reduceIte] at hroot; rcases hroot with ⟨hEq, _, _⟩; exact hEq.elim
              · simp only [hkm₂, ↓reduceIte] at hFt
                rw [hFt, le_tree_fix_iff] at hle
                rcases hle with ⟨c, hc, hsub⟩ | hroot
                · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hsub_t d hd hsub
                · rw [hFu] at hroot
                  by_cases hkj₁ : k₁ = m + 1
                  · subst hkj₁; simp only [↓reduceIte] at hroot
                    by_cases hfg₁ : le (Ys.getD (m + 1) .empty) f g₁
                    · simp only [hfg₁, ↓reduceIte] at hroot
                      have hex₁ : ∃ i, ∃ (_ : i < cs.length), ∃ (_ : i < ds₁.length),
                          ¬ le (.tree 0 Ys) (cs.getD i (.var 0 [])) (ds₁.getD i (.var 0 [])) := by
                        by_contra hall; push Not at hall; apply hnu; rw [le_tree_fix_iff]; right
                        refine ⟨rfl, hfg₁, forall₂_of_getElem (by omega) fun i h1 h2 => ?_⟩
                        have h := hall i h1 h2
                        rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, hle_v_indep] at h
                      simp only [hex₁, ↓reduceDIte] at hroot; omega
                    · simp only [hfg₁, ↓reduceIte] at hroot; omega
                  · simp only [hkj₁, ↓reduceIte] at hroot
                    by_cases hkm₁ : k₁ = m
                    · subst hkm₁; simp only [↓reduceIte] at hroot; omega
                    · simp only [hkm₁, ↓reduceIte] at hroot
                      rcases hroot with ⟨rfl, hlbl, hall⟩
                      rw [fixRawYsE_getD_other Ys (m + 1) rF.target Zs hkj₂ (fun _ h => by omega)] at hlbl
                      exact hroot_all rfl hlbl hall
        | _ => simp [Mem] at hu
      | _ => simp [Mem] at ht
  have hord_lt : ordE (trimTree v raw) < ordE (.tree v Ys) := by
    rw [ordE_trimTree, ordE]
    have hbig : ∀ a ∈ Ys.map ordE, a < big := fun a ha => by
      obtain ⟨Y, _, rfl⟩ := List.mem_map.1 ha; exact ordE_lt_big Y
    have heps := oT_eps v hbig
    have hsplit : Ys = Ys.take j ++ Ys[j] :: Ys.drop (j + 1) := by
      have := List.take_append_drop j Ys
      rw [List.drop_eq_getElem_cons hj_len] at this; exact this.symm
    have hraw_split : raw = raw.take j ++ rF.target :: Ys.drop (j + 1) := by
      refine List.ext_getElem (by simp [raw, fixRawYsE_length]; omega) fun k h1 h2 => ?_
      have hk_len : k < Ys.length := by simpa [raw, fixRawYsE_length] using h1
      by_cases hlt : k < j
      · rw [List.getElem_append_left (by simp [raw, fixRawYsE_length]; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp [raw, fixRawYsE_length]; omega)]
        have hlen_t : (raw.take j).length = j := by simp [raw, fixRawYsE_length]; omega
        simp only [hlen_t]
        by_cases heq : k = j
        · subst heq; simp only [Nat.sub_self, List.getElem_cons_zero]
          rw [← List.getD_eq_getElem _ .empty h1, fixRawYsE_getD_eq hj_len]
        · have hsub_ne : k - j ≠ 0 := by omega
          rw [List.getElem_cons, dif_neg hsub_ne, List.getElem_drop]
          rw [← List.getD_eq_getElem _ .empty h1,
            fixRawYsE_getD_other Ys j rF.target Zs heq (fun m hm => by omega),
            List.getD_eq_getElem _ _ hk_len]
          congr 1; omega
    have hA_len : ((raw.take j).map ordE).length = ((Ys.take j).map ordE).length := by
      simp [raw, fixRawYsE_length]
    have hlt_a : ordE rF.target < ordE Ys[j] :=
      rF.ord_lt.trans_eq (congrArg ordE (List.getD_eq_getElem Ys .empty hj_len))
    have htake_lt : ∀ a ∈ (raw.take j).map ordE ++ [ordE rF.target], a < oT v (Ys.map ordE) := by
      intro a ha
      rcases List.mem_append.1 ha with h1 | h1
      · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 h1
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
        have hkj : k < j := by simp [raw, fixRawYsE_length] at hk; omega
        have hk_raw : k < raw.length := by simp [raw, fixRawYsE_length]; omega
        rw [List.getElem_take, ← List.getD_eq_getElem _ .empty hk_raw]
        cases j with
        | zero => omega
        | succ m =>
          by_cases hkm : k = m
          · subst k; rw [fixRawYsE_getD_pred hj_len, ordE_smartSum, ordE_smartProd]
            have h1 : ordE (Ys.getD m .empty) < oT v (Ys.map ordE) := by
              rw [List.getD_eq_getElem _ _ (by omega)]
              exact lt_oT hbig (List.mem_map.2 ⟨Ys[m], List.getElem_mem (by omega), rfl⟩)
            have h2 : ordE (Ys.getD (m + 1) .empty) < oT v (Ys.map ordE) := by
              rw [List.getD_eq_getElem _ _ hj_len]
              exact lt_oT hbig (List.mem_map.2 ⟨Ys[m + 1], List.getElem_mem hj_len, rfl⟩)
            have h3 : ordE (sumL Zs) < oT v (Ys.map ordE) :=
              ordE_sumL_lt heps fun Z hZ => by
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hZ
                rw [hZs_get i hi]; simpa [ordE] using (rC i (by simpa [Zs] using hi)).ord_lt
            exact nadd_lt_eps heps h1 (nmul_lt_fix heps h2 h3)
          · rw [fixRawYsE_getD_other Ys (m + 1) rF.target Zs (by omega) (fun _ h => by omega),
              List.getD_eq_getElem _ _ (by omega)]
            exact lt_oT hbig (List.mem_map.2 ⟨Ys[k], List.getElem_mem (by omega), rfl⟩)
      · simp only [List.mem_singleton] at h1; subst h1
        exact hlt_a.trans (lt_oT hbig (List.mem_map.2 ⟨Ys[j], List.getElem_mem hj_len, rfl⟩))
    have hm1 : raw.map ordE = (raw.take j).map ordE ++ ordE rF.target :: (Ys.drop (j + 1)).map ordE := by
      conv_lhs => rw [hraw_split]
      rw [List.map_append, List.map_cons]
    have hm2 : Ys.map ordE = (Ys.take j).map ordE ++ ordE Ys[j] :: (Ys.drop (j + 1)).map ordE := by
      conv_lhs => rw [hsplit]
      rw [List.map_append, List.map_cons]
    rw [hm1, hm2]
    refine oT_lt_mid v hA_len (by rwa [← hm2]) hlt_a fun a ha => ?_
    rw [← hm2]
    rcases List.mem_append.1 ha with h1 | h1
    · exact htake_lt a (List.mem_append_left _ h1)
    · rcases List.mem_cons.1 h1 with rfl | h2
      · exact htake_lt _ (List.mem_append_right _ (by simp))
      · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 h2
        exact lt_oT hbig (List.mem_map.2 ⟨Y, List.mem_of_mem_drop hY, rfl⟩)
  exact {
    target := trimTree v raw
    wfe := WFE_trimTree hWFE_raw
    ord_lt := hord_lt
    map := F
    mem := fun u hu hnot => (Mem_trimTree_iff (F u)).2 (hmem_raw u hu hnot)
    wt_le := hwt
    reflect := fun u t hu hnu ht hnt hle =>
      hreflect_raw u t hu hnu ht hnt (le_trimTree_iff.1 hle)
  }

/-! ### 4.4 Variadic tree residual (reusing `splitGreedy`, `varRawYs`, `varMap` from `NQO.lean`) -/

private theorem splitGreedy_mem' (r : Val → Val → Prop) (eZ : ℕ → Val → Val) :
    ∀ (i : ℕ) (zs cs : List Val), ∀ p ∈ (splitGreedy r eZ i zs cs).2.2, p ∈ cs
  | _, [], _, _, hp => by simp [splitGreedy] at hp
  | i, z₀ :: rest, cs, p, hp => by
    unfold splitGreedy at hp; dsimp only at hp
    cases hs : splitFirst (r z₀) cs with
    | inl _ => simp [hs] at hp
    | inr q =>
      rcases q with ⟨⟨u, b, tail⟩, heq, _, _⟩
      simp only [hs, List.mem_cons] at hp; rw [heq]
      rcases hp with rfl | hp'
      · simp
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (splitGreedy_mem' r eZ (i + 1) rest tail p hp'))

private theorem splitGreedy_specE {v : ℕ} {Ys : List QO} (Z : ℕ → QO) (eZ : ℕ → Val → Val) :
    ∀ (i : ℕ) (zs : List Val)
      (rZ : ∀ k (hk : k < zs.length), ResidualE (.tree v Ys) zs[k]),
      (∀ k (hk : k < zs.length), (rZ k hk).target = Z (i + k)) →
      (∀ k (hk : k < zs.length), eZ (i + k) = (rZ k hk).map) →
      ∀ (cs : List Val), (∀ c ∈ cs, Mem (.tree v Ys) c) →
      ¬ Hig (le (.tree v Ys)) zs cs →
      let res := splitGreedy (le (.tree v Ys)) eZ i zs cs
      res.1 < zs.length ∧
      res.2.2.length = res.1 ∧
      Mem (wordsFrom Z i res.1) res.2.1 ∧
      res.2.1.wt + Val.wtS res.2.2 ≤ 1 + Val.wtL cs
  | _, [], _, _, _, cs, _, hnot => absurd (Hig.nil_left cs) hnot
  | i, z₀ :: rest, rZ, hZ, heZ, cs, hmem, hnot => by
    unfold splitGreedy; dsimp only
    have hZ0 : (rZ 0 (Nat.succ_pos _)).target = Z i := by simpa using hZ 0 (Nat.succ_pos _)
    have heZ0 : eZ i = (rZ 0 (Nat.succ_pos _)).map := by simpa using heZ 0 (Nat.succ_pos _)
    cases hs : splitFirst (le (.tree v Ys) z₀) cs with
    | inl hall =>
      refine ⟨Nat.succ_pos _, rfl, ?_, ?_⟩
      · rw [wordsFrom, Mem, ← hZ0, heZ0]
        intro y hy; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        exact (rZ 0 (Nat.succ_pos _)).mem c (hmem c hc) (hall c hc)
      · rw [Val.wt, Val.wtS, heZ0]
        have := Val.wtL_map_le (rZ 0 (Nat.succ_pos _)).map
          fun c hc => (rZ 0 (Nat.succ_pos _)).wt_le c (hmem c hc) (hall c hc)
        omega
    | inr q =>
      rcases q with ⟨⟨u, b, tail⟩, heq, hu, hb⟩
      dsimp only at heq hu hb
      have htail_not : ¬ Hig (le (.tree v Ys)) rest tail := fun ht =>
        hnot (Hig.cons_left_iff.2 ⟨u, b, tail, heq, hb, ht⟩)
      have htail_mem : ∀ c ∈ tail, Mem (.tree v Ys) c := fun c hc =>
        hmem c (heq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hc))
      have hu_mem : ∀ c ∈ u, Mem (.tree v Ys) c := fun c hc =>
        hmem c (heq ▸ List.mem_append_left _ hc)
      have ih := splitGreedy_specE Z eZ (i + 1) rest
        (fun k hk => rZ (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk => by have := hZ (k + 1) (Nat.succ_lt_succ hk); rwa [show i + (k + 1) = (i + 1) + k by omega] at this)
        (fun k hk => by have := heZ (k + 1) (Nat.succ_lt_succ hk); rwa [show i + (k + 1) = (i + 1) + k by omega] at this)
        tail htail_mem htail_not
      rcases ih with ⟨hk_lt, hplen, hlbl_mem, hwt_tail⟩
      refine ⟨Nat.succ_lt_succ hk_lt, by simp [hplen], ?_, ?_⟩
      · rw [wordsFrom, Mem]; refine ⟨?_, hlbl_mem⟩
        rw [Mem, ← hZ0, heZ0]; intro y hy; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        exact (rZ 0 (Nat.succ_pos _)).mem c (hu_mem c hc) (hu c hc)
      · rw [Val.wt, Val.wt, Val.wtS, heZ0, heq, Val.wtL_append, Val.wtL]
        have := Val.wtL_map_le (rZ 0 (Nat.succ_pos _)).map
          fun c hc => (rZ 0 (Nat.succ_pos _)).wt_le c (hu_mem c hc) (hu c hc)
        omega

private theorem splitGreedy_reflectE {v : ℕ} {Ys : List QO} (Z : ℕ → QO) (eZ : ℕ → Val → Val) :
    ∀ (i : ℕ) (zs : List Val)
      (rZ : ∀ k (hk : k < zs.length), ResidualE (.tree v Ys) zs[k]),
      (∀ k (hk : k < zs.length), (rZ k hk).target = Z (i + k)) →
      (∀ k (hk : k < zs.length), eZ (i + k) = (rZ k hk).map) →
      ∀ (cs₁ cs₂ : List Val),
      (∀ c ∈ cs₁, Mem (.tree v Ys) c) → (∀ c ∈ cs₂, Mem (.tree v Ys) c) →
      ¬ Hig (le (.tree v Ys)) zs cs₁ → ¬ Hig (le (.tree v Ys)) zs cs₂ →
      let res₁ := splitGreedy (le (.tree v Ys)) eZ i zs cs₁
      let res₂ := splitGreedy (le (.tree v Ys)) eZ i zs cs₂
      res₁.1 = res₂.1 →
      le (wordsFrom Z i res₁.1) res₁.2.1 res₂.2.1 →
      List.Forall₂ (le (.tree v Ys)) res₁.2.2 res₂.2.2 →
      Hig (le (.tree v Ys)) cs₁ cs₂
  | _, [], _, _, _, cs₁, _, _, _, hn₁, _, _, _, _ => absurd (Hig.nil_left cs₁) hn₁
  | i, z₀ :: rest, rZ, hZ, heZ, cs₁, cs₂, hm₁, hm₂, hn₁, hn₂, hk, hlbl, hpiv => by
    unfold splitGreedy at hk hlbl hpiv; dsimp only at hk hlbl hpiv
    have hZ0 : (rZ 0 (Nat.succ_pos _)).target = Z i := by simpa using hZ 0 (Nat.succ_pos _)
    have heZ0 : eZ i = (rZ 0 (Nat.succ_pos _)).map := by simpa using heZ 0 (Nat.succ_pos _)
    cases hs₁ : splitFirst (le (.tree v Ys) z₀) cs₁ with
    | inl hall₁ =>
      cases hs₂ : splitFirst (le (.tree v Ys) z₀) cs₂ with
      | inl hall₂ =>
        simp only [hs₁, hs₂, wordsFrom, le] at hlbl
        rw [← hZ0, heZ0] at hlbl
        exact Hig.map_reflect (P₁ := fun c => Mem (.tree v Ys) c ∧ ¬ le (.tree v Ys) z₀ c)
          (P₂ := fun c => Mem (.tree v Ys) c ∧ ¬ le (.tree v Ys) z₀ c)
          (rZ 0 (Nat.succ_pos _)).map
          (fun x y hx hy hxy => (rZ 0 (Nat.succ_pos _)).reflect x y hx.1 hx.2 hy.1 hy.2 hxy)
          (fun c hc => ⟨hm₁ c hc, hall₁ c hc⟩) (fun c hc => ⟨hm₂ c hc, hall₂ c hc⟩) hlbl
      | inr _ => simp only [hs₁, hs₂] at hk; omega
    | inr q₁ =>
      rcases q₁ with ⟨⟨u₁, b₁, t₁⟩, heq₁, hu₁, hb₁⟩
      cases hs₂ : splitFirst (le (.tree v Ys) z₀) cs₂ with
      | inl _ => simp only [hs₁, hs₂] at hk; omega
      | inr q₂ =>
        rcases q₂ with ⟨⟨u₂, b₂, t₂⟩, heq₂, hu₂, hb₂⟩
        dsimp only at heq₁ hu₁ hb₁ heq₂ hu₂ hb₂
        simp only [hs₁, hs₂, wordsFrom, le] at hk hlbl hpiv
        cases hpiv with
        | cons hb_le hpiv' =>
          have hu_hig : Hig (le (.tree v Ys)) u₁ u₂ := by
            have h1 := hlbl.1; rw [← hZ0, heZ0] at h1
            exact Hig.map_reflect (P₁ := fun c => Mem (.tree v Ys) c ∧ ¬ le (.tree v Ys) z₀ c)
              (P₂ := fun c => Mem (.tree v Ys) c ∧ ¬ le (.tree v Ys) z₀ c)
              (rZ 0 (Nat.succ_pos _)).map
              (fun x y hx hy hxy => (rZ 0 (Nat.succ_pos _)).reflect x y hx.1 hx.2 hy.1 hy.2 hxy)
              (fun c hc => ⟨hm₁ c (heq₁ ▸ List.mem_append_left _ hc), hu₁ c hc⟩)
              (fun c hc => ⟨hm₂ c (heq₂ ▸ List.mem_append_left _ hc), hu₂ c hc⟩) h1
          have ht_hig := splitGreedy_reflectE Z eZ (i + 1) rest
            (fun k hk => rZ (k + 1) (Nat.succ_lt_succ hk))
            (fun k hk => by have := hZ (k + 1) (Nat.succ_lt_succ hk); rwa [show i + (k + 1) = (i + 1) + k by omega] at this)
            (fun k hk => by have := heZ (k + 1) (Nat.succ_lt_succ hk); rwa [show i + (k + 1) = (i + 1) + k by omega] at this)
            t₁ t₂
            (fun c hc => hm₁ c (heq₁ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hc)))
            (fun c hc => hm₂ c (heq₂ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hc)))
            (fun ht => hn₁ (Hig.cons_left_iff.2 ⟨u₁, b₁, t₁, heq₁, hb₁, ht⟩))
            (fun ht => hn₂ (Hig.cons_left_iff.2 ⟨u₂, b₂, t₂, heq₂, hb₂, ht⟩))
            (by omega) hlbl.2 hpiv'
          rw [heq₁, heq₂]
          exact hu_hig.append (.cons hb_le ht_hig)

private theorem ordE_wordsFrom_lt {R : Ordinal.{0}} (hR : ω ^ R = R) {Z : ℕ → QO}
    (hZ : ∀ i, ordE (Z i) < R) : ∀ i k, ordE (wordsFrom Z i k) < R
  | i, 0 => by
    rw [wordsFrom, ordE]
    have h1 : ordE (Z i) + 1 < R := add_one_lt_of_limit (eps_limit hR) (hZ i)
    exact eps_opow_lt hR (eps_opow_lt hR h1)
  | i, k + 1 => by
    rw [wordsFrom, ordE]
    have h1 : ordE (.word (Z i)) < R := by
      rw [ordE]; exact eps_opow_lt hR (eps_opow_lt hR (add_one_lt_of_limit (eps_limit hR) (hZ i)))
    exact nmul_lt_fix hR h1 (ordE_wordsFrom_lt hR hZ (i + 1) k)

private theorem varRawYs_getD_lt' (Ys : List QO) (p : ℕ) (Z : ℕ → QO) {k : ℕ} (hk : k < p) :
    (varRawYs Ys p Z).getD k .empty = smartSum (Ys.getD k .empty) (wordsFrom Z 0 k) := by
  have hlen : k < (varRawYs Ys p Z).length := by simp [varRawYs]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [varRawYs, List.getElem_ofFn, hk, ↓reduceIte]

private theorem varRawYs_getD_ge' (Ys : List QO) (p : ℕ) (Z : ℕ → QO) {k : ℕ} (hk : p ≤ k) :
    (varRawYs Ys p Z).getD k .empty = Ys.getD k .empty := by
  by_cases hkl : k < Ys.length
  · have hlen : k < (varRawYs Ys p Z).length := by simp [varRawYs]; omega
    rw [List.getD_eq_getElem _ _ hlen]
    simp only [varRawYs, List.getElem_ofFn, show ¬ k < p by omega, ↓reduceIte]
  · rw [List.getD_eq_default _ _ (by simp [varRawYs]; omega), List.getD_eq_default _ _ (not_lt.1 hkl)]

private theorem varMap_var' (Ys : List QO) (a : ℕ) (zs : List Val) (Z : ℕ → QO)
    (eZ : ℕ → Val → Val) (b : ℕ) (ds : List Val) :
    varMap Ys a zs Z eZ (.var b ds) =
      if b = a then
        let res := splitGreedy (le (.tree 0 Ys)) eZ 0 zs ds
        .fix res.1 (sInr (Ys.getD res.1 .empty) res.2.1) (res.2.2.map (varMap Ys a zs Z eZ))
      else
        .var (if b < a then b else b - 1) (ds.map (varMap Ys a zs Z eZ)) := by
  rw [varMap]; simp

def residualVarE {v : ℕ} {Ys : List QO} (hWFE : WFE (.tree (v + 1) Ys))
    {a : ℕ} {zs : List Val} (hz : Mem (.tree (v + 1) Ys) (.var a zs))
    (rZ : ∀ k (hk : k < zs.length), ResidualE (.tree (v + 1) Ys) zs[k]) :
    ResidualE (.tree (v + 1) Ys) (.var a zs) := by
  have hz' := hz; rw [Mem] at hz'; rcases hz' with ⟨ha_lt, _⟩
  let Z : ℕ → QO := fun k => if hk : k < zs.length then (rZ k hk).target else .empty
  let eZ : ℕ → Val → Val := fun k u => if hk : k < zs.length then (rZ k hk).map u else u
  let raw := varRawYs Ys zs.length Z
  let F := varMap Ys a zs Z eZ
  have hZ_eq : ∀ k (hk : k < zs.length), (rZ k hk).target = Z (0 + k) := fun k hk => by simp [Z, hk]
  have heZ_eq : ∀ k (hk : k < zs.length), eZ (0 + k) = (rZ k hk).map := fun k hk => by simp [eZ, hk]
  have hsg_eq : ∀ cs, splitGreedy (le (.tree 0 Ys)) eZ 0 zs cs =
      splitGreedy (le (.tree (v + 1) Ys)) eZ 0 zs cs := fun cs => by
    have hre : le (.tree 0 Ys) = le (.tree (v + 1) Ys) := by
      funext x y; exact propext (by rw [le_tree_iff, le_tree_iff])
    rw [hre]
  have hWFT : ∀ Y ∈ Ys, WFE Y := by rw [WFE] at hWFE; exact hWFE.1
  have hWFE_Z : ∀ k, WFE (Z k) := fun k => by
    dsimp only [Z]; split_ifs with hk; exact (rZ k hk).wfe; rw [WFE]; trivial
  have hWFE_raw : ∀ Y ∈ raw, WFE Y := fun Y hY => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
    simp only [raw, varRawYs, List.getElem_ofFn]
    have hYs_k : WFE (Ys.getD k .empty) := by
      by_cases hkl : k < Ys.length
      · rw [List.getD_eq_getElem _ _ hkl]; exact hWFT _ (List.getElem_mem hkl)
      · rw [List.getD_eq_default _ _ (not_lt.1 hkl), WFE]; trivial
    split_ifs
    · exact WFE_smartSum hYs_k (WFE_wordsFrom hWFE_Z 0 k).1
    · exact hYs_k
  have hmem_raw : ∀ u, Mem (.tree (v + 1) Ys) u → ¬ le (.tree (v + 1) Ys) (.var a zs) u →
      Mem (.tree v raw) (F u) := by
    intro u
    induction hn : sizeOf u using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      intro hu hnot
      cases u with
      | var b ds =>
        rw [Mem] at hu; rcases hu with ⟨hb_lt, hds⟩
        have hih_d : ∀ d ∈ ds, Mem (.tree v raw) (F d) := fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (fun hle => hnot (le_tree_sub_var hd hle))
        have hF := varMap_var' Ys a zs Z eZ b ds
        change F (.var b ds) = _ at hF
        rw [hF]
        by_cases hba : b = a
        · subst hba; simp only [↓reduceIte, hsg_eq]
          have hnot_hig : ¬ Hig (le (.tree (v + 1) Ys)) zs ds := fun hh =>
            hnot (le_tree_var_iff.2 (Or.inr ⟨rfl, hh⟩))
          have hspec := splitGreedy_specE Z eZ 0 zs rZ hZ_eq heZ_eq ds hds hnot_hig
          rcases hspec with ⟨hk_lt, hplen, hlbl_mem, _⟩
          rw [Mem]
          refine ⟨by simp [raw, varRawYs]; omega, ?_, by simp [hplen], ?_⟩
          · rw [varRawYs_getD_lt' Ys zs.length Z hk_lt]; exact Mem_sInr hlbl_mem
          · intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
            exact hih_d d (splitGreedy_mem' _ _ 0 zs ds d hd)
        · simp only [hba, ↓reduceIte, Mem]
          refine ⟨by split_ifs <;> omega, fun c hc => ?_⟩
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hih_d d hd
      | fix k g ds =>
        rw [Mem] at hu; rcases hu with ⟨hk_len, hg_mem, hds_len, hds⟩
        have hF : F (.fix k g ds) = .fix k (if k < zs.length then sInl (wordsFrom Z 0 k) g else g) (ds.map F) := by
          unfold F; rw [varMap]
        rw [hF, Mem]
        refine ⟨by simp [raw, varRawYs]; omega, ?_, by simp [hds_len], ?_⟩
        · split_ifs with hk
          · rw [varRawYs_getD_lt' Ys zs.length Z hk]; exact Mem_sInl hg_mem
          · rw [varRawYs_getD_ge' Ys zs.length Z (not_lt.1 hk)]; exact hg_mem
        · intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
          exact ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (fun hle => hnot (le_tree_sub_fix hd hle))
      | _ => simp [Mem] at hu
  have hwt : ∀ u, Mem (.tree (v + 1) Ys) u → ¬ le (.tree (v + 1) Ys) (.var a zs) u → (F u).wt ≤ u.wt := by
    intro u
    induction hn : sizeOf u using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      intro hu hnot
      cases u with
      | var b ds =>
        rw [Mem] at hu; rcases hu with ⟨_, hds⟩
        have hih_d : ∀ d ∈ ds, (F d).wt ≤ d.wt := fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (fun hle => hnot (le_tree_sub_var hd hle))
        have hF := varMap_var' Ys a zs Z eZ b ds
        change F (.var b ds) = _ at hF
        rw [hF]
        by_cases hba : b = a
        · subst hba; simp only [↓reduceIte, hsg_eq]
          have hnot_hig : ¬ Hig (le (.tree (v + 1) Ys)) zs ds := fun hh =>
            hnot (le_tree_var_iff.2 (Or.inr ⟨rfl, hh⟩))
          have hspec := splitGreedy_specE Z eZ 0 zs rZ hZ_eq heZ_eq ds hds hnot_hig
          rw [Val.wt, Val.wt, wt_sInr]
          have h1 := Val.wtS_map_le F (cs := (splitGreedy (le (.tree (v + 1) Ys)) eZ 0 zs ds).2.2)
            fun d hd => hih_d d (splitGreedy_mem' _ _ 0 zs ds d hd)
          dsimp only [F] at h1; omega
        · simp only [hba, ↓reduceIte, Val.wt]
          have h1 := Val.wtL_map_le F hih_d; dsimp only [F] at h1; omega
      | fix k g ds =>
        rw [Mem] at hu; rcases hu with ⟨_, _, _, hds⟩
        have hF : F (.fix k g ds) = .fix k (if k < zs.length then sInl (wordsFrom Z 0 k) g else g) (ds.map F) := by
          unfold F; rw [varMap]
        rw [hF, Val.wt, Val.wt]
        have h1 := Val.wtS_map_le F fun d hd =>
          ih (sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            d rfl (hds d hd) (fun hle => hnot (le_tree_sub_fix hd hle))
        split_ifs <;> [rw [wt_sInl]; skip] <;> omega
      | _ => simp [Mem] at hu
  have hreflect_raw : ∀ u t, Mem (.tree (v + 1) Ys) u → ¬ le (.tree (v + 1) Ys) (.var a zs) u →
      Mem (.tree (v + 1) Ys) t → ¬ le (.tree (v + 1) Ys) (.var a zs) t →
      le (.tree v raw) (F u) (F t) → le (.tree (v + 1) Ys) u t := by
    intro u t
    induction hn : sizeOf u + sizeOf t using Nat.strong_induction_on generalizing u t with
    | ind n ih =>
      intro hu hnu ht hnt hle
      have hsub_t : ∀ d ∈ (match t with | .var _ ds => ds | .fix _ _ ds => ds | _ => []),
          le (.tree v raw) (F u) (F d) → le (.tree (v + 1) Ys) u t := by
        intro d hd hsub
        cases t with
        | var b ds =>
          dsimp only at hd; rw [Mem] at ht
          have hnd : ¬ le (.tree (v + 1) Ys) (.var a zs) d := fun h => hnt (le_tree_sub_var hd h)
          have hlt := ih (sizeOf u + sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.var.sizeOf_spec] at hn; omega)
            u d rfl hu hnu (ht.2 d hd) hnd hsub
          exact le_tree_sub_var hd hlt
        | fix k g ds =>
          dsimp only at hd; rw [Mem] at ht
          have hnd : ¬ le (.tree (v + 1) Ys) (.var a zs) d := fun h => hnt (le_tree_sub_fix hd h)
          have hlt := ih (sizeOf u + sizeOf d) (by have := List.sizeOf_lt_of_mem hd; simp only [Val.fix.sizeOf_spec] at hn; omega)
            u d rfl hu hnu (ht.2.2.2 d hd) hnd hsub
          exact le_tree_sub_fix hd hlt
        | _ => simp [Mem] at ht
      cases t with
      | var b ds =>
        rw [Mem] at ht; rcases ht with ⟨hb_lt, hds⟩
        have hFt := varMap_var' Ys a zs Z eZ b ds
        change F (.var b ds) = _ at hFt
        by_cases hba : b = a
        · subst hba; simp only [↓reduceIte, hsg_eq] at hFt
          have hnot_hig₂ : ¬ Hig (le (.tree (v + 1) Ys)) zs ds := fun hh =>
            hnt (le_tree_var_iff.2 (Or.inr ⟨rfl, hh⟩))
          have hspec₂ := splitGreedy_specE Z eZ 0 zs rZ hZ_eq heZ_eq ds hds hnot_hig₂
          rw [hFt, le_tree_fix_iff] at hle
          rcases hle with ⟨c, hc, hsub⟩ | hroot
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
            exact hsub_t d (splitGreedy_mem' _ _ 0 zs ds d hd) hsub
          · cases u with
            | var a₁ cs₁ =>
              rw [Mem] at hu; rcases hu with ⟨ha₁_lt, hcs₁⟩
              have hFu := varMap_var' Ys b zs Z eZ a₁ cs₁
              change F (.var a₁ cs₁) = _ at hFu
              rw [hFu] at hroot
              by_cases ha₁b : a₁ = b
              · subst ha₁b; simp only [↓reduceIte, hsg_eq] at hroot
                have hnot_hig₁ : ¬ Hig (le (.tree (v + 1) Ys)) zs cs₁ := fun hh =>
                  hnu (le_tree_var_iff.2 (Or.inr ⟨rfl, hh⟩))
                have hspec₁ := splitGreedy_specE Z eZ 0 zs rZ hZ_eq heZ_eq cs₁ hcs₁ hnot_hig₁
                rcases hroot with ⟨hk_eq, hlbl, hall⟩
                rw [varRawYs_getD_lt' Ys zs.length Z hspec₂.1, hk_eq] at hlbl
                have hlbl' := (le_sInr_iff (hk_eq ▸ hspec₁.2.2.1)).1 hlbl
                have hpiv : List.Forall₂ (le (.tree (v + 1) Ys))
                    (splitGreedy (le (.tree (v + 1) Ys)) eZ 0 zs cs₁).2.2
                    (splitGreedy (le (.tree (v + 1) Ys)) eZ 0 zs ds).2.2 :=
                  forall₂_map_reflect (r := le (.tree (v + 1) Ys)) (s := le (.tree v raw))
                    (P₁ := (· ∈ cs₁)) (P₂ := (· ∈ ds)) F
                    (fun x y hx hy hxy => ih (sizeOf x + sizeOf y)
                      (by have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
                          simp only [Val.var.sizeOf_spec] at hn; omega)
                      x y rfl (hcs₁ x hx) (fun h => hnu (le_tree_sub_var hx h))
                      (hds y hy) (fun h => hnt (le_tree_sub_var hy h)) hxy)
                    (fun d hd => splitGreedy_mem' _ _ 0 zs cs₁ d hd)
                    (fun d hd => splitGreedy_mem' _ _ 0 zs ds d hd) hall
                have hhig := splitGreedy_reflectE Z eZ 0 zs rZ hZ_eq heZ_eq cs₁ ds hcs₁ hds
                  hnot_hig₁ hnot_hig₂ hk_eq (hk_eq ▸ hlbl') hpiv
                exact le_tree_var_iff.2 (Or.inr ⟨rfl, hhig⟩)
              · simp only [ha₁b, ↓reduceIte] at hroot
            | fix k₁ g₁ ds₁ =>
              rw [Mem] at hu; rcases hu with ⟨_, hg₁_mem, _, _⟩
              have hFu : F (.fix k₁ g₁ ds₁) = .fix k₁ (if k₁ < zs.length then sInl (wordsFrom Z 0 k₁) g₁ else g₁) (ds₁.map F) := by
                unfold F; rw [varMap]
              rw [hFu] at hroot; rcases hroot with ⟨hk_eq, hlbl, _⟩
              rw [varRawYs_getD_lt' Ys zs.length Z hspec₂.1] at hlbl
              simp only [hk_eq, hspec₂.1, ↓reduceIte] at hlbl
              exact absurd hlbl (not_le_sInl_sInr (hk_eq ▸ hg₁_mem) hspec₂.2.2.1)
            | _ => simp [Mem] at hu
        · simp only [hba, ↓reduceIte] at hFt
          rw [hFt, le_tree_var_iff] at hle
          rcases hle with ⟨c, hc, hsub⟩ | hroot
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hsub_t d hd hsub
          · cases u with
            | var a₁ cs₁ =>
              rw [Mem] at hu; rcases hu with ⟨ha₁_lt, hcs₁⟩
              have hFu := varMap_var' Ys a zs Z eZ a₁ cs₁
              change F (.var a₁ cs₁) = _ at hFu
              rw [hFu] at hroot
              by_cases ha₁a : a₁ = a
              · simp only [ha₁a, ↓reduceIte] at hroot
              · simp only [ha₁a, ↓reduceIte] at hroot
                rcases hroot with ⟨heq_idx, hhig⟩
                have ha₁b : a₁ = b := by split_ifs at heq_idx <;> omega
                subst ha₁b
                rw [le_tree_var_iff]; right; refine ⟨rfl, ?_⟩
                exact Hig.map_reflect
                  (P₁ := fun x => x ∈ cs₁ ∧ Mem (.tree (v + 1) Ys) x ∧ ¬ le (.tree (v + 1) Ys) (.var a zs) x)
                  (P₂ := fun y => y ∈ ds ∧ Mem (.tree (v + 1) Ys) y ∧ ¬ le (.tree (v + 1) Ys) (.var a zs) y) F
                  (fun x y hx hy hxy => ih (sizeOf x + sizeOf y)
                    (by have h1 := List.sizeOf_lt_of_mem hx.1; have h2 := List.sizeOf_lt_of_mem hy.1
                        simp only [Val.var.sizeOf_spec] at hn; omega)
                    x y rfl hx.2.1 hx.2.2 hy.2.1 hy.2.2 hxy)
                  (fun x hx => ⟨hx, hcs₁ x hx, fun h => hnu (le_tree_sub_var hx h)⟩)
                  (fun y hy => ⟨hy, hds y hy, fun h => hnt (le_tree_sub_var hy h)⟩) hhig
            | fix k₁ g₁ ds₁ =>
              have hFu : F (.fix k₁ g₁ ds₁) = .fix k₁ (if k₁ < zs.length then sInl (wordsFrom Z 0 k₁) g₁ else g₁) (ds₁.map F) := by
                unfold F; rw [varMap]
              rw [hFu] at hroot; exact hroot.elim
            | _ => simp [Mem] at hu
      | fix k₂ g₂ ds₂ =>
        rw [Mem] at ht; rcases ht with ⟨hk₂_len, hg₂_mem, hds₂_len, hds₂⟩
        have hFt : F (.fix k₂ g₂ ds₂) = .fix k₂ (if k₂ < zs.length then sInl (wordsFrom Z 0 k₂) g₂ else g₂) (ds₂.map F) := by
          unfold F; rw [varMap]
        rw [hFt, le_tree_fix_iff] at hle
        rcases hle with ⟨c, hc, hsub⟩ | hroot
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hsub_t d hd hsub
        · cases u with
          | var a₁ cs₁ =>
            rw [Mem] at hu; rcases hu with ⟨_, hcs₁⟩
            have hFu := varMap_var' Ys a zs Z eZ a₁ cs₁
            change F (.var a₁ cs₁) = _ at hFu
            rw [hFu] at hroot
            by_cases ha₁a : a₁ = a
            · subst ha₁a; simp only [↓reduceIte, hsg_eq] at hroot
              have hnot_hig₁ : ¬ Hig (le (.tree (v + 1) Ys)) zs cs₁ := fun hh =>
                hnu (le_tree_var_iff.2 (Or.inr ⟨rfl, hh⟩))
              have hspec₁ := splitGreedy_specE Z eZ 0 zs rZ hZ_eq heZ_eq cs₁ hcs₁ hnot_hig₁
              rcases hroot with ⟨hk_eq, hlbl, _⟩
              have hk₂_lt : k₂ < zs.length := hk_eq ▸ hspec₁.1
              rw [varRawYs_getD_lt' Ys zs.length Z hk₂_lt] at hlbl
              simp only [hk₂_lt, ↓reduceIte, hk_eq] at hlbl
              exact absurd hlbl (not_le_sInr_sInl (hk_eq ▸ hspec₁.2.2.1) hg₂_mem)
            · simp only [ha₁a, ↓reduceIte] at hroot
          | fix k₁ g₁ ds₁ =>
            rw [Mem] at hu; rcases hu with ⟨_, hg₁_mem, _, hds₁⟩
            have hFu : F (.fix k₁ g₁ ds₁) = .fix k₁ (if k₁ < zs.length then sInl (wordsFrom Z 0 k₁) g₁ else g₁) (ds₁.map F) := by
              unfold F; rw [varMap]
            rw [hFu] at hroot; rcases hroot with ⟨rfl, hlbl, hall⟩
            have hgg : le (Ys.getD k₁ .empty) g₁ g₂ := by
              by_cases hk₁ : k₁ < zs.length
              · rw [varRawYs_getD_lt' Ys zs.length Z hk₁] at hlbl
                simp only [hk₁, ↓reduceIte] at hlbl
                exact (le_sInl_iff hg₁_mem).1 hlbl
              · rw [varRawYs_getD_ge' Ys zs.length Z (not_lt.1 hk₁)] at hlbl
                simpa only [hk₁, ↓reduceIte] using hlbl
            rw [le_tree_fix_iff]; right
            refine ⟨rfl, hgg, ?_⟩
            exact forall₂_map_reflect (P₁ := (· ∈ ds₁)) (P₂ := (· ∈ ds₂)) F
              (fun x y hx hy hxy => ih (sizeOf x + sizeOf y)
                (by have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
                    simp only [Val.fix.sizeOf_spec] at hn; omega)
                x y rfl (hds₁ x hx) (fun h => hnu (le_tree_sub_fix hx h))
                (hds₂ y hy) (fun h => hnt (le_tree_sub_fix hy h)) hxy)
              (fun _ h => h) (fun _ h => h) hall
          | _ => simp [Mem] at hu
      | _ => simp [Mem] at ht
  have hord_lt : ordE (trimTree v raw) < ordE (.tree (v + 1) Ys) := by
    rw [ordE_trimTree, ordE]
    have hbig : ∀ x ∈ Ys.map ordE, x < big := fun x hx => by
      obtain ⟨Y, _, rfl⟩ := List.mem_map.1 hx; exact ordE_lt_big Y
    have heps := oT_eps (v + 1) hbig
    refine oT_lt_cross (Nat.lt_succ_self v) hbig fun x hx => ?_
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
    simp only [raw, varRawYs, List.getElem_ofFn]
    have hYs_lt : ordE (Ys.getD k .empty) < oT (v + 1) (Ys.map ordE) := by
      by_cases hkl : k < Ys.length
      · rw [List.getD_eq_getElem _ _ hkl]
        exact lt_oT hbig (List.mem_map.2 ⟨Ys[k], List.getElem_mem hkl, rfl⟩)
      · rw [List.getD_eq_default _ _ (not_lt.1 hkl), ordE]; exact eps_pos heps
    split_ifs
    · rw [ordE_smartSum]
      have hZ_lt : ∀ i, ordE (Z i) < oT (v + 1) (Ys.map ordE) := fun i => by
        dsimp only [Z]; split_ifs with hi
        · simpa [ordE] using (rZ i hi).ord_lt
        · rw [ordE]; exact eps_pos heps
      exact nadd_lt_eps heps hYs_lt (ordE_wordsFrom_lt heps hZ_lt 0 k)
    · exact hYs_lt
  exact {
    target := trimTree v raw
    wfe := WFE_trimTree hWFE_raw
    ord_lt := hord_lt
    map := F
    mem := fun u hu hnot => (Mem_trimTree_iff (F u)).2 (hmem_raw u hu hnot)
    wt_le := hwt
    reflect := fun u t hu hnu ht hnt hle =>
      hreflect_raw u t hu hnu ht hnt (le_trimTree_iff.1 hle)
  }

/-! ## 5. Double-exponential `qnorm` recurrence `resBoundE` and transfinite induction -/

/-- Single-variable `qnorm` recurrence indexed by `s = z.wt + qnorm Q`. -/
def resBoundE : ℕ → ℕ
  | 0 => 1
  | s + 1 => (2 * (resBoundE s + s + 6)) ^ (s + 3)

theorem resBoundE_pos (s : ℕ) : 1 ≤ resBoundE s := by
  cases s with
  | zero => simp [resBoundE]
  | succ s => exact Nat.one_le_pow _ _ (by omega)

private theorem qnorm_sumL_le : ∀ {Zs : List QO} {M : ℕ},
    (∀ Z ∈ Zs, qnorm Z ≤ M) → qnorm (sumL Zs) ≤ Zs.length * M + 1
  | [], _, _ => by rw [sumL, qnorm]; simp
  | Z :: Zs, M, h => by
    rw [sumL]
    have h1 := qnorm_smartSum_le Z (sumL Zs)
    have h2 := qnorm_sumL_le (Zs := Zs) (M := M) (fun X hX => h X (List.mem_cons_of_mem _ hX))
    have h3 := h Z (by simp)
    simp only [List.length_cons, Nat.succ_mul] at h1 h2 ⊢
    omega

private theorem qnorm_wordsFrom_le {Z : ℕ → QO} {M : ℕ} (hM : ∀ i, qnorm (Z i) ≤ M) :
    ∀ i k, qnorm (wordsFrom Z i k) ≤ (2 * (M + 4)) ^ (k + 1)
  | i, 0 => by
    rw [wordsFrom, qnorm, pow_one]; have := hM i; omega
  | i, k + 1 => by
    rw [wordsFrom, qnorm, qnorm]
    have h1 := hM i
    have h2 := qnorm_wordsFrom_le hM (i + 1) k
    have h3 : 2 * (qnorm (Z i) + 4) ≤ 2 * (M + 4) := by omega
    calc 2 * (qnorm (Z i) + 4) * qnorm (wordsFrom Z (i + 1) k)
        ≤ (2 * (M + 4)) * (2 * (M + 4)) ^ (k + 1) := Nat.mul_le_mul h3 h2
      _ = (2 * (M + 4)) ^ (k + 2) := by ring

private theorem trimEmpty_length_le : ∀ Ys : List QO, (trimEmpty Ys).length ≤ Ys.length
  | [] => le_rfl
  | Y :: Ys => by
    unfold trimEmpty; dsimp only
    split_ifs
    · simp
    · simp only [List.length_cons]; have := trimEmpty_length_le Ys; omega

private theorem qnorm_trimTree_le {v : ℕ} {Ys : List QO} {M : ℕ}
    (hM : ∀ Y ∈ Ys, qnorm Y ≤ M) : qnorm (trimTree v Ys) ≤ 3 + Ys.length + M := by
  rw [trimTree, qnorm]
  have h1 := trimEmpty_length_le Ys
  have h2 : ((trimEmpty Ys).map qnorm).foldl max 0 ≤ M :=
    foldl_max_le _ 0 M (Nat.zero_le M) fun x hx => by
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hx
      exact hM Y (trimEmpty_mem hY)
  omega

/-- **Quantitative Exact Residual Theorem**: every `z` with `Mem Q z` has a weight-nonincreasing
exact residual `r : ResidualE Q z` with `qnorm r.target ≤ resBoundE s` for `s ≥ z.wt + qnorm Q`. -/
theorem exists_residualE : ∀ (s : ℕ) (Q : QO) (_hQ : WFE Q) (z : Val) (_hz : Mem Q z),
    z.wt + qnorm Q ≤ s →
    ∃ r : ResidualE Q z, qnorm r.target ≤ resBoundE s := by
  intro s
  induction s with
  | zero => intro _ _ z _ hs; have := z.wt_pos; omega
  | succ s ih =>
    intro Q hQ z hz hs
    set R := resBoundE s
    set B := 2 * (R + s + 6)
    have hR_pos : 1 ≤ R := resBoundE_pos s
    have hB_ge : 14 ≤ B := by omega
    have hB_pow3 : B ^ 3 ≤ resBoundE (s + 1) :=
      Nat.pow_le_pow_right (by omega) (show 3 ≤ s + 3 by omega)
    cases Q with
    | empty => rw [Mem] at hz; exact hz.elim
    | sum A B_qo =>
      have hWF := hQ; rw [WFE] at hWF
      have hq_sum : qnorm (.sum A B_qo) = qnorm A + qnorm B_qo := by rw [qnorm]
      have hqA := qnorm_pos A; have hqB := qnorm_pos B_qo
      cases z with
      | inl a =>
        rw [Mem] at hz
        obtain ⟨rA, hrA⟩ := ih A hWF.1 a hz (by simp only [Val.wt] at hs; omega)
        refine ⟨residualSumLeftE hQ rA, ?_⟩
        have h1 := qnorm_smartSum_le rA.target B_qo
        have h2 : R + qnorm B_qo ≤ B := by omega
        have h3 : B ≤ B ^ 3 := Nat.le_self_pow (by decide) B
        exact h1.trans ((by omega : qnorm rA.target + qnorm B_qo ≤ B).trans (h3.trans hB_pow3))
      | inr b =>
        rw [Mem] at hz
        obtain ⟨rB, hrB⟩ := ih B_qo hWF.2.1 b hz (by simp only [Val.wt] at hs; omega)
        refine ⟨residualSumRightE hQ rB, ?_⟩
        have h1 := qnorm_smartSum_le A rB.target
        have h3 : B ≤ B ^ 3 := Nat.le_self_pow (by decide) B
        exact h1.trans ((by omega : qnorm A + qnorm rB.target ≤ B).trans (h3.trans hB_pow3))
      | _ => simp [Mem] at hz
    | prod A B_qo =>
      cases z with
      | pair a b =>
        rw [Mem] at hz
        have hWF := hQ; rw [WFE] at hWF
        have hq_prod : qnorm (.prod A B_qo) = 2 * qnorm A * qnorm B_qo := by rw [qnorm]
        have hqA := qnorm_pos A; have hqB := qnorm_pos B_qo
        have ha_pos := a.wt_pos; have hb_pos := b.wt_pos
        have hA_le : qnorm A < qnorm (.prod A B_qo) := by nlinarith
        have hB_le : qnorm B_qo < qnorm (.prod A B_qo) := by nlinarith
        obtain ⟨rA, hrA⟩ := ih A hWF.1 a hz.1 (by simp only [Val.wt] at hs; omega)
        obtain ⟨rB, hrB⟩ := ih B_qo hWF.2.1 b hz.2 (by simp only [Val.wt] at hs; omega)
        refine ⟨residualProdE hQ rA rB, ?_⟩
        have h1 := qnorm_smartSum_le (smartProd rA.target B_qo) (smartProd A rB.target)
        have h2 := qnorm_smartProd_le rA.target B_qo
        have h3 := qnorm_smartProd_le A rB.target
        have h4 : 2 * qnorm rA.target * qnorm B_qo + 2 * qnorm A * qnorm rB.target ≤ B ^ 3 := by
          have hA_s : qnorm A ≤ s + 1 := by omega
          have hB_s : qnorm B_qo ≤ s + 1 := by omega
          have h4a : 2 * qnorm rA.target * qnorm B_qo ≤ 2 * R * (s + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hrA) hB_s
          have h4b : 2 * qnorm A * qnorm rB.target ≤ 2 * (s + 1) * R :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA_s) hrB
          have h4c : 4 * R * (s + 1) ≤ B * B := by dsimp only [B]; nlinarith
          have h4d : B * B ≤ B ^ 3 := by
            rw [pow_succ, pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
          linarith
        exact h1.trans ((Nat.add_le_add h2 h3).trans (h4.trans hB_pow3))
      | _ => simp [Mem] at hz
    | word A =>
      have hWFA : WFE A := by rw [WFE] at hQ; exact hQ
      have hq_w : qnorm (.word A) = qnorm A + 4 := by rw [qnorm]
      cases z with
      | word w =>
        cases w with
        | nil =>
          refine ⟨residualWordNilE A hWFA, ?_⟩
          simp only [residualWordNilE, qnorm]
          exact resBoundE_pos (s + 1)
        | cons a zs =>
          rw [Mem] at hz
          have ha_mem : Mem A a := hz a (by simp)
          have hzs_mem : Mem (.word A) (.word zs) := by
            rw [Mem]; exact fun x hx => hz x (List.mem_cons_of_mem _ hx)
          have ha_wt : a.wt < (Val.word (a :: zs)).wt := by simp only [Val.wt, Val.wtL]; omega
          have hzs_wt : (Val.word zs).wt < (Val.word (a :: zs)).wt := by
            have := a.wt_pos; simp only [Val.wt, Val.wtL]; omega
          obtain ⟨rA, hrA⟩ := ih A hWFA a ha_mem (by omega)
          obtain ⟨rZ, hrZ⟩ := ih (.word A) hQ (.word zs) hzs_mem (by omega)
          refine ⟨residualWordConsE hWFA ha_mem rA rZ, ?_⟩
          have h1 := qnorm_smartSum_le (.word rA.target) (smartProd (.word rA.target) (smartProd A rZ.target))
          have h2 := qnorm_smartProd_le (.word rA.target) (smartProd A rZ.target)
          have h3 := qnorm_smartProd_le A rZ.target
          have hqW : qnorm (.word rA.target) = qnorm rA.target + 4 := by rw [qnorm]
          have hA_s : qnorm A ≤ s + 1 := by omega
          have hstep : qnorm (.word rA.target) + 2 * qnorm (.word rA.target) * (2 * qnorm A * qnorm rZ.target) ≤ B ^ 3 := by
            rw [hqW]
            have h1' : qnorm rA.target + 4 ≤ R + 4 := by omega
            have h2' : 2 * qnorm A * qnorm rZ.target ≤ 2 * (s + 1) * R :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA_s) hrZ
            have h3' : 2 * (qnorm rA.target + 4) * (2 * qnorm A * qnorm rZ.target) ≤
                2 * (R + 4) * (2 * (s + 1) * R) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1') h2'
            have h4' : (R + 4) + 4 * (R + 4) * (s + 1) * R ≤ B ^ 3 := by
              have hb1 : 2 * (R + 4) ≤ B := by omega
              have hb2 : 2 * (s + 1) ≤ B := by omega
              have hb3 : 2 * R ≤ B := by omega
              have hprod : 8 * (R + 4) * (s + 1) * R ≤ B * B * B := by
                have := Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3
                linarith
              have hB3 : B * B * B = B ^ 3 := by ring
              nlinarith
            linarith
          have hcomb : qnorm (smartSum (.word rA.target) (smartProd (.word rA.target) (smartProd A rZ.target))) ≤
              qnorm (.word rA.target) + 2 * qnorm (.word rA.target) * (2 * qnorm A * qnorm rZ.target) := by
            have := Nat.mul_le_mul_left (2 * qnorm (.word rA.target)) h3
            omega
          exact hcomb.trans (hstep.trans hB_pow3)
      | _ => simp [Mem] at hz
    | tree v Ys =>
      have hWFT := hQ; rw [WFE] at hWFT
      have hq_tree : qnorm (.tree v Ys) = 3 + Ys.length + (Ys.map qnorm).foldl max 0 := by rw [qnorm]
      have hYs_len : Ys.length ≤ s + 1 := by omega
      have hYs_qnorm : ∀ Y ∈ Ys, qnorm Y ≤ s + 1 := fun Y hY => by
        have := qnorm_lt_tree (v := v) hY; omega
      cases z with
      | fix j f cs =>
        have hz' := hz; rw [Mem] at hz'; rcases hz' with ⟨hj_len, hf_mem, hcs_len, hcs_mem⟩
        have hWFE_j : WFE (Ys.getD j .empty) := by
          rw [List.getD_eq_getElem _ _ hj_len]; exact hWFT.1 _ (List.getElem_mem hj_len)
        have hq_j : qnorm (Ys.getD j .empty) < qnorm (.tree v Ys) := by
          rw [List.getD_eq_getElem _ _ hj_len]; exact qnorm_lt_tree (List.getElem_mem hj_len)
        have hf_wt : f.wt < (Val.fix j f cs).wt := by simp only [Val.wt]; omega
        obtain ⟨rF, hrF⟩ := ih (Ys.getD j .empty) hWFE_j f hf_mem (by omega)
        have hchild : ∀ i (hi : i < cs.length),
            ∃ r : ResidualE (.tree v Ys) cs[i], qnorm r.target ≤ R := fun i hi =>
          ih (.tree v Ys) hQ cs[i] (hcs_mem cs[i] (List.getElem_mem hi))
            (by have := Val.wt_lt_fix (j := j) (ℓ := f) (List.getElem_mem hi); omega)
        choose rC hrC using hchild
        refine ⟨residualFixE hQ hz rF rC, ?_⟩
        let Zs : List QO := List.ofFn fun i : Fin cs.length => (rC i.val i.isLt).target
        have hM_Zs : ∀ Z ∈ Zs, qnorm Z ≤ R := fun Z hZ => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hZ
          simp only [Zs, List.getElem_ofFn]; exact hrC i (by simpa [Zs] using hi)
        have hj_le_s : j ≤ s + 1 := by omega
        have hsumZ_q : qnorm (sumL Zs) ≤ (s + 1) * R + 1 := by
          have h1 := qnorm_sumL_le hM_Zs
          have h2 : Zs.length = j := by simp [Zs, hcs_len]
          rw [h2] at h1
          have h3 : j * R ≤ (s + 1) * R := Nat.mul_le_mul_right R hj_le_s
          omega
        let raw := fixRawYsE Ys j rF.target Zs
        have hM_raw : ∀ Y ∈ raw, qnorm Y ≤ (s + 1) + 2 * (s + 1) * ((s + 1) * R + 1) := by
          intro Y hY
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
          have hk_len : k < Ys.length := by simpa [raw, fixRawYsE_length] using hk
          rw [← List.getD_eq_getElem _ .empty hk]
          by_cases hkj : k = j
          · subst hkj; rw [fixRawYsE_getD_eq hj_len]; nlinarith
          · cases j with
            | zero =>
              rw [fixRawYsE_getD_other Ys 0 rF.target Zs hkj (fun _ h => by omega), List.getD_eq_getElem _ _ hk_len]
              have := hYs_qnorm _ (List.getElem_mem hk_len); nlinarith
            | succ m =>
              by_cases hkm : k = m
              · subst k; rw [fixRawYsE_getD_pred hj_len]
                have h1 := qnorm_smartSum_le (Ys.getD m .empty) (smartProd (Ys.getD (m + 1) .empty) (sumL Zs))
                have h2 := qnorm_smartProd_le (Ys.getD (m + 1) .empty) (sumL Zs)
                have hqm : qnorm (Ys.getD m .empty) ≤ s + 1 := by
                  rw [List.getD_eq_getElem _ _ (by omega)]; exact hYs_qnorm _ (List.getElem_mem (by omega))
                have hqm1 : qnorm (Ys.getD (m + 1) .empty) ≤ s + 1 := by
                  rw [List.getD_eq_getElem _ _ hj_len]; exact hYs_qnorm _ (List.getElem_mem hj_len)
                have hmul : 2 * qnorm (Ys.getD (m + 1) .empty) * qnorm (sumL Zs) ≤
                    2 * (s + 1) * ((s + 1) * R + 1) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 2 hqm1) hsumZ_q
                omega
              · rw [fixRawYsE_getD_other Ys (m + 1) rF.target Zs hkj (fun _ h => by omega),
                  List.getD_eq_getElem _ _ hk_len]
                have := hYs_qnorm _ (List.getElem_mem hk_len); nlinarith
        have htrim := qnorm_trimTree_le (v := v) hM_raw
        rw [show raw.length = Ys.length from fixRawYsE_length _ _ _ _] at htrim
        have hfit : 3 + Ys.length + ((s + 1) + 2 * (s + 1) * ((s + 1) * R + 1)) ≤ B ^ 3 := by
          have hB_def : 2 * (s + 1) ≤ B ∧ 2 * R ≤ B ∧ 14 ≤ B := ⟨by omega, by omega, hB_ge⟩
          have h1 : 8 * (s + 1) * (s + 1) * R ≤ B * B * B := by
            have := Nat.mul_le_mul (Nat.mul_le_mul hB_def.1 hB_def.1) hB_def.2.1; linarith
          have h2 : 4 * (s + 1) + 3 ≤ B * B := by
            have := Nat.mul_le_mul hB_def.1 hB_def.2.2; omega
          have h3 : B * B * B = B ^ 3 := by ring
          have h4 : 14 * (B * B) ≤ B * B * B := by
            have := Nat.mul_le_mul_left (B * B) hB_def.2.2; linarith
          have h5 : 2 * (s + 1) * ((s + 1) * R + 1) = 2 * (s + 1) * (s + 1) * R + 2 * (s + 1) := by ring
          have h6 : 4 * (2 * (s + 1) * (s + 1) * R) = 8 * (s + 1) * (s + 1) * R := by ring
          omega
        exact htrim.trans (hfit.trans hB_pow3)
      | var a zs =>
        have hz' := hz; rw [Mem] at hz'; rcases hz' with ⟨ha_lt, hzs_mem⟩
        obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
        have hchild : ∀ k (hk : k < zs.length),
            ∃ r : ResidualE (.tree (v' + 1) Ys) zs[k], qnorm r.target ≤ R := fun k hk =>
          ih (.tree (v' + 1) Ys) hQ zs[k] (hzs_mem zs[k] (List.getElem_mem hk))
            (by have := Val.wt_lt_var (a := a) (List.getElem_mem hk); omega)
        choose rZ hrZ using hchild
        refine ⟨residualVarE hQ hz rZ, ?_⟩
        let Z : ℕ → QO := fun k => if hk : k < zs.length then (rZ k hk).target else .empty
        have hZ_q : ∀ k, qnorm (Z k) ≤ R := fun k => by
          dsimp only [Z]; split_ifs with hk; exact hrZ k hk; rw [qnorm]; exact hR_pos
        have hzs_le_s : zs.length ≤ s := by
          have h1 := Val.length_le_wtL zs
          simp only [Val.wt] at hs; omega
        let raw := varRawYs Ys zs.length Z
        have hM_raw : ∀ Y ∈ raw, qnorm Y ≤ (s + 1) + (2 * (R + 4)) ^ s := by
          intro Y hY
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hY
          simp only [raw, varRawYs, List.getElem_ofFn]
          have hYk : qnorm (Ys.getD k .empty) ≤ s + 1 := by
            by_cases hkl : k < Ys.length
            · rw [List.getD_eq_getElem _ _ hkl]; exact hYs_qnorm _ (List.getElem_mem hkl)
            · rw [List.getD_eq_default _ _ (not_lt.1 hkl), qnorm]; omega
          split_ifs with hkz
          · have h1 := qnorm_smartSum_le (Ys.getD k .empty) (wordsFrom Z 0 k)
            have h2 := qnorm_wordsFrom_le hZ_q 0 k
            have h3 : (2 * (R + 4)) ^ (k + 1) ≤ (2 * (R + 4)) ^ s :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · omega
        have htrim := qnorm_trimTree_le (v := v') hM_raw
        have hraw_len : raw.length ≤ s + 1 := by simp [raw, varRawYs]; omega
        have hpow_le : (2 * (R + 4)) ^ s ≤ B ^ s := Nat.pow_le_pow_left (by omega) s
        have hfit : 3 + raw.length + ((s + 1) + (2 * (R + 4)) ^ s) ≤ B ^ (s + 3) := by
          have h1 : 3 + raw.length + (s + 1) ≤ B := by omega
          have h2 : B + B ^ s ≤ B ^ 2 * B ^ s := by
            have hBs_pos : 1 ≤ B ^ s := Nat.one_le_pow _ _ (by omega)
            have : B ≤ B * B ^ s := Nat.le_mul_of_pos_right B hBs_pos
            nlinarith
          have h3 : B ^ 2 * B ^ s = B ^ (s + 2) := by rw [← pow_add]; congr 1; omega
          have h4 : B ^ (s + 2) ≤ B ^ (s + 3) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact htrim.trans hfit
      | _ => simp [Mem] at hz

/-- Double-exponential upper bound `resBoundE s ≤ 2 ^ (2 ^ ((s + 4) ^ 2))`. -/
theorem resBoundE_le_tower : ∀ s : ℕ, resBoundE s ≤ 2 ^ (2 ^ ((s + 4) ^ 2))
  | 0 => by
    rw [resBoundE]; exact Nat.one_le_pow _ _ (by decide)
  | s + 1 => by
    have ih := resBoundE_le_tower s
    set E := (s + 4) ^ 2
    have hE_ge : 16 ≤ E := by dsimp [E]; rw [sq]; nlinarith
    have h2E_ge : 2 ^ 16 ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hE_ge
    have hs6 : s + 6 ≤ 2 ^ (2 ^ E) := by
      have hlin : ∀ n, n + 6 ≤ 2 ^ (n + 3) := by
        intro n; induction n with
        | zero => decide
        | succ n ihn => rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ]; omega
      have h1 : s + 3 ≤ 2 ^ E := by
        have : s + 3 ≤ E := by dsimp [E]; nlinarith
        exact this.trans (Nat.le_of_lt Nat.lt_two_pow_self)
      exact (hlin s).trans (Nat.pow_le_pow_right (by decide) h1)
    have hbase : 2 * (resBoundE s + s + 6) ≤ 2 ^ (2 ^ (E + 1)) := by
      have h1 : 2 * (resBoundE s + s + 6) ≤ 4 * 2 ^ (2 ^ E) := by omega
      have h2 : 4 * 2 ^ (2 ^ E) = 2 ^ (2 ^ E + 2) := by rw [pow_add]; ring
      have h3 : 2 ^ E + 2 ≤ 2 ^ (E + 1) := by rw [pow_succ]; omega
      exact h1.trans (h2.le.trans (Nat.pow_le_pow_right (by decide) h3))
    have hpow : (2 * (resBoundE s + s + 6)) ^ (s + 3) ≤ 2 ^ ((s + 3) * 2 ^ (E + 1)) := by
      calc (2 * (resBoundE s + s + 6)) ^ (s + 3)
          ≤ (2 ^ (2 ^ (E + 1))) ^ (s + 3) := Nat.pow_le_pow_left hbase (s + 3)
        _ = 2 ^ (2 ^ (E + 1) * (s + 3)) := (pow_mul 2 _ _).symm
        _ = 2 ^ ((s + 3) * 2 ^ (E + 1)) := by rw [Nat.mul_comm]
    have hexp : (s + 3) * 2 ^ (E + 1) ≤ 2 ^ ((s + 1 + 4) ^ 2) := by
      have hlin : ∀ n, n + 3 ≤ 2 ^ (n + 2) := by
        intro n; induction n with
        | zero => decide
        | succ n ihn => rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]; omega
      calc (s + 3) * 2 ^ (E + 1)
          ≤ 2 ^ (s + 2) * 2 ^ (E + 1) := Nat.mul_le_mul_right _ (hlin s)
        _ = 2 ^ (s + 2 + (E + 1)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ ((s + 1 + 4) ^ 2) := Nat.pow_le_pow_right (by decide) (by dsimp [E]; nlinarith)
    rw [resBoundE]
    exact hpow.trans (Nat.pow_le_pow_right (by decide) hexp)

private theorem fgh3_dominates_resBoundE {w : ℕ} (hw : 40 ≤ w) :
    4 * resBoundE (2 * w) + 40 ≤ fgh 3 w := by
  have h1 := resBoundE_le_tower (2 * w)
  have hexp1 : (2 * w + 4) ^ 2 ≤ fgh 2 w := by
    rw [fgh_two]
    have hpow : 5 * w + 16 ≤ 2 ^ w := by
      have hlin : ∀ n, 40 ≤ n → 5 * n + 16 ≤ 2 ^ n := by
        intro n hn; induction n with
        | zero => omega
        | succ n ih =>
          by_cases h40 : n = 39
          · subst h40; decide
          · have := ih (by omega); rw [pow_succ' 2 n]; omega
      exact hlin w hw
    nlinarith
  have h2 : 2 ^ ((2 * w + 4) ^ 2) + 4 ≤ (fgh 2)^[2] w := by
    have hpos : 2 ≤ fgh 2 w := by have := fgh_infl 2 w (by omega); omega
    have hstep : 2 ^ (fgh 2 w) + 4 ≤ fgh 2 (fgh 2 w) := by
      conv_rhs => rw [fgh_two]
      have h4 : 4 ≤ 2 ^ (fgh 2 w) :=
        (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hpos)
      nlinarith
    exact (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hexp1) 4).trans hstep
  have h3 : 4 * resBoundE (2 * w) + 40 ≤ 2 ^ (2 ^ ((2 * w + 4) ^ 2) + 4) := by
    have h40 : 40 ≤ 12 * 2 ^ (2 ^ ((2 * w + 4) ^ 2)) := by
      have : 4 ≤ 2 ^ (2 ^ ((2 * w + 4) ^ 2)) :=
        (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide)
          ((by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by nlinarith))))
      omega
    have h16 : 16 * 2 ^ (2 ^ ((2 * w + 4) ^ 2)) = 2 ^ (2 ^ ((2 * w + 4) ^ 2) + 4) := by
      rw [pow_add]; ring
    omega
  have h4 : 2 ^ (2 ^ ((2 * w + 4) ^ 2) + 4) ≤ (fgh 2)^[3] w := by
    have hpos : 1 ≤ (fgh 2)^[2] w := by
      have h1' := fgh_infl 2 w (by omega)
      have h2' := fgh_infl 2 (fgh 2 w) (by omega)
      change 1 ≤ fgh 2 (fgh 2 w); omega
    calc 2 ^ (2 ^ ((2 * w + 4) ^ 2) + 4)
        ≤ 2 ^ ((fgh 2)^[2] w) := Nat.pow_le_pow_right (by decide) h2
      _ ≤ 2 ^ ((fgh 2)^[2] w) * (fgh 2)^[2] w := Nat.le_mul_of_pos_right _ hpos
      _ = fgh 2 ((fgh 2)^[2] w) := (fgh_two _).symm
      _ = (fgh 2)^[3] w := rfl
  have h5 : (fgh 2)^[3] w ≤ fgh 3 w := by
    rw [fgh_succ]
    have hle_iter : ∀ d m, 2 ≤ m → (fgh 2)^[3] m ≤ (fgh 2)^[3 + d] m := by
      intro d m hm
      have hinfl : ∀ j, m ≤ (fgh 2)^[j] m := by
        intro j; induction j with
        | zero => exact le_rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          have := fgh_infl 2 ((fgh 2)^[j] m) (by omega); omega
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        rw [show (fgh 2)^[3 + (d + 1)] m = fgh 2 ((fgh 2)^[3 + d] m) from by
          rw [show 3 + (d + 1) = (3 + d) + 1 by omega, Function.iterate_succ_apply']]
        have h1' := hinfl (3 + d)
        have h2' := fgh_infl 2 ((fgh 2)^[3 + d] m) (by omega)
        omega
    simpa [show 3 + (w - 3) = w by omega] using hle_iter (w - 3) w (by omega)
  exact h3.trans (h4.trans h5)

/-- **Exact-Order-Type Transfinite Induction under `(G3)` and `(G4)`**:
bounds the length of any `3`-linearly controlled bad sequence in `Q` directly by
`H_{ω^3 · ordE Q + ω^3}(w)` whenever `4 * qnorm Q + 40 ≤ w`. -/
theorem exact_nqo_bad_length_le_of_step {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x)) :
    ∀ (α : Ordinal.{0}) (Q : QO), WFE Q → ordE Q = α →
      ∀ (s : List Val) (w : ℕ),
        4 * qnorm Q + 40 ≤ w →
        (∀ u ∈ s, Mem Q u) →
        (∀ i (hi : i < s.length), s[i].wt ≤ w + 3 * i) →
        BadR (le Q) s →
        w + s.length ≤ hardy fs (ω ^ (3 : Ordinal.{0}) * α + ω ^ (3 : Ordinal.{0})) w := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro Q hQ hord s w hw hmem hwt hbad
    cases s with
    | nil => simpa using le_hardy fs _ w
    | cons z tail =>
      have hz_mem : Mem Q z := hmem z (by simp)
      have hz_wt : z.wt ≤ w := by simpa using hwt 0 (Nat.succ_pos _)
      obtain ⟨r, hr_qnorm⟩ := exists_residualE (2 * w) Q hQ z hz_mem (by omega)
      have hnot : ∀ j (hj : j < tail.length), ¬ le Q z tail[j] := fun j hj =>
        (badR_cons.1 hbad).1 tail[j] (List.getElem_mem hj)
      let tail' : List Val := tail.map r.map
      have hmem' : ∀ u ∈ tail', Mem r.target u := fun u hu => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        exact r.mem tail[j] (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hj))) (hnot j hj)
      have hbad' : BadR (le r.target) tail' := fun a b hab hb => by
        have hb' : b < tail.length := by simpa [tail'] using hb
        have ha' : a < tail.length := hab.trans hb'
        simp only [tail', List.getElem_map]
        intro hle
        exact hbad (a + 1) (b + 1) (Nat.add_lt_add_right hab 1) (by simpa using hb')
          (r.reflect _ _ (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem ha'))) (hnot a ha')
            (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hb'))) (hnot b hb') hle)
      have hα_lt : α < limitOrdinal := hord ▸ ordE_lt_top Q
      have hω3_lt : ω ^ (3 : Ordinal.{0}) < limitOrdinal := finite_power_lt_top 3
      have hmul_lt : ω ^ (3 : Ordinal.{0}) * α < limitOrdinal := by
        have hm := isPrincipal_mul_omega0_opow_opow limitOrdinal
        rw [top_epsilon, top_epsilon] at hm; exact hm hω3_lt hα_lt
      have hblock : hardy fs (ω ^ (3 : Ordinal.{0}) * α + ω ^ (3 : Ordinal.{0})) w =
          hardy fs (ω ^ (3 : Ordinal.{0}) * α) (fgh 3 w) := by
        simpa only [Nat.cast_ofNat] using hadd (d := 3) (α := α) (by simpa using hmul_lt) w
      set y := fgh 3 w
      have hy_ge : 4 * qnorm r.target + 40 ≤ y := by
        have := fgh3_dominates_resBoundE (w := w) (by omega); omega
      have hy_step : w + 3 ≤ y := by
        have h1 : fgh 2 w ≤ y := by
          have h2 : (fgh 2)^[1] w ≤ (fgh 2)^[w] w := by
            have hle_iter : ∀ d m, 2 ≤ m → (fgh 2)^[1] m ≤ (fgh 2)^[1 + d] m := by
              intro d m hm
              have hinfl : ∀ j, m ≤ (fgh 2)^[j] m := by
                intro j; induction j with
                | zero => exact le_rfl
                | succ j ih =>
                  rw [Function.iterate_succ_apply']
                  have := fgh_infl 2 ((fgh 2)^[j] m) (by omega); omega
              induction d with
              | zero => exact le_rfl
              | succ d ih =>
                rw [show (fgh 2)^[1 + (d + 1)] m = fgh 2 ((fgh 2)^[1 + d] m) from by
                  rw [show 1 + (d + 1) = (1 + d) + 1 by omega, Function.iterate_succ_apply']]
                have := hinfl (1 + d)
                have := fgh_infl 2 ((fgh 2)^[1 + d] m) (by omega); omega
            simpa [show 1 + (w - 1) = w by omega] using hle_iter (w - 1) w (by omega)
          simpa [y, fgh_succ] using h2
        have h2 : 2 ^ w * w = fgh 2 w := (fgh_two w).symm
        have h3 : 4 ≤ 2 ^ w := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
        nlinarith
      have hord_lt : ordE r.target < α := hord ▸ r.ord_lt
      have hpad_le : ω ^ (3 : Ordinal.{0}) * ordE r.target + ω ^ (3 : Ordinal.{0}) ≤
          ω ^ (3 : Ordinal.{0}) * α := by
        rw [show ω ^ (3 : Ordinal.{0}) * ordE r.target + ω ^ (3 : Ordinal.{0}) =
          ω ^ (3 : Ordinal.{0}) * (ordE r.target + 1) by rw [mul_add, mul_one]]
        exact mul_le_mul_right (Order.add_one_le_of_lt hord_lt) _
      obtain ⟨w', hw'_ge, hgo⟩ : ∃ w', y ≤ w' ∧
          hardy fs (ω ^ (3 : Ordinal.{0}) * α) y =
            hardy fs (ω ^ (3 : Ordinal.{0}) * ordE r.target + ω ^ (3 : Ordinal.{0})) w' := by
        rcases hpad_le.eq_or_lt with heq | hlt
        · exact ⟨y, le_rfl, by rw [heq]⟩
        · have hnorm_pad : norm (ω ^ (3 : Ordinal.{0}) * ordE r.target + ω ^ (3 : Ordinal.{0})) ≤ y := by
            have hn := norm_omega_pow_mul_add 3 (ordE r.target)
            have h7 : norm (ω ^ (3 : Ordinal.{0})) = 7 := by simpa using norm_omega_pow 3
            have hnq := norm_ordE_le_qnorm r.target
            simp only [Nat.cast_ofNat] at hn
            rw [h7] at hn; omega
          obtain ⟨w', hw', hhit_eq⟩ := hhit hmul_lt hlt hnorm_pad
          exact ⟨w', hw'.le, hhit_eq⟩
      have hwt' : ∀ i (hi : i < tail'.length), tail'[i].wt ≤ w' + 3 * i := fun i hi => by
        have hi' : i < tail.length := by simpa [tail'] using hi
        simp only [tail', List.getElem_map]
        have h1 := r.wt_le tail[i] (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hi'))) (hnot i hi')
        have h2 := hwt (i + 1) (by simpa using hi')
        simp only [List.getElem_cons_succ] at h2
        omega
      have hrec := ih (ordE r.target) hord_lt r.target r.wfe rfl tail' w' (by omega) hmem' hwt' hbad'
      rw [hblock.trans hgo]
      simp only [List.length_cons, List.length_map, tail'] at hrec ⊢
      omega

theorem exact_nqo_bad_length_le_of_goodFS {fs : LimitSteps} (hfs : GoodFS fs) :
    ∀ (α : Ordinal.{0}) (Q : QO), WFE Q → ordE Q = α →
      ∀ (s : List Val) (w : ℕ),
        4 * qnorm Q + 40 ≤ w →
        (∀ u ∈ s, Mem Q u) →
        (∀ i (hi : i < s.length), s[i].wt ≤ w + 3 * i) →
        BadR (le Q) s →
        w + s.length ≤ hardy fs (ω ^ (3 : Ordinal.{0}) * α + ω ^ (3 : Ordinal.{0})) w :=
  exact_nqo_bad_length_le_of_step hfs.hit_norm hfs.add_block

theorem exact_nqo_bad_length_le :
    ∀ (α : Ordinal.{0}) (Q : QO), WFE Q → ordE Q = α →
      ∀ (s : List Val) (w : ℕ),
        4 * qnorm Q + 40 ≤ w →
        (∀ u ∈ s, Mem Q u) →
        (∀ i (hi : i < s.length), s[i].wt ≤ w + 3 * i) →
        BadR (le Q) s →
        w + s.length ≤ hardy semSteps (ω ^ (3 : Ordinal.{0}) * α + ω ^ (3 : Ordinal.{0})) w :=
  exact_nqo_bad_length_le_of_step sem_hit_hardy sem_add_block

end
end TreeLean.Semantic.ExactNQO
