import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Hessenberg natural sum via Mathlib's `Ordinal.CNF`

Defines the Hessenberg natural sum directly on Mathlib's finitely-supported Cantor normal form
(`Ordinal.CNF.coeff ω` and `Ordinal.CNF.eval ω`):

  `nadd x y := Ordinal.CNF.eval ω (Ordinal.CNF.coeff ω x + Ordinal.CNF.coeff ω y)`

All properties — commutativity, associativity, strict monotonicity, and closure below `ω ^ E` —
follow directly from finite-coefficient arithmetic and the `Finsupp` decomposition at the largest
disagreeing exponent.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-- Every base-`ω` Cantor normal form coefficient is finite (`< ω`). -/
theorem coeff_lt_omega0 (x e : Ordinal.{0}) : CNF.coeff ω x e < ω := by
  by_cases h : e ∈ (CNF.coeff ω x).support
  · rw [CNF.support_coeff, List.mem_toFinset, List.mem_map] at h
    obtain ⟨⟨_, c⟩, hmem, rfl⟩ := h
    rw [CNF.coeff_of_mem_CNF hmem]
    exact CNF.snd_lt one_lt_omega0 hmem
  · rw [Finsupp.notMem_support_iff.1 h]
    exact omega0_pos

theorem finsupp_add_lt_omega0 {f g : Ordinal.{0} →₀ Ordinal.{0}}
    (hf : ∀ e, f e < ω) (hg : ∀ e, g e < ω) (e : Ordinal.{0}) : (f + g) e < ω := by
  rw [Finsupp.add_apply]
  obtain ⟨m, hm⟩ := lt_omega0.1 (hf e)
  obtain ⟨n, hn⟩ := lt_omega0.1 (hg e)
  rw [hm, hn, ← Nat.cast_add]
  exact natCast_lt_omega0 _

private theorem finsupp_add_comm_of_lt_omega0 {f g : Ordinal.{0} →₀ Ordinal.{0}}
    (hf : ∀ e, f e < ω) (hg : ∀ e, g e < ω) : f + g = g + f := by
  ext e
  simp only [Finsupp.add_apply]
  obtain ⟨m, hm⟩ := lt_omega0.1 (hf e)
  obtain ⟨n, hn⟩ := lt_omega0.1 (hg e)
  rw [hm, hn, ← Nat.cast_add, ← Nat.cast_add, add_comm]

/-- Hessenberg natural sum of ordinals, defined via Mathlib's `Ordinal.CNF`. -/
def nadd (x y : Ordinal.{0}) : Ordinal.{0} :=
  CNF.eval ω (CNF.coeff ω x + CNF.coeff ω y)

theorem coeff_nadd (x y : Ordinal.{0}) :
    CNF.coeff ω (nadd x y) = CNF.coeff ω x + CNF.coeff ω y :=
  CNF.coeff_eval one_lt_omega0 (finsupp_add_lt_omega0 (coeff_lt_omega0 x) (coeff_lt_omega0 y))

theorem nadd_comm (x y : Ordinal.{0}) : nadd x y = nadd y x := by
  rw [nadd, nadd, finsupp_add_comm_of_lt_omega0 (coeff_lt_omega0 x) (coeff_lt_omega0 y)]

theorem nadd_assoc (x y z : Ordinal.{0}) : nadd (nadd x y) z = nadd x (nadd y z) := by
  rw [nadd, coeff_nadd, nadd, coeff_nadd, add_assoc]

@[simp] theorem nadd_zero (x : Ordinal.{0}) : nadd x 0 = x := by
  simp [nadd]

@[simp] theorem zero_nadd (x : Ordinal.{0}) : nadd 0 x = x := by
  simp [nadd]

private theorem mem_support_filter_prop {p : Ordinal.{0} → Prop} [DecidablePred p]
    {f : Ordinal.{0} →₀ Ordinal.{0}} {e : Ordinal.{0}}
    (he : e ∈ (f.filter p).support) : p e := by
  by_contra h
  exact Finsupp.mem_support_iff.1 he (by simp [h])

private theorem eval_split_at (f : Ordinal.{0} →₀ Ordinal.{0}) (e₀ : Ordinal.{0}) :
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
    exact mem_support_filter_prop (p := (· < e₀)) he
  · intro e₁ he₁ e₂ he₂
    have h₁ : e₀ < e₁ := mem_support_filter_prop (p := (e₀ < ·)) he₁
    rcases Finset.mem_union.1 (Finsupp.support_add he₂) with h₂ | h₂
    · have : e₂ = e₀ := Finset.mem_singleton.1 (Finsupp.support_single_subset h₂)
      exact this ▸ h₁.le
    · exact ((mem_support_filter_prop (p := (· < e₀)) h₂).trans h₁).le

private theorem eval_lt_of_hi_eq {f g : Ordinal.{0} →₀ Ordinal.{0}} {e₀ : Ordinal.{0}}
    (hf : ∀ e, f e < ω)
    (hhi : f.filter (e₀ < ·) = g.filter (e₀ < ·))
    (hlt : f e₀ < g e₀) :
    CNF.eval ω f < CNF.eval ω g := by
  rw [eval_split_at f e₀, eval_split_at g e₀, hhi, add_assoc, add_assoc, add_lt_add_iff_left]
  have hlo : CNF.eval ω (f.filter (· < e₀)) < ω ^ e₀ :=
    CNF.eval_lt (fun e => by
      by_cases h : e < e₀
      · simpa [Finsupp.filter_apply, h] using hf e
      · simp [h, omega0_pos])
      (fun e he => mem_support_filter_prop (p := (· < e₀)) he)
  have h1 : ω ^ e₀ * f e₀ + CNF.eval ω (f.filter (· < e₀)) < ω ^ e₀ * (f e₀ + 1) := by
    rw [mul_add, mul_one]
    exact (add_lt_add_iff_left _).2 hlo
  have h2 : ω ^ e₀ * (f e₀ + 1) ≤ ω ^ e₀ * g e₀ :=
    mul_le_mul_right (Order.add_one_le_of_lt hlt) _
  exact (h1.trans_le h2).trans_le le_self_add

theorem nadd_lt_right {x y' y : Ordinal.{0}} (h : y' < y) : nadd x y' < nadd x y := by
  set f := CNF.coeff ω x
  set g' := CNF.coeff ω y'
  set g := CNF.coeff ω y
  have hne : g' ≠ g := fun heq => h.ne (CNF.coeff_inj.1 heq)
  let D := (g'.support ∪ g.support).filter (fun e => g' e ≠ g e)
  have hD : D.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne; ext e
    by_contra hne'
    have hmem : e ∈ g'.support ∪ g.support := by
      by_cases h0 : g' e = 0
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.2 (by rwa [h0, eq_comm] at hne'))
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h0)
    have : e ∈ D := Finset.mem_filter.2 ⟨hmem, hne'⟩
    rw [hempty] at this; exact Finset.notMem_empty e this
  let e₀ := D.max' hD
  have he₀_mem : e₀ ∈ D := Finset.max'_mem D hD
  have he₀_ne : g' e₀ ≠ g e₀ := (Finset.mem_filter.1 he₀_mem).2
  have hhi_eq : ∀ e, e₀ < e → g' e = g e := fun e he => by
    by_contra hne'
    have hmem : e ∈ g'.support ∪ g.support := by
      by_cases h0 : g' e = 0
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.2 (by rwa [h0, eq_comm] at hne'))
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h0)
    have := Finset.le_max' D e (Finset.mem_filter.2 ⟨hmem, hne'⟩)
    exact he.not_ge this
  have hhi_g : g'.filter (e₀ < ·) = g.filter (e₀ < ·) := by
    ext e; simp only [Finsupp.filter_apply]; split_ifs with he; exact hhi_eq e he; rfl
  have hlt_e₀ : g' e₀ < g e₀ := by
    rcases lt_trichotomy (g' e₀) (g e₀) with hlt | heq | hgt
    · exact hlt
    · exact absurd heq he₀_ne
    · exfalso
      have hbad := eval_lt_of_hi_eq (coeff_lt_omega0 y) hhi_g.symm hgt
      rw [CNF.eval_coeff, CNF.eval_coeff] at hbad
      exact h.not_gt hbad
  refine eval_lt_of_hi_eq (e₀ := e₀)
      (finsupp_add_lt_omega0 (coeff_lt_omega0 x) (coeff_lt_omega0 y')) ?_ ?_
  · ext e; simp only [Finsupp.filter_apply, Finsupp.add_apply]
    split_ifs with he; rw [hhi_eq e he]; rfl
  · simp only [Finsupp.add_apply]
    exact (add_lt_add_iff_left (f e₀)).2 hlt_e₀

theorem nadd_lt_left {x' x y : Ordinal.{0}} (h : x' < x) : nadd x' y < nadd x y := by
  rw [nadd_comm, nadd_comm x]; exact nadd_lt_right h

theorem le_nadd_left (x y : Ordinal.{0}) : x ≤ nadd x y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hlt : nadd x 0 < nadd x y := nadd_lt_right (pos_iff_ne_zero.2 hy)
    simpa using hlt.le

theorem le_nadd_right (x y : Ordinal.{0}) : y ≤ nadd x y := by
  rw [nadd_comm]; exact le_nadd_left y x

theorem nadd_lt_opow {x y E : Ordinal.{0}} (hx : x < ω ^ E) (hy : y < ω ^ E) :
    nadd x y < ω ^ E := by
  refine CNF.eval_lt (finsupp_add_lt_omega0 (coeff_lt_omega0 x) (coeff_lt_omega0 y)) fun e he => ?_
  by_contra! hge
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h | h
  · exact Finsupp.mem_support_iff.1 h
      (CNF.coeff_eq_zero_of_lt (hx.trans_le ((isNormal_opow one_lt_omega0).monotone hge)))
  · exact Finsupp.mem_support_iff.1 h
      (CNF.coeff_eq_zero_of_lt (hy.trans_le ((isNormal_opow one_lt_omega0).monotone hge)))

end
end TreeLean
