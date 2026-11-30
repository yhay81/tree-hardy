import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Specification: the canonical fundamental sequences below `Γ₀` and the fast-growing hierarchy

Every ordinal `0 < α < Γ₀` has a leading Cantor-normal-form term, `α = ω^e·k + r` with
`0 < k < ω` and `r < ω^e`, and every power `ω^e` is uniquely `φ(a, b)` with `b < φ(a, b)`
(Mathlib's `invVeblen₁ e`, `invVeblen₂ e`; `φ = Ordinal.veblen`). The fundamental sequences
are the textbook ones:

* `(ω^e·k + r)[n] = ω^e·k + r[n]` for `r ≠ 0`, and `(ω^e·k)[n] = ω^e·(k-1) + ω^e[n]`;
* `φ(0,0) = 1` has predecessor `0`; `φ(0, b'+1)[n] = ω^{b'}·(n+1)`; `φ(a, λ)[n] = φ(a, λ[n])`;
* `φ(a'+1, 0)[n] = φ(a', ·)ⁿ(0)` and `φ(a'+1, b'+1)[n] = φ(a', ·)ⁿ(φ(a'+1, b') + 1)`;
* `φ(λ, 0)[n] = φ(λ[n], 0)` and `φ(λ, b'+1)[n] = φ(λ[n], φ(λ, b') + 1)`.

Restricted to `α < ε₀` these are exactly Mathlib's `ONote.fundamentalSequence`
(`ω^{β+1}[n] = ω^β·(n+1)`, `ε₀[n] = ω↑↑n`). The fast-growing hierarchy is
`f_0(n) = n+1`, `f_{β+1}(n) = f_βⁿ(n)`, `f_λ(n) = f_{λ[n]}(n)`.

Only the definitions `fs`, `fgh`, `fghΓ₀` are part of the trusted statement; the lemmas in
this file just prove that the recursion terminates.
-/

open Ordinal

namespace TreeLean

noncomputable section

/-! ## The leading Cantor-normal-form term `ω^e·k + r` -/

/-- Exponent of the leading term. -/
def cnfE (α : Ordinal.{0}) : Ordinal.{0} := log ω α
/-- Coefficient of the leading term. -/
def cnfK (α : Ordinal.{0}) : Ordinal.{0} := α / ω ^ cnfE α
/-- Everything after the leading term. -/
def cnfR (α : Ordinal.{0}) : Ordinal.{0} := α % ω ^ cnfE α

theorem cnf_eq (α : Ordinal.{0}) : ω ^ cnfE α * cnfK α + cnfR α = α := div_add_mod _ _

theorem cnfR_lt {α : Ordinal.{0}} (h : α ≠ 0) : cnfR α < α := mod_opow_log_lt_self ω h

theorem opow_cnfE_lt {α : Ordinal.{0}} (hr : cnfR α = 0) (hk : 1 < cnfK α) :
    ω ^ cnfE α < α := by
  conv_rhs => rw [← cnf_eq α, hr, add_zero]
  conv_lhs => rw [← mul_one (ω ^ cnfE α)]
  exact (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 hk

theorem opow_cnfE_eq {α : Ordinal.{0}} (h : α ≠ 0) (hr : cnfR α = 0) (hk : ¬ 1 < cnfK α) :
    ω ^ cnfE α = α := by
  have hk1 : cnfK α = 1 :=
    le_antisymm (not_lt.1 hk) (Order.one_le_iff_pos.2 (div_opow_log_pos ω h))
  conv_rhs => rw [← cnf_eq α, hr, hk1, add_zero, mul_one]

theorem invVeblen₂_lt_of_eq {α : Ordinal.{0}} (h : ω ^ cnfE α = α) :
    invVeblen₂ (cnfE α) < α := (invVeblen₂_lt _).trans_eq h

theorem invVeblen₁_lt_opow {x : Ordinal.{0}} (hΓ : ω ^ x < Γ₀) : invVeblen₁ x < ω ^ x := by
  have hv : veblen (invVeblen₁ x) (invVeblen₂ x) = ω ^ x := veblen_invVeblen₁_invVeblen₂ x
  have hle : invVeblen₁ x ≤ ω ^ x := hv ▸ left_le_veblen _ _
  refine hle.lt_of_ne fun he => ?_
  have h0 : veblen (invVeblen₁ x) 0 = invVeblen₁ x := by
    refine le_antisymm ?_ (left_le_veblen _ _)
    calc veblen (invVeblen₁ x) 0 ≤ veblen (invVeblen₁ x) (invVeblen₂ x) :=
          veblen_le_veblen_iff_right.2 zero_le
      _ = invVeblen₁ x := hv.trans he.symm
  obtain ⟨y, hy⟩ := mem_range_gamma.2 h0
  have : Γ₀ ≤ ω ^ x := by rw [← he, ← hy]; exact monotone_gamma zero_le
  exact (hΓ.trans_le this).false

theorem invVeblen₁_lt_of_eq {α : Ordinal.{0}} (hΓ : α < Γ₀) (h : ω ^ cnfE α = α) :
    invVeblen₁ (cnfE α) < α := (invVeblen₁_lt_opow (h.symm ▸ hΓ : ω ^ cnfE α < Γ₀)).trans_eq h

/-! ## Fundamental sequences -/

/-- `fs α` is `.inl none` if `α = 0`, `.inl (some β)` if `α = β + 1`, and `.inr f` if `α` is a
limit with fundamental sequence `n ↦ f n`. (For `α ≥ Γ₀` it is the junk value `.inl none`.) -/
def fs (α : Ordinal.{0}) : Option Ordinal.{0} ⊕ (ℕ → Ordinal.{0}) :=
  if h : α = 0 ∨ Γ₀ ≤ α then .inl none else
  have hα : α ≠ 0 := fun e => h (Or.inl e)
  have hΓ : α < Γ₀ := lt_of_not_ge fun e => h (Or.inr e)
  if hr : cnfR α ≠ 0 then
    have := cnfR_lt hα
    match fs (cnfR α) with
    | .inl none => .inl none
    | .inl (some r') => .inl (some (ω ^ cnfE α * cnfK α + r'))
    | .inr f => .inr fun n => ω ^ cnfE α * cnfK α + f n
  else if hk : 1 < cnfK α then
    have := opow_cnfE_lt (not_not.1 hr) hk
    match fs (ω ^ cnfE α) with
    | .inl none => .inl none
    | .inl (some p) => .inl (some (ω ^ cnfE α * (cnfK α - 1) + p))
    | .inr f => .inr fun n => ω ^ cnfE α * (cnfK α - 1) + f n
  else
    -- `α = ω^e = φ(a, b)` with `a = invVeblen₁ e`, `b = invVeblen₂ e`
    have he := opow_cnfE_eq hα (not_not.1 hr) hk
    have := invVeblen₂_lt_of_eq he
    if invVeblen₁ (cnfE α) = 0 then
      match fs (invVeblen₂ (cnfE α)) with
      | .inl none => .inl (some 0)
      | .inl (some b') => .inr fun n => ω ^ b' * (n + 1)
      | .inr g => .inr fun n => ω ^ g n
    else
      have := invVeblen₁_lt_of_eq hΓ he
      match fs (invVeblen₁ (cnfE α)), fs (invVeblen₂ (cnfE α)) with
      | _, .inr g => .inr fun n => veblen (invVeblen₁ (cnfE α)) (g n)
      | .inl (some a'), .inl none => .inr fun n => (fun x => veblen a' x)^[n] 0
      | .inl (some a'), .inl (some b') =>
        .inr fun n => (fun x => veblen a' x)^[n] (veblen (invVeblen₁ (cnfE α)) b' + 1)
      | .inr f, .inl none => .inr fun n => veblen (f n) 0
      | .inr f, .inl (some b') => .inr fun n => veblen (f n) (veblen (invVeblen₁ (cnfE α)) b' + 1)
      | .inl none, .inl _ => .inl none
termination_by α

/-! ### Termination of the hierarchy: fundamental sequences go down -/

theorem add_one_lt_veblen {a x y : Ordinal.{0}} (ha : a ≠ 0) (h : x < veblen a y) :
    x + 1 < veblen a y := by
  obtain ⟨z, hz⟩ := veblen_mem_range_opow a y
  have hP := isPrincipal_add_omega0_opow z
  rw [← hz] at h ⊢
  exact hP h ((one_lt_omega0.trans_le (omega0_le_veblen_of_left_ne_zero y ha)).trans_eq hz.symm)

theorem iterate_veblen_lt {a' a b x : Ordinal.{0}} (ha : a' < a) (hx : x < veblen a b) :
    ∀ n, (fun y => veblen a' y)^[n] x < veblen a b
  | 0 => hx
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨ha, iterate_veblen_lt ha hx n⟩))

/-- Fundamental sequences and predecessors lie below the ordinal. -/
theorem fs_lt (α : Ordinal.{0}) :
    (∀ β, fs α = .inl (some β) → β < α) ∧ (∀ f, fs α = .inr f → ∀ n, f n < α) := by
  induction α using WellFoundedLT.induction with
  | ind α IH =>
  rw [fs]
  split_ifs with h hr hk ha
  · simp
  · have hα : α ≠ 0 := fun e => h (Or.inl e)
    obtain ⟨IH1, IH2⟩ := IH _ (cnfR_lt hα)
    have hα' := cnf_eq α
    split
    · simp
    · rename_i r' hr'
      simp only [Sum.inl.injEq, Option.some.injEq, reduceCtorEq, false_imp_iff, implies_true,
        and_true]
      rintro β rfl
      conv_rhs => rw [← hα']
      exact add_lt_add_right (IH1 r' hr') _
    · rename_i f hf
      simp only [reduceCtorEq, false_imp_iff, implies_true, Sum.inr.injEq, true_and]
      rintro g rfl n
      conv_rhs => rw [← hα']
      exact add_lt_add_right (IH2 f hf n) _
  · have hα : α ≠ 0 := fun e => h (Or.inl e)
    have hr0 : cnfR α = 0 := not_not.1 hr
    obtain ⟨IH1, IH2⟩ := IH _ (opow_cnfE_lt hr0 hk)
    have hkω : cnfK α < ω := div_opow_log_lt α one_lt_omega0
    obtain ⟨m, hm⟩ := lt_omega0.1 hkω
    have hm1 : 1 ≤ m := by
      have : (1 : Ordinal) < m := hm ▸ hk
      exact_mod_cast this.le
    have hsplit : α = ω ^ cnfE α * (cnfK α - 1) + ω ^ cnfE α := by
      conv_lhs => rw [← cnf_eq α, hr0, add_zero]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm1
      have hsub : ((1 + j : ℕ) : Ordinal.{0}) - 1 = (j : Ordinal.{0}) := by
        have := natCast_sub (1 + j) 1
        simp only [Nat.cast_one] at this
        rw [← this]; congr 1; omega
      rw [hm, hsub, ← mul_add_one]
      congr 1
      rw [add_comm 1 j]; push_cast; rfl
    split
    · simp
    · rename_i p hp
      simp only [Sum.inl.injEq, Option.some.injEq, reduceCtorEq, false_imp_iff, implies_true,
        and_true]
      rintro β rfl
      conv_rhs => rw [hsplit]
      exact add_lt_add_right (IH1 p hp) _
    · rename_i f hf
      simp only [reduceCtorEq, false_imp_iff, implies_true, Sum.inr.injEq, true_and]
      rintro g rfl n
      conv_rhs => rw [hsplit]
      exact add_lt_add_right (IH2 f hf n) _
  · -- `α = ω^b`
    have hα : α ≠ 0 := fun e => h (Or.inl e)
    have he := opow_cnfE_eq hα (not_not.1 hr) hk
    obtain ⟨IH1, IH2⟩ := IH _ (invVeblen₂_lt_of_eq he)
    have hb : α = ω ^ invVeblen₂ (cnfE α) := by
      rw [← veblen_zero_apply, ← ha, veblen_invVeblen₁_invVeblen₂, he]
    split
    · simp only [Sum.inl.injEq, Option.some.injEq, reduceCtorEq, false_imp_iff, implies_true,
        and_true]
      rintro β rfl
      exact pos_iff_ne_zero.2 hα
    · rename_i b' hb'
      simp only [reduceCtorEq, false_imp_iff, implies_true, Sum.inr.injEq, true_and]
      rintro g rfl n
      have h1 := IH1 b' hb'
      calc ω ^ b' * (↑n + 1) < ω ^ b' * ω :=
            (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (by
              exact_mod_cast natCast_lt_omega0 (n + 1))
        _ = ω ^ (b' + 1) := (opow_add_one _ _).symm
        _ ≤ ω ^ invVeblen₂ (cnfE α) := opow_le_opow_right omega0_pos (Order.add_one_le_iff.2 h1)
        _ = α := hb.symm
    · rename_i g hg
      simp only [reduceCtorEq, false_imp_iff, implies_true, Sum.inr.injEq, true_and]
      rintro g' rfl n
      exact ((opow_lt_opow_iff_right one_lt_omega0).2 (IH2 g hg n)).trans_eq hb.symm
  · -- `α = φ(a, b)` with `a ≠ 0`
    have hα : α ≠ 0 := fun e => h (Or.inl e)
    have hΓ : α < Γ₀ := lt_of_not_ge fun e => h (Or.inr e)
    have he := opow_cnfE_eq hα (not_not.1 hr) hk
    obtain ⟨IHa1, IHa2⟩ := IH _ (invVeblen₁_lt_of_eq hΓ he)
    obtain ⟨IHb1, IHb2⟩ := IH _ (invVeblen₂_lt_of_eq he)
    have hv : α = veblen (invVeblen₁ (cnfE α)) (invVeblen₂ (cnfE α)) := by
      rw [veblen_invVeblen₁_invVeblen₂, he]
    set a := invVeblen₁ (cnfE α)
    set b := invVeblen₂ (cnfE α)
    split
    · rename_i g hg
      simp only [reduceCtorEq, false_imp_iff, implies_true, Sum.inr.injEq, true_and]
      rintro g' rfl n
      exact (veblen_lt_veblen_iff_right.2 (IHb2 g hg n)).trans_eq hv.symm
    · rename_i a' ha' _
      simp only [reduceCtorEq, false_imp_iff, implies_true, Sum.inr.injEq, true_and]
      rintro g' rfl n
      exact (iterate_veblen_lt (IHa1 a' ha') (veblen_pos) n).trans_eq hv.symm
    · rename_i a' b' ha' hb'
      simp only [reduceCtorEq, false_imp_iff, implies_true, Sum.inr.injEq, true_and]
      rintro g' rfl n
      exact (iterate_veblen_lt (IHa1 a' ha')
        (add_one_lt_veblen ha (veblen_lt_veblen_iff_right.2 (IHb1 b' hb'))) n).trans_eq hv.symm
    · rename_i f hf _
      simp only [reduceCtorEq, false_imp_iff, implies_true, Sum.inr.injEq, true_and]
      rintro g' rfl n
      exact (veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨IHa2 f hf n, veblen_pos⟩))).trans_eq hv.symm
    · rename_i f b' hf hb'
      simp only [reduceCtorEq, false_imp_iff, implies_true, Sum.inr.injEq, true_and]
      rintro g' rfl n
      exact (veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨IHa2 f hf n,
        add_one_lt_veblen ha (veblen_lt_veblen_iff_right.2 (IHb1 b' hb'))⟩))).trans_eq hv.symm
    · simp

theorem fs_lt_some {α β : Ordinal.{0}} (h : fs α = .inl (some β)) : β < α := (fs_lt α).1 β h

theorem fs_lt_inr {α : Ordinal.{0}} {f : ℕ → Ordinal.{0}} (h : fs α = .inr f) (n : ℕ) : f n < α :=
  (fs_lt α).2 f h n

/-! ## The fast-growing hierarchy -/

/-- `f_α` for `α < Γ₀`: `f_0 = succ`, `f_{β+1}(n) = f_βⁿ(n)`, `f_λ(n) = f_{λ[n]}(n)`. -/
def fgh (α : Ordinal.{0}) : ℕ → ℕ :=
  match h : fs α with
  | .inl none => Nat.succ
  | .inl (some β) =>
    have := fs_lt_some h
    fun n => (fgh β)^[n] n
  | .inr f => fun n =>
    have := fs_lt_inr h n
    fgh (f n) n
termination_by α

/-- The diagonal `f_{Γ₀}(n) = f_{Γ₀[n]}(n)` with `Γ₀[0] = 0`, `Γ₀[n+1] = φ(Γ₀[n], 0)`. -/
def fghΓ₀ (n : ℕ) : ℕ := fgh ((fun x => veblen x 0)^[n] 0) n

end

end TreeLean
