import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Finitary Veblen functions by iterating an operator (feasibility sketch for M4)

`vF Λ g` is the Veblen hierarchy over `g` driven by an operator `Λ` on functions:
`vF Λ g 0 = g`, and for `β ≠ 0`, `vF Λ g β` enumerates the common fixed points of
`Λ (vF Λ g δ)` for `δ < β`. With `Λ = id` this is Mathlib's `veblenWith`.

`lift 0 = id`, `lift (k+1) h = fun ξ ↦ vF (lift k) h ξ 0`. Then
`Phi g [a_k, …, a_1] γ = φ_g(a_k, …, a_1, γ)` (most significant argument first):
`Phi g [] = g`, `Phi g (a :: L) = Phi (vF (lift L.length) g a) L`.
-/

open Ordinal Set

namespace TreeLean

noncomputable section

/-- Veblen hierarchy over `g` driven by the operator `Λ`. -/
def vF (Λ : (Ordinal.{0} → Ordinal.{0}) → Ordinal.{0} → Ordinal.{0})
    (g : Ordinal.{0} → Ordinal.{0}) (β : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  if β = 0 then g else derivFamily fun (⟨δ, _⟩ : Iio β) ↦ Λ (vF Λ g δ)
termination_by β

theorem vF_zero (Λ) (g : Ordinal.{0} → Ordinal.{0}) : vF Λ g 0 = g := by
  rw [vF, if_pos rfl]

theorem vF_of_ne_zero (Λ) (g : Ordinal.{0} → Ordinal.{0}) {β : Ordinal.{0}} (h : β ≠ 0) :
    vF Λ g β = derivFamily fun δ : Iio β ↦ Λ (vF Λ g δ.1) := by
  rw [vF, if_neg h]

/-- With the identity operator this is Mathlib's binary Veblen hierarchy. -/
theorem vF_id (g : Ordinal.{0} → Ordinal.{0}) : ∀ β, vF id g β = veblenWith g β := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β IH =>
  rcases eq_or_ne β 0 with rfl | h
  · rw [vF_zero, veblenWith_zero]
  · rw [vF_of_ne_zero _ _ h, veblenWith_of_ne_zero _ h]
    congr 1; funext δ; exact IH δ.1 δ.2

theorem isNormal_vF_of_ne_zero (Λ) (g : Ordinal.{0} → Ordinal.{0}) {β : Ordinal.{0}}
    (h : β ≠ 0) : Order.IsNormal (vF Λ g β) := by
  rw [vF_of_ne_zero _ _ h]; exact isNormal_derivFamily _

/-- The operators producing one more argument. -/
def lift : ℕ → (Ordinal.{0} → Ordinal.{0}) → Ordinal.{0} → Ordinal.{0}
  | 0 => id
  | k + 1 => fun h ξ => vF (lift k) h ξ 0

/-- `Phi g [a_k, …, a_1] γ = φ_g(a_k, …, a_1, γ)`. -/
def Phi : (Ordinal.{0} → Ordinal.{0}) → List Ordinal.{0} → Ordinal.{0} → Ordinal.{0}
  | g, [] => g
  | g, a :: L => Phi (vF (lift L.length) g a) L

/-- Leading zero arguments can be dropped. -/
theorem Phi_zero_cons (g : Ordinal.{0} → Ordinal.{0}) (L : List Ordinal.{0}) :
    Phi g (0 :: L) = Phi g L := by
  rw [Phi, vF_zero]

/-- Two arguments: Mathlib's `veblenWith`. -/
theorem Phi_single (g : Ordinal.{0} → Ordinal.{0}) (a : Ordinal.{0}) :
    Phi g [a] = veblenWith g a := by
  simp [Phi, lift, vF_id]

/-- Over `ω^·`, two arguments give Mathlib's `veblen`. -/
theorem Phi_single_omega (a γ : Ordinal.{0}) : Phi (fun x => ω ^ x) [a] γ = veblen a γ := by
  rw [Phi_single]; rfl

/-- Three arguments: `φ(β, α, γ) = veblenWith (φ(β, 0, ·)) α γ` with
`φ(β, 0, ·) = vF (lift 1) g β` enumerating the common fixed points of `ξ ↦ φ(δ, ξ, 0)`. -/
theorem Phi_pair (g : Ordinal.{0} → Ordinal.{0}) (β α : Ordinal.{0}) :
    Phi g [β, α] = veblenWith (vF (lift 1) g β) α := by
  simp [Phi, lift, vF_id]

end

end TreeLean

namespace TreeLean

noncomputable section

/-- Sanity check: `φ(1, 0, 0) = Γ₀`, i.e. `Phi (ω^·) [1, 0] 0 = Γ₀`; more generally
`φ(1, 0, γ) = Γ_γ`. -/
theorem Phi_one_zero (γ : Ordinal.{0}) : Phi (fun x => ω ^ x) [1, 0] γ = gamma γ := by
  rw [Phi_pair, veblenWith_zero, vF_of_ne_zero _ _ one_ne_zero]
  have : (fun δ : Iio (1 : Ordinal.{0}) ↦ lift 1 (vF (lift 1) (fun x => ω ^ x) δ.1)) =
      fun _ => fun ξ => veblen ξ 0 := by
    funext δ ξ
    have hδ : δ.1 = 0 := Order.lt_one_iff.1 δ.2
    simp only [hδ, vF_zero, lift, vF_id]; rfl
  have hN : Order.IsNormal (fun ξ : Ordinal.{0} => veblen ξ 0) := isNormal_veblen_zero
  rw [this, gamma, derivFamily_eq_enumOrd (fun _ => hN), deriv_eq_enumOrd hN]
  congr 2
  ext x
  have : Nonempty (Iio (1 : Ordinal.{0})) := ⟨⟨0, Set.mem_Iio.2 zero_lt_one⟩⟩
  simp

end

end TreeLean

namespace TreeLean

noncomputable section

/-! ## Good functions and good operators -/

/-- A normal function that is positive at `0`. -/
def Nf (g : Ordinal.{0} → Ordinal.{0}) : Prop := Order.IsNormal g ∧ 0 < g 0

/-- Operators for which the driven hierarchy behaves like Veblen's. -/
structure GoodOp (Λ : (Ordinal.{0} → Ordinal.{0}) → Ordinal.{0} → Ordinal.{0}) : Prop where
  nf : ∀ g, Nf g → Nf (Λ g)
  mono : ∀ g h, Nf g → Nf h → (∀ x, g x ≤ h x) → ∀ x, Λ g x ≤ Λ h x
  infl : ∀ g, Nf g → ∀ x, g x ≤ Λ g x

theorem goodOp_id : GoodOp id := ⟨fun _ h => h, fun _ _ _ _ h => h, fun _ _ _ => le_rfl⟩

/-- Pointwise larger normal families have pointwise larger derivatives. -/
theorem derivFamily_mono_family {ι : Type*} [Small.{0} ι]
    {f g : ι → Ordinal.{0} → Ordinal.{0}} (Hf : ∀ i, Order.IsNormal (f i))
    (Hg : ∀ i, Order.IsNormal (g i)) (hle : ∀ i x, f i x ≤ g i x) (x : Ordinal.{0}) :
    derivFamily f x ≤ derivFamily g x := by
  rw [derivFamily_eq_enumOrd Hf, derivFamily_eq_enumOrd Hg]
  refine enumOrd_le_of_subset (not_bddAbove_fp_family Hg) (fun y hy => ?_) x
  simp only [Set.mem_iInter, Function.mem_fixedPoints] at hy ⊢
  intro i
  exact le_antisymm ((hle i y).trans (hy i).le) (Hf i).strictMono.le_apply

section Hierarchy

variable {Λ : (Ordinal.{0} → Ordinal.{0}) → Ordinal.{0} → Ordinal.{0}} (hΛ : GoodOp Λ)
  {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g)
include hΛ hg

theorem nf_vF (β : Ordinal.{0}) : Nf (vF Λ g β) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · rwa [vF_zero]
  · refine ⟨isNormal_vF_of_ne_zero Λ g hβ, ?_⟩
    have h0 : (0 : Ordinal.{0}) ∈ Iio β := Set.mem_Iio.2 (pos_iff_ne_zero.2 hβ)
    have hN := hΛ.nf g hg
    have hfp : Λ g (vF Λ g β 0) = vF Λ g β 0 := by
      rw [vF_of_ne_zero _ _ hβ]
      have := derivFamily_fp (f := fun δ : Iio β ↦ Λ (vF Λ g δ.1)) (i := ⟨0, h0⟩)
        (by simpa [vF_zero] using hN.1) 0
      simpa [vF_zero] using this
    rw [← hfp]
    exact hN.2.trans_le (hN.1.monotone (zero_le))

/-- `vF Λ g β` is a fixed point of `Λ (vF Λ g δ)` for `δ < β`. -/
theorem vF_fp {δ β : Ordinal.{0}} (h : δ < β) (x : Ordinal.{0}) :
    Λ (vF Λ g δ) (vF Λ g β x) = vF Λ g β x := by
  rw [vF_of_ne_zero _ _ (pos_of_gt h).ne']
  exact derivFamily_fp (f := fun δ : Iio β ↦ Λ (vF Λ g δ.1)) (i := ⟨δ, h⟩)
    (hΛ.nf _ (nf_vF hΛ hg δ)).1 x

/-- ... and hence of `vF Λ g δ` itself. -/
theorem vF_fp' {δ β : Ordinal.{0}} (h : δ < β) (x : Ordinal.{0}) :
    vF Λ g δ (vF Λ g β x) = vF Λ g β x :=
  le_antisymm ((hΛ.infl _ (nf_vF hΛ hg δ) _).trans (vF_fp hΛ hg h x).le)
    (nf_vF hΛ hg δ).1.strictMono.le_apply

theorem vF_left_mono (x : Ordinal.{0}) : Monotone fun β => vF Λ g β x := by
  intro δ β h
  rcases h.lt_or_eq with h | rfl
  · calc vF Λ g δ x ≤ vF Λ g δ (vF Λ g β x) :=
          (nf_vF hΛ hg δ).1.monotone (nf_vF hΛ hg β).1.strictMono.le_apply
      _ = vF Λ g β x := vF_fp' hΛ hg h x
  · exact le_rfl

theorem vF_zero_strictMono : StrictMono fun β => vF Λ g β 0 := by
  intro δ β h
  calc vF Λ g δ 0 < vF Λ g δ (vF Λ g β 0) := (nf_vF hΛ hg δ).1.strictMono (nf_vF hΛ hg β).2
    _ = vF Λ g β 0 := vF_fp' hΛ hg h 0

theorem isNormal_vF_zero : Order.IsNormal fun β => vF Λ g β 0 := by
  rw [Order.isNormal_iff]
  refine ⟨vF_zero_strictMono hΛ hg, fun o ho a IH => ?_⟩
  rw [vF_of_ne_zero _ _ ho.ne_bot, derivFamily_zero]
  apply nfpFamily_le fun l => ?_
  suffices ∃ b < o, List.foldr (fun δ : Iio o ↦ Λ (vF Λ g δ.1)) 0 l ≤ vF Λ g b 0 by
    obtain ⟨b, hb, hb'⟩ := this
    exact hb'.trans (IH b hb)
  induction l with
  | nil => exact ⟨0, ho.bot_lt, zero_le⟩
  | cons d l IHl =>
    obtain ⟨b, hb, hb'⟩ := IHl
    set b' := Order.succ (max d.1 b)
    have hb'o : b' < o := ho.succ_lt (max_lt d.2 hb)
    have hdb : d.1 < b' := Order.lt_succ_of_le (le_max_left _ _)
    have hbb : b ≤ b' := (le_max_right _ _).trans (Order.le_succ _)
    refine ⟨b', hb'o, ?_⟩
    rw [List.foldr_cons]
    calc Λ (vF Λ g d.1) (List.foldr (fun δ : Iio o ↦ Λ (vF Λ g δ.1)) 0 l)
        ≤ Λ (vF Λ g d.1) (vF Λ g b' 0) :=
          (hΛ.nf _ (nf_vF hΛ hg _)).1.monotone (hb'.trans (vF_left_mono hΛ hg 0 hbb))
      _ = vF Λ g b' 0 := vF_fp hΛ hg hdb 0

end Hierarchy

theorem vF_mono_base {Λ} (hΛ : GoodOp Λ) {g h : Ordinal.{0} → Ordinal.{0}} (hg : Nf g)
    (hh : Nf h) (hgh : ∀ x, g x ≤ h x) : ∀ β x, vF Λ g β x ≤ vF Λ h β x := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β IH =>
  rcases eq_or_ne β 0 with rfl | hβ
  · simpa [vF_zero] using hgh
  · intro x
    rw [vF_of_ne_zero _ _ hβ, vF_of_ne_zero _ _ hβ]
    exact derivFamily_mono_family (f := fun δ : Iio β ↦ Λ (vF Λ g δ.1))
      (g := fun δ : Iio β ↦ Λ (vF Λ h δ.1)) (fun (δ : Iio β) => (hΛ.nf _ (nf_vF hΛ hg δ.1)).1)
      (fun (δ : Iio β) => (hΛ.nf _ (nf_vF hΛ hh δ.1)).1)
      (fun (δ : Iio β) y => hΛ.mono _ _ (nf_vF hΛ hg _) (nf_vF hΛ hh _) (IH δ.1 δ.2) y) x

/-- The operator adding one argument. -/
theorem goodOp_lift_step {Λ} (hΛ : GoodOp Λ) : GoodOp fun h ξ => vF Λ h ξ 0 where
  nf h hh := ⟨isNormal_vF_zero hΛ hh, by simpa [vF_zero] using hh.2⟩
  mono g h hg hh hgh x := vF_mono_base hΛ hg hh hgh x 0
  infl h hh ξ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [vF_zero]
    · have hfp := vF_fp' hΛ hh (pos_iff_ne_zero.2 hξ) 0
      rw [vF_zero] at hfp
      calc h ξ ≤ h (vF Λ h ξ 0) := hh.1.monotone (isNormal_vF_zero hΛ hh).strictMono.le_apply
        _ = vF Λ h ξ 0 := hfp

theorem goodOp_lift : ∀ k, GoodOp (lift k)
  | 0 => goodOp_id
  | k + 1 => goodOp_lift_step (goodOp_lift k)

/-! ## The finitary Veblen function `Phi` -/

theorem nf_Phi : ∀ (L : List Ordinal.{0}) {g : Ordinal.{0} → Ordinal.{0}}, Nf g → Nf (Phi g L)
  | [], _, hg => hg
  | a :: L, g, hg => by rw [Phi]; exact nf_Phi L (nf_vF (goodOp_lift _) hg a)

theorem le_Phi {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) (L : List Ordinal.{0}) (x : Ordinal.{0}) :
    x ≤ Phi g L x := (nf_Phi L hg).1.strictMono.le_apply

theorem Phi_mono_base : ∀ (L : List Ordinal.{0}) {g h : Ordinal.{0} → Ordinal.{0}}, Nf g → Nf h →
    (∀ x, g x ≤ h x) → ∀ x, Phi g L x ≤ Phi h L x
  | [], _, _, _, _, hgh => hgh
  | a :: L, g, h, hg, hh, hgh => by
    rw [Phi, Phi]
    exact Phi_mono_base L (nf_vF (goodOp_lift _) hg a) (nf_vF (goodOp_lift _) hh a)
      (vF_mono_base (goodOp_lift _) hg hh hgh a)

/-- **Monotone in every argument.** -/
theorem Phi_mono {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) {L L' : List Ordinal.{0}}
    (hL : List.Forall₂ (· ≤ ·) L L') {x x' : Ordinal.{0}} (hx : x ≤ x') :
    Phi g L x ≤ Phi g L' x' := by
  induction hL generalizing g with
  | nil => exact hg.1.monotone hx
  | @cons a a' L L' ha hL IH =>
    rw [Phi, Phi, ← hL.length_eq]
    calc Phi (vF (lift L.length) g a) L x ≤ Phi (vF (lift L.length) g a') L x :=
          Phi_mono_base L (nf_vF (goodOp_lift _) hg a) (nf_vF (goodOp_lift _) hg a')
            (fun y => vF_left_mono (goodOp_lift _) hg y ha) x
      _ ≤ Phi (vF (lift L.length) g a') L' x' := IH (nf_vF (goodOp_lift _) hg a')

/-- Leading zeros can be dropped. -/
theorem Phi_replicate_zero (g : Ordinal.{0} → Ordinal.{0}) (L : List Ordinal.{0}) :
    ∀ n, Phi g (List.replicate n 0 ++ L) = Phi g L
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, List.cons_append, Phi_zero_cons, Phi_replicate_zero g L n]

/-- If no application to smaller arguments attains a gap, passing to a
higher finite arity preserves the fixed point. -/
theorem lift_fixed_at_gap {μ : Ordinal.{0}} (hμ : 0 < μ) (k : ℕ)
    (g : Ordinal.{0} → Ordinal.{0}) (hg : Nf g) (hfix : g μ = μ)
    (avoid : ∀ xs : List Ordinal.{0}, xs.length ≤ k → (∀ x ∈ xs, x < μ) →
      ∀ y < μ, Phi g xs y ≠ μ) : lift k g μ = μ := by
  induction k generalizing g with
  | zero => exact hfix
  | succ k ih =>
    let F := vF (lift k) g
    have hF (d) : Nf (F d) := nf_vF (goodOp_lift k) hg d
    have avoidF (d) (hd : d < μ) (xs : List Ordinal.{0}) (hlen : xs.length ≤ k)
        (hxs : ∀ x ∈ xs, x < μ) (y) (hy : y < μ) : Phi (F d) xs y ≠ μ := by
      let zs := List.replicate (k-xs.length) (0 : Ordinal.{0}) ++ xs
      have hl : zs.length = k := by simp [zs]; omega
      have h := avoid (d :: zs) (by simp [hl]) (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hd
        · rcases List.mem_append.1 hx with hx | hx
          · obtain rfl := List.eq_of_mem_replicate hx; exact hμ
          · exact hxs _ hx) y hy
      simpa only [Phi, hl, zs, Phi_replicate_zero, F] using h
    have fixed (d) (hd : d < μ) : F d μ = μ := by
      induction d using WellFoundedLT.induction with
      | ind d rec =>
        rcases eq_or_ne d 0 with rfl | hn
        · simpa [F, vF_zero] using hfix
        have mem : ∃ ξ, derivFamily (fun i : Set.Iio d => lift k (F i.val)) ξ = μ :=
          (fp_iff_derivFamily (fun i : Set.Iio d => ((goodOp_lift k).nf _ (hF i.val)).1)).1
            fun i => ih _ (hF _) (rec i.val i.2 (i.2.trans hd)) (avoidF _ (i.2.trans hd))
        obtain ⟨ξ, hξ⟩ := mem
        have hξ' : F d ξ = μ := by
          simpa only [F, vF_of_ne_zero _ _ hn] using hξ
        have hle : ξ ≤ μ := hξ' ▸ (hF d).1.strictMono.le_apply
        rcases hle.lt_or_eq with h | rfl
        · exact (avoidF d hd [] (by simp) (by simp) ξ h hξ').elim
        · exact hξ'
    change F μ 0 = μ
    apply le_antisymm _ ((goodOp_lift (k+1)).nf _ hg).1.strictMono.le_apply
    change F μ 0 ≤ μ
    rw [show F μ = derivFamily (fun i : Set.Iio μ => lift k (F i.val)) from
      vF_of_ne_zero _ _ hμ.ne', derivFamily_zero]
    exact nfpFamily_le_fp (fun i : Set.Iio μ => ((goodOp_lift k).nf _ (hF i.val)).1.monotone)
      zero_le fun i => (ih _ (hF _) (fixed _ i.2) (avoidF _ i.2)).le

end

end TreeLean

namespace TreeLean

noncomputable section

/-! ## Level bases: `f₀ = ω^·`, `f_{ℓ+1}` enumerates the closure points of level `ℓ` -/

/-- `levelBase (ℓ+1)` enumerates the common fixed points of `ξ ↦ φ_{levelBase ℓ}(ξ, 0^{k+1})`
for all `k`; so `levelBase 1 0` is the small Veblen ordinal and, in the notation of
Rathjen–Weiermann, `levelBase ℓ 0 = ϑ(Ω^ω·ℓ)` for `ℓ ≥ 1` (`Theta.theta_omegaOne_level`). -/
def levelBase : ℕ → Ordinal.{0} → Ordinal.{0}
  | 0 => fun x => ω ^ x
  | ℓ + 1 => derivFamily fun k : ℕ => lift (k + 1) (levelBase ℓ)

theorem nf_opow : Nf fun x : Ordinal.{0} => ω ^ x :=
  ⟨isNormal_opow one_lt_omega0, by simp⟩

theorem nf_levelBase : ∀ ℓ, Nf (levelBase ℓ)
  | 0 => nf_opow
  | ℓ + 1 => by
    have IH := nf_levelBase ℓ
    have hN := (goodOp_lift 1).nf _ IH
    refine ⟨isNormal_derivFamily _, ?_⟩
    have hfp := derivFamily_fp (f := fun k : ℕ => lift (k + 1) (levelBase ℓ)) (i := 0) hN.1 0
    simp only [levelBase] at hfp ⊢
    rw [← hfp]
    exact hN.2.trans_le (hN.1.monotone zero_le)

/-- Level `ℓ + 1` values are closed under level `ℓ`: `φ_{f_ℓ}(f_{ℓ+1} γ, 0^{k+1}) = f_{ℓ+1} γ`. -/
theorem levelBase_fp (ℓ k : ℕ) (γ : Ordinal.{0}) :
    lift (k + 1) (levelBase ℓ) (levelBase (ℓ + 1) γ) = levelBase (ℓ + 1) γ :=
  derivFamily_fp (f := fun k : ℕ => lift (k + 1) (levelBase ℓ)) (i := k)
    ((goodOp_lift (k + 1)).nf _ (nf_levelBase ℓ)).1 γ

theorem lift_two_eq_Phi (g : Ordinal.{0} → Ordinal.{0}) (ξ : Ordinal.{0}) :
    lift 2 g ξ = Phi g [ξ, 0] 0 := by
  simp [Phi, lift, vF_zero]

/-- Sanity check: the first new level lies above `Γ₀ = φ(1, 0, 0)`. -/
theorem gamma_zero_lt_levelBase_one : gamma 0 < levelBase 1 0 := by
  set F : Ordinal.{0} → Ordinal.{0} := lift 2 (levelBase 0)
  have hF : Order.IsNormal F := ((goodOp_lift 2).nf _ (nf_levelBase 0)).1
  have hS : F (levelBase 1 0) = levelBase 1 0 := levelBase_fp 0 1 0
  have hF1 : F 1 = gamma 0 := by
    rw [show F 1 = lift 2 (fun x => ω ^ x) 1 from rfl, lift_two_eq_Phi]; exact Phi_one_zero 0
  have hF0 : F 0 = 1 := by simp [F, lift, vF_zero, levelBase]
  have hΓ : (1 : Ordinal.{0}) < gamma 0 := one_lt_omega0.trans (omega0_lt_gamma 0)
  have h1 : 1 < levelBase 1 0 := by
    rcases lt_trichotomy 1 (levelBase 1 0) with h | h | h
    · exact h
    · rw [← h, hF1] at hS; exact absurd hS hΓ.ne'
    · have h0 : levelBase 1 0 = 0 := Order.lt_one_iff.1 h
      rw [h0, hF0] at hS; exact absurd hS one_ne_zero
  calc gamma 0 = F 1 := hF1.symm
    _ < F (levelBase 1 0) := hF.strictMono h1
    _ = levelBase 1 0 := hS

end

end TreeLean

namespace TreeLean

noncomputable section

/-! ## Closure and comparison -/

/-- Values of `φ_h(W, x)` are values of `h`. -/
theorem Phi_mem_range : ∀ (W : List Ordinal.{0}) {h : Ordinal.{0} → Ordinal.{0}}, Nf h →
    ∀ x, ∃ y, h y = Phi h W x
  | [], h, _, x => ⟨x, rfl⟩
  | w :: W, h, hh, x => by
    rw [Phi]
    obtain ⟨y, hy⟩ := Phi_mem_range W (nf_vF (goodOp_lift _) hh w) x
    rcases eq_or_ne w 0 with rfl | hw
    · rw [vF_zero] at hy ⊢; exact ⟨y, hy⟩
    · refine ⟨vF (lift W.length) h w y, ?_⟩
      rw [← hy]
      have := vF_fp' (goodOp_lift W.length) hh (pos_iff_ne_zero.2 hw) y
      rwa [vF_zero] at this

/-- **Closure.** If `R` is a fixed point of `ξ ↦ φ_h(ξ, 0^{|V|})` (for `V = []`: of `h`), then
`φ_h(V, γ) < R` whenever all arguments are below `R`. -/
theorem Phi_lt_of_fp : ∀ (V : List Ordinal.{0}) {h : Ordinal.{0} → Ordinal.{0}}, Nf h →
    ∀ {R γ : Ordinal.{0}}, lift V.length h R = R → (∀ v ∈ V, v < R) → γ < R → Phi h V γ < R
  | [], h, hh, R, γ, hR, _, hγ => by
    change h R = R at hR
    calc Phi h [] γ = h γ := rfl
      _ < h R := hh.1.strictMono hγ
      _ = R := hR
  | v :: V, h, hh, R, γ, hR, hV, hγ => by
    rw [Phi]
    have hv : v < R := hV v (by simp)
    have hR' : vF (lift V.length) h R 0 = R := hR
    have hfp := vF_fp (goodOp_lift V.length) hh hv 0
    rw [hR'] at hfp
    exact Phi_lt_of_fp V (nf_vF (goodOp_lift _) hh v) hfp (fun w hw => hV w (by simp [hw])) hγ

/-- **Comparison at the first difference.** -/
theorem Phi_lt_Phi_of_lt {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) {u u' : Ordinal.{0}}
    (hu : u < u') {V W : List Ordinal.{0}} (hl : V.length = W.length) {γ γ' : Ordinal.{0}}
    (hV : ∀ v ∈ V, v < Phi g (u' :: W) γ') (hγ : γ < Phi g (u' :: W) γ') :
    Phi g (u :: V) γ < Phi g (u' :: W) γ' := by
  set R := Phi g (u' :: W) γ'
  have hR : ∃ y, vF (lift W.length) g u' y = R := by
    simp only [R, Phi]; exact Phi_mem_range W (nf_vF (goodOp_lift _) hg u') γ'
  obtain ⟨y, hy⟩ := hR
  have hfp : lift V.length (vF (lift V.length) g u) R = R := by
    rw [← hy, hl]; exact vF_fp (goodOp_lift W.length) hg hu y
  rw [Phi]
  exact Phi_lt_of_fp V (nf_vF (goodOp_lift _) hg u) hfp hV hγ

/-- The same after a common prefix. -/
theorem Phi_lt_Phi_of_lt_prefix : ∀ (P : List Ordinal.{0}) {g : Ordinal.{0} → Ordinal.{0}}, Nf g →
    ∀ {u u' : Ordinal.{0}}, u < u' → ∀ {V W : List Ordinal.{0}}, V.length = W.length →
    ∀ {γ γ' : Ordinal.{0}}, (∀ v ∈ V, v < Phi g (P ++ u' :: W) γ') →
      γ < Phi g (P ++ u' :: W) γ' → Phi g (P ++ u :: V) γ < Phi g (P ++ u' :: W) γ'
  | [], g, hg, u, u', hu, V, W, hl, γ, γ', hV, hγ => Phi_lt_Phi_of_lt hg hu hl hV hγ
  | p :: P, g, hg, u, u', hu, V, W, hl, γ, γ', hV, hγ => by
    have hlen : (P ++ u :: V).length = (P ++ u' :: W).length := by simp [hl]
    simp only [List.cons_append, Phi] at hV hγ ⊢
    rw [hlen] at *
    exact Phi_lt_Phi_of_lt_prefix P (nf_vF (goodOp_lift _) hg p) hu hl hV hγ

/-- Strict monotonicity in the last argument. -/
theorem Phi_lt_Phi_last {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) (L : List Ordinal.{0})
    {γ γ' : Ordinal.{0}} (h : γ < γ') : Phi g L γ < Phi g L γ' := (nf_Phi L hg).1.strictMono h

end

end TreeLean
