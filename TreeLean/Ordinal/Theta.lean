import TreeLean.Ordinal.FinVeblen
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# The collapsing function `ϑ` and the finite Veblen levels

The Rathjen–Weiermann collapsing function: `C(α, β)` is the closure of
`β ∪ {0, Ω}` under `+`, `ξ ↦ ω^ξ` and `ξ ↦ ϑ ξ` for `ξ < α`, and
`ϑ α = min {β | C(α, β) ∩ Ω ⊆ β ∧ α ∈ C(α, β)}`.

The ordinal `Ω` is a parameter: an epsilon number closed under every
`levelBase k`. We show `ϑ(Ω^ω·k) = levelBase k 0` for `k ≥ 1` and
`ϑ(Ω^ω·ω) = ⨆ k, levelBase k 0` (`theta_W_mul`, `theta_W_omega`), and that the first
uncountable ordinal `ω₁` satisfies the assumptions (`goodOmega_omegaOne`), which gives the
unconditional statements `theta_omegaOne_level` and `theta_omegaOne_omega`.

The proof identifies, level by level, the closure points of `ϑ` below
`Ω^ω·j` with the ordinals closed under the finitary Veblen functions over
`levelBase ℓ` for `ℓ < j`.
-/

open Ordinal Order Set

namespace TreeLean.Theta

noncomputable section

variable (Ω : Ordinal.{0})

/-- The sets `C(α, β)`, given the values `θ` of the collapsing function. -/
inductive CC (θ : Ordinal.{0} → Ordinal.{0}) (α β : Ordinal.{0}) : Ordinal.{0} → Prop
  | base {γ : Ordinal.{0}} : γ < β → CC θ α β γ
  | zero : CC θ α β 0
  | omega : CC θ α β Ω
  | add {ξ η : Ordinal.{0}} : CC θ α β ξ → CC θ α β η → CC θ α β (ξ + η)
  | opow {ξ : Ordinal.{0}} : CC θ α β ξ → CC θ α β (ω ^ ξ)
  | theta {ξ : Ordinal.{0}} : CC θ α β ξ → ξ < α → CC θ α β (θ ξ)

/-- The collapsing function `ϑ` relative to `Ω`. -/
def theta (α : Ordinal.{0}) : Ordinal.{0} :=
  sInf {β | (∀ γ, CC Ω (fun ξ => if _h : ξ < α then theta ξ else 0) α β γ → γ < Ω → γ < β) ∧
    CC Ω (fun ξ => if _h : ξ < α then theta ξ else 0) α β α}
termination_by α

/-- The closure of `β ∪ {0, Ω}` under `+` and `ξ ↦ ω^ξ`. -/
inductive DD (β : Ordinal.{0}) : Ordinal.{0} → Prop
  | base {γ : Ordinal.{0}} : γ < β → DD β γ
  | zero : DD β 0
  | omega : DD β Ω
  | add {ξ η : Ordinal.{0}} : DD β ξ → DD β η → DD β (ξ + η)
  | opow {ξ : Ordinal.{0}} : DD β ξ → DD β (ω ^ ξ)

/-- `C(α, β)`. -/
abbrev C (α β : Ordinal.{0}) : Ordinal.{0} → Prop := CC Ω (theta Ω) α β

/-- `β` is a closure point for `α`: `C(α, β) ∩ Ω ⊆ β`. -/
def Cl (α β : Ordinal.{0}) : Prop := ∀ γ, C Ω α β γ → γ < Ω → γ < β

/-- The set whose least element is `ϑ α`. -/
def S (α : Ordinal.{0}) : Set Ordinal.{0} := {β | Cl Ω α β ∧ C Ω α β α}

/-- Assumptions on `Ω`: an epsilon number closed under every level base. -/
structure GoodOmega : Prop where
  opow_eq : ω ^ Ω = Ω
  closed : ∀ (k : ℕ) (δ : Ordinal.{0}), δ < Ω → levelBase k δ < Ω

variable {Ω}

theorem CC.congr {θ θ' : Ordinal.{0} → Ordinal.{0}} {α β γ : Ordinal.{0}}
    (H : ∀ ξ < α, θ ξ = θ' ξ) (h : CC Ω θ α β γ) : CC Ω θ' α β γ := by
  induction h with
  | base h => exact .base h
  | zero => exact .zero
  | omega => exact .omega
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | opow _ ih => exact .opow ih
  | theta _ hξ ih => rw [H _ hξ]; exact .theta ih hξ

variable (Ω) in
theorem theta_eq (α : Ordinal.{0}) : theta Ω α = sInf (S Ω α) := by
  rw [theta]
  have H : ∀ ξ < α, (fun ξ => if _h : ξ < α then theta Ω ξ else 0) ξ = theta Ω ξ :=
    fun ξ hξ => by simp [hξ]
  have H' : ∀ ξ < α, theta Ω ξ = (fun ξ => if _h : ξ < α then theta Ω ξ else 0) ξ :=
    fun ξ hξ => (H ξ hξ).symm
  congr 1
  ext β
  exact ⟨fun h => ⟨fun γ hγ => h.1 γ (hγ.congr H'), h.2.congr H⟩,
    fun h => ⟨fun γ hγ => h.1 γ (hγ.congr H), h.2.congr H'⟩⟩

/-! ## Epsilon numbers -/

theorem eps_pos {β : Ordinal.{0}} (hβ : ω ^ β = β) : 0 < β := hβ ▸ opow_pos _ omega0_pos

theorem eps_principal {β : Ordinal.{0}} (hβ : ω ^ β = β) : IsPrincipal (· + ·) β :=
  hβ ▸ isPrincipal_add_omega0_opow β

theorem eps_one_lt {β : Ordinal.{0}} (hβ : ω ^ β = β) : 1 < β :=
  one_lt_omega0.trans (omega0_lt_of_omega0_opow_eq_self hβ)

theorem eps_limit {β : Ordinal.{0}} (hβ : ω ^ β = β) : IsSuccLimit β :=
  isSuccLimit_of_isPrincipal_add (eps_one_lt hβ) (eps_principal hβ)

theorem add_one_lt_of_limit {β x : Ordinal.{0}} (hl : IsSuccLimit β) (h : x < β) : x + 1 < β := by
  rw [← Order.succ_eq_add_one]; exact hl.succ_lt h

theorem eps_opow_lt {β x : Ordinal.{0}} (hβ : ω ^ β = β) (h : x < β) : ω ^ x < β :=
  calc ω ^ x < ω ^ β := (opow_lt_opow_iff_right one_lt_omega0).2 h
    _ = β := hβ

theorem eps_of_closed {β : Ordinal.{0}} (h0 : 0 < β) (hadd : ∀ x < β, x + 1 < β)
    (hop : ∀ x < β, ω ^ x < β) : ω ^ β = β := by
  have hl : IsSuccLimit β := by
    rw [isSuccLimit_iff, isSuccPrelimit_iff_succ_lt]
    exact ⟨h0.ne', fun x hx => by simpa [Order.succ_eq_add_one] using hadd x hx⟩
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  exact ((isNormal_opow one_lt_omega0).le_iff_forall_le hl).2 fun x hx => (hop x hx).le

/-! ## The sets `DD` and `C` -/

theorem DD.lt {β γ : Ordinal.{0}} (hβ : ω ^ β = β) (h : DD Ω β γ) : γ < Ω → γ < β := by
  induction h with
  | base h => exact fun _ => h
  | zero => exact fun _ => eps_pos hβ
  | omega => exact fun h => absurd h (lt_irrefl _)
  | add _ _ ih1 ih2 =>
    intro h
    exact eps_principal hβ (ih1 (le_self_add.trans_lt h))
      (ih2 (le_add_self.trans_lt h))
  | opow _ ih =>
    intro h
    exact eps_opow_lt hβ (ih ((right_le_opow _ one_lt_omega0).trans_lt h))

theorem DD.toCC {θ : Ordinal.{0} → Ordinal.{0}} {α β γ : Ordinal.{0}} (h : DD Ω β γ) :
    CC Ω θ α β γ := by
  induction h with
  | base h => exact .base h
  | zero => exact .zero
  | omega => exact .omega
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | opow _ ih => exact .opow ih

theorem DD.mono {β β' γ : Ordinal.{0}} (hb : β ≤ β') (h : DD Ω β γ) : DD Ω β' γ := by
  induction h with
  | base h => exact .base (h.trans_le hb)
  | zero => exact .zero
  | omega => exact .omega
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | opow _ ih => exact .opow ih

theorem CC.mono {θ : Ordinal.{0} → Ordinal.{0}} {α α' β β' γ : Ordinal.{0}} (ha : α ≤ α')
    (hb : β ≤ β') (h : CC Ω θ α β γ) : CC Ω θ α' β' γ := by
  induction h with
  | base h => exact .base (h.trans_le hb)
  | zero => exact .zero
  | omega => exact .omega
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | opow _ ih => exact .opow ih
  | theta _ hξ ih => exact .theta ih (hξ.trans_le ha)

theorem Cl.mono {α α' β : Ordinal.{0}} (ha : α ≤ α') (h : Cl Ω α' β) : Cl Ω α β :=
  fun γ hγ hΩ => h γ (hγ.mono ha le_rfl) hΩ

theorem Cl_of_le {α β : Ordinal.{0}} (h : Ω ≤ β) : Cl Ω α β := fun _ _ hγ => hγ.trans_le h

theorem theta_le {ξ : Ordinal.{0}} (h : DD Ω Ω ξ) : theta Ω ξ ≤ Ω := by
  rw [theta_eq]; exact csInf_le' ⟨Cl_of_le le_rfl, h.toCC⟩

theorem Omega_mem_S {ξ : Ordinal.{0}} (h : DD Ω Ω ξ) : Ω ∈ S Ω ξ := ⟨Cl_of_le le_rfl, h.toCC⟩

theorem C_sub_DD {α β γ : Ordinal.{0}} (hβΩ : β ≤ Ω)
    (H : ∀ ξ, DD Ω β ξ → ξ < α → theta Ω ξ < Ω → theta Ω ξ < β) (h : C Ω α β γ) : DD Ω β γ := by
  induction h with
  | base h => exact .base h
  | zero => exact .zero
  | omega => exact .omega
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | opow _ ih => exact .opow ih
  | theta _ hξ ih =>
    rcases (theta_le (ih.mono hβΩ)).lt_or_eq with h | h
    · exact .base (H _ ih hξ h)
    · rw [h]; exact .omega

/-- **Closure points** are the ordinals closed under `ϑ` on arguments generated from them. -/
theorem Cl_iff {α β : Ordinal.{0}} (hβ : ω ^ β = β) (hβΩ : β ≤ Ω) :
    Cl Ω α β ↔ ∀ ξ, DD Ω β ξ → ξ < α → theta Ω ξ < Ω → theta Ω ξ < β :=
  ⟨fun h _ hξ hα hΩ => h _ (.theta hξ.toCC hα) hΩ,
    fun H _ hγ hΩ => (C_sub_DD hβΩ H hγ).lt hβ hΩ⟩

theorem mem_S_iff {α β : Ordinal.{0}} (hβ : ω ^ β = β) (hβΩ : β ≤ Ω) :
    β ∈ S Ω α ↔ (∀ ξ, DD Ω β ξ → ξ < α → theta Ω ξ < Ω → theta Ω ξ < β) ∧ DD Ω β α :=
  ⟨fun h => ⟨(Cl_iff hβ hβΩ).1 h.1, C_sub_DD hβΩ ((Cl_iff hβ hβΩ).1 h.1) h.2⟩,
    fun h => ⟨(Cl_iff hβ hβΩ).2 h.1, h.2.toCC⟩⟩

theorem eps_of_Cl (hΩ : GoodOmega Ω) {α β : Ordinal.{0}} (hβ : β < Ω) (h : Cl Ω α β) :
    ω ^ β = β := by
  have hl := eps_limit hΩ.opow_eq
  refine eps_of_closed (h 0 .zero (eps_pos hΩ.opow_eq)) (fun x hx => ?_) (fun x hx => ?_)
  · have hC : C Ω α β (x + 1) := by simpa using CC.add (.base hx) (.opow .zero)
    exact h _ hC (add_one_lt_of_limit hl (hx.trans hβ))
  · exact h _ (.opow (.base hx)) (eps_opow_lt hΩ.opow_eq (hx.trans hβ))

/-! ## Ordinal arithmetic for base-`Ω` digits -/

theorem add_div_mod_of_lt {P x y : Ordinal.{0}} (hP : IsPrincipal (· + ·) P) (hP0 : P ≠ 0)
    (hy : y < P) : (x + y) / P = x / P ∧ (x + y) % P = x % P + y := by
  have hr : x % P + y < P := hP (mod_lt x hP0) hy
  have he : x + y = P * (x / P) + (x % P + y) := by rw [← add_assoc, div_add_mod]
  rw [he, mul_add_div _ hP0, div_eq_zero_of_lt hr, add_zero, mul_add_mod_self, mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

theorem add_div_mod_of_le {P x y : Ordinal.{0}} (hP : IsPrincipal (· + ·) P) (hP0 : P ≠ 0)
    (hy : P ≤ y) : (x + y) / P = x / P + y / P ∧ (x + y) % P = y % P := by
  have hb : 1 ≤ y / P := by
    exact one_le_iff_pos.2 ((div_pos hP0).2 hy)
  have habs : x % P + P * (y / P) = P * (y / P) := by
    obtain ⟨c, hc⟩ : ∃ c, y / P = 1 + c := ⟨_, (Ordinal.add_sub_cancel_of_le hb).symm⟩
    rw [hc, mul_add, mul_one, ← add_assoc, hP.add_eq_right (mod_lt x hP0)]
  have hs := mod_lt y hP0
  have he : x + y = P * (x / P + y / P) + y % P := by
    calc x + y = (P * (x / P) + x % P) + (P * (y / P) + y % P) := by rw [div_add_mod, div_add_mod]
      _ = P * (x / P) + (x % P + P * (y / P)) + y % P := by simp only [add_assoc]
      _ = _ := by rw [habs, mul_add]
  rw [he, mul_add_div _ hP0, div_eq_zero_of_lt hs, add_zero, mul_add_mod_self, mod_eq_of_lt hs]
  exact ⟨rfl, rfl⟩

/-! ## Veblen side -/

theorem fp_of_lt {F : Ordinal.{0} → Ordinal.{0}} (hF : Order.IsNormal F) {R : Ordinal.{0}}
    (hl : IsSuccLimit R) (H : ∀ y < R, F y < R) : F R = R :=
  le_antisymm ((hF.le_iff_forall_le hl).2 fun y hy => (H y hy).le) hF.strictMono.le_apply

theorem fp_of_lift_fp {h : Ordinal.{0} → Ordinal.{0}} (hh : Nf h) {k : ℕ} {R : Ordinal.{0}}
    (H : lift k h R = R) : h R = R :=
  le_antisymm (((goodOp_lift k).infl h hh R).trans_eq H) hh.1.strictMono.le_apply

theorem apply_le_Phi : ∀ (L : List Ordinal.{0}) {g : Ordinal.{0} → Ordinal.{0}}, Nf g →
    ∀ x, g x ≤ Phi g L x
  | [], _, _, _ => le_rfl
  | v :: L, g, hg, x => by
    rw [Phi]
    calc g x = vF (lift L.length) g 0 x := by rw [vF_zero]
      _ ≤ vF (lift L.length) g v x := vF_left_mono (goodOp_lift _) hg x zero_le
      _ ≤ _ := apply_le_Phi L (nf_vF (goodOp_lift _) hg v) x

theorem le_Phi_of_mem : ∀ (L : List Ordinal.{0}) {g : Ordinal.{0} → Ordinal.{0}}, Nf g →
    ∀ {a : Ordinal.{0}} (x : Ordinal.{0}), a ∈ L → a ≤ Phi g L x
  | [], _, _, _, _, h => by simp at h
  | v :: L, g, hg, a, x, h => by
    rw [Phi]
    rcases List.mem_cons.1 h with rfl | h
    · calc a ≤ vF (lift L.length) g a 0 := (vF_zero_strictMono (goodOp_lift _) hg).le_apply
        _ ≤ vF (lift L.length) g a x := (nf_vF (goodOp_lift _) hg a).1.monotone zero_le
        _ ≤ _ := apply_le_Phi L (nf_vF (goodOp_lift _) hg a) x
    · exact le_Phi_of_mem L (nf_vF (goodOp_lift _) hg v) x h

/-- Values with leading argument `1` are fixed points of the base. -/
theorem Phi_one_fp {h : Ordinal.{0} → Ordinal.{0}} (hh : Nf h) (L : List Ordinal.{0})
    (x : Ordinal.{0}) : h (Phi h (1 :: L) x) = Phi h (1 :: L) x := by
  rw [Phi]
  obtain ⟨y, hy⟩ := Phi_mem_range L (nf_vF (goodOp_lift L.length) hh 1) x
  rw [← hy]
  have := vF_fp (goodOp_lift L.length) hh zero_lt_one y
  rw [vF_zero] at this
  exact fp_of_lift_fp hh this

/-- `β` is closed under the Veblen functions of the levels below `j`. -/
def Closed (j : ℕ) (β : Ordinal.{0}) : Prop :=
  ω ^ β = β ∧ ∀ ℓ < j, ∀ k, lift k (levelBase ℓ) β = β

/-- Values of `levelBase ℓ` are fixed points of every Veblen function of a lower level. -/
theorem levelBase_range_fp : ∀ (ℓ : ℕ) (x : Ordinal.{0}), ∀ ℓ' < ℓ, ∀ k,
    lift k (levelBase ℓ') (levelBase ℓ x) = levelBase ℓ x
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | ℓ + 1, x, ℓ', hℓ', k => by
    have h1 : levelBase ℓ (levelBase (ℓ + 1) x) = levelBase (ℓ + 1) x :=
      fp_of_lift_fp (nf_levelBase ℓ) (levelBase_fp ℓ 0 x)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hℓ' with h | rfl
    · rw [← h1]; exact levelBase_range_fp ℓ _ ℓ' h k
    · rcases k with _ | k
      · exact h1
      · exact levelBase_fp ℓ' k x

theorem closed_levelBase {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Ordinal.{0}) : Closed ℓ (levelBase ℓ x) :=
  ⟨levelBase_range_fp ℓ x 0 hℓ 0, levelBase_range_fp ℓ x⟩

theorem closed_of_fp : ∀ (ℓ : ℕ) {R : Ordinal.{0}}, levelBase ℓ R = R → Closed ℓ R
  | 0, _, h => ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | ℓ + 1, R, h => h ▸ closed_levelBase (by omega) R

theorem Closed.mono {j j' : ℕ} {R : Ordinal.{0}} (hj : j ≤ j') (h : Closed j' R) : Closed j R :=
  ⟨h.1, fun ℓ hℓ => h.2 ℓ (hℓ.trans_le hj)⟩

theorem Closed.range : ∀ {j : ℕ} {R : Ordinal.{0}}, Closed j R → ∃ x, levelBase j x = R
  | 0, R, h => ⟨R, h.1⟩
  | j + 1, R, h => by
    have := (fp_iff_derivFamily (f := fun k : ℕ => lift (k + 1) (levelBase j))
      fun k => ((goodOp_lift (k + 1)).nf _ (nf_levelBase j)).1).1 fun k => h.2 j (by omega) (k + 1)
    simpa only [levelBase] using this

theorem Closed.levelBase_le {j : ℕ} {R : Ordinal.{0}} (h : Closed j R) : levelBase j 0 ≤ R := by
  obtain ⟨x, rfl⟩ := h.range; exact (nf_levelBase j).1.monotone zero_le

theorem Phi_lt_of_closed {g : Ordinal.{0} → Ordinal.{0}} (hg : Nf g) {R : Ordinal.{0}}
    (h : ∀ k, lift k g R = R) {V : List Ordinal.{0}} {γ : Ordinal.{0}} (hV : ∀ v ∈ V, v < R)
    (hγ : γ < R) : Phi g V γ < R :=
  Phi_lt_of_fp V hg (h V.length) hV hγ

theorem levelBase_zero_le_succ (m : ℕ) : levelBase m 0 ≤ levelBase (m + 1) 0 := by
  rw [← levelBase_range_fp (m + 1) 0 m (by omega) 0]
  exact (nf_levelBase m).1.monotone zero_le

theorem levelBase_zero_mono : Monotone fun m => levelBase m 0 :=
  monotone_nat_of_le_succ levelBase_zero_le_succ

section Digits

variable (hΩ : GoodOmega Ω)
include hΩ

theorem Omega_pos : 0 < Ω := eps_pos hΩ.opow_eq
theorem one_lt_Omega : 1 < Ω := eps_one_lt hΩ.opow_eq
theorem Omega_limit : IsSuccLimit Ω := eps_limit hΩ.opow_eq

theorem pow_pos' (k : ℕ) : 0 < Ω ^ k := by
  rw [← opow_natCast]; exact opow_pos _ (Omega_pos hΩ)

theorem pow_ne_zero' (k : ℕ) : Ω ^ k ≠ 0 := (pow_pos' hΩ k).ne'

theorem pow_eq_opow (k : ℕ) : Ω ^ k = ω ^ (Ω * k) := by
  rw [opow_mul, hΩ.opow_eq, opow_natCast]

theorem pow_principal (k : ℕ) : IsPrincipal (· + ·) (Ω ^ k) := by
  rw [pow_eq_opow hΩ]; exact isPrincipal_add_omega0_opow _

theorem pow_le_pow' {k m : ℕ} (h : k ≤ m) : Ω ^ k ≤ Ω ^ m := by
  rw [← opow_natCast, ← opow_natCast]; exact opow_le_opow_right (Omega_pos hΩ) (by exact_mod_cast h)

theorem pow_lt_pow' {k m : ℕ} (h : k < m) : Ω ^ k < Ω ^ m := by
  rw [← opow_natCast, ← opow_natCast]
  exact (opow_lt_opow_iff_right (one_lt_Omega hΩ)).2 (by exact_mod_cast h)

theorem one_lt_pow' {k : ℕ} (hk : 1 ≤ k) : 1 < Ω ^ k :=
  (pow_zero Ω) ▸ pow_lt_pow' hΩ (by omega)

theorem pow_lt_W (n : ℕ) : Ω ^ n < Ω ^ ω := by
  rw [← opow_natCast]; exact (opow_lt_opow_iff_right (one_lt_Omega hΩ)).2 (natCast_lt_omega0 n)

omit hΩ in
theorem pow_mul_W (k : ℕ) : Ω ^ k * Ω ^ ω = Ω ^ ω := by
  rw [← opow_natCast, ← opow_add, natCast_add_omega0]

theorem W_ne_zero : Ω ^ ω ≠ 0 := (opow_pos _ (Omega_pos hΩ)).ne'

theorem exists_lt_pow_of_lt_W {η : Ordinal.{0}} (h : η < Ω ^ ω) : ∃ n : ℕ, η < Ω ^ (n + 1) := by
  obtain ⟨c, hc, hη⟩ := (lt_opow_of_isSuccLimit (Omega_pos hΩ).ne' isSuccLimit_omega0).1 h
  obtain ⟨k, rfl⟩ := lt_omega0.1 hc
  rw [opow_natCast] at hη
  exact ⟨k, hη.trans_le (pow_le_pow' hΩ (by omega))⟩

variable (Ω) in
omit hΩ in
/-- The base-`Ω` digit at position `m`. -/
def dig (m : ℕ) (x : Ordinal.{0}) : Ordinal.{0} := x % Ω ^ (m + 1) / Ω ^ m

variable (Ω) in
omit hΩ in
/-- The digits at positions `n, …, 1`, most significant first. -/
def digs : ℕ → Ordinal.{0} → List Ordinal.{0}
  | 0, _ => []
  | n + 1, x => dig Ω (n + 1) x :: digs n x

omit hΩ in
theorem digs_length (n : ℕ) (x : Ordinal.{0}) : (digs Ω n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digs, ih]

omit hΩ in
theorem mem_digs {n : ℕ} {x v : Ordinal.{0}} (h : v ∈ digs Ω n x) :
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ v = dig Ω m x := by
  induction n with
  | zero => simp [digs] at h
  | succ n ih =>
    simp only [digs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨n + 1, by omega, le_rfl, rfl⟩
    · obtain ⟨m, h1, h2, h3⟩ := ih h; exact ⟨m, h1, by omega, h3⟩

omit hΩ in
theorem digs_congr {n : ℕ} {x y : Ordinal.{0}}
    (h : ∀ m, 1 ≤ m → m ≤ n → dig Ω m x = dig Ω m y) : digs Ω n x = digs Ω n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [digs]
    rw [h (n + 1) (by omega) le_rfl, ih fun m h1 h2 => h m h1 (by omega)]

omit hΩ in
theorem dig_zero (x : Ordinal.{0}) : dig Ω 0 x = x % Ω := by simp [dig]

theorem dig_lt (m : ℕ) (x : Ordinal.{0}) : dig Ω m x < Ω := by
  have h := mod_lt x (pow_ne_zero' hΩ (m + 1))
  rw [pow_succ, lt_mul_iff_div_lt (pow_ne_zero' hΩ m)] at h
  exact h

omit hΩ in
theorem dig_of_lt_succ {m : ℕ} {x : Ordinal.{0}} (h : x < Ω ^ (m + 1)) :
    dig Ω m x = x / Ω ^ m := by rw [dig, mod_eq_of_lt h]

theorem dig_eq_zero_of_lt {m : ℕ} {x : Ordinal.{0}} (h : x < Ω ^ m) : dig Ω m x = 0 := by
  rw [dig_of_lt_succ (h.trans_le (pow_le_pow' hΩ (by omega))), div_eq_zero_of_lt h]

omit hΩ in
theorem dig_mod {m k : ℕ} (h : m < k) (x : Ordinal.{0}) : dig Ω m (x % Ω ^ k) = dig Ω m x := by
  have hd : Ω ^ (m + 1) ∣ Ω ^ k := ⟨Ω ^ (k - (m + 1)), by rw [← pow_add]; congr 1; omega⟩
  rw [dig, dig, mod_mod_of_dvd _ hd]

omit hΩ in
theorem dig_mul_add {m k : ℕ} (h : m < k) (a x : Ordinal.{0}) :
    dig Ω m (Ω ^ k * a + x) = dig Ω m x := by
  have he : Ω ^ k * a = Ω ^ (m + 1) * (Ω ^ (k - (m + 1)) * a) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [dig, dig, he, mul_add_mod_self]

omit hΩ in
theorem lt_pow_succ_of {k : ℕ} {a x : Ordinal.{0}} (ha : a < Ω) (hx : x < Ω ^ k) :
    Ω ^ k * a + x < Ω ^ (k + 1) :=
  calc Ω ^ k * a + x < Ω ^ k * a + Ω ^ k := (add_lt_add_iff_left _).2 hx
    _ = Ω ^ k * succ a := (mul_succ _ _).symm
    _ ≤ Ω ^ k * Ω := mul_le_mul_right (Order.succ_le_of_lt ha) _
    _ = Ω ^ (k + 1) := (pow_succ _ _).symm

theorem dig_top {k : ℕ} {a x : Ordinal.{0}} (ha : a < Ω) (hx : x < Ω ^ k) :
    dig Ω k (Ω ^ k * a + x) = a := by
  rw [dig_of_lt_succ (lt_pow_succ_of ha hx), mul_add_div _ (pow_ne_zero' hΩ k),
    div_eq_zero_of_lt hx, add_zero]

theorem dig_above {k m : ℕ} (h : k < m) {a x : Ordinal.{0}} (ha : a < Ω) (hx : x < Ω ^ k) :
    dig Ω m (Ω ^ k * a + x) = 0 :=
  dig_eq_zero_of_lt hΩ ((lt_pow_succ_of ha hx).trans_le (pow_le_pow' hΩ h))

omit hΩ in
@[simp] theorem dig_zero_arg (m : ℕ) : dig Ω m 0 = 0 := by simp [dig]

theorem dig_add_one (m : ℕ) (x : Ordinal.{0}) :
    dig Ω (m + 1) (x + 1) = dig Ω (m + 1) x := by
  have h1 := (add_div_mod_of_lt (x := x) (pow_principal hΩ (m + 2)) (pow_ne_zero' hΩ _)
    (one_lt_pow' hΩ (by omega))).2
  rw [dig, dig, h1, (add_div_mod_of_lt (pow_principal hΩ (m + 1)) (pow_ne_zero' hΩ _)
    (one_lt_pow' hΩ (by omega))).1]

theorem dig_zero_add_one (x : Ordinal.{0}) : dig Ω 0 (x + 1) = dig Ω 0 x + 1 := by
  rw [dig_zero, dig_zero, (add_div_mod_of_lt (pow_one Ω ▸ pow_principal hΩ 1)
    (Omega_pos hΩ).ne' (one_lt_Omega hΩ)).2]

theorem digs_add_one (n : ℕ) (x : Ordinal.{0}) : digs Ω n (x + 1) = digs Ω n x :=
  digs_congr fun m h1 _ => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact dig_add_one hΩ m x

/-- Digits of a member of `DD β` lie below `β`. -/
theorem dig_lt_of_DD {β ξ : Ordinal.{0}} (hβ : ω ^ β = β) (hβΩ : β ≤ Ω) (h : DD Ω β ξ) :
    ∀ m, dig Ω m ξ < β := by
  induction h with
  | @base γ hγ =>
    intro m
    have hγΩ := hγ.trans_le hβΩ
    rcases m with _ | m
    · rw [dig_zero, mod_eq_of_lt hγΩ]; exact hγ
    · rw [dig_eq_zero_of_lt hΩ (hγΩ.trans_le ((pow_one Ω).symm.trans_le (pow_le_pow' hΩ (by omega))))]
      exact eps_pos hβ
  | zero => intro m; rw [dig_zero_arg]; exact eps_pos hβ
  | omega =>
    intro m
    have key : dig Ω m Ω = dig Ω m (Ω ^ 1 * 1 + 0) := by rw [pow_one, mul_one, add_zero]
    rw [key]
    rcases lt_trichotomy m 1 with h | rfl | h
    · rw [dig_mul_add h, dig_zero_arg]; exact eps_pos hβ
    · rw [dig_top hΩ (one_lt_Omega hΩ) (pow_pos' hΩ 1)]; exact eps_one_lt hβ
    · rw [dig_above hΩ h (one_lt_Omega hΩ) (pow_pos' hΩ 1)]; exact eps_pos hβ
  | @add ξ η _ _ ih1 ih2 =>
    intro m
    have hP := pow_principal hΩ (m + 1)
    have hP0 := pow_ne_zero' hΩ (m + 1)
    by_cases hη : Ω ^ (m + 1) ≤ η
    · rw [dig, (add_div_mod_of_le hP hP0 hη).2]; exact ih2 m
    · push Not at hη
      rw [dig, (add_div_mod_of_lt hP hP0 hη).2]
      have hQ := pow_principal hΩ m
      have hQ0 := pow_ne_zero' hΩ m
      by_cases hη' : Ω ^ m ≤ η
      · rw [(add_div_mod_of_le hQ hQ0 hη').1]
        have h2 := ih2 m
        rw [dig_of_lt_succ hη] at h2
        exact eps_principal hβ (ih1 m) h2
      · push Not at hη'
        rw [(add_div_mod_of_lt hQ hQ0 hη').1]; exact ih1 m
  | @opow ξ _ ih =>
    intro m
    by_cases hξ : ξ < Ω * ω
    · obtain ⟨k, hk⟩ := lt_omega0.1 ((lt_mul_iff_div_lt (Omega_pos hΩ).ne').1 hξ)
      have hs : ξ % Ω < Ω := mod_lt _ (Omega_pos hΩ).ne'
      have hsβ : ξ % Ω < β := by have := ih 0; rwa [dig_zero] at this
      have he : ω ^ ξ = Ω ^ k * ω ^ (ξ % Ω) + 0 := by
        conv_lhs => rw [← div_add_mod ξ Ω]
        rw [opow_add, hk, ← pow_eq_opow hΩ, add_zero]
      have ha : ω ^ (ξ % Ω) < Ω := eps_opow_lt hΩ.opow_eq hs
      rw [he]
      rcases lt_trichotomy m k with h | rfl | h
      · rw [dig_mul_add h, dig_zero_arg]; exact eps_pos hβ
      · rw [dig_top hΩ ha (pow_pos' hΩ m)]; exact eps_opow_lt hβ hsβ
      · rw [dig_above hΩ h ha (pow_pos' hΩ k)]; exact eps_pos hβ
    · push Not at hξ
      have he : ω ^ ξ = Ω ^ (m + 1) * (Ω ^ ω * ω ^ (ξ - Ω * ω)) := by
        have hW : Ω ^ ω = ω ^ (Ω * ω) := by rw [opow_mul, hΩ.opow_eq]
        rw [← mul_assoc, pow_mul_W, hW, ← opow_add, Ordinal.add_sub_cancel_of_le hξ]
      rw [dig, he, mul_mod, zero_div]; exact eps_pos hβ

/-! ### Generating ordinals in `DD` -/

omit hΩ in
theorem DD.mul_nat {β x : Ordinal.{0}} (h : DD Ω β x) : ∀ n : ℕ, DD Ω β (x * n)
  | 0 => by simpa using DD.zero
  | n + 1 => by rw [Nat.cast_succ, mul_add, mul_one]; exact .add (h.mul_nat n) h

omit hΩ in
theorem DD.one {β : Ordinal.{0}} : DD Ω β 1 := by simpa using (DD.zero (Ω := Ω) (β := β)).opow

omit hΩ in
theorem DD.opow_mul {β y : Ordinal.{0}} (hy : DD Ω β y) : ∀ a < β, DD Ω β (ω ^ y * a) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a IH =>
  intro ha
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using DD.zero
  · obtain ⟨k, hk⟩ := lt_omega0.1 (div_opow_log_lt a one_lt_omega0)
    have hr := mod_opow_log_lt_self ω ha0
    have he : ω ^ y * a = ω ^ (y + log ω a) * k + ω ^ y * (a % ω ^ log ω a) := by
      conv_lhs => rw [← div_add_mod a (ω ^ log ω a)]
      rw [mul_add, ← mul_assoc, ← opow_add, hk]
    rw [he]
    exact .add ((DD.opow (.add hy (.base ((log_le_self _ _).trans_lt ha)))).mul_nat k)
      (IH _ hr (hr.trans ha))

theorem DD.pow_mul {β a : Ordinal.{0}} (k : ℕ) (ha : a < β) : DD Ω β (Ω ^ k * a) := by
  rw [pow_eq_opow hΩ]; exact (DD.omega.mul_nat k).opow_mul _ ha

theorem W_eq_opow : Ω ^ ω = ω ^ (Ω * ω) := by rw [opow_mul, hΩ.opow_eq]

theorem Omega_mul_omega : Ω * ω = ω ^ (Ω + 1) := by rw [opow_add, opow_one, hΩ.opow_eq]

theorem DD.W {β : Ordinal.{0}} : DD Ω β (Ω ^ ω) := by
  rw [W_eq_opow hΩ, Omega_mul_omega hΩ]; exact .opow (.opow (.add .omega .one))

theorem DD.W_mul {β : Ordinal.{0}} (i : ℕ) : DD Ω β (Ω ^ ω * i) := (DD.W hΩ).mul_nat i

theorem W_mul_omega : Ω ^ ω * ω = ω ^ (Ω * ω + 1) := by
  rw [opow_add, opow_one, W_eq_opow hΩ]

theorem DD.W_omega {β : Ordinal.{0}} : DD Ω β (Ω ^ ω * ω) := by
  rw [W_mul_omega hΩ, Omega_mul_omega hΩ]; exact .opow (.add (.opow (.add .omega .one)) .one)

/-- An ordinal below `Ω^(n+1)` whose digits lie below `β` is in `DD β`. -/
theorem DD.of_digs {β : Ordinal.{0}} : ∀ (n : ℕ) {η : Ordinal.{0}}, η < Ω ^ (n + 1) →
    (∀ m ≤ n, dig Ω m η < β) → DD Ω β η
  | 0, η, hη, hd => by
    have h := hd 0 le_rfl
    rw [dig_zero, mod_eq_of_lt (by simpa using hη)] at h
    exact .base h
  | n + 1, η, hη, hd => by
    rw [← div_add_mod η (Ω ^ (n + 1))]
    have h1 := hd (n + 1) le_rfl
    rw [dig_of_lt_succ hη] at h1
    refine .add (DD.pow_mul hΩ _ h1) (DD.of_digs n (mod_lt _ (pow_ne_zero' hΩ _)) fun m hm => ?_)
    rw [dig_mod (by omega)]; exact hd m (by omega)

/-! ### Splitting at multiples of `Ω^ω` -/

omit hΩ in
theorem dig_W_mul_add (m i : ℕ) (η : Ordinal.{0}) : dig Ω m (Ω ^ ω * i + η) = dig Ω m η := by
  rw [dig, dig, ← pow_mul_W (m + 1), mul_assoc, mul_add_mod_self]

omit hΩ in
theorem W_mul_add_lt_succ {i : ℕ} {η : Ordinal.{0}} (h : η < Ω ^ ω) :
    Ω ^ ω * i + η < Ω ^ ω * ↑(i + 1) := by
  rw [Nat.cast_succ, mul_add, mul_one]; exact (add_lt_add_iff_left _).2 h

omit hΩ in
theorem W_mul_add_lt {i j : ℕ} {η : Ordinal.{0}} (h : η < Ω ^ ω) (hij : i < j) :
    Ω ^ ω * i + η < Ω ^ ω * j :=
  (W_mul_add_lt_succ h).trans_le (mul_le_mul_right (by exact_mod_cast hij) _)

omit hΩ in
theorem W_mul_add_lt_omega {i : ℕ} {η : Ordinal.{0}} (h : η < Ω ^ ω) :
    Ω ^ ω * i + η < Ω ^ ω * ω :=
  (W_mul_add_lt_succ h).trans_le (mul_le_mul_right (natCast_lt_omega0 _).le _)

theorem exists_decomp {ξ : Ordinal.{0}} (h : ξ < Ω ^ ω * ω) :
    ∃ (i : ℕ) (η : Ordinal.{0}), η < Ω ^ ω ∧ ξ = Ω ^ ω * i + η := by
  obtain ⟨i, hi⟩ := lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero hΩ)).1 h)
  exact ⟨i, ξ % Ω ^ ω, mod_lt _ (W_ne_zero hΩ), by rw [← hi, div_add_mod]⟩

omit hΩ in
theorem lt_decomp {i i' : ℕ} {η η' : Ordinal.{0}} (hη : η < Ω ^ ω)
    (h : Ω ^ ω * i' + η' < Ω ^ ω * i + η) : i' < i ∨ (i' = i ∧ η' < η) := by
  rcases lt_trichotomy i' i with h' | rfl | h'
  · exact .inl h'
  · exact .inr ⟨rfl, (add_lt_add_iff_left _).1 h⟩
  · exact absurd ((W_mul_add_lt hη h').trans_le le_self_add) h.not_gt

omit hΩ in
theorem lt_level_of_le {i j : ℕ} {η : Ordinal.{0}} (h : Ω ^ ω * i + η < Ω ^ ω * j) : i < j := by
  by_contra! hji
  exact h.not_ge ((mul_le_mul_right (by exact_mod_cast hji) _).trans le_self_add)

theorem DD.of_level {β : Ordinal.{0}} {i n : ℕ} {η : Ordinal.{0}}
    (hη : η < Ω ^ (n + 1)) (hd : ∀ m ≤ n, dig Ω m η < β) : DD Ω β (Ω ^ ω * i + η) :=
  .add (DD.W_mul hΩ i) (DD.of_digs hΩ n hη hd)

/-! ### Veblen functions in digit form -/

omit hΩ in
theorem digs_eq_replicate {m : ℕ} {x : Ordinal.{0}} (h : ∀ j, 1 ≤ j → j ≤ m → dig Ω j x = 0) :
    digs Ω m x = List.replicate m 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [digs, h (m + 1) (by omega) le_rfl, ih fun j h1 h2 => h j h1 (by omega),
      List.replicate_succ]

omit hΩ in
theorem Phi_cons_digs (g : Ordinal.{0} → Ordinal.{0}) (a : Ordinal.{0}) (n : ℕ) (x : Ordinal.{0}) :
    Phi g (a :: digs Ω n x) = Phi (vF (lift n) g a) (digs Ω n x) := by
  rw [Phi, digs_length]

/-- `φ_h(y, 0^k)` in digit form: the digits of `Ω^k · y`. -/
theorem lift_eq_Phi_digs (k : ℕ) (h : Ordinal.{0} → Ordinal.{0}) {y : Ordinal.{0}} (hy : y < Ω) :
    lift k h y = Phi h (digs Ω k (Ω ^ k * y)) (dig Ω 0 (Ω ^ k * y)) := by
  rcases k with _ | m
  · rw [pow_zero, one_mul, dig_zero, mod_eq_of_lt hy]; rfl
  · have he : Ω ^ (m + 1) * y = Ω ^ (m + 1) * y + 0 := (add_zero _).symm
    have hd : digs Ω (m + 1) (Ω ^ (m + 1) * y) = y :: List.replicate m 0 := by
      rw [digs, he, dig_top hΩ hy (pow_pos' hΩ _), digs_eq_replicate fun j _ hj => by
        rw [dig_mul_add (by omega), dig_zero_arg]]
    have h0 : dig Ω 0 (Ω ^ (m + 1) * y) = 0 := by rw [he, dig_mul_add (by omega), dig_zero_arg]
    rw [hd, h0, Phi, List.length_replicate,
      show List.replicate m (0 : Ordinal.{0}) = List.replicate m 0 ++ [] from (List.append_nil _).symm,
      Phi_replicate_zero]
    rfl

/-- `Ω` is closed under every Veblen function of every level. -/
theorem closed_Omega (ℓ k : ℕ) : lift k (levelBase ℓ) Ω = Ω := by
  have h : levelBase (ℓ + 1) Ω = Ω :=
    fp_of_lt (nf_levelBase (ℓ + 1)).1 (Omega_limit hΩ) fun y hy => hΩ.closed (ℓ + 1) y hy
  rw [← h]; exact levelBase_range_fp (ℓ + 1) Ω ℓ (by omega) k

theorem Phi_lt_Omega (ℓ : ℕ) {V : List Ordinal.{0}} {γ : Ordinal.{0}} (hV : ∀ v ∈ V, v < Ω)
    (hγ : γ < Ω) : Phi (levelBase ℓ) V γ < Ω :=
  Phi_lt_of_closed (nf_levelBase ℓ) (closed_Omega hΩ ℓ) hV hγ

theorem Phi_digs_lt_Omega (ℓ n : ℕ) (η : Ordinal.{0}) :
    Phi (levelBase ℓ) (digs Ω n η) (dig Ω 0 η) < Ω :=
  Phi_lt_Omega hΩ ℓ (fun v hv => by obtain ⟨m, -, -, rfl⟩ := mem_digs hv; exact dig_lt hΩ m η)
    (dig_lt hΩ 0 η)

omit hΩ in
theorem digs_succ_eq {n : ℕ} {η : Ordinal.{0}} (hη : η < Ω ^ (n + 2)) :
    digs Ω (n + 1) η = η / Ω ^ (n + 1) :: digs Ω n (η % Ω ^ (n + 1)) := by
  rw [digs, dig_of_lt_succ hη, digs_congr fun m _ hm => (dig_mod (k := n + 1) (by omega) η).symm]

/-- **Comparison** in digit form. -/
theorem Phi_digs_lt : ∀ (n : ℕ) {g : Ordinal.{0} → Ordinal.{0}}, Nf g → ∀ {η η' : Ordinal.{0}},
    η' < η → η < Ω ^ (n + 1) → (∀ m ≤ n, dig Ω m η' < Phi g (digs Ω n η) (dig Ω 0 η)) →
    Phi g (digs Ω n η') (dig Ω 0 η') < Phi g (digs Ω n η) (dig Ω 0 η)
  | 0, g, hg, η, η', h, hη, _ => by
    rw [zero_add, pow_one] at hη
    simp only [digs, Phi, dig_zero, mod_eq_of_lt hη, mod_eq_of_lt (h.trans hη)]
    exact hg.1.strictMono h
  | n + 1, g, hg, η, η', h, hη, hd => by
    have hη' := h.trans hη
    have e : ∀ x, dig Ω 0 x = dig Ω 0 (x % Ω ^ (n + 1)) := fun x => (dig_mod (by omega) x).symm
    rw [digs_succ_eq hη, e η] at hd
    rw [digs_succ_eq hη, digs_succ_eq hη', e η, e η']
    set R := Phi g (η / Ω ^ (n + 1) :: digs Ω n (η % Ω ^ (n + 1))) (dig Ω 0 (η % Ω ^ (n + 1)))
    have hdd : η' / Ω ^ (n + 1) ≤ η / Ω ^ (n + 1) := div_le_left h.le _
    have hdig : ∀ m ≤ n, dig Ω m (η' % Ω ^ (n + 1)) < R := fun m hm => by
      rw [dig_mod (by omega)]; exact hd m (by omega)
    rcases hdd.lt_or_eq with hlt | heq
    · refine Phi_lt_Phi_of_lt hg hlt (by simp [digs_length]) (fun v hv => ?_) (hdig 0 zero_le)
      obtain ⟨m, -, hm, rfl⟩ := mem_digs hv; exact hdig m hm
    · have hr : η' % Ω ^ (n + 1) < η % Ω ^ (n + 1) := by
        have h1 := div_add_mod η' (Ω ^ (n + 1))
        have h2 := div_add_mod η (Ω ^ (n + 1))
        rw [heq] at h1
        have h3 : Ω ^ (n + 1) * (η / Ω ^ (n + 1)) + η' % Ω ^ (n + 1) <
            Ω ^ (n + 1) * (η / Ω ^ (n + 1)) + η % Ω ^ (n + 1) := by rw [h1, h2]; exact h
        exact (add_lt_add_iff_left _).1 h3
      simp only [R, heq, Phi_cons_digs] at hdig ⊢
      exact Phi_digs_lt n (nf_vF (goodOp_lift n) hg _) hr (mod_lt _ (pow_ne_zero' hΩ _)) hdig

/-- **Minimality** in digit form: a closure point in the range of `g` bounds the value. -/
theorem Phi_digs_le : ∀ (n : ℕ) {g : Ordinal.{0} → Ordinal.{0}}, Nf g → ∀ {η R : Ordinal.{0}},
    η < Ω ^ (n + 1) → R ≤ Ω → (∃ x, g x = R) → IsSuccLimit R → (∀ m ≤ n, dig Ω m η < R) →
    (∀ η' < η, (∀ m ≤ n, dig Ω m η' < R) → Phi g (digs Ω n η') (dig Ω 0 η') < R) →
    Phi g (digs Ω n η) (dig Ω 0 η) ≤ R
  | 0, g, hg, η, R, hη, _, hR, _, hd, H => by
    rw [zero_add, pow_one] at hη
    have hd0 := hd 0 le_rfl
    simp only [digs, Phi, dig_zero, mod_eq_of_lt hη] at hd0 H ⊢
    obtain ⟨x, rfl⟩ := hR
    by_contra hlt
    have hxη : x < η := hg.1.strictMono.lt_iff_lt.1 (not_le.1 hlt)
    rcases (hg.1.strictMono.le_apply : x ≤ g x).lt_or_eq with hx | hx
    · have := H x hxη fun m hm => by
        rw [Nat.le_zero.1 hm, dig_zero, mod_eq_of_lt (hxη.trans hη)]; exact hx
      rw [mod_eq_of_lt (hxη.trans hη)] at this
      exact this.false
    · exact absurd (hd0.trans_le hx.symm.le) hxη.not_gt
  | n + 1, g, hg, η, R, hη, hRΩ, hR, hl, hd, H => by
    set P := Ω ^ (n + 1)
    have hP0 : P ≠ 0 := pow_ne_zero' hΩ _
    have hR0 : 0 < R := zero_le.trans_lt (hd 0 zero_le)
    have hdR : η / P < R := by have := hd (n + 1) le_rfl; rwa [dig_of_lt_succ hη] at this
    have hdΩ : η / P < Ω := by have := dig_lt hΩ (n + 1) η; rwa [dig_of_lt_succ hη] at this
    have e0 : dig Ω 0 η = dig Ω 0 (η % P) := (dig_mod (by omega) η).symm
    rw [digs_succ_eq hη, e0, Phi_cons_digs]
    have hg' := nf_vF (goodOp_lift n) hg (η / P)
    -- digit form of `Ω^(n+1) · a + x`
    have split : ∀ {a x : Ordinal.{0}}, a < Ω → x < P →
        digs Ω (n + 1) (P * a + x) = a :: digs Ω n x ∧ dig Ω 0 (P * a + x) = dig Ω 0 x ∧
        ∀ m ≤ n, dig Ω m (P * a + x) = dig Ω m x := fun ha hx =>
      ⟨by rw [digs, dig_top hΩ ha hx, digs_congr fun m _ hm => dig_mul_add (by omega) _ _],
        dig_mul_add (by omega) _ _, fun m hm => dig_mul_add (by omega) _ _⟩
    have hηe : P * (η / P) + η % P = η := div_add_mod η P
    have hrange : ∃ x, vF (lift n) g (η / P) x = R := by
      rcases eq_or_ne (η / P) 0 with h0 | h0
      · rw [h0, vF_zero]; exact hR
      · rw [vF_of_ne_zero _ _ h0]
        refine (fp_iff_derivFamily fun δ : Iio (η / P) =>
          ((goodOp_lift n).nf _ (nf_vF (goodOp_lift n) hg δ.1)).1).1 fun δ => ?_
        refine fp_of_lt ((goodOp_lift n).nf _ (nf_vF (goodOp_lift n) hg δ.1)).1 hl fun y hy => ?_
        have hyΩ : y < Ω := hy.trans_le hRΩ
        have hδ : δ.1 < η / P := δ.2
        have hx : Ω ^ n * y < P := by simpa using lt_pow_succ_of (x := 0) hyΩ (pow_pos' hΩ n)
        obtain ⟨e1, e2, e3⟩ := split (hδ.trans hdΩ) hx
        rw [lift_eq_Phi_digs hΩ n _ hyΩ]
        have hlt : P * δ.1 + Ω ^ n * y < η :=
          calc P * δ.1 + Ω ^ n * y < P * δ.1 + P := (add_lt_add_iff_left _).2 hx
            _ = P * succ δ.1 := (mul_succ _ _).symm
            _ ≤ P * (η / P) := mul_le_mul_right (Order.succ_le_of_lt hδ) _
            _ ≤ P * (η / P) + η % P := le_self_add
            _ = η := hηe
        have := H _ hlt fun m hm => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hm) with hm | rfl
          · rw [e3 m (by omega)]
            have he : Ω ^ n * y = Ω ^ n * y + 0 := (add_zero _).symm
            rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
            · rw [he, dig_mul_add hm, dig_zero_arg]; exact hR0
            · rw [he, dig_top hΩ hyΩ (pow_pos' hΩ _)]; exact hy
          · rw [show n + 1 = n + 1 from rfl, digs] at e1
            have := dig_top hΩ (hδ.trans hdΩ) hx
            rw [this]; exact hδ.trans hdR
        rwa [e1, e2, Phi_cons_digs] at this
    refine Phi_digs_le n hg' (mod_lt _ hP0) hRΩ hrange hl
      (fun m hm => by rw [dig_mod (by omega)]; exact hd m (by omega)) fun r' hr' hdr' => ?_
    have hr'P : r' < P := hr'.trans (mod_lt _ hP0)
    obtain ⟨e1, e2, e3⟩ := split hdΩ hr'P
    have hlt : P * (η / P) + r' < η := by
      conv_rhs => rw [← hηe]
      exact (add_lt_add_iff_left _).2 hr'
    have := H _ hlt fun m hm => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hm) with hm | rfl
      · rw [e3 m (by omega)]; exact hdr' m (by omega)
      · rw [dig_top hΩ hdΩ hr'P]; exact hdR
    rwa [e1, e2, Phi_cons_digs] at this

/-! ## The upper bound -/

variable (Ω) in
omit hΩ in
/-- The bound `ϑ(Ω^ω·i + η) ≤ φ_{levelBase i}(1, digits of η, last digit + 1)`. -/
def U (i n : ℕ) (η : Ordinal.{0}) : Ordinal.{0} :=
  Phi (levelBase i) (1 :: digs Ω n η) (dig Ω 0 η + 1)

omit hΩ in
theorem dig_mem_digs {m n : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ n) (x : Ordinal.{0}) :
    dig Ω m x ∈ digs Ω n x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h2) with h | rfl
    · exact List.mem_cons_of_mem _ (ih (by omega))
    · exact List.mem_cons_self

omit hΩ in
theorem U_closed (i n : ℕ) (η : Ordinal.{0}) : Closed i (U Ω i n η) :=
  closed_of_fp i (Phi_one_fp (nf_levelBase i) _ _)

theorem U_lt_Omega (i n : ℕ) (η : Ordinal.{0}) : U Ω i n η < Ω := by
  refine Phi_lt_Omega hΩ i (fun v hv => ?_) (add_one_lt_of_limit (Omega_limit hΩ) (dig_lt hΩ 0 η))
  rcases List.mem_cons.1 hv with rfl | hv
  · exact one_lt_Omega hΩ
  · obtain ⟨m, -, -, rfl⟩ := mem_digs hv; exact dig_lt hΩ m η

omit hΩ in
theorem dig_lt_U (i n : ℕ) (η : Ordinal.{0}) : ∀ m ≤ n, dig Ω m η < U Ω i n η := by
  intro m hm
  have hlast : Phi (levelBase i) (1 :: digs Ω n η) (dig Ω 0 η) < U Ω i n η :=
    Phi_lt_Phi_last (nf_levelBase i) _ (Order.lt_add_one_iff.2 le_rfl)
  rcases m with _ | m
  · exact (le_Phi (nf_levelBase i) _ _).trans_lt hlast
  · exact (le_Phi_of_mem _ (nf_levelBase i) _
      (List.mem_cons_of_mem _ (dig_mem_digs (by omega) hm η))).trans_lt hlast

omit hΩ in
theorem U_lt_of_closed {i n : ℕ} {η β : Ordinal.{0}} (hβ : ∀ k, lift k (levelBase i) β = β)
    (hl : IsSuccLimit β) (h1 : 1 < β) (hd : ∀ m ≤ n, dig Ω m η < β) : U Ω i n η < β := by
  refine Phi_lt_of_closed (nf_levelBase i) hβ (fun v hv => ?_)
    (add_one_lt_of_limit hl (hd 0 zero_le))
  rcases List.mem_cons.1 hv with rfl | hv
  · exact h1
  · obtain ⟨m, -, hm, rfl⟩ := mem_digs hv; exact hd m hm

theorem pow_limit (n : ℕ) : IsSuccLimit (Ω ^ (n + 1)) :=
  isSuccLimit_of_isPrincipal_add (one_lt_pow' hΩ (by omega)) (pow_principal hΩ _)

theorem U_lt_U {i n : ℕ} {η η' : Ordinal.{0}} (h : η' < η) (hη : η < Ω ^ (n + 1))
    (hd : ∀ m ≤ n, dig Ω m η' < U Ω i n η) : U Ω i n η' < U Ω i n η := by
  have e : ∀ x, U Ω i n x = Phi (vF (lift n) (levelBase i) 1) (digs Ω n (x + 1)) (dig Ω 0 (x + 1)) :=
    fun x => by rw [U, Phi_cons_digs, digs_add_one hΩ, dig_zero_add_one hΩ]
  have heps := (U_closed (Ω := Ω) i n η).1
  have hd' : ∀ m ≤ n, dig Ω m (η' + 1) < U Ω i n η := fun m hm => by
    rcases m with _ | m
    · rw [dig_zero_add_one hΩ]; exact add_one_lt_of_limit (eps_limit heps) (hd 0 zero_le)
    · rw [dig_add_one hΩ]; exact hd _ hm
  have hlt : η' + 1 < η + 1 := by
    have := Order.succ_lt_succ h; rwa [Order.succ_eq_add_one, Order.succ_eq_add_one] at this
  rw [e η] at hd' ⊢
  rw [e η']
  exact Phi_digs_lt hΩ n (nf_vF (goodOp_lift n) (nf_levelBase i) 1) hlt
    (add_one_lt_of_limit (pow_limit hΩ n) hη) hd'

/-- **Upper bound** for `ϑ` below `Ω^ω·ω`. -/
theorem theta_le_U (i n : ℕ) {η : Ordinal.{0}} (hη : η < Ω ^ (n + 1)) :
    theta Ω (Ω ^ ω * i + η) ≤ U Ω i n η := by
  suffices H : ∀ ξ (i n : ℕ) η, ξ = Ω ^ ω * i + η → η < Ω ^ (n + 1) → theta Ω ξ ≤ U Ω i n η from
    H _ i n η rfl hη
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ IH =>
  intro i n η hξ hη
  subst hξ
  have hηW : η < Ω ^ ω := hη.trans (pow_lt_W hΩ _)
  have hcl := U_closed (Ω := Ω) i n η
  have hlt := U_lt_Omega hΩ i n η
  rw [theta_eq]
  apply csInf_le' (s := S Ω _)
  rw [mem_S_iff hcl.1 hlt.le]
  refine ⟨fun ξ' hξ' hlt' _ => ?_, DD.of_level hΩ hη (dig_lt_U i n η)⟩
  obtain ⟨i', η', hη'W, rfl⟩ := exists_decomp hΩ (hlt'.trans (W_mul_add_lt_omega hηW))
  have hd' : ∀ m, dig Ω m η' < U Ω i n η := fun m => by
    have := dig_lt_of_DD hΩ hcl.1 hlt.le hξ' m; rwa [dig_W_mul_add] at this
  rcases lt_decomp hηW hlt' with hi | ⟨rfl, hηη⟩
  · obtain ⟨n', hn'⟩ := exists_lt_pow_of_lt_W hΩ hη'W
    exact (IH _ hlt' i' n' η' rfl hn').trans_lt (U_lt_of_closed (hcl.2 i' hi)
      (eps_limit hcl.1) (eps_one_lt hcl.1) fun m _ => hd' m)
  · exact (IH _ hlt' i' n η' rfl (hηη.trans hη)).trans_lt (U_lt_U hΩ hηη hη fun m _ => hd' m)

theorem theta_lt_Omega {i n : ℕ} {η : Ordinal.{0}} (hη : η < Ω ^ (n + 1)) :
    theta Ω (Ω ^ ω * i + η) < Ω :=
  (theta_le_U hΩ i n hη).trans_lt (U_lt_Omega hΩ i n η)

/-- Ordinals closed under the levels below `j` are closure points of `ϑ` for `Ω^ω·j`. -/
theorem Cl_of_closed {j : ℕ} {β : Ordinal.{0}} (hβ : β ≤ Ω) (h : Closed j β) :
    Cl Ω (Ω ^ ω * j) β := by
  rw [Cl_iff h.1 hβ]
  intro ξ hξ hlt _
  obtain ⟨i, η, hηW, rfl⟩ :=
    exists_decomp hΩ (hlt.trans_le (mul_le_mul_right (natCast_lt_omega0 j).le _))
  obtain ⟨n, hn⟩ := exists_lt_pow_of_lt_W hΩ hηW
  have hd : ∀ m, dig Ω m η < β := fun m => by
    have := dig_lt_of_DD hΩ h.1 hβ hξ m; rwa [dig_W_mul_add] at this
  exact (theta_le_U hΩ i n hn).trans_lt (U_lt_of_closed (h.2 i (lt_level_of_le hlt))
    (eps_limit h.1) (eps_one_lt h.1) fun m _ => hd m)

/-! ## The lower bound -/

theorem LB_of (j : ℕ) (hB : ∀ β < Ω, Cl Ω (Ω ^ ω * j) β → Closed j β) (n : ℕ) :
    ∀ η, η < Ω ^ (n + 1) →
      Phi (levelBase j) (digs Ω n η) (dig Ω 0 η) ≤ theta Ω (Ω ^ ω * j + η) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η IH =>
  intro hη
  have hξΩ : DD Ω Ω (Ω ^ ω * j + η) := DD.of_level hΩ hη fun m _ => dig_lt hΩ m η
  rcases (theta_le hξΩ).lt_or_eq with hθ | hθ
  swap
  · rw [hθ]; exact (Phi_digs_lt_Omega hΩ j n η).le
  have hmem : theta Ω (Ω ^ ω * j + η) ∈ S Ω (Ω ^ ω * j + η) := by
    rw [theta_eq]; exact csInf_mem ⟨Ω, Omega_mem_S hξΩ⟩
  have heps := eps_of_Cl hΩ hθ hmem.1
  have hS := (mem_S_iff heps hθ.le).1 hmem
  have hd : ∀ m, dig Ω m η < theta Ω (Ω ^ ω * j + η) := fun m => by
    have := dig_lt_of_DD hΩ heps hθ.le hS.2 m; rwa [dig_W_mul_add] at this
  have hcl : Closed j _ := hB _ hθ (hmem.1.mono le_self_add)
  refine Phi_digs_le hΩ n (nf_levelBase j) hη hθ.le hcl.range (eps_limit heps)
    (fun m _ => hd m) fun η' hη'η hd' => ?_
  have hη' := hη'η.trans hη
  exact (IH η' hη'η hη').trans_lt (hS.1 _ (DD.of_level hΩ hη' hd')
    ((add_lt_add_iff_left _).2 hη'η) (theta_lt_Omega hΩ hη'))

/-- Closure points of `ϑ` for `Ω^ω·j` below `Ω` are closed under the levels below `j`. -/
theorem closed_of_Cl : ∀ (j : ℕ) {β : Ordinal.{0}}, β < Ω → Cl Ω (Ω ^ ω * j) β → Closed j β
  | 0, _, hβ, h => ⟨eps_of_Cl hΩ hβ h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | j + 1, β, hβ, h => by
    have heps := eps_of_Cl hΩ hβ h
    have hj : Closed j β :=
      closed_of_Cl j hβ (h.mono (mul_le_mul_right (by exact_mod_cast Nat.le_succ j) _))
    have hLB := LB_of hΩ j (fun β hβ h => closed_of_Cl j hβ h)
    refine ⟨heps, fun ℓ hℓ k => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hℓ with hℓ | rfl
    · exact hj.2 ℓ hℓ k
    · refine fp_of_lt ((goodOp_lift k).nf _ (nf_levelBase ℓ)).1 (eps_limit heps) fun y hy => ?_
      have hyΩ := hy.trans hβ
      have hx : Ω ^ k * y < Ω ^ (k + 1) := by
        simpa using lt_pow_succ_of (x := 0) hyΩ (pow_pos' hΩ k)
      rw [lift_eq_Phi_digs hΩ k _ hyΩ]
      exact (hLB k _ hx).trans_lt ((Cl_iff heps hβ.le).1 h _ (.add (DD.W_mul hΩ ℓ)
        (DD.pow_mul hΩ k hy)) (W_mul_add_lt (hx.trans (pow_lt_W hΩ _)) (Nat.lt_succ_self ℓ))
        (theta_lt_Omega hΩ hx))

/-! ## The identification -/

/-- **`ϑ(Ω^ω·k) = levelBase k 0`** for `k ≥ 1`. -/
theorem theta_W_mul {k : ℕ} (hk : 1 ≤ k) : theta Ω (Ω ^ ω * k) = levelBase k 0 := by
  have hcl := closed_levelBase hk 0
  have hlt : levelBase k 0 < Ω := hΩ.closed k 0 (Omega_pos hΩ)
  apply le_antisymm
  · rw [theta_eq]
    apply csInf_le' (s := S Ω _)
    rw [mem_S_iff hcl.1 hlt.le]
    exact ⟨(Cl_iff hcl.1 hlt.le).1 (Cl_of_closed hΩ hlt.le hcl), DD.W_mul hΩ k⟩
  · have := LB_of hΩ k (fun β hβ h => closed_of_Cl hΩ k hβ h) 0 0 (pow_pos' hΩ 1)
    simpa [digs, Phi] using this

/-- **`ϑ(Ω^ω·ω) = sup_k levelBase k 0`.** -/
theorem theta_W_omega : theta Ω (Ω ^ ω * ω) = ⨆ k : ℕ, levelBase k 0 := by
  set Λ := ⨆ k : ℕ, levelBase k 0 with hΛdef
  have hle : ∀ k, levelBase k 0 ≤ Λ := fun k => Ordinal.le_iSup (fun j : ℕ => levelBase j 0) k
  have hΛΩ : Λ ≤ Ω := Ordinal.iSup_le fun k => (hΩ.closed k 0 (Omega_pos hΩ)).le
  have hDD : DD Ω Ω (Ω ^ ω * ω) := DD.W_omega hΩ
  apply le_antisymm
  · rcases hΛΩ.lt_or_eq with hΛ | hΛ
    swap
    · rw [hΛ]; exact theta_le hDD
    have hcof : ∀ ℓ, ∀ y < Λ, ∃ m, ℓ < m ∧ y < levelBase m 0 := fun ℓ y hy => by
      obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hy
      exact ⟨max m (ℓ + 1), by omega, hm.trans_le (levelBase_zero_mono (le_max_left _ _))⟩
    have hl : IsSuccLimit Λ := by
      rw [isSuccLimit_iff, isSuccPrelimit_iff_succ_lt]
      refine ⟨((nf_levelBase 0).2.trans_le (hle 0)).ne', fun y hy => ?_⟩
      obtain ⟨m, hm, hy⟩ := hcof 0 y hy
      exact ((eps_limit (closed_levelBase (by omega) 0).1).succ_lt hy).trans_le (hle m)
    have hcl : ∀ ℓ k, lift k (levelBase ℓ) Λ = Λ := fun ℓ k =>
      fp_of_lt ((goodOp_lift k).nf _ (nf_levelBase ℓ)).1 hl fun y hy => by
        obtain ⟨m, hm, hy⟩ := hcof ℓ y hy
        calc lift k (levelBase ℓ) y < lift k (levelBase ℓ) (levelBase m 0) :=
              ((goodOp_lift k).nf _ (nf_levelBase ℓ)).1.strictMono hy
          _ = levelBase m 0 := levelBase_range_fp m 0 ℓ hm k
          _ ≤ Λ := hle m
    have heps : ω ^ Λ = Λ := hcl 0 0
    rw [theta_eq]
    apply csInf_le' (s := S Ω _)
    rw [mem_S_iff heps hΛ.le]
    refine ⟨fun ξ hξ hlt hξΩ => ?_, DD.W_omega hΩ⟩
    obtain ⟨i, η, hηW, rfl⟩ := exists_decomp hΩ hlt
    exact (Cl_iff heps hΛ.le).1 (Cl_of_closed hΩ hΛ.le (j := i + 1) ⟨heps, fun ℓ _ k => hcl ℓ k⟩)
      _ hξ (W_mul_add_lt_succ hηW) hξΩ
  · rcases (theta_le hDD).lt_or_eq with hθ | hθ
    swap
    · rw [hθ]; exact hΛΩ
    have hmem : theta Ω (Ω ^ ω * ω) ∈ S Ω (Ω ^ ω * ω) := by
      rw [theta_eq]; exact csInf_mem ⟨Ω, Omega_mem_S hDD⟩
    exact Ordinal.iSup_le fun k => (closed_of_Cl hΩ k hθ
      (hmem.1.mono (mul_le_mul_right (natCast_lt_omega0 k).le _))).levelBase_le

end Digits

/-! ## The first uncountable ordinal -/

/-- The first uncountable ordinal `ω₁`. -/
abbrev omegaOne : Ordinal.{0} := (Cardinal.aleph 1).ord

/-- Functions sending countable ordinals to countable ordinals. -/
def Pres (F : Ordinal.{0} → Ordinal.{0}) : Prop := ∀ x < omegaOne, F x < omegaOne

theorem aleph_one_ne_aleph0 : Cardinal.aleph 1 ≠ Cardinal.aleph0 :=
  (Cardinal.aleph0_lt_aleph_one).ne'

theorem omega0_lt_omegaOne : ω < omegaOne := by
  rw [omegaOne, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]; exact Cardinal.aleph0_lt_aleph_one

theorem pres_opow : Pres fun x => ω ^ x := fun _ hx =>
  Ordinal.isPrincipal_opow_ord Cardinal.aleph0_lt_aleph_one.le omega0_lt_omegaOne hx

theorem derivFamily_reindex {ι κ : Type*} [Small.{0} ι] [Small.{0} κ]
    {f : ι → Ordinal.{0} → Ordinal.{0}} (H : ∀ i, Order.IsNormal (f i)) (e : κ ≃ ι) :
    derivFamily f = derivFamily (fun k => f (e k)) := by
  rw [derivFamily_eq_enumOrd H, derivFamily_eq_enumOrd fun k => H (e k)]
  congr 1
  exact (e.surjective.iInter_comp fun i => Function.fixedPoints (f i)).symm

theorem vF_pres {Λ : (Ordinal.{0} → Ordinal.{0}) → Ordinal.{0} → Ordinal.{0}} (hΛ' : GoodOp Λ)
    (hΛ : ∀ h, Nf h → Pres h → Pres (Λ h)) {g : Ordinal.{0} → Ordinal.{0}} (hg' : Nf g) (hg : Pres g) :
    ∀ β < omegaOne, Pres (vF Λ g β) := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β IH =>
  intro hβ
  rcases eq_or_ne β 0 with rfl | h0
  · rw [vF_zero]; exact hg
  · rw [vF_of_ne_zero _ _ h0, derivFamily_reindex (fun δ : Iio β => (hΛ'.nf _ (nf_vF hΛ' hg' δ.1)).1)
      (Ordinal.ToType.mk (o := β)).symm.toEquiv]
    intro x hx
    refine Cardinal.derivFamily_lt_ord_lift Cardinal.isRegular_aleph_one ?_ aleph_one_ne_aleph0
      (fun k b hb => hΛ _ (nf_vF hΛ' hg' _) (IH _ ((Ordinal.ToType.mk (o := β)).symm k).2
        (((Ordinal.ToType.mk (o := β)).symm k).2.trans hβ)) b hb) hx
    rw [Cardinal.lift_id, Cardinal.mk_toType]
    exact Cardinal.lt_ord.1 hβ

theorem lift_pres : ∀ (k : ℕ) {h : Ordinal.{0} → Ordinal.{0}}, Nf h → Pres h → Pres (lift k h)
  | 0, _, _, hh => hh
  | k + 1, _, hh', hh => fun x hx =>
    vF_pres (goodOp_lift k) (fun _ hn hp => lift_pres k hn hp) hh' hh x hx 0
      (Cardinal.ord_pos.2 (Cardinal.aleph_pos 1))

theorem levelBase_pres : ∀ k, Pres (levelBase k)
  | 0 => pres_opow
  | k + 1 => fun x hx => by
    simp only [levelBase]
    refine Cardinal.derivFamily_lt_ord_lift (ι := ℕ) Cardinal.isRegular_aleph_one ?_
      aleph_one_ne_aleph0 (fun m b hb => lift_pres (m + 1) (nf_levelBase k) (levelBase_pres k) b hb) hx
    rw [Cardinal.lift_id, Cardinal.mk_nat]; exact Cardinal.aleph0_lt_aleph_one

/-- `ω₁` satisfies the assumptions on `Ω`. -/
theorem goodOmega_omegaOne : GoodOmega omegaOne where
  opow_eq := eps_of_closed (Cardinal.ord_pos.2 (Cardinal.aleph_pos 1))
    (fun _ hx => add_one_lt_of_limit (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le) hx)
    pres_opow
  closed k δ hδ := levelBase_pres k δ hδ

/-- **`ϑ(Ω^ω·k) = levelBase k 0`** for `k ≥ 1`, with `Ω = ω₁`. -/
theorem theta_omegaOne_level {k : ℕ} (hk : 1 ≤ k) :
    theta omegaOne (omegaOne ^ ω * k) = levelBase k 0 :=
  theta_W_mul goodOmega_omegaOne hk

/-- The small Veblen ordinal `levelBase 1 0` is `ϑ(Ω^ω)`. -/
theorem theta_omegaOne_SVO : theta omegaOne (omegaOne ^ ω) = levelBase 1 0 := by
  simpa using theta_omegaOne_level (k := 1) le_rfl

/-- **`ϑ(Ω^ω·ω) = sup_k levelBase k 0`**, with `Ω = ω₁`. -/
theorem theta_omegaOne_omega : theta omegaOne (omegaOne ^ ω * ω) = ⨆ k : ℕ, levelBase k 0 :=
  theta_W_omega goodOmega_omegaOne

end

end TreeLean.Theta
