import TreeLean.Ordinal.PublishedCollapse
import TreeLean.Ordinal.HardyRun

/-!
# Semantic defining clauses, base-`Ω` decompositions, and intrinsic norm

This module provides the zero-syntax foundation on `[0, Λ]`:
* the prose-exact defining clauses (H1)–(H4) (`Multiple`, `Fixed`, `Multiple.step`,
  `principalStep`, `CollapseOn`, `BracketsOn`, `HardyOn`, `BracketsAway`) and the intrinsic
  ordinal norm `norm`;
* Lemma 2.5(3)–(4) directly on ordinals (`collapse_high_value`, `principal_preimage`);
* existence and uniqueness of the decomposition `ξ = U.value + g` (`decomp_multiple`,
  `multiple_unique`) and localization of `Fixed` witnesses (`fixed_iff_local`) without any
  auxiliary notation trees.
-/

namespace TreeLean.Semantic
open Ordinal Order TreeLean.Theta TreeLean.FDW
noncomputable section
open Classical

/-! ## 1. Intrinsic ordinal norm `N` and defining clauses (H1)–(H4) -/

/-- Intrinsic syntax-free ordinal norm `N(a)` on `[0, Λ)`:
additive over Cantor normal form summands, and taking `1 + max_{j ∈ S} max(j, N_dig(q, c_j))`
on additively principal `a = ϑ(Ω^ω · q + ∑ Ω^j · c_j) < Λ` (with unit digits at `q ≥ 1`
contributing `0`). -/
def norm (a : Ordinal.{0}) : ℕ :=
  if ha : a = 0 then 1
  else
    let head := ω ^ Ordinal.log ω a
    let tail := a - head
    if htail : tail ≠ 0 then norm head + norm tail
    else if hξ : ∃ (ξ : Ordinal.{0}) (m : ℕ),
        ξ < endpoint ∧ ξ % weight < big ^ m ∧ collapse ξ = a ∧ affordable ξ a then
      let ξ := Classical.choose hξ
      let m := Classical.choose (Classical.choose_spec hξ)
      1 + (((Finset.range m).sup fun j =>
        let c := dig big j ξ
        if c = 0 then 0
        else max j (if 1 ≤ ξ / weight ∧ c = 1 then 0 else norm c)) ⊔ 1)
    else 1
termination_by a
decreasing_by
  · have hle := Ordinal.opow_log_le_self ω ha
    calc head < head + tail := lt_add_of_pos_right head (pos_iff_ne_zero.2 htail)
      _ = a := Ordinal.add_sub_cancel_of_le hle
  · exact Ordinal.sub_omega0_opow_log_lt ha
  · exact ((Classical.choose_spec (Classical.choose_spec hξ)).2.2.2.2.2.2 j).1

/-- Decomposition of a multiple of `Ω` below `Ω^ω · ω` into `Ω^ω · q` or `V + Ω^{d+1} · c`. -/
inductive Multiple where
  | level (q : ℕ)
  | digit (higher : Ordinal.{0}) (d : ℕ) (c : Ordinal.{0})

def Multiple.value : Multiple → Ordinal.{0}
  | .level q => weight * q
  | .digit V d c => V + big ^ (d + 1) * c

def Multiple.valid : Multiple → Prop
  | .level _ => True
  | .digit V d c => big ^ (d + 2) ∣ V ∧ 0 < c ∧ c < big

/-- Fixed-point condition of Section 2.3: `τ` is a limit ordinal with `mc(prefixVal) < τ`
and `τ = f(γ)` for some `γ ∈ D` strictly above `ξ`. -/
def Fixed (D : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0})
    (ξ prefixVal τ : Ordinal.{0}) : Prop :=
  IsSuccLimit τ ∧ affordable prefixVal τ ∧ ∃ γ ∈ D, ξ < γ ∧ f γ = τ

/-- Subclauses (H4b)–(H4e) given the seed `z`. -/
def Multiple.step (s : LimitSteps) (D : Set Ordinal.{0}) (f eval : Ordinal.{0} → Ordinal.{0})
    (g z : Ordinal.{0}) (n : ℕ) : Multiple → Ordinal.{0}
  | .level 0 => z * n
  | .level (q + 1) => eval (weight * q + big ^ n + z)
  | .digit V d c =>
    if h : ∃ v, c = v + 1 then
      (fun u => eval (V + big ^ (d + 1) * h.choose + big ^ d * u))^[n] z
    else
      let z' := if g = 0 ∧ Fixed D f (V + big ^ (d + 1) * c) V c then c else z
      eval (V + big ^ (d + 1) * s.bracket c n + z')

/-- Clause (H4) for an additively principal limit `f(U + g)`. -/
def principalStep (s : LimitSteps) (D : Set Ordinal.{0}) (f eval : Ordinal.{0} → Ordinal.{0})
    (U : Multiple) (g : Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  if h : ∃ v, g = v + 1 then U.step s D f eval g (eval (U.value + h.choose)) n
  else if g = 0 then U.step s D f eval g 0 n
  else if Fixed D f (U.value + g) U.value g then U.step s D f eval g g n
  else eval (U.value + s.bracket g n)

/-- Collapsing function extending Definition 2.4 to a domain `D ⊇ [0, Ω^ω · ω]`. -/
structure CollapseOn (D : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) : Prop where
  domain : Set.Iic endpoint ⊆ D
  least : ∀ a ≤ endpoint, IsLeast (candidates f a) (f a)
  inj : Set.InjOn f D
  principal : ∀ a ∈ D, ∃ e : Ordinal.{0}, f a = ω ^ e

/-- Defining clauses (H1)–(H4) of Definition 2.6 on `[0, f(Ω^ω · ω)]`. -/
structure BracketsOn (s : LimitSteps) (D : Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) : Prop where
  zero : ∀ n, s.bracket 0 n = 0
  succ : ∀ a, a + 1 < f endpoint → ∀ n, s.bracket (a + 1) n = a
  sum : ∀ e r : Ordinal.{0}, IsSuccLimit r → ω ^ e + r < ω ^ e * ω → ω ^ e + r < f endpoint →
    ∀ n, s.bracket (ω ^ e + r) n = ω ^ e + s.bracket r n
  top : ∀ n, s.bracket (f endpoint) n = f (weight * n)
  principal : ∀ U : Multiple, U.valid → ∀ g < big, U.value + g < endpoint →
    f (U.value + g) < f endpoint → IsSuccLimit (f (U.value + g)) → ∀ n,
    s.bracket (f (U.value + g)) n = principalStep s D f f U g n

/-- Defining recursion (2.1) of the Hardy functions on `[0, top]`. -/
structure HardyOn (H : Ordinal.{0} → ℕ → ℕ) (s : LimitSteps) (top : Ordinal.{0}) : Prop where
  zero : ∀ n, H 0 n = n
  succ : ∀ a, a + 1 ≤ top → ∀ n, H (a + 1) n = H a (n + 1)
  limit : ∀ a ≤ top, IsSuccLimit a → ∀ n, H a n = H (s.bracket a n) n

/-- The diagonal ordinals `α_{q+1} = ϑ(Ω^ω · q + Ω^{q+1})` of Proposition 2.10(1). -/
def diagonal (q : ℕ) : Ordinal.{0} := collapse (weight * q + big ^ (q + 1))

/-- Every clause of Definition 2.6 except (H4e) at the diagonal ordinals `diagonal q`. -/
structure BracketsAway (s : LimitSteps) : Prop where
  zero : ∀ n, s.bracket 0 n = 0
  succ : ∀ a, a + 1 < limitOrdinal → ∀ n, s.bracket (a + 1) n = a
  top : ∀ n, s.bracket limitOrdinal n = collapse (weight * n)
  sum : ∀ e r : Ordinal.{0}, IsSuccLimit r → ω ^ e + r < ω ^ e * ω → ω ^ e + r < limitOrdinal →
    ∀ n, s.bracket (ω ^ e + r) n = ω ^ e + s.bracket r n
  principal : ∀ U : Multiple, U.valid → ∀ g < big, U.value + g < endpoint →
    collapse (U.value + g) < limitOrdinal → IsSuccLimit (collapse (U.value + g)) →
    (∀ q : ℕ, collapse (U.value + g) ≠ diagonal q) →
    ∀ n, s.bracket (collapse (U.value + g)) n =
      principalStep s (Set.Iic endpoint) collapse collapse U g n

/-! ## 2. Lemma 2.5(3)–(4) and uniqueness of `ϑ` on `[0, Ω^ω · ω]` -/

theorem collapse_countable (a : Ordinal.{0}) (ha : a ≤ endpoint) : collapse a < big :=
  (collapse_isLeast ha).1.1

theorem agrees_of_least_candidates {f : Ordinal.{0} → Ordinal.{0}}
    (hf : ∀ a ≤ endpoint, IsLeast (candidates f a) (f a)) :
    ∀ a ≤ endpoint, f a = collapse a := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha
    have hcand : candidates f a = candidates collapse a := by
      ext b
      simp only [candidates, Set.mem_ofPred_eq]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun z hz haff => ?_⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun z hz haff => ?_⟩⟩
      · rw [← ih z hz (hz.le.trans ha)]; exact h4 z hz haff
      · rw [ih z hz (hz.le.trans ha)]; exact h4 z hz haff
    exact IsLeast.unique (hcand ▸ hf a ha) (collapse_isLeast ha)

theorem interval_collapse : CollapseOn (Set.Iic endpoint) collapse :=
  ⟨fun _ h => h, fun _ h => collapse_isLeast h, collapse_injective_on,
   fun _ h => (collapse_isLeast h).1.2.1⟩

/-- Lemma 2.5(3): for `Ω ≤ ξ ≤ Ω^ω · ω`, `β = ϑ(ξ)` satisfies `ω ^ β = β` and `ϑ(β) = β · ω`. -/
theorem collapse_high_value {ξ : Ordinal.{0}} (hlo : big ≤ ξ) (hhi : ξ ≤ endpoint) :
    ω ^ collapse ξ = collapse ξ ∧ collapse (collapse ξ) = collapse ξ * ω := by
  let b := collapse ξ
  have hc := (collapse_isLeast hhi).1
  have heps : ω ^ b = b := high_candidate_epsilon hlo hc
  refine ⟨heps, le_antisymm ?_ ?_⟩
  · have hb_lt : b < big := hc.1
    have hbw_lt : b * ω < big := by
      have : b * ω = ω ^ (b + 1) := by rw [opow_add_one, heps]
      rw [this]
      exact pres_opow (b + 1) (add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) hb_lt)
    refine (small_spec hb_lt).2 ⟨hbw_lt, ⟨b + 1, by rw [opow_add_one, heps]⟩,
      (affordable_small hb_lt).2 (lt_mul_of_one_lt_right (eps_pos heps) one_lt_omega0),
      fun z hzb _ => ?_⟩
    have hzξ : z < ξ := (hzb.trans hb_lt).trans_le hlo
    have haff : affordable z b := (affordable_small (hzb.trans hb_lt)).2 hzb
    exact (hc.2.2.2 z hzξ haff).trans (lt_mul_of_one_lt_right (eps_pos heps) one_lt_omega0)
  · have hb_lt : b < big := hc.1
    have hle := (small_bounds hb_lt).1
    have hneq : collapse b ≠ b := by
      intro heq
      have haff := (small_spec hb_lt).1.2.2.1
      rw [heq, affordable_small hb_lt] at haff
      exact lt_irrefl b haff
    obtain ⟨e, he⟩ := (small_spec hb_lt).1.2.1
    have hlt_b : b < collapse b := (heps ▸ hle).lt_of_ne hneq.symm
    have hbe : b < ω ^ e := he ▸ hlt_b
    have hlt_exp : b < e := (opow_lt_opow_iff_right one_lt_omega0).1 (heps.symm ▸ hbe)
    calc b * ω = ω ^ b * ω := by rw [heps]
      _ = ω ^ (b + 1) := (opow_add_one ω b).symm
      _ ≤ ω ^ e := (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hlt_exp)
      _ = collapse b := he.symm

/-- Lemma 2.5(4): every additively principal ordinal below `Λ` has a preimage below `Ω^ω · ω`. -/
theorem principal_preimage {b : Ordinal.{0}} (hb : b < limitOrdinal)
    (hp : ∃ e : Ordinal.{0}, b = ω ^ e) : ∃ a < endpoint, collapse a = b := by
  have hend_pos : 0 < endpoint := mul_pos (opow_pos _ (Omega_pos goodOmega_omegaOne)) omega0_pos
  by_cases low : b ≤ ω
  · obtain ⟨e, rfl⟩ := hp
    by_cases he : e = 0
    · subst he; exact ⟨0, hend_pos, by simp [collapse_zero]⟩
    · have hω : ω ≤ ω ^ e := by
        simpa using (isNormal_opow one_lt_omega0).monotone
          (one_le_iff_pos.2 (pos_iff_ne_zero.2 he))
      have heq := le_antisymm low hω
      refine ⟨1, (one_lt_Omega goodOmega_omegaOne).trans_le
        (big_le_weight.trans (le_mul_left weight omega0_pos)), ?_⟩
      simpa only [Nat.cast_one, opow_one, heq] using collapse_nat 1
  · let S : Set Ordinal.{0} := {a | a ≤ endpoint ∧ affordable a b ∧ b ≤ collapse a}
    have hm : sInf S ∈ S := csInf_mem
      ⟨endpoint, le_rfl, affordable_endpoint (lt_of_not_ge low), hb.le⟩
    obtain ⟨he, ha, hle⟩ := hm
    have hc : b ∈ candidates collapse (sInf S) := by
      refine ⟨hb.trans top_lt_big, hp, ha, fun z hz hz' => ?_⟩
      by_contra! hn
      exact hz.not_ge (csInf_le' (s := S) ⟨hz.le.trans he, hz', hn⟩)
    have eq := le_antisymm ((collapse_isLeast he).2 hc) hle
    exact ⟨sInf S, he.lt_of_ne fun e => hb.ne (eq.symm.trans (congrArg collapse e)), eq⟩

theorem principal_preimage_unique {a₁ a₂ : Ordinal.{0}} (h₁ : a₁ ≤ endpoint) (h₂ : a₂ ≤ endpoint)
    (heq : collapse a₁ = collapse a₂) : a₁ = a₂ :=
  collapse_injective_on h₁ h₂ heq

/-! ## 3. Base-`Ω` decomposition `ξ = U.value + g` and localization of `Fixed` -/

private theorem split_mod {B a m : Ordinal.{0}} (h : B ∣ a) (hm : m < B) : (a + m) % B = m := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_add_mod_self, mod_eq_of_lt hm]

private theorem split_div {B a m : Ordinal.{0}} (h : B ∣ a) (hm : m < B) : B * ((a + m) / B) = a := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_add_div k (zero_le.trans_lt hm).ne', div_eq_zero_of_lt hm, add_zero]

theorem pow_dvd_weight (k : ℕ) : big ^ k ∣ weight := by
  rw [← opow_natCast]; exact opow_dvd_opow _ (natCast_lt_omega0 k).le

theorem digit_lt_pow (d : ℕ) {c : Ordinal.{0}} (hc : c < big) : big ^ (d + 1) * c < big ^ (d + 2) := by
  rw [pow_succ big (d + 1)]
  exact (mul_lt_mul_iff_right₀ (pow_pos' goodOmega_omegaOne (d + 1))).2 hc

theorem power_digit_lt_weight {c : Ordinal.{0}} (d : ℕ) (hc : c < big) : big ^ d * c < weight := by
  have h := mul_lt_mul_of_pos_left hc (pow_pos' goodOmega_omegaOne d)
  rw [← pow_succ] at h
  exact h.trans (pow_lt_W goodOmega_omegaOne _)

theorem add_lt_endpoint {v w : Ordinal.{0}} (hv : v < endpoint) (hw : w < weight) :
    v + w < endpoint := by
  obtain ⟨q, r, hr, rfl⟩ := exists_decomp goodOmega_omegaOne hv
  rw [add_assoc]
  have hpw : IsPrincipal (· + ·) weight := by
    change IsPrincipal (· + ·) (omegaOne ^ ω)
    rw [← goodOmega_omegaOne.opow_eq, ← opow_mul]
    exact isPrincipal_add_omega0_opow _
  exact W_mul_add_lt_omega (hpw hr hw)

theorem ord_dvd_add {B x y : Ordinal.{0}} : B ∣ x → B ∣ y → B ∣ x + y := by
  rintro ⟨k₁, rfl⟩ ⟨k₂, rfl⟩; exact ⟨k₁ + k₂, (mul_add B k₁ k₂).symm⟩

private theorem digit_not_dvd {V c : Ordinal.{0}} {d : ℕ} (hu : (Multiple.digit V d c).valid) :
    ¬ big ^ (d + 2) ∣ V + big ^ (d + 1) * c := by
  intro h
  have m := split_mod hu.1 (digit_lt_pow d hu.2.2)
  rw [mod_eq_zero_of_dvd h] at m
  exact (mul_pos (pow_pos' goodOmega_omegaOne (d + 1)) hu.2.1).ne' m.symm

private theorem digit_dvd {V c : Ordinal.{0}} {d : ℕ} (hu : (Multiple.digit V d c).valid) {k : ℕ}
    (hk : k ≤ d + 1) : big ^ k ∣ V + big ^ (d + 1) * c :=
  ord_dvd_add ((pow_dvd_pow big (by omega : k ≤ d + 2)).trans hu.1)
    (dvd_mul_of_dvd_left (pow_dvd_pow big hk) _)

theorem big_dvd_multiple {U : Multiple} (hu : U.valid) : big ∣ U.value := by
  cases U with
  | level q => exact dvd_mul_of_dvd_left (by simpa using pow_dvd_weight 1) _
  | digit V d c => simpa [Multiple.value] using digit_dvd hu (k := 1) (by omega)

theorem multiple_value_inj {U U' : Multiple} (hu : U.valid) (hu' : U'.valid)
    (h : U.value = U'.value) : U = U' := by
  cases U with
  | level q =>
    cases U' with
    | level q' =>
      simp only [Multiple.value] at h
      rw [Nat.cast_inj.1 (mul_left_cancel₀ (opow_pos ω (Omega_pos goodOmega_omegaOne)).ne' h)]
    | digit V d c =>
      simp only [Multiple.value] at h
      exact (digit_not_dvd hu' (h ▸ dvd_mul_of_dvd_left (pow_dvd_weight _) _)).elim
  | digit V d c =>
    cases U' with
    | level q' =>
      simp only [Multiple.value] at h
      exact (digit_not_dvd hu (h.symm ▸ dvd_mul_of_dvd_left (pow_dvd_weight _) _)).elim
    | digit V' d' c' =>
      simp only [Multiple.value] at h
      rcases lt_trichotomy d d' with lt | rfl | lt
      · exact (digit_not_dvd hu (h ▸ digit_dvd hu' (k := d + 2) (by omega))).elim
      · have hm := (split_mod hu.1 (digit_lt_pow d hu.2.2)).symm.trans
          ((congrArg (· % big ^ (d + 2)) h).trans (split_mod hu'.1 (digit_lt_pow d hu'.2.2)))
        obtain rfl := mul_left_cancel₀ (pow_pos' goodOmega_omegaOne (d + 1)).ne' hm
        have hV := (split_div hu.1 (digit_lt_pow d hu.2.2)).symm.trans
          ((congrArg (fun v => big ^ (d + 2) * (v / big ^ (d + 2))) h).trans
            (split_div hu'.1 (digit_lt_pow d hu'.2.2)))
        rw [hV]
      · exact (digit_not_dvd hu' (h.symm ▸ digit_dvd hu (k := d' + 2) (by omega))).elim

/-- Uniqueness of the decomposition `ξ = U.value + g` (`g < Ω`). -/
theorem multiple_unique {U U' : Multiple} (hu : U.valid) (hu' : U'.valid) {g g' : Ordinal.{0}}
    (hg : g < big) (hg' : g' < big) (h : U.value + g = U'.value + g') : U = U' ∧ g = g' := by
  have m := split_mod (big_dvd_multiple hu) hg
  have d := split_div (big_dvd_multiple hu) hg
  rw [h] at m d
  exact ⟨multiple_value_inj hu hu' (d.symm.trans (split_div (big_dvd_multiple hu') hg')),
    m.symm.trans (split_mod (big_dvd_multiple hu') hg')⟩

private theorem decomp_pos_mul : ∀ (n : ℕ) {u : Ordinal.{0}}, 0 < u → u < big ^ n →
    ∃ (V : Ordinal.{0}) (d : ℕ) (c : Ordinal.{0}),
      big ^ (d + 2) ∣ V ∧ 0 < c ∧ c < big ∧ big * u = V + big ^ (d + 1) * c
  | 0, u, hu, hlt => by simp at hlt; exact (hu.ne' hlt).elim
  | n + 1, u, hu, hlt => by
    have hbig0 : big ≠ 0 := (Omega_pos goodOmega_omegaOne).ne'
    let c₀ := u % big
    let u' := u / big
    have hdiv : big * u' + c₀ = u := div_add_mod u big
    by_cases hc₀ : 0 < c₀
    · refine ⟨big ^ 2 * u', 0, c₀, dvd_mul_right _ _, hc₀, mod_lt u hbig0, ?_⟩
      rw [← hdiv, mul_add, ← mul_assoc, ← sq, pow_one]
    · have hc0_eq : c₀ = 0 := le_antisymm (not_lt.1 hc₀) bot_le
      rw [hc0_eq, add_zero] at hdiv
      have hu'_pos : 0 < u' := by
        by_contra hnp
        have hz : u' = 0 := le_antisymm (not_lt.1 hnp) bot_le
        rw [hz, mul_zero] at hdiv
        exact hu.ne' hdiv.symm
      have hu'_lt : u' < big ^ n := by
        rw [← hdiv, pow_succ' big n] at hlt
        exact (mul_lt_mul_iff_right₀ (Omega_pos goodOmega_omegaOne)).1 hlt
      obtain ⟨V', d', c, hdvd, hc_pos, hc_lt, heq⟩ := decomp_pos_mul n hu'_pos hu'_lt
      refine ⟨big * V', d' + 1, c, ?_, hc_pos, hc_lt, ?_⟩
      · obtain ⟨k, rfl⟩ := hdvd
        exact ⟨k, by rw [← mul_assoc, ← pow_succ']⟩
      · rw [← hdiv, heq, mul_add, ← mul_assoc, ← pow_succ']

/-- Existence of the decomposition `ξ = U.value + g` (`g < Ω`) for every `ξ < Ω^ω · ω`. -/
theorem decomp_multiple {ξ : Ordinal.{0}} (hξ : ξ < endpoint) :
    ∃ (U : Multiple) (g : Ordinal.{0}), U.valid ∧ g < big ∧ ξ = U.value + g := by
  obtain ⟨q, r, hr, rfl⟩ := exists_decomp goodOmega_omegaOne hξ
  have hbig0 : big ≠ 0 := (Omega_pos goodOmega_omegaOne).ne'
  let g := r % big
  let u := r / big
  have hg : g < big := mod_lt r hbig0
  have hr_eq : big * u + g = r := div_add_mod r big
  by_cases hu : 0 < u
  · obtain ⟨n, hn⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne hr
    have hu_lt : u < big ^ n := by
      have hbu : big * u ≤ r := by rw [← hr_eq]; exact le_self_add
      have hlt : big * u < big ^ (n + 1) := hbu.trans_lt hn
      rw [pow_succ' big n] at hlt
      exact (mul_lt_mul_iff_right₀ (Omega_pos goodOmega_omegaOne)).1 hlt
    obtain ⟨V, d, c, hdvd, hc_pos, hc_lt, heq⟩ := decomp_pos_mul n hu hu_lt
    refine ⟨.digit (weight * q + V) d c, g,
      ⟨ord_dvd_add (dvd_mul_of_dvd_left (pow_dvd_weight _) _) hdvd, hc_pos, hc_lt⟩, hg, ?_⟩
    rw [← hr_eq, heq]
    simp only [Multiple.value, weight, big, add_assoc]
  · have hu0 : u = 0 := le_antisymm (not_lt.1 hu) bot_le
    rw [hu0, mul_zero, zero_add] at hr_eq
    exact ⟨.level q, g, trivial, hg, by simp [Multiple.value, weight, hr_eq]⟩

/-- Any witness `γ ∈ D` for `Fixed` at `τ < Λ` automatically lies in `[0, Ω^ω · ω]`. -/
theorem fixed_iff_local {D : Set Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}}
    (F : CollapseOn D f) {ξ prefixVal τ : Ordinal.{0}} (hτ : τ < limitOrdinal) :
    Fixed D f ξ prefixVal τ ↔ Fixed (Set.Iic endpoint) collapse ξ prefixVal τ := by
  have eq := agrees_of_least_candidates F.least
  unfold Fixed
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨γ, hγD, hlt, hfγ⟩
    obtain ⟨e, he⟩ := F.principal γ hγD
    obtain ⟨γ₀, hγ₀, hcγ₀⟩ := principal_preimage hτ ⟨e, hfγ.symm.trans he⟩
    have hfγ₀ : f γ₀ = τ := (eq γ₀ hγ₀.le).trans hcγ₀
    have hsame : γ = γ₀ := F.inj hγD (F.domain hγ₀.le) (hfγ.trans hfγ₀.symm)
    exact ⟨γ₀, hγ₀.le, hsame ▸ hlt, hcγ₀⟩
  · rintro ⟨γ, hγ, hlt, hcγ⟩
    exact ⟨γ, F.domain hγ, hlt, (eq γ hγ).trans hcγ⟩

end
end TreeLean.Semantic
