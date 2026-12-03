import TreeLean.Semantic.NQO
import TreeLean.Semantic.Countermodel
import TreeLean.C.OrdinaryLeaf

/-!
# Syntax-free Hardy upper bound `TREE(n) < H_Λ(n - 1)`

This module connects the weight-nonincreasing normed quasi-order calculus (`TreeLean.Semantic.NQO`)
directly to the marker levels `b_q = ϑ(Ω^ω · q + Ω)` and their third canonical entries:

1. **Constant-norm first-tree step** (`first_step_below_thirdMarker`): after deleting the mandatory first
   leaf of a `TREE(n)` (`n = q + 2 ≥ 3`) bad sequence, the variadic step at `t₀` (`t₀.size ≤ 2`,
   so at most one leaf child) lands in a well-formed `QO` `N₀` with `ord N₀ < b_q` and
   **constant intrinsic norm `norm (ord N₀) ≤ 4`** (independent of `q`).
   The sharper rank is below `b_q{3}`, sufficient for the marker bound at input 55.
2. **Four marker iterations at any input `x ≥ 2`** (`ackermann_bad_length_lt_hardy_level`):
   from `Θ_{n-1}` at `x ≥ 2`, two `hit_norm` descents reach `b_q · ω` at `y ≥ 4`, unfolding to
   `H_{b_q}^[y](y) ≥ H_{b_q}^[4](y)`:
   - Iteration 1 reaches `m₁ ≥ 10`;
   - Iteration 2 reaches `m₂ ≥ 200` (paying the constant norm budget `4 · 4 + 40 = 56`);
   - Iteration 3 enters `ω^3 · ord N₀ + ω^3 < b_q` and bounds `xs.length ≤ m₃` via `nqo_bad_length_le`;
   - Iteration 4 runs the Ackermann diagonal `H_{ω^ω}(xs.length) < H_{b_q}(m₃) ≤ H_{Θ_{n-1}}(x)`.
3. **Existence, uniqueness, and basic properties of `TREE(k)`** (`treeNumber`, `treeNumber_spec`,
   `ackermann_treeNumber_lt_hardy_level`, `treeNumber_lt_hardy_level`, `treeNumber_lt_hardy_pred`).
-/

namespace TreeLean.Semantic
open Ordinal Order Theta FDW C NQO
noncomputable section

/-! ## 1. Marker levels `b_q = ϑ(Ω^ω · q + Ω)` -/

private abbrev markerP (q : ℕ) : Ordinal.{0} := weight * (q : ℕ) + big
private abbrev markerB (q : ℕ) : Ordinal.{0} := collapse (markerP q)
private abbrev markerHigh (q : ℕ) : Ordinal.{0} := collapse (markerP q + 1)
private abbrev levelAt (q : ℕ) : Ordinal.{0} := collapse (weight * (q + 1 : ℕ))

private theorem dd_affordable' {ξ b : Ordinal.{0}} (hle : ξ ≤ endpoint) (he : ω ^ b = b)
    (hb : b ≤ big) (hd : DD big b ξ) : affordable ξ b :=
  (affordable_epsilon hle he).2 (dig_lt_of_DD goodOmega_omegaOne he hb hd)

private theorem markerP_lt_endpoint (q : ℕ) : markerP q < endpoint :=
  W_mul_add_lt_omega (i := q) (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1)

private theorem markerP_le (q : ℕ) : markerP q ≤ endpoint := (markerP_lt_endpoint q).le

private theorem marker_bounds (q : ℕ) :
    ω ^ markerB q = markerB q ∧ markerB q * ω < markerHigh q ∧
      markerHigh q < levelAt q ∧ levelAt q < limitOrdinal := by
  have lt : markerP q + 1 < weight * (q + 1 : ℕ) := by
    have step : big < big ^ 2 := by
      simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
    have h : big + 1 < weight := (succ_le_iff.2 step).trans_lt (pow_lt_W goodOmega_omegaOne 2)
    simpa only [markerP, add_assoc] using W_mul_add_lt_succ (i := q) h
  have eb : weight * (q + 1 : ℕ) ≤ endpoint := mul_le_mul_right (natCast_lt_omega0 _).le _
  have cp := (collapse_isLeast ((lt_add_one (markerP q)).le.trans (lt.le.trans eb))).1
  have ch := (collapse_isLeast (lt.le.trans eb)).1
  have ep := high_candidate_epsilon (le_add_self : big ≤ markerP q) cp
  have eh := high_candidate_epsilon ((le_add_self : big ≤ markerP q).trans (lt_add_one _).le) ch
  have top := semSteps.lt _ (eps_limit top_epsilon) (q + 1)
  rw [sem_top] at top
  have et : ω ^ levelAt q = levelAt q := collapse_level_eps q
  have digits {v : Ordinal.{0}} : DD big v (markerP q) :=
    .add (DD.W_mul goodOmega_omegaOne q) .omega
  have less := ch.2.2.2 (markerP q) (lt_add_one _)
    (dd_affordable' ((lt_add_one _).le.trans (lt.le.trans eb)) eh ch.1.le digits)
  have mult := isPrincipal_mul_omega0_opow_opow (markerHigh q)
  rw [eh, eh] at mult
  exact ⟨ep, mult less (by simpa only [opow_one] using eps_opow_lt eh (eps_one_lt eh)),
    (collapse_lt_iff lt eb).2 (dd_affordable' (lt.le.trans eb) et (top.trans top_lt_big).le
      (.add digits (.base (eps_one_lt et)))), top⟩

private theorem markerB_lt_limit (q : ℕ) : markerB q < limitOrdinal :=
  let ⟨_, lt, hl, top⟩ := marker_bounds q
  (le_mul_left _ omega0_pos).trans_lt (lt.trans (hl.trans top))

private theorem norm_markerB {q : ℕ} (hq : 1 ≤ q) : norm (markerB q) = 2 := by
  have hlt : markerP q < endpoint := markerP_lt_endpoint q
  have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  have hbig2 : big < big ^ 2 := by
    simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
  have hm : markerP q % weight < big ^ 2 := by
    rw [markerP, mul_add_mod_self, mod_eq_of_lt hbw]; exact hbig2
  have hdiv : 1 ≤ markerP q / weight := by
    have hq1 : weight ≤ markerP q :=
      ((mul_one weight).symm.le.trans
        (mul_le_mul_right (by exact_mod_cast hq : (1 : Ordinal.{0}) ≤ q) weight)).trans le_self_add
    exact one_le_iff_pos.2 ((div_pos (W_ne_zero goodOmega_omegaOne)).2 hq1)
  rw [markerB, norm_collapse hlt (markerB_lt_limit q) hm]
  have hd0 : dig big 0 (markerP q) = 0 := by
    rw [markerP, dig_W_mul_add, dig_dvd_zero (by simp) Nat.zero_lt_one]
  have hd1 : dig big 1 (markerP q) = 1 := by
    rw [markerP, dig_W_mul_add]
    simpa using dig_top goodOmega_omegaOne (k := 1) (one_lt_Omega goodOmega_omegaOne)
      (pow_pos' goodOmega_omegaOne 1)
  have hsup : (Finset.range 2).sup (normDigFn (markerP q)) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun j hj => ?_
      have hj_lt : j < 2 := Finset.mem_range.1 hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · unfold normDigFn; dsimp only; rw [ite_eq_left hd0]; omega
      · unfold normDigFn; dsimp only
        rw [ite_eq_right (by rw [hd1]; exact one_ne_zero), ite_eq_left ⟨hdiv, hd1⟩]; omega
    · have h1 : normDigFn (markerP q) 1 = 1 := by
        unfold normDigFn; dsimp only
        rw [ite_eq_right (by rw [hd1]; exact one_ne_zero), ite_eq_left ⟨hdiv, hd1⟩]; omega
      exact h1 ▸ Finset.le_sup (f := normDigFn (markerP q)) (Finset.mem_range.2 (by decide))
  rw [hsup]; decide

private theorem norm_markerHigh {q : ℕ} (hq : 1 ≤ q) : norm (markerHigh q) = 2 := by
  have hbig2 : big < big ^ 2 := by
    simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
  have hb1_lt2 : big + 1 < big ^ 2 :=
    (pow_principal goodOmega_omegaOne 2) hbig2 ((one_lt_Omega goodOmega_omegaOne).trans hbig2)
  have hb1_w : big + 1 < weight := hb1_lt2.trans (pow_lt_W goodOmega_omegaOne 2)
  have hξ_eq : markerP q + 1 = weight * (q : ℕ) + (big + 1) := by simp [markerP, add_assoc]
  have hlt : markerP q + 1 < endpoint := hξ_eq ▸ W_mul_add_lt_omega hb1_w
  have hm : (markerP q + 1) % weight < big ^ 2 := by
    rw [hξ_eq, mul_add_mod_self, mod_eq_of_lt hb1_w]; exact hb1_lt2
  have hdiv : 1 ≤ (markerP q + 1) / weight := by
    have hq1 : weight ≤ markerP q + 1 :=
      (((mul_one weight).symm.le.trans
        (mul_le_mul_right (by exact_mod_cast hq : (1 : Ordinal.{0}) ≤ q) weight)).trans
        le_self_add).trans le_self_add
    exact one_le_iff_pos.2 ((div_pos (W_ne_zero goodOmega_omegaOne)).2 hq1)
  rw [markerHigh, norm_collapse hlt ((marker_bounds q).2.2.1.trans (marker_bounds q).2.2.2) hm]
  have hd0 : dig big 0 (markerP q + 1) = 1 := by
    rw [hξ_eq, dig_W_mul_add, dig_add_small_zero (dvd_refl big) (one_lt_Omega goodOmega_omegaOne)]
  have hd1 : dig big 1 (markerP q + 1) = 1 := by
    rw [hξ_eq, dig_W_mul_add,
      dig_add_small_pos (dvd_refl big) (one_lt_Omega goodOmega_omegaOne) (by omega)]
    simpa using dig_top goodOmega_omegaOne (k := 1) (one_lt_Omega goodOmega_omegaOne)
      (pow_pos' goodOmega_omegaOne 1)
  have hsup : (Finset.range 2).sup (normDigFn (markerP q + 1)) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun j hj => ?_
      have hj_lt : j < 2 := Finset.mem_range.1 hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · unfold normDigFn; dsimp only
        rw [ite_eq_right (by rw [hd0]; exact one_ne_zero), ite_eq_left ⟨hdiv, hd0⟩]; omega
      · unfold normDigFn; dsimp only
        rw [ite_eq_right (by rw [hd1]; exact one_ne_zero), ite_eq_left ⟨hdiv, hd1⟩]; omega
    · have h1 : normDigFn (markerP q + 1) 1 = 1 := by
        unfold normDigFn; dsimp only
        rw [ite_eq_right (by rw [hd1]; exact one_ne_zero), ite_eq_left ⟨hdiv, hd1⟩]; omega
      exact h1 ▸ Finset.le_sup (f := normDigFn (markerP q + 1)) (Finset.mem_range.2 (by decide))
  rw [hsup]; decide

private theorem norm_markerB_mul_omega {q : ℕ} (hq : 1 ≤ q) : norm (markerB q * ω) = 3 := by
  have hcol : collapse (markerB q) = markerB q * ω :=
    (collapse_high_value le_add_self (markerP_le q)).2
  rw [← hcol]
  have hb_big : markerB q < big := (markerB_lt_limit q).trans top_lt_big
  have hb_w : markerB q < weight := hb_big.trans_le big_le_weight
  have hb_ep : markerB q < endpoint := hb_w.trans_le (le_mul_left weight omega0_pos)
  have hm : markerB q % weight < big ^ 1 := by rw [mod_eq_of_lt hb_w, pow_one]; exact hb_big
  have hq0 : markerB q / weight = 0 := div_eq_zero_of_lt hb_w
  have hd0 : dig big 0 (markerB q) = markerB q := by rw [dig_zero, mod_eq_of_lt hb_big]
  have hne0 : markerB q ≠ 0 := (eps_pos (marker_bounds q).1).ne'
  have hcol_lt : collapse (markerB q) < limitOrdinal := by
    rw [hcol]
    exact (marker_bounds q).2.1.trans ((marker_bounds q).2.2.1.trans (marker_bounds q).2.2.2)
  rw [norm_collapse hb_ep hcol_lt hm]
  simp only [Finset.range_one, Finset.sup_singleton, normDigFn, hd0, hne0, ite_false,
    hq0, nonpos_iff_eq_zero, one_ne_zero, false_and, Nat.zero_max, norm_markerB hq]
  omega

/-! ## 2. Constant-norm first-tree step `first_step_below_marker` -/

private def leafResidual {q : ℕ} (b : Fin (q + 1)) :
    Residual (.tree (q + 1) []) (.var b.val []) :=
  residualVar (v := q) (Ys := []) (a := b.val) (zs := []) (by simp [WF])
    (by simp [Mem, b.isLt])
    (fun _ hk => by simp at hk)

private theorem leafResidual_target {q : ℕ} (b : Fin (q + 1)) :
    (leafResidual b).target = .tree q [] := by
  change trimTree q (varRawYs [] 0 _) = .tree q []
  rfl

private theorem first_residual_shapes {q : ℕ}
    (t₀ : T (Fin (q + 1))) (ht₀ : t₀.size ≤ 2) :
    ∃ r₀ : Residual (.tree (q + 1) []) (encT t₀),
      r₀.target = .tree q [] ∨ r₀.target = trimTree q [.word (.tree q [])] := by
  obtain ⟨a, cs⟩ := t₀
  cases cs with
  | nil =>
    rw [encT, List.map_nil]
    exact ⟨leafResidual a, Or.inl (leafResidual_target a)⟩
  | cons c rest =>
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons c2 rest2 =>
        have h1 : 1 ≤ c.size := by cases c; simp [T.size]
        have h2 : 1 ≤ c2.size := by cases c2; simp [T.size]
        simp only [T.size, T.sizeL] at ht₀; omega
    subst hrest
    obtain ⟨b, ds⟩ := c
    have hds : ds = [] := T.eq_nil_of_size_le_one
      (show (T.node b ds).size ≤ 1 by simp only [T.size, T.sizeL] at ht₀ ⊢; omega)
    subst hds
    rw [encT, List.map_cons, List.map_nil, encT, List.map_nil]
    let r₀ : Residual (.tree (q + 1) []) (.var a.val [.var b.val []]) :=
      residualVar (v := q) (Ys := []) (a := a.val) (zs := [.var b.val []]) (by simp [WF])
        (by simp [Mem, a.isLt, b.isLt])
        fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; exact leafResidual b
    have htarget : r₀.target = trimTree q [.word (.tree q [])] := by
      change trimTree q (varRawYs [] 1 _) = trimTree q [.word (.tree q [])]
      congr 1
    exact ⟨r₀, Or.inr htarget⟩

/-- The third entry of the canonical marker row. This ordinal also serves as a
checkpoint for other Hardy hierarchies. -/
abbrev thirdMarker (q : ℕ) : Ordinal.{0} := semSteps.bracket (markerB q) 3

private theorem ord_leaf_level (r : ℕ) :
    ord (.tree (r + 1) []) = levelAt r := by
  simp only [ord, List.map_nil, oT, List.reverse_nil, pack, add_zero, big_add_weight_mul_succ]

private theorem singleton_oT (r : ℕ) (u : Ordinal.{0}) :
    oT (r + 1) [u] = collapse (weight * ((r + 1 : ℕ) : Ordinal.{0}) + u) := by
  simp only [oT, List.reverse_cons, List.reverse_nil, List.nil_append, pack,
    List.length_nil, pow_zero, one_mul, add_zero, big_add_weight_mul_succ]

private theorem secondMarker_eq (r : ℕ) :
    semSteps.bracket (markerB (r + 1)) 2 = oT (r + 1) [levelAt r] := by
  simpa [markerB, markerP, singleton_oT, levelAt, Function.iterate_succ_apply']
    using sem_monomial (r + 1) 0 2

private theorem thirdMarker_eq (r : ℕ) :
    thirdMarker (r + 1) = oT (r + 1) [oT (r + 1) [levelAt r]] := by
  simpa [thirdMarker, markerB, markerP, singleton_oT, levelAt, Function.iterate_succ_apply']
    using sem_monomial (r + 1) 0 3

theorem thirdMarker_lt_marker (q : ℕ) : thirdMarker q < markerB q :=
  semSteps.lt _ (eps_limit (marker_bounds q).1) 3

theorem thirdMarker_lt_limit (q : ℕ) : thirdMarker q < limitOrdinal :=
  (thirdMarker_lt_marker q).trans (markerB_lt_limit q)

private theorem norm_singleton_oT (r : ℕ) {u : Ordinal.{0}} (hu : u < big)
    (hu1 : 1 < u) (htop : u < limitOrdinal) :
    norm (oT (r + 1) [u]) = 1 + norm u := by
  let q := r + 1
  have hw := hu.trans_le big_le_weight
  have hroom : weight * q + u < endpoint := W_mul_add_lt_omega hw
  have hm : (weight * q + u) % weight < big ^ 1 := by
    rw [mul_add_mod_self, mod_eq_of_lt hw, pow_one]; exact hu
  have hd : dig big 0 (weight * q + u) = u := by
    rw [dig_W_mul_add, dig_zero, mod_eq_of_lt hu]
  have hb := oT_lt_top (r + 1) (as := [u]) (by simpa using htop)
  rw [singleton_oT] at hb ⊢
  rw [norm_collapse hroom hb hm]
  simp only [Finset.range_one, Finset.sup_singleton, normDigFn, hd, hu1.ne',
    (zero_lt_one.trans hu1).ne', and_false, ite_false, Nat.zero_max]
  have := norm_pos u
  omega

private theorem norm_word_level (r : ℕ) : norm (ord (.word (.tree (r + 1) []))) = 3 := by
  let a := levelAt r
  have ha : a < big := (collapse_level_lt_top (r + 1)).trans top_lt_big
  have he : ω ^ a = a := collapse_level_eps r
  have hnorm : norm a = 2 := norm_collapse_level (r + 1)
  have hword : ord (.word (.tree (r + 1) [])) = collapse (big * a) := by
    rw [ord, ord_leaf_level, oT]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, pack,
      List.length_nil, List.length_cons, Nat.zero_add, pow_zero, mul_zero, add_zero, pow_one,
      Nat.cast_zero]
    have h := congrArg (fun z : Ordinal.{0} => big * z) (Ordinal.one_add_of_omega0_le
      (omega0_lt_of_omega0_opow_eq_self he).le)
    exact congrArg collapse (by simpa only [mul_add, mul_one] using h)
  have htwo : big * a < big ^ 2 := by
    simpa [pow_succ] using mul_lt_mul_of_pos_left ha (Omega_pos goodOmega_omegaOne)
  have hw := htwo.trans (pow_lt_W goodOmega_omegaOne 2)
  have hm : (big * a) % weight < big ^ 2 := by rw [mod_eq_of_lt hw]; exact htwo
  have hd0 : dig big 0 (big * a) = 0 := dig_dvd_zero (by simp) Nat.zero_lt_one
  have hd1 : dig big 1 (big * a) = a := by
    simpa using dig_top goodOmega_omegaOne (k := 1) ha (pow_pos' goodOmega_omegaOne 1)
  have htop := ord_lt_top (.word (.tree (r + 1) []))
  rw [hword] at htop ⊢
  rw [norm_collapse (hw.trans_le (le_mul_left weight omega0_pos)) htop hm]
  have ha1 := eps_one_lt he
  have h0 : normDigFn (big * a) 0 = 0 := by
    simp only [normDigFn, hd0, ite_true]
  have h1 : normDigFn (big * a) 1 = 2 := by
    simp only [normDigFn, hd1, (eps_pos he).ne', ha1.ne', and_false, ite_false, hnorm]
    decide
  have hs : (Finset.range 2).sup (normDigFn (big * a)) = 2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      have hj' := Finset.mem_range.1 hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> omega
    · have hle := Finset.le_sup (f := normDigFn (big * a)) (Finset.mem_range.2 (by decide : 1 < 2))
      rwa [h1] at hle
  rw [hs]; decide

/-- Rank of the residual target produced after a two-vertex tree, following
the mandatory first leaf. -/
abbrev twoVertexRank (q : ℕ) : Ordinal.{0} :=
  ord (trimTree q [.word (.tree q [])])

/-- Immediate collapse above the two-vertex residual rank
`R_q = ϑ(Ω^ω · q + ϑ(Ω · Θ_q))`: `ρ_q = ϑ(Ω^ω · q + ϑ(Ω · Θ_q + 1))`. -/
abbrev residualCollapse (q : ℕ) : Ordinal.{0} :=
  collapse (weight * (q : Ordinal.{0}) +
    collapse (big * collapse (weight * (q : Ordinal.{0})) + 1))

private theorem omega_pow_mul_eps {d : ℕ} {a : Ordinal.{0}} (he : ω ^ a = a) :
    ω ^ (d : Ordinal.{0}) * a = a := by
  have hω : (ω : Ordinal.{0}) ≤ a := (omega0_lt_of_omega0_opow_eq_self he).le
  have hadd : (d : Ordinal.{0}) + a = a :=
    isPrincipal_add_omega0.add_eq_right_of_le (natCast_lt_omega0 d) hω
  calc ω ^ (d : Ordinal.{0}) * a = ω ^ (d : Ordinal.{0}) * ω ^ a := by rw [he]
    _ = ω ^ ((d : Ordinal.{0}) + a) := (opow_add _ _ _).symm
    _ = ω ^ a := by rw [hadd]
    _ = a := he

private theorem norm_eps_add {a b : Ordinal.{0}} (he : ω ^ a = a) (hb0 : b ≠ 0) (hba : b < a) :
    norm (a + b) = norm a + norm b := by
  have hp' : a + b < a * ω := by
    have h1 : a + b < a + a := (add_lt_add_iff_left a).2 hba
    have h2 : a + a = a * (2 : Ordinal.{0}) := by rw [← one_add_one_eq_two, mul_add, mul_one]
    exact h1.trans_le (h2.symm ▸ mul_le_mul_right (natCast_lt_omega0 2).le a)
  simpa only [he] using norm_sum_cnf (e := a) (r := b) hb0 (by simpa only [he] using hp')

private theorem oT0_pair_eq (r : ℕ) (c : Ordinal.{0}) :
    oT 0 [c, levelAt r] = collapse (big * levelAt r + c) := by
  rw [oT]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, pack,
    List.length_nil, List.length_cons, pow_zero, one_mul, add_zero, pow_one,
    Nat.cast_zero, mul_zero, zero_add]
  have h := congrArg (fun z : Ordinal.{0} => big * z)
    (Ordinal.one_add_of_omega0_le (omega0_lt_of_omega0_opow_eq_self (collapse_level_eps r)).le)
  have h1 : big + big * levelAt r = big * levelAt r := by simpa only [mul_add, mul_one] using h
  rw [← add_assoc, h1]

private theorem norm_oT0_pair (r : ℕ) {c : Ordinal.{0}} (hc0 : 0 < c) (hc_top : c < limitOrdinal) :
    norm (oT 0 [c, levelAt r]) = 1 + max 2 (norm c) := by
  let a := levelAt r
  have ha_top : a < limitOrdinal := collapse_level_lt_top (r + 1)
  have ha : a < big := ha_top.trans top_lt_big
  have hc : c < big := hc_top.trans top_lt_big
  have he : ω ^ a = a := collapse_level_eps r
  have hnorm_a : norm a = 2 := norm_collapse_level (r + 1)
  have htwo : big * a + c < big ^ 2 := by
    have h1 : big * a + c < big * a + big := (add_lt_add_iff_left _).2 hc
    have h2 : big * a + big = big * (a + 1) := by rw [mul_add, mul_one]
    have h3 : big * (a + 1) < big * big :=
      mul_lt_mul_of_pos_left (add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) ha)
        (Omega_pos goodOmega_omegaOne)
    have h4 : big * big = big ^ 2 := by rw [sq]
    exact h1.trans (h2 ▸ h3.trans_eq h4)
  have hw := htwo.trans (pow_lt_W goodOmega_omegaOne 2)
  have hroom : big * a + c < endpoint := hw.trans_le (le_mul_left weight omega0_pos)
  have htop : collapse (big * a + c) < limitOrdinal := by
    rw [← oT0_pair_eq r c]
    exact oT_lt_top 0 (by simp [a, ha_top, hc_top])
  have hm : (big * a + c) % weight < big ^ 2 := by rw [mod_eq_of_lt hw]; exact htwo
  have hdvd : big ∣ big * a := dvd_mul_right big a
  have hd0 : dig big 0 (big * a + c) = c := dig_add_small_zero hdvd hc
  have hd1 : dig big 1 (big * a + c) = a := by
    rw [dig_add_small_pos hdvd hc le_rfl]
    simpa using dig_top goodOmega_omegaOne (k := 1) ha (pow_pos' goodOmega_omegaOne 1)
  have hq0 : (big * a + c) / weight = 0 := div_eq_zero_of_lt hw
  have h0 : normDigFn (big * a + c) 0 = norm c := by
    simp only [normDigFn, hd0, hq0, hc0.ne', ite_false]
    have hnot1 : ¬ (1 : Ordinal.{0}) ≤ (0 : Ordinal.{0}) := by simp
    simp only [hnot1, false_and, ite_false, Nat.zero_max]
  have h1 : normDigFn (big * a + c) 1 = 2 := by
    simp only [normDigFn, hd1, (eps_pos he).ne', (eps_one_lt he).ne', and_false, ite_false, hnorm_a]
    decide
  have hsup : (Finset.range 2).sup (normDigFn (big * a + c)) = max 2 (norm c) := by
    apply le_antisymm
    · refine Finset.sup_le fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> omega
    · refine max_le ?_ ?_
      · have hle := Finset.le_sup (f := normDigFn (big * a + c)) (Finset.mem_range.2 (by decide : 1 < 2))
        omega
      · have hle := Finset.le_sup (f := normDigFn (big * a + c)) (Finset.mem_range.2 (by decide : 0 < 2))
        omega
  rw [oT0_pair_eq r c, norm_collapse hroom htop hm, hsup]
  omega

private theorem oT0_sq_eq (r : ℕ) :
    oT 0 [0, 0, levelAt r] = collapse (big ^ 2 * levelAt r) := by
  rw [oT]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, pack,
    List.length_nil, List.length_cons, pow_zero, mul_zero, add_zero, pow_one,
    Nat.cast_zero, zero_add]
  have ha_eps := collapse_level_eps r
  have hsq : big ^ 2 * levelAt r = big * (big * levelAt r) := by rw [sq, mul_assoc]
  have hω : (ω : Ordinal.{0}) ≤ big * levelAt r :=
    omega0_lt_omegaOne.le.trans (Ordinal.le_mul_left big (eps_pos ha_eps))
  have h1 : big + big * (big * levelAt r) = big * (big * levelAt r) := by
    have h := congrArg (fun z : Ordinal.{0} => big * z) (Ordinal.one_add_of_omega0_le hω)
    simpa only [mul_add, mul_one] using h
  exact congrArg collapse (by rw [hsq, h1])

private theorem norm_oT0_sq (r : ℕ) : norm (oT 0 [0, 0, levelAt r]) = 3 := by
  let a := levelAt r
  have ha_top : a < limitOrdinal := collapse_level_lt_top (r + 1)
  have ha : a < big := ha_top.trans top_lt_big
  have he : ω ^ a = a := collapse_level_eps r
  have hnorm_a : norm a = 2 := norm_collapse_level (r + 1)
  have hthree : big ^ 2 * a < big ^ 3 := by
    simpa [pow_succ] using mul_lt_mul_of_pos_left ha (pow_pos' goodOmega_omegaOne 2)
  have hw := hthree.trans (pow_lt_W goodOmega_omegaOne 3)
  have hroom : big ^ 2 * a < endpoint := hw.trans_le (le_mul_left weight omega0_pos)
  have htop : collapse (big ^ 2 * a) < limitOrdinal := by
    rw [← oT0_sq_eq r]
    refine oT_lt_top 0 fun x hx => ?_
    rcases (by simpa using hx : x = 0 ∨ x = a) with rfl | rfl
    · exact eps_pos top_epsilon
    · exact ha_top
  have hm : (big ^ 2 * a) % weight < big ^ 3 := by rw [mod_eq_of_lt hw]; exact hthree
  have hd0 : dig big 0 (big ^ 2 * a) = 0 := dig_dvd_zero (dvd_mul_of_dvd_left (dvd_refl _) _) (by decide)
  have hd1 : dig big 1 (big ^ 2 * a) = 0 := dig_dvd_zero (dvd_mul_of_dvd_left (dvd_refl _) _) (by decide)
  have hd2 : dig big 2 (big ^ 2 * a) = a := by
    simpa using dig_top goodOmega_omegaOne (k := 2) ha (pow_pos' goodOmega_omegaOne 2)
  have h0 : normDigFn (big ^ 2 * a) 0 = 0 := by simp only [normDigFn, hd0, ite_true]
  have h1 : normDigFn (big ^ 2 * a) 1 = 0 := by simp only [normDigFn, hd1, ite_true]
  have h2 : normDigFn (big ^ 2 * a) 2 = 2 := by
    simp only [normDigFn, hd2, (eps_pos he).ne', (eps_one_lt he).ne', and_false, ite_false, hnorm_a]
    decide
  have hsup : (Finset.range 3).sup (normDigFn (big ^ 2 * a)) = 2 := by
    apply le_antisymm
    · refine Finset.sup_le fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
    · have hle := Finset.le_sup (f := normDigFn (big ^ 2 * a)) (Finset.mem_range.2 (by decide : 2 < 3))
      omega
  rw [oT0_sq_eq r, norm_collapse hroom htop hm, hsup]; decide

private theorem norm_oT_one (r : ℕ) : norm (oT (r + 1) [1]) = 2 := by
  let q := r + 1
  have h1_big : (1 : Ordinal.{0}) < big := one_lt_Omega goodOmega_omegaOne
  have hw : (1 : Ordinal.{0}) < weight := h1_big.trans_le big_le_weight
  have hroom : weight * (q : Ordinal.{0}) + 1 < endpoint := W_mul_add_lt_omega hw
  have htop : collapse (weight * (q : Ordinal.{0}) + 1) < limitOrdinal := by
    rw [← singleton_oT r 1]
    exact oT_lt_top q fun x hx => by
      obtain rfl := List.mem_singleton.1 hx
      exact eps_one_lt top_epsilon
  have hm : (weight * (q : Ordinal.{0}) + 1) % weight < big ^ 1 := by
    rw [mul_add_mod_self, mod_eq_of_lt hw, pow_one]; exact h1_big
  have hd0 : dig big 0 (weight * (q : Ordinal.{0}) + 1) = 1 := by
    rw [dig_W_mul_add, dig_zero, mod_eq_of_lt h1_big]
  have hdiv : (weight * (q : Ordinal.{0}) + 1) / weight = (q : Ordinal.{0}) := by
    rw [mul_add_div _ (W_ne_zero goodOmega_omegaOne), div_eq_zero_of_lt hw, add_zero]
  have hq1 : (1 : Ordinal.{0}) ≤ (weight * (q : Ordinal.{0}) + 1) / weight := by
    rw [hdiv]; exact_mod_cast (Nat.succ_pos r)
  rw [singleton_oT r 1, norm_collapse hroom htop hm]
  simp only [Finset.range_one, Finset.sup_singleton, normDigFn, hd0, hq1, one_ne_zero,
    ite_false, ite_true, and_true, Nat.zero_max]

private theorem first_residual_ranks (r : ℕ) :
    let q := r + 1
    let b := thirdMarker q
    ω ^ b = b ∧ ord (.tree q []) < b ∧
      (semSteps.bracket (markerB q) 2 < twoVertexRank q ∧ twoVertexRank q < b) ∧
      norm (ord (.tree q [])) = 2 ∧ norm (ord (trimTree q [.word (.tree q [])])) = 4 := by
  dsimp only
  let q := r + 1
  let a := levelAt r
  let u := ord (.word (.tree q []))
  let t := oT q [a]
  have ha : a < limitOrdinal := collapse_level_lt_top (r + 1)
  have ht : t < limitOrdinal := oT_lt_top q (by simpa using ha)
  have hau : a < u := by
    unfold u
    rw [ord, ord_leaf_level]
    apply lt_oT (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨Omega_pos goodOmega_omegaOne, ha.trans top_lt_big⟩)
    simp [a]
  have hut : u < t := by
    unfold u
    rw [ord, ord_leaf_level]
    have hat : a < t := lt_oT (by simpa using ha.trans top_lt_big) (by simp)
    have htpos : 0 < t := (eps_pos (collapse_level_eps r)).trans hat
    exact oT_lt_cross (Nat.succ_pos r) (by simpa using ha.trans top_lt_big)
      (by simpa [a] using And.intro htpos hat)
  have hte : ω ^ oT q [t] = oT q [t] := oT_eps q (by simpa using ht.trans top_lt_big)
  have htlt : t < oT q [t] := lt_oT (by simpa using ht.trans top_lt_big) (by simp)
  have hmid : oT q [u] < oT q [t] :=
    oT_lt_mid q (A := []) (A' := []) (B := []) rfl
      (by simpa using ht.trans top_lt_big) hut (by simpa using hut.trans htlt)
  have huBig : u < big := (ord_lt_top (.word (.tree q []))).trans top_lt_big
  have u_lt_R : u < oT q [u] := lt_oT (by simpa using huBig) (by simp)
  have hsecond : t < oT q [u] :=
    oT_lt_mid q (A := []) (A' := []) (B := []) rfl
      (by simpa using huBig) hau (by simpa using hau.trans u_lt_R)
  have hRn : norm (oT q [u]) = 4 := by
    have hu := ord_lt_top (.word (.tree q []))
    rw [norm_singleton_oT r (hu.trans top_lt_big) ((eps_one_lt (collapse_level_eps r)).trans hau)
      hu, norm_word_level]
  unfold twoVertexRank
  rw [secondMarker_eq r, thirdMarker_eq r, ord_leaf_level, ord_trimTree]
  have htree : ord (.tree q [.word (.tree q [])]) = oT q [u] := by rw [ord]; rfl
  rw [htree]
  exact ⟨hte, (hau.trans hut).trans htlt, ⟨hsecond, hmid⟩, norm_collapse_level q, hRn⟩

theorem level_lt_thirdMarker {k : ℕ} (hk : 1 ≤ k) :
    collapse (weight * (k : Ordinal.{0})) < thirdMarker k := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  change levelAt r < thirdMarker (r + 1)
  rw [← ord_leaf_level r]
  exact (first_residual_ranks r).2.1

/-- The two-vertex residual rank lies strictly between canonical entries 2 and 3. -/
theorem two_vertex_rank_between {q : ℕ} (hq : 1 ≤ q) :
    semSteps.bracket (markerB q) 2 < twoVertexRank q ∧ twoVertexRank q < thirdMarker q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  exact (first_residual_ranks r).2.2.1

/-- Three is the first canonical row index whose entry exceeds both residual ranks. -/
theorem first_residual_least_marker_index {q : ℕ} (hq : 1 ≤ q) :
    IsLeast {j : ℕ | collapse (weight * q) < semSteps.bracket (markerB q) j ∧
      twoVertexRank q < semSteps.bracket (markerB q) j} 3 := by
  obtain ⟨hsecond, hthird⟩ := two_vertex_rank_between hq
  refine ⟨⟨level_lt_thirdMarker hq, hthird⟩, ?_⟩
  intro j hj
  have hrow := sem_strictMono (markerB_lt_limit q).le (eps_limit (marker_bounds q).1)
  by_contra! hlt
  have hj2 : j ≤ 2 := by omega
  exact (hrow.monotone hj2).not_gt (hsecond.trans hj.2)

/-- Both possible first residuals are epsilon numbers of norm at most four,
bounded above by `twoVertexRank (r + 1)`. -/
private theorem first_step_le_twoVertexRank (r : ℕ) (t₀ : T (Fin ((r + 1) + 1))) (ht₀ : t₀.size ≤ 2) :
    ∃ z : Residual (.tree ((r + 1) + 1) []) (encT t₀),
      ω ^ ord z.target = ord z.target ∧
      ord z.target ≤ twoVertexRank (r + 1) ∧ norm (ord z.target) ≤ 4 := by
  let q := r + 1
  obtain ⟨_, _, ⟨hsecond, _⟩, nleaf, nnode⟩ := first_residual_ranks r
  have hleaf_lt : ord (.tree q []) < twoVertexRank q := by
    rw [ord_leaf_level]
    have ha : levelAt r < semSteps.bracket (markerB q) 2 := by
      rw [secondMarker_eq r]
      exact lt_oT (by simpa using (collapse_level_lt_top q).trans top_lt_big) (by simp)
    exact ha.trans hsecond
  have htwo_eps : ω ^ twoVertexRank q = twoVertexRank q := by
    unfold twoVertexRank
    have htree : ord (trimTree q [.word (.tree q [])]) = oT q [ord (.word (.tree q []))] := by
      rw [ord_trimTree]; simp [ord]
    rw [htree]
    exact oT_eps q (by simpa using (ord_lt_top (.word (.tree q []))).trans top_lt_big)
  obtain ⟨z, h | h⟩ := first_residual_shapes t₀ ht₀
  · exact ⟨z, h ▸ ord_leaf_level r ▸ collapse_level_eps r, h ▸ hleaf_lt.le,
      h ▸ nleaf.le.trans (by decide)⟩
  · exact ⟨z, h ▸ htwo_eps, h ▸ le_rfl, h ▸ nnode.le⟩

/-- Both possible first residuals lie below the canonical third marker entry and
have norm at most four. -/
theorem first_step_below_thirdMarker (r : ℕ) (t₀ : T (Fin ((r + 1) + 1))) (ht₀ : t₀.size ≤ 2) :
    ∃ z : Residual (.tree ((r + 1) + 1) []) (encT t₀),
      ord z.target < thirdMarker (r + 1) ∧ norm (ord z.target) ≤ 4 := by
  obtain ⟨z, _, hle, hn⟩ := first_step_le_twoVertexRank r t₀ ht₀
  exact ⟨z, hle.trans_lt (first_residual_ranks r).2.2.1.2, hn⟩

/-- The former first-residual estimate follows from the refined rank. -/
theorem first_step_below_marker {q : ℕ} (hq : 1 ≤ q) (t₀ : T (Fin (q + 1))) (ht₀ : t₀.size ≤ 2) :
    ∃ r₀ : Residual (.tree (q + 1) []) (encT t₀),
      ord r₀.target < markerB q ∧ norm (ord r₀.target) ≤ 11 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  obtain ⟨z, hz, hn⟩ := first_step_below_thirdMarker r t₀ ht₀
  exact ⟨z, hz.trans (thirdMarker_lt_marker _), by omega⟩

/-- Five-step epsilon-number ladder between `twoVertexRank q` and `thirdMarker q`
with norms `(4, 6, 5, 4, 3)` (ascending along the descent `thirdMarker → ε₁ → ηΩ → ηω → η₂ → ρ`),
used to drop the `thirdMarker` input threshold from `55` to `3`. -/
private theorem residual_ladder (r : ℕ) :
    let q := r + 1
    let ρ := residualCollapse q
    ∃ η₂ ηω ηΩ ε₁ : Ordinal.{0},
      ω ^ ρ = ρ ∧ ω ^ η₂ = η₂ ∧ ω ^ ηω = ηω ∧ ω ^ ηΩ = ηΩ ∧ ω ^ ε₁ = ε₁ ∧
      twoVertexRank q < ρ ∧ ρ < η₂ ∧ η₂ < ηω ∧ ηω < ηΩ ∧ ηΩ < ε₁ ∧ ε₁ < thirdMarker q ∧
      ρ < limitOrdinal ∧ η₂ < limitOrdinal ∧ ηω < limitOrdinal ∧ ηΩ < limitOrdinal ∧ ε₁ < limitOrdinal ∧
      norm ρ = 4 ∧ norm η₂ = 6 ∧ norm ηω = 5 ∧ norm ηΩ = 4 ∧ norm ε₁ = 3 := by
  dsimp only
  let q := r + 1
  let a := levelAt r
  have ha_top : a < limitOrdinal := collapse_level_lt_top q
  have ha_big : a < big := ha_top.trans top_lt_big
  have ha_eps : ω ^ a = a := collapse_level_eps r
  have h1_top : (1 : Ordinal.{0}) < limitOrdinal := eps_one_lt top_epsilon
  have h2_top : (2 : Ordinal.{0}) < limitOrdinal :=
    (natCast_lt_omega0 2).trans omega_lt_top
  have hω_top : (ω : Ordinal.{0}) < limitOrdinal := omega_lt_top
  let u := oT 0 [0, a]
  let δ₁ := oT 0 [1, a]
  let δ₂ := oT 0 [2, a]
  let δω := oT 0 [ω, a]
  let δΩ := oT 0 [0, 0, a]
  let α₁ := oT q [1]
  let t := oT q [a]
  have hu_eq : ord (.word (.tree q [])) = u := by
    rw [ord, ord_leaf_level]
  have hδ₁_top : δ₁ < limitOrdinal := oT_lt_top 0 fun x hx => by
    rcases (by simpa using hx : x = 1 ∨ x = a) with rfl | rfl <;> assumption
  have hδ₂_top : δ₂ < limitOrdinal := oT_lt_top 0 fun x hx => by
    rcases (by simpa using hx : x = 2 ∨ x = a) with rfl | rfl <;> assumption
  have hδω_top : δω < limitOrdinal := oT_lt_top 0 fun x hx => by
    rcases (by simpa using hx : x = ω ∨ x = a) with rfl | rfl <;> assumption
  have hδΩ_top : δΩ < limitOrdinal := oT_lt_top 0 fun x hx => by
    rcases (by simpa using hx : x = 0 ∨ x = a) with rfl | rfl
    · exact eps_pos top_epsilon
    · exact ha_top
  have hα₁_top : α₁ < limitOrdinal := oT_lt_top q fun x hx => by
    obtain rfl := List.mem_singleton.1 hx; exact h1_top
  have ht_top : t < limitOrdinal := oT_lt_top q fun x hx => by
    obtain rfl := List.mem_singleton.1 hx; exact ha_top
  have hδ₁_eps : ω ^ δ₁ = δ₁ := oT_eps 0 fun x hx => by
    rcases (by simpa using hx : x = 1 ∨ x = a) with rfl | rfl
    · exact h1_top.trans top_lt_big
    · exact ha_big
  have hδ₂_eps : ω ^ δ₂ = δ₂ := oT_eps 0 fun x hx => by
    rcases (by simpa using hx : x = 2 ∨ x = a) with rfl | rfl
    · exact h2_top.trans top_lt_big
    · exact ha_big
  have hδω_eps : ω ^ δω = δω := oT_eps 0 fun x hx => by
    rcases (by simpa using hx : x = ω ∨ x = a) with rfl | rfl
    · exact omega0_lt_omegaOne
    · exact ha_big
  have hδΩ_eps : ω ^ δΩ = δΩ := oT_eps 0 fun x hx => by
    rcases (by simpa using hx : x = 0 ∨ x = a) with rfl | rfl
    · exact Omega_pos goodOmega_omegaOne
    · exact ha_big
  have hα₁_eps : ω ^ α₁ = α₁ := oT_eps q fun x hx => by
    obtain rfl := List.mem_singleton.1 hx; exact h1_top.trans top_lt_big
  have ht_eps : ω ^ t = t := oT_eps q fun x hx => by
    obtain rfl := List.mem_singleton.1 hx; exact ha_big
  have hδ₁_n : norm δ₁ = 3 := by
    simpa [δ₁, a, norm_one] using norm_oT0_pair r zero_lt_one h1_top
  have hδ₂_n : norm δ₂ = 5 := by
    have h2n : norm (2 : Ordinal.{0}) = 4 := by simpa using norm_nat (k := 2) (by decide)
    simpa [δ₂, a, h2n] using norm_oT0_pair r (by norm_cast : (0 : Ordinal.{0}) < 2) h2_top
  have hδω_n : norm δω = 4 := by
    have hωn : norm (ω : Ordinal.{0}) = 3 := by simpa using norm_omega_pow 1
    simpa [δω, a, hωn] using norm_oT0_pair r omega0_pos hω_top
  have hδΩ_n : norm δΩ = 3 := norm_oT0_sq r
  have hα₁_n : norm α₁ = 2 := norm_oT_one r
  have hu_lt_δ₁ : u < δ₁ :=
    oT_lt_mid 0 (A := []) (A' := []) (B := [a]) rfl
      (fun x hx => by rcases (by simpa using hx : x = 1 ∨ x = a) with rfl | rfl; exact h1_top.trans top_lt_big; exact ha_big)
      zero_lt_one
      (fun x hx => by
        rcases (by simpa using hx : x = 0 ∨ x = a) with rfl | rfl
        · exact eps_pos hδ₁_eps
        · exact lt_oT (fun y hy => by rcases (by simpa using hy : y = 1 ∨ y = a) with rfl | rfl; exact h1_top.trans top_lt_big; exact ha_big) (by simp [a]))
  have hδ₁_lt_δ₂ : δ₁ < δ₂ :=
    oT_lt_mid 0 (A := []) (A' := []) (B := [a]) rfl
      (fun x hx => by rcases (by simpa using hx : x = 2 ∨ x = a) with rfl | rfl; exact h2_top.trans top_lt_big; exact ha_big)
      (by norm_cast : (1 : Ordinal.{0}) < 2)
      (fun x hx => by
        rcases (by simpa using hx : x = 1 ∨ x = a) with rfl | rfl
        · exact eps_one_lt hδ₂_eps
        · exact lt_oT (fun y hy => by rcases (by simpa using hy : y = 2 ∨ y = a) with rfl | rfl; exact h2_top.trans top_lt_big; exact ha_big) (by simp [a]))
  have hδ₂_lt_δω : δ₂ < δω :=
    oT_lt_mid 0 (A := []) (A' := []) (B := [a]) rfl
      (fun x hx => by rcases (by simpa using hx : x = ω ∨ x = a) with rfl | rfl; exact omega0_lt_omegaOne; exact ha_big)
      (natCast_lt_omega0 2)
      (fun x hx => by
        rcases (by simpa using hx : x = 2 ∨ x = a) with rfl | rfl
        · exact (natCast_lt_omega0 2).trans (omega0_lt_of_omega0_opow_eq_self hδω_eps)
        · exact lt_oT (fun y hy => by rcases (by simpa using hy : y = ω ∨ y = a) with rfl | rfl; exact omega0_lt_omegaOne; exact ha_big) (by simp [a]))
  have hδω_lt_δΩ : δω < δΩ := by
    have hpad : δω = oT 0 [ω, a, 0] := by
      simp [δω, oT, pack]
    have ha_lt_δΩ : a < δΩ :=
      lt_oT (fun x hx => by rcases (by simpa using hx : x = 0 ∨ x = a) with rfl | rfl; exact Omega_pos goodOmega_omegaOne; exact ha_big)
        (by simp [a])
    rw [hpad]
    exact oT_lt_mid 0 (A := [0, 0]) (A' := [ω, a]) (B := []) rfl
      (fun x hx => by rcases (by simpa using hx : x = 0 ∨ x = a) with rfl | rfl; exact Omega_pos goodOmega_omegaOne; exact ha_big)
      (eps_pos ha_eps)
      (fun x hx => by
        rcases (by simpa using hx : x = ω ∨ x = a ∨ x = 0) with rfl | rfl | rfl
        · exact omega0_lt_of_omega0_opow_eq_self hδΩ_eps
        · exact ha_lt_δΩ
        · exact eps_pos hδΩ_eps)
  have hδΩ_lt_α₁ : δΩ < α₁ := by
    have ha_lt_α₁ : a < α₁ := by
      have h0 : weight * (q : Ordinal.{0}) < weight * (q : Ordinal.{0}) + 1 :=
        lt_add_of_pos_right _ zero_lt_one
      have hq1_ep : weight * (q : Ordinal.{0}) + 1 < endpoint :=
        W_mul_add_lt_omega ((one_lt_Omega goodOmega_omegaOne).trans_le big_le_weight)
      rw [show α₁ = collapse (weight * (q : Ordinal.{0}) + 1) from singleton_oT r 1]
      refine (collapse_lt_iff h0 hq1_ep.le).2
        ((affordable_epsilon (h0.le.trans hq1_ep.le) (singleton_oT r 1 ▸ hα₁_eps)).2 fun j => ?_)
      have hdig0 : dig big j (weight * (q : Ordinal.{0})) = 0 := by
        simpa [weight] using dig_W_mul_add (Ω := big) (i := q) (m := j) (η := 0)
      rw [hdig0]; exact eps_pos (singleton_oT r 1 ▸ hα₁_eps)
    exact oT_lt_cross (Nat.succ_pos r)
      (fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact h1_top.trans top_lt_big)
      (fun x hx => by
        rcases (by simpa using hx : x = 0 ∨ x = a) with rfl | rfl
        · exact eps_pos hα₁_eps
        · exact ha_lt_α₁)
  have hα₁_lt_t : α₁ < t :=
    oT_lt_mid q (A := []) (A' := []) (B := []) rfl
      (fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact ha_big)
      (eps_one_lt ha_eps)
      (fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact eps_one_lt ht_eps)
  have lift_lt : ∀ {x y : Ordinal.{0}}, y < limitOrdinal → x < y → oT q [x] < oT q [y] :=
    fun hy hxy =>
      oT_lt_mid q (A := []) (A' := []) (B := []) rfl (by simpa using hy.trans top_lt_big) hxy
        (by simpa using hxy.trans (lt_oT (by simpa using hy.trans top_lt_big) (by simp)))
  have hρ_eq : residualCollapse q = oT q [δ₁] := by
    dsimp only [residualCollapse, δ₁]
    rw [singleton_oT r, oT0_pair_eq r 1]
  have hR_eq : twoVertexRank q = oT q [u] := by
    unfold twoVertexRank; rw [ord_trimTree]; simp [ord, hu_eq]
  refine ⟨oT q [δ₂], oT q [δω], oT q [δΩ], oT q [α₁], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hρ_eq ▸ oT_eps q (by simpa using hδ₁_top.trans top_lt_big)
  · exact oT_eps q (by simpa using hδ₂_top.trans top_lt_big)
  · exact oT_eps q (by simpa using hδω_top.trans top_lt_big)
  · exact oT_eps q (by simpa using hδΩ_top.trans top_lt_big)
  · exact oT_eps q (by simpa using hα₁_top.trans top_lt_big)
  · rw [hR_eq, hρ_eq]; exact lift_lt hδ₁_top hu_lt_δ₁
  · rw [hρ_eq]; exact lift_lt hδ₂_top hδ₁_lt_δ₂
  · exact lift_lt hδω_top hδ₂_lt_δω
  · exact lift_lt hδΩ_top hδω_lt_δΩ
  · exact lift_lt hα₁_top hδΩ_lt_α₁
  · rw [thirdMarker_eq r]; exact lift_lt ht_top hα₁_lt_t
  · exact hρ_eq ▸ oT_lt_top q (by simpa using hδ₁_top)
  · exact oT_lt_top q (by simpa using hδ₂_top)
  · exact oT_lt_top q (by simpa using hδω_top)
  · exact oT_lt_top q (by simpa using hδΩ_top)
  · exact oT_lt_top q (by simpa using hα₁_top)
  · rw [hρ_eq, norm_singleton_oT r (hδ₁_top.trans top_lt_big) (eps_one_lt hδ₁_eps) hδ₁_top, hδ₁_n]
  · rw [norm_singleton_oT r (hδ₂_top.trans top_lt_big) (eps_one_lt hδ₂_eps) hδ₂_top, hδ₂_n]
  · rw [norm_singleton_oT r (hδω_top.trans top_lt_big) (eps_one_lt hδω_eps) hδω_top, hδω_n]
  · rw [norm_singleton_oT r (hδΩ_top.trans top_lt_big) (eps_one_lt hδΩ_eps) hδΩ_top, hδΩ_n]
  · rw [norm_singleton_oT r (hα₁_top.trans top_lt_big) (eps_one_lt hα₁_eps) hα₁_top, hα₁_n]

/-- The direct residual-collapse ordinal `ρ_q` sits strictly between the two-vertex
residual rank `R_q` and the canonical third marker entry `b_q{3}`. -/
theorem residualCollapse_between {q : ℕ} (hq : 1 ≤ q) :
    twoVertexRank q < residualCollapse q ∧ residualCollapse q < thirdMarker q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, _⟩ := residual_ladder r
  exact ⟨h1, h2.trans (h3.trans (h4.trans (h5.trans h6)))⟩

/-! ## 3. Marker-iteration upper bound (generic over `GoodFS` + Ackermann gap) -/

/-- Any epsilon number strictly above `twoVertexRank (r + 1)` bounds `TREE(r + 3)` at
every input `w ≥ 16`, using only `(G3)` and `(G4)`. -/
private theorem bad_length_lt_above_residuals_ge16 {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {r m₂ : ℕ} {checkpoint : Ordinal.{0}} (ep : ω ^ checkpoint = checkpoint)
    (htop : checkpoint < limitOrdinal) (hrank : twoVertexRank (r + 1) < checkpoint)
    (hm₂ : 16 ≤ m₂) (xs : List (T (Fin (r + 3)))) (h : Bad xs) :
    xs.length < hardy fs checkpoint m₂ := by
  let q := r + 1
  let m₃ := hardy fs checkpoint m₂
  have hm₃_ge : m₂ ≤ m₃ := le_hardy _ _ m₂
  change xs.length < m₃
  cases hlen : xs.length with
  | zero => omega
  | succ m =>
    obtain ⟨ys, hys, hys_len⟩ := (treege_succ_iff (q + 1) m).1 ⟨xs, h, hlen⟩
    cases ys with
    | nil => simp only [List.length_nil] at hys_len; omega
    | cons t₀ tail =>
      have ht₀ : t₀.size ≤ 2 := by have := hys.size_le 0 (by simp); simpa using this
      obtain ⟨r₀, hr₀_eps, hr₀_le, hnorm₀⟩ := first_step_le_twoVertexRank r t₀ ht₀
      let a := ord r₀.target
      have ha_lt : a < checkpoint := hr₀_le.trans_lt hrank
      have hω3_lt_a : ω ^ (3 : Ordinal.{0}) < a :=
        eps_opow_lt hr₀_eps ((natCast_lt_omega0 3).trans (omega0_lt_of_omega0_opow_eq_self hr₀_eps))
      have hω2_lt_ω3 : ω ^ (2 : Ordinal.{0}) < ω ^ (3 : Ordinal.{0}) :=
        (isNormal_opow one_lt_omega0).strictMono (by norm_cast)
      have hω32_lt_a : ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0}) < a :=
        eps_principal hr₀_eps hω3_lt_a (hω2_lt_ω3.trans hω3_lt_a)
      have hpad_lt : a + ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0}) < checkpoint := by
        rw [add_assoc]
        exact eps_principal ep ha_lt (hω32_lt_a.trans ha_lt)
      have hnorm_ω32 : norm (ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0})) = 12 := by
        have hne : ω ^ (2 : Ordinal.{0}) ≠ 0 := (opow_pos _ omega0_pos).ne'
        have hp : ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0}) < ω ^ (3 : Ordinal.{0}) * ω := by
          rw [← opow_add_one]
          exact isPrincipal_add_omega0_opow (3 + 1)
            ((isNormal_opow one_lt_omega0).strictMono (by norm_cast))
            ((isNormal_opow one_lt_omega0).strictMono (by norm_cast))
        rw [norm_sum_cnf hne hp]
        have h7 : norm (ω ^ (3 : Ordinal.{0})) = 7 := by simpa using norm_omega_pow 3
        have h5 : norm (ω ^ (2 : Ordinal.{0})) = 5 := by simpa using norm_omega_pow 2
        omega
      have hnorm_pad : norm (a + ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0})) ≤ m₂ := by
        rw [add_assoc, norm_eps_add hr₀_eps
          (pos_iff_ne_zero.1 ((opow_pos _ omega0_pos).trans_le le_self_add)) hω32_lt_a, hnorm_ω32]
        omega
      obtain ⟨w₁, hw₁, enter₁⟩ := hhit (x := m₂) htop hpad_lt hnorm_pad
      have ha_mul2_a : ω ^ (2 : Ordinal.{0}) * a = a := by
        simpa using omega_pow_mul_eps (d := 2) hr₀_eps
      have ha_mul2 : ω ^ (2 : Ordinal.{0}) * (a + ω) = a + ω ^ (3 : Ordinal.{0}) := by
        rw [mul_add, ha_mul2_a, ← opow_add_one]
        norm_cast
      have ha_mul3 : ω ^ (3 : Ordinal.{0}) * a = a := by
        simpa using omega_pow_mul_eps (d := 3) hr₀_eps
      have ha3_top : ω ^ ((2 : ℕ) : Ordinal.{0}) * (a + ω) < limitOrdinal := by
        simpa [ha_mul2] using (eps_principal ep ha_lt (hω3_lt_a.trans ha_lt)).trans htop
      have hstep2 : hardy fs (a + ω ^ (3 : Ordinal.{0}) + ω ^ (2 : Ordinal.{0})) w₁ =
          hardy fs (a + ω ^ (3 : Ordinal.{0})) (fgh 2 w₁) := by
        have h2 := hadd (d := 2) (α := a + ω) ha3_top w₁
        simpa [ha_mul2] using h2
      have enter : hardy fs checkpoint m₂ =
          hardy fs (ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0})) (fgh 2 w₁) := by
        rw [enter₁, hstep2, ha_mul3]
      let w₀ := fgh 2 w₁
      have hw₀ : 4 * norm a + 40 ≤ w₀ := by
        change 4 * norm a + 40 ≤ fgh 2 w₁
        rw [fgh_two]
        have hpow : 16 ≤ 2 ^ w₁ :=
          (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
        nlinarith
      have hbad_all : BadR (le (.tree (q + 1) [])) ((t₀ :: tail).map encT) :=
        badR_encT fun i j hij hj => hys.no_emb i j hj hij
      have hnot₀ : ∀ j (hj : j < tail.length), ¬ le (.tree (q + 1) []) (encT t₀) (encT tail[j]) :=
        fun j hj => by simpa using (badR_cons.1 hbad_all).1 (encT tail[j]) (List.mem_map_of_mem (List.getElem_mem hj))
      let tail' : List Val := tail.map (r₀.map ∘ encT)
      have hmem' : ∀ u ∈ tail', Mem r₀.target u := fun u hu => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        exact r₀.mem _ (Mem_encT _) (hnot₀ j hj)
      have hwt' : ∀ i (hi : i < tail'.length), tail'[i].wt ≤ w₀ + 3 * i := fun i hi => by
        have hi' : i < tail.length := by simpa [tail'] using hi
        simp only [tail', List.getElem_map, Function.comp_apply]
        have h1 := r₀.wt_le _ (Mem_encT _) (hnot₀ i hi')
        have h2 := wt_encT tail[i]
        have h3 : tail[i].size ≤ i + 3 := by
          have := hys.size_le (i + 1) (by simpa using hi')
          simpa [List.getElem_cons_succ] using this
        omega
      have hbad' : BadR (le r₀.target) tail' := fun a b hab hb => by
        have hb' : b < tail.length := by simpa [tail'] using hb
        have ha' : a < tail.length := hab.trans hb'
        simp only [tail', List.getElem_map, Function.comp_apply]
        intro hle
        have h0 := r₀.reflect _ _ (Mem_encT _) (hnot₀ a ha') (Mem_encT _) (hnot₀ b hb') hle
        have := hbad_all (a + 1) (b + 1) (Nat.add_lt_add_right hab 1) (by simpa using hb')
        simp only [List.getElem_map, List.getElem_cons_succ] at this
        exact this h0
      have hrec := nqo_bad_length_le_of_step hhit hadd a r₀.target r₀.wf rfl tail' w₀
        hw₀ hmem' hwt' hbad'
      have hm3_eq : m₃ = hardy fs (ω ^ (3 : Ordinal.{0}) * a + ω ^ (3 : Ordinal.{0})) w₀ := enter
      simp only [List.length_map, tail'] at hrec
      simp only [List.length_cons] at hys_len
      omega

/-- Five-step norm ladder: starting at `w ≥ 3` from any ordinal `≥ thirdMarker (r + 1)`
below `Λ`, the Hardy computation passes through `residualCollapse (r + 1)` with clock `≥ 16`. -/
private theorem thirdMarker_reaches_residualCollapse {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {r w : ℕ} {checkpoint : Ordinal.{0}}
    (htop : checkpoint < limitOrdinal) (hthird : thirdMarker (r + 1) ≤ checkpoint)
    (hw : 3 ≤ w) :
    ∃ w' ≥ 16, hardy fs checkpoint w = hardy fs (residualCollapse (r + 1)) w' := by
  let q := r + 1
  let ρ := residualCollapse q
  obtain ⟨η₂, ηω, ηΩ, ε₁, hρ_eps, hη₂_eps, hηω_eps, hηΩ_eps, hε₁_eps, _, hρ_lt_η₂, hη₂_lt_ηω,
    hηω_lt_ηΩ, hηΩ_lt_ε₁, hε₁_lt_third, hρ_top, hη₂_top, hηω_top, hηΩ_top, hε₁_top, hρ_n, hη₂_n,
    hηω_n, hηΩ_n, hε₁_n⟩ := residual_ladder r
  obtain ⟨w₁, hw₁, e₁⟩ := hhit (x := w) htop (hε₁_lt_third.trans_le hthird) (by omega)
  obtain ⟨w₂, hw₂, e₂⟩ := hhit (x := w₁) hε₁_top hηΩ_lt_ε₁ (by omega)
  obtain ⟨w₃, hw₃, e₃⟩ := hhit (x := w₂) hηΩ_top hηω_lt_ηΩ (by omega)
  obtain ⟨w₄, hw₄, e₄⟩ := hhit (x := w₃) hηω_top hη₂_lt_ηω (by omega)
  have hρω_lt : ρ + ω < η₂ :=
    eps_principal hη₂_eps hρ_lt_η₂ (omega0_lt_of_omega0_opow_eq_self hη₂_eps)
  have hρω_n : norm (ρ + ω) = 7 := by
    have hω3 : norm (ω : Ordinal.{0}) = 3 := by simpa using norm_omega_pow 1
    rw [norm_eps_add hρ_eps omega0_ne_zero (omega0_lt_of_omega0_opow_eq_self hρ_eps), hρ_n, hω3]
  obtain ⟨w₅, hw₅, e₅⟩ := hhit (x := w₄) hη₂_top hρω_lt (by omega)
  have hmul1 : ω ^ ((1 : ℕ) : Ordinal.{0}) * ρ = ρ := omega_pow_mul_eps (d := 1) hρ_eps
  have hmul1_top : ω ^ ((1 : ℕ) : Ordinal.{0}) * ρ < limitOrdinal := hmul1.symm ▸ hρ_top
  have e₆ : hardy fs (ρ + ω) w₅ = hardy fs ρ (2 * w₅) := by
    have h := hadd (d := 1) (α := ρ) hmul1_top w₅
    rw [hmul1] at h
    simpa [fgh_one] using h
  exact ⟨2 * w₅, by omega, e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆))))⟩

private theorem bad_length_lt_above_residuals {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {r m₂ : ℕ} {checkpoint : Ordinal.{0}}
    (htop : checkpoint < limitOrdinal) (hthird : thirdMarker (r + 1) ≤ checkpoint)
    (hm₂ : 3 ≤ m₂) (xs : List (T (Fin (r + 3)))) (h : Bad xs) :
    xs.length < hardy fs checkpoint m₂ := by
  obtain ⟨w', hw', heq⟩ := thirdMarker_reaches_residualCollapse hhit hadd htop hthird hm₂
  rw [heq]
  obtain ⟨_, _, _, _, hρ_eps, _, _, _, _, hR_lt_ρ, _, _, _, _, _, hρ_top, _⟩ := residual_ladder r
  exact bad_length_lt_above_residuals_ge16 hhit hadd hρ_eps hρ_top hR_lt_ρ hw' xs h

/-- The original marker is also above both first residuals, from input `3` onward. -/
private theorem marker_bad_length_lt {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {r m₂ : ℕ} (hm₂ : 3 ≤ m₂) (xs : List (T (Fin (r + 3)))) (h : Bad xs) :
    xs.length < hardy fs (markerB (r + 1)) m₂ := by
  exact bad_length_lt_above_residuals hhit hadd (markerB_lt_limit _)
    (thirdMarker_lt_marker _).le hm₂ xs h

/-- Three marker iterations already strictly exceed `xs.length` for any fundamental-sequence
system satisfying global regularity, additive `ω^d`-padding, and `e · ω` iteration. -/
private theorem marker_stage {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    (heps : ∀ {e : Ordinal.{0}}, ω ^ e = e → e < limitOrdinal → ∀ n,
      hardy fs (e * ω) n = (hardy fs e)^[n] n)
    {r x : ℕ} (hx : 2 ≤ x) (xs : List (T (Fin (r + 3)))) (h : Bad xs) :
    ∃ y ≥ 4,
      hardy fs (levelAt (r + 1)) x = (hardy fs (markerB (r + 1)))^[y] y ∧
      200 ≤ (hardy fs (markerB (r + 1)))^[2] y ∧
      xs.length < (hardy fs (markerB (r + 1)))^[3] y := by
  let q := r + 1
  have hq : 1 ≤ q := Nat.succ_pos r
  obtain ⟨ep, lt, hl, top⟩ := marker_bounds q
  obtain ⟨u, hu, first⟩ := hhit (x := x) top hl (by rw [norm_markerHigh hq]; omega)
  obtain ⟨y, hy, second⟩ := hhit (x := u) (hl.trans top) lt (by rw [norm_markerB_mul_omega hq]; omega)
  have hlevel : hardy fs (levelAt q) x = (hardy fs (markerB q))^[y] y := by
    rw [first.trans second, heps ep (markerB_lt_limit q) y]
  let H := hardy fs (markerB q)
  let m₁ := H y
  let m₂ := H m₁
  let m₃ := H m₂
  have hm₁ : 10 ≤ m₁ := by
    have hω_lt : (ω : Ordinal.{0}) < markerB q := omega0_lt_of_omega0_opow_eq_self ep
    have hnω : norm (ω : Ordinal.{0}) = 3 := by simpa using norm_omega_pow 1
    obtain ⟨v, hv, go⟩ := hhit (x := y) (markerB_lt_limit q) hω_lt (by omega)
    have hev : hardy fs (ω : Ordinal.{0}) v = 2 * v := by
      simpa [fgh_one] using hardy_omega_pow_of_add_block hadd 1 v
    change 10 ≤ hardy fs (markerB q) y
    rw [go, hev]; omega
  have hm₂ : 200 ≤ m₂ := by
    have hω2_lt : ω ^ (2 : Ordinal.{0}) < markerB q :=
      eps_opow_lt ep ((natCast_lt_omega0 2).trans (omega0_lt_of_omega0_opow_eq_self ep))
    have hnω2 : norm (ω ^ (2 : Ordinal.{0})) = 5 := by simpa using norm_omega_pow 2
    obtain ⟨w, hw, go⟩ := hhit (x := m₁) (markerB_lt_limit q) hω2_lt (by omega)
    have hev : hardy fs (ω ^ (2 : Ordinal.{0})) w = 2 ^ w * w := by
      simpa [fgh_two] using hardy_omega_pow_of_add_block hadd 2 w
    change 200 ≤ hardy fs (markerB q) m₁
    rw [go, hev]
    have hpow : 64 ≤ 2 ^ w :=
      (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right (by decide) (by omega))
    nlinarith
  have hlen_lt : xs.length < m₃ := marker_bad_length_lt hhit hadd (by omega) xs h
  exact ⟨y, by omega, hlevel, hm₂, hlen_lt⟩

/-- Any ordinal above the Ackermann level can finish the computation once its clock
has reached both the target length and the norm of `ω^ω`. -/
private theorem ackermann_lt_hardy_of_clock {a : Ordinal.{0}} {k z : ℕ}
    (ha : a < limitOrdinal) (hlt : ω ^ (ω : Ordinal.{0}) < a) (hk : k ≤ z) (hz : 4 ≤ z) :
    hardy semSteps (ω ^ (ω : Ordinal.{0})) k < hardy semSteps a z := by
  obtain ⟨w, hw, go⟩ := hit_norm (x := z) ha hlt (by simpa only [norm_omega_omega] using hz)
  rw [go.same_output, omega_omega_eval, omega_omega_eval]
  exact fgh_diag_lt (hk.trans_lt hw) (by omega)

/-- Three marker iterations give the level bound assuming (G3), (G4), and (G5). -/
private theorem bad_length_lt_hardy_level_of_step {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    (heps : ∀ {e : Ordinal.{0}}, ω ^ e = e → e < limitOrdinal → ∀ n,
      hardy fs (e * ω) n = (hardy fs e)^[n] n)
    {n x : ℕ} (hn : 3 ≤ n) (hx : 2 ≤ x) (xs : List (T (Fin n))) (h : Bad xs) :
    xs.length < hardy fs (collapse (weight * ((n - 1 : ℕ) : Ordinal.{0}))) x := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  obtain ⟨y, hy, hlevel, _, hlen_lt⟩ :=
    marker_stage hhit hadd heps hx xs h
  rw [show r + 3 - 1 = r + 1 + 1 by omega]
  change xs.length < hardy fs (levelAt (r + 1)) x
  rw [hlevel]
  exact hlen_lt.trans_le
    (Function.monotone_iterate_of_id_le (le_hardy _ _) (show 3 ≤ y by omega) y)

/-- Upper bound for bad sequences under any `GoodFS` fundamental-sequence system (`3` marker steps). -/
theorem bad_length_lt_hardy_level_of_goodFS {fs : LimitSteps} (hfs : GoodFS fs)
    {n x : ℕ} (hn : 3 ≤ n) (hx : 2 ≤ x) (xs : List (T (Fin n))) (h : Bad xs) :
    xs.length < hardy fs (collapse (weight * ((n - 1 : ℕ) : Ordinal.{0}))) x :=
  bad_length_lt_hardy_level_of_step hfs.hit_norm hfs.add_block hfs.eps_mul_omega hn hx xs h

/-- **Marker window, upper side.** For any fundamental-sequence system with global regularity
and additive `ω^d`-padding, one evaluation of `H_{b_{n-2}}`, `b_{n-2} = ϑ(Ω^ω · (n-2) + Ω)`,
at any input `w ≥ 3` exceeds the length of every bad sequence on `n ≥ 3` labels. -/
theorem bad_length_lt_hardy_marker {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {n w : ℕ} (hn : 3 ≤ n) (hw : 3 ≤ w) (xs : List (T (Fin n))) (h : Bad xs) :
    xs.length < hardy fs (collapse (weight * ((n - 2 : ℕ) : Ordinal.{0}) + big)) w := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  rw [show r + 3 - 2 = r + 1 by omega]
  exact marker_bad_length_lt hhit hadd hw xs h

/-- Four marker iterations suffice at any input `x ≥ 2`: three bound `xs.length`, and the fourth
pays the Ackermann diagonal `H_{ω^ω}(xs.length)`. -/
theorem ackermann_bad_length_lt_hardy_level {n x : ℕ} (hn : 3 ≤ n) (hx : 2 ≤ x)
    (xs : List (T (Fin n))) (h : Bad xs) :
    hardy semSteps (ω ^ (ω : Ordinal.{0})) xs.length <
      hardy semSteps (collapse (weight * ((n - 1 : ℕ) : Ordinal.{0}))) x := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  let q := r + 1
  obtain ⟨ep, _, _, _⟩ := marker_bounds q
  obtain ⟨y, hy, hlevel, hm₂, hlen_lt⟩ :=
    marker_stage sem_hit_hardy sem_add_block sem_eps_mul_omega hx xs h
  rw [show r + 3 - 1 = q + 1 by dsimp [q]]
  change hardy semSteps (ω ^ (ω : Ordinal.{0})) xs.length < hardy semSteps (levelAt q) x
  rw [hlevel]
  let H := hardy semSteps (markerB q)
  have hm₃_ge : 4 ≤ H^[3] y := (by decide : 4 ≤ 200).trans (hm₂.trans (le_hardy _ _ (H^[2] y)))
  have h₄ : H (H^[3] y) ≤ H^[y] y :=
    Function.monotone_iterate_of_id_le (f := H) (le_hardy _ _) hy y
  exact (ackermann_lt_hardy_of_clock (markerB_lt_limit q)
    (eps_opow_lt ep (omega0_lt_of_omega0_opow_eq_self ep)) hlen_lt.le hm₃_ge).trans_le h₄

/-- The upper half of the adjacent-input sandwich. -/
theorem bad_length_lt_hardy_pred {n : ℕ} (hn : 3 ≤ n) (xs : List (T (Fin n))) (h : Bad xs) :
    xs.length < hardy semSteps limitOrdinal (n - 1) := by
  rw [hardy_limit _ (eps_limit top_epsilon), sem_top]
  exact (le_hardy _ (ω ^ (ω : Ordinal.{0})) xs.length).trans_lt
    (ackermann_bad_length_lt_hardy_level hn (by omega) xs h)

/-! ## 4. Existence, uniqueness, and basic properties of `TREE(k)` -/

theorem existsUnique_isTREE (k : ℕ) : ∃! m, IsTREE k m := by
  have uniq : ∀ m₁ m₂, IsTREE k m₁ → IsTREE k m₂ → m₁ = m₂ := fun m₁ m₂ h₁ h₂ => by
    obtain ⟨s₁, hs₁, hl₁⟩ := h₁.1
    obtain ⟨s₂, hs₂, hl₂⟩ := h₂.1
    have := h₁.2 s₂ hs₂
    have := h₂.2 s₁ hs₁
    omega
  match k with
  | 0 =>
    refine ⟨0, ⟨⟨[], ⟨by simp, by simp⟩, rfl⟩, fun xs _ => ?_⟩, fun m hm => (uniq 0 m ?_ hm).symm⟩
    · cases xs with
      | nil => simp
      | cons t _ => cases t with | node a _ => exact a.elim0
    · exact ⟨⟨[], ⟨by simp, by simp⟩, rfl⟩, fun xs _ => by
        cases xs with
        | nil => simp
        | cons t _ => cases t with | node a _ => exact a.elim0⟩
  | 1 => exact ⟨1, TREE_one, fun m hm => (uniq 1 m TREE_one hm).symm⟩
  | 2 => exact ⟨3, TREE_two, fun m hm => (uniq 3 m TREE_two hm).symm⟩
  | r + 3 =>
    have hbdd : ∀ xs : List (T (Fin (r + 3))), Bad xs →
        xs.length ≤ hardy semSteps limitOrdinal (r + 2) := fun xs h =>
      (bad_length_lt_hardy_pred (by omega) xs h).le
    have hex : ∃ m, IsTREE (r + 3) m := by
      let S := {m : ℕ | TREEge (r + 3) m}
      have hne : S.Nonempty := ⟨0, [], ⟨by simp, by simp⟩, rfl⟩
      have hup : BddAbove S := ⟨hardy semSteps limitOrdinal (r + 2), by
        rintro m ⟨xs, hxs, rfl⟩; exact hbdd xs hxs⟩
      refine ⟨sSup S, Nat.sSup_mem hne hup, fun xs hxs => ?_⟩
      exact le_csSup hup ⟨xs, hxs, rfl⟩
    obtain ⟨m, hm⟩ := hex
    exact ⟨m, hm, fun m' hm' => (uniq m m' hm hm').symm⟩

/-- The unique Friedman maximum `TREE(k)`. -/
noncomputable def treeNumber (k : ℕ) : ℕ := (existsUnique_isTREE k).exists.choose

theorem treeNumber_spec (k : ℕ) : IsTREE k (treeNumber k) :=
  (existsUnique_isTREE k).exists.choose_spec

@[simp] theorem treeNumber_zero : treeNumber 0 = 0 := by
  obtain ⟨xs, _, hlen⟩ := (treeNumber_spec 0).1
  cases xs with
  | nil => exact hlen.symm
  | cons t _ => cases t with | node a _ => exact a.elim0

@[simp] theorem treeNumber_one : treeNumber 1 = 1 :=
  (existsUnique_isTREE 1).unique (treeNumber_spec 1) TREE_one

@[simp] theorem treeNumber_two : treeNumber 2 = 3 :=
  (existsUnique_isTREE 2).unique (treeNumber_spec 2) TREE_two

theorem treeNumber_succ (k : ℕ) : treeNumber (k + 1) = 1 + maxLength k 1 := by
  obtain ⟨xs, hx, _⟩ := (treege_succ_iff k 0).2 ⟨[], ⟨by simp, by simp⟩, rfl⟩
  have hpos := (treeNumber_spec (k + 1)).2 xs hx
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : treeNumber (k + 1) ≠ 0)
  have hspec := treeNumber_spec (k + 1)
  rw [hm] at hspec
  have hg := (isTREE_succ_iff k m).1 hspec
  rw [hm, show maxLength k 1 = m from hg.csSup_eq]
  omega

theorem treeNumber_strictMono : StrictMono treeNumber := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨xs, hbad, hlen⟩ := (treeNumber_spec n).1
  have tail : BadWL 1 xs :=
    ⟨fun i hi => (hbad.size_le i hi).trans (Nat.le_succ _), hbad.no_emb⟩
  obtain ⟨ys, hy, hlen'⟩ := (treege_succ_iff n (treeNumber n)).2 ⟨xs, tail, hlen⟩
  have hbound := (treeNumber_spec (n + 1)).2 ys hy
  rw [hlen'] at hbound
  exact hbound

theorem treeNumber_le_succ (n : ℕ) : treeNumber n ≤ treeNumber (n + 1) :=
  treeNumber_strictMono.monotone (Nat.le_succ n)

/-- Ackermann separation holds for every upper-level input at least two. -/
theorem ackermann_treeNumber_lt_hardy_level {n x : ℕ} (hn : 3 ≤ n) (hx : 2 ≤ x) :
    hardy semSteps (ω ^ (ω : Ordinal.{0})) (treeNumber n) <
      hardy semSteps (collapse (weight * ((n - 1 : ℕ) : Ordinal.{0}))) x := by
  obtain ⟨xs, hxs, hlen⟩ := (treeNumber_spec n).1
  rw [← hlen]
  exact ackermann_bad_length_lt_hardy_level hn hx xs hxs

/-- At every level `Θ_{n−1}` with `n ≥ 2`, every input from two onward exceeds `TREE(n)`
under (G3), (G4), and (G5). -/
theorem treeNumber_lt_hardy_level_of_step {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    (heps : ∀ {e : Ordinal.{0}}, ω ^ e = e → e < limitOrdinal → ∀ n,
      hardy fs (e * ω) n = (hardy fs e)^[n] n)
    {n x : ℕ} (hn : 2 ≤ n) (hx : 2 ≤ x) :
    treeNumber n < hardy fs (collapse (weight * ((n - 1 : ℕ) : Ordinal.{0}))) x := by
  rcases hn.eq_or_lt with rfl | hn'
  · rw [treeNumber_two]
    obtain ⟨w, hw, go⟩ := hhit (x := x) (collapse_level_lt_top 1)
      (eps_one_lt (collapse_level_eps 0)) (norm_one ▸ hx)
    change 3 < hardy fs (levelAt 0) x
    rw [go, ← zero_add (1 : Ordinal.{0}), hardy_succ, hardy_zero]
    omega
  · obtain ⟨xs, hxs, hlen⟩ := (treeNumber_spec n).1
    rw [← hlen]
    exact bad_length_lt_hardy_level_of_step hhit hadd heps hn' hx xs hxs

/-- At every level `Θ_{n−1}` with `n ≥ 2`, every input from two onward exceeds `TREE(n)`
for any `GoodFS` fundamental-sequence system. -/
theorem treeNumber_lt_hardy_level_of_goodFS {fs : LimitSteps} (hfs : GoodFS fs)
    {n x : ℕ} (hn : 2 ≤ n) (hx : 2 ≤ x) :
    treeNumber n < hardy fs (collapse (weight * ((n - 1 : ℕ) : Ordinal.{0}))) x :=
  treeNumber_lt_hardy_level_of_step hfs.hit_norm hfs.add_block hfs.eps_mul_omega hn hx

/-- Upper half of the adjacent-input sandwich for any `GoodFS` fundamental-sequence system. -/
theorem treeNumber_lt_hardy_pred_of_goodFS {fs : LimitSteps} (hfs : GoodFS fs)
    {n : ℕ} (hn : 3 ≤ n) :
    treeNumber n < hardy fs limitOrdinal (n - 1) := by
  rw [hardy_limit _ (eps_limit top_epsilon), hfs.top]
  exact treeNumber_lt_hardy_level_of_goodFS hfs (by omega) (by omega)

/-- At every level `Θ_{n−1}` with `n ≥ 2`, every input from two onward exceeds `TREE(n)`. -/
theorem treeNumber_lt_hardy_level {n x : ℕ} (hn : 2 ≤ n) (hx : 2 ≤ x) :
    treeNumber n < hardy semSteps (collapse (weight * ((n - 1 : ℕ) : Ordinal.{0}))) x := by
  rcases hn.eq_or_lt with rfl | hn'
  · rw [treeNumber_two]
    obtain ⟨w, hw, go⟩ := hit_norm (x := x) (collapse_level_lt_top 1)
      (eps_one_lt (collapse_level_eps 0)) (norm_one ▸ hx)
    change 3 < hardy semSteps (levelAt 0) x
    rw [go.same_output, ← zero_add (1 : Ordinal.{0}), hardy_succ, hardy_zero]
    omega
  · exact (le_hardy _ (ω ^ (ω : Ordinal.{0})) (treeNumber n)).trans_lt
      (ackermann_treeNumber_lt_hardy_level hn' hx)

theorem treeNumber_lt_hardy_pred {n : ℕ} (hn : 3 ≤ n) :
    treeNumber n < hardy semSteps limitOrdinal (n - 1) := by
  obtain ⟨xs, hxs, hlen⟩ := (treeNumber_spec n).1
  rw [← hlen]
  exact bad_length_lt_hardy_pred hn xs hxs

/-- `maxLength k N` is the exact maximum length of an `N`-controlled bad sequence in `T (Fin k)`
for every label count `k` and every vertex offset `N`. -/
theorem maxLength_spec (k N : ℕ) :
    IsGreatest {m : ℕ | ∃ xs : List (T (Fin k)), BadWL N xs ∧ xs.length = m} (maxLength k N) := by
  let S : Set ℕ := {m : ℕ | ∃ xs : List (T (Fin k)), BadWL N xs ∧ xs.length = m}
  have hne : S.Nonempty := ⟨0, [], ⟨by simp, by simp⟩, rfl⟩
  have hup : BddAbove S := by
    cases k with
    | zero =>
      refine ⟨0, ?_⟩
      rintro m ⟨xs, _, rfl⟩
      cases xs with
      | nil => simp
      | cons t _ => cases t with | node a _ => exact a.elim0
    | succ r =>
      let w₀ := max (3 * N + 2) 48
      refine ⟨hardy semSteps (ω ^ (3 : Ordinal.{0}) * ord (.tree (r + 1) []) + ω ^ (3 : Ordinal.{0})) w₀, ?_⟩
      rintro m ⟨xs, hxs, rfl⟩
      have hbad : BadR (le (.tree (r + 1) [])) (xs.map encT) :=
        badR_encT fun i j hij hj => hxs.no_emb i j hj hij
      have hmem : ∀ u ∈ xs.map encT, Mem (.tree (r + 1) []) u := fun u hu => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hu
        exact Mem_encT t
      have hwt : ∀ i (hi : i < (xs.map encT).length), (xs.map encT)[i].wt ≤ w₀ + 3 * i := fun i hi => by
        have hi' : i < xs.length := by simpa using hi
        simp only [List.getElem_map]
        have h1 := wt_encT xs[i]
        have h2 := hxs.size_le i hi'
        omega
      have hnorm : norm (ord (.tree (r + 1) [])) = 2 := by
        rw [ord_leaf_level]; exact norm_collapse_level (r + 1)
      have hrec := nqo_bad_length_le_of_step sem_hit_hardy sem_add_block
        (ord (.tree (r + 1) [])) (.tree (r + 1) []) (by simp [WF]) rfl (xs.map encT) w₀
        (by omega) hmem hwt hbad
      simp only [List.length_map] at hrec
      omega
  exact ⟨Nat.sSup_mem hne hup, fun m hm => le_csSup hup hm⟩

/-- The direct residual-collapse ordinal `ρ_k = ϑ(Ω^ω · k + ϑ(Ω · Θ_k + 1))` bounds `TREE(k+2)`
for all inputs `w ≥ 16`, using only `(G3)` and `(G4)`. -/
theorem treeNumber_lt_hardy_residualCollapse {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {k w : ℕ} (hk : 1 ≤ k) (hw : 16 ≤ w) :
    treeNumber (k + 2) < hardy fs (residualCollapse k) w := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨xs, hxs, hlen⟩ := (treeNumber_spec (r + 3)).1
  rw [← hlen]
  obtain ⟨_, _, _, _, hρ_eps, _, _, _, _, hR_lt_ρ, _, _, _, _, _, hρ_top, _⟩ := residual_ladder r
  exact bad_length_lt_above_residuals_ge16 hhit hadd hρ_eps hρ_top hR_lt_ρ hw xs hxs

/-- The third canonical marker entry bounds `TREE(k+2)` for all inputs at least `3`.
Only Hardy-hit regularity (G3) and additive padding (G4) are required of `fs`. -/
theorem treeNumber_lt_hardy_thirdMarker {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {k w : ℕ} (hk : 1 ≤ k) (hw : 3 ≤ w) :
    treeNumber (k + 2) < hardy fs (thirdMarker k) w := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨xs, hxs, hlen⟩ := (treeNumber_spec (r + 3)).1
  rw [← hlen]
  exact bad_length_lt_above_residuals hhit hadd (thirdMarker_lt_limit _) le_rfl hw xs hxs

/-- The original marker also suffices at input `3` under (G3) and (G4). -/
theorem treeNumber_lt_hardy_marker_of_step {fs : LimitSteps}
    (hhit : ∀ {α β : Ordinal.{0}} {x : ℕ}, α < limitOrdinal → β < α → norm β ≤ x →
      ∃ w > x, hardy fs α x = hardy fs β w)
    (hadd : ∀ {d : ℕ} {α : Ordinal.{0}}, ω ^ (d : Ordinal.{0}) * α < limitOrdinal → ∀ x,
      hardy fs (ω ^ (d : Ordinal.{0}) * α + ω ^ (d : Ordinal.{0})) x =
        hardy fs (ω ^ (d : Ordinal.{0}) * α) (fgh d x))
    {k w : ℕ} (hk : 1 ≤ k) (hw : 3 ≤ w) :
    treeNumber (k + 2) < hardy fs (markerB k) w := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨xs, hxs, hlen⟩ := (treeNumber_spec (r + 3)).1
  rw [← hlen]
  exact marker_bad_length_lt hhit hadd hw xs hxs

/-- `TREE(n)` lies below one evaluation of the marker level `b_{n-2} = ϑ(Ω^ω · (n-2) + Ω)` at
any input `w ≥ 3`, for any `GoodFS` fundamental-sequence system. -/
theorem treeNumber_lt_hardy_marker_of_goodFS {fs : LimitSteps} (hfs : GoodFS fs)
    {n w : ℕ} (hn : 3 ≤ n) (hw : 3 ≤ w) :
    treeNumber n < hardy fs (collapse (weight * ((n - 2 : ℕ) : Ordinal.{0}) + big)) w := by
  obtain ⟨xs, hxs, hlen⟩ := (treeNumber_spec n).1
  rw [← hlen]
  exact bad_length_lt_hardy_marker hfs.hit_norm hfs.add_block hn hw xs hxs

/-- `TREE(n)` lies below one evaluation of the marker level `b_{n-2} = ϑ(Ω^ω · (n-2) + Ω)` at
any input `w ≥ 3`. -/
theorem treeNumber_lt_hardy_marker {n w : ℕ} (hn : 3 ≤ n) (hw : 3 ≤ w) :
    treeNumber n < hardy semSteps (collapse (weight * ((n - 2 : ℕ) : Ordinal.{0}) + big)) w := by
  obtain ⟨xs, hxs, hlen⟩ := (treeNumber_spec n).1
  rw [← hlen]
  exact bad_length_lt_hardy_marker sem_hit_hardy sem_add_block hn hw xs hxs

end
end TreeLean.Semantic
