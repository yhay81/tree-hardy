import TreeLean.Proof.PublishedHardyThreeColours
import TreeLean.Proof.PublishedHardyUnshifted
import TreeLean.C.MarkedHardyUpper
import TreeLean.Proof.PublishedHardyIncreasing
import TreeLean.C.CanonicalShiftSix

/-! Unified upper bound `TREE(n) < H_Λ(n - 1)` for every `n ≥ 3`.

After the first two steps, the computation of `H_Λ(n - 1)` reaches the level
`Θ_{n-1} = ϑ(Ω^ω·(n-1))` with input `n - 1 ≥ 2`. The cost-two markers
`b = ϑ(Ω^ω·(n-2) + Ω)` and `c = ϑ(Ω^ω·(n-2) + Ω + 1)` sit below `Θ_{n-1}` and
force the computation through `b·ω` at an input `y ≥ n + 1 ≥ 4`, yielding
`H_Λ(n - 1) = H_b^[y](y)`. Three iterations of `H_b` (passing through `ω`, `ω^2`,
and `ω^3`) raise the input above `32·A_n + 100`, and a fourth iteration simulates
the controlled descent below `β_n = φ_{n-2}(φ_{n-2}(2))`, whose translation lies
strictly below `b`. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes GapOne
noncomputable section

/-- For a checkpoint strictly below the current position, strict interior
regularity forces at least one successor step before the checkpoint. -/
theorem hit_relative {t : Term true} {a : Ordinal.{0}} {x : ℕ}
    (ha : a < limitOrdinal) (lt : termValue collapse t < a) (budget : PublishedHardy.cost t ≤ x) :
    ∃ y > x, Hits buchholzSteps a x (termValue collapse t) y := by
  induction a using Ordinal.limitRecOn generalizing x with
  | zero => exact (not_lt_zero lt).elim
  | add_one a ih =>
    rcases (lt_succ_iff.1 lt).lt_or_eq with h | h
    · obtain ⟨y,hy,go⟩ := ih ((lt_add_one _).trans ha) h (budget.trans (Nat.le_succ _))
      exact ⟨y,by omega,.succ go⟩
    · exact ⟨_,Nat.lt_succ_self _,.succ (h ▸ Hits.refl ..)⟩
  | limit a hl ih =>
    have step := buchholzSteps.lt a hl x
    obtain ⟨y,hy,go⟩ := ih _ step (step.trans ha) (buchholz_strict_below ha hl t lt x budget) budget
    exact ⟨y,hy,.limit hl go⟩

private abbrev markerP (q : ℕ) : Ordinal.{0} := weight * (q : ℕ) + big
private abbrev markerB (q : ℕ) : Ordinal.{0} := collapse (markerP q)
private abbrev markerHigh (q : ℕ) : Ordinal.{0} := collapse (markerP q + 1)
private abbrev levelAt (q : ℕ) : Ordinal.{0} := collapse (weight * (q + 1 : ℕ))

private theorem markerP_le (q : ℕ) : markerP q ≤ endpoint :=
  (W_mul_add_lt_omega (i := q) (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1)).le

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
  have top := buchholzSteps.lt _ (eps_limit top_epsilon) (q + 1)
  rw [buchholz_top] at top
  have et : ω ^ levelAt q = levelAt q := by
    rw [levelAt, collapse_level]; exact levelBase_eps q _
  have digits {v : Ordinal.{0}} : DD big v (markerP q) :=
    .add (DD.W_mul goodOmega_omegaOne q) .omega
  have less := ch.2.2.2 (markerP q) (lt_add_one _)
    (dd_affordable ((lt_add_one _).le.trans (lt.le.trans eb)) eh ch.1.le digits)
  have mult := isPrincipal_mul_omega0_opow_opow (markerHigh q)
  rw [eh, eh] at mult
  exact ⟨ep, mult less (by simpa only [opow_one] using eps_opow_lt eh (eps_one_lt eh)),
    (collapse_lt_iff lt eb).2 (dd_affordable (lt.le.trans eb) et (top.trans top_lt_big).le
      (.add digits (.base (eps_one_lt et)))), top⟩

private theorem marker_value (r : ℕ) (flag : Bool) :
    termValue collapse (.marker (relative := true) rfl r flag) =
      collapse (markerP (r + 1) + (if flag then 1 else 0)) := by
  simp only [termValue, markerArg, collapse_zero, ite_true, markerP, add_assoc]

private theorem markerB_lt_limit (q : ℕ) : markerB q < limitOrdinal :=
  let ⟨_, lt, hl, top⟩ := marker_bounds q
  (le_mul_left _ omega0_pos).trans_lt (lt.trans (hl.trans top))

/-- The translation of `φ_q(φ_q(2))` lies strictly below the marker `ϑ(Ω^ω·q + Ω)`. -/
private theorem doubleTwo_below_marker {q : ℕ} (hq : 1 ≤ q) :
    Unshifted.value (doubleTwo q) < markerB q := by
  obtain ⟨ep, _, _, _⟩ := marker_bounds q
  have hb := (collapse_isLeast (markerP_le q)).1.1
  have absorb : big + weight * (q : ℕ) = weight * (q : ℕ) := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    apply (pow_principal goodOmega_omegaOne 2).add_eq_right_of_le
    · simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
    · exact (pow_lt_W goodOmega_omegaOne 2).le.trans (le_mul_left _ (by positivity))
  have name (t : VT) : Unshifted.value (ph q t) = collapse (weight * (q : ℕ) + Unshifted.value t) := by
    simp only [ph, Unshifted.value_phi, Unshifted.argV, List.nil_append, List.map_singleton, pack,
      List.length_nil, pow_zero, one_mul, add_zero, ← add_assoc, absorb]
  have less {v : Ordinal.{0}} (hv : v < markerB q) : collapse (weight * (q : ℕ) + v) < markerB q := by
    have key : weight * (q : ℕ) + v < markerP q := (add_lt_add_iff_left _).2 (hv.trans hb)
    apply (collapse_lt_iff key (markerP_le q)).2
    apply dd_affordable (key.le.trans (markerP_le q)) ep hb.le
    exact .add (DD.W_mul goodOmega_omegaOne q) (.base hv)
  have h1 : Unshifted.value VT.one < markerB q := by
    change Unshifted.value (.phi 0 [] .zero) < _
    rw [Unshifted.value_phi, Unshifted.argV]
    simp only [Nat.cast_zero, mul_zero, List.nil_append, List.map_singleton,
      Unshifted.valZero, pack, List.length_nil, pow_zero, add_zero]
    have hlt : big < markerP q := by
      have hle : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
      have hwm : weight ≤ weight * (q : ℕ) :=
        le_mul_left weight (by exact_mod_cast (by omega : 0 < q))
      exact (hle.trans_le hwm).trans (lt_add_of_pos_right _ (Omega_pos goodOmega_omegaOne))
    apply (collapse_lt_iff hlt (markerP_le q)).2
    exact dd_affordable (hlt.le.trans (markerP_le q)) ep hb.le .omega
  have h2 : Unshifted.value (VT.add VT.one VT.one) < markerB q := by
    rw [Unshifted.model.add]
    exact eps_principal ep h1 h1
  rw [doubleTwo, name]
  apply less
  rw [name]
  exact less h2

private theorem marker_growth {q m : ℕ} (hm : 3 ≤ m) :
    2 * (m + 1) ≤ hardy buchholzSteps (markerB q) m := by
  let t : Term true := .theta (.theta .zero)
  have eq : termValue collapse t = ω := by
    simpa only [t, termValue, collapse_zero, Nat.cast_one, opow_one] using collapse_nat 1
  have ep := (marker_bounds q).1
  obtain ⟨y, hy, go⟩ := hit_relative (t := t) (x := m) (markerB_lt_limit q)
    (by rw [eq]; simpa only [opow_one] using eps_opow_lt ep (eps_one_lt ep)) hm
  have eval := congrFun (C.OneLabel.Marked.finite_power_eval 1) y
  simp only [Nat.cast_one, opow_one, fgh_one] at eval
  rw [eq] at go
  rw [go.same_output, eval]
  omega

private theorem marker_power {q m : ℕ} (hm : 6 ≤ m) :
    2 ^ m * m ≤ hardy buchholzSteps (markerB q) m := by
  let one : Term true := .theta .zero
  let t : Term true := .theta (.add one one)
  have eq : termValue collapse t = ω ^ (2 : Ordinal.{0}) := by
    simp only [t, one, termValue, collapse_zero, one_add_one_eq_two]
    simpa using collapse_nat 2
  have ep := (marker_bounds q).1
  have large : ω < markerB q := by simpa only [opow_one] using eps_opow_lt ep (eps_one_lt ep)
  have ord : termValue collapse t < markerB q :=
    eq.trans_lt (eps_opow_lt ep ((natCast_lt_omega0 2).trans large))
  obtain ⟨y, hy, go⟩ := hit_relative (t := t) (x := m) (markerB_lt_limit q) ord hm
  have eval := congrFun (C.OneLabel.Marked.finite_power_eval 2) y
  norm_num only [Nat.cast_ofNat, fgh_two] at eval
  rw [eq] at go
  rw [go.same_output, eval]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hy.le) hy.le

private theorem marker_cube {q m : ℕ} (hm : 9 ≤ m) :
    (fgh 2)^[m] m ≤ hardy buchholzSteps (markerB q) m := by
  let one : Term true := .theta .zero
  let t : Term true := .theta (.add (.add one one) one)
  have eq : termValue collapse t = ω ^ (3 : Ordinal.{0}) := by
    simp only [t, one, termValue, collapse_zero]
    have h3 : ((1 : Ordinal.{0}) + 1) + 1 = (3 : ℕ) := by norm_num
    rw [h3]
    exact collapse_nat 3
  have ep := (marker_bounds q).1
  have large : ω < markerB q := by simpa only [opow_one] using eps_opow_lt ep (eps_one_lt ep)
  have ord : termValue collapse t < markerB q :=
    eq.trans_lt (eps_opow_lt ep ((natCast_lt_omega0 3).trans large))
  have hcost : PublishedHardy.cost t ≤ m := by
    simpa only [t, one, PublishedHardy.cost] using hm
  obtain ⟨y, hy, go⟩ := hit_relative (t := t) (x := m) (markerB_lt_limit q) ord hcost
  have eval := congrFun (C.OneLabel.Marked.finite_power_eval 3) y
  norm_num only [Nat.cast_ofNat] at eval
  rw [show fgh 3 y = (fgh 2)^[y] y from fgh_nat_succ 2 y] at eval
  rw [eq] at go
  rw [go.same_output, eval]
  have infl (z : ℕ) (hz : 2 ≤ z) : z + 1 ≤ fgh 2 z := by
    rw [fgh_two]
    have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) hz)
    omega
  have mono_arg : Monotone (fgh 2) := fun a b hab => by
    rw [fgh_two, fgh_two]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hab) hab
  have h1 : ∀ k, (fgh 2)^[k] m ≤ (fgh 2)^[k] y := by
    intro k
    induction k with
    | zero => exact hy.le
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact mono_arg ih
  exact (h1 m).trans (canonical_iter_mono infl (by omega : 2 ≤ y) hy.le)

/-- Unified upper bound: `TREE(n) < H_Λ(n - 1)` for every `n ≥ 3`. -/
theorem ordinary_TREE_lt_buchholz_pred {n : ℕ} (hn : 3 ≤ n) :
    treeNumber n < hardy buchholzSteps limitOrdinal (n - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  let q := r + 1
  have hq : 1 ≤ q := Nat.succ_pos r
  let x := q + 1
  obtain ⟨ep, lt, hl, top⟩ := marker_bounds q
  have hi : termValue collapse (.marker (relative := true) rfl r true) = markerHigh q := by
    simpa only [ite_true] using marker_value r true
  have lo : termValue collapse (.marker (relative := true) rfl r false) = markerB q := by
    simpa only [Bool.false_eq_true, ite_false, add_zero] using marker_value r false
  have next : termValue collapse (.theta (.marker (relative := true) rfl r false)) = markerB q * ω := by
    rw [termValue, lo]; exact collapse_high_value le_add_self (markerP_le q)
  obtain ⟨u, hu, first⟩ := hit_relative (x := x) top (hi ▸ hl) (by change 2 ≤ x; dsimp [x, q]; omega)
  obtain ⟨y, hy, second⟩ := hit_relative (x := u) (hl.trans top) (next ▸ lt)
    (by change 3 ≤ u; dsimp [x, q] at hu; omega)
  rw [hi] at first
  rw [next] at second
  rw [show r + 3 - 1 = x by dsimp [x, q], hardy_limit _ (eps_limit top_epsilon), buchholz_top]
  change treeNumber (q + 2) < hardy buchholzSteps (levelAt q) x
  rw [(first.trans second).same_output]
  have under := lt.trans (hl.trans top)
  have form := buchholz_succ_power (markerB q) (by rw [ep]; exact under) y
  rw [ep] at form
  rw [hardy_limit _ (isSuccLimit_mul_right (eps_pos ep) isSuccLimit_omega0), form]
  have blocks := C.OneLabel.Marked.copies_eval (e := markerB q) (by rw [ep]; exact under) y y
  rw [ep] at blocks
  rw [blocks]
  let H := hardy buchholzSteps (markerB q)
  have hy4 : 4 ≤ y := by dsimp [x, q] at hu; omega
  have hyn : q + 2 ≤ y := by dsimp [x, q] at hu; omega
  have m1_ge : 2 * (y + 1) ≤ H y := marker_growth (by omega)
  have m1_6 : 6 ≤ H y := by omega
  have m1_10 : 10 ≤ H y := by omega
  have m2_ge : 2 ^ H y * H y ≤ H (H y) := marker_power m1_6
  have m2_big : 10240 ≤ H (H y) := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) m1_10
    exact (by norm_num : 10240 ≤ 2 ^ 10 * 10).trans ((Nat.mul_le_mul hpow m1_10).trans m2_ge)
  have m2_q : q + 7 ≤ H (H y) := by
    have hpow : 1 ≤ 2 ^ H y := Nat.one_le_pow _ _ (by decide)
    have hle : H y ≤ 2 ^ H y * H y := Nat.le_mul_of_pos_left _ hpow
    omega
  let m2 := H (H y)
  have m3_ge : (fgh 2)^[m2] m2 ≤ H m2 := marker_cube (by omega)
  let A := C.OneLabel.reserve (C.OneLabel.clock (C.FiniteLabel.clockInput q 1) 1)
  have infl (z : ℕ) (hz : 2 ≤ z) : z + 1 ≤ fgh 2 z := by
    rw [fgh_two]
    have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) hz)
    omega
  have absorb : A ≤ (fgh 2)^[6] m2 :=
    GapOne.reserve_le_six_iterates (by omega) m2_q _ infl (fun z _ => (fgh_two z).ge)
  have mono := canonical_iter_mono infl (show 2 ≤ m2 by omega)
  let v := (fgh 2)^[6] m2
  have large : m2 ≤ v := mono (by decide : 0 ≤ 6)
  have pp : 2 ^ 8 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
  have seven : (fgh 2)^[7] m2 = 2 ^ v * v := by rw [Function.iterate_succ_apply', fgh_two]
  have fuel : 32 * A + 100 + 32 * 0 ≤ H m2 := by
    apply le_trans _ ((mono (by omega : 7 ≤ m2)).trans m3_ge)
    change _ ≤ (fgh 2)^[7] m2
    rw [seven]
    have := Nat.mul_le_mul_right v pp
    change A ≤ v at absorb
    omega
  let t := doubleTwo q
  obtain ⟨l, hl, cap, count⟩ := Gc_witness 7 A 0 t.repr
  have htb := doubleTwo_below_marker hq
  have out := Unshifted.length_bound hl (markerB q) (markerB_lt_limit q).le (fun s hs => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    exact (Unshifted.model.image_gap (hl.1 j hj).1 (doubleTwo_nf hq)
      (cap _ (List.getElem_mem _)) 32).trans htb) (H m2) fuel
  obtain ⟨M, maxM, _, _⟩ := C.FiniteLabel.weak_tree_sandwich q 1
  obtain ⟨xs, hxs, hlen⟩ := maxM.1
  have residual := GapOne.weak_length_at_doubleTwo hq hxs
  rw [hlen] at residual
  have sim := GapOne.residual_length_at_doubleTwo hq (C.FiniteLabel.clockInput q 1)
  change _ ≤ 1 + Gc 7 A 0 t.repr at sim
  rw [← count] at sim
  have hmax : C.FiniteLabel.maxLength (q + 1) 1 = M := maxM.csSup_eq
  have step4 : treeNumber (q + 2) < H (H m2) := by
    rw [treeNumber_succ (q + 1), hmax]
    change 1 + M < hardy buchholzSteps (markerB q) (H m2)
    omega
  change treeNumber (q + 2) < H^[y] y
  apply step4.trans_le
  change H^[4] y ≤ H^[y] y
  exact (monotone_nat_of_le_succ (f := fun k => H^[k] y) (fun k => by
    rw [Function.iterate_succ_apply']; exact le_hardy ..)) hy4

end
end TreeLean.FDW
