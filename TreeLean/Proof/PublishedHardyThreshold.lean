import TreeLean.Proof.PublishedHardyExact
import TreeLean.C.CanonicalShiftExact

/-! The remaining input two uses the smaller rank bound specific to three colours. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes GapOne
noncomputable section

private abbrev P : Ordinal.{0} := weight + big
private abbrev b := collapse P
private abbrev high := collapse (P+1)
private abbrev levelTwo := collapse (weight*(2 : ℕ))

private theorem marker_bounds :
    ω^b=b ∧ b*ω < high ∧ high < levelTwo ∧ levelTwo < limitOrdinal := by
  have lt : P+1 < weight*(2 : ℕ) := by
    have step : big < big^2 := by simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1<2 by decide)
    have h : big+1 < weight := (succ_le_iff.2 step).trans_lt (pow_lt_W goodOmega_omegaOne 2)
    simpa only [Nat.cast_one,mul_one,P,add_assoc] using W_mul_add_lt_succ (i := 1) h
  have eb : weight*(2 : ℕ) ≤ endpoint := mul_le_mul_right (natCast_lt_omega0 _).le _
  have cp := (collapse_isLeast ((lt_add_one P).le.trans (lt.le.trans eb))).1
  have ch := (collapse_isLeast (lt.le.trans eb)).1
  have ep := high_candidate_epsilon (le_add_self : big ≤ P) cp
  have eh := high_candidate_epsilon ((le_add_self : big ≤ P).trans (lt_add_one P).le) ch
  have top := buchholzSteps.lt _ (eps_limit top_epsilon) 2
  rw [buchholz_top] at top
  have et : ω^levelTwo = levelTwo := by rw [levelTwo,collapse_level]; exact levelBase_eps 1 _
  have digits {v : Ordinal.{0}} : DD big v P := by
    simpa only [Nat.cast_one,mul_one,P] using (DD.add (DD.W_mul goodOmega_omegaOne 1) (.omega) : DD big v (weight*(1 : ℕ)+big))
  have less := ch.2.2.2 P (lt_add_one P) (dd_affordable ((lt_add_one P).le.trans (lt.le.trans eb)) eh ch.1.le digits)
  have mult := isPrincipal_mul_omega0_opow_opow high
  rw [eh,eh] at mult
  exact ⟨ep,mult less (by simpa only [opow_one] using eps_opow_lt eh (eps_one_lt eh)),
    (collapse_lt_iff lt eb).2 (dd_affordable (lt.le.trans eb) et (top.trans top_lt_big).le
      (.add digits (.base (eps_one_lt et)))),top⟩

private theorem marker_value (flag : Bool) :
    termValue collapse (.marker (relative := true) rfl 0 flag) = collapse (P+(if flag then 1 else 0)) := by
  simp only [termValue,markerArg,collapse_zero,ite_true,Nat.zero_add,Nat.cast_one,mul_one,P,add_assoc]

/-- The double top chain, which bounds the rank budget for three colours,
lies below the first positive-power marker. -/
private theorem w0_below_marker : Unshifted.value (w0 1) < b := by
  have low := marker_bounds.1
  have hb := (collapse_isLeast (show P ≤ endpoint from (by
    have := W_mul_add_lt_omega (i := 1) (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1)
    simpa only [Nat.cast_one,mul_one] using this.le))).1.1
  have absorb : big+weight=weight := (principal_weight.add_eq_right (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1))
  have name (t : VT) : Unshifted.value (ph 1 t)=collapse (weight+Unshifted.value t) := by
    simp only [ph,Unshifted.value_phi,Unshifted.argV,List.nil_append,List.map_singleton,pack,List.length_nil,
      pow_zero,one_mul,add_zero,Nat.cast_one,mul_one,← add_assoc,absorb]
  have less {v : Ordinal.{0}} (hv : v<b) : collapse (weight+v)<b := by
    have key : weight+v < P := (add_lt_add_iff_left weight).2 (hv.trans hb)
    have ep : P ≤ endpoint := by
      simpa only [Nat.cast_one,mul_one] using (W_mul_add_lt_omega (i := 1)
        (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1)).le
    apply (collapse_lt_iff key ep).2
    apply dd_affordable (key.le.trans ep) low hb.le
    exact .add (by simpa only [Nat.cast_one,mul_one,weight] using DD.W_mul goodOmega_omegaOne (β := b) 1) (.base hv)
  rw [w0,name]; apply less
  rw [th,name,Unshifted.valZero]
  exact less (eps_pos low)

/-- Simulate a three-colour upper bound at a single fixed ordinal once the
clock can read the controlled descent witnessing the canonical bound. -/
private theorem three_at_marker {m : ℕ} (hm : 100000000 ≤ m) :
    treeNumber 3 < hardy buchholzSteps b m := by
  let X := ρ7 (ts fourIndex) + 6/8
  have upper := hardy7 canFS admissible_canFS fourIndex four_nf 6 X le_rfl
  have nf := NF_w0 1
  have fix : ω^fourIndex.repr=fourIndex.repr := by rw [repr_fourIndex]; exact levelBase_eps 0 _
  have mt : Mt fourIndex=fourIndex := by
    simp only [Mt,dite_eq_right (not_lt_of_ge (omega_le_of_eps fix)),ite_eq_left fix]
  have before : fourIndex.repr < (w0 1).repr := by
    rw [repr_fourIndex,w0,repr_ph,repr_th]
    exact lb_lt ((natCast_lt_omega0 4).trans_le (omega_le_of_eps (levelBase_eps 0 _)))
  have ew : ω^(w0 1).repr=(w0 1).repr := by rw [w0,repr_ph]; exact levelBase_eps 0 _
  have gap : (Mt fourIndex).repr*2 < (w0 1).repr := by
    rw [mt,Ordinal.mul_two]
    exact eps_principal ew before before
  obtain ⟨l,ctrl,cap,count⟩ := Gc_witness 7 X 0 ((Mt fourIndex).repr*2)
  have wb := w0_below_marker
  have bound : b ≤ limitOrdinal := (le_mul_left _ omega0_pos).trans
    (marker_bounds.2.1.trans (marker_bounds.2.2.1.trans marker_bounds.2.2.2)).le
  have sim := Unshifted.length_bound ctrl b bound (fun s hs => by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hs
    exact (Unshifted.model.image_gap (ctrl.1 i hi).1 nf ((cap _ (List.getElem_mem _)).trans gap) 32).trans wb) m (by
      have hX : X ≤ 2000000 := by
        have sz : ts fourIndex = 20 := leafIndex_norm 4
        simp only [X,ρ7,sz]
        rw [show Nat.log 2 (20+3) = 4 by decide]
        decide
      omega)
  rw [← count] at upper
  have := treeNumber_three_lt_four_one
  omega

private theorem marker_growth {m : ℕ} (hm : 3 ≤ m) :
    2*(m+1) ≤ hardy buchholzSteps b m := by
  let t : Term true := .theta (.theta .zero)
  have eq : termValue collapse t=ω := by simpa only [t,termValue,collapse_zero,Nat.cast_one,opow_one] using collapse_nat 1
  have ep := marker_bounds.1
  have small : b < limitOrdinal := (le_mul_left _ omega0_pos).trans_lt
    (marker_bounds.2.1.trans (marker_bounds.2.2.1.trans marker_bounds.2.2.2))
  obtain ⟨y,hy,go⟩ := hit_relative (t := t) (x := m) small (by rw [eq]; simpa only [opow_one] using eps_opow_lt ep (eps_one_lt ep)) hm
  have eval := congrFun (C.OneLabel.Marked.finite_power_eval 1) y
  simp only [Nat.cast_one,opow_one,fgh_one] at eval
  rw [eq] at go
  rw [go.same_output,eval]
  omega

private theorem marker_power {m : ℕ} (hm : 6 ≤ m) :
    2^m*m ≤ hardy buchholzSteps b m := by
  let one : Term true := .theta .zero
  let t : Term true := .theta (.add one one)
  have eq : termValue collapse t = ω^(2 : Ordinal.{0}) := by
    simp only [t,one,termValue,collapse_zero,one_add_one_eq_two]
    simpa using collapse_nat 2
  have ep := marker_bounds.1
  have small : b < limitOrdinal := (le_mul_left _ omega0_pos).trans_lt
    (marker_bounds.2.1.trans (marker_bounds.2.2.1.trans marker_bounds.2.2.2))
  have large : ω < b := by simpa only [opow_one] using eps_opow_lt ep (eps_one_lt ep)
  have ord : termValue collapse t < b := eq.trans_lt (eps_opow_lt ep ((natCast_lt_omega0 2).trans large))
  obtain ⟨y,hy,go⟩ := hit_relative (t := t) (x := m) small ord hm
  have eval := congrFun (C.OneLabel.Marked.finite_power_eval 2) y
  norm_num only [Nat.cast_ofNat,fgh_two] at eval
  rw [eq] at go
  rw [go.same_output,eval]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hy.le) hy.le

/-- Two cost-two markers bring the input to four before the evaluation
splits into copies. Three copies fund the descent and the fourth bounds TREE(3). -/
theorem TREE_three_lt_hardy_two : treeNumber 3 < hardy buchholzSteps limitOrdinal 2 := by
  obtain ⟨ep,lt,hl,top⟩ := marker_bounds
  have hi : termValue collapse (.marker (relative := true) rfl 0 true)=high := by simpa only [ite_true] using marker_value true
  have lo : termValue collapse (.marker (relative := true) rfl 0 false)=b := by simpa only [Bool.false_eq_true,ite_false,add_zero] using marker_value false
  have key : P ≤ endpoint := by
    simpa only [Nat.cast_one,mul_one] using (W_mul_add_lt_omega (i := 1)
      (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1)).le
  have next : termValue collapse (.theta (.marker (relative := true) rfl 0 false))=b*ω := by
    rw [termValue,lo]; exact collapse_high_value le_add_self key
  obtain ⟨u,hu,first⟩ := hit_relative (x := 2) top (hi ▸ hl) (by change 2 ≤ 2; decide)
  obtain ⟨y,hy,second⟩ := hit_relative (x := u) (hl.trans top) (next ▸ lt) (by change 3 ≤ u; omega)
  rw [hi] at first
  rw [next] at second
  rw [hardy_limit _ (eps_limit top_epsilon),buchholz_top]
  change _ < hardy buchholzSteps levelTwo 2
  rw [(first.trans second).same_output]
  have under := lt.trans (hl.trans top)
  have form := buchholz_succ_power b (by rw [ep]; exact under) y
  rw [ep] at form
  rw [hardy_limit _ (isSuccLimit_mul_right (eps_pos ep) isSuccLimit_omega0),form]
  have blocks := C.OneLabel.Marked.copies_eval (e := b) (by rw [ep]; exact under) y y
  rw [ep] at blocks
  rw [blocks]
  let H := hardy buchholzSteps b
  have firstPay : 10 ≤ H y := (show 10 ≤ 2*(y+1) by omega) |>.trans (marker_growth (by omega))
  have secondPay : 1000 ≤ H (H y) := by
    have grow := marker_power (m := H y) (by omega)
    have pow := Nat.pow_le_pow_right (by decide : 0<2) firstPay
    exact (by norm_num : 1000 ≤ 2^10*10).trans ((Nat.mul_le_mul pow firstPay).trans grow)
  have thirdPay : 100000000 ≤ H (H (H y)) := by
    have grow := marker_power (m := H (H y)) (by omega)
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (show 20 ≤ H (H y) by omega)
    exact (by norm_num : 100000000 ≤ 2^20*1000).trans ((Nat.mul_le_mul pow secondPay).trans grow)
  have done := three_at_marker thirdPay
  change treeNumber 3 < H^[y] y
  apply done.trans_le
  change H^[4] y ≤ H^[y] y
  exact (monotone_nat_of_le_succ (f := fun k => H^[k] y) (fun k => by
    rw [Function.iterate_succ_apply']; exact le_hardy ..)) (by omega)

/-- Sharp adjacent inputs, including the exceptional three-colour proof. -/
theorem adjacent_hardy_inputs {n : ℕ} (hn : 3 ≤ n) :
    hardy buchholzSteps limitOrdinal (n-2) < treeNumber n ∧
      treeNumber n < hardy buchholzSteps limitOrdinal (n-1) := by
  refine ⟨(hardy_lower_iff n).2 (by omega),?_⟩
  rcases hn.eq_or_lt with rfl | h
  · exact TREE_three_lt_hardy_two
  · exact ordinary_TREE_lt_buchholz_pred_from_four h

/-- With natural subtraction the weak upper comparison has exactly one
exception. At one colour the comparison is an equality. -/
theorem pred_covers_iff (n : ℕ) :
    treeNumber n ≤ hardy buchholzSteps limitOrdinal (n-1) ↔ n ≠ 2 := by
  by_cases h : 3 ≤ n
  · exact iff_of_true (adjacent_hardy_inputs h).2.le (by omega)
  · interval_cases n <;> simp [treeNumber_zero,treeNumber_one,treeNumber_two,
      hardy_endpoint_zero,hardy_endpoint_one]

theorem least_hardy_input_from_three {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {i | treeNumber n ≤ hardy buchholzSteps limitOrdinal i} (n-1) :=
  (least_hardy_pred_iff (by omega)).2 (adjacent_hardy_inputs hn).2.le

/-- The least starting point of the permanent predecessor formula is three. -/
theorem least_hardy_pred_stabilization (N : ℕ) :
    (∀ n ≥ N, IsLeast {i | treeNumber n ≤ hardy buchholzSteps limitOrdinal i} (n-1)) ↔ 3 ≤ N := by
  constructor
  · intro all
    by_contra! h
    exact (pred_covers_iff 2).1 ((all 2 (by omega)).1) rfl
  · intro h n hn
    exact least_hardy_input_from_three (h.trans hn)

end
end TreeLean.FDW
