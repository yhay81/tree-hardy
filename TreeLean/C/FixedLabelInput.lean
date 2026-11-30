import TreeLean.C.OneLabelSlopeExact
import TreeLean.C.VariableTowerComparison
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # The least descent input for the attained fixed-label tree maximum

Here `q` counts labels. Tree sizes at position `i` start at `N+i+1` (zero-based),
and the descent below `levelBase q 0` uses the term norm `ts` and budget `x+i/7`. -/

namespace TreeLean.C.FiniteLabel

/-- The least initial norm budget whose descent reaches the actual maximum. -/
noncomputable def leastMaxInput (q N : ℕ) : ℕ :=
  sInf {x | maxLength q N ≤ Gc 7 x 0 (levelBase q 0)}

/-- A budget reaches the maximum exactly when it reaches the least sufficient budget. -/
theorem leastMaxInput_le_iff {q N x : ℕ} (hq : 0 < q) :
    leastMaxInput q N ≤ x ↔ maxLength q N ≤ Gc 7 x 0 (levelBase q 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨m, hm, -, hu⟩ := weak_tree_sandwich_log k N
  have heq : maxLength (k+1) N = m := hm.csSup_eq
  have hne : Set.Nonempty {y | maxLength (k+1) N ≤ Gc 7 y 0 (levelBase (k+1) 0)} :=
    ⟨_, heq ▸ hu⟩
  exact ⟨fun h => (Nat.sInf_mem hne).trans (hardy_mono h), fun h => Nat.sInf_le h⟩

private theorem map_badWL {L L' : Type} (e : L ≃ L') {xs : List (T L)} {N : ℕ}
    (h : BadWL N xs) : BadWL N (xs.map (T.map e)) := by
  refine ⟨fun i hi => ?_, fun i j hj hij => ?_⟩
  · rw [List.getElem_map, size_map]
    exact h.size_le i (by simpa using hi)
  · rw [List.getElem_map, List.getElem_map]
    exact not_emb_map e e.symm e.left_inv (h.no_emb i j (by simpa using hj) hij)

/-- Changing the singleton label type preserves the attained weak-tree maximum. -/
theorem isWeakTree_maxLength_one (N : ℕ) : IsWeakTree N (maxLength 1 N) := by
  let e : Fin 1 ≃ Unit := Equiv.ofUnique _ _
  obtain ⟨m, hm, -, -⟩ := maximum_le_residualUpper 0 N
  rw [show maxLength 1 N = m from hm.csSup_eq]
  obtain ⟨xs, hx, hlen⟩ := hm.1
  have hu := map_badWL e hx
  refine ⟨⟨_, ⟨hu.size_le, hu.no_emb⟩, (List.length_map ..).trans hlen⟩, ?_⟩
  intro ys hy
  have hf := map_badWL e.symm (show BadWL N ys from ⟨hy.size_le, hy.no_emb⟩)
  exact hm.2 ⟨_, hf, List.length_map ..⟩

/-- The pointwise input window, using the actual number of labels on both sides. -/
theorem leastMaxInput_bounds {q N : ℕ} (hq : 0 < q) (hN : 6*q+12 ≤ N) :
    (q+2)*(N - (6*q+9)) ≤ leastMaxInput q N + 1 ∧
    leastMaxInput q N ≤ (q+2)*(N+8) + (q+2)*(OneLabel.logStar N / 2) + 235650 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hkN : 6*k+18 ≤ N := by omega
  obtain ⟨m, hm, -, hu⟩ := maximum_le_residualUpper k N
  have heq : maxLength (k+1) N = m := hm.csSup_eq
  have hs := (leastMaxInput_le_iff (N := N) (Nat.succ_pos k)).mp le_rfl
  rw [heq] at hs
  constructor
  · cases k with
    | zero =>
      have hw := isWeakTree_maxLength_one N
      rw [heq] at hw
      exact weakTree_input_lower_exact (by omega) hw hs
    | succ k =>
      exact maximum_input_lower_exact (Nat.succ_ne_zero k) hkN hm hs
  · apply (leastMaxInput_le_iff (Nat.succ_pos k)).mpr
    rw [heq]
    exact hu.trans (residualUpper_le_logStar_large (by omega))

open Filter Asymptotics

/-- The error for the actual maximum, with the label count held fixed. -/
theorem leastMaxInput_error {q : ℕ} (hq : 0 < q) :
    (fun N : ℕ => (leastMaxInput q N : ℝ) - (q+2 : ℝ)*N) =O[atTop]
      (fun N => (OneLabel.logStar N : ℝ)) := by
  let a := q+2
  let c := a*(6*q+9) + 1 + 8*a + 235650
  refine isBigO_iff.mpr ⟨(c+a : ℕ), ?_⟩
  filter_upwards [eventually_ge_atTop (6*q+12)] with N hN
  obtain ⟨hl, hu⟩ := leastMaxInput_bounds hq hN
  have hlog : 1 ≤ OneLabel.logStar N := by
    by_contra! h
    have := (OneLabel.logStar_le_iff N 0).mp (by omega)
    exact (show ¬ N ≤ 1 by omega) (by simpa using this)
  have hscale : c ≤ c * OneLabel.logStar N := Nat.le_mul_of_pos_right _ hlog
  have hsub : N - (6*q+9) + (6*q+9) = N := Nat.sub_add_cancel (by omega)
  have hlo : a*N ≤ leastMaxInput q N + (c+a)*OneLabel.logStar N := by
    calc
      a*N = a*(N-(6*q+9)) + a*(6*q+9) := by rw [← Nat.mul_add, hsub]
      _ ≤ leastMaxInput q N + 1 + a*(6*q+9) := Nat.add_le_add_right hl _
      _ ≤ leastMaxInput q N + c := by dsimp [c]; omega
      _ ≤ leastMaxInput q N + c*OneLabel.logStar N := Nat.add_le_add_left hscale _
      _ ≤ _ := by rw [Nat.add_mul c a (OneLabel.logStar N)]; omega
  have hhi : leastMaxInput q N ≤ a*N + (c+a)*OneLabel.logStar N := by
    have hhalf := Nat.mul_le_mul_left a (Nat.div_le_self (OneLabel.logStar N) 2)
    change leastMaxInput q N ≤ a*(N+8) + a*(OneLabel.logStar N/2) + 235650 at hu
    rw [Nat.mul_add a N 8] at hu
    rw [Nat.add_mul c a (OneLabel.logStar N)]
    have hc : a*8 + 235650 ≤ c := by dsimp [c]; omega
    omega
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ ↑(_ : ℕ))]
  apply abs_le.mpr
  constructor
  · apply le_sub_iff_add_le.mpr
    linarith [show ((q:ℝ)+2)*N ≤ leastMaxInput q N + (↑(c+a) : ℝ)*OneLabel.logStar N by
      exact_mod_cast hlo]
  · apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact_mod_cast hhi

/-- The limiting number of input units per extra allowed vertex. -/
theorem leastMaxInput_ratio {q : ℕ} (hq : 0 < q) :
    Tendsto (fun N : ℕ => (leastMaxInput q N : ℝ) / N) atTop (nhds (q+2 : ℝ)) := by
  have hlog : (fun N : ℕ => (OneLabel.logStar N : ℝ)) =o[atTop] (fun N => (N : ℝ)) := by
    apply isLittleO_iff_nat_mul_le.mpr
    intro m
    filter_upwards [eventually_ge_atTop ((2*m+4)^2)] with N hN
    have hs : 2*m+4 ≤ N.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hN)
    have h := Nat.mul_le_mul_left m (OneLabel.logStar_le_sqrt N)
    have hsq := Nat.sqrt_le N
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ ↑(_ : ℕ))]
    exact_mod_cast (show m * OneLabel.logStar N ≤ N by nlinarith)
  have hzero : ∀ᶠ N : ℕ in atTop, (N : ℝ) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ h => Nat.cast_ne_zero.mpr h.ne'
  have h := (isLittleO_iff_tendsto' (hzero.mono fun _ hn he => (hn he).elim)).mp
    ((leastMaxInput_error hq).trans_isLittleO hlog)
  have h' := h.add_const (q+2 : ℝ)
  rw [zero_add] at h'
  apply h'.congr'
  filter_upwards [hzero] with N hn
  field_simp [hn]
  ring

end TreeLean.C.FiniteLabel
