import TreeLean.C.StarRate
import TreeLean.C.StarCore

/-! # The deficit from the second-order Hardy input diverges

For fixed spare degree `q`, an opening wholly above degree `N-q` has
bounded length. The first tree of degree at most `N-q` therefore
appears early enough to pay for all preceding moves using the same
clock as the residual simulation. -/

namespace TreeLean.C.OneLabel
open Filter

private theorem bad_take {N : ℕ} {l : List (T Unit)} (h : BadW N l) (n : ℕ) :
    BadW N (l.take n) := by
  refine ⟨fun i hi => ?_, fun i j hj hij => ?_⟩
  · rw [List.length_take] at hi
    simpa only [List.getElem_take] using h.size_le i (lt_of_lt_of_le hi (min_le_right ..))
  · rw [List.length_take] at hj
    simpa only [List.getElem_take] using h.no_emb i j (lt_of_lt_of_le hj (min_le_right ..)) hij

private theorem bad_drop {N : ℕ} {l : List (T Unit)} (h : BadW N l) (n : ℕ) :
    BadW (N+n) (l.drop n) := by
  refine ⟨fun i hi => ?_, fun i j hj hij => ?_⟩
  · rw [List.length_drop] at hi
    simpa only [List.getElem_drop, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      h.size_le (n+i) (by omega)
  · rw [List.length_drop] at hj
    simp only [List.getElem_drop]
    exact h.no_emb (n+i) (n+j) (by omega) (by omega)

/-- A finite opening test at offset `N` and spare degree `q`. -/
def HasOpening (N q T : ℕ) : Prop :=
  ∃ l : List (TreeLean.T Unit), BadW N l ∧ l.length = T ∧ ∀ t ∈ l, ¬ ArityLE (N-q) t

/-- Failure to realize the finite opening forces a degree saving. -/
theorem degree_saving_of_no_opening {N q T : ℕ} (hN : 2^40 ≤ N)
    (hT : T ≤ N/64) (hq : q ≤ N/4) (hmiss : ¬ HasOpening N q T) :
    FiniteLabel.leastMaxInput 1 N + 3*q ≤ 3*N+3*capIndex N+9 := by
  classical
  let d := N-q
  have hJ : capIndex N ≤ N/64 := capIndex_le_iff.mpr (capEnd_ge _)
  have hr : 3*(capIndex N-1)+N/64+12 ≤ d+1 := by dsimp [d]; omega
  have hd : 2 ≤ d := by dsimp [d]; omega
  obtain ⟨l,hb,hl⟩ := (FiniteLabel.isWeakTree_maxLength_one N).1
  have bound : l.length ≤ svoLength (3*(d+capIndex N)+9) := by
    by_cases hshort : l.length ≤ T
    · have ht := delayed_capLength (M := N) (i := l.length) (by omega : 2^40 ≤ N)
        (by omega) (by omega) hr
      exact (Nat.le_add_right ..).trans ht
    · have hlow : ∃ i, ∃ hi : i < l.length, i < T ∧ ArityLE d l[i] := by
        by_contra! h
        apply hmiss
        refine ⟨l.take T,bad_take hb _,by simp [Nat.le_of_lt (lt_of_not_ge hshort)],?_⟩
        intro t ht
        obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ht
        rw [List.length_take] at hj
        simpa only [List.getElem_take] using h j (by omega) (by omega)
      obtain ⟨i,hi,hiB,ht⟩ := hlow
      have hdrop := bad_drop hb i
      rw [List.drop_eq_getElem_cons hi] at hdrop
      have htail := first_degree_capLength hdrop ht (by dsimp [d]; omega)
      rw [show max 1 (d-1)+1 = d by omega, ← List.drop_eq_getElem_cons hi,
        List.length_drop] at htail
      have hu := delayed_capLength (M := N+i) (i := i) (by omega : 2^40 ≤ N)
        (by omega) (by omega) hr
      omega
  rw [hl] at bound
  have h := (FiniteLabel.leastMaxInput_le_iff (q := 1) (by decide)).mpr bound
  dsimp [d] at h
  omega

/-- Every fixed degree saving eventually applies to the actual maximum,
with the initial segment included in the same Hardy budget. -/
theorem eventual_degree_saving (q : ℕ) : ∀ᶠ N : ℕ in atTop,
    FiniteLabel.leastMaxInput 1 N + 3*q ≤ 3*N+3*capIndex N+9 := by
  classical
  obtain ⟨B,hB⟩ := high_prefix_bounded q
  filter_upwards [eventually_ge_atTop (2^40+128*(B+q+1))] with N hN
  apply degree_saving_of_no_opening (T := B+1) (by omega) (by omega) (by omega)
  rintro ⟨l,hb,hl,ha⟩
  have := hB N (by omega) l hb ha
  omega

/-- Formulation without truncated subtraction: the signed gap eventually
exceeds every prescribed natural number. -/
theorem eventually_input_add_le_hardyClock (b : ℕ) : ∀ᶠ N : ℕ in atTop,
    FiniteLabel.leastMaxInput 1 N + b ≤ 3*N + 3*hardyClockIndex N := by
  filter_upwards [eventual_degree_saving (b+73)] with N hs
  have hJ := (hardyClockIndex_window N).2
  omega

/-- No additive constant in the lower estimate can recover the entire
second-order correction `3*K`, even for an unrestricted first tree. -/
theorem hardyClock_deficit_tendsto :
    Tendsto (fun N : ℕ => 3*hardyClockIndex N - (FiniteLabel.leastMaxInput 1 N-3*N))
      atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_input_add_le_hardyClock b, eventually_ge_atTop 8] with N hs hN
  have hbase := input_lower_of_full_star hN (FiniteLabel.isWeakTree_maxLength_one N)
    ((FiniteLabel.leastMaxInput_le_iff (q := 1) (N := N) (by decide)).mp le_rfl)
  omega

/-- The signed shortfall from the autonomous clock is at most an iterated
binary logarithm in the number of clock layers. -/
theorem hardyClock_deficit_logStar {N : ℕ} (hN : 2^40 ≤ N) :
    3*N+3*hardyClockIndex N ≤ FiniteLabel.leastMaxInput 1 N +
      3*logStar (3*hardyClockIndex N+82)+14 := by
  let J := capIndex N
  let K := hardyClockIndex N
  obtain ⟨hK,hJ⟩ := hardyClockIndex_window N
  change K ≤ J+1 at hK
  change J ≤ K+21 at hJ
  let s := J-2
  let h := logStar (3*s+19)
  let k := N-(h+5)
  have hj : J ≤ N/64 := capIndex_le_iff.mpr (capEnd_ge _)
  have hh : h ≤ 3*s+23 := (logStar_le_sqrt _).trans (by have := Nat.sqrt_le_self (3*s+19); omega)
  have hs : s ≤ J := Nat.sub_le _ _
  have he : k+2+(h+3) = N := by dsimp [k]; omega
  have hlog : h ≤ logStar (3*K+82) := FiniteLabel.logStar_mono (by omega)
  change 3*N+3*K ≤ _
  by_cases hj2 : 2 ≤ J
  · have hsJ : s+1 < J := by dsimp [s]; omega
    have ha : capEnd (s+1) < N/64 :=
      lt_of_not_ge (fun e => hsJ.not_ge (capIndex_le_iff.mpr e))
    obtain ⟨xs,hb,hl⟩ := full_star_logStar_loss (k := k) (s := s) (by omega) (by omega)
    change BadW (k+2+(h+3)) _ at hb
    change svoLength (3*(k+s+3)) < (star (k+2+(h+3)) :: xs).length at hl
    rw [he] at hb hl
    have hm := FiniteLabel.isWeakTree_maxLength_one N
    have hr := (FiniteLabel.leastMaxInput_le_iff (q := 1) (N := N) (by decide)).mp le_rfl
    have hbad := (hl.trans_le (hm.2 _ hb)).trans_le hr
    have hy : ¬ FiniteLabel.leastMaxInput 1 N ≤ 3*(k+s+3) :=
      fun e => hbad.not_ge (Gc_mono_x 7 0 e _)
    change 3*N+3*K ≤ FiniteLabel.leastMaxInput 1 N+3*logStar (3*K+82)+14
    dsimp [s] at hy
    omega
  · have hbase := input_lower_of_full_star (by omega : 8 ≤ N) (FiniteLabel.isWeakTree_maxLength_one N)
      ((FiniteLabel.leastMaxInput_le_iff (q := 1) (N := N) (by decide)).mp le_rfl)
    omega

open Asymptotics in
/-- In particular the signed deficit grows strictly more slowly than a
logarithm of the number of clock layers. -/
theorem hardyClock_deficit_sublog :
    (fun N : ℕ => (3*N+3*hardyClockIndex N : ℝ) - FiniteLabel.leastMaxInput 1 N)
      =o[atTop] (fun N => (Nat.clog 2 (hardyClockIndex N+2) : ℝ)) := by
  let K := hardyClockIndex
  let L := fun N => Nat.clog 2 (K N+2)
  have hK : Tendsto K atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [capIndex_tendsto.eventually_ge_atTop (b+21)] with N hN
    have := (hardyClockIndex_window N).2
    dsimp [K]; omega
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hK.eventually_ge_atTop (2^b)] with N hN
    exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2^b < K N+2)).le
  apply isLittleO_iff_nat_mul_le.mpr
  intro m
  filter_upwards [eventually_ge_atTop (2^40), eventually_input_add_le_hardyClock 0,
    hK.eventually_ge_atTop 10, hL.eventually_ge_atTop ((3*m+32*m+1)^2)] with N hN hpos hk hl
  have hx : 3*K N+82 ≤ 2^(K N+2) :=
    (show 3*K N+82 ≤ (K N+2)^2 by nlinarith).trans (sq_le_two_pow _ (by omega))
  have ha := FiniteLabel.logStar_le_of_le_two_pow hx
  have hb := FiniteLabel.logStar_le_of_le_two_pow (Nat.le_pow_clog (by decide : 1 < 2) (K N+2))
  have hc := logStar_le_sqrt (L N)
  change logStar (K N+2) ≤ logStar (L N)+1 at hb
  have hupper := hardyClock_deficit_logStar hN
  change 3*N+3*K N ≤ FiniteLabel.leastMaxInput 1 N+3*logStar (3*K N+82)+14 at hupper
  have hu : 3*N+3*K N ≤ FiniteLabel.leastMaxInput 1 N+(3*(L N).sqrt+32) := by omega
  have hs : 3*m+32*m+1 ≤ (L N).sqrt := Nat.le_sqrt'.mpr hl
  have hm : m*(3*(L N).sqrt+32) ≤ L N := by
    have h₁ := Nat.mul_le_mul_right (L N).sqrt (show 3*m+32*m ≤ (L N).sqrt by omega)
    have h₂ := Nat.le_mul_of_pos_right (32*m) (show 0 < (L N).sqrt by omega)
    nlinarith only [h₁,h₂,Nat.sqrt_le (L N)]
  have hu' : 3*(N:ℝ)+3*(K N:ℝ) ≤ FiniteLabel.leastMaxInput 1 N + (↑(3*(L N).sqrt+32 : ℕ) : ℝ) := by
    exact_mod_cast hu
  have hp : (FiniteLabel.leastMaxInput 1 N : ℝ) ≤ 3*(N:ℝ)+3*(K N:ℝ) := by
    exact_mod_cast (show FiniteLabel.leastMaxInput 1 N ≤ 3*N+3*K N by simpa [K] using hpos)
  change (m:ℝ)*‖3*(N:ℝ)+3*(K N:ℝ)-FiniteLabel.leastMaxInput 1 N‖ ≤ ‖(L N:ℝ)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp), Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (by linarith : _ ≤ (↑(3*(L N).sqrt+32 : ℕ) : ℝ)) (Nat.cast_nonneg m)).trans
    (by exact_mod_cast hm)

end TreeLean.C.OneLabel
