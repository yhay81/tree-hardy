import TreeLean.C.StarDeficit
import TreeLean.C.DepthTowerBlocks

/-! # A two-sided estimate from a finite opening test

The target length depends only on the Hardy clock index. A successful test
splices into the ordinal descent. Failure at the preceding width forces an
early low-degree move in every play. -/

namespace TreeLean.C.OneLabel
open Filter Classical
noncomputable section

def openingTarget (N : ℕ) := 3*hardyClockIndex N+82

/-- A sentinel only matters for offsets too small to contain the descending stars. -/
def openingWidth (N T : ℕ) := Nat.find (show ∃ q, HasOpening N q T ∨ q=T+1 from ⟨_,Or.inr rfl⟩)

theorem descending_stars {N T : ℕ} (h : T ≤ N) : HasOpening N T T := by
  let f (i : Fin T) := star (N-i.val)
  refine ⟨List.ofFn f,⟨?_,?_⟩,List.length_ofFn,?_⟩
  · intro i hi
    simp only [List.getElem_ofFn,f,size_star]; omega
  · intro i j hj hij he
    have hj' : j < T := by simpa using hj
    simp only [List.getElem_ofFn,f] at he
    obtain ⟨_,_,e,_⟩ := arity_source he (star_arity _)
    simp only [List.length_replicate] at e
    omega
  · intro t ht ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨_,_,hw,_⟩ := ha
    have hi := i.isLt
    simp only [List.length_replicate] at hw
    omega

theorem target_fits {N : ℕ} (hN : 2^40 ≤ N) : openingTarget N ≤ N/64 := by
  have grow (j : ℕ) : 21*j ≤ hardyClock j := by
    induction j with
    | zero => simp
    | succ j ih => rw [hardyClock]; omega
  have hk : hardyClockIndex N ≤ N/64/21+1 := by
    apply Nat.find_min'
    have := grow (N/64/21+1)
    omega
  unfold openingTarget; omega

/-- Additive-error identification of the deficit by the minimum feasible
opening width. Both bounds apply to the unrestricted one-label maximum. -/
theorem deficit_width_bounds {N : ℕ} (hN : 2^40 ≤ N) :
    let q := openingWidth N (openingTarget N)
    let V := 3*N+3*hardyClockIndex N
    FiniteLabel.leastMaxInput 1 N+3*q ≤ V+78 ∧ V ≤ FiniteLabel.leastMaxInput 1 N+3*q+5 := by
  classical
  let J := capIndex N
  let K := hardyClockIndex N
  let T := openingTarget N
  let q := openingWidth N T
  have hT : T ≤ N/64 := target_fits hN
  have hq : q ≤ T := Nat.find_min' _ (Or.inl (descending_stars (by omega)))
  have hop : HasOpening N q T := by
    have h : HasOpening N q T ∨ q=T+1 := Nat.find_spec (p := fun n => HasOpening N n T ∨ n=T+1) _
    exact h.resolve_right (by omega)
  have hj : J ≤ N/64 := capIndex_le_iff.mpr (capEnd_ge _)
  obtain ⟨hK,hJ⟩ := hardyClockIndex_window N
  change K ≤ J+1 at hK
  change J ≤ K+21 at hJ
  have ht : T = 3*K+82 := rfl
  change FiniteLabel.leastMaxInput 1 N+3*q ≤ 3*N+3*K+78 ∧ _
  constructor
  · by_cases hzero : q=0
    · have hu := (least_input_hardyClock_bounds hN).2
      change _ ≤ 3*K+78 at hu
      omega
    · have hmiss : ¬ HasOpening N (q-1) T := by
        intro e
        have hx : q ≤ q-1 := Nat.find_min' _ (Or.inl e)
        omega
      have hg := degree_saving_of_no_opening hN hT (by omega) hmiss
      change _ ≤ 3*N+3*J+9 at hg
      omega
  · change 3*N+3*K ≤ FiniteLabel.leastMaxInput 1 N+3*q+5
    by_cases hlarge : 2 ≤ J
    · let s := J-2
      let k := N-q-2
      have hs : s+1 < J := by dsimp [s]; omega
      have he : capEnd (s+1) < N/64 :=
        lt_of_not_ge (fun h => hs.not_ge (capIndex_le_iff.mpr h))
      have hk : k+2 = N-q := by dsimp [k]; omega
      obtain ⟨p,hp,hl,ha⟩ := hop
      rw [← hk] at ha
      obtain ⟨ys,hb,hy⟩ := splice_opening (k := k) (s := s) (by omega) hp ha
        (by omega) (by omega) (by omega)
      have hm := (FiniteLabel.isWeakTree_maxLength_one N).2 _ hb
      have hr := (FiniteLabel.leastMaxInput_le_iff (q := 1) (N := N) (by decide)).mp le_rfl
      have hbad := (hy.trans_le hm).trans_le hr
      have hi : ¬ FiniteLabel.leastMaxInput 1 N ≤ 3*(k+s+3) :=
        fun h => hbad.not_ge (Gc_mono_x 7 0 h _)
      dsimp [s,k] at hi
      omega
    · have hbase := input_lower_of_full_star (by omega : 8 ≤ N) (FiniteLabel.isWeakTree_maxLength_one N)
        ((FiniteLabel.leastMaxInput_le_iff (q := 1) (N := N) (by decide)).mp le_rfl)
      omega

/-- The width is an asymptotic equivalent for one third of the signed deficit. -/
theorem deficit_width_ratio :
    Tendsto (fun N : ℕ => ((3*N+3*hardyClockIndex N : ℝ)-FiniteLabel.leastMaxInput 1 N) /
      openingWidth N (openingTarget N)) atTop (nhds 3) := by
  let Q := fun N => openingWidth N (openingTarget N)
  let V := fun N => 3*N+3*hardyClockIndex N
  let I := FiniteLabel.leastMaxInput 1
  have diverges : Tendsto Q atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2^40), eventually_input_add_le_hardyClock (3*b+5)] with N hN hd
    have hu := (deficit_width_bounds hN).2
    change _ ≤ _+3*Q N+5 at hu
    omega
  have err : (fun N => (V N:ℝ)-(I N:ℝ)-3*(Q N:ℝ)) =o[atTop] (fun N => (Q N:ℝ)) := by
    apply Asymptotics.isLittleO_iff_nat_mul_le.mpr
    intro m
    filter_upwards [eventually_ge_atTop (2^40), diverges.eventually_ge_atTop (78*m)] with N hN hm
    obtain ⟨hl,hu⟩ := deficit_width_bounds hN
    have hl' : (I N:ℝ)+3*(Q N:ℝ) ≤ (V N:ℝ)+78 := by exact_mod_cast hl
    have hu' : (V N:ℝ) ≤ (I N:ℝ)+3*(Q N:ℝ)+5 := by exact_mod_cast hu
    have hab : |(V N:ℝ)-(I N:ℝ)-3*(Q N:ℝ)| ≤ 78 := abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (Q N) : (0:ℝ) ≤ _)]
    exact (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg m)).trans
      (by exact_mod_cast (show m*78 ≤ Q N by omega))
  have hn : ∀ᶠ N : ℕ in atTop, (Q N : ℝ) ≠ 0 :=
    (diverges.eventually_ge_atTop 1).mono fun N h => Nat.cast_ne_zero.mpr (by omega)
  have h := ((Asymptotics.isLittleO_iff_tendsto' (hn.mono fun _ h he => (h he).elim)).mp err).add_const 3
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hn] with N hN
  change ((V N:ℝ)-(I N:ℝ)-3*(Q N:ℝ))/(Q N:ℝ)+3 = _
  simp only [V,I,Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at *
  field_simp
  ring

/-- A bound in a familiar scale: iterate log-star down to one. -/
theorem deficit_width_depth {N : ℕ} (hN : 2^40 ≤ N) :
    3*N+3*hardyClockIndex N ≤ FiniteLabel.leastMaxInput 1 N+
      40*logStarDepth (openingTarget N)+520140 := by
  let T := openingTarget N
  let h := logStarDepth T
  let p := depthAllowance h / 3 + 8
  have hheight (n : ℕ) : n ≤ binaryTower^[n] 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans_lt (height_lt_binaryTower _)
  have hh : h ≤ T := (logStarDepth_le_iff ..).2 (hheight T)
  have hT : T ≤ N/64 := target_fits hN
  obtain ⟨v,hv,hpay⟩ := depth_blocks_pay 0 T h ((logStarDepth_le_iff ..).1 le_rfl)
  have hlen : T ≤ svoLength (3*p+3) := by
    have h := (hpay.trans (Gc_mono_right 7 _ 0 (hv.trans (cap_lt_svo 0).le))).trans
      (Gc_mono_x 7 0 (show depthAllowance h ≤ 3*p+3 by dsimp [p]; omega) _)
    change 7*depthAllowance T ≤ svoLength (3*p+3) at h
    unfold depthAllowance at h
    omega
  have hw : HasOpening N (p+1) T := opening_from_child (by dsimp [p]; omega)
    (by dsimp [p,depthAllowance]; omega) (by omega)
  have hwmin : openingWidth N T ≤ p+1 := Nat.find_min' _ (Or.inl hw)
  have hb := (deficit_width_bounds hN).2
  change _ ≤ _+3*openingWidth N T+5 at hb
  change _ ≤ _+40*h+520140
  dsimp [p,depthAllowance] at hwmin
  omega

open Asymptotics in
/-- Even the previous iterated-logarithm scale is asymptotically too large. -/
theorem deficit_sub_logStar :
    (fun N : ℕ => (3*N+3*hardyClockIndex N : ℝ)-FiniteLabel.leastMaxInput 1 N)
      =o[atTop] (fun N => (logStar (hardyClockIndex N+2) : ℝ)) := by
  let K := hardyClockIndex
  have hK : Tendsto K atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [capIndex_tendsto.eventually_ge_atTop (b+21)] with N hn
    have := (hardyClockIndex_window N).2
    dsimp [K]; omega
  have hT : Tendsto openingTarget atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hK.eventually_ge_atTop b] with N hn
    change b ≤ 3*K N+82
    omega
  apply isLittleO_iff_nat_mul_le.mpr
  intro m
  have hprev := isLittleO_iff_nat_mul_le.1 variableCorrection_isLittleO (40*m)
  filter_upwards [hT.eventually hprev, eventually_input_add_le_hardyClock 0,
    eventually_ge_atTop (2^40),hK.eventually_ge_atTop 10] with N hv hp hn hk
  let L := logStar (K N+2)
  have hx : openingTarget N ≤ 2^(K N+2) := (show 3*K N+82 ≤ (K N+2)^2 by nlinarith).trans
    (sq_le_two_pow _ (by omega))
  have hlog : logStar (openingTarget N) ≤ L+1 := FiniteLabel.logStar_le_of_le_two_pow hx
  have hpos : 1 ≤ L := by
    by_contra! h
    have h' := (logStar_le_iff (K N+2) 0).1 (by omega)
    simp at h'
  have hc : 40*logStarDepth (openingTarget N)+520140 ≤ 20*variableCorrection (openingTarget N) := by
    unfold variableCorrection; omega
  have hu := deficit_width_depth hn
  rw [Nat.add_assoc (FiniteLabel.leastMaxInput 1 N)] at hu
  have hb : 3*N+3*K N ≤ FiniteLabel.leastMaxInput 1 N + 20*variableCorrection (openingTarget N) :=
    hu.trans (Nat.add_le_add_left hc _)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ ↑(_ : ℕ))] at hv
  have hsv : 40*m*variableCorrection (openingTarget N) ≤ logStar (openingTarget N) := by exact_mod_cast hv
  have hm : m*(20*variableCorrection (openingTarget N)) ≤ L := by
    have h : 2*(m*(20*variableCorrection (openingTarget N))) ≤ L+1 := by
      calc
        _ = 40*m*variableCorrection (openingTarget N) := by ring
        _ ≤ _ := hsv.trans hlog
    omega
  have hp' : (FiniteLabel.leastMaxInput 1 N : ℝ) ≤ 3*(N:ℝ)+3*(K N:ℝ) := by
    exact_mod_cast (show FiniteLabel.leastMaxInput 1 N ≤ 3*N+3*K N by simpa [K] using hp)
  have hu' : 3*(N:ℝ)+3*(K N:ℝ) ≤ FiniteLabel.leastMaxInput 1 N+(↑(20*variableCorrection (openingTarget N) : ℕ) : ℝ) := by exact_mod_cast hb
  change (m:ℝ)*‖3*(N:ℝ)+3*(K N:ℝ)-FiniteLabel.leastMaxInput 1 N‖ ≤ ‖(L:ℝ)‖
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp'),Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (by linarith : _ ≤ (↑(20*variableCorrection (openingTarget N) : ℕ) : ℝ))
    (Nat.cast_nonneg m)).trans (by exact_mod_cast hm)

end
end TreeLean.C.OneLabel
