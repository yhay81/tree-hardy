import TreeLean.C.StarOffset

/-! # The scale of the one-label input excess

Let `J(N)` count the cap layers needed to supply `N/64` clock steps.
The actual excess is bounded above and below by linear functions of
this same inverse. The upper bound uses only a truncated last layer. -/

namespace TreeLean.C.OneLabel
open Ordinal
noncomputable section

theorem capEnd_ge (j : ℕ) : j ≤ capEnd j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [capEnd, Gc_pos (nf_levelBase 1).2.ne']
    omega

/-- First layer endpoint reaching one sixty-fourth of the offset. -/
def capIndex (N : ℕ) : ℕ := Nat.find (show ∃ j, N/64 ≤ capEnd j from ⟨_,capEnd_ge _⟩)

theorem capIndex_spec (N : ℕ) : N/64 ≤ capEnd (capIndex N) := by
  unfold capIndex
  exact Nat.find_spec (p := fun j => N/64 ≤ capEnd j) _

theorem capIndex_le_iff {N j : ℕ} : capIndex N ≤ j ↔ N/64 ≤ capEnd j :=
  ⟨fun h => (capIndex_spec N).trans (capEnd_mono h),fun h => Nat.find_min' _ h⟩

theorem capIndex_tendsto : Filter.Tendsto capIndex Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  apply Filter.eventually_atTop.2
  refine ⟨64*(capEnd b+1),fun N hN => ?_⟩
  have h : ¬ capIndex N ≤ b := fun h => by have := capIndex_le_iff.mp h; omega
  omega

/-- The elementary logarithmic overhead in the residual simulation fits
the clock collected by the truncated layers. -/
private theorem pad_fits {N M : ℕ} (hM : M ≤ 2*N) (hN : 2^40 ≤ N) :
    7*padT (128*(M+2)) ≤ N/64 := by
  let m := Nat.log 2 N
  have hm : 40 ≤ m := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 hN
  have hp := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hlog : Nat.log 2 (128*(M+2)+1) ≤ m+9 := by
    rw [← log_mul_two_pow N (by omega) 9]
    apply Nat.log_mono_right
    omega
  have pow_bound (n : ℕ) (hn : 40 ≤ n) :
      448*(11760*(n+9)+176850) ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      exact (show 448*(11760*(n+1+9)+176850) ≤ 448*(11760*(n+9)+176850)*2 by nlinarith only [Nat.zero_le n]).trans
        (Nat.mul_le_mul_right 2 ih)
  have := pow_bound m hm
  have := padT_le (128*(M+2))
  change 2^m ≤ N at hp
  omega

/-- Collected clock positions pay both an already played prefix and the
initial simulation cost at offset `M`. Only `r` sets the tail's cap. -/
theorem delayed_capLength {N M r i : ℕ} (hN : 2^40 ≤ N) (hM : M ≤ 2*N)
    (hi : i ≤ N/64) (hr : 3*(capIndex N-1)+N/64+12 ≤ r+1) :
    i+capLength r (128*(M+2)) ≤ svoLength (3*(r+capIndex N)+9) := by
  let J := capIndex N
  let T := N/64
  let k := r+1
  let s := J-1
  have hpos : 0 < J := by
    by_contra! hz
    have h := capIndex_spec N
    change T ≤ capEnd J at h
    rw [show J=0 by omega,capEnd] at h
    dsimp [T] at h
    omega
  have he : s+1=J := by dsimp [s]; omega
  obtain ⟨P,hP,hc,hbounds⟩ := realize_cap_layers (k := k) (s := s) (T := T)
    hr (s+1) le_rfl
  rw [he,min_eq_left (capIndex_spec N)] at hP
  let X := 3*(k+s)+9
  let β := (Mt (cap r)).repr*2
  have hβ : β ≤ (cap k).repr := by
    simpa only [β,k,Mt_cap] using TreeLean.Mt_two_le (cap_lt_next r)
  obtain ⟨l,hl,hs,heq⟩ := Gc_witness 7 X T β
  have hcat := ctrlFrom_append hc (l₂ := l) (by simpa only [Nat.zero_add,hP] using hl)
    (fun u hu v hv => (hs v hv).trans_le (hβ.trans (by
      simpa only [show k+s+1-(s+1)=k by omega] using (hbounds u hu).1)))
  have hlen := Gc_ge_of_ctrlFrom hcat (β := levelBase 1 0) (fun u hu => by
    rcases List.mem_append.mp hu with hu | hu
    · exact (hbounds _ hu).2
    · exact ((hs u hu).trans_le hβ).trans (cap_lt_svo k))
  rw [List.length_append,heq] at hlen
  have hbudget : 3*r+9+padT (128*(M+2)) ≤ X+T/7 := by
    have := pad_fits hM hN
    dsimp [T,k,X]; omega
  have hclock := Gc_after (c := 7) (x := X) (i := 0) (L := T) (by decide) β
  simp only [Nat.zero_add] at hclock
  have htail := (Gc_mono_x 7 0 hbudget β).trans hclock
  have hx : X = 3*(r+capIndex N)+9 := by dsimp [X,k,s,J] at *; omega
  rw [← hx]
  change i+Gc 7 (3*r+9+padT (128*(M+2))) 0 β ≤ Gc 7 X 0 _
  change i ≤ T at hi
  change _ ≤ Gc 7 X 0 _ at hlen
  rw [hP] at hlen
  omega

/-- The same layer index also suffices to pay the residual simulation. -/
theorem residualUpper_le_capIndex {N : ℕ} (hN : 2^40 ≤ N) :
    residualUpper N ≤ svoLength (3*N+3*capIndex N+15) := by
  have hj : capIndex N ≤ N/64 := capIndex_le_iff.mpr (capEnd_ge _)
  have h := delayed_capLength (r := N+2) (M := N) (i := 0) hN (by omega) (by omega) (by omega)
  rw [Nat.zero_add,show 3*(N+2+capIndex N)+9 = 3*N+3*capIndex N+15 by omega] at h
  exact (residualUpper_le_first N).trans h

/-- The saving in branching degrees obtained from the doubling opening. -/
private theorem opening_width_le (j : ℕ) : Nat.clog 2 (3*j+19) ≤ 2*j.sqrt+6 := by
  apply Nat.clog_le_of_le_pow
  apply le_trans _ (sq_le_two_pow (2*j.sqrt+6) (by omega))
  have h := Nat.lt_succ_sqrt' j
  nlinarith only [h,Nat.zero_le j.sqrt,Nat.zero_le (j.sqrt^2)]

/-- The lower and upper bounds have the same leading term. The upper
remainder is constant and the lower loss is logarithmic in the index. -/
theorem least_input_capIndex_bounds {N : ℕ} (hN : 2^40 ≤ N) :
    let J := capIndex N
    let E := FiniteLabel.leastMaxInput 1 N-3*N
    3*J ≤ E+3*Nat.clog 2 (3*J+19)+2 ∧ E ≤ 3*J+15 := by
  let J := capIndex N
  let q := Nat.clog 2 (3*J+19)
  let s := J-2
  let k := N-(2+q)
  dsimp only
  constructor
  · change 3*J ≤ _+3*q+2
    have hq : 0 < q := Nat.clog_pos (by decide) (by omega)
    by_cases hJ : 2 ≤ J
    · have hlt : s+1 < J := by dsimp [s]; omega
      have ha : capEnd (s+1) < N/64 := lt_of_not_ge (fun h => hlt.not_ge (capIndex_le_iff.mpr h))
      have hj : J ≤ N/64 := capIndex_le_iff.mpr (capEnd_ge _)
      have hw := opening_width_le J
      have hsqrt := Nat.sqrt_le_self J
      have hwidth : q ≤ 2*J+6 := by dsimp [q]; omega
      have he : k+2+q = N := by dsimp [k]; omega
      have hsle : s ≤ J := Nat.sub_le _ _
      have hpow : 3*J+19 ≤ 2^q := Nat.le_pow_clog (by decide) _
      obtain ⟨xs,hb,hl⟩ := full_star_log_loss (k := k) (s := s) hq (by omega) (by omega)
      rw [he] at hb hl
      have hm := FiniteLabel.isWeakTree_maxLength_one N
      have hreach := (FiniteLabel.leastMaxInput_le_iff (q := 1) (N := N) (by decide)).mp le_rfl
      have hbad := (hl.trans_le (hm.2 _ hb)).trans_le hreach
      have hy : ¬ FiniteLabel.leastMaxInput 1 N ≤ 3*(k+s+3) :=
        fun h => hbad.not_ge (Gc_mono_x 7 0 h _)
      dsimp [s] at hy
      omega
    · omega
  · obtain ⟨m,hm,_,hres,_⟩ := weak_tree_sandwich N
    obtain ⟨xs,hb,hl⟩ := (FiniteLabel.isWeakTree_maxLength_one N).1
    have hmax := hm.2 _ hb
    rw [hl] at hmax
    have hle := (FiniteLabel.leastMaxInput_le_iff (q := 1) (by decide)).mpr
      (hmax.trans (hres.trans (residualUpper_le_capIndex hN)))
    omega

open Filter Asymptotics

/-- The first nonconstant term of the least Hardy input of the actual
one-label maximum has coefficient three in the inverse layer count. -/
theorem least_input_excess_ratio :
    Tendsto (fun N : ℕ => ((FiniteLabel.leastMaxInput 1 N-3*N : ℕ) : ℝ) / capIndex N)
      atTop (nhds 3) := by
  let J := capIndex
  let E := fun N => FiniteLabel.leastMaxInput 1 N-3*N
  have err : (fun N => (E N : ℝ)-3*(J N : ℝ)) =o[atTop] (fun N => (J N : ℝ)) := by
    apply isLittleO_iff_nat_mul_le.mpr
    intro m
    filter_upwards [eventually_ge_atTop (2^40),capIndex_tendsto.eventually_ge_atTop ((30*m+5)^2)]
      with N hN hJ
    have ⟨hl,hu⟩ := least_input_capIndex_bounds hN
    have hw := opening_width_le (J N)
    have hs : 30*m+5 ≤ (J N).sqrt := Nat.le_sqrt'.mpr hJ
    have hsq := Nat.sqrt_le (J N)
    have hmul : m*(6*(J N).sqrt+20) ≤ J N := by
      have h1 : 6*m+20*m ≤ (J N).sqrt := by omega
      have h2 := Nat.mul_le_mul_right (J N).sqrt h1
      have h3 : 20*m ≤ 20*m*(J N).sqrt := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith only [h2,h3,hsq]
    change 3*J N ≤ E N+3*Nat.clog 2 (3*J N+19)+2 at hl
    change E N ≤ 3*J N+15 at hu
    have lo : 3*J N ≤ E N+(6*(J N).sqrt+20) := by omega
    have up : E N ≤ 3*J N+(6*(J N).sqrt+20) := by omega
    have hab : |(E N : ℝ)-3*(J N : ℝ)| ≤ (↑(6*(J N).sqrt+20 : ℕ) : ℝ) := by
      apply abs_le.mpr
      constructor <;> linarith [show 3*(J N : ℝ) ≤ E N+(↑(6*(J N).sqrt+20 : ℕ) : ℝ) by exact_mod_cast lo,
        show (E N : ℝ) ≤ 3*(J N : ℝ)+(↑(6*(J N).sqrt+20 : ℕ) : ℝ) by exact_mod_cast up]
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (J N) : (0:ℝ) ≤ _)]
    exact (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg m)).trans (by exact_mod_cast hmul)
  have hn : ∀ᶠ N : ℕ in atTop, (J N : ℝ) ≠ 0 :=
    (capIndex_tendsto.eventually_ge_atTop 1).mono fun N h => Nat.cast_ne_zero.mpr (by change 1 ≤ J N at h; omega)
  have h := (isLittleO_iff_tendsto' (hn.mono fun _ h₀ he => (h₀ he).elim)).mp err
  have h' := h.add_const 3
  rw [zero_add] at h'
  apply h'.congr'
  filter_upwards [hn] with N hN
  change ((E N : ℝ)-3*(J N : ℝ))/(J N : ℝ)+3 = (E N : ℝ)/(J N : ℝ)
  field_simp
  ring

/-- An autonomous iteration using the ordinary one-label yardstick with
its clock reset to zero at each call. -/
def hardyClock : ℕ → ℕ
  | 0 => 0
  | j+1 => hardyClock j + 21 + svoLength (hardyClock j / 7)

private theorem clock_bracket (j : ℕ) :
    hardyClock j ≤ capEnd j+21*j ∧ capEnd j+21*j+6 ≤ hardyClock (j+1) := by
  induction j with
  | zero => simp [capEnd,hardyClock]; omega
  | succ j ih =>
    let t := capEnd j+21*j
    have he := Gc_shift (c := 7) (x := 0) (i := capEnd j) (k := 3*j) (by decide) (levelBase 1 0)
    rw [show capEnd j+7*(3*j)=t by dsimp [t]; omega,Nat.zero_add] at he
    have lower := Gc_after (c := 7) (x := 0) (i := 0) (L := t) (by decide) (levelBase 1 0)
    simp only [Nat.zero_add] at lower
    have upper := Gc_mono_i 7 0 (show t ≤ 0+7*((t+6)/7) by omega) (levelBase 1 0)
    rw [Gc_shift (by decide),Nat.zero_add] at upper
    have hb₁ : svoLength (hardyClock j/7) ≤ Gc 7 0 t (levelBase 1 0) :=
      (Gc_mono_x 7 0 (Nat.div_le_div_right (c := 7) ih.1) _).trans lower
    have hb₂ : Gc 7 0 t (levelBase 1 0) ≤ svoLength (hardyClock (j+1)/7) :=
      upper.trans (Gc_mono_x 7 0 (Nat.div_le_div_right (c := 7) ih.2) _)
    have h1 : hardyClock j ≤ t := ih.1
    have h2 : t+6 ≤ hardyClock (j+1) := ih.2
    have ha : capEnd (j+1)+21*(j+1) = t+21+Gc 7 0 t (levelBase 1 0) := by
      rw [capEnd,← he]; dsimp [t]; omega
    rw [ha]
    constructor
    · rw [hardyClock]; omega
    · change _ ≤ hardyClock (j+1)+21+svoLength (hardyClock (j+1)/7)
      omega

private theorem clock_le_later_end (j : ℕ) : hardyClock j ≤ capEnd (j+21) := by
  have base (a : ℕ) : a ≤ svoLength (2*a) := by
    induction a with
    | zero => exact Nat.zero_le _
    | succ a ih =>
      have h := FiniteLabel.hardy_add_two 0 (2*a)
      change svoLength (2*a) < svoLength (2*a+2) at h
      rw [Nat.mul_succ]; omega
  have step (n : ℕ) : capEnd j + n*j ≤ capEnd (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hj : j ≤ Gc 7 (3*(j+n)) (capEnd (j+n)) (levelBase 1 0) :=
        (base j).trans ((Gc_mono_x 7 0 (by omega) _).trans (Gc_mono_i 7 _ (Nat.zero_le _) _))
      rw [← Nat.add_assoc,Nat.succ_mul]
      change _ ≤ capEnd (j+n)+Gc 7 (3*(j+n)) (capEnd (j+n)) (levelBase 1 0)
      omega
  exact (clock_bracket j).1.trans (step 21)

/-- The inverse can also be read from iterations of a single function of
`H=svoLength`, without reference to cap decompositions. -/
def hardyClockIndex (N : ℕ) : ℕ :=
  Nat.find (show ∃ j, N/64 ≤ hardyClock j from ⟨N/64+1,
    (capEnd_ge (N/64)).trans (by have := (clock_bracket (N/64)).2; omega)⟩)

theorem hardyClockIndex_window (N : ℕ) :
    hardyClockIndex N ≤ capIndex N+1 ∧ capIndex N ≤ hardyClockIndex N+21 := by
  have reach : N/64 ≤ hardyClock (hardyClockIndex N) := by
    unfold hardyClockIndex
    exact Nat.find_spec (p := fun j => N/64 ≤ hardyClock j) _
  constructor
  · apply Nat.find_min'
    have := (clock_bracket (capIndex N)).2
    have := capIndex_spec N
    omega
  · exact capIndex_le_iff.mpr (reach.trans (clock_le_later_end _))

/-- Explicit error bounds using only the autonomous Hardy iteration. -/
theorem least_input_hardyClock_bounds {N : ℕ} (hN : 2^40 ≤ N) :
    let K := hardyClockIndex N
    let E := FiniteLabel.leastMaxInput 1 N-3*N
    3*K ≤ E+3*Nat.clog 2 (3*K+82)+5 ∧ E ≤ 3*K+78 := by
  dsimp only
  obtain ⟨hl,hu⟩ := least_input_capIndex_bounds hN
  obtain ⟨hK,hJ⟩ := hardyClockIndex_window N
  have hlog := Nat.clog_mono_right 2
    (show 3*capIndex N+19 ≤ 3*hardyClockIndex N+82 by omega)
  constructor <;> omega

/-- In particular the leading coefficient is the same for the iteration
that calls only the ordinary zero-index Hardy length. -/
theorem least_input_hardyClock_ratio :
    Tendsto (fun N : ℕ => ((FiniteLabel.leastMaxInput 1 N-3*N : ℕ) : ℝ) / hardyClockIndex N)
      atTop (nhds 3) := by
  let J := capIndex
  let K := hardyClockIndex
  have hK : Tendsto K atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [capIndex_tendsto.eventually_ge_atTop (b+21)] with N hN
    have := (hardyClockIndex_window N).2
    dsimp [K]; omega
  have hn : ∀ᶠ N : ℕ in atTop, (K N : ℝ) ≠ 0 :=
    (hK.eventually_ge_atTop 1).mono fun _ h => Nat.cast_ne_zero.mpr (by omega)
  have err : (fun N => (J N : ℝ)-(K N : ℝ)) =o[atTop] (fun N => (K N : ℝ)) := by
    apply isLittleO_iff_nat_mul_le.mpr
    intro m
    filter_upwards [hK.eventually_ge_atTop (21*m)] with N hN
    obtain ⟨ha,hb⟩ := hardyClockIndex_window N
    have hab : |(J N : ℝ)-(K N : ℝ)| ≤ 21 := by
      change K N ≤ J N+1 at ha
      change J N ≤ K N+21 at hb
      have ha' : (K N : ℝ) ≤ J N+1 := by exact_mod_cast ha
      have hb' : (J N : ℝ) ≤ K N+21 := by exact_mod_cast hb
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (K N) : (0:ℝ) ≤ _)]
    exact (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg m)).trans (by exact_mod_cast (show m*21 ≤ K N by omega))
  have ht := ((isLittleO_iff_tendsto' (hn.mono fun _ h₀ he => (h₀ he).elim)).mp err).add_const 1
  rw [zero_add] at ht
  have ratio : Tendsto (fun N => (J N : ℝ)/(K N : ℝ)) atTop (nhds 1) := by
    apply ht.congr'
    filter_upwards [hn] with N hN
    change ((J N : ℝ)-(K N : ℝ))/(K N : ℝ)+1 = _
    field_simp
    ring
  have h := least_input_excess_ratio.mul ratio
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [capIndex_tendsto.eventually_ge_atTop 1] with N hN
  have hj : (J N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [J]; omega)
  change _/(J N : ℝ)*((J N : ℝ)/(K N : ℝ)) = _/(K N : ℝ)
  exact div_mul_div_cancel₀ hj

end
end TreeLean.C.OneLabel
