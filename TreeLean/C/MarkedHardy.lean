import TreeLean.C.MarkedOpening
import TreeLean.C.StarHardyScale
import TreeLean.Proof.PublishedHardyTREE

/-! The specific Buchholz Hardy function for the one-mark game and its inverse.
Input monotonicity of the transfinite evaluation is unnecessary for inversion. -/

namespace TreeLean.C.OneLabel.Marked
open Ordinal Order Theta FDW FDW.Codes OrdinaryDiagonal Filter
noncomputable section

def forestExponent : Ordinal.{0} := levelBase 1 0 * ω
def forestType : Ordinal.{0} := ω ^ forestExponent
def blockExponent : Ordinal.{0} := ω ^ forestType + forestExponent
def block : Ordinal.{0} := ω ^ blockExponent
def index : Ordinal.{0} := block * ω

theorem svo_lt_endpoint : levelBase 1 0 < limitOrdinal := by
  have h := raw_below (.phi 1 [] .zero)
  rw [← collapse_level 1]
  simpa [raw_phi,arg,pack,raw] using h

private theorem eps_times_omega {x : Ordinal.{0}} (hx : x < limitOrdinal) :
    x*ω < limitOrdinal := by
  have h := eps_opow_lt top_epsilon (add_one_lt_of_limit (eps_limit top_epsilon) hx)
  rw [opow_add,opow_one] at h
  exact (show x*ω ≤ ω^x*ω by gcongr; exact right_le_opow x one_lt_omega0).trans_lt h

theorem index_lt_endpoint : index < limitOrdinal :=
  eps_times_omega (eps_opow_lt top_epsilon (eps_principal top_epsilon
    (eps_opow_lt top_epsilon (eps_opow_lt top_epsilon (eps_times_omega svo_lt_endpoint)))
    (eps_times_omega svo_lt_endpoint)))

theorem trace_size_at {a : Ordinal.{0}} (ha : a < limitOrdinal) :
    ∃ g : ℕ → ℕ, Primrec g ∧ Monotone g ∧ ∀ n j (hj : j < (states buchholzSteps a n).length),
      ∃ u : VT, Normal u ∧ raw u = (states buchholzSteps a n)[j] ∧ sizeOf u ≤ g (n+j) := by
  obtain ⟨t,ht,he⟩ := exists_normal_name ha
  rw [← he]
  exact fixed_trace_names _ clauseBudget clauseBudget_primrec clauseBudget_mono
    (name_bound_of_clauses _ buchholz_sum (cover_of_equation buchholz_principal)) t ht

def H := hardy buchholzSteps index

theorem index_bracket (n : ℕ) : buchholzSteps.bracket index n = block*n :=
  buchholz_succ_power blockExponent index_lt_endpoint n

theorem H_step (n : ℕ) : H n = hardy buchholzSteps (block*n) n := by
  have lim : IsSuccLimit index := isSuccLimit_mul_right (opow_pos blockExponent omega0_pos) isSuccLimit_omega0
  rw [H,hardy_limit _ lim,index_bracket]

def hardyInverse (a : Ordinal.{0}) (m : ℕ) :=
  firstWidth (hardy buchholzSteps a) (fun m => ⟨m,le_hardy ..⟩) m

abbrev inverse := hardyInverse index

theorem hardyInverse_spec (a : Ordinal.{0}) (m : ℕ) : m ≤ hardy buchholzSteps a (hardyInverse a m) := by
  classical
  exact Nat.find_spec (show ∃ q, m ≤ hardy buchholzSteps a q from ⟨m,le_hardy ..⟩)

theorem inverse_spec (m : ℕ) : m ≤ H (inverse m) := hardyInverse_spec _ _

theorem inverse_min {m n : ℕ} (h : m ≤ H n) : inverse m ≤ n := by
  classical
  exact Nat.find_min' (show ∃ q, m ≤ H q from ⟨m,le_hardy ..⟩) h

theorem hardyInverse_tendsto (a : Ordinal.{0}) : Tendsto (hardyInverse a) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [eventually_ge_atTop ((Finset.range b).sup (hardy buchholzSteps a) + 1)] with m hm
  by_contra! h
  have bound := Finset.le_sup (f := hardy buchholzSteps a) (Finset.mem_range.2 h)
  have := (hardyInverse_spec a m).trans bound
  omega

theorem inverse_tendsto : Tendsto inverse atTop atTop := hardyInverse_tendsto index

theorem target_tendsto : Tendsto openingTarget atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [capIndex_tendsto.eventually_ge_atTop (b+21)] with N hn
  have := (hardyClockIndex_window N).2
  unfold openingTarget
  omega

/-- The actual deficit limit follows from additive square-root bounds at
the specific finite opening target. The denominator is the concrete inverse. -/
theorem deficit_limit_of_width {C : ℕ}
    (width : ∀ᶠ N in atTop, let h := inverse (openingTarget N)
                            let q := openingWidth N (openingTarget N)
                            h ≤ q+C ∧ q ≤ h+h.sqrt+C) :
    Tendsto (fun N : ℕ => ((3*N+3*hardyClockIndex N : ℝ)-FiniteLabel.leastMaxInput 1 N) /
      inverse (openingTarget N)) atTop (nhds 3) := by
  let h := fun N => inverse (openingTarget N)
  let V := fun N => 3*N+3*hardyClockIndex N
  let I := FiniteLabel.leastMaxInput 1
  have divg : Tendsto h atTop atTop := inverse_tendsto.comp target_tendsto
  have err : (fun N : ℕ => (V N : ℝ)-(I N : ℝ)-3*(h N : ℝ)) =o[atTop] (fun N => (h N : ℝ)) := by
    apply Asymptotics.isLittleO_iff_nat_mul_le.mpr
    intro m
    filter_upwards [eventually_ge_atTop (2^40),width,
      divg.eventually_ge_atTop ((6*m)*(6*m)),
      divg.eventually_ge_atTop (2*m*(3*C+78))] with N hn hw hs hc
    obtain ⟨hl,hu⟩ := deficit_inverse_bounds hn hw.1 hw.2
    change 3*(h N : ℤ)-(3*C+78 : ℕ) ≤ (V N : ℤ)-(I N : ℤ) at hl
    change (V N : ℤ)-(I N : ℤ) ≤ 3*(h N : ℤ)+(3*(h N).sqrt+3*C+5 : ℕ) at hu
    have hl' : 3*(h N : ℝ)-(3*(C:ℝ)+78) ≤ (V N:ℝ)-(I N:ℝ) := by exact_mod_cast hl
    have hu' : (V N:ℝ)-(I N:ℝ) ≤ 3*(h N:ℝ)+(3*((h N).sqrt:ℝ)+3*(C:ℝ)+5) := by exact_mod_cast hu
    have hab : |(V N:ℝ)-(I N:ℝ)-3*(h N:ℝ)| ≤ (3*(h N).sqrt+3*C+78 : ℕ) := by
      push_cast
      exact abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (h N).sqrt],by linarith⟩
    have hs' := (Nat.mul_le_mul_right (h N).sqrt (Nat.le_sqrt.2 hs)).trans (Nat.sqrt_le _)
    have hm : m*(3*(h N).sqrt+3*C+78) ≤ h N := by nlinarith only [hs',hc]
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (h N) : (0:ℝ) ≤ _)]
    exact (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg m)).trans (by exact_mod_cast hm)
  have hn : ∀ᶠ N : ℕ in atTop, (h N : ℝ) ≠ 0 :=
    (divg.eventually_ge_atTop 1).mono fun N hN => Nat.cast_ne_zero.mpr (by omega)
  have he := ((Asymptotics.isLittleO_iff_tendsto' (hn.mono fun _ h he => (h he).elim)).mp err).add_const 3
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [hn] with N hN
  change ((V N:ℝ)-(I N:ℝ)-3*(h N:ℝ))/(h N:ℝ)+3 = _
  change _ = ((3*N+3*hardyClockIndex N:ℝ)-I N)/(h N:ℝ)
  simp only [V,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

/-- The opening represented by the independent marked game gives the signed
deficit equivalent without any representation or Hardy assumptions. -/
theorem deficit_Q_limit :
    Tendsto (fun N : ℕ => ((3*N+3*hardyClockIndex N : ℝ)-FiniteLabel.leastMaxInput 1 N) /
      Q (openingTarget N)) atTop (nhds 3) := by
  apply deficit_width_ratio.congr'
  filter_upwards [eventually_ge_atTop (2^40)] with N hn
  rw [target_width_eq_Q hn]

theorem deficit_limit_of_length_comparison {U C : ℕ}
    (upper : ∀ᶠ q in atTop, L q ≤ H (q+U))
    (lower : ∀ᶠ n in atTop, H n ≤ L (n+n.sqrt+C)) :
    Tendsto (fun N : ℕ => ((3*N+3*hardyClockIndex N : ℝ)-FiniteLabel.leastMaxInput 1 N) /
      inverse (openingTarget N)) atTop (nhds 3) := by
  have dq : Tendsto Q atTop atTop := firstWidth_tendsto (fun m => ⟨m,diagonal m⟩) L_mono
  apply deficit_limit_of_width (C := max U C)
  filter_upwards [eventually_ge_atTop (2^40),(dq.comp target_tendsto).eventually upper,
    (inverse_tendsto.comp target_tendsto).eventually lower] with N hn hu hl
  rw [target_width_eq_Q hn]
  exact ⟨(inverse_min ((Q_spec _).trans hu)).trans (Nat.add_le_add_left (le_max_left ..) _),
    (Q_min ((inverse_spec _).trans hl)).trans (Nat.add_le_add_left (le_max_right ..) _)⟩

end
end TreeLean.C.OneLabel.Marked
