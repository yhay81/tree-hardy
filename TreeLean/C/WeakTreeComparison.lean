import TreeLean.C.OneLabelLengthModel

/-! # The weak tree function at the small Veblen ordinal

Compare the residual length upper bound with the *same* slope-one-seventh
controlled descent that maps back to one-label trees. A padding segment at each
source step buys the next norm bound. The outermost segment only has to buy
the initial exponential budget. A second segment covers the cost of starting the first. -/

namespace TreeLean.C.OneLabel

open Ordinal

noncomputable section

/-- Initial offset used by the simulation of one source term of norm at most `b`. -/
def reserve (b : ℕ) := 2^30*(b+16)^2

private theorem reserve_pow {e : ℕ} (he : 4 ≤ e) :
    7*reserve (2^e) ≤ 2^(40+2*e) := by
  have h : 16 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he
  calc
    _ ≤ 7*(2^30*(2*2^e)^2) := by
      unfold reserve
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ ≤ 2^40*(2^e)^2 := by nlinarith only [sq_nonneg ((2:ℕ)^e)]
    _ = _ := by rw [pow_add, Nat.mul_comm 2 e, pow_mul]

/-- A prefix of at least one step that finances the change of offset. -/
theorem paid_step {t : VT} (ht : NF t) {β : Ordinal.{0}} (hβ : β ≤ (Mt t).repr)
    {X Y Q : ℕ} (hx : ts (Mt t) + padT Q ≤ X) (hy : Y ≤ X + 2^Q/7) :
    1 + Gc 7 Y 0 β ≤ Gc 7 X 0 ((Mt t).repr*2) := by
  have h := (Gc_mono_x 7 0 hy β).trans (by
    simpa only [zero_add] using Gc_after (c := 7) (x := X) (i := 0) (L := 2^Q) (by decide) β)
  have hb := boost ht hβ hx
  have := Nat.one_le_two_pow (n := Q)
  omega

private theorem pay_update {b b' : ℕ} (hb : b' ≤ nextBound b)
    {t : VT} (ht : NF t) (hn : ts t ≤ b) {β : Ordinal.{0}} (hβ : β ≤ (Mt t).repr) :
    1 + Gc 7 (reserve b') 0 β ≤ Gc 7 (reserve b) 0 ((Mt t).repr*2) := by
  let e := growthExponent b
  let Q := 2^(e+10)
  apply paid_step ht hβ (Q := Q)
  · have hlog : Nat.log 2 (Q+1) ≤ (e+10)+2 :=
      (Nat.log_mono_right (by dsimp [Q]; omega)).trans (log_pow_add (e+10))
    have hp := padT_le Q
    have hnorm := ts_Mt ht
    dsimp [reserve,e,growthExponent] at *
    nlinarith
  · suffices 7*reserve b' ≤ 2^Q by omega
    have hu : 7*reserve b' ≤ 7*reserve (nextBound b) := by unfold reserve; gcongr
    apply hu.trans
    change 7*reserve (2^(2^e)) ≤ 2^Q
    have he : 2 ≤ e := by dsimp [e,growthExponent]; nlinarith
    have he' : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he
    apply (reserve_pow he').trans
    apply Nat.pow_le_pow_right (by decide)
    dsimp [Q]
    rw [pow_add]
    norm_num
    omega

/-- A control can be simulated by slope-one-seventh descent if one update is
bounded by `nextBound`. Only the ordinal of the current term and the current
budget enter the induction. -/
theorem simulate_control (φ B : ℕ → ℕ) (hφ : ∀ i, φ i ≤ B (i+1))
    (hB : ∀ i, B (i+1) ≤ nextBound (B i)) (i : ℕ) (t : VT) (ht : NF t) (hn : ts t ≤ B i) :
    Gf φ i t.repr ≤ Gc 7 (reserve (B i)) 0 ((Mt t).repr*2) := by
  by_cases hz : t.repr = 0
  · rw [hz, Gf_zero]; exact Nat.zero_le _
  · let u := predTm (φ i) t.repr
    obtain ⟨hu,hs,hlt,_⟩ := predTm_spec (pos_iff_ne_zero.2 hz) (φ i)
    have ih := simulate_control φ B hφ hB (i+1) u hu (hs.trans (hφ i))
    have hp := pay_update (hB i) ht hn (Mt_two_le hlt)
    rw [Gf_pos hz]
    exact (Nat.add_le_add_left ih 1).trans hp
termination_by t.repr
decreasing_by exact hlt

/-- The numerical upper bound obtained by iterating all residuals. -/
def residualUpper (N : ℕ) := 1 + Gf (weakControl N) 0 (cap (N+1)).repr

/-- The existing lower-bound yardstick at the small Veblen ordinal. -/
def svoLength (x : ℕ) := Gc 7 x 0 (levelBase 1 0)

/-- Length available below two copies of the arity-`k` cap, with enough spare
norm to run the padding of exponent `q`. -/
def capLength (k q : ℕ) := Gc 7 (3*k + 9 + padT q) 0 ((Mt (cap k)).repr*2)

/-- Increasing the cap arity by one costs three norm units. The padding at
the new cap can then cover the old offset. -/
theorem capLength_step (k q r : ℕ) (h : padT q ≤ 3 + padT r + 2^r/7) :
    capLength k q ≤ capLength (k+1) r := by
  have hp := paid_step (cap_nf (k+1)) (Mt_two_le (cap_lt_next k))
    (X := 3*(k+1)+9+padT r) (Y := 3*k+9+padT q) (Q := r)
    (by rw [Mt_cap, cap_norm]) (by omega)
  exact (Nat.le_add_left _ 1).trans hp

private def firstOffset (N : ℕ) := 3*(N+2)+9 + padT (128*(N+2))

/-- Simulate a residual control below a normal form `t`. Passing to any
larger normal form `u` pays the initial clock cost with one padding segment. -/
theorem controlled_le_padded (N : ℕ) (φ : ℕ → ℕ) (hφ : ∀ i, φ i ≤ clock N (i+1))
    {t u : VT} (ht : NF t) (hu : NF u) (hn : ts t ≤ clock N 0) (htu : t.repr < u.repr) :
    1 + Gf φ 0 t.repr ≤
      Gc 7 (ts (Mt u) + padT (128*(N+2))) 0 ((Mt u).repr*2) := by
  have hsim := simulate_control φ (clock N) hφ (fun _ => le_rfl) 0 t ht hn
  have hp := paid_step hu (Mt_two_le htu) (Y := reserve (clock N 0)) (Q := 128*(N+2))
    le_rfl (by
      suffices 7*reserve (clock N 0) ≤ 2^(128*(N+2)) by omega
      apply (reserve_pow (show 4 ≤ 32*(N+2) by omega)).trans
      apply Nat.pow_le_pow_right (by decide)
      omega)
  exact (Nat.add_le_add_left hsim 1).trans hp

/-- Any residual control under the same numerical clock can use this initial cap. -/
private theorem controlled_le_first (N : ℕ) (φ : ℕ → ℕ) (hφ : ∀ i, φ i ≤ clock N (i+1)) :
    1 + Gf φ 0 (cap (N+1)).repr ≤ capLength (N+2) (128*(N+2)) := by
  have hn : ts (cap (N+1)) ≤ clock N 0 := by
    rw [cap_norm]
    exact (show 3*(N+1)+9 ≤ 32*(N+2) by omega).trans (Nat.lt_two_pow_self).le
  simpa only [capLength, Mt_cap, cap_norm] using
    controlled_le_padded N φ hφ (cap_nf _) (cap_nf _) hn (cap_lt_next (N+1))

/-- The initial cap and padding exponent supplied by the residual simulation. -/
theorem residualUpper_le_first (N : ℕ) :
    residualUpper N ≤ capLength (N+2) (128*(N+2)) :=
  controlled_le_first N _ (weakControl_le_clock N)

private theorem firstOffset_le_log (N : ℕ) :
    firstOffset N ≤ 3*N + 11760 * Nat.log 2 (N+3) + 259200 := by
  have hlog : Nat.log 2 (128*(N+2)+1) ≤ Nat.log 2 (N+3) + 7 := by
    rw [← log_mul_two_pow (N+3) (by omega) 7]
    apply Nat.log_mono_right
    omega
  have := padT_le (128*(N+2))
  unfold firstOffset
  omega

/-- A second arity increase pays for the logarithmic overhead of the first one. -/
def comparisonInput (N : ℕ) :=
  3*N + 18 + padT (Nat.log 2 (Nat.log 2 (N+3) + 1) + 22)

private theorem first_le_svoLength (N : ℕ) :
    capLength (N+2) (128*(N+2)) ≤ svoLength (comparisonInput N) := by
  let l := Nat.log 2 (N+3)
  let q := Nat.log 2 (l+1) + 22
  have hcost : firstOffset N ≤ comparisonInput N + 2^q/7 := by
    have h := firstOffset_le_log N
    change firstOffset N ≤ 3*N + 11760*l + 259200 at h
    have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (l+1)
    rw [pow_succ] at hpow
    dsimp only [comparisonInput, q]
    rw [pow_add]
    norm_num
    omega
  have hp := paid_step (cap_nf (N+3)) (Mt_two_le (cap_lt_next (N+2)))
    (Q := q) (by rw [Mt_cap,cap_norm]; unfold comparisonInput; dsimp only [q,l]; omega) hcost
  exact (Nat.le_add_left _ 1).trans
    (hp.trans (Gc_mono_right 7 _ 0 (Mt_two_lt_levelBase 0 (cap_lt_svo (N+3)))))

theorem residualUpper_le_svoLength (N : ℕ) :
    residualUpper N ≤ svoLength (comparisonInput N) :=
  (residualUpper_le_first N).trans (first_le_svoLength N)

theorem comparisonInput_le_iterated_log (N : ℕ) :
    comparisonInput N ≤ 3*N + 11760 * Nat.log 2 (Nat.log 2 (Nat.log 2 (N+3)+1)+23) + 176868 := by
  let k := Nat.log 2 (Nat.log 2 (N+3)+1)
  calc
    comparisonInput N ≤ (3*N+18) + (11760*Nat.log 2 ((k+22)+1) + 2*11760*7 + 12210) :=
      Nat.add_le_add_left (padT_le (k+22)) _
    _ = 3*N + 11760 * Nat.log 2 ((k+22)+1) + 176868 := by omega
    _ = _ := rfl

/-- A simple affine estimate valid from input zero. -/
theorem comparisonInput_le_affine (N : ℕ) : comparisonInput N ≤ 3*N + N/8 + 224000 := by
  let l := Nat.log 2 (N+3)
  have h := comparisonInput_le_iterated_log N
  change comparisonInput N ≤ 3*N + 11760 * Nat.log 2 (Nat.log 2 (l+1)+23) + 176868 at h
  by_cases hl : l ≤ 22
  · have h₁ : Nat.log 2 (l+1) ≤ 4 :=
      Nat.log_mono_right (show l+1 ≤ 23 by omega)
    have h₂ : Nat.log 2 (Nat.log 2 (l+1)+23) ≤ 4 :=
      Nat.log_mono_right (show Nat.log 2 (l+1)+23 ≤ 27 by omega)
    omega
  · have hlower := (big_pow l (by omega)).trans (Nat.pow_log_le_self 2 (show N+3 ≠ 0 by omega))
    have hlog : Nat.log 2 (Nat.log 2 (l+1)+23) ≤ l+4 := by
      rw [show l+4 = Nat.log 2 ((N+3)*2^4) from (log_mul_two_pow (N+3) (by omega) 4).symm]
      apply Nat.log_mono_right
      have := Nat.log_le_self 2 (N+3)
      have := Nat.log_le_self 2 (l+1)
      dsimp only [l] at *
      omega
    omega

theorem residualUpper_le_four_mul {N : ℕ} (hN : 256000 ≤ N) :
    residualUpper N ≤ svoLength (4*N) := by
  apply (residualUpper_le_svoLength N).trans
  apply Gc_mono_x
  have := comparisonInput_le_affine N
  omega

/-- Any embedding relation satisfying these local ordinal and size estimates
has both bounds in the same canonical hierarchy at the small Veblen ordinal.
The clock bounds residual normal-form sizes; the coding costs at most
seven size units per norm unit, plus one. -/
theorem max_bad_length_at_svo {X : Type} {R : X → X → Prop} {size : X → ℕ}
    (N : ℕ) {φ : ℕ → ℕ}
    (P : ResidualPresentation R size (vertexLimit N) φ (cap (N+1)).repr)
    (hφ : ∀ i, φ i ≤ clock N (i+1))
    (E : OrdinalCoding R size (levelBase 1 0) (fun n => 7*n+1)) :
    ∃ m, IsGreatest {n | ∃ xs, ControlledBad R size (vertexLimit N) xs ∧ xs.length = n} m ∧
      svoLength (N/7) ≤ m ∧ m ≤ 1 + Gf φ 0 (cap (N+1)).repr ∧
      1 + Gf φ 0 (cap (N+1)).repr ≤ svoLength (comparisonInput N) := by
  obtain ⟨m, hm, hlo, hhi⟩ := max_bad_length_of_residuals_and_coding P E
    (fun j => N/7 + j/7) (by
      intro i n hn
      have := Nat.mul_div_le N 7
      have := Nat.mul_div_le i 7
      unfold vertexLimit
      omega)
  rw [Gf_slope_eq_Gc] at hlo
  exact ⟨m, hm, hlo, hhi, (controlled_le_first N φ hφ).trans (first_le_svoLength N)⟩

/-- Instantiating the local comparison theorem with the one-label embedding
gives an attained weak tree maximum and recovers the explicit residual bound. -/
theorem weak_tree_sandwich (N : ℕ) :
    ∃ m, IsWeakTree N m ∧ svoLength (N/7) ≤ m ∧ m ≤ residualUpper N ∧
      residualUpper N ≤ svoLength (comparisonInput N) := by
  obtain ⟨m, hm, hlo, hhi, hupper⟩ := max_bad_length_at_svo N
    (residualPresentation N) (weakControl_le_clock N) ordinalCoding
  obtain ⟨xs, hxs, hlen⟩ := hm.1
  exact ⟨m, ⟨⟨xs, controlledBad_iff.1 hxs, hlen⟩,
      fun ys hys => hm.2 ⟨ys, controlledBad_iff.2 hys, rfl⟩⟩, hlo, hhi, hupper⟩

end
end TreeLean.C.OneLabel
