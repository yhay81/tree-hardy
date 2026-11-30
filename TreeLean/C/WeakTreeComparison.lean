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

end
end TreeLean.C.OneLabel
