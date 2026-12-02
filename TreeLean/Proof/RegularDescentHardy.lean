import TreeLean.Proof.PublishedHardyIncreasing

/-!
# Regular Descent-to-Hardy Theorem (Bachmann-free length-function theorem)

Because the Bachmann inequality `α{x} ≤ γ{1}` fails at every finite level for the
Buchholz-style fundamental sequences below `Λ = ϑ(Ω^ω · ω)`, classical length-function
theorems relying on the Bachmann property (such as Schmitz–Schnoebelen) do not apply
directly. This module establishes a self-contained, Bachmann-free replacement driven
solely by written-term regularity (`buchholz_strict_below`) and an `ω³` fuel pad:

For any strictly descending sequence `α₀ > α₁ > … > α_L` below `Λ` whose shifted
epsilon checkpoints `M_i := ϑ(Ω + α_i)` admit written terms with `2 * cost t_i + 10 ≤ B_i`
and sub-`f₃` step growth (`∀ y > B_i, B_{i+1} ≤ fgh 3 y`), the concrete Hardy run from
`(M_0 · 2, x₀)` (with `B_0 ≤ x₀`) reaches `(M_L · 2, x_L)` with `x₀ + L ≤ x_L`, hence
`x₀ + L ≤ H_{M_0 · 2}(x₀)` (and `w + L < H_β(w)` for every `β ∈ (M_0 · 2, Λ)` and `w ≥ B_0`).

This master theorem is completely independent of tree combinatorics and applies uniformly
to any well-quasi-order equipped with `ϑ`-valued residuals.
-/

namespace TreeLean.FDW
open Ordinal Order Theta Codes PublishedHardy OrdinaryDiagonal
noncomputable section

/-! ## Relative checkpoint hitting and `Hits` prefix evaluation -/

/-- For a checkpoint strictly below the current position, strict interior
regularity forces at least one successor step before the checkpoint. -/
theorem hit_relative {t : Term true} {a : Ordinal.{0}} {x : ℕ}
    (ha : a < limitOrdinal) (lt : termValue collapse t < a) (budget : PublishedHardy.cost t ≤ x) :
    ∃ y > x, Hits buchholzSteps a x (termValue collapse t) y := by
  induction a using Ordinal.limitRecOn generalizing x with
  | zero => exact (not_lt_zero lt).elim
  | add_one a ih =>
    rcases (lt_succ_iff.1 lt).lt_or_eq with h | h
    · obtain ⟨y, hy, go⟩ := ih ((lt_add_one _).trans ha) h (budget.trans (Nat.le_succ _))
      exact ⟨y, by omega, .succ go⟩
    · exact ⟨_, Nat.lt_succ_self _, .succ (h ▸ Hits.refl ..)⟩
  | limit a hl ih =>
    have step := buchholzSteps.lt a hl x
    obtain ⟨y, hy, go⟩ := ih _ step (step.trans ha) (buchholz_strict_below ha hl t lt x budget) budget
    exact ⟨y, hy, .limit hl go⟩

private theorem phi_of_power {t : VT} (ht : Normal t) {e : Ordinal.{0}} (he : raw t = ω ^ e) :
    t.isPhi = true := by
  cases t with
  | phi => rfl
  | zero => rw [raw] at he; exact False.elim ((opow_pos e omega0_pos).ne' he.symm)
  | add p r =>
    have hh := ht
    rw [Normal] at hh
    have hp : raw p < raw (.add p r) := by
      rw [raw]; exact lt_add_of_pos_right _ (positive hh.2.2.1 hh.2.2.2.1).1
    exact False.elim ((leading ht (by simp) (by simpa only [VT.lead] using hp.trans_eq he)).ne he)

private theorem add_bracket {e r : Ordinal.{0}} (hp : ω ^ e < limitOrdinal) (hr : r < limitOrdinal)
    (room : r < ω ^ (e + 1)) (lim : IsSuccLimit r) (x : ℕ) :
    buchholzSteps.bracket (ω ^ e + r) x = ω ^ e + buchholzSteps.bracket r x := by
  obtain ⟨p, hn, hv⟩ := exists_normal_name hp
  obtain ⟨t, ht, he⟩ := exists_normal_name hr
  have nz : t ≠ .zero := fun h => lim.ne_bot (by rw [← he, h, raw]; rfl)
  have hh : raw t.lead ≤ r := by
    rw [← he]
    cases t with
    | add => simp only [VT.lead, raw]; exact le_self_add
    | _ => exact le_rfl
  have ph : t.lead.isPhi = true := by
    cases t with
    | zero => contradiction
    | phi => rfl
    | add => rw [Normal] at ht; exact ht.1
  have principal : ∃ z : Ordinal.{0}, raw t.lead = ω ^ z := by
    cases eq : t.lead with
    | phi q A g => exact (raw_candidate q A g).2.1
    | _ => rw [eq] at ph; cases ph
  obtain ⟨z, ez⟩ := principal
  have le : z ≤ e := lt_succ_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 (ez ▸ hh.trans_lt room))
  have hn' : Normal (.add p t) := by
    rw [Normal]
    exact ⟨phi_of_power hn hv, hn, ht, nz, by rw [hv, ez]; exact (isNormal_opow one_lt_omega0).monotone le⟩
  simpa only [hv, he] using buchholz_sum p t hn' (he ▸ lim) x

theorem hits_power_prefix {e a b : Ordinal.{0}} {n m : ℕ} (hp : ω ^ e < limitOrdinal)
    (h : Hits buchholzSteps a n b m) (ha : a < limitOrdinal) (small : a < ω ^ (e + 1)) :
    Hits buchholzSteps (ω ^ e + a) n (ω ^ e + b) m := by
  induction h with
  | refl => exact .refl ..
  | @succ v u i j hh ih =>
    rw [← add_assoc]
    exact .succ (ih ((lt_add_one _).trans ha) ((lt_add_one _).trans small))
  | @limit v u i j hl hh ih =>
    apply Hits.limit (isSuccLimit_add _ hl)
    rw [add_bracket hp ha small hl]
    exact ih ((buchholzSteps.lt v hl i).trans ha) ((buchholzSteps.lt v hl i).trans small)

private theorem hits_multiple_prefix {e a b : Ordinal.{0}} {n m : ℕ} (he : ω ^ e < limitOrdinal)
    (h : Hits buchholzSteps a n b m) (small : a ≤ ω ^ e) (t : VT) (ht : Normal t)
    (cap : (ω ^ e) * raw t < limitOrdinal) :
    Hits buchholzSteps ((ω ^ e) * raw t + a) n ((ω ^ e) * raw t + b) m := by
  have below : a < limitOrdinal := small.trans_lt he
  induction t using VT.ind with
  | hz => simpa only [raw, mul_zero, zero_add] using h
  | hp q A g _ _ =>
    obtain ⟨v, hv⟩ := (raw_candidate q A g).2.1
    rw [hv, ← opow_add] at cap ⊢
    exact hits_power_prefix cap h below (small.trans_lt ((isNormal_opow one_lt_omega0).strictMono
      (lt_of_le_of_lt le_self_add (lt_add_one _))))
  | ha p r _ ihr =>
    rw [Normal] at ht
    have pw : ∃ z : Ordinal.{0}, raw p = ω ^ z := by
      cases p with
      | phi => exact (raw_candidate ..).2.1
      | _ => cases ht.1
    obtain ⟨z, hz⟩ := pw
    rw [raw, mul_add, hz, ← opow_add] at cap ⊢
    have hq := ihr ht.2.2.1 (le_add_self.trans_lt cap)
    have hr : raw r < ω ^ (z + 1) := leading ht.2.2.1 ht.2.2.2.1
      ((ht.2.2.2.2.trans_eq hz).trans_lt ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)))
    have hlt := (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 hr
    rw [← opow_add, ← add_assoc] at hlt
    have ha' : a < ω ^ (e + z + 1) := small.trans_lt ((isNormal_opow one_lt_omega0).strictMono
      (lt_of_le_of_lt le_self_add (lt_add_one _)))
    rw [add_assoc, add_assoc]
    exact hits_power_prefix (le_self_add.trans_lt cap) hq
      (eps_principal top_epsilon (le_add_self.trans_lt cap) below)
      (isPrincipal_add_omega0_opow _ hlt ha')

theorem finishes (a : Ordinal.{0}) (n : ℕ) :
    Hits buchholzSteps a n 0 (hardy buchholzSteps a n) := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simpa using Hits.refl (s := buchholzSteps) 0 n
  | add_one a ih => rw [hardy_succ]; exact .succ (ih _)
  | limit a hl ih => rw [hardy_limit _ hl]; exact .limit hl (ih _ (buchholzSteps.lt _ hl _) _)

private theorem hits_block {e a v : Ordinal.{0}} (he : ω ^ e < limitOrdinal)
    (hv : v < limitOrdinal) (cap : ω ^ e * v < limitOrdinal) (h : a ≤ ω ^ e) (n : ℕ) :
    Hits buchholzSteps (ω ^ e * v + a) n (ω ^ e * v) (hardy buchholzSteps a n) := by
  obtain ⟨t, ht, rfl⟩ := exists_normal_name hv
  simpa only [add_zero] using hits_multiple_prefix he (finishes a n) h t ht cap

private theorem omega_lt_top : ω < limitOrdinal := by
  simpa only [opow_one] using eps_opow_lt top_epsilon (eps_one_lt top_epsilon)

theorem finite_power_lt_top (d : ℕ) : ω ^ (d : Ordinal.{0}) < limitOrdinal :=
  eps_opow_lt top_epsilon ((natCast_lt_omega0 _).trans omega_lt_top)

theorem copies_eval {e : Ordinal.{0}} (hp : ω ^ e * ω < limitOrdinal) (k x : ℕ) :
    hardy buchholzSteps (ω ^ e * k) x = (hardy buchholzSteps (ω ^ e))^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hl : ω ^ e * k < ω ^ e * ω :=
      (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 k)
    have pp : ω ^ e < ω ^ e * ω := by
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 one_lt_omega0
    rw [Nat.cast_succ, mul_add, mul_one, (hits_block (pp.trans hp)
      ((natCast_lt_omega0 k).trans omega_lt_top) (hl.trans hp) le_rfl x).same_output, ih,
      Function.iterate_succ_apply]

theorem finite_power_eval (k : ℕ) : hardy buchholzSteps (ω ^ (k : Ordinal.{0})) = fgh k := by
  induction k with
  | zero =>
    funext n
    simp only [Nat.cast_zero, opow_zero, fgh]
    simpa only [zero_add, hardy_zero] using hardy_succ buchholzSteps 0 n
  | succ k ih =>
    have hp := finite_power_lt_top (k + 1)
    rw [Nat.cast_succ, opow_add_one] at hp ⊢
    funext n
    rw [hardy_limit _ (isSuccLimit_mul_right (opow_pos _ omega0_pos) isSuccLimit_omega0),
      buchholz_succ_power _ hp, copies_eval hp, ih]
    rfl

/-! ## Shifted epsilon checkpoints `checkpoint α = ϑ(Ω + α)` -/

/-- The shifted epsilon checkpoint `ϑ(Ω + α)` associated with an ordinal `α < Λ`. -/
def checkpoint (α : Ordinal.{0}) : Ordinal.{0} := collapse (big + α)

private theorem big_add_lt_endpoint {α : Ordinal.{0}} (hα : α < big) :
    big + α < endpoint := by
  have hP : IsPrincipal (· + ·) weight := by
    rw [weight, W_eq_opow goodOmega_omegaOne]; exact isPrincipal_add_omega0_opow _
  have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  exact (hP hbw (hα.trans hbw)).trans_le (le_mul_left _ omega0_pos)

theorem checkpoint_eps {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    ω ^ checkpoint α = checkpoint α :=
  high_candidate_epsilon le_self_add (collapse_isLeast (big_add_lt_endpoint (hα.trans top_lt_big)).le).1

theorem checkpoint_lt_top {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    checkpoint α < limitOrdinal := by
  rw [checkpoint, ← collapse_endpoint]
  refine (collapse_lt_iff (big_add_lt_endpoint (hα.trans top_lt_big)) le_rfl).2 ?_
  rw [collapse_endpoint]
  exact dd_affordable (big_add_lt_endpoint (hα.trans top_lt_big)).le top_epsilon top_lt_big.le
    (.add .omega (.base hα))

theorem ord_mul_two (a : Ordinal.{0}) : a * 2 = a + a := by
  rw [← one_add_one_eq_two, mul_add, mul_one]

theorem checkpoint_two_lt_top {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    checkpoint α * 2 < limitOrdinal := by
  rw [ord_mul_two]
  exact eps_principal top_epsilon (checkpoint_lt_top hα) (checkpoint_lt_top hα)

theorem checkpoint_strictMono {α β : Ordinal.{0}} (h : α < β) (hβ : β < limitOrdinal) :
    checkpoint α < checkpoint β := by
  have hβb : β < big := hβ.trans top_lt_big
  have hle : big + β ≤ endpoint := (big_add_lt_endpoint hβb).le
  have hc := (collapse_isLeast hle).1
  have he := high_candidate_epsilon le_self_add hc
  have hβ_lt : β < collapse (big + β) := by
    have h0 := (hc.2.2.1.2.2.2 0).1
    have hdig : dig big 0 (big + β) = β := by
      have h1 : big + β = big * 1 + β := by rw [mul_one]
      rw [h1, dig_zero, mul_add_mod_self, mod_eq_of_lt hβb]
    rwa [hdig] at h0
  refine (collapse_lt_iff ((add_lt_add_iff_left big).2 h) hle).2 ?_
  exact dd_affordable (((add_lt_add_iff_left big).2 h).le.trans hle) he hc.1.le
    (.add .omega (.base (h.trans hβ_lt)))

private theorem termValue_lift (t : Term false) : termValue collapse (liftTerm t) = denote t := by
  induction t with
  | zero => rfl
  | add _ _ ia ib => simp only [liftTerm, termValue, denote, ia, ib]
  | theta _ ia => simp only [liftTerm, termValue, denote, ia]
  | digit _ _ _ ie ic it => simp only [liftTerm, termValue, denote, ie, ic, it]
  | marker h _ _ => nomatch h
  | row h _ _ _ _ => nomatch h

/-! ## Master Regular Descent-to-Hardy Theorem -/

/-- Single abstract `ω³`-padded Hardy transition between two checkpoints `α' < α < Λ`. -/
theorem regular_descent_step {α α' : Ordinal.{0}} {t t' : Term false} {B B' x : ℕ}
    (hα : α < limitOrdinal) (hlt : α' < α)
    (ht : denote t = checkpoint α) (ht' : denote t' = checkpoint α')
    (hB : 2 * cost t + 10 ≤ B) (hB' : 2 * cost t' + 10 ≤ B')
    (hstep : ∀ y, B < y → B' ≤ fgh 3 y) (hx : B ≤ x) :
    ∃ x', Hits buchholzSteps (checkpoint α * 2) x (checkpoint α' * 2) x' ∧
      x + 1 ≤ x' ∧ B' ≤ x' := by
  let one : Term false := .theta .zero
  let cube : Term false := .theta (.add (.add one one) one)
  have hcube_val : denote cube = ω ^ (3 : Ordinal.{0}) := by
    simp only [cube, one, denote, collapse_zero]
    have h3 : ((1 : Ordinal.{0}) + 1) + 1 = (3 : ℕ) := by norm_num
    rw [h3]; exact collapse_nat 3
  have hcube_cost : cost cube = 9 := rfl
  let t1 : Term true := liftTerm (.add t cube)
  have ht1_val : termValue collapse t1 = checkpoint α + ω ^ (3 : Ordinal.{0}) := by
    rw [termValue_lift]; simp only [denote, ht, hcube_val]
  have he := checkpoint_eps hα
  have hω_lt : ω < checkpoint α := by simpa only [opow_one] using eps_opow_lt he (eps_one_lt he)
  have hcube_lt_cp : ω ^ (3 : Ordinal.{0}) < checkpoint α :=
    eps_opow_lt he ((natCast_lt_omega0 3).trans hω_lt)
  have ht1_lt : termValue collapse t1 < checkpoint α * 2 := by
    rw [ht1_val, ord_mul_two]; exact (add_lt_add_iff_left _).2 hcube_lt_cp
  have ht1_cost : cost t1 ≤ x := by
    rw [cost_liftTerm]; simp only [cost, hcube_cost]; omega
  obtain ⟨y, hy, hgo1⟩ := hit_relative (checkpoint_two_lt_top hα) ht1_lt ht1_cost
  rw [ht1_val] at hgo1
  have hgo2 : Hits buchholzSteps (checkpoint α + ω ^ (3 : Ordinal.{0})) y (checkpoint α) (fgh 3 y) := by
    have hcube_lt : ω ^ (3 : Ordinal.{0}) < ω ^ (checkpoint α + 1) :=
      (hcube_lt_cp.trans_eq he.symm).trans ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _))
    have hp := hits_power_prefix (e := checkpoint α) (by rw [he]; exact checkpoint_lt_top hα)
      (finishes (ω ^ (3 : Ordinal.{0})) y) (finite_power_lt_top 3) hcube_lt
    have heval : hardy buchholzSteps (ω ^ (3 : Ordinal.{0})) y = fgh 3 y := by
      simpa only [Nat.cast_ofNat] using congrFun (finite_power_eval 3) y
    rw [he, add_zero, heval] at hp
    exact hp
  have hfuel : B' ≤ fgh 3 y := hstep y (by omega)
  have hy_le : y ≤ fgh 3 y := iter_mono (fun _ hz => fgh_two_infl hz) (by omega) (Nat.zero_le y)
  let t2 : Term true := liftTerm (.add t' t')
  have ht2_val : termValue collapse t2 = checkpoint α' * 2 := by
    rw [termValue_lift]; simp only [denote, ht', ord_mul_two]
  have ht2_lt : termValue collapse t2 < checkpoint α := by
    rw [ht2_val, ord_mul_two]
    exact eps_principal he (checkpoint_strictMono hlt hα) (checkpoint_strictMono hlt hα)
  have ht2_cost : cost t2 ≤ fgh 3 y := by
    rw [cost_liftTerm]; simp only [cost]; omega
  obtain ⟨x', hx', hgo3⟩ := hit_relative (checkpoint_lt_top hα) ht2_lt ht2_cost
  rw [ht2_val] at hgo3
  exact ⟨x', (hgo1.trans hgo2).trans hgo3, by omega, by omega⟩

/-- **Regular Descent-to-Hardy Theorem (hits form).**
Any strictly descending sequence `α₀ > α₁ > … > α_L` below `Λ` with written checkpoints of
budget `B_i` and sub-`f₃` growth is traversed by the concrete Hardy run from `(M_0 · 2, x₀)`. -/
theorem regular_descent_hits : ∀ {L : ℕ} (α : Fin (L + 1) → Ordinal.{0}) (B : Fin (L + 1) → ℕ),
    (∀ i, α i < limitOrdinal) →
    (∀ i (hi : i < L), α ⟨i + 1, by omega⟩ < α ⟨i, by omega⟩) →
    (∀ i, ∃ t : Term false, denote t = checkpoint (α i) ∧ 2 * cost t + 10 ≤ B i) →
    (∀ i (hi : i < L) y, B ⟨i, by omega⟩ < y → B ⟨i + 1, by omega⟩ ≤ fgh 3 y) →
    ∀ {x₀ : ℕ}, B ⟨0, Nat.succ_pos L⟩ ≤ x₀ →
      ∃ xL, Hits buchholzSteps (checkpoint (α ⟨0, Nat.succ_pos L⟩) * 2) x₀
          (checkpoint (α ⟨L, Nat.lt_succ_self L⟩) * 2) xL ∧
        x₀ + L ≤ xL
  | 0, α, B, _, _, _, _, x₀, _ => ⟨x₀, Hits.refl .., by simp⟩
  | L + 1, α, B, hbound, hdesc, hwrite, hstep, x₀, hx₀ => by
    obtain ⟨t₀, ht₀, hB₀⟩ := hwrite ⟨0, Nat.succ_pos _⟩
    obtain ⟨t₁, ht₁, hB₁⟩ := hwrite ⟨1, by omega⟩
    obtain ⟨x₁, hgo1, hx1, hB1_le⟩ := regular_descent_step
      (hbound ⟨0, Nat.succ_pos _⟩) (hdesc 0 (Nat.succ_pos L))
      ht₀ ht₁ hB₀ hB₁ (hstep 0 (Nat.succ_pos L)) hx₀
    let α' : Fin (L + 1) → Ordinal.{0} := fun i => α ⟨i.val + 1, by omega⟩
    let B' : Fin (L + 1) → ℕ := fun i => B ⟨i.val + 1, by omega⟩
    obtain ⟨xL, hgo2, hxL⟩ := regular_descent_hits α' B'
      (fun i => hbound ⟨i.val + 1, by omega⟩)
      (fun i hi => hdesc (i + 1) (by omega))
      (fun i => hwrite ⟨i.val + 1, by omega⟩)
      (fun i hi y hy => hstep (i + 1) (by omega) y hy)
      hB1_le
    exact ⟨xL, hgo1.trans hgo2, by omega⟩

/-- **Regular Descent-to-Hardy Theorem (numeric upper bound below any `β ∈ (M₀ · 2, Λ)`).** -/
theorem regular_descent_below {L : ℕ} {β : Ordinal.{0}}
    (α : Fin (L + 1) → Ordinal.{0}) (B : Fin (L + 1) → ℕ)
    (hβ_lt : β < limitOrdinal)
    (hα_lt : checkpoint (α ⟨0, Nat.succ_pos L⟩) * 2 < β)
    (hbound : ∀ i, α i < limitOrdinal)
    (hdesc : ∀ i (hi : i < L), α ⟨i + 1, by omega⟩ < α ⟨i, by omega⟩)
    (hwrite : ∀ i, ∃ t : Term false, denote t = checkpoint (α i) ∧ 2 * cost t + 10 ≤ B i)
    (hstep : ∀ i (hi : i < L) y, B ⟨i, by omega⟩ < y → B ⟨i + 1, by omega⟩ ≤ fgh 3 y)
    {w : ℕ} (hw : B ⟨0, Nat.succ_pos L⟩ ≤ w) :
    w + L < hardy buchholzSteps β w := by
  obtain ⟨t₀, ht₀, hB₀⟩ := hwrite ⟨0, Nat.succ_pos L⟩
  let t_init : Term true := liftTerm (.add t₀ t₀)
  have ht_val : termValue collapse t_init = checkpoint (α ⟨0, Nat.succ_pos L⟩) * 2 := by
    rw [termValue_lift]; simp only [denote, ht₀, ord_mul_two]
  have ht_cost : cost t_init ≤ w := by
    rw [cost_liftTerm]; simp only [cost]; omega
  obtain ⟨x₀, hx₀, hgo₀⟩ := hit_relative hβ_lt (ht_val ▸ hα_lt) ht_cost
  rw [ht_val] at hgo₀
  obtain ⟨xL, hgo_tail, hxL⟩ := regular_descent_hits α B hbound hdesc hwrite hstep (x₀ := x₀) (by omega)
  have hfinal : xL ≤ hardy buchholzSteps β w := by
    rw [(hgo₀.trans hgo_tail).same_output]
    exact le_hardy _ _ _
  omega

end
end TreeLean.FDW
