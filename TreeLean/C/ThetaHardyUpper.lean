import TreeLean.C.ThetaWrite
import TreeLean.C.OrdinaryLeaf
import TreeLean.Proof.PublishedHardyIncreasing

/-!
# Direct `ϑ`-only Hardy upper bound `TREE(n) < H_Λ(n - 1)`

Every bad `TREE(n)` sequence (`n = q + 2 ≥ 3`) is simulated directly inside the
Buchholz Hardy hierarchy below `Λ = ϑ(Ω^ω · ω)` with zero auxiliary Veblen
hierarchy, zero descent yardstick, and zero translation layers:

1. Deleting the mandatory first leaf reduces a `Bad` sequence over `Fin (q + 2)`
   to a `BadWL 1` sequence `t₀ :: tail` over `Fin (q + 1)` with `t₀.size ≤ 2`.
2. One explicit variadic residual step at `t₀` lands at a name `N₀` with
   `nameSize N₀ ≤ 2 * q + 7` and `M(N₀) · 2 < b_q := ϑ(Ω^ω · q + Ω)`, where
   `M(Y) := ϑ(Ω + o(Y))`.
3. Every subsequent residual step `N → N'` (`o(N') < o(N)`) advances the Hardy run
   through `(M(N) · 2, x) ↦ (M(N) + ω³, y) ↦ (M(N), fgh 3 y) ↦ (M(N') · 2, x')`,
   using `writeName` (`cost ≤ 16 · nameSize²`) and the `ω³` fuel pad
   (`fgh 3 y = f₂^[y](y)` dominates `32 · (stepBudget K h)² + 8 · F + i + 61`
   in just two iterates of `f₂(z) = 2^z · z`).
4. The cost-two markers below `Θ_{q+1}` give `H_Λ(q + 1) = H_{b_q}^[y](y)` with
   `y ≥ max 4 (q + 3)`. Two iterates of `H_{b_q}` exceed the initial fuel budget
   `32 · (2q + 7)² + 76`, and the third iterate runs the entire residual chain.
-/

namespace TreeLean.C
open Ordinal Order Theta FDW FDW.Codes PublishedHardy OrdinaryDiagonal
noncomputable section

/-! ## Elementary fast-growing arithmetic and `Hits` prefix lemmas -/

private def fgh : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | k + 1, n => (fgh k)^[n] n

private theorem fgh_one (n : ℕ) : fgh 1 n = 2 * n := by
  have aux : ∀ k m, (fgh 0)^[k] m = m + k := by
    intro k; induction k with
    | zero => intro m; rfl
    | succ k ih => intro m; rw [Function.iterate_succ_apply', ih, fgh]; omega
  rw [fgh, aux]; omega

private theorem fgh_two (n : ℕ) : fgh 2 n = 2 ^ n * n := by
  have aux : ∀ k m, (fgh 1)^[k] m = 2 ^ k * m := by
    intro k; induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply', ih, fgh_one, pow_succ']
      ring
  exact aux n n

private theorem fgh_two_infl {z : ℕ} (hz : 2 ≤ z) : z + 1 ≤ fgh 2 z := by
  rw [fgh_two]
  have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) hz)
  omega

private theorem iter_mono {f : ℕ → ℕ} {a : ℕ} (hf : ∀ z, a ≤ z → z + 1 ≤ f z)
    {x : ℕ} (hx : a ≤ x) {i j : ℕ} (hij : i ≤ j) : f^[i] x ≤ f^[j] x := by
  have hge : ∀ k, a ≤ f^[k] x := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := hf _ ih; omega
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    have := hf _ (hge m); omega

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

private theorem hits_power_prefix {e a b : Ordinal.{0}} {n m : ℕ} (hp : ω ^ e < limitOrdinal)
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

private theorem finishes (a : Ordinal.{0}) (n : ℕ) :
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

private theorem finite_power_lt_top (d : ℕ) : ω ^ (d : Ordinal.{0}) < limitOrdinal :=
  eps_opow_lt top_epsilon ((natCast_lt_omega0 _).trans omega_lt_top)

private theorem copies_eval {e : Ordinal.{0}} (hp : ω ^ e * ω < limitOrdinal) (k x : ℕ) :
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

private theorem finite_power_eval (k : ℕ) : hardy buchholzSteps (ω ^ (k : Ordinal.{0})) = fgh k := by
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

/-! ## Name checkpoints `M(Y) = ϑ(Ω + o(Y))` and single-step Hardy simulation -/

private def M (Y : Nm) : Ordinal.{0} := collapse (big + o Y)

private theorem M_eps (Y : Nm) : ω ^ M Y = M Y := by
  have hle : big + o Y ≤ endpoint := by
    have hba : big + o Y = big + weight * (0 : ℕ) + pack [o Y] := by simp [pack]
    exact hba ▸ (oT_arg_lt 0 (by simpa using o_lt_big Y)).le
  exact high_candidate_epsilon le_self_add (collapse_isLeast hle).1

private theorem M_lt_top (Y : Nm) : M Y < limitOrdinal := by
  have hba : big + o Y = big + weight * (0 : ℕ) + pack [o Y] := by simp [pack]
  rw [M, hba, ← collapse_endpoint]
  refine (collapse_lt_iff (oT_arg_lt 0 (by simpa using o_lt_big Y)) le_rfl).2 ?_
  rw [collapse_endpoint]
  exact affordable_big_add_weight_pack 0 top_epsilon top_lt_big.le (by simpa using o_lt_top Y)

private theorem ord_mul_two (a : Ordinal.{0}) : a * 2 = a + a := by
  rw [← one_add_one_eq_two, mul_add, mul_one]

private theorem M_two_lt_top (Y : Nm) : M Y * 2 < limitOrdinal := by
  rw [ord_mul_two]
  exact eps_principal top_epsilon (M_lt_top Y) (M_lt_top Y)

private theorem M_strictMono {Y' Y : Nm} (h : o Y' < o Y) : M Y' < M Y :=
  collapse_big_add_lt h (o_lt_big Y)

/-! ### Elementary growth inequalities for the `ω³` fuel pad -/

private theorem stepBudget_le_pow (K : ℕ) : ∀ h : ℕ, stepBudget K h ≤ (K + h + 5) ^ (4 * h)
  | 0 => by simp [stepBudget]
  | h + 1 => by
    have ih := stepBudget_le_pow K h
    set B := K + (h + 1) + 5
    have hB : 6 ≤ B := by omega
    have hbase : K + h + 4 ≤ B := by omega
    have hprev : stepBudget K h ≤ B ^ (4 * h) :=
      ih.trans (Nat.pow_le_pow_left (by omega) _)
    have hsum : K + stepBudget K h + 5 ≤ B * B ^ (4 * h) := by
      cases h with
      | zero =>
        simp only [stepBudget, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
        omega
      | succ h' =>
        have hBp : B ≤ B ^ (4 * (h' + 1)) :=
          le_trans (by simp) (Nat.pow_le_pow_right (by omega) (show 1 ≤ 4 * (h' + 1) by omega))
        have h2 : 2 * B ^ (4 * (h' + 1)) ≤ B * B ^ (4 * (h' + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    calc
      stepBudget K (h + 1) = (K + h + 4) ^ 3 * (K + stepBudget K h + 5) := rfl
      _ ≤ B ^ 3 * (B * B ^ (4 * h)) := Nat.mul_le_mul (Nat.pow_le_pow_left hbase 3) hsum
      _ = B ^ (4 * (h + 1)) := by rw [← Nat.mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega

private theorem two_sq_le_pow : ∀ y : ℕ, 7 ≤ y → 2 * y ^ 2 ≤ 2 ^ y
  | 0, h => by omega
  | y + 1, h => by
    by_cases hy : y = 6
    · subst hy; decide
    · have ih := two_sq_le_pow y (by omega)
      have h1 : 2 * (y + 1) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
      rw [pow_succ' 2 y]
      linarith

private theorem eight_sq_le_pow : ∀ y : ℕ, 10 ≤ y → 8 * y ^ 2 + 1 ≤ 2 ^ y
  | 0, h => by omega
  | y + 1, h => by
    by_cases hy : y = 9
    · subst hy; decide
    · have ih := eight_sq_le_pow y (by omega)
      have h1 : 8 * (y + 1) ^ 2 + 1 ≤ 2 * (8 * y ^ 2 + 1) := by nlinarith
      rw [pow_succ' 2 y]
      linarith

private theorem fgh3_dominates {K F i h y : ℕ}
    (hy : 60 ≤ y) (hK : K ≤ y) (hF : F ≤ y) (hi : i + 10 ≤ y) (hh : h ≤ y ^ 2) :
    32 * (stepBudget K h) ^ 2 + 8 * F + (i + 1) + 60 ≤ fgh 3 y := by
  have hbase : K + h + 5 ≤ 2 ^ y := by
    have h1 : K + h + 5 ≤ 2 * y ^ 2 := by nlinarith
    exact h1.trans (two_sq_le_pow y (by omega))
  have hsb : stepBudget K h ≤ 2 ^ (4 * y ^ 3) := by
    calc
      stepBudget K h ≤ (K + h + 5) ^ (4 * h) := stepBudget_le_pow K h
      _ ≤ (2 ^ y) ^ (4 * h) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ (y * (4 * h)) := (pow_mul 2 y (4 * h)).symm
      _ ≤ 2 ^ (4 * y ^ 3) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hsq : (stepBudget K h) ^ 2 ≤ 2 ^ (8 * y ^ 3) := by
    calc
      (stepBudget K h) ^ 2 ≤ (2 ^ (4 * y ^ 3)) ^ 2 := Nat.pow_le_pow_left hsb 2
      _ = 2 ^ (8 * y ^ 3) := by rw [← pow_mul]; congr 1; ring
  have htail : 8 * F + (i + 1) + 60 ≤ 32 * 2 ^ (8 * y ^ 3) := by
    have hle : y ≤ 2 ^ (8 * y ^ 3) := by
      have h1 : y ≤ 2 ^ y := Nat.le_of_lt Nat.lt_two_pow_self
      exact h1.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
    omega
  have hlhs : 32 * (stepBudget K h) ^ 2 + 8 * F + (i + 1) + 60 ≤ 2 ^ (8 * y ^ 3 + 6) := by
    have h64 : 64 * 2 ^ (8 * y ^ 3) = 2 ^ (8 * y ^ 3 + 6) := by
      rw [pow_add]; norm_num; ring
    omega
  have hexp : 8 * y ^ 3 + 6 ≤ fgh 2 y := by
    rw [fgh_two]
    have h8 := eight_sq_le_pow y (by omega)
    have hmul := Nat.mul_le_mul_right y h8
    nlinarith
  have hstep2 : 2 ^ (8 * y ^ 3 + 6) ≤ (fgh 2)^[2] y := by
    have hpos : 1 ≤ fgh 2 y := by
      have := fgh_two_infl (z := y) (by omega); omega
    calc
      2 ^ (8 * y ^ 3 + 6) ≤ 2 ^ (fgh 2 y) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ 2 ^ (fgh 2 y) * fgh 2 y := Nat.le_mul_of_pos_right _ hpos
      _ = fgh 2 (fgh 2 y) := (fgh_two _).symm
      _ = (fgh 2)^[2] y := rfl
  exact hlhs.trans (hstep2.trans (iter_mono (fun _ hz => fgh_two_infl hz) (by omega) (by omega)))

/-- Single residual transition in the concrete Buchholz Hardy run. -/
private theorem hardy_step {Y Y' : Nm} {K F i h x : ℕ}
    (hlt : o Y' < o Y) (hY : nameSize Y ≤ K) (hY' : nameSize Y' ≤ stepBudget K h)
    (hh : h ≤ (x + 1) ^ 2) (hinv : 32 * K ^ 2 + F + i + 60 ≤ x) :
    ∃ x', Hits buchholzSteps (M Y * 2) x (M Y' * 2) x' ∧
      x + 1 ≤ x' ∧ 32 * (stepBudget K h) ^ 2 + 8 * F + (i + 1) + 60 ≤ x' := by
  let one : Term false := .theta .zero
  let cube : Term false := .theta (.add (.add one one) one)
  have hcube_val : denote cube = ω ^ (3 : Ordinal.{0}) := by
    simp only [cube, one, denote, collapse_zero]
    have h3 : ((1 : Ordinal.{0}) + 1) + 1 = (3 : ℕ) := by norm_num
    rw [h3]; exact collapse_nat 3
  have hcube_cost : cost cube = 9 := rfl
  let t1 : Term true := liftTerm (.add (writeM Y) cube)
  have ht1_val : termValue collapse t1 = M Y + ω ^ (3 : Ordinal.{0}) := by
    rw [termValue_lift]; simp only [denote, denote_writeM, hcube_val, M]
  have ht1_lt : termValue collapse t1 < M Y * 2 := by
    rw [ht1_val, ord_mul_two]
    have hMY_omega : ω < M Y := by simpa only [opow_one] using eps_opow_lt (M_eps Y) (eps_one_lt (M_eps Y))
    have hcube_lt : ω ^ (3 : Ordinal.{0}) < M Y :=
      eps_opow_lt (M_eps Y) ((natCast_lt_omega0 3).trans hMY_omega)
    exact (add_lt_add_iff_left _).2 hcube_lt
  have ht1_cost : cost t1 ≤ x := by
    rw [cost_liftTerm]
    have hcM := cost_writeM Y
    have hsq : (nameSize Y) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hY 2
    simp only [cost, hcube_cost]; nlinarith
  obtain ⟨y, hy, hgo1⟩ := hit_relative (M_two_lt_top Y) ht1_lt ht1_cost
  rw [ht1_val] at hgo1
  have hgo2 : Hits buchholzSteps (M Y + ω ^ (3 : Ordinal.{0})) y (M Y) (fgh 3 y) := by
    have hMY_omega : ω < M Y := by simpa only [opow_one] using eps_opow_lt (M_eps Y) (eps_one_lt (M_eps Y))
    have hcube_lt : ω ^ (3 : Ordinal.{0}) < ω ^ (M Y + 1) := by
      have h1 : ω ^ (3 : Ordinal.{0}) < ω ^ M Y :=
        (eps_opow_lt (M_eps Y) ((natCast_lt_omega0 3).trans hMY_omega)).trans_eq (M_eps Y).symm
      exact h1.trans ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (M Y)))
    have hp := hits_power_prefix (e := M Y) (by rw [M_eps]; exact M_lt_top Y)
      (finishes (ω ^ (3 : Ordinal.{0})) y) (finite_power_lt_top 3) hcube_lt
    have heval : hardy buchholzSteps (ω ^ (3 : Ordinal.{0})) y = fgh 3 y := by
      simpa only [Nat.cast_ofNat] using congrFun (finite_power_eval 3) y
    rw [M_eps, add_zero, heval] at hp
    exact hp
  have hK_le : K ≤ y := by
    by_cases hK0 : K = 0
    · omega
    · have : K ≤ K ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) K
      omega
  have hhh : h ≤ y ^ 2 := hh.trans (Nat.pow_le_pow_left (by omega) 2)
  have hfuel : 32 * (stepBudget K h) ^ 2 + 8 * F + (i + 1) + 60 ≤ fgh 3 y :=
    fgh3_dominates (by omega) hK_le (by omega) (by omega) hhh
  have hy_le : y ≤ fgh 3 y := iter_mono (fun _ hz => fgh_two_infl hz) (by omega) (Nat.zero_le y)
  let t2 : Term true := liftTerm (.add (writeM Y') (writeM Y'))
  have ht2_val : termValue collapse t2 = M Y' * 2 := by
    rw [termValue_lift]; simp only [denote, denote_writeM, M, ord_mul_two]
  have ht2_lt : termValue collapse t2 < M Y := by
    rw [ht2_val, ord_mul_two]
    exact eps_principal (M_eps Y) (M_strictMono hlt) (M_strictMono hlt)
  have ht2_cost : cost t2 ≤ fgh 3 y := by
    rw [cost_liftTerm]
    have hcM' := cost_writeM Y'
    have hsq' : (nameSize Y') ^ 2 ≤ (stepBudget K h) ^ 2 := Nat.pow_le_pow_left hY' 2
    simp only [cost]; nlinarith
  obtain ⟨x', hx', hgo3⟩ := hit_relative (M_lt_top Y) ht2_lt ht2_cost
  rw [ht2_val] at hgo3
  exact ⟨x', (hgo1.trans hgo2).trans hgo3, by omega, by omega⟩

/-! ## Inductive simulation of a bad tail -/

private theorem trivial_residualRules : ResidualRules (fun _ _ => True) :=
  ⟨fun _ _ => trivial, fun _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩

private theorem simulate_tail {q : ℕ} :
    ∀ (us : List (T (Fin (q + 1)))) (N : Nm) (e : U → U) (K F i x : ℕ),
      nameSize N ≤ K →
      (∀ t : T (Fin (q + 1)), (e (enc t)).size ≤ F * t.size) →
      (∀ j (hj : j < us.length), us[j].size ≤ i + j + 3) →
      (∀ u ∈ us, mem N (e (enc u))) →
      BadR (le N) (us.map (e ∘ enc)) →
      32 * K ^ 2 + F + i + 60 ≤ x →
      ∃ N' x', Hits buchholzSteps (M N * 2) x (M N' * 2) x' ∧ x + us.length ≤ x'
  | [], N, _, _, _, _, x, _, _, _, _, _, _ => ⟨N, x, Hits.refl .., by simp⟩
  | u :: rest, N, e, K, F, i, x, hK, hF, hsize, hmem, hbad, hinv => by
    have hu_size : u.size ≤ i + 3 := by
      have := hsize 0 (by simp)
      simpa using this
    have hz_size : (e (enc u)).size ≤ F * (i + 3) :=
      (hF u).trans (Nat.mul_le_mul_left F hu_size)
    let h := F * (i + 3)
    obtain ⟨N₁, e₁, ⟨hg, -⟩, he₁, hN₁⟩ := quantitative_step_with (fun _ _ => True)
      trivial_residualRules K h N (e (enc u)) hK hz_size (hmem u (by simp))
    have hh_le : h ≤ (x + 1) ^ 2 := by
      have h1 : F ≤ x + 1 := by omega
      have h2 : i + 3 ≤ x + 1 := by omega
      simpa only [sq] using Nat.mul_le_mul h1 h2
    obtain ⟨x₁, hgo1, hx1, hinv1⟩ := hardy_step hg.lt hK hN₁ hh_le hinv
    have hF1 : ∀ t : T (Fin (q + 1)), ((e₁ ∘ e) (enc t)).size ≤ (8 * F) * t.size := fun t => by
      have h1 := he₁ (e (enc t))
      have h2 := hF t
      dsimp only [Function.comp_apply]
      nlinarith
    have hsize1 : ∀ j (hj : j < rest.length), rest[j].size ≤ (i + 1) + j + 3 := fun j hj => by
      have := hsize (j + 1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    have hnot_u : ∀ j (hj : j < rest.length), ¬ le N (e (enc u)) (e (enc rest[j])) := fun j hj => by
      have := hbad 0 (j + 1) (Nat.succ_pos j) (by simpa using hj)
      simpa using this
    have hmem1 : ∀ v ∈ rest, mem N₁ ((e₁ ∘ e) (enc v)) := fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact hg.mem _ (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hj))) (hnot_u j hj)
    have hbad1 : BadR (le N₁) (rest.map ((e₁ ∘ e) ∘ enc)) := fun a b hab hb => by
      have hb' : b < rest.length := by simpa using hb
      have ha' : a < rest.length := hab.trans hb'
      simp only [List.getElem_map, Function.comp_apply]
      intro hle
      have h0 := hg.refl _ _
        (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem ha'))) (hnot_u a ha')
        (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hb'))) (hnot_u b hb') hle
      have := hbad (a + 1) (b + 1) (Nat.add_lt_add_right hab 1) (by simpa using hb')
      simp only [List.getElem_map, List.getElem_cons_succ, Function.comp_apply] at this
      exact this h0
    obtain ⟨N', x', hgo2, hx'⟩ := simulate_tail rest N₁ (e₁ ∘ e) (stepBudget K h) (8 * F) (i + 1) x₁
      hN₁ hF1 hsize1 hmem1 hbad1 hinv1
    exact ⟨N', x', hgo1.trans hgo2, by simp only [List.length_cons]; omega⟩

/-! ## Marker levels `b_q = ϑ(Ω^ω · q + Ω)` and the first-tree step `t₀` -/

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
  have et : ω ^ levelAt q = levelAt q := collapse_level_eps q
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

private theorem collapse_big_add_lt_markerB {q : ℕ} (hq : 1 ≤ q) {α : Ordinal.{0}}
    (hα : α < markerB q) : collapse (big + α) < markerB q := by
  have ep := (marker_bounds q).1
  have hb := (collapse_isLeast (markerP_le q)).1.1
  have hba : big + α < markerP q := by
    have h1 : big + α < weight := by
      have hba' : big + α = big + pack [α] := by simp [pack]
      rw [hba']; exact big_add_pack_lt_weight (by simpa using hα.trans hb)
    have h2 : weight ≤ weight * (q : ℕ) :=
      le_mul_left _ (by exact_mod_cast (by omega : 0 < q))
    exact (h1.trans_le h2).trans (lt_add_of_pos_right _ (Omega_pos goodOmega_omegaOne))
  exact (collapse_lt_iff hba (markerP_le q)).2
    (dd_affordable (hba.le.trans (markerP_le q)) ep hb.le (.add .omega (.base hα)))

private theorem collapse_weight_add_lt_markerB {q : ℕ} {α : Ordinal.{0}}
    (hα : α < markerB q) : collapse (weight * (q : ℕ) + α) < markerB q := by
  have ep := (marker_bounds q).1
  have hb := (collapse_isLeast (markerP_le q)).1.1
  have hlt : weight * (q : ℕ) + α < markerP q := (add_lt_add_iff_left _).2 (hα.trans hb)
  exact (collapse_lt_iff hlt (markerP_le q)).2
    (dd_affordable (hlt.le.trans (markerP_le q)) ep hb.le (.add (DD.W_mul goodOmega_omegaOne q) (.base hα)))

private theorem oT_zero_lt_markerB {q : ℕ} (hq : 1 ≤ q) {as : List Ordinal.{0}}
    (h : ∀ a ∈ as, a < markerB q) : oT 0 as < markerB q := by
  have ep := (marker_bounds q).1
  have hb := (collapse_isLeast (markerP_le q)).1.1
  rw [oT]; simp only [Nat.cast_zero, mul_zero, add_zero]
  have hbig : ∀ a ∈ as.reverse, a < big := fun a ha => (h a (List.mem_reverse.1 ha)).trans hb
  have hlt : big + pack as.reverse < markerP q := by
    have h1 := big_add_pack_lt_weight hbig
    have h2 : weight ≤ weight * (q : ℕ) :=
      le_mul_left _ (by exact_mod_cast (by omega : 0 < q))
    exact (h1.trans_le h2).trans (lt_add_of_pos_right _ (Omega_pos goodOmega_omegaOne))
  exact (collapse_lt_iff hlt (markerP_le q)).2
    (dd_affordable (hlt.le.trans (markerP_le q)) ep hb.le
      (.add .omega (pack_dd fun a ha => h a (List.mem_reverse.1 ha))))

/-- Explicit first residual step at `t₀` (`t₀.size ≤ 2`), landing strictly below `markerB q`. -/
private theorem first_step_below_marker {q : ℕ} (hq : 1 ≤ q) (t₀ : T (Fin (q + 1)))
    (ht₀ : t₀.size ≤ 2) :
    ∃ N₀ e₀, Good (.tree (Finset.range (q + 1)) []) (enc t₀) N₀ e₀ ∧
      SmallImage e₀ ∧ nameSize N₀ ≤ 2 * q + 7 ∧ M N₀ * 2 < markerB q := by
  have ep := (marker_bounds q).1
  have h0_lt : (0 : Ordinal.{0}) < markerB q := eps_pos ep
  obtain ⟨a, cs⟩ := t₀
  have ha : a.val ∈ Finset.range (q + 1) := Finset.mem_range.2 a.isLt
  have hcard_a : ((Finset.range (q + 1)).erase a.val).card = q := by
    rw [Finset.card_erase_of_mem ha, Finset.card_range]; omega
  cases cs with
  | nil =>
    let N₀ : Nm := .tree ((Finset.range (q + 1)).erase a.val) (YsV [] [] (fun _ => default))
    let e₀ : U → U := eVar [] a.val [] (fun _ => id)
    have hYs : YsV [] [] (fun _ => default) = [] := rfl
    have hg : Good (.tree (Finset.range (q + 1)) []) (enc (T.node a [])) N₀ e₀ := by
      rw [enc_node, List.map_nil]
      exact good_var ha (fun _ hi => by simp at hi)
    have he₀ : SmallImage e₀ := small_eVar _ _ _ _ (fun _ => small_id)
    have hsz : nameSize N₀ ≤ 2 * q + 7 := by
      simp only [N₀, hYs, nameSize, namesSize, hcard_a]; omega
    have ho : o N₀ < markerB q := by
      simp only [N₀, hYs, o, oT, hcard_a, oL, List.reverse_nil, pack, add_zero]
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [big_add_weight_mul_succ r]
      simpa only [add_zero] using collapse_weight_add_lt_markerB (q := r + 1) h0_lt
    have hM2 : M N₀ * 2 < markerB q := by
      rw [ord_mul_two]
      exact eps_principal ep (collapse_big_add_lt_markerB hq ho) (collapse_big_add_lt_markerB hq ho)
    exact ⟨N₀, e₀, hg, he₀, hsz, hM2⟩
  | cons c cs' =>
    have hcs' : cs' = [] := by
      cases cs' with
      | nil => rfl
      | cons d _ =>
        have hc := T.size_pos c
        have hd := T.size_pos d
        simp [T.size, T.sizeL] at ht₀; omega
    subst hcs'
    obtain ⟨b, bs⟩ := c
    have hbs : bs = [] := T.eq_nil_of_size_le_one (a := b) (by
      simp only [T.size, T.sizeL, Nat.add_zero] at ht₀ ⊢; omega)
    subst hbs
    have hb : b.val ∈ Finset.range (q + 1) := Finset.mem_range.2 b.isLt
    have hcard_b : ((Finset.range (q + 1)).erase b.val).card = q := by
      rw [Finset.card_erase_of_mem hb, Finset.card_range]; omega
    let Z₀ : Nm := .tree ((Finset.range (q + 1)).erase b.val) (YsV [] [] (fun _ => default))
    let eZ₀ : U → U := eVar [] b.val [] (fun _ => id)
    have hgZ : Good (.tree (Finset.range (q + 1)) []) (enc (T.node b [])) Z₀ eZ₀ := by
      rw [enc_node, List.map_nil]
      exact good_var hb (fun _ hi => by simp at hi)
    have heZ₀ : SmallImage eZ₀ := small_eVar _ _ _ _ (fun _ => small_id)
    let zs : List U := [enc (T.node b [])]
    let N₀ : Nm := .tree ((Finset.range (q + 1)).erase a.val) (YsV [] zs (fun _ => Z₀))
    let e₀ : U → U := eVar [] a.val zs (fun _ => eZ₀)
    have hg : Good (.tree (Finset.range (q + 1)) []) (enc (T.node a [T.node b []])) N₀ e₀ := by
      rw [enc_node, List.map_singleton]
      refine good_var ha fun i hi => ?_
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa [zs] using hgZ
    have he₀ : SmallImage e₀ := small_eVar _ _ _ _ (fun _ => heZ₀)
    have hYs_eq : YsV [] zs (fun _ => Z₀) =
        [Nm.sumL [default, Nm.prodL [wordN Z₀]]] := by
      simp [YsV, zs, Lp]
    have hsz : nameSize N₀ ≤ 2 * q + 7 := by
      have hszZ : nameSize Z₀ = q + 1 := by
        have hYs0 : YsV [] [] (fun _ => default) = [] := rfl
        simp [Z₀, hYs0, nameSize, namesSize, hcard_b]
      have hdef : nameSize (default : Nm) = 1 := rfl
      simp only [N₀, hYs_eq, wordN, nameSize, namesSize, hcard_a, hszZ, hdef,
        Finset.card_empty, Nat.add_zero]
      omega
    have hoZ : o Z₀ < markerB q := by
      have hYs0 : YsV [] [] (fun _ => default) = [] := rfl
      simp only [Z₀, hYs0, o, oT, hcard_b, oL, List.reverse_nil, pack, add_zero]
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [big_add_weight_mul_succ r]
      simpa only [add_zero] using collapse_weight_add_lt_markerB (q := r + 1) h0_lt
    have hoProd0 : o (.prodL []) < markerB q := by
      rw [o, oL, naddL]; exact collapse_big_add_lt_markerB hq h0_lt
    have hoWord : o (wordN Z₀) < markerB q := by
      rw [o_wordN]
      refine oT_zero_lt_markerB hq fun x hx => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hoProd0
      · exact hoZ
    have hoLp : o (.prodL [wordN Z₀]) < markerB q := by
      rw [o, oL, oL, naddL, naddL, nadd_zero]
      exact collapse_big_add_lt_markerB hq hoWord
    have hoEntry : o (.sumL [default, .prodL [wordN Z₀]]) < markerB q := by
      have hdef : o (default : Nm) = 0 := rfl
      rw [o, oL, oL, oL, hdef, naddL, naddL, naddL, nadd_zero, zero_nadd]
      exact hoLp
    have ho : o N₀ < markerB q := by
      simp only [N₀, hYs_eq, o, oT, hcard_a, oL, List.reverse_singleton, pack,
        List.length_nil, pow_zero, one_mul, add_zero]
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [big_add_weight_mul_succ r]
      exact collapse_weight_add_lt_markerB hoEntry
    have hM2 : M N₀ * 2 < markerB q := by
      rw [ord_mul_two]
      exact eps_principal ep (collapse_big_add_lt_markerB hq ho) (collapse_big_add_lt_markerB hq ho)
    exact ⟨N₀, e₀, hg, he₀, hsz, hM2⟩

/-! ## Marker growth and main upper bound `TREE(n) < H_Λ(n - 1)` -/

private theorem marker_growth {q m : ℕ} (hm : 3 ≤ m) :
    2 * (m + 1) ≤ hardy buchholzSteps (markerB q) m := by
  let t : Term true := .theta (.theta .zero)
  have eq : termValue collapse t = ω := by
    simpa only [t, termValue, collapse_zero, Nat.cast_one, opow_one] using collapse_nat 1
  have ep := (marker_bounds q).1
  obtain ⟨y, hy, go⟩ := hit_relative (t := t) (x := m) (markerB_lt_limit q)
    (by rw [eq]; simpa only [opow_one] using eps_opow_lt ep (eps_one_lt ep)) hm
  have eval := congrFun (finite_power_eval 1) y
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
  have eval := congrFun (finite_power_eval 2) y
  norm_num only [Nat.cast_ofNat, fgh_two] at eval
  rw [eq] at go
  rw [go.same_output, eval]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hy.le) hy.le

private theorem init_budget_le_pow : ∀ m : ℕ, 9 ≤ m → 33 * m ≤ 2 ^ (m + 1)
  | 0, h => by omega
  | m + 1, h => by
    by_cases hm : m = 8
    · subst hm; decide
    · have ih := init_budget_le_pow m (by omega)
      rw [pow_succ']
      omega

/-- Unified direct-`ϑ` upper bound: every bad `TREE(n)` sequence (`n ≥ 3`) has
length strictly below `H_Λ(n - 1)`. -/
theorem bad_length_lt_hardy_pred {n : ℕ} (hn : 3 ≤ n) (xs : List (T (Fin n))) (h : Bad xs) :
    xs.length < hardy buchholzSteps limitOrdinal (n - 1) := by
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
  change xs.length < hardy buchholzSteps (levelAt q) x
  rw [(first.trans second).same_output]
  have under := lt.trans (hl.trans top)
  have form := buchholz_succ_power (markerB q) (by rw [ep]; exact under) y
  rw [ep] at form
  rw [hardy_limit _ (isSuccLimit_mul_right (eps_pos ep) isSuccLimit_omega0), form]
  have blocks := copies_eval (e := markerB q) (by rw [ep]; exact under) y y
  rw [ep] at blocks
  rw [blocks]
  let H := hardy buchholzSteps (markerB q)
  change xs.length < H^[y] y
  have hy4 : 4 ≤ y := by dsimp [x, q] at hu; omega
  have hyn : q + 3 ≤ y := by dsimp [x, q] at hu; omega
  have H_infl : ∀ z, 3 ≤ z → z + 1 ≤ H z := fun z hz => by
    have := marker_growth (q := q) hz; dsimp only [H]; omega
  have m1_ge : 2 * (y + 1) ≤ H y := marker_growth (by omega)
  have m1_lb : 2 * q + 8 ≤ H y := by omega
  have m2_ge : 2 ^ H y * H y ≤ H (H y) := marker_power (by omega)
  let m2 := H (H y)
  have h3_le : H m2 ≤ H^[y] y := by
    change H^[3] y ≤ H^[y] y
    exact iter_mono H_infl (by omega) (by omega)
  have hm2_budget : 32 * (2 * q + 7) ^ 2 + 16 + 0 + 60 ≤ m2 := by
    set m := 2 * q + 7
    have hm9 : 9 ≤ m := by omega
    have hpow1 := init_budget_le_pow m hm9
    have hmul : 33 * m * (m + 1) ≤ 2 ^ (m + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) hpow1
    have hmono : 2 ^ (m + 1) * (m + 1) ≤ 2 ^ H y * H y :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)
    have h33 : 32 * m ^ 2 + 76 ≤ 33 * m * (m + 1) := by nlinarith
    exact (by omega : 32 * m ^ 2 + 16 + 0 + 60 ≤ 32 * m ^ 2 + 76).trans
      (h33.trans (hmul.trans (hmono.trans m2_ge)))
  have hm2_ge_10 : 10 ≤ m2 := by omega
  cases hlen : xs.length with
  | zero =>
    have hpos := H_infl m2 (by omega)
    omega
  | succ m =>
    obtain ⟨ys, hys, hys_len⟩ := (treege_succ_iff (q + 1) m).1 ⟨xs, h, hlen⟩
    cases ys with
    | nil =>
      simp only [List.length_nil] at hys_len
      have hpos := H_infl m2 (by omega)
      omega
    | cons t₀ tail =>
      have ht₀ : t₀.size ≤ 2 := by
        have := hys.size_le 0 (by simp)
        simpa using this
      obtain ⟨N₀, e₀, hg₀, he₀, hK₀, hM₀⟩ := first_step_below_marker hq t₀ ht₀
      let t_init : Term true := liftTerm (.add (writeM N₀) (writeM N₀))
      have ht_val : termValue collapse t_init = M N₀ * 2 := by
        rw [termValue_lift]; simp only [denote, denote_writeM, M, ord_mul_two]
      have ht_cost : cost t_init ≤ m2 := by
        rw [cost_liftTerm]
        have hcM₀ := cost_writeM N₀
        have hsq₀ : (nameSize N₀) ^ 2 ≤ (2 * q + 7) ^ 2 := Nat.pow_le_pow_left hK₀ 2
        simp only [cost]; nlinarith
      obtain ⟨x₀, hx₀, hgo₀⟩ := hit_relative (markerB_lt_limit q) (ht_val ▸ hM₀) ht_cost
      rw [ht_val] at hgo₀
      have hbad_all : BadR (le (.tree (Finset.range (q + 1)) [])) ((t₀ :: tail).map enc) :=
        badR_enc hys.no_emb
      have hnot₀ : ∀ j (hj : j < tail.length),
          ¬ le (.tree (Finset.range (q + 1)) []) (enc t₀) (enc tail[j]) := fun j hj => by
        have := hbad_all 0 (j + 1) (Nat.succ_pos j) (by simpa using hj)
        simpa using this
      have hF₀ : ∀ t : T (Fin (q + 1)), (e₀ (enc t)).size ≤ 16 * t.size := fun t => by
        have h1 := he₀ (enc t)
        have h2 := size_enc t
        omega
      have hsize₀ : ∀ j (hj : j < tail.length), tail[j].size ≤ 0 + j + 3 := fun j hj => by
        have := hys.size_le (j + 1) (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have hmem₀ : ∀ u ∈ tail, mem N₀ (e₀ (enc u)) := fun u hu => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
        exact hg₀.mem _ (mem_enc _) (hnot₀ j hj)
      have hbad₀ : BadR (le N₀) (tail.map (e₀ ∘ enc)) := fun a b hab hb => by
        have hb' : b < tail.length := by simpa using hb
        have ha' : a < tail.length := hab.trans hb'
        simp only [List.getElem_map, Function.comp_apply]
        intro hle
        have h0 := hg₀.refl _ _ (mem_enc _) (hnot₀ a ha') (mem_enc _) (hnot₀ b hb') hle
        have := hbad_all (a + 1) (b + 1) (Nat.add_lt_add_right hab 1) (by simpa using hb')
        simp only [List.getElem_map, List.getElem_cons_succ] at this
        exact this h0
      obtain ⟨N', x', hgo_tail, hx'⟩ := simulate_tail tail N₀ e₀ (2 * q + 7) 16 0 x₀
        hK₀ hF₀ hsize₀ hmem₀ hbad₀ (by omega)
      have hfinal : x' ≤ H m2 := by
        have heq := (hgo₀.trans hgo_tail).same_output
        change H m2 = hardy buchholzSteps (M N' * 2) x' at heq
        rw [heq]
        exact le_hardy _ _ _
      simp only [List.length_cons] at hys_len
      omega

/-- Every finite label count `k` admits a unique Friedman maximum `TREE(k)`. -/
theorem existsUnique_isTREE (k : ℕ) : ∃! m, IsTREE k m := by
  have uniq : ∀ m₁ m₂, IsTREE k m₁ → IsTREE k m₂ → m₁ = m₂ := fun m₁ m₂ h₁ h₂ => by
    obtain ⟨s₁, hs₁, hl₁⟩ := h₁.1
    obtain ⟨s₂, hs₂, hl₂⟩ := h₂.1
    have := h₁.2 s₂ hs₂
    have := h₂.2 s₁ hs₁
    omega
  match k with
  | 0 =>
    refine ⟨0, ⟨⟨[], ⟨by simp, by simp⟩, rfl⟩, fun xs _ => ?_⟩, fun m hm => (uniq 0 m ?_ hm).symm⟩
    · cases xs with
      | nil => simp
      | cons t _ => cases t with | node a _ => exact a.elim0
    · exact ⟨⟨[], ⟨by simp, by simp⟩, rfl⟩, fun xs _ => by
        cases xs with
        | nil => simp
        | cons t _ => cases t with | node a _ => exact a.elim0⟩
  | 1 => exact ⟨1, TREE_one, fun m hm => (uniq 1 m TREE_one hm).symm⟩
  | 2 => exact ⟨3, TREE_two, fun m hm => (uniq 3 m TREE_two hm).symm⟩
  | r + 3 =>
    have hbdd : ∀ xs : List (T (Fin (r + 3))), Bad xs →
        xs.length ≤ hardy buchholzSteps limitOrdinal (r + 2) := fun xs h =>
      (bad_length_lt_hardy_pred (by omega) xs h).le
    have hex : ∃ m, IsTREE (r + 3) m := by
      let S := {m : ℕ | TREEge (r + 3) m}
      have hne : S.Nonempty := ⟨0, [], ⟨by simp, by simp⟩, rfl⟩
      have hup : BddAbove S := ⟨hardy buchholzSteps limitOrdinal (r + 2), by
        rintro m ⟨xs, hxs, rfl⟩; exact hbdd xs hxs⟩
      refine ⟨sSup S, Nat.sSup_mem hne hup, fun xs hxs => ?_⟩
      exact le_csSup hup ⟨xs, hxs, rfl⟩
    obtain ⟨m, hm⟩ := hex
    exact ⟨m, hm, fun m' hm' => (uniq m m' hm hm').symm⟩

end
end TreeLean.C
