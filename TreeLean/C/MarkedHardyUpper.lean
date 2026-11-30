import TreeLean.C.MarkedHardy

/-! Checkpoints for size-controlled residuals in the concrete Buchholz run. -/

namespace TreeLean.C.OneLabel.Marked
open Ordinal Order Theta FDW FDW.Codes OrdinaryDiagonal Filter
noncomputable section

private theorem phi_of_power {t : VT} (ht : Normal t) {e : Ordinal.{0}} (he : raw t=ω^e) :
    t.isPhi=true := by
  cases t with
  | phi => rfl
  | zero => rw [raw] at he; exact False.elim ((opow_pos e omega0_pos).ne' he.symm)
  | add p r =>
    have hh := ht
    rw [Normal] at hh
    have hp : raw p < raw (.add p r) := by rw [raw]; exact lt_add_of_pos_right _ (positive hh.2.2.1 hh.2.2.2.1).1
    exact False.elim ((leading ht (by simp) (by simpa only [VT.lead] using hp.trans_eq he)).ne he)

private theorem add_bracket {e r : Ordinal.{0}} (hp : ω^e < limitOrdinal) (hr : r < limitOrdinal)
    (room : r < ω^(e+1)) (lim : IsSuccLimit r) (x : ℕ) :
    buchholzSteps.bracket (ω^e+r) x = ω^e+buchholzSteps.bracket r x := by
  obtain ⟨p,hn,hv⟩ := exists_normal_name hp
  obtain ⟨t,ht,he⟩ := exists_normal_name hr
  have nz : t ≠ .zero := fun h => lim.ne_bot (by rw [← he,h,raw]; rfl)
  have hh : raw t.lead ≤ r := by
    rw [← he]
    cases t with
    | add => simp only [VT.lead,raw]; exact le_self_add
    | _ => exact le_rfl
  have ph : t.lead.isPhi=true := by
    cases t with
    | zero => contradiction
    | phi => rfl
    | add => rw [Normal] at ht; exact ht.1
  have principal : ∃ z : Ordinal.{0}, raw t.lead = ω^z := by
    cases eq : t.lead with
    | phi q A g => exact (raw_candidate q A g).2.1
    | _ => rw [eq] at ph; cases ph
  obtain ⟨z,ez⟩ := principal
  have le : z ≤ e := lt_succ_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 (ez ▸ hh.trans_lt room))
  have hn' : Normal (.add p t) := by
    rw [Normal]; exact ⟨phi_of_power hn hv,hn,ht,nz,by rw [hv,ez]; exact (isNormal_opow one_lt_omega0).monotone le⟩
  simpa only [hv,he] using buchholz_sum p t hn' (he ▸ lim) x

private theorem hits_power_prefix {e a b : Ordinal.{0}} {n m : ℕ} (hp : ω^e < limitOrdinal)
    (h : Hits buchholzSteps a n b m) (ha : a < limitOrdinal) (small : a < ω^(e+1)) :
    Hits buchholzSteps (ω^e+a) n (ω^e+b) m := by
  induction h with
  | refl => exact .refl ..
  | @succ v u i j hh ih =>
    rw [← add_assoc]
    exact .succ (ih ((lt_add_one _).trans ha) ((lt_add_one _).trans small))
  | @limit v u i j hl hh ih =>
    apply Hits.limit (isSuccLimit_add _ hl)
    rw [add_bracket hp ha small hl]
    exact ih ((buchholzSteps.lt v hl i).trans ha) ((buchholzSteps.lt v hl i).trans small)

/-- Any run below one unit of a left ordinal multiple can be played in
its final Cantor summand. Neither its time nor its output is rescaled. -/
theorem hits_multiple_prefix {e a b : Ordinal.{0}} {n m : ℕ} (he : ω^e < limitOrdinal)
    (h : Hits buchholzSteps a n b m) (small : a ≤ ω^e) (t : VT) (ht : Normal t)
    (cap : (ω^e)*raw t < limitOrdinal) :
    Hits buchholzSteps ((ω^e)*raw t+a) n ((ω^e)*raw t+b) m := by
  have below : a < limitOrdinal := small.trans_lt he
  induction t using VT.ind with
  | hz => simpa only [raw,mul_zero,zero_add] using h
  | hp q A g _ _ =>
    obtain ⟨v,hv⟩ := (raw_candidate q A g).2.1
    rw [hv,← opow_add] at cap ⊢
    exact hits_power_prefix cap h below (small.trans_lt ((isNormal_opow one_lt_omega0).strictMono
      (lt_of_le_of_lt le_self_add (lt_add_one _))))
  | ha p r _ ihr =>
    rw [Normal] at ht
    have pw : ∃ z : Ordinal.{0}, raw p = ω^z := by
      cases p with
      | phi => exact (raw_candidate ..).2.1
      | _ => cases ht.1
    obtain ⟨z,hz⟩ := pw
    rw [raw,mul_add,hz,← opow_add] at cap ⊢
    have hq := ihr ht.2.2.1 (le_add_self.trans_lt cap)
    have hr : raw r < ω^(z+1) := leading ht.2.2.1 ht.2.2.2.1
      ((ht.2.2.2.2.trans_eq hz).trans_lt ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)))
    have hlt := (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 hr
    rw [← opow_add,← add_assoc] at hlt
    have ha' : a < ω^(e+z+1) := small.trans_lt ((isNormal_opow one_lt_omega0).strictMono
      (lt_of_le_of_lt le_self_add (lt_add_one _)))
    rw [add_assoc,add_assoc]
    exact hits_power_prefix (le_self_add.trans_lt cap) hq
      (eps_principal top_epsilon (le_add_self.trans_lt cap) below)
      (isPrincipal_add_omega0_opow _ hlt ha')

private theorem finishes (a : Ordinal.{0}) (n : ℕ) : Hits buchholzSteps a n 0 (hardy buchholzSteps a n) := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simpa using Hits.refl (s := buchholzSteps) 0 n
  | add_one a ih => rw [hardy_succ]; exact .succ (ih _)
  | limit a hl ih => rw [hardy_limit _ hl]; exact .limit hl (ih _ (buchholzSteps.lt _ hl _) _)

/-- Finish a smaller Hardy calculation while preserving a left multiple as a prefix. -/
theorem hits_block {e a v : Ordinal.{0}} (he : ω^e < limitOrdinal)
    (hv : v < limitOrdinal) (cap : ω^e*v < limitOrdinal) (h : a ≤ ω^e) (n : ℕ) :
    Hits buchholzSteps (ω^e*v+a) n (ω^e*v) (hardy buchholzSteps a n) := by
  obtain ⟨t,ht,rfl⟩ := exists_normal_name hv
  simpa only [add_zero] using hits_multiple_prefix he (finishes a n) h t ht cap

private theorem hit_small {a b : Ordinal.{0}} {n : ℕ} (ha : a ≤ limitOrdinal)
    (hb : b ≤ a) (cost : writtenNorm collapse b ≤ n) :
    ∃ m ≥ n, Hits buchholzSteps a n b m := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => obtain rfl := le_zero_iff.1 hb; exact ⟨_,le_rfl,.refl ..⟩
  | add_one a ih =>
    rcases hb.lt_or_eq with lt | rfl
    · obtain ⟨m,hm,h⟩ := ih ((lt_add_one _).le.trans ha) (lt_succ_iff.1 lt)
        (cost.trans (show (n : WithTop ℕ) ≤ ↑(n+1) by exact_mod_cast Nat.le_succ _))
      exact ⟨m,(Nat.le_succ _).trans hm,.succ h⟩
    · exact ⟨_,le_rfl,.refl ..⟩
  | limit a hl ih =>
    rcases hb.lt_or_eq with lt | rfl
    · have step := buchholzSteps.lt a hl n
      obtain ⟨m,hm,h⟩ := ih _ step (step.le.trans ha) (buchholz_norm_regular _ ha hl _ lt _ cost) cost
      exact ⟨_,hm,.limit hl h⟩
    · exact ⟨_,le_rfl,.refl ..⟩

private theorem omega_lt_top : ω < limitOrdinal := by
  simpa only [opow_one] using eps_opow_lt top_epsilon (eps_one_lt top_epsilon)

private theorem finite_power_lt_top (d : ℕ) : ω^(d : Ordinal.{0}) < limitOrdinal :=
  eps_opow_lt top_epsilon ((natCast_lt_omega0 _).trans omega_lt_top)

theorem copies_eval {e : Ordinal.{0}} (hp : ω^e*ω < limitOrdinal) (k x : ℕ) :
    hardy buchholzSteps (ω^e*k) x = (hardy buchholzSteps (ω^e))^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hl : ω^e*k < ω^e*ω := (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 k)
    have pp : ω^e < ω^e*ω := by simpa only [mul_one] using
      (mul_lt_mul_iff_right₀ (opow_pos e omega0_pos)).2 one_lt_omega0
    rw [Nat.cast_succ,mul_add,mul_one,(hits_block (pp.trans hp)
      ((natCast_lt_omega0 k).trans omega_lt_top) (hl.trans hp) le_rfl x).same_output,ih,
      Function.iterate_succ_apply]

theorem finite_power_eval (k : ℕ) : hardy buchholzSteps (ω^(k : Ordinal.{0})) = fgh k := by
  induction k with
  | zero =>
    funext n
    simp only [Nat.cast_zero,opow_zero,fgh_zero]
    simpa only [zero_add,hardy_zero] using hardy_succ buchholzSteps 0 n
  | succ k ih =>
    have hp := finite_power_lt_top (k+1)
    rw [Nat.cast_succ,opow_add_one] at hp ⊢
    funext n
    rw [hardy_limit _ (isSuccLimit_mul_right (opow_pos _ omega0_pos) isSuccLimit_omega0),
      buchholz_succ_power _ hp,copies_eval hp,ih]
    exact (fgh_nat_succ k n).symm

/-- Every larger fixed level eventually pays any fixed primitive recursive
budget. The proof uses the written norm of one finite power, not monotonicity
in the ordinal index at a common input. -/
theorem pay_primitive {g : ℕ → ℕ} (hg : Primrec g) (mg : Monotone g)
    {a : Ordinal.{0}} (lo : ω^ω ≤ a) (hi : a ≤ limitOrdinal) :
    ∀ᶠ n in atTop, g n ≤ hardy buchholzSteps a n := by
  obtain ⟨k,hk⟩ := finite_dominates_primrec hg
  let t := PublishedHardy.Term.theta (PublishedHardy.numeral k)
  have val : termValue collapse t = ω^(k : Ordinal.{0}) := by
    rw [show termValue collapse t=collapse (termValue collapse (PublishedHardy.numeral k)) by rfl,
      termValue_local (fun _ _ => rfl) _ (local_numeral _),denote_numeral,collapse_nat]
  filter_upwards [eventually_ge_atTop (PublishedHardy.cost t),eventually_ge_atTop 2] with n hn h2
  have small := ((isNormal_opow one_lt_omega0).strictMono (natCast_lt_omega0 k)).le.trans lo
  obtain ⟨m,hm,hit⟩ := hit_small hi small (writtenNorm_le_iff.2 ⟨t,val,hn⟩)
  rw [hit.same_output,finite_power_eval]
  exact (mg hm).trans (hk m (h2.trans hm))

def reserve : Ordinal.{0} := ω^ω
def stride : Ordinal.{0} := ω^(ω+1)
def checkpoint (b : Ordinal.{0}) := stride*b+reserve

private theorem reserve_lt_stride : reserve < stride :=
  (isNormal_opow one_lt_omega0).strictMono (lt_add_one _)

private theorem stride_lt_top : stride < limitOrdinal :=
  eps_opow_lt top_epsilon (add_one_lt_of_limit (eps_limit top_epsilon) omega_lt_top)

private theorem stride_block : stride*block=block := by
  have hw : ω ≤ levelBase 1 0 := omega_le_of_eps (levelBase_eps 0 0)
  have ha : ω ≤ forestExponent := hw.trans (le_mul_left _ omega0_pos)
  have hb : ω+1 < ω^forestType := by
    have h : ω+1 < ω^ω := add_one_lt_of_limit
      (isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0) (by
        simpa only [opow_one] using (isNormal_opow one_lt_omega0).strictMono one_lt_omega0)
    exact h.trans_le ((isNormal_opow one_lt_omega0).monotone (ha.trans (right_le_opow _ one_lt_omega0)))
  unfold stride block blockExponent
  rw [← opow_add,← add_assoc,(isPrincipal_add_omega0_opow _).add_eq_right hb]

private theorem checkpoint_lt {b d : Ordinal.{0}} (h : b < d) : checkpoint b < stride*d := by
  have hh : stride*b+reserve < stride*(b+1) := by
    rw [mul_add,mul_one]; exact (isNormal_add_right _).strictMono reserve_lt_stride
  exact hh.trans_le (mul_le_mul_right (add_one_le_iff.2 h) stride)

private theorem simulate (g : ℕ → ℕ) (mg : Monotone g) (T : ℕ)
    (pay : ∀ x ≥ T, g (x+2)+(x+1) ≤ hardy buchholzSteps reserve x)
    (xs : List Ordinal.{0}) (d : Ordinal.{0}) (q y : ℕ)
    (cap : stride*d < limitOrdinal) (threshold : T ≤ q) (time : q ≤ y)
    (budget : g (q+1) ≤ y) (below : ∀ b ∈ xs, b < d)
    (desc : xs.Pairwise (· > ·))
    (norm : ∀ i (hi : i < xs.length), writtenNorm collapse (checkpoint xs[i]) ≤ (g (q+i+1) : ℕ)) :
    q+xs.length ≤ hardy buchholzSteps (stride*d) y := by
  induction xs generalizing d q y with
  | nil => simpa using time.trans (le_hardy buchholzSteps (stride*d) y)
  | cons b xs ih =>
    have first := below b (by simp)
    have bob := checkpoint_lt first
    have cheap := norm 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at cheap
    obtain ⟨z,hz,hit⟩ := hit_small cap.le bob.le (cheap.trans (by exact_mod_cast budget))
    have cut : stride*b < limitOrdinal := le_self_add.trans_lt (bob.trans cap)
    have btop : b < limitOrdinal := (le_mul_right _ (opow_pos _ omega0_pos : 0<stride)).trans_lt cut
    have step := hits_block stride_lt_top btop cut reserve_lt_stride.le z
    rw [hit.same_output]
    change _ ≤ hardy buchholzSteps (ω^(ω+1)*b+reserve) z
    rw [step.same_output]
    have funds := pay z (threshold.trans (time.trans hz))
    have hh := ih b (q+1) (hardy buchholzSteps reserve z) cut (by omega) (by omega)
      ((mg (show q+1+1 ≤ z+2 by omega)).trans (by omega))
      (List.pairwise_cons.1 desc).1 (List.pairwise_cons.1 desc).2
      (fun i hi => by
        have h := norm (i+1) (by simpa using hi)
        simpa only [List.getElem_cons_succ,show q+(i+1)+1=q+1+i+1 by omega] using h)
    simpa only [stride,List.length_cons,Nat.add_right_comm q 1,Nat.add_assoc] using hh

/-- Local grades after the successive pivots. Only the first bound, strict
decrease and the written norms are needed to simulate arbitrary feasible lists. -/
structure ResidualRanking where
  bound : ℕ → ℕ
  primitive : Primrec bound
  mono : Monotone bound
  ranks : ∀ q m, Feasible q m → ∃ xs : List Ordinal.{0}, xs.length=m ∧
    (∀ b ∈ xs, b < block*(q+1 : ℕ)) ∧ xs.Pairwise (· > ·) ∧
    ∀ i (hi : i < xs.length), writtenNorm collapse (checkpoint xs[i]) ≤ (bound (q+i+1) : ℕ)

theorem upper_of_residual_ranking (r : ResidualRanking) :
    ∀ᶠ q in atTop, L q ≤ H (q+3) := by
  let f := fun x => r.bound (x+2)+(x+1)
  have pf : Primrec f := Primrec.nat_add.comp
    (r.primitive.comp (Primrec.nat_add.comp .id (.const 2))) Primrec.succ
  have mf : Monotone f := fun _ _ h => Nat.add_le_add (r.mono (Nat.add_le_add_right h 2)) (Nat.succ_le_succ h)
  have blockTop : block < limitOrdinal :=
    (show block < index from by simpa only [index,block,mul_one] using
      (mul_lt_mul_iff_right₀ (opow_pos blockExponent omega0_pos)).2 one_lt_omega0).trans index_lt_endpoint
  have base : reserve ≤ block := by
    have h := congrArg (fun a : Ordinal.{0} => a) stride_block
    exact reserve_lt_stride.le.trans ((le_mul_left stride (opow_pos _ omega0_pos : 0<block)).trans_eq h)
  obtain ⟨T,ht⟩ := eventually_atTop.1 (pay_primitive pf mf (a := reserve) le_rfl (reserve_lt_stride.trans stride_lt_top).le)
  obtain ⟨B,hb⟩ := eventually_atTop.1 (pay_primitive pf mf base blockTop.le)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop B] with q hq hB
  obtain ⟨xs,hl,hs,hd,hn⟩ := r.ranks q _ (feasible_iff.2 (le_refl (L q)))
  let d := block*(q+2 : ℕ)
  have small : d < limitOrdinal := ((mul_lt_mul_iff_right₀ (opow_pos blockExponent omega0_pos)).2
    (natCast_lt_omega0 (q+2))).trans index_lt_endpoint
  have absorb : stride*d=d := by dsimp [d]; rw [← mul_assoc,stride_block]
  have hit := hits_block blockTop ((natCast_lt_omega0 (q+2)).trans omega_lt_top) small le_rfl (q+3)
  rw [H_step,show block*(q+3 : ℕ)=d+block by rw [show q+3=(q+2)+1 by omega,Nat.cast_succ,mul_add,mul_one]]
  change _ ≤ hardy buchholzSteps (ω^blockExponent*(q+2 : ℕ)+ω^blockExponent) (q+3)
  rw [hit.same_output]
  have funds := hb (q+3) (by omega)
  change r.bound (q+3+2)+(q+3+1) ≤ hardy buchholzSteps block (q+3) at funds
  have hh := simulate r.bound r.mono T ht xs d q (hardy buchholzSteps block (q+3)) (by rwa [absorb]) hq (by omega)
    ((r.mono (show q+1 ≤ q+3+2 by omega)).trans (by omega))
    (fun b hb => (hs b hb).trans_le (mul_le_mul_right (by exact_mod_cast Nat.le_succ (q+1)) block))
    hd hn
  rw [absorb,hl] at hh
  exact (Nat.le_add_left ..).trans hh

end
end TreeLean.C.OneLabel.Marked
