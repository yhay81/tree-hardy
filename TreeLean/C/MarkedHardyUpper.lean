import TreeLean.C.FiniteLabelComparison
import TreeLean.C.CapWindow
import TreeLean.Spec.FinVeblenFS
import TreeLean.Proof.VTValue
import TreeLean.Proof.TREEM5
import TreeLean.Proof.Code2
import TreeLean.C.WeakTreeComparison
import TreeLean.Proof.Copies
import TreeLean.Proof.Code1Tree
import TreeLean.Check.Small
import TreeLean.C.CanonicalShiftSmall
import TreeLean.C.NatResidual
import TreeLean.Spec.Defs
import TreeLean.Proof.OrdinaryLimit
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.ChainOfFn
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Logic.Equiv.Fintype
import TreeLean.Proof.PublishedHardyTREE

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

end
end TreeLean.C.OneLabel.Marked
