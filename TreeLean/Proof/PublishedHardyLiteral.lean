import TreeLean.Proof.PublishedHardyExistence
import TreeLean.Proof.PublishedHardyIncreasing

/-! Countermodel for the literal domain guard of FDW Definition 6.2 (Remark 2.11(1)).
Modifying the fundamental sequences only at the diagonal ordinals `ϑ(Ω^ω·q + Ω^(q+1))`
(whose arguments have terminal part `Ω`) preserves strict monotonicity, cofinality, and
every clause of Definition 2.6 except (H4e) at those ordinals, while realizing every
function `h : ℕ → ℕ` with `h 0 = 1` and `h n ≥ 2 * n` for `n > 0` as `H_Λ`. -/

namespace TreeLean.FDW.Literal
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes Filter Published
noncomputable section
open Classical

private def key (q : ℕ) : Ordinal.{0} := weight*q+big^(q+1)
def diagonal (q : ℕ) : Ordinal.{0} := collapse (key q)

private theorem key_room (q : ℕ) : key q < endpoint := W_mul_add_lt_omega (pow_lt_W goodOmega_omegaOne _)
private theorem key_low (q : ℕ) : weight*q < key q := lt_add_of_pos_right _ (pow_pos' goodOmega_omegaOne _)
private theorem key_high (q : ℕ) : key q < weight*(q+1 : ℕ) := W_mul_add_lt_succ (pow_lt_W goodOmega_omegaOne _)
private theorem level_room (q : ℕ) : weight*q ≤ endpoint := mul_le_mul_right (natCast_lt_omega0 q).le _

private theorem key_strict : StrictMono key := strictMono_nat_of_lt_succ fun q => (key_high q).trans (key_low _)

theorem diagonal_injective : Function.Injective diagonal := fun {q r} h =>
  key_strict.injective (collapse_injective_on (key_room q).le (key_room r).le h)

theorem level_ne (n q : ℕ) : collapse (weight*n) ≠ diagonal q := by
  intro h
  have eq := collapse_injective_on (level_room n) (key_room q).le h
  change weight*n=key q at eq
  by_cases le : n≤q
  · exact (key_low q).not_ge (eq ▸ mul_le_mul_right (by exact_mod_cast le : (n : Ordinal.{0})≤q) weight)
  · have h' : q+1≤n := by omega
    exact (key_high q).not_ge ((mul_le_mul_right (by exact_mod_cast h' : ((q+1 : ℕ) : Ordinal.{0})≤n) weight).trans eq.le)

private theorem diag_lt (q : ℕ) : diagonal q < limitOrdinal := by
  have p := buchholzSteps.lt _ (eps_limit top_epsilon) (q+1)
  rw [buchholz_top] at p
  have lim : IsSuccLimit (collapse (weight*(q+1 : ℕ))) := by
    rw [collapse_level]; exact eps_limit (levelBase_eps _ _)
  exact ((buchholz_level q (q+1)) ▸ buchholzSteps.lt _ lim (q+1)).trans p

private theorem diag_lim (q : ℕ) : IsSuccLimit (diagonal q) := (monomial_brackets q q).1

private theorem omega_lt_diag (q : ℕ) : ω < diagonal q := by
  have hp : big ≤ big^(q+1) := by
    simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (Nat.zero_lt_succ q)
  have eps := high_candidate_epsilon (hp.trans (le_add_self : big^(q+1) ≤ key q))
    (collapse_isLeast (key_room q).le).1
  simpa only [diagonal,opow_one] using eps_opow_lt eps (eps_one_lt eps)

private def cutoff (q : ℕ) : ℕ := max (q+2)
  (buchholz_cofinal (diag_lt q).le (diag_lim q) (omega_lt_diag q)).choose

private theorem cutoff_gt (q : ℕ) : q+1 < cutoff q := (Nat.lt_succ_self _).trans_le (le_max_left ..)
private theorem cutoff_infinite (q : ℕ) : ω < buchholzSteps.bracket (diagonal q) (cutoff q) :=
  (buchholz_cofinal (diag_lt q).le (diag_lim q) (omega_lt_diag q)).choose_spec.trans_le
    ((buchholz_increasing (diag_lt q).le (diag_lim q)).monotone (le_max_right ..))

variable (extra : ℕ → ℕ)

private def front (q n : ℕ) := n + if n<q+1 then 0 else extra (q+1)

private theorem front_inc (q : ℕ) : StrictMono (front extra q) := by
  intro i j h
  unfold front
  split_ifs <;> omega

def initial (q n : ℕ) : Ordinal.{0} :=
  if n<cutoff q then (front extra q n : ℕ) else buchholzSteps.bracket (diagonal q) n

private theorem initial_lt (q n : ℕ) : initial extra q n < diagonal q := by
  unfold initial
  split
  · exact (natCast_lt_omega0 _).trans (omega_lt_diag q)
  · exact buchholzSteps.lt _ (diag_lim q) n

private theorem initial_inc (q : ℕ) : StrictMono (initial extra q) := by
  intro i j lt
  by_cases small : j<cutoff q
  · simp only [initial,ite_eq_left small,ite_eq_left (lt.trans small)]
    exact_mod_cast front_inc extra q lt
  by_cases hi : i<cutoff q
  · simp only [initial,ite_eq_left hi,ite_eq_right small]
    exact (natCast_lt_omega0 _).trans ((cutoff_infinite q).trans_le
      ((buchholz_increasing (diag_lt q).le (diag_lim q)).monotone (le_of_not_gt small)))
  · simpa only [initial,ite_eq_right hi,ite_eq_right small] using buchholz_increasing (diag_lt q).le (diag_lim q) lt

private abbrev Value (a : Ordinal.{0}) := {v : Ordinal.{0} // IsSuccLimit a → v<a}

private def belowSteps (a : Ordinal.{0}) (ih : ∀ b < a, ℕ → Value b) : LimitSteps where
  bracket b n := if h : b<a then (ih b h n).1 else 0
  lt b lim n := by
    by_cases h : b<a
    · simpa [h] using (ih b h n).2 lim
    · simpa [h] using lim.bot_lt

private def evaluate (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) : Value a :=
  if e : ∃ q, a=diagonal q then ⟨initial extra e.choose n, fun _ => (initial_lt extra e.choose n).trans_eq e.choose_spec.symm⟩
  else if h : a<limitOrdinal ∧ IsSuccLimit a then
    let spec := nameAt_spec a h.1
    ⟨nameOutput s n _ spec.1, fun lim => (nameOutput_lt s n spec.1 (by rwa [spec.2])).trans_eq spec.2⟩
  else ⟨buchholzSteps.bracket a n, fun lim => buchholzSteps.lt _ lim n⟩

private def row (a : Ordinal.{0}) : ℕ → Value a :=
  evaluate extra (belowSteps a fun b _ => row b) a
termination_by a

def steps : LimitSteps where
  bracket a n := (row extra a n).1
  lt a lim n := (row extra a n).2 lim

private theorem equation (a : Ordinal.{0}) (n : ℕ) : (steps extra).bracket a n=(evaluate extra (steps extra) a n).1 := by
  change (row extra a n).1=_
  rw [row]
  unfold evaluate
  split
  · rfl
  split
  · apply nameOutput_local
    intro b hb
    rw [(nameAt_spec ..).2] at hb
    simp [belowSteps,hb,steps]
  · rfl

theorem diagonal_row (q n : ℕ) : (steps extra).bracket (diagonal q) n=initial extra q n := by
  have h : ∃ i, diagonal q=diagonal i := ⟨q,rfl⟩
  rw [equation,evaluate,dite_eq_left h]
  exact congrArg (fun i => initial extra i n) (diagonal_injective h.choose_spec).symm

theorem other_rule {t : VT} (hn : Normal t) (hl : IsSuccLimit (raw t))
    (other : ∀ q, raw t ≠ diagonal q) (n : ℕ) :
    (steps extra).bracket (raw t) n=nameOutput (steps extra) n t hn := by
  rw [equation,evaluate,dite_eq_right (not_exists.mpr other),dite_eq_left ⟨raw_below t,hl⟩]
  exact nameOutput_congr _ _ _ hn (nameAt_spec ..).2

theorem unchanged {a : Ordinal.{0}} (h : ¬ (a<limitOrdinal ∧ IsSuccLimit a)) (n : ℕ) :
    (steps extra).bracket a n=buchholzSteps.bracket a n := by
  have no : ¬ ∃ q, a=diagonal q := by
    rintro ⟨q,rfl⟩; exact h ⟨diag_lt q,diag_lim q⟩
  rw [equation,evaluate,dite_eq_right no,dite_eq_right h]

theorem increasing {a : Ordinal.{0}} (ha : a≤limitOrdinal) (hl : IsSuccLimit a) : StrictMono ((steps extra).bracket a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases ex : ∃ q, a=diagonal q
    · obtain ⟨q,rfl⟩ := ex
      simpa only [funext (diagonal_row extra q)] using initial_inc extra q
    by_cases h : a<limitOrdinal
    · obtain ⟨t,ht,rfl⟩ := exists_normal_name h
      have rule := funext (other_rule extra ht hl (not_exists.mp ex))
      rw [rule]
      cases t with
      | zero => exact (hl.ne_bot (by simp [raw])).elim
      | phi q A g => exact principalOutput_increasing (steps extra) ht hl (fun b hb => ih b hb (hb.le.trans ha))
      | add p r =>
        have hn := ht
        rw [Normal] at hn
        rw [raw,isSuccLimit_add_iff] at hl
        have lim := hl.resolve_right (fun e => (positive hn.2.2.1 hn.2.2.2.1).1.ne' e.1)
        intro i j hij
        exact (add_lt_add_iff_left _).2 (ih _ (right_lt ht) (raw_below _).le lim hij)
    · rw [funext (unchanged extra (fun hh => h hh.1))]
      exact buchholz_increasing ha hl

theorem same_tail (a : Ordinal.{0}) : (steps extra).bracket a =ᶠ[atTop] buchholzSteps.bracket a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases ex : ∃ q, a=diagonal q
    · obtain ⟨q,rfl⟩ := ex
      filter_upwards [eventually_ge_atTop (cutoff q)] with n hn
      simp [diagonal_row,initial,hn.not_gt]
    by_cases h : a<limitOrdinal ∧ IsSuccLimit a
    · obtain ⟨t,ht,eq⟩ := exists_normal_name h.1
      subst a
      have newRow := other_rule extra ht h.2 (not_exists.mp ex)
      have oldRow := buchholz_rule ht h.2
      cases t with
      | zero => exact (h.2.ne_bot (by simp [raw])).elim
      | add p r =>
        filter_upwards [ih _ (right_lt ht)] with n eq
        simp only [newRow,oldRow,nameOutput,eq]
      | phi q A g =>
        have allDigits : ∀ᶠ n : ℕ in atTop, ∀ t ∈ (A++[g]).toFinset,
            (steps extra).bracket (raw t) n=buchholzSteps.bracket (raw t) n :=
          (eventually_all_finset _).2 fun t mem => ih _ (coefficient_lt (List.mem_toFinset.mp mem))
        filter_upwards [allDigits] with n agree
        rw [newRow,oldRow]
        exact principalOutput_coefficients q A g ht n fun t mem => agree t (List.mem_toFinset.mpr mem)
    · exact Eventually.of_forall (unchanged extra h)

theorem cofinal {a b : Ordinal.{0}} (ha : a≤limitOrdinal) (hl : IsSuccLimit a) (hb : b<a) :
    ∃ n, b<(steps extra).bracket a n := by
  obtain ⟨n,hn⟩ := buchholz_cofinal ha hl hb
  obtain ⟨m,hm⟩ := eventually_atTop.1 (same_tail extra a)
  refine ⟨max n m,?_⟩
  rw [hm _ (le_max_right ..)]
  exact hn.trans_le ((buchholz_increasing ha hl).monotone (le_max_left ..))

theorem level_row (q n : ℕ) : (steps extra).bracket (collapse (weight*(q+1 : ℕ))) n=collapse (weight*q+big^n) := by
  let t := VT.phi (q+1) [] .zero
  have hn : Normal t := by simp [t,Normal]
  have eq : raw t=collapse (weight*(q+1 : ℕ)) := by simp [t,raw,pack]
  have lim : IsSuccLimit (raw t) := by rw [eq,collapse_level]; exact eps_limit (levelBase_eps q _)
  rw [← eq,other_rule extra hn lim (fun i => eq ▸ level_ne _ i)]
  exact level_output_eq (steps extra) q n hn

private theorem hardy_nat (s : LimitSteps) : ∀ (k n : ℕ), hardy s (k : Ordinal.{0}) n = n + k
  | 0, n => by simp [hardy_zero]
  | k + 1, n => by rw [Nat.cast_succ, hardy_succ, hardy_nat s k (n + 1)]; omega

theorem endpoint_eval (n : ℕ) : hardy (steps extra) limitOrdinal n = if n=0 then 1 else 2*n+extra n := by
  rw [hardy_limit _ (eps_limit top_epsilon),unchanged extra (fun h => (lt_irrefl _ h.1)),buchholz_top]
  cases n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,collapse_zero,ite_true]
    simpa only [zero_add,hardy_zero] using hardy_succ (steps extra) 0 0
  | succ q =>
    have lim : IsSuccLimit (collapse (weight*(q+1 : ℕ))) := by rw [collapse_level]; exact eps_limit (levelBase_eps q _)
    rw [hardy_limit _ lim,level_row]
    change hardy (steps extra) (diagonal q) (q+1) = _
    rw [hardy_limit _ (diag_lim q),diagonal_row]
    simp only [initial,ite_eq_left (cutoff_gt q),front,lt_irrefl,ite_false,Nat.succ_ne_zero]
    rw [hardy_nat]; omega

/-- The clauses of Definition 2.6 except (H4e) at the diagonal ordinals `ϑ(Ω^ω·q + Ω^(q+1))`. -/
structure BracketsAway (s : LimitSteps) : Prop where
  zero : ∀ n, s.bracket 0 n = 0
  succ : ∀ a, a+1 < limitOrdinal → ∀ n, s.bracket (a+1) n = a
  top : ∀ n, s.bracket limitOrdinal n = collapse (weight * n)
  sum : ∀ e r : Ordinal.{0}, IsSuccLimit r → ω^e+r < ω^e*ω → ω^e+r < limitOrdinal →
    ∀ n, s.bracket (ω^e+r) n = ω^e + s.bracket r n
  principal : ∀ U : Multiple, U.valid → ∀ g < big, U.value+g < FDW.endpoint →
    collapse (U.value+g) < limitOrdinal → IsSuccLimit (collapse (U.value+g)) →
    (∀ q : ℕ, collapse (U.value+g) ≠ diagonal q) →
    ∀ n, s.bracket (collapse (U.value+g)) n =
      principalStep s (Set.Iic FDW.endpoint) collapse collapse U g n

private theorem not_diag_of_sum {e r : Ordinal.{0}} (hl : IsSuccLimit r) (hp : ω^e+r < ω^e*ω) (q : ℕ) :
    ω^e+r ≠ diagonal q := by
  intro h
  obtain ⟨f, hf⟩ := (collapse_isLeast (key_room q).le).1.2.1
  change ω^e + r = collapse (key q) at h
  have lt : ω^f < ω^(e+1) := by rw [← hf, ← h, opow_add_one]; exact hp
  have gt : ω^e < ω^f := by rw [← hf, ← h]; exact lt_add_of_pos_right _ hl.bot_lt
  rw [opow_lt_opow_iff_right one_lt_omega0] at lt gt
  exact (add_one_le_of_lt gt).not_gt lt

theorem bracketsAway : BracketsAway (steps extra) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [unchanged extra (a := 0) (fun h => h.2.ne_bot (by simp)), buchholz_zero]
  · intro a ha n
    rw [unchanged extra (fun h => not_isSuccLimit_succ a (by simpa [succ_eq_add_one] using h.2)),
      buchholz_succ ha]
  · intro n
    rw [unchanged extra (fun h => (lt_irrefl _ h.1)), buchholz_top]
  · intro e r hl hp hb n
    obtain ⟨p, hpn, rp⟩ := exists_normal_name (le_self_add.trans_lt hb)
    obtain ⟨u, hu, ru⟩ := exists_normal_name (le_add_self.trans_lt hb)
    obtain ⟨q, A, g, rfl⟩ := phi_of_power hpn rp
    have hz : u ≠ .zero := by rintro rfl; exact hl.ne_bot (by rw [← ru]; simp [raw])
    have lead : raw u.lead ≤ raw (.phi q A g) := by
      obtain ⟨f, hf⟩ := lead_power hu hz
      have le : raw u.lead ≤ raw u := by
        cases u with
        | zero => exact (hz rfl).elim
        | phi => exact le_rfl
        | add a b => rw [VT.lead, raw]; exact le_self_add
      have lt : ω^f < ω^(e+1) := by
        rw [← hf, opow_add_one]; exact le.trans_lt (ru ▸ le_add_self.trans_lt hp)
      rw [hf, rp]
      exact (opow_le_opow_iff_right one_lt_omega0).2
        (lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 lt))
    have norm : Normal (.add (.phi q A g) u) := by rw [Normal]; exact ⟨rfl, hpn, hu, hz, lead⟩
    have rval : raw (.add (.phi q A g) u) = ω^e + r := by rw [raw, rp, ru]
    rw [← rval, other_rule extra norm (rval ▸ isSuccLimit_add _ hl) (fun m => rval ▸ not_diag_of_sum hl hp m)]
    simp only [nameOutput, rp, ru]
  · intro U hu g hg room hlt hl hnd n
    obtain ⟨t, ht, rt⟩ := exists_normal_name hlt
    obtain ⟨e, he⟩ := (collapse_isLeast room.le).1.2.1
    obtain ⟨q, A, g', rfl⟩ := phi_of_power ht (rt.trans he)
    have argEq : arg q A g' = (Multiple.ofTail q (polynomialTail A)).value + raw g' :=
      (poly_arg ..).trans (tail_value ..)
    have inside : arg q A g' < endpoint := below q (small (l := A ++ [g']))
    have same : arg q A g' = U.value + g :=
      collapse_injective_on inside.le room.le ((raw_phi ..).symm.trans rt)
    obtain ⟨rfl, rfl⟩ := multiple_unique (tail_valid ht _) hu ((raw_below g').trans top_lt_big) hg
      (argEq.symm.trans same)
    rw [← rt, other_rule extra ht (rt ▸ hl) (fun m => rt ▸ hnd m)]
    exact principal_eq interval_collapse (steps extra) ht n

theorem realizes_profile (h : ℕ → ℕ) (hz : h 0 = 1) (lo : ∀ n > 0, 2 * n ≤ h n) :
    ∃ s : LimitSteps,
      (∀ a ≤ limitOrdinal, IsSuccLimit a → StrictMono (s.bracket a)) ∧
      (∀ a ≤ limitOrdinal, IsSuccLimit a → ∀ b < a, ∃ n, b < s.bracket a n) ∧
      BracketsAway s ∧
      hardy s limitOrdinal = h := by
  let extra := fun m => h m - 2 * m
  refine ⟨steps extra, fun _ ha hl => increasing extra ha hl,
    fun _ ha hl _ hb => cofinal extra ha hl hb, bracketsAway extra, ?_⟩
  funext n
  rw [endpoint_eval]
  split
  · subst n; exact hz.symm
  · have := lo n (by omega)
    dsimp [extra]
    omega

end
end TreeLean.FDW.Literal
