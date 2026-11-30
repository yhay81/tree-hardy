import TreeLean.C.CanonicalShiftThreshold

/-! # Canonical first steps at the remaining small label counts -/

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel

theorem zero_or_one_of_norm_le_three {r : VT} (hr : NF r) (hs : ts r ≤ 3) : r = VT.zero ∨ r = VT.one := by
  by_cases hz : r = VT.zero
  · exact .inl hz
  right
  apply C.OneLabel.one_of_norm_two hr
  have h2 := two_le_ts hr hz
  cases r with
  | zero => contradiction
  | add p r =>
    obtain ⟨hp,hpn,hr,hr0,_⟩ := (NF_add_iff ..).1 hr
    have h1 := two_le_ts hpn (by rintro rfl; cases hp)
    have h2 := two_le_ts hr hr0
    rw [ts_add] at hs; omega
  | phi l A g =>
    rw [ts_phi] at hs ⊢
    cases A with
    | nil => simp only [List.length_nil] at hs ⊢; omega
    | cons a A =>
      obtain ⟨ha,_,_,hhead⟩ := (NF_phi_iff ..).1 hr
      have := two_le_ts (ha a (by simp)).1 (by simpa using hhead)
      simp only [List.map_cons,List.sum_cons,List.length_cons] at hs
      have := Nat.mul_le_mul (show 3 ≤ A.length+1+2 by omega) (show 3 ≤ 1+l+(ts a+(A.map ts).sum)+ts g by omega)
      omega

/-- If high principals of norm at most B all equal p, a term in the same
window that reaches p consists of p followed by its remaining summands. -/
theorem power_window {p : VT} {e : Ordinal.{0}} (hfix : ω^e = p.repr) (hp : 0 < p.repr)
    {B : ℕ} {R : Ordinal.{0}}
    (high : ∀ l A g, NF (.phi l A g) → (VT.phi l A g).repr < R →
      ts (.phi l A g) ≤ B → p.repr ≤ (VT.phi l A g).repr → VT.phi l A g = p)
    (t : VT) (ht : NF t) (hc : t.repr < R) (hs : ts t ≤ B) (hh : p.repr ≤ t.repr) :
    ∃ r, NF r ∧ t.repr = p.repr + r.repr ∧ ts t = ts p + ts r := by
  cases t with
  | zero => rw [repr_zero] at hh; exact False.elim (hp.not_ge hh)
  | phi l A g =>
    rw [high l A g ht hc hs hh]
    exact ⟨_,NF_zero,by simp [repr_zero],by simp [show ts VT.zero = 0 by rw [ts]]⟩
  | add a r =>
    obtain ⟨hphi,ha,hr,_,_⟩ := (NF_add_iff ..).1 ht
    have hha : p.repr ≤ a.repr := by
      by_contra! h
      apply hh.not_gt
      rw [← hfix] at h ⊢
      exact repr_lt_of_lead ht (by simp) (by simpa [VT.lead] using h)
    rw [repr_add] at hc
    rw [ts_add] at hs
    cases a with
    | phi l A g =>
      obtain rfl := high l A g ha ((le_add_right le_rfl).trans_lt hc) (by omega) hha
      exact ⟨r,hr,repr_add ..,ts_add ..⟩
    | _ => cases hphi

theorem principal_window {p : VT} (hfix : ω^p.repr = p.repr) (hp : 0 < p.repr)
    {B : ℕ} {R : Ordinal.{0}}
    (high : ∀ l A g, NF (.phi l A g) → (VT.phi l A g).repr < R →
      ts (.phi l A g) ≤ B → p.repr ≤ (VT.phi l A g).repr → VT.phi l A g = p)
    (t : VT) (ht : NF t) (hc : t.repr < R) (hs : ts t ≤ B) (hh : p.repr ≤ t.repr) :
    ∃ r, NF r ∧ t.repr = p.repr + r.repr ∧ ts t = ts p + ts r :=
  power_window hfix hp high t ht hc hs hh

theorem near_level {J : ℕ} {g : VT} (hg : NF g) (hc : g.repr < (cap (J+1) 0).repr)
    (hs : ts g ≤ 2*(J+2)+3) (hh : (th (J+1)).repr ≤ g.repr) :
    ∃ r, NF r ∧ g.repr = (th (J+1)).repr + r.repr ∧ ts g = 2*(J+2)+ts r := by
  have hfix : ω ^ (th (J+1)).repr = (th (J+1)).repr := by rw [repr_th]; exact levelBase_eps J _
  have high l A v (ht : NF (.phi l A v)) (hb : (VT.phi l A v).repr < (cap (J+1) 0).repr)
      (hw : ts (.phi l A v) ≤ 2*(J+2)+3) (he : (th (J+1)).repr ≤ (VT.phi l A v).repr) :
      VT.phi l A v = th (J+1) := by
    obtain ⟨ha,hv,_,hhA⟩ := (NF_phi_iff ..).1 ht
    have hl := ((levOK_phi_iff (J+1) l A v).1
      (levOK_of_repr_lt (J+1) _ ht (hb.trans (cap_lt_level ..)))).1
    rw [ts_phi] at hw
    have hbase : 2*(1+l+(A.map ts).sum+ts v) ≤
        (A.length+2)*(1+l+(A.map ts).sum+ts v) := Nat.mul_le_mul_right _ (by omega)
    rcases hl.lt_or_eq with h | rfl
    · apply False.elim (he.not_gt ?_)
      apply repr_lt_cross h
      · intro a hm
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) hm)
        rw [repr_th]; exact repr_lt_level_of_small (J+1) (ha a hm).1 (by omega)
      · rw [repr_th]; exact repr_lt_level_of_small (J+1) hv (by omega)
    · cases A with
      | cons a A =>
        exact False.elim (hb.not_ge (first_cap_le_phi _ (NF_repr_pos (ha a (by simp)).1
          (by simpa using hhA)) _ _))
      | nil =>
        have hv0 : v = VT.zero := by
          by_contra! h; have := two_le_ts hv h; simp at hw; omega
        rw [hv0]
  have hp : 0 < (th (J+1)).repr := by rw [repr_th]; exact lb_pos _ _
  simpa only [show ts (th (J+1)) = 2*(J+2) from levelIndex_norm _] using
    principal_window hfix hp high g hg hc hs hh

private theorem phi_succ_nf {t : VT} (ht : NF t) (hp : t.isPhi = true) (h : 1 ≤ t.repr) :
    NF t.succ := (NF_add_iff ..).2 ⟨hp,ht,NF_one1,by simp [VT.one],by
      simpa only [show VT.one.lead = VT.one from rfl,repr_one1] using h⟩

private abbrev arg (K : ℕ) (extra : Bool) := if extra then (th K).succ else th K
private abbrev core (K : ℕ) (extra : Bool) := ph K (arg K extra)
private abbrev withTail (q : VT) (extra : Bool) := if extra then q.succ else q

private theorem succ_value (t : VT) : t.succ.repr = t.repr+1 := by rw [VT.succ,repr_add,repr_one1]

private theorem core_nf (J : ℕ) (e : Bool) : NF (core (J+1) e) := by
  cases e with
  | false => exact NF_w0 _
  | true =>
    have hg := phi_succ_nf (NF_th (J+1)) rfl (Order.one_le_iff_pos.2 (by rw [repr_th]; exact lb_pos _ _))
    apply NF_ph.2 ⟨hg,?_⟩
    rw [succ_value,repr_th]
    apply succ_lt_fix (levelBase_eps J _)
    exact lb_lt (zero_le.trans_lt (Order.lt_add_one_iff.2 le_rfl))

private theorem core_candidate {J : ℕ} {e : Bool} (hw : 4*(J+1)+15 ≤ 2*(6*(J+2)))
    (harg : ∀ g, NF g → g.repr < (cap (J+1) 0).repr → ts g ≤ J+7 →
      g.repr ≤ (arg (J+1) e).repr)
    {t : VT} (ht : NF t) (hc : t.repr < (cap (J+1) 0).repr) (hs : ts t ≤ 4*(J+1)+15)
    (hh : (core (J+1) e).repr ≤ t.repr) :
    ∃ r, NF r ∧ t.repr = (core (J+1) e).repr + r.repr ∧ ts t = ts (core (J+1) e) + ts r := by
  have hfix : ω^(core (J+1) e).repr = (core (J+1) e).repr := by rw [repr_ph]; exact levelBase_eps J _
  have hp : 0 < (core (J+1) e).repr := by rw [repr_ph]; exact lb_pos _ _
  apply principal_window hfix hp _ t ht hc hs hh
  intro l A g hn hb hs hhigh
  obtain ⟨ha,hg,hgv,head⟩ := (NF_phi_iff ..).1 hn
  have hl := ((levOK_phi_iff (J+1) l A g).1 (levOK_of_repr_lt (J+1) _ hn (hb.trans (cap_lt_level ..)))).1
  rw [ts_phi] at hs
  have hbase : 2*(1+l+(A.map ts).sum+ts g) ≤
      (A.length+2)*(1+l+(A.map ts).sum+ts g) := Nat.mul_le_mul_right _ (by omega)
  rcases hl.lt_or_eq with h | rfl
  · have hle : (w0 (J+1)).repr ≤ (core (J+1) e).repr := by
      rw [repr_ph (J+1) (th _), repr_ph (J+1) (arg _ _)]; apply lb_le
      cases e with
      | false => rfl
      | true => exact (succ_value _).symm ▸ le_add_right le_rfl
    have small {u : VT} (hu : NF u) (hc : u.repr < (cap (J+1) 0).repr) (hw' : ts u < 6*(J+2)) :
        u.repr < (core (J+1) e).repr := by
      rcases double_chain_window J u hu hc (by omega) with h | ⟨_,h⟩
      · exact h.trans_le hle
      · omega
    apply False.elim (hhigh.not_gt ?_)
    apply repr_lt_cross h
    · intro a hm; have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) hm)
      exact small (ha a hm).1 ((ha a hm).2.trans hb) (by omega)
    · exact small hg (hgv.trans hb) (by omega)
  · cases A with
    | cons a A => exact False.elim (hb.not_ge (first_cap_le_phi _ (NF_repr_pos (ha a (by simp)).1
        (by simpa using head)) _ _))
    | nil =>
      simp only [List.length_nil,List.map_nil,List.sum_nil] at hs
      exact NF_unique hn (core_nf _ _) (le_antisymm (by
        rw [repr_ph,repr_ph]; exact lb_le (harg _ hg (hgv.trans hb) (by omega))) hhigh)

private theorem small_second_step (J : ℕ) (e f : Bool)
    (hJ : J ≤ 2) (he : e = decide (J ≤ 1)) (hf : f = decide (J ≠ 1)) :
    canFS (cap (J+1) 0) (J+7) = withTail (core (J+1) e) f := by
  let p := core (J+1) e
  have hcost : ts p + (if f then 2 else 0) ≤ 4*(J+1)+15 ∧
      4*(J+1)+15 - ts p < (if f then 4 else 2) := by
    dsimp only [p]; subst e f; interval_cases J <;> norm_num [p,core,arg,th,ph,VT.succ,ts_add,ts_phi,ts_one,ts]
  have harg (g : VT) (hg : NF g) (hc : g.repr < (cap (J+1) 0).repr) (hw : ts g ≤ J+7) :
      g.repr ≤ (arg (J+1) e).repr := by
    have hbase : (th (J+1)).repr ≤ (arg (J+1) e).repr := by
      cases e
      · rfl
      · apply (succ_value _).symm ▸ le_add_right le_rfl
    by_cases h : g.repr < (th (J+1)).repr
    · exact h.le.trans hbase
    obtain ⟨r,hr,hrv,hrw⟩ := near_level hg hc (by omega) (le_of_not_gt h)
    rcases zero_or_one_of_norm_le_three hr (by omega) with rfl | rfl
    · simpa only [hrv,repr_zero,add_zero] using hbase
    · rw [ts_one] at hrw
      have he' : e = true := by rw [he]; simp; omega
      rw [he',hrv,repr_one1]; exact (succ_value _).symm.le
  have hp := core_nf J e
  have hpPos : 0 < p.repr := by rw [repr_ph]; exact lb_pos _ _
  have hpn : NF (withTail p f) := by
    cases f
    · exact hp
    · exact phi_succ_nf hp rfl (Order.one_le_iff_pos.2 hpPos)
  have hlt : p.repr < (cap (J+1) 0).repr := by
    rw [repr_ph (J+1) (arg _ _)]; apply phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp)
    have hth : (th (J+1)).repr < (cap (J+1) 0).repr := by
      rw [repr_th]; exact phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp) (cap_pos ..)
    cases e
    · exact hth
    · exact (succ_value _).symm ▸ succ_lt_fix (cap_fix ..) hth
  have hlt' : (withTail p f).repr < (cap (J+1) 0).repr := by
    cases f
    · exact hlt
    · exact (succ_value _).symm ▸ succ_lt_fix (cap_fix ..) hlt
  obtain ⟨hs,hn,hbelow,hmax⟩ := canFS_spec (cap_pos (J+1) 0) (J+7)
  rw [cap_norm] at hn hmax
  have hsN : ts (withTail p f) ≤ ((J+1)+3)*(0+3)+(J+7) := by
    cases f <;> simp only [withTail, Bool.false_eq_true, ite_false, ite_true, ts_succ_eq] at * <;> omega
  have hle := hmax _ hpn hsN hlt'
  have hle' : p.repr ≤ (withTail p f).repr := by
    cases f
    · rfl
    · exact (succ_value _).symm ▸ le_add_right le_rfl
  obtain ⟨r,hr,hv,hw⟩ := core_candidate (by omega) harg hs hbelow (by omega) (hle'.trans hle)
  apply NF_unique hs hpn
  apply le_antisymm _ hle
  rw [hv]
  cases hf' : f with
  | false =>
    rw [hf'] at hcost
    simp at hcost
    change ts _ = ts p + ts r at hw
    have hz : r = VT.zero := by by_contra! h; have := two_le_ts hr h; omega
    rw [hz,repr_zero,add_zero]; exact le_rfl
  | true =>
    rw [hf'] at hcost
    have hr' := zero_or_one_of_norm_le_three hr (by change ts _ = ts p + ts r at hw; simp at hcost; omega)
    change p.repr + r.repr ≤ p.succ.repr
    rw [succ_value]
    rcases hr' with rfl | rfl <;> simp [repr_zero,repr_one1]

/-- At shift five the first step from the level term selects the first cap. -/
theorem canonical_first_step_five (K : ℕ) :
    canFS (levelIndex (K+1)) (K+6) = cap K 0 := by
  obtain ⟨hs,hn,hbelow,hmax⟩ := canFS_spec (t := levelIndex (K+1))
    (by rw [levelIndex_repr]; exact lb_pos _ _) (K+6)
  rw [levelIndex_repr] at hbelow hmax
  rw [levelIndex_norm] at hn hmax
  have hle := hmax _ (cap_nf K 0) (by rw [cap_norm]; omega) (cap_lt_level ..)
  obtain ⟨i,r,hr,_,hv,hw⟩ := cap_window K 0 _ hs hbelow hle (by omega)
  simp only [Nat.zero_add] at hv hw
  have hi : i = 0 := by
    by_contra! h; have := Nat.mul_le_mul_left (K+3) (show 4 ≤ i+3 by omega); omega
  subst i
  have hz : r = VT.zero := by by_contra! h; have := two_le_ts hr h; omega
  exact NF_unique hs (cap_nf K 0) (by simpa [hz,repr_zero] using hv)

/-- The three small arguments at shift five, after both canonical limit steps. -/
theorem small_shift_five_targets :
    canFS (cap 1 0) 7 = (ph 1 (th 1).succ).succ ∧
    canFS (cap 2 0) 8 = ph 2 (th 2).succ ∧
    canFS (cap 3 0) 9 = (w0 3).succ :=
  ⟨small_second_step 0 true true (by decide) rfl rfl,
   small_second_step 1 true false (by decide) rfl rfl,
   small_second_step 2 false true (by decide) rfl rfl⟩

private theorem shift_five_at_cap (K : ℕ) :
    fghS canFS (levelIndex (K+1)) (K+6) = fghS canFS (canFS (cap K 0) (K+6)) (K+6) := by
  have hpos : 0 < (levelIndex (K+1)).repr := by rw [levelIndex_repr]; exact lb_pos _ _
  rw [fghS_lim canFS rfl rfl _ (canFS_spec hpos (K+6)).2.2.1, canonical_first_step_five]
  exact fghS_lim canFS rfl (by cases K <;> rfl) _ (canFS_spec (cap_pos K 0) (K+6)).2.2.1

/-- Exact numerical targets of the two remaining shift-five comparisons. -/
theorem small_shift_five_values :
    fghS canFS (levelIndex 2) 7 = (fghS canFS (ph 1 (th 1).succ))^[7] 7 ∧
    fghS canFS (levelIndex 3) 8 = fghS canFS (ph 2 (th 2).succ) 8 := by
  constructor
  · rw [shift_five_at_cap 1, small_shift_five_targets.1]
    rw [fghS_succ canFS rfl rfl]
    change (fghS canFS (VT.add _ VT.one).predT)^[7] 7 = _
    rw [predT_add]; rfl
  · rw [shift_five_at_cap 2, small_shift_five_targets.2.1]

end TreeLean.GapOne
