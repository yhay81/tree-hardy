import TreeLean.C.TwoColourCoding

/-! The largest normal form below φ₁(Θ₁) at the norm budget for input six
is φ₁(ω) + 1. The successor equation then gives an exact iteration count. -/

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel

abbrev omegaIndex := ph 0 VT.one
abbrev innerStepIndex := ph 1 omegaIndex

theorem repr_omegaIndex : omegaIndex.repr = ω := by
  rw [repr_ph, repr_one1]; exact opow_one _

private theorem omega_lt_theta : ω < (th 1).repr := by
  rw [repr_th]
  exact (by simpa only [levelBase,opow_one] using
    (lb_cross (c := 1) (ℓ := 0) (by decide) (one_lt_of_fix (levelBase_eps 0 0)) :
      levelBase 0 1 < levelBase 1 0))

private theorem small_argument {t : VT} (ht : NF t) (hb : t.repr < (th 1).repr) (hw : ts t ≤ 7) :
    t.repr ≤ ω ∧ (ts t ≤ 5 → t.repr < ω) := by
  induction t using VT.ind with
  | hz => simp [repr_zero,omega0_pos]
  | ha a b ia ib =>
    obtain ⟨hp,ha,hb',hn,_⟩ := (NF_add_iff ..).1 ht
    have h1 := two_le_ts ha (by rintro rfl; cases hp)
    have h2 := two_le_ts hb' hn
    rw [ts_add] at hw; rw [repr_add] at hb ⊢
    have x := (ia ha ((le_add_right le_rfl).trans_lt hb) (by omega)).2 (by omega)
    have y := (ib hb' ((le_add_left le_rfl).trans_lt hb) (by omega)).2 (by omega)
    have h := isPrincipal_add_omega0 x y
    exact ⟨h.le,fun _ => h⟩
  | hp l A g _ _ =>
    rw [repr_th] at hb
    have hl := ((levOK_phi_iff 0 l A g).1 (levOK_of_repr_lt 0 _ ht hb)).1
    obtain rfl : l = 0 := by omega
    obtain ⟨ha,hg,_,hh⟩ := (NF_phi_iff ..).1 ht
    cases A with
    | cons a A =>
      have h2 := two_le_ts (ha a (by simp)).1 (by simpa using hh)
      simp only [ts_phi,List.length_cons,List.map_cons,List.sum_cons] at hw
      have := Nat.mul_le_mul (show 3 ≤ A.length+1+2 by omega)
        (show 3 ≤ 1+0+(ts a+(A.map ts).sum)+ts g by omega)
      omega
    | nil =>
      have hcost : ts (VT.phi 0 [] g) = 2*(1+ts g) := by simp [ts_phi]
      rw [hcost] at hw ⊢
      rcases zero_or_one_of_norm_le_three hg (by omega) with rfl | rfl
      · simp [repr_ph,repr_zero,levelBase,one_lt_omega0,one_lt_omega0.le]
      · rw [repr_omegaIndex,ts_one]; exact ⟨le_rfl,by omega⟩

theorem inner_step_nf : NF innerStepIndex := by
  have h := omega_lt_theta
  rw [repr_th] at h
  apply NF_ph.2
  refine ⟨NF_ph.2 ⟨NF_one1,?_⟩,?_⟩
  · rw [repr_one1]; simp [levelBase]
  · rw [repr_omegaIndex]; exact h.trans_le (lb_le zero_le)

theorem inner_six_step : canFS (w0 1) 6 = innerStepIndex.succ := by
  let p := innerStepIndex
  have hfix : ω^p.repr = p.repr := by rw [repr_ph]; exact levelBase_eps 0 _
  have hpos := (opow_pos _ omega0_pos).trans_eq hfix
  have hcap : (w0 1).repr < (cap 1 0).repr := by
    rw [repr_ph]; apply phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp)
    rw [repr_th]; exact phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp) (cap_pos ..)
  have hp : NF p.succ := (NF_add_iff ..).2 ⟨rfl,inner_step_nf,NF_one1,by simp [VT.one],by
    simpa only [show VT.one.lead = VT.one from rfl,repr_one1] using (one_lt_of_fix hfix).le⟩
  have hv : p.succ.repr = p.repr+1 := by rw [VT.succ,repr_add,repr_one1]
  have hlt : p.succ.repr < (w0 1).repr := by
    rw [hv]; apply succ_lt_fix (by rw [repr_ph]; exact levelBase_eps 0 _)
    rw [repr_ph 1 omegaIndex,repr_ph 1 (th 1),repr_omegaIndex]; exact lb_lt omega_lt_theta
  have hs : ts p = 16 := by norm_num [p,innerStepIndex,omegaIndex,ph,ts_phi,ts_one]
  have hbudget : ts (w0 1) + 6 = 18 := by norm_num [w0,th,ph,ts_phi,ts_zero']
  have high l A g (hn : NF (.phi l A g)) (hc : (VT.phi l A g).repr < (w0 1).repr)
      (hw : ts (.phi l A g) ≤ 18) (hh : p.repr ≤ (VT.phi l A g).repr) : VT.phi l A g = p := by
    have hlevel := (hc.trans hcap).trans (cap_lt_level ..)
    have hl := ((levOK_phi_iff 1 l A g).1 (levOK_of_repr_lt 1 _ hn hlevel)).1
    obtain ⟨ha,hg,hgv,hhead⟩ := (NF_phi_iff ..).1 hn
    rw [ts_phi] at hw
    have cost := (Nat.mul_le_mul_right (1+l+(A.map ts).sum+ts g) (show 2 ≤ A.length+2 by omega)).trans hw
    rcases hl.lt_or_eq with hl | rfl
    · have tiny {u : VT} (hu : NF u) (hb : u.repr < levelBase 2 0) (hs : ts u ≤ 11) : u.repr < p.repr := by
        apply (Two.norm_eleven_window hu hb hs).trans
        rw [repr_ph,repr_ph,repr_add,repr_one1,repr_omegaIndex]
        exact lb_lt (isPrincipal_add_omega0 one_lt_omega0 one_lt_omega0)
      apply False.elim (hh.not_gt (repr_lt_cross hl _ _ _ _ ?_ ?_))
      · intro a hm
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) hm)
        exact tiny (ha a hm).1 ((ha a hm).2.trans hlevel) (by omega)
      · exact tiny hg (hgv.trans hlevel) (by omega)
    · cases A with
      | cons a A => exact False.elim ((hc.trans hcap).not_ge
          (first_cap_le_phi _ (NF_repr_pos (ha a (by simp)).1 (by simpa using hhead)) _ _))
      | nil =>
        rw [repr_ph 1 g,repr_ph 1 (th 1)] at hc
        have harg := (small_argument hg ((nf_levelBase 1).1.strictMono.lt_iff_lt.mp hc) (by omega)).1
        apply NF_unique hn inner_step_nf (le_antisymm _ hh)
        rw [repr_ph 1 g,repr_ph 1 omegaIndex,repr_omegaIndex]; exact lb_le harg
  have hpos' : 0 < (w0 1).repr := by rw [repr_ph]; exact lb_pos ..
  obtain ⟨hn,hw,hb,hm⟩ := canFS_spec hpos' 6
  have hle := hm p.succ hp (by rw [ts_succ_eq,hs,hbudget]) hlt
  rw [hbudget] at hw
  obtain ⟨r,hr,he,hw'⟩ := principal_window hfix hpos high _ hn hb hw ((hv ▸ le_add_right le_rfl).trans hle)
  apply NF_unique hn hp (le_antisymm _ hle)
  rw [he,hv]
  rcases zero_or_one_of_norm_le_three hr (by omega) with rfl | rfl <;> simp [repr_zero,repr_one1]

theorem inner_six_value : fghS canFS (w0 1) 6 = (fghS canFS innerStepIndex)^[6] 6 := by
  have hp : 0 < (w0 1).repr := by rw [repr_ph]; exact lb_pos ..
  rw [fghS_lim canFS rfl rfl _ (canFS_spec hp 6).2.2.1,inner_six_step,fghS_succ canFS rfl rfl]
  change (fghS canFS (VT.add _ VT.one).predT)^[6] 6 = _
  rw [predT_add]; rfl

end TreeLean.GapOne
