import TreeLean.C.InnerIteration

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel

abbrev fourIndex := ph 1 (cpy VT.one 4)

theorem repr_fourIndex : fourIndex.repr = levelBase 1 4 := by
  rw [repr_ph, repr_cpy, repr_one1]; norm_num

theorem four_nf : NF fourIndex := by
  refine NF_ph.2 ⟨NF_cpy NF_one1 rfl _, ?_⟩
  rw [repr_cpy,repr_one1,one_mul]
  exact (natCast_lt_omega0 4).trans_le (omega_le_of_eps (levelBase_eps 0 _))

/-- At input six the norm budget is 22. The largest affordable argument
below omega is four, leaving exactly two units of norm for a successor. -/
theorem omega_six_step : canFS innerStepIndex 6 = fourIndex.succ := by
  have hfix : ω^fourIndex.repr = fourIndex.repr := by rw [repr_fourIndex]; exact levelBase_eps 0 _
  have hpos := (opow_pos _ omega0_pos).trans_eq hfix
  have hcap : innerStepIndex.repr < (cap 1 0).repr := by
    rw [repr_ph]; apply phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp)
    rw [repr_omegaIndex]
    have h : ω < levelBase 1 0 := by
      simpa only [levelBase,opow_one] using
        (lb_cross (by decide : 0 < 1) (one_lt_of_fix (levelBase_eps 0 0)) : levelBase 0 1 < levelBase 1 0)
    exact h.trans (phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp) (cap_pos ..))
  have hp : NF fourIndex.succ := (NF_add_iff ..).2 ⟨rfl,four_nf,NF_one1,by simp [VT.one],by
    simpa only [show VT.one.lead = VT.one from rfl,repr_one1] using (one_lt_of_fix hfix).le⟩
  have hv : fourIndex.succ.repr = fourIndex.repr+1 := by rw [VT.succ,repr_add,repr_one1]
  have hlt : fourIndex.succ.repr < innerStepIndex.repr := by
    rw [hv]; apply succ_lt_fix (by rw [repr_ph]; exact levelBase_eps 0 _)
    rw [repr_fourIndex,repr_ph,repr_omegaIndex]; apply lb_lt; norm_num
  have hs : ts fourIndex = 20 := by norm_num [fourIndex,ph,ts_phi,ts_cpy,ts_one]
  have hbudget : ts innerStepIndex + 6 = 22 := by norm_num [innerStepIndex,omegaIndex,ph,ts_phi,ts_one]
  have high l A g (hn : NF (.phi l A g)) (hc : (VT.phi l A g).repr < innerStepIndex.repr)
      (hw : ts (.phi l A g) ≤ 22) (hh : fourIndex.repr ≤ (VT.phi l A g).repr) : VT.phi l A g = fourIndex := by
    have hlevel := (hc.trans hcap).trans (cap_lt_level ..)
    have hl := ((levOK_phi_iff 1 l A g).1 (levOK_of_repr_lt 1 _ hn hlevel)).1
    obtain ⟨ha,hg,hgv,hhead⟩ := (NF_phi_iff ..).1 hn
    rw [ts_phi] at hw
    have cost := (Nat.mul_le_mul_right (1+l+(A.map ts).sum+ts g) (show 2 ≤ A.length+2 by omega)).trans hw
    rcases hl.lt_or_eq with hl | rfl
    · have tiny {u : VT} (hu : NF u) (hb : u.repr < levelBase 2 0) (hs : ts u ≤ 11) : u.repr < fourIndex.repr := by
        apply (Two.norm_eleven_window hu hb hs).trans
        rw [repr_ph,repr_fourIndex,repr_add,repr_one1]; apply lb_lt; norm_num <;> exact_mod_cast (by decide : 2 < 4)
      apply False.elim (hh.not_gt (repr_lt_cross hl _ _ _ _ ?_ ?_))
      · intro a hm; have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) hm)
        exact tiny (ha a hm).1 ((ha a hm).2.trans hlevel) (by omega)
      · exact tiny hg (hgv.trans hlevel) (by omega)
    · cases A with
      | cons a A => exact False.elim ((hc.trans hcap).not_ge
          (first_cap_le_phi _ (NF_repr_pos (ha a (by simp)).1 (by simpa using hhead)) _ _))
      | nil =>
        rw [repr_ph 1 g,repr_ph 1 omegaIndex,repr_omegaIndex] at hc
        obtain ⟨n,hnv⟩ := lt_omega0.1 ((nf_levelBase 1).1.strictMono.lt_iff_lt.mp hc)
        have he : g = cpy VT.one n := NF_unique hg (NF_cpy NF_one1 rfl n) (by
          simpa [repr_cpy,repr_one1] using hnv)
        subst g
        rw [ts_cpy,ts_one] at cost
        apply NF_unique hn four_nf (le_antisymm _ hh)
        rw [repr_ph,repr_fourIndex,repr_cpy,repr_one1,one_mul]
        exact lb_le (by exact_mod_cast (show n ≤ 4 by omega))
  have hpos' : 0 < innerStepIndex.repr := by rw [repr_ph]; exact lb_pos ..
  obtain ⟨hn,hw,hb,hm⟩ := canFS_spec hpos' 6
  have hle := hm fourIndex.succ hp (by rw [ts_succ_eq,hs,hbudget]) hlt
  rw [hbudget] at hw
  obtain ⟨r,hr,he,hw'⟩ := principal_window hfix hpos high _ hn hb hw ((hv ▸ le_add_right le_rfl).trans hle)
  apply NF_unique hn hp (le_antisymm _ hle)
  rw [he,hv]
  rcases zero_or_one_of_norm_le_three hr (by omega) with rfl | rfl <;> simp [repr_zero,repr_one1]

theorem omega_six_value : fghS canFS innerStepIndex 6 = (fghS canFS fourIndex)^[6] 6 := by
  have hp : 0 < innerStepIndex.repr := by rw [repr_ph]; exact lb_pos ..
  rw [fghS_lim canFS rfl rfl _ (canFS_spec hp 6).2.2.1,omega_six_step,fghS_succ canFS rfl rfl]
  change (fghS canFS (VT.add _ VT.one).predT)^[6] 6 = _
  rw [predT_add]; rfl

end TreeLean.GapOne
