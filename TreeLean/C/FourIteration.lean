import TreeLean.C.OmegaIteration

open Ordinal
namespace TreeLean.GapOne
open C C.FiniteLabel OrdinaryDiagonal

abbrev leafIndex (n : ℕ) := ph 1 (cpy VT.one n)

theorem leafIndex_repr (n : ℕ) : (leafIndex n).repr = levelBase 1 n := by
  rw [repr_ph,repr_cpy,repr_one1,one_mul]

theorem leafIndex_norm (n : ℕ) : ts (leafIndex n) = 4*n+4 := by
  simp [leafIndex,ph,ts_phi,ts_cpy,ts_one]; omega

theorem leafIndex_nf (n : ℕ) : NF (leafIndex n) := by
  refine NF_ph.2 ⟨NF_cpy NF_one1 rfl _,?_⟩
  rw [repr_cpy,repr_one1,one_mul]
  exact (natCast_lt_omega0 n).trans_le (omega_le_of_eps (levelBase_eps 0 _))

private theorem four_lt_cap : fourIndex.repr < (cap 1 0).repr := by
  rw [repr_fourIndex]
  apply phi_lt_cap ([] : List Ordinal.{0}) (by simp) (by simp)
  exact (natCast_lt_omega0 4).trans_le ((left_le_opow _ (cap_pos ..)).trans_eq (cap_fix ..))

theorem principal_cases {l A g} (hn : NF (.phi l A g))
    (hb : (VT.phi l A g).repr < fourIndex.repr) :
    l < 1 ∨ ∃ k : ℕ, k < 4 ∧ VT.phi l A g = leafIndex k := by
  have hcap := hb.trans four_lt_cap
  have hl := ((levOK_phi_iff 1 l A g).1 (levOK_of_repr_lt 1 _ hn (hcap.trans (cap_lt_level ..)))).1
  rcases hl.lt_or_eq with h | rfl
  · exact .inl h
  right
  obtain ⟨ha,hg,_,hhead⟩ := (NF_phi_iff ..).mp hn
  cases A with
  | cons a A =>
    exact False.elim (hcap.not_ge (first_cap_le_phi 1 (NF_repr_pos (ha a (by simp)).1 (by simpa using hhead)) A g))
  | nil =>
    rw [repr_ph 1 g,repr_fourIndex] at hb
    have h := (nf_levelBase 1).1.strictMono.lt_iff_lt.mp hb
    obtain ⟨k,hk⟩ := lt_omega0.1 (h.trans (natCast_lt_omega0 4))
    have he := NF_unique hg (NF_cpy NF_one1 rfl k) (by simpa [repr_cpy,repr_one1] using hk)
    refine ⟨k,?_,by rw [he]⟩
    rw [hk] at h; exact_mod_cast h

theorem below_of_norm (n : ℕ) (t : VT) (ht : NF t) (hb : t.repr < fourIndex.repr)
    (hw : ts t < 4*n+4) : t.repr < (leafIndex n).repr := by
  induction t using VT.ind with
  | hz => rw [repr_zero,leafIndex_repr]; exact lb_pos ..
  | ha a b ia ib =>
    obtain ⟨_,ha,hb',_,_⟩ := (NF_add_iff ..).mp ht
    rw [ts_add] at hw; rw [repr_add] at hb ⊢
    have hfix : ω^(leafIndex n).repr = (leafIndex n).repr := by rw [leafIndex_repr]; exact levelBase_eps 0 _
    have h1 := ia ha ((le_add_right le_rfl).trans_lt hb) (by omega)
    have h2 := ib hb' ((le_add_left le_rfl).trans_lt hb) (by omega)
    rw [← hfix] at h1 h2 ⊢; exact isPrincipal_add_omega0_opow _ h1 h2
  | hp l A g ia ig =>
    rcases principal_cases ht hb with h | ⟨k,_,he⟩
    · obtain ⟨ha,hg,hgv,_⟩ := (NF_phi_iff ..).mp ht
      rw [ts_phi] at hw
      have cost := (Nat.mul_le_mul_right (1+l+(A.map ts).sum+ts g) (show 2 ≤ A.length+2 by omega)).trans_lt hw
      apply repr_lt_cross h
      · intro a hm; have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) hm)
        exact ia a hm (ha a hm).1 ((ha a hm).2.trans hb) (by omega)
      · exact ig hg (hgv.trans hb) (by omega)
    · rw [he,leafIndex_norm] at hw
      rw [he,leafIndex_repr,leafIndex_repr]; exact lb_lt (by exact_mod_cast (show k < n by omega))

theorem high_principal (n B : ℕ) (hB : B < 2*(1+(4*n+4)))
    (hk : ∀ k < 4, 4*k+4 ≤ B → k ≤ n) (l A g) (hn : NF (.phi l A g))
    (hb : (VT.phi l A g).repr < fourIndex.repr) (hw : ts (.phi l A g) ≤ B)
    (hh : (leafIndex n).repr ≤ (VT.phi l A g).repr) : VT.phi l A g = leafIndex n := by
  rcases principal_cases hn hb with h | ⟨k,h4,he⟩
  · obtain ⟨ha,hg,hgv,_⟩ := (NF_phi_iff ..).mp hn
    rw [ts_phi] at hw
    have cost := (Nat.mul_le_mul_right (1+l+(A.map ts).sum+ts g) (show 2 ≤ A.length+2 by omega)).trans hw
    apply False.elim (hh.not_gt (repr_lt_cross h _ _ _ _ ?_ ?_))
    · intro a hm; have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) hm)
      exact below_of_norm n a (ha a hm).1 ((ha a hm).2.trans hb) (by omega)
    · exact below_of_norm n g hg (hgv.trans hb) (by omega)
  · rw [he,leafIndex_norm] at hw
    rw [he,leafIndex_repr,leafIndex_repr] at hh
    have := (nf_levelBase 1).1.strictMono.le_iff_le.mp hh
    have heq : k = n := le_antisymm (hk k h4 hw) (by exact_mod_cast this)
    rwa [heq] at he

abbrev fourSum := VT.add (leafIndex 3) (leafIndex 1)

theorem fourSum_nf : NF fourSum := (NF_add_iff ..).2 ⟨rfl,leafIndex_nf _,leafIndex_nf _,(by intro h; cases h),by
  change (leafIndex 1).repr ≤ (leafIndex 3).repr
  rw [leafIndex_repr,leafIndex_repr]; exact lb_le (by norm_num)⟩

/-- At norm budget 26 the leading principal uses 16 units, the next uses
eight, and the remaining two permit one final successor. -/
abbrev fourStep := VT.add (leafIndex 3) (leafIndex 1).succ

theorem four_six_step : canFS fourIndex 6 = fourStep := by
  let p := leafIndex 3
  let q := leafIndex 1
  have hf (n) : ω^(leafIndex n).repr = (leafIndex n).repr := by rw [leafIndex_repr]; exact levelBase_eps 0 _
  have hpos (n) : 0 < (leafIndex n).repr := by rw [leafIndex_repr]; exact lb_pos ..
  have hv : fourStep.repr = p.repr + (q.repr+1) := by
    rw [fourStep,repr_add,VT.succ,repr_add,repr_one1]
  have hn : NF fourStep := by
    refine NF_pre (leafIndex_nf 3) rfl ((NF_add_iff ..).2 ⟨rfl,leafIndex_nf 1,NF_one1,(by intro h; cases h),?_⟩) ?_
    · rw [show VT.one.lead = VT.one from rfl,repr_one1]; exact (one_lt_of_fix (hf 1)).le
    · change q.repr ≤ p.repr; rw [show q.repr = _ from leafIndex_repr 1,show p.repr = _ from leafIndex_repr 3]
      exact lb_le (by norm_num)
  have hlimit := levelBase_eps 0 (4 : Ordinal.{0})
  have hlt : fourStep.repr < fourIndex.repr := by
    rw [hv,repr_fourIndex]
    have addClosed {x y : Ordinal.{0}} (hx : x < levelBase 1 4) (hy : y < levelBase 1 4) :
        x+y < levelBase 1 4 := by rw [← hlimit] at *; exact isPrincipal_add_omega0_opow _ hx hy
    change (leafIndex 3).repr + ((leafIndex 1).repr+1) < _
    rw [leafIndex_repr,leafIndex_repr]; exact addClosed (lb_lt (by exact_mod_cast (by decide : 3 < 4)))
      (addClosed (lb_lt (by exact_mod_cast (by decide : 1 < 4))) (one_lt_of_fix hlimit))
  have ht : ts fourStep = 26 := by rw [fourStep,ts_add,ts_succ_eq,leafIndex_norm,leafIndex_norm]
  have h26 : ts fourIndex + 6 = 26 := by rw [leafIndex_norm]
  obtain ⟨hs,hw,hb,hm⟩ := canFS_spec (t := fourIndex) (hpos 4) 6
  have hle := hm _ hn (by omega) hlt
  rw [hv] at hle
  have H := principal_window (hf 3) (hpos 3) (high_principal 3 26 (by decide) (by omega)) _ hs hb
    (hw.trans_eq h26) ((le_add_right le_rfl).trans hle)
  obtain ⟨r,hr,he,hw'⟩ := H
  have hrb : r.repr < fourIndex.repr := (le_add_left le_rfl).trans_lt (he ▸ hb)
  have hq : q.repr+1 ≤ r.repr := (add_le_add_iff_left p.repr).mp (he ▸ hle)
  rw [leafIndex_norm] at hw'
  obtain ⟨u,hu,hue,hwu⟩ := principal_window (hf 1) (hpos 1) (high_principal 1 10 (by decide) (by omega))
    r hr hrb (by omega) ((le_add_right le_rfl).trans hq)
  rw [leafIndex_norm] at hwu
  apply NF_unique hs hn (le_antisymm _ (hv ▸ hle))
  rw [he,hue,hv]
  rcases zero_or_one_of_norm_le_three hu (by omega) with rfl | rfl <;> simp [repr_zero,repr_one1,p,q]

theorem four_six_value : fghS canFS fourIndex 6 = (fghS canFS fourSum)^[6] 6 := by
  have hp : 0 < fourIndex.repr := by rw [repr_fourIndex]; exact lb_pos ..
  rw [fghS_lim canFS rfl rfl _ (canFS_spec hp 6).2.2.1,four_six_step,fghS_succ canFS rfl rfl]
  rfl

/-- Two copies of the one-colour index after the three-terminal index. -/
abbrev sumBase := pre (leafIndex 3) (cpy (leafIndex 0) 2)

theorem sumBase_repr : sumBase.repr = (leafIndex 3).repr + ((leafIndex 0).repr + (leafIndex 0).repr) := by
  rw [sumBase,repr_pre,repr_cpy,show (↑(2:ℕ) : Ordinal.{0}) = 2 from rfl,Ordinal.mul_two]

theorem sumBase_nf : NF sumBase := by
  apply NF_pre (leafIndex_nf 3) rfl (NF_cpy (leafIndex_nf 0) rfl _)
  rw [lead_pre_cpy (m := 1) rfl,leafIndex_repr,leafIndex_repr]; exact lb_le (by norm_num)

theorem sumBase_norm : ts sumBase = 24 := by rw [sumBase,ts_pre,ts_cpy,leafIndex_norm,leafIndex_norm]

theorem sum_lt_four : fourSum.repr < fourIndex.repr := by
  rw [fourSum,repr_add,leafIndex_repr,leafIndex_repr,repr_fourIndex]
  have hf := levelBase_eps 0 (4 : Ordinal.{0})
  have h3 := lb_lt (ℓ := 1) (show (3 : Ordinal.{0}) < 4 by exact_mod_cast (by decide : 3 < 4))
  have h1 := lb_lt (ℓ := 1) (show (1 : Ordinal.{0}) < 4 by exact_mod_cast (by decide : 1 < 4))
  rw [← hf] at h3 h1 ⊢; exact isPrincipal_add_omega0_opow _ h3 (by simpa using h1)

/-- One evaluation at the sum pays six evaluations at the smaller product index. -/
theorem sumBase_access {v : VT} (nv : NF v) (lo : sumBase.repr < v.repr) (hi : v.repr < fourIndex.repr) :
    (fghS canFS sumBase)^[6] 6 ≤ fghS canFS v 6 := by
  let a := leafIndex 3
  let t := leafIndex 0
  have fix (i : ℕ) : ω^(leafIndex i).repr = (leafIndex i).repr := by rw [leafIndex_repr]; exact levelBase_eps 0 _
  obtain ⟨s,ns,vs,ws,zs,ss,ps,_⟩ := nf_succ_exists sumBase sumBase_nf
  have reach := canonical_access_interval s ns 6 (by decide) v nv (vs ▸ Order.add_one_le_of_lt lo) (by
    intro u nu lo uv
    rw [ws,sumBase_norm]
    by_contra! short
    have au : a.repr ≤ u.repr := (le_add_right le_rfl).trans
      ((le_add_right le_rfl).trans (by simpa only [vs,sumBase_repr] using lo.le))
    obtain ⟨r,nr,vr,wr⟩ := principal_window (fix 3) (by rw [leafIndex_repr]; exact lb_pos ..)
      (high_principal 3 19 (by decide) (by omega)) u nu (uv.trans_lt hi) (by omega) au
    rw [leafIndex_norm] at wr
    have rr := zero_or_one_of_norm_le_three nr (by omega)
    have tpos : 1 < t.repr := one_lt_of_fix (fix 0)
    rw [vs,sumBase_repr,vr,add_assoc] at lo
    have low := (add_lt_add_iff_left a.repr).mp lo
    have one : 1 ≤ t.repr + t.repr + 1 :=
      (tpos.le.trans (le_add_right le_rfl)).trans (le_add_right le_rfl)
    rcases rr with rfl | rfl
    · exact (not_lt_of_ge zero_le) (show t.repr + t.repr + 1 < 0 by simpa only [repr_zero] using low)
    · exact one.not_gt (by simpa only [repr_one1] using low))
  rwa [fghS_succ canFS zs ss,ps] at reach

theorem sumBase_lt_sum : sumBase.repr < fourSum.repr := by
  let t := leafIndex 0
  have fix (i : ℕ) : ω^(leafIndex i).repr = (leafIndex i).repr := by rw [leafIndex_repr]; exact levelBase_eps 0 _
  have ta : t.repr < (leafIndex 1).repr := by
    change (leafIndex 0).repr < _; rw [leafIndex_repr,leafIndex_repr]; exact lb_lt (by exact_mod_cast (by decide : 0 < 1))
  have sumlt : t.repr + t.repr < (leafIndex 1).repr := by
    have h := fix 1; rw [← h] at ta ⊢; exact isPrincipal_add_omega0_opow _ ta ta
  rw [sumBase_repr,fourSum,repr_add]; exact (add_lt_add_iff_left _).2 sumlt

noncomputable abbrev sumCeiling := (fghS canFS sumBase)^[6] 6

theorem sumBase_six_le : sumCeiling ≤ fghS canFS fourSum 6 :=
  sumBase_access fourSum_nf sumBase_lt_sum sum_lt_four

/-- Six applications at the three-terminal index fit into one at the sum index. -/
theorem three_six_le_ceiling : (fghS canFS (leafIndex 3))^[6] 6 ≤ sumCeiling := by
  let p := leafIndex 3
  have hω : ω ^ p.repr = p.repr := by rw [show p.repr = _ from leafIndex_repr 3]; exact levelBase_eps 0 _
  have hn : NF p.succ := (NF_add_iff ..).2 ⟨rfl,leafIndex_nf _,NF_one1,by simp [VT.one],by
    simpa only [show VT.one.lead = VT.one from rfl,repr_one1] using (one_lt_of_fix hω).le⟩
  have hlow : p.succ.repr ≤ sumBase.repr := by
    rw [VT.succ,repr_add,repr_one1,sumBase_repr]
    apply (add_le_add_iff_left p.repr).mpr
    exact ((one_lt_of_fix (by rw [leafIndex_repr]; exact levelBase_eps 0 _ : ω^(leafIndex 0).repr = (leafIndex 0).repr)).le).trans (le_add_right le_rfl)
  have hhigh := sumBase_lt_sum.trans sum_lt_four
  have h := canonical_access_interval p.succ hn 6 (by decide) sumBase sumBase_nf hlow (by
    intro t ht hlo hhi
    have hw : 16 ≤ ts t := by
      by_contra! small
      have lt := below_of_norm 3 t ht (hhi.trans_lt hhigh) small
      rw [VT.succ,repr_add,repr_one1] at hlo
      exact lt.not_ge ((le_add_right le_rfl).trans hlo.le)
    rw [ts_succ_eq,leafIndex_norm]; omega)
  rw [fghS_succ canFS rfl rfl] at h
  change (fghS canFS p)^[6] 6 ≤ _ at h
  exact h.trans (canonical_iter_mono (canonical_infl _ sumBase_nf) (by decide : 2 ≤ 6) (by decide : 1 ≤ 6))

theorem three_twice_lt_ceiling : (fghS canFS (leafIndex 3))^[2] 6 < sumCeiling := by
  let F := fghS canFS (leafIndex 3)
  have inc := canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6)
  have hx : 6 ≤ F^[2] 6 := inc (by decide : 0 ≤ 2)
  have gain : F^[2] 6 < F^[3] 6 := canonical_infl _ (leafIndex_nf 3) _ (by omega)
  exact gain.trans_le ((inc (by decide : 3 ≤ 6)).trans three_six_le_ceiling)

theorem three_twice_le_ceiling : (fghS canFS (leafIndex 3))^[2] 6 ≤ sumCeiling := three_twice_lt_ceiling.le

theorem three_six_le_sum : (fghS canFS (leafIndex 3))^[6] 6 ≤ fghS canFS fourSum 6 :=
  three_six_le_ceiling.trans sumBase_six_le

theorem three_twice_lt_sum : (fghS canFS (leafIndex 3))^[2] 6 < fghS canFS fourSum 6 :=
  three_twice_lt_ceiling.trans_le sumBase_six_le

theorem three_twice_le_sum : (fghS canFS (leafIndex 3))^[2] 6 ≤ fghS canFS fourSum 6 := three_twice_lt_sum.le

theorem three_twice_le_four : (fghS canFS (leafIndex 3))^[2] 6 ≤ fghS canFS fourIndex 6 := by
  rw [four_six_value]
  exact three_twice_le_sum.trans (canonical_iter_mono (canonical_infl _ fourSum_nf) (by decide : 2 ≤ 6) (by decide : 1 ≤ 6))

theorem four_one_le_two : fghS canFS fourIndex 6 ≤ (fghS canFS fourIndex)^[2] 6 :=
  canonical_iter_mono (canonical_infl _ four_nf) (by decide : 2 ≤ 6) (by decide : 1 ≤ 2)

end TreeLean.GapOne
