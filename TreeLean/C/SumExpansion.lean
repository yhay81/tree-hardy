import TreeLean.C.FourIteration

open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel

namespace SumExpansion

abbrev θ := leafIndex 0
abbrev α := leafIndex 3
abbrev δ := leafIndex 1
abbrev E := cap 0 0
abbrev W := ph 0 θ.succ
abbrev V := ph 0 (wk 1)
abbrev block (t : VT) := pre α ((pre θ)^[4] t)
abbrev inner := block (wk 4)

theorem θfix : ω^θ.repr = θ.repr := by rw [leafIndex_repr]; exact levelBase_eps 0 _
private theorem θpos : 0 < θ.repr := repr_phi_pos ..
theorem leaf_lt {i j : ℕ} (h : i < j) : (leafIndex i).repr < (leafIndex j).repr := by
  rw [leafIndex_repr,leafIndex_repr]; exact lb_lt (by exact_mod_cast h)

private theorem powval (t : VT) : (ph 0 t).repr = ω^t.repr := by rw [repr_ph]; rfl
private theorem sucval (t : VT) : t.succ.repr = t.repr+1 := by rw [VT.succ,repr_add,repr_one1]
private theorem wval : W.repr = ω^(θ.repr+1) := by rw [powval,sucval]
private theorem vval : V.repr = ω^ω := by rw [powval,repr_wk,Nat.cast_one,opow_one]

theorem nf_succ_phi {p : VT} (hp : NF p) (h : p.isPhi = true) (pos : 0 < p.repr) :
    NF p.succ := (NF_add_iff ..).2 ⟨h,hp,NF_one1,(by intro h; cases h),
      (show VT.one.lead.repr ≤ p.repr by change VT.one.repr ≤ _; rw [repr_one1]; exact Order.one_le_iff_pos.2 pos)⟩

theorem nW : NF W := by
  apply NF_ph.2 ⟨nf_succ_phi (leafIndex_nf _) rfl θpos,?_⟩
  rw [show levelBase 0 θ.succ.repr = ω^θ.succ.repr from rfl,sucval,opow_add_one,θfix]
  have h : θ.repr+1 < θ.repr+θ.repr := (add_lt_add_iff_left _).2 (one_lt_of_fix θfix)
  rw [← Ordinal.mul_two] at h
  exact h.trans_le ((mul_le_mul_iff_of_pos_left θpos).2 (natCast_lt_omega0 2).le)

theorem nV : NF V := by
  apply NF_ph.2 ⟨NF_wk _,?_⟩
  rw [show levelBase 0 (wk 1).repr = ω^(wk 1).repr from rfl,repr_wk,Nat.cast_one,opow_one]
  simpa only [opow_one] using (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0

theorem below_next_power {p q : VT} {z : Ordinal.{0}} (vp : p.repr = ω^z)
    (hq : q.isPhi = true) (lo : p.repr ≤ q.repr) (hi : q.repr < ω^(z+1)) :
    q.repr = p.repr := by
  obtain ⟨e,ve⟩ : ∃ e : Ordinal.{0}, q.repr = ω^e := by
    cases q with
    | phi => exact repr_phi_opow ..
    | _ => cases hq
  rw [ve,vp] at lo ⊢; rw [ve] at hi
  exact congrArg (fun v : Ordinal.{0} => ω^v) (le_antisymm
    (Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).1 hi))
    ((opow_le_opow_iff_right one_lt_omega0).1 lo))

theorem lead_mono_below {s t : VT} (ns : NF s) (nt : NF t) (st : s.repr < t.repr) :
    s.lead.repr ≤ t.lead.repr := by
  by_contra! h
  have nz : s ≠ .zero := by rintro rfl; simp [VT.lead,repr_zero] at h
  have phi : s.lead.isPhi = true := by
    cases s with
    | zero => contradiction
    | phi => rfl
    | add a b => exact ((NF_add_iff ..).1 ns).1
  obtain ⟨z,hz⟩ : ∃ z : Ordinal.{0}, s.lead.repr = ω^z := by
    cases eq : s.lead with
    | phi => exact repr_phi_opow ..
    | _ => rw [eq] at phi; cases phi
  have tn : t ≠ .zero := by rintro rfl; rw [repr_zero] at st; exact (not_lt_of_ge zero_le) st
  exact ((lead_le s).trans_lt st).not_gt (hz ▸ repr_lt_of_lead nt tn (hz ▸ h))

/-- The canonical maximum commutes with keeping a leading principal summand. -/
theorem prefix_step {p t : VT} (hp : NF p) (phip : p.isPhi = true) (ht : NF t)
    (pos : 0 < t.repr) (lead : t.lead.repr ≤ p.repr) :
    canFS (pre p t) 6 = pre p (canFS t 6) := by
  obtain ⟨e,ve⟩ : ∃ e : Ordinal.{0}, p.repr = ω^e := by
    cases p with
    | phi => exact repr_phi_opow ..
    | _ => cases phip
  have pp : 0 < p.repr := ve ▸ opow_pos _ omega0_pos
  have ne : t ≠ .zero := by rintro rfl; simpa [repr_zero] using pos
  have small : t.repr < ω^(e+1) := repr_lt_of_lead ht ne (lead.trans_lt
    (ve ▸ (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one e)))
  have big : (pre p t).repr < ω^(e+1) := by
    rw [repr_pre]; apply isPrincipal_add_omega0_opow _ _ small
    rw [ve]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one e)
  obtain ⟨nn,ww,lt,maxi⟩ := canFS_spec pos 6
  have lead' := (lead_mono_below nn ht lt).trans lead
  have norm := NF_pre hp phip nn lead'
  have ppos : 0 < (pre p t).repr := by rw [repr_pre]; exact pp.trans_le (le_add_right le_rfl)
  obtain ⟨nm,wm,lm,mm⟩ := canFS_spec ppos 6
  have le := mm _ norm (by rw [ts_pre,ts_pre]; omega) (by rw [repr_pre,repr_pre]; exact (add_lt_add_iff_left _).2 lt)
  apply NF_unique nm norm (le_antisymm _ le)
  rw [repr_pre] at le ⊢
  obtain ⟨r,nr,vr,wr⟩ := power_window ve.symm pp (B := ts (pre p t)+6)
    (fun l A g ng hg _ hh => NF_unique ng hp (below_next_power ve rfl hh (hg.trans big)))
    _ nm lm wm ((le_add_right le_rfl).trans le)
  rw [ts_pre] at wm
  rw [vr,repr_pre] at lm
  rw [vr]; exact (add_le_add_iff_left _).2 (maxi _ nr (by omega) ((add_lt_add_iff_left _).1 lm))

private theorem single_max {t p : VT} {e : Ordinal.{0}} (hp : NF p) (vp : ω^e = p.repr)
    (lo : p.repr < t.repr) (budget : ts p ≤ ts t + 6) (tight : ts t + 6 < ts p + 2)
    (high : ∀ l A g, NF (.phi l A g) → (VT.phi l A g).repr < t.repr → ts (.phi l A g) ≤ ts t+6 →
      p.repr ≤ (VT.phi l A g).repr → VT.phi l A g = p) : canFS t 6 = p := by
  have pos := (opow_pos _ omega0_pos).trans_eq vp
  obtain ⟨ns,ws,bs,ms⟩ := canFS_spec (pos.trans lo) 6
  obtain ⟨r,nr,vr,wr⟩ := power_window vp pos high _ ns bs ws (ms _ hp budget lo)
  have rz : r = VT.zero := by by_contra h; have := two_le_ts nr h; omega
  exact NF_unique ns hp (by simpa [rz,repr_zero] using vr)

private theorem θsucc_window {g : VT} (ng : NF g) (lt : g.repr < fourIndex.repr)
    (wg : ts g ≤ 6) (lo : θ.succ.repr ≤ g.repr) : g = θ.succ := by
  rw [sucval] at lo
  obtain ⟨r,nr,vr,wr⟩ := principal_window θfix θpos (high_principal 0 6 (by decide) (by omega))
    _ ng lt wg ((le_add_right le_rfl).trans lo)
  have wθ : ts θ = 4 := leafIndex_norm _
  rcases zero_or_one_of_norm_le_three nr (by omega) with rfl | rfl
  · simp only [vr,repr_zero,add_zero] at lo; exact False.elim ((lt_add_one _).not_ge lo)
  · exact NF_unique ng (nf_succ_phi (leafIndex_nf _) rfl θpos) (by rw [vr,sucval,repr_one1])

theorem delta_step : canFS δ 6 = W := by
  have wd : W.repr < δ.repr := by
    have fix : ω^δ.repr = δ.repr := by rw [leafIndex_repr]; exact levelBase_eps 0 _
    rw [wval,← fix]; apply (opow_lt_opow_iff_right one_lt_omega0).2
    exact succ_lt_fix fix (leaf_lt (by decide : 0 < 1))
  have vs : ω^θ.succ.repr = W.repr := (powval _).symm
  have w : ts W = 14 := by rw [W,ph,ts_phi,ts_succ_eq,leafIndex_norm]; decide
  apply single_max nW vs wd (by rw [w,leafIndex_norm]) (by rw [w,leafIndex_norm]; decide)
  intro l A g hn hlt hw hh
  have d4 : δ.repr < fourIndex.repr := leaf_lt (by decide : 1 < 4)
  rcases principal_cases hn (hlt.trans d4) with hl | ⟨k,_,eq⟩
  · obtain rfl : l = 0 := by omega
    obtain ⟨ha,hg,hgv,_⟩ := (NF_phi_iff ..).1 hn
    rw [ts_phi] at hw
    rw [leafIndex_norm] at hw
    change _ ≤ 14 at hw
    cases A with
    | nil =>
      rw [← vs,show (VT.phi 0 [] g).repr = _ from powval g] at hh
      obtain rfl := θsucc_window hg (hgv.trans (hlt.trans d4)) (by simpa using (show ts g ≤ 6 by simp at hw; omega))
        ((opow_le_opow_iff_right one_lt_omega0).1 hh)
      rfl
    | cons a A =>
      have cost := (Nat.mul_le_mul_right (1+0+((a::A).map ts).sum+ts g)
        (show 3 ≤ (a::A).length+2 by simp)).trans hw
      have low {u : VT} (nu : NF u) (w : ts u ≤ 3) : u.repr < θ.repr := by
        rw [leafIndex_repr,Nat.cast_zero]; exact repr_lt_level_of_small 1 nu (by omega)
      have bel : (VT.phi 0 (a::A) g).repr < θ.repr := by
        apply repr_lt_cross (by decide : 0 < 1)
        · intro x hx; have := List.le_sum_of_mem (List.mem_map_of_mem (f := ts) hx); exact low (ha x hx).1 (by omega)
        · exact low hg (by omega)
      exact False.elim (hh.not_gt (bel.trans_le ((nW |> (NF_phi_iff ..).mp).2.2.1.le.trans' (sucval θ ▸ le_add_right le_rfl))))
  · rw [eq] at hlt hh
    have hk : k < 1 := by rw [leafIndex_repr,leafIndex_repr] at hlt; exact_mod_cast (nf_levelBase 1).1.strictMono.lt_iff_lt.mp hlt
    obtain rfl : k = 0 := by omega
    have := (NF_phi_iff ..).mp nW |>.2.2.1
    rw [sucval] at this
    exact False.elim ((lt_add_one θ.repr).trans this |>.not_ge hh)



private theorem copies_bound (n : ℕ) {s : VT} (ns : NF s) (hi : s.repr < W.repr)
    (ws : ts s ≤ n * ts θ) : s.repr ≤ (cpy θ n).repr := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = VT.zero := OneLabel.zero_of_norm_zero ns (by simpa using ws)
    rfl
  | succ n ih =>
    rw [cpy,repr_pre]
    by_cases hh : θ.repr ≤ s.repr
    · obtain ⟨r,nr,vr,wr⟩ := principal_window θfix θpos (B := (n+1)*ts θ)
        (fun l A g ng hb _ hl => NF_unique ng (leafIndex_nf 0)
          (below_next_power θfix.symm rfl hl (wval ▸ hb)))
        _ ns hi ws hh
      rw [vr]; apply (add_le_add_iff_left _).2
      apply ih nr ((le_add_left le_rfl).trans_lt (vr ▸ hi))
      rw [Nat.succ_mul] at ws; omega
    · exact (le_of_not_ge hh).trans (le_add_right le_rfl)

theorem W_step : canFS W 6 = cpy θ 5 := by
  have ht : ts W = 14 := by rw [W,ph,ts_phi,ts_succ_eq,leafIndex_norm]; decide
  have h : (cpy θ 5).repr < W.repr := by
    rw [repr_cpy,wval,opow_add_one,θfix]; exact (mul_lt_mul_iff_right₀ θpos).2 (natCast_lt_omega0 5)
  obtain ⟨ns,ws,hs,ms⟩ := canFS_spec (zero_le.trans_lt h) 6
  apply NF_unique ns (NF_cpy (leafIndex_nf _) rfl _) (le_antisymm _ _)
  · apply copies_bound _ ns hs; rw [ht] at ws; rw [leafIndex_norm]; exact ws
  · exact ms _ (NF_cpy (leafIndex_nf _) rfl _) (by rw [ts_cpy,leafIndex_norm,ht]) h

theorem theta_step : canFS θ 6 = E := by
  have et : E.repr < θ.repr := by simpa [leafIndex_repr] using cap_lt_level 0 0
  have hw : ts E ≤ ts θ + 6 := by rw [cap_norm,leafIndex_norm]; decide
  obtain ⟨ns,ws,hs,ms⟩ := canFS_spec θpos 6
  have lo := ms _ (cap_nf 0 0) hw et
  obtain ⟨d,r,nr,_,vr,wr⟩ := FiniteLabel.cap_window 0 0 _ ns (by simpa [leafIndex_repr] using hs) lo
    (by rw [leafIndex_norm] at ws; omega)
  rw [leafIndex_norm] at ws
  obtain rfl : d = 0 := by omega
  obtain rfl : r = VT.zero := by by_contra hn; have := two_le_ts nr hn; omega
  exact NF_unique ns (cap_nf 0 0) (by simpa [repr_zero] using vr)

private theorem unary_below_E {l A g} (hn : NF (.phi l A g)) (hb : (VT.phi l A g).repr < E.repr) :
    l = 0 ∧ A = [] := by
  have hl := ((levOK_phi_iff 0 l A g).1 (levOK_of_repr_lt 0 _ hn (hb.trans (cap_lt_level ..)))).1
  obtain rfl : l = 0 := by omega
  refine ⟨rfl,?_⟩; cases A with
  | nil => rfl
  | cons a A =>
    obtain ⟨ha,_,_,head⟩ := (NF_phi_iff ..).1 hn
    exact False.elim (hb.not_ge (first_cap_le_phi 0 (NF_repr_pos (ha a (by simp)).1 (by simpa using head)) A g))

private theorem omega_window {g : VT} (ng : NF g) (hb : g.repr < E.repr) (hw : ts g ≤ 6)
    (lo : (wk 1).repr ≤ g.repr) : g = wk 1 := by
  have pow : ω^(↑(1:ℕ) : Ordinal.{0}) = (wk 1).repr := (repr_wk _).symm
  have pos : 0 < (wk 1).repr := repr_phi_pos ..
  obtain ⟨r,nr,vr,wr⟩ := power_window pow pos (R := E.repr) (B := 6) (fun l A v hn hv w hi => by
    obtain ⟨rfl,rfl⟩ := unary_below_E hn hv
    obtain ⟨_,nv,_,_⟩ := (NF_phi_iff ..).1 hn
    rw [ts_phi] at w; simp at w
    rcases zero_or_one_of_norm_le_three nv (by omega) with rfl | rfl
    · rw [show (VT.phi 0 [] VT.zero).repr = 1 from repr_one1,repr_wk,Nat.cast_one,opow_one] at hi
      exact False.elim (one_lt_omega0.not_ge hi)
    · rfl) _ ng hb hw lo
  rw [ts_wk] at wr
  obtain rfl : r = VT.zero := OneLabel.zero_of_norm_zero nr (by omega)
  exact NF_unique ng (NF_wk _) (by simpa [repr_zero] using vr)

theorem vE : V.repr < E.repr := by
  rw [vval,← cap_fix 0 0]; apply (opow_lt_opow_iff_right one_lt_omega0).2
  have h := (opow_lt_opow_iff_right one_lt_omega0).2 (one_lt_of_fix (cap_fix 0 0))
  simpa [opow_one,cap_fix] using h

theorem epsilon_step : canFS E 6 = V := by
  have w : ts V = 14 := by rw [V,ph,ts_phi,ts_wk]; decide
  apply single_max nV (powval _).symm vE (by rw [w,cap_norm]; decide) (by rw [w,cap_norm]; decide)
  intro l A g hn hb hw hi
  obtain ⟨rfl,rfl⟩ := unary_below_E hn hb
  obtain ⟨_,ng,lg,_⟩ := (NF_phi_iff ..).1 hn
  rw [ts_phi,cap_norm] at hw; simp at hw
  rw [show (VT.phi 0 [] g).repr = _ from powval g,powval] at hi
  rw [omega_window ng (lg.trans hb) (by omega) ((opow_le_opow_iff_right one_lt_omega0).1 hi)]

theorem V_step : canFS V 6 = (wk 4).succ := by
  have w : ts V = 14 := by rw [V,ph,ts_phi,ts_wk]; decide
  have p := nf_succ_phi (NF_wk 4) rfl (repr_phi_pos ..)
  have hi : (wk 4).succ.repr < V.repr := by
    rw [sucval,vval]; apply isPrincipal_add_omega0_opow
    · rw [repr_wk]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (natCast_lt_omega0 4)
    · exact one_lt_opow.2 ⟨one_lt_omega0,omega0_ne_zero⟩
  obtain ⟨ns,ws,hs,ms⟩ := canFS_spec (zero_le.trans_lt hi) 6
  have le := ms _ p (by rw [w,ts_succ_eq,ts_wk]) hi
  rw [sucval] at le
  obtain ⟨r,nr,vr,wr⟩ := power_window (repr_wk 4).symm (repr_phi_pos ..) (R := V.repr) (B := 20)
    (fun l A g hn hb hw hh => by
      obtain ⟨rfl,rfl⟩ := unary_below_E hn (hb.trans vE)
      obtain ⟨_,ng,_,_⟩ := (NF_phi_iff ..).1 hn
      rw [show (VT.phi 0 [] g).repr = _ from powval g,vval] at hb
      obtain ⟨k,hk⟩ := lt_omega0.mp ((opow_lt_opow_iff_right one_lt_omega0).1 hb)
      obtain rfl := NF_fin ng hk
      change ts (wk k) ≤ 20 at hw
      rw [ts_wk] at hw
      apply NF_unique hn (NF_wk _) (le_antisymm _ hh)
      change (wk k).repr ≤ _
      rw [repr_wk,repr_wk]; exact (opow_le_opow_iff_right one_lt_omega0).2 (by exact_mod_cast (show k ≤ 4 by omega)))
    _ ns hs (by simpa only [w] using ws) ((le_add_right le_rfl).trans le)
  rw [w] at ws; rw [ts_wk] at wr
  apply NF_unique ns p (le_antisymm _ (sucval _ ▸ le))
  rw [vr,sucval]; rcases zero_or_one_of_norm_le_three nr (by omega) with rfl | rfl <;> simp [repr_zero,repr_one1]

private theorem copies_nf {t : VT} (nt : NF t) (lt : t.lead.repr ≤ θ.repr) (n : ℕ) :
    NF ((pre θ)^[n] t) ∧ ((pre θ)^[n] t).lead.repr ≤ θ.repr := by
  induction n with
  | zero => exact ⟨nt,lt⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']; exact ⟨NF_pre (leafIndex_nf _) rfl ih.1 ih.2,lead_pre_le ..⟩

private theorem copies_val (t : VT) (n : ℕ) :
    ((pre θ)^[n] t).repr = (cpy θ n).repr + t.repr := by
  induction n with
  | zero => simp [cpy,repr_zero]
  | succ n ih => rw [Function.iterate_succ_apply',repr_pre,ih,cpy,repr_pre,add_assoc]

private theorem block_step {t : VT} (nt : NF t) (pt : 0 < t.repr) (lt : t.lead.repr ≤ θ.repr) :
    canFS (block t) 6 = block (canFS t 6) := by
  have pos (n : ℕ) : 0 < ((pre θ)^[n] t).repr := (copies_val ..) ▸ pt.trans_le (le_add_left le_rfl)
  have step (n : ℕ) : canFS ((pre θ)^[n] t) 6 = (pre θ)^[n] (canFS t 6) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (pre θ) n (canFS t 6),
        prefix_step (leafIndex_nf 0) rfl (copies_nf nt lt n).1 (pos n) (copies_nf nt lt n).2,ih]
  rw [block,prefix_step (leafIndex_nf 3) rfl (copies_nf nt lt 4).1 (pos 4)
    ((copies_nf nt lt 4).2.trans (leaf_lt (by decide : 0 < 3)).le),step]

theorem sum_step : canFS fourSum 6 = pre α W :=
  (prefix_step (leafIndex_nf 3) rfl (leafIndex_nf 1) (repr_phi_pos ..) (leaf_lt (by decide : 1 < 3)).le).trans
    (congrArg (pre α) delta_step)

theorem W_below : W.repr < δ.repr := by
  have fix : ω^δ.repr = δ.repr := by rw [leafIndex_repr]; exact levelBase_eps 0 _
  rw [wval,← fix]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (succ_lt_fix fix (leaf_lt (by decide : 0 < 1)))

theorem E_below : E.repr < θ.repr := by simpa [leafIndex_repr] using cap_lt_level 0 0

/-- The successive limits preserve the input. The fifth step exposes the successor. -/
theorem sum_steps :
    canFS fourSum 6 = pre α W ∧ canFS (pre α W) 6 = block θ ∧
    canFS (block θ) 6 = block E ∧ canFS (block E) 6 = block V ∧
    canFS (block V) 6 = block (wk 4).succ := by
  refine ⟨sum_step,?_,?_,?_,?_⟩
  · rw [prefix_step (leafIndex_nf 3) rfl nW (repr_phi_pos ..) ((lead_le W).trans
      (W_below.trans (leaf_lt (by decide : 1 < 3))).le),W_step]; rfl
  · rw [block_step (leafIndex_nf 0) θpos le_rfl,theta_step]
  · rw [block_step (cap_nf 0 0) (cap_pos ..) ((lead_le E).trans E_below.le),epsilon_step]
  · rw [block_step nV (repr_phi_pos ..) ((lead_le V).trans (vE.trans E_below).le),V_step]

theorem sum_six_value : fghS canFS fourSum 6 = (fghS canFS inner)^[6] 6 := by
  obtain ⟨s1,s2,s3,s4,s5⟩ := sum_steps
  have lim {t u : VT} (hz : t.isZ = false) (ls : t.lastS.isOne = false) (p : 0 < t.repr)
      (h : canFS t 6 = u) : fghS canFS t 6 = fghS canFS u 6 := by
    rw [fghS_lim canFS hz ls _ (canFS_spec p 6).2.2.1,h]
  have pos (t : VT) : 0 < (pre α t).repr := by rw [repr_pre]; exact (repr_phi_pos ..).trans_le (le_add_right le_rfl)
  rw [lim (t := fourSum) rfl rfl (pos δ) s1,lim rfl rfl (pos W) s2,lim (t := block θ) rfl rfl (pos _) s3,
    lim (t := block E) rfl rfl (pos _) s4,lim (t := block V) rfl rfl (pos _) s5,fghS_succ canFS rfl rfl]
  change (fghS canFS (block (wk 4).succ).predT)^[6] 6 = _
  have eq : (block (wk 4).succ).predT = inner := by
    change (VT.add α (.add θ (.add θ (.add θ (.add θ (.add (wk 4) VT.one)))))).predT = _
    simp only [predT_add]; rfl
  rw [eq]

theorem inner_repr : inner.repr = α.repr + (θ.repr * 4 + ω^(4 : Ordinal.{0})) := by
  rw [inner,block,repr_pre,copies_val,repr_cpy,repr_wk]; norm_num

theorem wk4_below : (wk 4).repr < θ.repr := by
  rw [repr_wk,← θfix]; exact (opow_lt_opow_iff_right one_lt_omega0).2
    ((natCast_lt_omega0 4).trans_le (omega_le_of_eps θfix))

theorem inner_nf : NF inner :=
  NF_pre (leafIndex_nf 3) rfl (copies_nf (NF_wk 4) ((lead_le _).trans wk4_below.le) 4).1
    ((copies_nf (NF_wk 4) ((lead_le _).trans wk4_below.le) 4).2.trans (leaf_lt (by decide : 0 < 3)).le)

theorem base_lt_inner : sumBase.repr < inner.repr := by
  rw [sumBase,repr_pre,inner,block,repr_pre,copies_val,repr_cpy,repr_cpy]
  apply (add_lt_add_iff_left _).2
  exact ((mul_lt_mul_iff_right₀ θpos).2 (by exact_mod_cast (by decide : 2 < 4))).trans_le (le_add_right le_rfl)

theorem inner_lt_four : inner.repr < fourIndex.repr := by
  have path := sum_steps
  have back {t u : VT} (p : 0 < t.repr) (h : canFS t 6 = u) : u.repr < t.repr := h ▸ (canFS_spec p 6).2.2.1
  have pos (t : VT) : 0 < (pre α t).repr := by rw [repr_pre]; exact (repr_phi_pos ..).trans_le (le_add_right le_rfl)
  have h := (back (pos _) path.2.2.2.2).trans ((back (pos _) path.2.2.2.1).trans
    ((back (pos _) path.2.2.1).trans ((back (pos _) path.2.1).trans (back (pos δ) path.1))))
  apply lt_trans _ (h.trans sum_lt_four)
  rw [inner,block,block,repr_pre,repr_pre,copies_val,copies_val,sucval]
  exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (lt_add_one _))

end SumExpansion
end TreeLean.GapOne
