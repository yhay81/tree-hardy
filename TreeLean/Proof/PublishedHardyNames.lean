import TreeLean.Proof.PublishedHardyPolynomial

/-! Completeness of hereditary polynomial names strictly below the TREE
endpoint. A least affordable argument reaching a given principal realizes it
exactly, by the minimum-candidate definition of the published collapse. -/

namespace TreeLean.FDW.Codes
open Ordinal Order Theta OrdinaryDiagonal
noncomputable section

theorem affordable_endpoint {b : Ordinal.{0}} (h : ω < b) : affordable endpoint b := by
  refine ⟨omega0_pos.trans h,(div_le_of_le_mul (le_rfl : endpoint ≤ weight*ω)).trans_lt h,
    fun _ => h,fun j => ?_⟩
  have hz : dig big j endpoint = 0 := by
    unfold dig endpoint weight
    rw [← pow_mul_W (Ω := big) (j+1),mul_assoc,Ordinal.mul_mod]
    simp
  exact ⟨hz.trans_lt (omega0_pos.trans h),fun hn => (hn hz).elim⟩

theorem principal_preimage {b : Ordinal.{0}} (h : b < limitOrdinal)
    (hp : ∃ e : Ordinal.{0}, b = ω ^ e) : ∃ a < endpoint, collapse a = b := by
  by_cases low : b ≤ ω
  · obtain ⟨e,rfl⟩ := hp
    by_cases he : e = 0
    · subst e; exact ⟨0,mul_pos (opow_pos _ (Omega_pos goodOmega_omegaOne)) omega0_pos,by simp [collapse_zero]⟩
    · have hω : ω ≤ ω^e := by simpa using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 (pos_iff_ne_zero.2 he))
      obtain hω := le_antisymm low hω
      refine ⟨1,?_,?_⟩
      · exact (one_lt_Omega goodOmega_omegaOne).trans_le
          ((show big ≤ weight by simpa only [weight,pow_one] using (pow_lt_W goodOmega_omegaOne 1).le).trans
          (le_mul_left weight omega0_pos))
      · simpa only [Nat.cast_one,opow_one,hω] using (collapse_nat 1)
  let S : Set Ordinal.{0} := {a | a ≤ endpoint ∧ affordable a b ∧ b ≤ collapse a}
  have hm : sInf S ∈ S := csInf_mem ⟨endpoint,le_rfl,affordable_endpoint (lt_of_not_ge low),collapse_endpoint ▸ h.le⟩
  obtain ⟨he,ha,hb⟩ := hm
  have hc : b ∈ candidates collapse (sInf S) := by
    refine ⟨h.trans top_lt_big,hp,ha,fun z hz hz' => ?_⟩
    by_contra! hn
    exact hz.not_ge (csInf_le' (s := S) ⟨hz.le.trans he,hz',hn⟩)
  have eq := le_antisymm ((collapse_isLeast he).2 hc) hb
  exact ⟨_,he.lt_of_ne (fun e => h.ne (eq.symm.trans ((congrArg collapse e).trans collapse_endpoint))),eq⟩

theorem pack_digs (n : ℕ) {x : Ordinal.{0}} (hx : x < big^(n+1)) :
    pack (digs big n x ++ [dig big 0 x]) = x := by
  induction n generalizing x with
  | zero => simp [digs,pack,dig_zero,mod_eq_of_lt (by simpa using hx)]
  | succ n ih =>
    have hmod := mod_lt x (pow_ne_zero' goodOmega_omegaOne (n+1))
    have hd := digs_congr (Ω := big) (n := n) (x := x % big^(n+1)) (y := x)
      (fun j _ hj => dig_mod (by omega) x)
    have hr := ih hmod
    rw [hd,dig_mod (show 0 < n+1 by omega)] at hr
    simp only [digs,List.cons_append,pack,List.length_append,digs_length,List.length_singleton,
      dig_of_lt_succ hx,hr,div_add_mod]

theorem exists_normal_name {a : Ordinal.{0}} (ha : a < limitOrdinal) :
    ∃ t : VT, Normal t ∧ raw t = a := by
  classical
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases hz : a=0
    · subst a; exact ⟨.zero,by rw [Normal]; trivial,by rw [raw]⟩
    by_cases hp : ∃ e : Ordinal.{0}, a=ω^e
    · obtain ⟨v,hv,hval⟩ := principal_preimage ha hp
      obtain ⟨q,r,hr,rfl⟩ := exists_decomp goodOmega_omegaOne hv
      obtain ⟨d,hd⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne hr
      have hc := (collapse_isLeast hv.le).1.2.2.1
      rw [hval] at hc
      have digit (j : ℕ) : dig big j r < a := by simpa only [dig_W_mul_add] using (hc.2.2.2 j).1
      have name (j : ℕ) := ih _ (digit j) ((digit j).trans ha)
      have spec (v : {v // v ∈ digs big d r}) :
          ∃ t : VT, Normal t ∧ raw t = v.val := by
        obtain ⟨j,_,_,e⟩ := mem_digs v.property
        exact ih _ (e ▸ digit j) (e ▸ (digit j).trans ha)
      change ∃ t, Normal t ∧ raw t = a
      let coeff := fun v : {v // v ∈ digs big d r} => (spec v).choose
      let coeffs := (digs big d r).attach.map coeff
      have hmap : coeffs.map raw = digs big d r := by
        simp only [coeffs,List.map_map]
        exact (List.map_congr_left (fun v _ => (spec v).choose_spec.2)).trans (List.attach_map_subtype_val _)
      obtain ⟨g,hg,eg⟩ := name 0
      refine ⟨.phi q coeffs g,?_,?_⟩
      · rw [Normal]
        exact ⟨fun t ht => by obtain ⟨v,_,rfl⟩ := List.mem_map.1 ht; exact (spec v).choose_spec.1,hg⟩
      · rw [raw,hmap,eg,pack_digs d hd,hval]
    · let p := ω ^ log ω a
      have hle : p ≤ a := opow_log_le_self _ hz
      have hlt := hle.lt_of_ne (fun h => hp ⟨_,h.symm⟩)
      have hr := sub_omega0_opow_log_lt hz
      obtain ⟨t,ht,he⟩ := ih _ hlt (hlt.trans ha)
      obtain ⟨u,hu,hf⟩ := ih _ hr (hr.trans ha)
      obtain ⟨hn,eq,_⟩ := plus_spec ht hu
      exact ⟨_,hn,eq.trans (by rw [he,hf]; exact Ordinal.add_sub_cancel_of_le hle)⟩

end
end TreeLean.FDW.Codes
