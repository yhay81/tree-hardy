import TreeLean.C.SumExpansion

namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel SumExpansion Ordinal

/-- The low coordinate of a marked tree has rank at most θ once the
eighth tree fixes which forests can occur. -/
abbrev forestBase := pre α θ
noncomputable abbrev forestCeiling := (fghS canFS forestBase)^[6] 6

theorem forestBase_nf : NF forestBase := by
  exact NF_pre (leafIndex_nf 3) rfl (leafIndex_nf 0) (leaf_lt (by decide : 0 < 3)).le

theorem forestBase_repr : forestBase.repr = α.repr+θ.repr := repr_pre ..

private theorem forest_le_base : forestBase.repr ≤ sumBase.repr := by
  rw [forestBase_repr,sumBase_repr]
  exact (add_le_add_iff_left _).mpr (le_add_right le_rfl)

private theorem norm_above {t : VT} (ht : NF t) (hb : t.repr < fourIndex.repr)
    (lo : forestBase.repr < t.repr) : 18 ≤ ts t := by
  by_contra! h
  have a : α.repr ≤ t.repr := (le_add_right le_rfl).trans (forestBase_repr ▸ lo.le)
  obtain ⟨r,nr,vr,wr⟩ := principal_window (by rw [leafIndex_repr]; exact levelBase_eps 0 _)
    (by rw [leafIndex_repr]; exact lb_pos ..) (high_principal 3 17 (by decide) (by omega))
    _ ht hb (by omega) a
  rw [leafIndex_norm] at wr
  rw [forestBase_repr,vr] at lo
  have low := (add_lt_add_iff_left _).mp lo
  rcases zero_or_one_of_norm_le_three nr (by omega) with rfl | rfl
  · rw [repr_zero] at low; exact zero_le.not_gt low
  · rw [repr_one1] at low; exact (one_lt_of_fix θfix).le.not_gt low

theorem forest_le_ceiling : forestCeiling ≤ sumCeiling := by
  let f := fghS canFS forestBase
  let g := fghS canFS sumBase
  have access (x : ℕ) (hx : 6 ≤ x) : f x ≤ g x := by
    apply canonical_access_interval _ forestBase_nf _ (by omega) _ sumBase_nf forest_le_base
    intro t nt lo hi
    have := norm_above nt (hi.trans_lt (sumBase_lt_sum.trans sum_lt_four)) lo
    have w : ts forestBase = 20 := by rw [forestBase,ts_pre,leafIndex_norm,leafIndex_norm]
    omega
  have bounds (j : ℕ) : f^[j] 6 ≤ g^[j] 6 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hx : 6 ≤ f^[j] 6 := canonical_iter_mono (canonical_infl _ forestBase_nf) (by decide : 2 ≤ 6) (Nat.zero_le j)
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (access _ hx).trans (canonical_input_mono _ sumBase_nf (by omega) ih)
  exact bounds 6

theorem three_six_le_forest : (fghS canFS α)^[6] 6 ≤ forestCeiling := by
  have hn := nf_succ_phi (leafIndex_nf 3) rfl (repr_phi_pos ..)
  have low : α.succ.repr ≤ forestBase.repr := by
    rw [VT.succ,repr_add,repr_one1,forestBase_repr]
    exact (add_le_add_iff_left _).2 (one_lt_of_fix θfix).le
  have h := canonical_access_interval _ hn 6 (by decide) _ forestBase_nf low (by
    intro t nt lo hi
    have size : 16 ≤ ts t := by
      by_contra! w
      have lt := below_of_norm 3 t nt ((hi.trans forest_le_base).trans_lt (sumBase_lt_sum.trans sum_lt_four)) w
      rw [VT.succ,repr_add,repr_one1] at lo; exact lt.not_ge ((le_add_right le_rfl).trans lo.le)
    rw [ts_succ_eq,leafIndex_norm]; omega)
  rw [fghS_succ canFS rfl rfl] at h
  exact h.trans (canonical_iter_mono (canonical_infl _ forestBase_nf) (by decide : 2 ≤ 6) (by decide : 1 ≤ 6))

theorem three_twice_lt_forest : (fghS canFS α)^[2] 6 < forestCeiling := by
  let F := fghS canFS α
  have inc := canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6)
  have hx : 6 ≤ F^[2] 6 := inc (by decide : 0 ≤ 2)
  have gain : F^[2] 6 < F^[3] 6 := canonical_infl _ (leafIndex_nf 3) _ (by omega)
  exact gain.trans_le ((inc (by decide : 3 ≤ 6)).trans three_six_le_forest)

/-- The small-class prefix and first product update together cost eight
applications at the high coordinate, followed by just one forest call. -/
noncomputable abbrev forestBound := fghS canFS forestBase ((fghS canFS α)^[8] 6)

theorem three_six_lt_forest_bound : (fghS canFS α)^[6] 6 < forestBound := by
  have mono := canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6)
  have base : 6 ≤ (fghS canFS α)^[8] 6 := mono (by decide : 0 ≤ 8)
  exact (mono (by decide : 6 ≤ 8)).trans_lt (canonical_infl _ forestBase_nf ((fghS canFS α)^[8] 6) (by omega))

theorem three_twice_lt_six : (fghS canFS α)^[2] 6 < (fghS canFS α)^[6] 6 := by
  have mono := canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6)
  have base : 6 ≤ (fghS canFS α)^[2] 6 := mono (by decide : 0 ≤ 2)
  have gain : (fghS canFS α)^[2] 6 < (fghS canFS α)^[3] 6 := canonical_infl _ (leafIndex_nf 3) _ (by omega)
  exact gain.trans_le (mono (by decide : 3 ≤ 6))

theorem three_twice_lt_forest_bound : (fghS canFS α)^[2] 6 < forestBound :=
  three_twice_lt_six.trans three_six_lt_forest_bound

noncomputable abbrev threeSuccessor (x : ℕ) := (fghS canFS α)^[x] x
noncomputable abbrev nestedSix := threeSuccessor^[6] 6

theorem threeSuccessor_eq : fghS canFS α.succ = threeSuccessor :=
  funext (fun x => fghS_succ canFS rfl rfl x)

theorem eight_le_two_rounds : (fghS canFS α)^[8] 6 ≤ threeSuccessor^[2] 6 := by
  have six : 6 ≤ threeSuccessor 6 :=
    canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 0 ≤ 6)
  change (fghS canFS α)^[2] (threeSuccessor 6) ≤ (fghS canFS α)^[threeSuccessor 6] (threeSuccessor 6)
  exact canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by omega) (by omega)

theorem threeSuccessor_grow (x) (hx : 2 ≤ x) : x+1 ≤ threeSuccessor x :=
  (canonical_infl _ (leafIndex_nf 3) _ hx).trans (canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) hx (by omega : 1 ≤ x))

theorem unmarked_bound_le_nested : fghS canFS α.succ ((fghS canFS α)^[8] 6) ≤ nestedSix := by
  have base : 6 ≤ (fghS canFS α)^[8] 6 :=
    canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 0 ≤ 8)
  have h := canonical_input_mono _ (nf_succ_phi (leafIndex_nf 3) rfl (repr_phi_pos ..)) (by omega) eight_le_two_rounds
  rw [threeSuccessor_eq] at h ⊢
  exact h.trans (canonical_iter_mono threeSuccessor_grow (by decide : 2 ≤ 6) (by decide : 3 ≤ 6))

theorem nested_six_le_at_index {v : VT} (nv : NF v)
    (ord : (pre α (cpy VT.one 2)).repr ≤ v.repr) (upper : v.repr < fourIndex.repr) :
    nestedSix ≤ fghS canFS v 6 := by
  let t := pre α (cpy VT.one 2)
  have nt : NF t := NF_pre (leafIndex_nf 3) rfl (NF_cpy NF_one1 rfl 2)
    ((lead_le _).trans (by rw [repr_cpy,repr_one1,one_mul,leafIndex_repr]; exact (natCast_lt_omega0 2).le.trans (omega_le_of_eps (levelBase_eps 0 _))))
  have access := canonical_access_interval _ nt 6 (by decide) _ nv ord (by
    intro u nu lo hi
    have norm : 16 ≤ ts u := by
      by_contra! h
      have lt := below_of_norm 3 u nu (hi.trans_lt upper) h
      rw [show t.repr = _ from repr_pre α _] at lo
      exact lt.not_ge ((le_add_right le_rfl).trans lo.le)
    rw [show ts t = _ from ts_pre α _,leafIndex_norm,ts_cpy_one]; omega)
  have pred : fghS canFS (pre α (cpy VT.one 1)) = threeSuccessor := funext (fun x => fghS_succ canFS rfl rfl x)
  have val : fghS canFS t 6 = nestedSix :=
    (fghS_succ canFS rfl rfl 6).trans (congrArg (fun f : ℕ → ℕ => f^[6] 6) pred)
  exact val ▸ access

theorem nested_six_le_forest_one : nestedSix ≤ fghS canFS forestBase 6 := by
  apply nested_six_le_at_index forestBase_nf _ (forest_le_base.trans_lt (sumBase_lt_sum.trans sum_lt_four))
  rw [repr_pre,forestBase_repr,repr_cpy,repr_one1,one_mul]
  exact (add_le_add_iff_left _).mpr ((natCast_lt_omega0 2).le.trans (omega_le_of_eps θfix))

abbrev flatIndex := pre α omegaIndex
noncomputable abbrev flatBound := fghS canFS flatIndex ((fghS canFS α)^[8] 6)

theorem omega_nf : NF omegaIndex :=
  NF_ph.2 ⟨NF_one1,by simpa [repr_one1,levelBase] using one_lt_omega0⟩

theorem flat_nf : NF flatIndex := NF_pre (leafIndex_nf 3) rfl omega_nf
  ((lead_le _).trans (by rw [repr_omegaIndex,leafIndex_repr]; exact omega_le_of_eps (levelBase_eps 0 _)))

theorem flat_index_le_forest : flatIndex.repr ≤ forestBase.repr := by
  rw [repr_pre,forestBase_repr,repr_omegaIndex]
  exact (add_le_add_iff_left _).2 (omega_le_of_eps θfix)

theorem nested_six_le_flat : nestedSix ≤ fghS canFS flatIndex 6 := by
  apply nested_six_le_at_index flat_nf _ ((flat_index_le_forest.trans forest_le_base).trans_lt (sumBase_lt_sum.trans sum_lt_four))
  rw [repr_pre,show flatIndex.repr = _ from repr_pre α _,repr_omegaIndex,repr_cpy,repr_one1,one_mul]
  exact (add_le_add_iff_left _).2 (natCast_lt_omega0 2).le

theorem six_le_eight_iterates : 6 ≤ (fghS canFS α)^[8] 6 :=
  canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 0 ≤ 8)

theorem nested_six_le_flat_bound : nestedSix ≤ flatBound :=
  nested_six_le_flat.trans (canonical_input_mono _ flat_nf (by decide) six_le_eight_iterates)

theorem flat_bound_le_two : flatBound ≤ (fghS canFS flatIndex)^[2] 6 := by
  have seed := eight_le_two_rounds.trans ((canonical_iter_mono threeSuccessor_grow (by decide : 2 ≤ 6)
    (by decide : 2 ≤ 6)).trans nested_six_le_flat)
  exact canonical_input_mono _ flat_nf (by have := six_le_eight_iterates; omega) seed

theorem nested_six_le_forest_bound : nestedSix ≤ forestBound := by
  have base : 6 ≤ (fghS canFS α)^[8] 6 :=
    canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 0 ≤ 8)
  exact nested_six_le_forest_one.trans (canonical_input_mono _ forestBase_nf (by decide : 2 ≤ 6) base)

theorem forest_bound_le_two : forestBound ≤ (fghS canFS forestBase)^[2] 6 := by
  have h := eight_le_two_rounds.trans ((canonical_iter_mono threeSuccessor_grow (by decide : 2 ≤ 6)
    (by decide : 2 ≤ 6)).trans nested_six_le_forest_one)
  have base : 6 ≤ (fghS canFS α)^[8] 6 :=
    canonical_iter_mono (canonical_infl _ (leafIndex_nf 3)) (by decide : 2 ≤ 6) (by decide : 0 ≤ 8)
  exact canonical_input_mono _ forestBase_nf (by omega) h

theorem forest_bound_le_ceiling : forestBound ≤ forestCeiling :=
  forest_bound_le_two.trans (canonical_iter_mono (canonical_infl _ forestBase_nf) (by decide : 2 ≤ 6) (by decide : 2 ≤ 6))

end TreeLean.GapOne
