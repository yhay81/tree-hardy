import TreeLean.C.CanonicalShiftThree

/-! # The last threshold comparison at two labels

After two distinct singleton trees, all remaining vertices have one colour.
The one-colour length bound already fits within three of the seven iterations.
Only a two-vertex second tree can witness the remaining strict inequality.
-/
open Ordinal
namespace TreeLean.GapOne
open OrdinaryDiagonal C C.FiniteLabel

private theorem restore_mono (a b c : Fin 3) (hc : ∀ d, d ≠ a → d ≠ b → d = c) :
    ∀ t : T (Fin 3), ¬ T.Emb (T.leaf a) t → ¬ T.Emb (T.leaf b) t →
      T.map (fun _ : Fin 1 => c) (T.map (fun _ => (0 : Fin 1)) t) = t
  | .node d cs, ha, hb => by
    simp only [T.map_node,List.map_map]
    congr 1
    · exact (hc d (T.ne_root ha) (T.ne_root hb)).symm
    · conv_rhs => rw [← List.map_id cs]
      exact List.map_congr_left (fun v hv => restore_mono a b c hc v (T.ne_child ha hv) (T.ne_child hb hv))
termination_by t _ _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hv; simp_wf; omega

private theorem mono_tail {a b : Fin 3} (hab : a ≠ b) {xs : List (T (Fin 3))}
    (hs : Bad (T.leaf a :: T.leaf b :: xs)) :
    ∃ ys : List (T (Fin 1)), BadWL 2 ys ∧ ys.length = xs.length := by
  let erase := fun _ : Fin 3 => (0 : Fin 1)
  obtain ⟨c,hc⟩ : ∃ c : Fin 3, ∀ d : Fin 3, d ≠ a → d ≠ b → d = c := by
    have H : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, ∀ d : Fin 3, d ≠ a → d ≠ b → d = c := by decide
    exact H a b hab
  have bad : BadR T.Emb (T.leaf a :: T.leaf b :: xs) := fun i j hij hj => hs.no_emb i j hj hij
  obtain ⟨ha,rest⟩ := badR_cons.mp bad
  obtain ⟨hb,_⟩ := badR_cons.mp rest
  refine ⟨xs.map (T.map erase),⟨?_,?_⟩,by simp⟩
  · intro i hi
    have hi' : i < xs.length := by simpa using hi
    have hs' := hs.size_le (i+2) (by simp; omega)
    simpa only [List.getElem_cons_succ,List.getElem_map,size_map] using hs'
  · intro i j hj hij he
    have hj' : j < xs.length := by simpa using hj
    have hm := emb_map (fun _ => c) he
    simp only [List.getElem_map] at hm
    have hrest {v} (hv : v ∈ xs) := restore_mono a b c hc v (ha _ (List.mem_cons_of_mem _ hv)) (hb _ hv)
    rw [hrest (List.getElem_mem (hij.trans hj')),hrest (List.getElem_mem hj')] at hm
    exact (badR_cons.mp rest).2 i j hij hj' hm

/-- Both maximizers at input seven already fit the norm budgets at six. -/
theorem two_input_six_value :
    fghS canFS (levelIndex 2) 6 = (fghS canFS (ph 1 (th 1).succ))^[6] 6 := by
  have same (t v : VT) (hp : 0 < t.repr) (he : canFS t 7 = v) (hs : ts v ≤ ts t + 6) :
      canFS t 6 = v := by
    obtain ⟨hn,_,hv,_⟩ := canFS_spec hp 7
    rw [he] at hn hv
    apply NF_unique (canFS_spec hp 6).1 hn
    exact le_antisymm (he ▸ canFS_mono hp (by decide : 6 ≤ 7)) ((canFS_spec hp 6).2.2.2 _ hn hs hv)
  have hp : 0 < (levelIndex 2).repr := by rw [levelIndex_repr]; exact lb_pos ..
  have h₁ := same _ _ hp (canonical_first_step_five 1) (by rw [cap_norm,levelIndex_norm])
  have h₂ := same _ _ (cap_pos 1 0) small_shift_five_targets.1 (by norm_num [ts_succ_eq,ph,th,ts_phi,ts_zero',cap_norm])
  rw [fghS_lim canFS rfl rfl _ (canFS_spec hp 6).2.2.1,h₁,
      fghS_lim canFS rfl rfl _ (canFS_spec (cap_pos 1 0) 6).2.2.1,h₂,fghS_succ canFS rfl rfl]
  change (fghS canFS (VT.add _ VT.one).predT)^[6] 6 = _
  rw [predT_add]; rfl

/-- On input six the successor of the smaller index is affordable throughout
the interval. Thus one outer evaluation includes six inner iterations. -/
theorem inner_six_le_outer :
    (fghS canFS (w0 1))^[6] 6 ≤ fghS canFS (ph 1 (th 1).succ) 6 := by
  let p := w0 1
  let q := ph 1 (th 1).succ
  have hp : NF p := NF_w0 1
  have hε : ω^p.repr = p.repr := by rw [repr_ph]; exact levelBase_eps 0 _
  have hn : NF p.succ := (NF_add_iff ..).2
    ⟨rfl,hp,NF_one1,by simp [VT.one],by
      simpa only [show VT.one.lead = VT.one from rfl,repr_one1] using (one_lt_of_fix hε).le⟩
  obtain ⟨hqs,_,hcap,_⟩ := canFS_spec (cap_pos 1 0) 7
  rw [small_shift_five_targets.1] at hqs hcap
  have hq : NF q := ((NF_add_iff ..).1 hqs).2.1
  have hqc : q.repr < (cap 1 0).repr :=
    (show q.repr ≤ q.succ.repr by rw [VT.succ,repr_add]; exact le_add_right le_rfl).trans_lt hcap
  have hpq : p.repr < q.repr := by
    rw [repr_ph 1 (th 1),repr_ph 1 (th 1).succ,VT.succ,repr_add,repr_one1]
    exact lb_lt (Order.lt_add_one_iff.2 le_rfl)
  have hv : p.succ.repr = p.repr+1 := by rw [VT.succ,repr_add,repr_one1]
  have h := canonical_access_interval p.succ hn 6 (by decide) q hq
    (hv ▸ Order.add_one_le_of_lt hpq) (by
      intro u hu hlo hhi
      have hw : ts p.succ = 14 := by norm_num [p,w0,ph,th,ts_succ_eq,ts_phi,ts_zero']
      rw [hw]
      by_contra! h
      have hpu : p.repr < u.repr := (hv ▸ (le_add_right le_rfl : p.repr ≤ p.repr+1)).trans_lt hlo
      rcases double_chain_window 0 u hu (hhi.trans_lt hqc) (by omega) with hlow | ⟨_,hsize⟩
      · exact hpu.asymm hlow
      · omega)
  rw [fghS_succ canFS (by rfl : p.succ.isZ = false) (by rfl : p.succ.lastS.isOne = true)] at h
  change (fghS canFS (VT.add p VT.one).predT)^[6] 6 ≤ _ at h
  rwa [predT_add] at h

/-- At input six, every infinite index already dominates six finite-level doublings. -/
theorem finite_two_six_le (q : VT) (hn : NF q) (hω : ω ≤ q.repr) :
    (fghS canFS (VT.add VT.one VT.one))^[6] 6 ≤ fghS canFS q 6 := by
  let two := VT.add VT.one VT.one
  let three := VT.add VT.one two
  have hn₂ : NF two := (NF_add_iff ..).2 ⟨rfl,NF_one1,NF_one1,by simp [VT.one],le_rfl⟩
  have hn₃ : NF three := (NF_add_iff ..).2 ⟨rfl,NF_one1,hn₂,by simp [two],le_rfl⟩
  have hrepr : two.repr = 2 := by simp [two,repr_add,repr_one1,one_add_one_eq_two]
  have hh := canonical_access three hn₃ 6 (by decide) (fun t _ _ => (by simp [three,two,ts_add,ts_one] : ts three ≤ 6).trans (by omega))
    q hn (by apply le_trans _ hω; norm_num [three,hrepr,repr_add,repr_one1]; exact (natCast_lt_omega0 3).le)
  rw [fghS_succ canFS (by rfl : three.isZ = false) (by rfl : three.lastS.isOne = true)] at hh
  change (fghS canFS two)^[6] 6 ≤ fghS canFS q 6 at hh
  exact hh

/-- Two initial singletons leave just one colour at offset two. Their complete
length fits within two iterations at the smaller index. -/
theorem two_singletons_lt_two (u : VT) (hn : NF u) (hbase : (levelIndex 1).repr ≤ u.repr)
    {m : ℕ} (hh : SecondBranch 3 m Singleton) : m+2 < (fghS canFS u)^[2] 6 := by
  obtain ⟨a,_,xs,⟨b,rfl⟩,hs,hlen⟩ := hh
  obtain ⟨ys,hy,hylen⟩ := mono_tail (a := a) (b := b) (by
    rintro rfl
    exact (hs.no_emb 0 1 (by simp) (by decide)) (T.emb_leaf_root _ [])) hs
  obtain ⟨M,hM,_,hu⟩ := weak_tree_sandwich 0 2
  have hlen' := hM.2 (show ∃ ws : List (T (Fin 1)), BadWL 2 ws ∧ ws.length = ys.length from ⟨_,hy,rfl⟩)
  let f := fghS canFS u
  let Y := f 6
  let two := VT.add VT.one VT.one
  have hn₂ : NF two := (NF_add_iff ..).2 ⟨rfl,NF_one1,NF_one1,by simp [VT.one],le_rfl⟩
  have he₂ : two.repr = 2 := by simp [two,repr_add,repr_one1,one_add_one_eq_two]
  have hY : 12*(6+3)+518001 ≤ Y :=
    (canonical_twice_of two hn₂ he₂.ge 6 (by decide)).trans
      ((canonical_iter_mono (canonical_infl two hn₂) (by decide : 2 ≤ 6) (by decide : 2 ≤ 6)).trans
        (finite_two_six_le u hn ((levelIndex_omega_le 0).trans hbase)))
  have hgc := Gc_mono_x 7 0 (show 2*(0+4)*2+(10*(0+4)+518000) ≤ Y by omega) (levelBase 1 0)
  have hfg := canonical_Gc_le (levelIndex 1) (levelIndex_nf _) Y (by omega)
  rw [levelIndex_repr] at hfg
  have hreach := canonical_access (levelIndex 1) (levelIndex_nf _) Y (by omega)
    (fun t _ _ => by rw [levelIndex_norm]; omega) u hn hbase
  have hbound : m+2 < f Y := by
    change M ≤ Gc 7 (2*(0+4)*2+(10*(0+4)+518000)) 0 (levelBase 1 0) at hu
    change _ ≤ f Y at hreach
    have := hu.trans hgc
    change 12*(6+3)+518001 ≤ Y at hY
    omega
  exact hbound

theorem two_singletons_lt_inner_two {m : ℕ} (hh : SecondBranch 3 m Singleton) :
    m+2 < (fghS canFS (w0 1))^[2] 6 :=
  two_singletons_lt_two _ (NF_w0 1) (by rw [levelIndex_repr,repr_ph]; exact lb_le zero_le) hh

/-- The singleton branch lies strictly below the lower comparison at input five. -/
theorem two_singletons_lt_input_five {m : ℕ} (hh : SecondBranch 3 m Singleton) :
    m+2 < fghS canFS (levelIndex 2) 5 := by
  let t := levelIndex 1
  let f := fghS canFS t
  have hn := levelIndex_nf 1
  have hnf : NF t.succ := (NF_add_iff ..).2 ⟨rfl,hn,NF_one1,by simp [VT.one],by
    rw [show VT.one.lead = VT.one from rfl,repr_one1,levelIndex_repr]
    exact (one_lt_of_fix (levelBase_eps 0 0)).le⟩
  have hs : t.succ.repr = t.repr+1 := by rw [VT.succ,repr_add,repr_one1]
  have h := canonical_access t.succ hnf 5 (by decide) (fun u hu hlt => by
    have := two_le_ts hu (by rintro rfl; rw [repr_zero] at hlt; exact hlt.not_ge zero_le)
    rw [ts_succ_eq,levelIndex_norm]; omega) (levelIndex 2) (levelIndex_nf _) (by
    rw [hs,levelIndex_repr,levelIndex_repr]; exact Order.add_one_le_of_lt (lb_cross (by decide) (lb_pos ..)))
  rw [fghS_succ canFS (by rfl : t.succ.isZ = false) (by rfl : t.succ.lastS.isOne = true)] at h
  change (fghS canFS (VT.add t VT.one).predT)^[5] 5 ≤ _ at h
  rw [predT_add] at h
  have h6 : 6 ≤ f 5 := canonical_infl t hn 5 (by decide)
  have h1 : f 6 ≤ f (f 5) := canonical_input_mono t hn (by decide) h6
  have h2 : f (f 6) ≤ f (f (f 5)) := canonical_input_mono t hn
    ((by decide : 2 ≤ 7).trans (canonical_infl t hn 6 (by decide))) h1
  exact (two_singletons_lt_two t hn le_rfl hh).trans_le
    (h2.trans ((canonical_iter_mono (canonical_infl t hn) (by decide : 2 ≤ 5) (by decide : 3 ≤ 5)).trans h))

theorem two_singletons_lt_inner_six {m : ℕ} (hh : SecondBranch 3 m Singleton) :
    m+2 < (fghS canFS (w0 1))^[6] 6 :=
  (two_singletons_lt_inner_two hh).trans_le
    (canonical_iter_mono (canonical_infl _ (NF_w0 1)) (by decide : 2 ≤ 6) (by decide : 2 ≤ 6))

theorem two_singletons_lt_shift_four {m : ℕ} (hh : SecondBranch 3 m Singleton) :
    m+2 < fghS canFS (levelIndex 2) 6 := by
  rw [two_input_six_value]
  exact (two_singletons_lt_inner_six hh).trans_le
    (inner_six_le_outer.trans (by
      have hn := (canFS_spec (cap_pos 1 0) 7).1
      rw [small_shift_five_targets.1] at hn
      exact canonical_iter_mono (canonical_infl _ ((NF_add_iff ..).1 hn).2.1) (by decide : 2 ≤ 6) (by decide : 1 ≤ 6)))

theorem two_singletons_lt_shift_five {m : ℕ} (hh : SecondBranch 3 m Singleton) :
    m+2 < fghS canFS (levelIndex 2) 7 :=
  (two_singletons_lt_shift_four hh).trans_le
    (canonical_input_mono _ (levelIndex_nf 2) (by decide : 2 ≤ 6) (by decide : 6 ≤ 7))

theorem two_singletons_le_shift_five {m : ℕ} (hh : SecondBranch 3 m Singleton) :
    m+2 ≤ fghS canFS (levelIndex 2) 7 := (two_singletons_lt_shift_five hh).le

/-- At two remaining colours, the existing first residual for either kind of
chain starts above the iteration index of the shift-five target. -/
theorem two_chain_first_residual (a b : Fin 2) :
    (ph 1 (th 1).succ).repr < C.o (C.FiniteLabel.residual (.node a [T.leaf b])) := by
  have card (i : Fin 2) : ((Finset.range 2).erase i.val).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr i.isLt), Finset.card_range]
  let L := C.FiniteLabel.residual (T.leaf b)
  let W := wordN L
  let B := Nm.sumL [default, .prodL [W]]
  have hL : o L = levelBase 1 1 := by
    change o (C.FiniteLabel.residual (.node b [])) = _
    rw [residual_node, o_tree, card]
    simp [OneLabel.prefixLabels,oL,oT,naddL,Phi]
  have h1 : levelBase 1 0 < o W := (hL ▸ lb_lt (zero_lt_one : (0 : Ordinal.{0}) < 1)).trans
    (o_wordN L ▸ lt_oT (by simp))
  have hP : o W ≤ o (.prodL [W]) := by
    rw [o_prodL]
    simp [oL,naddL,nadd_zero]
    exact (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)
  have hB : levelBase 1 0 < o B := (h1.trans_le hP).trans_le
    (le_naddL (l := oL [default, .prodL [W]]) (by simp [oL]))
  rw [residual_node,o_tree,card]
  change (ph 1 (th 1).succ).repr < oT 1 [o B]
  rw [repr_ph,VT.succ,repr_add,repr_one1,repr_th]
  apply lb_lt
  simpa [oT,naddL,Phi,nadd_zero,Order.succ_eq_add_one] using Order.succ_lt_succ hB

/-- A threshold of two is equivalent to a long tail in one of the two chain branches at TREE(3). -/
theorem sixThreshold_eq_two_iff_chain :
    let m := fghS canFS (levelIndex 2) 7 - 1
    sixThreshold = 2 ↔ SecondBranch 3 m SameChain ∨ SecondBranch 3 m MixedChain := by
  let v := fghS canFS (levelIndex 2) 7
  have hp : 1 ≤ v := by have := canonical_infl _ (levelIndex_nf 2) 7 (by decide); dsimp [v]; omega
  have threshold := sixThreshold_last_comparison
  rw [← small_shift_five_values.1] at threshold
  change sixThreshold = (if v < treeNumber 3 then 2 else 3) at threshold
  change sixThreshold = 2 ↔ SecondBranch 3 (v-1) SameChain ∨ SecondBranch 3 (v-1) MixedChain
  constructor
  · intro h
    have hlt : v < treeNumber 3 := by by_contra! he; simp only [he.not_gt, ite_false] at threshold; omega
    rcases (treeNumber_second_branches 3 (v-1)).1 (by omega) with h | h
    · have := two_singletons_le_shift_five h; change v-1+2 ≤ v at this; omega
    · exact h
  · intro h
    have hlen := (treeNumber_second_branches 3 (v-1)).2 (.inr h)
    simpa only [show v < treeNumber 3 by omega, ite_true] using threshold

end TreeLean.GapOne
