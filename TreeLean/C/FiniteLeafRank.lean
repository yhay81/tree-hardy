import TreeLean.C.LayerLength

/-! A variadic tree order with only finitely many nullary labels has a finite
last argument. In this case the argument already lies strictly below the
Veblen value, so the successor used for general tree names can be omitted. -/

open Ordinal Classical
namespace TreeLean.C.FiniteLeaf
noncomputable section

def compact (m : ℕ) (xs : List Ordinal.{0}) : Prop :=
  0 < m ∧ xs.length ≤ 1 ∧ naddL xs < ω

def treeRank (m : ℕ) (xs : List Ordinal.{0}) : Ordinal.{0} :=
  if compact m xs then levelBase m (naddL xs) else oT m xs

private theorem nil_args {xs : List Ordinal.{0}} (hs : xs.length ≤ 1) : xs.drop 1 = [] :=
  List.length_eq_zero_iff.mp (by simp; omega)

theorem rank_le (m xs) : treeRank m xs ≤ oT m xs := by
  rw [treeRank]; split_ifs with h
  · rw [oT,nil_args h.2.1]; simp only [List.reverse_nil,Phi]
    exact (nf_levelBase m).1.strictMono.monotone (le_add_right le_rfl)
  · rfl

private theorem below_rank {m xs x} (hx : x ∈ xs) : x < treeRank m xs := by
  rw [treeRank]; split_ifs with h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
    exact ((le_naddL hx).trans_lt h.2.2).trans_le (omega_le_of_eps (levelBase_eps m _))
  · exact lt_oT hx

private theorem rank_fix {m xs} (h : 0 < m ∨ ∃ a ∈ xs.drop 1, a ≠ 0) :
    ω ^ treeRank m xs = treeRank m xs := by
  rw [treeRank]; split_ifs with hc
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.1.ne'; exact levelBase_eps m _
  · exact oT_fix h

private theorem rank_head (m : ℕ) {x y : Ordinal.{0}} (xs) (h : x < y) :
    treeRank m (x::xs) < treeRank m (y::xs) := by
  by_cases hc : compact m (y::xs)
  · have hxy : naddL (x::xs) < naddL (y::xs) := nadd_lt_left h
    have hc' : compact m (x::xs) := ⟨hc.1,hc.2.1,hxy.trans hc.2.2⟩
    simpa only [treeRank,if_pos hc,if_pos hc'] using (nf_levelBase m).1.strictMono hxy
  · rw [show treeRank m (y::xs) = oT m (y::xs) by simp [treeRank,hc]]
    exact (rank_le ..).trans_lt (oT_lt_head m xs h)

private theorem rank_mid (m : ℕ) {A A' B : List Ordinal.{0}} {a' a : Ordinal.{0}}
    (hl : A'.length = A.length) (hA : A ≠ []) (h : a' < a)
    (hb : ∀ x ∈ A' ++ a' :: B, x < treeRank m (A ++ a :: B)) :
    treeRank m (A' ++ a' :: B) < treeRank m (A ++ a :: B) := by
  have hc : ¬compact m (A ++ a :: B) := by
    intro hh; have := hh.2.1; have := List.length_pos_iff.mpr hA; simp at *; omega
  rw [show treeRank m (A ++ a :: B) = oT m (A ++ a :: B) by simp [treeRank,hc]] at hb ⊢
  exact (rank_le ..).trans_lt (oT_lt_mid m hl hA h hb)

private theorem rank_cross {m' m : ℕ} (hm : m' < m) {xs' xs}
    (h : ∀ x ∈ xs', x < treeRank m xs) : treeRank m' xs' < treeRank m xs := by
  apply (rank_le ..).trans_lt
  rw [treeRank] at h ⊢
  split_ifs at h ⊢ with hc
  · have hf := rank_fix (xs := xs) (Or.inl (show 0 < m by omega))
    rw [treeRank,if_pos hc] at hf
    exact Phi_lt_of_fp _ (nf_levelBase m') (lift_fix_of_lt hm _ _) (fun _ hx =>
      h _ (List.mem_of_mem_drop (List.mem_reverse.mp hx))) (succ_lt_fix hf (naddL_lt_fix hf h))
  · exact oT_lt_cross hm h

mutual
  def rank : Nm → Ordinal.{0}
    | .sumL xs => naddL (ranks xs)
    | .prodL xs => ω ^ naddL ((ranks xs).map fun a => ω ^ a)
    | .tree v xs => treeRank v.card (ranks xs)
  def ranks : List Nm → List Ordinal.{0}
    | [] => []
    | x::xs => rank x :: ranks xs
end

theorem ranks_eq (xs : List Nm) : ranks xs = xs.map rank := by
  induction xs <;> simp_all [ranks]

theorem ranks_set (xs : List Nm) (i : ℕ) (y : Nm) : ranks (xs.set i y) = (ranks xs).set i (rank y) := by
  simp [ranks_eq,List.map_set]

theorem ranks_ofFn {n : ℕ} (f : Fin n → Nm) : ranks (List.ofFn f) = List.ofFn (fun i => rank (f i)) := by
  simp [ranks_eq,List.map_ofFn,Function.comp_def]

theorem rank_tree (v xs) : rank (.tree v xs) = treeRank v.card (ranks xs) := by rw [rank]
theorem rank_sum (xs) : rank (.sumL xs) = naddL (ranks xs) := by rw [rank]
theorem rank_prod (xs) : rank (.prodL xs) = ω ^ naddL ((ranks xs).map fun a => ω^a) := by rw [rank]
theorem treeRank_zero (xs) : treeRank 0 xs = oT 0 xs := by simp [treeRank,compact]

theorem finite_outer {x : Ordinal.{0}} (hx : x < ω) : treeRank 1 [x] = levelBase 1 x := by
  simp [treeRank,compact,naddL,nadd_zero,hx]

theorem rank_word (A) : rank (wordN A) = treeRank 0 [1,rank A] := by
  simp [wordN,rank,ranks,naddL]

theorem fixed_lt {V : Finset ℕ} (hj : j < Ys.length) (hF : rank F' < rank (Ys.getD j default))
    (hZ : ∀ i, i < j → rank (Z' i) < rank (.tree V Ys)) :
    rank (.tree V (YsF Ys j F' Z')) < rank (.tree V Ys) := by
  rw [rank_tree, rank_tree]
  rw [List.getD_eq_getElem _ _ hj] at hF
  have hFj : rank F' < (ranks Ys)[j]'(by rw [ranks_eq]; simpa using hj) := by simpa [ranks_eq] using hF
  unfold YsF
  split_ifs with h0
  · subst h0
    obtain ⟨Y0, Ys, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hj)
    simp only [List.set_cons_zero, ranks]
    exact rank_head _ _ (by simpa [ranks] using hFj)
  · set m := V.card
    set l := ranks Ys
    have hjl : j < l.length := by simp [l, ranks_eq, hj]
    have hR : ω ^ treeRank m l = treeRank m l := by
      refine rank_fix (Or.inr ⟨l[j], ?_, (zero_le.trans_lt hFj).ne'⟩)
      rw [List.mem_iff_getElem]
      exact ⟨j - 1, by simp; omega, by simp [show j - 1 + 1 = j by omega]⟩
    have hlt : ∀ a ∈ l, a < treeRank m l := fun a ha => below_rank ha
    have hnew : rank (newL Ys j Z') < treeRank m l := by
      rw [newL, rank_sum]
      refine naddL_lt_fix hR fun a ha => ?_
      simp only [ranks, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [List.getD_eq_getElem _ _ (by omega)]
        exact hlt _ (by simp only [l, ranks_eq]; exact List.mem_map_of_mem (List.getElem_mem _))
      · rw [rank_sum]
        refine naddL_lt_fix hR fun a ha => ?_
        rw [ranks_ofFn] at ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
        rw [rank_prod]
        refine opow_lt_fix hR (naddL_lt_fix hR fun b hb => ?_)
        simp only [ranks, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hb
        rcases hb with rfl | rfl
        · refine opow_lt_fix hR ?_
          rw [List.getD_eq_getElem _ _ hj]; exact hlt _ (by simp only [l, ranks_eq]; exact List.mem_map_of_mem (List.getElem_mem _))
        · exact opow_lt_fix hR (by have := hZ i i.2; rwa [rank_tree] at this)
    have e1 : ranks ((Ys.set j F').set (j - 1) (newL Ys j Z')) =
        (l.take j).set (j - 1) (rank (newL Ys j Z')) ++ rank F' :: l.drop (j + 1) := by
      rw [ranks_set, ranks_set]
      exact list_set_split l j (j - 1) hjl (by omega) _ _
    rw [e1]
    conv_rhs => rw [list_split l j hjl]
    have hne : l.take j ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [List.length_take, Nat.min_eq_left hjl.le, List.length_nil] at this
      exact h0 this
    refine rank_mid m (List.length_set ..) hne hFj fun x hx => ?_
    rw [← list_split l j hjl]
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hlt x (List.mem_of_mem_take hx)
      · exact hnew
    · exact hFj.trans (hlt _ (List.getElem_mem _))
    · exact hlt x (List.mem_of_mem_drop hx)

theorem var_lt {a : ℕ} {V : Finset ℕ} (ha : a ∈ V) (hZ : ∀ i, i < zs.length → rank (Z' i) < rank (.tree V Ys)) :
    rank (.tree (V.erase a) (YsV Ys zs Z')) < rank (.tree V Ys) := by
  rw [rank_tree, rank_tree]
  set R := treeRank V.card (ranks Ys)
  have hpos : 0 < V.card := Finset.card_pos.2 ⟨a, ha⟩
  have hR : ω ^ R = R := rank_fix (Or.inl hpos)
  have hZ' : ∀ i, i < zs.length → rank (Z' i) < R := fun i hi => by
    have := hZ i hi; rwa [rank_tree] at this
  have hget : ∀ p, rank (Ys.getD p default) < R := by
    intro p
    by_cases hp : p < Ys.length
    · rw [List.getD_eq_getElem _ _ hp]
      exact below_rank (by rw [ranks_eq]; exact List.mem_map_of_mem (List.getElem_mem _))
    · rw [List.getD_eq_default _ _ (by omega)]
      show rank (.sumL []) < R
      rw [rank_sum]; simp only [ranks, naddL]
      exact zero_le.trans_lt (one_lt_of_fix hR)
  refine rank_cross (Finset.card_erase_lt_of_mem ha) fun x hx => ?_
  rw [ranks_eq, List.mem_map] at hx
  obtain ⟨Y, hY, rfl⟩ := hx
  rw [YsV, List.mem_ofFn] at hY
  obtain ⟨p, rfl⟩ := hY
  split_ifs with hp
  · rw [rank_sum]
    refine naddL_lt_fix hR fun b hb => ?_
    simp only [ranks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hget p
    · rw [Lp, rank_prod]
      refine opow_lt_fix hR (naddL_lt_fix hR fun c hc => ?_)
      rw [ranks_ofFn, List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hd
      refine opow_lt_fix hR ?_
      rw [rank_word]
      refine rank_cross hpos fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact one_lt_of_fix hR
      · exact hZ' k (by have := k.2; omega)
  · exact hget p

theorem rules : ResidualRules (fun X Y => rank X < rank Y) where
  var := var_lt
  fix := fixed_lt
  sum := by
    intro xs i Y hi h
    simp only [rank_sum,ranks_set]
    apply naddL_set_lt _ i (by simpa [ranks_eq])
    simpa [ranks_eq] using h
  prod := by
    intro xs Y h
    simp only [rank_sum,rank_prod,ranks_ofFn]
    apply naddL_lt_opow
    intro a ha; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    simp only [rank_prod,ranks_set,List.map_set]
    apply (opow_lt_opow_iff_right one_lt_omega0).2
    apply naddL_set_lt _ i (by simp [ranks_eq])
    rw [List.getElem_map]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (by simpa [ranks_eq] using h i i.isLt)

theorem hasForm (s : ℕ) (Y : Nm) (hw : OneLabel.nameSize Y ≤ s) : HasForm (rank Y) (formBudget s) := by
  apply name_hasForm_with rank (by simp [rank_sum,ranks_eq]) (by simp [rank_prod,ranks_eq]) _ s Y hw
  intro V ys
  rw [rank_tree,← ranks_eq]
  refine ⟨fun _ h => below_rank h,?_⟩
  by_cases h : compact V.card (ranks ys)
  · exact ⟨_,Or.inl rfl,by simp [treeRank,h,nil_args h.2.1,Phi]⟩
  · exact ⟨_,Or.inr rfl,by simp [treeRank,h,oT]⟩

end
end TreeLean.C.FiniteLeaf
