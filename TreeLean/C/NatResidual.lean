import TreeLean.C.Rank
import TreeLean.C.OneLabelResidual
import TreeLean.C.FiniteLabelCap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TreeLean.Spec.Chain

/-!
# B2, upper half, step 1: the first residual of trees with labels in `ℕ`

Trees with natural-number labels live on the carrier `U = T ℕ` itself. Their order `LeN` is
the ordered (Higman) homeomorphic embedding in which labels may increase. It implies the spec
embedding `T.EmbR (· ≤ ·)` (`embR_of_leN`), so a bad sequence for the spec stays bad for `LeN`.

Forbidding `z = node a zs` gives a residual that is an ordinary name, `tree (range a) (YsN …)`.

* A vertex of an avoider with label `b < a` stays variadic, with flat label `b`. Equal labels
  are finer than `≤`, so reflection survives.
* A vertex with label `b ≥ a` cannot host `zs` among its children. As in the variadic case of
  the bounding lemma (`C/BoundVar.lean`), the greedy split turns it into a fixed-arity node with
  fewer than `|zs|` pivots. Its label is a pair: a word of length `b`, which records the label
  for `≤`, and the tuple of words over the residuals of the children of `z`.

When all labels of `z` are at most `M`, the residual's ordinal lies below
`o (tree (range (M+1)) []) = levelBase (M+1) 1` (`nat_residual`). So one forbidden tree drops
the unbounded label set to a finite level.
-/

open Ordinal Classical

namespace TreeLean.C

open TreeLean

noncomputable section

namespace NatRes

/-- Ordered homeomorphic embedding of trees with labels in `ℕ`, labels allowed to increase. -/
inductive LeN : U → U → Prop where
  | sub {s : U} {b : ℕ} {ds : List U} {d : U} : d ∈ ds → LeN s d → LeN s (T.node b ds)
  | node {a b : ℕ} {cs ds : List U} (f : Fin cs.length → Fin ds.length) :
      a ≤ b → StrictMono f → (∀ i, LeN (cs.get i) (ds.get (f i))) →
      LeN (T.node a cs) (T.node b ds)

/-- The ordered embedding is an embedding of the spec. -/
theorem embR_of_leN {s t : U} (h : LeN s t) : T.EmbR (fun a b : ℕ => a ≤ b) s t := by
  induction h with
  | sub hd _ ih => exact T.EmbR.sub hd ih
  | node f hab hf _ ih => exact T.EmbR.root _ _ _ _ f hab hf.injective ih

theorem not_leN_child {z : U} {b : ℕ} {cs : List U} {c : U} (h : ¬ LeN z (T.node b cs))
    (hc : c ∈ cs) : ¬ LeN z c :=
  fun h' => h (LeN.sub hc h')

/-- All labels are at most `M`. -/
inductive LabLe (M : ℕ) : U → Prop where
  | node {a : ℕ} {cs : List U} : a ≤ M → (∀ c ∈ cs, LabLe M c) → LabLe M (T.node a cs)

/-- `Y` and `e` witness that the avoiders of `z` quasi-embed into the name `Y`. -/
structure GoodN (z : U) (Y : Nm) (e : U → U) : Prop where
  mem : ∀ u, ¬ LeN z u → C.mem Y (e u)
  refl : ∀ u u', ¬ LeN z u → ¬ LeN z u' → le Y (e u) (e u') → LeN u u'

theorem HigI.length_le {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : HigI R xs ys) : xs.length ≤ ys.length := by
  induction h with
  | nil => simp
  | keep _ _ ih => simpa using ih
  | skip _ ih => simp; omega

section Res

variable (a : ℕ) (zs : List U) (Z' : ℕ → Nm) (eZ : ℕ → U → U)

/-- `x` lies above the `k`-th child of the forbidden tree. -/
def Qz (k : ℕ) (x : U) : Prop := k < zs.length ∧ LeN (zs.getD k default) x

/-- Labels of the fixed-arity nodes: a word recording the original label, and the words of
the segments between pivots. -/
def YsN : List Nm := List.ofFn fun p : Fin zs.length => .prodL [wordN (.prodL []), Lp Z' p]

/-- The label `b` as a word of length `b`. -/
def unitW (b : ℕ) : U := chain (List.replicate b (T.node 0 []))

/-- The greedy split of the (child, image) pairs against the children of `z`. -/
def spN (L : List (U × U)) : List (U × U) × List ((U × U) × List (U × U)) :=
  sp (fun k q => Qz zs k q.1) 0 L

/-- The label of a converted vertex with original label `b`. -/
def labN (b : ℕ) (S : List (U × U) × List ((U × U) × List (U × U))) : U :=
  T.node 0 [unitW b, T.node 0 (chain (S.1.map fun q => eZ 0 q.1) ::
    S.2.mapIdx fun k q => chain (q.2.map fun q' => eZ (k + 1) q'.1))]

/-- One vertex: label `b`, children `cs`, their images `cs'`. -/
def FN (b : ℕ) (cs cs' : List U) : U :=
  if b < a then T.node 0 (T.node b [] :: cs')
  else T.node ((spN zs (cs.zip cs')).2.length + 1)
    (labN eZ b (spN zs (cs.zip cs')) :: (spN zs (cs.zip cs')).2.map fun q => q.1.2)

/-- The residual map. -/
def eN : U → U
  | T.node b cs => FN a zs eZ b cs (cs.attach.map fun ⟨c, _⟩ => eN c)

theorem eN_node (b : ℕ) (cs : List U) :
    eN a zs eZ (T.node b cs) = FN a zs eZ b cs (cs.map (eN a zs eZ)) := by
  rw [eN]; congr 1
  conv_rhs => rw [← List.attach_map_subtype_val cs]
  rw [List.map_map]; rfl

theorem YsN_length : (YsN zs Z').length = zs.length := by simp [YsN]

variable {a zs Z' eZ}

theorem spN_mem {L : List (U × U)} :
    (∀ q ∈ (spN zs L).1, q ∈ L) ∧ (∀ q ∈ (spN zs L).2, q.1 ∈ L ∧ ∀ q' ∈ q.2, q' ∈ L) := by
  have hr := sp_recon (fun k q => Qz zs k q.1) 0 L
  refine ⟨fun q hq => ?_, fun q hq => ⟨?_, fun q' hq' => ?_⟩⟩
  · rw [hr]; exact List.mem_append_left _ hq
  · rw [hr]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, by simp⟩)
  · rw [hr]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, by simp [hq']⟩)

/-- A vertex with label `b ≥ a` that does not host `zs` has fewer pivots than `z` children. -/
theorem spN_short {b : ℕ} (hab : a ≤ b) {cs : List U} {E : U → U}
    (hz : ¬ LeN (T.node a zs) (T.node b cs)) :
    (spN zs (cs.map fun c => (c, E c))).2.length < zs.length := by
  by_contra hne
  push_neg at hne
  have h := sp_hig (fun k q => Qz zs k q.1) (fun (z : U) (q : U × U) => LeN z q.1) zs
    default (fun k x hx => by unfold Qz at hx; exact hx) 0 (cs.map fun c => (c, E c))
    (by unfold spN at hne; omega)
  rw [List.drop_zero] at h
  have h2 := HigI.map_right (g := Prod.fst) h
  rw [List.map_map] at h2
  simp only [Function.comp_def, List.map_id'] at h2
  obtain ⟨f, hf, hR⟩ := h2.toHig
  exact hz (LeN.node f hab hf hR)

theorem eN_lo {b : ℕ} (hb : b < a) (cs : List U) :
    eN a zs eZ (T.node b cs) = T.node 0 (T.node b [] :: cs.map (eN a zs eZ)) := by
  rw [eN_node, FN, if_pos hb]

theorem eN_hi {b : ℕ} (hb : a ≤ b) (cs : List U) :
    eN a zs eZ (T.node b cs) =
      T.node ((spN zs (cs.map fun c => (c, eN a zs eZ c))).2.length + 1)
        (labN eZ b (spN zs (cs.map fun c => (c, eN a zs eZ c))) ::
          (spN zs (cs.map fun c => (c, eN a zs eZ c))).2.map fun q => q.1.2) := by
  rw [eN_node, FN, if_neg (by omega), zip_map_self]

theorem mem_unitW (b : ℕ) : mem (wordN (.prodL [])) (unitW b) :=
  mem_chain _ _ fun x hx => by rw [List.eq_of_mem_replicate hx]; simp [mem, memP]

theorem le_unitW {b b' : ℕ} (h : le (wordN (.prodL [])) (unitW b) (unitW b')) : b ≤ b' := by
  rw [le_wordN] at h
  have := HigI.length_le (higI_of_le_chain _ _ _ h _ _ rfl rfl)
  simpa using this

/-- **Membership** of the residual map. -/
theorem mem_eN (hZ : ∀ i, i < zs.length → GoodN (zs.getD i default) (Z' i) (eZ i)) :
    ∀ u, ¬ LeN (T.node a zs) u →
      MemT (Finset.range a) (memL (YsN zs Z')) (eN a zs eZ u)
  | T.node b cs, hzu => by
    have hch : ∀ c ∈ cs, MemT (Finset.range a) (memL (YsN zs Z')) (eN a zs eZ c) :=
      fun c hc => mem_eN hZ c (not_leN_child hzu hc)
    by_cases hb : b < a
    · rw [eN_lo hb]
      refine MemT.var (Finset.mem_range.2 hb) fun c' hc' => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      exact hch c hc
    · rw [eN_hi (by omega)]
      set L := cs.map fun c => (c, eN a zs eZ c)
      set S := spN zs L
      have hp : S.2.length < zs.length := spN_short (by omega) hzu
      have hmem := spN_mem (zs := zs) (L := L)
      refine MemT.fix ?_ (by simp) fun c' hc' => ?_
      · rw [memL_iff]
        refine ⟨by rw [YsN_length]; omega, ?_⟩
        simp only [YsN, List.getElem_ofFn]
        rw [labN, mem_prodL_pair]
        refine ⟨mem_unitW b, ?_⟩
        simp only [Lp, mem]
        refine ⟨trivial, (memP_iff _ _).2 ⟨by simp, fun k hk => ?_⟩⟩
        simp only [List.getElem_ofFn]
        rcases k with _ | k
        · simp only [List.getElem_cons_zero]
          refine mem_chain _ _ fun x hx => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hnq := sp_w0 (fun k (q : U × U) => Qz zs k q.1) 0 L q hq
          have h0 : 0 < zs.length := by omega
          exact (hZ 0 h0).mem _ fun hle => hnq ⟨h0, hle⟩
        · simp only [List.getElem_cons_succ, List.getElem_mapIdx]
          have hk' : k < S.2.length := by simpa using hk
          refine mem_chain _ _ fun x hx => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hnq := (sp_prs (fun k (q : U × U) => Qz zs k q.1) 0 L k hk').2 q hq
          have h0 : k + 1 < zs.length := by omega
          refine (hZ (k + 1) h0).mem _ fun hle => hnq ?_
          rw [show 0 + k + 1 = k + 1 by omega]
          exact ⟨h0, hle⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc'
        obtain ⟨hq1, hq2⟩ := mem_pairs (hmem.2 q hq).1
        rw [hq2]; exact hch _ hq1
termination_by u => sizeOf u
decreasing_by exact sizeOf_lt_node hc

theorem eN_kids {u : U} {b : ℕ} {ℓ : U} {ds : List U} (he : eN a zs eZ u = T.node b (ℓ :: ds))
    {d : U} (hd : d ∈ ds) : ∃ b' cs, u = T.node b' cs ∧ ∃ c ∈ cs, d = eN a zs eZ c := by
  obtain ⟨b', cs⟩ := u
  refine ⟨b', cs, rfl, ?_⟩
  by_cases hb : b' < a
  · rw [eN_lo hb] at he
    simp only [T.node.injEq, List.cons.injEq] at he
    obtain ⟨-, -, rfl⟩ := he
    exact List.mem_map.1 hd |>.imp fun c h => ⟨h.1, h.2.symm⟩
  · rw [eN_hi (by omega)] at he
    simp only [T.node.injEq, List.cons.injEq] at he
    obtain ⟨-, -, rfl⟩ := he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
    obtain ⟨hq1, hq2⟩ := mem_pairs ((spN_mem (zs := zs)).2 q hq).1
    exact ⟨_, hq1, hq2⟩

theorem eN_var_inv {u : U} {ℓ : U} {ds : List U} (he : eN a zs eZ u = T.node 0 (ℓ :: ds)) :
    ∃ b cs, u = T.node b cs ∧ ℓ = T.node b [] ∧ ds = cs.map (eN a zs eZ) := by
  obtain ⟨b, cs⟩ := u
  by_cases hb : b < a
  · rw [eN_lo hb] at he
    simp only [T.node.injEq, List.cons.injEq] at he
    obtain ⟨-, rfl, rfl⟩ := he
    exact ⟨b, cs, rfl, rfl, rfl⟩
  · rw [eN_hi (by omega)] at he
    simp only [T.node.injEq] at he
    exact absurd he.1 (by omega)

theorem eN_fix_inv {u : U} {j' : ℕ} {ℓ : U} {ds : List U}
    (he : eN a zs eZ u = T.node (j' + 1) (ℓ :: ds)) :
    ∃ b cs, a ≤ b ∧ u = T.node b cs ∧
      (spN zs (cs.map fun c => (c, eN a zs eZ c))).2.length = j' ∧
      ℓ = labN eZ b (spN zs (cs.map fun c => (c, eN a zs eZ c))) ∧
      ds = (spN zs (cs.map fun c => (c, eN a zs eZ c))).2.map fun q => q.1.2 := by
  obtain ⟨b, cs⟩ := u
  by_cases hb : b < a
  · rw [eN_lo hb] at he
    simp only [T.node.injEq] at he
    exact absurd he.1 (by omega)
  · rw [eN_hi (by omega)] at he
    simp only [T.node.injEq, List.cons.injEq] at he
    obtain ⟨h1, rfl, rfl⟩ := he
    exact ⟨b, cs, by omega, rfl, by omega, rfl, rfl⟩

/-- **Reflection** of the residual map. -/
theorem refl_eN (hZ : ∀ i, i < zs.length → GoodN (zs.getD i default) (Z' i) (eZ i)) :
    ∀ x y, LeT (leL (YsN zs Z')) x y → ∀ u u', ¬ LeN (T.node a zs) u →
      ¬ LeN (T.node a zs) u' → eN a zs eZ u = x → eN a zs eZ u' = y → LeN u u' := by
  intro x y h
  induction h with
  | @sub s b ℓ ds d hd _ ih =>
    intro u u' hzu hzu' hx hy
    obtain ⟨b', cs, rfl, c, hc, rfl⟩ := eN_kids hy hd
    exact LeN.sub hc (ih u c hzu (not_leN_child hzu' hc) hx rfl)
  | @var ℓ cs ds f' hf _ ih =>
    intro u u' hzu hzu' hx hy
    obtain ⟨b, cs0, rfl, rfl, rfl⟩ := eN_var_inv hx
    obtain ⟨b', ds0, rfl, hℓ, rfl⟩ := eN_var_inv hy
    simp only [T.node.injEq] at hℓ
    refine LeN.node (fun i => Fin.cast (by simp) (f' (Fin.cast (by simp) i))) (by omega)
      (fun a b hab => by simpa using hf (by simpa using hab)) fun i => ?_
    exact ih (Fin.cast (by simp) i) _ _ (not_leN_child hzu (List.getElem_mem _))
      (not_leN_child hzu' (List.getElem_mem _)) (by simp) (by simp)
  | @fix j' ℓ ℓ' cs ds hlen hlab _ ih =>
    intro u u' hzu hzu' hx hy
    obtain ⟨b, cs0, -, rfl, hS, rfl, rfl⟩ := eN_fix_inv hx
    obtain ⟨b', ds0, -, rfl, hS', rfl, rfl⟩ := eN_fix_inv hy
    set E := eN a zs eZ
    set L := cs0.map fun c => (c, E c)
    set L' := ds0.map fun c => (c, E c)
    set S := spN zs L
    set S' := spN zs L'
    have hmem := spN_mem (zs := zs) (L := L)
    have hmem' := spN_mem (zs := zs) (L := L')
    obtain ⟨hj, hlab⟩ := (leL_iff _ _ _ _).1 hlab
    have hj' : j' < zs.length := by rwa [YsN_length] at hj
    simp only [YsN, List.getElem_ofFn] at hlab
    rw [labN, labN, le_prodL_pair] at hlab
    obtain ⟨hbb, hlab⟩ := hlab
    rw [Lp, le, leP_iff] at hlab
    obtain ⟨_, _, hc⟩ := hlab
    have hword : ∀ k (hk : k < j' + 1) (w w' : List (U × U)), (∀ q ∈ w, ¬ Qz zs k q.1) →
        (∀ q ∈ w', ¬ Qz zs k q.1) →
        le (wordN (Z' k)) (chain (w.map fun q => eZ k q.1)) (chain (w'.map fun q => eZ k q.1)) →
        HigI (fun q q' : U × U => LeN q.1 q'.1) w w' := by
      intro k hk w w' hw hw' hle
      rw [le_wordN] at hle
      have hk' : k < zs.length := by omega
      refine HigI.of_map (higI_of_le_chain _ _ _ hle _ _ rfl rfl) fun q hq q' hq' h => ?_
      exact (hZ k hk').refl q.1 q'.1 (fun h' => hw q hq ⟨hk', h'⟩)
        (fun h' => hw' q' hq' ⟨hk', h'⟩) h
    have hw0 : HigI (fun q q' : U × U => LeN q.1 q'.1) S.1 S'.1 := by
      have h0 := hc 0 (by simp)
      simp only [List.getElem_ofFn, List.getElem_cons_zero] at h0
      exact hword 0 (by omega) _ _ (sp_w0 (fun k (q : U × U) => Qz zs k q.1) 0 L)
        (sp_w0 (fun k (q : U × U) => Qz zs k q.1) 0 L') h0
    have hlenS : S.2.length = S'.2.length := hS.trans hS'.symm
    have hflat := higI_flatMap (R := fun q q' : U × U => LeN q.1 q'.1) S.2 S'.2 hlenS
      fun k hk => by
        constructor
        · have hq := hmem.2 _ (List.getElem_mem hk)
          have hq' := hmem'.2 _ (List.getElem_mem (hlenS ▸ hk))
          refine ih ⟨k, by simpa using hk⟩ _ _ (not_leN_child hzu (mem_pairs hq.1).1)
            (not_leN_child hzu' (mem_pairs hq'.1).1) ?_ ?_
          · simp only [List.get_eq_getElem, List.getElem_map]
            exact (mem_pairs hq.1).2.symm
          · simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
            exact (mem_pairs hq'.1).2.symm
        · have hk1 := hc (k + 1) (by simp; omega)
          simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_mapIdx] at hk1
          refine hword (k + 1) (by omega) _ _ (fun q hq => ?_) (fun q hq => ?_) hk1
          · have := (sp_prs (fun k (q : U × U) => Qz zs k q.1) 0 L k hk).2 q hq
            rwa [show 0 + k + 1 = k + 1 by omega] at this
          · have := (sp_prs (fun k (q : U × U) => Qz zs k q.1) 0 L' k (hlenS ▸ hk)).2 q hq
            rwa [show 0 + k + 1 = k + 1 by omega] at this
    have hall := HigI.append hw0 hflat
    have e1 : L = S.1 ++ S.2.flatMap fun q => q.1 :: q.2 := sp_recon _ 0 L
    have e2 : L' = S'.1 ++ S'.2.flatMap fun q => q.1 :: q.2 := sp_recon _ 0 L'
    rw [← e1, ← e2] at hall
    have hcs : HigI LeN cs0 ds0 := HigI.of_map hall fun x _ y _ h => h
    obtain ⟨f, hf, hR⟩ := hcs.toHig
    exact LeN.node f (le_unitW hbb) hf hR

/-- **The ordinal drops to a finite level.** -/
theorem o_YsN_lt {M : ℕ} (ha : a ≤ M) (hZ : ∀ i, i < zs.length → o (Z' i) < oT (M + 1) []) :
    o (.tree (Finset.range a) (YsN zs Z')) < oT (M + 1) [] := by
  set R := oT (M + 1) []
  have hR : ω ^ R = R := oT_fix (Or.inl (by omega))
  have h1 : (1 : Ordinal) < R := one_lt_of_fix hR
  rw [o_tree, Finset.card_range]
  refine oT_lt_cross (by omega) fun x hx => ?_
  rw [oL_eq, List.mem_map] at hx
  obtain ⟨Y, hY, rfl⟩ := hx
  rw [YsN, List.mem_ofFn] at hY
  obtain ⟨p, rfl⟩ := hY
  rw [o_prodL]
  refine opow_lt_fix hR (naddL_lt_fix hR fun c hc => ?_)
  simp only [oL, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine opow_lt_fix hR ?_
    rw [o_wordN]
    refine oT_lt_cross (by omega) fun e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h1
    · rw [o_prodL]; simpa [oL, naddL] using h1
  · refine opow_lt_fix hR ?_
    rw [Lp, o_prodL]
    refine opow_lt_fix hR (naddL_lt_fix hR fun c hc => ?_)
    rw [oL_ofFn, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hd
    refine opow_lt_fix hR ?_
    rw [o_wordN]
    refine oT_lt_cross (by omega) fun e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h1
    · exact hZ k (by have := k.2; have := p.2; omega)

/-- **The same bound by a cap of small norm.** At level `M`, the tree name has at most `d+1`
fixed arities, so it lies below `cap M d`, whose norm is `(M+3)(d+3)`. -/
theorem o_YsN_lt_cap {M d : ℕ} (ha : a ≤ M) (hd : 1 ≤ d) (hr : zs.length ≤ d + 1)
    (hZ : ∀ i, i < zs.length → o (Z' i) < (FiniteLabel.cap M d).repr) :
    o (.tree (Finset.range a) (YsN zs Z')) < (FiniteLabel.cap M d).repr := by
  set R := (FiniteLabel.cap M d).repr
  have hR : ω ^ R = R := FiniteLabel.cap_fix M d
  have h1 : (1 : Ordinal) < R := one_lt_of_fix hR
  have hent : ∀ x ∈ oL (YsN zs Z'), x < R := by
    intro x hx
    rw [oL_eq, List.mem_map] at hx
    obtain ⟨Y, hY, rfl⟩ := hx
    rw [YsN, List.mem_ofFn] at hY
    obtain ⟨p, rfl⟩ := hY
    rw [o_prodL]
    refine opow_lt_fix hR (naddL_lt_fix hR fun c hc => ?_)
    simp only [oL, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine opow_lt_fix hR ?_
      rw [o_wordN]
      exact FiniteLabel.word_lt_cap hd (by rw [o_prodL]; simpa [oL, naddL] using h1)
    · refine opow_lt_fix hR ?_
      rw [Lp, o_prodL]
      refine opow_lt_fix hR (naddL_lt_fix hR fun c hc => ?_)
      rw [oL_ofFn, List.mem_map] at hc
      obtain ⟨d', hd', rfl⟩ := hc
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hd'
      refine opow_lt_fix hR ?_
      rw [o_wordN]
      exact FiniteLabel.word_lt_cap hd (hZ k (by have := k.2; have := p.2; omega))
  rw [o_tree, Finset.card_range]
  rcases Nat.lt_or_ge a M with hlt | hge
  · exact FiniteLabel.lower_tree_lt_cap hlt _ hent
  · obtain rfl : a = M := le_antisymm ha hge
    exact FiniteLabel.tree_lt_cap _ (by rw [oL_eq, List.length_map, YsN_length]; exact hr) hent

/-! ## Sizes -/

/-- Images stay linear in the weight (vertices plus labels). -/
def NatSmall (e : U → U) : Prop := ∀ t, (e t).size + 2 ≤ 10 * t.weight

theorem size_pos (t : U) : 0 < t.size := by cases t; simp [T.size]

theorem sum_weight (cs : List U) : (cs.map T.weight).sum = T.sizeL cs + T.labSumL cs := by
  induction cs with
  | nil => simp [T.sizeL, T.labSumL]
  | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih, T.sizeL, T.labSumL, T.weight]; omega

theorem weight_node (b : ℕ) (cs : List U) :
    (T.node b cs).weight = 1 + b + (cs.map T.weight).sum := by
  rw [sum_weight]; simp only [T.weight, T.size, T.labSum]; omega

theorem sizeL_eq_sum (cs : List U) : T.sizeL cs = (cs.map T.size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [T.sizeL, ih]

theorem small_id' : NatSmall id := by
  intro t; have := size_pos t; simp only [id, T.weight]; omega

theorem sum_le_of {α : Type} {f g : α → ℕ} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (sum_le_of fun y hy => h y (by simp [hy]))

theorem sum_mul10 {α : Type} (f : α → ℕ) (l : List α) :
    (l.map fun x => 10 * f x).sum = 10 * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem size_chain : ∀ w : List U, (chain w).size = 2 + (w.map fun x => x.size + 1).sum
  | [] => by simp [chain, T.size, T.sizeL]
  | x :: w => by
    have ih := size_chain w
    rw [chain]
    simp only [T.size, T.sizeL, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem size_unitW (b : ℕ) : (unitW b).size = 2 * b + 2 := by
  rw [unitW, size_chain, List.map_replicate, List.sum_replicate]
  simp [T.size, T.sizeL]; ring

/-- Total weight of the first components. -/
def wt (w : List (U × U)) : ℕ := (w.map fun q => q.1.weight).sum

theorem size_word {E : U → U} (hE : NatSmall E) (w : List (U × U)) :
    (chain (w.map fun q => E q.1)).size ≤ 2 + 10 * wt w := by
  rw [size_chain, List.map_map, wt, ← sum_mul10]
  have := sum_le_of (l := w) (f := (fun x => x.size + 1) ∘ fun q => E q.1)
    (g := fun q => 10 * q.1.weight) fun q _ => by have := hE q.1; simp only [Function.comp]; omega
  omega

theorem sizeL_mapIdx_le {β : Type} (g : β → ℕ) :
    ∀ (l : List β) (F : ℕ → β → U), (∀ k q, q ∈ l → (F k q).size ≤ g q) →
      T.sizeL (l.mapIdx F) ≤ (l.map g).sum
  | [], _, _ => by simp [T.sizeL]
  | q :: l, F, h => by
    rw [List.mapIdx_cons, T.sizeL, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h 0 q (by simp))
      (sizeL_mapIdx_le g l _ fun k q' hq' => h (k + 1) q' (by simp [hq']))

theorem wt_recon (P : ℕ → U × U → Prop) (L : List (U × U)) :
    wt L = wt (sp P 0 L).1 + ((sp P 0 L).2.map fun q => q.1.1.weight + wt q.2).sum := by
  conv_lhs => rw [sp_recon P 0 L]
  generalize (sp P 0 L).2 = prs
  rw [wt, List.map_append, List.sum_append, ← wt]
  congr 1
  induction prs with
  | nil => simp
  | cons q prs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, wt]

theorem wt_map (E : U → U) (cs : List U) : wt (cs.map fun c => (c, E c)) = (cs.map T.weight).sum := by
  rw [wt, List.map_map]; rfl

/-- **Images are small.** -/
theorem small_eN (hZ : ∀ i, NatSmall (eZ i)) : NatSmall (eN a zs eZ)
  | T.node b cs => by
    have ih : ∀ c ∈ cs, (eN a zs eZ c).size + 2 ≤ 10 * c.weight :=
      fun c hc => small_eN hZ c
    have hw := weight_node b cs
    by_cases hb : b < a
    · rw [eN_lo hb]
      have h1 := sum_le_of (l := cs) (f := fun c => (eN a zs eZ c).size)
        (g := fun c => 10 * c.weight) fun c hc => by have := ih c hc; omega
      rw [sum_mul10] at h1
      simp only [T.size, T.sizeL] at hw ⊢
      rw [sizeL_eq_sum, List.map_map]
      simp only [Function.comp_def]
      omega
    · rw [eN_hi (by omega)]
      set L := cs.map fun c => (c, eN a zs eZ c)
      set S := spN zs L
      have hrec := wt_recon (fun k q => Qz zs k q.1) L
      change wt L = wt S.1 + (S.2.map fun q => q.1.1.weight + wt q.2).sum at hrec
      rw [wt_map] at hrec
      have h0 := size_word (hZ 0) S.1
      have hseg := sizeL_mapIdx_le (fun q => 2 + 10 * wt q.2) S.2
        (fun k q => chain (q.2.map fun q' => eZ (k + 1) q'.1)) fun k q _ => size_word (hZ _) q.2
      have hpiv := sizeL_eq_sum (S.2.map fun q => q.1.2)
      rw [List.map_map] at hpiv
      have hcomb := sum_le_of (l := S.2) (f := fun q => (2 + 10 * wt q.2) + (T.size ∘ fun q => q.1.2) q)
        (g := fun q => 10 * (q.1.1.weight + wt q.2)) fun q hq => by
          obtain ⟨hq1, hq2⟩ := mem_pairs ((spN_mem (zs := zs) (L := L)).2 q hq).1
          have := ih _ hq1
          simp only [Function.comp, hq2]; omega
      rw [List.sum_map_add, sum_mul10] at hcomb
      have hu := size_unitW b
      rw [labN]
      simp only [T.size, T.sizeL] at hw hu h0 hseg ⊢
      omega
termination_by t => sizeOf t
decreasing_by exact sizeOf_lt_node hc

/-! ## Name size -/

open OneLabel (nameSize namesSize) in
theorem namesSize_eq_sum (l : List Nm) : namesSize l = (l.map nameSize).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [namesSize, ih]

open OneLabel (nameSize namesSize) in
theorem namesSize_ofFn_le {n m : ℕ} (f : Fin n → Nm) (h : ∀ i, nameSize (f i) ≤ m) :
    namesSize (List.ofFn f) ≤ n * m := by
  rw [namesSize_eq_sum, List.map_ofFn, List.sum_ofFn]
  calc _ ≤ ∑ _i : Fin n, m := Finset.sum_le_sum fun i _ => h i
    _ = n * m := by simp

open OneLabel (nameSize namesSize) in
/-- The expanded size of the residual name. -/
theorem nameSize_res {G : ℕ} (hG : ∀ p, p < zs.length →
      ∑ k : Fin (p + 1), (nameSize (Z' k) + 2) ≤ G) :
    nameSize (.tree (Finset.range a) (YsN zs Z')) ≤ a + 1 + zs.length * (G + 5) := by
  have hent : ∀ p : Fin zs.length,
      nameSize (.prodL [wordN (.prodL []), Lp Z' p]) ≤ G + 5 := by
    intro p
    have hl : nameSize (Lp Z' p) ≤ G + 1 := by
      rw [Lp, nameSize, namesSize_eq_sum, List.map_ofFn, List.sum_ofFn]
      have := hG p p.2
      have heq : ∀ k : Fin (p + 1), nameSize (wordN (Z' k)) = nameSize (Z' k) + 2 := by
        intro k; simp [wordN, nameSize, namesSize]; omega
      simp only [Function.comp_def, heq]; omega
    simp only [nameSize, namesSize, wordN, Finset.card_empty] at hl ⊢
    omega
  have := namesSize_ofFn_le _ hent
  simp only [nameSize, Finset.card_range, YsN]
  omega

/-- The base of the name-size bound. -/
def natP (M W : ℕ) : ℕ := (M + W + 3) ^ 2

theorem length_le_sizeL (cs : List U) : cs.length ≤ T.sizeL cs := by
  induction cs with
  | nil => simp [T.sizeL]
  | cons c cs ih => have := size_pos c; simp [T.sizeL]; omega

theorem size_le_sizeL {cs : List U} {c : U} (h : c ∈ cs) : c.size ≤ T.sizeL cs := by
  induction cs with
  | nil => simp at h
  | cons d cs ih =>
    simp only [T.sizeL]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

end Res

/-- **The first residual for labels in `ℕ`.** If all labels of `z` are at most `M`, the
avoiders of `z` quasi-embed into a name whose ordinal is below `levelBase (M+1) 1`. -/
theorem nat_residual (M : ℕ) : ∀ z : U, LabLe M z →
    ∃ Y e, GoodN z Y e ∧ o Y < oT (M + 1) []
  | T.node a zs, hz => by
    obtain ⟨ha, hcs⟩ : a ≤ M ∧ ∀ c ∈ zs, LabLe M c := by cases hz with | node h1 h2 => exact ⟨h1, h2⟩
    have hZ : ∀ i : ℕ, ∃ Y : Nm, ∃ e : U → U, i < zs.length →
        GoodN (zs.getD i default) Y e ∧ o Y < oT (M + 1) [] := by
      intro i
      by_cases hi : i < zs.length
      · obtain ⟨Y, e, hg⟩ := nat_residual M (zs.getD i default) (hcs _ (getD_mem_of_lt hi))
        exact ⟨Y, e, fun _ => hg⟩
      · exact ⟨default, id, fun h => absurd h hi⟩
    choose Z' eZ hZ using hZ
    refine ⟨.tree (Finset.range a) (YsN zs Z'), eN a zs eZ, ⟨fun u hu => ?_, fun u u' hu hu' h => ?_⟩,
      o_YsN_lt ha fun i hi => (hZ i hi).2⟩
    · rw [mem_tree]; exact mem_eN (fun i hi => (hZ i hi).1) u hu
    · rw [le_tree] at h
      exact refl_eN (fun i hi => (hZ i hi).1) _ _ h u u' hu hu' rfl rfl
termination_by z => sizeOf z
decreasing_by exact sizeOf_lt_node (getD_mem_of_lt hi)

theorem pow_size_le {P : ℕ} (hP : 1 ≤ P) {zs : List U} {k : ℕ} (hk : k < zs.length) :
    P ^ (zs.getD k default).size ≤ P ^ T.sizeL zs :=
  Nat.pow_le_pow_right hP (size_le_sizeL (getD_mem_of_lt hk))

/-- **The first residual with its sizes.** For `z` of at most `W` vertices with labels at most
`M`: the ordinal drops below `levelBase (M+1) 1`, images are linear in the weight, and the
expanded name size is at most `natP M W ^ |z|`. -/
theorem nat_residual_sized (M W : ℕ) (hW1 : 1 ≤ W) : ∀ z : U, LabLe M z → z.size ≤ W →
    ∃ (Y : Nm) (e : U → U), GoodN z Y e ∧ o Y < oT (M + 1) [] ∧ NatSmall e ∧
      OneLabel.nameSize Y + 2 ≤ natP M W ^ z.size ∧ o Y < (FiniteLabel.cap M W).repr
  | T.node a zs, hz, hW => by
    obtain ⟨ha, hcs⟩ : a ≤ M ∧ ∀ c ∈ zs, LabLe M c := by
      cases hz with | node h1 h2 => exact ⟨h1, h2⟩
    have hsz : (T.node a zs).size = T.sizeL zs + 1 := by simp only [T.size]; omega
    have hZ : ∀ i : ℕ, ∃ Y : Nm, ∃ e : U → U, NatSmall e ∧ (i < zs.length →
        GoodN (zs.getD i default) Y e ∧ o Y < oT (M + 1) [] ∧
          OneLabel.nameSize Y + 2 ≤ natP M W ^ (zs.getD i default).size ∧
          o Y < (FiniteLabel.cap M W).repr) := by
      intro i
      by_cases hi : i < zs.length
      · have hc := getD_mem_of_lt hi
        obtain ⟨Y, e, h1, h2, h3, h4, h5⟩ := nat_residual_sized M W hW1 (zs.getD i default)
          (hcs _ hc) (by have := size_le_sizeL hc; omega)
        exact ⟨Y, e, h3, fun _ => ⟨h1, h2, h4, h5⟩⟩
      · exact ⟨default, id, small_id', fun h => absurd h hi⟩
    choose Z' eZ hsm hZ using hZ
    have hP : 1 ≤ natP M W := by unfold natP; nlinarith
    set Q := natP M W ^ T.sizeL zs
    set r := zs.length
    have hG : ∀ p, p < r → ∑ k : Fin (p + 1), (OneLabel.nameSize (Z' k) + 2) ≤ r * Q := by
      intro p hp
      calc _ ≤ ∑ _k : Fin (p + 1), Q := Finset.sum_le_sum fun k _ =>
              ((hZ k (by have := k.2; omega)).2.2.1).trans (pow_size_le hP (by have := k.2; omega))
        _ = (p + 1) * Q := by simp
        _ ≤ r * Q := Nat.mul_le_mul_right _ (by omega)
    refine ⟨.tree (Finset.range a) (YsN zs Z'), eN a zs eZ,
      ⟨fun u hu => ?_, fun u u' hu hu' h => ?_⟩, o_YsN_lt ha fun i hi => (hZ i hi).2.1,
      small_eN hsm, ?_, o_YsN_lt_cap ha hW1 (by have := length_le_sizeL zs; omega)
        fun i hi => (hZ i hi).2.2.2⟩
    · rw [mem_tree]; exact mem_eN (fun i hi => (hZ i hi).1) u hu
    · rw [le_tree] at h
      exact refl_eN (fun i hi => (hZ i hi).1) _ _ h u u' hu hu' rfl rfl
    · have hn := nameSize_res (a := a) hG
      have hr : r < W := by have := length_le_sizeL zs; omega
      have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
      have h1 : r * r + 5 * r + M + 3 ≤ natP M W := by unfold natP; nlinarith
      have h2 := Nat.mul_le_mul_right Q h1
      have hn' : OneLabel.nameSize (Nm.tree (Finset.range a) (YsN zs Z')) ≤ a + 1 + r * (r * Q + 5) := hn
      have e3 : 5 * r ≤ 5 * r * Q := Nat.le_mul_of_pos_right _ hQ
      have e4 : M ≤ M * Q := Nat.le_mul_of_pos_right _ hQ
      rw [hsz, pow_succ]
      change _ ≤ Q * natP M W
      have e1 : r * (r * Q + 5) = r * r * Q + 5 * r := by ring
      have e2 : (r * r + 5 * r + M + 3) * Q = r * r * Q + 5 * r * Q + M * Q + 3 * Q := by ring
      rw [e1] at hn'
      rw [e2] at h2
      rw [mul_comm Q]
      linarith
termination_by z => sizeOf z
decreasing_by exact sizeOf_lt_node hc

theorem labLe_mono {M M' : ℕ} (h : M ≤ M') : ∀ {t : U}, LabLe M t → LabLe M' t := by
  intro t ht
  induction ht with
  | node ha _ ih => exact LabLe.node (by omega) ih

theorem labSum_le_of_mem {cs : List U} {c : U} (h : c ∈ cs) : c.labSum ≤ T.labSumL cs := by
  induction cs with
  | nil => simp at h
  | cons d cs ih =>
    simp only [T.labSumL]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- Every label is at most the label sum. -/
theorem labLe_labSum : ∀ t : U, LabLe t.labSum t
  | T.node a cs => by
    refine LabLe.node (by simp only [T.labSum]; omega) fun c hc => ?_
    exact labLe_mono (by have := labSum_le_of_mem hc; simp only [T.labSum]; omega)
      (labLe_labSum c)
termination_by t => sizeOf t
decreasing_by exact sizeOf_lt_node hc

/-- A tree of weight at most `N+1` has labels at most `N` and at most `N+1` vertices. -/
theorem labLe_of_weight {t : U} {N : ℕ} (h : t.weight ≤ N + 1) : LabLe N t ∧ t.size ≤ N + 1 := by
  have := size_pos t
  refine ⟨labLe_mono ?_ (labLe_labSum t), ?_⟩ <;> simp only [T.weight] at h <;> omega

/-- The first residual against the spec embedding: avoiders of `z` for `T.EmbR (· ≤ ·)` land in
the residual name, and an order between images is a spec embedding. -/
theorem nat_first_residual (M : ℕ) (z : U) (hz : LabLe M z) :
    ∃ (Y : Nm) (e : U → U), o Y < levelBase (M + 1) 1 ∧
      (∀ u, ¬ T.EmbR (fun a b : ℕ => a ≤ b) z u → mem Y (e u)) ∧
      (∀ u v, ¬ T.EmbR (fun a b : ℕ => a ≤ b) z u → ¬ T.EmbR (fun a b : ℕ => a ≤ b) z v →
        le Y (e u) (e v) → T.EmbR (fun a b : ℕ => a ≤ b) u v) := by
  obtain ⟨Y, e, hg, hlt⟩ := nat_residual M z hz
  refine ⟨Y, e, ?_, fun u hu => hg.mem u fun h => hu (embR_of_leN h),
    fun u v hu hv h => embR_of_leN (hg.refl u v (fun h => hu (embR_of_leN h))
      (fun h => hv (embR_of_leN h)) h)⟩
  rw [← o_tree_range]; rwa [o_tree, Finset.card_range]

end NatRes

end

end TreeLean.C
