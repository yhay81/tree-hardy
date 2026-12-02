import TreeLean.C.Higman

/-!
# M8-C3: the bounding lemma for tree names — the variadic case (new)

`z = node 0 (node a [] :: zs)` with `r = |zs|` children. A variadic `a`-node of the residual has a
child list `cs` into which `zs` does not Higman-embed; the greedy split
`cs = w₀ b₁ w₁ ⋯ b_p w_p` (`p < r`, `wᵢ` avoiding `z_{i}`) turns it into a **fixed-arity node** of
arity `p` with children `b₁ … b_p` and label `(w₀, …, w_p)`, a tuple of words over the residuals
`Z'ᵢ` of the same name at `zᵢ`. The label `a` leaves the variadic set, so the Veblen level drops
by one (`oT_lt_cross`): this is where `ϑ(Ω^ω·k)` comes from.
-/

open Ordinal Classical

namespace TreeLean.C

open TreeLean

noncomputable section

section Var

variable (Ys : List Nm) (a : ℕ) (zs : List U) (Z' : ℕ → Nm) (eZ : ℕ → U → U)

/-- `x` lies above the `k`-th target. -/
def Pz (k : ℕ) (x : U) : Prop := k < zs.length ∧ LeT (leL Ys) (zs.getD k default) x

/-- Labels of the new arity-`p` nodes: tuples of `p + 1` words. -/
def Lp (p : ℕ) : Nm := .prodL (List.ofFn fun k : Fin (p + 1) => wordN (Z' k))

/-- The residual label list. -/
def YsV : List Nm := List.ofFn fun p : Fin (max Ys.length zs.length) =>
  if (p : ℕ) < zs.length then .sumL [Ys.getD p default, Lp Z' p] else Ys.getD p default

/-- The label of a converted variadic node. -/
def labV (S : List (U × U) × List ((U × U) × List (U × U))) : U :=
  T.node 1 [T.node 0 (chain (S.1.map fun q => eZ 0 q.1) ::
    S.2.mapIdx fun k q => chain (q.2.map fun q' => eZ (k + 1) q'.1))]

/-- The split of the (child, image) pairs. -/
def spV (L : List (U × U)) : List (U × U) × List ((U × U) × List (U × U)) :=
  sp (fun k q => Pz Ys zs k q.1) 0 L

/-- Handler for variadic nodes. -/
def Fvar : U → List U → List U → U := fun ℓ cs cs' =>
  if ℓ = T.node a [] then
    T.node ((spV Ys zs (cs.zip cs')).2.length + 1)
      (labV eZ (spV Ys zs (cs.zip cs')) :: (spV Ys zs (cs.zip cs')).2.map fun q => q.1.2)
  else T.node 0 (ℓ :: cs')

/-- Handler for fixed-arity nodes: tag the labels of arity `< r`. -/
def Fvf : ℕ → U → List U → List U → U := fun k g _ cs' =>
  T.node (k + 1) ((if k < zs.length then T.node 0 [g] else g) :: cs')

/-- The residual map. -/
def eVar : U → U := eG (Fvar Ys a zs eZ) (Fvf zs)

theorem zip_map_self (E : U → U) : ∀ cs : List U, cs.zip (cs.map E) = cs.map fun c => (c, E c)
  | [] => rfl
  | c :: cs => by simp [zip_map_self E cs]

theorem YsV_length : (YsV Ys zs Z').length = max Ys.length zs.length := by simp [YsV]

theorem YsV_lt {p : ℕ} (hp : p < zs.length) :
    (YsV Ys zs Z')[p]'(by rw [YsV_length]; omega) = .sumL [Ys.getD p default, Lp Z' p] := by
  simp [YsV, hp]

theorem YsV_ge {p : ℕ} (hp : zs.length ≤ p) (hp' : p < Ys.length) :
    (YsV Ys zs Z')[p]'(by rw [YsV_length]; omega) = Ys[p] := by
  simp [YsV, show ¬ p < zs.length by omega, hp']

variable {Ys a zs Z' eZ}

/-- Pairs of the mapped child list. -/
theorem mem_pairs {E : U → U} {cs : List U} {q : U × U} (h : q ∈ cs.map fun c => (c, E c)) :
    q.1 ∈ cs ∧ q.2 = E q.1 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h; exact ⟨hc, rfl⟩

theorem spV_mem {L : List (U × U)} :
    (∀ q ∈ (spV Ys zs L).1, q ∈ L) ∧ (∀ q ∈ (spV Ys zs L).2, q.1 ∈ L ∧ ∀ q' ∈ q.2, q' ∈ L) := by
  have hr := sp_recon (fun k q => Pz Ys zs k q.1) 0 L
  refine ⟨fun q hq => ?_, fun q hq => ⟨?_, fun q' hq' => ?_⟩⟩
  · rw [hr]; exact List.mem_append_left _ hq
  · rw [hr]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, by simp⟩)
  · rw [hr]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, by simp [hq']⟩)

/-- Enough pivots force domination of the targets. -/
theorem spV_short {cs : List U} {E : U → U}
    (hz : ¬ LeT (leL Ys) (T.node 0 (T.node a [] :: zs)) (T.node 0 (T.node a [] :: cs))) :
    (spV Ys zs (cs.map fun c => (c, E c))).2.length < zs.length := by
  by_contra hne
  push Not at hne
  have h := sp_hig (fun k q => Pz Ys zs k q.1) (fun (z : U) (q : U × U) => LeT (leL Ys) z q.1) zs
    default (fun k x hx => by unfold Pz at hx; exact hx) 0 (cs.map fun c => (c, E c)) (by unfold spV at hne; omega)
  rw [List.drop_zero] at h
  have h2 := HigI.map_right (g := Prod.fst) h
  rw [List.map_map] at h2
  simp only [Function.comp_def, List.map_id'] at h2
  obtain ⟨f, hf, hR⟩ := h2.toHig
  exact hz (LeT.var f hf hR)

theorem eVar_cases {V : Finset ℕ} {u : U} (hu : MemT V (memL Ys) u)
    (hzu : ¬ LeT (leL Ys) (T.node 0 (T.node a [] :: zs)) u) :
    (∃ cs, u = T.node 0 (T.node a [] :: cs) ∧
      (spV Ys zs (cs.map fun c => (c, eVar Ys a zs eZ c))).2.length < zs.length ∧
      eVar Ys a zs eZ u = T.node ((spV Ys zs (cs.map fun c => (c, eVar Ys a zs eZ c))).2.length + 1)
        (labV eZ (spV Ys zs (cs.map fun c => (c, eVar Ys a zs eZ c))) ::
          (spV Ys zs (cs.map fun c => (c, eVar Ys a zs eZ c))).2.map fun q => q.1.2)) ∨
    (∃ ℓ cs, u = T.node 0 (ℓ :: cs) ∧ ℓ ≠ T.node a [] ∧
      eVar Ys a zs eZ u = T.node 0 (ℓ :: cs.map (eVar Ys a zs eZ))) ∨
    (∃ k g cs, u = T.node (k + 1) (g :: cs) ∧
      eVar Ys a zs eZ u = T.node (k + 1) ((if k < zs.length then T.node 0 [g] else g) ::
        cs.map (eVar Ys a zs eZ))) := by
  rcases memT_inv hu with ⟨b, cs, rfl, -, -⟩ | ⟨k, g, cs, rfl, -, -, -⟩
  · by_cases hb : T.node b [] = T.node a []
    · rw [hb] at hzu ⊢
      refine Or.inl ⟨cs, rfl, spV_short hzu, ?_⟩
      rw [eVar, eG_var]
      simp only [Fvar, ite_true]
      rw [zip_map_self]
    · refine Or.inr (Or.inl ⟨_, cs, rfl, hb, ?_⟩)
      rw [eVar, eG_var]
      simp only [Fvar, ite_eq_right hb]
  · refine Or.inr (Or.inr ⟨k, g, cs, rfl, ?_⟩)
    rw [eVar, eG_fix]; rfl

/-- **Membership** of the residual map in the variadic case. -/
theorem memT_eVar {V : Finset ℕ} (_ha : a ∈ V)
    (hZ : ∀ i, i < zs.length → Good (.tree V Ys) (zs.getD i default) (Z' i) (eZ i)) :
    ∀ u, MemT V (memL Ys) u → ¬ LeT (leL Ys) (T.node 0 (T.node a [] :: zs)) u →
      MemT (V.erase a) (memL (YsV Ys zs Z')) (eVar Ys a zs eZ u) := by
  intro u hu
  induction hu with
  | @var b cs hb hc ih =>
    intro hzu
    have hch : ∀ c ∈ cs, MemT (V.erase a) (memL (YsV Ys zs Z')) (eVar Ys a zs eZ c) :=
      fun c hc1 => ih c hc1 (not_le_child hzu hc1)
    rcases eVar_cases (MemT.var hb hc) hzu with ⟨cs', he, hp, h⟩ | ⟨ℓ, cs', he, hne, h⟩ |
      ⟨k, g, cs', he, h⟩
    · simp only [T.node.injEq, List.cons.injEq] at he
      obtain ⟨-, -, rfl⟩ := he
      rw [h]
      set S := spV Ys zs (cs.map fun c => (c, eVar Ys a zs eZ c))
      have hmem := spV_mem (Ys := Ys) (zs := zs) (L := cs.map fun c => (c, eVar Ys a zs eZ c))
      refine MemT.fix ?_ (by simp) fun c' hc' => ?_
      · rw [memL_iff]
        refine ⟨by rw [YsV_length]; omega, ?_⟩
        rw [YsV_lt _ _ _ hp, labV, mem_sumL]
        simp only [memL, Lp, mem]
        refine ⟨trivial, (memP_iff _ _).2 ⟨by simp, fun k hk => ?_⟩⟩
        simp only [List.getElem_ofFn]
        rcases k with _ | k
        · simp only [List.getElem_cons_zero]
          refine mem_chain _ _ fun x hx => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hq1 := (mem_pairs (hmem.1 q hq)).1
          have hnq := sp_w0 (fun k (q : U × U) => Pz Ys zs k q.1) 0
            (cs.map fun c => (c, eVar Ys a zs eZ c)) q hq
          have h0 : 0 < zs.length := by omega
          refine (hZ 0 h0).mem _ (by rw [mem_tree]; exact hc _ hq1) fun hle => hnq ⟨h0, ?_⟩
          rwa [le_tree] at hle
        · simp only [List.getElem_cons_succ, List.getElem_mapIdx]
          have hk' : k < S.2.length := by simpa using hk
          refine mem_chain _ _ fun x hx => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hq1 := (mem_pairs ((hmem.2 _ (List.getElem_mem hk')).2 q hq)).1
          have hnq := (sp_prs (fun k (q : U × U) => Pz Ys zs k q.1) 0
            (cs.map fun c => (c, eVar Ys a zs eZ c)) k hk').2 q hq
          have h0 : k + 1 < zs.length := by omega
          refine (hZ (k + 1) h0).mem _ (by rw [mem_tree]; exact hc _ hq1) fun hle => hnq ?_
          rw [show 0 + k + 1 = k + 1 by omega]
          exact ⟨h0, by rwa [le_tree] at hle⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc'
        obtain ⟨hq1, hq2⟩ := mem_pairs (hmem.2 q hq).1
        rw [hq2]; exact hch _ hq1
    · simp only [T.node.injEq, List.cons.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      rw [h]
      refine MemT.var (Finset.mem_erase.2 ⟨fun hba => hne (by rw [hba]), hb⟩) fun c' hc' => ?_
      obtain ⟨c, hc1, rfl⟩ := List.mem_map.1 hc'
      exact hch c hc1
    · simp at he
  | @fix k g cs hp hl hc ih =>
    intro hzu
    have hch : ∀ c ∈ cs, MemT (V.erase a) (memL (YsV Ys zs Z')) (eVar Ys a zs eZ c) :=
      fun c hc1 => ih c hc1 (not_le_child hzu hc1)
    have hk : k < Ys.length := ((memL_iff _ _ _).1 hp).1
    rw [eVar, eG_fix]
    change MemT _ _ (T.node (k + 1) ((if k < zs.length then T.node 0 [g] else g) ::
      cs.map (eVar Ys a zs eZ)))
    refine MemT.fix ?_ (by simp [hl]) fun c' hc' => ?_
    · rw [memL_iff]
      refine ⟨by rw [YsV_length]; omega, ?_⟩
      split_ifs with hkr
      · rw [YsV_lt _ _ _ hkr, mem_sumL]
        simp only [memL]
        rw [List.getD_eq_getElem _ _ hk]
        exact ((memL_iff _ _ _).1 hp).2
      · rw [YsV_ge _ _ _ (by omega) hk]
        exact ((memL_iff _ _ _).1 hp).2
    · obtain ⟨c, hc1, rfl⟩ := List.mem_map.1 hc'
      exact hch c hc1

theorem eVar_kids {V : Finset ℕ} {u : U} (hu : MemT V (memL Ys) u)
    (hzu : ¬ LeT (leL Ys) (T.node 0 (T.node a [] :: zs)) u) {b : ℕ} {ℓ : U} {ds : List U}
    (he : eVar Ys a zs eZ u = T.node b (ℓ :: ds)) {d : U} (hd : d ∈ ds) :
    ∃ b' ℓ' cs, u = T.node b' (ℓ' :: cs) ∧ ∃ c ∈ cs, d = eVar Ys a zs eZ c := by
  rcases eVar_cases hu hzu with ⟨cs, rfl, -, h⟩ | ⟨ℓ', cs, rfl, -, h⟩ | ⟨k, g, cs, rfl, h⟩ <;>
  rw [h] at he <;> simp only [T.node.injEq, List.cons.injEq] at he <;> obtain ⟨-, -, rfl⟩ := he <;>
  refine ⟨_, _, cs, rfl, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
    obtain ⟨hq1, hq2⟩ := mem_pairs ((spV_mem (Ys := Ys) (zs := zs)).2 q hq).1
    exact ⟨_, hq1, hq2⟩
  · exact List.mem_map.1 hd |>.imp fun c h => ⟨h.1, h.2.symm⟩
  · exact List.mem_map.1 hd |>.imp fun c h => ⟨h.1, h.2.symm⟩

theorem eVar_var_inv {V : Finset ℕ} {u : U} (hu : MemT V (memL Ys) u)
    (hzu : ¬ LeT (leL Ys) (T.node 0 (T.node a [] :: zs)) u) {ℓ : U} {cs : List U}
    (he : eVar Ys a zs eZ u = T.node 0 (ℓ :: cs)) :
    ∃ cs0, u = T.node 0 (ℓ :: cs0) ∧ cs = cs0.map (eVar Ys a zs eZ) := by
  rcases eVar_cases hu hzu with ⟨cs0, rfl, -, h⟩ | ⟨ℓ', cs0, rfl, -, h⟩ | ⟨k, g, cs0, rfl, h⟩
  · rw [h] at he; simp only [T.node.injEq] at he; exact absurd he.1 (by omega)
  · rw [h] at he; simp only [T.node.injEq, List.cons.injEq] at he
    obtain ⟨-, rfl, rfl⟩ := he; exact ⟨cs0, rfl, rfl⟩
  · rw [h] at he; simp only [T.node.injEq] at he; exact absurd he.1 (by omega)

theorem eVar_fix_inv {V : Finset ℕ} {u : U} (hu : MemT V (memL Ys) u)
    (hzu : ¬ LeT (leL Ys) (T.node 0 (T.node a [] :: zs)) u) {j' : ℕ} {ℓ : U} {cs : List U}
    (he : eVar Ys a zs eZ u = T.node (j' + 1) (ℓ :: cs)) :
    (∃ cs0, u = T.node 0 (T.node a [] :: cs0) ∧
      (spV Ys zs (cs0.map fun c => (c, eVar Ys a zs eZ c))).2.length = j' ∧ j' < zs.length ∧
      ℓ = labV eZ (spV Ys zs (cs0.map fun c => (c, eVar Ys a zs eZ c))) ∧
      cs = (spV Ys zs (cs0.map fun c => (c, eVar Ys a zs eZ c))).2.map fun q => q.1.2) ∨
    (∃ g cs0, u = T.node (j' + 1) (g :: cs0) ∧
      ℓ = (if j' < zs.length then T.node 0 [g] else g) ∧ cs = cs0.map (eVar Ys a zs eZ)) := by
  rcases eVar_cases hu hzu with ⟨cs0, rfl, hp, h⟩ | ⟨ℓ', cs0, rfl, -, h⟩ | ⟨k, g, cs0, rfl, h⟩
  · rw [h] at he; simp only [T.node.injEq, List.cons.injEq] at he
    obtain ⟨h1, rfl, rfl⟩ := he
    exact Or.inl ⟨cs0, rfl, by omega, by omega, rfl, rfl⟩
  · rw [h] at he; simp only [T.node.injEq] at he; exact absurd he.1 (by omega)
  · rw [h] at he; simp only [T.node.injEq, List.cons.injEq] at he
    obtain ⟨h1, rfl, rfl⟩ := he
    obtain rfl : k = j' := by omega
    exact Or.inr ⟨g, cs0, rfl, rfl, rfl⟩

theorem higI_flatMap {α : Type} {R : α → α → Prop} :
    ∀ (prs prs' : List (α × List α)) (h : prs.length = prs'.length),
      (∀ k (hk : k < prs.length), R prs[k].1 (prs'[k]'(h ▸ hk)).1 ∧ HigI R prs[k].2 (prs'[k]'(h ▸ hk)).2) →
      HigI R (prs.flatMap fun q => q.1 :: q.2) (prs'.flatMap fun q => q.1 :: q.2)
  | [], _, _, _ => HigI.nil _
  | _ :: _, [], h, _ => by simp at h
  | p :: prs, p' :: prs', h, hk => by
    simp only [List.flatMap_cons, List.cons_append]
    obtain ⟨h1, h2⟩ := hk 0 (by simp)
    refine HigI.keep h1 (HigI.append h2 (higI_flatMap prs prs' (by simpa using h) fun k hk' => ?_))
    exact hk (k + 1) (by simpa using hk')

theorem le_wordN (A : Nm) (x y : U) : le (wordN A) x y ↔ LeT (leL [.prodL [], A]) x y := by
  rw [wordN, le_tree]

/-- **Reflection** of the residual map in the variadic case. -/
theorem refl_eVar {V : Finset ℕ}
    (hZ : ∀ i, i < zs.length → Good (.tree V Ys) (zs.getD i default) (Z' i) (eZ i)) :
    ∀ x y, LeT (leL (YsV Ys zs Z')) x y → ∀ u u', MemT V (memL Ys) u →
      ¬ LeT (leL Ys) (T.node 0 (T.node a [] :: zs)) u → MemT V (memL Ys) u' →
      ¬ LeT (leL Ys) (T.node 0 (T.node a [] :: zs)) u' → eVar Ys a zs eZ u = x →
      eVar Ys a zs eZ u' = y → LeT (leL Ys) u u' := by
  intro x y h
  induction h with
  | @sub s b ℓ ds d hd _ ih =>
    intro u u' hu hzu hu' hzu' hx hy
    obtain ⟨b', ℓ', cs, rfl, c, hc, rfl⟩ := eVar_kids hu' hzu' hy hd
    exact LeT.sub hc (ih u c hu hzu (memT_kids hu' hc) (not_le_child hzu' hc) hx rfl)
  | @var ℓ cs ds f' hf _ ih =>
    intro u u' hu hzu hu' hzu' hx hy
    obtain ⟨cs0, rfl, rfl⟩ := eVar_var_inv hu hzu hx
    obtain ⟨ds0, rfl, rfl⟩ := eVar_var_inv hu' hzu' hy
    refine LeT.var (fun i => Fin.cast (by simp) (f' (Fin.cast (by simp) i)))
      (fun a b hab => by simpa using hf (by simpa using hab)) fun i => ?_
    refine ih (Fin.cast (by simp) i) _ _ (memT_kids hu (List.getElem_mem _))
      (not_le_child hzu (List.getElem_mem _)) (memT_kids hu' (List.getElem_mem _))
      (not_le_child hzu' (List.getElem_mem _)) (by simp) (by simp)
  | @fix j' ℓ ℓ' cs ds hlen hlab _ ih =>
    intro u u' hu hzu hu' hzu' hx hy
    rcases eVar_fix_inv hu hzu hx with ⟨cs0, rfl, hS, hj', rfl, rfl⟩ | ⟨g, cs0, rfl, rfl, rfl⟩ <;>
    rcases eVar_fix_inv hu' hzu' hy with ⟨ds0, rfl, hS', hj'', rfl, rfl⟩ | ⟨g', ds0, rfl, rfl, rfl⟩
    · -- two converted variadic nodes: the new case
      set E := eVar Ys a zs eZ
      set L := cs0.map fun c => (c, E c)
      set L' := ds0.map fun c => (c, E c)
      set S := spV Ys zs L
      set S' := spV Ys zs L'
      have hmem := spV_mem (Ys := Ys) (zs := zs) (L := L)
      have hmem' := spV_mem (Ys := Ys) (zs := zs) (L := L')
      have hT : ∀ q ∈ L, MemT V (memL Ys) q.1 ∧ ¬ LeT (leL Ys) (T.node 0 (T.node a [] :: zs)) q.1 :=
        fun q hq => ⟨memT_kids hu (mem_pairs hq).1, not_le_child hzu (mem_pairs hq).1⟩
      have hT' : ∀ q ∈ L', MemT V (memL Ys) q.1 ∧ ¬ LeT (leL Ys) (T.node 0 (T.node a [] :: zs)) q.1 :=
        fun q hq => ⟨memT_kids hu' (mem_pairs hq).1, not_le_child hzu' (mem_pairs hq).1⟩
      -- the labels: componentwise Higman domination of the words
      obtain ⟨_, hlab⟩ := (leL_iff _ _ _ _).1 hlab
      rw [YsV_lt _ _ _ hj', labV, labV, le_sumL] at hlab
      obtain ⟨-, hlab⟩ := hlab
      simp only [leL] at hlab
      rw [Lp, le, leP_iff] at hlab
      obtain ⟨_, _, hc⟩ := hlab
      have hword : ∀ k (hk : k < j' + 1) (w w' : List (U × U)), (∀ q ∈ w, q ∈ L ∧ ¬ Pz Ys zs k q.1) →
          (∀ q ∈ w', q ∈ L' ∧ ¬ Pz Ys zs k q.1) →
          le (wordN (Z' k)) (chain (w.map fun q => eZ k q.1)) (chain (w'.map fun q => eZ k q.1)) →
          HigI (fun q q' : U × U => LeT (leL Ys) q.1 q'.1) w w' := by
        intro k hk w w' hw hw' hle
        rw [le_wordN] at hle
        have hk' : k < zs.length := by omega
        refine HigI.of_map (higI_of_le_chain _ _ _ hle _ _ rfl rfl) fun q hq q' hq' h => ?_
        have := (hZ k hk').refl q.1 q'.1 (by rw [mem_tree]; exact (hT q (hw q hq).1).1)
          (fun h' => (hw q hq).2 ⟨hk', by rwa [le_tree] at h'⟩)
          (by rw [mem_tree]; exact (hT' q' (hw' q' hq').1).1)
          (fun h' => (hw' q' hq').2 ⟨hk', by rwa [le_tree] at h'⟩) h
        rwa [le_tree] at this
      have hw0 : HigI (fun q q' : U × U => LeT (leL Ys) q.1 q'.1) S.1 S'.1 := by
        have h0 := hc 0 (by simp)
        simp only [List.getElem_ofFn, List.getElem_cons_zero] at h0
        exact hword 0 (by omega) _ _
          (fun q hq => ⟨hmem.1 q hq, sp_w0 (fun k (q : U × U) => Pz Ys zs k q.1) 0 L q hq⟩)
          (fun q hq => ⟨hmem'.1 q hq, sp_w0 (fun k (q : U × U) => Pz Ys zs k q.1) 0 L' q hq⟩) h0
      have hlenS : S.2.length = S'.2.length := hS.trans hS'.symm
      have hflat := higI_flatMap (R := fun q q' : U × U => LeT (leL Ys) q.1 q'.1) S.2 S'.2 hlenS
        fun k hk => by
          constructor
          · -- pivots, by induction
            have hq := hmem.2 _ (List.getElem_mem hk)
            have hq' := hmem'.2 _ (List.getElem_mem (hlenS ▸ hk))
            refine ih ⟨k, by simpa using hk⟩ _ _ (hT _ hq.1).1 (hT _ hq.1).2 (hT' _ hq'.1).1
              (hT' _ hq'.1).2 ?_ ?_
            · simp only [List.get_eq_getElem, List.getElem_map]
              exact (mem_pairs hq.1).2.symm
            · simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
              exact (mem_pairs hq'.1).2.symm
          · have hk1 := hc (k + 1) (by simp; omega)
            simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_mapIdx] at hk1
            refine hword (k + 1) (by omega) _ _ (fun q hq => ⟨(hmem.2 _ (List.getElem_mem hk)).2 q hq,
              ?_⟩) (fun q hq => ⟨(hmem'.2 _ (List.getElem_mem (hlenS ▸ hk))).2 q hq, ?_⟩) hk1
            · have := (sp_prs (fun k (q : U × U) => Pz Ys zs k q.1) 0 L k hk).2 q hq
              rwa [show 0 + k + 1 = k + 1 by omega] at this
            · have := (sp_prs (fun k (q : U × U) => Pz Ys zs k q.1) 0 L' k (hlenS ▸ hk)).2 q hq
              rwa [show 0 + k + 1 = k + 1 by omega] at this
      have hall := HigI.append hw0 hflat
      have e1 : L = S.1 ++ S.2.flatMap fun q => q.1 :: q.2 := sp_recon _ 0 L
      have e2 : L' = S'.1 ++ S'.2.flatMap fun q => q.1 :: q.2 := sp_recon _ 0 L'
      rw [← e1, ← e2] at hall
      have hcs : HigI (LeT (leL Ys)) cs0 ds0 := HigI.of_map hall fun x _ y _ h => h
      obtain ⟨f, hf, hR⟩ := hcs.toHig
      exact LeT.var f hf hR
    · obtain ⟨_, hlab⟩ := (leL_iff _ _ _ _).1 hlab
      rw [YsV_lt _ _ _ hj', ite_eq_left hj', labV, le_sumL] at hlab
      exact absurd hlab.1 (by omega)
    · obtain ⟨_, hlab⟩ := (leL_iff _ _ _ _).1 hlab
      rw [YsV_lt _ _ _ hj'', ite_eq_left hj'', labV, le_sumL] at hlab
      exact absurd hlab.1 (by omega)
    · -- two fixed-arity nodes
      have hlenU : ∀ {b g cs0}, MemT V (memL Ys) (T.node (b + 1) (g :: cs0)) → cs0.length = b ∧
          memL Ys b g := by
        intro b g cs0 h
        cases h with
        | fix hp hl _ => exact ⟨hl, hp⟩
      obtain ⟨hl0, hp0⟩ := hlenU hu
      obtain ⟨hl0', hp0'⟩ := hlenU hu'
      have hk : j' < Ys.length := ((memL_iff _ _ _).1 hp0).1
      have hlab' : leL Ys j' g g' := by
        obtain ⟨_, hlab⟩ := (leL_iff _ _ _ _).1 hlab
        refine (leL_iff _ _ _ _).2 ⟨hk, ?_⟩
        by_cases hjr : j' < zs.length
        · rw [YsV_lt _ _ _ hjr, ite_eq_left hjr, ite_eq_left hjr, le_sumL] at hlab
          simp only [leL] at hlab
          rw [List.getD_eq_getElem _ _ hk] at hlab
          exact hlab.2
        · rw [YsV_ge _ _ _ (by omega) hk, ite_eq_right hjr, ite_eq_right hjr] at hlab
          exact hlab
      refine LeT.fix (hl0.trans hl0'.symm) hlab' fun p => ?_
      exact ih (Fin.cast (by simp) p) _ _ (memT_kids hu (List.getElem_mem _))
        (not_le_child hzu (List.getElem_mem _)) (memT_kids hu' (List.getElem_mem _))
        (not_le_child hzu' (List.getElem_mem _)) (by simp) (by simp)

theorem one_lt_of_fix {R : Ordinal.{0}} (hR : ω ^ R = R) : 1 < R := by
  rcases lt_or_ge 1 R with h | h
  · exact h
  · exfalso
    rcases Order.le_one_iff.1 h with h0 | h0 <;> rw [h0] at hR <;> simp at hR
    exact absurd hR one_lt_omega0.ne'

/-- **The ordinal decreases** in the variadic case: the level drops. -/
theorem o_YsV_lt {V : Finset ℕ} (ha : a ∈ V) (hZ : ∀ i, i < zs.length → o (Z' i) < o (.tree V Ys)) :
    o (.tree (V.erase a) (YsV Ys zs Z')) < o (.tree V Ys) := by
  rw [o_tree, o_tree]
  set R := oT V.card (oL Ys)
  have hpos : 0 < V.card := Finset.card_pos.2 ⟨a, ha⟩
  have hbig : ∀ x ∈ oL Ys, x < FDW.big := fun x hx => by
    rw [oL_eq] at hx; obtain ⟨Y, _, rfl⟩ := List.mem_map.1 hx; exact o_lt_big Y
  have hR : ω ^ R = R := oT_eps V.card hbig
  have hZ' : ∀ i, i < zs.length → o (Z' i) < R := fun i hi => by
    have := hZ i hi; rwa [o_tree] at this
  have hget : ∀ p, o (Ys.getD p default) < R := by
    intro p
    by_cases hp : p < Ys.length
    · rw [List.getD_eq_getElem _ _ hp]
      exact lt_oT hbig (by rw [oL_eq]; exact List.mem_map_of_mem (List.getElem_mem _))
    · rw [List.getD_eq_default _ _ (by omega)]
      show o (.sumL []) < R
      rw [o_sumL]; simp only [oL, naddL]
      exact zero_le.trans_lt (one_lt_of_fix hR)
  refine oT_lt_cross (Finset.card_erase_lt_of_mem ha) hbig fun x hx => ?_
  rw [oL_eq, List.mem_map] at hx
  obtain ⟨Y, hY, rfl⟩ := hx
  rw [YsV, List.mem_ofFn] at hY
  obtain ⟨p, rfl⟩ := hY
  split_ifs with hp
  · rw [o_sumL]
    refine naddL_lt_fix hR fun b hb => ?_
    simp only [oL, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hget p
    · rw [Lp, o_prodL]
      refine collapse_big_add_lt_oT hbig (Or.inl hpos) (naddL_lt_fix hR fun c hc => ?_)
      rw [oL_ofFn] at hc
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hc
      rw [o_wordN]
      refine oT_lt_cross hpos hbig fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [o_prodL]; simp only [oL, naddL]
        exact collapse_big_add_lt_oT hbig (Or.inl hpos) (Theta.eps_pos hR)
      · exact hZ' k (by have := k.2; omega)
  · exact hget p

/-- **Bounding lemma, variadic case.** -/
theorem good_var {V : Finset ℕ} (ha : a ∈ V)
    (hZ : ∀ i, i < zs.length → Good (.tree V Ys) (zs.getD i default) (Z' i) (eZ i)) :
    Good (.tree V Ys) (T.node 0 (T.node a [] :: zs)) (.tree (V.erase a) (YsV Ys zs Z'))
      (eVar Ys a zs eZ) where
  lt := o_YsV_lt ha fun i hi => (hZ i hi).lt
  mem := fun u hu hzu => by
    rw [mem_tree] at hu ⊢; rw [le_tree] at hzu
    exact memT_eVar ha hZ u hu hzu
  refl := fun u u' hu hzu hu' hzu' hle => by
    rw [mem_tree] at hu hu'; rw [le_tree] at hzu hzu' hle ⊢
    exact refl_eVar hZ _ _ hle u u' hu hzu hu' hzu' rfl rfl

end Var

end

end TreeLean.C
