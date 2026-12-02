import TreeLean.C.Bound

/-!
# M8-C3: the bounding lemma for tree names — shared machinery and the fixed-arity case

`eG Fv Ff` rebuilds a tree bottom-up: variadic nodes through `Fv`, fixed-arity nodes through
`Ff` (each handler sees the original children and their images).
-/

open Ordinal Classical

namespace TreeLean.C

open TreeLean

noncomputable section

mutual
  /-- Bottom-up rebuilding of a tree. -/
  def eG (Fv : U → List U → List U → U) (Ff : ℕ → U → List U → List U → U) : U → U
    | T.node 0 (ℓ :: cs) => Fv ℓ cs (eGL Fv Ff cs)
    | T.node (k + 1) (g :: cs) => Ff k g cs (eGL Fv Ff cs)
    | u => u
  def eGL (Fv : U → List U → List U → U) (Ff : ℕ → U → List U → List U → U) : List U → List U
    | [] => []
    | c :: cs => eG Fv Ff c :: eGL Fv Ff cs
end

theorem eGL_eq (Fv : U → List U → List U → U) (Ff : ℕ → U → List U → List U → U) :
    ∀ cs : List U, eGL Fv Ff cs = cs.map (eG Fv Ff)
  | [] => by rw [eGL]; rfl
  | c :: cs => by rw [eGL, eGL_eq Fv Ff cs]; rfl

theorem eG_var (Fv Ff) (ℓ : U) (cs : List U) :
    eG Fv Ff (T.node 0 (ℓ :: cs)) = Fv ℓ cs (cs.map (eG Fv Ff)) := by
  rw [eG, eGL_eq]

theorem eG_fix (Fv Ff) (k : ℕ) (g : U) (cs : List U) :
    eG Fv Ff (T.node (k + 1) (g :: cs)) = Ff k g cs (cs.map (eG Fv Ff)) := by
  rw [eG, eGL_eq]

/-! ## Facts about `MemT` and `LeT` -/

theorem memT_inv {V : Finset ℕ} {pY : ℕ → U → Prop} {u : U} (h : MemT V pY u) :
    (∃ a cs, u = T.node 0 (T.node a [] :: cs) ∧ a ∈ V ∧ ∀ c ∈ cs, MemT V pY c) ∨
    (∃ k g cs, u = T.node (k + 1) (g :: cs) ∧ pY k g ∧ cs.length = k ∧ ∀ c ∈ cs, MemT V pY c) := by
  cases h with
  | var ha hc => exact Or.inl ⟨_, _, rfl, ha, hc⟩
  | fix hp hl hc => exact Or.inr ⟨_, _, _, rfl, hp, hl, hc⟩

theorem memT_kids {V : Finset ℕ} {pY : ℕ → U → Prop} {b : ℕ} {ℓ : U} {cs : List U}
    (h : MemT V pY (T.node b (ℓ :: cs))) {c : U} (hc : c ∈ cs) : MemT V pY c := by
  cases h with
  | var _ h => exact h c hc
  | fix _ _ h => exact h c hc

theorem not_le_child {lY : ℕ → U → U → Prop} {z : U} {b : ℕ} {ℓ : U} {cs : List U}
    (h : ¬ LeT lY z (T.node b (ℓ :: cs))) {c : U} (hc : c ∈ cs) : ¬ LeT lY z c :=
  fun h' => h (LeT.sub hc h')

theorem leL_congr {Ys Ys' : List Nm} {k : ℕ} (hk : k < Ys.length) (hk' : k < Ys'.length)
    (h : Ys'[k] = Ys[k]) (x y : U) : leL Ys' k x y ↔ leL Ys k x y := by
  rw [leL_iff, leL_iff]
  exact ⟨fun ⟨_, h2⟩ => ⟨hk, h ▸ h2⟩, fun ⟨_, h2⟩ => ⟨hk', h ▸ h2⟩⟩

theorem memL_congr {Ys Ys' : List Nm} {k : ℕ} (hk : k < Ys.length) (hk' : k < Ys'.length)
    (h : Ys'[k] = Ys[k]) (x : U) : memL Ys' k x ↔ memL Ys k x := by
  rw [memL_iff, memL_iff]
  exact ⟨fun ⟨_, h2⟩ => ⟨hk, h ▸ h2⟩, fun ⟨_, h2⟩ => ⟨hk', h ▸ h2⟩⟩

@[simp] theorem mem_tree (V : Finset ℕ) (Ys : List Nm) (u : U) :
    mem (.tree V Ys) u ↔ MemT V (memL Ys) u := by rw [mem]

@[simp] theorem le_tree (V : Finset ℕ) (Ys : List Nm) (u v : U) :
    le (.tree V Ys) u v ↔ LeT (leL Ys) u v := by rw [le]

theorem mem_prodL_pair (A B : Nm) (x y : U) :
    mem (.prodL [A, B]) (T.node 0 [x, y]) ↔ mem A x ∧ mem B y := by
  simp [mem, memP]

theorem le_prodL_pair (A B : Nm) (a : ℕ) (x y x' y' : U) :
    le (.prodL [A, B]) (T.node a [x, y]) (T.node a [x', y']) ↔ le A x x' ∧ le B y y' := by
  simp [le, leP]

/-! ## The fixed-arity case

`z = node (j+1) (f :: zs)`. A node of the residual of arity `j` either has a label `g ≱ f`
(residualised into `F'`), or has a child `cs[i] ≱ zs[i]`; then it becomes a node of arity
`j - 1`, the label recording `i`, `g` and the residualised child. -/

section Fix

variable (Ys : List Nm) (j : ℕ) (f : U) (zs : List U) (F' : Nm) (eF : U → U) (Z' : ℕ → Nm)
  (eZ : ℕ → U → U)

/-- The new labels of arity `j - 1`. -/
def newL : Nm :=
  .sumL [Ys.getD (j - 1) default, .sumL (List.ofFn fun i : Fin j => .prodL [Ys.getD j default, Z' i])]

/-- The residual label list. -/
def YsF : List Nm :=
  if j = 0 then Ys.set 0 F' else (Ys.set j F').set (j - 1) (newL Ys j Z')

/-- The handler for fixed-arity nodes. -/
def Ffix : ℕ → U → List U → List U → U := fun k g cs cs' =>
  if k = j then
    if le (Ys.getD j default) f g then
      if h : ∃ i, i < j ∧ ¬ LeT (leL Ys) (zs.getD i default) (cs.getD i default) then
        T.node j (T.node 1 [T.node (Nat.find h) [T.node 0 [g, eZ (Nat.find h)
          (cs.getD (Nat.find h) default)]]] :: cs'.eraseIdx (Nat.find h))
      else T.node 0 []
    else T.node (j + 1) (eF g :: cs')
  else if k + 1 = j then T.node (k + 1) (T.node 0 [g] :: cs')
  else T.node (k + 1) (g :: cs')

/-- The residual map. -/
def eFix : U → U := eG (fun ℓ _ cs' => T.node 0 (ℓ :: cs')) (Ffix Ys j f zs eF eZ)

theorem YsF_length : (YsF Ys j F' Z').length = Ys.length := by
  unfold YsF; split_ifs <;> simp

theorem YsF_j (hj : j < Ys.length) : (YsF Ys j F' Z')[j]'(by rw [YsF_length]; exact hj) = F' := by
  unfold YsF
  split_ifs with h
  · subst h; simp
  · rw [List.getElem_set_ne (by omega)]; simp

theorem YsF_pred (hj : j < Ys.length) (h0 : j ≠ 0) :
    (YsF Ys j F' Z')[j - 1]'(by rw [YsF_length]; omega) = newL Ys j Z' := by
  simp only [YsF, ite_eq_right h0]; simp

theorem YsF_other {k : ℕ} (hk : k < Ys.length) (h1 : k ≠ j) (h2 : k + 1 ≠ j) :
    (YsF Ys j F' Z')[k]'(by rw [YsF_length]; exact hk) = Ys[k] := by
  unfold YsF
  split_ifs with h
  · subst h; rw [List.getElem_set_ne (by omega)]
  · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]

variable {Ys j f zs F' eF Z' eZ}

/-- **Membership** of the residual map in the fixed-arity case. -/
theorem memT_eFix {V : Finset ℕ} (hj : j < Ys.length) (hzl : zs.length = j)
    (hF : Good (Ys.getD j default) f F' eF)
    (hZ : ∀ i, i < j → Good (.tree V Ys) (zs.getD i default) (Z' i) (eZ i)) :
    ∀ u, MemT V (memL Ys) u → ¬ LeT (leL Ys) (T.node (j + 1) (f :: zs)) u →
      MemT V (memL (YsF Ys j F' Z')) (eFix Ys j f zs eF eZ u) := by
  intro u hu
  induction hu with
  | @var a cs ha hc ih =>
    intro hzu
    rw [eFix, eG_var]
    refine MemT.var ha fun c' hc' => ?_
    obtain ⟨c, hc1, rfl⟩ := List.mem_map.1 hc'
    exact ih c hc1 (not_le_child hzu hc1)
  | @fix k g cs hp hl hc ih =>
    intro hzu
    have hch : ∀ c' ∈ cs.map (eFix Ys j f zs eF eZ), MemT V (memL (YsF Ys j F' Z')) c' := by
      intro c' hc'
      obtain ⟨c, hc1, rfl⟩ := List.mem_map.1 hc'
      exact ih c hc1 (not_le_child hzu hc1)
    have hk : k < Ys.length := ((memL_iff _ _ _).1 hp).1
    rw [eFix, eG_fix]
    change MemT V _ (Ffix Ys j f zs eF eZ k g cs (cs.map (eFix Ys j f zs eF eZ)))
    unfold Ffix
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl]
      have hg : mem Ys[k] g := ((memL_iff _ _ _).1 hp).2
      by_cases hfg : le (Ys.getD k default) f g
      · rw [ite_eq_left hfg]
        have hex : ∃ i, i < k ∧ ¬ LeT (leL Ys) (zs.getD i default) (cs.getD i default) := by
          by_contra hne
          push Not at hne
          apply hzu
          refine LeT.fix (by rw [hzl, hl]) ((leL_iff _ _ _ _).2 ⟨hj, ?_⟩) fun i => ?_
          · rwa [List.getD_eq_getElem _ _ hj] at hfg
          · have := hne i (by rw [← hzl]; exact i.2)
            rwa [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ (by rw [hl, ← hzl]; exact i.2)]
              at this
        rw [dite_eq_left hex]
        set i := Nat.find hex
        have hi : i < k := (Nat.find_spec hex).1
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine MemT.fix ?_ (by rw [List.length_eraseIdx_of_lt (by simp; omega), List.length_map]; omega)
          fun c' hc' => hch c' (List.mem_of_mem_eraseIdx hc')
        rw [memL_iff]
        refine ⟨by rw [YsF_length]; omega, ?_⟩
        have := YsF_pred (F' := F') (Z' := Z') Ys (k' + 1) hj (by omega)
        simp only [Nat.add_sub_cancel] at this
        rw [this, newL, mem_sumL]
        simp only [memL, mem_sumL, memL_iff, List.length_ofFn]
        refine ⟨hi, ?_⟩
        simp only [List.getElem_ofFn, mem_prodL_pair]
        refine ⟨by rwa [List.getD_eq_getElem _ _ hj], (hZ i hi).mem _ ?_ (Nat.find_spec hex).2⟩
        rw [mem_tree, List.getD_eq_getElem _ _ (by rw [hl]; exact hi)]
        exact hc _ (List.getElem_mem _)
      · rw [ite_eq_right hfg]
        refine MemT.fix ?_ (by simp [hl]) hch
        rw [memL_iff]
        refine ⟨by rw [YsF_length]; exact hj, ?_⟩
        rw [YsF_j _ _ _ _ hj]
        exact hF.mem g (by rwa [List.getD_eq_getElem _ _ hj]) hfg
    · rw [ite_eq_right hkj]
      by_cases hk1 : k + 1 = j
      · rw [ite_eq_left hk1]
        refine MemT.fix ?_ (by simp [hl]) hch
        subst hk1
        rw [memL_iff]
        refine ⟨by rw [YsF_length]; exact hk, ?_⟩
        have := YsF_pred (F' := F') (Z' := Z') Ys (k + 1) hj (by omega)
        simp only [Nat.add_sub_cancel] at this
        rw [this, newL, mem_sumL]
        simp only [Nat.add_sub_cancel, memL]
        rw [List.getD_eq_getElem _ _ hk]
        exact ((memL_iff _ _ _).1 hp).2
      · rw [ite_eq_right hk1]
        refine MemT.fix ?_ (by simp [hl]) hch
        rw [memL_congr hk (by rw [YsF_length]; exact hk) (YsF_other _ _ _ _ hk hkj hk1)]
        exact hp

/-- **Shape of the residual map** on residual elements. -/
theorem eFix_cases {V : Finset ℕ} (hzl : zs.length = j) {u : U} (hu : MemT V (memL Ys) u)
    (hzu : ¬ LeT (leL Ys) (T.node (j + 1) (f :: zs)) u) :
    (∃ ℓ cs, u = T.node 0 (ℓ :: cs) ∧
      eFix Ys j f zs eF eZ u = T.node 0 (ℓ :: cs.map (eFix Ys j f zs eF eZ))) ∨
    (∃ g cs, u = T.node (j + 1) (g :: cs) ∧ ¬ le (Ys.getD j default) f g ∧
      eFix Ys j f zs eF eZ u = T.node (j + 1) (eF g :: cs.map (eFix Ys j f zs eF eZ))) ∨
    (∃ g cs i, u = T.node (j + 1) (g :: cs) ∧ i < j ∧
      ¬ LeT (leL Ys) (zs.getD i default) (cs.getD i default) ∧
      eFix Ys j f zs eF eZ u = T.node j (T.node 1 [T.node i [T.node 0 [g, eZ i (cs.getD i default)]]] ::
        (cs.map (eFix Ys j f zs eF eZ)).eraseIdx i)) ∨
    (∃ k g cs, u = T.node (k + 1) (g :: cs) ∧ k + 1 = j ∧
      eFix Ys j f zs eF eZ u = T.node (k + 1) (T.node 0 [g] :: cs.map (eFix Ys j f zs eF eZ))) ∨
    (∃ k g cs, u = T.node (k + 1) (g :: cs) ∧ k ≠ j ∧ k + 1 ≠ j ∧
      eFix Ys j f zs eF eZ u = T.node (k + 1) (g :: cs.map (eFix Ys j f zs eF eZ))) := by
  rcases memT_inv hu with ⟨a, cs, rfl, -, -⟩ | ⟨k, g, cs, rfl, hp, hl, hc⟩
  · exact Or.inl ⟨_, cs, rfl, by rw [eFix, eG_var]⟩
  · have he : eFix Ys j f zs eF eZ (T.node (k + 1) (g :: cs)) =
        Ffix Ys j f zs eF eZ k g cs (cs.map (eFix Ys j f zs eF eZ)) := by rw [eFix, eG_fix]
    rw [he]
    unfold Ffix
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl]
      by_cases hfg : le (Ys.getD k default) f g
      · rw [ite_eq_left hfg]
        have hex : ∃ i, i < k ∧ ¬ LeT (leL Ys) (zs.getD i default) (cs.getD i default) := by
          by_contra hne
          push Not at hne
          apply hzu
          have hj : k < Ys.length := ((memL_iff _ _ _).1 hp).1
          refine LeT.fix (by rw [hzl, hl]) ((leL_iff _ _ _ _).2 ⟨hj, ?_⟩) fun i => ?_
          · rwa [List.getD_eq_getElem _ _ hj] at hfg
          · have := hne i (by rw [← hzl]; exact i.2)
            rwa [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ (by rw [hl, ← hzl]; exact i.2)]
              at this
        rw [dite_eq_left hex]
        exact Or.inr (Or.inr (Or.inl ⟨g, cs, _, rfl, (Nat.find_spec hex).1, (Nat.find_spec hex).2, rfl⟩))
      · rw [ite_eq_right hfg]
        exact Or.inr (Or.inl ⟨g, cs, rfl, hfg, rfl⟩)
    · rw [ite_eq_right hkj]
      by_cases hk1 : k + 1 = j
      · rw [ite_eq_left hk1]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, g, cs, rfl, hk1, rfl⟩)))
      · rw [ite_eq_right hk1]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, g, cs, rfl, hkj, hk1, rfl⟩)))

/-- Children of an image are images of children. -/
theorem eFix_kids {V : Finset ℕ} (hzl : zs.length = j) {u : U} (hu : MemT V (memL Ys) u)
    (hzu : ¬ LeT (leL Ys) (T.node (j + 1) (f :: zs)) u) {b : ℕ} {ℓ : U} {ds : List U}
    (he : eFix Ys j f zs eF eZ u = T.node b (ℓ :: ds)) {d : U} (hd : d ∈ ds) :
    ∃ b' ℓ' cs, u = T.node b' (ℓ' :: cs) ∧ ∃ c ∈ cs, d = eFix Ys j f zs eF eZ c := by
  rcases eFix_cases hzl hu hzu with ⟨ℓ', cs, rfl, h⟩ | ⟨g, cs, rfl, -, h⟩ | ⟨g, cs, i, rfl, -, -, h⟩ |
    ⟨k, g, cs, rfl, -, h⟩ | ⟨k, g, cs, rfl, -, -, h⟩ <;>
  rw [h] at he <;> simp only [T.node.injEq, List.cons.injEq] at he <;> obtain ⟨-, -, rfl⟩ := he <;>
  refine ⟨_, _, cs, rfl, ?_⟩
  · exact List.mem_map.1 hd |>.imp fun c h => ⟨h.1, h.2.symm⟩
  · exact List.mem_map.1 hd |>.imp fun c h => ⟨h.1, h.2.symm⟩
  · exact List.mem_map.1 (List.mem_of_mem_eraseIdx hd) |>.imp fun c h => ⟨h.1, h.2.symm⟩
  · exact List.mem_map.1 hd |>.imp fun c h => ⟨h.1, h.2.symm⟩
  · exact List.mem_map.1 hd |>.imp fun c h => ⟨h.1, h.2.symm⟩

theorem eFix_var_inv {V : Finset ℕ} (hzl : zs.length = j) {u : U} (hu : MemT V (memL Ys) u)
    (hzu : ¬ LeT (leL Ys) (T.node (j + 1) (f :: zs)) u) {ℓ : U} {cs : List U}
    (he : eFix Ys j f zs eF eZ u = T.node 0 (ℓ :: cs)) :
    ∃ cs0, u = T.node 0 (ℓ :: cs0) ∧ cs = cs0.map (eFix Ys j f zs eF eZ) := by
  rcases eFix_cases hzl hu hzu with ⟨ℓ', cs0, rfl, h⟩ | ⟨g, cs0, rfl, -, h⟩ | ⟨g, cs0, i, rfl, hi, -, h⟩ |
    ⟨k, g, cs0, rfl, -, h⟩ | ⟨k, g, cs0, rfl, -, -, h⟩ <;>
  rw [h] at he <;> simp only [T.node.injEq, List.cons.injEq] at he
  · obtain ⟨-, rfl, rfl⟩ := he; exact ⟨cs0, rfl, rfl⟩
  all_goals exact absurd he.1 (by omega)

theorem eFix_fix_inv {V : Finset ℕ} (hzl : zs.length = j) {u : U} (hu : MemT V (memL Ys) u)
    (hzu : ¬ LeT (leL Ys) (T.node (j + 1) (f :: zs)) u) {j' : ℕ} {ℓ : U} {cs : List U}
    (he : eFix Ys j f zs eF eZ u = T.node (j' + 1) (ℓ :: cs)) :
    (j' = j ∧ ∃ g cs0, u = T.node (j + 1) (g :: cs0) ∧ ¬ le (Ys.getD j default) f g ∧ ℓ = eF g ∧
      cs = cs0.map (eFix Ys j f zs eF eZ)) ∨
    (j' + 1 = j ∧ ∃ g cs0 i, u = T.node (j + 1) (g :: cs0) ∧ i < j ∧
      ¬ LeT (leL Ys) (zs.getD i default) (cs0.getD i default) ∧
      ℓ = T.node 1 [T.node i [T.node 0 [g, eZ i (cs0.getD i default)]]] ∧
      cs = (cs0.map (eFix Ys j f zs eF eZ)).eraseIdx i) ∨
    (j' + 1 = j ∧ ∃ g cs0, u = T.node (j' + 1) (g :: cs0) ∧ ℓ = T.node 0 [g] ∧
      cs = cs0.map (eFix Ys j f zs eF eZ)) ∨
    (j' ≠ j ∧ j' + 1 ≠ j ∧ ∃ g cs0, u = T.node (j' + 1) (g :: cs0) ∧ ℓ = g ∧
      cs = cs0.map (eFix Ys j f zs eF eZ)) := by
  rcases eFix_cases hzl hu hzu with ⟨ℓ', cs0, rfl, h⟩ | ⟨g, cs0, rfl, hfg, h⟩ |
    ⟨g, cs0, i, rfl, hi, hzi, h⟩ | ⟨k, g, cs0, rfl, hk, h⟩ | ⟨k, g, cs0, rfl, hk1, hk2, h⟩ <;>
  rw [h] at he <;> simp only [T.node.injEq, List.cons.injEq] at he
  · omega
  · obtain ⟨h1, rfl, rfl⟩ := he
    exact Or.inl ⟨by omega, g, cs0, rfl, hfg, rfl, rfl⟩
  · obtain ⟨h1, rfl, rfl⟩ := he
    exact Or.inr (Or.inl ⟨by omega, g, cs0, i, rfl, hi, hzi, rfl, rfl⟩)
  · obtain ⟨h1, rfl, rfl⟩ := he
    obtain rfl : k = j' := by omega
    exact Or.inr (Or.inr (Or.inl ⟨hk, g, cs0, rfl, rfl, rfl⟩))
  · obtain ⟨h1, rfl, rfl⟩ := he
    obtain rfl : k = j' := by omega
    exact Or.inr (Or.inr (Or.inr ⟨hk1, hk2, g, cs0, rfl, rfl, rfl⟩))

/-- **Reflection** of the residual map in the fixed-arity case. -/
theorem refl_eFix {V : Finset ℕ} (hj : j < Ys.length) (hzl : zs.length = j)
    (hF : Good (Ys.getD j default) f F' eF)
    (hZ : ∀ i, i < j → Good (.tree V Ys) (zs.getD i default) (Z' i) (eZ i)) :
    ∀ x y, LeT (leL (YsF Ys j F' Z')) x y → ∀ u u', MemT V (memL Ys) u →
      ¬ LeT (leL Ys) (T.node (j + 1) (f :: zs)) u → MemT V (memL Ys) u' →
      ¬ LeT (leL Ys) (T.node (j + 1) (f :: zs)) u' → eFix Ys j f zs eF eZ u = x →
      eFix Ys j f zs eF eZ u' = y → LeT (leL Ys) u u' := by
  intro x y h
  induction h with
  | @sub s b ℓ ds d hd _ ih =>
    intro u u' hu hzu hu' hzu' hx hy
    obtain ⟨b', ℓ', cs, rfl, c, hc, rfl⟩ := eFix_kids hzl hu' hzu' hy hd
    exact LeT.sub hc (ih u c hu hzu (memT_kids hu' hc) (not_le_child hzu' hc) hx rfl)
  | @var ℓ cs ds f' hf _ ih =>
    intro u u' hu hzu hu' hzu' hx hy
    obtain ⟨cs0, rfl, rfl⟩ := eFix_var_inv hzl hu hzu hx
    obtain ⟨ds0, rfl, rfl⟩ := eFix_var_inv hzl hu' hzu' hy
    refine LeT.var (fun i => Fin.cast (by simp) (f' (Fin.cast (by simp) i)))
      (fun a b hab => by simpa using hf (by simpa using hab)) fun i => ?_
    refine ih (Fin.cast (by simp) i) _ _ (memT_kids hu (List.getElem_mem _))
      (not_le_child hzu (List.getElem_mem _)) (memT_kids hu' (List.getElem_mem _))
      (not_le_child hzu' (List.getElem_mem _)) (by simp) (by simp)
  | @fix j' ℓ ℓ' cs ds hlen hlab _ ih =>
    intro u u' hu hzu hu' hzu' hx hy
    have kidsOK : ∀ (g g' : U) (cs0 ds0 : List U) (b : ℕ), u = T.node b (g :: cs0) →
        u' = T.node b (g' :: ds0) → ∀ p (hp : p < cs0.length) (hp' : p < ds0.length) q
        (hq : q < cs.length), cs[q] = eFix Ys j f zs eF eZ cs0[p] →
        ds[q]'(hlen ▸ hq) = eFix Ys j f zs eF eZ ds0[p] → LeT (leL Ys) cs0[p] ds0[p] := by
      intro g g' cs0 ds0 b hu0 hu0' p hp hp' q hq h1 h2
      subst hu0 hu0'
      exact ih ⟨q, hq⟩ _ _ (memT_kids hu (List.getElem_mem _)) (not_le_child hzu (List.getElem_mem _))
        (memT_kids hu' (List.getElem_mem _)) (not_le_child hzu' (List.getElem_mem _)) h1.symm
        (by simpa using h2.symm)
    have hlenU : ∀ {b g cs0}, MemT V (memL Ys) (T.node (b + 1) (g :: cs0)) → cs0.length = b ∧
        memL Ys b g := by
      intro b g cs0 h
      cases h with
      | fix hp hl _ => exact ⟨hl, hp⟩
    rcases eFix_fix_inv hzl hu hzu hx with ⟨hjj, g, cs0, rfl, hfg, rfl, rfl⟩ |
      ⟨hjj, g, cs0, i, rfl, hi, hzi, rfl, rfl⟩ | ⟨hjj, g, cs0, rfl, rfl, rfl⟩ |
      ⟨h1, h2, g, cs0, rfl, rfl, rfl⟩ <;>
    rcases eFix_fix_inv hzl hu' hzu' hy with ⟨hjj', g', ds0, rfl, hfg', rfl, rfl⟩ |
      ⟨hjj', g', ds0, i', rfl, hi', hzi', rfl, rfl⟩ | ⟨hjj', g', ds0, rfl, rfl, rfl⟩ |
      ⟨h1', h2', g', ds0, rfl, rfl, rfl⟩ <;>
    try omega
    · -- both: label `g ≱ f` residualised into `F'`
      subst hjj
      obtain ⟨hl0, hp0⟩ := hlenU hu
      obtain ⟨hl0', hp0'⟩ := hlenU hu'
      rw [leL_iff] at hlab
      obtain ⟨_, hlab⟩ := hlab
      rw [YsF_j _ _ _ _ hj] at hlab
      have hgg := hF.refl g g' (by rw [List.getD_eq_getElem _ _ hj]; exact ((memL_iff _ _ _).1 hp0).2)
        hfg (by rw [List.getD_eq_getElem _ _ hj]; exact ((memL_iff _ _ _).1 hp0').2) hfg' hlab
      rw [List.getD_eq_getElem _ _ hj] at hgg
      refine LeT.fix (hl0.trans hl0'.symm) ((leL_iff _ _ _ _).2 ⟨hj, hgg⟩) fun p => ?_
      exact kidsOK g g' cs0 ds0 _ rfl rfl p p.2 (by have := p.2; omega) p
        (by simp) (by simp) (by simp)
    · -- both: a failing child recorded in the label
      subst hjj
      obtain ⟨hl0, hp0⟩ := hlenU hu
      obtain ⟨hl0', hp0'⟩ := hlenU hu'
      obtain ⟨_, hlab⟩ := (leL_iff _ _ _ _).1 hlab
      have hpr := YsF_pred (F' := F') (Z' := Z') Ys (j' + 1) hj (by omega)
      simp only [Nat.add_sub_cancel] at hpr
      rw [hpr, newL, le_sumL] at hlab
      obtain ⟨-, hlab⟩ := hlab
      simp only [leL] at hlab
      rw [le_sumL, leL_iff] at hlab
      obtain ⟨rfl, _, hlab⟩ := hlab
      simp only [List.getElem_ofFn, le_prodL_pair] at hlab
      obtain ⟨hgg, hzz⟩ := hlab
      have hci : i < cs0.length := by omega
      have hdi : i < ds0.length := by omega
      have hz1 := (hZ i hi).refl (cs0.getD i default) (ds0.getD i default)
        (by rw [mem_tree, List.getD_eq_getElem _ _ hci]; exact memT_kids hu (List.getElem_mem _)) hzi
        (by rw [mem_tree, List.getD_eq_getElem _ _ hdi]; exact memT_kids hu' (List.getElem_mem _)) hzi'
        hzz
      rw [le_tree, List.getD_eq_getElem _ _ hci, List.getD_eq_getElem _ _ hdi] at hz1
      refine LeT.fix (hl0.trans hl0'.symm)
        ((leL_iff _ _ _ _).2 ⟨hj, by rwa [List.getD_eq_getElem _ _ hj] at hgg⟩) fun p => ?_
      by_cases hpi : (p : ℕ) = i
      · simp only [List.get_eq_getElem, Fin.val_cast, hpi]; exact hz1
      · have hp := p.2
        simp only [List.get_eq_getElem, Fin.val_cast]
        by_cases hlt : (p : ℕ) < i
        · refine kidsOK g g' cs0 ds0 _ rfl rfl p p.2 (by omega) p
            (by rw [List.length_eraseIdx_of_lt (by simp; omega)]; simp; omega) ?_ ?_
          · rw [List.getElem_eraseIdx_of_lt _ hlt]; simp
          · rw [List.getElem_eraseIdx_of_lt _ hlt]; simp
        · refine kidsOK g g' cs0 ds0 _ rfl rfl p p.2 (by omega) (p - 1)
            (by rw [List.length_eraseIdx_of_lt (by simp; omega)]; simp; omega) ?_ ?_
          · rw [List.getElem_eraseIdx_of_ge _ (by omega)]; simp [show (p : ℕ) - 1 + 1 = p by omega]
          · rw [List.getElem_eraseIdx_of_ge _ (by omega)]; simp [show (p : ℕ) - 1 + 1 = p by omega]
    · -- tags differ
      subst hjj
      obtain ⟨_, hlab⟩ := (leL_iff _ _ _ _).1 hlab
      have hpr := YsF_pred (F' := F') (Z' := Z') Ys (j' + 1) hj (by omega)
      simp only [Nat.add_sub_cancel] at hpr
      rw [hpr, newL, le_sumL] at hlab
      exact absurd hlab.1 (by omega)
    · obtain rfl := hjj'
      obtain ⟨_, hlab⟩ := (leL_iff _ _ _ _).1 hlab
      have hpr := YsF_pred (F' := F') (Z' := Z') Ys (j' + 1) hj (by omega)
      simp only [Nat.add_sub_cancel] at hpr
      rw [hpr, newL, le_sumL] at hlab
      exact absurd hlab.1 (by omega)
    · -- both: label of arity `j - 1`
      obtain rfl := hjj
      obtain ⟨hl0, hp0⟩ := hlenU hu
      obtain ⟨hl0', hp0'⟩ := hlenU hu'
      obtain ⟨_, hlab⟩ := (leL_iff _ _ _ _).1 hlab
      have hpr := YsF_pred (F' := F') (Z' := Z') Ys (j' + 1) hj (by omega)
      simp only [Nat.add_sub_cancel] at hpr
      rw [hpr, newL, le_sumL] at hlab
      obtain ⟨-, hlab⟩ := hlab
      simp only [leL, Nat.add_sub_cancel] at hlab
      have hk : j' < Ys.length := by omega
      rw [List.getD_eq_getElem _ _ hk] at hlab
      refine LeT.fix (hl0.trans hl0'.symm) ((leL_iff _ _ _ _).2 ⟨hk, hlab⟩) fun p => ?_
      exact kidsOK g g' cs0 ds0 _ rfl rfl p p.2 (by have := p.2; omega) p (by simp) (by simp) (by simp)
    · -- both untouched
      obtain ⟨hl0, hp0⟩ := hlenU hu
      obtain ⟨hl0', hp0'⟩ := hlenU hu'
      have hk : j' < Ys.length := ((memL_iff _ _ _).1 hp0).1
      rw [leL_congr hk (by rw [YsF_length]; exact hk) (YsF_other _ _ _ _ hk h1 h2)] at hlab
      refine LeT.fix (hl0.trans hl0'.symm) hlab fun p => ?_
      exact kidsOK _ _ cs0 ds0 _ rfl rfl p p.2 (by have := p.2; omega) p (by simp) (by simp) (by simp)

theorem o_tree (V : Finset ℕ) (Ys : List Nm) : o (.tree V Ys) = oT V.card (oL Ys) := by rw [o]

theorem o_sumL (Bs : List Nm) : o (.sumL Bs) = naddL (oL Bs) := by rw [o]

theorem o_prodL (Bs : List Nm) : o (.prodL Bs) = ω ^ naddL ((oL Bs).map fun a => ω ^ a) := by rw [o]

theorem list_split {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    l = l.take j ++ l[j] :: l.drop (j + 1) := by
  conv_lhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]

theorem list_set_split {α : Type*} (l : List α) (j k : ℕ) (hj : j < l.length) (hk : k < j) (x y : α) :
    (l.set j x).set k y = (l.take j).set k y ++ x :: l.drop (j + 1) := by
  have hl : (l.take j).length = j := by simp; omega
  conv_lhs => rw [list_split l j hj]
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self, List.set_cons_zero,
    List.set_append_left _ _ (by omega)]

/-- **The ordinal decreases** in the fixed-arity case. -/
theorem o_YsF_lt {V : Finset ℕ} (hj : j < Ys.length) (hF : o F' < o (Ys.getD j default))
    (hZ : ∀ i, i < j → o (Z' i) < o (.tree V Ys)) :
    o (.tree V (YsF Ys j F' Z')) < o (.tree V Ys) := by
  rw [o_tree, o_tree]
  rw [List.getD_eq_getElem _ _ hj] at hF
  have hFj : o F' < (oL Ys)[j]'(by rw [oL_eq]; simpa using hj) := by simpa [oL_eq] using hF
  unfold YsF
  split_ifs with h0
  · subst h0
    obtain ⟨Y0, Ys, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hj)
    simp only [List.set_cons_zero, oL]
    exact oT_lt_head _ _ (by simpa [oL] using hFj)
  · set m := V.card
    set l := oL Ys
    have hjl : j < l.length := by simp [l, oL_eq, hj]
    have hR : ω ^ oT m l = oT m l := by
      refine oT_fix (Or.inr ⟨l[j], ?_, (zero_le.trans_lt hFj).ne'⟩)
      rw [List.mem_iff_getElem]
      exact ⟨j - 1, by simp; omega, by simp [show j - 1 + 1 = j by omega]⟩
    have hlt : ∀ a ∈ l, a < oT m l := fun a ha => lt_oT ha
    have hnew : o (newL Ys j Z') < oT m l := by
      rw [newL, o_sumL]
      refine naddL_lt_fix hR fun a ha => ?_
      simp only [oL, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [List.getD_eq_getElem _ _ (by omega)]
        exact hlt _ (by simp only [l, oL_eq]; exact List.mem_map_of_mem (List.getElem_mem _))
      · rw [o_sumL]
        refine naddL_lt_fix hR fun a ha => ?_
        rw [oL_ofFn] at ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
        rw [o_prodL]
        refine opow_lt_fix hR (naddL_lt_fix hR fun b hb => ?_)
        simp only [oL, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hb
        rcases hb with rfl | rfl
        · refine opow_lt_fix hR ?_
          rw [List.getD_eq_getElem _ _ hj]; exact hlt _ (by simp only [l, oL_eq]; exact List.mem_map_of_mem (List.getElem_mem _))
        · exact opow_lt_fix hR (by have := hZ i i.2; rwa [o_tree] at this)
    have e1 : oL ((Ys.set j F').set (j - 1) (newL Ys j Z')) =
        (l.take j).set (j - 1) (o (newL Ys j Z')) ++ o F' :: l.drop (j + 1) := by
      rw [oL_set, oL_set]
      exact list_set_split l j (j - 1) hjl (by omega) _ _
    rw [e1]
    conv_rhs => rw [list_split l j hjl]
    have hne : l.take j ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [List.length_take, Nat.min_eq_left hjl.le, List.length_nil] at this
      exact h0 this
    refine oT_lt_mid m (List.length_set ..) hne hFj fun x hx => ?_
    rw [← list_split l j hjl]
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hlt x (List.mem_of_mem_take hx)
      · exact hnew
    · exact hFj.trans (hlt _ (List.getElem_mem _))
    · exact hlt x (List.mem_of_mem_drop hx)

/-- **Bounding lemma, fixed-arity case.** -/
theorem good_fix {V : Finset ℕ} (hj : j < Ys.length) (hzl : zs.length = j)
    (hF : Good (Ys.getD j default) f F' eF)
    (hZ : ∀ i, i < j → Good (.tree V Ys) (zs.getD i default) (Z' i) (eZ i)) :
    Good (.tree V Ys) (T.node (j + 1) (f :: zs)) (.tree V (YsF Ys j F' Z')) (eFix Ys j f zs eF eZ) where
  lt := o_YsF_lt hj hF.lt fun i hi => (hZ i hi).lt
  mem := fun u hu hzu => by
    rw [mem_tree] at hu ⊢; rw [le_tree] at hzu
    exact memT_eFix hj hzl hF hZ u hu hzu
  refl := fun u u' hu hzu hu' hzu' hle => by
    rw [mem_tree] at hu hu'; rw [le_tree] at hzu hzu' hle ⊢
    exact refl_eFix hj hzl hF hZ _ _ hle u u' hu hzu hu' hzu' rfl rfl

end Fix

end

end TreeLean.C
