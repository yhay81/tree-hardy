import TreeLean.Proof.CtrlDesc
import TreeLean.Proof.GreedyDesc

/-!
# M7-B: saving the sum label — `K + 1` labels reach `f_{K+1}(0)`

The coding of `Proof/VTCode.lean` spends label `0` on sum vertices, so `K + 2` labels are
needed below `f_{K+1}(0)`. Here label `0` does double duty, distinguished by arity:

* a label-`0` vertex with `≤ 2` children is a **sum vertex** (natural sum of its children);
* a label-`0` vertex with `≥ 3` children is a **level-0 Veblen vertex** (value `φ` of its
  sorted children), *guarded* by the natural sum of its children: the value is the maximum of
  the two, which keeps the valuation monotone across arities;
* label `a ≥ 1` is a level-`a` Veblen vertex as before.

Each tree carries a list `X1 t` of Cantor exponents with value `v1 t = S (X1 t)`. Sums of more
than two terms are binary combs (`sumC`), `ω^x` is the gadget `W1 c = node 0 [·, ·, c]`, and a
level-0 Veblen vertex is padded with two leaves. The guard is inactive on codes of normal forms
(`nf_inv`), so `v1 (E1 t) = wv t`; the size grows by a factor `7` (`size_E1_le`).

Result: `K + 1` labels suffice below `f_{K+1}(0)` (`TREEk_ge_ctrlDescC`); with one label, the
weak `tree` function dominates controlled descents below the small Veblen ordinal.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## `S` determines the multiset of exponents -/

theorem S_perm_of_eq : ∀ (n : ℕ) (X Y : List Ordinal.{0}), X.length + Y.length ≤ n →
    S X = S Y → X.Perm Y := by
  intro n
  induction n with
  | zero =>
    intro X Y hn _
    have hX : X = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hY : Y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hX; subst hY; exact List.Perm.refl _
  | succ n ih =>
    intro X Y hn hS
    by_cases hX : X = []
    · subst hX
      by_cases hY : Y = []
      · subst hY; exact List.Perm.refl _
      · exact absurd hS (by rw [S_nil]; exact (S_pos hY).ne)
    by_cases hY : Y = []
    · subst hY; exact absurd hS (by rw [S_nil]; exact (S_pos hX).ne')
    obtain ⟨a, A, hA⟩ : ∃ a A, sortDesc X = a :: A := by
      rcases h : sortDesc X with _ | ⟨a, A⟩
      · exact absurd ((sortDesc_perm X).symm.length_eq.trans (by rw [h]))
          (by simpa using hX)
      · exact ⟨a, A, rfl⟩
    obtain ⟨b, B, hB⟩ : ∃ b B, sortDesc Y = b :: B := by
      rcases h : sortDesc Y with _ | ⟨b, B⟩
      · exact absurd ((sortDesc_perm Y).symm.length_eq.trans (by rw [h]))
          (by simpa using hY)
      · exact ⟨b, B, rfl⟩
    have hamax : ∀ x ∈ X, x ≤ a := fun x hx => by
      have := le_head_sortDesc hx; rwa [hA] at this
    have hbmax : ∀ y ∈ Y, y ≤ b := fun y hy => by
      have := le_head_sortDesc hy; rwa [hB] at this
    have hamem : a ∈ X := (sortDesc_perm X).subset (by rw [hA]; exact List.mem_cons_self ..)
    have hbmem : b ∈ Y := (sortDesc_perm Y).subset (by rw [hB]; exact List.mem_cons_self ..)
    have hab : a = b := by
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hS (ne_of_lt ((S_lt fun x hx => (hamax x hx).trans_lt h).trans_le
          (le_S hbmem)))
      · exact h
      · exact absurd hS (ne_of_gt ((S_lt fun y hy => (hbmax y hy).trans_lt h).trans_le
          (le_S hamem)))
    subst hab
    have hSA : S X = ω ^ a + sumW A := by rw [S, hA, sumW_cons]
    have hSB : S Y = ω ^ a + sumW B := by rw [S, hB, sumW_cons]
    have hAp : A.Pairwise (· ≥ ·) := by
      have := sortDesc_pairwise X; rw [hA] at this; exact (List.pairwise_cons.1 this).2
    have hBp : B.Pairwise (· ≥ ·) := by
      have := sortDesc_pairwise Y; rw [hB] at this; exact (List.pairwise_cons.1 this).2
    have hAB : S A = S B := by
      rw [S, S, sortDesc_eq_of_pairwise hAp, sortDesc_eq_of_pairwise hBp]
      exact add_left_cancel (hSA.symm.trans (hS.trans hSB))
    have hlA : X.length = A.length + 1 := by
      rw [← (sortDesc_perm X).length_eq, hA]; rfl
    have hlB : Y.length = B.length + 1 := by
      rw [← (sortDesc_perm Y).length_eq, hB]; rfl
    have hP := ih A B (by omega) hAB
    refine (sortDesc_perm X).symm.trans ?_
    rw [hA]
    exact (List.Perm.cons a hP).trans (by rw [← hB]; exact sortDesc_perm Y)

theorem S_append_le_of_le {X X' : List Ordinal.{0}} (h : S X ≤ S X') (Y : List Ordinal.{0}) :
    S (Y ++ X) ≤ S (Y ++ X') := by
  rcases h.lt_or_eq with h | h
  · exact (S_append_lt h Y).le
  · exact (S_congr ((S_perm_of_eq _ X X' le_rfl h).append_left Y)).le

theorem S_blocks_le : ∀ (Ls Ms : List (List Ordinal.{0})),
    List.Forall₂ (fun A B => S A ≤ S B) Ls Ms → S Ls.flatten ≤ S Ms.flatten
  | [], [], _ => le_rfl
  | A :: Ls, B :: Ms, .cons h hr => by
    rw [List.flatten_cons, List.flatten_cons]
    calc S (A ++ Ls.flatten) ≤ S (A ++ Ms.flatten) := S_append_le_of_le (S_blocks_le Ls Ms hr) A
      _ = S (Ms.flatten ++ A) := S_append_comm _ _
      _ ≤ S (Ms.flatten ++ B) := S_append_le_of_le h _
      _ = S (B ++ Ms.flatten) := S_append_comm _ _

/-- Injective domination of blocks dominates the natural sum of all blocks. -/
theorem S_flatten_inj {A B : Type} (p : A → List Ordinal.{0}) (q : B → List Ordinal.{0})
    (ss : List A) (ts : List B) (f : Fin ss.length → Fin ts.length) (hf : Function.Injective f)
    (h : ∀ i, S (p (ss.get i)) ≤ S (q (ts.get (f i)))) :
    S (ss.map p).flatten ≤ S (ts.map q).flatten := by
  obtain ⟨R, hR⟩ := exists_perm_ofFn ts f hf
  rw [S_congr ((hR.map q).flatten), List.map_append, List.flatten_append]
  refine le_trans ?_ (S_le_append _ _)
  apply S_blocks_le
  refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
  simpa using h ⟨i, by simpa using h1⟩

/-! ## The valuation -/

/-- The exponent of a level-`0` Veblen value. -/
def Ψ0 (B : List Ordinal.{0}) : Ordinal.{0} :=
  if ω ^ phiVal (levelBase 0) B = phiVal (levelBase 0) B then phiVal (levelBase 0) B
  else (sortDesc B).headD 0

theorem levelBase_zero_apply (x : Ordinal.{0}) : levelBase 0 x = ω ^ x := rfl

theorem Phi_all_zero (g : Ordinal.{0} → Ordinal.{0}) :
    ∀ (V : List Ordinal.{0}) (x : Ordinal.{0}), (∀ v ∈ V, v = 0) → Phi g V x = g x
  | [], _, _ => rfl
  | v :: V, x, h => by
    rw [h v (List.mem_cons_self ..), Phi_zero_cons]
    exact Phi_all_zero g V x (fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem Ψ0_spec (B : List Ordinal.{0}) : ω ^ Ψ0 B = phiVal (levelBase 0) B := by
  unfold Ψ0
  split_ifs with h
  · exact h
  · have hz : ∀ v ∈ (sortDesc B).tail.reverse, v = 0 := by
      by_contra hc
      push_neg at hc
      obtain ⟨v, hv, hv0⟩ := hc
      exact h (Phi_fp_of_ne (nf_levelBase 0) _ _ ⟨v, hv, hv0⟩)
    rw [phiVal, Phi_all_zero _ _ _ hz]
    rfl

/-- One step of the valuation, from the exponent lists of the children. -/
def step1 (a : ℕ) (Ls : List (List Ordinal.{0})) : List Ordinal.{0} :=
  if a = 0 then
    (if 3 ≤ Ls.length ∧ S Ls.flatten ≤ phiVal (levelBase 0) (Ls.map S) then [Ψ0 (Ls.map S)]
      else Ls.flatten)
  else [phiVal (levelBase a) (Ls.map S)]

theorem S_step1_zero (Ls : List (List Ordinal.{0})) :
    S (step1 0 Ls) = if 3 ≤ Ls.length then max (S Ls.flatten) (phiVal (levelBase 0) (Ls.map S))
      else S Ls.flatten := by
  unfold step1
  rw [if_pos rfl]
  by_cases h3 : 3 ≤ Ls.length
  · rw [if_pos h3]
    by_cases hg : S Ls.flatten ≤ phiVal (levelBase 0) (Ls.map S)
    · rw [if_pos ⟨h3, hg⟩, S_singleton, Ψ0_spec, max_eq_right hg]
    · rw [if_neg (fun h => hg h.2), max_eq_left (not_le.1 hg).le]
  · rw [if_neg (fun h => h3 h.1), if_neg h3]

theorem S_step1_pos {a : ℕ} (ha : a ≠ 0) (Ls : List (List Ordinal.{0})) :
    S (step1 a Ls) = phiVal (levelBase a) (Ls.map S) := by
  unfold step1
  rw [if_neg ha, S_singleton]
  obtain ⟨y, hy⟩ := Phi_mem_range ((sortDesc (Ls.map S)).tail.reverse) (nf_levelBase a)
    ((sortDesc (Ls.map S)).headD 0)
  rw [phiVal, ← hy]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  exact levelBase_eps b y

variable (K : ℕ)

mutual
  /-- The exponent list of a tree. -/
  def X1 : T (Fin (K + 1)) → List Ordinal.{0}
    | .node a ts => step1 a.val (X1L ts)
  def X1L : List (T (Fin (K + 1))) → List (List Ordinal.{0})
    | [] => []
    | t :: ts => X1 t :: X1L ts
end

theorem X1L_eq_map (ts : List (T (Fin (K + 1)))) : X1L K ts = ts.map (X1 K) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [X1L, ih]

theorem X1_node (a : Fin (K + 1)) (ts : List (T (Fin (K + 1)))) :
    X1 K (T.node a ts) = step1 a.val (ts.map (X1 K)) := by
  rw [X1, X1L_eq_map]

/-- **The valuation.** -/
def v1 (t : T (Fin (K + 1))) : Ordinal.{0} := S (X1 K t)

theorem v1_node (a : Fin (K + 1)) (ts : List (T (Fin (K + 1)))) :
    v1 K (T.node a ts) = S (step1 a.val (ts.map (X1 K))) := by
  rw [v1, X1_node]

theorem map_S_X1 (ts : List (T (Fin (K + 1)))) : (ts.map (X1 K)).map S = ts.map (v1 K) := by
  rw [List.map_map]; rfl

theorem v1_child_le (b : Fin (K + 1)) {c : T (Fin (K + 1))} {ts : List (T (Fin (K + 1)))}
    (hc : c ∈ ts) : v1 K c ≤ v1 K (T.node b ts) := by
  rw [v1_node]
  have hflat : v1 K c ≤ S (ts.map (X1 K)).flatten := S_le_flatten (List.mem_map_of_mem hc)
  by_cases hb : b.val = 0
  · rw [hb, S_step1_zero]
    split_ifs
    · exact hflat.trans (le_max_left _ _)
    · exact hflat
  · rw [S_step1_pos hb, map_S_X1]
    exact le_phiVal (nf_levelBase _) (List.mem_map_of_mem hc)

/-- **Monotonicity.** Embeddable trees have non-decreasing values. -/
theorem v1_mono {s t : T (Fin (K + 1))} (e : T.Emb s t) : v1 K s ≤ v1 K t := by
  induction e with
  | @sub s b ts t hm _ ih => exact ih.trans (v1_child_le K b hm)
  | root a ss ts f hf _ ih =>
    rw [v1_node, v1_node]
    have hflat : S (ss.map (X1 K)).flatten ≤ S (ts.map (X1 K)).flatten :=
      S_flatten_inj (X1 K) (X1 K) ss ts f hf ih
    have hphi : ∀ g, Nf g → phiVal g ((ss.map (X1 K)).map S) ≤ phiVal g ((ts.map (X1 K)).map S) :=
      fun g hg => by
        rw [map_S_X1, map_S_X1]
        exact phiVal_mono_inj hg _ _ ss ts f hf ih
    have hlen : ss.length ≤ ts.length := by
      simpa using Fintype.card_le_of_injective f hf
    by_cases ha : a.val = 0
    · rw [ha, S_step1_zero, S_step1_zero]
      simp only [List.length_map]
      by_cases h3 : 3 ≤ ss.length
      · rw [if_pos h3, if_pos (h3.trans hlen)]
        exact max_le_max hflat (hphi _ (nf_levelBase 0))
      · rw [if_neg h3]
        split_ifs
        · exact hflat.trans (le_max_left _ _)
        · exact hflat
    · rw [S_step1_pos ha, S_step1_pos ha]
      exact hphi _ (nf_levelBase _)

theorem not_emb_of_v1_lt {s t : T (Fin (K + 1))} (h : v1 K t < v1 K s) : ¬ T.Emb s t :=
  fun e => absurd (v1_mono K e) (not_le.2 h)

/-! ## The coding -/

/-- A label-`0` leaf. -/
def leaf1 : T (Fin (K + 1)) := T.node 0 []

/-- The gadget for `ω^x`. -/
def W1 (c : T (Fin (K + 1))) : T (Fin (K + 1)) := T.node 0 [leaf1 K, leaf1 K, c]

/-- Binary combs: sums. -/
def sumC : List (T (Fin (K + 1))) → T (Fin (K + 1))
  | [] => leaf1 K
  | w :: ws => T.node 0 [w, sumC ws]

/-- The sum of `ω^{e}` over a list of exponent trees. -/
def SW (L : List (T (Fin (K + 1)))) : T (Fin (K + 1)) := sumC K (L.map (W1 K))

/-- The label of a level-`ℓ` vertex. -/
def lab1 (ℓ : ℕ) : Fin (K + 1) := ⟨min ℓ K, by omega⟩

/-- Partial-sum vertices. -/
def pn1 : List (T (Fin (K + 1))) → List (List (T (Fin (K + 1)))) → List (T (Fin (K + 1)))
  | _, [] => []
  | acc, C :: rest => SW K (acc ++ C) :: pn1 (acc ++ C) rest

/-- Padding of level-`0` Veblen vertices. -/
def pad1 (ℓ : ℕ) : List (T (Fin (K + 1))) := if ℓ = 0 then [leaf1 K, leaf1 K] else []

/-- The exponent trees of a term. -/
def cl1 : VT → List (T (Fin (K + 1)))
  | VT.zero => []
  | VT.add p r => cl1 p ++ cl1 r
  | VT.phi ℓ args γ =>
    if ℓ = 0 ∧ args.all VT.isZ = true then [SW K (cl1 γ)]
    else [T.node (lab1 K ℓ) (pad1 K ℓ ++ pn1 K [] (args.map cl1) ++
      [SW K ((args.map cl1).flatten ++ cl1 γ)])]

/-- **The code** of a term. -/
def E1 (t : VT) : T (Fin (K + 1)) := SW K (cl1 K t)

theorem cl1_zero : cl1 K VT.zero = [] := by rw [cl1]

theorem cl1_add (p r : VT) : cl1 K (VT.add p r) = cl1 K p ++ cl1 K r := by rw [cl1]

theorem cl1_phi (ℓ : ℕ) (args : List VT) (γ : VT) : cl1 K (VT.phi ℓ args γ) =
    if ℓ = 0 ∧ args.all VT.isZ = true then [SW K (cl1 K γ)]
    else [T.node (lab1 K ℓ) (pad1 K ℓ ++ pn1 K [] (args.map (cl1 K)) ++
      [SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)])] := by
  rw [cl1]

/-! ### Values of the gadgets -/

theorem X1_leaf : X1 K (leaf1 K) = [] := by
  rw [leaf1, X1_node]; unfold step1; simp

theorem phiVal_zz (x : Ordinal.{0}) : phiVal (levelBase 0) [0, 0, x] = ω ^ x := by
  have hs : sortDesc [0, 0, x] = [x, 0, 0] := by
    rw [sortDesc_congr (show List.Perm [0, 0, x] [x, 0, 0] by
      exact (List.perm_cons 0).2 (List.Perm.swap x 0 []) |>.trans (List.Perm.swap x 0 [0]))]
    exact sortDesc_eq_of_pairwise (by simp)
  rw [phiVal, hs]
  simp only [List.tail_cons, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.headD_cons]
  rw [Phi_zero_cons, Phi_zero_cons]
  rfl

theorem Ψ0_zz (x : Ordinal.{0}) : Ψ0 [0, 0, x] = x := by
  unfold Ψ0
  rw [phiVal_zz]
  split_ifs with h
  · exact (opow_right_inj one_lt_omega0).1 h
  · have hs : sortDesc [0, 0, x] = [x, 0, 0] := by
      rw [sortDesc_congr (show List.Perm [0, 0, x] [x, 0, 0] by
        exact (List.perm_cons 0).2 (List.Perm.swap x 0 []) |>.trans (List.Perm.swap x 0 [0]))]
      exact sortDesc_eq_of_pairwise (by simp)
    rw [hs]; rfl

theorem X1_W1 (c : T (Fin (K + 1))) : X1 K (W1 K c) = [v1 K c] := by
  rw [W1, X1_node]
  simp only [List.map_cons, List.map_nil, X1_leaf]
  unfold step1
  simp only [Fin.val_zero, if_true, List.length_cons, List.length_nil, List.flatten_cons,
    List.flatten_nil, List.nil_append, List.append_nil, List.map_cons, List.map_nil, S_nil]
  have hle : S (X1 K c) ≤ phiVal (levelBase 0) [0, 0, S (X1 K c)] :=
    le_phiVal (nf_levelBase 0) (by simp)
  rw [if_pos ⟨by norm_num, hle⟩, Ψ0_zz]
  rfl

theorem X1_sumC : ∀ ws : List (T (Fin (K + 1))), X1 K (sumC K ws) = (ws.map (X1 K)).flatten
  | [] => by rw [sumC, X1_leaf]; rfl
  | w :: ws => by
    rw [sumC, X1_node]
    unfold step1
    simp only [Fin.val_zero, if_true, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [if_neg (by omega), X1_sumC ws]

theorem X1_SW (L : List (T (Fin (K + 1)))) : X1 K (SW K L) = L.map (v1 K) := by
  rw [SW, X1_sumC, List.map_map]
  induction L with
  | nil => rfl
  | cons c L ih =>
    simp only [List.map_cons, List.flatten_cons, Function.comp, X1_W1] at ih ⊢
    rw [ih]; rfl

theorem v1_SW (L : List (T (Fin (K + 1)))) : v1 K (SW K L) = S (L.map (v1 K)) := by
  rw [v1, X1_SW]

theorem pn1_map : ∀ (acc : List (T (Fin (K + 1)))) (L : List (List (T (Fin (K + 1))))),
    (pn1 K acc L).map (v1 K) = psum (acc.map (v1 K)) (L.map (List.map (v1 K)))
  | _, [] => rfl
  | acc, C :: rest => by
    rw [pn1, List.map_cons, v1_SW, pn1_map (acc ++ C) rest, List.map_cons, psum,
      List.map_append]

theorem pn1_X1 : ∀ (acc : List (T (Fin (K + 1)))) (L : List (List (T (Fin (K + 1))))),
    ∀ u ∈ pn1 K acc L, ∀ y ∈ X1 K u, y ∈ (acc ++ L.flatten).map (v1 K)
  | _, [], u, hu, _, _ => by simp [pn1] at hu
  | acc, C :: rest, u, hu, y, hy => by
    rw [pn1, List.mem_cons] at hu
    rcases hu with rfl | hu
    · rw [X1_SW] at hy
      rw [List.flatten_cons, ← List.append_assoc, List.map_append]
      exact List.mem_append_left _ hy
    · have := pn1_X1 (acc ++ C) rest u hu y hy
      rwa [List.flatten_cons, ← List.append_assoc]

theorem lab1_val {ℓ : ℕ} (h : ℓ ≤ K) : (lab1 K ℓ).val = ℓ := by simp [lab1]; omega

/-! ### The code carries the natural value -/

theorem cl1_val : ∀ t : VT, NF t → levOK K t = true → (cl1 K t).map (v1 K) = ex t := by
  intro t
  induction t using VT.ind with
  | hz => intro _ _; rw [cl1_zero, ex_zero]; rfl
  | ha p r ihp ihr =>
    intro hnf h
    obtain ⟨-, hp, hr, -⟩ := (NF_add_iff p r).1 hnf
    simp only [levOK, Bool.and_eq_true] at h
    rw [cl1_add, ex_add, List.map_append, ihp hp h.1, ihr hr h.2]
  | hp ℓ args γ iha ihγ =>
    intro hnf h
    have hnf' := (NF_phi_iff ℓ args γ).1 hnf
    simp only [levOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
      id_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
    obtain ⟨⟨hℓ, hargs⟩, hγ⟩ := h
    have hE : (args.map (cl1 K)).map (List.map (v1 K)) = args.map ex := by
      rw [List.map_map]
      exact List.map_congr_left (fun a ha => iha a ha ((hnf'.1 a ha).1) (hargs a ha))
    have hγv := ihγ hnf'.2.1 hγ
    have hF : ((args.map (cl1 K)).flatten ++ cl1 K γ).map (v1 K) =
        (args.map ex).flatten ++ ex γ := by
      rw [List.map_append, List.map_flatten, hE, hγv]
    rw [cl1_phi, ex_phi]
    split_ifs with hc
    · rw [List.map_singleton, v1_SW, hγv]
    · rw [List.map_singleton]
      congr 1
      -- the children values
      set ps := psum [] (args.map ex) with hps
      set full := S ((args.map ex).flatten ++ ex γ) with hfull
      have hch : (pad1 K ℓ ++ pn1 K [] (args.map (cl1 K)) ++
          [SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)]).map (v1 K) =
          (pad1 K ℓ).map (v1 K) ++ ps ++ [full] := by
        rw [List.map_append, List.map_append, pn1_map, List.map_singleton, v1_SW, hF, hE]
        rfl
      have hsorted : phiVal (levelBase ℓ) (ps ++ [full]) = Phi (levelBase ℓ) ps full :=
        phiVal_sorted (psum_pairwise _ _).1
          (fun y hy => by simpa using psum_le_last [] (args.map ex) (ex γ) y hy)
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
      · -- level 0: label 0 with two padding leaves, guard inactive
        have hlab : (lab1 K 0).val = 0 := lab1_val K (Nat.zero_le _)
        rw [v1_node, hlab, S_step1_zero, map_S_X1, hch]
        have hpad : (pad1 K 0).map (v1 K) = [0, 0] := by
          simp [pad1, v1, X1_leaf]
        rw [hpad]
        have hval : phiVal (levelBase 0) ([0, 0] ++ ps ++ [full]) = Phi (levelBase 0) ps full := by
          rw [← hsorted]
          have hs1 : (ps ++ [full] ++ [0, 0]).Perm ([0, 0] ++ ps ++ [full]) := by
            rw [List.append_assoc [0, 0]]; exact List.perm_append_comm
          rw [phiVal, phiVal, ← sortDesc_congr hs1]
          have hsd : sortDesc (ps ++ [full] ++ [0, 0]) = sortDesc (ps ++ [full]) ++ [0, 0] := by
            rw [sortDesc_congr (List.Perm.append_right [0, 0] (sortDesc_perm (ps ++ [full])).symm)]
            apply sortDesc_eq_of_pairwise
            rw [List.pairwise_append]
            refine ⟨sortDesc_pairwise _, by simp, fun a _ b hb => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hb
            rw [hb]; exact zero_le
          rw [hsd]
          have hne : sortDesc (ps ++ [full]) ≠ [] := by
            intro h0
            have := (sortDesc_perm (ps ++ [full])).length_eq
            rw [h0] at this; simp at this
          obtain ⟨hd, tl, htl⟩ := List.exists_cons_of_ne_nil hne
          rw [htl]
          simp only [List.cons_append, List.tail_cons, List.headD_cons, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append]
          rw [Phi_zero_cons, Phi_zero_cons]
        -- the guard
        have hV : ω ^ Phi (levelBase 0) ps full = Phi (levelBase 0) ps full := phiP_eps hc γ
        have hwv : wv (VT.phi 0 args γ) = Phi (levelBase 0) ps full := wv_phi 0 args γ
        have hinv := (nf_inv _ hnf).2 0 args γ rfl
        have hexp : ∀ y ∈ (args.map ex).flatten ++ ex γ, y < Phi (levelBase 0) ps full := by
          intro y hy
          rw [← hwv]
          have hlt : ω ^ y < ω ^ wv (VT.phi 0 args γ) := by
            rw [wv_phi_eps hc γ]
            rcases List.mem_append.1 hy with hy | hy
            · obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
              obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hE'
              exact (le_S hyE).trans_lt (hinv.1 a ha)
            · exact (le_S hy).trans_lt hinv.2
          exact (opow_lt_opow_iff_right one_lt_omega0).1 hlt
        have hX : ∀ y ∈ ((pad1 K 0 ++ pn1 K [] (args.map (cl1 K)) ++
            [SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)]).map (X1 K)).flatten,
            y ∈ (args.map ex).flatten ++ ex γ := by
          intro y hy
          obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hE'
          rcases List.mem_append.1 hu with hu | hu
          · rcases List.mem_append.1 hu with hu | hu
            · simp only [pad1, if_true, List.mem_cons, List.not_mem_nil, or_false,
                or_self] at hu
              rw [hu, X1_leaf] at hyE; simp at hyE
            · have := pn1_X1 K [] _ u hu y hyE
              rw [List.nil_append, List.map_flatten, hE] at this
              exact List.mem_append_left _ this
          · rw [List.mem_singleton] at hu
            rw [hu, X1_SW, hF] at hyE
            exact hyE
        have hguard : S ((pad1 K 0 ++ pn1 K [] (args.map (cl1 K)) ++
            [SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)]).map (X1 K)).flatten ≤
            Phi (levelBase 0) ps full := by
          rw [← hV]
          exact (S_lt fun y hy => hexp y (hX y hy)).le
        have hlen3 : 3 ≤ ((pad1 K 0 ++ pn1 K [] (args.map (cl1 K)) ++
            [SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)]).map (X1 K)).length := by
          simp [pad1]
        rw [if_pos hlen3, hval, max_eq_right hguard]
      · -- level `ℓ ≥ 1`: an ordinary Veblen vertex
        have hlab : (lab1 K ℓ).val = ℓ := lab1_val K hℓ
        rw [v1_node, hlab, S_step1_pos (by omega), map_S_X1, hch]
        have hpad : (pad1 K ℓ).map (v1 K) = [] := by simp [pad1, show ℓ ≠ 0 by omega]
        rw [hpad, List.nil_append, hsorted]

/-- **The code carries the natural value.** -/
theorem v1_E1 (t : VT) (hnf : NF t) (h : levOK K t = true) : v1 K (E1 K t) = wv t := by
  rw [E1, v1_SW, cl1_val K t hnf h]; rfl

/-! ### Size -/

theorem size_sumC : ∀ ws : List (T (Fin (K + 1))),
    (sumC K ws).size = 1 + ws.length + T.sizeL ws
  | [] => by simp [sumC, leaf1, T.size, T.sizeL]
  | w :: ws => by
    rw [sumC]
    have := size_sumC ws
    simp only [T.size, T.sizeL, List.length_cons] at this ⊢
    omega

theorem sizeL_map_W1 : ∀ L : List (T (Fin (K + 1))),
    T.sizeL (L.map (W1 K)) = 3 * L.length + T.sizeL L
  | [] => rfl
  | c :: L => by
    simp only [List.map_cons, T.sizeL, W1, leaf1, T.size, List.length_cons]
    have := sizeL_map_W1 L
    omega

/-- Weighted size of a list of exponent trees. -/
def wsz (L : List (T (Fin (K + 1)))) : ℕ := T.sizeL L + 4 * L.length

theorem size_SW (L : List (T (Fin (K + 1)))) : (SW K L).size = 1 + wsz K L := by
  rw [SW, size_sumC, sizeL_map_W1, List.length_map, wsz]; omega

theorem wsz_append (A B : List (T (Fin (K + 1)))) : wsz K (A ++ B) = wsz K A + wsz K B := by
  simp only [wsz, sizeL_append, List.length_append]; ring

theorem wsz_flatten : ∀ Cs : List (List (T (Fin (K + 1)))),
    wsz K Cs.flatten = (Cs.map (wsz K)).sum
  | [] => rfl
  | C :: Cs => by rw [List.flatten_cons, wsz_append, wsz_flatten Cs, List.map_cons, List.sum_cons]

theorem sizeL_pn1 : ∀ (acc : List (T (Fin (K + 1)))) (Cs : List (List (T (Fin (K + 1))))),
    T.sizeL (pn1 K acc Cs) ≤ Cs.length * (1 + wsz K acc + wsz K Cs.flatten)
  | _, [] => by simp [pn1, T.sizeL]
  | acc, C :: rest => by
    have ih := sizeL_pn1 (acc ++ C) rest
    rw [wsz_append] at ih
    have e1 : T.sizeL (pn1 K acc (C :: rest)) =
        (1 + (wsz K acc + wsz K C)) + T.sizeL (pn1 K (acc ++ C) rest) := by
      rw [pn1, T.sizeL, size_SW, wsz_append]
    have e2 : wsz K (C :: rest).flatten = wsz K C + wsz K rest.flatten := by
      rw [List.flatten_cons, wsz_append]
    rw [e1, e2, List.length_cons]
    nlinarith

theorem sum_map_seven (l : List VT) : (l.map fun a => 7 * ts a).sum = 7 * (l.map ts).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem wsz_cl1_le : ∀ t : VT, wsz K (cl1 K t) ≤ 7 * ts t := by
  intro t
  induction t using VT.ind with
  | hz => rw [cl1_zero]; simp [wsz, T.sizeL]
  | ha p r ihp ihr => rw [cl1_add, wsz_append, ts_add]; omega
  | hp ℓ args γ iha ihγ =>
    have hsum : wsz K (args.map (cl1 K)).flatten ≤ 7 * (args.map ts).sum := by
      rw [wsz_flatten, List.map_map]
      have := sum_map_le (f := fun a => wsz K (cl1 K a)) (g := fun a => 7 * ts a)
        (l := args) (fun a ha => iha a ha)
      calc _ ≤ (args.map fun a => 7 * ts a).sum := this
        _ = 7 * (args.map ts).sum := sum_map_seven args
    rw [cl1_phi, ts_phi]
    split_ifs
    · simp only [wsz, T.sizeL, List.length_singleton] at ihγ ⊢
      rw [size_SW]
      simp only [wsz] at ihγ ⊢
      nlinarith
    · have hp := sizeL_pn1 K [] (args.map (cl1 K))
      have hpad : T.sizeL (pad1 K ℓ) ≤ 2 := by
        unfold pad1; split_ifs <;> simp [T.sizeL, leaf1, T.size]
      have hfull := size_SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)
      rw [wsz_append] at hfull
      simp only [wsz, T.sizeL, List.length_singleton, T.size, sizeL_append, List.length_map,
        List.length_nil, T.sizeL] at hp hpad hfull hsum ihγ ⊢
      nlinarith

/-- **Size of the code**: linear in the norm. -/
theorem size_E1_le (t : VT) : (E1 K t).size ≤ 7 * ts t + 1 := by
  rw [E1, size_SW]; have := wsz_cl1_le K t; omega

/-! ## `K + 1` labels: bad sequences from controlled descents -/

/-- **With `K + 1` labels** (one fewer than `Proof/CtrlDesc.lean`), every controlled descent of
slope `1/7` below `f_{K+1}(0)` gives a bad sequence of the weak kind (`i`-th tree of size
`≤ i + 1 + 7x`) of the same length. -/
theorem TREEk_ge_ctrlDescC (K x : ℕ) (l : List VT) (hl : CtrlDescC 7 x l)
    (hK : ∀ u ∈ l, u.repr < levelBase (K + 1) 0) :
    ∃ seq : List (T (Fin (K + 1))), BadWL (7 * x) seq ∧ seq.length = l.length := by
  obtain ⟨hnf, hdec⟩ := hl
  have hok : ∀ i (h : i < l.length), levOK K l[i] = true := fun i h =>
    levOK_of_repr_lt K _ (hnf i h).1 (hK _ (List.getElem_mem h))
  refine ⟨l.map (E1 K), ⟨fun i hi => ?_, fun i j hj hij => ?_⟩, by simp⟩
  · have hi' : i < l.length := by simpa using hi
    rw [List.getElem_map]
    have h1 := size_E1_le K l[i]
    have h2 := (hnf i hi').2
    have h3 : 7 * (i / 7) ≤ i := Nat.mul_div_le i 7
    omega
  · have hj : j < l.length := by simpa using hj
    rw [List.getElem_map, List.getElem_map]
    apply not_emb_of_v1_lt K
    rw [v1_E1 K _ (hnf j hj).1 (hok j hj), v1_E1 K _ (hnf i (hij.trans hj)).1 (hok i (hij.trans hj))]
    exact wv_strictMono_NF (hnf j hj).1 (hnf i (hij.trans hj)).1 (hdec i j hij hj)

end

end TreeLean
