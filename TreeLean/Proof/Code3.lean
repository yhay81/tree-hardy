import TreeLean.Proof.Code2

/-!
# A code with cheap unit arguments at positive levels

The code `E2` of `Proof/Code2.lean` spends two vertices on a child of value `1` (a successor
of a leaf) and one vertex on a child of value `0` (a leaf). At a vertex of positive label the
valuation here reads every child as at least `1`:

* label `0` is valued exactly as in `E2` (`step2`);
* label `a ≥ 1` has value `φ_a` of the children's values, each raised to at least `1`.

The code `E3` agrees with `E2` except at Veblen vertices of positive level: there a child of
value `0` is dropped and a child of value `1` is a single leaf. Zero arguments do not change a
Veblen value (`Phi_zero_cons`), so `E3` still carries the natural value `wv` (`v3_E3`) and
reflects the order (`E3_reflect`).

The saving is measured by the *gain* `G`: a level-`ℓ` vertex with `L ≥ 1` arguments (`ℓ ≥ 1`)
saves `(L+2)(ℓ+2) − 1` units below the norm, on top of what its components save
(`cost_cl3_le`, `size_E3_le`). At the level-`k` cap `φ_k(1,0^d)` of norm `(k+3)(d+3)` the
code has only `d+3` vertices.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## The valuation -/

open Classical in
/-- One step of the valuation: label `0` as in `step2`, label `a ≥ 1` a Veblen value of the
children raised to at least `1`. -/
def step3 (a : ℕ) (Ls : List (List Ordinal.{0})) : List Ordinal.{0} :=
  if a = 0 then step2 0 Ls else [phiVal (levelBase a) (Ls.map fun L => max 1 (S L))]

theorem step3_zero (Ls : List (List Ordinal.{0})) : step3 0 Ls = step2 0 Ls := by
  simp [step3]

theorem S_step3_pos {a : ℕ} (ha : a ≠ 0) (Ls : List (List Ordinal.{0})) :
    S (step3 a Ls) = phiVal (levelBase a) (Ls.map fun L => max 1 (S L)) := by
  unfold step3
  simp only [ha, ite_false]
  rw [S_singleton]
  obtain ⟨y, hy⟩ := Phi_mem_range ((sortDesc (Ls.map fun L => max 1 (S L))).tail.reverse)
    (nf_levelBase a) ((sortDesc (Ls.map fun L => max 1 (S L))).headD 0)
  rw [phiVal, ← hy]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  exact levelBase_eps b y

variable (K : ℕ)

mutual
  /-- The exponent list of a tree. -/
  def X3 : T (Fin (K + 1)) → List Ordinal.{0}
    | .node a ts => step3 a.val (X3L ts)
  def X3L : List (T (Fin (K + 1))) → List (List Ordinal.{0})
    | [] => []
    | t :: ts => X3 t :: X3L ts
end

theorem X3L_eq_map (ts : List (T (Fin (K + 1)))) : X3L K ts = ts.map (X3 K) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [X3L, ih]

theorem X3_node (a : Fin (K + 1)) (ts : List (T (Fin (K + 1)))) :
    X3 K (T.node a ts) = step3 a.val (ts.map (X3 K)) := by
  rw [X3, X3L_eq_map]

theorem X3_node0 (ts : List (T (Fin (K + 1)))) :
    X3 K (T.node 0 ts) = step2 0 (ts.map (X3 K)) := by
  rw [X3_node]; exact step3_zero _

/-- **The valuation.** -/
def v3 (t : T (Fin (K + 1))) : Ordinal.{0} := S (X3 K t)

theorem v3_node (a : Fin (K + 1)) (ts : List (T (Fin (K + 1)))) :
    v3 K (T.node a ts) = S (step3 a.val (ts.map (X3 K))) := by
  rw [v3, X3_node]

theorem map_S_X3 (ts : List (T (Fin (K + 1)))) : (ts.map (X3 K)).map S = ts.map (v3 K) := by
  rw [List.map_map]; rfl

theorem map_max_X3 (ts : List (T (Fin (K + 1)))) :
    (ts.map (X3 K)).map (fun L => max 1 (S L)) = ts.map (fun c => max 1 (v3 K c)) := by
  rw [List.map_map]; rfl

theorem v3_child_le (b : Fin (K + 1)) {c : T (Fin (K + 1))} {ts : List (T (Fin (K + 1)))}
    (hc : c ∈ ts) : v3 K c ≤ v3 K (T.node b ts) := by
  rw [v3_node]
  have hmem : X3 K c ∈ ts.map (X3 K) := List.mem_map_of_mem hc
  have hflat : v3 K c ≤ S (ts.map (X3 K)).flatten := S_le_flatten hmem
  by_cases hb : b.val = 0
  · rw [hb, step3_zero]
    by_cases h2 : (ts.map (X3 K)).length ≤ 2
    · exact ((S_step2_small h2).1 _ hmem).le
    · rw [S_step2_big (by omega)]
      exact (hflat.trans (lt_add_one_ord _).le).trans (le_max_left _ _)
  · rw [S_step3_pos hb, map_max_X3]
    exact (le_max_right _ _).trans
      (le_phiVal (nf_levelBase _) (List.mem_map_of_mem (f := fun c => max 1 (v3 K c)) hc))

/-- **Monotonicity.** Embeddable trees have non-decreasing values. -/
theorem v3_mono {s t : T (Fin (K + 1))} (e : T.Emb s t) : v3 K s ≤ v3 K t := by
  induction e with
  | @sub s b ts t hm _ ih => exact ih.trans (v3_child_le K b hm)
  | root a ss ts f hf _ ih =>
    rw [v3_node, v3_node]
    have hflat : S (ss.map (X3 K)).flatten ≤ S (ts.map (X3 K)).flatten :=
      S_flatten_inj (X3 K) (X3 K) ss ts f hf ih
    have hlen : ss.length ≤ ts.length := by
      simpa using Fintype.card_le_of_injective f hf
    by_cases ha : a.val = 0
    · rw [ha, step3_zero, step3_zero]
      have hphi : phiVal (levelBase 0) ((ss.map (X3 K)).map S) ≤
          phiVal (levelBase 0) ((ts.map (X3 K)).map S) := by
        rw [map_S_X3, map_S_X3]
        exact phiVal_mono_inj (nf_levelBase 0) _ _ ss ts f hf ih
      by_cases hs : ss.length ≤ 2
      · have hs' : (ss.map (X3 K)).length ≤ 2 := by simpa using hs
        by_cases ht : ts.length ≤ 2
        · have ht' : (ts.map (X3 K)).length ≤ 2 := by simpa using ht
          obtain ⟨hTch, hTflat, -⟩ := S_step2_small ht'
          rcases (S_step2_small hs').2.2 with h' | ⟨L, hL, h'⟩
          · rw [h']; exact hflat.trans hTflat
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hL
            obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hu
            have h1 : S (X3 K (ss.get i)) ≤ S (X3 K (ts.get (f i))) := ih i
            have h2 := hTch _ (List.mem_map_of_mem (List.get_mem ts (f i)))
            exact h'.trans (Order.add_one_le_of_lt (h1.trans_lt h2))
        · rw [S_step2_big (Ls := ts.map (X3 K)) (by simp; omega)]
          exact (S_step2_small_le hs').trans
            ((add_one_mono_ord hflat).trans (le_max_left _ _))
      · rw [S_step2_big (Ls := ss.map (X3 K)) (by simp; omega),
          S_step2_big (Ls := ts.map (X3 K)) (by simp; omega)]
        exact max_le_max (add_one_mono_ord hflat) hphi
    · rw [S_step3_pos ha, S_step3_pos ha, map_max_X3, map_max_X3]
      exact phiVal_mono_inj (nf_levelBase _) _ _ ss ts f hf
        (fun i => max_le_max le_rfl (ih i))

theorem not_emb_of_v3_lt {s t : T (Fin (K + 1))} (h : v3 K t < v3 K s) : ¬ T.Emb s t :=
  fun e => absurd (v3_mono K e) (not_le.2 h)

/-! ## Gadgets at label `0` -/

theorem X3_leaf : X3 K (leaf1 K) = [] := by
  rw [leaf1, X3_node0]; unfold step2; simp

theorem v3_leaf : v3 K (leaf1 K) = 0 := by rw [v3, X3_leaf, S_nil]

theorem X3_succ2 (c : T (Fin (K + 1))) : X3 K (succ2 K c) = X3 K c ++ [0] := by
  rw [succ2, X3_node0]; unfold step2; simp

theorem X3_pair {a b : T (Fin (K + 1))} (ha : X3 K a ≠ []) (hb : X3 K b ≠ []) :
    X3 K (T.node 0 [a, b]) = X3 K a ++ X3 K b := by
  rw [X3_node0]; unfold step2
  have h1 : S (X3 K a) < S (X3 K a ++ X3 K b) := S_lt_append_ne _ hb
  have h2 : S (X3 K b) < S (X3 K a ++ X3 K b) := by
    rw [S_append_comm]; exact S_lt_append_ne _ ha
  simp [not_le.2 h1, not_le.2 h2]

theorem X3_W1 (c : T (Fin (K + 1))) (hc : v3 K c + 1 ≤ ω ^ v3 K c) :
    X3 K (W1 K c) = [v3 K c] := by
  rw [W1, X3_node0]
  simp only [List.map_cons, List.map_nil, X3_leaf]
  have hflat : ([[], [], X3 K c] : List (List Ordinal.{0})).flatten = X3 K c := by simp
  have hmap : ([[], [], X3 K c] : List (List Ordinal.{0})).map S = [0, 0, S (X3 K c)] := by
    simp
  have hc' : S (X3 K c) + 1 ≤ ω ^ S (X3 K c) := hc
  unfold step2
  rw [hflat, hmap, phiVal_zz, S_append_zero]
  simp [hc', Ψ0_zz]
  rfl

theorem X3_comb2 : ∀ ws : List (T (Fin (K + 1))), (∀ w ∈ ws, X3 K w ≠ []) →
    X3 K (comb2 K ws) = (ws.map (X3 K)).flatten
  | [], _ => by rw [comb2, X3_leaf]; rfl
  | [w], _ => by simp [comb2]
  | w :: w' :: ws, h => by
    have ih := X3_comb2 (w' :: ws) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hne : X3 K (comb2 K (w' :: ws)) ≠ [] := by
      rw [ih]; simp [h w' (by simp)]
    rw [comb2, X3_pair K (h w (by simp)) hne, ih]; simp

theorem X3_path2 (c : T (Fin (K + 1))) : ∀ n, X3 K (path2 K n c) = X3 K c ++ List.replicate n 0
  | 0 => by simp [path2]
  | n + 1 => by rw [path2, X3_succ2, X3_path2 c n, List.replicate_succ', List.append_assoc]

/-! ## Sums of summand trees -/

/-- A summand: `none` is the summand `1`, `some w` a tree of value `ω^e`. -/
def ev3 : Option (T (Fin (K + 1))) → List Ordinal.{0}
  | none => [0]
  | some w => X3 K w

theorem perm_ev3 : ∀ L : List (Option (T (Fin (K + 1)))),
    ((L.map (ev3 K)).flatten).Perm
      (((L.filterMap id).map (X3 K)).flatten ++ List.replicate (nNone K L) 0)
  | [] => by simp [nNone]
  | none :: L => by
    have ih := perm_ev3 L
    simp only [List.map_cons, List.flatten_cons, ev3, List.filterMap_cons_none, id, nNone,
      List.replicate_succ, List.singleton_append]
    exact (ih.cons 0).trans List.perm_middle.symm
  | some w :: L => by
    have ih := perm_ev3 L
    have e : (some w :: L).filterMap id = w :: L.filterMap id := rfl
    rw [e]
    simp only [List.map_cons, List.flatten_cons, ev3, nNone, List.append_assoc]
    exact ih.append_left _

/-- Every summand carries a nonempty exponent list. -/
def Good3 (L : List (Option (T (Fin (K + 1))))) : Prop := ∀ o ∈ L, ev3 K o ≠ []

theorem good3_append {A B : List (Option (T (Fin (K + 1))))} (hA : Good3 K A)
    (hB : Good3 K B) : Good3 K (A ++ B) := fun o ho => by
  rcases List.mem_append.1 ho with h | h
  · exact hA o h
  · exact hB o h

theorem X3_SW2 (L : List (Option (T (Fin (K + 1))))) (hL : Good3 K L) :
    X3 K (SW2 K L) = ((L.filterMap id).map (X3 K)).flatten ++ List.replicate (nNone K L) 0 := by
  rw [SW2, X3_path2, X3_comb2]
  intro w hw
  obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.1 hw
  have := hL o ho
  simp only [id] at hoe
  subst hoe
  simpa [ev3] using this

theorem v3_SW2 (L : List (Option (T (Fin (K + 1))))) (hL : Good3 K L) :
    v3 K (SW2 K L) = S (L.map (ev3 K)).flatten := by
  rw [v3, X3_SW2 K L hL]; exact (S_congr (perm_ev3 K L)).symm

theorem mem_X3_SW2 (L : List (Option (T (Fin (K + 1))))) (hL : Good3 K L) {y : Ordinal.{0}}
    (hy : y ∈ X3 K (SW2 K L)) : y ∈ (L.map (ev3 K)).flatten := by
  rw [X3_SW2 K L hL] at hy; exact (perm_ev3 K L).mem_iff.2 hy

/-! ## The code -/

/-- The prefix lists of a list of summand lists. -/
def pl : List (Option (T (Fin (K + 1)))) → List (List (Option (T (Fin (K + 1))))) →
    List (List (Option (T (Fin (K + 1)))))
  | _, [] => []
  | acc, C :: rest => (acc ++ C) :: pl (acc ++ C) rest

/-- A child of a positive-level vertex: nothing for the sum `0`, a leaf for the sum `1`. -/
def rho : List (Option (T (Fin (K + 1)))) → Option (T (Fin (K + 1)))
  | [] => none
  | [none] => some (leaf1 K)
  | L => some (SW2 K L)

theorem rho_other {L : List (Option (T (Fin (K + 1))))} (h0 : L ≠ []) (h1 : L ≠ [none]) :
    rho K L = some (SW2 K L) := by
  match L, h0, h1 with
  | [some w], _, _ => rfl
  | none :: _ :: _, _, _ => rfl
  | some _ :: _ :: _, _, _ => rfl

/-- The summands of a term. -/
def cl3 : VT → List (Option (T (Fin (K + 1))))
  | VT.zero => []
  | VT.add p r => cl3 p ++ cl3 r
  | VT.phi ℓ args γ =>
    if ℓ = 0 ∧ args.all VT.isZ = true then
      (if γ.isZ = true then [none] else [some (W1 K (SW2 K (cl3 γ)))])
    else if ℓ = 0 then [some (T.node (lab1 K 0) (pad1 K 0 ++ pn2 K [] (args.map cl3) ++
      [SW2 K ((args.map cl3).flatten ++ cl3 γ)]))]
    else [some (T.node (lab1 K ℓ)
      ((pl K [] (args.map cl3) ++ [(args.map cl3).flatten ++ cl3 γ]).filterMap (rho K)))]

/-- **The code** of a term. -/
def E3 (t : VT) : T (Fin (K + 1)) := SW2 K (cl3 K t)

theorem cl3_zero : cl3 K VT.zero = [] := by rw [cl3]

theorem cl3_add (p r : VT) : cl3 K (VT.add p r) = cl3 K p ++ cl3 K r := by rw [cl3]

theorem cl3_phi (ℓ : ℕ) (args : List VT) (γ : VT) : cl3 K (VT.phi ℓ args γ) =
    if ℓ = 0 ∧ args.all VT.isZ = true then
      (if γ.isZ = true then [none] else [some (W1 K (SW2 K (cl3 K γ)))])
    else if ℓ = 0 then [some (T.node (lab1 K 0) (pad1 K 0 ++ pn2 K [] (args.map (cl3 K)) ++
      [SW2 K ((args.map (cl3 K)).flatten ++ cl3 K γ)]))]
    else [some (T.node (lab1 K ℓ)
      ((pl K [] (args.map (cl3 K)) ++ [(args.map (cl3 K)).flatten ++ cl3 K γ]).filterMap
        (rho K)))] := by
  rw [cl3]

theorem good3_flatten {Cs : List (List (Option (T (Fin (K + 1)))))}
    (h : ∀ C ∈ Cs, Good3 K C) : Good3 K Cs.flatten := fun o ho => by
  obtain ⟨C, hC, hoC⟩ := List.mem_flatten.1 ho
  exact h C hC o hoC

theorem pn2_map3 : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (L : List (List (Option (T (Fin (K + 1)))))), Good3 K acc → (∀ C ∈ L, Good3 K C) →
    (pn2 K acc L).map (v3 K) =
      psum (acc.map (ev3 K)).flatten (L.map fun C => (C.map (ev3 K)).flatten)
  | _, [], _, _ => rfl
  | acc, C :: rest, hacc, hL => by
    have hacc' : Good3 K (acc ++ C) := good3_append K hacc (hL C (by simp))
    rw [pn2, List.map_cons, v3_SW2 K _ hacc',
      pn2_map3 (acc ++ C) rest hacc' (fun C' h => hL C' (List.mem_cons_of_mem _ h)),
      List.map_cons, psum]
    simp [List.map_append, List.flatten_append]

theorem pn2_X3 : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (L : List (List (Option (T (Fin (K + 1)))))), Good3 K acc → (∀ C ∈ L, Good3 K C) →
    ∀ u ∈ pn2 K acc L, ∀ y ∈ X3 K u, y ∈ ((acc ++ L.flatten).map (ev3 K)).flatten
  | _, [], _, _, u, hu, _, _ => by simp [pn2] at hu
  | acc, C :: rest, hacc, hL, u, hu, y, hy => by
    have hacc' : Good3 K (acc ++ C) := good3_append K hacc (hL C (by simp))
    rw [pn2, List.mem_cons] at hu
    rcases hu with rfl | hu
    · have := mem_X3_SW2 K _ hacc' hy
      rw [List.flatten_cons, ← List.append_assoc, List.map_append, List.flatten_append]
      exact List.mem_append_left _ this
    · have := pn2_X3 (acc ++ C) rest hacc' (fun C' h => hL C' (List.mem_cons_of_mem _ h))
        u hu y hy
      rwa [List.flatten_cons, ← List.append_assoc]

/-- The value of a summand list. -/
def sval (Q : List (Option (T (Fin (K + 1))))) : Ordinal.{0} := S (Q.map (ev3 K)).flatten

theorem pl_map : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (L : List (List (Option (T (Fin (K + 1)))))),
    (pl K acc L).map (sval K) =
      psum (acc.map (ev3 K)).flatten (L.map fun C => (C.map (ev3 K)).flatten)
  | _, [] => rfl
  | acc, C :: rest => by
    rw [pl, List.map_cons, pl_map (acc ++ C) rest, List.map_cons, psum, sval]
    simp [List.map_append, List.flatten_append]

theorem pl_good : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (L : List (List (Option (T (Fin (K + 1)))))), Good3 K acc → (∀ C ∈ L, Good3 K C) →
    ∀ Q ∈ pl K acc L, Good3 K Q
  | _, [], _, _, Q, hQ => by simp [pl] at hQ
  | acc, C :: rest, hacc, hL, Q, hQ => by
    have hacc' : Good3 K (acc ++ C) := good3_append K hacc (hL C (by simp))
    rw [pl, List.mem_cons] at hQ
    rcases hQ with rfl | hQ
    · exact hacc'
    · exact pl_good (acc ++ C) rest hacc' (fun C' h => hL C' (List.mem_cons_of_mem _ h)) Q hQ

theorem S_pos_of_ne_nil {l : List Ordinal.{0}} (h : l ≠ []) : 0 < S l := by
  have := S_lt_append_ne [] h
  simpa using this

/-- A child of a positive-level vertex carries the value of its summand list, read as at
least `1`; exactly the zero sums are dropped. -/
theorem rho_val (Q : List (Option (T (Fin (K + 1))))) (hQ : Good3 K Q) :
    (Q = [] ∧ rho K Q = none ∧ sval K Q = 0) ∨
      (∃ c, rho K Q = some c ∧ max 1 (v3 K c) = sval K Q ∧ sval K Q ≠ 0) := by
  match Q, hQ with
  | [], _ => exact Or.inl ⟨rfl, rfl, by simp [sval]⟩
  | [none], _ =>
    refine Or.inr ⟨leaf1 K, rfl, ?_, ?_⟩
    · rw [v3_leaf]; simp [sval, ev3, S_singleton]
    · simp [sval, ev3, S_singleton]
  | o :: Q', hQ' =>
    have hne : ((o :: Q').map (ev3 K)).flatten ≠ [] := by
      simp only [List.map_cons, List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
      exact fun h => absurd h (hQ' o (by simp))
    have hpos := S_pos_of_ne_nil hne
    by_cases h1 : o :: Q' = [none]
    · rw [h1]
      refine Or.inr ⟨leaf1 K, rfl, ?_, ?_⟩
      · rw [v3_leaf]; simp [sval, ev3, S_singleton]
      · simp [sval, ev3, S_singleton]
    · refine Or.inr ⟨SW2 K (o :: Q'), rho_other K (by simp) h1, ?_, hpos.ne'⟩
      rw [v3_SW2 K _ hQ']
      exact max_eq_right (Order.one_le_iff_pos.2 hpos)

open Classical in
theorem filterMap_rho_val : ∀ Qs : List (List (Option (T (Fin (K + 1))))),
    (∀ Q ∈ Qs, Good3 K Q) →
    (Qs.filterMap (rho K)).map (fun c => max 1 (v3 K c)) =
      (Qs.map (sval K)).filter (fun x => x ≠ 0)
  | [], _ => rfl
  | Q :: Qs, h => by
    have ih := filterMap_rho_val Qs (fun Q' hQ' => h Q' (List.mem_cons_of_mem _ hQ'))
    rcases rho_val K Q (h Q (by simp)) with ⟨-, hr, hv⟩ | ⟨c, hr, hv, hne⟩
    · rw [List.filterMap_cons_none hr, ih, List.map_cons, List.filter_cons_of_neg (by simp [hv])]
    · rw [List.filterMap_cons_some hr, List.map_cons, ih, List.map_cons,
        List.filter_cons_of_pos (by simpa using hne), hv]

theorem phiVal_append_zero {g : Ordinal.{0} → Ordinal.{0}} (l : List Ordinal.{0}) :
    phiVal g (l ++ [0]) = phiVal g l := by
  have hsd : sortDesc (l ++ [0]) = sortDesc l ++ [0] := by
    rw [sortDesc_congr (List.Perm.append_right [0] (sortDesc_perm l).symm)]
    apply sortDesc_eq_of_pairwise
    rw [List.pairwise_append]
    refine ⟨sortDesc_pairwise _, by simp, fun a _ b hb => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rw [hb]; exact zero_le
  rw [phiVal, phiVal, hsd]
  rcases h : sortDesc l with _ | ⟨hd, tl⟩
  · simp
  · simp only [List.cons_append, List.tail_cons, List.headD_cons, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [Phi_zero_cons]

theorem phiVal_append_replicate_zero {g : Ordinal.{0} → Ordinal.{0}} (l : List Ordinal.{0}) :
    ∀ n, phiVal g (l ++ List.replicate n 0) = phiVal g l
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ', ← List.append_assoc, phiVal_append_zero,
      phiVal_append_replicate_zero l n]

theorem phiVal_perm {g : Ordinal.{0} → Ordinal.{0}} {l l' : List Ordinal.{0}}
    (h : l.Perm l') : phiVal g l = phiVal g l' := by
  rw [phiVal, phiVal, sortDesc_congr h]

open Classical in
/-- Dropping zero values does not change a Veblen value. -/
theorem phiVal_filter_ne_zero {g : Ordinal.{0} → Ordinal.{0}} (l : List Ordinal.{0}) :
    phiVal g (l.filter (fun x => x ≠ 0)) = phiVal g l := by
  have hp := List.filter_append_perm (fun x : Ordinal.{0} => decide (x ≠ 0)) l
  have hz : l.filter (fun x => !decide (x ≠ 0)) =
      List.replicate (l.filter (fun x => !decide (x ≠ 0))).length 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun b hb => ?_⟩
    simpa using (List.mem_filter.1 hb).2
  rw [← phiVal_perm hp, hz, phiVal_append_replicate_zero]

theorem flatten_map_flatten3 (Cs : List (List (Option (T (Fin (K + 1)))))) :
    ((Cs.flatten).map (ev3 K)).flatten = (Cs.map fun C => (C.map (ev3 K)).flatten).flatten := by
  rw [List.map_flatten, List.flatten_flatten, List.map_map]
  rfl

theorem good3_of_val {u : VT} (hu : (cl3 K u).map (ev3 K) = (ex u).map (fun x => [x])) :
    Good3 K (cl3 K u) := fun o ho => by
  have : ev3 K o ∈ (ex u).map (fun x => [x]) := hu ▸ List.mem_map_of_mem ho
  obtain ⟨x, -, hx⟩ := List.mem_map.1 this
  rw [← hx]; simp

theorem flatten_of_val3 {u : VT} (hu : (cl3 K u).map (ev3 K) = (ex u).map (fun x => [x])) :
    ((cl3 K u).map (ev3 K)).flatten = ex u := by
  rw [hu, flatten_map_singleton]

/-- **The code carries the natural value**, summand by summand. -/
theorem cl3_val : ∀ t : VT, NF t → levOK K t = true →
    (cl3 K t).map (ev3 K) = (ex t).map fun x => [x] := by
  intro t
  induction t using VT.ind with
  | hz => intro _ _; rw [cl3_zero, ex_zero]; rfl
  | ha p r ihp ihr =>
    intro hnf h
    obtain ⟨-, hp, hr, -⟩ := (NF_add_iff p r).1 hnf
    simp only [levOK, Bool.and_eq_true] at h
    rw [cl3_add, ex_add, List.map_append, ihp hp h.1, ihr hr h.2, List.map_append]
  | hp ℓ args γ iha ihγ =>
    intro hnf h
    have hnf' := (NF_phi_iff ℓ args γ).1 hnf
    simp only [levOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
      id_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
    obtain ⟨⟨hℓ, hargs⟩, hγ⟩ := h
    have hval : ∀ a ∈ args, (cl3 K a).map (ev3 K) = (ex a).map fun x => [x] :=
      fun a ha => iha a ha ((hnf'.1 a ha).1) (hargs a ha)
    have hγv := ihγ hnf'.2.1 hγ
    have hgA : ∀ C ∈ args.map (cl3 K), Good3 K C := by
      intro C hC
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hC
      exact good3_of_val K (hval a ha)
    have hgγ : Good3 K (cl3 K γ) := good3_of_val K hγv
    have hgF : Good3 K ((args.map (cl3 K)).flatten ++ cl3 K γ) :=
      good3_append K (good3_flatten K hgA) hgγ
    have hE : (args.map (cl3 K)).map (fun C => (C.map (ev3 K)).flatten) = args.map ex := by
      rw [List.map_map]
      exact List.map_congr_left (fun a ha => flatten_of_val3 K (hval a ha))
    have hF : (((args.map (cl3 K)).flatten ++ cl3 K γ).map (ev3 K)).flatten =
        (args.map ex).flatten ++ ex γ := by
      rw [List.map_append, List.flatten_append, flatten_map_flatten3, hE, flatten_of_val3 K hγv]
    rw [cl3_phi, ex_phi]
    have hsorted : phiVal (levelBase ℓ) (psum [] (args.map ex) ++
        [S ((args.map ex).flatten ++ ex γ)]) =
        Phi (levelBase ℓ) (psum [] (args.map ex)) (S ((args.map ex).flatten ++ ex γ)) :=
      phiVal_sorted (psum_pairwise _ _).1
        (fun y hy => by simpa using psum_le_last [] (args.map ex) (ex γ) y hy)
    split_ifs with hc hz h0
    · -- the summand `1`
      simp [ev3, ex_of_isZ hz]
    · -- the summand `ω^γ`
      have hzero : ∀ a ∈ args, a.isZ = true := by simpa [List.all_eq_true] using hc.2
      have hv : v3 K (SW2 K (cl3 K γ)) = S (ex γ) := by
        rw [v3_SW2 K _ hgγ, flatten_of_val3 K hγv]
      have hlt : wv γ < ω ^ wv γ := by
        have := ((nf_inv _ hnf).2 ℓ args γ rfl).2
        rwa [wv_phi_zeros ℓ hzero, hc.1, levelBase_zero_apply] at this
      have hguard : v3 K (SW2 K (cl3 K γ)) + 1 ≤ ω ^ v3 K (SW2 K (cl3 K γ)) := by
        rw [hv]; exact Order.add_one_le_of_lt hlt
      simp only [List.map_singleton, ev3, X3_W1 K _ hguard, hv]
    · -- a Veblen summand at level `0`
      subst h0
      rw [List.map_singleton, List.map_singleton]
      congr 1
      simp only [ev3]
      set ps := psum [] (args.map ex) with hps
      set full := S ((args.map ex).flatten ++ ex γ) with hfull
      set ch := pad1 K 0 ++ pn2 K [] (args.map (cl3 K)) ++
        [SW2 K ((args.map (cl3 K)).flatten ++ cl3 K γ)] with hchdef
      have hch : ch.map (v3 K) = (pad1 K 0).map (v3 K) ++ ps ++ [full] := by
        rw [hchdef, List.map_append, List.map_append,
          pn2_map3 K [] _ (fun o ho => by simp at ho) hgA, List.map_singleton, v3_SW2 K _ hgF,
          hF, hE]
        simp only [List.map_nil, List.flatten_nil]
        rfl
      have hlab : (lab1 K 0).val = 0 := lab1_val K (Nat.zero_le _)
      have hl0 : lab1 K 0 = 0 := Fin.ext hlab
      rw [hl0, X3_node0]
      have hpad : (pad1 K 0).map (v3 K) = [0, 0] := by simp [pad1, v3, X3_leaf]
      have hval : phiVal (levelBase 0) ([0, 0] ++ ps ++ [full]) =
          Phi (levelBase 0) ps full := by
        rw [← hsorted]
        have hs1 : (ps ++ [full] ++ [0, 0]).Perm ([0, 0] ++ ps ++ [full]) := by
          rw [List.append_assoc [0, 0]]; exact List.perm_append_comm
        rw [← phiVal_perm hs1, show ps ++ [full] ++ [0, 0] = ps ++ [full] ++ [0] ++ [0] by simp,
          phiVal_append_zero, phiVal_append_zero]
      have hV : ω ^ Phi (levelBase 0) ps full = Phi (levelBase 0) ps full := phiP_eps hc γ
      have hmapS : (ch.map (X3 K)).map S = [0, 0] ++ ps ++ [full] := by
        rw [map_S_X3, hch, hpad]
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
      have hX : ∀ y ∈ (ch.map (X3 K)).flatten, y ∈ (args.map ex).flatten ++ ex γ := by
        intro y hy
        obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hE'
        rcases List.mem_append.1 hu with hu | hu
        · rcases List.mem_append.1 hu with hu | hu
          · simp only [pad1, ite_true, List.mem_cons, List.not_mem_nil, or_false,
              or_self] at hu
            rw [hu, X3_leaf] at hyE; simp at hyE
          · have := pn2_X3 K [] _ (fun o ho => by simp at ho) hgA u hu y hyE
            rw [List.nil_append, flatten_map_flatten3, hE] at this
            exact List.mem_append_left _ this
        · rw [List.mem_singleton] at hu
          rw [hu] at hyE
          have := mem_X3_SW2 K _ hgF hyE
          rwa [hF] at this
      have hlt : S (ch.map (X3 K)).flatten < phiVal (levelBase 0) ((ch.map (X3 K)).map S) := by
        rw [hmapS, hval, ← hV]
        exact S_lt fun y hy => hexp y (hX y hy)
      have hlen3 : 3 ≤ (ch.map (X3 K)).length := by simp [hchdef, pad1]
      rw [step2_big_eps hlen3 (by rw [hmapS, hval]; exact hV) hlt, hmapS, hval]
    · -- a Veblen summand at positive level
      rw [List.map_singleton, List.map_singleton]
      congr 1
      simp only [ev3]
      set Qs := pl K [] (args.map (cl3 K)) ++ [(args.map (cl3 K)).flatten ++ cl3 K γ]
        with hQs
      have hgQ : ∀ Q ∈ Qs, Good3 K Q := by
        intro Q hQ
        rcases List.mem_append.1 hQ with hQ | hQ
        · exact pl_good K [] _ (fun o ho => by simp at ho) hgA Q hQ
        · rw [List.mem_singleton] at hQ; rw [hQ]; exact hgF
      have hQv : Qs.map (sval K) =
          psum [] (args.map ex) ++ [S ((args.map ex).flatten ++ ex γ)] := by
        rw [hQs, List.map_append, pl_map, List.map_singleton, sval, hF, hE]
        rfl
      have hlab : (lab1 K ℓ).val = ℓ := lab1_val K hℓ
      rw [X3_node, hlab]
      unfold step3
      simp only [h0, ite_false]
      rw [map_max_X3, filterMap_rho_val K Qs hgQ, phiVal_filter_ne_zero, hQv, hsorted]

/-- **The code carries the natural value.** -/
theorem v3_E3 (t : VT) (hnf : NF t) (h : levOK K t = true) : v3 K (E3 K t) = wv t := by
  have hv := cl3_val K t hnf h
  rw [E3, v3_SW2 K _ (good3_of_val K hv), flatten_of_val3 K hv]; rfl

/-- The code reflects the order below `f_{K+1}(0)`. -/
theorem E3_reflect {a b : VT} (ha : NF a) (hb : NF b) (hα : a.repr < levelBase (K + 1) 0)
    (hβ : b.repr < levelBase (K + 1) 0) (he : T.Emb (E3 K a) (E3 K b)) : a.repr ≤ b.repr := by
  apply le_of_not_gt
  intro hlt
  apply not_emb_of_v3_lt K _ he
  rw [v3_E3 K b hb (levOK_of_repr_lt K _ hb hβ), v3_E3 K a ha (levOK_of_repr_lt K _ ha hα)]
  exact wv_strictMono_NF hb ha hlt

/-! ## Size: the gain of positive-level vertices -/

/-- The gain of a term: a vertex of level `ℓ ≥ 1` with `L ≥ 1` arguments saves
`(L+2)(ℓ+2) − 1` units of norm, on top of its components. -/
def gain : VT → ℕ
  | VT.zero => 0
  | VT.add p r => gain p + gain r
  | VT.phi ℓ args γ =>
    (if ℓ = 0 ∨ args = [] then 0 else (args.length + 2) * (ℓ + 2) - 1) +
      (args.map gain).sum + gain γ

theorem gain_add (p r : VT) : gain (VT.add p r) = gain p + gain r := by rw [gain]

theorem gain_phi (ℓ : ℕ) (args : List VT) (γ : VT) : gain (VT.phi ℓ args γ) =
    (if ℓ = 0 ∨ args = [] then 0 else (args.length + 2) * (ℓ + 2) - 1) +
      (args.map gain).sum + gain γ := by rw [gain]

theorem gain_phi_zero {ℓ : ℕ} {args : List VT} {γ : VT} (h : ℓ = 0 ∨ args = []) :
    gain (VT.phi ℓ args γ) = (args.map gain).sum + gain γ := by
  rw [gain_phi]; simp [h]

theorem gain_phi_pos {ℓ : ℕ} {args : List VT} {γ : VT} (h0 : ℓ ≠ 0) (ha : args ≠ []) :
    gain (VT.phi ℓ args γ) = (args.length + 2) * (ℓ + 2) - 1 + (args.map gain).sum + gain γ := by
  rw [gain_phi]; simp [h0, ha]

/-- Norm units spent by a list of summands: `csz` plus one for each summand `1`. -/
def cost (L : List (Option (T (Fin (K + 1))))) : ℕ := csz K L + nNone K L

theorem cost_append (A B : List (Option (T (Fin (K + 1))))) :
    cost K (A ++ B) = cost K A + cost K B := by
  rw [cost, cost, cost, csz_append, nNone_append]; omega

theorem cost_flatten (Cs : List (List (Option (T (Fin (K + 1)))))) :
    cost K Cs.flatten = (Cs.map (cost K)).sum := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => rw [List.flatten_cons, cost_append, ih, List.map_cons, List.sum_cons]

/-- Size of an optional child. -/
def osz : Option (T (Fin (K + 1))) → ℕ
  | none => 0
  | some w => w.size

theorem size_comb2_ne : ∀ ws : List (T (Fin (K + 1))), ws ≠ [] →
    (comb2 K ws).size + 1 ≤ T.sizeL ws + ws.length
  | [], h => absurd rfl h
  | [w], _ => by simp [comb2, T.sizeL]
  | w :: w' :: ws, _ => by
    have ih := size_comb2_ne (w' :: ws) (by simp)
    simp only [comb2, T.size, T.sizeL, List.length_cons] at ih ⊢
    omega

theorem size_SW2_some (L : List (Option (T (Fin (K + 1))))) (h : L.filterMap id ≠ []) :
    (SW2 K L).size + 1 ≤ csz K L := by
  rw [SW2, size_path2, csz_eq]
  have := size_comb2_ne K (L.filterMap id) h
  omega

theorem nNone_of_filterMap_nil : ∀ L : List (Option (T (Fin (K + 1)))),
    L.filterMap id = [] → nNone K L = L.length
  | [], _ => rfl
  | none :: L, h => by
    have e : (none :: L).filterMap (id : Option (T (Fin (K + 1))) → _) = L.filterMap id := rfl
    rw [e] at h
    rw [nNone, nNone_of_filterMap_nil L h, List.length_cons]
  | some w :: L, h => by
    have e : (some w :: L).filterMap id = w :: L.filterMap id := rfl
    rw [e] at h; exact absurd h (by simp)

theorem osz_rho_lt (Q : List (Option (T (Fin (K + 1))))) (hQ : Q ≠ []) :
    osz K (rho K Q) + 1 ≤ cost K Q := by
  by_cases h1 : Q = [none]
  · subst h1; simp [rho, osz, cost, csz, nNone, leaf1, T.size, T.sizeL]
  · rw [rho_other K hQ h1, osz, cost]
    by_cases hs : Q.filterMap id = []
    · have hn := nNone_of_filterMap_nil K Q hs
      have hc := csz_eq K Q
      rw [hs] at hc
      simp only [T.sizeL, List.length_nil, Nat.add_zero] at hc
      have hsz : (SW2 K Q).size = nNone K Q + 1 := by
        rw [SW2, size_path2, hs]; simp [comb2, leaf1, T.size, T.sizeL]
      have hlen : 2 ≤ Q.length := by
        match Q, hQ, h1, hs with
        | [none], _, h1, _ => exact absurd rfl h1
        | [some w], _, _, hs => exact absurd hs (by simp)
        | _ :: _ :: _, _, _, _ => simp
      omega
    · have := size_SW2_some K Q hs
      omega

theorem osz_rho_le (Q : List (Option (T (Fin (K + 1))))) : osz K (rho K Q) ≤ cost K Q := by
  by_cases hQ : Q = []
  · subst hQ; simp [rho, osz]
  · have := osz_rho_lt K Q hQ; omega

theorem sizeL_filterMap_rho : ∀ Qs : List (List (Option (T (Fin (K + 1))))),
    T.sizeL (Qs.filterMap (rho K)) = (Qs.map fun Q => osz K (rho K Q)).sum
  | [] => by simp [T.sizeL]
  | Q :: Qs => by
    have ih := sizeL_filterMap_rho Qs
    cases h : rho K Q with
    | none => rw [List.filterMap_cons_none h, ih, List.map_cons, List.sum_cons, h, osz]; omega
    | some w =>
      rw [List.filterMap_cons_some h, T.sizeL, ih, List.map_cons, List.sum_cons, h, osz]

theorem sum_osz_le (B : ℕ) : ∀ Qs : List (List (Option (T (Fin (K + 1))))),
    (∀ Q ∈ Qs, osz K (rho K Q) + 1 ≤ B) →
    (Qs.map fun Q => osz K (rho K Q)).sum + Qs.length ≤ Qs.length * B
  | [], _ => by simp
  | Q :: Qs, h => by
    have ih := sum_osz_le B Qs (fun Q' hQ' => h Q' (List.mem_cons_of_mem _ hQ'))
    have hQ := h Q (by simp)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem length_pl : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (Cs : List (List (Option (T (Fin (K + 1)))))), (pl K acc Cs).length = Cs.length
  | _, [] => rfl
  | acc, C :: rest => by rw [pl, List.length_cons, length_pl, List.length_cons]

theorem cost_pl_le : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (Cs : List (List (Option (T (Fin (K + 1)))))),
    ∀ Q ∈ pl K acc Cs, cost K Q ≤ cost K acc + cost K Cs.flatten
  | _, [], Q, hQ => by simp [pl] at hQ
  | acc, C :: rest, Q, hQ => by
    rw [pl, List.mem_cons] at hQ
    rw [List.flatten_cons, cost_append]
    rcases hQ with rfl | hQ
    · rw [cost_append]; omega
    · have := cost_pl_le (acc ++ C) rest Q hQ
      rw [cost_append] at this; omega

theorem pl_ne_nil : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (Cs : List (List (Option (T (Fin (K + 1)))))), acc ≠ [] → ∀ Q ∈ pl K acc Cs, Q ≠ []
  | _, [], _, Q, hQ => by simp [pl] at hQ
  | acc, C :: rest, hacc, Q, hQ => by
    have hacc' : acc ++ C ≠ [] := by simp [hacc]
    rw [pl, List.mem_cons] at hQ
    rcases hQ with rfl | hQ
    · exact hacc'
    · exact pl_ne_nil (acc ++ C) rest hacc' Q hQ

theorem cl3_ne_nil : ∀ t : VT, t.isZ = false → cl3 K t ≠ [] := by
  intro t
  induction t using VT.ind with
  | hz => intro h; simp [isZ] at h
  | ha p r ihp ihr =>
    intro h
    rw [cl3_add]
    simp only [isZ, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · simp [ihp h]
    · simp [ihr h]
  | hp ℓ args γ _ _ =>
    intro _
    rw [cl3_phi]
    split_ifs <;> simp

/-- A nonzero term has norm plus number of unit summands at least `3`. -/
theorem three_le_ts_nNone3 : ∀ t : VT, t.isZ = false → 3 ≤ ts t + nNone K (cl3 K t) := by
  intro t
  induction t using VT.ind with
  | hz => intro h; simp [isZ] at h
  | ha p r ihp ihr =>
    intro h
    rw [cl3_add, nNone_append, ts_add]
    simp only [isZ, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · have := ihp h; omega
    · have := ihr h; omega
  | hp ℓ args γ _ _ =>
    intro _
    rw [cl3_phi, ts_phi]
    have h2 : 2 * (1 + ℓ + (args.map ts).sum + ts γ) ≤
        (args.length + 2) * (1 + ℓ + (args.map ts).sum + ts γ) :=
      Nat.mul_le_mul_right _ (by omega)
    split_ifs with hc hz h0
    · simp only [nNone]; omega
    · have hγ := two_le_ts γ (by simpa using hz)
      simp only [nNone]; omega
    · simp only [nNone]
      have : 1 ≤ (args.map ts).sum := by
        have hnz : args.all VT.isZ = false := by simpa [h0] using hc
        obtain ⟨a, ha, hza⟩ : ∃ a ∈ args, a.isZ = false := by simpa using hnz
        have := two_le_ts a hza
        have := le_sum_map_of_mem (f := ts) ha
        omega
      omega
    · simp only [nNone]; omega

/-- **The gain bound**: the summands cost at most the norm minus the gain. -/
theorem cost_cl3_le : ∀ t : VT, NF t → cost K (cl3 K t) + gain t ≤ ts t := by
  intro t
  induction t using VT.ind with
  | hz => intro _; simp [cl3_zero, cost, csz, nNone, gain, ts]
  | ha p r ihp ihr =>
    intro hnf
    obtain ⟨-, hp, hr, -⟩ := (NF_add_iff p r).1 hnf
    rw [cl3_add, cost_append, gain_add, ts_add]
    have := ihp hp; have := ihr hr; omega
  | hp ℓ args γ iha ihγ =>
    intro hnf
    have hnf' := (NF_phi_iff ℓ args γ).1 hnf
    have hA : ∀ a ∈ args, cost K (cl3 K a) + gain a ≤ ts a :=
      fun a ha => iha a ha (hnf'.1 a ha).1
    have hγ := ihγ hnf'.2.1
    have hCU : cost K (args.map (cl3 K)).flatten + (args.map gain).sum ≤ (args.map ts).sum := by
      rw [cost_flatten, List.map_map, ← List.sum_map_add]
      exact sum_map_le (fun a ha => hA a ha)
    rw [ts_phi]
    set k := args.length with hk
    set Sg := (args.map ts).sum with hSg
    set Ga := (args.map gain).sum with hGa
    set Cf := cost K (args.map (cl3 K)).flatten with hCf
    have h2 : 2 * (1 + ℓ + Sg + ts γ) ≤ (k + 2) * (1 + ℓ + Sg + ts γ) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [cl3_phi]
    split_ifs with hc hz h0
    · -- the summand `1`
      rw [gain_phi_zero (Or.inl hc.1)]
      simp only [cost, csz, nNone] at hγ ⊢
      omega
    · -- the summand `ω^γ`
      rw [gain_phi_zero (Or.inl hc.1)]
      have hγ3 := three_le_ts_nNone3 K γ (by simpa using hz)
      have hs := size_SW2 K (cl3 K γ)
      simp only [cost, csz, nNone, size_W1] at hγ ⊢
      omega
    · -- a Veblen summand at level `0`
      subst h0
      rw [gain_phi_zero (Or.inl rfl)]
      simp only [cost, csz, nNone]
      set C := csz K (args.map (cl3 K)).flatten
      set U := nNone K (args.map (cl3 K)).flatten
      have hCU' : C + U = Cf := rfl
      have hp := sizeL_pn2 K [] (args.map (cl3 K))
      have e : k * (1 + csz K [] + C) = k + k * C := by simp [csz]; ring
      simp only [List.length_map] at hp
      rw [e] at hp
      have hfull := size_SW2 K ((args.map (cl3 K)).flatten ++ cl3 K γ)
      rw [csz_append] at hfull
      have hroot : (T.node (lab1 K 0) (pad1 K 0 ++ pn2 K [] (args.map (cl3 K)) ++
          [SW2 K ((args.map (cl3 K)).flatten ++ cl3 K γ)])).size =
          1 + T.sizeL (pad1 K 0) + T.sizeL (pn2 K [] (args.map (cl3 K))) +
            (SW2 K ((args.map (cl3 K)).flatten ++ cl3 K γ)).size := by
        rw [T.size, sizeL_append, sizeL_append, T.sizeL, T.sizeL]; ring
      rw [hroot]
      have hpad : T.sizeL (pad1 K 0) = 2 := by simp [pad1, T.sizeL, leaf1, T.size]
      rw [hpad]
      have hkC : k * C ≤ k * Sg := Nat.mul_le_mul_left k (by omega)
      have hexp : (k + 2) * (1 + 0 + Sg + ts γ) = (k + 2) + k * Sg + 2 * Sg + (k + 2) * ts γ := by
        ring
      have hγk : ts γ ≤ (k + 2) * ts γ := Nat.le_mul_of_pos_left _ (by omega)
      have hnz : args.all VT.isZ = false := by simpa using hc
      obtain ⟨a, ha, hza⟩ : ∃ a ∈ args, a.isZ = false := by simpa using hnz
      have h3 := three_le_ts_nNone3 K a hza
      have hta := le_sum_map_of_mem (f := ts) ha
      have hua : nNone K (cl3 K a) ≤ U := by
        show _ ≤ nNone K (args.map (cl3 K)).flatten
        rw [nNone_flatten, List.map_map]
        exact le_sum_map_of_mem (f := fun a => nNone K (cl3 K a)) ha
      simp only [cost] at hγ
      omega
    · -- a Veblen summand at positive level
      have hsz : cost K [some (T.node (lab1 K ℓ)
          ((pl K [] (args.map (cl3 K)) ++ [(args.map (cl3 K)).flatten ++ cl3 K γ]).filterMap
            (rho K)))] =
          2 + ((pl K [] (args.map (cl3 K))).map fun Q => osz K (rho K Q)).sum +
            osz K (rho K ((args.map (cl3 K)).flatten ++ cl3 K γ)) := by
        simp only [cost, csz, nNone, T.size, sizeL_filterMap_rho, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton]
        omega
      rw [hsz]
      rcases hargs : args with _ | ⟨a, as⟩
      · -- no arguments
        rw [gain_phi_zero (Or.inr rfl)]
        have hk0 : k = 0 := by rw [hk, hargs]; rfl
        simp only [List.map_nil, List.flatten_nil, List.nil_append, pl, List.sum_nil]
          at hγ ⊢
        have hF := osz_rho_le K (cl3 K γ)
        have hS0 : Sg = 0 := by simp [Sg, hargs]
        rw [hk0, hS0] at h2 ⊢
        omega
      · -- a leading nonzero argument
        rw [gain_phi_pos h0 (by simp)]
        have ha0 : a ≠ VT.zero := by simpa [hargs] using hnf'.2.2.2
        have hza : a.isZ = false := NF_ne_zero_isZ (hnf'.1 a (by simp [hargs])).1 ha0
        have hcl := cl3_ne_nil K a hza
        have hta := le_sum_map_of_mem (f := ts) (show a ∈ args by simp [hargs])
        have h2a := two_le_ts a hza
        rw [← hargs]
        have hne : ∀ Q ∈ pl K [] (args.map (cl3 K)), Q ≠ [] := by
          rw [hargs, List.map_cons, pl]
          intro Q hQ
          rw [List.mem_cons] at hQ
          rcases hQ with rfl | hQ
          · simpa using hcl
          · exact pl_ne_nil K _ _ (by simpa using hcl) Q hQ
        have hpl : ∀ Q ∈ pl K [] (args.map (cl3 K)), osz K (rho K Q) + 1 ≤ Cf := by
          intro Q hQ
          have h1 := osz_rho_lt K Q (hne Q hQ)
          have h2 := cost_pl_le K [] _ Q hQ
          simp only [cost, csz, nNone] at h2
          rw [hCf]; simp only [cost] at h1 ⊢; omega
        have hsum := sum_osz_le K Cf _ hpl
        rw [length_pl, List.length_map] at hsum
        have hFne : (args.map (cl3 K)).flatten ++ cl3 K γ ≠ [] := by simp [hargs, hcl]
        have hF := osz_rho_lt K _ hFne
        rw [cost_append] at hF
        have hkC : k * Cf ≤ k * Sg := Nat.mul_le_mul_left k (by omega)
        have hexp : (k + 2) * (1 + ℓ + Sg + ts γ) =
            (k + 2) * (ℓ + 1) + k * Sg + 2 * Sg + (k + 2) * ts γ := by ring
        have hl2 : (k + 2) * (ℓ + 2) = (k + 2) * (ℓ + 1) + k + 2 := by ring
        have hγk : ts γ ≤ (k + 2) * ts γ := Nat.le_mul_of_pos_left _ (by omega)
        rw [← hk] at hsum ⊢
        omega

/-- **Size of the code**: at most the norm plus one, minus the gain. -/
theorem size_E3_le (t : VT) (ht : NF t) : (E3 K t).size + gain t ≤ ts t + 1 := by
  rw [E3]
  have := size_SW2 K (cl3 K t)
  have := cost_cl3_le K t ht
  simp only [cost] at this
  omega

end

end TreeLean
