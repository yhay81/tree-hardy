import TreeLean.Proof.Code3

/-!
# A code with cheap unit arguments at level zero

The code `E3` of `Proof/Code3.lean` reads the children of a positive-level vertex as at least
`1`, so a child of value `1` is a single leaf there. At level `0` it keeps the code `E2`, whose
Veblen vertices carry two padding leaves of value `0`. With one label every Veblen vertex has
level `0`, so `E3` saves nothing.

Here the valuation of a label-`0` vertex depends on its arity:

* at most three children: as in `E2` (`step2`), so the gadgets for `1`, `ω^x` and sums are
  unchanged;
* at least four children: a guarded Veblen value of the children, each raised to at least `1`;
* label `a ≥ 1` as in `E3` (`step3`).

A level-`0` Veblen term with `L ≥ 3` arguments is coded like a positive-level one: its children
are the `L + 1` prefix sums of the arguments, each at least `1` because the leading argument of
a normal form is nonzero, and a prefix sum `1` is a single leaf. With `L ∈ {1, 2}` it keeps
`3 − (L+1)` padding leaves and three children. The code `E4` carries the natural value `wv`
(`v4_E4`) and reflects the order (`E4_reflect`).

The *gain* `gain4` counts the saving: a vertex of level `ℓ` with `L` arguments, where `L ≥ 1`
if `ℓ ≥ 1` and `L ≥ 3` if `ℓ = 0`, saves `(L+2)(ℓ+2) − 1` units below the norm
(`cost_cl4_le`, `size_E4_le`). At the level-`0` cap `φ(1,0^d)` of norm `3(d+3)` the code has
only `d+3` vertices.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## The valuation -/

open Classical in
/-- One step of the valuation. -/
def step4 (a : ℕ) (Ls : List (List Ordinal.{0})) : List Ordinal.{0} :=
  if a = 0 then
    if Ls.length ≤ 3 then step2 0 Ls
    else if S (Ls.flatten ++ [0]) ≤ phiVal (levelBase 0) (Ls.map fun L => max 1 (S L)) then
      [Ψ0 (Ls.map fun L => max 1 (S L))]
    else Ls.flatten ++ [0]
  else step3 a Ls

theorem step4_small {Ls : List (List Ordinal.{0})} (h : Ls.length ≤ 3) :
    step4 0 Ls = step2 0 Ls := by
  simp [step4, h]

theorem S_step4_pos {a : ℕ} (ha : a ≠ 0) (Ls : List (List Ordinal.{0})) :
    S (step4 a Ls) = phiVal (levelBase a) (Ls.map fun L => max 1 (S L)) := by
  rw [← S_step3_pos ha]; simp [step4, ha]

theorem S_step4_big {Ls : List (List Ordinal.{0})} (h : 4 ≤ Ls.length) :
    S (step4 0 Ls) =
      max (S Ls.flatten + 1) (phiVal (levelBase 0) (Ls.map fun L => max 1 (S L))) := by
  unfold step4
  simp only [ite_true, show ¬ Ls.length ≤ 3 by omega, ite_false]
  split_ifs with hg
  · rw [S_append_zero] at hg
    rw [S_singleton, Ψ0_spec, max_eq_right hg]
  · rw [S_append_zero] at hg ⊢
    rw [max_eq_left (not_le.1 hg).le]

/-- A label-`0` vertex of arity at least four whose value is an epsilon number above the sum
of its children. -/
theorem step4_big_eps {Ls : List (List Ordinal.{0})} (h4 : 4 ≤ Ls.length)
    (hV : ω ^ phiVal (levelBase 0) (Ls.map fun L => max 1 (S L)) =
      phiVal (levelBase 0) (Ls.map fun L => max 1 (S L)))
    (hlt : S Ls.flatten < phiVal (levelBase 0) (Ls.map fun L => max 1 (S L))) :
    step4 0 Ls = [phiVal (levelBase 0) (Ls.map fun L => max 1 (S L))] := by
  unfold step4
  have hg : S (Ls.flatten ++ [0]) ≤ phiVal (levelBase 0) (Ls.map fun L => max 1 (S L)) := by
    rw [S_append_zero]; exact Order.add_one_le_of_lt hlt
  simp only [ite_true, show ¬ Ls.length ≤ 3 by omega, ite_false, hg]
  unfold Ψ0
  simp [hV]

variable (K : ℕ)

mutual
  /-- The exponent list of a tree. -/
  def X4 : T (Fin (K + 1)) → List Ordinal.{0}
    | .node a ts => step4 a.val (X4L ts)
  def X4L : List (T (Fin (K + 1))) → List (List Ordinal.{0})
    | [] => []
    | t :: ts => X4 t :: X4L ts
end

theorem X4L_eq_map (ts : List (T (Fin (K + 1)))) : X4L K ts = ts.map (X4 K) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [X4L, ih]

theorem X4_node (a : Fin (K + 1)) (ts : List (T (Fin (K + 1)))) :
    X4 K (T.node a ts) = step4 a.val (ts.map (X4 K)) := by
  rw [X4, X4L_eq_map]

theorem X4_node0 {ts : List (T (Fin (K + 1)))} (h : ts.length ≤ 3) :
    X4 K (T.node 0 ts) = step2 0 (ts.map (X4 K)) := by
  rw [X4_node]; exact step4_small (by simpa using h)

/-- **The valuation.** -/
def v4 (t : T (Fin (K + 1))) : Ordinal.{0} := S (X4 K t)

theorem v4_node (a : Fin (K + 1)) (ts : List (T (Fin (K + 1)))) :
    v4 K (T.node a ts) = S (step4 a.val (ts.map (X4 K))) := by
  rw [v4, X4_node]

theorem map_S_X4 (ts : List (T (Fin (K + 1)))) : (ts.map (X4 K)).map S = ts.map (v4 K) := by
  rw [List.map_map]; rfl

theorem map_max_X4 (ts : List (T (Fin (K + 1)))) :
    (ts.map (X4 K)).map (fun L => max 1 (S L)) = ts.map (fun c => max 1 (v4 K c)) := by
  rw [List.map_map]; rfl

/-- The value of a label-`0` vertex of arity at least three. -/
theorem S_step4_ge3 {Ls : List (List Ordinal.{0})} (h : 3 ≤ Ls.length) :
    S (step4 0 Ls) = max (S Ls.flatten + 1) (phiVal (levelBase 0)
      (Ls.map fun L => if Ls.length ≤ 3 then S L else max 1 (S L))) := by
  by_cases h3 : Ls.length ≤ 3
  · rw [step4_small h3, S_step2_big h]; simp [h3]
  · rw [S_step4_big (by omega)]; simp [h3]

theorem v4_child_le (b : Fin (K + 1)) {c : T (Fin (K + 1))} {ts : List (T (Fin (K + 1)))}
    (hc : c ∈ ts) : v4 K c ≤ v4 K (T.node b ts) := by
  rw [v4_node]
  have hmem : X4 K c ∈ ts.map (X4 K) := List.mem_map_of_mem hc
  have hflat : v4 K c ≤ S (ts.map (X4 K)).flatten := S_le_flatten hmem
  by_cases hb : b.val = 0
  · rw [hb]
    by_cases h2 : (ts.map (X4 K)).length ≤ 2
    · rw [step4_small (by omega)]
      exact ((S_step2_small h2).1 _ hmem).le
    · rw [S_step4_ge3 (by omega)]
      exact (hflat.trans (lt_add_one_ord _).le).trans (le_max_left _ _)
  · rw [S_step4_pos hb, map_max_X4]
    exact (le_max_right _ _).trans
      (le_phiVal (nf_levelBase _) (List.mem_map_of_mem (f := fun c => max 1 (v4 K c)) hc))

/-- **Monotonicity.** Embeddable trees have non-decreasing values. -/
theorem v4_mono {s t : T (Fin (K + 1))} (e : T.Emb s t) : v4 K s ≤ v4 K t := by
  induction e with
  | @sub s b ts t hm _ ih => exact ih.trans (v4_child_le K b hm)
  | root a ss ts f hf _ ih =>
    rw [v4_node, v4_node]
    have hflat : S (ss.map (X4 K)).flatten ≤ S (ts.map (X4 K)).flatten :=
      S_flatten_inj (X4 K) (X4 K) ss ts f hf ih
    have hlen : ss.length ≤ ts.length := by
      simpa using Fintype.card_le_of_injective f hf
    by_cases ha : a.val = 0
    · rw [ha]
      by_cases hs : ss.length ≤ 2
      · have hs' : (ss.map (X4 K)).length ≤ 2 := by simpa using hs
        rw [step4_small (by omega)]
        by_cases ht : ts.length ≤ 2
        · have ht' : (ts.map (X4 K)).length ≤ 2 := by simpa using ht
          rw [step4_small (by omega)]
          obtain ⟨hTch, hTflat, -⟩ := S_step2_small ht'
          rcases (S_step2_small hs').2.2 with h' | ⟨L, hL, h'⟩
          · rw [h']; exact hflat.trans hTflat
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hL
            obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hu
            have h1 : S (X4 K (ss.get i)) ≤ S (X4 K (ts.get (f i))) := ih i
            have h2 := hTch _ (List.mem_map_of_mem (List.get_mem ts (f i)))
            exact h'.trans (Order.add_one_le_of_lt (h1.trans_lt h2))
        · rw [S_step4_ge3 (Ls := ts.map (X4 K)) (by simp; omega)]
          exact (S_step2_small_le hs').trans
            ((add_one_mono_ord hflat).trans (le_max_left _ _))
      · rw [S_step4_ge3 (Ls := ss.map (X4 K)) (by simp; omega),
          S_step4_ge3 (Ls := ts.map (X4 K)) (by simp; omega)]
        refine max_le_max (add_one_mono_ord hflat) ?_
        simp only [List.length_map, List.map_map]
        apply phiVal_mono_inj (nf_levelBase 0) _ _ ss ts f hf
        intro i
        have hi : v4 K (ss.get i) ≤ v4 K (ts.get (f i)) := ih i
        simp only [Function.comp_apply]
        split_ifs with h1 h2 h2
        · exact hi
        · exact hi.trans (le_max_right _ _)
        · omega
        · exact max_le_max le_rfl hi
    · rw [S_step4_pos ha, S_step4_pos ha, map_max_X4, map_max_X4]
      exact phiVal_mono_inj (nf_levelBase _) _ _ ss ts f hf
        (fun i => max_le_max le_rfl (ih i))

theorem not_emb_of_v4_lt {s t : T (Fin (K + 1))} (h : v4 K t < v4 K s) : ¬ T.Emb s t :=
  fun e => absurd (v4_mono K e) (not_le.2 h)

/-! ## Gadgets at label `0` -/

theorem X4_leaf : X4 K (leaf1 K) = [] := by
  rw [leaf1, X4_node0 K (by simp)]; unfold step2; simp

theorem v4_leaf : v4 K (leaf1 K) = 0 := by rw [v4, X4_leaf, S_nil]

theorem X4_succ2 (c : T (Fin (K + 1))) : X4 K (succ2 K c) = X4 K c ++ [0] := by
  rw [succ2, X4_node0 K (by simp)]; unfold step2; simp

theorem X4_pair {a b : T (Fin (K + 1))} (ha : X4 K a ≠ []) (hb : X4 K b ≠ []) :
    X4 K (T.node 0 [a, b]) = X4 K a ++ X4 K b := by
  rw [X4_node0 K (by simp)]; unfold step2
  have h1 : S (X4 K a) < S (X4 K a ++ X4 K b) := S_lt_append_ne _ hb
  have h2 : S (X4 K b) < S (X4 K a ++ X4 K b) := by
    rw [S_append_comm]; exact S_lt_append_ne _ ha
  simp [not_le.2 h1, not_le.2 h2]

theorem X4_W1 (c : T (Fin (K + 1))) (hc : v4 K c + 1 ≤ ω ^ v4 K c) :
    X4 K (W1 K c) = [v4 K c] := by
  rw [W1, X4_node0 K (by simp)]
  simp only [List.map_cons, List.map_nil, X4_leaf]
  have hflat : ([[], [], X4 K c] : List (List Ordinal.{0})).flatten = X4 K c := by simp
  have hmap : ([[], [], X4 K c] : List (List Ordinal.{0})).map S = [0, 0, S (X4 K c)] := by
    simp
  have hc' : S (X4 K c) + 1 ≤ ω ^ S (X4 K c) := hc
  unfold step2
  rw [hflat, hmap, phiVal_zz, S_append_zero]
  simp [hc', Ψ0_zz]
  rfl

theorem X4_comb2 : ∀ ws : List (T (Fin (K + 1))), (∀ w ∈ ws, X4 K w ≠ []) →
    X4 K (comb2 K ws) = (ws.map (X4 K)).flatten
  | [], _ => by rw [comb2, X4_leaf]; rfl
  | [w], _ => by simp [comb2]
  | w :: w' :: ws, h => by
    have ih := X4_comb2 (w' :: ws) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hne : X4 K (comb2 K (w' :: ws)) ≠ [] := by
      rw [ih]; simp [h w' (by simp)]
    rw [comb2, X4_pair K (h w (by simp)) hne, ih]; simp

theorem X4_path2 (c : T (Fin (K + 1))) : ∀ n, X4 K (path2 K n c) = X4 K c ++ List.replicate n 0
  | 0 => by simp [path2]
  | n + 1 => by rw [path2, X4_succ2, X4_path2 c n, List.replicate_succ', List.append_assoc]

/-! ## Sums of summand trees -/

/-- A summand: `none` is the summand `1`, `some w` a tree of value `ω^e`. -/
def ev4 : Option (T (Fin (K + 1))) → List Ordinal.{0}
  | none => [0]
  | some w => X4 K w

theorem perm_ev4 : ∀ L : List (Option (T (Fin (K + 1)))),
    ((L.map (ev4 K)).flatten).Perm
      (((L.filterMap id).map (X4 K)).flatten ++ List.replicate (nNone K L) 0)
  | [] => by simp [nNone]
  | none :: L => by
    have ih := perm_ev4 L
    simp only [List.map_cons, List.flatten_cons, ev4, List.filterMap_cons_none, id, nNone,
      List.replicate_succ, List.singleton_append]
    exact (ih.cons 0).trans List.perm_middle.symm
  | some w :: L => by
    have ih := perm_ev4 L
    have e : (some w :: L).filterMap id = w :: L.filterMap id := rfl
    rw [e]
    simp only [List.map_cons, List.flatten_cons, ev4, nNone, List.append_assoc]
    exact ih.append_left _

/-- Every summand carries a nonempty exponent list. -/
def Good4 (L : List (Option (T (Fin (K + 1))))) : Prop := ∀ o ∈ L, ev4 K o ≠ []

theorem good4_append {A B : List (Option (T (Fin (K + 1))))} (hA : Good4 K A)
    (hB : Good4 K B) : Good4 K (A ++ B) := fun o ho => by
  rcases List.mem_append.1 ho with h | h
  · exact hA o h
  · exact hB o h

theorem X4_SW2 (L : List (Option (T (Fin (K + 1))))) (hL : Good4 K L) :
    X4 K (SW2 K L) = ((L.filterMap id).map (X4 K)).flatten ++ List.replicate (nNone K L) 0 := by
  rw [SW2, X4_path2, X4_comb2]
  intro w hw
  obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.1 hw
  have := hL o ho
  simp only [id] at hoe
  subst hoe
  simpa [ev4] using this

theorem v4_SW2 (L : List (Option (T (Fin (K + 1))))) (hL : Good4 K L) :
    v4 K (SW2 K L) = S (L.map (ev4 K)).flatten := by
  rw [v4, X4_SW2 K L hL]; exact (S_congr (perm_ev4 K L)).symm

theorem mem_X4_SW2 (L : List (Option (T (Fin (K + 1))))) (hL : Good4 K L) {y : Ordinal.{0}}
    (hy : y ∈ X4 K (SW2 K L)) : y ∈ (L.map (ev4 K)).flatten := by
  rw [X4_SW2 K L hL] at hy; exact (perm_ev4 K L).mem_iff.2 hy

/-! ## The code -/

/-- Padding of a level-`0` Veblen vertex with one or two arguments, up to three children. -/
def pad4 (n : ℕ) : List (T (Fin (K + 1))) := List.replicate (2 - n) (leaf1 K)

/-- The summands of a term. -/
def cl4 : VT → List (Option (T (Fin (K + 1))))
  | VT.zero => []
  | VT.add p r => cl4 p ++ cl4 r
  | VT.phi ℓ args γ =>
    if ℓ = 0 ∧ args.all VT.isZ = true then
      (if γ.isZ = true then [none] else [some (W1 K (SW2 K (cl4 γ)))])
    else if ℓ = 0 ∧ args.length < 3 then [some (T.node (lab1 K 0) (pad4 K args.length ++
      pn2 K [] (args.map cl4) ++ [SW2 K ((args.map cl4).flatten ++ cl4 γ)]))]
    else [some (T.node (lab1 K ℓ)
      ((pl K [] (args.map cl4) ++ [(args.map cl4).flatten ++ cl4 γ]).filterMap (rho K)))]

/-- **The code** of a term. -/
def E4 (t : VT) : T (Fin (K + 1)) := SW2 K (cl4 K t)

theorem cl4_zero : cl4 K VT.zero = [] := by rw [cl4]

theorem cl4_add (p r : VT) : cl4 K (VT.add p r) = cl4 K p ++ cl4 K r := by rw [cl4]

theorem cl4_phi (ℓ : ℕ) (args : List VT) (γ : VT) : cl4 K (VT.phi ℓ args γ) =
    if ℓ = 0 ∧ args.all VT.isZ = true then
      (if γ.isZ = true then [none] else [some (W1 K (SW2 K (cl4 K γ)))])
    else if ℓ = 0 ∧ args.length < 3 then [some (T.node (lab1 K 0) (pad4 K args.length ++
      pn2 K [] (args.map (cl4 K)) ++ [SW2 K ((args.map (cl4 K)).flatten ++ cl4 K γ)]))]
    else [some (T.node (lab1 K ℓ)
      ((pl K [] (args.map (cl4 K)) ++ [(args.map (cl4 K)).flatten ++ cl4 K γ]).filterMap
        (rho K)))] := by
  rw [cl4]

theorem good4_flatten {Cs : List (List (Option (T (Fin (K + 1)))))}
    (h : ∀ C ∈ Cs, Good4 K C) : Good4 K Cs.flatten := fun o ho => by
  obtain ⟨C, hC, hoC⟩ := List.mem_flatten.1 ho
  exact h C hC o hoC

theorem pn2_map4 : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (L : List (List (Option (T (Fin (K + 1)))))), Good4 K acc → (∀ C ∈ L, Good4 K C) →
    (pn2 K acc L).map (v4 K) =
      psum (acc.map (ev4 K)).flatten (L.map fun C => (C.map (ev4 K)).flatten)
  | _, [], _, _ => rfl
  | acc, C :: rest, hacc, hL => by
    have hacc' : Good4 K (acc ++ C) := good4_append K hacc (hL C (by simp))
    rw [pn2, List.map_cons, v4_SW2 K _ hacc',
      pn2_map4 (acc ++ C) rest hacc' (fun C' h => hL C' (List.mem_cons_of_mem _ h)),
      List.map_cons, psum]
    simp [List.map_append, List.flatten_append]

theorem pn2_X4 : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (L : List (List (Option (T (Fin (K + 1)))))), Good4 K acc → (∀ C ∈ L, Good4 K C) →
    ∀ u ∈ pn2 K acc L, ∀ y ∈ X4 K u, y ∈ ((acc ++ L.flatten).map (ev4 K)).flatten
  | _, [], _, _, u, hu, _, _ => by simp [pn2] at hu
  | acc, C :: rest, hacc, hL, u, hu, y, hy => by
    have hacc' : Good4 K (acc ++ C) := good4_append K hacc (hL C (by simp))
    rw [pn2, List.mem_cons] at hu
    rcases hu with rfl | hu
    · have := mem_X4_SW2 K _ hacc' hy
      rw [List.flatten_cons, ← List.append_assoc, List.map_append, List.flatten_append]
      exact List.mem_append_left _ this
    · have := pn2_X4 (acc ++ C) rest hacc' (fun C' h => hL C' (List.mem_cons_of_mem _ h))
        u hu y hy
      rwa [List.flatten_cons, ← List.append_assoc]

/-- The value of a summand list. -/
def sval4 (Q : List (Option (T (Fin (K + 1))))) : Ordinal.{0} := S (Q.map (ev4 K)).flatten

theorem pl_map4 : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (L : List (List (Option (T (Fin (K + 1)))))),
    (pl K acc L).map (sval4 K) =
      psum (acc.map (ev4 K)).flatten (L.map fun C => (C.map (ev4 K)).flatten)
  | _, [] => rfl
  | acc, C :: rest => by
    rw [pl, List.map_cons, pl_map4 (acc ++ C) rest, List.map_cons, psum, sval4]
    simp [List.map_append, List.flatten_append]

theorem pl_good4 : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (L : List (List (Option (T (Fin (K + 1)))))), Good4 K acc → (∀ C ∈ L, Good4 K C) →
    ∀ Q ∈ pl K acc L, Good4 K Q
  | _, [], _, _, Q, hQ => by simp [pl] at hQ
  | acc, C :: rest, hacc, hL, Q, hQ => by
    have hacc' : Good4 K (acc ++ C) := good4_append K hacc (hL C (by simp))
    rw [pl, List.mem_cons] at hQ
    rcases hQ with rfl | hQ
    · exact hacc'
    · exact pl_good4 (acc ++ C) rest hacc' (fun C' h => hL C' (List.mem_cons_of_mem _ h)) Q hQ

/-- A child of a positive-level vertex carries the value of its summand list, read as at
least `1`; exactly the zero sums are dropped. -/
theorem rho_val4 (Q : List (Option (T (Fin (K + 1))))) (hQ : Good4 K Q) :
    (Q = [] ∧ rho K Q = none ∧ sval4 K Q = 0) ∨
      (∃ c, rho K Q = some c ∧ max 1 (v4 K c) = sval4 K Q ∧ sval4 K Q ≠ 0) := by
  match Q, hQ with
  | [], _ => exact Or.inl ⟨rfl, rfl, by simp [sval4]⟩
  | [none], _ =>
    refine Or.inr ⟨leaf1 K, rfl, ?_, ?_⟩
    · rw [v4_leaf]; simp [sval4, ev4, S_singleton]
    · simp [sval4, ev4, S_singleton]
  | o :: Q', hQ' =>
    have hne : ((o :: Q').map (ev4 K)).flatten ≠ [] := by
      simp only [List.map_cons, List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
      exact fun h => absurd h (hQ' o (by simp))
    have hpos := S_pos_of_ne_nil hne
    by_cases h1 : o :: Q' = [none]
    · rw [h1]
      refine Or.inr ⟨leaf1 K, rfl, ?_, ?_⟩
      · rw [v4_leaf]; simp [sval4, ev4, S_singleton]
      · simp [sval4, ev4, S_singleton]
    · refine Or.inr ⟨SW2 K (o :: Q'), rho_other K (by simp) h1, ?_, hpos.ne'⟩
      rw [v4_SW2 K _ hQ']
      exact max_eq_right (Order.one_le_iff_pos.2 hpos)

open Classical in
theorem filterMap_rho_val4 : ∀ Qs : List (List (Option (T (Fin (K + 1))))),
    (∀ Q ∈ Qs, Good4 K Q) →
    (Qs.filterMap (rho K)).map (fun c => max 1 (v4 K c)) =
      (Qs.map (sval4 K)).filter (fun x => x ≠ 0)
  | [], _ => rfl
  | Q :: Qs, h => by
    have ih := filterMap_rho_val4 Qs (fun Q' hQ' => h Q' (List.mem_cons_of_mem _ hQ'))
    rcases rho_val4 K Q (h Q (by simp)) with ⟨-, hr, hv⟩ | ⟨c, hr, hv, hne⟩
    · rw [List.filterMap_cons_none hr, ih, List.map_cons, List.filter_cons_of_neg (by simp [hv])]
    · rw [List.filterMap_cons_some hr, List.map_cons, ih, List.map_cons,
        List.filter_cons_of_pos (by simpa using hne), hv]

theorem flatten_map_flatten4 (Cs : List (List (Option (T (Fin (K + 1)))))) :
    ((Cs.flatten).map (ev4 K)).flatten = (Cs.map fun C => (C.map (ev4 K)).flatten).flatten := by
  rw [List.map_flatten, List.flatten_flatten, List.map_map]
  rfl

theorem good4_of_val {u : VT} (hu : (cl4 K u).map (ev4 K) = (ex u).map (fun x => [x])) :
    Good4 K (cl4 K u) := fun o ho => by
  have : ev4 K o ∈ (ex u).map (fun x => [x]) := hu ▸ List.mem_map_of_mem ho
  obtain ⟨x, -, hx⟩ := List.mem_map.1 this
  rw [← hx]; simp

theorem flatten_of_val4 {u : VT} (hu : (cl4 K u).map (ev4 K) = (ex u).map (fun x => [x])) :
    ((cl4 K u).map (ev4 K)).flatten = ex u := by
  rw [hu, flatten_map_singleton]

theorem cl4_ne_nil : ∀ t : VT, t.isZ = false → cl4 K t ≠ [] := by
  intro t
  induction t using VT.ind with
  | hz => intro h; simp [isZ] at h
  | ha p r ihp ihr =>
    intro h
    rw [cl4_add]
    simp only [isZ, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · simp [ihp h]
    · simp [ihr h]
  | hp ℓ args γ _ _ =>
    intro _
    rw [cl4_phi]
    split_ifs <;> simp

theorem length_pn2 : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (Cs : List (List (Option (T (Fin (K + 1)))))), (pn2 K acc Cs).length = Cs.length
  | _, [] => rfl
  | acc, C :: rest => by rw [pn2, List.length_cons, length_pn2, List.length_cons]

theorem mem_pl : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (Cs : List (List (Option (T (Fin (K + 1)))))),
    ∀ Q ∈ pl K acc Cs, ∀ o ∈ Q, o ∈ acc ++ Cs.flatten
  | _, [], Q, hQ, _, _ => by simp [pl] at hQ
  | acc, C :: rest, Q, hQ, o, ho => by
    rw [pl, List.mem_cons] at hQ
    rcases hQ with rfl | hQ
    · rw [List.flatten_cons, ← List.append_assoc]; exact List.mem_append_left _ ho
    · have := mem_pl (acc ++ C) rest Q hQ o ho
      rwa [List.flatten_cons, ← List.append_assoc]

theorem rho_isSome {Q : List (Option (T (Fin (K + 1))))} (h : Q ≠ []) :
    ∃ c, rho K Q = some c := by
  by_cases h1 : Q = [none]
  · subst h1; exact ⟨_, rfl⟩
  · exact ⟨_, rho_other K h h1⟩

theorem length_filterMap_rho : ∀ Qs : List (List (Option (T (Fin (K + 1))))),
    (∀ Q ∈ Qs, Q ≠ []) → (Qs.filterMap (rho K)).length = Qs.length
  | [], _ => rfl
  | Q :: Qs, h => by
    obtain ⟨c, hc⟩ := rho_isSome K (h Q (by simp))
    rw [List.filterMap_cons_some hc, List.length_cons, List.length_cons,
      length_filterMap_rho Qs (fun Q' hQ' => h Q' (List.mem_cons_of_mem _ hQ'))]

theorem rho_X4 {Q : List (Option (T (Fin (K + 1))))} (hQ : Good4 K Q) {c : T (Fin (K + 1))}
    (hc : rho K Q = some c) : ∀ y ∈ X4 K c, y ∈ (Q.map (ev4 K)).flatten := by
  intro y hy
  by_cases h0 : Q = []
  · subst h0; simp [rho] at hc
  by_cases h1 : Q = [none]
  · subst h1
    simp only [rho, Option.some.injEq] at hc
    subst hc; rw [X4_leaf] at hy; simp at hy
  · rw [rho_other K h0 h1, Option.some.injEq] at hc
    subst hc; exact mem_X4_SW2 K Q hQ hy

/-- **The code carries the natural value**, summand by summand. -/
theorem cl4_val : ∀ t : VT, NF t → levOK K t = true →
    (cl4 K t).map (ev4 K) = (ex t).map fun x => [x] := by
  intro t
  induction t using VT.ind with
  | hz => intro _ _; rw [cl4_zero, ex_zero]; rfl
  | ha p r ihp ihr =>
    intro hnf h
    obtain ⟨-, hp, hr, -⟩ := (NF_add_iff p r).1 hnf
    simp only [levOK, Bool.and_eq_true] at h
    rw [cl4_add, ex_add, List.map_append, ihp hp h.1, ihr hr h.2, List.map_append]
  | hp ℓ args γ iha ihγ =>
    intro hnf h
    have hnf' := (NF_phi_iff ℓ args γ).1 hnf
    simp only [levOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
      id_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
    obtain ⟨⟨hℓ, hargs⟩, hγ⟩ := h
    have hval : ∀ a ∈ args, (cl4 K a).map (ev4 K) = (ex a).map fun x => [x] :=
      fun a ha => iha a ha ((hnf'.1 a ha).1) (hargs a ha)
    have hγv := ihγ hnf'.2.1 hγ
    have hgA : ∀ C ∈ args.map (cl4 K), Good4 K C := by
      intro C hC
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hC
      exact good4_of_val K (hval a ha)
    have hgγ : Good4 K (cl4 K γ) := good4_of_val K hγv
    have hgF : Good4 K ((args.map (cl4 K)).flatten ++ cl4 K γ) :=
      good4_append K (good4_flatten K hgA) hgγ
    have hE : (args.map (cl4 K)).map (fun C => (C.map (ev4 K)).flatten) = args.map ex := by
      rw [List.map_map]
      exact List.map_congr_left (fun a ha => flatten_of_val4 K (hval a ha))
    have hF : (((args.map (cl4 K)).flatten ++ cl4 K γ).map (ev4 K)).flatten =
        (args.map ex).flatten ++ ex γ := by
      rw [List.map_append, List.flatten_append, flatten_map_flatten4, hE, flatten_of_val4 K hγv]
    rw [cl4_phi, ex_phi]
    have hsorted : phiVal (levelBase ℓ) (psum [] (args.map ex) ++
        [S ((args.map ex).flatten ++ ex γ)]) =
        Phi (levelBase ℓ) (psum [] (args.map ex)) (S ((args.map ex).flatten ++ ex γ)) :=
      phiVal_sorted (psum_pairwise _ _).1
        (fun y hy => by simpa using psum_le_last [] (args.map ex) (ex γ) y hy)
    have hexp : ¬(ℓ = 0 ∧ args.all VT.isZ = true) → ∀ y ∈ (args.map ex).flatten ++ ex γ,
        y < Phi (levelBase ℓ) (psum [] (args.map ex)) (S ((args.map ex).flatten ++ ex γ)) := by
      intro hc y hy
      rw [← wv_phi ℓ args γ]
      have hinv := (nf_inv _ hnf).2 ℓ args γ rfl
      have hlt : ω ^ y < ω ^ wv (VT.phi ℓ args γ) := by
        rw [wv_phi_eps hc γ]
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hE'
          exact (le_S hyE).trans_lt (hinv.1 a ha)
        · exact (le_S hy).trans_lt hinv.2
      exact (opow_lt_opow_iff_right one_lt_omega0).1 hlt
    split_ifs with hc hz h0
    · -- the summand `1`
      simp [ev4, ex_of_isZ hz]
    · -- the summand `ω^γ`
      have hzero : ∀ a ∈ args, a.isZ = true := by simpa [List.all_eq_true] using hc.2
      have hv : v4 K (SW2 K (cl4 K γ)) = S (ex γ) := by
        rw [v4_SW2 K _ hgγ, flatten_of_val4 K hγv]
      have hlt : wv γ < ω ^ wv γ := by
        have := ((nf_inv _ hnf).2 ℓ args γ rfl).2
        rwa [wv_phi_zeros ℓ hzero, hc.1, levelBase_zero_apply] at this
      have hguard : v4 K (SW2 K (cl4 K γ)) + 1 ≤ ω ^ v4 K (SW2 K (cl4 K γ)) := by
        rw [hv]; exact Order.add_one_le_of_lt hlt
      simp only [List.map_singleton, ev4, X4_W1 K _ hguard, hv]
    · -- a Veblen summand at level `0` with one or two arguments
      obtain ⟨rfl, hL3⟩ := h0
      have hL1 : args ≠ [] := by rintro rfl; simp at hc
      have hL1' : 1 ≤ args.length := List.length_pos_iff.2 hL1
      rw [List.map_singleton, List.map_singleton]
      congr 1
      simp only [ev4]
      set ps := psum [] (args.map ex) with hps
      set full := S ((args.map ex).flatten ++ ex γ) with hfull
      set ch := pad4 K args.length ++ pn2 K [] (args.map (cl4 K)) ++
        [SW2 K ((args.map (cl4 K)).flatten ++ cl4 K γ)] with hchdef
      have hch : ch.map (v4 K) = (pad4 K args.length).map (v4 K) ++ ps ++ [full] := by
        rw [hchdef, List.map_append, List.map_append,
          pn2_map4 K [] _ (fun o ho => by simp at ho) hgA, List.map_singleton, v4_SW2 K _ hgF,
          hF, hE]
        simp only [List.map_nil, List.flatten_nil]
        rfl
      have hchlen : ch.length = 3 := by
        simp only [hchdef, List.length_append, pad4, List.length_replicate, length_pn2,
          List.length_map, List.length_singleton]
        omega
      have hl0 : lab1 K 0 = 0 := Fin.ext (lab1_val K (Nat.zero_le _))
      rw [hl0, X4_node0 K (by omega)]
      have hpad : (pad4 K args.length).map (v4 K) = List.replicate (2 - args.length) 0 := by
        simp [pad4, v4_leaf]
      have hval : phiVal (levelBase 0) (List.replicate (2 - args.length) 0 ++ ps ++ [full]) =
          Phi (levelBase 0) ps full := by
        rw [← hsorted]
        have hs1 : (ps ++ [full] ++ List.replicate (2 - args.length) 0).Perm
            (List.replicate (2 - args.length) 0 ++ ps ++ [full]) := by
          rw [List.append_assoc (List.replicate _ _)]; exact List.perm_append_comm
        rw [← phiVal_perm hs1, phiVal_append_replicate_zero]
      have hV : ω ^ Phi (levelBase 0) ps full = Phi (levelBase 0) ps full := phiP_eps hc γ
      have hmapS : (ch.map (X4 K)).map S = List.replicate (2 - args.length) 0 ++ ps ++ [full] := by
        rw [map_S_X4, hch, hpad]
      have hX : ∀ y ∈ (ch.map (X4 K)).flatten, y ∈ (args.map ex).flatten ++ ex γ := by
        intro y hy
        obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hE'
        rcases List.mem_append.1 hu with hu | hu
        · rcases List.mem_append.1 hu with hu | hu
          · rw [List.eq_of_mem_replicate hu, X4_leaf] at hyE; simp at hyE
          · have := pn2_X4 K [] _ (fun o ho => by simp at ho) hgA u hu y hyE
            rw [List.nil_append, flatten_map_flatten4, hE] at this
            exact List.mem_append_left _ this
        · rw [List.mem_singleton] at hu
          rw [hu] at hyE
          have := mem_X4_SW2 K _ hgF hyE
          rwa [hF] at this
      have hlt : S (ch.map (X4 K)).flatten < phiVal (levelBase 0) ((ch.map (X4 K)).map S) := by
        rw [hmapS, hval, ← hV]
        exact S_lt fun y hy => hexp hc y (hX y hy)
      have hlen3 : 3 ≤ (ch.map (X4 K)).length := by rw [List.length_map, hchlen]
      rw [step2_big_eps hlen3 (by rw [hmapS, hval]; exact hV) hlt, hmapS, hval]
    · -- a Veblen summand at positive level, or at level `0` with at least three arguments
      rw [List.map_singleton, List.map_singleton]
      congr 1
      simp only [ev4]
      set Qs := pl K [] (args.map (cl4 K)) ++ [(args.map (cl4 K)).flatten ++ cl4 K γ]
        with hQs
      have hgQ : ∀ Q ∈ Qs, Good4 K Q := by
        intro Q hQ
        rcases List.mem_append.1 hQ with hQ | hQ
        · exact pl_good4 K [] _ (fun o ho => by simp at ho) hgA Q hQ
        · rw [List.mem_singleton] at hQ; rw [hQ]; exact hgF
      have hQv : Qs.map (sval4 K) =
          psum [] (args.map ex) ++ [S ((args.map ex).flatten ++ ex γ)] := by
        rw [hQs, List.map_append, pl_map4, List.map_singleton, sval4, hF, hE]
        rfl
      have hmaxv : phiVal (levelBase ℓ) (((Qs.filterMap (rho K)).map (X4 K)).map
          fun L => max 1 (S L)) =
          Phi (levelBase ℓ) (psum [] (args.map ex)) (S ((args.map ex).flatten ++ ex γ)) := by
        rw [map_max_X4, filterMap_rho_val4 K Qs hgQ, phiVal_filter_ne_zero, hQv, hsorted]
      by_cases hl : ℓ = 0
      · subst hl
        have hL3 : 3 ≤ args.length := by
          by_contra h3; exact h0 ⟨rfl, by omega⟩
        obtain ⟨a, as, hargs⟩ : ∃ a as, args = a :: as := by
          rcases args with _ | ⟨a, as⟩
          · simp at hL3
          · exact ⟨a, as, rfl⟩
        have ha0 : a ≠ VT.zero := by simpa [hargs] using hnf'.2.2.2
        have hza : a.isZ = false := NF_ne_zero_isZ (hnf'.1 a (by simp [hargs])).1 ha0
        have hcl := cl4_ne_nil K a hza
        have hne : ∀ Q ∈ Qs, Q ≠ [] := by
          intro Q hQ
          rcases List.mem_append.1 hQ with hQ | hQ
          · rw [hargs, List.map_cons, pl] at hQ
            rw [List.mem_cons] at hQ
            rcases hQ with rfl | hQ
            · simpa using hcl
            · exact pl_ne_nil K _ _ (by simpa using hcl) Q hQ
          · rw [List.mem_singleton] at hQ; rw [hQ, hargs]; simp [hcl]
        have hlenQ : ((Qs.filterMap (rho K)).map (X4 K)).length = args.length + 1 := by
          rw [List.length_map, length_filterMap_rho K Qs hne, hQs, List.length_append,
            length_pl, List.length_map, List.length_singleton]
        have hX : ∀ y ∈ ((Qs.filterMap (rho K)).map (X4 K)).flatten,
            y ∈ (args.map ex).flatten ++ ex γ := by
          intro y hy
          obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
          obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hE'
          obtain ⟨Q, hQ, hQc⟩ := List.mem_filterMap.1 hc'
          have hyQ := rho_X4 K (hgQ Q hQ) hQc y hyE
          rcases List.mem_append.1 hQ with hQ | hQ
          · obtain ⟨E', hE'', hyE'⟩ := List.mem_flatten.1 hyQ
            obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hE''
            have ho' := mem_pl K [] _ Q hQ o ho
            rw [List.nil_append] at ho'
            have : y ∈ (((args.map (cl4 K)).flatten).map (ev4 K)).flatten :=
              List.mem_flatten.2 ⟨_, List.mem_map_of_mem ho', hyE'⟩
            rw [flatten_map_flatten4, hE] at this
            exact List.mem_append_left _ this
          · rw [List.mem_singleton] at hQ
            rw [hQ, hF] at hyQ
            exact hyQ
        have hV := phiP_eps hc γ
        have hlt : S ((Qs.filterMap (rho K)).map (X4 K)).flatten <
            phiVal (levelBase 0) (((Qs.filterMap (rho K)).map (X4 K)).map
              fun L => max 1 (S L)) := by
          rw [hmaxv, ← hV]
          exact S_lt fun y hy => hexp hc y (hX y hy)
        have hl0 : lab1 K 0 = 0 := Fin.ext (lab1_val K (Nat.zero_le _))
        rw [hl0, X4_node]
        show step4 0 _ = _
        rw [step4_big_eps (by omega) (by rw [hmaxv]; exact hV) hlt, hmaxv]
      · have hlab : (lab1 K ℓ).val = ℓ := lab1_val K hℓ
        rw [X4_node, hlab]
        unfold step4
        simp only [hl, ite_false]
        unfold step3
        simp only [hl, ite_false]
        rw [map_max_X4, filterMap_rho_val4 K Qs hgQ, phiVal_filter_ne_zero, hQv, hsorted]

/-- **The code carries the natural value.** -/
theorem v4_E4 (t : VT) (hnf : NF t) (h : levOK K t = true) : v4 K (E4 K t) = wv t := by
  have hv := cl4_val K t hnf h
  rw [E4, v4_SW2 K _ (good4_of_val K hv), flatten_of_val4 K hv]; rfl

/-- The code reflects the order below `f_{K+1}(0)`. -/
theorem E4_reflect {a b : VT} (ha : NF a) (hb : NF b) (hα : a.repr < levelBase (K + 1) 0)
    (hβ : b.repr < levelBase (K + 1) 0) (he : T.Emb (E4 K a) (E4 K b)) : a.repr ≤ b.repr := by
  apply le_of_not_gt
  intro hlt
  apply not_emb_of_v4_lt K _ he
  rw [v4_E4 K b hb (levOK_of_repr_lt K _ hb hβ), v4_E4 K a ha (levOK_of_repr_lt K _ ha hα)]
  exact wv_strictMono_NF hb ha hlt

/-! ## Size: the gain of Veblen vertices -/

/-- The gain of a term: a vertex of level `ℓ` with `L` arguments, where `L ≥ 1` if `ℓ ≥ 1`
and `L ≥ 3` if `ℓ = 0`, saves `(L+2)(ℓ+2) − 1` units of norm, on top of its components. -/
def gain4 : VT → ℕ
  | VT.zero => 0
  | VT.add p r => gain4 p + gain4 r
  | VT.phi ℓ args γ =>
    (if (ℓ = 0 ∧ args.length < 3) ∨ args = [] then 0 else (args.length + 2) * (ℓ + 2) - 1) +
      (args.map gain4).sum + gain4 γ

theorem gain4_add (p r : VT) : gain4 (VT.add p r) = gain4 p + gain4 r := by rw [gain4]

theorem gain4_phi (ℓ : ℕ) (args : List VT) (γ : VT) : gain4 (VT.phi ℓ args γ) =
    (if (ℓ = 0 ∧ args.length < 3) ∨ args = [] then 0 else (args.length + 2) * (ℓ + 2) - 1) +
      (args.map gain4).sum + gain4 γ := by rw [gain4]

theorem gain4_phi_zero {ℓ : ℕ} {args : List VT} {γ : VT}
    (h : (ℓ = 0 ∧ args.length < 3) ∨ args = []) :
    gain4 (VT.phi ℓ args γ) = (args.map gain4).sum + gain4 γ := by
  rw [gain4_phi]; simp [h]

theorem gain4_phi_pos {ℓ : ℕ} {args : List VT} {γ : VT} (h0 : ¬(ℓ = 0 ∧ args.length < 3))
    (ha : args ≠ []) :
    gain4 (VT.phi ℓ args γ) = (args.length + 2) * (ℓ + 2) - 1 + (args.map gain4).sum + gain4 γ := by
  rw [gain4_phi]; simp [h0, ha]

theorem sizeL_replicate_leaf : ∀ n, T.sizeL (List.replicate n (leaf1 K)) = n
  | 0 => by simp [T.sizeL]
  | n + 1 => by
    rw [List.replicate_succ, T.sizeL, sizeL_replicate_leaf n]
    simp [leaf1, T.size, T.sizeL]; omega

/-- A normal form whose arguments are all zero has no arguments. -/
theorem args_nil_of_allZ {ℓ : ℕ} {args : List VT} {γ : VT} (hnf : NF (VT.phi ℓ args γ))
    (h : args.all VT.isZ = true) : args = [] := by
  have hnf' := (NF_phi_iff ℓ args γ).1 hnf
  rcases hargs : args with _ | ⟨a, as⟩
  · rfl
  · exfalso
    have ha0 : a ≠ VT.zero := by simpa [hargs] using hnf'.2.2.2
    have hza := NF_ne_zero_isZ (hnf'.1 a (by simp [hargs])).1 ha0
    have : a.isZ = true := by
      rw [hargs] at h; simp only [List.all_cons, Bool.and_eq_true] at h; exact h.1
    rw [hza] at this; exact absurd this (by decide)

/-- A nonzero term has norm plus number of unit summands at least `3`. -/
theorem three_le_ts_nNone4 : ∀ t : VT, t.isZ = false → 3 ≤ ts t + nNone K (cl4 K t) := by
  intro t
  induction t using VT.ind with
  | hz => intro h; simp [isZ] at h
  | ha p r ihp ihr =>
    intro h
    rw [cl4_add, nNone_append, ts_add]
    simp only [isZ, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · have := ihp h; omega
    · have := ihr h; omega
  | hp ℓ args γ _ _ =>
    intro _
    rw [cl4_phi, ts_phi]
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
    · simp only [nNone]
      have h3 : 3 ≤ (args.length + 2) * (1 + ℓ) := by
        by_cases hl : ℓ = 0
        · have : 3 ≤ args.length := by
            by_contra h; exact h0 ⟨hl, by omega⟩
          subst hl; nlinarith
        · have := Nat.pos_of_ne_zero hl
          nlinarith
      have := Nat.mul_le_mul_left (args.length + 2)
        (show 1 + ℓ ≤ 1 + ℓ + (args.map ts).sum + ts γ by omega)
      omega

/-- **The gain bound**: the summands cost at most the norm minus the gain. -/
theorem cost_cl4_le : ∀ t : VT, NF t → cost K (cl4 K t) + gain4 t ≤ ts t := by
  intro t
  induction t using VT.ind with
  | hz => intro _; simp [cl4_zero, cost, csz, nNone, gain4, ts]
  | ha p r ihp ihr =>
    intro hnf
    obtain ⟨-, hp, hr, -⟩ := (NF_add_iff p r).1 hnf
    rw [cl4_add, cost_append, gain4_add, ts_add]
    have := ihp hp; have := ihr hr; omega
  | hp ℓ args γ iha ihγ =>
    intro hnf
    have hnf' := (NF_phi_iff ℓ args γ).1 hnf
    have hA : ∀ a ∈ args, cost K (cl4 K a) + gain4 a ≤ ts a :=
      fun a ha => iha a ha (hnf'.1 a ha).1
    have hγ := ihγ hnf'.2.1
    have hCU : cost K (args.map (cl4 K)).flatten + (args.map gain4).sum ≤ (args.map ts).sum := by
      rw [cost_flatten, List.map_map, ← List.sum_map_add]
      exact sum_map_le (fun a ha => hA a ha)
    rw [ts_phi]
    set k := args.length with hk
    set Sg := (args.map ts).sum with hSg
    set Ga := (args.map gain4).sum with hGa
    set Cf := cost K (args.map (cl4 K)).flatten with hCf
    have h2 : 2 * (1 + ℓ + Sg + ts γ) ≤ (k + 2) * (1 + ℓ + Sg + ts γ) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [cl4_phi]
    split_ifs with hc hz h0
    · -- the summand `1`
      rw [gain4_phi_zero (Or.inr (args_nil_of_allZ hnf hc.2))]
      simp only [cost, csz, nNone] at hγ ⊢
      omega
    · -- the summand `ω^γ`
      rw [gain4_phi_zero (Or.inr (args_nil_of_allZ hnf hc.2))]
      have hγ3 := three_le_ts_nNone4 K γ (by simpa using hz)
      have hs := size_SW2 K (cl4 K γ)
      simp only [cost, csz, nNone, size_W1] at hγ ⊢
      omega
    · -- a Veblen summand at level `0` with one or two arguments
      rw [gain4_phi_zero (Or.inl h0)]
      obtain ⟨rfl, hL3⟩ := h0
      simp only [cost, csz, nNone]
      set C := csz K (args.map (cl4 K)).flatten
      set U := nNone K (args.map (cl4 K)).flatten
      have hCU' : C + U = Cf := rfl
      have hp := sizeL_pn2 K [] (args.map (cl4 K))
      have e : k * (1 + csz K [] + C) = k + k * C := by simp [csz]; ring
      simp only [List.length_map] at hp
      rw [e] at hp
      have hfull := size_SW2 K ((args.map (cl4 K)).flatten ++ cl4 K γ)
      rw [csz_append] at hfull
      have hroot : (T.node (lab1 K 0) (pad4 K args.length ++ pn2 K [] (args.map (cl4 K)) ++
          [SW2 K ((args.map (cl4 K)).flatten ++ cl4 K γ)])).size =
          1 + T.sizeL (pad4 K args.length) + T.sizeL (pn2 K [] (args.map (cl4 K))) +
            (SW2 K ((args.map (cl4 K)).flatten ++ cl4 K γ)).size := by
        rw [T.size, sizeL_append, sizeL_append, T.sizeL, T.sizeL]; ring
      rw [hroot]
      have hpad : T.sizeL (pad4 K args.length) = 2 - k := by
        rw [pad4, sizeL_replicate_leaf]
      rw [hpad]
      have hkC : k * C ≤ k * Sg := Nat.mul_le_mul_left k (by omega)
      have hexp : (k + 2) * (1 + 0 + Sg + ts γ) = (k + 2) + k * Sg + 2 * Sg + (k + 2) * ts γ := by
        ring
      have hγk : ts γ ≤ (k + 2) * ts γ := Nat.le_mul_of_pos_left _ (by omega)
      have hnz : args.all VT.isZ = false := by simpa using hc
      obtain ⟨a, ha, hza⟩ : ∃ a ∈ args, a.isZ = false := by simpa using hnz
      have h3 := three_le_ts_nNone4 K a hza
      have hta := le_sum_map_of_mem (f := ts) ha
      have hua : nNone K (cl4 K a) ≤ U := by
        show _ ≤ nNone K (args.map (cl4 K)).flatten
        rw [nNone_flatten, List.map_map]
        exact le_sum_map_of_mem (f := fun a => nNone K (cl4 K a)) ha
      simp only [cost] at hγ
      omega
    · -- a Veblen summand at positive level, or at level `0` with at least three arguments
      have hsz : cost K [some (T.node (lab1 K ℓ)
          ((pl K [] (args.map (cl4 K)) ++ [(args.map (cl4 K)).flatten ++ cl4 K γ]).filterMap
            (rho K)))] =
          2 + ((pl K [] (args.map (cl4 K))).map fun Q => osz K (rho K Q)).sum +
            osz K (rho K ((args.map (cl4 K)).flatten ++ cl4 K γ)) := by
        simp only [cost, csz, nNone, T.size, sizeL_filterMap_rho, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton]
        omega
      rw [hsz]
      rcases hargs : args with _ | ⟨a, as⟩
      · -- no arguments
        rw [gain4_phi_zero (Or.inr rfl)]
        have hk0 : k = 0 := by rw [hk, hargs]; rfl
        simp only [List.map_nil, List.flatten_nil, List.nil_append, pl, List.sum_nil]
          at hγ ⊢
        have hF := osz_rho_le K (cl4 K γ)
        have hS0 : Sg = 0 := by simp [Sg, hargs]
        rw [hk0, hS0] at h2 ⊢
        omega
      · -- a leading nonzero argument
        rw [gain4_phi_pos (args := a :: as) (by rw [← hargs]; exact h0) (by simp)]
        have ha0 : a ≠ VT.zero := by simpa [hargs] using hnf'.2.2.2
        have hza : a.isZ = false := NF_ne_zero_isZ (hnf'.1 a (by simp [hargs])).1 ha0
        have hcl := cl4_ne_nil K a hza
        have hta := le_sum_map_of_mem (f := ts) (show a ∈ args by simp [hargs])
        have h2a := two_le_ts a hza
        rw [← hargs]
        have hne : ∀ Q ∈ pl K [] (args.map (cl4 K)), Q ≠ [] := by
          rw [hargs, List.map_cons, pl]
          intro Q hQ
          rw [List.mem_cons] at hQ
          rcases hQ with rfl | hQ
          · simpa using hcl
          · exact pl_ne_nil K _ _ (by simpa using hcl) Q hQ
        have hpl : ∀ Q ∈ pl K [] (args.map (cl4 K)), osz K (rho K Q) + 1 ≤ Cf := by
          intro Q hQ
          have h1 := osz_rho_lt K Q (hne Q hQ)
          have h2 := cost_pl_le K [] _ Q hQ
          simp only [cost, csz, nNone] at h2
          rw [hCf]; simp only [cost] at h1 ⊢; omega
        have hsum := sum_osz_le K Cf _ hpl
        rw [length_pl, List.length_map] at hsum
        have hFne : (args.map (cl4 K)).flatten ++ cl4 K γ ≠ [] := by simp [hargs, hcl]
        have hF := osz_rho_lt K _ hFne
        rw [cost_append] at hF
        have hkC : k * Cf ≤ k * Sg := Nat.mul_le_mul_left k (by omega)
        have hexp : (k + 2) * (1 + ℓ + Sg + ts γ) =
            (k + 2) * (ℓ + 1) + k * Sg + 2 * Sg + (k + 2) * ts γ := by ring
        have hl2 : (k + 2) * (ℓ + 2) = (k + 2) * (ℓ + 1) + k + 2 := by ring
        have hγk : ts γ ≤ (k + 2) * ts γ := Nat.le_mul_of_pos_left _ (by omega)
        rw [← hk] at hsum ⊢
        omega

/-- **Size of the code**: at most the norm plus one, minus the gain4. -/
theorem size_E4_le (t : VT) (ht : NF t) : (E4 K t).size + gain4 t ≤ ts t + 1 := by
  rw [E4]
  have := size_SW2 K (cl4 K t)
  have := cost_cl4_le K t ht
  simp only [cost] at this
  omega

end

end TreeLean
