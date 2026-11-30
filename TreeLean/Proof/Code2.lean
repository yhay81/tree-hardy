import Mathlib.Algebra.Order.BigOperators.Group.List
import TreeLean.Proof.Code1
import TreeLean.Proof.VTFacts

/-!
# A code at one vertex per norm unit

The code `E1` of `Proof/Code1.lean` spends five vertices on the summand `1`, whose norm is `2`.
Here the valuation of label-`0` vertices of arity at most two is changed so that small summands
become cheap:

* a leaf has value `0`;
* a label-`0` vertex with one child `c` has value `v c + 1` (a successor vertex);
* a label-`0` vertex with two children `a, b` has value `a ⊕ b`, except that it is `max + 1`
  when one child is `0` (this keeps the valuation monotone);
* a label-`0` vertex with at least three children has value `max (Σ + 1, φ(children))`;
* label `a ≥ 1` is a level-`a` Veblen vertex as before.

A natural number `n` is then a path of `n + 1` vertices. A summand `ω^e` with `e ≠ 0` is the
gadget `node 0 [leaf, leaf, c]`, and a Veblen summand is its vertex itself, without a gadget.
The code `E2` carries the natural value `wv` (`v2_E2`) and has at most `ts t + 1` vertices
(`size_E2_le`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## The valuation -/

open Classical in
/-- One step of the valuation, from the exponent lists of the children. -/
def step2 (a : ℕ) (Ls : List (List Ordinal.{0})) : List Ordinal.{0} :=
  if a = 0 then
    if Ls.length ≤ 2 then
      (if ∃ L ∈ Ls, S Ls.flatten ≤ S L then Ls.flatten ++ [0] else Ls.flatten)
    else if S (Ls.flatten ++ [0]) ≤ phiVal (levelBase 0) (Ls.map S) then [Ψ0 (Ls.map S)]
      else Ls.flatten ++ [0]
  else [phiVal (levelBase a) (Ls.map S)]

theorem lt_add_one_ord (x : Ordinal.{0}) : x < x + 1 := Order.lt_add_one_iff.2 le_rfl

theorem add_one_mono_ord {x y : Ordinal.{0}} (h : x ≤ y) : x + 1 ≤ y + 1 := by gcongr

theorem S_step2_small {Ls : List (List Ordinal.{0})} (h : Ls.length ≤ 2) :
    (∀ L ∈ Ls, S L < S (step2 0 Ls)) ∧ S Ls.flatten ≤ S (step2 0 Ls) ∧
      (S (step2 0 Ls) = S Ls.flatten ∨ ∃ L ∈ Ls, S (step2 0 Ls) ≤ S L + 1) := by
  unfold step2
  simp only [ite_true, h]
  split_ifs with hex
  · rw [S_append_zero]
    refine ⟨fun L hL => (S_le_flatten hL).trans_lt (lt_add_one_ord _),
      (lt_add_one_ord _).le, Or.inr ?_⟩
    obtain ⟨L, hL, hle⟩ := hex
    exact ⟨L, hL, add_one_mono_ord hle⟩
  · exact ⟨fun L hL => lt_of_not_ge (fun h' => hex ⟨L, hL, h'⟩), le_rfl, Or.inl rfl⟩

theorem S_step2_big {Ls : List (List Ordinal.{0})} (h : 3 ≤ Ls.length) :
    S (step2 0 Ls) = max (S Ls.flatten + 1) (phiVal (levelBase 0) (Ls.map S)) := by
  unfold step2
  simp only [ite_true, show ¬ Ls.length ≤ 2 by omega, ite_false]
  split_ifs with hg
  · rw [S_append_zero] at hg
    rw [S_singleton, Ψ0_spec, max_eq_right hg]
  · rw [S_append_zero] at hg ⊢
    rw [max_eq_left (not_le.1 hg).le]

theorem S_step2_pos {a : ℕ} (ha : a ≠ 0) (Ls : List (List Ordinal.{0})) :
    S (step2 a Ls) = phiVal (levelBase a) (Ls.map S) := by
  unfold step2
  simp only [ha, ite_false]
  rw [S_singleton]
  obtain ⟨y, hy⟩ := Phi_mem_range ((sortDesc (Ls.map S)).tail.reverse) (nf_levelBase a)
    ((sortDesc (Ls.map S)).headD 0)
  rw [phiVal, ← hy]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  exact levelBase_eps b y

variable (K : ℕ)

mutual
  /-- The exponent list of a tree. -/
  def X2 : T (Fin (K + 1)) → List Ordinal.{0}
    | .node a ts => step2 a.val (X2L ts)
  def X2L : List (T (Fin (K + 1))) → List (List Ordinal.{0})
    | [] => []
    | t :: ts => X2 t :: X2L ts
end

theorem X2L_eq_map (ts : List (T (Fin (K + 1)))) : X2L K ts = ts.map (X2 K) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [X2L, ih]

theorem X2_node (a : Fin (K + 1)) (ts : List (T (Fin (K + 1)))) :
    X2 K (T.node a ts) = step2 a.val (ts.map (X2 K)) := by
  rw [X2, X2L_eq_map]

/-- **The valuation.** -/
def v2 (t : T (Fin (K + 1))) : Ordinal.{0} := S (X2 K t)

theorem v2_node (a : Fin (K + 1)) (ts : List (T (Fin (K + 1)))) :
    v2 K (T.node a ts) = S (step2 a.val (ts.map (X2 K))) := by
  rw [v2, X2_node]

theorem map_S_X2 (ts : List (T (Fin (K + 1)))) : (ts.map (X2 K)).map S = ts.map (v2 K) := by
  rw [List.map_map]; rfl

theorem v2_child_le (b : Fin (K + 1)) {c : T (Fin (K + 1))} {ts : List (T (Fin (K + 1)))}
    (hc : c ∈ ts) : v2 K c ≤ v2 K (T.node b ts) := by
  rw [v2_node]
  have hmem : X2 K c ∈ ts.map (X2 K) := List.mem_map_of_mem hc
  have hflat : v2 K c ≤ S (ts.map (X2 K)).flatten := S_le_flatten hmem
  by_cases hb : b.val = 0
  · rw [hb]
    by_cases h2 : (ts.map (X2 K)).length ≤ 2
    · exact ((S_step2_small h2).1 _ hmem).le
    · rw [S_step2_big (by omega)]
      exact (hflat.trans (lt_add_one_ord _).le).trans (le_max_left _ _)
  · rw [S_step2_pos hb, map_S_X2]
    exact le_phiVal (nf_levelBase _) (List.mem_map_of_mem hc)

/-- The value of a small label-`0` vertex is at most the sum of its children plus one. -/
theorem S_step2_small_le {Ls : List (List Ordinal.{0})} (h : Ls.length ≤ 2) :
    S (step2 0 Ls) ≤ S Ls.flatten + 1 := by
  rcases (S_step2_small h).2.2 with h' | ⟨L, hL, h'⟩
  · rw [h']; exact (lt_add_one_ord _).le
  · exact h'.trans (add_one_mono_ord (S_le_flatten hL))

/-- Monotonicity at a root only needs comparisons of the child values. -/
theorem v2_root_mono (a : Fin (K+1)) (ss ts : List (T (Fin (K+1))))
    (f : Fin ss.length → Fin ts.length) (hf : Function.Injective f)
    (ih : ∀ i, v2 K (ss.get i) ≤ v2 K (ts.get (f i))) :
    v2 K (.node a ss) ≤ v2 K (.node a ts) := by
  rw [v2_node, v2_node]
  have hflat : S (ss.map (X2 K)).flatten ≤ S (ts.map (X2 K)).flatten :=
    S_flatten_inj (X2 K) (X2 K) ss ts f hf ih
  have hphi : ∀ g, Nf g → phiVal g ((ss.map (X2 K)).map S) ≤
      phiVal g ((ts.map (X2 K)).map S) :=
    fun g hg => by
      rw [map_S_X2, map_S_X2]
      exact phiVal_mono_inj hg _ _ ss ts f hf ih
  have hlen : ss.length ≤ ts.length := by
    simpa using Fintype.card_le_of_injective f hf
  by_cases ha : a.val = 0
  · rw [ha]
    by_cases hs : ss.length ≤ 2
    · have hs' : (ss.map (X2 K)).length ≤ 2 := by simpa using hs
      by_cases ht : ts.length ≤ 2
      · have ht' : (ts.map (X2 K)).length ≤ 2 := by simpa using ht
        obtain ⟨hTch, hTflat, -⟩ := S_step2_small ht'
        rcases (S_step2_small hs').2.2 with h' | ⟨L, hL, h'⟩
        · rw [h']; exact hflat.trans hTflat
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hL
          obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hu
          have h1 : S (X2 K (ss.get i)) ≤ S (X2 K (ts.get (f i))) := ih i
          have h2 := hTch _ (List.mem_map_of_mem (List.get_mem ts (f i)))
          exact h'.trans (Order.add_one_le_of_lt (h1.trans_lt h2))
      · rw [S_step2_big (Ls := ts.map (X2 K)) (by simp; omega)]
        exact (S_step2_small_le hs').trans
          ((add_one_mono_ord hflat).trans (le_max_left _ _))
    · rw [S_step2_big (Ls := ss.map (X2 K)) (by simp; omega),
        S_step2_big (Ls := ts.map (X2 K)) (by simp; omega)]
      exact max_le_max (add_one_mono_ord hflat) (hphi _ (nf_levelBase 0))
  · rw [S_step2_pos ha, S_step2_pos ha]
    exact hphi _ (nf_levelBase _)

/-- **Monotonicity.** Embeddable trees have non-decreasing values. -/
theorem v2_mono {s t : T (Fin (K + 1))} (e : T.Emb s t) : v2 K s ≤ v2 K t := by
  induction e with
  | @sub s b ts t hm _ ih => exact ih.trans (v2_child_le K b hm)
  | root a ss ts f hf _ ih => exact v2_root_mono K a ss ts f hf ih

theorem not_emb_of_v2_lt {s t : T (Fin (K + 1))} (h : v2 K t < v2 K s) : ¬ T.Emb s t :=
  fun e => absurd (v2_mono K e) (not_le.2 h)

/-! ## Gadgets -/

theorem X2_leaf : X2 K (leaf1 K) = [] := by
  rw [leaf1, X2_node]; unfold step2; simp

/-- A successor vertex. -/
def succ2 (c : T (Fin (K + 1))) : T (Fin (K + 1)) := T.node 0 [c]

theorem X2_succ2 (c : T (Fin (K + 1))) : X2 K (succ2 K c) = X2 K c ++ [0] := by
  rw [succ2, X2_node]; unfold step2; simp

/-- A binary sum vertex of two nonzero trees. -/
theorem X2_pair {a b : T (Fin (K + 1))} (ha : X2 K a ≠ []) (hb : X2 K b ≠ []) :
    X2 K (T.node 0 [a, b]) = X2 K a ++ X2 K b := by
  rw [X2_node]; unfold step2
  have h1 : S (X2 K a) < S (X2 K a ++ X2 K b) := S_lt_append_ne _ hb
  have h2 : S (X2 K b) < S (X2 K a ++ X2 K b) := by
    rw [S_append_comm]; exact S_lt_append_ne _ ha
  simp [not_le.2 h1, not_le.2 h2]

/-- The gadget `node 0 [leaf, leaf, c]` has value `ω^{v c}` when that is above `v c`. -/
theorem X2_W1 (c : T (Fin (K + 1))) (hc : v2 K c + 1 ≤ ω ^ v2 K c) :
    X2 K (W1 K c) = [v2 K c] := by
  rw [W1, X2_node]
  simp only [List.map_cons, List.map_nil, X2_leaf]
  have hflat : ([[], [], X2 K c] : List (List Ordinal.{0})).flatten = X2 K c := by simp
  have hmap : ([[], [], X2 K c] : List (List Ordinal.{0})).map S = [0, 0, S (X2 K c)] := by
    simp
  have hc' : S (X2 K c) + 1 ≤ ω ^ S (X2 K c) := hc
  unfold step2
  rw [hflat, hmap, phiVal_zz, S_append_zero]
  simp [hc', Ψ0_zz]
  rfl

/-- Binary combs of nonzero trees. -/
def comb2 : List (T (Fin (K + 1))) → T (Fin (K + 1))
  | [] => leaf1 K
  | [w] => w
  | w :: w' :: ws => T.node 0 [w, comb2 (w' :: ws)]

theorem X2_comb2 : ∀ ws : List (T (Fin (K + 1))), (∀ w ∈ ws, X2 K w ≠ []) →
    X2 K (comb2 K ws) = (ws.map (X2 K)).flatten
  | [], _ => by rw [comb2, X2_leaf]; rfl
  | [w], _ => by simp [comb2]
  | w :: w' :: ws, h => by
    have ih := X2_comb2 (w' :: ws) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hne : X2 K (comb2 K (w' :: ws)) ≠ [] := by
      rw [ih]; simp [h w' (by simp)]
    rw [comb2, X2_pair K (h w (by simp)) hne, ih]; simp

theorem size_comb2 : ∀ ws : List (T (Fin (K + 1))),
    (comb2 K ws).size ≤ 1 + T.sizeL ws + ws.length
  | [] => by simp [comb2, leaf1, T.size, T.sizeL]
  | [w] => by simp [comb2, T.sizeL]; omega
  | w :: w' :: ws => by
    have ih := size_comb2 (w' :: ws)
    simp only [comb2, T.size, T.sizeL, List.length_cons] at ih ⊢
    omega

/-- Paths of successor vertices. -/
def path2 : ℕ → T (Fin (K + 1)) → T (Fin (K + 1))
  | 0, c => c
  | n + 1, c => succ2 K (path2 n c)

theorem X2_path2 (c : T (Fin (K + 1))) : ∀ n, X2 K (path2 K n c) = X2 K c ++ List.replicate n 0
  | 0 => by simp [path2]
  | n + 1 => by rw [path2, X2_succ2, X2_path2 c n, List.replicate_succ', List.append_assoc]

theorem size_path2 (c : T (Fin (K + 1))) : ∀ n, (path2 K n c).size = n + c.size
  | 0 => by simp [path2]
  | n + 1 => by
    rw [path2, succ2, T.size, T.sizeL, T.sizeL, size_path2 c n]; omega

/-! ## Sums of summand trees -/

/-- A summand: `none` is the summand `1`, `some w` a tree of value `ω^e`. -/
def ev2 : Option (T (Fin (K + 1))) → List Ordinal.{0}
  | none => [0]
  | some w => X2 K w

/-- The number of summands `1`. -/
def nNone : List (Option (T (Fin (K + 1)))) → ℕ
  | [] => 0
  | none :: L => nNone L + 1
  | some _ :: L => nNone L

theorem nNone_append (A B : List (Option (T (Fin (K + 1))))) :
    nNone K (A ++ B) = nNone K A + nNone K B := by
  induction A with
  | nil => simp [nNone]
  | cons o A ih => cases o <;> simp [nNone, ih]; omega

/-- The sum of a list of summands: a comb of the large summands under a path. -/
def SW2 (L : List (Option (T (Fin (K + 1))))) : T (Fin (K + 1)) :=
  path2 K (nNone K L) (comb2 K (L.filterMap id))

theorem perm_ev2 : ∀ L : List (Option (T (Fin (K + 1)))),
    ((L.map (ev2 K)).flatten).Perm
      (((L.filterMap id).map (X2 K)).flatten ++ List.replicate (nNone K L) 0)
  | [] => by simp [nNone]
  | none :: L => by
    have ih := perm_ev2 L
    simp only [List.map_cons, List.flatten_cons, ev2, List.filterMap_cons_none, id, nNone,
      List.replicate_succ, List.singleton_append]
    exact (ih.cons 0).trans List.perm_middle.symm
  | some w :: L => by
    have ih := perm_ev2 L
    have e : (some w :: L).filterMap id = w :: L.filterMap id := rfl
    rw [e]
    simp only [List.map_cons, List.flatten_cons, ev2, nNone, List.append_assoc]
    exact ih.append_left _

/-- Every summand carries a nonempty exponent list. -/
def Good2 (L : List (Option (T (Fin (K + 1))))) : Prop := ∀ o ∈ L, ev2 K o ≠ []

theorem good_append {A B : List (Option (T (Fin (K + 1))))} (hA : Good2 K A) (hB : Good2 K B) :
    Good2 K (A ++ B) := fun o ho => by
  rcases List.mem_append.1 ho with h | h
  · exact hA o h
  · exact hB o h

theorem X2_SW2 (L : List (Option (T (Fin (K + 1))))) (hL : Good2 K L) :
    X2 K (SW2 K L) = ((L.filterMap id).map (X2 K)).flatten ++ List.replicate (nNone K L) 0 := by
  rw [SW2, X2_path2, X2_comb2]
  intro w hw
  obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.1 hw
  have := hL o ho
  simp only [id] at hoe
  subst hoe
  simpa [ev2] using this

theorem v2_SW2 (L : List (Option (T (Fin (K + 1))))) (hL : Good2 K L) :
    v2 K (SW2 K L) = S (L.map (ev2 K)).flatten := by
  rw [v2, X2_SW2 K L hL]; exact (S_congr (perm_ev2 K L)).symm

theorem mem_X2_SW2 (L : List (Option (T (Fin (K + 1))))) (hL : Good2 K L) {y : Ordinal.{0}}
    (hy : y ∈ X2 K (SW2 K L)) : y ∈ (L.map (ev2 K)).flatten := by
  rw [X2_SW2 K L hL] at hy; exact (perm_ev2 K L).mem_iff.2 hy

/-- Weighted size of a list of summands: `1` for each summand `1`, `|w| + 1` otherwise. -/
def csz : List (Option (T (Fin (K + 1)))) → ℕ
  | [] => 0
  | none :: L => csz L + 1
  | some w :: L => csz L + w.size + 1

theorem csz_append (A B : List (Option (T (Fin (K + 1))))) :
    csz K (A ++ B) = csz K A + csz K B := by
  induction A with
  | nil => simp [csz]
  | cons o A ih => cases o <;> simp [csz, ih] <;> omega

theorem csz_eq : ∀ L : List (Option (T (Fin (K + 1)))),
    csz K L = nNone K L + T.sizeL (L.filterMap id) + (L.filterMap id).length
  | [] => by simp [csz, nNone, T.sizeL]
  | none :: L => by
    have e : (none :: L).filterMap (id : Option (T (Fin (K + 1))) → _) = L.filterMap id := rfl
    rw [e, csz, nNone, csz_eq L]; omega
  | some w :: L => by
    have e : (some w :: L).filterMap id = w :: L.filterMap id := rfl
    rw [e, csz, nNone, csz_eq L, T.sizeL, List.length_cons]; omega

theorem size_SW2 (L : List (Option (T (Fin (K + 1))))) : (SW2 K L).size ≤ csz K L + 1 := by
  rw [SW2, size_path2, csz_eq]
  have := size_comb2 K (L.filterMap id)
  omega

/-! ## The code -/

/-- Partial-sum vertices. -/
def pn2 : List (Option (T (Fin (K + 1)))) → List (List (Option (T (Fin (K + 1))))) →
    List (T (Fin (K + 1)))
  | _, [] => []
  | acc, C :: rest => SW2 K (acc ++ C) :: pn2 (acc ++ C) rest

/-- The summands of a term. -/
def cl2 : VT → List (Option (T (Fin (K + 1))))
  | VT.zero => []
  | VT.add p r => cl2 p ++ cl2 r
  | VT.phi ℓ args γ =>
    if ℓ = 0 ∧ args.all VT.isZ = true then
      (if γ.isZ = true then [none] else [some (W1 K (SW2 K (cl2 γ)))])
    else [some (T.node (lab1 K ℓ) (pad1 K ℓ ++ pn2 K [] (args.map cl2) ++
      [SW2 K ((args.map cl2).flatten ++ cl2 γ)]))]

/-- **The code** of a term. -/
def E2 (t : VT) : T (Fin (K + 1)) := SW2 K (cl2 K t)

theorem cl2_zero : cl2 K VT.zero = [] := by rw [cl2]

theorem cl2_add (p r : VT) : cl2 K (VT.add p r) = cl2 K p ++ cl2 K r := by rw [cl2]

theorem cl2_phi (ℓ : ℕ) (args : List VT) (γ : VT) : cl2 K (VT.phi ℓ args γ) =
    if ℓ = 0 ∧ args.all VT.isZ = true then
      (if γ.isZ = true then [none] else [some (W1 K (SW2 K (cl2 K γ)))])
    else [some (T.node (lab1 K ℓ) (pad1 K ℓ ++ pn2 K [] (args.map (cl2 K)) ++
      [SW2 K ((args.map (cl2 K)).flatten ++ cl2 K γ)]))] := by
  rw [cl2]

theorem good_flatten {Cs : List (List (Option (T (Fin (K + 1)))))}
    (h : ∀ C ∈ Cs, Good2 K C) : Good2 K Cs.flatten := fun o ho => by
  obtain ⟨C, hC, hoC⟩ := List.mem_flatten.1 ho
  exact h C hC o hoC

theorem pn2_map : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (L : List (List (Option (T (Fin (K + 1)))))), Good2 K acc → (∀ C ∈ L, Good2 K C) →
    (pn2 K acc L).map (v2 K) =
      psum (acc.map (ev2 K)).flatten (L.map fun C => (C.map (ev2 K)).flatten)
  | _, [], _, _ => rfl
  | acc, C :: rest, hacc, hL => by
    have hacc' : Good2 K (acc ++ C) := good_append K hacc (hL C (by simp))
    rw [pn2, List.map_cons, v2_SW2 K _ hacc',
      pn2_map (acc ++ C) rest hacc' (fun C' h => hL C' (List.mem_cons_of_mem _ h)),
      List.map_cons, psum]
    simp [List.map_append, List.flatten_append]

theorem pn2_X2 : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (L : List (List (Option (T (Fin (K + 1)))))), Good2 K acc → (∀ C ∈ L, Good2 K C) →
    ∀ u ∈ pn2 K acc L, ∀ y ∈ X2 K u, y ∈ ((acc ++ L.flatten).map (ev2 K)).flatten
  | _, [], _, _, u, hu, _, _ => by simp [pn2] at hu
  | acc, C :: rest, hacc, hL, u, hu, y, hy => by
    have hacc' : Good2 K (acc ++ C) := good_append K hacc (hL C (by simp))
    rw [pn2, List.mem_cons] at hu
    rcases hu with rfl | hu
    · have := mem_X2_SW2 K _ hacc' hy
      rw [List.flatten_cons, ← List.append_assoc, List.map_append, List.flatten_append]
      exact List.mem_append_left _ this
    · have := pn2_X2 (acc ++ C) rest hacc' (fun C' h => hL C' (List.mem_cons_of_mem _ h))
        u hu y hy
      rwa [List.flatten_cons, ← List.append_assoc]

theorem flatten_map_singleton (l : List Ordinal.{0}) : (l.map fun x => [x]).flatten = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- A level-`0` vertex of large arity whose `φ`-value is an epsilon number above the sum of its
children. -/
theorem step2_big_eps {Ls : List (List Ordinal.{0})} (h3 : 3 ≤ Ls.length)
    (hV : ω ^ phiVal (levelBase 0) (Ls.map S) = phiVal (levelBase 0) (Ls.map S))
    (hlt : S Ls.flatten < phiVal (levelBase 0) (Ls.map S)) :
    step2 0 Ls = [phiVal (levelBase 0) (Ls.map S)] := by
  unfold step2
  have hg : S (Ls.flatten ++ [0]) ≤ phiVal (levelBase 0) (Ls.map S) := by
    rw [S_append_zero]; exact Order.add_one_le_of_lt hlt
  simp only [ite_true, show ¬ Ls.length ≤ 2 by omega, ite_false, hg]
  unfold Ψ0
  simp [hV]

theorem flatten_map_flatten (Cs : List (List (Option (T (Fin (K + 1)))))) :
    ((Cs.flatten).map (ev2 K)).flatten = (Cs.map fun C => (C.map (ev2 K)).flatten).flatten := by
  rw [List.map_flatten, List.flatten_flatten, List.map_map]
  rfl

theorem good_of_val {u : VT} (hu : (cl2 K u).map (ev2 K) = (ex u).map (fun x => [x])) :
    Good2 K (cl2 K u) := fun o ho => by
  have : ev2 K o ∈ (ex u).map (fun x => [x]) := hu ▸ List.mem_map_of_mem ho
  obtain ⟨x, -, hx⟩ := List.mem_map.1 this
  rw [← hx]; simp

theorem flatten_of_val {u : VT} (hu : (cl2 K u).map (ev2 K) = (ex u).map (fun x => [x])) :
    ((cl2 K u).map (ev2 K)).flatten = ex u := by
  rw [hu, flatten_map_singleton]

/-- **The code carries the natural value**, summand by summand. -/
theorem cl2_val : ∀ t : VT, NF t → levOK K t = true →
    (cl2 K t).map (ev2 K) = (ex t).map fun x => [x] := by
  intro t
  induction t using VT.ind with
  | hz => intro _ _; rw [cl2_zero, ex_zero]; rfl
  | ha p r ihp ihr =>
    intro hnf h
    obtain ⟨-, hp, hr, -⟩ := (NF_add_iff p r).1 hnf
    simp only [levOK, Bool.and_eq_true] at h
    rw [cl2_add, ex_add, List.map_append, ihp hp h.1, ihr hr h.2, List.map_append]
  | hp ℓ args γ iha ihγ =>
    intro hnf h
    have hnf' := (NF_phi_iff ℓ args γ).1 hnf
    simp only [levOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
      id_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
    obtain ⟨⟨hℓ, hargs⟩, hγ⟩ := h
    have hval : ∀ a ∈ args, (cl2 K a).map (ev2 K) = (ex a).map fun x => [x] :=
      fun a ha => iha a ha ((hnf'.1 a ha).1) (hargs a ha)
    have hγv := ihγ hnf'.2.1 hγ
    have hgA : ∀ C ∈ args.map (cl2 K), Good2 K C := by
      intro C hC
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hC
      exact good_of_val K (hval a ha)
    have hgγ : Good2 K (cl2 K γ) := good_of_val K hγv
    have hgF : Good2 K ((args.map (cl2 K)).flatten ++ cl2 K γ) :=
      good_append K (good_flatten K hgA) hgγ
    have hE : (args.map (cl2 K)).map (fun C => (C.map (ev2 K)).flatten) = args.map ex := by
      rw [List.map_map]
      exact List.map_congr_left (fun a ha => flatten_of_val K (hval a ha))
    have hF : (((args.map (cl2 K)).flatten ++ cl2 K γ).map (ev2 K)).flatten =
        (args.map ex).flatten ++ ex γ := by
      rw [List.map_append, List.flatten_append, flatten_map_flatten, hE, flatten_of_val K hγv]
    rw [cl2_phi, ex_phi]
    split_ifs with hc hz
    · -- the summand `1`
      simp [ev2, ex_of_isZ hz]
    · -- the summand `ω^γ`
      have hzero : ∀ a ∈ args, a.isZ = true := by simpa [List.all_eq_true] using hc.2
      have hv : v2 K (SW2 K (cl2 K γ)) = S (ex γ) := by
        rw [v2_SW2 K _ hgγ, flatten_of_val K hγv]
      have hlt : wv γ < ω ^ wv γ := by
        have := ((nf_inv _ hnf).2 ℓ args γ rfl).2
        rwa [wv_phi_zeros ℓ hzero, hc.1, levelBase_zero_apply] at this
      have hguard : v2 K (SW2 K (cl2 K γ)) + 1 ≤ ω ^ v2 K (SW2 K (cl2 K γ)) := by
        rw [hv]; exact Order.add_one_le_of_lt hlt
      simp only [List.map_singleton, ev2, X2_W1 K _ hguard, hv]
    · -- a Veblen summand
      rw [List.map_singleton, List.map_singleton]
      congr 1
      simp only [ev2]
      set ps := psum [] (args.map ex) with hps
      set full := S ((args.map ex).flatten ++ ex γ) with hfull
      set ch := pad1 K ℓ ++ pn2 K [] (args.map (cl2 K)) ++
        [SW2 K ((args.map (cl2 K)).flatten ++ cl2 K γ)] with hchdef
      have hch : ch.map (v2 K) = (pad1 K ℓ).map (v2 K) ++ ps ++ [full] := by
        rw [hchdef, List.map_append, List.map_append,
          pn2_map K [] _ (fun o ho => by simp at ho) hgA, List.map_singleton, v2_SW2 K _ hgF,
          hF, hE]
        simp only [List.map_nil, List.flatten_nil]
        rfl
      have hsorted : phiVal (levelBase ℓ) (ps ++ [full]) = Phi (levelBase ℓ) ps full :=
        phiVal_sorted (psum_pairwise _ _).1
          (fun y hy => by simpa using psum_le_last [] (args.map ex) (ex γ) y hy)
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
      · have hlab : (lab1 K 0).val = 0 := lab1_val K (Nat.zero_le _)
        rw [X2_node, hlab]
        have hpad : (pad1 K 0).map (v2 K) = [0, 0] := by simp [pad1, v2, X2_leaf]
        have hval : phiVal (levelBase 0) ([0, 0] ++ ps ++ [full]) =
            Phi (levelBase 0) ps full := by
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
        have hV : ω ^ Phi (levelBase 0) ps full = Phi (levelBase 0) ps full := phiP_eps hc γ
        have hmapS : (ch.map (X2 K)).map S = [0, 0] ++ ps ++ [full] := by
          rw [map_S_X2, hch, hpad]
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
        have hX : ∀ y ∈ (ch.map (X2 K)).flatten, y ∈ (args.map ex).flatten ++ ex γ := by
          intro y hy
          obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hE'
          rcases List.mem_append.1 hu with hu | hu
          · rcases List.mem_append.1 hu with hu | hu
            · simp only [pad1, ite_true, List.mem_cons, List.not_mem_nil, or_false,
                or_self] at hu
              rw [hu, X2_leaf] at hyE; simp at hyE
            · have := pn2_X2 K [] _ (fun o ho => by simp at ho) hgA u hu y hyE
              rw [List.nil_append, flatten_map_flatten, hE] at this
              exact List.mem_append_left _ this
          · rw [List.mem_singleton] at hu
            rw [hu] at hyE
            have := mem_X2_SW2 K _ hgF hyE
            rwa [hF] at this
        have hlt : S (ch.map (X2 K)).flatten < phiVal (levelBase 0) ((ch.map (X2 K)).map S) := by
          rw [hmapS, hval, ← hV]
          exact S_lt fun y hy => hexp y (hX y hy)
        have hlen3 : 3 ≤ (ch.map (X2 K)).length := by simp [hchdef, pad1]
        rw [step2_big_eps hlen3 (by rw [hmapS, hval]; exact hV) hlt, hmapS, hval]
      · have hlab : (lab1 K ℓ).val = ℓ := lab1_val K hℓ
        rw [X2_node, hlab]
        have hpad : (pad1 K ℓ).map (v2 K) = [] := by simp [pad1, show ℓ ≠ 0 by omega]
        unfold step2
        simp only [show ℓ ≠ 0 by omega, ite_false]
        rw [map_S_X2, hch, hpad, List.nil_append, hsorted]

/-- **The code carries the natural value.** -/
theorem v2_E2 (t : VT) (hnf : NF t) (h : levOK K t = true) : v2 K (E2 K t) = wv t := by
  have hv := cl2_val K t hnf h
  rw [E2, v2_SW2 K _ (good_of_val K hv), flatten_of_val K hv]; rfl

/-! ## Size: one vertex per norm unit -/

theorem csz_flatten (Cs : List (List (Option (T (Fin (K + 1)))))) :
    csz K Cs.flatten = (Cs.map (csz K)).sum := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => rw [List.flatten_cons, csz_append, ih, List.map_cons, List.sum_cons]

theorem nNone_flatten (Cs : List (List (Option (T (Fin (K + 1)))))) :
    nNone K Cs.flatten = (Cs.map (nNone K)).sum := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => rw [List.flatten_cons, nNone_append, ih, List.map_cons, List.sum_cons]

theorem sizeL_pn2 : ∀ (acc : List (Option (T (Fin (K + 1)))))
    (Cs : List (List (Option (T (Fin (K + 1)))))),
    T.sizeL (pn2 K acc Cs) ≤ Cs.length * (1 + csz K acc + csz K Cs.flatten)
  | _, [] => by simp [pn2, T.sizeL]
  | acc, C :: rest => by
    have ih := sizeL_pn2 (acc ++ C) rest
    rw [csz_append] at ih
    have hs := size_SW2 K (acc ++ C)
    rw [csz_append] at hs
    have e1 : T.sizeL (pn2 K acc (C :: rest)) =
        (SW2 K (acc ++ C)).size + T.sizeL (pn2 K (acc ++ C) rest) := by
      rw [pn2, T.sizeL]
    have e2 : csz K (C :: rest).flatten = csz K C + csz K rest.flatten := by
      rw [List.flatten_cons, csz_append]
    rw [e1, e2, List.length_cons]
    nlinarith

theorem le_sum_map_of_mem {α : Type*} {f : α → ℕ} {l : List α} {a : α} (ha : a ∈ l) :
    f a ≤ (l.map f).sum := List.le_sum_of_mem (List.mem_map_of_mem ha)

theorem size_W1 (c : T (Fin (K + 1))) : (W1 K c).size = c.size + 3 := by
  simp [W1, leaf1, T.size, T.sizeL]; omega

/-- A nonzero term has norm plus number of unit summands at least `3`. -/
theorem three_le_ts_nNone : ∀ t : VT, t.isZ = false → 3 ≤ ts t + nNone K (cl2 K t) := by
  intro t
  induction t using VT.ind with
  | hz => intro h; simp [isZ] at h
  | ha p r ihp ihr =>
    intro h
    rw [cl2_add, nNone_append, ts_add]
    simp only [isZ, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · have := ihp h; omega
    · have := ihr h; omega
  | hp ℓ args γ _ _ =>
    intro _
    rw [cl2_phi, ts_phi]
    have h2 : 2 * (1 + ℓ + (args.map ts).sum + ts γ) ≤
        (args.length + 2) * (1 + ℓ + (args.map ts).sum + ts γ) :=
      Nat.mul_le_mul_right _ (by omega)
    split_ifs with hc hz
    · simp only [nNone]; omega
    · have hγ := two_le_ts γ (by simpa using hz)
      simp only [nNone]; omega
    · simp only [nNone]
      have : 1 ≤ ℓ + (args.map ts).sum := by
        by_cases hℓ : ℓ = 0
        · have hnz : args.all VT.isZ = false := by simpa [hℓ] using hc
          obtain ⟨a, ha, hza⟩ : ∃ a ∈ args, a.isZ = false := by simpa using hnz
          have := two_le_ts a hza
          have := le_sum_map_of_mem (f := ts) ha
          omega
        · omega
      omega

/-- **One vertex per norm unit**: the summands cost at most the norm, and each unit summand
saves one more. -/
theorem csz_cl2_le : ∀ t : VT, csz K (cl2 K t) + nNone K (cl2 K t) ≤ ts t := by
  intro t
  induction t using VT.ind with
  | hz => simp [cl2_zero, csz, nNone, ts]
  | ha p r ihp ihr => rw [cl2_add, csz_append, nNone_append, ts_add]; omega
  | hp ℓ args γ iha ihγ =>
    have hCU : csz K (args.map (cl2 K)).flatten + nNone K (args.map (cl2 K)).flatten ≤
        (args.map ts).sum := by
      rw [csz_flatten, nNone_flatten, List.map_map, List.map_map, ← List.sum_map_add]
      exact sum_map_le (fun a ha => iha a ha)
    rw [cl2_phi, ts_phi]
    set k := args.length
    set C := csz K (args.map (cl2 K)).flatten
    set U := nNone K (args.map (cl2 K)).flatten
    set Sg := (args.map ts).sum
    have h2 : 2 * (1 + ℓ + Sg + ts γ) ≤ (k + 2) * (1 + ℓ + Sg + ts γ) :=
      Nat.mul_le_mul_right _ (by omega)
    split_ifs with hc hz
    · simp only [csz, nNone]; omega
    · have hγ3 := three_le_ts_nNone K γ (by simpa using hz)
      have hs := size_SW2 K (cl2 K γ)
      simp only [csz, nNone, size_W1]
      omega
    · simp only [csz, nNone]
      have hp := sizeL_pn2 K [] (args.map (cl2 K))
      have e : k * (1 + csz K [] + C) = k + k * C := by simp [csz]; ring
      simp only [List.length_map] at hp
      rw [e] at hp
      have hfull := size_SW2 K ((args.map (cl2 K)).flatten ++ cl2 K γ)
      rw [csz_append] at hfull
      have hroot : (T.node (lab1 K ℓ) (pad1 K ℓ ++ pn2 K [] (args.map (cl2 K)) ++
          [SW2 K ((args.map (cl2 K)).flatten ++ cl2 K γ)])).size =
          1 + T.sizeL (pad1 K ℓ) + T.sizeL (pn2 K [] (args.map (cl2 K))) +
            (SW2 K ((args.map (cl2 K)).flatten ++ cl2 K γ)).size := by
        rw [T.size, sizeL_append, sizeL_append, T.sizeL, T.sizeL]; ring
      rw [hroot]
      have hkC : k * C ≤ k * Sg := Nat.mul_le_mul_left k (by omega)
      have hexp : (k + 2) * (1 + ℓ + Sg + ts γ) =
          (k + 2) * (1 + ℓ) + k * Sg + 2 * Sg + (k + 2) * ts γ := by ring
      have hγk : ts γ ≤ (k + 2) * ts γ := Nat.le_mul_of_pos_left _ (by omega)
      by_cases hℓ : ℓ = 0
      · subst hℓ
        have hpad : T.sizeL (pad1 K 0) = 2 := by simp [pad1, T.sizeL, leaf1, T.size]
        have hnz : args.all VT.isZ = false := by simpa using hc
        obtain ⟨a, ha, hza⟩ : ∃ a ∈ args, a.isZ = false := by simpa using hnz
        have h3 := three_le_ts_nNone K a hza
        have hta := le_sum_map_of_mem (f := ts) ha
        have hua : nNone K (cl2 K a) ≤ U := by
          show _ ≤ nNone K (args.map (cl2 K)).flatten
          rw [nNone_flatten, List.map_map]
          exact le_sum_map_of_mem (f := fun a => nNone K (cl2 K a)) ha
        have hk1 : (k + 2) * (1 + 0) = k + 2 := by ring
        rw [hpad]
        omega
      · have hpad : T.sizeL (pad1 K ℓ) = 0 := by simp [pad1, hℓ, T.sizeL]
        have hk1 : 2 * (k + 2) ≤ (k + 2) * (1 + ℓ) := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        rw [hpad]
        omega

/-- **Size of the code**: at most the norm plus one. -/
theorem size_E2_le (t : VT) : (E2 K t).size ≤ ts t + 1 := by
  rw [E2]
  have := size_SW2 K (cl2 K t)
  have := csz_cl2_le K t
  omega

/-- The code reflects the order: an embedding between codes of normal forms below
`f_{K+1}(0)` gives a comparison of the terms. -/
theorem E2_reflect {a b : VT} (ha : NF a) (hb : NF b) (hα : a.repr < levelBase (K + 1) 0)
    (hβ : b.repr < levelBase (K + 1) 0) (he : T.Emb (E2 K a) (E2 K b)) : a.repr ≤ b.repr := by
  apply le_of_not_gt
  intro hlt
  apply not_emb_of_v2_lt K _ he
  rw [v2_E2 K b hb (levOK_of_repr_lt K _ hb hβ), v2_E2 K a ha (levOK_of_repr_lt K _ ha hα)]
  exact wv_strictMono_NF hb ha hlt


/-- **With `K + 1` labels at offset `x`**: every controlled descent of slope `1/c` below
`f_{K+1}(0)` gives a bad sequence of the weak kind (`i`-th tree of size `≤ i + 1 + x`) of the
same length. The code `E1` needed offset `7x` for slope `1/7`. -/
theorem TREEk_ge_ctrlDescC2 (c x : ℕ) (l : List VT) (hl : CtrlDescC c x l)
    (hK : ∀ u ∈ l, u.repr < levelBase (K + 1) 0) :
    ∃ seq : List (T (Fin (K + 1))), BadWL x seq ∧ seq.length = l.length := by
  obtain ⟨hnf, hdec⟩ := hl
  refine ⟨l.map (E2 K), ⟨fun i hi => ?_, fun i j hj hij => ?_⟩, by simp⟩
  · have hi' : i < l.length := by simpa using hi
    rw [List.getElem_map]
    have h1 := size_E2_le K l[i]
    have h2 := (hnf i hi').2
    have h3 : i / c ≤ i := Nat.div_le_self i c
    omega
  · have hj : j < l.length := by simpa using hj
    have hi : i < l.length := hij.trans hj
    rw [List.getElem_map, List.getElem_map]
    intro he
    have := E2_reflect K (hnf i hi).1 (hnf j hj).1 (hK _ (List.getElem_mem hi))
      (hK _ (List.getElem_mem hj)) he
    exact absurd (hdec i j hij hj) (not_lt.2 this)

end

end TreeLean
