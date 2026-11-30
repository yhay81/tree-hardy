import TreeLean.C.NatLabel
import TreeLean.C.NatResidual

/-!
# B2: a code for labels in `ℕ` at one weight unit per norm unit

The code `E1` of `Proof/Code1.lean` serves `k + 1` labels, so label `0` does double duty: a
vertex with at most two children is a sum and one with three or more is a level-`0` Veblen
vertex. Sums are therefore binary combs, and each summand `ω^x` needs the padded gadget
`node 0 [leaf, leaf, ·]`, five vertices for the term `1` of norm `2`.

With labels in `ℕ` the roles are told apart by the label instead:

* label `0` is the natural sum of its children, of any arity;
* label `a + 1` is the level-`a` Veblen value of its sorted children, guarded by the value at
  label `a` (so the valuation is monotone when a label increases, `vN_mono`).

The summand `ω^γ` is a label-`1` vertex over the code of `γ` (with a sum vertex only if `γ`
has two or more summands), so `1 = node 1 []` costs two weight units for norm two. A level-`ℓ`
vertex costs `ℓ + 2` and is paid by the factor `k + 2` that the norm puts on `1 + ℓ`. Every
term `t` is coded with weight at most `ts t + 1` (`weight_EN_le`), and the lower bound for
`BadNat` becomes `limitLength N ≤ W_ω(N)` (`nat_lower_one`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

namespace NatCode

/-! ## The valuation -/

/-- The exponent of the level-`a` Veblen value of a list of values. -/
def psiN (a : ℕ) (B : List Ordinal.{0}) : Ordinal.{0} :=
  if a = 0 then Ψ0 B else phiVal (levelBase a) B

theorem fix_phiVal_pos {a : ℕ} (ha : a ≠ 0) (B : List Ordinal.{0}) :
    ω ^ phiVal (levelBase a) B = phiVal (levelBase a) B := by
  obtain ⟨y, hy⟩ := Phi_mem_range ((sortDesc B).tail.reverse) (nf_levelBase a)
    ((sortDesc B).headD 0)
  rw [phiVal, ← hy]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  exact levelBase_eps b y

theorem S_psiN (a : ℕ) (B : List Ordinal.{0}) : S [psiN a B] = phiVal (levelBase a) B := by
  rw [S_singleton]
  unfold psiN
  split_ifs with h
  · subst h; exact Ψ0_spec B
  · exact fix_phiVal_pos h B

/-- One step of the valuation, from the exponent lists of the children. -/
def stepN : ℕ → List (List Ordinal.{0}) → List Ordinal.{0}
  | 0, Ls => Ls.flatten
  | a + 1, Ls =>
    if S (stepN a Ls) ≤ phiVal (levelBase a) (Ls.map S) then [psiN a (Ls.map S)]
    else stepN a Ls

theorem stepN_zero (Ls : List (List Ordinal.{0})) : stepN 0 Ls = Ls.flatten := by rw [stepN]

theorem stepN_succ (a : ℕ) (Ls : List (List Ordinal.{0})) : stepN (a + 1) Ls =
    if S (stepN a Ls) ≤ phiVal (levelBase a) (Ls.map S) then [psiN a (Ls.map S)]
    else stepN a Ls := by rw [stepN]

theorem S_stepN_succ (a : ℕ) (Ls : List (List Ordinal.{0})) :
    S (stepN (a + 1) Ls) = max (S (stepN a Ls)) (phiVal (levelBase a) (Ls.map S)) := by
  rw [stepN_succ]
  split_ifs with h
  · rw [S_psiN, max_eq_right h]
  · rw [max_eq_left (not_le.1 h).le]

theorem S_stepN_label_mono {a b : ℕ} (h : a ≤ b) (Ls : List (List Ordinal.{0})) :
    S (stepN a Ls) ≤ S (stepN b Ls) := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · exact (ih (by omega)).trans (by rw [S_stepN_succ]; exact le_max_left _ _)
    · obtain rfl : a = b + 1 := by omega
      exact le_rfl

theorem flat_le_S_stepN (a : ℕ) (Ls : List (List Ordinal.{0})) :
    S Ls.flatten ≤ S (stepN a Ls) := by
  have := S_stepN_label_mono (Nat.zero_le a) Ls
  rwa [stepN_zero] at this

theorem S_stepN_mono_inj {A B : Type} (a : ℕ) (p : A → List Ordinal.{0})
    (q : B → List Ordinal.{0}) (ss : List A) (ts : List B) (f : Fin ss.length → Fin ts.length)
    (hf : Function.Injective f) (h : ∀ i, S (p (ss.get i)) ≤ S (q (ts.get (f i)))) :
    S (stepN a (ss.map p)) ≤ S (stepN a (ts.map q)) := by
  induction a with
  | zero => rw [stepN_zero, stepN_zero]; exact S_flatten_inj p q ss ts f hf h
  | succ a ih =>
    rw [S_stepN_succ, S_stepN_succ, List.map_map, List.map_map]
    exact max_le_max ih (phiVal_mono_inj (nf_levelBase a) _ _ ss ts f hf h)

/-- A bound on a step from bounds on its parts. -/
theorem S_stepN_le {P : Ordinal.{0}} (Ls : List (List Ordinal.{0})) (hflat : S Ls.flatten ≤ P) :
    ∀ a, (∀ j < a, phiVal (levelBase j) (Ls.map S) ≤ P) → S (stepN a Ls) ≤ P
  | 0, _ => by rw [stepN_zero]; exact hflat
  | a + 1, h => by
    rw [S_stepN_succ]
    exact max_le (S_stepN_le Ls hflat a (fun j hj => h j (by omega))) (h a (by omega))

mutual
  /-- The exponent list of a tree. -/
  def XN : T ℕ → List Ordinal.{0}
    | .node a ts => stepN a (XNL ts)
  def XNL : List (T ℕ) → List (List Ordinal.{0})
    | [] => []
    | t :: ts => XN t :: XNL ts
end

theorem XNL_eq_map (ts : List (T ℕ)) : XNL ts = ts.map XN := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [XNL, ih]

theorem XN_node (a : ℕ) (ts : List (T ℕ)) : XN (T.node a ts) = stepN a (ts.map XN) := by
  rw [XN, XNL_eq_map]

/-- **The valuation.** -/
def vN (t : T ℕ) : Ordinal.{0} := S (XN t)

theorem vN_child_le (b : ℕ) {c : T ℕ} {ts : List (T ℕ)} (hc : c ∈ ts) :
    vN c ≤ vN (T.node b ts) := by
  rw [vN, vN, XN_node]
  exact (S_le_flatten (List.mem_map_of_mem hc)).trans (flat_le_S_stepN b _)

/-- **Monotonicity.** Labels may increase along the embedding. -/
theorem vN_mono {s t : T ℕ} (e : T.EmbR (fun a b : ℕ => a ≤ b) s t) : vN s ≤ vN t := by
  induction e with
  | @sub s b ts t hm _ ih => exact ih.trans (vN_child_le b hm)
  | root a b ss ts f hab hf _ ih =>
    rw [vN, vN, XN_node, XN_node]
    exact (S_stepN_mono_inj a XN XN ss ts f hf ih).trans (S_stepN_label_mono hab _)

/-! ## The code -/

/-- At most one tree carrying the sum of a list: the list itself if it is that short, else a
sum vertex over it. -/
def wrap (L : List (T ℕ)) : List (T ℕ) := if L.length ≤ 1 then L else [T.node 0 L]

/-- Partial-sum vertices. -/
def pnN : List (T ℕ) → List (List (T ℕ)) → List (T ℕ)
  | _, [] => []
  | acc, C :: rest => T.node 0 (acc ++ C) :: pnN (acc ++ C) rest

/-- The summand trees of a term. -/
def smN : VT → List (T ℕ)
  | VT.zero => []
  | VT.add p r => smN p ++ smN r
  | VT.phi ℓ args γ =>
    if ℓ = 0 ∧ args.all VT.isZ = true then [T.node 1 (wrap (smN γ))]
    else [T.node (ℓ + 1) (pnN [] (args.map smN) ++ [T.node 0 ((args.map smN).flatten ++ smN γ)])]

/-- **The code** of a term: the sum vertex over its summands. -/
def EN (t : VT) : T ℕ := T.node 0 (smN t)

theorem smN_zero : smN VT.zero = [] := by rw [smN]

theorem smN_add (p r : VT) : smN (VT.add p r) = smN p ++ smN r := by rw [smN]

theorem smN_phi (ℓ : ℕ) (args : List VT) (γ : VT) : smN (VT.phi ℓ args γ) =
    if ℓ = 0 ∧ args.all VT.isZ = true then [T.node 1 (wrap (smN γ))]
    else [T.node (ℓ + 1) (pnN [] (args.map smN) ++
      [T.node 0 ((args.map smN).flatten ++ smN γ)])] := by rw [smN]

/-! ### Values -/

/-- The exponents carried by a list of trees. -/
def xs (L : List (T ℕ)) : List Ordinal.{0} := (L.map XN).flatten

theorem xs_append (A B : List (T ℕ)) : xs (A ++ B) = xs A ++ xs B := by simp [xs]

theorem xs_flatten (Cs : List (List (T ℕ))) : xs Cs.flatten = (Cs.map xs).flatten := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => rw [List.flatten_cons, xs_append, ih]; rfl

theorem vN_sum (L : List (T ℕ)) : vN (T.node 0 L) = S (xs L) := by
  rw [vN, XN_node, stepN_zero]; rfl

theorem XN_sum (L : List (T ℕ)) : XN (T.node 0 L) = xs L := by
  rw [XN_node, stepN_zero]; rfl

theorem pnN_map : ∀ (acc : List (T ℕ)) (L : List (List (T ℕ))),
    (pnN acc L).map vN = psum (xs acc) (L.map xs)
  | _, [] => rfl
  | acc, C :: rest => by
    rw [pnN, List.map_cons, vN_sum, pnN_map (acc ++ C) rest, List.map_cons, psum, xs_append]

theorem pnN_xs : ∀ (acc : List (T ℕ)) (L : List (List (T ℕ))),
    ∀ u ∈ pnN acc L, ∀ y ∈ XN u, y ∈ xs acc ++ (L.map xs).flatten
  | _, [], u, hu, _, _ => by simp [pnN] at hu
  | acc, C :: rest, u, hu, y, hy => by
    rw [pnN, List.mem_cons] at hu
    rcases hu with rfl | hu
    · rw [XN_sum, xs_append] at hy
      simp only [List.map_cons, List.flatten_cons, List.mem_append] at hy ⊢
      tauto
    · have := pnN_xs (acc ++ C) rest u hu y hy
      simp only [xs_append, List.map_cons, List.flatten_cons, List.mem_append] at this ⊢
      tauto

theorem xs_wrap (L : List (T ℕ)) : xs (wrap L) = xs L := by
  unfold wrap
  split_ifs
  · rfl
  · simp [xs, XN_sum]

theorem vals_wrap (L : List (T ℕ)) :
    ((wrap L).map vN = [] ∧ xs L = []) ∨ (wrap L).map vN = [S (xs L)] := by
  unfold wrap
  split_ifs with h
  · rcases L with _ | ⟨s, _ | ⟨s', L⟩⟩
    · left; simp [xs]
    · right; simp [xs, vN]
    · simp at h
  · right; simp [vN_sum]

theorem sortDesc_nil : sortDesc ([] : List Ordinal.{0}) = [] :=
  sortDesc_eq_of_pairwise List.Pairwise.nil

theorem sortDesc_single (x : Ordinal.{0}) : sortDesc [x] = [x] :=
  sortDesc_eq_of_pairwise (List.pairwise_singleton _ _)

/-- A label-`1` vertex with at most one child is `ω` to the power of the child. -/
theorem omega_vertex {B : List Ordinal.{0}} {x : Ordinal.{0}}
    (h : (B = [] ∧ x = 0) ∨ B = [x]) :
    phiVal (levelBase 0) B = ω ^ x ∧ psiN 0 B = x := by
  have hphi : phiVal (levelBase 0) B = ω ^ x := by
    rcases h with ⟨rfl, rfl⟩ | rfl
    · simp [phiVal, sortDesc_nil, Phi, levelBase_zero_apply]
    · simp [phiVal, sortDesc_single, Phi, levelBase_zero_apply]
  refine ⟨hphi, ?_⟩
  unfold psiN Ψ0
  rw [if_pos rfl, hphi]
  split_ifs with hfix
  · exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).1 hfix.le)
      ((opow_le_opow_iff_right one_lt_omega0).1 hfix.ge)
  · rcases h with ⟨rfl, rfl⟩ | rfl
    · simp [sortDesc_nil]
    · simp [sortDesc_single]

theorem flatten_singletons (L : List Ordinal.{0}) : (L.map fun e => [e]).flatten = L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

/-- **The code carries the natural value.** -/
theorem smN_X : ∀ t : VT, NF t → (smN t).map XN = (ex t).map (fun e => [e]) := by
  intro t
  induction t using VT.ind with
  | hz => intro _; rw [smN_zero, ex_zero]; rfl
  | ha p r ihp ihr =>
    intro hnf
    obtain ⟨-, hp, hr, -⟩ := (NF_add_iff p r).1 hnf
    rw [smN_add, ex_add, List.map_append, List.map_append, ihp hp, ihr hr]
  | hp ℓ args γ iha ihγ =>
    intro hnf
    have hnf' := (NF_phi_iff ℓ args γ).1 hnf
    have hxsA : ∀ a ∈ args, xs (smN a) = ex a := fun a ha => by
      rw [xs, iha a ha (hnf'.1 a ha).1, flatten_singletons]
    have hγx : xs (smN γ) = ex γ := by rw [xs, ihγ hnf'.2.1, flatten_singletons]
    have hE : (args.map smN).map xs = args.map ex := by
      rw [List.map_map]; exact List.map_congr_left hxsA
    have hF : xs ((args.map smN).flatten ++ smN γ) = (args.map ex).flatten ++ ex γ := by
      rw [xs_append, xs_flatten, hE, hγx]
    rw [smN_phi, ex_phi]
    split_ifs with hc
    · -- `ω^γ`: a label-`1` vertex
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have h1 : XN (T.node 1 (wrap (smN γ))) =
          stepN (0 + 1) ((wrap (smN γ)).map XN) := XN_node 1 _
      rw [h1, stepN_succ, stepN_zero]
      have hS : ((wrap (smN γ)).map XN).map S = (wrap (smN γ)).map vN := by
        rw [List.map_map]; rfl
      have hfl : ((wrap (smN γ)).map XN).flatten = ex γ := by
        change xs (wrap (smN γ)) = ex γ
        rw [xs_wrap, hγx]
      have hcase : ((wrap (smN γ)).map vN = [] ∧ S (ex γ) = 0) ∨
          (wrap (smN γ)).map vN = [S (ex γ)] := by
        rcases vals_wrap (smN γ) with ⟨h0, hx⟩ | h1
        · left; rw [← hγx, hx]; exact ⟨h0, S_nil⟩
        · right; rw [h1, hγx]
      obtain ⟨hphi, hpsi⟩ := omega_vertex hcase
      rw [hS, hfl, hphi, if_pos (right_le_opow _ one_lt_omega0), hpsi]
    · -- a Veblen vertex at level `ℓ`
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      set ch := pnN [] (args.map smN) ++ [T.node 0 ((args.map smN).flatten ++ smN γ)] with hch
      set ps := psum [] (args.map ex) with hps
      set full := S ((args.map ex).flatten ++ ex γ) with hfull
      set P := Phi (levelBase ℓ) ps full with hP
      have hvals : ch.map vN = ps ++ [full] := by
        rw [hch, List.map_append, pnN_map, List.map_singleton, vN_sum, hF, hE]
        rfl
      have hS : (ch.map XN).map S = ch.map vN := by rw [List.map_map]; rfl
      have hphi : phiVal (levelBase ℓ) (ch.map vN) = P := by
        rw [hvals]
        exact phiVal_sorted (psum_pairwise _ _).1
          (fun y hy => by simpa using psum_le_last [] (args.map ex) (ex γ) y hy)
      have hV : ω ^ P = P := phiP_eps hc γ
      -- every exponent below the vertex lies below its value
      have hwv : wv (VT.phi ℓ args γ) = P := wv_phi ℓ args γ
      have hinv := (nf_inv _ hnf).2 ℓ args γ rfl
      have hexp : ∀ y ∈ (args.map ex).flatten ++ ex γ, y < P := by
        intro y hy
        rw [← hwv]
        have hlt : ω ^ y < ω ^ wv (VT.phi ℓ args γ) := by
          rw [wv_phi_eps hc γ]
          rcases List.mem_append.1 hy with hy | hy
          · obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
            obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hE'
            exact (le_S hyE).trans_lt (hinv.1 a ha)
          · exact (le_S hy).trans_lt hinv.2
        exact (opow_lt_opow_iff_right one_lt_omega0).1 hlt
      have hX : ∀ y ∈ (ch.map XN).flatten, y ∈ (args.map ex).flatten ++ ex γ := by
        intro y hy
        obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hE'
        rcases List.mem_append.1 hu with hu | hu
        · have := pnN_xs [] _ u hu y hyE
          rw [hE] at this
          exact List.mem_append_left _ (by simpa [xs] using this)
        · rw [List.mem_singleton] at hu
          rw [hu, XN_sum, hF] at hyE
          exact hyE
      have hguard : S (stepN ℓ (ch.map XN)) ≤ phiVal (levelBase ℓ) ((ch.map XN).map S) := by
        rw [hS, hphi]
        refine S_stepN_le _ ?_ ℓ ?_
        · rw [← hV]; exact (S_lt fun y hy => hexp y (hX y hy)).le
        · intro j hj
          rw [hS, ← hphi]
          exact Phi_mono_base _ (nf_levelBase j) (nf_levelBase ℓ)
            (levelBase_le_of_level_le hj.le) _
      rw [XN_node, stepN_succ, if_pos hguard, hS]
      congr 1
      unfold psiN
      split_ifs with h0
      · subst h0; unfold Ψ0; rw [hphi, if_pos hV]
      · exact hphi

theorem vN_EN (t : VT) (hnf : NF t) : vN (EN t) = wv t := by
  rw [EN, vN_sum, xs, smN_X t hnf, flatten_singletons]; rfl

/-! ### Weight -/

/-- Total weight of a list of trees. -/
def wL (L : List (T ℕ)) : ℕ := (L.map T.weight).sum

theorem wL_append (A B : List (T ℕ)) : wL (A ++ B) = wL A + wL B := by simp [wL]

theorem wL_flatten (Cs : List (List (T ℕ))) : wL Cs.flatten = (Cs.map wL).sum := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => rw [List.flatten_cons, wL_append, ih, List.map_cons, List.sum_cons]

theorem weight_node (b : ℕ) (cs : List (T ℕ)) : (T.node b cs).weight = 1 + b + wL cs :=
  C.NatRes.weight_node b cs

theorem wL_single (s : T ℕ) : wL [s] = s.weight := by simp [wL]

theorem wL_pnN : ∀ (acc : List (T ℕ)) (Cs : List (List (T ℕ))),
    wL (pnN acc Cs) ≤ Cs.length * (1 + wL acc + wL Cs.flatten)
  | _, [] => by simp [pnN, wL]
  | acc, C :: rest => by
    have ih := wL_pnN (acc ++ C) rest
    rw [wL_append] at ih
    rw [pnN, show T.node 0 (acc ++ C) :: pnN (acc ++ C) rest =
      [T.node 0 (acc ++ C)] ++ pnN (acc ++ C) rest from rfl, wL_append, wL_single, weight_node,
      wL_append, List.flatten_cons, wL_append, List.length_cons]
    nlinarith

theorem length_smN_le : ∀ t : VT, 2 * (smN t).length ≤ ts t := by
  intro t
  induction t using VT.ind with
  | hz => simp [smN_zero]
  | ha p r ihp ihr => rw [smN_add, List.length_append, ts_add]; omega
  | hp ℓ args γ _ _ =>
    rw [smN_phi, ts_phi]
    have : 2 * 1 ≤ (args.length + 2) * (1 + ℓ + (args.map ts).sum + ts γ) :=
      Nat.mul_le_mul (by omega) (by omega)
    split_ifs <;> simpa using this

/-- **One weight unit per norm unit.** -/
theorem wL_smN_le : ∀ t : VT, wL (smN t) ≤ ts t := by
  intro t
  induction t using VT.ind with
  | hz => simp [smN_zero, wL]
  | ha p r ihp ihr => rw [smN_add, wL_append, ts_add]; omega
  | hp ℓ args γ iha ihγ =>
    have hA : wL (args.map smN).flatten ≤ (args.map ts).sum := by
      rw [wL_flatten, List.map_map]
      exact sum_map_le (fun a ha => iha a ha)
    have hlen := length_smN_le γ
    rw [smN_phi, ts_phi]
    split_ifs with hc
    · obtain ⟨rfl, -⟩ := hc
      rw [wL_single, weight_node]
      by_cases h1 : (smN γ).length ≤ 1
      · rw [wrap, if_pos h1]
        nlinarith
      · rw [wrap, if_neg h1, wL_single, weight_node]
        have : 4 ≤ ts γ := by omega
        nlinarith
    · rw [wL_single, weight_node, wL_append, wL_single, weight_node, wL_append]
      have hp := wL_pnN [] (args.map smN)
      simp only [List.length_map, show wL ([] : List (T ℕ)) = 0 from rfl] at hp
      set k := args.length
      set A := wL (args.map smN).flatten
      set G := wL (smN γ)
      set S0 := (args.map ts).sum
      have hkA : k * A ≤ k * S0 := Nat.mul_le_mul_left k hA
      have hpos : 1 ≤ ℓ + S0 := by
        by_cases hℓ : ℓ = 0
        · have hnz : args.all VT.isZ = false := by simpa [hℓ] using hc
          have := one_le_sum_ts hnz
          omega
        · omega
      nlinarith

theorem weight_EN_le (t : VT) : (EN t).weight ≤ ts t + 1 := by
  rw [EN, weight_node]; have := wL_smN_le t; omega

end NatCode

/-! ## The lower bound -/

namespace C

/-- The code at cost `n + 1`; the bound `levelBase (K+1) 0` only fixes the yardstick. -/
def natCodingOne (K : ℕ) :
    OrdinalCoding (X := T ℕ) (T.EmbR (fun a b : ℕ => a ≤ b)) T.weight (levelBase (K+1) 0)
      (fun n => n+1) where
  encode := NatCode.EN
  size_le t _ _ := NatCode.weight_EN_le t
  reflect := by
    intro a b ha hb _ _ he
    apply le_of_not_gt
    intro hlt
    have := NatCode.vN_mono he
    rw [NatCode.vN_EN a ha, NatCode.vN_EN b hb] at this
    exact absurd this (not_le.2 (wv_strictMono_NF hb ha hlt))

/-- **Lower bound at slope one.** There is a bad sequence of trees with natural-number labels,
the `i`-th of weight at most `i + 1 + N`, as long as the controlled descent below `Λ` from
input `N`. -/
theorem nat_lower_one (N : ℕ) :
    ∃ xs : List (T ℕ), BadNat N xs ∧ xs.length = OrdinaryDiagonal.limitLength N := by
  obtain ⟨xs, hxs, hlen⟩ := (natCodingOne (N/2)).realize
    (limit := OneLabel.vertexLimit N) (fun j => N + j/7) (by
      intro i n hn
      unfold OneLabel.vertexLimit
      omega)
  refine ⟨xs, ⟨fun i hi => hxs.bounded i hi, fun i j hj hij => hxs.bad i j hij hj⟩, ?_⟩
  rw [hlen, Gf_slope_eq_Gc, OrdinaryDiagonal.limitLength_eq_at_level (x := N)
    (k := N/2+1) (by omega)]

end C

end

end TreeLean
