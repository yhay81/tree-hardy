import TreeLean.C.NatCode

/-!
# B2: a code for labels in `ℕ` at seven ninths of a weight unit per norm unit

The code of `C/NatCode.lean` pays one weight unit per norm unit. Its summand `1 = ω^0` is the
vertex `node 1 []`, two units for norm two. Here the leaf `node 0 []` carries the value `1`
instead: a label-`0` vertex is the natural sum of its children when it has any, and `1` when
it has none (`stepQ`). Every value is then at least `1` (`vQ_pos`), so the leaf still embeds
monotonically, and the value of a vertex with children is unchanged. Two more savings: a
partial-sum vertex over a single tree is that tree itself (`pnQ` uses `wrap`), and so is the
last child of a Veblen vertex.

The worst summand is `levelBase 1 0`, the leaf `node 2 []` of weight `3` and norm `4`, and the
worst wrapped sum is `levelBase 1 0 + levelBase 1 0` repeated at zero arguments. The invariant
`9 · weight + #summands ≤ 7 · norm` covers both (`inv_smQ`), so every term is coded with weight
at most `7 · ts t / 9 + 1` (`weight_EQ_le`), and `D(9N/7) ≤ W_ω(N)` (`nat_lower_seven_ninths`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

namespace NatCodeQ

open NatCode (psiN S_psiN omega_vertex sortDesc_nil sortDesc_single flatten_singletons wrap wL
  wL_append wL_flatten weight_node wL_single)

/-! ## The valuation -/

/-- One step of the valuation. A label-`0` vertex without children has the value `1`. -/
def stepQ : ℕ → List (List Ordinal.{0}) → List Ordinal.{0}
  | 0, Ls => if Ls.isEmpty then [0] else Ls.flatten
  | a + 1, Ls =>
    if S (stepQ a Ls) ≤ phiVal (levelBase a) (Ls.map S) then [psiN a (Ls.map S)]
    else stepQ a Ls

theorem stepQ_zero_nil : stepQ 0 [] = [0] := by simp [stepQ]

theorem stepQ_zero_ne {Ls : List (List Ordinal.{0})} (h : Ls ≠ []) :
    stepQ 0 Ls = Ls.flatten := by
  simp [stepQ, List.isEmpty_iff, h]

theorem stepQ_succ (a : ℕ) (Ls : List (List Ordinal.{0})) : stepQ (a + 1) Ls =
    if S (stepQ a Ls) ≤ phiVal (levelBase a) (Ls.map S) then [psiN a (Ls.map S)]
    else stepQ a Ls := by rw [stepQ]

theorem S_stepQ_succ (a : ℕ) (Ls : List (List Ordinal.{0})) :
    S (stepQ (a + 1) Ls) = max (S (stepQ a Ls)) (phiVal (levelBase a) (Ls.map S)) := by
  rw [stepQ_succ]
  split_ifs with h
  · rw [S_psiN, max_eq_right h]
  · rw [max_eq_left (not_le.1 h).le]

theorem S_stepQ_label_mono {a b : ℕ} (h : a ≤ b) (Ls : List (List Ordinal.{0})) :
    S (stepQ a Ls) ≤ S (stepQ b Ls) := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · exact (ih (by omega)).trans (by rw [S_stepQ_succ]; exact le_max_left _ _)
    · obtain rfl : a = b + 1 := by omega
      exact le_rfl

theorem S_one : S [(0 : Ordinal.{0})] = 1 := by rw [S_singleton, opow_zero]

theorem flat_le_S_stepQ (a : ℕ) (Ls : List (List Ordinal.{0})) :
    S Ls.flatten ≤ S (stepQ a Ls) := by
  refine le_trans ?_ (S_stepQ_label_mono (Nat.zero_le a) Ls)
  rcases Ls with _ | ⟨L, Ls⟩
  · simp
  · rw [stepQ_zero_ne (List.cons_ne_nil _ _)]

theorem one_le_S_stepQ (a : ℕ) (Ls : List (List Ordinal.{0})) (h : ∀ L ∈ Ls, 1 ≤ S L) :
    1 ≤ S (stepQ a Ls) := by
  refine le_trans ?_ (S_stepQ_label_mono (Nat.zero_le a) Ls)
  rcases Ls with _ | ⟨L, Ls⟩
  · rw [stepQ_zero_nil, S_one]
  · rw [stepQ_zero_ne (List.cons_ne_nil _ _)]
    exact (h L (by simp)).trans (S_le_flatten (by simp))

theorem S_stepQ_mono_inj {A B : Type} (a : ℕ) (p : A → List Ordinal.{0})
    (q : B → List Ordinal.{0}) (ss : List A) (ts : List B) (f : Fin ss.length → Fin ts.length)
    (hf : Function.Injective f) (h : ∀ i, S (p (ss.get i)) ≤ S (q (ts.get (f i))))
    (hpos : ∀ y ∈ ts, 1 ≤ S (q y)) :
    S (stepQ a (ss.map p)) ≤ S (stepQ a (ts.map q)) := by
  induction a with
  | zero =>
    by_cases hs : ss = []
    · subst hs
      rw [List.map_nil, stepQ_zero_nil, S_one]
      refine one_le_S_stepQ 0 _ ?_
      intro L hL
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hL
      exact hpos y hy
    · have ht : ts ≠ [] := by
        rintro rfl
        have := (f ⟨0, List.length_pos_of_ne_nil hs⟩).2
        simp at this
      rw [stepQ_zero_ne (by simpa using hs), stepQ_zero_ne (by simpa using ht)]
      exact S_flatten_inj p q ss ts f hf h
  | succ a ih =>
    rw [S_stepQ_succ, S_stepQ_succ, List.map_map, List.map_map]
    exact max_le_max ih (phiVal_mono_inj (nf_levelBase a) _ _ ss ts f hf h)

/-- A bound on a step from bounds on its parts. -/
theorem S_stepQ_le {P : Ordinal.{0}} (Ls : List (List Ordinal.{0}))
    (h0 : S (stepQ 0 Ls) ≤ P) :
    ∀ a, (∀ j < a, phiVal (levelBase j) (Ls.map S) ≤ P) → S (stepQ a Ls) ≤ P
  | 0, _ => h0
  | a + 1, h => by
    rw [S_stepQ_succ]
    exact max_le (S_stepQ_le Ls h0 a (fun j hj => h j (by omega))) (h a (by omega))

theorem S_stepQ_zero_le {P : Ordinal.{0}} (Ls : List (List Ordinal.{0})) (h1 : 1 ≤ P)
    (hf : S Ls.flatten ≤ P) : S (stepQ 0 Ls) ≤ P := by
  rcases Ls with _ | ⟨L, Ls⟩
  · rw [stepQ_zero_nil, S_one]; exact h1
  · rw [stepQ_zero_ne (List.cons_ne_nil _ _)]; exact hf

mutual
  /-- The exponent list of a tree. -/
  def XQ : T ℕ → List Ordinal.{0}
    | .node a ts => stepQ a (XQL ts)
  def XQL : List (T ℕ) → List (List Ordinal.{0})
    | [] => []
    | t :: ts => XQ t :: XQL ts
end

theorem XQL_eq_map (ts : List (T ℕ)) : XQL ts = ts.map XQ := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [XQL, ih]

theorem XQ_node (a : ℕ) (ts : List (T ℕ)) : XQ (T.node a ts) = stepQ a (ts.map XQ) := by
  rw [XQ, XQL_eq_map]

/-- **The valuation.** -/
def vQ (t : T ℕ) : Ordinal.{0} := S (XQ t)

theorem vQ_pos : ∀ t : T ℕ, 1 ≤ vQ t
  | .node a ts => by
    rw [vQ, XQ_node]
    refine one_le_S_stepQ a _ ?_
    intro L hL
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hL
    have := List.sizeOf_lt_of_mem hc
    exact vQ_pos c
termination_by t => sizeOf t
decreasing_by simp_wf; omega

theorem vQ_child_le (b : ℕ) {c : T ℕ} {ts : List (T ℕ)} (hc : c ∈ ts) :
    vQ c ≤ vQ (T.node b ts) := by
  rw [vQ, vQ, XQ_node]
  exact (S_le_flatten (List.mem_map_of_mem hc)).trans (flat_le_S_stepQ b _)

/-- **Monotonicity.** Labels may increase along the embedding. -/
theorem vQ_mono {s t : T ℕ} (e : T.EmbR (fun a b : ℕ => a ≤ b) s t) : vQ s ≤ vQ t := by
  induction e with
  | @sub s b ts t hm _ ih => exact ih.trans (vQ_child_le b hm)
  | root a b ss ts f hab hf _ ih =>
    rw [vQ, vQ, XQ_node, XQ_node]
    exact (S_stepQ_mono_inj a XQ XQ ss ts f hf ih (fun y _ => vQ_pos y)).trans
      (S_stepQ_label_mono hab _)

/-! ## The code -/

/-- Partial sums, each as at most one tree. -/
def pnQ : List (T ℕ) → List (List (T ℕ)) → List (T ℕ)
  | _, [] => []
  | acc, C :: rest => wrap (acc ++ C) ++ pnQ (acc ++ C) rest

/-- The summand trees of a term. -/
def smQ : VT → List (T ℕ)
  | VT.zero => []
  | VT.add p r => smQ p ++ smQ r
  | VT.phi ℓ args γ =>
    if ℓ = 0 ∧ args.all VT.isZ = true then
      (if (smQ γ).isEmpty then [T.node 0 []] else [T.node 1 (wrap (smQ γ))])
    else [T.node (ℓ + 1) (pnQ [] (args.map smQ) ++ wrap ((args.map smQ).flatten ++ smQ γ))]

/-- **The code** of a term: the sum vertex over its summands. -/
def EQ (t : VT) : T ℕ := T.node 0 (smQ t)

theorem smQ_zero : smQ VT.zero = [] := by rw [smQ]

theorem smQ_add (p r : VT) : smQ (VT.add p r) = smQ p ++ smQ r := by rw [smQ]

theorem smQ_phi (ℓ : ℕ) (args : List VT) (γ : VT) : smQ (VT.phi ℓ args γ) =
    if ℓ = 0 ∧ args.all VT.isZ = true then
      (if (smQ γ).isEmpty then [T.node 0 []] else [T.node 1 (wrap (smQ γ))])
    else [T.node (ℓ + 1) (pnQ [] (args.map smQ) ++
      wrap ((args.map smQ).flatten ++ smQ γ))] := by rw [smQ]

theorem smQ_phi_ne (ℓ : ℕ) (args : List VT) (γ : VT) : smQ (VT.phi ℓ args γ) ≠ [] := by
  rw [smQ_phi]; split_ifs <;> simp

theorem smQ_ne_nil : ∀ t : VT, NF t → t ≠ VT.zero → smQ t ≠ []
  | VT.zero, _, h => absurd rfl h
  | VT.add p r, hn, _ => by
    obtain ⟨hp, -⟩ := (NF_add_iff p r).1 hn
    cases p with
    | phi ℓ args γ => rw [smQ_add]; simp [smQ_phi_ne]
    | zero => simp [VT.isPhi] at hp
    | add _ _ => simp [VT.isPhi] at hp
  | VT.phi ℓ args γ, _, _ => smQ_phi_ne ℓ args γ

/-! ### Values -/

/-- The exponents carried by a list of trees. -/
def xq (L : List (T ℕ)) : List Ordinal.{0} := (L.map XQ).flatten

theorem xq_append (A B : List (T ℕ)) : xq (A ++ B) = xq A ++ xq B := by simp [xq]

theorem xq_flatten (Cs : List (List (T ℕ))) : xq Cs.flatten = (Cs.map xq).flatten := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => rw [List.flatten_cons, xq_append, ih]; rfl

theorem XQ_sum {L : List (T ℕ)} (h : L ≠ []) : XQ (T.node 0 L) = xq L := by
  rw [XQ_node, stepQ_zero_ne (by simpa using h)]; rfl

theorem xq_wrap (L : List (T ℕ)) : xq (wrap L) = xq L := by
  unfold wrap
  split_ifs with h
  · rfl
  · have hne : L ≠ [] := by rintro rfl; simp at h
    simp [xq, XQ_sum hne]

theorem vals_wrap {L : List (T ℕ)} (h : L ≠ []) : (wrap L).map vQ = [S (xq L)] := by
  unfold wrap
  split_ifs with h1
  · rcases L with _ | ⟨s, _ | ⟨s', L⟩⟩
    · exact absurd rfl h
    · simp [xq, vQ]
    · simp at h1
  · simp [vQ, XQ_sum h]

theorem mem_xq {L : List (T ℕ)} {u : T ℕ} (hu : u ∈ L) {y : Ordinal.{0}} (hy : y ∈ XQ u) :
    y ∈ xq L := List.mem_flatten.2 ⟨XQ u, List.mem_map_of_mem hu, hy⟩

theorem pnQ_map_ne : ∀ (acc : List (T ℕ)) (L : List (List (T ℕ))), acc ≠ [] →
    (pnQ acc L).map vQ = psum (xq acc) (L.map xq)
  | _, [], _ => rfl
  | acc, C :: rest, h => by
    have h' : acc ++ C ≠ [] := by simp [h]
    rw [pnQ, List.map_append, vals_wrap h', pnQ_map_ne (acc ++ C) rest h', List.map_cons,
      psum, xq_append]
    rfl

theorem pnQ_map (L : List (List (T ℕ))) (h : ∀ C, L.head? = some C → C ≠ []) :
    (pnQ [] L).map vQ = psum [] (L.map xq) := by
  rcases L with _ | ⟨C, rest⟩
  · rfl
  · have hC := h C rfl
    rw [pnQ, List.map_append, List.nil_append, vals_wrap hC, pnQ_map_ne C rest hC,
      List.map_cons, psum]
    rfl

theorem pnQ_xs : ∀ (acc : List (T ℕ)) (L : List (List (T ℕ))),
    ∀ u ∈ pnQ acc L, ∀ y ∈ XQ u, y ∈ xq acc ++ (L.map xq).flatten
  | _, [], u, hu, _, _ => by simp [pnQ] at hu
  | acc, C :: rest, u, hu, y, hy => by
    rw [pnQ, List.mem_append] at hu
    rcases hu with hu | hu
    · have := mem_xq hu hy
      rw [xq_wrap, xq_append] at this
      simp only [List.map_cons, List.flatten_cons, List.mem_append] at this ⊢
      tauto
    · have := pnQ_xs (acc ++ C) rest u hu y hy
      simp only [xq_append, List.map_cons, List.flatten_cons, List.mem_append] at this ⊢
      tauto

/-- **The code carries the natural value.** -/
theorem smQ_X : ∀ t : VT, NF t → (smQ t).map XQ = (ex t).map (fun e => [e]) := by
  intro t
  induction t using VT.ind with
  | hz => intro _; rw [smQ_zero, ex_zero]; rfl
  | ha p r ihp ihr =>
    intro hnf
    obtain ⟨-, hp, hr, -⟩ := (NF_add_iff p r).1 hnf
    rw [smQ_add, ex_add, List.map_append, List.map_append, ihp hp, ihr hr]
  | hp ℓ args γ iha ihγ =>
    intro hnf
    have hnf' := (NF_phi_iff ℓ args γ).1 hnf
    have hxsA : ∀ a ∈ args, xq (smQ a) = ex a := fun a ha => by
      rw [xq, iha a ha (hnf'.1 a ha).1, flatten_singletons]
    have hγx : xq (smQ γ) = ex γ := by rw [xq, ihγ hnf'.2.1, flatten_singletons]
    have hγe : (smQ γ).isEmpty = true → ex γ = [] := by
      intro h
      rw [List.isEmpty_iff] at h
      rw [← hγx, h]; rfl
    have hE : (args.map smQ).map xq = args.map ex := by
      rw [List.map_map]; exact List.map_congr_left hxsA
    have hF : xq ((args.map smQ).flatten ++ smQ γ) = (args.map ex).flatten ++ ex γ := by
      rw [xq_append, xq_flatten, hE, hγx]
    have hhead : ∀ C, (args.map smQ).head? = some C → C ≠ [] := by
      intro C hC
      rcases args with _ | ⟨a, args⟩
      · simp at hC
      · simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hC
        subst hC
        have ha0 : a ≠ VT.zero := fun h => hnf'.2.2.2 (by simp [h])
        exact smQ_ne_nil a (hnf'.1 a (by simp)).1 ha0
    rw [smQ_phi, ex_phi]
    split_ifs with hc hγ
    · -- the summand `1`: the leaf
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      rw [XQ_node, List.map_nil, stepQ_zero_nil, hγe hγ, S_nil]
    · -- `ω^γ`: a label-`1` vertex
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have hne : smQ γ ≠ [] := by simpa [List.isEmpty_iff] using hγ
      have hwne : (wrap (smQ γ)).map XQ ≠ [] := by
        intro h0
        have := vals_wrap hne
        rw [List.map_eq_nil_iff] at h0
        rw [h0] at this
        simp at this
      have h1 : XQ (T.node 1 (wrap (smQ γ))) =
          stepQ (0 + 1) ((wrap (smQ γ)).map XQ) := XQ_node 1 _
      rw [h1, stepQ_succ, stepQ_zero_ne hwne]
      have hS : ((wrap (smQ γ)).map XQ).map S = (wrap (smQ γ)).map vQ := by
        rw [List.map_map]; rfl
      have hfl : ((wrap (smQ γ)).map XQ).flatten = ex γ := by
        change xq (wrap (smQ γ)) = ex γ
        rw [xq_wrap, hγx]
      have hcase : (wrap (smQ γ)).map vQ = [S (ex γ)] := by rw [vals_wrap hne, hγx]
      obtain ⟨hphi, hpsi⟩ := omega_vertex (Or.inr hcase)
      rw [hS, hfl, hphi, if_pos (right_le_opow _ one_lt_omega0), hpsi]
    · -- a Veblen vertex at level `ℓ`
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      set F := (args.map smQ).flatten ++ smQ γ with hFdef
      set ch := pnQ [] (args.map smQ) ++ wrap F with hch
      set ps := psum [] (args.map ex) with hps
      set full := S ((args.map ex).flatten ++ ex γ) with hfull
      set P := Phi (levelBase ℓ) ps full with hP
      have hV : ω ^ P = P := phiP_eps hc γ
      have hP1 : 1 ≤ P := by
        rw [← hV]; exact Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)
      have hS : (ch.map XQ).map S = ch.map vQ := by rw [List.map_map]; rfl
      have hphi : phiVal (levelBase ℓ) (ch.map vQ) = P := by
        by_cases hFe : F = []
        · have hargs : args = [] := by
            rcases args with _ | ⟨a, args⟩
            · rfl
            · have := hhead (smQ a) (by simp)
              have h1 := (List.append_eq_nil_iff.1 hFe).1
              exact absurd (List.flatten_eq_nil_iff.1 h1 (smQ a) (by simp)) this
          have hγ0 : smQ γ = [] := by simpa [hFdef, hargs] using hFe
          have hch0 : ch = [] := by simp [hch, hFe, hargs, pnQ, wrap]
          have hexγ : ex γ = [] := hγe (by simp [hγ0])
          rw [hch0, hP, hps, hfull, hargs, hexγ]
          simp [phiVal, sortDesc_nil, psum]
        · have hvals : ch.map vQ = ps ++ [full] := by
            rw [hch, List.map_append, pnQ_map _ hhead, vals_wrap hFe, hF, hE]
          rw [hvals]
          exact phiVal_sorted (psum_pairwise _ _).1
            (fun y hy => by simpa using psum_le_last [] (args.map ex) (ex γ) y hy)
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
      have hX : ∀ y ∈ (ch.map XQ).flatten, y ∈ (args.map ex).flatten ++ ex γ := by
        intro y hy
        obtain ⟨E, hE', hyE⟩ := List.mem_flatten.1 hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hE'
        rcases List.mem_append.1 hu with hu | hu
        · have := pnQ_xs [] _ u hu y hyE
          rw [hE] at this
          exact List.mem_append_left _ (by simpa [xq] using this)
        · have := mem_xq hu hyE
          rw [xq_wrap, hF] at this
          exact this
      have hguard : S (stepQ ℓ (ch.map XQ)) ≤ phiVal (levelBase ℓ) ((ch.map XQ).map S) := by
        rw [hS, hphi]
        refine S_stepQ_le _ ?_ ℓ ?_
        · refine S_stepQ_zero_le _ hP1 ?_
          rw [← hV]; exact (S_lt fun y hy => hexp y (hX y hy)).le
        · intro j hj
          rw [hS, ← hphi]
          exact Phi_mono_base _ (nf_levelBase j) (nf_levelBase ℓ)
            (levelBase_le_of_level_le hj.le) _
      rw [XQ_node, stepQ_succ, if_pos hguard, hS]
      congr 1
      unfold psiN
      split_ifs with h0
      · subst h0; unfold Ψ0; rw [hphi, if_pos hV]
      · exact hphi

theorem ex_nil_of_smQ {t : VT} (hnf : NF t) (h : smQ t = []) : ex t = [] := by
  have := smQ_X t hnf
  rw [h, List.map_nil] at this
  exact List.map_eq_nil_iff.1 this.symm

theorem vQ_EQ {t : VT} (hnf : NF t) (h : smQ t ≠ []) : vQ (EQ t) = wv t := by
  rw [EQ, vQ, XQ_sum h, xq, smQ_X t hnf, flatten_singletons]; rfl

theorem wv_le_vQ_EQ {t : VT} (hnf : NF t) : wv t ≤ vQ (EQ t) := by
  by_cases h : smQ t = []
  · rw [wv, ex_nil_of_smQ hnf h, S_nil]; exact zero_le
  · rw [vQ_EQ hnf h]

theorem emb_leaf {s : T ℕ} {b : ℕ} (h : T.EmbR (fun a b : ℕ => a ≤ b) s (T.node b [])) :
    ∃ a, s = T.node a [] := by
  cases h with
  | sub hm _ => simp at hm
  | root a b ss ts f _ _ _ =>
    refine ⟨a, ?_⟩
    rcases ss with _ | ⟨x, ss⟩
    · rfl
    · have := (f ⟨0, by simp⟩).2
      simp at this

/-- **Order reflection.** -/
theorem EQ_reflect {a b : VT} (ha : NF a) (hb : NF b)
    (he : T.EmbR (fun a b : ℕ => a ≤ b) (EQ a) (EQ b)) : a.repr ≤ b.repr := by
  apply le_of_not_gt
  intro hlt
  have hw := wv_strictMono_NF hb ha hlt
  by_cases hbn : smQ b = []
  · simp only [EQ] at he
    rw [hbn] at he
    obtain ⟨c, hc⟩ := emb_leaf he
    have han : smQ a = [] := (T.node.inj hc).2
    unfold wv at hw
    rw [ex_nil_of_smQ ha han, S_nil] at hw
    exact absurd hw (not_lt.2 (zero_le))
  · have := (wv_le_vQ_EQ ha).trans ((vQ_mono he).trans (vQ_EQ hb hbn).le)
    exact absurd this (not_le.2 hw)

/-! ### Weight -/

theorem length_le_wL : ∀ L : List (T ℕ), L.length ≤ wL L
  | [] => le_rfl
  | s :: L => by
    have ih := length_le_wL L
    obtain ⟨b, cs⟩ := s
    have : wL (T.node b cs :: L) = (T.node b cs).weight + wL L := by simp [wL]
    rw [this, weight_node, List.length_cons]; omega

theorem wL_wrap (L : List (T ℕ)) : wL (wrap L) = wL L + if L.length ≤ 1 then 0 else 1 := by
  unfold wrap
  split_ifs
  · rfl
  · rw [wL_single, weight_node]; omega

/-- A wrapped list under the invariant. -/
theorem wrap_bound {L : List (T ℕ)} {s : ℕ} (h : 9 * wL L + L.length ≤ 7 * s) :
    9 * wL (wrap L) ≤ 7 * s + 7 := by
  rw [wL_wrap]
  split_ifs with h1 <;> omega

theorem wL_pnQ : ∀ (acc : List (T ℕ)) (Cs : List (List (T ℕ))) (s : ℕ),
    9 * wL (acc ++ Cs.flatten) + (acc ++ Cs.flatten).length ≤ 7 * s →
    9 * wL (pnQ acc Cs) ≤ Cs.length * (7 * s + 7)
  | _, [], _, _ => by simp [pnQ, wL]
  | acc, C :: rest, s, h => by
    have hsplit : acc ++ (C :: rest).flatten = (acc ++ C) ++ rest.flatten := by simp
    rw [hsplit] at h
    have ih := wL_pnQ (acc ++ C) rest s h
    have hw : 9 * wL (wrap (acc ++ C)) ≤ 7 * s + 7 := by
      apply wrap_bound
      rw [wL_append, List.length_append] at h
      omega
    rw [pnQ, wL_append, List.length_cons]
    nlinarith

theorem sum_le_of_le {f g : VT → ℕ} {L : List VT} (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- **The invariant**: `9 · weight + #summands ≤ 7 · norm`. -/
theorem inv_smQ : ∀ t : VT, NF t → 9 * wL (smQ t) + (smQ t).length ≤ 7 * ts t := by
  intro t
  induction t using VT.ind with
  | hz => intro _; simp [smQ_zero, wL, ts]
  | ha p r ihp ihr =>
    intro hnf
    obtain ⟨-, hp, hr, -⟩ := (NF_add_iff p r).1 hnf
    have := ihp hp; have := ihr hr
    rw [smQ_add, wL_append, List.length_append, ts_add]; omega
  | hp ℓ args γ iha ihγ =>
    intro hnf
    have hnf' := (NF_phi_iff ℓ args γ).1 hnf
    have ihγ' := ihγ hnf'.2.1
    set k := args.length with hk
    set S0 := (args.map ts).sum with hS0
    have hts : ts (VT.phi ℓ args γ) = (k + 2) * (1 + ℓ + S0 + ts γ) := ts_phi ℓ args γ
    -- the arguments together
    have hA : 9 * wL (args.map smQ).flatten + (args.map smQ).flatten.length ≤ 7 * S0 := by
      rw [wL_flatten, List.length_flatten, List.map_map, List.map_map, Nat.mul_comm 9,
        ← List.sum_map_mul_right, ← List.sum_map_add, hS0, Nat.mul_comm 7,
        ← List.sum_map_mul_right]
      exact sum_le_of_le fun a ha => by
        have := iha a ha (hnf'.1 a ha).1
        simp only [Function.comp]; omega
    have hγlen := length_le_wL (smQ γ)
    rw [smQ_phi, hts]
    split_ifs with hc hγ
    · -- the leaf `1`
      simp only [List.length_singleton, wL_single, weight_node, show wL [] = 0 from rfl]
      have : 2 * 1 ≤ (k + 2) * (1 + ℓ + S0 + ts γ) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · -- `ω^γ`
      have hne : smQ γ ≠ [] := by simpa [List.isEmpty_iff] using hγ
      have hl1 : 1 ≤ (smQ γ).length := List.length_pos_of_ne_nil hne
      have hw := wrap_bound ihγ'
      simp only [List.length_singleton, wL_single, weight_node]
      have : 2 * (1 + ts γ) ≤ (k + 2) * (1 + ℓ + S0 + ts γ) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · -- a Veblen vertex
      simp only [List.length_singleton, wL_single, weight_node, wL_append]
      have hpn := wL_pnQ [] (args.map smQ) S0 (by simpa using hA)
      rw [List.length_map, ← hk] at hpn
      set F := (args.map smQ).flatten ++ smQ γ with hF
      have hFinv : 9 * wL F + F.length ≤ 7 * (S0 + ts γ) := by
        rw [hF, wL_append, List.length_append]; omega
      by_cases hFe : F = []
      · have hargs : args = [] := by
          rcases args with _ | ⟨a, args⟩
          · rfl
          · have ha0 : a ≠ VT.zero := fun h => hnf'.2.2.2 (by simp [h])
            have := smQ_ne_nil a (hnf'.1 a (by simp)).1 ha0
            have h1 := (List.append_eq_nil_iff.1 hFe).1
            exact absurd (List.flatten_eq_nil_iff.1 h1 (smQ a) (by simp)) this
        have hℓ : 1 ≤ ℓ := by
          by_contra h0
          exact hc ⟨by omega, by simp [hargs]⟩
        have hk0 : k = 0 := by simp [hk, hargs]
        rw [hFe, show wrap ([] : List (T ℕ)) = [] from rfl, show wL ([] : List (T ℕ)) = 0 from rfl]
        rw [hk0] at hpn ⊢
        nlinarith
      · have hwF := wrap_bound hFinv
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · -- no arguments: the level is positive and `γ` is not zero
          have hargs : args = [] := List.length_eq_zero_iff.1 hk0
          have hℓ : 1 ≤ ℓ := by
            by_contra h0
            exact hc ⟨by omega, by simp [hargs]⟩
          have hγne : smQ γ ≠ [] := by simpa [hF, hargs] using hFe
          have : 1 ≤ (smQ γ).length := List.length_pos_of_ne_nil hγne
          rw [hk0] at hpn ⊢
          nlinarith
        · -- the head argument is not zero, so `S0 ≥ 2`
          obtain ⟨a, rest, hargs⟩ : ∃ a rest, args = a :: rest := by
            rcases args with _ | ⟨a, rest⟩
            · simp [hk] at hkpos
            · exact ⟨a, rest, rfl⟩
          have ha0 : a ≠ VT.zero := fun h => hnf'.2.2.2 (by simp [hargs, h])
          have hanf : NF a := (hnf'.1 a (by simp [hargs])).1
          have hane := smQ_ne_nil a hanf ha0
          have hinva := iha a (by simp [hargs]) hanf
          have hla := length_le_wL (smQ a)
          have hla1 : 1 ≤ (smQ a).length := List.length_pos_of_ne_nil hane
          have hS0a : ts a ≤ S0 := by rw [hS0, hargs]; simp
          have hS02 : 2 ≤ S0 := by omega
          have e1 := Nat.zero_le (k * ℓ)
          have e2 := Nat.zero_le (k * ts γ)
          nlinarith

theorem wL_smQ_le {t : VT} (hnf : NF t) : 9 * wL (smQ t) ≤ 7 * ts t := by
  have := inv_smQ t hnf; omega

theorem weight_EQ_le {t : VT} (hnf : NF t) : (EQ t).weight ≤ 7 * ts t / 9 + 1 := by
  rw [EQ, weight_node]; have := wL_smQ_le hnf; omega

end NatCodeQ

/-! ## The lower bound -/

namespace C

/-- The code at cost `7n/9 + 1`. -/
def natCodingSevenNinths (K : ℕ) :
    OrdinalCoding (X := T ℕ) (T.EmbR (fun a b : ℕ => a ≤ b)) T.weight (levelBase (K+1) 0)
      (fun n => 7 * n / 9 + 1) where
  encode := NatCodeQ.EQ
  size_le _ hnf _ := NatCodeQ.weight_EQ_le hnf
  reflect ha hb _ _ he := NatCodeQ.EQ_reflect ha hb he

/-- **Lower bound at slope `9/7`.** There is a bad sequence of trees with natural-number labels,
the `i`-th of weight at most `i + 1 + N`, as long as the controlled descent below `Λ` from
input `⌊9N/7⌋`. -/
theorem nat_lower_seven_ninths (N : ℕ) :
    ∃ xs : List (T ℕ), BadNat N xs ∧
      xs.length = OrdinaryDiagonal.limitLength (9 * N / 7) := by
  obtain ⟨xs, hxs, hlen⟩ := (natCodingSevenNinths (9 * N / 7 / 2)).realize
    (limit := OneLabel.vertexLimit N) (fun j => 9 * N / 7 + j / 7) (by
      intro i n hn
      unfold OneLabel.vertexLimit
      omega)
  refine ⟨xs, ⟨fun i hi => hxs.bounded i hi, fun i j hj hij => hxs.bad i j hij hj⟩, ?_⟩
  rw [hlen, Gf_slope_eq_Gc, OrdinaryDiagonal.limitLength_eq_at_level (x := 9 * N / 7)
    (k := 9 * N / 7 / 2 + 1) (by omega)]

end C

end

end TreeLean
