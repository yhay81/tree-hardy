import TreeLean.C.ChainLabel
import TreeLean.Proof.OrdinaryLimit

/-!
# B2, lower half: trees with labels in `ℕ`

Labels are natural numbers, ordered as usual, and a tree's weight counts each vertex as one
plus its label (`T.weight`). The chain coding of `C/ChainLabel.lean` with `K + 1` labels,
relabelled into `ℕ`, still reflects the order. Its weight, labels included, stays below
`7·ts + 1` (`weight_E1_le`): the norm `ts` already pays for the level of every Veblen vertex.
Choosing `K` from the initial budget gives a bad sequence as long as the controlled descent
below the supremum `Λ` of all levels (`nat_lower`):

  `limitLength ⌊N/7⌋ ≤ W_ω(N)`.

The sharper count `2·weight ≤ 5·ts + 2` (`weight_E1_le_five_halves`) improves this to
`limitLength ⌊2N/5⌋ ≤ W_ω(N)` (`nat_lower_two_fifths`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## Relabelling -/

namespace T

variable {L L' : Type}

mutual
  /-- Apply a function to every label. -/
  def relabel (f : L → L') : T L → T L'
    | node a ts => node (f a) (relabelL f ts)
  def relabelL (f : L → L') : List (T L) → List (T L')
    | [] => []
    | t :: ts => relabel f t :: relabelL f ts
end

theorem relabelL_eq_map (f : L → L') : ∀ ts : List (T L), relabelL f ts = ts.map (relabel f)
  | [] => rfl
  | t :: ts => by rw [relabelL, relabelL_eq_map f ts]; rfl

theorem relabel_node (f : L → L') (a : L) (ts : List (T L)) :
    relabel f (node a ts) = node (f a) (ts.map (relabel f)) := by
  rw [relabel, relabelL_eq_map]

mutual
  theorem size_relabel (f : L → L') : ∀ t : T L, (relabel f t).size = t.size
    | node a ts => by rw [relabel, size, size, sizeL_relabel f ts]
  theorem sizeL_relabel (f : L → L') : ∀ ts : List (T L), sizeL (relabelL f ts) = sizeL ts
    | [] => rfl
    | t :: ts => by rw [relabelL, sizeL, sizeL, size_relabel f t, sizeL_relabel f ts]
end

/-- Reflection: an embedding of relabelled trees comes from one of the originals, as soon as
the relabelling reflects the label orders. -/
theorem embR_of_relabel {r : L → L → Prop} {r' : L' → L' → Prop} (f : L → L')
    (hf : ∀ a b, r' (f a) (f b) → r a b) :
    ∀ {s' t' : T L'}, EmbR r' s' t' → ∀ s t : T L, relabel f s = s' → relabel f t = t' →
      EmbR r s t := by
  intro s' t' e
  induction e with
  | @sub s' b ts' t'' hm _ ih =>
    intro s t hs ht
    obtain ⟨b0, ts0⟩ := t
    rw [relabel_node] at ht
    injection ht with hb hts
    subst hts
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
    exact EmbR.sub hc (ih s c hs rfl)
  | root a b ss' ts' f' hab hinj _ ih =>
    intro s t hs ht
    obtain ⟨a0, ss0⟩ := s
    obtain ⟨b0, ts0⟩ := t
    rw [relabel_node] at hs ht
    injection hs with ha hss
    injection ht with hb hts
    subst ha hb hss hts
    have hls : (ss0.map (relabel f)).length = ss0.length := List.length_map ..
    have hlt : (ts0.map (relabel f)).length = ts0.length := List.length_map ..
    refine EmbR.root a0 b0 ss0 ts0 (fun i => Fin.cast hlt (f' (Fin.cast hls.symm i)))
      (hf _ _ hab) ?_ ?_
    · intro i j hij
      have := hinj (Fin.cast_injective hlt hij)
      exact Fin.cast_injective _ this
    · intro i
      apply ih (Fin.cast hls.symm i)
      · simp
      · simp

end T

/-! ## Labels of the codes -/

variable (K : ℕ)

mutual
  /-- Sum of the label values of a tree over `Fin (K+1)`. -/
  def labF : T (Fin (K + 1)) → ℕ
    | .node a ts => a.val + labFL ts
  def labFL : List (T (Fin (K + 1))) → ℕ
    | [] => 0
    | t :: ts => labF t + labFL ts
end

mutual
  theorem labSum_relabel : ∀ t : T (Fin (K + 1)), (T.relabel Fin.val t).labSum = labF K t
    | .node a ts => by rw [T.relabel, T.labSum, labF, labSumL_relabel ts]
  theorem labSumL_relabel : ∀ ts : List (T (Fin (K + 1))),
      T.labSumL (T.relabelL Fin.val ts) = labFL K ts
    | [] => rfl
    | t :: ts => by rw [T.relabelL, T.labSumL, labFL, labSum_relabel t, labSumL_relabel ts]
end

theorem labF_node (a : Fin (K + 1)) (ts : List (T (Fin (K + 1)))) :
    labF K (.node a ts) = a.val + labFL K ts := by rw [labF]

theorem labFL_cons (t : T (Fin (K + 1))) (ts : List (T (Fin (K + 1)))) :
    labFL K (t :: ts) = labF K t + labFL K ts := by rw [labFL]

theorem labFL_append : ∀ A B : List (T (Fin (K + 1))), labFL K (A ++ B) = labFL K A + labFL K B
  | [], B => by simp [labFL]
  | a :: A, B => by rw [List.cons_append, labFL_cons, labFL_cons, labFL_append A B]; ring

theorem labFL_flatten : ∀ Cs : List (List (T (Fin (K + 1)))),
    labFL K Cs.flatten = (Cs.map (labFL K)).sum
  | [] => by simp [labFL]
  | C :: Cs => by rw [List.flatten_cons, labFL_append, labFL_flatten Cs]; simp

theorem labF_leaf : labF K (leaf1 K) = 0 := by simp [leaf1, labF, labFL]

theorem labF_W1 (c : T (Fin (K + 1))) : labF K (W1 K c) = labF K c := by
  simp [W1, labF_node, labFL_cons, labF_leaf, labFL]

theorem labF_sumC : ∀ ws : List (T (Fin (K + 1))), labF K (sumC K ws) = labFL K ws
  | [] => by rw [sumC, labF_leaf]; rfl
  | w :: ws => by
    rw [sumC, labF_node, labFL_cons, labFL_cons, labF_sumC ws]
    simp [labFL]

theorem labFL_map_W1 : ∀ L : List (T (Fin (K + 1))), labFL K (L.map (W1 K)) = labFL K L
  | [] => rfl
  | c :: L => by rw [List.map_cons, labFL_cons, labFL_cons, labF_W1, labFL_map_W1 L]

theorem labF_SW (L : List (T (Fin (K + 1)))) : labF K (SW K L) = labFL K L := by
  rw [SW, labF_sumC, labFL_map_W1]

theorem labFL_pn1 : ∀ (acc : List (T (Fin (K + 1)))) (Cs : List (List (T (Fin (K + 1))))),
    labFL K (pn1 K acc Cs) ≤ Cs.length * (labFL K acc + labFL K Cs.flatten)
  | _, [] => by simp [pn1, labFL]
  | acc, C :: rest => by
    have ih := labFL_pn1 (acc ++ C) rest
    rw [labFL_append] at ih
    rw [pn1, labFL_cons, labF_SW, labFL_append, List.flatten_cons, labFL_append, List.length_cons]
    nlinarith

theorem labFL_pad (ℓ : ℕ) : labFL K (pad1 K ℓ) = 0 := by
  unfold pad1; split_ifs <;> simp [labFL, labF_leaf]

/-- **Weight of the code.** Vertices and labels together stay within the size budget. -/
theorem wsz_labFL_cl1_le : ∀ t : VT, wsz K (cl1 K t) + labFL K (cl1 K t) ≤ 7 * ts t := by
  intro t
  induction t using VT.ind with
  | hz => rw [cl1_zero]; simp [wsz, T.sizeL, labFL]
  | ha p r ihp ihr => rw [cl1_add, wsz_append, labFL_append, ts_add]; omega
  | hp ℓ args γ iha ihγ =>
    have hsum : wsz K (args.map (cl1 K)).flatten + labFL K (args.map (cl1 K)).flatten ≤
        7 * (args.map ts).sum := by
      rw [wsz_flatten, labFL_flatten, List.map_map, List.map_map, ← List.sum_map_add]
      have := sum_map_le (f := fun a => wsz K (cl1 K a) + labFL K (cl1 K a))
        (g := fun a => 7 * ts a) (l := args) (fun a ha => iha a ha)
      calc _ ≤ (args.map fun a => 7 * ts a).sum := this
        _ = 7 * (args.map ts).sum := sum_map_seven args
    rw [cl1_phi, ts_phi]
    split_ifs
    · rw [labFL_cons, labF_SW]
      simp only [wsz, T.sizeL, List.length_singleton, labFL] at ihγ ⊢
      rw [size_SW]
      simp only [wsz] at ihγ ⊢
      nlinarith
    · have hp := sizeL_pn1 K [] (args.map (cl1 K))
      have hpl := labFL_pn1 K [] (args.map (cl1 K))
      have hpad : T.sizeL (pad1 K ℓ) ≤ 2 := by
        unfold pad1; split_ifs <;> simp [T.sizeL, leaf1, T.size]
      have hpadl := labFL_pad K ℓ
      have hfull := size_SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)
      rw [wsz_append] at hfull
      have hlab : (lab1 K ℓ).val ≤ ℓ := by simp [lab1]
      rw [labFL_cons, labF_node, labFL_append, labFL_append, labFL_cons, labF_SW, labFL_append,
        hpadl]
      simp only [labFL] at hpl ⊢
      simp only [wsz, T.sizeL, List.length_singleton, T.size, sizeL_append, List.length_map,
        List.length_nil, T.sizeL, labFL] at hp hpad hfull hsum ihγ hpl ⊢
      nlinarith

theorem weight_E1_le (t : VT) : (T.relabel Fin.val (E1 K t)).weight ≤ 7 * ts t + 1 := by
  rw [T.weight, T.size_relabel, labSum_relabel, E1, size_SW, labF_SW]
  have := wsz_labFL_cl1_le K t
  omega

theorem sum_map_cmul' {α : Type} (c : ℕ) (f : α → ℕ) (l : List α) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem one_le_sum_ts {args : List VT} (h : args.all VT.isZ = false) :
    1 ≤ (args.map ts).sum := by
  obtain ⟨a, ha, hz⟩ : ∃ a ∈ args, a.isZ = false := by simpa using h
  have h2 := two_le_ts a hz
  have : ts a ≤ (args.map ts).sum := by
    induction args with
    | nil => simp at ha
    | cons b l ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 ha with rfl | h'
      · omega
      · by_cases hl : l.all VT.isZ = false
        · have := ih hl h'; omega
        · have : a.isZ = true := by simp at hl; exact hl a h'
          simp [this] at hz
  omega

/-- **Five weight units per two norm units.** Labels cost nothing extra in the worst case:
the term `1` has no labels, and a level-`ℓ` label `ℓ` is paid by the factor `k+2 ≥ 2` that
the norm puts on `ℓ`. -/
theorem wsz_labFL_cl1_le_five_halves :
    ∀ t : VT, 2 * (wsz K (cl1 K t) + labFL K (cl1 K t)) ≤ 5 * ts t := by
  intro t
  induction t using VT.ind with
  | hz => rw [cl1_zero]; simp [wsz, T.sizeL, labFL]
  | ha p r ihp ihr => rw [cl1_add, wsz_append, labFL_append, ts_add]; omega
  | hp ℓ args γ iha ihγ =>
    have hsum : 2 * (wsz K (args.map (cl1 K)).flatten + labFL K (args.map (cl1 K)).flatten) ≤
        5 * (args.map ts).sum := by
      rw [wsz_flatten, labFL_flatten, List.map_map, List.map_map, ← List.sum_map_add]
      have := sum_map_le (f := fun a => 2 * (wsz K (cl1 K a) + labFL K (cl1 K a)))
        (g := fun a => 5 * ts a) (l := args) (fun a ha => iha a ha)
      rw [sum_map_cmul', sum_map_cmul'] at this
      simpa [Function.comp_def] using this
    rw [cl1_phi, ts_phi]
    split_ifs with hcase
    · rw [labFL_cons, labF_SW]
      simp only [wsz, T.sizeL, List.length_singleton, labFL] at ihγ ⊢
      rw [size_SW]
      simp only [wsz] at ihγ ⊢
      nlinarith
    · have hp := sizeL_pn1 K [] (args.map (cl1 K))
      have hpl := labFL_pn1 K [] (args.map (cl1 K))
      have hfull := size_SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)
      rw [wsz_append] at hfull
      have hw0 : wsz K ([] : List (T (Fin (K + 1)))) = 0 := by simp [wsz, T.sizeL]
      have hl0 : labFL K ([] : List (T (Fin (K + 1)))) = 0 := by simp [labFL]
      rw [hw0] at hp
      rw [hl0] at hpl
      simp only [List.length_map] at hp hpl
      have hroot : wsz K [T.node (lab1 K ℓ) (pad1 K ℓ ++ pn1 K [] (args.map (cl1 K)) ++
          [SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)])] =
          1 + T.sizeL (pad1 K ℓ) + T.sizeL (pn1 K [] (args.map (cl1 K))) +
            (1 + wsz K (args.map (cl1 K)).flatten + wsz K (cl1 K γ)) + 4 := by
        have e : ∀ x : T (Fin (K + 1)), wsz K [x] = x.size + 4 := fun x => by
          simp [wsz, T.sizeL]
        rw [e, T.size, sizeL_append, sizeL_append, T.sizeL, T.sizeL, hfull]
        ring
      have hlroot : labFL K [T.node (lab1 K ℓ) (pad1 K ℓ ++ pn1 K [] (args.map (cl1 K)) ++
          [SW K ((args.map (cl1 K)).flatten ++ cl1 K γ)])] =
          (lab1 K ℓ).val + labFL K (pn1 K [] (args.map (cl1 K))) +
            (labFL K (args.map (cl1 K)).flatten + labFL K (cl1 K γ)) := by
        rw [labFL_cons, labF_node, labFL_append, labFL_append, labFL_cons, labF_SW,
          labFL_append, labFL_pad]
        simp [labFL]; ring
      rw [hroot, hlroot]
      have hlab : (lab1 K ℓ).val ≤ ℓ := by simp [lab1]
      set k := args.length
      set A := wsz K (args.map (cl1 K)).flatten
      set LA := labFL K (args.map (cl1 K)).flatten
      set G := wsz K (cl1 K γ)
      set S0 := (args.map ts).sum
      set P := T.sizeL (pn1 K [] (args.map (cl1 K)))
      have hkA : k * (2 * (A + LA)) ≤ k * (5 * S0) := Nat.mul_le_mul_left k hsum
      by_cases hℓ : ℓ = 0
      · subst hℓ
        have hpad : T.sizeL (pad1 K 0) = 2 := by simp [pad1, T.sizeL, leaf1, T.size]
        have hnz : args.all VT.isZ = false := by simpa using hcase
        have h1 := one_le_sum_ts hnz
        have hk : 1 ≤ k := by
          rcases args with _ | ⟨a, args⟩
          · simp at hnz
          · simp [k]
        rw [hpad]
        nlinarith
      · have hpad : T.sizeL (pad1 K ℓ) = 0 := by simp [pad1, hℓ, T.sizeL]
        rw [hpad]
        have : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.2 hℓ
        nlinarith

theorem weight_E1_le_five_halves (t : VT) :
    2 * (T.relabel Fin.val (E1 K t)).weight ≤ 5 * ts t + 2 := by
  rw [T.weight, T.size_relabel, labSum_relabel, E1, size_SW, labF_SW]
  have := wsz_labFL_cl1_le_five_halves K t
  omega

/-! ## The lower bound -/

namespace C

/-- The coding into trees with labels in `ℕ` below level `K+1`. -/
def natCoding (K : ℕ) :
    OrdinalCoding (X := T ℕ) (T.EmbR (fun a b : ℕ => a ≤ b)) T.weight (levelBase (K+1) 0)
      (fun n => 7*n+1) where
  encode t := T.relabel Fin.val (E1 K t)
  size_le t _ _ := weight_E1_le K t
  reflect := by
    intro a b ha hb hα hβ he
    exact (FiniteLabel.chainCoding K).reflect ha hb hα hβ
      (T.embR_of_relabel Fin.val (fun _ _ h => h) he _ _ rfl rfl)

/-- **Lower bound with labels in `ℕ`.** There is a bad sequence of trees with natural-number
labels, the `i`-th of weight at most `i + 1 + N`, as long as the controlled descent below the
supremum of all finite levels from input `⌊N/7⌋`. -/
theorem nat_lower (N : ℕ) :
    ∃ xs : List (T ℕ), BadNat N xs ∧ xs.length = OrdinaryDiagonal.limitLength (N/7) := by
  obtain ⟨xs, hxs, hlen⟩ := (natCoding (N/7/2)).realize (limit := OneLabel.vertexLimit N)
    (fun j => N/7+j/7) (by
      intro i n hn
      have := Nat.mul_div_le i 7
      have := Nat.mul_div_le N 7
      unfold OneLabel.vertexLimit
      omega)
  refine ⟨xs, ⟨fun i hi => hxs.bounded i hi, fun i j hj hij => hxs.bad i j hij hj⟩, ?_⟩
  rw [hlen, Gf_slope_eq_Gc, OrdinaryDiagonal.limitLength_eq_at_level (x := N/7) (k := N/7/2+1) (by omega)]

/-- The same coding at the sharper cost `⌊5n/2⌋ + 1`. -/
def natCodingFiveHalves (K : ℕ) :
    OrdinalCoding (X := T ℕ) (T.EmbR (fun a b : ℕ => a ≤ b)) T.weight (levelBase (K+1) 0)
      (fun n => 5*n/2+1) where
  encode t := T.relabel Fin.val (E1 K t)
  size_le t _ _ := by have := weight_E1_le_five_halves K t; omega
  reflect := (natCoding K).reflect

/-- **Lower bound at slope two-fifths.** -/
theorem nat_lower_two_fifths (N : ℕ) :
    ∃ xs : List (T ℕ), BadNat N xs ∧
      xs.length = OrdinaryDiagonal.limitLength (2*N/5) := by
  obtain ⟨xs, hxs, hlen⟩ := (natCodingFiveHalves (2*N/5/2)).realize
    (limit := OneLabel.vertexLimit N) (fun j => 2*N/5+j/7) (by
      intro i n hn
      unfold OneLabel.vertexLimit
      omega)
  refine ⟨xs, ⟨fun i hi => hxs.bounded i hi, fun i j hj hij => hxs.bad i j hij hj⟩, ?_⟩
  rw [hlen, Gf_slope_eq_Gc, OrdinaryDiagonal.limitLength_eq_at_level (x := 2*N/5)
    (k := 2*N/5/2+1) (by omega)]

end C

end

end TreeLean
