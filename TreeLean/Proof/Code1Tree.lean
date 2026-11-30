import TreeLean.Proof.Code1

/-!
# M7-B: the weak `tree` function (one label) below the small Veblen ordinal

With `K = 0` the coding of `Proof/Code1.lean` uses a single label. Relabelling `Fin 1 → Unit`
turns its bad sequences into bad sequences for `tree` (`Spec/Defs.lean`, `BadW`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

theorem T.map_node {L L' : Type} (g : L → L') (a : L) (ts : List (T L)) :
    T.map g (T.node a ts) = T.node (g a) (ts.map (T.map g)) := by
  rw [T.map, T.mapL_eq]

/-- Relabelling preserves embeddings. -/
theorem emb_map {L L' : Type} (g : L → L') {s t : T L} (e : T.Emb s t) :
    T.Emb (T.map g s) (T.map g t) := by
  induction e with
  | @sub s b ts t hm _ ih =>
    rw [T.map_node]
    exact T.Emb.sub (List.mem_map_of_mem hm) ih
  | root a ss ts f hf _ ih =>
    rw [T.map_node, T.map_node]
    refine T.Emb.root (g a) _ _ (fun i => Fin.cast (by simp) (f (Fin.cast (by simp) i)))
      (fun i j hij => ?_) (fun i => ?_)
    · have h1 : f (Fin.cast (by simp) i) = f (Fin.cast (by simp) j) := Fin.cast_injective _ hij
      exact Fin.cast_injective _ (hf h1)
    · simpa using ih (Fin.cast (by simp) i)

theorem map_map_eq {L L' : Type} (g : L → L') (h : L' → L) (hgh : ∀ x, h (g x) = x) :
    ∀ t : T L, T.map h (T.map g t) = t
  | .node a ts => by
    rw [T.map_node, T.map_node, hgh, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id ts]
    exact List.map_congr_left (fun t _ => map_map_eq g h hgh t)

theorem not_emb_map {L L' : Type} (g : L → L') (h : L' → L) (hgh : ∀ x, h (g x) = x)
    {s t : T L} (hn : ¬ T.Emb s t) : ¬ T.Emb (T.map g s) (T.map g t) := fun e => by
  have := emb_map h e
  rw [map_map_eq g h hgh, map_map_eq g h hgh] at this
  exact hn this

/-- **One label below the small Veblen ordinal.** Every controlled descent of slope `1/7`
below `f_1(0) = ϑ(Ω^ω)` (the small Veblen ordinal) gives a bad sequence for the weak `tree`
function at `7x` of the same length. -/
theorem tree_ge_ctrlDescC (x : ℕ) (l : List VT) (hl : CtrlDescC 7 x l)
    (hK : ∀ u ∈ l, u.repr < levelBase 1 0) :
    ∃ seq : List (T Unit), BadW (7 * x) seq ∧ seq.length = l.length := by
  obtain ⟨seq, hbad, hlen⟩ := TREEk_ge_ctrlDescC 0 x l hl hK
  refine ⟨seq.map (T.map fun _ => ()), ⟨fun i hi => ?_, fun i j hj hij => ?_⟩, by simpa⟩
  · rw [List.getElem_map, size_map]
    exact hbad.size_le i (by simpa using hi)
  · rw [List.getElem_map, List.getElem_map]
    exact not_emb_map _ (fun _ => (0 : Fin 1)) (fun x => (Fin.fin_one_eq_zero x).symm)
      (hbad.no_emb i j (by simpa using hj) hij)

end

end TreeLean
