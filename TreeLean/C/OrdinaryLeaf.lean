import TreeLean.Check.Small
import TreeLean.Proof.Code1Tree
import TreeLean.Proof.NSum
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The first leaf of an ordinary TREE sequence

Deleting the first tree and its label changes the vertex bound at the new
zeroth position from one to two. Every sequence at offset one over the
remaining labels lifts back by adding a fresh leaf. Thus the correspondence
applies to all attainable positive lengths, including their maximum.
-/

namespace TreeLean.C

private theorem list_preimage {X Y : Type} (f : X → Y) (ys : List Y)
    (h : ∀ y ∈ ys, ∃ x, f x = y) : ∃ xs : List X, xs.map f = ys := by
  induction ys with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨x, rfl⟩ := h y (by simp)
    obtain ⟨xs, rfl⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨x :: xs, rfl⟩

private theorem lift_without_leaf {k : ℕ} (a : Fin (k+1)) :
    ∀ t : T (Fin (k+1)), ¬ T.Emb (.leaf a) t →
      ∃ s : T (Fin k), T.map a.succAbove s = t
  | .node b cs, h => by
    obtain ⟨b', he⟩ := (Fin.eq_self_or_eq_succAbove a b).resolve_left (T.ne_root h)
    obtain ⟨ds, hd⟩ := list_preimage (T.map a.succAbove) cs fun c hc =>
      lift_without_leaf a c (T.ne_child h hc)
    exact ⟨.node b' ds, by rw [T.map_node, hd, ← he]⟩
termination_by t _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hc; simp_wf; omega

private theorem badR_lift_iff {k : ℕ} (a : Fin (k+1)) (xs : List (T (Fin k))) :
    BadR T.Emb (xs.map (T.map a.succAbove)) ↔ BadR T.Emb xs := by
  constructor
  · intro h i j hij hj he
    exact h i j hij (by simpa using hj) (by simpa only [List.getElem_map] using emb_map a.succAbove he)
  · intro h i j hij hj
    have hj' : j < xs.length := by simpa using hj
    have hb := h i j hij hj'
    rw [List.getElem_map, List.getElem_map]
    let b : Fin k := match xs[i] with | .node b _ => b
    exact not_emb_map a.succAbove (a.insertNth b id) (by simp) hb

/-- Prepending a fresh singleton preserves the entire offset-one tail and its order. -/
theorem bad_leaf_lift_iff {k : ℕ} (a : Fin (k+1)) (xs : List (T (Fin k))) :
    Bad (T.leaf a :: xs.map (T.map a.succAbove)) ↔ BadWL 1 xs := by
  have fresh (t : T (Fin k)) : ¬ T.Emb (T.leaf a) (T.map a.succAbove t) := by
    intro h
    have hc := cnt_mono a h
    rw [cnt_map_avoid a.succAbove a (Fin.succAbove_ne a)] at hc
    simp [cnt, cntL] at hc
  constructor
  · intro h
    have hb : BadR T.Emb (T.leaf a :: xs.map (T.map a.succAbove)) :=
      fun i j hij hj => h.no_emb i j hj hij
    have ht := (badR_lift_iff a xs).1 (badR_cons.mp hb).2
    refine ⟨fun i hi => ?_, fun i j hj hij => ht i j hij hj⟩
    have hsize := h.size_le (i+1) (by simpa using hi)
    simpa only [List.getElem_cons_succ, List.getElem_map, size_map] using hsize
  · intro h
    have ht := (badR_lift_iff a xs).2 fun i j hij hj => h.no_emb i j hj hij
    have hb : BadR T.Emb (T.leaf a :: xs.map (T.map a.succAbove)) := by
      refine badR_cons.mpr ⟨?_, ht⟩
      intro t hm
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
      exact fresh s
    refine ⟨?_, fun i j hj hij => hb i j hij hj⟩
    rintro (_ | i) hi
    · rfl
    · have hi' : i < xs.length := by simpa using hi
      simpa only [List.getElem_cons_succ, List.getElem_map, size_map] using h.size_le i hi'

private theorem decompose_first_leaf {k : ℕ} {z : T (Fin (k+1))} {xs : List (T (Fin (k+1)))}
    (h : Bad (z :: xs)) :
    ∃ (a : Fin (k+1)) (ys : List (T (Fin k))), z = T.leaf a ∧ xs = ys.map (T.map a.succAbove) := by
  obtain ⟨a, cs⟩ := z
  obtain rfl := T.eq_nil_of_size_le_one (show (T.node a cs).size ≤ 1 from h.size_le 0 (by simp))
  have hb : BadR T.Emb (T.leaf a :: xs) := fun i j hij hj => h.no_emb i j hj hij
  obtain ⟨ys, heq⟩ := list_preimage (T.map a.succAbove) xs fun t ht =>
    lift_without_leaf a t ((badR_cons.mp hb).1 t ht)
  exact ⟨a, ys, rfl, heq.symm⟩

/-- An ordinary length of `m+1` is attainable iff the remaining `k` labels
attain length `m` with vertex offset one. This includes `k=0`. -/
theorem treege_succ_iff (k m : ℕ) :
    TREEge (k+1) (m+1) ↔ ∃ xs : List (T (Fin k)), BadWL 1 xs ∧ xs.length = m := by
  constructor
  · rintro ⟨(_ | ⟨z, xs⟩), h, hl⟩
    · simp at hl
    · obtain ⟨a, ys, he, heq⟩ := decompose_first_leaf h
      rw [he, heq] at h
      rw [heq] at hl
      exact ⟨ys, (bad_leaf_lift_iff a ys).1 h, by simpa using hl⟩
  · rintro ⟨xs, h, hl⟩
    exact ⟨_, (bad_leaf_lift_iff (0 : Fin (k+1)) xs).2 h, by simp [hl]⟩

/-- Exact maximum identity for ordinary TREE over a positive label count. -/
theorem isTREE_succ_iff (k m : ℕ) :
    IsTREE (k+1) (m+1) ↔
      IsGreatest {n | ∃ xs : List (T (Fin k)), BadWL 1 xs ∧ xs.length = n} m := by
  constructor
  · rintro ⟨attained, bound⟩
    refine ⟨(treege_succ_iff k m).1 attained, ?_⟩
    intro n hn
    obtain ⟨xs, hx, hl⟩ := (treege_succ_iff k n).2 hn
    have := bound xs hx
    omega
  · rintro ⟨attained, bound⟩
    refine ⟨(treege_succ_iff k m).2 attained, ?_⟩
    intro xs hx
    cases hl : xs.length with
    | zero => omega
    | succ n =>
      have hn := (treege_succ_iff k n).1 ⟨xs, hx, hl⟩
      exact Nat.succ_le_succ (bound hn)

/-- Vertex count with one extra unit for each tree of size greater than one. -/
def paddedSize {L : Type} (t : T L) : ℕ := if t.size ≤ 1 then t.size else t.size+1

/-- Attainable lengths with the same embedding and positional bound, using paddedSize. -/
def paddedTREEge (k m : ℕ) : Prop :=
  ∃ xs : List (T (Fin k)), xs.length = m ∧ BadR T.Emb xs ∧
    ∀ i (hi : i < xs.length), paddedSize xs[i] ≤ i+1

private theorem paddedSize_tail {L : Type} (t : T L) (i : ℕ) :
    paddedSize t ≤ (i+1)+1 ↔ t.size ≤ i+1 := by
  unfold paddedSize
  split <;> omega

/-- A unit change of norm keeps the first singleton and exactly restores
the ordinary positional budget for the tail on the remaining colours. -/
theorem paddedTREEge_succ_iff (k m : ℕ) :
    paddedTREEge (k+1) (m+1) ↔ TREEge k m := by
  constructor
  · rintro ⟨(_ | ⟨z, xs⟩), hl, hb, hsize⟩
    · simp at hl
    · have h : Bad (z :: xs) := by
        refine ⟨fun i hi => ?_, fun i j hj hij => hb i j hij hj⟩
        have := hsize i hi
        unfold paddedSize at this
        split at this <;> omega
      obtain ⟨a, ys, rfl, rfl⟩ := decompose_first_leaf h
      have ht := (bad_leaf_lift_iff a ys).1 h
      refine ⟨ys, ⟨fun i hi => ?_, ht.no_emb⟩, by simpa using hl⟩
      have hs := (paddedSize_tail _ i).1 (hsize (i+1) (by simpa using hi))
      simpa only [List.getElem_cons_succ, List.getElem_map, size_map] using hs
  · rintro ⟨ys, hy, hl⟩
    let a : Fin (k+1) := 0
    have h := (bad_leaf_lift_iff a ys).2
      ⟨fun i hi => (hy.size_le i hi).trans (by omega), hy.no_emb⟩
    refine ⟨_, by simp [hl], fun i j hij hj => h.no_emb i j hj hij, ?_⟩
    rintro (_ | i) hi
    · change paddedSize (T.leaf a) ≤ 1
      rfl
    · apply (paddedSize_tail _ i).2
      simpa only [List.getElem_cons_succ, List.getElem_map, size_map] using
        hy.size_le i (by simpa using hi)

end TreeLean.C
