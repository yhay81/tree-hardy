import TreeLean.C.IteratedResidual
import TreeLean.Check.Small

/-!
# A length bound and an attained maximum for ordinary TREE

The first tree in a nonempty bad sequence has one vertex. Every later tree
omits that vertex's label, so its ordinary encoding already belongs to a tree
order with one fewer label. The controlled residual descent starts there.
-/

namespace TreeLean.C
open OneLabel

private theorem mem_enc_without_leaf {k : ℕ} (a : Fin (k+1)) :
    ∀ t : T (Fin (k+1)), ¬ T.Emb (.leaf a) t →
      MemT ((Finset.range (k+1)).erase a.val) (memL []) (enc t)
  | .node b cs, h => by
    rw [enc_node]
    refine MemT.var (Finset.mem_erase.mpr ⟨fun e => T.ne_root h (Fin.ext e),
      Finset.mem_range.mpr b.isLt⟩) ?_
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact mem_enc_without_leaf a t (T.ne_child h ht)
termination_by t _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem ht; simp_wf; omega

/-- After a first leaf the receiving name has `k+1` constructors, and
encoding each surviving tree costs exactly two vertices per input vertex. -/
theorem leaf_residual_state {k : ℕ} (a : Fin (k+1)) :
    ∃ S : ResidualState T.Emb T.size [T.leaf a] ⟨k+1, 2⟩,
      o S.name = levelBase k 1 := by
  let labels := (Finset.range (k+1)).erase a.val
  have hc : labels.card = k := by
    simp [labels, Finset.card_erase_of_mem (Finset.mem_range.mpr a.isLt)]
  refine ⟨{ name := .tree labels [], embed := enc, weight := ?_, image := ?_,
            member := ?_, reflect := ?_ }, ?_⟩
  · simp [nameSize, namesSize, hc]
  · intro t; exact (size_enc t).le
  · intro x hx; exact mem_enc_without_leaf a x (hx (.leaf a) (by simp))
  · intro x y _ _ h; exact emb_of_leT_enc h x y rfl rfl
  · rw [o_tree, hc]
    simp [oT, oL, naddL, Phi]

/-- Numerical normal-form budget at tail position `j` after the first leaf of
a `(k+1)`-label sequence. Its original vertex limit there is `j+2`. -/
def finiteTreeControl (k j : ℕ) : ℕ :=
  formBudget (budgets ⟨k+1, 2⟩ (fun i => i+2) (j+1)).constructors

/-- Every ordinary bad sequence over `k+1` labels has length at most one
plus the controlled ordinal descent starting at `levelBase k 1`. -/
theorem finite_tree_length_le {k : ℕ} {xs : List (T (Fin (k+1)))} (h : Bad xs) :
    xs.length ≤ 1 + Gf (finiteTreeControl k) 0 (levelBase k 1) := by
  cases xs with
  | nil => simp
  | cons z xs =>
    obtain ⟨a, cs⟩ := z
    have hz := h.size_le 0 (by simp)
    change (T.node a cs).size ≤ 1 at hz
    obtain rfl := T.eq_nil_of_size_le_one hz
    obtain ⟨S, hS⟩ := leaf_residual_state a
    have hb : BadR T.Emb (T.leaf a :: xs) := fun i j hij hj => h.no_emb i j hj hij
    obtain ⟨ha, ht⟩ := badR_cons.mp hb
    obtain ⟨l, hl, hctrl, hbelow⟩ := controlled_tail ⟨k+1, 2⟩ (fun i => i+2) xs 0 S ht
      (fun x hx => by simpa [Avoids] using ha x hx) (fun j hj => by
        have hsize := h.size_le (j+1) (by simpa using hj)
        change xs[j].size ≤ j+1+1 at hsize
        simpa using hsize)
    have hlen := ctrlF_le_Gf l (finiteTreeControl k) 0 (levelBase k 1) hctrl
      (fun b hm => hS ▸ hbelow b hm)
    simp only [List.length_cons]
    omega

/-- The longest ordinary bad sequence exists and its length is unique, for
every finite number of labels (including zero). -/
theorem existsUnique_isTREE (k : ℕ) : ∃! m, IsTREE k m := by
  classical
  have bounded : ∃ b, ∀ xs : List (T (Fin k)), Bad xs → xs.length ≤ b := by
    cases k with
    | zero =>
      refine ⟨0, ?_⟩
      rintro (_ | ⟨⟨a, _⟩, _⟩) _
      · rfl
      · exact a.elim0
    | succ k => exact ⟨_, fun _ h => finite_tree_length_le h⟩
  obtain ⟨b, hb⟩ := bounded
  let attained (m : ℕ) := TREEge k m
  have hzero : attained 0 := ⟨[], ⟨by simp, by simp⟩, rfl⟩
  let m := Nat.findGreatest attained b
  have hm : IsTREE k m := ⟨Nat.findGreatest_spec (Nat.zero_le b) hzero,
    fun xs h => Nat.le_findGreatest (hb xs h) (show attained xs.length from ⟨xs, h, rfl⟩)⟩
  refine ⟨m, hm, ?_⟩
  intro n hn
  obtain ⟨xs, hx, hlen⟩ := hn.1
  obtain ⟨ys, hy, hlen'⟩ := hm.1
  exact le_antisymm (hlen ▸ hm.2 xs hx) (hlen' ▸ hn.2 ys hy)

end TreeLean.C
