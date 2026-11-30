import TreeLean.Proof.DescAlg

/-! # The controlled length at the limit of the finite Veblen levels

A term reaching level `k` costs at least `2(k+1)` units of norm. Thus the
first element available under budget `x` lies below level `⌊x/2⌋`. All
later elements lie below the first, even as their budgets increase.
-/

namespace TreeLean.OrdinaryDiagonal
open Ordinal

/-- The initial term of the level-`n` Veblen function. -/
def levelIndex (n : ℕ) := VT.phi n [] VT.zero

theorem levelIndex_repr (n : ℕ) : (levelIndex n).repr = levelBase n 0 := by
  simp [levelIndex, repr_phi, repr_zero, Phi]

theorem levelIndex_norm (n : ℕ) : ts (levelIndex n) = 2*(n+1) := by
  simp [levelIndex, ts_phi, ts, Nat.add_comm]

theorem levelIndex_nf (n : ℕ) : NF (levelIndex n) := by
  apply (NF_phi_iff ..).mpr
  exact ⟨by simp, NF_zero, by rw [repr_zero]; exact (levelIndex_repr n) ▸ (nf_levelBase n).2,
    by simp⟩

/-- The supremum of the initial ordinals of the finite Veblen levels. -/
noncomputable def limitOrdinal : Ordinal.{0} := ⨆ k : ℕ, levelBase k 0

theorem level_le_limit (k : ℕ) : levelBase k 0 ≤ limitOrdinal :=
  Ordinal.le_iSup (fun j : ℕ => levelBase j 0) k

/-- Length of the longest descent below the supremum, counting the terms;
the term at position `j` has norm at most `x + j/7`. -/
noncomputable def limitLength (x : ℕ) : ℕ := Gc 7 x 0 limitOrdinal

private theorem levels_of_small (k : ℕ) (t : VT) (h : ts t < 2*(k+2)) :
    levOK k t = true := by
  induction t using VT.ind with
  | hz => exact levOK_zero _
  | ha p r hp hr =>
    rw [ts_add] at h
    exact (levOK_add_iff ..).2 ⟨hp (by omega), hr (by omega)⟩
  | hp l args γ ha hg =>
    rw [ts_phi] at h
    have hc : 2 * (1 + l + (args.map ts).sum + ts γ) < 2*(k+2) :=
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ args.length + 2)).trans_lt h
    refine (levOK_phi_iff ..).2 ⟨by omega, fun a hmem => ?_, hg (by omega)⟩
    have := le_sum_of_mem (List.mem_map_of_mem (f := ts) hmem)
    exact ha a hmem (by omega)

/-- Any normal form of norm strictly below `2(k+1)` is below `levelBase k 0`. -/
theorem repr_lt_level_of_small (k : ℕ) {t : VT} (hn : NF t) (hsize : ts t < 2*(k+1)) :
    t.repr < levelBase k 0 := by
  cases k with
  | zero =>
    by_cases hz : t.isZ = true
    · rw [NF_isZ hn hz, repr_zero]
      exact (nf_levelBase 0).2
    · have h := two_le_ts t (Bool.eq_false_iff.2 hz)
      omega
  | succ k => exact repr_lt_of_levOK k t hn (levels_of_small k t hsize)

/-- The cutoff does not discard any eligible first term. Its successors have
the same rank and index in both greedy recursions. -/
theorem limitLength_eq_level (x : ℕ) :
    limitLength x = Gc 7 x 0 (levelBase (x/2) 0) := by
  let β := levelBase (x/2) 0
  have hp : 0 < β := (nf_levelBase _).2
  have hle : β ≤ limitOrdinal := level_le_limit _
  obtain ⟨hn, hs, _, hmax⟩ := predTm_spec (hp.trans_le hle) x
  obtain ⟨hn', hs', hb', hmax'⟩ := predTm_spec hp x
  have he : (predTm x limitOrdinal).repr = (predTm x β).repr := le_antisymm
    (hmax' _ hn hs (repr_lt_level_of_small _ hn (by omega))) (hmax _ hn' hs' (hb'.trans_le hle))
  change Gc 7 x 0 limitOrdinal = Gc 7 x 0 β
  rw [Gc_pos (hp.trans_le hle).ne', Gc_pos hp.ne']
  simp [he]

/-- Higher levels give the very same value whenever the first budget fits. -/
theorem limitLength_eq_at_level {x k : ℕ} (h : x/2 ≤ k) :
    limitLength x = Gc 7 x 0 (levelBase k 0) := by
  apply le_antisymm
  · rw [limitLength_eq_level]
    exact Gc_mono_right _ _ _ (levelBase_zero_le h)
  · exact Gc_mono_right _ _ _ (level_le_limit _)

theorem limitLength_mono : Monotone limitLength :=
  fun _ _ h => Gc_mono_x 7 0 h _

end TreeLean.OrdinaryDiagonal
