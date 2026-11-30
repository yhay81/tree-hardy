import TreeLean.C.MarkedHardyUpper
import TreeLean.Proof.PublishedHardyFourColours

/-! The finite level left after the first TREE move has a short written name.
An added ω² pays for all subsequent checkpoint translations. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

private theorem input_after_payment {k m : ℕ} (hm : 3*(k+2)+16 ≤ m) :
    32*(12*(k+4)+518000)+100 ≤ 2^m*m := by
  have hp : 2^20 ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    32*(12*(k+4)+518000)+100 ≤ 1048576*(3*(k+2)+16) := by
      nlinarith only [Nat.zero_le k]
    _ ≤ 1048576*m := Nat.mul_le_mul_left _ hm
    _ ≤ _ := Nat.mul_le_mul_right m hp

private theorem checkpoint_upper (k : ℕ) :
    treeNumber (k+2) < hardy buchholzSteps limitOrdinal (3*(k+2)+16) := by
  let θ := levelIndex (k+1)
  let b := imageOf θ
  have eps : ω^b = b := image_phi_epsilon (k+1) [] .zero
  have below : b < limitOrdinal := image_below θ
  have omega_lt : ω < b := by simpa only [opow_one] using eps_opow_lt eps (eps_one_lt eps)
  have small : ω^(2 : Ordinal.{0}) < b :=
    eps_opow_lt eps ((natCast_lt_omega0 2).trans omega_lt)
  let w := Term.add (translate θ) (.theta (numeral 2))
  have local_w : localTerm w := by
    refine ⟨local_translate θ, local_numeral 2, ?_⟩
    rw [denote_numeral]
    exact ((natCast_lt_omega0 2).trans omega_lt).le.trans
      (below.le.trans (top_lt_big.le.trans (by
        have := argument_ge_big 0 []
        exact (show big ≤ weight by simpa [argument, pack] using this).trans (le_mul_left weight omega0_pos))))
  have value : denote w = b+ω^(2 : Ordinal.{0}) := by
    simp only [w, denote, denote_numeral, collapse_nat, imageOf, b]
    norm_num
  have cheap : PublishedHardy.cost w ≤ 3*(k+2)+16 := by
    simp [w, θ, levelIndex, translate, poly, PublishedHardy.cost]
    omega
  obtain ⟨m, hm, reach⟩ := hits_term buchholzSteps buchholz_local_regular local_w le_rfl
    (value ▸ (eps_principal top_epsilon below (small.trans below)).le) cheap
  rw [value] at reach
  have payment := C.OneLabel.Marked.hits_block (e := b) (v := 1)
    (by rwa [eps]) ((eps_one_lt top_epsilon)) (by rwa [eps,mul_one])
    (by simpa only [eps] using small.le) m
  rw [eps,mul_one] at payment
  rw [show hardy buchholzSteps (ω^(2 : Ordinal.{0})) m = 2^m*m by
    have h := congrFun (C.OneLabel.Marked.finite_power_eval 2) m
    simpa using h.trans (fgh_two m)] at payment
  have out := (reach.trans payment).same_output
  rw [out]
  let A := 12*(k+4)+518000
  obtain ⟨l, hl, cap, count⟩ := Gc_witness 7 A 0 θ.repr
  have fuel : 32*A+100+32*0 ≤ 2^m*m := input_after_payment hm
  obtain ⟨z, route⟩ := buchholz_visits hl b below.le
    (fun t ht => by
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ht
      exact image_gap (hl.1 j hj).1 (levelIndex_nf _) (cap _ (List.getElem_mem _)) 32) _ fuel
  obtain ⟨M, maxM, _, bound⟩ := C.FiniteLabel.weak_tree_sandwich k 1
  have eqM : C.FiniteLabel.maxLength (k+1) 1 = M := maxM.csSup_eq
  change M ≤ Gc 7 _ 0 (levelBase (k+1) 0) at bound
  have bound' : M ≤ l.length := by
    rw [count]
    rw [show θ.repr = levelBase (k+1) 0 from levelIndex_repr _]
    have idA (v : ℕ) : 2*(v+4)*1+(10*(v+4)+518000) = 12*(v+4)+518000 := by omega
    rwa [idA] at bound
  rw [treeNumber_succ (k+1), eqM]
  have := route.output_bound
  omega

/-- A single concrete Hardy input, linear with coefficient three, strictly
dominates ordinary TREE from two colours on. -/
theorem ordinary_TREE_lt_buchholz {n : ℕ} (hn : 2 ≤ n) :
    treeNumber n < hardy buchholzSteps limitOrdinal (3*n+16) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  exact checkpoint_upper k

/-- At one and the same colour count, two inputs to the published endpoint
Hardy function strictly enclose ordinary TREE. -/
theorem ordinary_TREE_buchholz_window :
    ∀ᶠ n in Filter.atTop, hardy buchholzSteps limitOrdinal (n-4) < treeNumber n ∧
      treeNumber n < hardy buchholzSteps limitOrdinal (3*n+16) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 buchholz_lt_TREE_four
  filter_upwards [Filter.eventually_ge_atTop (N+4)] with n hn
  exact ⟨by simpa only [Nat.sub_add_cancel (by omega : 4 ≤ n)] using hN (n-4) (by omega),
    ordinary_TREE_lt_buchholz (by omega)⟩

end
end TreeLean.FDW
