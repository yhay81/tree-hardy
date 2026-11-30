import TreeLean.C.OrdinaryHierarchy
import TreeLean.Proof.OrdinaryLimitLower
import TreeLean.Proof.TextbookLower
import TreeLean.Proof.TextbookSucc

/-! # Ordinary TREE and the textbook fast-growing hierarchy

The textbook fundamental sequences `vfs` of `Spec/FinVeblenFS.lean` satisfy the Bachmann
property for the level-free norm `tn` (`vfs_bach`). So every normal form of norm at most `x`
below a limit stays below its `x`-th member, and the hierarchy `fghT` bounds controlled descents
(`textbook_ctrl_bound`) and reaches every affordable value (`textbook_access`).

The target `f_{k+1}(0) + 1` has norm four, so from four labels on the moving level `n`
at input `n` bounds `TREE(n)`. At three labels the target `Θ₂ + 1` and the value `2` are
reached through the Bachmann property for `π + 1` (`vfs_bach_succ`). The resulting
`textbook_sandwich` places the diagonal between `TREE(n)` and `TREE(n+2)` at every input.
`OrdinaryDiagonal.textbook_gap_two_iff` in `C/TextbookGapTwo.lean` places it in the
narrower interval from `TREE(n+1)` to `TREE(n+2)` exactly when `2 ≤ n`.
-/

namespace TreeLean.OrdinaryDiagonal
open C.FiniteLabel Ordinal

/-- The textbook analogue of the finite-label bound: one level below the label count suffices
when the numerical argument is enlarged linearly. -/
theorem treeNumber_le_textbook_finite (k : ℕ) :
    treeNumber (k+2) ≤ fghT (levelIndex (k+1)) (12*(k+4)+518000) := by
  let x := 12*(k+4)+518000
  obtain ⟨m, hm, _, hu⟩ := weak_tree_sandwich k 1
  have heq : maxLength (k+1) 1 = m := hm.csSup_eq
  rw [treeNumber_succ, heq]
  have hc := textbook_Gc_le (levelIndex (k+1)) x (by dsimp [x]; omega)
  rw [levelIndex_repr] at hc
  change m ≤ Gc 7 (2*(k+4)*1+(10*(k+4)+518000)) 0 (levelBase (k+1) 0) at hu
  rw [show 2*(k+4)*1+(10*(k+4)+518000) = x by dsimp [x]; omega] at hu
  change 1 + m ≤ fghT (levelIndex (k+1)) x
  have hx : 1 ≤ x := by dsimp [x]; omega
  exact (Nat.add_le_add hx hu).trans hc

/-- At a value at least two, a textbook level dominates `2^y * y` from input four. -/
theorem textbook_ge_two (t : VT) (ht : 2 ≤ t.repr) (y : ℕ) (hy : 4 ≤ y) :
    2^y * y ≤ fghT t y := by
  let two := VT.add VT.one VT.one
  have hnf : NF two := (NF_add_iff ..).mpr ⟨rfl, NF_one1, NF_one1, by simp [VT.one], le_rfl⟩
  have hrepr : two.repr = 2 := by simp [two, repr_add, repr_one1, one_add_one_eq_two]
  have hsize : tn two = 4 := by simp [two, tn_add, tn_one]
  obtain ⟨u, hu, hle⟩ := textbook_access two hnf y (by omega) (by omega) t (by rwa [hrepr])
  rwa [fghT_of_repr_two (hu.trans hrepr)] at hle

/-- From four labels onward, the textbook hierarchy at level and argument both equal to the
label count bounds ordinary TREE. -/
theorem treeNumber_le_textbook_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    treeNumber n ≤ fghT (levelIndex n) n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  let n := k+2
  let p := levelIndex (k+1)
  let s := VT.add p VT.one
  let A := 12*(k+4)+518000
  have hx : 2 ≤ n := by dsimp [n]; omega
  have hp : NF p := levelIndex_nf _
  have hrepr : p.repr = levelBase (k+1) 0 := levelIndex_repr _
  have hpone : 1 ≤ p.repr := by rw [hrepr]; exact Order.one_le_iff_pos.mpr (nf_levelBase _).2
  have hs : NF s := (NF_add_iff ..).mpr
    ⟨rfl, hp, NF_one1, by simp [VT.one], by
      simpa only [show VT.one.lead = VT.one by simp [VT.one, VT.lead], repr_one1] using hpone⟩
  have hsrepr : s.repr = p.repr + 1 := by rw [repr_add, repr_one1]
  have hstn : tn s = 4 := by simp [s, p, levelIndex, tn_add, tn_phi, tn_one, tn_zero]
  have hslevel : s.repr ≤ (levelIndex n).repr := by
    rw [levelIndex_repr]
    exact (repr_lt_of_levOK (k+1) _ hs (by simp [s, p, levelIndex, levOK, VT.one])).le
  obtain ⟨u, hu, reachable⟩ :=
    textbook_access s hs n hx (by rw [hstn]; dsimp [n]; omega) _ hslevel
  rw [hsrepr] at hu
  obtain ⟨u', hv, hu'⟩ := vfs_of_repr_succ hu
  let f := fghT u'
  rw [fghT_of_some hv] at reachable
  change f^[n] n ≤ _ at reachable
  have hω : ω ≤ levelBase (k+1) 0 :=
    (left_le_opow _ (nf_levelBase (k+1)).2).trans_eq (levelBase_eps k 0)
  have htwo : (2 : Ordinal.{0}) ≤ u'.repr := by
    rw [hu', hrepr]; exact (natCast_lt_omega0 2).le.trans hω
  have h1 := textbook_ge_two u' htwo n hn
  change 2^n*n ≤ f n at h1
  have h16 : 16 ≤ 2^n := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn).trans' (by decide)
  have hx16 := (Nat.mul_le_mul_right n h16).trans h1
  have h2 := textbook_ge_two u' htwo (f n) (by omega)
  change 2^(f n)*(f n) ≤ f (f n) at h2
  have h64 : 2^64 ≤ 2^(f n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbig := (Nat.mul_le_mul_right (f n) h64).trans h2
  let y := f (f n)
  have hy : A ≤ y := by dsimp [A, y]; omega
  have hy2 : 2 ≤ y := (show 2 ≤ A by dsimp [A]; omega).trans hy
  obtain ⟨m, hm, _, hup⟩ := weak_tree_sandwich k 1
  have hmax : maxLength (k+1) 1 = m := hm.csSup_eq
  have hA : m ≤ hardy k A := by
    rw [show 2*(k+4)*1+(10*(k+4)+518000) = A by dsimp [A]; omega] at hup
    exact hup
  have hc2 := textbook_Gc_le u' y hy2
  rw [hu', hrepr] at hc2
  have hl : m ≤ Gc 7 y 0 (levelBase (k+1) 0) := hA.trans (Gc_mono_x 7 0 hy _)
  have hthree : 1+m ≤ f^[3] n :=
    (Nat.add_le_add ((by decide : 1 ≤ 2).trans hy2) hl).trans hc2
  rw [treeNumber_succ, hmax]
  exact hthree.trans ((textbook_iter_mono (textbook_infl u') hx (by omega)).trans reachable)

/-- **Three labels.** At input three, access reaches `Θ₂ + 1` and, below it, the value `2`
through the Bachmann property for `π + 1` (`vfs_bach_succ`). -/
theorem treeNumber_le_textbook_three : treeNumber 3 ≤ fghT (levelIndex 3) 3 := by
  let p := levelIndex 2
  let s := VT.add p VT.one
  let A := 12*(1+4)+518000
  have hp : NF p := levelIndex_nf _
  have hrepr : p.repr = levelBase 2 0 := levelIndex_repr _
  have hpone : 1 ≤ p.repr := by rw [hrepr]; exact Order.one_le_iff_pos.mpr (nf_levelBase _).2
  have hs : NF s := (NF_add_iff ..).mpr
    ⟨rfl, hp, NF_one1, by simp [VT.one], by
      simpa only [show VT.one.lead = VT.one by simp [VT.one, VT.lead], repr_one1] using hpone⟩
  have hsrepr : s.repr = p.repr + 1 := by rw [repr_add, repr_one1]
  have hslevel : p.repr + 1 ≤ (levelIndex 3).repr := by
    rw [← hsrepr, levelIndex_repr]
    exact (repr_lt_of_levOK 2 _ hs (by simp [s, p, levelIndex, levOK, VT.one])).le
  have hptn : tn p = 2 := by simp [p, levelIndex, tn_phi, tn_zero]
  obtain ⟨u, hu, reachable⟩ :=
    textbook_access_succ p hp rfl 3 (by omega) (by rw [hptn]; omega) _ hslevel
  obtain ⟨u', hv, hu'⟩ := vfs_of_repr_succ hu
  let f := fghT u'
  rw [fghT_of_some hv] at reachable
  change f (f (f 3)) ≤ _ at reachable
  have hω : ω ≤ levelBase 2 0 :=
    (left_le_opow _ (nf_levelBase 2).2).trans_eq (levelBase_eps 1 0)
  have htwo : (2 : Ordinal.{0}) ≤ u'.repr := by
    rw [hu', hrepr]; exact (natCast_lt_omega0 2).le.trans hω
  have h24 : 24 ≤ f 3 := by
    obtain ⟨w, hw, hle⟩ := textbook_access_succ VT.one NF_one1 rfl 3 (by omega)
      (by rw [tn_one]; omega) u' (by rw [repr_one']; exact (by norm_num : (1:Ordinal) + 1 = 2) ▸ htwo)
    rw [fghT_of_repr_two (by rw [hw, repr_one']; norm_num)] at hle
    exact hle
  have h2 := textbook_ge_two u' htwo (f 3) (by omega)
  change 2^(f 3)*(f 3) ≤ f (f 3) at h2
  have hpow : 2^24 ≤ 2^(f 3) := Nat.pow_le_pow_right (by decide) h24
  have hbig := (Nat.mul_le_mul hpow h24).trans h2
  let y := f (f 3)
  have hy : A ≤ y := by
    have : (2:ℕ)^24 * 24 = 402653184 := by norm_num
    dsimp [A, y]; omega
  have hy2 : 2 ≤ y := (show 2 ≤ A by dsimp [A]; omega).trans hy
  obtain ⟨m, hm, _, hup⟩ := weak_tree_sandwich 1 1
  have hmax : maxLength (1+1) 1 = m := hm.csSup_eq
  have hA : m ≤ hardy 1 A := by
    rw [show 2*(1+4)*1+(10*(1+4)+518000) = A by dsimp [A]] at hup
    exact hup
  have hc2 := textbook_Gc_le u' y hy2
  rw [hu', hrepr] at hc2
  have hl : m ≤ Gc 7 y 0 (levelBase (1+1) 0) := hA.trans (Gc_mono_x 7 0 hy _)
  have hthree : 1+m ≤ f y :=
    (Nat.add_le_add ((by decide : 1 ≤ 2).trans hy2) hl).trans hc2
  rw [show (3:ℕ) = 2+1 from rfl, treeNumber_succ, hmax]
  exact hthree.trans reachable

/-- Zero, one and two labels. -/
theorem treeNumber_le_textbook_small {k : ℕ} (hk : k < 3) :
    treeNumber k ≤ fghT (levelIndex k) k := by
  interval_cases k
  · simp only [treeNumber_zero, Nat.zero_le]
  · rw [treeNumber_one]; exact (by decide : 1 ≤ 2).trans (textbook_at_one _)
  · rw [treeNumber_two]; exact textbook_infl _ 2 le_rfl

/-- **The textbook sandwich.** For every label count `n`,
`TREE(n) ≤ f_{Θ_n}(n) < TREE(n+2)`, with `Θ_n = f_n(0)` and `f` the fast-growing hierarchy
along the textbook sequences. -/
theorem textbook_sandwich (n : ℕ) :
    treeNumber n ≤ fghT (levelIndex n) n ∧ fghT (levelIndex n) n < treeNumber (n+2) := by
  refine ⟨?_, textbook_level_diagonal_lt2 n _ (treeNumber_spec _)⟩
  rcases lt_or_ge n 3 with h | h
  · exact treeNumber_le_textbook_small h
  rcases h.eq_or_lt with rfl | h
  · exact treeNumber_le_textbook_three
  · exact treeNumber_le_textbook_of_four_le h

end TreeLean.OrdinaryDiagonal
