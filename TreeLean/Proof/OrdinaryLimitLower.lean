import TreeLean.Proof.OrdinaryFGH

/-!
# Ordinary TREE bounds after the first limit step

The first fundamental-sequence step from a positive finite Veblen level
takes the index strictly below that level. Its norm grows linearly for the
canonical sequence and quadratically for the textbook sequence. An ordinary
bad prefix pays for either size bound.
-/

namespace TreeLean.OrdinaryDiagonal

private theorem quadratic_prefix : ∀ k : ℕ, ∃ p,
    TREEge (k+3) p ∧ 9000100 + 100*k + 5*k*k ≤ p
  | 0 => by simpa using initial_prefix 0
  | k+1 => by
    obtain ⟨p, hp, h⟩ := quadratic_prefix k
    exact ⟨_, double_length hp, by nlinarith⟩

/-- The canonical diagonal at level and argument `n` fits strictly below
ordinary TREE at `n+2` labels. -/
theorem canonical_level_diagonal_lt (n m : ℕ) (hm : IsTREE (n+2) m) :
    fghS canFS (levelIndex n) n < m := by
  match n with
  | 0 =>
    rw [fghS_succ canFS (by rfl : (levelIndex 0).isZ = false)
      (by rfl : (levelIndex 0).lastS.isOne = true), Function.iterate_zero_apply]
    obtain ⟨xs, hx, hlen⟩ := TREE_two.1
    have := hm.2 xs hx
    omega
  | 1 =>
    rw [fghS_at_one]
    obtain ⟨p, ⟨xs, hx, hlen⟩, hlarge⟩ := initial_prefix 0
    have := hm.2 xs hx
    omega
  | k+2 =>
    let n := k+2
    let t := levelIndex n
    have hpos : 0 < t.repr := by rw [levelIndex_repr]; exact (nf_levelBase n).2
    obtain ⟨hu, hnorm, hlt, _⟩ := canFS_spec hpos n
    rw [fghS_lim canFS (by rfl : t.isZ = false) (by rfl : t.lastS.isOne = false) n hlt]
    obtain ⟨p, hp, hlarge⟩ := quadratic_prefix k
    obtain ⟨xs, hx, hlen⟩ := TREEk_ge_fghS (k+1) canFS admissible_canFS _ hu
      (by simpa only [t, levelIndex_repr] using hlt) n
    have hlog := log_lin (ts (canFS t n))
    have hbudget : 7*(ρ7 (ts (canFS t n)) + n/8) ≤ p+2 := by
      rw [show ts t = 2*(n+1) from levelIndex_norm n] at hnorm
      dsimp [ρ7]
      dsimp [n] at hnorm hlog ⊢
      omega
    obtain ⟨zs, hz, hzlen⟩ := marker_prefix hp hx (by omega)
    have hmax := hm.2 zs hz
    rw [hzlen] at hmax
    omega

/-- At positive finite levels the textbook fundamental sequence explicitly
uses symbols from the preceding level. This saves one label in its descent
encoding. -/
theorem textbook_level_diagonal_lt (n m : ℕ) (hm : IsTREE (n+3) m) :
    fghT (levelIndex n) n < m := by
  cases n with
  | zero =>
    have h1 : vfs (levelIndex 0) = .inl (some VT.zero) := by
      simp [levelIndex, vfs_phi, vfs_zero, splitLast, dropZeros, vfsPhi]
    rw [fghT_of_some h1, Function.iterate_zero_apply]
    obtain ⟨p, ⟨xs, hx, hlen⟩, hlarge⟩ := initial_prefix 0
    have := hm.2 xs hx
    omega
  | succ k =>
    let b := fun j => VT.phi k (VT.one :: List.replicate j VT.zero) VT.zero
    have hstep : vfs (levelIndex (k+1)) = .inr b := by
      simp [levelIndex, b, vfs_phi, vfs_zero, splitLast, dropZeros, vfsPhi]
    rw [fghT_of_inr hstep]
    have hok : levOK k (b (k+1)) = true := by
      refine (levOK_phi_iff k ..).2 ⟨le_rfl, ?_, levOK_zero k⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact levOK_one k
      · exact levOK_replicate_zero k _ _ ha
    have hnorm : ts (b (k+1)) = (k+4)*(k+3) := by
      simp [b, ts_phi, ts_one, ts, Nat.add_comm, Nat.add_assoc]
      omega
    obtain ⟨p, hp, hlarge⟩ := quadratic_prefix k
    obtain ⟨xs, hx, hlen⟩ := textbook_tail k _ hok (k+1) (p+2) (by rw [hnorm]; nlinarith)
    obtain ⟨zs, hz, hzlen⟩ := marker_prefix hp hx le_rfl
    have hmax := hm.2 zs hz
    rw [hzlen] at hmax
    exact hlen.trans_le hmax

end TreeLean.OrdinaryDiagonal
