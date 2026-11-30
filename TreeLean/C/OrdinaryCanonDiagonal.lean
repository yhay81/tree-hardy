import TreeLean.C.OrdinaryGrowth
import TreeLean.Proof.OrdinaryFGH
import TreeLean.Proof.OrdinaryCanonPadding

/-!
# An equal-input upper diagonal for the canonical fast-growing hierarchy

At level `n`, the canonical recursion can reach a successor of level `n-1`
at the original argument `n`. Its first two iterations pay the finite-label
comparison's numerical input. Its third realizes the controlled descent.
-/

namespace TreeLean.OrdinaryDiagonal
open C.FiniteLabel

/-- From three labels onward, the canonical hierarchy at level and
argument both equal to the label count bounds ordinary TREE. -/
theorem treeNumber_le_canonical_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    treeNumber n ≤ fghS canFS (levelIndex n) n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  let n := k+2
  let p := levelIndex (k+1)
  let s := VT.add p VT.one
  let A := 12*(k+4)+518000
  let f := fghS canFS p
  have hx : 2 ≤ n := by dsimp [n]; omega
  have hp : NF p := levelIndex_nf _
  have hrepr : p.repr = levelBase (k+1) 0 := levelIndex_repr _
  have hpone : 1 ≤ p.repr := by rw [hrepr]; exact Order.one_le_iff_pos.mpr (nf_levelBase _).2
  have hs : NF s := (NF_add_iff ..).mpr
    ⟨rfl, hp, NF_one1, by simp [VT.one], by
      simpa only [show VT.one.lead = VT.one by simp [VT.one, VT.lead], repr_one1] using hpone⟩
  have hsrepr : s.repr = p.repr + 1 := by rw [repr_add, repr_one1]
  have hslevel : s.repr ≤ (levelIndex n).repr := by
    rw [levelIndex_repr]
    exact (repr_lt_of_levOK (k+1) _ hs (by simp [s, p, levelIndex, levOK, VT.one])).le
  have room (u : VT) (hu : NF u) (h : s.repr < u.repr) : ts s ≤ ts u + n := by
    have hv : levelBase (k+1) 0 ≤ u.repr := by rw [hsrepr, hrepr] at h; exact (le_add_right le_rfl).trans h.le
    have hsize : 2*(k+2) ≤ ts u := by
      by_contra! hsmall
      exact hv.not_gt (repr_lt_level_of_small (k+1) hu hsmall)
    change ts (VT.add (levelIndex (k+1)) VT.one) ≤ _
    rw [ts_add, levelIndex_norm, ts_one]
    dsimp [n]; omega
  have reachable := canonical_access s hs n hx room _ (levelIndex_nf n) hslevel
  have he : fghS canFS s n = f^[n] n := by
    rw [fghS_succ canFS (by rfl : s.isZ = false) (by rfl : s.lastS.isOne = true)]
    change (fghS canFS ((VT.add p VT.one).predT))^[n] n = _
    rw [predT_add]; rfl
  rw [he] at reachable
  let y := f (f n)
  have hy : A ≤ y := canonical_level_twice k n hn
  have hy2 : 2 ≤ y := (show 2 ≤ A by dsimp [A]; omega).trans hy
  obtain ⟨m, hm, _, hup⟩ := weak_tree_sandwich k 1
  have hmax : maxLength (k+1) 1 = m := hm.csSup_eq
  have hA : m ≤ hardy k A := by
    rw [show 2*(k+4)*1+(10*(k+4)+518000) = A by dsimp [A]; omega] at hup
    exact hup
  have hc2 := canonical_Gc_le p hp y hy2
  rw [hrepr] at hc2
  have hl : m ≤ Gc 7 y 0 (levelBase (k+1) 0) := hA.trans (Gc_mono_x 7 0 hy _)
  have hthree : 1+m ≤ f^[3] n :=
    (Nat.add_le_add ((by decide : 1 ≤ 2).trans hy2) hl).trans hc2
  rw [treeNumber_succ, hmax]
  exact hthree.trans ((canonical_iter_mono (canonical_infl p hp) hx hn).trans reachable)

end TreeLean.OrdinaryDiagonal
