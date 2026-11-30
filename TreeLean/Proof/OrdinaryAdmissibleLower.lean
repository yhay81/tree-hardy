import TreeLean.Proof.OrdinaryFGH

/-!
# An exponential recurrence and the admissible diagonal with two extra labels

Words of equal length over the remaining labels give pairwise incomparable
paths. Enumerating these paths after the marked prefix raises its length
exponentially. This pays for the full exponential norm allowance of an
arbitrary admissible fundamental sequence after the first limit step.
-/

namespace TreeLean.OrdinaryDiagonal

/-- Every word of length `n` on `k+1` labels fits in the initial budget
`n+1`. Since an equal-length sublist must be the entire word, the paths form
an antichain of exactly `(k+1)^n` elements. -/
private theorem equal_length_paths (k n : ℕ) :
    ∃ xs : List (T (Fin (k+1))), BadWL n xs ∧ xs.length = (k+1)^n := by
  classical
  let enum : Fin ((k+1)^n) ≃ (Fin n → Fin (k+1)) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let xs := List.ofFn fun i => PathOrder.path 0 (List.ofFn (enum i))
  refine ⟨xs, ⟨?_, ?_⟩, by simp only [xs, List.length_ofFn]⟩
  · intro i hi
    simp only [xs, List.getElem_ofFn, PathOrder.size_path, List.length_ofFn]
    omega
  · intro i j hj hij he
    simp only [xs, List.getElem_ofFn] at he
    have hsub := (PathOrder.emb_path_iff_sublist 0 _ _).mp he
    have hword := hsub.eq_of_length (by simp)
    have heq := enum.injective (List.ofFn_injective hword)
    exact hij.ne (congrArg Fin.val heq)

/-- An ordinary bad prefix on `k+2` labels buys a full block of words over
the remaining `k+1` labels at the next input. -/
theorem exponential_length {k p : ℕ} (hp : TREEge (k+2) p) :
    TREEge (k+3) (p+2+(k+1)^(p+2)) := by
  obtain ⟨xs, hx, hlen⟩ := equal_length_paths k (p+2)
  simpa only [← hlen] using marker_prefix hp hx le_rfl

/-- The admissible norm bound at the first step out of the level index. -/
private def exponent (n : ℕ) := (n+2)*(2*n+3)

private theorem exponential_prefix : ∀ j : ℕ,
    ∃ p, TREEge (j+3) p ∧ 2^(exponent (j+2)+5) ≤ p
  | 0 => by
    obtain ⟨xs, hx, hlen⟩ := TREE3_gt_graham
    have h : 2^(exponent 2+5) ≤ graham := by
      change 2^33 ≤ a (grahamSeq 63) 3
      calc 2^33 ≤ a 2 3 := by simp [a, arrow]
           _ ≤ _ := a_level_mono (by have := four_le_grahamSeq 63; omega) (by decide)
    exact ⟨xs.length, ⟨xs, hx, rfl⟩, h.trans hlen.le⟩
  | j+1 => by
    obtain ⟨p, hp, h⟩ := exponential_prefix j
    have he : exponent (j+1+2)+5 ≤ 2*(exponent (j+2)+4) := by unfold exponent; nlinarith
    have hd : 2*(exponent (j+2)+4) ≤ 2^(exponent (j+2)+5) := by
      rw [pow_succ]
      have := Nat.lt_two_pow_self (n := exponent (j+2)+4)
      omega
    have hstep : 2^(exponent (j+1+2)+5) ≤ 2^(p+2) :=
      Nat.pow_le_pow_right (by decide) ((he.trans (hd.trans h)).trans (by omega))
    have hbase : 2^(p+2) ≤ (j+2)^(p+2) := Nat.pow_le_pow_left (by omega) _
    exact ⟨_, exponential_length hp, (hstep.trans hbase).trans (Nat.le_add_left _ _)⟩

/-- The offset after the first canonical or admissible limit step is already
covered by a prefix on `n+1` labels. -/
private theorem fits (n v p : ℕ) (hn : 2 ≤ n) (hv : v ≤ 2^exponent n)
    (hp : 2^(exponent n+5) ≤ p) : 7*(ρ7 v+n/8) ≤ p+2 := by
  have hlog := log_lin v
  have he : 28 ≤ exponent n := by unfold exponent; nlinarith
  have hn' : n ≤ exponent n := by unfold exponent; nlinarith
  have hsize : 2^28 ≤ 2^exponent n := Nat.pow_le_pow_right (by decide) he
  have hh := Nat.lt_two_pow_self (n := exponent n)
  rw [pow_add] at hp
  unfold ρ7
  omega

/-- Every admissible fundamental-sequence assignment, including ones that
use the full exponential norm budget, satisfies the same two-label shift. -/
theorem admissible_level_diagonal_lt (S : VT → ℕ → VT) (hS : AdmissibleFS S)
    (n m : ℕ) (hm : IsTREE (n+2) m) : fghS S (levelIndex n) n < m := by
  match n with
  | 0 =>
    rw [fghS_succ S (by rfl : (levelIndex 0).isZ = false)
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
    have hlim : IsLimitNF t := ⟨levelIndex_nf n, rfl, rfl⟩
    obtain ⟨hu, hlt, hnorm⟩ := hS t hlim n
    rw [fghS_lim S hlim.2.1 hlim.2.2 n hlt]
    obtain ⟨p, hp, hlarge⟩ := exponential_prefix k
    obtain ⟨xs, hx, hlen⟩ := TREEk_ge_fghS (k+1) S hS _ hu
      (by simpa only [t, levelIndex_repr] using hlt) n
    rw [show ts t = 2*(n+1) from levelIndex_norm n] at hnorm
    have hbudget := fits n (ts (S t n)) p (by dsimp [n]; omega)
      (by simpa only [exponent, show 2*(n+1)+1 = 2*n+3 by omega] using hnorm) hlarge
    obtain ⟨zs, hz, hzlen⟩ := marker_prefix hp hx (by omega)
    have hmax := hm.2 zs hz
    rw [hzlen] at hmax
    omega

end TreeLean.OrdinaryDiagonal
