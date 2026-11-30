import TreeLean.C.NatResidual
import TreeLean.C.NatLabel
import TreeLean.C.NatCode
import TreeLean.C.NatCodeSevenNinths
import TreeLean.C.NatDescentLevel
import TreeLean.C.FiniteLabelComparison
import TreeLean.C.FiniteLabelSharpness
import TreeLean.C.FiniteLabelLogStar
import TreeLean.C.OrdinaryWindow
import TreeLean.C.ConstantOffset
import TreeLean.C.OrdinaryDiagonalUpper

/-!
# B2: matching bounds for trees with labels in `ℕ`

The bad sequences of `BadNat N`: labels in `ℕ` ordered as usual, the `i`-th tree of weight
(vertices plus labels) at most `i + 1 + N`. The first tree has labels at most `N`, so its
residual (`C/NatResidual.lean`) is an ordinary name below `cap N (N+1)`, a term at level `N`
of norm `(N+3)(N+4)`. From there on the residual states of `C/IteratedResidual.lean` run
unchanged, with `T.weight` as the size. The controlled descent below `Λ = sup_k Θ_k`
(`limitLength = D`) bounds the maximum on both sides (`nat_sandwich`):

  `D(2N - 4) ≤ W_ω(N) ≤ D(2(N+2) + 2⌈log*((N+2)²)/2⌉ + 235650)`,

so `D(2N - 4) ≤ W_ω(N) ≤ D(2N + log*(2N+4) + 235656)` (`natUpperInput_le`): the input is
`2N + O(log* N)` on both sides. Below, the code of `C/NatCodeSevenNinths.lean` is run along the
greedy descent, whose terms keep high levels and so are coded cheaply
(`C/NatDescentLevel.lean`). Above, the
comparison term is the level ordinal `levelBase (N+1) 0` itself, of norm `2(N+2)`
(`levelTerm`), and the padding that pays for the clock is shrunk by climbing the levels:
each level costs two norm units and lowers the padding exponent by two binary exponentials
(`natLadder_iterate`). The correction cannot be a constant for this comparison: every
sufficient correction diverges (`nat_correction_must_diverge`). Paying the clock with the
descent one level down instead of the `ω^3` padding gives `W_ω(N) ≤ D(2N + 4 + natPay N)`
(`nat_sandwich_pay`), with `natPay N ≤ 2y + 4` once `N ≥ 2^20` and `7N + 1 ≤ D(y)`
(`natPay_le_inv`): the correction is at most twice an inverse value of `D`.
-/

open Ordinal

namespace TreeLean.C.NatRes

open OneLabel (vertexLimit)

/-- The clock input: it covers the expanded size of the first residual. -/
def natClock (N : ℕ) : ℕ := (N + 2) ^ 2

theorem natP_le (N : ℕ) : natP N (N + 1) ≤ 2 ^ (2 * N + 6) := by
  have h : 2 * N + 4 ≤ 2 ^ (N + 3) := by
    have := Nat.lt_two_pow_self (n := N + 2)
    rw [pow_succ]; omega
  unfold natP
  calc (N + (N + 1) + 3) ^ 2 = (2 * N + 4) ^ 2 := by ring_nf
    _ ≤ (2 ^ (N + 3)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * N + 6) := by rw [← pow_mul]; ring_nf

/-- **The first residual state.** -/
theorem nat_first_state (N : ℕ) (z : U) (hz : z.weight ≤ N + 1) :
    ∃ S : ResidualState (T.EmbR (fun a b : ℕ => a ≤ b)) T.weight [z]
        (OneLabel.firstBudget (natClock N + 1)),
      o S.name < (FiniteLabel.cap N (N + 1)).repr := by
  obtain ⟨hl, hs⟩ := labLe_of_weight hz
  obtain ⟨Y, e, hg, -, hsm, hsize, hcap⟩ :=
    nat_residual_sized N (N + 1) (by omega) z hl hs
  have avoid (u : U) (hu : Avoids (T.EmbR (fun a b : ℕ => a ≤ b)) [z] u) : ¬ LeN z u :=
    fun h => hu z (by simp) (embR_of_leN h)
  refine ⟨{ name := Y, embed := e, weight := ?_, image := ?_,
            member := fun u hu => hg.mem u (avoid u hu)
            reflect := fun u v hu hv h => embR_of_leN (hg.refl u v (avoid u hu) (avoid v hv) h) },
    hcap⟩
  · have hP : 1 ≤ natP N (N + 1) := by unfold natP; nlinarith
    have h1 : natP N (N + 1) ^ z.size ≤ natP N (N + 1) ^ (N + 1) := Nat.pow_le_pow_right hP hs
    have h2 : natP N (N + 1) ^ (N + 1) ≤ (2 ^ (2 * N + 6)) ^ (N + 1) :=
      Nat.pow_le_pow_left (natP_le N) _
    have h3 : (2 ^ (2 * N + 6)) ^ (N + 1) ≤ 2 ^ (26 * (natClock N + 1) - 20) := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      unfold natClock
      have : (2 * N + 6) * (N + 1) + 20 ≤ 26 * ((N + 2) ^ 2 + 1) := by nlinarith
      omega
    change OneLabel.nameSize Y ≤ 2 ^ (26 * (natClock N + 1) - 20)
    omega
  · intro u
    have := hsm u
    change (e u).size ≤ 16 * u.weight
    omega

private noncomputable def presentation (N : ℕ) :
    ResidualPresentation (X := U) (T.EmbR (fun a b : ℕ => a ≤ b)) T.weight (vertexLimit N)
      (OneLabel.weakControl (natClock N)) (FiniteLabel.cap N (N + 1)).repr := by
  let W := natClock N
  apply ResidualPresentation.ofNames o OneLabel.nameSize formBudget
    (fun i => (OneLabel.weakBudget W (i + 1)).constructors) name_hasForm
    (fun s i => ResidualState (T.EmbR (fun a b : ℕ => a ≤ b)) T.weight s (OneLabel.weakBudget W i))
    (fun S => S.name)
  · intro z hz
    have hn : z.weight ≤ N + 1 := by simpa [vertexLimit, Nat.add_comm] using hz
    obtain ⟨S, hS⟩ := nat_first_state N z hn
    exact ⟨S, hS.le⟩
  · intro s i S x hx hsize
    have hW : N ≤ W := by dsimp [W, natClock]; nlinarith
    have hn : x.weight ≤ W + i + 2 := by unfold vertexLimit at hsize; omega
    obtain ⟨S', hlt⟩ := S.advance x hx (W + i + 2) hn
    exact ⟨S', hlt, S'.weight⟩

theorem Mt_levelTerm (k : ℕ) : Mt (levelTerm (k + 1)) = levelTerm (k + 1) := by
  have hfix : ω ^ (levelTerm (k + 1)).repr = (levelTerm (k + 1)).repr := by
    rw [levelTerm_repr]; exact levelBase_eps k 0
  have hω : ω ≤ (levelTerm (k + 1)).repr :=
    (left_le_opow _ (repr_phi_pos ..)).trans_eq hfix
  simp [Mt, not_lt.mpr hω, hfix]

/-- The level ordinal lies below the first cap at its level. -/
theorem level_lt_cap (k : ℕ) : levelBase k 0 < (FiniteLabel.cap k 0).repr := by
  have h := Phi_lt_Phi_of_lt (nf_levelBase k) (u := 0) (u' := 1) zero_lt_one
    (V := []) (W := []) rfl (γ := 0) (γ' := 0) (by simp)
    (by simpa [FiniteLabel.cap_repr] using FiniteLabel.cap_pos k 0)
  rw [Phi_zero_cons] at h
  simpa [FiniteLabel.cap_repr, Phi] using h

theorem levelTerm_lt_succ (K : ℕ) : (levelTerm K).repr < (levelTerm (K + 1)).repr := by
  rw [levelTerm_repr, levelTerm_repr]; exact levelBase_lt_succ K

/-- Length available below two copies of the level term at level `K`, with enough spare norm
to run the padding of exponent `q`. -/
noncomputable def natLadder (K q : ℕ) : ℕ := Gc 7 (2 * (K + 1) + padT q) 0 ((levelTerm K).repr * 2)

/-- One more level costs two norm units. The padding at the new level covers the old one. -/
theorem natLadder_step (K q r : ℕ) (h : padT q ≤ 2 + padT r + 2 ^ r / 7) :
    natLadder (K + 1) q ≤ natLadder (K + 2) r := by
  have hp := OneLabel.paid_step (levelTerm_nf (K + 2)) (Mt_two_le (levelTerm_lt_succ (K + 1)))
    (X := 2 * (K + 2 + 1) + padT r) (Y := 2 * (K + 1 + 1) + padT q) (Q := r)
    (by rw [Mt_levelTerm, levelTerm_norm]) (by omega)
  rw [Mt_levelTerm, Mt_levelTerm] at hp
  unfold natLadder
  exact (Nat.le_add_left _ 1).trans hp

/-- After `r` more levels, a padding parameter bounded by a tower of height `2r` over `m` is
replaced by `m`. -/
theorem natLadder_iterate (r K n m : ℕ) (hn : n ≤ (fun a : ℕ => 2 ^ a)^[2 * r] m) :
    natLadder (K + 1) (128 * (n + 2)) ≤ natLadder (K + 1 + r) (128 * (m + 2)) := by
  induction r generalizing K n with
  | zero =>
    change n ≤ m at hn
    unfold natLadder
    simp only [Nat.add_zero]
    apply Gc_mono_x
    have := OneLabel.padT_mono (show 128 * (n + 2) ≤ 128 * (m + 2) by omega)
    omega
  | succ r ih =>
    let s := (fun a : ℕ => 2 ^ a)^[2 * r] m
    have hns : n ≤ 2 ^ (2 ^ s) := by
      rw [Nat.mul_succ, Nat.add_comm (2 * r) 2, Function.iterate_add_apply] at hn
      exact hn
    have step := natLadder_step K (128 * (n + 2)) (128 * (s + 2))
      (by have := OneLabel.pad_cost hns; omega)
    rw [show K + 1 + (r + 1) = (K + 1) + 1 + r by omega]
    exact step.trans (ih (K + 1) s le_rfl)

/-- The upper input: twice the level, plus two norm units for each pair of tower levels of
the clock, plus a constant padding. -/
def natUpperInput (N : ℕ) : ℕ :=
  2 * (N + 2) + 2 * ((OneLabel.logStar (natClock N) + 1) / 2) + 235650

theorem nat_upper_le (N : ℕ) :
    1 + Gf (OneLabel.weakControl (natClock N)) 0 (FiniteLabel.cap N (N + 1)).repr ≤
      OrdinaryDiagonal.limitLength (natUpperInput N) := by
  let W := natClock N
  have hc : ts (FiniteLabel.cap N (N + 1)) ≤ OneLabel.clock W 0 := by
    rw [FiniteLabel.cap_norm]
    apply (show (N + 3) * (N + 1 + 3) ≤ 32 * (W + 2) by dsimp [W, natClock]; nlinarith).trans
    exact Nat.lt_two_pow_self.le
  have htu : (FiniteLabel.cap N (N + 1)).repr < (levelTerm (N + 1)).repr := by
    rw [levelTerm_repr]; exact FiniteLabel.cap_lt_level N (N + 1)
  have h := OneLabel.controlled_le_padded W _ (OneLabel.weakControl_le_clock W)
    (FiniteLabel.cap_nf N (N + 1)) (levelTerm_nf (N + 1)) hc htu
  rw [Mt_levelTerm, levelTerm_norm] at h
  let r := (OneLabel.logStar W + 1) / 2
  have hW := (OneLabel.logStar_le_iff W (2 * r)).1 (by omega)
  have hit := natLadder_iterate r N W 1 hW
  have h2 := h.trans hit
  apply h2.trans
  unfold natLadder
  rw [show N + 1 + r = N + r + 1 by omega]
  have hm := Mt_two_lt_levelBase (N + r + 1) (t := levelTerm (N + r + 1))
    (by rw [levelTerm_repr]; exact levelBase_lt_succ _)
  rw [Mt_levelTerm] at hm
  apply (Gc_mono_right 7 _ 0 hm).trans
  apply (Gc_mono_right 7 _ 0 (OrdinaryDiagonal.level_le_limit _)).trans
  rw [OrdinaryDiagonal.limitLength]
  apply Gc_mono_x
  have hpad : padT (128 * (1 + 2)) = 235650 := by decide
  unfold natUpperInput
  dsimp only [W, r] at hpad ⊢
  omega

/-- The maximum length of a `BadNat N` sequence. -/
noncomputable def natMaxLength (N : ℕ) : ℕ :=
  sSup {n | ∃ xs : List (T ℕ), BadNat N xs ∧ xs.length = n}

theorem controlledBad_iff (N : ℕ) (xs : List U) :
    ControlledBad (T.EmbR (fun a b : ℕ => a ≤ b)) T.weight (vertexLimit N) xs ↔ BadNat N xs :=
  ⟨fun h => ⟨h.bounded, fun i j hj hij => h.bad i j hij hj⟩,
    fun h => ⟨fun i j hij hj => h.no_emb i j hj hij, h.weight_le⟩⟩

/-- **Sandwich for labels in `ℕ`.** The maximum exists and lies between two values of the
controlled descent below `Λ`: `D(2N - 4) ≤ W_ω(N) ≤ D(2(N+2) + 2⌈log*((N+2)²)/2⌉ + 235650)`.
-/
theorem nat_sandwich (N : ℕ) :
    IsGreatest {n | ∃ xs : List (T ℕ), BadNat N xs ∧ xs.length = n} (natMaxLength N) ∧
      OrdinaryDiagonal.limitLength (2 * N - 4) ≤ natMaxLength N ∧
      natMaxLength N ≤ OrdinaryDiagonal.limitLength (natUpperInput N) := by
  obtain ⟨m, hm, -, hhi⟩ := max_bad_length_of_residuals_and_coding (presentation N)
    (natCodingSevenNinths (9 * N / 7 / 2)) (fun j => 9 * N / 7 + j / 7) (by
      intro i n hn
      unfold vertexLimit
      omega)
  have hset : {n | ∃ xs : List (T ℕ), BadNat N xs ∧ xs.length = n} =
      {n | ∃ xs, ControlledBad (T.EmbR (fun a b : ℕ => a ≤ b)) T.weight (vertexLimit N) xs ∧
        xs.length = n} := by
    ext n; simp only [Set.mem_ofPred_eq, controlledBad_iff]
  have hmax : natMaxLength N = m := by rw [natMaxLength, hset]; exact hm.csSup_eq
  obtain ⟨xs, hxs, hlen⟩ := nat_lower_two N
  have hlo : OrdinaryDiagonal.limitLength (2 * N - 4) ≤ m :=
    hlen ▸ hm.2 ⟨xs, (controlledBad_iff N xs).2 hxs, rfl⟩
  refine ⟨hmax ▸ hset ▸ hm, hmax ▸ hlo, hmax ▸ hhi.trans (nat_upper_le N)⟩

/-- The upper input is `2N + log* N + O(1)`. -/
theorem natUpperInput_le (N : ℕ) :
    natUpperInput N ≤ 2 * N + OneLabel.logStar (2 * N + 4) + 235656 := by
  have h1 : natClock N ≤ 2 ^ (2 * N + 4) := by
    unfold natClock
    have := Nat.lt_two_pow_self (n := N + 2)
    calc (N + 2) ^ 2 ≤ (2 ^ (N + 2)) ^ 2 := Nat.pow_le_pow_left this.le 2
      _ = 2 ^ (2 * N + 4) := by rw [← pow_mul]; ring_nf
  have := FiniteLabel.logStar_le_of_le_two_pow h1
  unfold natUpperInput
  omega

/-! ## The least sufficient input

`natInput N` is the least `y` with `W_ω(N) ≤ D(y)`. It is pinned to
`2N - 5 ≤ natInput N ≤ 2N + log*(2N+4) + O(1)` (`nat_input_bounds`). -/

/-- Two more norm units buy one more step of the yardstick. -/
theorem limitLength_add_two (x : ℕ) :
    OrdinaryDiagonal.limitLength x < OrdinaryDiagonal.limitLength (x + 2) := by
  rw [OrdinaryDiagonal.limitLength_eq_at_level (x := x) (k := x / 2 + 1) (by omega),
    OrdinaryDiagonal.limitLength_eq_at_level (x := x + 2) (k := x / 2 + 1) (by omega)]
  simpa [FiniteLabel.hardy] using FiniteLabel.hardy_add_two (x / 2) x

/-- **Every sufficient input is at least `2N - 5`**, pointwise in `N`. -/
theorem nat_input_lower {N y : ℕ} (h : natMaxLength N ≤ OrdinaryDiagonal.limitLength y) :
    2 * N - 4 ≤ y + 1 := by
  have hlo := (nat_sandwich N).2.1
  by_contra! hy
  have h1 := limitLength_add_two y
  have h2 := OrdinaryDiagonal.limitLength_mono (show y + 2 ≤ 2 * N - 4 by omega)
  omega

open Classical in
/-- The least input `y` with `W_ω(N) ≤ D(y)`. -/
noncomputable def natInput (N : ℕ) : ℕ :=
  Nat.find (⟨natUpperInput N, (nat_sandwich N).2.2⟩ :
    ∃ y, natMaxLength N ≤ OrdinaryDiagonal.limitLength y)

/-- **The inverse form of the sandwich.** `natInput N` suffices, nothing smaller does, and
`2N - 5 ≤ natInput N ≤ 2N + log*(2N+4) + O(1)`. -/
theorem nat_input_bounds (N : ℕ) :
    natMaxLength N ≤ OrdinaryDiagonal.limitLength (natInput N) ∧
      (∀ y, natMaxLength N ≤ OrdinaryDiagonal.limitLength y → natInput N ≤ y) ∧
      2 * N - 4 ≤ natInput N + 1 ∧ natInput N ≤ natUpperInput N := by
  classical
  have hex : ∃ y, natMaxLength N ≤ OrdinaryDiagonal.limitLength y :=
    ⟨natUpperInput N, (nat_sandwich N).2.2⟩
  have hspec : natMaxLength N ≤ OrdinaryDiagonal.limitLength (natInput N) := by
    unfold natInput; convert Nat.find_spec hex
  have hmin : ∀ y, natMaxLength N ≤ OrdinaryDiagonal.limitLength y → natInput N ≤ y := by
    intro y hy; unfold natInput; convert Nat.find_min' hex hy
  exact ⟨hspec, hmin, nat_input_lower hspec, hmin _ (nat_sandwich N).2.2⟩

/-! ## The barrier of the comparison

The upper bound compares the first residual, an ordinal at least `cap N (N+1)`, with one term
`u` above it, and the input it gets is at least `ts u`. Every such term has norm at least
`2(N+1)` (`norm_above_cap`): terms of smaller norm lie below `levelBase N 0`. So no comparison
through one term reaches below `D(2N)`. -/

theorem cap_mono_d (k : ℕ) : ∀ d, (FiniteLabel.cap k 0).repr ≤ (FiniteLabel.cap k d).repr
  | 0 => le_rfl
  | d + 1 => (cap_mono_d k d).trans (FiniteLabel.cap_lt_next k d).le

/-- **Norm barrier.** Every normal term at or above `cap N d` has norm at least `2(N+1)`. -/
theorem norm_above_cap {N d : ℕ} {u : VT} (hu : NF u)
    (h : (FiniteLabel.cap N d).repr ≤ u.repr) : 2 * (N + 1) ≤ ts u := by
  by_contra! hs
  have h1 := OrdinaryDiagonal.repr_lt_level_of_small N hu hs
  have h2 := (level_lt_cap N).trans_le (cap_mono_d N d)
  exact lt_irrefl _ ((h1.trans h2).trans_le h)

/-! ## The additive term must diverge

The residual upper bound `natResidualUpper N` is what the comparison bounds by
`D(natUpperInput N)`. No constant spare norm suffices: for every `C`,
`D(2N + C) + N < natResidualUpper N` for all large `N` (`nat_fixed_offset_eventually_fails`).
The descent of `D(2N + C)` spends a prefix of length bounded independently of `N` above
`levelBase N 0` (`limitLength_fixed_window`); the rest lies below `levelBase N 0 < cap N (N+1)`
and is replayed by the residual control, after `N` more successor steps. So every sufficient
correction `g` with `natResidualUpper N ≤ D(2N + g N)` tends to infinity
(`nat_correction_must_diverge`); the method's `log* N` correction is not a constant. -/

/-- The residual upper bound that the comparison bounds. -/
noncomputable def natResidualUpper (N : ℕ) : ℕ :=
  1 + Gf (OneLabel.weakControl (natClock N)) 0 (FiniteLabel.cap N (N + 1)).repr

theorem natResidualUpper_le (N : ℕ) :
    natResidualUpper N ≤ OrdinaryDiagonal.limitLength (natUpperInput N) := nat_upper_le N

private theorem add_nat_lt_capN {α : Ordinal.{0}} {k d : ℕ}
    (h : α < (FiniteLabel.cap k d).repr) (n : ℕ) : α + n < (FiniteLabel.cap k d).repr := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact succ_lt_fix (FiniteLabel.cap_fix _ _) ih

/-- **A fixed spare norm eventually fails.** -/
theorem nat_fixed_offset_eventually_fails (C : ℕ) :
    ∃ M, ∀ N ≥ M, OrdinaryDiagonal.limitLength (2 * N + C) + N < natResidualUpper N := by
  obtain ⟨b, hb⟩ := OrdinaryDiagonal.limitLength_fixed_window C
  refine ⟨b + C, fun N hN => ?_⟩
  have h1 := hb N (by omega)
  let W := natClock N
  obtain ⟨l, hc, hs, hlen⟩ := Gc_witness 7 (2 * N + C + b) 0 (levelBase N 0)
  have hlow : levelBase N 0 < (FiniteLabel.cap N (N + 1)).repr :=
    (level_lt_cap N).trans_le (cap_mono_d N (N + 1))
  have hW : 4 * N + 2 * b + 2 * C + 2 ≤ 8 * W := by dsimp [W, natClock]; nlinarith
  let P := b + N
  let a (j : Fin (P + l.length)) : Ordinal.{0} :=
    if h : j.val < P then levelBase N 0 + ((P - j.val : ℕ) : Ordinal)
    else (l[j.val - P]'(by omega)).repr
  have hform (j : Fin (P + l.length)) : HasForm (a j) (OneLabel.weakControl W j) := by
    have hroom := OneLabel.weakControl_floor W j.val
    by_cases hj : j.val < P
    · obtain ⟨v, hv, he, hnv⟩ := OneLabel.hasForm_add_nat
        (show HasForm (levelBase N 0) (2 * (N + 1)) from
          ⟨levelTerm N, levelTerm_nf N, levelTerm_repr N, (levelTerm_norm N).le⟩) (P - j.val)
      exact ⟨v, hv, by simpa [a, hj] using he, by omega⟩
    · obtain ⟨hv, hnv⟩ := hc.1 (j.val - P) (by omega)
      have : (0 + (j.val - P)) / 7 ≤ j.val := by omega
      exact ⟨_, hv, by simp [a, hj], by omega⟩
  have hd : StrictAnti a := by
    intro i j hij
    have hij' : i.val < j.val := hij
    by_cases hj : j.val < P
    · have hi : i.val < P := by omega
      simp only [a, dif_pos hi, dif_pos hj]
      apply (add_lt_add_iff_left _).2
      exact_mod_cast (show P - j.val < P - i.val by omega)
    · by_cases hi : i.val < P
      · simp only [a, dif_pos hi, dif_neg hj]
        exact (hs _ (List.getElem_mem _)).trans_le (le_add_right le_rfl)
      · simp only [a, dif_neg hi, dif_neg hj]
        exact hc.2 (i.val - P) (j.val - P) (by omega) (by omega)
  have hbound (j : Fin (P + l.length)) : a j < (FiniteLabel.cap N (N + 1)).repr := by
    by_cases hj : j.val < P
    · simp only [a, dif_pos hj]; exact add_nat_lt_capN hlow _
    · simp only [a, dif_neg hj]; exact (hs _ (List.getElem_mem _)).trans hlow
  have hfam := OneLabel.family_le_Gf hform hd hbound
  unfold natResidualUpper
  dsimp only [W, P] at hfam
  omega

/-- **Every sufficient correction diverges.** If `natResidualUpper N ≤ D(2N + g N)` for all
large `N`, then `g N → ∞`. -/
theorem nat_correction_must_diverge {N₀ : ℕ} {g : ℕ → ℕ}
    (hg : ∀ N ≥ N₀, natResidualUpper N ≤ OrdinaryDiagonal.limitLength (2 * N + g N)) :
    ∀ C, ∃ M, ∀ N ≥ M, C < g N := by
  intro C
  obtain ⟨M, hM⟩ := nat_fixed_offset_eventually_fails C
  refine ⟨max N₀ M, fun N hN => ?_⟩
  obtain ⟨h₀, h₁⟩ := max_le_iff.1 hN
  by_contra! h
  have hmono := OrdinaryDiagonal.limitLength_mono (show 2 * N + g N ≤ 2 * N + C by omega)
  have := hM N h₁
  have := hg N h₀
  omega

/-! ## Paying the clock with one level

The ladder pays the clock two binary exponentials per level, since its padding runs below
`ω^3`. The padding can instead run below the level ordinal of the level just under the
comparison term (`FiniteLabel.hardy_lift_input`). Then one level pays the whole clock, and the
correction is the least input `natPay N` whose descent at level `N` covers the simulated clock
reserve: `natResidualUpper N ≤ D(2N + 4 + natPay N)` (`natResidualUpper_le_pay`). For
`N ≥ 2^20` this input is at most twice an inverse value of `D` itself:
`7N + 1 ≤ D(y) → natPay N ≤ 2y + 4` (`natPay_le_inv`). -/

/-- The reserve of the simulated residual control: the number of steps the padding must buy. -/
def natReserve (N : ℕ) : ℕ := OneLabel.reserve (OneLabel.clock (natClock N) 0)

/-- The least input whose descent at level `N` covers `7 * natReserve N + 1` steps. -/
noncomputable def natPay (N : ℕ) : ℕ := FiniteLabel.payment N (natReserve N)

theorem natMaxLength_le_residual (N : ℕ) : natMaxLength N ≤ natResidualUpper N := by
  obtain ⟨m, hm, -, hhi⟩ := max_bad_length_of_residuals_and_coding (presentation N)
    (natCodingSevenNinths (9 * N / 7 / 2)) (fun j => 9 * N / 7 + j / 7) (by
      intro i n hn
      unfold vertexLimit
      omega)
  have hset : {n | ∃ xs : List (T ℕ), BadNat N xs ∧ xs.length = n} =
      {n | ∃ xs, ControlledBad (T.EmbR (fun a b : ℕ => a ≤ b)) T.weight (vertexLimit N) xs ∧
        xs.length = n} := by
    ext n; simp only [Set.mem_ofPred_eq, controlledBad_iff]
  have hmax : natMaxLength N = m := by rw [natMaxLength, hset]; exact hm.csSup_eq
  rw [hmax]; exact hhi

/-- The residual is simulated below the level ordinal `levelBase (N+1) 0`, with the clock
reserve as offset. -/
theorem natResidualUpper_le_hardy (N : ℕ) :
    natResidualUpper N ≤ 1 + FiniteLabel.hardy N (natReserve N) := by
  let W := natClock N
  have hc : ts (FiniteLabel.cap N (N + 1)) ≤ OneLabel.clock W 0 := by
    rw [FiniteLabel.cap_norm]
    apply (show (N + 3) * (N + 1 + 3) ≤ 32 * (W + 2) by dsimp [W, natClock]; nlinarith).trans
    exact Nat.lt_two_pow_self.le
  have hsim := OneLabel.simulate_control (OneLabel.weakControl W) (OneLabel.clock W)
    (OneLabel.weakControl_le_clock W) (fun _ => le_rfl) 0 _ (FiniteLabel.cap_nf N (N + 1)) hc
  have htu : (FiniteLabel.cap N (N + 1)).repr < (levelTerm (N + 1)).repr := by
    rw [levelTerm_repr]; exact FiniteLabel.cap_lt_level N (N + 1)
  have hm := Mt_two_le htu
  rw [Mt_levelTerm, levelTerm_repr] at hm
  have := hsim.trans (Gc_mono_right 7 _ 0 hm)
  unfold natResidualUpper FiniteLabel.hardy natReserve
  exact Nat.add_le_add_left this 1

/-- **One level pays the clock.** -/
theorem natResidualUpper_le_pay (N : ℕ) :
    natResidualUpper N ≤ OrdinaryDiagonal.limitLength (2 * N + 4 + natPay N) := by
  have h2 := FiniteLabel.hardy_lift_input N (natReserve N) (natPay N)
    (FiniteLabel.payment_spec ..)
  apply (natResidualUpper_le_hardy N).trans (h2.trans ?_)
  unfold FiniteLabel.hardy OrdinaryDiagonal.limitLength
  rw [show 2 * (N + 2) + natPay N = 2 * N + 4 + natPay N by ring]
  exact Gc_mono_right 7 _ 0 (OrdinaryDiagonal.level_le_limit _)

/-- **Sandwich with the paid correction.** `D(2N - 4) ≤ W_ω(N) ≤ D(2N + 4 + natPay N)`. -/
theorem nat_sandwich_pay (N : ℕ) :
    OrdinaryDiagonal.limitLength (2 * N - 4) ≤ natMaxLength N ∧
      natMaxLength N ≤ OrdinaryDiagonal.limitLength (2 * N + 4 + natPay N) :=
  ⟨(nat_sandwich N).2.1, (natMaxLength_le_residual N).trans (natResidualUpper_le_pay N)⟩

theorem natInput_le_pay (N : ℕ) : natInput N ≤ 2 * N + 4 + natPay N :=
  (nat_input_bounds N).2.1 _ (nat_sandwich_pay N).2

private theorem log_reserve_le (N : ℕ) :
    Nat.log 2 (7 * natReserve N + 1) + 1 + 1 ≤ 64 * (N + 2) ^ 2 + 165 := by
  let W := natClock N
  have h1 : 2 ^ (32 * (W + 2)) + 16 ≤ 2 ^ (32 * W + 65) := by
    have : 16 ≤ 2 ^ (32 * (W + 2)) :=
      (show 16 ≤ 2 ^ 4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show 32 * W + 65 = 32 * (W + 2) + 1 by ring, pow_succ]; omega
  have h2 : 7 * natReserve N + 1 < 2 ^ (64 * W + 163) := by
    have hr : natReserve N ≤ 2 ^ 30 * (2 ^ (32 * W + 65)) ^ 2 := by
      unfold natReserve OneLabel.reserve
      change 2 ^ 30 * (2 ^ (32 * (W + 2)) + 16) ^ 2 ≤ _
      gcongr
    have he : 2 ^ 30 * (2 ^ (32 * W + 65)) ^ 2 * 8 = 2 ^ (64 * W + 163) := by
      rw [← pow_mul, show (2:ℕ) ^ (64 * W + 163) = 2 ^ 30 * 2 ^ ((32 * W + 65) * 2) * 2 ^ 3 by
        rw [← pow_add, ← pow_add]; ring_nf]
      norm_num
    have : 1 ≤ 2 ^ 30 * (2 ^ (32 * W + 65)) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have := Nat.log_lt_of_lt_pow (by omega) h2
  dsimp [W, natClock] at this
  omega

private theorem log_bound_aux (e : ℕ) (he : 20 ≤ e) : 23520 * e + 294450 ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e h ih =>
    have : 23520 ≤ 2 ^ e :=
      (show 23520 ≤ 2 ^ 20 by norm_num).trans (Nat.pow_le_pow_right (by decide) h)
    rw [pow_succ]; omega

/-- The double-logarithmic padding of the reserve stays below `N` from `2^20` on. -/
theorem doubleLog_reserve_le {N : ℕ} (hN : 2 ^ 20 ≤ N) :
    FiniteLabel.doubleLogBudget (natReserve N) ≤ N := by
  let e := Nat.log 2 N
  have he : 20 ≤ e := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 hN
  have hNe : N < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hpe : 2 ^ e ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hsq : 64 * (N + 2) ^ 2 + 165 < 2 ^ (2 * e + 11) := by
    have h4 : N + 2 < 2 ^ (e + 2) := by rw [pow_succ]; omega
    have h5 : (N + 2) ^ 2 < (2 ^ (e + 2)) ^ 2 := Nat.pow_lt_pow_left h4 (by decide)
    have h6 : (2 ^ (e + 2)) ^ 2 = 2 ^ (2 * e + 4) := by rw [← pow_mul]; ring_nf
    have h7 : 2 ^ (2 * e + 11) = 2 ^ (2 * e + 4) * 128 := by
      rw [show 2 * e + 11 = 2 * e + 4 + 7 by ring, pow_add]; norm_num
    have : 4 ≤ 2 ^ (2 * e + 4) :=
      (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hl := Nat.log_mono_right (b := 2) (log_reserve_le N)
  have hl2 := Nat.log_lt_of_lt_pow (by omega) hsq
  have hd := FiniteLabel.doubleLogBudget_le (natReserve N)
  have := log_bound_aux e he
  omega

/-- **The correction is at most twice an inverse value of `D`.** From `N ≥ 2^20` on, every `y`
with `7N + 1 ≤ D(y)` gives `natPay N ≤ 2y + 4`, so `W_ω(N) ≤ D(2N + 2y + 8)`. -/
theorem natPay_le_inv {N y : ℕ} (hN : 2 ^ 20 ≤ N)
    (hy : 7 * N + 1 ≤ OrdinaryDiagonal.limitLength y) : natPay N ≤ 2 * y + 4 := by
  have hA := doubleLog_reserve_le hN
  rcases Nat.lt_or_ge N (y / 2 + 2) with h | h
  · exact (FiniteLabel.payment_le_doubleLogBudget _ _).trans (by omega)
  · let j := y / 2
    let A := FiniteLabel.doubleLogBudget (natReserve N)
    have hj : 7 * A + 1 ≤ FiniteLabel.hardy j y := by
      unfold FiniteLabel.hardy
      rw [← OrdinaryDiagonal.limitLength_eq_at_level (by omega)]
      dsimp [A]; omega
    have hl := FiniteLabel.hardy_lift_input j A y hj
    have hp := FiniteLabel.hardy_doubleLogBudget j (natReserve N)
    apply FiniteLabel.payment_le_of_le
    apply hp.trans ((Nat.le_add_left _ 1).trans (hl.trans ?_))
    unfold FiniteLabel.hardy
    apply (Gc_mono_x 7 0 (show 2 * (j + 2) + y ≤ 2 * y + 4 by omega) _).trans
    exact Gc_mono_right 7 _ 0 (levelBase_le_of_level_le (by omega) 0)

/-- **The input is `2N` plus twice an inverse value of `D`.** -/
theorem natInput_le_inv {N y : ℕ} (hN : 2 ^ 20 ≤ N)
    (hy : 7 * N + 1 ≤ OrdinaryDiagonal.limitLength y) : natInput N ≤ 2 * N + 2 * y + 8 :=
  (natInput_le_pay N).trans (by have := natPay_le_inv hN hy; omega)

end TreeLean.C.NatRes
