import TreeLean.C.NatComparison

/-!
# B2: the window width, explicitly

`windowWidth k C` counts the greedy terms of `D(2(k+2)+C)` at or above `levelBase (k+1) 0`.
The descent passes through that level ordinal exactly, so it splits into the window and a
descent below the level ordinal (`limitLength_split`). The existence proof of
`OrdinaryDiagonal.limitLength_fixed_window` bounds this count by `highPrefixBound C` once the
level is large (`windowWidth_le_highPrefixBound`); here the count itself is the explicit width.

The width governs the correction of the B2 upper bound on both sides:

* a window of at most `N²` steps at level `N` is too short: `D(2N+2+C) + N < natResidualUpper N`
  (`lt_natResidualUpper_of_width`);
* a window covering the clock reserve suffices: `natResidualUpper N ≤ D(2N+4+C)`
  (`natResidualUpper_le_of_width`).

The width is not expected to be bounded by `D(O(C))` (not proved here): the window keys
`(d, u, r)` of `level_window` are ordered lexicographically with `u, r` of any level, an order
type beyond `Λ`.

The maximal window `windowMax k C` (the longest controlled descent at offset `2(k+2)+C` that
stays at or above `levelBase (k+1) 0`) grows from level to level: a window of length `w` at
level `k` reappears two norm units and one level up, followed by a whole descent below the
level ordinal, so `w + hardy (k+1) (w/7) ≤ windowMax (k+1) (C+2)` (`windowMax_growth`). This
growth closes the gap between `N²` and the clock reserve: from `N ≥ 2^21` on,
`windowInverse N + 1 < natCorrection N ≤ windowInverse N + 6` (the left inequality needs
`windowInverse N ≥ 1`), where `windowInverse N` is the least `C` with
`N² < windowMax (N-1) C` (`natCorrection_pinned`).
-/

open Ordinal

namespace TreeLean.C.NatRes

noncomputable section

/-- Greedy steps taken from states strictly above `L`. -/
def highSteps (c x i : ℕ) (L β : Ordinal.{0}) : ℕ :=
  if h : β ≤ L then 0 else 1 + highSteps c x (i + 1) L (predTm (x + i / c) β).repr
termination_by β
decreasing_by exact (predTm_spec ((zero_le).trans_lt (not_le.1 h)) _).2.2.1

theorem highSteps_le {c x i : ℕ} {L β : Ordinal.{0}} (h : β ≤ L) : highSteps c x i L β = 0 := by
  rw [highSteps]; simp [h]

theorem highSteps_gt {c x i : ℕ} {L β : Ordinal.{0}} (h : L < β) :
    highSteps c x i L β = 1 + highSteps c x (i + 1) L (predTm (x + i / c) β).repr := by
  rw [highSteps]; simp [not_le.2 h]

/-- **The split at a term.** A greedy descent from at or above the value of a term within the
offset passes through that value exactly. -/
theorem Gc_split {c x : ℕ} {t : VT} (ht : NF t) (hx : ts t ≤ x) :
    ∀ (β : Ordinal.{0}) (i : ℕ), t.repr ≤ β →
      Gc c x i β = highSteps c x i t.repr β + Gc c x (i + highSteps c x i t.repr β) t.repr := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro i hβ
    rcases hβ.lt_or_eq with hlt | heq
    · have hpos : 0 < β := (zero_le).trans_lt hlt
      obtain ⟨-, -, hlt', hmax⟩ := predTm_spec hpos (x + i / c)
      have hge : t.repr ≤ (predTm (x + i / c) β).repr :=
        hmax t ht (hx.trans (Nat.le_add_right _ _)) hlt
      have h := ih _ hlt' (i + 1) hge
      rw [Gc_pos hpos.ne', highSteps_gt hlt, h]
      rw [show i + 1 + highSteps c x (i + 1) t.repr (predTm (x + i / c) β).repr =
        i + (1 + highSteps c x (i + 1) t.repr (predTm (x + i / c) β).repr) by ring]
      ring
    · subst heq
      rw [highSteps_le le_rfl]
      simp

/-- If the greedy term at position `n` is below the value of a term within the offset, at most
`n` steps start above that value. -/
theorem highSteps_le_of_getElem {c x : ℕ} {t : VT} (ht : NF t) (hx : ts t ≤ x) :
    ∀ (n i : ℕ) (β : Ordinal.{0}) (hn : n < (greedyC c x i β).length),
      ((greedyC c x i β)[n]'hn).repr < t.repr → highSteps c x i t.repr β ≤ n := by
  intro n
  induction n with
  | zero =>
    intro i β hn hlow
    by_cases hβ : β ≤ t.repr
    · rw [highSteps_le hβ]
    · have hlt := not_le.1 hβ
      have hpos : 0 < β := (zero_le).trans_lt hlt
      obtain ⟨-, -, -, hmax⟩ := predTm_spec hpos (x + i / c)
      have hge := hmax t ht (hx.trans (Nat.le_add_right _ _)) hlt
      simp only [greedyC_pos hpos.ne', List.getElem_cons_zero] at hlow
      exact absurd hge (not_le.2 hlow)
  | succ n ih =>
    intro i β hn hlow
    by_cases hβ : β ≤ t.repr
    · rw [highSteps_le hβ]; omega
    · have hlt := not_le.1 hβ
      have hpos : 0 < β := (zero_le).trans_lt hlt
      have hn' : n < (greedyC c x (i + 1) (predTm (x + i / c) β).repr).length := by
        have := hn; rw [greedyC_pos hpos.ne', List.length_cons] at this; omega
      have hlow' : ((greedyC c x (i + 1) (predTm (x + i / c) β).repr)[n]'hn').repr < t.repr := by
        simpa only [greedyC_pos hpos.ne', List.getElem_cons_succ] using hlow
      rw [highSteps_gt hlt]
      have := ih (i + 1) _ hn' hlow'
      omega

/-- **The window width**: greedy terms of `D(2(k+2)+C)` at or above `levelBase (k+1) 0`. -/
def windowWidth (k C : ℕ) : ℕ :=
  highSteps 7 (2 * (k + 2) + C) 0 (levelBase (k + 1) 0) OrdinaryDiagonal.limitOrdinal

/-- `D(2(k+2)+C)` is the window followed by a descent below `levelBase (k+1) 0`. -/
theorem limitLength_split (k C : ℕ) :
    OrdinaryDiagonal.limitLength (2 * (k + 2) + C) =
      windowWidth k C + Gc 7 (2 * (k + 2) + C) (windowWidth k C) (levelBase (k + 1) 0) := by
  have h := Gc_split (c := 7) (x := 2 * (k + 2) + C) (levelTerm_nf (k + 1))
    (by rw [levelTerm_norm]; omega) OrdinaryDiagonal.limitOrdinal 0
    (by rw [levelTerm_repr]; exact OrdinaryDiagonal.level_le_limit _)
  rw [levelTerm_repr, Nat.zero_add] at h
  exact h

theorem windowWidth_le_limitLength (k C : ℕ) :
    windowWidth k C ≤ OrdinaryDiagonal.limitLength (2 * (k + 2) + C) := by
  rw [limitLength_split]; omega

/-- **The existence bound of the window, recovered.** At a large level the width is at most
`highPrefixBound C`. -/
theorem windowWidth_le_highPrefixBound {k C : ℕ}
    (hroom : C + OrdinaryDiagonal.highPrefixBound C ≤ k + 1) :
    windowWidth k C ≤ OrdinaryDiagonal.highPrefixBound C := by
  let x := 2 * (k + 2) + C
  let B := OrdinaryDiagonal.highPrefixBound C
  obtain ⟨hlen, -, hc⟩ := greedyC_props 7 x OrdinaryDiagonal.limitOrdinal 0
  by_cases hB : B < (greedyC 7 x 0 OrdinaryDiagonal.limitOrdinal).length
  · have hlow := OrdinaryDiagonal.below_after_high_prefix hroom hc hB
    have := highSteps_le_of_getElem (c := 7) (x := x) (levelTerm_nf (k + 1))
      (by rw [levelTerm_norm]; omega) B 0 _ hB (by rw [levelTerm_repr]; exact hlow)
    rw [levelTerm_repr] at this
    exact this
  · have h := windowWidth_le_limitLength k C
    unfold OrdinaryDiagonal.limitLength at h
    rw [← hlen] at h
    exact h.trans (not_lt.1 hB)

/-- **A window covering the clock reserve suffices.** -/
theorem natResidualUpper_le_of_width {N C : ℕ} (h : 7 * natReserve N + 7 ≤ windowWidth N C) :
    natResidualUpper N ≤ OrdinaryDiagonal.limitLength (2 * N + 4 + C) := by
  let w := windowWidth N C
  let x := 2 * (N + 2) + C
  have hs := limitLength_split N C
  have ha := Gc_after (c := 7) (x := x) (i := 0) (L := w) (by decide) (levelBase (N + 1) 0)
  rw [Nat.zero_add] at ha
  have hm : FiniteLabel.hardy N (natReserve N) ≤ Gc 7 (x + w / 7) 0 (levelBase (N + 1) 0) := by
    unfold FiniteLabel.hardy
    exact Gc_mono_x 7 0 (by dsimp [w] at *; omega) _
  have hu := natResidualUpper_le_hardy N
  rw [show 2 * N + 4 + C = 2 * (N + 2) + C by ring, hs]
  dsimp [w, x] at *
  omega

/-- **A short window is too short.** If the window at level `N` (of `D(2N+2+C)`) has at most
`N²` steps and `C ≤ N²`, the residual bound exceeds `D(2N+2+C)` by more than `N`. -/
theorem lt_natResidualUpper_of_width {k C : ℕ} (hC : C ≤ (k + 1) ^ 2)
    (hw : windowWidth k C ≤ (k + 1) ^ 2) :
    OrdinaryDiagonal.limitLength (2 * (k + 2) + C) + (k + 1) < natResidualUpper (k + 1) := by
  let N := k + 1
  let b := windowWidth k C
  let x := 2 * (k + 2) + C
  have h1 : OrdinaryDiagonal.limitLength x ≤ b + Gc 7 (x + b) 0 (levelBase N 0) := by
    have hs := limitLength_split k C
    have hsh := Gc_shift (c := 7) (x := x) (i := 0) (k := b) (by decide) (levelBase (k + 1) 0)
    have hmi := Gc_mono_i 7 x (show b ≤ 0 + 7 * b by omega) (levelBase (k + 1) 0)
    dsimp [x, b, N] at *
    omega
  let W := natClock N
  obtain ⟨l, hc, hs, hlen⟩ := Gc_witness 7 (x + b) 0 (levelBase N 0)
  have hlow : levelBase N 0 < (FiniteLabel.cap N (N + 1)).repr :=
    (level_lt_cap N).trans_le (cap_mono_d N (N + 1))
  have hW : x + b + N + b + 2 * (N + 1) ≤ 8 * W := by
    dsimp [x, b, W, N, natClock] at *; nlinarith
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
      simp only [a, hi, hj, dite_true]
      apply (add_lt_add_iff_left _).2
      exact_mod_cast (show P - j.val < P - i.val by omega)
    · by_cases hi : i.val < P
      · simp only [a, hi, hj, dite_true, dite_false]
        exact (hs _ (List.getElem_mem _)).trans_le (le_add_right le_rfl)
      · simp only [a, hi, hj, dite_false]
        exact hc.2 (i.val - P) (j.val - P) (by omega) (by omega)
  have hbound (j : Fin (P + l.length)) : a j < (FiniteLabel.cap N (N + 1)).repr := by
    by_cases hj : j.val < P
    · simp only [a, hj, dite_true]
      have key : ∀ n : ℕ, levelBase N 0 + (n : Ordinal) < (FiniteLabel.cap N (N + 1)).repr := by
        intro n
        induction n with
        | zero => simpa using hlow
        | succ n ih =>
          rw [Nat.cast_succ, ← add_assoc]
          exact succ_lt_fix (FiniteLabel.cap_fix _ _) ih
      exact key _
    · simp only [a, hj, dite_false]; exact (hs _ (List.getElem_mem _)).trans hlow
  have hfam := OneLabel.family_le_Gf hform hd hbound
  unfold natResidualUpper
  dsimp only [W, P, N, x, b] at hfam h1 hlen ⊢
  omega

open Classical in
/-- The least correction `g` with `natResidualUpper N ≤ D(2N + g)`. -/
def natCorrection (N : ℕ) : ℕ :=
  Nat.find (⟨4 + natPay N, by simpa [Nat.add_assoc] using natResidualUpper_le_pay N⟩ :
    ∃ g, natResidualUpper N ≤ OrdinaryDiagonal.limitLength (2 * N + g))

theorem natCorrection_spec (N : ℕ) :
    natResidualUpper N ≤ OrdinaryDiagonal.limitLength (2 * N + natCorrection N) := by
  classical
  unfold natCorrection
  exact Nat.find_spec (p := fun g => natResidualUpper N ≤ OrdinaryDiagonal.limitLength (2 * N + g)) _

theorem natCorrection_le {N g : ℕ}
    (h : natResidualUpper N ≤ OrdinaryDiagonal.limitLength (2 * N + g)) : natCorrection N ≤ g := by
  classical
  unfold natCorrection
  exact Nat.find_min' _ h

/-- **The correction is pinned by the window width.** A window of `D(2N+4+C)` covering the
clock reserve gives `natCorrection N ≤ C + 4`; a window of `D(2N+2+C)` of at most `N²` steps
(with `C ≤ N²`) gives `C + 2 < natCorrection N`. -/
theorem natCorrection_window (N C : ℕ) :
    (7 * natReserve N + 7 ≤ windowWidth N C → natCorrection N ≤ C + 4) ∧
      (1 ≤ N → C ≤ N ^ 2 → windowWidth (N - 1) C ≤ N ^ 2 → C + 2 < natCorrection N) := by
  refine ⟨fun h => natCorrection_le (by
    simpa [Nat.add_assoc, Nat.add_comm 4 C] using natResidualUpper_le_of_width h), ?_⟩
  intro hN hC hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [Nat.add_sub_cancel] at hw
  have hlt := lt_natResidualUpper_of_width hC hw
  by_contra! hle
  have hm := OrdinaryDiagonal.limitLength_mono
    (show 2 * (k + 1) + natCorrection (k + 1) ≤ 2 * (k + 2) + C by omega)
  have := natCorrection_spec (k + 1)
  omega

/-! ## The maximal window and its growth

`windowMax k C` is the longest descent at offset `2(k+2)+C` with every term at or above
`levelBase (k+1) 0`. It bounds the greedy window (`windowWidth_le_windowMax`) and serves the
upper side just as well (`natResidualUpper_le_of_windowMax`). Two levels up and two norm units
more, a window can be replayed and followed by a whole descent below the level ordinal
(`windowMax_growth`). With these, the correction lies within five values of the inverse of the
maximal window at `N²` (`natCorrection_pinned`). -/

theorem ctrlFrom_take {c x i : ℕ} {l : List VT} (hl : CtrlFrom c x i l) (n : ℕ) :
    CtrlFrom c x i (l.take n) := by
  refine ⟨fun j hj => ?_, fun j k hjk hk => ?_⟩
  · simp only [List.length_take] at hj
    simpa only [List.getElem_take] using hl.1 j (by omega)
  · simp only [List.length_take] at hk
    simpa only [List.getElem_take] using hl.2 j k hjk (by omega)

theorem nf_lt_limit {t : VT} (ht : NF t) : t.repr < OrdinaryDiagonal.limitOrdinal :=
  (OrdinaryDiagonal.repr_lt_level_of_small (ts t) ht (by omega)).trans_le
    (OrdinaryDiagonal.level_le_limit _)

/-- The window lengths at level `k` with spare norm `C`. -/
def windowSet (k C : ℕ) : Set ℕ :=
  {n | ∃ l : List VT, CtrlFrom 7 (2 * (k + 2) + C) 0 l ∧
    (∀ u ∈ l, levelBase (k + 1) 0 ≤ u.repr) ∧ l.length = n}

theorem windowSet_bdd (k C : ℕ) : BddAbove (windowSet k C) := by
  refine ⟨OrdinaryDiagonal.limitLength (2 * (k + 2) + C), ?_⟩
  rintro n ⟨l, hc, -, rfl⟩
  exact Gc_ge_of_ctrlFrom hc (fun u hu => nf_lt_limit (ctrlFrom_NF_mem hc hu))

theorem windowSet_nonempty (k C : ℕ) : (windowSet k C).Nonempty :=
  ⟨0, [], ⟨fun j hj => by simp at hj, fun j k _ hk => by simp at hk⟩, by simp, rfl⟩

/-- **The maximal window.** -/
def windowMax (k C : ℕ) : ℕ := sSup (windowSet k C)

theorem le_windowMax {k C : ℕ} {l : List VT} (hc : CtrlFrom 7 (2 * (k + 2) + C) 0 l)
    (hh : ∀ u ∈ l, levelBase (k + 1) 0 ≤ u.repr) : l.length ≤ windowMax k C :=
  le_csSup (windowSet_bdd k C) ⟨l, hc, hh, rfl⟩

theorem windowMax_mem (k C : ℕ) : windowMax k C ∈ windowSet k C :=
  Nat.sSup_mem (windowSet_nonempty k C) (windowSet_bdd k C)

/-- The first `highSteps` greedy terms lie at or above the value of the term. -/
theorem le_getElem_of_lt_highSteps {c x : ℕ} {t : VT} (ht : NF t) (hx : ts t ≤ x) :
    ∀ (j i : ℕ) (β : Ordinal.{0}) (hj : j < (greedyC c x i β).length),
      j < highSteps c x i t.repr β → t.repr ≤ ((greedyC c x i β)[j]'hj).repr := by
  intro j
  induction j with
  | zero =>
    intro i β hj hlt
    by_cases hβ : β ≤ t.repr
    · rw [highSteps_le hβ] at hlt; omega
    · have hβ' := not_le.1 hβ
      have hpos : 0 < β := (zero_le).trans_lt hβ'
      obtain ⟨-, -, -, hmax⟩ := predTm_spec hpos (x + i / c)
      simpa only [greedyC_pos hpos.ne', List.getElem_cons_zero] using
        hmax t ht (hx.trans (Nat.le_add_right _ _)) hβ'
  | succ j ih =>
    intro i β hj hlt
    by_cases hβ : β ≤ t.repr
    · rw [highSteps_le hβ] at hlt; omega
    · have hβ' := not_le.1 hβ
      have hpos : 0 < β := (zero_le).trans_lt hβ'
      rw [highSteps_gt hβ'] at hlt
      have hj' : j < (greedyC c x (i + 1) (predTm (x + i / c) β).repr).length := by
        have := hj; rw [greedyC_pos hpos.ne', List.length_cons] at this; omega
      simpa only [greedyC_pos hpos.ne', List.getElem_cons_succ] using ih (i + 1) _ hj' (by omega)

theorem windowWidth_le_windowMax (k C : ℕ) : windowWidth k C ≤ windowMax k C := by
  let x := 2 * (k + 2) + C
  let g := greedyC 7 x 0 OrdinaryDiagonal.limitOrdinal
  obtain ⟨hlen, -, hc⟩ := greedyC_props 7 x OrdinaryDiagonal.limitOrdinal 0
  have hle : windowWidth k C ≤ g.length := by
    have := windowWidth_le_limitLength k C
    unfold OrdinaryDiagonal.limitLength at this
    dsimp [g]; rw [hlen]; exact this
  have h := le_windowMax (k := k) (C := C) (l := g.take (windowWidth k C)) (ctrlFrom_take hc _) (by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    simp only [List.length_take] at hj
    simp only [List.getElem_take]
    have hj2 := Nat.lt_min.1 hj
    have := le_getElem_of_lt_highSteps (c := 7) (x := x) (levelTerm_nf (k + 1))
      (by rw [levelTerm_norm]; omega) j 0 OrdinaryDiagonal.limitOrdinal hj2.2
      (by rw [levelTerm_repr]; exact hj2.1)
    rwa [levelTerm_repr] at this)
  simp only [List.length_take] at h
  omega

/-- **A maximal window covering the clock reserve suffices.** -/
theorem natResidualUpper_le_of_windowMax {N C : ℕ} (h : 7 * natReserve N + 7 ≤ windowMax N C) :
    natResidualUpper N ≤ OrdinaryDiagonal.limitLength (2 * N + 4 + C) := by
  let x := 2 * (N + 2) + C
  let w := windowMax N C
  let L := levelBase (N + 1) 0
  have hw : 7 * natReserve N + 7 ≤ w := h
  obtain ⟨l, hc, hh, hl⟩ := windowMax_mem N C
  change l.length = w at hl
  let d := l.take (w - 1)
  let g := greedyC 7 x w L
  obtain ⟨hglen, hgb, hgc⟩ := greedyC_props 7 x L w
  have hd : CtrlFrom 7 x 0 d := ctrlFrom_take hc _
  have hdlen : d.length = w - 1 := by simp [d, hl]
  have hdgt : ∀ u ∈ d, L < u.repr := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    rw [hdlen] at hj
    simp only [d, List.getElem_take]
    have hlast := hh _ (List.getElem_mem (l := l) (n := w - 1) (by omega))
    exact hlast.trans_lt (hc.2 j (w - 1) hj (by omega))
  have hs : CtrlFrom 7 x (0 + d.length) [levelTerm (N + 1)] :=
    ⟨fun j hj => by
      simp only [List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      exact ⟨levelTerm_nf _, by simp only [List.getElem_singleton]; rw [levelTerm_norm]; omega⟩,
     fun j k hjk hk => by simp only [List.length_singleton] at hk; omega⟩
  have h1 := ctrlFrom_append hd hs (fun u hu v hv => by
    simp only [List.mem_singleton] at hv; subst hv; rw [levelTerm_repr]; exact hdgt u hu)
  have hg' : CtrlFrom 7 x (0 + (d ++ [levelTerm (N + 1)]).length) g := by
    rw [List.length_append, hdlen, List.length_singleton, show 0 + (w - 1 + 1) = w by omega]
    exact hgc
  have h2 := ctrlFrom_append h1 hg' (fun u hu v hv => by
    have hv' := hgb v hv
    rcases List.mem_append.1 hu with hu | hu
    · exact hv'.trans (hdgt u hu)
    · simp only [List.mem_singleton] at hu; subst hu; rw [levelTerm_repr]; exact hv')
  have hlen := Gc_ge_of_ctrlFrom h2 (fun u hu => nf_lt_limit (ctrlFrom_NF_mem h2 hu))
  simp only [List.length_append, hdlen, List.length_singleton] at hlen
  have ha := Gc_after (c := 7) (x := x) (i := 0) (L := w) (by decide) L
  rw [Nat.zero_add] at ha
  have hm : FiniteLabel.hardy N (natReserve N) ≤ Gc 7 (x + w / 7) 0 L := by
    unfold FiniteLabel.hardy
    exact Gc_mono_x 7 0 (by omega) _
  have hu := natResidualUpper_le_hardy N
  have hgl : g.length = Gc 7 x w L := hglen
  rw [show 2 * N + 4 + C = 2 * (N + 2) + C by ring]
  change natResidualUpper N ≤ Gc 7 x 0 OrdinaryDiagonal.limitOrdinal
  omega

/-! ### Lifting a window by two levels -/

theorem lev_lt_of_lex {m d e : ℕ} {u v r s : Ordinal.{0}} (hu : u < levelBase (m + 1) 0)
    (hr : r < levelBase (m + 1) 0) (h : d < e ∨ (d = e ∧ (u < v ∨ (u = v ∧ r < s)))) :
    levelBase (m + 1 + d) u + r < levelBase (m + 1 + e) v + s := by
  have hbase : levelBase (m + 1) 0 ≤ levelBase (m + 1 + e) v :=
    (levelBase_zero_le (by omega)).trans ((nf_levelBase _).1.strictMono.monotone zero_le)
  have add_lt (hmain : levelBase (m + 1 + d) u < levelBase (m + 1 + e) v) :
      levelBase (m + 1 + d) u + r < levelBase (m + 1 + e) v + s := by
    apply lt_of_lt_of_le _ (le_add_right le_rfl)
    have htail := hr.trans_le hbase
    obtain ⟨z, hz⟩ := levelBase_opow (m + 1 + e) v
    rw [hz] at hmain htail ⊢
    exact isPrincipal_add_omega0_opow z hmain htail
  rcases h with hd | ⟨rfl, huv | ⟨rfl, hrs⟩⟩
  · apply add_lt
    have hfix : levelBase (m + 1 + d) (levelBase (m + 1 + e) v) = levelBase (m + 1 + e) v :=
      lift_fix_of_lt (by omega) v 0
    exact ((nf_levelBase _).1.strictMono (hu.trans_le hbase)).trans_eq hfix
  · exact add_lt ((nf_levelBase _).1.strictMono huv)
  · exact (add_lt_add_iff_left _).mpr hrs

theorem lex_of_lev_lt {m d e : ℕ} {u v r s : Ordinal.{0}} (hu : u < levelBase (m + 1) 0)
    (hr : r < levelBase (m + 1) 0) (hv : v < levelBase (m + 1) 0) (hs : s < levelBase (m + 1) 0)
    (h : levelBase (m + 1 + d) u + r < levelBase (m + 1 + e) v + s) :
    d < e ∨ (d = e ∧ (u < v ∨ (u = v ∧ r < s))) := by
  by_contra hn
  have hrev : e < d ∨ (e = d ∧ (v < u ∨ (v = u ∧ s ≤ r))) := by
    rcases lt_trichotomy d e with h1 | rfl | h1
    · exact absurd (Or.inl h1) hn
    · rcases lt_trichotomy u v with h2 | rfl | h2
      · exact absurd (Or.inr ⟨rfl, Or.inl h2⟩) hn
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, not_lt.1 (fun h3 => hn (Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩))⟩⟩
      · exact Or.inr ⟨rfl, Or.inl h2⟩
    · exact Or.inl h1
  rcases hrev with h1 | ⟨rfl, h2 | ⟨rfl, h3⟩⟩
  · exact (lev_lt_of_lex hv hs (Or.inl h1)).asymm h
  · exact (lev_lt_of_lex hv hs (Or.inr ⟨rfl, Or.inl h2⟩)).asymm h
  · exact (not_lt.2 h3) ((add_lt_add_iff_left _).1 h)

open Classical in
/-- The lifted term `levelBase (m+1+d) u + r`. -/
def liftTerm (m d : ℕ) (u r : VT) : VT :=
  if r = VT.zero then VT.phi (m + 1 + d) [] u else VT.add (VT.phi (m + 1 + d) [] u) r

theorem liftTerm_spec {m d : ℕ} {u r : VT} (hu : NF u) (hr : NF r)
    (hul : u.repr < levelBase (m + 1) 0) (hrl : r.repr < levelBase (m + 1) 0) :
    NF (liftTerm m d u r) ∧ (liftTerm m d u r).repr = levelBase (m + 1 + d) u.repr + r.repr ∧
      ts (liftTerm m d u r) = 2 * (m + 2) + 2 * d + 2 * ts u + ts r := by
  have hP : (VT.phi (m + 1 + d) [] u).repr = levelBase (m + 1 + d) u.repr := by
    simp [repr_phi, Phi]
  have hbig : levelBase (m + 1) 0 ≤ levelBase (m + 1 + d) u.repr :=
    (levelBase_zero_le (by omega)).trans ((nf_levelBase _).1.strictMono.monotone zero_le)
  have hPnf : NF (VT.phi (m + 1 + d) [] u) := by
    rw [NF_phi_iff]
    refine ⟨by simp, hu, ?_, by simp⟩
    rw [hP]; exact hul.trans_le hbig
  have hPts : ts (VT.phi (m + 1 + d) [] u) = 2 * (m + 2) + 2 * d + 2 * ts u := by
    simp [ts_phi]; ring
  unfold liftTerm
  by_cases hz : r = VT.zero
  · subst hz
    rw [if_pos rfl]
    refine ⟨hPnf, by rw [hP, repr_zero, add_zero], by rw [hPts, show ts VT.zero = 0 by rw [ts]]; omega⟩
  · rw [if_neg hz]
    refine ⟨(NF_add_iff _ _).2 ⟨rfl, hPnf, hr, hz, ?_⟩, by rw [repr_add, hP], by
      rw [ts_add, hPts]⟩
    rw [hP]; exact ((lead_le r).trans_lt hrl).le.trans hbig

/-- **Lift.** A short window at level `k` reappears two levels up, at four more norm units. -/
theorem window_lift {k C : ℕ} {l : List VT} (hc : CtrlFrom 7 (2 * (k + 2) + C) 0 l)
    (hh : ∀ u ∈ l, levelBase (k + 1) 0 ≤ u.repr) (hroom : 7 * C + l.length + 7 ≤ 7 * (k + 2)) :
    ∃ l' : List VT, CtrlFrom 7 (2 * (k + 4) + C) 0 l' ∧ l'.length = l.length ∧
      ∀ u ∈ l', levelBase (k + 3) 0 ≤ u.repr := by
  have hw (j : Fin l.length) := OrdinaryDiagonal.level_window k (l[j.val]) (hc.1 j.val j.isLt).1
    (hh _ (List.getElem_mem _)) (by
      have := (hc.1 j.val j.isLt).2
      have : j.val < l.length := j.isLt
      omega)
  choose d u r hu hr hul hrl hv hs using hw
  have hul' (j) : (u j).repr < levelBase (k + 2 + 1) 0 :=
    (hul j).trans_le (levelBase_zero_le (by omega))
  have hrl' (j) : (r j).repr < levelBase (k + 2 + 1) 0 :=
    (hrl j).trans_le (levelBase_zero_le (by omega))
  let f (j : Fin l.length) : VT := liftTerm (k + 2) (d j) (u j) (r j)
  have hf (j) := liftTerm_spec (d := d j) (hu j) (hr j) (hul' j) (hrl' j)
  refine ⟨List.ofFn f, ⟨fun j hj => ?_, fun i j hij hj => ?_⟩, by simp, ?_⟩
  · simp only [List.length_ofFn] at hj
    simp only [List.getElem_ofFn]
    refine ⟨(hf ⟨j, hj⟩).1, ?_⟩
    rw [(hf ⟨j, hj⟩).2.2]
    have h1 := (hc.1 j hj).2
    rw [hs ⟨j, hj⟩] at h1
    omega
  · simp only [List.length_ofFn] at hj
    simp only [List.getElem_ofFn]
    rw [(hf _).2.1, (hf _).2.1]
    have hlt := hc.2 i j hij hj
    rw [hv ⟨j, hj⟩, hv ⟨i, hij.trans hj⟩] at hlt
    have hlex := lex_of_lev_lt (m := k) (hul _) (hrl _) (hul _) (hrl _) hlt
    have := lev_lt_of_lex (m := k + 2) (hul' ⟨j, hj⟩) (hrl' ⟨j, hj⟩) hlex
    simpa only [show k + 2 + 1 = k + 3 by ring] using this
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    rw [(hf j).2.1]
    exact ((levelBase_zero_le (by omega)).trans
      ((nf_levelBase _).1.strictMono.monotone zero_le)).trans (le_add_right le_rfl)

/-- **Growth of the window.** A window of length `w` at level `k` (short enough to be read by
`level_window`) gives, two norm units and one level up, a window of length
`w + hardy (k+1) (w/7)`: the lifted window, then the whole descent below the level ordinal
under it as a prefix. -/
theorem windowMax_growth {k C w : ℕ} (hw : w ≤ windowMax k C) (hroom : 7 * C + w + 7 ≤ 7 * (k + 2)) :
    w + FiniteLabel.hardy (k + 1) (w / 7) ≤ windowMax (k + 1) (C + 2) := by
  obtain ⟨l, hc, hh, hl⟩ := windowMax_mem k C
  have hlw : (l.take w).length = w := by simp; omega
  obtain ⟨l', hc', hlen', hh'⟩ := window_lift (ctrlFrom_take hc w)
    (fun u hu => hh u (List.mem_of_mem_take hu)) (by rw [hlw]; exact hroom)
  rw [hlw] at hlen'
  let p := levelTerm (k + 2)
  let L := levelBase (k + 2) 0
  let g := greedyC 7 (C + 2) w L
  obtain ⟨hglen, hgb, hgc⟩ := greedyC_props 7 (C + 2) L w
  have hpL : p.repr = L := levelTerm_repr _
  have hgm := ctrlFrom_pre (levelTerm_nf (k + 2)) rfl hgc (fun u hu =>
    (lead_le u).trans ((hgb u hu).le.trans hpL.ge))
  have hnorm : C + 2 + ts p = 2 * (k + 4) + C := by
    simp only [p, levelTerm_norm]; ring
  rw [hnorm] at hgm
  have hgm' : CtrlFrom 7 (2 * (k + 4) + C) (0 + l'.length) (g.map (pre p)) := by
    rw [hlen', Nat.zero_add]; exact hgm
  have hbelow : ∀ v ∈ g.map (pre p), v.repr < levelBase (k + 3) 0 := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
    rw [repr_pre, hpL]
    have h1 : L < levelBase (k + 3) 0 := levelBase_lt_succ (k + 2)
    obtain ⟨z, hz⟩ := levelBase_opow (k + 3) 0
    rw [hz] at h1 ⊢
    exact isPrincipal_add_omega0_opow z h1 ((hgb s hs).trans h1)
  have hall := ctrlFrom_append hc' hgm' (fun u hu v hv => (hbelow v hv).trans_le (hh' u hu))
  have hge := le_windowMax (k := k + 1) (C := C + 2) (l := l' ++ g.map (pre p))
    (by rw [show 2 * (k + 1 + 2) + (C + 2) = 2 * (k + 4) + C by ring]; exact hall) (by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact (levelBase_zero_le (by omega)).trans (hh' v hv)
      · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hv
        rw [repr_pre, hpL]; exact le_add_right le_rfl)
  simp only [List.length_append, List.length_map, hlen'] at hge
  have ha := Gc_after (c := 7) (x := C + 2) (i := 0) (L := w) (by decide) L
  rw [Nat.zero_add] at ha
  have hm : FiniteLabel.hardy (k + 1) (w / 7) ≤ Gc 7 (C + 2 + w / 7) 0 L := by
    unfold FiniteLabel.hardy
    exact Gc_mono_x 7 0 (by omega) _
  have hgl : g.length = Gc 7 (C + 2) w L := hglen
  omega

/-- The window holds a whole descent below the level ordinal. -/
theorem hardy_le_windowMax (k C : ℕ) : FiniteLabel.hardy k C ≤ windowMax k C := by
  let p := levelTerm (k + 1)
  let L := levelBase (k + 1) 0
  obtain ⟨hglen, hgb, hgc⟩ := greedyC_props 7 C L 0
  have hpL : p.repr = L := levelTerm_repr _
  have hgm := ctrlFrom_pre (levelTerm_nf (k + 1)) rfl hgc (fun u hu =>
    (lead_le u).trans ((hgb u hu).le.trans hpL.ge))
  have hnorm : C + ts p = 2 * (k + 2) + C := by simp only [p, levelTerm_norm]; ring
  rw [hnorm] at hgm
  have := le_windowMax hgm (by
    intro v hv
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hv
    rw [repr_pre, hpL]; exact le_add_right le_rfl)
  rw [List.length_map, hglen] at this
  exact this

/-! ## The correction within five of the window inverse -/

private theorem log_reserve_succ_le (N : ℕ) :
    Nat.log 2 (7 * (natReserve N + 1) + 1) + 1 + 1 ≤ 64 * (N + 2) ^ 2 + 165 := by
  let W := natClock N
  have h1 : 2 ^ (32 * (W + 2)) + 16 ≤ 2 ^ (32 * W + 65) := by
    have : 16 ≤ 2 ^ (32 * (W + 2)) :=
      (show 16 ≤ 2 ^ 4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show 32 * W + 65 = 32 * (W + 2) + 1 by ring, pow_succ]; omega
  have h2 : 7 * (natReserve N + 1) + 1 < 2 ^ (64 * W + 163) := by
    have hr : natReserve N ≤ 2 ^ 30 * (2 ^ (32 * W + 65)) ^ 2 := by
      unfold natReserve OneLabel.reserve
      change 2 ^ 30 * (2 ^ (32 * (W + 2)) + 16) ^ 2 ≤ _
      gcongr
    have he : 2 ^ 30 * (2 ^ (32 * W + 65)) ^ 2 * 8 = 2 ^ (64 * W + 163) := by
      rw [← pow_mul, show (2:ℕ) ^ (64 * W + 163) = 2 ^ 30 * 2 ^ ((32 * W + 65) * 2) * 2 ^ 3 by
        rw [← pow_add, ← pow_add]; ring_nf]
      norm_num
    have : 2 ^ 30 ≤ 2 ^ 30 * (2 ^ (32 * W + 65)) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have : (16 : ℕ) ≤ 2 ^ 30 := by norm_num
    omega
  have := Nat.log_lt_of_lt_pow (by omega) h2
  dsimp [W, natClock] at this
  omega

private theorem pin_bound_aux (e : ℕ) (he : 21 ≤ e) : 35280 * e + 471300 ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e h ih =>
    have : 35280 ≤ 2 ^ e :=
      (show 35280 ≤ 2 ^ 21 by norm_num).trans (Nat.pow_le_pow_right (by decide) h)
    rw [pow_succ]; omega

/-- From `N ≥ 2^21` on, both paddings fit together below `N`. -/
theorem doubleLog_pin_le {N : ℕ} (hN : 2 ^ 21 ≤ N) :
    FiniteLabel.doubleLogBudget (N ^ 2) + FiniteLabel.doubleLogBudget (natReserve N + 1) ≤ N := by
  let e := Nat.log 2 N
  have he : 21 ≤ e := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 hN
  have hNe : N < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hpe : 2 ^ e ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hb := pin_bound_aux e he
  have hpe1 : 2 ^ (e + 1) = 2 ^ e * 2 := pow_succ 2 e
  -- the square
  have hsq1 : 7 * N ^ 2 + 1 < 2 ^ (2 * e + 5) := by
    have h5 : N ^ 2 < (2 ^ (e + 1)) ^ 2 := Nat.pow_lt_pow_left hNe (by decide)
    have h6 : (2 ^ (e + 1)) ^ 2 = 2 ^ (2 * e + 2) := by rw [← pow_mul]; ring_nf
    have h7 : 2 ^ (2 * e + 5) = 2 ^ (2 * e + 2) * 8 := by
      rw [show 2 * e + 5 = 2 * e + 2 + 3 by ring, pow_add]; norm_num
    omega
  have hl1 : Nat.log 2 (7 * N ^ 2 + 1) < 2 * e + 5 := Nat.log_lt_of_lt_pow (by omega) hsq1
  have hl1' : Nat.log 2 (7 * N ^ 2 + 1) + 1 + 1 < 2 ^ (e + 1) := by omega
  have hl1'' := Nat.log_lt_of_lt_pow (by omega) hl1'
  have hd1 := FiniteLabel.doubleLogBudget_le (N ^ 2)
  -- the reserve
  have hsq : 64 * (N + 2) ^ 2 + 165 < 2 ^ (2 * e + 11) := by
    have h4 : N + 2 < 2 ^ (e + 2) := by rw [pow_succ]; omega
    have h5 : (N + 2) ^ 2 < (2 ^ (e + 2)) ^ 2 := Nat.pow_lt_pow_left h4 (by decide)
    have h6 : (2 ^ (e + 2)) ^ 2 = 2 ^ (2 * e + 4) := by rw [← pow_mul]; ring_nf
    have h7 : 2 ^ (2 * e + 11) = 2 ^ (2 * e + 4) * 128 := by
      rw [show 2 * e + 11 = 2 * e + 4 + 7 by ring, pow_add]; norm_num
    have : 4 ≤ 2 ^ (2 * e + 4) :=
      (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hl := Nat.log_mono_right (b := 2) (log_reserve_succ_le N)
  have hl2 := Nat.log_lt_of_lt_pow (by omega) hsq
  have hd2 := FiniteLabel.doubleLogBudget_le (natReserve N + 1)
  omega

theorem windowInverse_exists (N : ℕ) : ∃ C, N ^ 2 < windowMax (N - 1) C :=
  ⟨FiniteLabel.doubleLogBudget (N ^ 2), by
    have := FiniteLabel.hardy_doubleLogBudget (N - 1) (N ^ 2)
    have := hardy_le_windowMax (N - 1) (FiniteLabel.doubleLogBudget (N ^ 2))
    omega⟩

open Classical in
/-- The inverse of the maximal window at `N²`: the least `C` whose window at level `N-1`
exceeds `N²` steps. -/
def windowInverse (N : ℕ) : ℕ := Nat.find (windowInverse_exists N)

theorem windowInverse_spec (N : ℕ) : N ^ 2 < windowMax (N - 1) (windowInverse N) := by
  classical
  unfold windowInverse; exact Nat.find_spec (windowInverse_exists N)

theorem windowInverse_min {N C : ℕ} (h : C < windowInverse N) : windowMax (N - 1) C ≤ N ^ 2 := by
  classical
  unfold windowInverse at h
  exact not_lt.1 (Nat.find_min (windowInverse_exists N) h)

theorem windowInverse_le (N : ℕ) :
    windowInverse N ≤ FiniteLabel.doubleLogBudget (N ^ 2) := by
  classical
  unfold windowInverse
  exact Nat.find_min' _ (by
    have := FiniteLabel.hardy_doubleLogBudget (N - 1) (N ^ 2)
    have := hardy_le_windowMax (N - 1) (FiniteLabel.doubleLogBudget (N ^ 2))
    omega)

/-- **The correction is pinned to the window inverse.** From `N ≥ 2^21` on, with
`C₀ = windowInverse N` (the least `C` whose maximal window at level `N-1` exceeds `N²`):
`natCorrection N ≤ C₀ + 6`, and `C₀ + 1 < natCorrection N` once `C₀ ≥ 1`. So the correction
of `W_ω(N) ≤ D(2N + g)` lies within five values of the window inverse. -/
theorem natCorrection_pinned {N : ℕ} (hN : 2 ^ 21 ≤ N) :
    natCorrection N ≤ windowInverse N + 6 ∧
      (1 ≤ windowInverse N → windowInverse N + 1 < natCorrection N) := by
  have hpin := doubleLog_pin_le hN
  have hC0 := windowInverse_le N
  have hspec := windowInverse_spec N
  have hN2 : 7 * N ≤ N ^ 2 := by nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hspec
  refine ⟨?_, ?_⟩
  · have hg := windowMax_growth (k := k) (C := windowInverse (k + 1))
      (w := 7 * FiniteLabel.doubleLogBudget (natReserve (k + 1) + 1)) (by omega) (by omega)
    rw [show 7 * FiniteLabel.doubleLogBudget (natReserve (k + 1) + 1) / 7 =
      FiniteLabel.doubleLogBudget (natReserve (k + 1) + 1) by omega] at hg
    have hh := FiniteLabel.hardy_doubleLogBudget (k + 1) (natReserve (k + 1) + 1)
    have hu := natResidualUpper_le_of_windowMax (N := k + 1) (C := windowInverse (k + 1) + 2)
      (by omega)
    exact natCorrection_le (hu.trans (OrdinaryDiagonal.limitLength_mono (by omega)))
  · intro h1
    have hm := windowInverse_min (N := k + 1) (C := windowInverse (k + 1) - 1) (by omega)
    simp only [Nat.add_sub_cancel] at hm
    have hw := (windowWidth_le_windowMax k _).trans hm
    have := (natCorrection_window (k + 1) (windowInverse (k + 1) - 1)).2 (by omega) (by omega)
      (by simpa using hw)
    omega

end

end TreeLean.C.NatRes
