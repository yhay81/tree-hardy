import TreeLean.C.FiniteLabelSlopeOne
import TreeLean.C.FiniteLabelLogStar
import TreeLean.Proof.Code3
import TreeLean.Proof.Copies

/-!
# The exact Hardy slope for at least two labels

For `k + 1 ≥ 2` labels the maximum bad length at offset `N` satisfies

  `hardy k ((k+3)(N − 6k − 15)) ≤ m ≤ hardy k ((k+3)(N+8) + (k+3)·⌊log* N / 2⌋ + C)`,

so the Hardy input is `(k+3)·N` up to a correction of order `log* N`: the slope is exactly
`k + 3`, the norm slope of the caps `φ_k(1,0^d)` (`hardy_le_maximum_exact`,
`maximum_input_lower_exact`; the upper half is `residualUpper_le_logStar_large`).

The lower half codes the greedy descent below `ϑ(Ω^ω·(k+1))` of budget `x = (k+3)(d+3)` with the
code `E3` of `Proof/Code3.lean`.

* A term at or above the cap `φ_k(1,0^e)` has gain at least `(k+2)(e+3) − 1`
  (`below_cap_of_gain`), so its code has at most `ts + 2 − (k+2)(e+3)` vertices.
* The greedy descent visits every normal form of norm at most `x` (`greedyC_visits`). Between
  the caps of arity `e+2` and `e+1` it visits the `⌊(k+3)(d−e)/2⌋` successors of the smaller
  cap, so the cap of arity `d−j+1` sits at position at least `posB k j ≈ (k+3) j²/4`
  (`pos_cap`).
* At position `i` the allowance `N + i + 1` therefore covers the code: early terms lie above a
  large cap and are cheap, late terms have used up the quadratic lead.
-/

open Ordinal

namespace TreeLean.C.FiniteLabel

open TreeLean VT

noncomputable section

/-! ## Gain above the caps -/

/-- Below the next level, a term whose gain is below that of the cap `φ_k(1,0^d)` lies below
the cap. -/
theorem below_cap_of_gain (k d : ℕ) (hk : k ≠ 0) (t : VT) (ht : NF t)
    (hS : t.repr < levelBase (k+1) 0) (h : gain t + 1 < (k+2)*(d+3)) :
    t.repr < (cap k d).repr := by
  induction t using VT.ind with
  | hz => rw [repr_zero]; exact cap_pos _ _
  | ha p r ihp ihr =>
    obtain ⟨_,hp,hr,_,_⟩ := (NF_add_iff ..).1 ht
    rw [gain_add] at h
    rw [repr_add] at hS ⊢
    have hp' := ihp hp ((le_add_right le_rfl).trans_lt hS) (by omega)
    have hr' := ihr hr ((le_add_left le_rfl).trans_lt hS) (by omega)
    rw [← cap_fix k d] at hp' hr' ⊢
    exact isPrincipal_add_omega0_opow _ hp' hr'
  | hp l A g ihA ihg =>
    have hl := ((levOK_phi_iff k l A g).1 (levOK_of_repr_lt k _ ht hS)).1
    obtain ⟨ha,hg,hgv,hhead⟩ := (NF_phi_iff ..).1 ht
    have hgain := gain_phi l A g
    have hA : ∀ v ∈ A.map VT.repr, v < (cap k d).repr := by
      intro v hv
      obtain ⟨a,hm,rfl⟩ := List.mem_map.1 hv
      have := le_sum_of_mem (List.mem_map_of_mem (f := gain) hm)
      exact ihA a hm (ha a hm).1 ((ha a hm).2.trans hS) (by omega)
    have hG : g.repr < (cap k d).repr := ihg hg (hgv.trans hS) (by omega)
    rw [repr_phi]
    rcases hl.lt_or_eq with hlt | rfl
    · exact Phi_lt_of_fp _ (nf_levelBase l) (by rw [cap_repr]; exact lift_fix_Phi hlt _ _ _) hA hG
    · apply phi_lt_cap _ _ hA hG
      rw [List.length_map]
      cases A with
      | nil => simp
      | cons a as =>
        have hg2 := gain_phi_pos (ℓ := l) (args := a :: as) (γ := g) hk (by simp)
        simp only [List.length_cons] at hg2 ⊢
        by_contra! hc
        have := Nat.mul_le_mul_right (l+2) (show d+3 ≤ as.length+1+2 by omega)
        rw [Nat.mul_comm (d+3)] at this
        omega

/-! ## The greedy descent visits every candidate -/

/-- Every normal form of norm at most `x` below the start is a term of the greedy descent. -/
theorem greedyC_visits (x : ℕ) : ∀ (β : Ordinal.{0}) (i : ℕ) (v : VT), NF v → ts v ≤ x →
    v.repr < β → ∃ j, ∃ h : j < (greedyC 7 x i β).length,
      ((greedyC 7 x i β)[j]'h).repr = v.repr := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β IH =>
    intro i v hv hts hlt
    have hβ : β ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
    have hs := predTm_spec (pos_iff_ne_zero.2 hβ) (x + i / 7)
    have hle := hs.2.2.2 v hv (by omega) hlt
    rw [greedyC_pos hβ]
    rcases hle.lt_or_eq with hlt' | heq
    · obtain ⟨j, hj, hjv⟩ := IH _ hs.2.2.1 (i + 1) v hv hts hlt'
      exact ⟨j + 1, by simp; omega, by simpa using hjv⟩
    · exact ⟨0, by simp, by simpa using heq.symm⟩

/-- In a controlled descent a larger value sits at a smaller position. -/
theorem idx_lt_of_lt {c x i : ℕ} {l : List VT} (h : CtrlFrom c x i l) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (hlt : l[a].repr < l[b].repr) : b < a := by
  by_contra! hba
  rcases hba.lt_or_eq with h' | rfl
  · exact absurd (h.2 a b h' hb) (not_lt.2 hlt.le)
  · exact lt_irrefl _ hlt

/-! ## Successors of the caps -/

/-- The cap `φ_k(1,0^e)` followed by `n` units. -/
def capPlus (k e n : ℕ) : VT := pre (cap k e) (cpy VT.one n)

theorem capPlus_zero (k e : ℕ) : capPlus k e 0 = cap k e := rfl

theorem capPlus_repr (k e n : ℕ) : (capPlus k e n).repr = (cap k e).repr + n := by
  rw [capPlus, repr_pre, repr_cpy_one]

theorem capPlus_ts (k e n : ℕ) : ts (capPlus k e n) = (k+3)*(e+3) + 2*n := by
  rw [capPlus, ts_pre, cap_norm, ts_cpy_one]

theorem capPlus_nf (k e n : ℕ) : NF (capPlus k e n) := by
  refine NF_pre (cap_nf k e) rfl (NF_cpy NF_one1 isPhi_one n) ?_
  rcases n with _ | n
  · simp [cpy, VT.lead, repr_zero]
  · rw [lead_pre_cpy isPhi_one n, repr_one1]
    exact (one_lt_of_fix (cap_fix k e)).le

theorem add_nat_lt_fix {a b : Ordinal.{0}} (hb : ω ^ b = b) (ha : a < b) :
    ∀ n : ℕ, a + n < b
  | 0 => by simpa using ha
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc]
    exact succ_lt_fix hb (add_nat_lt_fix hb ha n)

theorem capPlus_lt_level (k e n : ℕ) : (capPlus k e n).repr < levelBase (k+1) 0 := by
  rw [capPlus_repr]
  exact add_nat_lt_fix (levelBase_eps k 0) (cap_lt_level k e) n

theorem capPlus_lt_succ (k e n : ℕ) : (capPlus k e n).repr < (capPlus k e (n+1)).repr := by
  rw [capPlus_repr, capPlus_repr]
  have h : ((n : ℕ) : Ordinal.{0}) < ((n + 1 : ℕ) : Ordinal.{0}) := by
    exact_mod_cast Nat.lt_succ_self n
  exact (add_lt_add_iff_left _).2 h

theorem capPlus_lt_next (k e n : ℕ) : (capPlus k e n).repr < (cap k (e+1)).repr := by
  rw [capPlus_repr]
  exact add_nat_lt_fix (cap_fix k (e+1)) (cap_lt_next k e) n

/-! ## Positions of the caps -/

/-- A lower bound for the position of the cap of arity `d−j+1`. -/
def posB (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => posB k j + 1 + (k+3)*(j+1)/2

theorem posB_ge (k : ℕ) : ∀ j, 2*(k+3)*j ≤ posB k (j+3)
  | 0 => by simp
  | j + 1 => by
    have ih := posB_ge k j
    have hP : (k+3)*4 ≤ (k+3)*(j+4) := Nat.mul_le_mul_left _ (by omega)
    have e : 2*(k+3)*(j+1) = 2*(k+3)*j + 2*((k+3)*4)/4 := by ring_nf; omega
    rw [show j + 1 + 3 = (j + 3) + 1 by omega, posB, show j + 3 + 1 = j + 4 by omega]
    omega

/-- The greedy descent of budget `(k+3)(d+3)` from the next level. -/
def gdesc (k d : ℕ) : List VT := greedyC 7 ((k+3)*(d+3)) 0 (levelBase (k+1) 0)

theorem gdesc_ctrl (k d : ℕ) : CtrlFrom 7 ((k+3)*(d+3)) 0 (gdesc k d) :=
  (greedyC_props 7 _ _ 0).2.2

theorem gdesc_visits (k d : ℕ) (v : VT) (hv : NF v) (hts : ts v ≤ (k+3)*(d+3))
    (hlt : v.repr < levelBase (k+1) 0) :
    ∃ j, ∃ h : j < (gdesc k d).length, ((gdesc k d)[j]'h).repr = v.repr :=
  greedyC_visits _ _ 0 v hv hts hlt

/-- **Positions of the caps.** The cap of arity `d−j+1` comes after at least `posB k j`
terms: between consecutive caps the descent visits all successors of the smaller one. -/
theorem pos_cap (k d : ℕ) : ∀ j ≤ d, ∀ a (ha : a < (gdesc k d).length),
    ((gdesc k d)[a]).repr = (cap k (d-j)).repr → posB k j ≤ a := by
  intro j
  induction j with
  | zero => intro _ a _ _; simp [posB]
  | succ j ih =>
    intro hj a ha hae
    have hctrl := gdesc_ctrl k d
    obtain ⟨e, rfl⟩ : ∃ e, d = e + (j+1) := ⟨d - (j+1), by omega⟩
    have hde : e + (j+1) - j = e + 1 := by omega
    -- the next cap up
    obtain ⟨b, hb, hbe⟩ := gdesc_visits k (e+(j+1)) (cap k (e+1)) (cap_nf k (e+1))
      (by rw [cap_norm]; exact Nat.mul_le_mul_left _ (by omega)) (cap_lt_level k (e+1))
    have hB := ih (by omega) b hb (by rw [hbe, hde])
    set M := (k+3)*(j+1)/2 with hM
    have hts : ∀ n ≤ M, ts (capPlus k e n) ≤ (k+3)*(e+(j+1)+3) := by
      intro n hn
      rw [capPlus_ts]
      have h2 : 2*M ≤ (k+3)*(j+1) := Nat.mul_div_le _ 2
      have : (k+3)*(e+(j+1)+3) = (k+3)*(e+3) + (k+3)*(j+1) := by ring
      omega
    have claim : ∀ r ≤ M, ∀ a' (ha' : a' < (gdesc k (e+(j+1))).length),
        ((gdesc k (e+(j+1)))[a']).repr = (capPlus k e (M - r)).repr → b + 1 + r ≤ a' := by
      intro r
      induction r with
      | zero =>
        intro _ a' ha' he'
        have := idx_lt_of_lt hctrl ha' hb (by rw [he', hbe]; exact capPlus_lt_next k e _)
        omega
      | succ r ihr =>
        intro hr a' ha' he'
        obtain ⟨a'', ha'', he''⟩ := gdesc_visits k (e+(j+1)) (capPlus k e (M - r))
          (capPlus_nf k e _) (hts _ (by omega)) (capPlus_lt_level k e _)
        have h1 := ihr (by omega) a'' ha'' he''
        have h2 := idx_lt_of_lt hctrl ha' ha'' (by
          rw [he', he'', show M - r = (M - (r+1)) + 1 by omega]
          exact capPlus_lt_succ k e _)
        omega
    have := claim M le_rfl a ha (by
      rw [hae, Nat.sub_self, capPlus_zero, show e + (j+1) - (j+1) = e by omega])
    rw [posB]
    omega

/-! ## The lower bound -/

/-- Size bound for the E3-coded greedy descent, independent of the order on labels. -/
theorem size_E3_gdesc {k d : ℕ} (hk : k ≠ 0) (i : ℕ) (hi' : i < (gdesc k d).length) :
    (E3 k (gdesc k d)[i]).size ≤ i + 1 + (d + (6*k + 18)) := by
  have hctrl := gdesc_ctrl k d
  have hlt := (greedyC_props 7 ((k+3)*(d+3)) (levelBase (k+1) 0) 0).2.1
  obtain ⟨hnf, hts⟩ := hctrl.1 i hi'
  simp only [Nat.zero_add] at hts
  set u := (gdesc k d)[i] with hu
  have huΘ : u.repr < levelBase (k+1) 0 := hlt _ (List.getElem_mem hi')
  have hsz := size_E3_le k u hnf
  by_cases hd : (cap k d).repr ≤ u.repr
  · -- above the first cap
    have hg : (k+2)*(d+3) ≤ gain u + 1 := by
      by_contra! hc
      exact absurd (below_cap_of_gain k d hk u hnf huΘ hc) (not_lt.2 hd)
    have e : (k+3)*(d+3) = (k+2)*(d+3) + (d+3) := by ring
    omega
  · have hex : ∃ e, u.repr < (cap k e).repr := ⟨d, not_le.1 hd⟩
    classical
    set e0 := Nat.find hex with he0
    have hue : u.repr < (cap k e0).repr := Nat.find_spec hex
    have he0d : e0 ≤ d := Nat.find_min' hex (not_le.1 hd)
    obtain ⟨b, hb, hbe⟩ := gdesc_visits k d (cap k e0) (cap_nf k e0)
      (by rw [cap_norm]; exact Nat.mul_le_mul_left _ (by omega)) (cap_lt_level k e0)
    have hbi : b < i := idx_lt_of_lt hctrl hi' hb (by rw [hbe]; exact hue)
    have hB := pos_cap k d (d - e0) (by omega) b hb (by rw [hbe, show d - (d - e0) = e0 by omega])
    rcases he : e0 with _ | e'
    · -- below every cap: the crude bound
      rw [he] at hB
      by_cases h3 : 3 ≤ d
      · have hP := posB_ge k (d - 3)
        rw [show d - 3 + 3 = d - 0 by omega] at hP
        have e : (k+3)*(d+3) = (k+3)*(d-3) + 6*(k+3) := by
          obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
          rw [show d' + 3 - 3 = d' by omega]; ring
        have e2 : 2*(k+3)*(d-3) = 2*((k+3)*(d-3)) := by ring
        omega
      · have : (k+3)*(d+3) ≤ (k+3)*5 := Nat.mul_le_mul_left _ (by omega)
        omega
    · -- between the caps of arity `e'+1` and `e'+2`
      have hcap : (cap k e').repr ≤ u.repr := by
        have := Nat.find_min hex (show e' < e0 by omega)
        exact not_lt.1 this
      have hg : (k+2)*(e'+3) ≤ gain u + 1 := by
        by_contra! hc
        exact absurd (below_cap_of_gain k e' hk u hnf huΘ hc) (not_lt.2 hcap)
      rw [he] at hB he0d
      obtain ⟨δ, hδ⟩ : ∃ δ, d = e' + δ := ⟨d - e', by omega⟩
      have e : (k+3)*(d+3) = (k+2)*(e'+3) + (e'+3+δ) + (k+2)*δ := by rw [hδ]; ring
      by_cases h4 : 4 ≤ δ
      · have hP := posB_ge k (δ - 4)
        rw [show δ - 4 + 3 = d - (e'+1) by omega] at hP
        have e2 : (k+2)*δ ≤ (k+3)*(δ-4) + 4*(k+3) := by
          obtain ⟨δ', rfl⟩ : ∃ δ', δ = δ' + 4 := ⟨δ - 4, by omega⟩
          rw [show δ' + 4 - 4 = δ' by omega]; nlinarith
        have e3 : 2*(k+3)*(δ-4) = 2*((k+3)*(δ-4)) := by ring
        omega
      · have : (k+2)*δ ≤ (k+2)*3 := Nat.mul_le_mul_left _ (by omega)
        omega

/-- **Lower bound at the exact slope.** For `k + 1 ≥ 2` labels, the maximum length at offset
`d + 6k + 18` is at least the Hardy function at the norm `(k+3)(d+3)` of the cap
`φ_k(1,0^d)`. -/
theorem hardy_le_maximum_exact {k d m : ℕ} (hk : k ≠ 0)
    (hm : IsMaximum k (d + (6*k + 18)) m) : hardy k ((k+3)*(d+3)) ≤ m := by
  have hlen' : (gdesc k d).length = hardy k ((k+3)*(d+3)) :=
    (greedyC_props 7 ((k+3)*(d+3)) (levelBase (k+1) 0) 0).1
  have hlt : ∀ u ∈ gdesc k d, u.repr < levelBase (k+1) 0 :=
    (greedyC_props 7 ((k+3)*(d+3)) (levelBase (k+1) 0) 0).2.1
  have hctrl := gdesc_ctrl k d
  have hbad : BadWL (d + (6*k + 18)) ((gdesc k d).map (E3 k)) := by
    refine ⟨fun i hi => ?_, fun i j hj hij => ?_⟩
    · simpa only [List.getElem_map] using size_E3_gdesc (d := d) hk i (by simpa using hi)
    · have hj' : j < (gdesc k d).length := by simpa using hj
      have hi' : i < (gdesc k d).length := hij.trans hj'
      rw [List.getElem_map, List.getElem_map]
      intro hemb
      have := E3_reflect k (hctrl.1 i hi').1 (hctrl.1 j hj').1 (hlt _ (List.getElem_mem hi'))
        (hlt _ (List.getElem_mem hj')) hemb
      exact absurd (hctrl.2 i j hij hj') (not_lt.2 this)
  rw [← hlen']
  simpa using hm.2 ⟨_, hbad, rfl⟩

/-- **The exact slope, pointwise in `N`.** For `k + 1 ≥ 2` labels and `N ≥ 6k + 18`, the
maximum length at offset `N` is at least `hardy k ((k+3)(N − 6k − 15))`. -/
theorem hardy_le_maximum_exact' {k N m : ℕ} (hk : k ≠ 0) (hN : 6*k + 18 ≤ N)
    (hm : IsMaximum k N m) : hardy k ((k+3)*(N - (6*k + 15))) ≤ m := by
  obtain ⟨d, rfl⟩ : ∃ d, N = d + (6*k + 18) := ⟨N - (6*k + 18), by omega⟩
  have := hardy_le_maximum_exact (d := d) hk hm
  rwa [show d + (6*k + 18) - (6*k + 15) = d + 3 by omega]

/-- **Every sufficient Hardy input is at least `(k+3)(N − 6k − 15) − 1`.** Together with
`residualUpper_le_logStar_large` the Hardy input of the maximum is `(k+3)·N` up to `O(log* N)`:
the slope in `N` is exactly `k + 3`. -/
theorem maximum_input_lower_exact {k N m y : ℕ} (hk : k ≠ 0) (hN : 6*k + 18 ≤ N)
    (hm : IsMaximum k N m) (h : m ≤ hardy k y) : (k+3)*(N - (6*k + 15)) ≤ y + 1 := by
  have hlo := hardy_le_maximum_exact' hk hN hm
  by_contra! hy
  have h1 := hardy_add_two k y
  have h2 := hardy_mono (k := k) (show y+2 ≤ (k+3)*(N - (6*k + 15)) by omega)
  omega

end

end TreeLean.C.FiniteLabel
