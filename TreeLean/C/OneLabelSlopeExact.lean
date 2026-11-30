import TreeLean.C.FiniteLabelSlopeExact
import TreeLean.C.WeakTreeComparison
import TreeLean.C.LogStarComparison
import TreeLean.Proof.Code1Tree
import TreeLean.Proof.Code4

/-!
# The exact Hardy slope for one label

For Friedman's weak `tree` function (one label) the attained maximum `m` at offset `N ≥ 18`
satisfies

  `svoLength (3(N − 15)) ≤ m ≤ svoLength (3N + 2·log* N + 235666)`,

so the Hardy input is `3N` up to `O(log* N)`: the slope is exactly `3`, the norm slope of the
caps `φ(1,0^d)` (norm `3d+9`). Before, the lower side had slope `1/7`
(`weak_tree_sandwich`).

The lower half codes the greedy descent below `ϑ(Ω^ω)` of budget `3(d+3)` with the code `E4`
of `Proof/Code4.lean`, which reads the children of a level-`0` vertex with at least four
children as at least `1`:

* a term at or above the cap `φ(1,0^e)`, `e ≥ 2`, has gain at least `2(e+3) − 1`
  (`below_cap_of_gain4`), so its code has at most `ts + 2 − 2(e+3)` vertices;
* the caps sit at quadratic positions in the descent (`pos_cap`, shared with the case of
  several labels);
* at position `i` the allowance `N + i + 1` covers the code.
-/

open Ordinal

namespace TreeLean.C.FiniteLabel

open TreeLean VT

noncomputable section

/-! ## Gain above the caps -/

/-- Below the small Veblen ordinal, a term whose gain is below that of the cap `φ(1,0^d)`,
`d ≥ 2`, lies below the cap. -/
theorem below_cap_of_gain4 (d : ℕ) (hd : 2 ≤ d) (t : VT) (ht : NF t)
    (hS : t.repr < levelBase 1 0) (h : gain4 t + 1 < 2*(d+3)) :
    t.repr < (cap 0 d).repr := by
  induction t using VT.ind with
  | hz => rw [repr_zero]; exact cap_pos _ _
  | ha p r ihp ihr =>
    obtain ⟨_,hp,hr,_,_⟩ := (NF_add_iff ..).1 ht
    rw [gain4_add] at h
    rw [repr_add] at hS ⊢
    have hp' := ihp hp ((le_add_right le_rfl).trans_lt hS) (by omega)
    have hr' := ihr hr ((le_add_left le_rfl).trans_lt hS) (by omega)
    rw [← cap_fix 0 d] at hp' hr' ⊢
    exact isPrincipal_add_omega0_opow _ hp' hr'
  | hp l A g ihA ihg =>
    have hl := ((levOK_phi_iff 0 l A g).1 (levOK_of_repr_lt 0 _ ht hS)).1
    obtain ⟨ha,hg,hgv,hhead⟩ := (NF_phi_iff ..).1 ht
    have hgain := gain4_phi l A g
    have hA : ∀ v ∈ A.map VT.repr, v < (cap 0 d).repr := by
      intro v hv
      obtain ⟨a,hm,rfl⟩ := List.mem_map.1 hv
      have := le_sum_of_mem (List.mem_map_of_mem (f := gain4) hm)
      exact ihA a hm (ha a hm).1 ((ha a hm).2.trans hS) (by omega)
    have hG : g.repr < (cap 0 d).repr := ihg hg (hgv.trans hS) (by omega)
    obtain rfl : l = 0 := by omega
    rw [repr_phi]
    apply phi_lt_cap _ _ hA hG
    rw [List.length_map]
    cases A with
    | nil => simp
    | cons a as =>
      simp only [List.length_cons]
      by_contra! hc
      have hg2 := gain4_phi_pos (ℓ := 0) (args := a :: as) (γ := g)
        (by simp only [List.length_cons]; omega) (by simp)
      simp only [List.length_cons] at hg2
      have := Nat.mul_le_mul_right 2 (show d+3 ≤ as.length+1+2 by omega)
      omega

/-! ## The lower bound -/

/-- The explicit tree sequence witnessing the lower bound at the exact slope. -/
theorem badW_gdesc_E4 (d : ℕ) :
    BadW (d + 18) ((gdesc 0 d).map fun u => T.map (fun _ => ()) (E4 0 u)) := by
  have hlt : ∀ u ∈ gdesc 0 d, u.repr < levelBase 1 0 :=
    (greedyC_props 7 ((0+3)*(d+3)) (levelBase (0+1) 0) 0).2.1
  have hctrl := gdesc_ctrl 0 d
  have hsize : ∀ i (hi : i < (gdesc 0 d).length), (E4 0 (gdesc 0 d)[i]).size ≤ i + 1 + (d+18) := by
    intro i hi'
    obtain ⟨hnf, hts⟩ := hctrl.1 i hi'
    simp only [Nat.zero_add] at hts
    rw [show (0+3)*(d+3) = 3*d + 9 by ring] at hts
    set u := (gdesc 0 d)[i] with hu
    have huΘ : u.repr < levelBase 1 0 := hlt _ (List.getElem_mem hi')
    have hsz := size_E4_le 0 u hnf
    have h7 := Nat.div_mul_le_self i 7
    by_cases hd : (cap 0 d).repr ≤ u.repr
    · -- above the first cap
      by_cases hd1 : 2 ≤ d
      · have hg : 2*(d+3) ≤ gain4 u + 1 := by
          by_contra! hc
          exact absurd (below_cap_of_gain4 d hd1 u hnf huΘ hc) (not_lt.2 hd)
        omega
      · omega
    · have hex : ∃ e, u.repr < (cap 0 e).repr := ⟨d, not_le.1 hd⟩
      classical
      set e0 := Nat.find hex with he0
      have hue : u.repr < (cap 0 e0).repr := Nat.find_spec hex
      have he0d : e0 ≤ d := Nat.find_min' hex (not_le.1 hd)
      obtain ⟨b, hb, hbe⟩ := gdesc_visits 0 d (cap 0 e0) (cap_nf 0 e0)
        (by rw [cap_norm]; exact Nat.mul_le_mul_left _ (by omega)) (cap_lt_level 0 e0)
      have hbi : b < i := idx_lt_of_lt hctrl hi' hb (by rw [hbe]; exact hue)
      have hB := pos_cap 0 d (d - e0) (by omega) b hb
        (by rw [hbe, show d - (d - e0) = e0 by omega])
      -- the crude bound, once the cap of arity `e0 + 1` sits late enough
      have crude : e0 ≤ 2 → 4 + e0 ≤ d → posB 0 (d - e0) ≤ b → u.repr < (cap 0 e0).repr →
          (E4 0 u).size ≤ i + 1 + (d+18) := by
        intro he2 hde hB' _
        have hP := posB_ge 0 (d - e0 - 3)
        rw [show d - e0 - 3 + 3 = d - e0 by omega] at hP
        simp only [Nat.zero_add] at hP
        omega
      rcases he : e0 with _ | e'
      · -- below every cap
        rw [he] at hB hue he0d
        by_cases h4 : 4 ≤ d
        · exact crude (by omega) (by omega) (by rw [he]; exact hB) (by rw [he]; exact hue)
        · omega
      · rw [he] at hB hue he0d
        have hcap : (cap 0 e').repr ≤ u.repr := by
          have := Nat.find_min hex (show e' < e0 by omega)
          exact not_lt.1 this
        by_cases he1 : 2 ≤ e'
        · -- between the caps of arity `e'+1` and `e'+2`
          have hg : 2*(e'+3) ≤ gain4 u + 1 := by
            by_contra! hc
            exact absurd (below_cap_of_gain4 e' he1 u hnf huΘ hc) (not_lt.2 hcap)
          obtain ⟨δ, hδ⟩ : ∃ δ, d = e' + δ := ⟨d - e', by omega⟩
          by_cases h4 : 4 ≤ δ
          · have hP := posB_ge 0 (δ - 4)
            rw [show δ - 4 + 3 = d - (e'+1) by omega] at hP
            simp only [Nat.zero_add] at hP
            omega
          · omega
        · -- below the cap of arity `3`
          by_cases h6 : 6 ≤ d
          · exact crude (by omega) (by omega) (by rw [he]; exact hB) (by rw [he]; exact hue)
          · omega
  refine ⟨fun i hi => ?_, fun i j hj hij => ?_⟩
  · have hi' : i < (gdesc 0 d).length := by simpa using hi
    rw [List.getElem_map, size_map]
    exact hsize i hi'
  · have hj' : j < (gdesc 0 d).length := by simpa using hj
    have hi' : i < (gdesc 0 d).length := hij.trans hj'
    rw [List.getElem_map, List.getElem_map]
    refine not_emb_map _ (fun _ => (0 : Fin 1)) (fun x => (Fin.fin_one_eq_zero x).symm) ?_
    intro hemb
    have := E4_reflect 0 (hctrl.1 i hi').1 (hctrl.1 j hj').1 (hlt _ (List.getElem_mem hi'))
      (hlt _ (List.getElem_mem hj')) hemb
    exact absurd (hctrl.2 i j hij hj') (not_lt.2 this)

/-- **Lower bound at the exact slope for one label.** The weak `tree` maximum at offset
`d + 18` is at least the Hardy function at the norm `3(d+3)` of the cap `φ(1,0^d)`. -/
theorem svo_le_weakTree_exact {d m : ℕ} (hm : IsWeakTree (d + 18) m) :
    OneLabel.svoLength (3*(d+3)) ≤ m := by
  have hlen' : (gdesc 0 d).length = OneLabel.svoLength (3*(d+3)) :=
    (greedyC_props 7 ((0+3)*(d+3)) (levelBase (0+1) 0) 0).1
  rw [← hlen']
  simpa using hm.2 _ (badW_gdesc_E4 d)

/-- **The exact slope for one label, pointwise in `N`.** For `N ≥ 18` the weak `tree`
maximum at offset `N` is at least `svoLength (3(N − 15))`. -/
theorem svo_le_weakTree_exact' {N m : ℕ} (hN : 18 ≤ N) (hm : IsWeakTree N m) :
    OneLabel.svoLength (3*(N - 15)) ≤ m := by
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 18 := ⟨N - 18, by omega⟩
  have := svo_le_weakTree_exact hm
  rwa [show d + 18 - 15 = d + 3 by omega]


/-- **The one-label sandwich at the exact slope.** For `N ≥ 18` the weak `tree` maximum is
attained, and its Hardy input lies between `3(N − 15)` and `3N + 2·log* N + 235666`. -/
theorem weak_tree_sandwich_exact {N : ℕ} (hN : 18 ≤ N) :
    ∃ m, IsWeakTree N m ∧ OneLabel.svoLength (3*(N - 15)) ≤ m ∧
      m ≤ OneLabel.svoLength (3*N + 2*OneLabel.logStar N + 235666) := by
  obtain ⟨m, hm, -, hhi, -⟩ := OneLabel.weak_tree_sandwich N
  exact ⟨m, hm, svo_le_weakTree_exact' hN hm, hhi.trans (OneLabel.residualUpper_le_logStar N)⟩

/-- **Every sufficient Hardy input is at least `3(N − 15) − 1`.** With
`weak_tree_sandwich_exact` the Hardy input of the weak `tree` maximum is `3N` up to
`O(log* N)`: the slope in `N` is exactly `3`. -/
theorem weakTree_input_lower_exact {N m y : ℕ} (hN : 18 ≤ N) (hm : IsWeakTree N m)
    (h : m ≤ OneLabel.svoLength y) : 3*(N - 15) ≤ y + 1 := by
  have hlo := svo_le_weakTree_exact' hN hm
  by_contra! hy
  have h1 := hardy_add_two 0 y
  have h2 := hardy_mono (k := 0) (show y+2 ≤ 3*(N - 15) by omega)
  have e : ∀ x, hardy 0 x = OneLabel.svoLength x := fun _ => rfl
  rw [e, e] at h1
  rw [e, e] at h2
  omega

end

end TreeLean.C.FiniteLabel
