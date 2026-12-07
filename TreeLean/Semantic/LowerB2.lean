import TreeLean.Semantic.Lower

/-!
# Sharp lower bound at the second canonical marker entry `b_k{2}` (`k ≥ 2`)

For every `k ≥ 2`, every fundamental-sequence system `s` satisfying `(G2)`, and every
`x ≤ TREE(k + 1)`, we prove
  `fgh 3 (hardy s (secondMarker k) x + 8) < treeNumber (k + 2)`,
where `secondMarker k = semSteps.bracket (collapse (weight * k + big)) 2 = ϑ(Ω^ω · k + Θ_k)`.

Together with `treeNumber_lt_hardy_thirdMarker` (`TREE(k + 2) < H_{b_k{3}}(w)` for `w ≥ 3`),
this shows that index `3` is genuinely the least canonical row index of `b_k` bounding
`TREE(k + 2)` at `TREE(k + 1)` for all `k ≥ 2` (not an artifact of the Higman word proxy `R_k`).
-/

namespace TreeLean.Semantic
open Ordinal Order Theta FDW OrdinaryDiagonal C
noncomputable section

/-- The marker ordinal `b_q = ϑ(Ω^ω · q + Ω)`. -/
abbrev markerOrd (q : ℕ) : Ordinal.{0} := collapse (weight * (q : ℕ) + big)

/-- The second entry of the canonical marker row: `b_q{2} = ϑ(Ω^ω · q + Θ_q)` for `q ≥ 1`. -/
abbrev secondMarker (q : ℕ) : Ordinal.{0} := semSteps.bracket (markerOrd q) 2

/-! ### Elementary `T.Emb` helpers -/

private theorem emb_refl' {L : Type} (t : T L) : T.Emb t t := by
  match t with
  | .node a cs =>
    exact T.Emb.root a cs cs id Function.injective_id fun i => emb_refl' (cs.get i)
termination_by t.size
decreasing_by
  have h : ∀ (l : List (T L)) (x : T L), x ∈ l → x.size ≤ T.sizeL l := by
    intro l; induction l with
    | nil => intro _ hx; simp at hx
    | cons y ys ih =>
      intro x hx; simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [T.sizeL]
      · simp only [T.sizeL]; have := ih x hx; omega
  have := h cs (cs.get i) (List.get_mem cs i)
  simp only [T.size, List.get_eq_getElem] at this ⊢; omega

private theorem emb_trans' {L : Type} {s t u : T L} (h1 : T.Emb s t) (h2 : T.Emb t u) :
    T.Emb s u := by
  induction h2 generalizing s with
  | sub hm _ ih => exact T.Emb.sub hm (ih h1)
  | root a ss ts f hf _ ih =>
    cases h1 with
    | sub hm' hs =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm'
      exact T.Emb.sub (List.get_mem ts (f ⟨i, hi⟩)) (ih ⟨i, hi⟩ hs)
    | root _ us _ g hg hmatch =>
      exact T.Emb.root a us ts (f ∘ g) (hf.comp hg) fun i => ih (g i) (hmatch i)

private theorem size_le_sizeL' {L : Type} {ts : List (T L)} {t : T L} (h : t ∈ ts) :
    t.size ≤ T.sizeL ts := by
  induction ts with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [T.sizeL]
    · simp only [T.sizeL]; have := ih h; omega

private theorem cnt_unit_eq_size {L : Type} (t : T L) :
    cnt () (T.map (fun _ => ()) t) = t.size := by
  match t with
  | .node a cs =>
    rw [T.map_node, cnt, T.size]
    simp only [↓reduceIte]
    have hL : ∀ (l : List (T L)), (∀ x ∈ l, cnt () (T.map (fun _ => ()) x) = x.size) →
        cntL () (l.map (T.map (fun _ => ()))) = T.sizeL l := by
      intro l hl; induction l with
      | nil => simp [cntL, T.sizeL]
      | cons x xs ih =>
        simp only [List.map_cons, cntL, T.sizeL]
        rw [hl x (by simp), ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    rw [hL cs fun x hx => cnt_unit_eq_size x]
termination_by t.size
decreasing_by
  have := size_le_sizeL' hx; simp [T.size]; omega

private theorem emb_size_le' {L : Type} {s t : T L} (h : T.Emb s t) : s.size ≤ t.size := by
  simpa only [cnt_unit_eq_size] using cnt_mono () (emb_map (fun _ => ()) h)

private theorem dig_mod_weight' (j : ℕ) (ξ : Ordinal.{0}) : dig big j (ξ % weight) = dig big j ξ := by
  conv_rhs => rw [← div_add_mod ξ weight]
  obtain ⟨k, hk⟩ := dvd_mul_of_dvd_left (pow_dvd_weight (j + 1)) (ξ / weight)
  unfold dig
  rw [hk, mul_add_mod_self]

private theorem dig_mod_pow_lt' {m d : ℕ} (hmd : m < d) (r : Ordinal.{0}) :
    dig big m (r % big ^ d) = dig big m r := by
  conv_rhs => rw [← div_add_mod r (big ^ d)]
  obtain ⟨k, hk⟩ := dvd_mul_of_dvd_left (pow_dvd_pow big (by omega : m + 1 ≤ d)) (r / big ^ d)
  unfold dig
  rw [hk, mul_add_mod_self]

private theorem dig_top_of_lt' {d : ℕ} {r : Ordinal.{0}} (hr : r < big ^ (d + 1)) :
    dig big d r = r / big ^ d := by
  unfold dig
  rw [mod_eq_of_lt hr]

private theorem mod_eq_of_dig_eq' : ∀ (d : ℕ) {r₁ r₂ : Ordinal.{0}},
    r₁ < big ^ (d + 1) → r₂ < big ^ (d + 1) →
    (∀ j ≤ d, dig big j r₁ = dig big j r₂) → r₁ = r₂
  | 0, r₁, r₂, h₁, h₂, hdig => by
    have hd := hdig 0 le_rfl
    rw [dig_top_of_lt' h₁, dig_top_of_lt' h₂, pow_zero, div_one, div_one] at hd
    exact hd
  | d + 1, r₁, r₂, h₁, h₂, hdig => by
    have hq : r₁ / big ^ (d + 1) = r₂ / big ^ (d + 1) := by
      have hd := hdig (d + 1) le_rfl
      rwa [dig_top_of_lt' h₁, dig_top_of_lt' h₂] at hd
    have hrem : r₁ % big ^ (d + 1) = r₂ % big ^ (d + 1) :=
      mod_eq_of_dig_eq' d (mod_lt r₁ (pow_ne_zero' goodOmega_omegaOne _))
        (mod_lt r₂ (pow_ne_zero' goodOmega_omegaOne _)) fun j hj => by
          rw [dig_mod_pow_lt' (by omega), dig_mod_pow_lt' (by omega)]
          exact hdig j (by omega)
    rw [← div_add_mod r₁ (big ^ (d + 1)), ← div_add_mod r₂ (big ^ (d + 1)), hq, hrem]

private theorem mod_lt_of_top_diff' : ∀ (d : ℕ) {r₁ r₂ : Ordinal.{0}} {j : ℕ},
    r₁ < big ^ (d + 1) → r₂ < big ^ (d + 1) → j ≤ d →
    (∀ m, j < m → m ≤ d → dig big m r₁ = dig big m r₂) →
    dig big j r₁ < dig big j r₂ → r₁ < r₂
  | 0, r₁, r₂, j, h₁, h₂, hj, _, hlt => by
    obtain rfl : j = 0 := by omega
    rwa [dig_top_of_lt' h₁, dig_top_of_lt' h₂, pow_zero, div_one, div_one] at hlt
  | d + 1, r₁, r₂, j, h₁, h₂, hj, heq, hlt => by
    by_cases hjd : j = d + 1
    · subst hjd
      rw [dig_top_of_lt' h₁, dig_top_of_lt' h₂] at hlt
      calc r₁ = big ^ (d + 1) * (r₁ / big ^ (d + 1)) + r₁ % big ^ (d + 1) := (div_add_mod _ _).symm
        _ < big ^ (d + 1) * (r₁ / big ^ (d + 1)) + big ^ (d + 1) :=
            (add_lt_add_iff_left _).2 (mod_lt _ (pow_ne_zero' goodOmega_omegaOne _))
        _ = big ^ (d + 1) * (r₁ / big ^ (d + 1) + 1) := by rw [mul_add, mul_one]
        _ ≤ big ^ (d + 1) * (r₂ / big ^ (d + 1)) :=
            mul_le_mul_right (Order.add_one_le_of_lt hlt) _
        _ ≤ r₂ := by
            conv_rhs => rw [← div_add_mod r₂ (big ^ (d + 1))]
            exact le_self_add
    · have hq : r₁ / big ^ (d + 1) = r₂ / big ^ (d + 1) := by
        have hd := heq (d + 1) (by omega) le_rfl
        rwa [dig_top_of_lt' h₁, dig_top_of_lt' h₂] at hd
      have hrem : r₁ % big ^ (d + 1) < r₂ % big ^ (d + 1) :=
        mod_lt_of_top_diff' d (j := j) (mod_lt _ (pow_ne_zero' goodOmega_omegaOne (d + 1)))
          (mod_lt _ (pow_ne_zero' goodOmega_omegaOne (d + 1))) (by omega)
          (fun m hm1 hm2 => by
            rw [dig_mod_pow_lt' (by omega), dig_mod_pow_lt' (by omega)]
            exact heq m hm1 (by omega))
          (by rwa [dig_mod_pow_lt' (by omega), dig_mod_pow_lt' (by omega)])
      rw [← div_add_mod r₁ (big ^ (d + 1)), ← div_add_mod r₂ (big ^ (d + 1)), hq]
      exact (add_lt_add_iff_left _).2 hrem

/-! ### Basic ordinal properties of `secondMarker` -/

theorem secondMarker_eq_collapse (r : ℕ) :
    secondMarker (r + 1) =
      collapse (weight * ((r + 1 : ℕ) : Ordinal.{0}) +
        collapse (weight * ((r + 1 : ℕ) : Ordinal.{0}))) := by
  have h := sem_monomial (r + 1) 0 2
  simpa [secondMarker, markerOrd, Function.iterate_succ_apply'] using h

theorem secondMarker_lt_limit (q : ℕ) : secondMarker q < limitOrdinal := by
  have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  have hP_lt : weight * (q : ℕ) + big < endpoint := W_mul_add_lt_omega hbw
  have hB_eps : ω ^ markerOrd q = markerOrd q :=
    high_candidate_epsilon le_add_self (collapse_isLeast hP_lt.le).1
  have hB_lt : markerOrd q < limitOrdinal :=
    (collapse_lt_iff hP_lt le_rfl).2 ((affordable_epsilon hP_lt.le top_epsilon).2 fun j => by
      rw [dig_W_mul_add]
      rcases j with _ | j
      · rw [dig_zero, mod_self]; exact eps_pos top_epsilon
      · rcases j with _ | j
        · have h1 : dig big 1 big = 1 := by
            have := dig_top (Ω := big) goodOmega_omegaOne (k := 1) (a := 1) (x := 0)
              (one_lt_Omega goodOmega_omegaOne) (pow_pos' goodOmega_omegaOne 1)
            simpa using this
          rw [h1]; exact eps_one_lt top_epsilon
        · have hlt : big < big ^ (j + 2) := by
            simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < j + 2 by omega)
          rw [dig_eq_zero_of_lt goodOmega_omegaOne hlt]
          exact eps_pos top_epsilon)
  exact (semSteps.lt _ (eps_limit hB_eps) 2).trans hB_lt

theorem secondMarker_eps (r : ℕ) : ω ^ secondMarker (r + 1) = secondMarker (r + 1) := by
  rw [secondMarker_eq_collapse]
  have harg : big ≤ weight * ((r + 1 : ℕ) : Ordinal.{0}) +
      collapse (weight * ((r + 1 : ℕ) : Ordinal.{0})) := by
    calc big ≤ weight := big_le_weight
      _ = weight * (1 : Ordinal.{0}) := (mul_one weight).symm
      _ ≤ weight * ((r + 1 : ℕ) : Ordinal.{0}) :=
        mul_le_mul_right (by exact_mod_cast Nat.succ_pos r) weight
      _ ≤ _ := le_self_add
  have hlt : weight * ((r + 1 : ℕ) : Ordinal.{0}) +
      collapse (weight * ((r + 1 : ℕ) : Ordinal.{0})) < endpoint :=
    W_mul_add_lt_omega ((collapse_level_lt_top (r + 1)).trans top_lt_big |>.trans_le big_le_weight)
  exact high_candidate_epsilon harg (collapse_isLeast hlt.le).1

theorem norm_secondMarker (r : ℕ) : norm (secondMarker (r + 1)) = 3 := by
  rw [secondMarker_eq_collapse]
  let q := r + 1
  let u := collapse (weight * (q : Ordinal.{0}))
  have hu_top : u < limitOrdinal := collapse_level_lt_top q
  have hu_big : u < big := hu_top.trans top_lt_big
  have hu_w : u < weight := hu_big.trans_le big_le_weight
  have hroom : weight * (q : Ordinal.{0}) + u < endpoint := W_mul_add_lt_omega hu_w
  have hm : (weight * (q : Ordinal.{0}) + u) % weight < big ^ 1 := by
    rw [mul_add_mod_self, mod_eq_of_lt hu_w, pow_one]; exact hu_big
  have hd : dig big 0 (weight * (q : Ordinal.{0}) + u) = u := by
    rw [dig_W_mul_add, dig_zero, mod_eq_of_lt hu_big]
  have hcol_lt : collapse (weight * (q : Ordinal.{0}) + u) < limitOrdinal := by
    rw [← secondMarker_eq_collapse]; exact secondMarker_lt_limit q
  have hu1 : (1 : Ordinal.{0}) < u := eps_one_lt (collapse_level_eps r)
  rw [norm_collapse hroom hcol_lt hm]
  simp only [Finset.range_one, Finset.sup_singleton, normDigFn, hd, hu1.ne',
    (zero_lt_one.trans hu1).ne', and_false, ite_false, Nat.zero_max]
  have hnu : norm u = 2 := norm_collapse_level q
  omega

/-! ## 1. Characterizing ordinals below `b_{k+1}{2}` -/

private theorem collapse_level_le_of_mul_le {k : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    (hle : weight * ((k + 1 : ℕ) : Ordinal.{0}) ≤ ξ) :
    collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) ≤ collapse ξ := by
  rcases eq_or_lt_of_le hle with rfl | hgt
  · exact le_rfl
  · have h1 : weight ≤ weight * ((k + 1 : ℕ) : Ordinal.{0}) := by
      simpa using mul_le_mul_right (show (1 : Ordinal.{0}) ≤ ((k + 1 : ℕ) : Ordinal.{0}) by
        exact_mod_cast Nat.succ_pos k) weight
    have hbig_le : big ≤ ξ := big_le_weight.trans (h1.trans hle)
    have hce : ω ^ collapse ξ = collapse ξ :=
      high_candidate_epsilon hbig_le (collapse_isLeast hξ.le).1
    have hW_lt : weight * ((k + 1 : ℕ) : Ordinal.{0}) < endpoint :=
      mul_lt_mul_of_pos_left (lt_omega0.2 ⟨k + 1, rfl⟩) (opow_pos ω (Omega_pos goodOmega_omegaOne))
    refine ((collapse_lt_iff hgt hξ.le).2 ((affordable_epsilon hW_lt.le hce).2 fun j => ?_)).le
    have h0 : dig big j (weight * ((k + 1 : ℕ) : Ordinal.{0})) = 0 := by
      have := dig_W_mul_add (Ω := big) j (k + 1) 0
      simpa [weight, big] using this
    rw [h0]
    exact eps_pos hce

/-- Every principal ordinal `ϑ(ξ) < b_{k+1}{2}` has either `ξ / Ω^ω < k + 1` or
`ξ = Ω^ω · (k + 1) + c₀` with `c₀ < Θ_{k+1}`. -/
private theorem arg_lt_secondMarker_cases {k : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    (hlt : collapse ξ < secondMarker (k + 1)) :
    (ξ / weight < ((k + 1 : ℕ) : Ordinal.{0})) ∨
      (ξ / weight = ((k + 1 : ℕ) : Ordinal.{0}) ∧
        ξ % weight < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0}))) := by
  let q : Ordinal.{0} := ((k + 1 : ℕ) : Ordinal.{0})
  let Th : Ordinal.{0} := collapse (weight * q)
  have hTh_lt : Th < limitOrdinal := collapse_level_lt_top (k + 1)
  have hTh_big : Th < big := hTh_lt.trans top_lt_big
  have hTh_w : Th < weight := hTh_big.trans_le big_le_weight
  have harg2 : weight * q + Th < endpoint := W_mul_add_lt_omega hTh_w
  rw [secondMarker_eq_collapse] at hlt
  have hξ_lt_arg2 : ξ < weight * q + Th := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact hlt.ne rfl
    · have hWq_le : weight * q ≤ ξ := le_self_add.trans hge
      have h1 : weight ≤ weight * q := by
        have hq1 : (1 : Ordinal.{0}) ≤ q := by
          dsimp [q]; exact_mod_cast Nat.succ_pos k
        simpa using mul_le_mul_right hq1 weight
      have hbig_le : big ≤ ξ := big_le_weight.trans (h1.trans hWq_le)
      have hce : ω ^ collapse ξ = collapse ξ :=
        high_candidate_epsilon hbig_le (collapse_isLeast hξ.le).1
      have hW_lt : weight * q < endpoint :=
        mul_lt_mul_of_pos_left (lt_omega0.2 ⟨k + 1, rfl⟩) (opow_pos ω (Omega_pos goodOmega_omegaOne))
      have hTh_lt_col : Th < collapse ξ := by
        have hWq_lt : weight * q < ξ :=
          (lt_add_of_pos_right _ (eps_pos (collapse_level_eps k))).trans_le hge
        refine (collapse_lt_iff hWq_lt hξ.le).2 ((affordable_epsilon hW_lt.le hce).2 fun j => ?_)
        have h0 : dig big j (weight * q) = 0 := by
          have := dig_W_mul_add (Ω := big) j (k + 1) 0
          simpa [q, weight, big] using this
        rw [h0]; exact eps_pos hce
      refine hlt.not_gt ((collapse_lt_iff hgt hξ.le).2 ((affordable_epsilon harg2.le hce).2 fun j => ?_))
      rw [dig_W_mul_add]
      rcases j with _ | j
      · rw [dig_zero, mod_eq_of_lt hTh_big]; exact hTh_lt_col
      · have hlt_p : Th < big ^ (j + 1) :=
          hTh_big.trans_le (by simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos j))
        rw [dig_eq_zero_of_lt goodOmega_omegaOne hlt_p]; exact eps_pos hce
  rcases lt_or_ge (ξ / weight) q with hdiv_lt | hdiv_ge
  · exact Or.inl hdiv_lt
  · right
    have hdiv_le : ξ / weight ≤ q := by
      have hlt_mul : ξ < weight * (q + 1) := by
        calc ξ < weight * q + Th := hξ_lt_arg2
          _ < weight * q + weight := (add_lt_add_iff_left _).2 hTh_w
          _ = weight * (q + 1) := by rw [mul_add, mul_one]
      have hdiv_lt_succ : ξ / weight < q + 1 :=
        (lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hlt_mul
      exact Order.le_of_lt_add_one hdiv_lt_succ
    have hdiv_eq : ξ / weight = q := le_antisymm hdiv_le hdiv_ge
    refine ⟨hdiv_eq, ?_⟩
    have hsum : weight * q + ξ % weight = ξ := by
      rw [← hdiv_eq]; exact div_add_mod ξ weight
    rw [← hsum] at hξ_lt_arg2
    exact (add_lt_add_iff_left _).1 hξ_lt_arg2

/-! ## 2. Extended ordinal-to-tree compiler `psiB2 k : Ordinal.{0} → T (Option (Fin (k + 1)))` -/

/-- Prefix binary sums on `T (Option (Fin (k + 1)))` using root `some 0`. -/
def psumsB2 {k : ℕ} (acc : T (Option (Fin (k + 1)))) :
    List (T (Option (Fin (k + 1)))) → List (T (Option (Fin (k + 1))))
  | [] => [acc]
  | t :: ts => acc :: psumsB2 (T.node (some 0) [acc, t]) ts

private theorem psumsB2_mem_head {k : ℕ} (acc : T (Option (Fin (k + 1))))
    (ts : List (T (Option (Fin (k + 1))))) : acc ∈ psumsB2 acc ts := by
  cases ts <;> simp [psumsB2]

private theorem psumsB2_length {k : ℕ} (acc : T (Option (Fin (k + 1))))
    (ts : List (T (Option (Fin (k + 1))))) :
    (psumsB2 acc ts).length = ts.length + 1 := by
  induction ts generalizing acc with
  | nil => simp [psumsB2]
  | cons t ts ih => simp [psumsB2, ih]

private theorem psumsB2_map_some {k : ℕ} (acc : T (Fin (k + 1))) (ts : List (T (Fin (k + 1)))) :
    psumsB2 (T.map some acc) (ts.map (T.map some)) = (psums acc ts).map (T.map some) := by
  induction ts generalizing acc with
  | nil => simp [psumsB2, psums]
  | cons t ts ih =>
    simp only [List.map_cons, psumsB2, psums, ← ih (T.node 0 [acc, t])]
    rfl

private theorem psumsB2_head_emb {k : ℕ} (acc : T (Option (Fin (k + 1))))
    (ts : List (T (Option (Fin (k + 1))))) :
    ∀ u ∈ psumsB2 acc ts, T.Emb acc u := by
  induction ts generalizing acc with
  | nil =>
    intro u hu; simp only [psumsB2, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu; exact emb_refl' _
  | cons t ts ih =>
    intro u hu
    simp only [psumsB2, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact emb_refl' _
    · exact emb_trans' (T.Emb.sub (by simp) (emb_refl' acc)) (ih _ u hu)

private theorem psumsB2_chain {k : ℕ} (acc : T (Option (Fin (k + 1))))
    (ts : List (T (Option (Fin (k + 1))))) :
    ∀ i j (hj : j < (psumsB2 acc ts).length) (hij : i ≤ j),
      T.Emb ((psumsB2 acc ts)[i]'(Nat.lt_of_le_of_lt hij hj)) ((psumsB2 acc ts)[j]'hj) := by
  induction ts generalizing acc with
  | nil =>
    intro i j hj hij
    simp [psumsB2] at hj
    have hi : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi; subst hj0; exact emb_refl' acc
  | cons t ts ih =>
    intro i j hj hij
    cases i with
    | zero =>
      simp only [psumsB2, List.getElem_cons_zero]
      exact psumsB2_head_emb acc (t :: ts) _ (List.getElem_mem hj)
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [psumsB2, List.getElem_cons_succ]
        exact ih (T.node (some 0) [acc, t]) i j (by simp [psumsB2] at hj ⊢; omega) (by omega)

private theorem psumsB2_elem_emb {k : ℕ} (acc : T (Option (Fin (k + 1))))
    (ts : List (T (Option (Fin (k + 1))))) :
    ∀ i (hi : i < ts.length),
      T.Emb ts[i] ((psumsB2 acc ts)[i + 1]'(by rw [psumsB2_length]; omega)) := by
  induction ts generalizing acc with
  | nil => intro i hi; simp at hi
  | cons t ts ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, psumsB2, List.getElem_cons_succ]
      cases ts with
      | nil => exact T.Emb.sub (by simp) (emb_refl' t)
      | cons t2 ts2 => exact T.Emb.sub (by simp) (emb_refl' t)
    | succ i =>
      simp only [List.getElem_cons_succ, psumsB2]
      exact ih (T.node (some 0) [acc, t]) i (by simp at hi; omega)

private theorem psumsB2_getElem_succ {k : ℕ} (acc : T (Option (Fin (k + 1))))
    (ts : List (T (Option (Fin (k + 1))))) :
    ∀ i (hi : i < ts.length),
      (psumsB2 acc ts)[i + 1]'(by rw [psumsB2_length]; omega) =
        T.node (some 0) [(psumsB2 acc ts)[i]'(by rw [psumsB2_length]; omega), ts[i]] := by
  induction ts generalizing acc with
  | nil => intro i hi; simp at hi
  | cons t ts ih =>
    intro i hi
    cases i with
    | zero =>
      cases ts <;> simp [psumsB2]
    | succ i =>
      simp only [psumsB2, List.getElem_cons_succ]
      exact ih (T.node (some 0) [acc, t]) i (by simp at hi; omega)

private theorem psumsB2_size {k : ℕ} (acc : T (Option (Fin (k + 1))))
    (ts : List (T (Option (Fin (k + 1))))) :
    T.sizeL (psumsB2 acc ts) ≤ (ts.length + 1) * (acc.size + T.sizeL ts + ts.length) := by
  induction ts generalizing acc with
  | nil => simp [psumsB2, T.sizeL]
  | cons t ts ih =>
    have hacc : (T.node (some (0 : Fin (k + 1))) [acc, t]).size = 1 + acc.size + t.size := by
      simp [T.size, T.sizeL]; omega
    have hstep := ih (T.node (some 0) [acc, t])
    rw [hacc] at hstep
    simp only [psumsB2, T.sizeL, List.length_cons] at hstep ⊢
    nlinarith

open Classical in
/-- Extended ordinal-to-tree compiler `psiB2 k : Ordinal.{0} → T (Option (Fin (k + 1)))`
encoding `[0, b_{k+1}{2})` into trees on `k + 2` labels where every `none`-labeled vertex
has degree `1` and its child uses only `some _` labels. -/
def psiB2 (k : ℕ) (α : Ordinal.{0}) : T (Option (Fin (k + 1))) :=
  if h0 : α = 0 then
    T.leaf (some 0)
  else
    let p := ω ^ Ordinal.log ω α
    let r := α - p
    if hr : r ≠ 0 then
      have _hp_lt : p < α :=
        (lt_add_of_pos_right p (pos_iff_ne_zero.2 hr)).trans_eq
          (Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0))
      have _hr_lt : r < α := Ordinal.sub_omega0_opow_log_lt h0
      T.node (some 0) [psiB2 k p, psiB2 k r]
    else if hex : ∃ ξ < endpoint, collapse ξ = α then
      let ξ := Classical.choose hex
      have hξ : ξ < endpoint := (Classical.choose_spec hex).1
      have hcξ : collapse ξ = α := (Classical.choose_spec hex).2
      let q := Classical.choose
        (lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hξ))
      if q = k + 1 then
        T.node none [T.map some (psi k (dig big 0 ξ))]
      else
        let lbl : Option (Fin (k + 1)) :=
          if hq : q ≤ k then some ⟨q, Nat.lt_succ_of_le hq⟩ else some 0
        let cs := (canonDigits ξ).attach.map fun ⟨c, hc⟩ =>
          have _hc_lt : c < α := hcξ ▸ canonDigits_lt_collapse hξ hc
          psiB2 k c
        match cs with
        | [] => T.node lbl [T.leaf (some 0), T.leaf (some 0), T.leaf (some 0)]
        | t0 :: ts => T.node lbl (T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0 ts)
    else
      T.leaf (some 0)
termination_by α

theorem psiB2_zero (k : ℕ) : psiB2 k 0 = T.leaf (some 0) := by
  rw [psiB2]; simp

theorem psiB2_sum (k : ℕ) {α : Ordinal.{0}} (h0 : α ≠ 0)
    (hr : α - ω ^ Ordinal.log ω α ≠ 0) :
    psiB2 k α = T.node (some 0) [psiB2 k (ω ^ Ordinal.log ω α), psiB2 k (α - ω ^ Ordinal.log ω α)] := by
  conv_lhs => rw [psiB2]
  dsimp only
  rw [dite_eq_right h0, dite_eq_left hr]

theorem psiB2_collapse_top (k : ℕ) {ξ : Ordinal.{0}} (hξ : ξ < endpoint)
    (hq_eq : ξ / weight = ((k + 1 : ℕ) : Ordinal.{0})) :
    psiB2 k (collapse ξ) = T.node none [T.map some (psi k (dig big 0 ξ))] := by
  have hc := (collapse_isLeast hξ.le).1
  obtain ⟨e, he⟩ := hc.2.1
  have hne0 : collapse ξ ≠ 0 := hc.2.2.1.1.ne'
  have hlog : ω ^ Ordinal.log ω (collapse ξ) = collapse ξ := by
    rw [he, log_opow one_lt_omega0]
  have hnot_r : ¬ collapse ξ - ω ^ Ordinal.log ω (collapse ξ) ≠ 0 := by
    rw [hlog, Ordinal.sub_self]; exact not_not.2 rfl
  have hex : ∃ ξ' < endpoint, collapse ξ' = collapse ξ := ⟨ξ, hξ, rfl⟩
  conv_lhs => rw [psiB2]
  dsimp only
  rw [dite_eq_right hne0, dite_eq_right hnot_r, dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have hξ_eq : Classical.choose hex = ξ := collapse_injective_on hspec.1.le hξ.le hspec.2
  have hq'_eq : Classical.choose (lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hspec.1)) = k + 1 :=
    Nat.cast_injective ((Classical.choose_spec (lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hspec.1))).symm.trans
      ((congrArg (· / weight) hξ_eq).trans hq_eq))
  rw [if_pos hq'_eq, hξ_eq]

theorem psiB2_collapse_low (k : ℕ) {ξ : Ordinal.{0}} (hξ : ξ < endpoint) {q : ℕ}
    (hq_eq : ξ / weight = (q : Ordinal.{0})) (hq_le : q ≤ k) :
    psiB2 k (collapse ξ) =
      match (canonDigits ξ).map (psiB2 k) with
      | [] => T.node (some ⟨q, Nat.lt_succ_of_le hq_le⟩)
                [T.leaf (some 0), T.leaf (some 0), T.leaf (some 0)]
      | t0 :: ts => T.node (some ⟨q, Nat.lt_succ_of_le hq_le⟩)
                (T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0 ts) := by
  have hc := (collapse_isLeast hξ.le).1
  obtain ⟨e, he⟩ := hc.2.1
  have hne0 : collapse ξ ≠ 0 := hc.2.2.1.1.ne'
  have hlog : ω ^ Ordinal.log ω (collapse ξ) = collapse ξ := by
    rw [he, log_opow one_lt_omega0]
  have hnot_r : ¬ collapse ξ - ω ^ Ordinal.log ω (collapse ξ) ≠ 0 := by
    rw [hlog, Ordinal.sub_self]; exact not_not.2 rfl
  have hex : ∃ ξ' < endpoint, collapse ξ' = collapse ξ := ⟨ξ, hξ, rfl⟩
  conv_lhs => rw [psiB2]
  dsimp only
  rw [dite_eq_right hne0, dite_eq_right hnot_r, dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have hξ_eq : Classical.choose hex = ξ := collapse_injective_on hspec.1.le hξ.le hspec.2
  have hq'_eq : Classical.choose (lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hspec.1)) = q :=
    Nat.cast_injective ((Classical.choose_spec (lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hspec.1))).symm.trans
      ((congrArg (· / weight) hξ_eq).trans hq_eq))
  have hne : q ≠ k + 1 := by omega
  have hcs_eq : ((canonDigits (Classical.choose hex)).attach.map fun ⟨c, _⟩ => psiB2 k c) =
      (canonDigits ξ).map (psiB2 k) := by
    calc ((canonDigits (Classical.choose hex)).attach.map fun ⟨c, _⟩ => psiB2 k c)
        = (canonDigits (Classical.choose hex)).map (psiB2 k) := by
            conv_rhs => rw [← List.attach_map_subtype_val (canonDigits (Classical.choose hex))]
            rw [List.map_map]; rfl
      _ = (canonDigits ξ).map (psiB2 k) := by rw [hξ_eq]
  simp only [hq'_eq, hne, ↓reduceIte, hq_le, ↓reduceDIte, hcs_eq]

/-- Below `Θ_{k+1}`, `psiB2 k` agrees verbatim with `T.map some ∘ psi k`. -/
theorem psiB2_eq_map_psi (k : ℕ) : ∀ {α : Ordinal.{0}},
    α < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) →
    psiB2 k α = T.map some (psi k α) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    by_cases h0 : α = 0
    · subst h0; rw [psiB2_zero, psi_zero]; rfl
    · by_cases hr : α - ω ^ Ordinal.log ω α ≠ 0
      · set p := ω ^ Ordinal.log ω α
        set r := α - p
        have hp_lt : p < α :=
          (lt_add_of_pos_right p (pos_iff_ne_zero.2 hr)).trans_eq
            (Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0))
        have hr_lt : r < α := Ordinal.sub_omega0_opow_log_lt h0
        rw [psiB2_sum k h0 hr, psi_sum k h0 hr, T.map_node]
        simp only [List.map_cons, List.map_nil]
        rw [ih p hp_lt (hp_lt.trans hα), ih r hr_lt (hr_lt.trans hα)]
      · push_neg at hr
        have hα_top : α < limitOrdinal := hα.trans (collapse_level_lt_top (k + 1))
        have hp : ω ^ Ordinal.log ω α = α := by
          have := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0)
          rwa [hr, add_zero] at this
        obtain ⟨ξ, hξ, rfl⟩ := principal_preimage hα_top ⟨Ordinal.log ω α, hp.symm⟩
        have hq_lt : ξ / weight < ((k + 1 : ℕ) : Ordinal.{0}) := by
          by_contra hge
          push_neg at hge
          have hWq_le : weight * ((k + 1 : ℕ) : Ordinal.{0}) ≤ ξ :=
            (mul_le_mul_right hge weight).trans (mul_div_le ξ weight)
          exact hα.not_ge (collapse_level_le_of_mul_le hξ hWq_le)
        obtain ⟨q, hq_eq⟩ := lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hξ)
        have hq_le : q ≤ k := by
          have : (q : Ordinal.{0}) < ((k + 1 : ℕ) : Ordinal.{0}) := hq_eq.symm ▸ hq_lt
          exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 this)
        rw [psiB2_collapse_low k hξ hq_eq hq_le, psi_collapse k hξ hq_eq]
        simp only [hq_le, ↓reduceDIte]
        have hmap : (canonDigits ξ).map (psiB2 k) = ((canonDigits ξ).map (psi k)).map (T.map some) := by
          rw [List.map_map]
          refine List.map_congr_left fun c hc => ?_
          have hc_lt := canonDigits_lt_collapse hξ hc
          exact ih c hc_lt (hc_lt.trans hα)
        rw [hmap]
        cases hm : (canonDigits ξ).map (psi k) with
        | nil => simp [T.map_node, T.leaf]
        | cons t0 ts =>
          simp only [List.map_cons, T.map_node, T.leaf, List.map_nil, psumsB2_map_some]

/-! ## 3. Structural invariants of `psiB2 k α` -/

/-- Every `none`-labeled node in `t` has exactly 1 child, and that child contains no `none`. -/
def NoneDegOne {r : ℕ} : T (Option (Fin r)) → Prop
  | .node none cs => ∃ c, cs = [c] ∧ cnt none c = 0
  | .node (some _) cs => ∀ c ∈ cs, NoneDegOne c

private theorem noneDegOne_psumsB2 {k : ℕ} {acc : T (Option (Fin (k + 1)))}
    {ts : List (T (Option (Fin (k + 1))))}
    (hacc : NoneDegOne acc) (hts : ∀ t ∈ ts, NoneDegOne t) :
    ∀ u ∈ psumsB2 acc ts, NoneDegOne u := by
  induction ts generalizing acc with
  | nil => intro u hu; simp only [psumsB2, List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu; exact hacc
  | cons t ts ih =>
    intro u hu
    simp only [psumsB2, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hacc
    · refine ih ?_ (fun x hx => hts x (List.mem_cons_of_mem _ hx)) u hu
      unfold NoneDegOne
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h
      · rw [h]; exact hacc
      · rw [h]; exact hts t (by simp)

theorem psiB2_noneDegOne (k : ℕ) (α : Ordinal.{0}) : NoneDegOne (psiB2 k α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h0 : α = 0
    · subst h0; rw [psiB2_zero]; unfold T.leaf NoneDegOne; intro c hc; simp at hc
    · by_cases hr : α - ω ^ Ordinal.log ω α ≠ 0
      · set p := ω ^ Ordinal.log ω α
        set r := α - p
        have hp_lt : p < α :=
          (lt_add_of_pos_right p (pos_iff_ne_zero.2 hr)).trans_eq
            (Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0))
        have hr_lt : r < α := Ordinal.sub_omega0_opow_log_lt h0
        rw [psiB2_sum k h0 hr]; unfold NoneDegOne
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ih p hp_lt
        · exact ih r hr_lt
      · push_neg at hr
        by_cases hex : ∃ ξ < endpoint, collapse ξ = α
        · obtain ⟨ξ, hξ, rfl⟩ := hex
          obtain ⟨q, hq_eq⟩ := lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hξ)
          by_cases htop : q = k + 1
          · rw [psiB2_collapse_top k hξ (by rw [hq_eq, htop])]; unfold NoneDegOne
            exact ⟨T.map some (psi k (dig big 0 ξ)), rfl,
              cnt_map_avoid some none (by simp) _⟩
          · by_cases hq_le : q ≤ k
            · rw [psiB2_collapse_low k hξ hq_eq hq_le]
              have hch : ∀ t ∈ (canonDigits ξ).map (psiB2 k), NoneDegOne t := by
                intro t ht
                obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
                exact ih c (canonDigits_lt_collapse hξ hc)
              cases hm : (canonDigits ξ).map (psiB2 k) with
              | nil =>
                unfold NoneDegOne; intro c hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl | rfl <;> (unfold T.leaf NoneDegOne; intro x hx; simp at hx)
              | cons t0 ts =>
                rw [hm] at hch
                unfold NoneDegOne; intro c hc
                simp only [List.mem_cons] at hc
                rcases hc with rfl | rfl | hc
                · unfold T.leaf NoneDegOne; intro x hx; simp at hx
                · unfold T.leaf NoneDegOne; intro x hx; simp at hx
                · exact noneDegOne_psumsB2 (hch t0 (by simp))
                    (fun x hx => hch x (List.mem_cons_of_mem _ hx)) c hc
            · have hne0 : collapse ξ ≠ 0 := h0
              have hnot_r : ¬ collapse ξ - ω ^ Ordinal.log ω (collapse ξ) ≠ 0 := not_not.2 hr
              have hex' : ∃ ξ' < endpoint, collapse ξ' = collapse ξ := ⟨ξ, hξ, rfl⟩
              have hpsi_eq : psiB2 k (collapse ξ) =
                  match (canonDigits (Classical.choose hex')).attach.map
                    (fun ⟨c, _⟩ => psiB2 k c) with
                  | [] => T.node (some 0) [T.leaf (some 0), T.leaf (some 0), T.leaf (some 0)]
                  | t0 :: ts => T.node (some 0) (T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0 ts) := by
                conv_lhs => rw [psiB2]
                dsimp only
                rw [dite_eq_right hne0, dite_eq_right hnot_r, dite_eq_left hex']
                have hspec := Classical.choose_spec hex'
                have hξ_eq : Classical.choose hex' = ξ :=
                  collapse_injective_on hspec.1.le hξ.le hspec.2
                have hq'_eq : Classical.choose (lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hspec.1)) = q :=
                  Nat.cast_injective ((Classical.choose_spec (lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hspec.1))).symm.trans
                    ((congrArg (· / weight) hξ_eq).trans hq_eq))
                simp only [hq'_eq, htop, ↓reduceIte, hq_le, ↓reduceDIte]
              rw [hpsi_eq]
              have hspec := Classical.choose_spec hex'
              have hch : ∀ t ∈ (canonDigits (Classical.choose hex')).attach.map
                  (fun ⟨c, _⟩ => psiB2 k c), NoneDegOne t := by
                intro t ht
                obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.1 ht
                exact ih c (hspec.2 ▸ canonDigits_lt_collapse hspec.1 hc)
              cases hm : (canonDigits (Classical.choose hex')).attach.map (fun ⟨c, _⟩ => psiB2 k c) with
              | nil =>
                unfold NoneDegOne; intro c hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl | rfl <;> (unfold T.leaf NoneDegOne; intro x hx; simp at hx)
              | cons t0 ts =>
                rw [hm] at hch
                unfold NoneDegOne; intro c hc
                simp only [List.mem_cons] at hc
                rcases hc with rfl | rfl | hc
                · unfold T.leaf NoneDegOne; intro x hx; simp at hx
                · unfold T.leaf NoneDegOne; intro x hx; simp at hx
                · exact noneDegOne_psumsB2 (hch t0 (by simp))
                    (fun x hx => hch x (List.mem_cons_of_mem _ hx)) c hc
        · have hpsi_eq : psiB2 k α = T.leaf (some 0) := by
            conv_lhs => rw [psiB2]
            dsimp only
            rw [dite_eq_right h0, dite_eq_right (not_not.2 hr), dite_eq_right hex]
          rw [hpsi_eq]; unfold T.leaf NoneDegOne; intro c hc; simp at hc

private theorem leaf0_emb_psi (k : ℕ) (γ : Ordinal.{0}) :
    T.Emb (T.leaf (0 : Fin (k + 1))) (psi k γ) := by
  induction γ using WellFoundedLT.induction with
  | ind γ ihγ =>
    by_cases hg0 : γ = 0
    · subst hg0; rw [psi_zero]; exact emb_refl' _
    · by_cases hgr : γ - ω ^ Ordinal.log ω γ ≠ 0
      · rw [psi_sum k hg0 hgr]
        exact T.Emb.root (0 : Fin (k + 1)) [] _ Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
      · push_neg at hgr
        by_cases hge : ∃ ζ < endpoint, collapse ζ = γ
        · obtain ⟨ζ, hζ, rfl⟩ := hge
          obtain ⟨q', hq'⟩ := lt_omega0.1
            ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hζ)
          rw [psi_collapse k hζ hq']
          cases (canonDigits ζ).map (psi k) with
          | nil => exact T.Emb.sub (by simp) (emb_refl' _)
          | cons _ _ => exact T.Emb.sub (by simp) (emb_refl' _)
        · have hpsi_eq : psi k γ = T.leaf 0 := by
            conv_lhs => rw [psi]
            dsimp only
            rw [dite_eq_right hg0, dite_eq_right (not_not.2 hgr), dite_eq_right hge]
          rw [hpsi_eq]; exact emb_refl' _

/-- Every `psiB2 k α` contains a `some 0`-leaf. -/
theorem leaf0_emb_psiB2 (k : ℕ) (α : Ordinal.{0}) :
    T.Emb (T.leaf (some 0)) (psiB2 k α) := by
  induction α using WellFoundedLT.induction with
  | ind α _ =>
    by_cases h0 : α = 0
    · subst h0; rw [psiB2_zero]; exact emb_refl' _
    · by_cases hr : α - ω ^ Ordinal.log ω α ≠ 0
      · rw [psiB2_sum k h0 hr]
        exact T.Emb.root (some (0 : Fin (k + 1))) [] _ Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
      · push_neg at hr
        by_cases hex : ∃ ξ < endpoint, collapse ξ = α
        · obtain ⟨ξ, hξ, rfl⟩ := hex
          obtain ⟨q, hq_eq⟩ := lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hξ)
          by_cases htop : q = k + 1
          · rw [psiB2_collapse_top k hξ (by rw [hq_eq, htop])]
            exact T.Emb.sub (by simp) (emb_map some (leaf0_emb_psi k (dig big 0 ξ)))
          · by_cases hq_le : q ≤ k
            · rw [psiB2_collapse_low k hξ hq_eq hq_le]
              cases (canonDigits ξ).map (psiB2 k) with
              | nil => exact T.Emb.sub (by simp) (emb_refl' _)
              | cons _ _ => exact T.Emb.sub (by simp) (emb_refl' _)
            · have hex' : ∃ ξ' < endpoint, collapse ξ' = collapse ξ := ⟨ξ, hξ, rfl⟩
              have hpsi_eq : psiB2 k (collapse ξ) =
                  match (canonDigits (Classical.choose hex')).attach.map
                    (fun ⟨c, _⟩ => psiB2 k c) with
                  | [] => T.node (some 0) [T.leaf (some 0), T.leaf (some 0), T.leaf (some 0)]
                  | t0 :: ts => T.node (some 0) (T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0 ts) := by
                conv_lhs => rw [psiB2]
                dsimp only
                rw [dite_eq_right h0, dite_eq_right (not_not.2 hr), dite_eq_left hex']
                have hspec := Classical.choose_spec hex'
                have hξ_eq : Classical.choose hex' = ξ :=
                  collapse_injective_on hspec.1.le hξ.le hspec.2
                have hq'_eq : Classical.choose (lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hspec.1)) = q :=
                  Nat.cast_injective ((Classical.choose_spec (lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hspec.1))).symm.trans
                    ((congrArg (· / weight) hξ_eq).trans hq_eq))
                simp only [hq'_eq, htop, ↓reduceIte, hq_le, ↓reduceDIte]
              rw [hpsi_eq]
              cases (canonDigits (Classical.choose hex')).attach.map (fun ⟨c, _⟩ => psiB2 k c) with
              | nil => exact T.Emb.sub (by simp) (emb_refl' _)
              | cons _ _ => exact T.Emb.sub (by simp) (emb_refl' _)
        · have hpsi_eq : psiB2 k α = T.leaf (some 0) := by
            conv_lhs => rw [psiB2]
            dsimp only
            rw [dite_eq_right h0, dite_eq_right (not_not.2 hr), dite_eq_right hex]
          rw [hpsi_eq]; exact emb_refl' _

/-- Any tree with a `none`-node of degree `≥ 2` cannot embed into a `NoneDegOne` tree. -/
private theorem not_emb_noneDegOne_of_deg_ge_two {r : ℕ}
    {cs : List (T (Option (Fin r)))} (hcs : 2 ≤ cs.length)
    {t : T (Option (Fin r))} (ht : NoneDegOne t) :
    ¬ T.Emb (T.node none cs) t := by
  match t with
  | .node a ds =>
    intro he
    cases a with
    | none =>
      unfold NoneDegOne at ht
      obtain ⟨c, rfl, hcnt⟩ := ht
      cases he with
      | sub hm hsub =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm
        have h1 := cnt_mono none hsub
        simp [cnt] at h1
        omega
      | root _ _ _ f hinj _ =>
        have hle := Fintype.card_le_of_injective f hinj
        simp at hle
        omega
    | some b =>
      unfold NoneDegOne at ht
      cases he with
      | sub hm hsub =>
        exact not_emb_noneDegOne_of_deg_ge_two hcs (ht _ hm) hsub
termination_by t.size
decreasing_by
  have hle := size_le_sizeL' hm
  simp [T.size]; omega

/-- No `none`-node of `t` has a `none`-descendant. -/
def NoNoneAboveNone {r : ℕ} : T (Option (Fin r)) → Prop
  | .node none cs => ∀ c ∈ cs, cnt none c = 0
  | .node (some _) cs => ∀ c ∈ cs, NoNoneAboveNone c

private theorem noNoneAboveNone_of_noneDegOne {r : ℕ} {t : T (Option (Fin r))}
    (ht : NoneDegOne t) : NoNoneAboveNone t := by
  match t with
  | .node a cs =>
    cases a with
    | none =>
      unfold NoneDegOne at ht; unfold NoNoneAboveNone
      obtain ⟨c, rfl, hcnt⟩ := ht
      intro x hx; simp at hx; subst hx; exact hcnt
    | some b =>
      unfold NoneDegOne at ht; unfold NoNoneAboveNone
      intro c hc
      exact noNoneAboveNone_of_noneDegOne (ht c hc)
termination_by t.size
decreasing_by
  have hle := size_le_sizeL' hc
  simp [T.size]; omega

private theorem not_emb_none_above_none {r : ℕ} {t : T (Option (Fin r))}
    (ht : NoNoneAboveNone t) : ¬ T.Emb (T.node none [T.leaf none]) t := by
  match t with
  | .node a ds =>
    intro he
    cases a with
    | none =>
      unfold NoNoneAboveNone at ht
      cases he with
      | sub hm hsub =>
        have h1 := cnt_mono none hsub
        have h0 := ht _ hm
        simp [cnt] at h1
        omega
      | root _ _ _ f _ hh =>
        have hsub := hh 0
        have h1 := cnt_mono none hsub
        have h0 := ht (ds.get (f 0)) (List.get_mem ds (f 0))
        simp [T.leaf, cnt, cntL] at h1
        rw [List.get_eq_getElem] at h0
        omega
    | some b =>
      unfold NoNoneAboveNone at ht
      cases he with
      | sub hm hsub => exact not_emb_none_above_none (ht _ hm) hsub
termination_by t.size
decreasing_by
  have hle := size_le_sizeL' hm
  simp [T.size]; omega

/-! ## 4. Order reflection and size bound for `psiB2 k` -/

private theorem chain_pigeonhole {L : Type} {a b : List (T L)} (hlen : a.length = b.length)
    (ha : ∀ i j (hj : j < a.length) (hij : i ≤ j), T.Emb (a[i]'(Nat.lt_of_le_of_lt hij hj)) a[j])
    (hb : ∀ i j (hj : j < b.length) (hij : i ≤ j), T.Emb (b[i]'(Nat.lt_of_le_of_lt hij hj)) b[j])
    (f : Fin a.length → Fin b.length) (hinj : Function.Injective f)
    (hmatch : ∀ i, T.Emb a[i.val] b[(f i).val]) :
    ∀ i (hi : i < a.length), T.Emb a[i] (b[i]'(hlen ▸ hi)) := by
  intro i hi
  by_contra hnot
  have hgt : ∀ j : Fin a.length, i ≤ j.val → i < (f j).val := by
    intro j hij
    by_contra hle
    push_neg at hle
    exact hnot (emb_trans' (ha i j.val j.isLt hij)
      (emb_trans' (hmatch j) (hb (f j).val i (hlen ▸ hi) hle)))
  let S : Finset (Fin a.length) := Finset.univ.filter (fun j : Fin a.length => i ≤ j.val)
  let U : Finset (Fin b.length) := Finset.univ.filter (fun m : Fin b.length => i < m.val)
  have hsub : S.image f ⊆ U := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt j (Finset.mem_filter.1 hj).2⟩
  have hcard_le : S.card ≤ U.card := by
    rw [← Finset.card_image_of_injective S hinj]
    exact Finset.card_le_card hsub
  have hS : S.card = a.length - i := by
    have hbij : S.card = (Finset.Ico i a.length).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 hj).2, j.isLt⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
        exact ⟨⟨m, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hU : U.card = b.length - (i + 1) := by
    have hbij : U.card = (Finset.Ico (i + 1) b.length).card := by
      refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
      · intro m hm; exact Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 hm).2, m.isLt⟩
      · intro m₁ _ m₂ _ h; exact Fin.ext h
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
        exact ⟨⟨m, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  omega

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  obtain ⟨v, hv⟩ := x
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem binary_cancel {L : Type} {a : L} {A B' B : T L}
    (he : T.Emb (T.node a [A, B']) (T.node a [A, B])) : T.Emb B' B := by
  cases he with
  | sub hm hsub =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hsz := emb_size_le' hsub
      simp [T.size, T.sizeL] at hsz
      omega
    · exact emb_trans' (T.Emb.sub (by simp) (emb_refl' B')) hsub
  | root _ _ _ f hinj hh =>
    have h0 := hh 0
    have h1 := hh 1
    rcases fin2_cases (f 0) with f0 | f0 <;> rcases fin2_cases (f 1) with f1 | f1
    · exact absurd (hinj (f0.trans f1.symm)) Fin.zero_ne_one
    · simpa [f1] using h1
    · simp only [f0, f1, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
      exact emb_trans' h1 h0
    · exact absurd (hinj (f0.trans f1.symm)) Fin.zero_ne_one

private theorem psiB2_size_gt_one (k : ℕ) {α : Ordinal.{0}} (h0 : α ≠ 0)
    (hα : α < secondMarker (k + 1)) : 1 < (psiB2 k α).size := by
  by_cases hr : α - ω ^ Ordinal.log ω α ≠ 0
  · rw [psiB2_sum k h0 hr]; simp [T.size, T.sizeL]
    have := T.size_pos (psiB2 k (ω ^ Ordinal.log ω α)); omega
  · push_neg at hr
    have hα_top : α < limitOrdinal := hα.trans (secondMarker_lt_limit (k + 1))
    have hp : ω ^ Ordinal.log ω α = α := by
      have := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0)
      rwa [hr, add_zero] at this
    obtain ⟨ξ, hξ, rfl⟩ := principal_preimage hα_top ⟨Ordinal.log ω α, hp.symm⟩
    obtain ⟨q, hq_eq⟩ := lt_omega0.1 ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hξ)
    rcases arg_lt_secondMarker_cases hξ hα with hlt | ⟨heq, _⟩
    · have hq_le : q ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 (hq_eq.symm ▸ hlt))
      rw [psiB2_collapse_low k hξ hq_eq hq_le]
      cases (canonDigits ξ).map (psiB2 k) with
      | nil => simp [T.size, T.sizeL, T.leaf]
      | cons t0 ts =>
        have hsz : 1 ≤ T.sizeL (psumsB2 t0 ts) := by
          have := T.size_pos t0
          have := size_le_sizeL' (psumsB2_mem_head t0 ts)
          omega
        simp only [T.size, T.sizeL, T.leaf]; omega
    · rw [psiB2_collapse_top k hξ heq]
      simp only [T.size, T.sizeL, add_zero]
      have := T.size_pos (T.map some (psi k (dig big 0 ξ))); omega

private theorem psiB2_le_of_emb (k : ℕ) : ∀ (N : ℕ) {α β : Ordinal.{0}},
    (psiB2 k β).size + (psiB2 k α).size ≤ N →
    α < secondMarker (k + 1) → β < secondMarker (k + 1) →
    T.Emb (psiB2 k β) (psiB2 k α) → β ≤ α := by
  intro N
  induction N with
  | zero =>
    intro α β hN
    have := T.size_pos (psiB2 k β); omega
  | succ N ih =>
    intro α β hN hα_lt hβ_lt hemb
    have hsz_le : (psiB2 k β).size ≤ (psiB2 k α).size := emb_size_le' hemb
    by_cases hβ0 : β = 0
    · subst hβ0; exact bot_le
    · by_cases hα0 : α = 0
      · subst hα0
        rw [psiB2_zero] at hsz_le
        have := psiB2_size_gt_one k hβ0 hβ_lt
        simp [T.leaf, T.size, T.sizeL] at hsz_le; omega
      · have hlt_left : ∀ γ < secondMarker (k + 1),
            (psiB2 k γ).size < (psiB2 k β).size →
            T.Emb (psiB2 k γ) (psiB2 k α) → γ < α := by
          intro γ hγ hsz hge
          have hle := ih (by omega) hα_lt hγ hge
          refine lt_of_le_of_ne hle fun heq => ?_
          subst heq; omega
        have hlt_right : ∀ γ < secondMarker (k + 1),
            (psiB2 k γ).size < (psiB2 k α).size →
            T.Emb (psiB2 k β) (psiB2 k γ) → β ≤ γ := by
          intro γ hγ hsz hge
          exact ih (by omega) hγ hβ_lt hge
        by_cases hβr : β - ω ^ Ordinal.log ω β ≠ 0
        · set p := ω ^ Ordinal.log ω β
          set r := β - p
          have hβ_eq : p + r = β := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hβ0)
          have hp_lt : p < β := (lt_add_of_pos_right p (pos_iff_ne_zero.2 hβr)).trans_eq hβ_eq
          have hr_lt : r < β := Ordinal.sub_omega0_opow_log_lt hβ0
          have hψβ : psiB2 k β = T.node (some 0) [psiB2 k p, psiB2 k r] := psiB2_sum k hβ0 hβr
          have hsz_p : (psiB2 k p).size < (psiB2 k β).size := by
            rw [hψβ]; simp [T.size, T.sizeL]; have := T.size_pos (psiB2 k r); omega
          have hsz_r : (psiB2 k r).size < (psiB2 k β).size := by
            rw [hψβ]; simp [T.size, T.sizeL]; have := T.size_pos (psiB2 k p); omega
          by_cases hαr : α - ω ^ Ordinal.log ω α ≠ 0
          · set p' := ω ^ Ordinal.log ω α
            set r' := α - p'
            have hα_eq : p' + r' = α := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hα0)
            have hp'_lt : p' < α := (lt_add_of_pos_right p' (pos_iff_ne_zero.2 hαr)).trans_eq hα_eq
            have hr'_lt : r' < α := Ordinal.sub_omega0_opow_log_lt hα0
            have hψα : psiB2 k α = T.node (some 0) [psiB2 k p', psiB2 k r'] := psiB2_sum k hα0 hαr
            rw [hψβ, hψα] at hemb
            cases hemb with
            | sub hm hsub =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · have hsz : (psiB2 k p').size < (psiB2 k α).size := by
                  rw [hψα]; simp [T.size, T.sizeL]; have := T.size_pos (psiB2 k r'); omega
                exact (hlt_right p' (hp'_lt.trans hα_lt) hsz (hψβ ▸ hsub)).trans hp'_lt.le
              · have hsz : (psiB2 k r').size < (psiB2 k α).size := by
                  rw [hψα]; simp [T.size, T.sizeL]; have := T.size_pos (psiB2 k p'); omega
                exact (hlt_right r' (hr'_lt.trans hα_lt) hsz (hψβ ▸ hsub)).trans hr'_lt.le
            | root _ _ _ f hinj hh =>
              have h0 := hh 0
              have h1 := hh 1
              rcases fin2_cases (f 0) with f0 | f0 <;> rcases fin2_cases (f 1) with f1 | f1
              · exact absurd (hinj (f0.trans f1.symm)) Fin.zero_ne_one
              · simp only [f0, f1, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
                have hp_le : p ≤ p' := ih (by
                  have : (psiB2 k p').size < (psiB2 k α).size := by
                    rw [hψα]; simp [T.size, T.sizeL]; have := T.size_pos (psiB2 k r'); omega
                  omega) (hp'_lt.trans hα_lt) (hp_lt.trans hβ_lt) h0
                have hr_le : r ≤ r' := ih (by
                  have : (psiB2 k r').size < (psiB2 k α).size := by
                    rw [hψα]; simp [T.size, T.sizeL]; have := T.size_pos (psiB2 k p'); omega
                  omega) (hr'_lt.trans hα_lt) (hr_lt.trans hβ_lt) h1
                rw [← hβ_eq, ← hα_eq]
                exact add_le_add hp_le hr_le
              · simp only [f0, f1, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
                have hp_le : p ≤ r' := ih (by
                  have : (psiB2 k r').size < (psiB2 k α).size := by
                    rw [hψα]; simp [T.size, T.sizeL]; have := T.size_pos (psiB2 k p'); omega
                  omega) (hr'_lt.trans hα_lt) (hp_lt.trans hβ_lt) h0
                have hr_le : r ≤ p' := ih (by
                  have : (psiB2 k p').size < (psiB2 k α).size := by
                    rw [hψα]; simp [T.size, T.sizeL]; have := T.size_pos (psiB2 k r'); omega
                  omega) (hp'_lt.trans hα_lt) (hr_lt.trans hβ_lt) h1
                have hr'_lt_succ : r' < ω ^ (Ordinal.log ω α + 1) := by
                  have hlt := lt_opow_succ_log_self one_lt_omega0 α
                  rw [Order.succ_eq_add_one] at hlt
                  exact hr'_lt.trans hlt
                have hlog_lt : Ordinal.log ω β < Ordinal.log ω α + 1 :=
                  (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (hp_le.trans_lt hr'_lt_succ)
                have hlog_le : Ordinal.log ω β ≤ Ordinal.log ω α := Order.le_of_lt_add_one hlog_lt
                rw [← hβ_eq, ← hα_eq]
                rcases lt_or_eq_of_le hlog_le with hlt_log | heq_log
                · have hp_lt_p' : p < p' := (isNormal_opow one_lt_omega0).strictMono hlt_log
                  calc p + r ≤ p + p' := add_le_add_right hr_le p
                    _ = p' := (isPrincipal_add_omega0_opow _).add_eq_right_of_le hp_lt_p' le_rfl
                    _ ≤ p' + r' := le_self_add
                · have hp_eq_p' : p = p' := by simp only [p, p', heq_log]
                  rw [hp_eq_p'] at hp_le ⊢
                  exact add_le_add_right (hr_le.trans hp_le) p'
              · exact absurd (hinj (f0.trans f1.symm)) Fin.zero_ne_one
          · push Not at hαr
            have hα_princ : ω ^ Ordinal.log ω α = α := by
              have := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hα0)
              rwa [hαr, add_zero] at this
            have hp_emb : T.Emb (psiB2 k p) (psiB2 k α) :=
              emb_trans' (by rw [hψβ]; exact T.Emb.sub (by simp) (emb_refl' _)) hemb
            have hr_emb : T.Emb (psiB2 k r) (psiB2 k α) :=
              emb_trans' (by rw [hψβ]; exact T.Emb.sub (by simp) (emb_refl' _)) hemb
            have hp_lt_α : p < ω ^ Ordinal.log ω α := hα_princ.symm ▸ hlt_left p (hp_lt.trans hβ_lt) hsz_p hp_emb
            have hr_lt_α : r < ω ^ Ordinal.log ω α := hα_princ.symm ▸ hlt_left r (hr_lt.trans hβ_lt) hsz_r hr_emb
            rw [← hβ_eq, ← hα_princ]
            exact (isPrincipal_add_omega0_opow _ hp_lt_α hr_lt_α).le
        · push_neg at hβr
          have hβ_princ : ω ^ Ordinal.log ω β = β := by
            have := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hβ0)
            rwa [hβr, add_zero] at this
          obtain ⟨ζ, hζ, rfl⟩ := principal_preimage (hβ_lt.trans (secondMarker_lt_limit (k + 1)))
            ⟨Ordinal.log ω β, hβ_princ.symm⟩
          by_cases hαr : α - ω ^ Ordinal.log ω α ≠ 0
          · set p' := ω ^ Ordinal.log ω α
            set r' := α - p'
            have hα_eq : p' + r' = α := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hα0)
            have hp'_lt : p' < α := (lt_add_of_pos_right p' (pos_iff_ne_zero.2 hαr)).trans_eq hα_eq
            have hr'_lt : r' < α := Ordinal.sub_omega0_opow_log_lt hα0
            have hψα : psiB2 k α = T.node (some 0) [psiB2 k p', psiB2 k r'] := psiB2_sum k hα0 hαr
            have hsub_only : ∃ c ∈ [psiB2 k p', psiB2 k r'], T.Emb (psiB2 k (collapse ζ)) c := by
              rcases arg_lt_secondMarker_cases hζ hβ_lt with hq'_lt | ⟨hq'_eq, _⟩
              · obtain ⟨q', hq'_nat⟩ := lt_omega0.1
                  ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hζ)
                have hq'_le : q' ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 (hq'_nat.symm ▸ hq'_lt))
                have hψβ := psiB2_collapse_low k hζ hq'_nat hq'_le
                rw [hψβ, hψα] at hemb
                cases hm : (canonDigits ζ).map (psiB2 k) with
                | nil =>
                  rw [hm] at hemb
                  cases hemb with
                  | sub hm' hsub => exact ⟨_, hm', by rw [hψβ, hm]; exact hsub⟩
                  | root _ _ _ f hinj _ =>
                    have := Fintype.card_le_of_injective f hinj; simp at this
                | cons t0' ts' =>
                  rw [hm] at hemb
                  cases hemb with
                  | sub hm' hsub => exact ⟨_, hm', by rw [hψβ, hm]; exact hsub⟩
                  | root _ _ _ f hinj _ =>
                    have := Fintype.card_le_of_injective f hinj
                    simp [psumsB2_length] at this
              · have hψβ := psiB2_collapse_top k hζ hq'_eq
                rw [hψβ, hψα] at hemb
                cases hemb with
                | sub hm' hsub => exact ⟨_, hm', by rw [hψβ]; exact hsub⟩
            obtain ⟨c, hc, hsub⟩ := hsub_only
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · have hsz : (psiB2 k p').size < (psiB2 k α).size := by
                rw [hψα]; simp [T.size, T.sizeL]; have := T.size_pos (psiB2 k r'); omega
              exact (hlt_right p' (hp'_lt.trans hα_lt) hsz hsub).trans hp'_lt.le
            · have hsz : (psiB2 k r').size < (psiB2 k α).size := by
                rw [hψα]; simp [T.size, T.sizeL]; have := T.size_pos (psiB2 k p'); omega
              exact (hlt_right r' (hr'_lt.trans hα_lt) hsz hsub).trans hr'_lt.le
          · push_neg at hαr
            have hα_princ : ω ^ Ordinal.log ω α = α := by
              have := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω hα0)
              rwa [hαr, add_zero] at this
            obtain ⟨ξ, hξ, rfl⟩ := principal_preimage (hα_lt.trans (secondMarker_lt_limit (k + 1)))
              ⟨Ordinal.log ω α, hα_princ.symm⟩
            have h_psums_descend : ∀ (acc : T (Option (Fin (k + 1))))
                (ts : List (T (Option (Fin (k + 1)))))
                (u : T (Option (Fin (k + 1)))),
                u ∈ psumsB2 acc ts →
                T.Emb (psiB2 k (collapse ζ)) u →
                (T.Emb (psiB2 k (collapse ζ)) acc ∨ ∃ t ∈ ts, T.Emb (psiB2 k (collapse ζ)) t) := by
              intro acc ts
              induction ts generalizing acc with
              | nil =>
                intro u hu hsub; simp only [psumsB2, List.mem_cons, List.not_mem_nil, or_false] at hu
                subst hu; exact Or.inl hsub
              | cons t ts iht =>
                intro u hu hsub
                simp only [psumsB2, List.mem_cons] at hu
                rcases hu with rfl | hu
                · exact Or.inl hsub
                · rcases iht _ u hu hsub with hbin | ⟨t', ht', ht'e⟩
                  · have hnot_root : ∃ c ∈ [acc, t], T.Emb (psiB2 k (collapse ζ)) c := by
                      rcases arg_lt_secondMarker_cases hζ hβ_lt with hq'_lt | ⟨hq'_eq, _⟩
                      · obtain ⟨q', hq'_nat⟩ := lt_omega0.1
                          ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hζ)
                        have hq'_le : q' ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 (hq'_nat.symm ▸ hq'_lt))
                        have hψβ := psiB2_collapse_low k hζ hq'_nat hq'_le
                        rw [hψβ] at hbin
                        cases hm : (canonDigits ζ).map (psiB2 k) with
                        | nil =>
                          rw [hm] at hbin
                          cases hbin with
                          | sub hm' hs => exact ⟨_, hm', by rw [hψβ, hm]; exact hs⟩
                          | root _ _ _ f hinj _ =>
                            have := Fintype.card_le_of_injective f hinj; simp at this
                        | cons t0' ts' =>
                          rw [hm] at hbin
                          cases hbin with
                          | sub hm' hs => exact ⟨_, hm', by rw [hψβ, hm]; exact hs⟩
                          | root _ _ _ f hinj _ =>
                            have := Fintype.card_le_of_injective f hinj
                            simp [psumsB2_length] at this
                      · have hψβ := psiB2_collapse_top k hζ hq'_eq
                        rw [hψβ] at hbin
                        cases hbin with
                        | sub hm' hs => exact ⟨_, hm', by rw [hψβ]; exact hs⟩
                    obtain ⟨c, hc, hce⟩ := hnot_root
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                    rcases hc with h | h
                    · rw [h] at hce; exact Or.inl hce
                    · rw [h] at hce; exact Or.inr ⟨t, by simp, hce⟩
                  · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', ht'e⟩
            rcases arg_lt_secondMarker_cases hζ hβ_lt with hq'_lt | ⟨hq'_eq, hmod'_lt⟩ <;>
              rcases arg_lt_secondMarker_cases hξ hα_lt with hq_lt | ⟨hq_eq, hmod_lt⟩
            · -- Case 1 vs Case 1 (`q' ≤ k`, `q ≤ k`)
              obtain ⟨q', hq'_nat⟩ := lt_omega0.1
                ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hζ)
              obtain ⟨q, hq_nat⟩ := lt_omega0.1
                ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hξ)
              have hq'_le : q' ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 (hq'_nat.symm ▸ hq'_lt))
              have hq_le : q ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 (hq_nat.symm ▸ hq_lt))
              have hψβ := psiB2_collapse_low k hζ hq'_nat hq'_le
              have hψα := psiB2_collapse_low k hξ hq_nat hq_le
              have hne_nil_ζ : (canonDigits ζ).map (psiB2 k) ≠ [] := by
                intro h; have := congrArg List.length h; simp [canonDigits_length] at this
              have hne_nil_ξ : (canonDigits ξ).map (psiB2 k) ≠ [] := by
                intro h; have := congrArg List.length h; simp [canonDigits_length] at this
              obtain ⟨t0', ts', hmap'⟩ := List.exists_cons_of_ne_nil hne_nil_ζ
              obtain ⟨t0, ts, hmap⟩ := List.exists_cons_of_ne_nil hne_nil_ξ
              rw [hmap'] at hψβ; rw [hmap] at hψα
              dsimp only at hψβ hψα
              rw [hψβ, hψα] at hemb
              cases hemb with
              | sub hm hsub =>
                simp only [List.mem_cons] at hm
                rcases hm with rfl | rfl | hm
                · have hsz := emb_size_le' hsub
                  have := psiB2_size_gt_one k hβ0 hβ_lt
                  rw [hψβ] at this
                  simp [T.leaf, T.size, T.sizeL] at hsz
                · have hsz := emb_size_le' hsub
                  have := psiB2_size_gt_one k hβ0 hβ_lt
                  rw [hψβ] at this
                  simp [T.leaf, T.size, T.sizeL] at hsz
                · have hdesc := h_psums_descend t0 ts _ hm (hψβ ▸ hsub)
                  have hmem_map : ∃ c ∈ canonDigits ξ, T.Emb (psiB2 k (collapse ζ)) (psiB2 k c) := by
                    rcases hdesc with h0' | ⟨t', ht', ht'e⟩
                    · have : t0 ∈ (canonDigits ξ).map (psiB2 k) := by rw [hmap]; simp
                      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 this
                      exact ⟨c, hc, h0'⟩
                    · have : t' ∈ (canonDigits ξ).map (psiB2 k) := by rw [hmap]; exact List.mem_cons_of_mem _ ht'
                      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 this
                      exact ⟨c, hc, ht'e⟩
                  obtain ⟨c, hc, hce⟩ := hmem_map
                  have hc_lt : c < collapse ξ := canonDigits_lt_collapse hξ hc
                  have hsz_c : (psiB2 k c).size < (psiB2 k (collapse ξ)).size := by
                    rw [hψα]
                    have hmem : psiB2 k c ∈ t0 :: ts := by rw [← hmap]; exact List.mem_map_of_mem hc
                    simp only [List.mem_cons] at hmem
                    rcases hmem with h1 | hmem
                    · have := size_le_sizeL' (ts := T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0 ts)
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (psumsB2_mem_head t0 ts)))
                      rw [h1]; simp [T.size]; omega
                    · obtain ⟨ri, hri, hreq⟩ := List.getElem_of_mem hmem
                      have hle := (emb_size_le' (hreq ▸ psumsB2_elem_emb t0 ts ri hri)).trans
                        (size_le_sizeL' (ts := T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0 ts)
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _))))
                      simp [T.size]; omega
                  exact (hlt_right c (hc_lt.trans hα_lt) hsz_c hce).trans hc_lt.le
              | root _ _ _ f hinj hmatch =>
                have hdig_lt : ∀ j, dig big j ζ < collapse ξ := by
                  intro j
                  by_cases hj : j ≤ polyDeg ζ
                  · have hc' : dig big j ζ ∈ canonDigits ζ := by
                      unfold canonDigits
                      rw [List.mem_ofFn]
                      exact ⟨⟨polyDeg ζ - j, by omega⟩, by dsimp; congr 1; omega⟩
                    have hmem : psiB2 k (dig big j ζ) ∈ t0' :: ts' := by
                      rw [← hmap']; exact List.mem_map_of_mem hc'
                    have he_c' : T.Emb (psiB2 k (dig big j ζ)) (psiB2 k (collapse ζ)) := by
                      rw [hψβ]
                      simp only [List.mem_cons] at hmem
                      rcases hmem with h1 | hmem
                      · exact T.Emb.sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (psumsB2_mem_head t0' ts')))
                          (by rw [h1]; exact emb_refl' t0')
                      · obtain ⟨ri, hri, hreq⟩ := List.getElem_of_mem hmem
                        exact T.Emb.sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _)))
                          (hreq ▸ psumsB2_elem_emb t0' ts' ri hri)
                    have hsz_c' : (psiB2 k (dig big j ζ)).size < (psiB2 k (collapse ζ)).size := by
                      rw [hψβ]
                      simp only [List.mem_cons] at hmem
                      rcases hmem with h1 | hmem
                      · have := size_le_sizeL' (ts := T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0' ts')
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (psumsB2_mem_head t0' ts')))
                        rw [h1]; simp [T.size]; omega
                      · obtain ⟨ri, hri, hreq⟩ := List.getElem_of_mem hmem
                        have hle := (emb_size_le' (hreq ▸ psumsB2_elem_emb t0' ts' ri hri)).trans
                          (size_le_sizeL' (ts := T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0' ts')
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _))))
                        simp only [T.size]; omega
                    exact hlt_left (dig big j ζ) ((canonDigits_lt_collapse hζ hc').trans hβ_lt) hsz_c'
                      (emb_trans' he_c' (by rw [hψβ, hψα]; exact T.Emb.root _ _ _ f hinj hmatch))
                  · push_neg at hj
                    have h0 : dig big j ζ = 0 := by
                      rw [← dig_mod_weight']
                      exact dig_eq_zero_of_lt goodOmega_omegaOne
                        ((polyDeg_spec ζ).trans_le (pow_le_pow' goodOmega_omegaOne (by omega)))
                    rw [h0]; exact pos_iff_ne_zero.2 hα0
                have hlt_of_arg : ζ < ξ → collapse ζ ≤ collapse ξ := by
                  intro hζξ
                  refine ((collapse_lt_iff hζξ hξ.le).2 ?_).le
                  by_cases hbig_ξ : big ≤ ξ
                  · have hce := high_candidate_epsilon hbig_ξ (collapse_isLeast hξ.le).1
                    exact (affordable_epsilon hζ.le hce).2 hdig_lt
                  · push_neg at hbig_ξ
                    have hζ_big : ζ < big := hζξ.trans hbig_ξ
                    rw [affordable_small hζ_big]
                    have hd0 : dig big 0 ζ = ζ := by rw [dig_zero, mod_eq_of_lt hζ_big]
                    exact hd0 ▸ hdig_lt 0
                have hlen_le : polyDeg ζ ≤ polyDeg ξ := by
                  have hcard := Fintype.card_le_of_injective f hinj
                  simp only [Fintype.card_fin, List.length_cons, psumsB2_length] at hcard
                  have h1 : ts'.length + 1 = polyDeg ζ + 1 := by
                    have := congrArg List.length hmap'; simp [canonDigits_length] at this; omega
                  have h2 : ts.length + 1 = polyDeg ξ + 1 := by
                    have := congrArg List.length hmap; simp [canonDigits_length] at this; omega
                  omega
                rcases lt_or_eq_of_le hlen_le with hdeg_lt | hdeg_eq
                · have hmod_lt : ζ % weight < ξ % weight := by
                    have hpos : 0 < polyDeg ξ := by omega
                    calc ζ % weight < big ^ (polyDeg ζ + 1) := polyDeg_spec ζ
                      _ ≤ big ^ polyDeg ξ := pow_le_pow' goodOmega_omegaOne (by omega)
                      _ ≤ ξ % weight := polyDeg_pos_le hpos
                  have hζξ : ζ < ξ := by
                    rw [← div_add_mod ζ weight, ← div_add_mod ξ weight, hq'_nat, hq_nat]
                    exact (add_lt_add_iff_left _).2 hmod_lt
                  exact hlt_of_arg hζξ
                · by_cases hall : ∀ i ≤ polyDeg ζ,
                      dig big (polyDeg ζ - i) ζ = dig big (polyDeg ξ - i) ξ
                  · have hmod_eq : ζ % weight = ξ % weight := by
                      refine mod_eq_of_dig_eq' (polyDeg ζ) (polyDeg_spec ζ)
                        (hdeg_eq ▸ polyDeg_spec ξ) fun j hj => ?_
                      rw [dig_mod_weight', dig_mod_weight']
                      have := hall (polyDeg ζ - j) (by omega)
                      rwa [show polyDeg ζ - (polyDeg ζ - j) = j by omega,
                        show polyDeg ξ - (polyDeg ζ - j) = j by omega] at this
                    have hζ_eq : ζ = ξ := by
                      rw [← div_add_mod ζ weight, ← div_add_mod ξ weight, hq'_nat, hq_nat, hmod_eq]
                    rw [hζ_eq]
                  · push_neg at hall
                    have hex_diff : ∃ i, i ≤ polyDeg ζ ∧
                        dig big (polyDeg ζ - i) ζ ≠ dig big (polyDeg ξ - i) ξ := hall
                    let i₀ := Nat.find hex_diff
                    have hi₀_spec := Nat.find_spec hex_diff
                    have hi₀_le : i₀ ≤ polyDeg ζ := hi₀_spec.1
                    have hi₀_ne : dig big (polyDeg ζ - i₀) ζ ≠ dig big (polyDeg ξ - i₀) ξ := hi₀_spec.2
                    have hi₀_pre : ∀ j < i₀, dig big (polyDeg ζ - j) ζ = dig big (polyDeg ξ - j) ξ := by
                      intro j hj
                      by_contra hne
                      exact Nat.find_min hex_diff hj ⟨by omega, hne⟩
                    have hts_len : ts'.length = ts.length := by
                      have h1 := congrArg List.length hmap'
                      have h2 := congrArg List.length hmap
                      simp [canonDigits_length] at h1 h2; omega
                    have hch_len : (T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0' ts').length =
                        (T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0 ts).length := by
                      simp [psumsB2_length, hts_len]
                    have hchain : ∀ (a0 : T (Option (Fin (k + 1)))) (as : List (T (Option (Fin (k + 1))))),
                        T.Emb (T.leaf (some 0)) a0 →
                        ∀ i j (hj : j < (T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 a0 as).length)
                          (hij : i ≤ j),
                          T.Emb ((T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 a0 as)[i]'(Nat.lt_of_le_of_lt hij hj))
                            ((T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 a0 as)[j]'hj) := by
                      intro a0 as ha0 i j hj hij
                      cases i with
                      | zero =>
                        cases j with
                        | zero => exact emb_refl' _
                        | succ j =>
                          cases j with
                          | zero => exact emb_refl' _
                          | succ j =>
                            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                            exact emb_trans' ha0 (psumsB2_head_emb a0 as _ (List.getElem_mem _))
                      | succ i =>
                        cases i with
                        | zero =>
                          cases j with
                          | zero => omega
                          | succ j =>
                            cases j with
                            | zero => exact emb_refl' _
                            | succ j =>
                              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                              exact emb_trans' ha0 (psumsB2_head_emb a0 as _ (List.getElem_mem _))
                        | succ i =>
                          cases j with
                          | zero => omega
                          | succ j =>
                            cases j with
                            | zero => omega
                            | succ j =>
                              simp only [List.getElem_cons_succ]
                              exact psumsB2_chain a0 as i j (by simp at hj; exact hj) (by omega)
                    have ht0'_0 : T.Emb (T.leaf (some 0)) t0' := by
                      have : t0' ∈ (canonDigits ζ).map (psiB2 k) := by rw [hmap']; simp
                      obtain ⟨c, _, rfl⟩ := List.mem_map.1 this
                      exact leaf0_emb_psiB2 k c
                    have ht0_0 : T.Emb (T.leaf (some 0)) t0 := by
                      have : t0 ∈ (canonDigits ξ).map (psiB2 k) := by rw [hmap]; simp
                      obtain ⟨c, _, rfl⟩ := List.mem_map.1 this
                      exact leaf0_emb_psiB2 k c
                    have hpig := chain_pigeonhole hch_len (hchain t0' ts' ht0'_0)
                      (hchain t0 ts ht0_0) f hinj (fun i => by simpa [List.get_eq_getElem] using hmatch i)
                    have hps_emb : ∀ j (hj : j ≤ polyDeg ζ),
                        T.Emb ((psumsB2 t0' ts')[j]'(by
                          have h1 := congrArg List.length hmap'; simp [canonDigits_length] at h1
                          rw [psumsB2_length]; omega))
                          ((psumsB2 t0 ts)[j]'(by
                          have h2 := congrArg List.length hmap; simp [canonDigits_length] at h2
                          rw [psumsB2_length]; omega)) := by
                      intro j hj
                      have h1 := congrArg List.length hmap'; simp [canonDigits_length] at h1
                      have := hpig (j + 2) (by simp [psumsB2_length]; omega)
                      simpa only [List.getElem_cons_succ] using this
                    have hget_map' : ∀ j (hj : j ≤ polyDeg ζ),
                        (t0' :: ts')[j]'(by
                          have h1 := congrArg List.length hmap'
                          simp only [List.length_map, canonDigits_length] at h1; omega) =
                          psiB2 k (dig big (polyDeg ζ - j) ζ) := by
                      intro j hj
                      have h1 : (canonDigits ζ).map (psiB2 k) = t0' :: ts' := hmap'
                      simp only [← h1, List.getElem_map, canonDigits, List.getElem_ofFn]
                    have hget_map : ∀ j (hj : j ≤ polyDeg ξ),
                        (t0 :: ts)[j]'(by
                          have h2 := congrArg List.length hmap
                          simp only [List.length_map, canonDigits_length] at h2; omega) =
                          psiB2 k (dig big (polyDeg ξ - j) ξ) := by
                      intro j hj
                      have h2 : (canonDigits ξ).map (psiB2 k) = t0 :: ts := hmap
                      simp only [← h2, List.getElem_map, canonDigits, List.getElem_ofFn]
                    have hψ_emb : T.Emb (psiB2 k (dig big (polyDeg ζ - i₀) ζ))
                        (psiB2 k (dig big (polyDeg ξ - i₀) ξ)) := by
                      cases hi₀_zero : i₀ with
                      | zero =>
                        have h0 := hps_emb 0 (by omega)
                        have h1' : (psumsB2 t0' ts')[0]'(by rw [psumsB2_length]; omega) = t0' := by
                          cases ts' <;> rfl
                        have h1 : (psumsB2 t0 ts)[0]'(by rw [psumsB2_length]; omega) = t0 := by
                          cases ts <;> rfl
                        rw [h1', h1] at h0
                        have hg' := hget_map' 0 (by omega)
                        have hg := hget_map 0 (by omega)
                        simp only [List.getElem_cons_zero] at hg' hg
                        rwa [← hg', ← hg]
                      | succ j =>
                        have hlen' : j < ts'.length := by
                          have h1 := congrArg List.length hmap'; simp [canonDigits_length] at h1; omega
                        have hlen : j < ts.length := by omega
                        have he_j := hps_emb (j + 1) (by omega)
                        rw [psumsB2_getElem_succ t0' ts' j hlen',
                            psumsB2_getElem_succ t0 ts j hlen] at he_j
                        have hpre_eq : (psumsB2 t0' ts')[j]'(by rw [psumsB2_length]; omega) =
                            (psumsB2 t0 ts)[j]'(by rw [psumsB2_length]; omega) := by
                          have hpre : ∀ m (hm : m ≤ j),
                              (psumsB2 t0' ts')[m]'(by rw [psumsB2_length]; omega) =
                              (psumsB2 t0 ts)[m]'(by rw [psumsB2_length]; omega) := by
                            intro m
                            induction m with
                            | zero =>
                              intro _
                              have h1' : (psumsB2 t0' ts')[0]'(by rw [psumsB2_length]; omega) = t0' := by
                                cases ts' <;> rfl
                              have h1 : (psumsB2 t0 ts)[0]'(by rw [psumsB2_length]; omega) = t0 := by
                                cases ts <;> rfl
                              rw [h1', h1]
                              have hg' := hget_map' 0 (by omega)
                              have hg := hget_map 0 (by omega)
                              simp only [List.getElem_cons_zero] at hg' hg
                              rw [hg', hg, hi₀_pre 0 (by omega)]
                            | succ m ihm =>
                              intro hm
                              rw [psumsB2_getElem_succ t0' ts' m (by omega),
                                  psumsB2_getElem_succ t0 ts m (by omega), ihm (by omega)]
                              congr 1; congr 1; congr 1
                              have hg' := hget_map' (m + 1) (by omega)
                              have hg := hget_map (m + 1) (by omega)
                              simp only [List.getElem_cons_succ] at hg' hg
                              rw [hg', hg, hi₀_pre (m + 1) (by omega)]
                          exact hpre j le_rfl
                        rw [hpre_eq] at he_j
                        have hbc := binary_cancel he_j
                        have hg' := hget_map' (j + 1) (by omega)
                        have hg := hget_map (j + 1) (by omega)
                        simp only [List.getElem_cons_succ] at hg' hg
                        rwa [← hg', ← hg]
                    have hd_lt_β : dig big (polyDeg ζ - i₀) ζ < collapse ζ :=
                      canonDigits_lt_collapse hζ (by
                        unfold canonDigits; rw [List.mem_ofFn]; exact ⟨⟨i₀, by omega⟩, rfl⟩)
                    have hd_lt_α : dig big (polyDeg ξ - i₀) ξ < collapse ξ :=
                      canonDigits_lt_collapse hξ (by
                        unfold canonDigits; rw [List.mem_ofFn]; exact ⟨⟨i₀, by omega⟩, rfl⟩)
                    have hsz_in : ∀ (a0 : T (Option (Fin (k + 1))))
                        (as : List (T (Option (Fin (k + 1)))))
                        (u : T (Option (Fin (k + 1)))),
                        u ∈ a0 :: as →
                        ∀ lbl, u.size < (T.node lbl (T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 a0 as)).size := by
                      intro a0 as u hu lbl
                      simp only [List.mem_cons] at hu
                      rcases hu with rfl | hu
                      · have := size_le_sizeL' (ts := T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 u as)
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (psumsB2_mem_head u as)))
                        simp [T.size]; omega
                      · obtain ⟨ri, hri, rfl⟩ := List.getElem_of_mem hu
                        have hle := (emb_size_le' (psumsB2_elem_emb a0 as ri hri)).trans
                          (size_le_sizeL' (ts := T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 a0 as)
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _))))
                        simp [T.size]; omega
                    have hsz_d' : (psiB2 k (dig big (polyDeg ζ - i₀) ζ)).size < (psiB2 k (collapse ζ)).size := by
                      rw [hψβ]
                      exact hsz_in t0' ts' _ (by rw [← hget_map' i₀ hi₀_le]; exact List.getElem_mem _) _
                    have hsz_d : (psiB2 k (dig big (polyDeg ξ - i₀) ξ)).size < (psiB2 k (collapse ξ)).size := by
                      rw [hψα]
                      exact hsz_in t0 ts _ (by rw [← hget_map i₀ (by omega)]; exact List.getElem_mem _) _
                    have hd_le := ih (by omega) (hd_lt_α.trans hα_lt) (hd_lt_β.trans hβ_lt) hψ_emb
                    have hd_lt : dig big (polyDeg ζ - i₀) ζ < dig big (polyDeg ξ - i₀) ξ :=
                      lt_of_le_of_ne hd_le hi₀_ne
                    have hmod_lt : ζ % weight < ξ % weight := by
                      refine mod_lt_of_top_diff' (polyDeg ζ) (polyDeg_spec ζ) (hdeg_eq ▸ polyDeg_spec ξ)
                        (j := polyDeg ζ - i₀) (by omega) (fun m hm1 hm2 => ?_) ?_
                      · rw [dig_mod_weight', dig_mod_weight']
                        have := hi₀_pre (polyDeg ζ - m) (by omega)
                        rwa [show polyDeg ζ - (polyDeg ζ - m) = m by omega,
                          show polyDeg ξ - (polyDeg ζ - m) = m by omega] at this
                      · rw [dig_mod_weight', dig_mod_weight']
                        simpa only [hdeg_eq] using hd_lt
                    have hζξ : ζ < ξ := by
                      rw [← div_add_mod ζ weight, ← div_add_mod ξ weight, hq'_nat, hq_nat]
                      exact (add_lt_add_iff_left _).2 hmod_lt
                    exact hlt_of_arg hζξ
            · -- Case 1 (`β` has `q' ≤ k`) vs Case 2 (`α` has `q = k + 1`)
              obtain ⟨q', hq'_nat⟩ := lt_omega0.1
                ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hζ)
              have hq'_le : q' ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 (hq'_nat.symm ▸ hq'_lt))
              have hψβ := psiB2_collapse_low k hζ hq'_nat hq'_le
              have hψα := psiB2_collapse_top k hξ hq_eq
              rw [hψβ, hψα] at hemb
              have hsub : T.Emb (psiB2 k (collapse ζ)) (T.map some (psi k (dig big 0 ξ))) := by
                cases hm : (canonDigits ζ).map (psiB2 k) with
                | nil =>
                  rw [hm] at hemb
                  cases hemb with
                  | sub hm' hs =>
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'; subst hm'
                    rw [hψβ, hm]; exact hs
                | cons _ _ =>
                  rw [hm] at hemb
                  cases hemb with
                  | sub hm' hs =>
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'; subst hm'
                    rw [hψβ, hm]; exact hs
              have hd0_eq : dig big 0 ξ = ξ % weight := by
                rw [← dig_mod_weight', dig_zero,
                  mod_eq_of_lt (hmod_lt.trans ((collapse_level_lt_top (k + 1)).trans top_lt_big))]
              have hc0_lt_Th : dig big 0 ξ < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) := by
                rwa [hd0_eq]
              have hc0_eq : T.map some (psi k (dig big 0 ξ)) = psiB2 k (dig big 0 ξ) :=
                (psiB2_eq_map_psi k hc0_lt_Th).symm
              rw [hc0_eq] at hsub
              have hsz_c0 : (psiB2 k (dig big 0 ξ)).size < (psiB2 k (collapse ξ)).size := by
                rw [hψα, hc0_eq]; simp [T.size, T.sizeL]
              have hc0_lt_α : dig big 0 ξ < collapse ξ :=
                hc0_lt_Th.trans_le (collapse_level_le_of_mul_le hξ (hq_eq ▸ mul_div_le ξ weight))
              exact (hlt_right (dig big 0 ξ) (hc0_lt_α.trans hα_lt) hsz_c0 hsub).trans hc0_lt_α.le
            · -- Case 2 (`β` has `q' = k + 1`) vs Case 1 (`α` has `q ≤ k`)
              obtain ⟨q, hq_nat⟩ := lt_omega0.1
                ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hξ)
              have hq_le : q ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 (hq_nat.symm ▸ hq_lt))
              have hψβ := psiB2_collapse_top k hζ hq'_eq
              have hψα := psiB2_collapse_low k hξ hq_nat hq_le
              have hne_nil_ξ : (canonDigits ξ).map (psiB2 k) ≠ [] := by
                intro h; have := congrArg List.length h; simp [canonDigits_length] at this
              obtain ⟨t0, ts, hmap⟩ := List.exists_cons_of_ne_nil hne_nil_ξ
              rw [hmap] at hψα
              dsimp only at hψα
              rw [hψβ, hψα] at hemb
              cases hemb with
              | sub hm hsub =>
                simp only [List.mem_cons] at hm
                rcases hm with rfl | rfl | hm
                · have hsz := emb_size_le' hsub
                  have := psiB2_size_gt_one k hβ0 hβ_lt
                  rw [hψβ] at this
                  simp [T.leaf, T.size, T.sizeL] at hsz
                  simp [T.size, T.sizeL] at this; omega
                · have hsz := emb_size_le' hsub
                  have := psiB2_size_gt_one k hβ0 hβ_lt
                  rw [hψβ] at this
                  simp [T.leaf, T.size, T.sizeL] at hsz
                  simp [T.size, T.sizeL] at this; omega
                · have hdesc := h_psums_descend t0 ts _ hm (hψβ ▸ hsub)
                  have hmem_map : ∃ c ∈ canonDigits ξ, T.Emb (psiB2 k (collapse ζ)) (psiB2 k c) := by
                    rcases hdesc with h0' | ⟨t', ht', ht'e⟩
                    · have : t0 ∈ (canonDigits ξ).map (psiB2 k) := by rw [hmap]; simp
                      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 this
                      exact ⟨c, hc, h0'⟩
                    · have : t' ∈ (canonDigits ξ).map (psiB2 k) := by rw [hmap]; exact List.mem_cons_of_mem _ ht'
                      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 this
                      exact ⟨c, hc, ht'e⟩
                  obtain ⟨c, hc, hce⟩ := hmem_map
                  have hc_lt : c < collapse ξ := canonDigits_lt_collapse hξ hc
                  have hsz_c : (psiB2 k c).size < (psiB2 k (collapse ξ)).size := by
                    rw [hψα]
                    have hmem : psiB2 k c ∈ t0 :: ts := by rw [← hmap]; exact List.mem_map_of_mem hc
                    simp only [List.mem_cons] at hmem
                    rcases hmem with h1 | hmem
                    · have := size_le_sizeL' (ts := T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0 ts)
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (psumsB2_mem_head t0 ts)))
                      rw [h1]; simp [T.size]; omega
                    · obtain ⟨ri, hri, hreq⟩ := List.getElem_of_mem hmem
                      have hle := (emb_size_le' (hreq ▸ psumsB2_elem_emb t0 ts ri hri)).trans
                        (size_le_sizeL' (ts := T.leaf (some 0) :: T.leaf (some 0) :: psumsB2 t0 ts)
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem _))))
                      simp [T.size]; omega
                  exact (hlt_right c (hc_lt.trans hα_lt) hsz_c hce).trans hc_lt.le
            · -- Case 2 vs Case 2 (`q' = q = k + 1`)
              have hψβ := psiB2_collapse_top k hζ hq'_eq
              have hψα := psiB2_collapse_top k hξ hq_eq
              rw [hψβ, hψα] at hemb
              cases hemb with
              | sub hm hsub =>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                subst hm
                have h1 := cnt_mono none hsub
                rw [cnt_map_avoid some none (by simp)] at h1
                simp [cnt] at h1
              | root _ _ _ f _ hh =>
                have hf0 : f 0 = 0 := by
                  have hlt := (f 0).isLt; change (f 0).val < 1 at hlt
                  exact Fin.ext (by change (f 0).val = 0; omega)
                have hmap_emb : T.Emb (T.map some (psi k (dig big 0 ζ)))
                    (T.map some (psi k (dig big 0 ξ))) := by
                  simpa [hf0] using hh 0
                have hpsi_emb : T.Emb (psi k (dig big 0 ζ)) (psi k (dig big 0 ξ)) :=
                  of_not_not fun h => not_emb_map some (fun z => z.getD 0) (by simp) h hmap_emb
                have hd0'_eq : dig big 0 ζ = ζ % weight := by
                  rw [← dig_mod_weight', dig_zero,
                    mod_eq_of_lt (hmod'_lt.trans ((collapse_level_lt_top (k + 1)).trans top_lt_big))]
                have hd0_eq : dig big 0 ξ = ξ % weight := by
                  rw [← dig_mod_weight', dig_zero,
                    mod_eq_of_lt (hmod_lt.trans ((collapse_level_lt_top (k + 1)).trans top_lt_big))]
                have hle_mod : ζ % weight ≤ ξ % weight := by
                  by_contra hgt
                  push Not at hgt
                  exact psi_reflect k (hd0'_eq ▸ hmod'_lt) (hd0'_eq.symm ▸ hd0_eq.symm ▸ hgt) hpsi_emb
                have hζ_le_ξ : ζ ≤ ξ := by
                  rw [← div_add_mod ζ weight, ← div_add_mod ξ weight, hq'_eq, hq_eq]
                  exact add_le_add_right hle_mod _
                rcases eq_or_lt_of_le hζ_le_ξ with rfl | hζ_lt_ξ
                · exact le_rfl
                · have h1 : weight ≤ weight * ((k + 1 : ℕ) : Ordinal.{0}) := by
                    simpa using mul_le_mul_right (show (1 : Ordinal.{0}) ≤ ((k + 1 : ℕ) : Ordinal.{0}) by
                      exact_mod_cast Nat.succ_pos k) weight
                  have hξ_big : big ≤ ξ := big_le_weight.trans (h1.trans (hq_eq ▸ mul_div_le ξ weight))
                  have hce := high_candidate_epsilon hξ_big (collapse_isLeast hξ.le).1
                  have hmod'_big : ζ % weight < big :=
                    hmod'_lt.trans ((collapse_level_lt_top (k + 1)).trans top_lt_big)
                  have hTh_le_α := collapse_level_le_of_mul_le hξ (hq_eq ▸ mul_div_le ξ weight)
                  refine ((collapse_lt_iff hζ_lt_ξ hξ.le).2 ((affordable_epsilon hζ.le hce).2 fun j => ?_)).le
                  rw [← dig_mod_weight']
                  rcases j with _ | j
                  · rw [dig_zero, mod_eq_of_lt hmod'_big]
                    exact hmod'_lt.trans_le hTh_le_α
                  · have hlt_p : ζ % weight < big ^ (j + 1) :=
                      hmod'_big.trans_le (by simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos j))
                    rw [dig_eq_zero_of_lt goodOmega_omegaOne hlt_p]
                    exact eps_pos hce

theorem psiB2_reflect (k : ℕ) {u v : Ordinal.{0}}
    (hu : u < secondMarker (k + 1)) (hlt : v < u) :
    ¬ T.Emb (psiB2 k u) (psiB2 k v) :=
  fun hemb => hlt.not_ge (psiB2_le_of_emb k _ le_rfl (hlt.trans hu) hu hemb)

private theorem sizeL_map_le' {α : Type*} {L : Type} (f : α → T L) (l : List α) (M : ℕ)
    (h : ∀ x ∈ l, (f x).size ≤ M) : T.sizeL (l.map f) ≤ l.length * M := by
  induction l with
  | nil => simp [T.sizeL]
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, T.sizeL, List.length_cons, Nat.succ_mul]
    omega

private theorem psiB2_one_size (k : ℕ) : (psiB2 k 1).size = 4 := by
  have h1_lt : (1 : Ordinal.{0}) < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) :=
    eps_one_lt (collapse_level_eps k)
  rw [psiB2_eq_map_psi k h1_lt, size_map]
  have h0_ep : (0 : Ordinal.{0}) < endpoint :=
    mul_pos (opow_pos ω (Omega_pos goodOmega_omegaOne)) omega0_pos
  have hq0 : (0 : Ordinal.{0}) / weight = (0 : ℕ) := by simp
  have hdeg0 : polyDeg 0 = 0 :=
    Nat.le_zero.1 (polyDeg_le_of_lt (by rw [zero_mod, pow_one]; exact Omega_pos goodOmega_omegaOne))
  have hcan0 : canonDigits 0 = [0] := by simp [canonDigits, hdeg0]
  rw [← collapse_zero, psi_collapse k h0_ep hq0, hcan0]
  simp [psi_zero, psums, T.leaf, T.size, T.sizeL]

/-- Tree-size bound for `psiB2 k` on `[0, b_{k+1}{2})`: identical `sizeBound (norm α)`. -/
theorem psiB2_size_le (k : ℕ) : ∀ (n : ℕ) {α : Ordinal.{0}},
    α < secondMarker (k + 1) → norm α ≤ n → (psiB2 k α).size ≤ sizeBound n
  | 0, α, _, hn => absurd hn (not_le.2 (norm_pos α))
  | n + 1, α, hα, hn => by
    by_cases h0 : α = 0
    · subst h0; rw [psiB2_zero]
      simpa [T.leaf, T.size, T.sizeL] using sizeBound_pos (n + 1)
    · by_cases hr : α - ω ^ Ordinal.log ω α ≠ 0
      · set p := ω ^ Ordinal.log ω α
        set r := α - p
        have hα_eq : p + r = α := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0)
        have hp_lt_w : p + r < p * ω := by
          rw [hα_eq, ← opow_add_one, ← Order.succ_eq_add_one]
          exact lt_opow_succ_log_self one_lt_omega0 α
        have hnorm_sum : norm α = norm p + norm r := by
          rw [← hα_eq]; exact norm_sum_cnf hr hp_lt_w
        have hp_lt : p < α := (lt_add_of_pos_right p (pos_iff_ne_zero.2 hr)).trans_eq hα_eq
        have hr_lt : r < α := Ordinal.sub_omega0_opow_log_lt h0
        have hp_n : norm p ≤ n := by have := norm_pos r; omega
        have hr_n : norm r ≤ n := by have := norm_pos p; omega
        have hsp := psiB2_size_le k n (hp_lt.trans hα) hp_n
        have hsr := psiB2_size_le k n (hr_lt.trans hα) hr_n
        rw [psiB2_sum k h0 hr]
        change 1 + ((psiB2 k p).size + ((psiB2 k r).size + 0)) ≤ grow n (sizeBound n)
        unfold grow
        have h1 : 2 ≤ (n + 4) * (n + 4) * (n + 4) := by nlinarith
        have h2 := sizeBound_pos n
        nlinarith
      · push_neg at hr
        have hα_top : α < limitOrdinal := hα.trans (secondMarker_lt_limit (k + 1))
        have hp : ω ^ Ordinal.log ω α = α := by
          have := Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω h0)
          rwa [hr, add_zero] at this
        obtain ⟨ξ, hξ, rfl⟩ := principal_preimage hα_top ⟨Ordinal.log ω α, hp.symm⟩
        rcases arg_lt_secondMarker_cases hξ hα with hq_lt | ⟨hq_eq, hmod_lt⟩
        · obtain ⟨q, hq_nat⟩ := lt_omega0.1
            ((lt_mul_iff_div_lt (W_ne_zero goodOmega_omegaOne)).1 hξ)
          have hq_le : q ≤ k := Nat.lt_succ_iff.1 (Nat.cast_lt.1 (hq_nat.symm ▸ hq_lt))
          rw [psiB2_collapse_low k hξ hq_nat hq_le]
          have hlen_le : (canonDigits ξ).length ≤ n + 1 :=
            (canonDigits_length_le_norm hξ hα_top).trans hn
          have hdig_sz : ∀ c ∈ canonDigits ξ, (psiB2 k c).size ≤ sizeBound n + 3 := by
            intro c hc
            have hc_lt : c < collapse ξ := canonDigits_lt_collapse hξ hc
            obtain ⟨j, rfl⟩ := canonDigits_mem_dig hc
            rcases norm_collapse_digit hξ hα_top j with hlt | ⟨h1, _⟩
            · exact (psiB2_size_le k n (hc_lt.trans hα) (by omega)).trans (Nat.le_add_right _ 3)
            · rw [h1, psiB2_one_size]; have := sizeBound_pos n; omega
          cases hm : (canonDigits ξ).map (psiB2 k) with
          | nil =>
            change 4 ≤ grow n (sizeBound n)
            unfold grow; have := sizeBound_pos n
            have : 4 ≤ (n + 4) * (n + 4) * (n + 4) := by nlinarith
            nlinarith
          | cons t0 ts =>
            have hts_len : ts.length + 1 ≤ n + 1 := by
              have := congrArg List.length hm; simp at this; omega
            have ht0_le : t0.size ≤ sizeBound n + 3 := by
              have : t0 ∈ (canonDigits ξ).map (psiB2 k) := by rw [hm]; simp
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 this
              exact hdig_sz c hc
            have hts_le : T.sizeL ts ≤ ts.length * (sizeBound n + 3) := by
              have hts_all : ∀ t ∈ ts, t.size ≤ sizeBound n + 3 := by
                intro t ht
                have : t ∈ (canonDigits ξ).map (psiB2 k) := by rw [hm]; exact List.mem_cons_of_mem _ ht
                obtain ⟨c, hc, rfl⟩ := List.mem_map.1 this
                exact hdig_sz c hc
              have hle := sizeL_map_le' id ts (sizeBound n + 3) hts_all
              simpa using hle
            have hps := psumsB2_size t0 ts
            change 1 + (1 + (1 + T.sizeL (psumsB2 t0 ts))) ≤ grow n (sizeBound n)
            unfold grow
            have hinner : t0.size + T.sizeL ts + ts.length ≤ (n + 2) * (sizeBound n + 4) := by
              have h1 : ts.length * (sizeBound n + 3) + ts.length = ts.length * (sizeBound n + 4) := by ring
              have h2 : ts.length ≤ n := by omega
              nlinarith
            have hmul : (ts.length + 1) * (t0.size + T.sizeL ts + ts.length) ≤
                (n + 1) * ((n + 2) * (sizeBound n + 4)) :=
              Nat.mul_le_mul hts_len hinner
            have hpos := sizeBound_pos n
            nlinarith
        · rw [psiB2_collapse_top k hξ hq_eq]
          simp only [T.size, T.sizeL, size_map, add_zero]
          have hd0_eq : dig big 0 ξ = ξ % weight := by
            rw [← dig_mod_weight', dig_zero,
              mod_eq_of_lt (hmod_lt.trans ((collapse_level_lt_top (k + 1)).trans top_lt_big))]
          have hd0_lt : dig big 0 ξ < limitOrdinal :=
            (hd0_eq.symm ▸ hmod_lt).trans (collapse_level_lt_top (k + 1))
          rcases norm_collapse_digit hξ hα_top 0 with hlt | ⟨h1, _⟩
          · have hsz := psi_size_le k n hd0_lt (by omega)
            change 1 + (psi k (dig big 0 ξ)).size ≤ grow n (sizeBound n)
            unfold grow; have := sizeBound_pos n
            have : 2 ≤ (n + 4) * (n + 4) * (n + 4) := by nlinarith
            nlinarith
          · rw [h1]
            have h4 : (psi k 1).size = 4 := by
              have h := psiB2_one_size k
              rw [psiB2_eq_map_psi k (eps_one_lt (collapse_level_eps k)), size_map] at h
              exact h
            rw [h4]
            change 5 ≤ grow n (sizeBound n)
            unfold grow; have := sizeBound_pos n
            have : 2 ≤ (n + 4) * (n + 4) * (n + 4) := by nlinarith
            nlinarith

/-! ## 5. Clock pairing, opening, and amplifier for `r ≥ 2` -/

/-- Clock gadget `C(c) = nd(none; lf(some 1), c̄)` where `c̄` carries label `some 1`. -/
private def clkGadget {r : ℕ} (z1 : Fin r) (c : T Unit) : T (Option (Fin r)) :=
  T.node none [T.leaf (some z1), T.map (fun _ => some z1) c]

private def timedB2 {r : ℕ} (z0 z1 : Fin r) (x : T (Option (Fin r))) (c : T Unit) :
    T (Option (Fin r)) :=
  T.node (some z0) [x, clkGadget z1 c]

private theorem clkGadget_size {r : ℕ} (z1 : Fin r) (c : T Unit) :
    (clkGadget z1 c).size = 2 + c.size := by
  simp [clkGadget, T.leaf, T.size, T.sizeL, size_map]; omega

private theorem timedB2_size {r : ℕ} (z0 z1 : Fin r) (x : T (Option (Fin r))) (c : T Unit) :
    (timedB2 z0 z1 x c).size = 3 + x.size + c.size := by
  simp [timedB2, clkGadget_size, T.size, T.sizeL]; omega

private theorem cnt_some0_clkGadget {r : ℕ} {z0 z1 : Fin r} (hne : z0 ≠ z1) (c : T Unit) :
    cnt (some z0) (clkGadget z1 c) = 0 := by
  have hne' : some z1 ≠ some z0 := fun h => hne (Option.some.inj h).symm
  simp only [clkGadget, T.leaf, cnt, cntL, hne', ite_false, Nat.zero_add]
  rw [cnt_map_avoid (fun _ => some z1) (some z0) (fun _ => hne') c]
  simp

private theorem clkGadget_reflect {r : ℕ} (z1 : Fin r) {c d : T Unit}
    (he : T.Emb (clkGadget z1 c) (clkGadget z1 d)) : T.Emb c d := by
  cases he with
  | sub hm hsub =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have h1 := cnt_mono none hsub; simp [clkGadget, T.leaf, cnt, cntL] at h1
    · have h1 := cnt_mono none hsub
      rw [cnt_map_avoid (fun _ => some z1) none (by simp)] at h1
      simp [clkGadget, cnt] at h1
  | root _ _ _ f hinj hh =>
    have h0 := hh 0
    have h1 := hh 1
    have hmap_emb : T.Emb (T.map (fun _ => some z1) c) (T.map (fun _ => some z1) d) := by
      rcases fin2_cases (f 0) with f0 | f0 <;> rcases fin2_cases (f 1) with f1 | f1
      · exact absurd (hinj (f0.trans f1.symm)) Fin.zero_ne_one
      · simpa [f1, List.get_eq_getElem] using h1
      · simp only [f0, f1, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
        exact emb_trans' h1 h0
      · exact absurd (hinj (f0.trans f1.symm)) Fin.zero_ne_one
    exact of_not_not fun h => not_emb_map (fun _ => some z1) (fun _ => ()) (by simp) h hmap_emb

private theorem timedB2_reflect {r : ℕ} {z0 z1 : Fin r} (hne : z0 ≠ z1)
    {x y : T (Option (Fin r))} {c d : T Unit}
    (hx0 : T.Emb (T.leaf (some z0)) x) (hy : NoneDegOne y)
    (he : T.Emb (timedB2 z0 z1 x c) (timedB2 z0 z1 y d)) :
    T.Emb x y ∧ T.Emb c d := by
  have hclk_not_y : ¬ T.Emb (clkGadget z1 c) y :=
    not_emb_noneDegOne_of_deg_ge_two (by simp) hy
  have hx_not_clk : ¬ T.Emb x (clkGadget z1 d) := fun h => by
    have h1 := cnt_mono (some z0) (emb_trans' hx0 h)
    rw [cnt_some0_clkGadget hne d] at h1
    simp [cnt] at h1
  cases he with
  | sub hm hsub =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact (hclk_not_y (emb_trans' (T.Emb.sub (by simp) (emb_refl' _)) hsub)).elim
    · exact (hx_not_clk (emb_trans' (T.Emb.sub (by simp) (emb_refl' _)) hsub)).elim
  | root _ _ _ f hinj hh =>
    have h0 := hh 0
    have h1 := hh 1
    rcases fin2_cases (f 0) with f0 | f0 <;> rcases fin2_cases (f 1) with f1 | f1
    · exact absurd (hinj (f0.trans f1.symm)) Fin.zero_ne_one
    · simp only [f0, f1, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
      exact ⟨h0, clkGadget_reflect z1 h1⟩
    · simp only [f0, f1, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
      exact (hx_not_clk h0).elim
    · exact absurd (hinj (f0.trans f1.symm)) Fin.zero_ne_one

/-- Clock block builder for `timedB2` (with overhead `+3`). -/
private theorem clock_blocks_b2 {r : ℕ} {z0 z1 : Fin r} (hne : z0 ≠ z1)
    (g A : ℕ → ℕ) (hA : Monotone A)
    (hroom : ∀ k, 4 * (g k + k + 10) ≤ A k) (n : ℕ)
    (hclock : ∀ M ≥ n, ∃ cs : List (T Unit), BadWL M cs ∧ A (M + 1) ≤ cs.length)
    (xs : List (T (Option (Fin r)))) (k b : ℕ) (hn : n ≤ k) (hb : A k ≤ b)
    (hsz : ∀ j (hj : j < xs.length), xs[j].size ≤ g (k + j))
    (h0 : ∀ x ∈ xs, T.Emb (T.leaf (some z0)) x)
    (hnd : ∀ x ∈ xs, NoneDegOne x)
    (hbad : ∀ i j (hj : j < xs.length) (hij : i < j),
      ¬ T.Emb (xs[i]'(hij.trans hj)) xs[j]) :
    ∃ ys, BadWL b ys ∧ (xs ≠ [] → A (b / 2 + xs.length) ≤ ys.length) ∧
      ∀ y ∈ ys, ∃ x ∈ xs, ∃ c, y = timedB2 z0 z1 x c := by
  induction xs generalizing k b with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, by simp, by simp⟩
  | cons x ts ih =>
    have hx : x.size ≤ g k := by
      have hh := hsz 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using hh
    have hr := hroom k
    let M := b / 2
    have hkm : k ≤ M := by dsimp [M]; omega
    obtain ⟨cs, hcs, hc⟩ := hclock M (hn.trans hkm)
    let block := cs.map (timedB2 z0 z1 x)
    have hlen : block.length = cs.length := by simp [block]
    have block_ok : BadWL b block := by
      constructor
      · intro j hj
        have h := hcs.size_le j (hlen ▸ hj)
        simp only [block, List.getElem_map, timedB2_size]
        dsimp [M] at *; omega
      · intro i j hj hij he
        simp only [block, List.getElem_map] at he
        exact hcs.no_emb i j (hlen ▸ hj) hij
          (timedB2_reflect hne (h0 x (by simp)) (hnd x (by simp)) he).2
    have hnext : A (k + 1) ≤ b + block.length :=
      (hA (Nat.add_le_add_right hkm 1)).trans (by omega)
    obtain ⟨tail, htail, htail_len, hkeys⟩ := ih (k + 1) (b + block.length)
      (by omega) hnext
      (fun j hj => by
        have hh := hsz (j + 1) (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hh)
      (fun u hu => h0 u (List.mem_cons_of_mem _ hu))
      (fun u hu => hnd u (List.mem_cons_of_mem _ hu))
      (fun i j hj hij => hbad (i + 1) (j + 1) (by simpa using hj) (by omega))
    have hcross : ∀ u ∈ block, ∀ v ∈ tail, ¬ T.Emb u v := by
      intro u hu v hv he
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hu
      obtain ⟨x', hx', c', rfl⟩ := hkeys v hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
      exact hbad 0 (j + 1) (by simpa using hj) (by omega)
        (timedB2_reflect hne (h0 x (by simp)) (hnd _ (List.mem_cons_of_mem _ (List.getElem_mem hj))) he).1
    refine ⟨block ++ tail, append_badWL block_ok htail hcross, ?_, ?_⟩
    · intro _
      simp only [List.length_cons, List.length_append]
      by_cases hempty : ts = []
      · subst ts
        change A (b / 2 + 1) ≤ block.length + tail.length
        have : A (M + 1) ≤ block.length := hlen ▸ hc
        dsimp [M] at this; omega
      · have hroom_next := hroom (M + 1)
        have hnext_half : b / 2 + 1 ≤ (b + block.length) / 2 := by
          have : A (M + 1) ≤ block.length := hlen ▸ hc
          dsimp [M] at *; omega
        have hlen_tail := (hA (show b / 2 + (ts.length + 1) ≤
          (b + block.length) / 2 + ts.length by omega)).trans (htail_len hempty)
        omega
    · intro y hy
      rcases List.mem_append.1 hy with h | h
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h
        exact ⟨x, by simp, c, rfl⟩
      · obtain ⟨w, hw, c, rfl⟩ := hkeys y h
        exact ⟨w, List.mem_cons_of_mem _ hw, c, rfl⟩

/-! ### Opening + amplifier for `r ≥ 2` avoiding `timedB2` -/

private def qTree {r : ℕ} (z0 z1 : Fin r) (s : T (Fin r)) : T (Option (Fin r)) :=
  T.node none [T.leaf (some z1), T.node (some z0) [T.map some s]]

private def dTree {r : ℕ} (z0 z1 : Fin r) (c : T Unit) : T (Option (Fin r)) :=
  T.node none [T.leaf (some z0), T.map (fun _ => some z1) c]

private theorem not_emb_timedB2_of_none_deg2_zero {r : ℕ} {z0 z1 : Fin r} (hne : z0 ≠ z1)
    {cs : List (T (Option (Fin r)))} (hcs : 2 ≤ cs.length)
    (h0 : 1 ≤ cnt (some z0) (T.node none cs))
    {x : T (Option (Fin r))} (hx : NoneDegOne x) (c : T Unit) :
    ¬ T.Emb (T.node none cs) (timedB2 z0 z1 x c) := by
  intro he
  cases he with
  | sub hm hsub =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact not_emb_noneDegOne_of_deg_ge_two hcs hx hsub
    · have h1 := cnt_mono (some z0) hsub
      rw [cnt_some0_clkGadget hne c] at h1
      omega

/-- No `none`-node of `t` has degree `≥ 3`. -/
private def NoneDegLeTwo {r : ℕ} : T (Option (Fin r)) → Prop
  | .node none cs => cs.length ≤ 2 ∧ ∀ c ∈ cs, NoneDegLeTwo c
  | .node (some _) cs => ∀ c ∈ cs, NoneDegLeTwo c

private theorem noneDegLeTwo_of_cnt_zero {r : ℕ} {t : T (Option (Fin r))}
    (h : cnt none t = 0) : NoneDegLeTwo t := by
  match t with
  | .node a cs =>
    cases a with
    | none => simp [cnt] at h
    | some b =>
      unfold NoneDegLeTwo
      intro c hc
      have h0 : cnt none c = 0 := by
        simp only [cnt, reduceCtorEq, ite_false, Nat.zero_add] at h
        have hle : cnt none c ≤ cntL none cs := by
          clear h
          induction cs with
          | nil => simp at hc
          | cons x xs ih =>
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · simp [cntL]
            · simp only [cntL]; have := ih hc; omega
        omega
      exact noneDegLeTwo_of_cnt_zero h0
termination_by t.size
decreasing_by
  have hle := size_le_sizeL' hc
  simp [T.size]; omega

private theorem noneDegLeTwo_of_noneDegOne {r : ℕ} {t : T (Option (Fin r))}
    (ht : NoneDegOne t) : NoneDegLeTwo t := by
  match t with
  | .node a cs =>
    cases a with
    | none =>
      unfold NoneDegOne at ht; unfold NoneDegLeTwo
      obtain ⟨c, rfl, hcnt⟩ := ht
      exact ⟨by simp, fun x hx => by simp at hx; subst hx; exact noneDegLeTwo_of_cnt_zero hcnt⟩
    | some b =>
      unfold NoneDegOne at ht; unfold NoneDegLeTwo
      intro c hc
      exact noneDegLeTwo_of_noneDegOne (ht c hc)
termination_by t.size
decreasing_by
  have hle := size_le_sizeL' hc
  simp [T.size]; omega

private theorem not_emb_noneDegLeTwo_of_deg3 {r : ℕ}
    {cs : List (T (Option (Fin r)))} (hcs : 3 ≤ cs.length)
    {t : T (Option (Fin r))} (ht : NoneDegLeTwo t) :
    ¬ T.Emb (T.node none cs) t := by
  match t with
  | .node a ds =>
    intro he
    cases a with
    | none =>
      unfold NoneDegLeTwo at ht
      cases he with
      | sub hm hsub => exact not_emb_noneDegLeTwo_of_deg3 hcs (ht.2 _ hm) hsub
      | root _ _ _ f hinj _ =>
        have hle := Fintype.card_le_of_injective f hinj
        simp at hle
        have := ht.1
        omega
    | some b =>
      unfold NoneDegLeTwo at ht
      cases he with
      | sub hm hsub => exact not_emb_noneDegLeTwo_of_deg3 hcs (ht _ hm) hsub
termination_by t.size
decreasing_by
  all_goals
    have hle := size_le_sizeL' hm
    simp [T.size]; omega

/-- Opening + amplifier in `T (Option (Fin r))` (`r ≥ 2`) that prepends to any `timedB2` tail. -/
private theorem prepend_b2_opening {r b : ℕ} (hr : 2 ≤ r)
    {ys : List (T (Option (Fin r)))} (legal : BadWL b ys)
    (shape : ∀ y ∈ ys, ∃ x c, NoneDegOne x ∧ y = timedB2 ⟨0, by omega⟩ ⟨1, by omega⟩ x c)
    (hroom : b ≤ treeNumber (r + 1) + 3 + fgh 3 (treeNumber (r + 1) + 8)) :
    ys.length < treeNumber (r + 2) := by
  let z0 : Fin r := ⟨0, by omega⟩
  let z1 : Fin r := ⟨1, by omega⟩
  have hne : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  have hne' : some z1 ≠ some z0 := fun h => hne (Option.some.inj h).symm
  obtain ⟨ss, hss, hss_len⟩ := (maxLength_spec r 1).1
  have hT_eq : treeNumber (r + 1) = 1 + maxLength r 1 := treeNumber_succ r
  have hT_ge := treeNumber_ge_fgh3 (n := r + 1) (by omega)
  have hf_ge := fgh_infl 3 (r + 1 + 18) (by omega)
  have hL12 : 12 ≤ maxLength r 1 := by omega
  obtain ⟨cs, hcs, hcs_len⟩ := clock_uniform (maxLength r 1) hL12
  let t1 : T (Option (Fin r)) := T.node none [T.leaf none]
  let t2 : T (Option (Fin r)) := T.node none [T.leaf (some z0), T.leaf (some z0)]
  let t3 : T (Option (Fin r)) := T.node none [T.leaf (some z0), T.leaf (some z1), T.leaf (some z1)]
  let Q := ss.map (qTree z0 z1)
  let D := cs.map (dTree z0 z1)
  let pre := [t1, t2, t3] ++ Q ++ D
  have hnot_t2_idx : ∀ (ds : List (T (Option (Fin r)))) (i₀ : ℕ),
      (∀ d ∈ ds, cnt none d = 0) →
      (∀ j (hj : j < ds.length), j ≠ i₀ → cnt (some z0) ds[j] = 0) →
      ¬ T.Emb t2 (T.node none ds) := by
    intro ds i₀ hno honly he
    dsimp only [t2] at he
    cases he with
    | sub hm hsub =>
      have h1 := cnt_mono none hsub
      have h0 := hno _ hm
      simp [cnt] at h1; omega
    | root _ _ _ f hinj hh =>
      have h0 := cnt_mono (some z0) (hh 0)
      have h1 := cnt_mono (some z0) (hh 1)
      simp [T.leaf, cnt, cntL] at h0 h1
      have hi0 : (f 0).val = i₀ := by
        by_contra h; have := honly (f 0).val (f 0).isLt h; omega
      have hi1 : (f 1).val = i₀ := by
        by_contra h; have := honly (f 1).val (f 1).isLt h; omega
      exact Fin.zero_ne_one (hinj (Fin.ext (hi0.trans hi1.symm)))
  have hQ_bad : BadWL 4 Q := by
    constructor
    · intro j hj
      have hj' : j < ss.length := by simpa [Q] using hj
      have h := hss.size_le j hj'
      simp only [Q, List.getElem_map, qTree, T.leaf, T.size, T.sizeL, size_map]
      omega
    · intro i j hj hij he
      have hj' : j < ss.length := by simpa [Q] using hj
      have hi' : i < ss.length := hij.trans hj'
      simp only [Q, List.getElem_map] at he
      dsimp only [qTree] at he
      cases he with
      | sub hm hsub =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · have h1 := cnt_mono none hsub; simp [T.leaf, cnt, cntL] at h1
        · have h1 := cnt_mono none hsub
          have h0 : cnt none (T.node (some z0) [T.map some ss[j]]) = 0 := by
            simp [cnt, cntL, cnt_map_avoid some none (by simp)]
          rw [h0] at h1; simp [cnt, cntL] at h1
      | root _ _ _ f hinj hh =>
        have h1 := hh 1
        have hf1 : f 1 = 1 := by
          rcases fin2_cases (f 1) with hf10 | hf11
          · rw [hf10] at h1
            have hsz := emb_size_le' h1
            simp [T.leaf, T.size, T.sizeL, size_map] at hsz
            have := T.size_pos (ss[i]'(hij.trans hj')); omega
          · exact hf11
        rw [hf1] at h1
        simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero] at h1
        have hs_emb : T.Emb (T.map some ss[i]) (T.map some ss[j]) := by
          cases h1 with
          | sub hm' hs =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'; subst hm'
            exact emb_trans' (T.Emb.sub (by simp) (emb_refl' _)) hs
          | root _ _ _ g _ hgg =>
            have hg0 : g 0 = 0 := by
              have hlt := (g 0).isLt; change (g 0).val < 1 at hlt
              exact Fin.ext (by change (g 0).val = 0; omega)
            simpa [hg0] using hgg 0
        exact hss.no_emb i j hj' hij
          (of_not_not fun h => not_emb_map some (fun z => z.getD z0) (by simp) h hs_emb)
  have hD_bad : BadWL (4 + Q.length) D := by
    constructor
    · intro i hi
      have hi' : i < cs.length := by simpa [D] using hi
      have h := hcs.size_le i hi'
      simp only [D, Q, List.getElem_map, List.length_map, hss_len, dTree, T.leaf, T.size, T.sizeL, size_map]
      omega
    · intro i j hj hij he
      have hj' : j < cs.length := by simpa [D] using hj
      simp only [D, List.getElem_map] at he
      dsimp only [dTree] at he
      cases he with
      | sub hm hsub =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · have h1 := cnt_mono none hsub; simp [T.leaf, cnt, cntL] at h1
        · have h1 := cnt_mono none hsub
          rw [cnt_map_avoid (fun _ => some z1) none (by simp)] at h1
          simp [cnt] at h1
      | root _ _ _ f hinj hh =>
        have h0 := hh 0
        have h1 := hh 1
        have hf0 : f 0 = 0 := by
          rcases fin2_cases (f 0) with hf00 | hf01
          · exact hf00
          · rw [hf01] at h0
            simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ] at h0
            have hc := cnt_mono (some z0) h0
            rw [cnt_map_avoid (fun _ => some z1) (some z0) (fun _ => hne')] at hc
            simp [T.leaf, cnt, cntL] at hc
        have hf1 : f 1 = 1 := by
          rcases fin2_cases (f 1) with f1 | f1
          · exact absurd (hinj (hf0.trans f1.symm)) Fin.zero_ne_one
          · exact f1
        rw [hf1] at h1
        simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero] at h1
        exact hcs.no_emb i j hj' hij
          (of_not_not fun h => not_emb_map (fun _ => some z1) (fun _ => ()) (by simp) h h1)
  have hQD : ∀ u ∈ Q, ∀ v ∈ D, ¬ T.Emb u v := by
    intro u hu v hv he
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hu
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv
    dsimp only [qTree, dTree] at he
    cases he with
    | sub hm hsub =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · have h1 := cnt_mono none hsub; simp [T.leaf, cnt, cntL] at h1
      · have h1 := cnt_mono none hsub
        rw [cnt_map_avoid (fun _ => some z1) none (by simp)] at h1
        simp [cnt] at h1
    | root _ _ _ f _ hh =>
      have h1 := hh 1
      rcases fin2_cases (f 1) with f1 | f1
      · rw [f1] at h1
        simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at h1
        have hsz := emb_size_le' h1
        simp [T.leaf, T.size, T.sizeL, size_map] at hsz
        have := T.size_pos s; omega
      · rw [f1] at h1
        simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ] at h1
        have hc := cnt_mono (some z0) h1
        rw [cnt_map_avoid (fun _ => some z1) (some z0) (fun _ => hne')] at hc
        simp [cnt, cntL] at hc
  have hQD_bad : BadWL 4 (Q ++ D) := append_badWL hQ_bad hD_bad hQD
  have h123_bad : BadWL 1 [t1, t2, t3] := by
    constructor
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp [t1, t2, t3, T.leaf, T.size, T.sizeL]
    · intro i j hj hij he
      simp only [List.length_cons, List.length_nil] at hj
      have hi3 : i < 3 := by omega
      interval_cases i <;> interval_cases j
      · exact not_emb_none_above_none (by unfold NoNoneAboveNone; intro c hc; simp [t2, T.leaf] at hc; subst hc; simp [T.leaf, cnt, cntL]) he
      · exact not_emb_none_above_none (by
          unfold NoNoneAboveNone; intro c hc; simp [t3, T.leaf] at hc; rcases hc with rfl | rfl <;> simp [T.leaf, cnt, cntL]) he
      · exact hnot_t2_idx [T.leaf (some z0), T.leaf (some z1), T.leaf (some z1)] 0
          (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> simp [T.leaf, cnt, cntL])
          (by intro m hm hne0; simp only [List.length_cons, List.length_nil] at hm
              interval_cases m
              · exact absurd rfl hne0
              · simp [T.leaf, cnt, cntL, hne']
              · simp [T.leaf, cnt, cntL, hne']) he
  have h123_QD : ∀ u ∈ [t1, t2, t3], ∀ v ∈ Q ++ D, ¬ T.Emb u v := by
    intro u hu v hv he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · refine not_emb_none_above_none ?_ he
      rcases List.mem_append.1 hv with h | h
      · obtain ⟨s, _, rfl⟩ := List.mem_map.1 h
        unfold qTree NoNoneAboveNone; intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp [T.leaf, cnt, cntL]
        · simp [cnt, cntL, cnt_map_avoid some none (by simp)]
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h
        unfold dTree NoNoneAboveNone; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · simp [T.leaf, cnt, cntL]
        · exact cnt_map_avoid (fun _ => some z1) none (by simp) c
    · rcases List.mem_append.1 hv with h | h
      · obtain ⟨s, _, rfl⟩ := List.mem_map.1 h
        exact hnot_t2_idx _ 1
          (by intro c hc; simp at hc; rcases hc with rfl | rfl
              · simp [T.leaf, cnt, cntL]
              · simp [cnt, cntL, cnt_map_avoid some none (by simp)])
          (by intro m hm hne1; simp only [List.length_cons, List.length_nil] at hm
              interval_cases m
              · simp [T.leaf, cnt, cntL, hne']
              · omega) he
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h
        exact hnot_t2_idx _ 0
          (by intro d hd; simp at hd; rcases hd with rfl | rfl
              · simp [T.leaf, cnt, cntL]
              · exact cnt_map_avoid (fun _ => some z1) none (by simp) c)
          (by intro m hm hne0; simp only [List.length_cons, List.length_nil] at hm
              interval_cases m
              · omega
              · exact cnt_map_avoid (fun _ => some z1) (some z0) (fun _ => hne') c) he
    · refine not_emb_noneDegLeTwo_of_deg3 (by simp) ?_ he
      rcases List.mem_append.1 hv with h | h
      · obtain ⟨s, _, rfl⟩ := List.mem_map.1 h
        unfold qTree NoneDegLeTwo
        refine ⟨by simp, fun c hc => noneDegLeTwo_of_cnt_zero ?_⟩
        simp at hc; rcases hc with rfl | rfl
        · simp [T.leaf, cnt, cntL]
        · simp [cnt, cntL, cnt_map_avoid some none (by simp)]
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h
        unfold dTree NoneDegLeTwo
        refine ⟨by simp, fun d hd => noneDegLeTwo_of_cnt_zero ?_⟩
        simp at hd; rcases hd with rfl | rfl
        · simp [T.leaf, cnt, cntL]
        · exact cnt_map_avoid (fun _ => some z1) none (by simp) c
  have hpre_bad : BadWL 1 pre := by
    have h := append_badWL h123_bad hQD_bad h123_QD
    simpa [pre, List.append_assoc] using h
  have hpre_ys : ∀ u ∈ pre, ∀ y ∈ ys, ¬ T.Emb u y := by
    intro u hu y hy he
    obtain ⟨x, c, hx_nd, rfl⟩ := shape y hy
    have htimed_no : NoNoneAboveNone (timedB2 z0 z1 x c) := by
      unfold timedB2 NoNoneAboveNone
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact noNoneAboveNone_of_noneDegOne hx_nd
      · unfold clkGadget NoNoneAboveNone
        intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl
        · simp [T.leaf, cnt, cntL]
        · exact cnt_map_avoid (fun _ => some z1) none (by simp) c
    have htimed_deg2 : NoneDegLeTwo (timedB2 z0 z1 x c) := by
      unfold timedB2 NoneDegLeTwo
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact noneDegLeTwo_of_noneDegOne hx_nd
      · unfold clkGadget NoneDegLeTwo
        refine ⟨by simp, fun e he' => noneDegLeTwo_of_cnt_zero ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl
        · simp [T.leaf, cnt, cntL]
        · exact cnt_map_avoid (fun _ => some z1) none (by simp) c
    simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with ((rfl | rfl | rfl) | hQ) | hD
    · exact not_emb_none_above_none htimed_no he
    · exact not_emb_timedB2_of_none_deg2_zero hne (by simp) (by simp [t2, T.leaf, cnt, cntL]) hx_nd c he
    · exact not_emb_noneDegLeTwo_of_deg3 (by simp) htimed_deg2 he
    · obtain ⟨s, _, rfl⟩ := List.mem_map.1 hQ
      exact not_emb_timedB2_of_none_deg2_zero hne (by simp)
        (by simp [qTree, T.leaf, cnt, cntL]; omega) hx_nd c he
    · obtain ⟨c', _, rfl⟩ := List.mem_map.1 hD
      exact not_emb_timedB2_of_none_deg2_zero hne (by simp)
        (by simp [dTree, T.leaf, cnt, cntL]) hx_nd c he
  have hpre_len : pre.length = 3 + maxLength r 1 + cs.length := by
    simp [pre, Q, D, List.length_append, List.length_map, hss_len]; omega
  have hcs9 : fgh 3 (treeNumber (r + 1) + 8) ≤ cs.length := by
    have e : maxLength r 1 + 9 = treeNumber (r + 1) + 8 := by omega
    rw [e] at hcs_len
    exact hcs_len
  have hroom' : b ≤ 1 + pre.length := by omega
  have hys_w : BadWL (1 + pre.length) ys :=
    ⟨fun i hi => (legal.size_le i hi).trans (by omega), legal.no_emb⟩
  have htot : BadWL 1 (pre ++ ys) := append_badWL hpre_bad hys_w hpre_ys
  let toFin : Option (Fin r) → Fin (r + 1)
    | some i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    | none => ⟨r, Nat.lt_succ_self r⟩
  let fromFin : Fin (r + 1) → Option (Fin r) := fun i =>
    if h : i.val < r then some ⟨i.val, h⟩ else none
  have hleft : ∀ x, fromFin (toFin x) = x := by
    intro x; cases x with
    | none => simp [toFin, fromFin]
    | some i => simp [toFin, fromFin, i.isLt]
  have hmapped : BadWL 1 ((pre ++ ys).map (T.map toFin)) := by
    constructor
    · intro i hi
      simp only [List.getElem_map, size_map]
      exact htot.size_le i (by simpa using hi)
    · intro i j hj hij he
      simp only [List.getElem_map] at he
      exact htot.no_emb i j (by simpa using hj) hij
        (of_not_not fun h => not_emb_map toFin fromFin hleft h he)
  have hle_max : ((pre ++ ys).map (T.map toFin)).length ≤ maxLength (r + 1) 1 :=
    (maxLength_spec (r + 1) 1).2 ⟨_, hmapped, rfl⟩
  have hT2 : treeNumber (r + 2) = 1 + maxLength (r + 1) 1 := treeNumber_succ (r + 1)
  simp only [List.length_map, List.length_append] at hle_max
  omega

/-! ## 6. Main lower bound theorems at `b_r{2}` (`r ≥ 2`) -/

private theorem clocked_lower_b2_amp {s : LimitSteps} (hstep : NormStep s)
    {r k x : ℕ} (hr : 2 ≤ r) (hk : 12 ≤ k) {a : Ordinal.{0}}
    (ha : a < secondMarker r) (hnorm : norm a ≤ runNorm (k + 1))
    (hx : x ≤ k) (hkT : k ≤ treeNumber (r + 1)) :
    fgh 3 (hardy s a x + 8) < treeNumber (r + 2) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hspec := states_spec s a x
  have ha_top : a < limitOrdinal := ha.trans (secondMarker_lt_limit (r' + 1))
  let st := states s a x
  by_cases hst_empty : st = []
  · have hle : hardy s a x ≤ x := by simpa [st, hst_empty] using hspec.1
    have h0 : fgh 3 (hardy s 0 x + 8) < treeNumber (r' + 1 + 2) :=
      clocked_lower_below_amp hstep hr hk (eps_pos (collapse_level_eps r'))
        (by rw [norm_zero]; have := base_le_runNorm (k + 1); omega) hx hkT
    rw [hardy_zero] at h0
    exact lt_of_le_of_lt (fgh_mono 3 (by omega)) h0
  · have hnorms : ∀ j (hj : j < st.length), norm st[j] ≤ runNorm (k + 1 + j) := by
      intro j hj
      have hj' : j < (states s a x).length := hj
      have h := full_states_norm_le hstep ha_top (x := x) (m := k + 1) hnorm (by omega) j
        (by simp; omega)
      rwa [List.getElem_append_left hj] at h
    let xs := st.map (psiB2 r')
    have hxs_ne : xs ≠ [] := by simp [xs, hst_empty]
    have hxs_len : xs.length = st.length := by simp [xs]
    have hst_lt : ∀ i (hi : i < st.length), st[i] < secondMarker (r' + 1) := fun i hi =>
      (hspec.2.2 _ (List.getElem_mem hi)).trans_lt ha
    let g : ℕ → ℕ := fun y => sizeBound (runNorm (y + 1)) + 1
    let A : ℕ → ℕ := fun y => fgh 3 (y + 8)
    have hA_mono : Monotone A := fun _ _ h => fgh_mono 3 (by omega)
    have hroom_g : ∀ y, 4 * (g y + y + 10) ≤ A y := by
      intro y
      have hrun : ∀ m, runNorm m ≤ 2 ^ ((m + 3) * (m + 3)) := by
        intro m
        induction m with
        | zero => decide
        | succ m ih =>
          have hstep_r : runNorm (m + 1) = (m + 4) * runNorm m + m + 6 := rfl
          have hbase := base_le_runNorm m
          have h1 : (m + 4) * runNorm m + m + 6 ≤ (m + 6) * runNorm m := by nlinarith
          have h2 : m + 6 ≤ 2 ^ (2 * m + 7) := by
            clear ih hstep_r hbase h1
            induction m with
            | zero => decide
            | succ m ihm =>
              have : 2 ^ (2 * (m + 1) + 7) = 4 * 2 ^ (2 * m + 7) := by
                rw [show 2 * (m + 1) + 7 = (2 * m + 7) + 2 by omega, pow_add]; ring
              omega
          calc runNorm (m + 1) ≤ (m + 6) * runNorm m := h1
            _ ≤ 2 ^ (2 * m + 7) * 2 ^ ((m + 3) * (m + 3)) := Nat.mul_le_mul h2 ih
            _ = 2 ^ ((2 * m + 7) + (m + 3) * (m + 3)) := (pow_add 2 _ _).symm
            _ = 2 ^ ((m + 1 + 3) * (m + 1 + 3)) := by congr 1; ring
      have hsb : ∀ m, sizeBound m ≤ 2 ^ (4 * (m + 4) * (m + 4)) := by
        intro m
        induction m with
        | zero => decide
        | succ m ih =>
          change (m + 4) * (m + 4) * (m + 4) * (sizeBound m + 4) ≤ 2 ^ (4 * (m + 1 + 4) * (m + 1 + 4))
          have hpos := sizeBound_pos m
          have h1 : sizeBound m + 4 ≤ 5 * sizeBound m := by omega
          have h2 : (m + 4) * (m + 4) * (m + 4) * 5 ≤ 2 ^ (8 * m + 36) := by
            have hlin : ∀ t, t + 4 ≤ 2 ^ (t + 2) := by
              intro t; induction t with
              | zero => decide
              | succ t iht => rw [show t + 1 + 2 = (t + 2) + 1 by omega, pow_succ]; omega
            have h3 : (m + 4) * (m + 4) * (m + 4) ≤ 2 ^ (3 * m + 6) := by
              have := hlin m
              calc (m + 4) * (m + 4) * (m + 4) ≤ 2 ^ (m + 2) * 2 ^ (m + 2) * 2 ^ (m + 2) :=
                    Nat.mul_le_mul (Nat.mul_le_mul this this) this
                _ = 2 ^ (3 * m + 6) := by rw [← pow_add, ← pow_add]; congr 1; omega
            have h5 : 5 ≤ 2 ^ 3 := by decide
            calc (m + 4) * (m + 4) * (m + 4) * 5 ≤ 2 ^ (3 * m + 6) * 2 ^ 3 := Nat.mul_le_mul h3 h5
              _ = 2 ^ (3 * m + 9) := (pow_add 2 _ _).symm
              _ ≤ 2 ^ (8 * m + 36) := Nat.pow_le_pow_right (by omega) (by omega)
          calc (m + 4) * (m + 4) * (m + 4) * (sizeBound m + 4)
              ≤ (m + 4) * (m + 4) * (m + 4) * (5 * sizeBound m) := Nat.mul_le_mul_left _ h1
            _ = ((m + 4) * (m + 4) * (m + 4) * 5) * sizeBound m := by ring
            _ ≤ 2 ^ (8 * m + 36) * 2 ^ (4 * (m + 4) * (m + 4)) := Nat.mul_le_mul h2 ih
            _ = 2 ^ (8 * m + 36 + 4 * (m + 4) * (m + 4)) := (pow_add 2 _ _).symm
            _ = 2 ^ (4 * (m + 1 + 4) * (m + 1 + 4)) := by congr 1; ring
      let t := y + 4
      have ht4 : 4 ≤ t := by omega
      have hpow_le_f2 : ∀ m, 1 ≤ m → 2 ^ m ≤ fgh 2 m := by
        intro m hm; rw [fgh_two]; exact Nat.le_mul_of_pos_right _ hm
      have hsq_le_f2 : ∀ m, 4 ≤ m → m * m ≤ fgh 2 m := by
        intro m hm
        have h2m : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
        rw [fgh_two]; exact Nat.mul_le_mul_right m h2m
      have h4sq : ∀ m, 4 ≤ m → 4 * (m + 4) * (m + 4) ≤ fgh 2 (fgh 2 m) := by
        intro m hm
        have hfm : 4 * m ≤ fgh 2 m := by
          rw [fgh_two]
          have : 4 ≤ 2 ^ m := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right (by omega) (show 2 ≤ m by omega)
          nlinarith
        have hm4 : 4 ≤ fgh 2 m := by omega
        have h1 : 4 * (m + 4) * (m + 4) ≤ (fgh 2 m) * (fgh 2 m) := by nlinarith
        exact h1.trans (hsq_le_f2 _ hm4)
      have h1 : runNorm (y + 1) ≤ fgh 2 (fgh 2 t) := by
        calc runNorm (y + 1) ≤ 2 ^ (t * t) := hrun (y + 1)
          _ ≤ 2 ^ (fgh 2 t) := Nat.pow_le_pow_right (by omega) (hsq_le_f2 t ht4)
          _ ≤ fgh 2 (fgh 2 t) := hpow_le_f2 _ (by have := fgh_infl 2 t (by omega); omega)
      have h2 : sizeBound (runNorm (y + 1)) ≤ (fgh 2)^[5] t := by
        have hf2t1 : 4 ≤ fgh 2 t := by have := fgh_infl 2 t (by omega); omega
        have hf2t : 4 ≤ fgh 2 (fgh 2 t) := by have := fgh_infl 2 (fgh 2 t) (by omega); omega
        have hf2t3 : 4 ≤ fgh 2 (fgh 2 (fgh 2 t)) := by have := fgh_infl 2 (fgh 2 (fgh 2 t)) (by omega); omega
        have hf2t4 : 4 ≤ fgh 2 (fgh 2 (fgh 2 (fgh 2 t))) := by have := fgh_infl 2 (fgh 2 (fgh 2 (fgh 2 t))) (by omega); omega
        have h5 : (fgh 2)^[5] t = fgh 2 (fgh 2 (fgh 2 (fgh 2 (fgh 2 t)))) := by
          simp [Function.iterate_succ_apply']
        rw [h5]
        calc sizeBound (runNorm (y + 1))
            ≤ 2 ^ (4 * (runNorm (y + 1) + 4) * (runNorm (y + 1) + 4)) := hsb _
          _ ≤ 2 ^ (4 * (fgh 2 (fgh 2 t) + 4) * (fgh 2 (fgh 2 t) + 4)) :=
              Nat.pow_le_pow_right (by omega) (by nlinarith)
          _ ≤ 2 ^ (fgh 2 (fgh 2 (fgh 2 (fgh 2 t)))) :=
              Nat.pow_le_pow_right (by omega) (h4sq _ hf2t)
          _ ≤ fgh 2 (fgh 2 (fgh 2 (fgh 2 (fgh 2 t)))) :=
              hpow_le_f2 _ (by omega)
      have hmono_iter : ∀ j {a b}, a ≤ b → (fgh 2)^[j] a ≤ (fgh 2)^[j] b := by
        intro j; induction j with
        | zero => intro _ _ h; exact h
        | succ j ih => intro _ _ h; simpa [Function.iterate_succ_apply'] using fgh_mono 2 (ih h)
      have hinfl_iter : ∀ j m, 2 ≤ m → m ≤ (fgh 2)^[j] m := by
        intro j m hm; induction j with
        | zero => exact le_rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          have := fgh_infl 2 ((fgh 2)^[j] m) (by omega)
          omega
      have hiter5 : 4 * (g y + y + 10) ≤ (fgh 2)^[6] (y + 8) := by
        have h5 : sizeBound (runNorm (y + 1)) ≤ (fgh 2)^[5] (y + 8) :=
          h2.trans (hmono_iter 5 (by omega : t ≤ y + 8))
        rw [Function.iterate_succ_apply']
        set M := (fgh 2)^[5] (y + 8)
        have hM_ge : y + 8 ≤ M := hinfl_iter 5 (y + 8) (by omega)
        have h16M : 16 * M ≤ fgh 2 M := by
          rw [fgh_two]
          have : 16 ≤ 2 ^ M := (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by omega) (show 4 ≤ M by omega)
          nlinarith
        dsimp only [g]
        omega
      have h6_le : (fgh 2)^[6] (y + 8) ≤ fgh 3 (y + 8) := by
        rw [fgh_succ]
        have hle_iter : ∀ d m, 2 ≤ m → (fgh 2)^[6] m ≤ (fgh 2)^[6 + d] m := by
          intro d m hm
          induction d with
          | zero => exact le_rfl
          | succ d ih =>
            rw [show (fgh 2)^[6 + (d + 1)] m = fgh 2 ((fgh 2)^[6 + d] m) from by
              rw [show 6 + (d + 1) = (6 + d) + 1 by omega, Function.iterate_succ_apply']]
            have h1 := hinfl_iter (6 + d) m hm
            have h2 := fgh_infl 2 ((fgh 2)^[6 + d] m) (by omega)
            omega
        simpa [show 6 + (y + 2) = y + 8 by omega] using hle_iter (y + 2) (y + 8) (by omega)
      exact hiter5.trans h6_le
    let z0 : Fin (r' + 1) := ⟨0, by omega⟩
    let z1 : Fin (r' + 1) := ⟨1, by omega⟩
    have hne : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
    have hclock : ∀ M ≥ 12, ∃ cs : List (T Unit), BadWL M cs ∧ A (M + 1) ≤ cs.length := fun M hM => by
      obtain ⟨cs, hcs, hlen⟩ := clock_uniform M hM
      exact ⟨cs, hcs, by simpa [A, Nat.add_assoc] using hlen⟩
    obtain ⟨ys, hlegal, hylen, hshape⟩ :=
      clock_blocks_b2 hne g A hA_mono hroom_g 12 hclock xs k (A k) hk le_rfl
        (fun j hj => by
          have hj' : j < st.length := by simpa [xs] using hj
          simp only [xs, List.getElem_map]
          exact (psiB2_size_le r' (runNorm (k + 1 + j)) (hst_lt j hj') (hnorms j hj')).trans
            (by dsimp [g]; rw [show k + 1 + j = k + j + 1 by omega]; omega))
        (fun u hu => by obtain ⟨α, _, rfl⟩ := List.mem_map.1 hu; exact leaf0_emb_psiB2 r' α)
        (fun u hu => by obtain ⟨α, _, rfl⟩ := List.mem_map.1 hu; exact psiB2_noneDegOne r' α)
        (fun i j hj hij => by
          have hj' : j < st.length := by simpa [xs] using hj
          simp only [xs, List.getElem_map]
          have hdesc : st[j] < st[i]'(hij.trans hj') :=
            (List.pairwise_iff_getElem.1 hspec.2.1) i j (hij.trans hj') hj' hij
          exact psiB2_reflect r' (hst_lt i (hij.trans hj')) hdesc)
    have hroom_open : A k ≤ treeNumber (r' + 1 + 1) + 3 + fgh 3 (treeNumber (r' + 1 + 1) + 8) := by
      have := fgh_mono 3 (show k + 8 ≤ treeNumber (r' + 1 + 1) + 8 by omega)
      dsimp [A]; omega
    have hlt_T : ys.length < treeNumber (r' + 1 + 2) :=
      prepend_b2_opening hr hlegal (fun y hy => by
        obtain ⟨x', hx', c, rfl⟩ := hshape y hy
        obtain ⟨α, _, rfl⟩ := List.mem_map.1 hx'
        exact ⟨psiB2 r' α, c, psiB2_noneDegOne r' α, rfl⟩) hroom_open
    have hhardy_le : hardy s a x ≤ A k / 2 + xs.length := by
      have h1 := hspec.1
      have h2 : k ≤ A k / 2 := by have := hroom_g k; omega
      have hst_len : st.length = (states s a x).length := rfl
      rw [hxs_len, hst_len]; omega
    have hA_le := (hA_mono hhardy_le).trans (hylen hxs_ne)
    exact lt_of_le_of_lt hA_le hlt_T

/-- **Main lower bound at `b_r{2}` (`r ≥ 2`) under `(G2)`**:
for every `r ≥ 2` and `x ≤ TREE(r + 1)`, `fgh 3 (hardy s (b_r{2}) x + 8) < TREE(r + 2)`. -/
theorem secondMarker_lt_TREE_of_norm_step {s : LimitSteps} (hstep : NormStep s)
    {r x : ℕ} (hr : 2 ≤ r) (hx : x ≤ treeNumber (r + 1)) :
    fgh 3 (hardy s (secondMarker r) x + 8) < treeNumber (r + 2) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hlim : IsSuccLimit (secondMarker (r' + 1)) := eps_limit (secondMarker_eps r')
  have hT12 : 12 ≤ treeNumber (r' + 2) := by
    have h1 := treeNumber_ge_fgh3 (n := r' + 2) (by omega)
    have h2 := fgh_infl 3 (r' + 2 + 18) (by omega)
    omega
  rw [hardy_limit _ hlim]
  have hbr_lt := s.lt _ hlim x
  have hbr_norm : norm (s.bracket (secondMarker (r' + 1)) x) ≤ runNorm (treeNumber (r' + 2) + 1) := by
    have h1 := hstep (secondMarker_lt_limit (r' + 1)) hlim x
    rw [norm_secondMarker r'] at h1
    have hbase := base_le_runNorm (treeNumber (r' + 2))
    have hstep_r : runNorm (treeNumber (r' + 2) + 1) =
        (treeNumber (r' + 2) + 4) * runNorm (treeNumber (r' + 2)) + treeNumber (r' + 2) + 6 := rfl
    nlinarith
  exact clocked_lower_b2_amp hstep hr hT12 hbr_lt hbr_norm hx le_rfl

/-- **Sharp lower bound at `b_r{2}` (`r ≥ 2`) for any `GoodFS` system.** -/
theorem secondMarker_lt_TREE_of_goodFS {s : LimitSteps} (hs : GoodFS s)
    {r x : ℕ} (hr : 2 ≤ r) (hx : x ≤ treeNumber (r + 1)) :
    hardy s (secondMarker r) x < treeNumber (r + 2) := by
  have h1 := secondMarker_lt_TREE_of_norm_step hs.norm_step hr hx
  have h2 := fgh_infl 3 (hardy s (secondMarker r) x + 8) (by omega)
  omega

/-- **Sharp lower bound at `b_r{2}` (`r ≥ 2`) for the canonical fundamental sequences.** -/
theorem secondMarker_lt_TREE {r x : ℕ} (hr : 2 ≤ r) (hx : x ≤ treeNumber (r + 1)) :
    hardy semSteps (secondMarker r) x < treeNumber (r + 2) :=
  secondMarker_lt_TREE_of_goodFS semSteps_goodFS hr hx

/-- In particular, at `x = TREE(r + 1)`, `b_r{2}` strictly underestimates `TREE(r + 2)` for all `r ≥ 2`,
making `3` the exact least canonical row index of `b_r` bounding `TREE(r + 2)` at `TREE(r + 1)`. -/
theorem secondMarker_at_pred_lt_TREE {r : ℕ} (hr : 2 ≤ r) :
    hardy semSteps (secondMarker r) (treeNumber (r + 1)) < treeNumber (r + 2) :=
  secondMarker_lt_TREE hr le_rfl

end
end TreeLean.Semantic
