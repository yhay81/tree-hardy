import TreeLean.Semantic.Norm
import TreeLean.C.QuantitativeStep
import TreeLean.C.OrdinaryLeaf

/-!
# Syntax-free Hardy upper bound `TREE(n) < H_Λ(n - 1)`

This module connects the quasi-order name calculus `C.Nm` directly to the intrinsic ordinal norm
`Semantic.norm`, eliminating `C/ThetaWrite.lean`, `PublishedHardy.Term`, and all `.marker` terms:

1. **Linear Name-Norm Bound** (`norm_o_le`): for every quasi-order name `Y : C.Nm`,
   `norm (o Y) ≤ 3 * nameSize Y`, and `norm (checkpoint (o Y)) ≤ 3 * nameSize Y + 2`.
2. **Uniform First-Tree Step** (`first_step_below_marker`): after deleting the mandatory first
   leaf of a `TREE(n)` (`n = q + 2 ≥ 3`) bad sequence, the variadic step at `t₀` (`t₀.size ≤ 2`,
   so at most one child) lands in `N₀` with `nameSize N₀ ≤ 2 * q + 7` and
   `checkpoint (o N₀) * 2 < b_q := ϑ(Ω^ω · q + Ω)`, proved uniformly without case-splitting on `t₀`.
3. **Marker norms and upper bounds**: inputs at least two at `Θ_{n-1}` reach at least two marker
   iterations. One pays the initial budget, and the final checkpoint in the next iteration bounds
   the Ackermann image of every bad-sequence length (`ackermann_bad_length_lt_hardy_level`).
-/

namespace TreeLean.Semantic
open Ordinal Order Theta FDW C
noncomputable section

/-! ## 1. Intrinsic norm of Hessenberg natural sums and quasi-order names -/

private theorem normDigFn_le (ξ : Ordinal.{0}) (j : ℕ) :
    normDigFn ξ j ≤ max j (norm (dig big j ξ)) := by
  unfold normDigFn
  dsimp only
  split_ifs <;> omega

private theorem le_sum_of_mem {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ l.sum
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [List.mem_cons, List.sum_cons] at h ⊢
    rcases h with rfl | h
    · omega
    · have := le_sum_of_mem h; omega

private theorem list_length_le_sum_norm : ∀ (l : List Ordinal.{0}), l.length ≤ (l.map norm).sum
  | [] => by simp
  | x :: xs => by
    have hx := norm_pos x
    have ih := list_length_le_sum_norm xs
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem norm_S_nonempty : ∀ (n : ℕ) {L : List Ordinal.{0}},
    L.length ≤ n → L ≠ [] → norm (S L) = (L.map fun e => norm (ω ^ e)).sum
  | 0, L, hn, hne => absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | n + 1, L, hn, hne => by
    obtain ⟨a, A, hA⟩ : ∃ a A, sortDesc L = a :: A := by
      rcases h : sortDesc L with _ | ⟨a, A⟩
      · exact absurd ((sortDesc_perm L).symm.length_eq.trans (by rw [h])) (by simpa using hne)
      · exact ⟨a, A, rfl⟩
    have hperm_sum : (L.map fun e => norm (ω ^ e)).sum =
        ((a :: A).map fun e => norm (ω ^ e)).sum := by
      have hp := (sortDesc_perm L).symm.map (fun e => norm (ω ^ e))
      rw [hp.sum_eq, hA]
    have hpw := sortDesc_pairwise L
    rw [hA, List.pairwise_cons] at hpw
    have hSA_eq : S L = ω ^ a + S A := by
      rw [S, hA, sumW_cons, S, sortDesc_eq_of_pairwise hpw.2]
    have hlA : L.length = A.length + 1 := by
      rw [← (sortDesc_perm L).length_eq, hA]; rfl
    by_cases hAne : A = []
    · subst hAne
      rw [hperm_sum, hSA_eq, S_nil, add_zero]
      simp
    · have hSA0 : S A ≠ 0 := (S_pos hAne).ne'
      have hSA_lt : S A < ω ^ Order.succ a :=
        S_lt fun x hx => Order.lt_succ_of_le (hpw.1 x hx)
      have hp : ω ^ a + S A < ω ^ a * ω := by
        have hsucc : ω ^ Order.succ a = ω ^ a * ω := by
          rw [Order.succ_eq_add_one, opow_add, opow_one]
        rw [← hsucc]
        exact isPrincipal_add_omega0_opow (Order.succ a)
          ((opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_succ a)) hSA_lt
      rw [hperm_sum, hSA_eq, norm_sum_cnf hSA0 hp, norm_S_nonempty n (by omega) hAne]
      simp

theorem norm_nadd_le (x y : Ordinal.{0}) : norm (nadd x y) ≤ norm x + norm y := by
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_nadd, norm_zero]; omega
  · by_cases hy0 : y = 0
    · subst hy0; rw [nadd_zero, norm_zero]; omega
    · have hx_ne : CE x ≠ [] := fun h => hx0 (by rw [← S_CE x, h, S_nil])
      have hy_ne : CE y ≠ [] := fun h => hy0 (by rw [← S_CE y, h, S_nil])
      have hxy_ne : CE x ++ CE y ≠ [] := by simp [hx_ne]
      have h1 := norm_S_nonempty (CE x ++ CE y).length le_rfl hxy_ne
      have h2 := norm_S_nonempty (CE x).length le_rfl hx_ne
      have h3 := norm_S_nonempty (CE y).length le_rfl hy_ne
      rw [S_CE] at h2 h3
      unfold nadd
      rw [h1, List.map_append, List.sum_append, ← h2, ← h3]

theorem norm_naddL_nonempty : ∀ {xs : List Ordinal.{0}},
    xs ≠ [] → norm (naddL xs) ≤ (xs.map norm).sum
  | [], h => absurd rfl h
  | [x], _ => by simp [naddL]
  | x :: y :: ys, _ => by
    rw [naddL]
    have ih := norm_naddL_nonempty (List.cons_ne_nil y ys)
    have h := norm_nadd_le x (naddL (y :: ys))
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem norm_naddL_le (xs : List Ordinal.{0}) : norm (naddL xs) ≤ (xs.map norm).sum + 1 := by
  cases xs with
  | nil => simp [naddL, norm_zero]
  | cons x xs =>
    have h := norm_naddL_nonempty (List.cons_ne_nil x xs)
    omega

theorem norm_checkpoint_le {α : Ordinal.{0}} (hα : α < limitOrdinal) :
    norm (checkpoint α) ≤ norm α + 2 := by
  have hα_big : α < big := hα.trans top_lt_big
  have hbig_lt2 : big < big ^ 2 := by
    simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
  have hξ_lt2 : big + α < big ^ 2 :=
    (pow_principal goodOmega_omegaOne 2) hbig_lt2 (hα_big.trans hbig_lt2)
  have hξ_w : big + α < weight := hξ_lt2.trans (pow_lt_W goodOmega_omegaOne 2)
  have hξ_ep : big + α < endpoint := big_add_lt_endpoint hα_big
  have hm : (big + α) % weight < big ^ 2 := by rwa [mod_eq_of_lt hξ_w]
  rw [checkpoint, norm_collapse hξ_ep hm]
  have hsup : (Finset.range 2).sup (normDigFn (big + α)) ≤ norm α + 1 := by
    refine Finset.sup_le fun j hj => ?_
    have hj_lt : j < 2 := Finset.mem_range.1 hj
    have hle := normDigFn_le (big + α) j
    have hpos := norm_pos α
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [dig_add_small_zero (dvd_refl big) hα_big] at hle
      omega
    · rw [dig_add_small_pos (dvd_refl big) hα_big (by omega)] at hle
      have hd1 : dig big 1 big = 1 := by
        simpa using dig_top goodOmega_omegaOne (k := 1) (one_lt_Omega goodOmega_omegaOne)
          (pow_pos' goodOmega_omegaOne 1)
      rw [hd1, norm_one] at hle
      omega
  omega

private theorem dig_pack_zero_or_mem : ∀ {l : List Ordinal.{0}},
    (∀ x ∈ l, x < big) → ∀ j : ℕ, dig big j (pack l) = 0 ∨ dig big j (pack l) ∈ l
  | [], _, j => Or.inl (dig_zero_arg j)
  | a :: l, hl, j => by
    have ha : a < big := hl a (by simp)
    have hrest : ∀ x ∈ l, x < big := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [pack]
    rcases lt_trichotomy j l.length with hlt | rfl | hgt
    · rw [dig_mul_add hlt]
      rcases dig_pack_zero_or_mem hrest j with h0 | hm
      · exact Or.inl h0
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    · rw [dig_top goodOmega_omegaOne ha (pack_bound hrest)]
      exact Or.inr (List.mem_cons_self ..)
    · have hlt_pow : big ^ l.length * a + pack l < big ^ (l.length + 1) :=
        lt_pow_succ_of ha (pack_bound hrest)
      rw [dig_eq_zero_of_lt goodOmega_omegaOne
        (hlt_pow.trans_le (pow_le_pow' goodOmega_omegaOne (by omega : l.length + 1 ≤ j)))]
      exact Or.inl rfl

mutual
  private theorem o_zero_or_omega_le : ∀ Y : Nm, o Y = 0 ∨ ω ≤ o Y
    | .prodL Bs => Or.inr (omega0_lt_of_omega0_opow_eq_self (o_prodL_eps Bs)).le
    | .tree V Ys => Or.inr (omega0_lt_of_omega0_opow_eq_self
        (oT_eps V.card fun a ha => by
          rw [oL_eq] at ha; obtain ⟨B, _, rfl⟩ := List.mem_map.1 ha; exact o_lt_big B)).le
    | .sumL Bs => by
      rw [o]
      exact oL_zero_or_omega_le Bs

  private theorem oL_zero_or_omega_le : ∀ Bs : List Nm, naddL (oL Bs) = 0 ∨ ω ≤ naddL (oL Bs)
    | [] => Or.inl rfl
    | B :: Bs => by
      rw [oL, naddL]
      rcases o_zero_or_omega_le B with h0 | hω
      · rw [h0, zero_nadd]; exact oL_zero_or_omega_le Bs
      · exact Or.inr (hω.trans (le_nadd_left _ _))
end

private theorem norm_oT_le (m : ℕ) {as : List Ordinal.{0}}
    (has : ∀ a ∈ as, a < limitOrdinal) (hω : ∀ a ∈ as, a = 0 ∨ ω ≤ a) :
    norm (oT m as) ≤ (as.map norm).sum + 3 := by
  let M := (as.map norm).sum
  let k := max 2 as.length
  have hbig : ∀ x ∈ as.reverse, x < big := fun x hx =>
    (has x (List.mem_reverse.1 hx)).trans top_lt_big
  let ξ := big + weight * (m : Ordinal.{0}) + pack as.reverse
  have hξ_ep : ξ < endpoint := oT_arg_lt m hbig
  have hpack_k : pack as.reverse < big ^ k := by
    have hb := pack_bound hbig
    rw [List.length_reverse] at hb
    exact hb.trans_le (pow_le_pow' goodOmega_omegaOne (le_max_right 2 as.length))
  have hm_mod : ξ % weight < big ^ k := by
    cases m with
    | zero =>
      dsimp only [ξ]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hξ_w : big + pack as.reverse < weight := big_add_pack_lt_weight hbig
      rw [mod_eq_of_lt hξ_w]
      have hbig_k : big < big ^ k := by
        have h12 : big < big ^ 2 := by
          simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
        exact h12.trans_le (pow_le_pow' goodOmega_omegaOne (le_max_left 2 as.length))
      exact (pow_principal goodOmega_omegaOne k) hbig_k hpack_k
    | succ q =>
      dsimp only [ξ]
      rw [big_add_weight_mul_succ q, mul_add_mod_self,
        mod_eq_of_lt (hpack_k.trans (pow_lt_W goodOmega_omegaOne k))]
      exact hpack_k
  rw [oT, norm_collapse hξ_ep hm_mod]
  have hdig_pack : ∀ j', norm (dig big j' (pack as.reverse)) ≤ M + 1 := fun j' => by
    rcases dig_pack_zero_or_mem hbig j' with h0 | hmem
    · rw [h0, norm_zero]; omega
    · have hm_as : dig big j' (pack as.reverse) ∈ as := List.mem_reverse.1 hmem
      have hle : norm (dig big j' (pack as.reverse)) ≤ M :=
        le_sum_of_mem (List.mem_map_of_mem hm_as)
      omega
  have hsup : (Finset.range k).sup (normDigFn ξ) ≤ M + 2 := by
    refine Finset.sup_le fun j hj => ?_
    have hj_lt : j < max 2 as.length := Finset.mem_range.1 hj
    have hlen_le : as.length ≤ M := list_length_le_sum_norm as
    have hj_M : j ≤ M + 1 := by omega
    have hfn := normDigFn_le ξ j
    have hdig_le : norm (dig big j ξ) ≤ M + 2 := by
      cases m with
      | succ q =>
        dsimp only [ξ]
        rw [big_add_weight_mul_succ q, dig_W_mul_add]
        have := hdig_pack j; omega
      | zero =>
        dsimp only [ξ]
        simp only [Nat.cast_zero, mul_zero, add_zero]
        set p := pack as.reverse
        by_cases hp2 : big ^ 2 ≤ p
        · have h12 : big < big ^ 2 := by
            simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
          rw [(pow_principal goodOmega_omegaOne 2).add_eq_right_of_le h12 hp2]
          have := hdig_pack j; omega
        · push Not at hp2
          set c1 := p / big
          set c0 := p % big
          have hc0 : c0 < big := mod_lt p (Omega_pos goodOmega_omegaOne).ne'
          have hc1 : c1 < big := (lt_mul_iff_div_lt (Omega_pos goodOmega_omegaOne).ne').1
            (by simpa only [pow_two] using hp2)
          have hc1' : 1 + c1 < big :=
            eps_principal goodOmega_omegaOne.opow_eq (one_lt_Omega goodOmega_omegaOne) hc1
          have hv : p = big * c1 + c0 := (div_add_mod p big).symm
          have hv' : big + p = big * (1 + c1) + c0 := by rw [hv, ← add_assoc, mul_add, mul_one]
          match j with
          | 0 =>
            have hd0 : dig big 0 (big + p) = dig big 0 p := by
              rw [hv', hv, dig_zero, dig_zero, mul_add_mod_self, mul_add_mod_self]
            rw [hd0]; have := hdig_pack 0; omega
          | 1 =>
            have hd1_p : dig big 1 p = c1 := by
              rw [hv]
              simpa only [pow_one] using dig_top goodOmega_omegaOne (k := 1) hc1
                (by simpa only [pow_one] using hc0)
            have hd1_bp : dig big 1 (big + p) = 1 + c1 := by
              rw [hv']
              simpa only [pow_one] using dig_top goodOmega_omegaOne (k := 1) hc1'
                (by simpa only [pow_one] using hc0)
            rw [hd1_bp]
            rcases dig_pack_zero_or_mem hbig 1 with hc1_0 | hc1_mem
            · rw [hd1_p] at hc1_0; rw [hc1_0, add_zero, norm_one]; omega
            · rw [hd1_p] at hc1_mem
              rcases hω c1 (List.mem_reverse.1 hc1_mem) with hc1_0 | hω_c1
              · rw [hc1_0, add_zero, norm_one]; omega
              · rw [Ordinal.one_add_of_omega0_le hω_c1]
                have hle : norm c1 ≤ M :=
                  le_sum_of_mem (List.mem_map_of_mem (List.mem_reverse.1 hc1_mem))
                omega
          | j' + 2 =>
            have hbp2 : big + p < big ^ 2 := (pow_principal goodOmega_omegaOne 2)
              (by simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)) hp2
            rw [dig_eq_zero_of_lt goodOmega_omegaOne
              (hbp2.trans_le (pow_le_pow' goodOmega_omegaOne (by omega : 2 ≤ j' + 2))), norm_zero]
            omega
    omega
  omega

mutual
  /-- **Linear Name-Norm Bound**: every quasi-order name `Y : Nm` has ordinal norm at most
  `3 * nameSize Y`. -/
  theorem norm_o_le : ∀ Y : Nm, norm (o Y) ≤ 3 * nameSize Y
    | .sumL Bs => by
      rw [o, oL_eq, nameSize]
      have h1 := norm_naddL_le (Bs.map o)
      rw [List.map_map] at h1
      have h2 := norm_oL_sum_le Bs
      omega
    | .prodL Bs => by
      rw [o, oL_eq, nameSize]
      have hsum_lt : naddL (Bs.map o) < limitOrdinal :=
        naddL_lt_fix top_epsilon fun a ha => by
          obtain ⟨B, _, rfl⟩ := List.mem_map.1 ha; exact o_lt_top B
      have hcp : norm (collapse (big + naddL (Bs.map o))) ≤ norm (naddL (Bs.map o)) + 2 :=
        norm_checkpoint_le hsum_lt
      cases Bs with
      | nil =>
        simp only [List.map_nil, naddL, norm_zero, namesSize] at hcp ⊢
        omega
      | cons B Bs' =>
        have h1 := norm_naddL_nonempty (List.cons_ne_nil (o B) (Bs'.map o))
        rw [← List.map_cons, List.map_map] at h1
        have h2 := norm_oL_sum_le (B :: Bs')
        omega
    | .tree V Ys => by
      rw [o, oL_eq, nameSize]
      have h1 := norm_oT_le (as := Ys.map o) V.card
        (fun a ha => by obtain ⟨B, _, rfl⟩ := List.mem_map.1 ha; exact o_lt_top B)
        (fun a ha => by obtain ⟨B, _, rfl⟩ := List.mem_map.1 ha; exact o_zero_or_omega_le B)
      rw [List.map_map] at h1
      have h2 := norm_oL_sum_le Ys
      omega

  theorem norm_oL_sum_le : ∀ Ys : List Nm,
      (Ys.map (norm ∘ o)).sum ≤ 3 * namesSize Ys
    | [] => by simp [namesSize]
    | Y :: Ys => by
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, namesSize]
      have h1 := norm_o_le Y
      have h2 := norm_oL_sum_le Ys
      omega
end

theorem norm_checkpoint_o_le (Y : Nm) : norm (checkpoint (o Y)) ≤ 3 * nameSize Y + 2 :=
  (norm_checkpoint_le (o_lt_top Y)).trans (Nat.add_le_add_right (norm_o_le Y) 2)

/-! ## 2. Elementary growth inequalities for `stepBudget` and `fgh 3` -/

theorem stepBudget_le_pow (K : ℕ) : ∀ h : ℕ, stepBudget K h ≤ (K + h + 5) ^ (4 * h)
  | 0 => by simp [stepBudget]
  | h + 1 => by
    have ih := stepBudget_le_pow K h
    set B := K + (h + 1) + 5
    have hB : 6 ≤ B := by omega
    have hbase : K + h + 4 ≤ B := by omega
    have hprev : stepBudget K h ≤ B ^ (4 * h) :=
      ih.trans (Nat.pow_le_pow_left (by omega) _)
    have hsum : K + stepBudget K h + 5 ≤ B * B ^ (4 * h) := by
      cases h with
      | zero =>
        simp only [stepBudget, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
        omega
      | succ h' =>
        have hBp : B ≤ B ^ (4 * (h' + 1)) :=
          le_trans (by simp) (Nat.pow_le_pow_right (by omega) (show 1 ≤ 4 * (h' + 1) by omega))
        have h2 : 2 * B ^ (4 * (h' + 1)) ≤ B * B ^ (4 * (h' + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    calc
      stepBudget K (h + 1) = (K + h + 4) ^ 3 * (K + stepBudget K h + 5) := rfl
      _ ≤ B ^ 3 * (B * B ^ (4 * h)) := Nat.mul_le_mul (Nat.pow_le_pow_left hbase 3) hsum
      _ = B ^ (4 * (h + 1)) := by rw [← Nat.mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega

private theorem two_sq_le_pow : ∀ y : ℕ, 7 ≤ y → 2 * y ^ 2 ≤ 2 ^ y
  | 0, h => by omega
  | y + 1, h => by
    by_cases hy : y = 6
    · subst hy; decide
    · have ih := two_sq_le_pow y (by omega)
      have h1 : 2 * (y + 1) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
      rw [pow_succ' 2 y]
      linarith

private theorem four_sq_le_pow : ∀ y : ℕ, 9 ≤ y → 4 * y ^ 2 + 5 ≤ 2 ^ y
  | 0, h => by omega
  | y + 1, h => by
    by_cases hy : y = 8
    · subst hy; decide
    · have ih := four_sq_le_pow y (by omega)
      have h1 : 4 * (y + 1) ^ 2 + 5 ≤ 2 * (4 * y ^ 2 + 5) := by nlinarith
      rw [pow_succ' 2 y]
      linarith

private theorem fgh3_dominates {K F i h y : ℕ}
    (hy : 60 ≤ y) (hK : K ≤ y) (hF : F ≤ y) (hi : i + 10 ≤ y) (hh : h ≤ y ^ 2) :
    6 * stepBudget K h + 8 * F + (i + 1) + 60 ≤ fgh 3 y := by
  have hbase : K + h + 5 ≤ 2 ^ y :=
    (by nlinarith : K + h + 5 ≤ 2 * y ^ 2).trans (two_sq_le_pow y (by omega))
  have hsb : stepBudget K h ≤ 2 ^ (4 * y ^ 3) := by
    calc
      stepBudget K h ≤ (K + h + 5) ^ (4 * h) := stepBudget_le_pow K h
      _ ≤ (2 ^ y) ^ (4 * h) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ (y * (4 * h)) := (pow_mul 2 y (4 * h)).symm
      _ ≤ 2 ^ (4 * y ^ 3) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have htail : 8 * F + (i + 1) + 60 ≤ 10 * 2 ^ (4 * y ^ 3) := by
    have hle : y ≤ 2 ^ (4 * y ^ 3) :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans
        (Nat.pow_le_pow_right (by decide) (by nlinarith))
    omega
  have hlhs : 6 * stepBudget K h + 8 * F + (i + 1) + 60 ≤ 2 ^ (4 * y ^ 3 + 4) := by
    have h16 : 16 * 2 ^ (4 * y ^ 3) = 2 ^ (4 * y ^ 3 + 4) := by
      rw [pow_add]; norm_num; ring
    omega
  have hexp : 4 * y ^ 3 + 4 ≤ fgh 2 y := by
    rw [fgh_two]
    have h4 := four_sq_le_pow y (by omega)
    have hmul := Nat.mul_le_mul_right y h4
    nlinarith
  have hstep2 : 2 ^ (4 * y ^ 3 + 4) ≤ (fgh 2)^[2] y := by
    have hpos : 1 ≤ fgh 2 y := by have := fgh_two_infl (z := y) (by omega); omega
    calc
      2 ^ (4 * y ^ 3 + 4) ≤ 2 ^ (fgh 2 y) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ 2 ^ (fgh 2 y) * fgh 2 y := Nat.le_mul_of_pos_right _ hpos
      _ = fgh 2 (fgh 2 y) := (fgh_two _).symm
      _ = (fgh 2)^[2] y := rfl
  exact hlhs.trans (hstep2.trans (iter_mono (fun _ hz => fgh_two_infl hz) (by omega) (by omega)))

/-! ## 3. Residual descent chain along a bad tail -/

private theorem residual_chain {q : ℕ} :
    ∀ (us : List (T (Fin (q + 1)))) (N : Nm) (e : U → U) (K F i : ℕ),
      nameSize N ≤ K →
      (∀ t : T (Fin (q + 1)), (e (enc t)).size ≤ F * t.size) →
      (∀ j (hj : j < us.length), us[j].size ≤ i + j + 3) →
      (∀ u ∈ us, mem N (e (enc u))) →
      BadR (le N) (us.map (e ∘ enc)) →
      ∃ (Ns : Fin (us.length + 1) → Nm) (Bs : Fin (us.length + 1) → ℕ),
        Ns ⟨0, Nat.succ_pos _⟩ = N ∧
        Bs ⟨0, Nat.succ_pos _⟩ = 6 * K + F + i + 60 ∧
        (∀ j (hj : j < us.length), o (Ns ⟨j + 1, by omega⟩) < o (Ns ⟨j, by omega⟩)) ∧
        (∀ j, 2 * norm (checkpoint (o (Ns j))) + 7 ≤ Bs j) ∧
        (∀ j (hj : j < us.length) y, Bs ⟨j, by omega⟩ < y → Bs ⟨j + 1, by omega⟩ ≤ fgh 3 y)
  | [], N, _, K, F, i, hK, _, _, _, _ => by
    refine ⟨fun _ => N, fun _ => 6 * K + F + i + 60, rfl, rfl,
      fun j hj => by simp at hj, fun _ => ?_, fun j hj => by simp at hj⟩
    dsimp only
    have hc := norm_checkpoint_o_le N
    omega
  | u :: rest, N, e, K, F, i, hK, hF, hsize, hmem, hbad => by
    have hu_size : u.size ≤ i + 3 := by
      have h0 := hsize 0 (by simp)
      simpa using h0
    let h := F * (i + 3)
    have hz_size : (e (enc u)).size ≤ h := (hF u).trans (Nat.mul_le_mul_left F hu_size)
    obtain ⟨N₁, e₁, hg, he₁, hN₁⟩ :=
      quantitative_step K h N (e (enc u)) hK hz_size (hmem u (by simp))
    have hF1 : ∀ t : T (Fin (q + 1)), ((e₁ ∘ e) (enc t)).size ≤ (8 * F) * t.size := fun t => by
      have h1 := he₁ (e (enc t))
      have h2 := hF t
      dsimp only [Function.comp_apply]
      nlinarith
    have hsize1 : ∀ j (hj : j < rest.length), rest[j].size ≤ (i + 1) + j + 3 := fun j hj => by
      have := hsize (j + 1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    have hnot_u : ∀ j (hj : j < rest.length), ¬ le N (e (enc u)) (e (enc rest[j])) := fun j hj => by
      have := hbad 0 (j + 1) (Nat.succ_pos j) (by simpa using hj)
      simpa using this
    have hmem1 : ∀ v ∈ rest, mem N₁ ((e₁ ∘ e) (enc v)) := fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact hg.mem _ (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hj))) (hnot_u j hj)
    have hbad1 : BadR (le N₁) (rest.map ((e₁ ∘ e) ∘ enc)) := fun a b hab hb => by
      have hb' : b < rest.length := by simpa using hb
      have ha' : a < rest.length := hab.trans hb'
      simp only [List.getElem_map, Function.comp_apply]
      intro hle
      have h0 := hg.refl _ _
        (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem ha'))) (hnot_u a ha')
        (hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hb'))) (hnot_u b hb') hle
      have := hbad (a + 1) (b + 1) (Nat.add_lt_add_right hab 1) (by simpa using hb')
      simp only [List.getElem_map, List.getElem_cons_succ, Function.comp_apply] at this
      exact this h0
    obtain ⟨Ns', Bs', hN0', hB0', hdesc', hcost', hstep'⟩ :=
      residual_chain rest N₁ (e₁ ∘ e) (stepBudget K h) (8 * F) (i + 1)
        hN₁ hF1 hsize1 hmem1 hbad1
    let Ns : Fin ((u :: rest).length + 1) → Nm := fun j =>
      match j with
      | ⟨0, _⟩ => N
      | ⟨k + 1, hk⟩ => Ns' ⟨k, by simp at hk; omega⟩
    let Bs : Fin ((u :: rest).length + 1) → ℕ := fun j =>
      match j with
      | ⟨0, _⟩ => 6 * K + F + i + 60
      | ⟨k + 1, hk⟩ => Bs' ⟨k, by simp at hk; omega⟩
    refine ⟨Ns, Bs, rfl, rfl, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => change o (Ns' ⟨0, _⟩) < o N; rw [hN0']; exact hg.lt
      | succ k => exact hdesc' k (by simp at hj; omega)
    · rintro ⟨_ | k, hk⟩
      · have hc := norm_checkpoint_o_le N
        dsimp only [Ns, Bs]; omega
      · exact hcost' ⟨k, by simp at hk; omega⟩
    · intro j hj y hy
      cases j with
      | zero =>
        change Bs' ⟨0, _⟩ ≤ fgh 3 y
        rw [hB0']
        change 6 * K + F + i + 60 < y at hy
        have hh_le : h ≤ y ^ 2 := by
          have h1 : F ≤ y := by omega
          have h2 : i + 3 ≤ y := by omega
          simpa only [sq] using Nat.mul_le_mul h1 h2
        exact fgh3_dominates (by omega) (by omega) (by omega) (by omega) hh_le
      | succ k => exact hstep' k (by simp at hj; omega) y hy

/-! ## 4. Marker levels `b_q = ϑ(Ω^ω · q + Ω)` and uniform first-tree step `t₀` -/

private abbrev markerP (q : ℕ) : Ordinal.{0} := weight * (q : ℕ) + big
private abbrev markerB (q : ℕ) : Ordinal.{0} := collapse (markerP q)
private abbrev markerHigh (q : ℕ) : Ordinal.{0} := collapse (markerP q + 1)
private abbrev levelAt (q : ℕ) : Ordinal.{0} := collapse (weight * (q + 1 : ℕ))

private theorem dd_affordable' {ξ b : Ordinal.{0}} (hle : ξ ≤ endpoint) (he : ω ^ b = b)
    (hb : b ≤ big) (hd : DD big b ξ) : affordable ξ b :=
  (affordable_epsilon hle he).2 (dig_lt_of_DD goodOmega_omegaOne he hb hd)

private theorem markerP_lt_endpoint (q : ℕ) : markerP q < endpoint :=
  W_mul_add_lt_omega (i := q) (by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1)

private theorem markerP_le (q : ℕ) : markerP q ≤ endpoint := (markerP_lt_endpoint q).le

private theorem marker_bounds (q : ℕ) :
    ω ^ markerB q = markerB q ∧ markerB q * ω < markerHigh q ∧
      markerHigh q < levelAt q ∧ levelAt q < limitOrdinal := by
  have lt : markerP q + 1 < weight * (q + 1 : ℕ) := by
    have step : big < big ^ 2 := by
      simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
    have h : big + 1 < weight := (succ_le_iff.2 step).trans_lt (pow_lt_W goodOmega_omegaOne 2)
    simpa only [markerP, add_assoc] using W_mul_add_lt_succ (i := q) h
  have eb : weight * (q + 1 : ℕ) ≤ endpoint := mul_le_mul_right (natCast_lt_omega0 _).le _
  have cp := (collapse_isLeast ((lt_add_one (markerP q)).le.trans (lt.le.trans eb))).1
  have ch := (collapse_isLeast (lt.le.trans eb)).1
  have ep := high_candidate_epsilon (le_add_self : big ≤ markerP q) cp
  have eh := high_candidate_epsilon ((le_add_self : big ≤ markerP q).trans (lt_add_one _).le) ch
  have top := semSteps.lt _ (eps_limit top_epsilon) (q + 1)
  rw [sem_top] at top
  have et : ω ^ levelAt q = levelAt q := collapse_level_eps q
  have digits {v : Ordinal.{0}} : DD big v (markerP q) :=
    .add (DD.W_mul goodOmega_omegaOne q) .omega
  have less := ch.2.2.2 (markerP q) (lt_add_one _)
    (dd_affordable' ((lt_add_one _).le.trans (lt.le.trans eb)) eh ch.1.le digits)
  have mult := isPrincipal_mul_omega0_opow_opow (markerHigh q)
  rw [eh, eh] at mult
  exact ⟨ep, mult less (by simpa only [opow_one] using eps_opow_lt eh (eps_one_lt eh)),
    (collapse_lt_iff lt eb).2 (dd_affordable' (lt.le.trans eb) et (top.trans top_lt_big).le
      (.add digits (.base (eps_one_lt et)))), top⟩

private theorem markerB_lt_limit (q : ℕ) : markerB q < limitOrdinal :=
  let ⟨_, lt, hl, top⟩ := marker_bounds q
  (le_mul_left _ omega0_pos).trans_lt (lt.trans (hl.trans top))

private theorem norm_markerB {q : ℕ} (hq : 1 ≤ q) : norm (markerB q) = 2 := by
  have hlt : markerP q < endpoint := markerP_lt_endpoint q
  have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  have hbig2 : big < big ^ 2 := by
    simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
  have hm : markerP q % weight < big ^ 2 := by
    rw [markerP, mul_add_mod_self, mod_eq_of_lt hbw]; exact hbig2
  have hdiv : 1 ≤ markerP q / weight := by
    have hq1 : weight ≤ markerP q :=
      ((mul_one weight).symm.le.trans
        (mul_le_mul_right (by exact_mod_cast hq : (1 : Ordinal.{0}) ≤ q) weight)).trans le_self_add
    exact one_le_iff_pos.2 ((div_pos (W_ne_zero goodOmega_omegaOne)).2 hq1)
  rw [markerB, norm_collapse hlt hm]
  have hd0 : dig big 0 (markerP q) = 0 := by
    rw [markerP, dig_W_mul_add, dig_dvd_zero (by simp) Nat.zero_lt_one]
  have hd1 : dig big 1 (markerP q) = 1 := by
    rw [markerP, dig_W_mul_add]
    simpa using dig_top goodOmega_omegaOne (k := 1) (one_lt_Omega goodOmega_omegaOne)
      (pow_pos' goodOmega_omegaOne 1)
  have hsup : (Finset.range 2).sup (normDigFn (markerP q)) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun j hj => ?_
      have hj_lt : j < 2 := Finset.mem_range.1 hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · unfold normDigFn; dsimp only; rw [ite_eq_left hd0]; omega
      · unfold normDigFn; dsimp only
        rw [ite_eq_right (by rw [hd1]; exact one_ne_zero), ite_eq_left ⟨hdiv, hd1⟩]; omega
    · have h1 : normDigFn (markerP q) 1 = 1 := by
        unfold normDigFn; dsimp only
        rw [ite_eq_right (by rw [hd1]; exact one_ne_zero), ite_eq_left ⟨hdiv, hd1⟩]; omega
      exact h1 ▸ Finset.le_sup (f := normDigFn (markerP q)) (Finset.mem_range.2 (by decide))
  rw [hsup]; decide

private theorem norm_markerHigh {q : ℕ} (hq : 1 ≤ q) : norm (markerHigh q) = 2 := by
  have hbig2 : big < big ^ 2 := by
    simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
  have hb1_lt2 : big + 1 < big ^ 2 :=
    (pow_principal goodOmega_omegaOne 2) hbig2 ((one_lt_Omega goodOmega_omegaOne).trans hbig2)
  have hb1_w : big + 1 < weight := hb1_lt2.trans (pow_lt_W goodOmega_omegaOne 2)
  have hξ_eq : markerP q + 1 = weight * (q : ℕ) + (big + 1) := by simp [markerP, add_assoc]
  have hlt : markerP q + 1 < endpoint := hξ_eq ▸ W_mul_add_lt_omega hb1_w
  have hm : (markerP q + 1) % weight < big ^ 2 := by
    rw [hξ_eq, mul_add_mod_self, mod_eq_of_lt hb1_w]; exact hb1_lt2
  have hdiv : 1 ≤ (markerP q + 1) / weight := by
    have hq1 : weight ≤ markerP q + 1 :=
      (((mul_one weight).symm.le.trans
        (mul_le_mul_right (by exact_mod_cast hq : (1 : Ordinal.{0}) ≤ q) weight)).trans
        le_self_add).trans le_self_add
    exact one_le_iff_pos.2 ((div_pos (W_ne_zero goodOmega_omegaOne)).2 hq1)
  rw [markerHigh, norm_collapse hlt hm]
  have hd0 : dig big 0 (markerP q + 1) = 1 := by
    rw [hξ_eq, dig_W_mul_add, dig_add_small_zero (dvd_refl big) (one_lt_Omega goodOmega_omegaOne)]
  have hd1 : dig big 1 (markerP q + 1) = 1 := by
    rw [hξ_eq, dig_W_mul_add,
      dig_add_small_pos (dvd_refl big) (one_lt_Omega goodOmega_omegaOne) (by omega)]
    simpa using dig_top goodOmega_omegaOne (k := 1) (one_lt_Omega goodOmega_omegaOne)
      (pow_pos' goodOmega_omegaOne 1)
  have hsup : (Finset.range 2).sup (normDigFn (markerP q + 1)) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun j hj => ?_
      have hj_lt : j < 2 := Finset.mem_range.1 hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · unfold normDigFn; dsimp only
        rw [ite_eq_right (by rw [hd0]; exact one_ne_zero), ite_eq_left ⟨hdiv, hd0⟩]; omega
      · unfold normDigFn; dsimp only
        rw [ite_eq_right (by rw [hd1]; exact one_ne_zero), ite_eq_left ⟨hdiv, hd1⟩]; omega
    · have h1 : normDigFn (markerP q + 1) 1 = 1 := by
        unfold normDigFn; dsimp only
        rw [ite_eq_right (by rw [hd1]; exact one_ne_zero), ite_eq_left ⟨hdiv, hd1⟩]; omega
      exact h1 ▸ Finset.le_sup (f := normDigFn (markerP q + 1)) (Finset.mem_range.2 (by decide))
  rw [hsup]; decide

private theorem norm_markerB_mul_omega {q : ℕ} (hq : 1 ≤ q) : norm (markerB q * ω) = 3 := by
  have hcol : collapse (markerB q) = markerB q * ω :=
    (collapse_high_value le_add_self (markerP_le q)).2
  rw [← hcol]
  have hb_big : markerB q < big := (markerB_lt_limit q).trans top_lt_big
  have hb_w : markerB q < weight := hb_big.trans_le big_le_weight
  have hb_ep : markerB q < endpoint := hb_w.trans_le (le_mul_left weight omega0_pos)
  have hm : markerB q % weight < big ^ 1 := by rw [mod_eq_of_lt hb_w, pow_one]; exact hb_big
  have hq0 : markerB q / weight = 0 := div_eq_zero_of_lt hb_w
  have hd0 : dig big 0 (markerB q) = markerB q := by rw [dig_zero, mod_eq_of_lt hb_big]
  have hne0 : markerB q ≠ 0 := (eps_pos (marker_bounds q).1).ne'
  rw [norm_collapse hb_ep hm]
  simp only [Finset.range_one, Finset.sup_singleton, normDigFn, hd0, hne0, ite_false,
    hq0, nonpos_iff_eq_zero, one_ne_zero, false_and, Nat.zero_max, norm_markerB hq]
  omega

private theorem collapse_big_add_lt_markerB {q : ℕ} (hq : 1 ≤ q) {α : Ordinal.{0}}
    (hα : α < markerB q) : collapse (big + α) < markerB q := by
  have ep := (marker_bounds q).1
  have hb := (collapse_isLeast (markerP_le q)).1.1
  have hba : big + α < markerP q := by
    have h1 : big + α < weight := by
      have hba' : big + α = big + pack [α] := by simp [pack]
      rw [hba']; exact big_add_pack_lt_weight (by simpa using hα.trans hb)
    have h2 : weight ≤ weight * (q : ℕ) :=
      le_mul_left _ (by exact_mod_cast (by omega : 0 < q))
    exact (h1.trans_le h2).trans (lt_add_of_pos_right _ (Omega_pos goodOmega_omegaOne))
  exact (collapse_lt_iff hba (markerP_le q)).2
    (dd_affordable' (hba.le.trans (markerP_le q)) ep hb.le (.add .omega (.base hα)))

private theorem collapse_weight_add_lt_markerB {q : ℕ} {α : Ordinal.{0}}
    (hα : α < markerB q) : collapse (weight * (q : ℕ) + α) < markerB q := by
  have ep := (marker_bounds q).1
  have hb := (collapse_isLeast (markerP_le q)).1.1
  have hlt : weight * (q : ℕ) + α < markerP q := (add_lt_add_iff_left _).2 (hα.trans hb)
  exact (collapse_lt_iff hlt (markerP_le q)).2
    (dd_affordable' (hlt.le.trans (markerP_le q)) ep hb.le
      (.add (DD.W_mul goodOmega_omegaOne q) (.base hα)))

private theorem oT_zero_lt_markerB {q : ℕ} (hq : 1 ≤ q) {as : List Ordinal.{0}}
    (h : ∀ a ∈ as, a < markerB q) : oT 0 as < markerB q := by
  have ep := (marker_bounds q).1
  have hb := (collapse_isLeast (markerP_le q)).1.1
  rw [oT]; simp only [Nat.cast_zero, mul_zero, add_zero]
  have hbig : ∀ a ∈ as.reverse, a < big := fun a ha => (h a (List.mem_reverse.1 ha)).trans hb
  have hlt : big + pack as.reverse < markerP q := by
    have h1 := big_add_pack_lt_weight hbig
    have h2 : weight ≤ weight * (q : ℕ) :=
      le_mul_left _ (by exact_mod_cast (by omega : 0 < q))
    exact (h1.trans_le h2).trans (lt_add_of_pos_right _ (Omega_pos goodOmega_omegaOne))
  exact (collapse_lt_iff hlt (markerP_le q)).2
    (dd_affordable' (hlt.le.trans (markerP_le q)) ep hb.le
      (.add .omega (pack_dd fun a ha => h a (List.mem_reverse.1 ha))))

private theorem pack_short_lt_markerB {q : ℕ} {as : List Ordinal.{0}}
    (hlen : as.length ≤ 1) (h : ∀ a ∈ as, a < markerB q) :
    pack as.reverse < markerB q := by
  cases as with
  | nil => simp only [List.reverse_nil, pack]; exact eps_pos (marker_bounds q).1
  | cons a rest =>
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hrest
    simpa [pack] using h a (List.mem_singleton_self a)

private theorem leaf_step_below_marker {q : ℕ} (hq : 1 ≤ q) (b : Fin (q + 1)) :
    ∃ Z eZ, Good (.tree (Finset.range (q + 1)) []) (enc (T.node b [])) Z eZ ∧
      SmallImage eZ ∧ nameSize Z = q + 1 ∧ o Z < markerB q := by
  have hb : b.val ∈ Finset.range (q + 1) := Finset.mem_range.2 b.isLt
  have hcard : ((Finset.range (q + 1)).erase b.val).card = q := by
    rw [Finset.card_erase_of_mem hb, Finset.card_range]; omega
  let Z : Nm := .tree ((Finset.range (q + 1)).erase b.val) (YsV [] [] (fun _ => default))
  let eZ : U → U := eVar [] b.val [] (fun _ => id)
  have hYs : YsV [] [] (fun _ => default) = [] := rfl
  refine ⟨Z, eZ, ?_, small_eVar _ _ _ _ (fun _ => small_id), ?_, ?_⟩
  · rw [enc_node, List.map_nil]; exact good_var hb (fun _ hi => by simp at hi)
  · simp [Z, hYs, nameSize, namesSize, hcard]
  · simp only [Z, hYs, o, oT, hcard, oL, List.reverse_nil, pack, add_zero]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [big_add_weight_mul_succ r]
    simpa only [add_zero] using collapse_weight_add_lt_markerB (q := r + 1)
      (eps_pos (marker_bounds (r + 1)).1)

/-- **Uniform first residual step** at `t₀` (`t₀.size ≤ 2`): without splitting on `t₀`'s shape,
its child list has length at most `1` and every child is a leaf, so `good_var` uniformly drops
the variadic label count to `q` with at most one arity-`0` residual entry below `markerB q`. -/
theorem first_step_below_marker {q : ℕ} (hq : 1 ≤ q) (t₀ : T (Fin (q + 1)))
    (ht₀ : t₀.size ≤ 2) :
    ∃ N₀ e₀, Good (.tree (Finset.range (q + 1)) []) (enc t₀) N₀ e₀ ∧
      SmallImage e₀ ∧ nameSize N₀ ≤ 2 * q + 7 ∧ checkpoint (o N₀) * 2 < markerB q := by
  have ep := (marker_bounds q).1
  have h0_lt : (0 : Ordinal.{0}) < markerB q := eps_pos ep
  obtain ⟨a, cs⟩ := t₀
  have ha : a.val ∈ Finset.range (q + 1) := Finset.mem_range.2 a.isLt
  have hcard_a : ((Finset.range (q + 1)).erase a.val).card = q := by
    rw [Finset.card_erase_of_mem ha, Finset.card_range]; omega
  have hcs_sizeL : T.sizeL cs ≤ 1 := by simp only [T.size] at ht₀; omega
  have hcs_len : cs.length ≤ 1 := by
    cases cs with
    | nil => simp
    | cons c cs' =>
      cases cs' with
      | nil => simp
      | cons d _ =>
        have hc := T.size_pos c
        have hd := T.size_pos d
        simp [T.sizeL] at hcs_sizeL; omega
  have hchild : ∀ i : ℕ, ∃ Z eZ, SmallImage eZ ∧ nameSize Z = q + 1 ∧ o Z < markerB q ∧
      (∀ hi : i < cs.length, Good (.tree (Finset.range (q + 1)) []) (enc cs[i]) Z eZ) := by
    intro i
    by_cases hi : i < cs.length
    · cases hcsi : cs[i] with
      | node b bs =>
        have hbs_sz : (T.node b bs).size ≤ 1 := by
          have hi0 : i = 0 := by omega
          cases cs with
          | nil => simp at hi
          | cons c cs' =>
            have hnil : cs' = [] := List.eq_nil_of_length_eq_zero (by simpa using hcs_len)
            subst hnil hi0
            simp only [List.getElem_cons_zero] at hcsi
            rw [← hcsi]
            simpa [T.sizeL] using hcs_sizeL
        have hbs : bs = [] := T.eq_nil_of_size_le_one hbs_sz
        obtain ⟨Z, eZ, hg, heZ, hsz, ho⟩ := leaf_step_below_marker hq b
        exact ⟨Z, eZ, heZ, hsz, ho, fun hi' => by
          have heq : cs[i]'hi' = T.node b [] := hcsi.trans (congrArg (T.node b) hbs)
          rwa [heq]⟩
    · obtain ⟨Z, eZ, _, heZ, hsz, ho⟩ := leaf_step_below_marker hq ⟨0, Nat.succ_pos q⟩
      exact ⟨Z, eZ, heZ, hsz, ho, fun h => absurd h hi⟩
  choose Z eZ heZ hszZ hoZ hgZ using hchild
  let zs := cs.map enc
  let N₀ : Nm := .tree ((Finset.range (q + 1)).erase a.val) (YsV [] zs Z)
  let e₀ : U → U := eVar [] a.val zs eZ
  have hzs_len : zs.length ≤ 1 := by simp [zs, hcs_len]
  have hg : Good (.tree (Finset.range (q + 1)) []) (enc (T.node a cs)) N₀ e₀ := by
    rw [enc_node]
    refine good_var ha fun i hi => ?_
    have hi' : i < cs.length := by simpa [zs] using hi
    rw [List.getD_eq_getElem _ _ hi]
    simpa only [zs, List.getElem_map] using hgZ i hi'
  have he₀ : SmallImage e₀ := small_eVar _ _ _ _ heZ
  have hYs_len : (YsV [] zs Z).length ≤ 1 := by rw [YsV_length]; simp [hzs_len]
  have hentry : ∀ Y ∈ YsV [] zs Z, nameSize Y ≤ q + 6 ∧ o Y < markerB q := by
    intro Y hY
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hY
    have hp0 : p = 0 := by omega
    subst hp0
    have hp_zs : 0 < zs.length := by rw [YsV_length] at hp; simpa using hp
    rw [YsV_lt _ _ _ hp_zs]
    simp only [List.getD_nil]
    have hLp : Lp Z 0 = .prodL [wordN (Z 0)] := rfl
    rw [hLp]
    have hdef_sz : nameSize (default : Nm) = 1 := rfl
    have hdef_o : o (default : Nm) = 0 := rfl
    refine ⟨?_, ?_⟩
    · simp only [wordN, nameSize, namesSize, hszZ 0, hdef_sz, Finset.card_empty, Nat.add_zero]
      omega
    · have hoProd0 : o (.prodL []) < markerB q := by
        rw [o, oL, naddL]; exact collapse_big_add_lt_markerB hq h0_lt
      have hoWord : o (wordN (Z 0)) < markerB q := by
        rw [o_wordN]
        refine oT_zero_lt_markerB hq fun x hx => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hoProd0
        · exact hoZ 0
      rw [o, oL, oL, oL, hdef_o, naddL, naddL, naddL, nadd_zero, zero_nadd,
        o, oL, oL, naddL, naddL, nadd_zero]
      exact collapse_big_add_lt_markerB hq hoWord
  have hsz : nameSize N₀ ≤ 2 * q + 7 := by
    simp only [N₀, nameSize, hcard_a]
    cases hYs : YsV [] zs Z with
    | nil => simp [namesSize]; omega
    | cons Y rest =>
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by rw [hYs] at hYs_len; simpa using hYs_len)
      subst hrest
      have hY := (hentry Y (by rw [hYs]; simp)).1
      simp [namesSize]; omega
  have ho : o N₀ < markerB q := by
    simp only [N₀, o, oT, hcard_a, oL_eq]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [big_add_weight_mul_succ r]
    refine collapse_weight_add_lt_markerB (pack_short_lt_markerB (by simp [hYs_len]) fun x hx => ?_)
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hx
    exact (hentry Y hY).2
  have hM2 : checkpoint (o N₀) * 2 < markerB q := by
    rw [ord_mul_two, checkpoint]
    exact eps_principal ep (collapse_big_add_lt_markerB hq ho) (collapse_big_add_lt_markerB hq ho)
  exact ⟨N₀, e₀, hg, he₀, hsz, hM2⟩

/-! ## 5. Marker growth and main upper bound `TREE(n) < H_Λ(n - 1)` -/

/-- Passing through Θ_(j+1), …, Θ_1 gives a gain at each level before reaching β. -/
private theorem hit_below_levels (j z : ℕ) {β : Ordinal.{0}} (hlt : β < levelAt 0)
    (hz : 2 ≤ z) (hβ : norm β ≤ z) :
    ∃ w > z + j, Hits semSteps (levelAt j) z β w := by
  induction j generalizing z with
  | zero => simpa only [Nat.add_zero] using hit_norm (collapse_level_lt_top 1) hlt hβ
  | succ j ih =>
    obtain ⟨v, hv, step⟩ := hit_norm (x := z) (collapse_level_lt_top (j + 2))
      (collapse_level_strictMono (Nat.lt_succ_self (j + 1))) (by rwa [norm_collapse_level])
    obtain ⟨w, hw, go⟩ := ih v (by omega) (hβ.trans hv.le)
    exact ⟨w, by omega, step.trans go⟩

/-- One marker iteration pays the initial residual budget: descend the finite levels
before evaluating H_(ω²)(w) = 2^w w. -/
private theorem marker_initial_budget (r y : ℕ) (hy : 4 ≤ y) :
    12 * (r + 1) + 118 ≤ hardy semSteps (markerB (r + 1)) y := by
  have θlt : levelAt r < markerB (r + 1) := by
    simpa only [add_zero] using collapse_weight_add_lt_markerB (q := r + 1)
      (eps_pos (marker_bounds (r + 1)).1)
  obtain ⟨v, hv, first⟩ := hit_norm (x := y) (markerB_lt_limit (r + 1)) θlt
    (by rw [levelAt, norm_collapse_level]; omega)
  have ep := collapse_level_eps 0
  have hp : ω ^ (2 : Ordinal.{0}) < levelAt 0 :=
    eps_opow_lt ep ((natCast_lt_omega0 2).trans (omega0_lt_of_omega0_opow_eq_self ep))
  have hn : norm (ω ^ (2 : Ordinal.{0})) = 5 := by simpa using norm_omega_pow 2
  obtain ⟨w, hw, second⟩ := hit_below_levels r v hp (by omega) (by omega)
  have eval := congrFun (finite_power_eval 2) w
  norm_num only [Nat.cast_ofNat, fgh_two] at eval
  rw [(first.trans second).same_output, eval]
  have hpow : 64 ≤ 2 ^ w :=
    (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod := Nat.mul_le_mul_right w hpow
  omega

/-- Any ordinal above the Ackermann level can finish the computation once its clock
has reached both the target length and the norm of ω^ω. -/
private theorem ackermann_lt_hardy_of_clock {a : Ordinal.{0}} {k z : ℕ}
    (ha : a < limitOrdinal) (hlt : ω ^ (ω : Ordinal.{0}) < a) (hk : k ≤ z) (hz : 4 ≤ z) :
    hardy semSteps (ω ^ (ω : Ordinal.{0})) k < hardy semSteps a z := by
  obtain ⟨w, hw, go⟩ := hit_norm (x := z) ha hlt (by simpa only [norm_omega_omega] using hz)
  rw [go.same_output, omega_omega_eval, omega_omega_eval]
  exact fgh_diag_lt (hk.trans_lt hw) (by omega)

/-- Two marker iterations suffice at any input `x ≥ 2`. The first pays for the initial
residual. In the second, the last epsilon checkpoint pays for the Ackermann diagonal. -/
theorem ackermann_bad_length_lt_hardy_level {n x : ℕ} (hn : 3 ≤ n) (hx : 2 ≤ x)
    (xs : List (T (Fin n))) (h : Bad xs) :
    hardy semSteps (ω ^ (ω : Ordinal.{0})) xs.length <
      hardy semSteps (collapse (weight * ((n - 1 : ℕ) : Ordinal.{0}))) x := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  let q := r + 1
  have hq : 1 ≤ q := Nat.succ_pos r
  obtain ⟨ep, lt, hl, top⟩ := marker_bounds q
  obtain ⟨u, hu, first⟩ := hit_norm (x := x) top hl
    (by rw [norm_markerHigh hq]; omega)
  obtain ⟨y, hy, second⟩ := hit_norm (x := u) (hl.trans top) lt
    (by rw [norm_markerB_mul_omega hq]; omega)
  rw [show r + 3 - 1 = q + 1 by dsimp [q]]
  change hardy semSteps (ω ^ (ω : Ordinal.{0})) xs.length < hardy semSteps (levelAt q) x
  rw [(first.trans second).same_output]
  have under := lt.trans (hl.trans top)
  have form := sem_succ_power (markerB q) (by rw [ep]; exact under) y
  rw [ep] at form
  rw [hardy_limit _ (isSuccLimit_mul_right (eps_pos ep) isSuccLimit_omega0), form]
  have blocks := copies_eval (e := markerB q) (by rw [ep]; exact under) y y
  rw [ep] at blocks
  rw [blocks]
  let H := hardy semSteps (markerB q)
  change hardy semSteps (ω ^ (ω : Ordinal.{0})) xs.length < H^[y] y
  let m₁ := H y
  have hm₁ : 6 * (2 * q + 7) + 16 + 0 + 60 ≤ m₁ := by
    have := marker_initial_budget r y (by omega)
    change 12 * q + 118 ≤ m₁ at this
    omega
  have h₂ : H m₁ ≤ H^[y] y :=
    Function.monotone_iterate_of_id_le (f := H) (le_hardy _ _) (show 2 ≤ y by omega) y
  apply lt_of_lt_of_le _ h₂
  by_cases hshort : xs.length ≤ m₁
  · exact ackermann_lt_hardy_of_clock (markerB_lt_limit q)
      (eps_opow_lt ep (omega0_lt_of_omega0_opow_eq_self ep)) hshort (by omega)
  cases hlen : xs.length with
  | zero =>
    omega
  | succ m =>
    obtain ⟨ys, hys, hys_len⟩ := (treege_succ_iff (q + 1) m).1 ⟨xs, h, hlen⟩
    cases ys with
    | nil =>
      simp only [List.length_nil] at hys_len
      omega
    | cons t₀ tail =>
      have ht₀ : t₀.size ≤ 2 := by
        have h0 := hys.size_le 0 (by simp)
        simpa using h0
      obtain ⟨N₀, e₀, hg₀, he₀, hK₀, hM₀⟩ := first_step_below_marker hq t₀ ht₀
      have hbad_all : BadR (le (.tree (Finset.range (q + 1)) [])) ((t₀ :: tail).map enc) :=
        badR_enc hys.no_emb
      have hnot₀ : ∀ j (hj : j < tail.length),
          ¬ le (.tree (Finset.range (q + 1)) []) (enc t₀) (enc tail[j]) := fun j hj => by
        have := hbad_all 0 (j + 1) (Nat.succ_pos j) (by simpa using hj)
        simpa using this
      have hF₀ : ∀ t : T (Fin (q + 1)), (e₀ (enc t)).size ≤ 16 * t.size := fun t => by
        have h1 := he₀ (enc t)
        have h2 := size_enc t
        omega
      have hsize₀ : ∀ j (hj : j < tail.length), tail[j].size ≤ 0 + j + 3 := fun j hj => by
        have := hys.size_le (j + 1) (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have hmem₀ : ∀ u ∈ tail, mem N₀ (e₀ (enc u)) := fun u hu => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
        exact hg₀.mem _ (mem_enc _) (hnot₀ j hj)
      have hbad₀ : BadR (le N₀) (tail.map (e₀ ∘ enc)) := fun a b hab hb => by
        have hb' : b < tail.length := by simpa using hb
        have ha' : a < tail.length := hab.trans hb'
        simp only [List.getElem_map, Function.comp_apply]
        intro hle
        have h0 := hg₀.refl _ _ (mem_enc _) (hnot₀ a ha') (mem_enc _) (hnot₀ b hb') hle
        have := hbad_all (a + 1) (b + 1) (Nat.add_lt_add_right hab 1) (by simpa using hb')
        simp only [List.getElem_map, List.getElem_cons_succ] at this
        exact this h0
      obtain ⟨Ns, Bs, hN0, hB0, hdesc, hcost, hstep⟩ :=
        residual_chain tail N₀ e₀ (2 * q + 7) 16 0 hK₀ hF₀ hsize₀ hmem₀ hbad₀
      let i₀ : Fin (tail.length + 1) := 0
      let iL : Fin (tail.length + 1) := Fin.last tail.length
      have b₀ : Bs i₀ ≤ m₁ := hB0.symm ▸ hm₁
      have cost₀ := hcost i₀
      obtain ⟨z, hz, enter⟩ := hit_norm (x := m₁) (markerB_lt_limit q)
        (show checkpoint (o (Ns i₀)) * 2 < markerB q from hN0.symm ▸ hM₀)
        (by rw [norm_checkpoint_two (o_lt_top _)]; omega)
      obtain ⟨v, steps, hv⟩ := regular_descent_hits (fun j => o (Ns j)) Bs
        (fun j => o_lt_top (Ns j)) hdesc hcost hstep (x₀ := z) (b₀.trans hz.le)
      have hfinal := checkpoint_eps (o_lt_top (Ns iL))
      have hω : ω ^ (ω : Ordinal.{0}) < checkpoint (o (Ns iL)) :=
        eps_opow_lt hfinal (omega0_lt_of_omega0_opow_eq_self hfinal)
      simp only [List.length_cons] at hys_len
      change hardy semSteps (ω ^ (ω : Ordinal.{0})) (m + 1) < hardy semSteps (markerB q) m₁
      rw [(enter.trans steps).same_output]
      exact ackermann_lt_hardy_of_clock (checkpoint_two_lt_top (o_lt_top (Ns iL)))
        (hω.trans_le (le_mul_left _ (by norm_num : (0 : Ordinal.{0}) < 2))) (by omega) (by omega)

/-- The upper half of the adjacent-input sandwich. -/
theorem bad_length_lt_hardy_pred {n : ℕ} (hn : 3 ≤ n) (xs : List (T (Fin n))) (h : Bad xs) :
    xs.length < hardy semSteps limitOrdinal (n - 1) := by
  rw [hardy_limit _ (eps_limit top_epsilon), sem_top]
  exact (le_hardy _ (ω ^ (ω : Ordinal.{0})) xs.length).trans_lt
    (ackermann_bad_length_lt_hardy_level hn (by omega) xs h)

/-! ## 6. Existence, uniqueness, and basic properties of `TREE(k)` -/

theorem existsUnique_isTREE (k : ℕ) : ∃! m, IsTREE k m := by
  have uniq : ∀ m₁ m₂, IsTREE k m₁ → IsTREE k m₂ → m₁ = m₂ := fun m₁ m₂ h₁ h₂ => by
    obtain ⟨s₁, hs₁, hl₁⟩ := h₁.1
    obtain ⟨s₂, hs₂, hl₂⟩ := h₂.1
    have := h₁.2 s₂ hs₂
    have := h₂.2 s₁ hs₁
    omega
  match k with
  | 0 =>
    refine ⟨0, ⟨⟨[], ⟨by simp, by simp⟩, rfl⟩, fun xs _ => ?_⟩, fun m hm => (uniq 0 m ?_ hm).symm⟩
    · cases xs with
      | nil => simp
      | cons t _ => cases t with | node a _ => exact a.elim0
    · exact ⟨⟨[], ⟨by simp, by simp⟩, rfl⟩, fun xs _ => by
        cases xs with
        | nil => simp
        | cons t _ => cases t with | node a _ => exact a.elim0⟩
  | 1 => exact ⟨1, TREE_one, fun m hm => (uniq 1 m TREE_one hm).symm⟩
  | 2 => exact ⟨3, TREE_two, fun m hm => (uniq 3 m TREE_two hm).symm⟩
  | r + 3 =>
    have hbdd : ∀ xs : List (T (Fin (r + 3))), Bad xs →
        xs.length ≤ hardy semSteps limitOrdinal (r + 2) := fun xs h =>
      (bad_length_lt_hardy_pred (by omega) xs h).le
    have hex : ∃ m, IsTREE (r + 3) m := by
      let S := {m : ℕ | TREEge (r + 3) m}
      have hne : S.Nonempty := ⟨0, [], ⟨by simp, by simp⟩, rfl⟩
      have hup : BddAbove S := ⟨hardy semSteps limitOrdinal (r + 2), by
        rintro m ⟨xs, hxs, rfl⟩; exact hbdd xs hxs⟩
      refine ⟨sSup S, Nat.sSup_mem hne hup, fun xs hxs => ?_⟩
      exact le_csSup hup ⟨xs, hxs, rfl⟩
    obtain ⟨m, hm⟩ := hex
    exact ⟨m, hm, fun m' hm' => (uniq m m' hm hm').symm⟩

/-- The unique Friedman maximum `TREE(k)`. -/
noncomputable def treeNumber (k : ℕ) : ℕ := (existsUnique_isTREE k).exists.choose

theorem treeNumber_spec (k : ℕ) : IsTREE k (treeNumber k) :=
  (existsUnique_isTREE k).exists.choose_spec

@[simp] theorem treeNumber_zero : treeNumber 0 = 0 := by
  obtain ⟨xs, _, hlen⟩ := (treeNumber_spec 0).1
  cases xs with
  | nil => exact hlen.symm
  | cons t _ => cases t with | node a _ => exact a.elim0

@[simp] theorem treeNumber_one : treeNumber 1 = 1 :=
  (existsUnique_isTREE 1).unique (treeNumber_spec 1) TREE_one

@[simp] theorem treeNumber_two : treeNumber 2 = 3 :=
  (existsUnique_isTREE 2).unique (treeNumber_spec 2) TREE_two

theorem treeNumber_succ (k : ℕ) : treeNumber (k + 1) = 1 + maxLength k 1 := by
  obtain ⟨xs, hx, _⟩ := (treege_succ_iff k 0).2 ⟨[], ⟨by simp, by simp⟩, rfl⟩
  have hpos := (treeNumber_spec (k + 1)).2 xs hx
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : treeNumber (k + 1) ≠ 0)
  have hspec := treeNumber_spec (k + 1)
  rw [hm] at hspec
  have hg := (isTREE_succ_iff k m).1 hspec
  rw [hm, show maxLength k 1 = m from hg.csSup_eq]
  omega

theorem treeNumber_strictMono : StrictMono treeNumber := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨xs, hbad, hlen⟩ := (treeNumber_spec n).1
  have tail : BadWL 1 xs :=
    ⟨fun i hi => (hbad.size_le i hi).trans (Nat.le_succ _), hbad.no_emb⟩
  obtain ⟨ys, hy, hlen'⟩ := (treege_succ_iff n (treeNumber n)).2 ⟨xs, tail, hlen⟩
  have hbound := (treeNumber_spec (n + 1)).2 ys hy
  rw [hlen'] at hbound
  exact hbound

theorem treeNumber_le_succ (n : ℕ) : treeNumber n ≤ treeNumber (n + 1) :=
  treeNumber_strictMono.monotone (Nat.le_succ n)

/-- Ackermann separation holds for every upper-level input at least two. -/
theorem ackermann_treeNumber_lt_hardy_level {n x : ℕ} (hn : 3 ≤ n) (hx : 2 ≤ x) :
    hardy semSteps (ω ^ (ω : Ordinal.{0})) (treeNumber n) <
      hardy semSteps (collapse (weight * ((n - 1 : ℕ) : Ordinal.{0}))) x := by
  obtain ⟨xs, hxs, hlen⟩ := (treeNumber_spec n).1
  rw [← hlen]
  exact ackermann_bad_length_lt_hardy_level hn hx xs hxs

/-- At every level `Θ_{n−1}` with `n ≥ 2`, every input from two onward exceeds `TREE(n)`. -/
theorem treeNumber_lt_hardy_level {n x : ℕ} (hn : 2 ≤ n) (hx : 2 ≤ x) :
    treeNumber n < hardy semSteps (collapse (weight * ((n - 1 : ℕ) : Ordinal.{0}))) x := by
  rcases hn.eq_or_lt with rfl | hn'
  · rw [treeNumber_two]
    obtain ⟨w, hw, go⟩ := hit_below_levels 0 x
      (eps_one_lt (collapse_level_eps 0)) hx (norm_one ▸ hx)
    change 3 < hardy semSteps (levelAt 0) x
    rw [go.same_output, ← zero_add (1 : Ordinal.{0}), hardy_succ, hardy_zero]
    omega
  · exact (le_hardy _ (ω ^ (ω : Ordinal.{0})) (treeNumber n)).trans_lt
      (ackermann_treeNumber_lt_hardy_level hn' hx)

theorem treeNumber_lt_hardy_pred {n : ℕ} (hn : 3 ≤ n) :
    treeNumber n < hardy semSteps limitOrdinal (n - 1) := by
  obtain ⟨xs, hxs, hlen⟩ := (treeNumber_spec n).1
  rw [← hlen]
  exact bad_length_lt_hardy_pred hn xs hxs

end
end TreeLean.Semantic
