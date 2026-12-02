import TreeLean.C.Names
import TreeLean.Ordinal.NatSum

/-!
# Direct `ϑ`-only ordinal assignment for quasi-order names

Every name `Y : Nm` is assigned an ordinal `o Y < Λ = ϑ(Ω^ω · ω)` directly via `collapse` (`ϑ`),
with no auxiliary finitary Veblen hierarchy:
* `o (sumL Bs) = ⨁ o(Bᵢ)` (Hessenberg natural sum);
* `o (prodL Bs) = ϑ(Ω + ⨁ o(Bᵢ))` (epsilon-valued product, closed under `#`);
* `o (tree V Ys) = ϑ(Ω + Ω^ω · |V| + ∑_{j} Ω^j · o(Y_j))`.

In particular, `o (tree (Finset.range (k + 1)) []) = ϑ(Ω^ω · (k + 1)) = Θ_{k+1}` on the nose.
-/

open Ordinal

namespace TreeLean.C

open TreeLean FDW Theta

noncomputable section

/-! ## Arithmetic helpers for `big + weight * m + pack l` -/

theorem big_add_weight_mul_succ (q : ℕ) :
    big + weight * ((q + 1 : ℕ) : Ordinal.{0}) = weight * ((q + 1 : ℕ) : Ordinal.{0}) := by
  have hP : IsPrincipal (· + ·) weight := by
    rw [weight, W_eq_opow goodOmega_omegaOne]; exact isPrincipal_add_omega0_opow _
  have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  exact hP.add_eq_right_of_le hbw (le_mul_left _ (by exact_mod_cast Nat.succ_pos q))

theorem big_add_pack_lt_weight {l : List Ordinal.{0}} (h : ∀ x ∈ l, x < big) :
    big + pack l < weight := by
  have hP : IsPrincipal (· + ·) weight := by
    rw [weight, W_eq_opow goodOmega_omegaOne]; exact isPrincipal_add_omega0_opow _
  have hbw : big < weight := by simpa only [pow_one] using pow_lt_W goodOmega_omegaOne 1
  exact hP hbw ((pack_bound h).trans (pow_lt_W goodOmega_omegaOne _))

theorem oT_arg_lt (m : ℕ) {l : List Ordinal.{0}} (h : ∀ x ∈ l, x < big) :
    big + weight * (m : Ordinal.{0}) + pack l < endpoint := by
  cases m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact (big_add_pack_lt_weight h).trans_le (le_mul_left _ omega0_pos)
  | succ q =>
    rw [big_add_weight_mul_succ q]
    exact W_mul_add_lt_omega ((pack_bound h).trans (pow_lt_W goodOmega_omegaOne _))

theorem affordable_big_add_weight_pack (m : ℕ) {l : List Ordinal.{0}} {R : Ordinal.{0}}
    (he : ω ^ R = R) (hR : R ≤ big) (h : ∀ x ∈ l, x < R) :
    affordable (big + weight * (m : Ordinal.{0}) + pack l) R := by
  have hlt := oT_arg_lt m fun x hx => (h x hx).trans_le hR
  refine (affordable_epsilon hlt.le he).2 ?_
  exact dig_lt_of_DD goodOmega_omegaOne he hR
    (.add (.add .omega (DD.W_mul goodOmega_omegaOne m)) (pack_dd h))

theorem dig_le_big_add (j : ℕ) (x : Ordinal.{0}) : dig big j x ≤ dig big j (big + x) := by
  by_cases hx : big ^ 2 ≤ x
  · have h1 : big < big ^ 2 := by
      simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide)
    rw [(pow_principal goodOmega_omegaOne 2).add_eq_right_of_le h1 hx]
  · push Not at hx
    set c1 := x / big
    set c0 := x % big
    have hc0 : c0 < big := mod_lt x (Omega_pos goodOmega_omegaOne).ne'
    have hc1 : c1 < big := (lt_mul_iff_div_lt (Omega_pos goodOmega_omegaOne).ne').1
      (by simpa only [pow_two] using hx)
    have hc1' : 1 + c1 < big :=
      (eps_principal goodOmega_omegaOne.opow_eq) (one_lt_Omega goodOmega_omegaOne) hc1
    have hv : x = big * c1 + c0 := (div_add_mod x big).symm
    have hv' : big + x = big * (1 + c1) + c0 := by
      rw [hv, ← add_assoc, mul_add, mul_one]
    match j with
    | 0 =>
      rw [hv', hv, dig_zero, dig_zero, mul_add_mod_self, mul_add_mod_self]
    | 1 =>
      rw [hv', hv]
      have h1 : dig big 1 (big * c1 + c0) = c1 := by
        simpa only [pow_one] using dig_top goodOmega_omegaOne (k := 1) hc1 (by simpa only [pow_one] using hc0)
      have h2 : dig big 1 (big * (1 + c1) + c0) = 1 + c1 := by
        simpa only [pow_one] using dig_top goodOmega_omegaOne (k := 1) hc1' (by simpa only [pow_one] using hc0)
      rw [h1, h2]; exact le_add_self
    | j + 2 =>
      rw [dig_eq_zero_of_lt goodOmega_omegaOne (hx.trans_le (pow_le_pow' goodOmega_omegaOne (by omega)))]
      exact zero_le

/-! ## The tree ordinal `oT` directly via `ϑ` -/

/-- `oT m [a₀, a₁, …, a_{n-1}] = ϑ(Ω + Ω^ω · m + Ω^{n-1} · a_{n-1} + ⋯ + a₀)`. -/
def oT (m : ℕ) (as : List Ordinal.{0}) : Ordinal.{0} :=
  collapse (big + weight * (m : Ordinal.{0}) + pack as.reverse)

theorem oT_eps (m : ℕ) {as : List Ordinal.{0}} (h : ∀ a ∈ as, a < big) :
    ω ^ oT m as = oT m as :=
  high_candidate_epsilon (le_self_add.trans le_self_add)
    (collapse_isLeast (oT_arg_lt m fun a ha => h a (List.mem_reverse.1 ha)).le).1

theorem oT_lt_top (m : ℕ) {as : List Ordinal.{0}} (h : ∀ a ∈ as, a < limitOrdinal) :
    oT m as < limitOrdinal := by
  have hbig : ∀ a ∈ as.reverse, a < big := fun a ha => (h a (List.mem_reverse.1 ha)).trans top_lt_big
  rw [oT, ← collapse_endpoint]
  refine (collapse_lt_iff (oT_arg_lt m hbig) le_rfl).2 ?_
  rw [collapse_endpoint]
  exact affordable_big_add_weight_pack m top_epsilon top_lt_big.le fun a ha => h a (List.mem_reverse.1 ha)

theorem lt_oT {m : ℕ} {as : List Ordinal.{0}} (hbig : ∀ a ∈ as, a < big)
    {a : Ordinal.{0}} (ha : a ∈ as) : a < oT m as := by
  have hbig' : ∀ x ∈ as.reverse, x < big := fun x hx => hbig x (List.mem_reverse.1 hx)
  obtain ⟨j, _, hd⟩ := mem_digit hbig' (List.mem_reverse.2 ha)
  have hc := (collapse_isLeast (oT_arg_lt m hbig').le).1.2.2.1
  have hdj := (hc.2.2.2 j).1
  cases m with
  | zero =>
    rw [oT]
    simp only [Nat.cast_zero, mul_zero, add_zero] at hdj ⊢
    exact (hd ▸ dig_le_big_add j (pack as.reverse)).trans_lt hdj
  | succ q =>
    rw [oT, big_add_weight_mul_succ q]
    rw [big_add_weight_mul_succ q, dig_W_mul_add, hd] at hdj
    exact hdj

/-- **Cross-level comparison.** -/
theorem oT_lt_cross {m' m : ℕ} (hm : m' < m) {as' as : List Ordinal.{0}}
    (hbig : ∀ a ∈ as, a < big) (h : ∀ a ∈ as', a < oT m as) : oT m' as' < oT m as := by
  have hbigR : ∀ a ∈ as.reverse, a < big := fun a ha => hbig a (List.mem_reverse.1 ha)
  have hR_lt : oT m as < big := (collapse_isLeast (oT_arg_lt m hbigR).le).1.1
  have hbigL : ∀ a ∈ as'.reverse, a < big := fun a ha => (h a (List.mem_reverse.1 ha)).trans hR_lt
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have harg : big + weight * (m' : Ordinal.{0}) + pack as'.reverse <
      big + weight * ((q + 1 : ℕ) : Ordinal.{0}) + pack as.reverse := by
    rw [big_add_weight_mul_succ q]
    cases m' with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact (big_add_pack_lt_weight hbigL).trans_le
        ((le_mul_left _ (by exact_mod_cast Nat.succ_pos q)).trans le_self_add)
    | succ r =>
      rw [big_add_weight_mul_succ r]
      exact (W_mul_add_lt ((pack_bound hbigL).trans (pow_lt_W goodOmega_omegaOne _)) hm).trans_le le_self_add
  refine (collapse_lt_iff harg (oT_arg_lt (q + 1) hbigR).le).2 ?_
  exact affordable_big_add_weight_pack m' (oT_eps (q + 1) hbig) hR_lt.le
    fun a ha => h a (List.mem_reverse.1 ha)

/-- **Decrease in the constant digit (head of `as`).** -/
theorem oT_lt_head (m : ℕ) {a' a : Ordinal.{0}} {B : List Ordinal.{0}}
    (hbig : ∀ x ∈ a :: B, x < big) (h : a' < a) :
    oT m (a' :: B) < oT m (a :: B) := by
  have hbigR : ∀ x ∈ (a :: B).reverse, x < big := fun x hx => hbig x (List.mem_reverse.1 hx)
  have hR_lt : oT m (a :: B) < big := (collapse_isLeast (oT_arg_lt m hbigR).le).1.1
  have hpack : pack (a' :: B).reverse < pack (a :: B).reverse := by
    simp only [List.reverse_cons]
    exact pack_prefix B.reverse [] [] a' a h rfl (by simp)
  have harg : big + weight * (m : Ordinal.{0}) + pack (a' :: B).reverse <
      big + weight * (m : Ordinal.{0}) + pack (a :: B).reverse :=
    (add_lt_add_iff_left _).2 hpack
  refine (collapse_lt_iff harg (oT_arg_lt m hbigR).le).2 ?_
  refine affordable_big_add_weight_pack m (oT_eps m hbig) hR_lt.le fun x hx => ?_
  rw [List.mem_reverse, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact h.trans (lt_oT hbig (by simp))
  · exact lt_oT hbig (List.mem_cons_of_mem _ hx)

/-- **Decrease at a positive-power position**, lower positions arbitrary below `oT m (A ++ a :: B)`. -/
theorem oT_lt_mid (m : ℕ) {A A' B : List Ordinal.{0}} {a' a : Ordinal.{0}}
    (hl : A'.length = A.length) (hbig : ∀ x ∈ A ++ a :: B, x < big) (h : a' < a)
    (hb : ∀ x ∈ A' ++ a' :: B, x < oT m (A ++ a :: B)) :
    oT m (A' ++ a' :: B) < oT m (A ++ a :: B) := by
  have hbigR : ∀ x ∈ (A ++ a :: B).reverse, x < big := fun x hx => hbig x (List.mem_reverse.1 hx)
  have hR_lt : oT m (A ++ a :: B) < big := (collapse_isLeast (oT_arg_lt m hbigR).le).1.1
  have hpack : pack (A' ++ a' :: B).reverse < pack (A ++ a :: B).reverse := by
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact pack_prefix B.reverse A'.reverse A.reverse a' a h (by simp [hl])
      fun x hx => (hb x (List.mem_append_left _ (List.mem_reverse.1 hx))).trans hR_lt
  have harg : big + weight * (m : Ordinal.{0}) + pack (A' ++ a' :: B).reverse <
      big + weight * (m : Ordinal.{0}) + pack (A ++ a :: B).reverse :=
    (add_lt_add_iff_left _).2 hpack
  refine (collapse_lt_iff harg (oT_arg_lt m hbigR).le).2 ?_
  exact affordable_big_add_weight_pack m (oT_eps m hbig) hR_lt.le
    fun x hx => hb x (List.mem_reverse.1 hx)

/-- Closure under `α ↦ ϑ(Ω + α)` whenever `m ≥ 1` or some positive-power digit is nonzero. -/
theorem collapse_big_add_lt_oT {m : ℕ} {as : List Ordinal.{0}}
    (hbig : ∀ x ∈ as, x < big) (hhi : 0 < m ∨ ∃ a ∈ as.drop 1, a ≠ 0)
    {α : Ordinal.{0}} (hα : α < oT m as) :
    collapse (big + α) < oT m as := by
  have hbigR : ∀ x ∈ as.reverse, x < big := fun x hx => hbig x (List.mem_reverse.1 hx)
  have hR_lt : oT m as < big := (collapse_isLeast (oT_arg_lt m hbigR).le).1.1
  have hR_eps := oT_eps m hbig
  have hα_big : α < big := hα.trans hR_lt
  have h2 : big + big ≤ big + weight * (m : Ordinal.{0}) + pack as.reverse := by
    rcases hhi with hm | ⟨a, ha, ha0⟩
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      rw [big_add_weight_mul_succ q]
      have hbw : big + big < weight :=
        ((pow_principal goodOmega_omegaOne 2)
          (by simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide))
          (by simpa only [pow_one] using pow_lt_pow' goodOmega_omegaOne (show 1 < 2 by decide))).trans
          (pow_lt_W goodOmega_omegaOne 2)
      exact (hbw.le.trans (le_mul_left _ (by exact_mod_cast Nat.succ_pos q))).trans le_self_add
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have hpos : 0 < (as.drop 1)[j] := pos_iff_ne_zero.2 ha0
      have hpack_ge : big ≤ pack as.reverse := by
        have hmem_rev : (as.drop 1)[j] ∈ as.reverse :=
          List.mem_reverse.2 (List.mem_of_mem_drop (List.getElem_mem hj))
        -- Write `as.reverse = P ++ a :: Q` with `Q.length ≥ 1` (since `as[0]` sits at the end).
        have hj1 : j + 1 < as.length := by simp at hj; omega
        have hlen_rev : as.reverse.length = as.length := List.length_reverse
        have hidx : as.length - 1 - (j + 1) < as.reverse.length := by omega
        have hsplit : as.reverse = as.reverse.take (as.length - 1 - (j + 1)) ++
            as.reverse[as.length - 1 - (j + 1)] :: as.reverse.drop (as.length - 1 - (j + 1) + 1) := by
          conv_lhs => rw [← List.take_append_drop (as.length - 1 - (j + 1)) as.reverse,
            List.drop_eq_getElem_cons hidx]
        have hval_eq : as.reverse[as.length - 1 - (j + 1)] = (as.drop 1)[j] := by
          rw [List.getElem_reverse, List.getElem_drop]
          congr 1; omega
        have hdrop_len : (as.reverse.drop (as.length - 1 - (j + 1) + 1)).length = j + 1 := by
          simp only [List.length_drop, List.length_reverse]; omega
        have hpack_append : ∀ (P : List Ordinal.{0}) (v : Ordinal.{0}) (Q : List Ordinal.{0}),
            big ^ Q.length * v ≤ pack (P ++ v :: Q) := by
          intro P v Q
          induction P with
          | nil => exact le_self_add
          | cons p P ih => exact ih.trans le_add_self
        have hge := hpack_append (as.reverse.take (as.length - 1 - (j + 1)))
          as.reverse[as.length - 1 - (j + 1)] (as.reverse.drop (as.length - 1 - (j + 1) + 1))
        rw [← hsplit, hval_eq, hdrop_len] at hge
        have hpow : big ≤ big ^ (j + 1) := by
          simpa only [pow_one] using pow_le_pow' goodOmega_omegaOne (Nat.succ_pos j)
        exact (hpow.trans (le_mul_left _ hpos)).trans hge
      have h1 : big + big ≤ big + pack as.reverse := add_le_add_right hpack_ge big
      exact h1.trans (add_le_add_left le_self_add _)
  have harg : big + α < big + weight * (m : Ordinal.{0}) + pack as.reverse :=
    ((add_lt_add_iff_left big).2 hα_big).trans_le h2
  refine (collapse_lt_iff harg (oT_arg_lt m hbigR).le).2 ?_
  have hba : big + α = big + weight * (0 : ℕ) + pack [α] := by simp [pack]
  rw [hba]
  change affordable (big + weight * (0 : ℕ) + pack [α]) (oT m as)
  exact affordable_big_add_weight_pack 0 hR_eps hR_lt.le (by simpa using hα)

/-! ## The ordinal assignment `o : Nm → Ordinal.{0}` -/

mutual
  /-- **The ordinal of a name**, directly in `ϑ`. -/
  def o : Nm → Ordinal.{0}
    | .sumL Bs => naddL (oL Bs)
    | .prodL Bs => collapse (big + naddL (oL Bs))
    | .tree V Ys => oT V.card (oL Ys)
  def oL : List Nm → List Ordinal.{0}
    | [] => []
    | Y :: Ys => o Y :: oL Ys
end

theorem oL_eq : ∀ Ys : List Nm, oL Ys = Ys.map o
  | [] => rfl
  | Y :: Ys => by rw [oL, oL_eq Ys]; rfl

theorem o_lt_top : ∀ Y : Nm, o Y < limitOrdinal
  | .sumL Bs => by
    rw [o, oL_eq]
    refine naddL_lt_fix top_epsilon fun a ha => ?_
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 ha
    have : sizeOf B < sizeOf (Nm.sumL Bs) := by
      have := List.sizeOf_lt_of_mem hB; simp only [Nm.sumL.sizeOf_spec]; omega
    exact o_lt_top B
  | .prodL Bs => by
    rw [o, oL_eq]
    have hsum : naddL (Bs.map o) < limitOrdinal :=
      naddL_lt_fix top_epsilon fun a ha => by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.1 ha
        have : sizeOf B < sizeOf (Nm.prodL Bs) := by
          have := List.sizeOf_lt_of_mem hB; simp only [Nm.prodL.sizeOf_spec]; omega
        exact o_lt_top B
    have hba : big + naddL (Bs.map o) = big + weight * (0 : ℕ) + pack [naddL (Bs.map o)] := by
      simp [pack]
    rw [hba, ← collapse_endpoint]
    refine (collapse_lt_iff (oT_arg_lt 0 (by simpa using hsum.trans top_lt_big)) le_rfl).2 ?_
    rw [collapse_endpoint]
    exact affordable_big_add_weight_pack 0 top_epsilon top_lt_big.le (by simpa using hsum)
  | .tree V Ys => by
    rw [o, oL_eq]
    refine oT_lt_top V.card fun a ha => ?_
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 ha
    have : sizeOf Y < sizeOf (Nm.tree V Ys) := by
      have := List.sizeOf_lt_of_mem hY; simp only [Nm.tree.sizeOf_spec]; omega
    exact o_lt_top Y
termination_by Y => sizeOf Y

theorem o_lt_big (Y : Nm) : o Y < big := (o_lt_top Y).trans top_lt_big

theorem o_prodL_eps (Bs : List Nm) : ω ^ o (.prodL Bs) = o (.prodL Bs) := by
  have hsum : naddL (oL Bs) < big := by
    rw [oL_eq]
    exact naddL_lt_fix goodOmega_omegaOne.opow_eq fun a ha => by
      obtain ⟨B, _, rfl⟩ := List.mem_map.1 ha; exact o_lt_big B
  have hle : big + naddL (oL Bs) ≤ endpoint := by
    have hba : big + naddL (oL Bs) = big + weight * (0 : ℕ) + pack [naddL (oL Bs)] := by
      simp [pack]
    exact hba ▸ (oT_arg_lt 0 (by simpa using hsum)).le
  exact high_candidate_epsilon le_self_add (collapse_isLeast hle).1

/-- Strict monotonicity of `α ↦ ϑ(Ω + α)` on `[0, Ω)`. -/
theorem collapse_big_add_lt {α β : Ordinal.{0}} (hαβ : α < β) (hβ : β < big) :
    collapse (big + α) < collapse (big + β) := by
  have hle : big + β ≤ endpoint := by
    have hba : big + β = big + weight * (0 : ℕ) + pack [β] := by simp [pack]
    exact hba ▸ (oT_arg_lt 0 (by simpa using hβ)).le
  have hc := (collapse_isLeast hle).1
  have he := high_candidate_epsilon le_self_add hc
  have hβ_lt : β < collapse (big + β) := by
    have h0 := (hc.2.2.1.2.2.2 0).1
    have hdig : dig big 0 (big + β) = β := by
      have h1 : big + β = big * 1 + β := by rw [mul_one]
      rw [h1, dig_zero, mul_add_mod_self, mod_eq_of_lt hβ]
    rwa [hdig] at h0
  refine (collapse_lt_iff ((add_lt_add_iff_left big).2 hαβ) hle).2 ?_
  have hba : big + α = big + weight * (0 : ℕ) + pack [α] := by simp [pack]
  rw [hba]
  exact affordable_big_add_weight_pack 0 he hc.1.le (by simpa using hαβ.trans hβ_lt)

/-- At `k + 1 ≥ 1` labels, `o (tree (Finset.range (k + 1)) []) = Θ_{k+1}` on the nose! -/
theorem o_tree_range_succ (k : ℕ) :
    o (.tree (Finset.range (k + 1)) []) = collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) := by
  rw [o, oT]
  simp only [Finset.card_range, oL, List.reverse_nil, pack, add_zero]
  rw [big_add_weight_mul_succ k]

end

end TreeLean.C
