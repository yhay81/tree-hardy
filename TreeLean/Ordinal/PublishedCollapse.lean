import TreeLean.Ordinal.BaseOmega

/-! # The collapsing function `ϑ` on `[0, Ω^ω · ω]`

For `ξ ≤ Ω^ω · ω`, the hereditary exponents of a base-`Ω` monomial are natural numbers or `ω`.
`affordable ξ b` tests `ξ* < b` in positional notation. `collapse ξ` is the least candidate
`b < Ω` of the form `ω^e` with `ξ* < b` and closed under `collapse` on affordable arguments
below `ξ`. Nonemptiness of the candidate set on `[0, Ω^ω · ω]` is proved directly by a
countable `ω`-step closure using the regularity of `Ω = ω₁`.
-/

namespace TreeLean.FDW
open Ordinal Order Theta
noncomputable section

abbrev big : Ordinal.{0} := omegaOne
abbrev weight : Ordinal.{0} := big ^ ω
abbrev endpoint : Ordinal.{0} := weight * ω

/-- The test `ξ* < b` on `[0, Ω^ω · ω]`, in base-`Ω` positional notation. -/
def affordable (a b : Ordinal.{0}) : Prop :=
  0 < b ∧ a / weight < b ∧ (a / weight ≠ 0 → ω < b) ∧
    ∀ j : ℕ, dig big j a < b ∧ (dig big j a ≠ 0 → (j : Ordinal.{0}) < b)

def candidates (f : Ordinal.{0} → Ordinal.{0}) (a : Ordinal.{0}) : Set Ordinal.{0} :=
  {b | b < big ∧ (∃ e : Ordinal.{0}, b = ω ^ e) ∧ affordable a b ∧
    ∀ z < a, affordable z b → f z < b}

/-- The collapsing function `ϑ` on `[0, Ω^ω · ω]`. -/
def collapse (a : Ordinal.{0}) : Ordinal.{0} :=
  sInf (candidates (fun z => if _h : z < a then collapse z else 0) a)
termination_by a

/-- The endpoint ordinal `Λ = ϑ(Ω^ω · ω)`. -/
abbrev limitOrdinal : Ordinal.{0} := collapse endpoint

theorem collapse_endpoint : collapse endpoint = limitOrdinal := rfl

theorem collapse_eq (a : Ordinal.{0}) : collapse a = sInf (candidates collapse a) := by
  rw [collapse]
  congr 1
  ext b
  simp only [candidates, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨hb, he, ha, h⟩ <;> refine ⟨hb, he, ha, fun z hz hd => ?_⟩
  · simpa [hz] using h z hz hd
  · simpa [hz] using h z hz hd

/-! ## Base-`Ω` polynomial packing -/

def pack : List Ordinal.{0} → Ordinal.{0}
  | [] => 0
  | a :: l => big ^ l.length * a + pack l

theorem pack_bound {l : List Ordinal.{0}} (h : ∀ v ∈ l, v < big) : pack l < big ^ l.length := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    exact lt_pow_succ_of (h a (by simp)) (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem pack_dd {b : Ordinal.{0}} {l : List Ordinal.{0}} (h : ∀ v ∈ l, v < b) :
    DD big b (pack l) := by
  induction l with
  | nil => exact .zero
  | cons a l ih =>
    exact .add (DD.pow_mul goodOmega_omegaOne _ (h a (by simp)))
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem mem_digit {l : List Ordinal.{0}} (h : ∀ v ∈ l, v < big) {v} (hv : v ∈ l) :
    ∃ j, j < l.length ∧ dig big j (pack l) = v := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    have ha := h a (by simp)
    have hh : ∀ v ∈ l, v < big := fun v hv => h v (List.mem_cons_of_mem _ hv)
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨l.length, Nat.lt_succ_self _, dig_top goodOmega_omegaOne ha (pack_bound hh)⟩
    · obtain ⟨j, hj, he⟩ := ih hh hv
      exact ⟨j, Nat.lt_succ_of_lt hj, (dig_mul_add hj _ _).trans he⟩

theorem pack_digs (n : ℕ) {x : Ordinal.{0}} (hx : x < big ^ (n + 1)) :
    pack (digs big n x ++ [dig big 0 x]) = x := by
  induction n generalizing x with
  | zero => simp [digs, pack, dig_zero, mod_eq_of_lt (by simpa using hx)]
  | succ n ih =>
    have hmod := mod_lt x (pow_ne_zero' goodOmega_omegaOne (n + 1))
    have hd := digs_congr (Ω := big) (n := n) (x := x % big ^ (n + 1)) (y := x)
      (fun j _ hj => dig_mod (by omega) x)
    have hr := ih hmod
    rw [hd, dig_mod (show 0 < n + 1 by omega)] at hr
    simp only [digs, List.cons_append, pack, List.length_append, digs_length, List.length_singleton,
      dig_of_lt_succ hx, hr, div_add_mod]

theorem pack_prefix (P V W : List Ordinal.{0}) (v w : Ordinal.{0})
    (hw : v < w) (hl : V.length = W.length) (hb : ∀ a ∈ V, a < big) :
    pack (P ++ v :: V) < pack (P ++ w :: W) := by
  induction P with
  | nil =>
    simp only [List.nil_append, pack, ← hl]
    apply lt_of_lt_of_le _ (le_self_add : big ^ V.length * w ≤ _)
    calc big ^ V.length * v + pack V < big ^ V.length * v + big ^ V.length :=
          (add_lt_add_iff_left _).2 (pack_bound hb)
      _ = big ^ V.length * (v + 1) := by rw [mul_add, mul_one]
      _ ≤ big ^ V.length * w := mul_le_mul_right (Order.succ_le_of_lt hw) _
  | cons a P ih =>
    simp only [List.cons_append, pack, List.length_append, List.length_cons, hl]
    exact (add_lt_add_iff_left _).2 ih

/-! ## Affordability and countable arguments -/

theorem big_le_weight : big ≤ weight := by
  simpa only [weight, pow_one] using (pow_lt_W goodOmega_omegaOne 1).le

theorem affordable_mono {a b c : Ordinal.{0}} (h : affordable a b) (hbc : b ≤ c) :
    affordable a c :=
  ⟨h.1.trans_le hbc, h.2.1.trans_le hbc, fun hn => (h.2.2.1 hn).trans_le hbc,
    fun j => ⟨(h.2.2.2 j).1.trans_le hbc, fun hn => ((h.2.2.2 j).2 hn).trans_le hbc⟩⟩

theorem affordable_small {a b : Ordinal.{0}} (ha : a < big) : affordable a b ↔ a < b := by
  have hd : a / weight = 0 := div_eq_zero_of_lt (ha.trans_le big_le_weight)
  have h0 : dig big 0 a = a := by rw [dig_zero, mod_eq_of_lt ha]
  constructor
  · intro h; simpa only [h0] using (h.2.2.2 0).1
  · intro h
    have hb := (show 0 ≤ a from bot_le).trans_lt h
    refine ⟨hb, hd ▸ hb, by simp [hd], fun j => ?_⟩
    cases j with
    | zero => rw [h0]; exact ⟨h, fun _ => hb⟩
    | succ j =>
      have hj : big ≤ big ^ (j + 1) := by
        simpa using pow_le_pow' goodOmega_omegaOne (show 1 ≤ j + 1 by omega)
      rw [dig_eq_zero_of_lt goodOmega_omegaOne (ha.trans_le hj)]; exact ⟨hb, fun h => (h rfl).elim⟩

theorem affordable_epsilon {a b : Ordinal.{0}} (ha : a ≤ endpoint) (he : ω ^ b = b) :
    affordable a b ↔ ∀ j : ℕ, dig big j a < b := by
  refine ⟨fun h j => (h.2.2.2 j).1, fun h => ?_⟩
  have hw := omega0_lt_of_omega0_opow_eq_self he
  refine ⟨eps_pos he, (div_le_of_le_mul ha).trans_lt hw, fun _ => hw, fun j => ⟨h j, ?_⟩⟩
  exact fun _ => (natCast_lt_omega0 j).trans hw

theorem affordable_endpoint {b : Ordinal.{0}} (h : ω < b) : affordable endpoint b := by
  refine ⟨omega0_pos.trans h, (div_le_of_le_mul (le_rfl : endpoint ≤ weight * ω)).trans_lt h,
    fun _ => h, fun j => ?_⟩
  have hz : dig big j endpoint = 0 := by
    unfold dig endpoint weight
    rw [← pow_mul_W (Ω := big) (j + 1), mul_assoc, Ordinal.mul_mod]
    simp
  exact ⟨hz.trans_lt (omega0_pos.trans h), fun hn => (hn hz).elim⟩

private theorem small_upper_aux (a : Ordinal.{0}) (ha : a < big) :
    (candidates collapse a).Nonempty ∧ collapse a ≤ ω ^ (a + 1) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have hs := add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) ha
    have h : ω ^ (a + 1) ∈ candidates collapse a := by
      refine ⟨pres_opow _ hs, ⟨_, rfl⟩, (affordable_small ha).2 ?_, fun z hz _ => ?_⟩
      · exact (lt_add_one a).trans_le (right_le_opow _ one_lt_omega0)
      · exact (ih z hz (hz.trans ha)).2.trans_lt
          ((isNormal_opow one_lt_omega0).strictMono
            (by simpa only [← succ_eq_add_one] using (succ_lt_succ hz)))
    exact ⟨⟨_, h⟩, (collapse_eq a) ▸ csInf_le' h⟩

theorem small_spec {a : Ordinal.{0}} (ha : a < big) :
    IsLeast (candidates collapse a) (collapse a) := by
  have h := (small_upper_aux a ha).1
  exact ⟨(collapse_eq a) ▸ csInf_mem h, fun _ hb => (collapse_eq a) ▸ csInf_le' hb⟩

theorem small_bounds {a : Ordinal.{0}} (ha : a < big) :
    ω ^ a ≤ collapse a ∧ collapse a ≤ ω ^ (a + 1) := by
  refine ⟨?_, (small_upper_aux a ha).2⟩
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨_, ⟨e, he⟩, hcost, hclose⟩ := (small_spec ha).1
    by_contra! h
    have hea : e < a := (opow_lt_opow_iff_right one_lt_omega0).1 (he ▸ h)
    have hlt := hclose e hea ((affordable_small (hea.trans ha)).2
      (hea.trans ((affordable_small ha).1 hcost)))
    exact hlt.not_ge (he ▸ ih e hea (hea.trans ha))

theorem high_candidate_epsilon {a b : Ordinal.{0}} (ha : big ≤ a)
    (h : b ∈ candidates collapse a) : ω ^ b = b := by
  obtain ⟨hb, ⟨e, he⟩, _, hc⟩ := h
  have heb : e ≤ b := he ▸ right_le_opow _ one_lt_omega0
  rcases heb.lt_or_eq with hlt | rfl
  · have heΩ := hlt.trans hb
    have h1 := hc e (heΩ.trans_le ha) ((affordable_small heΩ).2 hlt)
    exact (h1.not_ge (he ▸ (small_bounds heΩ).1)).elim
  · exact he.symm

theorem collapse_zero : collapse 0 = 1 := by
  have hΩ := Omega_pos goodOmega_omegaOne
  apply le_antisymm
  · apply (small_spec hΩ).2
    exact ⟨one_lt_Omega goodOmega_omegaOne, ⟨0, by simp⟩, (affordable_small hΩ).2 zero_lt_one,
      by simp⟩
  · simpa using (small_bounds hΩ).1

theorem collapse_nat (n : ℕ) : collapse n = ω ^ (n : Ordinal.{0}) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := (natCast_lt_omega0 n).trans omega0_lt_omegaOne
    refine le_antisymm ((small_spec hn).2 ?_) (small_bounds hn).1
    refine ⟨pres_opow _ hn, ⟨_, rfl⟩, (affordable_small hn).2 ?_, fun z hz _ => ?_⟩
    · cases n with
      | zero => simp
      | succ k =>
        exact (natCast_lt_omega0 _).trans_le (by
          simpa using (isNormal_opow one_lt_omega0).monotone
            (show (1 : Ordinal.{0}) ≤ ((k + 1 : ℕ) : Ordinal.{0}) by exact_mod_cast Nat.succ_pos k))
    · obtain ⟨m, rfl⟩ := lt_omega0.1 (hz.trans (natCast_lt_omega0 _))
      rw [ih m (by exact_mod_cast hz)]
      exact (isNormal_opow one_lt_omega0).strictMono hz

/-! ## Direct existence of countable candidates on `[0, Ω^ω · ω]` -/

private theorem iSup_countable_lt_big {ι : Type} [Countable ι] {f : ι → Ordinal.{0}}
    (hf : ∀ i, f i < big) : ⨆ i, f i < big := by
  apply Ordinal.iSup_lt_of_lt_cof _ hf
  rw [big, Cardinal.isRegular_aleph_one.cof_ord]
  exact (Cardinal.mk_le_aleph0).trans_lt Cardinal.aleph0_lt_aleph_one

private theorem countable_toType {γ : Ordinal.{0}} (hγ : γ < big) :
    Countable γ.ToType := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
  have hlt : γ.card < Order.succ Cardinal.aleph0 := by
    rw [Cardinal.succ_aleph0]
    exact Cardinal.lt_ord.1 hγ
  exact Order.lt_succ_iff.1 hlt

private theorem affordable_of_lt_endpoint {z b : Ordinal.{0}} (hz : z < endpoint)
    (hω : ω < b) (hd : ∀ j : ℕ, dig big j z < b) : affordable z b := by
  refine ⟨omega0_pos.trans hω, (div_le_of_le_mul hz.le).trans_lt hω, fun _ => hω,
    fun j => ⟨hd j, fun _ => (natCast_lt_omega0 j).trans hω⟩⟩

private theorem candidates_nonempty (a : Ordinal.{0}) (ha : a ≤ endpoint) :
    (candidates collapse a).Nonempty := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have ih_lt : ∀ z < a, collapse z < big := fun z hz => by
      have hne := ih z hz (hz.le.trans ha)
      exact ((collapse_eq z) ▸ csInf_mem hne).1
    -- Starting bound `b0 < big` with `ω < b0` and `affordable a b0`.
    let b0 : Ordinal.{0} := max (ω + 1) (⨆ j : ℕ, dig big j a + 1)
    have hb0_lt : b0 < big := max_lt
      (add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) omega0_lt_omegaOne)
      (iSup_countable_lt_big fun j =>
        add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) (dig_lt goodOmega_omegaOne j a))
    have hω_lt_b0 : ω < b0 := (lt_add_one ω).trans_le (le_max_left _ _)
    -- One closure step: given `γ < big`, build `step γ < big` above `γ + 1`, `ω ^ γ`,
    -- and every `collapse z` for `z < a` affordable at `γ`.
    have step_ex : ∀ γ < big, ∃ δ < big, γ < δ ∧ ω ^ γ ≤ δ ∧
        ∀ z < a, affordable z γ → collapse z < δ := by
      intro γ hγ
      have : Countable γ.ToType := countable_toType hγ
      let toOrd : γ.ToType → Ordinal.{0} := fun x => (Ordinal.ToType.mk.symm x).1
      let eval : ℕ × List γ.ToType → Ordinal.{0} := fun p =>
        let z := weight * p.1 + pack (p.2.map toOrd)
        if z < a then collapse z + 1 else 0
      have heval : ∀ p, eval p < big := fun p => by
        dsimp only [eval]
        split_ifs with hz
        · exact add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) (ih_lt _ hz)
        · exact Omega_pos goodOmega_omegaOne
      let δ := max (max (γ + 1) (ω ^ γ)) (⨆ p, eval p)
      have hδ_lt : δ < big := max_lt
        (max_lt (add_one_lt_of_limit (Omega_limit goodOmega_omegaOne) hγ) (pres_opow γ hγ))
        (iSup_countable_lt_big heval)
      refine ⟨δ, hδ_lt,
        (lt_add_one γ).trans_le ((le_max_left _ _).trans (le_max_left _ _)),
        (le_max_right _ _).trans (le_max_left _ _), fun z hza haff => ?_⟩
      obtain ⟨q, r, hr, rfl⟩ := exists_decomp goodOmega_omegaOne (hza.trans_le ha)
      obtain ⟨d, hd⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne hr
      have hdig : ∀ v ∈ digs big d r ++ [dig big 0 r], v < γ := by
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · obtain ⟨m, _, _, rfl⟩ := mem_digs hv
          simpa only [dig_W_mul_add] using (haff.2.2.2 m).1
        · obtain rfl := List.mem_singleton.1 hv
          simpa only [dig_W_mul_add] using (haff.2.2.2 0).1
      let ds : List γ.ToType :=
        (digs big d r ++ [dig big 0 r]).attach.map fun ⟨v, hv⟩ =>
          Ordinal.ToType.mk ⟨v, hdig v hv⟩
      have hmap : ds.map toOrd = digs big d r ++ [dig big 0 r] := by
        simp [ds, toOrd, List.map_map, Function.comp_def]
      have hz_eq : weight * q + pack (ds.map toOrd) = weight * q + r := by
        rw [hmap, pack_digs d hd]
      have hle : eval (q, ds) ≤ δ := (Ordinal.le_iSup eval (q, ds)).trans (le_max_right _ _)
      have hev : eval (q, ds) = collapse (weight * q + r) + 1 := by
        dsimp only [eval]; rw [hz_eq, ite_eq_left hza]
      exact (lt_add_one _).trans_le (hev ▸ hle)
    -- Iterate `step_ex` `ω` times starting from `b0`.
    choose next hnext_lt hnext_gt hnext_opow hnext_col using step_ex
    let seq : ℕ → {x : Ordinal.{0} // x < big} :=
      Nat.rec ⟨b0, hb0_lt⟩ fun _ x => ⟨next x.1 x.2, hnext_lt x.1 x.2⟩
    have hseq_mono : StrictMono fun k => (seq k).1 :=
      strictMono_nat_of_lt_succ fun k => hnext_gt (seq k).1 (seq k).2
    let b : Ordinal.{0} := ⨆ k : ℕ, (seq k).1
    have hb_lt : b < big := iSup_countable_lt_big fun k => (seq k).2
    have hle_b (k : ℕ) : (seq k).1 ≤ b := Ordinal.le_iSup (fun k => (seq k).1) k
    have hlt_b (k : ℕ) : (seq k).1 < b := (hseq_mono (Nat.lt_succ_self k)).trans_le (hle_b (k + 1))
    have hb_eps : ω ^ b = b := by
      apply eps_of_closed
      · exact (omega0_pos.trans hω_lt_b0).trans_le (hle_b 0)
      · intro x hx
        obtain ⟨k, hk⟩ := (Ordinal.lt_iSup_iff).1 hx
        exact (Order.succ_le_of_lt (hk.trans (hseq_mono (Nat.lt_succ_self k)))).trans_lt
          (by simpa [Order.succ_eq_add_one] using hlt_b (k + 1))
      · intro x hx
        obtain ⟨k, hk⟩ := (Ordinal.lt_iSup_iff).1 hx
        exact ((opow_lt_opow_iff_right one_lt_omega0).2 hk).trans_le
          (hnext_opow (seq k).1 (seq k).2) |>.trans (hlt_b (k + 1))
    have hb_aff : affordable a b := by
      refine (affordable_epsilon ha hb_eps).2 fun j => ?_
      have hj : dig big j a + 1 ≤ b0 :=
        (Ordinal.le_iSup (fun j : ℕ => dig big j a + 1) j).trans (le_max_right _ _)
      exact ((lt_add_one _).trans_le hj).trans_le (hle_b 0)
    refine ⟨b, hb_lt, ⟨b, hb_eps.symm⟩, hb_aff, fun z hza hz_aff => ?_⟩
    obtain ⟨q, r, hr, rfl⟩ := exists_decomp goodOmega_omegaOne (hza.trans_le ha)
    obtain ⟨d, hd⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne hr
    -- Finitely many digits `< b` all fall below some `seq k`.
    have hfin : ∀ m : ℕ, ∃ k : ℕ, ∀ j < m, dig big j r < (seq k).1 := by
      intro m
      induction m with
      | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ m ihm =>
        obtain ⟨k1, hk1⟩ := ihm
        have hdm : dig big m r < b := by simpa only [dig_W_mul_add] using (hz_aff.2.2.2 m).1
        obtain ⟨k2, hk2⟩ := Ordinal.lt_iSup_iff.1 hdm
        refine ⟨max k1 k2, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact (hk1 j hj).trans_le (hseq_mono.monotone (le_max_left _ _))
        · exact hk2.trans_le (hseq_mono.monotone (le_max_right _ _))
    obtain ⟨k, hk⟩ := hfin (d + 1)
    have haff_k : affordable (weight * q + r) (seq k).1 := by
      apply affordable_of_lt_endpoint (hza.trans_le ha)
        (hω_lt_b0.trans_le (hseq_mono.monotone (Nat.zero_le k)))
      intro j
      rw [dig_W_mul_add]
      by_cases hj : j < d + 1
      · exact hk j hj
      · rw [dig_eq_zero_of_lt goodOmega_omegaOne (hd.trans_le (pow_le_pow' goodOmega_omegaOne (by omega)))]
        exact omega0_pos.trans (hω_lt_b0.trans_le (hseq_mono.monotone (Nat.zero_le k)))
    exact (hnext_col (seq k).1 (seq k).2 _ hza haff_k).trans_le (hle_b (k + 1))

theorem collapse_isLeast {a : Ordinal.{0}} (ha : a ≤ endpoint) :
    IsLeast (candidates collapse a) (collapse a) := by
  have hne := candidates_nonempty a ha
  exact ⟨(collapse_eq a) ▸ csInf_mem hne, fun _ hb => (collapse_eq a) ▸ csInf_le' hb⟩

/-- Lemma 2.5(2) on `[0, Ω^ω · ω]`. -/
theorem collapse_lt_iff {a b : Ordinal.{0}} (hab : a < b) (hb : b ≤ endpoint) :
    collapse a < collapse b ↔ affordable a (collapse b) :=
  ⟨fun h => affordable_mono (collapse_isLeast (hab.le.trans hb)).1.2.2.1 h.le,
    (collapse_isLeast hb).1.2.2.2 a hab⟩

theorem collapse_injective_on : Set.InjOn collapse (Set.Iic endpoint) := by
  intro a ha b hb he
  rcases lt_trichotomy a b with h | h | h
  · exact ((collapse_lt_iff h hb).2 (he ▸ (collapse_isLeast ha).1.2.2.1)).ne.elim he
  · exact h
  · exact ((collapse_lt_iff h ha).2 (he ▸ (collapse_isLeast hb).1.2.2.1)).ne.elim he.symm

/-! ## Level ordinals `Θ_k = ϑ(Ω^ω · k)` and the endpoint `Λ = ϑ(Ω^ω · ω)` -/

theorem big_le_weight_mul_succ (q : ℕ) : big ≤ weight * ((q + 1 : ℕ) : Ordinal.{0}) :=
  big_le_weight.trans (le_mul_left _ (by exact_mod_cast Nat.succ_pos q))

theorem collapse_level_eps (q : ℕ) :
    ω ^ collapse (weight * ((q + 1 : ℕ) : Ordinal.{0})) =
      collapse (weight * ((q + 1 : ℕ) : Ordinal.{0})) :=
  high_candidate_epsilon (big_le_weight_mul_succ q)
    (collapse_isLeast (mul_le_mul_right (natCast_lt_omega0 _).le _)).1

theorem collapse_level_strictMono : StrictMono (fun q : ℕ => collapse (weight * (q : Ordinal.{0}))) := by
  apply strictMono_nat_of_lt_succ
  intro q
  have hlt : weight * (q : Ordinal.{0}) < weight * ((q + 1 : ℕ) : Ordinal.{0}) := by
    rw [Nat.cast_succ, mul_add, mul_one]
    exact lt_add_of_pos_right _ (opow_pos _ (Omega_pos goodOmega_omegaOne))
  have hle : weight * ((q + 1 : ℕ) : Ordinal.{0}) ≤ endpoint :=
    mul_le_mul_right (natCast_lt_omega0 _).le _
  have he := collapse_level_eps q
  refine (collapse_lt_iff hlt hle).2 ((affordable_epsilon (hlt.le.trans hle) he).2 fun j => ?_)
  have hz : dig big j (weight * (q : Ordinal.{0})) = 0 := by
    simpa only [add_zero, dig_zero_arg] using dig_W_mul_add (Ω := big) j q 0
  rw [hz]; exact eps_pos he

theorem collapse_level_mono : Monotone (fun q : ℕ => collapse (weight * (q : Ordinal.{0}))) :=
  collapse_level_strictMono.monotone

theorem top_epsilon : ω ^ limitOrdinal = limitOrdinal :=
  high_candidate_epsilon (big_le_weight.trans (le_mul_left _ omega0_pos))
    (collapse_isLeast le_rfl).1

theorem top_lt_big : limitOrdinal < big := (collapse_isLeast le_rfl).1.1

theorem collapse_level_lt_top (k : ℕ) : collapse (weight * (k : Ordinal.{0})) < limitOrdinal := by
  have hlt : weight * (k : Ordinal.{0}) < endpoint :=
    (mul_lt_mul_iff_right₀ (opow_pos _ (Omega_pos goodOmega_omegaOne))).2 (natCast_lt_omega0 k)
  refine (collapse_lt_iff hlt le_rfl).2 ((affordable_epsilon hlt.le top_epsilon).2 fun j => ?_)
  have hz : dig big j (weight * (k : Ordinal.{0})) = 0 := by
    simpa only [add_zero, dig_zero_arg] using dig_W_mul_add (Ω := big) j k 0
  rw [hz]; exact eps_pos top_epsilon

theorem collapse_endpoint_eq_sup : limitOrdinal = ⨆ k : ℕ, collapse (weight * (k : Ordinal.{0})) := by
  let L : Ordinal.{0} := ⨆ k : ℕ, collapse (weight * (k : Ordinal.{0}))
  have hle (k : ℕ) : collapse (weight * (k : Ordinal.{0})) ≤ L :=
    Ordinal.le_iSup (fun k : ℕ => collapse (weight * (k : Ordinal.{0}))) k
  have hlt (k : ℕ) : collapse (weight * (k : Ordinal.{0})) < L :=
    (collapse_level_strictMono (Nat.lt_succ_self k)).trans_le (hle (k + 1))
  refine le_antisymm ?_ (Ordinal.iSup_le fun k => (collapse_level_lt_top k).le)
  apply (collapse_isLeast le_rfl).2
  have hL_lt : L < big := iSup_countable_lt_big fun k => (collapse_level_lt_top k).trans top_lt_big
  have hL_eps : ω ^ L = L := by
    apply eps_of_closed
    · exact (eps_pos (collapse_level_eps 0)).trans_le (hle 1)
    · intro x hx
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hx
      have hk1 : x < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) :=
        hk.trans (collapse_level_strictMono (Nat.lt_succ_self k))
      exact (add_one_lt_of_limit (eps_limit (collapse_level_eps k)) hk1).trans (hlt (k + 1))
    · intro x hx
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hx
      have hk1 : x < collapse (weight * ((k + 1 : ℕ) : Ordinal.{0})) :=
        hk.trans (collapse_level_strictMono (Nat.lt_succ_self k))
      exact (eps_opow_lt (collapse_level_eps k) hk1).trans (hlt (k + 1))
  refine ⟨hL_lt, ⟨L, hL_eps.symm⟩, affordable_endpoint (omega0_lt_of_omega0_opow_eq_self hL_eps),
    fun z hz haff => ?_⟩
  obtain ⟨q, r, hr, rfl⟩ := exists_decomp goodOmega_omegaOne hz
  obtain ⟨d, hd⟩ := exists_lt_pow_of_lt_W goodOmega_omegaOne hr
  have hfin : ∀ m : ℕ, ∃ k : ℕ, ∀ j < m, dig big j r < collapse (weight * (k : Ordinal.{0})) := by
    intro m
    induction m with
    | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ihm =>
      obtain ⟨k1, hk1⟩ := ihm
      have hdm : dig big m r < L := by simpa only [dig_W_mul_add] using (haff.2.2.2 m).1
      obtain ⟨k2, hk2⟩ := Ordinal.lt_iSup_iff.1 hdm
      refine ⟨max k1 k2, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact (hk1 j hj).trans_le (collapse_level_mono (le_max_left _ _))
      · exact hk2.trans_le (collapse_level_mono (le_max_right _ _))
  obtain ⟨k0, hk0⟩ := hfin (d + 1)
  let k := max (q + 1) k0
  have hkz : weight * q + r < weight * ((k + 1 : ℕ) : Ordinal.{0}) :=
    W_mul_add_lt hr (by omega)
  have hkle : weight * ((k + 1 : ℕ) : Ordinal.{0}) ≤ endpoint :=
    mul_le_mul_right (natCast_lt_omega0 _).le _
  have haff_k : affordable (weight * q + r) (collapse (weight * ((k + 1 : ℕ) : Ordinal.{0}))) := by
    apply (affordable_epsilon (hkz.le.trans hkle) (collapse_level_eps k)).2
    intro j
    rw [dig_W_mul_add]
    by_cases hj : j < d + 1
    · exact (hk0 j hj).trans_le (collapse_level_mono (by omega))
    · rw [dig_eq_zero_of_lt goodOmega_omegaOne (hd.trans_le (pow_le_pow' goodOmega_omegaOne (by omega)))]
      exact eps_pos (collapse_level_eps k)
  exact ((collapse_lt_iff hkz hkle).2 haff_k).trans_le (hle (k + 1))

end
end TreeLean.FDW
