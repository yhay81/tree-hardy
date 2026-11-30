import TreeLean.Proof.TextbookUpper
import TreeLean.Proof.TREEkFGH
import TreeLean.Proof.VTSize

/-!
# The textbook hierarchy below controlled descents

`hardy7` bounds the hierarchy along an admissible assignment of fundamental sequences by a
controlled descent. Its proof uses three properties of the assignment: the sequences go below
the term, their norms grow at most exponentially, and they consist of normal forms. The textbook
sequences `vfs` are defined on all terms, so their elements need not be normal forms. This file
supplies the three properties for `vfs`:

* `vfs_lt`: `t[n] < t` for every term with `vfs t = inr f`;
* `ts_inr` (in `VTSize`): `ts (t[n]) ≤ 2^((n+2)(ts t + 1))`;
* `exists_NF`: every term has a normal form of the same value and no larger norm.

With these, `hardyT` is the analogue of `hardy7` for `fghT`, and `TREEk_ge_fghT` gives the
`K + 1`-label lower bound below `f_{K+1}(0)`.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## Values decrease along `vfs` -/

theorem add_one_lt_phi {ℓ : ℕ} {args : List VT} {γ : VT} {x : Ordinal.{0}}
    (hx : x < (VT.phi ℓ args γ).repr) (hω : ω ≤ (VT.phi ℓ args γ).repr) :
    x + 1 < (VT.phi ℓ args γ).repr := by
  obtain ⟨z, hz⟩ := repr_phi_opow ℓ args γ
  rw [hz] at hx hω ⊢
  exact isPrincipal_add_omega0_opow z hx (one_lt_omega0.trans_le hω)

theorem add_one_lt_eps {b x : Ordinal.{0}} (hb : ω ^ b = b) (hx : x < b) : x + 1 < b := by
  have h1 : (1 : Ordinal.{0}) < b := one_lt_omega0.trans_le (omega_le_of_eps hb)
  rw [← hb] at hx h1 ⊢
  exact isPrincipal_add_omega0_opow b hx h1

theorem repr_succ' (x : VT) : (VT.succ x).repr = x.repr + 1 := by
  rw [VT.succ, repr_add, repr_one']

theorem lt_lvl_lim (ℓ : ℕ) (γ : VT) {g : ℕ → VT} (ih : ∀ n, (g n).repr < γ.repr) :
    ∀ n, (VT.phi ℓ [] (g n)).repr < levelBase ℓ γ.repr := fun n => by
  rw [repr_phi_nil]; exact (nf_levelBase ℓ).1.strictMono (ih n)

theorem lt_lvl0_succ (γ' : VT) :
    ∀ n, (VT.rep (VT.phi 0 [] γ') (n + 1)).repr < levelBase 0 (γ'.repr + 1) := fun n => by
  rw [repr_rep, repr_phi_nil]
  change ω ^ γ'.repr * ((n + 1 : ℕ) : Ordinal.{0}) < ω ^ (γ'.repr + 1)
  rw [opow_succ_eq]
  exact (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 _)

theorem lt_lvlS_head (ℓ : ℕ) {y : Ordinal.{0}} {X : VT} (hX : X.repr < levelBase (ℓ + 1) y) :
    ∀ n, (VT.phi ℓ (X :: List.replicate n VT.zero) VT.zero).repr < levelBase (ℓ + 1) y := by
  intro n
  have hpos : 0 < levelBase (ℓ + 1) y :=
    zero_lt_one.trans (one_lt_omega0.trans_le (omega_le_of_eps (levelBase_eps ℓ y)))
  refine lt_cross_sem (Nat.lt_succ_self ℓ) _ _ ⟨[], y, rfl⟩ (fun x hx => ?_) (by rwa [repr_zero])
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hX
  · rw [List.eq_of_mem_replicate hx, repr_zero]; exact hpos

theorem lt_lvlS_zero (ℓ : ℕ) :
    ∀ n, (VT.phi ℓ (VT.one :: List.replicate n VT.zero) VT.zero).repr < levelBase (ℓ + 1) 0 :=
  lt_lvlS_head ℓ (by
    rw [repr_one']
    exact one_lt_omega0.trans_le (omega_le_of_eps (levelBase_eps ℓ 0)))

theorem lt_lvlS_succ (ℓ : ℕ) (γ' : VT) :
    ∀ n, (VT.phi ℓ (VT.succ (VT.phi (ℓ + 1) [] γ') :: List.replicate n VT.zero) VT.zero).repr <
      levelBase (ℓ + 1) (γ'.repr + 1) :=
  lt_lvlS_head ℓ (by
    rw [repr_succ', repr_phi_nil]
    exact add_one_lt_eps (levelBase_eps ℓ _)
      ((nf_levelBase (ℓ + 1)).1.strictMono (Order.lt_add_one_iff.2 le_rfl)))

theorem repr_phi_split (ℓ : ℕ) (s : List VT) (β : VT) {z : List VT} (hz : ∀ x ∈ z, x.isZ = true)
    (γ : VT) : (VT.phi ℓ (s ++ β :: z) γ).repr =
      Phi (levelBase ℓ) (s.map VT.repr ++ β.repr :: List.replicate z.length 0) γ.repr := by
  rw [repr_phi, List.map_append, List.map_cons, map_repr_of_isZ hz]

theorem lt_split (ℓ : ℕ) (s : List VT) (β : VT) {z : List VT} (hz : ∀ x ∈ z, x.isZ = true)
    (γ : VT) {u : Ordinal.{0}} (hu : u < β.repr) {V : List Ordinal.{0}} (hV : V.length = z.length)
    {δ : Ordinal.{0}} (hVlt : ∀ v ∈ V, v < (VT.phi ℓ (s ++ β :: z) γ).repr)
    (hδ : δ < (VT.phi ℓ (s ++ β :: z) γ).repr) :
    Phi (levelBase ℓ) (s.map VT.repr ++ u :: V) δ < (VT.phi ℓ (s ++ β :: z) γ).repr := by
  rw [repr_phi_split ℓ s β hz γ] at hVlt hδ ⊢
  exact Phi_lt_Phi_of_lt_prefix _ (nf_levelBase ℓ) hu (by rw [hV, List.length_replicate]) hVlt hδ

theorem Etl_lt {T y : Ordinal.{0}} (hy : y < T) (h0 : 0 < T) (m : ℕ) :
    (∀ v ∈ Etl m y, v < T) ∧ etl m y < T := by
  rcases m with _ | m
  · simp [Etl, etl, hy]
  · refine ⟨fun v hv => ?_, by simpa [etl] using h0⟩
    simp only [Etl, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hy
    · rw [List.eq_of_mem_replicate hv]; exact h0

theorem stepT_repr_lt (ℓ : ℕ) (s : List VT) (β : VT) {z : List VT} (hz : ∀ x ∈ z, x.isZ = true)
    (γ : VT) {β' : VT} (hβ : β'.repr < β.repr) {Y : VT}
    (hY : Y.repr < (VT.phi ℓ (s ++ β :: z) γ).repr) :
    (stepT ℓ s β' z.length Y).repr < (VT.phi ℓ (s ++ β :: z) γ).repr := by
  rw [stepT_repr ℓ 0, List.replicate_zero, List.nil_append]
  obtain ⟨h1, h2⟩ := Etl_lt hY (repr_phi_pos _ _ _) z.length
  exact lt_split ℓ s β hz γ hβ (Etl_length _ _) h1 h2

theorem stepT_iter_repr_lt (ℓ : ℕ) (s : List VT) (β : VT) {z : List VT} (hz : ∀ x ∈ z, x.isZ = true)
    (γ : VT) {β' : VT} (hβ : β'.repr < β.repr) {Y : VT}
    (hY : Y.repr < (VT.phi ℓ (s ++ β :: z) γ).repr) :
    ∀ n, ((stepT ℓ s β' z.length)^[n] Y).repr < (VT.phi ℓ (s ++ β :: z) γ).repr
  | 0 => hY
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact stepT_repr_lt ℓ s β hz γ hβ (stepT_iter_repr_lt ℓ s β hz γ hβ hY n)

/-- The value `φ(args, γ') + 1` lies below `φ(args, γ'+1)` when some argument is nonzero. -/
theorem succ_phi_lt (ℓ : ℕ) (s : List VT) (β : VT) {z : List VT} (hβ0 : β.isZ = false)
    {γ γ' : VT} (hγ : γ.repr = γ'.repr + 1) :
    (VT.succ (VT.phi ℓ (s ++ β :: z) γ')).repr < (VT.phi ℓ (s ++ β :: z) γ).repr := by
  rw [repr_succ']
  refine add_one_lt_phi ?_ (omega_le_phi ℓ _ γ
    (Or.inr (Or.inl ⟨β, by simp, (repr_pos_of_isZ_false β hβ0).ne'⟩)))
  rw [repr_phi, repr_phi, hγ]
  exact Phi_lt_Phi_last (nf_levelBase ℓ) _ (Order.lt_add_one_iff.2 le_rfl)

/-- **The textbook sequences go down**: `t[n] < t` for every term, normal form or not. -/
theorem vfs_lt : ∀ (t : VT) (f : ℕ → VT), vfs t = .inr f → ∀ n, (f n).repr < t.repr := by
  intro t
  induction t using VT.ind with
  | hz => intro f h; simp [vfs_zero] at h
  | ha p r ihp ihr =>
    intro f h
    rw [vfs_add] at h
    unfold vfsAdd at h
    split at h
    · rename_i hr
      rw [repr_add, repr_of_isZ r (vfs_none r hr), add_zero]
      exact ihp f h
    · simp at h
    · rename_i g hr
      simp only [Sum.inr.injEq] at h
      subst h
      intro n
      rw [repr_add, repr_add]
      exact (add_lt_add_iff_left _).2 (ihr g hr n)
  | hp ℓ args γ ih ihγ =>
    intro f h
    rw [vfs_phi] at h
    cases hs : splitLast args with
    | none =>
      rw [hs] at h
      simp only [Option.map_none] at h
      rw [repr_phi_zeros ℓ (splitLast_none hs) γ]
      rcases hγ : vfs γ with (_ | γ') | g <;> cases ℓ <;> simp [vfsPhi, hγ] at h <;> subst h
      all_goals first
        | (rw [repr_of_isZ γ (vfs_none γ hγ)]; exact lt_lvlS_zero _)
        | (rw [vfs_some_repr γ γ' hγ]; exact lt_lvl0_succ γ')
        | (rw [vfs_some_repr γ γ' hγ]; exact lt_lvlS_succ _ γ')
        | exact lt_lvl_lim _ γ (ihγ g hγ)
    | some x =>
      obtain ⟨s, β, m⟩ := x
      obtain ⟨z, hargs, hm, hz, hβ0⟩ := splitLast_some hs
      rw [hs] at h
      simp only [Option.map_some] at h
      have hβmem : β ∈ args := by rw [hargs]; simp
      subst hargs hm
      have hpos := repr_phi_pos ℓ (s ++ β :: z) γ
      rcases hγ : vfs γ with (_ | γ') | g <;> rcases hβv : vfs β with (_ | β') | fβ <;>
        simp [vfsPhi, hγ, hβv] at h <;> subst h <;> intro n <;> beta_reduce
      · have hβ' : β'.repr < β.repr := by
          rw [vfs_some_repr β β' hβv]; exact Order.lt_add_one_iff.2 le_rfl
        have hY : VT.zero.repr < (VT.phi ℓ (s ++ β :: z) γ).repr := by rwa [repr_zero]
        exact stepT_iter_repr_lt ℓ s β hz γ hβ' hY n
      · rw [repr_phi, List.map_append, List.map_cons]
        simp only [List.map_replicate, repr_zero]
        exact lt_split ℓ s β hz γ (ih β hβmem fβ hβv n) (by simp)
          (fun v hv => by rw [List.eq_of_mem_replicate hv]; exact hpos) hpos
      · have hβ' : β'.repr < β.repr := by
          rw [vfs_some_repr β β' hβv]; exact Order.lt_add_one_iff.2 le_rfl
        exact stepT_iter_repr_lt ℓ s β hz γ hβ' (succ_phi_lt ℓ s β hβ0 (vfs_some_repr γ γ' hγ)) n
      · exact stepT_repr_lt ℓ s β hz γ (ih β hβmem fβ hβv n)
          (succ_phi_lt ℓ s β hβ0 (vfs_some_repr γ γ' hγ))
      all_goals
        rw [repr_phi, repr_phi]
        exact Phi_lt_Phi_last (nf_levelBase ℓ) _ (ihγ g hγ n)

/-! ## Normal forms of arbitrary terms -/

theorem ts_zero' : ts VT.zero = 0 := by rw [ts]

theorem nf_cons_phi {q : VT} (hq : NF q) (hqφ : q.isPhi = true) {X : VT} (hX : NF X) :
    ∃ v, NF v ∧ v.repr = q.repr + X.repr ∧ ts v ≤ ts q + ts X := by
  by_cases h0 : X = VT.zero
  · subst h0; exact ⟨q, hq, by rw [repr_zero, add_zero], by simp [ts_zero']⟩
  by_cases hle : X.lead.repr ≤ q.repr
  · exact ⟨VT.add q X, (NF_add_iff q X).2 ⟨hqφ, hq, hX, h0, hle⟩, by rw [repr_add],
      by rw [ts_add]⟩
  · push Not at hle
    refine ⟨X, hX, ?_, by omega⟩
    cases X with
    | zero => exact absurd rfl h0
    | add p r =>
      obtain ⟨hpφ, -⟩ := (NF_add_iff p r).1 hX
      obtain ⟨z, hz⟩ := (principal_opow hpφ).1
      change q.repr < p.repr at hle
      rw [repr_add, ← add_assoc, hz, add_omega0_opow (hz ▸ hle)]
    | phi ℓ A γ =>
      obtain ⟨z, hz⟩ := repr_phi_opow ℓ A γ
      change q.repr < (VT.phi ℓ A γ).repr at hle
      rw [hz] at hle ⊢
      exact (add_omega0_opow hle).symm

theorem nf_add : ∀ u : VT, NF u → ∀ w : VT, NF w →
    ∃ v, NF v ∧ v.repr = u.repr + w.repr ∧ ts v ≤ ts u + ts w := by
  intro u
  induction u using VT.ind with
  | hz => intro _ w hw; exact ⟨w, hw, by rw [repr_zero, zero_add], by rw [ts_zero']; omega⟩
  | ha q u' _ ihu =>
    intro hu w hw
    obtain ⟨hqφ, hq, hu', -, -⟩ := (NF_add_iff q u').1 hu
    obtain ⟨v1, hv1, hr1, ht1⟩ := ihu hu' w hw
    obtain ⟨v, hv, hr, ht⟩ := nf_cons_phi hq hqφ hv1
    exact ⟨v, hv, by rw [hr, hr1, repr_add, add_assoc], by rw [ts_add]; omega⟩
  | hp ℓ A γ _ _ =>
    intro hu w hw
    exact nf_cons_phi hu rfl hw

theorem nf_list : ∀ args : List VT, (∀ a ∈ args, ∃ u, NF u ∧ u.repr = a.repr ∧ ts u ≤ ts a) →
    ∃ B : List VT, B.map VT.repr = args.map VT.repr ∧ (∀ b ∈ B, NF b) ∧
      (B.map ts).sum ≤ (args.map ts).sum ∧ B.length = args.length
  | [], _ => ⟨[], rfl, by simp, le_rfl, rfl⟩
  | a :: args, h => by
    obtain ⟨u, hu, hr, ht⟩ := h a (by simp)
    obtain ⟨B, hB1, hB2, hB3, hB4⟩ := nf_list args (fun x hx => h x (by simp [hx]))
    refine ⟨u :: B, by simp [hr, hB1], fun b hb => ?_, by simp; omega, by simp [hB4]⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hu
    · exact hB2 b hb

theorem split_zeros : ∀ L : List VT,
    ∃ j R, L = List.replicate j VT.zero ++ R ∧ R.head? ≠ some VT.zero
  | [] => ⟨0, [], rfl, by simp⟩
  | a :: L => by
    by_cases ha : a = VT.zero
    · obtain ⟨j, R, h1, h2⟩ := split_zeros L
      exact ⟨j + 1, R, by rw [ha, h1]; rfl, h2⟩
    · exact ⟨0, a :: L, rfl, by simpa using ha⟩

/-- **Normalization**: every term has a normal form of the same value and no larger norm. -/
theorem exists_NF : ∀ t : VT, ∃ u, NF u ∧ u.repr = t.repr ∧ ts u ≤ ts t := by
  intro t
  induction t using VT.ind with
  | hz => exact ⟨VT.zero, NF_zero, rfl, le_rfl⟩
  | ha p r ihp ihr =>
    obtain ⟨u, hu, hr, ht⟩ := ihp
    obtain ⟨w, hw, hrw, htw⟩ := ihr
    obtain ⟨v, hv, hrv, htv⟩ := nf_add u hu w hw
    exact ⟨v, hv, by rw [hrv, hr, hrw, repr_add], by rw [ts_add]; omega⟩
  | hp ℓ args γ ih ihγ =>
    obtain ⟨B, hB1, hB2, hB3, hB4⟩ := nf_list args ih
    obtain ⟨δ, hδ, hrδ, htδ⟩ := ihγ
    have hval : (VT.phi ℓ B δ).repr = (VT.phi ℓ args γ).repr := by
      rw [repr_phi, repr_phi, hB1, hrδ]
    have hts : ts (VT.phi ℓ B δ) ≤ ts (VT.phi ℓ args γ) := by
      rw [ts_phi, ts_phi, hB4]; exact Nat.mul_le_mul_left _ (by omega)
    by_cases hc : ∃ b ∈ B, b.repr = (VT.phi ℓ args γ).repr
    · obtain ⟨b, hb, hbv⟩ := hc
      refine ⟨b, hB2 b hb, hbv, le_trans ?_ hts⟩
      rw [ts_phi]
      have := nat_le_sum_of_mem (List.mem_map_of_mem (f := ts) hb)
      nlinarith
    by_cases hcγ : δ.repr = (VT.phi ℓ args γ).repr
    · refine ⟨δ, hδ, hcγ, le_trans ?_ hts⟩
      rw [ts_phi]; nlinarith
    push Not at hc
    have hlt : ∀ b ∈ B, b.repr < (VT.phi ℓ args γ).repr := fun b hb => by
      refine lt_of_le_of_ne ?_ (hc b hb)
      rw [← hval, repr_phi]
      exact le_Phi_of_mem _ (nf_levelBase ℓ) (List.mem_map_of_mem hb) _
    have hδlt : δ.repr < (VT.phi ℓ args γ).repr := by
      refine lt_of_le_of_ne ?_ hcγ
      rw [← hval, repr_phi]
      exact le_Phi (nf_levelBase ℓ) _ _
    obtain ⟨j, R, hBR, hR⟩ := split_zeros B
    have hvalR : (VT.phi ℓ R δ).repr = (VT.phi ℓ args γ).repr := by
      rw [← hval, repr_phi, repr_phi, hBR, List.map_append, List.map_replicate, repr_zero,
        Phi_replicate_zero]
    have hmem : ∀ a ∈ R, a ∈ B := fun a ha => by rw [hBR]; simp [ha]
    refine ⟨VT.phi ℓ R δ, (NF_phi_iff ℓ R δ).2 ⟨fun a ha => ⟨hB2 a (hmem a ha), ?_⟩, hδ, ?_, hR⟩,
      hvalR, le_trans ?_ hts⟩
    · rw [hvalR]; exact hlt a (hmem a ha)
    · rw [hvalR]; exact hδlt
    · rw [ts_phi, ts_phi, hBR, List.map_append, List.sum_append, List.length_append,
        sum_ts_zeros (z := List.replicate j VT.zero) (fun x hx => by
          rw [List.eq_of_mem_replicate hx]; rfl), List.length_replicate, Nat.zero_add]
      exact Nat.mul_le_mul (by omega) le_rfl

/-! ## The textbook hierarchy below controlled descents -/

/-- **`hardy7` for the textbook hierarchy**: for every term `t` and every normal form `u` of the
same value and no larger norm, at offset `X ≥ ρ7 (ts t) + n/8` the slope-`1/7` yardstick below
`ω^{3+u}·2` is at least `f_t(n)`. -/
theorem hardyT (t u : VT) (hu : NF u) (hut : u.repr = t.repr) (htu : ts u ≤ ts t) (n X : ℕ)
    (hX : ρ7 (ts t) + n / 8 ≤ X) : fghT t n ≤ Gc 7 X 0 ((Mt u).repr * 2) := by
  obtain ⟨a, ha⟩ : ∃ a, a = ts t := ⟨_, rfl⟩
  rw [← ha] at hX htu
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (n + 2) * (a + 1) + 30 := ⟨_, rfl⟩
  have hI1 : 2 * a + 16 + padT Q ≤ X := by rw [hQ]; exact I1 hX
  have hMt : ts (Mt u) ≤ 2 * a + 16 := by have := ts_Mt hu; omega
  have hI2 : 7 * (ρ7 (2 ^ ((n + 2) * (a + 1))) + n + 2 * n * (2 * a + 16)) ≤ 2 ^ Q := by
    rw [hQ]; exact I2 n a
  have hρa : ρ7 a ≤ ρ7 (2 ^ ((n + 2) * (a + 1))) :=
    ρ7_mono (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))
  have hQn : n + 1 ≤ 2 ^ Q := by
    have : n + 1 ≤ Q := by rw [hQ]; nlinarith
    exact this.trans Nat.lt_two_pow_self.le
  have hboost : ∀ β, β ≤ (Mt u).repr → 2 ^ Q + Gc 7 X (2 ^ Q) β ≤ Gc 7 X 0 ((Mt u).repr * 2) :=
    fun β hβ => boost hu hβ (by omega)
  rcases hv : vfs t with (_ | t') | f
  · -- zero
    rw [fghT_of_none hv]
    have := hboost 0 zero_le
    simp only [Nat.succ_eq_add_one]; omega
  · -- successor
    have htt' := ts_succ t t' hv
    obtain ⟨s, hsNF, hsr, hst⟩ := exists_NF t'
    have hrepr : u.repr = s.repr + 1 := by rw [hut, vfs_some_repr t t' hv, hsr]
    rw [fghT_of_some hv n]
    rcases n with _ | j
    · simp
    · have hMs : ts (Mt s) ≤ 2 * a + 16 := by have := ts_Mt hsNF; omega
      have hb := hboost _ le_rfl
      have hnorm : 2 * (j + 1) * (2 * a + 16) ≤ (2 ^ Q) / 7 := le_div7 (by nlinarith)
      have hstep := Gc_step (c := 7) (x := X) (i := 2 ^ Q)
        (NF_cpy (NF_Mt hsNF) (isPhi_Mt hsNF) (2 * (j + 1))) (by
          rw [ts_cpy]
          have : 2 * (j + 1) * ts (Mt s) ≤ 2 * (j + 1) * (2 * a + 16) :=
            Nat.mul_le_mul_left _ hMs
          omega) (cpy_Mt_lt_succ hrepr _)
      have hafter := Gc_after (c := 7) (x := X) (i := 0) (L := 2 ^ Q + 1) (by norm_num)
        (cpy (Mt s) (2 * (j + 1))).repr
      rw [Nat.zero_add] at hafter
      have hIHs : ∀ m Y, ρ7 (ts t') + m / 8 ≤ Y →
          fghT t' m ≤ Gc 7 Y 0 ((Mt s).repr * 2) :=
        fun m Y hY => hardyT t' s hsNF hsr hst m Y hY
      have hρs : ρ7 (ts t') ≤ ρ7 a := ρ7_mono (by omega)
      have h2 : 2 * j * ts (Mt s) ≤ 2 * (j + 1) * (2 * a + 16) := by
        have := Nat.mul_le_mul_left (2 * j) hMs
        nlinarith
      have hbig : ρ7 a + (j + 1) + 2 * (j + 1) * (2 * a + 16) ≤ (2 ^ Q + 1) / 7 :=
        le_div7 (by nlinarith)
      have hbl := blocks hsNF hIHs j (j + 1) (X + (2 ^ Q + 1) / 7) (by
        have h8 : (j + 1) / 8 ≤ j + 1 := Nat.div_le_self _ _
        omega)
      omega
  · -- limit
    have hlt' : (f n).repr < t.repr := vfs_lt t f hv n
    have hts' : ts (f n) ≤ 2 ^ ((n + 2) * (a + 1)) := by rw [ha]; exact ts_inr t f hv n
    obtain ⟨s, hsNF, hsr, hst⟩ := exists_NF (f n)
    rw [fghT_of_inr hv n]
    have hb := hboost _ (Mt_two_le (show s.repr < u.repr by rw [hsr, hut]; exact hlt'))
    have hafter := Gc_after (c := 7) (x := X) (i := 0) (L := 2 ^ Q) (by norm_num)
      ((Mt s).repr * 2)
    rw [Nat.zero_add] at hafter
    have hρ' : ρ7 (ts (f n)) ≤ ρ7 (2 ^ ((n + 2) * (a + 1))) := ρ7_mono hts'
    have hbig : ρ7 (2 ^ ((n + 2) * (a + 1))) + n ≤ 2 ^ Q / 7 := le_div7 (by nlinarith)
    have hIH := hardyT (f n) s hsNF hsr hst n (X + 2 ^ Q / 7) (by
      have h8 : n / 8 ≤ n := Nat.div_le_self _ _
      omega)
    omega
termination_by wv t
decreasing_by
  all_goals first
    | exact wv_lt_of_some ‹_›
    | exact wv_lt_of_inr _ _ ‹_› _

/-- **`K + 1` labels dominate the textbook hierarchy below `f_{K+1}(0)`**, for every term. -/
theorem TREEk_ge_fghT (K : ℕ) (t : VT) (hK : t.repr < levelBase (K + 1) 0) (n : ℕ) :
    ∃ seq : List (T (Fin (K + 1))), BadWL (ρ7 (ts t) + n / 8) seq ∧
      fghT t n ≤ seq.length := by
  obtain ⟨u, hu, hur, hut⟩ := exists_NF t
  obtain ⟨seq, hbad, hlen⟩ := TREEk_ge_Gc K (ρ7 (ts t) + n / 8)
    (Mt_two_lt_levelBase K (by rw [hur]; exact hK))
  exact ⟨seq, hbad, (hardyT t u hu hur hut n _ le_rfl).trans hlen.symm.le⟩

end

end TreeLean
