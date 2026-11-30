import TreeLean.Proof.VTNF
import TreeLean.Proof.TREEM4

/-!
# M5: `TREE` versus every admissible system of fundamental sequences

For an admissible assignment `S` (`Spec/FinVeblenNF.lean`), normal forms with levels `≤ K` form
an `HSys` (`fsSys K S hS`): zero and successors are canonical, and at limits the code value
drops along `S` because `wv` is strictly monotone on normal forms (`wv_strictMono_NF`). The
generic Hardy induction then gives `TREE(n + c) ≥ f^S_t(n)`, with `c` independent of `S`.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## Successors -/

theorem isOne_eq {t : VT} (h : t.isOne = true) : t = VT.one := by
  match t, h with
  | VT.phi 0 [] VT.zero, _ => rfl

theorem lastS_add (p r : VT) : (VT.add p r).lastS = r.lastS := by rw [VT.lastS]

theorem predT_add (p r : VT) :
    (VT.add p r).predT = if r.isOne then p else VT.add p r.predT := by rw [VT.predT]

theorem lead_add (p r : VT) : (VT.add p r).lead = p := by rw [VT.lead]

/-- A final summand `1` is removed by `predT`: codes, exponents, norms and values. -/
theorem succ_struct (K : ℕ) : ∀ t : VT, t.lastS.isOne = true →
    cl K t = cl K t.predT ++ [T.node 0 []] ∧ ex t = ex t.predT ++ [0] ∧
      ts t = ts t.predT + 2 ∧ t.repr = t.predT.repr + 1
  | VT.zero, h => by simp [VT.lastS, VT.isOne] at h
  | VT.phi ℓ A γ, h => by
    have h1 : (VT.phi ℓ A γ).isOne = true := by simpa [VT.lastS] using h
    have := isOne_eq h1
    rw [this]
    simp only [VT.one, VT.predT]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cl_phi, if_pos ⟨rfl, by simp⟩, cl_zero]; rfl
    · rw [ex_phi, if_pos ⟨rfl, by simp⟩, ex_zero, S_nil]; rfl
    · rw [ts_phi]; simp [ts]
    · rw [repr_phi, repr_zero]; simp [Phi, levelBase]
  | VT.add p r, h => by
    rw [lastS_add] at h
    rw [predT_add]
    by_cases hr : r.isOne = true
    · rw [if_pos hr, isOne_eq hr]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [cl_add, VT.one, cl_phi, if_pos ⟨rfl, by simp⟩, cl_zero]
      · rw [ex_add, ex_one]
      · rw [ts_add, ts_one]
      · rw [repr_add, VT.one, repr_phi, repr_zero]; simp [Phi, levelBase]
    · rw [if_neg hr]
      obtain ⟨h1, h2, h3, h4⟩ := succ_struct K r h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [cl_add, cl_add, h1, List.append_assoc]
      · rw [ex_add, ex_add, h2, List.append_assoc]
      · rw [ts_add, ts_add, h3]; ring
      · rw [repr_add, repr_add, h4, add_assoc]

theorem predT_lt {t : VT} (h : t.lastS.isOne = true) : t.predT.repr < t.repr := by
  rw [(succ_struct 0 t h).2.2.2]; exact Order.lt_add_one_iff.2 le_rfl

theorem NF_predT : ∀ {t : VT}, NF t → t.lastS.isOne = true → NF t.predT
  | VT.zero, _, h => by simp [VT.lastS, VT.isOne] at h
  | VT.phi ℓ A γ, _, h => by
    have := isOne_eq (by simpa [VT.lastS] using h : (VT.phi ℓ A γ).isOne = true)
    rw [this]; simp only [VT.one, VT.predT]; exact NF_zero
  | VT.add p r, hs, h => by
    obtain ⟨hpφ, hpn, hrn, hr0, hle⟩ := (NF_add_iff p r).1 hs
    rw [lastS_add] at h
    rw [predT_add]
    by_cases hr : r.isOne = true
    · rw [if_pos hr]; exact hpn
    · rw [if_neg hr]
      have hrp := NF_predT hrn h
      -- `r` is a sum, since a principal `r` would be `1`
      cases r with
      | zero => exact absurd rfl hr0
      | phi ℓ A γ => exact absurd (by simpa [VT.lastS] using h) hr
      | add p' r' =>
        obtain ⟨hp'φ, -⟩ := (NF_add_iff p' r').1 hrn
        refine (NF_add_iff _ _).2 ⟨hpφ, hpn, hrp, ?_, ?_⟩
        · rw [predT_add]
          split
          · cases p' <;> simp_all [isPhi]
          · simp
        · rw [predT_add]
          split
          · cases p' <;> simp_all [isPhi, VT.lead]
          · rw [lead_add]; rw [lead_add] at hle; exact hle

theorem levOK_predT (K : ℕ) : ∀ {t : VT}, levOK K t = true → levOK K t.predT = true
  | VT.zero, _ => by simp [VT.predT, levOK]
  | VT.phi _ _ _, _ => by simp [VT.predT, levOK]
  | VT.add p r, h => by
    obtain ⟨hp, hr⟩ := (levOK_add_iff K p r).1 h
    rw [predT_add]
    split
    · exact hp
    · exact (levOK_add_iff K _ _).2 ⟨hp, levOK_predT K hr⟩

/-! ## Limits and levels -/

theorem wv_le_add_right (p r : VT) : wv r ≤ wv (VT.add p r) := by
  rw [wv_add, S_append_comm]; exact S_le_append _ _

/-- Limit normal forms have value at least `ω`. -/
theorem omega_le_wv_limit : ∀ {t : VT}, NF t → t.isZ = false → t.lastS.isOne = false →
    ω ≤ wv t
  | VT.zero, _, h, _ => by simp [isZ] at h
  | VT.add p r, hs, _, h => by
    obtain ⟨-, -, hrn, hr0, -⟩ := (NF_add_iff p r).1 hs
    rw [lastS_add] at h
    exact (omega_le_wv_limit hrn (NF_ne_zero_isZ hrn hr0) h).trans (wv_le_add_right p r)
  | VT.phi ℓ A γ, hs, _, h => by
    obtain ⟨-, hγn, -, hhead⟩ := (NF_phi_iff ℓ A γ).1 hs
    by_cases hc : ℓ = 0 ∧ A.all VT.isZ = true
    · obtain ⟨rfl, hall⟩ := hc
      have hA : A = [] := by
        rcases A with _ | ⟨a, A⟩
        · rfl
        · rw [List.all_eq_true] at hall
          have := NF_isZ ((((NF_phi_iff 0 (a :: A) γ).1 hs).1 a (by simp)).1) (hall a (by simp))
          exact absurd (by simp [this]) hhead
      subst hA
      have hγ0 : γ ≠ VT.zero := by
        rintro rfl; simp [VT.lastS, VT.isOne] at h
      rw [wv_phi_zeros 0 (by simp)]
      have : 1 ≤ wv γ := Order.one_le_iff_pos.2 (wv_pos_NF hγn hγ0)
      calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
        _ ≤ ω ^ wv γ := opow_le_opow_right omega0_pos this
    · exact omega_le_of_eps (wv_phi_eps hc γ)

theorem levelBase_zero_le {ℓ m : ℕ} (h : ℓ ≤ m) : levelBase ℓ 0 ≤ levelBase m 0 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (levelBase_le_succ _ 0)

/-- Normal forms with levels `≤ K` lie below `f_{K+1}(0)`. -/
theorem repr_lt_of_levOK (K : ℕ) : ∀ t : VT, NF t → levOK K t = true →
    t.repr < levelBase (K + 1) 0 := by
  intro t
  induction t using VT.ind with
  | hz => intro _ _; rw [repr_zero]; exact (nf_levelBase (K + 1)).2
  | ha p r ihp ihr =>
    intro hs hk
    obtain ⟨-, hpn, hrn, -, -⟩ := (NF_add_iff p r).1 hs
    obtain ⟨hp, hr⟩ := (levOK_add_iff K p r).1 hk
    obtain ⟨z, hz⟩ := levelBase_opow (K + 1) 0
    rw [repr_add, hz]
    exact isPrincipal_add_omega0_opow z (hz ▸ ihp hpn hp) (hz ▸ ihr hrn hr)
  | hp ℓ A γ iha ihγ =>
    intro hs hk
    obtain ⟨hargs, hγn, -, -⟩ := (NF_phi_iff ℓ A γ).1 hs
    obtain ⟨hℓ, hA, hγ⟩ := (levOK_phi_iff K ℓ A γ).1 hk
    rw [repr_phi]
    refine Phi_lt_of_fp _ (nf_levelBase ℓ) (lift_fix_of_lt (by omega) 0 _) (fun v hv => ?_)
      (ihγ hγn hγ)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    exact iha x hx (hargs x hx).1 (hA x hx)

theorem levOK_of_repr_lt (K : ℕ) : ∀ t : VT, NF t → t.repr < levelBase (K + 1) 0 →
    levOK K t = true := by
  intro t
  induction t using VT.ind with
  | hz => intro _ _; exact levOK_zero K
  | ha p r ihp ihr =>
    intro hs hlt
    obtain ⟨-, hpn, hrn, -, -⟩ := (NF_add_iff p r).1 hs
    rw [repr_add] at hlt
    exact (levOK_add_iff K p r).2 ⟨ihp hpn ((le_add_right le_rfl).trans_lt hlt),
      ihr hrn ((le_add_left le_rfl).trans_lt hlt)⟩
  | hp ℓ A γ iha ihγ =>
    intro hs hlt
    obtain ⟨hargs, hγn, hγlt, -⟩ := (NF_phi_iff ℓ A γ).1 hs
    refine (levOK_phi_iff K ℓ A γ).2 ⟨?_, fun a ha => iha a ha (hargs a ha).1
      ((hargs a ha).2.trans hlt), ihγ hγn (hγlt.trans hlt)⟩
    by_contra hℓ
    have h1 : levelBase ℓ 0 ≤ (VT.phi ℓ A γ).repr := by
      rw [repr_phi]
      obtain ⟨y, hy⟩ := Phi_mem_range (A.map VT.repr) (nf_levelBase ℓ) γ.repr
      rw [← hy]; exact (nf_levelBase ℓ).1.strictMono.monotone zero_le
    exact absurd (h1.trans_lt hlt) (not_lt.2 (levelBase_zero_le (by omega)))

/-! ## Equations of `fghS` -/

variable (S : VT → ℕ → VT)

theorem fghS_zero {t : VT} (h : t.isZ = true) : fghS S t = Nat.succ := by
  rw [fghS, if_pos h]

theorem fghS_succ {t : VT} (h0 : t.isZ = false) (h : t.lastS.isOne = true) (n : ℕ) :
    fghS S t n = (fghS S t.predT)^[n] n := by
  rw [fghS, if_neg (by simp [h0]), if_pos h, dif_pos (predT_lt h)]

theorem fghS_lim {t : VT} (h0 : t.isZ = false) (h : t.lastS.isOne = false) (n : ℕ)
    (hlt : (S t n).repr < t.repr) : fghS S t n = fghS S (S t n) n := by
  rw [fghS, if_neg (by simp [h0]), if_neg (by simp [h])]
  simp only [dif_pos hlt]

/-- Finite values: the code is a star and the hierarchy is the finite one. -/
theorem fin_NF (K : ℕ) : ∀ k : ℕ, ∀ t : VT, NF t → wv t = k →
    E K t = embK K (star k) ∧ fghS S t = fgh k := by
  intro k
  induction k with
  | zero =>
    intro t hs h
    have hex : ex t = [] := by
      by_contra hne
      exact (S_pos hne).ne' (by simpa [wv] using h)
    have hz := (ex_eq_nil_iff t).1 hex
    have := NF_isZ hs hz
    subst this
    exact ⟨by rw [E, cl_zero, embK_star]; rfl, by rw [fghS_zero S rfl, Nat.cast_zero, fgh_zero]⟩
  | succ k ih =>
    intro t hs h
    have hne : t ≠ VT.zero := by
      rintro rfl; rw [wv_zero] at h; exact absurd h.symm (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k))
    have h0 := NF_ne_zero_isZ hs hne
    by_cases hl : t.lastS.isOne = true
    · obtain ⟨hc, he, -, -⟩ := succ_struct K t hl
      have hw : wv t = wv t.predT + 1 := by unfold wv; rw [he, S_append_zero]
      have hk : wv t.predT = k := by
        rw [h, Nat.cast_succ] at hw
        exact (Order.succ_injective (by simpa [Order.succ_eq_add_one] using hw)).symm
      obtain ⟨hE', hF'⟩ := ih t.predT (NF_predT hs hl) hk
      refine ⟨?_, ?_⟩
      · have hcl' : cl K t.predT = List.replicate k (T.node 0 []) := by
          have := congrArg (fun x : T (Fin (K + 2)) => match x with | .node _ C => C) hE'
          simpa [E, embK_star] using this
        rw [E, hc, hcl', ← List.replicate_succ', embK_star]
      · funext n
        rw [fghS_succ S h0 hl n, hF', Nat.cast_succ, fgh_nat_succ]
    · have := omega_le_wv_limit hs h0 (by simpa using hl)
      rw [h] at this
      exact absurd this (not_le.2 (natCast_lt_omega0 _))

/-! ## The system -/

/-- The fundamental sequences of an admissible `S`, with canonical zero and successors. -/
def fsT (t : VT) : Option VT ⊕ (ℕ → VT) :=
  if t.isZ then .inl none else if t.lastS.isOne then .inl (some t.predT) else .inr (S t)

theorem fsT_some {t t' : VT} (h : fsT S t = .inl (some t')) :
    t.isZ = false ∧ t.lastS.isOne = true ∧ t' = t.predT := by
  unfold fsT at h
  split_ifs at h with h1 h2
  · simp at h
  · simp only [Sum.inl.injEq, Option.some.injEq] at h
    exact ⟨by simpa using h1, h2, h.symm⟩

theorem fsT_inr {t : VT} {f : ℕ → VT} (h : fsT S t = .inr f) :
    t.isZ = false ∧ t.lastS.isOne = false ∧ f = S t := by
  unfold fsT at h
  split_ifs at h with h1 h2
  simp only [Sum.inr.injEq] at h
  exact ⟨by simpa using h1, by simpa using h2, h.symm⟩

theorem fsT_none {t : VT} (h : fsT S t = .inl none) : t.isZ = true := by
  unfold fsT at h
  split_ifs at h with h1 h2
  · exact h1
  · simp at h

variable {S}

/-- The normal forms with levels `≤ K` under an admissible `S`, as an abstract system. -/
def fsSys (K : ℕ) (hS : AdmissibleFS S) : HSys (Fin (K + 2)) VT where
  val := voK K
  r := 0
  emb := embK K
  good_emb := good_embK K
  size_emb := fun e => size_map _ e
  val_emb := voK_embK K
  ok := fun t => NF t ∧ levOK K t = true
  fs := fsT S
  F := fghS S
  E := E K
  σ := fun t => ts t + 1
  rk := VT.repr
  size_le := fun t _ => size_E_le K t
  none_E := fun t hok h => by
    rw [NF_isZ hok.1 (fsT_none S h), E, cl_zero]; rfl
  none_F := fun t _ h => fghS_zero S (fsT_none S h)
  some_ok := fun t t' hok h => by
    obtain ⟨-, hl, rfl⟩ := fsT_some S h
    exact ⟨NF_predT hok.1 hl, levOK_predT K hok.2⟩
  some_rk := fun t t' _ h => by
    obtain ⟨-, hl, rfl⟩ := fsT_some S h
    exact predT_lt hl
  some_F := fun t t' _ h n => by
    obtain ⟨h0, hl, rfl⟩ := fsT_some S h
    exact fghS_succ S h0 hl n
  some_size := fun t t' _ h => by
    obtain ⟨-, hl, rfl⟩ := fsT_some S h
    simp only [E, T.size]
    rw [(succ_struct K t hl).1, sizeL_append]
    simp [T.sizeL, T.size]; omega
  some_σ := fun t t' _ h => by
    obtain ⟨-, hl, rfl⟩ := fsT_some S h
    have := (succ_struct K t hl).2.2.1
    show ts t.predT + 1 + 1 ≤ ts t + 1
    omega
  some_val := fun t t' hok h => by
    obtain ⟨-, hl, rfl⟩ := fsT_some S h
    show voK K (E K t) = voK K (E K t.predT) + 1
    rw [voK_E K t hok.2, voK_E K t.predT (levOK_predT K hok.2)]
    unfold wv; rw [(succ_struct K t hl).2.1, S_append_zero]
  fin := fun t hok h => by
    show ∃ k : ℕ, voK K (E K t) = k ∧ E K t = embK K (star k) ∧ fghS S t = fgh k
    rw [voK_E K t hok.2] at h ⊢
    obtain ⟨k, hk⟩ := lt_omega0.1 h
    obtain ⟨hE, hF⟩ := fin_NF S K k t hok.1 hk
    exact ⟨k, hk, hE, hF⟩
  inr_ok := fun t f hok h n => by
    obtain ⟨h0, hl, rfl⟩ := fsT_inr S h
    obtain ⟨hn, hlt, -⟩ := hS t ⟨hok.1, h0, hl⟩ n
    exact ⟨hn, levOK_of_repr_lt K _ hn (hlt.trans (repr_lt_of_levOK K t hok.1 hok.2))⟩
  inr_rk := fun t f hok h n => by
    obtain ⟨h0, hl, rfl⟩ := fsT_inr S h
    exact (hS t ⟨hok.1, h0, hl⟩ n).2.1
  inr_F := fun t f hok h n => by
    obtain ⟨h0, hl, rfl⟩ := fsT_inr S h
    exact fghS_lim S h0 hl n (hS t ⟨hok.1, h0, hl⟩ n).2.1
  inr_val := fun t f hok h n => by
    obtain ⟨h0, hl, rfl⟩ := fsT_inr S h
    obtain ⟨hn, hlt, -⟩ := hS t ⟨hok.1, h0, hl⟩ n
    have hk := levOK_of_repr_lt K _ hn (hlt.trans (repr_lt_of_levOK K t hok.1 hok.2))
    show voK K (E K (S t n)) < voK K (E K t)
    rw [voK_E K _ hk, voK_E K t hok.2]
    exact wv_strictMono_NF hn hok.1 hlt
  inr_omega := fun t f hok h => by
    obtain ⟨h0, hl, rfl⟩ := fsT_inr S h
    show ω ≤ voK K (E K t)
    rw [voK_E K t hok.2]
    exact omega_le_wv_limit hok.1 h0 hl
  inr_σ := fun t f hok h n => by
    obtain ⟨h0, hl, rfl⟩ := fsT_inr S h
    have h1 := (hS t ⟨hok.1, h0, hl⟩ n).2.2
    have h2 : 2 * 2 ^ ((n + 2) * (ts t + 1)) ≤ 2 ^ ((n + 2) * (ts t + 1 + 1)) := by
      rw [show (n + 2) * (ts t + 1 + 1) = (n + 2) * (ts t + 1) + (n + 2) by ring, pow_add,
        mul_comm]
      exact Nat.mul_le_mul_left _ (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega))
    have h3 : 1 ≤ 2 ^ ((n + 2) * (ts t + 1)) := Nat.one_le_two_pow
    show ts (S t n) + 1 ≤ _
    omega

/-! ## The corollary -/

/-- **TREE versus `f^S_t` for an admissible `S`.** The bound on `N` does not depend on `S`. -/
theorem TREE_fghS (t : VT) (ht : NF t) (hS : AdmissibleFS S) (n N : ℕ)
    (hN : 2 * (ts t + 1) + n + 200 ≤ N) :
    ∃ seq : List (T (Fin (N + maxLev t + 2))), Bad seq ∧ fghS S t n ≤ seq.length := by
  set K := maxLev t
  have hok : NF t ∧ levOK K t = true := ⟨ht, levOK_maxLev t⟩
  set s := ts t + 1
  have hsz : (E K t).size ≤ s := size_E_le K t
  set z := (E K t).size
  obtain ⟨O, hOdef⟩ : ∃ O, O = N - z := ⟨_, rfl⟩
  obtain ⟨m1, hm1, d1⟩ := good_embK K (good_star3 O (by omega))
  have d1' := d1.ctx [E K t]
  have hO : O + T.sizeL [E K t] = N := by simp [T.sizeL]; omega
  rw [hO] at d1'
  have e1 : ctx [E K t] (T.node 0 [embK K (star 3)]) = T.node 0 [E K t, embK K (star 3)] := by
    simp [ctx]
  have e2 : ctx [E K t] (T.node 0 []) = T.node 0 [E K t] := by simp [ctx]
  rw [e1, e2] at d1'
  have hbig := booster_ΨM s n O (by omega) (by omega) (by omega)
  have hbud : ΨM s n ≤ N + m1 := by omega
  have hH : GoodV (voK K) 0 (E K t) (ΨM s n) (fghS S t n - ΨM s n) :=
    (fsSys K hS).hardy t hok n
  obtain ⟨m2, hm2, d2⟩ := hH.mono hbud
  obtain ⟨seq, hbad, hlen⟩ := TREE_of_descK (d1'.trans d2) ⟨_, rfl⟩
  exact ⟨seq, hbad, by omega⟩

/-- **FS-independence.** One shift `c` works for every admissible system of fundamental
sequences: `TREE(n + c) ≥ f^S_t(n)` for all admissible `S` and all `n`. -/
theorem TREE_dominates_anyFS (t : VT) (ht : NF t) :
    ∃ c, ∀ S : VT → ℕ → VT, AdmissibleFS S → ∀ n,
      ∃ seq : List (T (Fin (n + c))), Bad seq ∧ fghS S t n ≤ seq.length := by
  refine ⟨2 * (ts t + 1) + 200 + maxLev t + 2, fun S hS n => ?_⟩
  have := TREE_fghS t ht hS n (2 * (ts t + 1) + n + 200) le_rfl
  rwa [show 2 * (ts t + 1) + n + 200 + maxLev t + 2 = n + (2 * (ts t + 1) + 200 + maxLev t + 2)
    by omega] at this

end

end TreeLean
