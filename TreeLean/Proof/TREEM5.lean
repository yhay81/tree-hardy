import TreeLean.Proof.VTNF
import TreeLean.Proof.HardyG
import TreeLean.Proof.VTSize
import TreeLean.Proof.FGH
import TreeLean.Proof.Levels
import TreeLean.Proof.ONoteTree
import TreeLean.Proof.Descent
import TreeLean.Proof.Invariants
import Mathlib.Tactic.IntervalCases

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
    · rw [cl_phi, ite_eq_left ⟨rfl, by simp⟩, cl_zero]; rfl
    · rw [ex_phi, ite_eq_left ⟨rfl, by simp⟩, ex_zero, S_nil]; rfl
    · rw [ts_phi]; simp [ts]
    · rw [repr_phi, repr_zero]; simp [Phi, levelBase]
  | VT.add p r, h => by
    rw [lastS_add] at h
    rw [predT_add]
    by_cases hr : r.isOne = true
    · rw [ite_eq_left hr, isOne_eq hr]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [cl_add, VT.one, cl_phi, ite_eq_left ⟨rfl, by simp⟩, cl_zero]
      · rw [ex_add, ex_one]
      · rw [ts_add, ts_one]
      · rw [repr_add, VT.one, repr_phi, repr_zero]; simp [Phi, levelBase]
    · rw [ite_eq_right hr]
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
    · rw [ite_eq_left hr]; exact hpn
    · rw [ite_eq_right hr]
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
  rw [fghS, ite_eq_left h]

theorem fghS_succ {t : VT} (h0 : t.isZ = false) (h : t.lastS.isOne = true) (n : ℕ) :
    fghS S t n = (fghS S t.predT)^[n] n := by
  rw [fghS, ite_eq_right (by simp [h0]), ite_eq_left h, dite_eq_left (predT_lt h)]

theorem fghS_lim {t : VT} (h0 : t.isZ = false) (h : t.lastS.isOne = false) (n : ℕ)
    (hlt : (S t n).repr < t.repr) : fghS S t n = fghS S (S t n) n := by
  rw [fghS, ite_eq_right (by simp [h0]), ite_eq_right (by simp [h])]
  simp only [dite_eq_left hlt]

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

end

end TreeLean
