import TreeLean.Proof.PadQuant

/-!
# M7-A2: the main summands `ω^{3 + t}`

`Mt t` is the normal form of `ω^{3+t}` (for a normal form `t`): `ω^{k+3}` when `t = k` is finite,
`t` itself when `t` is a fixed point of `ω^·`, and `ω^t` otherwise. Every summand of a main state
is at least `ω^3`, so a padding below `ω^3` can always be appended.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-- The normal form of `ω^{3 + t}`. -/
def Mt (t : VT) : VT :=
  if h : t.repr < ω then wk (Classical.choose (lt_omega0.1 h) + 3)
  else if ω ^ t.repr = t.repr then t else VT.phi 0 [] t

theorem NF_fin {t : VT} (ht : NF t) {k : ℕ} (hk : t.repr = k) : t = cpy VT.one k :=
  NF_unique ht (NF_cpy NF_one1 isPhi_one k) (by rw [hk, repr_cpy_one])

theorem lt_opow_succ_of_lead {y : Ordinal.{0}} : ∀ u : VT, NF u → u.lead.repr ≤ ω ^ y →
    u.repr < ω ^ (y + 1)
  | VT.zero, _, _ => by rw [repr_zero]; exact opow_pos _ omega0_pos
  | VT.phi ℓ A γ, _, h => by
    change (VT.phi ℓ A γ).repr ≤ ω ^ y at h
    exact h.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_add_one_iff.2 le_rfl))
  | VT.add a b, hu, h => by
    obtain ⟨-, ha, hb, -, hba⟩ := (NF_add_iff a b).1 hu
    rw [lead_add] at h
    have h1 : a.repr < ω ^ (y + 1) :=
      h.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_add_one_iff.2 le_rfl))
    have h2 := lt_opow_succ_of_lead b hb (hba.trans h)
    rw [repr_add]
    exact isPrincipal_add_omega0_opow _ h1 h2

theorem isPhi_of_fix {t : VT} (ht : NF t) (hfix : ω ^ t.repr = t.repr) : t.isPhi = true := by
  cases t with
  | zero => simp [repr_zero] at hfix
  | phi ℓ A γ => rfl
  | add p r =>
    exfalso
    obtain ⟨hp, -, hrn, -, hrp⟩ := (NF_add_iff p r).1 ht
    have hlt := repr_lt_add ht
    cases p with
    | phi ℓ A γ =>
      obtain ⟨y, hy⟩ := repr_phi_opow ℓ A γ
      have hup : (VT.add (VT.phi ℓ A γ) r).repr < ω ^ (y + 1) :=
        lt_opow_succ_of_lead _ ht (by rw [lead_add, hy])
      rw [hy] at hlt
      rw [← hfix] at hlt hup
      have h1 := (opow_lt_opow_iff_right one_lt_omega0).1 hlt
      have h2 := (opow_lt_opow_iff_right one_lt_omega0).1 hup
      exact absurd (Order.lt_add_one_iff.1 h2) (not_le.2 h1)
    | _ => simp [isPhi] at hp

theorem three_add_inf {o : Ordinal.{0}} (h : ¬ o < ω) : (3 : Ordinal.{0}) + o = o := by
  have := natCast_add_of_omega0_le (not_lt.1 h) 3
  simpa using this

theorem repr_Mt {t : VT} : (Mt t).repr = ω ^ (3 + t.repr) := by
  unfold Mt
  split_ifs with h hfix
  · have hk := Classical.choose_spec (lt_omega0.1 h)
    rw [repr_wk]
    conv_rhs => rw [hk]
    congr 1
    norm_cast; omega
  · rw [three_add_inf h, hfix]
  · rw [repr_phi]; simp [Phi, levelBase]
    exact (three_add_inf h).symm

theorem NF_Mt {t : VT} (ht : NF t) : NF (Mt t) := by
  unfold Mt
  split_ifs with h hfix
  · exact NF_wk _
  · exact ht
  · rw [NF_phi_iff]
    refine ⟨by simp, ht, ?_, by simp⟩
    rw [repr_phi]; simp [Phi, levelBase]
    exact lt_of_le_of_ne (right_le_opow _ one_lt_omega0) (Ne.symm hfix)

theorem isPhi_Mt {t : VT} (ht : NF t) : (Mt t).isPhi = true := by
  unfold Mt
  split_ifs with h hfix
  · rfl
  · exact isPhi_of_fix ht hfix
  · rfl

theorem ts_Mt {t : VT} (ht : NF t) : ts (Mt t) ≤ 2 * ts t + 16 := by
  unfold Mt
  split_ifs with h hfix
  · have hk := Classical.choose_spec (lt_omega0.1 h)
    have hts : ts t = 2 * Classical.choose (lt_omega0.1 h) := by
      generalize Classical.choose (lt_omega0.1 h) = k at hk ⊢
      rw [NF_fin ht hk, ts_cpy_one]
    rw [ts_wk]; omega
  · omega
  · rw [ts_phi]; simp; omega

end

end TreeLean

