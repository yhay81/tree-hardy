import TreeLean.Proof.TextbookUpper
import TreeLean.Proof.Padding

/-!
# A Bachmann property for `π + 1`

`vfs_bach` covers normal forms of level-free norm at most `n`. At input three this misses
`Θ₂ + 1` and `2`, which have norm four. Both have the form `π + 1` with `π` principal of
norm two, and such a value stays below `t[n]` for every limit `t` above it and every
`n ≥ 2` (`vfs_bach_succ`). For a principal `t` the member `t[n]` is principal or `ω^e·(n+1)`,
and in a sum the extra unit is paid by `1 < r[n]`.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-- For a principal limit `t` and `n ≥ 1`, `t[n]` is principal or of the form `ω^e·(n+1)`. -/
theorem vfs_phi_shape (ℓ : ℕ) (args : List VT) (γ : VT) {f : ℕ → VT}
    (h : vfs (VT.phi ℓ args γ) = .inr f) (n : ℕ) (hn : 1 ≤ n) :
    (∃ z : Ordinal.{0}, (f n).repr = ω ^ z) ∨
      ∃ e : Ordinal.{0}, (f n).repr = ω ^ e * ((n + 1 : ℕ) : Ordinal.{0}) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [vfs_phi] at h
  cases hs : splitLast args with
  | none =>
    rw [hs] at h
    simp only [Option.map_none] at h
    rcases hγ : vfs γ with (_ | γ') | g <;> cases ℓ <;> simp [vfsPhi, hγ] at h <;> subst h
    all_goals first
      | exact Or.inl (repr_phi_opow _ _ _)
      | (refine Or.inr ⟨γ'.repr, ?_⟩
         rw [repr_rep, repr_phi_nil]; rfl)
  | some x =>
    obtain ⟨s, β, m⟩ := x
    rw [hs] at h
    simp only [Option.map_some] at h
    rcases hγ : vfs γ with (_ | γ') | g <;> rcases hβv : vfs β with (_ | β') | fβ <;>
      simp [vfsPhi, hγ, hβv] at h <;> subst h
    all_goals first
      | exact Or.inl (repr_phi_opow _ _ _)
      | (obtain ⟨B, x, hB⟩ := stepT_iter_phi ℓ s β' m _ k
         dsimp only; rw [hB]; exact Or.inl (repr_phi_opow _ _ _))
      | (obtain ⟨B, x, hB⟩ := stepT_isPhi ℓ s (fβ (k+1)) m (VT.succ (VT.phi ℓ args γ'))
         dsimp only; rw [hB]; exact Or.inl (repr_phi_opow _ _ _))

theorem phi_principal_succ {π : VT} (hπφ : π.isPhi = true) {n : ℕ} (hn : 2 ≤ n)
    {b : Ordinal.{0}} (hb : (∃ z : Ordinal.{0}, b = ω ^ z) ∨
      ∃ e : Ordinal.{0}, b = ω ^ e * ((n + 1 : ℕ) : Ordinal.{0}))
    (hπb : π.repr < b) : π.repr + 1 < b := by
  have hπ1 : 1 ≤ π.repr := by
    obtain ⟨ℓ, A, δ, rfl⟩ : ∃ ℓ A δ, π = VT.phi ℓ A δ := by
      cases π with
      | phi ℓ A δ => exact ⟨ℓ, A, δ, rfl⟩
      | _ => simp [isPhi] at hπφ
    exact Order.one_le_iff_pos.2 (repr_phi_pos _ _ _)
  rcases hb with ⟨z, rfl⟩ | ⟨e, rfl⟩
  · exact isPrincipal_add_omega0_opow z hπb (hπ1.trans_lt hπb)
  · have hω : 0 < ω ^ e := opow_pos _ omega0_pos
    have hlt : ω ^ e * ((n + 1 : ℕ) : Ordinal.{0}) < ω ^ (e + 1) := by
      rw [opow_add, opow_one]
      exact (mul_lt_mul_iff_right₀ hω).2 (natCast_lt_omega0 _)
    have hle : π.repr ≤ ω ^ e := principal_le_of_lt hπφ (hπb.trans hlt)
    have h2 : ω ^ e * 2 < ω ^ e * ((n + 1 : ℕ) : Ordinal.{0}) :=
      (mul_lt_mul_iff_right₀ hω).2 (by exact_mod_cast (show 2 < n + 1 by omega))
    calc π.repr + 1 ≤ ω ^ e + ω ^ e :=
          add_le_add hle (Order.one_le_iff_pos.2 hω)
      _ = ω ^ e * 2 := (Ordinal.mul_two _).symm
      _ < _ := h2

/-- **Bachmann property for `π + 1`.** For a principal normal form `π` of norm at most
`n ≥ 2`, the value `π + 1` stays below `t[n]` whenever it is below a limit `t`. -/
theorem vfs_access_bach_succ : ∀ (t : VT) (f : ℕ → VT), vfs t = .inr f → ∀ n, 2 ≤ n →
    ∀ π : VT, NF π → π.isPhi = true → accessSize π ≤ n →
      π.repr + 1 < t.repr → π.repr + 1 < (f n).repr := by
  intro t
  induction t using VT.ind with
  | hz => intro f h; simp [vfs_zero] at h
  | ha p r ihp ihr =>
    intro f h n hn π hπ hπφ htn hlt
    rw [vfs_add] at h
    unfold vfsAdd at h
    split at h
    · rename_i hr
      rw [repr_add, repr_of_isZ r (vfs_none r hr), add_zero] at hlt
      exact ihp f h n hn π hπ hπφ htn hlt
    · simp at h
    · rename_i g hr
      simp only [Sum.inr.injEq] at h
      subst h
      rw [repr_add] at hlt ⊢
      obtain ⟨z, hz⟩ := (principal_opow hπφ).1
      rcases lt_or_ge (π.repr + 1) p.repr with h1 | h1
      · exact h1.trans_le le_self_add
      rcases lt_or_ge p.repr π.repr with h2 | h2
      · have habs : p.repr + (π.repr + 1) = π.repr + 1 :=
          by rw [← add_assoc, hz, add_omega0_opow (hz ▸ h2)]
        have hr' : π.repr + 1 < r.repr := by
          rw [← habs] at hlt; exact (add_lt_add_iff_left _).1 hlt
        have := ihr g hr n hn π hπ hπφ htn hr'
        calc π.repr + 1 = p.repr + (π.repr + 1) := habs.symm
          _ < _ := (add_lt_add_iff_left _).2 this
      rw [← Order.succ_eq_add_one] at h1
      rcases Order.le_succ_iff_eq_or_le.1 h1 with h3 | h3
      · rw [h3, Order.succ_eq_add_one] at hlt ⊢
        have hr0 : 0 < r.repr := by
          by_contra h0
          rw [not_lt, nonpos_iff_eq_zero] at h0
          rw [h0, add_zero] at hlt
          exact hlt.false
        exact lt_add_of_pos_right _ (Bach.pos (vfs_bach r g hr) hr0 (by omega))
      · have hp : p.repr = π.repr := le_antisymm h3 h2
        rw [hp] at hlt ⊢
        have h1r : VT.one.repr < r.repr := by
          rw [repr_one']; exact (add_lt_add_iff_left _).1 hlt
        have := vfs_bach r g hr n (by omega) VT.one NF_one1 (by rw [tn_one]; omega) h1r
        rw [repr_one'] at this
        exact (add_lt_add_iff_left _).2 this
  | hp ℓ args γ _ _ =>
    intro f h n hn π hπ hπφ htn hlt
    have hπt : π.repr < (f n).repr :=
      vfs_access_bach _ f h n (by omega) π hπ htn (lt_of_le_of_lt le_self_add hlt)
    exact phi_principal_succ hπφ hn (vfs_phi_shape ℓ args γ h n (by omega)) hπt

theorem vfs_bach_succ (t : VT) (f : ℕ → VT) (hf : vfs t = .inr f) (n : ℕ) (hn : 2 ≤ n)
    (π : VT) (hπ : NF π) (hφ : π.isPhi = true) (hsize : tn π ≤ n) :
    π.repr + 1 < t.repr → π.repr + 1 < (f n).repr :=
  vfs_access_bach_succ t f hf n hn π hπ hφ ((accessSize_le_tn _).trans hsize)

/-- **Access for any value with the Bachmann property at `x`.** -/
theorem textbook_access_of (α : Ordinal.{0}) (x : ℕ) (hx : 2 ≤ x)
    (hB : ∀ (t : VT) (g : ℕ → VT), vfs t = .inr g → α < t.repr → α < (g x).repr) :
    ∀ t : VT, α ≤ t.repr → ∃ u : VT, u.repr = α ∧ fghT u x ≤ fghT t x
  | t, hle => by
    rcases hle.eq_or_lt with he | hlt
    · exact ⟨t, he.symm, le_rfl⟩
    rcases hv : vfs t with (_ | t') | g
    · rw [repr_of_isZ t (vfs_none t hv)] at hlt
      exact absurd hlt (not_lt.2 zero_le)
    · have hrep := vfs_some_repr t t' hv
      rw [hrep] at hlt
      obtain ⟨u, hu, hle'⟩ := textbook_access_of α x hx hB t' (Order.lt_add_one_iff.mp hlt)
      refine ⟨u, hu, hle'.trans ?_⟩
      rw [fghT_of_some hv]
      simpa only [Function.iterate_one] using
        textbook_iter_mono (textbook_infl t') hx (show 1 ≤ x by omega)
    · obtain ⟨u, hu, hle'⟩ := textbook_access_of α x hx hB (g x) (hB t g hv hlt).le
      exact ⟨u, hu, hle'.trans (by rw [fghT_of_inr hv])⟩
termination_by t => wv t
decreasing_by
  · exact wv_lt_of_some hv
  · exact wv_lt_of_inr t g hv x

/-- Access to `π + 1` for a principal normal form `π` of norm at most `x ≥ 2`. -/
theorem textbook_access_succ (π : VT) (hπ : NF π) (hπφ : π.isPhi = true) (x : ℕ) (hx : 2 ≤ x)
    (htn : tn π ≤ x) (t : VT) (hle : π.repr + 1 ≤ t.repr) :
    ∃ u : VT, u.repr = π.repr + 1 ∧ fghT u x ≤ fghT t x :=
  textbook_access_of _ x hx (fun t g h hlt => vfs_bach_succ t g h x hx π hπ hπφ htn hlt) t hle

end

end TreeLean
