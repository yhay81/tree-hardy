import TreeLean.Proof.VTNF

/-!
# A level-free norm and the semantics of the textbook sequences

`tn` is the norm `ts` without the level term: `tn (φ^{(ℓ)}(A, γ)) = (|A|+2)(1 + Σ tn A + tn γ)`.
Every level base `f_ℓ(0)` has norm two. The semantic facts below hold for every term:
`vfs` answers `some t'` exactly at successors `t'+1`, and `inr` only at limits.
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-- The norm without levels. -/
def tn : VT → ℕ
  | VT.zero => 0
  | VT.add p r => tn p + tn r
  | VT.phi _ args γ => (args.length + 2) * (1 + (args.map tn).sum + tn γ)

theorem tn_zero : tn VT.zero = 0 := by rw [tn]

theorem tn_add (p r : VT) : tn (VT.add p r) = tn p + tn r := by rw [tn]

theorem tn_phi (ℓ : ℕ) (args : List VT) (γ : VT) :
    tn (VT.phi ℓ args γ) = (args.length + 2) * (1 + (args.map tn).sum + tn γ) := by rw [tn]

theorem tn_one : tn VT.one = 2 := by simp [VT.one, tn_phi, tn_zero]

theorem tn_le_ts : ∀ t : VT, tn t ≤ ts t := by
  intro t
  induction t using VT.ind with
  | hz => simp [tn_zero, ts]
  | ha p r ihp ihr => rw [tn_add, ts_add]; omega
  | hp ℓ args γ ih ihγ =>
    rw [tn_phi, ts_phi]
    have : (args.map tn).sum ≤ (args.map ts).sum := sum_map_le (fun a ha => ih a ha)
    exact Nat.mul_le_mul_left _ (by omega)

theorem tn_arg_lt {ℓ : ℕ} {args : List VT} {γ a : VT} (h : a ∈ args) :
    tn a < tn (VT.phi ℓ args γ) := by
  rw [tn_phi]
  have : tn a ≤ (args.map tn).sum := nat_le_sum_of_mem (List.mem_map_of_mem h)
  nlinarith

theorem tn_last_lt (ℓ : ℕ) (args : List VT) (γ : VT) : tn γ < tn (VT.phi ℓ args γ) := by
  rw [tn_phi]; nlinarith

theorem tn_length_le (ℓ : ℕ) (args : List VT) (γ : VT) :
    args.length + 2 ≤ tn (VT.phi ℓ args γ) := by
  rw [tn_phi]; nlinarith

theorem tn_phi_ge (ℓ : ℕ) (args : List VT) (γ : VT) : 2 ≤ tn (VT.phi ℓ args γ) :=
  (Nat.le_add_left 2 _).trans (tn_length_le ℓ args γ)

theorem tn_pos_of_NF {a : VT} (ha : NF a) (h0 : a ≠ VT.zero) : 2 ≤ tn a := by
  cases a with
  | zero => exact absurd rfl h0
  | add p r =>
    obtain ⟨hp, -⟩ := (NF_add_iff p r).1 ha
    cases p with
    | phi ℓ A γ => rw [tn_add]; have := tn_phi_ge ℓ A γ; omega
    | _ => simp [isPhi] at hp
  | phi ℓ A γ => exact tn_phi_ge ℓ A γ

theorem NF_eq_zero_of_tn {a : VT} (ha : NF a) (h : tn a < 2) : a = VT.zero := by
  by_contra h0; have := tn_pos_of_NF ha h0; omega

/-! ## Values of structural zeros -/

theorem repr_of_isZ : ∀ t : VT, t.isZ = true → t.repr = 0 := by
  intro t
  induction t using VT.ind with
  | hz => intro; rw [repr_zero]
  | ha p r ihp ihr =>
    intro h
    simp only [isZ, Bool.and_eq_true] at h
    rw [repr_add, ihp h.1, ihr h.2, add_zero]
  | hp => intro h; simp [isZ] at h

theorem repr_pos_of_isZ_false : ∀ t : VT, t.isZ = false → 0 < t.repr := by
  intro t
  induction t using VT.ind with
  | hz => intro h; simp [isZ] at h
  | ha p r ihp ihr =>
    intro h
    rw [repr_add]
    cases hp : p.isZ
    · exact (ihp hp).trans_le (le_add_right le_rfl)
    · have hr : r.isZ = false := by simpa [isZ, hp] using h
      rw [repr_of_isZ p hp, zero_add]; exact ihr hr
  | hp ℓ args γ _ _ => intro; exact repr_phi_pos _ _ _

theorem map_repr_of_isZ {z : List VT} (hz : ∀ x ∈ z, x.isZ = true) :
    z.map VT.repr = List.replicate z.length 0 := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun v hv => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  exact repr_of_isZ x (hz x hx)

/-- Values of principal terms with only zero arguments. -/
theorem repr_phi_zeros (ℓ : ℕ) {args : List VT} (h : ∀ a ∈ args, a.isZ = true) (γ : VT) :
    (VT.phi ℓ args γ).repr = levelBase ℓ γ.repr := by
  rw [repr_phi, map_repr_of_isZ h,
    show List.replicate args.length (0 : Ordinal.{0}) = List.replicate args.length 0 ++ [] by simp,
    Phi_replicate_zero]
  rfl

/-! ## Semantics of `vfs` -/

/-- Successors: `vfs t = some t'` only when `t = t' + 1`. -/
theorem vfs_some_repr : ∀ t t' : VT, vfs t = .inl (some t') → t.repr = t'.repr + 1 := by
  intro t
  induction t using VT.ind with
  | hz => intro t' h; simp [vfs_zero] at h
  | ha p r ihp ihr =>
    intro t' h
    rw [vfs_add] at h
    unfold vfsAdd at h
    split at h
    · rename_i hr
      have hrz := vfs_none r hr
      rw [repr_add, repr_of_isZ r hrz, add_zero]
      exact ihp t' h
    · rename_i r' hr
      simp only [Sum.inl.injEq, Option.some.injEq] at h
      subst h
      rw [repr_add, repr_add, ihr r' hr, add_assoc]
    · simp at h
  | hp ℓ args γ ih ihγ =>
    intro t' h
    rw [vfs_phi] at h
    cases hs : splitLast args with
    | none =>
      rw [hs] at h
      simp only [Option.map_none] at h
      rcases hγ : vfs γ with (_ | γ') | g <;> cases ℓ <;> simp [vfsPhi, hγ] at h
      subst h
      rw [repr_phi_zeros 0 (splitLast_none hs), repr_of_isZ γ (vfs_none γ hγ), repr_zero]
      simp [levelBase]
    | some x =>
      obtain ⟨s, β, m⟩ := x
      rw [hs] at h
      simp only [Option.map_some] at h
      rcases hγ : vfs γ with (_ | γ') | g <;> rcases hβ : vfs β with (_ | β') | fβ <;>
        simp [vfsPhi, hγ, hβ] at h

/-- A principal value with a positive level, a nonzero argument or a nonzero last argument is
at least `ω`. -/
theorem omega_le_phi (ℓ : ℕ) (args : List VT) (γ : VT)
    (h : 0 < ℓ ∨ (∃ a ∈ args, a.repr ≠ 0) ∨ γ.repr ≠ 0) : ω ≤ (VT.phi ℓ args γ).repr := by
  rw [repr_phi]
  rcases ℓ with _ | ℓ
  · by_cases ha : ∃ a ∈ args, a.repr ≠ 0
    · obtain ⟨a, ha, h0⟩ := ha
      have := Phi_fp_of_ne (nf_levelBase 0) (args.map VT.repr) γ.repr
        ⟨a.repr, List.mem_map_of_mem ha, h0⟩
      exact omega_le_of_eps this
    · push Not at ha
      have hγ : γ.repr ≠ 0 := by
        rcases h with h | h | h
        · omega
        · obtain ⟨a, ha', h0⟩ := h; exact absurd (ha a ha') h0
        · exact h
      have hL : args.map VT.repr = List.replicate args.length 0 ++ [] := by
        rw [List.append_nil, List.eq_replicate_iff]
        refine ⟨by simp, fun v hv => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        exact ha x hx
      rw [hL, Phi_replicate_zero]
      change ω ≤ ω ^ γ.repr
      exact (opow_one ω).symm.trans_le
        (opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hγ)))
  · obtain ⟨y, hy⟩ := Phi_mem_range (args.map VT.repr) (nf_levelBase (ℓ + 1)) γ.repr
    rw [← hy]
    exact omega_le_of_eps (levelBase_eps ℓ y)

theorem isSuccLimit_of_omega_le {t : VT} (ht : t.isPhi = true) (h : ω ≤ t.repr) :
    Order.IsSuccLimit t.repr := by
  obtain ⟨z, hz⟩ := (principal_opow ht).1
  rw [hz] at h ⊢
  refine isSuccLimit_opow_left isSuccLimit_omega0 ?_
  rintro rfl
  simp at h
  exact absurd h (not_le.2 one_lt_omega0)

/-- Limits: `vfs t = inr f` only when the value of `t` is a limit ordinal. -/
theorem vfs_inr_limit : ∀ (t : VT) (f : ℕ → VT), vfs t = .inr f → Order.IsSuccLimit t.repr := by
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
      rw [repr_add]
      exact isSuccLimit_add _ (ihr g hr)
  | hp ℓ args γ ih ihγ =>
    intro f h
    refine isSuccLimit_of_omega_le rfl (omega_le_phi ℓ args γ ?_)
    have hγ0 : ∀ γ', vfs γ = .inl (some γ') → γ.repr ≠ 0 := fun γ' h' => by
      rw [vfs_some_repr γ γ' h']; exact (Order.lt_add_one_iff.2 zero_le).ne'
    have hγ1 : ∀ g, vfs γ = .inr g → γ.repr ≠ 0 := fun g h' => (ihγ g h').ne_bot
    rw [vfs_phi] at h
    cases hs : splitLast args with
    | none =>
      rw [hs] at h
      simp only [Option.map_none] at h
      rcases hγ : vfs γ with (_ | γ') | g <;> cases ℓ <;> simp [vfsPhi, hγ] at h
      all_goals first
        | exact Or.inl (Nat.succ_pos _)
        | exact Or.inr (Or.inr (hγ0 _ hγ))
        | exact Or.inr (Or.inr (hγ1 _ hγ))
    | some x =>
      obtain ⟨s, β, m⟩ := x
      obtain ⟨z, hargs, -, -, hβ⟩ := splitLast_some hs
      exact Or.inr (Or.inl ⟨β, by rw [hargs]; simp, (repr_pos_of_isZ_false β hβ).ne'⟩)

theorem vfs_inr_pos {t : VT} {f : ℕ → VT} (h : vfs t = .inr f) : 0 < t.repr :=
  (vfs_inr_limit t f h).bot_lt

end

end TreeLean
