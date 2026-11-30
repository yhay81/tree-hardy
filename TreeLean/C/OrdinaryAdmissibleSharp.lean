import TreeLean.C.OrdinaryCanonDiagonal
import TreeLean.Proof.OrdinaryAdmissibleLower
import TreeLean.Proof.TextbookNorm
import TreeLean.Proof.DescAlg

/-!
# The two extra labels for arbitrary fundamental sequences are optimal

`admissible_level_diagonal_lt` gives `f^S_{Θ_n}(n) < TREE(n+2)` for every admissible `S`.
Here one admissible `S` reaches `TREE(n+1)` at every `n ≥ 3`. It agrees with the canonical
sequences except at the single entry `Θ_n[n]`, which it sets to `δ + 1`, where `δ` is the
largest normal form below `Θ_n` of norm at most the finite-label input. Norms up to
`2^((n+2)(ts Θ_n + 1))` are admissible there, so this choice is allowed. Every controlled
descent below `Θ_n` from that input starts at or below `δ`. Three canonical iterations at `δ`
therefore pay for `TREE(n+1) = 1 + W_n(1)`.

So the least shift `c` for which `f^S_{Θ_n}(n) < TREE(n+c)` holds for every admissible `S` and
every `n` is exactly two. In terms of the maximum `M(n)` over admissible assignments:
`TREE(n+1) ≤ M(n) < TREE(n+2)` for `n ≥ 3`. The minimum is `n+1`, attained by the assignment
that sends every limit to `0`.
-/

namespace TreeLean.OrdinaryDiagonal
open Ordinal C.FiniteLabel

/-! ## Successors of normal forms -/

/-- Every normal form has a normal-form successor whose final summand is `1`. -/
theorem nf_succ_exists : ∀ u : VT, NF u → ∃ v : VT, NF v ∧ v.repr = u.repr + 1 ∧
    ts v = ts u + 2 ∧ v.isZ = false ∧ v.lastS.isOne = true ∧ v.predT = u ∧
      v.lead.repr ≤ max u.lead.repr 1 := by
  intro u
  induction u using VT.ind with
  | hz =>
    intro _
    refine ⟨VT.one, NF_one1, by rw [repr_one1, repr_zero, zero_add], ?_, rfl, rfl, rfl, ?_⟩
    · rw [ts_one]; simp [ts]
    · show VT.one.repr ≤ _
      rw [repr_one1]; exact le_max_right _ _
  | ha p r _ ihr =>
    intro hu
    obtain ⟨hpφ, hp, hr, hr0, hlead⟩ := (NF_add_iff p r).1 hu
    obtain ⟨v, hv, hvr, hvt, hvz, hvl, hvp, hvlead⟩ := ihr hr
    have hp1 : 1 ≤ p.repr := by
      cases p with
      | phi ℓ A γ => exact Order.one_le_iff_pos.mpr (repr_phi_pos ℓ A γ)
      | _ => simp [VT.isPhi] at hpφ
    have hv0 : v ≠ VT.zero := by rintro rfl; simp [VT.isZ] at hvz
    have hvone : v.isOne = false := by
      cases h : v.isOne
      · rfl
      · exfalso
        have hr1 : (1 : Ordinal.{0}) ≤ r.repr := Order.one_le_iff_pos.mpr (NF_repr_pos hr hr0)
        have h1 : (1 : Ordinal.{0}) < r.repr + 1 := Order.lt_add_one_iff.mpr hr1
        rw [← hvr, isOne_eq h, repr_one1] at h1
        exact lt_irrefl _ h1
    refine ⟨VT.add p v, (NF_add_iff p v).2 ⟨hpφ, hp, hv, hv0, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hvlead.trans (max_le hlead hp1)
    · rw [repr_add, repr_add, hvr, add_assoc]
    · rw [ts_add, ts_add, hvt]; omega
    · simp [VT.isZ, hvz]
    · rw [lastS_add]; exact hvl
    · rw [predT_add, if_neg (by simp [hvone]), hvp]
    · rw [lead_add, lead_add]; exact le_max_left _ _
  | hp ℓ A γ _ _ =>
    intro hu
    refine ⟨VT.add (VT.phi ℓ A γ) VT.one,
      (NF_add_iff _ _).2 ⟨rfl, hu, NF_one1, by simp [VT.one], ?_⟩,
      by rw [repr_add, repr_one1], by rw [ts_add, ts_one], by simp [VT.isZ], rfl, ?_, ?_⟩
    · show VT.one.repr ≤ _
      rw [repr_one1]; exact Order.one_le_iff_pos.mpr (repr_phi_pos ℓ A γ)
    · rw [predT_add]; exact if_pos rfl
    · rw [lead_add]
      show (VT.phi ℓ A γ).repr ≤ max (VT.phi ℓ A γ).repr 1
      exact le_max_left _ _

/-! ## Assignments that agree below a bound -/

theorem fghS_lim_none (S : VT → ℕ → VT) {t : VT} (h0 : t.isZ = false)
    (h : t.lastS.isOne = false) (n : ℕ) (hlt : ¬ (S t n).repr < t.repr) :
    fghS S t n = n + 1 := by
  rw [fghS, if_neg (by simp [h0]), if_neg (by simp [h])]
  simp only [dif_neg hlt]

/-- The hierarchy below `β` depends only on the assignment below `β`. -/
theorem fghS_congr (S S' : VT → ℕ → VT) (β : Ordinal.{0})
    (hSS : ∀ u : VT, u.repr < β → S u = S' u) :
    ∀ t : VT, t.repr < β → fghS S t = fghS S' t := by
  suffices h : ∀ o : Ordinal.{0}, ∀ t : VT, t.repr = o → t.repr < β → fghS S t = fghS S' t from
    fun t => h _ t rfl
  intro o
  induction o using WellFoundedLT.induction with
  | _ o ih =>
  intro t ho htβ
  subst ho
  funext n
  by_cases h0 : t.isZ = true
  · rw [fghS_zero S h0, fghS_zero S' h0]
  have h0' : t.isZ = false := by simpa using h0
  by_cases h1 : t.lastS.isOne = true
  · rw [fghS_succ S h0' h1, fghS_succ S' h0' h1,
      ih _ (predT_lt h1) _ rfl ((predT_lt h1).trans htβ)]
  have h1' : t.lastS.isOne = false := by simpa using h1
  have hS : S t = S' t := hSS t htβ
  by_cases hlt : (S t n).repr < t.repr
  · rw [fghS_lim S h0' h1' n hlt]
    rw [hS] at hlt ⊢
    rw [fghS_lim S' h0' h1' n hlt, ih _ hlt _ rfl (hlt.trans htβ)]
  · rw [fghS_lim_none S h0' h1' n hlt]
    rw [hS] at hlt
    rw [fghS_lim_none S' h0' h1' n hlt]

/-! ## Canonical growth at any value from two on -/

theorem canonical_ge_two_from_two (t : VT) (ht : NF t) (h2 : 2 ≤ t.repr) (x : ℕ) (hx : 2 ≤ x) :
    2^x * x ≤ fghS canFS t x := by
  let two := VT.add VT.one VT.one
  have hnf : NF two := (NF_add_iff ..).mpr ⟨rfl, NF_one1, NF_one1, by simp [VT.one], le_rfl⟩
  have hrepr : two.repr = 2 := by simp [two, repr_add, repr_one1, one_add_one_eq_two]
  have hsize : ts two = 4 := by simp [two, ts_add, ts_one]
  have hwv : wv two = 2 := by
    change S (ex (VT.add VT.one VT.one)) = 2
    rw [ex_add, ex_one, S_append_zero, S_singleton, opow_zero, one_add_one_eq_two]
  have hfinite : fghS canFS two = fgh 2 := (fin_NF canFS 0 2 two hnf hwv).2
  have room (u : VT) (hu : NF u) (h : two.repr < u.repr) : ts two ≤ ts u + x := by
    have hne : u ≠ VT.zero := by rintro rfl; simp [hrepr, repr_zero] at h
    have htwo := two_le_ts u (NF_ne_zero_isZ hu hne)
    omega
  have hle : two.repr ≤ t.repr := by rw [hrepr]; exact h2
  have access := canonical_access two hnf x (by omega) room _ ht hle
  rwa [hfinite, fgh_two] at access

theorem canonical_ge_two_of (t : VT) (ht : NF t) (h2 : 2 ≤ t.repr) (x : ℕ) (hx : 3 ≤ x) :
    2^x * x ≤ fghS canFS t x :=
  canonical_ge_two_from_two t ht h2 x (by omega)

theorem canonical_twice_of (t : VT) (ht : NF t) (h2 : 2 ≤ t.repr) (x : ℕ) (hx : 3 ≤ x) :
    12*(x+3)+518001 ≤ fghS canFS t (fghS canFS t x) := by
  let f := fghS canFS t
  have h1 := canonical_ge_two_of t ht h2 x hx
  change 2^x*x ≤ f x at h1
  have h8 : 8 ≤ 2^x := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hx
  have hx8 := (Nat.mul_le_mul_right x h8).trans h1
  have h2' := canonical_ge_two_of t ht h2 (f x) (by omega)
  change 2^(f x)*(f x) ≤ f (f x) at h2'
  have h16 : 2^16 ≤ 2^(f x) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbig := (Nat.mul_le_mul_right (f x) h16).trans h2'
  change _ ≤ f (f x)
  omega

/-! ## The optimal assignment -/

theorem levelIndex_omega_le (k : ℕ) : ω ≤ (levelIndex (k+1)).repr := by
  rw [levelIndex_repr]
  exact (left_le_opow _ (nf_levelBase (k+1)).2).trans_eq (levelBase_eps k 0)

open Classical in
/-- **One admissible assignment reaches one more label.** For every `n ≥ 3` some admissible
`S` satisfies `TREE(n+1) ≤ f^S_{Θ_n}(n)`. -/
theorem exists_admissible_ge_treeNumber_succ {k : ℕ} (hk : 2 ≤ k) :
    ∃ S : VT → ℕ → VT, AdmissibleFS S ∧
      treeNumber (k+2) ≤ fghS S (levelIndex (k+1)) (k+1) := by
  let n := k+1
  let Θ := levelIndex n
  obtain ⟨A, hAdef⟩ : ∃ A, A = 12*(k+4)+518000 := ⟨_, rfl⟩
  have hω : ω ≤ Θ.repr := levelIndex_omega_le k
  have hΘpos : 0 < Θ.repr := lt_of_lt_of_le omega0_pos hω
  have hΘlimit : Order.IsSuccLimit Θ.repr := isSuccLimit_of_omega_le rfl hω
  let δ := predTm A Θ.repr
  obtain ⟨hδ, hδts, hδlt, hδmax⟩ := predTm_spec hΘpos A
  obtain ⟨s, hs, hsr, hsts, hsz, hsl, hsp, -⟩ := nf_succ_exists δ hδ
  have hslt : s.repr < Θ.repr := by
    rw [hsr, ← Order.succ_eq_add_one]
    exact hΘlimit.succ_lt hδlt
  let S : VT → ℕ → VT := fun t m => if t = Θ ∧ m = n then s else canFS t m
  have hagree : ∀ u : VT, u.repr < Θ.repr → S u = canFS u := by
    intro u hu
    funext m
    have hne : u ≠ Θ := by rintro rfl; exact lt_irrefl _ hu
    simp [S, hne]
  have hSadm : AdmissibleFS S := by
    intro t ht m
    by_cases h : t = Θ ∧ m = n
    · obtain ⟨rfl, rfl⟩ := h
      have hSv : S Θ n = s := by simp [S]
      rw [hSv]
      refine ⟨hs, hslt, ?_⟩
      rw [hsts, show ts Θ = 2*(k+1+1) from levelIndex_norm (k+1)]
      show ts δ + 2 ≤ 2^((k+1+2)*(2*(k+1+1)+1))
      have h1 : k < 2^k := Nat.lt_two_pow_self
      have h2 : 2^(k+20) ≤ 2^((k+1+2)*(2*(k+1+1)+1)) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have h3 : 2^(k+20) = 2^k * 1048576 := by rw [pow_add]; norm_num
      have hδA : ts δ ≤ 12*(k+4)+518000 := hAdef ▸ hδts
      omega
    · have hSv : S t m = canFS t m := by simp [S, h]
      rw [hSv]
      exact admissible_canFS t ht m
  refine ⟨S, hSadm, ?_⟩
  have hSΘ : S Θ n = s := by simp [S]
  have hΘz : Θ.isZ = false := rfl
  have hΘl : Θ.lastS.isOne = false := rfl
  change treeNumber (k+2) ≤ fghS S Θ n
  rw [fghS_lim S hΘz hΘl n (by rw [hSΘ]; exact hslt), hSΘ,
    fghS_congr S canFS Θ.repr hagree s hslt]
  -- the canonical hierarchy at `δ + 1`
  let f := fghS canFS δ
  have he : fghS canFS s n = f^[n] n := by rw [fghS_succ canFS hsz hsl, hsp]
  -- `δ` is at least two
  let two := VT.add VT.one VT.one
  have hnf2 : NF two := (NF_add_iff ..).mpr ⟨rfl, NF_one1, NF_one1, by simp [VT.one], le_rfl⟩
  have hrepr2 : two.repr = 2 := by simp [two, repr_add, repr_one1, one_add_one_eq_two]
  have hsize2 : ts two = 4 := by simp [two, ts_add, ts_one]
  have hδ2 : 2 ≤ δ.repr := by
    have := hδmax two hnf2 (by rw [hsize2]; omega)
      (by rw [hrepr2]; exact (natCast_lt_omega0 2).trans_le hω)
    rwa [hrepr2] at this
  have hn3 : 3 ≤ n := by dsimp [n]; omega
  let y := f (f n)
  have hy : A + 1 ≤ y := by
    have := canonical_twice_of δ hδ hδ2 n hn3
    exact (by dsimp only [n]; omega : A + 1 ≤ 12*(n+3)+518001).trans this
  have hy2 : 2 ≤ y := by omega
  -- the finite-label upper bound below `Θ_n`
  obtain ⟨m, hm, _, hup⟩ := weak_tree_sandwich k 1
  have hmax : maxLength (k+1) 1 = m := hm.csSup_eq
  have hA : m ≤ Gc 7 A 0 Θ.repr := by
    rw [show 2*(k+4)*1+(10*(k+4)+518000) = A by omega] at hup
    change m ≤ Gc 7 A 0 (levelBase (k+1) 0) at hup
    show m ≤ Gc 7 A 0 (levelIndex (k+1)).repr
    rw [levelIndex_repr]; exact hup
  have hstep : Gc 7 A 0 Θ.repr = 1 + Gc 7 A 1 δ.repr := by
    rw [Gc, dif_neg hΘpos.ne', Nat.zero_div, Nat.add_zero, Nat.add_zero]
  have hshift : Gc 7 A 1 δ.repr ≤ Gc 7 (A+1) 0 δ.repr := by
    obtain ⟨l, hl, hb, hlen⟩ := Gc_witness 7 A 1 δ.repr
    rw [← hlen]
    exact Gc_ge_of_ctrlFrom
      ⟨fun j hj => ⟨(hl.1 j hj).1, (hl.1 j hj).2.trans (by omega)⟩, hl.2⟩ hb
  have hc := canonical_Gc_le δ hδ y hy2
  have hl : m ≤ 1 + Gc 7 y 0 δ.repr :=
    hA.trans (by rw [hstep]; exact Nat.add_le_add_left (hshift.trans (Gc_mono_x 7 0 hy _)) 1)
  have hthree : 1 + m ≤ f^[3] n := by
    change 1 + m ≤ fghS canFS δ y
    have h1 : 1 + m ≤ y + Gc 7 y 0 δ.repr := by
      have := Nat.add_le_add_left hl 1
      exact this.trans (Nat.add_le_add_right ((by decide : 2 ≤ 2).trans hy2) _ |>.trans' (by omega))
    exact h1.trans hc
  rw [he, treeNumber_succ, hmax]
  exact hthree.trans (canonical_iter_mono (canonical_infl δ hδ) (by omega) hn3)

/-! ## Maximum and minimum over admissible assignments -/

/-- The largest value of `f^S_{Θ_n}(n)` over admissible assignments `S`. -/
noncomputable def maxAdmissibleDiagonal (n : ℕ) : ℕ :=
  sSup {v | ∃ S : VT → ℕ → VT, AdmissibleFS S ∧ fghS S (levelIndex n) n = v}

theorem maxAdmissibleDiagonal_spec (n : ℕ) :
    (∃ S : VT → ℕ → VT, AdmissibleFS S ∧ fghS S (levelIndex n) n = maxAdmissibleDiagonal n) ∧
      (∀ S : VT → ℕ → VT, AdmissibleFS S → fghS S (levelIndex n) n ≤ maxAdmissibleDiagonal n) ∧
      maxAdmissibleDiagonal n < treeNumber (n+2) := by
  let V := {v | ∃ S : VT → ℕ → VT, AdmissibleFS S ∧ fghS S (levelIndex n) n = v}
  have hne : V.Nonempty := ⟨_, canFS, admissible_canFS, rfl⟩
  have hbdd : BddAbove V := ⟨treeNumber (n+2), by
    rintro v ⟨S, hS, rfl⟩
    exact (admissible_level_diagonal_lt S hS n _ (treeNumber_spec _)).le⟩
  obtain ⟨S, hS, hSv⟩ := Nat.sSup_mem hne hbdd
  refine ⟨⟨S, hS, hSv⟩, fun S' hS' => le_csSup hbdd ⟨S', hS', rfl⟩, ?_⟩
  change sSup V < _
  rw [← hSv]
  exact admissible_level_diagonal_lt S hS n _ (treeNumber_spec _)

/-- **The maximum over admissible assignments lies between one and two extra labels.** -/
theorem treeNumber_succ_le_maxAdmissible {n : ℕ} (hn : 3 ≤ n) :
    treeNumber (n+1) ≤ maxAdmissibleDiagonal n ∧ maxAdmissibleDiagonal n < treeNumber (n+2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  obtain ⟨S, hS, hge⟩ := exists_admissible_ge_treeNumber_succ (k := k) (by omega)
  exact ⟨hge.trans ((maxAdmissibleDiagonal_spec (k+1)).2.1 S hS),
    (maxAdmissibleDiagonal_spec (k+1)).2.2⟩

/-- **The minimum is trivial.** Sending every limit to `0` is admissible and gives `n+1`. -/
theorem zeroFS_admissible : AdmissibleFS (fun _ _ => VT.zero) := by
  intro t ht n
  refine ⟨NF_zero, ?_, by simp [ts]⟩
  rw [repr_zero]
  exact NF_repr_pos ht.1 (by rintro rfl; exact absurd ht.2.1 (by simp [VT.isZ]))

theorem fghS_zeroFS_level (k : ℕ) :
    fghS (fun _ _ => VT.zero) (levelIndex (k+1)) (k+1) = k+2 := by
  have hpos : (VT.zero).repr < (levelIndex (k+1)).repr := by
    rw [repr_zero]; exact lt_of_lt_of_le omega0_pos (levelIndex_omega_le k)
  rw [fghS_lim _ rfl rfl (k+1) hpos, fghS_zero _ rfl]

end TreeLean.OrdinaryDiagonal
