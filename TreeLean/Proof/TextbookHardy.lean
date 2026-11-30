import TreeLean.Proof.TextbookBachmann
import TreeLean.Proof.VTFacts
import TreeLean.Proof.GreedyDesc
import TreeLean.Proof.GreedyC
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

end

end TreeLean
