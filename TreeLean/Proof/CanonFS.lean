import TreeLean.Proof.TREEM5
import Mathlib.Data.Finset.Max

/-!
# M5: the canonical fundamental sequences are admissible

`canFS t n` is the largest normal form below `t` of norm `≤ ts t + n` (`Spec/FinVeblenNF.lean`).

* There are finitely many terms of each `sizeOf` (`finite_size`), and a normal form has
  `sizeOf ≤ 3·ts + 1` (`sizeOf_le_ts`), so there are finitely many normal forms of bounded norm.
  Hence the largest element exists below every nonzero `t` (`canFS_spec`).
* `canFS` is admissible (`admissible_canFS`). It is nondecreasing in `n` and cofinal among the
  normal forms below `t` (`canFS_mono`, `canFS_cofinal`).
* So `TREE(n + c) ≥ f^{can}_t(n)` (`TREE_dominates_canFS`).
-/

open Ordinal

namespace TreeLean

open VT

noncomputable section

/-! ## Finiteness -/

theorem finite_size : ∀ k : ℕ,
    {u : VT | sizeOf u ≤ k}.Finite ∧ {A : List VT | sizeOf A ≤ k}.Finite
  | 0 => by
    refine ⟨Set.finite_empty.subset ?_, Set.finite_empty.subset ?_⟩
    · intro u hu
      simp only [Set.mem_setOf_eq] at hu
      cases u <;> simp at hu
    · intro A hA
      simp only [Set.mem_setOf_eq] at hA
      cases A <;> simp at hA
  | k + 1 => by
    obtain ⟨hT, hL⟩ := finite_size k
    refine ⟨?_, ?_⟩
    · refine (((Set.finite_singleton VT.zero).union ((hT.prod hT).image
        (fun x : VT × VT => VT.add x.1 x.2))).union (((Set.finite_le_nat k).prod (hL.prod hT)).image
        (fun x : ℕ × List VT × VT => VT.phi x.1 x.2.1 x.2.2))).subset ?_
      intro u hu
      simp only [Set.mem_setOf_eq] at hu
      cases u with
      | zero => exact Or.inl (Or.inl rfl)
      | add p r =>
        simp only [VT.add.sizeOf_spec] at hu
        exact Or.inl (Or.inr ⟨(p, r), ⟨by simp; omega, by simp; omega⟩, rfl⟩)
      | phi ℓ A γ =>
        simp only [VT.phi.sizeOf_spec] at hu
        refine Or.inr ⟨(ℓ, A, γ), ⟨?_, ?_, ?_⟩, rfl⟩
        · simp only [Set.mem_setOf_eq]; have : sizeOf ℓ = ℓ := rfl; omega
        · simp only [Set.mem_setOf_eq]; omega
        · simp only [Set.mem_setOf_eq]; omega
    · refine ((Set.finite_singleton ([] : List VT)).union ((hT.prod hL).image
        (fun x : VT × List VT => x.1 :: x.2))).subset ?_
      intro A hA
      simp only [Set.mem_setOf_eq] at hA
      cases A with
      | nil => exact Or.inl rfl
      | cons a A =>
        simp only [List.cons.sizeOf_spec] at hA
        exact Or.inr ⟨(a, A), ⟨by simp; omega, by simp; omega⟩, rfl⟩

theorem sizeOf_list (A : List VT) : sizeOf A = 1 + A.length + (A.map sizeOf).sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.cons.sizeOf_spec, ih, List.length_cons, List.map_cons,
      List.sum_cons]; ring

theorem sum_map_affine : ∀ A : List VT,
    (A.map (fun a => 3 * ts a + 1)).sum = 3 * (A.map ts).sum + A.length
  | [] => by simp
  | a :: A => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_affine A]; ring

/-- Normal forms are small compared with their norm. -/
theorem sizeOf_le_ts : ∀ u : VT, NF u → u = VT.zero ∨ sizeOf u + 1 ≤ 3 * ts u := by
  intro u
  induction u using VT.ind with
  | hz => intro _; exact Or.inl rfl
  | ha p r ihp ihr =>
    intro h
    obtain ⟨hpφ, hpn, hrn, hr0, -⟩ := (NF_add_iff p r).1 h
    right
    have hp0 : p ≠ VT.zero := by rintro rfl; simp [isPhi] at hpφ
    have h1 := (ihp hpn).resolve_left hp0
    have h2 := (ihr hrn).resolve_left hr0
    rw [VT.add.sizeOf_spec, ts_add]; omega
  | hp ℓ A γ iha ihγ =>
    intro h
    obtain ⟨hargs, hγn, -, -⟩ := (NF_phi_iff ℓ A γ).1 h
    right
    have hA : ∀ a ∈ A, sizeOf a ≤ 3 * ts a + 1 := fun a ha => by
      rcases iha a ha (hargs a ha).1 with rfl | h'
      · simp
      · omega
    have hγ : sizeOf γ ≤ 3 * ts γ + 1 := by
      rcases ihγ hγn with rfl | h'
      · simp
      · omega
    have hsum : (A.map sizeOf).sum ≤ (A.map (fun a => 3 * ts a + 1)).sum := sum_map_le hA
    have hsum' := sum_map_affine A
    rw [VT.phi.sizeOf_spec, sizeOf_list, ts_phi]
    have : sizeOf ℓ = ℓ := rfl
    nlinarith

theorem finite_NF_ts (k : ℕ) : {u : VT | NF u ∧ ts u ≤ k}.Finite := by
  refine (finite_size (3 * k + 1)).1.subset ?_
  intro u ⟨hu, hk⟩
  simp only [Set.mem_setOf_eq]
  rcases sizeOf_le_ts u hu with rfl | h
  · simp
  · omega

/-! ## The canonical sequences -/

/-- The candidates for `t[n]`. -/
def cands (t : VT) (n : ℕ) : Set VT := {u | NF u ∧ ts u ≤ ts t + n ∧ u.repr < t.repr}

theorem canFS_exists {t : VT} (ht : 0 < t.repr) (n : ℕ) :
    ∃ u, NF u ∧ ts u ≤ ts t + n ∧ u.repr < t.repr ∧
      ∀ v, NF v → ts v ≤ ts t + n → v.repr < t.repr → v.repr ≤ u.repr := by
  have hfin : (cands t n).Finite :=
    (finite_NF_ts (ts t + n)).subset (fun u hu => ⟨hu.1, hu.2.1⟩)
  have hne : (cands t n).Nonempty :=
    ⟨VT.zero, NF_zero, by rw [ts]; omega, by rw [repr_zero]; exact ht⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image hfin.toFinset VT.repr
    ((Set.Finite.toFinset_nonempty hfin).2 hne)
  rw [Set.Finite.mem_toFinset] at hu
  obtain ⟨hu1, hu2, hu3⟩ := hu
  exact ⟨u, hu1, hu2, hu3, fun v hv1 hv2 hv3 =>
    hmax v ((Set.Finite.mem_toFinset hfin).2 ⟨hv1, hv2, hv3⟩)⟩

theorem canFS_spec {t : VT} (ht : 0 < t.repr) (n : ℕ) :
    NF (canFS t n) ∧ ts (canFS t n) ≤ ts t + n ∧ (canFS t n).repr < t.repr ∧
      ∀ v, NF v → ts v ≤ ts t + n → v.repr < t.repr → v.repr ≤ (canFS t n).repr :=
  Classical.epsilon_spec (canFS_exists ht n)

/-- **The canonical sequences are admissible.** -/
theorem admissible_canFS : AdmissibleFS canFS := by
  intro t ht n
  have hpos : 0 < t.repr :=
    NF_repr_pos ht.1 (fun h => by rw [h] at ht; exact absurd ht.2.1 (by simp [isZ]))
  obtain ⟨h1, h2, h3, -⟩ := canFS_spec hpos n
  refine ⟨h1, h3, h2.trans ?_⟩
  calc ts t + n ≤ 2 ^ (ts t + n) := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ ((n + 2) * (ts t + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- The canonical sequence is the largest admissible choice of norm `≤ ts t + n`. -/
theorem canFS_max {t v : VT} (ht : 0 < t.repr) (n : ℕ) (hv : NF v) (hts : ts v ≤ ts t + n)
    (hlt : v.repr < t.repr) : v.repr ≤ (canFS t n).repr :=
  (canFS_spec ht n).2.2.2 v hv hts hlt

theorem canFS_mono {t : VT} (ht : 0 < t.repr) {n m : ℕ} (h : n ≤ m) :
    (canFS t n).repr ≤ (canFS t m).repr := by
  obtain ⟨h1, h2, h3, -⟩ := canFS_spec ht n
  exact canFS_max ht m h1 (by omega) h3

/-- **Cofinal among the normal forms below `t`.** -/
theorem canFS_cofinal {t v : VT} (ht : 0 < t.repr) (hv : NF v) (hlt : v.repr < t.repr) :
    ∃ n, v.repr ≤ (canFS t n).repr :=
  ⟨ts v, canFS_max ht (ts v) hv (by omega) hlt⟩

/-- **`TREE` dominates the canonical hierarchy below `ϑ(Ω^ω ω)`.** -/
theorem TREE_dominates_canFS (t : VT) (ht : NF t) :
    ∃ c, ∀ n, ∃ seq : List (T (Fin (n + c))), Bad seq ∧ fghS canFS t n ≤ seq.length := by
  obtain ⟨c, hc⟩ := TREE_dominates_anyFS t ht
  exact ⟨c, hc canFS admissible_canFS⟩

end

end TreeLean
