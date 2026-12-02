import TreeLean.C.OrdinaryGrowth
import TreeLean.Proof.PublishedHardyStartup
import TreeLean.Proof.PublishedHardyFirstMember
import TreeLean.Proof.PublishedHardyInterval
import TreeLean.Proof.RegularDescentHardy

/-! Numerical bounds on the least input for the concrete endpoint hierarchy,
together with ordinal minimality of `Λ` under arbitrary finite-FGH input shifts. -/

namespace TreeLean.FDW
open Ordinal Order Theta OrdinaryDiagonal PublishedHardy Codes
noncomputable section

/-- Two additional labels suffice at every input, including zero and one. -/
theorem hardy_lt_TREE_add_two (i : ℕ) : hardy buchholzSteps limitOrdinal i < treeNumber (i+2) := by
  match i with
  | 0 => simp only [Nat.zero_add,hardy_endpoint_zero,treeNumber_two]; decide
  | 1 =>
    rw [hardy_endpoint_one]
    exact (by decide : 2 < 3).trans_le (treeNumber_two ▸ treeNumber_le_succ 2)
  | k+2 => exact Startup.lower _ (by omega)

/-- The concrete lower bound starts exactly at two, using natural subtraction. -/
theorem hardy_lower_iff (n : ℕ) :
    hardy buchholzSteps limitOrdinal (n-2) < treeNumber n ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra! small
    interval_cases n <;> simp_all [hardy_endpoint_zero,treeNumber_zero,treeNumber_one]
  · intro h
    simpa only [Nat.sub_add_cancel h] using hardy_lt_TREE_add_two (n-2)

/-- For n at least two, the least input reaching `TREE(n)` is at least `n - 1`,
and equals `n - 1` whenever `H_Λ(n - 1)` already covers `TREE(n)`. -/
theorem least_hardy_pred_iff {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {i | treeNumber n ≤ hardy buchholzSteps limitOrdinal i} (n-1) ↔
      treeNumber n ≤ hardy buchholzSteps limitOrdinal (n-1) := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun i hi => ?_⟩⟩
  by_contra! small
  exact (hardy_lt_TREE_add_two i).not_ge
    ((treeNumber_strictMono.monotone (by omega : i+2 ≤ n)).trans hi)

private theorem fgh_mono_level {i j z : ℕ} (hij : i ≤ j) (hz : 2 ≤ z) : fgh i z ≤ fgh j z := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [fgh_succ]
    simpa only [Function.iterate_one] using iter_mono (fgh_infl m) hz (by omega : 1 ≤ z)

private theorem iter_fgh_add (D : ℕ) : ∀ m {z : ℕ}, 2 ≤ z → z + m ≤ (fgh D)^[m] z
  | 0, _, _ => le_rfl
  | m + 1, z, hz => by
    have ih := iter_fgh_add D m hz
    rw [Function.iterate_succ_apply']
    have hstep := fgh_infl D ((fgh D)^[m] z) (by omega)
    omega

private theorem termValue_lift_numeral : ∀ m, termValue collapse (liftTerm (numeral m)) = m
  | 0 => rfl
  | m + 1 => by
    simp only [numeral, liftTerm, termValue, termValue_lift_numeral m, collapse_zero, Nat.cast_succ]

private theorem fgh_le_hardy_endpoint (m n : ℕ) (hn : 3 * m + 2 ≤ n) :
    fgh m (n + 1) ≤ hardy buchholzSteps limitOrdinal n := by
  let b := collapse (weight * (n : Ordinal.{0}))
  have hn1 : 1 ≤ n := by omega
  have he : ω ^ b = b := by
    simpa only [Nat.sub_add_cancel hn1] using collapse_level_eps (n - 1)
  have hb_top : b < limitOrdinal := collapse_level_lt_top n
  let t : Term true := liftTerm (.theta (numeral m))
  have ht_val : termValue collapse t = ω ^ (m : Ordinal.{0}) := by
    simp only [t, liftTerm, termValue, termValue_lift_numeral]; exact collapse_nat m
  have ht_lt : termValue collapse t < b := by
    rw [ht_val]
    have hω : ω < b := by simpa only [opow_one] using eps_opow_lt he (eps_one_lt he)
    exact eps_opow_lt he ((natCast_lt_omega0 m).trans hω)
  have ht_cost : PublishedHardy.cost t ≤ n := by
    rw [cost_liftTerm]; simp only [PublishedHardy.cost, cost_numeral]; omega
  obtain ⟨y, hy, hgo⟩ := hit_relative hb_top ht_lt ht_cost
  rw [ht_val] at hgo
  rw [hardy_limit _ (eps_limit top_epsilon), buchholz_top, hgo.same_output, finite_power_eval m]
  exact fgh_mono m (by omega : n + 1 ≤ y)

/-- **Ordinal minimality of `Λ`.** For every `α < Λ` and `d : ℕ`, `H_α(x) < TREE(n)`
for all sufficiently large `n` and all `x ≤ H_{ω^d}(n)`. -/
theorem below_limitOrdinal_lt_TREE {α : Ordinal.{0}} (hα : α < limitOrdinal) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ≤ hardy buchholzSteps (ω ^ (d : Ordinal.{0})) n,
      hardy buchholzSteps α x < treeNumber n := by
  obtain ⟨t₀, ht₀, hraw⟩ := exists_normal_name hα
  obtain ⟨r₀, hr₀⟩ := buchholz_cofinal le_rfl (eps_limit top_epsilon) hα
  rw [buchholz_top] at hr₀
  let s₀ := sizeOf t₀
  let D := d + 4
  refine ⟨max (r₀ + 3) (max (s₀ + 20) (3 * (D + 1) + 6)), fun n hn x hx => ?_⟩
  rw [finite_power_eval d] at hx
  let r := n - 2
  let k := max 12 (max s₀ (fgh d n))
  have hr_pos : 1 ≤ r := by omega
  have hr0_le : r₀ ≤ r := by omega
  have hα_r : α < collapse (weight * (r : Ordinal.{0})) := by
    rcases hr0_le.eq_or_lt with h | h
    · rwa [← h]
    · have hmono := buchholz_increasing le_rfl (eps_limit top_epsilon) h
      rw [buchholz_top, buchholz_top] at hmono
      exact hr₀.trans hmono
  have hfd_D : fgh d n ≤ fgh D n := fgh_mono_level (by omega) (by omega)
  have hn_lt_fD : n + 1 ≤ fgh D n := fgh_infl D n (by omega)
  have hk_le : k ≤ fgh D n := max_le (by omega) (max_le (by omega) hfd_D)
  have hk16 : k + 16 ≤ fgh D (fgh D n) := by
    have h2 : k + 16 ≤ fgh 1 (fgh D n) := by rw [fgh_one]; omega
    exact h2.trans (fgh_mono_level (by omega : 1 ≤ D) (by omega))
  have hA_le : fgh 4 (k + 16) ≤ (fgh D)^[3] n := by
    have h4 : fgh 4 (k + 16) ≤ fgh D (k + 16) := fgh_mono_level (by omega) (by omega)
    have hstep : fgh D (k + 16) ≤ fgh D (fgh D (fgh D n)) := fgh_mono D hk16
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h4.trans hstep
  have hn_iter : n ≤ (fgh D)^[3] (n - 3) := by
    have h := iter_fgh_add D 3 (z := n - 3) (by omega)
    omega
  have h3_le : (fgh D)^[3] n ≤ fgh (D + 1) (n - 3) := by
    have h6 : (fgh D)^[3] n ≤ (fgh D)^[6] (n - 3) := by
      simpa only [← Function.iterate_add_apply] using iter_mono_arg (fgh_mono D) 3 hn_iter
    rw [fgh_succ]
    exact h6.trans (iter_mono (fgh_infl D) (by omega) (by omega : 6 ≤ n - 3))
  have hopen : fgh 4 (k + 16) ≤ treeNumber r := by
    have h1 : fgh (D + 1) (n - 3) ≤ hardy buchholzSteps limitOrdinal (n - 4) := by
      simpa only [show n - 4 + 1 = n - 3 by omega] using
        fgh_le_hardy_endpoint (D + 1) (n - 4) (by omega)
    have h2 : hardy buchholzSteps limitOrdinal (n - 4) < treeNumber r := by
      simpa only [show n - 4 + 2 = r by omega] using hardy_lt_TREE_add_two (n - 4)
    exact (hA_le.trans (h3_le.trans h1)).trans h2.le
  have hres := Startup.lower_below hr_pos (le_max_left ..) hα_r ht₀ hraw
    ((le_max_left ..).trans (le_max_right ..))
    (hx.trans ((le_max_right ..).trans (le_max_right ..))) hopen
  simpa only [show r + 2 = n by omega] using hres

end
end TreeLean.FDW
