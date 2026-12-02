import TreeLean.Spec

/-! # Hardy evaluation with a stationary clock at limits

The recursion is equation (2.1) of the paper:
* `H_0(n) = n`,
* `H_{α+1}(n) = H_α(n + 1)`,
* `H_λ(n) = H_{λ{n}}(n)` at limits `λ`.
-/

namespace TreeLean.FDW
open Ordinal Order

@[simp] theorem hardy_zero (s : LimitSteps) (n : ℕ) : hardy s 0 n = n := by
  simp [hardy]

theorem hardy_succ (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) :
    hardy s (a+1) n = hardy s a (n+1) := by simp [hardy]

theorem hardy_limit (s : LimitSteps) {a : Ordinal.{0}} (ha : IsSuccLimit a) (n : ℕ) :
    hardy s a n = hardy s (s.bracket a n) n := by
  simp [hardy, ha]

theorem le_hardy (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) : n ≤ hardy s a n := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simp
  | add_one a ih => rw [hardy_succ]; exact (Nat.le_succ n).trans (ih _)
  | limit a ha ih => rw [hardy_limit s ha]; exact ih _ (s.lt _ ha _) _

/-! ## Finite fast-growing hierarchy `fgh k = H_{ω^k}` -/

theorem fgh_zero (n : ℕ) : fgh 0 n = n + 1 := rfl

theorem fgh_succ (k n : ℕ) : fgh (k + 1) n = (fgh k)^[n] n := rfl

theorem fgh_one (n : ℕ) : fgh 1 n = 2 * n := by
  have aux : ∀ k m, (fgh 0)^[k] m = m + k := by
    intro k; induction k with
    | zero => intro m; rfl
    | succ k ih => intro m; rw [Function.iterate_succ_apply', ih, fgh]; omega
  rw [fgh, aux]; omega

theorem fgh_two (n : ℕ) : fgh 2 n = 2 ^ n * n := by
  have aux : ∀ k m, (fgh 1)^[k] m = 2 ^ k * m := by
    intro k; induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply', ih, fgh_one, Nat.pow_succ']
      rw [Nat.mul_assoc]
  exact aux n n

theorem iter_mono {f : ℕ → ℕ} {a : ℕ} (hf : ∀ z, a ≤ z → z + 1 ≤ f z)
    {x : ℕ} (hx : a ≤ x) {i j : ℕ} (hij : i ≤ j) : f^[i] x ≤ f^[j] x := by
  have hge : ∀ k, a ≤ f^[k] x := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := hf _ ih; omega
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    have := hf _ (hge m); omega

theorem iter_mono_arg {f : ℕ → ℕ} (hf : Monotone f) (k : ℕ) {x y : ℕ} (h : x ≤ y) :
    f^[k] x ≤ f^[k] y := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hf ih

theorem fgh_two_infl {z : ℕ} (hz : 2 ≤ z) : z + 1 ≤ fgh 2 z := by
  rw [fgh_two]
  have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) hz)
  omega

theorem fgh_mono : ∀ k, Monotone (fgh k)
  | 0 => fun _ _ h => Nat.add_le_add_right h 1
  | 1 => fun _ _ h => by rw [fgh_one, fgh_one]; omega
  | 2 => fun _ _ h => by
    rw [fgh_two, fgh_two]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) h
  | k + 3 => fun x y hxy => by
    have hinfl : ∀ m z, 2 ≤ z → z + 1 ≤ fgh (m + 2) z := by
      intro m
      induction m with
      | zero => exact fun _ hz => fgh_two_infl hz
      | succ m ih =>
        intro z hz
        rw [fgh_succ]
        have h1 : (fgh (m + 2))^[1] z ≤ (fgh (m + 2))^[z] z :=
          iter_mono ih hz (by omega)
        have h2 := ih z hz
        simpa only [Function.iterate_one] using h2.trans h1
    have hmono := fgh_mono (k + 2)
    have h1 : (fgh (k + 2))^[x] x ≤ (fgh (k + 2))^[x] y := iter_mono_arg hmono x hxy
    cases y with
    | zero =>
      obtain rfl : x = 0 := by omega
      exact le_rfl
    | succ y' =>
      cases y' with
      | zero =>
        cases x with
        | zero =>
          simp only [fgh_succ, Function.iterate_zero_apply]
          exact Nat.zero_le _
        | succ x' =>
          obtain rfl : x' = 0 := by omega
          exact le_rfl
      | succ y'' =>
        exact h1.trans (iter_mono (hinfl k) (by omega) hxy)

theorem fgh_infl : ∀ k z, 2 ≤ z → z + 1 ≤ fgh k z
  | 0, z, _ => le_rfl
  | 1, z, hz => by rw [fgh_one]; omega
  | 2, z, hz => fgh_two_infl hz
  | k + 3, z, hz => by
    rw [fgh_succ]
    have h1 := fgh_infl (k + 2) z hz
    have h2 : (fgh (k + 2))^[1] z ≤ (fgh (k + 2))^[z] z :=
      iter_mono (fgh_infl (k + 2)) hz (by omega)
    simpa only [Function.iterate_one] using h1.trans h2

theorem fgh_mono_level {i j z : ℕ} (hij : i ≤ j) (hz : 2 ≤ z) : fgh i z ≤ fgh j z := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [fgh_succ]
    simpa only [Function.iterate_one] using iter_mono (fgh_infl m) hz (by omega : 1 ≤ z)

/-- The finite hierarchy diagonal is strictly increasing up to every input at least two. -/
theorem fgh_diag_lt {v w : ℕ} (hvw : v < w) (hw : 2 ≤ w) : fgh v v < fgh w w := by
  have h1 := fgh_mono v hvw.le
  have hinc := fgh_infl v w hw
  have h2 := fgh_infl v (fgh v w) (by omega)
  have h3 : fgh v (fgh v w) ≤ fgh (v + 1) w := by
    change (fgh v)^[2] w ≤ (fgh v)^[w] w
    exact iter_mono (fgh_infl v) (by omega) (by omega)
  have h4 : fgh (v + 1) w ≤ fgh w w := fgh_mono_level (by omega) hw
  omega

end TreeLean.FDW
