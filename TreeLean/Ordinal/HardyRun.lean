import TreeLean.Proof.TREEV
import TreeLean.C.OrdinaryGrowth

/-! # Hardy evaluation with a stationary clock at limits

The recursion is Definition 10.1 of Fernández-Duque and Weiermann (2024).
Below `ω^ω` Lemma 6.9 gives an explicit machine on Cantor sums. Its stack
is stored least exponent first, so the rightmost summand is popped first.
-/

namespace TreeLean.FDW
open Ordinal Order

structure LimitSteps where
  bracket : Ordinal.{0} → ℕ → Ordinal.{0}
  lt : ∀ a, IsSuccLimit a → ∀ n, bracket a n < a

noncomputable def hardy (s : LimitSteps) (a : Ordinal.{0}) : ℕ → ℕ :=
  a.limitRecOn (motive := fun _ => ℕ → ℕ) id (fun _ f n => f (n+1))
    (fun a ha ih n => ih _ (s.lt a ha n) n)

@[simp] theorem hardy_zero (s : LimitSteps) (n : ℕ) : hardy s 0 n = n := by
  simp [hardy]

theorem hardy_succ (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) :
    hardy s (a+1) n = hardy s a (n+1) := by simp [hardy]

theorem hardy_limit (s : LimitSteps) {a : Ordinal.{0}} (ha : IsSuccLimit a) (n : ℕ) :
    hardy s a n = hardy s (s.bracket a n) n := by
  simp [hardy, ha]

theorem hardy_add_nat (s : LimitSteps) (a : Ordinal.{0}) (k n : ℕ) :
    hardy s (a+k) n = hardy s a (n+k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, hardy_succ, ih]; congr 1; omega

theorem le_hardy (s : LimitSteps) (a : Ordinal.{0}) (n : ℕ) : n ≤ hardy s a n := by
  induction a using Ordinal.limitRecOn generalizing n with
  | zero => simp
  | add_one a ih => rw [hardy_succ]; exact (Nat.le_succ n).trans (ih _)
  | limit a ha ih => rw [hardy_limit s ha]; exact ih _ (s.lt _ ha _) _

/-- The ordinal of the stack, in reverse Cantor normal form when sorted. -/
noncomputable def value : List ℕ → Ordinal.{0}
  | [] => 0
  | d :: ds => value ds + ω ^ (d : Ordinal.{0})

/-- The two operational rules are Def. 10.1 and Lemma 6.9(1,2).
The stack records repeated coefficients as repeated occurrences. -/
inductive Run : List ℕ → ℕ → ℕ → Prop
  | done (n) : Run [] n n
  | succ {ds n r} : Run ds (n+1) r → Run (0 :: ds) n r
  | limit {d ds n r} : Run (List.replicate n d ++ ds) n r → Run ((d+1) :: ds) n r

noncomputable def eval : List ℕ → ℕ → ℕ
  | [], n => n
  | d :: ds, n => eval ds (fgh (d : Ordinal.{0}) n)

private theorem eval_replicate (d k : ℕ) (ds : List ℕ) (n : ℕ) :
    eval (List.replicate k d ++ ds) n = eval ds ((fgh (d : Ordinal.{0}))^[k] n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, eval, ih, Function.iterate_succ_apply]

theorem value_replicate (d k : ℕ) (ds : List ℕ) :
    value (List.replicate k d ++ ds) = value ds + ω ^ (d : Ordinal.{0}) * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, value, ih, Nat.cast_succ, mul_add,
      mul_one, add_assoc]

private theorem expand_lt (d n : ℕ) (ds : List ℕ) :
    value (List.replicate n d ++ ds) < value ((d+1) :: ds) := by
  rw [value_replicate, value, add_lt_add_iff_left]
  exact opow_mul_lt_opow (natCast_lt_omega0 n) (by exact_mod_cast Nat.lt_succ_self d)

/-- The invariant holds after arbitrarily many limit and successor steps, including
those inside replicated blocks. The final clock is uniquely determined. -/
theorem run_iff (ds : List ℕ) (n r : ℕ) : Run ds n r ↔ eval ds n = r := by
  constructor
  · intro hr
    induction hr with
    | done => rfl
    | succ _ ih => simpa [eval, fgh_zero] using ih
    | limit h ih =>
      rw [eval_replicate] at ih
      simpa only [eval, Nat.cast_succ, fgh_nat_succ] using ih
  · intro hr
    subst r
    induction h : value ds using WellFoundedLT.induction generalizing ds n with
    | ind a ih =>
      subst a
      cases ds with
      | nil => exact .done n
      | cons d ds =>
        cases d with
        | zero =>
          apply Run.succ
          simpa [eval, fgh_zero] using ih _ (show value ds < value (0 :: ds) by simp [value])
            ds (n+1) rfl
        | succ d =>
          apply Run.limit
          simpa only [eval, Nat.cast_succ, fgh_nat_succ, eval_replicate] using
            ih _ (expand_lt d n ds) _ n rfl

/-- A uniform TREE bound with both the Hardy argument and the finite exponent free.
At the ordinal ω^ω the initial step selects ω^n, so the diagonal costs 3n+104 labels. -/
theorem run_power_le_TREE {d n r : ℕ} (h : Run [d] n r) :
    r ≤ OrdinaryDiagonal.treeNumber (2*d+n+104) := by
  have hr := (run_iff _ _ _).1 h
  change fgh (d : Ordinal.{0}) n = r at hr
  have hs : szO (d : Ordinal.{0}) = d+1 := by rw [szO, toTreeO_nat, size_map, size_star]
  obtain ⟨xs, hb, hl⟩ := TREE_fgh d (natCast_lt_gamma d) n (2*d+n+102) (by omega)
  have hm := (OrdinaryDiagonal.treeNumber_spec (2*d+n+104)).2 xs hb
  omega

end TreeLean.FDW
