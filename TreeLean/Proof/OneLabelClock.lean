import TreeLean.Proof.Invariants
import TreeLean.Ordinal.HardyRun

/-!
# Uniform one-label `fgh 3` clock and `TREE(3)` opening via the fast-growing hierarchy

This module builds a uniform one-label bad sequence of length at least `fgh 3 (M + 9)` for every
initial budget `M ≥ 12`, directly inside the finite fast-growing hierarchy `fgh k = H_{ω^k}`
using only heights `d = 1, 2` (below `ω³ + ω² + 2ω`), with no `d = 3` or `fgh 4` layer:

* `Descends d f r₀` packages an ordinal descent of height `ω^d` in an arbitrary context `ctx`.
* `descends_iter` iterates `Descends d f r₀` `k` times inside `ω^{d+1}`, stepping one level up the
  fast-growing hierarchy.
* `clock_uniform` chains four descending blocks below `S [1, 3, 2, 1]` to obtain
  `BadWL M cs ∧ fgh 3 (M + 9) ≤ cs.length` for every `M ≥ 12`.
* `bad_three_of_badWL_add12` prepends a fixed 12-tree opening over `Fin 3` to any `BadWL (m + 12)`
  sequence.
-/

namespace TreeLean.FDW
open Ordinal Order OrdinaryDiagonal
noncomputable section

private abbrev U := T Unit
private def lf : U := T.leaf ()
private def finT (d : ℕ) : U := T.node () (List.replicate d lf)

/-! ## Basic size and ordinal helpers -/

private theorem sizeL_append {L : Type} : ∀ (a b : List (T L)),
    T.sizeL (a ++ b) = T.sizeL a + T.sizeL b
  | [], _ => by simp [T.sizeL]
  | t :: a, b => by simp only [List.cons_append, T.sizeL, sizeL_append a b]; omega

private theorem sizeL_replicate {L : Type} (k : ℕ) (t : T L) :
    T.sizeL (List.replicate k t) = k * t.size := by
  induction k with
  | zero => simp [T.sizeL]
  | succ k ih =>
    rw [List.replicate_succ, T.sizeL, ih]
    simp [Nat.succ_mul, Nat.add_comm]

private theorem size_lf : lf.size = 1 := rfl

private theorem size_finT (d : ℕ) : (finT d).size = d + 1 := by
  simp only [finT, T.size, sizeL_replicate, size_lf, Nat.mul_one]
  omega

private theorem ov_lf : ov lf = 0 := by
  simp [lf, T.leaf, ov_node]

private theorem sumW_replicate_zero (d : ℕ) :
    sumW (List.replicate d (0 : Ordinal.{0})) = (d : Ordinal.{0}) := by
  induction d with
  | zero => simp [sumW]
  | succ d ih =>
    rw [List.replicate_succ, sumW_cons, ih, opow_zero, Nat.cast_succ,
      show (1 : Ordinal.{0}) + (d : Ordinal.{0}) = ((1 + d : ℕ) : Ordinal.{0}) by
        simp [Nat.cast_add],
      show (d : Ordinal.{0}) + 1 = ((d + 1 : ℕ) : Ordinal.{0}) by simp [Nat.cast_add],
      Nat.add_comm]

private theorem ov_finT (d : ℕ) : ov (finT d) = (d : Ordinal.{0}) := by
  rw [finT, ov_node, List.map_replicate, ov_lf, S]
  have hp : (List.replicate d (0 : Ordinal.{0})).Pairwise (· ≥ ·) :=
    List.pairwise_replicate.2 (Or.inr le_rfl)
  rw [sortDesc_eq_of_pairwise hp, sumW_replicate_zero]

private theorem S_replicate_lt (k d : ℕ) (L : List Ordinal.{0}) :
    S (List.replicate k (d : Ordinal.{0}) ++ L) < S (((d + 1 : ℕ) : Ordinal.{0}) :: L) := by
  have h1 : S (List.replicate k (d : Ordinal.{0}) ++ L) =
      S (L ++ List.replicate k (d : Ordinal.{0})) := S_congr List.perm_append_comm
  have h2 : S (((d + 1 : ℕ) : Ordinal.{0}) :: L) =
      S (L ++ [((d + 1 : ℕ) : Ordinal.{0})]) := S_congr (List.perm_append_singleton _ L).symm
  rw [h1, h2]
  refine S_lt_of_dm _ _ (by simp) (fun y hy => ⟨((d + 1 : ℕ) : Ordinal.{0}), by simp, ?_⟩) L
  rw [List.eq_of_mem_replicate hy]
  exact_mod_cast Nat.lt_succ_self d

private theorem S_replicate_lt_of_lt {m n : ℕ} (h : m < n) (a : Ordinal.{0})
    (L : List Ordinal.{0}) :
    S (List.replicate m a ++ L) < S (List.replicate n a ++ L) := by
  induction h with
  | refl =>
    rw [List.replicate_succ, List.cons_append]
    exact S_lt_cons a _
  | step _ ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih.trans (S_lt_cons a _)

private theorem badWL_of_ov_desc {M : ℕ} {ts : List U}
    (hsz : ∀ j (hj : j < ts.length), ts[j].size ≤ M + 1 + j)
    (hpw : ts.Pairwise (fun u v => ov v < ov u)) : BadWL M ts := by
  refine ⟨fun i hi => by have := hsz i hi; omega, fun i j hj hij he => ?_⟩
  have hlt := List.pairwise_iff_getElem.1 hpw i j (hij.trans hj) hj hij
  exact (ov_mono he).not_gt hlt

/-! ## Contextual ordinal descent and the iteration step -/

/-- A contextual descent of height `ω^d` achieving growth `f` from budget `r₀`. -/
private def Descends (d : ℕ) (f : ℕ → ℕ) (r₀ : ℕ) : Prop :=
  ∀ (ctx : List U) (r : ℕ), r₀ ≤ r →
    ∃ ts : List U,
      (∀ t ∈ ts, S (ctx.map ov) ≤ ov t ∧ ov t < S ((d : Ordinal.{0}) :: ctx.map ov)) ∧
      ts.Pairwise (fun u v => ov v < ov u) ∧
      (∀ j (hj : j < ts.length), ts[j].size ≤ T.sizeL ctx + r + 1 + j) ∧
      f r ≤ r + ts.length

/-- Master iteration lemma: `k` consecutive applications of a height-`ω^d` descent fit below
`ω^d · k` in `ctx` and yield growth `f^[k]` from `r - k · (d + 1)`. -/
private theorem descends_iter {d : ℕ} {f : ℕ → ℕ} {r₀ : ℕ}
    (hd : Descends d f r₀) (hmono : Monotone f)
    (k : ℕ) (ctx : List U) (r : ℕ) (hr : r₀ + k * (d + 1) ≤ r) :
    ∃ ts : List U,
      (∀ t ∈ ts, S (ctx.map ov) ≤ ov t ∧
        ov t < S (List.replicate k (d : Ordinal.{0}) ++ ctx.map ov)) ∧
      ts.Pairwise (fun u v => ov v < ov u) ∧
      (∀ j (hj : j < ts.length), ts[j].size ≤ T.sizeL ctx + r + 1 + j) ∧
      f^[k] (r - k * (d + 1)) ≤ r + ts.length := by
  induction k generalizing r with
  | zero =>
    exact ⟨[], by simp, .nil, by simp, by simp⟩
  | succ k ih =>
    have hkd : (k + 1) * (d + 1) = k * (d + 1) + (d + 1) := by ring
    let s := r - (k + 1) * (d + 1)
    let ctx' := List.replicate k (finT d) ++ ctx
    let r' := r - k * (d + 1)
    have hr' : r₀ ≤ r' := by dsimp [r']; omega
    have hctx'_ov : ctx'.map ov = List.replicate k (d : Ordinal.{0}) ++ ctx.map ov := by
      simp [ctx', List.map_append, List.map_replicate, ov_finT]
    have hctx'_sz : T.sizeL ctx' = k * (d + 1) + T.sizeL ctx := by
      simp [ctx', sizeL_append, sizeL_replicate, size_finT]
    obtain ⟨ts₁, hov₁, hpw₁, hsz₁, hlen₁⟩ := hd ctx' r' hr'
    let r₂ := r + ts₁.length
    obtain ⟨ts₂, hov₂, hpw₂, hsz₂, hlen₂⟩ := ih r₂ (by dsimp [r₂]; omega)
    refine ⟨ts₁ ++ ts₂, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with h | h
      · obtain ⟨hlo, hhi⟩ := hov₁ t h
        rw [hctx'_ov] at hlo hhi
        have hbase : S (ctx.map ov) ≤ S (List.replicate k (d : Ordinal.{0}) ++ ctx.map ov) := by
          rw [S_congr List.perm_append_comm]
          exact S_le_append _ _
        refine ⟨hbase.trans hlo, ?_⟩
        rwa [List.replicate_succ, List.cons_append]
      · obtain ⟨hlo, hhi⟩ := hov₂ t h
        refine ⟨hlo, hhi.trans ?_⟩
        rw [List.replicate_succ, List.cons_append]
        exact S_lt_cons _ _
    · refine List.pairwise_append.2 ⟨hpw₁, hpw₂, fun u hu v hv => ?_⟩
      have hu' := (hov₁ u hu).1
      rw [hctx'_ov] at hu'
      exact (hov₂ v hv).2.trans_le hu'
    · intro j hj
      by_cases hj₁ : j < ts₁.length
      · rw [List.getElem_append_left hj₁]
        have h := hsz₁ j hj₁
        rw [hctx'_sz] at h
        dsimp [r'] at h; omega
      · rw [List.getElem_append_right (by omega : ts₁.length ≤ j)]
        have h := hsz₂ (j - ts₁.length) (by simp only [List.length_append] at hj; omega)
        dsimp [r₂] at h; omega
    · have hsr' : s ≤ r' := by dsimp [s, r']; omega
      have hstep : f s ≤ r₂ - k * (d + 1) := by
        have h1 : f s ≤ f r' := hmono hsr'
        dsimp [r', r₂] at h1 hlen₁ ⊢; omega
      rw [Function.iterate_succ_apply]
      calc f^[k] (f s) ≤ f^[k] (r₂ - k * (d + 1)) := iter_mono_arg hmono k hstep
        _ ≤ r₂ + ts₂.length := hlen₂
        _ = r + (ts₁ ++ ts₂).length := by simp [r₂, Nat.add_assoc]

/-! ## Levels `d = 1, 2` and domination of `fgh 2, 3` -/

private def f₁ (r : ℕ) : ℕ := 2 * r + 1
private def f₂ (r : ℕ) : ℕ := max r (2 ^ (r / 2))

private theorem f₁_mono : Monotone f₁ := fun _ _ h => by unfold f₁; omega

private theorem f₂_mono : Monotone f₂ := fun _ _ h =>
  max_le_max h (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right h))

private theorem le_f₂ (r : ℕ) : r ≤ f₂ r := le_max_left _ _

private theorem iter_le_of_le {f : ℕ → ℕ} (hf : ∀ z, z ≤ f z) {x : ℕ} {i j : ℕ}
    (hij : i ≤ j) : f^[i] x ≤ f^[j] x := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

private theorem descends_one : Descends 1 f₁ 0 := by
  intro ctx r _
  let ts : List U := List.ofFn fun j : Fin (r + 1) =>
    T.node () (List.replicate (r - j.val) lf ++ ctx)
  have hlen : ts.length = r + 1 := by simp [ts]
  have hov_at : ∀ j : Fin (r + 1),
      ov (T.node () (List.replicate (r - j.val) lf ++ ctx)) =
        S (List.replicate (r - j.val) (0 : Ordinal.{0}) ++ ctx.map ov) := fun j => by
    simp [ov_node, List.map_append, List.map_replicate, ov_lf]
  refine ⟨ts, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ht
    rw [hov_at j]
    constructor
    · rw [S_congr List.perm_append_comm]
      exact S_le_append _ _
    · exact S_replicate_lt (r - j.val) 0 (ctx.map ov)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [ts, List.length_ofFn] at hi hj
    simp only [ts, List.getElem_ofFn]
    rw [hov_at ⟨i, hi⟩, hov_at ⟨j, hj⟩]
    exact S_replicate_lt_of_lt (show r - j < r - i by omega) 0 (ctx.map ov)
  · intro j hj
    simp only [ts, List.getElem_ofFn, T.size, sizeL_append, sizeL_replicate, size_lf, Nat.mul_one]
    omega
  · simp [f₁, hlen]; omega

private theorem two_pow_le_f₁_iter : ∀ k : ℕ, 2 ^ (k + 1) ≤ f₁^[k] 2
  | 0 => le_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Nat.pow_succ']
    have ih := two_pow_le_f₁_iter k
    change 2 * 2 ^ (k + 1) ≤ 2 * (f₁^[k] 2) + 1
    omega

private theorem descends_two : Descends 2 f₂ 2 := by
  intro ctx r hr
  let k := (r - 2) / 2
  obtain ⟨ts, hov, hpw, hsz, hlen⟩ := descends_iter descends_one f₁_mono k ctx r (by dsimp [k]; omega)
  refine ⟨ts, fun t ht => ⟨(hov t ht).1, (hov t ht).2.trans (S_replicate_lt k 1 (ctx.map ov))⟩,
    hpw, hsz, ?_⟩
  refine max_le (Nat.le_add_right r _) ?_
  have hk : r / 2 = k + 1 := by dsimp [k]; omega
  have hs : 2 ≤ r - k * (1 + 1) := by dsimp [k]; omega
  rw [hk]
  exact (two_pow_le_f₁_iter k).trans ((iter_mono_arg f₁_mono k hs).trans hlen)

/-! ## Elementary growth comparisons between `f₂` and `fgh 2, 3` -/

private theorem four_mul_le_two_pow_half : ∀ n : ℕ, 12 ≤ n → 4 * n ≤ 2 ^ (n / 2)
  | n, hn => by
    by_cases h12 : n = 12
    · subst h12; decide
    · by_cases h13 : n = 13
      · subst h13; decide
      · have ih := four_mul_le_two_pow_half (n - 2) (by omega)
        have hdiv : n / 2 = (n - 2) / 2 + 1 := by omega
        rw [hdiv, Nat.pow_succ']
        omega

private theorem fgh_two_le_f₂_two {x : ℕ} (hx : 12 ≤ x) : fgh 2 x ≤ f₂ (f₂ x) := by
  have h1 : 4 * x ≤ f₂ x := (four_mul_le_two_pow_half x hx).trans (le_max_right _ _)
  have h2 : 2 * x ≤ f₂ x / 2 := by omega
  have h3 : 2 ^ (2 * x) ≤ f₂ (f₂ x) :=
    (Nat.pow_le_pow_right (by decide) h2).trans (le_max_right _ _)
  rw [fgh_two]
  have h4 : x ≤ 2 ^ x := (Nat.lt_two_pow_self (n := x)).le
  calc 2 ^ x * x ≤ 2 ^ x * 2 ^ x := Nat.mul_le_mul_left _ h4
    _ = 2 ^ (2 * x) := by rw [← Nat.pow_add, Nat.two_mul]
    _ ≤ f₂ (f₂ x) := h3

private theorem fgh_two_iter_le_f₂ (m : ℕ) {x : ℕ} (hx : 12 ≤ x) :
    (fgh 2)^[m] x ≤ f₂^[2 * m] x := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have hge : 12 ≤ f₂^[2 * m] x := hx.trans (iter_le_of_le le_f₂ (Nat.zero_le _))
    rw [Function.iterate_succ_apply', show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (fgh_mono 2 ih).trans (fgh_two_le_f₂_two hge)

private theorem linear_le_pow_pump : ∀ M : ℕ, 12 ≤ M → 12 * M + 120 ≤ 2 ^ (2 * M - 13)
  | M, hM => by
    by_cases h12 : M = 12
    · subst h12; decide
    · have ih := linear_le_pow_pump (M - 1) (by omega)
      have hexp : 2 * M - 13 = (2 * (M - 1) - 13) + 2 := by omega
      rw [hexp, Nat.pow_add]
      omega

private theorem fgh_three_step {n : ℕ} (hn : 2 ≤ n) : 2 * fgh 3 n ≤ fgh 3 (n + 1) := by
  have hge : 2 ≤ fgh 3 n := hn.trans (Nat.le_of_succ_le (fgh_infl 3 n hn))
  have h1 : 2 * fgh 3 n ≤ fgh 2 (fgh 3 n) := by
    rw [fgh_two]
    have hp : 4 ≤ 2 ^ (fgh 3 n) :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hge)
    nlinarith
  have h2 : fgh 2 (fgh 3 n) ≤ fgh 3 (n + 1) := by
    rw [fgh_succ 2 n, fgh_succ 2 (n + 1), ← Function.iterate_succ_apply' (fgh 2) n n]
    exact iter_mono_arg (fgh_mono 2) (n + 1) (Nat.le_succ n)
  exact h1.trans h2

/-! ## Uniform one-label `fgh 3` clock for all budgets `M ≥ 12` -/

private theorem append_desc {ts₁ ts₂ : List U} {a b : Ordinal.{0}} {M : ℕ}
    (hab : a ≤ b)
    (h1 : ∀ t ∈ ts₁, b ≤ ov t) (hp1 : ts₁.Pairwise (fun u v => ov v < ov u))
    (hs1 : ∀ j (hj : j < ts₁.length), ts₁[j].size ≤ M + 1 + j)
    (h2 : ∀ t ∈ ts₂, a ≤ ov t ∧ ov t < b) (hp2 : ts₂.Pairwise (fun u v => ov v < ov u))
    (hs2 : ∀ j (hj : j < ts₂.length), ts₂[j].size ≤ M + ts₁.length + 1 + j) :
    (∀ t ∈ ts₁ ++ ts₂, a ≤ ov t) ∧
    (ts₁ ++ ts₂).Pairwise (fun u v => ov v < ov u) ∧
    (∀ j (hj : j < (ts₁ ++ ts₂).length), (ts₁ ++ ts₂)[j].size ≤ M + 1 + j) := by
  refine ⟨?_, List.pairwise_append.2 ⟨hp1, hp2, fun u hu v hv => (h2 v hv).2.trans_le (h1 u hu)⟩, ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact hab.trans (h1 t h)
    · exact (h2 t h).1
  · intro j hj
    by_cases hj1 : j < ts₁.length
    · rw [List.getElem_append_left hj1]; exact hs1 j hj1
    · rw [List.getElem_append_right (by omega : ts₁.length ≤ j)]
      have h := hs2 (j - ts₁.length) (by simp only [List.length_append] at hj; omega)
      omega

/-- **Uniform one-label `fgh 3` clock.** For every initial budget `M ≥ 12`, there is a one-label
bad sequence at offset `M` of length at least `fgh 3 (M + 9)`. -/
theorem clock_uniform (M : ℕ) (hM : 12 ≤ M) :
    ∃ cs : List U, BadWL M cs ∧ fgh 3 (M + 9) ≤ cs.length := by
  -- Block 1: `ctx₁ = [finT 3, finT 2, finT 1]` (size 9), `d = 1`
  let ctx₁ : List U := [finT 3, finT 2, finT 1]
  have hsz₁ : T.sizeL ctx₁ = 9 := by simp [ctx₁, T.sizeL, size_finT]
  have hov₁ : ctx₁.map ov = [(3 : Ordinal.{0}), 2, 1] := by simp [ctx₁, ov_finT]
  obtain ⟨ts₁, ho₁, hp₁, hs₁, hl₁⟩ := descends_one ctx₁ (M - 9) (Nat.zero_le _)
  rw [hov₁] at ho₁; rw [hsz₁] at hs₁
  let T₁ := M + ts₁.length
  have hT₁ : 2 * M - 8 ≤ T₁ := by unfold f₁ at hl₁; dsimp [T₁]; omega
  -- Block 2: `ctx₂ = [finT 3, finT 2]` (size 7), `d = 1`
  let ctx₂ : List U := [finT 3, finT 2]
  have hsz₂ : T.sizeL ctx₂ = 7 := by simp [ctx₂, T.sizeL, size_finT]
  have hov₂ : ctx₂.map ov = [(3 : Ordinal.{0}), 2] := by simp [ctx₂, ov_finT]
  obtain ⟨ts₂, ho₂, hp₂, hs₂, hl₂⟩ := descends_one ctx₂ (T₁ - 7) (Nat.zero_le _)
  rw [hov₂] at ho₂; rw [hsz₂] at hs₂
  let T₂ := T₁ + ts₂.length
  have hT₂ : 4 * M - 22 ≤ T₂ := by unfold f₁ at hl₂; dsimp [T₂]; omega
  -- Block 3: `ctx₃ = [finT 3]` (size 4), `d = 2`
  let ctx₃ : List U := [finT 3]
  have hsz₃ : T.sizeL ctx₃ = 4 := by simp [ctx₃, T.sizeL, size_finT]
  have hov₃ : ctx₃.map ov = [(3 : Ordinal.{0})] := by simp [ctx₃, ov_finT]
  obtain ⟨ts₃, ho₃, hp₃, hs₃, hl₃⟩ := descends_two ctx₃ (T₂ - 4) (by omega)
  rw [hov₃] at ho₃; rw [hsz₃] at hs₃
  let T₃ := T₂ + ts₃.length
  have hT₃ : 12 * M + 120 ≤ T₃ := by
    have hhalf : 2 * M - 13 ≤ (T₂ - 4) / 2 := by omega
    have hpow := (linear_le_pow_pump M hM).trans (Nat.pow_le_pow_right (by decide) hhalf)
    have hf2 : 2 ^ ((T₂ - 4) / 2) ≤ f₂ (T₂ - 4) := le_max_right _ _
    dsimp [T₃]; omega
  -- Block 4: `ctx₄ = []` (size 0), `descends_iter` on `d = 2` with `k₄ = T₃ / 6`
  let k₄ := T₃ / 6
  obtain ⟨ts₄, ho₄, hp₄, hs₄, hl₄⟩ :=
    descends_iter descends_two f₂_mono k₄ [] T₃ (by dsimp [k₄]; omega)
  -- Boundary ordinal comparisons between the four blocks
  have hb₁₂ : S [(1 : Ordinal.{0}), 3, 2] = S [(3 : Ordinal.{0}), 2, 1] :=
    S_congr (List.perm_append_singleton (1 : Ordinal.{0}) [3, 2]).symm
  have hb₂₃ : S [(2 : Ordinal.{0}), 3] = S [(3 : Ordinal.{0}), 2] :=
    S_congr (List.Perm.swap (3 : Ordinal.{0}) 2 [])
  have hb₃₄ : S (List.replicate k₄ (2 : Ordinal.{0}) ++ ([] : List U).map ov) < S [(3 : Ordinal.{0})] := by
    have h := S_replicate_lt k₄ 2 []
    rw [show (2 + 1 : ℕ) = 3 from rfl] at h
    simpa only [List.map_nil, Nat.cast_ofNat] using h
  have hle12 : S [(3 : Ordinal.{0}), 2] ≤ S [(3 : Ordinal.{0}), 2, 1] :=
    S_le_append [(3 : Ordinal.{0}), 2] [1]
  have hle23 : S [(3 : Ordinal.{0})] ≤ S [(3 : Ordinal.{0}), 2] :=
    S_le_append [(3 : Ordinal.{0})] [2]
  -- Combine Blocks 1 + 2
  obtain ⟨ho12, hp12, hs12⟩ := append_desc (M := M) hle12
    (fun t ht => (ho₁ t ht).1) hp₁ (fun j hj => show ts₁[j].size ≤ M + 1 + j by have := hs₁ j hj; omega)
    (fun t ht => by
      obtain ⟨hlo, hhi⟩ := ho₂ t ht
      refine ⟨hlo, ?_⟩
      simpa only [Nat.cast_one, hb₁₂] using hhi)
    hp₂ (fun j hj => by have := hs₂ j hj; dsimp [T₁] at *; omega)
  -- Combine + Block 3
  obtain ⟨ho123, hp123, hs123⟩ := append_desc (M := M) hle23
    ho12 hp12 hs12
    (fun t ht => by
      obtain ⟨hlo, hhi⟩ := ho₃ t ht
      refine ⟨hlo, ?_⟩
      simpa only [Nat.cast_ofNat, hb₂₃] using hhi)
    hp₃ (fun j hj => by
      have := hs₃ j hj
      simp only [List.length_append]
      dsimp [T₁, T₂] at *; omega)
  -- Combine + Block 4
  obtain ⟨_, hp_all, hs_all⟩ := append_desc (M := M) (a := 0) (zero_le)
    ho123 hp123 hs123
    (fun t ht => by
      obtain ⟨_, hhi⟩ := ho₄ t ht
      exact ⟨zero_le, hhi.trans hb₃₄⟩)
    hp₄ (fun j hj => by
      have := hs₄ j hj
      simp only [T.sizeL, Nat.zero_add, List.length_append] at this ⊢
      dsimp [T₁, T₂, T₃] at *; omega)
  let cs := ((ts₁ ++ ts₂) ++ ts₃) ++ ts₄
  refine ⟨cs, badWL_of_ov_desc hs_all hp_all, ?_⟩
  have hcs_len : M + cs.length = T₃ + ts₄.length := by
    simp only [cs, List.length_append]; dsimp [T₁, T₂, T₃]; omega
  let m := M + 10
  have hm_le : fgh 3 m ≤ T₃ + ts₄.length := by
    rw [fgh_succ]
    calc (fgh 2)^[m] m ≤ f₂^[2 * m] m := fgh_two_iter_le_f₂ m (by dsimp [m]; omega)
      _ ≤ f₂^[2 * m] (T₃ - k₄ * (2 + 1)) := iter_mono_arg f₂_mono _ (by dsimp [m, k₄]; omega)
      _ ≤ f₂^[k₄] (T₃ - k₄ * (2 + 1)) := iter_le_of_le le_f₂ (by dsimp [m, k₄]; omega)
      _ ≤ T₃ + ts₄.length := hl₄
  have hstep : 2 * fgh 3 (M + 9) ≤ fgh 3 m := fgh_three_step (by omega)
  have hM_le : M ≤ fgh 3 (M + 9) :=
    (by omega : M ≤ M + 9).trans (Nat.le_of_succ_le (fgh_infl 3 (M + 9) (by omega)))
  omega

/-! ## The 12-tree opening for `TREE(3)` -/

private def Pc (x : U) : T (Fin 3) := T.map (fun _ => (2 : Fin 3)) x

private def bRoot : U → T (Fin 3)
  | .node _ cs => .node 1 (cs.map Pc)

private def cv : T (Fin 3) := .node 2 []

private def P3 : U := T.node () [finT 1]

private def P1 (k : ℕ) : T (Fin 3) := bRoot (if k = 0 then P3 else finT (4 - k))

private def P2 (k : ℕ) : T (Fin 3) := .node 2 (.node 1 [] :: List.replicate k cv)

private theorem sizeL_mapPc (cs : List U) : T.sizeL (cs.map Pc) = T.sizeL cs := by
  rw [show cs.map Pc = T.mapL (fun _ => (2 : Fin 3)) cs from (T.mapL_eq _ _).symm, sizeL_map]

private theorem size_bRoot (x : U) : (bRoot x).size = x.size := by
  cases x with | node _ cs => simp only [bRoot, T.size, sizeL_mapPc]

private theorem ov_bRoot (x : U) : ov (bRoot x) = ov x := by
  cases x with | node _ cs =>
  simp only [bRoot, ov_node, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [Pc, ov_map]

private theorem ov_P3 : ov P3 = ω := by
  have hp : ([(1 : Ordinal.{0})]).Pairwise (· ≥ ·) := List.pairwise_singleton _ _
  simp [P3, ov_node, ov_finT, S, sortDesc_eq_of_pairwise hp, sumW]

private theorem ov_P1_lt {k k' : ℕ} (h : k < k') (hk' : k' ≤ 3) : ov (P1 k') < ov (P1 k) := by
  unfold P1
  rw [ite_eq_right (by omega : k' ≠ 0), ov_bRoot, ov_bRoot]
  split_ifs with hk
  · rw [ov_P3, ov_finT]
    exact lt_omega0.2 ⟨4 - k', rfl⟩
  · rw [ov_finT, ov_finT]
    exact_mod_cast (by omega : 4 - k' < 4 - k)

private theorem ov_P2 (k : ℕ) : ov (P2 k) = ((k + 1 : ℕ) : Ordinal.{0}) := by
  have hmap : (T.node (1 : Fin 3) [] :: List.replicate k cv).map ov =
      List.replicate (k + 1) (0 : Ordinal.{0}) := by
    simp [cv, ov_node, List.replicate_succ]
  rw [P2, ov_node, hmap, S]
  have hp : (List.replicate (k + 1) (0 : Ordinal.{0})).Pairwise (· ≥ ·) :=
    List.pairwise_replicate.2 (Or.inr le_rfl)
  rw [sortDesc_eq_of_pairwise hp, sumW_replicate_zero]

private theorem cntL_map_zero (ℓ : Fin 3) (hℓ : ℓ ≠ 2) (cs : List U) :
    cntL ℓ (cs.map Pc) = 0 := by
  rw [cntL_eq, List.map_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
  exact cnt_map_ne _ 2 ℓ (fun _ => rfl) (Ne.symm hℓ) t

private theorem cnt_bRoot (ℓ : Fin 3) (hℓ : ℓ ≠ 2) (x : U) :
    cnt ℓ (bRoot x) = if (1 : Fin 3) = ℓ then 1 else 0 := by
  cases x with | node _ cs => rw [bRoot, cnt, cntL_map_zero ℓ hℓ]; rfl

private theorem cnt_cvs (ℓ : Fin 3) (hℓ : ℓ ≠ 2) (k : ℕ) :
    cntL ℓ (List.replicate k cv) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, cntL, ih, cv, cnt]
    simp [cntL, Ne.symm hℓ]

private theorem cnt_P2 (ℓ : Fin 3) (hℓ : ℓ ≠ 2) (k : ℕ) :
    cnt ℓ (P2 k) = if (1 : Fin 3) = ℓ then 1 else 0 := by
  rw [P2, cnt, cntL, cnt_cvs ℓ hℓ, cnt]
  simp [cntL, Ne.symm hℓ]

private theorem cnt_Pc (ℓ : Fin 3) (hℓ : ℓ ≠ 2) (x : U) : cnt ℓ (Pc x) = 0 :=
  cnt_map_ne _ 2 ℓ (fun _ => rfl) (Ne.symm hℓ) x

private theorem nl_P1 (k : ℕ) (hk : k ≤ 3) : nl 1 (P1 k) := by
  unfold P1
  split_ifs with h0
  · simp [P3, bRoot, nl_node]
  · simp [finT, bRoot, nl_node, List.replicate_eq_nil_iff]; omega

private theorem not_nl_P2 (k : ℕ) : ¬ nl 1 (P2 k) := by
  rw [P2, nl_node]
  rintro (⟨h, _⟩ | ⟨t, ht, hn⟩)
  · exact absurd h (by decide)
  · rcases List.mem_cons.1 ht with rfl | ht
    · rw [nl_node] at hn; simp at hn
    · rw [List.eq_of_mem_replicate ht, cv, nl_node] at hn
      rcases hn with ⟨h, _⟩ | ⟨_, h, _⟩
      · exact absurd h (by decide)
      · simp at h

private def opening12 : List (T (Fin 3)) :=
  [T.node 0 [], T.node 1 [T.node 1 []],
   P1 0, P1 1, P1 2, P1 3,
   P2 5, P2 4, P2 3, P2 2, P2 1, P2 0]

/-- Any one-label bad sequence at offset `m + 12` extends the fixed 12-tree opening over `Fin 3`
to a `BadWL m` sequence over `Fin 3` of length `12 + cs.length`. -/
theorem bad_three_of_badWL_add12 {m : ℕ} {cs : List U} (hcs : BadWL (m + 12) cs) :
    ∃ ts : List (T (Fin 3)), BadWL m ts ∧ ts.length = 12 + cs.length := by
  have hlen12 : opening12.length = 12 := rfl
  have hQ : ∀ (i : ℕ) (hi : i < opening12.length),
      (i = 0 → opening12[i] = T.node 0 []) ∧
      (i = 1 → opening12[i] = T.node 1 [T.node 1 []]) ∧
      (2 ≤ i → i < 6 → opening12[i] = P1 (i - 2)) ∧
      (6 ≤ i → opening12[i] = P2 (11 - i)) := by
    intro i hi
    have hi12 : i < 12 := hlen12 ▸ hi
    interval_cases i <;> simp [opening12]
  have c0 : ∀ j (hj : j < opening12.length), 1 ≤ j → cnt (0 : Fin 3) opening12[j] = 0 := by
    intro j hj h1
    have hj12 : j < 12 := hlen12 ▸ hj
    rcases (show j = 1 ∨ (2 ≤ j ∧ j < 6) ∨ 6 ≤ j by omega) with rfl | ⟨a1, a2⟩ | a1
    · rw [(hQ 1 hj).2.1 rfl]; simp [cnt, cntL]
    · rw [(hQ j hj).2.2.1 a1 a2, P1, cnt_bRoot 0 (by decide)]; rfl
    · rw [(hQ j hj).2.2.2 a1, cnt_P2 0 (by decide)]; rfl
  have c1 : ∀ j (hj : j < opening12.length), 2 ≤ j → cnt (1 : Fin 3) opening12[j] = 1 := by
    intro j hj h2
    have hj12 : j < 12 := hlen12 ▸ hj
    rcases (show j < 6 ∨ 6 ≤ j by omega) with a2 | a1
    · rw [(hQ j hj).2.2.1 h2 a2, P1, cnt_bRoot 1 (by decide)]; rfl
    · rw [(hQ j hj).2.2.2 a1, cnt_P2 1 (by decide)]; rfl
  have hpre : BadWL m opening12 := by
    constructor
    · intro i hi
      have hi12 : i < 12 := hlen12 ▸ hi
      refine le_trans ?_ (Nat.le_add_right (i + 1) m)
      rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < 6) ∨ 6 ≤ i by omega) with
        rfl | rfl | ⟨a1, a2⟩ | a1
      · rw [(hQ 0 hi).1 rfl]; decide
      · rw [(hQ 1 hi).2.1 rfl]; decide
      · rw [(hQ i hi).2.2.1 a1 a2, P1, size_bRoot]
        split_ifs
        · simp [P3, T.size, T.sizeL, size_finT]; omega
        · rw [size_finT]; omega
      · rw [(hQ i hi).2.2.2 a1, P2]
        simp only [T.size, T.sizeL, sizeL_replicate, cv]
        omega
    · intro i j hj hij he
      have hi : i < opening12.length := hij.trans hj
      have hj12 : j < 12 := hlen12 ▸ hj
      have hi12 : i < 12 := hlen12 ▸ hi
      rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < 6) ∨ 6 ≤ i by omega) with
        rfl | rfl | ⟨a1, a2⟩ | a1
      · have h1 := cnt_mono (0 : Fin 3) he
        rw [(hQ 0 hi).1 rfl, c0 j hj (by omega)] at h1
        simp [cnt, cntL] at h1
      · have h1 := cnt_mono (1 : Fin 3) he
        rw [(hQ 1 hi).2.1 rfl, c1 j hj (by omega)] at h1
        simp [cnt, cntL] at h1
      · rcases (show j < 6 ∨ 6 ≤ j by omega) with hj6 | hj6
        · rw [(hQ i hi).2.2.1 a1 a2, (hQ j hj).2.2.1 (by omega) hj6] at he
          exact (ov_mono he).not_gt (ov_P1_lt (by omega) (by omega))
        · rw [(hQ i hi).2.2.1 a1 a2, (hQ j hj).2.2.2 hj6] at he
          exact not_nl_P2 _ (nl_mono 1 he (nl_P1 _ (by omega)))
      · rw [(hQ i hi).2.2.2 a1, (hQ j hj).2.2.2 (by omega)] at he
        apply (ov_mono he).not_gt
        rw [ov_P2, ov_P2]
        exact_mod_cast (by omega : 11 - j + 1 < 11 - i + 1)
  have htail : BadWL (m + opening12.length) (cs.map Pc) := by
    rw [hlen12]
    exact mapped_bad (fun _ : Unit => (2 : Fin 3)) (fun _ => ()) (fun _ => rfl) hcs
  have hcross : ∀ s ∈ opening12, ∀ t ∈ cs.map Pc, ¬ T.Emb s t := by
    intro s hs t ht he
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hi12 : i < 12 := hlen12 ▸ hi
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
    · have h := cnt_mono (0 : Fin 3) he
      rw [(hQ 0 hi).1 rfl, cnt_Pc 0 (by decide)] at h
      simp [cnt, cntL] at h
    · have h := cnt_mono (1 : Fin 3) he
      rw [(hQ 1 hi).2.1 rfl, cnt_Pc 1 (by decide)] at h
      simp [cnt, cntL] at h
    · have h := cnt_mono (1 : Fin 3) he
      rw [c1 i hi h2, cnt_Pc 1 (by decide)] at h
      omega
  have hall := append_badWL hpre htail hcross
  exact ⟨opening12 ++ cs.map Pc, hall, by simp only [List.length_append, hlen12, List.length_map]⟩

end
end TreeLean.FDW
