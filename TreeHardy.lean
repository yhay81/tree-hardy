import TreeLean.Check.LevelSampling
import TreeLean.Check.InfEmb
import TreeLean.Semantic.ShiftOmega
import TreeLean.Semantic.LowerB2
import TreeLean.Semantic.TrueResidualUpper

/-!
# Hardy bounds for consecutive values of Friedman's TREE function

This file states the results of the paper in the paper's order and with the paper's names.
All definitions referenced in the theorem statements live in a single zero-proof-import
specification file (`TreeLean/Spec.lean`). Everything else in the repository is the proof.

* `TREE`, `theta`, `Lambda`, `Theta`, `H`, `norm` are the objects of Sections 2 and 5, and
  `GoodFS` is the five-axiom interface of Definition 5.4, satisfied by `fs` (`fs_goodFS`).
  The theorems ending in `_of_goodFS` hold for every system satisfying it.
* Theorem 2.8(1) is `level_upper` (left inequality), `level_lower_full` (right inequality), and
  `level_lower_three` (`Θ₁` at inputs `x ≤ 15`); Theorem 2.8(2) is `main`, with `main_lower`
  (Theorem 6.1) and `TREE_one`, `TREE_two` witnessing the sharpness of `n ≥ 3`.
* Theorem 2.9 is `secondMarker_lower_of_norm_step` (part (1)), `true_residual_upper_of_goodFS`
  (part (2)), and `true_residual_tree_step_of_goodFS` with its canonical case
  `true_residual_tree_step` (part (3)); `true_residual_between` orders the indices, and
  `interval_output` is the paragraph after the theorem.
* Corollary 2.10 is `least_labels_at_level` and `level_at_one` (part (1)) and
  `ordinal_minimality_uniform` (part (2)); `finite_composition_below` and `ordinal_minimality`
  belong to the paragraph after it.
* Remark 2.11 is `endpoint_sampling_reaches_iff`, `endpoint_sampling_even_isLeast`, and
  `shifted_level_counterexample`.
* In Section 2.5, `literal_realizes` is the realization statement after Convention 2.12,
  `first_step_overshoot` is Proposition 2.13 (with the index-2 recovery
  `second_step_no_overshoot`), and `extension_agrees` and `main_of_clauses` (Corollary 2.14)
  show that the comparison holds for *any* functions extending `ϑ` (Definition 2.4), the
  fundamental sequences (Definition 2.6, clauses (H1)–(H4)) and the Hardy functions
  (equation (2.1)) on any larger domain `D`.
* `first_leaf` is Lemma 3.2. In Section 5, `marker_upper_of_goodFS` is Proposition 5.10,
  `true_residual_succ_upper_of_components` is Theorem 5.11(2), `level_upper_of_goodFS` is
  Theorem 5.12, and `fsShiftOmega` is the second `GoodFS` system of Proposition 5.5.
-/

namespace TreeHardy

open Ordinal

/-! ## Section 2: the objects in the statement -/

/-- Finite trees with labels in `L` (Definition 2.1). -/
abbrev Tree (L : Type) := TreeLean.T L

/-- Embedding of trees (Definition 2.2), given by the two rules (a) and (b). -/
abbrev Embeds {L : Type} : Tree L → Tree L → Prop := TreeLean.T.Emb

/-- The recursive embedding is the label- and infimum-preserving embedding of Kruskal's
theorem (paragraph after Definition 2.2). -/
theorem embeds_iff {L : Type} {s t : Tree L} : Embeds s t ↔ TreeLean.T.InfEmb s t :=
  TreeLean.T.emb_iff_infEmb

/-- `TREE(n)` (Definition 2.3): the greatest length of a bad sequence of trees with `n` labels
in which the `i`-th tree, counted from `1`, has at most `i` vertices. -/
noncomputable abbrev TREE (n : ℕ) : ℕ := TreeLean.Semantic.treeNumber n

/-- `TREE(n)` is the maximum described in Definition 2.3. -/
theorem TREE_spec (n : ℕ) : TreeLean.IsTREE n (TREE n) :=
  TreeLean.Semantic.treeNumber_spec n

/-- `maxLength k N` is the exact maximum length of an `N`-controlled bad sequence over `k` labels
for every `k` and every offset `N` (Definition 2.3). -/
theorem maxLength_spec (k N : ℕ) :
    IsGreatest {m : ℕ | ∃ xs : List (Tree (Fin k)), TreeLean.BadWL N xs ∧ xs.length = m}
      (TreeLean.Semantic.maxLength k N) :=
  TreeLean.Semantic.maxLength_spec k N

/-- The first uncountable ordinal `Ω`. -/
noncomputable abbrev Omega : Ordinal.{0} := TreeLean.FDW.big

/-- The collapsing function `ϑ` on the arguments `ξ ≤ Ω^ω·ω` (Definition 2.4). -/
noncomputable abbrev theta : Ordinal.{0} → Ordinal.{0} := TreeLean.FDW.collapse

/-- `Θ_k = ϑ(Ω^ω·k)`, the maximal order type of trees with `k ≥ 1` labels. -/
noncomputable abbrev Theta (k : ℕ) : Ordinal.{0} := theta (Omega ^ ω * k)

/-- `Λ = ϑ(Ω^ω·ω)`. -/
noncomputable abbrev Lambda : Ordinal.{0} := theta (Omega ^ ω * ω)

/-- The fundamental sequences `α{n}` of Definition 2.6. -/
noncomputable abbrev fs : TreeLean.FDW.LimitSteps := TreeLean.Semantic.semSteps

/-- The Hardy functions `H_α` along the fundamental sequences, equation (2.1). -/
noncomputable abbrev H (α : Ordinal.{0}) : ℕ → ℕ := TreeLean.FDW.hardy fs α

/-- The intrinsic syntax-free ordinal norm `N(α)` (Definition 5.2). -/
noncomputable abbrev norm : Ordinal.{0} → ℕ := TreeLean.Semantic.norm

private theorem Lambda_eq : Lambda = TreeLean.FDW.limitOrdinal :=
  TreeLean.FDW.collapse_endpoint

/-- Lemma 2.5(2): `Λ = sup_k Θ_k`. -/
theorem Lambda_eq_sup : Lambda = ⨆ k : ℕ, Theta k := by
  rw [Lambda_eq]
  exact TreeLean.FDW.collapse_endpoint_eq_sup

/-- Lemma 2.5(1). -/
theorem theta_nat (n : ℕ) : theta n = ω ^ (n : Ordinal.{0}) := TreeLean.FDW.collapse_nat n

/-- Proposition 2.7: the sequences are strictly increasing and cofinal at every limit `α ≤ Λ`. -/
theorem fs_strictMono {α : Ordinal.{0}} (hα : α ≤ Lambda) (hl : Order.IsSuccLimit α) :
    StrictMono (fs.bracket α) :=
  TreeLean.Semantic.sem_strictMono (Lambda_eq ▸ hα) hl

theorem fs_cofinal {α : Ordinal.{0}} (hα : α ≤ Lambda) (hl : Order.IsSuccLimit α)
    {β : Ordinal.{0}} (hβ : β < α) : ∃ n, β < fs.bracket α n :=
  TreeLean.Semantic.sem_cofinal (Lambda_eq ▸ hα) hl hβ

/-- The development's `ϑ` satisfies the defining condition of Definition 2.4. -/
theorem theta_clauses : TreeLean.Semantic.CollapseOn (Set.Iic (Omega ^ ω * ω)) theta :=
  TreeLean.Semantic.interval_collapse

/-- Proposition 2.7, existence: the sequences `fs` satisfy the clauses (H1)–(H4). -/
theorem fs_clauses : TreeLean.Semantic.BracketsOn fs (Set.Iic (Omega ^ ω * ω)) theta :=
  TreeLean.Semantic.sem_brackets

/-- The Hardy functions `H` satisfy equation (2.1) along the sequences `fs`. -/
theorem H_clauses : TreeLean.Semantic.HardyOn H fs Lambda :=
  TreeLean.Semantic.sem_hardyOn

/-- Five axioms (Definition 5.4) on a fundamental-sequence system below `Λ`; every theorem
ending in `_of_goodFS` holds for each system satisfying them. -/
abbrev GoodFS : TreeLean.FDW.LimitSteps → Prop := TreeLean.Semantic.GoodFS

/-- The paper's canonical fundamental-sequence system `fs` satisfies all 5 axioms of `GoodFS`. -/
theorem fs_goodFS : GoodFS fs :=
  TreeLean.Semantic.semSteps_goodFS

/-! ## Theorem 2.8: interleaving at the finite levels and at `Λ` -/

/-- Theorem 2.8(1), left inequality, including the two-label case. -/
theorem level_upper {n y : ℕ} (hn : 2 ≤ n) (hy : 2 ≤ y) :
    TREE n < H (Theta (n - 1)) y :=
  TreeLean.Semantic.treeNumber_lt_hardy_level hn hy

/-- Theorem 5.12: the left inequality of Theorem 2.8(1) for *any* fundamental-sequence system
satisfying `GoodFS`. -/
theorem level_upper_of_goodFS {s : TreeLean.FDW.LimitSteps} (hs : GoodFS s)
    {n y : ℕ} (hn : 2 ≤ n) (hy : 2 ≤ y) :
    TREE n < TreeLean.FDW.hardy s (Theta (n - 1)) y :=
  TreeLean.Semantic.treeNumber_lt_hardy_level_of_goodFS hs hn hy

/-- Theorem 2.8(1), right inequality: `H_{Θ_{n-2}}(x) < TREE(n)` for every `n ≥ 3`
and every `x ≤ TREE(n - 1)` (including `x = 0, 1` and the `n = 3` case `Θ₁ = SVO`). -/
theorem level_lower_full {n x : ℕ} (hn : 3 ≤ n) (hx : x ≤ TREE (n - 1)) :
    H (Theta (n - 2)) x < TREE n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simpa only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] using
    TreeLean.Semantic.level_lt_TREE_of_le_TREE_succ (by omega : 1 ≤ k) (by simpa using hx)

/-- Small Veblen Ordinal (`Θ₁`) lower bound for `TREE(3)` at every input `x ≤ 15`
(Theorem 2.8(1) and Proposition 6.7). -/
theorem level_lower_three {x : ℕ} (hx : x ≤ 15) : H (Theta 1) x < TREE 3 := by
  simpa only [Theta, Nat.cast_one] using
    TreeLean.Semantic.level_lt_TREE_three_of_norm_step TreeLean.Semantic.semSteps_goodFS.norm_step hx

/-- Small Veblen Ordinal (`Θ₁`) lower bound for `TREE(3)` at every input `x ≤ 15`,
for any fundamental-sequence system satisfying `GoodFS` (Proposition 6.7). -/
theorem level_lower_three_of_goodFS {s : TreeLean.FDW.LimitSteps} (hs : GoodFS s)
    {x : ℕ} (hx : x ≤ 15) :
    TreeLean.FDW.hardy s (Theta 1) x < TREE 3 := by
  simpa only [Theta, Nat.cast_one] using
    TreeLean.Semantic.level_lt_TREE_three_of_norm_step hs.norm_step hx

/-- **Theorem 2.8(2).** For every `n ≥ 3`, `H_Λ(n-2) < TREE(n) < H_Λ(n-1)`. -/
theorem main {n : ℕ} (hn : 3 ≤ n) : H Lambda (n - 2) < TREE n ∧ TREE n < H Lambda (n - 1) := by
  rw [Lambda_eq]; exact TreeLean.Semantic.hardy_sandwich hn

/-- Theorem 2.8(2) for *any* fundamental-sequence system satisfying `GoodFS`, for `n ≥ 4`. -/
theorem main_of_goodFS {s : TreeLean.FDW.LimitSteps} (hs : GoodFS s) {n : ℕ} (hn : 4 ≤ n) :
    TreeLean.FDW.hardy s Lambda (n - 2) < TREE n ∧
      TREE n < TreeLean.FDW.hardy s Lambda (n - 1) := by
  rw [Lambda_eq]
  exact TreeLean.Semantic.main_of_goodFS hs hn

/-- Lower bound for all `i : ℕ` (Theorem 6.1). -/
theorem main_lower (i : ℕ) : H Lambda i < TREE (i + 2) := by
  rw [Lambda_eq]; exact TreeLean.Semantic.hardy_lt_TREE_add_two i

theorem TREE_one : TREE 1 = 1 := TreeLean.Semantic.treeNumber_one

theorem TREE_two : TREE 2 = 3 := TreeLean.Semantic.treeNumber_two

private theorem TREE_succ_ge_three {k : ℕ} (hk : 1 ≤ k) : 3 ≤ TREE (k + 1) := by
  rw [← TREE_two]
  exact TreeLean.Semantic.treeNumber_strictMono.monotone (by omega)

/-! ## Theorem 2.9: the two-vertex residual window -/

/-- The canonical second marker entry `σ_k = b_k{2} = ϑ(Ω^ω · k + Θ_k)` (Section 2.4). -/
noncomputable abbrev secondMarker (k : ℕ) : Ordinal.{0} :=
  TreeLean.Semantic.secondMarker k

/-- The index `τ_k = ϑ(Ω^ω · k + Θ_k^ω)` of Section 2.4, which bounds the true two-vertex residual
maximal order type (Remark 4.4). -/
noncomputable abbrev trueResidual (k : ℕ) : Ordinal.{0} :=
  TreeLean.Semantic.trueTwoVertexRank k

/-- The successor-collapse above the true two-vertex residual `τ_k' = ϑ(Ω^ω · k + Θ_k^ω + 1)`
(Theorem 5.11). -/
noncomputable abbrev trueResidualSucc (k : ℕ) : Ordinal.{0} :=
  TreeLean.Semantic.trueTwoVertexRankSucc k

/-- Strict ordering `σ_k < τ_k < R_k` for every `k ≥ 1`, with the proxy rank `R_k` of Remark 4.4. -/
theorem true_residual_between {k : ℕ} (hk : 1 ≤ k) :
    secondMarker k < trueResidual k ∧ trueResidual k < TreeLean.Semantic.twoVertexRank k :=
  ⟨TreeLean.Semantic.secondMarker_lt_trueTwoVertexRank hk,
   TreeLean.Semantic.trueTwoVertexRank_lt_twoVertexRank hk⟩

/-- Theorem 2.9(1): lower bound at `σ_k` under `(G2)`: for every `k ≥ 2` and `x ≤ TREE(k + 1)`,
`fgh 3 (H^s_{b_k{2}}(x) + 8) < TREE(k + 2)`. -/
theorem secondMarker_lower_of_norm_step {s : TreeLean.FDW.LimitSteps}
    (hstep : TreeLean.Semantic.NormStep s) {k x : ℕ} (hk : 2 ≤ k) (hx : x ≤ TREE (k + 1)) :
    TreeLean.FDW.fgh 3 (TreeLean.FDW.hardy s (secondMarker k) x + 8) < TREE (k + 2) :=
  TreeLean.Semantic.secondMarker_lt_TREE_of_norm_step hstep hk hx

/-- Lower bound at `σ_k` for every `GoodFS` (`k ≥ 2`, `x ≤ TREE(k + 1)`), from Theorem 2.9(1). -/
theorem secondMarker_lower_of_goodFS {s : TreeLean.FDW.LimitSteps} (hs : GoodFS s)
    {k x : ℕ} (hk : 2 ≤ k) (hx : x ≤ TREE (k + 1)) :
    TreeLean.FDW.hardy s (secondMarker k) x < TREE (k + 2) :=
  TreeLean.Semantic.secondMarker_lt_TREE_of_goodFS hs hk hx

/-- Theorem 2.9(2): upper bound at `τ_k = ϑ(Ω^ω · k + Θ_k^ω)` for every
`GoodFS`: `TREE(k + 2) < H^s_{τ_k}(w)` for every `k ≥ 1` and `w ≥ 7`. -/
theorem true_residual_upper_of_goodFS {s : TreeLean.FDW.LimitSteps} (hs : GoodFS s)
    {k w : ℕ} (hk : 1 ≤ k) (hw : 7 ≤ w) :
    TREE (k + 2) < TreeLean.FDW.hardy s (trueResidual k) w :=
  TreeLean.Semantic.treeNumber_lt_hardy_trueTwoVertexRank_of_goodFS hs hk hw

/-- Theorem 5.11(2): upper bound at `τ_k' = ϑ(Ω^ω · k + Θ_k^ω + 1)` under `(G3)+(G4)` alone:
`TREE(k + 2) < H^s_{τ_k'}(w)` for every `k ≥ 1` and `w ≥ 17`. -/
theorem true_residual_succ_upper_of_components {s : TreeLean.FDW.LimitSteps}
    (hhit : TreeLean.Semantic.HitNorm s) (hadd : TreeLean.Semantic.AddBlock s)
    {k w : ℕ} (hk : 1 ≤ k) (hw : 17 ≤ w) :
    TREE (k + 2) < TreeLean.FDW.hardy s (trueResidualSucc k) w :=
  TreeLean.Semantic.treeNumber_lt_hardy_trueTwoVertexRankSucc_of_step hhit hadd hk hw

/-- Theorem 2.9(3): two-vertex residual sandwich at `TREE(k + 1)` for every `GoodFS` and `k ≥ 2`:
`H^s_{σ_k}(TREE(k + 1)) < TREE(k + 2) < H^s_{τ_k}(TREE(k + 1))`. -/
theorem true_residual_tree_step_of_goodFS {s : TreeLean.FDW.LimitSteps} (hs : GoodFS s)
    {k : ℕ} (hk : 2 ≤ k) :
    TreeLean.FDW.hardy s (secondMarker k) (TREE (k + 1)) < TREE (k + 2) ∧
      TREE (k + 2) < TreeLean.FDW.hardy s (trueResidual k) (TREE (k + 1)) :=
  ⟨secondMarker_lower_of_goodFS hs hk le_rfl,
   TreeLean.Semantic.treeNumber_lt_hardy_trueTwoVertexRank_at_pred hs hk⟩

/-- Theorem 2.9(3) for the canonical system: for every `k ≥ 2`,
`H_{σ_k}(TREE(k + 1)) < TREE(k + 2) < H_{τ_k}(TREE(k + 1))`. -/
theorem true_residual_tree_step {k : ℕ} (hk : 2 ≤ k) :
    H (secondMarker k) (TREE (k + 1)) < TREE (k + 2) ∧
      TREE (k + 2) < H (trueResidual k) (TREE (k + 1)) :=
  true_residual_tree_step_of_goodFS fs_goodFS hk

/-- At an input `x ≥ 5`, every index in `[Θ_k, τ_k]` takes a value of the form `2^t * t`
(paragraph after Theorem 2.9). -/
theorem interval_output {k x : ℕ} (hk : 1 ≤ k) (hx : 5 ≤ x)
    {α : Ordinal.{0}} (hl : Theta k ≤ α) (hu : α ≤ trueResidual k) :
    ∃ t > x, H α x = 2 ^ t * t := by
  have htop := hu.trans_lt (TreeLean.Semantic.trueTwoVertexRank_lt_top hk)
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  have ep := TreeLean.FDW.collapse_level_eps q
  have hω := omega0_lt_of_omega0_opow_eq_self ep
  have hsmall : ω ^ (2 : Ordinal.{0}) < Theta (q + 1) :=
    TreeLean.Theta.eps_opow_lt ep ((natCast_lt_omega0 2).trans hω)
  have hn : norm (ω ^ (2 : Ordinal.{0})) = 5 := by
    simpa using TreeLean.Semantic.norm_omega_pow 2
  obtain ⟨t, ht, he⟩ := fs_goodFS.hit_norm htop (hsmall.trans_le hl) (hn ▸ hx)
  refine ⟨t, ht, he.trans ?_⟩
  simpa [TreeLean.FDW.fgh_two] using TreeLean.Semantic.hardy_omega_pow_of_add_block fs_goodFS.add_block 2 t

/-! ## Corollary 2.10: least label count and ordinal minimality -/

/-- At input one every finite level has the same value (Corollary 2.10(1)). -/
theorem level_at_one (k : ℕ) : H (Theta k) 1 = 2 :=
  TreeLean.Semantic.hardy_level_one k

/-- Corollary 2.10(1): the least label count reaching a fixed level throughout the range
`2 ≤ x ≤ TREE(k+1)`, for every `k ≥ 1` (including `k = 1`, `TREE(3)`). -/
theorem least_labels_at_level {k x : ℕ} (hk : 1 ≤ k) (hx : 2 ≤ x) (hcap : x ≤ TREE (k + 1)) :
    IsLeast {m : ℕ | H (Theta k) x ≤ TREE m} (k + 2) := by
  have lower := TreeLean.Semantic.level_lt_TREE_of_le_TREE_succ hk hcap
  have upper := level_upper (n := k + 1) (by omega) hx
  simp only [Nat.add_sub_cancel] at upper
  refine ⟨lower.le, ?_⟩
  intro m hm
  change H (Theta k) x ≤ TREE m at hm
  by_contra! h
  exact upper.not_ge (hm.trans (TreeLean.Semantic.treeNumber_strictMono.monotone (by omega : m ≤ k + 1)))

/-- Corollary 2.10(2). Every fixed level below Λ stays below TREE on this entire input range. -/
theorem ordinal_minimality_uniform {α : Ordinal.{0}} (hα : α < Lambda) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ≤ H Lambda (n - 3), H α x < TREE n :=
  TreeLean.Semantic.below_limitOrdinal_lt_TREE_window hα

/-- Uniform ordinal minimality below `Λ` (Corollary 2.10(2)) for *any* fundamental-sequence system
satisfying `GoodFS`. -/
theorem ordinal_minimality_of_goodFS {s : TreeLean.FDW.LimitSteps} (hs : GoodFS s)
    {α : Ordinal.{0}} (hα : α < Lambda) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ≤ TreeLean.FDW.hardy s Lambda (n - 3),
      TreeLean.FDW.hardy s α x < TREE n := by
  rw [Lambda_eq] at hα ⊢
  exact TreeLean.Semantic.below_limitOrdinal_lt_TREE_window_of_goodFS hs hα

/-- The input range in Corollary 2.10(2) eventually contains every fixed finite composition. -/
theorem finite_composition_below (indices : List Ordinal.{0}) (h : ∀ α ∈ indices, α < Lambda) (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, indices.foldr H n < H Lambda (n - c) :=
  TreeLean.Semantic.finite_composition_lt_endpoint indices h c

/-- Finite-power specialization of Corollary 2.10(2). -/
theorem ordinal_minimality {α : Ordinal.{0}} (hα : α < Lambda) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ≤ H (ω ^ (d : Ordinal.{0})) n, H α x < TREE n := by
  rw [Lambda_eq] at hα
  exact TreeLean.Semantic.below_limitOrdinal_lt_TREE hα d

/-! ## Remark 2.11: dependence on the top row -/

private theorem hardy_eq_steps {s below : TreeLean.FDW.LimitSteps} (f : ℕ → ℕ)
    (hbelow : ∀ a < Lambda, Order.IsSuccLimit a → ∀ m, s.bracket a m = below.bracket a m)
    (htop : ∀ m, s.bracket Lambda m = Theta (f m)) (x : ℕ) :
    TreeLean.FDW.hardy s Lambda x =
      TreeLean.FDW.hardy (TreeLean.Semantic.LevelSampling.steps f below)
        TreeLean.FDW.limitOrdinal x := by
  rw [Lambda_eq]
  refine TreeLean.FDW.hardy_congr (fun b hb hlim m => ?_) x
  rcases hb.lt_or_eq with hlt | rfl
  · rw [hbelow b (Lambda_eq.symm ▸ hlt) hlim m]
    simp [TreeLean.Semantic.LevelSampling.steps, hlt.ne]
  · rw [← Lambda_eq, htop m, Lambda_eq]
    simp [TreeLean.Semantic.LevelSampling.steps, Theta, Omega, TreeLean.FDW.weight]

/-- Remark 2.11: replacing only the top row `Λ{x} = Θ_x` by `Θ_{f(x)}` (`f` strictly
increasing with `f(0) = 0`) yields `TREE(n) ≤ H^f_Λ(x) ↔ x ≥ 2 ∧ f(x) ≥ n - 1` for `n ≥ 3`. -/
theorem endpoint_sampling_reaches_iff {s : TreeLean.FDW.LimitSteps} {f : ℕ → ℕ}
    (hf : StrictMono f) (hzero : f 0 = 0)
    (hbelow : ∀ a < Lambda, Order.IsSuccLimit a → ∀ x, s.bracket a x = fs.bracket a x)
    (htop : ∀ x, s.bracket Lambda x = Theta (f x)) {n x : ℕ} (hn : 3 ≤ n) :
    TREE n ≤ TreeLean.FDW.hardy s Lambda x ↔ 2 ≤ x ∧ n ≤ f x + 1 := by
  rw [hardy_eq_steps (below := fs) f hbelow htop x]
  exact TreeLean.Semantic.LevelSampling.reaches_iff hf hzero hn

/-- Remark 2.11, even-level specialization: `f(x) = 2x` has least input `max 2 (n / 2)`. -/
theorem endpoint_sampling_even_isLeast {s : TreeLean.FDW.LimitSteps}
    (hbelow : ∀ a < Lambda, Order.IsSuccLimit a → ∀ x, s.bracket a x = fs.bracket a x)
    (htop : ∀ x, s.bracket Lambda x = Theta (2 * x)) {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {x : ℕ | TREE n ≤ TreeLean.FDW.hardy s Lambda x} (max 2 (n / 2)) := by
  simpa only [hardy_eq_steps (below := fs) (fun i => 2 * i) hbelow htop] using
    TreeLean.Semantic.LevelSampling.even_levels_isLeast hn

/-- At each fixed level a sufficiently large common shift reverses the canonical lower bound
(Remark 2.11). -/
theorem shifted_level_counterexample {k : ℕ} (hk : 1 ≤ k) :
    TREE (k + 2) < TreeLean.FDW.hardy (fs.shift (TREE (k + 2))) (Theta k) (TREE (k + 1)) := by
  let T := TREE (k + 1)
  let Y := TREE (k + 2)
  have hT : 3 ≤ T := TREE_succ_ge_three hk
  obtain ⟨q, hq⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  have hω : ω < Theta k := by
    rw [hq]
    exact omega0_lt_of_omega0_opow_eq_self (TreeLean.FDW.collapse_level_eps q)
  have hn : norm (ω : Ordinal.{0}) = 3 := by simpa using TreeLean.Semantic.norm_omega_pow 1
  obtain ⟨v, hv, he⟩ := fs_goodFS.hit_norm (x := T + Y) (TreeLean.FDW.collapse_level_lt_top k)
    hω (by rw [show TreeLean.Semantic.norm (ω : Ordinal.{0}) = 3 from hn]; omega)
  have hdouble : H ω v = 2 * v := by
    simpa [TreeLean.FDW.fgh_one] using TreeLean.Semantic.hardy_omega_pow_of_add_block fs_goodFS.add_block 1 v
  have hs := TreeLean.FDW.hardy_shift fs Y (Theta k) T
  change Y < TreeLean.FDW.hardy (fs.shift Y) (Theta k) T
  change H (Theta k) (T + Y) = H ω v at he
  change TreeLean.FDW.hardy (fs.shift Y) (Theta k) T + Y = H (Theta k) (T + Y) at hs
  omega

/-! ## Section 2.5: Convention 2.12, Proposition 2.13, and Corollary 2.14 -/

/-- Realization statement after Convention 2.12: without clause (H4e) at the diagonal ordinals
`ϑ(Ω^ω·(n-1) + Ω^n)`, every function `h` with `h(0) = 1` and `h(n) ≥ 2n` for `n > 0` is
realized as `H_Λ` by a strictly increasing cofinal system satisfying all remaining clauses. -/
theorem literal_realizes (h : ℕ → ℕ) (hz : h 0 = 1) (lo : ∀ n > 0, 2 * n ≤ h n) :
    ∃ s : TreeLean.FDW.LimitSteps,
      (∀ a ≤ Lambda, Order.IsSuccLimit a → StrictMono (s.bracket a)) ∧
      (∀ a ≤ Lambda, Order.IsSuccLimit a → ∀ b < a, ∃ n, b < s.bracket a n) ∧
      TreeLean.Semantic.BracketsAway s ∧
      TreeLean.FDW.hardy s Lambda = h := by
  rw [Lambda_eq]
  exact TreeLean.Semantic.Countermodel.realizes_profile h hz lo

/-- Proposition 2.13: for `α = Θ_{q+1}`, `x = i+1` and `γ = α{i+2}`, the ordinal `γ` is a limit
with `γ{1} = Θ_q < α{x} < γ < α`. So the Bachmann inequality `α{x} ≤ γ{1}` fails at every finite
level for the sequences of Definition 2.6. -/
theorem first_step_overshoot (q i : ℕ) :
    Order.IsSuccLimit (fs.bracket (Theta (q + 1)) (i + 2)) ∧
    fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 1 = Theta q ∧
    fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 1 < fs.bracket (Theta (q + 1)) (i + 1) ∧
    fs.bracket (Theta (q + 1)) (i + 1) < fs.bracket (Theta (q + 1)) (i + 2) ∧
    fs.bracket (Theta (q + 1)) (i + 2) < Theta (q + 1) := by
  simpa only [Theta, Nat.cast_add, Nat.cast_one] using TreeLean.Semantic.sem_first_overshoot q i

/-- In `fs`, the Proposition 2.13 overshoot at index `1` already reverses at index `2`:
for `α = Θ_{q+1}`, `x = i + 1`, and `γ = α{i+2}`,
`γ{2} = ϑ(Ω^ω · q + Ω^{i+1} · Θ_q) ≥ α{x}`, with equality at `q = 0` and strict inequality
for `q ≥ 1`. -/
theorem second_step_no_overshoot (q i : ℕ) :
    fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 2 =
      theta (Omega ^ ω * q + Omega ^ (i + 1) * Theta q) ∧
    fs.bracket (Theta (q + 1)) (i + 1) ≤
      fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 2 ∧
    (q = 0 → fs.bracket (Theta (q + 1)) (i + 1) =
      fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 2) ∧
    (1 ≤ q → fs.bracket (Theta (q + 1)) (i + 1) <
      fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 2) := by
  simpa only [Theta, Nat.cast_add, Nat.cast_one] using TreeLean.Semantic.sem_second_step_ge q i

theorem extension_agrees {s : TreeLean.FDW.LimitSteps} {D : Set Ordinal.{0}}
    {f : Ordinal.{0} → Ordinal.{0}} {Hf : Ordinal.{0} → ℕ → ℕ}
    (hf : TreeLean.Semantic.CollapseOn D f) (hs : TreeLean.Semantic.BracketsOn s D f)
    (hH : TreeLean.Semantic.HardyOn Hf s (f (Omega ^ ω * ω))) :
    f (Omega ^ ω * ω) = Lambda ∧ ∀ α ≤ Lambda, ∀ n, Hf α n = H α n :=
  ⟨TreeLean.Semantic.agrees_of_least_candidates hf.least _ le_rfl,
    fun _ hα n => TreeLean.Semantic.hardy_agrees hf hs hH (Lambda_eq ▸ hα) n⟩

theorem main_of_clauses {s : TreeLean.FDW.LimitSteps} {D : Set Ordinal.{0}}
    {f : Ordinal.{0} → Ordinal.{0}} {Hf : Ordinal.{0} → ℕ → ℕ}
    (hf : TreeLean.Semantic.CollapseOn D f) (hs : TreeLean.Semantic.BracketsOn s D f)
    (hH : TreeLean.Semantic.HardyOn Hf s (f (Omega ^ ω * ω))) {n : ℕ} (hn : 3 ≤ n) :
    Hf (f (Omega ^ ω * ω)) (n - 2) < TREE n ∧ TREE n < Hf (f (Omega ^ ω * ω)) (n - 1) := by
  obtain ⟨hΛ, hagree⟩ := extension_agrees hf hs hH
  rw [hagree _ hΛ.le, hagree _ hΛ.le, hΛ]
  exact main hn

/-! ## Lemma 3.2 -/

/-- Lemma 3.2 (first leaf): `TREE(k + 1) = 1 + L_k(1)`, where `maxLength k 1` is characterized
directly as the greatest length of a `1`-controlled bad sequence in `Tree (Fin k)`. -/
theorem first_leaf (k : ℕ) :
    TREE (k + 1) = 1 + TreeLean.Semantic.maxLength k 1 ∧
    IsGreatest {m | ∃ xs : List (Tree (Fin k)), TreeLean.BadWL 1 xs ∧ xs.length = m}
      (TreeLean.Semantic.maxLength k 1) := by
  have h1 := TreeLean.Semantic.treeNumber_succ k
  have hs := TREE_spec (k + 1)
  rw [TREE, h1, Nat.add_comm 1] at hs
  exact ⟨h1, (TreeLean.C.isTREE_succ_iff k _).1 hs⟩

/-! ## Section 5: the marker and the shifted system -/

/-- The marker `b_k = ϑ(Ω^ω·k + Ω)` just above the finite level `Θ_k = ϑ(Ω^ω·k)` (Section 2.4). -/
noncomputable abbrev marker (k : ℕ) : Ordinal.{0} := theta (Omega ^ ω * k + Omega)

/-- Proposition 5.10: one evaluation at the marker `b_{n-2}` with any input `w ≥ 16` exceeds
`TREE(n)`, for *any* fundamental-sequence system satisfying `GoodFS` (only global regularity
and additive `ω^d`-padding are used). -/
theorem marker_upper_of_goodFS {s : TreeLean.FDW.LimitSteps} (hs : GoodFS s)
    {n w : ℕ} (hn : 3 ≤ n) (hw : 16 ≤ w) :
    TREE n < TreeLean.FDW.hardy s (marker (n - 2)) w :=
  TreeLean.Semantic.treeNumber_lt_hardy_marker_of_goodFS hs hn hw

/-- The fundamental-sequence system of Proposition 5.5, obtained from `fs` by shifting only clause
`(H4e)` (`τ = Ω` iteration) by one step from `F^[n](z)` to `F^[n+1](z)`. -/
noncomputable abbrev fsShiftOmega : TreeLean.FDW.LimitSteps :=
  TreeLean.Semantic.semStepsShiftOmega

theorem fsShiftOmega_strictMono {α : Ordinal.{0}} (hα : α ≤ Lambda) (hl : Order.IsSuccLimit α) :
    StrictMono (fsShiftOmega.bracket α) :=
  TreeLean.Semantic.semStepsShiftOmega_strictMono (Lambda_eq ▸ hα) hl

theorem fsShiftOmega_cofinal {α : Ordinal.{0}} (hα : α ≤ Lambda) (hl : Order.IsSuccLimit α)
    {β : Ordinal.{0}} (hβ : β < α) : ∃ n, β < fsShiftOmega.bracket α n :=
  TreeLean.Semantic.semStepsShiftOmega_cofinal (Lambda_eq ▸ hα) hl hβ

/-- The 1-step `τ = Ω`-shifted system `fsShiftOmega` is a second instance of `GoodFS`
(Proposition 5.5). -/
theorem fsShiftOmega_goodFS : GoodFS fsShiftOmega :=
  TreeLean.Semantic.semStepsShiftOmega_goodFS

/-- `fsShiftOmega` is genuinely distinct from the canonical system `fs`. -/
theorem fsShiftOmega_ne_fs : fsShiftOmega ≠ fs :=
  TreeLean.Semantic.semStepsShiftOmega_ne_semSteps

/-- Shifting `(H4e)` changes `ϑ(Ω){1}` from `1` to `ω`. -/
theorem fsShiftOmega_theta_Omega_one : fsShiftOmega.bracket (theta Omega) 1 = ω :=
  TreeLean.Semantic.shiftOmega_theta_Omega_one

/-- Canonical Hardy value `H_{ϑ(Ω)}(2) = 4`. -/
theorem hardy_fs_theta_Omega_two : H (theta Omega) 2 = 4 :=
  TreeLean.Semantic.hardy_sem_theta_Omega_two

/-- Shifted Hardy value `H'_{ϑ(Ω)}(2) = 8 ≠ 4`. -/
theorem hardy_fsShiftOmega_theta_Omega_two : TreeLean.FDW.hardy fsShiftOmega (theta Omega) 2 = 8 :=
  TreeLean.Semantic.hardy_shiftOmega_theta_Omega_two

/-- In `fsShiftOmega`, the index-1 Bachmann inequality holds at every finite-level counterexample
of Proposition 2.13: `α{i+1} ≤ γ{1} = ϑ(Ω^ω · q + Ω^{i+1} · Θ_q)`. -/
theorem fsShiftOmega_no_first_overshoot (q i : ℕ) :
    fsShiftOmega.bracket (fsShiftOmega.bracket (Theta (q + 1)) (i + 2)) 1 =
      theta (Omega ^ ω * q + Omega ^ (i + 1) * Theta q) ∧
    fsShiftOmega.bracket (Theta (q + 1)) (i + 1) ≤
      fsShiftOmega.bracket (fsShiftOmega.bracket (Theta (q + 1)) (i + 2)) 1 := by
  simpa only [Theta, Nat.cast_add, Nat.cast_one] using
    TreeLean.Semantic.shiftOmega_no_first_overshoot q i

end TreeHardy
