import TreeLean.Semantic.Lower
import TreeLean.Check.InfEmb

/-!
# TREE between two consecutive values of the Hardy function at `ϑ(Ω^ω ω)`

This file states the results of the paper in the paper's order and with the paper's names.
All definitions referenced in the theorem statements live in a single zero-proof-import
specification file (`TreeLean/Spec.lean`). Everything else in the repository is the proof.

* `TREE`, `theta`, `Lambda`, `Theta`, `H`, `norm` are the objects of Sections 2 and 5.
* `main` is Theorem 2.8 (with `main_lower` giving the lower bound for all `i : ℕ`,
  `TREE_one`, `TREE_two` witnessing the sharpness of `n ≥ 3`, and `ordinal_minimality`
  giving Corollary 2.9: eventual domination of `H_α` below `Λ` up to `H_{ω^d}(n)` inputs).
* `literal_realizes` and `first_step_overshoot` are Proposition 2.11.
* `extension_agrees` and `main_of_clauses` (Corollary 2.12) show that the comparison holds for
  *any* functions extending `ϑ` (Definition 2.4), the fundamental sequences (Definition 2.6,
  clauses (H1)–(H4)) and the Hardy functions (equation (2.1)) on any larger domain `D`.
* `regular_descent_hardy` is the standalone syntax-free Regular Descent-to-Hardy Theorem
  of Section 5.
-/

namespace TreeHardy

open Ordinal

/-! ## Section 2: the objects in the statement -/

/-- Finite trees with labels in `L` (Definition 2.1). -/
abbrev Tree (L : Type) := TreeLean.T L

/-- Embedding of trees (Definition 2.2), given by the two rules (a) and (b). -/
abbrev Embeds {L : Type} : Tree L → Tree L → Prop := TreeLean.T.Emb

/-- `TREE(n)` (Definition 2.3): the greatest length of a bad sequence of trees with `n` labels
in which the `i`-th tree, counted from `1`, has at most `i` vertices. -/
noncomputable abbrev TREE (n : ℕ) : ℕ := TreeLean.Semantic.treeNumber n

/-- `TREE(n)` is the maximum described in Definition 2.3. -/
theorem TREE_spec (n : ℕ) : TreeLean.IsTREE n (TREE n) :=
  TreeLean.Semantic.treeNumber_spec n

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

/-- The intrinsic syntax-free ordinal norm `N(α)` on `[0, Λ)` (Definition 5.1). -/
noncomputable abbrev norm : Ordinal.{0} → ℕ := TreeLean.Semantic.norm

private theorem Lambda_eq : Lambda = TreeLean.FDW.limitOrdinal :=
  TreeLean.FDW.collapse_endpoint

theorem Lambda_eq_sup : Lambda = ⨆ k : ℕ, Theta k := by
  rw [Lambda_eq]
  exact TreeLean.FDW.collapse_endpoint_eq_sup

/-! ### Lemma 2.5 and Proposition 2.7 -/

/-- Lemma 2.5(1). -/
theorem theta_nat (n : ℕ) : theta n = ω ^ (n : Ordinal.{0}) := TreeLean.FDW.collapse_nat n

/-- Proposition 2.7: the sequences are strictly increasing and cofinal at every limit `α ≤ Λ`. -/
theorem fs_strictMono {α : Ordinal.{0}} (hα : α ≤ Lambda) (hl : Order.IsSuccLimit α) :
    StrictMono (fs.bracket α) :=
  TreeLean.Semantic.sem_strictMono (Lambda_eq ▸ hα) hl

theorem fs_cofinal {α : Ordinal.{0}} (hα : α ≤ Lambda) (hl : Order.IsSuccLimit α)
    {β : Ordinal.{0}} (hβ : β < α) : ∃ n, β < fs.bracket α n :=
  TreeLean.Semantic.sem_cofinal (Lambda_eq ▸ hα) hl hβ

/-! ## Theorem 2.8 and Corollary 2.9 -/

/-- **Theorem 2.8.** For every `n ≥ 3`, `H_Λ(n-2) < TREE(n) < H_Λ(n-1)`. -/
theorem main {n : ℕ} (hn : 3 ≤ n) : H Lambda (n - 2) < TREE n ∧ TREE n < H Lambda (n - 1) := by
  rw [Lambda_eq]; exact TreeLean.Semantic.hardy_sandwich hn

/-- Lower bound for all `i : ℕ` (Theorem 6.1 and remark after Theorem 2.8). -/
theorem main_lower (i : ℕ) : H Lambda i < TREE (i + 2) := by
  rw [Lambda_eq]; exact TreeLean.Semantic.hardy_lt_TREE_add_two i

theorem TREE_one : TREE 1 = 1 := TreeLean.Semantic.treeNumber_one

theorem TREE_two : TREE 2 = 3 := TreeLean.Semantic.treeNumber_two

/-- **Corollary 2.9 (Ordinal minimality of `Λ`).** For every `α < Λ` and `d : ℕ`,
`H_α(x) < TREE(n)` for all sufficiently large `n` and all `x ≤ H_{ω^d}(n)`. -/
theorem ordinal_minimality {α : Ordinal.{0}} (hα : α < Lambda) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ≤ H (ω ^ (d : Ordinal.{0})) n, H α x < TREE n := by
  rw [Lambda_eq] at hα
  exact TreeLean.Semantic.below_limitOrdinal_lt_TREE hα d

/-! ## Corollary 2.12: invariance under extensions of `ϑ` -/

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

/-- The development's `ϑ` satisfies the defining condition of Definition 2.4. -/
theorem theta_clauses : TreeLean.Semantic.CollapseOn (Set.Iic (Omega ^ ω * ω)) theta :=
  TreeLean.Semantic.interval_collapse

/-- Proposition 2.7, existence: the sequences `fs` satisfy the clauses (H1)–(H4). -/
theorem fs_clauses : TreeLean.Semantic.BracketsOn fs (Set.Iic (Omega ^ ω * ω)) theta :=
  TreeLean.Semantic.sem_brackets

/-- The Hardy functions `H` satisfy equation (2.1) along the sequences `fs`. -/
theorem H_clauses : TreeLean.Semantic.HardyOn H fs Lambda :=
  TreeLean.Semantic.sem_hardyOn

/-! ## Supporting statements and Proposition 2.11 -/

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

/-- The recursive embedding is the label- and infimum-preserving embedding of Kruskal's
theorem (remark after Definition 2.2). -/
theorem embeds_iff {L : Type} {s t : Tree L} : Embeds s t ↔ TreeLean.T.InfEmb s t :=
  TreeLean.T.emb_iff_infEmb

/-- Proposition 2.11(1): without clause (H4e) at the diagonal ordinals `ϑ(Ω^ω·(n-1) + Ω^n)`,
every function `h` with `h(0) = 1` and `h(n) ≥ 2n` for `n > 0` is realized as `H_Λ` by a
strictly increasing cofinal system satisfying all remaining clauses. -/
theorem literal_realizes (h : ℕ → ℕ) (hz : h 0 = 1) (lo : ∀ n > 0, 2 * n ≤ h n) :
    ∃ s : TreeLean.FDW.LimitSteps,
      (∀ a ≤ Lambda, Order.IsSuccLimit a → StrictMono (s.bracket a)) ∧
      (∀ a ≤ Lambda, Order.IsSuccLimit a → ∀ b < a, ∃ n, b < s.bracket a n) ∧
      TreeLean.Semantic.BracketsAway s ∧
      TreeLean.FDW.hardy s Lambda = h := by
  rw [Lambda_eq]
  exact TreeLean.Semantic.Countermodel.realizes_profile h hz lo

/-- Proposition 2.11(2): for `α = Θ_{q+1}`, `x = i+1` and `γ = α{i+2}`, the ordinal `γ` is a limit
with `γ{1} = Θ_q < α{x} < γ < α`. So the Bachmann inequality `α{x} ≤ γ{1}` fails at every finite
level for the sequences of Definition 2.6. -/
theorem first_step_overshoot (q i : ℕ) :
    Order.IsSuccLimit (fs.bracket (Theta (q + 1)) (i + 2)) ∧
    fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 1 = Theta q ∧
    fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 1 < fs.bracket (Theta (q + 1)) (i + 1) ∧
    fs.bracket (Theta (q + 1)) (i + 1) < fs.bracket (Theta (q + 1)) (i + 2) ∧
    fs.bracket (Theta (q + 1)) (i + 2) < Theta (q + 1) := by
  simpa only [Theta, Nat.cast_add, Nat.cast_one] using TreeLean.Semantic.sem_first_overshoot q i

/-- **Regular Descent-to-Hardy Theorem (syntax-free Bachmann-free length-function theorem, §5).**
For any strictly descending sequence `α : Fin (L + 1) → Ordinal.{0}` below `Λ` whose
checkpoints `ϑ(Ω + α_i)` satisfy `2 · norm(ϑ(Ω + α_i)) + 7 ≤ B_i` with sub-`f_3` budget
growth `B_{i+1} ≤ f_3(y)` for all `y > B_i`, and any `β` with `ϑ(Ω + α_0) · 2 < β < Λ`
and `B_0 ≤ w`, the descent length satisfies `w + L < H_β(w)`. -/
theorem regular_descent_hardy {L : ℕ} {β : Ordinal.{0}}
    (α : Fin (L + 1) → Ordinal.{0}) (B : Fin (L + 1) → ℕ)
    (hβ_lt : β < Lambda)
    (hα_lt : theta (Omega + α ⟨0, Nat.succ_pos L⟩) * 2 < β)
    (hbound : ∀ i, α i < Lambda)
    (hdesc : ∀ i (hi : i < L), α ⟨i + 1, by omega⟩ < α ⟨i, by omega⟩)
    (hnorm : ∀ i, 2 * norm (theta (Omega + α i)) + 7 ≤ B i)
    (hstep : ∀ i (hi : i < L) y, B ⟨i, by omega⟩ < y →
      B ⟨i + 1, by omega⟩ ≤ TreeLean.FDW.fgh 3 y)
    {w : ℕ} (hw : B ⟨0, Nat.succ_pos L⟩ ≤ w) :
    w + L < H β w := by
  rw [Lambda_eq] at hβ_lt hbound
  exact TreeLean.Semantic.regular_descent_below α B hβ_lt hα_lt hbound hdesc hnorm hstep hw

end TreeHardy
