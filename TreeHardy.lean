import TreeLean.Proof.PublishedHardyIdentification
import TreeLean.Proof.PublishedHardyExistence
import TreeLean.Proof.PublishedHardyLiteral
import TreeLean.Proof.PublishedHardyFirstMember
import TreeLean.Proof.PublishedHardyIncreasing
import TreeLean.Proof.PublishedHardyInterval
import TreeLean.Proof.RegularDescentHardy
import TreeLean.Check.InfEmb

/-!
# TREE between two consecutive values of the Hardy function at `ϑ(Ω^ω ω)`

This file states the results of the paper with the same name, in the paper's order and with
the paper's names. Everything else in the repository is the proof.

* `TREE`, `theta`, `Lambda`, `Theta`, `H` are the objects of Section 2 of the paper.
* `main` is Theorem 2.8 (with `main_lower` giving the lower bound for all `i : ℕ`, and
  `TREE_one`, `TREE_two` witnessing the sharpness of `n ≥ 3`).
* `literal_realizes`, `first_step_overshoot`, `first_step_overshoot_values`, and
  `first_step_recovery` are Proposition 2.10 and its index-2 recovery companion.
* `extension_agrees` and `main_of_clauses` (Corollary 2.11) show that the comparison holds for
  *any* functions extending `ϑ` (Definition 2.4), the fundamental sequences (Definition 2.6,
  clauses (H1)–(H4)) and the Hardy functions (equation (2.1)) on any larger domain `D`. It shows
  that the theorem does not depend on how these objects are constructed or truncated.
* `regular_descent_hardy` is the standalone Bachmann-free Regular Descent-to-Hardy Theorem
  of Section 5.

The definitions that a reader has to check against the paper are listed in `README.md`.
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
noncomputable abbrev TREE (n : ℕ) : ℕ := TreeLean.OrdinaryDiagonal.treeNumber n

/-- `TREE(n)` is the maximum described in Definition 2.3. -/
theorem TREE_spec (n : ℕ) : TreeLean.IsTREE n (TREE n) :=
  TreeLean.OrdinaryDiagonal.treeNumber_spec n

/-- The first uncountable ordinal `Ω`. -/
noncomputable abbrev Omega : Ordinal.{0} := TreeLean.FDW.big

/-- The collapsing function `ϑ` on the arguments `ξ ≤ Ω^ω·ω` (Definition 2.4). -/
noncomputable abbrev theta : Ordinal.{0} → Ordinal.{0} := TreeLean.FDW.collapse

/-- `Θ_k = ϑ(Ω^ω·k)`, the maximal order type of trees with `k ≥ 1` labels. -/
noncomputable abbrev Theta (k : ℕ) : Ordinal.{0} := theta (Omega ^ ω * k)

/-- `Λ = ϑ(Ω^ω·ω)`. -/
noncomputable abbrev Lambda : Ordinal.{0} := theta (Omega ^ ω * ω)

/-- The fundamental sequences `α{n}` of Definition 2.6. -/
noncomputable abbrev fs : TreeLean.FDW.LimitSteps := TreeLean.FDW.Codes.buchholzSteps

/-- The Hardy functions `H_α` along the fundamental sequences, equation (2.1). -/
noncomputable abbrev H (α : Ordinal.{0}) : ℕ → ℕ := TreeLean.FDW.hardy fs α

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
  TreeLean.FDW.Codes.buchholz_increasing (Lambda_eq ▸ hα) hl

theorem fs_cofinal {α : Ordinal.{0}} (hα : α ≤ Lambda) (hl : Order.IsSuccLimit α)
    {β : Ordinal.{0}} (hβ : β < α) : ∃ n, β < fs.bracket α n :=
  TreeLean.FDW.buchholz_cofinal (Lambda_eq ▸ hα) hl hβ

/-! ## Theorem 2.8 -/

/-- **Theorem 2.8.** For every `n ≥ 3`, `H_Λ(n-2) < TREE(n) < H_Λ(n-1)`. -/
theorem main {n : ℕ} (hn : 3 ≤ n) : H Lambda (n - 2) < TREE n ∧ TREE n < H Lambda (n - 1) := by
  rw [Lambda_eq]; exact TreeLean.FDW.adjacent_hardy_inputs hn

/-- Lower bound for all `i : ℕ` (Theorem 6.1 and remark after Theorem 2.8). -/
theorem main_lower (i : ℕ) : H Lambda i < TREE (i + 2) := by
  rw [Lambda_eq]; exact TreeLean.FDW.hardy_lt_TREE_add_two i

theorem TREE_one : TREE 1 = 1 := TreeLean.OrdinaryDiagonal.treeNumber_one

theorem TREE_two : TREE 2 = 3 := TreeLean.OrdinaryDiagonal.treeNumber_two

/-! ## Corollary 2.11: invariance under extensions of `ϑ`

The fundamental sequences are constructed in the development along notations. The next
theorems show that any collapsing function `f` extending Definition 2.4 on a larger domain `D`
(in particular the full Bachmann–Howard domain of FDW 2024), together with any sequences `s`
and Hardy functions `Hf` satisfying (H1)–(H4) and (2.1) up to `f(Ω^ω·ω)`, gives the same
ordinal `Λ` and the same Hardy functions up to `Λ`, so Theorem 2.8 transfers verbatim. -/

theorem extension_agrees {s : TreeLean.FDW.LimitSteps} {D : Set Ordinal.{0}}
    {f : Ordinal.{0} → Ordinal.{0}} {Hf : Ordinal.{0} → ℕ → ℕ}
    (hf : TreeLean.FDW.Published.CollapseOn D f) (hs : TreeLean.FDW.Published.BracketsOn s D f)
    (hH : TreeLean.FDW.Published.HardyOn Hf s (f (Omega ^ ω * ω))) :
    f (Omega ^ ω * ω) = Lambda ∧ ∀ α ≤ Lambda, ∀ n, Hf α n = H α n :=
  ⟨TreeLean.FDW.agrees_of_least_candidates hf.least _ le_rfl,
    fun _ hα n => TreeLean.FDW.Published.hardy_agrees hf hs hH (Lambda_eq ▸ hα) n⟩

theorem main_of_clauses {s : TreeLean.FDW.LimitSteps} {D : Set Ordinal.{0}}
    {f : Ordinal.{0} → Ordinal.{0}} {Hf : Ordinal.{0} → ℕ → ℕ}
    (hf : TreeLean.FDW.Published.CollapseOn D f) (hs : TreeLean.FDW.Published.BracketsOn s D f)
    (hH : TreeLean.FDW.Published.HardyOn Hf s (f (Omega ^ ω * ω))) {n : ℕ} (hn : 3 ≤ n) :
    Hf (f (Omega ^ ω * ω)) (n - 2) < TREE n ∧ TREE n < Hf (f (Omega ^ ω * ω)) (n - 1) :=
  (TreeLean.FDW.Published.tree_comparison hf hs hH).1 n hn

/-- The development's `ϑ` satisfies the defining condition of Definition 2.4. -/
theorem theta_clauses : TreeLean.FDW.Published.CollapseOn (Set.Iic (Omega ^ ω * ω)) theta :=
  TreeLean.FDW.Published.interval_collapse

/-- Proposition 2.7, existence: the sequences `fs` satisfy the clauses (H1)–(H4). -/
theorem fs_clauses : TreeLean.FDW.Published.BracketsOn fs (Set.Iic (Omega ^ ω * ω)) theta :=
  TreeLean.FDW.Published.buchholz_brackets

/-- The Hardy functions `H` satisfy equation (2.1) along the sequences `fs`. -/
theorem H_clauses : TreeLean.FDW.Published.HardyOn H fs Lambda :=
  TreeLean.FDW.Published.buchholz_hardyOn

/-! ## Supporting statements and Proposition 2.10 -/

/-- Lemma 3.2 (first leaf). `maxLength k N` is `L_k(N)` of Definition 2.3. -/
theorem first_leaf (k : ℕ) : TREE (k + 1) = 1 + TreeLean.OrdinaryDiagonal.maxLength k 1 :=
  TreeLean.OrdinaryDiagonal.treeNumber_succ k

/-- Exact maximal order type of finite `(k + 1)`-labelled trees: there is an ordinal rank
starting at `Θ_{k+1} = ϑ(Ω^ω · (k + 1))` that strictly decreases along every bad extension,
and no strictly decreasing rank starts below `Θ_{k+1}`. -/
theorem rank_exact (k : ℕ) :
    (∃ ρ : List (Tree (Fin (k + 1))) → Ordinal.{0},
      ρ [] = Theta (k + 1) ∧
      ∀ s x, TreeLean.BadR Embeds (s ++ [x]) → ρ (s ++ [x]) < ρ s) ∧
    (∀ ρ : List (Tree (Fin (k + 1))) → Ordinal.{0},
      (∀ s x, TreeLean.BadR Embeds (s ++ [x]) → ρ (s ++ [x]) < ρ s) →
      Theta (k + 1) ≤ ρ []) :=
  ⟨TreeLean.C.finite_label_rank k, TreeLean.FDW.ThetaCode.tree_rank_lower k⟩

/-- The recursive embedding is the label- and infimum-preserving embedding of Kruskal's
theorem (remark after Definition 2.2). -/
theorem embeds_iff {L : Type} {s t : Tree L} : Embeds s t ↔ TreeLean.T.InfEmb s t :=
  TreeLean.T.emb_iff_infEmb

/-- Proposition 2.10(1): without clause (H4e) at the diagonal ordinals `ϑ(Ω^ω·(n-1) + Ω^n)`,
every function `h` with `h(0) = 1` and `h(n) ≥ 2n` for `n > 0` is realized as `H_Λ` by a
strictly increasing cofinal system satisfying all remaining clauses. -/
theorem literal_realizes (h : ℕ → ℕ) (hz : h 0 = 1) (lo : ∀ n > 0, 2 * n ≤ h n) :
    ∃ s : TreeLean.FDW.LimitSteps,
      (∀ a ≤ Lambda, Order.IsSuccLimit a → StrictMono (s.bracket a)) ∧
      (∀ a ≤ Lambda, Order.IsSuccLimit a → ∀ b < a, ∃ n, b < s.bracket a n) ∧
      TreeLean.FDW.Literal.BracketsAway s ∧
      TreeLean.FDW.hardy s Lambda = h := by
  rw [Lambda_eq]
  exact TreeLean.FDW.Literal.realizes_profile h hz lo

/-- Proposition 2.10(2): for `α = Θ_{q+1}`, `x = i+1` and `γ = α{i+2}`, the ordinal `γ` is a limit
with `γ{1} < α{x} < γ < α`. So the inequality `α{x} ≤ γ{1}` fails for the sequences of
Definition 2.6. -/
theorem first_step_overshoot (q i : ℕ) :
    Order.IsSuccLimit (fs.bracket (Theta (q + 1)) (i + 2)) ∧
    fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 1 < fs.bracket (Theta (q + 1)) (i + 1) ∧
    fs.bracket (Theta (q + 1)) (i + 1) < fs.bracket (Theta (q + 1)) (i + 2) ∧
    fs.bracket (Theta (q + 1)) (i + 2) < Theta (q + 1) := by
  have h := TreeLean.FDW.finite_level_first_overshoot q i
  exact ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩

/-- The values in the instance `q = i = 0` of Proposition 2.10(2): `Θ_1{1} = ϑ(Ω)`,
`Θ_1{2} = ϑ(Ω²)` and `ϑ(Ω²){1} = 1 < ϑ(Ω)`. -/
theorem first_step_overshoot_values :
    fs.bracket (Theta 1) 1 = theta Omega ∧ fs.bracket (Theta 1) 2 = theta (Omega ^ 2) ∧
    fs.bracket (theta (Omega ^ 2)) 1 = 1 ∧ 1 < theta Omega :=
  TreeLean.FDW.first_level_values

/-- Index-2 recovery at every counterexample instance of `first_step_overshoot`:
for `α = Θ_{q+1}`, `x = i + 1`, and `γ = α{i + 2}`, the next entry satisfies
`γ{2} = ϑ(Ω^ω·q + Ω^{i+1}·Θ_q) ≥ α{x}` (with equality at `q = 0` and strict inequality for `q ≥ 1`). -/
theorem first_step_recovery (q i : ℕ) :
    fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 2 =
      theta (Omega ^ ω * q + Omega ^ (i + 1) * Theta q) ∧
    fs.bracket (Theta (q + 1)) (i + 1) ≤ fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 2 ∧
    (0 < q → fs.bracket (Theta (q + 1)) (i + 1) <
      fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 2) ∧
    (q = 0 → fs.bracket (Theta (q + 1)) (i + 1) =
      fs.bracket (fs.bracket (Theta (q + 1)) (i + 2)) 2) :=
  TreeLean.FDW.finite_level_second_recovery q i

/-- **Regular Descent-to-Hardy Theorem (Bachmann-free length-function theorem, Section 5).**
For any strictly descending sequence `α : Fin (L + 1) → Ordinal.{0}` below `Λ` whose
checkpoints `ϑ(Ω + α_i)` admit written terms of cost at most `(B_i - 10) / 2` with
sub-`f_3` budget growth `B_{i+1} ≤ f_3(y)` for all `y > B_i`, and any `β` with
`ϑ(Ω + α_0) · 2 < β < Λ` and `B_0 ≤ w`, the descent length satisfies `w + L < H_β(w)`. -/
theorem regular_descent_hardy {L : ℕ} {β : Ordinal.{0}}
    (α : Fin (L + 1) → Ordinal.{0}) (B : Fin (L + 1) → ℕ)
    (hβ_lt : β < Lambda)
    (hα_lt : theta (Omega + α ⟨0, Nat.succ_pos L⟩) * 2 < β)
    (hbound : ∀ i, α i < Lambda)
    (hdesc : ∀ i (hi : i < L), α ⟨i + 1, by omega⟩ < α ⟨i, by omega⟩)
    (hwrite : ∀ i, ∃ t : TreeLean.PublishedHardy.Term false,
      TreeLean.FDW.denote t = theta (Omega + α i) ∧
      2 * TreeLean.PublishedHardy.cost t + 10 ≤ B i)
    (hstep : ∀ i (hi : i < L) y, B ⟨i, by omega⟩ < y →
      B ⟨i + 1, by omega⟩ ≤ TreeLean.FDW.fgh 3 y)
    {w : ℕ} (hw : B ⟨0, Nat.succ_pos L⟩ ≤ w) :
    w + L < H β w := by
  rw [Lambda_eq] at hβ_lt hbound
  exact TreeLean.FDW.regular_descent_below α B hβ_lt hα_lt hbound hdesc hwrite hstep hw

end TreeHardy
