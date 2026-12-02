# TREE between two consecutive values of the Hardy function

This repository contains the Lean 4 formalization that accompanies the paper

> Yusuke Hayashi, *TREE between two consecutive values of the Hardy function at
> ϑ(Ω^ω ω)*, 2026. (arXiv link to be added.)

The main theorem is

```text
H_Λ(n−2) < TREE(n) < H_Λ(n−1)      for every n ≥ 3,      Λ = ϑ(Ω^ω ω),
```

where `TREE` is Friedman's function and `H_α` is the Hardy hierarchy along the
fundamental sequences of Fernández-Duque and Weiermann (2024) for the collapsing
function `ϑ`. The bounds are adjacent: `n−1` is the least argument at which `H_Λ`
reaches `TREE(n)`. At a fixed level `Θ_k`, the least label count reaching `H_{Θ_k}(x)`
is `k+2` for every `2 ≤ x ≤ H_Λ(k−1)` and `k ≥ 2`. Even `H_{ω^ω}(TREE(n))` is
strictly below `H_Λ(n−1)` for `n ≥ 3`.

The entire proof is carried out in a **Zero-Syntax Semantic Normal Form** directly
on Mathlib's `Ordinal.{0}` inside the single collapsing system `ϑ` on `[0, Ω^ω·ω]`:
it introduces no auxiliary Veblen hierarchy, no intermediate syntactic term types or
markers, no cross-system translations, and the main bounds avoid combinatorial case splits (`t₀` leaf vs
edge, `n ≤ 12` vs `n ≥ 13`, or `i = 2` vs `i ≥ 3`), measuring ordinal complexity in
both directions by one intrinsic ordinal norm `norm : Ordinal.{0} → ℕ`.

## Where to look

[`TreeHardy.lean`](TreeHardy.lean) states the results of the paper with the paper's
numbering, and [`TreeLean/Spec.lean`](TreeLean/Spec.lean) (which imports only Mathlib
and zero proof modules) collects every specification definition referenced in those
statements. All other files in [`TreeLean/`](TreeLean) are proofs.

| Paper | Lean (`TreeHardy.…`) |
|---|---|
| Definition 2.1–2.3: trees, embedding, `TREE` | `Tree`, `Embeds`, `TREE`, `TREE_spec` |
| Definition 2.4: `ϑ`, `Θ_k`, `Λ` | `theta`, `Theta`, `Lambda`, `Lambda_eq_sup` |
| Lemma 2.5(1) | `theta_nat` |
| Definition 2.6 and (2.1): `α{n}`, `H_α` | `fs`, `H` |
| Proposition 2.7 | `fs_clauses`, `H_clauses` (existence), `extension_agrees` (uniqueness), `fs_strictMono`, `fs_cofinal` |
| **Theorem 2.8** | **`main`** (lower bound for all `i`: `main_lower`) |
| `TREE(1) = 1`, `TREE(2) = 3` | `TREE_one`, `TREE_two` |
| Corollary 2.9(1), fixed levels and least label count | `level_at_one`, `level_upper`, `level_lower`, `level_lower_of_le_TREE`, `least_labels_at_level` |
| Corollary 2.9(2), ordinal minimality for all inputs up to `H_Λ(n−3)` | `ordinal_minimality_uniform`, `finite_composition_below` (finite-power specialization: `ordinal_minimality`) |
| Corollary 2.9(3), diagonal Ackermann gap | `ackermann_gap`, `ackermann_interleaving` |
| Proposition 2.11(1), exact set of realizable profiles | `literal_realizes_iff` (construction: `literal_realizes`) |
| Proposition 2.11(2) (failure of `α{x} ≤ γ{1}` at every finite level) | `first_step_overshoot` |
| Corollary 2.12 (invariance under extensions of `ϑ`) | `extension_agrees`, `main_of_clauses` |
| Lemma 3.2 (first leaf) | `first_leaf` |
| Section 5 (intrinsic ordinal norm & Regular Descent-to-Hardy Theorem) | `norm`, `regular_descent_hardy` |
| remark after Definition 2.2 | `embeds_iff` |

Section 7 of the paper relates the lemmas of Sections 4–6 to the files in `TreeLean/`.

## How to audit the trusted base (single-file `TreeLean/Spec.lean`, no need to read the proof scripts)

A skeptical reader does **not** need to trust the informal proofs in the paper or the proof
scripts in `TreeLean/`. Every definition appearing in the public theorem statements lives in a
single zero-proof-import file, [`TreeLean/Spec.lean`](TreeLean/Spec.lean). Assuming only the
Lean 4 kernel and Mathlib, verifying that no definition has been weakened or made vacuous
reduces to inspecting `TreeLean/Spec.lean`, `TreeHardy.lean`, and `Audit.lean`:

| What to check | File and lines | Declarations to read |
|---|---|---|
| Trees, size, recursive & inf-preserving embeddings, `Bad`, `IsTREE`, `BadWL`, `maxLength` | [`TreeLean/Spec.lean`](TreeLean/Spec.lean#L27-L106), [`L173-L174`](TreeLean/Spec.lean#L173-L174) | `T`, `T.size`, `T.Emb`, `T.label`, `T.at?`, `T.lcp`, `T.IsInfEmb`, `T.InfEmb`, `Bad`, `IsTREE`, `BadWL`, `maxLength` |
| Uncountable base `Ω = ω₁`, base-`Ω` digits, and collapsing function `ϑ` (Def. 2.4) | [`TreeLean/Spec.lean`](TreeLean/Spec.lean#L116-L146) | `dig`, `omegaOne`, `big`, `weight`, `endpoint`, `affordable`, `candidates`, `collapse`, `limitOrdinal` |
| Hardy recursion (2.1) and finite FGH `f_k` | [`TreeLean/Spec.lean`](TreeLean/Spec.lean#L149-L161) | `LimitSteps`, `hardy`, `fgh` |
| Intrinsic ordinal norm `N(α)` (Def. 5.2, for `regular_descent_hardy`) | [`TreeLean/Spec.lean`](TreeLean/Spec.lean#L180-L201) | `norm` |
| Defining clauses (H1)–(H4), `HardyOn`, and diagonal guard (Def. 2.6, Prop. 2.11(1)) | [`TreeLean/Spec.lean`](TreeLean/Spec.lean#L204-L280) | `Multiple`, `Fixed`, `Multiple.step`, `principalStep`, `CollapseOn`, `BracketsOn`, `HardyOn`, `diagonal`, `BracketsAway` |
| Public theorem statements & non-vacuity witnesses | [`TreeHardy.lean`](TreeHardy.lean) | `TREE_spec`, `main`, `ordinal_minimality`, `extension_agrees`, `main_of_clauses`, `theta_clauses`, `fs_clauses`, `H_clauses`, `fs_strictMono`, `fs_cofinal`, `first_leaf`, `embeds_iff`, `literal_realizes`, `first_step_overshoot`, `regular_descent_hardy` |
| Axiom check on all public theorems | [`Audit.lean`](Audit.lean) | `#print axioms` for every theorem in `TreeHardy.lean` |

Why this rules out hidden assumptions or vacuous clauses:

* `TREE_spec` guarantees `IsTREE n (TREE n)` directly (so `TREE n` really is the exact maximum length, without presupposing Kruskal's theorem), `first_leaf` characterizes `maxLength k 1` directly via `IsGreatest` and `BadWL`, and `embeds_iff` verifies that `Embeds` agrees with Friedman's label- and infimum-preserving vertex injection.
* The fundamental sequences `fs` (`Semantic.semSteps`) are constructed directly on `Ordinal.{0}` by well-founded transfinite recursion, which a reader does **not** need to inspect: `theta_clauses`, `fs_clauses`, and `H_clauses` prove that the concrete witnesses satisfy `CollapseOn`, `BracketsOn`, and `HardyOn` (non-vacuity), `fs_strictMono` and `fs_cofinal` verify strict monotonicity and cofinality at every limit `α ≤ Λ`, and `extension_agrees` and `main_of_clauses` transfer Theorem 2.8 and Corollary 2.9 to **every** tuple `(f, s, Hf)` satisfying those printed clauses (with `Fixed` transcribed word-for-word from Section 2.3).

Only one remark in the paper is not formalized, and it is never used in a proof: that
Definition 2.6 agrees with the definitions printed by Fernández-Duque and Weiermann,
which is a matter of reading their paper (Section 2.5 of our paper).

## Building and verifying locally

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

The development uses Lean `v4.36.0` and Mathlib `v4.36.0` (26 Lean source files,
plus `Audit.lean`). It contains no `sorry`, no `axiom` declarations, no `unsafe`, no
`native_decide`, no `implemented_by`, and no `@[extern`. `Audit.lean` prints the axioms of
all 30 public theorems in `TreeHardy.lean`, each depending only on `propext`,
`Classical.choice`, and `Quot.sound`. The CI workflow
([`.github/workflows/build.yml`](.github/workflows/build.yml)) enforces both checks.

## AI generation and authorship disclosure

This repository and the accompanying manuscript were produced through an AI-driven workflow:
under the human author's problem formulation, direction, and execution management, large
language models — specifically Claude (Anthropic), ChatGPT/Codex (OpenAI), and Gemini
(Google) — carried out the proof search, Lean 4 formalization and refactoring, and the full
drafting and editing of the manuscript text, and also assisted with checking the
correspondence between the prose and the Lean specifications.

Because both the proof scripts and the manuscript prose were written by AI, the informal
exposition in the paper should not be treated as an independent human-verified proof. The
mathematical reliability of the theorems rests entirely on the Lean 4 kernel, Mathlib, the
axiom audit above, and direct inspection of [`TreeLean/Spec.lean`](TreeLean/Spec.lean) and
[`TreeHardy.lean`](TreeHardy.lean). The human author takes full responsibility for releasing
the paper and the formal artifact. No external grants or subsidized software/tool access
supported this work.

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
