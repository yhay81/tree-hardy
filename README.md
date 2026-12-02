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
reaches `TREE(n)`.

## Where to look

[`TreeHardy.lean`](TreeHardy.lean) states the results of the paper with the paper's
numbering. It is the only file a reader needs to check against the paper; all files in
[`TreeLean/`](TreeLean) are proofs.

| Paper | Lean (`TreeHardy.…`) |
|---|---|
| Definition 2.1–2.3: trees, embedding, `TREE` | `Tree`, `Embeds`, `TREE`, `TREE_spec` |
| Definition 2.4: `ϑ`, `Θ_k`, `Λ` | `theta`, `Theta`, `Lambda` |
| Lemma 2.5(1) | `theta_nat` |
| Definition 2.6 and (2.1): `α{n}`, `H_α` | `fs`, `H` |
| Proposition 2.7 | `fs_clauses`, `H_clauses` (existence), `extension_agrees` (uniqueness), `fs_strictMono`, `fs_cofinal` |
| **Theorem 2.8** | **`main`** (lower bound for all `i`: `main_lower`) |
| Corollary 2.9(1) (least Hardy input, `TREE(3) < H_Λ(2)`) | `least_input`, `least_input_two`, `TREE_three` |
| Corollary 2.9(2) (dual bracketing, least label count) | `dual_bracketing`, `least_labels`, `least_labels_zero`, `least_labels_one` |
| Corollary 2.9(3) (strict monotonicity of `H_Λ`) | `H_Lambda_strictMono` |
| **Proposition 2.10** (eventual dominance below `Λ`) | **`dominates_below`** |
| `TREE(1) = 1`, `TREE(2) = 3` | `TREE_one`, `TREE_two` |
| Proposition 2.12(1) (indeterminacy without Convention 2.11) | `literal_realizes` |
| Proposition 2.12(2) (the inequality `α{x} ≤ γ{1}` fails) | `first_step_overshoot`, `first_step_overshoot_values` |
| Corollary 2.13 (invariance under extensions of `ϑ`) | `extension_agrees`, `main_of_clauses` |
| Lemma 3.2 (first leaf) | `first_leaf` |
| Lemma 3.4 | `Theta_eq_levelBase`, `Lambda_eq_sup` |
| Remark 4.7 (least rank) | `rank_exact` |
| remark after Definition 2.2 | `embeds_iff` |

Section 7 of the paper relates the lemmas of Sections 4–6 to the files in `TreeLean/`.

## How to audit the trusted base (no need to read the 22,700-line proof)

A skeptical reader does **not** need to trust the informal proofs in the paper or the proof
scripts in `TreeLean/`. Assuming only the Lean 4 kernel and Mathlib, verifying that no
definition has been weakened or made vacuous reduces to inspecting roughly 150 lines of
specification code across the following exact line ranges:

| What to check | File and lines | Declarations to read |
|---|---|---|
| Trees, size, embedding, `Bad`, `IsTREE` | [`TreeLean/Spec/Defs.lean`](TreeLean/Spec/Defs.lean#L14-L57) | `T`, `T.size`, `T.Emb`, `Bad`, `IsTREE` |
| Equivalence with Friedman's inf-preserving embedding | [`TreeLean/Check/InfEmb.lean`](TreeLean/Check/InfEmb.lean#L21-L38), [`L323`](TreeLean/Check/InfEmb.lean#L323) | `at?`, `lcp`, `IsInfEmb`, `InfEmb`, `emb_iff_infEmb` |
| Uncountable base `Ω = ω₁` and base-`Ω` digits | [`TreeLean/Ordinal/Theta.lean`](TreeLean/Ordinal/Theta.lean#L362), [`L992`](TreeLean/Ordinal/Theta.lean#L992) | `dig`, `omegaOne` |
| Collapsing function `ϑ` (Def. 2.4) | [`TreeLean/Ordinal/PublishedCollapse.lean`](TreeLean/Ordinal/PublishedCollapse.lean#L16-L34) | `big`, `weight`, `endpoint`, `affordable`, `candidates`, `collapse` |
| Hardy recursion (2.1) | [`TreeLean/Ordinal/HardyRun.lean`](TreeLean/Ordinal/HardyRun.lean#L19-L25) | `LimitSteps`, `hardy` |
| Defining clauses (H1)–(H4) and `HardyOn` (Def. 2.6) | [`TreeLean/Proof/PublishedHardyIdentification.lean`](TreeLean/Proof/PublishedHardyIdentification.lean#L17-L53), [`L82-L86`](TreeLean/Proof/PublishedHardyIdentification.lean#L82-L86), [`L227-L235`](TreeLean/Proof/PublishedHardyIdentification.lean#L227-L235), [`L280-L283`](TreeLean/Proof/PublishedHardyIdentification.lean#L280-L283) | `Multiple`, `Fixed`, `Multiple.step`, `principalStep`, `CollapseOn`, `BracketsOn`, `HardyOn` |
| Public theorem statements & non-vacuity witnesses | [`TreeHardy.lean`](TreeHardy.lean#L37-L233) | `TREE_spec`, `main`, `dominates_below`, `extension_agrees`, `main_of_clauses`, `theta_clauses`, `fs_clauses`, `H_clauses`, `fs_strictMono`, `fs_cofinal`, `embeds_iff`, `literal_realizes`, `first_step_overshoot` |
| Axiom check on all 30 public theorems | [`Audit.lean`](Audit.lean) | `#print axioms` for every theorem in `TreeHardy.lean` |

Why this rules out hidden assumptions or vacuous clauses:

* `TREE_spec` guarantees `IsTREE n (TREE n)` directly (so `TREE n` really is the exact maximum length, without presupposing Kruskal's theorem), and `embeds_iff` verifies that `Embeds` agrees with Friedman's label- and infimum-preserving vertex injection.
* The fundamental sequences `fs` are constructed internally along normal notations, which a reader does **not** need to inspect: `theta_clauses`, `fs_clauses`, and `H_clauses` prove that the concrete witnesses satisfy `CollapseOn`, `BracketsOn`, and `HardyOn` (non-vacuity), `fs_strictMono` and `fs_cofinal` verify strict monotonicity and cofinality at every limit `α ≤ Λ`, and `main_of_clauses` proves Theorem 2.8 for **every** tuple `(f, s, Hf)` satisfying those printed clauses.

Two statements of the paper are not formalized, and neither is used in a proof: that
Definition 2.6 agrees with the definitions printed by Fernández-Duque and Weiermann,
which is a matter of reading their paper (Section 2.5 of our paper), and the
identification of `Θ_k` with the maximal order type of trees with `k` labels (Remark 4.7).

## Building and verifying locally

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

The development uses Lean `v4.36.0` and Mathlib `v4.36.0`. It contains no `sorry`, no
`axiom` declarations, no `unsafe`, no `native_decide`, no `implemented_by`, and no
`@[extern`. `Audit.lean` prints the axioms of all 30 public theorems in `TreeHardy.lean`,
each depending only on `propext`, `Classical.choice`, and `Quot.sound`. The CI workflow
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
axiom audit above, and direct inspection of the ~150 lines of specification code listed in
the audit table. The human author takes full responsibility for releasing the paper and the
formal artifact. No external grants or subsidized software/tool access supported this work.

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
