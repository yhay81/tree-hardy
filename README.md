# TREE between two consecutive values of the Hardy function

The manuscript and its Lean 4 formalization are maintained together here.

> Yusuke Hayashi, *TREE between two consecutive values of the Hardy function at
> ϑ(Ω^ω ω)*, 2026.

[Read the paper (PDF)](paper/tree-hardy.pdf) · [LaTeX source](paper/main.tex)

The manuscript can be built from this checkout alone using
`./paper/build.sh` (pdfLaTeX and latexmk). This produces the preprint
`paper/main.pdf`, the TeX submission archive, and the journal review copy.
Sections 4–7 and the Lean sources are synchronized at commit
[`fe9da25`](https://github.com/yhay81/tree-hardy/tree/fe9da25b3d48e67fb798f3d0c14172bec368a110),
using the weight-nonincreasing normed quasi-order calculus (`TreeLean/Semantic/NQO.lean`),
the five-axiom `GoodFS` interface, and the `ϑ`-free regular descent-to-Hardy theorem.

The main theorem (Theorem 2.8) says that one evaluation of the Hardy hierarchy carries
each value of `TREE` to the next. For every `k ≥ 2`:

```text
(1) Hardy step:         H_{Θ_k}(TREE(k+1)) < TREE(k+2) < H_{b_k}(TREE(k+1)),
(2) levels and markers: TREE(k+1) < H_{Θ_k}(x) < TREE(k+2) < H_{b_k}(w)  for 2 ≤ x ≤ TREE(k+1), w ≥ 83,
```

and for every `n ≥ 3`:

```text
(3) consecutive inputs: H_Λ(n−2) < TREE(n) < H_Λ(n−1),
```

where `Θ_k = ϑ(Ω^ω·k)`, `b_k = ϑ(Ω^ω·k + Ω)`, and `Λ = ϑ(Ω^ω ω)`. The two indices in (1)
differ only in the countable part of their collapse arguments, and neither (1) nor (2)
refers to the top row `Λ{x} = Θ_x`. The bound `H_{Θ_k}(x) < TREE(k+2)` for inputs up to
`TREE(k+1)` comes from an amplified opening: a one-label clock block inserted after a
`TREE(k+1)`-long opening raises the size budget of the trees that encode the Hardy
computation (Proposition 6.7).

Here `TREE` is Friedman's function on finite unordered trees. The Hardy hierarchy
uses the fundamental sequences in Definition 2.6 of the paper. On the initial
segment through Λ, Convention 2.11 extends clauses (4) and (5) of Fernández-Duque
and Weiermann's Definition 6.2 to all collapse arguments there, following their
worked examples; Proposition 2.12 exhibits counterexamples at every positive finite level
to the index-1 Bachmann inequality of Theorem 8.1 of [FDW24]. For the canonical system,
the least input at which `H_Λ` reaches `TREE(n)` is `n−1` for every `n ≥ 3`.

By (2), at a fixed level `Θ_k` with `k ≥ 2` the least label count reaching
`H_{Θ_k}(x)` is `k+2` throughout `2 ≤ x ≤ TREE(k+1)`, while `H_{Θ_k}(1) = 2` for every
`k`. Even `H_{ω^ω}(TREE(n))` lies strictly below `H_Λ(n−1)` for `n ≥ 3`. Both proofs use the
same intrinsic norm on Mathlib ordinals (`Definition 5.2`). For the upper bound it
controls global strict regularity and residual norms directly without auxiliary term
notations; for the lower bound it controls the sizes of trees encoding the Hardy states.
Five abstract properties (`GoodFS`, Definition 5.4) suffice for the Hardy step
(`k ≥ 2`), the two-sided sandwich (`n ≥ 4`), level upper bounds (`n ≥ 2`, `y ≥ 2`),
uniform ordinal minimality below `Λ`, and the `ϑ`-free regular descent-to-Hardy theorem
(Theorem 5.6).

The endpoint can instead select level `Θ_{f(x)}` for a strictly increasing `f`
with `f(0)=0`. With the original sequences below Λ, an input reaches `TREE(n)`
exactly when `x ≥ 2` and `f(x)+1 ≥ n`, for `n ≥ 3` (Proposition 2.10).
Dropping the first entry of every limit sequence gives least input `n−2`.
Dropping it only below Λ gives `n−1`.
See [level sampling](TreeLean/Check/LevelSampling.lean),
[uniform shifts](TreeLean/Check/HardyShift.lean), and
[shifts below the endpoint](TreeLean/Check/ShiftStability.lean).

To change the fundamental sequence at any limit ordinal `λ`, import
`TreeLean.Ordinal.HardyRecursion` and open `TreeLean.FDW`. Given a system `s`
and a row with `row n < λ` for every `n`, `s.hardy_replaceRow_of_lt` gives
agreement below `λ`, and `s.hardy_replaceRow` evaluates the changed hierarchy
at `λ` as `hardy s (row n) n`. For systems supplied independently, use
`hardy_congr` with a proof that their limit rows agree through the starting
ordinal. For example, replacing the row at `ω` by `n ↦ n` or `n ↦ n+1`
gives `H_ω(n) = 2n` or `H_ω(n) = 2n+1`, respectively.
[Hardy recursion and changes of fundamental sequences](TreeLean/Ordinal/HardyRecursion.lean)

## Where to look

[`TreeHardy.lean`](TreeHardy.lean) gives the public statements.
[`TreeLean/Spec.lean`](TreeLean/Spec.lean) defines the embedding, the ordinal
operations, and the conditions specifying the hierarchy and the maximum tree
sequence length. The proof modules construct witnesses satisfying these conditions.

| Paper | Lean (`TreeHardy.…`) |
|---|---|
| Definition 2.1–2.3: trees, embedding, `TREE` | `Tree`, `Embeds`, `TREE`, `TREE_spec` |
| Definition 2.4: `ϑ`, `Θ_k`, `Λ` | `theta`, `Theta`, `Lambda`, `Lambda_eq_sup` |
| Lemma 2.5(1) | `theta_nat` |
| Definition 2.6 and (2.1): `α{n}`, `H_α` | `fs`, `H` |
| Proposition 2.7 | `fs_clauses`, `H_clauses` (existence), `extension_agrees` (uniqueness), `fs_strictMono`, `fs_cofinal` |
| **Theorem 2.8(1)** (Hardy step) | **`tree_step`**, `tree_step_of_goodFS` |
| Theorem 2.8(2) (levels and markers) | `level_window`, `marker_window`, `marker_upper_of_goodFS` |
| Theorem 2.8(3) (consecutive inputs) | `main` (lower bound for all `i`: `main_lower`) |
| `TREE(1) = 1`, `TREE(2) = 3` | `TREE_one`, `TREE_two` |
| Corollary 2.9(1), fixed levels and least label count | `level_at_one`, `level_upper`, `level_lower`, `level_lower_of_le_TREE`, `least_labels_at_level` |
| Corollary 2.9(2), ordinal minimality for all inputs up to `H_Λ(n−3)` | `ordinal_minimality_uniform`, `finite_composition_below` (finite-power specialization: `ordinal_minimality`) |
| Corollary 2.9(3), diagonal Ackermann gap | `ackermann_gap`, `ackermann_interleaving` |
| Proposition 2.10, resampling and shift stability | `Check/{LevelSampling,HardyShift,ShiftStability}.lean` |
| Proposition 2.12 (failure of `α{x} ≤ γ{1}` at every positive finite level) | `first_step_overshoot` |
| Remark 2.13, exact set of profiles without (H4e) on diagonal ordinals | `literal_realizes_iff` (construction: `literal_realizes`) |
| Corollary 2.14 (invariance under extensions of `ϑ`) | `extension_agrees`, `main_of_clauses` |
| Lemma 3.2 (first leaf) | `first_leaf` |
| Section 5 (intrinsic ordinal norm & Regular Descent-to-Hardy Theorem) | `norm`, `regular_descent_pad` (Theorem 5.6, `ϑ`-free), `regular_descent_hardy` (Remark 5.7) |
| Axiomatic 5-property fundamental-sequence interface (`GoodFS`, Definition 5.4) | `GoodFS`, `fs_goodFS`, `tree_step_of_goodFS`, `main_of_goodFS`, `level_upper_of_goodFS` (Theorem 5.11), `marker_upper_of_goodFS`, `ordinal_minimality_of_goodFS` |
| remark after Definition 2.2 | `embeds_iff` |

Tables 2 and 3 in Section 7 of the paper relate the statements of Sections 2–6 to the files
in `TreeLean/`.

## Checking the specification and the axioms

Read the mathematical definitions in `TreeLean/Spec.lean` alongside the public
characterizations in `TreeHardy.lean`. Running `Audit.lean` shows which axioms
their proofs use.

| What to check | File and lines | Declarations to read |
|---|---|---|
| Trees, size, recursive & inf-preserving embeddings, `Bad`, `IsTREE`, `BadWL`, `maxLength` | [`TreeLean/Spec.lean`](TreeLean/Spec.lean#L27-L106), [`L173-L174`](TreeLean/Spec.lean#L173-L174) | `T`, `T.size`, `T.Emb`, `T.label`, `T.at?`, `T.lcp`, `T.IsInfEmb`, `T.InfEmb`, `Bad`, `IsTREE`, `BadWL`, `maxLength` |
| Uncountable base `Ω = ω₁`, base-`Ω` digits, and collapsing function `ϑ` (Def. 2.4) | [`TreeLean/Spec.lean`](TreeLean/Spec.lean#L116-L146) | `dig`, `omegaOne`, `big`, `weight`, `endpoint`, `affordable`, `candidates`, `collapse`, `limitOrdinal` |
| Hardy recursion (2.1) and finite FGH `f_k` | [`TreeLean/Spec.lean`](TreeLean/Spec.lean#L149-L161) | `LimitSteps`, `hardy`, `fgh` |
| Intrinsic ordinal norm `N(α)` (Def. 5.2) | [`TreeLean/Spec.lean`](TreeLean/Spec.lean#L180-L201) | `norm` |
| Defining clauses (H1)–(H4), `HardyOn`, and diagonal guard (Def. 2.6, Rem. 2.13) | [`TreeLean/Spec.lean`](TreeLean/Spec.lean#L204-L280) | `Multiple`, `Fixed`, `Multiple.step`, `principalStep`, `CollapseOn`, `BracketsOn`, `HardyOn`, `diagonal`, `BracketsAway` |
| Minimal 5-axiom fundamental-sequence interface (Def. 5.4) | [`TreeLean/Spec.lean`](TreeLean/Spec.lean#L292-L302) | `GoodFS` |
| Public theorem statements & non-vacuity witnesses | [`TreeHardy.lean`](TreeHardy.lean#L35-L380) | All 40 public theorems in `TreeHardy.lean` |
| Axiom check on all public theorems | [`Audit.lean`](Audit.lean#L1-L45) | `#print axioms` for every theorem in `TreeHardy.lean` |

`TREE_spec` proves that `TREE n` is the maximum length for the stated size rule.
`embeds_iff` identifies the inductive embedding with label- and infimum-preserving
vertex injections.

For the Hardy hierarchy, `theta_clauses`, `fs_clauses` and `H_clauses` show that
the constructed witnesses satisfy the printed clauses. `extension_agrees` proves
agreement on the initial segment for every extension satisfying the hypotheses,
and `main_of_clauses` gives the two-sided bound for such an extension. Section 2.5
compares the paper's convention with the published definitions and examples.

## Building and verifying locally

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

The development uses Lean `v4.36.0` and Mathlib `v4.36.0` (23 Lean source files,
plus `Audit.lean`). It contains no `sorry`, no `axiom` declarations, no `unsafe`, no
`native_decide`, no `implemented_by`, and no `@[extern`. `Audit.lean` prints the axioms of
all 40 public theorems in `TreeHardy.lean`, each depending only on `propext`,
`Classical.choice`, and `Quot.sound`. The CI workflow
([`.github/workflows/build.yml`](.github/workflows/build.yml)) enforces both checks.

## AI generation and authorship disclosure

This repository and the accompanying manuscript were produced through an AI-driven workflow:
under the human author's problem formulation, direction, and execution management, large
language models carried out the proof search, Lean 4 formalization and refactoring, and the full
drafting and editing of the manuscript text, and also assisted with checking the
correspondence between the prose and the Lean specifications. The tools used included Claude Fable 5.2
and Claude Opus 5.5 (Anthropic), ChatGPT-6.2 Astro and Codex (OpenAI, with
`gpt-6.2-astra` in the Codex run logs), and Gemini 4 Neon (Google).

Because both the proof scripts and the manuscript prose were written by AI, the informal
exposition in the paper should not be treated as an independent human-verified proof. The
mathematical reliability of the theorems rests entirely on the Lean 4 kernel, Mathlib, the
axiom audit above, and direct inspection of [`TreeLean/Spec.lean`](TreeLean/Spec.lean) and
[`TreeHardy.lean`](TreeHardy.lean). The human author takes full responsibility for releasing
the paper and the formal artifact. No external grants or subsidized software/tool access
supported this work.

## License

The Lean formalization is distributed under the [Apache License 2.0](LICENSE).
The author selects the distribution license for the manuscript separately on arXiv.
