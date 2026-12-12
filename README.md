# Hardy bounds for consecutive values of Friedman's TREE function

The manuscript and its Lean 4 formalization are maintained together here.

> Yusuke Hayashi, *Hardy bounds for consecutive values of Friedman's TREE function*, 2026.

[Read the paper (PDF)](paper/tree-hardy.pdf) · [LaTeX source](paper/main.tex)

The manuscript can be built from this checkout alone using
`./paper/build.sh` (pdfLaTeX and latexmk). This produces the preprint
`paper/main.pdf`, the TeX submission archive, and both journal review copies
(`paper/jsl.pdf`, `paper/jlc.pdf`).
For every k ≥ 1, put T = TREE(k+1), Y = TREE(k+2), and Θ_k = ϑ(Ω^ω·k).
Theorem 2.8 proves

    T < H_{Θ_k}(x) < Y      (2 ≤ x ≤ T),

so exactly k+2 labels are required to reach the fixed-level value throughout
2 ≤ x ≤ T. The case k = 1 is included (Θ_1 is the small Veblen ordinal and
T = TREE(2) = 3), and H_{Θ_1}(x) < TREE(3) holds for every x ≤ 15. The endpoint
Λ = sup_k Θ_k satisfies H_Λ(n−2) < TREE(n) < H_Λ(n−1) for every n ≥ 3.

Theorem 2.9 locates Y between the levels Θ_k and Θ_{k+1}. With
σ_k = ϑ(Ω^ω·k + Θ_k) and τ_k = ϑ(Ω^ω·k + Θ_k^ω), for every k ≥ 2,

    H_{σ_k}(x) < Y < H_{τ_k}(w)      (x ≤ T, w ≥ 7),

in particular at x = w = T; the upper bound also holds for k = 1. The two
indices bound the maximal order types of the trees that avoid a two-vertex
tree with distinct labels (σ_k) or equal labels (τ_k). Equality at some index
between Θ_k and τ_k at any input x ≥ 5 would require Y to have the form t·2^t
for some t > x.

The upper bounds iterate a weight-nonincreasing residual map on mixed-arity tree
quasi-orders. The lower construction combines an order-reflecting tree code, a one-label
clock, an explicit 16-tree two-label opening for k = 1 (TREE(3)), and an amplified
opening for k ≥ 2, so the codes fit the vertex bound even for input T. Section 2
specifies the extension of the fundamental-sequence clauses at uncountable terminal
parts and exhibits counterexamples to the index-1 Bachmann inequality of
Fernández-Duque and Weiermann under that convention, while Section 5 proves directly
that shifting only the τ = Ω iteration removes them and still satisfies GoodFS.

Changing just the endpoint row preserves the fixed-level comparison. With
strictly increasing endpoint sampling f, f(0)=0, the endpoint reaches TREE(n)
exactly at the inputs x ≥ 2 with f(x) ≥ n−1. At a fixed k, a sufficiently large
shift of every row can reverse the lower inequality displayed above.
[Endpoint sampling](TreeLean/Check/LevelSampling.lean)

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

[`TreeHardy.lean`](TreeHardy.lean) gives the public statements in the paper's order. Each
public theorem formalizes a statement of the paper, and Section 7 of the paper lists them
side by side.
[`TreeLean/Spec.lean`](TreeLean/Spec.lean) defines the embedding, the ordinal
operations, and the conditions specifying the hierarchy and the maximum tree
sequence length. The proof modules construct witnesses satisfying these conditions.

| Statement | Declarations in the formalization |
|---|---|
| Tree size, unordered embedding and maximal length | TreeHardy.TREE_spec, maxLength_spec, embeds_iff, first_leaf |
| Collapse and fundamental sequences | theta_clauses, fs_clauses, H_clauses, extension_agrees, main_of_clauses |
| Theorem 2.8, fixed-level and endpoint bounds (k ≥ 1) | level_upper, level_lower_full, main, main_lower |
| Small Veblen ordinal lower bound for TREE(3) (x ≤ 15) | level_lower_three, level_lower_three_of_goodFS |
| Theorem 2.9, two-vertex residual window (σ_k, τ_k) | true_residual_between, secondMarker_lower_of_norm_step, true_residual_upper_of_goodFS, true_residual_tree_step, interval_output |
| Corollary 2.10, exact label count and uniform minimality | least_labels_at_level, level_at_one, ordinal_minimality_uniform, finite_composition_below |
| Remark 2.11, resampling and fixed-level reversal | endpoint_sampling_reaches_iff, endpoint_sampling_even_isLeast, shifted_level_counterexample |
| Index-1 counterexamples and allowable diagonal profiles | literal_realizes, first_step_overshoot, second_step_no_overshoot |
| Marker upper bound at b_k (w ≥ 16) | marker_upper_of_goodFS |
| Form with an arbitrary five-axiom system | level_upper_of_goodFS, main_of_goodFS, ordinal_minimality_of_goodFS, true_residual_tree_step_of_goodFS |
| Second distinct five-axiom system (shifted τ = Ω) | fsShiftOmega_goodFS, fsShiftOmega_ne_fs, fsShiftOmega_no_first_overshoot |

The marker bound and the bound at τ_k' use G3 and G4 alone. The level upper estimate and
the bound at τ_k use G3, G4 and G5. The clocked simulations and the fixed-level lower
estimates use only G2.
[Exact hypotheses and proof modules](paper/sec07-formal.tex) ·
[Specification](TreeLean/Spec.lean) · [Axiom audit](Audit.lean)

## Building and verifying locally

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

The toolchain and Mathlib are pinned at v4.36.0. The audit covers the public
theorems and the weaker hypotheses used by the paper. CI compares the theorem
list with the audit and checks the kernel-reported axiom sets against propext,
Classical.choice and Quot.sound. [CI workflow](.github/workflows/build.yml)

## AI generation and authorship disclosure

This repository and the accompanying manuscript were produced through an AI-driven workflow:
under the human author's problem formulation, direction, and execution management, large
language models carried out the proof search, Lean 4 formalization and refactoring, and the full
drafting and editing of the manuscript text, and also assisted with checking the
correspondence between the prose and the Lean specifications. The tools used included Claude Fable 5.2
and Claude Opus 5.5 (Anthropic), ChatGPT-6.2 Astro and Codex (OpenAI, with
`gpt-6.2-astra` in the Codex run logs), and Gemini 4 Neon (Google).

The author's personal review of the revised proofs, specifications and source
attributions is pending. The audit checks dependencies of formal statements.
The comparison with published mathematical definitions is documented in Section 2.
The author is responsible for the manuscript and the formal artifact.
No external grants or subsidized software/tool access supported this work.

## License

The Lean formalization is distributed under the [Apache License 2.0](LICENSE).
The author selects the distribution license for the manuscript separately on arXiv.
