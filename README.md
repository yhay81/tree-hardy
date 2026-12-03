# Hardy bounds for consecutive values of Friedman's TREE function

The manuscript and its Lean 4 formalization are maintained together here.

> Yusuke Hayashi, *Hardy bounds for consecutive values of Friedman's TREE function*, 2026.

[Read the paper (PDF)](paper/tree-hardy.pdf) · [LaTeX source](paper/main.tex)

The manuscript can be built from this checkout alone using
`./paper/build.sh` (pdfLaTeX and latexmk). This produces the preprint
`paper/main.pdf`, the TeX submission archive, and both journal review copies
(`paper/jsl.pdf`, `paper/jlc.pdf`).
For every k ≥ 2, put T = TREE(k+1), Y = TREE(k+2), Θ_k = ϑ(Ω^ω·k), and
b_k = ϑ(Ω^ω·k + Ω). Let B denote the third entry b_k{3} of the canonical row.
Theorem 2.8 proves

    T < H_{Θ_k}(x) < Y < H_B(w)      (2 ≤ x ≤ T, w ≥ 55).

Both inputs can be T. Exactly k+2 labels are required to reach the fixed-level
value throughout this range. Equality at some index between Θ_k and B would
require Y to have the form t·2^t for some t > T. The larger marker b_k also
gives an upper bound at w ≥ 55. The endpoint Λ = sup_k Θ_k satisfies
H_Λ(n−2) < TREE(n) < H_Λ(n−1) for every n ≥ 3.

The two possible residual ranks after the first two trees have ordinal norms 2
and 4. For the two-vertex case the residual rank lies strictly between b_k{2}
and b_k{3}; the index 3 is least for clearing both ranks
(TreeLean.Semantic.first_residual_least_marker_index). This gives a uniform
input budget for the upper estimate. The lower
construction combines an order-reflecting tree code, a one-label clock and an
amplified opening, so the codes fit the vertex bound even for input T. Section 2
specifies the extension of the fundamental-sequence clauses at uncountable
terminal parts and exhibits conditional counterexamples to the index-1
Bachmann inequality of Fernández-Duque and Weiermann under that convention.

Changing just the endpoint row preserves the fixed-level comparison. With
strictly increasing endpoint sampling f, f(0)=0, the endpoint reaches TREE(n)
exactly at the inputs x ≥ 2 with f(x) ≥ n−1. Shifting every interior limit row
by one and keeping the endpoint row gives the same least input n−1. For each
fixed shift the analogous resampling statement holds eventually. At a fixed
k, a sufficiently large shift can reverse the lower inequality displayed above.
[Endpoint sampling](TreeLean/Check/LevelSampling.lean) ·
[Uniform shifts](TreeLean/Check/HardyShift.lean) ·
[Interior shifts](TreeLean/Check/ShiftStability.lean)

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

| Statement | Declarations in the formalization |
|---|---|
| Tree size, unordered embedding and maximal length | TreeHardy.TREE_spec, embeds_iff, first_leaf |
| Collapse and fundamental sequences | theta_clauses, fs_clauses, H_clauses, extension_agrees |
| Theorem 2.8, fixed-level and endpoint bounds | refined_tree_step, refined_level_window, main |
| Canonical index and output restrictions | refined_marker_between, interval_output |
| Exact label count and uniform minimality | least_labels_at_level, ordinal_minimality_uniform, finite_composition_below |
| Ackermann gap | ackermann_gap, ackermann_interleaving |
| Index-1 counterexamples and allowable diagonal profiles | first_step_overshoot, second_step_no_overshoot, literal_realizes_iff |
| Resampling, shifts, and fixed-level reversal | endpoint_sampling_reaches_iff, uniform_shift_isLeast, interior_shift_one_isLeast, shifted_level_counterexample |
| Form with an arbitrary five-axiom system | refined_tree_step_of_goodFS, main_of_goodFS, ordinal_minimality_of_goodFS |
| Second distinct five-axiom system (shifted τ = Ω) | fsShiftOmega_goodFS, fsShiftOmega_ne_fs, fsShiftOmega_no_first_overshoot |
| Original bounds at b_k and w ≥ 83 | level_window, tree_step, marker_upper_of_goodFS |

The upper marker uses G3 and G4 alone. The comparison at T uses G2–G4 (refined_tree_step_of_components). The level upper estimate uses G3, G4 and
G5. The clocked simulations and the fixed-level lower estimate use only G2.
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
