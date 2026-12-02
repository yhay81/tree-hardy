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
| Proposition 2.7 | `fs_clauses`, `H_clauses` (existence), `main_of_clauses` (uniqueness), `fs_strictMono`, `fs_cofinal` |
| **Theorem 2.8** | **`main`** |
| Corollary 2.9 | `main_lower`, `least_input`, `least_input_two`, `TREE_three` |
| `TREE(1) = 1`, `TREE(2) = 3` | `TREE_one`, `TREE_two` |
| Remark 2.11(1) (indeterminacy without Convention 2.10) | `literal_realizes` |
| Remark 2.11(2) (the inequality `α{x} ≤ γ{1}` fails) | `first_step_overshoot`, `first_step_overshoot_values` |
| Lemma 3.2 (first leaf) | `first_leaf` |
| Lemma 3.4 | `Theta_eq_levelBase`, `Lambda_eq_sup` |
| Remark 4.7 (least rank) | `rank_exact` |
| remark after Definition 2.2 | `embeds_iff` |

Section 7 of the paper relates the lemmas of Sections 4–6 to the files in `TreeLean/`.

## What has to be trusted

The Lean kernel, Mathlib, and the following definitions:

* trees, embedding and bad sequences: [`TreeLean/Spec/Defs.lean`](TreeLean/Spec/Defs.lean)
  (`T`, `T.Emb`, `Bad`, `IsTREE`);
* the collapsing function: `collapse` with `candidates` and `affordable` in
  [`TreeLean/Ordinal/PublishedCollapse.lean`](TreeLean/Ordinal/PublishedCollapse.lean), using
  the two one-line helpers `omegaOne = (Cardinal.aleph 1).ord` and
  `dig m x = x % Ω ^ (m + 1) / Ω ^ m` from [`TreeLean/Ordinal/Theta.lean`](TreeLean/Ordinal/Theta.lean);
* the Hardy functions: `hardy` in [`TreeLean/Ordinal/HardyRun.lean`](TreeLean/Ordinal/HardyRun.lean).

The fundamental sequences `fs` are constructed along notations, which is not how the
paper defines them, and a reader does not need to check that construction. The defining
conditions printed in the paper are the structures `CollapseOn`, `BracketsOn` and `HardyOn` in
[`TreeLean/Proof/PublishedHardyIdentification.lean`](TreeLean/Proof/PublishedHardyIdentification.lean),
which restate Definitions 2.4 and 2.6 (clauses (H1)–(H4)) and equation (2.1) directly on
`[0, f(Ω^ω·ω)]`. Then

* `theta_clauses`, `fs_clauses` and `H_clauses` show that `theta`, `fs` and `H` satisfy these
  conditions, and
* `main_of_clauses` proves the comparison for **every** collapsing function, every assignment
  of sequences and every family of Hardy functions that satisfy them.

So the theorem holds for the functions of the paper, whatever construction is used for them.

Two statements of the paper are not formalized, and neither is used in a proof: that
Definition 2.6 agrees with the definitions printed by Fernández-Duque and Weiermann,
which is a matter of reading their paper (Section 2.5 of our paper), and the
identification of `Θ_k` with the maximal order type of trees with `k` labels (Remark 4.7).

## Building

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

The development uses Lean `v4.36.0` and Mathlib `v4.36.0`. It contains no `sorry`, no
`axiom` declarations and no `native_decide`; `Audit.lean` prints the axioms of each
statement in `TreeHardy.lean`, which are `propext`, `Classical.choice` and `Quot.sound`.
The CI workflow checks both.

## How this was produced

The Lean proof scripts were drafted and refactored with the assistance of large language models
— specifically Claude (Anthropic), ChatGPT/Codex (OpenAI), and Gemini (Google) — under the
direction of the author. The correctness of the results does not depend on this, since every
proof is checked by the Lean kernel; what remains for a human reader is the list of definitions
above and the correspondence between the paper and `TreeHardy.lean`. No external grants or
subsidized software/tool access supported this work.

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
