# Lean 4 formalization

[`HyperCutIdentifiability.lean`](HyperCutIdentifiability.lean) is a standalone Lean 4.33.1 + Mathlib proof file that proves five groups of algebraic and structural theorems over the reals:

1. Reflection action and sparsity (`reflect_mobius`, `eval_reflect`, `sparsity_at`, `reflection_sparsity`).
2. Logarithmic sparse cut identifiability upper bound (`sparse_cut_ambiguity`). Identical cut tables with at most `B` distinct positive nonloop edges each force equal weights whenever `2^|E| > 2B(2B+1)`. Sharpness is proved analytically in Section 3 of the paper, and Lean does not check the sharpness construction.
3. Quantitative L1 reflection inequality (`reflection_l1`). This proves `||P||_1 * ||R P||_1 >= (5/4)^|E| * P(E)^2`.
4. Three-table interval DP soundness and cross-budget separation (`intervalDP_sound`, `intervalDP_separation`), without assuming either guessed budget is feasible.
5. Walsh cut-indicator expansion, strict-sign criterion on even subsets, and uncentered local marginal nonnegativity (`delta_walsh`, `walsh_delta_even`, `walsh_cut_even`, `walsh_cut_sign`, `walsh_marginal`, `walsh_marginal_nonneg`).

## Checking with Lean 4

Install [Elan](https://github.com/leanprover/elan) and put it on your `PATH`. From the repository root:

```sh
cd lean
lake exe cache get
lake build
lake env lean AuditAxioms.lean
```

The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The build treats proof warnings as errors. The audit prints 14 lines like this:

```text
'HyperCut.reflect_mobius' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All 14 lines list these same three axioms. The audit fails if it finds an axiom outside that list or the text `sorry` in the proof source.
