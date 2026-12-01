# Lean 4 formalization

[`HyperCutIdentifiability.lean`](HyperCutIdentifiability.lean) is a standalone Lean 4.33.1 + Mathlib proof file covering the five core algebraic and structural theorem groups over the reals:

1. Reflection action and sparsity (`reflect_mobius`, `eval_reflect`, `sparsity_at`, `reflection_sparsity`).
2. Logarithmic sparse cut identifiability upper bound (`sparse_cut_ambiguity`): identical cut tables with at most `B` distinct positive nonloop edges each force equal weights whenever `2^|E| > 2B(2B+1)`. (Sharpness is proved analytically in Section 2 of the paper; Lean does not check the sharpness construction.)
3. Quantitative L1 reflection inequality (`reflection_l1`): `||P||_1 * ||R P||_1 >= (5/4)^|E| * P(E)^2`.
4. Three-table interval DP soundness and cross-budget separation (`intervalDP_sound`, `intervalDP_separation`), without assuming either guessed budget is feasible.
5. Walsh cut-indicator expansion, strict-sign criterion on even subsets, and uncentered local marginal nonnegativity (`delta_walsh`, `walsh_delta_even`, `walsh_cut_even`, `walsh_cut_sign`, `walsh_marginal`, `walsh_marginal_nonneg`).

## Checking with Lean 4

From any Lean 4.33.1 project with Mathlib built:

```sh
lake env lean -DwarningAsError=true /path/to/HyperCutIdentifiability.lean
```

All 14 audited declarations compile with zero `sorry`, zero warnings, and depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
