# Polynomial-time hypergraph CUT-query certificates and an integrality dichotomy

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24724464.svg)](https://doi.org/10.5281/zenodo.24724464)

Chris Blaschke (Ax0s). December 1, 2026. Preprint, not peer reviewed. [Read the paper (PDF).](paper/hypergraph-cut-certificates.pdf) Version 1.1.0. Archived releases: [v1.1.0 on Zenodo](https://doi.org/10.5281/zenodo.24732319) and, as release history, [v1.0.0](https://doi.org/10.5281/zenodo.24724465).

Given CUT-value oracle access to an unknown hypergraph on $n$ vertices with no restriction on rank, parity, or overlap, we give a deterministic polynomial-time algorithm that builds an exact truncated cut certificate at any threshold $ka$ above a known positive weight floor $a > 0$. The algorithm makes $O(n(1+k)^4\log^5(2+k) + n(1+k)^3\log^2(2+k)\log(2n))$ distinct queries. By contrast, forcing the output certificate to be integer-weighted on integral hypergraph oracles is NP-hard.

## Results

Let $H = (V, E, w)$ be a nonnegative real-weighted hypergraph on $n \ge 1$ known vertices, with loops and zero-weight edges discarded and parallel edges aggregated. Each oracle call takes $S \subseteq V$ and returns $c_H(S) = \sum_{e \in E} w(e)\delta_e(S)$, where $\delta_e(S) = 1$ if $e$ meets both $S$ and $V \setminus S$ and $0$ otherwise.

- **Theorem 1 (deterministic polynomial-time cut certificates).** If every positive edge weight of $H$ is at least a known floor $a > 0$, then for every real $k \ge 1$ a deterministic algorithm outputs a nonnegative weighted hypergraph $J$ on $V$ satisfying
  $$\min(ka, c_J(S)) = \min(ka, c_H(S)) \qquad \text{for every } S \subseteq V,$$
  using $O(n(1+k)^4\log^5(2+k) + n(1+k)^3\log^2(2+k)\log(2n))$ distinct CUT queries and $\mathrm{poly}(n,k)$ arithmetic operations. In units of $a$, $J$ has weighted incidence $\sum_e w_J(e)|e| \le 2k(n-1)$ and unweighted support incidence $O(n(1+k)^3\log(2+k))$. On integral or rational inputs the bit complexity is polynomial in $n$, $k$, and the maximum bit length of queried values and parameters; on unrestricted reals above $a$, computation is polynomial in exact real arithmetic with comparisons.
- **Corollary (exact global minimum cut below threshold).** For $n \ge 2$, doubling $k$ until an unsaturated cut appears computes an exact global minimum cut and shore in deterministic $O(n(1+\lambda/a)^4\log^5(2+\lambda/a) + n(1+\lambda/a)^3\log^2(2+\lambda/a)\log(2n))$ queries and $\mathrm{poly}(n, 1+\lambda/a)$ arithmetic operations, which is $o(n^2)$ whenever $\lambda/a = o(n^{1/4}/\log^{5/4}(2n))$.
- **Theorem 2 (integrality dichotomy).** Unless $\mathrm{P} = \mathrm{NP}$, no deterministic polynomial-time algorithm always outputs an integer-weighted certificate satisfying $\min(k, c_J(S)) = \min(k, c_H(S))$ on integral hypergraph CUT oracles, even when the oracle is polynomial-time computable on the reduction. This follows from Holyer's (1981) triangle edge-partition problem on a half-weight simple graph oracle, where nonnegative even Walsh coefficients rule out edges of rank four or higher.
- **Theorem 3 (sparse cut identifiability and $L_1$ stability).** Two cut-equivalent hypergraphs with at most $B \ge 1$ distinct positive nonloop edges each agree in weight on every edge $E$ of size at least $\lfloor \log_2(2B(2B+1))\rfloor + 1 = 2\log_2 B + O(1)$. The leading factor $2\log_2 B$ is sharp up to an additive constant, matching unit-copy constructions counted before aggregating parallel copies. Without a sparsity cap, if each hypergraph has total weight at most $W_{\rm tot}$, their weights on $E$ differ by at most $\sqrt{6}\, W_{\rm tot} (4/5)^{|E|/2}$.
- **Core methods.** The algorithm combines a three-table interval dynamic program for $f = A + R B$ that computes physical weights past the logarithmic cutoff without sparse search or rounding, splitter-free positive Boolean Walsh prefix interpolation using $GF(2^\ell)$ Vandermonde syndromes, a two-phase persistent mark graph with clean-pair revalidation, positive-spectrum local marginal learning in degeneracy order, and a zero-one realization linear program.

## What this paper does not claim

- The multilinear reflection sparsity inequality $s(P)s(R P) \ge 2^{|E|}$ used in Theorem 3 is a special case of Bläser, Dutta, Dutta, and Jindal (`arXiv:2610.27168`, Theorem 1.3, October 2026); we state it with attribution and apply it to hypergraph cut equivalence.
- Theorem 1 requires a known positive weight floor $a > 0$ and has quartic dependence on the threshold parameter $k$. It does not give a uniform subquadratic query bound for arbitrary real-weighted or arbitrary-$\lambda$ unweighted hypergraph global minimum cut, nor a superlinear lower bound for symmetric submodular function minimization.
- The certificate $J$ is cut-equivalent on truncated cuts, not necessarily a subhypergraph of $H$ and not necessarily a lower bound on cuts above $ka$.
- The polynomial-time guarantee has high polynomial exponents in $k$, including rational elimination over $O((1+k)^4\log^2(2+k))$ prefix columns per syndrome bit in basis selection and the polynomial-bit ellipsoid backend. The Python scripts check correctness on small and medium instances rather than benchmarking asymptotic speed.

## Verify

All Python checks use explicit runtime `check()` guards rather than bare `assert`, so they stay active under `python -O`. From the repository root with [uv](https://docs.astral.sh/uv/) installed, run:

```sh
bash verify/run_all.sh
```

That script changes into `verify/` and runs six suites in order, ending with `ALL CHECKS PASSED`:

```sh
uv run --no-project --with z3-solver --with networkx python -O verify.py
uv run --no-project python -O signed.py
uv run --no-project --with z3-solver --with networkx python -O check_lp.py
uv run --no-project --with z3-solver --with networkx python -O challenges.py
uv run --no-project --with z3-solver --with networkx python -O random_e2e.py
uv run --no-project --with z3-solver --with networkx --with numpy python -O hub_stress.py
```

Together these six scripts run 389 end-to-end certificate checks across small structured instances, seeded random instances on 7 to 11 vertices, four targeted Phase II and surrogate-contraction stress cases, and LP and capped-certificate cases. They also run interval DP cross-budget and signed-top tests, 41-variable sparse positive interpolation, 85-vertex aliasing and overflow stress, and exact rational ellipsoid feasibility tests.

### Lean 4 formalization

[`lean/HyperCutIdentifiability.lean`](lean/HyperCutIdentifiability.lean) verifies 14 declarations over the reals in Lean 4.33.1 + Mathlib. They cover reflection sparsity, the logarithmic sparse cut identifiability upper bound, the $L_1$ reflection bound, three-table interval DP soundness and cross-budget separation, and Walsh cut and marginal nonnegativity. The sharpness construction is proved analytically in the paper and is not checked in Lean. The build finishes with zero `sorry`, zero warnings, and only the standard axioms `[propext, Classical.choice, Quot.sound]`.

Install [Elan](https://github.com/leanprover/elan) and put it on your `PATH`. From the repository root, run:

```sh
cd lean
lake exe cache get
lake build
lake env lean AuditAxioms.lean
```

See [`lean/README.md`](lean/README.md) for the pinned Mathlib commit and expected audit output.

### Compiling the paper

With [Tectonic](https://tectonic-typesetting.github.io/) installed, run:

```sh
cd paper
tectonic hypergraph-cut-certificates.tex
```

## Cite

See [`CITATION.cff`](CITATION.cff).

## License

The paper text in `paper/` is licensed under CC BY 4.0 (see [`paper/LICENSE`](paper/LICENSE)). The code and Lean formalization are licensed under MIT (see [`LICENSE`](LICENSE)).
