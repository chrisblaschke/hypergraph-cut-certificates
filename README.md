# Polynomial-time hypergraph CUT-query certificates and an integrality dichotomy

Chris Blaschke (Ax0s) · Preprint, not peer reviewed · [Paper (PDF)](paper/hypergraph-cut-certificates.pdf) · [All versions on Zenodo](https://doi.org/10.5281/zenodo.24724464) · [All our research](https://github.com/chrisblaschke/research)

Imagine a network where one link can connect any number of vertices. You know the vertices but cannot see the links. You can only split the vertices into two groups and ask for the total weight of the links that cross the split. Can you build a small network that gives the right answer for **every** split?

Yes, with two conditions. You know a positive lower bound on the weight of each link, and you only need exact answers below a chosen threshold. At or above that threshold, the small network only has to tell you that the threshold was reached. For a fixed ratio of threshold to weight floor, the algorithm needs only $O(n\log(2n))$ queries on $n$ vertices. Even if the hidden weights are integers, requiring integer weights in the answer makes the problem NP-hard.

## Results

A CUT query on $S\subseteq V$ returns the exact weight $c_H(S)$ of all edges of the hidden hypergraph $H$ meeting both $S$ and $V\setminus S$. The $n\ge1$ vertices are known. Weights are nonnegative; discard loops and zero-weight edges and combine parallel edges. There are no restrictions on edge size, parity or overlap.

**Cut certificate (Theorem 1).** Let $a>0$ be a known lower bound on every positive weight. For any real $k\ge1$, a deterministic algorithm constructs a nonnegative weighted hypergraph $J$ on the same vertices such that

$$\min(ka,c_J(S))=\min(ka,c_H(S))\qquad\text{for every } S\subseteq V.$$

The number of distinct queries is

$$O\!\left(n(1+k)^4\log^5(2+k)+n(1+k)^3\log^2(2+k)\log(2n)\right).$$

The weighted incidence satisfies $\sum_e (w_J(e)/a)|e|\le 2k(n-1)$. Counting each positive edge once, the sum of edge sizes is $O(n(1+k)^3\log(2+k))$.

The algorithm uses $\mathrm{poly}(n,k)$ exact field operations and comparisons. For rational weights and rational $a,k$, bit complexity is polynomial in $n,k$ and the maximum bit length of the queried values and parameters. For integral weights, $a=1$ and integer $k$, the output is rational and bit complexity is $\mathrm{poly}(n,k,\log(2+U_{\rm cut}))$, where $U_{\rm cut}$ bounds the largest queried value.

**Minimum cut (Corollary 1).** For $n\ge2$, let $\lambda$ be the minimum cut value over nonempty proper subsets. Without further queries, $J$ decides whether $\lambda\ge ka$ and, if not, gives the exact value and a minimizing subset. Starting at $k=1$ and doubling until a cut falls below threshold takes

$$O\!\left(n(1+\lambda/a)^4\log^5(2+\lambda/a)+n(1+\lambda/a)^3\log^2(2+\lambda/a)\log(2n)\right)$$

queries and $\mathrm{poly}(n,1+\lambda/a)$ arithmetic operations. This query bound is $o(n^2)$ when $\lambda/a=o(n^{1/4}/\log^{5/4}(2n))$.

**Integer output (Theorem 2).** Unless $\mathrm{P}=\mathrm{NP}$, no deterministic polynomial-time algorithm always returns a nonnegative integer-weighted certificate at threshold $k$ on integral hypergraph CUT oracles. The reduction from Holyer's triangle edge-partition problem uses a polynomial-time oracle for a graph with half-weight edges. The Walsh coefficients of a hypergraph cut function on nonempty even sets are nonpositive. In this graph they vanish on four-element sets, ruling out positive edges of size four or larger in any exact realization.

**Which edges are determined by the cuts? (Theorem 3).** Suppose two hypergraphs have identical cut values. If each has at most $B\ge1$ distinct positive nonloop edges, their weights agree on every edge $E$ with

$$|E|\ge\lfloor\log_2(2B(2B+1))\rfloor+1=2\log_2 B+O(1).$$

This is sharp up to an additive constant: for every integer $u\ge2$, two examples with $3\cdot 2^{u-1}$ unit copies each before aggregation disagree on an edge of size $2u+1$. Without a sparsity bound, if each total weight is at most $W_{\rm tot}$, then

$$|w_1(E)-w_2(E)|\le\sqrt{6}\,W_{\rm tot}(4/5)^{|E|/2}.$$

Sections 3–5 combine an interval dynamic program for recovering large edges, interpolation of nonnegative Walsh masses, a graph of marked vertex pairs and a linear program that realizes the remaining cuts.

## What this paper does not claim

- The certificate need not use the original edges. Above threshold, its cut values need not even be lower bounds on the original values.
- Time is polynomial in the **value** of $k$, not its bit length. The query bound is not uniformly subquadratic for arbitrary $\lambda/a$, and the paper gives no superlinear lower bound for symmetric submodular minimization.
- The reflection sparsity inequality used in Theorem 3 is a special case of [Bläser, Dutta, Dutta and Jindal, Theorem 1.3](https://arxiv.org/abs/2610.27168). Section 3 gives a direct proof and applies it to cut equivalence.

## Verify

From the repository root, with Bash and [uv](https://docs.astral.sh/uv/):

```sh
bash verify/run_all.sh
```

Allow about 30 seconds on Linux with Python 3.12, plus initial downloads of Z3, NetworkX and NumPy. The [six suites](verify/run_all.sh) use explicit checks under `python -O`. They compare all truncated cuts and both incidence bounds in 389 end-to-end runs, including 20 repeat runs with another solver. They also test interval separation, interpolation, aliasing and rational linear programming. Success ends with `ALL CHECKS PASSED`.

These are finite tests, not a proof or a speed benchmark. The 23 end-to-end runs with the ellipsoid backend use exact shortcuts; only four two-variable systems exercise the ellipsoid iteration itself.

### Lean 4

Install [Elan](https://github.com/leanprover/elan), then run from the repository root:

```sh
cd lean
lake exe cache get
lake build
lake env lean AuditAxioms.lean
```

The [Lean project](lean/README.md) audits 14 declarations covering the reflection inequalities, sparse identifiability upper bound, interval soundness and separation, and Walsh identities and signs. It does not verify sharpness, the hardness reduction, the complete algorithm or its complexity. See Section 6 for the exact scope.

## Build the paper

With [Tectonic](https://tectonic-typesetting.github.io/) installed, run from the repository root:

```sh
(cd paper && tectonic hypergraph-cut-certificates.tex)
```

## Versions

- 2026-12-01 · [v1.1.0](https://doi.org/10.5281/zenodo.24732319) · Revised proofs and prior-work discussion, clarified bounds, added pseudocode, expanded tests and a standalone Lean project with an axiom audit.
- 2026-12-01 · [v1.0.0](https://doi.org/10.5281/zenodo.24724465) · Initial preprint, Python checks and Lean formalization.

## Cite

Use [CITATION.cff](CITATION.cff) for the preprint and cite the version you used.

## License and AI disclosure

The [paper](paper/LICENSE) is CC BY 4.0. The [Python and Lean code](LICENSE) is MIT-licensed.

Under Chris Blaschke's direction, GPT-6.2 produced the proofs, algorithm, Python checks and Lean formalization. Gemini 4 edited the text, Claude Opus 5.5 reviewed the proofs and artifacts, and Claude Fable 5.2 coordinated the revision and checked the test evidence. No human expert has reviewed the work. Chris Blaschke takes responsibility for it.
