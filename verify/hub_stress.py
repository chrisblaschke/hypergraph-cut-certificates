"""Surrogate contraction and Phase II stress tests for the CUT-only solver.

Run under python -O. Uses explicit runtime check() guards rather than assert.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, lcm
import numpy as np
from spectra import cut, check, val, subs
import solver
from verify import check_incidence


def build_hub(m, k, light=Q(1), heavy=None, ew=Q(1)):
    """Hide a rank-m edge from Phase I so Phase II must peel it."""
    heavy = Q(k) if heavy is None else heavy
    y = list(range(m))
    a = {j: 2 * m - 1 - j for j in range(m)}
    H = Counter()
    for i in range(m):
        for j in range(i + 1, m):
            H[(1 << y[i]) | (1 << y[j])] += light
            H[(1 << y[i]) | (1 << a[j])] += light
        H[(1 << y[i]) | (1 << a[i])] += heavy
    H[sum(1 << a[j] for j in range(m))] += ew
    return 2 * m, H


def build_hub2():
    """At k=2, Phase I merges 2 and 3, making the pair (1, 2) heavy.

    Phase II checks (0, 1) and (0, 2) before merging (1, 2). The merge
    makes the combined pair with 0 heavy, so it must be checked again.
    """
    return 4, {3: Q(3, 2), 5: Q(3, 2), 6: Q(3, 2), 10: Q(3, 2), 12: Q(2)}


def build_surrogate():
    """Two rank-6 edges, peeled from private pairs, both cross 8 versus 9."""
    common = (1 << 8) | (1 << 9)
    return 10, {common | 0b1111: 1, common | (0b1111 << 4): 1}


def build_requeue():
    """Only the marked pair (0, 1) can peel either rank-8 edge in Phase II."""
    H = {(1 << i) | (1 << j): 2 for i, j in combinations(range(1, 10), 2)
         if (i, j) != (1, 2)}
    H[(1 << 0) | (1 << 1) | (1 << 3)] = 1  # mark (0, 1) before 0 absorbs 2
    H[(1 << 0) | (1 << 2)] = 4
    common = sum(1 << i for i in range(1, 8))
    H[common | (1 << 8)] = H[common | (1 << 9)] = 1
    return 10, H


def clean_rank_bound(b):
    """A failed probe certifies rank at most q(b)+1 (2^q > 4b(b+1), q even)."""
    q = 2
    while (1 << q) <= 4 * b * (b + 1):
        q += 2
    return q + 1


def allcuts(n, E):
    scale = lcm(*(Q(w).denominator for w in E.values())) if E else 1
    s = np.arange(1 << n, dtype=np.int64)
    acc = np.zeros(1 << n, dtype=np.int64)
    for e, w in E.items():
        x = s & e
        acc += int(Q(w) * scale) * ((x != 0) & (x != e))
    return acc, scale


def verify_instance(name, n, k, H, expected=None):
    st = Counter()

    def audit(blocks, P, W):
        B = sum(blocks)
        true = Counter()
        for e, w in H.items():
            t = sum(v for v, x in blocks.items() if x & e)
            if t.bit_count() > 1:
                true[t] += w
        check(all(w <= true[e] for e, w in P.items()), f"{name}: physical mass")
        residual = true - P
        for x, y in combinations(blocks, 2):
            t = cut(residual, x) + cut(residual, y) - cut(residual, x | y)
            check(t < 2 * k, f"{name}: over-budget anchor at Phase II exit")
            # The input projected on the final blocks bounds t at any probe
            # of their ancestors: weights are positive, and projection can
            # only add anchored edges or turn one into a two-block edge.
            pair = x | y
            full_t = sum((2 if e == pair else 1) * w for e, w in true.items()
                         if e & pair == pair)
            b = min(ceil(2 * k), max(1, ceil(full_t)))
            limit = clean_rank_bound(b)  # also checks the global r bound
            rank = max((e.bit_count() for e in residual if e & pair == pair), default=0)
            check(rank <= limit, f"{name}: pair mask {pair}, exit rank {rank} > {limit} (b <= {b})")
        check(
            all(val(W, s) == cut(true, s) - cut(P, s) for s in subs(B)),
            f"{name}: learned residual cuts",
        )

    metadata = {}
    J = solver.solve(n, k, lambda s: cut(H, s), st, audit, backend="z3", metadata=metadata)
    check(all(w > 0 for w in J.values()), f"{name}: nonnegative weights")
    ch, l1 = allcuts(n, H)
    cj, l2 = allcuts(n, J)
    K = Q(k)
    lc = lcm(l1, l2, K.denominator)
    a = ch * (lc // l1)
    b = cj * (lc // l2)
    kk = int(K * lc)
    check(bool(np.all(np.minimum(a, kk) == np.minimum(b, kk))), f"{name}: all truncated cuts")
    check_incidence(n, k, J, metadata, name)
    for key, count in (expected or {}).items():
        check(st[key] == count, f"{name}: {key} = {st[key]}, expected {count}")
    return st


if __name__ == "__main__":
    n1, H1 = build_hub(10, Q(3))
    n2, H2 = build_hub2()
    n3, H3 = build_surrogate()
    n4, H4 = build_requeue()
    cases = (
        ("hub(10,3)", n1, Q(3), H1, {"phase II peel": 1}),
        ("hub2(4,2)", n2, Q(2), H2, {}),
        ("surrogate", n3, 1, H3, {"surrogate merge": 1, "peel": 2, "anchor merge": 0}),
        ("requeue", n4, 4, H4, {("phase II peel", 3): 2}),
    )
    totals = Counter()
    for case in cases:
        totals.update(verify_instance(*case))
    print(f"hub stress PASS: end-to-end={len(cases)}, peels={totals['peel']}, "
          f"Phase II peels={totals['phase II peel']}, Phase II merges={totals['phase II merge']}, "
          f"surrogate merges={totals['surrogate merge']}, ellipsoid=0", flush=True)
