"""Phase II stress tests: hidden long edge (hub) and common-neighbor requeue (hub2).

Run under python -O. Uses explicit runtime check() guards rather than assert.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
import numpy as np
from spectra import cut, check, val, subs
import solver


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


def allcuts(n, E):
    scale = lcm(*(Q(w).denominator for w in E.values())) if E else 1
    s = np.arange(1 << n, dtype=np.int64)
    acc = np.zeros(1 << n, dtype=np.int64)
    for e, w in E.items():
        x = s & e
        acc += int(Q(w) * scale) * ((x != 0) & (x != e))
    return acc, scale


def verify_instance(name, n, k, H, require_peel=False):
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
        check(
            all(val(W, s) == cut(true, s) - cut(P, s) for s in subs(B)),
            f"{name}: learned residual cuts",
        )

    J = solver.solve(n, k, lambda s: cut(H, s), st, audit, backend="z3")
    check(all(w > 0 for w in J.values()), f"{name}: nonnegative weights")
    ch, l1 = allcuts(n, H)
    cj, l2 = allcuts(n, J)
    K = Q(k)
    lc = lcm(l1, l2, K.denominator)
    a = ch * (lc // l1)
    b = cj * (lc // l2)
    kk = int(K * lc)
    check(bool(np.all(np.minimum(a, kk) == np.minimum(b, kk))), f"{name}: all truncated cuts")
    check(
        sum(w * e.bit_count() for e, w in J.items()) <= 2 * k * (n - 1),
        f"{name}: weighted incidence",
    )
    if require_peel:
        check(st["peel"] >= 1, f"{name}: expected at least one Phase II peel")
    print(f"{name}: n={n} k={k} PASS stats={dict(st)}", flush=True)


if __name__ == "__main__":
    n1, H1 = build_hub(10, Q(3))
    verify_instance("hub(10,3)", n1, Q(3), H1, require_peel=True)
    n2, H2 = build_hub2()
    verify_instance("hub2(4,2)", n2, Q(2), H2)
    print("HUB STRESS PASS", flush=True)
