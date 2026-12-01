"""Reduced seeded run of the audit's end-to-end hypergraph generator."""
from collections import Counter
from fractions import Fraction as Q
from random import Random

from spectra import bits, check
from verify import one


WEIGHTS = (Q(1), Q(17, 13), Q(23, 11), Q(29, 10), Q(1001, 1000),
           Q(13, 7), Q(31, 12), Q(5, 2), Q(43, 41))
FAMILIES = ("one-long", "two-long", "nested-long", "parallel-long", "mixed", "dense-small")
SEEDS = range(7000, 7032)
CASES_PER_SEED = 6
ELLIPSOID_CASES = 20


def instance(rng):
    n = rng.randint(7, 11)
    k = rng.choice((2, Q(7, 3), 3, 4))
    family = rng.choice(FAMILIES)
    H = Counter()

    def mask(size):
        return sum(1 << v for v in rng.sample(range(n), size))

    if family == "one-long":
        H[mask(rng.randint(6, n))] += rng.choice(WEIGHTS[:5])
    elif family == "two-long":
        for _ in range(2):
            H[mask(rng.randint(6, n))] += rng.choice(WEIGHTS[:4])
    elif family == "nested-long":
        e = mask(n)
        H[e] += Q(1)
        inner = sum(list(bits(e))[:rng.randint(6, n - 1)])
        H[inner] += rng.choice(WEIGHTS[:3])
    elif family == "parallel-long":
        e = mask(rng.randint(7, n))
        H[e] += Q(1)
        H[e] += rng.choice(WEIGHTS[:3])
    elif family == "mixed":
        for _ in range(rng.randint(1, 3)):
            H[mask(rng.randint(5, n))] += rng.choice(WEIGHTS)
    for _ in range(rng.randint(0, 14 if family == "dense-small" else 6)):
        H[mask(rng.randint(2, 4))] += rng.choice(WEIGHTS)
    return n, k, family, H


def main():
    totals = Counter()
    ellipsoid_totals = Counter()
    ellipsoid_cases = 0
    for seed in SEEDS:
        rng = Random(seed)
        for i in range(CASES_PER_SEED):
            n, k, family, H = instance(rng)
            backend = "z3"
            st = Counter()
            try:
                truncated = one(n, k, H, st, backend=backend)
                totals.update(st)
                # Keep the reference backend's sample to one planted long edge.
                # The other families still run through z3, including overlapping long edges.
                if family == "one-long" and st["peel"] and ellipsoid_cases < ELLIPSOID_CASES:
                    backend = "ellipsoid"
                    other = Counter()
                    check(one(n, k, H, other, backend=backend) == truncated,
                          "backends disagree on truncated cut functions")
                    check(other["peel"] >= 1, "ellipsoid sample did not peel")
                    ellipsoid_totals.update(other)
                    ellipsoid_cases += 1
            except Exception as exc:
                raise RuntimeError(f"seed={seed}, case={i}, family={family}, backend={backend}, "
                                   f"n={n}, k={k}, H={dict(H)}") from exc

    check(totals["peel"] >= 100, f"random coverage: only {totals['peel']} peels")
    check(totals["phase II merge"] >= 50,
          f"random coverage: only {totals['phase II merge']} Phase II merges")
    check(ellipsoid_cases == ELLIPSOID_CASES, f"random coverage: only {ellipsoid_cases} ellipsoid cases")
    print(f"random e2e PASS: z3={len(SEEDS) * CASES_PER_SEED}, peels={totals['peel']}, "
          f"Phase II peels={totals['phase II peel']}, Phase II merges={totals['phase II merge']}; "
          f"ellipsoid={ellipsoid_cases}, peels={ellipsoid_totals['peel']}, "
          f"Phase II peels={ellipsoid_totals['phase II peel']}, "
          f"Phase II merges={ellipsoid_totals['phase II merge']}", flush=True)


if __name__ == "__main__":
    main()
