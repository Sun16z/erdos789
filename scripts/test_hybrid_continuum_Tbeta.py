#!/usr/bin/env python3
"""
Red-team comparison of MaxPeel(var beta) vs Full-Continuum Two-Parameter T_beta(A)
on scaled-down Hybrid (Exp-Bottom + Uniform-Top) valuation-poisoned sets:
Tests whether irrational / general-denominator phases theta in [0, 1) automatically rescue
Omega(sqrt(n)) when rational single-prime peeling combs are suppressed!
"""

from __future__ import annotations

from collections import defaultdict
import math
import random


def sup_torus_arc_beta(A: list[int], k: int, beta: float) -> int:
    """Exact continuous sweep-line over theta in [0, 1) for I_{k, beta} = (((k-1)/k)*beta, beta)."""
    L = ((k - 1) / k) * beta
    U = beta
    events: list[tuple[float, int]] = []
    for a in A:
        if a <= 0:
            continue
        inv_a = 1.0 / a
        for m in range(a):
            events.append(((m + L) * inv_a, 1))
            events.append(((m + U) * inv_a, -1))
    events.sort(key=lambda ev: (ev[0], ev[1]))
    cur = 0
    best = 0
    for _, d in events:
        cur += d
        if cur > best:
            best = cur
    return best


def max_peel_var_beta(A: list[int], k: int, max_p: int) -> int:
    """Max single-prime valuation-peeled coprime class (capped at k) across all primes k <= p <= max_p."""
    sieve = [True] * (max_p + 1)
    primes = []
    for i in range(2, max_p + 1):
        if sieve[i]:
            primes.append(i)
            for j in range(i * i, max_p + 1, i):
                sieve[j] = False
    best = 0
    for p in primes:
        if p < k:
            continue
        by_v: dict[int, dict[int, int]] = defaultdict(lambda: defaultdict(int))
        for a in A:
            v = 0
            y = a
            while y % p == 0:
                y //= p
                v += 1
            by_v[v][y % p] += 1
        for v_dict in by_v.values():
            mx = max(v_dict.values())
            if mx > best:
                best = mx
    return min(k, best)


def make_scaled_hybrid_set(n: int, ps: list[int], max_val: int = 5000, seed: int = 789) -> list[int]:
    """
    Build a scaled-down Hybrid valuation-poisoned set inside [1, max_val] where for primes in ps
    we prefer a mix of low-valuation decoys and higher-valuation uniform elements.
    """
    rng = random.Random(seed)
    # Assign each integer in [1..max_val] its valuation vector on ps
    by_v0: dict[int, list[int]] = defaultdict(list)
    for x in range(1, max_val + 1):
        # Count total prime-factor multiplicity on ps
        tot = 0
        for p in ps:
            y = x
            while y % p == 0:
                y //= p
                tot += 1
        by_v0[min(tot, 6)].append(x)
    # Pick evenly across multiplicity layers
    A: list[int] = []
    keys = sorted(by_v0.keys())
    for k in keys:
        rng.shuffle(by_v0[k])
    while len(A) < n:
        progressed = False
        for k in keys:
            if by_v0[k] and len(A) < n:
                A.append(by_v0[k].pop())
                progressed = True
        if not progressed:
            break
    return sorted(A)


def main() -> None:
    print("=== Scaled-Down Hybrid Poisoned Sets: MaxPeel(var beta) vs Full-Continuum T_{k, beta}(A) ===")
    for n, ps in [(36, [2, 3, 5, 7]), (49, [2, 3, 5, 7, 11]), (64, [2, 3, 5, 7, 11])]:
        sq = math.sqrt(n)
        k = int(sq)
        A = make_scaled_hybrid_set(n, ps, max_val=4500, seed=789 + n)
        mp = max_peel_var_beta(A, k, max_p=3 * k)
        # Test continuum sweep-line at beta = 1/k AND beta = 1/p for primes p in [k, 2k]
        best_cont = sup_torus_arc_beta(A, k, 1.0 / k)
        best_beta = f"1/{k}"
        for p in range(k, 2 * k + 1):
            if all(p % d != 0 for d in range(2, int(p**0.5) + 1)):
                s = sup_torus_arc_beta(A, k, 1.0 / p)
                if s > best_cont:
                    best_cont = s
                    best_beta = f"1/{p}"
        print(
            f"n={n:2d} (k={k}, max A={max(A):4d}): MaxPeel(<=3k)={mp:2d} ({mp/sq:.3f}√n) | "
            f"FullContinuum T_{{k,β}}={min(k, best_cont):2d} (raw={best_cont:2d} at β={best_beta}, {min(k,best_cont)/sq:.3f}√n)"
        )


if __name__ == "__main__":
    main()
