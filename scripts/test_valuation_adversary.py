#!/usr/bin/env python3
"""
Targeted red-team test of the L-level p-adic valuation obstruction:
Can an adversary force DivPMod down to sqrt(n / L), and if so,
what lossless extractor still recovers Theta(sqrt(n))?
"""

from __future__ import annotations

from collections import defaultdict
import math
import random

from redteam_lab import (
    extract_coprime_mod,
    extract_divisor_peeled_mod,
    extract_peeled_coprime_mod,
    extract_tight_window,
    is_admissible_subset,
)


def primes_up_to(limit: int) -> list[int]:
    sieve = [True] * (limit + 1)
    res = []
    for i in range(2, limit + 1):
        if sieve[i]:
            res.append(i)
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    return res


def make_valuation_spread_adversary(n: int, L: int, max_p: int) -> list[int]:
    """
    Construct A of size n where for EVERY prime p <= max_p,
    elements have v_p(x) spread roughly uniformly over {0, 1, ..., L-1}.
    Specifically: assign each i in 0..n-1 an exponent e_{i,p} = ((i + offset_p) % L)
    for primes p <= max_p, and multiply by a small unique coprime multiplier so all elements are distinct.
    """
    ps = primes_up_to(max_p)
    # Pick a prime > max_p as base multiplier to guarantee distinctness without disturbing v_p for p <= max_p
    big_p = max_p + 1
    while any(big_p % p == 0 for p in ps):
        big_p += 1
    rng = random.Random(42 + n * 100 + L)
    A = []
    for i in range(n):
        val = 1
        for idx, p in enumerate(ps):
            e = (i + idx * 7 + rng.randrange(L)) % L
            if e > 0:
                val *= p ** e
        # Multiply by (big_p + i) stripped of primes <= max_p? Even simpler: multiply by (i-th prime > max_p)
        A.append(val)
    # Make all elements distinct by multiplying by distinct primes > max_p
    extra_primes = []
    cand = max_p + 1
    while len(extra_primes) < n:
        if all(cand % p != 0 for p in ps) and all(cand % q != 0 for q in extra_primes if q * q <= cand):
            # quick primality test
            is_pr = True
            d = 2
            while d * d <= cand:
                if cand % d == 0:
                    is_pr = False
                    break
                d += 1
            if is_pr:
                extra_primes.append(cand)
        cand += 1
    return [A[i] * extra_primes[i] for i in range(n)]


def extract_triangular_prime_basis(A: list[int]) -> list[int]:
    """
    Lossless multi-prime triangular extraction:
    Greedily pick elements x_1, x_2, ... such that each x_i has a prime p_i
    whose valuation v_{p_i}(x_i) is STRICTLY SMALLER than v_{p_i}(x_j) for all j > i
    (actually here we just check if a prime > max_p divides x_i and no other, wait:
    dividing x_i and NO other doesn't make sums distinct; dividing ALL OTHER x_j and NOT x_i DOES!).
    """
    # Check for primes p that divide MANY elements but not all:
    # A set {x_1, ..., x_k} is triangular if for each i, some prime p_i has v_{p_i}(x_i) < min_{j > i} v_{p_i}(x_j).
    # In particular, for any fixed prime p, taking 1 element per valuation level is triangular!
    return []


def extract_large_prime_mod(A: list[int], start_p: int, count_p: int = 30) -> tuple[list[int], int]:
    """
    Test primes p JUST ABOVE max_p (where v_p(x) = 0 for almost all x in A!).
    Wait: for any prime p > max_p, at most O(1) elements are divisible by p,
    so almost ALL n elements are coprime to p -> pigeonhole gives >= (n - o(n)) / (p - 1)!
    If p ~ sqrt(n), we get sqrt(n)!
    """
    best: list[int] = []
    best_p = 0
    cand = max(2, start_p)
    checked = 0
    while checked < count_p:
        is_pr = True
        d = 2
        while d * d <= cand:
            if cand % d == 0:
                is_pr = False
                break
            d += 1
        if is_pr:
            checked += 1
            buckets: dict[int, list[int]] = defaultdict(list)
            for x in A:
                r = x % cand
                if r != 0:
                    buckets[r].append(x)
            for r, elems in buckets.items():
                sz = min(cand, len(elems))
                if sz > len(best):
                    best = elems[:sz]
                    best_p = cand
        cand += 1
    return best, best_p


def main() -> None:
    for n, L in [(100, 5), (200, 6), (400, 8)]:
        sq = math.sqrt(n)
        max_p = int(1.5 * sq)
        A = make_valuation_spread_adversary(n, L, max_p)
        w = extract_tight_window(A)
        cm, _ = extract_coprime_mod(A, max_q=max_p)
        dm, _ = extract_divisor_peeled_mod(A)
        # Also test a slightly larger prime p in [max_p + 1, 3*sqrt(n)]!
        lm, lp = extract_large_prime_mod(A, start_p=int(sq), count_p=40)
        # Verify admissibility of lm when small
        if len(lm) <= 22:
            assert is_admissible_subset(lm)
        print(
            f"n={n:3d}, L={L}, max_p={max_p:2d} (sqrt(n)={sq:.1f}, sqrt(n/L)={math.sqrt(n/L):.1f}): "
            f"Window={len(w):2d}, CopMod(<=max_p)={len(cm):2d}, DivPMod={len(dm):2d}, "
            f"PrimeMod(p={lp})={len(lm):2d} ({len(lm)/sq:.2f}*sqrt(n))"
        )


if __name__ == "__main__":
    main()
