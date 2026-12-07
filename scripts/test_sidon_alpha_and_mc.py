#!/usr/bin/env python3
"""
Decisive Dichotomy Test: Exact alpha(P) and MC Covering on Erdős-Turán Sidon Sets (Erdős #789).
For prime p, the Erdős-Turán Sidon set is:
  P_p = { 2*p*x + (x^2 mod p) : 1 <= x <= p }  (size n = p, minimal additive energy E(P) = 2n^2 - n).

Tests two critical questions:
1. How does alpha(P_p) scale with n = p?
   - If alpha(P_p) ~ c * sqrt(p), does P_p SHATTER Candidate Lemma MC (since no common-step Q covers it)?
   - If alpha(P_p) >> sqrt(p) (e.g. Theta(p^{2/3}) or Theta(p)), then LOW ADDITIVE ENERGY forces
     LARGE admissible subsets (opening an Energy-Structure Dichotomy for Erdős #789)!
2. Also tests modular Singer / Ruzsa Sidon sets and greedy-min-energy sets for comparison.
"""

from __future__ import annotations

from bisect import bisect_left
from itertools import combinations
import math


def extend_bs(L: list[int], x: int) -> list[int] | None:
    N = [1] + [L[j] | (L[j - 1] << x) for j in range(1, len(L))] + [L[-1] << x]
    seen = 0
    for bits in N:
        if seen & bits:
            return None
        seen |= bits
    return N


def is_admissible_bs(B: list[int]) -> bool:
    L = [1]
    for x in B:
        L = extend_bs(L, x)
        if L is None:
            return False
    return True


def find_witness_bs(A: list[int], k: int) -> list[int] | None:
    n = len(A)

    def go(i: int, r: int, L: list[int], cur: list[int]) -> list[int] | None:
        if r == 0:
            return cur
        for j in range(i, n - r + 1):
            nxt = extend_bs(L, A[j])
            if nxt is not None:
                w = go(j + 1, r - 1, nxt, cur + [A[j]])
                if w is not None:
                    return w
        return None

    return go(0, k, [1], [])


def erdos_turan_sidon(p: int) -> list[int]:
    return sorted(2 * p * x + ((x * x) % p) for x in range(1, p + 1))


def exact_alpha(P: list[int]) -> tuple[int, list[int]]:
    """Compute exact alpha(P) by testing k downward from top-block lower bound or upward."""
    # First get a quick greedy lower bound from top of P
    best: list[int] = []
    for x in reversed(P):
        if is_admissible_bs(best + [x]):
            best.append(x)
    k = len(best)
    while True:
        w = find_witness_bs(P, k + 1)
        if w is None:
            return (k, sorted(best))
        best = w
        k += 1


def exact_mc_cover(Y: list[int], d: int, K: int) -> tuple[int, int]:
    Y_s = sorted(Y)
    width = d**K
    if len(Y_s) <= d:
        return (len(Y_s), 1)
    qs = {1}
    for a, b in combinations(Y_s, 2):
        z = b - a
        for t in range(1, min(width, z) + 1):
            if z % t == 0:
                qs.add(z // t)
    ans = (d, 1)
    for Q in sorted(qs):
        groups: dict[int, list[int]] = {}
        for y in Y_s:
            groups.setdefault(y % Q, []).append(y // Q)
        left: list[int] = []
        for vals in groups.values():
            off = len(left)
            left.extend(off + bisect_left(vals, v - width) for v in vals)
        dp = [0] * (len(Y_s) + 1)
        for _ in range(d):
            nd = [0]
            for i, j in enumerate(left, 1):
                cand = dp[j] + i - j
                nd.append(cand if cand > nd[-1] else nd[-1])
            dp = nd
        if dp[-1] > ans[0]:
            ans = (dp[-1], Q)
        if ans[0] == len(Y_s):
            break
    return ans


def top_block_admissible_len(P: list[int]) -> int:
    """Largest suffix of sorted P that is admissible."""
    n = len(P)
    best = 1
    for k in range(2, n + 1):
        if is_admissible_bs(P[n - k :]):
            best = k
        else:
            break
    return best


if __name__ == "__main__":
    print("=== 1. EXACT alpha(P_p) & MC COVER ON ERDŐS-TURÁN SIDON SETS ===")
    print(f"{'p=n':>4} | {'alpha(P)':>8} | {'alpha/sqrt(n)':>13} | {'alpha/n^(2/3)':>13} | {'n/alpha^2':>9} | {'suffix_adm':>10} | {'MC1(P)':>12} | {'MC2(P)':>12}")
    print("-" * 98)
    for p in (7, 11, 13, 17, 19):
        P = erdos_turan_sidon(p)
        d, w = exact_alpha(P)
        suf = top_block_admissible_len(P)
        c1, q1 = exact_mc_cover(P, d, 1)
        c2, q2 = exact_mc_cover(P, d, 2)
        print(
            f"{p:>4} | {d:>8} | {d/math.sqrt(p):>13.4f} | {d/(p**(2/3)):>13.4f} | "
            f"{p/(d*d):>9.4f} | {suf:>10} | {c1:>2}/{p:<2} (Q={q1:<2}) | {c2:>2}/{p:<2} (Q={q2:<2})",
            flush=True,
        )

    print("\n=== 2. SUFFIX ADMISSIBLE LOWER BOUND ON LARGER ERDŐS-TURÁN SIDON SETS ===")
    for p in (23, 29, 37, 47, 59, 71, 89, 101):
        P = erdos_turan_sidon(p)
        # Note: top suffix of size k of {2px + x^2 mod p} is admissible whenever
        # sum of smallest r+1 > sum of largest r, which holds for k ~ 2*sqrt(p)!
        suf = top_block_admissible_len(P)
        # Also greedy downward admissible subset
        g: list[int] = []
        for x in reversed(P):
            if is_admissible_bs(g + [x]):
                g.append(x)
        print(
            f"p={p:>3} | suffix_adm={suf:>2} ({suf/math.sqrt(p):.3f}√p) | "
            f"greedy_rev={len(g):>2} ({len(g)/math.sqrt(p):.3f}√p)",
            flush=True,
        )
