#!/usr/bin/env python3
"""
Fortress C2 Red-Team Probe: Unweighted High-Hitting Bound H_2(P, D) <= C * d^2 (Erdős #789).
H_2(P, D) := #{x in P \ D : tau_D(x) >= 2}, where tau_D(x) >= 2 iff
D U {x} is inadmissible AND (D \ {u}) U {x} is inadmissible for EVERY u in D.

Tests with 100% exact bitset hereditary DFS (zero sampling):
1. Top-block core D = {q^2-q+1, ..., q^2+q} (d = 2q = 4, 6, 8, 10):
   - Baseline below min(D): {1..q^2-q}
   - Extended pool: BOTH below min(D) AND above max(D) (2-sums, 3-sums, 4-sums of D with tau_D >= 2)!
2. Binary core D = {1, 2, 4, ..., 2^m} (d = 5, 6, 7, 8):
   - Full candidate pool of tau_D(x) >= 2 integers in [1, sum(D)]
3. Parity core D = 2*topBlock(q) U {1} (d = 5, 7, 9):
   - Even high-hitting pool (tau_D >= 2)
4. Fibonacci-admissible & Shifted-interval cores (d = 6, 7, 8):
   - Pack tau_D >= 2 points under 3 orderings: `below_first`, `above_first`, `high_tau_first`
5. Also measure exact MC_1 cover ratio on the largest H_2 sets found!
"""

from __future__ import annotations

from bisect import bisect_left
from itertools import combinations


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


def find_witness_bs(A: list[int], k: int, forced: int | None = None) -> list[int] | None:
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

    if forced is None:
        return go(0, k, [1], [])
    L0 = extend_bs([1], forced)
    if L0 is None:
        return None
    return go(0, k - 1, L0, [forced])


def has_tau_ge_2(D: list[int], x: int) -> bool:
    """True iff tau_D(x) >= 2 (i.e. D U {x} and every (D \ {u}) U {x} are inadmissible)."""
    if x in D:
        return False
    if is_admissible_bs(D + [x]):
        return False
    for i in range(len(D)):
        if is_admissible_bs(D[:i] + D[i + 1 :] + [x]):
            return False
    return True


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


def generate_tau2_pool(D: list[int], max_val: int) -> list[int]:
    """Enumerate positive integers x <= max_val (not in D) with tau_D(x) >= 2."""
    D_set = set(D)
    pool: list[int] = []
    for x in range(1, max_val + 1):
        if x not in D_set and has_tau_ge_2(D, x):
            pool.append(x)
    return pool


def pack_H2(D: list[int], pool: list[int], mode: str) -> list[int]:
    d = len(D)
    if mode == "asc":
        order = sorted(pool)
    elif mode == "desc":
        order = sorted(pool, reverse=True)
    else:
        # Interleave small (below min D) and large (above max D)
        lo = [x for x in sorted(pool) if x < min(D)]
        hi = [x for x in sorted(pool) if x > max(D)]
        mid = [x for x in sorted(pool) if min(D) < x < max(D)]
        order = lo + mid + hi
    H2: list[int] = []
    for x in order:
        if find_witness_bs(sorted(D + H2), d + 1, forced=x) is None:
            H2.append(x)
    return sorted(H2)


def run_family(name: str, D: list[int], max_val: int) -> None:
    d = len(D)
    assert is_admissible_bs(D), f"{name}: D not admissible!"
    pool = generate_tau2_pool(D, max_val)
    below_cnt = sum(1 for x in pool if x < min(D))
    above_cnt = sum(1 for x in pool if x > max(D))
    best_H2: list[int] = []
    best_mode = ""
    counts = []
    for mode in ("asc", "desc", "lo_hi"):
        H2 = pack_H2(D, pool, mode)
        counts.append(len(H2))
        if len(H2) > len(best_H2):
            best_H2 = H2
            best_mode = mode
    # Independent exact verification
    assert find_witness_bs(sorted(D + best_H2), d + 1) is None
    assert all(has_tau_ge_2(D, x) for x in best_H2)
    h2_n = len(best_H2)
    c1, q1 = exact_mc_cover(best_H2, d, 1)
    n_below = sum(1 for x in best_H2 if x < min(D))
    n_above = sum(1 for x in best_H2 if x > max(D))
    print(
        f"{name:>20} | d={d:>2} | pool={len(pool):>3} ({below_cnt}lo,{above_cnt}hi) | "
        f"H2={h2_n:>2} ({counts},{best_mode:>5}) | H2/d^2={h2_n/(d*d):.4f} | "
        f"split=({n_below}lo,{n_above}hi) | MC1={c1}/{h2_n}(Q={q1})",
        flush=True,
    )


if __name__ == "__main__":
    print("=== FORTRESS C2 RED-TEAM PROBE: UNWEIGHTED H_2(P, D) / d^2 (EXACT DFS) ===", flush=True)
    # 1. Top-block cores with extended upper range (up to 5 * max(D) for q=2,3; 3 * max(D) for q=4)
    run_family("topBlock q=2 (5x)", [3, 4, 5, 6], 30)
    run_family("topBlock q=3 (5x)", [7, 8, 9, 10, 11, 12], 60)
    run_family("topBlock q=4 (3x)", list(range(13, 21)), 60)

    # 2. Binary cores D = {1, 2, 4, ..., 2^m}
    for m in (4, 5, 6):
        D = [2**i for i in range(m + 1)]
        run_family(f"binary m={m}", D, 2**(m + 1) + 2**m)

    # 3. Parity cores D = 2*topBlock(q) U {1}
    for q in (2, 3):
        D = [1] + [2 * x for x in range(q * q - q + 1, q * q + q + 1)]
        run_family(f"parity q={q}", D, 2 * max(D))

    # 4. Fibonacci-admissible cores
    run_family("fib-adm d=6", [1, 2, 4, 8, 16, 33], 70)
    run_family("fib-adm d=7", [1, 2, 4, 8, 16, 33, 67], 140)
