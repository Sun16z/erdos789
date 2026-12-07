#!/usr/bin/env python3
"""
Exact Scaling Test for Fortress C2 H_2(P, D) / d^2 (Erdős #789):
Extends exact bitset hereditary DFS (zero sampling) to:
- fib-adm d = 6, 7, 8, 9: [1, 2, 4, 8, 16, 33, 67, 135, 271]
- topBlock q = 2, 3, 4, 5 (d = 4, 6, 8, 10) with 2x and 3x upper sum bands.
Also records exact MC_1 cover ratio and the exact lo/mid/hi breakdown.
"""

from __future__ import annotations

from bisect import bisect_left
from itertools import combinations
import time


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


def run_scaling_case(name: str, D: list[int], max_val: int) -> None:
    t0 = time.time()
    d = len(D)
    assert is_admissible_bs(D), f"{name}: D not admissible!"
    D_set = set(D)
    pool = [x for x in range(1, max_val + 1) if x not in D_set and has_tau_ge_2(D, x)]
    # Ascending greedy packing (which won every single case in the previous probe)
    H2: list[int] = []
    for x in pool:
        if find_witness_bs(sorted(D + H2), d + 1, forced=x) is None:
            H2.append(x)
    # Independent full exact verification
    assert find_witness_bs(sorted(D + H2), d + 1) is None
    assert all(has_tau_ge_2(D, x) for x in H2)
    h2_n = len(H2)
    c1, q1 = exact_mc_cover(H2, d, 1)
    n_lo = sum(1 for x in H2 if x < min(D))
    n_mid = sum(1 for x in H2 if min(D) < x < max(D))
    n_hi = sum(1 for x in H2 if x > max(D))
    dt = time.time() - t0
    print(
        f"{name:>18} | d={d:>2} | pool={len(pool):>3} | H2={h2_n:>2} | H2/d^2={h2_n/(d*d):.4f} | "
        f"({n_lo}lo,{n_mid}mid,{n_hi}hi) | MC1={c1}/{h2_n}(Q={q1}) | {dt:.2f}s",
        flush=True,
    )


if __name__ == "__main__":
    print("=== FORTRESS C2 SCALING: fib-adm d=6..9 & topBlock q=2..5 (EXACT DFS) ===", flush=True)
    fib = [1, 2, 4, 8, 16, 33, 67, 135, 271]
    for d in (6, 7, 8, 9):
        D = fib[:d]
        run_scaling_case(f"fib-adm d={d}", D, max(D) + 10)

    for q in (2, 3, 4, 5):
        D = list(range(q * q - q + 1, q * q + q + 1))
        run_scaling_case(f"topBlock q={q} (3x)", D, 3 * max(D))
