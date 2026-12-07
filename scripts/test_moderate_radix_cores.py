#!/usr/bin/env python3
"""
Exact Red-Team Audit of Moderate-Radix Carry-Allowing Even Cores (Erdős #789):
Tests the ONLY remaining blind spot of the even-core parity model C = 2*C_0, D = C U {1}:
cores with ratio in [2, d] where carries CAN propagate so the Low-Bit Residue Lemma does NOT apply!

Families tested (all exact arithmetic, exact hereditary DFS for alpha(P)=d, exact DP for MC):
1. Powers of 2: C_0 = {2^0, ..., 2^{m-1}} (m = 4, 5, 6, 7)
2. Powers of 3: C_0 = {3^0, ..., 3^{m-1}} (m = 4, 5, 6, 7)
3. Powers of 4 and 5: C_0 = {4^i}, {5^i} (m = 5, 6)
4. Doubling+1 carry-rich admissible core: {1, 2, 5, 11, 23, 47, 95} (m = 5, 6, 7)
5. Ratio ~2.6 Sidon-like admissible core: {1, 4, 11, 29, 76, 199, 521} (m = 5, 6, 7)
"""

from __future__ import annotations

from bisect import bisect_left
from itertools import combinations


def extend(L: dict[int, int], x: int) -> dict[int, int] | None:
    out = L.copy()
    for s, k in L.items():
        t = s + x
        if t in L and L[t] != k + 1:
            return None
        out[t] = k + 1
    return out


def is_admissible(A: list[int]) -> bool:
    L = {0: 0}
    for x in A:
        L = extend(L, x)
        if L is None:
            return False
    return True


def find_witness(A: list[int], k: int, forced: int | None = None) -> tuple[int, ...] | None:
    """Exact hereditary DFS for a k-element admissible subset of A (optionally forcing `forced`)."""
    n = len(A)

    def go(i: int, r: int, L: dict[int, int]) -> tuple[int, ...] | None:
        if r == 0:
            return ()
        for j in range(i, n - r + 1):
            nxt = extend(L, A[j])
            if nxt is not None:
                w = go(j + 1, r - 1, nxt)
                if w is not None:
                    return (A[j],) + w
        return None

    if forced is None:
        return go(0, k, {0: 0})
    w = go(0, k - 1, {0: 0, forced: 1})
    return None if w is None else (forced,) + w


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


def candidate_pool(C: list[int]) -> list[int]:
    """Complete odd candidate pool from Lemma 1: x = +-1 + sum eps_a c > 1 with D U {x} inadmissible."""
    S = {0}
    for c in C:
        S = S | {s + c for s in S} | {s - c for s in S}
    return sorted({s + t for s in S for t in (-1, 1) if s + t > 1 and not is_admissible(C + [1, s + t])})


def pack_X1(C: list[int], V: list[int], mode: str) -> list[int]:
    D = C + [1]
    d = len(D)
    X: list[int] = []
    rem = set(V)
    while rem:
        if mode == "near":
            x = min(rem)
        elif mode == "far":
            x = max(rem)
        else:
            x = max(rem, key=lambda a: (min(abs(a - b) for b in X + [1]), -a))
        rem.remove(x)
        if find_witness(D + X, d + 1, forced=x) is None:
            X.append(x)
            rem = {y for y in rem if not is_admissible(C + [x, y])}
    return sorted(X)


def run_case(name: str, C0: list[int]) -> None:
    C = [2 * a for a in C0]
    D = C + [1]
    d = len(D)
    assert is_admissible(D), f"Core {name} not admissible!"
    V = candidate_pool(C)
    best_X: list[int] = []
    best_mode = ""
    mode_counts = []
    for mode in ("near", "spread", "far"):
        X = pack_X1(C, V, mode)
        mode_counts.append(len(X))
        if len(X) > len(best_X):
            best_X = X
            best_mode = mode
    # Independent exact verification
    assert find_witness(sorted(D + best_X), d + 1) is None
    assert all(x % 2 == 1 and x > 1 and is_admissible(C + [x]) for x in best_X)
    c1, q1 = exact_mc_cover(best_X, d, 1)
    c2, q2 = exact_mc_cover(best_X, d, 2)
    u = len(best_X)
    span = (max(best_X) - min(best_X)) if u >= 2 else 0
    print(
        f"{name:>20} | d={d} | |V|={len(V):>4} | U={u:>2} ({mode_counts}, {best_mode:>6}) | "
        f"U/d={u/d:.2f} | U/d^2={u/(d*d):.4f} | span={span:>5} | MC1={c1}/{u}(Q={q1}) | MC2={c2}/{u}(Q={q2})",
        flush=True,
    )


if __name__ == "__main__":
    print("=== MODERATE-RADIX CARRY-ALLOWING EVEN CORES: EXACT |X_1| & MC AUDIT ===")
    for m in (4, 5, 6, 7):
        run_case(f"pow2 (m={m})", [2**i for i in range(m)])
    for m in (4, 5, 6, 7):
        run_case(f"pow3 (m={m})", [3**i for i in range(m)])
    for m in (5, 6):
        run_case(f"pow4 (m={m})", [4**i for i in range(m)])
    for m in (5, 6):
        run_case(f"pow5 (m={m})", [5**i for i in range(m)])
    dbl1 = [1, 2, 5, 11, 23, 47, 95]
    for m in (5, 6, 7):
        run_case(f"2a+1 (m={m})", dbl1[:m])
    sid = [1, 4, 11, 29, 76, 199, 521]
    for m in (5, 6, 7):
        run_case(f"ratio2.6 (m={m})", sid[:m])
