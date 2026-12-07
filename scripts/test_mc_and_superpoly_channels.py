#!/usr/bin/env python3
"""
Red-Team Audit of Candidate Lemma MC & Remaining U(P, D) Attack Vectors (Erdős #789):
1. Coupled Small-Order Multi-Channels (mod 4, 6, 8, 12, 18, 24):
   Tests whether coupled small-order channels (escaping the private-order >= 3 CRT gap lemma)
   can push U(P, D) / d^2 beyond the mod-6 benchmark 0.2200. Exact DFS witness search (no sampling).
2. Super-Polynomial / Multi-Scale Span Attack on Candidate Lemma MC:
   Tests whether a valid maximal (P, D) with alpha(P) = d can have U(P, D) = Omega(d^2)
   (or >= d^2 / 4) while shattering the polynomial-width AP cover C_K(Y, Q) / |Y|
   by placing odd X_1 elements across multi-scale / exponential subset-sum layers of an even core C!
"""

from __future__ import annotations

from itertools import combinations
import math


def extend(L: list[int], x: int) -> list[int] | None:
    """Bitset subset-sum layer extension; returns None if unequal-length sum collision occurs."""
    N = [1] + [L[j] | (L[j - 1] << x) for j in range(1, len(L))] + [L[-1] << x]
    seen = 0
    for bits in N:
        if seen & bits:
            return None
        seen |= bits
    return N


def is_admissible(B: list[int]) -> bool:
    L = [1]
    for x in B:
        L = extend(L, x)
        if L is None:
            return False
    return True


def find_admissible_witness(P: list[int], k: int) -> list[int] | None:
    """Exact hereditary DFS for a k-element admissible subset of P (zero sampling)."""
    P_sorted = sorted(P)
    n = len(P_sorted)

    def rec(idx: int, L: list[int], B: list[int]) -> list[int] | None:
        if len(B) == k:
            return B
        rem_need = k - len(B)
        for j in range(idx, n - rem_need + 1):
            nxt = extend(L, P_sorted[j])
            if nxt is not None:
                w = rec(j + 1, nxt, B + [P_sorted[j]])
                if w is not None:
                    return w
        return None

    return rec(0, [1], [])


def exact_mc_cover(Y: list[int], d: int, K: int) -> tuple[int, int]:
    """
    Exact computation of max_Q C_K(Y, Q) where
      C_K(Y, Q) = max_{a_1..a_d} |Y cap union_{i=1}^d {a_i + Q*t : 0 <= t <= d^K}|.
    Returns (best_cover_size, best_Q).
    """
    Y_s = sorted(set(Y))
    m = len(Y_s)
    if m <= d:
        return (m, 1)
    max_t = d**K
    # Candidate Q: divisors of |y - x| with |y - x| / Q <= d^K
    cand_Q: set[int] = set()
    for i in range(m):
        for j in range(i + 1, m):
            diff = Y_s[j] - Y_s[i]
            # We need diff = Q * t with 1 <= t <= max_t
            # Iterate over t from 1 to min(max_t, diff) if max_t small, else divisors of diff
            if max_t <= 2000:
                for t in range(1, min(max_t, diff) + 1):
                    if diff % t == 0:
                        cand_Q.add(diff // t)
            else:
                # Factor divisors up to sqrt(diff)
                lim = int(math.isqrt(diff))
                for f in range(1, lim + 1):
                    if diff % f == 0:
                        if f <= max_t:
                            cand_Q.add(diff // f)
                        other = diff // f
                        if other <= max_t:
                            cand_Q.add(f)

    best_cov = d
    best_Q = 1
    for Q in cand_Q:
        # Group Y_s by residue mod Q
        groups: dict[int, list[int]] = {}
        for y in Y_s:
            groups.setdefault(y % Q, []).append(y // Q)
        # For each residue group, compute DP[k] = max points covered by k intervals of length <= max_t
        # Since we want sum over all groups with total <= d intervals, use knapsack DP over groups!
        dp = [0] * (d + 1)
        for vals in groups.values():
            vals.sort()
            nv = len(vals)
            # Precompute best single-group cover using c intervals (c <= min(d, nv))
            # Greedy interval cover: actually for 1D sorted points and fixed window width max_t,
            # compute g_dp[i][c] = max points among vals[:i] covered by c intervals of span <= max_t.
            max_c = min(d, nv)
            # Precompute left_idx[i] = smallest index l with vals[i] - vals[l] <= max_t
            left_idx = [0] * nv
            l = 0
            for r in range(nv):
                while vals[r] - vals[l] > max_t:
                    l += 1
                left_idx[r] = l
            g_prev = [0] * (nv + 1)
            g_best = [0] * (max_c + 1)
            for c in range(1, max_c + 1):
                g_cur = [0] * (nv + 1)
                for r in range(nv):
                    # Either skip vals[r], or end c-th interval at vals[r] covering [left_idx[r]..r]
                    take = g_prev[left_idx[r]] + (r - left_idx[r] + 1)
                    g_cur[r + 1] = take if take > g_cur[r] else g_cur[r]
                g_best[c] = g_cur[nv]
                g_prev = g_cur
            # Merge g_best into global dp
            new_dp = dp[:]
            for used in range(d + 1):
                if dp[used] == 0 and used > 0:
                    continue
                for c in range(1, min(max_c, d - used) + 1):
                    val = dp[used] + g_best[c]
                    if val > new_dp[used + c]:
                        new_dp[used + c] = val
            dp = new_dp
        if dp[d] > best_cov:
            best_cov = dp[d]
            best_Q = Q
    return (best_cov, best_Q)


def test_coupled_small_order_channels() -> None:
    print("=== 1. COUPLED SMALL-ORDER MULTI-CHANNELS (EXACT ALPHA(P)=d VERIFIED) ===")
    print(f"{'Q':>3} | {'H (reps)':>12} | {'d':>2} | {'L_max':>5} | {'U':>3} | {'U/d^2':>7} | {'first failure witness len'}")
    print("-" * 74)
    configs = [
        (4, [1, 2], [6, 8]),
        (6, [2, 3], [6, 8]),
        (8, [2, 4], [6, 8]),
        (8, [1, 2, 4], [6]),
        (12, [3, 4], [6, 8]),
        (12, [4, 6], [6, 8]),
        (12, [3, 4, 6], [6]),
        (18, [6, 9], [6]),
    ]
    for Q, H, ms in configs:
        for m in ms:
            q = m // 2
            N = q * (q + 1)
            C = [Q * i for i in range(N - m + 1, N + 1)]
            D = C + H
            d = len(D)
            if not is_admissible(D):
                continue
            L_max = 0
            fail_w = None
            for L in range(1, 25):
                Y_all = [a + Q * j for a in H for j in range(1, L + 1)]
                w = find_admissible_witness(D + Y_all, d + 1)
                if w is not None:
                    fail_w = w
                    break
                L_max = L
            safe_Y = [a + Q * j for a in H for j in range(1, L_max + 1)]
            # Verify all safe_Y are in U(P, D)
            U_set: set[int] = set()
            for u in D:
                D_minus = [a for a in D if a != u]
                for x in safe_Y:
                    if is_admissible(D_minus + [x]):
                        U_set.add(x)
            U = len(U_set)
            print(
                f"{Q:>3} | {str(H):>12} | {d:>2} | {L_max:>5} | {U:>3} | {U / (d * d):>7.4f} | "
                f"{len(fail_w) if fail_w else 'none'}"
            )


def test_superpoly_mc_attack() -> None:
    print("\n=== 2. MULTI-SCALE / SUPER-POLYNOMIAL PARITY ATTACK ON CANDIDATE LEMMA MC ===")
    # Construct even core C with HUGE geometric gaps vs top-block C, plus odd X_1 scattered across
    # distinct subset-sum layers of C/2 so every pair {x, y} in X_1 collides with C, keeping alpha(P)=d!
    # Wait: test on a 2-block / multi-scale even core C = 2 * C0!
    # For small d, take C0 admissible of size m, C = 2*C0, D = C U {1} (d = m + 1).
    # Any odd x is automatically in X_1 (C U {x} admissible by mod 2!).
    # We greedily add odd numbers x chosen from LARGE, exponentially separated targets
    # (specifically 2*s - 1 where s is a subset sum of C0 of size >= 2, or 2*s + 1)
    # ONLY IF alpha(D U X_1 U {x}) == d (exact DFS verified)!
    for m in (6, 8):
        q = m // 2
        N = q * (q + 1)
        # Scale-stretched even core: top-block C0 = {N-m+1 .. N}
        C0 = list(range(N - m + 1, N + 1))
        C = [2 * x for x in C0]
        D = C + [1]
        d = len(D)
        assert is_admissible(D)

        # Generate candidate odd numbers spanning ALL subset-sum layers of C0 (far wider than d^1):
        # Specifically, for each r = 1..m-1, layer sum s of C0 gives odd candidate 2*s - 1 and 2*s + 1.
        # Pick greedily from LARGEST / most dispersed layers first to minimize AP clustering!
        cands: set[int] = set()
        for r in range(1, m):
            for comb in combinations(C0, r):
                s = sum(comb)
                if 2 * s - 1 > 1:
                    cands.add(2 * s - 1)
                cands.add(2 * s + 1)
        # Sort candidates by bit-reversal / dispersed stride to avoid short APs
        cand_list = sorted(cands)
        # Sample dispersed order: pick farthest-point order
        ordered: list[int] = []
        if cand_list:
            # Start with min and max, then iteratively pick candidate farthest from already chosen
            # (limit pool to 120 evenly spaced candidates for fast exact DFS)
            step = max(1, len(cand_list) // 120)
            pool = cand_list[::step]
            chosen_pool: list[int] = [pool[-1], pool[0]]
            rem = set(pool[1:-1])
            while rem:
                best_x = max(rem, key=lambda x: min(abs(x - y) for y in chosen_pool))
                chosen_pool.append(best_x)
                rem.remove(best_x)
            ordered = chosen_pool

        X1: list[int] = []
        for x in ordered:
            if x in D:
                continue
            if find_admissible_witness(D + X1 + [x], d + 1) is None:
                X1.append(x)
                if len(X1) >= 20:
                    break
        # Verify exact alpha(P) == d and every x in X1 is indeed in X_1
        assert find_admissible_witness(D + X1, d + 1) is None
        assert all(is_admissible(C + [x]) for x in X1)

        span = max(X1) - min(X1) if len(X1) >= 2 else 0
        print(f"Top-block parity d={d} (m={m}): |X_1|={len(X1)}, |X_1|/d^2={len(X1)/(d*d):.4f}, span={span} (d^2={d*d}, d^3={d**3})")
        for K in (1, 2):
            cov, best_Q = exact_mc_cover(X1, d, K)
            print(f"  MC cover K={K} (width <= d^{K}={d**K}): C_K={cov}/{len(X1)} ({cov/len(X1):.3f}), best_Q={best_Q}")


if __name__ == "__main__":
    test_coupled_small_order_channels()
    test_superpoly_mc_attack()
