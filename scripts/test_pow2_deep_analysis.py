#!/usr/bin/env python3
"""
Deep Theoretical & Red-Team Analysis of the Binary Core C_0 = {2^0, ..., 2^{m-1}} (Erdős #789):
D = {1, 2, 4, ..., 2^m}, d = m + 1.

Tests 3 decisive questions with exact bitset hereditary DFS (zero sampling):
1. Scaling of |X_1| / d^2 on pow2 for d = 5..11 under contiguous odd interval {3,5,...,2L+1}
   vs greedy near/random/SA packings from ALL odd integers in [3, 2^{m+1}-1].
2. Exact Comparison: max |X_1| with alpha(X_1) <= d  vs  max |X_1| with alpha(D U X_1) == d!
   Does the presence of C = {2, 4, ..., 2^m} actually restrict X_1 beyond alpha(X_1) <= d,
   or do mixed subsets B_C U B_X of size d+1 kill X_1 much earlier?
3. Witness Anatomy: when adding the next odd element breaks alpha(D U X_1) == d,
   how many elements of the (d+1)-witness come from C vs X_1?
"""

from __future__ import annotations

import random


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


def test_contiguous_odd_interval_vs_alpha() -> None:
    print("=== 1. CONTIGUOUS ODD INTERVAL X = {3, 5, ..., 2L+1} ON D = {1, 2, ..., 2^m} ===")
    print(f"{'d':>2} | {'m':>2} | {'L_max(alpha(X)<=d)':>18} | {'L_max(alpha(D U X)=d)':>21} | {'L/d^2':>7} | {'first D U X witness (|B_C|, |B_X|)'}")
    print("-" * 96)
    for m in range(4, 9):
        d = m + 1
        D = [2**i for i in range(m + 1)]
        C_set = set(D[1:])
        # Max L with alpha(X) <= d
        L_only = 0
        for L in range(1, 40):
            X = [2 * j + 1 for j in range(1, L + 1)]
            if X[-1] > 2**(m + 1) - 1:
                break
            if find_witness_bs(X, d + 1) is not None:
                break
            L_only = L
        # Max L with alpha(D U X) == d
        L_both = 0
        first_w: list[int] | None = None
        for L in range(1, L_only + 2):
            X = [2 * j + 1 for j in range(1, L + 1)]
            if X[-1] > 2**(m + 1) - 1:
                break
            w = find_witness_bs(sorted(D + X), d + 1)
            if w is not None:
                first_w = w
                break
            L_both = L
        if first_w is not None:
            bc = sum(1 for x in first_w if x in C_set)
            bx = sum(1 for x in first_w if x % 2 == 1)
            w_desc = f"({bc}, {bx}) w={first_w}"
        else:
            w_desc = "capped by 2^{m+1}-1"
        print(f"{d:>2} | {m:>2} | {L_only:>18} | {L_both:>21} | {L_both/(d*d):>7.4f} | {w_desc}", flush=True)


def test_greedy_pow2_scaling() -> None:
    print("\n=== 2. GREEDY NEAR + RANDOM PACKING ON D = {1, 2, ..., 2^m} (ALL ODD IN [3, 2^{m+1}-1]) ===", flush=True)
    rng = random.Random(789)
    for m in range(4, 8):
        d = m + 1
        D = [2**i for i in range(m + 1)]
        C_set = set(D[1:])
        all_odds = list(range(3, 2**(m + 1), 2))
        # Near-first greedy packing
        X_near: list[int] = []
        for x in all_odds:
            if find_witness_bs(sorted(D + X_near), d + 1, forced=x) is None:
                X_near.append(x)
        # Also test 5 random shuffles (for m <= 7 where pool <= 127)
        best_rand = 0
        if m <= 7:
            for _ in range(5):
                perm = all_odds[:]
                rng.shuffle(perm)
                Xr: list[int] = []
                for x in perm:
                    if find_witness_bs(sorted(D + Xr), d + 1, forced=x) is None:
                        Xr.append(x)
                if len(Xr) > best_rand:
                    best_rand = len(Xr)
        # Inspect structure of X_near
        max_x = max(X_near) if X_near else 0
        # Check alpha(X_near) alone!
        has_d_in_X = find_witness_bs(X_near, d) is not None
        print(
            f"d={d:>2} (m={m}) | |pool|={len(all_odds):>4} | near U={len(X_near):>2} (U/d^2={len(X_near)/(d*d):.4f}) | "
            f"rand_best={best_rand:>2} | max(X_near)={max_x:>4} | alpha(X_near)==d? {has_d_in_X}"
        )
        if m <= 7:
            print(f"   X_near = {X_near}")


if __name__ == "__main__":
    test_contiguous_odd_interval_vs_alpha()
    test_greedy_pow2_scaling()
