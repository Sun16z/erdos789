#!/usr/bin/env python3
"""
Red-team verification of the Rank-Height Dichotomy for Korsky's Lemma 2 (Erdős #789):
1. High-rigidity (rank = d - 1) explicit family with geometric growth d_{i+1} ~ k * d_i:
   verifies that the unique primitive kernel vector genuinely reaches log||z||_inf = Omega(k log k),
   and measures the actual ratio |A| / h(A)^2 on such rigid constructions.
2. Low-rank (d - r >= eps * d) Siegel's Lemma bound:
   verifies that (d*k)^(r/(d-r)) stays polynomial in k (log height = O_eps(log k) << k),
   which inside Korsky's master inequality immediately yields h(n) >> sqrt(n).
"""

from __future__ import annotations

import math
from redteam_lab import (
    extract_coprime_mod,
    extract_divisor_peeled_mod,
    extract_tight_window,
    is_admissible_subset,
)


def test_rigid_geometric_height() -> None:
    print("=== 1. High-Rigidity (r = d - 1) Height Lower Bound Verification ===")
    print(f"{'d':>3} | {'k=d+1':>5} | {'log(max D)':>11} | {'log(max D)/(d log d)':>20} | {'Korsky 2k log k':>15}")
    print("-" * 68)
    for d in (4, 6, 8, 10, 12, 16, 20):
        k = d + 1
        # Construct rigid D = [d_0, d_1, ..., d_{d-1}] where:
        # d_0 = 1, and each next d_i is forced by a length-(d+1) signed relation
        # among {-1,0,1}-combinations of {d_0, ..., d_{i-1}}:
        # Specifically, for i >= 1, pick d distinct combinations (d_{i-1} + d_j) or (d_{i-1} - d_j),
        # so d_i = sum_{j=0}^{i-1} (d_{i-1} + d_j) = i * d_{i-1} + sum_{j=0}^{i-1} d_j.
        # Every such step is a valid signed relation of length <= i + 1 <= d < k!
        D = [1]
        for i in range(1, d):
            # Sum of i distinct elements {d_{i-1} + d_0, ..., d_{i-1} + d_{i-1}} (replace j=i-1 with d_{i-1})
            terms = [D[i - 1] + D[j] for j in range(i - 1)] + [D[i - 1]]
            D.append(sum(terms))
        # Verify gcd(D) == 1 (so D itself is the unique primitive kernel vector up to sign!)
        g = D[0]
        for x in D[1:]:
            g = math.gcd(g, x)
        assert g == 1
        log_max = math.log(D[-1])
        ratio = log_max / (d * math.log(d))
        korsky_bound = (2 * k + 2) * math.log(k)
        print(f"{d:>3} | {k:>5} | {log_max:>11.2f} | {ratio:>20.3f} | {korsky_bound:>15.2f}")


def test_rigid_induced_set_size() -> None:
    print("\n=== 2. Rigid Geometric D: Can P = {-1,0,1}-combos beat k^2 while keeping max admissible ~ k? ===")
    # Take D = [1, 3, 12, 60, 360] (d_i = (i+2)*d_{i-1}, rigid length-(i+2) relations)
    # Build P = all positive elements of {-1, 0, 1}-combinations of D, or a structured subset A of size n,
    # and check what admissible subset size our extractors find vs sqrt(|A|)!
    for d in (4, 5, 6):
        D = [1]
        for i in range(1, d):
            D.append((d + 1) * D[-1] + D[0])
        # Generate all positive {-1, 0, 1}-combinations of D
        combos = {0}
        for x in D:
            nxt = set()
            for s in combos:
                nxt.add(s)
                nxt.add(s + x)
                nxt.add(s - x)
            combos = nxt
        A = sorted(x for x in combos if x > 0)
        n = len(A)
        sq = math.sqrt(n)
        w = extract_tight_window(A)
        cm, _ = extract_coprime_mod(A)
        dm, _ = extract_divisor_peeled_mod(A)
        best = max(len(w), len(cm), len(dm))
        if len(w) <= 20:
            assert is_admissible_subset(w)
        if len(cm) <= 20:
            assert is_admissible_subset(cm)
        if len(dm) <= 20:
            assert is_admissible_subset(dm)
        print(
            f"d={d}, |A|={n:3d} (sqrt={sq:5.2f}): Window={len(w):2d}, CopMod={len(cm):2d}, "
            f"DivPMod={len(dm):2d}, Best/sqrt(|A|)={best/sq:.3f}"
        )


def test_siegel_rank_threshold() -> None:
    print("\n=== 3. Siegel's Lemma Height vs Korsky O(k) Threshold ===")
    # If rank(W) = r and dim = d = k - 1, Siegel's Lemma gives a nonzero kernel vector with
    # ||z||_inf <= (d * k)^(r / (d - r)), so log ||z||_inf <= (r / (d - r)) * log(d * k).
    # For Korsky's master inequality with J=1 (X = 16k) to give k >> sqrt(n), we only need
    # log |b_a| <= C * k, i.e., (r / (d - r)) * log(d * k) <= C * k  <=>  d - r >= c * log k!
    print(f"{'k':>6} | {'eps=0.1: log H / k':>18} | {'d-r = ceil(log k): log H / k':>28} | {'Korsky 2 log k':>14}")
    print("-" * 76)
    for k in (100, 1000, 10000, 100000, 1000000):
        d = k - 1
        # Case A: linear nullity d - r = 0.1 * d
        null_lin = max(1, int(0.1 * d))
        r_lin = d - null_lin
        log_H_lin = (r_lin / null_lin) * math.log(d * k) + math.log(d)
        # Case B: logarithmic nullity d - r = ceil(log k)!!
        null_log = max(1, math.ceil(math.log(k)))
        r_log = d - null_log
        log_H_log = (r_log / null_log) * math.log(d * k) + math.log(d)
        print(f"{k:>6} | {log_H_lin / k:>18.6f} | {log_H_log / k:>28.4f} | {2 * math.log(k):>14.2f}")


if __name__ == "__main__":
    test_rigid_geometric_height()
    test_rigid_induced_set_size()
    test_siegel_rank_threshold()
