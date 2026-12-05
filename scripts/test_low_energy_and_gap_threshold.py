#!/usr/bin/env python3
"""
Main-Battlefield Red-Team Lab (Erdős #789):
1. Low-Energy Probabilistic Deletion Test:
   Constructs a genuine dense Sidon set A in [1, p^2 + p] (Singer / Erdős-Turán construction,
   minimal additive energy E(A) = 2n^2 - n) and measures actual (r, s)-collisions (r != s)
   in uniformly random subsets B of size k ~ sqrt(n).
2. Intermediate-Ratio Scale-Jump Test:
   Tests whether a basis D with d_i ~ M * d_{i-1} (for M = 2, sqrt(k), k, 2k) can remain
   a maximal admissible subset of a large subset P of {-1, 0, 1}-combinations.
"""

from __future__ import annotations

from collections import Counter
import math
import random

from redteam_lab import extract_tight_window, is_admissible_subset


def make_erdos_turan_sidon(p: int) -> list[int]:
    """
    Erdős-Turán Sidon set of size p inside [1, 2p^2]:
    a_k = 2*p*k + (k^2 mod p) for k = 1, ..., p.
    Guaranteed Sidon (all pairwise sums distinct) => minimal additive energy E(A) = 2p^2 - p!
    """
    return sorted(2 * p * k + ((k * k) % p) for k in range(1, p + 1))


def count_collisions_by_length(B: list[int]) -> dict[tuple[int, int], int]:
    """
    Exact count of disjoint (r, s)-collisions (r > s >= 1) in B via subset enumeration
    (fast for |B| <= 16).
    """
    by_sum: dict[int, list[tuple[int, int]]] = {}
    k = len(B)
    for mask in range(1, 1 << k):
        s = 0
        cnt = 0
        m = mask
        idx = 0
        while m:
            if m & 1:
                s += B[idx]
                cnt += 1
            m >>= 1
            idx += 1
        by_sum.setdefault(s, []).append((cnt, mask))
    colls: Counter[tuple[int, int]] = Counter()
    for items in by_sum.values():
        if len(items) < 2:
            continue
        for i in range(len(items)):
            r, m1 = items[i]
            for j in range(i + 1, len(items)):
                s, m2 = items[j]
                if r != s and (m1 & m2) == 0:
                    pair = (max(r, s), min(r, s))
                    colls[pair] += 1
    return dict(colls)


def test_prob_deletion_on_sidon() -> None:
    print("=== 1. RED-TEAM TEST: Uniform Random Subsets of Dense Sidon Sets (Erdős-Turán) ===")
    rng = random.Random(789)
    for p in (37, 67, 101, 151):
        A = make_erdos_turan_sidon(p)
        n = len(A)
        k = max(4, round(math.sqrt(n)))
        trials = 100
        adm_count = 0
        total_colls: Counter[tuple[int, int]] = Counter()
        for _ in range(trials):
            B = rng.sample(A, k)
            colls = count_collisions_by_length(B)
            if not colls:
                adm_count += 1
            for pair, c in colls.items():
                total_colls[pair] += c
        top_pairs = sorted(total_colls.items(), key=lambda kv: -kv[1])[:4]
        top_str = ", ".join(f"{pair}:{cnt/trials:.2f}" for pair, cnt in top_pairs)
        print(
            f"n={n:3d} (max A={max(A):5d}), k={k:2d}: admissible={adm_count:3d}/{trials} | "
            f"avg collisions/trial: {top_str}"
        )


def test_scale_jump_tight_window() -> None:
    print("\n=== 2. Scale-Jump Ratio M vs Maximal Admissible Window in P = {-1,0,1}-combos(D) ===")
    for d in (6, 7):
        k = d + 1
        for label, M in [("M=2", 2), ("M=sqrt(k)", max(2, round(math.sqrt(k)))), ("M=k", k), ("M=2k", 2 * k)]:
            D = [1]
            for _ in range(1, d):
                D.append(M * D[-1] + 1)
            combos = {0}
            for x in D:
                nxt = set()
                for s in combos:
                    nxt.add(s)
                    nxt.add(s + x)
                    nxt.add(s - x)
                combos = nxt
            P = sorted(x for x in combos if x > 0)
            w = len(extract_tight_window(P))
            # Check top-scale cluster size (elements > D[-1]/2)
            top_cluster = [x for x in P if x > D[-1] // 2]
            top_ratio = max(top_cluster) / min(top_cluster)
            print(
                f"d={d}, {label:<9}: |P|={len(P):4d}, log(max D)/(d log d)={math.log(D[-1])/(d*math.log(d)):.3f}, "
                f"top_cluster={len(top_cluster):4d}, R/L={top_ratio:.3f}, Window={w:3d} (vs d={d})"
            )


if __name__ == "__main__":
    test_prob_deletion_on_sidon()
    test_scale_jump_tight_window()
