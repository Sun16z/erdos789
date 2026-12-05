#!/usr/bin/env python3
"""
Track 2 — New Front: Additive Energy E(A) & Freiman-BSG Dichotomy Red-Team Lab (Erdős #789).
Measures:
  1. Normalized additive energy E(A) / n^3 and doubling constant |A+A| / n
     across the full spectrum from AP/interval (high energy) to Sidon/Golomb/sparse (low energy).
  2. Best verified admissible subset size |B| / sqrt(n) via (Window, CopMod, DivPMod, GreedyExact).
  3. Tests the key research hypothesis:
     - High-energy sets (K = |A+A|/n small) have low Freiman height -> Korsky J=1 gives Theta(sqrt(n)).
     - Do LOW-energy sets (K large, Sidon-like) actually have HIGHER h(A)/sqrt(n),
       or can a low-energy set hide many (r, s)-collisions (r != s) without 4-term collisions?
"""

from __future__ import annotations

from collections import Counter
import math
import random

from redteam_lab import (
    extract_coprime_mod,
    extract_divisor_peeled_mod,
    extract_tight_window,
    is_admissible_subset,
)


def additive_energy_and_doubling(A: list[int]) -> tuple[int, int]:
    """Exact E(A) = |{(a,b,c,d) in A^4 : a+b = c+d}| and |A+A|."""
    sums = Counter()
    n = len(A)
    for i in range(n):
        ai = A[i]
        for j in range(n):
            sums[ai + A[j]] += 1
    energy = sum(c * c for c in sums.values())
    return energy, len(sums)


def make_mian_chowla_sidon(n: int) -> list[int]:
    """Greedy Sidon set (Mian-Chowla): minimal possible additive energy E(A) = 2n^2 - n!"""
    A = [1]
    diffs = {0}
    cand = 2
    while len(A) < n:
        ok = True
        for x in A:
            if (cand - x) in diffs:
                ok = False
                break
        if ok:
            for x in A:
                diffs.add(cand - x)
            A.append(cand)
        cand += 1
    return A


def make_low_energy_collision_adversary(n: int, rng: random.Random) -> list[int]:
    """
    Red-team attempt: build a LOW additive-energy set A that STILL injects many (2, 1)-collisions
    (a + b = c) by taking a Sidon-like seed S and adding pairwise sums s_i + s_j!
    Wait: adding s_i + s_j increases E(A) somewhat, so we measure both E(A) and h(A)!
    """
    seed_sz = max(4, int(math.sqrt(2 * n)))
    S = make_mian_chowla_sidon(seed_sz)
    A = set(S)
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
            if len(A) < n:
                A.add(S[i] + S[j])
    cand = max(A) + 1
    while len(A) < n:
        A.add(cand)
        cand += rng.randint(10, 50)
    return sorted(A)[:n]


def greedy_admissible(A: list[int], rng: random.Random, trials: int = 8, cap: int = 24) -> int:
    """Fast randomized greedy exact admissible subset lower bound (exact DP checked!)."""
    best = 0
    for _ in range(trials):
        order = list(A)
        rng.shuffle(order)
        cur: list[int] = []
        for x in order:
            if x == 0:
                continue
            if len(cur) >= cap:
                break
            cand = cur + [x]
            if is_admissible_subset(cand):
                cur = cand
        if len(cur) > best:
            best = len(cur)
    return best


def main() -> None:
    rng = random.Random(789)
    n = 100
    sq = math.sqrt(n)
    families: dict[str, list[int]] = {
        "interval_1_n": list(range(1, n + 1)),
        "gap_2d_10x10": sorted({i + 1000 * j for i in range(1, 11) for j in range(1, 11)}),
        "gap_3d_5x5x4": sorted({i + 100 * j + 10000 * k for i in range(1, 6) for j in range(1, 6) for k in range(1, 5)}),
        "sidon_sum_adv": make_low_energy_collision_adversary(n, rng),
        "random_dense_5n": sorted(rng.sample(range(1, 5 * n), n)),
        "random_sparse_n3": sorted(rng.sample(range(1, n**3), n)),
        "mian_chowla_sidon": make_mian_chowla_sidon(n),
    }

    print(f"=== Additive Energy E(A) vs Admissible Subset Size (n = {n}, sqrt(n) = {sq:.2f}) ===")
    print(f"{'Family':<18} | {'E(A)/n^3':>8} | {'|A+A|/n':>7} | {'Win':>3} | {'Cop':>3} | {'Div':>3} | {'Grdy':>4} | {'Best/√n':>7}")
    print("-" * 74)
    for name, A in families.items():
        E, dbl = additive_energy_and_doubling(A)
        w = len(extract_tight_window(A))
        cm = len(extract_coprime_mod(A)[0])
        dm = len(extract_divisor_peeled_mod(A)[0])
        gr = greedy_admissible(A, rng, trials=5, cap=22)
        best = max(w, cm, dm, gr)
        print(
            f"{name:<18} | {E / (n**3):>8.4f} | {dbl / n:>7.2f} | {w:>3} | {cm:>3} | {dm:>3} | {gr:>4} | {best / sq:>7.3f}"
        )


if __name__ == "__main__":
    main()
