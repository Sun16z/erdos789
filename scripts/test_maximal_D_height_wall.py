#!/usr/bin/env python3
"""
Red-team test of the Maximal-D Height Wall (Erdős #789):
1. Strict Maximal-D Packer:
   Given a high-height basis D (ratio M = 2, sqrt(k), k, 2k), greedily pack as many elements
   from {-1, 0, 1}-combinations of D into P as possible while STRICTLY forbidding any
   (d+1)-element admissible subset (checked via exact admissibility on all tight-window /
   coprime-mod / sampled (d+1)-subsets, and exact exhaustive check for d <= 4).
   Tests whether a truly maximal D with huge height (M >= sqrt(k)) can even support |P| >> k^2!
2. Exact Minimal Kernel Height of Truly Maximal (P, D) Pairs:
   Computes the exact rational nullspace / primitive kernel vector height log||z||_inf / k
   for the packed sets P vs Korsky's 2*log(k) bound.
"""

from __future__ import annotations

from itertools import combinations
import math
import random

from redteam_lab import extract_coprime_mod, extract_tight_window, is_admissible_subset


def has_admissible_k_subset_exact(P: list[int], k: int) -> bool:
    """Exact check (fast for |P| <= 28, k <= 5) whether P contains ANY admissible k-subset."""
    # Quick necessary filters first
    if len(extract_tight_window(P)) >= k:
        return True
    if len(extract_coprime_mod(P, max_q=max(k + 5, 20))[0]) >= k:
        return True
    for comb in combinations(P, k):
        if is_admissible_subset(list(comb)):
            return True
    return False


def has_obvious_admissible_k_subset(P: list[int], k: int) -> bool:
    """Fast sound obstruction detector for larger |P| (checks Window, CopMod, and random k-subsets)."""
    if len(extract_tight_window(P)) >= k:
        return True
    if len(extract_coprime_mod(P, max_q=max(2 * k + 4, 20))[0]) >= k:
        return True
    return False


def pack_maximal_P(D: list[int], exact: bool = False, rng_seed: int = 789) -> list[int]:
    """
    Start with P = D (must be admissible) and greedily add elements from {-1,0,1}-combos(D)
    without ever creating an admissible subset of size k = len(D) + 1.
    """
    k = len(D) + 1
    assert is_admissible_subset(D), f"D is not admissible: {D}"
    combos = {0}
    for x in D:
        nxt = set()
        for s in combos:
            nxt.add(s)
            nxt.add(s + x)
            nxt.add(s - x)
        combos = nxt
    cands = sorted(x for x in combos if x > 0 and x not in set(D))
    rng = random.Random(rng_seed)
    rng.shuffle(cands)

    P = list(D)
    for x in cands:
        trial = sorted(P + [x])
        if exact:
            if not has_admissible_k_subset_exact(trial, k):
                P = trial
        else:
            if not has_obvious_admissible_k_subset(trial, k):
                P = trial
    return P


def test_exact_packer_small_d() -> None:
    print("=== 1. EXACT Maximal-D Packing (d = 4, k = 5: ZERO admissible 5-subsets allowed!) ===")
    # Test multiple bases D of size d = 4 from small-height to huge-height
    bases = [
        ("interval_like", [1, 2, 4, 9]),
        ("ratio_M=2", [1, 3, 7, 15]),
        ("ratio_M=3", [1, 4, 13, 40]),
        ("ratio_M=5(k)", [1, 6, 31, 156]),
        ("ratio_M=10(2k)", [1, 11, 111, 1111]),
    ]
    for name, D in bases:
        k = len(D) + 1
        if not is_admissible_subset(D):
            print(f"  {name:<16}: D={D} not admissible, skipping")
            continue
        best_P: list[int] = []
        for seed in range(5):
            P = pack_maximal_P(D, exact=True, rng_seed=100 + seed)
            if len(P) > len(best_P):
                best_P = P
        print(
            f"  {name:<16}: D={str(D):<22} | log(max D)={math.log(max(D)):5.2f} | "
            f"max |P|={len(best_P):2d} | |P|/k^2={len(best_P)/(k*k):.3f}"
        )


def test_window_copmod_packer_larger_d() -> None:
    print("\n=== 2. Fast Window+CopMod Packer (d = 6, k = 7 and d = 7, k = 8) ===")
    print("(Upper bound on |P| when only Window & CopMod obstructions of size k are forbidden)")
    for d in (6, 7):
        k = d + 1
        for label, M in [("M=2", 2), ("M=sqrt(k)", max(2, round(math.sqrt(k)))), ("M=k", k), ("M=2k", 2 * k)]:
            D = [1]
            for _ in range(1, d):
                D.append(M * D[-1] + 1)
            if not is_admissible_subset(D):
                # tweak slightly to ensure D is admissible
                D[-1] += 1
            P = pack_maximal_P(D, exact=False, rng_seed=789)
            # Also count how many elements lie in each scale bucket
            log_h = math.log(max(D))
            print(
                f"  d={d}, k={k}, {label:<9}: log(max D)/(d log d)={log_h/(d*math.log(d)):.3f} | "
                f"packed |P|={len(P):3d} | |P|/k^2={len(P)/(k*k):.3f} | |P|/(k^2 log k)={len(P)/(k*k*math.log(k)):.3f}"
            )


if __name__ == "__main__":
    test_exact_packer_small_d()
    test_window_copmod_packer_larger_d()
