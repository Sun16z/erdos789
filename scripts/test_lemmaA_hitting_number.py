#!/usr/bin/env python3
"""
Exact diagnostic for Lemma A (Hitting Number tau_D(x)) and Lemma B (Single-Exchange Sets X_u):
For genuinely MAXIMAL admissible subsets D of positive integer sets P:
  tau_D(x) = min { |R| : R subset D, (D \\ R) U {x} is admissible }.
Measures:
  1. Exact distribution of tau_D(x) across all x in P \\ D.
  2. Exact sizes |X_u| of single-exchange sets (tau_D(x) = 1).
  3. Whether the bulk of P \\ D lives at tau_D(x) = 1 or at high tau_D(x) >= 2.
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations
import random

from redteam_lab import is_admissible_subset


def find_maximal_admissible(P: list[int], prefer_top: bool = True, seed: int = 0) -> list[int]:
    """Build a genuinely maximal admissible subset D of P (no x in P\\D can be added)."""
    order = sorted(P, reverse=True) if prefer_top else list(P)
    if not prefer_top:
        rng = random.Random(seed)
        rng.shuffle(order)
    D: list[int] = []
    for x in order:
        if x <= 0:
            continue
        if is_admissible_subset(D + [x]):
            D.append(x)
    D.sort()
    # Verify genuine maximality
    D_set = set(D)
    for x in P:
        if x not in D_set:
            assert not is_admissible_subset(D + [x]), f"D not maximal: {x} can be added!"
    return D


def compute_tau_and_exchanges(P: list[int], D: list[int]) -> tuple[dict[int, int], dict[int, list[int]]]:
    """Exact computation of tau_D(x) for every x in P \\ D, and X_u for every u in D."""
    D_set = set(D)
    d = len(D)
    taus: dict[int, int] = {}
    X_u: dict[int, list[int]] = {u: [] for u in D}

    for x in P:
        if x in D_set:
            continue
        found = None
        for r in range(1, d + 1):
            for R in combinations(D, r):
                R_set = set(R)
                cand = [a for a in D if a not in R_set] + [x]
                if is_admissible_subset(cand):
                    if r == 1:
                        X_u[R[0]].append(x)
                    if found is None:
                        found = r
            if found is not None:
                break
        assert found is not None
        taus[x] = found
    return taus, X_u


def run_case(name: str, P: list[int], prefer_top: bool = True, seed: int = 0) -> None:
    D = find_maximal_admissible(P, prefer_top=prefer_top, seed=seed)
    taus, X_u = compute_tau_and_exchanges(P, D)
    dist = sorted(Counter(taus.values()).items())
    x_sizes = [len(X_u[u]) for u in D]
    union_X = sum(1 for t in taus.values() if t == 1)
    print(f"\n[{name}] |P|={len(P)}, |D|={len(D)}, D={D}")
    print(f"  tau_D(x) distribution (t: count) = {dist}")
    print(f"  |U_u X_u| (tau=1) = {union_X}/{len(taus)} ({union_X/max(1,len(taus)):.1%}) | |X_u| per u = {x_sizes}")


def main() -> None:
    run_case("interval_1..16 (top-maximal D)", list(range(1, 17)), prefer_top=True)
    run_case("interval_1..16 (rand-maximal D)", list(range(1, 17)), prefer_top=False, seed=1)
    run_case("interval_1..24 (top-maximal D)", list(range(1, 25)), prefer_top=True)
    run_case("interval_1..24 (rand-maximal D)", list(range(1, 25)), prefer_top=False, seed=2)
    # Erdős-Turán Sidon set p=17 (17 elements)
    p = 17
    sidon = sorted(2 * p * k + ((k * k) % p) for k in range(1, p + 1))
    run_case("sidon_ET_17 (top-maximal D)", sidon, prefer_top=True)
    run_case("sidon_ET_17 (rand-maximal D)", sidon, prefer_top=False, seed=3)


if __name__ == "__main__":
    main()
