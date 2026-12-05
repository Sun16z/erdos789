#!/usr/bin/env python3
"""
Red-team verification of Globalizing the Small-Prime Window Boost Lemma (Erdős #789):
Tests the exact effective-window count B_eff = m^2 / sum_j m_j^2 and resulting lower bound
from summing Korsky's valuation inequality over primes p in (k/M, 16k]:
  (m / (4 * k * B_eff)) * log(16 * M) <= 2 * k * log(k) + O(k)
  => k >= c * sqrt(n * log(16*M) / (B_eff * log(k))).
Compares:
  Case A (Top-heavy / concentrated in O(1) scales): B_eff = O(1) => beats Korsky and hits Theta(sqrt(n))!
  Case B (Adversarial uniform spread across top d - log_3(n) scales): B_eff = Theta(k) => collapses!
"""

from __future__ import annotations

import math


def test_effective_window_dichotomy() -> None:
    print("=== 1. Global Small-Prime Window Boost: Concentrated vs Uniformly-Spread Adversary ===")
    print(f"{'k':>6} | {'M=sqrt(k)':>9} | {'Korsky factor':>13} | {'Top-heavy B_eff':>15} | {'Top-heavy gain':>14} | {'Spread B_eff':>12} | {'Spread gain':>11}")
    print("-" * 96)
    for k in (100, 1000, 10000, 100000):
        d = k - 1
        n = k * k  # target regime n ~ k^2
        M = math.sqrt(k)
        # Korsky baseline factor inside sqrt(n * factor): log(log(k)) / log(k)
        korsky_fac = math.log(math.log(k)) / math.log(k)

        # Case A: All {-1,0,1}-combos of D (geometrically dominated by top scales:
        # scale j has 3^(j-1) combos => m_j proportional to 3^j)
        # sum_{j=1}^d 3^j ~ (3/2) * 3^d, sum (3^j)^2 ~ (9/8) * 9^d => B_eff -> (9/4)/(9/8) = 2.0!
        m_top = [3.0 ** (j - d) for j in range(1, d + 1)]
        tot_a = sum(m_top)
        b_eff_top = (tot_a * tot_a) / sum(x * x for x in m_top)
        fac_top = math.log(16 * M) / (b_eff_top * 2 * math.log(k))

        # Case B: Adversary puts equal mass into every scale j where 3^(j-1) >= n / d
        j_start = math.ceil(math.log(max(1, n / d), 3)) + 1
        active_scales = max(1, d - j_start + 1)
        b_eff_spread = float(active_scales)
        fac_spread = math.log(16 * M) / (b_eff_spread * 2 * math.log(k))

        print(
            f"{k:>6} | {M:>9.1f} | {korsky_fac:>13.5f} | {b_eff_top:>15.2f} | "
            f"{fac_top / korsky_fac:>13.2f}x | {b_eff_spread:>12.0f} | {fac_spread / korsky_fac:>10.5f}x"
        )


def test_exact_uniform_spread_construction() -> None:
    print("\n=== 2. Concrete Construction of Uniformly-Spread M=sqrt(k) Set (d=10, k=11) ===")
    d = 10
    k = d + 1
    M = max(2, round(math.sqrt(k)))  # M = 3
    D = [1]
    for _ in range(1, d):
        D.append(M * D[-1] + 1)
    # Count available positive elements per top-index scale j (0..d-1): exactly 3^j!
    # Suppose target |P| = 200 (~ 1.65 * k^2). How many scales can hold >= 25 elements each?
    target_per_scale = 25
    counts = [min(target_per_scale, 3**j) for j in range(d)]
    total = sum(counts)
    b_eff = (total * total) / sum(c * c for c in counts)
    print(f"d={d}, k={k}, M={M}, per-scale counts = {counts}")
    print(f"Total |P| = {total} ({total/(k*k):.2f}*k^2), B_eff = {b_eff:.2f} (vs d={d})")
    lhs_factor = math.log(16 * M) / (b_eff * 2 * math.log(k))
    korsky_factor = math.log(math.log(k)) / math.log(k)
    print(f"Boost factor = {lhs_factor:.4f} vs Korsky factor = {korsky_factor:.4f} (ratio = {lhs_factor/korsky_factor:.2f}x)")
    assert b_eff > d * 0.65
    print("RED-TEAM VERDICT: Adversarial uniform spread across top d - O(log k) scales kills the global boost!")


if __name__ == "__main__":
    test_effective_window_dichotomy()
    test_exact_uniform_spread_construction()
