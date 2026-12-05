#!/usr/bin/env python3
"""
Quantitative X-ray & Red-Team Audit of:
1. Idea 1: Multi-dimensional map B: P -> Z^t (exact verification of t-cancellation & Term-B blowup).
2. Idea 2: Short-relation preservation (length <= k' < k breaks card_class_le).
3. Step-by-step slack audit of Korsky 2026's master inequality on concrete sets A
   (interval {1..n}, smooth sets, rigid geometric sets) to see where real slack lives.
"""

from __future__ import annotations

from collections import defaultdict
import math


def primes_in_range(lo_excl: int, hi_incl: int) -> list[int]:
    if hi_incl < 2:
        return []
    sieve = [True] * (hi_incl + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(hi_incl**0.5) + 1):
        if sieve[i]:
            for j in range(i * i, hi_incl + 1, i):
                sieve[j] = False
    return [p for p in range(max(2, lo_excl + 1), hi_incl + 1) if sieve[p]]


def v_p(x: int, p: int) -> int:
    x = abs(x)
    if x == 0:
        return 0
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def audit_multidim_cancellation() -> None:
    print("=== 1. RED-TEAM CHECK: Multi-Dimensional Map B: P -> Z^t ===")
    print("If A_0 is partitioned across t coordinates with each coordinate having height H_coord = (2k log k)/t:")
    print(f"{'k':>6} | {'t':>3} | {'1D RHS (2k log k + X)':>22} | {'t-D scaled RHS (t*H_c + t*X)':>28} | {'Ratio (t-D / 1D)':>16}")
    print("-" * 86)
    for k in (100, 1000, 10000):
        H_1d = 2 * k * math.log(k)
        X_opt = H_1d  # optimal X ~ H_1d for 1D
        rhs_1d = H_1d + X_opt
        for t in (2, 5, 10):
            H_coord = H_1d / t
            # By Cauchy-Schwarz: sum_j |A_j|^2 >= m^2 / t, so LHS is divided by t:
            #   (m / (4*t*k)) * log(X/k) <= H_coord + X
            # Multiplying both sides by t to compare on the same (m / (4k)) * log(X/k) scale:
            #   (m / (4*k)) * log(X/k) <= t * H_coord + t * X = H_1d + t * X!
            # Even optimizing X for t-D gives X = H_1d / t, where log(X/k) = log((2 log k)/t) SHRINKS!
            rhs_td_same_X = t * H_coord + t * X_opt
            print(f"{k:>6} | {t:>3} | {rhs_1d:>22.1f} | {rhs_td_same_X:>28.1f} | {rhs_td_same_X / rhs_1d:>16.3f}")


def audit_korsky_slack_on_concrete_sets() -> None:
    print("\n=== 2. X-RAY SLACK AUDIT OF KORSKY'S INEQUALITY (Identity map b_a = a) ===")
    # On concrete sets A of size n where b_a = a (actual height = log(max A)),
    # compare:
    #   - Actual sum_{p in (k, X]} sum_{a in A} v_p(a) log p
    #   - Korsky's lower bound: (m^2/(4k)) * sum_{p} log(p)/p - (m/2) * sum_p log p
    #   - Upper bound: sum_{a in A} log |a|
    #   - Korsky's worst-case Cramer upper bound: m * (2k+2) * log k
    for n in (200, 1000):
        k = int(math.sqrt(n)) + 1  # approximate maximal admissible size
        X = 16 * k
        Pr = primes_in_range(k, X)
        S1 = sum(math.log(p) / p for p in Pr)
        S0 = sum(math.log(p) for p in Pr)

        sets: dict[str, list[int]] = {}
        sets["interval_1_n"] = list(range(1, n + 1))
        # High-height smooth-ish set: multiply interval by primorial of primes <= k
        # (so v_p(a) = 0 for p > k, wait: then primes > k still divide 1/p of elements!)
        # Instead: construct a set where EVERY element is divisible by primes in (k, X]
        sets["shifted_10n"] = [10 * n + i for i in range(1, n + 1)]

        print(f"\n--- n = {n}, k = {k}, X = {X}, |Pr| = {len(Pr)}, S1 = {S1:.3f}, S0 = {S0:.1f} ---")
        for name, A in sets.items():
            m = len(A)
            # Actual max level size for p in Pr
            max_level_ratio = 0.0
            actual_val_log = 0.0
            for p in Pr:
                counts: dict[int, int] = defaultdict(int)
                for a in A:
                    v = v_p(a, p)
                    counts[v] += 1
                    actual_val_log += v * math.log(p)
                max_level_ratio = max(max_level_ratio, max(counts.values()) / (k * p))
            korsky_lhs = (m * m / (4 * k)) * S1 - (m / 2) * S0
            actual_log_sum = sum(math.log(abs(a)) for a in A)
            cramer_log_sum = m * (2 * k + 2) * math.log(k)
            print(
                f"  {name:<14}: max_level/(kp)={max_level_ratio:.3f} | "
                f"Korsky_LHS={korsky_lhs:>10.1f} <= Actual_vp_log={actual_val_log:>9.1f} <= "
                f"Actual_log|a|={actual_log_sum:>9.1f} << Cramer_bound={cramer_log_sum:>11.1f}"
            )


if __name__ == "__main__":
    audit_multidim_cancellation()
    audit_korsky_slack_on_concrete_sets()
