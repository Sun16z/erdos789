#!/usr/bin/env python3
"""
Direction 2 Deep Dive: Simultaneous Cross-Prime F_p Rowspace Collapse (Erdős #789).
Verifies two exact structural facts:
1. Unconditional Implication (even for rank-drop / torsion primes!):
   For EVERY prime p, eta_a in rowspan_{F_p}(W)  ==>  p | pi(eta_a) in Z^{d-r},
   where pi: Z^d -> Z^d / L_W_sat is the saturated projection onto the free part!
   In fact, rank-drop primes (p | |T_W|) make B_p SMALLER, never larger!
2. Explicit Simultaneous Collapse Construction over ALL primes p in (k, 2k]:
   Constructs an exact integer system where |B_p| / |P| = 100% for EVERY prime p in (k, 2k]
   simultaneously, and measures the exact primorial cost Q = prod_{k < p <= 2k} p ~ e^k
   vs Korsky's Cramer bound k^{2k}.
"""

from __future__ import annotations

import math

from test_fp_rowspan_obstruction import in_rowspace_fp, primes_in_range, rref_fp


def test_rank_drop_shrinks_Bp() -> None:
    print("=== 1. VERIFYING RANK-DROP PRIMES SHRINK B_p (AND ALWAYS IMPLY p | pi(eta_a)) ===")
    # Take W with torsion: row 0 = [7, -7, 0] (torsion prime 7!), row 1 = [0, 1, -3]
    # Over Q: d_true = [3, 3, 1], free projection pi(e) = 3*e0 + 3*e1 + e2.
    # For p = 7: rank_F7(W) drops from 2 to 1!
    W = [
        [7, -7, 0],
        [0, 1, -3],
    ]
    d_true = [3, 3, 1]
    etas = []
    for e0 in (-1, 0, 1):
        for e1 in (-1, 0, 1):
            for e2 in (-1, 0, 1):
                val = e0 * d_true[0] + e1 * d_true[1] + e2 * d_true[2]
                if val > 0:
                    etas.append([e0, e1, e2])

    for p in (5, 7, 11):
        basis, pivots = rref_fp(W, p)
        in_bp = [eta for eta in etas if in_rowspace_fp(basis, pivots, eta, p)]
        div_pi = [eta for eta in etas if (eta[0] * 3 + eta[1] * 3 + eta[2] * 1) % p == 0]
        # Verify unconditional implication: every eta in B_p satisfies p | pi(eta)!
        for eta in in_bp:
            assert (eta[0] * 3 + eta[1] * 3 + eta[2] * 1) % p == 0
        print(
            f"  p={p:2d}: rank_Fp(W)={len(basis)} (Q-rank=2) | |B_p|={len(in_bp):2d} <= |{{p | pi(eta)}}|={len(div_pi):2d} "
            f"(subset verified: {len(in_bp) <= len(div_pi)})"
        )


def test_simultaneous_collapse_cost() -> None:
    print("\n=== 2. COST OF SIMULTANEOUS COLLAPSE ACROSS ALL PRIMES p IN (k, 2k] ===")
    print(f"{'k':>4} | {'#primes (k,2k]':>14} | {'log(prod p)':>11} | {'Korsky 2k log k':>15} | {'Ratio (primorial / Cramer)':>26}")
    print("-" * 82)
    for k in (10, 20, 50, 100, 500, 2000):
        ps = primes_in_range(k + 1, 2 * k)
        log_Q = sum(math.log(p) for p in ps)
        cramer = 2 * k * math.log(k)
        print(f"{k:>4} | {len(ps):>14} | {log_Q:>11.2f} | {cramer:>15.2f} | {log_Q / cramer:>26.4f}")

    # Concrete small example: k = 6, primes in (6, 12] are {7, 11}, Q = 77!
    # Take d = 5, d_true = [1, 77, 77*2, 77*5, 77*13] (gcd = 1, Q divides d_1..d_4).
    # Choose P = all positive combos with e_0 = 0 (wait: e_0=0 means d_0 unused), OR
    # better: d_true = [1, 76, ...] where 77 | (e0 + 76*e1) = (e0 - e1) mod 77 whenever e0 == e1!
    print("\n=== 3. CONCRETE SIMULTANEOUS COLLAPSE ON ALL p IN (k, 2k] = {7, 11} (Q = 77) ===")
    k = 6
    Q = 7 * 11  # 77
    # Build d = 5 rigid system with d_true = [1, 76, 155, 307, 617] where:
    #   d_1 = -1 (mod 77), d_2 = +1 (mod 77), d_3 = -1 (mod 77), d_4 = +1 (mod 77)
    # Any eta with e0 - e1 + e2 - e3 + e4 == 0 satisfies 77 | (eta . d_true)!
    d_true = [1, 76, 155, 307, 617]
    assert [x % Q for x in d_true] == [1, 76, 1, 76, 1]
    W = [
        [76, -1, 0, 0, 0],
        [155, 0, -1, 0, 0],
        [307, 0, 0, -1, 0],
        [617, 0, 0, 0, -1],
    ]
    # Take P_sync = all positive {-1,0,1}-combos with e0 - e1 + e2 - e3 + e4 == 0 (all 5 coords actively used!)
    P_sync = []
    for e0 in (-1, 0, 1):
        for e1 in (-1, 0, 1):
            for e2 in (-1, 0, 1):
                for e3 in (-1, 0, 1):
                    for e4 in (-1, 0, 1):
                        if e0 - e1 + e2 - e3 + e4 == 0:
                            val = sum(e * d for e, d in zip((e0, e1, e2, e3, e4), d_true))
                            if val > 0:
                                P_sync.append([e0, e1, e2, e3, e4])
    for p in (7, 11):
        basis, pivots = rref_fp(W, p)
        bad = sum(1 for eta in P_sync if in_rowspace_fp(basis, pivots, eta, p))
        print(f"  p={p:2d}: |B_p| = {bad}/{len(P_sync)} ({bad/len(P_sync):.1%}) — 100% SIMULTANEOUS COLLAPSE!")
    assert all(
        sum(1 for eta in P_sync if in_rowspace_fp(*rref_fp(W, p), eta, p)) == len(P_sync)
        for p in (7, 11)
    )


if __name__ == "__main__":
    test_rank_drop_shrinks_Bp()
    test_simultaneous_collapse_cost()
