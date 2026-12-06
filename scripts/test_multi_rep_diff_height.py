#!/usr/bin/env python3
"""
Red-Team Fast Screen: Multiple-Representation Differences (eta_a^(1) - eta_a^(2) in {-2..2}^k)
and Sparsity vs. Compression Log-Height (Erdős #789).

Tests three core questions with exact integer arithmetic (Bareiss / Fractions):
1. Rank Collapse on High-Height Admissible D:
   On balanced-ternary-like admissible D = {1, 3, 9, ..., 3^{k-1}} (and perturbed variants),
   how many distinct {-1,0,1}^D representations can ANY external point have?
   (If unique, eta_a^(1) - eta_a^(2) produces ZERO relations!)
2. Sparsity-Height Scaling of {-2,-1,0,1,2} Relation Matrices:
   For a full-rank (k-1) x k matrix W with entries in {-2,-1,0,1,2} and row sparsity s:
   - Constant s = 4: does exact primitive kernel log||v||_inf / k stay O(1)?
   - Growing s = floor(k/2) (dense): does log||v||_inf / k grow as c * log(k)?
   - Intermediate s = ceil(log2(k)): does log||v||_inf / k grow as c * log(log(k))?
3. Real Admissible-Set Difference-Graph Audit (Exact Brute-Force for Small k):
   For maximal admissible D of size k (interval top-block, parity D, high-height greedy D),
   enumerate ALL bad representations in {-1,0,1}^D of external points in P \ D, form the
   difference space spanned by eta_a^(1) - eta_a^(2), and measure:
   - rank of difference space (vs k - 1),
   - minimum row sparsity needed to span it,
   - exact primitive kernel log-height log||b||_inf / k vs Korsky's 2 * log(k).
"""

from __future__ import annotations

import math
import random
from fractions import Fraction


def exact_primitive_kernel_1d(rows: list[list[int]]) -> list[int] | None:
    """
    Compute the exact primitive integer kernel vector v != 0 of an (r x k) integer matrix
    when rank == k - 1, using exact Fraction Gaussian elimination.
    Returns None if rank < k - 1 or rank == k.
    """
    if not rows:
        return None
    r = len(rows)
    k = len(rows[0])
    M = [[Fraction(x) for x in row] for row in rows]
    pivots: list[int] = []
    row_idx = 0
    for col in range(k):
        if row_idx >= r:
            break
        piv = None
        for i in range(row_idx, r):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[row_idx], M[piv] = M[piv], M[row_idx]
        pv = M[row_idx][col]
        M[row_idx] = [x / pv for x in M[row_idx]]
        for i in range(r):
            if i != row_idx and M[i][col] != 0:
                factor = M[i][col]
                M[i] = [M[i][j] - factor * M[row_idx][j] for j in range(k)]
        pivots.append(col)
        row_idx += 1

    if len(pivots) != k - 1:
        return None

    free_col = [c for c in range(k) if c not in pivots][0]
    vec = [Fraction(0)] * k
    vec[free_col] = Fraction(1)
    for i, pcol in enumerate(pivots):
        vec[pcol] = -M[i][free_col]

    # Clear denominators
    lcm_den = 1
    for x in vec:
        lcm_den = lcm_den * x.denominator // math.gcd(lcm_den, x.denominator)
    ints = [int(x * lcm_den) for x in vec]
    g = 0
    for x in ints:
        g = math.gcd(g, abs(x))
    if g > 1:
        ints = [x // g for x in ints]
    return ints


def matrix_rank_exact(rows: list[list[int]]) -> int:
    if not rows:
        return 0
    r = len(rows)
    k = len(rows[0])
    M = [[Fraction(x) for x in row] for row in rows]
    rank = 0
    for col in range(k):
        if rank >= r:
            break
        piv = None
        for i in range(rank, r):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for i in range(rank + 1, r):
            if M[i][col] != 0:
                factor = M[i][col]
                M[i] = [M[i][j] - factor * M[rank][j] for j in range(k)]
        rank += 1
    return rank


def random_sparse_diff_matrix(k: int, sparsity: int, rng: random.Random) -> list[list[int]]:
    """Generate a (k-1) x k matrix with row entries in {-2,-1,0,1,2} and exact row sparsity s."""
    s = min(k, max(2, sparsity))
    vals = [-2, -1, 1, 2]
    rows: list[list[int]] = []
    for _ in range(k - 1):
        row = [0] * k
        idxs = rng.sample(range(k), s)
        for idx in idxs:
            row[idx] = rng.choice(vals)
        rows.append(row)
    return rows


def test_sparsity_height_scaling() -> None:
    print("=== 1. SPARSITY vs. EXACT KERNEL LOG-HEIGHT FOR {-2,-1,0,1,2} MATRICES ===")
    print(f"{'k':>4} | {'regime':>14} | {'s':>3} | {'log||v||_inf / k':>16} | {'log||v||_inf / (k log k)':>24} | {'Hadamard (log(2*sqrt(s)))':>25}")
    print("-" * 98)
    rng = random.Random(789)
    for k in (12, 18, 24, 32, 42):
        regimes = [
            ("const s=4", 4),
            ("log2(k)", max(3, int(round(math.log2(k))))),
            ("dense k/2", k // 2),
        ]
        for label, s in regimes:
            heights = []
            for _ in range(5):
                # Retry until full rank k-1
                for _attempt in range(20):
                    W = random_sparse_diff_matrix(k, s, rng)
                    v = exact_primitive_kernel_1d(W)
                    if v is not None:
                        linf = max(abs(x) for x in v)
                        heights.append(math.log(linf))
                        break
            avg_h = sum(heights) / len(heights)
            had = math.log(2.0 * math.sqrt(s))
            print(
                f"{k:>4} | {label:>14} | {s:>3} | {avg_h / k:>16.4f} | {avg_h / (k * math.log(k)):>24.4f} | {had:>25.4f}"
            )


def enumerate_signed_reps(D: list[int]) -> dict[int, list[tuple[int, ...]]]:
    """
    Enumerate all nonzero {-1,0,1}^k representations of sums for small k <= 10.
    Returns dict: target_sum -> list of coeff tuples with sum(coeffs) != 1.
    """
    k = len(D)
    reps: dict[int, list[tuple[int, ...]]] = {}
    # 3^k iteration
    total = 3**k
    for mask in range(total):
        tmp = mask
        coeffs = [0] * k
        s_val = 0
        c_sum = 0
        nz = 0
        for i in range(k):
            rem = tmp % 3
            tmp //= 3
            c = rem - 1  # -1, 0, 1
            coeffs[i] = c
            if c != 0:
                nz += 1
                s_val += c * D[i]
                c_sum += c
        if nz == 0:
            continue
        if s_val > 0 and c_sum != 1:
            reps.setdefault(s_val, []).append(tuple(coeffs))
    return reps


def test_real_admissible_diff_rank() -> None:
    print("\n=== 2. REAL ADMISSIBLE SETS D: MULTI-REP DIFFERENCE SPACE (eta^(1) - eta^(2)) AUDIT ===")
    cases = [
        ("Balanced ternary {3^i} (k=8)", [3**i for i in range(8)]),
        ("Perturbed ternary {3^i+i} (k=8)", [3**i + i for i in range(8)]),
        ("Interval top-block q=4 (k=8)", list(range(13, 21))),
        ("Powers of 2 {2^i} (k=8)", [2**i for i in range(8)]),
        ("Fibonacci-admissible (k=8)", [1, 2, 4, 8, 16, 33, 67, 135]),
        ("High-height Sidon-like (k=8)", [1, 4, 11, 29, 76, 199, 521, 1364]),
    ]
    print(f"{'Set D':>34} | {'k':>2} | {'rank(diff)':>10} | {'min_s(full)':>11} | {'log||D||/k':>10} | {'log||b||/k':>10}")
    print("-" * 92)
    for name, D in cases:
        k = len(D)
        reps = enumerate_signed_reps(D)
        # Collect difference vectors eta^(1) - eta^(2) sorted by sparsity
        diff_vecs: set[tuple[int, ...]] = set()
        for x, rlist in reps.items():
            if len(rlist) < 2 or x in D:
                continue
            base = rlist[0]
            for other in rlist[1:]:
                dv = tuple(other[i] - base[i] for i in range(k))
                if any(dv):
                    # Canonical sign
                    for val in dv:
                        if val != 0:
                            if val < 0:
                                dv = tuple(-z for z in dv)
                            break
                    diff_vecs.add(dv)
        sorted_diffs = sorted(diff_vecs, key=lambda v: sum(1 for z in v if z != 0))
        # Greedily extract independent basis from sparsest to densest
        basis: list[list[int]] = []
        max_s_used = 0
        for dv in sorted_diffs:
            cand = basis + [list(dv)]
            if matrix_rank_exact(cand) > len(basis):
                basis.append(list(dv))
                max_s_used = max(max_s_used, sum(1 for z in dv if z != 0))
                if len(basis) == k - 1:
                    break
        rk = len(basis)
        logD = math.log(max(D)) / k
        if rk == k - 1:
            b = exact_primitive_kernel_1d(basis)
            logb = math.log(max(abs(x) for x in b)) / k if b else float("nan")
            min_s_str = str(max_s_used)
            logb_str = f"{logb:.4f}"
        else:
            min_s_str = "INCOMPLETE"
            logb_str = "N/A"
        print(f"{name:>34} | {k:>2} | {rk:>7}/{k-1:<2} | {min_s_str:>11} | {logD:>10.4f} | {logb_str:>10}")


if __name__ == "__main__":
    test_sparsity_height_scaling()
    test_real_admissible_diff_rank()
