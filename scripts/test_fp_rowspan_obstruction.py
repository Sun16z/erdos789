#!/usr/bin/env python3
"""
Direction 2 Probe: Height-Free F_p Rowspace Obstruction (Erdős #789).
For a prime p > k, let B_p = {a in P : eta_a in rowspan_{F_p}(W)}.
By the height-free F_p averaging theorem:
  |P \\ B_p| <= p * (k - 1) < 2 * k^2  for EVERY prime p in (k, 2k].
Thus h(n) = o(sqrt(n)) REQUIRES that for EVERY prime p in (k, 2k], almost all eta_a
collapse into rowspan_{F_p}(W) — even though over Q, eta_a is NEVER in rowspan_Q(W)!

This probe computes the exact F_p rowspace collapse fraction |B_p| / |P| across primes p
on small rigid/maximal-D systems to inspect how Smith Normal Form invariant factors behave.
"""

from __future__ import annotations

import math


def mod_rank(rows: list[list[int]], p: int) -> int:
    """Exact Gaussian elimination rank over F_p."""
    if not rows:
        return 0
    m = len(rows)
    n = len(rows[0])
    A = [[x % p for x in row] for row in rows]
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if A[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][col], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(r + 1, m):
            factor = A[i][col]
            if factor != 0:
                A[i] = [(A[i][j] - factor * A[r][j]) % p for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def in_rowspace_fp(basis_rref: list[list[int]], pivots: list[int], vec: list[int], p: int) -> bool:
    v = [x % p for x in vec]
    for row, col in zip(basis_rref, pivots):
        factor = v[col]
        if factor != 0:
            v = [(v[j] - factor * row[j]) % p for j in range(len(v))]
    return all(x == 0 for x in v)


def rref_fp(rows: list[list[int]], p: int) -> tuple[list[list[int]], list[int]]:
    if not rows:
        return [], []
    m = len(rows)
    n = len(rows[0])
    A = [[x % p for x in row] for row in rows]
    pivots: list[int] = []
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if A[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][col], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][col] != 0:
                factor = A[i][col]
                A[i] = [(A[i][j] - factor * A[r][j]) % p for j in range(n)]
        pivots.append(col)
        r += 1
        if r == m:
            break
    return A[:r], pivots


def primes_in_range(lo: int, hi: int) -> list[int]:
    res = []
    for x in range(max(2, lo), hi + 1):
        if all(x % d != 0 for d in range(2, int(x**0.5) + 1)):
            res.append(x)
    return res


def test_fp_collapse_on_rigid_system() -> None:
    """
    Build a rigid (rank d-1) matrix W whose unique primitive integer kernel vector is
    d_true = [1, c_1, c_1*c_2, ...] with LARGE prime factors in c_i, so we can watch
    EXACTLY which primes p cause eta_a to collapse into rowspan_{F_p}(W)!
    """
    print("=== Direction 2 Probe: F_p Rowspace Collapse Fraction |B_p| / |P| ===")
    # Take d = 5, d_true = [1, 11, 11*13, 11*13*17, 11*13*17*19]
    # Note: 11, 13, 17, 19 are ALL primes > k = 6!
    ps_poison = [11, 13, 17, 19]
    d_true = [1]
    for q in ps_poison:
        d_true.append(d_true[-1] * q)
    # Minimal relation matrix W (rank 4 on 5 coords):
    #   q_i * d_{i-1} - d_i = 0
    W = [
        [11, -1, 0, 0, 0],
        [0, 13, -1, 0, 0],
        [0, 0, 17, -1, 0],
        [0, 0, 0, 19, -1],
    ]
    # Generate all nonzero {-1, 0, 1}-combinations eta_a
    etas = []
    for e0 in (-1, 0, 1):
        for e1 in (-1, 0, 1):
            for e2 in (-1, 0, 1):
                for e3 in (-1, 0, 1):
                    for e4 in (-1, 0, 1):
                        val = e0 * d_true[0] + e1 * d_true[1] + e2 * d_true[2] + e3 * d_true[3] + e4 * d_true[4]
                        if val > 0:
                            etas.append([e0, e1, e2, e3, e4])

    print(f"d = 5, d_true = {d_true}, |P| = {len(etas)}, poisoned primes = {ps_poison}")
    print(f"{'prime p':>7} | {'rank_Fp(W)':>10} | {'|B_p| (collapsed)':>17} | {'|B_p|/|P|':>9} | {'|P-B_p|':>8}")
    print("-" * 64)
    for p in primes_in_range(7, 29):
        basis, pivots = rref_fp(W, p)
        bad = sum(1 for eta in etas if in_rowspace_fp(basis, pivots, eta, p))
        print(f"{p:>7} | {len(basis):>10} | {bad:>17} | {bad / len(etas):>9.3f} | {len(etas) - bad:>8}")


if __name__ == "__main__":
    test_fp_collapse_on_rigid_system()
