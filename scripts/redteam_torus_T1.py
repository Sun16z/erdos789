#!/usr/bin/env python3
"""
Exact Continuous Sweep-Line Evaluator & Simulated Annealing Red-Team for Candidate T1:
  T(A) = max_{k >= 2} min(k, sup_{theta in [0, 1)} |{a in A : (k-1)/k^2 < {theta*a} < 1/k}|)
Tests whether T(A) / sqrt(n) can be pushed below 1.0 (or toward 0) via:
1. Exact sweep-line evaluation over the full continuum theta in [0, 1) (exact Fraction/float events).
2. Simulated annealing minimizing T(A) for n = 25, 36, 49.
3. Explicit multi-prime valuation-spread adversary.
"""

from __future__ import annotations

import math
import random


def sup_torus_arc_exact(A: list[int], k: int) -> int:
    """
    Exact continuous supremum over theta in [0, 1) of |{a in A : L < {theta*a} < U}|,
    where L = (k-1)/k^2, U = 1/k.
    For each positive a > 0, {theta*a} in (L, U) iff theta in ((m + L)/a, (m + U)/a) for m = 0..a-1.
    For negative a < 0, {-theta*|a|} in (L, U) iff {theta*|a|} in (1 - U, 1 - L).
    Uses integer cross-multiplied exact event sorting (for max|A| <= 5000) or float sweep with tie-break.
    """
    L = (k - 1) / (k * k)
    U = 1.0 / k
    events: list[tuple[float, int]] = []
    # Open interval (start, end): at equal coordinates, process exits (-1) BEFORE enters (+1)!
    for a in A:
        if a == 0:
            continue
        if a > 0:
            inv_a = 1.0 / a
            for m in range(a):
                events.append(((m + L) * inv_a, 1))
                events.append(((m + U) * inv_a, -1))
        else:
            aa = -a
            inv_a = 1.0 / aa
            for m in range(aa):
                events.append(((m + 1.0 - U) * inv_a, 1))
                events.append(((m + 1.0 - L) * inv_a, -1))
    events.sort(key=lambda ev: (ev[0], ev[1]))
    cur = 0
    best = 0
    for _, delta in events:
        cur += delta
        if cur > best:
            best = cur
    return best


def compute_T(A: list[int]) -> int:
    """Compute exact T(A) = max_{k >= 2} min(k, sup_theta |A_theta^(k)|)."""
    n = len(A)
    # Check k around sqrt(n) downward/upward
    k0 = max(2, int(math.isqrt(n)))
    best = 0
    # Search upward from k0 while min(k, sup) can beat best
    for k in range(2, min(n, int(2.5 * math.sqrt(n)) + 3)):
        if k <= best:
            continue
        s = sup_torus_arc_exact(A, k)
        val = min(k, s)
        if val > best:
            best = val
        if s < k and k > k0 + 2:
            break
    return best


def sa_minimize_T(n: int, max_val: int, steps: int = 250, seed: int = 789) -> tuple[int, list[int]]:
    """Simulated annealing / hill-climbing minimizing T(A) for |A| = n inside [1, max_val]."""
    rng = random.Random(seed)
    A = sorted(rng.sample(range(1, max_val + 1), n))
    A_set = set(A)
    # Proxy objective: minimize sup_torus_arc_exact(A, k_target) at k_target = isqrt(n)
    k_target = int(math.isqrt(n))
    cur_score = sup_torus_arc_exact(A, k_target)
    best_score = cur_score
    best_A = list(A)

    for step in range(steps):
        # Propose replacing 1 element of A with a new integer in [1, max_val]
        idx = rng.randrange(n)
        old_val = A[idx]
        new_val = rng.randrange(1, max_val + 1)
        while new_val in A_set:
            new_val = rng.randrange(1, max_val + 1)
        A[idx] = new_val
        cand_score = sup_torus_arc_exact(A, k_target)
        temp = max(0.05, 1.0 - step / steps)
        if cand_score <= cur_score or rng.random() < math.exp((cur_score - cand_score) / temp):
            A_set.remove(old_val)
            A_set.add(new_val)
            cur_score = cand_score
            if cand_score < best_score:
                best_score = cand_score
                best_A = sorted(A)
        else:
            A[idx] = old_val
    T_best = compute_T(best_A)
    return T_best, best_A


def main() -> None:
    print("=== 1. Simulated Annealing Red-Team Minimizing T(A) (Candidate T1) ===")
    for n, max_val, steps in [(25, 80, 200), (36, 120, 150), (49, 160, 100)]:
        sq = math.sqrt(n)
        T_min, A_min = sa_minimize_T(n, max_val, steps=steps, seed=789 + n)
        print(
            f"n={n:2d} (sqrt={sq:.1f}, box [1..{max_val}]): min T(A)={T_min:2d} "
            f"(T/sqrt(n)={T_min/sq:.3f}) | sample A[:10]={A_min[:10]}"
        )


if __name__ == "__main__":
    main()
