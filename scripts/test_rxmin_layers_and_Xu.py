#!/usr/bin/env python3
"""
Red-team verification of:
1. Independent check of the 18-point counterexample to |X_u| <= floor(3d/2) (d=7, |X_49|=11).
2. Exact computation of minimal-support bad representations M_D(x) and r_x^{min}
   on P = {1, ..., N}, D = {N-d+1, ..., N} (N = 12, 16, 20) to test whether a SINGLE
   fixed-r_x^{min} layer L_s can already have size Omega(d^2) (refuting O(1)-admissible-cover of L_s).
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations, product
from fractions import Fraction


def admissible_bits(B: list[int]) -> bool:
    layers = [1] + [0] * len(B)
    for j, a in enumerate(B):
        for r in range(j + 1, 0, -1):
            layers[r] |= layers[r - 1] << a
    seen = 0
    for layer in layers[1:]:
        if seen & layer:
            return False
        seen |= layer
    return True


def verify_18pt_counterexample() -> None:
    print("=== 1. Independent Verification of 18-Point Counterexample (d=7, |X_49|=11) ===")
    D = {3, 10, 26, 32, 48, 49, 54}
    X = {4, 8, 11, 24, 40, 46, 56, 82, 92, 94, 107}
    P = sorted(D | X)
    assert admissible_bits(sorted(D))
    assert all(admissible_bits(sorted((D - {49}) | {x})) for x in X)
    assert not any(admissible_bits(list(B)) for B in combinations(P, 8))
    print(f"VERIFIED: |P|={len(P)}, max |D|={len(D)}, |X_49|={len(X)}, ratio |X_49|/d = {len(X)/len(D):.4f} > 1.5")


def rank_Q(vecs: list[tuple[int, ...]]) -> int:
    """Exact rank over Q using Fraction Gaussian elimination."""
    if not vecs:
        return 0
    m = len(vecs)
    n = len(vecs[0])
    A = [[Fraction(x) for x in v] for v in vecs]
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
        pv = A[r][col]
        A[r] = [x / pv for x in A[r]]
        for i in range(r + 1, m):
            f = A[i][col]
            if f != 0:
                A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def compute_rxmin_distribution(N: int, D: list[int]) -> None:
    """
    Exact computation of M_D(x) and r_x^{min} for EVERY x in {1..N} \\ D
    by enumerating all 3^d vectors eps in {-1, 0, 1}^d (fast for d <= 9: 3^8 = 6561!).
    """
    d = len(D)
    D_set = set(D)
    ext = [x for x in range(1, N + 1) if x not in D_set]
    ext_set = set(ext)

    # Collect all bad representations R_D(x) = {eps in {-1,0,1}^d : eps.D = x, sum(eps) != 1}
    R_D: dict[int, list[tuple[int, tuple[int, ...]]]] = {x: [] for x in ext}
    for eps in product((-1, 0, 1), repeat=d):
        if sum(eps) == 1:
            continue
        val = sum(e * a for e, a in zip(eps, D))
        if val in ext_set:
            supp_mask = 0
            for i, e in enumerate(eps):
                if e != 0:
                    supp_mask |= 1 << i
            R_D[val].append((supp_mask, eps))

    # Extract minimal-support representations M_D(x) and compute r_x^{min}
    layer_counts: Counter[int] = Counter()
    details = []
    for x in ext:
        reps = R_D[x]
        # Distinct support masks
        masks = sorted({m for m, _ in reps}, key=lambda m: bin(m).count('1'))
        min_masks = []
        for m in masks:
            if not any((mm & m) == mm for mm in min_masks):
                min_masks.append(m)
        min_mask_set = set(min_masks)
        M_reps = [eps for m, eps in reps if m in min_mask_set]
        if len(M_reps) <= 1:
            rmin = 0
        else:
            base = M_reps[0]
            diffs = [tuple(e[i] - base[i] for i in range(d)) for e in M_reps[1:]]
            rmin = rank_Q(diffs)
        layer_counts[rmin] += 1
        details.append((x, len(M_reps), rmin))

    max_layer_s, max_layer_sz = layer_counts.most_common(1)[0]
    print(f"\n[P={{1..{N}}}, D={D}, d={d}, |P-D|={len(ext)}]")
    print(f"  r_x^min layer distribution (s: count) = {sorted(layer_counts.items())}")
    print(f"  Largest single layer: L_{max_layer_s} has size {max_layer_sz} ({max_layer_sz/d:.2f}*d, {max_layer_sz/len(ext):.1%} of P-D)")


def main() -> None:
    verify_18pt_counterexample()
    print("\n=== 2. RED-TEAM TEST OF FIXED-r_x^{min} LAYER HYPOTHESIS ON P = {1..N} ===")
    for N, D in [
        (12, [7, 8, 9, 10, 11, 12]),
        (16, [10, 11, 12, 13, 14, 15, 16]),
        (20, [13, 14, 15, 16, 17, 18, 19, 20]),
        (25, [17, 18, 19, 20, 21, 22, 23, 24, 25]),
    ]:
        assert admissible_bits(D)
        compute_rxmin_distribution(N, D)


if __name__ == "__main__":
    main()
