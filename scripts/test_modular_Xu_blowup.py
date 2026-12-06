#!/usr/bin/env python3
"""
Targeted Red-Team & Structural Diagnostic on:
1. Analyzing the other model's d=9 (|X_34|=16) and d=8 (H_2=13) examples:
   - Why did D = {34,49,74,99,104,109,114,149,179} achieve |X_34| = 16 = (16/9)*d?
     Notice ALL 9 elements of D are == 4 (mod 5)!
   - In the d=8 example D = {16,34,39,44,49,54,67,69}, inspect the 6 "remaining gap" points
     {107, 109, 135, 168, 170, 204} (tau >= 2, s_D >= 3, no balanced representation).
2. Probing whether the modular congruence trick (D subset {a mod q}) can push |X_u|/d >= 2.0
   while keeping D strictly globally maximum!
"""

from __future__ import annotations

from collections import Counter
from itertools import product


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


def has_admissible_k(P: list[int], k: int) -> bool:
    """Exact hereditary backtracking check for existence of an admissible k-subset of P."""
    n = len(P)

    def dfs(idx: int, chosen_len: int, layers: list[int], seen: int) -> bool:
        if chosen_len == k:
            return True
        if chosen_len + (n - idx) < k:
            return False
        for i in range(idx, n):
            if chosen_len + (n - i) < k:
                break
            a = P[i]
            new_layers = list(layers)
            new_layers.append(0)
            ok = True
            new_seen = 0
            for r in range(chosen_len + 1, 0, -1):
                new_layers[r] |= new_layers[r - 1] << a
            for r in range(1, chosen_len + 2):
                if new_seen & new_layers[r]:
                    ok = False
                    break
                new_seen |= new_layers[r]
            if ok:
                if dfs(i + 1, chosen_len + 1, new_layers, new_seen):
                    return True
        return False

    return dfs(0, 0, [1], 0)


def analyze_d9_and_d8_examples() -> None:
    print("=== 1. Structural Anatomy of the d=9 (|X_34|=16) Example ===")
    D9 = [34, 49, 74, 99, 104, 109, 114, 149, 179]
    X9 = [12, 28, 37, 42, 97, 131, 137, 151, 166, 246, 250, 281, 340, 499, 537, 633]
    print(f"D9 mod 5 = {[x % 5 for x in D9]} (ALL == 4 mod 5!)")
    print(f"X9 mod 5 = {Counter(x % 5 for x in X9)}")
    # Check max admissible subset inside X9 alone!
    for k in range(1, len(X9) + 1):
        if not has_admissible_k(X9, k):
            print(f"Max admissible subset inside X9 alone = {k - 1} (vs d = 9)")
            break

    print("\n=== 2. Anatomy of the 6 Remaining-Gap Points in d=8 Example ===")
    D8 = [16, 34, 39, 44, 49, 54, 67, 69]
    gap_pts = [107, 109, 135, 168, 170, 204]
    print(f"D8 mod 5 = {[x % 5 for x in D8]} (5-term AP [34,39,44,49,54] all == 4 mod 5!)")
    # For each gap point, find all minimal-support bad representations in D8 and their coeff sums!
    d = len(D8)
    reps_by_x: dict[int, list[tuple[int, int, tuple[int, ...]]]] = {x: [] for x in gap_pts}
    for eps in product((-1, 0, 1), repeat=d):
        csum = sum(eps)
        if csum == 1:
            continue
        val = sum(e * a for e, a in zip(eps, D8))
        if val in reps_by_x:
            mask = sum((1 << i) for i, e in enumerate(eps) if e != 0)
            reps_by_x[val].append((mask, csum, eps))

    for x in gap_pts:
        reps = reps_by_x[x]
        masks = sorted({m for m, _, _ in reps}, key=lambda m: bin(m).count("1"))
        min_masks = []
        for m in masks:
            if not any((mm & m) == mm for mm in min_masks):
                min_masks.append(m)
        min_set = set(min_masks)
        m_reps = [(cs, eps) for m, cs, eps in reps if m in min_set]
        cs_dist = Counter(cs for cs, _ in m_reps)
        # Check if ALL minimal reps have coeff sum in {2, 3, 4} (pure positive/nearly positive sums!)
        print(f"  x={x:3d} (mod 5 = {x%5}): #min_reps={len(m_reps):2d}, coeff_sums={dict(cs_dist)}")


def probe_small_d_high_Xu() -> None:
    """
    Test if taking D in a single residue class a mod q (e.g. q = 5 or 7, D = AP of step q)
    plus greedy-adding X_u while strictly blocking any (d+1)-admissible subset can beat 16/9!
    """
    print("\n=== 3. Modular AP Seed Probe for |X_u| / d at d = 6 and d = 7 ===")
    # Try d = 6: D = 6 elements all == 1 mod 5 (or 4 mod 5)
    # Specifically, take a tight-ish AP mod 5: {14, 19, 24, 29, 34, 39} (Wait: check admissible!)
    for label, D, u in [
        ("d=6 AP mod 5", [19, 24, 29, 34, 39, 44], 19),
        ("d=6 AP mod 7", [22, 29, 36, 43, 50, 57], 22),
        ("d=7 mod 5", [34, 49, 74, 99, 104, 109, 114], 34),
    ]:
        if not admissible_bits(D):
            print(f"  {label}: D not admissible")
            continue
        d = len(D)
        base = [a for a in D if a != u]
        # Candidate pool: all x in 1..250 compatible with base (and not in D)
        D_set = set(D)
        cands = [x for x in range(1, 250) if x not in D_set and admissible_bits(sorted(base + [x]))]
        # Greedily add x to X while strictly enforcing no admissible (d+1)-subset in D U X!
        # Prioritize x that collide with many other cands? Simple greedy in increasing order + reverse:
        best_X: list[int] = []
        for order in (cands, list(reversed(cands))):
            X: list[int] = []
            for x in order:
                trial_P = sorted(D + X + [x])
                if not has_admissible_k(trial_P, d + 1):
                    X.append(x)
            if len(X) > len(best_X):
                best_X = X
        print(f"  {label:<14}: d={d}, |cands|={len(cands):3d}, packed |X_u|={len(best_X):2d} (ratio={len(best_X)/d:.3f})")


if __name__ == "__main__":
    analyze_d9_and_d8_examples()
    probe_small_d_high_Xu()
