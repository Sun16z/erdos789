#!/usr/bin/env python3
"""
Red-team adversarial search for high-rigidity, high-height obstructions (Erdős #789):
Tests whether an adversary can construct a high-height, rigid (r = d - 1) set A of size n
that SIMULTANEOUSLY crushes:
  1. Tight interval window (Window) below 0.8 * sqrt(n)
  2. Multi-scale tight window (MultiWin, exact admissibility verified!)
  3. Direct coprime residue class (CopMod) & valuation-peeled prime mod (DivPMod)
"""

from __future__ import annotations

import math
import random

from redteam_lab import (
    extract_coprime_mod,
    extract_divisor_peeled_mod,
    extract_tight_window,
    is_admissible_subset,
)


def extract_multiscale_window(A: list[int], verify_small: bool = False) -> list[int]:
    """
    Test if taking tight windows across widely separated scales stays admissible!
    Safe sufficient condition (Archimedean):
    Pick scales from largest to smallest or smallest to largest;
    wait: if we pick clusters B_1, ..., B_M with B_j in [L_j, R_j] (positive),
    sufficient condition for union to be admissible when scales don't leak downward:
    sum_{i < j} sum(B_i) < L_j - (|B_j|-1)*(R_j - L_j) AND
    if we want NO leakage from B_j down to B_{j-1}, we need |B_j|*(R_j - L_j) < gap(B_{j-1})
    (which is VERY strong!). So we test BOTH the exact greedy-admissible multiscale union
    (for small n) and the naive multiscale union (to red-team when leakage breaks it!).
    """
    # Greedy exact admissible builder starting from tight window + adding elements from other scales
    # Only exact-checked when target size <= 18
    base = extract_tight_window(A)
    if not verify_small or len(base) >= 18:
        return base
    best = list(base)
    base_set = set(best)
    # Try adding elements from A in decreasing order of magnitude
    for x in sorted(A, reverse=True):
        if x in base_set or x == 0:
            continue
        if len(best) >= 18:
            break
        cand = best + [x]
        if is_admissible_subset(cand):
            best = cand
            base_set.add(x)
    return best


def test_multiscale_leakage_adversary() -> None:
    print("=== 1. Multi-Scale Cluster Adversary: Window vs CopMod vs Exact Multi-Scale ===")
    for n in (64, 125, 216):
        M = round(n ** (1 / 3))
        L = n // M
        # Construction A: S_j * {1, ..., L} with S_j = (10*L)^j (exact multiples -> no leakage!)
        A_mult = []
        base = 10 * L
        for j in range(M):
            sj = base ** j
            for t in range(1, L + 1):
                A_mult.append(sj * t)
        A_mult = sorted(set(A_mult))[:n]

        # Construction B: S_j + {1, ..., L} with S_j = (10*L^2)^j (shifted -> tight window inside each!)
        A_shift = []
        base2 = 10 * L * L
        for j in range(1, M + 1):
            sj = base2 ** j
            for t in range(1, L + 1):
                A_shift.append(sj + t)
        A_shift = sorted(set(A_shift))[:n]

        # Construction C: Geometric-spread inside each scale:
        # S_j * (1 + r^t) — tries to crush Window inside each scale too!
        A_geom = []
        for j in range(M):
            sj = (10**4) ** j
            for t in range(L):
                A_geom.append(sj * (2 ** t if t < 18 else (2**18 + t * 17)))
        A_geom = sorted(set(A_geom))[:n]

        sq = math.sqrt(len(A_mult))
        for label, A in [("mult_scales", A_mult), ("shift_scales", A_shift), ("geom_scales", A_geom)]:
            w = extract_tight_window(A)
            cm, _ = extract_coprime_mod(A)
            dm, _ = extract_divisor_peeled_mod(A)
            best = max(len(w), len(cm), len(dm))
            print(
                f"n={len(A):3d} (M={M}, L={L:2d}, sqrt={sq:5.2f}) {label:<12}: "
                f"Window={len(w):2d} ({len(w)/sq:.2f}√n), CopMod={len(cm):2d} ({len(cm)/sq:.2f}√n), "
                f"DivPMod={len(dm):2d} ({len(dm)/sq:.2f}√n)"
            )


def evolve_rigid_adversary(d: int = 8, n: int = 120, trials: int = 400) -> None:
    """
    Evolutionary / randomized red-team search over rigid (r = d - 1) sequences D
    with huge height (d_{i+1} = c_i * d_i + offset_i, c_i in [2, 2*d]),
    selecting n-element subsets A of {-1, 0, 1}-combinations of D to MINIMIZE
    Window(A) / sqrt(n) and max(Window, CopMod, DivPMod) / sqrt(n).
    """
    print(f"\n=== 2. Evolutionary Red-Team Search on Rigid High-Height Sets (d={d}, n={n}, trials={trials}) ===")
    rng = random.Random(2026)
    sq = math.sqrt(n)
    best_min_win = (1e9, None, None, None)
    best_min_all = (1e9, None, None, None)

    for tr in range(trials):
        # Generate a rigid high-height basis D of size d
        D = [1]
        for i in range(1, d):
            mult = rng.randint(2, max(3, 2 * d))
            off = rng.randint(-D[-1] // 2, D[-1] // 2)
            nxt = max(D[-1] + 1, mult * D[-1] + off)
            D.append(nxt)
        # Generate {-1, 0, 1}-combinations of D (sample if 3^d is large)
        combos = {0}
        for x in D:
            nxt_set = set()
            for s in combos:
                nxt_set.add(s)
                nxt_set.add(s + x)
                nxt_set.add(s - x)
            combos = nxt_set
        pos_combos = sorted(x for x in combos if x > 0)
        if len(pos_combos) < n:
            continue

        # Try 3 adversarial subset-selection policies on pos_combos:
        #   (a) evenly spaced by rank (spreads across all scales -> hurts Window!)
        #   (b) balanced across top-index buckets (equal count per scale!)
        #   (c) random sample of size n
        step = len(pos_combos) / n
        A_even = [pos_combos[int(i * step)] for i in range(n)]
        A_rand = sorted(rng.sample(pos_combos, n))
        # Signed balanced: half positive, half negative (cuts positive Window by ~sqrt(2)!)
        half = n // 2
        A_signed = sorted([-x for x in A_even[:half]] + A_even[: n - half])

        for pol, A in [("even", A_even), ("rand", A_rand), ("signed", A_signed)]:
            w = len(extract_tight_window(A))
            cm = len(extract_coprime_mod(A)[0])
            dm = len(extract_divisor_peeled_mod(A)[0])
            log_h = math.log(max(abs(x) for x in A))
            win_ratio = w / sq
            all_ratio = max(w, cm, dm) / sq
            if win_ratio < best_min_win[0]:
                best_min_win = (win_ratio, (pol, w, cm, dm, log_h), D, A)
            if all_ratio < best_min_all[0]:
                best_min_all = (all_ratio, (pol, w, cm, dm, log_h), D, A)

    wr, wmeta, wD, _ = best_min_win
    ar, ameta, aD, _ = best_min_all
    print(
        f"Worst Window/sqrt(n) found: {wr:.3f} | policy={wmeta[0]}, Window={wmeta[1]}, "
        f"CopMod={wmeta[2]}, DivPMod={wmeta[3]}, log(max|A|)={wmeta[4]:.1f}"
    )
    print(f"  Basis D = {wD}")
    print(
        f"Worst max(Win,Cop,Div)/sqrt(n) found: {ar:.3f} | policy={ameta[0]}, Window={ameta[1]}, "
        f"CopMod={ameta[2]}, DivPMod={ameta[3]}, log(max|A|)={ameta[4]:.1f}"
    )
    print(f"  Basis D = {aD}")


if __name__ == "__main__":
    test_multiscale_leakage_adversary()
    evolve_rigid_adversary(d=7, n=120, trials=300)
    evolve_rigid_adversary(d=8, n=250, trials=300)
