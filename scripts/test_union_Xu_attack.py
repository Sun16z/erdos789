#!/usr/bin/env python3
"""
Attack on the Low-Hitting Union Bound |U(P, D)| = |Union_{u in D} X_u| <= C * d^2 (Erdős #789):
1. Multi-hub vs Single-hub Test:
   In our Even-C + Odd-X counterexample (|X_1| = Omega(d^2)), check |X_c| for all OTHER c in C,
   and measure exact |U(P, D)| / d^2 and sum_u |X_u| / |U(P, D)|.
2. Multi-Hub Modular Construction Test (mod 3, mod 5):
   Try to create 2 or 3 simultaneous large hubs u_1, u_2, ... in D to see if |U(P, D)| / d^2
   can beat the single-hub ratio (~0.182) or stay bounded by O(1).
3. Structural Audit of U(P, D):
   Measures the actual maximal admissible subset alpha(U) inside U and checks how tightly
   the sum of |X_u| concentrates on few hubs vs spreads across D.
"""

from __future__ import annotations

from test_modular_Xu_blowup import admissible_bits, has_admissible_k


def audit_single_hub_parity_union() -> None:
    print("=== 1. UNION & MULTI-HUB AUDIT ON EVEN-C + ODD-X (q = 2, 3, 4, 5) ===")
    for q, L in [(2, 5), (3, 9), (4, 15), (5, 23)]:
        m = 2 * q
        N = q * q + q
        C = [2 * (N - m + 1 + i) for i in range(m)]
        X = [2 * i + 1 for i in range(L)]
        D = sorted(C + [1])
        d = len(D)
        P = sorted(C + X)
        ext = [x for x in P if x not in set(D)]

        # Compute exact X_u for EVERY u in D!
        Xu_sizes = {}
        union_set = set()
        for u in D:
            base = [a for a in D if a != u]
            xu = [x for x in ext if admissible_bits(sorted(base + [x]))]
            Xu_sizes[u] = len(xu)
            union_set.update(xu)
        sum_Xu = sum(Xu_sizes.values())
        nonempty_hubs = sum(1 for v in Xu_sizes.values() if v > 0)
        print(
            f"q={q}, d={d:2d}: |U|={len(union_set):2d} (|U|/d^2={len(union_set)/(d*d):.4f}), "
            f"sum|X_u|={sum_Xu:2d}, nonempty_hubs={nonempty_hubs}/{d}, |X_1|={Xu_sizes[1]}, "
            f"other hubs={sorted((u, sz) for u, sz in Xu_sizes.items() if u != 1 and sz > 0)}"
        )


def test_two_hub_mod3_construction() -> None:
    """
    Attempt to create TWO simultaneous large hubs u_1, u_2 in D using mod 3:
    - C = m multiples of 3: {3*(N-m+1), ..., 3*N} (admissible AP of step 3)
    - Hub 1: u_1 = 1 (mod 3 = 1), X^{(1)} = {1, 4, 7, ..., 3*L1 - 2} (all == 1 mod 3)
    - Hub 2: u_2 = 2 (mod 3 = 2), X^{(2)} = {2, 5, 8, ..., 3*L2 - 1} (all == 2 mod 3)
    Wait: can D = C U {u_1, u_2} be admissible?
    Check: 1 + 2 = 3 (multiple of 3!), which collides with C (difference 3 = c_{i+1} - c_i)!
    So instead try u_1 = 1 (mod 5 = 1), u_2 = 2 (mod 5 = 2), C == 0 (mod 5):
      1+2 = 3 != 0 (mod 5), 2-1 = 1 != 0 (mod 5), so C U {1, 2} IS admissible (no 0 mod 5 sum/diff)!
    Let's test this exact 2-hub mod-5 construction!
    """
    print("\n=== 2. TWO-HUB MOD-5 CONSTRUCTION TEST (C == 0 mod 5, u1 == 1 mod 5, u2 == 2 mod 5) ===")
    for q in (2, 3, 4):
        m = 2 * q
        N = q * q + q
        C = [5 * (N - m + 1 + i) for i in range(m)]
        D = sorted(C + [1, 2])
        d = len(D)
        assert admissible_bits(D), f"D not admissible: {D}"
        # Grow L symmetrically: X1 = {1, 6, 11, ...}, X2 = {2, 7, 12, ...}
        # while maintaining alpha(C U X1 U X2) == d!
        best_L = 1
        for L in range(2, N + 2):
            X1 = [5 * i + 1 for i in range(L)]
            X2 = [5 * i + 2 for i in range(L)]
            P = sorted(set(C) | set(X1) | set(X2))
            if has_admissible_k(P, d + 1):
                break
            best_L = L
        X1 = [5 * i + 1 for i in range(best_L)]
        X2 = [5 * i + 2 for i in range(best_L)]
        P = sorted(set(C) | set(X1) | set(X2))
        ext = [x for x in P if x not in set(D)]
        # Compute exact X_1, X_2, and U
        x1_hub = [x for x in ext if admissible_bits(sorted([a for a in D if a != 1] + [x]))]
        x2_hub = [x for x in ext if admissible_bits(sorted([a for a in D if a != 2] + [x]))]
        union_all = set()
        for u in D:
            base = [a for a in D if a != u]
            for x in ext:
                if admissible_bits(sorted(base + [x])):
                    union_all.add(x)
        print(
            f"q={q}, d={d:2d} (m={m}+2): max L={best_L:2d} | |X_1|={len(x1_hub):2d}, |X_2|={len(x2_hub):2d} | "
            f"|U|={len(union_all):2d} (|U|/d^2={len(union_all)/(d*d):.4f}) | |ext|={len(ext):2d}"
        )


def test_bipartite_overlap_and_tau1_vs_korsky() -> None:
    """
    Check on the 2-hub mod-5 construction: what happens to the ratio |U| / d^2 vs single-hub?
    Also test 1-hub mod-3 (C == 0 mod 3, X == 1 mod 3) vs 1-hub mod-2!
    """
    print("\n=== 3. SINGLE-HUB MOD-3 (C == 0 mod 3, X == 1 mod 3) VS MOD-2 ===")
    for q in (2, 3, 4):
        m = 2 * q
        N = q * q + q
        C = [3 * (N - m + 1 + i) for i in range(m)]
        D = sorted(C + [1])
        d = len(D)
        assert admissible_bits(D)
        best_L = 1
        for L in range(2, 2 * N):
            X = [3 * i + 1 for i in range(L)]
            P = sorted(C + X)
            if has_admissible_k(P, d + 1):
                break
            best_L = L
        X = [3 * i + 1 for i in range(best_L)]
        ext = [x for x in X if x != 1]
        xu = [x for x in ext if admissible_bits(sorted(C + [x]))]
        print(f"q={q}, d={d:2d} (mod 3): max L={best_L:2d} => |X_1|={len(xu):2d}, |X_1|/d^2={len(xu)/(d*d):.4f}")


if __name__ == "__main__":
    audit_single_hub_parity_union()
    test_two_hub_mod3_construction()
    test_bipartite_overlap_and_tau1_vs_korsky()
