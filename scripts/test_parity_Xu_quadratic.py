#!/usr/bin/env python3
"""
RED-TEAM TEST OF |X_u| = O(d) via Even-C + Odd-X Parity Construction (Erdős #789):
- C = m even integers {2*N - 2*(m-1), ..., 2*N} (admissible AP of step 2, N = q^2 + q, m = 2q)
- X = L odd integers {1, 3, 5, ..., 2*L - 1}
For EVERY x in X: C U {x} is AUTOMATICALLY admissible of size m + 1 (parity mod 2!).
Question: For L = Omega(m^2), does alpha(C U X) == m + 1 (so D = C U {u} is globally maximum
of size d = m + 1, giving |X_u| = L - 1 = Omega(d^2) and DISPROVING |X_u| = O(d))?!
"""

from __future__ import annotations

from test_modular_Xu_blowup import admissible_bits, has_admissible_k


def test_even_C_odd_X() -> None:
    print("=== TESTING EVEN-C + ODD-X FOR |X_u| = Omega(d^2) ===")
    for q in (2, 3, 4, 5):
        m = 2 * q
        N = q * q + q
        C = [2 * (N - m + 1 + i) for i in range(m)]
        assert admissible_bits(C), f"C not admissible: {C}"
        d = m + 1
        # Find the LARGEST L such that P = C U {1, 3, ..., 2L-1} has NO admissible (d+1)-subset!
        best_L = 0
        for L in range(1, N + 1):
            X = [2 * i + 1 for i in range(L)]
            P = sorted(C + X)
            if has_admissible_k(P, d + 1):
                break
            best_L = L
        X_best = [2 * i + 1 for i in range(best_L)]
        # Verify EVERY x in X_best makes C U {x} admissible!
        assert all(admissible_bits(sorted(C + [x])) for x in X_best)
        u = X_best[0] if X_best else -1
        X_u_size = max(0, best_L - 1)
        print(
            f"q={q}, m={m:2d}, d=m+1={d:2d}, N={N:2d}: max L with alpha(C U X)={d} is L={best_L:2d} "
            f"=> |X_u|={X_u_size:2d}, |X_u|/d = {X_u_size/d:.3f}, |X_u|/d^2 = {X_u_size/(d*d):.4f}"
        )


if __name__ == "__main__":
    test_even_C_odd_X()
