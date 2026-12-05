#!/usr/bin/env python3
"""Red-team verification of the 5-step counting upper bound for Erdős Problem #789."""

from itertools import combinations


def pos(k: int, r: int, t: int, j: int) -> int:
    d = k - r
    return j + min(d, max(0, t - (r - 1 - j) * d))


def verify_chain_lemma(max_k: int = 12) -> None:
    for k in range(max_k + 1):
        # Test with a strictly increasing integer sequence (including negative/zero/positive)
        b = [3 * i - 7 for i in range(k)]
        for r in range(1, k + 1):
            d = k - r
            prev_sum = None
            seen_sums = set()
            for t in range(r * d + 1):
                indices = [pos(k, r, t, j) for j in range(r)]
                # Strictly increasing indices within [0, k)
                assert all(0 <= x < k for x in indices), (k, r, t, indices)
                assert all(indices[i] < indices[i + 1] for i in range(r - 1)), (k, r, t, indices)
                s = sum(b[x] for x in indices)
                if prev_sum is not None:
                    assert s > prev_sum, (k, r, t, prev_sum, s)
                prev_sum = s
                seen_sums.add(s)
            assert len(seen_sums) == r * d + 1


def verify_sum_identity(max_k: int = 100) -> None:
    for k in range(max_k + 1):
        lhs = sum(r * (k - r) + 1 for r in range(1, k + 1))
        assert 6 * lhs == k**3 + 5 * k, (k, lhs)


def is_admissible(B: tuple[int, ...]) -> bool:
    seen: dict[int, int] = {}
    for r in range(1, len(B) + 1):
        for comb in combinations(B, r):
            s = sum(comb)
            if s in seen and seen[s] != r:
                return False
            seen[s] = r
    return True


def verify_interval_bound(max_n: int = 14) -> None:
    for n in range(max_n + 1):
        A = list(range(1, n + 1))
        max_k = 0
        for k in range(n, -1, -1):
            if any(is_admissible(B) for B in combinations(A, k)):
                max_k = k
                break
        assert max_k * max_k <= 6 * n, (n, max_k)
        if max_k >= 1:
            assert max_k**3 + 5 * max_k <= 6 * max_k * n, (n, max_k)
        print(f"n={n:2d}: max |B| in {{1..n}} = {max_k}, bound floor(sqrt(6n)) = {int((6*n)**0.5)}")


if __name__ == "__main__":
    verify_chain_lemma()
    verify_sum_identity()
    verify_interval_bound()
    print("ALL RED-TEAM CHECKS PASSED.")
