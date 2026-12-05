#!/usr/bin/env python3
"""
Red-team experimental lab for Erdős Problem #789 (Track 2).
Tests adversarial set families against candidate lower-bound extraction strategies
to locate logarithmic losses and probe lossless O(1)-factor sqrt(n) extraction.
"""

from __future__ import annotations

from collections import defaultdict
import math
import random


def is_admissible_subset(B: list[int]) -> bool:
    """Exact check: no two nonempty subsets of different sizes have the same sum."""
    # DP: sum -> bitmask of achievable cardinalities (up to 64)
    dp: dict[int, int] = {0: 1}  # cardinality 0 -> bit 0
    for x in B:
        updates: list[tuple[int, int]] = []
        for s, mask in dp.items():
            ns = s + x
            nmask = mask << 1
            updates.append((ns, nmask))
        for ns, nmask in updates:
            prev = dp.get(ns, 0)
            combined = prev | nmask
            # Ignore bit 0 (empty subset); check if >= 2 bits set among bits >= 1
            nonempty_bits = combined >> 1
            if nonempty_bits & (nonempty_bits - 1):
                return False
            dp[ns] = combined
    return True


def extract_tight_window(A: list[int]) -> list[int]:
    """
    Exact tight-window admissible extractor on positive (or negative) side:
    Any subset B of size k in [L, R] (L > 0) with (k-1)*R < k*L is automatically admissible.
    """
    best: list[int] = []
    for sign in (1, -1):
        pos = sorted(sign * x for x in A if sign * x > 0)
        m = len(pos)
        j = 0
        for i in range(m):
            while j < m and (j - i) * pos[j] < (j - i + 1) * pos[i]:
                j += 1
            # pos[i:j] has size k = j - i; verify (k-1)*pos[j-1] < k*pos[i]
            if j - i > len(best):
                best = [sign * x for x in pos[i:j]]
    return best


def extract_coprime_mod(A: list[int], max_q: int | None = None) -> tuple[list[int], tuple[int, int]]:
    """
    Direct modular extraction:
    Find modulus q >= 2 and residue a with gcd(a, q) = 1 maximizing min(q, |{x in A : x == a mod q}|).
    Every such subset of size <= q is automatically admissible!
    """
    n = len(A)
    if max_q is None:
        max_q = max(4, int(2.5 * math.isqrt(n)) + 2)
    best_B: list[int] = []
    best_meta = (0, 0)
    for q in range(2, max_q + 1):
        buckets: dict[int, list[int]] = defaultdict(list)
        for x in A:
            r = x % q
            if math.gcd(r, q) == 1:
                buckets[r].append(x)
        for r, elems in buckets.items():
            cand_size = min(q, len(elems))
            if cand_size > len(best_B):
                best_B = elems[:cand_size]
                best_meta = (q, r)
    return best_B, best_meta


def extract_padic_lacunary(A: list[int], p: int = 2) -> list[int]:
    """
    Pick 1 element per distinct p-adic valuation of A \\ {0}.
    All nonempty subset sums are pairwise distinct, hence automatically admissible!
    """
    by_val: dict[int, int] = {}
    for x in A:
        if x == 0:
            continue
        v = 0
        y = abs(x)
        while y % p == 0:
            y //= p
            v += 1
        if v not in by_val:
            by_val[v] = x
    return list(by_val.values())


def extract_peeled_coprime_mod(A: list[int], max_q: int | None = None) -> tuple[list[int], tuple[int, int, int]]:
    """
    Valuation-peeled modular extraction:
    For each prime/modulus q <= max_q:
      group A \\ {0} by d = gcd(|x|, q^k) / or simplest: by largest power of 2 (or prime p) dividing x,
      divide that bucket by g, then take a coprime residue class mod q.
    Also tests scaling out common powers of primes p in {2, 3, 5, 7} first!
    """
    n = len(A)
    if max_q is None:
        max_q = max(4, int(2.5 * math.isqrt(n)) + 2)
    best_B, (bq, br) = extract_coprime_mod(A, max_q)
    best_meta = (1, bq, br)

    # Peel by 2-adic valuation (and 3-adic, 5-adic) to handle smooth/composite adversaries
    for p in (2, 3, 5, 7):
        buckets: dict[int, list[int]] = defaultdict(list)
        for x in A:
            if x == 0:
                continue
            v = 0
            y = abs(x)
            while y % p == 0:
                y //= p
                v += 1
            buckets[v].append(x)
        # Option 1: 1 per valuation level (lacunary)
        if len(buckets) > len(best_B):
            best_B = [vals[0] for vals in buckets.values()]
            best_meta = (p, -1, len(buckets))
        # Option 2: inside the largest valuation bucket, divide by p^v and run coprime_mod
        top_v, top_elems = max(buckets.items(), key=lambda kv: len(kv[1]))
        scale = p ** top_v
        scaled = [x // scale for x in top_elems]
        sub_B, (sq, sr) = extract_coprime_mod(scaled, max_q)
        if len(sub_B) > len(best_B):
            best_B = [x * scale for x in sub_B]
            best_meta = (scale, sq, sr)
    return best_B, best_meta


def extract_divisor_peeled_mod(A: list[int]) -> tuple[list[int], tuple[int, int]]:
    """
    Generalized divisor-peeling heuristic:
    For any prime p <= 3*sqrt(n), partition A\\{0} by v_p(x).
    Either #levels is large (lacunary), OR some level v has many elements all coprime to p
    after dividing by p^v -> pigeonhole mod p gives |level|/(p-1) <= p elements.
    """
    n = len(A)
    max_p = max(5, int(3 * math.isqrt(n)) + 3)
    # Sieve primes up to max_p
    sieve = [True] * (max_p + 1)
    primes = []
    for i in range(2, max_p + 1):
        if sieve[i]:
            primes.append(i)
            for j in range(i * i, max_p + 1, i):
                sieve[j] = False

    best_B: list[int] = []
    best_meta = (0, 0)
    for p in primes:
        val_buckets: dict[int, list[int]] = defaultdict(list)
        for x in A:
            if x == 0:
                continue
            v = 0
            y = abs(x)
            while y % p == 0:
                y //= p
                v += 1
            val_buckets[v].append(x)
        if len(val_buckets) > len(best_B):
            best_B = [vals[0] for vals in val_buckets.values()]
            best_meta = (p, -1)
        for v, elems in val_buckets.items():
            if len(elems) <= len(best_B):
                continue
            scale = p ** v
            rem_buckets: dict[int, list[int]] = defaultdict(list)
            for x in elems:
                r = (x // scale) % p
                rem_buckets[r].append(x)
            for r, relems in rem_buckets.items():
                sz = min(p, len(relems))
                if sz > len(best_B):
                    best_B = relems[:sz]
                    best_meta = (p, v)
    return best_B, best_meta


def make_families(n: int, rng: random.Random) -> dict[str, list[int]]:
    families: dict[str, list[int]] = {}
    # 1. Interval {1..n}
    families["interval_1_n"] = list(range(1, n + 1))
    # 2. Symmetric interval around 0
    half = n // 2
    families["symmetric_0"] = list(range(-half, n - half))
    # 3. Primorial / highly composite adversary (divisible by small primes)
    # Construct n distinct multiples of small primes / smooth numbers
    smooth = [1]
    idx = [0, 0, 0, 0]
    ps = [2, 3, 5, 7]
    while len(smooth) < n:
        cands = [smooth[idx[i]] * ps[i] for i in range(4)]
        nxt = min(cands)
        smooth.append(nxt)
        for i in range(4):
            if cands[i] == nxt:
                idx[i] += 1
    families["7_smooth"] = smooth
    # 4. Multi-scale adversary: sqrt(n) dyadic scales, each a short AP of length sqrt(n)
    k = max(1, math.isqrt(n))
    multi = []
    for s in range(k + 2):
        base = 10 ** (s % 9) * (3 ** s)
        for t in range(1, k + 1):
            if len(multi) < n:
                multi.append(base * t)
    families["multiscale_APs"] = sorted(set(multi))[:n]
    # 5. Adversary against small-prime coprime mod:
    # Every element is a product of (k/2) distinct primes? Here we use multiples of 2*3*5*7*11
    # shifted by different powers of 2 so gcd(A) = 1!
    adv = []
    M = 2 * 3 * 5 * 7 * 11 * 13
    for i in range(1, n + 1):
        # Mix of multiples of different subsets of primes so every small prime divides ~80% of A
        if i % 5 == 0:
            adv.append(i * (3 * 5 * 7 * 11 * 13))
        elif i % 5 == 1:
            adv.append(i * (2 * 5 * 7 * 11 * 13))
        elif i % 5 == 2:
            adv.append(i * (2 * 3 * 7 * 11 * 13))
        elif i % 5 == 3:
            adv.append(i * (2 * 3 * 5 * 11 * 13))
        else:
            adv.append(i * (2 * 3 * 5 * 7 * 13))
    families["prime_cover_adv"] = sorted(set(adv))[:n]
    # 6. Random dense in [1, 5n]
    families["random_dense"] = sorted(rng.sample(range(1, 5 * n + 10), n))
    # 7. Random sparse in [1, n^3]
    families["random_sparse"] = sorted(rng.sample(range(1, n**3 + 100), n))
    # 8. Powers of 2 + interval mix
    p2 = [2**i for i in range(min(30, n // 2))]
    rest = [x for x in range(1, n + 50) if x not in set(p2)]
    families["pow2_plus_int"] = sorted(p2 + rest[: n - len(p2)])
    return families


def run_experiments() -> None:
    rng = random.Random(789)
    for n in (50, 200, 1000):
        sq = math.sqrt(n)
        print(f"\n=== n = {n} (sqrt(n) = {sq:.2f}, sqrt(n*loglog(n)/log(n)) = {math.sqrt(n*math.log(math.log(n))/math.log(n)):.2f}) ===")
        print(f"{'Family':<18} | {'Window':>6} | {'CopMod':>6} | {'PeelMod':>7} | {'DivPMod':>7} | {'Best/sqrt(n)':>12}")
        print("-" * 74)
        families = make_families(n, rng)
        for name, A in families.items():
            w = extract_tight_window(A)
            cm, _ = extract_coprime_mod(A)
            pm, _ = extract_peeled_coprime_mod(A)
            dm, _ = extract_divisor_peeled_mod(A)
            best = max(len(w), len(cm), len(pm), len(dm))
            # Red-team verify admissibility for n == 50!
            if n == 50:
                for cand in (w, cm, pm, dm):
                    if len(cand) <= 22:
                        assert is_admissible_subset(cand), f"ADMISSIBILITY FAILED on {name}: {cand}"
            print(f"{name:<18} | {len(w):>6} | {len(cm):>6} | {len(pm):>7} | {len(dm):>7} | {best/sq:>12.3f}")


if __name__ == "__main__":
    run_experiments()
