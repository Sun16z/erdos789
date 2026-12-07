from __future__ import annotations
import math, random, time
from collections import defaultdict

MOD = 1009
INV = [0] + [pow(i, MOD - 2, MOD) for i in range(1, MOD)]


def build_half(arr):
    states = [(0, 0, 0, 0)]
    for i, x in enumerate(arr):
        bit = 1 << i
        new_states = []
        for s, c, m, neg in states:
            new_states.append((s + x, c + 1, m | bit, neg))
            new_states.append((s - x, c - 1, m | bit, neg | bit))
        states.extend(new_states)
    dd = defaultdict(list)
    for s, c, m, neg in states:
        dd[s].append((c, m, neg))
    return dd


def exact_alpha_and_rank(P):
    n = len(P)
    mid = n // 2
    h1 = build_half(P[:mid])
    h2 = build_half(P[mid:])

    pop = [0] * (1 << (n - mid))
    for m in range(1, len(pop)):
        pop[m] = pop[m >> 1] + (m & 1)

    forbidden = set()
    all_unequal = []
    for s, l1 in h1.items():
        l2 = h2.get(-s)
        if not l2:
            continue
        for c1, m1, neg1 in l1:
            p1 = pop[m1]
            for c2, m2, neg2 in l2:
                c = c1 + c2
                if c > 0:
                    m = m1 | (m2 << mid)
                    forbidden.add(m)
                    sz = p1 + pop[m2]
                    all_unequal.append((sz, m, neg1 | (neg2 << mid)))

    # SOS DP for exact alpha(P)
    bad = bytearray(1 << n)
    for m in forbidden:
        bad[m] = 1
    for i in range(n):
        bit = 1 << i
        step = bit << 1
        for j in range(0, 1 << n, step):
            for k in range(j, j + bit):
                if bad[k]:
                    bad[k | bit] = 1

    full_pop = [0] * (1 << n)
    for m in range(1, 1 << n):
        full_pop[m] = full_pop[m >> 1] + (m & 1)

    max_d = 0
    for m in range(1 << n):
        if not bad[m]:
            pc = full_pop[m]
            if pc > max_d:
                max_d = pc

    # Compute exact mod-1009 rank of short unequal-length matrix A_d(P) (support <= max_d + 1)
    short_count = 0
    basis = {}
    rank = 0
    target = n - 1
    for sz, m, neg in all_unequal:
        if sz > max_d + 1:
            continue
        short_count += 1
        if rank == target:
            continue
        row = {}
        mm = m
        while mm:
            lb = mm & -mm
            b = lb.bit_length() - 1
            row[b] = MOD - 1 if (neg & lb) else 1
            mm ^= lb
        while row:
            p = min(row)
            if p in basis:
                b_row = basis[p]
                factor = row[p]
                for k, v in b_row.items():
                    nv = (row.get(k, 0) - factor * v) % MOD
                    if nv:
                        row[k] = nv
                    elif k in row:
                        del row[k]
            else:
                inv = INV[row[p]]
                if inv != 1:
                    row = {k: (v * inv) % MOD for k, v in row.items()}
                basis[p] = row
                rank += 1
                break

    return max_d, len(all_unequal), short_count, rank


def exact_mc_cover(arr, d, K):
    W = d ** K
    cand_Q = {1}
    m = len(arr)
    for i in range(m):
        for j in range(i + 1, m):
            diff = abs(arr[j] - arr[i])
            min_q = (diff + W - 1) // W
            r = int(math.isqrt(diff))
            for q in range(1, r + 1):
                if diff % q == 0:
                    if q >= min_q:
                        cand_Q.add(q)
                    q2 = diff // q
                    if q2 >= min_q:
                        cand_Q.add(q2)
    best = 0
    for Q in cand_Q:
        by_res = defaultdict(list)
        for x in arr:
            by_res[x % Q].append(x // Q)
        dp = [0] * (d + 1)
        for vals in by_res.values():
            vals.sort()
            L = len(vals)
            nxt = [0] * L
            j = 0
            for i in range(L):
                while j < L and vals[j] - vals[i] <= W:
                    j += 1
                nxt[i] = j
            max_t = min(d, L)
            best_cls = [0] * (max_t + 1)
            prev = [0] * (L + 1)
            for t in range(1, max_t + 1):
                cur = [0] * (L + 1)
                for i in range(L - 1, -1, -1):
                    take = (nxt[i] - i) + prev[nxt[i]]
                    skip = cur[i + 1]
                    cur[i] = take if take > skip else skip
                best_cls[t] = cur[0]
                prev = cur
            new_dp = dp[:]
            for used in range(d, -1, -1):
                base = dp[used]
                for add in range(1, min(max_t, d - used) + 1):
                    val = base + best_cls[add]
                    if val > new_dp[used + add]:
                        new_dp[used + add] = val
            dp = new_dp
        cov = max(dp)
        if cov > best:
            best = cov
    return best


def main():
    rng = random.Random(20261208)
    print(f"{'n':>3} {'N':>10} {'trials':>6} {'avg_d':>7} {'min_d':>5} {'max_d':>5} {'max_n/d2':>9} {'avg_MC1':>8} {'full_rk':>8} {'avg_short':>10}")
    print("-" * 82)
    configs = [
        (16, [500, 2000, 10000, 100000, 1000000], 10),
        (18, [1000, 5000, 20000, 100000, 1000000], 8),
        (20, [2000, 10000, 50000, 200000, 1000000], 6),
        (22, [5000, 20000, 100000, 500000], 4),
    ]
    for n, N_list, trials in configs:
        for N in N_list:
            ds = []
            mc1s = []
            full_rk = 0
            shorts = []
            for _ in range(trials):
                P = sorted(rng.sample(range(1, N + 1), n))
                d, tot, sh, rk = exact_alpha_and_rank(P)
                mc1 = exact_mc_cover(P, d, 1)
                ds.append(d)
                mc1s.append(mc1 / n)
                if rk == n - 1:
                    full_rk += 1
                shorts.append(sh)
            avg_d = sum(ds) / len(ds)
            min_d = min(ds)
            max_d = max(ds)
            max_ratio = n / (min_d * min_d)
            avg_mc1 = sum(mc1s) / len(mc1s)
            avg_sh = sum(shorts) / len(shorts)
            print(f"{n:>3} {N:>10} {trials:>6} {avg_d:>7.2f} {min_d:>5} {max_d:>5} {max_ratio:>9.4f} {avg_mc1:>7.1%} {full_rk:>3}/{trials:<4} {avg_sh:>10.1f}", flush=True)


if __name__ == "__main__":
    main()
