#!/usr/bin/env python3
"""
Exact Quantitative Test of the T2 + Korsky-Compressed Confluence (Erdős #789):
1. Multi-Prime CRT Comb Hit-Rate Audit on Korsky-Extremal b(A_0) (Lambda = log k / log log k):
   Computes the exact count of hitting primes p <= P for I_{k, beta} (beta = 1/k),
   verifying the hard ceiling: to collect s = Lambda hitting primes requires
   p_s ~ k * sqrt(2 * Lambda * log k), giving E[hits] / k ~ sqrt(Lambda / (2 log k)) < 1!
2. Exact Toeplitz Matrix T_D(F) Maximum Eigenvalue Test (Fejér-Riesz Dual):
   Constructs the exact (D+1) x (D+1) Hermite Toeplitz matrix T_D(F) for the tent kernel psi
   on I_{k, 1/k} and compares lambda_max(T_D(F)) vs exact sup_theta |A_theta^(k)|!
"""

from __future__ import annotations

import cmath
import math

from redteam_torus_T1 import sup_torus_arc_exact


def primes_up_to(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    return [i for i in range(2, limit + 1) if sieve[i]]


def hitting_primes_for_Ik(k: int, max_p: int) -> list[int]:
    """Primes p <= max_p that have at least one integer t with (k-1)/k^2 < t/p <= 1/k."""
    ps = primes_up_to(max_p)
    res = []
    for p in ps:
        # Need integer t with (k-1)*p < t*k^2 and t*k <= p
        t_max = p // k
        if t_max >= 1 and (k - 1) * p < t_max * k * k:
            res.append(p)
    return res


def test_crt_comb_on_korsky_extremal() -> None:
    print("=== 1. MULTI-PRIME CRT COMB AUDIT ON KORSKY-EXTREMAL b(A_0) (Lambda = log k / log log k) ===")
    print(f"{'k':>5} | {'Lambda':>6} | {'s=ceil(Lam)':>11} | {'p_s (s-th hit p)':>16} | {'p_s / (k*sqrt(2*Lam*logk))':>26} | {'E[hits]/k (1/e)':>15}")
    print("-" * 92)
    for k in (50, 100, 200, 500, 1000):
        lam = math.log(k) / math.log(math.log(k))
        s = max(2, math.ceil(lam))
        # Find the s-th hitting prime for I_k
        max_p = int(k * math.sqrt(6 * lam * math.log(k))) + 50
        hps = hitting_primes_for_Ik(k, max_p)
        while len(hps) < s:
            max_p *= 2
            hps = hitting_primes_for_Ik(k, max_p)
        p_s = hps[s - 1]
        pred = k * math.sqrt(2 * lam * math.log(k))
        # Expected hits at level v=0 when each hitting prime has q_{p,0} ~ 1/lam:
        # With s = lam primes, P(|S(a)| = 1) ~ (1/e), average 1/(p_j - 1) over first s hitting primes:
        avg_inv_p = sum(1.0 / (p - 1) for p in hps[:s]) / s
        m = lam * k * k
        e_hits = (1.0 / math.e) * m * avg_inv_p
        print(
            f"{k:>5} | {lam:>6.2f} | {s:>11} | {p_s:>16} | {p_s / pred:>26.3f} | {e_hits / k:>15.3f}"
        )


def toeplitz_max_eig_power(A: list[int], k: int, D: int, iters: int = 80) -> float:
    """
    Exact power iteration for lambda_max(T_D(F)) where F(theta) = sum_{a in A} psi(theta * a),
    psi is the tent kernel on I_k = ((k-1)/k^2, 1/k) with center x0 = (2k-1)/(2k^2), half-width Delta = 1/(2k^2).
    Fourier coeff of psi: psi_hat(0) = Delta, psi_hat(l) = Delta * (sin(pi*l*Delta)/(pi*l*Delta))^2 * exp(-2pi i l x0).
    Toeplitz entry T_{r1, r2} = conj(F_hat(r2 - r1)) = sum_{a | m} Delta * sinc^2(pi*(m/a)*Delta) * exp(+2pi i (m/a) x0).
    """
    x0 = (2 * k - 1) / (2 * k * k)
    Delta = 1.0 / (2 * k * k)
    # Precompute first row t[m] = T_{0, m} for m = 0..D
    t: list[complex] = [0j] * (D + 1)
    t[0] = complex(len(A) * Delta, 0.0)
    for a in A:
        if a <= 0:
            continue
        for l in range(1, D // a + 1):
            m = l * a
            u = math.pi * l * Delta
            sinc = math.sin(u) / u
            t[m] += Delta * (sinc * sinc) * cmath.exp(2j * math.pi * l * x0)

    # Power iteration on Hermitian Toeplitz matrix T_{i, j} = t[j-i] if j >= i else conj(t[i-j])
    n_dim = D + 1
    v = [complex(1.0 / math.sqrt(n_dim), 0.0)] * n_dim
    lam_est = 0.0
    for _ in range(iters):
        w = [0j] * n_dim
        for i in range(n_dim):
            acc = 0j
            for j in range(n_dim):
                if j >= i:
                    acc += t[j - i] * v[j]
                else:
                    acc += t[i - j].conjugate() * v[j]
            w[i] = acc
        norm = math.sqrt(sum((z.real * z.real + z.imag * z.imag) for z in w))
        if norm == 0:
            break
        lam_est = sum((v[i].conjugate() * w[i]).real for i in range(n_dim))
        v = [z / norm for z in w]
    return lam_est


def test_toeplitz_convergence() -> None:
    print("\n=== 2. TOEPLITZ DUAL MATRIX T_D(F) MAX EIGENVALUE CONVERGENCE ===")
    # Test on interval {1..16} (k=4, sqrt=4) and 7-smooth (n=16, k=4)
    A_int = list(range(1, 17))
    k = 4
    sup_exact = sup_torus_arc_exact(A_int, k)
    print(f"A = {{1..16}}, k = {k}, exact sup_theta |A_theta^(k)| = {sup_exact}")
    for D in (16, 32, 64, 128):
        lmax = toeplitz_max_eig_power(A_int, k, D)
        print(f"  D = {D:3d}: lambda_max(T_D(F)) = {lmax:.4f} (vs exact sup = {sup_exact})")


if __name__ == "__main__":
    test_crt_comb_on_korsky_extremal()
    test_toeplitz_convergence()
