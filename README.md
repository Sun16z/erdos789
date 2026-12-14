# Erdős Problem #789 (Lean 4 Formalization & Lower-Bound Research)

**TL;DR:** 15 audited Lean 4 declarations formalizing Erdős Problem #789 bounds — 0 `sorry`, 0 `admit`, 0 `native_decide`, depending only on `[propext, Classical.choice, Quot.sound]`.

Standalone Lean 4 (`v4.37.0-rc1`) formalization and red-team experimental workspace for [Erdős Problem #789](https://www.erdosproblems.com/789) (`FormalConjectures/ErdosProblems/789.lean`).

## Formalized Theorems (15 Audited Declarations; 0 `sorry`, 0 `admit`, 0 `native_decide`)

All theorems compile cleanly against the exact `IsSubsetSumSeparatingCard` and `subsetSumThreshold` definitions from `google-deepmind/formal-conjectures` and depend strictly on `[propext, Classical.choice, Quot.sound]`:

1. **Straus Upper Bound (`Erdos789/UpperBound.lean`, original Lean 4 formalization)**
   - `Erdos789.card_sq_le_six_mul_of_subset_Icc`: any admissible $B \subseteq \{1,\dots,n\}$ satisfies $|B|^2 \le 6n$.
   - `Erdos789.subsetSumThreshold_sq_le`: $h(n)^2 \le 6n$ for all $n \in \mathbb{N}$.
   - `Erdos789.subsetSumThreshold_le_sqrt_six_mul`: $h(n) \le \sqrt{6}\sqrt{n}$ for all $n \in \mathbb{N}$.
   - `Erdos789.erdos_789.variants.isBigO_sq`: `(fun n ↦ (subsetSumThreshold n : ℝ)) =O[atTop] fun n ↦ √n`.
   - Drop-in PR patch & PR notes for `google-deepmind/formal-conjectures`: `pr_isBigO_sq/789_isBigO_sq_patch.lean` and `pr_isBigO_sq/PR_DESCRIPTION.md`.

2. **Korsky Lower Bound Baseline (`Erdos789/KorskyLowerBound.lean`, ported from `mo271/formal-conjectures@57a0dc60`)**
   - `Erdos789.erdos_789.variants.sqrt_loglog_div_log_isBigO`
   - `Erdos789.erdos_789.variants.cube_root_linearithmic_isBigO`
   - `Erdos789.erdos_789.variants.isBigO_cube_root_linearithmic`
   - `Erdos789.erdos_789.variants.cube_root_linearithmic`

3. **Unconditional Asymptotic Exchange & Hitting-Number Barriers (`Erdos789/ExchangeBarriers.lean`, original Lean 4 formalization)**
   - `Erdos789.topBlock_hittingNumber_gt` & `Erdos789.totalHittingBurden_topBlock_ge`: interval top-block hitting-number tail bound yielding $24 \sum_{x=1}^{q^2-q} (\tau_{D_q}(x) - 1) \ge d^3 - 3d^2 + 2d$ (disproving $\mathcal{T}(P, D) \le d^2$).
   - `Erdos789.isMaxAdmissible_parityD` & `Erdos789.card_singleExchangeSet_parityD`: zero-external-theorem proof that $D = \text{insert } 1\ (\text{evenC } q)$ is globally maximum admissible of size $d = 2q + 1$ with $|X_1| \ge \lfloor q^2/200 \rfloor - 1 = \Omega(d^2)$ (disproving $|X_u| = O(d)$).

4. **Two-Parameter Continuous Torus Open-Arc Extractor (`Erdos789/TorusArc.lean`, original Lean 4 formalization)**
   - `Erdos789.torus_arc_beta_isAdmissible` (Lemma T0'): for any $0 < \beta \le 1/k$, elements with $\operatorname{fract}(\theta a) \in (\frac{k-1}{k}\beta, \beta)$ form an admissible subset (eliminating the fixed-endpoint prime eclipse blind spot on $p \in (k+1, 2k)$).
   - `Erdos789.torus_arc_isAdmissible` (Lemma T0): fixed-endpoint corollary for $\beta = 1/k$.

5. **Axiom Audit (`Erdos789/Audit.lean`)**
   - Independently runs `#print axioms` on all 15 main theorems across all 4 modules.

## Single-Module Verification

```bash
export ELAN_HOME="/Users/justin/.elan" && export PATH="/Users/justin/.elan/bin:$PATH"
lake build Erdos789.UpperBound
lake build Erdos789.ExchangeBarriers
lake build Erdos789.TorusArc
lake env lean Erdos789/Audit.lean
```

## Research Notes & Red-Team Scripts

- `RESEARCH_NOTES.md`: consolidated mathematical roadmap, barrier proofs, and eliminated dead ends.
- `scripts/`: exact-integer and numerical red-team suite covering Straus verification, Korsky inequality audits, Siegel decoy-coordinate counterexamples, parity $|X_u| = \Omega(d^2)$ and interval $\mathcal{T} = \Omega(d^3)$ benchmarks, continuous torus arc annealing (`redteam_torus_T1.py`, `test_hybrid_continuum_Tbeta.py`), and the T2 compressed-image arithmetic wall (`test_T2_on_korsky_compressed.py`).

## How to cite

Chi Hsien Hsieh. *Erdős Problem #789 (Lean 4 Formalization & Lower-Bound Research)*. GitHub repository: https://github.com/Sun16z/erdos789

## License

See `LICENSE` in this repository.
