# Erdős Problem #789 (Lean 4 Formalization & Lower-Bound Research)

Standalone Lean 4 (`v4.37.0-rc1`) formalization and red-team experimental workspace for [Erdős Problem #789](https://www.erdosproblems.com/789) (`FormalConjectures/ErdosProblems/789.lean`).

## Formalized Theorems (0 `sorry`, 0 `admit`, 0 `native_decide`)

All theorems compile cleanly against the exact `IsSubsetSumSeparatingCard` and `subsetSumThreshold` definitions from `google-deepmind/formal-conjectures` and depend only on `[propext, Classical.choice, Quot.sound]`:

1. **Straus Upper Bound (`Erdos789/UpperBound.lean`, original Lean 4 formalization)**
   - `Erdos789.card_sq_le_six_mul_of_subset_Icc`: any admissible $B \subseteq \{1,\dots,n\}$ satisfies $|B|^2 \le 6n$.
   - `Erdos789.subsetSumThreshold_sq_le`: $h(n)^2 \le 6n$ for all $n \in \mathbb{N}$.
   - `Erdos789.subsetSumThreshold_le_sqrt_six_mul`: $h(n) \le \sqrt{6}\sqrt{n}$ for all $n \in \mathbb{N}$.
   - `Erdos789.erdos_789.variants.isBigO_sq`: `(fun n ↦ (subsetSumThreshold n : ℝ)) =O[atTop] fun n ↦ √n`.
   - Drop-in PR patch for `google-deepmind/formal-conjectures`: `pr_isBigO_sq/789_isBigO_sq_patch.lean`.

2. **Korsky Lower Bound Baseline (`Erdos789/KorskyLowerBound.lean`, ported from `mo271/formal-conjectures@57a0dc60`)**
   - `Erdos789.erdos_789.variants.sqrt_loglog_div_log_isBigO`
   - `Erdos789.erdos_789.variants.cube_root_linearithmic_isBigO`
   - `Erdos789.erdos_789.variants.isBigO_cube_root_linearithmic`
   - `Erdos789.erdos_789.variants.cube_root_linearithmic`

## Single-Module Verification

```bash
export ELAN_HOME="/Users/justin/.elan" && export PATH="/Users/justin/.elan/bin:$PATH"
lake build Erdos789.UpperBound
lake env lean Erdos789/Audit.lean
```

## Red-Team Scripts (`scripts/`)

- `verify_upper_bound.py`: verifies the 5-step counting upper bound and explicit chain construction for small $n$.
- `redteam_lab.py`: benchmarks 4 admissible extraction strategies across 8 set families up to $n = 1000$.
- `test_valuation_adversary.py`: tests the $L$-level $p$-adic valuation adversary.
- `test_rank_height_dichotomy.py`: verifies rigid-case $\Omega(k \log k)$ height lower bound, tight-window recovery, and Siegel's Lemma threshold.
- `test_siegel_coverage_redteam.py`: constructs the exact decoy-coordinate counterexample to naive Siegel short-kernel coverage and verifies $t$-block height recovery.
