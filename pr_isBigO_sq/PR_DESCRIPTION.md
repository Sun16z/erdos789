# PR Draft for `google-deepmind/formal-conjectures`

## Suggested PR Title

`feat(ErdosProblems/789): prove erdos_789.variants.isBigO_sq (Straus upper bound)`

## Target File

`FormalConjectures/ErdosProblems/789.lean`

Replace the `sorry` in `erdos_789.variants.isBigO_sq` with the self-contained proof in `pr_isBigO_sq/789_isBigO_sq_patch.lean`.

## Summary (Ready to Paste into GitHub PR Body)

This PR formalizes Straus's upper bound `erdos_789.variants.isBigO_sq` (`h(n) = O(√n)`) for Erdős Problem #789, proving the explicit finite-`n` inequality `h(n)^2 ≤ 6 * n` (hence `h(n) ≤ √6 * √n`) for all `n : ℕ`.

### Proof Outline
- **Layer sums (`layerSums`)**: For any subset-sum-separating `B ⊆ Finset.Icc (1 : ℤ) n` of cardinality `k = #B`, define `layerSums B r` as the image of `r`-element subset sums.
- **Explicit strictly increasing chain (`chainPos`, `card_layerSums_ge`)**: Construct an explicit monotone chain of `r * (k - r) + 1` distinct `r`-element subsets of `B` using `B.orderEmbOfFin rfl`, proving `r * (k - r) + 1 ≤ #(layerSums B r)`.
- **Pairwise disjointness & interval containment (`pairwiseDisjoint_layerSums`, `layerSums_subset_Icc`)**: By subset-sum separation, the layers `r ∈ Finset.Icc 1 k` are pairwise disjoint and contained in `Finset.Icc (1 : ℤ) (k * n)`.
- **Closed-form summation (`six_mul_sum_layer_bound`, `card_sq_le_six_mul_of_subset_Icc`)**: Using `6 * ∑ r ∈ Finset.Icc 1 k, (r * (k - r) + 1) = k^3 + 5 * k`, deduce `k^2 + 5 ≤ 6 * n`, hence `h(n)^2 ≤ 6 * n` via `csSup_le`, yielding `erdos_789.variants.isBigO_sq` with constant `√6`.

### Verification
- Verified on Lean `v4.37.0-rc1` with 0 `sorry`, 0 `admit`, 0 `native_decide`, and 0 warnings.
- `#print axioms Erdos789.erdos_789.variants.isBigO_sq` depends strictly on `[propext, Classical.choice, Quot.sound]`.
- Standalone verification repository: `https://github.com/Sun16z/erdos789` (`Erdos789/UpperBound.lean`).
