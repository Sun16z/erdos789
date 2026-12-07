module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Challenge Statement: Straus Upper Bound for Erdős Problem #789

This module states Straus's upper bound $h(n) = O(\sqrt{n})$ for Erdős Problem #789
(`erdos_789.variants.isBigO_sq` in `google-deepmind/formal-conjectures`), together with the
explicit finite-$n$ bound $h(n)^2 \le 6n$ (`subsetSumThreshold_sq_le`).

For any finite set $A \subseteq \mathbb{Z}$ of cardinality $n$, $h(n)$ (`subsetSumThreshold n`)
is the maximal cardinality $m$ such that every $n$-element set $A \subseteq \mathbb{Z}$ contains
a subset $B \subseteq A$ with $|B| \ge m$ whose nonempty subset sums coincide only when the
subsets have equal cardinality.
-/

@[expose] public section

open Filter
open scoped Asymptotics Finset

namespace Erdos789

/-- Given a non-negative integer $n$, we say $m$ is a separating cardinality of subset sums if,
for any set $A$ of $n$ integers, there is some $B \subseteq A$ of size $\ge m$ such that subset
sums of $B$ can only ever coincide when the subsets have the same cardinality. -/
def IsSubsetSumSeparatingCard (n m : ℕ) : Prop :=
  ∀ A : Finset ℤ, #A = n →
    ∃ B : Finset ℤ, B ⊆ A ∧ m ≤ #B ∧
      (∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → #T = #S)

/-- The subset sum threshold $h(n)$, for each $n$, is the maximal separating cardinality of
subset sums for $n$. -/
noncomputable def subsetSumThreshold (n : ℕ) : ℕ :=
  sSup { m | IsSubsetSumSeparatingCard n m }

/-- Explicit finite-$n$ Straus upper bound: $h(n)^2 \le 6n$ for all $n \in \mathbb{N}$. -/
theorem subsetSumThreshold_sq_le (n : ℕ) : (subsetSumThreshold n) ^ 2 ≤ 6 * n := by
  sorry

/-- Straus [Str66] proved that $h(n) \ll \sqrt{n}$. -/
theorem erdos_789.variants.isBigO_sq :
    (fun n ↦ (subsetSumThreshold n : ℝ)) =O[atTop] fun n ↦ √n := by
  sorry

end Erdos789
