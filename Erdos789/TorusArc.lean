module

public import Erdos789.ExchangeBarriers
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Homogeneous Torus Open-Arc Admissibility Lemma (Lemma T0)

For any integer `k ≥ 2`, real phase `θ : ℝ`, and finite integer set `A : Finset ℤ`, every subset
`B` of cardinality at most `k` inside the torus open-arc slice
$$A_\theta^{(k)} := \left\{ a \in A : \frac{k - 1}{k^2} < \operatorname{Int.fract}(\theta a) < \frac{1}{k} \right\}$$
is admissible (`IsAdmissible B`).

This height-free criterion simultaneously unifies tight positive intervals (`Window`), coprime
residue classes (`CopMod`), and $p$-adic valuation-peeled classes (`DivPMod`).
-/

@[expose] public section

open scoped Finset

namespace Erdos789

/-- The torus open-arc slice `A_θ^(k) = {a ∈ A : (k - 1) / k^2 < fract(θ * a) < 1 / k}`. -/
noncomputable def torusArcSlice (A : Finset ℤ) (k : ℕ) (θ : ℝ) : Finset ℤ := by
  classical
  exact A.filter (fun a ↦
    ((k : ℝ) - 1) / ((k : ℝ) ^ 2) < Int.fract (θ * (a : ℝ)) ∧
    Int.fract (θ * (a : ℝ)) < 1 / (k : ℝ))

/-- Lemma T0 (Torus Open-Arc Admissibility): for any `k ≥ 2` and `θ : ℝ`, every subset `B`
of `torusArcSlice A k θ` with `#B ≤ k` is admissible. -/
theorem torus_arc_isAdmissible (A : Finset ℤ) (k : ℕ) (hk : 2 ≤ k) (θ : ℝ)
    (B : Finset ℤ) (hB : B ⊆ torusArcSlice A k θ) (hBk : #B ≤ k) :
    IsAdmissible B := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hmem : ∀ a ∈ B,
      ((k : ℝ) - 1) / ((k : ℝ) ^ 2) < Int.fract (θ * (a : ℝ)) ∧
      Int.fract (θ * (a : ℝ)) < 1 / (k : ℝ) := by
    intro a ha
    have h1 := hB ha
    rw [torusArcSlice, Finset.mem_filter] at h1
    exact h1.2
  have hbounds : ∀ U ⊆ B, U.Nonempty →
      (#U : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) ^ 2)) < ∑ a ∈ U, Int.fract (θ * (a : ℝ)) ∧
      ∑ a ∈ U, Int.fract (θ * (a : ℝ)) < (#U : ℝ) * (1 / (k : ℝ)) := by
    intro U hU hUne
    constructor
    · calc
        (#U : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) ^ 2))
            = ∑ _a ∈ U, (((k : ℝ) - 1) / ((k : ℝ) ^ 2)) := by simp
        _ < ∑ a ∈ U, Int.fract (θ * (a : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hUne fun a ha ↦ (hmem a (hU ha)).1
    · calc
        ∑ a ∈ U, Int.fract (θ * (a : ℝ))
            < ∑ _a ∈ U, (1 / (k : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty hUne fun a ha ↦ (hmem a (hU ha)).2
        _ = (#U : ℝ) * (1 / (k : ℝ)) := by simp
  have hunit : ∀ U ⊆ B, U.Nonempty →
      0 < ∑ a ∈ U, Int.fract (θ * (a : ℝ)) ∧ ∑ a ∈ U, Int.fract (θ * (a : ℝ)) < 1 := by
    intro U hU hUne
    have hb := hbounds U hU hUne
    have hUk : (#U : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.card_le_card hU).trans hBk
    have hUpos : (0 : ℝ) < (#U : ℝ) := by exact_mod_cast hUne.card_pos
    have hk1 : (0 : ℝ) ≤ ((k : ℝ) - 1) / ((k : ℝ) ^ 2) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact div_nonneg (by linarith) (sq_nonneg _)
    constructor
    · exact lt_of_le_of_lt (mul_nonneg hUpos.le hk1) hb.1
    · calc
        ∑ a ∈ U, Int.fract (θ * (a : ℝ)) < (#U : ℝ) * (1 / (k : ℝ)) := hb.2
        _ ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right hUk (by positivity)
        _ = 1 := by field_simp
  have hfract_eq : ∀ U ⊆ B, U.Nonempty →
      ∑ a ∈ U, Int.fract (θ * (a : ℝ)) = Int.fract (θ * ((∑ a ∈ U, a : ℤ) : ℝ)) := by
    intro U hU hUne
    have hu := hunit U hU hUne
    set x : ℝ := ∑ a ∈ U, Int.fract (θ * (a : ℝ))
    have hdiff_int : θ * ((∑ a ∈ U, a : ℤ) : ℝ) - x =
        ((∑ a ∈ U, ⌊θ * (a : ℝ)⌋ : ℤ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Int.fract]
      ring
    have hshift : θ * ((∑ a ∈ U, a : ℤ) : ℝ) = x + ((∑ a ∈ U, ⌊θ * (a : ℝ)⌋ : ℤ) : ℝ) := by
      linarith
    rw [hshift, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩]
  intro T hT S hS hSne hTne hsum
  have hx_eq : ∑ a ∈ T, Int.fract (θ * (a : ℝ)) = ∑ b ∈ S, Int.fract (θ * (b : ℝ)) := by
    rw [hfract_eq T hT hTne, hfract_eq S hS hSne, hsum]
  by_contra hne
  have hstrict : ∀ {U V : Finset ℤ}, U ⊆ B → V ⊆ B → U.Nonempty → V.Nonempty →
      #U < #V → ∑ a ∈ U, Int.fract (θ * (a : ℝ)) < ∑ b ∈ V, Int.fract (θ * (b : ℝ)) := by
    intro U V hU hV hUne hVne hlt
    have hUb := hbounds U hU hUne
    have hVb := hbounds V hV hVne
    have hVk : (#V : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.card_le_card hV).trans hBk
    have hUV : (#U : ℝ) ≤ (#V : ℝ) - 1 := by
      have : #U + 1 ≤ #V := hlt
      have : ((#U : ℝ) + 1) ≤ (#V : ℝ) := by exact_mod_cast this
      linarith
    have hmid : (#U : ℝ) * (1 / (k : ℝ)) ≤ (#V : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) ^ 2)) := by
      have h1 : (#U : ℝ) * (1 / (k : ℝ)) ≤ ((#V : ℝ) - 1) * (1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hUV (by positivity)
      have h2 : ((#V : ℝ) - 1) * (1 / (k : ℝ)) ≤ (#V : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) ^ 2)) := by
        rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ hk_pos (sq_pos_of_pos hk_pos)]
        nlinarith
      exact h1.trans h2
    exact lt_trans hUb.2 (lt_of_le_of_lt hmid hVb.1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hx_eq (ne_of_lt (hstrict hT hS hTne hSne hlt))
  · exact absurd hx_eq.symm (ne_of_lt (hstrict hS hT hSne hTne hgt))

end Erdos789
