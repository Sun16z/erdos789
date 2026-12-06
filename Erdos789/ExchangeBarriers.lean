module

public import Erdos789.UpperBound
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exchange and Hitting-Number Barriers for Erdős Problem #789

This module formalizes two unconditional elementary asymptotic disproofs of natural
exchange-based candidates for Erdős Problem #789, building directly on `Erdos789.UpperBound`:

1. **Interval Hitting-Number Tail Bound & Cubic Total Burden** (`topBlock_hittingNumber_gt`,
   `totalHittingBurden_topBlock_ge`):
   For $d = 2q$, $D = \{q^2 - q + 1, \dots, q^2 + q\}$ is admissible, every $1 \le t < q$ and
   $1 \le x \le (q - t)^2$ satisfies $\tau_D(x) > t$, and therefore the total hitting burden
   satisfies
   $$24 \sum_{x=1}^{q^2 - q} (\tau_D(x) - 1) \ge d^3 - 3d^2 + 2d,$$
   asymptotically refuting $\mathcal{T}(P, D) \le d^2$.

2. **Quadratic Single-Exchange Family** (`isMaxAdmissible_parityD`,
   `card_singleExchangeSet_parityD`):
   For every $q \ge 20$, $P = C \cup X$ with $C = 2 \cdot \{q^2 - q + 1, \dots, q^2 + q\}$
   (even) and $X = \{1, 3, \dots, 2L - 1\}$ (odd, $L = \lfloor q^2 / 200 \rfloor$) has
   $D = C \cup \{1\}$ as a **strictly globally maximum** admissible subset of size $d = 2q + 1$,
   while $|X_1| \ge \lfloor q^2 / 200 \rfloor - 1 = \Omega(d^2)$, asymptotically refuting
   $|X_u| = O(d)$ for every constant.
-/

@[expose] public section

open scoped Finset

namespace Erdos789

/-- A finite integer set `B` is admissible if equal non-empty subset sums force equal
cardinalities. -/
def IsAdmissible (B : Finset ℤ) : Prop :=
  ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → #T = #S

/-- `D` is a cardinality-maximum admissible subset of `P`. -/
def IsMaxAdmissible (P D : Finset ℤ) : Prop :=
  D ⊆ P ∧ IsAdmissible D ∧ ∀ B ⊆ P, IsAdmissible B → #B ≤ #D

/-- The single-element exchange set `X_u = {x ∈ P \ D : (D \ {u}) ∪ {x} is admissible}`. -/
noncomputable def singleExchangeSet (P D : Finset ℤ) (u : ℤ) : Finset ℤ := by
  classical
  exact (P \ D).filter (fun x ↦ IsAdmissible (insert x (D.erase u)))

/-- The hitting number `τ_D(x) = min { |R| : R ⊆ D, (D \ R) ∪ {x} is admissible }`. -/
noncomputable def hittingNumber (D : Finset ℤ) (x : ℤ) : ℕ :=
  sInf { t : ℕ | ∃ R ⊆ D, #R = t ∧ IsAdmissible (insert x (D \ R)) }

/-- The extremal top interval `D_q = {q^2 - q + 1, ..., q^2 + q}` of cardinality `2q`. -/
def topBlock (q : ℕ) : Finset ℤ :=
  Finset.Icc ((q : ℤ) ^ 2 - q + 1) ((q : ℤ) ^ 2 + q)

lemma card_topBlock (q : ℕ) : #(topBlock q) = 2 * q := by
  rw [topBlock, Int.card_Icc]
  have h : ((q : ℤ) ^ 2 + q + 1 - ((q : ℤ) ^ 2 - q + 1)) = ((2 * q : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, Int.toNat_natCast]

/-! ### Sum bounds for subsets of an integer interval -/

private lemma orderEmb_ge_add (S : Finset ℤ) (L : ℤ) (hL : ∀ a ∈ S, L ≤ a) (i : Fin #S) :
    L + (i.1 : ℤ) ≤ S.orderEmbOfFin rfl i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    simpa using hL _ (S.orderEmbOfFin_mem rfl ⟨0, hk⟩)
  | succ k ih =>
    have hlt : S.orderEmbOfFin rfl ⟨k, by omega⟩ < S.orderEmbOfFin rfl ⟨k + 1, hk⟩ :=
      (S.orderEmbOfFin rfl).strictMono (show (⟨k, by omega⟩ : Fin #S) < ⟨k + 1, hk⟩ from by
        change k < k + 1; omega)
    have hprev := ih (by omega)
    push_cast
    linarith

private lemma orderEmb_le_sub (S : Finset ℤ) (U : ℤ) (hU : ∀ a ∈ S, a ≤ U) (i : Fin #S) :
    S.orderEmbOfFin rfl i ≤ U - ((#S - 1 - i.1 : ℕ) : ℤ) := by
  suffices ∀ d k (hk : k < #S), #S - 1 - k = d →
      S.orderEmbOfFin rfl ⟨k, hk⟩ ≤ U - (d : ℤ) by
    exact this (#S - 1 - i.1) i.1 i.2 rfl
  intro d
  induction d with
  | zero =>
    intro k hk _
    have htop := hU _ (S.orderEmbOfFin_mem rfl ⟨k, hk⟩)
    simpa using htop
  | succ d ih =>
    intro k hk hd
    have hk1 : k + 1 < #S := by omega
    have hlt : S.orderEmbOfFin rfl ⟨k, hk⟩ < S.orderEmbOfFin rfl ⟨k + 1, hk1⟩ :=
      (S.orderEmbOfFin rfl).strictMono (show (⟨k, hk⟩ : Fin #S) < ⟨k + 1, hk1⟩ from by
        change k < k + 1; omega)
    have hnext := ih (k + 1) hk1 (by omega)
    push_cast
    linarith

private lemma two_mul_sum_fin (r : ℕ) :
    2 * ∑ i : Fin r, (i.1 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma two_mul_sum_fin_rev (r : ℕ) :
    2 * ∑ i : Fin r, ((r - 1 - i.1 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
  have h : ∑ i : Fin r, ((r - 1 - i.1 : ℕ) : ℤ) = ∑ i : Fin r, (i.1 : ℤ) := by
    refine Finset.sum_bij (fun i _ ↦ (⟨r - 1 - i.1, by omega⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro i₁ _ i₂ _ heq
      ext
      have hval : r - 1 - i₁.1 = r - 1 - i₂.1 := congrArg Fin.val heq
      omega
    · intro j _
      refine ⟨⟨r - 1 - j.1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp
      omega
  rw [h, two_mul_sum_fin]

private lemma sum_eq_sum_orderEmb (S : Finset ℤ) :
    ∑ a ∈ S, a = ∑ i : Fin #S, S.orderEmbOfFin rfl i := by
  have h1 : (Finset.univ.image (S.orderEmbOfFin rfl)) = S := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp (Finset.range_orderEmbOfFin S rfl) a
  conv_lhs => rw [← h1]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ (S.orderEmbOfFin rfl).injective h)]

private lemma two_mul_sum_ge_of_subset_Icc {S : Finset ℤ} {L U : ℤ}
    (hS : S ⊆ Finset.Icc L U) :
    2 * (#S : ℤ) * L + (#S : ℤ) * ((#S : ℤ) - 1) ≤ 2 * ∑ a ∈ S, a := by
  rw [sum_eq_sum_orderEmb]
  have hL : ∀ a ∈ S, L ≤ a := fun a ha ↦ (Finset.mem_Icc.mp (hS ha)).1
  have h1 : ∑ i : Fin #S, (L + (i.1 : ℤ)) ≤ ∑ i : Fin #S, S.orderEmbOfFin rfl i :=
    Finset.sum_le_sum fun i _ ↦ orderEmb_ge_add S L hL i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have h2 := two_mul_sum_fin #S
  linarith

private lemma two_mul_sum_le_of_subset_Icc {S : Finset ℤ} {L U : ℤ}
    (hS : S ⊆ Finset.Icc L U) :
    2 * ∑ a ∈ S, a ≤ 2 * (#S : ℤ) * U - (#S : ℤ) * ((#S : ℤ) - 1) := by
  rw [sum_eq_sum_orderEmb]
  have hU : ∀ a ∈ S, a ≤ U := fun a ha ↦ (Finset.mem_Icc.mp (hS ha)).2
  have h1 : ∑ i : Fin #S, S.orderEmbOfFin rfl i ≤
      ∑ i : Fin #S, (U - ((#S - 1 - i.1 : ℕ) : ℤ)) :=
    Finset.sum_le_sum fun i _ ↦ orderEmb_le_sub S U hU i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have h2 := two_mul_sum_fin_rev #S
  linarith

private lemma sq_sub_nonneg_int (q : ℕ) : (0 : ℤ) ≤ (q : ℤ) ^ 2 - q := by
  cases q with
  | zero => simp
  | succ q' =>
    push_cast
    nlinarith

/-- The top block `topBlock q = {q^2 - q + 1, ..., q^2 + q}` is admissible for every `q : ℕ`. -/
theorem isAdmissible_topBlock (q : ℕ) : IsAdmissible (topBlock q) := by
  intro T hT S hS _ _ hsum
  by_contra hne
  have hpos : ∀ a ∈ topBlock q, (1 : ℤ) ≤ a := fun a ha ↦ by
    have h1 := (Finset.mem_Icc.mp ha).1
    linarith [sq_sub_nonneg_int q]
  have hlt_abs : ∀ {A B : Finset ℤ}, A ⊆ topBlock q → B ⊆ topBlock q → #A < #B →
      ∑ a ∈ A, a < ∑ b ∈ B, b := by
    intro A B hA hB hcard
    obtain ⟨B', hB'B, hB'card⟩ := Finset.exists_subset_card_eq (show #A + 1 ≤ #B by omega)
    have hB' : B' ⊆ topBlock q := hB'B.trans hB
    have hsumB' : ∑ b ∈ B', b ≤ ∑ b ∈ B, b :=
      Finset.sum_le_sum_of_subset_of_nonneg hB'B fun b hb _ ↦ le_trans (by norm_num) (hpos b (hB hb))
    have hup := two_mul_sum_le_of_subset_Icc hA
    have hlo := two_mul_sum_ge_of_subset_Icc hB'
    rw [hB'card] at hlo
    push_cast at hlo
    set r : ℤ := (#A : ℤ)
    have hgap : (0 : ℤ) < 2 * (r - q) ^ 2 + 2 * (r - q) + 2 := by
      nlinarith [sq_nonneg (r - q), sq_nonneg (r - q + 1)]
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hsum (ne_of_lt (hlt_abs hT hS hlt))
  · exact absurd hsum.symm (ne_of_lt (hlt_abs hS hT hgt))

/-! ### Part 1: Interval Tail Bound and Cubic Total Hitting Burden -/

/-- Pigeonhole overlap lemma: if `D' ⊆ topBlock q`, `1 ≤ r ≤ #D'`, `x ≥ 1`, and
`r * (2q - r) + x + 1 < 2 * (r * (#D' - r) + 1)`, then there exist `r`-subsets `S, T ⊆ D'`
with `∑ S = ∑ T + x`. -/
private lemma exists_layer_shift_collision (q : ℕ) (D' : Finset ℤ) (hD' : D' ⊆ topBlock q)
    (r : ℕ) (hrm : r ≤ #D') (x : ℤ) (hx1 : 1 ≤ x)
    (hpig : (r : ℤ) * (2 * (q : ℤ) - r) + x + 1 < 2 * ((r : ℤ) * ((#D' - r : ℕ) : ℤ) + 1)) :
    ∃ S ⊆ D', ∃ T ⊆ D', #S = r ∧ #T = r ∧ ∑ a ∈ S, a = (∑ b ∈ T, b) + x := by
  set L : ℤ := (q : ℤ) ^ 2 - q + 1
  set U : ℤ := (q : ℤ) ^ 2 + q
  set lowB : ℤ := (r : ℤ) * L + ((r : ℤ) * ((r : ℤ) - 1)) / 2
  set highB : ℤ := (r : ℤ) * U - ((r : ℤ) * ((r : ℤ) - 1)) / 2
  have heven : (2 : ℤ) ∣ (r : ℤ) * ((r : ℤ) - 1) := by
    rcases Int.even_or_odd (r : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (r - 1), by rw [hk]; ring⟩
    · exact ⟨r * k, by rw [hk]; ring⟩
  have htwo_div : 2 * (((r : ℤ) * ((r : ℤ) - 1)) / 2) = (r : ℤ) * ((r : ℤ) - 1) :=
    Int.mul_ediv_cancel' heven
  have hsub1 : layerSums D' r ⊆ Finset.Icc lowB (highB + x) := by
    intro s hs
    rw [layerSums, Finset.mem_image] at hs
    rcases hs with ⟨S, hS, rfl⟩
    rw [Finset.mem_powersetCard] at hS
    have hSI : S ⊆ Finset.Icc L U := hS.1.trans hD'
    have hlo := two_mul_sum_ge_of_subset_Icc hSI
    have hup := two_mul_sum_le_of_subset_Icc hSI
    rw [hS.2] at hlo hup
    rw [Finset.mem_Icc]
    constructor <;> linarith
  have hsub2 : (layerSums D' r).image (· + x) ⊆ Finset.Icc lowB (highB + x) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨s₀, hs₀, rfl⟩
    rw [layerSums, Finset.mem_image] at hs₀
    rcases hs₀ with ⟨S, hS, rfl⟩
    rw [Finset.mem_powersetCard] at hS
    have hSI : S ⊆ Finset.Icc L U := hS.1.trans hD'
    have hlo := two_mul_sum_ge_of_subset_Icc hSI
    have hup := two_mul_sum_le_of_subset_Icc hSI
    rw [hS.2] at hlo hup
    rw [Finset.mem_Icc]
    constructor <;> linarith
  have hcard_box : (#(Finset.Icc lowB (highB + x)) : ℤ) = (r : ℤ) * (2 * (q : ℤ) - r) + x + 1 := by
    rw [Int.card_Icc]
    have hspan : highB + x + 1 - lowB = (r : ℤ) * (2 * (q : ℤ) - r) + x + 1 := by
      have : 2 * (highB + x + 1 - lowB) = 2 * ((r : ℤ) * (2 * (q : ℤ) - r) + x + 1) := by
        dsimp only [highB, lowB, U, L]
        linarith
      linarith
    rw [hspan, Int.toNat_of_nonneg]
    have hr2q : (r : ℤ) ≤ 2 * (q : ℤ) := by
      have h1 : #D' ≤ 2 * q := by
        calc #D' ≤ #(topBlock q) := Finset.card_le_card hD'
          _ = 2 * q := card_topBlock q
      omega
    have hnonneg : (0 : ℤ) ≤ (r : ℤ) * (2 * (q : ℤ) - r) :=
      mul_nonneg (Nat.cast_nonneg r) (by linarith)
    linarith
  have hnot_disj : ¬ Disjoint (layerSums D' r) ((layerSums D' r).image (· + x)) := by
    intro hdisj
    have hcard_u : #(layerSums D' r ∪ (layerSums D' r).image (· + x)) ≤
        #(Finset.Icc lowB (highB + x)) :=
      Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective x)] at hcard_u
    have hgeZ : ((r : ℤ) * ((#D' - r : ℕ) : ℤ) + 1) ≤ (#(layerSums D' r) : ℤ) := by
      exact_mod_cast card_layerSums_ge D' r hrm
    have hcuZ : (#(layerSums D' r) : ℤ) + (#(layerSums D' r) : ℤ) ≤
        (#(Finset.Icc lowB (highB + x)) : ℤ) := by exact_mod_cast hcard_u
    linarith
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨s, hs1, hs2⟩
  rcases Finset.mem_image.mp hs2 with ⟨s₀, hs₀, rfl⟩
  rw [layerSums, Finset.mem_image] at hs1 hs₀
  rcases hs1 with ⟨S, hS, hSsum⟩
  rcases hs₀ with ⟨T, hT, hTsum⟩
  rw [Finset.mem_powersetCard] at hS hT
  exact ⟨S, hS.1, T, hT.1, hS.2, hT.2, by rw [hSsum, hTsum]⟩

/-- Pigeonhole collision lemma: if `D' ⊆ topBlock q`, `1 ≤ r ≤ #D'`, `x ≥ 1`, `x ∉ D'`, and
`r * (2q - r) + x + 1 < 2 * (r * (#D' - r) + 1)`, then `insert x D'` is NOT admissible. -/
theorem interval_pigeonhole_collision (q : ℕ) (D' : Finset ℤ) (hD' : D' ⊆ topBlock q)
    (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ #D') (x : ℤ) (hx1 : 1 ≤ x) (hxD' : x ∉ D')
    (hpig : (r : ℤ) * (2 * (q : ℤ) - r) + x + 1 < 2 * ((r : ℤ) * ((#D' - r : ℕ) : ℤ) + 1)) :
    ¬ IsAdmissible (insert x D') := by
  intro hadm
  obtain ⟨S, hSsub, T, hTsub, hScard, hTcard, hsum⟩ :=
    exists_layer_shift_collision q D' hD' r hrm x hx1 hpig
  have hxT : x ∉ T := fun h ↦ hxD' (hTsub h)
  have hcard_eq := hadm (insert x T) (Finset.insert_subset_insert x hTsub)
    S (hSsub.trans (Finset.subset_insert x D'))
    (Finset.card_pos.mp (by omega)) (Finset.insert_nonempty x T)
    (by rw [Finset.sum_insert hxT, add_comm, hsum])
  rw [Finset.card_insert_of_notMem hxT, hTcard, hScard] at hcard_eq
  omega

/-- Interval tail bound: for `1 ≤ t < q` and `1 ≤ x ≤ (q - t)^2`, `τ_{topBlock q}(x) > t`. -/
theorem topBlock_hittingNumber_gt (q t : ℕ) (ht1 : 1 ≤ t) (htq : t < q)
    (x : ℤ) (hx1 : 1 ≤ x) (hx_le : x ≤ ((q - t : ℕ) : ℤ) ^ 2) :
    t < hittingNumber (topBlock q) x := by
  have hne : { k : ℕ | ∃ R ⊆ topBlock q, #R = k ∧ IsAdmissible (insert x (topBlock q \ R)) }.Nonempty := by
    refine ⟨#(topBlock q), topBlock q, Finset.Subset.rfl, rfl, ?_⟩
    rw [Finset.sdiff_self]
    intro T hT S hS hSne hTne _
    have hT1 : T = {x} := (Finset.subset_singleton_iff.mp hT).resolve_left hTne.ne_empty
    have hS1 : S = {x} := (Finset.subset_singleton_iff.mp hS).resolve_left hSne.ne_empty
    rw [hT1, hS1]
  have hge : t + 1 ≤ hittingNumber (topBlock q) x := by
    refine le_csInf hne ?_
    rintro k ⟨R, hRD, rfl, hadm⟩
    by_contra hlt
    push Not at hlt
    have hRle : #R ≤ t := by omega
    set D' := topBlock q \ R
    have hD'sub : D' ⊆ topBlock q := Finset.sdiff_subset
    have hD'card : 2 * q - t ≤ #D' := by
      have h1 : #D' = #(topBlock q) - #R := Finset.card_sdiff_of_subset hRD
      rw [card_topBlock] at h1
      omega
    have hx_not_top : x ∉ topBlock q := by
      rw [topBlock, Finset.mem_Icc]
      intro hmem
      have hqt : ((q - t : ℕ) : ℤ) = (q : ℤ) - t := by omega
      rw [hqt] at hx_le
      have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht1
      have hqZ : (t : ℤ) < q := by exact_mod_cast htq
      nlinarith
    have hxD' : x ∉ D' := fun h ↦ hx_not_top (hD'sub h)
    have hrm : q - t ≤ #D' := by omega
    have hsub_ge : (q : ℤ) ≤ ((#D' - (q - t) : ℕ) : ℤ) := by omega
    have hqtZ : ((q - t : ℕ) : ℤ) = (q : ℤ) - t := by omega
    have hpig : ((q - t : ℕ) : ℤ) * (2 * (q : ℤ) - ((q - t : ℕ) : ℤ)) + x + 1 <
        2 * (((q - t : ℕ) : ℤ) * ((#D' - (q - t) : ℕ) : ℤ) + 1) := by
      have hmul : ((q - t : ℕ) : ℤ) * (q : ℤ) ≤ ((q - t : ℕ) : ℤ) * ((#D' - (q - t) : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_left hsub_ge (Nat.cast_nonneg _)
      rw [hqtZ] at hx_le hmul ⊢
      nlinarith
    exact interval_pigeonhole_collision q D' hD'sub (q - t) (by omega) hrm x hx1 hxD' hpig hadm
  omega

private lemma six_mul_sum_sq (n : ℕ) :
    6 * ∑ s ∈ Finset.Icc 1 n, (s : ℤ) ^ 2 = (n : ℤ) * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    push_cast
    ring

/-- Cubic lower bound on the total hitting burden for `D_q = topBlock q` (`d = 2q`):
`24 * ∑_{x=1}^{q^2 - q} (τ_{D_q}(x) - 1) ≥ d^3 - 3d^2 + 2d`.
This asymptotically refutes `T(P, D) ≤ d^2`. -/
theorem totalHittingBurden_topBlock_ge (q : ℕ) (hq : 1 ≤ q) :
    (2 * (q : ℤ)) ^ 3 - 3 * (2 * (q : ℤ)) ^ 2 + 2 * (2 * (q : ℤ)) ≤
      24 * ∑ x ∈ Finset.Icc (1 : ℤ) ((q : ℤ) ^ 2 - q),
        ((hittingNumber (topBlock q) x : ℤ) - 1) := by
  set ext := Finset.Icc (1 : ℤ) ((q : ℤ) ^ 2 - q)
  have hpoint : ∀ x ∈ ext,
      (#((Finset.Icc 1 (q - 1)).filter (fun t ↦ t < hittingNumber (topBlock q) x)) : ℤ) ≤
        (hittingNumber (topBlock q) x : ℤ) - 1 := by
    intro x hx_ext
    have hsub : (Finset.Icc 1 (q - 1)).filter (fun t ↦ t < hittingNumber (topBlock q) x) ⊆
        Finset.Icc 1 (hittingNumber (topBlock q) x - 1) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      rw [Finset.mem_Icc]
      omega
    have hcard : #((Finset.Icc 1 (q - 1)).filter (fun t ↦ t < hittingNumber (topBlock q) x)) ≤
        #(Finset.Icc 1 (hittingNumber (topBlock q) x - 1)) := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    by_cases h0 : hittingNumber (topBlock q) x = 0
    · exfalso
      have hx := Finset.mem_Icc.mp hx_ext
      have hq2 : 2 ≤ q := by
        have h1 : (1 : ℤ) ≤ (q : ℤ) ^ 2 - q := le_trans hx.1 hx.2
        nlinarith
      have hne0 : { k : ℕ | ∃ R ⊆ topBlock q, #R = k ∧ IsAdmissible (insert x (topBlock q \ R)) }.Nonempty := by
        refine ⟨#(topBlock q), topBlock q, Finset.Subset.rfl, rfl, ?_⟩
        rw [Finset.sdiff_self]
        intro T hT S hS hSne hTne _
        rw [(Finset.subset_singleton_iff.mp hT).resolve_left hTne.ne_empty,
            (Finset.subset_singleton_iff.mp hS).resolve_left hSne.ne_empty]
      have hmem0 := Nat.sInf_mem hne0
      change ∃ R ⊆ topBlock q, #R = hittingNumber (topBlock q) x ∧
        IsAdmissible (insert x (topBlock q \ R)) at hmem0
      rcases hmem0 with ⟨R, _, hR0, hadm0⟩
      rw [h0, Finset.card_eq_zero] at hR0
      rw [hR0, Finset.sdiff_empty] at hadm0
      have hx_not : x ∉ topBlock q := by
        rw [topBlock, Finset.mem_Icc]; intro hm; linarith
      have hpig : (q : ℤ) * (2 * (q : ℤ) - q) + x + 1 <
          2 * ((q : ℤ) * ((#(topBlock q) - q : ℕ) : ℤ) + 1) := by
        rw [card_topBlock]
        have hsub' : ((2 * q - q : ℕ) : ℤ) = (q : ℤ) := by omega
        rw [hsub']
        nlinarith [hx.2]
      exact interval_pigeonhole_collision q (topBlock q) Finset.Subset.rfl q (by omega)
        (by rw [card_topBlock]; omega) x hx.1 hx_not hpig hadm0
    · omega
  have hsum_ge :
      ∑ t ∈ Finset.Icc 1 (q - 1), (((q - t : ℕ) : ℤ) ^ 2) ≤
        ∑ x ∈ ext, ((hittingNumber (topBlock q) x : ℤ) - 1) := by
    calc
      ∑ t ∈ Finset.Icc 1 (q - 1), (((q - t : ℕ) : ℤ) ^ 2)
          ≤ ∑ t ∈ Finset.Icc 1 (q - 1),
              (#(ext.filter (fun x ↦ t < hittingNumber (topBlock q) x)) : ℤ) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rw [Finset.mem_Icc] at ht
            have hsub : Finset.Icc (1 : ℤ) (((q - t : ℕ) : ℤ) ^ 2) ⊆
                ext.filter (fun x ↦ t < hittingNumber (topBlock q) x) := by
              intro x hx
              rw [Finset.mem_Icc] at hx
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_Icc.mpr ⟨hx.1, ?_⟩,
                topBlock_hittingNumber_gt q t ht.1 (by omega) x hx.1 hx.2⟩
              have hqt : ((q - t : ℕ) : ℤ) = (q : ℤ) - t := by omega
              rw [hqt] at hx
              have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht.1
              have hqZ : (t : ℤ) < q := by omega
              nlinarith
            have hcard := Finset.card_le_card hsub
            rw [Int.card_Icc] at hcard
            have h1 : (((q - t : ℕ) : ℤ) ^ 2 + 1 - 1) = (((q - t) ^ 2 : ℕ) : ℤ) := by
              push_cast; ring
            rw [h1, Int.toNat_natCast] at hcard
            exact_mod_cast hcard
      _ = ∑ x ∈ ext,
            (#((Finset.Icc 1 (q - 1)).filter (fun t ↦ t < hittingNumber (topBlock q) x)) : ℤ) := by
            simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            exact Finset.sum_comm
      _ ≤ ∑ x ∈ ext, ((hittingNumber (topBlock q) x : ℤ) - 1) := Finset.sum_le_sum hpoint
  have hrev : ∑ t ∈ Finset.Icc 1 (q - 1), (((q - t : ℕ) : ℤ) ^ 2) =
      ∑ s ∈ Finset.Icc 1 (q - 1), (s : ℤ) ^ 2 := by
    refine Finset.sum_bij (fun t _ ↦ q - t) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Icc] at ht₁ ht₂; omega
    · intro s hs; rw [Finset.mem_Icc] at hs; exact ⟨q - s, Finset.mem_Icc.mpr (by omega), by omega⟩
  rw [hrev] at hsum_ge
  have hsq := six_mul_sum_sq (q - 1)
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  rw [hq1] at hsq
  linarith

/-! ### Part 2: Quadratic Single-Exchange Family (`|X_u| = Ω(d^2)`) -/

/-- Even scaled copy of `topBlock q`: `2 * {q^2 - q + 1, ..., q^2 + q}` of size `2q`. -/
def evenC (q : ℕ) : Finset ℤ :=
  (topBlock q).image (fun a ↦ 2 * a)

/-- First `L` positive odd integers `{1, 3, ..., 2L - 1}`. -/
def oddX (L : ℕ) : Finset ℤ :=
  (Finset.range L).image (fun i : ℕ ↦ 2 * (i : ℤ) + 1)

/-- The parity construction `P = evenC q ∪ oddX L`. -/
def parityP (q L : ℕ) : Finset ℤ :=
  evenC q ∪ oddX L

/-- The globally maximum admissible subset `D = insert 1 (evenC q)` of size `2q + 1`. -/
def parityD (q : ℕ) : Finset ℤ :=
  insert (1 : ℤ) (evenC q)

lemma card_evenC (q : ℕ) : #(evenC q) = 2 * q := by
  rw [evenC, Finset.card_image_of_injective _ (fun a b h ↦ by linarith), card_topBlock]

lemma card_oddX (L : ℕ) : #(oddX L) = L := by
  rw [oddX, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

lemma even_of_mem_evenC {q : ℕ} {a : ℤ} (ha : a ∈ evenC q) : a % 2 = 0 := by
  rcases Finset.mem_image.mp ha with ⟨c, _, rfl⟩
  omega

lemma odd_of_mem_oddX {L : ℕ} {a : ℤ} (ha : a ∈ oddX L) : a % 2 = 1 := by
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  omega

lemma pos_of_mem_evenC {q : ℕ} {a : ℤ} (ha : a ∈ evenC q) : 0 < a := by
  rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
  rw [topBlock, Finset.mem_Icc] at hc
  linarith [sq_sub_nonneg_int q]

lemma disjoint_evenC_oddX (q L : ℕ) : Disjoint (evenC q) (oddX L) := by
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  have h1 := even_of_mem_evenC ha1
  have h2 := odd_of_mem_oddX ha2
  omega

lemma card_parityD (q : ℕ) : #(parityD q) = 2 * q + 1 := by
  have h1 : (1 : ℤ) ∉ evenC q := fun h ↦ by have := even_of_mem_evenC h; omega
  rw [parityD, Finset.card_insert_of_notMem h1, card_evenC]

/-- Scaling by 2 preserves admissibility, so `evenC q` is admissible. -/
lemma isAdmissible_evenC (q : ℕ) : IsAdmissible (evenC q) := by
  intro T hT S hS hSne hTne hsum
  let T' := T.image (· / 2)
  let S' := S.image (· / 2)
  have hT'sub : T' ⊆ topBlock q := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (hT ha) with ⟨b, hb, rfl⟩
    simpa using hb
  have hS'sub : S' ⊆ topBlock q := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (hS ha) with ⟨b, hb, rfl⟩
    simpa using hb
  have hT_inj : Set.InjOn (fun a : ℤ ↦ a / 2) T := by
    intro a₁ ha₁ a₂ ha₂ h
    have e1 := even_of_mem_evenC (hT ha₁)
    have e2 := even_of_mem_evenC (hT ha₂)
    have hdiv : a₁ / 2 = a₂ / 2 := h
    omega
  have hS_inj : Set.InjOn (fun a : ℤ ↦ a / 2) S := by
    intro a₁ ha₁ a₂ ha₂ h
    have e1 := even_of_mem_evenC (hS ha₁)
    have e2 := even_of_mem_evenC (hS ha₂)
    have hdiv : a₁ / 2 = a₂ / 2 := h
    omega
  have hT'card : #T' = #T := Finset.card_image_of_injOn hT_inj
  have hS'card : #S' = #S := Finset.card_image_of_injOn hS_inj
  have hT'sum : 2 * ∑ c ∈ T', c = ∑ a ∈ T, a := by
    rw [Finset.sum_image hT_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have e := even_of_mem_evenC (hT ha)
    omega
  have hS'sum : 2 * ∑ c ∈ S', c = ∑ a ∈ S, a := by
    rw [Finset.sum_image hS_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have e := even_of_mem_evenC (hS ha)
    omega
  have heq' : ∑ c ∈ T', c = ∑ c ∈ S', c := by linarith
  have hcard' := isAdmissible_topBlock q T' hT'sub S' hS'sub (hSne.image _) (hTne.image _) heq'
  omega

/-- Parity lemma: inserting ANY odd integer `x` into `evenC q` preserves admissibility. -/
theorem isAdmissible_insert_odd_evenC (q : ℕ) (x : ℤ) (hodd : x % 2 = 1) :
    IsAdmissible (insert x (evenC q)) := by
  intro T hT S hS _ _ hsum
  have hsum_mod : ∀ U ⊆ insert x (evenC q), (∑ a ∈ U, a) % 2 = if x ∈ U then 1 else 0 := by
    intro U hU
    have hev : (∑ a ∈ U.erase x, a) % 2 = 0 := by
      have hsub : U.erase x ⊆ evenC q := fun a ha ↦ by
        rcases Finset.mem_insert.mp (hU (Finset.mem_of_mem_erase ha)) with rfl | hmem
        · exact absurd (Finset.ne_of_mem_erase ha) (by simp)
        · exact hmem
      have h2 : (2 : ℤ) ∣ ∑ a ∈ U.erase x, a :=
        Finset.dvd_sum fun a ha ↦ Int.dvd_of_emod_eq_zero (even_of_mem_evenC (hsub ha))
      exact Int.emod_eq_zero_of_dvd h2
    by_cases hxU : x ∈ U
    · simp only [hxU, ↓reduceIte]
      have hadd := Finset.add_sum_erase U (fun a ↦ a) hxU
      omega
    · simp only [hxU, ↓reduceIte]
      rw [Finset.erase_eq_of_notMem hxU] at hev
      exact hev
  have hiff : x ∈ T ↔ x ∈ S := by
    have h1 := hsum_mod T hT
    have h2 := hsum_mod S hS
    rw [hsum] at h1
    by_cases hxt : x ∈ T <;> by_cases hxs : x ∈ S <;> simp [hxt, hxs] at h1 h2 ⊢ <;> omega
  set T' := T.erase x
  set S' := S.erase x
  have hT'sub : T' ⊆ evenC q := fun a ha ↦ by
    rcases Finset.mem_insert.mp (hT (Finset.mem_of_mem_erase ha)) with rfl | hmem
    · exact absurd (Finset.ne_of_mem_erase ha) (by simp)
    · exact hmem
  have hS'sub : S' ⊆ evenC q := fun a ha ↦ by
    rcases Finset.mem_insert.mp (hS (Finset.mem_of_mem_erase ha)) with rfl | hmem
    · exact absurd (Finset.ne_of_mem_erase ha) (by simp)
    · exact hmem
  have hsum' : ∑ a ∈ T', a = ∑ b ∈ S', b := by
    by_cases hxt : x ∈ T
    · have hxs : x ∈ S := hiff.mp hxt
      have h1 := Finset.add_sum_erase T (fun a ↦ a) hxt
      have h2 := Finset.add_sum_erase S (fun a ↦ a) hxs
      linarith
    · have hxs : x ∉ S := fun h ↦ hxt (hiff.mpr h)
      simpa [T', S', Finset.erase_eq_of_notMem hxt, Finset.erase_eq_of_notMem hxs] using hsum
  have hcard' : #T' = #S' := by
    by_cases hT'ne : T'.Nonempty
    · have hS'ne : S'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hsum'
        have hpos : 0 < ∑ a ∈ T', a :=
          Finset.sum_pos (fun a ha ↦ pos_of_mem_evenC (hT'sub ha)) hT'ne
        linarith
      exact isAdmissible_evenC q T' hT'sub S' hS'sub hS'ne hT'ne hsum'
    · rw [Finset.not_nonempty_iff_eq_empty] at hT'ne
      have hS'e : S' = ∅ := by
        by_contra hne
        have hS'ne : S'.Nonempty := Finset.ne_empty_iff_nonempty.mp hne
        rw [hT'ne, Finset.sum_empty] at hsum'
        have hpos : 0 < ∑ b ∈ S', b :=
          Finset.sum_pos (fun b hb ↦ pos_of_mem_evenC (hS'sub hb)) hS'ne
        linarith
      rw [hT'ne, hS'e]
  by_cases hxt : x ∈ T
  · have hxs : x ∈ S := hiff.mp hxt
    have h1 : #T' + 1 = #T := Finset.card_erase_add_one hxt
    have h2 : #S' + 1 = #S := Finset.card_erase_add_one hxs
    omega
  · have hxs : x ∉ S := fun h ↦ hxt (hiff.mpr h)
    simpa [T', S', Finset.erase_eq_of_notMem hxt, Finset.erase_eq_of_notMem hxs] using hcard'

/-- If `B_C ⊆ evenC q` has size `4 * #B_C ≥ 7 * q` (`q ≥ 20`) and `x₁ ≠ x₂` are odd with
`2 ≤ x₁ + x₂ ≤ q^2 / 2`, then `insert x₁ (insert x₂ B_C)` is NOT admissible. -/
private lemma not_isAdmissible_evenC_two_odds (q : ℕ) (hq : 20 ≤ q)
    (B_C : Finset ℤ) (hBC : B_C ⊆ evenC q) (ha : 7 * q ≤ 4 * #B_C)
    (x₁ x₂ : ℤ) (hx1 : x₁ % 2 = 1) (hx2 : x₂ % 2 = 1) (hne : x₁ ≠ x₂)
    (hsum_pos : 2 ≤ x₁ + x₂) (hsum_le : x₁ + x₂ ≤ (q : ℤ) ^ 2 / 2) :
    ¬ IsAdmissible (insert x₁ (insert x₂ B_C)) := by
  intro hadm
  set y : ℤ := (x₁ + x₂) / 2
  have h2y : 2 * y = x₁ + x₂ := by omega
  have hy1 : 1 ≤ y := by omega
  have hy_le : 4 * y ≤ (q : ℤ) ^ 2 := by omega
  let D' : Finset ℤ := B_C.image (· / 2)
  have hD'sub : D' ⊆ topBlock q := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨a, ha', rfl⟩
    rcases Finset.mem_image.mp (hBC ha') with ⟨b, hb, rfl⟩
    simpa using hb
  have hinj : Set.InjOn (fun a : ℤ ↦ a / 2) B_C := by
    intro a₁ ha₁ a₂ ha₂ h
    have e1 := even_of_mem_evenC (hBC ha₁)
    have e2 := even_of_mem_evenC (hBC ha₂)
    have hdiv : a₁ / 2 = a₂ / 2 := h
    omega
  have hD'card : #D' = #B_C := Finset.card_image_of_injOn hinj
  set r : ℕ := q / 2
  have hr1 : 1 ≤ r := by omega
  have hrm : r ≤ #D' := by omega
  have hpig : (r : ℤ) * (2 * (q : ℤ) - r) + y + 1 < 2 * ((r : ℤ) * ((#D' - r : ℕ) : ℤ) + 1) := by
    have hr_lo : (q : ℤ) - 1 ≤ 2 * (r : ℤ) := by omega
    have hr_hi : 2 * (r : ℤ) ≤ (q : ℤ) := by omega
    have haZ : 7 * (q : ℤ) ≤ 4 * (#D' : ℤ) := by exact_mod_cast (hD'card ▸ ha)
    have hsub : ((#D' - r : ℕ) : ℤ) = (#D' : ℤ) - r := by omega
    rw [hsub]
    have hqZ : (20 : ℤ) ≤ q := by exact_mod_cast hq
    nlinarith
  obtain ⟨S', hS'sub, T', hT'sub, hS'card, hT'card, hS'sum⟩ :=
    exists_layer_shift_collision q D' hD'sub r hrm y hy1 hpig
  let S : Finset ℤ := S'.image (fun c ↦ 2 * c)
  let T : Finset ℤ := T'.image (fun c ↦ 2 * c)
  have hmul2_inj : Function.Injective (fun c : ℤ ↦ 2 * c) := fun a b h ↦ by linarith
  have hSsub_BC : S ⊆ B_C := by
    intro a ha'
    rcases Finset.mem_image.mp ha' with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp (hS'sub hc) with ⟨b, hb, rfl⟩
    have eb := even_of_mem_evenC (hBC hb)
    have : 2 * (b / 2) = b := by omega
    rwa [this]
  have hTsub_BC : T ⊆ B_C := by
    intro a ha'
    rcases Finset.mem_image.mp ha' with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp (hT'sub hc) with ⟨b, hb, rfl⟩
    have eb := even_of_mem_evenC (hBC hb)
    have : 2 * (b / 2) = b := by omega
    rwa [this]
  have hx1_not_T : x₁ ∉ T := fun h ↦ by have := even_of_mem_evenC (hBC (hTsub_BC h)); omega
  have hx2_not_T : x₂ ∉ T := fun h ↦ by have := even_of_mem_evenC (hBC (hTsub_BC h)); omega
  have hS_sum : ∑ a ∈ S, a = 2 * (∑ c ∈ T', c) + 2 * y := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hmul2_inj h), ← Finset.mul_sum, hS'sum]
    ring
  have hT_sum : ∑ a ∈ T, a = 2 * (∑ c ∈ T', c) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hmul2_inj h), ← Finset.mul_sum]
  have hbig_sum : ∑ a ∈ insert x₁ (insert x₂ T), a = ∑ b ∈ S, b := by
    rw [Finset.sum_insert (by simp [hne, hx1_not_T]), Finset.sum_insert hx2_not_T, hT_sum, hS_sum]
    linarith
  have hbig_sub : insert x₁ (insert x₂ T) ⊆ insert x₁ (insert x₂ B_C) :=
    Finset.insert_subset_insert x₁ (Finset.insert_subset_insert x₂ hTsub_BC)
  have hS_sub : S ⊆ insert x₁ (insert x₂ B_C) :=
    hSsub_BC.trans ((Finset.subset_insert x₂ B_C).trans (Finset.subset_insert x₁ _))
  have hScard : #S = r := by rw [Finset.card_image_of_injective _ hmul2_inj, hS'card]
  have hTcard : #T = r := by rw [Finset.card_image_of_injective _ hmul2_inj, hT'card]
  have hcard_eq := hadm (insert x₁ (insert x₂ T)) hbig_sub S hS_sub
    (Finset.card_pos.mp (by omega)) (Finset.insert_nonempty _ _) hbig_sum
  rw [Finset.card_insert_of_notMem (by simp [hne, hx1_not_T]),
    Finset.card_insert_of_notMem hx2_not_T, hTcard, hScard] at hcard_eq
  omega

/-- Global maximality theorem: for every `q ≥ 20`, `parityD q = insert 1 (evenC q)` is a
strictly cardinality-maximum admissible subset of `parityP q (q^2 / 200)` of size `2q + 1`. -/
theorem isMaxAdmissible_parityD (q : ℕ) (hq : 20 ≤ q) :
    IsMaxAdmissible (parityP q (q ^ 2 / 200)) (parityD q) := by
  set L : ℕ := q ^ 2 / 200
  have hL_ge : 2 ≤ L := by
    have : 400 ≤ q ^ 2 := by nlinarith
    omega
  refine ⟨?_, isAdmissible_insert_odd_evenC q 1 (by norm_num), ?_⟩
  · intro a ha
    rw [parityP, Finset.mem_union]
    rcases Finset.mem_insert.mp ha with rfl | hc
    · right
      rw [oddX, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr (by omega), by norm_num⟩
    · left; exact hc
  · intro B hBP hBadm
    rw [card_parityD]
    set B_C := B ∩ evenC q
    set B_X := B ∩ oddX L
    have hsplit : #B = #B_C + #B_X := by
      have hunion : B = B_C ∪ B_X := by
        ext a
        simp only [B_C, B_X, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro ha
          rcases Finset.mem_union.mp (hBP ha) with hc | hx
          · exact Or.inl ⟨ha, hc⟩
          · exact Or.inr ⟨ha, hx⟩
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      have hdisj : Disjoint B_C B_X :=
        (disjoint_evenC_oddX q L).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hBC_le : #B_C ≤ 2 * q := by
      calc #B_C ≤ #(evenC q) := Finset.card_le_card Finset.inter_subset_right
        _ = 2 * q := card_evenC q
    by_cases hb : #B_X ≤ 1
    · omega
    · push Not at hb
      by_cases ha : 7 * q ≤ 4 * #B_C
      · exfalso
        obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hb
        have hx1_odd := odd_of_mem_oddX (Finset.mem_inter.mp hx₁).2
        have hx2_odd := odd_of_mem_oddX (Finset.mem_inter.mp hx₂).2
        have hx_bounds : ∀ x ∈ oddX L, 1 ≤ x ∧ x ≤ 2 * (L : ℤ) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          omega
        have hb1 := hx_bounds x₁ (Finset.mem_inter.mp hx₁).2
        have hb2 := hx_bounds x₂ (Finset.mem_inter.mp hx₂).2
        have hsum_le : x₁ + x₂ ≤ (q : ℤ) ^ 2 / 2 := by
          have hL4 : 4 * (L : ℤ) ≤ (q : ℤ) ^ 2 / 2 := by
            have hLle : 200 * L ≤ q ^ 2 := Nat.mul_div_le (q ^ 2) 200
            have hLleZ : 200 * (L : ℤ) ≤ (q : ℤ) ^ 2 := by exact_mod_cast hLle
            omega
          linarith
        have hsub : insert x₁ (insert x₂ B_C) ⊆ B := by
          intro a ha'
          rcases Finset.mem_insert.mp ha' with rfl | ha''
          · exact (Finset.mem_inter.mp hx₁).1
          · rcases Finset.mem_insert.mp ha'' with rfl | ha'''
            · exact (Finset.mem_inter.mp hx₂).1
            · exact (Finset.mem_inter.mp ha''').1
        have hadm_sub : IsAdmissible (insert x₁ (insert x₂ B_C)) :=
          fun T hT S hS hSne hTne hsum ↦
            hBadm T (hT.trans hsub) S (hS.trans hsub) hSne hTne hsum
        exact not_isAdmissible_evenC_two_odds q hq B_C Finset.inter_subset_right ha
          x₁ x₂ hx1_odd hx2_odd hne (by linarith) hsum_le hadm_sub
      · have hBX_Icc : B_X ⊆ Finset.Icc (1 : ℤ) (2 * L : ℕ) := by
          intro x hx
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          rw [Finset.mem_Icc]
          push_cast
          omega
        have hBX_adm : IsAdmissible B_X :=
          fun T hT S hS hSne hTne hsum ↦
            hBadm T (hT.trans Finset.inter_subset_left) S (hS.trans Finset.inter_subset_left)
              hSne hTne hsum
        have hBX_sq : (#B_X) ^ 2 ≤ 6 * (2 * L) :=
          card_sq_le_six_mul_of_subset_Icc (2 * L) B_X hBX_Icc hBX_adm
        have hLle : 200 * L ≤ q ^ 2 := Nat.mul_div_le (q ^ 2) 200
        have hBX_lt : 4 * #B_X < q := by nlinarith
        omega

/-- Quadratic single-exchange lower bound: for every `q ≥ 20`, `D = parityD q` is a globally
maximum admissible subset of `P = parityP q (q^2 / 200)` of size `d = 2q + 1`, and yet
`|X_1| ≥ q^2 / 200 - 1 = Ω(d^2)`. This asymptotically refutes `|X_u| = O(d)`. -/
theorem card_singleExchangeSet_parityD (q : ℕ) (hq : 20 ≤ q) :
    q ^ 2 / 200 - 1 ≤ #(singleExchangeSet (parityP q (q ^ 2 / 200)) (parityD q) 1) := by
  classical
  set L : ℕ := q ^ 2 / 200
  have h1_mem : (1 : ℤ) ∈ oddX L := by
    rw [oddX, Finset.mem_image]
    have hL_pos : 0 < L := by
      have : 400 ≤ q ^ 2 := by nlinarith
      omega
    exact ⟨0, Finset.mem_range.mpr hL_pos, by norm_num⟩
  have hsub : (oddX L).erase 1 ⊆ singleExchangeSet (parityP q L) (parityD q) 1 := by
    intro x hx
    have hne : x ≠ 1 := Finset.ne_of_mem_erase hx
    have hx_oddX : x ∈ oddX L := Finset.mem_of_mem_erase hx
    have hx_not_evenC : x ∉ evenC q :=
      Finset.disjoint_right.mp (disjoint_evenC_oddX q L) hx_oddX
    have hx_not_D : x ∉ parityD q := by
      rw [parityD, Finset.mem_insert]
      push Not
      exact ⟨hne, hx_not_evenC⟩
    rw [singleExchangeSet, Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨⟨Finset.mem_union_right _ hx_oddX, hx_not_D⟩, ?_⟩
    have herase : (parityD q).erase 1 = evenC q := by
      rw [parityD, Finset.erase_insert (fun h ↦ by have := even_of_mem_evenC h; omega)]
    rw [herase]
    exact isAdmissible_insert_odd_evenC q x (odd_of_mem_oddX hx_oddX)
  calc
    L - 1 = #(oddX L) - 1 := by rw [card_oddX]
    _ = #((oddX L).erase 1) := (Finset.card_erase_of_mem h1_mem).symm
    _ ≤ #(singleExchangeSet (parityP q L) (parityD q) 1) := Finset.card_le_card hsub

end Erdos789
