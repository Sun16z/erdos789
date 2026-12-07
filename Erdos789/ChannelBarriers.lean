module

public import Erdos789.ExchangeBarriers
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Channel, Geometric-Core, and Binary-Prefix Barriers for Erdős Problem #789

This module formalizes three unconditional elementary structure bounds for Erdős Problem #789:

1. **Common-Step Polynomial-Width Quadratic Bound** (`commonStep_polyWidth_card_le`):
   If `P` is a finite set of positive integers with `α(P) ≤ d` (`2 ≤ d`), and `Y ⊆ P` is covered
   by `r ≤ d` channels `Y_i ⊆ a_i + Qℤ` each having normalized width `|x - y| ≤ d^3 * Q`, then
   `#Y ≤ 15 * d^2 + d`.

2. **Carry-Free Geometric Core Linear Bound** (`card_singleExchangeSet_geomCore_le`):
   For `C₀ = insert 1 (M • B)`, `C = 2 • C₀`, `D = insert 1 C` globally maximum admissible in `P`
   with `d = #D` and `3 * (d + 1) < M`, the odd single-exchange set satisfies `#X₁ ≤ 4 * d`.

3. **Binary Core Prefix Gap-Merging Bound** (`binaryCore_prefix_admissible_bound`,
   `binaryCore_prefix_clog_bound`):
   For `D = {1, 2, 4, ..., 2^m}` globally maximum admissible in `P`, any admissible subset
   `B_X ⊆ P` of positive integers strictly below `2^(t + 1)` (`t ≤ m`) of size `r = #B_X ≥ 1`
   satisfies `r ≤ t + Nat.clog 2 r + 1`.
-/

@[expose] public section

open scoped Finset

namespace Erdos789

/-! ### Shared Residue-Class and Scaling Helpers -/

/-- Additive-order admissibility criterion: if `B` is a finite set of positive integers all
congruent to `a (mod Q)` and `Q ∤ k * a` for every `1 ≤ k < #B`, then `B` is admissible. -/
private lemma sum_sdiff_add_sum_inter_int (A B : Finset ℤ) :
    ∑ x ∈ A \ B, x + ∑ x ∈ A ∩ B, x = ∑ x ∈ A, x := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]

private lemma modEq_sum_const (U : Finset ℤ) (a : ℤ) (Q : ℕ)
    (hmod : ∀ x ∈ U, x ≡ a [ZMOD (Q : ℤ)]) :
    ∑ x ∈ U, x ≡ (#U : ℤ) * a [ZMOD (Q : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have hsub : (#U : ℤ) * a - ∑ x ∈ U, x = ∑ x ∈ U, (a - x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsub]
  exact Finset.dvd_sum fun x hx ↦ Int.modEq_iff_dvd.mp (hmod x hx)

private lemma isCoprime_natCast_int {a b : ℕ} (h : Nat.Coprime a b) :
    IsCoprime (a : ℤ) (b : ℤ) := by
  exact_mod_cast h.isCoprime

lemma isAdmissible_of_modEq_order_gt (B : Finset ℤ) (a : ℤ) (Q : ℕ)
    (hmod : ∀ x ∈ B, x ≡ a [ZMOD (Q : ℤ)])
    (hord : ∀ k : ℤ, 0 < k → k < (#B : ℤ) → ¬ ((Q : ℤ) ∣ k * a)) :
    IsAdmissible B := by
  intro T hT S hS hSne hTne hsum
  by_contra hne
  have hTmod : ∑ x ∈ T, x ≡ (#T : ℤ) * a [ZMOD (Q : ℤ)] :=
    modEq_sum_const T a Q fun x hx ↦ hmod x (hT hx)
  have hSmod : ∑ x ∈ S, x ≡ (#S : ℤ) * a [ZMOD (Q : ℤ)] :=
    modEq_sum_const S a Q fun x hx ↦ hmod x (hS hx)
  have heq_mod : (#T : ℤ) * a ≡ (#S : ℤ) * a [ZMOD (Q : ℤ)] := by
    exact hTmod.symm.trans (hsum ▸ hSmod)
  have hTle : #T ≤ #B := Finset.card_le_card hT
  have hSle : #S ≤ #B := Finset.card_le_card hS
  have hTpos : 0 < #T := Finset.card_pos.mpr hTne
  have hSpos : 0 < #S := Finset.card_pos.mpr hSne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdvd : (Q : ℤ) ∣ ((#S : ℤ) - #T) * a := by
      have h := Int.modEq_iff_dvd.mp heq_mod
      simpa [sub_mul] using h
    exact hord ((#S : ℤ) - #T) (by omega) (by omega) hdvd
  · have hdvd : (Q : ℤ) ∣ ((#T : ℤ) - #S) * a := by
      have h := Int.modEq_iff_dvd.mp heq_mod.symm
      simpa [sub_mul] using h
    exact hord ((#T : ℤ) - #S) (by omega) (by omega) hdvd

/-- Residue-class cardinality bound: if `Y ⊆ P` lies in a single residue class `a (mod Q)` whose
additive order exceeds `d`, and every admissible subset of `P` has size at most `d`, then
`#Y ≤ d`. -/
lemma card_le_of_modEq_order_gt {P Y : Finset ℤ} {d : ℕ}
    (hmax : ∀ B ⊆ P, IsAdmissible B → #B ≤ d)
    (hYP : Y ⊆ P) (a : ℤ) (Q : ℕ)
    (hmod : ∀ x ∈ Y, x ≡ a [ZMOD (Q : ℤ)])
    (hord : ∀ k : ℤ, 0 < k → k ≤ (d : ℤ) → ¬ ((Q : ℤ) ∣ k * a)) :
    #Y ≤ d := by
  by_contra hgt
  push Not at hgt
  obtain ⟨B, hBY, hBcard⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ #Y by omega)
  have hBadm : IsAdmissible B :=
    isAdmissible_of_modEq_order_gt B a Q (fun x hx ↦ hmod x (hBY hx)) (by
      intro k hk1 hk2
      rw [hBcard] at hk2
      exact hord k hk1 (by omega))
  have hle := hmax B (hBY.trans hYP) hBadm
  omega

/-- Prime non-divisibility bound: if every admissible subset of `P` has size at most `d`, and
`p` is a prime with `d < p`, then at most `d * (p - 1)` elements of `Y ⊆ P` are not divisible
by `p`. -/
lemma card_filter_not_dvd_prime_le {P Y : Finset ℤ} {d p : ℕ}
    (hmax : ∀ B ⊆ P, IsAdmissible B → #B ≤ d)
    (hYP : Y ⊆ P) (hp : p.Prime) (hdp : d < p) :
    #(Y.filter (fun x ↦ ¬ ((p : ℤ) ∣ x))) ≤ d * (p - 1) := by
  classical
  have hsub : Y.filter (fun x ↦ ¬ ((p : ℤ) ∣ x)) ⊆
      (Finset.Ico (1 : ℤ) p).biUnion (fun r ↦ Y.filter (fun x ↦ x % (p : ℤ) = r)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_biUnion]
    refine ⟨x % (p : ℤ), ?_, Finset.mem_filter.mpr ⟨hx.1, rfl⟩⟩
    rw [Finset.mem_Ico]
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x (ne_of_gt hp_pos)
    have hlt : x % (p : ℤ) < p := Int.emod_lt_of_pos x hp_pos
    have hne0 : x % (p : ℤ) ≠ 0 := fun h ↦ hx.2 (Int.dvd_of_emod_eq_zero h)
    omega
  calc
    #(Y.filter (fun x ↦ ¬ ((p : ℤ) ∣ x)))
        ≤ #((Finset.Ico (1 : ℤ) p).biUnion (fun r ↦ Y.filter (fun x ↦ x % (p : ℤ) = r))) :=
          Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Finset.Ico (1 : ℤ) p, #(Y.filter (fun x ↦ x % (p : ℤ) = r)) :=
          Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ Finset.Ico (1 : ℤ) p, d := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_Ico] at hr
          refine card_le_of_modEq_order_gt hmax (Finset.filter_subset _ Y |>.trans hYP) r p ?_ ?_
          · intro x hx
            rw [Finset.mem_filter] at hx
            change x % (p : ℤ) = r % (p : ℤ)
            rw [hx.2, Int.emod_eq_of_lt (by omega) hr.2]
          · intro k hk1 hk2 hdvd
            have hd_nat : p ∣ k.natAbs * r.natAbs := by
              have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
              simpa [Int.natAbs_mul] using h1
            rcases hp.dvd_mul.mp hd_nat with hpk | hpr
            · have hle := Nat.le_of_dvd (by omega) hpk
              omega
            · have hle := Nat.le_of_dvd (by omega) hpr
              omega
    _ = #(Finset.Ico (1 : ℤ) p) * d := by simp [Finset.sum_const]
    _ = d * (p - 1) := by
          rw [Int.card_Ico, mul_comm]
          congr 1
          omega

/-- Exact division by a positive common factor `M` preserves the maximum admissible cardinality
bound. -/
private lemma maxAdmissible_div_exact {P Y : Finset ℤ} {d M : ℕ} (hM : 0 < M)
    (hmax : ∀ B ⊆ P, IsAdmissible B → #B ≤ d)
    (hYP : Y ⊆ P) (hdvd : ∀ x ∈ Y, (M : ℤ) ∣ x) :
    ∀ B' ⊆ Y.image (· / (M : ℤ)), IsAdmissible B' → #B' ≤ d := by
  intro B' hB' hB'adm
  let B : Finset ℤ := B'.image (fun z ↦ (M : ℤ) * z)
  have hMne : (M : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  have hmul_inj : Function.Injective (fun z : ℤ ↦ (M : ℤ) * z) :=
    fun z₁ z₂ h ↦ mul_left_cancel₀ hMne h
  have hBsub : B ⊆ Y := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp (hB' hz) with ⟨y, hy, rfl⟩
    have hyM : (M : ℤ) * (y / (M : ℤ)) = y := Int.mul_ediv_cancel' (hdvd y hy)
    rwa [hyM]
  have hBadm : IsAdmissible B := by
    intro T hT S hS hSne hTne hsum
    let T' := T.image (· / (M : ℤ))
    let S' := S.image (· / (M : ℤ))
    have hT'sub : T' ⊆ B' := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (hT hx) with ⟨w, hw, rfl⟩
      simpa [Int.mul_ediv_cancel_left w hMne] using hw
    have hS'sub : S' ⊆ B' := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (hS hx) with ⟨w, hw, rfl⟩
      simpa [Int.mul_ediv_cancel_left w hMne] using hw
    have hdiv_inj : ∀ U ⊆ B, Set.InjOn (fun x : ℤ ↦ x / (M : ℤ)) U := by
      intro U hU x₁ hx₁ x₂ hx₂ h
      have h1 := Int.mul_ediv_cancel' (hdvd x₁ (hBsub (hU hx₁)))
      have h2 := Int.mul_ediv_cancel' (hdvd x₂ (hBsub (hU hx₂)))
      have hdiv : x₁ / (M : ℤ) = x₂ / (M : ℤ) := h
      rw [← h1, ← h2, hdiv]
    have hT'sum : (M : ℤ) * ∑ z ∈ T', z = ∑ x ∈ T, x := by
      rw [Finset.sum_image (hdiv_inj T hT), Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx ↦ Int.mul_ediv_cancel' (hdvd x (hBsub (hT hx)))
    have hS'sum : (M : ℤ) * ∑ z ∈ S', z = ∑ x ∈ S, x := by
      rw [Finset.sum_image (hdiv_inj S hS), Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx ↦ Int.mul_ediv_cancel' (hdvd x (hBsub (hS hx)))
    have heq' : ∑ z ∈ T', z = ∑ z ∈ S', z := mul_left_cancel₀ hMne (by linarith)
    have hcard' := hB'adm T' hT'sub S' hS'sub (hSne.image _) (hTne.image _) heq'
    rw [Finset.card_image_of_injOn (hdiv_inj T hT),
      Finset.card_image_of_injOn (hdiv_inj S hS)] at hcard'
    exact hcard'
  have hBcard : #B = #B' := Finset.card_image_of_injective B' hmul_inj
  have hle := hmax B (hBsub.trans hYP) hBadm
  omega

/-! ### Part 1: Common-Step Polynomial-Width Quadratic Bound -/

private lemma exists_prime_gt_lt_two_mul {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, hgt, ?_⟩
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact hlt
  · exfalso
    have h2 : 2 ∣ 2 * n := dvd_mul_right 2 n
    rcases (Nat.dvd_prime hp).mp h2 with h | h <;> omega

private lemma prime_dvd_div_of_not_pow_dvd {Q p : ℕ} {a : ℤ}
    (hp : p.Prime) (hnot : ¬ (((p ^ (Q.factorization p) : ℕ) : ℤ) ∣ a)) :
    ∀ k : ℤ, 0 < k → k < (p : ℤ) → ¬ ((Q : ℤ) ∣ k * a) := by
  intro k hk1 hk2 hdvd
  have hpowQ : (p ^ (Q.factorization p) : ℕ) ∣ Q := Nat.ordProj_dvd Q p
  have hpowQ_Z : (((p ^ (Q.factorization p) : ℕ) : ℤ)) ∣ (Q : ℤ) := by exact_mod_cast hpowQ
  have hpow_ka : (((p ^ (Q.factorization p) : ℕ) : ℤ)) ∣ k * a := dvd_trans hpowQ_Z hdvd
  have hcop : IsCoprime (((p ^ (Q.factorization p) : ℕ) : ℤ)) k := by
    have hcop_p : IsCoprime (p : ℤ) k := by
      have h1 : Nat.Coprime p k.natAbs := by
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      have h2 := isCoprime_natCast_int h1
      rwa [Int.natAbs_of_nonneg (le_of_lt hk1)] at h2
    simpa [Nat.cast_pow] using hcop_p.pow_left
  exact hnot (hcop.dvd_of_dvd_mul_left hpow_ka)

/-- **Common-Step Polynomial-Width Quadratic Bound**:
If `α(P) ≤ d` (`d ≥ 2`), `Q > 0`, and `Y = ⋃_{i : Fin r} Y_i ⊆ P` (`r ≤ d`) consists of channels
`Y_i ⊆ a_i + Qℤ` each of normalized width `|x - y| ≤ d^3 * Q`, then `#Y ≤ 15 * d^2 + d`. -/
theorem commonStep_polyWidth_card_le {P : Finset ℤ} {d r Q : ℕ}
    (hd : 2 ≤ d) (hr : r ≤ d) (hQ : 0 < Q)
    (hmax : ∀ B ⊆ P, IsAdmissible B → #B ≤ d)
    (Y : Fin r → Finset ℤ) (a : Fin r → ℤ)
    (hYP : ∀ i, Y i ⊆ P)
    (hmod : ∀ i, ∀ x ∈ Y i, x ≡ a i [ZMOD (Q : ℤ)])
    (hwidth : ∀ i, ∀ x ∈ Y i, ∀ y ∈ Y i, |x - y| ≤ (d : ℤ) ^ 3 * (Q : ℤ)) :
    #(Finset.univ.biUnion Y) ≤ 15 * d ^ 2 + d := by
  classical
  obtain ⟨p₁, hp₁, hp₁_gt, hp₁_lt⟩ := exists_prime_gt_lt_two_mul hd
  obtain ⟨p₂, hp₂, hp₂_gt, hp₂_lt⟩ := exists_prime_gt_lt_two_mul (show 2 ≤ 2 * d by omega)
  obtain ⟨p₃, hp₃, hp₃_gt, hp₃_lt⟩ := exists_prime_gt_lt_two_mul (show 2 ≤ 4 * d by omega)
  have hne12 : p₁ ≠ p₂ := by omega
  have hne13 : p₁ ≠ p₃ := by omega
  have hne23 : p₂ ≠ p₃ := by omega
  set e₁ := Q.factorization p₁
  set e₂ := Q.factorization p₂
  set e₃ := Q.factorization p₃
  set M : ℕ := p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃
  have hM_pos : 0 < M := by
    have h1 := pow_pos hp₁.pos e₁
    have h2 := pow_pos hp₂.pos e₂
    have h3 := pow_pos hp₃.pos e₃
    positivity
  have hM_dvd_Q : M ∣ Q := by
    have h1 : p₁ ^ e₁ ∣ Q := Nat.ordProj_dvd Q p₁
    have h2 : p₂ ^ e₂ ∣ Q := Nat.ordProj_dvd Q p₂
    have h3 : p₃ ^ e₃ ∣ Q := Nat.ordProj_dvd Q p₃
    have hc12 : Nat.Coprime (p₁ ^ e₁) (p₂ ^ e₂) :=
      ((Nat.coprime_primes hp₁ hp₂).mpr hne12).pow _ _
    have h12 : p₁ ^ e₁ * p₂ ^ e₂ ∣ Q := hc12.mul_dvd_of_dvd_of_dvd h1 h2
    have hc12_3 : Nat.Coprime (p₁ ^ e₁ * p₂ ^ e₂) (p₃ ^ e₃) := by
      refine Nat.Coprime.mul_left ?_ ?_
      · exact ((Nat.coprime_primes hp₁ hp₃).mpr hne13).pow _ _
      · exact ((Nat.coprime_primes hp₂ hp₃).mpr hne23).pow _ _
    exact hc12_3.mul_dvd_of_dvd_of_dvd h12 h3
  set Q' : ℕ := Q / M
  have hMQ' : M * Q' = Q := Nat.mul_div_cancel' hM_dvd_Q
  have hQ'_pos : 0 < Q' := Nat.pos_of_ne_zero fun h0' ↦ by
    have hQ0 : Q = 0 := by rw [← hMQ', h0', mul_zero]
    omega
  have hcop_Q' : ∀ p, p ∈ ({p₁, p₂, p₃} : Finset ℕ) → Nat.Coprime Q' p := by
    intro p hp_mem
    have hp_prime : p.Prime := by
      rcases Finset.mem_insert.mp hp_mem with rfl | hrest
      · exact hp₁
      · rcases Finset.mem_insert.mp hrest with rfl | hlast
        · exact hp₂
        · rw [Finset.mem_singleton.mp hlast]; exact hp₃
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp_prime]
    intro hpQ'
    have hpow_dvd_M : p ^ (Q.factorization p) ∣ M := by
      rcases Finset.mem_insert.mp hp_mem with rfl | hrest
      · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · rcases Finset.mem_insert.mp hrest with rfl | hlast
        · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · rw [Finset.mem_singleton.mp hlast]; exact dvd_mul_left _ _
    have hsucc : p ^ (Q.factorization p + 1) ∣ Q := by
      rw [pow_succ]
      conv_rhs => rw [← hMQ']
      exact mul_dvd_mul hpow_dvd_M hpQ'
    have hle_fac := (hp_prime.pow_dvd_iff_le_factorization (ne_of_gt hQ)).mp hsucc
    omega
  -- Split channels into `lowIdx` (where M | a_i) and `highIdx` (where M ∤ a_i)
  set lowIdx : Finset (Fin r) := Finset.univ.filter (fun i ↦ (M : ℤ) ∣ a i)
  set highIdx : Finset (Fin r) := Finset.univ.filter (fun i ↦ ¬ ((M : ℤ) ∣ a i))
  have hsplit_union : Finset.univ.biUnion Y ⊆ highIdx.biUnion Y ∪ lowIdx.biUnion Y := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    by_cases hM_ai : (M : ℤ) ∣ a i
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_ai⟩, hxi⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_ai⟩, hxi⟩)
  -- Bound highIdx channels: each has size ≤ d
  have hhigh_le : #(highIdx.biUnion Y) ≤ d ^ 2 := by
    calc
      #(highIdx.biUnion Y) ≤ ∑ i ∈ highIdx, #(Y i) := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ highIdx, d := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hnotM : ¬ ((M : ℤ) ∣ a i) := (Finset.mem_filter.mp hi).2
            have hnot_one : ¬ (((p₁ ^ e₁ : ℕ) : ℤ) ∣ a i) ∨
                ¬ (((p₂ ^ e₂ : ℕ) : ℤ) ∣ a i) ∨ ¬ (((p₃ ^ e₃ : ℕ) : ℤ) ∣ a i) := by
              by_contra hall
              push Not at hall
              rcases hall with ⟨h1, h2, h3⟩
              have hc12 : IsCoprime (((p₁ ^ e₁ : ℕ) : ℤ)) (((p₂ ^ e₂ : ℕ) : ℤ)) :=
                isCoprime_natCast_int (((Nat.coprime_primes hp₁ hp₂).mpr hne12).pow e₁ e₂)
              have h12 : (((p₁ ^ e₁ * p₂ ^ e₂ : ℕ) : ℤ)) ∣ a i := by
                push_cast; exact hc12.mul_dvd h1 h2
              have hc123 : IsCoprime (((p₁ ^ e₁ * p₂ ^ e₂ : ℕ) : ℤ)) (((p₃ ^ e₃ : ℕ) : ℤ)) :=
                isCoprime_natCast_int (Nat.Coprime.mul_left
                  (((Nat.coprime_primes hp₁ hp₃).mpr hne13).pow _ _)
                  (((Nat.coprime_primes hp₂ hp₃).mpr hne23).pow _ _))
              exact hnotM (by simpa [M, Nat.cast_mul] using hc123.mul_dvd h12 h3)
            refine card_le_of_modEq_order_gt hmax (hYP i) (a i) Q (hmod i) ?_
            intro k hk1 hk2
            rcases hnot_one with h1 | h2 | h3
            · exact prime_dvd_div_of_not_pow_dvd hp₁ h1 k hk1 (by omega)
            · exact prime_dvd_div_of_not_pow_dvd hp₂ h2 k hk1 (by omega)
            · exact prime_dvd_div_of_not_pow_dvd hp₃ h3 k hk1 (by omega)
      _ = #highIdx * d := by simp [Finset.sum_const]
      _ ≤ r * d := Nat.mul_le_mul_right d (by
            calc #highIdx ≤ #(Finset.univ : Finset (Fin r)) := Finset.card_le_card (Finset.subset_univ _)
              _ = r := by simp)
      _ ≤ d * d := Nat.mul_le_mul_right d hr
      _ = d ^ 2 := (sq d).symm
  -- Bound lowIdx channels: divide by M
  set Y_low : Finset ℤ := lowIdx.biUnion Y
  have hY_low_P : Y_low ⊆ P := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    exact hYP i hxi
  have hY_low_dvd : ∀ x ∈ Y_low, (M : ℤ) ∣ x := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    have hM_ai : (M : ℤ) ∣ a i := (Finset.mem_filter.mp hi).2
    have hM_Q : (M : ℤ) ∣ (Q : ℤ) := by exact_mod_cast hM_dvd_Q
    have hdiff : (Q : ℤ) ∣ a i - x := Int.modEq_iff_dvd.mp (hmod i x hxi)
    have hM_diff : (M : ℤ) ∣ a i - x := dvd_trans hM_Q hdiff
    have : x = a i - (a i - x) := by ring
    rw [this]
    exact dvd_sub hM_ai hM_diff
  set Y' : Finset ℤ := Y_low.image (· / (M : ℤ))
  have hY'_card : #Y' = #Y_low := by
    refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ h ↦ ?_
    have h1 := Int.mul_ediv_cancel' (hY_low_dvd x₁ hx₁)
    have h2 := Int.mul_ediv_cancel' (hY_low_dvd x₂ hx₂)
    have hdiv : x₁ / (M : ℤ) = x₂ / (M : ℤ) := h
    rw [← h1, ← h2, hdiv]
  have hmax' : ∀ B' ⊆ Y', IsAdmissible B' → #B' ≤ d :=
    maxAdmissible_div_exact hM_pos hmax hY_low_P hY_low_dvd
  -- Elements of Y' divisible by all three p₁, p₂, p₃: at most 1 per channel in lowIdx
  set Y'_all : Finset ℤ := Y'.filter (fun z ↦ (p₁ : ℤ) ∣ z ∧ (p₂ : ℤ) ∣ z ∧ (p₃ : ℤ) ∣ z)
  have hY'_all_le : #Y'_all ≤ d := by
    have hsub_all : Y'_all ⊆ lowIdx.biUnion (fun i ↦
        ((Y i).image (· / (M : ℤ))).filter (fun z ↦ (p₁ : ℤ) ∣ z ∧ (p₂ : ℤ) ∣ z ∧ (p₃ : ℤ) ∣ z)) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rcases Finset.mem_image.mp hz.1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      exact Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxi, rfl⟩, hz.2⟩⟩
    calc
      #Y'_all ≤ ∑ i ∈ lowIdx,
          #(((Y i).image (· / (M : ℤ))).filter (fun z ↦ (p₁ : ℤ) ∣ z ∧ (p₂ : ℤ) ∣ z ∧ (p₃ : ℤ) ∣ z)) :=
            le_trans (Finset.card_le_card hsub_all) Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ lowIdx, 1 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.card_le_one]
            intro z₁ hz₁ z₂ hz₂
            by_contra hne
            rw [Finset.mem_filter] at hz₁ hz₂
            rcases Finset.mem_image.mp hz₁.1 with ⟨x₁, hx₁, rfl⟩
            rcases Finset.mem_image.mp hz₂.1 with ⟨x₂, hx₂, rfl⟩
            have hM1 := Int.mul_ediv_cancel' (hY_low_dvd x₁ (Finset.mem_biUnion.mpr ⟨i, hi, hx₁⟩))
            have hM2 := Int.mul_ediv_cancel' (hY_low_dvd x₂ (Finset.mem_biUnion.mpr ⟨i, hi, hx₂⟩))
            have hQdiff : (Q : ℤ) ∣ x₁ - x₂ :=
              Int.modEq_iff_dvd.mp ((hmod i x₂ hx₂).trans (hmod i x₁ hx₁).symm)
            rcases hQdiff with ⟨t, ht⟩
            have hdiff_eq : x₁ / (M : ℤ) - x₂ / (M : ℤ) = (Q' : ℤ) * t := by
              have hMne : (M : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hM_pos)
              apply mul_left_cancel₀ hMne
              have hMQ'Z : (M : ℤ) * (Q' : ℤ) = (Q : ℤ) := by exact_mod_cast hMQ'
              calc
                (M : ℤ) * (x₁ / (M : ℤ) - x₂ / (M : ℤ)) = x₁ - x₂ := by
                  rw [mul_sub, hM1, hM2]
                _ = (Q : ℤ) * t := ht
                _ = (M : ℤ) * ((Q' : ℤ) * t) := by rw [← hMQ'Z]; ring
            have ht_ne : t ≠ 0 := by
              intro ht0
              rw [ht0, mul_zero] at hdiff_eq
              exact hne (sub_eq_zero.mp hdiff_eq)
            have ht_abs : |t| ≤ (d : ℤ) ^ 3 := by
              have hw := hwidth i x₁ hx₁ x₂ hx₂
              rw [ht, abs_mul, abs_of_pos (by exact_mod_cast hQ : (0 : ℤ) < Q)] at hw
              have hQposZ : (0 : ℤ) < Q := by exact_mod_cast hQ
              nlinarith
            have hdvd_p : ∀ p, p ∈ ({p₁, p₂, p₃} : Finset ℕ) → (p : ℤ) ∣ t := by
              intro p hp_mem
              have hp_diff : (p : ℤ) ∣ (Q' : ℤ) * t := by
                rw [← hdiff_eq]
                rcases Finset.mem_insert.mp hp_mem with rfl | hrest
                · exact dvd_sub hz₁.2.1 hz₂.2.1
                · rcases Finset.mem_insert.mp hrest with rfl | hlast
                  · exact dvd_sub hz₁.2.2.1 hz₂.2.2.1
                  · rw [Finset.mem_singleton.mp hlast]; exact dvd_sub hz₁.2.2.2 hz₂.2.2.2
              have hcop : IsCoprime (p : ℤ) (Q' : ℤ) :=
                isCoprime_natCast_int (Nat.coprime_comm.mp (hcop_Q' p hp_mem))
              exact hcop.dvd_of_dvd_mul_left hp_diff
            have hp1_t := hdvd_p p₁ (by simp)
            have hp2_t := hdvd_p p₂ (by simp)
            have hp3_t := hdvd_p p₃ (by simp)
            have hc12 : IsCoprime (p₁ : ℤ) (p₂ : ℤ) :=
              isCoprime_natCast_int ((Nat.coprime_primes hp₁ hp₂).mpr hne12)
            have hp12_t : (p₁ : ℤ) * p₂ ∣ t := hc12.mul_dvd hp1_t hp2_t
            have hc123 : IsCoprime ((p₁ : ℤ) * p₂) (p₃ : ℤ) := by
              have h : Nat.Coprime (p₁ * p₂) p₃ :=
                Nat.Coprime.mul_left ((Nat.coprime_primes hp₁ hp₃).mpr hne13)
                  ((Nat.coprime_primes hp₂ hp₃).mpr hne23)
              simpa [Nat.cast_mul] using isCoprime_natCast_int h
            have hp123_t : (p₁ : ℤ) * p₂ * p₃ ∣ t := hc123.mul_dvd hp12_t hp3_t
            have hle_abs : (p₁ : ℤ) * p₂ * p₃ ≤ |t| := by
              rcases hp123_t with ⟨c, rfl⟩
              have hc_ne : c ≠ 0 := fun hc0 ↦ ht_ne (by simp [hc0])
              have hc1 : 1 ≤ |c| := Int.one_le_abs hc_ne
              have hp_pos : (0 : ℤ) < (p₁ : ℤ) * p₂ * p₃ := by
                have h1 : (0 : ℤ) < p₁ := by exact_mod_cast hp₁.pos
                have h2 : (0 : ℤ) < p₂ := by exact_mod_cast hp₂.pos
                have h3 : (0 : ℤ) < p₃ := by exact_mod_cast hp₃.pos
                positivity
              rw [abs_mul, abs_of_pos hp_pos]
              nlinarith
            have hprod_gt : (d : ℤ) ^ 3 < (p₁ : ℤ) * p₂ * p₃ := by
              have h1 : (d : ℤ) < p₁ := by exact_mod_cast hp₁_gt
              have h2 : 2 * (d : ℤ) < p₂ := by exact_mod_cast hp₂_gt
              have h3 : 4 * (d : ℤ) < p₃ := by exact_mod_cast hp₃_gt
              have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
              have h12 : (d : ℤ) * (2 * d) < (p₁ : ℤ) * p₂ := by nlinarith
              have h123 : ((d : ℤ) * (2 * d)) * (4 * d) < ((p₁ : ℤ) * p₂) * p₃ := by nlinarith
              nlinarith
            linarith
      _ = #lowIdx := by simp
      _ ≤ r := by
            calc #lowIdx ≤ #(Finset.univ : Finset (Fin r)) := Finset.card_le_card (Finset.subset_univ _)
              _ = r := by simp
      _ ≤ d := hr
  -- Remaining elements of Y' fail divisibility by at least one of p₁, p₂, p₃
  have hY'_cover : Y' ⊆ Y'_all ∪
      Y'.filter (fun z ↦ ¬ ((p₁ : ℤ) ∣ z)) ∪
      Y'.filter (fun z ↦ ¬ ((p₂ : ℤ) ∣ z)) ∪
      Y'.filter (fun z ↦ ¬ ((p₃ : ℤ) ∣ z)) := by
    intro z hz
    by_cases h1 : (p₁ : ℤ) ∣ z
    · by_cases h2 : (p₂ : ℤ) ∣ z
      · by_cases h3 : (p₃ : ℤ) ∣ z
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hz, h1, h2, h3⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h3⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hz, h1⟩)))
  have hb1 := card_filter_not_dvd_prime_le hmax' Finset.Subset.rfl hp₁ hp₁_gt
  have hb2 := card_filter_not_dvd_prime_le hmax' Finset.Subset.rfl hp₂ (by omega)
  have hb3 := card_filter_not_dvd_prime_le hmax' Finset.Subset.rfl hp₃ (by omega)
  have hY'_le : #Y' ≤ 14 * d ^ 2 + d := by
    have h1 := Finset.card_le_card hY'_cover
    have h2 := Finset.card_union_le (Y'_all ∪ Y'.filter (fun z ↦ ¬ ((p₁ : ℤ) ∣ z)) ∪
      Y'.filter (fun z ↦ ¬ ((p₂ : ℤ) ∣ z))) (Y'.filter (fun z ↦ ¬ ((p₃ : ℤ) ∣ z)))
    have h3 := Finset.card_union_le (Y'_all ∪ Y'.filter (fun z ↦ ¬ ((p₁ : ℤ) ∣ z)))
      (Y'.filter (fun z ↦ ¬ ((p₂ : ℤ) ∣ z)))
    have h4 := Finset.card_union_le Y'_all (Y'.filter (fun z ↦ ¬ ((p₁ : ℤ) ∣ z)))
    have hp_sum : (p₁ - 1) + (p₂ - 1) + (p₃ - 1) ≤ 14 * d := by omega
    have hmul : d * (p₁ - 1) + d * (p₂ - 1) + d * (p₃ - 1) ≤ 14 * d ^ 2 := by
      calc
        d * (p₁ - 1) + d * (p₂ - 1) + d * (p₃ - 1)
            = d * ((p₁ - 1) + (p₂ - 1) + (p₃ - 1)) := by ring
        _ ≤ d * (14 * d) := Nat.mul_le_mul_left d hp_sum
        _ = 14 * d ^ 2 := by ring
    omega
  have hfinal := Finset.card_le_card hsplit_union
  have hunion := Finset.card_union_le (highIdx.biUnion Y) Y_low
  omega

/-! ### Part 2: Carry-Free Geometric Core Linear Bound (`|X₁| ≤ 4d`) -/

/-- For `C₀ = insert 1 (B.image (M * ·))`, `C = C₀.image (2 * ·)`, `D = insert 1 C` globally
maximum admissible in a positive integer set `P`, any odd `x ∈ singleExchangeSet P D 1`
satisfies `x ≡ b₀ [ZMOD M]` for some `b₀ ∈ {-3, -1, 1, 3}`. -/
private lemma odd_singleExchange_mod_geomCore {P B : Finset ℤ} {M : ℕ}
    (hpos : ∀ a ∈ P, 0 < a)
    (hmax : IsMaxAdmissible P (insert (1 : ℤ) ((insert (1 : ℤ) (B.image (fun b ↦ (M : ℤ) * b))).image (2 * ·))))
    {x : ℤ} (hx : x ∈ singleExchangeSet P (insert (1 : ℤ) ((insert (1 : ℤ) (B.image (fun b ↦ (M : ℤ) * b))).image (2 * ·))) 1)
    (hodd : x % 2 = 1) :
    ∃ b₀ ∈ ({(-3 : ℤ), -1, 1, 3} : Finset ℤ), x ≡ b₀ [ZMOD (M : ℤ)] := by
  classical
  set C₀ := insert (1 : ℤ) (B.image (fun b ↦ (M : ℤ) * b))
  set C := C₀.image (2 * ·)
  set D := insert (1 : ℤ) C
  have hx_sdiff : x ∈ P \ D := (Finset.mem_filter.mp hx).1
  have hxP : x ∈ P := (Finset.mem_sdiff.mp hx_sdiff).1
  have hxD : x ∉ D := (Finset.mem_sdiff.mp hx_sdiff).2
  have hnot_adm : ¬ IsAdmissible (insert x D) := by
    intro hadm
    have hsub : insert x D ⊆ P := Finset.insert_subset hxP hmax.1
    have hle := hmax.2.2 (insert x D) hsub hadm
    rw [Finset.card_insert_of_notMem hxD] at hle
    omega
  unfold IsAdmissible at hnot_adm
  push Not at hnot_adm
  rcases hnot_adm with ⟨T, hT, S, hS, hSne, hTne, hsum, hcard_ne⟩
  set T' := T \ S
  set S' := S \ T
  have hsum' : ∑ a ∈ T', a = ∑ b ∈ S', b := by
    have hTsplit := sum_sdiff_add_sum_inter_int T S
    have hSsplit := sum_sdiff_add_sum_inter_int S T
    rw [Finset.inter_comm] at hSsplit
    linarith
  have hcard_ne' : #T' ≠ #S' := by
    have h1 : #T' + #(T ∩ S) = #T := Finset.card_sdiff_add_card_inter T S
    have h2 : #S' + #(S ∩ T) = #S := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h2
    omega
  have hsubP_T' : T' ⊆ P := fun a ha ↦ by
    rcases Finset.mem_insert.mp (hT (Finset.mem_sdiff.mp ha).1) with rfl | hmem
    · exact hxP
    · exact hmax.1 hmem
  have hsubP_S' : S' ⊆ P := fun a ha ↦ by
    rcases Finset.mem_insert.mp (hS (Finset.mem_sdiff.mp ha).1) with rfl | hmem
    · exact hxP
    · exact hmax.1 hmem
  have hT'ne : T'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hS'ne : S'.Nonempty := Finset.card_pos.mp (by rw [hemp, Finset.card_empty] at hcard_ne'; omega)
    rw [hemp, Finset.sum_empty] at hsum'
    have hposS : 0 < ∑ b ∈ S', b := Finset.sum_pos (fun b hb ↦ hpos b (hsubP_S' hb)) hS'ne
    linarith
  have hS'ne : S'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum'
    have hposT : 0 < ∑ a ∈ T', a := Finset.sum_pos (fun a ha ↦ hpos a (hsubP_T' ha)) hT'ne
    linarith
  have hx_in : x ∈ T' ∨ x ∈ S' := by
    by_contra hneither
    push Not at hneither
    have hT'D : T' ⊆ D := fun a ha ↦ by
      rcases Finset.mem_insert.mp (hT (Finset.mem_sdiff.mp ha).1) with rfl | hmem
      · exact absurd ha hneither.1
      · exact hmem
    have hS'D : S' ⊆ D := fun a ha ↦ by
      rcases Finset.mem_insert.mp (hS (Finset.mem_sdiff.mp ha).1) with rfl | hmem
      · exact absurd ha hneither.2
      · exact hmem
    exact hcard_ne' (hmax.2.1 T' hT'D S' hS'D hS'ne hT'ne hsum')
  have extract : ∀ U V : Finset ℤ, Disjoint U V → U ⊆ insert x D → V ⊆ insert x D →
      x ∈ U → x ∉ V → ∑ a ∈ U, a = ∑ b ∈ V, b →
      ∃ b₀ ∈ ({(-3 : ℤ), -1, 1, 3} : Finset ℤ), x ≡ b₀ [ZMOD (M : ℤ)] := by
    intro U V hdisj hU hV hxU hxV hUV
    have hC_modM : ∀ a ∈ C, a ≠ 2 → (M : ℤ) ∣ a := by
      intro a ha ha2
      rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
      rcases Finset.mem_insert.mp hc with rfl | hMB
      · exact absurd rfl ha2
      · rcases Finset.mem_image.mp hMB with ⟨b, _, rfl⟩
        exact ⟨2 * b, by ring⟩
    have hC_even : ∀ a ∈ C, a % 2 = 0 := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨c, _, rfl⟩
      omega
    have hsum_mod2 : ∀ W ⊆ D, (∑ a ∈ W, a) % 2 = if (1 : ℤ) ∈ W then 1 else 0 := by
      intro W hW
      have hev : (∑ a ∈ W.erase 1, a) % 2 = 0 := by
        have hsubC : W.erase 1 ⊆ C := fun a ha ↦ by
          rcases Finset.mem_insert.mp (hW (Finset.mem_of_mem_erase ha)) with rfl | hmem
          · exact absurd (Finset.ne_of_mem_erase ha) (by simp)
          · exact hmem
        exact Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun a ha ↦ Int.dvd_of_emod_eq_zero (hC_even a (hsubC ha)))
      by_cases h1W : (1 : ℤ) ∈ W
      · simp only [h1W, ↓reduceIte]
        have hadd := Finset.add_sum_erase W (fun a ↦ a) h1W
        omega
      · simp only [h1W, ↓reduceIte]
        rw [Finset.erase_eq_of_notMem h1W] at hev
        exact hev
    have hU'D : U.erase x ⊆ D := fun a ha ↦ by
      rcases Finset.mem_insert.mp (hU (Finset.mem_of_mem_erase ha)) with rfl | hmem
      · exact absurd (Finset.ne_of_mem_erase ha) (by simp)
      · exact hmem
    have hVD : V ⊆ D := fun a ha ↦ by
      rcases Finset.mem_insert.mp (hV ha) with rfl | hmem
      · exact absurd ha hxV
      · exact hmem
    have h1_xor : ((1 : ℤ) ∈ U.erase x ∧ (1 : ℤ) ∉ V) ∨ ((1 : ℤ) ∉ U.erase x ∧ (1 : ℤ) ∈ V) := by
      have hm1 := hsum_mod2 (U.erase x) hU'D
      have hm2 := hsum_mod2 V hVD
      have hadd := Finset.add_sum_erase U (fun a ↦ a) hxU
      by_cases h1U : (1 : ℤ) ∈ U.erase x <;> by_cases h1V : (1 : ℤ) ∈ V
      · exact absurd (Finset.mem_of_mem_erase h1U) (Finset.disjoint_right.mp hdisj h1V)
      · exact Or.inl ⟨h1U, h1V⟩
      · exact Or.inr ⟨h1U, h1V⟩
      · simp only [h1U, h1V, ↓reduceIte] at hm1 hm2
        omega
    have hsum_modM : ∀ W ⊆ D, ∑ a ∈ W, a ≡
        (if (1 : ℤ) ∈ W then (1 : ℤ) else 0) + (if (2 : ℤ) ∈ W then (2 : ℤ) else 0) [ZMOD (M : ℤ)] := by
      intro W hW
      have hrest : (M : ℤ) ∣ ∑ a ∈ (W.erase 1).erase 2, a := by
        refine Finset.dvd_sum fun a ha ↦ ?_
        have ha2 : a ≠ 2 := Finset.ne_of_mem_erase ha
        have ha1 : a ≠ 1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
        have haC : a ∈ C := by
          rcases Finset.mem_insert.mp (hW (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))) with rfl | hmem
          · exact absurd rfl ha1
          · exact hmem
        exact hC_modM a haC ha2
      have hW_eq : ∑ a ∈ W, a =
          (if (1 : ℤ) ∈ W then (1 : ℤ) else 0) +
          (if (2 : ℤ) ∈ W then (2 : ℤ) else 0) +
          ∑ a ∈ (W.erase 1).erase 2, a := by
        by_cases h1W : (1 : ℤ) ∈ W
        · have h1 := Finset.add_sum_erase W (fun a ↦ a) h1W
          by_cases h2W : (2 : ℤ) ∈ W
          · have h2W' : (2 : ℤ) ∈ W.erase 1 := Finset.mem_erase.mpr ⟨by norm_num, h2W⟩
            have h2 := Finset.add_sum_erase (W.erase 1) (fun a ↦ a) h2W'
            simp only [h1W, h2W, ↓reduceIte]
            linarith
          · have h2W' : (2 : ℤ) ∉ W.erase 1 := fun h ↦ h2W (Finset.mem_of_mem_erase h)
            rw [Finset.erase_eq_of_notMem h2W']
            simp only [h1W, h2W, ↓reduceIte]
            linarith
        · rw [Finset.erase_eq_of_notMem h1W]
          by_cases h2W : (2 : ℤ) ∈ W
          · have h2 := Finset.add_sum_erase W (fun a ↦ a) h2W
            simp only [h1W, h2W, ↓reduceIte]
            linarith
          · rw [Finset.erase_eq_of_notMem h2W]
            simp only [h1W, h2W, ↓reduceIte]
            linarith
      rw [Int.modEq_iff_dvd]
      have : (if (1 : ℤ) ∈ W then (1 : ℤ) else 0) + (if (2 : ℤ) ∈ W then (2 : ℤ) else 0) - ∑ a ∈ W, a =
          -(∑ a ∈ (W.erase 1).erase 2, a) := by linarith
      rw [this]
      exact dvd_neg.mpr hrest
    have hmU := hsum_modM (U.erase x) hU'D
    have hmV := hsum_modM V hVD
    have hx_eq : x = ∑ b ∈ V, b - ∑ a ∈ U.erase x, a := by
      have hadd := Finset.add_sum_erase U (fun a ↦ a) hxU
      linarith
    have hmod_x : x ≡
        ((if (1 : ℤ) ∈ V then (1 : ℤ) else 0) + (if (2 : ℤ) ∈ V then (2 : ℤ) else 0)) -
        ((if (1 : ℤ) ∈ U.erase x then (1 : ℤ) else 0) + (if (2 : ℤ) ∈ U.erase x then (2 : ℤ) else 0))
        [ZMOD (M : ℤ)] := by
      conv_lhs => rw [hx_eq]
      exact hmV.sub hmU
    have h2_not_both : ¬ ((2 : ℤ) ∈ U.erase x ∧ (2 : ℤ) ∈ V) := by
      rintro ⟨h2U, h2V⟩
      exact Finset.disjoint_right.mp hdisj h2V (Finset.mem_of_mem_erase h2U)
    set b₀ : ℤ :=
      ((if (1 : ℤ) ∈ V then (1 : ℤ) else 0) + (if (2 : ℤ) ∈ V then (2 : ℤ) else 0)) -
      ((if (1 : ℤ) ∈ U.erase x then (1 : ℤ) else 0) + (if (2 : ℤ) ∈ U.erase x then (2 : ℤ) else 0))
    refine ⟨b₀, ?_, hmod_x⟩
    rcases h1_xor with ⟨h1U, h1V⟩ | ⟨h1U, h1V⟩ <;>
      by_cases h2U : (2 : ℤ) ∈ U.erase x <;> by_cases h2V : (2 : ℤ) ∈ V
    · exact absurd ⟨h2U, h2V⟩ h2_not_both
    · simp [b₀, h1U, h1V, h2U, h2V]
    · simp [b₀, h1U, h1V, h2U, h2V]
    · simp [b₀, h1U, h1V, h2U, h2V]
    · exact absurd ⟨h2U, h2V⟩ h2_not_both
    · simp [b₀, h1U, h1V, h2U, h2V]
    · simp [b₀, h1U, h1V, h2U, h2V]
    · simp [b₀, h1U, h1V, h2U, h2V]
  have hT'sub : T' ⊆ insert x D := fun a ha ↦ hT (Finset.mem_sdiff.mp ha).1
  have hS'sub : S' ⊆ insert x D := fun a ha ↦ hS (Finset.mem_sdiff.mp ha).1
  have hdisj : Disjoint T' S' :=
    Finset.disjoint_left.mpr fun a ha1 ha2 ↦ (Finset.mem_sdiff.mp ha2).2 (Finset.mem_sdiff.mp ha1).1
  rcases hx_in with hxT' | hxS'
  · exact extract T' S' hdisj hT'sub hS'sub hxT' (Finset.disjoint_left.mp hdisj hxT') hsum'
  · exact extract S' T' hdisj.symm hS'sub hT'sub hxS' (Finset.disjoint_right.mp hdisj hxS') hsum'.symm

/-- **Carry-Free Geometric Core Linear Bound**:
For `C₀ = insert 1 (B.image (M * ·))`, `C = C₀.image (2 * ·)`, `D = insert 1 C` globally maximum
admissible in a positive integer set `P` with `d = #D` and `3 * (d + 1) < M`, the odd
single-exchange set satisfies `#((singleExchangeSet P D 1).filter (fun x ↦ x % 2 = 1)) ≤ 4 * d`. -/
theorem card_singleExchangeSet_geomCore_le {P B : Finset ℤ} {M : ℕ}
    (hpos : ∀ a ∈ P, 0 < a)
    (hmax : IsMaxAdmissible P (insert (1 : ℤ) ((insert (1 : ℤ) (B.image (fun b ↦ (M : ℤ) * b))).image (2 * ·))))
    (hM : 3 * (#(insert (1 : ℤ) ((insert (1 : ℤ) (B.image (fun b ↦ (M : ℤ) * b))).image (2 * ·))) + 1) < M) :
    #((singleExchangeSet P (insert (1 : ℤ) ((insert (1 : ℤ) (B.image (fun b ↦ (M : ℤ) * b))).image (2 * ·))) 1).filter
        (fun x ↦ x % 2 = 1)) ≤
      4 * #(insert (1 : ℤ) ((insert (1 : ℤ) (B.image (fun b ↦ (M : ℤ) * b))).image (2 * ·))) := by
  classical
  set D := insert (1 : ℤ) ((insert (1 : ℤ) (B.image (fun b ↦ (M : ℤ) * b))).image (2 * ·))
  set d := #D
  set X₁ := (singleExchangeSet P D 1).filter (fun x ↦ x % 2 = 1)
  have hcover : X₁ ⊆ ({(-3 : ℤ), -1, 1, 3} : Finset ℤ).biUnion
      (fun b₀ ↦ X₁.filter (fun x ↦ x ≡ b₀ [ZMOD (M : ℤ)])) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨b₀, hb₀, hmod⟩ := odd_singleExchange_mod_geomCore hpos hmax hx.1 hx.2
    exact Finset.mem_biUnion.mpr ⟨b₀, hb₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hx, hmod⟩⟩
  have hX₁P : X₁ ⊆ P := fun x hx ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
  calc
    #X₁ ≤ #(({(-3 : ℤ), -1, 1, 3} : Finset ℤ).biUnion
            (fun b₀ ↦ X₁.filter (fun x ↦ x ≡ b₀ [ZMOD (M : ℤ)]))) :=
          Finset.card_le_card hcover
    _ ≤ ∑ b₀ ∈ ({(-3 : ℤ), -1, 1, 3} : Finset ℤ),
          #(X₁.filter (fun x ↦ x ≡ b₀ [ZMOD (M : ℤ)])) := Finset.card_biUnion_le
    _ ≤ ∑ _b₀ ∈ ({(-3 : ℤ), -1, 1, 3} : Finset ℤ), d := by
          refine Finset.sum_le_sum fun b₀ hb₀ ↦ ?_
          refine card_le_of_modEq_order_gt hmax.2.2
            ((Finset.filter_subset _ X₁).trans hX₁P) b₀ M
            (fun x hx ↦ (Finset.mem_filter.mp hx).2) ?_
          intro k hk1 hk2 hdvd
          have hb₀_ne : b₀ ≠ 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb₀
            rcases hb₀ with rfl | rfl | rfl | rfl <;> norm_num
          have hb₀_abs : |b₀| ≤ 3 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb₀
            rcases hb₀ with rfl | rfl | rfl | rfl <;> norm_num
          have hne0 : k * b₀ ≠ 0 := mul_ne_zero (ne_of_gt hk1) hb₀_ne
          have hleM : (M : ℤ) ≤ |k * b₀| := by
            rcases hdvd with ⟨c, hc⟩
            have hc_ne : c ≠ 0 := fun hc0 ↦ hne0 (by simp [hc, hc0])
            have hc1 : 1 ≤ |c| := Int.one_le_abs hc_ne
            rw [hc, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
            nlinarith
          have habs : |k * b₀| ≤ 3 * (d : ℤ) := by
            rw [abs_mul, abs_of_pos hk1]
            nlinarith
          omega
    _ = #({(-3 : ℤ), -1, 1, 3} : Finset ℤ) * d := by simp [Finset.sum_const]
    _ = 4 * d := by
          have h4 : #({(-3 : ℤ), -1, 1, 3} : Finset ℤ) = 4 := by decide
          rw [h4]

/-! ### Part 3: Binary Core Prefix Gap-Merging Bound -/

/-- The binary core `binaryD m = {1, 2, 4, ..., 2^m}` of cardinality `m + 1`. -/
def binaryD (m : ℕ) : Finset ℤ :=
  (Finset.range (m + 1)).image (fun i ↦ (2 : ℤ) ^ i)

lemma card_binaryD (m : ℕ) : #(binaryD m) = m + 1 := by
  rw [binaryD, Finset.card_image_of_injective _ (fun a b h ↦ by
    have h' : (2 : ℕ) ^ a = (2 : ℕ) ^ b := by exact_mod_cast h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h'), Finset.card_range]

private lemma sum_pow_two_lt (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℤ) ^ j = (2 : ℤ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Gap-merging admissibility for a positive admissible set `B_X` bounded by `2^k₀` combined with
`B_hi = {2^k₀, ..., 2^m}`: if `∑_{x ∈ B_X} x < 2^k₀`, then `B_X ∪ B_hi` is admissible. -/
private lemma isAdmissible_union_high_powers {B_X : Finset ℤ} {k₀ m : ℕ}
    (hpos : ∀ x ∈ B_X, 0 < x)
    (hadm : IsAdmissible B_X)
    (hsum_lt : ∑ x ∈ B_X, x < (2 : ℤ) ^ k₀) :
    IsAdmissible (B_X ∪ (Finset.Icc k₀ m).image (fun i ↦ (2 : ℤ) ^ i)) := by
  classical
  set B_hi := (Finset.Icc k₀ m).image (fun i ↦ (2 : ℤ) ^ i)
  have hpow_inj : Function.Injective (fun i : ℕ ↦ (2 : ℤ) ^ i) := fun a b h ↦ by
    dsimp only at h
    have h' : (2 : ℕ) ^ a = (2 : ℕ) ^ b := by exact_mod_cast h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h'
  have hdisj : Disjoint B_X B_hi := by
    rw [Finset.disjoint_left]
    intro x hxX hxhi
    rcases Finset.mem_image.mp hxhi with ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    have hle_sum : (2 : ℤ) ^ i ≤ ∑ y ∈ B_X, y :=
      Finset.single_le_sum (f := fun y : ℤ ↦ y) (fun y hy ↦ le_of_lt (hpos y hy)) hxX
    have hpow_ge : (2 : ℤ) ^ k₀ ≤ (2 : ℤ) ^ i := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi.1
    linarith
  intro T hT S hS hSne hTne hsum
  have hhi_eq : T ∩ B_hi = S ∩ B_hi := by
    by_contra hne
    set IT := (Finset.Icc k₀ m).filter (fun i ↦ (2 : ℤ) ^ i ∈ T)
    set IS := (Finset.Icc k₀ m).filter (fun i ↦ (2 : ℤ) ^ i ∈ S)
    have hI_ne : IT ≠ IS := by
      intro heq
      apply hne
      ext z
      simp only [Finset.mem_inter, B_hi, Finset.mem_image]
      constructor
      · rintro ⟨hzT, i, hi, rfl⟩
        have hiT : i ∈ IT := Finset.mem_filter.mpr ⟨hi, hzT⟩
        rw [heq] at hiT
        exact ⟨(Finset.mem_filter.mp hiT).2, i, hi, rfl⟩
      · rintro ⟨hzS, i, hi, rfl⟩
        have hiS : i ∈ IS := Finset.mem_filter.mpr ⟨hi, hzS⟩
        rw [← heq] at hiS
        exact ⟨(Finset.mem_filter.mp hiS).2, i, hi, rfl⟩
    have hsym_ne : (symmDiff IT IS).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp fun hemp ↦ hI_ne (symmDiff_eq_bot.mp hemp)
    set imax := (symmDiff IT IS).max' hsym_ne
    have himax_mem := Finset.max'_mem (symmDiff IT IS) hsym_ne
    have hcontra : ∀ U V : Finset ℤ, U ⊆ B_X ∪ B_hi → V ⊆ B_X ∪ B_hi →
        ∑ a ∈ U, a = ∑ b ∈ V, b →
        (2 : ℤ) ^ imax ∈ U → (2 : ℤ) ^ imax ∉ V →
        (∀ i ∈ Finset.Icc k₀ m, imax < i → ((2 : ℤ) ^ i ∈ U ↔ (2 : ℤ) ^ i ∈ V)) → False := by
      intro U V hU hV hUV hUmax hVmax hagree
      set U_top := U.filter (fun z ↦ ∃ i ∈ Finset.Icc k₀ m, imax < i ∧ z = (2 : ℤ) ^ i)
      set V_top := V.filter (fun z ↦ ∃ i ∈ Finset.Icc k₀ m, imax < i ∧ z = (2 : ℤ) ^ i)
      have htop_eq : U_top = V_top := by
        ext z
        simp only [U_top, V_top, Finset.mem_filter]
        constructor
        · rintro ⟨hzU, i, hi, hlt, rfl⟩
          exact ⟨(hagree i hi hlt).mp hzU, i, hi, hlt, rfl⟩
        · rintro ⟨hzV, i, hi, hlt, rfl⟩
          exact ⟨(hagree i hi hlt).mpr hzV, i, hi, hlt, rfl⟩
      have hrest_eq : ∑ a ∈ U \ U_top, a = ∑ b ∈ V \ V_top, b := by
        have hUinter : U ∩ U_top = U_top := Finset.inter_eq_right.mpr (Finset.filter_subset _ U)
        have hVinter : V ∩ V_top = V_top := Finset.inter_eq_right.mpr (Finset.filter_subset _ V)
        have h1 := sum_sdiff_add_sum_inter_int U U_top
        have h2 := sum_sdiff_add_sum_inter_int V V_top
        rw [hUinter] at h1
        rw [hVinter] at h2
        have htop_sum : ∑ a ∈ U_top, a = ∑ b ∈ V_top, b := by rw [htop_eq]
        linarith
      have hlhs : (2 : ℤ) ^ imax ≤ ∑ a ∈ U \ U_top, a := by
        have hmem : (2 : ℤ) ^ imax ∈ U \ U_top := by
          rw [Finset.mem_sdiff, Finset.mem_filter]
          refine ⟨hUmax, ?_⟩
          rintro ⟨_, i, _, hlt, heq⟩
          have := hpow_inj heq
          omega
        refine Finset.single_le_sum (f := fun a : ℤ ↦ a) (fun a ha ↦ ?_) hmem
        rcases Finset.mem_union.mp (hU (Finset.mem_sdiff.mp ha).1) with haX | hahi
        · exact le_of_lt (hpos a haX)
        · rcases Finset.mem_image.mp hahi with ⟨j, _, rfl⟩
          positivity
      have hV_sub : V \ V_top ⊆ B_X ∪ (Finset.Ico k₀ imax).image (fun j ↦ (2 : ℤ) ^ j) := by
        intro b hb
        rw [Finset.mem_sdiff, Finset.mem_filter] at hb
        rcases Finset.mem_union.mp (hV hb.1) with hbX | hbhi
        · exact Finset.mem_union_left _ hbX
        · rcases Finset.mem_image.mp hbhi with ⟨j, hj, rfl⟩
          rw [Finset.mem_Icc] at hj
          have hj_lt : j < imax := by
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hgt
            · exact hVmax hb.1
            · exact hb.2 ⟨hb.1, j, Finset.mem_Icc.mpr hj, hgt, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj.1, hj_lt⟩, rfl⟩)
      have hdisj_low : Disjoint B_X ((Finset.Ico k₀ imax).image (fun j ↦ (2 : ℤ) ^ j)) :=
        hdisj.mono_right (Finset.image_subset_image fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          rw [Finset.mem_Icc]
          have himax_le : imax ≤ m := by
            rcases Finset.mem_symmDiff.mp himax_mem with ⟨h, _⟩ | ⟨h, _⟩
            · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
            · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
          omega)
      have hrhs_le : ∑ b ∈ V \ V_top, b ≤
          ∑ x ∈ B_X, x + ∑ j ∈ Finset.Ico k₀ imax, (2 : ℤ) ^ j := by
        calc
          ∑ b ∈ V \ V_top, b
              ≤ ∑ b ∈ B_X ∪ (Finset.Ico k₀ imax).image (fun j ↦ (2 : ℤ) ^ j), b := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hV_sub fun b hb _ ↦ ?_
                rcases Finset.mem_union.mp hb with hbX | hbhi
                · exact le_of_lt (hpos b hbX)
                · rcases Finset.mem_image.mp hbhi with ⟨j, _, rfl⟩
                  positivity
          _ = ∑ x ∈ B_X, x + ∑ b ∈ (Finset.Ico k₀ imax).image (fun j ↦ (2 : ℤ) ^ j), b :=
                Finset.sum_union hdisj_low
          _ = ∑ x ∈ B_X, x + ∑ j ∈ Finset.Ico k₀ imax, (2 : ℤ) ^ j := by
                rw [Finset.sum_image (fun _ _ _ _ h ↦ hpow_inj h)]
      have hgeo : ∑ j ∈ Finset.Ico k₀ imax, (2 : ℤ) ^ j ≤ (2 : ℤ) ^ imax - (2 : ℤ) ^ k₀ := by
        have hk0_le : k₀ ≤ imax := by
          rcases Finset.mem_symmDiff.mp himax_mem with ⟨h, _⟩ | ⟨h, _⟩
          · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
          · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
        have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ (2 : ℤ) ^ j) hk0_le
        rw [sum_pow_two_lt k₀, sum_pow_two_lt imax] at hsplit
        linarith
      linarith
    have hagree_top : ∀ i ∈ Finset.Icc k₀ m, imax < i → ((2 : ℤ) ^ i ∈ T ↔ (2 : ℤ) ^ i ∈ S) := by
      intro i hi hlt
      have hnot : i ∉ symmDiff IT IS := fun h ↦ by
        have hle := Finset.le_max' (symmDiff IT IS) i h
        omega
      rw [Finset.mem_symmDiff] at hnot
      push Not at hnot
      constructor
      · intro hiT
        have h1 : i ∈ IT := Finset.mem_filter.mpr ⟨hi, hiT⟩
        exact (Finset.mem_filter.mp (hnot.1 h1)).2
      · intro hiS
        have h1 : i ∈ IS := Finset.mem_filter.mpr ⟨hi, hiS⟩
        exact (Finset.mem_filter.mp (hnot.2 h1)).2
    rcases Finset.mem_symmDiff.mp himax_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have himT := (Finset.mem_filter.mp h1).2
      have him_Icc := (Finset.mem_filter.mp h1).1
      have himS : (2 : ℤ) ^ imax ∉ S := fun h ↦ h2 (Finset.mem_filter.mpr ⟨him_Icc, h⟩)
      exact hcontra T S hT hS hsum himT himS hagree_top
    · have himS := (Finset.mem_filter.mp h1).2
      have him_Icc := (Finset.mem_filter.mp h1).1
      have himT : (2 : ℤ) ^ imax ∉ T := fun h ↦ h2 (Finset.mem_filter.mpr ⟨him_Icc, h⟩)
      exact hcontra S T hS hT hsum.symm himS himT (fun i hi hlt ↦ (hagree_top i hi hlt).symm)
  set T_X := T \ B_hi
  set S_X := S \ B_hi
  have hTX_sub : T_X ⊆ B_X := fun a ha ↦ by
    rw [Finset.mem_sdiff] at ha
    exact (Finset.mem_union.mp (hT ha.1)).resolve_right ha.2
  have hSX_sub : S_X ⊆ B_X := fun a ha ↦ by
    rw [Finset.mem_sdiff] at ha
    exact (Finset.mem_union.mp (hS ha.1)).resolve_right ha.2
  have hsumX : ∑ a ∈ T_X, a = ∑ b ∈ S_X, b := by
    have h1 := sum_sdiff_add_sum_inter_int T B_hi
    have h2 := sum_sdiff_add_sum_inter_int S B_hi
    rw [hhi_eq] at h1
    linarith
  have hcardX : #T_X = #S_X := by
    by_cases hTXne : T_X.Nonempty
    · have hSXne : S_X.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hsumX
        have hposT : 0 < ∑ a ∈ T_X, a := Finset.sum_pos (fun a ha ↦ hpos a (hTX_sub ha)) hTXne
        linarith
      exact hadm T_X hTX_sub S_X hSX_sub hSXne hTXne hsumX
    · rw [Finset.not_nonempty_iff_eq_empty] at hTXne
      have hSX_empty : S_X = ∅ := by
        by_contra hne
        have hSXne := Finset.ne_empty_iff_nonempty.mp hne
        rw [hTXne, Finset.sum_empty] at hsumX
        have hposS : 0 < ∑ b ∈ S_X, b := Finset.sum_pos (fun b hb ↦ hpos b (hSX_sub hb)) hSXne
        linarith
      rw [hTXne, hSX_empty]
  have h1 : #T_X + #(T ∩ B_hi) = #T := Finset.card_sdiff_add_card_inter T B_hi
  have h2 : #S_X + #(S ∩ B_hi) = #S := Finset.card_sdiff_add_card_inter S B_hi
  rw [hhi_eq] at h1
  omega

/-- **Binary Core Prefix Gap-Merging Bound**:
If `D = binaryD m = {1, 2, 4, ..., 2^m}` is globally maximum admissible in `P`, and `B_X ⊆ P`
is an admissible set of positive integers with `∑_{x ∈ B_X} x < 2^k₀`, then `#B_X ≤ k₀`. -/
theorem binaryCore_prefix_admissible_bound {P B_X : Finset ℤ} {m k₀ : ℕ}
    (hmax : IsMaxAdmissible P (binaryD m))
    (hsub : B_X ⊆ P) (hpos : ∀ x ∈ B_X, 0 < x)
    (hadm : IsAdmissible B_X)
    (hsum_lt : ∑ x ∈ B_X, x < (2 : ℤ) ^ k₀) :
    #B_X ≤ k₀ := by
  by_cases hkm : k₀ ≤ m
  · set B_hi := (Finset.Icc k₀ m).image (fun i ↦ (2 : ℤ) ^ i)
    have hpow_inj : Function.Injective (fun i : ℕ ↦ (2 : ℤ) ^ i) := fun a b h ↦ by
      dsimp only at h
      have h' : (2 : ℕ) ^ a = (2 : ℕ) ^ b := by exact_mod_cast h
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h'
    have hBhi_sub : B_hi ⊆ P := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc] at hi
      exact hmax.1 (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
    have hdisj : Disjoint B_X B_hi := by
      rw [Finset.disjoint_left]
      intro x hxX hxhi
      rcases Finset.mem_image.mp hxhi with ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc] at hi
      have hle_sum : (2 : ℤ) ^ i ≤ ∑ y ∈ B_X, y :=
        Finset.single_le_sum (fun y hy ↦ le_of_lt (hpos y hy)) hxX
      have hpow_ge : (2 : ℤ) ^ k₀ ≤ (2 : ℤ) ^ i := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi.1
      linarith
    have hunion_adm := isAdmissible_union_high_powers hpos hadm hsum_lt (m := m)
    have hle := hmax.2.2 (B_X ∪ B_hi) (Finset.union_subset hsub hBhi_sub) hunion_adm
    rw [Finset.card_union_of_disjoint hdisj, card_binaryD,
      Finset.card_image_of_injective _ hpow_inj, Nat.card_Icc] at hle
    omega
  · have hle := hmax.2.2 B_X hsub hadm
    rw [card_binaryD] at hle
    omega

/-- Explicit logarithmic form of the binary core prefix bound:
if `D = binaryD m` is globally maximum admissible in `P` and `B_X ⊆ P` is a nonempty admissible
set of positive integers strictly below `2^(t + 1)`, then `#B_X ≤ t + Nat.clog 2 (#B_X) + 1`. -/
theorem binaryCore_prefix_clog_bound {P B_X : Finset ℤ} {m t : ℕ}
    (hmax : IsMaxAdmissible P (binaryD m))
    (hsub : B_X ⊆ P) (hne : B_X.Nonempty)
    (hpos : ∀ x ∈ B_X, 0 < x) (hlt : ∀ x ∈ B_X, x < (2 : ℤ) ^ (t + 1))
    (hadm : IsAdmissible B_X) :
    #B_X ≤ t + Nat.clog 2 #B_X + 1 := by
  refine binaryCore_prefix_admissible_bound hmax hsub hpos hadm ?_
  have hsum_strict : ∑ x ∈ B_X, x < ∑ _x ∈ B_X, (2 : ℤ) ^ (t + 1) :=
    Finset.sum_lt_sum_of_nonempty hne hlt
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_strict
  have hclog : #B_X ≤ 2 ^ Nat.clog 2 #B_X := Nat.le_pow_clog (by norm_num : 1 < 2) #B_X
  have hclogZ : (#B_X : ℤ) ≤ (2 : ℤ) ^ Nat.clog 2 #B_X := by exact_mod_cast hclog
  have hmul : (#B_X : ℤ) * (2 : ℤ) ^ (t + 1) ≤ (2 : ℤ) ^ (t + Nat.clog 2 #B_X + 1) := by
    calc
      (#B_X : ℤ) * (2 : ℤ) ^ (t + 1)
          ≤ (2 : ℤ) ^ Nat.clog 2 #B_X * (2 : ℤ) ^ (t + 1) :=
            mul_le_mul_of_nonneg_right hclogZ (by positivity)
      _ = (2 : ℤ) ^ (t + Nat.clog 2 #B_X + 1) := by
            rw [← pow_add]
            congr 1
            omega
  linarith

end Erdos789
