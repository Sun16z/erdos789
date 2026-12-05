/-
Drop-in proof patch for `erdos_789.variants.isBigO_sq` in
`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/789.lean`.

Target theorem in `FormalConjectures/ErdosProblems/789.lean`:
  @[category research solved, AMS 5]
  theorem erdos_789.variants.isBigO_sq :
      (fun n ↦ (subsetSumThreshold n : ℝ)) =O[atTop] fun n ↦ √n

Verified in standalone project `Erdos789/UpperBound.lean` (Lean 4.37.0-rc1):
- 0 sorry, 0 admit, 0 native_decide
- Axioms: [propext, Classical.choice, Quot.sound]
- Explicit bound proved: `h(n)^2 ≤ 6 * n` and `h(n) ≤ √6 * √n` for all `n : ℕ`.
-/

-- Note: Inside `FormalConjectures/ErdosProblems/789.lean` (which already imports
-- `FormalConjecturesUtil`, opens `Filter`, `Asymptotics`, `Finset`, and is inside
-- `namespace Erdos789`), the private helper section below proves
-- `erdos_789.variants.isBigO_sq` with zero external dependencies beyond Mathlib.

section StrausUpperBound

private def layerSums (B : Finset ℤ) (r : ℕ) : Finset ℤ :=
  (B.powersetCard r).image (fun S ↦ ∑ x ∈ S, x)

private def chainPos (k r t : ℕ) (hr : r ≤ k) (j : Fin r) : Fin k :=
  ⟨j.1 + min (k - r) (t - (r - 1 - j.1) * (k - r)), by
    have hj : j.1 < r := j.2
    have hmin : min (k - r) (t - (r - 1 - j.1) * (k - r)) ≤ k - r := min_le_left _ _
    omega⟩

private lemma chainPos_strictMono (k r t : ℕ) (hr : r ≤ k) :
    StrictMono (chainPos k r t hr) := by
  intro j₁ j₂ hj
  change j₁.1 + min (k - r) (t - (r - 1 - j₁.1) * (k - r)) <
    j₂.1 + min (k - r) (t - (r - 1 - j₂.1) * (k - r))
  have hmul : (r - 1 - j₂.1) * (k - r) ≤ (r - 1 - j₁.1) * (k - r) :=
    Nat.mul_le_mul_right (k - r) (by omega)
  have hsub : t - (r - 1 - j₁.1) * (k - r) ≤ t - (r - 1 - j₂.1) * (k - r) :=
    Nat.sub_le_sub_left hmul t
  have hmin : min (k - r) (t - (r - 1 - j₁.1) * (k - r)) ≤
      min (k - r) (t - (r - 1 - j₂.1) * (k - r)) :=
    min_le_min_left (k - r) hsub
  omega

private lemma chainPos_mono_t (k r : ℕ) (hr : r ≤ k) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (j : Fin r) :
    chainPos k r t₁ hr j ≤ chainPos k r t₂ hr j := by
  change j.1 + min (k - r) (t₁ - (r - 1 - j.1) * (k - r)) ≤
    j.1 + min (k - r) (t₂ - (r - 1 - j.1) * (k - r))
  have hsub : t₁ - (r - 1 - j.1) * (k - r) ≤ t₂ - (r - 1 - j.1) * (k - r) :=
    Nat.sub_le_sub_right ht _
  have hmin : min (k - r) (t₁ - (r - 1 - j.1) * (k - r)) ≤
      min (k - r) (t₂ - (r - 1 - j.1) * (k - r)) :=
    min_le_min_left (k - r) hsub
  omega

private lemma exists_chainPos_lt (k r : ℕ) (hr : r ≤ k) {t₁ t₂ : ℕ}
    (ht : t₁ < t₂) (ht₂ : t₂ ≤ r * (k - r)) :
    ∃ j : Fin r, chainPos k r t₁ hr j < chainPos k r t₂ hr j := by
  obtain ⟨d, hd_eq⟩ : ∃ d, d = k - r := ⟨k - r, rfl⟩
  rw [← hd_eq] at ht₂
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.mul_zero] at ht₂
    omega
  have ht₁_lt : t₁ < r * d := lt_of_lt_of_le ht ht₂
  obtain ⟨q, hq_eq⟩ : ∃ q, q = t₁ / d := ⟨t₁ / d, rfl⟩
  have hq_lt : q < r := by
    rw [hq_eq, Nat.div_lt_iff_lt_mul hd]
    simpa [Nat.mul_comm] using ht₁_lt
  refine ⟨⟨r - 1 - q, by omega⟩, ?_⟩
  change (r - 1 - q) + min (k - r) (t₁ - (r - 1 - (r - 1 - q)) * (k - r)) <
    (r - 1 - q) + min (k - r) (t₂ - (r - 1 - (r - 1 - q)) * (k - r))
  rw [← hd_eq]
  have hidx : r - 1 - (r - 1 - q) = q := by omega
  rw [hidx]
  have hqd_le : q * d ≤ t₁ := by
    rw [hq_eq]
    simpa [Nat.mul_comm] using Nat.mul_div_le t₁ d
  have hlt_qd : t₁ < q * d + d := by
    have hrem : t₁ % d < d := Nat.mod_lt t₁ hd
    have hdiv : d * q + t₁ % d = t₁ := by
      rw [hq_eq]
      exact Nat.div_add_mod t₁ d
    nlinarith
  have hsub1 : t₁ - q * d < d := by omega
  have hmin1 : min d (t₁ - q * d) = t₁ - q * d := min_eq_right (le_of_lt hsub1)
  have hsub2 : t₁ - q * d < t₂ - q * d := by omega
  have hmin2 : t₁ - q * d < min d (t₂ - q * d) := lt_min hsub1 hsub2
  omega

private lemma card_layerSums_ge (B : Finset ℤ) (r : ℕ) (hr : r ≤ #B) :
    r * (#B - r) + 1 ≤ #(layerSums B r) := by
  set k := #B
  let b : Fin k ↪o ℤ := B.orderEmbOfFin rfl
  let f : Fin (r * (k - r) + 1) → ℤ :=
    fun t ↦ ∑ j : Fin r, b (chainPos k r t.1 hr j)
  have hf_strict : StrictMono f := by
    intro t₁ t₂ ht
    have ht_nat : t₁.1 < t₂.1 := ht
    have ht₂_le : t₂.1 ≤ r * (k - r) := Nat.lt_succ_iff.mp t₂.2
    obtain ⟨j₀, hj₀⟩ := exists_chainPos_lt k r hr ht_nat ht₂_le
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · exact b.monotone (chainPos_mono_t k r hr (le_of_lt ht_nat) j)
    · exact b.strictMono hj₀
  have hf_mem : ∀ t : Fin (r * (k - r) + 1), f t ∈ layerSums B r := by
    intro t
    let g : Fin r → ℤ := fun j ↦ b (chainPos k r t.1 hr j)
    have hg_inj : Function.Injective g := b.injective.comp (chainPos_strictMono k r t.1 hr).injective
    let S : Finset ℤ := Finset.univ.image g
    rw [layerSums, Finset.mem_image]
    refine ⟨S, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact B.orderEmbOfFin_mem rfl (chainPos k r t.1 hr j)
      · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hg_inj h)]
  have hcard : #(Finset.univ : Finset (Fin (r * (k - r) + 1))) ≤ #(layerSums B r) :=
    Finset.card_le_card_of_injOn f (fun t _ ↦ hf_mem t)
      (fun t₁ _ t₂ _ h ↦ hf_strict.injective h)
  simpa using hcard

private lemma pairwiseDisjoint_layerSums (B : Finset ℤ)
    (hsep : ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → #T = #S) :
    (Finset.Icc 1 #B : Set ℕ).PairwiseDisjoint (layerSums B) := by
  intro r₁ hr₁ r₂ hr₂ hne
  rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
  change Disjoint (layerSums B r₁) (layerSums B r₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [layerSums, Finset.mem_image] at hx₁ hx₂
  rcases hx₁ with ⟨T, hT, hTx⟩
  rcases hx₂ with ⟨S, hS, hSx⟩
  rw [Finset.mem_powersetCard] at hT hS
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hcard_eq : #T = #S := hsep T hT.1 S hS.1 hSne hTne (hTx.trans hSx.symm)
  exact hne (by omega)

private lemma layerSums_subset_Icc (n : ℕ) (B : Finset ℤ) (hB : B ⊆ Finset.Icc (1 : ℤ) n)
    (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ #B) :
    layerSums B r ⊆ Finset.Icc (1 : ℤ) ((#B : ℤ) * n) := by
  intro x hx
  rw [layerSums, Finset.mem_image] at hx
  rcases hx with ⟨S, hS, rfl⟩
  rw [Finset.mem_powersetCard] at hS
  rw [Finset.mem_Icc]
  have hS_pos : ∀ a ∈ S, (1 : ℤ) ≤ a := fun a ha ↦ (Finset.mem_Icc.mp (hB (hS.1 ha))).1
  have hS_le : ∀ a ∈ S, a ≤ (n : ℤ) := fun a ha ↦ (Finset.mem_Icc.mp (hB (hS.1 ha))).2
  constructor
  · calc
      (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
      _ = ∑ _a ∈ S, (1 : ℤ) := by simp [hS.2]
      _ ≤ ∑ a ∈ S, a := Finset.sum_le_sum hS_pos
  · calc
      ∑ a ∈ S, a ≤ ∑ _a ∈ S, (n : ℤ) := Finset.sum_le_sum hS_le
      _ = (r : ℤ) * n := by simp [hS.2]
      _ ≤ (#B : ℤ) * n := by
        have hr_le : (r : ℤ) ≤ (#B : ℤ) := by exact_mod_cast hrk
        exact mul_le_mul_of_nonneg_right hr_le (Nat.cast_nonneg n)

private lemma two_mul_sum_Icc (k : ℕ) :
    2 * ∑ r ∈ Finset.Icc 1 k, r = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.mul_add, ih]
    ring

private lemma six_mul_sum_layer_bound (k : ℕ) :
    6 * ∑ r ∈ Finset.Icc 1 k, (r * (k - r) + 1) = k ^ 3 + 5 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hsplit : ∑ r ∈ Finset.Icc 1 k, (r * (k + 1 - r) + 1) =
        (∑ r ∈ Finset.Icc 1 k, (r * (k - r) + 1)) + ∑ r ∈ Finset.Icc 1 k, r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      have hsub : k + 1 - r = (k - r) + 1 := by omega
      rw [hsub]
      ring
    rw [hsplit]
    have htri := two_mul_sum_Icc k
    calc
      6 * ((∑ r ∈ Finset.Icc 1 k, (r * (k - r) + 1)) + (∑ r ∈ Finset.Icc 1 k, r) +
          ((k + 1) * (k + 1 - (k + 1)) + 1))
          = 6 * (∑ r ∈ Finset.Icc 1 k, (r * (k - r) + 1)) +
            3 * (2 * ∑ r ∈ Finset.Icc 1 k, r) + 6 := by
              rw [Nat.sub_self, Nat.mul_zero]
              ring
      _ = (k ^ 3 + 5 * k) + 3 * (k * (k + 1)) + 6 := by rw [ih, htri]
      _ = (k + 1) ^ 3 + 5 * (k + 1) := by ring

private lemma card_sq_le_six_mul_of_subset_Icc (n : ℕ) (B : Finset ℤ)
    (hB : B ⊆ Finset.Icc (1 : ℤ) n)
    (hsep : ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → #T = #S) :
    (#B) ^ 2 ≤ 6 * n := by
  set k := #B
  by_cases hk : k = 0
  · simp [hk]
  · have hdisj := pairwiseDisjoint_layerSums B hsep
    have hbiUnion_sub :
        (Finset.Icc 1 k).biUnion (layerSums B) ⊆ Finset.Icc (1 : ℤ) ((k : ℤ) * n) := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hxr⟩
      rw [Finset.mem_Icc] at hr
      exact layerSums_subset_Icc n B hB r hr.1 hr.2 hxr
    have hcard_Icc : #(Finset.Icc (1 : ℤ) ((k : ℤ) * n)) = k * n := by
      rw [Int.card_Icc]
      have h : ((k : ℤ) * (n : ℤ) + 1 - 1) = ((k * n : ℕ) : ℤ) := by push_cast; ring
      rw [h, Int.toNat_natCast]
    have hsum_le : ∑ r ∈ Finset.Icc 1 k, (r * (k - r) + 1) ≤ k * n := by
      calc
        ∑ r ∈ Finset.Icc 1 k, (r * (k - r) + 1)
            ≤ ∑ r ∈ Finset.Icc 1 k, #(layerSums B r) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              rw [Finset.mem_Icc] at hr
              exact card_layerSums_ge B r hr.2
        _ = #((Finset.Icc 1 k).biUnion (layerSums B)) := (Finset.card_biUnion hdisj).symm
        _ ≤ #(Finset.Icc (1 : ℤ) ((k : ℤ) * n)) := Finset.card_le_card hbiUnion_sub
        _ = k * n := hcard_Icc
    have hmul6 : k ^ 3 + 5 * k ≤ 6 * (k * n) := by
      rw [← six_mul_sum_layer_bound k]
      exact Nat.mul_le_mul_left 6 hsum_le
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hfac : k * (k ^ 2 + 5) ≤ k * (6 * n) := by
      calc
        k * (k ^ 2 + 5) = k ^ 3 + 5 * k := by ring
        _ ≤ 6 * (k * n) := hmul6
        _ = k * (6 * n) := by ring
    have hsq5 : k ^ 2 + 5 ≤ 6 * n := Nat.le_of_mul_le_mul_left hfac hk_pos
    omega

private lemma subsetSumThreshold_sq_le (n : ℕ) : (subsetSumThreshold n) ^ 2 ≤ 6 * n := by
  have hne : ({ m | IsSubsetSumSeparatingCard n m } : Set ℕ).Nonempty := by
    refine ⟨0, fun A _ ↦ ⟨∅, Finset.empty_subset A, le_rfl, ?_⟩⟩
    intro T _ S hS hSne _ _
    rw [Finset.subset_empty.mp hS] at hSne
    exact (Finset.not_nonempty_empty hSne).elim
  have hle_sqrt : subsetSumThreshold n ≤ Nat.sqrt (6 * n) := by
    refine csSup_le hne ?_
    intro m hm
    let A : Finset ℤ := Finset.Icc (1 : ℤ) n
    have hA : #A = n := by
      rw [Int.card_Icc]
      have h1 : ((n : ℤ) + 1 - 1) = (n : ℤ) := by ring
      rw [h1, Int.toNat_natCast]
    obtain ⟨B, hBA, hmB, hsep⟩ := hm A hA
    have hBsq : (#B) ^ 2 ≤ 6 * n := card_sq_le_six_mul_of_subset_Icc n B hBA hsep
    exact Nat.le_sqrt.mpr (by simpa [sq] using le_trans (Nat.pow_le_pow_left hmB 2) hBsq)
  calc
    (subsetSumThreshold n) ^ 2 ≤ (Nat.sqrt (6 * n)) ^ 2 := Nat.pow_le_pow_left hle_sqrt 2
    _ ≤ 6 * n := by simpa [sq] using Nat.sqrt_le (6 * n)

end StrausUpperBound

/-- Straus [Str66] proved that $h(n) \ll \sqrt{n}$. -/
@[category research solved, AMS 5]
theorem erdos_789.variants.isBigO_sq :
    (fun n ↦ (subsetSumThreshold n : ℝ)) =O[atTop] fun n ↦ √n := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt 6) ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : ((subsetSumThreshold n : ℝ)) ^ 2 ≤ (Real.sqrt 6 * Real.sqrt n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt (Nat.cast_nonneg n)]
    exact_mod_cast subsetSumThreshold_sq_le n
  have hnonneg : (0 : ℝ) ≤ Real.sqrt 6 * Real.sqrt n := by positivity
  nlinarith [sq_nonneg ((subsetSumThreshold n : ℝ) - Real.sqrt 6 * Real.sqrt n)]
