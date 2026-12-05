module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jackson P. Lautier, Vladimir Pozdnyakov, and Jun Yan, "Estimating a discrete distribution
subject to random left-truncation with an application to structured finance" (published as
"Estimating a distribution function for discrete data subject to random truncation with an
application to structured finance", https://doi.org/10.1016/j.ecosta.2023.05.005),
arXiv:2108.04854, https://arxiv.org/abs/2108.04854. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2108_04854.ConditionalLaw

/-!
# Discrete Random Left-Truncation: Product-Limit Reconstruction and Unique Recovery

This module establishes the observable hazard and reverse-hazard representations, discrete
product-limit reconstructions of the lifetime tail/survival/cdf and truncation cdf, one-to-one
equivalences between the probability mass parameterizations and hazard/reverse-hazard
parameterizations, and Woodroofe's discrete unique recovery theorem.

## Main declarations

- **Hazard and reverse-hazard representations and bounds**:
  `hazardRate_eq_margXCondPmf_div_atRiskProb`, `hazardRate_nonneg`, `hazardRate_le_one`,
  `hazardRate_top`, `hazardRate_lt_one`, `one_sub_hazardRate_pos`,
  `revHazardRate_eq_margYCondPmf_div_atRiskProb`, `revHazardRate_nonneg`, `revHazardRate_le_one`,
  `revHazardRate_bot`, `revHazardRate_lt_one`, `one_sub_revHazardRate_pos`.
- **Product-limit reconstructions**: `tailX_eq_prod_one_sub_hazardRate`,
  `survX_eq_prod_one_sub_hazardRate`, `survX_top`, `survX_pos`, `cdfX_eq_one_sub_survX`,
  `cdfX_eq_one_sub_prod_one_sub_hazardRate`, `cdfY_eq_prod_one_sub_revHazardRate`, `cdfY_top`.
- **Parameterization equivalences and unique recovery**: `pmfX_eq_hazardRate_mul_prod`,
  `pmfX_eq_hazardRate_mul_prod_Icc`, `hazardRate_eq_pmfX_div_one_sub_sum`,
  `hazardRate_eq_pmfX_div_one_sub_sum_Icc`, `pmfY_eq_revHazardRate_mul_prod`,
  `revHazardRate_eq_pmfY_div_one_sub_sum`, `eq_of_leftTruncLaw_eq`.

## Source correspondence

- `arXiv:2108.04854`, Section 2.2–2.3 (``, ``,
  ``, ``, ``, ``,
  ``): observable hazard and reverse-hazard formulas, product-limit
  reconstructions, one-to-one hazard parameterizations, and unique recovery of `(F_0, G_0)` from
  `H_*`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open MeasureTheory Set

namespace Papers.arxiv_2108_04854

private lemma survX_eq_tailX_succ (μX : Measure ℕ) (x : ℕ) :
    survX μX x = tailX μX (x + 1) := by
  rw [survX_def, tailX_def]
  rfl

private lemma tailX_eq_one_of_le {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μX]
    (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x ≤ Δ + 1) :
    tailX μX x = 1 := by
  rw [tailX_def]
  have hcompl : (Set.Ici x)ᶜ ⊆ (xSupport Δ ω : Set ℕ)ᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_Ici, Finset.mem_coe, mem_xSupport] at hz ⊢
    omega
  have hnull : μX.real (Set.Ici x)ᶜ = 0 := by
    rw [Measure.real, measure_mono_null hcompl h.hX_supp, ENNReal.toReal_zero]
  have hprob := measureReal_add_measureReal_compl (μ := μX) (s := Set.Ici x) .of_discrete
  rw [probReal_univ] at hprob
  linarith

/-! ### Hazard and reverse-hazard representations and product-limit reconstructions -/

/-- Observable ratio representation `\lambda(x) = f_*(x) / C(x)` on `xSupport Δ ω`. -/
theorem hazardRate_eq_margXCondPmf_div_atRiskProb {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x ∈ xSupport Δ ω) :
    hazardRate μX x = margXCondPmf μX μY x / atRiskProb μX μY x := by
  have hα : truncProb μX μY ≠ 0 := (truncProb_pos h).ne'
  have hG : cdfY μY x ≠ 0 := (h.cdfY_pos_of_mem_xSupport hx).ne'
  rw [hazardRate_def, margXCondPmf_eq, atRiskProb_eq]
  field_simp

/-- Nonnegativity of the discrete hazard rate. -/
lemma hazardRate_nonneg (μX : Measure ℕ) (x : ℕ) : 0 ≤ hazardRate μX x := by
  rw [hazardRate_def, pmfX_def, tailX_def]
  exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- Upper bound `\lambda(x) \le 1` for any finite lifetime measure `μX`. -/
lemma hazardRate_le_one (μX : Measure ℕ) [IsFiniteMeasure μX] (x : ℕ) :
    hazardRate μX x ≤ 1 := by
  rw [hazardRate_def]
  by_cases h0 : tailX μX x = 0
  · simp [h0]
  · have hpos : 0 < tailX μX x :=
      lt_of_le_of_ne (by rw [tailX_def]; exact measureReal_nonneg) (Ne.symm h0)
    exact (div_le_one hpos).mpr (by rw [pmfX_def, tailX_def]; exact measureReal_mono (by simp))

/-- At the upper support endpoint `ω`, the discrete hazard rate equals `1`. -/
lemma hazardRate_top {Δ m ω : ℕ} {μX μY : Measure ℕ} (h : IsLeftTruncSupport Δ m ω μX μY) :
    hazardRate μX ω = 1 := by
  rw [hazardRate_def, tailX_top_eq_pmfX h, pmfX_def]
  exact div_self h.hX_top_pos.ne'

/-- Strictly below `ω`, the discrete hazard rate is strictly less than `1`. -/
lemma hazardRate_lt_one {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsFiniteMeasure μX]
    (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x < ω) :
    hazardRate μX x < 1 := by
  have htail_succ : 0 < tailX μX (x + 1) := h.tailX_pos hx
  have hsum := tailX_add_one_add_pmfX (μX := μX) x
  have hpmf_nn : 0 ≤ pmfX μX x := by rw [pmfX_def]; exact measureReal_nonneg
  rw [hazardRate_def, div_lt_one (by linarith)]
  linarith

/-- Strictly below `ω`, `1 - hazardRate μX x` is strictly positive. -/
lemma one_sub_hazardRate_pos {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsFiniteMeasure μX]
    (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x < ω) :
    0 < 1 - hazardRate μX x :=
  sub_pos.mpr (hazardRate_lt_one h hx)

/-- Observable ratio representation `\beta(y) = g_*(y) / C(y)` on `ySupport Δ m`. -/
theorem revHazardRate_eq_margYCondPmf_div_atRiskProb {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) {y : ℕ} (hy : y ∈ ySupport Δ m) :
    revHazardRate μY y = margYCondPmf μX μY y / atRiskProb μX μY y := by
  have hα : truncProb μX μY ≠ 0 := (truncProb_pos h).ne'
  have hT : tailX μX y ≠ 0 := (h.tailX_pos_of_mem_ySupport hy).ne'
  rw [revHazardRate_def, margYCondPmf_eq, atRiskProb_eq]
  field_simp

/-- Nonnegativity of the discrete reverse hazard rate. -/
lemma revHazardRate_nonneg (μY : Measure ℕ) (y : ℕ) : 0 ≤ revHazardRate μY y := by
  rw [revHazardRate_def, pmfY_def, cdfY_def]
  exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- Upper bound `\beta(y) \le 1` for any finite truncation measure `μY`. -/
lemma revHazardRate_le_one (μY : Measure ℕ) [IsFiniteMeasure μY] (y : ℕ) :
    revHazardRate μY y ≤ 1 := by
  rw [revHazardRate_def]
  by_cases h0 : cdfY μY y = 0
  · simp [h0]
  · have hpos : 0 < cdfY μY y :=
      lt_of_le_of_ne (by rw [cdfY_def]; exact measureReal_nonneg) (Ne.symm h0)
    exact (div_le_one hpos).mpr (by rw [pmfY_def, cdfY_def]; exact measureReal_mono (by simp))

/-- At the lower truncation endpoint `Δ + 1`, the reverse hazard rate equals `1`. -/
lemma revHazardRate_bot {Δ m ω : ℕ} {μX μY : Measure ℕ} (h : IsLeftTruncSupport Δ m ω μX μY) :
    revHazardRate μY (Δ + 1) = 1 := by
  rw [revHazardRate_def, cdfY_bot_eq_pmfY h, pmfY_def]
  exact div_self h.hY_bot_pos.ne'

/-- On `yTestSupport Δ m`, the reverse hazard rate is strictly less than `1`. -/
lemma revHazardRate_lt_one {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsFiniteMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) {y : ℕ} (hy : y ∈ yTestSupport Δ m) :
    revHazardRate μY y < 1 := by
  have hy_ge : Δ + 2 ≤ y := (mem_yTestSupport.mp hy).1
  have hcdf_pred : 0 < cdfY μY (y - 1) := h.cdfY_pos (by omega)
  have hsum := cdfY_sub_one_add_pmfY (μY := μY) (y := y) (by omega)
  have hpmf_nn : 0 ≤ pmfY μY y := by rw [pmfY_def]; exact measureReal_nonneg
  rw [revHazardRate_def, div_lt_one (by linarith)]
  linarith

/-- On `yTestSupport Δ m`, `1 - revHazardRate μY y` is strictly positive. -/
lemma one_sub_revHazardRate_pos {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsFiniteMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) {y : ℕ} (hy : y ∈ yTestSupport Δ m) :
    0 < 1 - revHazardRate μY y :=
  sub_pos.mpr (revHazardRate_lt_one h hy)

/-- Discrete product-limit reconstruction of `tailX` from `hazardRate` for `x ≤ ω + 1`. -/
theorem tailX_eq_prod_one_sub_hazardRate {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x ≤ ω + 1) :
    tailX μX x = ∏ k ∈ Finset.Ico (Δ + 1) x, (1 - hazardRate μX k) := by
  induction x with
  | zero =>
    rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
    exact tailX_eq_one_of_le h (Nat.zero_le _)
  | succ z ih =>
    by_cases hz : z < Δ + 1
    · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
      exact tailX_eq_one_of_le h hz
    · push Not at hz
      have hz_le : z ≤ ω := by omega
      rw [Finset.prod_Ico_succ_top hz, ← ih (by omega), hazardRate_def]
      have hpos : tailX μX z ≠ 0 := (h.tailX_pos hz_le).ne'
      have hstep := tailX_add_one_add_pmfX (μX := μX) z
      field_simp
      linarith

/-- Discrete product-limit reconstruction of `survX` from `hazardRate` for `x ≤ ω`. -/
theorem survX_eq_prod_one_sub_hazardRate {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x ≤ ω) :
    survX μX x = ∏ k ∈ Finset.Icc (Δ + 1) x, (1 - hazardRate μX k) := by
  have hIcc : Finset.Icc (Δ + 1) x = Finset.Ico (Δ + 1) (x + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [survX_eq_tailX_succ, hIcc]
  exact tailX_eq_prod_one_sub_hazardRate h (Nat.add_le_add_right hx 1)

/-- At the upper endpoint `ω`, `survX μX ω = 0`. -/
lemma survX_top {Δ m ω : ℕ} {μX μY : Measure ℕ} (h : IsLeftTruncSupport Δ m ω μX μY) :
    survX μX ω = 0 := by
  rw [survX_def, Measure.real]
  have hsub : Set.Ioi ω ⊆ (xSupport Δ ω : Set ℕ)ᶜ := by
    intro x hx
    simp only [Set.mem_Ioi, Set.mem_compl_iff, Finset.mem_coe, mem_xSupport] at hx ⊢
    omega
  rw [measure_mono_null hsub h.hX_supp, ENNReal.toReal_zero]

/-- Strictly below `ω`, `survX μX x` is strictly positive. -/
lemma survX_pos {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsFiniteMeasure μX]
    (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x < ω) :
    0 < survX μX x := by
  rw [survX_eq_tailX_succ]; exact h.tailX_pos hx

/-- Complement relation `F(x) = 1 - S(x)` for any probability measure `μX` on `ℕ`. -/
lemma cdfX_eq_one_sub_survX (μX : Measure ℕ) [IsProbabilityMeasure μX] (x : ℕ) :
    cdfX μX x = 1 - survX μX x := by
  rw [cdfX_def, survX_def]
  have hprob := measureReal_add_measureReal_compl (μ := μX) (s := Set.Iic x) .of_discrete
  rw [Set.compl_Iic, probReal_univ] at hprob
  linarith

/-- Product-limit representation `F(x) = 1 - \prod_{k = \Delta + 1}^x (1 - \lambda(k))` for
`x ≤ ω`. -/
theorem cdfX_eq_one_sub_prod_one_sub_hazardRate {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x ≤ ω) :
    cdfX μX x = 1 - ∏ k ∈ Finset.Icc (Δ + 1) x, (1 - hazardRate μX k) := by
  rw [cdfX_eq_one_sub_survX, survX_eq_prod_one_sub_hazardRate h hx]

/-- At the upper truncation endpoint `Δ + m`, `cdfY μY (Δ + m) = 1`. -/
lemma cdfY_top {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    cdfY μY (Δ + m) = 1 := by
  rw [cdfY_def]
  have hcompl : (Set.Iic (Δ + m))ᶜ ⊆ (ySupport Δ m : Set ℕ)ᶜ := by
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_Iic, Finset.mem_coe, mem_ySupport] at hy ⊢
    omega
  have hnull : μY.real (Set.Iic (Δ + m))ᶜ = 0 := by
    rw [Measure.real, measure_mono_null hcompl h.hY_supp, ENNReal.toReal_zero]
  have hprob := measureReal_add_measureReal_compl (μ := μY) (s := Set.Iic (Δ + m)) .of_discrete
  rw [probReal_univ] at hprob
  linarith

/-- Reverse product-limit reconstruction `G(y) = \prod_{k = y + 1}^{\Delta + m} (1 - \beta(k))` for
`Δ + 1 ≤ y ≤ Δ + m`. -/
theorem cdfY_eq_prod_one_sub_revHazardRate {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μY] (h : IsLeftTruncSupport Δ m ω μX μY) {y : ℕ}
    (hy₁ : Δ + 1 ≤ y) (hy₂ : y ≤ Δ + m) :
    cdfY μY y = ∏ k ∈ Finset.Ioc y (Δ + m), (1 - revHazardRate μY k) := by
  suffices ∀ d z, Δ + 1 ≤ z → z + d = Δ + m →
      cdfY μY z = ∏ k ∈ Finset.Ioc z (Δ + m), (1 - revHazardRate μY k) from
    this (Δ + m - y) y hy₁ (by omega)
  intro d
  induction d with
  | zero =>
    intro z _ hzd
    have hz : z = Δ + m := by omega
    rw [hz, Finset.Ioc_self, Finset.prod_empty, cdfY_top h]
  | succ d ih =>
    intro z hz₁ hzd
    have hIoc : Finset.Ioc z (Δ + m) = insert (z + 1) (Finset.Ioc (z + 1) (Δ + m)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.prod_insert (by simp), ← ih (z + 1) (Nat.le_succ_of_le hz₁) (by omega),
      revHazardRate_def]
    have hpos : cdfY μY (z + 1) ≠ 0 := (h.cdfY_pos (Nat.le_succ_of_le hz₁)).ne'
    have hstep := cdfY_sub_one_add_pmfY (μY := μY) (y := z + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    field_simp
    linarith

/-! ### Equivalence between pmf and hazard / reverse-hazard parameterizations -/

section HazardParamX

variable {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μX]

/-- Forward parameterization `f(u) = \lambda(u) \prod_{k = \Delta + 1}^{u - 1} (1 - \lambda(k))` on
`xSupport Δ ω`. -/
lemma pmfX_eq_hazardRate_mul_prod (h : IsLeftTruncSupport Δ m ω μX μY) {u : ℕ}
    (hu : u ∈ xSupport Δ ω) :
    pmfX μX u = hazardRate μX u * ∏ k ∈ Finset.Ico (Δ + 1) u, (1 - hazardRate μX k) := by
  have hu_le : u ≤ ω := (mem_xSupport.mp hu).2
  rw [← tailX_eq_prod_one_sub_hazardRate h (hu_le.trans (Nat.le_succ ω)), hazardRate_def,
    div_mul_cancel₀ _ (h.tailX_pos hu_le).ne']

/-- Full-prefix variant `f(u) = \lambda(u) \prod_{k = 1}^{u - 1} (1 - \lambda(k))` on
`xSupport Δ ω`, since `\lambda(k) = 0` for `1 ≤ k ≤ \Delta`. -/
lemma pmfX_eq_hazardRate_mul_prod_Icc (h : IsLeftTruncSupport Δ m ω μX μY) {u : ℕ}
    (hu : u ∈ xSupport Δ ω) :
    pmfX μX u = hazardRate μX u * ∏ k ∈ Finset.Icc 1 (u - 1), (1 - hazardRate μX k) := by
  rw [pmfX_eq_hazardRate_mul_prod h hu]
  congr 1
  have hu_ge : Δ + 1 ≤ u := (mem_xSupport.mp hu).1
  refine Finset.prod_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
  · simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega
  · simp only [Finset.mem_Icc, Finset.mem_Ico] at hk hnot
    rw [hazardRate_def, h.pmfX_eq_zero_of_notMem (by rw [mem_xSupport]; omega), zero_div, sub_zero]

/-- Inverse parameterization `\lambda(u) = f(u) / (1 - \sum_{k = \Delta + 1}^{u - 1} f(k))` on
`xSupport Δ ω`. -/
lemma hazardRate_eq_pmfX_div_one_sub_sum (h : IsLeftTruncSupport Δ m ω μX μY) {u : ℕ}
    (hu : u ∈ xSupport Δ ω) :
    hazardRate μX u = pmfX μX u / (1 - ∑ k ∈ Finset.Ico (Δ + 1) u, pmfX μX k) := by
  rw [hazardRate_def]
  congr 1
  have hu_mem := mem_xSupport.mp hu
  have htot := h.sum_pmfX
  have htail := h.measureReal_eq_sum_pmfX (Set.Ici u)
  rw [← tailX_def] at htail
  have hsplit : xSupport Δ ω = Finset.Ico (Δ + 1) u ∪ Finset.Icc u ω := by
    ext k; simp only [mem_xSupport, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Ico (Δ + 1) u) (Finset.Icc u ω) := by
    rw [Finset.disjoint_left]; intro k hk₁ hk₂
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hk₁ hk₂; omega
  have htail_eq : tailX μX u = ∑ k ∈ Finset.Icc u ω, pmfX μX k := by
    rw [htail, hsplit, Finset.sum_union hdisj]
    have h0 : ∑ k ∈ Finset.Ico (Δ + 1) u, (Set.Ici u).indicator (pmfX μX) k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hku : k ∉ Set.Ici u := by simp only [Finset.mem_Ico, Set.mem_Ici] at hk ⊢; omega
        simp [hku]
    have h1 : ∑ k ∈ Finset.Icc u ω, (Set.Ici u).indicator (pmfX μX) k =
        ∑ k ∈ Finset.Icc u ω, pmfX μX k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).1]
    rw [h0, h1, zero_add]
  rw [hsplit, Finset.sum_union hdisj, ← htail_eq] at htot
  linarith

/-- Full-prefix inverse parameterization `\lambda(u) = f(u) / (1 - \sum_{k = 1}^{u - 1} f(k))` on
`xSupport Δ ω`. -/
lemma hazardRate_eq_pmfX_div_one_sub_sum_Icc (h : IsLeftTruncSupport Δ m ω μX μY) {u : ℕ}
    (hu : u ∈ xSupport Δ ω) :
    hazardRate μX u = pmfX μX u / (1 - ∑ k ∈ Finset.Icc 1 (u - 1), pmfX μX k) := by
  rw [hazardRate_eq_pmfX_div_one_sub_sum h hu]
  congr 2
  have hu_ge : Δ + 1 ≤ u := (mem_xSupport.mp hu).1
  refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
  · simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega
  · simp only [Finset.mem_Icc, Finset.mem_Ico] at hk hnot
    exact h.pmfX_eq_zero_of_notMem (by rw [mem_xSupport]; omega)

end HazardParamX

section RevHazardParamY

variable {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μY]

/-- Reverse parameterization `g(v) = \beta(v) \prod_{k = v + 1}^{\Delta + m} (1 - \beta(k))` on
`ySupport Δ m`. -/
lemma pmfY_eq_revHazardRate_mul_prod (h : IsLeftTruncSupport Δ m ω μX μY) {v : ℕ}
    (hv : v ∈ ySupport Δ m) :
    pmfY μY v = revHazardRate μY v * ∏ k ∈ Finset.Ioc v (Δ + m), (1 - revHazardRate μY k) := by
  have hv_mem := mem_ySupport.mp hv
  rw [← cdfY_eq_prod_one_sub_revHazardRate h hv_mem.1 hv_mem.2, revHazardRate_def,
    div_mul_cancel₀ _ (h.cdfY_pos hv_mem.1).ne']

/-- Inverse reverse parameterization `\beta(v) = g(v) / (1 - \sum_{k = v + 1}^{\Delta + m} g(k))`
on `ySupport Δ m`. -/
lemma revHazardRate_eq_pmfY_div_one_sub_sum (h : IsLeftTruncSupport Δ m ω μX μY) {v : ℕ}
    (hv : v ∈ ySupport Δ m) :
    revHazardRate μY v = pmfY μY v / (1 - ∑ k ∈ Finset.Ioc v (Δ + m), pmfY μY k) := by
  rw [revHazardRate_def]
  congr 1
  have hv_mem := mem_ySupport.mp hv
  have htot := h.sum_pmfY
  have hcdf := h.measureReal_eq_sum_pmfY (Set.Iic v)
  rw [← cdfY_def] at hcdf
  have hsplit : ySupport Δ m = Finset.Icc (Δ + 1) v ∪ Finset.Ioc v (Δ + m) := by
    ext k; simp only [mem_ySupport, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc (Δ + 1) v) (Finset.Ioc v (Δ + m)) := by
    rw [Finset.disjoint_left]; intro k hk₁ hk₂
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk₁ hk₂; omega
  have hcdf_eq : cdfY μY v = ∑ k ∈ Finset.Icc (Δ + 1) v, pmfY μY k := by
    rw [hcdf, hsplit, Finset.sum_union hdisj]
    have h1 : ∑ k ∈ Finset.Icc (Δ + 1) v, (Set.Iic v).indicator (pmfY μY) k =
        ∑ k ∈ Finset.Icc (Δ + 1) v, pmfY μY k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).2]
    have h0 : ∑ k ∈ Finset.Ioc v (Δ + m), (Set.Iic v).indicator (pmfY μY) k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkv : k ∉ Set.Iic v := by simp only [Finset.mem_Ioc, Set.mem_Iic] at hk ⊢; omega
        simp [hkv]
    rw [h1, h0, add_zero]
  rw [hsplit, Finset.sum_union hdisj, ← hcdf_eq] at htot
  linarith

end RevHazardParamY

/-! ### Woodroofe discrete unique recovery theorem -/

/-- Unique recovery of both underlying probability laws `(μX, μY)` satisfying `IsLeftTruncSupport`
from the observable left-truncated joint distribution `leftTruncLaw μX μY`. -/
theorem eq_of_leftTruncLaw_eq {Δ m ω : ℕ} {μX₁ μY₁ μX₂ μY₂ : Measure ℕ}
    [IsProbabilityMeasure μX₁] [IsProbabilityMeasure μY₁]
    [IsProbabilityMeasure μX₂] [IsProbabilityMeasure μY₂]
    (h₁ : IsLeftTruncSupport Δ m ω μX₁ μY₁) (h₂ : IsLeftTruncSupport Δ m ω μX₂ μY₂)
    (hEq : leftTruncLaw μX₁ μY₁ = leftTruncLaw μX₂ μY₂) :
    μX₁ = μX₂ ∧ μY₁ = μY₂ := by
  have hmargX : ∀ z, margXCondPmf μX₁ μY₁ z = margXCondPmf μX₂ μY₂ z := fun z ↦ by
    rw [margXCondPmf_def, margXCondPmf_def, hEq]
  have hmargY : ∀ z, margYCondPmf μX₁ μY₁ z = margYCondPmf μX₂ μY₂ z := fun z ↦ by
    rw [margYCondPmf_def, margYCondPmf_def, hEq]
  have hatRisk : ∀ z, atRiskProb μX₁ μY₁ z = atRiskProb μX₂ μY₂ z := fun z ↦ by
    rw [atRiskProb_def, atRiskProb_def, hEq]
  have hhaz : ∀ x ∈ xSupport Δ ω, hazardRate μX₁ x = hazardRate μX₂ x := fun x hx ↦ by
    rw [hazardRate_eq_margXCondPmf_div_atRiskProb h₁ hx,
      hazardRate_eq_margXCondPmf_div_atRiskProb h₂ hx, hmargX x, hatRisk x]
  have hrev : ∀ y ∈ ySupport Δ m, revHazardRate μY₁ y = revHazardRate μY₂ y := fun y hy ↦ by
    rw [revHazardRate_eq_margYCondPmf_div_atRiskProb h₁ hy,
      revHazardRate_eq_margYCondPmf_div_atRiskProb h₂ hy, hmargY y, hatRisk y]
  constructor
  · refine Measure.ext_of_singleton fun u ↦ ?_
    have hpmf : pmfX μX₁ u = pmfX μX₂ u := by
      by_cases hu : u ∈ xSupport Δ ω
      · rw [pmfX_eq_hazardRate_mul_prod h₁ hu, pmfX_eq_hazardRate_mul_prod h₂ hu, hhaz u hu]
        refine congrArg _ (Finset.prod_congr rfl fun k hk ↦ ?_)
        rw [hhaz k (by simp only [Finset.mem_Ico, mem_xSupport] at hk hu ⊢; omega)]
      · rw [h₁.pmfX_eq_zero_of_notMem hu, h₂.pmfX_eq_zero_of_notMem hu]
    rw [pmfX_def, pmfX_def, Measure.real, Measure.real] at hpmf
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μX₁ {u}) (measure_ne_top μX₂ {u})).mp hpmf
  · refine Measure.ext_of_singleton fun v ↦ ?_
    have hpmf : pmfY μY₁ v = pmfY μY₂ v := by
      by_cases hv : v ∈ ySupport Δ m
      · rw [pmfY_eq_revHazardRate_mul_prod h₁ hv, pmfY_eq_revHazardRate_mul_prod h₂ hv, hrev v hv]
        refine congrArg _ (Finset.prod_congr rfl fun k hk ↦ ?_)
        rw [hrev k (by simp only [Finset.mem_Ioc, mem_ySupport] at hk hv ⊢; omega)]
      · rw [h₁.pmfY_eq_zero_of_notMem hv, h₂.pmfY_eq_zero_of_notMem hv]
    rw [pmfY_def, pmfY_def, Measure.real, Measure.real] at hpmf
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μY₁ {v}) (measure_ne_top μY₂ {v})).mp hpmf

end Papers.arxiv_2108_04854
