module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Jianfeng Yao, Wangjun Yuan,
   "On spectral distribution of sample covariance matrices from large dimensional and large
   k-fold tensor products", arXiv:2112.05995, https://arxiv.org/abs/2112.05995, DOI:
   https://doi.org/10.1214/22-ejp825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2112_05995.Defs
public import Papers.arxiv_2112_05995.TensorExpectations
public import Papers.arxiv_2112_05995.VarianceBounds
public import Papers.arxiv_2112_05995.SpectralTightness
public import Papers.arxiv_2112_05995.MomentProperties
public import Papers.arxiv_2112_05995.SpectralMoments
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Papers.arxiv_2112_05995.CentralizationRank

/-!
# Almost-Sure Spectral Limits, Tightness, Marčenko--Pastur Regime, and Concrete Tensor Models

This module completes the main probabilistic limit theorems of Collins--Yao--Yuan (2022) under
standard Lean axioms:

* **Theorem 2.1(ii) & full Theorem 2.1**: almost-sure convergence of every normalized trace moment
  `n^{-k} Tr(M_n^p)` in the linear-growth regime `k / n → d > 0` via Chebyshev's inequality and the
  first Borel--Cantelli lemma (`ae_tendsto_normalizedTrace_of_d_pos`,
  `theorem2_1_moments_and_ae_tendsto`).
* **Proposition 2.1(ii) & full Proposition 2.1**: almost-sure convergence of normalized trace
  moments in the slow-growth regime `k / n → 0` with `k ≥ 2` eventually
  (`ae_tendsto_normalizedTrace_of_d_zero`, `prop2_1_moments_and_ae_tendsto`).
* **Remark 2.2**: almost-sure tightness of the sequence of empirical spectral measures in both
  regimes (`ae_isTightMeasureSet_spectralMeasure_of_d_pos`,
  `ae_isTightMeasureSet_spectralMeasure_of_d_zero`).
* **Remark A.1 & Marčenko--Pastur characterization**: almost-sure weak convergence of the
  empirical spectral measures to the scaled Marčenko--Pastur law when `d = 0` and `τ ≡ 1`, as well
  as when `m₄ = 1` for arbitrary `d`, and the sharp `d = 0` iff characterization when `m₄ > 1`
  (`ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_zero`,
  `ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_m4_eq_one`,
  `not_ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_pos_of_one_lt_m4`,
  `ae_tendsto_spectralMeasure_scaledMarchenkoPastur_iff_tendsto_div_zero`).
* **Genuine-carrier infinite-product models**: explicit tensor arrays on `InfiniteTensorSampleSpace`
  with `k_n = n + 2` and `m_n = n^{n + 2}` (`c = 1, d = 1`) realizing both `m₄ = 2 > 1`
  (`kurtosisTwoTensorArray`, where Marčenko--Pastur convergence fails a.s. while the Carleman
  series converges, so Carleman's divergence condition fails) and `m₄ = 1` (`fourPhaseTensorArray`,
  where Marčenko--Pastur convergence still holds a.s. despite `k_n / n → 1 ≠ 0`), plus a
  slow-growth model with `k_n = 2` and `m_n = n^2` (`kurtosisTwoSlowTensorArray`, `c = 1, d = 0`)
  jointly realizing Proposition 2.1, Remark 2.2, and Remark A.1.

## Main declarations

* `Papers.arxiv_2112_05995.ae_tendsto_normalizedTrace_of_d_pos`
* `Papers.arxiv_2112_05995.theorem2_1_moments_and_ae_tendsto`
* `Papers.arxiv_2112_05995.ae_tendsto_normalizedTrace_of_d_zero`
* `Papers.arxiv_2112_05995.prop2_1_moments_and_ae_tendsto`
* `Papers.arxiv_2112_05995.ae_isTightMeasureSet_spectralMeasure_of_d_pos`
* `Papers.arxiv_2112_05995.ae_isTightMeasureSet_spectralMeasure_of_d_zero`
* `Papers.arxiv_2112_05995.ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_zero`
* `Papers.arxiv_2112_05995.ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_m4_eq_one`
* `Papers.arxiv_2112_05995.ae_tendsto_spectralMeasure_scaledMarchenkoPastur_iff_tendsto_div_zero`
* `Papers.arxiv_2112_05995.kurtosisTwoTensor_not_ae_tendsto_scaledMarchenkoPastur`
* `Papers.arxiv_2112_05995.erratum_marchenkoPastur_holds_when_d_pos_and_m4_eq_one`
* `Papers.arxiv_2112_05995.kurtosisTwoSlowTensor_prop2_1_and_scaledMarchenkoPastur`

## Source correspondence

* `LSD-1211.tex`, lines 147--154 (`arXiv:2112.05995`, Theorem 2.1(ii)):
  `ae_tendsto_normalizedTrace_of_d_pos`, `ae_tendsto_normalizedTrace_all_of_d_pos`,
  `theorem2_1_moments_and_ae_tendsto`.
* `LSD-1211.tex`, lines 182--185 and 628 (`arXiv:2112.05995`, Remark 2.2):
  `ae_isTightMeasureSet_spectralMeasure_of_d_pos`, `ae_isTightMeasureSet_spectralMeasure_of_d_zero`.
* `LSD-1211.tex`, lines 200--207 (`arXiv:2112.05995`, Proposition 2.1(ii)):
  `ae_tendsto_normalizedTrace_of_d_zero`, `ae_tendsto_normalizedTrace_all_of_d_zero`,
  `prop2_1_moments_and_ae_tendsto`.
* `LSD-1211.tex`, lines 659--666 (`arXiv:2112.05995`, Remark A.1):
  `ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_zero`,
  `kurtosisTwoSlowTensor_prop2_1_and_scaledMarchenkoPastur`.
* `LSD-1211.tex`, lines 57 and 87--91 (`arXiv:2112.05995`):
  `ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_m4_eq_one`,
  `not_ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_pos_of_one_lt_m4`,
  `ae_tendsto_spectralMeasure_scaledMarchenkoPastur_iff_tendsto_div_zero`,
  `kurtosisTwoTensor_not_ae_tendsto_scaledMarchenkoPastur`,
  `erratum_marchenkoPastur_holds_when_d_pos_and_m4_eq_one`.
-/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal

namespace Papers.arxiv_2112_05995

/-! ### Almost-sure normalized trace convergence (Theorem 2.1(ii) & Proposition 2.1(ii)) -/

/-- Almost-sure convergence of the `p`-th normalized trace moment in the linear-growth regime
`k n / n → d > 0` on a common probability space `(Ω, P)` (Theorem 2.1(ii)). -/
theorem ae_tendsto_normalizedTrace_of_d_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c d : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hd : 0 < d) (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p)
      atTop (nhds (limitingSpectralMoment c d (rawAbsMoment ξ₁ P 4) m_τ p)) :=
  ae_tendsto_of_tendsto_integral_of_summable_variance
    (fun n ↦ memLp_two_normalizedTrace_randomTensorMatrix (hIdent n) hMom τ p)
    (tendsto_integral_normalizedTrace_single_of_d_pos hp hd hIndep hIdent hMean hVar hMom hτ hm hkd)
    (summable_variance_normalizedTrace_single_of_d_pos hp hd hIndep hIdent hMean hMom hτ hm hkd)

/-- Simultaneous almost-sure convergence of all normalized trace moments `p ≥ 1` on a single
full-measure event in the linear-growth regime `k n / n → d > 0`. -/
theorem ae_tendsto_normalizedTrace_all_of_d_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c d : ℝ}
    (hd : 0 < d) (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d)) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p)
        atTop (nhds (limitingSpectralMoment c d (rawAbsMoment ξ₁ P 4) m_τ p)) := by
  have hall : ∀ p : ℕ, ∀ᵐ ω ∂P, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p)
        atTop (nhds (limitingSpectralMoment c d (rawAbsMoment ξ₁ P 4) m_τ p)) := by
    intro p
    by_cases hp : 1 ≤ p
    · exact (ae_tendsto_normalizedTrace_of_d_pos hp hd hIndep hIdent hMean hVar hMom hτ hm
        hkd).mono fun _ h _ ↦ h
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hp
  exact (MeasureTheory.ae_all_iff.mpr hall)

/-- Complete statement of Theorem 2.1 in the linear-growth regime `k n / n → d > 0`: for every
`p ≥ 1`, expected normalized trace moments converge to `limitingSpectralMoment`, trace variances
are summable, and normalized trace moments converge almost surely. -/
theorem theorem2_1_moments_and_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c d : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hd : 0 < d) (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, normalizedTrace (randomTensorMatrix (ξ n) τ ω) p ∂P)
        atTop (nhds (limitingSpectralMoment c d (rawAbsMoment ξ₁ P 4) m_τ p)) ∧
      Summable (fun n : ℕ ↦
        ProbabilityTheory.variance
          (fun ω ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p) P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p)
        atTop (nhds (limitingSpectralMoment c d (rawAbsMoment ξ₁ P 4) m_τ p))) :=
  ⟨tendsto_integral_normalizedTrace_single_of_d_pos hp hd hIndep hIdent hMean hVar hMom hτ hm hkd,
    summable_variance_normalizedTrace_single_of_d_pos hp hd hIndep hIdent hMean hMom hτ hm hkd,
    ae_tendsto_normalizedTrace_of_d_pos hp hd hIndep hIdent hMean hVar hMom hτ hm hkd⟩

/-- Almost-sure convergence of the `p`-th normalized trace moment in the slow-growth regime
`k n / n → 0` with `2 ≤ k n` eventually (Proposition 2.1(ii)). -/
theorem ae_tendsto_normalizedTrace_of_d_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hk0 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hk : ∀ᶠ n in atTop, 2 ≤ k n) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p)
      atTop (nhds (limitingSpectralMomentZero c m_τ p)) :=
  ae_tendsto_of_tendsto_integral_of_summable_variance
    (fun n ↦ memLp_two_normalizedTrace_randomTensorMatrix (hIdent n) hMom τ p)
    (tendsto_integral_normalizedTrace_single_of_d_zero hp hIndep hIdent hMean hVar hMom hτ hm hk0
      (hk.mono fun _ h ↦ by omega))
    (summable_variance_normalizedTrace_single hp hIndep hIdent hMean hMom hτ hm hk)

/-- Simultaneous almost-sure convergence of all normalized trace moments `p ≥ 1` on a single
full-measure event in the slow-growth regime `k n / n → 0` with `2 ≤ k n` eventually. -/
theorem ae_tendsto_normalizedTrace_all_of_d_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c : ℝ}
    (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hk0 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hk : ∀ᶠ n in atTop, 2 ≤ k n) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p)
        atTop (nhds (limitingSpectralMomentZero c m_τ p)) := by
  have hall : ∀ p : ℕ, ∀ᵐ ω ∂P, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p)
        atTop (nhds (limitingSpectralMomentZero c m_τ p)) := by
    intro p
    by_cases hp : 1 ≤ p
    · exact (ae_tendsto_normalizedTrace_of_d_zero hp hIndep hIdent hMean hVar hMom hτ hm hk0
        hk).mono fun _ h _ ↦ h
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hp
  exact (MeasureTheory.ae_all_iff.mpr hall)

/-- Complete statement of Proposition 2.1 in the slow-growth regime `k n / n → 0` with `2 ≤ k n`
eventually: expected normalized trace moments converge to `limitingSpectralMomentZero`, trace
variances are summable, and normalized trace moments converge almost surely. -/
theorem prop2_1_moments_and_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hk0 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hk : ∀ᶠ n in atTop, 2 ≤ k n) :
    Tendsto (fun n : ℕ ↦ ∫ ω, normalizedTrace (randomTensorMatrix (ξ n) τ ω) p ∂P)
        atTop (nhds (limitingSpectralMomentZero c m_τ p)) ∧
      Summable (fun n : ℕ ↦
        ProbabilityTheory.variance
          (fun ω ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p) P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ normalizedTrace (randomTensorMatrix (ξ n) τ ω) p)
        atTop (nhds (limitingSpectralMomentZero c m_τ p))) :=
  ⟨tendsto_integral_normalizedTrace_single_of_d_zero hp hIndep hIdent hMean hVar hMom hτ hm hk0
      (hk.mono fun _ h ↦ by omega),
    summable_variance_normalizedTrace_single hp hIndep hIdent hMean hMom hτ hm hk,
    ae_tendsto_normalizedTrace_of_d_zero hp hIndep hIdent hMean hVar hMom hτ hm hk0 hk⟩

/-! ### Almost-sure tightness of empirical spectral measures (Remark 2.2) -/

/-- Almost-sure tightness of the sequence of empirical spectral measures of
`randomTensorMatrix (ξ (n + 1)) τ ω` in the linear-growth regime `k n / n → d > 0`
(Remark 2.2). -/
theorem ae_isTightMeasureSet_spectralMeasure_of_d_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c d : ℝ}
    (hd : 0 < d) (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d)) :
    ∀ᵐ ω ∂P, MeasureTheory.IsTightMeasureSet
      (Set.range fun n : ℕ ↦
        ((randomTensorMatrix (ξ (n + 1)) τ ω).spectralMeasure
          (isHermitian_randomTensorMatrix (ξ (n + 1)) τ ω) : Measure ℝ)) :=
  ae_isTightMeasureSet_spectralMeasure_of_ae_tendsto_second_moment
    (fun n ω ↦ randomTensorMatrix (ξ (n + 1)) τ ω)
    (fun n ω ↦ isHermitian_randomTensorMatrix (ξ (n + 1)) τ ω)
    ((ae_tendsto_normalizedTrace_of_d_pos (p := 2) (by omega) hd hIndep hIdent hMean hVar hMom
      hτ hm hkd).mono fun _ h ↦ h.comp (tendsto_add_atTop_nat 1))

/-- Almost-sure tightness of the sequence of empirical spectral measures of
`randomTensorMatrix (ξ (n + 1)) τ ω` in the slow-growth regime `k n / n → 0` with `2 ≤ k n`
eventually (Remark 2.2). -/
theorem ae_isTightMeasureSet_spectralMeasure_of_d_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c : ℝ}
    (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hk0 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hk : ∀ᶠ n in atTop, 2 ≤ k n) :
    ∀ᵐ ω ∂P, MeasureTheory.IsTightMeasureSet
      (Set.range fun n : ℕ ↦
        ((randomTensorMatrix (ξ (n + 1)) τ ω).spectralMeasure
          (isHermitian_randomTensorMatrix (ξ (n + 1)) τ ω) : Measure ℝ)) :=
  ae_isTightMeasureSet_spectralMeasure_of_ae_tendsto_second_moment
    (fun n ω ↦ randomTensorMatrix (ξ (n + 1)) τ ω)
    (fun n ω ↦ isHermitian_randomTensorMatrix (ξ (n + 1)) τ ω)
    ((ae_tendsto_normalizedTrace_of_d_zero (p := 2) (by omega) hIndep hIdent hMean hVar hMom
      hτ hm hk0 hk).mono fun _ h ↦ h.comp (tendsto_add_atTop_nat 1))

/-! ### Almost-sure weak convergence to the scaled Marčenko--Pastur law and sharp regime -/

private lemma tendsto_const_one_tau_moments :
    ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, ((fun _ : ℕ ↦ (1 : ℝ)) j.val) ^ q)
        atTop (nhds ((fun _ : ℕ ↦ (1 : ℝ)) q)) := by
  intro q _
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun M hM ↦ ?_
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [inv_mul_cancel₀ hM_ne]

/-- Almost-sure weak convergence of the empirical spectral measures of
`randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω` to the scaled Marčenko--Pastur distribution
`scaledMarchenkoPastur c` in the slow-growth regime `k n / n → 0` with `2 ≤ k n` eventually
(Remark A.1). -/
theorem ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {c : ℝ≥0}
    (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds (c : ℝ)))
    (hk0 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hk : ∀ᶠ n in atTop, 2 ≤ k n) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦
        (randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω).spectralMeasure
          (isHermitian_randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω))
      atTop (nhds (scaledMarchenkoPastur c)) := by
  refine (ae_tendsto_normalizedTrace_all_of_d_zero (τ := fun _ ↦ 1) (m_τ := fun _ ↦ 1)
    hIndep hIdent hMean hVar hMom tendsto_const_one_tau_moments hm hk0 hk).mono fun ω hω ↦ ?_
  refine tendsto_spectralMeasure_scaledMarchenkoPastur_of_tendsto_moments
    (fun n ↦ randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω)
    (fun n ↦ isHermitian_randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω) c fun p hp ↦ ?_
  rw [← limitingSpectralMomentZero_const_one_eq_integral_pow_scaledMarchenkoPastur c hp]
  exact (hω p hp).comp (tendsto_add_atTop_nat 1)

/-- When the fourth raw absolute moment satisfies `rawAbsMoment ξ₁ P 4 = 1` (i.e., `|ξ₁| = 1` a.s.)
and `τ ≡ 1`, the empirical spectral measures converge almost surely to `scaledMarchenkoPastur c`
for ANY limiting growth ratio `k n / n → d` (including `d > 0`), provided `2 ≤ k n` eventually. -/
theorem ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_m4_eq_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {c : ℝ≥0} {d : ℝ}
    (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hm4 : rawAbsMoment ξ₁ P 4 = 1)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds (c : ℝ)))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d))
    (hk : ∀ᶠ n in atTop, 2 ≤ k n) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦
        (randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω).spectralMeasure
          (isHermitian_randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω))
      atTop (nhds (scaledMarchenkoPastur c)) := by
  have hall : ∀ p : ℕ, ∀ᵐ ω ∂P, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ normalizedTrace (randomTensorMatrix (ξ n) (fun _ ↦ 1) ω) p)
        atTop (nhds (limitingSpectralMoment (c : ℝ) d 1 (fun _ ↦ 1) p)) := by
    intro p
    by_cases hp : 1 ≤ p
    · have hexp := tendsto_integral_normalizedTrace_of_tendsto_div (τ := fun _ ↦ 1)
        (m_τ := fun _ ↦ 1) hp hIndep hIdent hMean hVar hMom tendsto_const_one_tau_moments
        hm hkd (hk.mono fun _ h ↦ by omega)
      rw [hm4] at hexp
      have hae := ae_tendsto_of_tendsto_integral_of_summable_variance
        (fun n ↦ memLp_two_normalizedTrace_randomTensorMatrix (hIdent n) hMom (fun _ ↦ 1) p)
        hexp (summable_variance_normalizedTrace_single (τ := fun _ ↦ 1) (m_τ := fun _ ↦ 1)
          hp hIndep hIdent hMean hMom tendsto_const_one_tau_moments hm hk)
      exact hae.mono fun _ h _ ↦ h
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hp
  refine (MeasureTheory.ae_all_iff.mpr hall).mono fun ω hω ↦ ?_
  refine tendsto_spectralMeasure_scaledMarchenkoPastur_of_tendsto_moments
    (fun n ↦ randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω)
    (fun n ↦ isHermitian_randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω) c fun p hp ↦ ?_
  rw [← limitingSpectralMoment_m4_one_const_one_eq_integral_pow_scaledMarchenkoPastur c d hp]
  exact (hω p hp).comp (tendsto_add_atTop_nat 1)

/-- When `c > 0`, `d > 0`, `m₄ = rawAbsMoment ξ₁ P 4 > 1`, and `τ ≡ 1`, the empirical spectral
measures almost surely fail to converge weakly to `scaledMarchenkoPastur c`, because the limiting
second moment `c * exp(d * (m₄ - 1)) + c²` strictly exceeds the Marčenko--Pastur second moment
`c + c²`. -/
theorem not_ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_pos_of_one_lt_m4 {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {c : ℝ≥0} {d : ℝ}
    (hc : 0 < (c : ℝ)) (hd : 0 < d) (hm4 : 1 < rawAbsMoment ξ₁ P 4)
    (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds (c : ℝ)))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d)) :
    ∀ᵐ ω ∂P, ¬ Tendsto
      (fun n : ℕ ↦
        (randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω).spectralMeasure
          (isHermitian_randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω))
      atTop (nhds (scaledMarchenkoPastur c)) := by
  have hae2 := ae_tendsto_normalizedTrace_of_d_pos (τ := fun _ ↦ 1) (m_τ := fun _ ↦ 1)
    (p := 2) (by omega) hd hIndep hIdent hMean hVar hMom tendsto_const_one_tau_moments hm hkd
  have hae4 := ae_tendsto_normalizedTrace_of_d_pos (τ := fun _ ↦ 1) (m_τ := fun _ ↦ 1)
    (p := 4) (by omega) hd hIndep hIdent hMean hVar hMom tendsto_const_one_tau_moments hm hkd
  filter_upwards [hae2, hae4] with ω h2 h4
  let M : (n : ℕ) → Matrix (Fin (k (n + 1)) → Fin (n + 1)) (Fin (k (n + 1)) → Fin (n + 1)) ℂ :=
    fun n ↦ randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω
  have hM : ∀ n, (M n).IsHermitian :=
    fun n ↦ isHermitian_randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω
  let μ : ℕ → ProbabilityMeasure ℝ := fun n ↦ (M n).spectralMeasure (hM n)
  let L₂ : ℝ := limitingSpectralMoment (c : ℝ) d (rawAbsMoment ξ₁ P 4) (fun _ ↦ 1) 2
  let L₄ : ℝ := limitingSpectralMoment (c : ℝ) d (rawAbsMoment ξ₁ P 4) (fun _ ↦ 1) 4
  have h2_shift : Tendsto (fun n : ℕ ↦ ∫ x, x ^ 2 ∂(μ n : Measure ℝ)) atTop (nhds L₂) := by
    have hcomp := h2.comp (tendsto_add_atTop_nat 1)
    refine hcomp.congr fun n ↦ ?_
    exact normalizedTrace_eq_integral_pow_spectralMeasure (M n) (hM n) 2
  have h4_shift : Tendsto (fun n : ℕ ↦ normalizedTrace (M n) 4) atTop (nhds L₄) :=
    h4.comp (tendsto_add_atTop_nat 1)
  have h4_ev : ∀ᶠ n in atTop, normalizedTrace (M n) 4 < L₄ + 1 :=
    h4_shift.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h4_ev
  let B : ℝ := max 0 (max (L₄ + 1) (∑ j ∈ Finset.range N, |normalizedTrace (M j) 4|))
  have hB_nn : 0 ≤ B := le_max_left 0 _
  have hB : ∀ n : ℕ, ∫ x, x ^ 4 ∂(μ n : Measure ℝ) ≤ B := fun n ↦ by
    rw [← normalizedTrace_eq_integral_pow_spectralMeasure (M n) (hM n) 4]
    by_cases hn : N ≤ n
    · exact (hN n hn).le.trans ((le_max_left _ _).trans (le_max_right 0 _))
    · have hlt : n < N := Nat.lt_of_not_ge hn
      have hle_sum : |normalizedTrace (M n) 4| ≤
          ∑ j ∈ Finset.range N, |normalizedTrace (M j) 4| :=
        Finset.single_le_sum (f := fun j ↦ |normalizedTrace (M j) 4|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hlt)
      exact ((le_abs_self _).trans hle_sum).trans
        ((le_max_right _ _).trans (le_max_right 0 _))
  have hgt : (c : ℝ) + (c : ℝ) ^ 2 < L₂ := by
    dsimp only [L₂]
    rw [limitingSpectralMoment_const_one_two]
    have hexp_gt : 1 < Real.exp (d * (rawAbsMoment ξ₁ P 4 - 1)) :=
      Real.one_lt_exp_iff.mpr (mul_pos hd (sub_pos.mpr hm4))
    nlinarith
  exact not_tendsto_scaledMarchenkoPastur_of_second_moment_gt
    (fun n ↦ integrable_spectralMeasure (M n) (hM n) _)
    (fun n ↦ integrable_spectralMeasure (M n) (hM n) _)
    h2_shift ⟨B, hB_nn, hB⟩ hgt

/-- Sharp characterization of the Marčenko--Pastur limit regime for `τ ≡ 1` and `m₄ > 1` (Abstract
and Section 1): when `0 < c`, `0 ≤ d`, `1 < rawAbsMoment ξ₁ P 4`, and `2 ≤ k n` eventually, the
empirical spectral measures converge almost surely to `scaledMarchenkoPastur c` if and only if
`d = 0` (`k_n = o(n)`). -/
theorem ae_tendsto_spectralMeasure_scaledMarchenkoPastur_iff_tendsto_div_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {c : ℝ≥0} {d : ℝ}
    (hc : 0 < (c : ℝ)) (hd : 0 ≤ d) (hm4 : 1 < rawAbsMoment ξ₁ P 4)
    (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds (c : ℝ)))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d))
    (hk : ∀ᶠ n in atTop, 2 ≤ k n) :
    (∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦
        (randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω).spectralMeasure
          (isHermitian_randomTensorMatrix (ξ (n + 1)) (fun _ ↦ 1) ω))
      atTop (nhds (scaledMarchenkoPastur c))) ↔ d = 0 := by
  constructor
  · intro hae
    rcases hd.eq_or_lt with hd0 | hd_pos
    · exact hd0.symm
    · have hnot := not_ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_pos_of_one_lt_m4
        hc hd_pos hm4 hIndep hIdent hMean hVar hMom hm hkd
      obtain ⟨ω, h1, h2⟩ := (hae.and hnot).exists
      exact False.elim (h2 h1)
  · rintro rfl
    exact ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_zero hIndep hIdent hMean hVar
      hMom hm hkd hk

/-! ### Concrete infinite-product models (`m₄ = 2 > 1` and `m₄ = 1`) -/

/-- Canonical linear-growth tensor order sequence `k_n = n + 2` (`k_n ≥ 2` and `k_n / n → 1`). -/
def exTensorDimK (n : ℕ) : ℕ := n + 2

/-- Canonical sample-size sequence `m_n = n^{n + 2}` (`m_n / n^{k_n} → 1`). -/
def exTensorDimM (n : ℕ) : ℕ := n ^ (n + 2)

/-- For `exTensorDimK n = n + 2` and `exTensorDimM n = n ^ (n + 2)`, `m_n / n^{k_n} → 1`. -/
theorem tendsto_exTensorDimM_div :
    Tendsto (fun n : ℕ ↦ (exTensorDimM n : ℝ) / ((n : ℝ) ^ (exTensorDimK n))) atTop (nhds 1) := by
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [exTensorDimM, exTensorDimK]
  push_cast
  exact div_self (pow_ne_zero (n + 2) hn_ne)

/-- For `exTensorDimK n = n + 2`, `k_n / n → 1`. -/
theorem tendsto_exTensorDimK_div :
    Tendsto (fun n : ℕ ↦ (exTensorDimK n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun n : ℕ ↦ 1 + 2 * (n : ℝ)⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul 2)
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [exTensorDimK]
  push_cast
  field_simp [hn_ne]

/-- Reference base variable on `InfiniteTensorSampleSpace` with distribution `kurtosisTwoVar`
(`m₄ = 2 > 1`). -/
def kurtosisTwoBaseVar (ω : InfiniteTensorSampleSpace) : ℂ := kurtosisTwoVar (ω none)

/-- Independent i.i.d. tensor entry arrays on `InfiniteTensorSampleSpace` with marginal
`kurtosisTwoVar` (`m₄ = 2 > 1`) and dimensions `m_n = n^{n + 2}`, `k_n = n + 2`. -/
def kurtosisTwoTensorArray (n : ℕ) :
    Fin (exTensorDimM n) × Fin (exTensorDimK n) × Fin n → InfiniteTensorSampleSpace → ℂ :=
  fun idx ω ↦ kurtosisTwoVar (ω (some (n, idx.1.val, idx.2.1.val, idx.2.2.val)))

/-- Reference base variable on `InfiniteTensorSampleSpace` with distribution `fourPhaseVar`
(`m₄ = 1`). -/
def fourPhaseBaseVar (ω : InfiniteTensorSampleSpace) : ℂ := fourPhaseVar (ω none)

/-- Independent i.i.d. tensor entry arrays on `InfiniteTensorSampleSpace` with marginal
`fourPhaseVar` (`m₄ = 1`) and dimensions `m_n = n^{n + 2}`, `k_n = n + 2`. -/
def fourPhaseTensorArray (n : ℕ) :
    Fin (exTensorDimM n) × Fin (exTensorDimK n) × Fin n → InfiniteTensorSampleSpace → ℂ :=
  fun idx ω ↦ fourPhaseVar (ω (some (n, idx.1.val, idx.2.1.val, idx.2.2.val)))

private lemma identDistrib_infiniteTensorBase_moments (f : Fin 4 → ℂ) :
    (∫ ω, f (ω none) ∂infiniteTensorMeasure = ∫ x, f x ∂fourPhaseMeasure) ∧
      (∀ q : ℕ, rawAbsMoment (fun ω ↦ f (ω none)) infiniteTensorMeasure q =
        rawAbsMoment f fourPhaseMeasure q) ∧
      (∀ q : ℕ, Integrable (fun ω ↦ ‖f (ω none)‖ ^ q) infiniteTensorMeasure) := by
  have hf : Measurable f := measurable_of_countable f
  have hId := identDistrib_infiniteTensorBase_fourPhaseMeasure hf
  refine ⟨hId.integral_eq, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [rawAbsMoment_def, rawAbsMoment_def]
    exact ((hId.norm).pow).integral_eq
  · exact ((hId.norm).pow).integrable_iff.mpr Integrable.of_finite

private lemma kurtosisTwoBaseVar_moments :
    (∫ ω, kurtosisTwoBaseVar ω ∂infiniteTensorMeasure = 0) ∧
      rawAbsMoment kurtosisTwoBaseVar infiniteTensorMeasure 2 = 1 ∧
      rawAbsMoment kurtosisTwoBaseVar infiniteTensorMeasure 4 = 2 ∧
      ∀ q : ℕ, Integrable (fun ω ↦ ‖kurtosisTwoBaseVar ω‖ ^ q) infiniteTensorMeasure := by
  obtain ⟨hMean0, hMomEq, hMomInt⟩ := identDistrib_infiniteTensorBase_moments kurtosisTwoVar
  exact ⟨hMean0.trans integral_kurtosisTwoVar, (hMomEq 2).trans rawAbsMoment_kurtosisTwoVar_two,
    (hMomEq 4).trans rawAbsMoment_kurtosisTwoVar_four, hMomInt⟩

/-- Concrete linear-growth instantiation (`c = 1, d = 1, m₄ = 2 > 1`): on
`InfiniteTensorSampleSpace`, the normalized trace moments of `kurtosisTwoTensorArray` converge
almost surely to `limitingSpectralMoment 1 1 2 (fun _ ↦ 1) p`. -/
theorem kurtosisTwoTensor_ae_tendsto_normalizedTrace {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂infiniteTensorMeasure,
      Tendsto
        (fun n : ℕ ↦
          normalizedTrace (randomTensorMatrix (kurtosisTwoTensorArray n) (fun _ ↦ 1) ω) p)
        atTop (nhds (limitingSpectralMoment 1 1 2 (fun _ ↦ 1) p)) := by
  obtain ⟨hMean, hVar, hm4, hMomInt⟩ := kurtosisTwoBaseVar_moments
  have hae := ae_tendsto_normalizedTrace_of_d_pos (ξ₁ := kurtosisTwoBaseVar)
    (ξ := kurtosisTwoTensorArray) (τ := fun _ ↦ 1) (m_τ := fun _ ↦ 1) (c := 1) (d := 1)
    hp zero_lt_one
    (fun n ↦ iIndepFun_infiniteTensorMeasure exTensorDimM exTensorDimK
      (measurable_of_countable kurtosisTwoVar) n)
    (fun n idx ↦ identDistrib_infiniteTensorMeasure exTensorDimM exTensorDimK
      (measurable_of_countable kurtosisTwoVar) n idx)
    hMean hVar hMomInt tendsto_const_one_tau_moments tendsto_exTensorDimM_div
    tendsto_exTensorDimK_div
  rwa [hm4] at hae

/-- Concrete non-Marčenko--Pastur instantiation (`c = 1, d = 1, m₄ = 2 > 1`): on
`InfiniteTensorSampleSpace`, the empirical spectral measures of `kurtosisTwoTensorArray` almost
surely do not converge weakly to `scaledMarchenkoPastur 1`, while the Carleman series converges
(`Summable (carlemanTerm 1 1 2)`), so Carleman's divergence condition fails. -/
theorem kurtosisTwoTensor_not_ae_tendsto_scaledMarchenkoPastur :
    (∀ᵐ ω ∂infiniteTensorMeasure, ¬ Tendsto
      (fun n : ℕ ↦
        (randomTensorMatrix (kurtosisTwoTensorArray (n + 1)) (fun _ ↦ 1) ω).spectralMeasure
          (isHermitian_randomTensorMatrix (kurtosisTwoTensorArray (n + 1)) (fun _ ↦ 1) ω))
      atTop (nhds (scaledMarchenkoPastur 1))) ∧
      Summable (carlemanTerm 1 1 2) := by
  obtain ⟨hMean, hVar, hm4_eq, hMomInt⟩ := kurtosisTwoBaseVar_moments
  have hm4 : 1 < rawAbsMoment kurtosisTwoBaseVar infiniteTensorMeasure 4 := by
    rw [hm4_eq]; norm_num
  refine ⟨?_, summable_carlemanTerm_of_one_lt_m4 (c := 1) (d := 1) (m₄ := 2)
    zero_lt_one zero_lt_one (by norm_num)⟩
  exact not_ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_pos_of_one_lt_m4
    (ξ₁ := kurtosisTwoBaseVar) (ξ := kurtosisTwoTensorArray)
    (c := 1) (d := 1) zero_lt_one zero_lt_one hm4
    (fun n ↦ iIndepFun_infiniteTensorMeasure exTensorDimM exTensorDimK
      (measurable_of_countable kurtosisTwoVar) n)
    (fun n idx ↦ identDistrib_infiniteTensorMeasure exTensorDimM exTensorDimK
      (measurable_of_countable kurtosisTwoVar) n idx)
    hMean hVar hMomInt tendsto_exTensorDimM_div tendsto_exTensorDimK_div

/-- Genuine-carrier counterexample to the unqualified `k = o(n)` necessity claim for the
Marčenko--Pastur limit (`LSD-1211.tex`, lines 57 and 90): on `InfiniteTensorSampleSpace` with
`k_n = n + 2` (`k_n / n → 1 ≠ 0`), `m_n = n^{n + 2}` (`m_n / n^{k_n} → 1`), unit weights `τ ≡ 1`,
and centered unit-variance entries `fourPhaseVar` (`m₄ = 1`), the empirical spectral measures
converge almost surely to `scaledMarchenkoPastur 1` even though `d = 1 > 0`. -/
theorem erratum_marchenkoPastur_holds_when_d_pos_and_m4_eq_one :
    ∀ᵐ ω ∂infiniteTensorMeasure, Tendsto
      (fun n : ℕ ↦
        (randomTensorMatrix (fourPhaseTensorArray (n + 1)) (fun _ ↦ 1) ω).spectralMeasure
          (isHermitian_randomTensorMatrix (fourPhaseTensorArray (n + 1)) (fun _ ↦ 1) ω))
      atTop (nhds (scaledMarchenkoPastur 1)) := by
  obtain ⟨hMean0, hMomEq, hMomInt⟩ := identDistrib_infiniteTensorBase_moments fourPhaseVar
  have hMean : ∫ ω, fourPhaseBaseVar ω ∂infiniteTensorMeasure = 0 :=
    hMean0.trans fourPhaseVar_centered_unit_variance.1
  have hVar : rawAbsMoment fourPhaseBaseVar infiniteTensorMeasure 2 = 1 :=
    (hMomEq 2).trans fourPhaseVar_centered_unit_variance.2.1
  have hm4 : rawAbsMoment fourPhaseBaseVar infiniteTensorMeasure 4 = 1 :=
    (hMomEq 4).trans rawAbsMoment_fourPhaseVar_four
  exact ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_m4_eq_one
    (ξ₁ := fourPhaseBaseVar) (ξ := fourPhaseTensorArray)
    (c := 1) (d := 1)
    (fun n ↦ iIndepFun_infiniteTensorMeasure exTensorDimM exTensorDimK
      (measurable_of_countable fourPhaseVar) n)
    (fun n idx ↦ identDistrib_infiniteTensorMeasure exTensorDimM exTensorDimK
      (measurable_of_countable fourPhaseVar) n idx)
    hMean hVar hm4 hMomInt tendsto_exTensorDimM_div tendsto_exTensorDimK_div
    (Filter.Eventually.of_forall fun n ↦ by dsimp only [exTensorDimK]; omega)

/-- Concrete slow-growth tensor order sequence `k_n = 2` (`2 ≤ k_n` and `k_n / n → 0`). -/
def exSlowDimK (_ : ℕ) : ℕ := 2

/-- Concrete slow-growth sample-size sequence `m_n = n^2` (`m_n / n^{k_n} → 1`). -/
def exSlowDimM (n : ℕ) : ℕ := n ^ 2

/-- For `exSlowDimK n = 2` and `exSlowDimM n = n^2`, `m_n / n^{k_n} → 1`. -/
theorem tendsto_exSlowDimM_div :
    Tendsto (fun n : ℕ ↦ (exSlowDimM n : ℝ) / ((n : ℝ) ^ (exSlowDimK n))) atTop (nhds 1) := by
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [exSlowDimM, exSlowDimK]
  push_cast
  exact div_self (pow_ne_zero 2 hn_ne)

/-- For `exSlowDimK n = 2`, `k_n / n → 0`. -/
theorem tendsto_exSlowDimK_div :
    Tendsto (fun n : ℕ ↦ (exSlowDimK n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)⁻¹) atTop (nhds 0) := by
    simpa using hinv.const_mul 2
  refine hlim.congr fun n ↦ ?_
  dsimp only [exSlowDimK]; push_cast; rw [div_eq_mul_inv]

/-- Independent i.i.d. slow-growth tensor entry arrays on `InfiniteTensorSampleSpace` with
marginal `kurtosisTwoVar` (`m₄ = 2 > 1`) and dimensions `m_n = n^2`, `k_n = 2` (`c = 1, d = 0`). -/
def kurtosisTwoSlowTensorArray (n : ℕ) :
    Fin (exSlowDimM n) × Fin (exSlowDimK n) × Fin n → InfiniteTensorSampleSpace → ℂ :=
  fun idx ω ↦ kurtosisTwoVar (ω (some (n, idx.1.val, idx.2.1.val, idx.2.2.val)))

/-- Concrete slow-growth non-vacuity instantiation (`c = 1, d = 0, m₄ = 2 > 1`): on
`InfiniteTensorSampleSpace`, `kurtosisTwoSlowTensorArray` jointly witnesses Proposition 2.1
(expected moment limits, variance summability, and a.s. trace moment convergence for every
`p ≥ 1`), Remark 2.2 a.s. tightness, and Remark A.1 a.s. weak convergence to
`scaledMarchenkoPastur 1`. -/
theorem kurtosisTwoSlowTensor_prop2_1_and_scaledMarchenkoPastur :
    (∀ p : ℕ, 1 ≤ p →
      Tendsto (fun n : ℕ ↦
        ∫ ω, normalizedTrace (randomTensorMatrix (kurtosisTwoSlowTensorArray n) (fun _ ↦ 1) ω)
          p ∂infiniteTensorMeasure)
          atTop (nhds (limitingSpectralMomentZero 1 (fun _ ↦ 1) p)) ∧
        Summable (fun n : ℕ ↦
          ProbabilityTheory.variance
            (fun ω ↦
              normalizedTrace
                (randomTensorMatrix (kurtosisTwoSlowTensorArray n) (fun _ ↦ 1) ω) p)
            infiniteTensorMeasure) ∧
        (∀ᵐ ω ∂infiniteTensorMeasure,
          Tendsto (fun n : ℕ ↦
            normalizedTrace
              (randomTensorMatrix (kurtosisTwoSlowTensorArray n) (fun _ ↦ 1) ω) p)
            atTop (nhds (limitingSpectralMomentZero 1 (fun _ ↦ 1) p)))) ∧
      (∀ᵐ ω ∂infiniteTensorMeasure, MeasureTheory.IsTightMeasureSet
        (Set.range fun n : ℕ ↦
          ((randomTensorMatrix (kurtosisTwoSlowTensorArray (n + 1)) (fun _ ↦ 1) ω).spectralMeasure
            (isHermitian_randomTensorMatrix
              (kurtosisTwoSlowTensorArray (n + 1)) (fun _ ↦ 1) ω) : Measure ℝ))) ∧
      (∀ᵐ ω ∂infiniteTensorMeasure, Tendsto
        (fun n : ℕ ↦
          (randomTensorMatrix (kurtosisTwoSlowTensorArray (n + 1)) (fun _ ↦ 1) ω).spectralMeasure
            (isHermitian_randomTensorMatrix
              (kurtosisTwoSlowTensorArray (n + 1)) (fun _ ↦ 1) ω))
        atTop (nhds (scaledMarchenkoPastur 1))) := by
  obtain ⟨hMean, hVar, _, hMomInt⟩ := kurtosisTwoBaseVar_moments
  have hIndep := fun n ↦ iIndepFun_infiniteTensorMeasure exSlowDimM exSlowDimK
    (measurable_of_countable kurtosisTwoVar) n
  have hIdent := fun n idx ↦ identDistrib_infiniteTensorMeasure exSlowDimM exSlowDimK
    (measurable_of_countable kurtosisTwoVar) n idx
  have hk : ∀ᶠ n in atTop, 2 ≤ exSlowDimK n :=
    Filter.Eventually.of_forall fun n ↦ by dsimp only [exSlowDimK]; omega
  refine ⟨fun p hp ↦ prop2_1_moments_and_ae_tendsto hp hIndep hIdent hMean hVar hMomInt
      tendsto_const_one_tau_moments tendsto_exSlowDimM_div tendsto_exSlowDimK_div hk,
    ae_isTightMeasureSet_spectralMeasure_of_d_zero hIndep hIdent hMean hVar hMomInt
      tendsto_const_one_tau_moments tendsto_exSlowDimM_div tendsto_exSlowDimK_div hk,
    ae_tendsto_spectralMeasure_scaledMarchenkoPastur_of_d_zero hIndep hIdent hMean hVar hMomInt
      tendsto_exSlowDimM_div tendsto_exSlowDimK_div hk⟩

end Papers.arxiv_2112_05995

end
