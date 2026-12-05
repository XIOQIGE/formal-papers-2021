module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Kuan, Zhengye Zhou,
   "Three-dimensional Gaussian fluctuations of spectra of overlapping stochastic Wishart
   matrices", arXiv:2112.13728 (v1), https://arxiv.org/abs/2112.13728. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13728.Section3Examples

import Mathlib.Probability.Distributions.Pareto
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Errata Counterexamples and Refutations (`arXiv:2112.13728v1`)

This module provides compiling counterexamples and refutation theorems on genuine canonical
carriers for all five items documented in `README.md#formalization-notes`:

## Main declarations

- `Papers.arxiv_2112_13728.wishartLitContourCovEntry`,
  `Papers.arxiv_2112_13728.wishartLitContourCovEntry_not_symm`: literal `(p_i - 1, p_i - 1)`
  contour formula from Theorem 1.1 is non-symmetric (`Σ_lit 0 1 = 3 ≠ 93 = Σ_lit 1 0`, and
  `3 ≠ 681 / 8` even after squaring `c₁`).
- `Papers.arxiv_2112_13728.indepGaussianArray_literal_c1_pos_refutation`,
  `Papers.arxiv_2112_13728.dysonOU_two_two_cov_and_clt_refutation`: independent standard real
  Gaussian arrays give `𝔼|Z₀ Z₁| = 2 / π > 0` (refuting literal `𝔼|Z(s) Z(t)|`) while the
  stationary `dysonOUArray ℝ` covariance and CLT limit equal `681 / 4 ≠ 186`.
- `Papers.arxiv_2112_13728.wishartLitCircleIntegral_sign_refutation`: literal `+` full-circle
  contour integral evaluates to `-1 ≠ +1`.
- `Papers.arxiv_2112_13728.paretoMixArray_satisfies_moments_but_not_integrable_wishartTraceStat`:
  heavy-tailed symmetric Pareto(`5`)-Dirac mixture array satisfying all standing Section 1.2
  hypotheses (`4 + 1 / 2` moments, Gaussian fourth moment `3`, cross-covariances) whose
  untruncated `Tr(W_i^p)` fails integrability for every `L ≥ 1` and `p ≥ 3`.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): lines 35–39, 49–60, 83–84,
  93, and 99–105.

## Formalization Notes

- `README.md#formalization-notes` Items 1–5.
-/

public section

namespace Papers.arxiv_2112_13728

open Complex Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal Topology

private lemma dysonBasis_repr_real_zero (x : ℝ) :
    dysonBasis.repr x (0 : Fin (dysonDim ℝ)) = x := by
  have h1 : (dysonBasis (0 : Fin (dysonDim ℝ)) : ℝ) = 1 := dysonBasis_zero
  rw [← dysonRe_eq_repr_zero, dysonRe_real]

/-! #### Item 1: Non-Symmetry of the Literal `(p_i - 1, p_i - 1)` Contour Covariance Formula -/

/-- Exact transcription of the literal un-repaired Theorem 1.1 contour display (`Wishart.tex`
lines 56–57) with `(p₁ - 1)` on both contour factors and linear `c₁` (when `1 ≤ p₁` and
`1 ≤ p₂`). -/
@[expose] noncomputable def wishartLitContourCovEntry
    (β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ : ℝ) (p₁ p₂ : ℕ) : ℝ :=
  if 1 ≤ p₁ ∧ 1 ≤ p₂ then
    (((4 * (c₁ : ℂ) * p₁ * p₂) / ((β : ℂ) * (Complex.I * Real.pi) ^ 2)) *
      ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
        (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
          (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₁ - 1) *
          Real.log (‖(θ⁻¹ : ℂ) - semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
              semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
            ‖(θ⁻¹ : ℂ) - semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
              starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) : ℝ) : ℂ) *
        (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) /
          semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
        (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) /
          semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
        semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
        semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂).re +
    (((4 * ((c₂ - 1 - 2 / β * c₁ : ℝ) : ℂ) * θ * p₁ * p₂) /
        ((Real.pi : ℂ) * Complex.I) ^ 2) *
      ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
        (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
          (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₁ - 1) : ℝ) : ℂ) *
        (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) ^ 2 /
          semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
        (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) ^ 2 /
          semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
        semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
        semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂).re
  else 0

theorem wishartLitContourCovEntry_def (β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ : ℝ) (p₁ p₂ : ℕ) :
    wishartLitContourCovEntry β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ p₁ p₂ =
      if 1 ≤ p₁ ∧ 1 ≤ p₂ then
        (((4 * (c₁ : ℂ) * p₁ * p₂) / ((β : ℂ) * (Complex.I * Real.pi) ^ 2)) *
          ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
            (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
              (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₁ - 1) *
              Real.log (‖(θ⁻¹ : ℂ) - semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                  semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
                ‖(θ⁻¹ : ℂ) - semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                  starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) : ℝ) : ℂ) *
            (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) /
              semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
            (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) /
              semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
            semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
            semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂).re +
        (((4 * ((c₂ - 1 - 2 / β * c₁ : ℝ) : ℂ) * θ * p₁ * p₂) /
            ((Real.pi : ℂ) * Complex.I) ^ 2) *
          ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
            (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
              (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₁ - 1) :
                ℝ) : ℂ) *
            (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) ^ 2 /
              semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
            (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) ^ 2 /
              semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
            semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
            semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂).re
      else 0 := rfl

private lemma wishartLitContourCovEntry_eq_mul (β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ : ℝ)
    {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) :
    wishartLitContourCovEntry β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ p₁ p₂ =
      ((p₂ : ℝ) / p₁) *
        (c₁ * doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₁ 1 +
          doubleSemicircleErrKernel μ₁ ν₁ μ₂ ν₂ θ p₁ p₁ (c₂ - 1 - 2 / β * c₁)) := by
  have hp1_ne : (p₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1_c : (p₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp1_ne
  rw [wishartLitContourCovEntry_def, ite_eq_left ⟨hp₁, hp₂⟩,
    doubleSemicircleLogKernel_of_le _ _ _ _ _ _ hp₁ hp₁,
    doubleSemicircleErrKernel_of_le _ _ _ _ _ hp₁ hp₁]
  simp only [Complex.ofReal_one]
  set Ilog : ℂ := ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
    (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
      (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₁ - 1) *
      Real.log (‖(θ⁻¹ : ℂ) - 1 * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
          semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
        ‖(θ⁻¹ : ℂ) - 1 * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
          starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) : ℝ) : ℂ) *
    (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) /
      semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
    (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) /
      semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
    semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
    semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂
  set Ierr : ℂ := ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
    (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
      (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₁ - 1) : ℝ) : ℂ) *
    (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) ^ 2 /
      semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
    (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) ^ 2 /
      semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
    semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
    semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂
  have hlog_eq :
      (((4 * (c₁ : ℂ) * p₁ * p₂) / ((β : ℂ) * (Complex.I * Real.pi) ^ 2)) *
        ∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
          (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
            (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₁ - 1) *
            Real.log (‖(θ⁻¹ : ℂ) - semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
              ‖(θ⁻¹ : ℂ) - semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) : ℝ) : ℂ) *
          (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) /
            semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
          (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) /
            semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
          semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
          semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂).re =
      (((p₂ : ℝ) / p₁) * c₁) *
        (((4 * (p₁ : ℂ) * p₁) / ((β : ℂ) * (Complex.I * Real.pi) ^ 2)) * Ilog).re := by
    have hIlog_eq :
        (∫ φ₁ in (0 : ℝ)..Real.pi, ∫ φ₂ in (0 : ℝ)..Real.pi,
          (((μ₁ + ν₁ + 2 * (semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).re) ^ (p₁ - 1) *
            (μ₂ + ν₂ + 2 * (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).re) ^ (p₁ - 1) *
            Real.log (‖(θ⁻¹ : ℂ) - semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
              ‖(θ⁻¹ : ℂ) - semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
                starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) : ℝ) : ℂ) *
          (((semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁).im : ℂ) /
            semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁) *
          (((semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂).im : ℂ) /
            semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂) *
          semicircleParamDeriv (Real.sqrt (μ₁ * ν₁)) φ₁ *
          semicircleParamDeriv (Real.sqrt (μ₂ * ν₂)) φ₂) = Ilog := by
      simp [Ilog]
    rw [hIlog_eq, ← Complex.re_ofReal_mul]
    congr 1; push_cast; field_simp [hp1_c]
  have herr_eq :
      (((4 * ((c₂ - 1 - 2 / β * c₁ : ℝ) : ℂ) * θ * p₁ * p₂) /
          ((Real.pi : ℂ) * Complex.I) ^ 2) * Ierr).re =
      ((p₂ : ℝ) / p₁) *
        (((4 * ((c₂ - 1 - 2 / β * c₁ : ℝ) : ℂ) * θ * p₁ * p₁) /
          ((Real.pi : ℂ) * Complex.I) ^ 2) * Ierr).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1; push_cast; field_simp [hp1_c]
  rw [hlog_eq, herr_eq]
  ring

/-- **Item 1 compiling counterexample (`README.md#formalization-notes` Item 1, `Wishart.tex` lines
56–57)**: on the
valid `dysonOUArray ℝ` parameters `(μ, ν) = (![5, 3], ![2, 1])`, `θ 0 1 = θ 1 0 = 1 / 10`,
`c₁ = 1 / 2`, `c₂ = 3 / 2`, `p = ![1, 2]`:
1. The true matrix `wishartContourCovMatrix` is symmetric (`Σ 0 1 = 12 = Σ 1 0`).
2. The literal `Wishart.tex` lines 56–57 formula (`wishartLitContourCovEntry`, with `p_i - 1` on
   both factors) is non-symmetric (`Σ_lit 0 1 = 3 ≠ 93 = Σ_lit 1 0`), and remains non-symmetric
   even if `c₁ ↦ c₁²` is repaired while keeping `(p_i - 1, p_i - 1)` (`3 ≠ 681 / 8`). -/
theorem wishartLitContourCovEntry_not_symm :
    let μ : Fin 2 → ℝ := ![5, 3]
    let ν : Fin 2 → ℝ := ![2, 1]
    let θ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 10
    let c₁ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let c₂ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 3 / 2
    let p : Fin 2 → ℕ := ![1, 2]
    wishartContourCovEntry 1 (μ 0) (ν 0) (μ 1) (ν 1) (θ 0 1) (c₁ 0 1) (c₂ 0 1) (p 0) (p 1) = 12 ∧
    wishartContourCovEntry 1 (μ 1) (ν 1) (μ 0) (ν 0) (θ 1 0) (c₁ 1 0) (c₂ 1 0) (p 1) (p 0) = 12 ∧
    wishartLitContourCovEntry 1 (μ 0) (ν 0) (μ 1) (ν 1) (θ 0 1) (c₁ 0 1) (c₂ 0 1) (p 0) (p 1) =
      3 ∧
    wishartLitContourCovEntry 1 (μ 1) (ν 1) (μ 0) (ν 0) (θ 1 0) (c₁ 1 0) (c₂ 1 0) (p 1) (p 0) =
      93 ∧
    wishartLitContourCovEntry 1 (μ 0) (ν 0) (μ 1) (ν 1) (θ 0 1) (c₁ 0 1) (c₂ 0 1) (p 0) (p 1) ≠
      wishartLitContourCovEntry 1 (μ 1) (ν 1) (μ 0) (ν 0) (θ 1 0) (c₁ 1 0) (c₂ 1 0) (p 1) (p 0) ∧
    ((p 1 : ℝ) / p 0) *
        wishartContourCovEntry 1 (μ 0) (ν 0) (μ 1) (ν 1) (θ 0 1) (c₁ 0 1) (c₂ 0 1) (p 0) (p 0) ≠
      ((p 0 : ℝ) / p 1) *
        wishartContourCovEntry 1 (μ 1) (ν 1) (μ 0) (ν 0) (θ 1 0) (c₁ 1 0) (c₂ 1 0) (p 1) (p 1) := by
  intro μ ν θ c₁ c₂ p
  have hdim1 : (dysonDim ℝ : ℝ) = 1 := by exact_mod_cast dysonDim_real
  have hbd_01 : (1 / 2 : ℝ) ^ 2 * (1 / 10) * Real.sqrt (5 * 2) * Real.sqrt (3 * 1) ≤ 1 := by
    have hs1 : Real.sqrt (5 * 2 : ℝ) ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hs2 : Real.sqrt (3 * 1 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    calc (1 / 2 : ℝ) ^ 2 * (1 / 10) * Real.sqrt (5 * 2) * Real.sqrt (3 * 1)
        ≤ (1 / 2 : ℝ) ^ 2 * (1 / 10) * 4 * 2 := by gcongr
      _ ≤ 1 := by norm_num
  have hbd_1 : |(1 : ℝ)| * (1 / 10) * Real.sqrt (5 * 2) * Real.sqrt (3 * 1) ≤ 1 := by
    have hs1 : Real.sqrt (5 * 2 : ℝ) ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hs2 : Real.sqrt (3 * 1 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    rw [abs_one]
    calc (1 : ℝ) * (1 / 10) * Real.sqrt (5 * 2) * Real.sqrt (3 * 1)
        ≤ 1 * (1 / 10) * 4 * 2 := by gcongr
      _ ≤ 1 := by norm_num
  have hbd_10 : (1 / 2 : ℝ) ^ 2 * (1 / 10) * Real.sqrt (3 * 1) * Real.sqrt (5 * 2) ≤ 1 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hbd_01
  have hbd_1_rev : |(1 : ℝ)| * (1 / 10) * Real.sqrt (3 * 1) * Real.sqrt (5 * 2) ≤ 1 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hbd_1
  have h01 : wishartContourCovEntry 1 (μ 0) (ν 0) (μ 1) (ν 1) (θ 0 1) (c₁ 0 1) (c₂ 0 1) (p 0)
      (p 1) = 12 := by
    dsimp [μ, ν, θ, c₁, c₂, p]
    have h := (wishartLimCovEntry_const_eq_wishartContourCovEntry ℝ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
      (c₂ := 3 / 2) hbd_01).symm
    rw [hdim1] at h
    rw [h, wishartLimCovEntry_one_two]
    norm_num
  have h10 : wishartContourCovEntry 1 (μ 1) (ν 1) (μ 0) (ν 0) (θ 1 0) (c₁ 1 0) (c₂ 1 0) (p 1)
      (p 0) = 12 := by
    dsimp [μ, ν, θ, c₁, c₂, p]
    have h := (wishartLimCovEntry_const_eq_wishartContourCovEntry ℝ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
      (c₂ := 3 / 2) hbd_10).symm
    rw [hdim1] at h
    rw [h, wishartLimCovEntry_two_one]
    norm_num
  have hlog1 : doubleSemicircleLogKernel 1 5 2 3 1 (1 / 10) 1 1 1 = 6 := by
    rw [doubleSemicircleLogKernel_eq_sum one_ne_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl le_rfl hbd_1]
    have hIcc : Finset.Icc 1 (min 1 1) = {1} := by decide
    rw [hIcc, Finset.sum_singleton, narayanaWalkWeight_one_one, narayanaWalkWeight_one_one]
    norm_num
  have herr1 : doubleSemicircleErrKernel 5 2 3 1 (1 / 10) 1 1 (3 / 2 - 1 - 2 / 1 * (1 / 2)) =
      -3 / 2 := by
    rw [doubleSemicircleErrKernel_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 10) le_rfl le_rfl, narayanaWalkWeight_one_one, narayanaWalkWeight_one_one]
    norm_num
  have hlit01 :
      wishartLitContourCovEntry 1 (μ 0) (ν 0) (μ 1) (ν 1) (θ 0 1) (c₁ 0 1) (c₂ 0 1) (p 0) (p 1) =
        3 := by
    dsimp [μ, ν, θ, c₁, c₂, p]
    rw [wishartLitContourCovEntry_eq_mul _ _ _ _ _ _ _ _ le_rfl (by decide), hlog1, herr1]
    norm_num
  have hlog2 : doubleSemicircleLogKernel 1 3 1 5 2 (1 / 10) 2 2 1 = 708 := by
    rw [doubleSemicircleLogKernel_eq_sum one_ne_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by decide) hbd_1_rev]
    have hIcc : Finset.Icc 1 (min 2 2) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), narayanaWalkWeight_two_one,
      narayanaWalkWeight_two_one, narayanaWalkWeight_two_two, narayanaWalkWeight_two_two]
    norm_num
  have herr2 : doubleSemicircleErrKernel 3 1 5 2 (1 / 10) 2 2 (3 / 2 - 1 - 2 / 1 * (1 / 2)) =
      -168 := by
    rw [doubleSemicircleErrKernel_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 10) (by decide) (by decide), narayanaWalkWeight_two_one, narayanaWalkWeight_two_one]
    norm_num
  have hlit10 :
      wishartLitContourCovEntry 1 (μ 1) (ν 1) (μ 0) (ν 0) (θ 1 0) (c₁ 1 0) (c₂ 1 0) (p 1) (p 0) =
        93 := by
    dsimp [μ, ν, θ, c₁, c₂, p]
    rw [wishartLitContourCovEntry_eq_mul _ _ _ _ _ _ _ _ (by decide) le_rfl, hlog2, herr2]
    norm_num
  have hfix00 :
      ((p 1 : ℝ) / p 0) *
          wishartContourCovEntry 1 (μ 0) (ν 0) (μ 1) (ν 1) (θ 0 1) (c₁ 0 1) (c₂ 0 1) (p 0) (p 0) =
        3 := by
    dsimp [μ, ν, θ, c₁, c₂, p]
    have h := (wishartContourCovEntry_one_one ℝ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (c₂ := 3 / 2) hbd_01).2
    rw [hdim1] at h
    rw [h]
    norm_num
  have hfix11 :
      ((p 0 : ℝ) / p 1) *
          wishartContourCovEntry 1 (μ 1) (ν 1) (μ 0) (ν 0) (θ 1 0) (c₁ 1 0) (c₂ 1 0) (p 1) (p 1) =
        681 / 8 := by
    dsimp [μ, ν, θ, c₁, c₂, p]
    have h := (wishartContourCovEntry_two_two ℝ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (c₂ := 3 / 2) hbd_10).2
    rw [hdim1] at h
    rw [h]
    norm_num
  refine ⟨h01, h10, hlit01, hlit10, ?_, ?_⟩
  · rw [hlit01, hlit10]; norm_num
  · rw [hfix00, hfix11]; norm_num

/-! #### Item 2: Refutations of Stray `|...|` in `c₁` and Linear `c₁` Scaling -/

/-- Sample space `(Fin 2 × ℕ × ℕ) → ℝ` for two independent standard real Gaussian arrays. -/
abbrev IndepTwoTimeSpace : Type := (Fin 2 × ℕ × ℕ) → ℝ

/-- Product measure of i.i.d. `N(0, 1)` entries across `Fin 2 × ℕ × ℕ`. -/
noncomputable def indepGaussianMeasure : Measure IndepTwoTimeSpace :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

/-- Two-time array of independent standard real Gaussian entries `Z i a b ω = ω (i, a, b)`. -/
def indepGaussianArray (i : Fin 2) (a b : ℕ) (ω : IndepTwoTimeSpace) : ℝ :=
  ω (i, a, b)

/-- **Item 2 compiling counterexample (`README.md#formalization-notes` Item 2, `Wishart.tex` line
39)**: for two
independent standard real Gaussian arrays `indepGaussianArray` (`c₁ = 0`, `c₂ = 1` for `i ≠ j`),
every standing Dyson moment/independence/cross-covariance hypothesis holds and the true Wishart
covariance vanishes (`wishartContourCovEntry 1 1 1 1 1 1 0 1 2 2 = 0`), yet the literal
`Wishart.tex` line 39 expression `𝔼|Z₀(0,0) Z₁(0,0)|` equals `2 / π > 0` (making the literal
linear-`c₁` covariance `4 * (2 / π) = 8 / π ≠ 0`). -/
theorem indepGaussianArray_literal_c1_pos_refutation :
    IsJointDysonEntryArray indepGaussianArray indepGaussianMeasure ∧
    (∀ i, HasDysonEntryMoments (indepGaussianArray i) indepGaussianMeasure 2 15) ∧
    (∀ i, HasDysonFourthMoments (indepGaussianArray i) indepGaussianMeasure) ∧
    HasDysonCrossCovariances indepGaussianArray indepGaussianMeasure
      (fun i j ↦ if i = j then 3 else 1) (fun i j _ ↦ if i = j then 1 else 0) ∧
    ∫ ω, |indepGaussianArray 0 0 0 ω * indepGaussianArray 1 0 0 ω| ∂indepGaussianMeasure =
      2 / Real.pi ∧
    0 < ∫ ω, |indepGaussianArray 0 0 0 ω * indepGaussianArray 1 0 0 ω| ∂indepGaussianMeasure ∧
    wishartContourCovEntry 1 1 1 1 1 1 0 1 2 2 = 0 ∧
    wishartLitContourCovEntry 1 1 1 1 1 1 (2 / Real.pi) 1 2 2 = 8 / Real.pi ∧
    wishartLitContourCovEntry 1 1 1 1 1 1 (2 / Real.pi) 1 2 2 ≠
      wishartContourCovEntry 1 1 1 1 1 1 0 1 2 2 := by
  have hindAll : iIndepFun (fun idx (ω : IndepTwoTimeSpace) ↦ ω idx) indepGaussianMeasure := by
    rw [indepGaussianMeasure]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hlaw (i : Fin 2) (a b : ℕ) :
      HasLaw (fun ω : IndepTwoTimeSpace ↦ indepGaussianArray i a b ω)
        (gaussianReal 0 1) indepGaussianMeasure :=
    ⟨(measurable_pi_apply _).aemeasurable, by
      rw [indepGaussianMeasure]; exact Measure.infinitePi_map_eval _ (i, a, b)⟩
  have hPprob : IsProbabilityMeasure indepGaussianMeasure := by
    rw [indepGaussianMeasure]; infer_instance
  have hmeas : ∀ i a b, Measurable (indepGaussianArray i a b) :=
    fun i a b ↦ measurable_pi_apply (i, a, b)
  have hjoint : IsJointDysonEntryArray indepGaussianArray indepGaussianMeasure := by
    refine ⟨hPprob, hmeas, ?_⟩
    let g : (ℕ × ℕ) × Fin 2 → IndepTwoTimeSpace → ℝ := fun p ω ↦ ω (p.2, p.1.1, p.1.2)
    have hg_ind : iIndepFun g indepGaussianMeasure := by
      refine hindAll.precomp fun p q h ↦ ?_
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.2.1 h.2.2) h.1
    refine iIndepFun_block_of_iIndepFun_prod hg_ind (fun _ ↦ measurable_pi_apply _) fun e ↦ ?_
    refine measurable_pi_dyson fun i ↦ ?_
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := g) (i := (e, i))
      (S := {e} ×ˢ Set.univ) (by simp)
  have hmean_sq (i : Fin 2) (a b : ℕ) :
      Integrable (fun ω ↦ indepGaussianArray i a b ω) indepGaussianMeasure ∧
      ∫ ω, indepGaussianArray i a b ω ∂indepGaussianMeasure = 0 ∧
      Integrable (fun ω ↦ (indepGaussianArray i a b ω) ^ 2) indepGaussianMeasure ∧
      ∫ ω, (indepGaussianArray i a b ω) ^ 2 ∂indepGaussianMeasure = 1 ∧
      Integrable (fun ω ↦ (indepGaussianArray i a b ω) ^ 4) indepGaussianMeasure ∧
      ∫ ω, (indepGaussianArray i a b ω) ^ 4 ∂indepGaussianMeasure = 3 ∧
      Integrable (fun ω ↦ ‖indepGaussianArray i a b ω‖ ^ (4 + (2 : ℝ))) indepGaussianMeasure ∧
      ∫ ω, ‖indepGaussianArray i a b ω‖ ^ (4 + (2 : ℝ)) ∂indepGaussianMeasure ≤ 15 := by
    have hm1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable le_rfl
    have hm2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (2 : ℕ)
        (ENNReal.natCast_ne_top 2)).integrable_norm_pow'
      dsimp only [id_eq] at h
      have heq : (fun x : ℝ ↦ ‖x‖ ^ 2) = fun x : ℝ ↦ x ^ 2 := by
        ext x; rw [Real.norm_eq_abs, sq_abs]
      rwa [heq] at h
    have hm4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (4 : ℕ)
        (ENNReal.natCast_ne_top 4)).integrable_norm_pow'
      dsimp only [id_eq] at h
      have heq : (fun x : ℝ ↦ ‖x‖ ^ 4) = fun x : ℝ ↦ x ^ 4 := by
        ext x; rw [Real.norm_eq_abs, (show Even 4 by decide).pow_abs]
      rwa [heq] at h
    have hm6 : Integrable (fun x : ℝ ↦ |x| ^ (4 + (2 : ℝ))) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (6 : ℕ)
        (ENNReal.natCast_ne_top 6)).integrable_norm_pow'
      dsimp only [id_eq] at h
      have heq : (fun x : ℝ ↦ ‖x‖ ^ 6) = fun x : ℝ ↦ |x| ^ (4 + (2 : ℝ)) := by
        ext x
        rw [Real.norm_eq_abs, show (4 : ℝ) + 2 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at h
    have hint1 : Integrable (fun ω ↦ indepGaussianArray i a b ω) indepGaussianMeasure := by
      have hm1' : Integrable (fun y : ℝ ↦ y)
          (indepGaussianMeasure.map (fun ω ↦ indepGaussianArray i a b ω)) := by
        rw [(hlaw i a b).map_eq]; exact hm1
      have h := (integrable_map_measure (f := fun ω ↦ indepGaussianArray i a b ω)
        (g := fun y : ℝ ↦ y) measurable_id.aestronglyMeasurable (hlaw i a b).aemeasurable).mp hm1'
      simpa [Function.comp_def] using h
    have hint2 : Integrable (fun ω ↦ (indepGaussianArray i a b ω) ^ 2) indepGaussianMeasure :=
      (integrable_map_measure (f := fun ω ↦ indepGaussianArray i a b ω)
        (g := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
        (hlaw i a b).aemeasurable).mp ((hlaw i a b).map_eq.symm ▸ hm2)
    have hint4 : Integrable (fun ω ↦ (indepGaussianArray i a b ω) ^ 4) indepGaussianMeasure :=
      (integrable_map_measure (f := fun ω ↦ indepGaussianArray i a b ω)
        (g := fun x : ℝ ↦ x ^ 4) (continuous_pow 4).aestronglyMeasurable
        (hlaw i a b).aemeasurable).mp ((hlaw i a b).map_eq.symm ▸ hm4)
    have hint6 :
        Integrable (fun ω ↦ ‖indepGaussianArray i a b ω‖ ^ (4 + (2 : ℝ))) indepGaussianMeasure := by
      have hc6 : Continuous fun x : ℝ ↦ |x| ^ (4 + (2 : ℝ)) := by
        have : (fun x : ℝ ↦ |x| ^ (4 + (2 : ℝ))) = fun x : ℝ ↦ |x| ^ (6 : ℕ) := by
          ext x; rw [show (4 : ℝ) + 2 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [this]; exact continuous_abs.pow 6
      have h := (integrable_map_measure (f := fun ω ↦ indepGaussianArray i a b ω)
        (g := fun x : ℝ ↦ |x| ^ (4 + (2 : ℝ)))
        hc6.aestronglyMeasurable (hlaw i a b).aemeasurable).mp ((hlaw i a b).map_eq.symm ▸ hm6)
      simpa [Function.comp_def, Real.norm_eq_abs] using h
    have hv1 : ∫ ω, indepGaussianArray i a b ω ∂indepGaussianMeasure = 0 := by
      have hcomp := integral_map (f := fun x : ℝ ↦ x ^ (2 * 0 + 1)) (hlaw i a b).aemeasurable
        (continuous_pow 1).aestronglyMeasurable
      rw [(hlaw i a b).map_eq] at hcomp
      have hg0 : ∫ x : ℝ, x ^ (2 * 0 + 1) ∂gaussianReal 0 1 = 0 := by
        simp
      simpa using hcomp.symm.trans hg0
    have hv2 : ∫ ω, (indepGaussianArray i a b ω) ^ 2 ∂indepGaussianMeasure = 1 := by
      have hcomp := integral_map (f := fun x : ℝ ↦ x ^ (2 * 1)) (hlaw i a b).aemeasurable
        (continuous_pow 2).aestronglyMeasurable
      rw [(hlaw i a b).map_eq] at hcomp
      simpa [Nat.doubleFactorial] using hcomp.symm.trans
        (by simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 1)
    have hv4 : ∫ ω, (indepGaussianArray i a b ω) ^ 4 ∂indepGaussianMeasure = 3 := by
      have hcomp := integral_map (f := fun x : ℝ ↦ x ^ (2 * 2)) (hlaw i a b).aemeasurable
        (continuous_pow 4).aestronglyMeasurable
      rw [(hlaw i a b).map_eq] at hcomp
      have hdf : (Nat.doubleFactorial (2 * 2 - 1) : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
      simpa [hdf] using hcomp.symm.trans
        (by simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 2)
    have hv6 : ∫ ω, ‖indepGaussianArray i a b ω‖ ^ (4 + (2 : ℝ)) ∂indepGaussianMeasure ≤ 15 := by
      have heq6 : (fun ω ↦ ‖indepGaussianArray i a b ω‖ ^ (4 + (2 : ℝ))) =
          fun ω ↦ (indepGaussianArray i a b ω) ^ (2 * 3) := by
        ext ω
        rw [Real.norm_eq_abs, show (4 : ℝ) + 2 = ((2 * 3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          (even_two_mul 3).pow_abs]
      have hcomp := integral_map (f := fun x : ℝ ↦ x ^ (2 * 3)) (hlaw i a b).aemeasurable
        (continuous_pow 6).aestronglyMeasurable
      rw [(hlaw i a b).map_eq] at hcomp
      have hdf : (Nat.doubleFactorial (2 * 3 - 1) : ℝ) = 15 := by norm_num [Nat.doubleFactorial]
      have hv6_eq : ∫ ω, (indepGaussianArray i a b ω) ^ (2 * 3) ∂indepGaussianMeasure = 15 := by
        simpa [hdf] using hcomp.symm.trans
          (by simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 3)
      rw [heq6, hv6_eq]
    exact ⟨hint1, hv1, hint2, hv2, hint4, hv4, hint6, hv6⟩
  have hmom : ∀ i, HasDysonEntryMoments (indepGaussianArray i) indepGaussianMeasure 2 15 :=
    fun i ↦ ⟨by norm_num, by norm_num, hmeas i,
      fun a b u ↦ by
        fin_cases u
        change Integrable (fun ω ↦ dysonBasis.repr (indepGaussianArray i a b ω) 0)
            indepGaussianMeasure ∧
          ∫ ω, dysonBasis.repr (indepGaussianArray i a b ω) 0 ∂indepGaussianMeasure = 0
        simpa only [dysonBasis_repr_real_zero] using ⟨(hmean_sq i a b).1, (hmean_sq i a b).2.1⟩,
      fun a b u ↦ by
        fin_cases u
        change Integrable (fun ω ↦ dysonBasis.repr (indepGaussianArray i a b ω) 0 ^ 2)
            indepGaussianMeasure ∧
          ∫ ω, dysonBasis.repr (indepGaussianArray i a b ω) 0 ^ 2 ∂indepGaussianMeasure =
            1 / (dysonDim ℝ : ℝ)
        have hrepr : (fun ω ↦ dysonBasis.repr (indepGaussianArray i a b ω) 0 ^ 2) =
            fun ω ↦ (indepGaussianArray i a b ω) ^ 2 := by
          ext ω; rw [dysonBasis_repr_real_zero]
        rw [hrepr]
        simpa only [dysonBasis_repr_real_zero, dysonDim_real, Nat.cast_one, div_one] using
          ⟨(hmean_sq i a b).2.2.1, (hmean_sq i a b).2.2.2.1⟩,
      fun a b ↦ (hmean_sq i a b).2.2.2.2.2.2⟩
  have h4 : ∀ i, HasDysonFourthMoments (indepGaussianArray i) indepGaussianMeasure :=
    fun i ↦ ⟨fun a b u ↦ by
      fin_cases u
      change Integrable (fun ω ↦ dysonBasis.repr (indepGaussianArray i a b ω) 0 ^ 4)
          indepGaussianMeasure ∧
        ∫ ω, dysonBasis.repr (indepGaussianArray i a b ω) 0 ^ 4 ∂indepGaussianMeasure =
          3 / (dysonDim ℝ : ℝ) ^ 2
      have hrepr : (fun ω ↦ dysonBasis.repr (indepGaussianArray i a b ω) 0 ^ 4) =
          fun ω ↦ (indepGaussianArray i a b ω) ^ 4 := by
        ext ω; rw [dysonBasis_repr_real_zero]
      rw [hrepr]
      simpa only [dysonBasis_repr_real_zero, dysonDim_real, Nat.cast_one, one_pow, div_one] using
        ⟨(hmean_sq i a b).2.2.2.2.1, (hmean_sq i a b).2.2.2.2.2.1⟩,
      fun a b ↦ by
        have heq4 : (fun ω ↦ ‖indepGaussianArray i a b ω‖ ^ 4) =
            fun ω ↦ (indepGaussianArray i a b ω) ^ 4 := by
          ext ω; rw [Real.norm_eq_abs, (show Even 4 by decide).pow_abs]
        simp only [heq4, dysonDim_real, Nat.cast_one, show (1 : ℝ) + 2 / 1 = 3 by norm_num]
        exact ⟨(hmean_sq i a b).2.2.2.2.1, (hmean_sq i a b).2.2.2.2.2.1⟩⟩
  have hcov : HasDysonCrossCovariances indepGaussianArray indepGaussianMeasure
      (fun i j ↦ if i = j then 3 else 1) (fun i j _ ↦ if i = j then 1 else 0) := by
    refine ⟨fun i j a b ↦ ?_, fun i j a b u v ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        have heq4 :
            (fun ω ↦ ‖indepGaussianArray i a b ω‖ ^ 2 * ‖indepGaussianArray i a b ω‖ ^ 2) =
            fun ω ↦ (indepGaussianArray i a b ω) ^ 4 := by
          ext ω; rw [Real.norm_eq_abs, sq_abs]; ring
        simp only [↓reduceIte, heq4]
        exact ⟨(hmean_sq i a b).2.2.2.2.1, (hmean_sq i a b).2.2.2.2.2.1⟩
      · simp only [hij, ↓reduceIte]
        have hind : IndepFun
            (fun ω ↦ ‖indepGaussianArray i a b ω‖ ^ 2)
            (fun ω ↦ ‖indepGaussianArray j a b ω‖ ^ 2) indepGaussianMeasure :=
          (hindAll.indepFun (i := (i, a, b)) (j := (j, a, b)) (by simp [hij])).comp
            (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
        have hi2 : Integrable (fun ω ↦ ‖indepGaussianArray i a b ω‖ ^ 2) indepGaussianMeasure := by
          simpa [Real.norm_eq_abs, sq_abs] using (hmean_sq i a b).2.2.1
        have hj2 : Integrable (fun ω ↦ ‖indepGaussianArray j a b ω‖ ^ 2) indepGaussianMeasure := by
          simpa [Real.norm_eq_abs, sq_abs] using (hmean_sq j a b).2.2.1
        refine ⟨hind.integrable_mul hi2 hj2, ?_⟩
        rw [hind.integral_fun_mul_eq_mul_integral hi2.aestronglyMeasurable
          hj2.aestronglyMeasurable]
        simp [Real.norm_eq_abs, sq_abs, (hmean_sq i a b).2.2.2.1, (hmean_sq j a b).2.2.2.1]
    · fin_cases u; fin_cases v
      change Integrable (fun ω ↦ dysonBasis.repr (indepGaussianArray i a b ω) 0 *
          dysonBasis.repr (indepGaussianArray j a b ω) 0) indepGaussianMeasure ∧
        ∫ ω, dysonBasis.repr (indepGaussianArray i a b ω) 0 *
          dysonBasis.repr (indepGaussianArray j a b ω) 0 ∂indepGaussianMeasure =
          (if (0 : Fin (dysonDim ℝ)) = 0 then
            (if i = j then (1 : ℝ) else 0) / (dysonDim ℝ : ℝ) else 0)
      have hrepr : (fun ω ↦ dysonBasis.repr (indepGaussianArray i a b ω) 0 *
          dysonBasis.repr (indepGaussianArray j a b ω) 0) =
          fun ω ↦ indepGaussianArray i a b ω * indepGaussianArray j a b ω := by
        ext ω; simp only [dysonBasis_repr_real_zero]
      rw [hrepr]
      by_cases hij : i = j
      · subst hij
        have hsq : (fun ω ↦ indepGaussianArray i a b ω * indepGaussianArray i a b ω) =
            fun ω ↦ (indepGaussianArray i a b ω) ^ 2 := by
          ext ω; ring
        rw [hsq]
        refine ⟨(hmean_sq i a b).2.2.1, ?_⟩
        rw [(hmean_sq i a b).2.2.2.1]
        split_ifs with h00 h11
        · simp [dysonDim_real]
        · exact False.elim (h11 rfl)
        · exact False.elim (h00 rfl)
      · have hind : IndepFun (fun ω ↦ indepGaussianArray i a b ω)
            (fun ω ↦ indepGaussianArray j a b ω) indepGaussianMeasure :=
          hindAll.indepFun (i := (i, a, b)) (j := (j, a, b)) (by simp [hij])
        refine ⟨hind.integrable_mul (hmean_sq i a b).1 (hmean_sq j a b).1, ?_⟩
        rw [hind.integral_fun_mul_eq_mul_integral (hmeas i a b).aestronglyMeasurable
          (hmeas j a b).aestronglyMeasurable, (hmean_sq i a b).2.1, (hmean_sq j a b).2.1,
          zero_mul]
        split_ifs with h00
        · simp
        · rfl
  have habs_val :
      ∫ ω, |indepGaussianArray 0 0 0 ω * indepGaussianArray 1 0 0 ω| ∂indepGaussianMeasure =
        2 / Real.pi := by
    have hind : IndepFun (fun ω ↦ |indepGaussianArray 0 0 0 ω|)
        (fun ω ↦ |indepGaussianArray 1 0 0 ω|) indepGaussianMeasure :=
      (hindAll.indepFun (i := ((0 : Fin 2), 0, 0)) (j := (1, 0, 0)) (by simp)).comp
        continuous_abs.measurable continuous_abs.measurable
    have h0_abs :
        ∫ ω, |indepGaussianArray 0 0 0 ω| ∂indepGaussianMeasure = Real.sqrt (2 / Real.pi) := by
      have hcomp := integral_map (f := fun x : ℝ ↦ |x|) (hlaw 0 0 0).aemeasurable
        continuous_abs.aestronglyMeasurable
      rw [(hlaw 0 0 0).map_eq] at hcomp
      simpa [indepGaussianArray] using hcomp.symm.trans (by
        simpa using TauCeti.Probability.integral_abs_gaussianReal 1)
    have h1_abs :
        ∫ ω, |indepGaussianArray 1 0 0 ω| ∂indepGaussianMeasure = Real.sqrt (2 / Real.pi) := by
      have hcomp := integral_map (f := fun x : ℝ ↦ |x|) (hlaw 1 0 0).aemeasurable
        continuous_abs.aestronglyMeasurable
      rw [(hlaw 1 0 0).map_eq] at hcomp
      simpa [indepGaussianArray] using hcomp.symm.trans (by
        simpa using TauCeti.Probability.integral_abs_gaussianReal 1)
    have hmul_eq : (fun ω ↦ |indepGaussianArray 0 0 0 ω * indepGaussianArray 1 0 0 ω|) =
        fun ω ↦ |indepGaussianArray 0 0 0 ω| * |indepGaussianArray 1 0 0 ω| := by
      ext ω; exact abs_mul _ _
    rw [hmul_eq, hind.integral_fun_mul_eq_mul_integral
        ((hmeas 0 0 0).norm.aestronglyMeasurable) ((hmeas 1 0 0).norm.aestronglyMeasurable),
      h0_abs, h1_abs, ← sq, Real.sq_sqrt (by positivity)]
  have h0_cov : wishartContourCovEntry 1 1 1 1 1 1 0 1 2 2 = 0 := by
    have hdim1 : (dysonDim ℝ : ℝ) = 1 := by exact_mod_cast dysonDim_real
    have h := (wishartLimCovEntry_const_eq_wishartContourCovEntry ℝ one_pos one_pos one_pos
      one_pos zero_le_one (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
      (c₁ := 0) (c₂ := 1) (by norm_num)).symm.trans
      (wishartLimCovEntry_two_two ℝ 1 1 1 1 1 1 (fun _ ↦ 0))
    rw [hdim1, psiDyson_const (𝔽 := ℝ) 0 (by omega)] at h
    simpa using h
  have hlit_cov :
      wishartLitContourCovEntry 1 1 1 1 1 1 (2 / Real.pi) 1 2 2 = 8 / Real.pi := by
    have hlog := doubleSemicircleLogKernel_eq_sum one_ne_zero one_pos one_pos one_pos one_pos
      one_pos (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) (q := 1) (by norm_num)
    have hIcc : Finset.Icc 1 (min 2 2) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), narayanaWalkWeight_two_one,
      narayanaWalkWeight_two_two] at hlog
    have herr := doubleSemicircleErrKernel_eq zero_le_one zero_le_one zero_le_one zero_le_one 1
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) (1 - 1 - 2 / 1 * (2 / Real.pi))
    rw [narayanaWalkWeight_two_one] at herr
    rw [wishartLitContourCovEntry_eq_mul _ _ _ _ _ _ _ _ (by decide) (by decide),
      div_self (by norm_num), one_mul, hlog, herr]
    norm_num
    ring
  refine ⟨hjoint, hmom, h4, hcov, habs_val, habs_val ▸ div_pos two_pos Real.pi_pos, h0_cov,
    hlit_cov, ?_⟩
  rw [hlit_cov, h0_cov]
  exact (div_pos (by norm_num) Real.pi_pos).ne'

/-- **Items 2 & 4 end-to-end refutation on `dysonOUArray ℝ` (`README.md#formalization-notes` Items 2
& 4,
`Wishart.tex` lines 99–105)**: on the real stationary Ornstein–Uhlenbeck ensemble with `γ = 1`,
`s = ![0, Real.log 2]` (`c₁ = 1 / 2`, `c₂ = 3 / 2`), `p = ![2, 2]`, and top-left submatrix sizes
`(5 L) × (2 L)` and `(3 L) × (1 L)` (`θ = 1 / 10`):
1. The entrywise cross-covariance satisfies `HasDysonCrossCovariances` with `c₁ = 1 / 2` and
   `c₂ = 3 / 2`.
2. The recentered Wishart trace covariance `𝔼[\widetilde{X}_L(0) \widetilde{X}_L(1)]` converges
   to `681 / 4` (`170.25 ≠ 186`).
3. The untruncated Wishart trace vector converges in distribution to `multivariateGaussian 0 Σ`
   with `Σ 0 1 = 681 / 4 ≠ 186`. -/
theorem dysonOU_two_two_cov_and_clt_refutation :
    let γ : ℝ := 1
    let s : Fin 2 → ℝ := ![0, Real.log 2]
    let p : Fin 2 → ℕ := ![2, 2]
    let a : Fin 2 → ℕ := ![5, 3]
    let b : Fin 2 → ℕ := ![2, 1]
    let c₁ : Fin 2 → Fin 2 → ℝ := fun i j ↦ Real.exp (-γ * |s i - s j|)
    let c₂ : Fin 2 → Fin 2 → ℝ := fun i j ↦
      1 + (2 / (dysonDim ℝ : ℝ)) * Real.exp (-2 * γ * |s i - s j|)
    let θ : Fin 2 → Fin 2 → ℝ := fun i j ↦
      ((min (a i) (a j) : ℝ) * (min (b i) (b j) : ℝ)) /
        ((a i : ℝ) * (b i : ℝ) * (a j : ℝ) * (b j : ℝ))
    HasDysonCrossCovariances (dysonOUArray ℝ (fun _ ↦ γ) s) (dysonOUMeasure ℝ 2)
      (fun i j ↦ if i = j then 3 else 3 / 2) (fun i j _ ↦ if i = j then 1 else 1 / 2) ∧
    Tendsto (fun L : ℕ ↦
      ∫ ω,
        recenteredWishartTraceVector (dysonOUMeasure ℝ 2) (dysonOUArray ℝ (fun _ ↦ γ) s)
          (truncTau 2) (fun i L ↦ topLeftEmb (a i * L))
          (fun i L ↦ topLeftEmb (b i * L)) p L ω 0 *
        recenteredWishartTraceVector (dysonOUMeasure ℝ 2) (dysonOUArray ℝ (fun _ ↦ γ) s)
          (truncTau 2) (fun i L ↦ topLeftEmb (a i * L))
          (fun i L ↦ topLeftEmb (b i * L)) p L ω 1 ∂dysonOUMeasure ℝ 2)
      atTop (𝓝 (681 / 4)) ∧
    TendstoInDistribution
      (wishartTraceVector (dysonOUMeasure ℝ 2) (dysonOUArray ℝ (fun _ ↦ γ) s)
        (fun i L ↦ topLeftEmb (a i * L)) (fun i L ↦ topLeftEmb (b i * L)) p)
      atTop id (fun _ ↦ dysonOUMeasure ℝ 2)
      (multivariateGaussian 0 (wishartContourCovMatrix (dysonDim ℝ : ℝ)
        (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) θ c₁ c₂ p)) ∧
    wishartContourCovMatrix (dysonDim ℝ : ℝ) (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ))
      θ c₁ c₂ p 0 1 = 681 / 4 ∧
    (681 / 4 : ℝ) ≠ 186 := by
  intro γ s p a b c₁ c₂ θ
  have hs : Monotone s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [s] at hij ⊢
    · exact le_rfl
    · exact Real.log_nonneg one_le_two
    · exfalso; exact absurd hij (by decide)
    · exact le_rfl
  have hc₁_01 : Real.exp (-γ * |s 0 - s 1|) = 1 / 2 := by
    have hlog_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have habs : |s 0 - s 1| = Real.log 2 := by
      simp [s, abs_of_nonneg hlog_nonneg]
    rw [habs, show -γ * Real.log 2 = -Real.log 2 by simp [γ], Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hcov := dysonOU_real_fourth_cross_moment zero_le_one hs hc₁_01
  have hclt := dysonOUArray_satisfies_clt_hypotheses ℝ (θ := fun _ ↦ γ) (fun _ ↦ zero_le_one) hs
  obtain ⟨hm, hn, _, hθ_lim⟩ := tendsto_topLeft_linear_overlap a b
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  have hp1 : ∀ i : Fin 2, 1 ≤ p i := fun i ↦ by fin_cases i <;> decide
  have hp2 : ∀ i : Fin 2, p i ≤ 2 := fun i ↦ by fin_cases i <;> decide
  have hlim_cov := tendsto_integral_mul_recenteredWishartTraceStat
    hclt.2.1 (fun i ↦ hclt.2.2.1 i) hcov
    (fun i ↦ Nat.cast_pos.mpr (by fin_cases i <;> decide))
    (fun i ↦ Nat.cast_pos.mpr (by fin_cases i <;> decide))
    hm hn (fun i L ↦ topLeftEmb (a i * L)) (fun i L ↦ topLeftEmb (b i * L)) hθ_lim 0 1
    (hp1 0) (hp1 1)
  have hθ01 : θ 0 1 = 1 / 10 := by norm_num [θ, a, b]
  have ha0 : (a 0 : ℝ) = 5 := by norm_num [a]
  have hb0 : (b 0 : ℝ) = 2 := by norm_num [b]
  have ha1 : (a 1 : ℝ) = 3 := by norm_num [a]
  have hb1 : (b 1 : ℝ) = 1 := by norm_num [b]
  have hp0 : p 0 = 2 := rfl
  have hp1' : p 1 = 2 := rfl
  have hlim_val : wishartLimCovEntry ℝ (a 0 : ℝ) (b 0 : ℝ) (a 1 : ℝ) (b 1 : ℝ) (θ 0 1)
      (3 / 2) (fun _ ↦ 1 / 2) (p 0) (p 1) = 681 / 4 := by
    have hdim1 : (dysonDim ℝ : ℝ) = 1 := by exact_mod_cast dysonDim_real
    have hpsi : psiDyson (𝔽 := ℝ) (fun _ ↦ (1 / 2 : ℝ)) 2 = (1 / 2 : ℝ) ^ 4 :=
      psiDyson_const (𝔽 := ℝ) (1 / 2) (by omega)
    rw [ha0, hb0, ha1, hb1, hp0, hp1', wishartLimCovEntry_two_two, hdim1, hpsi, hθ01]
    norm_num
  have hc1_val : c₁ 0 1 = 1 / 2 := hc₁_01
  have hc2_val : c₂ 0 1 = 3 / 2 := by
    dsimp [c₂]
    rw [Nat.cast_one,
      show -2 * γ * |s 0 - s 1| = (-γ * |s 0 - s 1|) + (-γ * |s 0 - s 1|) by ring,
      Real.exp_add, hc₁_01]
    norm_num
  have hbd_01 : (1 / 2 : ℝ) ^ 2 * (1 / 10) * Real.sqrt (5 * 2) * Real.sqrt (3 * 1) ≤ 1 := by
    have hs1 : Real.sqrt (5 * 2 : ℝ) ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hs2 : Real.sqrt (3 * 1 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    calc (1 / 2 : ℝ) ^ 2 * (1 / 10) * Real.sqrt (5 * 2) * Real.sqrt (3 * 1)
        ≤ (1 / 2 : ℝ) ^ 2 * (1 / 10) * 4 * 2 := by gcongr
      _ ≤ 1 := by norm_num
  have hcont_val : wishartContourCovMatrix (dysonDim ℝ : ℝ)
      (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) θ c₁ c₂ p 0 1 = 681 / 4 := by
    rw [wishartContourCovMatrix_apply, ha0, hb0, ha1, hb1, hp0, hp1', hc1_val, hc2_val, hθ01,
      ← wishartLimCovEntry_const_eq_wishartContourCovEntry ℝ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) hbd_01]
    have hdim1 : (dysonDim ℝ : ℝ) = 1 := by exact_mod_cast dysonDim_real
    have hpsi : psiDyson (𝔽 := ℝ) (fun _ ↦ (1 / 2 : ℝ)) 2 = (1 / 2 : ℝ) ^ 4 :=
      psiDyson_const (𝔽 := ℝ) (1 / 2) (by omega)
    rw [wishartLimCovEntry_two_two, hdim1, hpsi]
    norm_num
  have htd := dysonOUArray_tendstoInDistribution_contour ℝ zero_le_one hs hp1 hp2
    a b (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  have hcov_simp :
      (fun (_ : Fin (dysonDim ℝ)) ↦ if (0 : Fin 2) = 1 then (1 : ℝ) else 1 / 2) =
      fun _ ↦ 1 / 2 := by
    ext _; simp
  have hc2_simp : (if (0 : Fin 2) = 1 then (3 : ℝ) else 3 / 2) = 3 / 2 := by norm_num
  rw [hcov_simp, hc2_simp, hlim_val] at hlim_cov
  exact ⟨hcov, hlim_cov, htd, hcont_val, by norm_num⟩

/-! #### Item 3: Refutation of the Missing `-` Sign in Section 3 Full-Circle Display -/

/-- **Item 3 compiling counterexample (`README.md#formalization-notes` Item 3, `Wishart.tex` line
93)**: at the valid
single-time real Gaussian parameters `β = 1`, `μ₁ = ν₁ = μ₂ = ν₂ = 1`, `θ = 1 / 2`, `c₁ = 1`,
`c₂ = 3`, `p₁ = p₂ = 1` (for which `K_err = 0`), the true covariance is
`wishartContourCovEntry 1 1 1 1 1 (1 / 2) 1 3 1 1 = 1` (`= doubleSemicircleLogKernel ... > 0`),
whereas evaluating the paper's literal `+` full-circle integral (line 93) yields `-1 ≠ 1`. -/
theorem wishartLitCircleIntegral_sign_refutation :
    let β : ℝ := 1
    let μ₁ : ℝ := 1
    let ν₁ : ℝ := 1
    let μ₂ : ℝ := 1
    let ν₂ : ℝ := 1
    let θ : ℝ := 1 / 2
    let c₁ : ℝ := 1
    let c₂ : ℝ := 3
    let litCircleVal : ℝ :=
      (c₁ * θ⁻¹ / (2 * β * Real.pi ^ 2)) *
        (∮ z₁ in C(0, Real.sqrt (μ₁ * ν₁)), ∮ z₂ in C(0, Real.sqrt (μ₂ * ν₂)),
          (((μ₁ + ν₁ + 2 * z₁.re : ℝ) : ℂ) ^ 1 *
            ((μ₂ + ν₂ + 2 * z₂.re : ℝ) : ℂ) ^ 1) /
          ((θ⁻¹ : ℂ) - z₁ * z₂) ^ 2).re
    doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ 1 1 (c₁ ^ 2) = 1 ∧
    wishartContourCovEntry β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ 1 1 = 1 ∧
    litCircleVal = -1 ∧
    litCircleVal ≠ doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ 1 1 (c₁ ^ 2) ∧
    litCircleVal ≠ wishartContourCovEntry β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ 1 1 := by
  intro β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ litCircleVal
  have hc : |c₁ ^ 2| * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) < 1 := by
    norm_num [c₁, θ, μ₁, ν₁, μ₂, ν₂]
  have hlog_eq := doubleSemicircleLogKernel_eq_circleIntegral (β := β) one_ne_zero one_pos one_pos
    one_pos one_pos (by norm_num [θ]) le_rfl le_rfl hc
  have hdim1 : (dysonDim ℝ : ℝ) = 1 := by exact_mod_cast dysonDim_real
  have hcov_eq : wishartContourCovEntry β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ 1 1 = 1 := by
    have hc' : c₁ ^ 2 * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) ≤ 1 := by
      simpa [c₁, abs_one] using hc.le
    have h := (wishartContourCovEntry_one_one ℝ (μ₁ := μ₁) (ν₁ := ν₁) (μ₂ := μ₂) (ν₂ := ν₂)
      (θ := θ) (c₁ := c₁) (c₂ := c₂) one_pos one_pos one_pos one_pos (by norm_num [θ]) hc').2
    rw [hdim1] at h
    exact h.trans (by norm_num [c₂, θ])
  have hlog_val : doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ 1 1 (c₁ ^ 2) = 1 := by
    have hs := wishartContourCovEntry_singleTime_gaussian_eq 1 1 1 1 1 (1 / 2) 1 1
    simp only [show (1 : ℝ) + 2 / 1 = 3 by norm_num] at hs
    dsimp only [β, μ₁, ν₁, μ₂, ν₂, θ, c₁, c₂] at hcov_eq ⊢
    rw [one_pow, ← hs]
    exact hcov_eq
  have hneg : litCircleVal = -doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ 1 1 (c₁ ^ 2) := by
    rw [hlog_eq]
    dsimp [litCircleVal, c₁, β, μ₁, ν₁, μ₂, ν₂, θ]
    simp only [one_pow, Complex.ofReal_one, one_mul]
    ring
  have hlit : litCircleVal = -1 := by rw [hneg, hlog_val]
  refine ⟨hlog_val, hcov_eq, hlit, ?_, ?_⟩
  · rw [hlit, hlog_val]; norm_num
  · rw [hlit, hcov_eq]; norm_num

/-! #### Item 5: Heavy-Tailed `(4 + ε)` Counterexample for Untruncated `Tr(W_i^p)` (`p ≥ 3`) -/

/-- Sample space `(Fin 2 × ℕ × ℕ) → ℝ` for two independent heavy-tailed Dyson arrays. -/
abbrev ParetoMixSpace : Type := (Fin 2 × ℕ × ℕ) → ℝ

/-- Symmetric Pareto(`5`)-Dirac mixture law:
`μ = (2 / 5) δ_0 + (3 / 10) paretoMeasure 1 5 + (3 / 10) (paretoMeasure 1 5).map (-·)`.
It has mean `0`, variance `1`, fourth moment `3 = 1 + 2 / 1`, finite `(4 + 1 / 2)`-th moment `6`,
and divergent `2p`-th moment for all `p ≥ 3`. -/
noncomputable def paretoMixLaw : Measure ℝ :=
  ((2 / 5 : ENNReal) • Measure.dirac 0) +
    (((3 / 10 : ENNReal) • paretoMeasure 1 5) +
      ((3 / 10 : ENNReal) • (paretoMeasure 1 5).map Neg.neg))

/-- Infinite product probability measure with i.i.d. `paretoMixLaw` entries. -/
noncomputable def paretoMixMeasure : Measure ParetoMixSpace :=
  Measure.infinitePi fun _ ↦ paretoMixLaw

/-- Two-time heavy-tailed real Dyson array `Z i a b ω = ω (i, a, b)`. -/
def paretoMixArray (i : Fin 2) (a b : ℕ) (ω : ParetoMixSpace) : ℝ :=
  ω (i, a, b)

private lemma paretoMixLaw_isProbabilityMeasure : IsProbabilityMeasure paretoMixLaw := by
  have _ : IsProbabilityMeasure (paretoMeasure (1 : ℝ) 5) :=
    isProbabilityMeasure_paretoMeasure one_pos (by norm_num)
  refine ⟨?_⟩
  simp only [paretoMixLaw, add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
  have h2 : ENNReal.ofReal (2 / 5 : ℝ) = 2 / 5 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 5)]; norm_num
  have h3 : ENNReal.ofReal (3 / 10 : ℝ) = 3 / 10 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 10)]; norm_num
  rw [← h2, ← h3, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integrable_paretoMixLaw_iff {f : ℝ → ℝ} :
    Integrable f paretoMixLaw ↔
      Integrable f (paretoMeasure 1 5) ∧ Integrable f ((paretoMeasure 1 5).map Neg.neg) := by
  have h1 : (2 / 5 : ENNReal) ≠ ∞ := by finiteness
  have h2 : (3 / 10 : ENNReal) ≠ 0 := by norm_num
  have h3 : (3 / 10 : ENNReal) ≠ ∞ := by finiteness
  rw [paretoMixLaw, integrable_add_measure, integrable_add_measure,
    integrable_smul_measure h2 h3, integrable_smul_measure h2 h3]
  have hdir : Integrable f ((2 / 5 : ENNReal) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure h1
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdir, h⟩⟩

private lemma paretoMixLaw_rpow_moment {q : ℝ} (hq : q < 5) (hq0 : q ≠ 0) :
    Integrable (fun y : ℝ ↦ |y| ^ q) paretoMixLaw ∧
      ∫ y : ℝ, |y| ^ q ∂paretoMixLaw = (3 / 5 : ℝ) * (5 / (5 - q)) := by
  have h1 : (2 / 5 : ENNReal) ≠ ∞ := by finiteness
  have h3 : (3 / 10 : ENNReal) ≠ ∞ := by finiteness
  have hmeas_abs_rpow : Measurable (fun y : ℝ ↦ |y| ^ q) :=
    continuous_abs.measurable.pow_const q
  have hint_p : Integrable (fun y : ℝ ↦ |y| ^ q) (paretoMeasure 1 5) := by
    refine (integrable_congr ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 5).mono
      fun y hy ↦ ?_)).mpr ((TauCeti.Probability.integrable_rpow_paretoMeasure_iff one_pos
        (by norm_num) q).mpr hq)
    rw [abs_of_nonneg (zero_le_one.trans hy)]
  have hint_neg : Integrable (fun y : ℝ ↦ |y| ^ q) ((paretoMeasure 1 5).map Neg.neg) := by
    rw [integrable_map_measure hmeas_abs_rpow.aestronglyMeasurable measurable_neg.aemeasurable]
    simpa [Function.comp_def, abs_neg] using hint_p
  have hint : Integrable (fun y : ℝ ↦ |y| ^ q) paretoMixLaw :=
    integrable_paretoMixLaw_iff.mpr ⟨hint_p, hint_neg⟩
  have hval_p : ∫ y : ℝ, |y| ^ q ∂paretoMeasure 1 5 = 5 / (5 - q) := by
    have heq : (fun y : ℝ ↦ |y| ^ q) =ᵐ[paretoMeasure 1 5] fun y : ℝ ↦ y ^ q :=
      (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 5).mono fun y hy ↦ by
        dsimp only; rw [abs_of_nonneg (zero_le_one.trans hy)]
    rw [integral_congr_ae heq, TauCeti.Probability.integral_rpow_paretoMeasure one_pos
      (by norm_num) hq, Real.one_rpow, mul_one]
  have hval_neg : ∫ y : ℝ, |y| ^ q ∂((paretoMeasure 1 5).map Neg.neg) = 5 / (5 - q) := by
    rw [integral_map measurable_neg.aemeasurable hmeas_abs_rpow.aestronglyMeasurable]
    simpa [abs_neg] using hval_p
  have hdir_int : Integrable (fun y : ℝ ↦ |y| ^ q) ((2 / 5 : ENNReal) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure h1
  have hsum_int : Integrable (fun y : ℝ ↦ |y| ^ q)
      (((3 / 10 : ENNReal) • paretoMeasure 1 5) +
        ((3 / 10 : ENNReal) • (paretoMeasure 1 5).map Neg.neg)) :=
    (integrable_add_measure).mpr ⟨hint_p.smul_measure h3, hint_neg.smul_measure h3⟩
  have htot : ∫ y : ℝ, |y| ^ q ∂paretoMixLaw = (3 / 5 : ℝ) * (5 / (5 - q)) := by
    rw [paretoMixLaw, integral_add_measure hdir_int hsum_int,
      integral_add_measure (hint_p.smul_measure h3) (hint_neg.smul_measure h3),
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac _ 0, hval_p, hval_neg]
    simp only [smul_eq_mul, abs_zero, Real.zero_rpow hq0, mul_zero, zero_add,
      ENNReal.toReal_div, ENNReal.toReal_ofNat]
    ring
  exact ⟨hint, htot⟩

private lemma paretoMixLaw_mean_zero :
    Integrable (fun y : ℝ ↦ y) paretoMixLaw ∧ ∫ y : ℝ, y ∂paretoMixLaw = 0 := by
  have h1 : (2 / 5 : ENNReal) ≠ ∞ := by finiteness
  have h3 : (3 / 10 : ENNReal) ≠ ∞ := by finiteness
  have hint_p : Integrable (fun y : ℝ ↦ y) (paretoMeasure 1 5) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos (by norm_num)).mpr (by norm_num)
  have hint_neg : Integrable (fun y : ℝ ↦ y) ((paretoMeasure 1 5).map Neg.neg) :=
    (integrable_map_measure (f := Neg.neg) (g := fun y : ℝ ↦ y)
      measurable_id.aestronglyMeasurable measurable_neg.aemeasurable).mpr hint_p.neg
  have hint : Integrable (fun y : ℝ ↦ y) paretoMixLaw :=
    integrable_paretoMixLaw_iff.mpr ⟨hint_p, hint_neg⟩
  have hval_p : ∫ y : ℝ, y ∂paretoMeasure 1 5 = 5 / 4 := by
    rw [TauCeti.Probability.integral_id_paretoMeasure one_pos (by norm_num)]; norm_num
  have hval_neg : ∫ y : ℝ, y ∂((paretoMeasure 1 5).map Neg.neg) = -(5 / 4) := by
    have hmap : ∫ y : ℝ, id y ∂((paretoMeasure 1 5).map Neg.neg) =
        ∫ y : ℝ, -y ∂paretoMeasure 1 5 :=
      integral_map measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
    dsimp only [id] at hmap
    rw [hmap, integral_neg, hval_p]
  have hdir_int : Integrable (fun y : ℝ ↦ y) ((2 / 5 : ENNReal) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure h1
  have hsum_int : Integrable (fun y : ℝ ↦ y)
      (((3 / 10 : ENNReal) • paretoMeasure 1 5) +
        ((3 / 10 : ENNReal) • (paretoMeasure 1 5).map Neg.neg)) :=
    (integrable_add_measure).mpr ⟨hint_p.smul_measure h3, hint_neg.smul_measure h3⟩
  refine ⟨hint, ?_⟩
  rw [paretoMixLaw, integral_add_measure hdir_int hsum_int,
    integral_add_measure (hint_p.smul_measure h3) (hint_neg.smul_measure h3),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac _ 0, hval_p, hval_neg]
  simp only [smul_eq_mul, mul_zero, zero_add]
  ring

private lemma paretoMixLaw_sq_one :
    Integrable (fun y : ℝ ↦ y ^ 2) paretoMixLaw ∧ ∫ y : ℝ, y ^ 2 ∂paretoMixLaw = 1 := by
  have hm := paretoMixLaw_rpow_moment (q := 2) (by norm_num) (by norm_num)
  have heq : (fun y : ℝ ↦ |y| ^ (2 : ℝ)) = fun y : ℝ ↦ y ^ 2 := by
    ext y; rw [Real.rpow_two, sq_abs]
  rw [heq] at hm; exact ⟨hm.1, hm.2.trans (by norm_num)⟩

private lemma paretoMixLaw_pow_four_three :
    Integrable (fun y : ℝ ↦ y ^ 4) paretoMixLaw ∧ ∫ y : ℝ, y ^ 4 ∂paretoMixLaw = 3 := by
  have hm := paretoMixLaw_rpow_moment (q := 4) (by norm_num) (by norm_num)
  have heq : (fun y : ℝ ↦ |y| ^ (4 : ℝ)) = fun y : ℝ ↦ y ^ 4 := by
    ext y; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      (show Even 4 by decide).pow_abs]
  rw [heq] at hm; exact ⟨hm.1, hm.2.trans (by norm_num)⟩

private lemma paretoMixLaw_not_integrable_pow {p : ℕ} (hp : 3 ≤ p) :
    ¬ Integrable (fun y : ℝ ↦ y ^ (2 * p)) paretoMixLaw := by
  intro hint
  have hmem : Integrable (fun y : ℝ ↦ y ^ (2 * p)) (paretoMeasure 1 5) :=
    (integrable_paretoMixLaw_iff.mp hint).1
  have hrpow : Integrable (fun y : ℝ ↦ y ^ ((2 * p : ℕ) : ℝ)) (paretoMeasure 1 5) := by
    simpa only [Real.rpow_natCast] using hmem
  have hlt : ((2 * p : ℕ) : ℝ) < 5 :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff one_pos (by norm_num)
      ((2 * p : ℕ) : ℝ)).mp hrpow
  have hge : (6 : ℝ) ≤ ((2 * p : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ 2 * p)
  linarith

private lemma wishartTraceStat_single_zero_eq {L p : ℕ} (hL : 1 ≤ L) (hp : 1 ≤ p) (x : ℝ) :
    wishartTraceStat (L : ℝ) (Matrix.single (⟨0, hL⟩ : Fin L) (⟨0, hL⟩ : Fin L) x) p =
      (L : ℝ)⁻¹ ^ p * x ^ (2 * p) := by
  let i0 : Fin L := ⟨0, hL⟩
  have hmul : (Matrix.single i0 i0 x)ᴴ * Matrix.single i0 i0 x = Matrix.single i0 i0 (x ^ 2) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, star_trivial, i0]
    rw [Finset.sum_eq_single ⟨0, hL⟩]
    · by_cases hi : ⟨0, hL⟩ = i <;> by_cases hj : ⟨0, hL⟩ = j <;> simp [hi, hj, sq]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpow : ∀ n : ℕ, 1 ≤ n →
      (Matrix.single i0 i0 (x ^ 2)) ^ n = Matrix.single i0 i0 (x ^ (2 * n)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n _ ih => rw [pow_succ, ih, Matrix.single_mul_single_same]; congr 1; ring
  rw [wishartTraceStat_def, dysonRe_wishartMatrix_pow_trace]
  change (L : ℝ)⁻¹ ^ p * dysonRe (((Matrix.single i0 i0 x)ᴴ * Matrix.single i0 i0 x) ^ p).trace =
    (L : ℝ)⁻¹ ^ p * x ^ (2 * p)
  rw [hmul, hpow p hp, Matrix.trace]
  simp_rw [Matrix.diag_apply]
  have hsum : (∑ i : Fin L, Matrix.single i0 i0 (x ^ (2 * p)) i i) = x ^ (2 * p) := by
    rw [Finset.sum_eq_single i0]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ i0) h
  rw [hsum, dysonRe_real]

/-- **Item 5 compiling counterexample (`README.md#formalization-notes` Item 5, `Wishart.tex` lines
35–36 & 49–60)**:
`paretoMixArray` under `paretoMixMeasure` satisfies ALL standing Section 1.2 hypotheses over `ℝ`
(`IsJointDysonEntryArray`, `HasDysonEntryMoments` with `ε = 1 / 2, M = 6` — mean `0`, variance `1`,
fourth moment `3` — `HasDysonFourthMoments`, and `HasDysonCrossCovariances`), yet for EVERY
`L ≥ 1`, `i : Fin 2`, and `p ≥ 3`, the untruncated Wishart trace `Tr(W_i(L)^p)` is NOT integrable:
`¬ Integrable (fun ω ↦ wishartTraceStat L (submatrixArray (paretoMixArray i) (topLeftEmb L) ...))`,
so centering by untruncated `𝔼 Tr(W_i^p)` requires `h2p` when `p ≥ 3` (whereas `p ≤ 2` and
truncated-mean centering `recenteredWishartTraceVector` require only `4 + ε` moments). -/
theorem paretoMixArray_satisfies_moments_but_not_integrable_wishartTraceStat :
    IsJointDysonEntryArray paretoMixArray paretoMixMeasure ∧
    (∀ i, HasDysonEntryMoments (paretoMixArray i) paretoMixMeasure (1 / 2) 6) ∧
    (∀ i, HasDysonFourthMoments (paretoMixArray i) paretoMixMeasure) ∧
    HasDysonCrossCovariances paretoMixArray paretoMixMeasure
      (fun i j ↦ if i = j then 3 else 1) (fun i j _ ↦ if i = j then 1 else 0) ∧
    (∀ (i : Fin 2) {L p : ℕ}, 1 ≤ L → 3 ≤ p →
      ¬ Integrable (fun ω ↦ wishartTraceStat (L : ℝ)
        (submatrixArray (paretoMixArray i) (topLeftEmb L) (topLeftEmb L) ω) p)
        paretoMixMeasure) := by
  let _ : IsProbabilityMeasure paretoMixLaw := paretoMixLaw_isProbabilityMeasure
  have hPprob : IsProbabilityMeasure paretoMixMeasure := by
    rw [paretoMixMeasure]; infer_instance
  have hindAll : iIndepFun (fun idx (ω : ParetoMixSpace) ↦ ω idx) paretoMixMeasure := by
    rw [paretoMixMeasure]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hlaw (i : Fin 2) (a b : ℕ) :
      HasLaw (fun ω : ParetoMixSpace ↦ paretoMixArray i a b ω) paretoMixLaw paretoMixMeasure :=
    ⟨(measurable_pi_apply _).aemeasurable, by
      rw [paretoMixMeasure]; exact Measure.infinitePi_map_eval _ (i, a, b)⟩
  have hmeas : ∀ i a b, Measurable (paretoMixArray i a b) :=
    fun i a b ↦ measurable_pi_apply (i, a, b)
  have hjoint : IsJointDysonEntryArray paretoMixArray paretoMixMeasure := by
    refine ⟨hPprob, hmeas, ?_⟩
    let g : (ℕ × ℕ) × Fin 2 → ParetoMixSpace → ℝ := fun p ω ↦ ω (p.2, p.1.1, p.1.2)
    have hg_ind : iIndepFun g paretoMixMeasure := by
      refine hindAll.precomp fun p q h ↦ ?_
      simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.2.1 h.2.2) h.1
    refine iIndepFun_block_of_iIndepFun_prod hg_ind (fun _ ↦ measurable_pi_apply _) fun e ↦ ?_
    refine measurable_pi_dyson fun i ↦ ?_
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := g) (i := (e, i))
      (S := {e} ×ˢ Set.univ) (by simp)
  have h1 (i : Fin 2) (a b : ℕ) :
      Integrable (fun ω ↦ paretoMixArray i a b ω) paretoMixMeasure ∧
      ∫ ω, paretoMixArray i a b ω ∂paretoMixMeasure = 0 := by
    have hm := paretoMixLaw_mean_zero
    have hm' : Integrable (fun y : ℝ ↦ y)
        (paretoMixMeasure.map (fun ω ↦ paretoMixArray i a b ω)) := by
      rw [(hlaw i a b).map_eq]; exact hm.1
    have hint := (integrable_map_measure (f := fun ω ↦ paretoMixArray i a b ω)
      (g := fun y : ℝ ↦ y) measurable_id.aestronglyMeasurable (hlaw i a b).aemeasurable).mp hm'
    have hval := integral_map (f := fun y : ℝ ↦ y) (hlaw i a b).aemeasurable
      measurable_id.aestronglyMeasurable
    rw [(hlaw i a b).map_eq] at hval
    exact ⟨hint, hval.symm.trans hm.2⟩
  have h2 (i : Fin 2) (a b : ℕ) :
      Integrable (fun ω ↦ (paretoMixArray i a b ω) ^ 2) paretoMixMeasure ∧
      ∫ ω, (paretoMixArray i a b ω) ^ 2 ∂paretoMixMeasure = 1 := by
    have hm := paretoMixLaw_sq_one
    have hint := (integrable_map_measure (f := fun ω ↦ paretoMixArray i a b ω)
      (g := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
      (hlaw i a b).aemeasurable).mp ((hlaw i a b).map_eq.symm ▸ hm.1)
    have hval := integral_map (hlaw i a b).aemeasurable (continuous_pow 2).aestronglyMeasurable
    rw [(hlaw i a b).map_eq, hm.2] at hval; exact ⟨hint, hval.symm⟩
  have h4 (i : Fin 2) (a b : ℕ) :
      Integrable (fun ω ↦ (paretoMixArray i a b ω) ^ 4) paretoMixMeasure ∧
      ∫ ω, (paretoMixArray i a b ω) ^ 4 ∂paretoMixMeasure = 3 := by
    have hm := paretoMixLaw_pow_four_three
    have hint := (integrable_map_measure (f := fun ω ↦ paretoMixArray i a b ω)
      (g := fun x : ℝ ↦ x ^ 4) (continuous_pow 4).aestronglyMeasurable
      (hlaw i a b).aemeasurable).mp ((hlaw i a b).map_eq.symm ▸ hm.1)
    have hval := integral_map (hlaw i a b).aemeasurable (continuous_pow 4).aestronglyMeasurable
    rw [(hlaw i a b).map_eq, hm.2] at hval; exact ⟨hint, hval.symm⟩
  have h4eps (i : Fin 2) (a b : ℕ) :
      Integrable (fun ω ↦ ‖paretoMixArray i a b ω‖ ^ (4 + (1 / 2 : ℝ))) paretoMixMeasure ∧
      ∫ ω, ‖paretoMixArray i a b ω‖ ^ (4 + (1 / 2 : ℝ)) ∂paretoMixMeasure ≤ 6 := by
    have hm := paretoMixLaw_rpow_moment (q := 4 + 1 / 2) (by norm_num) (by norm_num)
    have heq : (fun y : ℝ ↦ ‖y‖ ^ (4 + (1 / 2 : ℝ))) = fun y : ℝ ↦ |y| ^ (4 + (1 / 2 : ℝ)) :=
      funext fun y ↦ by rw [Real.norm_eq_abs]
    rw [← heq] at hm
    have hmeas_norm_rpow : Measurable fun y : ℝ ↦ ‖y‖ ^ (4 + (1 / 2 : ℝ)) :=
      continuous_norm.measurable.pow_const (4 + (1 / 2 : ℝ))
    have hint := (integrable_map_measure (f := fun ω ↦ paretoMixArray i a b ω)
      (g := fun y : ℝ ↦ ‖y‖ ^ (4 + (1 / 2 : ℝ))) hmeas_norm_rpow.aestronglyMeasurable
      (hlaw i a b).aemeasurable).mp ((hlaw i a b).map_eq.symm ▸ hm.1)
    have hval := integral_map (hlaw i a b).aemeasurable hmeas_norm_rpow.aestronglyMeasurable
    rw [(hlaw i a b).map_eq] at hval
    have hle : ∫ y : ℝ, ‖y‖ ^ (4 + (1 / 2 : ℝ)) ∂paretoMixLaw ≤ 6 := by rw [hm.2]; norm_num
    exact ⟨hint, hval.symm ▸ hle⟩
  have hmom : ∀ i, HasDysonEntryMoments (paretoMixArray i) paretoMixMeasure (1 / 2) 6 :=
    fun i ↦ ⟨by norm_num, by norm_num, hmeas i,
      fun a b u ↦ by
        fin_cases u
        change Integrable (fun ω ↦ dysonBasis.repr (paretoMixArray i a b ω) 0) paretoMixMeasure ∧
          ∫ ω, dysonBasis.repr (paretoMixArray i a b ω) 0 ∂paretoMixMeasure = 0
        simpa only [dysonBasis_repr_real_zero] using h1 i a b,
      fun a b u ↦ by
        fin_cases u
        change Integrable (fun ω ↦ dysonBasis.repr (paretoMixArray i a b ω) 0 ^ 2)
            paretoMixMeasure ∧
          ∫ ω, dysonBasis.repr (paretoMixArray i a b ω) 0 ^ 2 ∂paretoMixMeasure =
            1 / (dysonDim ℝ : ℝ)
        have hrepr : (fun ω ↦ dysonBasis.repr (paretoMixArray i a b ω) 0 ^ 2) =
            fun ω ↦ (paretoMixArray i a b ω) ^ 2 := by
          ext ω; rw [dysonBasis_repr_real_zero]
        rw [hrepr]
        simpa only [dysonBasis_repr_real_zero, dysonDim_real, Nat.cast_one, div_one] using
          h2 i a b,
      h4eps i⟩
  have hfourth : ∀ i, HasDysonFourthMoments (paretoMixArray i) paretoMixMeasure :=
    fun i ↦ ⟨fun a b u ↦ by
      fin_cases u
      change Integrable (fun ω ↦ dysonBasis.repr (paretoMixArray i a b ω) 0 ^ 4)
          paretoMixMeasure ∧
        ∫ ω, dysonBasis.repr (paretoMixArray i a b ω) 0 ^ 4 ∂paretoMixMeasure =
          3 / (dysonDim ℝ : ℝ) ^ 2
      have hrepr : (fun ω ↦ dysonBasis.repr (paretoMixArray i a b ω) 0 ^ 4) =
          fun ω ↦ (paretoMixArray i a b ω) ^ 4 := by
        ext ω; rw [dysonBasis_repr_real_zero]
      rw [hrepr]
      simpa only [dysonBasis_repr_real_zero, dysonDim_real, Nat.cast_one, one_pow, div_one] using
        h4 i a b,
      fun a b ↦ by
        have heq4 : (fun ω ↦ ‖paretoMixArray i a b ω‖ ^ 4) =
            fun ω ↦ (paretoMixArray i a b ω) ^ 4 := by
          ext ω; rw [Real.norm_eq_abs, (show Even 4 by decide).pow_abs]
        simp only [heq4, dysonDim_real, Nat.cast_one, show (1 : ℝ) + 2 / 1 = 3 by norm_num]
        exact h4 i a b⟩
  have hcov : HasDysonCrossCovariances paretoMixArray paretoMixMeasure
      (fun i j ↦ if i = j then 3 else 1) (fun i j _ ↦ if i = j then 1 else 0) := by
    refine ⟨fun i j a b ↦ ?_, fun i j a b u v ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        have heq4 :
            (fun ω ↦ ‖paretoMixArray i a b ω‖ ^ 2 * ‖paretoMixArray i a b ω‖ ^ 2) =
            fun ω ↦ (paretoMixArray i a b ω) ^ 4 := by
          ext ω; rw [Real.norm_eq_abs, sq_abs]; ring
        simp only [↓reduceIte, heq4]; exact h4 i a b
      · simp only [hij, ↓reduceIte]
        have hind : IndepFun
            (fun ω ↦ ‖paretoMixArray i a b ω‖ ^ 2)
            (fun ω ↦ ‖paretoMixArray j a b ω‖ ^ 2) paretoMixMeasure :=
          (hindAll.indepFun (i := (i, a, b)) (j := (j, a, b)) (by simp [hij])).comp
            (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
        have hi2 : Integrable (fun ω ↦ ‖paretoMixArray i a b ω‖ ^ 2) paretoMixMeasure := by
          simpa [Real.norm_eq_abs, sq_abs] using (h2 i a b).1
        have hj2 : Integrable (fun ω ↦ ‖paretoMixArray j a b ω‖ ^ 2) paretoMixMeasure := by
          simpa [Real.norm_eq_abs, sq_abs] using (h2 j a b).1
        refine ⟨hind.integrable_mul hi2 hj2, ?_⟩
        rw [hind.integral_fun_mul_eq_mul_integral hi2.aestronglyMeasurable
          hj2.aestronglyMeasurable]
        simp [Real.norm_eq_abs, sq_abs, (h2 i a b).2, (h2 j a b).2]
    · fin_cases u; fin_cases v
      change Integrable (fun ω ↦ dysonBasis.repr (paretoMixArray i a b ω) 0 *
          dysonBasis.repr (paretoMixArray j a b ω) 0) paretoMixMeasure ∧
        ∫ ω, dysonBasis.repr (paretoMixArray i a b ω) 0 *
          dysonBasis.repr (paretoMixArray j a b ω) 0 ∂paretoMixMeasure =
          (if (0 : Fin (dysonDim ℝ)) = 0 then
            (if i = j then (1 : ℝ) else 0) / (dysonDim ℝ : ℝ) else 0)
      have hrepr : (fun ω ↦ dysonBasis.repr (paretoMixArray i a b ω) 0 *
          dysonBasis.repr (paretoMixArray j a b ω) 0) =
          fun ω ↦ paretoMixArray i a b ω * paretoMixArray j a b ω := by
        ext ω; simp only [dysonBasis_repr_real_zero]
      rw [hrepr]
      by_cases hij : i = j
      · subst hij
        have hsq : (fun ω ↦ paretoMixArray i a b ω * paretoMixArray i a b ω) =
            fun ω ↦ (paretoMixArray i a b ω) ^ 2 := by
          ext ω; ring
        rw [hsq]
        refine ⟨(h2 i a b).1, ?_⟩
        rw [(h2 i a b).2]
        split_ifs with h00 h11
        · simp [dysonDim_real]
        · exact False.elim (h11 rfl)
        · exact False.elim (h00 rfl)
      · have hind : IndepFun (fun ω ↦ paretoMixArray i a b ω)
            (fun ω ↦ paretoMixArray j a b ω) paretoMixMeasure :=
          hindAll.indepFun (i := (i, a, b)) (j := (j, a, b)) (by simp [hij])
        refine ⟨hind.integrable_mul (h1 i a b).1 (h1 j a b).1, ?_⟩
        rw [hind.integral_fun_mul_eq_mul_integral (hmeas i a b).aestronglyMeasurable
          (hmeas j a b).aestronglyMeasurable, (h1 i a b).2, (h1 j a b).2, zero_mul]
        split_ifs with h00
        · simp
        · rfl
  refine ⟨hjoint, hmom, hfourth, hcov, fun i {L p} hL hp hintW ↦ ?_⟩
  let S_off : Finset (Fin 2 × ℕ × ℕ) :=
    ((Finset.range L ×ˢ Finset.range L).image fun ab ↦ (i, ab.1, ab.2)).erase (i, 0, 0)
  let E_L : Set ParetoMixSpace := (S_off : Set (Fin 2 × ℕ × ℕ)).pi fun _ ↦ ({0} : Set ℝ)
  have hE_meas : MeasurableSet E_L :=
    MeasurableSet.pi (Finset.countable_toSet S_off) fun _ _ ↦ measurableSet_singleton 0
  have hind_E : IndepFun (fun ω : ParetoMixSpace ↦ (L : ℝ)⁻¹ ^ p * (ω (i, 0, 0)) ^ (2 * p))
      (Set.indicator E_L (fun _ ↦ (1 : ℝ))) paretoMixMeasure := by
    have hX_block :
        Measurable[TauCeti.Probability.blockSigma (fun idx (ω : ParetoMixSpace) ↦ ω idx)
          ({(i, 0, 0)} : Set (Fin 2 × ℕ × ℕ))]
          (fun ω ↦ (L : ℝ)⁻¹ ^ p * (ω (i, 0, 0)) ^ (2 * p)) :=
      ((TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun idx (ω : ParetoMixSpace) ↦ ω idx) (i := (i, 0, 0))
        (S := {(i, 0, 0)}) rfl).pow_const (2 * p)).const_mul _
    have hY_block :
        Measurable[TauCeti.Probability.blockSigma (fun idx (ω : ParetoMixSpace) ↦ ω idx)
          (S_off : Set (Fin 2 × ℕ × ℕ))]
          (Set.indicator E_L (fun _ ↦ (1 : ℝ))) := by
      refine measurable_const.indicator ?_
      rw [show E_L = ⋂ e ∈ S_off, (fun ω : ParetoMixSpace ↦ ω e) ⁻¹' {0} by
        ext ω; simp [E_L, Set.mem_pi]]
      exact MeasurableSet.biInter S_off.countable_toSet fun e he ↦
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun idx (ω : ParetoMixSpace) ↦ ω idx) (i := e) (S := (S_off : Set _)) he)
          (measurableSet_singleton 0)
    exact TauCeti.Probability.indepFun_of_measurable_blockSigma
      (hindAll.precomp Subtype.val_injective) (fun _ _ ↦ measurable_pi_apply _)
      (Set.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)) hX_block hY_block
  have hprob_E : paretoMixMeasure E_L ≠ 0 := by
    dsimp only [E_L]
    rw [paretoMixMeasure, Measure.infinitePi_pi (μ := fun _ ↦ paretoMixLaw)
      (fun _ _ ↦ measurableSet_singleton 0)]
    have hzero : paretoMixLaw {0} ≠ 0 := by
      simp only [paretoMixLaw, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ)), mul_one]
      have hpos : (0 : ENNReal) < (2 / 5 : ENNReal) := by
        exact ENNReal.div_pos (by simp) (by simp)
      exact ne_of_gt (lt_of_lt_of_le hpos le_self_add)
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hzero
  have hY_nae : ¬ Set.indicator E_L (fun _ ↦ (1 : ℝ)) =ᵐ[paretoMixMeasure] 0 := fun h0 ↦
    hprob_E (MeasureTheory.measure_mono_null (fun ω (hω : ω ∈ E_L) ↦ by simp [hω]) h0)
  have hprod_int : Integrable (fun ω : ParetoMixSpace ↦
      ((L : ℝ)⁻¹ ^ p * (ω (i, 0, 0)) ^ (2 * p)) * Set.indicator E_L (fun _ ↦ (1 : ℝ)) ω)
      paretoMixMeasure := by
    have heq_on : ∀ ω, ω ∈ E_L →
        wishartTraceStat (L : ℝ)
          (submatrixArray (paretoMixArray i) (topLeftEmb L) (topLeftEmb L) ω) p =
        (L : ℝ)⁻¹ ^ p * (ω (i, 0, 0)) ^ (2 * p) := by
      intro ω hω
      have hmat : submatrixArray (paretoMixArray i) (topLeftEmb L) (topLeftEmb L) ω =
          Matrix.single ⟨0, hL⟩ ⟨0, hL⟩ (ω (i, 0, 0)) := by
        ext a b
        rw [submatrixArray_apply, topLeftEmb_apply, topLeftEmb_apply, paretoMixArray]
        by_cases hab : a = ⟨0, hL⟩ ∧ b = ⟨0, hL⟩
        · rcases hab with ⟨rfl, rfl⟩
          simp
        · have hne : (i, a.1, b.1) ≠ (i, 0, 0) := fun heq ↦ by
            simp only [Prod.mk.injEq] at heq; exact hab ⟨Fin.ext heq.2.1, Fin.ext heq.2.2⟩
          have hmem : (i, a.1, b.1) ∈ S_off := Finset.mem_erase.mpr ⟨hne,
            Finset.mem_image.mpr ⟨(a.1, b.1),
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr a.isLt, Finset.mem_range.mpr b.isLt⟩,
              rfl⟩⟩
          have hw0 : ω (i, a.1, b.1) = 0 := Set.mem_singleton_iff.mp (hω _ hmem)
          have hsingle : Matrix.single (⟨0, hL⟩ : Fin L) ⟨0, hL⟩ (ω (i, 0, 0)) a b = 0 := by
            rw [Matrix.single_apply]; split_ifs with h
            · exact False.elim (hab ⟨h.1.symm, h.2.symm⟩)
            · rfl
          rw [hw0, hsingle]
      rw [hmat]
      exact wishartTraceStat_single_zero_eq hL (by omega) (ω (i, 0, 0))
    have hX_m : Measurable (fun ω : ParetoMixSpace ↦
        ((L : ℝ)⁻¹ ^ p * (ω (i, 0, 0)) ^ (2 * p)) * Set.indicator E_L (fun _ ↦ (1 : ℝ)) ω) :=
      (((measurable_pi_apply (i, 0, 0)).pow_const (2 * p)).const_mul _).mul
        (measurable_const.indicator hE_meas)
    refine hintW.mono hX_m.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ E_L
    · rw [Set.indicator_of_mem hω, mul_one, heq_on ω hω]
    · rw [Set.indicator_of_notMem hω, mul_zero, norm_zero]; exact norm_nonneg _
  have hX_int : Integrable (fun ω : ParetoMixSpace ↦ (L : ℝ)⁻¹ ^ p * (ω (i, 0, 0)) ^ (2 * p))
      paretoMixMeasure :=
    hind_E.integrable_left_of_integrable_op (· * ·) 1 one_ne_zero
      (fun x y ↦ by simp [eNorm_mul]) hprod_int
      (((measurable_pi_apply (i, 0, 0)).pow_const (2 * p)).const_mul _).aestronglyMeasurable
      (measurable_const.indicator hE_meas).aestronglyMeasurable hY_nae
  have hpow_int :
      Integrable (fun ω : ParetoMixSpace ↦ (ω (i, 0, 0)) ^ (2 * p)) paretoMixMeasure := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have heq : (fun ω : ParetoMixSpace ↦ (L : ℝ) ^ p * ((L : ℝ)⁻¹ ^ p * (ω (i, 0, 0)) ^ (2 * p))) =
        fun ω ↦ (ω (i, 0, 0)) ^ (2 * p) := funext fun ω ↦ by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hLpos.ne', one_pow, one_mul]
    exact heq ▸ hX_int.const_mul ((L : ℝ) ^ p)
  have hlaw_int : Integrable (fun y : ℝ ↦ y ^ (2 * p)) paretoMixLaw := by
    rw [← (hlaw i 0 0).map_eq]
    exact (integrable_map_measure (continuous_pow (2 * p)).aestronglyMeasurable
      (hlaw i 0 0).aemeasurable).mpr hpow_int
  exact paretoMixLaw_not_integrable_pow hp hlaw_int

end Papers.arxiv_2112_13728
