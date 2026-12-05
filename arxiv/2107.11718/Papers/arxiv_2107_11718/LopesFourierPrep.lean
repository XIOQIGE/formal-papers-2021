module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2107_11718.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Measure Fourier Transforms, Lopes Constants, and Heat-Kernel Laplace Preparation

Defines `measureFourierTransform`, `signedFourierDiff`, `lopesConstant`, `paperLopesConstant`,
establishes product integrability and centered second-moment product identities, and proves the
Gamma/Laplace and Gaussian Fourier identities preparing `lopes_formula`.

## Main declarations

* `Papers.«arxiv-2107.11718».measureFourierTransform`,
  `Papers.«arxiv-2107.11718».signedFourierDiff`,
  `Papers.«arxiv-2107.11718».lopesConstant`,
  `Papers.«arxiv-2107.11718».paperLopesConstant`,
  `Papers.«arxiv-2107.11718».integrable_continuous_prod`,
  `Papers.«arxiv-2107.11718».integral_norm_sub_sq_prod_centered`,
  `Papers.«arxiv-2107.11718».lopes_hkern_swap`,
  `Papers.«arxiv-2107.11718».real_exp_neg_pi_norm_sq_div_eq`.

## Source correspondence

* `main.tex`: Appendix A (`\eqref{Fourier}`, Proposition A.1).

## Formalization notes

* Documents `paperLopesConstant` vs `lopesConstant` (see `LopesFourier`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Topology ComplexConjugate

namespace Papers.arxiv_2107_11718


private lemma nontrivial_euclideanSpace {n : ℕ} [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨⟨0, EuclideanSpace.single i0 (1 : ℝ), fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i0) h
  simp at h0

/-! ### Section 1: Measure Fourier transforms, signed differences, and Lopes constants -/

section FourierAndConstants

/-- Fourier transform of a measure on $\mathbb{R}^n$ with the $2\pi$ convention
$\hat{\mu}(\xi) = \int_{\mathbb{R}^n} e^{-2\pi i \langle \xi, x \rangle}\,d\mu(x)$. -/
def measureFourierTransform {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x, Complex.exp ((-(2 * Real.pi * ⟪ξ, x⟫) : ℝ) * Complex.I) ∂μ

/-- Definitional unfolding of `measureFourierTransform`. -/
theorem measureFourierTransform_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    measureFourierTransform μ =
      fun ξ ↦ ∫ x, Complex.exp ((-(2 * Real.pi * ⟪ξ, x⟫) : ℝ) * Complex.I) ∂μ := by
  ext ξ; rw [measureFourierTransform]

/-- Evaluation of `measureFourierTransform`. -/
theorem measureFourierTransform_apply {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    measureFourierTransform μ ξ =
      ∫ x, Complex.exp ((-(2 * Real.pi * ⟪ξ, x⟫) : ℝ) * Complex.I) ∂μ := by
  rw [measureFourierTransform]

/-- Relation between `measureFourierTransform` and Mathlib's `charFun`. -/
theorem measureFourierTransform_eq_charFun {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    measureFourierTransform μ ξ = charFun μ (-(2 * Real.pi) • ξ) := by
  rw [measureFourierTransform_apply, charFun_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  rw [inner_smul_right, real_inner_comm]
  push_cast
  ring

/-- The Fourier transform at frequency zero equals the real total mass of the measure. -/
@[simp]
theorem measureFourierTransform_zero_arg {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    measureFourierTransform μ 0 = (μ.real Set.univ : ℂ) := by
  rw [measureFourierTransform_eq_charFun, smul_zero, charFun_zero]

/-- The Fourier transform of the zero measure vanishes identically. -/
@[simp]
theorem measureFourierTransform_zero_measure {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    measureFourierTransform (0 : Measure (EuclideanSpace ℝ (Fin n))) ξ = 0 := by
  rw [measureFourierTransform_eq_charFun, charFun_zero_measure]

/-- Negating the frequency conjugates the Fourier transform of a real measure. -/
@[simp]
theorem measureFourierTransform_neg {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    measureFourierTransform μ (-ξ) = starRingEnd ℂ (measureFourierTransform μ ξ) := by
  rw [measureFourierTransform_eq_charFun, smul_neg, charFun_neg,
    ← measureFourierTransform_eq_charFun]

/-- Fourier transform of a Dirac point mass. -/
@[simp]
theorem measureFourierTransform_dirac {n : ℕ} (x ξ : EuclideanSpace ℝ (Fin n)) :
    measureFourierTransform (Measure.dirac x) ξ =
      Complex.exp ((-(2 * Real.pi * ⟪ξ, x⟫) : ℝ) * Complex.I) := by
  rw [measureFourierTransform_apply, integral_dirac]

/-- Translation shifts `measureFourierTransform` by a phase factor. -/
theorem measureFourierTransform_map_add_const {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a ξ : EuclideanSpace ℝ (Fin n)) :
    measureFourierTransform (μ.map (· + a)) ξ =
      measureFourierTransform μ ξ *
        Complex.exp ((-(2 * Real.pi * ⟪ξ, a⟫) : ℝ) * Complex.I) := by
  rw [measureFourierTransform_eq_charFun, charFun_map_add_const,
    ← measureFourierTransform_eq_charFun]
  congr 2
  rw [inner_smul_right, real_inner_comm]
  push_cast
  ring

/-- Orthogonal equivariance of `measureFourierTransform` under linear isometries. -/
theorem measureFourierTransform_map_linearIsometryEquiv {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    measureFourierTransform (μ.map U) ξ = measureFourierTransform μ (U.symm ξ) := by
  rw [measureFourierTransform_apply, measureFourierTransform_apply,
    integral_map U.continuous.measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  nth_rewrite 1 [← U.apply_symm_apply ξ]
  rw [U.inner_map_map]

/-- Pointwise norm bound on `measureFourierTransform` by total mass. -/
theorem norm_measureFourierTransform_le {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖measureFourierTransform μ ξ‖ ≤ μ.real Set.univ := by
  rw [measureFourierTransform_eq_charFun]
  exact norm_charFun_le _

/-- Pointwise norm bound `‖measureFourierTransform μ ξ‖ ≤ 1` for probability measures. -/
theorem norm_measureFourierTransform_le_one {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖measureFourierTransform μ ξ‖ ≤ 1 := by
  rw [measureFourierTransform_eq_charFun]
  exact norm_charFun_le_one _

/-- Strong measurability of `measureFourierTransform` for an `SFinite` measure. -/
@[fun_prop]
theorem stronglyMeasurable_measureFourierTransform {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] :
    StronglyMeasurable (measureFourierTransform μ) := by
  rw [show measureFourierTransform μ = fun ξ ↦ charFun μ (-(2 * Real.pi) • ξ) from
    funext (measureFourierTransform_eq_charFun μ)]
  exact stronglyMeasurable_charFun.comp_measurable (continuous_const_smul _).measurable

/-- Measurability of `measureFourierTransform` for an `SFinite` measure. -/
@[fun_prop]
theorem measurable_measureFourierTransform {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] :
    Measurable (measureFourierTransform μ) :=
  (stronglyMeasurable_measureFourierTransform μ).measurable

/-- Continuity of `measureFourierTransform` for a finite measure. -/
theorem continuous_measureFourierTransform {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] :
    Continuous (measureFourierTransform μ) := by
  rw [measureFourierTransform_def]
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · exact fun ξ ↦ (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp ((-(2 * Real.pi * ⟪ξ, x⟫) : ℝ) * Complex.I)).aestronglyMeasurable
  · refine fun ξ ↦ ae_of_all _ fun x ↦ ?_
    rw [Complex.norm_exp_ofReal_mul_I]
  · refine ae_of_all _ fun x ↦ ?_
    fun_prop

/-- Uniqueness of finite measures from `measureFourierTransform`. -/
theorem eq_of_measureFourierTransform_eq {n : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : measureFourierTransform μ = measureFourierTransform ν) :
    μ = ν := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hpi : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have ht : t = -(2 * Real.pi) • ((-(2 * Real.pi))⁻¹ • t) := by
    rw [smul_smul, mul_inv_cancel₀ hpi, one_smul]
  rw [ht, ← measureFourierTransform_eq_charFun, ← measureFourierTransform_eq_charFun, h]

/-- Signed Fourier transform difference $\hat{\mu}(\xi) - \hat{\nu}(\xi)$ for $\rho = \mu - \nu$. -/
def signedFourierDiff {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  measureFourierTransform μ ξ - measureFourierTransform ν ξ

/-- Definitional unfolding of `signedFourierDiff`. -/
theorem signedFourierDiff_def {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    signedFourierDiff μ ν = fun ξ ↦ measureFourierTransform μ ξ - measureFourierTransform ν ξ := by
  ext ξ; rw [signedFourierDiff]

/-- Evaluation of `signedFourierDiff`. -/
theorem signedFourierDiff_apply {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    signedFourierDiff μ ν ξ = measureFourierTransform μ ξ - measureFourierTransform ν ξ := by
  rw [signedFourierDiff]

/-- The signed Fourier difference with the same measure vanishes. -/
@[simp]
theorem signedFourierDiff_self {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    signedFourierDiff μ μ ξ = 0 := by
  simp [signedFourierDiff_apply]

/-- For two probability measures, `signedFourierDiff` vanishes at frequency zero. -/
@[simp]
theorem signedFourierDiff_zero_arg {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    signedFourierDiff μ ν 0 = 0 := by
  simp [signedFourierDiff_apply]

/-- Negating the frequency conjugates `signedFourierDiff`. -/
@[simp]
theorem signedFourierDiff_neg {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    signedFourierDiff μ ν (-ξ) = starRingEnd ℂ (signedFourierDiff μ ν ξ) := by
  rw [signedFourierDiff_apply, measureFourierTransform_neg, measureFourierTransform_neg,
    ← map_sub, signedFourierDiff_apply]

/-- Uniform bound `‖signedFourierDiff μ ν ξ‖ ≤ 2` for probability measures. -/
theorem norm_signedFourierDiff_le_two {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖signedFourierDiff μ ν ξ‖ ≤ 2 := by
  rw [signedFourierDiff_apply]
  calc ‖measureFourierTransform μ ξ - measureFourierTransform ν ξ‖
      ≤ ‖measureFourierTransform μ ξ‖ + ‖measureFourierTransform ν ξ‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_measureFourierTransform_le_one μ ξ)
        (norm_measureFourierTransform_le_one ν ξ)
    _ = 2 := by norm_num

/-- Strong measurability of `signedFourierDiff` for `SFinite` measures. -/
@[fun_prop]
theorem stronglyMeasurable_signedFourierDiff {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    [SFinite μ] [SFinite ν] :
    StronglyMeasurable (signedFourierDiff μ ν) := by
  rw [signedFourierDiff_def]
  exact (stronglyMeasurable_measureFourierTransform μ).sub
    (stronglyMeasurable_measureFourierTransform ν)

/-- Measurability of `signedFourierDiff` for `SFinite` measures. -/
@[fun_prop]
theorem measurable_signedFourierDiff {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    [SFinite μ] [SFinite ν] :
    Measurable (signedFourierDiff μ ν) :=
  (stronglyMeasurable_signedFourierDiff μ ν).measurable

/-- Continuity of `signedFourierDiff` for finite measures. -/
theorem continuous_signedFourierDiff {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Continuous (signedFourierDiff μ ν) := by
  rw [signedFourierDiff_def]
  exact (continuous_measureFourierTransform μ).sub (continuous_measureFourierTransform ν)

/-- Vanishing of `signedFourierDiff` implies equality of finite measures. -/
theorem eq_of_signedFourierDiff_eq_zero {n : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ ξ, signedFourierDiff μ ν ξ = 0) :
    μ = ν := by
  refine eq_of_measureFourierTransform_eq (funext fun ξ ↦ sub_eq_zero.mp ?_)
  rw [← signedFourierDiff_apply]
  exact h ξ

/-- Exact constant in the Lopes Fourier energy identity under the $2\pi$ Fourier
convention: $C(n, \alpha) = \pi^{-\alpha - n/2} \Gamma((\alpha + n)/2) / \Gamma(-\alpha/2)$. -/
def lopesConstant (n : ℕ) (α : ℝ) : ℝ :=
  Real.pi ^ (-α - (n : ℝ) / 2) * (Real.Gamma ((α + (n : ℝ)) / 2) / Real.Gamma (-α / 2))

/-- Definitional unfolding of `lopesConstant`. -/
theorem lopesConstant_def (n : ℕ) (α : ℝ) :
    lopesConstant n α =
      Real.pi ^ (-α - (n : ℝ) / 2) * (Real.Gamma ((α + (n : ℝ)) / 2) / Real.Gamma (-α / 2)) := by
  rw [lopesConstant]

/-- Alternative constant with prefactor $2^{\alpha + n/2}$:
$C_{\mathrm{paper}}(n, \alpha) = 2^{\alpha + n/2} \Gamma((\alpha + n)/2) / \Gamma(-\alpha/2)$. -/
def paperLopesConstant (n : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (α + (n : ℝ) / 2) * (Real.Gamma ((α + (n : ℝ)) / 2) / Real.Gamma (-α / 2))

/-- Definitional unfolding of `paperLopesConstant`. -/
theorem paperLopesConstant_def (n : ℕ) (α : ℝ) :
    paperLopesConstant n α =
      (2 : ℝ) ^ (α + (n : ℝ) / 2) * (Real.Gamma ((α + (n : ℝ)) / 2) / Real.Gamma (-α / 2)) := by
  rw [paperLopesConstant]

private lemma gamma_neg_half_neg_of_Ioo {α : ℝ} (hα : α ∈ Ioo 0 2) :
    Real.Gamma (-α / 2) < 0 := by
  have hrec := Real.Gamma_add_one (s := -α / 2) (by linarith [hα.1])
  have hpos : 0 < Real.Gamma (-α / 2 + 1) := Real.Gamma_pos_of_pos (by linarith [hα.2])
  rw [hrec] at hpos
  nlinarith [hα.1]

private lemma gamma_neg_half_pos_of_Ioo {α : ℝ} (hα : α ∈ Ioo 2 4) :
    0 < Real.Gamma (-α / 2) := by
  have h1 := Real.Gamma_add_one (s := -α / 2) (by linarith [hα.1])
  have h2 := Real.Gamma_add_one (s := -α / 2 + 1) (by linarith [hα.1])
  have hpos : 0 < Real.Gamma (-α / 2 + 1 + 1) := Real.Gamma_pos_of_pos (by linarith [hα.2])
  rw [h2, h1] at hpos
  have hcoef : 0 < (-α / 2 + 1) * (-α / 2) :=
    mul_pos_of_neg_of_neg (by linarith [hα.1]) (by linarith [hα.1])
  nlinarith

/-- For `0 < α < 2`, the Lopes constant `lopesConstant n α` is strictly negative. -/
theorem lopesConstant_neg_of_Ioo {n : ℕ} {α : ℝ} (hα : α ∈ Ioo 0 2) :
    lopesConstant n α < 0 := by
  rw [lopesConstant_def]
  have hpi : 0 < Real.pi ^ (-α - (n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hnum : 0 < Real.Gamma ((α + (n : ℝ)) / 2) :=
    Real.Gamma_pos_of_pos (by linarith [hα.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hden : Real.Gamma (-α / 2) < 0 := gamma_neg_half_neg_of_Ioo hα
  exact mul_neg_of_pos_of_neg hpi (div_neg_of_pos_of_neg hnum hden)

/-- For `2 < α < 4`, the Lopes constant `lopesConstant n α` is strictly positive. -/
theorem lopesConstant_pos_of_Ioo {n : ℕ} {α : ℝ} (hα : α ∈ Ioo 2 4) :
    0 < lopesConstant n α := by
  rw [lopesConstant_def]
  have hpi : 0 < Real.pi ^ (-α - (n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hnum : 0 < Real.Gamma ((α + (n : ℝ)) / 2) :=
    Real.Gamma_pos_of_pos (by linarith [hα.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hden : 0 < Real.Gamma (-α / 2) := gamma_neg_half_pos_of_Ioo hα
  exact mul_pos hpi (div_pos hnum hden)

/-- On `(0, 2) ∪ (2, 4)`, `lopesConstant n α ≠ 0`. -/
theorem lopesConstant_ne_zero {n : ℕ} {α : ℝ} (hα : α ∈ Ioo 0 2 ∪ Ioo 2 4) :
    lopesConstant n α ≠ 0 := by
  rcases hα with h | h
  · exact (lopesConstant_neg_of_Ioo h).ne
  · exact (lopesConstant_pos_of_Ioo h).ne'

end FourierAndConstants

/-! ### Section 2: Product integrability and Proposition A.1 (`lopes_formula`) -/

section LopesFormula

/-- Any continuous function on `ℝ^n × ℝ^n` is integrable against `μ.prod ν` when `μ` and `ν`
have compact support. -/
theorem integrable_continuous_prod {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : HasCompactSupportMeasure μ) (hν : HasCompactSupportMeasure ν)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → F} (hf : Continuous f) :
    Integrable f (μ.prod ν) := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  set K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := μ.support ×ˢ ν.support
  have hK_cpt : IsCompact K := hμ.isCompact_support.prod hν.isCompact_support
  have hK_null : (μ.prod ν) Kᶜ = 0 := by
    have hsub : Kᶜ ⊆ (μ.supportᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ ν.supportᶜ) := by
      rintro ⟨x, y⟩ hxy
      simp only [K, Set.mem_compl_iff, Set.mem_prod, not_and, Set.mem_union, Set.mem_univ,
        and_true, true_and] at hxy ⊢
      by_cases hx : x ∈ μ.support
      · exact Or.inr (hxy hx)
      · exact Or.inl hx
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hμ.measure_compl_support, zero_mul]
    · rw [Measure.prod_prod, hν.measure_compl_support, mul_zero]
  have hint := hf.continuousOn.integrableOn_compact (μ := μ.prod ν) hK_cpt
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hK_null)] at hint

/-- For centered compactly supported probability measures `μ, ν`,
`\iint \|x - y\|^2 dμ(x) dν(y) = \int \|x\|^2 dμ(x) + \int \|y\|^2 dν(y)`. -/
theorem integral_norm_sub_sq_prod_centered {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμc : IsCentered μ) (hμs : HasCompactSupportMeasure μ)
    (hνc : IsCentered ν) (hνs : HasCompactSupportMeasure ν) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(μ.prod ν) =
      (∫ x, ‖x‖ ^ 2 ∂μ) + (∫ y, ‖y‖ ^ 2 ∂ν) := by
  have := hμc.isProbabilityMeasure
  have := hνc.isProbabilityMeasure
  have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (μ.prod ν) :=
    integrable_continuous_prod hμs hνs (by fun_prop)
  have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      2 * ⟪z.1, z.2⟫) (μ.prod ν) :=
    integrable_continuous_prod hμs hνs (by fun_prop)
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1 - z.2‖ ^ 2) =
      fun z ↦ (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) - 2 * ⟪z.1, z.2⟫ := by
    ext z; rw [norm_sub_sq_real]; ring
  have h1 : ∫ z, (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂(μ.prod ν) =
      (∫ x, ‖x‖ ^ 2 ∂μ) + (∫ y, ‖y‖ ^ 2 ∂ν) := by
    have ha : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1‖ ^ 2)
        (μ.prod ν) := integrable_continuous_prod hμs hνs (by fun_prop)
    have hb : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.2‖ ^ 2)
        (μ.prod ν) := integrable_continuous_prod hμs hνs (by fun_prop)
    have ha_eq : ∫ z, ‖z.1‖ ^ 2 ∂(μ.prod ν) = ∫ x, ‖x‖ ^ 2 ∂μ := by
      rw [integral_prod _ ha]; simp
    have hb_eq : ∫ z, ‖z.2‖ ^ 2 ∂(μ.prod ν) = ∫ y, ‖y‖ ^ 2 ∂ν := by
      rw [integral_prod_symm _ hb]; simp
    rw [integral_add ha hb, ha_eq, hb_eq]
  have h2 : ∫ z, 2 * ⟪z.1, z.2⟫ ∂(μ.prod ν) = 0 := by
    rw [integral_const_mul, integral_prod _ (integrable_continuous_prod hμs hνs (by fun_prop))]
    have hinner (x : EuclideanSpace ℝ (Fin n)) : ∫ y, ⟪x, y⟫ ∂ν = 0 := by
      have hcomm : ∫ y, (innerSL ℝ x) y ∂ν = (innerSL ℝ x) (∫ y, y ∂ν) :=
        (innerSL ℝ x).integral_comp_comm hνc.integrable_id
      rw [hνc.integral_eq_zero, map_zero] at hcomm
      exact hcomm
    simp [hinner]
  rw [heq, integral_sub hint1 hint2, h1, h2, sub_zero]

private lemma ofReal_one_sub_exp_eq_setLIntegral {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (1 - Real.exp (-u)) =
      ∫⁻ v in Ioi (0 : ℝ), (Iio u).indicator (fun v ↦ ENNReal.ofReal (Real.exp (-v))) v := by
  have hd : ∀ v ∈ Set.uIcc 0 u, HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-v)) v :=
    fun v _ ↦ by convert (hasDerivAt_neg v).exp.neg using 1; ring
  have hint : IntervalIntegrable (fun v : ℝ ↦ Real.exp (-v)) volume 0 u :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hval : ∫ v in (0 : ℝ)..u, Real.exp (-v) = 1 - Real.exp (-u) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; simp; ring
  rw [intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo] at hval
  have hint_oo : IntegrableOn (fun v : ℝ ↦ Real.exp (-v)) (Ioo 0 u) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_oo (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    show Ioo (0 : ℝ) u = Iio u ∩ Ioi 0 by ext x; simp [and_comm],
    ← Measure.restrict_restrict measurableSet_Iio, lintegral_indicator measurableSet_Iio]

/-- Heat-kernel Laplace identity for `(1 - exp (-u)) * u ^ (-1 - p)` on `(0, ∞)` when
`0 < p < 1`. -/
theorem integrableOn_and_integral_one_sub_exp_mul_rpow {p : ℝ} (hp : p ∈ Ioo 0 1) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) * u ^ (-1 - p)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-1 - p) = -Real.Gamma (-p) := by
  have hp0 : 0 < p := hp.1
  set F : ℝ × ℝ → ℝ≥0∞ := fun z ↦
    if z.2 < z.1 then ENNReal.ofReal (z.1 ^ (-1 - p)) * ENNReal.ofReal (Real.exp (-z.2)) else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    exact (measurable_fst.pow_const _).ennreal_ofReal.mul
      (measurable_snd.neg.exp).ennreal_ofReal
  have hstep1 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-u)) * u ^ (-1 - p)) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), F (u, v) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),
      ofReal_one_sub_exp_eq_setLIntegral hu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v ↦ ?_
    simp only [F, indicator, mem_Iio]
    split_ifs <;> simp
  have hinner (v : ℝ) (hv : 0 < v) :
      ∫⁻ u in Ioi (0 : ℝ), F (u, v) =
        ENNReal.ofReal (p⁻¹ * (Real.exp (-v) * v ^ ((1 - p) - 1))) := by
    have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (-1 - p)) (Ioi v) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hv
    have hval_u : ∫ u in Ioi v, u ^ (-1 - p) = p⁻¹ * v ^ (-p) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hv, show (-1 - p + 1) = -p by ring]; field_simp
    have hlu : ∫⁻ u in Ioi v, ENNReal.ofReal (u ^ (-1 - p)) = ENNReal.ofReal (p⁻¹ * v ^ (-p)) := by
      rw [← hval_u, ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          Real.rpow_nonneg (hv.le.trans hu.le) _)]
    have heq_f : ∀ u, F (u, v) =
        (Ioi v).indicator
          (fun u ↦ ENNReal.ofReal (Real.exp (-v)) * ENNReal.ofReal (u ^ (-1 - p))) u := by
      intro u; simp only [F, indicator, mem_Ioi]; split_ifs <;> simp [mul_comm]
    simp_rw [heq_f]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hv.le),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlu, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; rw [show (1 - p) - 1 = -p by ring]; ring
  have houter : ∫⁻ v in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), F (u, v) =
      ENNReal.ofReal (-Real.Gamma (-p)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hG_int := Real.GammaIntegral_convergent (by linarith [hp.2] : 0 < 1 - p)
    have hG_val := Real.Gamma_eq_integral (by linarith [hp.2] : 0 < 1 - p)
    have hG_rec := Real.Gamma_add_one (s := -p) (by linarith)
    have hG_eq : p⁻¹ * Real.Gamma (1 - p) = -Real.Gamma (-p) := by
      rw [show (1 - p : ℝ) = -p + 1 by ring, hG_rec]; field_simp
    rw [← hG_eq, hG_val, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hG_int.const_mul p⁻¹)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
          mul_nonneg (inv_nonneg.mpr hp0.le)
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _)))]
  have htot : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-u)) * u ^ (-1 - p)) =
      ENNReal.ofReal (-Real.Gamma (-p)) := by
    rw [hstep1, lintegral_lintegral_swap hF_meas.aemeasurable, houter]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun u : ℝ ↦ (1 - Real.exp (-u)) * u ^ (-1 - p) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)))
        (Real.rpow_nonneg hu.le _)
  have hint_fin : IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) * u ^ (-1 - p)) (Ioi 0) := by
    refine ⟨((measurable_const.sub measurable_id.neg.exp).mul
        (measurable_id.pow_const _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, htot]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_fin, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint_fin hnn
  rw [htot] at hof
  have hGneg : Real.Gamma (-p) < 0 := by
    have h := gamma_neg_half_neg_of_Ioo (α := 2 * p) ⟨by linarith [hp.1], by linarith [hp.2]⟩
    simpa [show -(2 * p) / 2 = -p by ring] using h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (neg_nonneg.mpr hGneg.le)).mp hof

private lemma ofReal_exp_sub_one_add_eq_setLIntegral {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (Real.exp (-u) - 1 + u) =
      ∫⁻ v in Ioi (0 : ℝ), (Iio u).indicator (fun v ↦ ENNReal.ofReal (1 - Real.exp (-v))) v := by
  have hd : ∀ v ∈ Set.uIcc 0 u, HasDerivAt (fun t : ℝ ↦ t + Real.exp (-t)) (1 - Real.exp (-v)) v :=
    fun v _ ↦ by
      simpa [sub_eq_add_neg] using (hasDerivAt_id' v).fun_add ((hasDerivAt_neg v).exp)
  have hint : IntervalIntegrable (fun v : ℝ ↦ 1 - Real.exp (-v)) volume 0 u :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hval : ∫ v in (0 : ℝ)..u, (1 - Real.exp (-v)) = Real.exp (-u) - 1 + u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; simp; ring
  rw [intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo] at hval
  have hint_oo : IntegrableOn (fun v : ℝ ↦ 1 - Real.exp (-v)) (Ioo 0 u) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_oo
      (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.1.le))),
    show Ioo (0 : ℝ) u = Iio u ∩ Ioi 0 by ext x; simp [and_comm],
    ← Measure.restrict_restrict measurableSet_Iio, lintegral_indicator measurableSet_Iio]

/-- Heat-kernel Laplace identity for `(exp (-u) - 1 + u) * u ^ (-1 - p)` on `(0, ∞)` when
`1 < p < 2`. -/
theorem integrableOn_and_integral_exp_sub_one_add_mul_rpow {p : ℝ} (hp : p ∈ Ioo 1 2) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) - 1 + u) * u ^ (-1 - p)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - 1 + u) * u ^ (-1 - p) = Real.Gamma (-p) := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hp1 : p - 1 ∈ Ioo 0 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  set F : ℝ × ℝ → ℝ≥0∞ := fun z ↦
    if z.2 < z.1 then ENNReal.ofReal (z.1 ^ (-1 - p)) * ENNReal.ofReal (1 - Real.exp (-z.2)) else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    exact (measurable_fst.pow_const _).ennreal_ofReal.mul
      (measurable_const.sub measurable_snd.neg.exp).ennreal_ofReal
  have hnonneg_exp (u : ℝ) : 0 ≤ Real.exp (-u) - 1 + u := by linarith [Real.add_one_le_exp (-u)]
  have hstep1 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((Real.exp (-u) - 1 + u) * u ^ (-1 - p)) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), F (u, v) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),
      ofReal_exp_sub_one_add_eq_setLIntegral hu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v ↦ ?_
    simp only [F, indicator, mem_Iio]
    split_ifs <;> simp
  have hinner (v : ℝ) (hv : 0 < v) :
      ∫⁻ u in Ioi (0 : ℝ), F (u, v) =
        ENNReal.ofReal (p⁻¹ * ((1 - Real.exp (-v)) * v ^ (-1 - (p - 1)))) := by
    have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (-1 - p)) (Ioi v) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hv
    have hval_u : ∫ u in Ioi v, u ^ (-1 - p) = p⁻¹ * v ^ (-p) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hv, show (-1 - p + 1) = -p by ring]; field_simp
    have hlu : ∫⁻ u in Ioi v, ENNReal.ofReal (u ^ (-1 - p)) = ENNReal.ofReal (p⁻¹ * v ^ (-p)) := by
      rw [← hval_u, ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          Real.rpow_nonneg (hv.le.trans hu.le) _)]
    have heq_f : ∀ u, F (u, v) =
        (Ioi v).indicator
          (fun u ↦ ENNReal.ofReal (1 - Real.exp (-v)) * ENNReal.ofReal (u ^ (-1 - p))) u := by
      intro u; simp only [F, indicator, mem_Ioi]; split_ifs <;> simp [mul_comm]
    simp_rw [heq_f]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hv.le), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlu,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le)))]
    congr 1; rw [show -1 - (p - 1) = -p by ring]; ring
  have houter : ∫⁻ v in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), F (u, v) =
      ENNReal.ofReal (Real.Gamma (-p)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    obtain ⟨hint1, hval1⟩ := integrableOn_and_integral_one_sub_exp_mul_rpow hp1
    have hG_rec := Real.Gamma_add_one (s := -p) (by linarith)
    have hG_eq : p⁻¹ * (-Real.Gamma (-(p - 1))) = Real.Gamma (-p) := by
      rw [show -(p - 1 : ℝ) = -p + 1 by ring, hG_rec]; field_simp
    rw [← hG_eq, ← hval1, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hint1.const_mul p⁻¹)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
          mul_nonneg (inv_nonneg.mpr hp0.le)
            (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le)))
              (Real.rpow_nonneg hv.le _)))]
  have htot : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((Real.exp (-u) - 1 + u) * u ^ (-1 - p)) =
      ENNReal.ofReal (Real.Gamma (-p)) := by
    rw [hstep1, lintegral_lintegral_swap hF_meas.aemeasurable, houter]
  have hnn :
      0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun u : ℝ ↦ (Real.exp (-u) - 1 + u) * u ^ (-1 - p) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg (hnonneg_exp u) (Real.rpow_nonneg hu.le _)
  have hint_fin : IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) - 1 + u) * u ^ (-1 - p)) (Ioi 0) := by
    refine ⟨(((measurable_id.neg.exp.sub measurable_const).add measurable_id).mul
        (measurable_id.pow_const _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, htot]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_fin, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint_fin hnn
  rw [htot] at hof
  have hGpos : 0 < Real.Gamma (-p) := by
    have h := gamma_neg_half_pos_of_Ioo (α := 2 * p) ⟨by linarith [hp.1], by linarith [hp.2]⟩
    simpa [show -(2 * p) / 2 = -p by ring] using h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hGpos.le).mp hof

/-- Scale-inversion transform relating `∫ φ (A / t) * t ^ (p - 1) dt` to `A ^ p`. -/
theorem integrableOn_and_integral_scale_div_mul_rpow {φ : ℝ → ℝ} {p I A : ℝ}
    (hp0 : 0 < p) (hA : 0 ≤ A)
    (hφ0 : φ 0 = 0)
    (hφ_int : IntegrableOn (fun s : ℝ ↦ φ s * s ^ (-1 - p)) (Ioi 0))
    (hφ_val : ∫ s in Ioi (0 : ℝ), φ s * s ^ (-1 - p) = I) :
    IntegrableOn (fun t : ℝ ↦ φ (A / t) * t ^ (p - 1)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), φ (A / t) * t ^ (p - 1) = I * A ^ p := by
  rcases hA.eq_or_lt with rfl | hApos
  · simp [hφ0, Real.zero_rpow hp0.ne']
  set g : ℝ → ℝ := fun s ↦ φ s * s ^ (-1 - p)
  have hint_A : IntegrableOn (fun s ↦ g (A * s)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff g 0 hApos, mul_zero]; exact hφ_int
  have hval_A : ∫ s in Ioi (0 : ℝ), g (A * s) = A⁻¹ * I := by
    rw [integral_comp_mul_left_Ioi g 0 hApos, mul_zero, smul_eq_mul, hφ_val]
  have hint_t : IntegrableOn (fun t : ℝ ↦
      (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • g (A * t ^ (-1 : ℝ))) (Ioi 0) :=
    (integrableOn_Ioi_comp_rpow_iff (fun s : ℝ ↦ g (A * s)) (p := -1) (by norm_num)).mpr hint_A
  have hval_t : ∫ t in Ioi (0 : ℝ), (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • g (A * t ^ (-1 : ℝ)) =
      A⁻¹ * I := by
    rw [integral_comp_rpow_Ioi (fun s : ℝ ↦ g (A * s)) (p := -1) (by norm_num), hval_A]
  have heq : EqOn (fun t ↦ (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • g (A * t ^ (-1 : ℝ)))
      (fun t ↦ A ^ (-1 - p) * (φ (A / t) * t ^ (p - 1))) (Ioi 0) := by
    intro t ht
    have htpos : 0 < t := ht
    simp only [g, smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_neg_one, ← div_eq_mul_inv]
    rw [Real.div_rpow hApos.le htpos.le, div_eq_mul_inv (A ^ (-1 - p)),
      ← Real.rpow_neg htpos.le, show -(-1 - p) = p + 1 by ring, show (-1 - 1 : ℝ) = -2 by ring]
    have hpow : t ^ (-2 : ℝ) * t ^ (p + 1) = t ^ (p - 1) := by
      rw [← Real.rpow_add htpos]; congr 1; ring
    rw [show t ^ (-2 : ℝ) * (φ (A / t) * (A ^ (-1 - p) * t ^ (p + 1))) =
        A ^ (-1 - p) * (φ (A / t) * (t ^ (-2 : ℝ) * t ^ (p + 1))) by ring, hpow]
  have hAp_ne : A ^ (-1 - p) ≠ 0 := (Real.rpow_pos_of_pos hApos _).ne'
  have hint_fin : IntegrableOn (fun t : ℝ ↦ φ (A / t) * t ^ (p - 1)) (Ioi 0) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hAp_ne) _).mp
      (hint_t.congr_fun heq measurableSet_Ioi)
  refine ⟨hint_fin, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul] at hval_t
  have hmul := congrArg (A ^ (1 + p) * ·) hval_t
  rw [← mul_assoc, ← Real.rpow_add hApos, show (1 + p) + (-1 - p) = 0 by ring, Real.rpow_zero,
    one_mul] at hmul
  rw [hmul, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hApos,
    show (1 + p) + (-1 : ℝ) = p by ring, mul_comm]

/-- Tonelli exchange of the scale integral and product measure integral for heat kernels. -/
theorem lopes_hkern_swap {n : ℕ} {α : ℝ} (hα : 0 < α) {φ : ℝ → ℝ} {C : ℝ}
    (hCpos : 0 < C) (hφ_meas : Measurable φ) (hφ_nonneg : ∀ u, 0 ≤ u → 0 ≤ φ u)
    (hφ_t : ∀ A : ℝ, 0 ≤ A →
      IntegrableOn (fun t : ℝ ↦ φ (A / t) * t ^ (α / 2 - 1)) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), φ (A / t) * t ^ (α / 2 - 1) = C * A ^ (α / 2))
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₁ : HasCompactSupportMeasure μ₁) (h₂ : HasCompactSupportMeasure μ₂) :
    IntegrableOn (fun t : ℝ ↦ ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(μ₁.prod μ₂)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          φ (Real.pi * ‖z.1 - z.2‖ ^ 2 / t) * t ^ (α / 2 - 1) ∂(μ₁.prod μ₂) =
        C * Real.pi ^ (α / 2) * ∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₁.prod μ₂) := by
  have := h₁.isProbabilityMeasure
  have := h₂.isProbabilityMeasure
  set g : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ := fun q ↦
    φ (Real.pi * ‖q.2.1 - q.2.2‖ ^ 2 / q.1) * q.1 ^ (α / 2 - 1)
  have hg_meas : Measurable g :=
    (hφ_meas.comp (((measurable_const.mul ((continuous_norm.comp
      (continuous_fst.sub continuous_snd)).measurable.pow_const 2)).comp measurable_snd).div
      measurable_fst)).mul (measurable_fst.pow_const _)
  have hinner_t (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g (t, z)) =
        ENNReal.ofReal ((C * Real.pi ^ (α / 2)) * ‖z.1 - z.2‖ ^ α) := by
    have hA : 0 ≤ Real.pi * ‖z.1 - z.2‖ ^ 2 := by positivity
    obtain ⟨hint_t, hval_t⟩ := hφ_t (Real.pi * ‖z.1 - z.2‖ ^ 2) hA
    have hof := ofReal_integral_eq_lintegral_ofReal hint_t
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (hφ_nonneg _ (div_nonneg hA ht.le)) (Real.rpow_nonneg ht.le _))
    have hpow : (Real.pi * ‖z.1 - z.2‖ ^ 2) ^ (α / 2) =
        Real.pi ^ (α / 2) * ‖z.1 - z.2‖ ^ α := by
      rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 2; ring
    rw [hval_t, hpow, ← mul_assoc] at hof
    exact hof.symm
  have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖z.1 - z.2‖ ^ α) (μ₁.prod μ₂) :=
    integrable_continuous_prod h₁ h₂
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).rpow_const fun _ ↦
        Or.inr hα.le)
  have hCpi_pos : 0 < C * Real.pi ^ (α / 2) :=
    mul_pos hCpos (Real.rpow_pos_of_pos Real.pi_pos _)
  have htot_lt : ∫⁻ q : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      ENNReal.ofReal (g q) ∂((volume.restrict (Ioi (0 : ℝ))).prod (μ₁.prod μ₂)) < ⊤ := by
    rw [lintegral_prod_symm _ hg_meas.ennreal_ofReal.aemeasurable]
    simp_rw [hinner_t, ENNReal.ofReal_mul hCpi_pos.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hof_z := ofReal_integral_eq_lintegral_ofReal hint_z
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
    rw [← hof_z]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hg_nonneg : 0 ≤ᵐ[(volume.restrict (Ioi (0 : ℝ))).prod (μ₁.prod μ₂)] g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with q hq
    have hqt : 0 < q.1 := hq
    exact mul_nonneg (hφ_nonneg _ (div_nonneg (by positivity) hqt.le)) (Real.rpow_nonneg hqt.le _)
  have hg_int : Integrable g ((volume.restrict (Ioi (0 : ℝ))).prod (μ₁.prod μ₂)) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rwa [hasFiniteIntegral_iff_ofReal hg_nonneg]
  refine ⟨hg_int.integral_prod_left, ?_⟩
  change ∫ t in Ioi (0 : ℝ), ∫ z, g (t, z) ∂(μ₁.prod μ₂) =
    C * Real.pi ^ (α / 2) * ∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₁.prod μ₂)
  have hcongr : ∫ y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        (∫ x in Ioi (0 : ℝ), g (x, y)) ∂(μ₁.prod μ₂) =
      ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        C * (Real.pi * ‖z.1 - z.2‖ ^ 2) ^ (α / 2) ∂(μ₁.prod μ₂) :=
    integral_congr_ae (.of_forall fun z ↦
      (hφ_t (Real.pi * ‖z.1 - z.2‖ ^ 2) (by positivity)).2)
  rw [← integral_prod _ hg_int, integral_prod_symm _ hg_int, hcongr, integral_const_mul,
    mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * (α / 2) = α by norm_num; ring]

/-- Gaussian Fourier transform representation of `exp (-π * ‖w‖^2 / t)`. -/
theorem real_exp_neg_pi_norm_sq_div_eq {n : ℕ} {t : ℝ} (ht : 0 < t)
    (w : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-(Real.pi * ‖w‖ ^ 2 / t)) =
      t ^ ((n : ℝ) / 2) *
        (∫ ξ : EuclideanSpace ℝ (Fin n),
          Complex.exp ((-(2 * Real.pi * ⟪ξ, w⟫) : ℝ) * Complex.I) *
            Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2)).re := by
  have hb : 0 < ((Real.pi * t : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; exact mul_pos Real.pi_pos ht
  have hfour := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin n)) hb w
  rw [Real.fourier_eq', finrank_euclideanSpace_fin] at hfour
  have heq_int : (∫ ξ : EuclideanSpace ℝ (Fin n),
      Complex.exp (↑(-2 * Real.pi * ⟪ξ, w⟫) * Complex.I) •
        Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ‖ξ‖ ^ 2)) =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp ((-(2 * Real.pi * ⟪ξ, w⟫) : ℝ) * Complex.I) *
          Complex.exp (-(Real.pi * t : ℂ) * ‖ξ‖ ^ 2) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [smul_eq_mul, Complex.ofReal_mul, neg_mul]
  rw [heq_int] at hfour
  have hcoe : (↑Real.pi / ↑(Real.pi * t) : ℂ) ^ ((n : ℂ) / 2) =
      ((t ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, div_mul_eq_div_div,
      div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_div, ← Complex.ofReal_inv,
      show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    congr 2; ring
  have hexp : Complex.exp (-↑Real.pi ^ 2 * ↑‖w‖ ^ 2 / ↑(Real.pi * t)) =
      ((Real.exp (-(Real.pi * ‖w‖ ^ 2 / t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp
  rw [hfour, hcoe, hexp, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc,
    ← Real.rpow_add ht, show (n : ℝ) / 2 + (-(n : ℝ) / 2) = 0 by ring, Real.rpow_zero, one_mul]

end LopesFormula

end Papers.arxiv_2107_11718
