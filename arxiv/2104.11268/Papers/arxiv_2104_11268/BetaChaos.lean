module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dihan Dai, Yekaterina Epshteyn, Akil
   Narayan, "Hyperbolicity-Preserving and Well-Balanced Stochastic Galerkin Method for
   Two-Dimensional Shallow Water Equations", arXiv:2104.11268, https://arxiv.org/abs/2104.11268,
   DOI: https://doi.org/10.1016/j.jcp.2021.110901. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import Papers.arxiv_2104_11268.PolynomialChaos
public import TauCeti.Probability.Distributions.Beta.Uniform

/-!
# Beta–Jacobi Polynomial Chaos and Gauss–Jacobi Hyperbolicity Certificates

Instantiates `PolynomialChaos` for the shifted Beta family on $(-1, 1)$ (`\eqref{eq:betafamily}`)
and its 2-D tensor products: shifted Beta measures and integral transfers, orthonormal Jacobi
PCE bases (`IsPcePolyBasis`), and 1-D / 2-D Gauss–Jacobi quadrature hyperbolicity (`PosDef`)
certificates including the $4 \times 4$ ($K = 16$, $25$-node) Examples 3–5 specializations.

## Main declarations

- `jacobiDensityConst`, `jacobiPDFReal`, `jacobiMeasure`, `jacobiMeasureOne`, `tensorBetaMeasure`,
  `isProbabilityMeasure_jacobiMeasure`, `jacobiMeasure_zero_zero_eq_uniformMeasure`,
  `integral_jacobiMeasure_eq_of_continuousOn`, `integral_tensorBetaMeasure_prod`.
- `orthoJacobiPoly`, `univariateIndexFinset`, `univariateJacobiBasis`, `tensorIndexFinset`,
  `tensorJacobiBasis`, `isPcePolyBasis_univariateJacobi`, `isPcePolyBasis_tensorJacobi`.
- `gaussJacobiProbNode`, `gaussJacobiProbWeight`, `three_mul_sub_one_lt_two_mul_of_ceil`,
  `integral_jacobiMeasureOne_eval_eq_sum_gaussJacobi`, `posDef_pceMulMatrix_of_gaussJacobi`,
  `zero_idx_pos_of_gaussJacobi`, `tensorGaussJacobiNode`, `tensorGaussJacobiWeight`,
  `integral_tensorBetaMeasure_eval_eq_sum_tensorGaussJacobi`,
  `posDef_pceMulMatrix_of_tensorGaussJacobi`, `zero_idx_pos_of_tensorGaussJacobi`,
  `posDef_pceMulMatrix_tensor_four_five`, `posDef_pceMulMatrix_ex3_beta_uniform`,
  `posDef_pceMulMatrix_ex4_uniform_beta`, `posDef_pceMulMatrix_ex5_beta_uniform`.

## Source correspondence

- `Dai_Epshteyn_Narayan_2D.tex`: Section 3 (`\label{thm:h-positivity}`, line 349) and Section 5
  (`\label{eq:betafamily}`, Examples 3–5).

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Polynomial

namespace Papers.arxiv_2104_11268

noncomputable section BetaMeasures

private lemma beta_symm_real (a b : ℝ) :
    ProbabilityTheory.beta a b = ProbabilityTheory.beta b a := by
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, mul_comm, add_comm]

/-- Shifted Beta density constant $(2^{\alpha+\beta+1} B(\beta+1, \alpha+1))^{-1}$. -/
def jacobiDensityConst (α β : ℝ) : ℝ :=
  (2 ^ (α + β + 1) * ProbabilityTheory.beta (β + 1) (α + 1))⁻¹

/-- Unfolded definition of `jacobiDensityConst`. -/
theorem jacobiDensityConst_def (α β : ℝ) : jacobiDensityConst α β =
    (2 ^ (α + β + 1) * ProbabilityTheory.beta (β + 1) (α + 1))⁻¹ := rfl

/-- For `-1 < α` and `-1 < β`, `jacobiDensityConst α β = (Polynomial.jacobiNormSq α β 0)⁻¹`. -/
theorem jacobiDensityConst_eq_inv_jacobiNormSq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    jacobiDensityConst α β = (Polynomial.jacobiNormSq α β 0)⁻¹ := by
  rw [jacobiDensityConst_def, Polynomial.jacobiNormSq_zero_eq hα hβ, beta_symm_real]

/-- Positivity of `jacobiDensityConst α β` for `-1 < α` and `-1 < β`. -/
theorem jacobiDensityConst_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    0 < jacobiDensityConst α β := by
  rw [jacobiDensityConst_eq_inv_jacobiNormSq hα hβ]
  exact inv_pos.mpr (Polynomial.jacobiNormSq_pos hα hβ 0)

/-- At `α = β = 0`, `jacobiDensityConst 0 0 = 1 / 2`. -/
@[simp, grind =]
theorem jacobiDensityConst_zero_zero : jacobiDensityConst 0 0 = 1 / 2 := by
  rw [jacobiDensityConst_eq_inv_jacobiNormSq (by norm_num) (by norm_num),
    Polynomial.jacobiNormSq_zero_zero]; norm_num

/-- Real-valued Beta probability density on `(-1, 1)` (`\eqref{eq:betafamily}`). -/
def jacobiPDFReal (α β ξ : ℝ) : ℝ :=
  if ξ ∈ Set.Ioo (-1 : ℝ) 1 then (1 - ξ) ^ α * (1 + ξ) ^ β * jacobiDensityConst α β else 0

/-- Unfolded definition of `jacobiPDFReal`. -/
theorem jacobiPDFReal_def (α β ξ : ℝ) : jacobiPDFReal α β ξ =
    if ξ ∈ Set.Ioo (-1 : ℝ) 1 then (1 - ξ) ^ α * (1 + ξ) ^ β * jacobiDensityConst α β
    else 0 := rfl

@[simp, grind =]
theorem jacobiPDFReal_of_mem {α β ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    jacobiPDFReal α β ξ = (1 - ξ) ^ α * (1 + ξ) ^ β * jacobiDensityConst α β := by
  simp [jacobiPDFReal_def, hξ]

@[simp, grind =]
theorem jacobiPDFReal_of_notMem {α β ξ : ℝ} (hξ : ξ ∉ Set.Ioo (-1 : ℝ) 1) :
    jacobiPDFReal α β ξ = 0 := by simp [jacobiPDFReal_def, hξ]

/-- Nonnegativity of `jacobiPDFReal α β` for `-1 < α` and `-1 < β`. -/
theorem jacobiPDFReal_nonneg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (ξ : ℝ) :
    0 ≤ jacobiPDFReal α β ξ := by
  by_cases hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1
  · rw [jacobiPDFReal_of_mem hξ, ← Polynomial.jacobiWeight_def]
    exact mul_nonneg (Polynomial.jacobiWeight_pos α β hξ).le (jacobiDensityConst_pos hα hβ).le
  · simp [hξ]

/-- Measurability of `jacobiPDFReal α β`. -/
theorem measurable_jacobiPDFReal (α β : ℝ) : Measurable (jacobiPDFReal α β) :=
  ((((continuous_const.sub continuous_id).measurable.pow_const α).mul
    ((continuous_const.add continuous_id).measurable.pow_const β)).mul_const _).ite
    measurableSet_Ioo measurable_const

/-- Shifted Beta probability measure on `(-1, 1)` (`\eqref{eq:betafamily}`). -/
def jacobiMeasure (α β : ℝ) : Measure ℝ :=
  (betaMeasure (β + 1) (α + 1)).map (fun t : ℝ ↦ 2 * t - 1)

/-- Unfolded definition of `jacobiMeasure`. -/
theorem jacobiMeasure_def (α β : ℝ) :
    jacobiMeasure α β = (betaMeasure (β + 1) (α + 1)).map (fun t : ℝ ↦ 2 * t - 1) := rfl

/-- For `-1 < α` and `-1 < β`, `jacobiMeasure α β` is a probability measure. -/
theorem isProbabilityMeasure_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsProbabilityMeasure (jacobiMeasure α β) := by
  have hprob := isProbabilityMeasureBeta (by linarith : 0 < β + 1) (by linarith : 0 < α + 1)
  rw [jacobiMeasure_def]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob

/-- Almost every point under `jacobiMeasure α β` lies in `(-1, 1)`. -/
theorem ae_mem_Ioo_jacobiMeasure (α β : ℝ) : ∀ᵐ ξ ∂jacobiMeasure α β, ξ ∈ Set.Ioo (-1 : ℝ) 1 := by
  change Set.Ioo (-1 : ℝ) 1 ∈ ae (jacobiMeasure α β)
  rw [jacobiMeasure_def, mem_ae_map_iff (by fun_prop) measurableSet_Ioo]
  exact (TauCeti.Probability.ae_mem_Ioo_betaMeasure (β + 1) (α + 1)).mono fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Almost every point under `jacobiMeasure α β` lies in `[-1, 1]`. -/
theorem ae_mem_Icc_jacobiMeasure (α β : ℝ) : ∀ᵐ ξ ∂jacobiMeasure α β, ξ ∈ Set.Icc (-1 : ℝ) 1 :=
  (ae_mem_Ioo_jacobiMeasure α β).mono fun _ h ↦ Set.Ioo_subset_Icc_self h

/-- Specialization to `α = β = 0`: `jacobiMeasure 0 0 = uniformMeasure (-1) 1`. -/
@[simp]
theorem jacobiMeasure_zero_zero_eq_uniformMeasure :
    jacobiMeasure 0 0 = TauCeti.Probability.uniformMeasure (-1) 1 := by
  rw [jacobiMeasure_def, zero_add, TauCeti.Probability.betaMeasure_one_one,
    show (fun t : ℝ ↦ 2 * t - 1) = fun x : ℝ ↦ (-1 : ℝ) + (1 - -1) * x from funext fun _ ↦ by ring,
    TauCeti.Probability.map_uniformMeasure_affine (by norm_num)]

/-- Every function continuous on `[-1, 1]` is integrable against `jacobiMeasure α β`. -/
theorem integrable_of_continuousOn_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) : Integrable f (jacobiMeasure α β) := by
  have hprob := isProbabilityMeasure_jacobiMeasure hα hβ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact Integrable.of_bound (((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
    (hf.aestronglyMeasurable measurableSet_Icc)).congr
    ((ae_mem_Icc_jacobiMeasure α β).mono fun ξ hξ ↦ by simp [hξ]))
    C ((ae_mem_Icc_jacobiMeasure α β).mono fun ξ hξ ↦ hC ξ hξ)

/-- Integration of any `ContinuousOn` function on `[-1, 1]` against `jacobiMeasure α β` equals
the normalized Jacobi-weighted integral on `[-1, 1]`. -/
theorem integral_jacobiMeasure_eq_of_continuousOn {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    ∫ ξ, f ξ ∂jacobiMeasure α β = (Polynomial.jacobiNormSq α β 0)⁻¹ *
      ∫ x in (-1 : ℝ)..1, Polynomial.jacobiWeight α β x * f x := by
  have hprob := isProbabilityMeasure_jacobiMeasure hα hβ
  rw [jacobiMeasure_def, integral_map (by fun_prop)
      (integrable_of_continuousOn_jacobiMeasure hα hβ hf).aestronglyMeasurable,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul (by linarith) (by linarith),
    smul_eq_mul]
  have h2pos : (0 : ℝ) < 2 ^ (α + β) := Real.rpow_pos_of_pos two_pos _
  have hset : ∫ t in Set.Ioo (0 : ℝ) 1, (t ^ (β + 1 - 1) * (1 - t) ^ (α + 1 - 1)) • f (2 * t - 1) =
      (2 ^ (α + β))⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1, Polynomial.jacobiWeight α β (2 * t - 1) * f (2 * t - 1) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hmul : 2 ^ (α + β) * (t ^ β * (1 - t) ^ α) = Polynomial.jacobiWeight α β (2 * t - 1) := by
      rw [Polynomial.jacobiWeight_def, show 1 - (2 * t - 1) = 2 * (1 - t) by ring,
        show 1 + (2 * t - 1) = 2 * t by ring, Real.mul_rpow (by norm_num) (sub_pos.mpr ht.2).le,
        Real.mul_rpow (by norm_num) ht.1.le, Real.rpow_add two_pos]; ring
    simp only [add_sub_cancel_right, smul_eq_mul]; rw [← hmul]; field_simp [h2pos.ne']
  rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (f := fun x ↦ Polynomial.jacobiWeight α β x * f x) 2 1
  rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
  rw [show ∫ t in (0 : ℝ)..1, Polynomial.jacobiWeight α β (2 * t - 1) * f (2 * t - 1) =
      2⁻¹ * ∫ x in (-1 : ℝ)..1, Polynomial.jacobiWeight α β x * f x by linarith,
    Polynomial.jacobiNormSq_zero_eq hα hβ, beta_symm_real]
  simp_rw [Real.rpow_add two_pos, Real.rpow_one]
  field_simp [h2pos.ne', (ProbabilityTheory.beta_pos (by linarith : 0 < α + 1)
    (by linarith : 0 < β + 1)).ne']

/-- Univariate product Beta measure on `Fin 1 → ℝ`. -/
def jacobiMeasureOne (α β : ℝ) : Measure (Fin 1 → ℝ) :=
  Measure.pi fun _ : Fin 1 ↦ jacobiMeasure α β

/-- Unfolded definition of `jacobiMeasureOne`. -/
theorem jacobiMeasureOne_def (α β : ℝ) :
    jacobiMeasureOne α β = Measure.pi fun _ : Fin 1 ↦ jacobiMeasure α β := rfl

private lemma measurable_const_fin1 : Measurable (fun (x : ℝ) (_ : Fin 1) ↦ x) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_id

/-- For `-1 < α` and `-1 < β`, `jacobiMeasureOne α β` is a probability measure. -/
theorem isProbabilityMeasure_jacobiMeasureOne {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsProbabilityMeasure (jacobiMeasureOne α β) := by
  have hprob : ∀ _ : Fin 1, IsProbabilityMeasure (jacobiMeasure α β) :=
    fun _ ↦ isProbabilityMeasure_jacobiMeasure hα hβ
  rw [jacobiMeasureOne_def]; infer_instance

/-- `jacobiMeasureOne α β` is the pushforward of `jacobiMeasure α β` under `x ↦ (fun _ ↦ x)`. -/
theorem jacobiMeasureOne_eq_map {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    jacobiMeasureOne α β = (jacobiMeasure α β).map (fun (x : ℝ) (_ : Fin 1) ↦ x) := by
  have hprob := isProbabilityMeasure_jacobiMeasure hα hβ; rw [jacobiMeasureOne_def]
  refine Measure.pi_eq (μ := fun _ : Fin 1 ↦ jacobiMeasure α β) fun s hs ↦ ?_
  have hpre : (fun (x : ℝ) (_ : Fin 1) ↦ x) ⁻¹' Set.univ.pi s = s 0 := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h ↦ h 0, fun h i ↦ by rw [Fin.eq_zero i]; exact h⟩
  rw [Measure.map_apply measurable_const_fin1 (MeasurableSet.univ_pi hs), hpre, Fin.prod_univ_one]

/-- Integrability transfer from `jacobiMeasure α β` to `jacobiMeasureOne α β`. -/
theorem integrable_jacobiMeasureOne_of_continuous {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : (Fin 1 → ℝ) → ℝ} (hf : Continuous f) : Integrable f (jacobiMeasureOne α β) := by
  rw [jacobiMeasureOne_eq_map hα hβ,
    integrable_map_measure hf.aestronglyMeasurable measurable_const_fin1.aemeasurable]
  exact integrable_of_continuousOn_jacobiMeasure hα hβ
    (hf.comp (continuous_pi fun _ ↦ continuous_id)).continuousOn

/-- Integral transfer from `jacobiMeasureOne α β` to `jacobiMeasure α β`. -/
theorem integral_jacobiMeasureOne_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : (Fin 1 → ℝ) → ℝ} (hf : Continuous f) :
    ∫ ζ, f ζ ∂jacobiMeasureOne α β = ∫ x, f (fun _ ↦ x) ∂jacobiMeasure α β := by
  have hprob := isProbabilityMeasure_jacobiMeasure hα hβ
  rw [jacobiMeasureOne_eq_map hα hβ,
    integral_map measurable_const_fin1.aemeasurable hf.aestronglyMeasurable]

/-- 2-D independent tensor-product Beta measure on `Fin 2 → ℝ`. -/
def tensorBetaMeasure (α₁ β₁ α₂ β₂ : ℝ) : Measure (Fin 2 → ℝ) :=
  Measure.pi fun i : Fin 2 ↦ if i = 0 then jacobiMeasure α₁ β₁ else jacobiMeasure α₂ β₂

/-- Unfolded definition of `tensorBetaMeasure`. -/
theorem tensorBetaMeasure_def (α₁ β₁ α₂ β₂ : ℝ) : tensorBetaMeasure α₁ β₁ α₂ β₂ =
    Measure.pi fun i : Fin 2 ↦ if i = 0 then jacobiMeasure α₁ β₁ else jacobiMeasure α₂ β₂ := rfl

private lemma isProbabilityMeasure_tensorFactor {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁)
    (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) (i : Fin 2) :
    IsProbabilityMeasure (if i = 0 then jacobiMeasure α₁ β₁ else jacobiMeasure α₂ β₂) := by
  fin_cases i <;> simpa using isProbabilityMeasure_jacobiMeasure ‹_› ‹_›

/-- For `-1 < α₁, β₁, α₂, β₂`, `tensorBetaMeasure` is a probability measure. -/
theorem isProbabilityMeasure_tensorBetaMeasure {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁)
    (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) : IsProbabilityMeasure (tensorBetaMeasure α₁ β₁ α₂ β₂) := by
  have hprob := isProbabilityMeasure_tensorFactor hα₁ hβ₁ hα₂ hβ₂; rw [tensorBetaMeasure_def]
  infer_instance

/-- Almost every point under `tensorBetaMeasure` lies in `[-1, 1]²`. -/
theorem ae_mem_Icc_tensorBetaMeasure {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁)
    (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) :
    ∀ᵐ ζ ∂tensorBetaMeasure α₁ β₁ α₂ β₂, ∀ i : Fin 2, ζ i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hprob := isProbabilityMeasure_tensorFactor hα₁ hβ₁ hα₂ hβ₂
  rw [tensorBetaMeasure_def, ae_all_iff]; intro i
  refine (measurePreserving_eval _ i).quasiMeasurePreserving.ae ?_
  fin_cases i <;> simpa using ae_mem_Icc_jacobiMeasure _ _

/-- Every continuous function on `Fin 2 → ℝ` is integrable against `tensorBetaMeasure`. -/
theorem integrable_of_continuous_tensorBetaMeasure {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁)
    (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) {f : (Fin 2 → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f (tensorBetaMeasure α₁ β₁ α₂ β₂) := by
  have hprob := isProbabilityMeasure_tensorBetaMeasure hα₁ hβ₁ hα₂ hβ₂
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((ae_mem_Icc_tensorBetaMeasure hα₁ hβ₁ hα₂ hβ₂).mono fun ζ hζ ↦ hC ζ fun i _ ↦ hζ i)

/-- Product-function integral factorization under `tensorBetaMeasure`. -/
theorem integral_tensorBetaMeasure_prod {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁)
    (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) (f₀ f₁ : ℝ → ℝ) :
    ∫ ζ, f₀ (ζ 0) * f₁ (ζ 1) ∂tensorBetaMeasure α₁ β₁ α₂ β₂ =
      (∫ x, f₀ x ∂jacobiMeasure α₁ β₁) * (∫ y, f₁ y ∂jacobiMeasure α₂ β₂) := by
  have hprob := isProbabilityMeasure_tensorFactor hα₁ hβ₁ hα₂ hβ₂
  rw [tensorBetaMeasure_def, show (fun ζ : Fin 2 → ℝ ↦ f₀ (ζ 0) * f₁ (ζ 1)) =
      fun ζ ↦ ∏ i : Fin 2, (if i = 0 then f₀ else f₁) (ζ i) from by
      ext ζ; rw [Fin.prod_univ_two]; simp,
    integral_fintype_prod_eq_prod, Fin.prod_univ_two]; simp

end BetaMeasures

noncomputable section OrthonormalJacobiBases

/-- Probability-orthonormal Jacobi polynomial of degree `k` on `(-1, 1)` for `jacobiMeasure α β`. -/
def orthoJacobiPoly (α β : ℝ) (k : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (Polynomial.jacobiNormSq α β 0 / Polynomial.jacobiNormSq α β k)) *
    Polynomial.jacobiPoly ℝ α β k

/-- Unfolded definition of `orthoJacobiPoly`. -/
theorem orthoJacobiPoly_def (α β : ℝ) (k : ℕ) : orthoJacobiPoly α β k =
    Polynomial.C (Real.sqrt (Polynomial.jacobiNormSq α β 0 / Polynomial.jacobiNormSq α β k)) *
      Polynomial.jacobiPoly ℝ α β k := rfl

/-- Constant mode normalization: `orthoJacobiPoly α β 0 = 1` for `-1 < α` and `-1 < β`. -/
@[simp, grind =]
theorem orthoJacobiPoly_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) : orthoJacobiPoly α β 0 = 1 := by
  rw [orthoJacobiPoly_def, div_self (Polynomial.jacobiNormSq_ne_zero hα hβ 0), Real.sqrt_one,
    map_one, one_mul, Polynomial.jacobiPoly_zero]

/-- Degree bound `(orthoJacobiPoly α β k).degree ≤ k`. -/
theorem degree_orthoJacobiPoly_le (α β : ℝ) (k : ℕ) :
    (orthoJacobiPoly α β k).degree ≤ (k : WithBot ℕ) := by
  by_cases hc : Real.sqrt (Polynomial.jacobiNormSq α β 0 / Polynomial.jacobiNormSq α β k) = 0
  · simp [orthoJacobiPoly_def, hc]
  · rw [orthoJacobiPoly_def, Polynomial.degree_C_mul hc]
    exact Polynomial.degree_jacobiPoly_le ℝ α β k

/-- Exact degree `(orthoJacobiPoly α β k).natDegree = k` for `-1 < α` and `-1 < β`. -/
theorem natDegree_orthoJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    (orthoJacobiPoly α β k).natDegree = k := by
  have hpos : 0 < Real.sqrt (Polynomial.jacobiNormSq α β 0 / Polynomial.jacobiNormSq α β k) :=
    Real.sqrt_pos.mpr
      (div_pos (Polynomial.jacobiNormSq_pos hα hβ 0) (Polynomial.jacobiNormSq_pos hα hβ k))
  rw [orthoJacobiPoly_def, Polynomial.natDegree_C_mul hpos.ne',
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one hα hβ k]

/-- Orthonormality of `orthoJacobiPoly α β` with respect to `jacobiMeasure α β`. -/
theorem integral_orthoJacobiPoly_mul_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (k l : ℕ) :
    ∫ ξ, (orthoJacobiPoly α β k).eval ξ * (orthoJacobiPoly α β l).eval ξ ∂jacobiMeasure α β =
      if k = l then 1 else 0 := by
  rw [integral_jacobiMeasure_eq_of_continuousOn hα hβ (f := fun x ↦
    (orthoJacobiPoly α β k).eval x * (orthoJacobiPoly α β l).eval x)
    ((orthoJacobiPoly α β k).continuous.mul (orthoJacobiPoly α β l).continuous).continuousOn]
  rw [show (fun x : ℝ ↦ Polynomial.jacobiWeight α β x *
        ((orthoJacobiPoly α β k).eval x * (orthoJacobiPoly α β l).eval x)) =
      fun x ↦ (Real.sqrt (Polynomial.jacobiNormSq α β 0 / Polynomial.jacobiNormSq α β k) *
          Real.sqrt (Polynomial.jacobiNormSq α β 0 / Polynomial.jacobiNormSq α β l)) *
        ((1 - x) ^ α * (1 + x) ^ β * (Polynomial.jacobiPoly ℝ α β k).eval x *
          (Polynomial.jacobiPoly ℝ α β l).eval x) from by
      ext x; simp only [orthoJacobiPoly_def, Polynomial.jacobiWeight_def, Polynomial.eval_mul,
        Polynomial.eval_C]; ring, intervalIntegral.integral_const_mul]
  split_ifs with hkl
  · subst hkl
    rw [show ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β *
          (Polynomial.jacobiPoly ℝ α β k).eval x * (Polynomial.jacobiPoly ℝ α β k).eval x =
        Polynomial.jacobiNormSq α β k from by
      rw [Polynomial.jacobiNormSq_def]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [Polynomial.jacobiWeight_def, sq]; ring,
      Real.mul_self_sqrt (div_nonneg (Polynomial.jacobiNormSq_pos hα hβ 0).le
        (Polynomial.jacobiNormSq_pos hα hβ k).le)]
    field_simp [Polynomial.jacobiNormSq_ne_zero hα hβ 0, Polynomial.jacobiNormSq_ne_zero hα hβ k]
  · rw [Polynomial.integral_jacobiPoly_mul_eq_zero hα hβ hkl, mul_zero, mul_zero]

/-- Univariate multi-index set `{ν : Fin 1 → ℕ | ν 0 < K}`. -/
def univariateIndexFinset (K : ℕ) : Finset (Fin 1 → ℕ) :=
  (Finset.range K).image (fun k (_ : Fin 1) ↦ k)

/-- Unfolded definition of `univariateIndexFinset`. -/
theorem univariateIndexFinset_def (K : ℕ) :
    univariateIndexFinset K = (Finset.range K).image (fun k (_ : Fin 1) ↦ k) := rfl

@[simp, grind =]
theorem mem_univariateIndexFinset_iff {K : ℕ} {ν : Fin 1 → ℕ} :
    ν ∈ univariateIndexFinset K ↔ ν 0 < K := by
  rw [univariateIndexFinset_def, Finset.mem_image]
  exact ⟨by rintro ⟨k, hk, rfl⟩; exact Finset.mem_range.mp hk,
    fun hν ↦ ⟨ν 0, Finset.mem_range.mpr hν, funext fun i ↦ by rw [Fin.eq_zero i]⟩⟩

/-- When `0 < K`, the zero multi-index belongs to `univariateIndexFinset K`. -/
theorem zero_mem_univariateIndexFinset {K : ℕ} (hK : 0 < K) :
    (0 : Fin 1 → ℕ) ∈ univariateIndexFinset K := by simpa using hK

/-- Cardinality `(univariateIndexFinset K).card = K`. -/
@[simp, grind =]
theorem card_univariateIndexFinset (K : ℕ) : (univariateIndexFinset K).card = K := by
  rw [univariateIndexFinset_def, Finset.card_image_of_injective _ (fun a b h ↦ congrFun h 0),
    Finset.card_range]

private lemma continuous_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun ζ : Fin d → ℝ ↦ p.eval ζ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have heq : (fun ζ : Fin d → ℝ ↦ (p + q).eval ζ) = (fun ζ ↦ p.eval ζ) + (fun ζ ↦ q.eval ζ) :=
      funext fun _ ↦ MvPolynomial.eval_add
    exact heq ▸ Continuous.add hp hq
  | mul_X p i hp =>
    have heq : (fun ζ : Fin d → ℝ ↦ (p * MvPolynomial.X i).eval ζ) =
        (fun ζ ↦ p.eval ζ) * (fun ζ ↦ ζ i) :=
      funext fun _ ↦ by simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, Pi.mul_apply]
    exact heq ▸ Continuous.mul hp (continuous_apply i)

private noncomputable def evalToUnivariatePoly : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℝ[X] :=
  MvPolynomial.aeval fun _ ↦ Polynomial.X

private lemma eval_eq_evalToUnivariatePoly (p : MvPolynomial (Fin 1) ℝ) (ζ : Fin 1 → ℝ) :
    MvPolynomial.eval ζ p = (evalToUnivariatePoly p).eval (ζ 0) := by
  change MvPolynomial.aeval ζ p = ((Polynomial.aeval (ζ 0)).comp evalToUnivariatePoly) p
  congr 1; refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [Fin.eq_zero i]; simp [evalToUnivariatePoly]

private lemma natDegree_evalToUnivariatePoly_le_of_mem_pcePowerSubspace {K r : ℕ} (hK : 0 < K)
    {p : MvPolynomial (Fin 1) ℝ} (hp : p ∈ pcePowerSubspace (univariateIndexFinset K) r) :
    (evalToUnivariatePoly p).natDegree ≤ r * (K - 1) := by
  have hsub : ∀ q ∈ pceSubspace (univariateIndexFinset K),
      (evalToUnivariatePoly q).natDegree ≤ K - 1 := by
    intro q hq; rw [pceSubspace_def] at hq
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by
        rw [map_add]; exact (Polynomial.natDegree_add_le _ _).trans (max_le hx hy))
      (fun c _ _ hx ↦ by rw [map_smul]; exact (Polynomial.natDegree_smul_le c _).trans hx) hq
    rintro _ ⟨ν, rfl⟩; have hν := mem_univariateIndexFinset_iff.mp ν.2
    rw [show evalToUnivariatePoly (pceMonomial ν.1) = Polynomial.X ^ (ν.1 0) from by
      rw [pceMonomial_def, evalToUnivariatePoly, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one]; rfl,
      Polynomial.natDegree_X_pow]; omega
  rw [pcePowerSubspace_def] at hp
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by
      rw [map_add]; exact (Polynomial.natDegree_add_le _ _).trans (max_le hx hy))
    (fun c _ _ hx ↦ by rw [map_smul]; exact (Polynomial.natDegree_smul_le c _).trans hx) hp
  rintro _ ⟨q, hq, rfl⟩; rw [map_prod]
  exact (Polynomial.natDegree_prod_le Finset.univ _).trans
    ((Finset.sum_le_sum fun j _ ↦ hsub (q j) (hq j)).trans (by simp))

private lemma aeval_X_zero_mem_pceSubspace {K : ℕ} {p : ℝ[X]} (hp : p.degree < (K : WithBot ℕ)) :
    Polynomial.aeval (MvPolynomial.X 0) p ∈ pceSubspace (univariateIndexFinset K) := by
  by_cases hp0 : p = 0; · simp [hp0]
  have hnat : p.natDegree < K := by
    rw [Polynomial.degree_eq_natDegree hp0] at hp; exact WithBot.coe_lt_coe.mp hp
  rw [Polynomial.as_sum_range' p K hnat]; simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, map_sum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hfs : Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 ↦ i) = Finsupp.single (0 : Fin 1) i :=
    Finsupp.ext fun a ↦ by rw [Fin.eq_zero a]; simp
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
    ← MvPolynomial.smul_eq_C_mul, MvPolynomial.X_pow_eq_monomial, ← hfs, ← pceMonomial_def]
  exact Submodule.smul_mem _ _
    (pceMonomial_mem_pceSubspace (mem_univariateIndexFinset_iff.mpr (Finset.mem_range.mp hi)))

/-- Univariate orthonormal Jacobi polynomial chaos basis in `MvPolynomial (Fin 1) ℝ`. -/
def univariateJacobiBasis (α β : ℝ) (K : ℕ) (k : Fin K) : MvPolynomial (Fin 1) ℝ :=
  Polynomial.aeval (MvPolynomial.X 0) (orthoJacobiPoly α β k.1)

/-- Unfolded definition of `univariateJacobiBasis`. -/
theorem univariateJacobiBasis_def (α β : ℝ) (K : ℕ) (k : Fin K) :
    univariateJacobiBasis α β K k = Polynomial.aeval (MvPolynomial.X 0) (orthoJacobiPoly α β k.1) :=
  rfl

@[simp, grind =]
theorem eval_univariateJacobiBasis (α β : ℝ) (K : ℕ) (k : Fin K) (ζ : Fin 1 → ℝ) :
    (univariateJacobiBasis α β K k).eval ζ = (orthoJacobiPoly α β k.1).eval (ζ 0) := by
  change MvPolynomial.aeval ζ (Polynomial.aeval (MvPolynomial.X 0) (orthoJacobiPoly α β k.1)) = _
  rw [← Polynomial.aeval_algHom_apply]; simp [Polynomial.aeval_def]

/-- Each `univariateJacobiBasis α β K k` belongs to `pceSubspace (univariateIndexFinset K)`. -/
theorem univariateJacobiBasis_mem_pceSubspace (α β : ℝ) (K : ℕ) (k : Fin K) :
    univariateJacobiBasis α β K k ∈ pceSubspace (univariateIndexFinset K) :=
  aeval_X_zero_mem_pceSubspace
    ((degree_orthoJacobiPoly_le α β k.1).trans_lt (WithBot.coe_lt_coe.mpr k.isLt))

/-- `univariateJacobiBasis α β K` forms an `IsPcePolyBasis` for `jacobiMeasureOne α β`. -/
theorem isPcePolyBasis_univariateJacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {K : ℕ}
    (hK : 0 < K) : IsPcePolyBasis (jacobiMeasureOne α β) (univariateIndexFinset K)
      (univariateJacobiBasis α β K) where
  zero_mem := zero_mem_univariateIndexFinset hK
  mem_subspace := univariateJacobiBasis_mem_pceSubspace α β K
  eval_isPceBasis :=
    { pos_dim := hK
      phi_zero := fun ζ ↦ by simp [eval_univariateJacobiBasis, orthoJacobiPoly_zero hα hβ]
      measurable := fun k ↦ (continuous_mvPolynomial_eval _).measurable
      integrable_mul := fun k l ↦ integrable_jacobiMeasureOne_of_continuous hα hβ
        ((continuous_mvPolynomial_eval _).mul (continuous_mvPolynomial_eval _))
      integrable_triple := fun k l m ↦ integrable_jacobiMeasureOne_of_continuous hα hβ
        ((continuous_mvPolynomial_eval _).mul
          ((continuous_mvPolynomial_eval _).mul (continuous_mvPolynomial_eval _)))
      integral_mul := fun k l ↦ by
        simp_rw [eval_univariateJacobiBasis]
        rw [integral_jacobiMeasureOne_eq hα hβ (f := fun ζ ↦
          (orthoJacobiPoly α β k.1).eval (ζ 0) * (orthoJacobiPoly α β l.1).eval (ζ 0))
          (((orthoJacobiPoly α β k.1).continuous.mul
            (orthoJacobiPoly α β l.1).continuous).comp (continuous_apply 0))]
        simp only [integral_orthoJacobiPoly_mul_jacobiMeasure hα hβ k.1 l.1, Fin.ext_iff] }

/-- Tensor-product multi-index set `{ν : Fin 2 → ℕ | ν 0 < K₁ ∧ ν 1 < K₂}` (`\eqref{eq:index1}`). -/
def tensorIndexFinset (K₁ K₂ : ℕ) : Finset (Fin 2 → ℕ) :=
  (Finset.range K₁ ×ˢ Finset.range K₂).image fun p ↦ ![p.1, p.2]

/-- Unfolded definition of `tensorIndexFinset`. -/
theorem tensorIndexFinset_def (K₁ K₂ : ℕ) : tensorIndexFinset K₁ K₂ =
    (Finset.range K₁ ×ˢ Finset.range K₂).image fun p ↦ ![p.1, p.2] := rfl

@[simp, grind =]
theorem mem_tensorIndexFinset_iff {K₁ K₂ : ℕ} {ν : Fin 2 → ℕ} :
    ν ∈ tensorIndexFinset K₁ K₂ ↔ ν 0 < K₁ ∧ ν 1 < K₂ := by
  rw [tensorIndexFinset_def, Finset.mem_image]; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp; simpa using hp
  · rintro ⟨h0, h1⟩
    refine ⟨(ν 0, ν 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr h0, Finset.mem_range.mpr h1⟩,
      funext fun i ↦ by fin_cases i <;> rfl⟩

/-- When `0 < K₁` and `0 < K₂`, the zero multi-index belongs to `tensorIndexFinset K₁ K₂`. -/
theorem zero_mem_tensorIndexFinset {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    (0 : Fin 2 → ℕ) ∈ tensorIndexFinset K₁ K₂ := by simp [hK₁, hK₂]

/-- Cardinality `(tensorIndexFinset K₁ K₂).card = K₁ * K₂`. -/
@[simp, grind =]
theorem card_tensorIndexFinset (K₁ K₂ : ℕ) : (tensorIndexFinset K₁ K₂).card = K₁ * K₂ := by
  rw [tensorIndexFinset_def, Finset.card_image_of_injective _ (fun a b h ↦ by
    ext <;> [simpa using congrFun h 0; simpa using congrFun h 1]),
    Finset.card_product, Finset.card_range, Finset.card_range]

/-- 2-D tensor-product orthonormal Jacobi polynomial chaos basis in `MvPolynomial (Fin 2) ℝ`. -/
def tensorJacobiBasis (α₁ β₁ α₂ β₂ : ℝ) {K₁ K₂ : ℕ} (k : Fin (K₁ * K₂)) :
    MvPolynomial (Fin 2) ℝ :=
  let idx := finProdFinEquiv.symm k
  Polynomial.aeval (MvPolynomial.X 0) (orthoJacobiPoly α₁ β₁ idx.1.1) *
    Polynomial.aeval (MvPolynomial.X 1) (orthoJacobiPoly α₂ β₂ idx.2.1)

/-- Unfolded definition of `tensorJacobiBasis`. -/
theorem tensorJacobiBasis_def (α₁ β₁ α₂ β₂ : ℝ) {K₁ K₂ : ℕ} (k : Fin (K₁ * K₂)) :
    tensorJacobiBasis α₁ β₁ α₂ β₂ k =
      let idx := finProdFinEquiv.symm k
      Polynomial.aeval (MvPolynomial.X 0) (orthoJacobiPoly α₁ β₁ idx.1.1) *
        Polynomial.aeval (MvPolynomial.X 1) (orthoJacobiPoly α₂ β₂ idx.2.1) := rfl

@[simp, grind =]
theorem eval_tensorJacobiBasis (α₁ β₁ α₂ β₂ : ℝ) {K₁ K₂ : ℕ} (k : Fin (K₁ * K₂))
    (ζ : Fin 2 → ℝ) : (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ =
      (orthoJacobiPoly α₁ β₁ (finProdFinEquiv.symm k).1.1).eval (ζ 0) *
        (orthoJacobiPoly α₂ β₂ (finProdFinEquiv.symm k).2.1).eval (ζ 1) := by
  change MvPolynomial.aeval ζ (tensorJacobiBasis α₁ β₁ α₂ β₂ k) = _
  rw [tensorJacobiBasis_def]; dsimp only
  rw [map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
  simp [Polynomial.aeval_def]

private lemma prod_aeval_mem_pceSubspace_tensor {K₁ K₂ : ℕ} {p q : ℝ[X]}
    (hp : p.degree < (K₁ : WithBot ℕ)) (hq : q.degree < (K₂ : WithBot ℕ)) :
    Polynomial.aeval (MvPolynomial.X 0) p * Polynomial.aeval (MvPolynomial.X 1) q ∈
      pceSubspace (tensorIndexFinset K₁ K₂) := by
  by_cases hp0 : p = 0; · simp [hp0]
  by_cases hq0 : q = 0; · simp [hq0]
  have hp_nat : p.natDegree < K₁ := by
    rw [Polynomial.degree_eq_natDegree hp0] at hp; exact WithBot.coe_lt_coe.mp hp
  have hq_nat : q.natDegree < K₂ := by
    rw [Polynomial.degree_eq_natDegree hq0] at hq; exact WithBot.coe_lt_coe.mp hq
  rw [Polynomial.as_sum_range' p K₁ hp_nat, Polynomial.as_sum_range' q K₂ hq_nat]
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi ↦ ?_; rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hfs : Finsupp.equivFunOnFinite.symm ![i, j] =
      Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j := by
    ext a; fin_cases a <;> simp
  rw [map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C, Polynomial.aeval_C,
    Polynomial.aeval_X, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_mul_mul_comm, ← map_mul,
    MvPolynomial.monomial_mul_monomial, mul_one, ← hfs, ← pceMonomial_def,
    ← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (pceMonomial_mem_pceSubspace
    (mem_tensorIndexFinset_iff.mpr ⟨Finset.mem_range.mp hi, Finset.mem_range.mp hj⟩))

/-- Each `tensorJacobiBasis α₁ β₁ α₂ β₂ k` belongs to `pceSubspace (tensorIndexFinset K₁ K₂)`. -/
theorem tensorJacobiBasis_mem_pceSubspace (α₁ β₁ α₂ β₂ : ℝ) {K₁ K₂ : ℕ} (k : Fin (K₁ * K₂)) :
    tensorJacobiBasis α₁ β₁ α₂ β₂ k ∈ pceSubspace (tensorIndexFinset K₁ K₂) := by
  rw [tensorJacobiBasis_def]
  exact prod_aeval_mem_pceSubspace_tensor
    ((degree_orthoJacobiPoly_le α₁ β₁ _).trans_lt
      (WithBot.coe_lt_coe.mpr (finProdFinEquiv.symm k).1.isLt))
    ((degree_orthoJacobiPoly_le α₂ β₂ _).trans_lt
      (WithBot.coe_lt_coe.mpr (finProdFinEquiv.symm k).2.isLt))

private lemma finProdFinEquiv_symm_zero {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    finProdFinEquiv.symm ⟨0, mul_pos hK₁ hK₂⟩ = (⟨0, hK₁⟩, ⟨0, hK₂⟩) :=
  finProdFinEquiv.injective (by simp [finProdFinEquiv])

/-- `tensorJacobiBasis α₁ β₁ α₂ β₂` forms an `IsPcePolyBasis` for
`tensorBetaMeasure α₁ β₁ α₂ β₂` when `-1 < α₁, β₁, α₂, β₂` and `0 < K₁, K₂`. -/
theorem isPcePolyBasis_tensorJacobi {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁)
    (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    IsPcePolyBasis (tensorBetaMeasure α₁ β₁ α₂ β₂) (tensorIndexFinset K₁ K₂)
      (tensorJacobiBasis α₁ β₁ α₂ β₂ (K₁ := K₁) (K₂ := K₂)) where
  zero_mem := zero_mem_tensorIndexFinset hK₁ hK₂
  mem_subspace := tensorJacobiBasis_mem_pceSubspace α₁ β₁ α₂ β₂
  eval_isPceBasis :=
    { pos_dim := mul_pos hK₁ hK₂
      phi_zero := fun ζ ↦ by
        simp [eval_tensorJacobiBasis, finProdFinEquiv_symm_zero hK₁ hK₂,
          orthoJacobiPoly_zero hα₁ hβ₁, orthoJacobiPoly_zero hα₂ hβ₂]
      measurable := fun k ↦ (continuous_mvPolynomial_eval _).measurable
      integrable_mul := fun k l ↦ integrable_of_continuous_tensorBetaMeasure hα₁ hβ₁ hα₂ hβ₂
        ((continuous_mvPolynomial_eval _).mul (continuous_mvPolynomial_eval _))
      integrable_triple := fun k l m ↦ integrable_of_continuous_tensorBetaMeasure hα₁ hβ₁ hα₂ hβ₂
        ((continuous_mvPolynomial_eval _).mul
          ((continuous_mvPolynomial_eval _).mul (continuous_mvPolynomial_eval _)))
      integral_mul := fun k l ↦ by
        simp_rw [eval_tensorJacobiBasis]
        let p₁ x := (orthoJacobiPoly α₁ β₁ (finProdFinEquiv.symm k).1.1).eval x *
          (orthoJacobiPoly α₁ β₁ (finProdFinEquiv.symm l).1.1).eval x
        let p₂ y := (orthoJacobiPoly α₂ β₂ (finProdFinEquiv.symm k).2.1).eval y *
          (orthoJacobiPoly α₂ β₂ (finProdFinEquiv.symm l).2.1).eval y
        rw [show (fun ζ : Fin 2 → ℝ ↦ (_ * _) * (_ * _)) = fun ζ ↦ p₁ (ζ 0) * p₂ (ζ 1) from
            funext fun _ ↦ by dsimp [p₁, p₂]; ring,
          integral_tensorBetaMeasure_prod hα₁ hβ₁ hα₂ hβ₂ p₁ p₂,
          integral_orthoJacobiPoly_mul_jacobiMeasure hα₁ hβ₁,
          integral_orthoJacobiPoly_mul_jacobiMeasure hα₂ hβ₂]
        by_cases hkl : k = l
        · subst hkl; simp
        · have hne : (finProdFinEquiv.symm k).1.1 ≠ (finProdFinEquiv.symm l).1.1 ∨
              (finProdFinEquiv.symm k).2.1 ≠ (finProdFinEquiv.symm l).2.1 := by
            by_contra hboth; push Not at hboth
            exact hkl (finProdFinEquiv.symm.injective
              (Prod.ext (Fin.ext hboth.1) (Fin.ext hboth.2)))
          rcases hne with h1 | h2
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul,
              ite_eq_right_iff.mpr fun h ↦ absurd h hkl]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero,
              ite_eq_right_iff.mpr fun h ↦ absurd h hkl] }

end OrthonormalJacobiBases

noncomputable section UnivariateGaussJacobi

/-- Normalized 1-D Gauss–Jacobi quadrature node in `Fin 1 → ℝ`. -/
def gaussJacobiProbNode (α β : ℝ) (M : ℕ) (m : Fin M) : Fin 1 → ℝ :=
  fun _ ↦ Polynomial.jacobiZero α β M m

/-- Unfolded definition of `gaussJacobiProbNode`. -/
theorem gaussJacobiProbNode_def (α β : ℝ) (M : ℕ) (m : Fin M) :
    gaussJacobiProbNode α β M m = fun _ ↦ Polynomial.jacobiZero α β M m := rfl

/-- Normalized 1-D Gauss–Jacobi probability quadrature weight. -/
def gaussJacobiProbWeight (α β : ℝ) (M : ℕ) (m : Fin M) : ℝ :=
  (Polynomial.jacobiNormSq α β 0)⁻¹ * Polynomial.gaussJacobiWeight α β M m

/-- Unfolded definition of `gaussJacobiProbWeight`. -/
theorem gaussJacobiProbWeight_def (α β : ℝ) (M : ℕ) (m : Fin M) : gaussJacobiProbWeight α β M m =
    (Polynomial.jacobiNormSq α β 0)⁻¹ * Polynomial.gaussJacobiWeight α β M m := rfl

/-- Strict positivity of each 1-D Gauss–Jacobi probability weight for `-1 < α`, `-1 < β`. -/
theorem gaussJacobiProbWeight_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (M : ℕ) (m : Fin M) :
    0 < gaussJacobiProbWeight α β M m :=
  mul_pos (inv_pos.mpr (Polynomial.jacobiNormSq_pos hα hβ 0))
    (Polynomial.gaussJacobiWeight_pos hα hβ M m)

/-- The normalized 1-D Gauss–Jacobi weights sum to `1` when `0 < M`. -/
theorem sum_gaussJacobiProbWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {M : ℕ} (hM : 0 < M) :
    ∑ m : Fin M, gaussJacobiProbWeight α β M m = 1 := by
  simp_rw [gaussJacobiProbWeight_def]
  rw [← Finset.mul_sum, Polynomial.sum_gaussJacobiWeight hα hβ hM,
    inv_mul_cancel₀ (Polynomial.jacobiNormSq_ne_zero hα hβ 0)]

/-- Exactness of $M$-point Gauss–Jacobi quadrature for `jacobiMeasureOne α β` on $P_\Lambda^r$. -/
theorem integral_jacobiMeasureOne_eval_eq_sum_gaussJacobi {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {K M r : ℕ} (hK : 0 < K) (hM : r * (K - 1) < 2 * M)
    {p : MvPolynomial (Fin 1) ℝ} (hp : p ∈ pcePowerSubspace (univariateIndexFinset K) r) :
    ∫ ζ, p.eval ζ ∂jacobiMeasureOne α β =
      ∑ m : Fin M, p.eval (gaussJacobiProbNode α β M m) * gaussJacobiProbWeight α β M m := by
  let u : ℝ[X] := evalToUnivariatePoly p
  have hu_deg : u.natDegree < 2 * M :=
    (natDegree_evalToUnivariatePoly_le_of_mem_pcePowerSubspace hK hp).trans_lt hM
  simp_rw [eval_eq_evalToUnivariatePoly p]
  rw [integral_jacobiMeasureOne_eq hα hβ (f := fun ζ ↦ u.eval (ζ 0))
      (u.continuous.comp (continuous_apply 0)),
    integral_jacobiMeasure_eq_of_continuousOn hα hβ u.continuous.continuousOn,
    Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt hα hβ hu_deg,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [gaussJacobiProbNode_def, gaussJacobiProbWeight_def]
  ring

/-- Degree threshold: $M \ge \lceil 3K / 2 \rceil - 1$ implies $3(K - 1) < 2M$ for $0 < K$. -/
theorem three_mul_sub_one_lt_two_mul_of_ceil {K M : ℕ} (hK : 0 < K)
    (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) : 3 * (K - 1) < 2 * M := by
  have hreal : 3 * (K : ℝ) / 2 ≤ ((M + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Int.ceil_le.mp (by omega : Int.ceil _ ≤ (M : ℤ) + 1)
  push_cast at hreal
  have hnat : 3 * K ≤ 2 * M + 2 := by exact_mod_cast (by linarith : 3 * (K : ℝ) ≤ 2 * (M : ℝ) + 2)
  omega

/-- Positive definiteness of $\mathcal{P}(\widehat{h})$ (`\eqref{eq:pmatrix}`) from positivity at
$M \ge \lceil 3K / 2 \rceil - 1$ 1-D Gauss–Jacobi nodes. -/
theorem posDef_pceMulMatrix_of_gaussJacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {K M : ℕ}
    (hK : 0 < K) (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) (h : Fin K → ℝ)
    (hhpos : ∀ m : Fin M,
      0 < ∑ k : Fin K, h k * (orthoJacobiPoly α β k.1).eval (Polynomial.jacobiZero α β M m)) :
    (pceMulMatrix (jacobiMeasureOne α β)
      (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) h).PosDef :=
  posDef_pceMulMatrix_of_polyQuadrature (isPcePolyBasis_univariateJacobi hα hβ hK) h
    (gaussJacobiProbNode α β M) (gaussJacobiProbWeight α β M) (gaussJacobiProbWeight_pos hα hβ M)
    (fun _ hp ↦ integral_jacobiMeasureOne_eval_eq_sum_gaussJacobi hα hβ hK
      (three_mul_sub_one_lt_two_mul_of_ceil hK hM) hp)
    fun m ↦ by
      simpa [pceEval_def, eval_univariateJacobiBasis, gaussJacobiProbNode_def] using hhpos m

/-- Positivity of $\widehat{h}_0 > 0$ from positivity at $M \ge \lceil 3K / 2 \rceil - 1$ nodes. -/
theorem zero_idx_pos_of_gaussJacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {K M : ℕ}
    (hK : 0 < K) (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) {h : Fin K → ℝ}
    (hhpos : ∀ m : Fin M,
      0 < ∑ k : Fin K, h k * (orthoJacobiPoly α β k.1).eval (Polynomial.jacobiZero α β M m)) :
    0 < h ⟨0, hK⟩ :=
  zero_idx_pos_of_posDef_pceMulMatrix (isPcePolyBasis_univariateJacobi hα hβ hK).eval_isPceBasis
    (posDef_pceMulMatrix_of_gaussJacobi hα hβ hK hM h hhpos)

end UnivariateGaussJacobi

noncomputable section TensorGaussJacobi

/-- 2-D tensor-product Gauss–Jacobi quadrature node in `Fin 2 → ℝ`. -/
def tensorGaussJacobiNode (α₁ β₁ α₂ β₂ : ℝ) (M₁ M₂ : ℕ) (m : Fin (M₁ * M₂)) : Fin 2 → ℝ :=
  ![Polynomial.jacobiZero α₁ β₁ M₁ (finProdFinEquiv.symm m).1,
    Polynomial.jacobiZero α₂ β₂ M₂ (finProdFinEquiv.symm m).2]

/-- Unfolded definition of `tensorGaussJacobiNode`. -/
theorem tensorGaussJacobiNode_def (α₁ β₁ α₂ β₂ : ℝ) (M₁ M₂ : ℕ) (m : Fin (M₁ * M₂)) :
    tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m =
      ![Polynomial.jacobiZero α₁ β₁ M₁ (finProdFinEquiv.symm m).1,
        Polynomial.jacobiZero α₂ β₂ M₂ (finProdFinEquiv.symm m).2] := rfl

@[simp, grind =]
theorem tensorGaussJacobiNode_zero (α₁ β₁ α₂ β₂ : ℝ) (M₁ M₂ : ℕ) (m : Fin (M₁ * M₂)) :
    tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m 0 =
      Polynomial.jacobiZero α₁ β₁ M₁ (finProdFinEquiv.symm m).1 := rfl

@[simp, grind =]
theorem tensorGaussJacobiNode_one (α₁ β₁ α₂ β₂ : ℝ) (M₁ M₂ : ℕ) (m : Fin (M₁ * M₂)) :
    tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m 1 =
      Polynomial.jacobiZero α₂ β₂ M₂ (finProdFinEquiv.symm m).2 := rfl

/-- 2-D tensor-product Gauss–Jacobi probability quadrature weight. -/
def tensorGaussJacobiWeight (α₁ β₁ α₂ β₂ : ℝ) (M₁ M₂ : ℕ) (m : Fin (M₁ * M₂)) : ℝ :=
  gaussJacobiProbWeight α₁ β₁ M₁ (finProdFinEquiv.symm m).1 *
    gaussJacobiProbWeight α₂ β₂ M₂ (finProdFinEquiv.symm m).2

/-- Unfolded definition of `tensorGaussJacobiWeight`. -/
theorem tensorGaussJacobiWeight_def (α₁ β₁ α₂ β₂ : ℝ) (M₁ M₂ : ℕ) (m : Fin (M₁ * M₂)) :
    tensorGaussJacobiWeight α₁ β₁ α₂ β₂ M₁ M₂ m =
      gaussJacobiProbWeight α₁ β₁ M₁ (finProdFinEquiv.symm m).1 *
        gaussJacobiProbWeight α₂ β₂ M₂ (finProdFinEquiv.symm m).2 := rfl

/-- Strict positivity of every 2-D tensor-product Gauss–Jacobi weight. -/
theorem tensorGaussJacobiWeight_pos {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁)
    (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) (M₁ M₂ : ℕ) (m : Fin (M₁ * M₂)) :
    0 < tensorGaussJacobiWeight α₁ β₁ α₂ β₂ M₁ M₂ m :=
  mul_pos (gaussJacobiProbWeight_pos hα₁ hβ₁ M₁ _) (gaussJacobiProbWeight_pos hα₂ hβ₂ M₂ _)

/-- The 2-D tensor-product Gauss–Jacobi weights sum to `1` when `0 < M₁` and `0 < M₂`. -/
theorem sum_tensorGaussJacobiWeight {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁)
    (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    ∑ m : Fin (M₁ * M₂), tensorGaussJacobiWeight α₁ β₁ α₂ β₂ M₁ M₂ m = 1 := by
  simp_rw [tensorGaussJacobiWeight_def]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun idx : Fin M₁ × Fin M₂ ↦
    gaussJacobiProbWeight α₁ β₁ M₁ idx.1 * gaussJacobiProbWeight α₂ β₂ M₂ idx.2) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_gaussJacobiProbWeight hα₂ hβ₂ hM₂, mul_one,
    sum_gaussJacobiProbWeight hα₁ hβ₁ hM₁]

private lemma integral_jacobiMeasure_pow_eq_sum {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {M a : ℕ} (ha : a < 2 * M) : ∫ x, x ^ a ∂jacobiMeasure α β =
      ∑ m : Fin M, (Polynomial.jacobiZero α β M m) ^ a * gaussJacobiProbWeight α β M m := by
  rw [integral_jacobiMeasure_eq_of_continuousOn hα hβ (continuous_pow a).continuousOn]
  have hq := Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt hα hβ
    (by simpa [Polynomial.natDegree_X_pow] using ha : (Polynomial.X ^ a : ℝ[X]).natDegree < 2 * M)
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hq
  rw [hq, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [gaussJacobiProbWeight_def]; ring

private noncomputable def tensorDegSub (d₁ d₂ : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  Submodule.span ℝ { m | ∃ a ≤ d₁, ∃ b ≤ d₂, m = pceMonomial ![a, b] }

private lemma pceSubspace_tensor_le_tensorDegSub {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    pceSubspace (tensorIndexFinset K₁ K₂) ≤ tensorDegSub (K₁ - 1) (K₂ - 1) := by
  rw [pceSubspace_def, Submodule.span_le]; rintro _ ⟨ν, rfl⟩
  have hν := mem_tensorIndexFinset_iff.mp ν.2; dsimp only
  rw [show pceMonomial ν.1 = pceMonomial ![ν.1 0, ν.1 1] from by
    congr 1; ext i; fin_cases i <;> rfl]
  exact Submodule.subset_span ⟨ν.1 0, by omega, ν.1 1, by omega, rfl⟩

private lemma mul_mem_tensorDegSub {a₁ b₁ a₂ b₂ : ℕ} {x y : MvPolynomial (Fin 2) ℝ}
    (hx : x ∈ tensorDegSub a₁ b₁) (hy : y ∈ tensorDegSub a₂ b₂) :
    x * y ∈ tensorDegSub (a₁ + a₂) (b₁ + b₂) := by
  rw [tensorDegSub] at hx hy ⊢
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by simpa only [add_mul] using Submodule.add_mem _ hu hv)
    (fun c _ _ hu ↦ by simpa only [smul_mul_assoc] using Submodule.smul_mem _ c hu) hx
  rintro _ ⟨i₁, hi₁, j₁, hj₁, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by simpa only [mul_add] using Submodule.add_mem _ hu hv)
    (fun c _ _ hu ↦ by simpa only [mul_smul_comm] using Submodule.smul_mem _ c hu) hy
  rintro _ ⟨i₂, hi₂, j₂, hj₂, rfl⟩
  rw [pceMonomial_def, pceMonomial_def, MvPolynomial.monomial_mul_monomial, one_mul,
    show Finsupp.equivFunOnFinite.symm ![i₁, j₁] + Finsupp.equivFunOnFinite.symm ![i₂, j₂] =
      Finsupp.equivFunOnFinite.symm ![i₁ + i₂, j₁ + j₂] from by ext k; fin_cases k <;> simp,
    ← pceMonomial_def]
  exact Submodule.subset_span ⟨i₁ + i₂, by omega, j₁ + j₂, by omega, rfl⟩

private lemma pcePowerSubspace_tensor_le_tensorDegSub {K₁ K₂ r : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    pcePowerSubspace (tensorIndexFinset K₁ K₂) r ≤ tensorDegSub (r * (K₁ - 1)) (r * (K₂ - 1)) := by
  rw [pcePowerSubspace_def, Submodule.span_le]; rintro _ ⟨q, hq, rfl⟩
  induction r with
  | zero =>
    simp only [Fin.prod_univ_zero, zero_mul]
    rw [show (1 : MvPolynomial (Fin 2) ℝ) = pceMonomial ![0, 0] from by
      rw [show ![0, 0] = (0 : Fin 2 → ℕ) from funext fun i ↦ by fin_cases i <;> rfl,
        pceMonomial_zero]]
    exact Submodule.subset_span ⟨0, le_rfl, 0, le_rfl, rfl⟩
  | succ n ih =>
    rw [Fin.prod_univ_succ, Nat.succ_mul, Nat.succ_mul, add_comm (n * _), add_comm (n * _)]
    exact mul_mem_tensorDegSub (pceSubspace_tensor_le_tensorDegSub hK₁ hK₂ (hq 0))
      (ih (fun j ↦ q j.succ) (fun j ↦ hq j.succ))

/-- Exactness of `(M₁ × M₂)`-point tensor Gauss–Jacobi quadrature on $P_\Lambda^r$. -/
theorem integral_tensorBetaMeasure_eval_eq_sum_tensorGaussJacobi {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂)
    {K₁ K₂ M₁ M₂ r : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hM₁ : r * (K₁ - 1) < 2 * M₁) (hM₂ : r * (K₂ - 1) < 2 * M₂)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ pcePowerSubspace (tensorIndexFinset K₁ K₂) r) :
    ∫ ζ, p.eval ζ ∂tensorBetaMeasure α₁ β₁ α₂ β₂ = ∑ m : Fin (M₁ * M₂),
      p.eval (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m) *
        tensorGaussJacobiWeight α₁ β₁ α₂ β₂ M₁ M₂ m := by
  have hp_deg := pcePowerSubspace_tensor_le_tensorDegSub hK₁ hK₂ hp; rw [tensorDegSub] at hp_deg
  refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ ?_) (fun c u _ hu ↦ ?_) hp_deg
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    simp_rw [show ∀ ζ : Fin 2 → ℝ, (pceMonomial ![a, b]).eval ζ = (ζ 0) ^ a * (ζ 1) ^ b from
      fun ζ ↦ by simp [eval_pceMonomial, Fin.prod_univ_two]]
    rw [integral_tensorBetaMeasure_prod hα₁ hβ₁ hα₂ hβ₂ (fun x ↦ x ^ a) (fun y ↦ y ^ b),
      integral_jacobiMeasure_pow_eq_sum hα₁ hβ₁ (ha.trans_lt hM₁),
      integral_jacobiMeasure_pow_eq_sum hα₂ hβ₂ (hb.trans_lt hM₂),
      Fintype.sum_equiv finProdFinEquiv.symm _ (fun idx : Fin M₁ × Fin M₂ ↦
        ((Polynomial.jacobiZero α₁ β₁ M₁ idx.1) ^ a * (Polynomial.jacobiZero α₂ β₂ M₂ idx.2) ^ b) *
        (gaussJacobiProbWeight α₁ β₁ M₁ idx.1 * gaussJacobiProbWeight α₂ β₂ M₂ idx.2))
        (fun m ↦ by simp [tensorGaussJacobiWeight_def]),
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_; ring
  · simp_rw [MvPolynomial.eval_add, add_mul, Finset.sum_add_distrib]
    rw [integral_add
      (integrable_of_continuous_tensorBetaMeasure hα₁ hβ₁ hα₂ hβ₂ (continuous_mvPolynomial_eval u))
      (integrable_of_continuous_tensorBetaMeasure hα₁ hβ₁ hα₂ hβ₂ (continuous_mvPolynomial_eval v)),
      hu, hv]
  · simp_rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      integral_const_mul, mul_assoc, ← Finset.mul_sum, hu]

/-- Positive definiteness of $\mathcal{P}(\widehat{h})$ from positivity at `(M₁ × M₂)` tensor
Gauss–Jacobi nodes with $M_i \ge \lceil 3K_i / 2 \rceil - 1$. -/
theorem posDef_pceMulMatrix_of_tensorGaussJacobi {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂)
    {K₁ K₂ M₁ M₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hM₁ : Int.ceil (3 * (K₁ : ℝ) / 2) - 1 ≤ (M₁ : ℤ))
    (hM₂ : Int.ceil (3 * (K₂ : ℝ) / 2) - 1 ≤ (M₂ : ℤ)) (h : Fin (K₁ * K₂) → ℝ)
    (hhpos : ∀ m : Fin (M₁ * M₂),
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) h
        (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m)) :
    (pceMulMatrix (tensorBetaMeasure α₁ β₁ α₂ β₂)
      (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) h).PosDef :=
  posDef_pceMulMatrix_of_polyQuadrature (isPcePolyBasis_tensorJacobi hα₁ hβ₁ hα₂ hβ₂ hK₁ hK₂) h
    (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂) (tensorGaussJacobiWeight α₁ β₁ α₂ β₂ M₁ M₂)
    (tensorGaussJacobiWeight_pos hα₁ hβ₁ hα₂ hβ₂ M₁ M₂)
    (fun _ hp ↦ integral_tensorBetaMeasure_eval_eq_sum_tensorGaussJacobi hα₁ hβ₁ hα₂ hβ₂ hK₁ hK₂
      (three_mul_sub_one_lt_two_mul_of_ceil hK₁ hM₁)
      (three_mul_sub_one_lt_two_mul_of_ceil hK₂ hM₂) hp) hhpos

/-- Positivity of $\widehat{h}_0 > 0$ from positivity at `(M₁ × M₂)` tensor Gauss–Jacobi nodes. -/
theorem zero_idx_pos_of_tensorGaussJacobi {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂)
    {K₁ K₂ M₁ M₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hM₁ : Int.ceil (3 * (K₁ : ℝ) / 2) - 1 ≤ (M₁ : ℤ))
    (hM₂ : Int.ceil (3 * (K₂ : ℝ) / 2) - 1 ≤ (M₂ : ℤ)) {h : Fin (K₁ * K₂) → ℝ}
    (hhpos : ∀ m : Fin (M₁ * M₂),
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ k).eval ζ) h
        (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m)) :
    0 < h ⟨0, mul_pos hK₁ hK₂⟩ :=
  zero_idx_pos_of_posDef_pceMulMatrix
    (isPcePolyBasis_tensorJacobi hα₁ hβ₁ hα₂ hβ₂ hK₁ hK₂).eval_isPceBasis
    (posDef_pceMulMatrix_of_tensorGaussJacobi hα₁ hβ₁ hα₂ hβ₂ hK₁ hK₂ hM₁ hM₂ h hhpos)

/-- Specialization to the $4 \times 4$ tensor PCE space (`\eqref{eq:index1}`, $K = 16$)
with $5 \times 5 = 25$ tensor Gauss–Jacobi quadrature points (`5 ≥ ⌈3·4/2⌉ - 1`). -/
theorem posDef_pceMulMatrix_tensor_four_five {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁) (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) (h : Fin 16 → ℝ)
    (hhpos : ∀ m : Fin 25,
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ (K₁ := 4) (K₂ := 4) k).eval ζ) h
        (tensorGaussJacobiNode α₁ β₁ α₂ β₂ 5 5 m)) :
    (pceMulMatrix (tensorBetaMeasure α₁ β₁ α₂ β₂)
      (fun k ζ ↦ (tensorJacobiBasis α₁ β₁ α₂ β₂ (K₁ := 4) (K₂ := 4) k).eval ζ) h).PosDef :=
  posDef_pceMulMatrix_of_tensorGaussJacobi hα₁ hβ₁ hα₂ hβ₂ (K₁ := 4) (K₂ := 4) (M₁ := 5) (M₂ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h hhpos

/-- Paper Section 5 Example 3: `(1, 3)` Beta × `U(-1, 1)`, $K = 16$, $25$ nodes. -/
theorem posDef_pceMulMatrix_ex3_beta_uniform (h : Fin 16 → ℝ) (hhpos : ∀ m : Fin 25,
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h
        (tensorGaussJacobiNode 1 3 0 0 5 5 m)) :
    (pceMulMatrix (tensorBetaMeasure 1 3 0 0)
      (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h).PosDef :=
  posDef_pceMulMatrix_tensor_four_five
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h hhpos

/-- Paper Section 5 Example 4: `U(-1, 1)` × `(1, 3)` Beta, $K = 16$, $25$ nodes. -/
theorem posDef_pceMulMatrix_ex4_uniform_beta (h : Fin 16 → ℝ) (hhpos : ∀ m : Fin 25,
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis 0 0 1 3 (K₁ := 4) (K₂ := 4) k).eval ζ) h
        (tensorGaussJacobiNode 0 0 1 3 5 5 m)) :
    (pceMulMatrix (tensorBetaMeasure 0 0 1 3)
      (fun k ζ ↦ (tensorJacobiBasis 0 0 1 3 (K₁ := 4) (K₂ := 4) k).eval ζ) h).PosDef :=
  posDef_pceMulMatrix_tensor_four_five
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h hhpos

/-- Paper Section 5 Example 5: `(3, 1)` Beta × `U(-1, 1)`, $K = 16$, $25$ nodes. -/
theorem posDef_pceMulMatrix_ex5_beta_uniform (h : Fin 16 → ℝ) (hhpos : ∀ m : Fin 25,
      0 < pceEval (fun k ζ ↦ (tensorJacobiBasis 3 1 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h
        (tensorGaussJacobiNode 3 1 0 0 5 5 m)) :
    (pceMulMatrix (tensorBetaMeasure 3 1 0 0)
      (fun k ζ ↦ (tensorJacobiBasis 3 1 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h).PosDef :=
  posDef_pceMulMatrix_tensor_four_five
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h hhpos

end TensorGaussJacobi

noncomputable section Witnesses

/-- Non-vacuity witness for `posDef_pceMulMatrix_ex3_beta_uniform` with `h = Pi.single 0 1`. -/
theorem posDef_pceMulMatrix_ex3_witness : (pceMulMatrix (tensorBetaMeasure 1 3 0 0)
    (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ)
    (Pi.single 0 1)).PosDef := by
  refine posDef_pceMulMatrix_ex3_beta_uniform (Pi.single 0 1) fun m ↦ ?_
  have hbasis := (isPcePolyBasis_tensorJacobi (α₁ := 1) (β₁ := 3) (α₂ := 0) (β₂ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (K₁ := 4) (K₂ := 4)
    (by norm_num) (by norm_num)).eval_isPceBasis
  have hz : zeroIdx hbasis = (0 : Fin 16) := rfl; rw [← hz, pceEval_single_zero hbasis]; norm_num

/-- Non-vacuity witness for 1-D Gauss–Jacobi positivity (`(0, 0)`, `K = 2, M = 2`,
`h = ![2, 1/2]`). -/
theorem posDef_pceMulMatrix_legendre_two_witness : (pceMulMatrix (jacobiMeasureOne 0 0)
    (fun k ζ ↦ (univariateJacobiBasis 0 0 2 k).eval ζ) ![2, 1 / 2]).PosDef := by
  refine posDef_pceMulMatrix_of_gaussJacobi (α := 0) (β := 0) (by norm_num) (by norm_num)
    (K := 2) (M := 2) (by norm_num) (by norm_num) ![2, 1 / 2] fun m ↦ ?_
  have hx : Polynomial.jacobiZero 0 0 2 m ∈ Set.Ioo (-1 : ℝ) 1 :=
    Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num) 2 m
  have hp0 : (orthoJacobiPoly 0 0 0).eval (Polynomial.jacobiZero 0 0 2 m) = 1 := by
    simp [orthoJacobiPoly_zero (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0)]
  have hp1 : (orthoJacobiPoly 0 0 1).eval (Polynomial.jacobiZero 0 0 2 m) =
      Real.sqrt 3 * Polynomial.jacobiZero 0 0 2 m := by
    rw [orthoJacobiPoly_def, Polynomial.jacobiNormSq_zero_zero 0,
      Polynomial.jacobiNormSq_zero_zero 1, Polynomial.jacobiPoly_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
    norm_num
  have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hp0, hp1, mul_one]
  nlinarith [hx.1, hx.2, hsq, Real.sqrt_nonneg 3]

/-- Sharpness witness for `three_mul_sub_one_lt_two_mul_of_ceil`: `K = 3, M = 3` vs `M = 4`. -/
theorem not_three_mul_sub_one_lt_two_mul_three_three :
    ¬ (3 * (3 - 1) < 2 * 3) ∧ 3 * (3 - 1) < 2 * 4 := by norm_num

end Witnesses

end Papers.arxiv_2104_11268
