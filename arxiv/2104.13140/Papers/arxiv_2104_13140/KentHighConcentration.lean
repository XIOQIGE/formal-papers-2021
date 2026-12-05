module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanti V. Mardia, Stuart Barber, Philippa M.
   Burdett, John T. Kent, Thomas Hamelryck, "Mixture models for spherical data with applications
   to protein bioinformatics", arXiv:2104.13140, https://arxiv.org/abs/2104.13140. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13140.KentDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# High-Concentration Bivariate Normal Approximation to the Kent Distribution

Formalization of the high-concentration asymptotic regime for the Kent distribution from Mardia,
Barber, Burdett, Kent, and Hamelryck (*Mixture models for spherical data with applications to
protein bioinformatics*, `arXiv:2104.13140`, §2.2, Eq. (6)).

When `x ~ Kent(κ, β, Γ)` and `y = Γᵀ x ~ Kent(κ, β, I)`, as `κ → ∞` with `β / κ → d` and
`0 ≤ d < 1 / 2`, the standardized tangential coordinates `(y₁*, y₂*) = (√κ y₁, √κ y₂)` converge
in distribution to independent centered normal random variables
`y₁* ~ N(0, (1 - 2 d)⁻¹)` and `y₂* ~ N(0, (1 + 2 d)⁻¹)`.

## Main declarations

* `Papers.arxiv_2104_13140.bivariateNormalLimitingPDF`: product bivariate normal density of
  `N(0, (1 - 2 d)⁻¹) ⊗ N(0, (1 + 2 d)⁻¹)` (`bivariateNormalLimitingPDF_eq`,
  `integral_bivariateNormalLimitingPDF_eq_one`,
  `integral_prod_gaussianReal_eq_integral_bivariateNormalLimitingPDF`).
* `Papers.arxiv_2104_13140.kentTangentKernel`: standardized northern-hemisphere Kent kernel in
  tangent-plane coordinates `(u₁, u₂) = (√κ y₁, √κ y₂)` and its pointwise limit
  `tendsto_kentTangentKernel`.
* `Papers.arxiv_2104_13140.tendsto_kentNormConst_high_concentration`: asymptotic scaling
  `(κ * exp (-κ)) / (2 * π) * c(κ, β) → ((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ))`.
* `Papers.arxiv_2104_13140.tendsto_kentPDF_standardized`: standardized northern-hemisphere Kent
  pushforward density `(κ * √(1 - (u₁² + u₂²) / κ))⁻¹ * kentPDF κ β 1 (y_κ(u))` convergence to
  `bivariateNormalLimitingPDF d u`.
* `Papers.arxiv_2104_13140.tendsto_integral_kentMeasure_standardized`: weak convergence of
  `(√κ (Γᵀ x)₁, √κ (Γᵀ x)₂)` under `x ~ Kent(κ, β, Γ)` to the independent bivariate normal law
  `ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 - 2 * d)⁻¹)`
  `×ₘ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 + 2 * d)⁻¹)` (Eq. (6)).

## Source correspondence

* `d23-for-arxiv.tex`, §2.2 (Eq. (6), lines 347–368):
  `bivariateNormalLimitingPDF`, `kentTangentKernel`, `tendsto_kentNormConst_high_concentration`,
  `tendsto_kentPDF_standardized`, `tendsto_integral_kentMeasure_standardized`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal Matrix

@[expose] public section

namespace Papers.arxiv_2104_13140

/-- Product bivariate normal probability density function for independent coordinates
`y₁* ~ N(0, (1 - 2 d)⁻¹)` and `y₂* ~ N(0, (1 + 2 d)⁻¹)` (`§2.2`, Eq. (6)). -/
noncomputable def bivariateNormalLimitingPDF (d : ℝ) (u : ℝ × ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (1 - 2 * d)⁻¹) u.1 *
    ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (1 + 2 * d)⁻¹) u.2

/-- Definitional unfolding of `bivariateNormalLimitingPDF`. -/
theorem bivariateNormalLimitingPDF_def (d : ℝ) (u : ℝ × ℝ) :
    bivariateNormalLimitingPDF d u =
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (1 - 2 * d)⁻¹) u.1 *
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (1 + 2 * d)⁻¹) u.2 := rfl

/-- Explicit exponential form of `bivariateNormalLimitingPDF` for `0 ≤ d < 1 / 2`:
`√((1 - 2 d) (1 + 2 d)) / (2 π) * exp (-((1 - 2 d) u₁² + (1 + 2 d) u₂²) / 2)`. -/
theorem bivariateNormalLimitingPDF_eq {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (u : ℝ × ℝ) :
    bivariateNormalLimitingPDF d u =
      Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) / (2 * Real.pi) *
        Real.exp (-((1 - 2 * d) * u.1 ^ 2 + (1 + 2 * d) * u.2 ^ 2) / 2) := by
  have hm : 0 < 1 - 2 * d := by linarith
  have hp : 0 < 1 + 2 * d := by linarith
  rw [bivariateNormalLimitingPDF_def,
    ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal _ (inv_nonneg.mpr hm.le),
    Real.coe_toNNReal _ (inv_nonneg.mpr hp.le)]
  have hsq1 : (Real.sqrt (2 * Real.pi * (1 - 2 * d)⁻¹))⁻¹ =
      Real.sqrt (1 - 2 * d) / Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
  have hsq2 : (Real.sqrt (2 * Real.pi * (1 + 2 * d)⁻¹))⁻¹ =
      Real.sqrt (1 + 2 * d) / Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
  rw [hsq1, hsq2]
  have hpi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hexp1 : -(u.1 ^ 2) / (2 * (1 - 2 * d)⁻¹) = -((1 - 2 * d) * u.1 ^ 2) / 2 := by
    field_simp [hm.ne']
  have hexp2 : -(u.2 ^ 2) / (2 * (1 + 2 * d)⁻¹) = -((1 + 2 * d) * u.2 ^ 2) / 2 := by
    field_simp [hp.ne']
  rw [hexp1, hexp2]
  calc (Real.sqrt (1 - 2 * d) / Real.sqrt (2 * Real.pi) *
        Real.exp (-((1 - 2 * d) * u.1 ^ 2) / 2)) *
        (Real.sqrt (1 + 2 * d) / Real.sqrt (2 * Real.pi) *
          Real.exp (-((1 + 2 * d) * u.2 ^ 2) / 2))
      = (Real.sqrt (1 - 2 * d) * Real.sqrt (1 + 2 * d)) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
          (Real.exp (-((1 - 2 * d) * u.1 ^ 2) / 2) *
            Real.exp (-((1 + 2 * d) * u.2 ^ 2) / 2)) := by ring
    _ = Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) / (2 * Real.pi) *
          Real.exp (-((1 - 2 * d) * u.1 ^ 2 + (1 + 2 * d) * u.2 ^ 2) / 2) := by
        rw [← Real.sqrt_mul hm.le, hpi, ← Real.exp_add]
        congr 2
        ring

/-- Positivity of `bivariateNormalLimitingPDF` for `0 ≤ d < 1 / 2`. -/
theorem bivariateNormalLimitingPDF_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (u : ℝ × ℝ) :
    0 < bivariateNormalLimitingPDF d u := by
  rw [bivariateNormalLimitingPDF_eq hd0 hd1]
  have hm : 0 < 1 - 2 * d := by linarith
  have hp : 0 < 1 + 2 * d := by linarith
  positivity

/-- Total integral of `bivariateNormalLimitingPDF` over `ℝ × ℝ` equals `1`. -/
theorem integral_bivariateNormalLimitingPDF_eq_one {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) :
    ∫ u : ℝ × ℝ, bivariateNormalLimitingPDF d u = 1 := by
  have hm : 0 < 1 - 2 * d := by linarith
  have hp : 0 < 1 + 2 * d := by linarith
  have hv1 : Real.toNNReal (1 - 2 * d)⁻¹ ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact inv_pos.mpr hm
  have hv2 : Real.toNNReal (1 + 2 * d)⁻¹ ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact inv_pos.mpr hp
  simp only [bivariateNormalLimitingPDF_def]
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv1,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv2, mul_one]

/-- Integrability of `bivariateNormalLimitingPDF d` on `ℝ × ℝ`. -/
theorem integrable_bivariateNormalLimitingPDF (d : ℝ) :
    Integrable (bivariateNormalLimitingPDF d) := by
  rw [Measure.volume_eq_prod]
  have hmul : Integrable (fun u : ℝ × ℝ ↦
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (1 - 2 * d)⁻¹) u.1 *
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (1 + 2 * d)⁻¹) u.2)
      (volume.prod volume) :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 (Real.toNNReal (1 - 2 * d)⁻¹)).mul_prod
      (ProbabilityTheory.integrable_gaussianPDFReal 0 (Real.toNNReal (1 + 2 * d)⁻¹))
  exact hmul.congr (ae_of_all _ fun u ↦ (bivariateNormalLimitingPDF_def d u).symm)

/-- Expectation of an integrable function `g : ℝ × ℝ → ℝ` under the independent product Gaussian
law `N(0, (1 - 2 d)⁻¹) ⊗ N(0, (1 + 2 d)⁻¹)` equals `∫ u, bivariateNormalLimitingPDF d u * g u`. -/
theorem integral_prod_gaussianReal_eq_integral_bivariateNormalLimitingPDF
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) {g : ℝ × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ C : ℝ, ∀ u : ℝ × ℝ, |g u| ≤ C) :
    ∫ u : ℝ × ℝ, g u ∂((ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 - 2 * d)⁻¹)).prod
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 + 2 * d)⁻¹))) =
      ∫ u : ℝ × ℝ, bivariateNormalLimitingPDF d u * g u := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hm : 0 < 1 - 2 * d := by linarith
  have hp : 0 < 1 + 2 * d := by linarith
  have hv1 : Real.toNNReal (1 - 2 * d)⁻¹ ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact inv_pos.mpr hm
  have hv2 : Real.toNNReal (1 + 2 * d)⁻¹ ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact inv_pos.mpr hp
  have hint_prod : Integrable g
      ((ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 - 2 * d)⁻¹)).prod
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 + 2 * d)⁻¹))) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable C (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]; exact hC u)
  rw [MeasureTheory.integral_prod g hint_prod]
  simp_rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv2,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv1, smul_eq_mul]
  have hint_leb : Integrable (fun u : ℝ × ℝ ↦ bivariateNormalLimitingPDF d u * g u) := by
    have hpdf_cont : Continuous (bivariateNormalLimitingPDF d) := by
      rw [funext (bivariateNormalLimitingPDF_eq hd0 hd1)]
      fun_prop
    refine ((integrable_bivariateNormalLimitingPDF d).const_mul C).mono'
      (hpdf_cont.mul hg_cont).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (bivariateNormalLimitingPDF_pos hd0 hd1 u), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC u) (bivariateNormalLimitingPDF_pos hd0 hd1 u).le
  rw [Measure.volume_eq_prod] at hint_leb ⊢
  rw [MeasureTheory.integral_prod _ hint_leb]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  simp only [bivariateNormalLimitingPDF_def]
  have hrw : (fun y : ℝ ↦
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (1 - 2 * d)⁻¹) x *
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (1 + 2 * d)⁻¹) y * g (x, y)) =
      fun y : ℝ ↦
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (1 - 2 * d)⁻¹) x *
          (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (1 + 2 * d)⁻¹) y * g (x, y)) :=
    funext fun y ↦ mul_assoc _ _ _
  simp_rw [hrw]
  exact (MeasureTheory.integral_const_mul _ _).symm

/-- Standardized northern-hemisphere Kent kernel in tangent-plane coordinates
`(u₁, u₂) = (√κ y₁, √κ y₂)` for `0 < κ` and `u₁² + u₂² < κ` (`§2.2`). -/
noncomputable def kentTangentKernel (κ β : ℝ) (u : ℝ × ℝ) : ℝ :=
  if 0 < κ ∧ u.1 ^ 2 + u.2 ^ 2 < κ then
    (Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ))⁻¹ *
      Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ) + 1) +
        (β / κ) * (u.1 ^ 2 - u.2 ^ 2))
  else 0

/-- Definitional unfolding of `kentTangentKernel`. -/
theorem kentTangentKernel_def (κ β : ℝ) (u : ℝ × ℝ) :
    kentTangentKernel κ β u =
      if 0 < κ ∧ u.1 ^ 2 + u.2 ^ 2 < κ then
        (Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ))⁻¹ *
          Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ) + 1) +
            (β / κ) * (u.1 ^ 2 - u.2 ^ 2))
      else 0 := rfl

/-- Exact algebraic relation between `kentTangentKernel κ β u` and `kentKernel κ β 1 y` at the
northern-hemisphere point `y = (u₁ / √κ, u₂ / √κ, √(1 - (u₁² + u₂²) / κ))`. -/
theorem kentTangentKernel_eq_kentKernel {κ β : ℝ} (hκ : 0 < κ) {u : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 < κ) :
    kentTangentKernel κ β u =
      (Real.exp (-κ) / Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ)) *
        kentKernel κ β 1
          (WithLp.toLp 2 ![u.1 / Real.sqrt κ, u.2 / Real.sqrt κ,
            Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ)]) := by
  rw [kentTangentKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hκ, hu⟩ h, kentKernel_def]
  have hd0 : (1 : Matrix (Fin 3) (Fin 3) ℝ).col 0 ⬝ᵥ
      ![u.1 / Real.sqrt κ, u.2 / Real.sqrt κ,
        Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ)] = u.1 / Real.sqrt κ := by
    simp [Matrix.col_apply, dotProduct, Fin.sum_univ_three]
  have hd1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).col 1 ⬝ᵥ
      ![u.1 / Real.sqrt κ, u.2 / Real.sqrt κ,
        Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ)] = u.2 / Real.sqrt κ := by
    simp [Matrix.col_apply, dotProduct, Fin.sum_univ_three]
  have hd2 : (1 : Matrix (Fin 3) (Fin 3) ℝ).col 2 ⬝ᵥ
      ![u.1 / Real.sqrt κ, u.2 / Real.sqrt κ,
        Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ)] =
      Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ) := by
    simp [Matrix.col_apply, dotProduct, Fin.sum_univ_three]
  rw [hd0, hd1, hd2]
  have h1r : 0 < 1 - (u.1 ^ 2 + u.2 ^ 2) / κ := sub_pos.mpr ((div_lt_one hκ).mpr hu)
  set s := Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ)
  have hs_sq : s ^ 2 = 1 - (u.1 ^ 2 + u.2 ^ 2) / κ := Real.sq_sqrt h1r.le
  have hs1 : s + 1 ≠ 0 := by linarith [Real.sqrt_pos.mpr h1r]
  have hsqκ : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have halg1 : -(u.1 ^ 2 + u.2 ^ 2) / (s + 1) = κ * (s - 1) := by
    rw [div_eq_iff hs1]
    calc -(u.1 ^ 2 + u.2 ^ 2)
        = -κ * (1 - (1 - (u.1 ^ 2 + u.2 ^ 2) / κ)) := by field_simp [hκ.ne']; ring
      _ = -κ * (1 - s ^ 2) := by rw [hs_sq]
      _ = κ * (s - 1) * (s + 1) := by ring
  have halg2 : (β / κ) * (u.1 ^ 2 - u.2 ^ 2) =
      β * ((u.1 / Real.sqrt κ) ^ 2 - (u.2 / Real.sqrt κ) ^ 2) := by
    rw [div_pow, div_pow, hsqκ]
    field_simp [hκ.ne']
  have hdiv : Real.exp (-κ) / s = s⁻¹ * Real.exp (-κ) := by
    rw [div_eq_mul_inv, mul_comm]
  rw [halg1, halg2, hdiv, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Pointwise convergence of `kentTangentKernel (κ i) (β i) u` as `κ i → ∞` and
`β i / κ i → d` (`§2.2`). -/
theorem tendsto_kentTangentKernel {ι : Type*} {l : Filter ι}
    {κ β : ι → ℝ} {d : ℝ}
    (hκ : Tendsto κ l atTop)
    (hβ : Tendsto (fun i ↦ β i / κ i) l (𝓝 d))
    (u : ℝ × ℝ) :
    Tendsto (fun i ↦ kentTangentKernel (κ i) (β i) u) l
      (𝓝 (Real.exp (-((1 - 2 * d) * u.1 ^ 2 + (1 + 2 * d) * u.2 ^ 2) / 2))) := by
  have hr : Tendsto (fun i ↦ (u.1 ^ 2 + u.2 ^ 2) / κ i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hκ
  have h1r : Tendsto (fun i ↦ 1 - (u.1 ^ 2 + u.2 ^ 2) / κ i) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hr
  have hsqrt : Tendsto (fun i ↦ Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ i)) l (𝓝 1) := by
    simpa only [Real.sqrt_one] using h1r.sqrt
  have hinv : Tendsto (fun i ↦ (Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ i))⁻¹) l (𝓝 1) := by
    simpa using hsqrt.inv₀ one_ne_zero
  have hden : Tendsto (fun i ↦ Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ i) + 1) l (𝓝 2) := by
    have h := hsqrt.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [one_add_one_eq_two] using h
  have hexp_arg : Tendsto (fun i ↦
      -(u.1 ^ 2 + u.2 ^ 2) / (Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ i) + 1) +
        (β i / κ i) * (u.1 ^ 2 - u.2 ^ 2)) l
      (𝓝 (-((1 - 2 * d) * u.1 ^ 2 + (1 + 2 * d) * u.2 ^ 2) / 2)) := by
    have hlim : -(u.1 ^ 2 + u.2 ^ 2) / 2 + d * (u.1 ^ 2 - u.2 ^ 2) =
        -((1 - 2 * d) * u.1 ^ 2 + (1 + 2 * d) * u.2 ^ 2) / 2 := by ring
    rw [← hlim]
    exact (tendsto_const_nhds.div hden two_ne_zero).add (hβ.mul tendsto_const_nhds)
  have hprod : Tendsto (fun i ↦
      (Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ i))⁻¹ *
        Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ i) + 1) +
          (β i / κ i) * (u.1 ^ 2 - u.2 ^ 2))) l
      (𝓝 (Real.exp (-((1 - 2 * d) * u.1 ^ 2 + (1 + 2 * d) * u.2 ^ 2) / 2))) := by
    simpa using hinv.mul (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg)
  refine hprod.congr' ?_
  have hev : ∀ᶠ i in l, u.1 ^ 2 + u.2 ^ 2 < κ i :=
    (tendsto_atTop.mp hκ) (u.1 ^ 2 + u.2 ^ 2 + 1) |>.mono fun i hi ↦ by linarith
  exact hev.mono fun i hi ↦ by
    have hpos : 0 < κ i := lt_of_le_of_lt (by positivity) hi
    exact (kentTangentKernel_def (κ i) (β i) u).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpos, hi⟩ h) |>.symm

private lemma integrableOn_Ioi_r_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-a * r ^ 2)) (Ioi 0) := by
  refine integrable_of_isBigO_exp_neg ha (by fun_prop) ?_
  have h1 : (fun r : ℝ ↦ r * Real.exp (-a * r ^ 2)) =O[atTop]
      (fun r : ℝ ↦ Real.exp (a * r) * Real.exp (-a * r ^ 2)) := by
    have hr : (fun r : ℝ ↦ r) =O[atTop] (fun r : ℝ ↦ Real.exp (a * r)) := by
      have hpow : (fun r : ℝ ↦ r ^ 1) =o[atTop] (fun r : ℝ ↦ Real.exp (a * r)) :=
        isLittleO_pow_exp_pos_mul_atTop 1 ha
      simpa using hpow.isBigO
    exact hr.mul (Asymptotics.isBigO_refl _ atTop)
  refine h1.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
    abs_of_pos (Real.exp_pos _), one_mul, ← Real.exp_add, Real.exp_le_exp]
  have hr2 : 2 ≤ r ^ 2 - 2 * r := by
    have : r ^ 2 - 2 * r = (r - 1) ^ 2 - 1 := by ring
    nlinarith
  nlinarith

private lemma integral_polar_bivariateNormalLimitingPDF
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) {g : ℝ × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ C : ℝ, ∀ u : ℝ × ℝ, |g u| ≤ C) :
    ∫ r in Ioi (0 : ℝ), ∫ χ in (0 : ℝ)..(2 * Real.pi),
      r * bivariateNormalLimitingPDF d (r * Real.sin χ, r * Real.cos χ) *
        g (r * Real.sin χ, r * Real.cos χ) =
      ∫ u : ℝ × ℝ, bivariateNormalLimitingPDF d u * g u := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hC_nn : 0 ≤ C := (abs_nonneg (g (0, 0))).trans (hC (0, 0))
  let F : ℝ × ℝ → ℝ := fun u ↦ bivariateNormalLimitingPDF d u * g u
  have hF_cont : Continuous F := by
    dsimp only [F]
    have hpdf : Continuous (bivariateNormalLimitingPDF d) := by
      rw [funext (bivariateNormalLimitingPDF_eq hd0 hd1)]
      fun_prop
    exact hpdf.mul hg_cont
  have hpol := integral_comp_polarCoord_symm F
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [← hpol, htarget, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [mem_Ioi] at hr
    let H : ℝ → ℝ := fun χ ↦ r * F (r * Real.sin χ, r * Real.cos χ)
    have hsub : ∫ θ in Ioo (-Real.pi) Real.pi, r * F (polarCoord.symm (r, θ)) =
        ∫ χ in (-Real.pi / 2)..(3 * Real.pi / 2), H χ := by
      have h_ioo : ∫ θ in Ioo (-Real.pi) Real.pi, r * F (polarCoord.symm (r, θ)) =
          ∫ θ in (-Real.pi)..Real.pi, r * F (polarCoord.symm (r, θ)) := by
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
        exact MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc
      rw [h_ioo]
      have h := intervalIntegral.integral_comp_sub_left
        (fun θ ↦ r * F (polarCoord.symm (r, θ))) (Real.pi / 2)
        (a := -Real.pi / 2) (b := 3 * Real.pi / 2)
      have ha' : Real.pi / 2 - (-Real.pi / 2) = Real.pi := by ring
      have hb' : Real.pi / 2 - 3 * Real.pi / 2 = -Real.pi := by ring
      rw [ha', hb'] at h
      have hsym := intervalIntegral.integral_symm (-Real.pi) Real.pi
        (f := fun x ↦ r * F (polarCoord.symm (r, x))) (μ := volume)
      have heq : ∫ x in (-Real.pi)..Real.pi, r * F (polarCoord.symm (r, x)) =
          ∫ x in (-Real.pi / 2)..(3 * Real.pi / 2),
            r * F (polarCoord.symm (r, Real.pi / 2 - x)) := by
        linarith
      rw [heq]
      refine intervalIntegral.integral_congr fun χ _ ↦ ?_
      simp only [H, polarCoord_symm_apply, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    have hper : Function.Periodic H (2 * Real.pi) := fun χ ↦ by
      simp only [H, Real.sin_add_two_pi, Real.cos_add_two_pi]
    have hshift : ∫ χ in (-Real.pi / 2)..(3 * Real.pi / 2), H χ =
        ∫ χ in (0 : ℝ)..(2 * Real.pi), H χ := by
      have h := hper.intervalIntegral_add_eq (-Real.pi / 2) 0
      simpa [show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring,
        show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring] using h
    have hinner : ∫ θ in Ioo (-Real.pi) Real.pi, (r, θ).1 • F (polarCoord.symm (r, θ)) =
        ∫ χ in (0 : ℝ)..(2 * Real.pi), H χ := by
      calc ∫ θ in Ioo (-Real.pi) Real.pi, (r, θ).1 • F (polarCoord.symm (r, θ))
          = ∫ θ in Ioo (-Real.pi) Real.pi, r * F (polarCoord.symm (r, θ)) := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
            simp only [smul_eq_mul]
        _ = ∫ χ in (-Real.pi / 2)..(3 * Real.pi / 2), H χ := hsub
        _ = ∫ χ in (0 : ℝ)..(2 * Real.pi), H χ := hshift
    rw [hinner]
    refine intervalIntegral.integral_congr fun χ _ ↦ ?_
    simp only [H, F]
    ring
  · have hcont_pol : Continuous (fun p : ℝ × ℝ ↦ p.1 • F (polarCoord.symm p)) :=
      continuous_fst.smul (hF_cont.comp continuous_polarCoord_symm)
    have h_ae : (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume.prod volume]
        Ioi (0 : ℝ) ×ˢ Icc (-Real.pi) Real.pi :=
      Measure.set_prod_ae_eq (by rfl) Ioo_ae_eq_Icc
    rw [MeasureTheory.integrableOn_congr_set_ae h_ae]
    have hm : 0 < 1 - 2 * d := by linarith
    have hp : 0 < 1 + 2 * d := by linarith
    have ha : 0 < (1 - 2 * d) / 2 := by positivity
    let c0 := Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) / (2 * Real.pi) * C
    have hint_dom : IntegrableOn
        (fun p : ℝ × ℝ ↦ c0 * (p.1 * Real.exp (-((1 - 2 * d) / 2) * p.1 ^ 2)))
        (Ioi (0 : ℝ) ×ˢ Icc (-Real.pi) Real.pi) (volume.prod volume) := by
      have h1 : IntegrableOn (fun r : ℝ ↦ c0 * (r * Real.exp (-((1 - 2 * d) / 2) * r ^ 2)))
          (Ioi (0 : ℝ)) :=
        (integrableOn_Ioi_r_mul_exp_neg_mul_sq ha).const_mul c0
      have h2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-Real.pi) Real.pi) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hprod := (h1.mul_prod h2).congr (ae_of_all _ fun p ↦ mul_one _)
      change Integrable _ (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
        ((volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi))) at hprod
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact hprod
    refine hint_dom.mono' hcont_pol.aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Icc)).mpr
        (ae_of_all _ fun p hp_mem ↦ ?_))
    rw [mem_prod, mem_Ioi, mem_Icc] at hp_mem
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hp_mem.1,
      F, bivariateNormalLimitingPDF_eq hd0 hd1, polarCoord_symm_apply,
      abs_of_pos (Real.exp_pos _)]
    have hc_pos : 0 ≤ Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) / (2 * Real.pi) := by positivity
    rw [abs_of_nonneg hc_pos]
    have hquad : (1 - 2 * d) * (p.1 * Real.cos p.2) ^ 2 +
        (1 + 2 * d) * (p.1 * Real.sin p.2) ^ 2 ≥ (1 - 2 * d) * p.1 ^ 2 := by
      have h1 : (1 - 2 * d) * (p.1 * Real.sin p.2) ^ 2 ≤
          (1 + 2 * d) * (p.1 * Real.sin p.2) ^ 2 := by
        gcongr; linarith
      calc (1 - 2 * d) * (p.1 * Real.cos p.2) ^ 2 +
            (1 + 2 * d) * (p.1 * Real.sin p.2) ^ 2
          ≥ (1 - 2 * d) * (p.1 * Real.cos p.2) ^ 2 +
              (1 - 2 * d) * (p.1 * Real.sin p.2) ^ 2 := by linarith
        _ = (1 - 2 * d) * p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = (1 - 2 * d) * p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hexp_le : Real.exp (-((1 - 2 * d) * (p.1 * Real.cos p.2) ^ 2 +
        (1 + 2 * d) * (p.1 * Real.sin p.2) ^ 2) / 2) ≤
        Real.exp (-((1 - 2 * d) / 2) * p.1 ^ 2) := by
      rw [Real.exp_le_exp]
      linarith
    dsimp only [c0]
    have hp1 : 0 ≤ p.1 := hp_mem.1.le
    calc p.1 * (Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) / (2 * Real.pi) *
          Real.exp (-((1 - 2 * d) * (p.1 * Real.cos p.2) ^ 2 +
              (1 + 2 * d) * (p.1 * Real.sin p.2) ^ 2) / 2) *
            |g (p.1 * Real.cos p.2, p.1 * Real.sin p.2)|)
        ≤ p.1 * (Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) / (2 * Real.pi) *
            Real.exp (-((1 - 2 * d) / 2) * p.1 ^ 2) * C) := by
          gcongr
          exact hC _
      _ = Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) / (2 * Real.pi) * C *
            (p.1 * Real.exp (-((1 - 2 * d) / 2) * p.1 ^ 2)) := by ring

private noncomputable def scaledSphericalIntegrand (g : ℝ × ℝ → ℝ)
    (κ' β' ψ χ : ℝ) : ℝ :=
  Real.sin ψ * kentKernel κ' β' 1 (sphericalBondVec ψ χ) *
    g (Real.sqrt κ' * Real.sin ψ * Real.sin χ, Real.sqrt κ' * Real.sin ψ * Real.cos χ)

private lemma scaledSphericalIntegrand_eq (g : ℝ × ℝ → ℝ) (κ' β' ψ χ : ℝ) :
    scaledSphericalIntegrand g κ' β' ψ χ =
      Real.sin ψ *
        Real.exp (κ' * Real.cos ψ + β' * Real.sin ψ ^ 2 * (Real.sin χ ^ 2 - Real.cos χ ^ 2)) *
        g (Real.sqrt κ' * Real.sin ψ * Real.sin χ, Real.sqrt κ' * Real.sin ψ * Real.cos χ) := by
  dsimp only [scaledSphericalIntegrand]
  rw [kentKernel_def]
  have hd0' : (1 : Matrix (Fin 3) (Fin 3) ℝ).col 0 ⬝ᵥ (sphericalBondVec ψ χ).ofLp =
      Real.sin ψ * Real.sin χ := by
    simp [Matrix.col_apply, dotProduct, Fin.sum_univ_three, sphericalBondVec_apply]
  have hd1' : (1 : Matrix (Fin 3) (Fin 3) ℝ).col 1 ⬝ᵥ (sphericalBondVec ψ χ).ofLp =
      Real.sin ψ * Real.cos χ := by
    simp [Matrix.col_apply, dotProduct, Fin.sum_univ_three, sphericalBondVec_apply]
  have hd2' : (1 : Matrix (Fin 3) (Fin 3) ℝ).col 2 ⬝ᵥ (sphericalBondVec ψ χ).ofLp =
      Real.cos ψ := by
    simp [Matrix.col_apply, dotProduct, Fin.sum_univ_three, sphericalBondVec_apply]
  rw [hd0', hd1', hd2']
  have hexp : κ' * Real.cos ψ +
      β' * ((Real.sin ψ * Real.sin χ) ^ 2 - (Real.sin ψ * Real.cos χ) ^ 2) =
      κ' * Real.cos ψ + β' * Real.sin ψ ^ 2 * (Real.sin χ ^ 2 - Real.cos χ ^ 2) := by ring
  rw [hexp]

private noncomputable def radialCap (κ' : ℝ) : ℝ := Real.sqrt κ' * (Real.sqrt 3 / 2)

private lemma polar_norm_sq (r χ : ℝ) :
    (r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2 = r ^ 2 := by
  calc (r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2
      = r ^ 2 * (Real.sin χ ^ 2 + Real.cos χ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

private noncomputable def radialSliceIntegrand (g : ℝ × ℝ → ℝ)
    (κ' β' r : ℝ) : ℝ :=
  Set.indicator (Ioo 0 (radialCap κ')) (fun r' ↦
    (1 / (2 * Real.pi)) * ∫ χ in (0 : ℝ)..(2 * Real.pi),
      r' * kentTangentKernel κ' β' (r' * Real.sin χ, r' * Real.cos χ) *
        g (r' * Real.sin χ, r' * Real.cos χ)) r

private lemma tendsto_scaled_tail_zero
    {ι : Type*} {l : Filter ι}
    {κ β : ι → ℝ} {d₀ C : ℝ} (hd₀_lt : d₀ < 1 / 2)
    (hκ : Tendsto κ l atTop)
    (hev_params : ∀ᶠ i in l, 1 ≤ κ i ∧ |β i / κ i| ≤ d₀)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hC : ∀ u : ℝ × ℝ, |g u| ≤ C) :
    Tendsto (fun i ↦
      ((κ i * Real.exp (-κ i)) / (2 * Real.pi)) *
        ∫ ψ in (Real.pi / 3)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
          scaledSphericalIntegrand g (κ i) (β i) ψ χ) l (𝓝 0) := by
  have ha_tail : 0 < (1 - 2 * d₀) / 2 := by linarith
  have hC_nn : 0 ≤ C := (abs_nonneg (g (0, 0))).trans (hC (0, 0))
  have hdom_zero :
      Tendsto (fun i ↦ Real.pi * C * (κ i * Real.exp (-((1 - 2 * d₀) / 2) * κ i))) l (𝓝 0) := by
    have hpow0 : Tendsto (fun y : ℝ ↦ y ^ 1 * Real.exp (-y)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hlin : Tendsto (fun x : ℝ ↦ ((1 - 2 * d₀) / 2) * x) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha_tail tendsto_id
    have hpow : Tendsto (fun x : ℝ ↦ x * Real.exp (-((1 - 2 * d₀) / 2) * x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (((1 - 2 * d₀) / 2)⁻¹) *
          ((((1 - 2 * d₀) / 2) * x) ^ 1 * Real.exp (-(((1 - 2 * d₀) / 2) * x)))) atTop (𝓝 0) := by
        simpa using (hpow0.comp hlin).const_mul (((1 - 2 * d₀) / 2)⁻¹)
      refine h1.congr fun x ↦ ?_
      rw [pow_one, neg_mul]
      have hne : (1 - 2 * d₀) / 2 ≠ 0 := ha_tail.ne'
      rw [← mul_assoc _ (((1 - 2 * d₀) / 2) * x) _, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hcomp : Tendsto (fun i ↦ κ i * Real.exp (-((1 - 2 * d₀) / 2) * κ i)) l (𝓝 0) :=
      hpow.comp hκ
    simpa using hcomp.const_mul (Real.pi * C)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hev_params.mono fun i ⟨hκi, hβi⟩ ↦ ?_) hdom_zero)
  have hκ_pos : 0 < κ i := by linarith
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (div_pos (mul_pos hκ_pos (Real.exp_pos _)) (by positivity))]
  have hint_le : |∫ ψ in (Real.pi / 3)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
      scaledSphericalIntegrand g (κ i) (β i) ψ χ| ≤
      Real.pi * (2 * Real.pi * (C * Real.exp (κ i - ((1 - 2 * d₀) / 2) * κ i))) := by
    have hpi3 : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
    have hcont_ψ : Continuous fun ψ ↦
        ∫ χ in (0 : ℝ)..(2 * Real.pi), scaledSphericalIntegrand g (κ i) (β i) ψ χ := by
      simp_rw [scaledSphericalIntegrand_eq]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) 0 (2 * Real.pi)
    calc |∫ ψ in (Real.pi / 3)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
            scaledSphericalIntegrand g (κ i) (β i) ψ χ|
        ≤ ∫ ψ in (Real.pi / 3)..Real.pi, ‖∫ χ in (0 : ℝ)..(2 * Real.pi),
            scaledSphericalIntegrand g (κ i) (β i) ψ χ‖ := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm hpi3
      _ ≤ ∫ _ in (Real.pi / 3)..Real.pi,
            2 * Real.pi * (C * Real.exp (κ i - ((1 - 2 * d₀) / 2) * κ i)) := by
          refine intervalIntegral.integral_mono_on hpi3
            (hcont_ψ.norm.intervalIntegrable _ _)
            intervalIntegrable_const fun ψ hψ ↦ ?_
          have hcos : Real.cos ψ ≤ 1 / 2 := by
            have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hψ.2 hψ.1
            simpa [Real.cos_pi_div_three] using h1
          have hsin_nn : 0 ≤ Real.sin ψ :=
            Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hψ.1], hψ.2⟩
          have hsin_le : Real.sin ψ ≤ 1 := Real.sin_le_one ψ
          have hcont_χ : Continuous fun χ ↦ scaledSphericalIntegrand g (κ i) (β i) ψ χ := by
            simp_rw [scaledSphericalIntegrand_eq]
            fun_prop
          calc ‖∫ χ in (0 : ℝ)..(2 * Real.pi), scaledSphericalIntegrand g (κ i) (β i) ψ χ‖
              ≤ ∫ χ in (0 : ℝ)..(2 * Real.pi),
                  ‖scaledSphericalIntegrand g (κ i) (β i) ψ χ‖ :=
                intervalIntegral.norm_integral_le_integral_norm (by positivity)
            _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi),
                  C * Real.exp (κ i - ((1 - 2 * d₀) / 2) * κ i) := by
                refine intervalIntegral.integral_mono_on (by positivity)
                  (hcont_χ.norm.intervalIntegrable _ _)
                  intervalIntegrable_const fun χ _ ↦ ?_
                rw [scaledSphericalIntegrand_eq, Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_of_nonneg hsin_nn, abs_of_pos (Real.exp_pos _)]
                have hβ_bound : |β i| ≤ d₀ * κ i := by
                  have h := (abs_div (β i) (κ i)).symm.trans_le hβi
                  rw [abs_of_pos hκ_pos, div_le_iff₀ hκ_pos] at h
                  exact h
                have hsc_le : |Real.sin χ ^ 2 - Real.cos χ ^ 2| ≤ 1 := by
                  have hid : Real.sin χ ^ 2 - Real.cos χ ^ 2 = -Real.cos (2 * χ) := by
                    rw [Real.cos_two_mul']
                    ring
                  rw [hid, abs_neg]
                  exact Real.abs_cos_le_one (2 * χ)
                have hd₀_nn : 0 ≤ d₀ := (abs_nonneg _).trans hβi
                have hexp_arg : κ i * Real.cos ψ +
                    β i * Real.sin ψ ^ 2 * (Real.sin χ ^ 2 - Real.cos χ ^ 2) ≤
                    κ i - ((1 - 2 * d₀) / 2) * κ i := by
                  have hterm2 : β i * Real.sin ψ ^ 2 * (Real.sin χ ^ 2 - Real.cos χ ^ 2) ≤
                      d₀ * κ i * (1 - Real.cos ψ ^ 2) := by
                    calc β i * Real.sin ψ ^ 2 * (Real.sin χ ^ 2 - Real.cos χ ^ 2)
                        ≤ |β i * Real.sin ψ ^ 2 * (Real.sin χ ^ 2 - Real.cos χ ^ 2)| :=
                          le_abs_self _
                      _ = |β i| * Real.sin ψ ^ 2 * |Real.sin χ ^ 2 - Real.cos χ ^ 2| := by
                          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin ψ))]
                      _ ≤ (d₀ * κ i) * Real.sin ψ ^ 2 * 1 := by
                          gcongr
                      _ = d₀ * κ i * (1 - Real.cos ψ ^ 2) := by
                          rw [mul_one, Real.sin_sq ψ]
                  have hfac1 : 0 ≤ 1 / 2 - Real.cos ψ := sub_nonneg.mpr hcos
                  have hfac2 : 0 ≤ 1 - d₀ * (1 / 2 + Real.cos ψ) := by
                    have hle1 : 1 / 2 + Real.cos ψ ≤ 1 := by linarith
                    have hle2 : d₀ * (1 / 2 + Real.cos ψ) ≤ d₀ * 1 :=
                      mul_le_mul_of_nonneg_left hle1 hd₀_nn
                    linarith
                  have hquad_nonneg :
                      0 ≤ κ i * ((1 / 2 - Real.cos ψ) * (1 - d₀ * (1 / 2 + Real.cos ψ))) :=
                    mul_nonneg hκ_pos.le (mul_nonneg hfac1 hfac2)
                  have htail_le : κ i * (1 / 2 + 3 / 4 * d₀) ≤
                      κ i - ((1 - 2 * d₀) / 2) * κ i := by
                    have hdiff : κ i - ((1 - 2 * d₀) / 2) * κ i -
                        κ i * (1 / 2 + 3 / 4 * d₀) = 1 / 4 * (d₀ * κ i) := by ring
                    nlinarith
                  calc κ i * Real.cos ψ +
                        β i * Real.sin ψ ^ 2 * (Real.sin χ ^ 2 - Real.cos χ ^ 2)
                      ≤ κ i * Real.cos ψ + d₀ * κ i * (1 - Real.cos ψ ^ 2) := by
                        gcongr
                    _ = κ i * (1 / 2 + 3 / 4 * d₀) -
                          κ i * ((1 / 2 - Real.cos ψ) * (1 - d₀ * (1 / 2 + Real.cos ψ))) := by
                        ring
                    _ ≤ κ i * (1 / 2 + 3 / 4 * d₀) := by linarith
                    _ ≤ κ i - ((1 - 2 * d₀) / 2) * κ i := htail_le
                calc Real.sin ψ *
                      Real.exp (κ i * Real.cos ψ +
                        β i * Real.sin ψ ^ 2 * (Real.sin χ ^ 2 - Real.cos χ ^ 2)) *
                      |g (Real.sqrt (κ i) * Real.sin ψ * Real.sin χ,
                        Real.sqrt (κ i) * Real.sin ψ * Real.cos χ)|
                    ≤ 1 * Real.exp (κ i - ((1 - 2 * d₀) / 2) * κ i) * C := by
                      gcongr
                      exact hC _
                  _ = C * Real.exp (κ i - ((1 - 2 * d₀) / 2) * κ i) := by ring
            _ = 2 * Real.pi * (C * Real.exp (κ i - ((1 - 2 * d₀) / 2) * κ i)) := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ = (Real.pi - Real.pi / 3) *
            (2 * Real.pi * (C * Real.exp (κ i - ((1 - 2 * d₀) / 2) * κ i))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ Real.pi * (2 * Real.pi * (C * Real.exp (κ i - ((1 - 2 * d₀) / 2) * κ i))) := by
          gcongr
          linarith [Real.pi_pos]
  calc (κ i * Real.exp (-κ i)) / (2 * Real.pi) *
        |∫ ψ in (Real.pi / 3)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
          scaledSphericalIntegrand g (κ i) (β i) ψ χ|
      ≤ (κ i * Real.exp (-κ i)) / (2 * Real.pi) *
          (Real.pi * (2 * Real.pi * (C * Real.exp (κ i - ((1 - 2 * d₀) / 2) * κ i)))) := by
        gcongr
    _ = Real.pi * C * (κ i * (Real.exp (-κ i) * Real.exp (κ i - ((1 - 2 * d₀) / 2) * κ i))) := by
        field_simp [Real.pi_ne_zero]
    _ = Real.pi * C * (κ i * Real.exp (-((1 - 2 * d₀) / 2) * κ i)) := by
        rw [← Real.exp_add]
        congr 3
        ring

private lemma head_integral_eq_radialSlice {κ' β' : ℝ} (hκ' : 0 < κ')
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) :
    ((κ' * Real.exp (-κ')) / (2 * Real.pi)) *
      ∫ ψ in (0 : ℝ)..(Real.pi / 3), ∫ χ in (0 : ℝ)..(2 * Real.pi),
        scaledSphericalIntegrand g κ' β' ψ χ =
    ∫ r in Ioi (0 : ℝ), radialSliceIntegrand g κ' β' r := by
  have hR_pos : 0 < radialCap κ' := by dsimp only [radialCap]; positivity
  have hR_sq : radialCap κ' ^ 2 = 3 * κ' / 4 := by
    dsimp only [radialCap]
    rw [mul_pow, div_pow, Real.sq_sqrt hκ'.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  let G : ℝ → ℝ := fun r ↦
    (1 / (κ' * Real.sqrt (1 - r ^ 2 / κ'))) *
      ∫ χ in (0 : ℝ)..(2 * Real.pi),
        r * kentKernel κ' β' 1
          (WithLp.toLp 2 ![r * Real.sin χ / Real.sqrt κ',
            r * Real.cos χ / Real.sqrt κ',
            Real.sqrt (1 - ((r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2) / κ')]) *
          g (r * Real.sin χ, r * Real.cos χ)
  have hG_cont : ContinuousOn G (uIcc 0 (radialCap κ')) := by
    rw [uIcc_of_le hR_pos.le]
    have h1r_pos : ∀ r ∈ Icc (0 : ℝ) (radialCap κ'), 0 < 1 - r ^ 2 / κ' := fun r hr ↦ by
      have hr2 : r ^ 2 ≤ 3 * κ' / 4 := by nlinarith [hr.1, hr.2, hR_sq]
      rw [sub_pos, div_lt_one hκ']
      linarith
    have hden_ne : ∀ r ∈ Icc (0 : ℝ) (radialCap κ'), κ' * Real.sqrt (1 - r ^ 2 / κ') ≠ 0 :=
      fun r hr ↦ mul_ne_zero hκ'.ne' (Real.sqrt_pos.mpr (h1r_pos r hr)).ne'
    have h_inner_cont : Continuous fun r : ℝ ↦
        ∫ χ in (0 : ℝ)..(2 * Real.pi),
          r * kentKernel κ' β' 1
            (WithLp.toLp 2 ![r * Real.sin χ / Real.sqrt κ',
              r * Real.cos χ / Real.sqrt κ',
              Real.sqrt (1 - ((r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2) / κ')]) *
            g (r * Real.sin χ, r * Real.cos χ) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun r χ ↦ r * kentKernel κ' β' 1
          (WithLp.toLp 2 ![r * Real.sin χ / Real.sqrt κ',
            r * Real.cos χ / Real.sqrt κ',
            Real.sqrt (1 - ((r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2) / κ')]) *
          g (r * Real.sin χ, r * Real.cos χ)) ?_ 0 (2 * Real.pi)
      have hvec : Continuous fun q : ℝ × ℝ ↦
          (WithLp.toLp 2 ![q.1 * Real.sin q.2 / Real.sqrt κ',
            q.1 * Real.cos q.2 / Real.sqrt κ',
            Real.sqrt (1 - ((q.1 * Real.sin q.2) ^ 2 + (q.1 * Real.cos q.2) ^ 2) / κ')] :
            EuclideanSpace ℝ (Fin 3)) := by
        refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp
          (continuous_pi_iff.mpr fun idx ↦ ?_)
        fin_cases idx
        · fun_prop
        · fun_prop
        · fun_prop
      exact (continuous_fst.mul ((continuous_kentKernel κ' β' 1).comp hvec)).mul
        (hg_cont.comp ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).prodMk
          (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))))
    exact (continuousOn_const.div (continuousOn_const.mul
      (Real.continuous_sqrt.comp_continuousOn (by fun_prop))) hden_ne).mul
      h_inner_cont.continuousOn
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (f := fun ψ : ℝ ↦ Real.sqrt κ' * Real.sin ψ)
    (f' := fun ψ : ℝ ↦ Real.sqrt κ' * Real.cos ψ)
    (g := G) (a := 0) (b := Real.pi / 3)
    (fun ψ _ ↦ (Real.hasDerivAt_sin ψ).const_mul (Real.sqrt κ'))
    (by fun_prop)
    (by
      refine hG_cont.mono ?_
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 3), uIcc_of_le hR_pos.le]
      rintro y ⟨ψ, hψ, rfl⟩
      refine ⟨mul_nonneg (Real.sqrt_nonneg _)
        (Real.sin_nonneg_of_mem_Icc ⟨hψ.1, by linarith [Real.pi_pos, hψ.2]⟩), ?_⟩
      have hsin : Real.sin ψ ≤ Real.sqrt 3 / 2 := by
        rw [← Real.sin_pi_div_three]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hψ.1]) (by linarith [Real.pi_pos, hψ.2]) hψ.2
      dsimp only [radialCap]
      exact mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg _))
  simp only [Real.sin_zero, mul_zero, Real.sin_pi_div_three] at hcomp
  change ∫ x in (0 : ℝ)..(Real.pi / 3), G (Real.sqrt κ' * Real.sin x) *
      (Real.sqrt κ' * Real.cos x) =
      ∫ x in (0 : ℝ)..(radialCap κ'), G x at hcomp
  have hsub : ∫ ψ in (0 : ℝ)..(Real.pi / 3), ∫ χ in (0 : ℝ)..(2 * Real.pi),
        scaledSphericalIntegrand g κ' β' ψ χ =
      ∫ r in (0 : ℝ)..(radialCap κ'), G r := by
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun ψ hψ ↦ ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 3)] at hψ
    have hcos_pos : 0 < Real.cos ψ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hψ.1], by linarith [Real.pi_pos, hψ.2]⟩
    have hsq : 1 - (Real.sqrt κ' * Real.sin ψ) ^ 2 / κ' = Real.cos ψ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hκ'.le]
      field_simp [hκ'.ne']
      nlinarith [Real.sin_sq_add_cos_sq ψ]
    have hsqrt_cos : Real.sqrt (1 - (Real.sqrt κ' * Real.sin ψ) ^ 2 / κ') = Real.cos ψ := by
      rw [hsq, Real.sqrt_sq hcos_pos.le]
    dsimp only [G]
    rw [hsqrt_cos, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun χ _ ↦ ?_
    have hvec_eq :
        (WithLp.toLp 2 ![Real.sqrt κ' * Real.sin ψ * Real.sin χ / Real.sqrt κ',
          Real.sqrt κ' * Real.sin ψ * Real.cos χ / Real.sqrt κ',
          Real.sqrt (1 - ((Real.sqrt κ' * Real.sin ψ * Real.sin χ) ^ 2 +
            (Real.sqrt κ' * Real.sin ψ * Real.cos χ) ^ 2) / κ')] :
          EuclideanSpace ℝ (Fin 3)) = sphericalBondVec ψ χ := by
      ext idx
      have hsqrt_ne : Real.sqrt κ' ≠ 0 := (Real.sqrt_pos.mpr hκ').ne'
      have hsq2 : 1 - ((Real.sqrt κ' * Real.sin ψ * Real.sin χ) ^ 2 +
          (Real.sqrt κ' * Real.sin ψ * Real.cos χ) ^ 2) / κ' = Real.cos ψ ^ 2 := by
        have hid : (Real.sqrt κ' * Real.sin ψ * Real.sin χ) ^ 2 +
            (Real.sqrt κ' * Real.sin ψ * Real.cos χ) ^ 2 =
            (Real.sqrt κ' * Real.sin ψ) ^ 2 * (Real.sin χ ^ 2 + Real.cos χ ^ 2) := by ring
        rw [hid, Real.sin_sq_add_cos_sq, mul_one]
        exact hsq
      fin_cases idx <;> simp [sphericalBondVec_apply, hsq2, Real.sqrt_sq hcos_pos.le]
        <;> field_simp [hsqrt_ne]
    rw [hvec_eq, scaledSphericalIntegrand]
    have hcos_ne : Real.cos ψ ≠ 0 := hcos_pos.ne'
    have hsqκ : Real.sqrt κ' * Real.sqrt κ' = κ' := Real.mul_self_sqrt hκ'.le
    calc Real.sin ψ * kentKernel κ' β' 1 (sphericalBondVec ψ χ) *
          g (Real.sqrt κ' * Real.sin ψ * Real.sin χ,
            Real.sqrt κ' * Real.sin ψ * Real.cos χ)
        = ((Real.sqrt κ' * Real.sqrt κ') / κ') * (Real.cos ψ / Real.cos ψ) *
            (Real.sin ψ * kentKernel κ' β' 1 (sphericalBondVec ψ χ) *
              g (Real.sqrt κ' * Real.sin ψ * Real.sin χ,
                Real.sqrt κ' * Real.sin ψ * Real.cos χ)) := by
          rw [hsqκ, div_self hκ'.ne', div_self hcos_ne, one_mul, one_mul]
      _ = 1 / (κ' * Real.cos ψ) *
            (Real.sqrt κ' * Real.sin ψ * kentKernel κ' β' 1 (sphericalBondVec ψ χ) *
              g (Real.sqrt κ' * Real.sin ψ * Real.sin χ,
                Real.sqrt κ' * Real.sin ψ * Real.cos χ)) *
            (Real.sqrt κ' * Real.cos ψ) := by ring
  rw [hsub, intervalIntegral.integral_of_le hR_pos.le]
  let H : ℝ → ℝ := fun r ↦ ((κ' * Real.exp (-κ')) / (2 * Real.pi)) * G r
  have hconst_in : ((κ' * Real.exp (-κ')) / (2 * Real.pi)) * ∫ r in Ioc 0 (radialCap κ'), G r =
      ∫ r in Ioi (0 : ℝ), Set.indicator (Ioc 0 (radialCap κ')) H r := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    have hsub_ioc : Ioc (0 : ℝ) (radialCap κ') ⊆ Ioi (0 : ℝ) := fun r hr ↦ hr.1
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) (radialCap κ')
    · simp only [H, Set.indicator_of_mem hr, Set.indicator_of_mem (hsub_ioc hr)]
    · simp only [Set.indicator_of_notMem hr]
      by_cases hri : r ∈ Ioi (0 : ℝ)
      · simp [Set.indicator_of_mem hri, hr]
      · simp [Set.indicator_of_notMem hri]
  rw [hconst_in]
  have h_ae_ind1 :
      Set.indicator (Ioc (0 : ℝ) (radialCap κ')) H =ᵐ[volume.restrict (Ioi 0)]
        Set.indicator (Ioo (0 : ℝ) (radialCap κ')) H :=
    (indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Ioc.symm).filter_mono
      (MeasureTheory.ae_mono Measure.restrict_le_self)
  have h_ae_ind2 :
      Set.indicator (Ioo (0 : ℝ) (radialCap κ')) H =ᵐ[volume.restrict (Ioi 0)]
        radialSliceIntegrand g κ' β' := by
    refine ae_of_all _ fun r ↦ ?_
    by_cases hr : r ∈ Ioo (0 : ℝ) (radialCap κ')
    · simp only [H, G, radialSliceIntegrand, Set.indicator_of_mem hr]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun χ _ ↦ ?_
      have hu_norm : (r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2 = r ^ 2 := polar_norm_sq r χ
      have hu_lt : (r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2 < κ' := by
        rw [hu_norm]
        nlinarith [hr.1, hr.2, hR_sq]
      rw [kentTangentKernel_eq_kentKernel hκ' hu_lt, hu_norm]
      have hsqrt_ne : Real.sqrt (1 - r ^ 2 / κ') ≠ 0 := by
        refine (Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hκ').mpr ?_))).ne'
        nlinarith [hr.1, hr.2, hR_sq]
      field_simp [hκ'.ne', Real.pi_ne_zero, hsqrt_ne]
    · simp only [radialSliceIntegrand, Set.indicator_of_notMem hr]
  exact MeasureTheory.integral_congr_ae (h_ae_ind1.trans h_ae_ind2)

private lemma abs_kentTangentKernel_mul_le {κ' β' r χ C d₀ : ℝ}
    (hκ' : 0 < κ') (hβ' : |β' / κ'| ≤ d₀) (hr0 : 0 < r) (hr : r < radialCap κ')
    {g : ℝ × ℝ → ℝ} (hC : ∀ u : ℝ × ℝ, |g u| ≤ C) :
    ‖r * kentTangentKernel κ' β' (r * Real.sin χ, r * Real.cos χ) *
        g (r * Real.sin χ, r * Real.cos χ)‖ ≤
      2 * C * (r * Real.exp (-((1 - 2 * d₀) / 2) * r ^ 2)) := by
  have hC_nn : 0 ≤ C := (abs_nonneg (g (0, 0))).trans (hC (0, 0))
  have hd₀_nn : 0 ≤ d₀ := (abs_nonneg _).trans hβ'
  have hR_sq : radialCap κ' ^ 2 = 3 * κ' / 4 := by
    dsimp only [radialCap]
    rw [mul_pow, div_pow, Real.sq_sqrt hκ'.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hr2_lt : r ^ 2 < 3 * κ' / 4 := by nlinarith [hr0, hr, hR_sq]
  have h1r_gt : 1 / 4 < 1 - r ^ 2 / κ' := by
    rw [lt_sub_iff_add_lt]
    have hlt : r ^ 2 / κ' < 3 / 4 := (div_lt_iff₀ hκ').mpr (by linarith)
    linarith
  have hsqrt_gt : 1 / 2 < Real.sqrt (1 - r ^ 2 / κ') := by
    have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [hhalf]
    exact Real.sqrt_lt_sqrt (by norm_num) h1r_gt
  have hinv_le : (Real.sqrt (1 - r ^ 2 / κ'))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - r ^ 2 / κ') := by linarith
  have hsqrt_le_one : Real.sqrt (1 - r ^ 2 / κ') ≤ 1 :=
    Real.sqrt_le_one.mpr (sub_le_self _ (by positivity))
  have hden_le : Real.sqrt (1 - r ^ 2 / κ') + 1 ≤ 2 := by linarith
  have hu_norm : (r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2 = r ^ 2 := polar_norm_sq r χ
  have hu_lt : (r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2 < κ' := by
    rw [hu_norm]; linarith
  rw [kentTangentKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hκ', hu_lt⟩ h, hu_norm,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr0,
    abs_of_pos (mul_pos (inv_pos.mpr hsqrt_pos) (Real.exp_pos _))]
  have hquad1 : -r ^ 2 / (Real.sqrt (1 - r ^ 2 / κ') + 1) ≤ -(r ^ 2 / 2) := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) hden_le
  have hquad2 : (β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2) ≤ d₀ * r ^ 2 := by
    have hdiff : |(r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2| ≤ r ^ 2 := by
      have hid : (r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2 = r ^ 2 * (-Real.cos (2 * χ)) := by
        rw [Real.cos_two_mul']; ring
      rw [hid, abs_mul, abs_of_nonneg (sq_nonneg r), abs_neg]
      exact mul_le_of_le_one_right (sq_nonneg r) (Real.abs_cos_le_one _)
    calc (β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2)
        ≤ |(β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2)| := le_abs_self _
      _ = |β' / κ'| * |(r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2| := abs_mul _ _
      _ ≤ d₀ * r ^ 2 := by gcongr
  have hexp_le : Real.exp (-r ^ 2 / (Real.sqrt (1 - r ^ 2 / κ') + 1) +
      (β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2)) ≤
      Real.exp (-((1 - 2 * d₀) / 2) * r ^ 2) := by
    rw [Real.exp_le_exp]
    linarith
  calc r * ((Real.sqrt (1 - r ^ 2 / κ'))⁻¹ *
        Real.exp (-r ^ 2 / (Real.sqrt (1 - r ^ 2 / κ') + 1) +
          (β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2))) *
        |g (r * Real.sin χ, r * Real.cos χ)|
      ≤ r * (2 * Real.exp (-((1 - 2 * d₀) / 2) * r ^ 2)) * C := by
        gcongr
        exact hC _
    _ = 2 * C * (r * Real.exp (-((1 - 2 * d₀) / 2) * r ^ 2)) := by ring

private lemma continuous_chi_kentTangentKernel {κ' β' r : ℝ} (hκ' : 0 < κ')
    (hr0 : 0 < r) (hr : r < radialCap κ') {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) :
    Continuous fun χ ↦ r * kentTangentKernel κ' β' (r * Real.sin χ, r * Real.cos χ) *
      g (r * Real.sin χ, r * Real.cos χ) := by
  have hR_sq : radialCap κ' ^ 2 = 3 * κ' / 4 := by
    dsimp only [radialCap]
    rw [mul_pow, div_pow, Real.sq_sqrt hκ'.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hr2_lt : r ^ 2 < 3 * κ' / 4 := by nlinarith [hr0, hr, hR_sq]
  have heq : (fun χ ↦ r * kentTangentKernel κ' β' (r * Real.sin χ, r * Real.cos χ) *
        g (r * Real.sin χ, r * Real.cos χ)) =
      fun χ ↦ r * ((Real.sqrt (1 - r ^ 2 / κ'))⁻¹ *
        Real.exp (-r ^ 2 / (Real.sqrt (1 - r ^ 2 / κ') + 1) +
          (β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2))) *
        g (r * Real.sin χ, r * Real.cos χ) := by
    ext χ
    have hu_norm : (r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2 = r ^ 2 := polar_norm_sq r χ
    have hu_lt : (r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2 < κ' := by
      rw [hu_norm]; linarith
    rw [kentTangentKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hκ', hu_lt⟩ h, hu_norm]
  rw [heq]
  fun_prop

private lemma aestronglyMeasurable_radialSliceIntegrand {κ' β' : ℝ} (hκ' : 0 < κ')
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) :
    AEStronglyMeasurable (radialSliceIntegrand g κ' β') (volume.restrict (Ioi 0)) := by
  have hR_sq : radialCap κ' ^ 2 = 3 * κ' / 4 := by
    dsimp only [radialCap]
    rw [mul_pow, div_pow, Real.sq_sqrt hκ'.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have h_cont_f : Continuous (fun r : ℝ ↦
      (1 / (2 * Real.pi)) * ∫ χ in (0 : ℝ)..(2 * Real.pi),
        r * ((Real.sqrt (max (1 / 4) (1 - r ^ 2 / κ')))⁻¹ *
          Real.exp (-r ^ 2 / (Real.sqrt (1 - r ^ 2 / κ') + 1) +
            (β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2))) *
          g (r * Real.sin χ, r * Real.cos χ)) := by
    refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun r χ ↦ r * ((Real.sqrt (max (1 / 4) (1 - r ^ 2 / κ')))⁻¹ *
          Real.exp (-r ^ 2 / (Real.sqrt (1 - r ^ 2 / κ') + 1) +
            (β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2))) *
          g (r * Real.sin χ, r * Real.cos χ)) ?_ 0 (2 * Real.pi))
    have h1 : ∀ p : ℝ × ℝ, Real.sqrt (max (1 / 4) (1 - p.1 ^ 2 / κ')) ≠ 0 := fun p ↦
      (Real.sqrt_pos.mpr (lt_max_of_lt_left (by norm_num))).ne'
    have h2 : ∀ p : ℝ × ℝ, Real.sqrt (1 - p.1 ^ 2 / κ') + 1 ≠ 0 := fun p ↦
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos).ne'
    fun_prop (disch := first | exact h1 _ | exact h2 _)
  have h_inner_contOn : ContinuousOn (fun r : ℝ ↦
      (1 / (2 * Real.pi)) * ∫ χ in (0 : ℝ)..(2 * Real.pi),
        r * ((Real.sqrt (1 - r ^ 2 / κ'))⁻¹ *
          Real.exp (-r ^ 2 / (Real.sqrt (1 - r ^ 2 / κ') + 1) +
            (β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2))) *
          g (r * Real.sin χ, r * Real.cos χ)) (Ioo 0 (radialCap κ')) := by
    refine h_cont_f.continuousOn.congr fun r hr ↦ ?_
    have hr2 : r ^ 2 < 3 * κ' / 4 := by nlinarith [hr.1, hr.2, hR_sq]
    have h1r : 1 / 4 < 1 - r ^ 2 / κ' := by
      rw [lt_sub_iff_add_lt]
      have hlt : r ^ 2 / κ' < 3 / 4 := (div_lt_iff₀ hκ').mpr (by linarith)
      linarith
    simp only [max_eq_right h1r.le]
  have h_eq_on : Set.EqOn (radialSliceIntegrand g κ' β')
      (Set.indicator (Ioo 0 (radialCap κ')) (fun r ↦
        (1 / (2 * Real.pi)) * ∫ χ in (0 : ℝ)..(2 * Real.pi),
          r * ((Real.sqrt (1 - r ^ 2 / κ'))⁻¹ *
            Real.exp (-r ^ 2 / (Real.sqrt (1 - r ^ 2 / κ') + 1) +
              (β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2))) *
            g (r * Real.sin χ, r * Real.cos χ))) (Ioi 0) := by
    intro r _
    by_cases hr : r ∈ Ioo (0 : ℝ) (radialCap κ')
    · simp only [radialSliceIntegrand, Set.indicator_of_mem hr]
      congr 1
      refine intervalIntegral.integral_congr fun χ _ ↦ ?_
      have hu_norm : (r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2 = r ^ 2 := polar_norm_sq r χ
      have hu_lt : (r * Real.sin χ) ^ 2 + (r * Real.cos χ) ^ 2 < κ' := by
        rw [hu_norm]; nlinarith [hr.1, hr.2, hR_sq]
      rw [kentTangentKernel_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hκ', hu_lt⟩ h, hu_norm]
    · simp only [radialSliceIntegrand, Set.indicator_of_notMem hr]
  have hm : AEStronglyMeasurable
      (Set.indicator (Ioo 0 (radialCap κ')) (fun r : ℝ ↦
        (1 / (2 * Real.pi)) * ∫ χ in (0 : ℝ)..(2 * Real.pi),
          r * ((Real.sqrt (1 - r ^ 2 / κ'))⁻¹ *
            Real.exp (-r ^ 2 / (Real.sqrt (1 - r ^ 2 / κ') + 1) +
              (β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2))) *
            g (r * Real.sin χ, r * Real.cos χ)))
      (volume.restrict (Ioo 0 (radialCap κ'))) :=
    (h_inner_contOn.aestronglyMeasurable measurableSet_Ioo).indicator measurableSet_Ioo
  have hm' : AEStronglyMeasurable
      (Set.indicator (Ioo 0 (radialCap κ')) (fun r : ℝ ↦
        (1 / (2 * Real.pi)) * ∫ χ in (0 : ℝ)..(2 * Real.pi),
          r * ((Real.sqrt (1 - r ^ 2 / κ'))⁻¹ *
            Real.exp (-r ^ 2 / (Real.sqrt (1 - r ^ 2 / κ') + 1) +
              (β' / κ') * ((r * Real.sin χ) ^ 2 - (r * Real.cos χ) ^ 2))) *
            g (r * Real.sin χ, r * Real.cos χ)))
      (volume : Measure ℝ) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (h_inner_contOn.aestronglyMeasurable measurableSet_Ioo)
  exact (hm'.mono_measure Measure.restrict_le_self).congr
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦ (h_eq_on hr).symm))

private lemma tendsto_radialSlice_integral
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {κ β : ι → ℝ} {d d₀ C : ℝ} (hd₀_lt : d₀ < 1 / 2)
    (hκ : Tendsto κ l atTop)
    (hβ : Tendsto (fun i ↦ β i / κ i) l (𝓝 d))
    (hev_params : ∀ᶠ i in l, 1 ≤ κ i ∧ |β i / κ i| ≤ d₀)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hC : ∀ u : ℝ × ℝ, |g u| ≤ C) :
    Tendsto (fun i ↦ ∫ r in Ioi (0 : ℝ), radialSliceIntegrand g (κ i) (β i) r) l
      (𝓝 (∫ r in Ioi (0 : ℝ), (1 / (2 * Real.pi)) *
        ∫ χ in (0 : ℝ)..(2 * Real.pi),
          r * Real.exp (-((1 - 2 * d) * (r * Real.sin χ) ^ 2 +
            (1 + 2 * d) * (r * Real.cos χ) ^ 2) / 2) *
            g (r * Real.sin χ, r * Real.cos χ))) := by
  have hC_nn : 0 ≤ C := (abs_nonneg (g (0, 0))).trans (hC (0, 0))
  have ha_dom : 0 < (1 - 2 * d₀) / 2 := by linarith
  let bound : ℝ → ℝ := fun r ↦ (2 * C) * (r * Real.exp (-((1 - 2 * d₀) / 2) * r ^ 2))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_Ioi_r_mul_exp_neg_mul_sq ha_dom).const_mul (2 * C)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · exact hev_params.mono fun i ⟨hκi, _⟩ ↦
      aestronglyMeasurable_radialSliceIntegrand (by linarith) hg_cont
  · refine hev_params.mono fun i ⟨hκi, hβi⟩ ↦
      (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr_pos ↦ ?_)
    rw [mem_Ioi] at hr_pos
    have hκ_pos : 0 < κ i := by linarith
    by_cases hr : r ∈ Ioo (0 : ℝ) (radialCap (κ i))
    · simp only [radialSliceIntegrand, Set.indicator_of_mem hr, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
      have h_int_le : |∫ χ in (0 : ℝ)..(2 * Real.pi),
          r * kentTangentKernel (κ i) (β i) (r * Real.sin χ, r * Real.cos χ) *
            g (r * Real.sin χ, r * Real.cos χ)| ≤
          2 * Real.pi * (2 * C * (r * Real.exp (-((1 - 2 * d₀) / 2) * r ^ 2))) := by
        calc |∫ χ in (0 : ℝ)..(2 * Real.pi),
              r * kentTangentKernel (κ i) (β i) (r * Real.sin χ, r * Real.cos χ) *
                g (r * Real.sin χ, r * Real.cos χ)|
            ≤ ∫ χ in (0 : ℝ)..(2 * Real.pi),
                ‖r * kentTangentKernel (κ i) (β i) (r * Real.sin χ, r * Real.cos χ) *
                  g (r * Real.sin χ, r * Real.cos χ)‖ := by
              rw [← Real.norm_eq_abs]
              exact intervalIntegral.norm_integral_le_integral_norm
                (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi),
                2 * C * (r * Real.exp (-((1 - 2 * d₀) / 2) * r ^ 2)) :=
              intervalIntegral.integral_mono_on (by positivity)
                ((continuous_chi_kentTangentKernel hκ_pos hr.1 hr.2 hg_cont).norm.intervalIntegrable
                  0 (2 * Real.pi))
                intervalIntegrable_const fun χ _ ↦
                  abs_kentTangentKernel_mul_le hκ_pos hβi hr.1 hr.2 hC
          _ = 2 * Real.pi * (2 * C * (r * Real.exp (-((1 - 2 * d₀) / 2) * r ^ 2))) := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [bound]
      calc 1 / (2 * Real.pi) * |∫ χ in (0 : ℝ)..(2 * Real.pi),
            r * kentTangentKernel (κ i) (β i) (r * Real.sin χ, r * Real.cos χ) *
              g (r * Real.sin χ, r * Real.cos χ)|
          ≤ 1 / (2 * Real.pi) *
              (2 * Real.pi * (2 * C * (r * Real.exp (-((1 - 2 * d₀) / 2) * r ^ 2)))) := by
            gcongr
        _ = 2 * C * (r * Real.exp (-((1 - 2 * d₀) / 2) * r ^ 2)) := by
            field_simp [Real.pi_ne_zero]
    · simp only [radialSliceIntegrand, Set.indicator_of_notMem hr, norm_zero, bound]
      positivity
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr_pos ↦ ?_)
    rw [mem_Ioi] at hr_pos
    have hev_r : ∀ᶠ i in l, r ∈ Ioo (0 : ℝ) (radialCap (κ i)) := by
      have hbig : ∀ᶠ i in l, (2 * r / Real.sqrt 3) ^ 2 + 1 ≤ κ i :=
        tendsto_atTop.mp hκ ((2 * r / Real.sqrt 3) ^ 2 + 1)
      refine hbig.mono fun i hi ↦ ⟨hr_pos, ?_⟩
      have hpos1 : 0 < 2 * r / Real.sqrt 3 := by positivity
      have hsq_lt : (2 * r / Real.sqrt 3) ^ 2 < κ i := by linarith [sq_nonneg (2 * r / Real.sqrt 3)]
      have hlt : 2 * r / Real.sqrt 3 < Real.sqrt (κ i) :=
        (Real.lt_sqrt hpos1.le).mpr hsq_lt
      dsimp only [radialCap]
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))] at hlt
      linarith
    have h_inner_lim : Tendsto (fun i ↦
        (1 / (2 * Real.pi)) * ∫ χ in (0 : ℝ)..(2 * Real.pi),
          r * kentTangentKernel (κ i) (β i) (r * Real.sin χ, r * Real.cos χ) *
            g (r * Real.sin χ, r * Real.cos χ)) l
        (𝓝 ((1 / (2 * Real.pi)) * ∫ χ in (0 : ℝ)..(2 * Real.pi),
          r * Real.exp (-((1 - 2 * d) * (r * Real.sin χ) ^ 2 +
            (1 + 2 * d) * (r * Real.cos χ) ^ 2) / 2) *
            g (r * Real.sin χ, r * Real.cos χ))) := by
      refine Tendsto.const_mul (1 / (2 * Real.pi)) ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ 2 * C * (r * Real.exp (-((1 - 2 * d₀) / 2) * r ^ 2))) ?_ ?_
        intervalIntegrable_const (ae_of_all _ fun χ _ ↦ ?_)
      · refine (hev_params.and hev_r).mono fun i ⟨⟨hκi, _⟩, hr_in⟩ ↦ ?_
        exact (continuous_chi_kentTangentKernel (by linarith) hr_in.1 hr_in.2
          hg_cont).aestronglyMeasurable
      · refine (hev_params.and hev_r).mono fun i ⟨⟨hκi, hβi⟩, hr_in⟩ ↦
          ae_of_all _ fun χ _ ↦
            abs_kentTangentKernel_mul_le (by linarith) hβi hr_in.1 hr_in.2 hC
      · exact (tendsto_const_nhds.mul
          (tendsto_kentTangentKernel hκ hβ (r * Real.sin χ, r * Real.cos χ))).mul
          tendsto_const_nhds
    exact h_inner_lim.congr' (hev_r.mono fun i hr_in ↦ by
      simp only [radialSliceIntegrand, Set.indicator_of_mem hr_in])

private lemma tendsto_scaled_spherical_expectation
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {κ β : ι → ℝ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hκ : Tendsto κ l atTop)
    (hβ : Tendsto (fun i ↦ β i / κ i) l (𝓝 d))
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ C : ℝ, ∀ u : ℝ × ℝ, |g u| ≤ C) :
    Tendsto (fun i ↦
      ((κ i * Real.exp (-κ i)) / (2 * Real.pi)) *
        ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
          scaledSphericalIntegrand g (κ i) (β i) ψ χ) l
      (𝓝 (((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ)) *
        ∫ u : ℝ × ℝ, bivariateNormalLimitingPDF d u * g u)) := by
  obtain ⟨C, hC⟩ := hg_bdd
  set d₀ : ℝ := (d + 1 / 2) / 2
  have hd₀_gt : d < d₀ := by dsimp only [d₀]; linarith
  have hd₀_lt : d₀ < 1 / 2 := by dsimp only [d₀]; linarith
  have hm_pos : 0 < 1 - 2 * d := by linarith
  have hp_pos : 0 < 1 + 2 * d := by linarith
  have hscale_factor :
      ((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ)) *
        ∫ u : ℝ × ℝ, bivariateNormalLimitingPDF d u * g u =
      ∫ r in Ioi (0 : ℝ), (1 / (2 * Real.pi)) *
        ∫ χ in (0 : ℝ)..(2 * Real.pi),
          r * Real.exp (-((1 - 2 * d) * (r * Real.sin χ) ^ 2 +
            (1 + 2 * d) * (r * Real.cos χ) ^ 2) / 2) *
            g (r * Real.sin χ, r * Real.cos χ) := by
    rw [← integral_polar_bivariateNormalLimitingPDF hd0 hd1 hg_cont ⟨C, hC⟩]
    have hrpow : ((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ)) *
        (Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) / (2 * Real.pi)) = 1 / (2 * Real.pi) := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      have hne : Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun χ _ ↦ ?_
    rw [bivariateNormalLimitingPDF_eq hd0 hd1]
    calc ((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ)) *
          (r * (Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) / (2 * Real.pi) *
            Real.exp (-((1 - 2 * d) * (r * Real.sin χ) ^ 2 +
              (1 + 2 * d) * (r * Real.cos χ) ^ 2) / 2)) *
            g (r * Real.sin χ, r * Real.cos χ))
        = (((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) / (2 * Real.pi))) *
            (r * Real.exp (-((1 - 2 * d) * (r * Real.sin χ) ^ 2 +
              (1 + 2 * d) * (r * Real.cos χ) ^ 2) / 2) *
              g (r * Real.sin χ, r * Real.cos χ)) := by ring
      _ = 1 / (2 * Real.pi) *
            (r * Real.exp (-((1 - 2 * d) * (r * Real.sin χ) ^ 2 +
              (1 + 2 * d) * (r * Real.cos χ) ^ 2) / 2) *
              g (r * Real.sin χ, r * Real.cos χ)) := by rw [hrpow]
  have hev_params : ∀ᶠ i in l, 1 ≤ κ i ∧ |β i / κ i| ≤ d₀ := by
    have h1 : ∀ᶠ i in l, 1 ≤ κ i := tendsto_atTop.mp hκ 1
    have h2 : ∀ᶠ i in l, |β i / κ i - d| < d₀ - d := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hβ (d₀ - d) (sub_pos.mpr hd₀_gt)
    exact (h1.and h2).mono fun i ⟨hκi, hβi⟩ ↦ by
      refine ⟨hκi, ?_⟩
      rw [abs_lt] at hβi
      rw [abs_le]
      constructor <;> linarith
  have htail := tendsto_scaled_tail_zero hd₀_lt hκ hev_params hg_cont hC
  have hhead := tendsto_radialSlice_integral hd₀_lt hκ hβ hev_params hg_cont hC
  have hhead_eq : ∀ᶠ i in l,
      ((κ i * Real.exp (-κ i)) / (2 * Real.pi)) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 3), ∫ χ in (0 : ℝ)..(2 * Real.pi),
          scaledSphericalIntegrand g (κ i) (β i) ψ χ =
      ∫ r in Ioi (0 : ℝ), radialSliceIntegrand g (κ i) (β i) r :=
    hev_params.mono fun i ⟨hκi, _⟩ ↦
      head_integral_eq_radialSlice (by linarith) hg_cont
  have hsplit : ∀ i,
      ((κ i * Real.exp (-κ i)) / (2 * Real.pi)) *
        ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
          scaledSphericalIntegrand g (κ i) (β i) ψ χ =
      ((κ i * Real.exp (-κ i)) / (2 * Real.pi)) *
        (∫ ψ in (0 : ℝ)..(Real.pi / 3), ∫ χ in (0 : ℝ)..(2 * Real.pi),
          scaledSphericalIntegrand g (κ i) (β i) ψ χ) +
      ((κ i * Real.exp (-κ i)) / (2 * Real.pi)) *
        (∫ ψ in (Real.pi / 3)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
          scaledSphericalIntegrand g (κ i) (β i) ψ χ) := fun i ↦ by
    have hcont_ψ : Continuous fun ψ ↦
        ∫ χ in (0 : ℝ)..(2 * Real.pi), scaledSphericalIntegrand g (κ i) (β i) ψ χ := by
      simp_rw [scaledSphericalIntegrand_eq]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) 0 (2 * Real.pi)
    have hadd := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_ψ.intervalIntegrable (μ := volume) 0 (Real.pi / 3))
      (hcont_ψ.intervalIntegrable (μ := volume) (Real.pi / 3) Real.pi)).symm
    change ((κ i * Real.exp (-κ i)) / (2 * Real.pi)) *
        ∫ ψ in (0 : ℝ)..Real.pi,
          (fun ψ' ↦ ∫ χ in (0 : ℝ)..(2 * Real.pi),
            scaledSphericalIntegrand g (κ i) (β i) ψ' χ) ψ = _
    rw [hadd, mul_add]
  rw [hscale_factor]
  have hsum := hhead.add htail
  rw [add_zero] at hsum
  refine hsum.congr' (hhead_eq.mono fun i hi ↦ ?_)
  dsimp only
  rw [← hi, ← hsplit i]

/-- **High-concentration asymptotic scaling of the Kent normalizing constant (`§2.2`)**:
as `κ → ∞` and `β / κ → d` with `0 ≤ d < 1 / 2`,
`((κ * exp (-κ)) / (2 * π)) * c(κ, β) → ((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ))`. -/
theorem tendsto_kentNormConst_high_concentration
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {κ β : ι → ℝ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hκ : Tendsto κ l atTop)
    (hβ : Tendsto (fun i ↦ β i / κ i) l (𝓝 d)) :
    Tendsto (fun i ↦ ((κ i * Real.exp (-κ i)) / (2 * Real.pi)) * kentNormConst (κ i) (β i))
      l (𝓝 (((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ)))) := by
  have h := tendsto_scaled_spherical_expectation hd0 hd1 hκ hβ
    (g := fun _ ↦ (1 : ℝ)) continuous_const ⟨1, fun _ ↦ by norm_num⟩
  have h1 : ∫ u : ℝ × ℝ, bivariateNormalLimitingPDF d u * (1 : ℝ) = 1 := by
    simpa only [mul_one] using integral_bivariateNormalLimitingPDF_eq_one hd0 hd1
  rw [h1, mul_one] at h
  refine h.congr fun i ↦ ?_
  have hc_eq : kentNormConst (κ i) (β i) =
      ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
        Real.sin ψ * kentKernel (κ i) (β i) 1 (sphericalBondVec ψ χ) := by
    rw [← integral_toSphere_kentKernel_eq_kentNormConst (κ i) (β i) (Submonoid.one_mem _),
      integral_toSphere_eq_double_integral _ (continuous_kentKernel (κ i) (β i) 1)]
  simp only [scaledSphericalIntegrand, mul_one, hc_eq]

/-- **Standardized northern-hemisphere Kent density convergence (`§2.2`, Eq. (6))**:
for any `(u₁, u₂) ∈ ℝ²`, as `κ → ∞` and `β / κ → d` with `0 ≤ d < 1 / 2`, the normalized
tangent-plane pushforward density `(κ * √(1 - (u₁² + u₂²) / κ))⁻¹ * f(y_κ(u); κ, β, I)`
converges to `bivariateNormalLimitingPDF d u` (with Jacobian `√(1 - (u₁² + u₂²) / κ)⁻¹ → 1`). -/
theorem tendsto_kentPDF_standardized
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {κ β : ι → ℝ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hκ : Tendsto κ l atTop)
    (hβ : Tendsto (fun i ↦ β i / κ i) l (𝓝 d))
    (u : ℝ × ℝ) :
    Tendsto (fun i ↦
      (κ i * Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ i))⁻¹ * kentPDF (κ i) (β i) 1
        (WithLp.toLp 2 ![u.1 / Real.sqrt (κ i), u.2 / Real.sqrt (κ i),
          Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ i)])) l
      (𝓝 (bivariateNormalLimitingPDF d u)) := by
  have hm_pos : 0 < 1 - 2 * d := by linarith
  have hp_pos : 0 < 1 + 2 * d := by linarith
  have hc_lim := tendsto_kentNormConst_high_concentration hd0 hd1 hκ hβ
  have hk_lim := tendsto_kentTangentKernel hκ hβ u
  have hc_ne : ((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h_quot : Tendsto (fun i ↦
      (1 / (2 * Real.pi)) * kentTangentKernel (κ i) (β i) u /
        (((κ i * Real.exp (-κ i)) / (2 * Real.pi)) * kentNormConst (κ i) (β i))) l
      (𝓝 (bivariateNormalLimitingPDF d u)) := by
    have hlim_eq :
        (1 / (2 * Real.pi)) *
          Real.exp (-((1 - 2 * d) * u.1 ^ 2 + (1 + 2 * d) * u.2 ^ 2) / 2) /
          (((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ))) =
        bivariateNormalLimitingPDF d u := by
      rw [bivariateNormalLimitingPDF_eq hd0 hd1, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow]
      have hne : Real.sqrt ((1 - 2 * d) * (1 + 2 * d)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne, Real.pi_ne_zero]
    rw [← hlim_eq]
    exact (tendsto_const_nhds.mul hk_lim).div hc_lim hc_ne
  refine h_quot.congr' ?_
  have hev : ∀ᶠ i in l, u.1 ^ 2 + u.2 ^ 2 < κ i :=
    (tendsto_atTop.mp hκ) (u.1 ^ 2 + u.2 ^ 2 + 1) |>.mono fun i hi ↦ by linarith
  exact hev.mono fun i hi ↦ by
    have hκ_pos : 0 < κ i := lt_of_le_of_lt (by positivity) hi
    have h1r : 0 < 1 - (u.1 ^ 2 + u.2 ^ 2) / κ i := sub_pos.mpr ((div_lt_one hκ_pos).mpr hi)
    have hsqrt_ne : Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ i) ≠ 0 :=
      (Real.sqrt_pos.mpr h1r).ne'
    have hc_pos : 0 < kentNormConst (κ i) (β i) := kentNormConst_pos (κ i) (β i)
    dsimp only
    rw [kentTangentKernel_eq_kentKernel hκ_pos hi, kentPDF_def]
    have hexp_ne : Real.exp (-κ i) ≠ 0 := Real.exp_ne_zero _
    set s := Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2) / κ i)
    set k := kentKernel (κ i) (β i) 1
      (WithLp.toLp 2 ![u.1 / Real.sqrt (κ i), u.2 / Real.sqrt (κ i), s])
    set c := kentNormConst (κ i) (β i)
    field_simp [hκ_pos.ne', Real.pi_ne_zero, hsqrt_ne, hc_pos.ne', hexp_ne]

/-- **High-concentration bivariate normal weak convergence (`§2.2`, Eq. (6))**:
if `x ~ Kent(κ, β, Γ)` with `Γ ∈ O(3)` and `y = Γᵀ x`, then for every bounded continuous test
function `g : ℝ × ℝ → ℝ`, as `κ → ∞` and `β / κ → d` with `0 ≤ d < 1 / 2`,
`𝔼[g(√κ y₁, √κ y₂)] → 𝔼_{(U₁, U₂) ~ N(0, (1 - 2 d)⁻¹) ⊗ N(0, (1 + 2 d)⁻¹)}[g(U₁, U₂)]`. -/
theorem tendsto_integral_kentMeasure_standardized
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {κ β : ι → ℝ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hκ : Tendsto κ l atTop)
    (hβ : Tendsto (fun i ↦ β i / κ i) l (𝓝 d))
    {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ C : ℝ, ∀ u : ℝ × ℝ, |g u| ≤ C) :
    Tendsto (fun i ↦
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g (Real.sqrt (κ i) * ((Γᵀ *ᵥ (x : EuclideanSpace ℝ (Fin 3)).ofLp) 0),
          Real.sqrt (κ i) * ((Γᵀ *ᵥ (x : EuclideanSpace ℝ (Fin 3)).ofLp) 1))
        ∂(kentMeasure (κ i) (β i) Γ)) l
      (𝓝 (∫ u : ℝ × ℝ, g u ∂((ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 - 2 * d)⁻¹)).prod
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 + 2 * d)⁻¹))))) := by
  have hm_pos : 0 < 1 - 2 * d := by linarith
  have hp_pos : 0 < 1 + 2 * d := by linarith
  rw [integral_prod_gaussianReal_eq_integral_bivariateNormalLimitingPDF hd0 hd1 hg_cont hg_bdd]
  have hnum := tendsto_scaled_spherical_expectation hd0 hd1 hκ hβ hg_cont hg_bdd
  have hden := tendsto_kentNormConst_high_concentration hd0 hd1 hκ hβ
  have hden_ne : ((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hquot : Tendsto (fun i ↦
      (((κ i * Real.exp (-κ i)) / (2 * Real.pi)) *
        ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
          scaledSphericalIntegrand g (κ i) (β i) ψ χ) /
      (((κ i * Real.exp (-κ i)) / (2 * Real.pi)) * kentNormConst (κ i) (β i))) l
      (𝓝 (∫ u : ℝ × ℝ, bivariateNormalLimitingPDF d u * g u)) := by
    have hlim : (((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ)) *
        ∫ u : ℝ × ℝ, bivariateNormalLimitingPDF d u * g u) /
        (((1 - 2 * d) * (1 + 2 * d)) ^ (-(1 / 2 : ℝ))) =
        ∫ u : ℝ × ℝ, bivariateNormalLimitingPDF d u * g u := by
      rw [mul_div_cancel_left₀ _ hden_ne]
    rw [← hlim]
    exact hnum.div hden hden_ne
  refine hquot.congr' ?_
  have hev : ∀ᶠ i in l, 0 < κ i := tendsto_atTop.mp hκ 1 |>.mono fun i hi ↦ by linarith
  refine hev.mono fun i hκ_pos ↦ ?_
  dsimp only
  let hΓT : Γᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr
      (by simpa using (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hΓ)
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Γᵀ, hΓT⟩
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Subtype.map e fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm] at hx ⊢
      rw [LinearIsometryEquiv.norm_map]
      exact hx
  have hφ_meas : Measurable φ :=
    (e.continuous.comp continuous_subtype_val).measurable.subtype_mk
  let h_test : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun y ↦
    g (Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 0,
      Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 1)
  have hh_test_cont : Continuous h_test := by
    dsimp only [h_test]
    refine hg_cont.comp ((continuous_const.mul ?_).prodMk (continuous_const.mul ?_))
    · exact ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 ↦ ℝ) 0).comp
        continuous_subtype_val)
    · exact ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 ↦ ℝ) 1).comp
        continuous_subtype_val)
  have hmap := map_kentMeasure_transpose_mulVec (κ i) (β i) hΓ
  have hh_test_meas : AEStronglyMeasurable h_test (Measure.map φ (kentMeasure (κ i) (β i) Γ)) :=
    hh_test_cont.aestronglyMeasurable
  have h_push :
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g (Real.sqrt (κ i) * ((Γᵀ *ᵥ (x : EuclideanSpace ℝ (Fin 3)).ofLp) 0),
          Real.sqrt (κ i) * ((Γᵀ *ᵥ (x : EuclideanSpace ℝ (Fin 3)).ofLp) 1))
        ∂(kentMeasure (κ i) (β i) Γ) =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g (Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 0,
          Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 1)
        ∂(kentMeasure (κ i) (β i) 1) := by
    rw [← hmap, MeasureTheory.integral_map hφ_meas.aemeasurable hh_test_meas]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hcoe : (φ x : EuclideanSpace ℝ (Fin 3)).ofLp =
        Γᵀ *ᵥ (x : EuclideanSpace ℝ (Fin 3)).ofLp := by
      change (e (x : EuclideanSpace ℝ (Fin 3))).ofLp = _
      exact congrArg WithLp.ofLp (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨Γᵀ, hΓT⟩ _)
    simp only [h_test, hcoe]
  have hw_eq :
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g (Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 0,
          Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 1)
        ∂(kentMeasure (κ i) (β i) 1) =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (ENNReal.ofReal (kentPDF (κ i) (β i) 1 (y : EuclideanSpace ℝ (Fin 3)))).toReal •
          g (Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 0,
            Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 1)
        ∂MeasureTheory.volume.toSphere := by
    rw [kentMeasure_def]
    exact integral_withDensity_eq_integral_toReal_smul
      (f := fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ENNReal.ofReal (kentPDF (κ i) (β i) 1 (y : EuclideanSpace ℝ (Fin 3))))
      (ENNReal.measurable_ofReal.comp
        ((measurable_kentPDF (κ i) (β i) 1).comp measurable_subtype_coe))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        g (Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 0,
          Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 1))
  rw [h_push, hw_eq]
  have hdens_eq :
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (ENNReal.ofReal (kentPDF (κ i) (β i) 1 (y : EuclideanSpace ℝ (Fin 3)))).toReal •
          g (Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 0,
            Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 1)
        ∂MeasureTheory.volume.toSphere =
      (kentNormConst (κ i) (β i))⁻¹ *
        ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
          scaledSphericalIntegrand g (κ i) (β i) ψ χ := by
    have hcont_prod : Continuous fun z : EuclideanSpace ℝ (Fin 3) ↦
        kentKernel (κ i) (β i) 1 z *
          g (Real.sqrt (κ i) * z.ofLp 0, Real.sqrt (κ i) * z.ofLp 1) := by
      refine (continuous_kentKernel (κ i) (β i) 1).mul (hg_cont.comp ?_)
      exact (continuous_const.mul
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 ↦ ℝ) 0)).prodMk
        (continuous_const.mul
          (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 ↦ ℝ) 1))
    calc ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (ENNReal.ofReal (kentPDF (κ i) (β i) 1 (y : EuclideanSpace ℝ (Fin 3)))).toReal •
            g (Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 0,
              Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 1)
          ∂MeasureTheory.volume.toSphere
        = ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (kentNormConst (κ i) (β i))⁻¹ *
              (kentKernel (κ i) (β i) 1 (y : EuclideanSpace ℝ (Fin 3)) *
                g (Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 0,
                  Real.sqrt (κ i) * (y : EuclideanSpace ℝ (Fin 3)).ofLp 1))
            ∂MeasureTheory.volume.toSphere := by
          refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (kentPDF_pos (κ i) (β i) 1 _).le,
            kentPDF_def, smul_eq_mul, div_eq_inv_mul, mul_assoc]
      _ = (kentNormConst (κ i) (β i))⁻¹ *
            ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
              Real.sin ψ * (kentKernel (κ i) (β i) 1 (sphericalBondVec ψ χ) *
                g (Real.sqrt (κ i) * (sphericalBondVec ψ χ).ofLp 0,
                  Real.sqrt (κ i) * (sphericalBondVec ψ χ).ofLp 1)) := by
          rw [MeasureTheory.integral_const_mul, integral_toSphere_eq_double_integral _ hcont_prod]
      _ = (kentNormConst (κ i) (β i))⁻¹ *
            ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
              scaledSphericalIntegrand g (κ i) (β i) ψ χ := by
          congr 1
          refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
          refine intervalIntegral.integral_congr fun χ _ ↦ ?_
          simp only [scaledSphericalIntegrand, sphericalBondVec_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_assoc]
  rw [hdens_eq]
  have hc_ne : kentNormConst (κ i) (β i) ≠ 0 := (kentNormConst_pos (κ i) (β i)).ne'
  have hexp_ne : Real.exp (-κ i) ≠ 0 := Real.exp_ne_zero _
  field_simp [hκ_pos.ne', Real.pi_ne_zero, hc_ne, hexp_ne]

end Papers.arxiv_2104_13140

end
