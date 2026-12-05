/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Adamska, Łukasz Bielak, Joanna
   Janczura, Agnieszka Wyłomańska, "On the distribution of the product of two continuous random
   variables with an application to electricity market transactions. Finite and
   infinite-variance case", arXiv:2111.13487v1, https://arxiv.org/abs/2111.13487. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13487.FiniteVariance
public import Papers.arxiv_2111_13487.GaussianMixed
public import Papers.arxiv_2111_13487.Pareto
public import Mathlib.Order.Bounds.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic

/-!
# Maximum Likelihood, Method of Moments, and Scale Non-Identifiability

This module formalizes the theoretical estimation results in Section 5 of
Adamska–Bielak–Janczura–Wyłomańska (`arXiv:2111.13487v1`, `main.tex:684-690`):

* The sample product likelihood `L(Z₁, …, Z_N; Θ) = ∏ i, f_Z(Z_i; Θ)` and its log-likelihood
  equivalence for maximum-likelihood parameter estimation (`main.tex:686`).
* Closed-form method-of-moments recovery of `(σX * σY, ρ)` from `(E[Z], Var(Z))` for the product
  of a centered bivariate Gaussian vector (`main.tex:688`).
* Scale-parameter non-identifiability from product observations alone (`main.tex:690`) for
  centered bivariate Gaussian (`σX * σY`), bivariate log-normal (`σX² + σY² + 2 ρ σX σY`),
  independent Pareto (`θX * θY`), and Gaussian–Pareto (`θY * σX`) products.

## Source correspondence

* `main.tex` (`arXiv:2111.13487v1`), Section 5:
  - Eq. (`main.tex:686`): `productLikelihood`, `productLogLikelihood`,
    `isMaxOn_productLikelihood_iff_logLikelihood`.
  - Method of moments remark (`main.tex:688`): `bivGauss_zero_variance_sub_sq_mean`,
    `bivGauss_zero_scale_prod_eq_sqrt`, `bivGauss_zero_corr_eq_div_sqrt`,
    `bivGauss_zero_mom_recovery`.
  - Scale non-identifiability remark (`main.tex:690`): `gaussProductPDFReal_scale_invariant`,
    `map_mul_bivGauss_zero_scale_invariant`, `productLikelihood_gaussProduct_scale_invariant`,
    `map_mul_bivLogNormal_eq_of_eq_params`, `productLikelihood_logNormalProduct_eq_of_eq_params`,
    `indepParetoProductPDFReal_scale_invariant`, `map_mul_indepPareto_scale_invariant`,
    `productLikelihood_indepPareto_scale_invariant`, `gaussParetoPDFReal_scale_invariant`,
    `map_mul_gaussPareto_scale_invariant`, `productLikelihood_gaussPareto_scale_invariant`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_13487

/-! ### 1. Product Likelihood and Log-Likelihood Equivalence (`main.tex:686`) -/

section Likelihood

/-- Sample likelihood `L(Z₁, …, Z_N; θ) = ∏ i, f θ (z i)` of an i.i.d. sample `z : Fin N → ℝ`
under a parametric family of product densities `f : Θ → ℝ → ℝ` (`main.tex:686`). -/
def productLikelihood {Θ : Type*} {N : ℕ} (f : Θ → ℝ → ℝ) (z : Fin N → ℝ) (θ : Θ) : ℝ :=
  ∏ i : Fin N, f θ (z i)

/-- Definitional unfolding of `productLikelihood`. -/
theorem productLikelihood_def {Θ : Type*} {N : ℕ} (f : Θ → ℝ → ℝ) (z : Fin N → ℝ) (θ : Θ) :
    productLikelihood f z θ = ∏ i : Fin N, f θ (z i) := by rfl

/-- Nonnegativity of `productLikelihood` when all sample density values are nonnegative. -/
theorem productLikelihood_nonneg {Θ : Type*} {N : ℕ} {f : Θ → ℝ → ℝ} {z : Fin N → ℝ} {θ : Θ}
    (hf : ∀ i : Fin N, 0 ≤ f θ (z i)) :
    0 ≤ productLikelihood f z θ :=
  Finset.prod_nonneg fun i _ ↦ hf i

/-- Strict positivity of `productLikelihood` when all sample density values are positive. -/
theorem productLikelihood_pos {Θ : Type*} {N : ℕ} {f : Θ → ℝ → ℝ} {z : Fin N → ℝ} {θ : Θ}
    (hf : ∀ i : Fin N, 0 < f θ (z i)) :
    0 < productLikelihood f z θ :=
  Finset.prod_pos fun i _ ↦ hf i

/-- Sample log-likelihood `ℓ(Z₁, …, Z_N; θ) = ∑ i, log (f θ (z i))`. -/
def productLogLikelihood {Θ : Type*} {N : ℕ} (f : Θ → ℝ → ℝ) (z : Fin N → ℝ) (θ : Θ) : ℝ :=
  ∑ i : Fin N, Real.log (f θ (z i))

/-- Definitional unfolding of `productLogLikelihood`. -/
theorem productLogLikelihood_def {Θ : Type*} {N : ℕ} (f : Θ → ℝ → ℝ) (z : Fin N → ℝ) (θ : Θ) :
    productLogLikelihood f z θ = ∑ i : Fin N, Real.log (f θ (z i)) := by rfl

/-- On parameters where every sample density value is strictly positive, the log-likelihood equals
`Real.log (productLikelihood f z θ)`. -/
theorem productLogLikelihood_eq_log_productLikelihood {Θ : Type*} {N : ℕ} {f : Θ → ℝ → ℝ}
    {z : Fin N → ℝ} {θ : Θ} (hf : ∀ i : Fin N, 0 < f θ (z i)) :
    productLogLikelihood f z θ = Real.log (productLikelihood f z θ) := by
  rw [productLogLikelihood_def, productLikelihood_def, Real.log_prod]
  intro i _
  exact (hf i).ne'

/-- Equivalence between maximizing the likelihood and maximizing the log-likelihood over a
parameter region `S` on which sample densities are strictly positive. -/
theorem isMaxOn_productLikelihood_iff_logLikelihood {Θ : Type*} {N : ℕ} {f : Θ → ℝ → ℝ}
    {z : Fin N → ℝ} {S : Set Θ} {θ₀ : Θ} (hθ₀ : θ₀ ∈ S)
    (hpos : ∀ θ ∈ S, ∀ i : Fin N, 0 < f θ (z i)) :
    IsMaxOn (productLikelihood f z) S θ₀ ↔ IsMaxOn (productLogLikelihood f z) S θ₀ := by
  rw [isMaxOn_iff, isMaxOn_iff]
  constructor
  · intro hmax θ hθ
    rw [productLogLikelihood_eq_log_productLikelihood (hpos θ hθ),
      productLogLikelihood_eq_log_productLikelihood (hpos θ₀ hθ₀)]
    exact Real.log_le_log (productLikelihood_pos (hpos θ hθ)) (hmax θ hθ)
  · intro hmax θ hθ
    have hlog := hmax θ hθ
    rw [productLogLikelihood_eq_log_productLikelihood (hpos θ hθ),
      productLogLikelihood_eq_log_productLikelihood (hpos θ₀ hθ₀)] at hlog
    exact (Real.log_le_log_iff (productLikelihood_pos (hpos θ hθ))
      (productLikelihood_pos (hpos θ₀ hθ₀))).mp hlog

end Likelihood

/-! ### 2. Method of Moments for Centered Bivariate Gaussian Products (`main.tex:688`) -/

section MethodOfMoments

/-- For a centered bivariate Gaussian vector `(X, Y)` with standard deviations `σX, σY` and
correlation `ρ` (`|ρ| ≤ 1`), `Var(X * Y) - (E[X * Y])² = (σX * σY)²`. -/
theorem bivGauss_zero_variance_sub_sq_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {σX σY ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY ρ)) P) :
    Var[fun ω ↦ V ω 0 * V ω 1; P] - (∫ ω, V ω 0 * V ω 1 ∂P) ^ 2 = (σX * σY) ^ 2 := by
  rw [variance_mul_bivGauss hρ hV, integral_mul_bivGauss hρ hV]
  ring

/-- Method-of-moments identity for the combined scale `σX * σY` of a centered bivariate Gaussian
product: `σX * σY = √(Var(Z) - (E[Z])²)`. -/
theorem bivGauss_zero_scale_prod_eq_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY ρ)) P) :
    σX * σY = √(Var[fun ω ↦ V ω 0 * V ω 1; P] - (∫ ω, V ω 0 * V ω 1 ∂P) ^ 2) := by
  rw [bivGauss_zero_variance_sub_sq_mean hρ hV, Real.sqrt_sq (mul_pos hσX hσY).le]

/-- Method-of-moments identity for the correlation `ρ` of a centered bivariate Gaussian product:
`ρ = E[Z] / √(Var(Z) - (E[Z])²)`. -/
theorem bivGauss_zero_corr_eq_div_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ (Fin 2)} {σX σY ρ : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| ≤ 1)
    (hV : HasLaw V (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY ρ)) P) :
    ρ = (∫ ω, V ω 0 * V ω 1 ∂P) /
      √(Var[fun ω ↦ V ω 0 * V ω 1; P] - (∫ ω, V ω 0 * V ω 1 ∂P) ^ 2) := by
  rw [← bivGauss_zero_scale_prod_eq_sqrt hσX hσY hρ hV, integral_mul_bivGauss hρ hV]
  have hs : σX * σY ≠ 0 := (mul_pos hσX hσY).ne'
  field_simp [hs]
  ring

/-- Converse method-of-moments realizability: any `(m, v)` with `m² < v` determines a unique
combined scale `s = √(v - m²) > 0` and correlation `ρ = m / √(v - m²) ∈ (-1, 1)` (actually any
`|ρ| < 1` when `2 m² < v`, and always `ρ * s = m`, `s² * (1 + ρ²) = v`). In particular, whenever
`2 * m ^ 2 < v`, we have `|ρ| < 1` and the bivariate Gaussian product matches `(m, v)`. -/
theorem bivGauss_zero_mom_recovery {m v : ℝ} (h2 : 2 * m ^ 2 < v) :
    let s := √(v - m ^ 2)
    let ρ := m / √(v - m ^ 2)
    0 < s ∧ |ρ| < 1 ∧ ρ * s = m ∧ s ^ 2 * (1 + ρ ^ 2) = v := by
  have hsub : 0 < v - m ^ 2 := by nlinarith [sq_nonneg m]
  have hs : 0 < √(v - m ^ 2) := Real.sqrt_pos.mpr hsub
  have hsq : √(v - m ^ 2) ^ 2 = v - m ^ 2 := Real.sq_sqrt hsub.le
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hs, div_lt_one hs]
    have habs : |m| ^ 2 < √(v - m ^ 2) ^ 2 := by rw [sq_abs, hsq]; linarith
    nlinarith [abs_nonneg m]
  · exact div_mul_cancel₀ m hs.ne'
  · rw [div_pow, hsq]
    field_simp [hsub.ne']
    ring

end MethodOfMoments

/-! ### 3. Scale-Parameter Non-Identifiability from Product Observations (`main.tex:690`) -/

section ScaleNonIdentifiability

/-- Rescaling `(σX, σY) ↦ (c * σX, σY / c)` (`c ≠ 0`) leaves the centered bivariate Gaussian
product PDF unchanged (`main.tex:690`). -/
theorem gaussProductPDFReal_scale_invariant (σX σY ρ : ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℝ) :
    gaussProductPDFReal (c * σX) (σY / c) ρ z = gaussProductPDFReal σX σY ρ z := by
  have hprod : c * σX * (σY / c) = σX * σY := by field_simp [hc]
  simp only [gaussProductPDFReal_def]
  rw [show Real.pi * (c * σX) * (σY / c) = Real.pi * σX * σY by
    calc Real.pi * (c * σX) * (σY / c) = Real.pi * (c * σX * (σY / c)) := by ring
      _ = Real.pi * (σX * σY) := by rw [hprod]
      _ = Real.pi * σX * σY := by ring, hprod]

/-- Rescaling `(σX, σY) ↦ (c * σX, σY / c)` (`0 < c`) yields the identical product distribution
for centered bivariate Gaussian vectors (`main.tex:690`). -/
theorem map_mul_bivGauss_zero_scale_invariant {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    {V₁ : Ω₁ → EuclideanSpace ℝ (Fin 2)} {V₂ : Ω₂ → EuclideanSpace ℝ (Fin 2)}
    {σX σY ρ c : ℝ} (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1) (hc : 0 < c)
    (hV₁m : Measurable V₁) (hV₂m : Measurable V₂)
    (hV₁ : HasLaw V₁ (multivariateGaussian (bivMean 0 0) (bivGaussCov σX σY ρ)) P₁)
    (hV₂ : HasLaw V₂ (multivariateGaussian (bivMean 0 0) (bivGaussCov (c * σX) (σY / c) ρ)) P₂) :
    P₂.map (fun ω ↦ V₂ ω 0 * V₂ ω 1) = P₁.map (fun ω ↦ V₁ ω 0 * V₁ ω 1) := by
  rw [map_mul_eq_withDensity_bivGauss_zero (mul_pos hc hσX) (div_pos hσY hc) hρ hV₂m hV₂,
    map_mul_eq_withDensity_bivGauss_zero hσX hσY hρ hV₁m hV₁]
  congr 1; ext z
  rw [gaussProductPDFReal_scale_invariant σX σY ρ hc.ne' z]

/-- Identical product sample likelihood under scale rescaling `(σX, σY) ↦ (c * σX, σY / c)` for
centered bivariate Gaussian products (`main.tex:690`). -/
theorem productLikelihood_gaussProduct_scale_invariant {N : ℕ} (z : Fin N → ℝ)
    (σX σY ρ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    productLikelihood (fun p : ℝ × ℝ × ℝ ↦ gaussProductPDFReal p.1 p.2.1 p.2.2) z
      (c * σX, σY / c, ρ) =
    productLikelihood (fun p : ℝ × ℝ × ℝ ↦ gaussProductPDFReal p.1 p.2.1 p.2.2) z
      (σX, σY, ρ) := by
  simp only [productLikelihood_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact gaussProductPDFReal_scale_invariant σX σY ρ hc (z i)

/-- Bivariate log-normal product non-identifiability (`main.tex:690`): any two parameter tuples
with the same `μX + μY` and `σX² + σY² + 2 ρ σX σY` induce the identical product distribution. -/
theorem map_mul_bivLogNormal_eq_of_eq_params {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {V₁ : Ω₁ → EuclideanSpace ℝ (Fin 2)} {V₂ : Ω₂ → EuclideanSpace ℝ (Fin 2)}
    {μX₁ μY₁ σX₁ σY₁ ρ₁ μX₂ μY₂ σX₂ σY₂ ρ₂ : ℝ}
    (hρ₁ : |ρ₁| ≤ 1) (hρ₂ : |ρ₂| ≤ 1)
    (hμ : μX₁ + μY₁ = μX₂ + μY₂)
    (hvar : σX₁ ^ 2 + σY₁ ^ 2 + 2 * ρ₁ * σX₁ * σY₁ =
      σX₂ ^ 2 + σY₂ ^ 2 + 2 * ρ₂ * σX₂ * σY₂)
    (hV₁ : HasLaw V₁ (TauCeti.Probability.multivariateLogNormalMeasure
      (bivMean μX₁ μY₁) (bivGaussCov σX₁ σY₁ ρ₁)) P₁)
    (hV₂ : HasLaw V₂ (TauCeti.Probability.multivariateLogNormalMeasure
      (bivMean μX₂ μY₂) (bivGaussCov σX₂ σY₂ ρ₂)) P₂) :
    P₁.map (fun ω ↦ V₁ ω 0 * V₁ ω 1) = P₂.map (fun ω ↦ V₂ ω 0 * V₂ ω 1) := by
  rw [(hasLaw_mul_bivLogNormal hρ₁ hV₁).map_eq, (hasLaw_mul_bivLogNormal hρ₂ hV₂).map_eq, hμ]
  congr 1
  ext
  exact hvar

/-- Identical product sample likelihood for bivariate log-normal parameter tuples sharing the same
product mean `μX + μY` and product log-variance `σX² + σY² + 2 ρ σX σY` (`main.tex:690`). -/
theorem productLikelihood_logNormalProduct_eq_of_eq_params {N : ℕ} (z : Fin N → ℝ)
    {μX₁ μY₁ σX₁ σY₁ ρ₁ μX₂ μY₂ σX₂ σY₂ ρ₂ : ℝ}
    (hρ₁ : |ρ₁| ≤ 1) (hρ₂ : |ρ₂| ≤ 1)
    (hμ : μX₁ + μY₁ = μX₂ + μY₂)
    (hvar : σX₁ ^ 2 + σY₁ ^ 2 + 2 * ρ₁ * σX₁ * σY₁ =
      σX₂ ^ 2 + σY₂ ^ 2 + 2 * ρ₂ * σX₂ * σY₂) :
    productLikelihood
      (fun _ : Unit ↦ TauCeti.Probability.logNormalPDFReal (μX₁ + μY₁)
        ⟨σX₁ ^ 2 + σY₁ ^ 2 + 2 * ρ₁ * σX₁ * σY₁, bivLogNormalProdVar_nonneg σX₁ σY₁ hρ₁⟩) z () =
    productLikelihood
      (fun _ : Unit ↦ TauCeti.Probability.logNormalPDFReal (μX₂ + μY₂)
        ⟨σX₂ ^ 2 + σY₂ ^ 2 + 2 * ρ₂ * σX₂ * σY₂, bivLogNormalProdVar_nonneg σX₂ σY₂ hρ₂⟩) z () := by
  have hnn : (⟨σX₁ ^ 2 + σY₁ ^ 2 + 2 * ρ₁ * σX₁ * σY₁,
      bivLogNormalProdVar_nonneg σX₁ σY₁ hρ₁⟩ : NNReal) =
      ⟨σX₂ ^ 2 + σY₂ ^ 2 + 2 * ρ₂ * σX₂ * σY₂, bivLogNormalProdVar_nonneg σX₂ σY₂ hρ₂⟩ :=
    Subtype.ext hvar
  rw [hμ, hnn]

/-- Rescaling `(θX, θY) ↦ (c * θX, θY / c)` (`c ≠ 0`) leaves the independent Pareto product PDF
unchanged (`main.tex:690`). -/
theorem indepParetoProductPDFReal_scale_invariant (aX aY θX θY : ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℝ) :
    indepParetoProductPDFReal aX aY (c * θX) (θY / c) z =
      indepParetoProductPDFReal aX aY θX θY z := by
  have hprod : c * θX * (θY / c) = θX * θY := by field_simp [hc]
  simp only [indepParetoProductPDFReal_def, hprod]

/-- Rescaling `(θX, θY) ↦ (c * θX, θY / c)` (`0 < c`) yields the identical product distribution
for independent Pareto Type I random variables (`main.tex:690`). -/
theorem map_mul_indepPareto_scale_invariant {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ} {aX aY θX θY c : ℝ}
    (haX : 0 < aX) (haY : 0 < aY) (hθX : 0 < θX) (hθY : 0 < θY) (hc : 0 < c)
    (hXY₁ : IndepFun X₁ Y₁ P₁) (hX₁m : Measurable X₁) (hY₁m : Measurable Y₁)
    (hX₁ : HasLaw X₁ (paretoMeasure θX aX) P₁) (hY₁ : HasLaw Y₁ (paretoMeasure θY aY) P₁)
    (hXY₂ : IndepFun X₂ Y₂ P₂) (hX₂m : Measurable X₂) (hY₂m : Measurable Y₂)
    (hX₂ : HasLaw X₂ (paretoMeasure (c * θX) aX) P₂)
    (hY₂ : HasLaw Y₂ (paretoMeasure (θY / c) aY) P₂) :
    P₂.map (fun ω ↦ X₂ ω * Y₂ ω) = P₁.map (fun ω ↦ X₁ ω * Y₁ ω) := by
  rw [lemma1_indepPareto_map_mul_eq_withDensity haX haY (mul_pos hc hθX) (div_pos hθY hc)
      hXY₂ hX₂m hY₂m hX₂ hY₂,
    lemma1_indepPareto_map_mul_eq_withDensity haX haY hθX hθY hXY₁ hX₁m hY₁m hX₁ hY₁]
  congr 1; ext z
  rw [indepParetoProductPDFReal_scale_invariant aX aY θX θY hc.ne' z]

/-- Identical product sample likelihood under scale rescaling `(θX, θY) ↦ (c * θX, θY / c)` for
independent Pareto products (`main.tex:690`). -/
theorem productLikelihood_indepPareto_scale_invariant {N : ℕ} (z : Fin N → ℝ)
    (aX aY θX θY : ℝ) {c : ℝ} (hc : c ≠ 0) :
    productLikelihood (fun p : ℝ × ℝ × ℝ × ℝ ↦ indepParetoProductPDFReal p.1 p.2.1 p.2.2.1 p.2.2.2)
      z (aX, aY, c * θX, θY / c) =
    productLikelihood (fun p : ℝ × ℝ × ℝ × ℝ ↦ indepParetoProductPDFReal p.1 p.2.1 p.2.2.1 p.2.2.2)
      z (aX, aY, θX, θY) := by
  simp only [productLikelihood_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact indepParetoProductPDFReal_scale_invariant aX aY θX θY hc (z i)

/-- Rescaling `(σX, θY) ↦ (c * σX, θY / c)` (`0 < c`) leaves the Gaussian–Pareto product PDF
unchanged (`main.tex:690`). -/
theorem gaussParetoPDFReal_scale_invariant {σX aY θY c : ℝ}
    (hσX : 0 < σX) (hθY : 0 < θY) (hc : 0 < c) (z : ℝ) :
    gaussParetoPDFReal (c * σX) aY (θY / c) z = gaussParetoPDFReal σX aY θY z := by
  by_cases hz : z = 0
  · simp [hz, gaussParetoPDFReal_zero]
  · rw [gaussParetoPDFReal_of_ne_zero _ _ _ hz, gaussParetoPDFReal_of_ne_zero _ _ _ hz]
    have hprod : (θY / c) ^ aY * (c * σX) ^ aY = θY ^ aY * σX ^ aY := by
      rw [← Real.mul_rpow (div_pos hθY hc).le (mul_pos hc hσX).le,
        ← Real.mul_rpow hθY.le hσX.le]
      congr 1; field_simp [hc.ne']
    have hden : 2 * (c * σX) ^ 2 * (θY / c) ^ 2 = 2 * σX ^ 2 * θY ^ 2 := by
      field_simp [hc.ne']
    rw [mul_assoc aY, hprod, ← mul_assoc aY, hden]

/-- Rescaling `(σX, θY) ↦ (c * σX, θY / c)` (`0 < c`) yields the identical product distribution
for independent centered Gaussian and Pareto Type I random variables (`main.tex:690`). -/
theorem map_mul_gaussPareto_scale_invariant {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ} {σX aY θY c : ℝ}
    (hσX : 0 < σX) (haY : 0 < aY) (hθY : 0 < θY) (hc : 0 < c)
    (hXY₁ : IndepFun X₁ Y₁ P₁) (hX₁m : Measurable X₁) (hY₁m : Measurable Y₁)
    (hX₁ : HasLaw X₁ (gaussianReal 0 ⟨σX ^ 2, sq_nonneg σX⟩) P₁)
    (hY₁ : HasLaw Y₁ (paretoMeasure θY aY) P₁)
    (hXY₂ : IndepFun X₂ Y₂ P₂) (hX₂m : Measurable X₂) (hY₂m : Measurable Y₂)
    (hX₂ : HasLaw X₂ (gaussianReal 0 ⟨(c * σX) ^ 2, sq_nonneg (c * σX)⟩) P₂)
    (hY₂ : HasLaw Y₂ (paretoMeasure (θY / c) aY) P₂) :
    P₂.map (fun ω ↦ X₂ ω * Y₂ ω) = P₁.map (fun ω ↦ X₁ ω * Y₁ ω) := by
  rw [lemma2_gaussPareto_map_mul_eq_withDensity (mul_pos hc hσX) haY (div_pos hθY hc)
      hXY₂ hX₂m hY₂m hX₂ hY₂,
    lemma2_gaussPareto_map_mul_eq_withDensity hσX haY hθY hXY₁ hX₁m hY₁m hX₁ hY₁]
  congr 1; ext z
  rw [gaussParetoPDFReal_scale_invariant hσX hθY hc z]

/-- Identical product sample likelihood under scale rescaling `(σX, θY) ↦ (c * σX, θY / c)` for
Gaussian–Pareto products (`main.tex:690`). -/
theorem productLikelihood_gaussPareto_scale_invariant {N : ℕ} (z : Fin N → ℝ)
    {σX aY θY c : ℝ} (hσX : 0 < σX) (hθY : 0 < θY) (hc : 0 < c) :
    productLikelihood (fun p : ℝ × ℝ × ℝ ↦ gaussParetoPDFReal p.1 p.2.1 p.2.2) z
      (c * σX, aY, θY / c) =
    productLikelihood (fun p : ℝ × ℝ × ℝ ↦ gaussParetoPDFReal p.1 p.2.1 p.2.2) z
      (σX, aY, θY) := by
  simp only [productLikelihood_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact gaussParetoPDFReal_scale_invariant hσX hθY hc (z i)

end ScaleNonIdentifiability

end Papers.arxiv_2111_13487
