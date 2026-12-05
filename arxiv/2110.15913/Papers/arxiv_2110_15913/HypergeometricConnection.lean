module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Hypergeometric and Jacobi Differential Equations and Hypergeometric Frobenius Solutions

This module formalizes under standard Lean axioms Gauss's hypergeometric differential expression,
the Jacobi differential expression and its Sturm–Liouville divergence form, spectral square-root
parameters, the affine change of variables `ξ = (1 + x) / 2`, and the Frobenius fundamental systems
of the hypergeometric differential equation at `ξ = 0` and `ξ = 1` (including the logarithmic
solutions at `c = 1` and `c = a + b` with removable-singularity-guarded coefficients entire in the
upper parameters).

## Main declarations

* **Differential expressions and parameters**: `hypergeomDiffOp`, `jacobiDiffExpr`,
  `jacobiDiffExpr_eq_divergenceForm`, `hypergeomDiffOp_comp_one_sub`, `jacobiSigma`,
  `jacobiSigma_sq`, `jacobiParamA`, `jacobiParamA_add_neg`, `jacobiParamA_mul_neg`,
  `jacobiParamA_mul_jacobiSigma`, `jacobiSigma_neg_right`, `jacobiSigma_neg_left`,
  `jacobiSigma_neg_both`, `jacobiDiffExpr_comp_affine_neg`,
  `jacobiDiffExpr_eq_mul_iff_hypergeomDiffOp`.
* **Hypergeometric Frobenius solutions**: `frobeniusLogCoeff`, `frobeniusLogCoeff_eq_poly_deriv`,
  `differentiable_frobeniusLogCoeff_left`, `differentiable_frobeniusLogCoeff_right`,
  `frobeniusLogCoeff_eq_digamma`, `hgW10`, `hgW20`, `hgW20Ln`, `hgW11`, `hgW21`, `hgW21Ln`,
  `hgW11_eq_hgW10_one_sub`, `hgW21_eq_hgW20_one_sub`, `hgW21Ln_eq_hgW20Ln_one_sub`,
  `hgW20Ln_eq_tsum_digamma`, `hgW21Ln_eq_tsum_digamma`.
* **Smoothness, differential equations, Wronskians, and linear independence**:
  `contDiffOn_hgW10`, `contDiffOn_hgW20`, `contDiffOn_hgW20Ln`, `contDiffOn_hgW11`,
  `contDiffOn_hgW21`, `contDiffOn_hgW21Ln`, `hypergeomDiffOp_hgW10`, `hypergeomDiffOp_hgW20`,
  `hypergeomDiffOp_hgW20Ln`, `hypergeomDiffOp_hgW11`, `hypergeomDiffOp_hgW21`,
  `hypergeomDiffOp_hgW21Ln`, `wronskian_hgW10_hgW20`, `wronskian_hgW10_hgW20Ln`,
  `linearIndependent_hgW10_hgW20`, `linearIndependent_hgW10_hgW20Ln`,
  `linearIndependent_hgW11_hgW21`, `linearIndependent_hgW11_hgW21Ln`.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 6 (`(6.1)`) and
  Appendix A (`\lb{sA}`, lines 1362–1521):
  - `(6.1)`, `(A.1)`–`(A.3)`, `(A.12)`, `(1438)`, `(A.30)`: `hypergeomDiffOp`, `jacobiDiffExpr`,
    `jacobiDiffExpr_eq_divergenceForm`, `jacobiSigma`, `jacobiParamA`,
    `jacobiDiffExpr_comp_affine_neg`, `jacobiSigma_neg_right`, `jacobiSigma_neg_left`,
    `jacobiSigma_neg_both`.
  - `(A.5)`, `(1408)`, `(A.8)`, `(A.13a)`, `(B.10)`, `(B.1)`: `frobeniusLogCoeff`,
    `frobeniusLogCoeff_eq_digamma`, `hgW10`, `hgW20`, `hgW20Ln`, `hgW11`, `hgW21`, `hgW21Ln`,
    smoothness, differential equations, Abel Wronskians, and linear independence on `Set.Ioo 0 1`.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Hypergeometric and Jacobi Differential Operators and Parameters -/

/-- Gauss's second-order hypergeometric differential operator
`ξ (1 - ξ) w''(ξ) + (c - (a + b + 1) ξ) w'(ξ) - a b w(ξ)` acting on `w : ℝ → ℂ`. -/
def hypergeomDiffOp (a b c : ℂ) (w : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (ξ * (1 - ξ) : ℂ) * deriv (deriv w) ξ + (c - (a + b + 1) * ξ) * deriv w ξ - a * b * w ξ

/-- Definitional expansion of `hypergeomDiffOp`. -/
theorem hypergeomDiffOp_def (a b c : ℂ) (w : ℝ → ℂ) (ξ : ℝ) :
    hypergeomDiffOp a b c w ξ =
      (ξ * (1 - ξ) : ℂ) * deriv (deriv w) ξ + (c - (a + b + 1) * ξ) * deriv w ξ - a * b * w ξ :=
  rfl

/-- Pointwise evaluation of `hypergeomDiffOp`. -/
@[simp, grind =]
theorem hypergeomDiffOp_apply (a b c : ℂ) (w : ℝ → ℂ) (ξ : ℝ) :
    hypergeomDiffOp a b c w ξ =
      (ξ * (1 - ξ) : ℂ) * deriv (deriv w) ξ + (c - (a + b + 1) * ξ) * deriv w ξ - a * b * w ξ :=
  rfl

/-- The Jacobi differential expression `-(1 - x^2) y''(x) + (α - β + (α + β + 2) x) y'(x)`. -/
def jacobiDiffExpr (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((1 - x ^ 2 : ℝ) : ℂ) * deriv (deriv y) x +
    ((α - β + (α + β + 2) * x : ℝ) : ℂ) * deriv y x

/-- Definitional expansion of `jacobiDiffExpr`. -/
theorem jacobiDiffExpr_def (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) :
    jacobiDiffExpr α β y x = -((1 - x ^ 2 : ℝ) : ℂ) * deriv (deriv y) x +
      ((α - β + (α + β + 2) * x : ℝ) : ℂ) * deriv y x := rfl

/-- Pointwise evaluation of `jacobiDiffExpr`. -/
@[simp, grind =]
theorem jacobiDiffExpr_apply (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) :
    jacobiDiffExpr α β y x = -((1 - x ^ 2 : ℝ) : ℂ) * deriv (deriv y) x +
      ((α - β + (α + β + 2) * x : ℝ) : ℂ) * deriv y x := rfl

/-- Equivalence of `jacobiDiffExpr` with the Sturm–Liouville divergence form
`-(1 - x)^(-α) (1 + x)^(-β) ((1 - x)^(α + 1) (1 + x)^(β + 1) y'(x))'` on `(-1, 1)`. -/
theorem jacobiDiffExpr_eq_divergenceForm (α β : ℝ) {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ 2 y (Ioo (-1) 1)) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    jacobiDiffExpr α β y x =
      -(((1 - x) ^ (-α) * (1 + x) ^ (-β) : ℝ) : ℂ) *
        deriv (fun t ↦ (((1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) : ℝ) : ℂ) * deriv y t) x := by
  have hdy : DifferentiableAt ℝ (deriv y) x :=
    ((hy.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).differentiableOn one_ne_zero x
      hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (α + 1)) (-(α + 1) * (1 - x) ^ α) x :=
    ((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl h1x.ne')).comp x
      ((hasDerivAt_id x).const_sub 1)).congr_deriv (by rw [add_sub_cancel_right]; ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (β + 1)) ((β + 1) * (1 + x) ^ β) x :=
    ((Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl hx1.ne')).comp x
      ((hasDerivAt_id x).const_add 1)).congr_deriv (by rw [add_sub_cancel_right]; ring)
  have hdp : HasDerivAt (fun t : ℝ ↦ (((1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) : ℝ) : ℂ))
      ((((-(α + 1) * (1 - x) ^ α) * (1 + x) ^ (β + 1) +
        (1 - x) ^ (α + 1) * ((β + 1) * (1 + x) ^ β) : ℝ) : ℂ)) x :=
    (hd1.mul hd2).ofReal_comp
  have hd_prod : HasDerivAt
      (fun t : ℝ ↦ (((1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) : ℝ) : ℂ) * deriv y t)
      ((((-(α + 1) * (1 - x) ^ α) * (1 + x) ^ (β + 1) +
        (1 - x) ^ (α + 1) * ((β + 1) * (1 + x) ^ β) : ℝ) : ℂ) * deriv y x +
        (((1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) : ℝ) : ℂ) * deriv (deriv y) x) x :=
    hdp.mul hdy.hasDerivAt
  rw [hd_prod.deriv, jacobiDiffExpr_apply]
  have hr1 : (1 - x) ^ (-α) * (1 - x) ^ α = 1 := by
    rw [← Real.rpow_add h1x, neg_add_cancel, Real.rpow_zero]
  have hr2 : (1 + x) ^ (-β) * (1 + x) ^ β = 1 := by
    rw [← Real.rpow_add hx1, neg_add_cancel, Real.rpow_zero]
  have hc1 : ((((1 - x) ^ (-α) * (1 + x) ^ (-β)) *
      ((-(α + 1) * (1 - x) ^ α) * (1 + x) ^ (β + 1) +
        (1 - x) ^ (α + 1) * ((β + 1) * (1 + x) ^ β)) : ℝ) : ℂ) =
      -((α - β + (α + β + 2) * x : ℝ) : ℂ) := by
    exact_mod_cast (by
      rw [Real.rpow_add_one h1x.ne', Real.rpow_add_one hx1.ne']
      calc ((1 - x) ^ (-α) * (1 + x) ^ (-β)) *
            ((-(α + 1) * (1 - x) ^ α) * ((1 + x) ^ β * (1 + x)) +
              ((1 - x) ^ α * (1 - x)) * ((β + 1) * (1 + x) ^ β))
          = ((1 - x) ^ (-α) * (1 - x) ^ α) * ((1 + x) ^ (-β) * (1 + x) ^ β) *
              (-(α + 1) * (1 + x) + (1 - x) * (β + 1)) := by ring
        _ = -(α - β + (α + β + 2) * x) := by rw [hr1, hr2]; ring)
  have hc2 : ((((1 - x) ^ (-α) * (1 + x) ^ (-β)) *
      ((1 - x) ^ (α + 1) * (1 + x) ^ (β + 1)) : ℝ) : ℂ) = ((1 - x ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (by
      rw [Real.rpow_add_one h1x.ne', Real.rpow_add_one hx1.ne']
      calc ((1 - x) ^ (-α) * (1 + x) ^ (-β)) * (((1 - x) ^ α * (1 - x)) * ((1 + x) ^ β * (1 + x)))
          = ((1 - x) ^ (-α) * (1 - x) ^ α) * ((1 + x) ^ (-β) * (1 + x) ^ β) *
              ((1 - x) * (1 + x)) := by ring
        _ = 1 - x ^ 2 := by rw [hr1, hr2]; ring)
  push_cast at hc1 hc2 ⊢
  linear_combination deriv y x * hc1 + deriv (deriv y) x * hc2

/-- Endpoint reflection `ξ ↦ 1 - ξ` transforms `hypergeomDiffOp a b c` into
`hypergeomDiffOp a b (a + b - c + 1)` evaluated at `1 - ξ`. -/
theorem hypergeomDiffOp_comp_one_sub (a b c : ℂ) (w : ℝ → ℂ) (ξ : ℝ) :
    hypergeomDiffOp a b c (fun t ↦ w (1 - t)) ξ =
      hypergeomDiffOp a b (a + b - c + 1) w (1 - ξ) := by
  have hd1 : deriv (fun t : ℝ ↦ w (1 - t)) = -fun t ↦ deriv w (1 - t) :=
    funext fun t ↦ deriv_comp_const_sub w 1 t
  have hd2 : deriv (deriv (fun t : ℝ ↦ w (1 - t))) ξ = deriv (deriv w) (1 - ξ) := by
    rw [hd1, deriv.neg, deriv_comp_const_sub (deriv w) 1 ξ, neg_neg]
  rw [hypergeomDiffOp_apply, hypergeomDiffOp_apply, hd2, congrFun hd1 ξ, Pi.neg_apply]
  push_cast; ring

/-- The Jacobi spectral square-root parameter `σ_{α, β}(z) = ((1 + α + β)^2 + 4 z) ^ (1 / 2)`. -/
def jacobiSigma (α β : ℝ) (z : ℂ) : ℂ :=
  (((1 + α + β : ℝ) : ℂ) ^ 2 + 4 * z) ^ (1 / 2 : ℂ)

/-- Definitional expansion of `jacobiSigma`. -/
theorem jacobiSigma_def (α β : ℝ) (z : ℂ) :
    jacobiSigma α β z = (((1 + α + β : ℝ) : ℂ) ^ 2 + 4 * z) ^ (1 / 2 : ℂ) := rfl

/-- Pointwise evaluation of `jacobiSigma`. -/
@[simp, grind =]
theorem jacobiSigma_apply (α β : ℝ) (z : ℂ) :
    jacobiSigma α β z = (((1 + α + β : ℝ) : ℂ) ^ 2 + 4 * z) ^ (1 / 2 : ℂ) := rfl

/-- Squaring `jacobiSigma α β z` recovers `((1 + α + β)^2 + 4 z)` unconditionally on `ℂ`. -/
theorem jacobiSigma_sq (α β : ℝ) (z : ℂ) :
    jacobiSigma α β z ^ 2 = ((1 + α + β : ℝ) : ℂ) ^ 2 + 4 * z := by
  rw [jacobiSigma_apply]
  set w : ℂ := ((1 + α + β : ℝ) : ℂ) ^ 2 + 4 * z
  by_cases hw : w = 0
  · rw [hw, Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0), zero_pow two_ne_zero]
  · rw [sq, ← Complex.cpow_add _ _ hw, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]

/-- The affine hypergeometric upper parameter `a_{μ, ν, σ} = (1 + μ + ν + σ) / 2`. -/
def jacobiParamA (μ ν σ : ℂ) : ℂ := (1 + μ + ν + σ) / 2

/-- Definitional expansion of `jacobiParamA`. -/
theorem jacobiParamA_def (μ ν σ : ℂ) : jacobiParamA μ ν σ = (1 + μ + ν + σ) / 2 := rfl

/-- Pointwise evaluation of `jacobiParamA`. -/
@[simp, grind =]
theorem jacobiParamA_apply (μ ν σ : ℂ) : jacobiParamA μ ν σ = (1 + μ + ν + σ) / 2 := rfl

/-- Sum identity `jacobiParamA μ ν σ + jacobiParamA μ ν (-σ) = 1 + μ + ν`. -/
theorem jacobiParamA_add_neg (μ ν σ : ℂ) :
    jacobiParamA μ ν σ + jacobiParamA μ ν (-σ) = 1 + μ + ν := by
  simp only [jacobiParamA_apply]; ring

/-- Product identity `jacobiParamA μ ν σ * jacobiParamA μ ν (-σ) = ((1 + μ + ν)^2 - σ^2) / 4`. -/
theorem jacobiParamA_mul_neg (μ ν σ : ℂ) :
    jacobiParamA μ ν σ * jacobiParamA μ ν (-σ) = ((1 + μ + ν) ^ 2 - σ ^ 2) / 4 := by
  simp only [jacobiParamA_apply]; ring

/-- Product identity `jacobiParamA α β (σ_{α,β}(z)) * jacobiParamA α β (-σ_{α,β}(z)) = -z`. -/
theorem jacobiParamA_mul_jacobiSigma (α β : ℝ) (z : ℂ) :
    jacobiParamA α β (jacobiSigma α β z) * jacobiParamA α β (-jacobiSigma α β z) = -z := by
  rw [jacobiParamA_mul_neg, jacobiSigma_sq]; push_cast; ring

/-- Parameter-shift invariance `σ_{α, β}(z) = σ_{α, -β}(z + (1 + α) β)`. -/
theorem jacobiSigma_neg_right (α β : ℝ) (z : ℂ) :
    jacobiSigma α β z = jacobiSigma α (-β) (z + ((1 + α) * β : ℝ)) := by
  simp only [jacobiSigma_apply]; congr 1; push_cast; ring

/-- Parameter-shift invariance `σ_{α, β}(z) = σ_{-α, β}(z + (1 + β) α)`. -/
theorem jacobiSigma_neg_left (α β : ℝ) (z : ℂ) :
    jacobiSigma α β z = jacobiSigma (-α) β (z + ((1 + β) * α : ℝ)) := by
  simp only [jacobiSigma_apply]; congr 1; push_cast; ring

/-- Parameter-shift invariance `σ_{α, β}(z) = σ_{-α, -β}(z + (α + β))`. -/
theorem jacobiSigma_neg_both (α β : ℝ) (z : ℂ) :
    jacobiSigma α β z = jacobiSigma (-α) (-β) (z + (α + β : ℝ)) := by
  simp only [jacobiSigma_apply]; congr 1; push_cast; ring

private lemma deriv_comp_affine {c d : ℝ} (hc : c ≠ 0) (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun t : ℝ ↦ f (c * t + d)) x = (c : ℂ) * deriv f (c * x + d) := by
  by_cases hf : DifferentiableAt ℝ f (c * x + d)
  · have hd := hf.hasDerivAt.scomp x (((hasDerivAt_id x).const_mul c).add_const d)
    rw [mul_one, Complex.real_smul] at hd; exact hd.deriv
  · have hnf : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ f (c * t + d)) x := fun hg ↦ by
      have hg' : DifferentiableAt ℝ (fun t : ℝ ↦ f (c * t + d))
          (c⁻¹ * (c * x + d) - c⁻¹ * d) := by
        rwa [show c⁻¹ * (c * x + d) - c⁻¹ * d = x by field_simp [hc]; ring]
      have hcomp : DifferentiableAt ℝ f (c * x + d) :=
        (hg'.comp (c * x + d) ((differentiableAt_id.const_mul c⁻¹).sub_const
          (c⁻¹ * d))).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
            dsimp only [Function.comp_apply, id_eq]; congr 1; field_simp [hc]; ring)
      exact hf hcomp
    rw [deriv_zero_of_not_differentiableAt hnf, deriv_zero_of_not_differentiableAt hf, mul_zero]

/-- Change-of-variables equivalence `ξ = (1 + x) / 2` transforming `(τ_{α, β} - z) (w ∘ ξ)` into
`-hypergeomDiffOp a_+ a_- (1 + β) w (ξ)`. -/
theorem jacobiDiffExpr_comp_affine_neg (α β : ℝ) (z : ℂ) (w : ℝ → ℂ) (x : ℝ) :
    jacobiDiffExpr α β (fun t ↦ w ((1 + t) / 2)) x - z * w ((1 + x) / 2) =
      -hypergeomDiffOp (jacobiParamA α β (jacobiSigma α β z))
        (jacobiParamA α β (-jacobiSigma α β z)) (1 + β) w ((1 + x) / 2) := by
  have hrew : (fun t : ℝ ↦ w ((1 + t) / 2)) = fun t ↦ w ((1 / 2 : ℝ) * t + (1 / 2 : ℝ)) := by
    ext t; congr 1; ring
  have hd1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ w ((1 + s) / 2)) t =
      (1 / 2 : ℂ) * deriv w ((1 + t) / 2) := fun t ↦ by
    rw [hrew, deriv_comp_affine (by norm_num : (1 / 2 : ℝ) ≠ 0) w t]; push_cast; congr 2; ring
  have hd2 : deriv (deriv (fun s : ℝ ↦ w ((1 + s) / 2))) x =
      (1 / 4 : ℂ) * deriv (deriv w) ((1 + x) / 2) := by
    have hfun : deriv (fun s : ℝ ↦ w ((1 + s) / 2)) =
        fun t ↦ (1 / 2 : ℂ) * deriv w ((1 / 2 : ℝ) * t + (1 / 2 : ℝ)) := by
      ext t; rw [hd1 t]; congr 2; ring
    rw [hfun, deriv_const_mul_field, deriv_comp_affine (by norm_num : (1 / 2 : ℝ) ≠ 0) (deriv w) x]
    push_cast; rw [show (1 / 2 : ℝ) * x + 1 / 2 = (1 + x) / 2 by ring]; ring
  rw [jacobiDiffExpr_apply, hypergeomDiffOp_apply, hd2, hd1 x, jacobiParamA_add_neg,
    jacobiParamA_mul_jacobiSigma]
  push_cast; ring

/-- Solution equivalence between `(τ_{α, β} - z) (w ∘ ((1 + ·) / 2)) = 0` at `x` and Gauss's
hypergeometric differential equation at `(1 + x) / 2`. -/
theorem jacobiDiffExpr_eq_mul_iff_hypergeomDiffOp (α β : ℝ) (z : ℂ) (w : ℝ → ℂ) (x : ℝ) :
    jacobiDiffExpr α β (fun t ↦ w ((1 + t) / 2)) x = z * w ((1 + x) / 2) ↔
      hypergeomDiffOp (jacobiParamA α β (jacobiSigma α β z))
        (jacobiParamA α β (-jacobiSigma α β z)) (1 + β) w ((1 + x) / 2) = 0 := by
  rw [← sub_eq_zero, jacobiDiffExpr_comp_affine_neg, neg_eq_zero]

/-! ### 2. Frobenius Solutions of the Hypergeometric Differential Equation -/

/-- Removable-singularity-guarded logarithmic Frobenius coefficient at `c = 1`, defined via the
polynomial Pochhammer derivative at `w = 0` so that it remains entire in `(a, b) ∈ ℂ²` across all
nonpositive integer parameters `a = -k` or `b = -k`. -/
def frobeniusLogCoeff (a b : ℂ) (n : ℕ) : ℂ :=
  deriv (fun w : ℂ ↦ (ascPochhammer ℂ n).eval (a + w) * (ascPochhammer ℂ n).eval (b + w)) 0 -
    2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b

/-- Definitional expansion of `frobeniusLogCoeff`. -/
theorem frobeniusLogCoeff_def (a b : ℂ) (n : ℕ) :
    frobeniusLogCoeff a b n =
      deriv (fun w : ℂ ↦ (ascPochhammer ℂ n).eval (a + w) * (ascPochhammer ℂ n).eval (b + w)) 0 -
        2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
          (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b := rfl

/-- At `n = 0`, `frobeniusLogCoeff a b 0 = 0` for all `a, b : ℂ`. -/
@[simp, grind =]
theorem frobeniusLogCoeff_zero (a b : ℂ) : frobeniusLogCoeff a b 0 = 0 := by
  simp [frobeniusLogCoeff_def]

/-- Upper-parameter symmetry `frobeniusLogCoeff a b n = frobeniusLogCoeff b a n`. -/
theorem frobeniusLogCoeff_symm (a b : ℂ) (n : ℕ) :
    frobeniusLogCoeff a b n = frobeniusLogCoeff b a n := by
  rw [frobeniusLogCoeff_def, frobeniusLogCoeff_def]
  have hfun : (fun w : ℂ ↦ (ascPochhammer ℂ n).eval (a + w) * (ascPochhammer ℂ n).eval (b + w)) =
      fun w : ℂ ↦ (ascPochhammer ℂ n).eval (b + w) * (ascPochhammer ℂ n).eval (a + w) :=
    funext fun _ ↦ mul_comm _ _
  rw [hfun]; ring

private lemma hasDerivAt_ascPochhammer_add (a : ℂ) (n : ℕ) (w : ℂ) :
    HasDerivAt (fun u : ℂ ↦ (ascPochhammer ℂ n).eval (a + u))
      ((ascPochhammer ℂ n).derivative.eval (a + w)) w := by
  have hd : HasDerivAt (fun u : ℂ ↦ (ascPochhammer ℂ n).eval (a + u))
      ((ascPochhammer ℂ n).derivative.eval (a + w) * 1) w :=
    ((ascPochhammer ℂ n).hasDerivAt (a + w)).comp w ((hasDerivAt_id w).const_add a)
  exact hd.congr_deriv (mul_one _)

/-- Explicit polynomial-derivative representation of `frobeniusLogCoeff`, exhibiting it as a
bivariate polynomial in `(a, b)`. -/
theorem frobeniusLogCoeff_eq_poly_deriv (a b : ℂ) (n : ℕ) :
    frobeniusLogCoeff a b n =
      (ascPochhammer ℂ n).derivative.eval a * (ascPochhammer ℂ n).eval b +
        (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).derivative.eval b -
        2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
          (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b := by
  have hd : HasDerivAt
      (fun w : ℂ ↦ (ascPochhammer ℂ n).eval (a + w) * (ascPochhammer ℂ n).eval (b + w))
      ((ascPochhammer ℂ n).derivative.eval (a + 0) * (ascPochhammer ℂ n).eval (b + 0) +
        (ascPochhammer ℂ n).eval (a + 0) * (ascPochhammer ℂ n).derivative.eval (b + 0)) 0 :=
    (hasDerivAt_ascPochhammer_add a n 0).mul (hasDerivAt_ascPochhammer_add b n 0)
  rw [frobeniusLogCoeff_def, hd.deriv]; simp only [add_zero]

/-- Entireness of `frobeniusLogCoeff` in its first complex parameter. -/
theorem differentiable_frobeniusLogCoeff_left (b : ℂ) (n : ℕ) :
    Differentiable ℂ (fun a : ℂ ↦ frobeniusLogCoeff a b n) := by
  rw [funext fun a ↦ frobeniusLogCoeff_eq_poly_deriv a b n]
  exact (((ascPochhammer ℂ n).derivative.differentiable.mul_const _).add
    ((ascPochhammer ℂ n).differentiable.mul_const _)).sub
    (((ascPochhammer ℂ n).differentiable.const_mul _).mul_const _)

/-- Entireness of `frobeniusLogCoeff` in its second complex parameter. -/
theorem differentiable_frobeniusLogCoeff_right (a : ℂ) (n : ℕ) :
    Differentiable ℂ (fun b : ℂ ↦ frobeniusLogCoeff a b n) := by
  rw [funext fun b ↦ frobeniusLogCoeff_symm a b n]
  exact differentiable_frobeniusLogCoeff_left a n

private lemma ascPochhammer_derivative_eval_eq {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (n : ℕ) :
    (ascPochhammer ℂ n).derivative.eval a =
      (ascPochhammer ℂ n).eval a * ∑ k ∈ Finset.range n, (a + k)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have han : a + (n : ℂ) ≠ 0 := fun h ↦ ha n (eq_neg_of_add_eq_zero_left h)
    rw [ascPochhammer_succ_right, derivative_mul, eval_add, eval_mul, eval_mul, ih,
      derivative_add, derivative_X, derivative_natCast, add_zero, eval_one, mul_one,
      eval_mul, eval_add, eval_X, eval_natCast, Finset.sum_range_succ]
    field_simp [han]

/-- Away from nonpositive integer poles (`a, b ∉ -ℕ₀`), `frobeniusLogCoeff a b n` coincides with
`(a)_n (b)_n [ψ(a + n) - ψ(a) + ψ(b + n) - ψ(b) - 2 ψ(n + 1) - 2 γ_E]`. -/
theorem frobeniusLogCoeff_eq_digamma {a b : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ))
    (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) (n : ℕ) :
    frobeniusLogCoeff a b n =
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
        (Complex.digamma (a + n) - Complex.digamma a + Complex.digamma (b + n) -
          Complex.digamma b - 2 * Complex.digamma (n + 1) -
          2 * (Real.eulerMascheroniConstant : ℂ)) := by
  have hda : ∑ k ∈ Finset.range n, (a + k)⁻¹ = Complex.digamma (a + n) - Complex.digamma a := by
    linear_combination -(Complex.digamma_apply_add_nat ha n)
  have hdb : ∑ k ∈ Finset.range n, (b + k)⁻¹ = Complex.digamma (b + n) - Complex.digamma b := by
    linear_combination -(Complex.digamma_apply_add_nat hb n)
  have hdn : (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) =
      Complex.digamma (n + 1) + (Real.eulerMascheroniConstant : ℂ) := by
    rw [Complex.digamma_nat_add_one n, harmonic]; push_cast; ring
  rw [frobeniusLogCoeff_eq_poly_deriv, ascPochhammer_derivative_eval_eq ha n,
    ascPochhammer_derivative_eval_eq hb n, hda, hdb, hdn]
  ring

/-- First Frobenius solution near `ξ = 0`: `w_{1,0}(ξ) = ₂F₁(a, b; c; ξ)`. -/
def hgW10 (a b c : ℂ) (ξ : ℝ) : ℂ := ordinaryHypergeometric a b c (ξ : ℂ)

/-- Definitional expansion of `hgW10`. -/
theorem hgW10_def (a b c : ℂ) (ξ : ℝ) : hgW10 a b c ξ = ordinaryHypergeometric a b c (ξ : ℂ) := rfl

/-- Pointwise evaluation of `hgW10`. -/
@[simp, grind =]
theorem hgW10_apply (a b c : ℂ) (ξ : ℝ) :
    hgW10 a b c ξ = ordinaryHypergeometric a b c (ξ : ℂ) := rfl

/-- Second Frobenius solution near `ξ = 0`:
`w_{2,0}(ξ) = ξ ^ (1 - c) * ₂F₁(a - c + 1, b - c + 1; 2 - c; ξ)`. -/
def hgW20 (a b c : ℂ) (ξ : ℝ) : ℂ :=
  (ξ : ℂ) ^ (1 - c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) (ξ : ℂ)

/-- Definitional expansion of `hgW20`. -/
theorem hgW20_def (a b c : ℂ) (ξ : ℝ) :
    hgW20 a b c ξ =
      (ξ : ℂ) ^ (1 - c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) (ξ : ℂ) := rfl

/-- Pointwise evaluation of `hgW20`. -/
@[simp, grind =]
theorem hgW20_apply (a b c : ℂ) (ξ : ℝ) :
    hgW20 a b c ξ =
      (ξ : ℂ) ^ (1 - c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) (ξ : ℂ) := rfl

/-- Logarithmic second Frobenius solution near `ξ = 0` at `c = 1`:
`w_{2,0}^{ln}(ξ) = ₂F₁(a, b; 1; ξ) * log ξ + ∑' n, frobeniusLogCoeff a b n / (n!)^2 * ξ^n`. -/
def hgW20Ln (a b : ℂ) (ξ : ℝ) : ℂ :=
  ordinaryHypergeometric a b 1 (ξ : ℂ) * Real.log ξ +
    ∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n

/-- Definitional expansion of `hgW20Ln`. -/
theorem hgW20Ln_def (a b : ℂ) (ξ : ℝ) :
    hgW20Ln a b ξ = ordinaryHypergeometric a b 1 (ξ : ℂ) * Real.log ξ +
      ∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n := rfl

/-- Pointwise evaluation of `hgW20Ln`. -/
@[simp, grind =]
theorem hgW20Ln_apply (a b : ℂ) (ξ : ℝ) :
    hgW20Ln a b ξ = ordinaryHypergeometric a b 1 (ξ : ℂ) * Real.log ξ +
      ∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n := rfl

/-- First Frobenius solution near `ξ = 1`: `w_{1,1}(ξ) = ₂F₁(a, b; a + b - c + 1; 1 - ξ)`. -/
def hgW11 (a b c : ℂ) (ξ : ℝ) : ℂ :=
  ordinaryHypergeometric a b (a + b - c + 1) ((1 - ξ : ℝ) : ℂ)

/-- Definitional expansion of `hgW11`. -/
theorem hgW11_def (a b c : ℂ) (ξ : ℝ) :
    hgW11 a b c ξ = ordinaryHypergeometric a b (a + b - c + 1) ((1 - ξ : ℝ) : ℂ) := rfl

/-- Pointwise evaluation of `hgW11`. -/
@[simp, grind =]
theorem hgW11_apply (a b c : ℂ) (ξ : ℝ) :
    hgW11 a b c ξ = ordinaryHypergeometric a b (a + b - c + 1) ((1 - ξ : ℝ) : ℂ) := rfl

/-- Second Frobenius solution near `ξ = 1`:
`w_{2,1}(ξ) = (1 - ξ) ^ (c - a - b) * ₂F₁(c - a, c - b; c - a - b + 1; 1 - ξ)`. -/
def hgW21 (a b c : ℂ) (ξ : ℝ) : ℂ :=
  ((1 - ξ : ℝ) : ℂ) ^ (c - a - b) *
    ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) ((1 - ξ : ℝ) : ℂ)

/-- Definitional expansion of `hgW21`. -/
theorem hgW21_def (a b c : ℂ) (ξ : ℝ) :
    hgW21 a b c ξ = ((1 - ξ : ℝ) : ℂ) ^ (c - a - b) *
      ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) ((1 - ξ : ℝ) : ℂ) := rfl

/-- Pointwise evaluation of `hgW21`. -/
@[simp, grind =]
theorem hgW21_apply (a b c : ℂ) (ξ : ℝ) :
    hgW21 a b c ξ = ((1 - ξ : ℝ) : ℂ) ^ (c - a - b) *
      ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) ((1 - ξ : ℝ) : ℂ) := rfl

/-- Logarithmic second Frobenius solution near `ξ = 1` at `c = a + b`:
`w_{2,1}^{ln}(ξ) = ₂F₁(a, b; 1; 1 - ξ) * log(1 - ξ) +`
`∑' n, frobeniusLogCoeff a b n / (n!)^2 * (1 - ξ)^n`. -/
def hgW21Ln (a b : ℂ) (ξ : ℝ) : ℂ :=
  ordinaryHypergeometric a b 1 ((1 - ξ : ℝ) : ℂ) * Real.log (1 - ξ) +
    ∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * ((1 - ξ : ℝ) : ℂ) ^ n

/-- Definitional expansion of `hgW21Ln`. -/
theorem hgW21Ln_def (a b : ℂ) (ξ : ℝ) :
    hgW21Ln a b ξ = ordinaryHypergeometric a b 1 ((1 - ξ : ℝ) : ℂ) * Real.log (1 - ξ) +
      ∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * ((1 - ξ : ℝ) : ℂ) ^ n := rfl

/-- Pointwise evaluation of `hgW21Ln`. -/
@[simp, grind =]
theorem hgW21Ln_apply (a b : ℂ) (ξ : ℝ) :
    hgW21Ln a b ξ = ordinaryHypergeometric a b 1 ((1 - ξ : ℝ) : ℂ) * Real.log (1 - ξ) +
      ∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * ((1 - ξ : ℝ) : ℂ) ^ n := rfl

/-- Reflection symmetry `hgW11 a b c ξ = hgW10 a b (a + b - c + 1) (1 - ξ)`. -/
theorem hgW11_eq_hgW10_one_sub (a b c : ℂ) (ξ : ℝ) :
    hgW11 a b c ξ = hgW10 a b (a + b - c + 1) (1 - ξ) := rfl

/-- Reflection symmetry `hgW21 a b c ξ = hgW20 a b (a + b - c + 1) (1 - ξ)`. -/
theorem hgW21_eq_hgW20_one_sub (a b c : ℂ) (ξ : ℝ) :
    hgW21 a b c ξ = hgW20 a b (a + b - c + 1) (1 - ξ) := by
  rw [hgW21_apply, hgW20_apply, ordinaryHypergeometric_symm (c - a) (c - b)]; congr 2 <;> ring

/-- Reflection symmetry `hgW21Ln a b ξ = hgW20Ln a b (1 - ξ)`. -/
theorem hgW21Ln_eq_hgW20Ln_one_sub (a b : ℂ) (ξ : ℝ) :
    hgW21Ln a b ξ = hgW20Ln a b (1 - ξ) := rfl

private lemma norm_ascPochhammer_eval_le (a : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval (‖a‖ + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hle : ‖a + (n : ℂ)‖ ≤ (‖a‖ + 1) + (n : ℝ) := by
      have h1 := norm_add_le a (n : ℂ); rw [Complex.norm_natCast] at h1; linarith
    exact mul_le_mul ih hle (norm_nonneg _) (ascPochhammer_pos n (‖a‖ + 1) (by positivity)).le

private lemma norm_ascPochhammer_deriv_eval_le (a : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).derivative.eval a‖ ≤
      (n : ℝ) * (ascPochhammer ℝ n).eval (‖a‖ + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, derivative_mul, eval_add, eval_mul, eval_mul,
      derivative_add, derivative_X, derivative_natCast, add_zero, eval_one, mul_one,
      eval_add, eval_X, eval_natCast, ascPochhammer_succ_eval, Nat.cast_succ]
    have hpos := (ascPochhammer_pos n (‖a‖ + 1) (by positivity)).le
    have h1 : ‖a + (n : ℂ)‖ ≤ ‖a‖ + 1 + (n : ℝ) := by
      have h := norm_add_le a (n : ℂ); rw [Complex.norm_natCast] at h; linarith
    refine ((norm_add_le _ _).trans (by rw [norm_mul])).trans ?_
    calc ‖(ascPochhammer ℂ n).derivative.eval a‖ * ‖a + (n : ℂ)‖ + ‖(ascPochhammer ℂ n).eval a‖
        ≤ ((n : ℝ) * (ascPochhammer ℝ n).eval (‖a‖ + 1)) * (‖a‖ + 1 + (n : ℝ)) +
            (ascPochhammer ℝ n).eval (‖a‖ + 1) * (‖a‖ + 1 + (n : ℝ)) :=
          add_le_add (mul_le_mul ih h1 (norm_nonneg _) (by positivity))
            ((norm_ascPochhammer_eval_le a n).trans
              (le_mul_of_one_le_right hpos
                (by linarith [norm_nonneg a, Nat.cast_nonneg (α := ℝ) n])))
      _ = ((n : ℝ) + 1) * ((ascPochhammer ℝ n).eval (‖a‖ + 1) * (‖a‖ + 1 + (n : ℝ))) := by ring

private lemma norm_frobeniusLogCoeff_div_le (a b : ℂ) (n : ℕ) :
    ‖frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2)‖ ≤
      4 * (n : ℝ) * ordinaryHypergeometricCoefficient (‖a‖ + 1) (‖b‖ + 1) (1 : ℝ) n := by
  have h1_eval : (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := ascPochhammer_eval_one ℝ n
  have hposA := (ascPochhammer_pos n (‖a‖ + 1) (by positivity)).le
  have hharm : ‖∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹‖ ≤ (n : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range n, ‖((j : ℂ) + 1)⁻¹‖
        ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_inv, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl,
            Complex.norm_natCast]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos j)
      _ = (n : ℝ) := by simp
  have hnum : ‖frobeniusLogCoeff a b n‖ ≤
      4 * (n : ℝ) * ((ascPochhammer ℝ n).eval (‖a‖ + 1) *
        (ascPochhammer ℝ n).eval (‖b‖ + 1)) := by
    rw [frobeniusLogCoeff_eq_poly_deriv]
    have ht1 : ‖(ascPochhammer ℂ n).derivative.eval a * (ascPochhammer ℂ n).eval b‖ ≤
        (n : ℝ) * ((ascPochhammer ℝ n).eval (‖a‖ + 1) * (ascPochhammer ℝ n).eval (‖b‖ + 1)) := by
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul (norm_ascPochhammer_deriv_eval_le a n) (norm_ascPochhammer_eval_le b n)
        (norm_nonneg _) (by positivity)
    have ht2 : ‖(ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).derivative.eval b‖ ≤
        (n : ℝ) * ((ascPochhammer ℝ n).eval (‖a‖ + 1) * (ascPochhammer ℝ n).eval (‖b‖ + 1)) := by
      rw [norm_mul]
      exact (mul_le_mul (norm_ascPochhammer_eval_le a n) (norm_ascPochhammer_deriv_eval_le b n)
        (norm_nonneg _) hposA).trans_eq (by ring)
    have ht3 : ‖2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
        (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b‖ ≤
        2 * (n : ℝ) * ((ascPochhammer ℝ n).eval (‖a‖ + 1) *
          (ascPochhammer ℝ n).eval (‖b‖ + 1)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hharm zero_le_two)
        (norm_ascPochhammer_eval_le a n) (norm_nonneg _) (by positivity))
        (norm_ascPochhammer_eval_le b n) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans (by linarith)
  have hfac_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  rw [norm_div, norm_pow, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
  simp only [ordinaryHypergeometricCoefficient, h1_eval]; field_simp [hfac_pos.ne']

private def frobeniusLogSeries (a b : ℂ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * w ^ n

private lemma ascPochhammer_eval_ofReal (n : ℕ) (r : ℝ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = Complex.ofReal ((ascPochhammer ℝ n).eval r) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma summable_frobeniusLogSeries (a b : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ ↦ ‖frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * w ^ n‖) := by
  have heul := (Complex.hasSum_eulerThetaOp_ball zero_lt_one
    (fun u hu ↦ hasSum_ordinaryHypergeometric ((‖a‖ + 1 : ℝ) : ℂ) ((‖b‖ + 1 : ℝ) : ℂ) 1 hu)
    (z := (‖w‖ : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)])).summable
  have hnorm_sum : Summable (fun n : ℕ ↦
      4 * ((n : ℝ) * ordinaryHypergeometricCoefficient (‖a‖ + 1) (‖b‖ + 1) (1 : ℝ) n *
        ‖w‖ ^ n)) := by
    refine (heul.norm.mul_left 4).congr fun n ↦ ?_
    have hc_pos : 0 ≤ ordinaryHypergeometricCoefficient (‖a‖ + 1) (‖b‖ + 1) (1 : ℝ) n := by
      simp only [ordinaryHypergeometricCoefficient]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (ascPochhammer_pos n (‖a‖ + 1) (by positivity)).le)
        (ascPochhammer_pos n (‖b‖ + 1) (by positivity)).le)
        (inv_nonneg.mpr (ascPochhammer_pos n 1 zero_lt_one).le)
    have hcast : ordinaryHypergeometricCoefficient ((‖a‖ + 1 : ℝ) : ℂ) ((‖b‖ + 1 : ℝ) : ℂ) 1 n =
        Complex.ofReal (ordinaryHypergeometricCoefficient (‖a‖ + 1) (‖b‖ + 1) (1 : ℝ) n) := by
      rw [ordinaryHypergeometricCoefficient, ordinaryHypergeometricCoefficient,
        ← Complex.ofReal_one, ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal,
        ascPochhammer_eval_ofReal, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hc_pos) (pow_nonneg (norm_nonneg w) n))]
  refine hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_right (norm_frobeniusLogCoeff_div_le a b n)
    (pow_nonneg (norm_nonneg w) n)).trans_eq (by ring)

private lemma hasSum_frobeniusLogSeries (a b : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * w ^ n)
      (frobeniusLogSeries a b w) :=
  (summable_frobeniusLogSeries a b hw).of_norm.hasSum

private lemma analyticOnNhd_frobeniusLogSeries (a b : ℂ) :
    AnalyticOnNhd ℂ (frobeniusLogSeries a b) (Metric.ball 0 1) := by
  refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  set R : ℝ := (‖z‖ + 1) / 2 with hR_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, hR_def]; linarith
  have hu := summable_frobeniusLogSeries a b
    (w := (R : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg hR0.le])
  have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ
      (fun w : ℂ ↦ frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * w ^ n) (Metric.ball 0 R) :=
    fun n w _ ↦ ((differentiableAt_id.pow n).const_mul _).differentiableWithinAt
  have hd_on := Complex.differentiableOn_tsum_of_summable_norm hu hf_diff Metric.isOpen_ball
    (fun n w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (norm_nonneg _))
  exact (hd_on.differentiableAt (Metric.isOpen_ball.mem_nhds hzR)).differentiableWithinAt

/-- Digamma series representation of `hgW20Ln a b ξ` when `a, b ∉ -ℕ₀`. -/
theorem hgW20Ln_eq_tsum_digamma {a b : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ))
    (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) (ξ : ℝ) :
    hgW20Ln a b ξ =
      ordinaryHypergeometric a b 1 (ξ : ℂ) * Real.log ξ +
        ∑' n : ℕ, (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b /
          (((n + 1)! : ℂ) ^ 2) * (ξ : ℂ) ^ (n + 1) *
          (Complex.digamma (a + (n + 1 : ℕ)) - Complex.digamma a +
            Complex.digamma (b + (n + 1 : ℕ)) - Complex.digamma b -
            2 * Complex.digamma ((n + 1 : ℕ) + 1) -
            2 * (Real.eulerMascheroniConstant : ℂ)) := by
  rw [hgW20Ln_apply]; congr 1
  have hcongr : ∀ n : ℕ, frobeniusLogCoeff a b (n + 1) / (((n + 1)! : ℂ) ^ 2) * (ξ : ℂ) ^ (n + 1) =
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b /
        (((n + 1)! : ℂ) ^ 2) * (ξ : ℂ) ^ (n + 1) *
        (Complex.digamma (a + (n + 1 : ℕ)) - Complex.digamma a +
          Complex.digamma (b + (n + 1 : ℕ)) - Complex.digamma b -
          2 * Complex.digamma ((n + 1 : ℕ) + 1) -
          2 * (Real.eulerMascheroniConstant : ℂ)) := fun n ↦ by
    rw [frobeniusLogCoeff_eq_digamma ha hb (n + 1)]; ring
  by_cases hs : Summable (fun n : ℕ ↦ frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n)
  · rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one, frobeniusLogCoeff_zero, zero_div,
      zero_mul, zero_add]
    exact tsum_congr hcongr
  · have hs' : ¬ Summable (fun n : ℕ ↦
        (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b /
          (((n + 1)! : ℂ) ^ 2) * (ξ : ℂ) ^ (n + 1) *
          (Complex.digamma (a + (n + 1 : ℕ)) - Complex.digamma a +
            Complex.digamma (b + (n + 1 : ℕ)) - Complex.digamma b -
            2 * Complex.digamma ((n + 1 : ℕ) + 1) -
            2 * (Real.eulerMascheroniConstant : ℂ))) := fun h ↦
      hs ((summable_nat_add_iff 1).mp (h.congr fun n ↦ (hcongr n).symm))
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']

/-- Digamma series representation of `hgW21Ln a b ξ` when `a, b ∉ -ℕ₀`. -/
theorem hgW21Ln_eq_tsum_digamma {a b : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ))
    (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) (ξ : ℝ) :
    hgW21Ln a b ξ =
      ordinaryHypergeometric a b 1 ((1 - ξ : ℝ) : ℂ) * Real.log (1 - ξ) +
        ∑' n : ℕ, (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b /
          (((n + 1)! : ℂ) ^ 2) * ((1 - ξ : ℝ) : ℂ) ^ (n + 1) *
          (Complex.digamma (a + (n + 1 : ℕ)) - Complex.digamma a +
            Complex.digamma (b + (n + 1 : ℕ)) - Complex.digamma b -
            2 * Complex.digamma ((n + 1 : ℕ) + 1) -
            2 * (Real.eulerMascheroniConstant : ℂ)) :=
  hgW20Ln_eq_tsum_digamma ha hb (1 - ξ)

private lemma contDiffOn_comp_ofReal_ball {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1)) :
    ContDiffOn ℝ ⊤ (fun ξ : ℝ ↦ g (ξ : ℂ)) (Ioo 0 1) := fun ξ hξ ↦
  (((hg (ξ : ℂ) (by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hξ.1.le]
    exact hξ.2)).contDiffAt.restrict_scalars ℝ).comp ξ
      Complex.ofRealCLM.contDiff.contDiffAt).contDiffWithinAt

/-- `hgW10 a b c` is `C^∞` on `(0, 1)` for all complex parameters `a, b, c`. -/
theorem contDiffOn_hgW10 (a b c : ℂ) : ContDiffOn ℝ ⊤ (hgW10 a b c) (Ioo 0 1) :=
  contDiffOn_comp_ofReal_ball (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c)

/-- `hgW20 a b c` is `C^∞` on `(0, 1)` for all complex parameters `a, b, c`. -/
theorem contDiffOn_hgW20 (a b c : ℂ) : ContDiffOn ℝ ⊤ (hgW20 a b c) (Ioo 0 1) := by
  have hpow : ContDiffOn ℝ ⊤ (fun ξ : ℝ ↦ (ξ : ℂ) ^ (1 - c)) (Ioo 0 1) := fun ξ hξ ↦
    (((analyticAt_id.cpow analyticAt_const
      (Complex.ofReal_mem_slitPlane.mpr hξ.1)).contDiffAt.restrict_scalars ℝ).comp ξ
        Complex.ofRealCLM.contDiff.contDiffAt).contDiffWithinAt
  exact hpow.mul (contDiffOn_hgW10 (a - c + 1) (b - c + 1) (2 - c))

/-- `hgW20Ln a b` is `C^∞` on `(0, 1)` for all complex parameters `a, b`. -/
theorem contDiffOn_hgW20Ln (a b : ℂ) : ContDiffOn ℝ ⊤ (hgW20Ln a b) (Ioo 0 1) :=
  ((contDiffOn_hgW10 a b 1).mul fun ξ hξ ↦
    (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      (Real.contDiffAt_log.mpr hξ.1.ne')).contDiffWithinAt).add
    (contDiffOn_comp_ofReal_ball (analyticOnNhd_frobeniusLogSeries a b))

/-- `hgW11 a b c` is `C^∞` on `(0, 1)` for all complex parameters `a, b, c`. -/
theorem contDiffOn_hgW11 (a b c : ℂ) : ContDiffOn ℝ ⊤ (hgW11 a b c) (Ioo 0 1) :=
  (contDiffOn_hgW10 a b (a + b - c + 1)).comp (contDiff_const.sub contDiff_id).contDiffOn
    fun ξ hξ ↦ ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩

/-- `hgW21 a b c` is `C^∞` on `(0, 1)` for all complex parameters `a, b, c`. -/
theorem contDiffOn_hgW21 (a b c : ℂ) : ContDiffOn ℝ ⊤ (hgW21 a b c) (Ioo 0 1) := by
  rw [funext (hgW21_eq_hgW20_one_sub a b c)]
  exact (contDiffOn_hgW20 a b (a + b - c + 1)).comp (contDiff_const.sub contDiff_id).contDiffOn
    fun ξ hξ ↦ ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩

/-- `hgW21Ln a b` is `C^∞` on `(0, 1)` for all complex parameters `a, b`. -/
theorem contDiffOn_hgW21Ln (a b : ℂ) : ContDiffOn ℝ ⊤ (hgW21Ln a b) (Ioo 0 1) :=
  (contDiffOn_hgW20Ln a b).comp (contDiff_const.sub contDiff_id).contDiffOn
    fun ξ hξ ↦ ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩

private lemma deriv_comp_ofReal_ball {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1)) {ξ : ℝ} (hξ : |ξ| < 1) :
    deriv (fun t : ℝ ↦ g (t : ℂ)) ξ = deriv g (ξ : ℂ) ∧
      deriv (deriv (fun t : ℝ ↦ g (t : ℂ))) ξ = deriv (deriv g) (ξ : ℂ) := by
  have hd1_eq : ∀ {t : ℝ}, |t| < 1 → deriv (fun s : ℝ ↦ g (s : ℂ)) t = deriv g (t : ℂ) :=
    fun {t} ht ↦ (hg (t : ℂ) (by
      rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs])
      ).differentiableAt.hasDerivAt.comp_ofReal.deriv
  refine ⟨hd1_eq hξ, ?_⟩
  have hev : deriv (fun s : ℝ ↦ g (s : ℂ)) =ᶠ[𝓝 ξ] fun t : ℝ ↦ deriv g (t : ℂ) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hξ] with t ht
      using hd1_eq ht
  rw [hev.deriv_eq]
  exact (hg.deriv (ξ : ℂ) (by
    rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs])
    ).differentiableAt.hasDerivAt.comp_ofReal.deriv

/-- `hgW10 a b c` solves Gauss's hypergeometric differential equation on `(0, 1)` when
`c + n ≠ 0` (`∀ n : ℕ`). -/
theorem hypergeomDiffOp_hgW10 (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    hypergeomDiffOp a b c (hgW10 a b c) ξ = 0 := by
  have habs : |ξ| < 1 := by rw [abs_of_pos hξ.1]; exact hξ.2
  obtain ⟨hd1, hd2⟩ :=
    deriv_comp_ofReal_ball (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c) habs
  rw [hypergeomDiffOp_apply, show hgW10 a b c = fun t : ℝ ↦ ordinaryHypergeometric a b c (t : ℂ)
    from rfl, hd1, hd2]
  exact ordinaryHypergeometric_ode a b hc (by rwa [Complex.norm_real, Real.norm_eq_abs])

private lemma hasDerivAt_hgW20_aux (a b c : ℂ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (hgW20 a b c)
      ((1 - c) * (t : ℂ) ^ (-c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) (t : ℂ) +
        (t : ℂ) ^ (1 - c) *
          deriv (ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c)) (t : ℂ)) t := by
  have hslit : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht.1
  have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hdp := ((Complex.hasStrictDerivAt_cpow_const (c := 1 - c) hslit).hasDerivAt.comp_ofReal
    ).congr_deriv (by rw [show (1 : ℂ) - c - 1 = -c by ring])
  have hdg := ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (a - c + 1) (b - c + 1) (2 - c))
    (t : ℂ) hmem).differentiableAt.hasDerivAt.comp_ofReal
  exact hdp.mul hdg

/-- `hgW20 a b c` solves Gauss's hypergeometric differential equation on `(0, 1)` when
`2 - c + n ≠ 0` (`∀ n : ℕ`). -/
theorem hypergeomDiffOp_hgW20 (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, 2 - c + n ≠ 0)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    hypergeomDiffOp a b c (hgW20 a b c) ξ = 0 := by
  set g : ℂ → ℂ := ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c)
  have hg_ana := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (a - c + 1) (b - c + 1) (2 - c)
  have hev : deriv (hgW20 a b c) =ᶠ[𝓝 ξ] fun t ↦
      (1 - c) * (t : ℂ) ^ (-c) * g (t : ℂ) + (t : ℂ) ^ (1 - c) * deriv g (t : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with t ht using (hasDerivAt_hgW20_aux a b c ht).deriv
  have hslit : (ξ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hξ.1
  have hmem : (ξ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hξ.1.le]
    exact hξ.2
  have hξ0 : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.1.ne'
  have hdp1 := (Complex.hasStrictDerivAt_cpow_const (c := -c) hslit).hasDerivAt.comp_ofReal
  have hdp2 := ((Complex.hasStrictDerivAt_cpow_const (c := 1 - c) hslit).hasDerivAt.comp_ofReal
    ).congr_deriv (by rw [show (1 : ℂ) - c - 1 = -c by ring])
  have hdg1 := (hg_ana (ξ : ℂ) hmem).differentiableAt.hasDerivAt.comp_ofReal
  have hdg2 := (hg_ana.deriv (ξ : ℂ) hmem).differentiableAt.hasDerivAt.comp_ofReal
  have hd1 := (hasDerivAt_hgW20_aux a b c hξ).deriv
  have hd2 := (((hdp1.const_mul (1 - c)).mul hdg1).add (hdp2.mul hdg2)
    ).congr_of_eventuallyEq hev |>.deriv
  have hp1 : (ξ : ℂ) * (ξ : ℂ) ^ (-c - 1) = (ξ : ℂ) ^ (-c) := by
    calc (ξ : ℂ) * (ξ : ℂ) ^ (-c - 1) = (ξ : ℂ) ^ (1 : ℂ) * (ξ : ℂ) ^ (-c - 1) := by
          rw [Complex.cpow_one]
      _ = (ξ : ℂ) ^ (1 + (-c - 1)) := (Complex.cpow_add 1 (-c - 1) hξ0).symm
      _ = (ξ : ℂ) ^ (-c) := by ring_nf
  have hp2 : (ξ : ℂ) * (ξ : ℂ) ^ (-c) = (ξ : ℂ) ^ (1 - c) := by
    calc (ξ : ℂ) * (ξ : ℂ) ^ (-c) = (ξ : ℂ) ^ (1 : ℂ) * (ξ : ℂ) ^ (-c) := by
          rw [Complex.cpow_one]
      _ = (ξ : ℂ) ^ (1 + -c) := (Complex.cpow_add 1 (-c) hξ0).symm
      _ = (ξ : ℂ) ^ (1 - c) := by ring_nf
  have hode_g := ordinaryHypergeometric_ode (a - c + 1) (b - c + 1) hc
    (show ‖(ξ : ℂ)‖ < 1 by rwa [Metric.mem_ball, dist_zero_right] at hmem)
  rw [hypergeomDiffOp_apply, hd2, hd1, hgW20_apply]
  change (ξ * (1 - ξ) : ℂ) * (((1 - c) * (-c * (ξ : ℂ) ^ (-c - 1)) * g (ξ : ℂ) +
      (1 - c) * (ξ : ℂ) ^ (-c) * deriv g (ξ : ℂ)) +
      ((1 - c) * (ξ : ℂ) ^ (-c) * deriv g (ξ : ℂ) +
        (ξ : ℂ) ^ (1 - c) * deriv (deriv g) (ξ : ℂ))) +
    (c - (a + b + 1) * ξ) *
      ((1 - c) * (ξ : ℂ) ^ (-c) * g (ξ : ℂ) + (ξ : ℂ) ^ (1 - c) * deriv g (ξ : ℂ)) -
    a * b * ((ξ : ℂ) ^ (1 - c) * g (ξ : ℂ)) = 0
  linear_combination
    (-(1 - c) * c * (1 - (ξ : ℂ)) * g (ξ : ℂ)) * hp1 +
    ((1 - c) * (c - (a + b + 1)) * g (ξ : ℂ) +
      2 * (1 - c) * (1 - (ξ : ℂ)) * deriv g (ξ : ℂ)) * hp2 +
    (ξ : ℂ) ^ (1 - c) * hode_g

private lemma frobeniusLogCoeff_recurrence (a b : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) ^ 2 * (frobeniusLogCoeff a b (n + 1) / (((n + 1)! : ℂ) ^ 2)) -
      (a + n) * (b + n) * (frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2)) =
      (a + b + 2 * n) * ordinaryHypergeometricCoefficient a b 1 n -
        2 * ((n : ℂ) + 1) * ordinaryHypergeometricCoefficient a b 1 (n + 1) := by
  have hstep : frobeniusLogCoeff a b (n + 1) =
      (a + n) * (b + n) * frobeniusLogCoeff a b n +
        (a + b + 2 * n) * ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b) -
        2 * ((n : ℂ) + 1)⁻¹ *
          ((ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b) := by
    rw [frobeniusLogCoeff_eq_poly_deriv a b (n + 1), frobeniusLogCoeff_eq_poly_deriv a b n]
    have hdP : ∀ x : ℂ, (ascPochhammer ℂ (n + 1)).derivative.eval x =
        (ascPochhammer ℂ n).derivative.eval x * (x + n) + (ascPochhammer ℂ n).eval x := fun x ↦ by
      rw [ascPochhammer_succ_right, derivative_mul, eval_add, eval_mul, eval_mul,
        derivative_add, derivative_X, derivative_natCast, add_zero, eval_one, mul_one,
        eval_add, eval_X, eval_natCast]
    rw [hdP a, hdP b, Finset.sum_range_succ, ascPochhammer_succ_eval n a,
      ascPochhammer_succ_eval n b]
    ring
  have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one ℂ n,
    ascPochhammer_eval_one ℂ (n + 1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hstep]; field_simp [hfac_ne, hn1_ne]; ring

private lemma hasDerivAt_hgW20Ln_aux (a b : ℂ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (hgW20Ln a b)
      (deriv (ordinaryHypergeometric a b 1) (t : ℂ) * Real.log t +
        ordinaryHypergeometric a b 1 (t : ℂ) * (t : ℂ)⁻¹ +
        deriv (frobeniusLogSeries a b) (t : ℂ)) t := by
  have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have h1 := ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b 1)
    (t : ℂ) ht_mem).differentiableAt.hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.log s : ℂ)) ((t : ℂ)⁻¹) t := by
    simpa using (Real.hasDerivAt_log ht.1.ne').ofReal_comp
  have h3 := ((analyticOnNhd_frobeniusLogSeries a b)
    (t : ℂ) ht_mem).differentiableAt.hasDerivAt.comp_ofReal
  exact (h1.mul h2).add h3

/-- `hgW20Ln a b` solves Gauss's hypergeometric differential equation at `c = 1` on `(0, 1)` for
all complex parameters `a, b`. -/
theorem hypergeomDiffOp_hgW20Ln (a b : ℂ) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    hypergeomDiffOp a b 1 (hgW20Ln a b) ξ = 0 := by
  set f : ℂ → ℂ := ordinaryHypergeometric a b 1
  set g : ℂ → ℂ := frobeniusLogSeries a b
  let d : ℕ → ℂ := ordinaryHypergeometricCoefficient a b 1
  let c : ℕ → ℂ := fun n ↦ frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2)
  have hnorm : ‖(ξ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hξ.1.le]; exact hξ.2
  have hξ_mem : (ξ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
  have hξ0 : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.1.ne'
  have hf_ana := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b 1
  have hg_ana := analyticOnNhd_frobeniusLogSeries a b
  have hev : deriv (hgW20Ln a b) =ᶠ[𝓝 ξ] fun t ↦
      deriv f (t : ℂ) * Real.log t + f (t : ℂ) * (t : ℂ)⁻¹ + deriv g (t : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with t ht using (hasDerivAt_hgW20Ln_aux a b ht).deriv
  have hd_f1 := (hf_ana.deriv (ξ : ℂ) hξ_mem).differentiableAt.hasDerivAt.comp_ofReal
  have hd_f0 := (hf_ana (ξ : ℂ) hξ_mem).differentiableAt.hasDerivAt.comp_ofReal
  have hd_log : HasDerivAt (fun s : ℝ ↦ (Real.log s : ℂ)) ((ξ : ℂ)⁻¹) ξ := by
    simpa using (Real.hasDerivAt_log hξ.1.ne').ofReal_comp
  have hd_inv : HasDerivAt (fun s : ℝ ↦ (s : ℂ)⁻¹) (-((ξ : ℂ) ^ 2)⁻¹) ξ := by
    simpa using (hasDerivAt_inv hξ0).comp_ofReal
  have hd_g1 := (hg_ana.deriv (ξ : ℂ) hξ_mem).differentiableAt.hasDerivAt.comp_ofReal
  have hd1 := (hasDerivAt_hgW20Ln_aux a b hξ).deriv
  have hd2 := (((hd_f1.mul hd_log).add (hd_f0.mul hd_inv)).add hd_g1
    ).congr_of_eventuallyEq hev |>.deriv
  have hc1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n ↦ by
    rw [add_comm]; exact_mod_cast Nat.succ_ne_zero n
  have hode_f := ordinaryHypergeometric_ode a b hc1 hnorm
  have hg_ball : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n : ℕ ↦ c n * w ^ n) (g w) :=
    fun w hw ↦ hasSum_frobeniusLogSeries a b hw
  have hg0 := hg_ball (ξ : ℂ) hnorm
  have hg1 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * c (n + 1) * (ξ : ℂ) ^ n) (deriv g (ξ : ℂ)) := by
    simpa [iteratedDeriv_one, Nat.descFactorial_one] using
      Complex.hasSum_iteratedDeriv_powerSeries zero_lt_one 1 hg_ball hnorm
  have hg2 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 2) * ((n : ℂ) + 1) * c (n + 2) * (ξ : ℂ) ^ n)
      (deriv (deriv g) (ξ : ℂ)) := by
    have h := Complex.hasSum_iteratedDeriv_powerSeries zero_lt_one 2 hg_ball hnorm
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h.congr_fun fun n ↦ by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring
  have hzg1 := Complex.hasSum_eulerThetaOp_ball zero_lt_one hg_ball hnorm
  have hzg2 : HasSum (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) + 1) * c (n + 1) * (ξ : ℂ) ^ n)
      ((ξ : ℂ) * deriv (deriv g) (ξ : ℂ)) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_mul,
      zero_mul, sub_zero]
    exact (hg2.mul_left (ξ : ℂ)).congr_fun fun n ↦ by push_cast; rw [pow_succ]; ring
  have hz2g2 : HasSum (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * c n * (ξ : ℂ) ^ n)
      ((ξ : ℂ) ^ 2 * deriv (deriv g) (ξ : ℂ)) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_mul,
      zero_mul, sub_zero, sq, mul_assoc]
    exact (hzg2.mul_left (ξ : ℂ)).congr_fun fun n ↦ by push_cast; rw [pow_succ]; ring
  have hf_ball : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n : ℕ ↦ d n * w ^ n) (f w) :=
    fun w hw ↦ hasSum_ordinaryHypergeometric a b 1 hw
  have hf0 := hf_ball (ξ : ℂ) hnorm
  have hf1 : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * d (n + 1) * (ξ : ℂ) ^ n) (deriv f (ξ : ℂ)) := by
    simpa [iteratedDeriv_one, Nat.descFactorial_one] using
      Complex.hasSum_iteratedDeriv_powerSeries zero_lt_one 1 hf_ball hnorm
  have hzf1 := Complex.hasSum_eulerThetaOp_ball zero_lt_one hf_ball hnorm
  have hcomb := (((hzg2.sub hz2g2).add (hg1.sub (hzg1.mul_left (a + b + 1)))).sub
    (hg0.mul_left (a * b))).add (((hf1.sub hzf1).mul_left 2).sub (hf0.mul_left (a + b)))
  have hzero_sum : ((ξ : ℂ) * deriv (deriv g) (ξ : ℂ) - (ξ : ℂ) ^ 2 * deriv (deriv g) (ξ : ℂ) +
      (deriv g (ξ : ℂ) - (a + b + 1) * ((ξ : ℂ) * deriv g (ξ : ℂ))) - a * b * g (ξ : ℂ)) +
      (2 * (deriv f (ξ : ℂ) - (ξ : ℂ) * deriv f (ξ : ℂ)) - (a + b) * f (ξ : ℂ)) = 0 :=
    hcomb.unique ((hasSum_zero (α := ℂ)).congr_fun fun n ↦ by
      dsimp only [c, d]; linear_combination (ξ : ℂ) ^ n * frobeniusLogCoeff_recurrence a b n)
  rw [hypergeomDiffOp_apply, hd2, hd1, hgW20Ln_apply]
  change (ξ * (1 - ξ) : ℂ) *
      ((deriv (deriv f) (ξ : ℂ) * Real.log ξ + deriv f (ξ : ℂ) * (ξ : ℂ)⁻¹ +
        (deriv f (ξ : ℂ) * (ξ : ℂ)⁻¹ + f (ξ : ℂ) * (-((ξ : ℂ) ^ 2)⁻¹))) +
        deriv (deriv g) (ξ : ℂ)) +
    (1 - (a + b + 1) * ξ) *
      (deriv f (ξ : ℂ) * Real.log ξ + f (ξ : ℂ) * (ξ : ℂ)⁻¹ + deriv g (ξ : ℂ)) -
    a * b * (f (ξ : ℂ) * Real.log ξ + g (ξ : ℂ)) = 0
  have hinv1 : (ξ : ℂ) * (ξ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hξ0
  have hinv2 : (ξ : ℂ) * ((ξ : ℂ) ^ 2)⁻¹ = (ξ : ℂ)⁻¹ := by field_simp [hξ0]
  linear_combination (Real.log ξ : ℂ) * hode_f + hzero_sum +
    ((1 - (ξ : ℂ)) * 2 * deriv f (ξ : ℂ) + (1 - (a + b + 1)) * f (ξ : ℂ)) * hinv1 +
    (-(1 - (ξ : ℂ)) * f (ξ : ℂ)) * hinv2

/-- `hgW11 a b c` solves Gauss's hypergeometric differential equation on `(0, 1)` when
`a + b - c + 1 + n ≠ 0` (`∀ n : ℕ`). -/
theorem hypergeomDiffOp_hgW11 (a b c : ℂ) (hc : ∀ n : ℕ, a + b - c + 1 + n ≠ 0)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    hypergeomDiffOp a b c (hgW11 a b c) ξ = 0 := by
  rw [show hgW11 a b c = fun t ↦ hgW10 a b (a + b - c + 1) (1 - t) from rfl,
    hypergeomDiffOp_comp_one_sub]
  exact hypergeomDiffOp_hgW10 a b hc ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩

/-- `hgW21 a b c` solves Gauss's hypergeometric differential equation on `(0, 1)` when
`c - a - b + 1 + n ≠ 0` (`∀ n : ℕ`). -/
theorem hypergeomDiffOp_hgW21 (a b c : ℂ) (hc : ∀ n : ℕ, c - a - b + 1 + n ≠ 0)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    hypergeomDiffOp a b c (hgW21 a b c) ξ = 0 := by
  rw [funext (hgW21_eq_hgW20_one_sub a b c), hypergeomDiffOp_comp_one_sub]
  exact hypergeomDiffOp_hgW20 a b
    (fun n ↦ by simpa [show 2 - (a + b - c + 1) = c - a - b + 1 by ring] using hc n)
    ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩

/-- `hgW21Ln a b` solves Gauss's hypergeometric differential equation at `c = a + b` on `(0, 1)`
for all complex parameters `a, b`. -/
theorem hypergeomDiffOp_hgW21Ln (a b : ℂ) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    hypergeomDiffOp a b (a + b) (hgW21Ln a b) ξ = 0 := by
  rw [show hgW21Ln a b = fun t ↦ hgW20Ln a b (1 - t) from rfl, hypergeomDiffOp_comp_one_sub,
    show a + b - (a + b) + 1 = (1 : ℂ) by ring]
  exact hypergeomDiffOp_hgW20Ln a b ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩

private lemma abel_wronskian_hypergeom {a b c : ℂ} {u v : ℝ → ℂ}
    (hu : ContDiffOn ℝ 2 u (Ioo (0 : ℝ) 1)) (hv : ContDiffOn ℝ 2 v (Ioo (0 : ℝ) 1))
    (hode_u : ∀ ξ ∈ Ioo (0 : ℝ) 1, hypergeomDiffOp a b c u ξ = 0)
    (hode_v : ∀ ξ ∈ Ioo (0 : ℝ) 1, hypergeomDiffOp a b c v ξ = 0) :
    ∃ C : ℂ, ∀ ξ ∈ Ioo (0 : ℝ) 1,
      (ξ : ℂ) ^ c * ((1 - ξ : ℝ) : ℂ) ^ (a + b - c + 1) *
        (u ξ * deriv v ξ - deriv u ξ * v ξ) = C := by
  let W : ℝ → ℂ := fun ξ ↦
    (ξ : ℂ) ^ c * ((1 - ξ : ℝ) : ℂ) ^ (a + b - c + 1) * (u ξ * deriv v ξ - deriv u ξ * v ξ)
  have hderiv : ∀ ξ ∈ Ioo (0 : ℝ) 1, HasDerivAt W 0 ξ := by
    intro ξ hξ
    have hu1 : DifferentiableAt ℝ u ξ :=
      (hu.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt (by norm_num)
    have hu2 : DifferentiableAt ℝ (deriv u) ξ :=
      ((hu.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).differentiableOn one_ne_zero ξ
        hξ).differentiableAt (isOpen_Ioo.mem_nhds hξ)
    have hv1 : DifferentiableAt ℝ v ξ :=
      (hv.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt (by norm_num)
    have hv2 : DifferentiableAt ℝ (deriv v) ξ :=
      ((hv.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).differentiableOn one_ne_zero ξ
        hξ).differentiableAt (isOpen_Ioo.mem_nhds hξ)
    have hd_p1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ c) (c * (ξ : ℂ) ^ (c - 1)) ξ :=
      (Complex.hasStrictDerivAt_cpow_const
        (Complex.ofReal_mem_slitPlane.mpr hξ.1)).hasDerivAt.comp_ofReal
    have hd_p2 : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (a + b - c + 1))
        (-(a + b - c + 1) * ((1 - ξ : ℝ) : ℂ) ^ (a + b - c)) ξ := by
      have h1 := (Complex.hasStrictDerivAt_cpow_const (c := a + b - c + 1)
        (Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr hξ.2))).hasDerivAt.comp_ofReal
      have hexp : a + b - c + 1 - 1 = a + b - c := by ring
      have hd_comp : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (a + b - c + 1))
          (((a + b - c + 1) * ((1 - ξ : ℝ) : ℂ) ^ (a + b - c + 1 - 1)) * (-1 : ℝ)) ξ :=
        h1.scomp ξ ((hasDerivAt_id ξ).const_sub 1) |>.congr_deriv (by rw [Complex.real_smul]; ring)
      exact hd_comp.congr_deriv (by rw [hexp]; push_cast; ring)
    have hd_wr : HasDerivAt (fun t : ℝ ↦ u t * deriv v t - deriv u t * v t)
        (u ξ * deriv (deriv v) ξ - deriv (deriv u) ξ * v ξ) ξ :=
      ((hu1.hasDerivAt.mul hv2.hasDerivAt).sub
        (hu2.hasDerivAt.mul hv1.hasDerivAt)).congr_deriv (by ring)
    refine ((hd_p1.mul hd_p2).mul hd_wr).congr_deriv ?_
    have hp1 : (ξ : ℂ) * (ξ : ℂ) ^ (c - 1) = (ξ : ℂ) ^ c := by
      calc (ξ : ℂ) * (ξ : ℂ) ^ (c - 1) = (ξ : ℂ) ^ (1 : ℂ) * (ξ : ℂ) ^ (c - 1) := by
            rw [Complex.cpow_one]
        _ = (ξ : ℂ) ^ (1 + (c - 1)) :=
            (Complex.cpow_add 1 (c - 1) (Complex.ofReal_ne_zero.mpr hξ.1.ne')).symm
        _ = (ξ : ℂ) ^ c := by ring_nf
    have hp2 : ((1 - ξ : ℝ) : ℂ) * ((1 - ξ : ℝ) : ℂ) ^ (a + b - c) =
        ((1 - ξ : ℝ) : ℂ) ^ (a + b - c + 1) := by
      calc ((1 - ξ : ℝ) : ℂ) * ((1 - ξ : ℝ) : ℂ) ^ (a + b - c)
          = ((1 - ξ : ℝ) : ℂ) ^ (1 : ℂ) * ((1 - ξ : ℝ) : ℂ) ^ (a + b - c) := by
            rw [Complex.cpow_one]
        _ = ((1 - ξ : ℝ) : ℂ) ^ (1 + (a + b - c)) :=
            (Complex.cpow_add 1 (a + b - c)
              (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hξ.2).ne')).symm
        _ = ((1 - ξ : ℝ) : ℂ) ^ (a + b - c + 1) := by ring_nf
    have hou := hode_u ξ hξ
    have hov := hode_v ξ hξ
    rw [hypergeomDiffOp_apply] at hou hov
    change ((c * (ξ : ℂ) ^ (c - 1) * ((1 - ξ : ℝ) : ℂ) ^ (a + b - c + 1) +
        (ξ : ℂ) ^ c * (-(a + b - c + 1) * ((1 - ξ : ℝ) : ℂ) ^ (a + b - c))) *
          (u ξ * deriv v ξ - deriv u ξ * v ξ) +
        (ξ : ℂ) ^ c * ((1 - ξ : ℝ) : ℂ) ^ (a + b - c + 1) *
          (u ξ * deriv (deriv v) ξ - deriv (deriv u) ξ * v ξ)) = 0
    rw [← hp1, ← hp2]
    push_cast
    linear_combination (ξ : ℂ) ^ (c - 1) * (1 - (ξ : ℂ)) ^ (a + b - c) *
      (u ξ * hov - v ξ * hou)
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun ξ hξ ↦ (hderiv ξ hξ).differentiableAt.differentiableWithinAt)
    (fun ξ hξ ↦ (hderiv ξ hξ).deriv)

private lemma eq_zero_of_wronskian_ne_zero {S : Set ℝ} {u v : ℝ → ℂ} {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ S)
    (hS : IsOpen S) (hu : DifferentiableAt ℝ u ξ₀) (hv : DifferentiableAt ℝ v ξ₀)
    (hW : u ξ₀ * deriv v ξ₀ - deriv u ξ₀ * v ξ₀ ≠ 0) :
    LinearIndependent ℂ ![fun ξ : S ↦ u ξ, fun ξ : S ↦ v ξ] := by
  rw [Fintype.linearIndependent_iff]
  intro k hk
  have hsum : ∀ t ∈ S, k 0 * u t + k 1 * v t = 0 := fun t ht ↦ by
    simpa [Fin.sum_univ_two] using congrFun hk ⟨t, ht⟩
  have hd_zero : deriv (fun t ↦ k 0 * u t + k 1 * v t) ξ₀ = 0 := by
    have hev : (fun t ↦ k 0 * u t + k 1 * v t) =ᶠ[𝓝 ξ₀] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hS.mem_nhds hξ₀] with t ht using hsum t ht
    rw [hev.deriv_eq, deriv_const]
  have h0 := hsum ξ₀ hξ₀
  have h1 : k 0 * deriv u ξ₀ + k 1 * deriv v ξ₀ = 0 :=
    (((hu.hasDerivAt.const_mul (k 0)).add (hv.hasDerivAt.const_mul (k 1))).deriv).symm.trans hd_zero
  have hk0 : k 0 = 0 := (mul_eq_zero.mp
    (by linear_combination deriv v ξ₀ * h0 - v ξ₀ * h1 :
      k 0 * (u ξ₀ * deriv v ξ₀ - deriv u ξ₀ * v ξ₀) = 0)).resolve_right hW
  have hk1 : k 1 = 0 := (mul_eq_zero.mp
    (by linear_combination u ξ₀ * h1 - deriv u ξ₀ * h0 :
      k 1 * (u ξ₀ * deriv v ξ₀ - deriv u ξ₀ * v ξ₀) = 0)).resolve_right hW
  intro i; fin_cases i <;> assumption

private lemma tendsto_analytic_nhdsGT_zero {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1)) :
    Tendsto (fun t : ℝ ↦ g (t : ℂ)) (𝓝[>] 0) (𝓝 (g 0)) := by
  have hg0 : ContinuousAt g ((0 : ℝ) : ℂ) := (hg 0 (by simp)).continuousAt
  exact (hg0.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_cpow_nhdsGT_zero (s : ℂ) :
    Tendsto (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ s) (𝓝[>] 0) (𝓝 1) := by
  have hc_sub : ContinuousAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp (continuous_const.sub continuous_id).continuousAt
  have hc_at : ContinuousAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ s) 0 :=
    hc_sub.cpow continuousAt_const (by simp [Complex.one_mem_slitPlane])
  simpa using hc_at.tendsto.mono_left nhdsWithin_le_nhds

/-- Closed-form Abel Wronskian of `hgW10 a b c` and `hgW20 a b c` on `(0, 1)` when
`c + n ≠ 0` and `2 - c + n ≠ 0` (`∀ n : ℕ`). -/
theorem wronskian_hgW10_hgW20 (a b : ℂ) {c : ℂ}
    (hc1 : ∀ n : ℕ, c + n ≠ 0) (hc2 : ∀ n : ℕ, 2 - c + n ≠ 0) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    (ξ : ℂ) ^ c * ((1 - ξ : ℝ) : ℂ) ^ (a + b - c + 1) *
      (hgW10 a b c ξ * deriv (hgW20 a b c) ξ - deriv (hgW10 a b c) ξ * hgW20 a b c ξ) =
      1 - c := by
  obtain ⟨C, hC⟩ := abel_wronskian_hypergeom
    ((contDiffOn_hgW10 a b c).of_le le_top) ((contDiffOn_hgW20 a b c).of_le le_top)
    (fun t ht ↦ hypergeomDiffOp_hgW10 a b hc1 ht) (fun t ht ↦ hypergeomDiffOp_hgW20 a b hc2 ht)
  rw [hC ξ hξ]
  set f : ℂ → ℂ := ordinaryHypergeometric a b c
  set g : ℂ → ℂ := ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c)
  have hf_ana := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c
  have hg_ana := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (a - c + 1) (b - c + 1) (2 - c)
  have hf0 : Tendsto (fun t : ℝ ↦ f (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [f] using tendsto_analytic_nhdsGT_zero hf_ana
  have hg0 : Tendsto (fun t : ℝ ↦ g (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [g] using tendsto_analytic_nhdsGT_zero hg_ana
  have ht0 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (tendsto_one_sub_cpow_nhdsGT_zero (a + b - c + 1)).mul
    ((hf0.mul ((hg0.const_mul (1 - c)).add (ht0.mul (tendsto_analytic_nhdsGT_zero hg_ana.deriv)))
      ).sub ((ht0.mul (tendsto_analytic_nhdsGT_zero hf_ana.deriv)).mul hg0))
  simp only [mul_one, zero_mul, add_zero, sub_zero, one_mul] at hlim
  refine tendsto_nhds_unique (f := fun _ : ℝ ↦ C) tendsto_const_nhds (hlim.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [← hC t ht]
  have ht_abs : |t| < 1 := by rw [abs_of_pos ht.1]; exact ht.2
  have ht0_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hp_c0 : (t : ℂ) ^ c * (t : ℂ) ^ (-c) = 1 := by
    rw [← Complex.cpow_add _ _ ht0_ne, add_neg_cancel, Complex.cpow_zero]
  have hp_c1 : (t : ℂ) ^ c * (t : ℂ) ^ (1 - c) = (t : ℂ) := by
    rw [← Complex.cpow_add _ _ ht0_ne, show c + (1 - c) = 1 by ring, Complex.cpow_one]
  have hd_f : deriv (hgW10 a b c) t = deriv f (t : ℂ) :=
    (deriv_comp_ofReal_ball hf_ana ht_abs).1
  rw [hd_f, (hasDerivAt_hgW20_aux a b c ht).deriv, hgW10_apply, hgW20_apply]
  change ((1 - t : ℝ) : ℂ) ^ (a + b - c + 1) *
      (f (t : ℂ) * ((1 - c) * g (t : ℂ) + (t : ℂ) * deriv g (t : ℂ)) -
        (t : ℂ) * deriv f (t : ℂ) * g (t : ℂ)) =
    (t : ℂ) ^ c * ((1 - t : ℝ) : ℂ) ^ (a + b - c + 1) *
      (f (t : ℂ) * ((1 - c) * (t : ℂ) ^ (-c) * g (t : ℂ) +
          (t : ℂ) ^ (1 - c) * deriv g (t : ℂ)) -
        deriv f (t : ℂ) * ((t : ℂ) ^ (1 - c) * g (t : ℂ)))
  linear_combination
    -(((1 - t : ℝ) : ℂ) ^ (a + b - c + 1) * f (t : ℂ) * (1 - c) * g (t : ℂ)) * hp_c0 -
    (((1 - t : ℝ) : ℂ) ^ (a + b - c + 1) *
      (f (t : ℂ) * deriv g (t : ℂ) - deriv f (t : ℂ) * g (t : ℂ))) * hp_c1

/-- Closed-form Abel Wronskian of `hgW10 a b 1` and `hgW20Ln a b` on `(0, 1)` for all complex
parameters `a, b`. -/
theorem wronskian_hgW10_hgW20Ln (a b : ℂ) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    (ξ : ℂ) * ((1 - ξ : ℝ) : ℂ) ^ (a + b) *
      (hgW10 a b 1 ξ * deriv (hgW20Ln a b) ξ - deriv (hgW10 a b 1) ξ * hgW20Ln a b ξ) = 1 := by
  have hc1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n ↦ by
    rw [add_comm]; exact_mod_cast Nat.succ_ne_zero n
  obtain ⟨C, hC⟩ := abel_wronskian_hypergeom
    ((contDiffOn_hgW10 a b 1).of_le le_top) ((contDiffOn_hgW20Ln a b).of_le le_top)
    (fun t ht ↦ hypergeomDiffOp_hgW10 a b hc1 ht) (fun t ht ↦ hypergeomDiffOp_hgW20Ln a b ht)
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1,
      (t : ℂ) * ((1 - t : ℝ) : ℂ) ^ (a + b) *
        (hgW10 a b 1 t * deriv (hgW20Ln a b) t - deriv (hgW10 a b 1) t * hgW20Ln a b t) = C :=
    fun t ht ↦ by simpa [Complex.cpow_one, show a + b - 1 + 1 = a + b by ring] using hC t ht
  rw [h1 ξ hξ]
  set f : ℂ → ℂ := ordinaryHypergeometric a b 1
  set g : ℂ → ℂ := frobeniusLogSeries a b
  have hf_ana := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b 1
  have hg_ana := analyticOnNhd_frobeniusLogSeries a b
  have hf0 : Tendsto (fun t : ℝ ↦ f (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [f] using tendsto_analytic_nhdsGT_zero hf_ana
  have ht0 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (tendsto_one_sub_cpow_nhdsGT_zero (a + b)).mul
    ((hf0.mul hf0).add (ht0.mul ((hf0.mul (tendsto_analytic_nhdsGT_zero hg_ana.deriv)).sub
      ((tendsto_analytic_nhdsGT_zero hf_ana.deriv).mul (tendsto_analytic_nhdsGT_zero hg_ana)))))
  simp only [mul_one, zero_mul, add_zero] at hlim
  refine tendsto_nhds_unique (f := fun _ : ℝ ↦ C) tendsto_const_nhds (hlim.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [← h1 t ht]
  have ht_abs : |t| < 1 := by rw [abs_of_pos ht.1]; exact ht.2
  have hinv : (t : ℂ) * (t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.1.ne')
  have hd_f : deriv (hgW10 a b 1) t = deriv f (t : ℂ) :=
    (deriv_comp_ofReal_ball hf_ana ht_abs).1
  rw [hd_f, (hasDerivAt_hgW20Ln_aux a b ht).deriv, hgW10_apply, hgW20Ln_apply]
  change ((1 - t : ℝ) : ℂ) ^ (a + b) *
      (f (t : ℂ) * f (t : ℂ) + (t : ℂ) * (f (t : ℂ) * deriv g (t : ℂ) -
        deriv f (t : ℂ) * g (t : ℂ))) =
    (t : ℂ) * ((1 - t : ℝ) : ℂ) ^ (a + b) *
      (f (t : ℂ) * (deriv f (t : ℂ) * Real.log t + f (t : ℂ) * (t : ℂ)⁻¹ + deriv g (t : ℂ)) -
        deriv f (t : ℂ) * (f (t : ℂ) * Real.log t + g (t : ℂ)))
  linear_combination -(((1 - t : ℝ) : ℂ) ^ (a + b) * f (t : ℂ) * f (t : ℂ)) * hinv

/-- Linear independence of `hgW10 a b c` and `hgW20 a b c` on `(0, 1)` when `c ∉ ℤ`. -/
theorem linearIndependent_hgW10_hgW20 (a b : ℂ) {c : ℂ} (hc : ∀ k : ℤ, c ≠ k) :
    LinearIndependent ℂ ![fun ξ : Ioo (0 : ℝ) 1 ↦ hgW10 a b c ξ,
      fun ξ : Ioo (0 : ℝ) 1 ↦ hgW20 a b c ξ] := by
  have hc1 : ∀ n : ℕ, c + n ≠ 0 := fun n h ↦ hc (-(n : ℤ)) (by push_cast; linear_combination h)
  have hc2 : ∀ n : ℕ, 2 - c + n ≠ 0 := fun n h ↦
    hc ((n : ℤ) + 2) (by push_cast; linear_combination -h)
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hW_eq := wronskian_hgW10_hgW20 a b hc1 hc2 h12
  refine eq_zero_of_wronskian_ne_zero h12 isOpen_Ioo
    ((contDiffOn_hgW10 a b c).contDiffAt (isOpen_Ioo.mem_nhds h12) |>.differentiableAt (by simp))
    ((contDiffOn_hgW20 a b c).contDiffAt (isOpen_Ioo.mem_nhds h12) |>.differentiableAt (by simp))
    fun h0 ↦ hc 1 (by rw [h0, mul_zero] at hW_eq; push_cast; linear_combination hW_eq)

/-- Linear independence of `hgW10 a b 1` and `hgW20Ln a b` on `(0, 1)` for all `a, b ∈ ℂ`. -/
theorem linearIndependent_hgW10_hgW20Ln (a b : ℂ) :
    LinearIndependent ℂ ![fun ξ : Ioo (0 : ℝ) 1 ↦ hgW10 a b 1 ξ,
      fun ξ : Ioo (0 : ℝ) 1 ↦ hgW20Ln a b ξ] := by
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hW_eq := wronskian_hgW10_hgW20Ln a b h12
  refine eq_zero_of_wronskian_ne_zero h12 isOpen_Ioo
    ((contDiffOn_hgW10 a b 1).contDiffAt (isOpen_Ioo.mem_nhds h12) |>.differentiableAt (by simp))
    ((contDiffOn_hgW20Ln a b).contDiffAt (isOpen_Ioo.mem_nhds h12) |>.differentiableAt (by simp))
    fun h0 ↦ zero_ne_one (by rw [h0, mul_zero] at hW_eq; exact hW_eq)

/-- Linear independence of `hgW11 a b c` and `hgW21 a b c` on `(0, 1)` when `c - a - b ∉ ℤ`. -/
theorem linearIndependent_hgW11_hgW21 (a b c : ℂ) (hcab : ∀ k : ℤ, c - a - b ≠ k) :
    LinearIndependent ℂ ![fun ξ : Ioo (0 : ℝ) 1 ↦ hgW11 a b c ξ,
      fun ξ : Ioo (0 : ℝ) 1 ↦ hgW21 a b c ξ] := by
  have hli := linearIndependent_hgW10_hgW20 a b (c := a + b - c + 1)
    (fun k h ↦ hcab (1 - k) (by push_cast; linear_combination -h))
  rw [Fintype.linearIndependent_iff] at hli ⊢
  refine fun k hk ↦ hli k (funext fun ⟨t, ht⟩ ↦ ?_)
  have h := congrFun hk ⟨1 - t, ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩⟩
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    Pi.add_apply, Pi.zero_apply, hgW11_eq_hgW10_one_sub, hgW21_eq_hgW20_one_sub,
    sub_sub_cancel] using h

/-- Linear independence of `hgW11 a b (a + b)` and `hgW21Ln a b` on `(0, 1)` for all `a, b ∈ ℂ`. -/
theorem linearIndependent_hgW11_hgW21Ln (a b : ℂ) :
    LinearIndependent ℂ ![fun ξ : Ioo (0 : ℝ) 1 ↦ hgW11 a b (a + b) ξ,
      fun ξ : Ioo (0 : ℝ) 1 ↦ hgW21Ln a b ξ] := by
  have hli := linearIndependent_hgW10_hgW20Ln a b
  rw [Fintype.linearIndependent_iff] at hli ⊢
  refine fun k hk ↦ hli k (funext fun ⟨t, ht⟩ ↦ ?_)
  have h := congrFun hk ⟨1 - t, ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩⟩
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    Pi.add_apply, Pi.zero_apply, hgW11_eq_hgW10_one_sub, show a + b - (a + b) + 1 = (1 : ℂ) by ring,
    hgW21Ln_eq_hgW20Ln_one_sub, sub_sub_cancel] using h

end Papers.arxiv_2110_15913

end
