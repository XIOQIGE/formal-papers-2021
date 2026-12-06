module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Astamur Bagapsh, "The perturbation method for the skew-symmetric strongly elliptic systems of
PDEs", arXiv:2105.13063 (v1), https://arxiv.org/abs/2105.13063. Original paper copyright (c) 2021
Astamur Bagapsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeurlingNorm
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2105_13063.DiskOperators

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Poisson and Green-Derivative Sobolev Regularity on the Unit Disk

This module establishes the Cauchy-type boundary decomposition and radial derivative growth of the
unit-disk Poisson operator $\mathcal{P}$ (`diskPoissonOp`), proves Lemma 1 (`Pois-Wp-lem`) showing
$\mathcal{P}\varphi \in W^{1,p}(\mathbb{D})$ for $\varphi \in C^\alpha(\mathbb{T})$ and
$0 < p < (1 - \alpha)^{-1}$, and establishes the $C(\overline{\mathbb{D}})$ continuity,
uniform $L^p \to C(\overline{\mathbb{D}})$ bound, and weak/a.e. Wirtinger derivatives of the
Green-derivative operator $\mathcal{K}$ (`diskGreenDerivOp`) on $L^p(\mathbb{D})$ for
$2 < p < \infty$.

## Main declarations (`Papers.«arxiv-2105.13063»`)

* `cauchyBoundaryIntegral`, `cauchyConjBoundaryIntegral`: holomorphic components $\psi_1$ and
  $\psi_2$ of $\mathcal{P}[\varphi]$.
* `poisson_cauchy_sign_erratum_witness`, `diskPoissonOp_eq_cauchy_add_conj`: sign erratum witness
  for `main.tex` line 278 and the corrected identity $\mathcal{P}[\varphi] = \psi_1 +
  \overline{\psi_2}$.
* `differentiableOn_cauchyBoundaryIntegral`, `exists_norm_deriv_cauchyBoundaryIntegral_le`,
  `exists_norm_wirtinger_diskPoissonOp_le`: holomorphy and $(1 - |z|)^{\alpha - 1}$ derivative
  growth on $\mathbb{D}$ for $C^\alpha(\mathbb{T})$ data.
* `integrableOn_one_sub_norm_rpow_ball`, `memLp_diskPoissonOp_of_continuousOn`,
  `memLp_wirtingerDeriv_diskPoissonOp_of_holderOn`,
  `memLp_conjWirtingerDeriv_diskPoissonOp_of_holderOn`, `memLp_fderiv_diskPoissonOp_of_holderOn`,
  `exists_w1p_re_im_diskPoissonOp_of_holderOn`: Lemma 1 (`Pois-Wp-lem`).
* `continuousOn_closedBall_diskGreenDerivOp_of_memLp`,
  `exists_norm_diskGreenDerivOp_le_closedBall`: $C(\overline{\mathbb{D}})$ regularity and uniform
  bound for $\mathcal{K}[\varphi]$ when $\varphi \in L^p(\mathbb{D})$, $2 < p < \infty$.
* `hasWeakFDerivOn_diskGreenDerivOp_of_memLp`, `ae_hasFDerivAt_diskGreenDerivOp_of_memLp`,
  `ae_wirtingerDeriv_diskGreenDerivOp_of_memLp`, `ae_conjWirtingerDeriv_diskGreenDerivOp_of_memLp`,
  `conjWirtingerDeriv_diskGreenDerivOp_erratum_one`,
  `memLp_fderiv_diskGreenDerivOp_of_memLp`, `exists_w1p_re_im_diskGreenDerivOp_of_memLp`: weak and
  a.e. derivatives $\partial \mathcal{K}[\varphi] = \mathcal{K}_z[\varphi]$ and
  $\overline{\partial}\mathcal{K}[\varphi] = -\varphi + \mathcal{K}_{\overline{z}}[\varphi]$,
  and $W^{1,p}(\mathbb{D})$ membership.

## Source correspondence

`main.tex` (`arXiv:2105.13063v1`): Lemma `\label{Pois-Wp-lem}`
(lines 269--300), Cauchy-type representation (lines 274--280), and weak/Sobolev identities for
$\mathcal{K}$ inside the proof of Theorem `\label{dirprob-solv}` (lines 345--385).

## Formalization Notes

1. In `main.tex` line 278 (`arXiv:2105.13063v1`), the first term of $\psi_2(z)$ is printed
   with a minus sign
   $-\frac{1}{2\pi i}\int_{\mathbb{T}}\frac{\overline{\varphi(\zeta)}}{\zeta-z}\,d\zeta$,
   which gives $\psi_1(0) + \overline{\psi_2(0)} = -1 \ne 1 = \mathcal{P}[1](0)$ on $\varphi = 1$
   (`poisson_cauchy_sign_erratum_witness`). The correct sign is `+`, verified in
   `diskPoissonOp_eq_cauchy_add_conj`.
2. In `main.tex` line 350 (`arXiv:2105.13063v1`), the paper prints
   $\overline{\partial} F_n = (\mathcal{I} + \mathcal{K}_{\overline{z}})[\dots]$ whereas
   $\mathcal{K}[\varphi]$ with kernel
   $(\zeta - z)^{-1} + \overline{z}(1 - \zeta\overline{z})^{-1}$ satisfies
   $\overline{\partial}\mathcal{K}[\varphi] = -\varphi + \mathcal{K}_{\overline{z}}[\varphi]$
   (`conjWirtingerDeriv_diskGreenDerivOp_erratum_one`: on $\varphi \equiv 1$,
   $\mathcal{K}[1] = 0$ on $\mathbb{D}$ so $\overline{\partial}(\mathcal{K}[1])(0) = 0$, while
   $(\mathcal{I} + \mathcal{K}_{\overline{z}})[1](0) = 2 \ne 0$ and
   $(-\mathcal{I} + \mathcal{K}_{\overline{z}})[1](0) = 0$).
-/

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal Gradient Interval NNReal Real Topology

noncomputable section

@[expose] public section

namespace Papers.arxiv_2105_13063

/-! ### Part 1: Cauchy-type boundary decomposition of `diskPoissonOp` -/

/-- The first holomorphic component $\psi_1[\varphi](z) = \frac{1}{2\pi i}
\int_{\mathbb{T}} \frac{\varphi(\zeta)}{\zeta - z}\,d\zeta$ in the Cauchy-type decomposition of
`diskPoissonOp`. -/
def cauchyBoundaryIntegral (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      φ (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ) - z)⁻¹ *
        (Complex.I * Complex.exp (Complex.I * θ))

/-- Defining formula for `cauchyBoundaryIntegral`. -/
theorem cauchyBoundaryIntegral_def (φ : ℂ → ℂ) (z : ℂ) :
    cauchyBoundaryIntegral φ z =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          φ (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ) - z)⁻¹ *
            (Complex.I * Complex.exp (Complex.I * θ)) := rfl

/-- `cauchyBoundaryIntegral` expressed as Mathlib's `circleIntegral`. -/
theorem cauchyBoundaryIntegral_eq_circleIntegral (φ : ℂ → ℂ) (z : ℂ) :
    cauchyBoundaryIntegral φ z =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, 1), (ζ - z)⁻¹ • φ ζ := by
  rw [cauchyBoundaryIntegral_def, circleIntegral, smul_eq_mul]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcm : circleMap (0 : ℂ) 1 θ = Complex.exp (Complex.I * θ) := by
    simp [circleMap, mul_comm]
  rw [deriv_circleMap, hcm]; simp only [smul_eq_mul]; ring

/-- `cauchyBoundaryIntegral` of the zero function is zero. -/
@[simp]
theorem cauchyBoundaryIntegral_zero (z : ℂ) :
    cauchyBoundaryIntegral (fun _ ↦ 0) z = 0 := by simp [cauchyBoundaryIntegral_def]

/-- `cauchyBoundaryIntegral` commutes with complex scalar multiplication. -/
@[simp]
theorem cauchyBoundaryIntegral_smul (c : ℂ) (φ : ℂ → ℂ) (z : ℂ) :
    cauchyBoundaryIntegral (c • φ) z = c • cauchyBoundaryIntegral φ z := by
  rw [cauchyBoundaryIntegral_def, cauchyBoundaryIntegral_def]
  have hfun : (fun θ : ℝ ↦
        (c • φ) (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ) - z)⁻¹ *
          (Complex.I * Complex.exp (Complex.I * θ))) =
      fun θ : ℝ ↦ c * (φ (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ) - z)⁻¹ *
        (Complex.I * Complex.exp (Complex.I * θ))) := by
    ext θ; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun, intervalIntegral.integral_const_mul, smul_eq_mul]; ring

/-- On the open unit disk `ball 0 1`, `cauchyBoundaryIntegral` preserves constant functions. -/
@[simp]
theorem cauchyBoundaryIntegral_const (c : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cauchyBoundaryIntegral (fun _ ↦ c) z = c := by
  rw [cauchyBoundaryIntegral_eq_circleIntegral]
  have hci : (∮ ζ in C(0, 1), (ζ - z)⁻¹ • c) = (∮ ζ in C(0, 1), (ζ - z)⁻¹) * c := by
    simp_rw [smul_eq_mul]; exact circleIntegral.integral_smul_const (fun ζ ↦ (ζ - z)⁻¹) c 0 1
  rw [smul_eq_mul, hci, circleIntegral.integral_sub_inv_of_mem_ball hz]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [h2piI]

/-- The second holomorphic component $\psi_2[\varphi](z) =
\frac{1}{2\pi i}\int_{\mathbb{T}} \frac{\overline{\varphi(\zeta)}}{\zeta - z}\,d\zeta -
\frac{1}{2\pi}\int_{\mathbb{T}} \overline{\varphi(\zeta)}\,|d\zeta|$ in the Cauchy-type
decomposition of `diskPoissonOp` (with corrected `+` sign on the first term). -/
def cauchyConjBoundaryIntegral (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  cauchyBoundaryIntegral (fun ζ ↦ starRingEnd ℂ (φ ζ)) z -
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), starRingEnd ℂ (φ (Complex.exp (Complex.I * θ)))

/-- Defining formula for `cauchyConjBoundaryIntegral`. -/
theorem cauchyConjBoundaryIntegral_def (φ : ℂ → ℂ) (z : ℂ) :
    cauchyConjBoundaryIntegral φ z =
      cauchyBoundaryIntegral (fun ζ ↦ starRingEnd ℂ (φ ζ)) z -
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), starRingEnd ℂ (φ (Complex.exp (Complex.I * θ))) := rfl

/-- `cauchyConjBoundaryIntegral` of the zero function is zero. -/
@[simp]
theorem cauchyConjBoundaryIntegral_zero (z : ℂ) :
    cauchyConjBoundaryIntegral (fun _ ↦ 0) z = 0 := by simp [cauchyConjBoundaryIntegral_def]

/-- On `ball 0 1`, `cauchyConjBoundaryIntegral` vanishes on constant functions. -/
@[simp]
theorem cauchyConjBoundaryIntegral_const (c : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cauchyConjBoundaryIntegral (fun _ ↦ c) z = 0 := by
  rw [cauchyConjBoundaryIntegral_def, cauchyBoundaryIntegral_const _ hz,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  calc starRingEnd ℂ c - (2 * Real.pi : ℂ)⁻¹ * ((2 * Real.pi : ℝ) * starRingEnd ℂ c)
      = starRingEnd ℂ c - ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)) * starRingEnd ℂ c := by
          push_cast; ring
    _ = 0 := by rw [inv_mul_cancel₀ h2pi, one_mul, sub_self]

/-- Erratum witness for `main.tex` line 278: placing `-` on the first term of $\psi_2$ yields
`-1 ≠ 1 = diskPoissonOp 1 0` on $\varphi = 1$ at $z = 0$. -/
theorem poisson_cauchy_sign_erratum_witness :
    cauchyBoundaryIntegral (fun _ ↦ 1) 0 +
        starRingEnd ℂ (-cauchyBoundaryIntegral (fun _ ↦ 1) 0 -
          (2 * Real.pi : ℂ)⁻¹ * ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℂ)) = (-1 : ℂ) ∧
      (-1 : ℂ) ≠ diskPoissonOp (fun _ ↦ 1) 0 := by
  have h1 := cauchyBoundaryIntegral_const (1 : ℂ) (mem_ball_self zero_lt_one)
  have h2 : (2 * Real.pi : ℂ)⁻¹ * ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℂ) = 1 := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    push_cast; exact inv_mul_cancel₀ (by simp [Real.pi_ne_zero])
  refine ⟨?_, ?_⟩
  · rw [h1, h2]; simp only [map_neg, map_sub, map_one]; norm_num
  · rw [diskPoissonOp_const]; norm_num

private lemma diskPoissonOp_eq_cauchy_add_conj_of_circleIntegrable {φ : ℂ → ℂ}
    (hφ : CircleIntegrable φ 0 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskPoissonOp φ z =
      cauchyBoundaryIntegral φ z + starRingEnd ℂ (cauchyConjBoundaryIntegral φ z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let ζ : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * θ)
  have hζ_norm : ∀ θ : ℝ, ‖ζ θ‖ = 1 := fun θ ↦ by
    simp only [ζ, mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
  have hφ_int : IntervalIntegrable (fun θ : ℝ ↦ φ (ζ θ)) volume 0 (2 * Real.pi) := by
    simpa only [CircleIntegrable, circleMap, zero_add, ofReal_one, one_mul, mul_comm _ Complex.I]
      using hφ
  have hK1_cont : Continuous fun θ : ℝ ↦ (ζ θ - z)⁻¹ * (Complex.I * ζ θ) :=
    Continuous.mul (Continuous.inv₀ (by fun_prop) fun θ ↦ sub_ne_zero.mpr fun h ↦ by
      linarith [h ▸ hζ_norm θ]) (by fun_prop)
  have hK2_cont : Continuous fun θ : ℝ ↦
      (starRingEnd ℂ z / (1 - ζ θ * starRingEnd ℂ z)) * (Complex.I * ζ θ) :=
    Continuous.mul (Continuous.div continuous_const (by fun_prop) fun θ ↦ by
      rw [mul_comm]
      exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (hζ_norm θ).le hz1) (by fun_prop)
  have hi1 : IntervalIntegrable
      (fun θ : ℝ ↦ φ (ζ θ) * (ζ θ - z)⁻¹ * (Complex.I * ζ θ)) volume 0 (2 * Real.pi) := by
    rw [show (fun θ : ℝ ↦ φ (ζ θ) * (ζ θ - z)⁻¹ * (Complex.I * ζ θ)) =
        fun θ : ℝ ↦ ((ζ θ - z)⁻¹ * (Complex.I * ζ θ)) * φ (ζ θ) by ext θ; ring]
    exact hφ_int.continuousOn_mul hK1_cont.continuousOn
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦ (starRingEnd ℂ z / (1 - ζ θ * starRingEnd ℂ z)) *
        φ (ζ θ) * (Complex.I * ζ θ)) volume 0 (2 * Real.pi) := by
    rw [show (fun θ : ℝ ↦ (starRingEnd ℂ z / (1 - ζ θ * starRingEnd ℂ z)) *
          φ (ζ θ) * (Complex.I * ζ θ)) =
        fun θ : ℝ ↦ ((starRingEnd ℂ z / (1 - ζ θ * starRingEnd ℂ z)) *
          (Complex.I * ζ θ)) * φ (ζ θ) by ext θ; ring]
    exact hφ_int.continuousOn_mul hK2_cont.continuousOn
  have hsplit : diskPoissonOp φ z = cauchyBoundaryIntegral φ z +
      (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ z / (1 - ζ θ * starRingEnd ℂ z)) * φ (ζ θ) * (Complex.I * ζ θ) := by
    rw [diskPoissonOp_def]; split_ifs
    rw [cauchyBoundaryIntegral_def, ← mul_add, ← intervalIntegral.integral_add hi1 hi2]
    exact congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [diskCauchyKernel_def]; ring)
  rw [hsplit]; congr 1
  have hconj_eq : starRingEnd ℂ ((2 * Real.pi * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ z / (1 - ζ θ * starRingEnd ℂ z)) * φ (ζ θ) * (Complex.I * ζ θ)) =
      cauchyConjBoundaryIntegral φ z := by
    have hcomm : starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ z / (1 - ζ θ * starRingEnd ℂ z)) * φ (ζ θ) * (Complex.I * ζ θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          starRingEnd ℂ ((starRingEnd ℂ z / (1 - ζ θ * starRingEnd ℂ z)) * φ (ζ θ) *
            (Complex.I * ζ θ)) :=
      ((Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm hi2).symm
    have hpre : starRingEnd ℂ (2 * Real.pi * Complex.I : ℂ)⁻¹ = -(2 * Real.pi * Complex.I)⁻¹ := by
      simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      rw [mul_neg, inv_neg]
    rw [map_mul, hpre, hcomm]
    have hconj_int : IntervalIntegrable (fun θ : ℝ ↦ starRingEnd ℂ (φ (ζ θ)))
        volume 0 (2 * Real.pi) :=
      intervalIntegrable_iff.mpr
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp (intervalIntegrable_iff.mp hφ_int))
    have hj1 : IntervalIntegrable
        (fun θ : ℝ ↦ starRingEnd ℂ (φ (ζ θ)) * (ζ θ - z)⁻¹ * (Complex.I * ζ θ))
        volume 0 (2 * Real.pi) := by
      rw [show (fun θ : ℝ ↦ starRingEnd ℂ (φ (ζ θ)) * (ζ θ - z)⁻¹ * (Complex.I * ζ θ)) =
          fun θ : ℝ ↦ ((ζ θ - z)⁻¹ * (Complex.I * ζ θ)) * starRingEnd ℂ (φ (ζ θ)) by ext θ; ring]
      exact hconj_int.continuousOn_mul hK1_cont.continuousOn
    have hj2 := hconj_int.const_mul Complex.I
    have hpt : ∀ θ : ℝ,
        -starRingEnd ℂ ((starRingEnd ℂ z / (1 - ζ θ * starRingEnd ℂ z)) *
          φ (ζ θ) * (Complex.I * ζ θ)) =
        starRingEnd ℂ (φ (ζ θ)) * (ζ θ - z)⁻¹ * (Complex.I * ζ θ) -
          Complex.I * starRingEnd ℂ (φ (ζ θ)) := fun θ ↦ by
      have hζconj : ζ θ * starRingEnd ℂ (ζ θ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm θ]; norm_num
      have hζz : ζ θ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hζ_norm θ]
      have h1 : 1 - starRingEnd ℂ (ζ θ) * z = (ζ θ - z) * starRingEnd ℂ (ζ θ) := by
        calc 1 - starRingEnd ℂ (ζ θ) * z
            = ζ θ * starRingEnd ℂ (ζ θ) - starRingEnd ℂ (ζ θ) * z := by rw [hζconj]
          _ = (ζ θ - z) * starRingEnd ℂ (ζ θ) := by ring
      have hden : 1 - starRingEnd ℂ (ζ θ) * z ≠ 0 := by
        rw [h1]; exact mul_ne_zero hζz ((map_ne_zero _).mpr (Complex.exp_ne_zero _))
      have hfrac : z * starRingEnd ℂ (ζ θ) / (1 - starRingEnd ℂ (ζ θ) * z) =
          ζ θ * (ζ θ - z)⁻¹ - 1 := by
        apply (div_eq_iff hden).mpr; rw [h1]; field_simp [hζz]; ring
      simp only [map_mul, map_div₀, map_sub, map_one, Complex.conj_I, starRingEnd_self_apply]
      calc -(z / (1 - starRingEnd ℂ (ζ θ) * z) * starRingEnd ℂ (φ (ζ θ)) *
            (-Complex.I * starRingEnd ℂ (ζ θ)))
          = (z * starRingEnd ℂ (ζ θ) / (1 - starRingEnd ℂ (ζ θ) * z)) *
              starRingEnd ℂ (φ (ζ θ)) * Complex.I := by ring
        _ = (ζ θ * (ζ θ - z)⁻¹ - 1) * starRingEnd ℂ (φ (ζ θ)) * Complex.I := by rw [hfrac]
        _ = starRingEnd ℂ (φ (ζ θ)) * (ζ θ - z)⁻¹ * (Complex.I * ζ θ) -
              Complex.I * starRingEnd ℂ (φ (ζ θ)) := by ring
    rw [neg_mul, ← mul_neg, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
      intervalIntegral.integral_sub hj1 hj2, mul_sub]
    have heq2 : (2 * Real.pi * Complex.I)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.I * starRingEnd ℂ (φ (ζ θ)) =
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), starRingEnd ℂ (φ (Complex.exp (Complex.I * θ))) := by
      rw [intervalIntegral.integral_const_mul, ← mul_assoc]; congr 1
      field_simp [Complex.I_ne_zero]
    rw [show (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (φ (ζ θ)) * (ζ θ - z)⁻¹ * (Complex.I * ζ θ) =
        cauchyBoundaryIntegral (fun w ↦ starRingEnd ℂ (φ w)) z from rfl, heq2,
      ← cauchyConjBoundaryIntegral_def]
  exact (starRingEnd ℂ).injective (hconj_eq.trans (starRingEnd_self_apply _).symm)

/-- On `ball 0 1`, for continuous boundary data `φ`, `diskPoissonOp φ` decomposes as
$\mathcal{P}[\varphi](z) = \psi_1[\varphi](z) + \overline{\psi_2[\varphi](z)}$. -/
theorem diskPoissonOp_eq_cauchy_add_conj {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.sphere 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskPoissonOp φ z =
      cauchyBoundaryIntegral φ z + starRingEnd ℂ (cauchyConjBoundaryIntegral φ z) :=
  diskPoissonOp_eq_cauchy_add_conj_of_circleIntegrable (hφ.circleIntegrable zero_le_one) hz

/-! ### Part 2: Holomorphic radial growth and Lemma 1 (`Pois-Wp-lem`) -/

private lemma circleIntegrable_conj {φ : ℂ → ℂ} (hφ : CircleIntegrable φ 0 1) :
    CircleIntegrable (fun ζ ↦ starRingEnd ℂ (φ ζ)) 0 1 :=
  intervalIntegrable_iff.mpr
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (intervalIntegrable_iff.mp hφ))

/-- For circle-integrable boundary data `φ`, `cauchyBoundaryIntegral φ` is holomorphic on the
open unit disk `ball 0 1`. -/
theorem differentiableOn_cauchyBoundaryIntegral {φ : ℂ → ℂ} (hφ : CircleIntegrable φ 0 1) :
    DifferentiableOn ℂ (cauchyBoundaryIntegral φ) (Metric.ball 0 1) := by
  have hdiff :=
    (hasFPowerSeriesOn_cauchy_integral hφ (by positivity : (0 : ℝ≥0) < 1)).differentiableOn
  rw [Metric.eball_coe, NNReal.coe_one] at hdiff
  exact hdiff.congr fun z _ ↦ cauchyBoundaryIntegral_eq_circleIntegral φ z

/-- For circle-integrable boundary data `φ`, `cauchyConjBoundaryIntegral φ` is holomorphic on
the open unit disk `ball 0 1`. -/
theorem differentiableOn_cauchyConjBoundaryIntegral {φ : ℂ → ℂ} (hφ : CircleIntegrable φ 0 1) :
    DifferentiableOn ℂ (cauchyConjBoundaryIntegral φ) (Metric.ball 0 1) := by
  rw [funext (cauchyConjBoundaryIntegral_def φ)]
  exact (differentiableOn_cauchyBoundaryIntegral (circleIntegrable_conj hφ)).sub
    (differentiableOn_const _)

private lemma hasDerivAt_cauchyBoundaryIntegral {φ : ℂ → ℂ} (hφ : CircleIntegrable φ 0 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (cauchyBoundaryIntegral φ)
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, 1), (ζ - z₀)⁻¹ ^ 2 * φ ζ) z₀ := by
  have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let r₀ : ℝ := (1 - ‖z₀‖) / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  let s : Set ℂ := Metric.ball z₀ r₀
  let F : ℂ → ℂ → ℂ := fun x ζ ↦ (ζ - x)⁻¹ * φ ζ
  let F' : ℂ → ℂ → ℂ := fun x ζ ↦ (ζ - x)⁻¹ ^ 2 * φ ζ
  have hsub_ge : ∀ ζ ∈ Metric.sphere (0 : ℂ) |1|, ∀ x ∈ s, r₀ ≤ ‖ζ - x‖ := fun ζ hζ x hx ↦ by
    have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
    have hxz : ‖x - z₀‖ < r₀ := mem_ball_iff_norm.mp hx
    have hzx : ‖x‖ ≤ ‖x - z₀‖ + ‖z₀‖ := by simpa [sub_add_cancel] using norm_add_le (x - z₀) z₀
    have h1 := norm_sub_norm_le ζ x
    dsimp [r₀] at *; linarith
  have hnot_mem : ∀ x ∈ s, x ∉ Metric.sphere (0 : ℂ) |1| := fun x hx hmem ↦ by
    have h1 := hsub_ge x hmem x hx
    rw [sub_self, norm_zero] at h1
    linarith
  have hz₀_not : z₀ ∉ Metric.sphere (0 : ℂ) |1| := hnot_mem z₀ (mem_ball_self hr₀)
  have hF_meas : ∀ᶠ x in 𝓝 z₀,
      AEStronglyMeasurable (fun θ : ℝ ↦ F x (circleMap 0 1 θ))
        (volume.restrict (Ι 0 (2 * Real.pi))) := by
    filter_upwards [ball_mem_nhds z₀ hr₀] with x hx
    have hci : CircleIntegrable (F x) 0 1 := by
      simpa only [F, zpow_neg_one, smul_eq_mul] using hφ.sub_zpow_smul (-1) (hnot_mem x hx)
    exact (intervalIntegrable_iff.mp hci).aestronglyMeasurable
  have hF_int : CircleIntegrable (F z₀) 0 1 := by
    simpa only [F, zpow_neg_one, smul_eq_mul] using hφ.sub_zpow_smul (-1) hz₀_not
  have hF'_meas : AEStronglyMeasurable (fun θ : ℝ ↦ F' z₀ (circleMap 0 1 θ))
      (volume.restrict (Ι 0 (2 * Real.pi))) := by
    have hci : CircleIntegrable (F' z₀) 0 1 := by
      have heq : (fun ζ ↦ (ζ - z₀) ^ (-2 : ℤ) • φ ζ) = F' z₀ := by
        ext ζ; simp [F', zpow_neg, inv_pow, smul_eq_mul]
      rw [← heq]
      exact hφ.sub_zpow_smul (-2) hz₀_not
    exact (intervalIntegrable_iff.mp hci).aestronglyMeasurable
  have h_bound : ∀ ζ ∈ Metric.sphere (0 : ℂ) |1|, ∀ x ∈ s, ‖F' x ζ‖ ≤ r₀⁻¹ ^ 2 * ‖φ ζ‖ :=
    fun ζ hζ x hx ↦ by
      rw [show F' x ζ = (ζ - x)⁻¹ ^ 2 * φ ζ from rfl, norm_mul, norm_pow, norm_inv]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr₀ (hsub_ge ζ hζ x hx)) 2) (norm_nonneg _)
  have h_diff : ∀ ζ ∈ Metric.sphere (0 : ℂ) |1|, ∀ x ∈ s,
      HasDerivAt (fun t ↦ F t ζ) (F' x ζ) x := fun ζ hζ x hx ↦ by
    have hne : ζ - x ≠ 0 := norm_pos_iff.mp (hr₀.trans_le (hsub_ge ζ hζ x hx))
    have hinv : HasDerivAt (fun t : ℂ ↦ (ζ - t)⁻¹) ((ζ - x)⁻¹ ^ 2) x :=
      (((hasDerivAt_id x).const_sub ζ).inv hne).congr_deriv
        (by simp only [id_eq, neg_neg, one_div, ← inv_pow])
    exact hinv.mul_const (φ ζ)
  have hder := (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ hr₀)
    hF_meas hF_int hF'_meas h_bound (hφ.norm.const_mul (r₀⁻¹ ^ 2)) h_diff).2
  have hfun : cauchyBoundaryIntegral φ =
      fun x ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, 1), F x ζ := by
    ext x; rw [cauchyBoundaryIntegral_eq_circleIntegral, smul_eq_mul]; rfl
  rw [hfun]; exact hder.const_mul (2 * Real.pi * Complex.I : ℂ)⁻¹

private lemma norm_sub_le_two_mul_norm_sub {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) :
    let ζ₀ : ℂ := if z = 0 then 1 else (‖z‖ : ℂ)⁻¹ * z
    ‖ζ - ζ₀‖ ≤ 2 * ‖ζ - z‖ := by
  intro ζ₀
  have h1 : ‖ζ₀ - z‖ ≤ ‖ζ - z‖ := by
    by_cases hz0 : z = 0
    · simp [ζ₀, hz0, hζ]
    · have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
      have hζ₀_eq : ζ₀ = (‖z‖ : ℂ)⁻¹ * z := ite_eq_right_iff.mpr fun h ↦ (hz0 h).elim
      have hdiff : ζ₀ - z = ((1 - ‖z‖ : ℝ) : ℂ) * ζ₀ := by
        rw [hζ₀_eq]; push_cast
        have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        field_simp [hnz]
      have hζ₀_norm : ‖ζ₀‖ = 1 := by
        rw [hζ₀_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hnorm_pos.ne']
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hζ₀_norm, mul_one]
      linarith [norm_sub_norm_le ζ z]
  calc ‖ζ - ζ₀‖ = ‖(ζ - z) - (ζ₀ - z)‖ := by ring_nf
    _ ≤ ‖ζ - z‖ + ‖ζ₀ - z‖ := norm_sub_le _ _
    _ ≤ 2 * ‖ζ - z‖ := by linarith

private lemma integral_norm_exp_sub_ofReal_rpow_le {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∫ t in (0 : ℝ)..Real.pi, ‖Complex.exp (t * Complex.I) - (r : ℂ)‖ ^ ((α : ℝ) - 2) ≤
        K * (1 - r) ^ ((α : ℝ) - 1) := by
  have hα0' : (0 : ℝ) < (α : ℝ) := hα0
  have hα1' : (α : ℝ) < 1 := hα1
  let K₁ : ℝ := Real.pi * (1 / 2 : ℝ) ^ ((α : ℝ) - 2)
  let K₂ : ℝ := (2 : ℝ) ^ (2 - (α : ℝ)) * (Real.pi / (1 - (α : ℝ)))
  refine ⟨max K₁ K₂, le_trans (by positivity) (le_max_left _ _), fun r hr0 hr1 ↦ ?_⟩
  have hcont : Continuous fun t : ℝ ↦ ‖Complex.exp (t * Complex.I) - (r : ℂ)‖ ^ ((α : ℝ) - 2) :=
    Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl <| norm_ne_zero_iff.mpr <| sub_ne_zero.mpr
      fun h ↦ by
        have hn := congrArg norm h
        rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr0] at hn
        linarith
  by_cases hr_half : r < 1 / 2
  · have hpt : ∀ t ∈ Icc (0 : ℝ) Real.pi,
        ‖Complex.exp (t * Complex.I) - (r : ℂ)‖ ^ ((α : ℝ) - 2) ≤
          (1 / 2 : ℝ) ^ ((α : ℝ) - 2) := fun t _ ↦ by
      have hge : 1 / 2 ≤ ‖Complex.exp (t * Complex.I) - (r : ℂ)‖ := by
        have := norm_sub_norm_le (Complex.exp (t * Complex.I)) (r : ℂ)
        rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr0] at this
        linarith
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
    have hint := intervalIntegral.integral_mono_on Real.pi_pos.le (hcont.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    have hrpow : 1 ≤ (1 - r) ^ ((α : ℝ) - 1) := by
      simpa using Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith : 1 - r ≤ 1) (by linarith)
    calc ∫ t in (0 : ℝ)..Real.pi, ‖Complex.exp (t * Complex.I) - (r : ℂ)‖ ^ ((α : ℝ) - 2)
        ≤ K₁ := hint
      _ ≤ K₁ * (1 - r) ^ ((α : ℝ) - 1) := le_mul_of_one_le_right (by positivity) hrpow
      _ ≤ max K₁ K₂ * (1 - r) ^ ((α : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  · push Not at hr_half
    let δ : ℝ := 1 - r
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hpt : ∀ t ∈ Icc (0 : ℝ) Real.pi,
        ‖Complex.exp (t * Complex.I) - (r : ℂ)‖ ^ ((α : ℝ) - 2) ≤
          (2 : ℝ) ^ (2 - (α : ℝ)) * (δ + t / Real.pi) ^ ((α : ℝ) - 2) := fun t ht ↦ by
      have hcos := Real.cos_le_one_sub_mul_cos_sq (x := t) (by rw [abs_of_nonneg ht.1]; exact ht.2)
      have hsq : ‖Complex.exp (t * Complex.I) - (r : ℂ)‖ ^ 2 =
          (1 - r) ^ 2 + 2 * r * (1 - Real.cos t) := by
        have hexp : Complex.exp (t * Complex.I) - (r : ℂ) =
            ((Real.cos t - r : ℝ) : ℂ) + (Real.sin t : ℂ) * Complex.I := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
        rw [← Complex.normSq_eq_norm_sq, hexp, Complex.normSq_add_mul_I]
        nlinarith [Real.cos_sq_add_sin_sq t]
      have hge_sq : ((δ + t / Real.pi) / 2) ^ 2 ≤ ‖Complex.exp (t * Complex.I) - (r : ℂ)‖ ^ 2 := by
        have h1 : (t / Real.pi) ^ 2 ≤ 2 * r * (2 / Real.pi ^ 2 * t ^ 2) := by
          calc (t / Real.pi) ^ 2 ≤ 1 * (2 / Real.pi ^ 2 * t ^ 2) := by
                ring_nf; nlinarith [sq_nonneg (t / Real.pi)]
            _ ≤ 2 * r * (2 / Real.pi ^ 2 * t ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left
          (by linarith : 2 / Real.pi ^ 2 * t ^ 2 ≤ 1 - Real.cos t) (by linarith : 0 ≤ 2 * r)
        have h3 : ((δ + t / Real.pi) / 2) ^ 2 ≤ δ ^ 2 + (t / Real.pi) ^ 2 := by
          nlinarith [sq_nonneg (δ - t / Real.pi), sq_nonneg δ, sq_nonneg (t / Real.pi)]
        dsimp [δ] at *; linarith
      have hpos_lhs : 0 < (δ + t / Real.pi) / 2 := by have := ht.1; positivity
      have hge : (δ + t / Real.pi) / 2 ≤ ‖Complex.exp (t * Complex.I) - (r : ℂ)‖ := by
        nlinarith [norm_nonneg (Complex.exp (t * Complex.I) - (r : ℂ))]
      have hrpow_le := Real.rpow_le_rpow_of_nonpos hpos_lhs hge (by linarith : (α : ℝ) - 2 ≤ 0)
      refine hrpow_le.trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow (by have := ht.1; positivity) (by positivity),
        Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_sub, mul_comm]
    have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (δ + t / Real.pi) ^ ((α : ℝ) - 2))
        volume 0 Real.pi :=
      (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by have := ht.1; positivity)).intervalIntegrable_of_Icc Real.pi_pos.le
    have hint : ∫ t in (0 : ℝ)..Real.pi,
          ‖Complex.exp (t * Complex.I) - (r : ℂ)‖ ^ ((α : ℝ) - 2) ≤
        (2 : ℝ) ^ (2 - (α : ℝ)) * ∫ t in (0 : ℝ)..Real.pi, (δ + t / Real.pi) ^ ((α : ℝ) - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on Real.pi_pos.le (hcont.intervalIntegrable _ _)
        (hint_rhs.const_mul _) hpt
    have hftc : ∫ t in (0 : ℝ)..Real.pi, (δ + t / Real.pi) ^ ((α : ℝ) - 2) ≤
        (Real.pi / (1 - (α : ℝ))) * δ ^ ((α : ℝ) - 1) := by
      let F : ℝ → ℝ := fun t ↦ (Real.pi / ((α : ℝ) - 1)) * (δ + t / Real.pi) ^ ((α : ℝ) - 1)
      have hF : ∀ t ∈ uIcc (0 : ℝ) Real.pi,
          HasDerivAt F ((δ + t / Real.pi) ^ ((α : ℝ) - 2)) t := fun t ht ↦ by
        rw [uIcc_of_le Real.pi_pos.le] at ht
        have hpos : 0 < δ + t / Real.pi := by have := ht.1; positivity
        have hlin : HasDerivAt (fun s : ℝ ↦ δ + s / Real.pi) Real.pi⁻¹ t := by
          simpa using ((hasDerivAt_id t).div_const Real.pi).const_add δ
        have hrp := (Real.hasDerivAt_rpow_const (p := (α : ℝ) - 1) (Or.inl hpos.ne')).comp t hlin
        refine (hrp.const_mul (Real.pi / ((α : ℝ) - 1))).congr_deriv ?_
        have hne : (α : ℝ) - 1 ≠ 0 := by linarith
        rw [show (α : ℝ) - 1 - 1 = (α : ℝ) - 2 by ring]; field_simp [hne, Real.pi_ne_zero]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_rhs]
      dsimp [F]; rw [zero_div, add_zero, div_self Real.pi_ne_zero]
      have hpos1 : 0 < (δ + 1) ^ ((α : ℝ) - 1) := Real.rpow_pos_of_pos (by positivity) _
      have hpi_pos : 0 < Real.pi / (1 - (α : ℝ)) := div_pos Real.pi_pos (by linarith)
      have heq_sub : (Real.pi / ((α : ℝ) - 1)) * (δ + 1) ^ ((α : ℝ) - 1) -
          (Real.pi / ((α : ℝ) - 1)) * δ ^ ((α : ℝ) - 1) =
          (Real.pi / (1 - (α : ℝ))) * (δ ^ ((α : ℝ) - 1) - (δ + 1) ^ ((α : ℝ) - 1)) := by
        have hne1 : (α : ℝ) - 1 ≠ 0 := by linarith
        have hne2 : 1 - (α : ℝ) ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
      rw [heq_sub]; nlinarith
    calc ∫ t in (0 : ℝ)..Real.pi, ‖Complex.exp (t * Complex.I) - (r : ℂ)‖ ^ ((α : ℝ) - 2)
        ≤ (2 : ℝ) ^ (2 - (α : ℝ)) *
            ∫ t in (0 : ℝ)..Real.pi, (δ + t / Real.pi) ^ ((α : ℝ) - 2) := hint
      _ ≤ (2 : ℝ) ^ (2 - (α : ℝ)) * ((Real.pi / (1 - (α : ℝ))) * δ ^ ((α : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hftc (by positivity)
      _ = K₂ * (1 - r) ^ ((α : ℝ) - 1) := by dsimp [K₂, δ]; ring
      _ ≤ max K₁ K₂ * (1 - r) ^ ((α : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)

private lemma integral_norm_circleMap_sub_rpow_le {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖circleMap (0 : ℂ) 1 θ - z‖ ^ ((α : ℝ) - 2) ≤
        K * (1 - ‖z‖) ^ ((α : ℝ) - 1) := by
  obtain ⟨K₀, _, hbound⟩ := integral_norm_exp_sub_ofReal_rpow_le hα0 hα1
  refine ⟨2 * K₀, by positivity, fun z hz ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ ‖Complex.exp (t * Complex.I) - (‖z‖ : ℂ)‖ ^ ((α : ℝ) - 2)
  have hrot : ∀ θ : ℝ, ‖circleMap (0 : ℂ) 1 θ - z‖ ^ ((α : ℝ) - 2) = g (θ - z.arg) := fun θ ↦ by
    dsimp [g]
    have hexp_eq : circleMap (0 : ℂ) 1 θ - z =
        Complex.exp (z.arg * Complex.I) *
          (Complex.exp ((θ - z.arg : ℝ) * Complex.I) - (‖z‖ : ℂ)) := by
      have harg := Complex.norm_mul_exp_arg_mul_I z
      rw [mul_sub, ← Complex.exp_add, show circleMap (0 : ℂ) 1 θ = Complex.exp (θ * Complex.I) by
        simp [circleMap], mul_comm (Complex.exp (z.arg * Complex.I)) (‖z‖ : ℂ), harg]
      congr 2; push_cast; ring
    rw [hexp_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hper : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    dsimp [g]
    rw [show ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I = t * Complex.I + 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have heven : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    dsimp [g]
    have hconj : Complex.exp ((-t : ℝ) * Complex.I) - (‖z‖ : ℂ) =
        starRingEnd ℂ (Complex.exp (t * Complex.I) - (‖z‖ : ℂ)) := by
      rw [map_sub, ← Complex.exp_conj, Complex.conj_ofReal]
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj, Complex.norm_conj]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ - z.arg) =
      ∫ t in (-Real.pi)..Real.pi, g t := by
    rw [intervalIntegral.integral_comp_sub_right]
    have h1 := hper.intervalIntegral_add_eq (0 - z.arg) (-Real.pi)
    rw [show 0 - z.arg + 2 * Real.pi = 2 * Real.pi - z.arg by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    exact h1
  have hcont_g : Continuous g :=
    Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl <| norm_ne_zero_iff.mpr <| sub_ne_zero.mpr
      fun h ↦ by
        have hn := congrArg norm h
        rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg z)] at hn
        linarith [mem_ball_zero_iff.mp hz]
  have hsplit : ∫ t in (-Real.pi)..Real.pi, g t = 2 * ∫ t in (0 : ℝ)..Real.pi, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_g.intervalIntegrable (-Real.pi) 0) (hcont_g.intervalIntegrable 0 Real.pi)]
    have hc := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0) g
    simp only [neg_zero, neg_neg] at hc
    rw [← intervalIntegral.integral_congr fun t _ ↦ heven t, hc, two_mul]
  rw [intervalIntegral.integral_congr fun θ _ ↦ hrot θ, hshift, hsplit]
  calc 2 * ∫ t in (0 : ℝ)..Real.pi, g t
      ≤ 2 * (K₀ * (1 - ‖z‖) ^ ((α : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (hbound ‖z‖ (norm_nonneg z) (mem_ball_zero_iff.mp hz))
            zero_le_two
    _ = 2 * K₀ * (1 - ‖z‖) ^ ((α : ℝ) - 1) := by ring

/-- Radial derivative growth bound for `cauchyBoundaryIntegral`: for $\alpha \in (0, 1)$ and
$\varphi \in C^\alpha(\mathbb{T})$, $|\psi_1'(z)| \le C (1 - |z|)^{\alpha - 1}$ on
$\mathbb{D}$. -/
theorem exists_norm_deriv_cauchyBoundaryIntegral_le {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {H : ℝ≥0} {φ : ℂ → ℂ} (hφ : HolderOnWith H α φ (Metric.sphere 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv (cauchyBoundaryIntegral φ) z‖ ≤ C * (1 - ‖z‖) ^ ((α : ℝ) - 1) := by
  have hφ_ci : CircleIntegrable φ 0 1 := by
    have hcont : ContinuousOn φ (Metric.sphere 0 |1|) := by
      rw [abs_one]; exact hφ.continuousOn hα0
    exact hcont.circleIntegrable'
  obtain ⟨K, _, hK⟩ := integral_norm_circleMap_sub_rpow_le hα0 hα1
  refine ⟨(2 * Real.pi)⁻¹ * ((H : ℝ) * (2 : ℝ) ^ (α : ℝ) * K), by positivity, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_not : z ∉ Metric.sphere (0 : ℂ) |1| := by
    simp only [mem_sphere_zero_iff_norm, abs_one]; exact hz1.ne
  let ζ₀ : ℂ := if z = 0 then 1 else (‖z‖ : ℂ)⁻¹ * z
  have hζ₀_sphere : ζ₀ ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    by_cases hz0 : z = 0
    · simp [ζ₀, hz0]
    · have hζ₀_eq : ζ₀ = (‖z‖ : ℂ)⁻¹ * z := ite_eq_right_iff.mpr fun h ↦ (hz0 h).elim
      rw [hζ₀_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have hzero_ci : (∮ ζ in C(0, 1), (ζ - z)⁻¹ ^ 2 * φ ζ₀) = 0 := by
    rw [show (fun ζ : ℂ ↦ (ζ - z)⁻¹ ^ 2 * φ ζ₀) = fun ζ : ℂ ↦ φ ζ₀ * (ζ - z) ^ (-2 : ℤ) by
      ext ζ; simp [zpow_neg, inv_pow, mul_comm], circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_zpow_of_ne (by decide : (-2 : ℤ) ≠ -1) 0 z 1, mul_zero]
  have hi1 : CircleIntegrable (fun ζ ↦ (ζ - z)⁻¹ ^ 2 * φ ζ) 0 1 := by
    have heq : (fun ζ ↦ (ζ - z) ^ (-2 : ℤ) • φ ζ) = fun ζ ↦ (ζ - z)⁻¹ ^ 2 * φ ζ := by
      ext ζ; simp [zpow_neg, inv_pow, smul_eq_mul]
    rw [← heq]; exact hφ_ci.sub_zpow_smul (-2) hz_not
  have hi2 : CircleIntegrable (fun ζ ↦ (ζ - z)⁻¹ ^ 2 * φ ζ₀) 0 1 := by
    have heq : (fun ζ ↦ (ζ - z) ^ (-2 : ℤ) • φ ζ₀) = fun ζ ↦ (ζ - z)⁻¹ ^ 2 * φ ζ₀ := by
      ext ζ; simp [zpow_neg, inv_pow, smul_eq_mul]
    rw [← heq]; exact (circleIntegrable_const _ _ _).sub_zpow_smul (-2) hz_not
  have hder_eq : deriv (cauchyBoundaryIntegral φ) z =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(0, 1), (ζ - z)⁻¹ ^ 2 * (φ ζ - φ ζ₀) := by
    rw [(hasDerivAt_cauchyBoundaryIntegral hφ_ci hz).deriv]
    have hsub_ci := circleIntegral.integral_sub hi1 hi2
    rw [hzero_ci, sub_zero] at hsub_ci
    exact congrArg _
      (hsub_ci.symm.trans (circleIntegral.integral_congr zero_le_one fun ζ _ ↦ by ring))
  have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖deriv (circleMap 0 1) θ •
          ((circleMap 0 1 θ - z)⁻¹ ^ 2 * (φ (circleMap 0 1 θ) - φ ζ₀))‖ ≤
        ((H : ℝ) * (2 : ℝ) ^ (α : ℝ)) * ‖circleMap (0 : ℂ) 1 θ - z‖ ^ ((α : ℝ) - 2) :=
    fun θ _ ↦ by
      have hcm_norm : ‖circleMap (0 : ℂ) 1 θ‖ = 1 := by simp
      have hcm_sub_pos : 0 < ‖circleMap (0 : ℂ) 1 θ - z‖ := by
        linarith [norm_sub_norm_le (circleMap (0 : ℂ) 1 θ) z]
      have hhol : ‖φ (circleMap (0 : ℂ) 1 θ) - φ ζ₀‖ ≤
          (H : ℝ) * ‖circleMap (0 : ℂ) 1 θ - ζ₀‖ ^ (α : ℝ) := by
        simpa only [Complex.dist_eq] using
          hφ.dist_le (mem_sphere_zero_iff_norm.mpr hcm_norm) hζ₀_sphere
      have hrpow_hol : ‖circleMap (0 : ℂ) 1 θ - ζ₀‖ ^ (α : ℝ) ≤
          (2 : ℝ) ^ (α : ℝ) * ‖circleMap (0 : ℂ) 1 θ - z‖ ^ (α : ℝ) := by
        rw [← Real.mul_rpow zero_le_two (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le_two_mul_norm_sub hcm_norm hz1) hα0.le
      have hhol2 : ‖φ (circleMap (0 : ℂ) 1 θ) - φ ζ₀‖ ≤
          (H : ℝ) * ((2 : ℝ) ^ (α : ℝ) * ‖circleMap (0 : ℂ) 1 θ - z‖ ^ (α : ℝ)) :=
        hhol.trans (mul_le_mul_of_nonneg_left hrpow_hol H.coe_nonneg)
      rw [deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, abs_one, norm_I, mul_one,
        one_mul, norm_mul, norm_pow, norm_inv]
      calc ‖circleMap 0 1 θ - z‖⁻¹ ^ 2 * ‖φ (circleMap 0 1 θ) - φ ζ₀‖
          ≤ ‖circleMap 0 1 θ - z‖⁻¹ ^ 2 *
              ((H : ℝ) * ((2 : ℝ) ^ (α : ℝ) * ‖circleMap (0 : ℂ) 1 θ - z‖ ^ (α : ℝ))) :=
            mul_le_mul_of_nonneg_left hhol2 (by positivity)
        _ = (H : ℝ) * (2 : ℝ) ^ (α : ℝ) *
              (‖circleMap 0 1 θ - z‖ ^ (-2 : ℝ) * ‖circleMap 0 1 θ - z‖ ^ (α : ℝ)) := by
            rw [Real.rpow_neg hcm_sub_pos.le, Real.rpow_two, inv_pow]; ring
        _ = (H : ℝ) * (2 : ℝ) ^ (α : ℝ) * ‖circleMap 0 1 θ - z‖ ^ ((α : ℝ) - 2) := by
            rw [← Real.rpow_add hcm_sub_pos, add_comm (-2 : ℝ) (α : ℝ)]; rfl
  have hcont_rhs : Continuous fun θ : ℝ ↦ ‖circleMap (0 : ℂ) 1 θ - z‖ ^ ((α : ℝ) - 2) :=
    Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl <| norm_ne_zero_iff.mpr <| sub_ne_zero.mpr
      fun h ↦ by
        have hn := congrArg norm h
        simp only [norm_circleMap_zero, abs_one] at hn; linarith
  have hi_diff : CircleIntegrable (fun ζ ↦ (ζ - z)⁻¹ ^ 2 * (φ ζ - φ ζ₀)) 0 1 := by
    have heq : (fun ζ ↦ (ζ - z)⁻¹ ^ 2 * φ ζ) - (fun ζ ↦ (ζ - z)⁻¹ ^ 2 * φ ζ₀) =
        fun ζ ↦ (ζ - z)⁻¹ ^ 2 * (φ ζ - φ ζ₀) := by ext ζ; simp only [Pi.sub_apply]; ring
    rw [← heq]; exact hi1.sub hi2
  have hint_mono := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    hi_diff.out.norm ((hcont_rhs.const_mul _).intervalIntegrable 0 (2 * Real.pi)) hpt
  rw [intervalIntegral.integral_const_mul] at hint_mono
  rw [hder_eq, norm_mul, show ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by simp]
  calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, 1), (ζ - z)⁻¹ ^ 2 * (φ ζ - φ ζ₀)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖deriv (circleMap 0 1) θ •
            ((circleMap 0 1 θ - z)⁻¹ ^ 2 * (φ (circleMap 0 1 θ) - φ ζ₀))‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm
          Real.two_pi_pos.le) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (((H : ℝ) * (2 : ℝ) ^ (α : ℝ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖circleMap 0 1 θ - z‖ ^ ((α : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left hint_mono (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (((H : ℝ) * (2 : ℝ) ^ (α : ℝ)) * (K * (1 - ‖z‖) ^ ((α : ℝ) - 1))) := by
        gcongr; exact hK z hz
    _ = (2 * Real.pi)⁻¹ * ((H : ℝ) * (2 : ℝ) ^ (α : ℝ) * K) * (1 - ‖z‖) ^ ((α : ℝ) - 1) := by
        ring

private lemma wirtingerDeriv_diskPoissonOp_eq {φ : ℂ → ℂ} (hφ : CircleIntegrable φ 0 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.wirtingerDeriv (diskPoissonOp φ) z 1 = deriv (cauchyBoundaryIntegral φ) z ∧
      TauCeti.conjWirtingerDeriv (diskPoissonOp φ) z 1 =
        starRingEnd ℂ (deriv (cauchyBoundaryIntegral (fun ζ ↦ starRingEnd ℂ (φ ζ))) z) := by
  have h1 := (differentiableOn_cauchyBoundaryIntegral hφ).differentiableAt (isOpen_ball.mem_nhds hz)
  have h2 :=
    (differentiableOn_cauchyConjBoundaryIntegral hφ).differentiableAt (isOpen_ball.mem_nhds hz)
  have hconj2_diff :
      DifferentiableAt ℝ (fun w ↦ starRingEnd ℂ (cauchyConjBoundaryIntegral φ w)) z :=
    Complex.conjCLE.differentiableAt.comp z (h2.restrictScalars ℝ)
  have hev : diskPoissonOp φ =ᶠ[𝓝 z]
      fun w ↦ cauchyBoundaryIntegral φ w + starRingEnd ℂ (cauchyConjBoundaryIntegral φ w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact diskPoissonOp_eq_cauchy_add_conj_of_circleIntegrable hφ hw
  have hfd_conj : fderiv ℝ (fun w ↦ starRingEnd ℂ (cauchyConjBoundaryIntegral φ w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (cauchyConjBoundaryIntegral φ) z) :=
    ((Complex.conjCLE.hasFDerivAt (x := cauchyConjBoundaryIntegral φ z)).comp z
      (h2.restrictScalars ℝ).hasFDerivAt).fderiv
  have hmul_I : fderiv ℂ (cauchyConjBoundaryIntegral φ) z Complex.I =
      Complex.I * fderiv ℂ (cauchyConjBoundaryIntegral φ) z 1 := by
    simpa only [smul_eq_mul, mul_one] using
      (fderiv ℂ (cauchyConjBoundaryIntegral φ) z).map_smul Complex.I (1 : ℂ)
  have hw2 : TauCeti.wirtingerDeriv (fun w ↦ starRingEnd ℂ (cauchyConjBoundaryIntegral φ w)) z 1 =
      0 := by
    rw [TauCeti.wirtingerDeriv_apply, hfd_conj, h2.fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, mul_one, hmul_I, map_mul,
      Complex.conj_I]
    ring_nf; simp [Complex.I_sq]
  have hcw2 : TauCeti.conjWirtingerDeriv
        (fun w ↦ starRingEnd ℂ (cauchyConjBoundaryIntegral φ w)) z 1 =
      starRingEnd ℂ (deriv (cauchyConjBoundaryIntegral φ) z) := by
    rw [TauCeti.conjWirtingerDeriv_apply, hfd_conj, h2.fderiv_restrictScalars ℝ,
      ← fderiv_apply_one_eq_deriv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, mul_one, hmul_I, map_mul,
      Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  have hder2 : deriv (cauchyConjBoundaryIntegral φ) z =
      deriv (cauchyBoundaryIntegral (fun ζ ↦ starRingEnd ℂ (φ ζ))) z := by
    rw [funext (cauchyConjBoundaryIntegral_def φ), deriv_sub_const]
  refine ⟨?_, ?_⟩
  · rw [hev.wirtingerDeriv_eq, show (fun w ↦ cauchyBoundaryIntegral φ w +
        starRingEnd ℂ (cauchyConjBoundaryIntegral φ w)) =
        cauchyBoundaryIntegral φ + fun w ↦ starRingEnd ℂ (cauchyConjBoundaryIntegral φ w) from rfl,
      TauCeti.wirtingerDeriv_add (h1.restrictScalars ℝ) hconj2_diff, add_apply, hw2, add_zero,
      h1.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  · rw [hev.conjWirtingerDeriv_eq, show (fun w ↦ cauchyBoundaryIntegral φ w +
        starRingEnd ℂ (cauchyConjBoundaryIntegral φ w)) =
        cauchyBoundaryIntegral φ + fun w ↦ starRingEnd ℂ (cauchyConjBoundaryIntegral φ w) from rfl,
      TauCeti.conjWirtingerDeriv_add (h1.restrictScalars ℝ) hconj2_diff, add_apply,
      h1.conjWirtingerDeriv_eq_zero, zero_apply, zero_add, hcw2, hder2]

/-- Radial growth bound for the Wirtinger derivatives and total real Fréchet derivative of
`diskPoissonOp φ` on `ball 0 1` when $\varphi \in C^\alpha(\mathbb{T})$ ($0 < \alpha < 1$). -/
theorem exists_norm_wirtinger_diskPoissonOp_le {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {H : ℝ≥0} {φ : ℂ → ℂ} (hφ : HolderOnWith H α φ (Metric.sphere 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.wirtingerDeriv (diskPoissonOp φ) z 1‖ ≤ C * (1 - ‖z‖) ^ ((α : ℝ) - 1) ∧
      ‖TauCeti.conjWirtingerDeriv (diskPoissonOp φ) z 1‖ ≤ C * (1 - ‖z‖) ^ ((α : ℝ) - 1) ∧
      ‖fderiv ℝ (diskPoissonOp φ) z‖ ≤ C * (1 - ‖z‖) ^ ((α : ℝ) - 1) := by
  have hφ_conj : HolderOnWith H α (fun ζ ↦ starRingEnd ℂ (φ ζ)) (Metric.sphere 0 1) :=
    fun ζ hζ η hη ↦ by rw [Complex.isometry_conj.edist_eq]; exact hφ ζ hζ η hη
  have hφ_ci : CircleIntegrable φ 0 1 := by
    rw [← abs_one] at hφ; exact (hφ.continuousOn hα0).circleIntegrable'
  obtain ⟨C₁, hC₁, hB₁⟩ := exists_norm_deriv_cauchyBoundaryIntegral_le hα0 hα1 hφ
  obtain ⟨C₂, hC₂, hB₂⟩ := exists_norm_deriv_cauchyBoundaryIntegral_le hα0 hα1 hφ_conj
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun z hz ↦ ?_⟩
  have hpos : 0 ≤ (1 - ‖z‖) ^ ((α : ℝ) - 1) :=
    Real.rpow_nonneg (by linarith [mem_ball_zero_iff.mp hz]) _
  obtain ⟨hw, hcw⟩ := wirtingerDeriv_diskPoissonOp_eq hφ_ci hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hw]; exact (hB₁ z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) hpos)
  · rw [hcw, Complex.norm_conj]
    exact (hB₂ z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hpos)
  · refine (TauCeti.norm_fderiv_le_norm_wirtingerDeriv_add_norm_conjWirtingerDeriv _ _).trans ?_
    rw [hw, hcw, Complex.norm_conj, add_mul]; exact add_le_add (hB₁ z hz) (hB₂ z hz)

/-- Polar integrability on the unit disk: $(1 - |z|)^\beta$ is integrable on `ball 0 1` for
every $\beta > -1$. -/
theorem integrableOn_one_sub_norm_rpow_ball {β : ℝ} (hβ : -1 < β) :
    IntegrableOn (fun z : ℂ ↦ (1 - ‖z‖) ^ β) (Metric.ball 0 1) volume := by
  have hm : AEStronglyMeasurable (fun z : ℂ ↦ (1 - ‖z‖) ^ β)
      ((volume : Measure ℂ).restrict (Metric.ball 0 1)) :=
    ((measurable_const.sub measurable_norm).pow_const β).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  let g : ℂ → ℝ≥0∞ :=
    (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖z‖) ^ β))
  have hlin_eq : ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖(1 - ‖z‖) ^ β‖ₑ ∂volume = ∫⁻ z, g z ∂volume := by
    rw [← lintegral_indicator isOpen_ball.measurableSet]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · have hnn : 0 ≤ (1 - ‖z‖) ^ β := Real.rpow_nonneg (by linarith [mem_ball_zero_iff.mp hz]) _
      simp only [g, Set.indicator_of_mem hz, ← ofReal_norm, Real.norm_of_nonneg hnn]
    · simp [g, Set.indicator_of_notMem hz]
  rw [hlin_eq, ← Complex.lintegral_comp_polarCoord_symm g]
  have hdom : ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p) ∂volume ≤
      ∫⁻ p in Complex.polarCoord.target,
        (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal ((1 - r) ^ β)) p.1 ∂volume := by
    refine setLIntegral_mono_ae' (measurableSet_Ioi.prod measurableSet_Ioo)
      (Eventually.of_forall fun p hp ↦ ?_)
    have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    by_cases hp1 : p.1 < 1
    · have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hnorm_p]; exact hp1
      simp only [g, Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hp.1, hp1⟩),
        hnorm_p, smul_eq_mul]
      exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hp1.le)
    · have hnot : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hnorm_p]; exact hp1
      have hnot_ioo : p.1 ∉ Ioo (0 : ℝ) 1 := fun h ↦ hp1 h.2
      dsimp only [g]; rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot_ioo, smul_zero]
  have h1d : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ β) ∂volume < ⊤ := by
    have hrpow := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 hβ
    have hpre : (fun r : ℝ ↦ 1 - r) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext r; simp only [Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    have hi := ((volume.measurePreserving_sub_left 1).integrableOn_comp_preimage
      (MeasurableEquiv.subLeft 1).measurableEmbedding).2 hrpow
    rw [hpre] at hi
    have hcongr : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ β) ∂volume =
        ∫⁻ r in Ioo (0 : ℝ) 1, ‖(1 - r) ^ β‖ₑ ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hr.2]) _)]
    exact hcongr ▸ hi.2
  have hprod : ∫⁻ p in Complex.polarCoord.target,
        (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal ((1 - r) ^ β)) p.1 ∂volume =
      (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ β) ∂volume) *
        volume (Ioo (-Real.pi) Real.pi) := by
    have htar : (volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target =
        (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
      rw [Complex.polarCoord_target, Measure.volume_eq_prod, Measure.prod_restrict]
    have hmeas : Measurable (fun p : ℝ × ℝ ↦
        (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal ((1 - r) ^ β)) p.1) :=
      ((((measurable_const.sub measurable_id).pow_const β).ennreal_ofReal).indicator
        measurableSet_Ioo).comp measurable_fst
    rw [htar, lintegral_prod_symm _ hmeas.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    congr 1
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
  exact hdom.trans_lt (hprod ▸ ENNReal.mul_lt_top h1d
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))

private lemma isFiniteMeasure_restrict_ball_one :
    IsFiniteMeasure ((volume : Measure ℂ).restrict (Metric.ball 0 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private lemma memLp_of_continuousOn_closedBall {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall 0 1)) (p : ℝ≥0∞) :
    MemLp f p ((volume : Measure ℂ).restrict unitDisk) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  let _ := isFiniteMeasure_restrict_ball_one
  rw [unitDisk_def]
  refine (memLp_top_of_bound ((hf.mono ball_subset_closedBall).aestronglyMeasurable
      isOpen_ball.measurableSet) M ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
  exact hM z (ball_subset_closedBall hz)

/-- Lemma 1 (`Pois-Wp-lem`), $L^p$ part: for boundary data $\varphi \in C(\mathbb{T})$,
`diskPoissonOp φ` belongs to $L^p(\mathbb{D})$ for every exponent $p \in [0, \infty]$ (and in
particular every $0 < p < (1 - \alpha)^{-1}$). -/
theorem memLp_diskPoissonOp_of_continuousOn {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.sphere 0 1)) (p : ℝ≥0∞) :
    MemLp (diskPoissonOp φ) p ((volume : Measure ℂ).restrict unitDisk) :=
  memLp_of_continuousOn_closedBall (continuousOn_closedBall_diskPoissonOp hφ) p

private lemma memLp_one_sub_norm_rpow_unitDisk {α : ℝ≥0} (hα1 : α < 1) {p : ℝ} (hp0 : 0 < p)
    (hp_lt : p < (1 - (α : ℝ))⁻¹) :
    MemLp (fun z : ℂ ↦ (1 - ‖z‖) ^ ((α : ℝ) - 1)) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) := by
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ (1 - ‖z‖) ^ ((α : ℝ) - 1))
      ((volume : Measure ℂ).restrict unitDisk) :=
    ((measurable_const.sub measurable_norm).pow_const _).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
  have hprod_lt : p * (1 - (α : ℝ)) < 1 := by
    calc p * (1 - (α : ℝ)) < (1 - (α : ℝ))⁻¹ * (1 - (α : ℝ)) :=
          mul_lt_mul_of_pos_right hp_lt h1α
      _ = 1 := inv_mul_cancel₀ h1α.ne'
  rw [unitDisk_def]
  refine (integrableOn_one_sub_norm_rpow_ball (β := ((α : ℝ) - 1) * p) (by linarith)).congr_fun
    (fun z hz ↦ ?_) isOpen_ball.measurableSet
  have hpos : 0 < 1 - ‖z‖ := by linarith [mem_ball_zero_iff.mp hz]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le]

/-- Lemma 1 (`Pois-Wp-lem`), holomorphic Wirtinger derivative part: for $\varphi \in
C^\alpha(\mathbb{T})$ ($0 < \alpha < 1$) and $0 < p < (1 - \alpha)^{-1}$,
$\partial (\mathcal{P}\varphi) \in L^p(\mathbb{D})$. -/
theorem memLp_wirtingerDeriv_diskPoissonOp_of_holderOn {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {H : ℝ≥0} {φ : ℂ → ℂ} (hφ : HolderOnWith H α φ (Metric.sphere 0 1))
    {p : ℝ} (hp0 : 0 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹) :
    MemLp (fun z ↦ TauCeti.wirtingerDeriv (diskPoissonOp φ) z 1) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) := by
  obtain ⟨C, _, hC⟩ := exists_norm_wirtinger_diskPoissonOp_le hα0 hα1 hφ
  refine ((memLp_one_sub_norm_rpow_unitDisk hα1 hp0 hp_lt).const_mul C).mono'
    (Complex.measurable_planarWirtingerDeriv (diskPoissonOp φ)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz; exact (hC z hz).1

/-- Lemma 1 (`Pois-Wp-lem`), antiholomorphic Wirtinger derivative part: for $\varphi \in
C^\alpha(\mathbb{T})$ ($0 < \alpha < 1$) and $0 < p < (1 - \alpha)^{-1}$,
$\overline{\partial} (\mathcal{P}\varphi) \in L^p(\mathbb{D})$. -/
theorem memLp_conjWirtingerDeriv_diskPoissonOp_of_holderOn {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {H : ℝ≥0} {φ : ℂ → ℂ} (hφ : HolderOnWith H α φ (Metric.sphere 0 1))
    {p : ℝ} (hp0 : 0 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹) :
    MemLp (fun z ↦ TauCeti.conjWirtingerDeriv (diskPoissonOp φ) z 1) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) := by
  obtain ⟨C, _, hC⟩ := exists_norm_wirtinger_diskPoissonOp_le hα0 hα1 hφ
  refine ((memLp_one_sub_norm_rpow_unitDisk hα1 hp0 hp_lt).const_mul C).mono'
    (Complex.measurable_planarWirtingerDerivBar (diskPoissonOp φ)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz; exact (hC z hz).2.1

/-- Lemma 1 (`Pois-Wp-lem`), total Fréchet derivative part: for $\varphi \in
C^\alpha(\mathbb{T})$ ($0 < \alpha < 1$) and $0 < p < (1 - \alpha)^{-1}$,
$D(\mathcal{P}\varphi) \in L^p(\mathbb{D})$. -/
theorem memLp_fderiv_diskPoissonOp_of_holderOn {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {H : ℝ≥0} {φ : ℂ → ℂ} (hφ : HolderOnWith H α φ (Metric.sphere 0 1))
    {p : ℝ} (hp0 : 0 < p) (hp_lt : p < (1 - (α : ℝ))⁻¹) :
    MemLp (fderiv ℝ (diskPoissonOp φ)) (ENNReal.ofReal p)
      ((volume : Measure ℂ).restrict unitDisk) := by
  obtain ⟨C, _, hC⟩ := exists_norm_wirtinger_diskPoissonOp_le hα0 hα1 hφ
  refine ((memLp_one_sub_norm_rpow_unitDisk hα1 hp0 hp_lt).const_mul C).mono'
    (measurable_fderiv ℝ (diskPoissonOp φ)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz; exact (hC z hz).2.2

private lemma exists_w1p_clm_comp_smooth {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : ℂ → ℂ}
    (hcd : ContDiffOn ℝ 1 f unitDisk)
    (hV : MemLp f q ((volume : Measure ℂ).restrict unitDisk))
    (hD : MemLp (fderiv ℝ f) q ((volume : Measure ℂ).restrict unitDisk)) (L : ℂ →L[ℝ] ℝ) :
    ∃ u : TauCeti.W1p (volume : Measure ℂ) unitDisk q,
      TauCeti.W1p.value u =ᵐ[(volume : Measure ℂ).restrict unitDisk] (fun z ↦ L (f z)) ∧
      TauCeti.W1p.gradient u =ᵐ[(volume : Measure ℂ).restrict unitDisk] ∇ (fun z ↦ L (f z)) := by
  have hdiff : DifferentiableOn ℝ f unitDisk := hcd.differentiableOn one_ne_zero
  have hfd_ae : fderiv ℝ (fun z ↦ L (f z)) =ᵐ[(volume : Measure ℂ).restrict unitDisk]
      fun z ↦ L.comp (fderiv ℝ f z) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have hdz := (hdiff.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt
    exact (L.hasFDerivAt.comp z hdz).fderiv
  have hfd := ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L).comp_memLp' hD).ae_eq hfd_ae.symm
  have hgrad : MemLp (∇ (fun z ↦ L (f z))) q ((volume : Measure ℂ).restrict unitDisk) := by
    rw [show ∇ (fun z ↦ L (f z)) =
        fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (fun w ↦ L (f w)) z) by ext z; rfl]
    exact (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearMap.comp_memLp' hfd
  exact TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (L.contDiff.comp_contDiffOn hcd) (L.comp_memLp' hV) hgrad

/-- **Lemma 1 (`Pois-Wp-lem`)**: for $\varphi \in C^\alpha(\mathbb{T})$ ($0 < \alpha < 1$) and
$1 \le p < (1 - \alpha)^{-1}$, both the real and imaginary parts of `diskPoissonOp φ` belong to
the Sobolev space $W^{1,p}(\mathbb{D})$, and `fderiv ℝ (diskPoissonOp φ)` is a weak Fréchet
derivative of `diskPoissonOp φ` on $\mathbb{D}$. -/
theorem exists_w1p_re_im_diskPoissonOp_of_holderOn {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {H : ℝ≥0} {φ : ℂ → ℂ} (hφ : HolderOnWith H α φ (Metric.sphere 0 1))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp_lt : p < (1 - (α : ℝ))⁻¹) :
    (∃ u : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p),
      TauCeti.W1p.value u =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        (fun z ↦ (diskPoissonOp φ z).re) ∧
      TauCeti.W1p.gradient u =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        ∇ (fun z ↦ (diskPoissonOp φ z).re)) ∧
    (∃ v : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p),
      TauCeti.W1p.value v =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        (fun z ↦ (diskPoissonOp φ z).im) ∧
      TauCeti.W1p.gradient v =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        ∇ (fun z ↦ (diskPoissonOp φ z).im)) ∧
    TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (diskPoissonOp φ)
      (fderiv ℝ (diskPoissonOp φ)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp Fact.out)
  have hφ_cont : ContinuousOn φ (Metric.sphere 0 1) := hφ.continuousOn hα0
  have hφ_ci : CircleIntegrable φ 0 1 := by
    rw [← abs_one] at hφ_cont; exact hφ_cont.circleIntegrable'
  have hcd : ContDiffOn ℝ 1 (diskPoissonOp φ) unitDisk :=
    (contDiffOn_ball_diskPoissonOp hφ_ci).of_le (by simp)
  have hmemP := memLp_diskPoissonOp_of_continuousOn hφ_cont (ENNReal.ofReal p)
  have hmemD := memLp_fderiv_diskPoissonOp_of_holderOn hα0 hα1 hφ hp0 hp_lt
  have hweak : TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (diskPoissonOp φ)
      (fderiv ℝ (diskPoissonOp φ)) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hcd.continuousOn_fderiv_of_isOpen unitDisk.isOpen le_rfl).locallyIntegrableOn
        unitDisk.isOpen.measurableSet)
      fun z hz ↦ (hcd.differentiableOn one_ne_zero).differentiableAt (unitDisk.isOpen.mem_nhds hz)
  exact ⟨exists_w1p_clm_comp_smooth hcd hmemP hmemD Complex.reCLM,
    exists_w1p_clm_comp_smooth hcd hmemP hmemD Complex.imCLM, hweak⟩

/-! ### Part 3: Regularity, uniform bound, and weak derivatives of `diskGreenDerivOp` -/

private lemma memLp_indicator_ball {p : ℝ≥0∞} {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    MemLp ((Metric.ball (0 : ℂ) 1).indicator φ) p volume :=
  (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (by rwa [← unitDisk_def])

private lemma integrableOn_ball_of_memLp_unitDisk {p : ℝ≥0∞} (hp1 : 1 ≤ p) {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    IntegrableOn φ (Metric.ball (0 : ℂ) 1) volume := by
  let _ := isFiniteMeasure_restrict_ball_one
  rw [unitDisk_def] at hφ; exact hφ.integrable hp1

/-- For $\varphi \in L^p(\mathbb{D})$ with $2 < p < \infty$, `diskGreenDerivOp φ` is continuous on
the closed unit disk `closedBall 0 1`. -/
theorem continuousOn_closedBall_diskGreenDerivOp_of_memLp {p : ℝ≥0∞} (hp2 : 2 < p)
    (hptop : p ≠ ⊤) {φ : ℂ → ℂ} (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    ContinuousOn (diskGreenDerivOp φ) (Metric.closedBall 0 1) := by
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp2.le
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  let hext : ℂ → ℂ := (Metric.ball (0 : ℂ) 1).indicator φ
  have hhext : MemLp hext p volume := memLp_indicator_ball hφ
  have hsupp : Function.support hext ⊆ Metric.closedBall 0 1 :=
    Set.support_indicator_subset.trans ball_subset_closedBall
  have hT_cont := (Complex.cauchyTransform_hasWeakFDerivOn_and_continuous hp2 hptop hhext hsupp).1
  have hT_cob : Tendsto (TauCeti.cauchyTransform hext) (Bornology.cobounded ℂ) (𝓝 0) :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1)
      hsupp).tendsto_cauchyTransform_cobounded
      ((integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_ball_of_memLp_unitDisk hp1 hφ))
  let T₂ : ℂ → ℂ := fun z ↦
    if z = 0 then 0 else TauCeti.cauchyTransform hext (1 / starRingEnd ℂ z)
  have hT₂_cont : Continuous T₂ := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz0 : z = 0
    · subst hz0
      have hlim_inv : Tendsto (fun w : ℂ ↦ 1 / starRingEnd ℂ w) (𝓝[≠] 0)
          (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        have hinv : Tendsto (fun w : ℂ ↦ ‖w‖⁻¹) (𝓝[≠] 0) atTop :=
          (tendsto_norm_sub_self_nhdsNE (0 : ℂ)).inv_tendsto_nhdsGT_zero.congr (by intro w; simp)
        simpa only [one_div, norm_inv, Complex.norm_conj] using hinv
      have hlim : Tendsto T₂ (𝓝[≠] (0 : ℂ)) (𝓝 (T₂ 0)) := by
        rw [show T₂ 0 = 0 from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        exact (hT_cob.comp hlim_inv).congr' (eventually_nhdsWithin_of_forall fun w hw ↦
          (ite_eq_right_iff.mpr fun h ↦ (hw h).elim).symm)
      exact continuousWithinAt_compl_self.mp hlim
    · have hev : T₂ =ᶠ[𝓝 z] fun w ↦ TauCeti.cauchyTransform hext (1 / starRingEnd ℂ w) := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        exact ite_eq_right_iff.mpr fun h ↦ (hw h).elim
      exact ((hT_cont.continuousAt).comp
        (continuousAt_const.div Complex.conjCLE.continuousAt (by simp [hz0]))).congr hev.symm
  refine (hT_cont.neg.add hT₂_cont).continuousOn.congr fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0
    simpa only [Pi.add_apply, Pi.neg_apply, T₂, ↓reduceIte, add_zero] using
      diskGreenDerivOp_zero_eq_neg_cauchyTransform φ
  · have hφ_ball : MemLp φ p ((volume : Measure ℂ).restrict (Metric.ball 0 1)) := by
      rwa [← unitDisk_def]
    simpa only [Pi.add_apply, Pi.neg_apply, T₂, hz0, ↓reduceIte] using
      diskGreenDerivOp_eq_cauchyTransform_sub_of_memLp hp2 hφ_ball hz0 hz

/-- Uniform $L^p(\mathbb{D}) \to C(\overline{\mathbb{D}})$ operator bound for `diskGreenDerivOp`
when $2 < p < \infty$. -/
theorem exists_norm_diskGreenDerivOp_le_closedBall {p : ℝ≥0∞} (hp2 : 2 < p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℂ),
      MemLp φ p ((volume : Measure ℂ).restrict unitDisk) →
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
          ‖diskGreenDerivOp φ z‖ ≤
            C * (eLpNorm φ p ((volume : Measure ℂ).restrict unitDisk)).toReal := by
  obtain ⟨C₀, _, hC₀⟩ := Complex.exists_norm_cauchyTransform_le_global hp2 hptop 1
  refine ⟨2 * C₀ + 1, by linarith, fun φ hφ z hz ↦ ?_⟩
  let hext : ℂ → ℂ := (Metric.ball (0 : ℂ) 1).indicator φ
  have hT_le : ∀ w : ℂ, ‖TauCeti.cauchyTransform hext w‖ ≤
      C₀ * (eLpNorm φ p ((volume : Measure ℂ).restrict unitDisk)).toReal := fun w ↦ by
    have heLp : (eLpNorm hext p volume).toReal =
        (eLpNorm φ p ((volume : Measure ℂ).restrict unitDisk)).toReal := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet, unitDisk_def]
    rw [← heLp]
    exact hC₀ (memLp_indicator_ball hφ)
      (Set.support_indicator_subset.trans ball_subset_closedBall) w
  have hnn : 0 ≤ (eLpNorm φ p ((volume : Measure ℂ).restrict unitDisk)).toReal :=
    ENNReal.toReal_nonneg
  by_cases hz0 : z = 0
  · subst hz0; rw [diskGreenDerivOp_zero_eq_neg_cauchyTransform, norm_neg]
    exact (hT_le 0).trans (by nlinarith)
  · have hφ_ball : MemLp φ p ((volume : Measure ℂ).restrict (Metric.ball 0 1)) := by
      rwa [← unitDisk_def]
    rw [diskGreenDerivOp_eq_cauchyTransform_sub_of_memLp hp2 hφ_ball hz0 hz]
    calc ‖-TauCeti.cauchyTransform hext z + TauCeti.cauchyTransform hext (1 / starRingEnd ℂ z)‖
        ≤ ‖TauCeti.cauchyTransform hext z‖ +
            ‖TauCeti.cauchyTransform hext (1 / starRingEnd ℂ z)‖ := by
          simpa only [norm_neg] using norm_add_le (-TauCeti.cauchyTransform hext z) _
      _ ≤ 2 * (C₀ * (eLpNorm φ p ((volume : Measure ℂ).restrict unitDisk)).toReal) := by
          linarith [hT_le z, hT_le (1 / starRingEnd ℂ z)]
      _ ≤ (2 * C₀ + 1) * (eLpNorm φ p ((volume : Measure ℂ).restrict unitDisk)).toReal := by
          nlinarith

private def reflectedGreenHolomorphic (φ : ℂ → ℂ) (w : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, (w / (1 - ζ * w)) * φ ζ

private def reflectedGreen (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  reflectedGreenHolomorphic φ (starRingEnd ℂ z)

private lemma one_sub_mul_ne_zero_of_norm_le_one_of_norm_lt_one {ζ w : ℂ}
    (hζ : ‖ζ‖ ≤ 1) (hw : ‖w‖ < 1) : 1 - ζ * w ≠ 0 := fun h ↦ by
  have h1 : (1 : ℝ) = ‖ζ * w‖ := by rw [← norm_one (α := ℂ), sub_eq_zero.mp h]
  rw [norm_mul] at h1; nlinarith [norm_nonneg ζ, norm_nonneg w]

private lemma continuousOn_inv_conj_sub_ball (w₀ : ℂ) (hw₀ : ‖w₀‖ < 1) :
    ContinuousOn (fun ζ ↦ w₀ / (1 - ζ * w₀)) (Metric.closedBall (0 : ℂ) 1) :=
  ContinuousOn.div continuousOn_const (by fun_prop) fun ζ hζ ↦
    one_sub_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_closedBall_zero_iff.mp hζ) hw₀

private lemma integrable_mul_continuousOn_ball {φ : ℂ → ℂ}
    (hφ : IntegrableOn φ (Metric.ball (0 : ℂ) 1)) {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) 1)) :
    Integrable (fun ζ ↦ g ζ * φ ζ) ((volume : Measure ℂ).restrict (Metric.ball 0 1)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg
  refine (hφ.norm.const_mul M).mono'
    (((hg.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet).mul
      hφ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ζ hζ
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ζ (ball_subset_closedBall hζ)) (norm_nonneg _)

private lemma hasDerivAt_reflectedGreenHolomorphic {φ : ℂ → ℂ}
    (hφ : IntegrableOn φ (Metric.ball (0 : ℂ) 1)) {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (reflectedGreenHolomorphic φ) (diskBeurlingConjOp φ (starRingEnd ℂ w₀)) w₀ := by
  have hw₀1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
  let r₀ : ℝ := (1 - ‖w₀‖) / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  let R₁ : ℝ := (1 + ‖w₀‖) / 2
  have hR₁ : R₁ < 1 := by dsimp [R₁]; linarith
  let s : Set ℂ := Metric.ball w₀ r₀
  let F : ℂ → ℂ → ℂ := fun w ζ ↦ (w / (1 - ζ * w)) * φ ζ
  let F' : ℂ → ℂ → ℂ := fun w ζ ↦ (1 / (1 - ζ * w) ^ 2) * φ ζ
  have hden_ge : ∀ᵐ ζ ∂(volume : Measure ℂ).restrict (Metric.ball 0 1),
      ∀ w ∈ s, 1 - R₁ ≤ ‖1 - ζ * w‖ := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ζ hζ w hw
    have hw_lt : ‖w‖ < R₁ := by
      have h1 : ‖w - w₀‖ < r₀ := mem_ball_iff_norm.mp hw
      have h2 := norm_add_le (w - w₀) w₀
      simp only [sub_add_cancel] at h2; dsimp [r₀, R₁] at *; linarith
    have hmul_le : ‖ζ * w‖ ≤ R₁ := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hζ).le (norm_nonneg _)).trans
        (by linarith)
    linarith [norm_sub_norm_le (1 : ℂ) (ζ * w), norm_one (α := ℂ)]
  have hF_meas : ∀ᶠ w in 𝓝 w₀,
      AEStronglyMeasurable (F w) ((volume : Measure ℂ).restrict (Metric.ball 0 1)) := by
    filter_upwards [ball_mem_nhds w₀ hr₀] with w hw
    have hw1 : ‖w‖ < 1 := by
      have := mem_ball_iff_norm.mp hw
      have := norm_add_le (w - w₀) w₀
      simp only [sub_add_cancel] at this; dsimp [r₀] at *; linarith
    exact (((continuousOn_inv_conj_sub_ball w hw1).mono ball_subset_closedBall).aestronglyMeasurable
      isOpen_ball.measurableSet).mul hφ.aestronglyMeasurable
  have hF_int : Integrable (F w₀) ((volume : Measure ℂ).restrict (Metric.ball 0 1)) :=
    integrable_mul_continuousOn_ball hφ (continuousOn_inv_conj_sub_ball w₀ hw₀1)
  have hF'_meas :
      AEStronglyMeasurable (F' w₀) ((volume : Measure ℂ).restrict (Metric.ball 0 1)) := by
    have hker : ContinuousOn (fun ζ ↦ 1 / (1 - ζ * w₀) ^ 2) (Metric.ball 0 1) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun ζ hζ ↦ pow_ne_zero 2
        (one_sub_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.mp hζ).le hw₀1)
    exact (hker.aestronglyMeasurable isOpen_ball.measurableSet).mul hφ.aestronglyMeasurable
  have h_bound : ∀ᵐ ζ ∂(volume : Measure ℂ).restrict (Metric.ball 0 1),
      ∀ w ∈ s, ‖F' w ζ‖ ≤ (1 - R₁)⁻¹ ^ 2 * ‖φ ζ‖ := by
    filter_upwards [hden_ge] with ζ hζ w hw
    rw [show F' w ζ = (1 / (1 - ζ * w) ^ 2) * φ ζ from rfl, norm_mul, one_div, norm_inv,
      norm_pow, ← inv_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ (sub_pos.mpr hR₁) (hζ w hw)) 2) (norm_nonneg _)
  have h_diff : ∀ᵐ ζ ∂(volume : Measure ℂ).restrict (Metric.ball 0 1),
      ∀ w ∈ s, HasDerivAt (fun t ↦ F t ζ) (F' w ζ) w := by
    filter_upwards [hden_ge] with ζ hζ w hw
    have hne : 1 - ζ * w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr hR₁) (hζ w hw))
    have hden_der : HasDerivAt (fun t : ℂ ↦ 1 - ζ * t) (-ζ) w := by
      simpa using ((hasDerivAt_id w).const_mul ζ).const_sub (1 : ℂ)
    exact (((hasDerivAt_id w).div hden_der hne).congr_deriv
      (by simp only [id_eq]; field_simp [hne]; ring)).mul_const (φ ζ)
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hr₀)
    hF_meas hF_int hF'_meas h_bound (hφ.norm.const_mul _) h_diff).2
  have heq : diskBeurlingConjOp φ (starRingEnd ℂ w₀) =
      (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, F' w₀ ζ := by
    rw [diskBeurlingConjOp_def, starRingEnd_self_apply]
    exact congrArg _ (setIntegral_congr_fun isOpen_ball.measurableSet fun ζ _ ↦ by
      simp only [F']; ring)
  rw [heq]; exact hder.const_mul (Real.pi : ℂ)⁻¹

private lemma hasFDerivAt_reflectedGreen {φ : ℂ → ℂ}
    (hφ : IntegrableOn φ (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasFDerivAt (reflectedGreen φ) (Complex.mrWirtCLM 0 (diskBeurlingConjOp φ z)) z := by
  have hconj_mem : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, Complex.norm_conj] using mem_ball_zero_iff.mp hz
  have hder := (hasDerivAt_reflectedGreenHolomorphic hφ hconj_mem).hasFDerivAt.restrictScalars ℝ
  refine (hder.comp z (Complex.conjCLE.hasFDerivAt (x := z))).congr_fderiv (by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, ContinuousLinearMap.coe_restrictScalars', starRingEnd_self_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.mr_wirtCLM_apply, zero_mul,
      zero_add]
    ring)

private lemma contDiffOn_ball_reflectedGreen {φ : ℂ → ℂ}
    (hφ : IntegrableOn φ (Metric.ball (0 : ℂ) 1)) :
    ContDiffOn ℝ 1 (reflectedGreen φ) (Metric.ball 0 1) := by
  have hd : DifferentiableOn ℂ (reflectedGreenHolomorphic φ) (Metric.ball 0 1) := fun w hw ↦
    (hasDerivAt_reflectedGreenHolomorphic hφ hw).differentiableAt.differentiableWithinAt
  exact ((hd.contDiffOn isOpen_ball).restrict_scalars ℝ).comp
    Complex.conjCLE.contDiff.contDiffOn fun z hz ↦ by
      simpa [mem_ball_zero_iff, Complex.norm_conj] using mem_ball_zero_iff.mp hz

private lemma diskGreenDerivOp_eq_neg_cauchyTransform_add_reflected {p : ℝ≥0∞} (hp2 : 2 < p)
    {φ : ℂ → ℂ} (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskGreenDerivOp φ z =
      -TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator φ) z + reflectedGreen φ z := by
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp2.le
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  have hφ_int := integrableOn_ball_of_memLp_unitDisk hp1 hφ
  have hq2 : ENNReal.conjExponent p < 2 := by
    rw [ENNReal.conjExponent]
    by_cases htop : p = ⊤
    · subst htop; simp [show (1 : ℝ≥0∞) < 2 by norm_num]
    · have h1p : 1 < p - 1 := by
        have hp_real : 2 < p.toReal := by
          exact_mod_cast (ENNReal.toReal_lt_toReal (by simp) htop).2 hp2
        rw [← ENNReal.toReal_lt_toReal (by simp) (ENNReal.sub_ne_top htop),
          ENNReal.toReal_sub_of_le hp1 htop, ENNReal.toReal_one]
        linarith
      calc 1 + (p - 1)⁻¹ < 1 + 1 := ENNReal.add_lt_add_left (by simp) (ENNReal.inv_lt_one.2 h1p)
        _ = 2 := by norm_num
  have hint_sub : IntegrableOn (fun ζ ↦ (ζ - z)⁻¹ * φ ζ) (Metric.ball (0 : ℂ) 1) := by
    have hint := TauCeti.integrable_sub_inv_smul_of_memLp (c := (0 : ℂ)) (r := 1) hq2
      (memLp_indicator_ball hφ) (Set.support_indicator_subset.trans ball_subset_closedBall) z
    refine hint.integrableOn.neg.congr_fun (fun ζ hζ ↦ ?_) measurableSet_ball
    rw [Pi.neg_apply, Set.indicator_of_mem hζ, smul_eq_mul, ← neg_sub ζ z, inv_neg, neg_mul,
      neg_neg]
  have hint_ref : IntegrableOn (fun ζ ↦ (starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z)) * φ ζ)
      (Metric.ball (0 : ℂ) 1) := by
    have hcont : ContinuousOn (fun ζ ↦ starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z))
        (Metric.closedBall (0 : ℂ) 1) := by
      simpa only [mul_comm _ (starRingEnd ℂ z)] using
        continuousOn_inv_conj_sub_ball (starRingEnd ℂ z) (by simpa [Complex.norm_conj] using hz)
    exact integrable_mul_continuousOn_ball hφ_int hcont
  have hT1 : -TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator φ) z =
      (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, (ζ - z)⁻¹ * φ ζ := by
    rw [TauCeti.cauchyTransform_apply, smul_eq_mul, ← mul_neg]; congr 1
    rw [show (fun ζ : ℂ ↦ (z - ζ)⁻¹ • (Metric.ball (0 : ℂ) 1).indicator φ ζ) =
        (Metric.ball (0 : ℂ) 1).indicator (fun ζ ↦ -((ζ - z)⁻¹ * φ ζ)) by
      ext ζ; by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1
      · simp only [Set.indicator_of_mem hζ, smul_eq_mul]; rw [← neg_sub ζ z, inv_neg, neg_mul]
      · simp [Set.indicator_of_notMem hζ],
      integral_indicator measurableSet_ball, integral_neg, neg_neg]
  rw [diskGreenDerivOp_def, show (fun ζ ↦ diskCauchyKernel ζ z * φ ζ) =
      (fun ζ ↦ (ζ - z)⁻¹ * φ ζ + (starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z)) * φ ζ) by
    ext ζ; simp only [diskCauchyKernel_def, add_mul],
    integral_add hint_sub hint_ref, mul_add, hT1]
  rfl

private lemma castLp_extendByZeroLp_toLp_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    TauCeti.castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ
        (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
          unitDisk.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _) (hφ.toLp φ)) =
      (memLp_indicator_ball hφ).toLp ((Metric.ball (0 : ℂ) 1).indicator φ) := by
  apply Lp.ext
  have h1 : ((TauCeti.castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ
      (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
        unitDisk.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)
        (hφ.toLp φ)) : Lp ℂ p volume) : ℂ → ℂ) =ᵐ[volume]
      (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
        unitDisk.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)
        (hφ.toLp φ) : ℂ → ℂ) :=
    Eventually.of_forall fun z ↦ TauCeti.coeFn_castLpₗᵢ Measure.restrict_univ _ z
  have h2 : (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
      unitDisk.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)
      (hφ.toLp φ) : ℂ → ℂ) =ᵐ[volume]
      (unitDisk : Set ℂ).indicator (hφ.toLp φ : ℂ → ℂ) :=
    (ae_restrict_iff' MeasurableSet.univ).mp (TauCeti.coeFn_extendByZeroLpₗᵢ ℂ
      (μ := (volume : Measure ℂ)) unitDisk.isOpen.measurableSet.nullMeasurableSet
      (Set.subset_univ _) (hφ.toLp φ)) |>.mono fun z hz ↦ hz trivial
  have h3 : (unitDisk : Set ℂ).indicator (hφ.toLp φ : ℂ → ℂ) =ᵐ[volume]
      (Metric.ball (0 : ℂ) 1).indicator φ :=
    ((ae_eq_restrict_iff_indicator_ae_eq unitDisk.isOpen.measurableSet).mp hφ.coeFn_toLp).mono
      fun z hz ↦ by simpa only [unitDisk_def] using hz
  exact (h1.trans (h2.trans h3)).trans (memLp_indicator_ball hφ).coeFn_toLp.symm

private lemma coeFn_diskBeurlingZOp_neg_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hptop : p ≠ ⊤) {φ : ℂ → ℂ} (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    (diskBeurlingZOp p hp1 hptop (hφ.toLp φ) : ℂ → ℂ) =ᵐ[(volume : Measure ℂ).restrict unitDisk]
      fun z ↦ -(TauCeti.beurlingLp (F := ℂ) p hp1 hptop
        ((memLp_indicator_ball hφ).toLp ((Metric.ball (0 : ℂ) 1).indicator φ)) z) := by
  have hcoe := coeFn_diskBeurlingZOp p hp1 hptop (hφ.toLp φ)
  rw [castLp_extendByZeroLp_toLp_eq hφ, calderonZygmundBeurlingOp_def] at hcoe
  filter_upwards [hcoe, ae_restrict_of_ae (Lp.coeFn_neg (TauCeti.beurlingLp (F := ℂ) p hp1 hptop
    ((memLp_indicator_ball hφ).toLp ((Metric.ball (0 : ℂ) 1).indicator φ))))] with z hz1 hz2
  rw [hz1, neg_apply, hz2, Pi.neg_apply]

/-- Weak Fréchet derivative of `diskGreenDerivOp φ` on the unit disk for
$\varphi \in L^p(\mathbb{D})$, $2 < p < \infty$:
$\partial \mathcal{K}[\varphi] = \mathcal{K}_z[\varphi]$ and
$\overline{\partial}\mathcal{K}[\varphi] = -\varphi + \mathcal{K}_{\overline{z}}[\varphi]$. -/
theorem hasWeakFDerivOn_diskGreenDerivOp_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (diskGreenDerivOp φ)
      (fun z ↦ Complex.mrWirtCLM
        (diskBeurlingZOp p (lt_trans (by norm_num) hp2) hptop (hφ.toLp φ) z)
        (-φ z + diskBeurlingConjOp φ z)) := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp2
  have hφ_int := integrableOn_ball_of_memLp_unitDisk Fact.out hφ
  let hext : ℂ → ℂ := (Metric.ball (0 : ℂ) 1).indicator φ
  have hsupp : Function.support ((Metric.ball (0 : ℂ) 1).indicator φ) ⊆ Metric.closedBall 0 1 :=
    Set.support_indicator_subset.trans ball_subset_closedBall
  have hT_weak : TauCeti.HasWeakFDerivOn volume unitDisk (TauCeti.cauchyTransform hext) _ :=
    (Complex.cauchyTransform_hasWeakFDerivOn_and_continuous hp2 hptop
      (memLp_indicator_ball hφ) hsupp).2.mono le_top
  have hT_neg : TauCeti.HasWeakFDerivOn volume unitDisk
      (fun z ↦ -TauCeti.cauchyTransform hext z)
      (fun z ↦ Complex.mrWirtCLM (diskBeurlingZOp p hp1 hptop (hφ.toLp φ) z) (-φ z)) := by
    refine hT_weak.neg.congr_ae_deriv ?_
    filter_upwards [coeFn_diskBeurlingZOp_neg_ae hp1 hptop hφ,
      ae_restrict_mem isOpen_ball.measurableSet] with z hBz hz_ball
    have hz_b : z ∈ Metric.ball (0 : ℂ) 1 := hz_ball
    ext v; simp only [Pi.neg_apply, neg_apply, Complex.mr_wirtCLM_apply, hBz,
      Set.indicator_of_mem hz_b]; ring
  have hR_cd : ContDiffOn ℝ 1 (reflectedGreen φ) unitDisk := contDiffOn_ball_reflectedGreen hφ_int
  have hR_weak : TauCeti.HasWeakFDerivOn volume unitDisk (reflectedGreen φ)
      (fun z ↦ Complex.mrWirtCLM 0 (diskBeurlingConjOp φ z)) := by
    have h1 := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := (volume : Measure ℂ))
      ((hR_cd.continuousOn_fderiv_of_isOpen unitDisk.isOpen le_rfl).locallyIntegrableOn
        unitDisk.isOpen.measurableSet)
      fun z hz ↦ (hR_cd.differentiableOn one_ne_zero).differentiableAt (unitDisk.isOpen.mem_nhds hz)
    refine h1.congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    exact (hasFDerivAt_reflectedGreen hφ_int hz).fderiv
  refine ((hT_neg.add hR_weak).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    exact (diskGreenDerivOp_eq_neg_cauchyTransform_add_reflected hp2 hφ hz).symm
  · refine Eventually.of_forall fun z ↦ ?_
    ext v; simp only [Pi.add_apply, add_apply, Complex.mr_wirtCLM_apply]; ring

/-- Almost-everywhere classical Fréchet differentiability of `diskGreenDerivOp φ` on the unit disk
for $\varphi \in L^p(\mathbb{D})$, $2 < p < \infty$. -/
theorem ae_hasFDerivAt_diskGreenDerivOp_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    ∀ᵐ z ∂(volume : Measure ℂ).restrict unitDisk,
      HasFDerivAt (diskGreenDerivOp φ)
        (Complex.mrWirtCLM
          (diskBeurlingZOp p (lt_trans (by norm_num) hp2) hptop (hφ.toLp φ) z)
          (-φ z + diskBeurlingConjOp φ z)) z := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp2
  have hφ_int := integrableOn_ball_of_memLp_unitDisk Fact.out hφ
  let hext : ℂ → ℂ := (Metric.ball (0 : ℂ) 1).indicator φ
  have hsupp : Function.support hext ⊆ Metric.closedBall 0 1 :=
    Set.support_indicator_subset.trans ball_subset_closedBall
  have hae_T := ae_restrict_of_ae (s := (unitDisk : Set ℂ))
    (Complex.cauchyTransform_ae_hasFDerivAt hp2 hptop (memLp_indicator_ball hφ) hsupp)
  filter_upwards [hae_T, coeFn_diskBeurlingZOp_neg_ae hp1 hptop hφ,
    ae_restrict_mem isOpen_ball.measurableSet] with z hTz hBz hz_ball
  have hz_b : z ∈ Metric.ball (0 : ℂ) 1 := hz_ball
  have hev : (fun w ↦ -TauCeti.cauchyTransform hext w + reflectedGreen φ w) =ᶠ[𝓝 z]
      diskGreenDerivOp φ := by
    filter_upwards [isOpen_ball.mem_nhds hz_b] with w hw
    exact (diskGreenDerivOp_eq_neg_cauchyTransform_add_reflected hp2 hφ hw).symm
  refine ((hTz.neg.add (hasFDerivAt_reflectedGreen hφ_int hz_b)).congr_of_eventuallyEq
    hev.symm).congr_fderiv ?_
  ext v; simp only [add_apply, neg_apply, Complex.mr_wirtCLM_apply, hBz,
    Set.indicator_of_mem hz_b]; ring

/-- Almost-everywhere Wirtinger derivative $\partial\mathcal{K}[\varphi] = \mathcal{K}_z[\varphi]$
on the unit disk for $\varphi \in L^p(\mathbb{D})$, $2 < p < \infty$. -/
theorem ae_wirtingerDeriv_diskGreenDerivOp_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    (fun z ↦ TauCeti.wirtingerDeriv (diskGreenDerivOp φ) z 1) =ᵐ[(volume : Measure ℂ).restrict
        unitDisk]
      (diskBeurlingZOp p (lt_trans (by norm_num) hp2) hptop (hφ.toLp φ) : ℂ → ℂ) :=
  (ae_hasFDerivAt_diskGreenDerivOp_of_memLp hp2 hptop hφ).mono fun _ hz ↦
    (Complex.beurling_wirtingerDeriv_of_hasFDerivAt hz).1

/-- Almost-everywhere conjugate Wirtinger derivative
$\overline{\partial}\mathcal{K}[\varphi] = -\varphi + \mathcal{K}_{\overline{z}}[\varphi]$ on the
unit disk for $\varphi \in L^p(\mathbb{D})$, $2 < p < \infty$. -/
theorem ae_conjWirtingerDeriv_diskGreenDerivOp_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    (fun z ↦ TauCeti.conjWirtingerDeriv (diskGreenDerivOp φ) z 1) =ᵐ[(volume : Measure ℂ).restrict
        unitDisk]
      fun z ↦ -φ z + diskBeurlingConjOp φ z :=
  (ae_hasFDerivAt_diskGreenDerivOp_of_memLp hp2 hptop hφ).mono fun _ hz ↦
    (Complex.beurling_wirtingerDeriv_of_hasFDerivAt hz).2

/-- For $\varphi \in L^p(\mathbb{D})$ ($2 < p < \infty$), `diskGreenDerivOp φ` belongs to
$L^p(\mathbb{D})$. -/
theorem memLp_diskGreenDerivOp_of_memLp {p : ℝ≥0∞} (hp2 : 2 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    MemLp (diskGreenDerivOp φ) p ((volume : Measure ℂ).restrict unitDisk) :=
  memLp_of_continuousOn_closedBall
    (continuousOn_closedBall_diskGreenDerivOp_of_memLp hp2 hptop hφ) p

/-- When `diskBeurlingConjOp φ ∈ L^p(𝔻)` alongside `φ ∈ L^p(𝔻)` ($2 < p < \infty$), the real
Fréchet derivative `fderiv ℝ (diskGreenDerivOp φ)` belongs to $L^p(\mathbb{D})$. -/
theorem memLp_fderiv_diskGreenDerivOp_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk))
    (hconj : MemLp (diskBeurlingConjOp φ) p ((volume : Measure ℂ).restrict unitDisk)) :
    MemLp (fderiv ℝ (diskGreenDerivOp φ)) p ((volume : Measure ℂ).restrict unitDisk) := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp2
  let W : ℂ → ℂ →L[ℝ] ℂ := fun z ↦ Complex.mrWirtCLM
    (diskBeurlingZOp p hp1 hptop (hφ.toLp φ) z) (-φ z + diskBeurlingConjOp φ z)
  have hB_mem : MemLp (fun z ↦ (diskBeurlingZOp p hp1 hptop (hφ.toLp φ) z : ℂ)) p
      ((volume : Measure ℂ).restrict unitDisk) := Lp.memLp _
  have hbar_mem := hφ.neg.add hconj
  have hW_mem : MemLp W p ((volume : Measure ℂ).restrict unitDisk) :=
    (hB_mem.norm.add hbar_mem.norm).mono
      ((hB_mem.aestronglyMeasurable.smul_const _).add (hbar_mem.aestronglyMeasurable.smul_const _))
      (Eventually.of_forall fun z ↦ by
        rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact Complex.mr_norm_wirtCLM_le _ _)
  exact hW_mem.ae_eq (by
    filter_upwards [ae_hasFDerivAt_diskGreenDerivOp_of_memLp hp2 hptop hφ] with z hz
    exact hz.fderiv.symm)

private lemma exists_w1p_clm_comp_diskGreenDerivOp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk))
    (hconj : MemLp (diskBeurlingConjOp φ) p ((volume : Measure ℂ).restrict unitDisk))
    (L : ℂ →L[ℝ] ℝ) :
    ∃ u : TauCeti.W1p (volume : Measure ℂ) unitDisk p,
      TauCeti.W1p.value u =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        (fun z ↦ L (diskGreenDerivOp φ z)) ∧
      TauCeti.W1p.gradient u =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        ∇ (fun z ↦ L (diskGreenDerivOp φ z)) := by
  let W : ℂ → ℂ →L[ℝ] ℂ := fun z ↦ Complex.mrWirtCLM
    (diskBeurlingZOp p (lt_trans (by norm_num) hp2) hptop (hφ.toLp φ) z)
    (-φ z + diskBeurlingConjOp φ z)
  have hW_ae : W =ᵐ[(volume : Measure ℂ).restrict unitDisk] fderiv ℝ (diskGreenDerivOp φ) := by
    filter_upwards [ae_hasFDerivAt_diskGreenDerivOp_of_memLp hp2 hptop hφ] with z hz
    exact hz.fderiv.symm
  have hW_mem := (memLp_fderiv_diskGreenDerivOp_of_memLp hp2 hptop hφ hconj).ae_eq hW_ae.symm
  obtain ⟨u, hu_val, hu_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (L.comp_memLp' (memLp_diskGreenDerivOp_of_memLp hp2 hptop hφ))
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L).comp_memLp' hW_mem)
    ((hasWeakFDerivOn_diskGreenDerivOp_of_memLp hp2 hptop hφ).clm_comp L)
  have hgrad_ae : (fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (L.comp (W z))) =ᵐ[
      (volume : Measure ℂ).restrict unitDisk] ∇ (fun z ↦ L (diskGreenDerivOp φ z)) := by
    filter_upwards [ae_hasFDerivAt_diskGreenDerivOp_of_memLp hp2 hptop hφ] with z hz
    have hfd : fderiv ℝ (fun x ↦ L (diskGreenDerivOp φ x)) z = L.comp (W z) :=
      (L.hasFDerivAt.comp z hz).fderiv
    change (InnerProductSpace.toDual ℝ ℂ).symm (L.comp (W z)) =
      (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (fun x ↦ L (diskGreenDerivOp φ x)) z)
    rw [hfd]
  exact ⟨u, hu_val, hu_grad.trans hgrad_ae⟩

/-- When `diskBeurlingConjOp φ ∈ L^p(𝔻)` alongside `φ ∈ L^p(𝔻)` ($2 < p < \infty$), both the
real and imaginary parts of `diskGreenDerivOp φ` belong to the Sobolev space $W^{1,p}(\mathbb{D})$.
-/
theorem exists_w1p_re_im_diskGreenDerivOp_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk))
    (hconj : MemLp (diskBeurlingConjOp φ) p ((volume : Measure ℂ).restrict unitDisk)) :
    (∃ u : TauCeti.W1p (volume : Measure ℂ) unitDisk p,
      TauCeti.W1p.value u =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        (fun z ↦ (diskGreenDerivOp φ z).re) ∧
      TauCeti.W1p.gradient u =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        ∇ (fun z ↦ (diskGreenDerivOp φ z).re)) ∧
    (∃ v : TauCeti.W1p (volume : Measure ℂ) unitDisk p,
      TauCeti.W1p.value v =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        (fun z ↦ (diskGreenDerivOp φ z).im) ∧
      TauCeti.W1p.gradient v =ᵐ[(volume : Measure ℂ).restrict unitDisk]
        ∇ (fun z ↦ (diskGreenDerivOp φ z).im)) :=
  ⟨exists_w1p_clm_comp_diskGreenDerivOp hp2 hptop hφ hconj Complex.reCLM,
    exists_w1p_clm_comp_diskGreenDerivOp hp2 hptop hφ hconj Complex.imCLM⟩

/-- Sign discrepancy witness for `main.tex` line 350 (`arXiv:2105.13063v1`): on constant input
`φ = 1`, `diskGreenDerivOp 1 = 0` on `closedBall 0 1` so `conjWirtingerDeriv (diskGreenDerivOp 1)
0 1 = 0`, whereas `(1 : ℂ) + diskBeurlingConjOp (fun _ ↦ 1) 0 = 2 ≠ 0` and
`-(1 : ℂ) + diskBeurlingConjOp (fun _ ↦ 1) 0 = 0`. -/
theorem conjWirtingerDeriv_diskGreenDerivOp_erratum_one :
    TauCeti.conjWirtingerDeriv (diskGreenDerivOp (fun _ ↦ 1)) 0 1 = 0 ∧
      (1 : ℂ) + diskBeurlingConjOp (fun _ ↦ 1) 0 = 2 ∧
      (1 : ℂ) + diskBeurlingConjOp (fun _ ↦ 1) 0 ≠ 0 ∧
      -(1 : ℂ) + diskBeurlingConjOp (fun _ ↦ 1) 0 = 0 := by
  have hev : diskGreenDerivOp (fun _ ↦ 1) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun z hz ↦
      diskGreenDerivOp_one (Metric.ball_subset_closedBall hz)
  have hd : TauCeti.conjWirtingerDeriv (diskGreenDerivOp (fun _ ↦ 1)) 0 1 = 0 := by
    rw [TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq]; simp
  have hb : diskBeurlingConjOp (fun _ ↦ 1) 0 = 1 := diskBeurlingConjOp_one (by simp)
  exact ⟨hd, by rw [hb]; norm_num, by rw [hb]; norm_num, by rw [hb]; ring⟩

end Papers.arxiv_2105_13063
end
