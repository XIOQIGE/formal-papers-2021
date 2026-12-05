module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "3D Orientation Estimation with Multiple 5G mmWave Base
   Stations", arXiv:2101.01639 (v1), https://arxiv.org/abs/2101.01639. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.VonMises.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Von Mises Measurement Model and Fisher Information Matrix

Formalization of Section II-C (`\label{eq:likelihooda}`, `\label{eq:likelihoodb}`,
`\label{eq:likelihood}`), Section III-B (`\label{eq:FIMMeasurement}`), and Appendix A
(`\label{app:FIMVonMises}`, `\label{fimntegral}`, `\label{fim_von_mises}`) from
`arXiv:2101.01639v1`.

## Main declarations

* `vonMisesDensity`: circular von Mises probability density
  $p(\hat{\theta} \mid \theta) = \frac{1}{2\pi I_0(\kappa)}\exp(\kappa\cos(\hat{\theta}-\theta))$
  defined via `TauCeti.Probability.vonMisesPDFReal` and `Real.besselI`.
* `vonMisesLogLik`, `hasDerivAt_vonMisesLogLik`, `hasDerivAt_neg_deriv_vonMisesLogLik`: scalar
  von Mises log-likelihood and its first and second derivatives with respect to $\theta$.
* `vonMisesFisherInfo`: closed-form Fisher information $\mathcal{I}(\theta) = \kappa
  I_1(\kappa)/I_0(\kappa)$, together with the step-by-step integral proof
  `integral_vonMisesFisherInfo_eq` over $[\theta - \pi, \theta + \pi]$ via symmetry and
  `Real.integral_exp_mul_cos_mul_cos`.
* `jointVonMisesLogLik`, `measurementFIM`: joint log-likelihood for $2M$ independent von Mises
  AoA measurements and the diagonal measurement Fisher information matrix
  $\mathcal{I}(\bm{\theta}) = \mathrm{diag}(\bm{\kappa} \odot I_1(\bm{\kappa}) \oslash
  I_0(\bm{\kappa}))$, along with positive semidefiniteness (`posSemidef_measurementFIM`) and
  positive definiteness (`posDef_measurementFIM`).

## Source correspondence

* Section II-C (eqs. (8)–(10)): `vonMisesDensity`, `jointVonMisesLogLik`.
* Section III-B (`eq:FIMMeasurement`, eq. (15)): `measurementFIM`, `posSemidef_measurementFIM`,
  `posDef_measurementFIM`.
* Appendix A (`app:FIMVonMises`, eqs. (35)–(43)): `vonMisesLogLik`,
  `hasDerivAt_neg_deriv_vonMisesLogLik`, `integral_vonMisesFisherInfo_eq`,
  `vonMisesFisherInfo_nonneg`, `vonMisesFisherInfo_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01639

open MeasureTheory intervalIntegral
open scoped Real

/-! ### 1. Scalar Von Mises Density, Log-Likelihood, and Appendix A Integral Derivation -/

/-- Lebesgue-measure probability density of the von Mises distribution on $[\theta - \pi,
\theta + \pi]$ with mean direction $\theta$ and concentration $\kappa$:
$p(\hat{\theta} \mid \theta) = \frac{1}{2\pi I_0(\kappa)} \exp(\kappa \cos(\hat{\theta} -
\theta))$. -/
noncomputable def vonMisesDensity (θ κ x : ℝ) : ℝ :=
  TauCeti.Probability.vonMisesPDFReal θ κ x / (2 * Real.pi)

/-- Explicit formula for `vonMisesDensity`. -/
theorem vonMisesDensity_eq (θ κ x : ℝ) :
    vonMisesDensity θ κ x =
      Real.exp (κ * Real.cos (x - θ)) / (2 * Real.pi * Real.besselI 0 κ) := by
  rw [vonMisesDensity, TauCeti.Probability.vonMisesPDFReal_coe_coe, div_div]
  ring

/-- The von Mises density is strictly positive everywhere. -/
theorem vonMisesDensity_pos (θ κ x : ℝ) : 0 < vonMisesDensity θ κ x := by
  rw [vonMisesDensity_eq]
  exact div_pos (Real.exp_pos _)
    (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos κ))

/-- Log-likelihood $\log p(\hat{\theta} \mid \theta) = \kappa \cos(\hat{\theta} - \theta) -
\log(2\pi I_0(\kappa))$. -/
noncomputable def vonMisesLogLik (θ κ x : ℝ) : ℝ :=
  κ * Real.cos (x - θ) - Real.log (2 * Real.pi * Real.besselI 0 κ)

/-- Definitional expansion of `vonMisesLogLik`. -/
theorem vonMisesLogLik_def (θ κ x : ℝ) :
    vonMisesLogLik θ κ x = κ * Real.cos (x - θ) - Real.log (2 * Real.pi * Real.besselI 0 κ) := rfl

/-- Exponential of the log-likelihood recovers `vonMisesDensity`. -/
theorem exp_vonMisesLogLik (θ κ x : ℝ) :
    Real.exp (vonMisesLogLik θ κ x) = vonMisesDensity θ κ x := by
  have hpos : 0 < 2 * Real.pi * Real.besselI 0 κ :=
    mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos κ)
  rw [vonMisesLogLik_def, Real.exp_sub, Real.exp_log hpos, vonMisesDensity_eq]

/-- First derivative of the von Mises log-likelihood with respect to $\theta$:
$\frac{\partial}{\partial \theta} \log p(\hat{\theta} \mid \theta) = \kappa \sin(\hat{\theta} -
\theta)$. -/
theorem hasDerivAt_vonMisesLogLik (θ κ x : ℝ) :
    HasDerivAt (fun t ↦ vonMisesLogLik t κ x) (κ * Real.sin (x - θ)) θ := by
  have hsub : HasDerivAt (fun t ↦ x - t) (-1) θ := (hasDerivAt_id θ).const_sub x
  have hcos : HasDerivAt (fun t ↦ Real.cos (x - t)) (-Real.sin (x - θ) * (-1)) θ :=
    (Real.hasDerivAt_cos (x - θ)).comp θ hsub
  have hmul : HasDerivAt (fun t ↦ κ * Real.cos (x - t))
      (κ * (-Real.sin (x - θ) * (-1))) θ := hcos.const_mul κ
  simpa [vonMisesLogLik_def, mul_comm, mul_left_comm] using
    hmul.sub_const (Real.log (2 * Real.pi * Real.besselI 0 κ))

/-- Negative second derivative of the von Mises log-likelihood with respect to $\theta$:
$-\frac{\partial^2}{\partial \theta^2} \log p(\hat{\theta} \mid \theta) = \kappa \cos(\hat{\theta}
- \theta)$. -/
theorem hasDerivAt_neg_deriv_vonMisesLogLik (θ κ x : ℝ) :
    HasDerivAt (fun t ↦ -deriv (fun s ↦ vonMisesLogLik s κ x) t) (κ * Real.cos (x - θ)) θ := by
  have heq : (fun t ↦ -deriv (fun s ↦ vonMisesLogLik s κ x) t) =
      fun t ↦ -(κ * Real.sin (x - t)) := by
    ext t
    rw [(hasDerivAt_vonMisesLogLik t κ x).deriv]
  rw [heq]
  have hsub : HasDerivAt (fun t ↦ x - t) (-1) θ := (hasDerivAt_id θ).const_sub x
  have hsin : HasDerivAt (fun t ↦ Real.sin (x - t)) (Real.cos (x - θ) * (-1)) θ :=
    (Real.hasDerivAt_sin (x - θ)).comp θ hsub
  have hmul : HasDerivAt (fun t ↦ -(κ * Real.sin (x - t)))
      (-(κ * (Real.cos (x - θ) * (-1)))) θ := (hsin.const_mul κ).neg
  simpa using hmul

/-- Closed-form Fisher information of a scalar von Mises parameter with concentration $\kappa$:
$\mathcal{I}(\theta) = \kappa \frac{I_1(\kappa)}{I_0(\kappa)}$. -/
noncomputable def vonMisesFisherInfo (κ : ℝ) : ℝ :=
  κ * (Real.besselI 1 κ / Real.besselI 0 κ)

/-- Definitional expansion of `vonMisesFisherInfo`. -/
theorem vonMisesFisherInfo_def (κ : ℝ) :
    vonMisesFisherInfo κ = κ * (Real.besselI 1 κ / Real.besselI 0 κ) := rfl

/-- At zero concentration ($\kappa = 0$, uniform distribution on the circle), the Fisher
information vanishes. -/
@[simp]
theorem vonMisesFisherInfo_zero : vonMisesFisherInfo 0 = 0 := by
  simp [vonMisesFisherInfo_def]

/-- For $\kappa \ge 0$, the scalar von Mises Fisher information is nonnegative. -/
theorem vonMisesFisherInfo_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ vonMisesFisherInfo κ := by
  rcases eq_or_lt_of_le hκ with rfl | hpos
  · simp
  · rw [vonMisesFisherInfo_def]
    have hi1 : 0 < Real.besselI 1 κ := Real.besselI_pos (by norm_num) hpos
    have hi0 : 0 < Real.besselI 0 κ := Real.besselI_zero_left_pos κ
    exact mul_nonneg hκ (div_nonneg hi1.le hi0.le)

/-- For $\kappa > 0$, the scalar von Mises Fisher information is strictly positive. -/
theorem vonMisesFisherInfo_pos {κ : ℝ} (hκ : 0 < κ) : 0 < vonMisesFisherInfo κ := by
  rw [vonMisesFisherInfo_def]
  have hi1 : 0 < Real.besselI 1 κ := Real.besselI_pos (by norm_num) hκ
  have hi0 : 0 < Real.besselI 0 κ := Real.besselI_zero_left_pos κ
  exact mul_pos hκ (div_pos hi1 hi0)

/-- Bessel $I_1(\kappa)$ half-period cosine integral identity:
$\frac{1}{\pi} \int_0^\pi \cos(\phi) \exp(\kappa \cos \phi) \, d\phi = I_1(\kappa)$. -/
theorem inv_pi_mul_integral_cos_exp_eq_besselI_one (κ : ℝ) :
    (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.exp (κ * Real.cos φ) =
      Real.besselI 1 κ := by
  have hfull := Real.integral_exp_mul_cos_mul_cos κ 1
  simp only [Nat.cast_one, one_mul] at hfull
  have heven : ∫ φ in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos φ) * Real.cos φ =
      2 * ∫ φ in (0 : ℝ)..Real.pi, Real.exp (κ * Real.cos φ) * Real.cos φ := by
    have hcont : Continuous (fun φ ↦ Real.exp (κ * Real.cos φ) * Real.cos φ) := by fun_prop
    have hint1 : IntervalIntegrable (fun φ ↦ Real.exp (κ * Real.cos φ) * Real.cos φ)
        volume (-Real.pi) 0 := hcont.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun φ ↦ Real.exp (κ * Real.cos φ) * Real.cos φ)
        volume 0 Real.pi := hcont.intervalIntegrable _ _
    rw [← integral_add_adjacent_intervals hint1 hint2]
    have hcomp : ∫ φ in (-Real.pi)..0, Real.exp (κ * Real.cos φ) * Real.cos φ =
        ∫ φ in (0 : ℝ)..Real.pi, Real.exp (κ * Real.cos φ) * Real.cos φ := by
      have h := integral_comp_neg (fun φ ↦ Real.exp (κ * Real.cos φ) * Real.cos φ)
        (a := -Real.pi) (b := 0)
      simpa [Real.cos_neg] using h
    linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hhalf : ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.exp (κ * Real.cos φ) =
      Real.pi * Real.besselI 1 κ := by
    have hcomm : (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.exp (κ * Real.cos φ)) =
        ∫ φ in (0 : ℝ)..Real.pi, Real.exp (κ * Real.cos φ) * Real.cos φ := by
      refine integral_congr fun φ _ ↦ mul_comm _ _
    rw [hcomm]
    linarith
  rw [hhalf]
  field_simp [hpi]

/-- Appendix A (`app:FIMVonMises`, eqs. (36)–(43)): the Fisher information integral
$\int_{\theta - \pi}^{\theta + \pi} \kappa \cos(\hat{\theta} - \theta) p(\hat{\theta} \mid
\theta) \, d\hat{\theta}$ equals $\kappa I_1(\kappa) / I_0(\kappa)$. -/
theorem integral_vonMisesFisherInfo_eq (θ κ : ℝ) :
    ∫ x in (θ - Real.pi)..(θ + Real.pi),
      (κ * Real.cos (x - θ)) * vonMisesDensity θ κ x = vonMisesFisherInfo κ := by
  have hshift : ∫ x in (θ - Real.pi)..(θ + Real.pi),
      (κ * Real.cos (x - θ)) * vonMisesDensity θ κ x =
      ∫ φ in (-Real.pi)..Real.pi,
        (κ * Real.cos φ) * (Real.exp (κ * Real.cos φ) / (2 * Real.pi * Real.besselI 0 κ)) := by
    have h := integral_comp_sub_right
      (fun φ ↦ (κ * Real.cos φ) *
        (Real.exp (κ * Real.cos φ) / (2 * Real.pi * Real.besselI 0 κ)))
      θ (a := θ - Real.pi) (b := θ + Real.pi)
    simpa [vonMisesDensity_eq, sub_sub_cancel_left] using h
  rw [hshift]
  have heven : ∫ φ in (-Real.pi)..Real.pi,
      (κ * Real.cos φ) * (Real.exp (κ * Real.cos φ) / (2 * Real.pi * Real.besselI 0 κ)) =
      2 * ∫ φ in (0 : ℝ)..Real.pi,
        (κ * Real.cos φ) * (Real.exp (κ * Real.cos φ) / (2 * Real.pi * Real.besselI 0 κ)) := by
    have hcont : Continuous (fun φ ↦ (κ * Real.cos φ) *
        (Real.exp (κ * Real.cos φ) / (2 * Real.pi * Real.besselI 0 κ))) := by fun_prop
    rw [← integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)]
    have hcomp := integral_comp_neg
      (fun φ ↦ (κ * Real.cos φ) *
        (Real.exp (κ * Real.cos φ) / (2 * Real.pi * Real.besselI 0 κ)))
      (a := -Real.pi) (b := 0)
    simp only [Real.cos_neg, neg_zero, neg_neg] at hcomp
    linarith
  rw [heven]
  have hfactor : (∫ φ in (0 : ℝ)..Real.pi,
      (κ * Real.cos φ) * (Real.exp (κ * Real.cos φ) / (2 * Real.pi * Real.besselI 0 κ))) =
      (κ / (2 * Real.pi * Real.besselI 0 κ)) *
        ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.exp (κ * Real.cos φ) := by
    have hrew : (fun φ ↦ (κ * Real.cos φ) *
        (Real.exp (κ * Real.cos φ) / (2 * Real.pi * Real.besselI 0 κ))) =
        fun φ ↦ (κ / (2 * Real.pi * Real.besselI 0 κ)) *
          (Real.cos φ * Real.exp (κ * Real.cos φ)) := by
      ext φ; ring
    rw [hrew, intervalIntegral.integral_const_mul]
  rw [hfactor]
  have hint := inv_pi_mul_integral_cos_exp_eq_besselI_one κ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hb0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
  rw [vonMisesFisherInfo_def, ← hint]
  field_simp [hpi, hb0]

/-! ### 2. Multivariate Measurement Log-Likelihood and Diagonal FIM -/

/-- Joint log-likelihood $\log p(\hat{\bm{\theta}} \mid \bm{\theta}) = \sum_{i} \big(
\kappa_i \cos(\hat{\theta}_i - \theta_i) - \log(2\pi I_0(\kappa_i))\big)$ for independent
von Mises measurements indexed by `ι`. -/
noncomputable def jointVonMisesLogLik {ι : Type*} [Fintype ι]
    (θ κ θHat : ι → ℝ) : ℝ :=
  ∑ i : ι, vonMisesLogLik (θ i) (κ i) (θHat i)

/-- Partial derivative of `jointVonMisesLogLik` with respect to coordinate $\theta_i$:
$\frac{\partial}{\partial \theta_i} \log p(\hat{\bm{\theta}} \mid \bm{\theta}) =
\kappa_i \sin(\hat{\theta}_i - \theta_i)$. -/
theorem hasDerivAt_jointVonMisesLogLik_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ κ θHat : ι → ℝ) (i : ι) :
    HasDerivAt (fun t ↦ jointVonMisesLogLik (Function.update θ i t) κ θHat)
      (κ i * Real.sin (θHat i - θ i)) (θ i) := by
  have heq : (fun t ↦ jointVonMisesLogLik (Function.update θ i t) κ θHat) =
      fun t ↦ vonMisesLogLik t (κ i) (θHat i) +
        ∑ j ∈ Finset.univ.erase i, vonMisesLogLik (θ j) (κ j) (θHat j) := by
    ext t
    rw [jointVonMisesLogLik, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  exact (hasDerivAt_vonMisesLogLik (θ i) (κ i) (θHat i)).add_const _

/-- For distinct coordinates $i \neq j$, the mixed second partial derivative
$\frac{\partial^2}{\partial \theta_j \partial \theta_i} \log p(\hat{\bm{\theta}} \mid
\bm{\theta})$ is identically zero. -/
theorem hasDerivAt_mixed_deriv_jointVonMisesLogLik {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ κ θHat : ι → ℝ) {i j : ι} (hij : j ≠ i) :
    HasDerivAt
      (fun t ↦ deriv (fun s ↦ jointVonMisesLogLik
        (Function.update (Function.update θ j t) i s) κ θHat) (θ i))
      0 (θ j) := by
  have heq : (fun t ↦ deriv (fun s ↦ jointVonMisesLogLik
      (Function.update (Function.update θ j t) i s) κ θHat) (θ i)) =
      fun _ ↦ κ i * Real.sin (θHat i - θ i) := by
    ext t
    have h1 : Function.update θ j t i = θ i := Function.update_of_ne hij.symm t θ
    rw [← h1, (hasDerivAt_jointVonMisesLogLik_coord (Function.update θ j t) κ θHat i).deriv, h1]
  rw [heq]
  exact hasDerivAt_const (θ j) _

/-- Diagonal measurement Fisher information matrix
$\mathcal{I}(\bm{\theta}) = \mathrm{diag}(\bm{\kappa} \odot I_1(\bm{\kappa}) \oslash
I_0(\bm{\kappa}))$. -/
noncomputable def measurementFIM {ι : Type*} [DecidableEq ι]
    (κ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ vonMisesFisherInfo (κ i)

/-- Definitional expansion of `measurementFIM`. -/
theorem measurementFIM_def {ι : Type*} [DecidableEq ι] (κ : ι → ℝ) :
    measurementFIM κ = Matrix.diagonal fun i ↦ vonMisesFisherInfo (κ i) := rfl

/-- Entry `(i, j)` of `measurementFIM κ`. -/
@[simp, grind =]
theorem measurementFIM_apply {ι : Type*} [DecidableEq ι]
    (κ : ι → ℝ) (i j : ι) :
    measurementFIM κ i j = if i = j then vonMisesFisherInfo (κ i) else 0 := by
  simp [measurementFIM_def, Matrix.diagonal_apply]

/-- For nonnegative concentrations $\kappa_i \ge 0$, `measurementFIM κ` is symmetric positive
semidefinite. -/
theorem posSemidef_measurementFIM {ι : Type*} [Finite ι] [DecidableEq ι]
    {κ : ι → ℝ} (hκ : ∀ i, 0 ≤ κ i) :
    (measurementFIM κ).PosSemidef := by
  let _ := Fintype.ofFinite ι
  exact Matrix.PosSemidef.diagonal fun i ↦ vonMisesFisherInfo_nonneg (hκ i)

/-- For strictly positive concentrations $\kappa_i > 0$, `measurementFIM κ` is symmetric positive
definite. -/
theorem posDef_measurementFIM {ι : Type*} [Finite ι] [DecidableEq ι]
    {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) :
    (measurementFIM κ).PosDef := by
  let _ := Fintype.ofFinite ι
  exact Matrix.PosDef.diagonal fun i ↦ vonMisesFisherInfo_pos (hκ i)

end Papers.arxiv_2101_01639
