module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janel Chua, Vaibhav Agrawal, Timothy
   Breitzman, George Gazonas, Kaushik Dayal, "Phase-Field Modeling and Peridynamics for Defect
   Dynamics, and an Augmented Phase-Field Model with Viscous Stresses", arXiv:2111.11648,
   https://arxiv.org/abs/2111.11648, DOI: https://doi.org/10.1016/j.jmps.2021.104716. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11648.ConstitutiveResponse

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Interface Motion in Peridynamics

Formalization of the one-dimensional nonlocal peridynamic model for dynamic phase-boundary motion
and its traveling-wave least-squares discretization (`arXiv:2111.11648`, Section 3 of
`manuscript.tex`), covering:

1. **Peridynamic bond force and equation of motion**: the Gaussian-weighted nonlocal bond force
   `peridynamicBondForce` combining the trilinear elastic response `stressResponse` evaluated at
   bond strain `δu / δx` with bond-level viscous damping `(ν_b * l₀ / (c₂ * δx)) * ∂_t δu`, its
   vanishing at zero separation, affine-strain reduction, odd symmetry under bond reversal, the
   integral force density `peridynamicForceDensity`, and the pointwise equation of motion
   `IsPeridynamicSolution`.
2. **Gaussian second-moment normalization**: integrability `integrableOn_peridynamicKernel` and
   exact second-moment normalization `peridynamic_kernel_moment_eq_one` on `(0, ∞)`.
3. **Homogeneous affine deformations and invariant stress response**: global integrability
   `integrable_peridynamicBondForce_homogeneous`, vanishing net force density
   `peridynamicForceDensity_homogeneous`, cross-sectional stress `peridynamicCrossSectionStress`
   evaluating to `σ̂(ε) + (ν_b * l₀ / c₂) * εDot`, parameter invariance of the static stress
   response across `(l₀, ν_b, c₂)`, Fubini cut-integral identities
   `peridynamicCutStress_eq_crossSectionStress` and
   `peridynamicCutDoubleIntegral_eq_stressResponse`, and a benchmark homogeneous
   equilibrium witness.
4. **Traveling-wave reduction and least-squares residuals**: full-line traveling-wave equation
   `IsPeridynamicFullLineTW`, PDE-to-traveling-wave equivalence `peridynamic_tw_iff` for `C^2`
   profiles `u(x, t) = U(x - sdot * t)`, finite-domain `[0, L]` force `peridynamicTWForce`,
   pointwise residual `peridynamicResidual`, continuous interior $L^2$ residual
   `peridynamicTotalResidual` on `[a, b]`, centered finite-difference quadrature
   `peridynamicDiscreteResidual`, continuity of the traveling-wave residual for `C^2` profiles,
   and nonnegativity and zero-residual characterizations.

## Main declarations

* `Papers.arxiv_2111_11648.peridynamicBondForce`,
  `Papers.arxiv_2111_11648.peridynamicBondForce_def`,
  `Papers.arxiv_2111_11648.peridynamicBondForce_zero`,
  `Papers.arxiv_2111_11648.peridynamicBondForce_linear`,
  `Papers.arxiv_2111_11648.peridynamicBondForce_neg`,
  `Papers.arxiv_2111_11648.peridynamicBondForce_neg_pair`.
* `Papers.arxiv_2111_11648.peridynamicForceDensity`,
  `Papers.arxiv_2111_11648.peridynamicForceDensity_def`,
  `Papers.arxiv_2111_11648.IsPeridynamicSolution`,
  `Papers.arxiv_2111_11648.isPeridynamicSolution_def`.
* `Papers.arxiv_2111_11648.integrableOn_peridynamicKernel`,
  `Papers.arxiv_2111_11648.peridynamic_kernel_moment_eq_one`.
* `Papers.arxiv_2111_11648.integrable_peridynamicBondForce_homogeneous`,
  `Papers.arxiv_2111_11648.peridynamicForceDensity_homogeneous`,
  `Papers.arxiv_2111_11648.peridynamicCrossSectionStress`,
  `Papers.arxiv_2111_11648.peridynamicCrossSectionStress_def`,
  `Papers.arxiv_2111_11648.peridynamicCrossSectionStress_eq`,
  `Papers.arxiv_2111_11648.peridynamicCrossSectionStress_static_eq_stressResponse`,
  `Papers.arxiv_2111_11648.peridynamicCrossSectionStress_static_invariant`,
  `Papers.arxiv_2111_11648.peridynamicCutStress_eq_crossSectionStress`,
  `Papers.arxiv_2111_11648.peridynamicCutDoubleIntegral_eq_stressResponse`,
  `Papers.arxiv_2111_11648.isPeridynamicSolution_homogeneous_benchmark`.
* `Papers.arxiv_2111_11648.IsPeridynamicFullLineTW`,
  `Papers.arxiv_2111_11648.isPeridynamicFullLineTW_def`,
  `Papers.arxiv_2111_11648.peridynamic_tw_iff`, `Papers.arxiv_2111_11648.peridynamicTWForce`,
  `Papers.arxiv_2111_11648.peridynamicTWForce_def`,
  `Papers.arxiv_2111_11648.peridynamicResidual`,
  `Papers.arxiv_2111_11648.peridynamicResidual_def`,
  `Papers.arxiv_2111_11648.peridynamicTotalResidual`,
  `Papers.arxiv_2111_11648.peridynamicTotalResidual_def`,
  `Papers.arxiv_2111_11648.peridynamicDiscreteResidual`,
  `Papers.arxiv_2111_11648.peridynamicDiscreteResidual_def`,
  `Papers.arxiv_2111_11648.continuous_peridynamicTWForce`,
  `Papers.arxiv_2111_11648.continuous_peridynamicResidual`,
  `Papers.arxiv_2111_11648.peridynamicTotalResidual_nonneg`,
  `Papers.arxiv_2111_11648.peridynamicTotalResidual_eq_zero_iff`,
  `Papers.arxiv_2111_11648.peridynamicTotalResidual_eq_zero_iff_Icc`,
  `Papers.arxiv_2111_11648.peridynamicTotalResidual_eq_zero_iff_of_contDiff`,
  `Papers.arxiv_2111_11648.peridynamicDiscreteResidual_nonneg`,
  `Papers.arxiv_2111_11648.peridynamicDiscreteResidual_eq_zero_iff`.

## Source correspondence

In `manuscript.tex`:
- Section ``:
  - ``: `peridynamicForceDensity`, `IsPeridynamicSolution`.
  - ``: `peridynamicBondForce`,
    `peridynamic_kernel_moment_eq_one`, `peridynamicForceDensity_homogeneous`,
    `peridynamicCrossSectionStress_static_eq_stressResponse`,
    `peridynamicCrossSectionStress_static_invariant`,
    `peridynamicCutStress_eq_crossSectionStress`.
- Subsection `Numerical Computation of Kinetics Using Traveling Waves`:
  - ``, ``:
    `IsPeridynamicFullLineTW`, `peridynamic_tw_iff`, `peridynamicTWForce`,
    `peridynamicResidual`, `peridynamicTotalResidual`, `peridynamicDiscreteResidual`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_11648

/-! ### Peridynamic bond force and equation of motion -/

/-- Nonlocal bond force `f(δu, ∂_t δu, δx)` in the 1D dissipative peridynamic model with
Gaussian micromodulus kernel of length scale `l₀` and bond damping coefficient `ν_b`. -/
@[expose] def peridynamicBondForce (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b du duDt dx : ℝ) : ℝ :=
  ((4 / Real.sqrt Real.pi) * (dx / l₀ ^ 3) * Real.exp (-((dx / l₀) ^ 2))) *
    (stressResponse E₁ E₂ ε₁m ε₂m (du / dx) + (ν_b * l₀ / (c₂ * dx)) * duDt)

/-- Definitional formula for `Papers.arxiv_2111_11648.peridynamicBondForce`. -/
theorem peridynamicBondForce_def (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b du duDt dx : ℝ) :
    peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b du duDt dx =
      ((4 / Real.sqrt Real.pi) * (dx / l₀ ^ 3) * Real.exp (-((dx / l₀) ^ 2))) *
        (stressResponse E₁ E₂ ε₁m ε₂m (du / dx) + (ν_b * l₀ / (c₂ * dx)) * duDt) := rfl

/-- At zero bond length `dx = 0`, the peridynamic bond force vanishes. -/
@[simp]
theorem peridynamicBondForce_zero (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b du duDt : ℝ) :
    peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b du duDt 0 = 0 := by
  simp [peridynamicBondForce_def]

/-- Under homogeneous affine relative kinematics `du = ε * dx` and `duDt = εDot * dx` with
`dx ≠ 0` and `c₂ ≠ 0`, the peridynamic bond force reduces to the Gaussian kernel multiplied by
`stressResponse E₁ E₂ ε₁m ε₂m ε + (ν_b * l₀ / c₂) * εDot`. -/
theorem peridynamicBondForce_linear {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε εDot dx : ℝ}
    (hdx : dx ≠ 0) (hc₂ : c₂ ≠ 0) :
    peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε * dx) (εDot * dx) dx =
      ((4 / Real.sqrt Real.pi) * (dx / l₀ ^ 3) * Real.exp (-((dx / l₀) ^ 2))) *
        (stressResponse E₁ E₂ ε₁m ε₂m ε + (ν_b * l₀ / c₂) * εDot) := by
  rw [peridynamicBondForce_def, mul_div_cancel_right₀ ε hdx]
  have hdamp : (ν_b * l₀ / (c₂ * dx)) * (εDot * dx) = (ν_b * l₀ / c₂) * εDot := by
    field_simp [hdx, hc₂]
  rw [hdamp]

/-- Odd symmetry of the peridynamic bond force under reversal of `(du, duDt, dx)`. -/
theorem peridynamicBondForce_neg (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b du duDt dx : ℝ) :
    peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (-du) (-duDt) (-dx) =
      -peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b du duDt dx := by
  rw [peridynamicBondForce_def, peridynamicBondForce_def]
  have hk : (-dx) / l₀ ^ 3 = -(dx / l₀ ^ 3) := neg_div (l₀ ^ 3) dx
  have hexp : (-dx / l₀) ^ 2 = (dx / l₀) ^ 2 := by
    rw [neg_div, neg_sq]
  have hstrain : (-du) / (-dx) = du / dx := neg_div_neg_eq du dx
  have hdamp : (ν_b * l₀ / (c₂ * -dx)) * (-duDt) = (ν_b * l₀ / (c₂ * dx)) * duDt := by
    rw [mul_neg c₂ dx, div_neg, neg_mul_neg]
  rw [hk, hexp, hstrain, hdamp]
  ring

/-- Odd-pair antisymmetry of the peridynamic bond force under affine kinematics for opposite bonds
`dx` and `-dx`. -/
theorem peridynamicBondForce_neg_pair (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε εDot dx : ℝ) :
    peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε * (-dx)) (εDot * (-dx)) (-dx) =
      -peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε * dx) (εDot * dx) dx := by
  rw [mul_neg, mul_neg, peridynamicBondForce_neg]

/-- Nonlocal peridynamic internal force density `∫ xbar, f(u(xbar, t) - u(x, t), ∂_t δu, xbar - x)`
at reference position `x` and time `t`. -/
@[expose] def peridynamicForceDensity (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ xbar : ℝ, peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b
    (u xbar t - u x t) (deriv (fun τ ↦ u xbar τ - u x τ) t) (xbar - x)

/-- Definitional formula for `Papers.arxiv_2111_11648.peridynamicForceDensity`. -/
theorem peridynamicForceDensity_def (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    peridynamicForceDensity E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b u x t =
      ∫ xbar : ℝ, peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b
        (u xbar t - u x t) (deriv (fun τ ↦ u xbar τ - u x τ) t) (xbar - x) := rfl

/-- Pointwise 1D peridynamic equation of motion:
`ρ * ∂_{tt} u(x, t) = peridynamicForceDensity E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b u x t`. -/
@[expose] def IsPeridynamicSolution (E₁ E₂ ε₁m ε₂m ρ c₂ l₀ ν_b : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  ρ * deriv^[2] (fun τ ↦ u x τ) t = peridynamicForceDensity E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b u x t

/-- Definitional formula for `Papers.arxiv_2111_11648.IsPeridynamicSolution`. -/
theorem isPeridynamicSolution_def (E₁ E₂ ε₁m ε₂m ρ c₂ l₀ ν_b : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsPeridynamicSolution E₁ E₂ ε₁m ε₂m ρ c₂ l₀ ν_b u x t =
      (ρ * deriv^[2] (fun τ ↦ u x τ) t =
        peridynamicForceDensity E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b u x t) := rfl

/-! ### Gaussian second-moment normalization -/

private lemma gaussian_sq_integrable {l₀ : ℝ} (hl₀ : 0 < l₀) :
    Integrable fun ξ : ℝ ↦ ξ ^ 2 * Real.exp (-(l₀ ^ 2)⁻¹ * ξ ^ 2) := by
  have hb : 0 < (l₀ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hl₀)
  simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)

/-- For `0 < l₀`, the weighted peridynamic second-moment kernel
`ξ ↦ (4 / √π) * (ξ ^ 2 / l₀ ^ 3) * exp (-(ξ / l₀) ^ 2)` is integrable on `(0, ∞)`. -/
theorem integrableOn_peridynamicKernel {l₀ : ℝ} (hl₀ : 0 < l₀) :
    IntegrableOn
      (fun ξ : ℝ ↦ (4 / Real.sqrt Real.pi) * (ξ ^ 2 / l₀ ^ 3) * Real.exp (-((ξ / l₀) ^ 2)))
      (Ioi 0) := by
  have hconst :
      (fun ξ : ℝ ↦ (4 / Real.sqrt Real.pi) * (ξ ^ 2 / l₀ ^ 3) * Real.exp (-((ξ / l₀) ^ 2))) =
        fun ξ : ℝ ↦
          ((4 / Real.sqrt Real.pi) / l₀ ^ 3) * (ξ ^ 2 * Real.exp (-(l₀ ^ 2)⁻¹ * ξ ^ 2)) := by
    funext ξ
    have hexp : -((ξ / l₀) ^ 2) = -(l₀ ^ 2)⁻¹ * ξ ^ 2 := by ring
    rw [hexp]
    ring
  rw [hconst]
  exact ((gaussian_sq_integrable hl₀).const_mul ((4 / Real.sqrt Real.pi) / l₀ ^ 3)).integrableOn

/-- Normalization of the Gaussian peridynamic kernel: for every `0 < l₀`,
`∫ ξ in Ioi 0, (4 / √π) * (ξ ^ 2 / l₀ ^ 3) * exp (-(ξ / l₀) ^ 2) = 1`. -/
theorem peridynamic_kernel_moment_eq_one {l₀ : ℝ} (hl₀ : 0 < l₀) :
    ∫ ξ in Ioi (0 : ℝ),
      (4 / Real.sqrt Real.pi) * (ξ ^ 2 / l₀ ^ 3) * Real.exp (-((ξ / l₀) ^ 2)) = 1 := by
  let b : ℝ := (l₀ ^ 2)⁻¹
  have hb : 0 < b := inv_pos.mpr (sq_pos_of_pos hl₀)
  let F : ℝ → ℝ := fun ξ ↦ -(l₀ ^ 2 / 2) * ξ * Real.exp (-b * ξ ^ 2)
  let g : ℝ → ℝ := fun ξ ↦ ξ ^ 2 * Real.exp (-b * ξ ^ 2)
  let h : ℝ → ℝ := fun ξ ↦ (l₀ ^ 2 / 2) * Real.exp (-b * ξ ^ 2)
  have hderiv : ∀ ξ ∈ Ici (0 : ℝ), HasDerivAt F (g ξ - h ξ) ξ := by
    intro ξ _
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-b * x ^ 2))
        (Real.exp (-b * ξ ^ 2) * (-b * (2 * ξ))) ξ := by
      have hp : HasDerivAt (fun x : ℝ ↦ -b * x ^ 2) (-b * (2 * ξ)) ξ := by
        simpa using ((hasDerivAt_pow 2 ξ).const_mul (-b))
      exact hp.exp
    have hprod : HasDerivAt (fun x : ℝ ↦ -(l₀ ^ 2 / 2) * x * Real.exp (-b * x ^ 2))
        ((-(l₀ ^ 2 / 2) * 1) * Real.exp (-b * ξ ^ 2) +
          -(l₀ ^ 2 / 2) * ξ * (Real.exp (-b * ξ ^ 2) * (-b * (2 * ξ)))) ξ :=
      ((hasDerivAt_id ξ).const_mul (-(l₀ ^ 2 / 2))).mul hexp
    convert hprod using 1
    have hlb : l₀ ^ 2 * b = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hl₀.ne')
    dsimp only [g, h]
    calc
      ξ ^ 2 * Real.exp (-b * ξ ^ 2) - l₀ ^ 2 / 2 * Real.exp (-b * ξ ^ 2)
          = -(l₀ ^ 2 / 2) * Real.exp (-b * ξ ^ 2) +
              (l₀ ^ 2 * b) * ξ ^ 2 * Real.exp (-b * ξ ^ 2) := by rw [hlb]; ring
      _ = -(l₀ ^ 2 / 2) * 1 * Real.exp (-b * ξ ^ 2) +
            -(l₀ ^ 2 / 2) * ξ * (Real.exp (-b * ξ ^ 2) * (-b * (2 * ξ))) := by ring
  have hg_int : IntegrableOn g (Ioi 0) := (gaussian_sq_integrable hl₀).integrableOn
  have hh_int : IntegrableOn h (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hb).const_mul (l₀ ^ 2 / 2)).integrableOn
  have htend : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun ξ : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * ξ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h1 : Tendsto (fun ξ : ℝ ↦ ξ ^ (1 : ℝ) * Real.exp (-b * ξ ^ 2)) atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1).tendsto_zero_of_tendsto h0
    have h2 : Tendsto (fun ξ : ℝ ↦ ξ * Real.exp (-b * ξ ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using h1
    have hF : F = fun ξ ↦ -(l₀ ^ 2 / 2) * (ξ * Real.exp (-b * ξ ^ 2)) := by
      funext ξ
      dsimp only [F]
      ring
    rw [hF]
    simpa only [mul_zero] using h2.const_mul (-(l₀ ^ 2 / 2))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hg_int.sub hh_int) htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, integral_sub hg_int hh_int, sub_eq_zero] at hftc
  have hh_eval : ∫ ξ in Ioi (0 : ℝ), h ξ =
      (l₀ ^ 2 / 2) * (Real.sqrt (Real.pi / b) / 2) := by
    dsimp only [h]
    rw [integral_const_mul, integral_gaussian_Ioi]
  have hsqrt : Real.sqrt (Real.pi / b) = Real.sqrt Real.pi * l₀ := by
    have hdiv : Real.pi / b = Real.pi * l₀ ^ 2 := by
      dsimp only [b]
      rw [div_inv_eq_mul]
    rw [hdiv, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hl₀.le]
  have hg_eval : ∫ ξ in Ioi (0 : ℝ), g ξ = l₀ ^ 3 * Real.sqrt Real.pi / 4 := by
    rw [hftc, hh_eval, hsqrt]
    ring
  have hrew :
      (fun ξ : ℝ ↦ (4 / Real.sqrt Real.pi) * (ξ ^ 2 / l₀ ^ 3) * Real.exp (-((ξ / l₀) ^ 2))) =
        fun ξ : ℝ ↦ ((4 / Real.sqrt Real.pi) / l₀ ^ 3) * g ξ := by
    funext ξ
    have hexp : -((ξ / l₀) ^ 2) = -b * ξ ^ 2 := by
      dsimp only [b]
      ring
    dsimp only [g]
    rw [hexp]
    ring
  rw [hrew, integral_const_mul, hg_eval]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi_ne, hl₀.ne']

/-! ### Homogeneous deformations, zero net force, and parameter-invariant stress -/

private lemma affine_rel_deriv {ε u₀ : ℝ → ℝ} {εDot xbar x t : ℝ}
    (hε : HasDerivAt ε εDot t) :
    deriv (fun τ ↦ (ε τ * xbar + u₀ τ) - (ε τ * x + u₀ τ)) t = εDot * (xbar - x) := by
  have hfun : (fun τ ↦ (ε τ * xbar + u₀ τ) - (ε τ * x + u₀ τ)) =
      fun τ ↦ ε τ * (xbar - x) := by
    funext τ
    ring
  rw [hfun]
  exact (hε.mul_const (xbar - x)).deriv

/-- For a homogeneous affine deformation `u(x, t) = ε(t) * x + u₀(t)` with `HasDerivAt ε εDot t`,
`0 < l₀`, and `c₂ ≠ 0`, the peridynamic bond force integrand is integrable on `ℝ`. -/
theorem integrable_peridynamicBondForce_homogeneous
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b εDot : ℝ} {ε u₀ : ℝ → ℝ} {x t : ℝ}
    (hl₀ : 0 < l₀) (hc₂ : c₂ ≠ 0) (hε : HasDerivAt ε εDot t) :
    Integrable fun xbar : ℝ ↦
      peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b
        ((ε t * xbar + u₀ t) - (ε t * x + u₀ t))
        (deriv (fun τ ↦ (ε τ * xbar + u₀ τ) - (ε τ * x + u₀ τ)) t)
        (xbar - x) := by
  let b : ℝ := (l₀ ^ 2)⁻¹
  have hb : 0 < b := inv_pos.mpr (sq_pos_of_pos hl₀)
  let C : ℝ := ((4 / Real.sqrt Real.pi) / l₀ ^ 3) *
    (stressResponse E₁ E₂ ε₁m ε₂m (ε t) + (ν_b * l₀ / c₂) * εDot)
  have hbase : Integrable fun xbar : ℝ ↦ (xbar - x) * Real.exp (-b * (xbar - x) ^ 2) :=
    (integrable_mul_exp_neg_mul_sq hb).comp_sub_right x
  have hscaled : Integrable fun xbar : ℝ ↦ C * ((xbar - x) * Real.exp (-b * (xbar - x) ^ 2)) :=
    hbase.const_mul C
  refine hscaled.congr (Eventually.of_forall fun xbar ↦ ?_)
  dsimp only
  have hdu : (ε t * xbar + u₀ t) - (ε t * x + u₀ t) = ε t * (xbar - x) := by ring
  have hdudt : deriv (fun τ ↦ (ε τ * xbar + u₀ τ) - (ε τ * x + u₀ τ)) t =
      εDot * (xbar - x) := affine_rel_deriv hε
  rw [hdu, hdudt]
  rcases eq_or_ne (xbar - x) 0 with h0 | hne
  · rw [h0, mul_zero, peridynamicBondForce_zero]
    ring
  · rw [peridynamicBondForce_linear hne hc₂]
    have hexp : -(((xbar - x) / l₀) ^ 2) = -b * (xbar - x) ^ 2 := by
      dsimp only [b]
      ring
    dsimp only [C]
    rw [hexp]
    ring

/-- Under any homogeneous affine deformation `u(x, t) = ε(t) * x + u₀(t)` with
`HasDerivAt ε εDot t`, the net peridynamic force density vanishes identically everywhere. -/
theorem peridynamicForceDensity_homogeneous
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b εDot : ℝ} {ε u₀ : ℝ → ℝ} {x t : ℝ}
    (hε : HasDerivAt ε εDot t) :
    peridynamicForceDensity E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (fun y τ ↦ ε τ * y + u₀ τ) x t = 0 := by
  let g : ℝ → ℝ := fun ξ ↦
    peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε t * ξ) (εDot * ξ) ξ
  have hshift :
      peridynamicForceDensity E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (fun y τ ↦ ε τ * y + u₀ τ) x t =
        ∫ ξ : ℝ, g ξ := by
    rw [peridynamicForceDensity_def]
    have hfun :
        (fun xbar : ℝ ↦ peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b
          ((ε t * xbar + u₀ t) - (ε t * x + u₀ t))
          (deriv (fun τ ↦ (ε τ * xbar + u₀ τ) - (ε τ * x + u₀ τ)) t) (xbar - x)) =
          fun xbar : ℝ ↦ g (xbar - x) := by
      funext xbar
      have hdu : (ε t * xbar + u₀ t) - (ε t * x + u₀ t) = ε t * (xbar - x) := by ring
      have hdudt : deriv (fun τ ↦ (ε τ * xbar + u₀ τ) - (ε τ * x + u₀ τ)) t =
          εDot * (xbar - x) := affine_rel_deriv hε
      dsimp only [g]
      rw [hdu, hdudt]
    rw [hfun, integral_sub_right_eq_self g x]
  have hneg : ∫ ξ : ℝ, g ξ = -(∫ ξ : ℝ, g ξ) := by
    calc
      ∫ ξ : ℝ, g ξ = ∫ ξ : ℝ, g (-ξ) := (integral_neg_eq_self g volume).symm
      _ = ∫ ξ : ℝ, -g ξ := by
          congr 1
          funext ξ
          exact peridynamicBondForce_neg_pair E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε t) εDot ξ
      _ = -(∫ ξ : ℝ, g ξ) := integral_neg g
  rw [hshift]
  linarith

/-- Cross-sectional bond stress for homogeneous affine kinematics `(ε * ξ, εDot * ξ)` across a
material plane: `∫ ξ in Ioi 0, ξ * f(ε * ξ, εDot * ξ, ξ)`. -/
@[expose] def peridynamicCrossSectionStress
    (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε εDot : ℝ) : ℝ :=
  ∫ ξ in Ioi (0 : ℝ),
    ξ * peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε * ξ) (εDot * ξ) ξ

/-- Definitional formula for `Papers.arxiv_2111_11648.peridynamicCrossSectionStress`. -/
theorem peridynamicCrossSectionStress_def
    (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε εDot : ℝ) :
    peridynamicCrossSectionStress E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε εDot =
      ∫ ξ in Ioi (0 : ℝ),
        ξ * peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε * ξ) (εDot * ξ) ξ := rfl

/-- Evaluation of the peridynamic cross-sectional stress for `0 < l₀` and `c₂ ≠ 0`:
it equals `stressResponse E₁ E₂ ε₁m ε₂m ε + (ν_b * l₀ / c₂) * εDot`. -/
theorem peridynamicCrossSectionStress_eq
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε εDot : ℝ} (hl₀ : 0 < l₀) (hc₂ : c₂ ≠ 0) :
    peridynamicCrossSectionStress E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε εDot =
      stressResponse E₁ E₂ ε₁m ε₂m ε + (ν_b * l₀ / c₂) * εDot := by
  rw [peridynamicCrossSectionStress_def]
  have hcongr :
      ∫ ξ in Ioi (0 : ℝ),
          ξ * peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε * ξ) (εDot * ξ) ξ =
        ∫ ξ in Ioi (0 : ℝ),
          ((4 / Real.sqrt Real.pi) * (ξ ^ 2 / l₀ ^ 3) * Real.exp (-((ξ / l₀) ^ 2))) *
            (stressResponse E₁ E₂ ε₁m ε₂m ε + (ν_b * l₀ / c₂) * εDot) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    rw [peridynamicBondForce_linear hξ.ne' hc₂]
    ring
  rw [hcongr, integral_mul_const, peridynamic_kernel_moment_eq_one hl₀, one_mul]

/-- Under static homogeneous strain (`εDot = 0`) with `0 < l₀` and `c₂ ≠ 0`, the peridynamic
cross-sectional stress reduces identically to the classical trilinear constitutive response
`stressResponse E₁ E₂ ε₁m ε₂m ε`. -/
theorem peridynamicCrossSectionStress_static_eq_stressResponse
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε : ℝ} (hl₀ : 0 < l₀) (hc₂ : c₂ ≠ 0) :
    peridynamicCrossSectionStress E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε 0 =
      stressResponse E₁ E₂ ε₁m ε₂m ε := by
  rw [peridynamicCrossSectionStress_eq hl₀ hc₂, mul_zero, add_zero]

/-- Parameter invariance of the static homogeneous peridynamic stress response across arbitrary
positive length scales `l₀, l₀'`, damping coefficients `ν_b, ν_b'`, and nonzero speeds `c₂, c₂'`. -/
theorem peridynamicCrossSectionStress_static_invariant
    {E₁ E₂ ε₁m ε₂m c₂ c₂' l₀ l₀' ν_b ν_b' ε : ℝ}
    (hl₀ : 0 < l₀) (hl₀' : 0 < l₀') (hc₂ : c₂ ≠ 0) (hc₂' : c₂' ≠ 0) :
    peridynamicCrossSectionStress E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε 0 =
      peridynamicCrossSectionStress E₁ E₂ ε₁m ε₂m c₂' l₀' ν_b' ε 0 := by
  rw [peridynamicCrossSectionStress_static_eq_stressResponse hl₀ hc₂,
    peridynamicCrossSectionStress_static_eq_stressResponse hl₀' hc₂']

/-- Cut-integral form of the static homogeneous peridynamic stress across any plane `x₀`:
integrating over all cut-crossing intervals `(x₀ - ξ, x₀)` of length `ξ > 0` recovers
`stressResponse E₁ E₂ ε₁m ε₂m ε`. -/
theorem peridynamicCutStress_eq_crossSectionStress
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε : ℝ} (hl₀ : 0 < l₀) (hc₂ : c₂ ≠ 0) (x₀ : ℝ) :
    ∫ ξ in Ioi (0 : ℝ), ∫ _ in Ioo (x₀ - ξ) x₀,
      peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε * ξ) 0 ξ =
      stressResponse E₁ E₂ ε₁m ε₂m ε := by
  have hinner :
      ∫ ξ in Ioi (0 : ℝ), ∫ _ in Ioo (x₀ - ξ) x₀,
          peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε * ξ) 0 ξ =
        peridynamicCrossSectionStress E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε 0 := by
    rw [peridynamicCrossSectionStress_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    have hle : x₀ - ξ ≤ x₀ := sub_le_self x₀ hξ.le
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hle, zero_mul]
    ring
  rw [hinner, peridynamicCrossSectionStress_static_eq_stressResponse hl₀ hc₂]

/-- Two-dimensional Fubini cut-integral identity across any plane `x₀`: the total force exerted
by all points `xbar > x₀` on all points `x < x₀` under static homogeneous strain `ε` equals
`stressResponse E₁ E₂ ε₁m ε₂m ε`. -/
theorem peridynamicCutDoubleIntegral_eq_stressResponse
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b ε : ℝ} (hl₀ : 0 < l₀) (hc₂ : c₂ ≠ 0) (x₀ : ℝ) :
    ∫ x in Iio x₀, ∫ xbar in Ioi x₀,
      peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε * (xbar - x)) 0 (xbar - x) =
      stressResponse E₁ E₂ ε₁m ε₂m ε := by
  let k : ℝ → ℝ := fun ξ ↦ peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε * ξ) 0 ξ
  let k₀ : ℝ → ℝ := fun ξ ↦
    ((4 / Real.sqrt Real.pi) * (ξ / l₀ ^ 3) * Real.exp (-((ξ / l₀) ^ 2))) *
      stressResponse E₁ E₂ ε₁m ε₂m ε
  have hk_eq : ∀ ξ ∈ Ioi (0 : ℝ), k ξ = k₀ ξ := by
    intro ξ hξ
    dsimp only [k, k₀]
    have hd := peridynamicBondForce_linear (E₁ := E₁) (E₂ := E₂) (ε₁m := ε₁m) (ε₂m := ε₂m)
      (c₂ := c₂) (l₀ := l₀) (ν_b := ν_b) (ε := ε) (εDot := 0) (mem_Ioi.mp hξ).ne' hc₂
    simpa only [zero_mul, mul_zero, add_zero] using hd
  let G₀ : ℝ → ℝ → ℝ := fun x ξ ↦ if x₀ - ξ < x then k₀ ξ else 0
  have hshift : ∀ x ∈ Iio x₀,
      (∫ xbar in Ioi x₀, k (xbar - x)) = ∫ ξ in Ioi (0 : ℝ), G₀ x ξ := by
    intro x hx
    have hxlt : x < x₀ := mem_Iio.mp hx
    have h1 : (∫ xbar in Ioi x₀, k (xbar - x)) =
        ∫ xbar : ℝ, (Ioi (x₀ - x)).indicator k (xbar - x) := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1
      funext xbar
      by_cases hxbar : x₀ < xbar
      · simp [indicator_of_mem, hxbar, sub_lt_sub_right hxbar x]
      · have hxbar' : ¬ x₀ - x < xbar - x := fun h ↦ hxbar ((sub_lt_sub_iff_right x).mp h)
        simp [indicator_of_notMem, hxbar, hxbar']
    rw [h1, integral_sub_right_eq_self ((Ioi (x₀ - x)).indicator k) x,
      ← integral_indicator measurableSet_Ioi]
    congr 1
    funext ξ
    by_cases hξ0 : 0 < ξ
    · by_cases hξx : x₀ - x < ξ
      · have hlt : x₀ - ξ < x := sub_lt_comm.mp hξx
        simp [G₀, hξ0, hξx, hlt, hk_eq ξ (mem_Ioi.mpr hξ0)]
      · have hnlt : ¬ x₀ - ξ < x := fun h ↦ hξx (sub_lt_comm.mp h)
        simp [G₀, hξ0, hξx, hnlt]
    · have hξnx : ¬ x₀ - x < ξ := fun h ↦ hξ0 ((sub_pos.mpr hxlt).trans h)
      simp [hξ0, hξnx]
  have hG₀_eq_Ioo : ∀ ξ ∈ Ioi (0 : ℝ), ∀ x ∈ Iio x₀,
      G₀ x ξ = (Ioo (x₀ - ξ) x₀).indicator (fun _ ↦ k₀ ξ) x := by
    intro ξ _ x hx
    have hxlt : x < x₀ := mem_Iio.mp hx
    by_cases hlt : x₀ - ξ < x
    · simp [G₀, hlt, hxlt]
    · simp [G₀, hlt]
  have hk₀_cont : Continuous k₀ := by
    dsimp only [k₀]
    fun_prop
  have hmeas : Measurable (Function.uncurry G₀) := by
    have hset : MeasurableSet {p : ℝ × ℝ | x₀ - p.2 < p.1} :=
      measurableSet_lt (measurable_const.sub measurable_snd) measurable_fst
    exact Measurable.ite hset (hk₀_cont.measurable.comp measurable_snd) measurable_const
  have hslice_int : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
      Integrable (fun x ↦ G₀ x ξ) (volume.restrict (Iio x₀)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hind : Integrable ((Ioo (x₀ - ξ) x₀).indicator (fun _ ↦ k₀ ξ)) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (C := k₀ ξ) (hs := measure_Ioo_lt_top.ne))
    exact hind.integrableOn.congr_fun (fun x hx ↦ (hG₀_eq_Ioo ξ hξ x hx).symm) measurableSet_Iio
  have hnorm_eq : ∀ ξ ∈ Ioi (0 : ℝ),
      (∫ x in Iio x₀, ‖G₀ x ξ‖) =
        |stressResponse E₁ E₂ ε₁m ε₂m ε| *
          ((4 / Real.sqrt Real.pi) * (ξ ^ 2 / l₀ ^ 3) * Real.exp (-((ξ / l₀) ^ 2))) := by
    intro ξ hξ
    have hξpos : 0 < ξ := mem_Ioi.mp hξ
    have hcongr :
        (∫ x in Iio x₀, ‖G₀ x ξ‖) = ∫ _ in Ioo (x₀ - ξ) x₀, ‖k₀ ξ‖ := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo]
      congr 1
      funext x
      by_cases hx : x < x₀
      · rw [indicator_of_mem (mem_Iio.mpr hx)]
        by_cases hlt : x₀ - ξ < x
        · simp [G₀, hlt, hx]
        · simp [G₀, hlt]
      · have hxnot : x ∉ Ioo (x₀ - ξ) x₀ := fun h ↦ hx h.2
        rw [indicator_of_notMem hx, indicator_of_notMem hxnot]
    rw [hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (sub_le_self x₀ hξpos.le), Real.norm_eq_abs]
    dsimp only [k₀]
    have hker_nn : 0 ≤ (4 / Real.sqrt Real.pi) * (ξ / l₀ ^ 3) * Real.exp (-((ξ / l₀) ^ 2)) := by
      positivity
    rw [abs_mul, abs_of_nonneg hker_nn]
    ring
  have hnorm_int :
      Integrable (fun ξ ↦ ∫ x in Iio x₀, ‖G₀ x ξ‖) (volume.restrict (Ioi (0 : ℝ))) := by
    have hbase : IntegrableOn
        (fun ξ : ℝ ↦ |stressResponse E₁ E₂ ε₁m ε₂m ε| *
          ((4 / Real.sqrt Real.pi) * (ξ ^ 2 / l₀ ^ 3) * Real.exp (-((ξ / l₀) ^ 2))))
        (Ioi 0) :=
      (integrableOn_peridynamicKernel hl₀).const_mul _
    exact hbase.congr_fun (fun ξ hξ ↦ (hnorm_eq ξ hξ).symm) measurableSet_Ioi
  have hprod_int : Integrable (Function.uncurry G₀)
      ((volume.restrict (Iio x₀)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr ⟨hslice_int, hnorm_int⟩
  have houter :
      (∫ x in Iio x₀, ∫ xbar in Ioi x₀, k (xbar - x)) =
        ∫ x in Iio x₀, ∫ ξ in Ioi (0 : ℝ), G₀ x ξ :=
    setIntegral_congr_fun measurableSet_Iio hshift
  rw [show (∫ x in Iio x₀, ∫ xbar in Ioi x₀,
      peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (ε * (xbar - x)) 0 (xbar - x)) =
      ∫ x in Iio x₀, ∫ xbar in Ioi x₀, k (xbar - x) from rfl]
  rw [houter, integral_integral_swap hprod_int]
  have hback :
      (∫ ξ in Ioi (0 : ℝ), ∫ x in Iio x₀, G₀ x ξ) =
        ∫ ξ in Ioi (0 : ℝ), ∫ _ in Ioo (x₀ - ξ) x₀, k ξ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext x
    by_cases hx : x < x₀
    · rw [indicator_of_mem (mem_Iio.mpr hx)]
      by_cases hlt : x₀ - ξ < x
      · simp [G₀, hlt, hx, hk_eq ξ hξ]
      · simp [G₀, hlt]
    · have hxnot : x ∉ Ioo (x₀ - ξ) x₀ := fun h ↦ hx h.2
      rw [indicator_of_notMem hx, indicator_of_notMem hxnot]
  rw [hback]
  exact peridynamicCutStress_eq_crossSectionStress hl₀ hc₂ x₀

/-- Non-vacuity benchmark: the static affine displacement `u(x, t) = 3 * x + 5` satisfies
`IsPeridynamicSolution 5 1 1 2 1 1 l₀ ν_b u x t` for every `0 < l₀` and `(x, t)`, while its
static cross-sectional stress equals `3`. -/
theorem isPeridynamicSolution_homogeneous_benchmark {l₀ : ℝ} (hl₀ : 0 < l₀) (ν_b x t : ℝ) :
    IsPeridynamicSolution 5 1 1 2 1 1 l₀ ν_b (fun y _ ↦ (3 : ℝ) * y + 5) x t ∧
      peridynamicCrossSectionStress 5 1 1 2 1 l₀ ν_b 3 0 = 3 := by
  refine ⟨?_, ?_⟩
  · rw [isPeridynamicSolution_def]
    have hε : HasDerivAt (fun _ : ℝ ↦ (3 : ℝ)) 0 t := hasDerivAt_const t 3
    have hrhs := peridynamicForceDensity_homogeneous (E₁ := 5) (E₂ := 1) (ε₁m := 1)
      (ε₂m := 2) (c₂ := 1) (l₀ := l₀) (ν_b := ν_b) (u₀ := fun _ ↦ 5) (x := x) hε
    have hlhs : (1 : ℝ) * deriv^[2] (fun _ : ℝ ↦ (3 : ℝ) * x + 5) t = 0 := by
      change 1 * deriv (deriv (fun _ : ℝ ↦ (3 : ℝ) * x + 5)) t = 0
      simp
    rw [hlhs, hrhs]
  · rw [peridynamicCrossSectionStress_static_eq_stressResponse hl₀ one_ne_zero,
      stressResponse_of_gt (by norm_num) (by norm_num)]
    norm_num

/-! ### Traveling-wave reduction and least-squares residuals -/

/-- Full-line traveling-wave peridynamic equation in the moving coordinate `x̃ = x - sdot * t`:
`M₂ ^ 2 * U''(x) = (1 / E₂) * ∫ xbar, f(U(xbar) - U(x), -sdot * (U'(xbar) - U'(x)), xbar - x)`. -/
@[expose] def IsPeridynamicFullLineTW (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot : ℝ)
    (U : ℝ → ℝ) (x : ℝ) : Prop :=
  M₂ ^ 2 * deriv^[2] U x =
    (1 / E₂) * ∫ xbar : ℝ, peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b
      (U xbar - U x) (-sdot * (deriv U xbar - deriv U x)) (xbar - x)

/-- Definitional formula for `Papers.arxiv_2111_11648.IsPeridynamicFullLineTW`. -/
theorem isPeridynamicFullLineTW_def (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot : ℝ)
    (U : ℝ → ℝ) (x : ℝ) :
    IsPeridynamicFullLineTW E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot U x =
      (M₂ ^ 2 * deriv^[2] U x =
        (1 / E₂) * ∫ xbar : ℝ, peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b
          (U xbar - U x) (-sdot * (deriv U xbar - deriv U x)) (xbar - x)) := rfl

private lemma hasDerivAt_comp_sub_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a b t : ℝ) :
    HasDerivAt (fun s ↦ f (a - b * s)) (-b * deriv f (a - b * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a - b * s) (-b) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul b).const_sub a
  simpa [Function.comp_def, mul_comm] using (hf (a - b * t)).hasDerivAt.comp t hlin

/-- Traveling-wave reduction: for a `C^2` profile `U` and `u(y, τ) = U(y - sdot * τ)` with
`0 < E₂`, `0 < ρ`, `c₂ = sonicSpeed E₂ ρ`, and `sdot = M₂ * c₂`, the peridynamic equation of motion
holds at `(x, t)` if and only if the full-line traveling-wave equation holds at `x - sdot * t`. -/
theorem peridynamic_tw_iff {E₁ E₂ ε₁m ε₂m ρ c₂ l₀ ν_b M₂ sdot : ℝ}
    (hE₂ : 0 < E₂) (hρ : 0 < ρ) (hc₂ : c₂ = sonicSpeed E₂ ρ) (hsdot : sdot = M₂ * c₂)
    {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (x t : ℝ) :
    IsPeridynamicSolution E₁ E₂ ε₁m ε₂m ρ c₂ l₀ ν_b (fun y τ ↦ U (y - sdot * τ)) x t ↔
      IsPeridynamicFullLineTW E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot U (x - sdot * t) := by
  have hU0 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hU1 : Differentiable ℝ (deriv U) := (hU.iterate_deriv' 1 1).differentiable (by norm_num)
  have htt : deriv^[2] (fun τ ↦ U (x - sdot * τ)) t = sdot ^ 2 * deriv^[2] U (x - sdot * t) := by
    change deriv (deriv (fun τ ↦ U (x - sdot * τ))) t = sdot ^ 2 * deriv^[2] U (x - sdot * t)
    have hfun : deriv (fun τ ↦ U (x - sdot * τ)) = fun τ ↦ -sdot * deriv U (x - sdot * τ) :=
      funext fun τ ↦ (hasDerivAt_comp_sub_mul hU0 x sdot τ).deriv
    rw [hfun]
    have hd : HasDerivAt (fun τ ↦ -sdot * deriv U (x - sdot * τ))
        (-sdot * (-sdot * deriv (deriv U) (x - sdot * t))) t :=
      (hasDerivAt_comp_sub_mul hU1 x sdot t).const_mul (-sdot)
    rw [hd.deriv]
    change -sdot * (-sdot * deriv^[2] U (x - sdot * t)) = sdot ^ 2 * deriv^[2] U (x - sdot * t)
    ring
  have hforce :
      peridynamicForceDensity E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (fun y τ ↦ U (y - sdot * τ)) x t =
        ∫ xbar : ℝ, peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b
          (U xbar - U (x - sdot * t))
          (-sdot * (deriv U xbar - deriv U (x - sdot * t)))
          (xbar - (x - sdot * t)) := by
    rw [peridynamicForceDensity_def]
    let F : ℝ → ℝ := fun ybar ↦
      peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b
        (U ybar - U (x - sdot * t))
        (-sdot * (deriv U ybar - deriv U (x - sdot * t)))
        (ybar - (x - sdot * t))
    have hfun :
        (fun y : ℝ ↦ peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b
          (U (y - sdot * t) - U (x - sdot * t))
          (deriv (fun τ ↦ U (y - sdot * τ) - U (x - sdot * τ)) t)
          (y - x)) = fun y : ℝ ↦ F (y - sdot * t) := by
      funext y
      have hd : HasDerivAt (fun τ ↦ U (y - sdot * τ) - U (x - sdot * τ))
          (-sdot * deriv U (y - sdot * t) - -sdot * deriv U (x - sdot * t)) t :=
        (hasDerivAt_comp_sub_mul hU0 y sdot t).sub (hasDerivAt_comp_sub_mul hU0 x sdot t)
      have hdt : deriv (fun τ ↦ U (y - sdot * τ) - U (x - sdot * τ)) t =
          -sdot * (deriv U (y - sdot * t) - deriv U (x - sdot * t)) := by
        rw [hd.deriv]
        ring
      have hdx : y - x = (y - sdot * t) - (x - sdot * t) := by ring
      dsimp only [F]
      rw [hdt, hdx]
    rw [hfun, integral_sub_right_eq_self F (sdot * t)]
  have hc₂_sq : c₂ ^ 2 = E₂ / ρ := by
    rw [hc₂, sonicSpeed_sq hE₂.le hρ]
  have hcoeff : ρ * sdot ^ 2 = E₂ * M₂ ^ 2 := by
    rw [hsdot, mul_pow, hc₂_sq]
    field_simp [hρ.ne']
  rw [isPeridynamicSolution_def, isPeridynamicFullLineTW_def, htt, hforce]
  have hmul : ρ * (sdot ^ 2 * deriv^[2] U (x - sdot * t)) =
      E₂ * (M₂ ^ 2 * deriv^[2] U (x - sdot * t)) := by
    rw [← mul_assoc, hcoeff]
    ring
  rw [hmul]
  constructor <;> intro h
  · calc
      M₂ ^ 2 * deriv^[2] U (x - sdot * t)
          = (1 / E₂) * (E₂ * (M₂ ^ 2 * deriv^[2] U (x - sdot * t))) := by
              field_simp [hE₂.ne']
      _ = (1 / E₂) * _ := by rw [h]
  · calc
      E₂ * (M₂ ^ 2 * deriv^[2] U (x - sdot * t))
          = E₂ * ((1 / E₂) * _) := by rw [h]
      _ = _ := by field_simp [hE₂.ne']

/-- Finite-domain `[0, L]` nonlocal traveling-wave force integral at `x`. -/
@[expose] def peridynamicTWForce (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b sdot L : ℝ)
    (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ xbar in (0 : ℝ)..L, peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b
    (U xbar - U x) (-sdot * (deriv U xbar - deriv U x)) (xbar - x)

/-- Definitional formula for `Papers.arxiv_2111_11648.peridynamicTWForce`. -/
theorem peridynamicTWForce_def (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b sdot L : ℝ)
    (U : ℝ → ℝ) (x : ℝ) :
    peridynamicTWForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b sdot L U x =
      ∫ xbar in (0 : ℝ)..L, peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b
        (U xbar - U x) (-sdot * (deriv U xbar - deriv U x)) (xbar - x) := rfl

/-- Pointwise traveling-wave residual on the finite domain `[0, L]`:
`M₂ ^ 2 * U''(x) - (1 / E₂) * peridynamicTWForce ... U x`. -/
@[expose] def peridynamicResidual (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L : ℝ)
    (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  M₂ ^ 2 * deriv^[2] U x -
    (1 / E₂) * peridynamicTWForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b sdot L U x

/-- Definitional formula for `Papers.arxiv_2111_11648.peridynamicResidual`. -/
theorem peridynamicResidual_def (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L : ℝ)
    (U : ℝ → ℝ) (x : ℝ) :
    peridynamicResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L U x =
      M₂ ^ 2 * deriv^[2] U x -
        (1 / E₂) * peridynamicTWForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b sdot L U x := rfl

/-- Continuous interior $L^2$ least-squares residual `∫ x in a..b, r(x) ^ 2` over the interior
subinterval `[a, b] ⊆ [0, L]`. -/
@[expose] def peridynamicTotalResidual (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b : ℝ)
    (U : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, (peridynamicResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L U x) ^ 2

/-- Definitional formula for `Papers.arxiv_2111_11648.peridynamicTotalResidual`. -/
theorem peridynamicTotalResidual_def (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b : ℝ)
    (U : ℝ → ℝ) :
    peridynamicTotalResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b U =
      ∫ x in a..b, (peridynamicResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L U x) ^ 2 := rfl

/-- Discrete finite-difference quadrature of the peridynamic traveling-wave least-squares
residual over interior indices `j ∈ Finset.Ico aIdx bIdx` and domain quadrature nodes
`i ∈ Finset.range (N + 1)` with uniform grid spacing `dx`. -/
@[expose] def peridynamicDiscreteResidual (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot dx : ℝ)
    (aIdx bIdx N : ℕ) (Uvals : ℕ → ℝ) : ℝ :=
  dx * ∑ j ∈ Finset.Ico aIdx bIdx,
    (M₂ ^ 2 * ((Uvals (j + 1) - 2 * Uvals j + Uvals (j - 1)) / dx ^ 2) -
      (dx / E₂) * ∑ i ∈ Finset.range (N + 1),
        peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (Uvals i - Uvals j)
          (-sdot * (((Uvals (i + 1) - Uvals (i - 1)) / (2 * dx)) -
            ((Uvals (j + 1) - Uvals (j - 1)) / (2 * dx))))
          (((i : ℝ) - j) * dx)) ^ 2

/-- Definitional formula for `Papers.arxiv_2111_11648.peridynamicDiscreteResidual`. -/
theorem peridynamicDiscreteResidual_def (E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot dx : ℝ)
    (aIdx bIdx N : ℕ) (Uvals : ℕ → ℝ) :
    peridynamicDiscreteResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot dx aIdx bIdx N Uvals =
      dx * ∑ j ∈ Finset.Ico aIdx bIdx,
        (M₂ ^ 2 * ((Uvals (j + 1) - 2 * Uvals j + Uvals (j - 1)) / dx ^ 2) -
          (dx / E₂) * ∑ i ∈ Finset.range (N + 1),
            peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (Uvals i - Uvals j)
              (-sdot * (((Uvals (i + 1) - Uvals (i - 1)) / (2 * dx)) -
                ((Uvals (j + 1) - Uvals (j - 1)) / (2 * dx))))
              (((i : ℝ) - j) * dx)) ^ 2 := rfl

/-- For `ε₁m < ε₂m` and `U ∈ C^1(ℝ)`, the finite-domain traveling-wave force `peridynamicTWForce`
is continuous on `ℝ`. -/
theorem continuous_peridynamicTWForce {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b sdot L : ℝ}
    (hε : ε₁m < ε₂m) {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (peridynamicTWForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b sdot L U) := by
  have hU0 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hcont_dU : Continuous (deriv U) := hU.continuous_deriv le_rfl
  let m : ℝ × ℝ → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1, deriv U (p.1 + t * (p.2 - p.1))
  have hm_cont : Continuous m := by
    have hinner : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ deriv U (q.1.1 + q.2 * (q.1.2 - q.1.1))) :=
      hcont_dU.comp (by fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner 0 1
  have hm_slope : ∀ x xbar : ℝ, xbar ≠ x → (U xbar - U x) / (xbar - x) = m (x, xbar) := by
    intro x xbar hne
    have hdx : xbar - x ≠ 0 := sub_ne_zero.mpr hne
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ U (x + s * (xbar - x)))
          ((xbar - x) * deriv U (x + t * (xbar - x))) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ x + s * (xbar - x)) (xbar - x) t := by
        simpa using ((hasDerivAt_id t).mul_const (xbar - x)).const_add x
      simpa [Function.comp_def, mul_comm] using (hU0 (x + t * (xbar - x))).hasDerivAt.comp t hlin
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ (xbar - x) * deriv U (x + t * (xbar - x))) volume 0 1 :=
      (Continuous.const_mul (hcont_dU.comp (by fun_prop)) (xbar - x)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_mul, add_sub_cancel, zero_mul, add_zero] at hftc
    rw [intervalIntegral.integral_const_mul] at hftc
    exact (div_eq_iff hdx).mpr (by rw [← hftc]; ring)
  let G : ℝ × ℝ → ℝ := fun p ↦
    ((4 / Real.sqrt Real.pi) * ((p.2 - p.1) / l₀ ^ 3) *
        Real.exp (-(((p.2 - p.1) / l₀) ^ 2))) *
      stressResponse E₁ E₂ ε₁m ε₂m (m p) +
    ((4 / Real.sqrt Real.pi) / l₀ ^ 3) * Real.exp (-(((p.2 - p.1) / l₀) ^ 2)) *
      (ν_b * l₀ / c₂) * (-sdot * (deriv U p.2 - deriv U p.1))
  have hG_cont : Continuous G := by
    have hσ : Continuous (fun p : ℝ × ℝ ↦ stressResponse E₁ E₂ ε₁m ε₂m (m p)) :=
      (continuous_stressResponse hε).comp hm_cont
    have hd1 : Continuous (fun p : ℝ × ℝ ↦ deriv U p.1) := hcont_dU.comp continuous_fst
    have hd2 : Continuous (fun p : ℝ × ℝ ↦ deriv U p.2) := hcont_dU.comp continuous_snd
    dsimp only [G]
    fun_prop
  have hrewrite :
      peridynamicTWForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b sdot L U =
        fun x ↦ ∫ xbar in (0 : ℝ)..L, G (x, xbar) := by
    funext x
    rw [peridynamicTWForce_def]
    congr 1
    funext xbar
    rcases eq_or_ne xbar x with rfl | hne
    · simp [G]
    · have hdx : xbar - x ≠ 0 := sub_ne_zero.mpr hne
      rw [peridynamicBondForce_def, hm_slope x xbar hne]
      dsimp only [G]
      by_cases hc₂ : c₂ = 0
      · subst hc₂
        simp
      · have hdamp :
            ((4 / Real.sqrt Real.pi) * ((xbar - x) / l₀ ^ 3) *
                Real.exp (-(((xbar - x) / l₀) ^ 2))) *
              ((ν_b * l₀ / (c₂ * (xbar - x))) * (-sdot * (deriv U xbar - deriv U x))) =
              ((4 / Real.sqrt Real.pi) / l₀ ^ 3) * Real.exp (-(((xbar - x) / l₀) ^ 2)) *
                (ν_b * l₀ / c₂) * (-sdot * (deriv U xbar - deriv U x)) := by
          field_simp [hdx, hc₂]
        rw [mul_add, hdamp]
  rw [hrewrite]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_cont 0 L

/-- For `ε₁m < ε₂m` and `U ∈ C^2(ℝ)`, the finite-domain traveling-wave residual
`peridynamicResidual` is continuous on `ℝ`. -/
theorem continuous_peridynamicResidual {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L : ℝ}
    (hε : ε₁m < ε₂m) {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) :
    Continuous (peridynamicResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L U) := by
  have hfun : peridynamicResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L U =
      fun x ↦ M₂ ^ 2 * deriv^[2] U x -
        (1 / E₂) * peridynamicTWForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b sdot L U x :=
    funext (peridynamicResidual_def E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L U)
  rw [hfun]
  have h2 : Continuous (deriv^[2] U) := (hU.iterate_deriv' 0 2).continuous
  have htw : Continuous (peridynamicTWForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b sdot L U) :=
    continuous_peridynamicTWForce hε (hU.of_le (by norm_num))
  exact (h2.const_mul (M₂ ^ 2)).sub (htw.const_mul (1 / E₂))

/-- The continuous $L^2$ residual on `[a, b]` is nonnegative whenever `a ≤ b`. -/
theorem peridynamicTotalResidual_nonneg
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b : ℝ} (hab : a ≤ b) (U : ℝ → ℝ) :
    0 ≤ peridynamicTotalResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b U := by
  rw [peridynamicTotalResidual_def]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

/-- For `a ≤ b` and a residual continuous on `[a, b]`, the continuous $L^2$ residual on `a..b`
vanishes if and only if the pointwise residual vanishes throughout the open interior `(a, b)`. -/
theorem peridynamicTotalResidual_eq_zero_iff
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b : ℝ} {U : ℝ → ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn (peridynamicResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L U) (Icc a b)) :
    peridynamicTotalResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b U = 0 ↔
      ∀ x ∈ Ioo a b, peridynamicResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L U x = 0 := by
  constructor
  · intro hzero x hx
    have hlt : a < b := hx.1.trans hx.2
    by_contra hx0
    have hpos :
        0 < peridynamicTotalResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b U := by
      rw [peridynamicTotalResidual_def]
      exact intervalIntegral.integral_pos hlt (hcont.pow 2) (fun _ _ ↦ sq_nonneg _)
        ⟨x, Ioo_subset_Icc_self hx, sq_pos_iff.mpr hx0⟩
    linarith
  · intro hvanish
    rw [peridynamicTotalResidual_def, intervalIntegral.integral_of_le hab,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [hvanish x hx]
    ring

/-- For a nondegenerate interval `a < b` and a residual continuous on `[a, b]`, the continuous
$L^2$ residual on `a..b` vanishes if and only if the pointwise residual vanishes everywhere on
the closed interval `[a, b]`. -/
theorem peridynamicTotalResidual_eq_zero_iff_Icc
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b : ℝ} {U : ℝ → ℝ}
    (hab : a < b)
    (hcont : ContinuousOn (peridynamicResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L U) (Icc a b)) :
    peridynamicTotalResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b U = 0 ↔
      ∀ x ∈ Icc a b, peridynamicResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L U x = 0 := by
  constructor
  · intro hzero x hx
    by_contra hx0
    have hpos :
        0 < peridynamicTotalResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b U := by
      rw [peridynamicTotalResidual_def]
      exact intervalIntegral.integral_pos hab (hcont.pow 2) (fun _ _ ↦ sq_nonneg _)
        ⟨x, hx, sq_pos_iff.mpr hx0⟩
    linarith
  · intro hvanish
    exact (peridynamicTotalResidual_eq_zero_iff hab.le hcont).mpr
      fun x hx ↦ hvanish x (Ioo_subset_Icc_self hx)

/-- For `ε₁m < ε₂m`, `a ≤ b`, and `U ∈ C^2(ℝ)`, the continuous $L^2$ residual on `a..b` vanishes
if and only if the pointwise residual vanishes on `(a, b)`. -/
theorem peridynamicTotalResidual_eq_zero_iff_of_contDiff
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b : ℝ} {U : ℝ → ℝ}
    (hε : ε₁m < ε₂m) (hab : a ≤ b) (hU : ContDiff ℝ 2 U) :
    peridynamicTotalResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L a b U = 0 ↔
      ∀ x ∈ Ioo a b, peridynamicResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot L U x = 0 :=
  peridynamicTotalResidual_eq_zero_iff hab
    (continuous_peridynamicResidual hε hU).continuousOn

/-- The discrete peridynamic least-squares residual is nonnegative whenever `0 ≤ dx`. -/
theorem peridynamicDiscreteResidual_nonneg
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot dx : ℝ}
    (hdx : 0 ≤ dx) (aIdx bIdx N : ℕ) (Uvals : ℕ → ℝ) :
    0 ≤ peridynamicDiscreteResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot dx aIdx bIdx N Uvals := by
  rw [peridynamicDiscreteResidual_def]
  exact mul_nonneg hdx (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For strictly positive grid spacing `0 < dx`, the discrete peridynamic residual vanishes if and
only if the discrete residual vanishes at every interior index `j ∈ Finset.Ico aIdx bIdx`. -/
theorem peridynamicDiscreteResidual_eq_zero_iff
    {E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot dx : ℝ}
    (hdx : 0 < dx) (aIdx bIdx N : ℕ) (Uvals : ℕ → ℝ) :
    peridynamicDiscreteResidual E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b M₂ sdot dx aIdx bIdx N Uvals = 0 ↔
      ∀ j ∈ Finset.Ico aIdx bIdx,
        M₂ ^ 2 * ((Uvals (j + 1) - 2 * Uvals j + Uvals (j - 1)) / dx ^ 2) -
          (dx / E₂) * ∑ i ∈ Finset.range (N + 1),
            peridynamicBondForce E₁ E₂ ε₁m ε₂m c₂ l₀ ν_b (Uvals i - Uvals j)
              (-sdot * (((Uvals (i + 1) - Uvals (i - 1)) / (2 * dx)) -
                ((Uvals (j + 1) - Uvals (j - 1)) / (2 * dx))))
              (((i : ℝ) - j) * dx) = 0 := by
  rw [peridynamicDiscreteResidual_def, mul_eq_zero, or_iff_right hdx.ne']
  exact Finset.sum_sq_eq_zero_iff (Finset.Ico aIdx bIdx) _

end Papers.arxiv_2111_11648
