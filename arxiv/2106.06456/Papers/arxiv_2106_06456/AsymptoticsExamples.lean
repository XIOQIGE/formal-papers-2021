module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Souma Mazumdar, Premashis Kumar, and Gautam
Gangopadhyay, "Limit Cycle Analysis of 3-D Nonlinear systems", arXiv:2106.06456 (v1),
https://arxiv.org/abs/2106.06456. Original paper copyright (c) 2021 Souma Mazumdar, Premashis
Kumar, and Gautam Gangopadhyay, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of the
license, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_06456.LambdaOmegaManifold
public import Papers.arxiv_2106_06456.LienardManifold

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotic Angular Velocity, Radial Oscillations, and the Van der Pol Example

This module formalizes Subsections 3.1, 3.2, and 3.3 together with the concluding synthesis
(Section 4, Equations (43)–(52)) of Souma Mazumdar, Premashis Kumar, and Gautam Gangopadhyay,
*Limit Cycle Analysis of 3-D Nonlinear systems*, `arXiv:2106.06456v1`:

1. **Subsection 3.1 — Asymptotic amplitude, angular velocity, and rotation period**:
   $2\pi$-periodicity of `Papers.arxiv_2106_06456.reducedAngularVel`, phase-averaged angular
   velocity `Papers.arxiv_2106_06456.meanAngularVelAtRadius` with double-angle and fourth-harmonic
   integral decompositions and exact closed form $1 - \bar{R}^2 / (2 D)$ away from the origin,
   asymptotic angular velocity `Papers.arxiv_2106_06456.asymptoticAngularVel` evaluated at
   `Papers.arxiv_2106_06456.modifiedLimitCycleRadius`, strict bounds $0 < \dot{\bar{\theta}} < 1$,
   asymptotic rotation period `Papers.arxiv_2106_06456.asymptoticRotationPeriod` exceeding $2\pi$,
   the period-to-phase averaging identity for $2\pi$-periodic observables, and fast-relaxation
   decoupling limits as $\lambda \to +\infty$.
2. **Subsection 3.2 — Radial oscillations per full limit-cycle rotation**:
   minimal positive period $\pi / 2$ of `Papers.arxiv_2106_06456.reducedRadialVel` away from the
   origin and the exact count $(2\pi) / (\pi / 2) = 4$ of radial oscillation cycles per $2\pi$
   angular revolution.
3. **Subsection 3.3 — Van der Pol oscillator example and parameter benchmarks**:
   polar coordinate differential equation equivalence for `Dynamics.vanDerPolField`, genuine polar
   radial velocity `Papers.arxiv_2106_06456.vanDerPolRadialVel` and its closed form
   $-\mu r^3 \cos^2\theta \sin^2\theta + \mu r \sin^2\theta$, phase-averaged radial velocity
   `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel` with integral decompositions and closed form
   $\frac{\mu \bar{r}}{2}(1 - \bar{r}^2 / 4)$, unique positive radial equilibrium $\bar{r} = 2$
   identifying $\gamma = 4$, radial sign stability across $\bar{r} = 2$, modified limit-cycle
   radius and asymptotic angular velocity formulas at $\gamma = 4$, second-decimal-place proximity
   bound $2 < R'_0(4, \lambda) < 2 + 4 / 100$ for $\lambda > 0$, benchmark uncoupled radii at
   $\gamma \in \{4, 9, 16, 25\}$, and strict monotone decrease of $R'_0(\gamma, \lambda)$ with
   respect to $\lambda$ on $[2 - 2\gamma, \infty)$ (hence on $[0, \infty)$ at $\gamma = 4$).
4. **Section 4 — Joint intended-domain synthesis**:
   `Papers.arxiv_2106_06456.coupledVanDerPol_intended_domain_synthesis`, uniting the Liénard
   Burton--Graef criterion, origin Lyapunov instability, quadratic Liénard and
   $\lambda\text{--}\omega$ limit-cycle manifold tangencies, modified limit-cycle radius bounds,
   asymptotic angular velocity and period bounds, and minimal $\pi / 2$ radial oscillation
   periodicity on the concrete system $\mu = 1, \gamma = 4, \lambda = 1$.

## Main declarations

- `Papers.arxiv_2106_06456.periodic_reducedAngularVel`,
  `Papers.arxiv_2106_06456.meanAngularVelAtRadius`,
  `Papers.arxiv_2106_06456.meanAngularVelAtRadius_eq_integral_decomp`,
  `Papers.arxiv_2106_06456.meanAngularVelAtRadius_eq_four_theta_integral_decomp`,
  `Papers.arxiv_2106_06456.meanAngularVelAtRadius_eq`: $2\pi$-periodicity and phase average of the
  reduced angular velocity (Equation (43)).
- `Papers.arxiv_2106_06456.asymptoticAngularVel`,
  `Papers.arxiv_2106_06456.asymptoticAngularVel_eq_nested`,
  `Papers.arxiv_2106_06456.asymptoticAngularVel_eq`,
  `Papers.arxiv_2106_06456.asymptoticAngularVel_lt_one`,
  `Papers.arxiv_2106_06456.asymptoticAngularVel_pos`,
  `Papers.arxiv_2106_06456.asymptoticAngularVel_mem_Ioo_of_pos`,
  `Papers.arxiv_2106_06456.tendsto_asymptoticAngularVel_atTop`: asymptotic angular velocity on the
  modified limit cycle, strict positivity and sub-unit slowdown, and $\lambda \to +\infty$
  decoupling limit (Equation (44)).
- `Papers.arxiv_2106_06456.asymptoticRotationPeriod`,
  `Papers.arxiv_2106_06456.asymptoticRotationPeriod_eq`,
  `Papers.arxiv_2106_06456.asymptoticRotationPeriod_pos`,
  `Papers.arxiv_2106_06456.two_pi_lt_asymptoticRotationPeriod`,
  `Papers.arxiv_2106_06456.periodAverage_asymptoticRotationPeriod_eq_phaseAverage`,
  `Papers.arxiv_2106_06456.tendsto_asymptoticRotationPeriod_atTop`: asymptotic rotation period
  $T = 2\pi / \dot{\bar{\theta}}$, period elongation $2\pi < T$, period-to-phase averaging bridge,
  and $\lambda \to +\infty$ limit (Equation (45)).
- `Papers.arxiv_2106_06456.not_periodic_reducedRadialVel_of_lt`,
  `Papers.arxiv_2106_06456.radialOscillations_per_full_cycle`: minimal positive period $\pi / 2$
  of `Papers.arxiv_2106_06456.reducedRadialVel` for $R \ne 0$ and four radial oscillations per
  $2\pi$ cycle (Equation (46)).
- `Papers.arxiv_2106_06456.hasDerivAt_polarCoord_vanDerPolField_iff`,
  `Papers.arxiv_2106_06456.hasDerivAt_polarCoord_vanDerPolField_vel_iff`,
  `Papers.arxiv_2106_06456.vanDerPolRadialVel`, `Papers.arxiv_2106_06456.vanDerPolRadialVel_eq`,
  `Papers.arxiv_2106_06456.periodic_vanDerPolRadialVel`,
  `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel`,
  `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_eq_integral_decomp`,
  `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_eq_harmonic_integral_decomp`,
  `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_eq`,
  `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_pos_eq_zero_iff`,
  `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_pos_iff`,
  `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_neg_iff`: polar Van der Pol equations, radial
  velocity reduction, phase-averaged radial drift, and unique positive limit-cycle amplitude
  $\bar{r} = 2$ (Equations (47)–(50)).
- `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius_four`,
  `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius_eq_two_iff`,
  `Papers.arxiv_2106_06456.modifiedLimitCycleRadius_four_eq`,
  `Papers.arxiv_2106_06456.modifiedLimitCycleRadius_four_bounds`,
  `Papers.arxiv_2106_06456.asymptoticAngularVel_four_eq`,
  `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius_benchmarks`,
  `Papers.arxiv_2106_06456.strictAntiOn_modifiedLimitCycleRadius`,
  `Papers.arxiv_2106_06456.strictAntiOn_modifiedLimitCycleRadius_four`,
  `Papers.arxiv_2106_06456.strictAntiOn_modifiedLimitCycleRadius_four_Ioi`: coupled Van der Pol
  specialization at $\gamma = 4$, second-decimal-place proximity bound, benchmark radii, and strict
  antotonicity in $\lambda$ (Equations (51)–(52) and Figures 2–3).
- `Papers.arxiv_2106_06456.coupledVanDerPol_zero_couplings_eq`,
  `Papers.arxiv_2106_06456.coupledVanDerPol_intended_domain_synthesis`: concrete three-dimensional
  Van der Pol specialization and joint synthesis across Sections 2–4.

## Source correspondence

`Limit_Cycle_Analysis_of_3-D_Nonlinear_Systems.tex`
(`arXiv:2106.06456v1`, lines 432–534, Equations (43)–(52)):
- Subsection 3.1 (`lines 432–466`):
  - Equation (43) (`lines 443–451`): `Papers.arxiv_2106_06456.periodic_reducedAngularVel`,
    `Papers.arxiv_2106_06456.meanAngularVelAtRadius`,
    `Papers.arxiv_2106_06456.meanAngularVelAtRadius_eq_integral_decomp`,
    `Papers.arxiv_2106_06456.meanAngularVelAtRadius_eq_four_theta_integral_decomp`,
    `Papers.arxiv_2106_06456.meanAngularVelAtRadius_eq`.
  - Equation (44) (`lines 452–458`): `Papers.arxiv_2106_06456.asymptoticAngularVel`,
    `Papers.arxiv_2106_06456.asymptoticAngularVel_eq_nested`,
    `Papers.arxiv_2106_06456.asymptoticAngularVel_eq`,
    `Papers.arxiv_2106_06456.asymptoticAngularVel_lt_one`,
    `Papers.arxiv_2106_06456.asymptoticAngularVel_pos`,
    `Papers.arxiv_2106_06456.asymptoticAngularVel_mem_Ioo_of_pos`,
    `Papers.arxiv_2106_06456.tendsto_asymptoticAngularVel_atTop`.
  - Equation (45) (`lines 459–466`): `Papers.arxiv_2106_06456.asymptoticRotationPeriod`,
    `Papers.arxiv_2106_06456.asymptoticRotationPeriod_eq`,
    `Papers.arxiv_2106_06456.asymptoticRotationPeriod_pos`,
    `Papers.arxiv_2106_06456.two_pi_lt_asymptoticRotationPeriod`,
    `Papers.arxiv_2106_06456.periodAverage_asymptoticRotationPeriod_eq_phaseAverage`,
    `Papers.arxiv_2106_06456.tendsto_asymptoticRotationPeriod_atTop`.
- Subsection 3.2 (`lines 467–473`, Equation (46)):
  `Papers.arxiv_2106_06456.not_periodic_reducedRadialVel_of_lt`,
  `Papers.arxiv_2106_06456.radialOscillations_per_full_cycle`.
- Subsection 3.3 (`lines 474–531`):
  - Equations (47)–(49) (``, `lines 479–497`):
    `Papers.arxiv_2106_06456.hasDerivAt_polarCoord_vanDerPolField_iff`,
    `Papers.arxiv_2106_06456.hasDerivAt_polarCoord_vanDerPolField_vel_iff`,
    `Papers.arxiv_2106_06456.vanDerPolRadialVel`,
    `Papers.arxiv_2106_06456.vanDerPolRadialVel_eq`.
  - Equation (50) and $R_0 = 2, \gamma = 4$ (`lines 498–506`):
    `Papers.arxiv_2106_06456.periodic_vanDerPolRadialVel`,
    `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel`,
    `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_eq_integral_decomp`,
    `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_eq_harmonic_integral_decomp`,
    `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_eq`,
    `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_pos_eq_zero_iff`,
    `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_pos_iff`,
    `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel_neg_iff`,
    `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius_four`,
    `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius_eq_two_iff`.
  - Equations (51)–(52) and Figures 2–3 (`lines 507–531`):
    `Papers.arxiv_2106_06456.modifiedLimitCycleRadius_four_eq`,
    `Papers.arxiv_2106_06456.modifiedLimitCycleRadius_four_bounds`,
    `Papers.arxiv_2106_06456.asymptoticAngularVel_four_eq`,
    `Papers.arxiv_2106_06456.uncoupledLimitCycleRadius_benchmarks`,
    `Papers.arxiv_2106_06456.strictAntiOn_modifiedLimitCycleRadius`,
    `Papers.arxiv_2106_06456.strictAntiOn_modifiedLimitCycleRadius_four`,
    `Papers.arxiv_2106_06456.strictAntiOn_modifiedLimitCycleRadius_four_Ioi`.
- Section 4 (`lines 532–534`): `Papers.arxiv_2106_06456.coupledVanDerPol_zero_couplings_eq`,
  `Papers.arxiv_2106_06456.coupledVanDerPol_intended_domain_synthesis`.

## Formalization Notes

None in Subsections 3.1–3.3 or Section 4 (Equations (43)–(52)).
-/

@[expose] public section

namespace Papers.arxiv_2106_06456

open Asymptotics Dynamics PaperLib.Dynamics Filter MeasureTheory Set Topology

/-! ### 1. Asymptotic Amplitude, Angular Velocity, and Rotation Period -/

section AsymptoticAngularVelocityAndPeriod

/-- The reduced polar angular velocity `reducedAngularVel γ lam R` is $2\pi$-periodic in the phase
angle $\theta$ for all parameters $\gamma, \lambda, R \in \mathbb{R}$. -/
theorem periodic_reducedAngularVel (γ lam R : ℝ) :
    Function.Periodic (reducedAngularVel γ lam R) (2 * Real.pi) := fun θ ↦ by
  rw [reducedAngularVel_def, reducedAngularVel_def, polarAngularVel_apply, polarAngularVel_apply,
    polarCoord_add_two_pi, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Mean angular velocity $\dot{\bar{\theta}}$ at radius $\bar{R}$, defined as the $[0, 2\pi]$
phase average of `Papers.arxiv_2106_06456.reducedAngularVel` (totalized to $0$ at $\bar{R} = 0$).
-/
noncomputable def meanAngularVelAtRadius (γ lam Rbar : ℝ) : ℝ :=
  phaseAverage (reducedAngularVel γ lam Rbar)

/-- Definitional unfolding of `Papers.arxiv_2106_06456.meanAngularVelAtRadius`. -/
theorem meanAngularVelAtRadius_def (γ lam Rbar : ℝ) :
    meanAngularVelAtRadius γ lam Rbar = phaseAverage (reducedAngularVel γ lam Rbar) := rfl

/-- At $\bar{R} = 0$, `Papers.arxiv_2106_06456.meanAngularVelAtRadius` vanishes due to the
totalized division in `Dynamics.polarAngularVel`. -/
@[simp]
theorem meanAngularVelAtRadius_zero (γ lam : ℝ) :
    meanAngularVelAtRadius γ lam 0 = 0 := by
  have hzero : reducedAngularVel γ lam 0 = fun _ ↦ 0 := by
    funext θ
    rw [reducedAngularVel_def, polarAngularVel_apply, div_zero]
  rw [meanAngularVelAtRadius_def, hzero, phaseAverage_zero]

/-- **Double-angle integral decomposition of `meanAngularVelAtRadius` away from the origin.** For
$\bar{R} \ne 0$, the $[0, 2\pi]$ phase average of `reducedAngularVel γ lam Rbar` expands into the
three harmonic integrals over $[0, 2\pi]$ of $1$, $\cos^2(2\theta)$, and
$\sin(2\theta)\cos(2\theta)$. -/
theorem meanAngularVelAtRadius_eq_integral_decomp (γ lam : ℝ) {Rbar : ℝ} (hRbar : Rbar ≠ 0) :
    meanAngularVelAtRadius γ lam Rbar =
      (2 * Real.pi)⁻¹ *
        ((∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) -
          Rbar ^ 2 / coupledDenom γ lam *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) ^ 2) +
          Rbar ^ 2 / 2 * ((lam + 2 * γ) / coupledDenom γ lam) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * θ) * Real.cos (2 * θ))) := by
  have hfun : reducedAngularVel γ lam Rbar = fun θ : ℝ ↦
      ((1 : ℝ) - Rbar ^ 2 / coupledDenom γ lam * Real.cos (2 * θ) ^ 2) +
        (Rbar ^ 2 / 2 * ((lam + 2 * γ) / coupledDenom γ lam)) *
          (Real.sin (2 * θ) * Real.cos (2 * θ)) := by
    funext θ
    rw [reducedAngularVel_eq_two_theta γ lam hRbar θ]
    ring
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hint_cos2 :
      IntervalIntegrable (fun θ : ℝ ↦ Real.cos (2 * θ) ^ 2) volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  have hint_sincos :
      IntervalIntegrable (fun θ : ℝ ↦ Real.sin (2 * θ) * Real.cos (2 * θ))
        volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [meanAngularVelAtRadius_def, phaseAverage_def, hfun,
    intervalIntegral.integral_add (hint1.sub (hint_cos2.const_mul _)) (hint_sincos.const_mul _),
    intervalIntegral.integral_sub hint1 (hint_cos2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Fourth-harmonic integral reduction of `meanAngularVelAtRadius` away from the origin.** For
$\bar{R} \ne 0$, rewriting $\cos^2(2\theta) = (1 + \cos(4\theta)) / 2$ and
$\sin(2\theta)\cos(2\theta) = \sin(4\theta) / 2$ expresses `meanAngularVelAtRadius` in terms of the
$[0, 2\pi]$ integrals of $1$, $1 + \cos(4\theta)$, and $\sin(4\theta)$. -/
theorem meanAngularVelAtRadius_eq_four_theta_integral_decomp (γ lam : ℝ)
    {Rbar : ℝ} (hRbar : Rbar ≠ 0) :
    meanAngularVelAtRadius γ lam Rbar =
      (2 * Real.pi)⁻¹ *
        ((∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) -
          Rbar ^ 2 / (2 * coupledDenom γ lam) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), 1 + Real.cos (4 * θ)) +
          Rbar ^ 2 / 4 * ((lam + 2 * γ) / coupledDenom γ lam) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (4 * θ))) := by
  have hcos : (fun θ : ℝ ↦ Real.cos (2 * θ) ^ 2) =
      fun θ : ℝ ↦ (1 / 2 : ℝ) * (1 + Real.cos (4 * θ)) := by
    funext θ
    have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    linarith
  have hsin : (fun θ : ℝ ↦ Real.sin (2 * θ) * Real.cos (2 * θ)) =
      fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.sin (4 * θ) := by
    funext θ
    have h4 : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul]
    linarith
  rw [meanAngularVelAtRadius_eq_integral_decomp γ lam hRbar, hcos, hsin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- **Closed-form evaluation of `meanAngularVelAtRadius` away from the origin.** For $\bar{R} \ne
0$, `meanAngularVelAtRadius γ lam Rbar = 1 - Rbar ^ 2 / (2 * coupledDenom γ lam)`. -/
theorem meanAngularVelAtRadius_eq (γ lam : ℝ) {Rbar : ℝ} (hRbar : Rbar ≠ 0) :
    meanAngularVelAtRadius γ lam Rbar = 1 - Rbar ^ 2 / (2 * coupledDenom γ lam) := by
  have hfun : reducedAngularVel γ lam Rbar = fun θ : ℝ ↦
      ((1 : ℝ) - (Rbar ^ 2 / coupledDenom γ lam) * Real.cos (((2 : ℤ) : ℝ) * θ) ^ 2) +
        (Rbar ^ 2 / 2 * ((lam + 2 * γ) / coupledDenom γ lam)) *
          (Real.sin (((2 : ℤ) : ℝ) * θ) * Real.cos (((2 : ℤ) : ℝ) * θ)) := by
    funext θ
    push_cast
    rw [reducedAngularVel_eq_two_theta γ lam hRbar θ]
    ring
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hint_cos2 : IntervalIntegrable
      (fun θ : ℝ ↦ (Rbar ^ 2 / coupledDenom γ lam) * Real.cos (((2 : ℤ) : ℝ) * θ) ^ 2)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable
      _ _
  have hint_sincos : IntervalIntegrable
      (fun θ : ℝ ↦ (Rbar ^ 2 / 2 * ((lam + 2 * γ) / coupledDenom γ lam)) *
        (Real.sin (((2 : ℤ) : ℝ) * θ) * Real.cos (((2 : ℤ) : ℝ) * θ)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [meanAngularVelAtRadius_def, hfun, phaseAverage_add (hint1.sub hint_cos2) hint_sincos,
    phaseAverage_sub hint1 hint_cos2, phaseAverage_const, phaseAverage_smul, phaseAverage_smul,
    phaseAverage_sq_cos_int_mul (by decide : (2 : ℤ) ≠ 0), phaseAverage_sin_mul_cos_int_mul 2]
  ring

/-- Asymptotic angular velocity $\dot{\bar{\theta}}$ of the reduced 3-D system on the limit-cycle
manifold, defined as `Papers.arxiv_2106_06456.meanAngularVelAtRadius` evaluated at the modified
limit-cycle radius `Papers.arxiv_2106_06456.modifiedLimitCycleRadius`. -/
noncomputable def asymptoticAngularVel (γ lam : ℝ) : ℝ :=
  meanAngularVelAtRadius γ lam (modifiedLimitCycleRadius γ lam)

/-- Definitional unfolding of `Papers.arxiv_2106_06456.asymptoticAngularVel`. -/
theorem asymptoticAngularVel_def (γ lam : ℝ) :
    asymptoticAngularVel γ lam =
      meanAngularVelAtRadius γ lam (modifiedLimitCycleRadius γ lam) := rfl

/-- Nested-fraction form of `Papers.arxiv_2106_06456.asymptoticAngularVel` for $\gamma > 0$,
substituting $R_0^{\prime 2} = \gamma / (1 - (\lambda + 2\gamma) / (4 D))$ into
`Papers.arxiv_2106_06456.meanAngularVelAtRadius_eq`. -/
theorem asymptoticAngularVel_eq_nested {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    asymptoticAngularVel γ lam =
      1 - (γ / (1 - (lam + 2 * γ) / (4 * coupledDenom γ lam))) /
        (2 * coupledDenom γ lam) := by
  rw [asymptoticAngularVel_def,
    meanAngularVelAtRadius_eq γ lam (modifiedLimitCycleRadius_pos hγ lam).ne',
    sq_modifiedLimitCycleRadius hγ.le lam]

/-- Simplified rational form of `Papers.arxiv_2106_06456.asymptoticAngularVel` for $\gamma > 0$:
$\dot{\bar{\theta}} = 1 - \frac{2\gamma}{4 D - (\lambda + 2\gamma)}$. -/
theorem asymptoticAngularVel_eq {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    asymptoticAngularVel γ lam =
      1 - 2 * γ / (4 * coupledDenom γ lam - (lam + 2 * γ)) := by
  have hD : coupledDenom γ lam ≠ 0 := coupledDenom_ne_zero γ lam
  have hsub : 4 * coupledDenom γ lam - (lam + 2 * γ) ≠ 0 :=
    (four_mul_coupledDenom_sub_pos γ lam).ne'
  have hshift : 1 - (lam + 2 * γ) / (4 * coupledDenom γ lam) ≠ 0 :=
    (one_sub_radius_shift_pos γ lam).ne'
  rw [asymptoticAngularVel_eq_nested hγ lam]
  field_simp [hD, hsub, hshift]
  ring

/-- For $\gamma > 0$, coupling to the third direction strictly decreases the asymptotic angular
velocity below the uncoupled unit angular speed: `asymptoticAngularVel γ lam < 1`. -/
theorem asymptoticAngularVel_lt_one {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    asymptoticAngularVel γ lam < 1 := by
  rw [asymptoticAngularVel_eq hγ lam]
  have hpos : 0 < 2 * γ / (4 * coupledDenom γ lam - (lam + 2 * γ)) :=
    div_pos (mul_pos zero_lt_two hγ) (four_mul_coupledDenom_sub_pos γ lam)
  linarith

/-- For $\gamma > 0$ and $\lambda \ge 0$, the asymptotic angular velocity `asymptoticAngularVel γ
lam` is strictly positive. -/
theorem asymptoticAngularVel_pos {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) :
    0 < asymptoticAngularVel γ lam := by
  have hden : 0 < 4 * coupledDenom γ lam - (lam + 2 * γ) :=
    four_mul_coupledDenom_sub_pos γ lam
  have hnum : 0 < 4 * coupledDenom γ lam - (lam + 2 * γ) - 2 * γ := by
    rw [coupledDenom_eq_sq_add_four]
    nlinarith [sq_nonneg (2 * lam - 1 / 4), sq_nonneg (4 * γ - 1 / 2), mul_nonneg hlam hγ.le]
  rw [asymptoticAngularVel_eq hγ lam]
  have hrew : 1 - 2 * γ / (4 * coupledDenom γ lam - (lam + 2 * γ)) =
      (4 * coupledDenom γ lam - (lam + 2 * γ) - 2 * γ) /
        (4 * coupledDenom γ lam - (lam + 2 * γ)) := by
    field_simp [hden.ne']
  rw [hrew]
  exact div_pos hnum hden

/-- In the stable-coupling regime $\gamma > 0$ and $\lambda > 0$, `asymptoticAngularVel γ lam` lies
strictly in the open interval $(0, 1)$. -/
theorem asymptoticAngularVel_mem_Ioo_of_pos {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    asymptoticAngularVel γ lam ∈ Ioo 0 1 :=
  ⟨asymptoticAngularVel_pos hγ hlam.le, asymptoticAngularVel_lt_one hγ lam⟩

/-- **Fast-relaxation decoupling limit of `asymptoticAngularVel`:** for $\gamma > 0$,
`asymptoticAngularVel γ lam` converges to the uncoupled unit angular velocity $1$ as
$\lambda \to +\infty$. -/
theorem tendsto_asymptoticAngularVel_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (asymptoticAngularVel γ) atTop (𝓝 1) := by
  have hlin : Tendsto (fun lam : ℝ ↦ lam + 2 * γ) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hden : Tendsto (fun lam : ℝ ↦ 4 * coupledDenom γ lam - (lam + 2 * γ)) atTop atTop := by
    refine tendsto_atTop_mono (fun lam ↦ ?_) hlin
    rw [coupledDenom_eq_sq_add_four]
    nlinarith [sq_nonneg (2 * (lam + 2 * γ) - 1 / 2)]
  have hdiv : Tendsto (fun lam : ℝ ↦ 2 * γ / (4 * coupledDenom γ lam - (lam + 2 * γ)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsub : Tendsto (fun lam : ℝ ↦ 1 - 2 * γ / (4 * coupledDenom γ lam - (lam + 2 * γ)))
      atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  exact hsub.congr fun lam ↦ (asymptoticAngularVel_eq hγ lam).symm

/-- Asymptotic time period $T = 2\pi / \dot{\bar{\theta}}$ for one complete rotation around the
modified limit cycle. -/
noncomputable def asymptoticRotationPeriod (γ lam : ℝ) : ℝ :=
  2 * Real.pi / asymptoticAngularVel γ lam

/-- Definitional unfolding of `Papers.arxiv_2106_06456.asymptoticRotationPeriod`. -/
theorem asymptoticRotationPeriod_def (γ lam : ℝ) :
    asymptoticRotationPeriod γ lam = 2 * Real.pi / asymptoticAngularVel γ lam := rfl

/-- Explicit rational formula for `Papers.arxiv_2106_06456.asymptoticRotationPeriod` when
$\gamma > 0$: $T = \frac{2\pi}{1 - 2\gamma / (4 D - (\lambda + 2\gamma))}$. -/
theorem asymptoticRotationPeriod_eq {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    asymptoticRotationPeriod γ lam =
      2 * Real.pi / (1 - 2 * γ / (4 * coupledDenom γ lam - (lam + 2 * γ))) := by
  rw [asymptoticRotationPeriod_def, asymptoticAngularVel_eq hγ lam]

/-- For $\gamma > 0$ and $\lambda \ge 0$, `asymptoticRotationPeriod γ lam` is strictly positive. -/
theorem asymptoticRotationPeriod_pos {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) :
    0 < asymptoticRotationPeriod γ lam :=
  div_pos Real.two_pi_pos (asymptoticAngularVel_pos hγ hlam)

/-- For $\gamma > 0$ and $\lambda \ge 0$, stable 3-D coupling strictly elongates the rotation
period beyond the uncoupled period $2\pi$: $2\pi < \mathrm{asymptoticRotationPeriod}(\gamma,
\lambda)$. -/
theorem two_pi_lt_asymptoticRotationPeriod {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) :
    2 * Real.pi < asymptoticRotationPeriod γ lam := by
  rw [asymptoticRotationPeriod_def, lt_div_iff₀ (asymptoticAngularVel_pos hγ hlam)]
  nlinarith [Real.two_pi_pos, asymptoticAngularVel_lt_one hγ lam]

/-- **Period-to-phase averaging bridge along uniform asymptotic phase rotation.** For $\gamma > 0$,
$\lambda \ge 0$, any $2\pi$-periodic observable $g : \mathbb{R} \to \mathbb{R}$, and any initial
phase $\psi \in \mathbb{R}$, the time average of $t \mapsto g(\dot{\bar{\theta}} t + \psi)$ over
one asymptotic rotation period $T = \mathrm{asymptoticRotationPeriod}(\gamma, \lambda)$ equals
`phaseAverage g`. -/
theorem periodAverage_asymptoticRotationPeriod_eq_phaseAverage {γ lam : ℝ} {g : ℝ → ℝ}
    (hg : Function.Periodic g (2 * Real.pi)) (hγ : 0 < γ) (hlam : 0 ≤ lam) (ψ : ℝ) :
    periodAverage (asymptoticRotationPeriod γ lam)
        (fun t ↦ g (asymptoticAngularVel γ lam * t + ψ)) =
      phaseAverage g :=
  hg.periodAverage_comp_mul_add_eq_phaseAverage (asymptoticAngularVel_pos hγ hlam)
    (asymptoticRotationPeriod_def γ lam) ψ

/-- **Fast-relaxation decoupling limit of `asymptoticRotationPeriod`:** for $\gamma > 0$,
`asymptoticRotationPeriod γ lam` converges to the uncoupled period $2\pi$ as
$\lambda \to +\infty$. -/
theorem tendsto_asymptoticRotationPeriod_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (asymptoticRotationPeriod γ) atTop (𝓝 (2 * Real.pi)) := by
  have hdiv : Tendsto (fun lam : ℝ ↦ 2 * Real.pi / asymptoticAngularVel γ lam)
      atTop (𝓝 (2 * Real.pi)) := by
    simpa only [Pi.div_def, div_one] using
      tendsto_const_nhds.div (tendsto_asymptoticAngularVel_atTop hγ) one_ne_zero
  exact hdiv.congr fun _ ↦ rfl

end AsymptoticAngularVelocityAndPeriod

/-! ### 2. Total Number of Radial Oscillations in One Full Cycle -/

section RadialOscillationCount

/-- **Minimal positive period $\pi / 2$ of `reducedRadialVel` away from the origin.** Whenever
$R \ne 0$, no positive angle $p \in (0, \pi / 2)$ is a period of `reducedRadialVel γ lam R`. -/
theorem not_periodic_reducedRadialVel_of_lt (γ lam : ℝ) {R p : ℝ}
    (hR : R ≠ 0) (hp0 : 0 < p) (hp : p < Real.pi / 2) :
    ¬ Function.Periodic (reducedRadialVel γ lam R) p := by
  rw [reducedRadialVel_eq_quadHarmonic]
  refine not_periodic_quadHarmonic_of_lt (Or.inl ?_) hp0 hp
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hR))
    (mul_ne_zero two_ne_zero (coupledDenom_ne_zero γ lam))

/-- **Four radial oscillations per complete $2\pi$ cycle.** The ratio of the full angular cycle
$2\pi$ to the minimal radial-velocity period $\pi / 2$ equals $4$, and `reducedRadialVel γ lam R`
repeats identically across all four quarter-turn sub-cycles $\theta + j (\pi / 2)$ ($j \in
\mathrm{Fin}\,4$). -/
theorem radialOscillations_per_full_cycle (γ lam R : ℝ) :
    (2 * Real.pi) / (Real.pi / 2) = (4 : ℝ) ∧
      ∀ j : Fin 4, ∀ θ : ℝ,
        reducedRadialVel γ lam R (θ + (j : ℝ) * (Real.pi / 2)) =
          reducedRadialVel γ lam R θ := by
  refine ⟨?_, fun j θ ↦ (periodic_reducedRadialVel γ lam R).nat_mul j.val θ⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

end RadialOscillationCount

/-! ### 3. Van der Pol Oscillator Example and Parameter Benchmarks -/

section VanDerPolExampleAndBenchmarks

/-- **Polar coordinate ODE characterization for the planar Van der Pol oscillator.** For
differentiable radius and phase profiles $(r, \theta)$ with derivatives $(r', \theta')$ at $t$, the
planar curve $s \mapsto (r(s)\cos\theta(s), r(s)\sin\theta(s))$ has tangent vector
`vanDerPolField μ (polarCoord (r t) (θ t))` at $t$ if and only if $(r', \theta')$ satisfies the
coupled polar Van der Pol system
$\dot{r}\cos\theta - r\sin\theta\dot{\theta} = r\sin\theta$ and
$\dot{r}\sin\theta + r\cos\theta\dot{\theta} = -\mu(r^2\cos^2\theta - 1)r\sin\theta - r\cos\theta$.
-/
theorem hasDerivAt_polarCoord_vanDerPolField_iff (μ : ℝ) {r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ polarCoord (r s) (θ s))
        (vanDerPolField μ (polarCoord (r t) (θ t))) t ↔
      r' * Real.cos (θ t) - r t * Real.sin (θ t) * θ' = r t * Real.sin (θ t) ∧
        r' * Real.sin (θ t) + r t * Real.cos (θ t) * θ' =
          -μ * (r t ^ 2 * Real.cos (θ t) ^ 2 - 1) * r t * Real.sin (θ t) -
            r t * Real.cos (θ t) := by
  have hpol := hasDerivAt_polarCoord hr hθ
  constructor
  · intro hv
    have heq := hpol.unique hv
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    rw [vanDerPolField_apply, polarCoord_fst, polarCoord_snd] at hfst hsnd
    exact ⟨by linear_combination hfst, by linear_combination hsnd⟩
  · rintro ⟨hfst, hsnd⟩
    have hv :
        (r' * Real.cos (θ t) - r t * θ' * Real.sin (θ t),
          r' * Real.sin (θ t) + r t * θ' * Real.cos (θ t)) =
        vanDerPolField μ (polarCoord (r t) (θ t)) := by
      rw [vanDerPolField_apply, polarCoord_fst, polarCoord_snd]
      ext
      · dsimp; linear_combination hfst
      · dsimp; linear_combination hsnd
    rwa [hv] at hpol

/-- Polar radial velocity $\dot{r}(\theta)$ of `Dynamics.vanDerPolField` at `(polarCoord r θ)`,
defined via `Dynamics.polarRadialVel`. -/
noncomputable def vanDerPolRadialVel (μ r θ : ℝ) : ℝ :=
  polarRadialVel θ (vanDerPolField μ (polarCoord r θ))

/-- Definitional unfolding of `Papers.arxiv_2106_06456.vanDerPolRadialVel`. -/
theorem vanDerPolRadialVel_def (μ r θ : ℝ) :
    vanDerPolRadialVel μ r θ = polarRadialVel θ (vanDerPolField μ (polarCoord r θ)) := rfl

/-- Exact trigonometric formula for the polar radial velocity of the Van der Pol oscillator:
$\dot{r} = -\mu r^3 \cos^2\theta \sin^2\theta + \mu r \sin^2\theta$. -/
@[simp, grind =]
theorem vanDerPolRadialVel_eq (μ r θ : ℝ) :
    vanDerPolRadialVel μ r θ =
      -μ * r ^ 3 * Real.cos θ ^ 2 * Real.sin θ ^ 2 + μ * r * Real.sin θ ^ 2 := by
  rw [vanDerPolRadialVel_def, polarRadialVel_apply, vanDerPolField_apply, polarCoord_fst,
    polarCoord_snd]
  ring

/-- Resolved polar velocity ODE equivalence for `Dynamics.vanDerPolField` away from the origin
($r(t) \ne 0$). -/
theorem hasDerivAt_polarCoord_vanDerPolField_vel_iff (μ : ℝ) {r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hr0 : r t ≠ 0) :
    HasDerivAt (fun s ↦ polarCoord (r s) (θ s))
        (vanDerPolField μ (polarCoord (r t) (θ t))) t ↔
      r' = vanDerPolRadialVel μ (r t) (θ t) ∧
        θ' = polarAngularVel (r t) (θ t) (vanDerPolField μ (polarCoord (r t) (θ t))) := by
  rw [vanDerPolRadialVel_def]
  exact hasDerivAt_polarCoord_iff hr hθ hr0

/-- `Papers.arxiv_2106_06456.vanDerPolRadialVel` is $2\pi$-periodic in the polar angle $\theta$.
-/
theorem periodic_vanDerPolRadialVel (μ r : ℝ) :
    Function.Periodic (vanDerPolRadialVel μ r) (2 * Real.pi) := fun θ ↦ by
  simp only [vanDerPolRadialVel_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Mean radial velocity $\dot{\bar{r}}$ of the Van der Pol oscillator at radius $\bar{r}$, defined
as the $[0, 2\pi]$ phase average of `Papers.arxiv_2106_06456.vanDerPolRadialVel`. -/
noncomputable def vanDerPolMeanRadialVel (μ rbar : ℝ) : ℝ :=
  phaseAverage (vanDerPolRadialVel μ rbar)

/-- Definitional unfolding of `Papers.arxiv_2106_06456.vanDerPolMeanRadialVel`. -/
theorem vanDerPolMeanRadialVel_def (μ rbar : ℝ) :
    vanDerPolMeanRadialVel μ rbar = phaseAverage (vanDerPolRadialVel μ rbar) := rfl

/-- **Integral decomposition of `vanDerPolMeanRadialVel` over $[0, 2\pi]$.** Expresses
$\dot{\bar{r}}$ as $(2\pi)^{-1}$ times the linear combination of
$\int_0^{2\pi} \cos^2\theta \sin^2\theta\,d\theta$ and $\int_0^{2\pi} \sin^2\theta\,d\theta$. -/
theorem vanDerPolMeanRadialVel_eq_integral_decomp (μ rbar : ℝ) :
    vanDerPolMeanRadialVel μ rbar =
      (2 * Real.pi)⁻¹ *
        (-μ * rbar ^ 3 *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 * Real.sin θ ^ 2) +
          μ * rbar * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2)) := by
  have hfun : vanDerPolRadialVel μ rbar = fun θ : ℝ ↦
      (-μ * rbar ^ 3) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) +
        (μ * rbar) * Real.sin θ ^ 2 := by
    funext θ
    rw [vanDerPolRadialVel_eq]
    ring
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2)
      volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.pow 2).intervalIntegrable _ _
  rw [vanDerPolMeanRadialVel_def, phaseAverage_def, hfun,
    intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Harmonic-reduction integral form of `vanDerPolMeanRadialVel` over $[0, 2\pi]$.** Rewriting
$\cos^2\theta \sin^2\theta = (1 - \cos(4\theta)) / 8$ and $\sin^2\theta = (1 - \cos(2\theta)) / 2$
expresses $\dot{\bar{r}}$ in terms of the $[0, 2\pi]$ integrals of $1 - \cos(4\theta)$ and
$1 - \cos(2\theta)$. -/
theorem vanDerPolMeanRadialVel_eq_harmonic_integral_decomp (μ rbar : ℝ) :
    vanDerPolMeanRadialVel μ rbar =
      (2 * Real.pi)⁻¹ *
        (-μ * rbar ^ 3 / 8 *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), 1 - Real.cos (4 * θ)) +
          μ * rbar / 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), 1 - Real.cos (2 * θ))) := by
  have h1 : (fun θ : ℝ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2) =
      fun θ : ℝ ↦ (1 / 8 : ℝ) * (1 - Real.cos (4 * θ)) := by
    funext θ
    have h4 : Real.cos (4 * θ) = 1 - 2 * Real.sin (2 * θ) ^ 2 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul']
      linear_combination Real.cos_sq_add_sin_sq (2 * θ)
    rw [h4, Real.sin_two_mul]
    ring
  have h2 : (fun θ : ℝ ↦ Real.sin θ ^ 2) =
      fun θ : ℝ ↦ (1 / 2 : ℝ) * (1 - Real.cos (2 * θ)) := by
    funext θ
    rw [Real.cos_two_mul']
    linear_combination (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq θ
  rw [vanDerPolMeanRadialVel_eq_integral_decomp, h1, h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- **Closed-form mean radial velocity of the Van der Pol oscillator:**
$\dot{\bar{r}} = \frac{\mu \bar{r}}{2}\left(1 - \frac{\bar{r}^2}{4}\right)$. -/
@[simp, grind =]
theorem vanDerPolMeanRadialVel_eq (μ rbar : ℝ) :
    vanDerPolMeanRadialVel μ rbar = μ * rbar / 2 * (1 - rbar ^ 2 / 4) := by
  have hfun : vanDerPolRadialVel μ rbar = fun θ : ℝ ↦
      (-μ * rbar ^ 3) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) +
        (μ * rbar) * Real.sin θ ^ 2 := by
    funext θ
    rw [vanDerPolRadialVel_eq]
    ring
  have hint1 : IntervalIntegrable
      (fun θ : ℝ ↦ (-μ * rbar ^ 3) * (Real.cos θ ^ 2 * Real.sin θ ^ 2))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul
      ((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 2))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun θ : ℝ ↦ (μ * rbar) * Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  rw [vanDerPolMeanRadialVel_def, hfun, phaseAverage_add hint1 hint2,
    phaseAverage_smul, phaseAverage_smul, phaseAverage_sq_cos_mul_sq_sin, phaseAverage_sq_sin]
  ring

/-- **Unique positive radial equilibrium of the averaged Van der Pol oscillator.** For $\mu \ne 0$
and $\bar{r} > 0$, `vanDerPolMeanRadialVel μ rbar = 0` if and only if $\bar{r} = 2$. -/
theorem vanDerPolMeanRadialVel_pos_eq_zero_iff {μ rbar : ℝ}
    (hμ : μ ≠ 0) (hrbar : 0 < rbar) :
    vanDerPolMeanRadialVel μ rbar = 0 ↔ rbar = 2 := by
  rw [vanDerPolMeanRadialVel_eq]
  have hfac : μ * rbar / 2 * (1 - rbar ^ 2 / 4) =
      -(μ * rbar / 8) * (rbar - 2) * (rbar + 2) := by ring
  have h1 : -(μ * rbar / 8) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hμ hrbar.ne') (by norm_num))
  have h3 : rbar + 2 ≠ 0 := by linarith
  rw [hfac, mul_eq_zero, or_iff_left h3, mul_eq_zero, or_iff_right h1, sub_eq_zero]

/-- **Outward radial drift inside the limit cycle ($0 < \bar{r} < 2$):** for $\mu > 0$ and
$\bar{r} > 0$, `0 < vanDerPolMeanRadialVel μ rbar` if and only if $\bar{r} < 2$. -/
theorem vanDerPolMeanRadialVel_pos_iff {μ rbar : ℝ} (hμ : 0 < μ) (hrbar : 0 < rbar) :
    0 < vanDerPolMeanRadialVel μ rbar ↔ rbar < 2 := by
  rw [vanDerPolMeanRadialVel_eq]
  have hfac : μ * rbar / 2 * (1 - rbar ^ 2 / 4) =
      (μ * rbar * (rbar + 2) / 8) * (2 - rbar) := by ring
  have hc : 0 < μ * rbar * (rbar + 2) / 8 := by positivity
  rw [hfac, mul_pos_iff_of_pos_left hc, sub_pos]

/-- **Inward radial drift outside the limit cycle ($\bar{r} > 2$):** for $\mu > 0$ and
$\bar{r} > 0$, `vanDerPolMeanRadialVel μ rbar < 0` if and only if $2 < \bar{r}$. -/
theorem vanDerPolMeanRadialVel_neg_iff {μ rbar : ℝ} (hμ : 0 < μ) (hrbar : 0 < rbar) :
    vanDerPolMeanRadialVel μ rbar < 0 ↔ 2 < rbar := by
  rw [vanDerPolMeanRadialVel_eq]
  have hfac : μ * rbar / 2 * (1 - rbar ^ 2 / 4) =
      (μ * rbar * (rbar + 2) / 8) * (2 - rbar) := by ring
  have hc : 0 < μ * rbar * (rbar + 2) / 8 := by positivity
  rw [hfac]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc (sub_neg.mpr h)⟩

/-- **Uncoupled limit-cycle radius benchmarks:** at $\gamma = 4, 9, 16, 25$, the uncoupled
limit-cycle radius $R_0 = \sqrt{\gamma}$ evaluates to $2, 3, 4, 5$, respectively. -/
theorem uncoupledLimitCycleRadius_benchmarks :
    uncoupledLimitCycleRadius 4 = 2 ∧
      uncoupledLimitCycleRadius 9 = 3 ∧
      uncoupledLimitCycleRadius 16 = 4 ∧
      uncoupledLimitCycleRadius 25 = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [uncoupledLimitCycleRadius_def, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [uncoupledLimitCycleRadius_def, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [uncoupledLimitCycleRadius_def, show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rw [uncoupledLimitCycleRadius_def, show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

/-- At $\gamma = 4$, the uncoupled limit-cycle radius equals the Van der Pol mean amplitude $R_0 =
2$. -/
theorem uncoupledLimitCycleRadius_four : uncoupledLimitCycleRadius 4 = 2 :=
  uncoupledLimitCycleRadius_benchmarks.1

/-- Matching the uncoupled Stuart--Landau radius $R_0 = \sqrt{\gamma}$ to the Van der Pol mean
limit-cycle radius $2$ uniquely determines $\gamma = 4$. -/
theorem uncoupledLimitCycleRadius_eq_two_iff (γ : ℝ) :
    uncoupledLimitCycleRadius γ = 2 ↔ γ = 4 := by
  constructor
  · intro h
    rw [uncoupledLimitCycleRadius_def] at h
    by_cases hγ : 0 ≤ γ
    · have hsq : Real.sqrt γ ^ 2 = (2 : ℝ) ^ 2 := congrArg (· ^ 2) h
      rw [Real.sq_sqrt hγ] at hsq
      linarith
    · push Not at hγ
      rw [Real.sqrt_eq_zero_of_nonpos hγ.le] at h
      norm_num at h
  · rintro rfl
    exact uncoupledLimitCycleRadius_four

/-- **Modified limit-cycle radius for the coupled Van der Pol parameter $\gamma = 4$:**
$R'_0 = \sqrt{\frac{4}{1 - (\lambda + 8) / (4 [\lambda(\lambda + 8) + 8(\lambda + 8) + 4])}}$. -/
theorem modifiedLimitCycleRadius_four_eq (lam : ℝ) :
    modifiedLimitCycleRadius 4 lam =
      Real.sqrt (4 / (1 - (lam + 8) / (4 * (lam * (lam + 8) + 8 * (lam + 8) + 4)))) := by
  rw [modifiedLimitCycleRadius_def, coupledDenom_def]
  norm_num

/-- **Strict increment and second-decimal-place proximity bound at $\gamma = 4$:** for every
$\lambda > 0$, $2 < \mathrm{modifiedLimitCycleRadius}(4, \lambda)$ and
$\mathrm{modifiedLimitCycleRadius}(4, \lambda) - 2 < 4 / 100$. -/
theorem modifiedLimitCycleRadius_four_bounds {lam : ℝ} (hlam : 0 < lam) :
    2 < modifiedLimitCycleRadius 4 lam ∧ modifiedLimitCycleRadius 4 lam - 2 < 4 / 100 := by
  refine ⟨?_, ?_⟩
  · rw [← uncoupledLimitCycleRadius_four]
    exact uncoupledLimitCycleRadius_lt_modifiedLimitCycleRadius (by norm_num) hlam
  · have h4D : 0 < 4 * coupledDenom 4 lam := mul_pos (by norm_num) (coupledDenom_pos 4 lam)
    have hshift : (lam + 2 * (4 : ℝ)) / (4 * coupledDenom 4 lam) < 1 / 34 := by
      rw [div_lt_div_iff₀ h4D (by norm_num), coupledDenom_eq_sq_add_four]
      nlinarith [sq_pos_of_pos hlam]
    have hden : 33 / 34 < 1 - (lam + 2 * (4 : ℝ)) / (4 * coupledDenom 4 lam) := by linarith
    have hquot : 4 / (1 - (lam + 2 * (4 : ℝ)) / (4 * coupledDenom 4 lam)) < (51 / 25 : ℝ) ^ 2 := by
      have h1 : 4 / (1 - (lam + 2 * (4 : ℝ)) / (4 * coupledDenom 4 lam)) < 4 / (33 / 34 : ℝ) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
      exact h1.trans (by norm_num)
    have hsqrt : modifiedLimitCycleRadius 4 lam < 51 / 25 := by
      rw [modifiedLimitCycleRadius_def]
      exact (Real.sqrt_lt_sqrt
        (div_nonneg (by norm_num) (one_sub_radius_shift_pos 4 lam).le) hquot).trans_eq
        (Real.sqrt_sq (by norm_num))
    linarith

/-- **Asymptotic angular velocity for the coupled Van der Pol parameter $\gamma = 4$:**
$\dot{\bar{\theta}} = 1 - \frac{8}{4 [\lambda(\lambda + 8) + 8(\lambda + 8) + 4] - (\lambda +
8)}$. -/
theorem asymptoticAngularVel_four_eq (lam : ℝ) :
    asymptoticAngularVel 4 lam =
      1 - 8 / (4 * (lam * (lam + 8) + 8 * (lam + 8) + 4) - (lam + 8)) := by
  rw [asymptoticAngularVel_eq (by norm_num : (0 : ℝ) < 4), coupledDenom_def]
  norm_num

/-- **Strict monotone decrease of `modifiedLimitCycleRadius` in $\lambda$:** for any $\gamma > 0$,
`modifiedLimitCycleRadius γ` is strictly decreasing on
$\{\lambda \in \mathbb{R} \mid 2 - 2\gamma \le \lambda\}$. -/
theorem strictAntiOn_modifiedLimitCycleRadius {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (modifiedLimitCycleRadius γ) {lam : ℝ | 2 - 2 * γ ≤ lam} := by
  intro lam₁ h₁ lam₂ h₂ hlt
  simp only [mem_ofPred_eq] at h₁ h₂
  have hs₁ : 2 ≤ lam₁ + 2 * γ := by linarith
  have hs_lt : lam₁ + 2 * γ < lam₂ + 2 * γ := by linarith
  have hD₁ : 0 < 4 * coupledDenom γ lam₁ := mul_pos (by norm_num) (coupledDenom_pos γ lam₁)
  have hD₂ : 0 < 4 * coupledDenom γ lam₂ := mul_pos (by norm_num) (coupledDenom_pos γ lam₂)
  have hshift_lt :
      (lam₂ + 2 * γ) / (4 * coupledDenom γ lam₂) <
        (lam₁ + 2 * γ) / (4 * coupledDenom γ lam₁) := by
    rw [div_lt_div_iff₀ hD₂ hD₁, coupledDenom_eq_sq_add_four, coupledDenom_eq_sq_add_four]
    have hprod : 4 < (lam₁ + 2 * γ) * (lam₂ + 2 * γ) := by nlinarith
    have hdiff :
        (lam₁ + 2 * γ) * (4 * ((lam₂ + 2 * γ) ^ 2 + 4)) -
          (lam₂ + 2 * γ) * (4 * ((lam₁ + 2 * γ) ^ 2 + 4)) =
        4 * ((lam₂ + 2 * γ) - (lam₁ + 2 * γ)) *
          ((lam₁ + 2 * γ) * (lam₂ + 2 * γ) - 4) := by ring
    nlinarith
  have hden₁ : 0 < 1 - (lam₁ + 2 * γ) / (4 * coupledDenom γ lam₁) :=
    one_sub_radius_shift_pos γ lam₁
  have hden_lt :
      1 - (lam₁ + 2 * γ) / (4 * coupledDenom γ lam₁) <
        1 - (lam₂ + 2 * γ) / (4 * coupledDenom γ lam₂) := by linarith
  have hquot_lt :
      γ / (1 - (lam₂ + 2 * γ) / (4 * coupledDenom γ lam₂)) <
        γ / (1 - (lam₁ + 2 * γ) / (4 * coupledDenom γ lam₁)) :=
    div_lt_div_of_pos_left hγ hden₁ hden_lt
  rw [modifiedLimitCycleRadius_def, modifiedLimitCycleRadius_def]
  exact Real.sqrt_lt_sqrt
    (div_nonneg hγ.le (one_sub_radius_shift_pos γ lam₂).le) hquot_lt

/-- **Strict monotone decrease of `modifiedLimitCycleRadius 4` on $[0, \infty)$:** at $\gamma = 4$,
`modifiedLimitCycleRadius 4` is strictly decreasing across all nonnegative decay rates
$\lambda \in [0, \infty)$. -/
theorem strictAntiOn_modifiedLimitCycleRadius_four :
    StrictAntiOn (modifiedLimitCycleRadius 4) (Ici 0) :=
  (strictAntiOn_modifiedLimitCycleRadius (by norm_num : (0 : ℝ) < 4)).mono
    fun _ hlam ↦ by simp only [mem_Ici, mem_ofPred_eq] at hlam ⊢; linarith

/-- **Strict monotone decrease of `modifiedLimitCycleRadius 4` on $(0, \infty)$:** at $\gamma = 4$,
`modifiedLimitCycleRadius 4` is strictly decreasing across all strictly positive decay rates
$\lambda \in (0, \infty)$. -/
theorem strictAntiOn_modifiedLimitCycleRadius_four_Ioi :
    StrictAntiOn (modifiedLimitCycleRadius 4) (Ioi 0) :=
  strictAntiOn_modifiedLimitCycleRadius_four.mono Ioi_subset_Ici_self

end VanDerPolExampleAndBenchmarks

/-! ### 4. Concrete Coupled Van der Pol Specialization and Joint Synthesis -/

section IntendedDomainSynthesis

/-- Three-dimensional coupled Liénard specialization to the Van der Pol oscillator
($k = \mu$, $F(x, y) = \mu x^2$, $f_1 = f_2 = 0$), recovering `vanDerPolField μ` in the horizontal
components coupled to $- \lambda z + f_3((x, y), z)$. -/
theorem coupledVanDerPol_zero_couplings_eq (μ lam : ℝ) (f₃ : (ℝ × ℝ) × ℝ → ℝ)
    (p : ℝ × ℝ) (z : ℝ) :
    coupledLienardField μ lam (fun q ↦ μ * q.1 ^ 2) 0 0 f₃ (p, z) =
      (vanDerPolField μ p, -lam * z + f₃ (p, z)) := by
  rw [coupledLienardField_zero_couplings_eq_shiftedLienardField,
    vanDerPolField_eq_shiftedLienardField]

/-- **Joint intended-domain synthesis for the coupled Van der Pol and $\lambda\text{--}\omega$
systems at $\mu = 1, \gamma = 4, \lambda = 1$:** unites planar limit-cycle existence, origin
instability, quadratic manifold tangency, modified amplitude bounds, asymptotic rotation slowdown,
and minimal radial periodicity on a single non-degenerate parameter set:
1. `(vanDerPolDamping 1, id)` satisfies all six Burton--Graef limit-cycle conditions;
2. `(0, 0)` is Lyapunov unstable for `vanDerPolField 1`;
3. `vanDerPolMeanRadialVel 1` vanishes at $\bar{r} = 2 = \mathrm{uncoupledLimitCycleRadius}(4)$;
4. the 3-D coupled Liénard Van der Pol quadratic manifold residual with $f_3(x, y, z) = x y$ is
   $\mathcal{O}(\|p\|^3)$ at the origin;
5. the 3-D coupled $\lambda\text{--}\omega$ quadratic manifold residual at $\gamma = 4, \lambda =
   1$ with bilinear couplings $y z, x z, x y$ is $\mathcal{O}(\|p\|^3)$ at the origin;
6. the modified limit-cycle radius satisfies $2 < R'_0(4, 1) < 2 + 4 / 100$;
7. the asymptotic angular velocity and rotation period satisfy $0 < \dot{\bar{\theta}}(4, 1) < 1$
   and $2\pi < T(4, 1)$;
8. the reduced radial velocity at $R'_0(4, 1)$ has minimal positive period $\pi / 2$. -/
theorem coupledVanDerPol_intended_domain_synthesis :
    IsBurtonGraefLienard (vanDerPolDamping 1) id ∧
      ¬ ODE.IsLyapunovStable (vanDerPolField 1) (0, 0) ∧
      (vanDerPolMeanRadialVel 1 2 = 0 ∧ uncoupledLimitCycleRadius 4 = 2) ∧
      (lienardInvarianceResidual 1 1 (fun p ↦ p.1 ^ 2) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun z ↦ z.1.1 * z.1.2)
          (lienardCoeffA0 1 1 0 0 1) (lienardCoeffA1 1 1 0 0 1) (lienardCoeffA2 1 1 0 0 1)
        =O[nhds 0] (fun p ↦ ‖p‖ ^ 3)) ∧
      (coupledLambdaOmegaResidual 4 1
          (fun z ↦ z.1.2 * z.2) (fun z ↦ z.1.1 * z.2) (fun z ↦ z.1.1 * z.1.2)
          (-1 / coupledDenom 4 1) (9 / coupledDenom 4 1) (1 / coupledDenom 4 1)
        =O[nhds 0] (fun p ↦ ‖p‖ ^ 3)) ∧
      (2 < modifiedLimitCycleRadius 4 1 ∧ modifiedLimitCycleRadius 4 1 < 2 + 4 / 100) ∧
      (0 < asymptoticAngularVel 4 1 ∧ asymptoticAngularVel 4 1 < 1 ∧
        2 * Real.pi < asymptoticRotationPeriod 4 1) ∧
      (Function.Periodic (reducedRadialVel 4 1 (modifiedLimitCycleRadius 4 1)) (Real.pi / 2) ∧
        ∀ p, 0 < p → p < Real.pi / 2 →
          ¬ Function.Periodic (reducedRadialVel 4 1 (modifiedLimitCycleRadius 4 1)) p) := by
  have hb := modifiedLimitCycleRadius_four_bounds zero_lt_one
  refine ⟨isBurtonGraefLienard_vanDerPol_iff.mpr zero_lt_one,
    not_isLyapunovStable_vanDerPolField_of_pos zero_lt_one,
    ⟨(vanDerPolMeanRadialVel_pos_eq_zero_iff one_ne_zero zero_lt_two).mpr rfl,
      uncoupledLimitCycleRadius_four⟩,
    ?_, ?_, ⟨hb.1, by linarith [hb.2]⟩,
    ⟨asymptoticAngularVel_pos (by norm_num) zero_le_one,
      asymptoticAngularVel_lt_one (by norm_num) 1,
      two_pi_lt_asymptoticRotationPeriod (by norm_num) zero_le_one⟩,
    ⟨periodic_reducedRadialVel 4 1 (modifiedLimitCycleRadius 4 1),
      fun p hp0 hp ↦ not_periodic_reducedRadialVel_of_lt 4 1
        (modifiedLimitCycleRadius_pos (by norm_num) 1).ne' hp0 hp⟩⟩
  · have hzero : (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : ℝ)) = quadraticCoupling3D 0 0 0 0 0 0 := by
      funext z; simp [quadraticCoupling3D_apply]
    have hf₃ : (fun z : (ℝ × ℝ) × ℝ ↦ z.1.1 * z.1.2) = quadraticCoupling3D 0 0 0 1 0 0 := by
      funext z; simp [quadraticCoupling3D_apply]
    rw [hzero, hf₃]
    exact lienardInvarianceResidual_specialGraph_isBigO_cube zero_lt_one zero_le_one
      (by norm_num) (differentiableAt_fst.pow 2) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  · simpa only [show (1 : ℝ) + 2 * 4 = 9 by norm_num] using
      coupledLambdaOmegaResidual_canonical_isBigO_cube 4 1

end IntendedDomainSynthesis

end Papers.arxiv_2106_06456

end
