module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farbod Hassani, Pan Shi, Julian Adamek,
   Martin Kunz, Peter Wittwer, "A new nonlinear instability for scalar fields", arXiv:2107.14215
   (v2), https://arxiv.org/abs/2107.14215, DOI: https://doi.org/10.1103/PhysRevD.105.L021304.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# EFT Equations of Motion and Nonlinear Scalar-Field Instability Definitions

This module defines the mathematical objects, differential operators, effective field theory (EFT)
parameters, partial differential equations, and ordinary differential equation profiles from
*A new non-linear instability for scalar fields* (`arXiv:2107.14215v2`).

## Main declarations

* `Papers.arxiv_2107_14215.kineticScalar` and
  `Papers.arxiv_2107_14215.kEssenceActionDensity`: the covariant kinetic scalar
  $X = g^{\mu\nu} \partial_\mu \phi \partial_\nu \phi$ and $k$-essence Lagrangian density
  $\sqrt{-g} P(X, \phi)$.
* `Papers.arxiv_2107_14215.eftActionDensity`: the unitary-gauge EFT of dark energy Lagrangian
  density expanded to quadratic order in $\delta g^{00}$.
* `Papers.arxiv_2107_14215.eftEquationOfState` and
  `Papers.arxiv_2107_14215.eftSoundSpeedSq`: the equation of state parameter
  $w = (c - \Lambda) / (c + \Lambda)$ and speed of sound squared
  $c_s^2 = c / (c + 2 M_2^4)$, together with positivity, unit-interval bounds, and the
  low-sound-speed limit $c_s^2 \to 0$ as $M_2^4 \to \infty$.
* `Papers.arxiv_2107_14215.kEssenceLinearLHS`,
  `Papers.arxiv_2107_14215.kEssenceNonlinearRHS`,
  `Papers.arxiv_2107_14215.SatisfiesFullKEssencePDE`, and
  `Papers.arxiv_2107_14215.instabilityCoeff`: the full weak-field $k$-essence perturbation PDE
  in $(d + 1)$ dimensions and the quadratic-gradient coupling coefficient
  $\alpha = -\frac{\mathcal{H}}{2}(5 c_s^2 + 3 w - 2)$.
* `Papers.arxiv_2107_14215.SatisfiesQuadraticGradientPDEOn`,
  `Papers.arxiv_2107_14215.SatisfiesQuadraticGradientPDE`,
  `Papers.arxiv_2107_14215.SatisfiesRadialQuadraticPDEOn`, and
  `Papers.arxiv_2107_14215.SatisfiesRadialQuadraticPDE`: the dominant nonlinear PDE
  $\partial_\tau^2 \Pi = \alpha \|\vec{\nabla} \Pi\|^2$ on $U \times V \subseteq
  \mathbb{R} \times \mathbb{R}^d$ (and globally on $\mathbb{R} \times \mathbb{R}^d$), together
  with its spherically symmetric radial reduction $\partial_\tau^2 \pi = \alpha (\partial_r \pi)^2$.
* `Papers.arxiv_2107_14215.quadraticRadialAnsatz` and
  `Papers.arxiv_2107_14215.SatisfiesCurvatureODE`: the separable radial ansatz
  $\pi_s(\tau, r) = \kappa(\tau) r^2$ and the curvature ODE $\kappa''(\tau) = 4 \kappa(\tau)^2$.
* `Papers.arxiv_2107_14215.curvatureForce`, `Papers.arxiv_2107_14215.curvaturePotential`,
  `Papers.arxiv_2107_14215.curvatureEnergyConstant`, and
  `Papers.arxiv_2107_14215.curvatureMechanicalEnergy`: the Newtonian force $F(x) = 4 x^2$,
  cubic potential $V(x) = -\frac{4}{3} x^3$, first-integral constant
  $C = \kappa'(0)^2 - \frac{8}{3} \kappa(0)^3$, and conserved mechanical energy.
* `Papers.arxiv_2107_14215.blowupRescaledVar`,
  `Papers.arxiv_2107_14215.blowupTimeBound`,
  `Papers.arxiv_2107_14215.cosmologicalBlowupTime`, and
  `Papers.arxiv_2107_14215.blowupCurvatureProfile`: the rescaled integration variable
  $s(\kappa) = (\frac{8}{3 C})^{1/3} \kappa$, improper-integral blow-up time $\tau_b$, closed-form
  Gamma expression for $\kappa(0) = 0$, and explicit blow-up profile
  $\kappa(\tau) = \frac{3}{2(\tau - \tau_b)^2}$.
* `Papers.arxiv_2107_14215.quarticRadialExpansion`,
  `Papers.arxiv_2107_14215.criticalExponentBeta`,
  `Papers.arxiv_2107_14215.quarticCoeffProfile`, and
  `Papers.arxiv_2107_14215.literalQuarticCoeffProfile`: the higher-order radial Taylor truncation
  $\pi(\tau, r) = b(\tau) \frac{r^2}{2} + d(\tau) \frac{r^4}{4!}$, the critical exponent
  $\beta = \frac{-5 + \sqrt{97}}{4}$, and the quartic coefficient scaling profiles.

## Source correspondence

* Section "EFT equations of motion for $k$-essence" (``,
  `Blowup-PRL/main.tex:152-199`):
  * `` (`Blowup-PRL/main.tex:154-157`) ->
    `kineticScalar`, `kEssenceActionDensity`
  * `` (`Blowup-PRL/main.tex:160-163`) -> `eftActionDensity`
  * `` (`Blowup-PRL/main.tex:168-174`) ->
    `kEssenceLinearLHS`, `SatisfiesFullKEssencePDE`
  * `` (`Blowup-PRL/main.tex:176-190`) ->
    `kEssenceNonlinearRHS`, `instabilityCoeff`
  * Unlabelled Eq. (5) (`Blowup-PRL/main.tex:193-195`) ->
    `eftEquationOfState`, `eftSoundSpeedSq`
* Section "Mathematical results" (``, `Blowup-PRL/main.tex:239-343`):
  * `` (`Blowup-PRL/main.tex:245-247`) ->
    `SatisfiesQuadraticGradientPDEOn`, `SatisfiesQuadraticGradientPDE`
  * `` (`Blowup-PRL/main.tex:253-255`) ->
    `SatisfiesRadialQuadraticPDEOn`, `SatisfiesRadialQuadraticPDE`
  * `` (`Blowup-PRL/main.tex:264-267`) -> `quadraticRadialAnsatz`
  * `` (`Blowup-PRL/main.tex:269-271`) ->
    `SatisfiesCurvatureODEOn`, `SatisfiesCurvatureODE`
  * `` (`Blowup-PRL/main.tex:290-293`) ->
    `blowupRescaledVar`, `blowupTimeBound`
  * `` (`Blowup-PRL/main.tex:295-297`) -> `cosmologicalBlowupTime`
  * `` (`Blowup-PRL/main.tex:299-302`) -> `blowupCurvatureProfile`
  * `` (`Blowup-PRL/main.tex:313-321`) ->
    `quarticRadialExpansion`, `criticalExponentBeta`,
    `quarticCoeffProfile`, `literalQuarticCoeffProfile`

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2107_14215/README.md` for the two statement
discrepancies in the higher-order radial expansion discussion
(`Blowup-PRL/main.tex:314-321`, ``), namely
$b(\tau) = 2\kappa(\tau) = \frac{3}{(\tau - \tau_b)^2}$ (vs. $\frac{3/2}{(\tau - \tau_b)^2}$) and
the denominator exponent $2\beta + 2$ (vs. $2\beta - 2$) in
$d(\tau) = \frac{c_4}{(\tau_b - \tau)^{2\beta + 2}}$.
-/

public section

namespace Papers.arxiv_2107_14215

open MeasureTheory Set Filter Laplacian
open scoped Real InnerProductSpace Topology

/-! ### Section 1: $k$-Essence Action and EFT of Dark Energy Parameters -/

/-- The covariant kinetic scalar $X = g^{\mu\nu} \partial_\mu \phi \partial_\nu \phi$ for an inverse
metric $g^{\mu\nu}$ and spacetime gradient $d\phi_\mu = \partial_\mu \phi$ on a $(d+1)$-dimensional
spacetime (`Blowup-PRL/main.tex:153`). -/
noncomputable def kineticScalar {n : ℕ} (gInv : Fin n → Fin n → ℝ) (dphi : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, ∑ ν : Fin n, gInv μ ν * dphi μ * dphi ν

theorem kineticScalar_def {n : ℕ} (gInv : Fin n → Fin n → ℝ) (dphi : Fin n → ℝ) :
    kineticScalar gInv dphi = ∑ μ : Fin n, ∑ ν : Fin n, gInv μ ν * dphi μ * dphi ν := by
  rfl

@[simp]
theorem kineticScalar_zero_right {n : ℕ} (gInv : Fin n → Fin n → ℝ) :
    kineticScalar gInv 0 = 0 := by
  simp [kineticScalar]

/-- The $k$-essence Lagrangian action density $\sqrt{-g} \, P(X, \phi)$ corresponding to
`` (`Blowup-PRL/main.tex:154-157`). -/
noncomputable def kEssenceActionDensity {n : ℕ} (detG : ℝ) (P : ℝ → ℝ → ℝ)
    (gInv : Fin n → Fin n → ℝ) (dphi : Fin n → ℝ) (phi : ℝ) : ℝ :=
  Real.sqrt (-detG) * P (kineticScalar gInv dphi) phi

theorem kEssenceActionDensity_def {n : ℕ} (detG : ℝ) (P : ℝ → ℝ → ℝ)
    (gInv : Fin n → Fin n → ℝ) (dphi : Fin n → ℝ) (phi : ℝ) :
    kEssenceActionDensity detG P gInv dphi phi =
      Real.sqrt (-detG) * P (kineticScalar gInv dphi) phi := by
  rfl

@[simp]
theorem kEssenceActionDensity_apply {n : ℕ} (detG : ℝ) (P : ℝ → ℝ → ℝ)
    (gInv : Fin n → Fin n → ℝ) (dphi : Fin n → ℝ) (phi : ℝ) :
    kEssenceActionDensity detG P gInv dphi phi =
      Real.sqrt (-detG) * P (∑ μ : Fin n, ∑ ν : Fin n, gInv μ ν * dphi μ * dphi ν) phi := by
  rfl

/-- The unitary-gauge Effective Field Theory (EFT) of dark energy Lagrangian density
$\sqrt{-g} \left[ \frac{M_{\mathrm{pl}}^2}{2} R - \Lambda(t) - c(t) g^{00} +
\frac{M_2^4(t)}{2} (\delta g^{00})^2 \right]$ corresponding to ``
(`Blowup-PRL/main.tex:160-163`). -/
noncomputable def eftActionDensity (detG Mpl R Lambda c M2Pow4 g00 deltaG00 : ℝ) : ℝ :=
  Real.sqrt (-detG) *
    (Mpl ^ 2 / 2 * R - Lambda - c * g00 + M2Pow4 / 2 * deltaG00 ^ 2)

theorem eftActionDensity_def (detG Mpl R Lambda c M2Pow4 g00 deltaG00 : ℝ) :
    eftActionDensity detG Mpl R Lambda c M2Pow4 g00 deltaG00 =
      Real.sqrt (-detG) *
        (Mpl ^ 2 / 2 * R - Lambda - c * g00 + M2Pow4 / 2 * deltaG00 ^ 2) := by
  rfl

@[simp]
theorem eftActionDensity_zero_perturbation (detG Mpl R Lambda c M2Pow4 g00 : ℝ) :
    eftActionDensity detG Mpl R Lambda c M2Pow4 g00 0 =
      Real.sqrt (-detG) * (Mpl ^ 2 / 2 * R - Lambda - c * g00) := by
  simp [eftActionDensity]

/-- The dark-energy equation of state parameter $w = \frac{c - \Lambda}{c + \Lambda}$ relating the
EFT background coefficients $c$ and $\Lambda$ (`Blowup-PRL/main.tex:193-195`). -/
noncomputable def eftEquationOfState (c Lambda : ℝ) : ℝ :=
  (c - Lambda) / (c + Lambda)

theorem eftEquationOfState_def (c Lambda : ℝ) :
    eftEquationOfState c Lambda = (c - Lambda) / (c + Lambda) := by
  rfl

@[simp]
theorem eftEquationOfState_zero_left {Lambda : ℝ} (hL : Lambda ≠ 0) :
    eftEquationOfState 0 Lambda = -1 := by
  rw [eftEquationOfState, zero_sub, zero_add, neg_div, div_self hL]

/-- Algebraic identity $1 + w = \frac{2 c}{c + \Lambda}$ for the EFT equation of state
(`Blowup-PRL/main.tex:193-195`). -/
theorem one_add_eftEquationOfState {c Lambda : ℝ} (h : c + Lambda ≠ 0) :
    1 + eftEquationOfState c Lambda = 2 * c / (c + Lambda) := by
  rw [eftEquationOfState, one_add_div h]
  ring

/-- Algebraic identity $1 - w = \frac{2 \Lambda}{c + \Lambda}$ for the EFT equation of state
(`Blowup-PRL/main.tex:193-195`). -/
theorem one_sub_eftEquationOfState {c Lambda : ℝ} (h : c + Lambda ≠ 0) :
    1 - eftEquationOfState c Lambda = 2 * Lambda / (c + Lambda) := by
  rw [eftEquationOfState, sub_div' h]
  ring

/-- The speed of sound squared $c_s^2 = \frac{c}{c + 2 M_2^4}$ in the EFT of dark energy
parametrization (`Blowup-PRL/main.tex:193-195`). -/
noncomputable def eftSoundSpeedSq (c M2Pow4 : ℝ) : ℝ :=
  c / (c + 2 * M2Pow4)

theorem eftSoundSpeedSq_def (c M2Pow4 : ℝ) :
    eftSoundSpeedSq c M2Pow4 = c / (c + 2 * M2Pow4) := by
  rfl

@[simp]
theorem eftSoundSpeedSq_zero_mass {c : ℝ} (hc : c ≠ 0) :
    eftSoundSpeedSq c 0 = 1 := by
  rw [eftSoundSpeedSq, mul_zero, add_zero, div_self hc]

/-- When $c > 0$ and $M_2^4 \ge 0$, the sound speed squared $c_s^2 = \frac{c}{c + 2 M_2^4}$ is
strictly positive (`Blowup-PRL/main.tex:194`). -/
theorem eftSoundSpeedSq_pos {c M2Pow4 : ℝ} (hc : 0 < c) (hM : 0 ≤ M2Pow4) :
    0 < eftSoundSpeedSq c M2Pow4 := by
  rw [eftSoundSpeedSq]
  positivity

/-- When $c > 0$ and $M_2^4 > 0$, the sound speed squared satisfies $c_s^2 < 1$
(`Blowup-PRL/main.tex:194`). -/
theorem eftSoundSpeedSq_lt_one {c M2Pow4 : ℝ} (hc : 0 < c) (hM : 0 < M2Pow4) :
    eftSoundSpeedSq c M2Pow4 < 1 := by
  rw [eftSoundSpeedSq, div_lt_one (by linarith)]
  linarith

/-- In the large-$M_2^4$ regime ($M_2^4 \to +\infty$ at fixed $c$), the sound speed squared
$c_s^2 = \frac{c}{c + 2 M_2^4}$ tends to $0$ (`Blowup-PRL/main.tex:194, 235-237`). -/
theorem tendsto_eftSoundSpeedSq_atTop (c : ℝ) :
    Tendsto (fun M2Pow4 : ℝ ↦ eftSoundSpeedSq c M2Pow4) atTop (𝓝 0) := by
  simp only [eftSoundSpeedSq]
  have h1 : Tendsto (fun M2Pow4 : ℝ ↦ c + 2 * M2Pow4) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop c
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
  simpa using tendsto_const_nhds.div_atTop h1

/-! ### Spatial and Temporal Differential Operators on $\mathbb{R} \times \mathbb{R}^d$ -/

/-- First partial derivative $\partial_\tau \Pi(\tau, x)$ with respect to conformal time $\tau$
for a spacetime scalar field $\Pi : \mathbb{R} \times E \to \mathbb{R}$. -/
noncomputable def timeDeriv {E : Type*} (Pi : ℝ × E → ℝ) (τ : ℝ) (x : E) : ℝ :=
  deriv (fun t : ℝ ↦ Pi (t, x)) τ

@[simp]
theorem timeDeriv_apply {E : Type*} (Pi : ℝ × E → ℝ) (τ : ℝ) (x : E) :
    timeDeriv Pi τ x = deriv (fun t : ℝ ↦ Pi (t, x)) τ := by
  rfl

/-- Second partial derivative $\partial_\tau^2 \Pi(\tau, x)$ with respect to conformal time $\tau$
for a spacetime scalar field $\Pi : \mathbb{R} \times E \to \mathbb{R}$. -/
noncomputable def secondTimeDeriv {E : Type*} (Pi : ℝ × E → ℝ) (τ : ℝ) (x : E) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ ↦ Pi (t, x)) τ

@[simp]
theorem secondTimeDeriv_apply {E : Type*} (Pi : ℝ × E → ℝ) (τ : ℝ) (x : E) :
    secondTimeDeriv Pi τ x = iteratedDeriv 2 (fun t : ℝ ↦ Pi (t, x)) τ := by
  rfl

/-- First radial partial derivative $\partial_r \pi(\tau, r)$ for a radial spacetime field
$\pi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def radialDeriv (pi : ℝ × ℝ → ℝ) (τ r : ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ pi (τ, s)) r

@[simp]
theorem radialDeriv_apply (pi : ℝ × ℝ → ℝ) (τ r : ℝ) :
    radialDeriv pi τ r = deriv (fun s : ℝ ↦ pi (τ, s)) r := by
  rfl

/-- Second radial partial derivative (radial curvature) $\partial_r^2 \pi(\tau, r)$ for a radial
spacetime field $\pi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def secondRadialDeriv (pi : ℝ × ℝ → ℝ) (τ r : ℝ) : ℝ :=
  iteratedDeriv 2 (fun s : ℝ ↦ pi (τ, s)) r

@[simp]
theorem secondRadialDeriv_apply (pi : ℝ × ℝ → ℝ) (τ r : ℝ) :
    secondRadialDeriv pi τ r = iteratedDeriv 2 (fun s : ℝ ↦ pi (τ, s)) r := by
  rfl

/-- Spatial gradient $\vec{\nabla}_x \Pi(\tau, x)$ on `EuclideanSpace ℝ (Fin d)` at fixed conformal
time $\tau$. -/
noncomputable def spatialGradient {d : ℕ} (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ Pi (τ, y)) x

@[simp]
theorem spatialGradient_apply {d : ℕ} (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGradient Pi τ x = gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ Pi (τ, y)) x := by
  rfl

/-- Spatial Laplacian $\nabla^2 \Pi(\tau, x) = \Delta (\Pi(\tau, \cdot))(x)$ on
`EuclideanSpace ℝ (Fin d)` at fixed conformal time $\tau$, defined canonically via Mathlib's
`InnerProductSpace.instLaplacian` (`Δ`). -/
noncomputable def spatialLaplacian {d : ℕ} (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ Pi (τ, y)) x

theorem spatialLaplacian_def {d : ℕ} (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacian Pi τ x = Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ Pi (τ, y)) x := by
  rfl

/-- Coordinate-sum representation of `spatialLaplacian` in terms of the second Fr\'echet
derivative along the standard orthonormal basis:
$\nabla^2 \Pi(\tau, x) = \sum_{i=1}^d D^2_x \Pi(\tau, x)(e_i, e_i)$. -/
theorem spatialLaplacian_eq_sum {d : ℕ} (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacian Pi τ x =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ Pi (τ, y)) x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] := by
  rw [spatialLaplacian_def,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Pi (τ, y))
      (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp

@[simp]
theorem spatialLaplacian_const {d : ℕ} (c : ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacian (fun _ ↦ c) τ x = 0 := by
  rw [spatialLaplacian_def, InnerProductSpace.laplacian_const, Pi.zero_apply]

/-- The cubic-gradient divergence term $\partial_i (\partial_i \Pi (\vec{\nabla} \Pi)^2)$
appearing at the end of `` (`Blowup-PRL/main.tex:187`), written via
the canonical `EuclideanSpace.divergence`. -/
noncomputable def cubicGradientDivergence {d : ℕ} (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  EuclideanSpace.divergence
    (fun y ↦ ‖spatialGradient Pi τ y‖ ^ 2 • spatialGradient Pi τ y) x

theorem cubicGradientDivergence_def {d : ℕ} (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cubicGradientDivergence Pi τ x =
      EuclideanSpace.divergence
        (fun y ↦ ‖spatialGradient Pi τ y‖ ^ 2 • spatialGradient Pi τ y) x := by
  rfl

/-! ### Full Nonlinear $k$-Essence Scalar Perturbation PDE (``) -/

/-- The linear left-hand side of the $k$-essence scalar perturbation equation of motion
`` (`Blowup-PRL/main.tex:168-173`):
$$\partial_\tau^2 \pi + \mathcal{H}(1 - 3w)\partial_\tau \pi +
  \bigl(\partial_\tau \mathcal{H} - 3w\mathcal{H}^2 +
  3 c_s^2(\mathcal{H}^2 - \partial_\tau \mathcal{H})\bigr)\pi -
  \partial_\tau \Psi + 3\mathcal{H}(w - c_s^2)\Psi - 3 c_s^2 \partial_\tau \Phi -
  c_s^2 \nabla^2 \pi.$$ -/
noncomputable def kEssenceLinearLHS {d : ℕ} (H : ℝ → ℝ) (w cs : ℝ)
    (Pi Phi Psi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  secondTimeDeriv Pi τ x +
    H τ * (1 - 3 * w) * timeDeriv Pi τ x +
    (deriv H τ - 3 * w * H τ ^ 2 + 3 * cs ^ 2 * (H τ ^ 2 - deriv H τ)) * Pi (τ, x) -
    timeDeriv Psi τ x +
    3 * H τ * (w - cs ^ 2) * Psi (τ, x) -
    3 * cs ^ 2 * timeDeriv Phi τ x -
    cs ^ 2 * spatialLaplacian Pi τ x

theorem kEssenceLinearLHS_def {d : ℕ} (H : ℝ → ℝ) (w cs : ℝ)
    (Pi Phi Psi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kEssenceLinearLHS H w cs Pi Phi Psi τ x =
      secondTimeDeriv Pi τ x +
        H τ * (1 - 3 * w) * timeDeriv Pi τ x +
        (deriv H τ - 3 * w * H τ ^ 2 + 3 * cs ^ 2 * (H τ ^ 2 - deriv H τ)) * Pi (τ, x) -
        timeDeriv Psi τ x +
        3 * H τ * (w - cs ^ 2) * Psi (τ, x) -
        3 * cs ^ 2 * timeDeriv Phi τ x -
        cs ^ 2 * spatialLaplacian Pi τ x := by
  rfl

/-- In the zero sound-speed limit $c_s = 0$, the linear restoring term $-c_s^2 \nabla^2 \pi$ and all
$c_s^2$-coupled linear terms drop out of `kEssenceLinearLHS` (`Blowup-PRL/main.tex:169-173,
  235-237`). -/
theorem kEssenceLinearLHS_zero_sound_speed {d : ℕ} (H : ℝ → ℝ) (w : ℝ)
    (Pi Phi Psi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kEssenceLinearLHS H w 0 Pi Phi Psi τ x =
      secondTimeDeriv Pi τ x +
        H τ * (1 - 3 * w) * timeDeriv Pi τ x +
        (deriv H τ - 3 * w * H τ ^ 2) * Pi (τ, x) -
        timeDeriv Psi τ x +
        3 * H τ * w * Psi (τ, x) := by
  simp only [kEssenceLinearLHS]
  ring

/-- The coefficient $\alpha = -\frac{\mathcal{H}}{2}(5 c_s^2 + 3 w - 2)$ of the boxed quadratic
gradient term $(\vec{\nabla} \pi)^2$ in `` and Footnote 1
(`Blowup-PRL/main.tex:178, 250`). -/
noncomputable def instabilityCoeff (Hval w cs : ℝ) : ℝ :=
  -(Hval / 2) * (5 * cs ^ 2 + 3 * w - 2)

theorem instabilityCoeff_def (Hval w cs : ℝ) :
    instabilityCoeff Hval w cs = -(Hval / 2) * (5 * cs ^ 2 + 3 * w - 2) := by
  rfl

@[simp]
theorem instabilityCoeff_apply (Hval w cs : ℝ) :
    instabilityCoeff Hval w cs = -(Hval / 2) * (5 * cs ^ 2 + 3 * w - 2) := by
  rfl

/-- For $\mathcal{H} > 0$ and $5 c_s^2 + 3 w < 2$ (which holds in particular for dark energy
$w \approx -1$ at small sound speed $c_s^2$), the quadratic-gradient coefficient $\alpha$ is
strictly positive (`Blowup-PRL/main.tex:196, 258-260`). -/
theorem instabilityCoeff_pos {Hval w cs : ℝ} (hH : 0 < Hval) (hw : 5 * cs ^ 2 + 3 * w < 2) :
    0 < instabilityCoeff Hval w cs := by
  rw [instabilityCoeff]
  have h1 : 0 < -(5 * cs ^ 2 + 3 * w - 2) := by linarith
  have h2 : 0 < Hval / 2 := by linarith
  nlinarith

/-- At the cosmological constant equation of state $w = -1$ and low sound speed $c_s = 0$,
$\alpha(\mathcal{H}, -1, 0) = \frac{5}{2} \mathcal{H}$ (`Blowup-PRL/main.tex:178, 196, 250`). -/
theorem instabilityCoeff_neg_one_zero (Hval : ℝ) :
    instabilityCoeff Hval (-1) 0 = 5 / 2 * Hval := by
  rw [instabilityCoeff]
  ring

/-- The nonlinear operator $\mathcal{N}(\pi, \partial_\tau \pi, \vec{\nabla}\pi,
\vec{\nabla}\partial_\tau \pi, \nabla^2 \pi)$ on the right-hand side of ``, as
defined in `` (`Blowup-PRL/main.tex:176-190`). -/
noncomputable def kEssenceNonlinearRHS {d : ℕ} (H : ℝ → ℝ) (w cs : ℝ)
    (Pi Phi Psi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  instabilityCoeff (H τ) w cs * ‖spatialGradient Pi τ x‖ ^ 2 +
    2 * (1 - cs ^ 2) *
      inner ℝ (spatialGradient Pi τ x) (spatialGradient (fun p ↦ timeDeriv Pi p.1 p.2) τ x) -
    ((cs ^ 2 - 1) * (timeDeriv Pi τ x + H τ * Pi (τ, x) - Psi (τ, x)) +
      cs ^ 2 * (Phi (τ, x) - Psi (τ, x)) +
      3 * H τ * cs ^ 2 * (1 + w) * Pi (τ, x)) * spatialLaplacian Pi τ x +
    (2 * cs ^ 2 - 1) * inner ℝ (spatialGradient Psi τ x) (spatialGradient Pi τ x) -
    cs ^ 2 * inner ℝ (spatialGradient Phi τ x) (spatialGradient Pi τ x) +
    3 * (cs ^ 2 - 1) / 2 * cubicGradientDivergence Pi τ x

theorem kEssenceNonlinearRHS_def {d : ℕ} (H : ℝ → ℝ) (w cs : ℝ)
    (Pi Phi Psi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kEssenceNonlinearRHS H w cs Pi Phi Psi τ x =
      instabilityCoeff (H τ) w cs * ‖spatialGradient Pi τ x‖ ^ 2 +
        2 * (1 - cs ^ 2) *
          inner ℝ (spatialGradient Pi τ x)
            (spatialGradient (fun p ↦ timeDeriv Pi p.1 p.2) τ x) -
        ((cs ^ 2 - 1) * (timeDeriv Pi τ x + H τ * Pi (τ, x) - Psi (τ, x)) +
          cs ^ 2 * (Phi (τ, x) - Psi (τ, x)) +
          3 * H τ * cs ^ 2 * (1 + w) * Pi (τ, x)) * spatialLaplacian Pi τ x +
        (2 * cs ^ 2 - 1) * inner ℝ (spatialGradient Psi τ x) (spatialGradient Pi τ x) -
        cs ^ 2 * inner ℝ (spatialGradient Phi τ x) (spatialGradient Pi τ x) +
        3 * (cs ^ 2 - 1) / 2 * cubicGradientDivergence Pi τ x := by
  rfl

/-- Predicate stating that $(\Pi, \Phi, \Psi)$ satisfies the full weak-field $k$-essence scalar
perturbation PDE `` (`Blowup-PRL/main.tex:168-190`) across all $(\tau, x)$. -/
def SatisfiesFullKEssencePDE {d : ℕ} (H : ℝ → ℝ) (w cs : ℝ)
    (Pi Phi Psi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)),
    kEssenceLinearLHS H w cs Pi Phi Psi τ x = kEssenceNonlinearRHS H w cs Pi Phi Psi τ x

@[simp]
theorem satisfiesFullKEssencePDE_iff {d : ℕ} (H : ℝ → ℝ) (w cs : ℝ)
    (Pi Phi Psi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesFullKEssencePDE H w cs Pi Phi Psi ↔
      ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        kEssenceLinearLHS H w cs Pi Phi Psi τ x = kEssenceNonlinearRHS H w cs Pi Phi Psi τ x := by
  rfl

/-! ### Section 2: Quadratic-Gradient PDE, Radial Reduction, and Curvature ODE -/

/-- The $(d+1)$-dimensional quadratic-gradient PDE $\partial_\tau^2 \Pi = \alpha
\vec{\nabla}\Pi \cdot \vec{\nabla}\Pi = \alpha \|\vec{\nabla}\Pi\|^2$ on a time domain
$U \subseteq \mathbb{R}$ and spatial domain $V \subseteq \mathbb{R}^d$, corresponding to
`` (`Blowup-PRL/main.tex:245-247`). -/
def SatisfiesQuadraticGradientPDEOn {d : ℕ} (α : ℝ)
    (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set ℝ) (V : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ τ ∈ U, ∀ x ∈ V, secondTimeDeriv Pi τ x = α * ‖spatialGradient Pi τ x‖ ^ 2

@[simp]
theorem satisfiesQuadraticGradientPDEOn_iff {d : ℕ} (α : ℝ)
    (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set ℝ) (V : Set (EuclideanSpace ℝ (Fin d))) :
    SatisfiesQuadraticGradientPDEOn α Pi U V ↔
      ∀ τ ∈ U, ∀ x ∈ V, secondTimeDeriv Pi τ x = α * ‖spatialGradient Pi τ x‖ ^ 2 := by
  rfl

/-- Global version of the $(d+1)$-dimensional quadratic-gradient PDE $\partial_\tau^2 \Pi =
\alpha \|\vec{\nabla}\Pi\|^2$ on $\mathbb{R} \times \mathbb{R}^d$ (``,
`Blowup-PRL/main.tex:245-247`). -/
def SatisfiesQuadraticGradientPDE {d : ℕ} (α : ℝ)
    (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)),
    secondTimeDeriv Pi τ x = α * ‖spatialGradient Pi τ x‖ ^ 2

@[simp]
theorem satisfiesQuadraticGradientPDE_iff {d : ℕ} (α : ℝ)
    (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesQuadraticGradientPDE α Pi ↔
      ∀ (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        secondTimeDeriv Pi τ x = α * ‖spatialGradient Pi τ x‖ ^ 2 := by
  rfl

theorem satisfiesQuadraticGradientPDEOn_univ {d : ℕ} (α : ℝ)
    (Pi : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesQuadraticGradientPDEOn α Pi univ univ ↔ SatisfiesQuadraticGradientPDE α Pi := by
  simp

/-- The $(1+1)$-dimensional radial quadratic-gradient PDE
$\partial_\tau^2 \pi(\tau, r) = \alpha [\partial_r \pi(\tau, r)]^2$ on a time domain
$U \subseteq \mathbb{R}$ and radial domain $R \subseteq \mathbb{R}$, corresponding to
`` (`Blowup-PRL/main.tex:253-255`). -/
def SatisfiesRadialQuadraticPDEOn (α : ℝ) (pi : ℝ × ℝ → ℝ) (U R : Set ℝ) : Prop :=
  ∀ τ ∈ U, ∀ r ∈ R, secondTimeDeriv pi τ r = α * radialDeriv pi τ r ^ 2

@[simp]
theorem satisfiesRadialQuadraticPDEOn_iff (α : ℝ) (pi : ℝ × ℝ → ℝ) (U R : Set ℝ) :
    SatisfiesRadialQuadraticPDEOn α pi U R ↔
      ∀ τ ∈ U, ∀ r ∈ R, secondTimeDeriv pi τ r = α * radialDeriv pi τ r ^ 2 := by
  rfl

/-- Global version of the $(1+1)$-dimensional radial quadratic-gradient PDE
$\partial_\tau^2 \pi(\tau, r) = \alpha [\partial_r \pi(\tau, r)]^2$ on $\mathbb{R} \times
\mathbb{R}$ (``, `Blowup-PRL/main.tex:253-255`). -/
def SatisfiesRadialQuadraticPDE (α : ℝ) (pi : ℝ × ℝ → ℝ) : Prop :=
  ∀ τ r : ℝ, secondTimeDeriv pi τ r = α * radialDeriv pi τ r ^ 2

@[simp]
theorem satisfiesRadialQuadraticPDE_iff (α : ℝ) (pi : ℝ × ℝ → ℝ) :
    SatisfiesRadialQuadraticPDE α pi ↔
      ∀ τ r : ℝ, secondTimeDeriv pi τ r = α * radialDeriv pi τ r ^ 2 := by
  rfl

theorem satisfiesRadialQuadraticPDEOn_univ (α : ℝ) (pi : ℝ × ℝ → ℝ) :
    SatisfiesRadialQuadraticPDEOn α pi univ univ ↔ SatisfiesRadialQuadraticPDE α pi := by
  simp

/-- Spherically symmetric lifting $\Pi(\tau, x) = \pi(\tau, \|x - x_*\|)$ of a radial profile
$\pi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ centered at $x_* \in \mathbb{R}^d$
(`Blowup-PRL/main.tex:251-255`). -/
noncomputable def sphericallySymmetricField {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (pi : ℝ × ℝ → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  pi (p.1, ‖p.2 - xStar‖)

@[simp]
theorem sphericallySymmetricField_apply {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (pi : ℝ × ℝ → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphericallySymmetricField xStar pi (τ, x) = pi (τ, ‖x - xStar‖) := by
  rfl

/-- The separable quadratic radial ansatz $\pi_s(\tau, r) = \kappa(\tau) r^2$ corresponding to
`` (`Blowup-PRL/main.tex:264-267`). -/
def quadraticRadialAnsatz (κ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  κ p.1 * p.2 ^ 2

theorem quadraticRadialAnsatz_def (κ : ℝ → ℝ) (p : ℝ × ℝ) :
    quadraticRadialAnsatz κ p = κ p.1 * p.2 ^ 2 := by
  rfl

@[simp]
theorem quadraticRadialAnsatz_apply (κ : ℝ → ℝ) (τ r : ℝ) :
    quadraticRadialAnsatz κ (τ, r) = κ τ * r ^ 2 := by
  rfl

/-- The curvature ordinary differential equation $\partial_\tau^2 \kappa(\tau) = 4 [\kappa(\tau)]^2$
on a time domain $S \subseteq \mathbb{R}$, corresponding to ``
(`Blowup-PRL/main.tex:269-271`). -/
def SatisfiesCurvatureODEOn (κ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ τ ∈ S, iteratedDeriv 2 κ τ = 4 * κ τ ^ 2

@[simp]
theorem satisfiesCurvatureODEOn_iff (κ : ℝ → ℝ) (S : Set ℝ) :
    SatisfiesCurvatureODEOn κ S ↔ ∀ τ ∈ S, iteratedDeriv 2 κ τ = 4 * κ τ ^ 2 := by
  rfl

/-- Global version of the curvature ordinary differential equation
$\partial_\tau^2 \kappa(\tau) = 4 [\kappa(\tau)]^2$ on all of $\mathbb{R}$ (``,
`Blowup-PRL/main.tex:269-271`). -/
def SatisfiesCurvatureODE (κ : ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, iteratedDeriv 2 κ τ = 4 * κ τ ^ 2

@[simp]
theorem satisfiesCurvatureODE_iff (κ : ℝ → ℝ) :
    SatisfiesCurvatureODE κ ↔ ∀ τ : ℝ, iteratedDeriv 2 κ τ = 4 * κ τ ^ 2 := by
  rfl

/-- The Newtonian force $F(x) = 4 x^2$ governing the curvature ODE $\kappa'' = 4 \kappa^2$
(`Blowup-PRL/main.tex:276`). -/
def curvatureForce (x : ℝ) : ℝ :=
  4 * x ^ 2

@[simp]
theorem curvatureForce_apply (x : ℝ) : curvatureForce x = 4 * x ^ 2 := by
  rfl

/-- The cubic potential $V(x) = -\frac{4}{3} x^3$ associated with the force $F(x) = 4 x^2 = -V'(x)$
(`Blowup-PRL/main.tex:276`). -/
noncomputable def curvaturePotential (x : ℝ) : ℝ :=
  -(4 / 3 : ℝ) * x ^ 3

@[simp]
theorem curvaturePotential_apply (x : ℝ) : curvaturePotential x = -(4 / 3 : ℝ) * x ^ 3 := by
  rfl

/-- The first-integral constant $C = \kappa'(0)^2 - \frac{8}{3} \kappa(0)^3$ defined in
`Blowup-PRL/main.tex:289`. -/
noncomputable def curvatureEnergyConstant (κ0 dκ0 : ℝ) : ℝ :=
  dκ0 ^ 2 - 8 / 3 * κ0 ^ 3

theorem curvatureEnergyConstant_def (κ0 dκ0 : ℝ) :
    curvatureEnergyConstant κ0 dκ0 = dκ0 ^ 2 - 8 / 3 * κ0 ^ 3 := by
  rfl

@[simp]
theorem curvatureEnergyConstant_apply (κ0 dκ0 : ℝ) :
    curvatureEnergyConstant κ0 dκ0 = dκ0 ^ 2 - 8 / 3 * κ0 ^ 3 := by
  rfl

theorem curvatureEnergyConstant_zero_left (dκ0 : ℝ) :
    curvatureEnergyConstant 0 dκ0 = dκ0 ^ 2 := by
  simp [curvatureEnergyConstant]

/-- The mechanical energy $E(\tau) = \frac{1}{2} \kappa'(\tau)^2 + V(\kappa(\tau)) =
\frac{1}{2} \kappa'(\tau)^2 - \frac{4}{3} \kappa(\tau)^3$ along a trajectory $\kappa$
(`Blowup-PRL/main.tex:276-283`). -/
noncomputable def curvatureMechanicalEnergy (κ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  1 / 2 * deriv κ τ ^ 2 - 4 / 3 * κ τ ^ 3

@[simp]
theorem curvatureMechanicalEnergy_apply (κ : ℝ → ℝ) (τ : ℝ) :
    curvatureMechanicalEnergy κ τ = 1 / 2 * deriv κ τ ^ 2 - 4 / 3 * κ τ ^ 3 := by
  rfl

/-! ### Blow-Up Time Formulas and Explicit Blow-Up Profiles -/

/-- The rescaled dimensionless integration variable $s(\kappa) = \left(\frac{8}{3 C}\right)^{1/3}
\kappa$ satisfying $s^3 =
  \frac{8}{3} \frac{\kappa^3}{C}$ for $C > 0$ (`Blowup-PRL/main.tex:289`). -/
noncomputable def blowupRescaledVar (C κ : ℝ) : ℝ :=
  (8 / (3 * C)) ^ (1 / 3 : ℝ) * κ

theorem blowupRescaledVar_def (C κ : ℝ) :
    blowupRescaledVar C κ = (8 / (3 * C)) ^ (1 / 3 : ℝ) * κ := by
  rfl

@[simp]
theorem blowupRescaledVar_apply (C κ : ℝ) :
    blowupRescaledVar C κ = (8 / (3 * C)) ^ (1 / 3 : ℝ) * κ := by
  rfl

theorem blowupRescaledVar_zero (C : ℝ) : blowupRescaledVar C 0 = 0 := by
  simp [blowupRescaledVar]

/-- The finite blow-up time bound
$$\tau_b = \left(\frac{3}{8}\right)^{1/3} \left(\frac{1}{C}\right)^{1/6}
  \int_{s(\kappa_0)}^\infty \frac{ds}{\sqrt{1 + s^3}}$$
defined in `` (`Blowup-PRL/main.tex:290-292`). -/
noncomputable def blowupTimeBound (C κ0 : ℝ) : ℝ :=
  (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ) *
    ∫ s in Ioi (blowupRescaledVar C κ0), 1 / Real.sqrt (1 + s ^ 3)

theorem blowupTimeBound_def (C κ0 : ℝ) :
    blowupTimeBound C κ0 =
      (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / C) ^ (1 / 6 : ℝ) *
        ∫ s in Ioi (blowupRescaledVar C κ0), 1 / Real.sqrt (1 + s ^ 3) := by
  rfl

/-- The closed-form cosmological blow-up time for $\kappa(0) = 0$ and $\kappa'(0) > 0$,
$$\tau_b = \left(\frac{3}{8}\right)^{1/3} \left(\frac{1}{\kappa'(0)}\right)^{1/3}
  \frac{2 \Gamma(1/3) \Gamma(7/6)}{\sqrt{\pi}},$$
defined in `` (`Blowup-PRL/main.tex:295-297`). -/
noncomputable def cosmologicalBlowupTime (dκ0 : ℝ) : ℝ :=
  (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / dκ0) ^ (1 / 3 : ℝ) *
    (2 * Real.Gamma (1 / 3) * Real.Gamma (7 / 6) / Real.sqrt Real.pi)

theorem cosmologicalBlowupTime_def (dκ0 : ℝ) :
    cosmologicalBlowupTime dκ0 =
      (3 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 / dκ0) ^ (1 / 3 : ℝ) *
        (2 * Real.Gamma (1 / 3) * Real.Gamma (7 / 6) / Real.sqrt Real.pi) := by
  rfl

/-- The explicit algebraic blow-up solution $\kappa(\tau) = \frac{3}{2 (\tau - \tau_b)^2}$ with
critical exponent $2$, defined in `` (`Blowup-PRL/main.tex:299-302`). -/
noncomputable def blowupCurvatureProfile (τb τ : ℝ) : ℝ :=
  3 / (2 * (τ - τb) ^ 2)

theorem blowupCurvatureProfile_def (τb τ : ℝ) :
    blowupCurvatureProfile τb τ = 3 / (2 * (τ - τb) ^ 2) := by
  rfl

@[simp]
theorem blowupCurvatureProfile_apply (τb τ : ℝ) :
    blowupCurvatureProfile τb τ = 3 / (2 * (τ - τb) ^ 2) := by
  rfl

/-! ### Higher-Order Radial Taylor Expansion and New Critical Exponent $\beta$ -/

/-- The two-term even radial Taylor expansion
$\pi(\tau, r) = b(\tau) \frac{r^2}{2} + d(\tau) \frac{r^4}{4!}$ around $r = 0$
(`Blowup-PRL/main.tex:313-315`). -/
noncomputable def quarticRadialExpansion (b d : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  b p.1 * (p.2 ^ 2 / 2) + d p.1 * (p.2 ^ 4 / 24)

theorem quarticRadialExpansion_def (b d : ℝ → ℝ) (p : ℝ × ℝ) :
    quarticRadialExpansion b d p = b p.1 * (p.2 ^ 2 / 2) + d p.1 * (p.2 ^ 4 / 24) := by
  rfl

@[simp]
theorem quarticRadialExpansion_apply (b d : ℝ → ℝ) (τ r : ℝ) :
    quarticRadialExpansion b d (τ, r) = b τ * (r ^ 2 / 2) + d τ * (r ^ 4 / 24) := by
  rfl

/-- The repaired leading quadratic coefficient $b(\tau) = 2 \kappa(\tau) =
\frac{3}{(\tau - \tau_b)^2}$ for the expansion $\pi(\tau, r) = b(\tau) \frac{r^2}{2} + \cdots$,
satisfying $b''(\tau) = 2 b(\tau)^2$ (`Blowup-PRL/main.tex:314-316`, `README.md`
`## Formalization Notes`). -/
noncomputable def leadingQuadraticCoeff (τb τ : ℝ) : ℝ :=
  3 / (τ - τb) ^ 2

@[simp]
theorem leadingQuadraticCoeff_apply (τb τ : ℝ) :
    leadingQuadraticCoeff τb τ = 3 / (τ - τb) ^ 2 := by
  rfl

theorem leadingQuadraticCoeff_eq_two_mul_blowupCurvatureProfile (τb τ : ℝ) :
    leadingQuadraticCoeff τb τ = 2 * blowupCurvatureProfile τb τ := by
  rw [leadingQuadraticCoeff, blowupCurvatureProfile, ← mul_div_assoc,
    mul_div_mul_left 3 ((τ - τb) ^ 2) two_ne_zero]

/-- The literal expression $b_{\mathrm{lit}}(\tau) = \frac{3/2}{(\tau - \tau_b)^2}$ printed in
`Blowup-PRL/main.tex:316` (which copies $\kappa(\tau)$ without the factor of $2$ from
$\kappa(\tau) r^2 = b(\tau) \frac{r^2}{2}$). -/
noncomputable def literalLeadingQuadraticCoeff (τb τ : ℝ) : ℝ :=
  (3 / 2 : ℝ) / (τ - τb) ^ 2

@[simp]
theorem literalLeadingQuadraticCoeff_apply (τb τ : ℝ) :
    literalLeadingQuadraticCoeff τb τ = (3 / 2 : ℝ) / (τ - τb) ^ 2 := by
  rfl

/-- The new critical exponent $\beta = -1.25 + \frac{\sqrt{97}}{4} = \frac{-5 + \sqrt{97}}{4}
\approx 1.2122$ governing the quartic radial perturbation near blow-up
(`Blowup-PRL/main.tex:321`). -/
noncomputable def criticalExponentBeta : ℝ :=
  (-5 + Real.sqrt 97) / 4

theorem criticalExponentBeta_def :
    criticalExponentBeta = (-5 + Real.sqrt 97) / 4 := by
  rfl

/-- Equivalent decimal form $\beta = -1.25 + \sqrt{97}/4$ as written in
`Blowup-PRL/main.tex:321`. -/
theorem criticalExponentBeta_eq_decimal :
    criticalExponentBeta = -1.25 + Real.sqrt 97 / 4 := by
  rw [criticalExponentBeta]
  ring

/-- The self-similar quartic coefficient profile
$d(\tau) = \frac{c_4}{(\tau_b - \tau)^{2\beta + 2}}$ arising from the scale-invariant expansion
$\pi(\tau, r) = (\tau_b - \tau)^{2\beta - 2} F(r (\tau_b - \tau)^{-\beta})$ and satisfying the
quartic-order ODE $d''(\tau) = 8 b(\tau) d(\tau)$ for $\tau < \tau_b$ (``,
`Blowup-PRL/main.tex:317-321`, `README.md` `## Formalization Notes`). -/
noncomputable def quarticCoeffProfile (c4 τb τ : ℝ) : ℝ :=
  c4 / (τb - τ) ^ (2 * criticalExponentBeta + 2)

@[simp]
theorem quarticCoeffProfile_apply (c4 τb τ : ℝ) :
    quarticCoeffProfile c4 τb τ = c4 / (τb - τ) ^ (2 * criticalExponentBeta + 2) := by
  rfl

/-- The literal quartic coefficient expression
$d_{\mathrm{lit}}(\tau) = \frac{c_4}{(\tau_b - \tau)^{2\beta - 2}}$ printed in ``
(`Blowup-PRL/main.tex:318`), where the denominator exponent $2\beta - 2$ copies the self-similar
prefactor exponent instead of $4\beta - (2\beta - 2) = 2\beta + 2$. -/
noncomputable def literalQuarticCoeffProfile (c4 τb τ : ℝ) : ℝ :=
  c4 / (τb - τ) ^ (2 * criticalExponentBeta - 2)

@[simp]
theorem literalQuarticCoeffProfile_apply (c4 τb τ : ℝ) :
    literalQuarticCoeffProfile c4 τb τ = c4 / (τb - τ) ^ (2 * criticalExponentBeta - 2) := by
  rfl

end Papers.arxiv_2107_14215
