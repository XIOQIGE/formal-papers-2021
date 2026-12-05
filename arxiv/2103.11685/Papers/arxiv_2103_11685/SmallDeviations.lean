module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11685.Characteristics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Small Deviations, Hill's Equation, and Global Smoothness

This module formalizes the Hill-type second-order linearization along characteristics, the exact
global characteristic Jacobian formula and finite-time blow-up dichotomy, the global $C^2$
smoothness and uniform asymptotic stabilization of small perturbations from the trivial equilibrium
for any positive collision rate $\nu > 0$, and the characteristic Riccati ODE for simple waves for
Olga S. Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the relativistic model of
cold collisional plasma* (`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.charUnnormalizedHillZ`,
  `Papers.arxiv_2103_11685.charUnnormalizedHillZDeriv`,
  `Papers.arxiv_2103_11685.charHillZ`, `Papers.arxiv_2103_11685.charHillZ_hill_eq`,
  `Papers.arxiv_2103_11685.eq_charHillZ_of_hasDerivAt`,
  `Papers.arxiv_2103_11685.charJacobian_eq_hill`: unnormalized and normalized solutions of the
  damped Hill equation $z'' - \nu z' + K(P_c) z = 0$ along characteristics, uniqueness, and exact
  global representation of the characteristic Jacobian $J(\rho_0, \theta)$.
* `Papers.arxiv_2103_11685.not_isC1PlasmaSolution_of_hill_root`,
  `Papers.arxiv_2103_11685.hill_blowup_dichotomy`,
  `Papers.arxiv_2103_11685.unnormalizedHill_global_iff`: finite-time gradient catastrophe at
  roots of $z'(\theta_*) = \lambda_0 e^{\nu \theta_*}$ and global-smoothness versus blow-up
  dichotomy.
* `Papers.arxiv_2103_11685.smallDeviationRadius`,
  `Papers.arxiv_2103_11685.global_classicalPlasmaSolution_of_le_smallDeviationRadius`,
  `Papers.arxiv_2103_11685.exists_eps_global_classicalPlasmaSolution`: explicit small-data
  threshold and global $C^2$ smoothness with uniform stabilization
  $(P, E, \partial_\rho P, \partial_\rho E) \to 0$ as $\theta \to \infty$ for every $\nu > 0$.
* `Papers.arxiv_2103_11685.charE_eq_simpleWaveProfile`,
  `Papers.arxiv_2103_11685.hasDerivAt_charQ_simpleWave`,
  `Papers.arxiv_2103_11685.hasDerivAt_charQ_simpleWave_of_add_mul_ne_zero`: invariance of the
  simple-wave relation $E = w(P)$ along characteristics and closed scalar ODE for the momentum
  gradient $Q$.

## Source correspondence

* Section 3.3:
  - `\eqref{Hill}`, `\eqref{y_prime}` -> `Papers.arxiv_2103_11685.charUnnormalizedHillZ`,
    `Papers.arxiv_2103_11685.charUnnormalizedHillZDeriv`, `Papers.arxiv_2103_11685.charHillZ`,
    `Papers.arxiv_2103_11685.charHillZ_hill_eq`,
    `Papers.arxiv_2103_11685.eq_charHillZ_of_hasDerivAt`,
    `Papers.arxiv_2103_11685.charJacobian_eq_hill`
  - `\label{L2.6}` -> `Papers.arxiv_2103_11685.not_isC1PlasmaSolution_of_hill_root`,
    `Papers.arxiv_2103_11685.hill_blowup_dichotomy`,
    `Papers.arxiv_2103_11685.unnormalizedHill_global_iff`
  - `\label{T2.5}` -> `Papers.arxiv_2103_11685.smallDeviationRadius`,
    `Papers.arxiv_2103_11685.global_classicalPlasmaSolution_of_le_smallDeviationRadius`,
    `Papers.arxiv_2103_11685.exists_eps_global_classicalPlasmaSolution`
  - `\eqref{SWQ}` -> `Papers.arxiv_2103_11685.charE_eq_simpleWaveProfile`,
    `Papers.arxiv_2103_11685.hasDerivAt_charQ_simpleWave`,
    `Papers.arxiv_2103_11685.hasDerivAt_charQ_simpleWave_of_add_mul_ne_zero`

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace Papers.arxiv_2103_11685

/-! ### Hill's equation along characteristics and exact global Jacobian identity -/

/-- Unnormalized Hill function $Z(\rho_0, \theta) = e^{\nu \theta} \widetilde{P}(\rho_0, \theta)$
along the characteristic starting at $\rho_0$. -/
def charUnnormalizedHillZ (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  Real.exp (ν * θ) * charPTilde ν P₀ E₀ ρ₀ θ

theorem charUnnormalizedHillZ_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charUnnormalizedHillZ ν P₀ E₀ =
      fun ρ₀ θ ↦ Real.exp (ν * θ) * charPTilde ν P₀ E₀ ρ₀ θ := by rfl

@[grind =] theorem charUnnormalizedHillZ_apply (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    charUnnormalizedHillZ ν P₀ E₀ ρ₀ θ = Real.exp (ν * θ) * charPTilde ν P₀ E₀ ρ₀ θ := by rfl

@[simp, grind =] theorem charUnnormalizedHillZ_zero (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    charUnnormalizedHillZ ν P₀ E₀ ρ₀ 0 = deriv P₀ ρ₀ := by simp [charUnnormalizedHillZ_apply]

/-- Unnormalized Hill velocity $Z'(\rho_0, \theta) = -e^{\nu \theta} \widetilde{E}(\rho_0, \theta)$
along the characteristic starting at $\rho_0$. -/
def charUnnormalizedHillZDeriv (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  -Real.exp (ν * θ) * charETilde ν P₀ E₀ ρ₀ θ

theorem charUnnormalizedHillZDeriv_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charUnnormalizedHillZDeriv ν P₀ E₀ =
      fun ρ₀ θ ↦ -Real.exp (ν * θ) * charETilde ν P₀ E₀ ρ₀ θ := by rfl

@[grind =] theorem charUnnormalizedHillZDeriv_apply (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀ θ = -Real.exp (ν * θ) * charETilde ν P₀ E₀ ρ₀ θ := by rfl

@[simp, grind =] theorem charUnnormalizedHillZDeriv_zero (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀ 0 = -deriv E₀ ρ₀ := by
  simp [charUnnormalizedHillZDeriv_apply]

/-- For $P_0, E_0 \in C^2(\mathbb{R})$, the derivative of `charUnnormalizedHillZ` with respect to
$\theta$ is `charUnnormalizedHillZDeriv`. -/
theorem hasDerivAt_charUnnormalizedHillZ {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ θ : ℝ) :
    HasDerivAt (charUnnormalizedHillZ ν P₀ E₀ ρ₀)
      (charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀ θ) θ := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (ν * t)) (ν * Real.exp (ν * θ)) θ := by
    simpa [mul_comm] using ((hasDerivAt_id θ).const_mul ν).exp
  have hPt := (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ θ).1
  rw [funext (charUnnormalizedHillZ_apply ν P₀ E₀ ρ₀), charUnnormalizedHillZDeriv_apply]
  exact (hexp.mul hPt).congr_deriv (by ring)

/-- Pointwise $\theta$-derivative formula for `charUnnormalizedHillZ` when
$P_0, E_0 \in C^2(\mathbb{R})$. -/
theorem deriv_charUnnormalizedHillZ {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ θ : ℝ) :
    deriv (charUnnormalizedHillZ ν P₀ E₀ ρ₀) θ = charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀ θ :=
  (hasDerivAt_charUnnormalizedHillZ hP₀ hE₀ ρ₀ θ).deriv

/-- For $P_0, E_0 \in C^2(\mathbb{R})$, the derivative of `charUnnormalizedHillZDeriv` satisfies
$Z''(\theta) = \nu Z'(\theta) - K(P_c(\rho_0, \theta)) Z(\theta)$. -/
theorem hasDerivAt_charUnnormalizedHillZDeriv {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ θ : ℝ) :
    HasDerivAt (charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀)
      (ν * charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀ θ -
        relCurvature (charP ν P₀ E₀ ρ₀ θ) * charUnnormalizedHillZ ν P₀ E₀ ρ₀ θ) θ := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (ν * t)) (ν * Real.exp (ν * θ)) θ := by
    simpa [mul_comm] using ((hasDerivAt_id θ).const_mul ν).exp
  have hEt := (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ θ).2
  have hfun : charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀ =
      fun t ↦ -(Real.exp (ν * t) * charETilde ν P₀ E₀ ρ₀ t) :=
    funext fun t ↦ by rw [charUnnormalizedHillZDeriv_apply]; ring
  rw [charUnnormalizedHillZDeriv_apply, charUnnormalizedHillZ_apply, hfun]
  exact (hexp.mul hEt).neg.congr_deriv (by ring)

/-- For $P_0, E_0 \in C^2(\mathbb{R})$, the unnormalized Hill function $Z(\theta)$ solves
$Z''(\theta) - \nu Z'(\theta) + K(P_c(\rho_0, \theta)) Z(\theta) = 0$ with
$Z(0) = P_0'(\rho_0)$ and $Z'(0) = -E_0'(\rho_0)$. -/
theorem charUnnormalizedHillZ_hill_eq {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ θ : ℝ) :
    deriv (deriv (charUnnormalizedHillZ ν P₀ E₀ ρ₀)) θ -
        ν * deriv (charUnnormalizedHillZ ν P₀ E₀ ρ₀) θ +
        relCurvature (charP ν P₀ E₀ ρ₀ θ) * charUnnormalizedHillZ ν P₀ E₀ ρ₀ θ = 0 ∧
      charUnnormalizedHillZ ν P₀ E₀ ρ₀ 0 = deriv P₀ ρ₀ ∧
      deriv (charUnnormalizedHillZ ν P₀ E₀ ρ₀) 0 = -deriv E₀ ρ₀ := by
  have hd := funext (deriv_charUnnormalizedHillZ (ν := ν) hP₀ hE₀ ρ₀)
  refine ⟨?_, charUnnormalizedHillZ_zero ν P₀ E₀ ρ₀, by rw [hd, charUnnormalizedHillZDeriv_zero]⟩
  rw [hd, (hasDerivAt_charUnnormalizedHillZDeriv hP₀ hE₀ ρ₀ θ).deriv]; ring

private def hillLinearOp (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ν • ContinuousLinearMap.snd ℝ ℝ ℝ) -
    relCurvature (charP ν P₀ E₀ ρ₀ θ) •
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

private theorem hillLinearOp_apply (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) (u : ℝ × ℝ) :
    hillLinearOp ν P₀ E₀ ρ₀ θ u =
      (u.2, ν * u.2 - relCurvature (charP ν P₀ E₀ ρ₀ θ) * u.1) := by ext <;> simp [hillLinearOp]

private theorem continuous_hillLinearOp (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    Continuous (hillLinearOp ν P₀ E₀ ρ₀) := by
  have hP : Continuous (charP ν P₀ E₀ ρ₀) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_charP ν P₀ E₀ ρ₀ t).continuousAt
  unfold hillLinearOp
  exact continuous_const.sub ((contDiff_relCurvature.continuous.comp hP).smul continuous_const)

private def hillPair (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ × ℝ :=
  TauCeti.dysonSeriesLeft (hillLinearOp ν P₀ E₀ ρ₀) θ (1, -(deriv E₀ ρ₀ / deriv P₀ ρ₀))

/-- Normalized solution $z(\theta)$ of the damped Hill Cauchy problem
$z''(\theta) - \nu z'(\theta) + K(P_c(\rho_0, \theta)) z(\theta) = 0$ with $z(0) = 1$ and
$z'(0) = -E_0'(\rho_0) / P_0'(\rho_0)$ on $\mathbb{R}$. -/
def charHillZ (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ := (hillPair ν P₀ E₀ ρ₀ θ).1

private theorem hasDerivAt_hillPair (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    HasDerivAt (hillPair ν P₀ E₀ ρ₀)
      ((hillPair ν P₀ E₀ ρ₀ θ).2,
        ν * (hillPair ν P₀ E₀ ρ₀ θ).2 -
          relCurvature (charP ν P₀ E₀ ρ₀ θ) * (hillPair ν P₀ E₀ ρ₀ θ).1) θ :=
  (TauCeti.hasDerivAt_dysonSeriesLeft_apply
    (continuous_hillLinearOp ν P₀ E₀ ρ₀) (1, -(deriv E₀ ρ₀ / deriv P₀ ρ₀)) θ).congr_deriv
    (hillLinearOp_apply ν P₀ E₀ ρ₀ θ _)

private theorem hasDerivAt_hillPair_fst (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    HasDerivAt (charHillZ ν P₀ E₀ ρ₀) (hillPair ν P₀ E₀ ρ₀ θ).2 θ :=
  (hasDerivAt_hillPair ν P₀ E₀ ρ₀ θ).fst

private theorem hasDerivAt_hillPair_snd (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    HasDerivAt (fun t ↦ (hillPair ν P₀ E₀ ρ₀ t).2)
      (ν * (hillPair ν P₀ E₀ ρ₀ θ).2 -
        relCurvature (charP ν P₀ E₀ ρ₀ θ) * charHillZ ν P₀ E₀ ρ₀ θ) θ :=
  (hasDerivAt_hillPair ν P₀ E₀ ρ₀ θ).snd

private theorem deriv_charHillZ_eq_snd (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    deriv (charHillZ ν P₀ E₀ ρ₀) θ = (hillPair ν P₀ E₀ ρ₀ θ).2 :=
  (hasDerivAt_hillPair_fst ν P₀ E₀ ρ₀ θ).deriv

@[simp, grind =] theorem charHillZ_zero (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    charHillZ ν P₀ E₀ ρ₀ 0 = 1 := by simp [charHillZ, hillPair]

@[simp, grind =] theorem deriv_charHillZ_zero (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    deriv (charHillZ ν P₀ E₀ ρ₀) 0 = -(deriv E₀ ρ₀ / deriv P₀ ρ₀) := by
  rw [deriv_charHillZ_eq_snd]; simp [hillPair]

/-- Differentiability of the normalized Hill solution `charHillZ` at every $\theta \in \mathbb{R}$.
-/
theorem hasDerivAt_charHillZ (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    HasDerivAt (charHillZ ν P₀ E₀ ρ₀) (deriv (charHillZ ν P₀ E₀ ρ₀) θ) θ := by
  rw [deriv_charHillZ_eq_snd]; exact hasDerivAt_hillPair_fst ν P₀ E₀ ρ₀ θ

/-- Second-order ODE derivative identity for the normalized Hill solution `charHillZ` at every
$\theta \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_charHillZ (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    HasDerivAt (deriv (charHillZ ν P₀ E₀ ρ₀))
      (ν * deriv (charHillZ ν P₀ E₀ ρ₀) θ -
        relCurvature (charP ν P₀ E₀ ρ₀ θ) * charHillZ ν P₀ E₀ ρ₀ θ) θ := by
  rw [funext (deriv_charHillZ_eq_snd ν P₀ E₀ ρ₀)]; exact hasDerivAt_hillPair_snd ν P₀ E₀ ρ₀ θ

/-- The normalized Hill function `charHillZ` unconditionally solves
$z''(\theta) - \nu z'(\theta) + K(P_c(\rho_0, \theta)) z(\theta) = 0$ on $\mathbb{R}$. -/
theorem charHillZ_hill_eq (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    deriv (deriv (charHillZ ν P₀ E₀ ρ₀)) θ - ν * deriv (charHillZ ν P₀ E₀ ρ₀) θ +
      relCurvature (charP ν P₀ E₀ ρ₀ θ) * charHillZ ν P₀ E₀ ρ₀ θ = 0 := by
  rw [(hasDerivAt_deriv_charHillZ ν P₀ E₀ ρ₀ θ).deriv]; ring

/-- Global uniqueness of solutions to the normalized Hill Cauchy problem on $\mathbb{R}$. -/
theorem eq_charHillZ_of_hasDerivAt {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {ρ₀ : ℝ} {z z' : ℝ → ℝ}
    (hz0 : z 0 = 1) (hz'0 : z' 0 = -(deriv E₀ ρ₀ / deriv P₀ ρ₀))
    (hz : ∀ θ, HasDerivAt z (z' θ) θ)
    (hz' : ∀ θ, HasDerivAt z' (ν * z' θ - relCurvature (charP ν P₀ E₀ ρ₀ θ) * z θ) θ) (θ : ℝ) :
    z θ = charHillZ ν P₀ E₀ ρ₀ θ ∧ z' θ = deriv (charHillZ ν P₀ E₀ ρ₀) θ := by
  let w : ℝ → ℝ × ℝ := fun t ↦ (z t, z' t)
  have hw : ∀ t, HasDerivAt w (hillLinearOp ν P₀ E₀ ρ₀ t (w t)) t := fun t ↦ by
    rw [hillLinearOp_apply]; exact (hz t).prodMk (hz' t)
  have heq := TauCeti.eq_dysonSeriesLeft_apply (continuous_hillLinearOp ν P₀ E₀ ρ₀) hw θ
  rw [show w 0 = (1, -(deriv E₀ ρ₀ / deriv P₀ ρ₀)) by simp [w, hz0, hz'0]] at heq
  exact ⟨congrArg Prod.fst heq,
    (congrArg Prod.snd heq).trans (deriv_charHillZ_eq_snd ν P₀ E₀ ρ₀ θ).symm⟩

/-- When $P_0, E_0 \in C^2(\mathbb{R})$ and $P_0'(\rho_0) \ne 0$, the unnormalized Hill solution and
its derivative equal $P_0'(\rho_0)$ times the normalized Hill solution `charHillZ` and its
derivative. -/
theorem charUnnormalizedHillZ_eq_mul_charHillZ {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ : ℝ}
    (hβ : deriv P₀ ρ₀ ≠ 0) (θ : ℝ) :
    charUnnormalizedHillZ ν P₀ E₀ ρ₀ θ = deriv P₀ ρ₀ * charHillZ ν P₀ E₀ ρ₀ θ ∧
      charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀ θ =
        deriv P₀ ρ₀ * deriv (charHillZ ν P₀ E₀ ρ₀) θ := by
  let β := deriv P₀ ρ₀
  let z : ℝ → ℝ := fun t ↦ β⁻¹ * charUnnormalizedHillZ ν P₀ E₀ ρ₀ t
  let z' : ℝ → ℝ := fun t ↦ β⁻¹ * charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀ t
  have hz : ∀ t, HasDerivAt z (z' t) t := fun t ↦
    (hasDerivAt_charUnnormalizedHillZ hP₀ hE₀ ρ₀ t).const_mul β⁻¹
  have hz' : ∀ t, HasDerivAt z'
      (ν * z' t - relCurvature (charP ν P₀ E₀ ρ₀ t) * z t) t := fun t ↦ by
    refine ((hasDerivAt_charUnnormalizedHillZDeriv hP₀ hE₀ ρ₀ t).const_mul β⁻¹).congr_deriv ?_
    dsimp [z, z']; ring
  obtain ⟨h1, h2⟩ := eq_charHillZ_of_hasDerivAt (by simp [z, β, inv_mul_cancel₀ hβ])
    (by simp [z', β, div_eq_inv_mul]) hz hz' θ
  exact ⟨by simpa [z, β, mul_inv_cancel_left₀ hβ] using congrArg (β * ·) h1,
    by simpa [z', β, mul_inv_cancel_left₀ hβ] using congrArg (β * ·) h2⟩

/-- Unnormalized Hill representation of the characteristic Jacobian for arbitrary
$P_0, E_0 \in C^1(\mathbb{R})$. -/
theorem charJacobian_eq_unnormalizedHill {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ θ : ℝ) :
    charJacobian ν P₀ E₀ ρ₀ θ =
      Real.exp (-ν * θ) *
        ((1 - deriv E₀ ρ₀) * Real.exp (ν * θ) - charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀ θ) := by
  rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀ hE₀ ρ₀ θ, charUnnormalizedHillZDeriv_apply]
  have hexp : Real.exp (-ν * θ) * Real.exp (ν * θ) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (1 - deriv E₀ ρ₀ + charETilde ν P₀ E₀ ρ₀ θ) * hexp.symm

/-- Exact global Hill representation of the characteristic Jacobian: when
$P_0, E_0 \in C^2(\mathbb{R})$ and $P_0'(\rho_0) \ne 0$, setting
$\lambda_0 = (1 - E_0'(\rho_0)) / P_0'(\rho_0)$, one has
$J(\rho_0, \theta) = P_0'(\rho_0) e^{-\nu \theta} (\lambda_0 e^{\nu \theta} - z'(\theta))$ for all
$\theta \in \mathbb{R}$. -/
theorem charJacobian_eq_hill {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ : ℝ}
    (hβ : deriv P₀ ρ₀ ≠ 0) (θ : ℝ) :
    charJacobian ν P₀ E₀ ρ₀ θ =
      deriv P₀ ρ₀ * Real.exp (-ν * θ) *
        (((1 - deriv E₀ ρ₀) / deriv P₀ ρ₀) * Real.exp (ν * θ) -
          deriv (charHillZ ν P₀ E₀ ρ₀) θ) := by
  rw [charJacobian_eq_unnormalizedHill (hP₀.of_le one_le_two) (hE₀.of_le one_le_two) ρ₀ θ,
    (charUnnormalizedHillZ_eq_mul_charHillZ hP₀ hE₀ hβ θ).2]; field_simp [hβ]

private theorem charPTilde_charETilde_eq_hill {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ θ : ℝ} (hβ : deriv P₀ ρ₀ ≠ 0) :
    charPTilde ν P₀ E₀ ρ₀ θ = deriv P₀ ρ₀ * charHillZ ν P₀ E₀ ρ₀ θ / Real.exp (ν * θ) ∧
      charETilde ν P₀ E₀ ρ₀ θ =
        -(deriv P₀ ρ₀ * deriv (charHillZ ν P₀ E₀ ρ₀) θ) / Real.exp (ν * θ) := by
  obtain ⟨hZ, hZd⟩ := charUnnormalizedHillZ_eq_mul_charHillZ (ν := ν) hP₀ hE₀ hβ θ
  rw [charUnnormalizedHillZ_apply] at hZ; rw [charUnnormalizedHillZDeriv_apply] at hZd
  have hexp : Real.exp (ν * θ) ≠ 0 := (Real.exp_pos _).ne'
  exact ⟨eq_div_of_mul_eq hexp (by linarith), eq_div_of_mul_eq hexp (by linarith)⟩

private theorem one_sub_charD_eq {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ θ : ℝ}
    (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0) :
    1 - charD ν P₀ E₀ ρ₀ θ = (1 - deriv E₀ ρ₀) / charJacobian ν P₀ E₀ ρ₀ θ := by
  have hJE := charETilde_sub_charJacobian (ν := ν)
    (hP₀.of_le one_le_two) (hE₀.of_le one_le_two) ρ₀ θ
  simp only [charD_def]; field_simp [hJ]; linarith

/-- Away from $J(\rho_0, \theta) = 0$ and $z(\theta) = 0$, the ratio $u = D_c / Q_c$ along a
characteristic satisfies $D_c / Q_c = -z'(\theta) / z(\theta)$. -/
theorem charD_div_charQ_eq_neg_deriv_charHillZ_div {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ θ : ℝ}
    (hβ : deriv P₀ ρ₀ ≠ 0) (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0)
    (hz : charHillZ ν P₀ E₀ ρ₀ θ ≠ 0) :
    charD ν P₀ E₀ ρ₀ θ / charQ ν P₀ E₀ ρ₀ θ =
      -deriv (charHillZ ν P₀ E₀ ρ₀) θ / charHillZ ν P₀ E₀ ρ₀ θ := by
  obtain ⟨hPt, hEt⟩ := charPTilde_charETilde_eq_hill (ν := ν) hP₀ hE₀ (θ := θ) hβ
  simp only [charD_def, charQ_def, hPt, hEt]; field_simp [hβ, hJ, hz, (Real.exp_pos (ν * θ)).ne']

/-- Away from $J(\rho_0, \theta) = 0$ and $z(\theta) = 0$, the auxiliary variable
$\lambda = (1 - D_c) / Q_c$ along a characteristic satisfies
$(1 - D_c) / Q_c = (\lambda_0 / z(\theta)) e^{\nu \theta}$ with
$\lambda_0 = (1 - E_0'(\rho_0)) / P_0'(\rho_0)$. -/
theorem one_sub_charD_div_charQ_eq_hill {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ θ : ℝ}
    (hβ : deriv P₀ ρ₀ ≠ 0) (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0)
    (hz : charHillZ ν P₀ E₀ ρ₀ θ ≠ 0) :
    (1 - charD ν P₀ E₀ ρ₀ θ) / charQ ν P₀ E₀ ρ₀ θ =
      (((1 - deriv E₀ ρ₀) / deriv P₀ ρ₀) / charHillZ ν P₀ E₀ ρ₀ θ) * Real.exp (ν * θ) := by
  rw [one_sub_charD_eq hP₀ hE₀ hJ]
  simp only [charQ_def, (charPTilde_charETilde_eq_hill (ν := ν) hP₀ hE₀ (θ := θ) hβ).1]
  field_simp [hβ, hJ, hz, (Real.exp_pos (ν * θ)).ne']

/-- Away from $J(\rho_0, \theta) = 0$ and $E_0'(\rho_0) = 1$, the density-gradient ratio
$D_c / (1 - D_c)$ satisfies $D_c / (1 - D_c) = -(z'(\theta) / \lambda_0) e^{-\nu \theta}$ with
$\lambda_0 = (1 - E_0'(\rho_0)) / P_0'(\rho_0)$. -/
theorem charD_div_one_sub_charD_eq_hill {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ θ : ℝ}
    (hβ : deriv P₀ ρ₀ ≠ 0) (hα : deriv E₀ ρ₀ ≠ 1)
    (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0) :
    charD ν P₀ E₀ ρ₀ θ / (1 - charD ν P₀ E₀ ρ₀ θ) =
      -(deriv (charHillZ ν P₀ E₀ ρ₀) θ / ((1 - deriv E₀ ρ₀) / deriv P₀ ρ₀)) *
        Real.exp (-ν * θ) := by
  rw [one_sub_charD_eq hP₀ hE₀ hJ]
  simp only [charD_def, (charPTilde_charETilde_eq_hill (ν := ν) hP₀ hE₀ (θ := θ) hβ).2,
    neg_mul, Real.exp_neg]
  field_simp [hβ, sub_ne_zero.2 hα.symm, hJ, (Real.exp_pos (ν * θ)).ne']

/-! ### Hill-equation finite-time blow-up criterion and dichotomy -/

private theorem charPTilde_ne_zero_or_charETilde_ne_zero_of_charJacobian_eq_zero
    {ν : ℝ} {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    {ρ₀ T : ℝ} (hJ : charJacobian ν P₀ E₀ ρ₀ T = 0) :
    charPTilde ν P₀ E₀ ρ₀ T ≠ 0 ∨ charETilde ν P₀ E₀ ρ₀ T ≠ 0 := by
  by_contra hboth; push Not at hboth; obtain ⟨hPtT, hEtT⟩ := hboth
  let f : ℝ → ℝ × ℝ := fun t ↦ (charPTilde ν P₀ E₀ ρ₀ t, charETilde ν P₀ E₀ ρ₀ t)
  let f' : ℝ → ℝ × ℝ := fun t ↦
    (-charETilde ν P₀ E₀ ρ₀ t - ν * charPTilde ν P₀ E₀ ρ₀ t,
      relCurvature (charP ν P₀ E₀ ρ₀ t) * charPTilde ν P₀ E₀ ρ₀ t)
  let a := min 0 T; let b := max 0 T
  have hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t := fun t _ ↦ by
    obtain ⟨h1, h2⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t
    exact (h1.prodMk h2).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc a b, ‖f' t‖ ≤ (|ν| + 1) * ‖f t‖ := fun t _ ↦ by
    simp only [f, f', Prod.norm_def, Real.norm_eq_abs]
    set M := max |charPTilde ν P₀ E₀ ρ₀ t| |charETilde ν P₀ E₀ ρ₀ t|
    have hPt_le : |charPTilde ν P₀ E₀ ρ₀ t| ≤ M := le_max_left _ _
    have hEt_le : |charETilde ν P₀ E₀ ρ₀ t| ≤ M := le_max_right _ _
    refine max_le ?_ ?_
    · have htri : |-charETilde ν P₀ E₀ ρ₀ t - ν * charPTilde ν P₀ E₀ ρ₀ t| ≤
          |charETilde ν P₀ E₀ ρ₀ t| + |ν| * |charPTilde ν P₀ E₀ ρ₀ t| := by
        simpa [sub_eq_add_neg, abs_mul] using
          abs_add_le (-charETilde ν P₀ E₀ ρ₀ t) (-(ν * charPTilde ν P₀ E₀ ρ₀ t))
      nlinarith [abs_nonneg ν]
    · rw [abs_mul, abs_of_nonneg (relCurvature_pos _).le]
      nlinarith [relCurvature_le_one (charP ν P₀ E₀ ρ₀ t), abs_nonneg ν,
        abs_nonneg (charPTilde ν P₀ E₀ ρ₀ t)]
  have hf0 := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hf hbound
    ⟨min_le_right 0 T, le_max_right 0 T⟩ (by simp [f, hPtT, hEtT]) 0
    ⟨min_le_left 0 T, le_max_left 0 T⟩
  have hE0' : deriv E₀ ρ₀ = 0 := by simpa [f] using congrArg Prod.snd hf0
  linarith [charJacobian_eq_one_sub_deriv_add_charETilde (ν := ν)
    (hP₀.of_le one_le_two) (hE₀.of_le one_le_two) ρ₀ T]

private theorem blowup_of_charJacobian_eq_zero {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ θStar : ℝ}
    (hθStar : 0 < θStar) (hJ0 : charJacobian ν P₀ E₀ ρ₀ θStar = 0) :
    (¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Icc 0 θStar) P E) ∧
      ∃ TStar ∈ Ioc 0 θStar,
        (∀ θ ∈ Ico 0 TStar, 0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
        Tendsto (fun θ ↦ charQ ν P₀ E₀ ρ₀ θ ^ 2 + charD ν P₀ E₀ ρ₀ θ ^ 2) (𝓝[<] TStar) atTop := by
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le one_le_two
  have hno := not_isC1PlasmaSolution_of_charJacobian_eq_zero hP₀1 hE₀1 hθStar.le hJ0
    (charPTilde_ne_zero_or_charETilde_ne_zero_of_charJacobian_eq_zero hP₀ hE₀ hJ0)
  let J : ℝ → ℝ := charJacobian ν P₀ E₀ ρ₀
  have hJ_cont : Continuous J :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_charJacobian hP₀ hE₀ ρ₀ t).continuousAt
  let Zset : Set ℝ := Icc 0 θStar ∩ J ⁻¹' {0}
  have hZ_closed : IsClosed Zset := isClosed_Icc.inter (isClosed_singleton.preimage hJ_cont)
  have hZ_bdd : BddBelow Zset := ⟨0, fun t ht ↦ ht.1.1⟩
  let TStar := sInf Zset
  have hT_mem : TStar ∈ Zset := hZ_closed.csInf_mem ⟨θStar, ⟨hθStar.le, le_rfl⟩, hJ0⟩ hZ_bdd
  have hJT : J TStar = 0 := hT_mem.2
  have hJ_at0 : J 0 = 1 := charJacobian_zero hP₀1 hE₀1 ρ₀
  have hT_pos : 0 < TStar := lt_of_le_of_ne hT_mem.1.1 fun h0 ↦ by
    rw [← h0, hJ_at0] at hJT; norm_num at hJT
  have hJ_pos_before : ∀ θ ∈ Ico 0 TStar, 0 < J θ := fun θ hθ ↦ by
    by_contra hle; push Not at hle
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hθ.1 hJ_cont.continuousOn
      ⟨hle, by linarith [hJ_at0]⟩
    have hcZ : c ∈ Zset := ⟨⟨hc_mem.1, hc_mem.2.trans (hθ.2.le.trans hT_mem.1.2)⟩, hc0⟩
    linarith [csInf_le hZ_bdd hcZ, hc_mem.2, hθ.2]
  let num : ℝ → ℝ := fun t ↦ charPTilde ν P₀ E₀ ρ₀ t ^ 2 + charETilde ν P₀ E₀ ρ₀ t ^ 2
  have hnum_pos : 0 < num TStar := by
    rcases charPTilde_ne_zero_or_charETilde_ne_zero_of_charJacobian_eq_zero hP₀ hE₀ hJT with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hPt_cont : Continuous (charPTilde ν P₀ E₀ ρ₀) :=
    continuous_iff_continuousAt.2 fun t ↦
      (hasDerivAt_charPTilde_charETilde hP₀ hE₀ ρ₀ t).1.continuousAt
  have hEt_cont : Continuous (charETilde ν P₀ E₀ ρ₀) :=
    continuous_iff_continuousAt.2 fun t ↦
      (hasDerivAt_charPTilde_charETilde hP₀ hE₀ ρ₀ t).2.continuousAt
  have hnum_lim : Tendsto num (𝓝[<] TStar) (𝓝 (num TStar)) :=
    ((hPt_cont.pow 2).add (hEt_cont.pow 2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hJ2_gt : Tendsto (fun t ↦ J t ^ 2) (𝓝[<] TStar) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← show J TStar ^ 2 = 0 by simp [hJT]]
      exact (Continuous.pow hJ_cont 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Ioi.mem_nhds hT_pos] with t ht0 htT
      exact sq_pos_of_pos (hJ_pos_before t ⟨ht0.le, htT⟩)
  have hprod_top : Tendsto (fun t ↦ num t * (J t ^ 2)⁻¹) (𝓝[<] TStar) atTop :=
    Tendsto.pos_mul_atTop hnum_pos hnum_lim (tendsto_inv_nhdsGT_zero.comp hJ2_gt)
  rw [show (fun t ↦ num t * (J t ^ 2)⁻¹) =
    fun t ↦ charQ ν P₀ E₀ ρ₀ t ^ 2 + charD ν P₀ E₀ ρ₀ t ^ 2 by
      ext t; simp only [num, J, charQ_def, charD_def, div_pow]; ring] at hprod_top
  exact ⟨hno, TStar, ⟨hT_pos, hT_mem.1.2⟩, hJ_pos_before, hprod_top⟩

/-- Pointwise Hill-equation blow-up criterion: if $P_0, E_0 \in C^2(\mathbb{R})$ and at some point
$\rho_0 \in \mathbb{R}$ with $P_0'(\rho_0) \ne 0$ there exists $\theta_* > 0$ such that
$z'(\theta_*) = \lambda_0 e^{\nu \theta_*}$ where $\lambda_0 = (1 - E_0'(\rho_0)) / P_0'(\rho_0)$,
then no $C^1$ plasma solution exists on $\mathbb{R} \times [0, \theta_*]$ and there is a first
blow-up time $T_* \in (0, \theta_*]$ at which $Q_c^2 + D_c^2 \to +\infty$ from below. -/
theorem not_isC1PlasmaSolution_of_hill_root {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ θStar : ℝ}
    (hβ : deriv P₀ ρ₀ ≠ 0) (hθStar : 0 < θStar)
    (hroot : deriv (charHillZ ν P₀ E₀ ρ₀) θStar =
      ((1 - deriv E₀ ρ₀) / deriv P₀ ρ₀) * Real.exp (ν * θStar)) :
    (¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Icc 0 θStar) P E) ∧
      ∃ TStar ∈ Ioc 0 θStar,
        (∀ θ ∈ Ico 0 TStar, 0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
        Tendsto (fun θ ↦ charQ ν P₀ E₀ ρ₀ θ ^ 2 + charD ν P₀ E₀ ρ₀ θ ^ 2) (𝓝[<] TStar) atTop :=
  blowup_of_charJacobian_eq_zero hP₀ hE₀ hθStar
    (by rw [charJacobian_eq_hill hP₀ hE₀ hβ θStar, hroot, sub_self, mul_zero])

/-- Unrestricted equivalence between absence of positive roots of the unnormalized Hill derivative
equation $Z'(\theta) = (1 - E_0'(\rho_0)) e^{\nu \theta}$ and global positivity of the
characteristic Jacobian on $\mathbb{R} \times [0, \infty)$ for arbitrary
$P_0, E_0 \in C^2(\mathbb{R})$. -/
theorem unnormalizedHill_global_iff {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) :
    (∀ ρ₀, ∀ θ > 0,
        charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀ θ ≠ (1 - deriv E₀ ρ₀) * Real.exp (ν * θ)) ↔
      ∀ ρ₀, ∀ θ ≥ 0, 0 < charJacobian ν P₀ E₀ ρ₀ θ := by
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le one_le_two
  constructor
  · intro hno ρ₀ θ hθ
    rcases eq_or_lt_of_le hθ with rfl | hθ_pos
    · rw [charJacobian_zero hP₀1 hE₀1 ρ₀]; exact zero_lt_one
    · by_contra hle; push Not at hle
      let J : ℝ → ℝ := charJacobian ν P₀ E₀ ρ₀
      have hJ_cont : Continuous J :=
        continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_charJacobian hP₀ hE₀ ρ₀ t).continuousAt
      have hJ0 : J 0 = 1 := charJacobian_zero hP₀1 hE₀1 ρ₀
      obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hθ_pos.le hJ_cont.continuousOn
        ⟨hle, by linarith⟩
      have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1 fun hc ↦ by
        rw [← hc, hJ0] at hc0; norm_num at hc0
      have hJc := charJacobian_eq_unnormalizedHill (ν := ν) hP₀1 hE₀1 ρ₀ c
      change J c = _ at hJc; rw [hc0] at hJc
      have hsub := (mul_eq_zero.mp hJc.symm).resolve_left (Real.exp_pos _).ne'
      exact hno ρ₀ c hc_pos (sub_eq_zero.mp hsub).symm
  · intro hpos ρ₀ θ hθ hroot
    have hJpos : 0 < charJacobian ν P₀ E₀ ρ₀ θ := hpos ρ₀ θ hθ.le
    rw [charJacobian_eq_unnormalizedHill hP₀1 hE₀1 ρ₀ θ, hroot, sub_self, mul_zero] at hJpos
    exact lt_irrefl 0 hJpos

/-- Hill-equation dichotomy between finite-time gradient blow-up and global $C^2$ smoothness:
for $P_0, E_0 \in C^2(\mathbb{R})$ with $P_0'(\rho_0) \ne 0$ everywhere, either some characteristic
admits a positive root $\theta_* > 0$ of $z'(\theta_*) = \lambda_0 e^{\nu \theta_*}$ (causing
finite-time gradient catastrophe on $[0, \theta_*]$), or no such root exists and the Cauchy problem
admits a global classical $C^2$ solution on $\mathbb{R} \times [0, \infty)$. -/
theorem hill_blowup_dichotomy {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (hβ : ∀ ρ₀, deriv P₀ ρ₀ ≠ 0) :
    (∃ ρ₀ : ℝ, ∃ θStar > 0,
        deriv (charHillZ ν P₀ E₀ ρ₀) θStar =
          ((1 - deriv E₀ ρ₀) / deriv P₀ ρ₀) * Real.exp (ν * θStar) ∧
        (¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Icc 0 θStar) P E) ∧
        ∃ TStar ∈ Ioc 0 θStar,
          (∀ θ ∈ Ico 0 TStar, 0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
          Tendsto (fun θ ↦ charQ ν P₀ E₀ ρ₀ θ ^ 2 + charD ν P₀ E₀ ρ₀ θ ^ 2)
            (𝓝[<] TStar) atTop) ∨
      ((∀ ρ₀ : ℝ, ∀ θ > 0,
          deriv (charHillZ ν P₀ E₀ ρ₀) θ ≠
            ((1 - deriv E₀ ρ₀) / deriv P₀ ρ₀) * Real.exp (ν * θ)) ∧
        ∃ P E : ℝ × ℝ → ℝ, IsClassicalPlasmaSolution ν P₀ E₀ (Ici 0) P E) := by
  by_cases hex : ∃ ρ₀ : ℝ, ∃ θStar > 0,
      deriv (charHillZ ν P₀ E₀ ρ₀) θStar =
        ((1 - deriv E₀ ρ₀) / deriv P₀ ρ₀) * Real.exp (ν * θStar)
  · left; obtain ⟨ρ₀, θStar, hθStar, hroot⟩ := hex
    obtain ⟨hno, hTStar⟩ := not_isC1PlasmaSolution_of_hill_root hP₀ hE₀ (hβ ρ₀) hθStar hroot
    exact ⟨ρ₀, θStar, hθStar, hroot, hno, hTStar⟩
  · right; push Not at hex
    have hno_unnorm : ∀ ρ₀, ∀ θ > 0,
        charUnnormalizedHillZDeriv ν P₀ E₀ ρ₀ θ ≠
          (1 - deriv E₀ ρ₀) * Real.exp (ν * θ) := fun ρ₀ θ hθ hEq ↦ by
      have hβ0 := hβ ρ₀
      rw [(charUnnormalizedHillZ_eq_mul_charHillZ hP₀ hE₀ hβ0 θ).2] at hEq
      exact hex ρ₀ θ hθ (by field_simp [hβ0]; linarith)
    obtain ⟨P, E, hsol, -⟩ := exists_classicalPlasmaSolution_Ici_of_charJacobian_pos hP₀ hE₀
      ((unnormalizedHill_global_iff hP₀ hE₀).mp hno_unnorm)
    exact ⟨hex, P, E, hsol⟩

/-! ### Global smoothness and uniform stabilization of small deviations -/

/-- Explicit small-perturbation radius
$\varepsilon(\nu) = \min\!\bigl(\tfrac{1}{4},\, \sqrt{\nu / (6 (1 + \nu^2))}\bigr)$ guaranteeing
global $C^2$ smoothness and asymptotic stabilization of the Cauchy problem for $\nu > 0$. -/
def smallDeviationRadius (ν : ℝ) : ℝ := min (1 / 4) √(ν / (6 * (1 + ν ^ 2)))

theorem smallDeviationRadius_def :
    smallDeviationRadius = fun ν ↦ min (1 / 4) √(ν / (6 * (1 + ν ^ 2))) := by rfl

@[grind =] theorem smallDeviationRadius_apply (ν : ℝ) :
    smallDeviationRadius ν = min (1 / 4) √(ν / (6 * (1 + ν ^ 2))) := by rfl

@[simp, grind =] theorem smallDeviationRadius_pos_iff (ν : ℝ) :
    0 < smallDeviationRadius ν ↔ 0 < ν := by
  rw [smallDeviationRadius_apply, lt_min_iff]
  refine ⟨fun ⟨_, hsq⟩ ↦ ?_,
    fun hν ↦ ⟨by norm_num, Real.sqrt_pos.mpr (div_pos hν (by positivity))⟩⟩
  exact (div_pos_iff_of_pos_right (by positivity : 0 < 6 * (1 + ν ^ 2))).mp (Real.sqrt_pos.mp hsq)

private theorem charP_sq_and_one_sub_relCurvature_le {ν ε : ℝ} (hν : 0 ≤ ν)
    (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) {P₀ E₀ : ℝ → ℝ} {ρ₀ θ : ℝ}
    (hPE0 : P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2 ≤ ε ^ 2) (hθ : 0 ≤ θ) :
    charP ν P₀ E₀ ρ₀ θ ^ 2 ≤ (5 / 4 : ℝ) * ε ^ 2 ∧
      1 - relCurvature (charP ν P₀ E₀ ρ₀ θ) ≤ 2 * ε ^ 2 := by
  have hsqrt0 : √(1 + P₀ ρ₀ ^ 2) ≤ 1 + P₀ ρ₀ ^ 2 / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (P₀ ρ₀ ^ 2)]⟩
  have hE_le : charEnergy (charP ν P₀ E₀ ρ₀ θ) (charE ν P₀ E₀ ρ₀ θ) ≤ 2 + ε ^ 2 := by
    have h1 := charEnergy_char_le hν P₀ E₀ ρ₀ hθ; rw [charEnergy_apply (P₀ ρ₀)] at h1; linarith
  have hsqrtP : √(1 + charP ν P₀ E₀ ρ₀ θ ^ 2) ≤ 1 + ε ^ 2 / 2 := by
    rw [charEnergy_apply] at hE_le; linarith [sq_nonneg (charE ν P₀ E₀ ρ₀ θ)]
  have h1P2 : 1 + charP ν P₀ E₀ ρ₀ θ ^ 2 ≤ (1 + ε ^ 2 / 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtP 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  have hP2 : charP ν P₀ E₀ ρ₀ θ ^ 2 ≤ (5 / 4 : ℝ) * ε ^ 2 := by nlinarith [sq_nonneg ε]
  exact ⟨hP2, by nlinarith [one_sub_relCurvature_le (charP ν P₀ E₀ ρ₀ θ), sq_nonneg ε]⟩

private theorem charP_sq_add_charE_sq_le_exp {ν ε : ℝ} (hν : 0 < ν)
    (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) {P₀ E₀ : ℝ → ℝ} {ρ₀ θ : ℝ}
    (hPE0 : P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2 ≤ ε ^ 2) (hθ : 0 ≤ θ) :
    charP ν P₀ E₀ ρ₀ θ ^ 2 + charE ν P₀ E₀ ρ₀ θ ^ 2 ≤
      6 * ε ^ 2 * Real.exp (-(ν / (16 * (1 + ν ^ 2)) * θ)) := by
  let c₁ := ν / (4 * (1 + ν ^ 2))
  have hc₁_pos : 0 < c₁ := div_pos hν (by positivity)
  have hc₁_le4 : c₁ ≤ 1 / 4 := by
    dsimp [c₁]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (ν - 1)]
  have hc₁_leν : c₁ ≤ ν / 4 := by
    dsimp [c₁]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg ν]
  have hc₁ν2 : c₁ * ν ^ 2 ≤ ν / 4 := by
    dsimp [c₁]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ν]
  let Pc : ℝ → ℝ := charP ν P₀ E₀ ρ₀; let Ec : ℝ → ℝ := charE ν P₀ E₀ ρ₀
  let M : ℝ → ℝ := fun t ↦ charEnergy (Pc t) (Ec t) - 2 + 2 * c₁ * Pc t * Ec t
  let M' : ℝ → ℝ := fun t ↦ -2 * ν * Pc t * relVelocity (Pc t) +
    2 * c₁ * ((-Ec t - ν * Pc t) * Ec t + Pc t * relVelocity (Pc t))
  have hM_der : ∀ s ∈ Ici (0 : ℝ), HasDerivAt M (M' s) s := fun s _ ↦ by
    have hE := (hasDerivAt_charEnergy_char ν P₀ E₀ ρ₀ s).sub_const 2
    have hmul := (hasDerivAt_charP ν P₀ E₀ ρ₀ s).mul (hasDerivAt_charE ν P₀ E₀ ρ₀ s)
    have hfun : (fun t ↦ 2 * c₁ * Pc t * Ec t) = fun t ↦ (2 * c₁) * (Pc t * Ec t) :=
      funext fun _ ↦ by ring
    exact hE.add (hfun ▸ (hmul.const_mul (2 * c₁)).congr_deriv (by ring))
  have hγ_bounds : ∀ s ∈ Ici (0 : ℝ), 1 ≤ lorentzGamma (Pc s) ∧ lorentzGamma (Pc s) ≤ 2 ∧
      (1 / 3 : ℝ) * Pc s ^ 2 ≤ lorentzGamma (Pc s) - 1 ∧
      lorentzGamma (Pc s) - 1 ≤ (1 / 2 : ℝ) * Pc s ^ 2 := fun s hs ↦ by
    have hPs2 := (charP_sq_and_one_sub_relCurvature_le hν.le hε0 hε4 hPE0 hs).1
    have hg1 : 1 ≤ lorentzGamma (Pc s) := one_le_lorentzGamma (Pc s)
    have hg2 : lorentzGamma (Pc s) ≤ 2 := by
      rw [lorentzGamma_apply]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg ε]⟩
    have hprod : (lorentzGamma (Pc s) - 1) * (lorentzGamma (Pc s) + 1) = Pc s ^ 2 := by
      nlinarith [lorentzGamma_sq (Pc s)]
    exact ⟨hg1, hg2, by nlinarith [sub_nonneg.2 hg1], by nlinarith [sub_nonneg.2 hg1]⟩
  have hM_bounds : ∀ s ∈ Ici (0 : ℝ),
      (1 / 3 : ℝ) * (Pc s ^ 2 + Ec s ^ 2) ≤ M s ∧ M s ≤ 2 * (Pc s ^ 2 + Ec s ^ 2) := fun s hs ↦ by
    obtain ⟨-, -, hlo, hhi⟩ := hγ_bounds s hs
    have habs1 : -(c₁ * (Pc s ^ 2 + Ec s ^ 2)) ≤ 2 * c₁ * Pc s * Ec s := by
      nlinarith [sq_nonneg (Pc s + Ec s), hc₁_pos]
    have habs2 : 2 * c₁ * Pc s * Ec s ≤ c₁ * (Pc s ^ 2 + Ec s ^ 2) := by
      nlinarith [sq_nonneg (Pc s - Ec s), hc₁_pos]
    rw [show M s = 2 * (lorentzGamma (Pc s) - 1) + Ec s ^ 2 + 2 * c₁ * Pc s * Ec s by
      dsimp [M]; rw [charEnergy_apply, lorentzGamma_apply]; ring]
    exact ⟨by nlinarith [sq_nonneg (Pc s), sq_nonneg (Ec s)],
      by nlinarith [sq_nonneg (Pc s), sq_nonneg (Ec s)]⟩
  have hM_le : ∀ s ∈ Ici (0 : ℝ), M' s ≤ -(c₁ / 2) * M s := fun s hs ↦ by
    obtain ⟨hg1, hg2, -⟩ := hγ_bounds s hs
    have hpv : (1 / 2 : ℝ) * Pc s ^ 2 ≤ Pc s * relVelocity (Pc s) := by
      rw [relVelocity_eq_div_lorentzGamma, ← mul_div_assoc, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (Pc s)]
    have hP2_nn : 0 ≤ Pc s ^ 2 := sq_nonneg _
    have hterm1 : -2 * (ν - c₁) * (Pc s * relVelocity (Pc s)) ≤ -(ν - c₁) * Pc s ^ 2 := by
      nlinarith [sub_nonneg.2 hpv]
    rw [show M' s = -2 * (ν - c₁) * (Pc s * relVelocity (Pc s)) -
      2 * c₁ * Ec s ^ 2 - 2 * c₁ * ν * Pc s * Ec s by dsimp [M']; ring]
    nlinarith [(hM_bounds s hs).2, mul_nonneg hc₁_pos.le (sq_nonneg (Ec s + ν * Pc s)),
      mul_le_mul_of_nonneg_right hc₁ν2 hP2_nn, mul_le_mul_of_nonneg_right hc₁_leν hP2_nn]
  have hdecay := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hM_der hM_le hθ
  have hM0 : M 0 ≤ 2 * ε ^ 2 := by
    have hb0 := (hM_bounds 0 self_mem_Ici).2; simp only [Pc, Ec, charP_zero, charE_zero] at hb0
    linarith
  simp only [sub_zero] at hdecay
  have h1 : Pc θ ^ 2 + Ec θ ^ 2 ≤ 6 * ε ^ 2 * Real.exp (-(c₁ / 2 * θ)) := by
    nlinarith [(hM_bounds θ hθ).1,
      mul_le_mul_of_nonneg_right hM0 (Real.exp_pos (-(c₁ / 2 * θ))).le]
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have h1ν : 1 + ν ^ 2 ≠ 0 := by positivity
  have hq : c₁ / 2 * θ = 2 * (ν / (16 * (1 + ν ^ 2)) * θ) := by dsimp [c₁]; field_simp [h1ν]; ring
  linarith [hq, show 0 ≤ ν / (16 * (1 + ν ^ 2)) * θ from mul_nonneg (by positivity) hθ]

private theorem charPTilde_sq_add_charETilde_sq_le_exp {ν ε : ℝ} (hν : 0 < ν)
    (hε0 : 0 ≤ ε) (hε : ε ≤ smallDeviationRadius ν) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ θ : ℝ}
    (hPE0 : P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2 ≤ ε ^ 2)
    (hQD0 : deriv P₀ ρ₀ ^ 2 + deriv E₀ ρ₀ ^ 2 ≤ ε ^ 2) (hθ : 0 ≤ θ) :
    charPTilde ν P₀ E₀ ρ₀ θ ^ 2 + charETilde ν P₀ E₀ ρ₀ θ ^ 2 ≤
      4 * ε ^ 2 * Real.exp (-(ν / (16 * (1 + ν ^ 2)) * θ)) := by
  let c := ν / (2 * (1 + ν ^ 2))
  rw [smallDeviationRadius_apply, le_min_iff] at hε; obtain ⟨hε4, hε_sq_rt⟩ := hε
  have hε2_bound : ε ^ 2 ≤ ν / (6 * (1 + ν ^ 2)) := by
    have hsq := pow_le_pow_left₀ hε0 hε_sq_rt 2; rwa [Real.sq_sqrt (by positivity)] at hsq
  have h1ν : 1 + ν ^ 2 ≠ 0 := by positivity
  have hc_eq : c = 3 * (ν / (6 * (1 + ν ^ 2))) := by dsimp [c]; field_simp [h1ν]; ring
  have h3ε2 : 3 * ε ^ 2 ≤ c := by linarith
  have hc_pos : 0 < c := div_pos hν (by positivity)
  have hc_le4 : c ≤ 1 / 4 := by
    dsimp [c]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (ν - 1)]
  have hc_le_ν2 : c ≤ ν / 2 := by
    dsimp [c]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg ν]
  have h1cν_lo : 1 ≤ 1 + c * ν := le_add_of_nonneg_right (by positivity)
  have h1cν_hi : 1 + c * ν ≤ 3 / 2 := by
    dsimp [c]; rw [div_mul_eq_mul_div]
    have hle : ν * ν / (2 * (1 + ν ^ 2)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  let Pt : ℝ → ℝ := charPTilde ν P₀ E₀ ρ₀; let Et : ℝ → ℝ := charETilde ν P₀ E₀ ρ₀
  let L : ℝ → ℝ := fun t ↦ Pt t ^ 2 + 2 * c * Pt t * Et t + (1 + c * ν) * Et t ^ 2
  let L' : ℝ → ℝ := fun t ↦ 2 * Pt t * (-Et t - ν * Pt t) +
    2 * c * ((-Et t - ν * Pt t) * Et t + Pt t * (relCurvature (charP ν P₀ E₀ ρ₀ t) * Pt t)) +
    2 * (1 + c * ν) * Et t * (relCurvature (charP ν P₀ E₀ ρ₀ t) * Pt t)
  have hL_der : ∀ s ∈ Ici (0 : ℝ), HasDerivAt L (L' s) s := fun s _ ↦ by
    obtain ⟨hP, hE⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ s
    have hfun : (fun t ↦ 2 * c * Pt t * Et t) = fun t ↦ (2 * c) * (Pt t * Et t) :=
      funext fun _ ↦ by ring
    exact (((hP.pow 2).add (hfun ▸ (hP.mul hE).const_mul (2 * c))).add
      ((hE.pow 2).const_mul (1 + c * ν))).congr_deriv (by dsimp [L']; norm_num; ring)
  have hL_bounds : ∀ s,
      (1 / 2 : ℝ) * (Pt s ^ 2 + Et s ^ 2) ≤ L s ∧ L s ≤ 2 * (Pt s ^ 2 + Et s ^ 2) := fun s ↦ by
    have habs1 : -(c * (Pt s ^ 2 + Et s ^ 2)) ≤ 2 * c * Pt s * Et s := by
      nlinarith [sq_nonneg (Pt s + Et s), hc_pos]
    have habs2 : 2 * c * Pt s * Et s ≤ c * (Pt s ^ 2 + Et s ^ 2) := by
      nlinarith [sq_nonneg (Pt s - Et s), hc_pos]
    dsimp [L]; exact ⟨by nlinarith [sq_nonneg (Pt s), sq_nonneg (Et s)],
      by nlinarith [sq_nonneg (Pt s), sq_nonneg (Et s)]⟩
  have hL_le : ∀ s ∈ Ici (0 : ℝ), L' s ≤ -(c / 2) * L s := fun s hs ↦ by
    set Ks := relCurvature (charP ν P₀ E₀ ρ₀ s)
    have h1_sub_K : 0 ≤ 1 - Ks := sub_nonneg.2 (relCurvature_le_one _)
    have hK_dev : 1 - Ks ≤ 2 * ε ^ 2 :=
      (charP_sq_and_one_sub_relCurvature_le hν.le hε0 hε4 hPE0 hs).2
    set α := (1 + c * ν) * (1 - Ks)
    have hcoeffP : -2 * (ν - c * Ks) ≤ -2 * c := by
      nlinarith [relCurvature_le_one (charP ν P₀ E₀ ρ₀ s)]
    have hα0 : 0 ≤ α := mul_nonneg (by positivity) h1_sub_K
    have hαc : α ≤ c := by dsimp [α]; nlinarith
    have hpert : -2 * α * (Pt s * Et s) ≤ c * (Pt s ^ 2 + Et s ^ 2) := by
      nlinarith [sq_nonneg (Pt s + Et s), sq_nonneg (Pt s), sq_nonneg (Et s)]
    rw [show L' s = -2 * (ν - c * Ks) * Pt s ^ 2 - 2 * c * Et s ^ 2 - 2 * α * (Pt s * Et s) by
      dsimp [L', Ks, α]; ring]
    nlinarith [mul_le_mul_of_nonneg_right hcoeffP (sq_nonneg (Pt s)), (hL_bounds s).2]
  have hdecay := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hL_der hL_le hθ
  have hL0 : L 0 ≤ 2 * ε ^ 2 := by
    have hb0 := (hL_bounds 0).2
    simp only [Pt, Et, charPTilde_zero, charETilde_zero] at hb0; linarith
  simp only [sub_zero] at hdecay
  have h1 : Pt θ ^ 2 + Et θ ^ 2 ≤ 4 * ε ^ 2 * Real.exp (-(c / 2 * θ)) := by
    nlinarith [(hL_bounds θ).1, mul_le_mul_of_nonneg_right hL0 (Real.exp_pos (-(c / 2 * θ))).le]
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have hq : c / 2 * θ = 4 * (ν / (16 * (1 + ν ^ 2)) * θ) := by dsimp [c]; field_simp [h1ν]; ring
  linarith [hq, show 0 ≤ ν / (16 * (1 + ν ^ 2)) * θ from mul_nonneg (by positivity) hθ]

/-- Uniform lower bound $J(\rho_0, \theta) \ge 1 / 4$ on the characteristic Jacobian for $\nu > 0$
and $C^2$ initial data within `smallDeviationRadius ν`. -/
theorem one_fourth_le_charJacobian_of_le_smallDeviationRadius {ν ε : ℝ} (hν : 0 < ν)
    (hε0 : 0 ≤ ε) (hε : ε ≤ smallDeviationRadius ν) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    (hinit : ∀ ρ, E₀ ρ ^ 2 + P₀ ρ ^ 2 + deriv E₀ ρ ^ 2 + deriv P₀ ρ ^ 2 ≤ ε ^ 2)
    (ρ₀ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) : (1 / 4 : ℝ) ≤ charJacobian ν P₀ E₀ ρ₀ θ := by
  have hε4 : ε ≤ 1 / 4 := hε.trans (by rw [smallDeviationRadius_apply]; exact min_le_left _ _)
  have h0 := hinit ρ₀
  have hPE0 : P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2 ≤ ε ^ 2 := by
    linarith [sq_nonneg (deriv E₀ ρ₀), sq_nonneg (deriv P₀ ρ₀)]
  have hQD0 : deriv P₀ ρ₀ ^ 2 + deriv E₀ ρ₀ ^ 2 ≤ ε ^ 2 := by
    linarith [sq_nonneg (E₀ ρ₀), sq_nonneg (P₀ ρ₀)]
  have hdecay := charPTilde_sq_add_charETilde_sq_le_exp hν hε0 hε hP₀ hE₀ hPE0 hQD0 hθ
  have hexp_le1 : Real.exp (-(ν / (16 * (1 + ν ^ 2)) * θ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) hθ))
  have hEt_sq : charETilde ν P₀ E₀ ρ₀ θ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hmul := mul_le_of_le_one_right (by positivity : 0 ≤ 4 * ε ^ 2) hexp_le1
    nlinarith [sq_nonneg (charPTilde ν P₀ E₀ ρ₀ θ)]
  have hEt_lo := (abs_le_of_sq_le_sq' hEt_sq (by norm_num)).1
  have hE0'_sq : deriv E₀ ρ₀ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [sq_nonneg (deriv P₀ ρ₀)]
  have hE0'_hi := (abs_le_of_sq_le_sq' hE0'_sq (by norm_num)).2
  rw [charJacobian_eq_one_sub_deriv_add_charETilde
    (hP₀.of_le one_le_two) (hE₀.of_le one_le_two) ρ₀ θ]; linarith

private theorem dist_zero_quad_lt {a b c d δ : ℝ} (hδ : 0 < δ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 < δ ^ 2) :
    dist (0 : ℝ × ℝ × ℝ × ℝ) (a, b, c, d) < δ := by
  have hlt {x : ℝ} (hx : x ^ 2 < δ ^ 2) : dist 0 x < δ := by
    rw [Real.dist_eq, zero_sub, abs_neg]; exact abs_lt.2 (abs_lt_of_sq_lt_sq' hx hδ.le)
  simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, max_lt_iff]
  exact ⟨hlt (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]),
    hlt (by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]),
    hlt (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]),
    hlt (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])⟩

/-- Explicit small-deviation global smoothness and uniform stabilization: for any $\nu > 0$,
$0 \le \varepsilon \le \mathrm{smallDeviationRadius}(\nu)$, and $P_0, E_0 \in C^2(\mathbb{R})$
satisfying $E_0(\rho)^2 + P_0(\rho)^2 + E_0'(\rho)^2 + P_0'(\rho)^2 \le \varepsilon^2$ for all
$\rho \in \mathbb{R}$, the Cauchy problem admits a global classical $C^2$ solution $(P, E)$ on
$\mathbb{R} \times [0, \infty)$ such that $(P, E, \partial_\rho P, \partial_\rho E)$ converges
uniformly on $\mathbb{R}$ to $(0, 0, 0, 0)$ as $\theta \to \infty$. -/
theorem global_classicalPlasmaSolution_of_le_smallDeviationRadius {ν ε : ℝ} (hν : 0 < ν)
    (hε0 : 0 ≤ ε) (hε : ε ≤ smallDeviationRadius ν) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    (hinit : ∀ ρ, E₀ ρ ^ 2 + P₀ ρ ^ 2 + deriv E₀ ρ ^ 2 + deriv P₀ ρ ^ 2 ≤ ε ^ 2) :
    ∃ P E : ℝ × ℝ → ℝ, IsClassicalPlasmaSolution ν P₀ E₀ (Ici 0) P E ∧
      TendstoUniformly (fun θ ρ ↦ (P (ρ, θ), E (ρ, θ), partialRho P ρ θ, partialRho E ρ θ))
        (fun _ ↦ (0, 0, 0, 0)) atTop := by
  have hε4 : ε ≤ 1 / 4 := hε.trans (by rw [smallDeviationRadius_apply]; exact min_le_left _ _)
  have hJ_ge : ∀ ρ₀, ∀ θ ≥ 0, (1 / 4 : ℝ) ≤ charJacobian ν P₀ E₀ ρ₀ θ := fun ρ₀ θ hθ ↦
    one_fourth_le_charJacobian_of_le_smallDeviationRadius hν hε0 hε hP₀ hE₀ hinit ρ₀ hθ
  obtain ⟨P, E, hsol, hchar⟩ := exists_classicalPlasmaSolution_Ici_of_charJacobian_pos hP₀ hE₀
    (fun ρ₀ θ hθ ↦ lt_of_lt_of_le (by norm_num) (hJ_ge ρ₀ θ hθ))
  refine ⟨P, E, hsol, Metric.tendstoUniformly_iff.2 fun δ hδ ↦ ?_⟩
  let rate := ν / (16 * (1 + ν ^ 2))
  have hrate : 0 < rate := div_pos hν (by positivity)
  have hlim : Tendsto (fun θ ↦ 70 * ε ^ 2 * Real.exp (-(rate * θ))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun θ ↦ Real.exp (-(rate * θ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (by simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate))
    simpa using hexp.const_mul (70 * ε ^ 2)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hlim.eventually (gt_mem_nhds (sq_pos_of_pos hδ))] with θ hθ hsmall ρ
  obtain ⟨ρ₀, rfl⟩ := charRho_surjective_of_continuous (θ := θ)
    ((contDiff_charRho le_rfl ν (hP₀.of_le one_le_two) (hE₀.of_le one_le_two)).continuous.comp
      (continuous_id.prodMk continuous_const)) ρ
  obtain ⟨hP_val, hE_val, hQ_val, hD_val⟩ := hchar ρ₀ θ hθ
  have h0 := hinit ρ₀
  have hPE0 : P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2 ≤ ε ^ 2 := by
    linarith [sq_nonneg (deriv E₀ ρ₀), sq_nonneg (deriv P₀ ρ₀)]
  have hQD0 : deriv P₀ ρ₀ ^ 2 + deriv E₀ ρ₀ ^ 2 ≤ ε ^ 2 := by
    linarith [sq_nonneg (E₀ ρ₀), sq_nonneg (P₀ ρ₀)]
  have hPE_dec := charP_sq_add_charE_sq_le_exp (ν := ν) hν hε0 hε4 hPE0 hθ
  have hQD_dec := charPTilde_sq_add_charETilde_sq_le_exp (ν := ν) hν hε0 hε hP₀ hE₀ hPE0 hQD0 hθ
  have hJ_sq : (1 / 16 : ℝ) ≤ charJacobian ν P₀ E₀ ρ₀ θ ^ 2 := by nlinarith [hJ_ge ρ₀ θ hθ]
  have hQD_eul : charQ ν P₀ E₀ ρ₀ θ ^ 2 + charD ν P₀ E₀ ρ₀ θ ^ 2 ≤
      64 * ε ^ 2 * Real.exp (-(rate * θ)) := by
    rw [charQ_def, charD_def]; dsimp only
    rw [div_pow, div_pow, ← add_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hJ_sq)]
    change _ ≤ 64 * ε ^ 2 * Real.exp (-(ν / (16 * (1 + ν ^ 2)) * θ)) * _
    nlinarith [mul_le_mul_of_nonneg_left hJ_sq
      (by positivity : 0 ≤ 64 * ε ^ 2 * Real.exp (-(ν / (16 * (1 + ν ^ 2)) * θ)))]
  refine dist_zero_quad_lt hδ ?_
  rw [hP_val, hE_val, hQ_val, hD_val]; linarith

/-- For any positive collision rate $\nu > 0$, there exists $\varepsilon > 0$ such that every pair
of $C^2(\mathbb{R})$ initial data $(P_0, E_0)$ satisfying
$E_0(\rho)^2 + P_0(\rho)^2 + E_0'(\rho)^2 + P_0'(\rho)^2 \le \varepsilon^2$ uniformly in
$\rho \in \mathbb{R}$ generates a global classical $C^2$ solution on $\mathbb{R} \times [0, \infty)$
whose fields and spatial gradients converge uniformly to $(0, 0, 0, 0)$ as $\theta \to \infty$. -/
theorem exists_eps_global_classicalPlasmaSolution {ν : ℝ} (hν : 0 < ν) :
    ∃ ε > 0, ∀ {P₀ E₀ : ℝ → ℝ}, ContDiff ℝ 2 P₀ → ContDiff ℝ 2 E₀ →
      (∀ ρ, E₀ ρ ^ 2 + P₀ ρ ^ 2 + deriv E₀ ρ ^ 2 + deriv P₀ ρ ^ 2 ≤ ε ^ 2) →
      ∃ P E : ℝ × ℝ → ℝ, IsClassicalPlasmaSolution ν P₀ E₀ (Ici 0) P E ∧
        TendstoUniformly (fun θ ρ ↦ (P (ρ, θ), E (ρ, θ), partialRho P ρ θ, partialRho E ρ θ))
          (fun _ ↦ (0, 0, 0, 0)) atTop := by
  have hε : 0 < smallDeviationRadius ν := (smallDeviationRadius_pos_iff ν).2 hν
  exact ⟨smallDeviationRadius ν, hε, fun hP₀ hE₀ hinit ↦
    global_classicalPlasmaSolution_of_le_smallDeviationRadius hν hε.le le_rfl hP₀ hE₀ hinit⟩

/-! ### Simple-wave characteristic invariance and momentum-gradient dynamics -/

/-- Characteristic invariance of the simple-wave constraint: if $w \in C^1(\mathbb{R})$ satisfies
the simple-wave ODE $(w(P) + \nu P) w'(P) = -V(P)$ on $\mathbb{R}$ and $E_0(\rho) = w(P_0(\rho))$
for all $\rho \in \mathbb{R}$, then $E_c(\rho_0, \theta) = w(P_c(\rho_0, \theta))$ for all
$\rho_0, \theta \in \mathbb{R}$. -/
theorem charE_eq_simpleWaveProfile {ν : ℝ} {P₀ E₀ w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hsw : IsSimpleWaveProfile ν w univ)
    (hE₀ : ∀ ρ, E₀ ρ = w (P₀ ρ)) (ρ₀ θ : ℝ) :
    charE ν P₀ E₀ ρ₀ θ = w (charP ν P₀ E₀ ρ₀ θ) := by
  rw [isSimpleWaveProfile_iff] at hsw
  let f : ℝ → ℝ := fun t ↦ charE ν P₀ E₀ ρ₀ t - w (charP ν P₀ E₀ ρ₀ t)
  let g : ℝ → ℝ := fun t ↦ deriv w (charP ν P₀ E₀ ρ₀ t)
  have hP_cont : Continuous (charP ν P₀ E₀ ρ₀) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_charP ν P₀ E₀ ρ₀ t).continuousAt
  have hg_cont : Continuous g := (hw.continuous_deriv le_rfl).comp hP_cont
  have hf_der : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt f (g t • f t) univ t := fun t _ ↦ by
    obtain ⟨hw_diff, hw_ode⟩ := hsw (charP ν P₀ E₀ ρ₀ t) trivial
    have hwP := hw_diff.hasDerivAt.comp t (hasDerivAt_charP ν P₀ E₀ ρ₀ t)
    refine hasDerivWithinAt_univ.2 (((hasDerivAt_charE ν P₀ E₀ ρ₀ t).sub hwP).congr_deriv ?_)
    dsimp [f, g]; linear_combination hw_ode
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
    hg_cont.continuousOn hf_der (mem_univ 0) (mem_univ θ)
  rw [show f 0 = 0 by simp [f, hE₀ ρ₀], smul_zero] at hsol
  exact sub_eq_zero.mp hsol

/-- Differentiating $E_c(\rho_0, \theta) = w(P_c(\rho_0, \theta))$ with respect to $\rho_0$ yields
$\widetilde{E}(\rho_0, \theta) = w'(P_c(\rho_0, \theta)) \widetilde{P}(\rho_0, \theta)$. -/
theorem charETilde_eq_deriv_simpleWaveProfile_mul_charPTilde {ν : ℝ} {P₀ E₀ w : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀_reg : ContDiff ℝ 1 E₀)
    (hw : ContDiff ℝ 1 w) (hsw : IsSimpleWaveProfile ν w univ)
    (hE₀ : ∀ ρ, E₀ ρ = w (P₀ ρ)) (ρ₀ θ : ℝ) :
    charETilde ν P₀ E₀ ρ₀ θ =
      deriv w (charP ν P₀ E₀ ρ₀ θ) * charPTilde ν P₀ E₀ ρ₀ θ := by
  have hPr : HasDerivAt (fun r ↦ charP ν P₀ E₀ r θ) (charPTilde ν P₀ E₀ ρ₀ θ) ρ₀ := by
    rw [charPTilde_def]
    exact (hasDerivAt_partialRho_of_differentiableAt
      (((contDiff_charP le_rfl ν hP₀ hE₀_reg).differentiable one_ne_zero) (ρ₀, θ))).1
  have hEr : HasDerivAt (fun r ↦ charE ν P₀ E₀ r θ) (charETilde ν P₀ E₀ ρ₀ θ) ρ₀ := by
    rw [charETilde_def]
    exact (hasDerivAt_partialRho_of_differentiableAt
      (((contDiff_charE le_rfl ν hP₀ hE₀_reg).differentiable one_ne_zero) (ρ₀, θ))).1
  have hcomp := ((hw.differentiable one_ne_zero) (charP ν P₀ E₀ ρ₀ θ)).hasDerivAt.comp ρ₀ hPr
  rw [funext fun r ↦ charE_eq_simpleWaveProfile hw hsw hE₀ r θ] at hEr
  exact hEr.unique hcomp

/-- Away from $J(\rho_0, \theta) = 0$, the momentum gradient $Q_c(\rho_0, \theta)$ of a simple wave
satisfies the closed characteristic Riccati ODE
$\frac{\mathrm{d}Q_c}{\mathrm{d}\theta} = -Q_c (K(P_c) Q_c + \nu + w'(P_c))$. -/
theorem hasDerivAt_charQ_simpleWave {ν : ℝ} {P₀ E₀ w : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀_reg : ContDiff ℝ 2 E₀)
    (hw : ContDiff ℝ 1 w) (hsw : IsSimpleWaveProfile ν w univ)
    (hE₀ : ∀ ρ, E₀ ρ = w (P₀ ρ)) (ρ₀ θ : ℝ) (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0) :
    HasDerivAt (charQ ν P₀ E₀ ρ₀)
      (-charQ ν P₀ E₀ ρ₀ θ *
        (relCurvature (charP ν P₀ E₀ ρ₀ θ) * charQ ν P₀ E₀ ρ₀ θ + ν +
          deriv w (charP ν P₀ E₀ ρ₀ θ))) θ := by
  have hEt := charETilde_eq_deriv_simpleWaveProfile_mul_charPTilde
    (hP₀.of_le one_le_two) (hE₀_reg.of_le one_le_two) hw hsw hE₀ ρ₀ θ
  have hD : charD ν P₀ E₀ ρ₀ θ = deriv w (charP ν P₀ E₀ ρ₀ θ) * charQ ν P₀ E₀ ρ₀ θ := by
    simp only [charD_def, charQ_def, hEt, mul_div_assoc]
  exact (hasDerivAt_charQ hP₀ hE₀_reg ρ₀ θ hJ).congr_deriv (by rw [hD]; ring)

/-- Quotient form of the simple-wave characteristic gradient ODE away from $J(\rho_0, \theta) = 0$
and $w(P_c(\rho_0, \theta)) + \nu P_c(\rho_0, \theta) = 0$:
$\frac{\mathrm{d}Q_c}{\mathrm{d}\theta} =
  -Q_c \bigl(K(P_c) Q_c + \nu - V(P_c) / (w(P_c) + \nu P_c)\bigr)$. -/
theorem hasDerivAt_charQ_simpleWave_of_add_mul_ne_zero {ν : ℝ} {P₀ E₀ w : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀_reg : ContDiff ℝ 2 E₀)
    (hw : ContDiff ℝ 1 w) (hsw : IsSimpleWaveProfile ν w univ)
    (hE₀ : ∀ ρ, E₀ ρ = w (P₀ ρ)) (ρ₀ θ : ℝ)
    (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0)
    (hne : w (charP ν P₀ E₀ ρ₀ θ) + ν * charP ν P₀ E₀ ρ₀ θ ≠ 0) :
    HasDerivAt (charQ ν P₀ E₀ ρ₀)
      (-charQ ν P₀ E₀ ρ₀ θ *
        (relCurvature (charP ν P₀ E₀ ρ₀ θ) * charQ ν P₀ E₀ ρ₀ θ + ν -
          relVelocity (charP ν P₀ E₀ ρ₀ θ) /
            (w (charP ν P₀ E₀ ρ₀ θ) + ν * charP ν P₀ E₀ ρ₀ θ))) θ :=
  (hasDerivAt_charQ_simpleWave hP₀ hE₀_reg hw hsw hE₀ ρ₀ θ hJ).congr_deriv
    (by rw [hsw.deriv_eq_of_add_mul_ne_zero (mem_univ _) hne]; ring)

end Papers.arxiv_2103_11685

end

end
