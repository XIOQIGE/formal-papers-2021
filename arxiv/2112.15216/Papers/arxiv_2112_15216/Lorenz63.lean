module

/- Source paper attribution (adapted work):
   Adapted from: Peter Jan van Leeuwen, Dan Crisan, Oana Lang, and Roland Potthast,
   "Bayesian Inference for Fluid Dynamics: A Case Study for the Stochastic Rotating
   Shallow Water Model", arXiv:2112.15216 (v1), https://arxiv.org/abs/2112.15216.
   Copyright (c) 2021 Peter Jan van Leeuwen, Dan Crisan, Oana Lang, Roland Potthast;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Papers.arxiv_2112_15216.BayesianFiltering

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The Lorenz 1963 Dynamical System, Stochastic RK4 Transition Kernel, and Observation Symmetry

Lorenz (1963) ordinary differential equations, explicit fourth-order Runge–Kutta discretization,
additive Gaussian stochastic transition kernel, butterfly wing-flip symmetry, and Bayesian
posterior identifiability vs. bimodality across linear, fully quadratic, and partially quadratic
observation operators for `arXiv:2112.15216v1`:

1. **Lorenz 1963 ODE, dissipation, equilibria, and Lyapunov trapping**: vector field
   `Dynamics.lorenz63Field`, classical parameters `Dynamics.lorenz63ClassicAlpha`,
   `Dynamics.lorenz63ClassicBeta`, `Dynamics.lorenz63ClassicGamma`, and initial state
   `Dynamics.lorenz63PaperInit`; smoothness ($C^\infty$), constant negative divergence
   $-(\alpha + 1 + \gamma)$ ($-41 / 3$ at classical parameters), complete equilibrium classification
   for $\beta \le 1$ and $\beta > 1$, and `Dynamics.lorenzLyapunov` with exact orbital derivative
   and strict decrease outside the compact ellipsoid `Dynamics.lorenzTrappingEllipsoid`.
2. **RK4 discretization and stochastic transition kernel**: `Dynamics.lorenz63RK4Step` and
   `Dynamics.lorenz63RK4Trajectory`, equilibrium stationarity, continuity/measurability, additive
   perturbation `Dynamics.lorenz63StochStep`, and Markov kernel `Dynamics.lorenz63MarkovKernel`.
3. **Wing-flip symmetry and observation-operator comparison**: orthogonal involution
   `Dynamics.lorenzWingFlip`, equivariance of `lorenz63Field`, `lorenz63RK4Step`,
   `lorenz63StochStep`, and `forecastPrior`, and contrasting posterior properties of
   `Dynamics.lorenzObsLinear` ($\mathscr{H}(x, y, z) = (x, y, z)$), `Dynamics.lorenzObsFullQuad`
   ($\mathscr{H}(x, y, z) = (x^2, y^2, z^2)$, wing-flip symmetric posterior flow and unique
   $z \ge 0$ recovery), and `Dynamics.lorenzObsPartialQuad` ($\mathscr{H}(x, y, z) = (x^2, y, z)$,
   strict likelihood wing discrimination via linear $y$), instantiated on $N = 50$ particles.

## Main declarations

- Lorenz 1963 ODE, divergence, equilibria, and Lyapunov trapping: `Dynamics.lorenz63Field`,
  `Dynamics.lorenz63ClassicAlpha`, `Dynamics.lorenz63ClassicBeta`, `Dynamics.lorenz63ClassicGamma`,
  `Dynamics.lorenz63PaperInit`, `Dynamics.contDiff_lorenz63Field`,
  `Dynamics.pointwiseDiv_lorenz63Field`, `Dynamics.pointwiseDiv_lorenz63Field_neg`,
  `Dynamics.pointwiseDiv_lorenz63Field_classic`, `Dynamics.lorenz63Field_zero`,
  `Dynamics.lorenz63Field_eq_zero_iff_of_le_one`, `Dynamics.lorenzWingEquilibriumPos`,
  `Dynamics.lorenzWingEquilibriumNeg`, `Dynamics.lorenz63Field_wingEquilibriumPos`,
  `Dynamics.lorenz63Field_wingEquilibriumNeg`, `Dynamics.equilibria_lorenz63_pairwise_distinct`,
  `Dynamics.lorenz63Field_eq_zero_iff_of_one_lt`, `Dynamics.lorenzLyapunov`,
  `Dynamics.lorenzTrappingEllipsoid`, `Dynamics.isCompact_lorenzTrappingEllipsoid`,
  `Dynamics.gradient_lorenzLyapunov`, `Dynamics.inner_gradient_lorenzLyapunov_lorenz63Field`,
  `Dynamics.hasDerivAt_lorenzLyapunov_comp`,
  `Dynamics.deriv_lorenzLyapunov_comp_neg_of_notMem_trappingEllipsoid`.
- RK4 step, stochastic Markov kernel, wing-flip symmetry, and observation operators:
  `Dynamics.lorenz63RK4Step`, `Dynamics.lorenz63RK4Trajectory`, `Dynamics.lorenz63RK4Step_zero_dt`,
  `Dynamics.lorenz63RK4Step_zero_state`, `Dynamics.lorenz63RK4Step_wingEquilibriumPos`,
  `Dynamics.lorenz63RK4Step_wingEquilibriumNeg`, `Dynamics.continuous_lorenz63RK4Step`,
  `Dynamics.measurable_lorenz63RK4Step`, `Dynamics.lorenz63StochStep`,
  `Dynamics.lorenz63MarkovKernel`, `Dynamics.lorenz63MarkovKernel_apply`,
  `Dynamics.instIsMarkovKernelLorenz63MarkovKernel`, `Dynamics.lorenzWingFlip`,
  `Dynamics.lorenzWingFlip_involutive`, `Dynamics.lorenzWingFlip_symm`,
  `Dynamics.lorenzWingFlip_wingEquilibriumPos`, `Dynamics.lorenz63Field_wingFlip`,
  `Dynamics.lorenz63RK4Step_wingFlip`, `Dynamics.lorenz63StochStep_wingFlip`,
  `Dynamics.stdGaussian_map_lorenzWingFlip`, `Dynamics.lorenz63MarkovKernel_wingFlip`,
  `Dynamics.forecastPrior_lorenz63MarkovKernel_map_wingFlip`, `Dynamics.lorenzObsLinear`,
  `Dynamics.measurable_lorenzObsLinear`, `Dynamics.injective_lorenzObsLinear`,
  `Dynamics.obsLikelihood_lorenzObsLinear_eq_max_iff`, `Dynamics.lorenzObsFullQuad`,
  `Dynamics.measurable_lorenzObsFullQuad`, `Dynamics.lorenzObsFullQuad_wingFlip`,
  `Dynamics.obsLikelihood_lorenzObsFullQuad_wingFlip`,
  `Dynamics.assimilationStep_lorenzObsFullQuad_map_wingFlip`,
  `Dynamics.assimilationStep_lorenzObsFullQuad_wingFlip_invariant`,
  `Dynamics.filteringPosteriorFlow_lorenzObsFullQuad_wingFlip_invariant`,
  `Dynamics.temperedPosterior_lorenzObsFullQuad_wingFlip_invariant`,
  `Dynamics.lorenzObsFullQuad_apply_two_eq_iff_of_nonneg`, `Dynamics.lorenzObsPartialQuad`,
  `Dynamics.measurable_lorenzObsPartialQuad`, `Dynamics.lorenzObsPartialQuad_wingFlip_eq_iff`,
  `Dynamics.lorenzObsPartialQuad_wingEquilibriumPos_ne_neg`,
  `Dynamics.obsLikelihood_lorenzObsPartialQuad_wingFlip_lt`,
  `Dynamics.obsLikelihood_lorenzObsPartialQuad_wingFlip_lt_iff`,
  `Dynamics.uniformParticleMeasure_map_wingFlip_of_equiv`, `Dynamics.lorenz63SymmetricEnsemble`,
  `Dynamics.nonvacuous_lorenz63_paper_parameters`.

## Source correspondence

- `arXiv:2112.15216v1`, `\label{lorenz}`, `\label{lorenz1}`, `\label{lorenz2}`, `\label{lorenz3}`:
  `Dynamics.lorenz63Field`, `Dynamics.lorenz63ClassicAlpha`, `Dynamics.lorenz63ClassicBeta`,
  `Dynamics.lorenz63ClassicGamma`, `Dynamics.lorenz63PaperInit`, `Dynamics.contDiff_lorenz63Field`,
  `Dynamics.pointwiseDiv_lorenz63Field`, `Dynamics.pointwiseDiv_lorenz63Field_neg`,
  `Dynamics.pointwiseDiv_lorenz63Field_classic`, `Dynamics.lorenz63Field_eq_zero_iff_of_le_one`,
  `Dynamics.lorenzWingEquilibriumPos`, `Dynamics.lorenzWingEquilibriumNeg`,
  `Dynamics.equilibria_lorenz63_pairwise_distinct`, `Dynamics.lorenz63Field_eq_zero_iff_of_one_lt`,
  `Dynamics.lorenzLyapunov`, `Dynamics.lorenzTrappingEllipsoid`,
  `Dynamics.isCompact_lorenzTrappingEllipsoid`, `Dynamics.hasDerivAt_lorenzLyapunov_comp`,
  `Dynamics.deriv_lorenzLyapunov_comp_neg_of_notMem_trappingEllipsoid`, `Dynamics.lorenz63RK4Step`,
  `Dynamics.lorenz63RK4Trajectory`, `Dynamics.lorenz63StochStep`, `Dynamics.lorenz63MarkovKernel`,
  `Dynamics.instIsMarkovKernelLorenz63MarkovKernel`.
- `arXiv:2112.15216v1`, Section 3.2 and Section 5: `Dynamics.lorenzWingFlip`,
  `Dynamics.lorenz63Field_wingFlip`, `Dynamics.lorenz63RK4Step_wingFlip`,
  `Dynamics.forecastPrior_lorenz63MarkovKernel_map_wingFlip`, `Dynamics.lorenzObsLinear`,
  `Dynamics.injective_lorenzObsLinear`, `Dynamics.obsLikelihood_lorenzObsLinear_eq_max_iff`,
  `Dynamics.lorenzObsFullQuad`, `Dynamics.lorenzObsFullQuad_wingFlip`,
  `Dynamics.obsLikelihood_lorenzObsFullQuad_wingFlip`,
  `Dynamics.assimilationStep_lorenzObsFullQuad_wingFlip_invariant`,
  `Dynamics.filteringPosteriorFlow_lorenzObsFullQuad_wingFlip_invariant`,
  `Dynamics.temperedPosterior_lorenzObsFullQuad_wingFlip_invariant`,
  `Dynamics.lorenzObsFullQuad_apply_two_eq_iff_of_nonneg`, `Dynamics.lorenzObsPartialQuad`,
  `Dynamics.lorenzObsPartialQuad_wingFlip_eq_iff`,
  `Dynamics.lorenzObsPartialQuad_wingEquilibriumPos_ne_neg`,
  `Dynamics.obsLikelihood_lorenzObsPartialQuad_wingFlip_lt`,
  `Dynamics.nonvacuous_lorenz63_paper_parameters`.

-/

@[expose] public section

namespace Dynamics
end Dynamics

open MeasureTheory ProbabilityTheory Set Dynamics
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2112_15216

/-! ### Lorenz 1963 ODE vector field, dissipation, equilibria, and Lyapunov trapping -/

section VectorFieldAndEquilibria

/-- The three-dimensional Lorenz (1963) vector field
$F_{\alpha,\beta,\gamma}(x, y, z) = (\alpha(y - x),\, (\beta - z)x - y,\, x y - \gamma z)$ on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lorenz63Field (α β γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![α * (u 1 - u 0), (β - u 2) * u 0 - u 1, u 0 * u 1 - γ * u 2]

lemma lorenz63Field_def (α β γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field α β γ u =
      WithLp.toLp 2 ![α * (u 1 - u 0), (β - u 2) * u 0 - u 1, u 0 * u 1 - γ * u 2] := rfl
@[simp, grind =] lemma lorenz63Field_apply_zero (α β γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field α β γ u 0 = α * (u 1 - u 0) := rfl
@[simp, grind =] lemma lorenz63Field_apply_one (α β γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field α β γ u 1 = (β - u 2) * u 0 - u 1 := rfl
@[simp, grind =] lemma lorenz63Field_apply_two (α β γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field α β γ u 2 = u 0 * u 1 - γ * u 2 := rfl

/-- Classical Prandtl-number parameter $\alpha = 10$ of Lorenz (1963). -/
def lorenz63ClassicAlpha : ℝ := 10
@[grind =] lemma lorenz63ClassicAlpha_def : lorenz63ClassicAlpha = 10 := rfl

/-- Classical Rayleigh-number parameter $\beta = 28$ of Lorenz (1963). -/
def lorenz63ClassicBeta : ℝ := 28
@[grind =] lemma lorenz63ClassicBeta_def : lorenz63ClassicBeta = 28 := rfl

/-- Classical geometric aspect-ratio parameter $\gamma = 8 / 3$ of Lorenz (1963). -/
noncomputable def lorenz63ClassicGamma : ℝ := 8 / 3
@[grind =] lemma lorenz63ClassicGamma_def : lorenz63ClassicGamma = 8 / 3 := rfl

/-- Reference initial condition $(x_0, y_0, z_0) = (1.508870, -1.531271, 25.46091)$ used for the
Lorenz '63 numerical experiments in `arXiv:2112.15216v1`. -/
noncomputable def lorenz63PaperInit : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1508870 / 1000000, -1531271 / 1000000, 2546091 / 100000]

lemma lorenz63PaperInit_def :
    lorenz63PaperInit =
      WithLp.toLp 2 ![1508870 / 1000000, -1531271 / 1000000, 2546091 / 100000] := rfl
@[simp, grind =] lemma lorenz63PaperInit_apply_zero :
    lorenz63PaperInit 0 = 1508870 / 1000000 := rfl
@[simp, grind =] lemma lorenz63PaperInit_apply_one :
    lorenz63PaperInit 1 = -1531271 / 1000000 := rfl
@[simp, grind =] lemma lorenz63PaperInit_apply_two :
    lorenz63PaperInit 2 = 2546091 / 100000 := rfl

/-- The Lorenz 1963 vector field `lorenz63Field α β γ` is smooth (`ContDiff ℝ ⊤`) on
$\mathbb{R}^3$. -/
theorem contDiff_lorenz63Field (α β γ : ℝ) : ContDiff ℝ ⊤ (lorenz63Field α β γ) := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
  · exact ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).mul
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

private lemma lorenz63Field_eq_sum_basis (α β γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field α β γ u = (α * (u 1 - u 0)) • WithLp.toLp 2 ![1, 0, 0] +
      (β * u 0 - u 2 * u 0 - u 1) • WithLp.toLp 2 ![0, 1, 0] +
      (u 0 * u 1 - γ * u 2) • WithLp.toLp 2 ![0, 0, 1] := by
  ext i; fin_cases i <;> simp; ring

/-- Exact constant phase-space divergence (volume contraction rate) of the Lorenz 1963 vector
field: $\mathrm{div}\,F_{\alpha,\beta,\gamma}(u) = -(\alpha + 1 + \gamma)$ on $\mathbb{R}^3$. -/
theorem pointwiseDiv_lorenz63Field (α β γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.pointwiseDiv (lorenz63Field α β γ) u = -(α + 1 + γ) := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hd0 := (p1.hasFDerivAt (x := u).sub p0.hasFDerivAt).const_mul α
  have hd1 := ((p0.hasFDerivAt (x := u).const_mul β).sub
    (p2.hasFDerivAt.mul p0.hasFDerivAt)).sub p1.hasFDerivAt
  have hd2 := (p0.hasFDerivAt (x := u).mul p1.hasFDerivAt).sub (p2.hasFDerivAt.const_mul γ)
  have hdf : HasFDerivAt (lorenz63Field α β γ)
      ((α • (p1 - p0)).smulRight e0 + ((β • p0 - (u 2 • p0 + u 0 • p2)) - p1).smulRight e1 +
        ((u 0 • p1 + u 1 • p0) - γ • p2).smulRight e2) u := by
    rw [funext (lorenz63Field_eq_sum_basis α β γ)]
    exact ((hd0.smul_const e0).add (hd1.smul_const e1)).add (hd2.smul_const e2)
  have ht0 : (α • (p1 - p0)) e0 = -α := by simp [p0, p1, e0]
  have ht1 : ((β • p0 - (u 2 • p0 + u 0 • p2)) - p1) e1 = -1 := by simp [p0, p1, p2, e1]
  have ht2 : ((u 0 • p1 + u 1 • p0) - γ • p2) e2 = -γ := by simp [p0, p1, p2, e2]
  rw [TauCeti.PDE.pointwiseDiv_apply, hdf.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe]
  rw [ht0, ht1, ht2]; ring

/-- For $\alpha > 0$ and $\gamma > 0$, `lorenz63Field α β γ` has strictly negative divergence. -/
theorem pointwiseDiv_lorenz63Field_neg {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.pointwiseDiv (lorenz63Field α β γ) u < 0 := by
  rw [pointwiseDiv_lorenz63Field]; linarith

/-- At classical Lorenz parameters $(\alpha, \beta, \gamma) = (10, 28, 8/3)$, the divergence of
`lorenz63Field` equals $-41 / 3$. -/
theorem pointwiseDiv_lorenz63Field_classic (u : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.pointwiseDiv
        (lorenz63Field lorenz63ClassicAlpha lorenz63ClassicBeta lorenz63ClassicGamma) u =
      -41 / 3 := by
  rw [pointwiseDiv_lorenz63Field, lorenz63ClassicAlpha_def, lorenz63ClassicGamma_def]; norm_num

/-- The origin $0 \in \mathbb{R}^3$ is an equilibrium of `lorenz63Field`. -/
@[simp, grind =] theorem lorenz63Field_zero (α β γ : ℝ) : lorenz63Field α β γ 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma lorenz63Field_eq_zero_coords {α β γ : ℝ} (hα : α ≠ 0) (hγ : 0 < γ)
    {u : EuclideanSpace ℝ (Fin 3)} (h : lorenz63Field α β γ u = 0) :
    u = 0 ∨ (u 1 = u 0 ∧ u 2 = β - 1 ∧ (u 0) ^ 2 = γ * (β - 1)) := by
  have h0 : α * (u 1 - u 0) = 0 := by simpa using congrArg (· 0) h
  have h1 : (β - u 2) * u 0 - u 1 = 0 := by simpa using congrArg (· 1) h
  have h2 : u 0 * u 1 - γ * u 2 = 0 := by simpa using congrArg (· 2) h
  have hu10 : u 1 = u 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hα)
  by_cases hx : u 0 = 0
  · left; have hy : u 1 = 0 := by rw [hu10, hx]
    have hz : u 2 = 0 := by
      rw [hx, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h2; exact h2.resolve_left hγ.ne'
    ext i; fin_cases i <;> simp [hx, hy, hz]
  · right
    have hu2 : u 2 = β - 1 := by
      linarith [(mul_eq_zero.mp (show (β - 1 - u 2) * u 0 = 0 by linarith)).resolve_right hx]
    refine ⟨hu10, hu2, by rw [hu10, hu2] at h2; linarith⟩

/-- Subcritical equilibrium uniqueness: when $\alpha \ne 0$, $\gamma > 0$, and $\beta \le 1$, the
origin $u = 0$ is the unique equilibrium of `lorenz63Field α β γ`. -/
theorem lorenz63Field_eq_zero_iff_of_le_one {α β γ : ℝ} (hα : α ≠ 0) (hγ : 0 < γ) (hβ : β ≤ 1)
    (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field α β γ u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ lorenz63Field_zero α β γ⟩
  rcases lorenz63Field_eq_zero_coords hα hγ h with rfl | ⟨hu10, hu2, hsq⟩
  · rfl
  · have hnonpos : γ * (β - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ.le (by linarith)
    have hx0 : u 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (hsq.trans_le hnonpos) (sq_nonneg _))
    have hγ0 : γ * (β - 1) = 0 := by rw [← hsq, hx0, sq, mul_zero]
    have hβ1 : β = 1 := by linarith [(mul_eq_zero.mp hγ0).resolve_left hγ.ne']
    ext i; fin_cases i <;> simp [hx0, hu10, hu2, hβ1]

/-- Positive wing equilibrium $C_+ = (\sqrt{\gamma(\beta - 1)}, \sqrt{\gamma(\beta - 1)},
\beta - 1)$. -/
noncomputable def lorenzWingEquilibriumPos (β γ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (γ * (β - 1)), Real.sqrt (γ * (β - 1)), β - 1]
lemma lorenzWingEquilibriumPos_def (β γ : ℝ) : lorenzWingEquilibriumPos β γ =
    WithLp.toLp 2 ![Real.sqrt (γ * (β - 1)), Real.sqrt (γ * (β - 1)), β - 1] := rfl
@[simp, grind =] lemma lorenzWingEquilibriumPos_apply_zero (β γ : ℝ) :
    lorenzWingEquilibriumPos β γ 0 = Real.sqrt (γ * (β - 1)) := rfl
@[simp, grind =] lemma lorenzWingEquilibriumPos_apply_one (β γ : ℝ) :
    lorenzWingEquilibriumPos β γ 1 = Real.sqrt (γ * (β - 1)) := rfl
@[simp, grind =] lemma lorenzWingEquilibriumPos_apply_two (β γ : ℝ) :
    lorenzWingEquilibriumPos β γ 2 = β - 1 := rfl

/-- Negative wing equilibrium $C_- = (-\sqrt{\gamma(\beta - 1)}, -\sqrt{\gamma(\beta - 1)},
\beta - 1)$. -/
noncomputable def lorenzWingEquilibriumNeg (β γ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sqrt (γ * (β - 1)), -Real.sqrt (γ * (β - 1)), β - 1]
lemma lorenzWingEquilibriumNeg_def (β γ : ℝ) : lorenzWingEquilibriumNeg β γ =
    WithLp.toLp 2 ![-Real.sqrt (γ * (β - 1)), -Real.sqrt (γ * (β - 1)), β - 1] := rfl
@[simp, grind =] lemma lorenzWingEquilibriumNeg_apply_zero (β γ : ℝ) :
    lorenzWingEquilibriumNeg β γ 0 = -Real.sqrt (γ * (β - 1)) := rfl
@[simp, grind =] lemma lorenzWingEquilibriumNeg_apply_one (β γ : ℝ) :
    lorenzWingEquilibriumNeg β γ 1 = -Real.sqrt (γ * (β - 1)) := rfl
@[simp, grind =] lemma lorenzWingEquilibriumNeg_apply_two (β γ : ℝ) :
    lorenzWingEquilibriumNeg β γ 2 = β - 1 := rfl

/-- When $\gamma \ge 0$ and $\beta \ge 1$, $C_+$ is an equilibrium of `lorenz63Field α β γ`. -/
theorem lorenz63Field_wingEquilibriumPos {β γ : ℝ} (α : ℝ) (hγ : 0 ≤ γ) (hβ : 1 ≤ β) :
    lorenz63Field α β γ (lorenzWingEquilibriumPos β γ) = 0 := by
  have hsq := Real.mul_self_sqrt (mul_nonneg hγ (sub_nonneg.mpr hβ))
  ext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, Fin.isValue, lorenz63Field_apply_one,
      lorenzWingEquilibriumPos_apply_two, lorenzWingEquilibriumPos_apply_zero,
      lorenzWingEquilibriumPos_apply_one, PiLp.zero_apply]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, lorenz63Field_apply_two,
      lorenzWingEquilibriumPos_apply_zero, lorenzWingEquilibriumPos_apply_one,
      lorenzWingEquilibriumPos_apply_two, hsq, PiLp.zero_apply]; ring

/-- When $\gamma \ge 0$ and $\beta \ge 1$, $C_-$ is an equilibrium of `lorenz63Field α β γ`. -/
theorem lorenz63Field_wingEquilibriumNeg {β γ : ℝ} (α : ℝ) (hγ : 0 ≤ γ) (hβ : 1 ≤ β) :
    lorenz63Field α β γ (lorenzWingEquilibriumNeg β γ) = 0 := by
  have hsq := Real.mul_self_sqrt (mul_nonneg hγ (sub_nonneg.mpr hβ))
  ext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, Fin.isValue, lorenz63Field_apply_one,
      lorenzWingEquilibriumNeg_apply_two, lorenzWingEquilibriumNeg_apply_zero,
      lorenzWingEquilibriumNeg_apply_one, PiLp.zero_apply]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, lorenz63Field_apply_two,
      lorenzWingEquilibriumNeg_apply_zero, lorenzWingEquilibriumNeg_apply_one,
      lorenzWingEquilibriumNeg_apply_two, neg_mul_neg, hsq, PiLp.zero_apply]; ring

/-- For $\gamma > 0$ and $\beta > 1$, the three equilibria $0$, `lorenzWingEquilibriumPos β γ`,
and `lorenzWingEquilibriumNeg β γ` are pairwise distinct. -/
theorem equilibria_lorenz63_pairwise_distinct {β γ : ℝ} (hγ : 0 < γ) (hβ : 1 < β) :
    lorenzWingEquilibriumPos β γ ≠ 0 ∧ lorenzWingEquilibriumNeg β γ ≠ 0 ∧
      lorenzWingEquilibriumPos β γ ≠ lorenzWingEquilibriumNeg β γ := by
  have hrad : 0 < Real.sqrt (γ * (β - 1)) := Real.sqrt_pos.mpr (mul_pos hγ (sub_pos.mpr hβ))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (· 0) h; simp at hc; linarith
  · have hc := congrArg (· 0) h; simp at hc; linarith
  · have hc := congrArg (· 0) h; simp at hc; linarith

/-- Supercritical equilibrium classification: when $\alpha \ne 0$, $\gamma > 0$, and $\beta > 1$,
the zeros of `lorenz63Field α β γ` are precisely $0$, $C_+$, and $C_-$. -/
theorem lorenz63Field_eq_zero_iff_of_one_lt {α β γ : ℝ} (hα : α ≠ 0) (hγ : 0 < γ) (hβ : 1 < β)
    (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field α β γ u = 0 ↔
      u = 0 ∨ u = lorenzWingEquilibriumPos β γ ∨ u = lorenzWingEquilibriumNeg β γ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases lorenz63Field_eq_zero_coords hα hγ h with rfl | ⟨hu10, hu2, hsq⟩
    · exact Or.inl rfl
    · rw [← Real.sq_sqrt (mul_nonneg hγ.le (sub_nonneg.mpr hβ.le))] at hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hpos, hu10, hu2]))
      · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp [hneg, hu10, hu2]))
  · rintro (rfl | rfl | rfl)
    · exact lorenz63Field_zero α β γ
    · exact lorenz63Field_wingEquilibriumPos α hγ.le hβ.le
    · exact lorenz63Field_wingEquilibriumNeg α hγ.le hβ.le

end VectorFieldAndEquilibria

/-! ### Lorenz quadratic Lyapunov function and compact trapping ellipsoid -/

section LyapunovTrapping

/-- Classical quadratic Lyapunov function
$V_{\alpha,\beta}(x, y, z) = x^2 + y^2 + (z - (\alpha + \beta))^2$ for the Lorenz 1963 system. -/
def lorenzLyapunov (α β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (u 0) ^ 2 + (u 1) ^ 2 + (u 2 - (α + β)) ^ 2

lemma lorenzLyapunov_def (α β : ℝ) :
    lorenzLyapunov α β = fun u ↦ (u 0) ^ 2 + (u 1) ^ 2 + (u 2 - (α + β)) ^ 2 := rfl
@[simp, grind =] lemma lorenzLyapunov_apply (α β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzLyapunov α β u = (u 0) ^ 2 + (u 1) ^ 2 + (u 2 - (α + β)) ^ 2 := rfl

/-- Nonnegativity of `lorenzLyapunov α β u` on $\mathbb{R}^3$. -/
theorem lorenzLyapunov_nonneg (α β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ lorenzLyapunov α β u := by
  rw [lorenzLyapunov_apply]; positivity

private lemma lorenzLyapunov_eq_norm_sub_sq (α β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzLyapunov α β u = ‖u - WithLp.toLp 2 ![0, 0, α + β]‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, lorenzLyapunov_apply]; simp

/-- Compact trapping ellipsoid
$\mathcal{E}_{\alpha,\beta,\gamma} = \{u \in \mathbb{R}^3 \mid
\alpha u_0^2 + u_1^2 + \gamma (u_2 - \frac{\alpha + \beta}{2})^2 \le
\frac{\gamma(\alpha + \beta)^2}{4}\}$. -/
def lorenzTrappingEllipsoid (α β γ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | α * (u 0) ^ 2 + (u 1) ^ 2 + γ * (u 2 - (α + β) / 2) ^ 2 ≤ γ * (α + β) ^ 2 / 4}

lemma lorenzTrappingEllipsoid_def (α β γ : ℝ) :
    lorenzTrappingEllipsoid α β γ =
      {u | α * (u 0) ^ 2 + (u 1) ^ 2 + γ * (u 2 - (α + β) / 2) ^ 2 ≤ γ * (α + β) ^ 2 / 4} := rfl
@[simp, grind =] lemma mem_lorenzTrappingEllipsoid_iff (α β γ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ lorenzTrappingEllipsoid α β γ ↔
      α * (u 0) ^ 2 + (u 1) ^ 2 + γ * (u 2 - (α + β) / 2) ^ 2 ≤ γ * (α + β) ^ 2 / 4 := Iff.rfl

/-- For $\alpha > 0$ and $\gamma > 0$, `lorenzTrappingEllipsoid α β γ` is compact in
$\mathbb{R}^3$. -/
theorem isCompact_lorenzTrappingEllipsoid {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (β : ℝ) :
    IsCompact (lorenzTrappingEllipsoid α β γ) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨by rw [lorenzTrappingEllipsoid_def]; exact isClosed_le (by fun_prop) continuous_const, ?_⟩
  let C := γ * (α + β) ^ 2 / 4
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, (α + β) / 2]
  refine (Metric.isBounded_closedBall (x := c)
    (r := Real.sqrt (C / α + C + C / γ))).subset fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  rw [mem_lorenzTrappingEllipsoid_iff] at hu
  change α * (u 0) ^ 2 + (u 1) ^ 2 + γ * (u 2 - (α + β) / 2) ^ 2 ≤ C at hu
  have h0_nonneg : 0 ≤ α * (u 0) ^ 2 := by positivity
  have h1_nonneg : 0 ≤ (u 1) ^ 2 := sq_nonneg _
  have h2_nonneg : 0 ≤ γ * (u 2 - (α + β) / 2) ^ 2 := by positivity
  have hx : (u 0) ^ 2 ≤ C / α := by rw [le_div_iff₀ hα, mul_comm]; linarith
  have hy : (u 1) ^ 2 ≤ C := by linarith
  have hz : (u 2 - (α + β) / 2) ^ 2 ≤ C / γ := by rw [le_div_iff₀ hγ, mul_comm]; linarith
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [c, PiLp.sub_apply, Matrix.cons_val_zero, sub_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linarith

/-- Explicit gradient $\nabla V_{\alpha,\beta}(u) = (2 u_0, 2 u_1, 2(u_2 - (\alpha + \beta)))$. -/
theorem hasGradientAt_lorenzLyapunov (α β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (lorenzLyapunov α β)
      (WithLp.toLp 2 ![2 * u 0, 2 * u 1, 2 * (u 2 - (α + β))]) u := by
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, α + β]
  rw [funext (lorenzLyapunov_eq_norm_sub_sq α β), hasGradientAt_iff_hasFDerivAt]
  refine (HasFDerivAt.norm_sq ((hasFDerivAt_id u).sub_const c)).congr_fderiv ?_
  ext v; simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, id_eq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three, c,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, sub_zero, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Pointwise evaluation of $\nabla V_{\alpha,\beta}(u)$. -/
theorem gradient_lorenzLyapunov (α β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    ∇ (lorenzLyapunov α β) u = WithLp.toLp 2 ![2 * u 0, 2 * u 1, 2 * (u 2 - (α + β))] :=
  (hasGradientAt_lorenzLyapunov α β u).gradient

/-- Inner-product Lie derivative identity for `lorenzLyapunov` along `lorenz63Field`:
$\langle \nabla V_{\alpha,\beta}(u), F_{\alpha,\beta,\gamma}(u) \rangle =
-2(\alpha u_0^2 + u_1^2 + \gamma(u_2 - \frac{\alpha + \beta}{2})^2 -
\frac{\gamma(\alpha + \beta)^2}{4})$. -/
theorem inner_gradient_lorenzLyapunov_lorenz63Field (α β γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪∇ (lorenzLyapunov α β) u, lorenz63Field α β γ u⟫_ℝ =
      -2 * (α * (u 0) ^ 2 + (u 1) ^ 2 + γ * (u 2 - (α + β) / 2) ^ 2 - γ * (α + β) ^ 2 / 4) := by
  rw [gradient_lorenzLyapunov, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  change lorenz63Field α β γ u 0 * (2 * u 0) + lorenz63Field α β γ u 1 * (2 * u 1) +
      lorenz63Field α β γ u 2 * (2 * (u 2 - (α + β))) = _
  rw [lorenz63Field_apply_zero, lorenz63Field_apply_one, lorenz63Field_apply_two]; ring

/-- Exact orbital derivative of `lorenzLyapunov α β` along any trajectory solving
$u'(t) = F_{\alpha,\beta,\gamma}(u(t))$ at time $t$. -/
theorem hasDerivAt_lorenzLyapunov_comp {α β γ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu : HasDerivAt u (lorenz63Field α β γ (u t)) t) :
    HasDerivAt (fun s ↦ lorenzLyapunov α β (u s)) (-2 * (α * (u t 0) ^ 2 + (u t 1) ^ 2 +
      γ * (u t 2 - (α + β) / 2) ^ 2 - γ * (α + β) ^ 2 / 4)) t := by
  have hd := (hasGradientAt_lorenzLyapunov α β (u t)).hasFDerivAt.comp_hasDerivAt t hu
  rwa [InnerProductSpace.toDual_apply_apply, ← gradient_lorenzLyapunov,
    inner_gradient_lorenzLyapunov_lorenz63Field] at hd

/-- Strict Lyapunov decrease outside `lorenzTrappingEllipsoid` along Lorenz 1963 trajectories. -/
theorem deriv_lorenzLyapunov_comp_neg_of_notMem_trappingEllipsoid {α β γ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu : HasDerivAt u (lorenz63Field α β γ (u t)) t)
    (hout : u t ∉ lorenzTrappingEllipsoid α β γ) :
    deriv (fun s ↦ lorenzLyapunov α β (u s)) t < 0 := by
  rw [(hasDerivAt_lorenzLyapunov_comp hu).deriv, mem_lorenzTrappingEllipsoid_iff, not_le] at *
  linarith

end LyapunovTrapping

/-! ### Explicit fourth-order Runge–Kutta discretization and stochastic transition kernel -/

section DiscretizationAndStochasticKernel

/-- Autonomous fourth-order Runge–Kutta (RK4) one-step map for `lorenz63Field α β γ`. -/
noncomputable def lorenz63RK4Step (α β γ Δt : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  rk4Step (fun _ ↦ lorenz63Field α β γ) Δt 0 u

lemma lorenz63RK4Step_def (α β γ Δt : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63RK4Step α β γ Δt u = rk4Step (fun _ ↦ lorenz63Field α β γ) Δt 0 u := rfl

/-- Discrete RK4 trajectory rollout $(u_n)_{n \in \mathbb{N}}$ of the Lorenz 1963 system. -/
noncomputable def lorenz63RK4Trajectory (α β γ Δt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    EuclideanSpace ℝ (Fin 3) :=
  rk4Trajectory (fun _ ↦ lorenz63Field α β γ) Δt 0 u₀ n

lemma lorenz63RK4Trajectory_def (α β γ Δt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    lorenz63RK4Trajectory α β γ Δt u₀ n =
      rk4Trajectory (fun _ ↦ lorenz63Field α β γ) Δt 0 u₀ n := rfl
@[simp, grind =] lemma lorenz63RK4Trajectory_zero (α β γ Δt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3)) :
    lorenz63RK4Trajectory α β γ Δt u₀ 0 = u₀ := rfl
@[simp, grind =] lemma lorenz63RK4Trajectory_succ (α β γ Δt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3))
    (n : ℕ) :
    lorenz63RK4Trajectory α β γ Δt u₀ (n + 1) =
      lorenz63RK4Step α β γ Δt (lorenz63RK4Trajectory α β γ Δt u₀ n) := by
  rw [lorenz63RK4Trajectory_def, rk4Trajectory_succ,
    rk4Step_autonomous_eq (lorenz63Field α β γ) Δt _ 0, ← lorenz63RK4Step_def,
    ← lorenz63RK4Trajectory_def]

/-- Zero-step consistency: at $\Delta t = 0$, `lorenz63RK4Step` is the identity map. -/
@[simp, grind =] theorem lorenz63RK4Step_zero_dt (α β γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63RK4Step α β γ 0 u = u := by
  rw [lorenz63RK4Step_def, rk4Step_zero]

/-- The origin $0 \in \mathbb{R}^3$ is a fixed point of `lorenz63RK4Step`. -/
@[simp, grind =] theorem lorenz63RK4Step_zero_state (α β γ Δt : ℝ) :
    lorenz63RK4Step α β γ Δt 0 = 0 := by
  rw [lorenz63RK4Step_def]
  exact rk4Step_eq_self_of_equilibrium (fun _ ↦ lorenz63Field_zero α β γ) Δt 0

/-- For $\gamma \ge 0$ and $\beta \ge 1$, $C_+$ is a fixed point of `lorenz63RK4Step`. -/
theorem lorenz63RK4Step_wingEquilibriumPos {β γ : ℝ} (α Δt : ℝ) (hγ : 0 ≤ γ) (hβ : 1 ≤ β) :
    lorenz63RK4Step α β γ Δt (lorenzWingEquilibriumPos β γ) = lorenzWingEquilibriumPos β γ :=
  rk4Step_eq_self_of_equilibrium (fun _ ↦ lorenz63Field_wingEquilibriumPos α hγ hβ) Δt 0

/-- For $\gamma \ge 0$ and $\beta \ge 1$, $C_-$ is a fixed point of `lorenz63RK4Step`. -/
theorem lorenz63RK4Step_wingEquilibriumNeg {β γ : ℝ} (α Δt : ℝ) (hγ : 0 ≤ γ) (hβ : 1 ≤ β) :
    lorenz63RK4Step α β γ Δt (lorenzWingEquilibriumNeg β γ) = lorenzWingEquilibriumNeg β γ :=
  rk4Step_eq_self_of_equilibrium (fun _ ↦ lorenz63Field_wingEquilibriumNeg α hγ hβ) Δt 0

/-- Continuity of the autonomous Lorenz '63 RK4 step operator `lorenz63RK4Step α β γ Δt`. -/
theorem continuous_lorenz63RK4Step (α β γ Δt : ℝ) : Continuous (lorenz63RK4Step α β γ Δt) := by
  have hF : Continuous (lorenz63Field α β γ) := (contDiff_lorenz63Field α β γ).continuous
  have hk1 : Continuous (fun u ↦ rk4Stage1 (fun _ ↦ lorenz63Field α β γ) 0 u) := hF
  have hk2 : Continuous (fun u ↦ rk4Stage2 (fun _ ↦ lorenz63Field α β γ) Δt 0 u) := by
    simp only [rk4Stage2_apply]; exact hF.comp (continuous_id.add (hk1.const_smul (Δt / 2)))
  have hk3 : Continuous (fun u ↦ rk4Stage3 (fun _ ↦ lorenz63Field α β γ) Δt 0 u) := by
    simp only [rk4Stage3_apply]; exact hF.comp (continuous_id.add (hk2.const_smul (Δt / 2)))
  have hk4 : Continuous (fun u ↦ rk4Stage4 (fun _ ↦ lorenz63Field α β γ) Δt 0 u) := by
    simp only [rk4Stage4_apply]; exact hF.comp (continuous_id.add (hk3.const_smul Δt))
  have hinc : Continuous (fun u ↦ rk4Increment (fun _ ↦ lorenz63Field α β γ) Δt 0 u) := by
    simp only [rk4Increment_apply]
    exact (((hk1.add (hk2.const_smul (2 : ℝ))).add
      (hk3.const_smul (2 : ℝ))).add hk4).const_smul (1 / 6 : ℝ)
  have hfn : lorenz63RK4Step α β γ Δt =
      fun u ↦ u + Δt • rk4Increment (fun _ ↦ lorenz63Field α β γ) Δt 0 u :=
    funext fun u ↦ by rw [lorenz63RK4Step_def, rk4Step_apply]
  rw [hfn]; exact continuous_id.add (hinc.const_smul Δt)

/-- Borel measurability of `lorenz63RK4Step α β γ Δt`. -/
theorem measurable_lorenz63RK4Step (α β γ Δt : ℝ) : Measurable (lorenz63RK4Step α β γ Δt) :=
  (continuous_lorenz63RK4Step α β γ Δt).measurable

/-- Single-step stochastic Lorenz '63 map $\mathcal{M}(u, w) = \Psi_{\Delta t}(u) + \sigma w$. -/
noncomputable def lorenz63StochStep (α β γ Δt σ : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := lorenz63RK4Step α β γ Δt u + σ • w
lemma lorenz63StochStep_def (α β γ Δt σ : ℝ) :
    lorenz63StochStep α β γ Δt σ = fun u w ↦ lorenz63RK4Step α β γ Δt u + σ • w := rfl
@[simp, grind =] lemma lorenz63StochStep_apply (α β γ Δt σ : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    lorenz63StochStep α β γ Δt σ u w = lorenz63RK4Step α β γ Δt u + σ • w := rfl

private lemma continuous_uncurry_lorenz63StochStep (α β γ Δt σ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      lorenz63StochStep α β γ Δt σ p.1 p.2) := by
  simp only [lorenz63StochStep_apply]
  exact ((continuous_lorenz63RK4Step α β γ Δt).comp continuous_fst).add
    (continuous_snd.const_smul σ)

/-- Stochastic Lorenz '63 Markov kernel pushing forward $\delta_u \otimes \mathcal{N}(0, I_3)$
along `lorenz63StochStep α β γ Δt σ`. -/
noncomputable def lorenz63MarkovKernel (α β γ Δt σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  Kernel.map (Kernel.id ×ₖ Kernel.const _ (stdGaussian (EuclideanSpace ℝ (Fin 3))))
    (fun p ↦ lorenz63StochStep α β γ Δt σ p.1 p.2)
lemma lorenz63MarkovKernel_def (α β γ Δt σ : ℝ) : lorenz63MarkovKernel α β γ Δt σ =
    Kernel.map (Kernel.id ×ₖ Kernel.const _ (stdGaussian (EuclideanSpace ℝ (Fin 3))))
      (fun p ↦ lorenz63StochStep α β γ Δt σ p.1 p.2) := rfl

/-- Evaluation of `lorenz63MarkovKernel` at $u$ as the pushforward of `stdGaussian`. -/
@[simp, grind =] theorem lorenz63MarkovKernel_apply (α β γ Δt σ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : lorenz63MarkovKernel α β γ Δt σ u =
      (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (lorenz63StochStep α β γ Δt σ u) := by
  have hm := (continuous_uncurry_lorenz63StochStep α β γ Δt σ).measurable
  rw [lorenz63MarkovKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]; rfl

/-- `lorenz63MarkovKernel α β γ Δt σ` is a Markov kernel for all real parameters. -/
instance instIsMarkovKernelLorenz63MarkovKernel (α β γ Δt σ : ℝ) :
    IsMarkovKernel (lorenz63MarkovKernel α β γ Δt σ) :=
  Kernel.IsMarkovKernel.map _ (continuous_uncurry_lorenz63StochStep α β γ Δt σ).measurable

end DiscretizationAndStochasticKernel

/-! ### Butterfly wing-flip symmetry and comparison of the three observation operators -/

section WingFlipAndObservations

/-- Orthogonal butterfly wing-flip linear isometry equivalence
$S(u_0, u_1, u_2) = (-u_0, -u_1, u_2)$ on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lorenzWingFlip : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := WithLp.toLp 2 ![-u 0, -u 1, u 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp
  invFun u := WithLp.toLp 2 ![-u 0, -u 1, u 2]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp
  norm_map' u := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

lemma lorenzWingFlip_def (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzWingFlip u = WithLp.toLp 2 ![-u 0, -u 1, u 2] := rfl
@[simp, grind =] lemma lorenzWingFlip_apply_zero (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzWingFlip u 0 = -u 0 := rfl
@[simp, grind =] lemma lorenzWingFlip_apply_one (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzWingFlip u 1 = -u 1 := rfl
@[simp, grind =] lemma lorenzWingFlip_apply_two (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzWingFlip u 2 = u 2 := rfl

/-- `lorenzWingFlip` is an involution ($S(S(u)) = u$). -/
@[simp, grind =] theorem lorenzWingFlip_involutive (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzWingFlip (lorenzWingFlip u) = u := lorenzWingFlip.left_inv u

/-- `lorenzWingFlip` is self-inverse as a `LinearIsometryEquiv`. -/
@[simp, grind =] theorem lorenzWingFlip_symm : lorenzWingFlip.symm = lorenzWingFlip := rfl

/-- `lorenzWingFlip` maps the positive wing equilibrium $C_+$ to $C_-$. -/
@[simp, grind =] theorem lorenzWingFlip_wingEquilibriumPos (β γ : ℝ) :
    lorenzWingFlip (lorenzWingEquilibriumPos β γ) = lorenzWingEquilibriumNeg β γ := by
  ext i; fin_cases i <;> simp

/-- `lorenzWingFlip` maps the negative wing equilibrium $C_-$ to $C_+$. -/
@[simp, grind =] theorem lorenzWingFlip_wingEquilibriumNeg (β γ : ℝ) :
    lorenzWingFlip (lorenzWingEquilibriumNeg β γ) = lorenzWingEquilibriumPos β γ := by
  ext i; fin_cases i <;> simp

/-- Exact equivariance of `lorenz63Field` under `lorenzWingFlip`. -/
theorem lorenz63Field_wingFlip (α β γ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field α β γ (lorenzWingFlip u) = lorenzWingFlip (lorenz63Field α β γ u) := by
  ext i; fin_cases i <;> simp <;> ring

/-- Exact equivariance of `lorenz63RK4Step` under `lorenzWingFlip`. -/
theorem lorenz63RK4Step_wingFlip (α β γ Δt : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63RK4Step α β γ Δt (lorenzWingFlip u) =
      lorenzWingFlip (lorenz63RK4Step α β γ Δt u) := by
  let F := fun _ : ℝ ↦ lorenz63Field α β γ
  have hk1 : rk4Stage1 F 0 (lorenzWingFlip u) = lorenzWingFlip (rk4Stage1 F 0 u) :=
    lorenz63Field_wingFlip α β γ u
  have hk2 : rk4Stage2 F Δt 0 (lorenzWingFlip u) = lorenzWingFlip (rk4Stage2 F Δt 0 u) := by
    rw [rk4Stage2_apply, rk4Stage2_apply, hk1, ← map_smul, ← map_add]
    exact lorenz63Field_wingFlip α β γ _
  have hk3 : rk4Stage3 F Δt 0 (lorenzWingFlip u) = lorenzWingFlip (rk4Stage3 F Δt 0 u) := by
    rw [rk4Stage3_apply, rk4Stage3_apply, hk2, ← map_smul, ← map_add]
    exact lorenz63Field_wingFlip α β γ _
  have hk4 : rk4Stage4 F Δt 0 (lorenzWingFlip u) = lorenzWingFlip (rk4Stage4 F Δt 0 u) := by
    rw [rk4Stage4_apply, rk4Stage4_apply, hk3, ← map_smul, ← map_add]
    exact lorenz63Field_wingFlip α β γ _
  rw [lorenz63RK4Step_def, lorenz63RK4Step_def, rk4Step_apply, rk4Step_apply,
    rk4Increment_apply, rk4Increment_apply, hk1, hk2, hk3, hk4]
  dsimp only [F]; simp only [map_add, map_smul]

/-- Simultaneous equivariance of `lorenz63StochStep` under `lorenzWingFlip`. -/
theorem lorenz63StochStep_wingFlip (α β γ Δt σ : ℝ) (u w : EuclideanSpace ℝ (Fin 3)) :
    lorenz63StochStep α β γ Δt σ (lorenzWingFlip u) (lorenzWingFlip w) =
      lorenzWingFlip (lorenz63StochStep α β γ Δt σ u w) := by
  rw [lorenz63StochStep_apply, lorenz63StochStep_apply, lorenz63RK4Step_wingFlip, map_add, map_smul]

/-- Orthogonal invariance of `stdGaussian (EuclideanSpace ℝ (Fin 3))` under `lorenzWingFlip`. -/
theorem stdGaussian_map_lorenzWingFlip :
    (stdGaussian (EuclideanSpace ℝ (Fin 3))).map lorenzWingFlip.toHomeomorph.toMeasurableEquiv =
      stdGaussian (EuclideanSpace ℝ (Fin 3)) :=
  stdGaussian_map lorenzWingFlip

/-- Pointwise equivariance of `lorenz63MarkovKernel` under `lorenzWingFlip`. -/
theorem lorenz63MarkovKernel_wingFlip (α β γ Δt σ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63MarkovKernel α β γ Δt σ (lorenzWingFlip u) =
      (lorenz63MarkovKernel α β γ Δt σ u).map lorenzWingFlip.toHomeomorph.toMeasurableEquiv := by
  let S := lorenzWingFlip.toHomeomorph.toMeasurableEquiv
  have hm : ∀ v, Measurable (lorenz63StochStep α β γ Δt σ v) := fun v ↦
    ((continuous_uncurry_lorenz63StochStep α β γ Δt σ).comp
      (continuous_const.prodMk continuous_id)).measurable
  rw [lorenz63MarkovKernel_apply, lorenz63MarkovKernel_apply, ← stdGaussian_map_lorenzWingFlip,
    Measure.map_map (hm _) S.measurable, Measure.map_map S.measurable (hm u),
    stdGaussian_map_lorenzWingFlip]
  congr 1; ext w i; exact congrArg (· i) (lorenz63StochStep_wingFlip α β γ Δt σ u w)

/-- Equivariance of `forecastPrior` for `lorenz63MarkovKernel` under `lorenzWingFlip`. -/
theorem forecastPrior_lorenz63MarkovKernel_map_wingFlip (α β γ Δt σ : ℝ)
    (π : Measure (EuclideanSpace ℝ (Fin 3))) :
    forecastPrior (lorenz63MarkovKernel α β γ Δt σ)
        (π.map lorenzWingFlip.toHomeomorph.toMeasurableEquiv) =
      (forecastPrior (lorenz63MarkovKernel α β γ Δt σ) π).map
        lorenzWingFlip.toHomeomorph.toMeasurableEquiv := by
  let S := lorenzWingFlip.toHomeomorph.toMeasurableEquiv
  let K := lorenz63MarkovKernel α β γ Δt σ
  rw [forecastPrior_apply, forecastPrior_apply]; ext B hB
  rw [Measure.bind_apply hB K.aemeasurable, Measure.map_apply S.measurable hB,
    Measure.bind_apply (hB.preimage S.measurable) K.aemeasurable,
    lintegral_map (K.measurable_coe hB) S.measurable]
  refine lintegral_congr fun u ↦ ?_
  change K (lorenzWingFlip u) B = K u (S ⁻¹' B)
  rw [lorenz63MarkovKernel_wingFlip, Measure.map_apply S.measurable hB]

/-- First Lorenz '63 observation operator: linear identity $\mathscr{H}(x, y, z) = (x, y, z)$. -/
def lorenzObsLinear : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := id
lemma lorenzObsLinear_def : lorenzObsLinear = (id : EuclideanSpace ℝ (Fin 3) → _) := rfl
@[simp, grind =] lemma lorenzObsLinear_apply (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzObsLinear u = u := rfl

/-- Borel measurability of `lorenzObsLinear`. -/
theorem measurable_lorenzObsLinear : Measurable lorenzObsLinear := measurable_id

/-- Injectivity of `lorenzObsLinear` on $\mathbb{R}^3$. -/
theorem injective_lorenzObsLinear : Function.Injective lorenzObsLinear := Function.injective_id

/-- Under `lorenzObsLinear`, `obsLikelihood lorenzObsLinear z` achieves its global maximum if and
only if $u = z$. -/
theorem obsLikelihood_lorenzObsLinear_eq_max_iff (z u : EuclideanSpace ℝ (Fin 3)) :
    obsLikelihood lorenzObsLinear z u = obsLikelihood lorenzObsLinear z z ↔ u = z := by
  rw [obsLikelihood_apply, obsLikelihood_apply, lorenzObsLinear_apply, lorenzObsLinear_apply,
    sub_self, stdGaussianObsDensity_apply, stdGaussianObsDensity_apply, norm_zero]
  have hpos : 0 < (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [mul_eq_mul_left_iff, or_iff_left hpos.ne', Real.exp_eq_exp]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))).symm

/-- Second Lorenz '63 observation operator: $\mathscr{H}(x, y, z) = (x^2, y^2, z^2)$. -/
noncomputable def lorenzObsFullQuad (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(u 0) ^ 2, (u 1) ^ 2, (u 2) ^ 2]

lemma lorenzObsFullQuad_def (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzObsFullQuad u = WithLp.toLp 2 ![(u 0) ^ 2, (u 1) ^ 2, (u 2) ^ 2] := rfl
@[simp, grind =] lemma lorenzObsFullQuad_apply_zero (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzObsFullQuad u 0 = (u 0) ^ 2 := rfl
@[simp, grind =] lemma lorenzObsFullQuad_apply_one (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzObsFullQuad u 1 = (u 1) ^ 2 := rfl
@[simp, grind =] lemma lorenzObsFullQuad_apply_two (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzObsFullQuad u 2 = (u 2) ^ 2 := rfl

/-- Continuity of `lorenzObsFullQuad`. -/
theorem continuous_lorenzObsFullQuad : Continuous lorenzObsFullQuad := by
  refine (contDiff_euclidean (n := ⊤).mpr fun i ↦ ?_).continuous
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2

/-- Borel measurability of `lorenzObsFullQuad`. -/
theorem measurable_lorenzObsFullQuad : Measurable lorenzObsFullQuad :=
  continuous_lorenzObsFullQuad.measurable

/-- Exact invariance of `lorenzObsFullQuad` under `lorenzWingFlip`. -/
@[simp, grind =] theorem lorenzObsFullQuad_wingFlip (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzObsFullQuad (lorenzWingFlip u) = lorenzObsFullQuad u := by
  ext i; fin_cases i <;> simp

/-- Exact invariance of `obsLikelihood lorenzObsFullQuad z` under `lorenzWingFlip`. -/
theorem obsLikelihood_lorenzObsFullQuad_wingFlip
    (z u : EuclideanSpace ℝ (Fin 3)) :
    obsLikelihood lorenzObsFullQuad z (lorenzWingFlip u) =
      obsLikelihood lorenzObsFullQuad z u := by
  rw [obsLikelihood_apply, obsLikelihood_apply, lorenzObsFullQuad_wingFlip]

/-- Equivariance of `assimilationStep` under `lorenzWingFlip` for `lorenzObsFullQuad`. -/
theorem assimilationStep_lorenzObsFullQuad_map_wingFlip (α β γ Δt σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) (π : Measure (EuclideanSpace ℝ (Fin 3))) :
    (assimilationStep (lorenz63MarkovKernel α β γ Δt σ) (obsLikelihood lorenzObsFullQuad z) π).map
        lorenzWingFlip.toHomeomorph.toMeasurableEquiv =
      assimilationStep (lorenz63MarkovKernel α β γ Δt σ) (obsLikelihood lorenzObsFullQuad z)
        (π.map lorenzWingFlip.toHomeomorph.toMeasurableEquiv) := by
  let S := lorenzWingFlip.toHomeomorph.toMeasurableEquiv
  have hcomp : obsLikelihood lorenzObsFullQuad z ∘ S = obsLikelihood lorenzObsFullQuad z :=
    funext (obsLikelihood_lorenzObsFullQuad_wingFlip z)
  rw [assimilationStep_apply, assimilationStep_apply, ← forecastPrior_apply, ← forecastPrior_apply]
  nth_rw 1 [← hcomp]
  rw [map_measurableEquiv_boltzmannGibbs S (obsLikelihood lorenzObsFullQuad z),
    forecastPrior_lorenz63MarkovKernel_map_wingFlip]

/-- One-step Bayesian posterior wing-symmetry preservation under `lorenzObsFullQuad`. -/
theorem assimilationStep_lorenzObsFullQuad_wingFlip_invariant (α β γ Δt σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) {π : Measure (EuclideanSpace ℝ (Fin 3))}
    (hπ : π.map lorenzWingFlip.toHomeomorph.toMeasurableEquiv = π) :
    (assimilationStep (lorenz63MarkovKernel α β γ Δt σ) (obsLikelihood lorenzObsFullQuad z) π).map
        lorenzWingFlip.toHomeomorph.toMeasurableEquiv =
      assimilationStep (lorenz63MarkovKernel α β γ Δt σ) (obsLikelihood lorenzObsFullQuad z) π := by
  rw [assimilationStep_lorenzObsFullQuad_map_wingFlip, hπ]

/-- Multi-step Bayesian posterior wing-symmetry theorem for `lorenzObsFullQuad`: starting from any
wing-flip-invariant prior $\pi_0$, `filteringPosteriorFlow` remains wing-flip invariant at all
times $t \in \mathbb{N}$ for every observation sequence $z$. -/
theorem filteringPosteriorFlow_lorenzObsFullQuad_wingFlip_invariant (α β γ Δt σ : ℝ)
    {π₀ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hπ₀ : π₀.map lorenzWingFlip.toHomeomorph.toMeasurableEquiv = π₀)
    (z : ℕ → EuclideanSpace ℝ (Fin 3)) (t : ℕ) :
    (filteringPosteriorFlow π₀ (fun _ ↦ lorenz63MarkovKernel α β γ Δt σ)
        (fun s ↦ obsLikelihood lorenzObsFullQuad (z s)) t).map
        lorenzWingFlip.toHomeomorph.toMeasurableEquiv =
      filteringPosteriorFlow π₀ (fun _ ↦ lorenz63MarkovKernel α β γ Δt σ)
        (fun s ↦ obsLikelihood lorenzObsFullQuad (z s)) t := by
  induction t with
  | zero => rw [filteringPosteriorFlow_zero]; exact hπ₀
  | succ s ih =>
    rw [filteringPosteriorFlow_succ]
    exact assimilationStep_lorenzObsFullQuad_wingFlip_invariant α β γ Δt σ (z s) ih

/-- Wing-flip symmetry preservation of `temperedPosterior` under `lorenzObsFullQuad`. -/
theorem temperedPosterior_lorenzObsFullQuad_wingFlip_invariant (z : EuclideanSpace ℝ (Fin 3))
    (φ : ℝ) {p : Measure (EuclideanSpace ℝ (Fin 3))}
    (hp : p.map lorenzWingFlip.toHomeomorph.toMeasurableEquiv = p) :
    (temperedPosterior (obsLikelihood lorenzObsFullQuad z) φ p).map
        lorenzWingFlip.toHomeomorph.toMeasurableEquiv =
      temperedPosterior (obsLikelihood lorenzObsFullQuad z) φ p := by
  let S := lorenzWingFlip.toHomeomorph.toMeasurableEquiv
  have hcomp : obsLikelihood lorenzObsFullQuad z ∘ S = obsLikelihood lorenzObsFullQuad z :=
    funext (obsLikelihood_lorenzObsFullQuad_wingFlip z)
  nth_rw 1 [← hcomp]
  rw [map_measurableEquiv_temperedPosterior S (obsLikelihood lorenzObsFullQuad z) φ p, hp]

/-- Unambiguous positive-$z$ identifiability under `lorenzObsFullQuad`: for $u_2, v_2 \ge 0$,
$(u_2)^2 = (v_2)^2 \iff u_2 = v_2$. -/
theorem lorenzObsFullQuad_apply_two_eq_iff_of_nonneg {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : 0 ≤ u 2) (hv : 0 ≤ v 2) :
    lorenzObsFullQuad u 2 = lorenzObsFullQuad v 2 ↔ u 2 = v 2 := by
  rw [lorenzObsFullQuad_apply_two, lorenzObsFullQuad_apply_two, sq_eq_sq₀ hu hv]

/-- Third Lorenz '63 observation operator: $\mathscr{H}(x, y, z) = (x^2, y, z)$. -/
noncomputable def lorenzObsPartialQuad (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(u 0) ^ 2, u 1, u 2]

lemma lorenzObsPartialQuad_def (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzObsPartialQuad u = WithLp.toLp 2 ![(u 0) ^ 2, u 1, u 2] := rfl
@[simp, grind =] lemma lorenzObsPartialQuad_apply_zero (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzObsPartialQuad u 0 = (u 0) ^ 2 := rfl
@[simp, grind =] lemma lorenzObsPartialQuad_apply_one (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzObsPartialQuad u 1 = u 1 := rfl
@[simp, grind =] lemma lorenzObsPartialQuad_apply_two (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzObsPartialQuad u 2 = u 2 := rfl

/-- Continuity of `lorenzObsPartialQuad`. -/
theorem continuous_lorenzObsPartialQuad : Continuous lorenzObsPartialQuad := by
  refine (contDiff_euclidean (n := ⊤).mpr fun i ↦ ?_).continuous; fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

/-- Borel measurability of `lorenzObsPartialQuad`. -/
theorem measurable_lorenzObsPartialQuad : Measurable lorenzObsPartialQuad :=
  continuous_lorenzObsPartialQuad.measurable

/-- `lorenzObsPartialQuad` identifies $u$ with `lorenzWingFlip u` if and only if $u_1 = 0$. -/
theorem lorenzObsPartialQuad_wingFlip_eq_iff (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzObsPartialQuad (lorenzWingFlip u) = lorenzObsPartialQuad u ↔ u 1 = 0 := by
  refine ⟨fun h ↦ ?_, fun hu1 ↦ by ext i; fin_cases i <;> simp [hu1]⟩
  have hc := congrArg (· 1) h
  simp only [lorenzObsPartialQuad_apply_one, lorenzWingFlip_apply_one] at hc; linarith

/-- For $\gamma > 0$ and $\beta > 1$, `lorenzObsPartialQuad` separates $C_+$ and $C_-$. -/
theorem lorenzObsPartialQuad_wingEquilibriumPos_ne_neg {β γ : ℝ} (hγ : 0 < γ) (hβ : 1 < β) :
    lorenzObsPartialQuad (lorenzWingEquilibriumPos β γ) ≠
      lorenzObsPartialQuad (lorenzWingEquilibriumNeg β γ) := by
  rw [← lorenzWingFlip_wingEquilibriumPos, ne_comm, ne_eq, lorenzObsPartialQuad_wingFlip_eq_iff,
    lorenzWingEquilibriumPos_apply_one]
  exact (Real.sqrt_pos.mpr (mul_pos hγ (sub_pos.mpr hβ))).ne'

/-- Exact characterization of strict likelihood wing discrimination under `lorenzObsPartialQuad`:
the likelihood strictly favors $u$ over `lorenzWingFlip u` if and only if $u_1 z_1 > 0$. -/
theorem obsLikelihood_lorenzObsPartialQuad_wingFlip_lt_iff (z u : EuclideanSpace ℝ (Fin 3)) :
    obsLikelihood lorenzObsPartialQuad z (lorenzWingFlip u) <
        obsLikelihood lorenzObsPartialQuad z u ↔ 0 < u 1 * z 1 := by
  rw [obsLikelihood_apply, obsLikelihood_apply, stdGaussianObsDensity_apply,
    stdGaussianObsDensity_apply]
  have hpos : 0 < (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [mul_lt_mul_iff_right₀ hpos, Real.exp_lt_exp]
  have hu : ‖z - lorenzObsPartialQuad u‖ ^ 2 =
      (z 0 - (u 0) ^ 2) ^ 2 + (z 1 - u 1) ^ 2 + (z 2 - u 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
  have hsu : ‖z - lorenzObsPartialQuad (lorenzWingFlip u)‖ ^ 2 =
      (z 0 - (u 0) ^ 2) ^ 2 + (z 1 + u 1) ^ 2 + (z 2 - u 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [sub_neg_eq_add]
  rw [hu, hsu]; constructor <;> intro h <;> nlinarith

/-- Strict likelihood wing discrimination under `lorenzObsPartialQuad` whenever $u_1 z_1 > 0$. -/
theorem obsLikelihood_lorenzObsPartialQuad_wingFlip_lt {z u : EuclideanSpace ℝ (Fin 3)}
    (huz : 0 < u 1 * z 1) :
    obsLikelihood lorenzObsPartialQuad z (lorenzWingFlip u) <
      obsLikelihood lorenzObsPartialQuad z u :=
  (obsLikelihood_lorenzObsPartialQuad_wingFlip_lt_iff z u).mpr huz

end WingFlipAndObservations

/-! ### Concrete 50-particle Lorenz '63 paper-parameter instantiation -/

section PaperParameterVerification

/-- If $x : \mathrm{Fin}\,N \to \mathbb{R}^3$ is permuted by $\tau : \mathrm{Fin}\,N \simeq
\mathrm{Fin}\,N$ under `lorenzWingFlip`, `uniformParticleMeasure x` is wing-flip invariant. -/
theorem uniformParticleMeasure_map_wingFlip_of_equiv {N : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin 3)} (τ : Fin N ≃ Fin N)
    (hτ : ∀ ℓ, lorenzWingFlip (x ℓ) = x (τ ℓ)) :
    (uniformParticleMeasure x).map lorenzWingFlip.toHomeomorph.toMeasurableEquiv =
      uniformParticleMeasure x := by
  let S := lorenzWingFlip.toHomeomorph.toMeasurableEquiv
  rw [uniformParticleMeasure_def, map_particleMeasure _ x S.measurable]; ext A hA
  rw [particleMeasure_apply _ _ hA, particleMeasure_apply _ _ hA]
  have hcomp : ∀ ℓ : Fin N, (S ∘ x) ℓ = x (τ ℓ) := hτ
  simp_rw [hcomp]; exact Equiv.sum_comp τ fun ℓ ↦ ENNReal.ofReal ((N : ℝ)⁻¹) * A.indicator 1 (x ℓ)

/-- Concrete 50-particle wing-flip-symmetric ensemble on `EuclideanSpace ℝ (Fin 3)` anchored at
`lorenz63PaperInit` and paired via `Fin.revPerm`. -/
noncomputable def lorenz63SymmetricEnsemble (ℓ : Fin 50) : EuclideanSpace ℝ (Fin 3) :=
  if ℓ.1 < 25 then lorenz63PaperInit + (ℓ.1 : ℝ) • WithLp.toLp 2 ![1, 0, 0]
  else lorenzWingFlip (lorenz63PaperInit + ((Fin.revPerm ℓ).1 : ℝ) • WithLp.toLp 2 ![1, 0, 0])

@[simp, grind =] lemma lorenz63SymmetricEnsemble_zero :
    lorenz63SymmetricEnsemble 0 = lorenz63PaperInit := by
  simp [lorenz63SymmetricEnsemble]

private lemma lorenzWingFlip_lorenz63SymmetricEnsemble (ℓ : Fin 50) :
    lorenzWingFlip (lorenz63SymmetricEnsemble ℓ) = lorenz63SymmetricEnsemble (Fin.revPerm ℓ) := by
  dsimp only [lorenz63SymmetricEnsemble]; rw [Fin.revPerm_apply]
  by_cases h : ℓ.1 < 25
  · have hnot : ¬ ℓ.rev.1 < 25 := by rw [Fin.val_rev]; omega
    simp only [h, hnot, ↓reduceIte, Fin.revPerm_apply, Fin.rev_rev]
  · have hlt : ℓ.rev.1 < 25 := by rw [Fin.val_rev]; omega
    simp only [h, hlt, ↓reduceIte, lorenzWingFlip_involutive]

/-- Simultaneous verification on the paper's Lorenz '63 parameters ($N = 50$, $\alpha = 10$,
$\beta = 28$, $\gamma = 8/3$, $\Delta t = 1/100$, $\sigma = 1/10$, `lorenz63PaperInit`): negative
divergence $-41/3 < 0$, three distinct RK4-stationary equilibria, `IsProbabilityMeasure` along
`filteringPosteriorFlow` for all three observation operators, exact wing-flip posterior symmetry
under `lorenzObsFullQuad`, strict likelihood preference for $C_+$ over $C_-$ under
`lorenzObsPartialQuad`, positive spread, and RMSE/ES orthogonal decomposition. -/
theorem nonvacuous_lorenz63_paper_parameters :
    let α := lorenz63ClassicAlpha; let β := lorenz63ClassicBeta; let γ := lorenz63ClassicGamma
    let K := fun _ : ℕ ↦ lorenz63MarkovKernel α β γ (1 / 100) (1 / 10)
    let π₀ := uniformParticleMeasure lorenz63SymmetricEnsemble
    let Cpos := lorenzWingEquilibriumPos β γ; let Cneg := lorenzWingEquilibriumNeg β γ
    lorenz63SymmetricEnsemble 0 = lorenz63PaperInit ∧
      TauCeti.PDE.pointwiseDiv (lorenz63Field α β γ) lorenz63PaperInit = -41 / 3 ∧
      TauCeti.PDE.pointwiseDiv (lorenz63Field α β γ) lorenz63PaperInit < 0 ∧
      (Cpos ≠ 0 ∧ Cneg ≠ 0 ∧ Cpos ≠ Cneg) ∧
      lorenz63RK4Step α β γ (1 / 100) Cpos = Cpos ∧
      lorenz63RK4Step α β γ (1 / 100) Cneg = Cneg ∧
      (∀ (z : ℕ → EuclideanSpace ℝ (Fin 3)) (t : ℕ),
        IsProbabilityMeasure
          (filteringPosteriorFlow π₀ K (fun s ↦ obsLikelihood lorenzObsLinear (z s)) t) ∧
        IsProbabilityMeasure
          (filteringPosteriorFlow π₀ K (fun s ↦ obsLikelihood lorenzObsFullQuad (z s)) t) ∧
        IsProbabilityMeasure
          (filteringPosteriorFlow π₀ K (fun s ↦ obsLikelihood lorenzObsPartialQuad (z s)) t)) ∧
      (∀ (z : ℕ → EuclideanSpace ℝ (Fin 3)) (t : ℕ),
        (filteringPosteriorFlow π₀ K (fun s ↦ obsLikelihood lorenzObsFullQuad (z s)) t).map
            lorenzWingFlip.toHomeomorph.toMeasurableEquiv =
          filteringPosteriorFlow π₀ K (fun s ↦ obsLikelihood lorenzObsFullQuad (z s)) t) ∧
      obsLikelihood lorenzObsPartialQuad (lorenzObsPartialQuad Cpos) Cneg <
        obsLikelihood lorenzObsPartialQuad (lorenzObsPartialQuad Cpos) Cpos ∧
      0 < ensembleSpread lorenz63SymmetricEnsemble ∧
      (50 : ℝ)⁻¹ * ∑ ℓ : Fin 50, ‖lorenz63SymmetricEnsemble ℓ - lorenz63PaperInit‖ ^ 2 =
        ensembleRMSE lorenz63SymmetricEnsemble lorenz63PaperInit ^ 2 +
          ensembleSpread lorenz63SymmetricEnsemble ^ 2 := by
  dsimp only
  have hγ : 0 < lorenz63ClassicGamma := by rw [lorenz63ClassicGamma_def]; norm_num
  have hβ : 1 < lorenz63ClassicBeta := by rw [lorenz63ClassicBeta_def]; norm_num
  have hN50 : 0 < 50 := by omega
  have hπ₀_prob : IsProbabilityMeasure (uniformParticleMeasure lorenz63SymmetricEnsemble) :=
    isProbabilityMeasure_uniformParticleMeasure hN50 lorenz63SymmetricEnsemble
  have hπ₀_symm := uniformParticleMeasure_map_wingFlip_of_equiv Fin.revPerm
    lorenzWingFlip_lorenz63SymmetricEnsemble
  refine ⟨lorenz63SymmetricEnsemble_zero, pointwiseDiv_lorenz63Field_classic lorenz63PaperInit,
    by rw [pointwiseDiv_lorenz63Field_classic]; norm_num,
    equilibria_lorenz63_pairwise_distinct hγ hβ,
    lorenz63RK4Step_wingEquilibriumPos _ _ hγ.le hβ.le,
    lorenz63RK4Step_wingEquilibriumNeg _ _ hγ.le hβ.le,
    fun z t ↦ ⟨isProbabilityMeasure_filteringPosteriorFlow _ _
        (fun _ ↦ measurable_lorenzObsLinear) z t,
      isProbabilityMeasure_filteringPosteriorFlow _ _ (fun _ ↦ measurable_lorenzObsFullQuad) z t,
      isProbabilityMeasure_filteringPosteriorFlow _ _
        (fun _ ↦ measurable_lorenzObsPartialQuad) z t⟩,
    filteringPosteriorFlow_lorenzObsFullQuad_wingFlip_invariant _ _ _ _ _ hπ₀_symm, ?_, ?_,
    mean_sq_dist_eq_ensembleRMSE_sq_add_ensembleSpread_sq hN50 lorenz63SymmetricEnsemble
      lorenz63PaperInit⟩
  · rw [← lorenzWingFlip_wingEquilibriumPos]
    refine obsLikelihood_lorenzObsPartialQuad_wingFlip_lt ?_
    rw [lorenzObsPartialQuad_apply_one, lorenzWingEquilibriumPos_apply_one]
    have hpos := Real.sqrt_pos.mpr (mul_pos hγ (sub_pos.mpr hβ))
    exact mul_pos hpos hpos
  · rw [ensembleSpread_apply, Real.sqrt_pos]; refine mul_pos (by norm_num) ?_
    have hne : lorenz63SymmetricEnsemble ⟨0, by omega⟩ -
          ensembleMeanVec lorenz63SymmetricEnsemble ≠ 0 ∨
        lorenz63SymmetricEnsemble ⟨1, by omega⟩ -
          ensembleMeanVec lorenz63SymmetricEnsemble ≠ 0 := by
      by_contra! hboth
      have heq : lorenz63SymmetricEnsemble ⟨0, by omega⟩ =
          lorenz63SymmetricEnsemble ⟨1, by omega⟩ := by
        rw [sub_eq_zero.mp hboth.1, sub_eq_zero.mp hboth.2]
      have hc := congrArg (· 0) heq; simp [lorenz63SymmetricEnsemble] at hc
    rcases hne with h0 | h1
    · exact Finset.sum_pos' (fun ℓ _ ↦ sq_nonneg _)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0)⟩
    · exact Finset.sum_pos' (fun ℓ _ ↦ sq_nonneg _)
        ⟨⟨1, by omega⟩, Finset.mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1)⟩

end PaperParameterVerification

end Papers.arxiv_2112_15216
