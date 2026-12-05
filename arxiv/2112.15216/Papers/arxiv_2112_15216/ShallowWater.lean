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

public import PaperLib.Analysis.PrimitiveEquations.GeostrophicBalance
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Rotating Shallow Water Model, Geostrophic Balance, and Spectral Random Fields

This module formalizes the stochastic rotating shallow water (SRSW) partial differential operators
under Stochastic Advection by Lie Transport (SALT), geostrophic balance of initial velocity and
stochastic forcing fields, the two-dimensional spectral random field generator with orthogonal
Fourier increments and inverse-Fourier spatial covariance, and the canonical isometric isomorphism
between Hilbert bases representing equivalent stochastic transport mode expansions:

* planar scalar curl $\mathrm{curl}\,v = \partial_1 v^2 - \partial_2 v^1$, SALT Lie directional
  advection $\mathcal{L}_\xi v = (\xi \cdot \nabla) v$, SALT transpose velocity-gradient stretching
  $\mathcal{A}_\xi v = \sum_{j=1}^2 v_j \nabla \xi^j$, total circulation transport
  $(\mathcal{L}_\xi + \mathcal{A}_\xi) v$, circulation velocity $v = \varepsilon u + \mathcal{R}$,
  dimensionless pressure $p = (h - b) / (\varepsilon \mathscr{F})$, SRSW momentum drift
  $(u \cdot \nabla) v + f \hat{z} \times u + \nabla p$, and continuity flux divergence
  $\mathrm{div}(h \xi)$;
* Cartan's planar SALT identity $(\mathcal{L}_\xi + \mathcal{A}_\xi) v =
  \nabla \langle \xi, v \rangle + (\mathrm{curl}\,v)\,J\xi$, curl–divergence commutation
  $\mathrm{curl}((\mathcal{L}_\xi + \mathcal{A}_\xi) v) = \mathrm{div}((\mathrm{curl}\,v)\,\xi)$,
  and exact material advection of SALT potential vorticity $q = (\mathrm{curl}\,v) / h$;
* geostrophic random velocity $R^v = (-(g / f)\,\partial_y R^p, (g / f)\,\partial_x R^p)$, its
  identification with $g\,u_f[R^p]$, Coriolis–pressure force equilibrium, simultaneous
  orthogonality to both pressure-gradient and Coriolis forces, exact $f$-plane solenoidality, and
  $\beta$-plane planetary vorticity balance;
* discrete wave vectors $\mu_{jk}$, wave-number cell volume $\Delta\mu$, Gaussian spectral density
  $Q(\mu) = C^2 \exp(-2\|\mu\|^2 / \sigma^2)$, complex spectral Fourier coefficients and increments
  with uniform random phase shifts on $[0, 1]$, grid periodicity, zero mean, increment
  orthogonality, inverse-Fourier covariance identity, and concrete product-measure instantiation on
  `G → ℝ`;
* the canonical unitary / orthogonal linear isometry `hilbertBasisIsometry` mapping one
  `HilbertBasis` to another over the same index type.

## Main declarations

* `TauCeti.PDE.planarCurl`, `TauCeti.PDE.planarCurl_grad_eq_zero`,
  `TauCeti.PDE.planarCurl_srswCirculationVel`: planar scalar curl and circulation vorticity.
* `TauCeti.PDE.saltLieAdvect`, `TauCeti.PDE.saltStretch`, `TauCeti.PDE.saltCirculationOp`,
  `TauCeti.PDE.srswCirculationVel`, `TauCeti.PDE.srswPressure`, `TauCeti.PDE.srswMomentumDrift`,
  `TauCeti.PDE.srswContinuityFluxDiv`: SALT SRSW differential, drift, and flux operators.
* `TauCeti.PDE.saltCirculationOp_eq_grad_inner_add_curl`,
  `TauCeti.PDE.planarCurl_saltCirculationOp`, `TauCeti.PDE.saltPotentialVorticity_advection`:
  Cartan's planar SALT identity, curl–divergence commutation, and potential vorticity transport.
* `TauCeti.PDE.geostrophicRandomVel`,
  `TauCeti.PDE.geostrophicRandomVel_eq_smul_fPlaneGeostrophicField`,
  `TauCeti.PDE.coriolis_geostrophicRandomVel_add_grad_eq_zero`,
  `TauCeti.PDE.inner_geostrophicRandomVel_grad_eq_zero`,
  `TauCeti.PDE.inner_geostrophicRandomVel_coriolis_eq_zero`,
  `TauCeti.PDE.pointwiseDiv_geostrophicRandomVel_eq_zero`: geostrophic random velocity balance,
  force orthogonality, and exact $f$-plane solenoidality.
* `TauCeti.PDE.spectralWaveVec`, `TauCeti.PDE.spectralWaveVolume`,
  `TauCeti.PDE.spectralGaussianDensity`, `TauCeti.PDE.spectralFourierCoeff`,
  `TauCeti.PDE.spectralFourierIncrement`, `TauCeti.PDE.spectralRandomField`: two-dimensional
  spectral random field generator.
* `TauCeti.PDE.spectralRandomField_eq_sqrt_sum`, `TauCeti.PDE.spectralRandomField_grid_periodic`,
  `TauCeti.PDE.integral_unitInterval_exp_two_pi_I`, `TauCeti.PDE.unitIntervalMeasure`,
  `TauCeti.PDE.uniformPhaseMeasure`, `TauCeti.PDE.uniformPhaseCoord`,
  `TauCeti.PDE.integral_spectralFourierIncrement_eq_zero`,
  `TauCeti.PDE.integral_spectralRandomField_eq_zero`,
  `TauCeti.PDE.integral_spectralFourierIncrement_mul_conj_of_ne`,
  `TauCeti.PDE.integral_spectralFourierIncrement_mul_conj_self`,
  `TauCeti.PDE.covariance_spectralRandomField_eq_invFourierSum`,
  `TauCeti.PDE.covariance_spectralRandomField_uniformPhaseMeasure`,
  `TauCeti.PDE.variance_spectralRandomField_uniformPhaseMeasure_pos`: orthogonal increment moments,
  inverse-Fourier spatial covariance, and concrete non-degenerate uniform-phase instantiation.
* `TauCeti.PDE.hilbertBasisIsometry`, `TauCeti.PDE.hilbertBasisIsometry_apply_basis`,
  `TauCeti.PDE.hilbertBasisIsometry_symm`: canonical isometric equivalence between Hilbert bases.

## Source correspondence

In `arXiv:2112.15216v1` (`LeeuwenCrisanLangPotthastfirst.tex`, Section 4):

* `\label{model}`, `\label{model1}`, `\label{model2}` — `TauCeti.PDE.planarCurl`,
  `TauCeti.PDE.saltLieAdvect`, `TauCeti.PDE.saltStretch`, `TauCeti.PDE.saltCirculationOp`,
  `TauCeti.PDE.srswCirculationVel`, `TauCeti.PDE.srswPressure`, `TauCeti.PDE.srswMomentumDrift`,
  `TauCeti.PDE.srswContinuityFluxDiv`, `TauCeti.PDE.planarCurl_grad_eq_zero`,
  `TauCeti.PDE.planarCurl_srswCirculationVel`,
  `TauCeti.PDE.saltCirculationOp_eq_grad_inner_add_curl`,
  `TauCeti.PDE.planarCurl_saltCirculationOp`, `TauCeti.PDE.saltPotentialVorticity_advection`.
* `\label{balance}`, `\label{balance1}`, `\label{balance2}` — `TauCeti.PDE.geostrophicRandomVel`,
  `TauCeti.PDE.geostrophicRandomVel_eq_smul_fPlaneGeostrophicField`,
  `TauCeti.PDE.coriolis_geostrophicRandomVel_add_grad_eq_zero`,
  `TauCeti.PDE.coriolis_geostrophicRandomVel_add_smul_grad_eq_zero`,
  `TauCeti.PDE.isInGeostrophicBalanceOn_geostrophicRandomVel`,
  `TauCeti.PDE.inner_geostrophicRandomVel_grad_eq_zero`,
  `TauCeti.PDE.inner_geostrophicRandomVel_coriolis_eq_zero`,
  `TauCeti.PDE.pointwiseDiv_geostrophicRandomVel_eq_zero`,
  `TauCeti.PDE.betaPlaneParam_mul_pointwiseDiv_smul_betaPlaneGeostrophicField`.
* `\label{Ri}`, `\label{stochrandomfield}`, `\label{Rifinal}` — `TauCeti.PDE.spectralWaveVec`,
  `TauCeti.PDE.spectralWaveVolume`, `TauCeti.PDE.spectralGaussianDensity`,
  `TauCeti.PDE.spectralFourierCoeff`, `TauCeti.PDE.spectralFourierIncrement`,
  `TauCeti.PDE.spectralRandomField`, `TauCeti.PDE.spectralRandomField_eq_sqrt_sum`,
  `TauCeti.PDE.spectralRandomField_grid_periodic`,
  `TauCeti.PDE.integral_unitInterval_exp_two_pi_I`, `TauCeti.PDE.unitIntervalMeasure`,
  `TauCeti.PDE.uniformPhaseMeasure`, `TauCeti.PDE.uniformPhaseCoord`,
  `TauCeti.PDE.integral_spectralFourierIncrement_eq_zero`,
  `TauCeti.PDE.integral_spectralRandomField_eq_zero`,
  `TauCeti.PDE.integral_spectralFourierIncrement_mul_conj_of_ne`,
  `TauCeti.PDE.integral_spectralFourierIncrement_mul_conj_self`,
  `TauCeti.PDE.covariance_spectralRandomField_eq_invFourierSum`,
  `TauCeti.PDE.covariance_spectralRandomField_uniformPhaseMeasure`,
  `TauCeti.PDE.variance_spectralRandomField_uniformPhaseMeasure_pos`.
* Section 4.1.2 (orthonormal basis isomorphism) — `TauCeti.PDE.hilbertBasisIsometry`,
  `TauCeti.PDE.hilbertBasisIsometry_apply_basis`, `TauCeti.PDE.hilbertBasisIsometry_symm`.

-/

@[expose] public section

noncomputable section

open TauCeti.PDE

namespace Papers.arxiv_2112_15216

open InnerProductSpace _root_.MeasureTheory ProbabilityTheory Set
open scoped Gradient InnerProductSpace Topology

/-! ### SALT SRSW differential operators and potential vorticity calculus -/

section SaltOperators

/-- Planar scalar curl $\mathrm{curl}\,v(x) = \partial_0 v_1(x) - \partial_1 v_0(x)$ of a
horizontal vector field $v : \mathbb{R}^2 \to \mathbb{R}^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
def planarCurl (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single 0 1) 1 - fderiv ℝ v x (EuclideanSpace.single 1 1) 0

theorem planarCurl_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarCurl v = fun x ↦
      fderiv ℝ v x (EuclideanSpace.single 0 1) 1 - fderiv ℝ v x (EuclideanSpace.single 1 1) 0 := rfl

@[simp, grind =] theorem planarCurl_apply (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl v x =
      fderiv ℝ v x (EuclideanSpace.single 0 1) 1 - fderiv ℝ v x (EuclideanSpace.single 1 1) 0 := rfl

/-- Directional Lie advection $\mathcal{L}_\xi v(x) = (\xi(x) \cdot \nabla) v(x) = D v(x)(\xi(x))$
of a planar vector field $v$ along a transport vector field $\xi$ on `EuclideanSpace ℝ (Fin 2)`. -/
def saltLieAdvect (ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ v x (ξ x)

theorem saltLieAdvect_def (ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    saltLieAdvect ξ v = fun x ↦ fderiv ℝ v x (ξ x) := rfl

@[simp, grind =] theorem saltLieAdvect_apply
    (ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    saltLieAdvect ξ v x = fderiv ℝ v x (ξ x) := rfl

/-- Identification of `saltLieAdvect` with `directionalConvection` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem saltLieAdvect_eq_directionalConvection
    (ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    saltLieAdvect ξ v x = directionalConvection ξ v x := by
  rw [saltLieAdvect_apply, directionalConvection_apply]

/-- Transpose velocity-gradient stretching operator
$(\mathcal{A}_\xi v(x))_k = \sum_{j=0}^1 v_j(x)\,\partial_k \xi_j(x)$ of SALT 1-form transport on
`EuclideanSpace ℝ (Fin 2)`. -/
def saltStretch (ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k : Fin 2 ↦ ∑ j : Fin 2, v x j * fderiv ℝ ξ x (EuclideanSpace.single k 1) j

theorem saltStretch_def (ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    saltStretch ξ v x =
      WithLp.toLp 2 fun k : Fin 2 ↦
        ∑ j : Fin 2, v x j * fderiv ℝ ξ x (EuclideanSpace.single k 1) j := rfl

@[simp, grind =] theorem saltStretch_apply
    (ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    saltStretch ξ v x k = ∑ j : Fin 2, v x j * fderiv ℝ ξ x (EuclideanSpace.single k 1) j := rfl

/-- Total SALT circulation transport operator
$(\mathcal{L}_\xi + \mathcal{A}_\xi) v(x) = \mathcal{L}_\xi v(x) + \mathcal{A}_\xi v(x)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def saltCirculationOp (ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  saltLieAdvect ξ v x + saltStretch ξ v x

theorem saltCirculationOp_def (ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    saltCirculationOp ξ v = fun x ↦ saltLieAdvect ξ v x + saltStretch ξ v x := rfl

@[simp, grind =] theorem saltCirculationOp_apply
    (ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    saltCirculationOp ξ v x = saltLieAdvect ξ v x + saltStretch ξ v x := rfl

/-- Total circulation velocity $v(x) = \varepsilon u(x) + \mathcal{R}(x)$ combining Rossby-scaled
relative velocity $\varepsilon u$ with planetary rotation vector potential $\mathcal{R}$. -/
def srswCirculationVel (ε : ℝ) (u R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ε • u x + R x

theorem srswCirculationVel_def (ε : ℝ)
    (u R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    srswCirculationVel ε u R = fun x ↦ ε • u x + R x := rfl

@[simp, grind =] theorem srswCirculationVel_apply (ε : ℝ)
    (u R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    srswCirculationVel ε u R x = ε • u x + R x := rfl

/-- Nondimensional SRSW pressure $p(x) = (h(x) - b(x)) / (\varepsilon \mathscr{F})$ from total
fluid depth $h$, bottom topography $b$, Rossby number $\varepsilon$, and Froude number
$\mathscr{F}$. -/
def srswPressure (ε Froude : ℝ) (h b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (h x - b x) / (ε * Froude)

theorem srswPressure_def (ε Froude : ℝ) (h b : EuclideanSpace ℝ (Fin 2) → ℝ) :
    srswPressure ε Froude h b = fun x ↦ (h x - b x) / (ε * Froude) := rfl

@[simp, grind =] theorem srswPressure_apply (ε Froude : ℝ) (h b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    srswPressure ε Froude h b x = (h x - b x) / (ε * Froude) := rfl

/-- Deterministic momentum drift operator
$(u \cdot \nabla) v(x) + f(x)\,J(u(x)) + \nabla p(x)$ of the rotating shallow water equations on
`EuclideanSpace ℝ (Fin 2)`, where $J(u) = (-u_1, u_0) = \hat{z} \times u$. -/
def srswMomentumDrift (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (f p : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  saltLieAdvect u v x + f x • planarQuarterTurnOp (u x) + ∇ p x

theorem srswMomentumDrift_def (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (f p : EuclideanSpace ℝ (Fin 2) → ℝ) :
    srswMomentumDrift u v f p =
      fun x ↦ saltLieAdvect u v x + f x • planarQuarterTurnOp (u x) + ∇ p x := rfl

@[simp, grind =] theorem srswMomentumDrift_apply
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (f p : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    srswMomentumDrift u v f p x =
      saltLieAdvect u v x + f x • planarQuarterTurnOp (u x) + ∇ p x := rfl

/-- Continuity mass-flux divergence $\mathrm{div}(h \xi)(x)$ appearing in both deterministic depth
transport ($\xi = u$) and SALT stochastic depth transport ($\xi = \xi_i$). -/
def srswContinuityFluxDiv (ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pointwiseDiv (fun y ↦ h y • ξ y) x

theorem srswContinuityFluxDiv_def (ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    srswContinuityFluxDiv ξ h = fun x ↦ pointwiseDiv (fun y ↦ h y • ξ y) x := rfl

@[simp, grind =] theorem srswContinuityFluxDiv_apply
    (ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    srswContinuityFluxDiv ξ h x = pointwiseDiv (fun y ↦ h y • ξ y) x := rfl

private lemma inner_single_eq_coord (w : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    ⟪w, EuclideanSpace.single k 1⟫_ℝ = w k := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases k <;> simp

private lemma gradient_apply_coord (q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    ∇ q x k = fderiv ℝ q x (EuclideanSpace.single k 1) := by
  rw [← inner_single_eq_coord, inner_gradient_left]

private lemma euclidean_decompose_two (w : EuclideanSpace ℝ (Fin 2)) :
    w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma planarCurl_add_of_diff
    {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    planarCurl (fun y ↦ u y + w y) x = planarCurl u x + planarCurl w x := by
  simp only [planarCurl_apply, fderiv_fun_add hu hw, add_apply, PiLp.add_apply]; ring

private lemma contDiff_planarCurl_of_two
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 1 (planarCurl v) := by
  have hfv : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (m := 1) (by norm_num)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
    (hfv.clm_apply contDiff_const)).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (hfv.clm_apply contDiff_const))

private lemma planarCurl_planarQuarterTurnOp_comp
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hW : DifferentiableAt ℝ W x) :
    planarCurl (fun y ↦ planarQuarterTurnOp (W y)) x = pointwiseDiv W x := by
  have hd : HasFDerivAt (fun y ↦ planarQuarterTurnOp (W y))
      (planarQuarterTurnOp.toContinuousLinearMap.comp (fderiv ℝ W x)) x :=
    planarQuarterTurnOp.toContinuousLinearMap.hasFDerivAt.comp x hW.hasFDerivAt
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb0 : b 0 = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  rw [planarCurl_apply, hd.fderiv, pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ b,
    Fin.sum_univ_two, hb0, hb1, real_inner_comm _ (EuclideanSpace.single 0 1),
    real_inner_comm _ (EuclideanSpace.single 1 1), inner_single_eq_coord, inner_single_eq_coord]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    planarQuarterTurnOp_apply_zero, planarQuarterTurnOp_apply_one, ContinuousLinearMap.coe_coe]
  ring

private lemma pointwiseDiv_smul_of_diff
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ φ x) (hξ : DifferentiableAt ℝ ξ x) :
    pointwiseDiv (fun y ↦ φ y • ξ y) x = ⟪∇ φ x, ξ x⟫_ℝ + φ x * pointwiseDiv ξ x := by
  have hd : HasFDerivAt (fun y ↦ φ y • ξ y)
      (φ x • fderiv ℝ ξ x + (fderiv ℝ φ x).smulRight (ξ x)) x :=
    hφ.hasFDerivAt.smul hξ.hasFDerivAt
  rw [pointwiseDiv_apply, hd.fderiv, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, inner_gradient_left,
    pointwiseDiv_apply, ContinuousLinearMap.coe_coe, add_comm]

/-- For every twice continuously differentiable scalar potential $p \in C^2(\mathbb{R}^2)$, the
planar curl of its gradient $\nabla p$ vanishes identically. -/
theorem planarCurl_grad_eq_zero {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : ContDiff ℝ 2 p)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (∇ p) x = 0 := by
  have hfp : ContDiff ℝ 1 (fderiv ℝ p) := hp.fderiv_right (m := 1) (by norm_num)
  have hd_fp : HasFDerivAt (fderiv ℝ p) (fderiv ℝ (fderiv ℝ p) x) x :=
    (hfp.differentiable one_ne_zero x).hasFDerivAt
  have hd_grad : HasFDerivAt (∇ p)
      ((toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ p) x)) x :=
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.hasFDerivAt.comp x hd_fp
  have hsymm : IsSymmSndFDerivAt ℝ p x :=
    (hp.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have heval : ∀ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (k : Fin 2),
      ((toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap L) k =
        L (EuclideanSpace.single k 1) := fun L k ↦ by
    change ((toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm L) k = L (EuclideanSpace.single k 1)
    rw [← inner_single_eq_coord, toDual_symm_apply]
  rw [planarCurl_apply, hd_grad.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, heval, heval]
  exact sub_eq_zero.mpr (hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))

/-- If $u$ and $\mathcal{R}$ are differentiable at $x$ and the planetary vector potential satisfies
$\mathrm{curl}\,\mathcal{R}(x) = f(x)$, then the circulation velocity $v = \varepsilon u +
\mathcal{R}$ has total vorticity $\mathrm{curl}\,v(x) = \varepsilon\,\mathrm{curl}\,u(x) + f(x)$. -/
theorem planarCurl_srswCirculationVel (ε : ℝ)
    {u R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hR : DifferentiableAt ℝ R x)
    (hcurlR : planarCurl R x = f x) :
    planarCurl (srswCirculationVel ε u R) x = ε * planarCurl u x + f x := by
  rw [srswCirculationVel_def,
    planarCurl_add_of_diff (u := fun y ↦ ε • u y) (hu.const_smul ε) hR, hcurlR]
  simp only [planarCurl_apply, fderiv_fun_const_smul hu ε, smul_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- **Cartan's planar SALT identity**: for vector fields $\xi, v : \mathbb{R}^2 \to \mathbb{R}^2$
differentiable at $x$, the total SALT circulation operator decomposes into the gradient of the inner
product plus the quarter-turn vorticity cross term:
$(\mathcal{L}_\xi + \mathcal{A}_\xi) v(x) = \nabla \langle \xi, v \rangle(x) +
(\mathrm{curl}\,v(x))\,J(\xi(x))$. -/
theorem saltCirculationOp_eq_grad_inner_add_curl
    {ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hξ : DifferentiableAt ℝ ξ x) (hv : DifferentiableAt ℝ v x) :
    saltCirculationOp ξ v x =
      ∇ (fun y ↦ ⟪ξ y, v y⟫_ℝ) x + planarCurl v x • planarQuarterTurnOp (ξ x) := by
  have hgrad : ∀ k : Fin 2,
      ∇ (fun y ↦ ⟪ξ y, v y⟫_ℝ) x k =
        ⟪ξ x, fderiv ℝ v x (EuclideanSpace.single k 1)⟫_ℝ +
          ⟪fderiv ℝ ξ x (EuclideanSpace.single k 1), v x⟫_ℝ := fun k ↦ by
    rw [gradient_apply_coord]
    exact fderiv_inner_apply ℝ hξ hv (EuclideanSpace.single k 1)
  have hadv : fderiv ℝ v x (ξ x) =
      ξ x 0 • fderiv ℝ v x (EuclideanSpace.single 0 1) +
        ξ x 1 • fderiv ℝ v x (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [euclidean_decompose_two (ξ x)]
    rw [map_add, map_smul, map_smul]
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, saltCirculationOp_apply, saltLieAdvect_apply, hadv,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, saltStretch_apply, hgrad 0,
      planarCurl_apply, planarQuarterTurnOp_apply_zero]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply, conj_trivial]
    ring
  · simp only [Fin.mk_one, Fin.isValue, saltCirculationOp_apply, saltLieAdvect_apply, hadv,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, saltStretch_apply, hgrad 1,
      planarCurl_apply, planarQuarterTurnOp_apply_one]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply, conj_trivial]
    ring

/-- **Planar SALT curl–divergence commutation**: for $C^2$ planar vector fields $\xi, v$, taking the
planar curl of the SALT circulation operator $(\mathcal{L}_\xi + \mathcal{A}_\xi) v$ yields the
conservative vorticity flux divergence $\mathrm{div}((\mathrm{curl}\,v)\,\xi)$. -/
theorem planarCurl_saltCirculationOp
    {ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hξ : ContDiff ℝ 2 ξ) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (saltCirculationOp ξ v) x = pointwiseDiv (fun y ↦ planarCurl v y • ξ y) x := by
  have hξ_diff : Differentiable ℝ ξ := hξ.differentiable (by norm_num)
  have hv_diff : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hcartan : saltCirculationOp ξ v =
      fun y ↦ ∇ (fun z ↦ ⟪ξ z, v z⟫_ℝ) y + planarQuarterTurnOp (planarCurl v y • ξ y) := by
    ext y k; rw [saltCirculationOp_eq_grad_inner_add_curl (hξ_diff y) (hv_diff y), map_smul]
  have hg2 : ContDiff ℝ 2 (fun z ↦ ⟪ξ z, v z⟫_ℝ) := hξ.inner ℝ hv
  have hgrad_diff : DifferentiableAt ℝ (∇ (fun z ↦ ⟪ξ z, v z⟫_ℝ)) x :=
    ((toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
      (hg2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero x
  have hW_diff : DifferentiableAt ℝ (fun y ↦ planarCurl v y • ξ y) x :=
    ((contDiff_planarCurl_of_two hv).differentiable one_ne_zero x).smul (hξ_diff x)
  have hJW_diff : DifferentiableAt ℝ (fun y ↦ planarQuarterTurnOp (planarCurl v y • ξ y)) x :=
    planarQuarterTurnOp.toContinuousLinearMap.differentiableAt.comp x hW_diff
  rw [hcartan, planarCurl_add_of_diff hgrad_diff hJW_diff, planarCurl_grad_eq_zero hg2 x,
    zero_add, planarCurl_planarQuarterTurnOp_comp hW_diff]

/-- **Exact SALT potential vorticity advection**: for $C^2$ planar vector fields $\xi, v$ and a
depth profile $h : \mathbb{R}^2 \to \mathbb{R}$ differentiable at $x$ with $h(x) \ne 0$, the
quotient increment combining the SALT vorticity tendency $\mathrm{curl}((\mathcal{L}_\xi +
\mathcal{A}_\xi) v)$ and continuity mass-flux divergence $\mathrm{div}(h \xi)$ equals the pure
directional advection $\langle \nabla q(x), \xi(x) \rangle$ of potential vorticity
$q = (\mathrm{curl}\,v) / h$. -/
theorem saltPotentialVorticity_advection
    {ξ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hξ : ContDiff ℝ 2 ξ) (hv : ContDiff ℝ 2 v)
    (hh : DifferentiableAt ℝ h x) (hh0 : h x ≠ 0) :
    planarCurl (saltCirculationOp ξ v) x / h x -
        (planarCurl v x / h x ^ 2) * srswContinuityFluxDiv ξ h x =
      ⟪∇ (fun y ↦ planarCurl v y / h y) x, ξ x⟫_ℝ := by
  have hcur : DifferentiableAt ℝ (planarCurl v) x :=
    (contDiff_planarCurl_of_two hv).differentiable one_ne_zero x
  have hξx : DifferentiableAt ℝ ξ x := hξ.differentiable (by norm_num) x
  have hinv : HasFDerivAt (fun y ↦ (h y)⁻¹) (-(h x ^ 2)⁻¹ • fderiv ℝ h x) x :=
    (hasDerivAt_inv hh0).comp_hasFDerivAt x hh.hasFDerivAt
  have hquot := hcur.hasFDerivAt.mul hinv
  have hfn_eq : (planarCurl v * fun y ↦ (h y)⁻¹) = fun y ↦ planarCurl v y / h y := by
    ext y; exact (div_eq_mul_inv _ _).symm
  rw [hfn_eq] at hquot
  rw [planarCurl_saltCirculationOp hξ hv x, srswContinuityFluxDiv_apply,
    pointwiseDiv_smul_of_diff hcur hξx, pointwiseDiv_smul_of_diff hh hξx]
  simp_rw [inner_gradient_left]
  rw [hquot.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

end SaltOperators

/-! ### Geostrophic balance of initial velocity and random forcing fields -/

section GeostrophicForcing

/-- Geostrophic velocity field
$R^v(x) = \bigl(-(g / f)\,\partial_1 R^p(x),\,(g / f)\,\partial_0 R^p(x)\bigr)$ generated from a
scalar pressure-head random field $R^p$ under gravitational acceleration $g$ and Coriolis parameter
$f$. -/
def geostrophicRandomVel (g f : ℝ) (Rp : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(g / f) * fderiv ℝ Rp x (EuclideanSpace.single 1 1),
    (g / f) * fderiv ℝ Rp x (EuclideanSpace.single 0 1)]

theorem geostrophicRandomVel_def (g f : ℝ) (Rp : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    geostrophicRandomVel g f Rp x =
      !₂[-(g / f) * fderiv ℝ Rp x (EuclideanSpace.single 1 1),
        (g / f) * fderiv ℝ Rp x (EuclideanSpace.single 0 1)] := rfl

@[simp, grind =] theorem geostrophicRandomVel_apply_zero (g f : ℝ)
    (Rp : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    geostrophicRandomVel g f Rp x 0 = -(g / f) * fderiv ℝ Rp x (EuclideanSpace.single 1 1) := rfl

@[simp, grind =] theorem geostrophicRandomVel_apply_one (g f : ℝ)
    (Rp : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    geostrophicRandomVel g f Rp x 1 = (g / f) * fderiv ℝ Rp x (EuclideanSpace.single 0 1) := rfl

/-- Exact identification of `geostrophicRandomVel` with $g$ times the planar $f$-plane geostrophic
field `fPlaneGeostrophicField f Rp`. -/
theorem geostrophicRandomVel_eq_smul_fPlaneGeostrophicField (g f : ℝ)
    (Rp : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    geostrophicRandomVel g f Rp x = g • fPlaneGeostrophicField f Rp x := by
  ext k; fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, geostrophicRandomVel_apply_zero, PiLp.smul_apply,
      fPlaneGeostrophicField_apply, planarQuarterTurnOp_apply_zero, smul_eq_mul,
      gradient_apply_coord, div_eq_mul_inv]
    ring
  · simp only [Fin.mk_one, Fin.isValue, geostrophicRandomVel_apply_one, PiLp.smul_apply,
      fPlaneGeostrophicField_apply, planarQuarterTurnOp_apply_one, smul_eq_mul,
      gradient_apply_coord, div_eq_mul_inv]
    ring

/-- Pointwise Coriolis–pressure force balance in scaled gradient form: whenever $f \ne 0$,
$f\,J(R^v(x)) + g\,\nabla R^p(x) = 0$. -/
theorem coriolis_geostrophicRandomVel_add_smul_grad_eq_zero (g : ℝ) {f : ℝ} (hf : f ≠ 0)
    (Rp : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    f • planarQuarterTurnOp (geostrophicRandomVel g f Rp x) + g • ∇ Rp x = 0 := by
  rw [geostrophicRandomVel_eq_smul_fPlaneGeostrophicField, fPlaneGeostrophicField_apply,
    map_smul, map_smul, planarQuarterTurnOp_apply_planarQuarterTurnOp, smul_smul, smul_smul,
    show f * g * f⁻¹ = g by field_simp, smul_neg, neg_add_cancel]

/-- Pointwise Coriolis–pressure force balance for the geopotential $y \mapsto g\,R^p(y)$: whenever
$f \ne 0$ and $R^p$ is differentiable at $x$, $f\,J(R^v(x)) + \nabla(g\,R^p)(x) = 0$. -/
theorem coriolis_geostrophicRandomVel_add_grad_eq_zero (g : ℝ) {f : ℝ} (hf : f ≠ 0)
    {Rp : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hRp : DifferentiableAt ℝ Rp x) :
    f • planarQuarterTurnOp (geostrophicRandomVel g f Rp x) + ∇ (fun y ↦ g * Rp y) x = 0 := by
  have hgrad : ∇ (fun y ↦ g * Rp y) x = g • ∇ Rp x := ext_inner_right ℝ fun w ↦ by
    rw [inner_gradient_left, (hRp.hasFDerivAt.const_mul g).fderiv, smul_apply, smul_eq_mul,
      real_inner_smul_left, inner_gradient_left]
  rw [hgrad]
  exact coriolis_geostrophicRandomVel_add_smul_grad_eq_zero g hf Rp x

/-- Under geostrophic balance ($f \ne 0$, $R^p$ differentiable at $x$), the Coriolis and pressure
gradient terms in `srswMomentumDrift` cancel, reducing the momentum drift to pure advection
$(R^v \cdot \nabla) v$. -/
theorem srswMomentumDrift_geostrophicRandomVel_eq_saltLieAdvect (g : ℝ) {f : ℝ} (hf : f ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {Rp : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hRp : DifferentiableAt ℝ Rp x) :
    srswMomentumDrift (geostrophicRandomVel g f Rp) v (fun _ ↦ f) (fun y ↦ g * Rp y) x =
      saltLieAdvect (geostrophicRandomVel g f Rp) v x := by
  rw [srswMomentumDrift_apply, add_assoc,
    coriolis_geostrophicRandomVel_add_grad_eq_zero g hf hRp, add_zero]

/-- Depth-independent barotropic embedding of `geostrophicRandomVel` into
`IsInGeostrophicBalanceOn` on $\Omega_h \times [a, b]$ whenever $f \ne 0$ and $R^p$ is
differentiable on an open horizontal domain $\Omega_h$. -/
theorem isInGeostrophicBalanceOn_geostrophicRandomVel (g : ℝ) {f : ℝ} (hf : f ≠ 0)
    {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ωₕ) (a b : ℝ)
    {Rp : EuclideanSpace ℝ (Fin 2) → ℝ} (hRp : DifferentiableOn ℝ Rp Ωₕ) :
    IsInGeostrophicBalanceOn f planarQuarterTurnOp Ωₕ a b
      (fun x _ ↦ geostrophicRandomVel g f Rp x) (fun x _ ↦ g * Rp x) := by
  rw [isInGeostrophicBalanceOn_iff]
  exact ⟨fun _ _ ↦ hRp.const_mul g, fun x hx _ _ ↦
    coriolis_geostrophicRandomVel_add_grad_eq_zero g hf (hRp.differentiableAt (hΩ.mem_nhds hx))⟩

/-- Geostrophic random velocity is pointwise orthogonal to the pressure-gradient direction
$\nabla R^p(x)$. -/
theorem inner_geostrophicRandomVel_grad_eq_zero (g f : ℝ)
    (Rp : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪geostrophicRandomVel g f Rp x, ∇ Rp x⟫_ℝ = 0 := by
  rw [geostrophicRandomVel_eq_smul_fPlaneGeostrophicField, fPlaneGeostrophicField_apply,
    real_inner_smul_left, real_inner_smul_left,
    isSkewSymmetric_planarQuarterTurnOp.inner_self_eq_zero, mul_zero, mul_zero]

/-- Geostrophic random velocity is pointwise orthogonal to its Coriolis force $f\,J(R^v(x))$. -/
theorem inner_geostrophicRandomVel_coriolis_eq_zero (g f : ℝ)
    (Rp : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪geostrophicRandomVel g f Rp x,
      f • planarQuarterTurnOp (geostrophicRandomVel g f Rp x)⟫_ℝ = 0 := by
  rw [real_inner_smul_right, isSkewSymmetric_planarQuarterTurnOp.inner_self_right_eq_zero, mul_zero]

/-- **Exact $f$-plane solenoidality of geostrophic random forcing**: for every
$R^p \in C^2(\mathbb{R}^2)$, `geostrophicRandomVel g f Rp` has identically zero horizontal
divergence on $\mathbb{R}^2$. -/
theorem pointwiseDiv_geostrophicRandomVel_eq_zero (g f : ℝ)
    {Rp : EuclideanSpace ℝ (Fin 2) → ℝ} (hRp : ContDiff ℝ 2 Rp) (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseDiv (geostrophicRandomVel g f Rp) x = 0 := by
  have hfn : geostrophicRandomVel g f Rp = fun y ↦ g • fPlaneGeostrophicField f Rp y :=
    funext (geostrophicRandomVel_eq_smul_fPlaneGeostrophicField g f Rp)
  have hdiff_on :=
    (isClassicalDivergenceFreeOn_fPlaneGeostrophicField f hRp univ).differentiableOn
  have hdiff : DifferentiableAt ℝ (fPlaneGeostrophicField f Rp) x :=
    hdiff_on.differentiableAt Filter.univ_mem
  have hgrad0 : ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ g) x = 0 := by simp [gradient]
  rw [hfn, pointwiseDiv_smul_of_diff (differentiableAt_const g) hdiff,
    pointwiseDiv_fPlaneGeostrophicField_eq_zero f hRp x, hgrad0, inner_zero_left, mul_zero,
    add_zero]

/-- **Midlatitude $\beta$-plane planetary vorticity balance** for the $g$-scaled geostrophic
forcing field $y \mapsto g \cdot u_\beta[R^p](y)$: when $R^p \in C^2(\mathbb{R}^2)$ and
$f_\beta(x) \ne 0$, $f_\beta(x)\,\mathrm{div}(g\,u_\beta[R^p])(x) + \beta\,(g\,u_\beta[R^p](x))_1
= 0$. -/
theorem betaPlaneParam_mul_pointwiseDiv_smul_betaPlaneGeostrophicField (g f₀ β : ℝ)
    {Rp : EuclideanSpace ℝ (Fin 2) → ℝ} (hRp : ContDiff ℝ 2 Rp)
    {x : EuclideanSpace ℝ (Fin 2)} (hfx : betaPlaneParam f₀ β x ≠ 0) :
    betaPlaneParam f₀ β x * pointwiseDiv (fun y ↦ g • betaPlaneGeostrophicField f₀ β Rp y) x +
      β * (g • betaPlaneGeostrophicField f₀ β Rp x) 1 = 0 := by
  have hgrad_diff : DifferentiableAt ℝ (∇ Rp) x :=
    ((toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
      (hRp.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero x
  have hu_diff : DifferentiableAt ℝ (betaPlaneGeostrophicField f₀ β Rp) x :=
    (((contDiff_betaPlaneParam f₀ β).differentiable (by simp) x).inv hfx).smul
      (planarQuarterTurnOp.toContinuousLinearMap.differentiableAt.comp x hgrad_diff)
  have hgrad0 : ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ g) x = 0 := by simp [gradient]
  rw [pointwiseDiv_smul_of_diff (differentiableAt_const g) hu_diff, hgrad0, inner_zero_left,
    zero_add, PiLp.smul_apply, smul_eq_mul]
  calc betaPlaneParam f₀ β x * (g * pointwiseDiv (betaPlaneGeostrophicField f₀ β Rp) x) +
        β * (g * betaPlaneGeostrophicField f₀ β Rp x 1)
      = g * (betaPlaneParam f₀ β x * pointwiseDiv (betaPlaneGeostrophicField f₀ β Rp) x +
          β * betaPlaneGeostrophicField f₀ β Rp x 1) := by ring
    _ = 0 := by rw [betaPlaneParam_mul_pointwiseDiv_add_beta_mul_eq_zero f₀ β hRp hfx, mul_zero]

end GeostrophicForcing

/-! ### Two-dimensional spectral random field generator and inverse-Fourier covariance -/

section SpectralRandomField

/-- Discrete wave-number vector
$\mu_{jk} = \bigl(\frac{2\pi j}{n\,\Delta x},\,\frac{2\pi k}{m\,\Delta y}\bigr)$ on an $(n, m)$
spatial grid with mesh spacings $(\Delta x, \Delta y)$. -/
def spectralWaveVec (n m : ℕ) (Δx Δy : ℝ) (jk : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * Real.pi * (jk.1 : ℝ) / ((n : ℝ) * Δx), 2 * Real.pi * (jk.2 : ℝ) / ((m : ℝ) * Δy)]

theorem spectralWaveVec_def (n m : ℕ) (Δx Δy : ℝ) (jk : ℤ × ℤ) :
    spectralWaveVec n m Δx Δy jk =
      !₂[2 * Real.pi * (jk.1 : ℝ) / ((n : ℝ) * Δx),
        2 * Real.pi * (jk.2 : ℝ) / ((m : ℝ) * Δy)] := rfl

@[simp, grind =] theorem spectralWaveVec_apply_zero (n m : ℕ) (Δx Δy : ℝ) (jk : ℤ × ℤ) :
    spectralWaveVec n m Δx Δy jk 0 = 2 * Real.pi * (jk.1 : ℝ) / ((n : ℝ) * Δx) := rfl

@[simp, grind =] theorem spectralWaveVec_apply_one (n m : ℕ) (Δx Δy : ℝ) (jk : ℤ × ℤ) :
    spectralWaveVec n m Δx Δy jk 1 = 2 * Real.pi * (jk.2 : ℝ) / ((m : ℝ) * Δy) := rfl

/-- Discrete wave-number cell area
$\Delta\mu = \Delta\mu_j\,\Delta\mu_k = \frac{(2\pi)^2}{n\,m\,\Delta x\,\Delta y}$. -/
def spectralWaveVolume (n m : ℕ) (Δx Δy : ℝ) : ℝ :=
  (2 * Real.pi) ^ 2 / ((n : ℝ) * (m : ℝ) * Δx * Δy)

theorem spectralWaveVolume_def (n m : ℕ) (Δx Δy : ℝ) :
    spectralWaveVolume n m Δx Δy = (2 * Real.pi) ^ 2 / ((n : ℝ) * (m : ℝ) * Δx * Δy) := rfl

@[simp, grind =] theorem spectralWaveVolume_apply (n m : ℕ) (Δx Δy : ℝ) :
    spectralWaveVolume n m Δx Δy = (2 * Real.pi) ^ 2 / ((n : ℝ) * (m : ℝ) * Δx * Δy) := rfl

/-- Strict positivity of `spectralWaveVolume` for positive grid dimensions and mesh spacings. -/
theorem spectralWaveVolume_pos {n m : ℕ} {Δx Δy : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    0 < spectralWaveVolume n m Δx Δy := by
  rw [spectralWaveVolume_def]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  positivity

/-- Isotropic Gaussian spectral variance density
$Q(\mu) = C^2 \exp(-2\|\mu\|^2 / \sigma^2)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def spectralGaussianDensity (C σ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  C ^ 2 * Real.exp (-2 * ‖μ‖ ^ 2 / σ ^ 2)

theorem spectralGaussianDensity_def (C σ : ℝ) :
    spectralGaussianDensity C σ = fun μ ↦ C ^ 2 * Real.exp (-2 * ‖μ‖ ^ 2 / σ ^ 2) := rfl

@[simp, grind =] theorem spectralGaussianDensity_apply (C σ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    spectralGaussianDensity C σ μ = C ^ 2 * Real.exp (-2 * ‖μ‖ ^ 2 / σ ^ 2) := rfl

/-- Complex spectral Fourier amplitude
$\hat{R}(\mu) = (C / \sqrt{\Delta\mu})\,\exp(-\|\mu\|^2 / \sigma^2 + 2\pi i \varphi)$ with random
phase shift $\varphi \in \mathbb{R}$. -/
def spectralFourierCoeff (C σ Δμ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) : ℂ :=
  ((C / Real.sqrt Δμ : ℝ) : ℂ) *
    Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ) + 2 * Real.pi * Complex.I * (φ : ℂ))

theorem spectralFourierCoeff_def (C σ Δμ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    spectralFourierCoeff C σ Δμ μ = fun (φ : ℝ) ↦
      ((C / Real.sqrt Δμ : ℝ) : ℂ) *
        Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ) + 2 * Real.pi * Complex.I * (φ : ℂ)) := rfl

@[simp, grind =] theorem spectralFourierCoeff_apply (C σ Δμ : ℝ) (μ : EuclideanSpace ℝ (Fin 2))
    (φ : ℝ) :
    spectralFourierCoeff C σ Δμ μ φ =
      ((C / Real.sqrt Δμ : ℝ) : ℂ) *
        Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ) + 2 * Real.pi * Complex.I * (φ : ℂ)) := rfl

/-- Discrete Fourier–Stieltjes spectral increment $\Delta Y(\mu) = \hat{R}(\mu)\,\Delta\mu$. -/
def spectralFourierIncrement (C σ Δμ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) : ℂ :=
  spectralFourierCoeff C σ Δμ μ φ * (Δμ : ℂ)

theorem spectralFourierIncrement_def (C σ Δμ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    spectralFourierIncrement C σ Δμ μ = fun φ ↦ spectralFourierCoeff C σ Δμ μ φ * (Δμ : ℂ) := rfl

@[simp, grind =] theorem spectralFourierIncrement_apply (C σ Δμ : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    spectralFourierIncrement C σ Δμ μ φ = spectralFourierCoeff C σ Δμ μ φ * (Δμ : ℂ) := rfl

/-- Two-dimensional spectral random field
$R(x) = \sum_{(j, k) \in G} \Delta Y(\mu_{jk})\,\exp(i \langle \mu_{jk}, x \rangle)$ over a finite
wave-number index set $G \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def spectralRandomField (G : Finset (ℤ × ℤ)) (n m : ℕ) (Δx Δy C σ : ℝ)
    (φ : (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ jk ∈ G,
    spectralFourierIncrement C σ (spectralWaveVolume n m Δx Δy)
      (spectralWaveVec n m Δx Δy jk) (φ jk) *
    Complex.exp (Complex.I * (⟪spectralWaveVec n m Δx Δy jk, x⟫_ℝ : ℂ))

theorem spectralRandomField_def (G : Finset (ℤ × ℤ)) (n m : ℕ) (Δx Δy C σ : ℝ)
    (φ : (ℤ × ℤ) → ℝ) :
    spectralRandomField G n m Δx Δy C σ φ = fun x ↦
      ∑ jk ∈ G,
        spectralFourierIncrement C σ (spectralWaveVolume n m Δx Δy)
          (spectralWaveVec n m Δx Δy jk) (φ jk) *
        Complex.exp (Complex.I * (⟪spectralWaveVec n m Δx Δy jk, x⟫_ℝ : ℂ)) := rfl

@[simp, grind =] theorem spectralRandomField_apply (G : Finset (ℤ × ℤ)) (n m : ℕ) (Δx Δy C σ : ℝ)
    (φ : (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spectralRandomField G n m Δx Δy C σ φ x =
      ∑ jk ∈ G,
        spectralFourierIncrement C σ (spectralWaveVolume n m Δx Δy)
          (spectralWaveVec n m Δx Δy jk) (φ jk) *
        Complex.exp (Complex.I * (⟪spectralWaveVec n m Δx Δy jk, x⟫_ℝ : ℂ)) := rfl

private lemma spectralFourierIncrement_factor (C σ Δμ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    spectralFourierIncrement C σ Δμ μ φ =
      (((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) * Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ)) := by
  rw [spectralFourierIncrement_apply, spectralFourierCoeff_apply, Complex.exp_add]; push_cast; ring

private lemma continuous_spectralFourierIncrement (C σ Δμ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (spectralFourierIncrement C σ Δμ μ) := by
  rw [funext (spectralFourierIncrement_factor C σ Δμ μ)]
  exact continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma norm_exp_two_pi_I_mul_real (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have hr : 2 * ↑Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hr, Complex.norm_exp_ofReal_mul_I]

private lemma norm_spectralFourierIncrement
    (C σ Δμ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ‖spectralFourierIncrement C σ Δμ μ r‖ =
      ‖((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) * Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ))‖ := by
  rw [spectralFourierIncrement_factor, norm_mul, norm_exp_two_pi_I_mul_real, mul_one]

private lemma integrable_spectralFourierIncrement
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (C σ Δμ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) {ψ : Ω → ℝ} (hψ : Measurable ψ) :
    Integrable (fun ω ↦ spectralFourierIncrement C σ Δμ μ (ψ ω)) P := by
  have hmeas : Measurable (fun ω ↦ spectralFourierIncrement C σ Δμ μ (ψ ω)) :=
    (continuous_spectralFourierIncrement C σ Δμ μ).measurable.comp hψ
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ‖((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) * Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ))‖
    (Filter.Eventually.of_forall fun ω ↦ le_of_eq (norm_spectralFourierIncrement C σ Δμ μ (ψ ω)))

/-- When the wave-number cell area $\Delta\mu$ is strictly positive, the $(1 / \sqrt{\Delta\mu})
\cdot \Delta\mu$ prefactor simplifies to $C \sqrt{\Delta\mu}$ across the spectral sum. -/
theorem spectralRandomField_eq_sqrt_sum (G : Finset (ℤ × ℤ)) (n m : ℕ) (Δx Δy C σ : ℝ)
    (φ : (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hΔμ : 0 < spectralWaveVolume n m Δx Δy) :
    spectralRandomField G n m Δx Δy C σ φ x =
      ((C * Real.sqrt (spectralWaveVolume n m Δx Δy) : ℝ) : ℂ) *
        ∑ jk ∈ G,
          Complex.exp ((-‖spectralWaveVec n m Δx Δy jk‖ ^ 2 / σ ^ 2 : ℝ) +
            2 * Real.pi * Complex.I * (φ jk : ℂ)) *
          Complex.exp (Complex.I * (⟪spectralWaveVec n m Δx Δy jk, x⟫_ℝ : ℂ)) := by
  set Δμ := spectralWaveVolume n m Δx Δy
  have hsqrt_ne : Real.sqrt Δμ ≠ 0 := (Real.sqrt_pos.mpr hΔμ).ne'
  have hdiv : C / Real.sqrt Δμ * Δμ = C * Real.sqrt Δμ := by
    calc C / Real.sqrt Δμ * Δμ
        = C / Real.sqrt Δμ * (Real.sqrt Δμ * Real.sqrt Δμ) := by rw [Real.mul_self_sqrt hΔμ.le]
      _ = C * Real.sqrt Δμ := by field_simp
  have hcast : ((C / Real.sqrt Δμ : ℝ) : ℂ) * (Δμ : ℂ) = ((C * Real.sqrt Δμ : ℝ) : ℂ) := by
    exact_mod_cast hdiv
  rw [spectralRandomField_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jk _ ↦ ?_
  rw [spectralFourierIncrement_apply, spectralFourierCoeff_apply]
  calc (((C / Real.sqrt Δμ : ℝ) : ℂ) *
          Complex.exp ((-‖spectralWaveVec n m Δx Δy jk‖ ^ 2 / σ ^ 2 : ℝ) +
            2 * ↑Real.pi * Complex.I * (φ jk : ℂ)) * (Δμ : ℂ)) *
        Complex.exp (Complex.I * (⟪spectralWaveVec n m Δx Δy jk, x⟫_ℝ : ℂ))
      = (((C / Real.sqrt Δμ : ℝ) : ℂ) * (Δμ : ℂ)) *
          (Complex.exp ((-‖spectralWaveVec n m Δx Δy jk‖ ^ 2 / σ ^ 2 : ℝ) +
              2 * ↑Real.pi * Complex.I * (φ jk : ℂ)) *
            Complex.exp (Complex.I * (⟪spectralWaveVec n m Δx Δy jk, x⟫_ℝ : ℂ))) := by ring
    _ = ((C * Real.sqrt Δμ : ℝ) : ℂ) *
          (Complex.exp ((-‖spectralWaveVec n m Δx Δy jk‖ ^ 2 / σ ^ 2 : ℝ) +
              2 * ↑Real.pi * Complex.I * (φ jk : ℂ)) *
            Complex.exp (Complex.I * (⟪spectralWaveVec n m Δx Δy jk, x⟫_ℝ : ℂ))) := by rw [hcast]

/-- **Grid periodicity of `spectralRandomField`**: for positive grid counts $0 < n, 0 < m$ and
nonzero mesh spacings $\Delta x \ne 0, \Delta y \ne 0$, translating $x_0$ by $n\,\Delta x$ or
$x_1$ by $m\,\Delta y$ leaves `spectralRandomField` invariant. -/
theorem spectralRandomField_grid_periodic (G : Finset (ℤ × ℤ)) {n m : ℕ} {Δx Δy : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (C σ : ℝ) (φ : (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spectralRandomField G n m Δx Δy C σ φ
        (x + ((n : ℝ) * Δx) • EuclideanSpace.single 0 1) =
      spectralRandomField G n m Δx Δy C σ φ x ∧
    spectralRandomField G n m Δx Δy C σ φ
        (x + ((m : ℝ) * Δy) • EuclideanSpace.single 1 1) =
      spectralRandomField G n m Δx Δy C σ φ x := by
  have hn_ne : (n : ℝ) * Δx ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hΔx
  have hm_ne : (m : ℝ) * Δy ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hΔy
  have hexp_int : ∀ (θ : ℝ) (z : ℤ),
      Complex.exp (Complex.I * ((θ + 2 * Real.pi * (z : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := fun θ z ↦ by
    have hsplit : Complex.I * ((θ + 2 * Real.pi * (z : ℝ) : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + (z : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨?_, ?_⟩
  · simp only [spectralRandomField_apply]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    have hin : ⟪spectralWaveVec n m Δx Δy jk,
        x + ((n : ℝ) * Δx) • EuclideanSpace.single 0 1⟫_ℝ =
        ⟪spectralWaveVec n m Δx Δy jk, x⟫_ℝ + 2 * Real.pi * (jk.1 : ℝ) := by
      rw [inner_add_right, real_inner_smul_right, inner_single_eq_coord,
        spectralWaveVec_apply_zero, mul_div_cancel₀ _ hn_ne]
    rw [hin, hexp_int]
  · simp only [spectralRandomField_apply]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    have hin : ⟪spectralWaveVec n m Δx Δy jk,
        x + ((m : ℝ) * Δy) • EuclideanSpace.single 1 1⟫_ℝ =
        ⟪spectralWaveVec n m Δx Δy jk, x⟫_ℝ + 2 * Real.pi * (jk.2 : ℝ) := by
      rw [inner_add_right, real_inner_smul_right, inner_single_eq_coord,
        spectralWaveVec_apply_one, mul_div_cancel₀ _ hm_ne]
    rw [hin, hexp_int]

/-- Full-period cancellation of a uniform phase factor on $[0, 1]$:
$\int_{[0, 1]} \exp(2\pi i u)\,du = 0$. -/
theorem integral_unitInterval_exp_two_pi_I :
    ∫ u in Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) = 0 := by
  let c : ℂ := 2 * ↑Real.pi * Complex.I
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  change ∫ u in (0 : ℝ)..1, Complex.exp (c * (u : ℂ)) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ ↦ Complex.exp (c * (r : ℂ)) / c)
    (fun u _ ↦ (((hasDerivAt_id (u : ℂ)).const_mul c).comp_ofReal.cexp.div_const c).congr_deriv
      (by rw [id, mul_one, mul_div_cancel_right₀ _ hc]))
    (hcont.intervalIntegrable 0 1)]
  simp [c, Complex.exp_two_pi_mul_I]

/-- Uniform probability measure on $[0, 1]$ given by restricting Lebesgue measure to `Icc 0 1`. -/
def unitIntervalMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl

/-- `unitIntervalMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]

/-- Product probability measure on `G → ℝ` modeling independent uniform phases in $[0, 1]$ across
all active wave numbers in a finite grid set $G \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def uniformPhaseMeasure (G : Finset (ℤ × ℤ)) : Measure (G → ℝ) :=
  Measure.pi fun _ : G ↦ unitIntervalMeasure

theorem uniformPhaseMeasure_def (G : Finset (ℤ × ℤ)) :
    uniformPhaseMeasure G = Measure.pi fun _ : G ↦ unitIntervalMeasure := rfl

/-- `uniformPhaseMeasure G` is a probability measure on `G → ℝ`. -/
instance instIsProbabilityMeasureUniformPhaseMeasure (G : Finset (ℤ × ℤ)) :
    IsProbabilityMeasure (uniformPhaseMeasure G) := by
  rw [uniformPhaseMeasure_def]; infer_instance

/-- Coordinate phase observable $\varphi_{jk}(\omega)$ on `G → ℝ`, returning $\omega(j, k)$ for
$(j, k) \in G$ and $0$ outside $G$. -/
def uniformPhaseCoord (G : Finset (ℤ × ℤ)) (jk : ℤ × ℤ) (ω : G → ℝ) : ℝ :=
  if h : jk ∈ G then ω ⟨jk, h⟩ else 0

theorem uniformPhaseCoord_def (G : Finset (ℤ × ℤ)) (jk : ℤ × ℤ) (ω : G → ℝ) :
    uniformPhaseCoord G jk ω = if h : jk ∈ G then ω ⟨jk, h⟩ else 0 := rfl

@[simp, grind =] theorem uniformPhaseCoord_apply_of_mem {G : Finset (ℤ × ℤ)} {jk : ℤ × ℤ}
    (h : jk ∈ G) (ω : G → ℝ) :
    uniformPhaseCoord G jk ω = ω ⟨jk, h⟩ := by simp [uniformPhaseCoord_def, h]

@[simp, grind =] theorem uniformPhaseCoord_apply_of_notMem {G : Finset (ℤ × ℤ)} {jk : ℤ × ℤ}
    (h : jk ∉ G) (ω : G → ℝ) :
    uniformPhaseCoord G jk ω = 0 := by simp [uniformPhaseCoord_def, h]

/-- Measurability of the coordinate phase observable `uniformPhaseCoord G jk`. -/
theorem measurable_uniformPhaseCoord (G : Finset (ℤ × ℤ)) (jk : ℤ × ℤ) :
    Measurable (uniformPhaseCoord G jk) := by
  by_cases h : jk ∈ G
  · rw [show uniformPhaseCoord G jk = fun ω : G → ℝ ↦ ω ⟨jk, h⟩ from
      funext (uniformPhaseCoord_apply_of_mem h)]
    exact measurable_pi_apply (⟨jk, h⟩ : G)
  · rw [show uniformPhaseCoord G jk = fun _ : G → ℝ ↦ (0 : ℝ) from
      funext (uniformPhaseCoord_apply_of_notMem h)]
    exact measurable_const

/-- Zero mean of the complex phase factor $\exp(2\pi i \varphi_{jk})$ under `uniformPhaseMeasure G`
for every active wave number $(j, k) \in G$. -/
theorem integral_uniformPhaseMeasure_exp_eq_zero {G : Finset (ℤ × ℤ)} {jk : ℤ × ℤ} (hjk : jk ∈ G) :
    ∫ ω, Complex.exp (2 * Real.pi * Complex.I * (uniformPhaseCoord G jk ω : ℂ))
      ∂(uniformPhaseMeasure G) = 0 := by
  have hmp : MeasurePreserving (fun ω : G → ℝ ↦ ω ⟨jk, hjk⟩)
      (uniformPhaseMeasure G) unitIntervalMeasure := by
    rw [uniformPhaseMeasure_def]
    exact measurePreserving_eval (fun _ : G ↦ unitIntervalMeasure) ⟨jk, hjk⟩
  let g : ℝ → ℂ := fun u ↦ Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))
  have hg : Continuous g :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  simp only [uniformPhaseCoord_apply_of_mem hjk]
  change ∫ ω, g (ω ⟨jk, hjk⟩) ∂(uniformPhaseMeasure G) = 0
  rw [← integral_map (φ := fun ω : G → ℝ ↦ ω ⟨jk, hjk⟩)
      (measurable_pi_apply (⟨jk, hjk⟩ : G)).aemeasurable hg.aestronglyMeasurable,
    hmp.map_eq, unitIntervalMeasure_def, integral_unitInterval_exp_two_pi_I]

/-- Pairwise stochastic independence of `uniformPhaseCoord G jk₁` and `uniformPhaseCoord G jk₂`
under `uniformPhaseMeasure G` for distinct wave numbers $(j_1, k_1) \ne (j_2, k_2)$ in $G$. -/
theorem indepFun_uniformPhaseCoord_of_ne {G : Finset (ℤ × ℤ)} {jk₁ jk₂ : ℤ × ℤ}
    (h₁ : jk₁ ∈ G) (h₂ : jk₂ ∈ G) (hne : jk₁ ≠ jk₂) :
    IndepFun (uniformPhaseCoord G jk₁) (uniformPhaseCoord G jk₂) (uniformPhaseMeasure G) := by
  have hi_ne : (⟨jk₁, h₁⟩ : G) ≠ ⟨jk₂, h₂⟩ := fun heq ↦ hne (congr_arg Subtype.val heq)
  rw [show uniformPhaseCoord G jk₁ = fun ω : G → ℝ ↦ ω ⟨jk₁, h₁⟩ from
      funext (uniformPhaseCoord_apply_of_mem h₁),
    show uniformPhaseCoord G jk₂ = fun ω : G → ℝ ↦ ω ⟨jk₂, h₂⟩ from
      funext (uniformPhaseCoord_apply_of_mem h₂), uniformPhaseMeasure_def]
  exact (iIndepFun_pi (μ := fun _ : G ↦ unitIntervalMeasure) (X := fun _ : G ↦ id)
    (fun _ ↦ aemeasurable_id)).indepFun hi_ne

/-- **Zero mean of spectral Fourier increments**: whenever $\mathbb{E}[\exp(2\pi i \varphi_{jk})] =
0$, the increment $\Delta Y(\mu_{jk})$ has expectation zero. -/
theorem integral_spectralFourierIncrement_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Finset (ℤ × ℤ)} (C σ Δμ : ℝ) (μ : EuclideanSpace ℝ (Fin 2))
    {φ : (ℤ × ℤ) → Ω → ℝ}
    (hmean : ∀ jk ∈ G, ∫ ω, Complex.exp (2 * Real.pi * Complex.I * (φ jk ω : ℂ)) ∂P = 0)
    {jk : ℤ × ℤ} (hjk : jk ∈ G) :
    ∫ ω, spectralFourierIncrement C σ Δμ μ (φ jk ω) ∂P = 0 := by
  simp_rw [spectralFourierIncrement_factor]
  rw [integral_const_mul, hmean jk hjk, mul_zero]

/-- **Zero mean of `spectralRandomField`** on any probability space with measurable zero-mean
phase factors on $G$. -/
theorem integral_spectralRandomField_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : Finset (ℤ × ℤ)) (n m : ℕ) (Δx Δy C σ : ℝ)
    {φ : (ℤ × ℤ) → Ω → ℝ}
    (hφ : ∀ jk ∈ G, Measurable (φ jk))
    (hmean : ∀ jk ∈ G, ∫ ω, Complex.exp (2 * Real.pi * Complex.I * (φ jk ω : ℂ)) ∂P = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, spectralRandomField G n m Δx Δy C σ (fun jk ↦ φ jk ω) x ∂P = 0 := by
  simp only [spectralRandomField_apply]
  rw [integral_finsetSum G fun jk hjk ↦
    (integrable_spectralFourierIncrement C σ _ _ (hφ jk hjk)).mul_const _]
  refine Finset.sum_eq_zero fun jk hjk ↦ ?_
  rw [integral_mul_const, integral_spectralFourierIncrement_eq_zero C σ _ _ hmean hjk, zero_mul]

/-- **Orthogonality of distinct wave-number increments**: for distinct $(j_1, k_1) \ne (j_2, k_2)$
in $G$ with independent measurable zero-mean phases,
$\mathbb{E}[\Delta Y(\mu_1)\,\overline{\Delta Y(\mu_2)}] = 0$. -/
theorem integral_spectralFourierIncrement_mul_conj_of_ne
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Finset (ℤ × ℤ)} (C σ Δμ : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ (Fin 2))
    {φ : (ℤ × ℤ) → Ω → ℝ}
    (hφ : ∀ jk ∈ G, Measurable (φ jk))
    (hmean : ∀ jk ∈ G, ∫ ω, Complex.exp (2 * Real.pi * Complex.I * (φ jk ω : ℂ)) ∂P = 0)
    (hindep : ∀ jk₁ ∈ G, ∀ jk₂ ∈ G, jk₁ ≠ jk₂ → IndepFun (φ jk₁) (φ jk₂) P)
    {jk₁ jk₂ : ℤ × ℤ} (hjk₁ : jk₁ ∈ G) (hjk₂ : jk₂ ∈ G) (hne : jk₁ ≠ jk₂) :
    ∫ ω, spectralFourierIncrement C σ Δμ μ₁ (φ jk₁ ω) *
        star (spectralFourierIncrement C σ Δμ μ₂ (φ jk₂ ω)) ∂P = 0 := by
  let f₁ : ℝ → ℂ := spectralFourierIncrement C σ Δμ μ₁
  let f₂ : ℝ → ℂ := fun r ↦ star (spectralFourierIncrement C σ Δμ μ₂ r)
  have hf₁ : Continuous f₁ := continuous_spectralFourierIncrement C σ Δμ μ₁
  have hf₂ : Continuous f₂ := continuous_star.comp (continuous_spectralFourierIncrement C σ Δμ μ₂)
  change ∫ ω, f₁ (φ jk₁ ω) * f₂ (φ jk₂ ω) ∂P = 0
  rw [(hindep jk₁ hjk₁ jk₂ hjk₂ hne).integral_fun_comp_mul_comp
    (hφ jk₁ hjk₁).aemeasurable (hφ jk₂ hjk₂).aemeasurable
    hf₁.aestronglyMeasurable hf₂.aestronglyMeasurable]
  dsimp only [f₁]
  rw [integral_spectralFourierIncrement_eq_zero C σ Δμ μ₁ hmean hjk₁, zero_mul]

private lemma spectralFourierIncrement_mul_conj_self_eq
    (C σ : ℝ) {Δμ : ℝ} (hΔμ : 0 < Δμ) (μ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    spectralFourierIncrement C σ Δμ μ r * star (spectralFourierIncrement C σ Δμ μ r) =
      ((spectralGaussianDensity C σ μ * Δμ : ℝ) : ℂ) := by
  have hdiv : C / Real.sqrt Δμ * Δμ = C * Real.sqrt Δμ := by
    calc C / Real.sqrt Δμ * Δμ
        = C / Real.sqrt Δμ * (Real.sqrt Δμ * Real.sqrt Δμ) := by rw [Real.mul_self_sqrt hΔμ.le]
      _ = C * Real.sqrt Δμ := by
            have hne : Real.sqrt Δμ ≠ 0 := (Real.sqrt_pos.mpr hΔμ).ne'
            field_simp
  have hsq : (C / Real.sqrt Δμ * Δμ) ^ 2 = C ^ 2 * Δμ := by
    rw [hdiv, mul_pow, Real.sq_sqrt hΔμ.le]
  rw [spectralFourierIncrement_factor, star_mul']
  have hstar_phase :
      Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ)) *
        star (Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ))) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_two_pi_I_mul_real]
    simp
  have hstar_amp :
      star (((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) * Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ))) =
        ((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) * Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ)) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, RCLike.star_def, Complex.conj_ofReal]
  calc (((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) * Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ))) *
        (star (((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) * Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ))) *
          star (Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ))))
      = (((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) * Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ))) *
          star (((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) * Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ))) *
          (Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ)) *
            star (Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ)))) := by ring
    _ = ((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) ^ 2 *
          (Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ)) * Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ))) := by
        rw [hstar_phase, mul_one, hstar_amp]; ring
    _ = ((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) ^ 2 *
          Complex.exp ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ) + (-‖μ‖ ^ 2 / σ ^ 2 : ℝ)) := by
        rw [← Complex.exp_add]
    _ = ((spectralGaussianDensity C σ μ * Δμ : ℝ) : ℂ) := by
        have hexp : ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ) : ℂ) + ((-‖μ‖ ^ 2 / σ ^ 2 : ℝ) : ℂ) =
            ((-2 * ‖μ‖ ^ 2 / σ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_pow, hsq, spectralGaussianDensity_apply]
        push_cast; ring

/-- **Diagonal second moment of spectral Fourier increments**: on any probability space, for
$\Delta\mu > 0$, $\mathbb{E}[\Delta Y(\mu)\,\overline{\Delta Y(\mu)}] = Q(\mu)\,\Delta\mu$. -/
theorem integral_spectralFourierIncrement_mul_conj_self
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (C σ : ℝ) {Δμ : ℝ} (hΔμ : 0 < Δμ) (μ : EuclideanSpace ℝ (Fin 2))
    (φ : (ℤ × ℤ) → Ω → ℝ) (jk : ℤ × ℤ) :
    ∫ ω, spectralFourierIncrement C σ Δμ μ (φ jk ω) *
        star (spectralFourierIncrement C σ Δμ μ (φ jk ω)) ∂P =
      ((spectralGaussianDensity C σ μ * Δμ : ℝ) : ℂ) := by
  simp_rw [spectralFourierIncrement_mul_conj_self_eq C σ hΔμ μ]; simp

/-- **Inverse-Fourier spatial covariance identity** for the two-dimensional spectral random field:
under measurable, zero-mean, pairwise independent random phases on $G$ and positive wave-number
cell volume $\Delta\mu > 0$, the two-point covariance $\mathbb{E}[R(x)\,\overline{R(x')}]$ equals
the discrete inverse Fourier transform
$\sum_{(j,k) \in G} \exp(i \langle \mu_{jk}, x - x' \rangle)\,Q(\mu_{jk})\,\Delta\mu$. -/
theorem covariance_spectralRandomField_eq_invFourierSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Finset (ℤ × ℤ)} {n m : ℕ} {Δx Δy : ℝ} (C σ : ℝ)
    {φ : (ℤ × ℤ) → Ω → ℝ}
    (hφ : ∀ jk ∈ G, Measurable (φ jk))
    (hmean : ∀ jk ∈ G, ∫ ω, Complex.exp (2 * Real.pi * Complex.I * (φ jk ω : ℂ)) ∂P = 0)
    (hindep : ∀ jk₁ ∈ G, ∀ jk₂ ∈ G, jk₁ ≠ jk₂ → IndepFun (φ jk₁) (φ jk₂) P)
    (hΔμ : 0 < spectralWaveVolume n m Δx Δy)
    (x x' : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, spectralRandomField G n m Δx Δy C σ (fun jk ↦ φ jk ω) x *
        star (spectralRandomField G n m Δx Δy C σ (fun jk ↦ φ jk ω) x') ∂P =
      ∑ jk ∈ G,
        Complex.exp (Complex.I * (⟪spectralWaveVec n m Δx Δy jk, x - x'⟫_ℝ : ℂ)) *
          ((spectralGaussianDensity C σ (spectralWaveVec n m Δx Δy jk) *
            spectralWaveVolume n m Δx Δy : ℝ) : ℂ) := by
  classical
  set Δμ := spectralWaveVolume n m Δx Δy
  let μVec := spectralWaveVec n m Δx Δy
  let term : (ℤ × ℤ) → (ℤ × ℤ) → Ω → ℂ := fun jk₁ jk₂ ω ↦
    (Complex.exp (Complex.I * (⟪μVec jk₁, x⟫_ℝ : ℂ)) *
        star (Complex.exp (Complex.I * (⟪μVec jk₂, x'⟫_ℝ : ℂ)))) *
      (spectralFourierIncrement C σ Δμ (μVec jk₁) (φ jk₁ ω) *
        star (spectralFourierIncrement C σ Δμ (μVec jk₂) (φ jk₂ ω)))
  have hterm_int : ∀ jk₁ ∈ G, ∀ jk₂ ∈ G, Integrable (term jk₁ jk₂) P := by
    intro jk₁ h₁ jk₂ h₂
    set α₁ : ℂ := ((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) * Complex.exp ((-‖μVec jk₁‖ ^ 2 / σ ^ 2 : ℝ))
    set α₂ : ℂ := ((C / Real.sqrt Δμ * Δμ : ℝ) : ℂ) * Complex.exp ((-‖μVec jk₂‖ ^ 2 / σ ^ 2 : ℝ))
    set β : ℂ := Complex.exp (Complex.I * (⟪μVec jk₁, x⟫_ℝ : ℂ)) *
      star (Complex.exp (Complex.I * (⟪μVec jk₂, x'⟫_ℝ : ℂ)))
    have hm₁ : Measurable (fun ω ↦ spectralFourierIncrement C σ Δμ (μVec jk₁) (φ jk₁ ω)) :=
      (continuous_spectralFourierIncrement C σ Δμ (μVec jk₁)).measurable.comp (hφ jk₁ h₁)
    have hm₂ : Measurable (fun ω ↦ star (spectralFourierIncrement C σ Δμ (μVec jk₂) (φ jk₂ ω))) :=
      (continuous_star.comp (continuous_spectralFourierIncrement C σ Δμ (μVec jk₂))).measurable.comp
        (hφ jk₂ h₂)
    refine Integrable.of_bound (measurable_const.mul (hm₁.mul hm₂)).aestronglyMeasurable
      (‖β‖ * (‖α₁‖ * ‖α₂‖)) (Filter.Eventually.of_forall fun ω ↦ le_of_eq ?_)
    change ‖β * (spectralFourierIncrement C σ Δμ (μVec jk₁) (φ jk₁ ω) *
      star (spectralFourierIncrement C σ Δμ (μVec jk₂) (φ jk₂ ω)))‖ = ‖β‖ * (‖α₁‖ * ‖α₂‖)
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, norm_spectralFourierIncrement,
      norm_spectralFourierIncrement]
  have hexpand : ∀ ω,
      spectralRandomField G n m Δx Δy C σ (fun jk ↦ φ jk ω) x *
          star (spectralRandomField G n m Δx Δy C σ (fun jk ↦ φ jk ω) x') =
        ∑ jk₁ ∈ G, ∑ jk₂ ∈ G, term jk₁ jk₂ ω := fun ω ↦ by
    rw [spectralRandomField_apply, spectralRandomField_apply, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun jk₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun jk₂ _ ↦ ?_
    rw [star_mul']; dsimp only [term, μVec, Δμ]; ring
  simp_rw [hexpand]
  rw [integral_finsetSum G fun jk₁ h₁ ↦
    integrable_finsetSum G fun jk₂ h₂ ↦ hterm_int jk₁ h₁ jk₂ h₂]
  refine Finset.sum_congr rfl fun jk₁ h₁ ↦ ?_
  rw [integral_finsetSum G fun jk₂ h₂ ↦ hterm_int jk₁ h₁ jk₂ h₂]
  have hinner_sum : (∑ jk₂ ∈ G, ∫ ω, term jk₁ jk₂ ω ∂P) = ∫ ω, term jk₁ jk₁ ω ∂P := by
    refine Finset.sum_eq_single jk₁ (fun jk₂ h₂ hne ↦ ?_) (fun hnot ↦ (hnot h₁).elim)
    dsimp only [term]
    rw [integral_const_mul,
      integral_spectralFourierIncrement_mul_conj_of_ne C σ Δμ (μVec jk₁) (μVec jk₂)
        hφ hmean hindep h₁ h₂ hne.symm, mul_zero]
  rw [hinner_sum]
  dsimp only [term]
  rw [integral_const_mul,
    integral_spectralFourierIncrement_mul_conj_self C σ hΔμ (μVec jk₁) φ jk₁]
  have hexp_diff :
      Complex.exp (Complex.I * (⟪μVec jk₁, x⟫_ℝ : ℂ)) *
          star (Complex.exp (Complex.I * (⟪μVec jk₁, x'⟫_ℝ : ℂ))) =
        Complex.exp (Complex.I * (⟪μVec jk₁, x - x'⟫_ℝ : ℂ)) := by
    rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add, inner_sub_right]
    congr 1; push_cast; ring
  rw [hexp_diff]

/-- Concrete instantiation of `covariance_spectralRandomField_eq_invFourierSum` on the uniform
phase product space `(G → ℝ, uniformPhaseMeasure G)` for every finite wave-number grid $G$ with
$0 < n, 0 < m, 0 < \Delta x, 0 < \Delta y$. -/
theorem covariance_spectralRandomField_uniformPhaseMeasure
    (G : Finset (ℤ × ℤ)) {n m : ℕ} {Δx Δy : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    (C σ : ℝ) (x x' : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, spectralRandomField G n m Δx Δy C σ (fun jk ↦ uniformPhaseCoord G jk ω) x *
        star (spectralRandomField G n m Δx Δy C σ (fun jk ↦ uniformPhaseCoord G jk ω) x')
        ∂(uniformPhaseMeasure G) =
      ∑ jk ∈ G,
        Complex.exp (Complex.I * (⟪spectralWaveVec n m Δx Δy jk, x - x'⟫_ℝ : ℂ)) *
          ((spectralGaussianDensity C σ (spectralWaveVec n m Δx Δy jk) *
            spectralWaveVolume n m Δx Δy : ℝ) : ℂ) :=
  covariance_spectralRandomField_eq_invFourierSum C σ
    (fun jk _ ↦ measurable_uniformPhaseCoord G jk)
    (fun _ hjk ↦ integral_uniformPhaseMeasure_exp_eq_zero hjk)
    (fun _ h₁ _ h₂ hne ↦ indepFun_uniformPhaseCoord_of_ne h₁ h₂ hne)
    (spectralWaveVolume_pos hn hm hΔx hΔy) x x'

/-- **Intended-domain non-vacuity and strict positive variance** on the concrete uniform-phase
product probability space `(G → ℝ, uniformPhaseMeasure G)`: for any nonempty wave-number set $G$,
positive grid dimensions $0 < n, 0 < m$, positive spacings $0 < \Delta x, 0 < \Delta y$, and
nonzero amplitude $C \ne 0$ and spectral width $\sigma \ne 0$, the point variance
$\mathbb{E}[|R(x)|^2]$ is strictly positive and non-zero modes decay strictly below $C^2$. -/
theorem variance_spectralRandomField_uniformPhaseMeasure_pos
    {G : Finset (ℤ × ℤ)} (hG : G.Nonempty) {n m : ℕ} {Δx Δy C σ : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    (hC : C ≠ 0) (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < (∫ ω, spectralRandomField G n m Δx Δy C σ (fun jk ↦ uniformPhaseCoord G jk ω) x *
          star (spectralRandomField G n m Δx Δy C σ (fun jk ↦ uniformPhaseCoord G jk ω) x)
          ∂(uniformPhaseMeasure G)).re ∧
      spectralGaussianDensity C σ (spectralWaveVec n m Δx Δy (1, 0)) < C ^ 2 := by
  have hΔμ : 0 < spectralWaveVolume n m Δx Δy := spectralWaveVolume_pos hn hm hΔx hΔy
  have hC2 : 0 < C ^ 2 := sq_pos_of_ne_zero hC
  refine ⟨?_, ?_⟩
  · rw [covariance_spectralRandomField_uniformPhaseMeasure G hn hm hΔx hΔy C σ x x]
    have hdiag : (∑ jk ∈ G,
        Complex.exp (Complex.I * (⟪spectralWaveVec n m Δx Δy jk, x - x⟫_ℝ : ℂ)) *
          ((spectralGaussianDensity C σ (spectralWaveVec n m Δx Δy jk) *
            spectralWaveVolume n m Δx Δy : ℝ) : ℂ)).re =
        ∑ jk ∈ G, spectralGaussianDensity C σ (spectralWaveVec n m Δx Δy jk) *
          spectralWaveVolume n m Δx Δy := by
      simp_rw [sub_self, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_mul]
      simp only [Complex.re_sum, Complex.ofReal_re]
    rw [hdiag]
    refine Finset.sum_pos (fun jk _ ↦ ?_) hG
    rw [spectralGaussianDensity_apply]
    exact mul_pos (mul_pos hC2 (Real.exp_pos _)) hΔμ
  · rw [spectralGaussianDensity_apply]
    have hμ0_ne : spectralWaveVec n m Δx Δy (1, 0) 0 ≠ 0 := by
      rw [spectralWaveVec_apply_zero]
      exact div_ne_zero (by norm_num [Real.pi_ne_zero])
        (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hΔx.ne')
    have hμ_ne : spectralWaveVec n m Δx Δy (1, 0) ≠ 0 := fun h0 ↦ hμ0_ne (by simp [h0])
    have hnorm_pos : 0 < ‖spectralWaveVec n m Δx Δy (1, 0)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hμ_ne)
    have hexp_lt : Real.exp (-2 * ‖spectralWaveVec n m Δx Δy (1, 0)‖ ^ 2 / σ ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hσ))
    nlinarith

end SpectralRandomField

/-! ### Canonical linear isometric isomorphism between Hilbert bases -/

section HilbertBasisIsometry

variable {ι 𝕜 : Type*} [RCLike 𝕜]
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Canonical linear isometric equivalence `H₁ ≃ₗᵢ[𝕜] H₂` sending one `HilbertBasis` `b₁` to
another `HilbertBasis` `b₂` indexed by the same type `ι`, establishing unitary / orthogonal
equivalence between distinct orthonormal stochastic transport mode bases. -/
def hilbertBasisIsometry (b₁ : HilbertBasis ι 𝕜 H₁) (b₂ : HilbertBasis ι 𝕜 H₂) :
    H₁ ≃ₗᵢ[𝕜] H₂ :=
  b₁.repr.trans b₂.repr.symm

theorem hilbertBasisIsometry_def (b₁ : HilbertBasis ι 𝕜 H₁) (b₂ : HilbertBasis ι 𝕜 H₂) :
    hilbertBasisIsometry b₁ b₂ = b₁.repr.trans b₂.repr.symm := rfl

@[simp, grind =]
theorem hilbertBasisIsometry_apply_basis (b₁ : HilbertBasis ι 𝕜 H₁) (b₂ : HilbertBasis ι 𝕜 H₂)
    (i : ι) :
    hilbertBasisIsometry b₁ b₂ (b₁ i) = b₂ i := by
  classical
  simp [hilbertBasisIsometry_def, HilbertBasis.repr_self]

@[simp, grind =]
theorem hilbertBasisIsometry_symm (b₁ : HilbertBasis ι 𝕜 H₁) (b₂ : HilbertBasis ι 𝕜 H₂) :
    (hilbertBasisIsometry b₁ b₂).symm = hilbertBasisIsometry b₂ b₁ := rfl

end HilbertBasisIsometry

end Papers.arxiv_2112_15216
