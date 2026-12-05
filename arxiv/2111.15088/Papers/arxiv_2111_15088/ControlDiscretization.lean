module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, "A novel multigrid method for
   elliptic distributed control problems", arXiv:2111.15088 (v1), https://arxiv.org/abs/2111.15088.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Continuous and Discrete Elliptic Distributed Optimal Control and Braess–Sarazin Preconditioners

This module formalizes under standard Lean axioms the continuous two-dimensional elliptic
distributed optimal control problem, its finite-dimensional $Q_1$ bilinear finite-element
Karush–Kuhn–Tucker (KKT) saddle-point discretization, stationary preconditioned relaxation error
propagation, and exact Braess–Sarazin preconditioners with five-point finite-difference stiffness
and diagonal-mass approximations from Yunhui He, *"A novel multigrid method for elliptic
distributed control problems"*, `arXiv:2111.15088v1`.

## Main declarations

- Continuous PDE optimal control (`IsWeakPoissonState`, `controlCostFunctional`,
  `controlCostFunctional_eq_integral`, `weakPoissonStateSol`, `existsUnique_isWeakPoissonState`,
  `existsUnique_optimalControlPair`, `controlCostFunctional_lt_of_optimal`, `openUnitSquare2D`,
  `optimalControlPair_zero_data`, `piecewiseBiquadraticTargetFun`, `piecewiseBiquadraticTargetLp`,
  `norm_sq_piecewiseBiquadraticTargetLp`, `piecewiseBiquadraticTargetLp_ne_zero`): weak Dirichlet
  state equation in $H^1(\Omega)$, Lax–Milgram existence/uniqueness on slab-contained domains,
  strict global optimality of $(u^*, f^*)$ for $\beta > 0$, unit-square $(0,1)^2$ zero-data test,
  and nonzero $L^2((0,1)^2)$ benchmark target with squared norm $1/100$.
- Discrete $Q_1$ KKT & $2 \times 2$ saddle-point formulation (`discreteControlCost`,
  `control3BlockMatrix`, `controlPrimalBlock`, `controlConstraintBlock`, `controlSaddleMatrix`,
  `controlSaddleMatrix_reindex_sumAssoc`, `posDef_controlPrimalBlock`,
  `hasFullRowRank_controlConstraintBlock`, `isUnit_controlSaddleMatrix`,
  `isUnit_control3BlockMatrix`, `controlSaddleMatrix_kkt_iff`,
  `exists_lagrangeMultiplier_controlSaddleMatrix_iff`, `existsUnique_discreteOptimalControlPair`,
  `q1ControlSaddleMatrix`, `isUnit_q1ControlSaddleMatrix`): discrete KKT blocks, reindexing along
  `Equiv.sumAssoc`, nonsingularity, exact equivalence with constrained minimization, and 2D $Q_1$
  specialization.
- Stationary relaxation & Braess–Sarazin preconditioners (`relaxationStep`,
  `relaxationErrorMatrix`, `sub_relaxationStep_eq_errorMatrix_mulVec`,
  `relaxationStep_sub_eq_errorMatrix_mulVec`, `relaxationStepLiteralMinus`,
  `errata_eq8_sign_counterexample_q1`, `bsrPreconditioner`, `isUnit_bsrPreconditioner`,
  `bsrPreconditioner_mulVec_eq_iff_twoStage`, `stiffnessApproxInv`, `stiffnessApproxBlock`,
  `stiffnessBSRPrecond`, `inv_stiffnessApproxBlock`, `schur_stiffnessApproxInv`,
  `jacobiApproxBlock`, `jacobiBSRPrecond`, `q1StiffnessBSRPrecond`, `isUnit_q1StiffnessBSRPrecond`,
  `q1JacobiBSRPrecond`, `isUnit_q1JacobiBSRPrecond`): error propagation $I - \omega K_h^{-1} L_h$,
  two-stage Schur solve equivalence, matrix-inversion-free Schur formula, Jacobi variant, 2D $Q_1$
  nonsingularity, and concrete $Q_1$ sign-discrepancy witness.

## Source correspondence

Corresponds to `mass_control.tex` (`arXiv:2111.15088v1`, all
declarations in namespace `Papers.arxiv_2111_15088`):
- Section 1, , ,
  : `IsWeakPoissonState`, `controlCostFunctional`,
  `controlCostFunctional_eq_integral`, `weakPoissonStateSol`, `existsUnique_isWeakPoissonState`,
  `existsUnique_optimalControlPair`.
- Section 2:
  - , , ,
    : `discreteControlCost`, `control3BlockMatrix`,
    `controlPrimalBlock`, `controlConstraintBlock`, `controlSaddleMatrix`,
    `controlSaddleMatrix_reindex_sumAssoc`, `isUnit_controlSaddleMatrix`,
    `controlSaddleMatrix_kkt_iff`, `q1ControlSaddleMatrix`, `isUnit_q1ControlSaddleMatrix`.
  - , : `relaxationStep`,
    `relaxationErrorMatrix`, `sub_relaxationStep_eq_errorMatrix_mulVec`,
    `relaxationStep_sub_eq_errorMatrix_mulVec`, `relaxationStepLiteralMinus`,
    `errata_eq8_sign_counterexample_q1`.
  - , ,
    , , :
    `bsrPreconditioner`, `isUnit_bsrPreconditioner`, `bsrPreconditioner_mulVec_eq_iff_twoStage`,
    `stiffnessApproxInv`, `stiffnessApproxBlock`, `stiffnessBSRPrecond`,
    `inv_stiffnessApproxBlock`, `schur_stiffnessApproxInv`, `q1StiffnessBSRPrecond`,
    `isUnit_q1StiffnessBSRPrecond`.
- Section 3.2 ( and Schur display): `schur_stiffnessApproxInv`,
  `jacobiApproxBlock`, `jacobiBSRPrecond`, `q1JacobiBSRPrecond`, `isUnit_q1JacobiBSRPrecond`.
- Section 4.2 ( and zero-data test): `openUnitSquare2D`,
  `optimalControlPair_zero_data`, `piecewiseBiquadraticTargetFun`, `piecewiseBiquadraticTargetLp`,
  `norm_sq_piecewiseBiquadraticTargetLp`, `piecewiseBiquadraticTargetLp_ne_zero`.

## Formalization Notes

- **Section 2, Equation (8) vs. Equation (9) (`arXiv:2111.15088v1`, lines 155–163)**: Equation
  (8) writes
  $\hat{z}_k = z_k - \omega \mathcal{K}_h^{-1}(b_h - \mathcal{L}_h z_k)$ with a minus sign,
  whereas Equation (9) and the smoothing analysis use
  $\mathcal{S}_h = I - \omega \mathcal{K}_h^{-1} \mathcal{L}_h$. For an exact solution
  $\mathcal{L}_h z^* = b_h$, the literal minus-sign update propagates error by
  $I + \omega \mathcal{K}_h^{-1} \mathcal{L}_h$ (`sub_relaxationStepLiteralMinus_eq` and concrete
  2D $Q_1$ counterexample `errata_eq8_sign_counterexample_q1`); adding the preconditioned residual
  (`relaxationStep`) yields $I - \omega \mathcal{K}_h^{-1} \mathcal{L}_h$
  (`sub_relaxationStep_eq_errorMatrix_mulVec`).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_15088

open MeasureTheory Set TopologicalSpace intervalIntegral
open scoped InnerProductSpace Matrix

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Continuous Elliptic Distributed Optimal Control Problem -/

section ContinuousControl

/-- Weak Dirichlet Poisson state equation on an open planar domain `Omega`: the state
`u ∈ H^1(Omega)` matches the boundary lift `u_g ∈ H^1(Omega)` in the Sobolev trace-zero sense
`u - u_g ∈ H^1_0(Omega)` and satisfies `∫_{Omega} ⟪∇u, ∇v⟫ = ∫_{Omega} f v` for every test
function `v ∈ H^1_0(Omega)`. -/
@[expose] def IsWeakPoissonState (Omega : Opens E2) (u_g u : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) : Prop :=
  u - u_g ∈ TauCeti.W1p0 volume Omega 2 ∧
    ∀ v : TauCeti.W1p0 volume Omega 2,
      (∫ x in (Omega : Set E2),
        ⟪TauCeti.W1p.gradient u x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
      ∫ x in (Omega : Set E2), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x

/-- Definitional unfolding of `IsWeakPoissonState`. -/
theorem isWeakPoissonState_def (Omega : Opens E2) (u_g u : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    IsWeakPoissonState Omega u_g u f ↔ u - u_g ∈ TauCeti.W1p0 volume Omega 2 ∧
      ∀ v : TauCeti.W1p0 volume Omega 2, (∫ x in (Omega : Set E2),
        ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
        ∫ x in (Omega : Set E2), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x :=
  Iff.rfl

@[simp, grind =]
theorem isWeakPoissonState_iff {Omega : Opens E2} {u_g u : TauCeti.W1p volume Omega 2}
    {f : Lp ℝ 2 (volume.restrict (Omega : Set E2))} :
    IsWeakPoissonState Omega u_g u f ↔ u - u_g ∈ TauCeti.W1p0 volume Omega 2 ∧
      ∀ v : TauCeti.W1p0 volume Omega 2, (∫ x in (Omega : Set E2),
        ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
        ∫ x in (Omega : Set E2), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x :=
  Iff.rfl

/-- Continuous distributed optimal control cost functional
`J(u, f) = (1 / 2) * ‖u - u_hat‖_{L^2(Omega)}^2 + β * ‖f‖_{L^2(Omega)}^2`. -/
@[expose] def controlCostFunctional (Omega : Opens E2)
    (u_hat : Lp ℝ 2 (volume.restrict (Omega : Set E2)))
    (β : ℝ) (u : TauCeti.W1p volume Omega 2) (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) : ℝ :=
  (1 / 2) * ‖TauCeti.W1p.value u - u_hat‖ ^ 2 + β * ‖f‖ ^ 2

/-- Definitional formula for `controlCostFunctional`. -/
theorem controlCostFunctional_def (Omega : Opens E2)
    (u_hat : Lp ℝ 2 (volume.restrict (Omega : Set E2))) (β : ℝ) (u : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    controlCostFunctional Omega u_hat β u f =
      (1 / 2) * ‖TauCeti.W1p.value u - u_hat‖ ^ 2 + β * ‖f‖ ^ 2 := rfl

@[simp, grind =]
theorem controlCostFunctional_apply (Omega : Opens E2)
    (u_hat : Lp ℝ 2 (volume.restrict (Omega : Set E2))) (β : ℝ) (u : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    controlCostFunctional Omega u_hat β u f =
      (1 / 2) * ‖TauCeti.W1p.value u - u_hat‖ ^ 2 + β * ‖f‖ ^ 2 := rfl

private lemma lp_two_norm_sq_eq_setIntegral (Omega : Opens E2)
    (g : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    ‖g‖ ^ 2 = ∫ x in (Omega : Set E2), (g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])

/-- Explicit Lebesgue set-integral representation of `controlCostFunctional`. -/
theorem controlCostFunctional_eq_integral (Omega : Opens E2)
    (u_hat : Lp ℝ 2 (volume.restrict (Omega : Set E2))) (β : ℝ)
    (u : TauCeti.W1p volume Omega 2) (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    controlCostFunctional Omega u_hat β u f =
      (1 / 2) * (∫ x in (Omega : Set E2), (TauCeti.W1p.value u x - u_hat x) ^ 2) +
        β * ∫ x in (Omega : Set E2), (f x) ^ 2 := by
  rw [controlCostFunctional_def, lp_two_norm_sq_eq_setIntegral, lp_two_norm_sq_eq_setIntegral]
  congr 2; refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value u) u_hat] with x hx; rw [hx, Pi.sub_apply]

private def l2SourceToDualCLM (Omega : Opens E2) :
    Lp ℝ 2 (volume.restrict (Omega : Set E2)) →L[ℝ]
      StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  ((TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).precomp ℝ).comp
    (innerSL ℝ (E := Lp ℝ 2 (volume.restrict (Omega : Set E2))))

private lemma l2SourceToDualCLM_apply (Omega : Opens E2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) (v : TauCeti.W1p0 volume Omega 2) :
    l2SourceToDualCLM Omega f v =
      ∫ x in (Omega : Set E2), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x := by
  change ⟪f, TauCeti.W1p0.valueL v⟫_ℝ = _
  rw [TauCeti.W1p0.valueL_apply, L2.inner_def]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])

private def homPoissonControlCLM {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) :
    Lp ℝ 2 (volume.restrict (Omega : Set E2)) →L[ℝ] TauCeti.W1p0 volume Omega 2 :=
  (TauCeti.W1p0.dirichletLaplacianCLE (d := 1) hOmega).symm.toContinuousLinearMap.comp
    (l2SourceToDualCLM Omega)

private lemma homPoissonControlCLM_dirichlet {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) (v : TauCeti.W1p0 volume Omega 2) :
    (∫ x in (Omega : Set E2),
      ⟪TauCeti.W1p.gradient (homPoissonControlCLM hOmega f : TauCeti.W1p volume Omega 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
    ∫ x in (Omega : Set E2), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x := by
  change ∫ x in (Omega : Set E2),
    ⟪TauCeti.W1p.gradient
      ((TauCeti.W1p0.dirichletLaplacianCLE (d := 1) hOmega).symm (l2SourceToDualCLM Omega f) :
        TauCeti.W1p volume Omega 2) x,
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ = _
  rw [TauCeti.W1p0.dirichletLaplacianCLE_symm_apply (d := 1) hOmega, l2SourceToDualCLM_apply]

private def boundaryLiftCorrection {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b)
    (u_g : TauCeti.W1p volume Omega 2) : TauCeti.W1p0 volume Omega 2 :=
  (TauCeti.W1p0.dirichletLaplacianCLE (d := 1) hOmega).symm
    ((innerSL ℝ (TauCeti.W1p.gradient u_g)).comp
      (TauCeti.W1p0.gradientL (mu := volume) (Omega := Omega) (p := 2)))

private lemma boundaryLiftCorrection_dirichlet {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b)
    (u_g : TauCeti.W1p volume Omega 2) (v : TauCeti.W1p0 volume Omega 2) :
    (∫ x in (Omega : Set E2),
      ⟪TauCeti.W1p.gradient (boundaryLiftCorrection hOmega u_g : TauCeti.W1p volume Omega 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
    ∫ x in (Omega : Set E2),
      ⟪TauCeti.W1p.gradient u_g x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  change ∫ x in (Omega : Set E2),
    ⟪TauCeti.W1p.gradient
      ((TauCeti.W1p0.dirichletLaplacianCLE (d := 1) hOmega).symm
        ((innerSL ℝ (TauCeti.W1p.gradient u_g)).comp TauCeti.W1p0.gradientL) :
        TauCeti.W1p volume Omega 2) x,
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ = _
  rw [TauCeti.W1p0.dirichletLaplacianCLE_symm_apply (d := 1) hOmega]
  change ⟪TauCeti.W1p.gradient u_g, TauCeti.W1p0.gradientL v⟫_ℝ = _
  rw [TauCeti.W1p0.gradientL_apply, L2.inner_def]

/-- Affine weak Dirichlet Poisson state solution operator `(u_g, f) ↦ u(u_g, f)` on a slab-contained
open domain `Omega ⊆ ℝ^2`. -/
def weakPoissonStateSol {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) (u_g : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) : TauCeti.W1p volume Omega 2 :=
  (u_g - (boundaryLiftCorrection hOmega u_g : TauCeti.W1p volume Omega 2)) +
    (homPoissonControlCLM hOmega f : TauCeti.W1p volume Omega 2)

private lemma integral_inner_gradient_add (Omega : Opens E2)
    (u₁ u₂ : TauCeti.W1p volume Omega 2) (v : TauCeti.W1p0 volume Omega 2) :
    (∫ x in (Omega : Set E2),
      ⟪TauCeti.W1p.gradient (u₁ + u₂) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
    (∫ x in (Omega : Set E2),
      ⟪TauCeti.W1p.gradient u₁ x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ) +
    ∫ x in (Omega : Set E2),
      ⟪TauCeti.W1p.gradient u₂ x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  have hgrad : TauCeti.W1p.gradient (u₁ + u₂) =
      TauCeti.W1p.gradient u₁ + TauCeti.W1p.gradient u₂ := by
    simp only [← TauCeti.W1p.gradientL_apply, map_add]
  have hint₁ : Integrable (fun x ↦ ⟪TauCeti.W1p.gradient u₁ x,
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ)
      (volume.restrict (Omega : Set E2)) := L2.integrable_inner _ _
  have hint₂ : Integrable (fun x ↦ ⟪TauCeti.W1p.gradient u₂ x,
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ)
      (volume.restrict (Omega : Set E2)) := L2.integrable_inner _ _
  rw [← integral_add hint₁ hint₂]; refine MeasureTheory.integral_congr_ae ?_
  have hcoe : (TauCeti.W1p.gradient (u₁ + u₂) : E2 → E2) =ᵐ[volume.restrict (Omega : Set E2)]
      fun x ↦ TauCeti.W1p.gradient u₁ x + TauCeti.W1p.gradient u₂ x := by
    rw [hgrad]; exact Lp.coeFn_add _ _
  filter_upwards [hcoe] with x hx; rw [hx, inner_add_left]

private lemma integral_inner_gradient_sub (Omega : Opens E2)
    (u₁ u₂ : TauCeti.W1p volume Omega 2) (v : TauCeti.W1p0 volume Omega 2) :
    (∫ x in (Omega : Set E2),
      ⟪TauCeti.W1p.gradient (u₁ - u₂) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ) =
    (∫ x in (Omega : Set E2),
      ⟪TauCeti.W1p.gradient u₁ x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ) -
    ∫ x in (Omega : Set E2),
      ⟪TauCeti.W1p.gradient u₂ x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  have h := integral_inner_gradient_add Omega (u₁ - u₂) u₂ v; rw [sub_add_cancel] at h; linarith

private lemma weakPoissonStateSol_sub_lift {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) (u_g : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    weakPoissonStateSol hOmega u_g f - u_g =
      ((homPoissonControlCLM hOmega f - boundaryLiftCorrection hOmega u_g :
        TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) := by
  rw [weakPoissonStateSol, Submodule.coe_sub]; abel

/-- `weakPoissonStateSol hOmega u_g f` satisfies the weak Dirichlet Poisson state equation. -/
theorem isWeakPoissonState_weakPoissonStateSol {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) (u_g : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    IsWeakPoissonState Omega u_g (weakPoissonStateSol hOmega u_g f) f := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [weakPoissonStateSol_sub_lift]
    exact (homPoissonControlCLM hOmega f - boundaryLiftCorrection hOmega u_g).2
  · rw [weakPoissonStateSol, integral_inner_gradient_add, integral_inner_gradient_sub,
      boundaryLiftCorrection_dirichlet, sub_self, zero_add, homPoissonControlCLM_dirichlet]

/-- **Unique weak state solvability**: on any slab-contained open domain `Omega ⊆ ℝ^2`, every
boundary lift `u_g ∈ H^1(Omega)` and distributed control `f ∈ L^2(Omega)` admit a unique weak
Dirichlet state `u ∈ H^1(Omega)`. -/
theorem existsUnique_isWeakPoissonState {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) (u_g : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    ∃! u : TauCeti.W1p volume Omega 2, IsWeakPoissonState Omega u_g u f := by
  refine ⟨weakPoissonStateSol hOmega u_g f,
    isWeakPoissonState_weakPoissonStateSol hOmega u_g f, fun u hu ↦ ?_⟩
  have hsol := isWeakPoissonState_weakPoissonStateSol hOmega u_g f
  have hmem : u - weakPoissonStateSol hOmega u_g f ∈ TauCeti.W1p0 volume Omega 2 := by
    have heq : u - weakPoissonStateSol hOmega u_g f =
        (u - u_g) - (weakPoissonStateSol hOmega u_g f - u_g) := by abel
    rw [heq]; exact Submodule.sub_mem _ hu.1 hsol.1
  let w : TauCeti.W1p0 volume Omega 2 := ⟨u - weakPoissonStateSol hOmega u_g f, hmem⟩
  have hw0 : TauCeti.W1p0.dirichletLaplacianCLE (d := 1) hOmega w = 0 := by
    ext v
    have hv₀ : TauCeti.W1p0.dirichletLaplacianCLE (d := 1) hOmega w v =
        ∫ x in (Omega : Set E2),
          ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ :=
      TauCeti.W1p0.dirichletLaplacianCLE_apply (d := 1) hOmega w v
    change TauCeti.W1p0.dirichletLaplacianCLE (d := 1) hOmega w v = 0
    rw [hv₀]
    change (∫ x in (Omega : Set E2),
      ⟪TauCeti.W1p.gradient (u - weakPoissonStateSol hOmega u_g f) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ) = 0
    rw [integral_inner_gradient_sub, hu.2 v, hsol.2 v, sub_self]
  have hw_eq : w = 0 := (TauCeti.W1p0.dirichletLaplacianCLE (d := 1) hOmega).injective
    (hw0.trans (map_zero _).symm)
  exact sub_eq_zero.mp (congrArg Subtype.val hw_eq)

/-- Characterization of `IsWeakPoissonState` as equality with `weakPoissonStateSol`. -/
theorem isWeakPoissonState_iff_eq_weakPoissonStateSol {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) (u_g u : TauCeti.W1p volume Omega 2)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    IsWeakPoissonState Omega u_g u f ↔ u = weakPoissonStateSol hOmega u_g f :=
  ⟨fun h ↦ (existsUnique_isWeakPoissonState hOmega u_g f).unique h
      (isWeakPoissonState_weakPoissonStateSol hOmega u_g f),
    fun h ↦ h ▸ isWeakPoissonState_weakPoissonStateSol hOmega u_g f⟩

private def controlToL2StateCLM {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) :
    Lp ℝ 2 (volume.restrict (Omega : Set E2)) →L[ℝ] Lp ℝ 2 (volume.restrict (Omega : Set E2)) :=
  (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).comp
    (homPoissonControlCLM hOmega)

private lemma value_weakPoissonStateSol_sub {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) (u_g : TauCeti.W1p volume Omega 2)
    (u_hat f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    TauCeti.W1p.value (weakPoissonStateSol hOmega u_g f) - u_hat =
      controlToL2StateCLM hOmega f -
        (u_hat - TauCeti.W1p.value
          (u_g - (boundaryLiftCorrection hOmega u_g : TauCeti.W1p volume Omega 2))) := by
  rw [weakPoissonStateSol, controlToL2StateCLM, ContinuousLinearMap.comp_apply,
    TauCeti.W1p0.valueL_apply]
  simp only [← TauCeti.W1p.valueL_apply, map_add]; abel

private def reducedControlForm {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) (β : ℝ) :
    Lp ℝ 2 (volume.restrict (Omega : Set E2)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set E2)) →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp ℝ 2 (volume.restrict (Omega : Set E2)))).bilinearComp
    (controlToL2StateCLM hOmega) (controlToL2StateCLM hOmega) +
  (2 * β) • innerSL ℝ (E := Lp ℝ 2 (volume.restrict (Omega : Set E2)))

private lemma reducedControlForm_apply {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) (β : ℝ)
    (f h : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    reducedControlForm hOmega β f h =
      ⟪controlToL2StateCLM hOmega f, controlToL2StateCLM hOmega h⟫_ℝ + (2 * β) * ⟪f, h⟫_ℝ := by
  rw [reducedControlForm, add_apply, add_apply, ContinuousLinearMap.bilinearComp_apply,
    smul_apply, smul_apply, innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul]

private lemma isCoercive_reducedControlForm {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) {β : ℝ} (hβ : 0 < β) :
    IsCoercive (reducedControlForm hOmega β) := by
  refine ⟨2 * β, by positivity, fun f ↦ ?_⟩
  rw [reducedControlForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    mul_assoc, ← sq]
  linarith [sq_nonneg ‖controlToL2StateCLM hOmega f‖]

private lemma reduced_cost_increment {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) (u_g : TauCeti.W1p volume Omega 2)
    (u_hat : Lp ℝ 2 (volume.restrict (Omega : Set E2))) (β : ℝ)
    (f₀ f : Lp ℝ 2 (volume.restrict (Omega : Set E2))) :
    let yd := u_hat - TauCeti.W1p.value
      (u_g - (boundaryLiftCorrection hOmega u_g : TauCeti.W1p volume Omega 2))
    controlCostFunctional Omega u_hat β (weakPoissonStateSol hOmega u_g f) f -
      controlCostFunctional Omega u_hat β (weakPoissonStateSol hOmega u_g f₀) f₀ =
    (⟪controlToL2StateCLM hOmega f₀ - yd, controlToL2StateCLM hOmega (f - f₀)⟫_ℝ +
      (2 * β) * ⟪f₀, f - f₀⟫_ℝ) +
    (1 / 2) * ‖controlToL2StateCLM hOmega (f - f₀)‖ ^ 2 + β * ‖f - f₀‖ ^ 2 := by
  intro yd
  rw [controlCostFunctional_def, controlCostFunctional_def,
    value_weakPoissonStateSol_sub hOmega u_g u_hat f,
    value_weakPoissonStateSol_sub hOmega u_g u_hat f₀]
  change (1 / 2) * ‖controlToL2StateCLM hOmega f - yd‖ ^ 2 + β * ‖f‖ ^ 2 -
      ((1 / 2) * ‖controlToL2StateCLM hOmega f₀ - yd‖ ^ 2 + β * ‖f₀‖ ^ 2) = _
  have hK : controlToL2StateCLM hOmega f - yd =
      (controlToL2StateCLM hOmega f₀ - yd) + controlToL2StateCLM hOmega (f - f₀) := by
    rw [map_sub]; abel
  have hsq₁ : ‖controlToL2StateCLM hOmega f - yd‖ ^ 2 =
      ‖controlToL2StateCLM hOmega f₀ - yd‖ ^ 2 +
        2 * ⟪controlToL2StateCLM hOmega f₀ - yd, controlToL2StateCLM hOmega (f - f₀)⟫_ℝ +
        ‖controlToL2StateCLM hOmega (f - f₀)‖ ^ 2 := by
    rw [hK, norm_add_sq_real]
  have hsq₂ : ‖f‖ ^ 2 = ‖f₀‖ ^ 2 + 2 * ⟪f₀, f - f₀⟫_ℝ + ‖f - f₀‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real f₀ (f - f₀)
  rw [hsq₁, hsq₂]
  ring

/-- **Existence and uniqueness of the optimal state-control pair**: on any slab-contained planar
open domain `Omega ⊆ ℝ^2`, for every boundary lift `u_g ∈ H^1(Omega)`, desired state
`u_hat ∈ L^2(Omega)`, and regularization weight `0 < β`, there exists a unique pair
`(uStar, fStar)` solving the weak state equation and globally minimizing `controlCostFunctional`
over all admissible pairs `(u, f)`. -/
theorem existsUnique_optimalControlPair {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b) (u_g : TauCeti.W1p volume Omega 2)
    (u_hat : Lp ℝ 2 (volume.restrict (Omega : Set E2))) {β : ℝ} (hβ : 0 < β) :
    ∃! p : TauCeti.W1p volume Omega 2 × Lp ℝ 2 (volume.restrict (Omega : Set E2)),
      IsWeakPoissonState Omega u_g p.1 p.2 ∧
        ∀ (u : TauCeti.W1p volume Omega 2) (f : Lp ℝ 2 (volume.restrict (Omega : Set E2))),
          IsWeakPoissonState Omega u_g u f →
            controlCostFunctional Omega u_hat β p.1 p.2 ≤
              controlCostFunctional Omega u_hat β u f := by
  let H := Lp ℝ 2 (volume.restrict (Omega : Set E2))
  let yd : H := u_hat - TauCeti.W1p.value
    (u_g - (boundaryLiftCorrection hOmega u_g : TauCeti.W1p volume Omega 2))
  let hCoerc := isCoercive_reducedControlForm hOmega hβ
  let rhs : StrongDual ℝ H := (innerSL ℝ yd).comp (controlToL2StateCLM hOmega)
  let fStar : H := hCoerc.continuousLinearEquivOfBilin.symm
    ((InnerProductSpace.toDual ℝ H).symm rhs)
  have hEuler : ∀ h : H,
      ⟪controlToL2StateCLM hOmega fStar - yd, controlToL2StateCLM hOmega h⟫_ℝ +
        (2 * β) * ⟪fStar, h⟫_ℝ = 0 := fun h ↦ by
    have happ : InnerProductSpace.toDual ℝ H (hCoerc.continuousLinearEquivOfBilin fStar) h =
        rhs h := by simp [fStar]
    rw [InnerProductSpace.toDual_apply_apply,
      IsCoercive.continuousLinearEquivOfBilin_apply, reducedControlForm_apply] at happ
    have hrhs : rhs h = ⟪yd, controlToL2StateCLM hOmega h⟫_ℝ := rfl
    rw [hrhs] at happ
    rw [inner_sub_left]
    linarith
  let uStar := weakPoissonStateSol hOmega u_g fStar
  have hstrict : ∀ (u : TauCeti.W1p volume Omega 2) (f : H),
      IsWeakPoissonState Omega u_g u f →
        controlCostFunctional Omega u_hat β u f -
          controlCostFunctional Omega u_hat β uStar fStar =
        (1 / 2) * ‖controlToL2StateCLM hOmega (f - fStar)‖ ^ 2 + β * ‖f - fStar‖ ^ 2 := by
    intro u f huf
    have hu : u = weakPoissonStateSol hOmega u_g f :=
      (isWeakPoissonState_iff_eq_weakPoissonStateSol hOmega u_g u f).mp huf
    rw [hu]
    have hinc := reduced_cost_increment hOmega u_g u_hat β fStar f
    dsimp only at hinc
    rw [hinc, hEuler (f - fStar), zero_add]
  refine ⟨(uStar, fStar), ⟨isWeakPoissonState_weakPoissonStateSol hOmega u_g fStar,
    fun u f huf ↦ ?_⟩, ?_⟩
  · have hdiff := hstrict u f huf
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖controlToL2StateCLM hOmega (f - fStar)‖ ^ 2 := by positivity
    have h2 : 0 ≤ β * ‖f - fStar‖ ^ 2 := by positivity
    linarith
  · rintro ⟨u, f⟩ ⟨huf, hmin⟩
    have hle := hmin uStar fStar (isWeakPoissonState_weakPoissonStateSol hOmega u_g fStar)
    have hdiff := hstrict u f huf
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖controlToL2StateCLM hOmega (f - fStar)‖ ^ 2 := by positivity
    have hf_sq : β * ‖f - fStar‖ ^ 2 ≤ 0 := by linarith
    have hnorm0 : ‖f - fStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hf_sq hβ
    have hf_eq : f = fStar := sub_eq_zero.mp <| norm_eq_zero.mp <|
      sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))
    subst hf_eq
    exact Prod.ext ((isWeakPoissonState_iff_eq_weakPoissonStateSol hOmega u_g u fStar).mp huf) rfl

/-- **Strict global optimality**: if `(uStar, fStar)` is an optimal state-control pair for `0 < β`,
then any distinct admissible state-control pair `(u, f) ≠ (uStar, fStar)` has strictly larger cost
`controlCostFunctional Omega u_hat β uStar fStar < controlCostFunctional Omega u_hat β u f`. -/
theorem controlCostFunctional_lt_of_optimal {Omega : Opens E2} {i : Fin 2} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set E2), x i ∈ Icc a b)
    {u_g uStar u : TauCeti.W1p volume Omega 2}
    {u_hat fStar f : Lp ℝ 2 (volume.restrict (Omega : Set E2))} {β : ℝ} (hβ : 0 < β)
    (hStar : IsWeakPoissonState Omega u_g uStar fStar)
    (hOpt : ∀ u' f', IsWeakPoissonState Omega u_g u' f' →
      controlCostFunctional Omega u_hat β uStar fStar ≤
        controlCostFunctional Omega u_hat β u' f')
    (huf : IsWeakPoissonState Omega u_g u f) (hne : (u, f) ≠ (uStar, fStar)) :
    controlCostFunctional Omega u_hat β uStar fStar <
      controlCostFunctional Omega u_hat β u f := by
  refine lt_of_le_of_ne (hOpt u f huf) fun heq ↦ hne ?_
  have huniq := existsUnique_optimalControlPair hOmega u_g u_hat hβ
  exact huniq.unique ⟨huf, fun u' f' hu'f' ↦ heq ▸ hOpt u' f' hu'f'⟩ ⟨hStar, hOpt⟩

/-! #### Benchmark Unit-Square Domain and Target States -/

/-- The open unit square `(0, 1)^2` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def openUnitSquare2D : Opens E2 where
  carrier := {x : E2 | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1}
  is_open' := IsOpen.inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- Definitional unfolding of `openUnitSquare2D`. -/
theorem coe_openUnitSquare2D :
    (openUnitSquare2D : Set E2) = {x : E2 | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1} := rfl

@[simp, grind =] theorem mem_openUnitSquare2D_iff {x : E2} :
    x ∈ openUnitSquare2D ↔ x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1 := Iff.rfl

/-- `openUnitSquare2D` is contained in the horizontal coordinate slab `x 0 ∈ [0, 1]`. -/
theorem openUnitSquare2D_subset_slab :
    ∀ x ∈ (openUnitSquare2D : Set E2), x 0 ∈ Icc (0 : ℝ) 1 := fun _ hx ↦ Ioo_subset_Icc_self hx.1

private lemma isWeakPoissonState_zero_zero (Omega : Opens E2) :
    IsWeakPoissonState Omega 0 0 0 := by
  refine ⟨by rw [sub_zero]; exact Submodule.zero_mem _, fun v ↦ ?_⟩
  have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Omega 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  rw [hg0]
  have hlhs := L2.inner_def (𝕜 := ℝ) (0 : Lp E2 2 (volume.restrict (Omega : Set E2)))
    (TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2))
  rw [inner_zero_left] at hlhs
  have hrhs := L2.inner_def (𝕜 := ℝ) (0 : Lp ℝ 2 (volume.restrict (Omega : Set E2)))
    (TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2))
  rw [inner_zero_left] at hrhs
  have hrhs' : (∫ x in (Omega : Set E2), (0 : Lp ℝ 2 (volume.restrict (Omega : Set E2))) x *
      TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) = 0 := by
    simpa [real_inner_eq_re_inner, RCLike.inner_apply, mul_comm] using hrhs.symm
  rw [← hlhs, hrhs']

/-- For homogeneous boundary data `u_g = 0` and zero target `u_hat = 0` on `openUnitSquare2D` with
`0 < β`, `(0, 0)` is the unique optimal state-control pair. -/
theorem optimalControlPair_zero_data {β : ℝ} (hβ : 0 < β) :
    IsWeakPoissonState openUnitSquare2D 0 0 0 ∧
      (∀ u f, IsWeakPoissonState openUnitSquare2D 0 u f →
        controlCostFunctional openUnitSquare2D 0 β 0 0 ≤
          controlCostFunctional openUnitSquare2D 0 β u f) ∧
      ∀ u f, IsWeakPoissonState openUnitSquare2D 0 u f →
        (∀ u' f', IsWeakPoissonState openUnitSquare2D 0 u' f' →
          controlCostFunctional openUnitSquare2D 0 β u f ≤
            controlCostFunctional openUnitSquare2D 0 β u' f') →
        u = 0 ∧ f = 0 := by
  have hzero_state := isWeakPoissonState_zero_zero openUnitSquare2D
  have hcost0 : controlCostFunctional openUnitSquare2D 0 β 0 0 = 0 := by
    have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume openUnitSquare2D 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    rw [controlCostFunctional_def, hv0, sub_self, norm_zero]; ring
  have hmin0 : ∀ u f, IsWeakPoissonState openUnitSquare2D 0 u f →
      controlCostFunctional openUnitSquare2D 0 β 0 0 ≤
        controlCostFunctional openUnitSquare2D 0 β u f := fun _ _ _ ↦ by
    rw [hcost0, controlCostFunctional_def]; positivity
  refine ⟨hzero_state, hmin0, fun u f huf hopt ↦ ?_⟩
  have hle : controlCostFunctional openUnitSquare2D 0 β u f ≤ 0 :=
    hcost0 ▸ hopt 0 0 hzero_state
  rw [controlCostFunctional_def] at hle
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖TauCeti.W1p.value u - 0‖ ^ 2 := by positivity
  have hfsq : β * ‖f‖ ^ 2 ≤ 0 := by linarith
  have hf : f = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    le_antisymm (nonpos_of_mul_nonpos_right hfsq hβ) (sq_nonneg _)
  subst hf
  exact ⟨(existsUnique_isWeakPoissonState openUnitSquare2D_subset_slab 0 0).unique
    huf hzero_state, rfl⟩

/-- Piecewise biquadratic desired state supported on `[0, 1 / 2]^2`:
`u_hat(x, y) = (2 x - 1)^2 * (2 y - 1)^2` on `[0, 1 / 2]^2` and `0` elsewhere. -/
@[expose] def piecewiseBiquadraticTargetFun (x : E2) : ℝ :=
  if x 0 ∈ Icc (0 : ℝ) (1 / 2) ∧ x 1 ∈ Icc (0 : ℝ) (1 / 2) then
    (2 * x 0 - 1) ^ 2 * (2 * x 1 - 1) ^ 2 else 0

/-- Definitional formula for `piecewiseBiquadraticTargetFun`. -/
theorem piecewiseBiquadraticTargetFun_def (x : E2) : piecewiseBiquadraticTargetFun x =
    if x 0 ∈ Icc (0 : ℝ) (1 / 2) ∧ x 1 ∈ Icc (0 : ℝ) (1 / 2) then
      (2 * x 0 - 1) ^ 2 * (2 * x 1 - 1) ^ 2 else 0 := rfl

private lemma isFiniteMeasure_restrict_openUnitSquare2D :
    IsFiniteMeasure (volume.restrict (openUnitSquare2D : Set E2)) := by
  refine ⟨lt_of_le_of_lt ?_ (MeasureTheory.measure_ball_lt_top (μ := (volume : Measure E2))
    (x := (0 : E2)) (r := 2))⟩
  rw [Measure.restrict_apply_univ]
  refine measure_mono fun x hx ↦ ?_
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg x) (by norm_num),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hx0 : ‖x 0‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hx.1.1], hx.1.2⟩
  have hx1 : ‖x 1‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hx.2.1], hx.2.2⟩
  nlinarith [norm_nonneg (x 0), norm_nonneg (x 1)]

/-- `piecewiseBiquadraticTargetFun` belongs to `L^2((0, 1)^2)`. -/
theorem memLp_piecewiseBiquadraticTargetFun :
    MemLp piecewiseBiquadraticTargetFun 2 (volume.restrict (openUnitSquare2D : Set E2)) := by
  have hfin : IsFiniteMeasure (volume.restrict (openUnitSquare2D : Set E2)) :=
    isFiniteMeasure_restrict_openUnitSquare2D
  have hmeas_set : MeasurableSet {x : E2 | x 0 ∈ Icc (0 : ℝ) (1 / 2) ∧
      x 1 ∈ Icc (0 : ℝ) (1 / 2)} :=
    (IsClosed.inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).measurableSet
  have hcont : Continuous (fun x : E2 ↦ (2 * x 0 - 1) ^ 2 * (2 * x 1 - 1) ^ 2) := by
    have c0 : Continuous (fun x : E2 ↦ x 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have c1 : Continuous (fun x : E2 ↦ x 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    fun_prop
  have hmeas : Measurable piecewiseBiquadraticTargetFun :=
    Measurable.ite hmeas_set hcont.measurable measurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [piecewiseBiquadraticTargetFun_def]; split_ifs with hx
  · have h0 : (2 * x 0 - 1) ^ 2 ≤ 1 := by nlinarith [hx.1.1, hx.1.2]
    have h1 : (2 * x 1 - 1) ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (2 * x 0 - 1), sq_nonneg (2 * x 1 - 1)]
  · simp

/-- `L^2((0, 1)^2)` representative of `piecewiseBiquadraticTargetFun`. -/
def piecewiseBiquadraticTargetLp : Lp ℝ 2 (volume.restrict (openUnitSquare2D : Set E2)) :=
  memLp_piecewiseBiquadraticTargetFun.toLp piecewiseBiquadraticTargetFun

/-- Almost everywhere on `openUnitSquare2D`, `piecewiseBiquadraticTargetLp` agrees with
`piecewiseBiquadraticTargetFun`. -/
theorem piecewiseBiquadraticTargetLp_ae_eq :
    (piecewiseBiquadraticTargetLp : E2 → ℝ) =ᵐ[volume.restrict (openUnitSquare2D : Set E2)]
      piecewiseBiquadraticTargetFun := memLp_piecewiseBiquadraticTargetFun.coeFn_toLp

/-- Exact squared `L^2((0, 1)^2)` norm `‖piecewiseBiquadraticTargetLp‖^2 = 1 / 100`. -/
theorem norm_sq_piecewiseBiquadraticTargetLp :
    ‖piecewiseBiquadraticTargetLp‖ ^ 2 = 1 / 100 := by
  rw [lp_two_norm_sq_eq_setIntegral]
  have hae : (∫ x in (openUnitSquare2D : Set E2), (piecewiseBiquadraticTargetLp x) ^ 2) =
      ∫ x in (openUnitSquare2D : Set E2), (piecewiseBiquadraticTargetFun x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [piecewiseBiquadraticTargetLp_ae_eq] with x hx; rw [hx]
  rw [hae]
  let e : E2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let g : ℝ × ℝ → ℝ := fun p ↦
    if p.1 ∈ Icc (0 : ℝ) (1 / 2) ∧ p.2 ∈ Icc (0 : ℝ) (1 / 2) then
      ((2 * p.1 - 1) ^ 2 * (2 * p.2 - 1) ^ 2) ^ 2 else 0
  have hpreS : e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = (openUnitSquare2D : Set E2) := by
    ext x; simp [e, mem_openUnitSquare2D_iff]
  have hcomp : ∀ x : E2, (piecewiseBiquadraticTargetFun x) ^ 2 = g (e x) := fun x ↦ by
    simp only [piecewiseBiquadraticTargetFun_def, g, e, MeasurableEquiv.trans_apply,
      MeasurableEquiv.toLp_symm_apply, MeasurableEquiv.finTwoArrow_apply]
    split_ifs <;> simp
  simp_rw [hcomp]; rw [← hpreS, he.setIntegral_preimage_emb e.measurableEmbedding g]
  have hsub : Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
    prod_mono (Ioo_subset_Ioo_right (by norm_num)) (Ioo_subset_Ioo_right (by norm_num))
  have hnull : volume ((Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) \
      (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2))) = 0 := by
    have hdiff : (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) \
        (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2)) ⊆
        ((Icc (0 : ℝ) (1 / 2) \ Ioo (0 : ℝ) (1 / 2)) ×ˢ Icc (0 : ℝ) (1 / 2)) ∪
          (Icc (0 : ℝ) (1 / 2) ×ˢ (Icc (0 : ℝ) (1 / 2) \ Ioo (0 : ℝ) (1 / 2))) := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
      by_cases hx' : x ∈ Ioo (0 : ℝ) (1 / 2)
      · exact Or.inr ⟨hx, hy, fun hy' ↦ hnot ⟨hx', hy'⟩⟩
      · exact Or.inl ⟨⟨hx, hx'⟩, hy⟩
    have hend : volume (Icc (0 : ℝ) (1 / 2) \ Ioo (0 : ℝ) (1 / 2)) = 0 := by
      rw [Set.Icc_sdiff_Ioo_same (by norm_num)]
      exact (Set.Finite.measure_zero (Set.toFinite _) volume)
    refine measure_mono_null hdiff (measure_union_null ?_ ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod, hend, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, hend, mul_zero]
  have hred : (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, g p) =
      ∫ p in Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2),
        (2 * p.1 - 1) ^ 4 * (2 * p.2 - 1) ^ 4 := by
    have hae_eq : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)]
        (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2)).indicator
          (fun p : ℝ × ℝ ↦ (2 * p.1 - 1) ^ 4 * (2 * p.2 - 1) ^ 4) := by
      refine Filter.eventuallyEq_of_mem (s := ((Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) \
          (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2)))ᶜ) ?_ fun p hp ↦ ?_
      · rw [mem_ae_iff, compl_compl]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hnull) bot_le
      · by_cases hIoo : p ∈ Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2)
        · have hIcc := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hIoo
          rw [indicator_of_mem hIoo]; simp only [g, hIcc.1, hIcc.2, and_self, ite_true]; ring
        · rw [indicator_of_notMem hIoo]
          have hnotIcc : ¬ (p.1 ∈ Icc (0 : ℝ) (1 / 2) ∧ p.2 ∈ Icc (0 : ℝ) (1 / 2)) :=
            fun h ↦ hp ⟨h, hIoo⟩
          simp only [g, hnotIcc, ite_false]
    rw [integral_congr_ae hae_eq,
      MeasureTheory.integral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
      Measure.restrict_restrict_of_subset hsub]
  rw [hred, Measure.volume_eq_prod, show (∫ p in Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2),
      (2 * p.1 - 1) ^ 4 * (2 * p.2 - 1) ^ 4 ∂volume.prod volume) =
      (∫ x in Ioo (0 : ℝ) (1 / 2), (2 * x - 1) ^ 4) *
        (∫ y in Ioo (0 : ℝ) (1 / 2), (2 * y - 1) ^ 4) from
    MeasureTheory.setIntegral_prod_mul (fun x : ℝ ↦ (2 * x - 1) ^ 4)
      (fun y : ℝ ↦ (2 * y - 1) ^ 4) (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) (1 / 2))]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1d : (∫ t in (0 : ℝ)..(1 / 2), (2 * t - 1) ^ 4) = 1 / 10 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * (2 * s - 1) ^ 5) ((2 * t - 1) ^ 4) t :=
      fun t _ ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
          simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
        convert ((hd.pow 5).const_mul (1 / 10 : ℝ)) using 1; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ (2 * t - 1) ^ 4) volume 0 (1 / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num
  rw [h1d]; norm_num

/-- Non-degeneracy of the benchmark target state: `piecewiseBiquadraticTargetLp ≠ 0`. -/
theorem piecewiseBiquadraticTargetLp_ne_zero : piecewiseBiquadraticTargetLp ≠ 0 := by
  intro h0
  have hsq := norm_sq_piecewiseBiquadraticTargetLp
  rw [h0, norm_zero] at hsq; norm_num at hsq

end ContinuousControl

/-! ### 2. Discrete Constrained `Q_1` Variational Problem, 3-Block KKT Matrix, and Saddle System -/

section DiscreteKKT

/-- Discrete mass-weighted tracking and control cost functional
`J_h(f_h, u_h) = (1 / 2) * (u_h - u_hat)ᵀ M (u_h - u_hat) + β * f_hᵀ M f_h`. -/
@[expose] def discreteControlCost {I : Type*} [Fintype I] (M : Matrix I I ℝ) (u_hat : I → ℝ)
    (β : ℝ) (f_h u_h : I → ℝ) : ℝ :=
  (1 / 2) * dotProduct (u_h - u_hat) (M *ᵥ (u_h - u_hat)) + β * dotProduct f_h (M *ᵥ f_h)

/-- Definitional formula for `discreteControlCost`. -/
theorem discreteControlCost_def {I : Type*} [Fintype I] (M : Matrix I I ℝ) (u_hat : I → ℝ)
    (β : ℝ) (f_h u_h : I → ℝ) : discreteControlCost M u_hat β f_h u_h =
    (1 / 2) * dotProduct (u_h - u_hat) (M *ᵥ (u_h - u_hat)) + β * dotProduct f_h (M *ᵥ f_h) := rfl

@[simp, grind =]
theorem discreteControlCost_apply {I : Type*} [Fintype I] (M : Matrix I I ℝ) (u_hat : I → ℝ)
    (β : ℝ) (f_h u_h : I → ℝ) : discreteControlCost M u_hat β f_h u_h =
    (1 / 2) * dotProduct (u_h - u_hat) (M *ᵥ (u_h - u_hat)) + β * dotProduct f_h (M *ᵥ f_h) := rfl

/-- Three-block KKT matrix `[[2 β M, 0, -Mᵀ], [0, M, Kᵀ], [-M, K, 0]]` indexed by `I ⊕ I ⊕ I`. -/
@[expose] def control3BlockMatrix {I : Type*} (β : ℝ) (M K : Matrix I I ℝ) :
    Matrix (I ⊕ I ⊕ I) (I ⊕ I ⊕ I) ℝ :=
  (Matrix.fromBlocks3 ((2 * β) • M) 0 (-Mᵀ) 0 M Kᵀ (-M) K 0).reindex
    (Equiv.sumAssoc I I I) (Equiv.sumAssoc I I I)

/-- Definitional formula for `control3BlockMatrix`. -/
theorem control3BlockMatrix_def {I : Type*} (β : ℝ) (M K : Matrix I I ℝ) :
    control3BlockMatrix β M K = (Matrix.fromBlocks3 ((2 * β) • M) 0 (-Mᵀ) 0 M Kᵀ (-M) K 0).reindex
      (Equiv.sumAssoc I I I) (Equiv.sumAssoc I I I) := rfl

/-- Primal block-diagonal mass matrix `A = [[2 β M, 0], [0, M]]` of the distributed-control
saddle-point system. -/
@[expose] def controlPrimalBlock {I : Type*} (β : ℝ) (M : Matrix I I ℝ) :
    Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Matrix.fromBlocks ((2 * β) • M) 0 0 M

/-- Definitional formula for `controlPrimalBlock`. -/
theorem controlPrimalBlock_def {I : Type*} (β : ℝ) (M : Matrix I I ℝ) :
    controlPrimalBlock β M = Matrix.fromBlocks ((2 * β) • M) 0 0 M := rfl

/-- Discrete PDE constraint block `B = [-M, K]` coupling control and state degrees of freedom. -/
@[expose] def controlConstraintBlock {I : Type*} (M K : Matrix I I ℝ) : Matrix I (I ⊕ I) ℝ :=
  Matrix.fromCols (-M) K

/-- Definitional formula for `controlConstraintBlock`. -/
theorem controlConstraintBlock_def {I : Type*} (M K : Matrix I I ℝ) :
    controlConstraintBlock M K = Matrix.fromCols (-M) K := rfl

/-- Unstabilized $2 \times 2$ distributed-control saddle-point matrix
`ℒ_h = [[A, Bᵀ], [B, 0]]` with `A = controlPrimalBlock β M` and `B = controlConstraintBlock M K`. -/
@[expose] def controlSaddleMatrix {I : Type*} (β : ℝ) (M K : Matrix I I ℝ) :
    Matrix ((I ⊕ I) ⊕ I) ((I ⊕ I) ⊕ I) ℝ :=
  Matrix.stabilizedSaddleMatrix (controlPrimalBlock β M) (controlConstraintBlock M K) 0

/-- Definitional formula for `controlSaddleMatrix`. -/
theorem controlSaddleMatrix_def {I : Type*} (β : ℝ) (M K : Matrix I I ℝ) :
    controlSaddleMatrix β M K =
      Matrix.stabilizedSaddleMatrix (controlPrimalBlock β M) (controlConstraintBlock M K) 0 := rfl

/-- `controlSaddleMatrix β M K` agrees identically on `(I ⊕ I) ⊕ I` with the $3 \times 3$ block
assembly `Matrix.fromBlocks3 ((2 * β) • M) 0 (-Mᵀ) 0 M Kᵀ (-M) K 0`. -/
theorem controlSaddleMatrix_eq_fromBlocks3 {I : Type*} (β : ℝ) (M K : Matrix I I ℝ) :
    controlSaddleMatrix β M K = Matrix.fromBlocks3 ((2 * β) • M) 0 (-Mᵀ) 0 M Kᵀ (-M) K 0 := by
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [controlSaddleMatrix_def, controlPrimalBlock_def, controlConstraintBlock_def]

/-- Exact reindexing equivalence from `controlSaddleMatrix β M K` on `(I ⊕ I) ⊕ I` to
`control3BlockMatrix β M K` on `I ⊕ I ⊕ I` along `Equiv.sumAssoc I I I`. -/
theorem controlSaddleMatrix_reindex_sumAssoc {I : Type*} (β : ℝ) (M K : Matrix I I ℝ) :
    (controlSaddleMatrix β M K).reindex (Equiv.sumAssoc I I I) (Equiv.sumAssoc I I I) =
      control3BlockMatrix β M K := by
  rw [controlSaddleMatrix_eq_fromBlocks3, control3BlockMatrix_def]

/-- Inverse reindexing identity recovering `controlSaddleMatrix β M K` from
`control3BlockMatrix β M K` along `(Equiv.sumAssoc I I I).symm`. -/
theorem control3BlockMatrix_reindex_sumAssoc_symm {I : Type*} (β : ℝ) (M K : Matrix I I ℝ) :
    (control3BlockMatrix β M K).reindex (Equiv.sumAssoc I I I).symm (Equiv.sumAssoc I I I).symm =
      controlSaddleMatrix β M K := by
  rw [← controlSaddleMatrix_reindex_sumAssoc]; ext x y; simp

private lemma sumElim3_ext_iff {I α : Type*} {a₁ b₁ a₂ b₂ a₃ b₃ : I → α} :
    Sum.elim (Sum.elim a₁ a₂) a₃ = Sum.elim (Sum.elim b₁ b₂) b₃ ↔
      a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  simp only [← Matrix.vec3_def, Matrix.vec3_ext_iff]

private lemma sumElim3_surjective {I α : Type*} (z : (I ⊕ I) ⊕ I → α) :
    Sum.elim (Sum.elim (fun i ↦ z (Sum.inl (Sum.inl i))) (fun j ↦ z (Sum.inl (Sum.inr j))))
      (fun k ↦ z (Sum.inr k)) = z := by
  simpa only [Matrix.vec3_def] using Matrix.vec3_surjective z

/-- Block matrix-vector action of `controlSaddleMatrix β M K` on `Sum.elim (Sum.elim f_h u_h) τ_h`.
-/
theorem controlSaddleMatrix_mulVec_sumElim {I : Type*} [Fintype I]
    (β : ℝ) (M K : Matrix I I ℝ) (f_h u_h τ_h : I → ℝ) :
    controlSaddleMatrix β M K *ᵥ Sum.elim (Sum.elim f_h u_h) τ_h =
      Sum.elim (Sum.elim ((2 * β) • (M *ᵥ f_h) - Mᵀ *ᵥ τ_h) (M *ᵥ u_h + Kᵀ *ᵥ τ_h))
        (-M *ᵥ f_h + K *ᵥ u_h) := by
  rw [controlSaddleMatrix_eq_fromBlocks3, ← Matrix.vec3_def, Matrix.fromBlocks3_mulVec_vec3,
    Matrix.vec3_def]
  simp [Matrix.smul_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]

/-- Block matrix-vector action of `control3BlockMatrix β M K` on `Sum.elim f_h (Sum.elim u_h τ_h)`.
-/
theorem control3BlockMatrix_mulVec_sumElim {I : Type*} [Fintype I]
    (β : ℝ) (M K : Matrix I I ℝ) (f_h u_h τ_h : I → ℝ) :
    control3BlockMatrix β M K *ᵥ Sum.elim f_h (Sum.elim u_h τ_h) =
      Sum.elim ((2 * β) • (M *ᵥ f_h) - Mᵀ *ᵥ τ_h)
        (Sum.elim (M *ᵥ u_h + Kᵀ *ᵥ τ_h) (-M *ᵥ f_h + K *ᵥ u_h)) := by
  ext (i | (j | k)) <;>
    simp [control3BlockMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      sub_eq_add_neg, Finset.mul_sum, mul_assoc]

private lemma posDef_fromBlocks_zero {n m : Type*} [Finite n] [Finite m]
    {A₁ : Matrix n n ℝ} {A₂ : Matrix m m ℝ} (h₁ : A₁.PosDef) (h₂ : A₂.PosDef) :
    (Matrix.fromBlocks A₁ 0 0 A₂).PosDef := by
  have := Fintype.ofFinite n
  have := Fintype.ofFinite m
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, h₁.isHermitian.eq, h₂.isHermitian.eq,
      Matrix.conjTranspose_zero]
    rfl
  · let x₁ : n → ℝ := x ∘ Sum.inl
    let x₂ : m → ℝ := x ∘ Sum.inr
    have hx_eq : x = Sum.elim x₁ x₂ := by ext (i | j) <;> rfl
    have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra hnot; push Not at hnot; apply hx
      rw [hx_eq, hnot.1, hnot.2]; ext (i | j) <;> rfl
    rw [hx_eq, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      star_trivial]
    have hdot : Sum.elim x₁ x₂ ⬝ᵥ Sum.elim (A₁ *ᵥ x₁) (A₂ *ᵥ x₂) =
        x₁ ⬝ᵥ A₁ *ᵥ x₁ + x₂ ⬝ᵥ A₂ *ᵥ x₂ := by simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    have hnn₁ : 0 ≤ x₁ ⬝ᵥ A₁ *ᵥ x₁ := by
      simpa only [star_trivial] using h₁.posSemidef.dotProduct_mulVec_nonneg x₁
    have hnn₂ : 0 ≤ x₂ ⬝ᵥ A₂ *ᵥ x₂ := by
      simpa only [star_trivial] using h₂.posSemidef.dotProduct_mulVec_nonneg x₂
    rcases hne with hx₁ | hx₂
    · linarith [show 0 < x₁ ⬝ᵥ A₁ *ᵥ x₁ by
        simpa only [star_trivial] using h₁.dotProduct_mulVec_pos hx₁]
    · linarith [show 0 < x₂ ⬝ᵥ A₂ *ᵥ x₂ by
        simpa only [star_trivial] using h₂.dotProduct_mulVec_pos hx₂]

/-- Whenever `M` is symmetric positive definite and `0 < β`, `controlPrimalBlock β M` is symmetric
positive definite. -/
theorem posDef_controlPrimalBlock {I : Type*} [Finite I] {M : Matrix I I ℝ} {β : ℝ}
    (hM : M.PosDef) (hβ : 0 < β) : (controlPrimalBlock β M).PosDef :=
  posDef_fromBlocks_zero (hM.smul (by positivity)) hM

/-- Whenever `M` is symmetric positive definite, `controlConstraintBlock M K = [-M, K]` has full row
rank for every stiffness matrix `K`. -/
theorem hasFullRowRank_controlConstraintBlock {I : Type*} [Fintype I] {M : Matrix I I ℝ}
    (hM : M.PosDef) (K : Matrix I I ℝ) : (controlConstraintBlock M K).HasFullRowRank := by
  classical
  have hnegM : (-M).HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    obtain ⟨u, hu⟩ := hM.isUnit.neg
    intro y; refine ⟨(↑u⁻¹ : Matrix I I ℝ) *ᵥ y, ?_⟩
    change (-M) *ᵥ ((↑u⁻¹ : Matrix I I ℝ) *ᵥ y) = y
    rw [← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  exact hnegM.fromCols_left K

/-- Whenever `M` is symmetric positive definite and `0 < β`, the $2 \times 2$ saddle-point matrix
`controlSaddleMatrix β M K` is invertible (`IsUnit`). -/
theorem isUnit_controlSaddleMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} {β : ℝ} (hM : M.PosDef) (hβ : 0 < β) (K : Matrix I I ℝ) :
    IsUnit (controlSaddleMatrix β M K) :=
  Matrix.isUnit_stabilizedSaddleMatrix_of_hasFullRowRank (posDef_controlPrimalBlock hM hβ)
    Matrix.PosSemidef.zero (hasFullRowRank_controlConstraintBlock hM K)

/-- Whenever `M` is symmetric positive definite and `0 < β`, the 3-block KKT matrix
`control3BlockMatrix β M K` is invertible (`IsUnit`). -/
theorem isUnit_control3BlockMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} {β : ℝ} (hM : M.PosDef) (hβ : 0 < β) (K : Matrix I I ℝ) :
    IsUnit (control3BlockMatrix β M K) := by
  rw [← controlSaddleMatrix_reindex_sumAssoc, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_controlSaddleMatrix hM hβ K

/-- Unique solvability of the discrete distributed-control saddle-point linear system
`controlSaddleMatrix β M K *ᵥ z = b_h` for every right-hand side `b_h`. -/
theorem existsUnique_controlSaddleMatrix_mulVec {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} {β : ℝ} (hM : M.PosDef) (hβ : 0 < β) (K : Matrix I I ℝ)
    (b_h : (I ⊕ I) ⊕ I → ℝ) :
    ∃! z : (I ⊕ I) ⊕ I → ℝ, controlSaddleMatrix β M K *ᵥ z = b_h := by
  classical
  obtain ⟨U, hU⟩ := isUnit_controlSaddleMatrix hM hβ K
  refine ⟨(↑U⁻¹ : Matrix ((I ⊕ I) ⊕ I) ((I ⊕ I) ⊕ I) ℝ) *ᵥ b_h, ?_, fun z hz ↦ ?_⟩
  · dsimp only; rw [← hU, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · rw [← hz, ← hU, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

private lemma symm_of_posDef {I : Type*} {M : Matrix I I ℝ} (hM : M.PosDef) : Mᵀ = M := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq

private lemma dotProduct_symm_mulVec {I : Type*} [Fintype I] {M : Matrix I I ℝ}
    (hM : Mᵀ = M) (v w : I → ℝ) : v ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

private lemma quadForm_add_expand {I : Type*} [Fintype I] {M : Matrix I I ℝ}
    (hM : Mᵀ = M) (v δ : I → ℝ) :
    (v + δ) ⬝ᵥ M *ᵥ (v + δ) = v ⬝ᵥ M *ᵥ v + 2 * (δ ⬝ᵥ M *ᵥ v) + δ ⬝ᵥ M *ᵥ δ := by
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_symm_mulVec hM v δ]; ring

private lemma discreteControlCost_increment_of_feasible {I : Type*} [Fintype I]
    {M K : Matrix I I ℝ} (hM : Mᵀ = M) (u_hat c_h : I → ℝ) (β : ℝ) {f_h u_h f u : I → ℝ}
    (hfeas₀ : -M *ᵥ f_h + K *ᵥ u_h = c_h) (hfeas : -M *ᵥ f + K *ᵥ u = c_h) :
    discreteControlCost M u_hat β f u - discreteControlCost M u_hat β f_h u_h =
      (u - u_h) ⬝ᵥ (M *ᵥ (u_h - u_hat) + (2 * β) • (Kᵀ *ᵥ f_h)) +
        (1 / 2) * ((u - u_h) ⬝ᵥ M *ᵥ (u - u_h)) + β * ((f - f_h) ⬝ᵥ M *ᵥ (f - f_h)) := by
  have hMδf : M *ᵥ (f - f_h) = K *ᵥ (u - u_h) := by
    have hdiff : (-M *ᵥ f + K *ᵥ u) - (-M *ᵥ f_h + K *ᵥ u_h) = 0 := by rw [hfeas, hfeas₀, sub_self]
    rw [Matrix.neg_mulVec, Matrix.neg_mulVec] at hdiff
    calc M *ᵥ (f - f_h) = M *ᵥ f - M *ᵥ f_h := Matrix.mulVec_sub M f f_h
      _ = K *ᵥ u - K *ᵥ u_h := by
          ext i; have hi := congrFun hdiff i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
      _ = K *ᵥ (u - u_h) := (Matrix.mulVec_sub K u u_h).symm
  have hu_split : u - u_hat = (u_h - u_hat) + (u - u_h) := by abel
  have hf_split : f = f_h + (f - f_h) := (add_sub_cancel f_h f).symm
  have hq₁ := quadForm_add_expand hM (u_h - u_hat) (u - u_h)
  have hq₂ := quadForm_add_expand hM f_h (f - f_h)
  rw [← hu_split] at hq₁; rw [← hf_split] at hq₂
  have hcross : (f - f_h) ⬝ᵥ M *ᵥ f_h = (u - u_h) ⬝ᵥ (Kᵀ *ᵥ f_h) := by
    rw [dotProduct_symm_mulVec hM (f - f_h) f_h, hMδf, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose, dotProduct_comm]
  rw [discreteControlCost_def, discreteControlCost_def, hq₁, hq₂, hcross, dotProduct_add,
    dotProduct_smul, smul_eq_mul]; ring

/-- **Strict global optimality of a discrete KKT solution**: if `(f_h, u_h, τ_h)` solves the
saddle-point KKT system for `b_h = Sum.elim (Sum.elim 0 (M *ᵥ u_hat)) c_h` under `M.PosDef` and
`0 < β`, then any distinct feasible pair `(f, u) ≠ (f_h, u_h)` has strictly larger discrete cost.
-/
theorem discreteControlCost_lt_of_kkt {I : Type*} [Fintype I] {M K : Matrix I I ℝ}
    {β : ℝ} (hM : M.PosDef) (hβ : 0 < β) {u_hat c_h f_h u_h τ_h f u : I → ℝ}
    (hkkt : controlSaddleMatrix β M K *ᵥ Sum.elim (Sum.elim f_h u_h) τ_h =
      Sum.elim (Sum.elim (0 : I → ℝ) (M *ᵥ u_hat)) c_h)
    (hfeas : -M *ᵥ f + K *ᵥ u = c_h) (hne : (f, u) ≠ (f_h, u_h)) :
    discreteControlCost M u_hat β f_h u_h < discreteControlCost M u_hat β f u := by
  rw [controlSaddleMatrix_mulVec_sumElim] at hkkt
  rcases sumElim3_ext_iff.mp hkkt with ⟨heq₁, heq₂, heq₃⟩
  have hsymm := symm_of_posDef hM
  have hτ : τ_h = (2 * β) • f_h := hM.mulVec_injective <| by
    rw [Matrix.mulVec_smul]; rw [hsymm] at heq₁; exact (sub_eq_zero.mp heq₁).symm
  have hgrad : M *ᵥ (u_h - u_hat) + (2 * β) • (Kᵀ *ᵥ f_h) = 0 := by
    rw [hτ, Matrix.mulVec_smul] at heq₂; rw [Matrix.mulVec_sub]; ext i
    have hi := congrFun heq₂ i; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hinc := discreteControlCost_increment_of_feasible hsymm u_hat c_h β heq₃ hfeas
  rw [hgrad, dotProduct_zero, zero_add] at hinc
  have hnn_u : 0 ≤ (u - u_h) ⬝ᵥ M *ᵥ (u - u_h) := by
    simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (u - u_h)
  have hnn_f : 0 ≤ (f - f_h) ⬝ᵥ M *ᵥ (f - f_h) := by
    simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (f - f_h)
  have hne_or : f - f_h ≠ 0 ∨ u - u_h ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hne (Prod.ext (sub_eq_zero.mp hboth.1) (sub_eq_zero.mp hboth.2))
  rcases hne_or with hdf | hdu
  · have hpf : 0 < (f - f_h) ⬝ᵥ M *ᵥ (f - f_h) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hdf
    linarith [mul_pos hβ hpf]
  · have hpu : 0 < (u - u_h) ⬝ᵥ M *ᵥ (u - u_h) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hdu
    linarith [mul_nonneg hβ.le hnn_f]

/-- **Exact KKT optimality theorem (saddle-point form)**: for `M.PosDef`, `0 < β`, and right-hand
side `b_h = Sum.elim (Sum.elim 0 (M *ᵥ u_hat)) c_h`, `(f_h, u_h, τ_h)` solves
`controlSaddleMatrix β M K *ᵥ Sum.elim (Sum.elim f_h u_h) τ_h = b_h` if and only if
`τ_h = (2 * β) • f_h`, `-M *ᵥ f_h + K *ᵥ u_h = c_h`, and `(f_h, u_h)` globally minimizes
`discreteControlCost M u_hat β` over `{ (f, u) | -M *ᵥ f + K *ᵥ u = c_h }`. -/
theorem controlSaddleMatrix_kkt_iff {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} {β : ℝ} (hM : M.PosDef) (hβ : 0 < β) (K : Matrix I I ℝ)
    (u_hat c_h f_h u_h τ_h : I → ℝ) :
    controlSaddleMatrix β M K *ᵥ Sum.elim (Sum.elim f_h u_h) τ_h =
      Sum.elim (Sum.elim (0 : I → ℝ) (M *ᵥ u_hat)) c_h ↔
      τ_h = (2 * β) • f_h ∧ -M *ᵥ f_h + K *ᵥ u_h = c_h ∧
        ∀ f u : I → ℝ, -M *ᵥ f + K *ᵥ u = c_h →
          discreteControlCost M u_hat β f_h u_h ≤ discreteControlCost M u_hat β f u := by
  refine ⟨fun hkkt ↦ ?_, fun ⟨hτ, hfeas, hmin⟩ ↦ ?_⟩
  · have hkkt' := hkkt; rw [controlSaddleMatrix_mulVec_sumElim] at hkkt'
    rcases sumElim3_ext_iff.mp hkkt' with ⟨heq₁, _, heq₃⟩
    have hτ : τ_h = (2 * β) • f_h := hM.mulVec_injective <| by
      rw [Matrix.mulVec_smul]; rw [symm_of_posDef hM] at heq₁; exact (sub_eq_zero.mp heq₁).symm
    refine ⟨hτ, heq₃, fun f u hfu ↦ ?_⟩
    by_cases hne : (f, u) = (f_h, u_h)
    · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩; exact le_rfl
    · exact (discreteControlCost_lt_of_kkt hM hβ hkkt hfu hne).le
  · obtain ⟨zStar, hzStar, _⟩ := existsUnique_controlSaddleMatrix_mulVec hM hβ K
      (Sum.elim (Sum.elim (0 : I → ℝ) (M *ᵥ u_hat)) c_h)
    let fStar : I → ℝ := fun i ↦ zStar (Sum.inl (Sum.inl i))
    let uStar : I → ℝ := fun j ↦ zStar (Sum.inl (Sum.inr j))
    let τStar : I → ℝ := fun k ↦ zStar (Sum.inr k)
    have hz_eq : Sum.elim (Sum.elim fStar uStar) τStar = zStar := sumElim3_surjective zStar
    rw [← hz_eq] at hzStar
    have hstar_ext : (2 * β) • (M *ᵥ fStar) - Mᵀ *ᵥ τStar = 0 ∧
        -M *ᵥ fStar + K *ᵥ uStar = c_h := by
      have h' := hzStar; rw [controlSaddleMatrix_mulVec_sumElim] at h'
      rcases sumElim3_ext_iff.mp h' with ⟨h₁, _, h₃⟩; exact ⟨h₁, h₃⟩
    have hτStar : τStar = (2 * β) • fStar := hM.mulVec_injective <| by
      rw [Matrix.mulVec_smul]
      have h₁ := hstar_ext.1; rw [symm_of_posDef hM] at h₁; exact (sub_eq_zero.mp h₁).symm
    have heq_pair : (f_h, u_h) = (fStar, uStar) := by
      by_contra hne
      exact not_le_of_gt (discreteControlCost_lt_of_kkt hM hβ hzStar hfeas hne)
        (hmin fStar uStar hstar_ext.2)
    rcases Prod.mk.inj heq_pair with ⟨rfl, rfl⟩; rw [hτ, ← hτStar]; exact hzStar

/-- **Primal KKT multiplier characterization**: `(f_h, u_h)` admits a Lagrange multiplier `τ_h`
solving the discrete saddle-point KKT system if and only if `-M *ᵥ f_h + K *ᵥ u_h = c_h` and
`(f_h, u_h)` globally minimizes `discreteControlCost M u_hat β` over the constrained subspace. -/
theorem exists_lagrangeMultiplier_controlSaddleMatrix_iff {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} {β : ℝ} (hM : M.PosDef) (hβ : 0 < β) (K : Matrix I I ℝ)
    (u_hat c_h f_h u_h : I → ℝ) :
    (∃ τ_h : I → ℝ, controlSaddleMatrix β M K *ᵥ Sum.elim (Sum.elim f_h u_h) τ_h =
      Sum.elim (Sum.elim (0 : I → ℝ) (M *ᵥ u_hat)) c_h) ↔
      -M *ᵥ f_h + K *ᵥ u_h = c_h ∧
        ∀ f u : I → ℝ, -M *ᵥ f + K *ᵥ u = c_h →
          discreteControlCost M u_hat β f_h u_h ≤ discreteControlCost M u_hat β f u :=
  ⟨fun ⟨τ_h, hkkt⟩ ↦ ((controlSaddleMatrix_kkt_iff hM hβ K u_hat c_h f_h u_h τ_h).mp hkkt).2,
    fun ⟨hfeas, hmin⟩ ↦ ⟨(2 * β) • f_h,
      (controlSaddleMatrix_kkt_iff hM hβ K u_hat c_h f_h u_h ((2 * β) • f_h)).mpr
        ⟨rfl, hfeas, hmin⟩⟩⟩

/-- **Exact KKT optimality theorem (3-block form on `I ⊕ I ⊕ I`)**: equivalent characterization for
`control3BlockMatrix β M K *ᵥ Sum.elim f_h (Sum.elim u_h τ_h)` equal to
`Sum.elim 0 (Sum.elim (M *ᵥ u_hat) c_h)`. -/
theorem control3BlockMatrix_kkt_iff {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} {β : ℝ} (hM : M.PosDef) (hβ : 0 < β) (K : Matrix I I ℝ)
    (u_hat c_h f_h u_h τ_h : I → ℝ) :
    control3BlockMatrix β M K *ᵥ Sum.elim f_h (Sum.elim u_h τ_h) =
      Sum.elim (0 : I → ℝ) (Sum.elim (M *ᵥ u_hat) c_h) ↔
      τ_h = (2 * β) • f_h ∧ -M *ᵥ f_h + K *ᵥ u_h = c_h ∧
        ∀ f u : I → ℝ, -M *ᵥ f + K *ᵥ u = c_h →
          discreteControlCost M u_hat β f_h u_h ≤ discreteControlCost M u_hat β f u := by
  have hequiv : control3BlockMatrix β M K *ᵥ Sum.elim f_h (Sum.elim u_h τ_h) =
      Sum.elim (0 : I → ℝ) (Sum.elim (M *ᵥ u_hat) c_h) ↔
      controlSaddleMatrix β M K *ᵥ Sum.elim (Sum.elim f_h u_h) τ_h =
        Sum.elim (Sum.elim (0 : I → ℝ) (M *ᵥ u_hat)) c_h := by
    rw [control3BlockMatrix_mulVec_sumElim, controlSaddleMatrix_mulVec_sumElim]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext ((i | j) | k)
      · exact congrFun h (Sum.inl i)
      · exact congrFun h (Sum.inr (Sum.inl j))
      · exact congrFun h (Sum.inr (Sum.inr k))
    · ext (i | (j | k))
      · exact congrFun h (Sum.inl (Sum.inl i))
      · exact congrFun h (Sum.inl (Sum.inr j))
      · exact congrFun h (Sum.inr k)
  rw [hequiv]; exact controlSaddleMatrix_kkt_iff hM hβ K u_hat c_h f_h u_h τ_h

/-- Existence and uniqueness of the discrete constrained optimal control-state pair `(f_h, u_h)`
for any symmetric positive definite mass matrix `M`, stiffness matrix `K`, and `0 < β`. -/
theorem existsUnique_discreteOptimalControlPair {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} {β : ℝ} (hM : M.PosDef) (hβ : 0 < β) (K : Matrix I I ℝ)
    (u_hat c_h : I → ℝ) :
    ∃! p : (I → ℝ) × (I → ℝ),
      -M *ᵥ p.1 + K *ᵥ p.2 = c_h ∧
        ∀ f u : I → ℝ, -M *ᵥ f + K *ᵥ u = c_h →
          discreteControlCost M u_hat β p.1 p.2 ≤ discreteControlCost M u_hat β f u := by
  obtain ⟨zStar, hzStar, hzUniq⟩ := existsUnique_controlSaddleMatrix_mulVec hM hβ K
    (Sum.elim (Sum.elim (0 : I → ℝ) (M *ᵥ u_hat)) c_h)
  let fStar : I → ℝ := fun i ↦ zStar (Sum.inl (Sum.inl i))
  let uStar : I → ℝ := fun j ↦ zStar (Sum.inl (Sum.inr j))
  let τStar : I → ℝ := fun k ↦ zStar (Sum.inr k)
  have hz_eq : Sum.elim (Sum.elim fStar uStar) τStar = zStar := sumElim3_surjective zStar
  rw [← hz_eq] at hzStar
  rcases (controlSaddleMatrix_kkt_iff hM hβ K u_hat c_h fStar uStar τStar).mp hzStar with
    ⟨_, hfeasStar, hminStar⟩
  refine ⟨(fStar, uStar), ⟨hfeasStar, hminStar⟩, ?_⟩
  rintro ⟨f_h, u_h⟩ ⟨hfeas, hmin⟩
  have hkkt := (controlSaddleMatrix_kkt_iff hM hβ K u_hat c_h f_h u_h ((2 * β) • f_h)).mpr
    ⟨rfl, hfeas, hmin⟩
  have hvec_eq := (hzUniq _ hkkt).trans (hzUniq _ hzStar).symm
  rcases sumElim3_ext_iff.mp hvec_eq with ⟨hf, hu, _⟩; exact Prod.ext hf hu

/-- Concrete uniform-grid two-dimensional $Q_1$ bilinear finite-element saddle-point matrix
assembled from `Matrix.q1Mass2D m h` and `Matrix.q1Stiffness2D m h`. -/
@[expose] def q1ControlSaddleMatrix (m : ℕ) (h β : ℝ) :
    Matrix (((Fin m × Fin m) ⊕ (Fin m × Fin m)) ⊕ (Fin m × Fin m))
      (((Fin m × Fin m) ⊕ (Fin m × Fin m)) ⊕ (Fin m × Fin m)) ℝ :=
  controlSaddleMatrix β (Matrix.q1Mass2D m h) (Matrix.q1Stiffness2D m h)

/-- Definitional formula for `q1ControlSaddleMatrix`. -/
theorem q1ControlSaddleMatrix_def (m : ℕ) (h β : ℝ) : q1ControlSaddleMatrix m h β =
    controlSaddleMatrix β (Matrix.q1Mass2D m h) (Matrix.q1Stiffness2D m h) := rfl

/-- `q1ControlSaddleMatrix m h β` is nonsingular (`IsUnit`) for every interior grid count `m : ℕ`,
mesh size `0 < h`, and regularization parameter `0 < β`. -/
theorem isUnit_q1ControlSaddleMatrix (m : ℕ) {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) :
    IsUnit (q1ControlSaddleMatrix m h β) :=
  isUnit_controlSaddleMatrix (Matrix.posDef_q1Mass2D m hh) hβ (Matrix.q1Stiffness2D m h)

end DiscreteKKT

/-! ### 3. Relaxation Error Propagation, Braess–Sarazin Preconditioners, and Sign Counterexample -/

section RelaxationAndBSR

/-- Repaired stationary preconditioned relaxation step
`z ↦ z + ω • (K_inv *ᵥ (b - L *ᵥ z))` for the linear system `L *ᵥ z = b`. -/
@[expose] def relaxationStep {J : Type*} [Fintype J] (L K_inv : Matrix J J ℝ) (ω : ℝ)
    (b z : J → ℝ) : J → ℝ := z + ω • (K_inv *ᵥ (b - L *ᵥ z))

/-- Definitional formula for `relaxationStep`. -/
theorem relaxationStep_def {J : Type*} [Fintype J] (L K_inv : Matrix J J ℝ) (ω : ℝ)
    (b z : J → ℝ) : relaxationStep L K_inv ω b z = z + ω • (K_inv *ᵥ (b - L *ᵥ z)) := rfl

/-- Error-propagation matrix `S = I - ω • (K_inv * L)` of `relaxationStep`. -/
@[expose] def relaxationErrorMatrix {J : Type*} [Fintype J] [DecidableEq J]
    (L K_inv : Matrix J J ℝ) (ω : ℝ) : Matrix J J ℝ := 1 - ω • (K_inv * L)

/-- Definitional formula for `relaxationErrorMatrix`. -/
theorem relaxationErrorMatrix_def {J : Type*} [Fintype J] [DecidableEq J]
    (L K_inv : Matrix J J ℝ) (ω : ℝ) :
    relaxationErrorMatrix L K_inv ω = 1 - ω • (K_inv * L) := rfl

/-- Exact error-propagation identity `z_star - relaxationStep L K_inv ω b z = S *ᵥ (z_star - z)`
for any exact solution `L *ᵥ z_star = b`. -/
theorem sub_relaxationStep_eq_errorMatrix_mulVec {J : Type*} [Fintype J] [DecidableEq J]
    (L K_inv : Matrix J J ℝ) (ω : ℝ) {b z_star : J → ℝ} (hz : L *ᵥ z_star = b) (z : J → ℝ) :
    z_star - relaxationStep L K_inv ω b z =
      relaxationErrorMatrix L K_inv ω *ᵥ (z_star - z) := by
  rw [relaxationStep_def, ← hz, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    relaxationErrorMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]; abel

/-- Negated error-propagation identity `relaxationStep L K_inv ω b z - z_star = S *ᵥ (z - z_star)`
for any exact solution `L *ᵥ z_star = b`. -/
theorem relaxationStep_sub_eq_errorMatrix_mulVec {J : Type*} [Fintype J] [DecidableEq J]
    (L K_inv : Matrix J J ℝ) (ω : ℝ) {b z_star : J → ℝ} (hz : L *ᵥ z_star = b) (z : J → ℝ) :
    relaxationStep L K_inv ω b z - z_star =
      relaxationErrorMatrix L K_inv ω *ᵥ (z - z_star) := by
  have h := congrArg Neg.neg (sub_relaxationStep_eq_errorMatrix_mulVec L K_inv ω hz z)
  rwa [neg_sub, ← Matrix.mulVec_neg, neg_sub] at h

/-- Literal minus-sign relaxation step `z ↦ z - ω • (K_inv *ᵥ (b - L *ᵥ z))`. -/
@[expose] def relaxationStepLiteralMinus {J : Type*} [Fintype J] (L K_inv : Matrix J J ℝ) (ω : ℝ)
    (b z : J → ℝ) : J → ℝ := z - ω • (K_inv *ᵥ (b - L *ᵥ z))

/-- Definitional formula for `relaxationStepLiteralMinus`. -/
theorem relaxationStepLiteralMinus_def {J : Type*} [Fintype J] (L K_inv : Matrix J J ℝ) (ω : ℝ)
    (b z : J → ℝ) :
    relaxationStepLiteralMinus L K_inv ω b z = z - ω • (K_inv *ᵥ (b - L *ᵥ z)) := rfl

/-- For any exact solution `L *ᵥ z_star = b`, `relaxationStepLiteralMinus` propagates the error
`z_star - z` by `1 + ω • (K_inv * L)` rather than `1 - ω • (K_inv * L)`. -/
theorem sub_relaxationStepLiteralMinus_eq {J : Type*} [Fintype J] [DecidableEq J]
    (L K_inv : Matrix J J ℝ) (ω : ℝ) {b z_star : J → ℝ} (hz : L *ᵥ z_star = b) (z : J → ℝ) :
    z_star - relaxationStepLiteralMinus L K_inv ω b z =
      (1 + ω • (K_inv * L)) *ᵥ (z_star - z) := by
  rw [relaxationStepLiteralMinus_def, ← hz, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]; abel

/-- Negated error-propagation identity for `relaxationStepLiteralMinus`. -/
theorem relaxationStepLiteralMinus_sub_eq {J : Type*} [Fintype J] [DecidableEq J]
    (L K_inv : Matrix J J ℝ) (ω : ℝ) {b z_star : J → ℝ} (hz : L *ᵥ z_star = b) (z : J → ℝ) :
    relaxationStepLiteralMinus L K_inv ω b z - z_star =
      (1 + ω • (K_inv * L)) *ᵥ (z - z_star) := by
  have h := congrArg Neg.neg (sub_relaxationStepLiteralMinus_eq L K_inv ω hz z)
  rwa [neg_sub, ← Matrix.mulVec_neg, neg_sub] at h

/-! #### General Braess–Sarazin Preconditioner and Two-Stage Schur Solve -/

/-- General Braess–Sarazin saddle-point preconditioner `[[α • C, Bᵀ], [B, 0]]`. -/
@[expose] def bsrPreconditioner {I : Type*} (α : ℝ) (C : Matrix (I ⊕ I) (I ⊕ I) ℝ)
    (B : Matrix I (I ⊕ I) ℝ) : Matrix ((I ⊕ I) ⊕ I) ((I ⊕ I) ⊕ I) ℝ :=
  Matrix.stabilizedSaddleMatrix (α • C) B 0

/-- Definitional formula for `bsrPreconditioner`. -/
theorem bsrPreconditioner_def {I : Type*} (α : ℝ) (C : Matrix (I ⊕ I) (I ⊕ I) ℝ)
    (B : Matrix I (I ⊕ I) ℝ) :
    bsrPreconditioner α C B = Matrix.stabilizedSaddleMatrix (α • C) B 0 := rfl

/-- `bsrPreconditioner α C B` is nonsingular (`IsUnit`) whenever `0 < α`, `C` is symmetric positive
definite, and `B` has full row rank. -/
theorem isUnit_bsrPreconditioner {I : Type*} [Fintype I] [DecidableEq I]
    {α : ℝ} {C : Matrix (I ⊕ I) (I ⊕ I) ℝ} {B : Matrix I (I ⊕ I) ℝ}
    (hα : 0 < α) (hC : C.PosDef) (hB : B.HasFullRowRank) :
    IsUnit (bsrPreconditioner α C B) :=
  Matrix.isUnit_stabilizedSaddleMatrix_of_hasFullRowRank (hC.smul hα) Matrix.PosSemidef.zero hB

/-- **Two-stage Braess–Sarazin Schur-complement equivalence**: for `α ≠ 0` and invertible `C`,
`(δx, δy)` solves `bsrPreconditioner α C B *ᵥ Sum.elim δx δy = Sum.elim r_x r_y` if and only if
`(B * C⁻¹ * Bᵀ) *ᵥ δy = (B * C⁻¹) *ᵥ r_x - α • r_y` and `δx = α⁻¹ • (C⁻¹ *ᵥ (r_x - Bᵀ *ᵥ δy))`. -/
theorem bsrPreconditioner_mulVec_eq_iff_twoStage {I : Type*} [Fintype I] [DecidableEq I]
    {α : ℝ} {C : Matrix (I ⊕ I) (I ⊕ I) ℝ} (B : Matrix I (I ⊕ I) ℝ)
    (hα : α ≠ 0) (hC : IsUnit C) (δx r_x : I ⊕ I → ℝ) (δy r_y : I → ℝ) :
    bsrPreconditioner α C B *ᵥ Sum.elim δx δy = Sum.elim r_x r_y ↔
      (B * C⁻¹ * Bᵀ) *ᵥ δy = (B * C⁻¹) *ᵥ r_x - α • r_y ∧
        δx = α⁻¹ • (C⁻¹ *ᵥ (r_x - Bᵀ *ᵥ δy)) := by
  have hdetC : IsUnit C.det := C.isUnit_iff_isUnit_det.mp hC
  have hCCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hdetC
  have hCinvC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hdetC
  rw [bsrPreconditioner_def, Matrix.stabilizedSaddleMatrix_mulVec_sumElim, Matrix.zero_mulVec,
    sub_zero, Matrix.smul_mulVec]
  have hsum_inj : Sum.elim (α • (C *ᵥ δx) + Bᵀ *ᵥ δy) (B *ᵥ δx) = Sum.elim r_x r_y ↔
      α • (C *ᵥ δx) + Bᵀ *ᵥ δy = r_x ∧ B *ᵥ δx = r_y :=
    ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
      fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  rw [hsum_inj]
  have hdx_iff : α • (C *ᵥ δx) + Bᵀ *ᵥ δy = r_x ↔
      δx = α⁻¹ • (C⁻¹ *ᵥ (r_x - Bᵀ *ᵥ δy)) := by
    refine ⟨fun h₁ ↦ ?_, fun h₁ ↦ ?_⟩
    · have hCδx : C *ᵥ δx = α⁻¹ • (r_x - Bᵀ *ᵥ δy) := by
        rw [← eq_sub_of_add_eq h₁, smul_smul, inv_mul_cancel₀ hα, one_smul]
      calc δx = (C⁻¹ * C) *ᵥ δx := by rw [hCinvC, Matrix.one_mulVec]
        _ = C⁻¹ *ᵥ (C *ᵥ δx) := by rw [Matrix.mulVec_mulVec]
        _ = α⁻¹ • (C⁻¹ *ᵥ (r_x - Bᵀ *ᵥ δy)) := by rw [hCδx, Matrix.mulVec_smul]
    · rw [h₁, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCCinv, Matrix.one_mulVec,
        smul_smul, mul_inv_cancel₀ hα, one_smul, sub_add_cancel]
  rw [hdx_iff]
  have hexpand : B *ᵥ (C⁻¹ *ᵥ (r_x - Bᵀ *ᵥ δy)) =
      (B * C⁻¹) *ᵥ r_x - (B * C⁻¹ * Bᵀ) *ᵥ δy := by
    calc B *ᵥ (C⁻¹ *ᵥ (r_x - Bᵀ *ᵥ δy))
        = B *ᵥ (C⁻¹ *ᵥ r_x - C⁻¹ *ᵥ (Bᵀ *ᵥ δy)) := by rw [Matrix.mulVec_sub]
      _ = B *ᵥ (C⁻¹ *ᵥ r_x) - B *ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ δy)) := Matrix.mulVec_sub _ _ _
      _ = (B * C⁻¹) *ᵥ r_x - ((B * C⁻¹) * Bᵀ) *ᵥ δy := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  refine ⟨fun ⟨hdx, hBdx⟩ ↦ ⟨?_, hdx⟩, fun ⟨hschur, hdx⟩ ↦ ⟨hdx, ?_⟩⟩
  · have hB_eq : B *ᵥ (C⁻¹ *ᵥ (r_x - Bᵀ *ᵥ δy)) = α • r_y := by
      rw [hdx, Matrix.mulVec_smul] at hBdx; rw [← hBdx, smul_smul, mul_inv_cancel₀ hα, one_smul]
    rw [hexpand] at hB_eq
    ext j; have hj := congrFun hB_eq j; simp only [Pi.sub_apply] at hj ⊢; linarith
  · rw [hdx, Matrix.mulVec_smul, hexpand, hschur, sub_sub_cancel,
      smul_smul, inv_mul_cancel₀ hα, one_smul]

/-! #### Stiffness-Based and Diagonal-Mass Jacobi Specializations -/

/-- Stiffness-based inverse primal block approximation
`C_f⁻¹ = [[(1 / (2 * β)) • A_fd, 0], [0, A_fd]]`. -/
@[expose] def stiffnessApproxInv {I : Type*} (β : ℝ) (A_fd : Matrix I I ℝ) :
    Matrix (I ⊕ I) (I ⊕ I) ℝ := Matrix.fromBlocks ((1 / (2 * β)) • A_fd) 0 0 A_fd

/-- Definitional formula for `stiffnessApproxInv`. -/
theorem stiffnessApproxInv_def {I : Type*} (β : ℝ) (A_fd : Matrix I I ℝ) :
    stiffnessApproxInv β A_fd = Matrix.fromBlocks ((1 / (2 * β)) • A_fd) 0 0 A_fd := rfl

/-- Primal block `C_f = [[(2 * β) • A_fd⁻¹, 0], [0, A_fd⁻¹]]` whose inverse is
`stiffnessApproxInv β A_fd`. -/
@[expose] def stiffnessApproxBlock {I : Type*} [Fintype I] [DecidableEq I] (β : ℝ)
    (A_fd : Matrix I I ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Matrix.fromBlocks ((2 * β) • A_fd⁻¹) 0 0 A_fd⁻¹

/-- Definitional formula for `stiffnessApproxBlock`. -/
theorem stiffnessApproxBlock_def {I : Type*} [Fintype I] [DecidableEq I] (β : ℝ)
    (A_fd : Matrix I I ℝ) :
    stiffnessApproxBlock β A_fd = Matrix.fromBlocks ((2 * β) • A_fd⁻¹) 0 0 A_fd⁻¹ := rfl

/-- Stiffness-based Braess–Sarazin preconditioner `K_f = [[α • C_f, Bᵀ], [B, 0]]` with
`B = controlConstraintBlock M K`. -/
@[expose] def stiffnessBSRPrecond {I : Type*} [Fintype I] [DecidableEq I] (α β : ℝ)
    (M K A_fd : Matrix I I ℝ) : Matrix ((I ⊕ I) ⊕ I) ((I ⊕ I) ⊕ I) ℝ :=
  bsrPreconditioner α (stiffnessApproxBlock β A_fd) (controlConstraintBlock M K)

/-- Definitional formula for `stiffnessBSRPrecond`. -/
theorem stiffnessBSRPrecond_def {I : Type*} [Fintype I] [DecidableEq I] (α β : ℝ)
    (M K A_fd : Matrix I I ℝ) : stiffnessBSRPrecond α β M K A_fd =
      bsrPreconditioner α (stiffnessApproxBlock β A_fd) (controlConstraintBlock M K) := rfl

/-- Exact inverse identity `(stiffnessApproxBlock β A_fd)⁻¹ = stiffnessApproxInv β A_fd` for
`0 < β` and invertible `A_fd`. -/
theorem inv_stiffnessApproxBlock {I : Type*} [Fintype I] [DecidableEq I]
    {β : ℝ} {A_fd : Matrix I I ℝ} (hβ : 0 < β) (hA : IsUnit A_fd) :
    (stiffnessApproxBlock β A_fd)⁻¹ = stiffnessApproxInv β A_fd := by
  have h2β : 2 * β ≠ 0 := by positivity
  have hAinv : A_fd⁻¹ * A_fd = 1 :=
    Matrix.nonsing_inv_mul A_fd (A_fd.isUnit_iff_isUnit_det.mp hA)
  refine Matrix.inv_eq_right_inv ?_
  rw [stiffnessApproxBlock_def, stiffnessApproxInv_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hAinv, smul_mul_smul_comm,
    one_div, mul_inv_cancel₀ h2β, one_smul, Matrix.fromBlocks_one]

/-- **Matrix-inversion-free Schur complement formula**: for any `β : ℝ` and `M, K, A_fd`,
`controlConstraintBlock M K * stiffnessApproxInv β A_fd * (controlConstraintBlock M K)ᵀ =
(1 / (2 * β)) • (M * A_fd * Mᵀ) + K * A_fd * Kᵀ`. -/
theorem schur_stiffnessApproxInv {I : Type*} [Fintype I] (β : ℝ) (M K A_fd : Matrix I I ℝ) :
    controlConstraintBlock M K * stiffnessApproxInv β A_fd * (controlConstraintBlock M K)ᵀ =
      (1 / (2 * β)) • (M * A_fd * Mᵀ) + K * A_fd * Kᵀ := by
  have hstep₁ : ∀ B₁ B₂ D₁ D₂ : Matrix I I ℝ,
      Matrix.fromCols B₁ B₂ * Matrix.fromBlocks D₁ 0 0 D₂ =
        Matrix.fromCols (B₁ * D₁) (B₂ * D₂) := fun B₁ B₂ D₁ D₂ ↦ by
    ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hstep₂ : ∀ X₁ X₂ B₁ B₂ : Matrix I I ℝ,
      Matrix.fromCols X₁ X₂ * (Matrix.fromCols B₁ B₂)ᵀ = X₁ * B₁ᵀ + X₂ * B₂ᵀ := fun _ _ _ _ ↦ by
    ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [controlConstraintBlock_def, stiffnessApproxInv_def, hstep₁, hstep₂]
  simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Exact Schur-complement formula for `(stiffnessApproxBlock β A_fd)⁻¹` when `0 < β` and
`IsUnit A_fd`. -/
theorem schur_stiffnessApproxBlock {I : Type*} [Fintype I] [DecidableEq I]
    {β : ℝ} {A_fd : Matrix I I ℝ} (hβ : 0 < β) (hA : IsUnit A_fd) (M K : Matrix I I ℝ) :
    controlConstraintBlock M K * (stiffnessApproxBlock β A_fd)⁻¹ *
        (controlConstraintBlock M K)ᵀ =
      (1 / (2 * β)) • (M * A_fd * Mᵀ) + K * A_fd * Kᵀ := by
  rw [inv_stiffnessApproxBlock hβ hA, schur_stiffnessApproxInv]

/-- When `A_fd` is symmetric positive definite and `0 < β`, `stiffnessApproxBlock β A_fd` is
symmetric positive definite. -/
theorem posDef_stiffnessApproxBlock {I : Type*} [Fintype I] [DecidableEq I]
    {β : ℝ} {A_fd : Matrix I I ℝ} (hβ : 0 < β) (hA : A_fd.PosDef) :
    (stiffnessApproxBlock β A_fd).PosDef :=
  posDef_fromBlocks_zero (hA.inv.smul (by positivity)) hA.inv

/-- Nonsingularity (`IsUnit`) of `stiffnessBSRPrecond α β M K A_fd` for `0 < α`, `0 < β`,
`M.PosDef`, and `A_fd.PosDef`. -/
theorem isUnit_stiffnessBSRPrecond {I : Type*} [Fintype I] [DecidableEq I]
    {α β : ℝ} {M A_fd : Matrix I I ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hM : M.PosDef) (hA : A_fd.PosDef) (K : Matrix I I ℝ) :
    IsUnit (stiffnessBSRPrecond α β M K A_fd) :=
  isUnit_bsrPreconditioner hα (posDef_stiffnessApproxBlock hβ hA)
    (hasFullRowRank_controlConstraintBlock hM K)

/-- Diagonal-mass Jacobi primal block `C_D = [[(2 * β) • diag(M), 0], [0, diag(M)]]`. -/
@[expose] def jacobiApproxBlock {I : Type*} [DecidableEq I] (β : ℝ) (M : Matrix I I ℝ) :
    Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Matrix.fromBlocks ((2 * β) • Matrix.diagPart M) 0 0 (Matrix.diagPart M)

/-- Definitional formula for `jacobiApproxBlock`. -/
theorem jacobiApproxBlock_def {I : Type*} [DecidableEq I] (β : ℝ) (M : Matrix I I ℝ) :
    jacobiApproxBlock β M =
      Matrix.fromBlocks ((2 * β) • Matrix.diagPart M) 0 0 (Matrix.diagPart M) := rfl

/-- Diagonal-mass Jacobi Braess–Sarazin preconditioner `K_D = [[C_D, Bᵀ], [B, 0]]`. -/
@[expose] def jacobiBSRPrecond {I : Type*} [DecidableEq I] (β : ℝ) (M K : Matrix I I ℝ) :
    Matrix ((I ⊕ I) ⊕ I) ((I ⊕ I) ⊕ I) ℝ :=
  bsrPreconditioner 1 (jacobiApproxBlock β M) (controlConstraintBlock M K)

/-- Definitional formula for `jacobiBSRPrecond`. -/
theorem jacobiBSRPrecond_def {I : Type*} [DecidableEq I] (β : ℝ) (M K : Matrix I I ℝ) :
    jacobiBSRPrecond β M K =
      bsrPreconditioner 1 (jacobiApproxBlock β M) (controlConstraintBlock M K) := rfl

/-- Whenever `M` is symmetric positive definite and `0 < β`, `jacobiApproxBlock β M` is symmetric
positive definite. -/
theorem posDef_jacobiApproxBlock {I : Type*} [Finite I] [DecidableEq I]
    {β : ℝ} {M : Matrix I I ℝ} (hβ : 0 < β) (hM : M.PosDef) :
    (jacobiApproxBlock β M).PosDef := by
  have := Fintype.ofFinite I
  have hdiag : (Matrix.diagPart M).PosDef := by
    rw [Matrix.diagPart_def]; exact Matrix.PosDef.diagonal fun _ ↦ hM.diag_pos
  exact posDef_fromBlocks_zero (hdiag.smul (by positivity)) hdiag

/-- Nonsingularity (`IsUnit`) of `jacobiBSRPrecond β M K` for `0 < β` and `M.PosDef`. -/
theorem isUnit_jacobiBSRPrecond {I : Type*} [Fintype I] [DecidableEq I]
    {β : ℝ} {M : Matrix I I ℝ} (hβ : 0 < β) (hM : M.PosDef) (K : Matrix I I ℝ) :
    IsUnit (jacobiBSRPrecond β M K) :=
  isUnit_bsrPreconditioner zero_lt_one (posDef_jacobiApproxBlock hβ hM)
    (hasFullRowRank_controlConstraintBlock hM K)

/-! #### Concrete 2D `Q_1` / Five-Point Finite-Difference Specializations and Sign Counterexample -/

/-- Concrete two-dimensional uniform-grid stiffness-based Braess–Sarazin preconditioner using
`Matrix.q1Mass2D m h`, `Matrix.q1Stiffness2D m h`, and `Matrix.laplacian2D m h`. -/
@[expose] def q1StiffnessBSRPrecond (α β : ℝ) (m : ℕ) (h : ℝ) :
    Matrix (((Fin m × Fin m) ⊕ (Fin m × Fin m)) ⊕ (Fin m × Fin m))
      (((Fin m × Fin m) ⊕ (Fin m × Fin m)) ⊕ (Fin m × Fin m)) ℝ :=
  stiffnessBSRPrecond α β (Matrix.q1Mass2D m h) (Matrix.q1Stiffness2D m h) (Matrix.laplacian2D m h)

/-- Definitional formula for `q1StiffnessBSRPrecond`. -/
theorem q1StiffnessBSRPrecond_def (α β : ℝ) (m : ℕ) (h : ℝ) : q1StiffnessBSRPrecond α β m h =
    stiffnessBSRPrecond α β (Matrix.q1Mass2D m h) (Matrix.q1Stiffness2D m h)
      (Matrix.laplacian2D m h) := rfl

/-- `q1StiffnessBSRPrecond α β m h` is nonsingular (`IsUnit`) for all `m : ℕ`, `0 < α`, `0 < β`,
and `0 < h`. -/
theorem isUnit_q1StiffnessBSRPrecond {α β : ℝ} (m : ℕ) {h : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hh : 0 < h) :
    IsUnit (q1StiffnessBSRPrecond α β m h) :=
  isUnit_stiffnessBSRPrecond hα hβ (Matrix.posDef_q1Mass2D m hh)
    (Matrix.posDef_laplacian2D m hh.ne') (Matrix.q1Stiffness2D m h)

/-- Concrete two-dimensional uniform-grid diagonal-mass Jacobi Braess–Sarazin preconditioner using
`Matrix.q1Mass2D m h` and `Matrix.q1Stiffness2D m h`. -/
@[expose] def q1JacobiBSRPrecond (β : ℝ) (m : ℕ) (h : ℝ) :
    Matrix (((Fin m × Fin m) ⊕ (Fin m × Fin m)) ⊕ (Fin m × Fin m))
      (((Fin m × Fin m) ⊕ (Fin m × Fin m)) ⊕ (Fin m × Fin m)) ℝ :=
  jacobiBSRPrecond β (Matrix.q1Mass2D m h) (Matrix.q1Stiffness2D m h)

/-- Definitional formula for `q1JacobiBSRPrecond`. -/
theorem q1JacobiBSRPrecond_def (β : ℝ) (m : ℕ) (h : ℝ) : q1JacobiBSRPrecond β m h =
    jacobiBSRPrecond β (Matrix.q1Mass2D m h) (Matrix.q1Stiffness2D m h) := rfl

/-- `q1JacobiBSRPrecond β m h` is nonsingular (`IsUnit`) for all `m : ℕ`, `0 < β`, and `0 < h`. -/
theorem isUnit_q1JacobiBSRPrecond {β : ℝ} (m : ℕ) {h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    IsUnit (q1JacobiBSRPrecond β m h) :=
  isUnit_jacobiBSRPrecond hβ (Matrix.posDef_q1Mass2D m hh) (Matrix.q1Stiffness2D m h)

private lemma errata_sign_counterexample_aux {J : Type*} [Fintype J] [DecidableEq J]
    {L K : Matrix J J ℝ} (hL : IsUnit L) (hK : IsUnit K) (z_star : J → ℝ)
    (heq : (1 + (3 / 4 : ℝ) • (K⁻¹ * L)) *ᵥ (z_star - 0) =
      (1 - (3 / 4 : ℝ) • (K⁻¹ * L)) *ᵥ (z_star - 0)) : z_star = 0 := by
  rw [sub_zero] at heq
  have hdiff : ((1 + (3 / 4 : ℝ) • (K⁻¹ * L)) - (1 - (3 / 4 : ℝ) • (K⁻¹ * L))) *ᵥ z_star = 0 := by
    rw [Matrix.sub_mulVec, heq, sub_self]
  have hsmul : ((1 : Matrix J J ℝ) + (3 / 4 : ℝ) • (K⁻¹ * L)) -
      (1 - (3 / 4 : ℝ) • (K⁻¹ * L)) = (3 / 2 : ℝ) • (K⁻¹ * L) := by ext i j; simp; ring
  rw [hsmul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at hdiff
  have hKL0 : K⁻¹ *ᵥ (L *ᵥ z_star) = 0 := (smul_eq_zero.mp hdiff).resolve_left (by norm_num)
  have hKKinv : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp hK)
  have hLz0 : L *ᵥ z_star = 0 := by
    calc L *ᵥ z_star = (K * K⁻¹) *ᵥ (L *ᵥ z_star) := by rw [hKKinv, Matrix.one_mulVec]
      _ = K *ᵥ (K⁻¹ *ᵥ (L *ᵥ z_star)) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hKL0, Matrix.mulVec_zero]
  have hLinvL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L (L.isUnit_iff_isUnit_det.mp hL)
  calc z_star = (L⁻¹ * L) *ᵥ z_star := by rw [hLinvL, Matrix.one_mulVec]
    _ = L⁻¹ *ᵥ (L *ᵥ z_star) := by rw [← Matrix.mulVec_mulVec]
    _ = 0 := by rw [hLz0, Matrix.mulVec_zero]

/-- **Concrete `Q_1` sign-discrepancy counterexample**: on the genuine two-dimensional $Q_1$
distributed-control saddle-point system `L = q1ControlSaddleMatrix 2 (1 / 3) 1` preconditioned by
`K = q1StiffnessBSRPrecond 1 1 2 (1 / 3)` at `m = 2`, `h = 1 / 3 > 0`, `β = 1 > 0`, `α = 1 > 0`,
and `ω = 3 / 4 > 0`, there exist `z_star`, `b`, and `z` with `L *ᵥ z_star = b` such that the
literal minus-sign update `relaxationStepLiteralMinus` disagrees with `relaxationErrorMatrix`
under both sign conventions `z_star - z` and `z - z_star`. -/
theorem errata_eq8_sign_counterexample_q1 :
    let L := q1ControlSaddleMatrix 2 (1 / 3) 1
    let K := q1StiffnessBSRPrecond 1 1 2 (1 / 3)
    ∃ z_star b z : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ⊕ (Fin 2 × Fin 2) → ℝ, L *ᵥ z_star = b ∧
      z_star - relaxationStepLiteralMinus L K⁻¹ (3 / 4) b z ≠
        relaxationErrorMatrix L K⁻¹ (3 / 4) *ᵥ (z_star - z) ∧
      relaxationStepLiteralMinus L K⁻¹ (3 / 4) b z - z_star ≠
        relaxationErrorMatrix L K⁻¹ (3 / 4) *ᵥ (z - z_star) := by
  intro L K
  let J := ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ⊕ (Fin 2 × Fin 2)
  let z_star : J → ℝ := fun _ ↦ 1
  let z0 : J → ℝ := 0
  let b := L *ᵥ z_star
  have hK : IsUnit K := isUnit_q1StiffnessBSRPrecond 2 zero_lt_one zero_lt_one (by norm_num)
  have hL : IsUnit L := isUnit_q1ControlSaddleMatrix 2 (by norm_num) zero_lt_one
  have hne₁ : z_star - relaxationStepLiteralMinus L K⁻¹ (3 / 4) b z0 ≠
      relaxationErrorMatrix L K⁻¹ (3 / 4) *ᵥ (z_star - z0) := by
    intro heq
    have hlit := sub_relaxationStepLiteralMinus_eq L K⁻¹ (3 / 4) (rfl : L *ᵥ z_star = b) z0
    rw [hlit, relaxationErrorMatrix_def] at heq
    have hz0 := errata_sign_counterexample_aux hL hK z_star heq
    have h10 : (1 : ℝ) = 0 := congrFun hz0 (Sum.inr ((0 : Fin 2), (0 : Fin 2)))
    norm_num at h10
  refine ⟨z_star, b, z0, rfl, hne₁, fun heq₂ ↦ hne₁ ?_⟩
  have hneg := congrArg Neg.neg heq₂; rwa [neg_sub, ← Matrix.mulVec_neg, neg_sub] at hneg

end RelaxationAndBSR

end Papers.arxiv_2111_15088
