module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pouria Behnoudfar, Gabriele Loli, Alessandro Reali, Giancarlo Sangalli, Victor M. Calo,
"Explicit high-order generalized-alpha methods for isogeometric analysis of structural dynamics",
arXiv:2102.11536 (v1), https://arxiv.org/abs/2102.11536, DOI: 10.1016/j.cma.2021.114344.
Original paper copyright (c) 2021 Pouria Behnoudfar, Gabriele Loli, Alessandro Reali,
Giancarlo Sangalli, Victor M. Calo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.GeneralizedAlpha
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Determinant

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Definitions for Explicit High-Order Generalized-$\alpha$ Methods

This module defines the damped wave initial-boundary value problem, the semi-discrete
structural-dynamics initial value problem, the second-order, fourth-order, and general $2k$-th
order explicit generalized-$\alpha$ time-marching schemes (together with stage-equation
satisfaction identities and the $k = 2$ specialization), and the single- and multi-patch
isogeometric geometry carriers.

## Main declarations

- `WaveIBVPData`, `IsWaveIBVPSolution`, `SemiDiscreteSystem`, `IsSemiDiscreteSolution`
- `ExplicitSecondOrderParams`, `ExplicitSecondOrderState`, `explicitSecondOrderInitAccel`,
  `explicitSecondOrderInitAccel_solves_eq`, `explicitSecondOrderStep`,
  `explicitSecondOrderStep_solves_stage_eq`, `explicitSecondOrder_alphaAccel_eq_alphaCombo`,
  `explicitSecondOrder_toGeneralizedAlphaScheme_isSecondOrder_iff`
- `FourthOrderParams`, `FourthOrderParams.IsFourthOrder`, `FourthOrderState`,
  `fourthOrderResidualP`, `fourthOrderAlphaAccel`, `fourthOrderAlphaL3`,
  `fourthOrderInitState`, `fourthOrderInitState_solves_eq`, `fourthOrderStep`,
  `fourthOrderStep_solves_stage_eq`
- `HighOrderParams`, `HighOrderParams.IsOrder2k`, `HighOrderState`, `highOrderTaylorPred`,
  `highOrderRemainder`, `highOrderAlphaStage`, `highOrderStageNext`,
  `highOrderStageNext_solves_stage_eq`, `highOrderStep`, `highOrderStep_solves_stage_eq`,
  `highOrderStep_two_eq_fourthOrderStep`
- `parametricUnitCube`, `SinglePatchGeometry`, `SinglePatchGeometry.jacDet`,
  `SinglePatchGeometry.IsRegular`, `MultiPatchGluing`, `ConformingMultiPatchSpace`

## Source correspondence

- `Explicitrev4.tex` (Section 2, Eqs. (1)–(3)):
  `WaveIBVPData`, `IsWaveIBVPSolution`, `SemiDiscreteSystem`, `IsSemiDiscreteSolution`.
- `Explicitrev4.tex` (Section 3, Eqs. (4)–(6)): `ExplicitSecondOrderParams`,
  `ExplicitSecondOrderState`, `explicitSecondOrderInitAccel`, `explicitSecondOrderStep`,
  `explicitSecondOrderStep_solves_stage_eq`, `explicitSecondOrder_alphaAccel_eq_alphaCombo`.
- `Explicitrev4.tex` (Eqs. (7)–(8), Eq. (11)):
  `FourthOrderParams`, `FourthOrderParams.IsFourthOrder`, `FourthOrderState`,
  `fourthOrderResidualP`, `fourthOrderAlphaAccel`, `fourthOrderAlphaL3`,
  `fourthOrderInitState`, `fourthOrderStep`, `fourthOrderStep_solves_stage_eq`.
- `Explicitrev4.tex` (Section 4, Eqs. (28)–(30), Eq. (34)):
  `HighOrderParams`, `HighOrderParams.IsOrder2k`, `HighOrderState`, `highOrderTaylorPred`,
  `highOrderRemainder`, `highOrderAlphaStage`, `highOrderStageNext`,
  `highOrderStageNext_solves_stage_eq`, `highOrderStep`, `highOrderStep_two_eq_fourthOrderStep`.
- `Explicitrev4.tex` (Section 5.3, Assumption 3, Assumption 2, Eqs. (41)–(44)):
  `parametricUnitCube`, `SinglePatchGeometry`, `MultiPatchGluing`, `ConformingMultiPatchSpace`.

## Formalization Notes

None in the scheme definitions; see `Papers/arxiv-2102.11536/README.md` (`## Formalization Notes`)
for typographical and sign discrepancies in the amplification-matrix entries, bifurcation sign
conventions, critical stability limit denominators, and manufactured 2D wave example analyzed in
subsequent modules.
-/

@[expose] public section

namespace Papers.arxiv_2102_11536

open scoped Matrix

/-! ### 1. Damped Wave IBVP and Semi-Discrete Structural Dynamics System -/

/-- Continuous damped hyperbolic initial-boundary value problem (`Explicitrev4.tex`,
Eq. (1)):
$\ddot{u}(\mathbf{x}, t) - \nabla \cdot (\omega^2 \nabla u(\mathbf{x}, t)) +
c \dot{u}(\mathbf{x}, t) = f(\mathbf{x}, t)$ on $\Omega \times [0, T]$ with Dirichlet data
$u_D$ on $\partial\Omega$ and initial conditions $u_0, v_0$ on $\Omega$. -/
structure WaveIBVPData (d : ℕ) where
  /-- Spatial domain $\Omega \subset \mathbb{R}^d$. -/
  domain : Set (Fin d → ℝ)
  /-- Final simulation time $T$. -/
  finalTime : ℝ
  /-- Wave propagation speed $\omega$. -/
  waveSpeed : ℝ
  /-- Linear viscous damping coefficient $c$. -/
  damping : ℝ
  /-- Distributed external load $f(t, \mathbf{x})$. -/
  source : ℝ → (Fin d → ℝ) → ℝ
  /-- Prescribed Dirichlet boundary data $u_D(\mathbf{x})$ on $\partial\Omega$. -/
  dirichletData : (Fin d → ℝ) → ℝ
  /-- Initial displacement $u_0(\mathbf{x})$ on $\Omega$. -/
  initDispl : (Fin d → ℝ) → ℝ
  /-- Initial velocity $v_0(\mathbf{x})$ on $\Omega$. -/
  initVel : (Fin d → ℝ) → ℝ

/-- Classical solution predicate for `WaveIBVPData` (`Explicitrev4.tex`, Eq. (1)):
$u$ satisfies the damped wave PDE on $\Omega \times [0, T]$, Dirichlet boundary conditions on
$\mathrm{frontier}(\Omega) \times [0, T]$, and initial conditions at $t = 0$. -/
def IsWaveIBVPSolution {d : ℕ} (prob : WaveIBVPData d)
    (u : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ x ∈ prob.domain, ∀ t ∈ Set.Icc (0 : ℝ) prob.finalTime,
    iteratedDeriv 2 (fun s ↦ u s x) t -
      prob.waveSpeed ^ 2 *
        ∑ k : Fin d, iteratedDeriv 2 (fun ξ ↦ u t (Function.update x k ξ)) (x k) +
      prob.damping * deriv (fun s ↦ u s x) t = prob.source t x) ∧
  (∀ x ∈ frontier prob.domain, ∀ t ∈ Set.Icc (0 : ℝ) prob.finalTime,
    u t x = prob.dirichletData x) ∧
  (∀ x ∈ prob.domain, u 0 x = prob.initDispl x ∧ deriv (fun s ↦ u s x) 0 = prob.initVel x)

/-- Semi-discrete second-order linear evolution system
$\mathbf{M} \ddot{U} + \mathbf{C} \dot{U} + \mathbf{K} U = \mathbf{F}(t)$ with initial
displacement $U_0$ and initial velocity $V_0$ on index type `ι` over scalars `R`. -/
@[ext] structure SemiDiscreteSystem (ι R : Type*) where
  /-- Symmetric positive definite mass matrix $\mathbf{M}$. -/
  M : Matrix ι ι R
  /-- Damping matrix $\mathbf{C}$. -/
  C : Matrix ι ι R
  /-- Stiffness matrix $\mathbf{K}$. -/
  K : Matrix ι ι R
  /-- Time-dependent external load vector $\mathbf{F}(t)$. -/
  F : R → ι → R
  /-- Initial displacement vector $U_0$. -/
  u0 : ι → R
  /-- Initial velocity vector $V_0$. -/
  v0 : ι → R

/-- Predicate asserting that a time-dependent curve $U : \mathbb{R} \to (\iota \to \mathbb{R})$
solves the semi-discrete initial value problem $\mathbf{M} \ddot{U}(t) + \mathbf{C} \dot{U}(t) +
\mathbf{K} U(t) = \mathbf{F}(t)$ on `s : Set ℝ` with $U(0) = U_0$ and $\dot{U}(0) = V_0$. -/
def IsSemiDiscreteSolution {ι : Type*} [Fintype ι] (sys : SemiDiscreteSystem ι ℝ)
    (s : Set ℝ) (U : ℝ → ι → ℝ) : Prop :=
  (∀ t ∈ s, sys.M *ᵥ iteratedDeriv 2 U t + sys.C *ᵥ deriv U t + sys.K *ᵥ U t = sys.F t) ∧
    U 0 = sys.u0 ∧ deriv U 0 = sys.v0

/-- Unfolding characterization of `IsSemiDiscreteSolution`. -/
lemma isSemiDiscreteSolution_iff {ι : Type*} [Fintype ι] (sys : SemiDiscreteSystem ι ℝ)
    (s : Set ℝ) (U : ℝ → ι → ℝ) :
    IsSemiDiscreteSolution sys s U ↔
      (∀ t ∈ s, sys.M *ᵥ iteratedDeriv 2 U t + sys.C *ᵥ deriv U t + sys.K *ᵥ U t = sys.F t) ∧
        U 0 = sys.u0 ∧ deriv U 0 = sys.v0 :=
  Iff.rfl

/-! ### 2. Second-Order Explicit Generalized-$\alpha$ Method -/

/-- Algorithmic parameters $(\alpha_m, \alpha_f, \beta, \gamma, \tau)$ for the second-order
explicit generalized-$\alpha$ scheme. -/
@[ext] structure ExplicitSecondOrderParams (R : Type*) where
  /-- Inertial stage parameter $\alpha_m$. -/
  alphaM : R
  /-- Force evaluation stage parameter $\alpha_f$. -/
  alphaF : R
  /-- Displacement Newmark weight $\beta$. -/
  beta : R
  /-- Velocity Newmark weight $\gamma$. -/
  gamma : R
  /-- Time step size $\tau$. -/
  tau : R

/-- Discrete kinematic state $(U_n, V_n, A_n)$ for the second-order explicit generalized-$\alpha$
method. -/
@[ext] structure ExplicitSecondOrderState (ι R : Type*) where
  /-- Discrete displacement $U_n$. -/
  u : ι → R
  /-- Discrete velocity $V_n$. -/
  v : ι → R
  /-- Discrete acceleration $A_n$. -/
  a : ι → R

/-- Initial discrete acceleration $A_0 = \mathbf{M}^{-1}(\mathbf{F}_0 - \mathbf{K} U_0 -
\mathbf{C} V_0)$. -/
def explicitSecondOrderInitAccel {ι R : Type*} [Fintype ι] [CommRing R]
    (M_inv C K : Matrix ι ι R) (u0 v0 f0 : ι → R) : ι → R :=
  M_inv *ᵥ (f0 - K *ᵥ u0 - C *ᵥ v0)

/-- Definitional unfolding of `explicitSecondOrderInitAccel`. -/
lemma explicitSecondOrderInitAccel_def {ι R : Type*} [Fintype ι] [CommRing R]
    (M_inv C K : Matrix ι ι R) (u0 v0 f0 : ι → R) :
    explicitSecondOrderInitAccel M_inv C K u0 v0 f0 = M_inv *ᵥ (f0 - K *ᵥ u0 - C *ᵥ v0) :=
  rfl

/-- When $\mathbf{M} \mathbf{M}^{-1} = \mathbf{I}$, `explicitSecondOrderInitAccel` satisfies
$\mathbf{M} A_0 + \mathbf{C} V_0 + \mathbf{K} U_0 = \mathbf{F}_0$
(`Explicitrev4.tex`, Eq. (6)). -/
theorem explicitSecondOrderInitAccel_solves_eq {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {M M_inv : Matrix ι ι R} (hMinv : M * M_inv = 1) (C K : Matrix ι ι R)
    (u0 v0 f0 : ι → R) :
    M *ᵥ explicitSecondOrderInitAccel M_inv C K u0 v0 f0 + C *ᵥ v0 + K *ᵥ u0 = f0 := by
  rw [explicitSecondOrderInitAccel_def, Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
  abel

/-- One time step of the second-order explicit generalized-$\alpha$ method solving
$\mathbf{M}(A_n + \alpha_m(A_{n+1} - A_n)) + \mathbf{C} V_n + \mathbf{K} U_n =
\mathbf{F}_{n+\alpha_f}$ and updating $V_{n+1}$ and $U_{n+1}$. -/
def explicitSecondOrderStep {ι R : Type*} [Fintype ι] [Field R]
    (p : ExplicitSecondOrderParams R) (M M_inv C K : Matrix ι ι R)
    (st : ExplicitSecondOrderState ι R) (f_alpha : ι → R) : ExplicitSecondOrderState ι R :=
  let a_next := st.a + p.alphaM⁻¹ • (M_inv *ᵥ (f_alpha - M *ᵥ st.a - C *ᵥ st.v - K *ᵥ st.u))
  let da := a_next - st.a
  { u := st.u + p.tau • st.v + (p.tau ^ 2 / 2) • st.a + (p.tau ^ 2 * p.beta) • da
    v := st.v + p.tau • st.a + (p.tau * p.gamma) • da
    a := a_next }

/-- Definitional unfolding of `explicitSecondOrderStep`. -/
lemma explicitSecondOrderStep_def {ι R : Type*} [Fintype ι] [Field R]
    (p : ExplicitSecondOrderParams R) (M M_inv C K : Matrix ι ι R)
    (st : ExplicitSecondOrderState ι R) (f_alpha : ι → R) :
    explicitSecondOrderStep p M M_inv C K st f_alpha =
      let a_next := st.a + p.alphaM⁻¹ • (M_inv *ᵥ (f_alpha - M *ᵥ st.a - C *ᵥ st.v - K *ᵥ st.u))
      let da := a_next - st.a
      { u := st.u + p.tau • st.v + (p.tau ^ 2 / 2) • st.a + (p.tau ^ 2 * p.beta) • da
        v := st.v + p.tau • st.a + (p.tau * p.gamma) • da
        a := a_next } :=
  rfl

/-- When $\mathbf{M} \mathbf{M}^{-1} = \mathbf{I}$ and $\alpha_m \ne 0$, `explicitSecondOrderStep`
solves $\mathbf{M} A_{n+\alpha_m} + \mathbf{C} V_n + \mathbf{K} U_n = \mathbf{F}_{n+\alpha_f}$
(`Explicitrev4.tex`, Eq. (4a)). -/
theorem explicitSecondOrderStep_solves_stage_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]
    {p : ExplicitSecondOrderParams R} (ha : p.alphaM ≠ 0)
    {M M_inv : Matrix ι ι R} (hMinv : M * M_inv = 1) (C K : Matrix ι ι R)
    (st : ExplicitSecondOrderState ι R) (f_alpha : ι → R) :
    let st' := explicitSecondOrderStep p M M_inv C K st f_alpha
    M *ᵥ (st.a + p.alphaM • (st'.a - st.a)) + C *ᵥ st.v + K *ᵥ st.u = f_alpha := by
  dsimp only [explicitSecondOrderStep]
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ha, one_smul,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
  abel

/-- The explicit intermediate acceleration $A_{n+\alpha_m} = A_n + \alpha_m (A_{n+1} - A_n)$
coincides with `alphaCombo (1 - \alpha_m) A_n A_{n+1}` from
`PaperLib.NumericalAnalysis.TimeIntegration.GeneralizedAlpha`. -/
theorem explicitSecondOrder_alphaAccel_eq_alphaCombo {ι R : Type*} [CommRing R]
    (alphaM : R) (a_n a_n1 : ι → R) :
    a_n + alphaM • (a_n1 - a_n) = alphaCombo (1 - alphaM) a_n a_n1 := by
  ext i
  simp [alphaCombo_apply]
  ring

/-- Conversion of `ExplicitSecondOrderParams` into the canonical `GeneralizedAlphaScheme`
from `PaperLib.NumericalAnalysis.TimeIntegration.GeneralizedAlpha` (note that `alphaCombo`
uses `(1 - α) • x_{n+1} + α • x_n`, so `alphaM := 1 - p.alphaM` and `alphaF := 1 - p.alphaF`). -/
def ExplicitSecondOrderParams.toGeneralizedAlphaScheme {R : Type*} [Sub R] [One R]
    (p : ExplicitSecondOrderParams R) : GeneralizedAlphaScheme R where
  beta := p.beta
  gamma := p.gamma
  alphaM := 1 - p.alphaM
  alphaF := 1 - p.alphaF
  dt := p.tau

/-- Characterization of `GeneralizedAlphaScheme.IsSecondOrder` on
`p.toGeneralizedAlphaScheme`: $\gamma = \frac{1}{2} - \alpha_f + \alpha_m$
(`Explicitrev4.tex`, Section 3, line 268). -/
theorem explicitSecondOrder_toGeneralizedAlphaScheme_isSecondOrder_iff {R : Type*} [Field R]
    (p : ExplicitSecondOrderParams R) :
    p.toGeneralizedAlphaScheme.IsSecondOrder ↔ p.gamma = 1 / 2 - p.alphaF + p.alphaM := by
  rw [GeneralizedAlphaScheme.isSecondOrder_iff]
  simp only [ExplicitSecondOrderParams.toGeneralizedAlphaScheme]
  constructor <;> intro h <;> (rw [← sub_eq_zero] at h ⊢; convert h using 1; ring)

/-- The displacement update of `explicitSecondOrderStep` agrees with
`GeneralizedAlphaScheme.displUpdate`. -/
theorem explicitSecondOrderStep_u_eq_displUpdate {ι R : Type*} [Fintype ι] [Field R]
    [NeZero (2 : R)] (p : ExplicitSecondOrderParams R) (M M_inv C K : Matrix ι ι R)
    (st : ExplicitSecondOrderState ι R) (f_alpha : ι → R) :
    let st' := explicitSecondOrderStep p M M_inv C K st f_alpha
    st'.u = p.toGeneralizedAlphaScheme.displUpdate st.u st.v st.a st'.a := by
  ext i
  simp only [explicitSecondOrderStep, GeneralizedAlphaScheme.displUpdate_apply,
    ExplicitSecondOrderParams.toGeneralizedAlphaScheme, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The velocity update of `explicitSecondOrderStep` agrees with
`GeneralizedAlphaScheme.velUpdate`. -/
theorem explicitSecondOrderStep_v_eq_velUpdate {ι R : Type*} [Fintype ι] [Field R]
    (p : ExplicitSecondOrderParams R) (M M_inv C K : Matrix ι ι R)
    (st : ExplicitSecondOrderState ι R) (f_alpha : ι → R) :
    let st' := explicitSecondOrderStep p M M_inv C K st f_alpha
    st'.v = p.toGeneralizedAlphaScheme.velUpdate st.v st.a st'.a := by
  ext i
  simp only [explicitSecondOrderStep, GeneralizedAlphaScheme.velUpdate_apply,
    ExplicitSecondOrderParams.toGeneralizedAlphaScheme, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-! ### 3. Fourth-Order Explicit Generalized-$\alpha$ Method -/

/-- Algorithmic parameters for the fourth-order ($k = 2$) explicit generalized-$\alpha$ scheme. -/
@[ext] structure FourthOrderParams (R : Type*) where
  /-- First inertial weight $\alpha_1$. -/
  alpha1 : R
  /-- Second inertial weight $\alpha_2$. -/
  alpha2 : R
  /-- First force evaluation weight $\alpha_{f1}$. -/
  alphaF1 : R
  /-- Second force evaluation weight $\alpha_{f2}$. -/
  alphaF2 : R
  /-- First displacement correction weight $\beta_1$. -/
  beta1 : R
  /-- Second displacement correction weight $\beta_2$. -/
  beta2 : R
  /-- First velocity correction weight $\gamma_1$. -/
  gamma1 : R
  /-- Second velocity correction weight $\gamma_2$. -/
  gamma2 : R
  /-- Time step size $\tau$. -/
  tau : R

/-- Fourth-order temporal accuracy parameter condition
$\gamma_1 = \frac{1}{2} - \alpha_{f1} + \alpha_1$ and
$\gamma_2 = \frac{1}{2} - \alpha_{f2} + \alpha_2$. -/
def FourthOrderParams.IsFourthOrder {R : Type*} [Field R] (p : FourthOrderParams R) : Prop :=
  p.gamma1 = 1 / 2 - p.alphaF1 + p.alpha1 ∧ p.gamma2 = 1 / 2 - p.alphaF2 + p.alpha2

/-- Unfolding characterization of `FourthOrderParams.IsFourthOrder`. -/
lemma FourthOrderParams.isFourthOrder_iff {R : Type*} [Field R] (p : FourthOrderParams R) :
    p.IsFourthOrder ↔
      p.gamma1 = 1 / 2 - p.alphaF1 + p.alpha1 ∧ p.gamma2 = 1 / 2 - p.alphaF2 + p.alpha2 :=
  Iff.rfl

/-- State tuple $(U_n, V_n, A_n, \mathcal{L}^1(A_n), \mathcal{L}^2(A_n), \mathcal{L}^3(A_n))$ for
the fourth-order explicit generalized-$\alpha$ method. -/
@[ext] structure FourthOrderState (ι R : Type*) where
  /-- Discrete displacement $U_n$. -/
  u : ι → R
  /-- Discrete velocity $V_n$. -/
  v : ι → R
  /-- Discrete acceleration $A_n$. -/
  a : ι → R
  /-- First discrete acceleration time derivative $\mathcal{L}^1(A_n)$. -/
  l1 : ι → R
  /-- Second discrete acceleration time derivative $\mathcal{L}^2(A_n)$. -/
  l2 : ι → R
  /-- Third discrete acceleration time derivative $\mathcal{L}^3(A_n)$. -/
  l3 : ι → R

/-- Residual vector
$P_n = A_{n+1} - A_n - \tau \mathcal{L}^1(A_n) - \frac{\tau^2}{2}\mathcal{L}^2(A_n) -
\frac{\tau^3}{6}\mathcal{L}^3(A_n)$. -/
def fourthOrderResidualP {ι R : Type*} [Field R] (tau : R)
    (st : FourthOrderState ι R) (a_next : ι → R) : ι → R :=
  a_next - st.a - tau • st.l1 - (tau ^ 2 / 2) • st.l2 - (tau ^ 3 / 6) • st.l3

/-- Definitional unfolding of `fourthOrderResidualP`. -/
lemma fourthOrderResidualP_def {ι R : Type*} [Field R] (tau : R)
    (st : FourthOrderState ι R) (a_next : ι → R) :
    fourthOrderResidualP tau st a_next =
      a_next - st.a - tau • st.l1 - (tau ^ 2 / 2) • st.l2 - (tau ^ 3 / 6) • st.l3 :=
  rfl

/-- Intermediate stage acceleration
$A_n^{\alpha_1} = A_n + \tau \mathcal{L}^1(A_n) + \frac{\tau^2}{2}\mathcal{L}^2(A_n) +
\frac{\tau^3}{6}\mathcal{L}^3(A_n) + \alpha_1 P_n$. -/
def fourthOrderAlphaAccel {ι R : Type*} [Field R] (alpha1 tau : R)
    (st : FourthOrderState ι R) (a_next : ι → R) : ι → R :=
  st.a + tau • st.l1 + (tau ^ 2 / 2) • st.l2 + (tau ^ 3 / 6) • st.l3 +
    alpha1 • fourthOrderResidualP tau st a_next

/-- Definitional unfolding of `fourthOrderAlphaAccel`. -/
lemma fourthOrderAlphaAccel_def {ι R : Type*} [Field R] (alpha1 tau : R)
    (st : FourthOrderState ι R) (a_next : ι → R) :
    fourthOrderAlphaAccel alpha1 tau st a_next =
      st.a + tau • st.l1 + (tau ^ 2 / 2) • st.l2 + (tau ^ 3 / 6) • st.l3 +
        alpha1 • fourthOrderResidualP tau st a_next :=
  rfl

/-- Intermediate third-derivative stage
$\mathcal{L}^3(A_n)^{\alpha_2} = \mathcal{L}^3(A_n) + \alpha_2(\mathcal{L}^3(A_{n+1}) -
\mathcal{L}^3(A_n))$. -/
def fourthOrderAlphaL3 {ι R : Type*} [CommRing R] (alpha2 : R)
    (l3_curr l3_next : ι → R) : ι → R :=
  l3_curr + alpha2 • (l3_next - l3_curr)

/-- Definitional unfolding of `fourthOrderAlphaL3`. -/
lemma fourthOrderAlphaL3_def {ι R : Type*} [CommRing R] (alpha2 : R)
    (l3_curr l3_next : ι → R) :
    fourthOrderAlphaL3 alpha2 l3_curr l3_next = l3_curr + alpha2 • (l3_next - l3_curr) :=
  rfl

/-- Consistent initial state $(U_0, V_0, A_0, \mathcal{L}^1(A_0), \mathcal{L}^2(A_0),
\mathcal{L}^3(A_0))$ computed from initial force derivatives $F_0, F_0^{(1)}, F_0^{(2)},
F_0^{(3)}$. -/
def fourthOrderInitState {ι R : Type*} [Fintype ι] [CommRing R]
    (M_inv C K : Matrix ι ι R) (u0 v0 f0 f1 f2 f3 : ι → R) : FourthOrderState ι R :=
  let a0 := M_inv *ᵥ (f0 - K *ᵥ u0 - C *ᵥ v0)
  let l1_0 := M_inv *ᵥ (f1 - K *ᵥ v0 - C *ᵥ a0)
  let l2_0 := M_inv *ᵥ (f2 - K *ᵥ a0 - C *ᵥ l1_0)
  let l3_0 := M_inv *ᵥ (f3 - K *ᵥ l1_0 - C *ᵥ l2_0)
  { u := u0, v := v0, a := a0, l1 := l1_0, l2 := l2_0, l3 := l3_0 }

/-- Definitional unfolding of `fourthOrderInitState`. -/
lemma fourthOrderInitState_def {ι R : Type*} [Fintype ι] [CommRing R]
    (M_inv C K : Matrix ι ι R) (u0 v0 f0 f1 f2 f3 : ι → R) :
    fourthOrderInitState M_inv C K u0 v0 f0 f1 f2 f3 =
      let a0 := M_inv *ᵥ (f0 - K *ᵥ u0 - C *ᵥ v0)
      let l1_0 := M_inv *ᵥ (f1 - K *ᵥ v0 - C *ᵥ a0)
      let l2_0 := M_inv *ᵥ (f2 - K *ᵥ a0 - C *ᵥ l1_0)
      let l3_0 := M_inv *ᵥ (f3 - K *ᵥ l1_0 - C *ᵥ l2_0)
      { u := u0, v := v0, a := a0, l1 := l1_0, l2 := l2_0, l3 := l3_0 } :=
  rfl

/-- When $\mathbf{M} \mathbf{M}^{-1} = \mathbf{I}$, `fourthOrderInitState` satisfies all four
consistent initialization equations (`Explicitrev4.tex`, Eq. (10)). -/
theorem fourthOrderInitState_solves_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {M M_inv : Matrix ι ι R} (hMinv : M * M_inv = 1) (C K : Matrix ι ι R)
    (u0 v0 f0 f1 f2 f3 : ι → R) :
    let st := fourthOrderInitState M_inv C K u0 v0 f0 f1 f2 f3
    M *ᵥ st.a + C *ᵥ st.v + K *ᵥ st.u = f0 ∧
    M *ᵥ st.l1 + C *ᵥ st.a + K *ᵥ st.v = f1 ∧
    M *ᵥ st.l2 + C *ᵥ st.l1 + K *ᵥ st.a = f2 ∧
    M *ᵥ st.l3 + C *ᵥ st.l2 + K *ᵥ st.l1 = f3 := by
  dsimp only [fourthOrderInitState]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
      abel

/-- One step of the fourth-order explicit generalized-$\alpha$ method solving the two decoupled
mass systems for $A_{n+1}$ and $\mathcal{L}^3(A_{n+1})$ and updating $U_{n+1}, V_{n+1},
\mathcal{L}^1(A_{n+1}), \mathcal{L}^2(A_{n+1})$. -/
def fourthOrderStep {ι R : Type*} [Fintype ι] [Field R]
    (p : FourthOrderParams R) (M M_inv C K : Matrix ι ι R)
    (st : FourthOrderState ι R) (f_alpha1 f3_alpha2 : ι → R) : FourthOrderState ι R :=
  let a_pred := st.a + p.tau • st.l1 + (p.tau ^ 2 / 2) • st.l2 + (p.tau ^ 3 / 6) • st.l3
  let a_next := a_pred + p.alpha1⁻¹ • (M_inv *ᵥ (f_alpha1 - M *ᵥ a_pred - C *ᵥ st.v - K *ᵥ st.u))
  let l3_next := st.l3 +
    p.alpha2⁻¹ • (M_inv *ᵥ (f3_alpha2 - M *ᵥ st.l3 - C *ᵥ st.l2 - K *ᵥ st.l1))
  let p_n := fourthOrderResidualP p.tau st a_next
  let dl3 := l3_next - st.l3
  { u := st.u + p.tau • st.v + (p.tau ^ 2 / 2) • st.a + (p.tau ^ 3 / 6) • st.l1 +
      (p.tau ^ 4 / 24) • st.l2 + (p.tau ^ 5 / 120) • st.l3 + (p.beta1 * p.tau ^ 2) • p_n
    v := st.v + p.tau • st.a + (p.tau ^ 2 / 2) • st.l1 + (p.tau ^ 3 / 6) • st.l2 +
      (p.tau ^ 4 / 24) • st.l3 + (p.gamma1 * p.tau) • p_n
    a := a_next
    l1 := st.l1 + p.tau • st.l2 + (p.tau ^ 2 / 2) • st.l3 + (p.tau ^ 2 * p.beta2) • dl3
    l2 := st.l2 + p.tau • st.l3 + (p.tau * p.gamma2) • dl3
    l3 := l3_next }

/-- Definitional unfolding of `fourthOrderStep`. -/
lemma fourthOrderStep_def {ι R : Type*} [Fintype ι] [Field R]
    (p : FourthOrderParams R) (M M_inv C K : Matrix ι ι R)
    (st : FourthOrderState ι R) (f_alpha1 f3_alpha2 : ι → R) :
    fourthOrderStep p M M_inv C K st f_alpha1 f3_alpha2 =
      let a_pred := st.a + p.tau • st.l1 + (p.tau ^ 2 / 2) • st.l2 + (p.tau ^ 3 / 6) • st.l3
      let a_next := a_pred +
        p.alpha1⁻¹ • (M_inv *ᵥ (f_alpha1 - M *ᵥ a_pred - C *ᵥ st.v - K *ᵥ st.u))
      let l3_next := st.l3 +
        p.alpha2⁻¹ • (M_inv *ᵥ (f3_alpha2 - M *ᵥ st.l3 - C *ᵥ st.l2 - K *ᵥ st.l1))
      let p_n := fourthOrderResidualP p.tau st a_next
      let dl3 := l3_next - st.l3
      { u := st.u + p.tau • st.v + (p.tau ^ 2 / 2) • st.a + (p.tau ^ 3 / 6) • st.l1 +
          (p.tau ^ 4 / 24) • st.l2 + (p.tau ^ 5 / 120) • st.l3 + (p.beta1 * p.tau ^ 2) • p_n
        v := st.v + p.tau • st.a + (p.tau ^ 2 / 2) • st.l1 + (p.tau ^ 3 / 6) • st.l2 +
          (p.tau ^ 4 / 24) • st.l3 + (p.gamma1 * p.tau) • p_n
        a := a_next
        l1 := st.l1 + p.tau • st.l2 + (p.tau ^ 2 / 2) • st.l3 + (p.tau ^ 2 * p.beta2) • dl3
        l2 := st.l2 + p.tau • st.l3 + (p.tau * p.gamma2) • dl3
        l3 := l3_next } :=
  rfl

/-- When $\mathbf{M} \mathbf{M}^{-1} = \mathbf{I}$ and $\alpha_1, \alpha_2 \ne 0$,
`fourthOrderStep` solves both decoupled mass systems (`Explicitrev4.tex`, Eq. (7)). -/
theorem fourthOrderStep_solves_stage_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]
    {p : FourthOrderParams R} (ha1 : p.alpha1 ≠ 0) (ha2 : p.alpha2 ≠ 0)
    {M M_inv : Matrix ι ι R} (hMinv : M * M_inv = 1) (C K : Matrix ι ι R)
    (st : FourthOrderState ι R) (f_alpha1 f3_alpha2 : ι → R) :
    let st' := fourthOrderStep p M M_inv C K st f_alpha1 f3_alpha2
    M *ᵥ fourthOrderAlphaAccel p.alpha1 p.tau st st'.a + C *ᵥ st.v + K *ᵥ st.u = f_alpha1 ∧
    M *ᵥ fourthOrderAlphaL3 p.alpha2 st.l3 st'.l3 + C *ᵥ st.l2 + K *ᵥ st.l1 = f3_alpha2 := by
  dsimp only [fourthOrderStep, fourthOrderAlphaAccel, fourthOrderResidualP, fourthOrderAlphaL3]
  refine ⟨?_, ?_⟩
  · have hp :
        st.a + p.tau • st.l1 + (p.tau ^ 2 / 2) • st.l2 + (p.tau ^ 3 / 6) • st.l3 +
          p.alpha1⁻¹ •
            (M_inv *ᵥ
              (f_alpha1 -
                M *ᵥ (st.a + p.tau • st.l1 + (p.tau ^ 2 / 2) • st.l2 + (p.tau ^ 3 / 6) • st.l3) -
                C *ᵥ st.v - K *ᵥ st.u)) -
          st.a - p.tau • st.l1 - (p.tau ^ 2 / 2) • st.l2 - (p.tau ^ 3 / 6) • st.l3 =
        p.alpha1⁻¹ •
          (M_inv *ᵥ
            (f_alpha1 -
              M *ᵥ (st.a + p.tau • st.l1 + (p.tau ^ 2 / 2) • st.l2 + (p.tau ^ 3 / 6) • st.l3) -
              C *ᵥ st.v - K *ᵥ st.u)) := by
      abel
    rw [hp, smul_smul, mul_inv_cancel₀ ha1, one_smul, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
    abel
  · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ha2, one_smul, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
    abel

/-! ### 4. General $2k$-th Order Explicit Generalized-$\alpha$ Method -/

/-- Algorithmic parameters $(\alpha_j, \alpha_{fj}, \beta_j, \gamma_j)_{j=1}^k$ and time step $\tau$
for the $2k$-th order ($k \ge 2$) explicit generalized-$\alpha$ scheme. -/
@[ext] structure HighOrderParams (k : ℕ) (R : Type*) where
  /-- Inertial stage parameters $\alpha_1, \dots, \alpha_k$. -/
  alpha : Fin k → R
  /-- Force evaluation stage parameters $\alpha_{f1}, \dots, \alpha_{fk}$. -/
  alphaF : Fin k → R
  /-- Displacement/derivative correction weights $\beta_1, \dots, \beta_k$. -/
  beta : Fin k → R
  /-- Velocity/derivative correction weights $\gamma_1, \dots, \gamma_k$. -/
  gamma : Fin k → R
  /-- Time step size $\tau$. -/
  tau : R

/-- General $2k$-th order temporal accuracy condition
$\gamma_j = \frac{1}{2} - \alpha_{fj} + \alpha_j$ for all $j \in \{0, \dots, k-1\}$. -/
def HighOrderParams.IsOrder2k {k : ℕ} {R : Type*} [Field R] (p : HighOrderParams k R) : Prop :=
  ∀ j : Fin k, p.gamma j = 1 / 2 - p.alphaF j + p.alpha j

/-- Unfolding characterization of `HighOrderParams.IsOrder2k`. -/
lemma HighOrderParams.isOrder2k_iff {k : ℕ} {R : Type*} [Field R] (p : HighOrderParams k R) :
    p.IsOrder2k ↔ ∀ j : Fin k, p.gamma j = 1 / 2 - p.alphaF j + p.alpha j :=
  Iff.rfl

/-- State representation $(U_n, V_n, A_n, \mathcal{L}^1(A_n), \dots, \mathcal{L}^{3k-3}(A_n))$
for the $2k$-th order explicit generalized-$\alpha$ method, where `derivs m` stores
$\mathcal{L}^m(A_n)$ (`derivs 0 = A_n`). -/
@[ext] structure HighOrderState (k : ℕ) (ι R : Type*) where
  /-- Discrete displacement $U_n$. -/
  u : ι → R
  /-- Discrete velocity $V_n$. -/
  v : ι → R
  /-- Acceleration and its discrete time derivatives $\mathcal{L}^0(A_n), \dots,
  \mathcal{L}^{3k-3}(A_n)$. -/
  derivs : Fin (3 * k - 2) → ι → R

/-- Safe `ℕ`-indexed accessor for `HighOrderState.derivs`, returning `0` out of bounds. -/
def HighOrderState.derivAt {k : ℕ} {ι R : Type*} [Zero R]
    (st : HighOrderState k ι R) (m : ℕ) : ι → R :=
  if hm : m < 3 * k - 2 then st.derivs ⟨m, hm⟩ else 0

/-- Truncated Taylor predictor for stage $j \in \{0, \dots, k-1\}$:
$\sum_{r=0}^{3(k-1-j)} \frac{\tau^r}{r!} \mathcal{L}^{3j+r}(A_n)$. -/
def highOrderTaylorPred {k : ℕ} {ι R : Type*} [Field R] (tau : R)
    (st : HighOrderState k ι R) (j : Fin k) : ι → R :=
  ∑ r ∈ Finset.range (3 * (k - 1 - j.1) + 1),
    (tau ^ r / (Nat.factorial r : R)) • st.derivAt (3 * j.1 + r)

/-- Stage residual $P_{n,j} = \mathcal{L}^{3j}(A_{n+1}) - \mathrm{pred}_j(A_n)$ for
$j \in \{0, \dots, k-1\}$ (note that for $j = k - 1$, $P_{n,k-1} = \llbracket
\mathcal{L}^{3k-3}(A_n) \rrbracket$). -/
def highOrderRemainder {k : ℕ} {ι R : Type*} [Field R] (tau : R)
    (st : HighOrderState k ι R) (j : Fin k) (stage_next : ι → R) : ι → R :=
  stage_next - highOrderTaylorPred tau st j

/-- Intermediate stage variable $\mathcal{L}^{3j}(A_n)^{\alpha_j} = \mathrm{pred}_j(A_n) +
\alpha_j P_{n,j}$ for $j \in \{0, \dots, k-1\}$. -/
def highOrderAlphaStage {k : ℕ} {ι R : Type*} [Field R] (alpha_j tau : R)
    (st : HighOrderState k ι R) (j : Fin k) (stage_next : ι → R) : ι → R :=
  highOrderTaylorPred tau st j + alpha_j • highOrderRemainder tau st j stage_next

/-- Stage solve for $\mathcal{L}^{3j}(A_{n+1})$ at stage $j \in \{0, \dots, k-1\}$. -/
def highOrderStageNext {k : ℕ} {ι R : Type*} [Fintype ι] [Field R]
    (p : HighOrderParams k R) (M M_inv C K : Matrix ι ι R)
    (st : HighOrderState k ι R) (f_j : ι → R) (j : Fin k) : ι → R :=
  let pred := highOrderTaylorPred p.tau st j
  let dampTerm := if j.1 = 0 then st.v else st.derivAt (3 * j.1 - 1)
  let stiffTerm := if j.1 = 0 then st.u else st.derivAt (3 * j.1 - 2)
  pred + (p.alpha j)⁻¹ • (M_inv *ᵥ (f_j - M *ᵥ pred - C *ᵥ dampTerm - K *ᵥ stiffTerm))

/-- When $\mathbf{M} \mathbf{M}^{-1} = \mathbf{I}$ and $\alpha_j \ne 0$, `highOrderStageNext`
solves the $j$-th decoupled stage equation (`Explicitrev4.tex`, Eq. (28)). -/
theorem highOrderStageNext_solves_stage_eq {k : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Field R] {p : HighOrderParams k R} (j : Fin k) (haj : p.alpha j ≠ 0)
    {M M_inv : Matrix ι ι R} (hMinv : M * M_inv = 1) (C K : Matrix ι ι R)
    (st : HighOrderState k ι R) (f_j : ι → R) :
    let stage_next := highOrderStageNext p M M_inv C K st f_j j
    let dampTerm := if j.1 = 0 then st.v else st.derivAt (3 * j.1 - 1)
    let stiffTerm := if j.1 = 0 then st.u else st.derivAt (3 * j.1 - 2)
    M *ᵥ highOrderAlphaStage (p.alpha j) p.tau st j stage_next +
      C *ᵥ dampTerm + K *ᵥ stiffTerm = f_j := by
  dsimp only [highOrderStageNext, highOrderAlphaStage, highOrderRemainder]
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ haj, one_smul, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
  abel

/-- One time step of the $2k$-th order explicit generalized-$\alpha$ method for $k \ge 2$
given the $k$ forcing vectors `f_stages : Fin k → ι → R`. -/
def highOrderStep {k : ℕ} [NeZero k] {ι R : Type*} [Fintype ι] [Field R]
    (p : HighOrderParams k R) (M M_inv C K : Matrix ι ι R)
    (st : HighOrderState k ι R) (f_stages : Fin k → ι → R) : HighOrderState k ι R :=
  let j0 : Fin k := 0
  let p0 := highOrderRemainder p.tau st j0 (highOrderStageNext p M M_inv C K st (f_stages j0) j0)
  { u := st.u + p.tau • st.v +
      ∑ m ∈ Finset.range (3 * k - 2),
        (p.tau ^ (m + 2) / (Nat.factorial (m + 2) : R)) • st.derivAt m +
      (p.beta j0 * p.tau ^ 2) • p0
    v := st.v +
      ∑ m ∈ Finset.range (3 * k - 2),
        (p.tau ^ (m + 1) / (Nat.factorial (m + 1) : R)) • st.derivAt m +
      (p.gamma j0 * p.tau) • p0
    derivs := fun idx ↦
      if idx.1 % 3 = 0 then
        let j : Fin k := Fin.ofNat k (idx.1 / 3)
        highOrderStageNext p M M_inv C K st (f_stages j) j
      else if idx.1 % 3 = 1 then
        let j : Fin k := Fin.ofNat k (idx.1 / 3 + 1)
        let pj := highOrderRemainder p.tau st j (highOrderStageNext p M M_inv C K st (f_stages j) j)
        (∑ r ∈ Finset.range (3 * (k - 1 - j.1) + 3),
          (p.tau ^ r / (Nat.factorial r : R)) • st.derivAt (idx.1 + r)) +
          (p.tau ^ 2 * p.beta j) • pj
      else
        let j : Fin k := Fin.ofNat k (idx.1 / 3 + 1)
        let pj := highOrderRemainder p.tau st j (highOrderStageNext p M M_inv C K st (f_stages j) j)
        (∑ r ∈ Finset.range (3 * (k - 1 - j.1) + 2),
          (p.tau ^ r / (Nat.factorial r : R)) • st.derivAt (idx.1 + r)) +
          (p.tau * p.gamma j) • pj }

/-- When $\mathbf{M} \mathbf{M}^{-1} = \mathbf{I}$ and $\alpha_j \ne 0$ for all stages,
`highOrderStep` solves every decoupled stage equation (`Explicitrev4.tex`, Eq. (28)). -/
theorem highOrderStep_solves_stage_eq {k : ℕ} [NeZero k] {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Field R] {p : HighOrderParams k R} (halpha : ∀ j : Fin k, p.alpha j ≠ 0)
    {M M_inv : Matrix ι ι R} (hMinv : M * M_inv = 1) (C K : Matrix ι ι R)
    (st : HighOrderState k ι R) (f_stages : Fin k → ι → R) (j : Fin k) :
    let st' := highOrderStep p M M_inv C K st f_stages
    let dampTerm := if j.1 = 0 then st.v else st.derivAt (3 * j.1 - 1)
    let stiffTerm := if j.1 = 0 then st.u else st.derivAt (3 * j.1 - 2)
    M *ᵥ highOrderAlphaStage (p.alpha j) p.tau st j (st'.derivAt (3 * j.1)) +
      C *ᵥ dampTerm + K *ᵥ stiffTerm = f_stages j := by
  have hk_pos : 0 < k := NeZero.pos k
  have hm : 3 * j.1 < 3 * k - 2 := by omega
  have hfin : Fin.ofNat k (3 * j.1 / 3) = j := by
    ext
    simp [Nat.mul_div_right _ (by decide : 0 < 3)]
  have hderiv : (highOrderStep p M M_inv C K st f_stages).derivAt (3 * j.1) =
      highOrderStageNext p M M_inv C K st (f_stages j) j := by
    simp only [HighOrderState.derivAt, dite_eq_left_iff, highOrderStep, Nat.mul_mod_right,
      ↓reduceIte, hfin]
    intro h
    exact absurd hm h
  dsimp only
  rw [hderiv]
  exact highOrderStageNext_solves_stage_eq j (halpha j) hMinv C K st (f_stages j)

/-- Embedding of a `FourthOrderParams` record into `HighOrderParams 2`. -/
def FourthOrderParams.toHighOrder {R : Type*} (p : FourthOrderParams R) :
    HighOrderParams 2 R where
  alpha := ![p.alpha1, p.alpha2]
  alphaF := ![p.alphaF1, p.alphaF2]
  beta := ![p.beta1, p.beta2]
  gamma := ![p.gamma1, p.gamma2]
  tau := p.tau

/-- Embedding of a `FourthOrderState` into `HighOrderState 2`. -/
def FourthOrderState.toHighOrder {ι R : Type*} (st : FourthOrderState ι R) :
    HighOrderState 2 ι R where
  u := st.u
  v := st.v
  derivs := ![st.a, st.l1, st.l2, st.l3]

/-- **Specialization identity ($k = 2$)**: `highOrderStep` for $k = 2$ coincides
component-by-component with `fourthOrderStep`. -/
theorem highOrderStep_two_eq_fourthOrderStep {ι R : Type*} [Fintype ι] [Field R]
    (p : FourthOrderParams R) (M M_inv C K : Matrix ι ι R)
    (st : FourthOrderState ι R) (f_alpha1 f3_alpha2 : ι → R) :
    highOrderStep p.toHighOrder M M_inv C K st.toHighOrder ![f_alpha1, f3_alpha2] =
      (fourthOrderStep p M M_inv C K st f_alpha1 f3_alpha2).toHighOrder := by
  ext idx
  · simp [highOrderStep, fourthOrderStep, FourthOrderParams.toHighOrder,
      FourthOrderState.toHighOrder, highOrderStageNext, HighOrderState.derivAt,
      highOrderRemainder, highOrderTaylorPred, fourthOrderResidualP,
      Finset.sum_range_succ, Nat.factorial]
    ring
  · simp [highOrderStep, fourthOrderStep, FourthOrderParams.toHighOrder,
      FourthOrderState.toHighOrder, highOrderStageNext, HighOrderState.derivAt,
      highOrderRemainder, highOrderTaylorPred, fourthOrderResidualP,
      Finset.sum_range_succ, Nat.factorial]
    ring
  · fin_cases idx
    · simp [highOrderStep, fourthOrderStep, FourthOrderParams.toHighOrder,
        FourthOrderState.toHighOrder, highOrderStageNext, HighOrderState.derivAt,
        highOrderRemainder, highOrderTaylorPred, fourthOrderResidualP,
        Finset.sum_range_succ, Nat.factorial]
    · suffices h : p.tau ^ 2 / (1 + 1) = p.tau ^ 2 / 2 ∨ st.l3 _ = 0 by
        simpa [highOrderStep, fourthOrderStep, FourthOrderParams.toHighOrder,
          FourthOrderState.toHighOrder, highOrderStageNext, HighOrderState.derivAt,
          highOrderRemainder, highOrderTaylorPred, fourthOrderResidualP,
          Finset.sum_range_succ, Nat.factorial] using h
      left
      norm_num
    · simp [highOrderStep, fourthOrderStep, FourthOrderParams.toHighOrder,
        FourthOrderState.toHighOrder, highOrderStageNext, HighOrderState.derivAt,
        highOrderRemainder, highOrderTaylorPred, fourthOrderResidualP,
        Finset.sum_range_succ, Nat.factorial]
    · simp [highOrderStep, fourthOrderStep, FourthOrderParams.toHighOrder,
        FourthOrderState.toHighOrder, highOrderStageNext, HighOrderState.derivAt,
        highOrderRemainder, highOrderTaylorPred, fourthOrderResidualP,
        Finset.sum_range_succ, Nat.factorial]

/-! ### 5. Single-Patch and Conforming Multi-Patch Isogeometric Carriers -/

/-- Closed reference unit hypercube $[0, 1]^d \subset \mathbb{R}^d$. -/
def parametricUnitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `parametricUnitCube`. -/
theorem parametricUnitCube_def (d : ℕ) :
    parametricUnitCube d = Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 :=
  rfl

/-- Single-patch $C^1$ geometry parametrization $\mathbf{F} : [0, 1]^d \to \overline{\Omega} \subset
\mathbb{R}^d$ (`Explicitrev4.tex`, Section 5.2, Assumption 3). -/
structure SinglePatchGeometry (d : ℕ) where
  /-- Closed physical patch domain $\overline{\Omega} \subset \mathbb{R}^d$. -/
  closedDomain : Set (Fin d → ℝ)
  /-- Parametrization mapping $\mathbf{F} : \mathbb{R}^d \to \mathbb{R}^d$. -/
  toFun : (Fin d → ℝ) → (Fin d → ℝ)
  /-- Invertibility of $\mathbf{F}$ from $[0, 1]^d$ onto $\overline{\Omega}$. -/
  bijOn : Set.BijOn toFun (parametricUnitCube d) closedDomain
  /-- $C^1$ regularity $\mathbf{F} \in C^1([0, 1]^d)$ (Assumption 3). -/
  contDiffOn : ContDiffOn ℝ 1 toFun (parametricUnitCube d)

/-- Bijection $[0, 1]^d \simeq \overline{\Omega}$ induced by `SinglePatchGeometry.bijOn`. -/
noncomputable def SinglePatchGeometry.equiv {d : ℕ} (G : SinglePatchGeometry d) :
    parametricUnitCube d ≃ G.closedDomain :=
  G.bijOn.equiv G.toFun

/-- Jacobian determinant $\det(D\mathbf{F}(\boldsymbol{\xi}))$ defined directly from the
Fréchet derivative of `G.toFun` (`Explicitrev4.tex`, Eq. (45)). -/
noncomputable def SinglePatchGeometry.jacDet {d : ℕ} (G : SinglePatchGeometry d)
    (ξ : Fin d → ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ G.toFun ξ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))

/-- Definitional unfolding of `SinglePatchGeometry.jacDet`. -/
theorem SinglePatchGeometry.jacDet_def {d : ℕ} (G : SinglePatchGeometry d) (ξ : Fin d → ℝ) :
    G.jacDet ξ = LinearMap.det (fderiv ℝ G.toFun ξ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :=
  rfl

/-- Positive lower Jacobian determinant bound $\det(D\mathbf{F}(\boldsymbol{\xi})) \ge \delta > 0$
on $[0, 1]^d$ (`Explicitrev4.tex`, Assumption 3). -/
def SinglePatchGeometry.IsRegular {d : ℕ} (G : SinglePatchGeometry d) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ ξ ∈ parametricUnitCube d, δ ≤ G.jacDet ξ

/-- Definitional unfolding of `SinglePatchGeometry.IsRegular`. -/
theorem SinglePatchGeometry.isRegular_def {d : ℕ} (G : SinglePatchGeometry d) (δ : ℝ) :
    G.IsRegular δ = (0 < δ ∧ ∀ ξ ∈ parametricUnitCube d, δ ≤ G.jacDet ξ) :=
  rfl

/-- Characterization of `SinglePatchGeometry.IsRegular`. -/
@[simp, grind =]
theorem SinglePatchGeometry.isRegular_iff {d : ℕ} (G : SinglePatchGeometry d) (δ : ℝ) :
    G.IsRegular δ ↔ 0 < δ ∧ ∀ ξ ∈ parametricUnitCube d, δ ≤ G.jacDet ξ :=
  Iff.rfl

/-- Conforming multi-patch degree-of-freedom gluing maps
$G^{(r)} : \mathrm{Fin}(N_{\mathrm{dof}}^{(r)}) \to \mathcal{J}$
(`Explicitrev4.tex`, Section 5.3). -/
structure MultiPatchGluing (numPatches : ℕ) (localNumDof : Fin numPatches → ℕ)
    (globalNumDof : ℕ) where
  /-- Patch-to-global degree-of-freedom map $G^{(r)}$. -/
  gluing : ∀ r : Fin numPatches, Fin (localNumDof r) → Fin globalNumDof
  /-- Each patch embeds its local basis functions injectively into the global index set. -/
  gluing_injective : ∀ r : Fin numPatches, Function.Injective (gluing r)
  /-- Every global degree of freedom is supported on at least one patch. -/
  gluing_surjective : ∀ l : Fin globalNumDof,
    ∃ (r : Fin numPatches) (i : Fin (localNumDof r)), gluing r i = l

namespace MultiPatchGluing

variable {numPatches : ℕ} {localNumDof : Fin numPatches → ℕ} {globalNumDof : ℕ}

/-- Set of patch-local index pairs $\mathcal{J}_l = \{(r, i) : G^{(r)}(i) = l\}$
(`Explicitrev4.tex`, Section 5.3). -/
def patchPairs (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (l : Fin globalNumDof) : Finset (Σ r : Fin numPatches, Fin (localNumDof r)) :=
  Finset.univ.filter fun p ↦ G.gluing p.1 p.2 = l

/-- Definitional unfolding of `MultiPatchGluing.patchPairs`. -/
theorem patchPairs_def (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (l : Fin globalNumDof) :
    G.patchPairs l = Finset.univ.filter fun p ↦ G.gluing p.1 p.2 = l :=
  rfl

/-- Patch multiplicity $n_l = \#\mathcal{J}_l$ (`Explicitrev4.tex`, Eq. (41)). -/
def multiplicity (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (l : Fin globalNumDof) : ℕ :=
  (G.patchPairs l).card

/-- Definitional unfolding of `MultiPatchGluing.multiplicity`. -/
theorem multiplicity_def (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (l : Fin globalNumDof) :
    G.multiplicity l = (G.patchPairs l).card :=
  rfl

/-- Maximum number of adjacent patches $N_{\mathrm{adj}} = \max_{l \in \mathcal{J}} n_l$
(`Explicitrev4.tex`, Eq. (42)). -/
def maxAdjPatches (G : MultiPatchGluing numPatches localNumDof globalNumDof) : ℕ :=
  Finset.sup Finset.univ fun l : Fin globalNumDof ↦ G.multiplicity l

/-- Definitional unfolding of `MultiPatchGluing.maxAdjPatches`. -/
theorem maxAdjPatches_def (G : MultiPatchGluing numPatches localNumDof globalNumDof) :
    G.maxAdjPatches = Finset.sup Finset.univ fun l : Fin globalNumDof ↦ G.multiplicity l :=
  rfl

/-- Global index subset $\mathcal{J}^{(r)} = \mathrm{range}(G^{(r)}) \subseteq \mathcal{J}$
(`Explicitrev4.tex`, Section 5.3). -/
def patchGlobalIndices (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (r : Fin numPatches) : Finset (Fin globalNumDof) :=
  Finset.univ.image (G.gluing r)

/-- Definitional unfolding of `MultiPatchGluing.patchGlobalIndices`. -/
theorem patchGlobalIndices_def (G : MultiPatchGluing numPatches localNumDof globalNumDof)
    (r : Fin numPatches) :
    G.patchGlobalIndices r = Finset.univ.image (G.gluing r) :=
  rfl

end MultiPatchGluing

/-- Conforming multi-patch spline space on $\overline{\Omega} = \bigcup_r \overline{\Omega^{(r)}}$
satisfying interface continuity (`Explicitrev4.tex`, Assumption 2, Eqs. (43)–(44)). -/
structure ConformingMultiPatchSpace (d numPatches : ℕ) (localNumDof : Fin numPatches → ℕ)
    (globalNumDof : ℕ) where
  /-- Conforming DOF gluing maps $G^{(r)}$. -/
  gluingData : MultiPatchGluing numPatches localNumDof globalNumDof
  /-- Closed subdomain $\overline{\Omega^{(r)}} \subset \mathbb{R}^d$. -/
  patchClosure : Fin numPatches → Set (Fin d → ℝ)
  /-- Local physical spline basis functions $B^{(r)}_i$. -/
  localBasis : ∀ r : Fin numPatches, Fin (localNumDof r) → (Fin d → ℝ) → ℝ
  /-- Each local basis function vanishes outside $\overline{\Omega^{(r)}}$. -/
  support_subset : ∀ r i x, localBasis r i x ≠ 0 → x ∈ patchClosure r
  /-- Interface conformity: glued local basis functions agree on $\overline{\Omega^{(r)}} \cap
  \overline{\Omega^{(s)}}$. -/
  conformity : ∀ r s i j, gluingData.gluing r i = gluingData.gluing s j →
    ∀ x ∈ patchClosure r ∩ patchClosure s, localBasis r i x = localBasis s j x

namespace ConformingMultiPatchSpace

/-- Global continuous multi-patch basis function $B_l(\mathbf{x})$
(`Explicitrev4.tex`, Eq. (43)). -/
noncomputable def globalBasis {d numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (S : ConformingMultiPatchSpace d numPatches localNumDof globalNumDof)
    (l : Fin globalNumDof) (x : Fin d → ℝ) : ℝ := by
  classical
  exact if h : ∃ p : Σ r : Fin numPatches, Fin (localNumDof r),
      x ∈ S.patchClosure p.1 ∧ S.gluingData.gluing p.1 p.2 = l
    then S.localBasis (Classical.choose h).1 (Classical.choose h).2 x
    else 0

/-- Definitional unfolding of `ConformingMultiPatchSpace.globalBasis`. -/
theorem globalBasis_def {d numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (S : ConformingMultiPatchSpace d numPatches localNumDof globalNumDof)
    (l : Fin globalNumDof) (x : Fin d → ℝ) :
    S.globalBasis l x = by
      classical
      exact if h : ∃ p : Σ r : Fin numPatches, Fin (localNumDof r),
          x ∈ S.patchClosure p.1 ∧ S.gluingData.gluing p.1 p.2 = l
        then S.localBasis (Classical.choose h).1 (Classical.choose h).2 x
        else 0 :=
  rfl

/-- On $\overline{\Omega^{(r)}}$, $B_{G^{(r)}(i)}(\mathbf{x}) = B^{(r)}_i(\mathbf{x})$ by
interface conformity. -/
theorem globalBasis_eq_localBasis {d numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (S : ConformingMultiPatchSpace d numPatches localNumDof globalNumDof)
    (r : Fin numPatches) (i : Fin (localNumDof r)) {x : Fin d → ℝ}
    (hx : x ∈ S.patchClosure r) :
    S.globalBasis (S.gluingData.gluing r i) x = S.localBasis r i x := by
  classical
  have hex : ∃ p : Σ s : Fin numPatches, Fin (localNumDof s),
      x ∈ S.patchClosure p.1 ∧ S.gluingData.gluing p.1 p.2 = S.gluingData.gluing r i :=
    ⟨⟨r, i⟩, hx, rfl⟩
  simp only [globalBasis, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  exact S.conformity _ r _ i hspec.2 x ⟨hspec.1, hx⟩

/-- Global conforming multi-patch space $V_h = \mathrm{span}\{B_l : l \in \mathcal{J}\}$
(`Explicitrev4.tex`, Eq. (44)). -/
noncomputable def globalSpace {d numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (S : ConformingMultiPatchSpace d numPatches localNumDof globalNumDof) :
    Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range S.globalBasis)

/-- Definitional unfolding of `ConformingMultiPatchSpace.globalSpace`. -/
theorem globalSpace_def {d numPatches : ℕ} {localNumDof : Fin numPatches → ℕ}
    {globalNumDof : ℕ} (S : ConformingMultiPatchSpace d numPatches localNumDof globalNumDof) :
    S.globalSpace = Submodule.span ℝ (Set.range S.globalBasis) :=
  rfl

end ConformingMultiPatchSpace

end Papers.arxiv_2102_11536
