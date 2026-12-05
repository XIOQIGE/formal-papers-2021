module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Chung, Justin Krueger, Honghu Liu,
   "Least-Squares Finite Element Method for Ordinary Differential Equations", arXiv:2109.15133,
   https://arxiv.org/abs/2109.15133. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalEnergy.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalEnergy.PiecewiseLinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2109_15133.AuxiliaryEstimates
public import Papers.arxiv_2109_15133.Convergence
public import Papers.arxiv_2109_15133.Formulation
public import Papers.arxiv_2109_15133.LinearNormalEquations

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Intended-Domain Witnesses and Variational-to-Kronecker Bridge

This module provides:
1. A genuinely coupled 2D nonlinear ODE system on `[0, 1]` with nonzero second derivative `D²F`,
   non-piecewise-linear smooth trajectory `y_*(t) = (t², t + 1)`, and nonzero smooth forcing `f`,
   certifying that all hypotheses of Theorem `\label{Thm_convergence}` and the unconditional
   optimal `L²` error estimate Theorem `\label{Thm_errest}` hold jointly on an intended-domain
   nonlinear problem.
2. An exact variational bridge connecting the autonomous and non-autonomous energy-space
   functionals `lsfemObjective` and `nonautonomousLsfemObjective` (`Formulation.lean`) for
   constant-matrix and time-varying linear ODEs `y'(t) = A(t) y(t) + b(t)` with the Section 4
   Kronecker-product normal equations (`LinearNormalEquations.lean`).

All results are proved under standard Lean axioms.

## Main declarations

* 2D coupled nonlinear ODE witness: `witnessField`, `witnessExactFun`, `witnessForcingFun`,
  `witnessInit`, `witnessExactSol`, `witnessForcingH1`, `contDiff_witnessField`,
  `fderiv2_witnessField_ne_zero`, `isStrongSolution_witnessExactSol`,
  `witnessExactSol_notMem_p1Submodule_two`, `witness_convergence_and_optimal_error`.
* Variational-to-Kronecker bridge: `linearFieldOfMatrix`, `timeLinearField`, `timeLinearField_def`,
  `contForcingLp`, `linearTrialEnergy`, `linearTrialSubmodule`,
  `lsfemObjective_linearTrialEnergy_eq`, `isLsfemMinimizer_linearTrialSubmodule_iff_normalEq`,
  `isLsfemMinimizer_linearTrialSubmodule_iff_eq_inv_mulVec`,
  `nonautonomousLsfemObjective_linearTrialEnergy_eq`,
  `isNonautonomousLsfemMinimizer_linearTrialSubmodule_iff_normalEq`,
  `isNonautonomousLsfemMinimizer_linearTrialSubmodule_iff_eq_inv_mulVec`.

## Source correspondence

`lsfem_arXiv.tex` (`arXiv:2109.15133v1`):
* Sections 2.2 and 3: joint non-vacuity and
  non-degeneracy witness for Assumptions `(A1)`, `(A2)`, and `\eqref{eq_M_cond_recall}`.
* Section 4 (`\label{eq:nonhonmo}`, lines 792–821): equivalence between the continuous variational
  least-squares minimization problem `\eqref{Eq_opt_FEM}` over finite-element trial spaces and the
  Kronecker-product linear normal equations `(Q + Rᵀ R) x_* = p + Rᵀ g`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral FiniteElement
  FiniteElement.IntervalEnergySpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2109_15133

/-! ### 1. Joint 2D Coupled Nonlinear ODE Intended-Domain Witness -/

section CoupledNonlinearWitness

private local instance instFactZeroLtOne_witness : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private def coordCLM {d : ℕ} (i : Fin d) : State d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap

private lemma coordCLM_apply {d : ℕ} (i : Fin d) (x : State d) : coordCLM i x = x.ofLp i := rfl

private lemma norm_coordCLM_le {d : ℕ} (i : Fin d) (x : State d) :
    |x.ofLp i| ≤ ‖x‖ := by
  have h1 : ‖x.ofLp i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  simpa only [Real.norm_eq_abs] using h1

private def pairToState2 : ℝ × ℝ →L[ℝ] State 2 :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      map_add' := fun p q ↦ by
        apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
      map_smul' := fun c p ↦ by
        apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl }
    2 fun p ↦ by
      change ‖(WithLp.toLp 2 ![p.1, p.2] : State 2)‖ ≤ 2 * ‖p‖
      have hsq : ‖(WithLp.toLp 2 ![p.1, p.2] : State 2)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h1 : |p.1| ≤ ‖p‖ := by
        simpa only [Real.norm_eq_abs] using norm_fst_le p
      have h2 : |p.2| ≤ ‖p‖ := by
        simpa only [Real.norm_eq_abs] using norm_snd_le p
      have hsq1 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [← sq_abs p.1]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsq2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [← sq_abs p.2]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith [norm_nonneg (WithLp.toLp 2 ![p.1, p.2] : State 2), norm_nonneg p]

private lemma pairToState2_apply (a b : ℝ) :
    pairToState2 (a, b) = WithLp.toLp 2 ![a, b] := rfl

/-- Genuinely coupled 2D nonlinear quadratic vector field
`F(x₀, x₁) = ((1 / 100) * x₁², (1 / 100) * x₀ * x₁)` on `State 2`. -/
def witnessField (x : State 2) : State 2 :=
  WithLp.toLp 2 ![(1 / 100 : ℝ) * (x.ofLp 1) ^ 2, (1 / 100 : ℝ) * x.ofLp 0 * x.ofLp 1]

/-- Unfolding identity for `witnessField`. -/
theorem witnessField_def (x : State 2) :
    witnessField x =
      WithLp.toLp 2 ![(1 / 100 : ℝ) * (x.ofLp 1) ^ 2, (1 / 100 : ℝ) * x.ofLp 0 * x.ofLp 1] := by
  rfl

/-- Exact smooth trajectory `y_*(t) = (t², t + 1)` on `[0, 1]`. -/
def witnessExactFun (t : ℝ) : State 2 :=
  WithLp.toLp 2 ![t ^ 2, t + 1]

/-- Unfolding identity for `witnessExactFun`. -/
theorem witnessExactFun_def (t : ℝ) :
    witnessExactFun t = WithLp.toLp 2 ![t ^ 2, t + 1] := by rfl

/-- Smooth forcing `f(t) = y_*'(t) - F(y_*(t))` corresponding to `witnessExactFun`. -/
def witnessForcingFun (t : ℝ) : State 2 :=
  WithLp.toLp 2
    ![2 * t - (1 / 100 : ℝ) * (t + 1) ^ 2, 1 - (1 / 100 : ℝ) * t ^ 2 * (t + 1)]

/-- Unfolding identity for `witnessForcingFun`. -/
theorem witnessForcingFun_def (t : ℝ) :
    witnessForcingFun t =
      WithLp.toLp 2
        ![2 * t - (1 / 100 : ℝ) * (t + 1) ^ 2, 1 - (1 / 100 : ℝ) * t ^ 2 * (t + 1)] := by rfl

/-- Initial value `g = (0, 1)` of `witnessExactFun` at `t = 0`. -/
def witnessInit : State 2 := WithLp.toLp 2 ![(0 : ℝ), 1]

/-- Unfolding identity for `witnessInit`. -/
theorem witnessInit_def : witnessInit = WithLp.toLp 2 ![(0 : ℝ), 1] := by rfl

private lemma witnessField_eq_comp :
    witnessField = fun x : State 2 ↦
      pairToState2 ((1 / 100 : ℝ) * (coordCLM 1 x * coordCLM 1 x),
        (1 / 100 : ℝ) * (coordCLM 0 x * coordCLM 1 x)) := by
  ext x i
  fin_cases i
  · simp [witnessField, pairToState2_apply, coordCLM_apply, sq]
  · simp [witnessField, pairToState2_apply, coordCLM_apply]; ring

/-- `witnessField` is `C³` smooth on `State 2`. -/
theorem contDiff_witnessField : ContDiff ℝ 3 witnessField := by
  rw [witnessField_eq_comp]
  have hc0 : ContDiff ℝ 3 (coordCLM (d := 2) 0) := (coordCLM 0).contDiff
  have hc1 : ContDiff ℝ 3 (coordCLM (d := 2) 1) := (coordCLM 1).contDiff
  have h1 : ContDiff ℝ 3 (fun x : State 2 ↦ (1 / 100 : ℝ) * (coordCLM 1 x * coordCLM 1 x)) :=
    contDiff_const.mul (hc1.mul hc1)
  have h2 : ContDiff ℝ 3 (fun x : State 2 ↦ (1 / 100 : ℝ) * (coordCLM 0 x * coordCLM 1 x)) :=
    contDiff_const.mul (hc0.mul hc1)
  exact pairToState2.contDiff.comp (h1.prodMk h2)

private def witnessFieldDerivCLM (x : State 2) : State 2 →L[ℝ] State 2 :=
  pairToState2.comp
    ((((1 / 100 : ℝ) * (2 * x.ofLp 1)) • coordCLM 1).prod
      (((1 / 100 : ℝ) * x.ofLp 1) • coordCLM 0 + ((1 / 100 : ℝ) * x.ofLp 0) • coordCLM 1))

private lemma witnessFieldDerivCLM_apply (x v : State 2) :
    witnessFieldDerivCLM x v =
      WithLp.toLp 2
        ![(1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1,
          (1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1] := by
  apply WithLp.ofLp_injective; ext i
  change (pairToState2
    ((1 / 100 : ℝ) * (2 * x.ofLp 1) * v.ofLp 1,
      (1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1)).ofLp i = _
  rw [pairToState2_apply]
  fin_cases i
  · change (1 / 100 : ℝ) * (2 * x.ofLp 1) * v.ofLp 1 = (1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1
    ring
  · rfl

private lemma hasFDerivAt_witnessField (x : State 2) :
    HasFDerivAt witnessField (witnessFieldDerivCLM x) x := by
  rw [witnessField_eq_comp]
  have h0 : HasFDerivAt (coordCLM (d := 2) 0) (coordCLM 0) x := (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (coordCLM (d := 2) 1) (coordCLM 1) x := (coordCLM 1).hasFDerivAt
  have hf1 : HasFDerivAt (fun z : State 2 ↦ (1 / 100 : ℝ) * (coordCLM 1 z * coordCLM 1 z))
      (((1 / 100 : ℝ) * (2 * x.ofLp 1)) • coordCLM 1) x := by
    have hmul := (h1.mul h1).const_mul (1 / 100 : ℝ)
    convert hmul using 1
    ext v
    simp [coordCLM_apply]; ring
  have hf2 : HasFDerivAt (fun z : State 2 ↦ (1 / 100 : ℝ) * (coordCLM 0 z * coordCLM 1 z))
      (((1 / 100 : ℝ) * x.ofLp 1) • coordCLM 0 + ((1 / 100 : ℝ) * x.ofLp 0) • coordCLM 1) x := by
    have hmul := (h0.mul h1).const_mul (1 / 100 : ℝ)
    convert hmul using 1
    ext v
    simp [coordCLM_apply]; ring
  exact pairToState2.hasFDerivAt.comp x (hf1.prodMk hf2)

private lemma fderiv_witnessField (x : State 2) :
    fderiv ℝ witnessField x = witnessFieldDerivCLM x :=
  (hasFDerivAt_witnessField x).fderiv

/-- The second Fréchet derivative of `witnessField` is nonzero at `0`, certifying genuine
nonlinearity of the coupled 2D vector field. -/
theorem fderiv2_witnessField_ne_zero :
    fderiv ℝ (fderiv ℝ witnessField) (0 : State 2) ≠ 0 := by
  have heq : fderiv ℝ witnessField = witnessFieldDerivCLM := funext fderiv_witnessField
  have hlin : IsLinearMap ℝ witnessFieldDerivCLM :=
    { map_add := fun x y ↦ by
        ext v i
        rw [add_apply]
        simp only [witnessFieldDerivCLM_apply, WithLp.ofLp_add, Pi.add_apply]
        fin_cases i <;> simp <;> ring
      map_smul := fun c x ↦ by
        ext v i
        rw [smul_apply]
        simp only [witnessFieldDerivCLM_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        fin_cases i <;> simp <;> ring }
  let L : State 2 →L[ℝ] (State 2 →L[ℝ] State 2) :=
    LinearMap.mkContinuous hlin.mk' 1 fun x ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
      change ‖witnessFieldDerivCLM x v‖ ≤ ‖x‖ * ‖v‖
      rw [witnessFieldDerivCLM_apply]
      have hsq : ‖(WithLp.toLp 2
          ![(1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1,
            (1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1] :
          State 2)‖ ^ 2 =
          ((1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1) ^ 2 +
            ((1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have hx0 : |x.ofLp 0| ≤ ‖x‖ := norm_coordCLM_le 0 x
      have hx1 : |x.ofLp 1| ≤ ‖x‖ := norm_coordCLM_le 1 x
      have hv0 : |v.ofLp 0| ≤ ‖v‖ := norm_coordCLM_le 0 v
      have hv1 : |v.ofLp 1| ≤ ‖v‖ := norm_coordCLM_le 1 v
      have h1 : |(1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1| ≤ (1 / 50 : ℝ) * ‖x‖ * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 50)]
        have hmul := mul_le_mul hx1 hv1 (abs_nonneg _) (norm_nonneg x)
        nlinarith
      have h2 : |(1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1| ≤
          (1 / 50 : ℝ) * ‖x‖ * ‖v‖ := by
        calc |(1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1|
            ≤ |(1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0| +
                |(1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1| := abs_add_le _ _
          _ = (1 / 100 : ℝ) * |x.ofLp 1| * |v.ofLp 0| +
                (1 / 100 : ℝ) * |x.ofLp 0| * |v.ofLp 1| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
          _ ≤ (1 / 100 : ℝ) * ‖x‖ * ‖v‖ + (1 / 100 : ℝ) * ‖x‖ * ‖v‖ := by
              have ha := mul_le_mul hx1 hv0 (abs_nonneg _) (norm_nonneg x)
              have hb := mul_le_mul hx0 hv1 (abs_nonneg _) (norm_nonneg x)
              nlinarith
          _ = (1 / 50 : ℝ) * ‖x‖ * ‖v‖ := by ring
      have h1sq : ((1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1) ^ 2 ≤ ((1 / 50 : ℝ) * ‖x‖ * ‖v‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2sq : ((1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1) ^ 2 ≤
          ((1 / 50 : ℝ) * ‖x‖ * ‖v‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hnn : 0 ≤ ‖x‖ * ‖v‖ := mul_nonneg (norm_nonneg x) (norm_nonneg v)
      nlinarith [norm_nonneg (WithLp.toLp 2
        ![(1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1,
          (1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1] : State 2)]
  have hfd2 : fderiv ℝ (fderiv ℝ witnessField) (0 : State 2) = L := by
    have hEqL : (fderiv ℝ witnessField) = fun x ↦ L x := heq
    rw [hEqL, L.fderiv]
  rw [hfd2]
  intro hzero
  let e1 : State 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hval := congrArg (fun T : State 2 →L[ℝ] (State 2 →L[ℝ] State 2) ↦ (T e1 e1).ofLp 0) hzero
  change (witnessFieldDerivCLM e1 e1).ofLp 0 = 0 at hval
  rw [witnessFieldDerivCLM_apply] at hval
  simp [e1] at hval

private lemma norm_fderiv_witnessField_le (x : State 2) :
    ‖fderiv ℝ witnessField x‖ ≤ (3 / 100 : ℝ) * ‖x‖ := by
  rw [fderiv_witnessField]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [witnessFieldDerivCLM_apply]
  have hsq : ‖(WithLp.toLp 2
      ![(1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1,
        (1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1] :
      State 2)‖ ^ 2 =
      ((1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1) ^ 2 +
        ((1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hx0 : |x.ofLp 0| ≤ ‖x‖ := norm_coordCLM_le 0 x
  have hx1 : |x.ofLp 1| ≤ ‖x‖ := norm_coordCLM_le 1 x
  have hv0 : |v.ofLp 0| ≤ ‖v‖ := norm_coordCLM_le 0 v
  have hv1 : |v.ofLp 1| ≤ ‖v‖ := norm_coordCLM_le 1 v
  have h1 : |(1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1| ≤ (1 / 50 : ℝ) * ‖x‖ * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 50)]
    have hmul := mul_le_mul hx1 hv1 (abs_nonneg _) (norm_nonneg x)
    nlinarith
  have h2 : |(1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1| ≤
      (1 / 50 : ℝ) * ‖x‖ * ‖v‖ := by
    calc |(1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1|
        ≤ |(1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0| + |(1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1| :=
          abs_add_le _ _
      _ = (1 / 100 : ℝ) * |x.ofLp 1| * |v.ofLp 0| + (1 / 100 : ℝ) * |x.ofLp 0| * |v.ofLp 1| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
      _ ≤ (1 / 100 : ℝ) * ‖x‖ * ‖v‖ + (1 / 100 : ℝ) * ‖x‖ * ‖v‖ := by
          have ha := mul_le_mul hx1 hv0 (abs_nonneg _) (norm_nonneg x)
          have hb := mul_le_mul hx0 hv1 (abs_nonneg _) (norm_nonneg x)
          nlinarith
      _ = (1 / 50 : ℝ) * ‖x‖ * ‖v‖ := by ring
  have h1sq : ((1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1) ^ 2 ≤ ((1 / 50 : ℝ) * ‖x‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2sq : ((1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1) ^ 2 ≤
      ((1 / 50 : ℝ) * ‖x‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hnn : 0 ≤ (3 / 100 : ℝ) * ‖x‖ * ‖v‖ := by positivity
  nlinarith [norm_nonneg (WithLp.toLp 2
    ![(1 / 50 : ℝ) * x.ofLp 1 * v.ofLp 1,
      (1 / 100 : ℝ) * x.ofLp 1 * v.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 * v.ofLp 1] : State 2)]

private lemma contDiff_witnessExactFun : ContDiff ℝ 1 witnessExactFun := by
  have heq : witnessExactFun = fun t : ℝ ↦ pairToState2 (t ^ 2, t + 1) := by
    ext t i; fin_cases i <;> rfl
  rw [heq]
  exact pairToState2.contDiff.comp ((contDiff_id.pow 2).prodMk (contDiff_id.add contDiff_const))

private lemma contDiff_witnessForcingFun : ContDiff ℝ 1 witnessForcingFun := by
  have heq : witnessForcingFun = fun t : ℝ ↦
      pairToState2 (2 * t - (1 / 100 : ℝ) * (t + 1) ^ 2,
        1 - (1 / 100 : ℝ) * t ^ 2 * (t + 1)) := by
    ext t i; fin_cases i <;> rfl
  rw [heq]
  have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ 2 * t - (1 / 100 : ℝ) * (t + 1) ^ 2) :=
    (contDiff_const.mul contDiff_id).sub
      (contDiff_const.mul ((contDiff_id.add contDiff_const).pow 2))
  have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ 1 - (1 / 100 : ℝ) * t ^ 2 * (t + 1)) :=
    contDiff_const.sub
      ((contDiff_const.mul (contDiff_id.pow 2)).mul (contDiff_id.add contDiff_const))
  exact pairToState2.contDiff.comp (h1.prodMk h2)

/-- Exact trajectory `y_*(t) = (t², t + 1)` in `EnergySpace 2 1`. -/
def witnessExactSol : EnergySpace 2 1 :=
  ofContDiffOn contDiff_witnessExactFun.contDiffOn

/-- Smooth forcing `f ∈ EnergySpace 2 1` for the 2D coupled nonlinear witness. -/
def witnessForcingH1 : EnergySpace 2 1 :=
  ofContDiffOn contDiff_witnessForcingFun.contDiffOn

/-- Pointwise trace of `witnessExactSol`. -/
@[simp]
theorem evalAtL_witnessExactSol (t : Icc (0 : ℝ) 1) :
    evalAtL t witnessExactSol = witnessExactFun (t : ℝ) :=
  evalAtL_ofContDiffOn _ t

/-- Pointwise trace of `witnessForcingH1`. -/
@[simp]
theorem evalAtL_witnessForcingH1 (t : Icc (0 : ℝ) 1) :
    evalAtL t witnessForcingH1 = witnessForcingFun (t : ℝ) :=
  evalAtL_ofContDiffOn _ t

private lemma hasDerivAt_witnessExactFun (t : ℝ) :
    HasDerivAt witnessExactFun (WithLp.toLp 2 ![2 * t, (1 : ℝ)]) t := by
  have heq : witnessExactFun = fun s : ℝ ↦ pairToState2 (s ^ 2, s + 1) := by
    ext s i; fin_cases i <;> rfl
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    have hp0 := hasDerivAt_pow 2 t
    rwa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t by
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]] at hp0
  have h2 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id' t).add_const 1
  exact pairToState2.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk h1 h2)

/-- `witnessExactSol` is a strong solution of `y' = witnessField(y) + toL2L witnessForcingH1`,
`y(0) = witnessInit`. -/
theorem isStrongSolution_witnessExactSol :
    IsStrongSolution witnessField (toL2L witnessForcingH1) witnessInit witnessExactSol := by
  rw [isStrongSolution_iff_ae contDiff_witnessField.continuous]
  refine ⟨?_, ?_⟩
  · rw [witnessExactSol, evalLeftL_ofContDiffOn, witnessExactFun_def, witnessInit_def]
    apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp
  · filter_upwards [weakDerivL_ofContDiffOn_ae_eq contDiff_witnessExactFun.contDiffOn,
      toL2L_ae_eq_evalExt witnessForcingH1, ae_restrict_mem measurableSet_Ioo] with t hwd hf htIoo
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self htIoo
    change weakDerivL witnessExactSol t =
      witnessField (evalExt witnessExactSol t) + toL2L witnessForcingH1 t
    rw [witnessExactSol, hwd, (hasDerivAt_witnessExactFun t).deriv, hf,
      evalExt_of_mem _ htIcc, evalExt_of_mem _ htIcc, evalAtL_ofContDiffOn,
      evalAtL_witnessForcingH1]
    apply WithLp.ofLp_injective; ext i
    fin_cases i <;> simp [witnessField_def, witnessExactFun_def, witnessForcingFun_def]

/-- Non-degeneracy: `witnessExactSol` does not belong to the 2-cell uniform `P₁` subspace, so
piecewise linear discretization incurs genuinely nonzero error. -/
theorem witnessExactSol_notMem_p1Submodule_two :
    let P := IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 1) 2 (by norm_num)
    let hP := IntervalSubdivision.strictMono_uniform (by norm_num : (0 : ℝ) < 1) 2 (by norm_num)
    witnessExactSol ∉ p1Submodule P hP := by
  intro P hP hmem
  have hfix : p1Interp P hP witnessExactSol = witnessExactSol :=
    p1Interp_eq_self_of_mem P hP hmem
  have hquarter : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have heval := congrArg (fun u : EnergySpace 2 1 ↦ (evalAtL ⟨1 / 4, hquarter⟩ u).ofLp 0) hfix
  rw [evalAtL_eq_toContinuousMapL_apply, toContinuousMapL_p1Interp_apply,
    evalAtL_witnessExactSol] at heval
  let i0 : Fin P.n := ⟨0, P.hn⟩
  have h0 : P.pts i0.castSucc = 0 := by simp [P, i0]
  have h1 : P.pts i0.succ = 1 / 2 := by
    change (0 : ℝ) + ((1 : ℕ) : ℝ) * ((1 - 0) / (2 : ℝ)) = 1 / 2
    norm_num
  have hcell : (1 / 4 : ℝ) ∈ Icc (P.pts i0.castSucc) (P.pts i0.succ) := by
    rw [h0, h1]; norm_num
  rw [P.piecewiseLinear_eq_lineMap _ i0 hcell, h0, h1] at heval
  have hp0 : toContinuousMapL witnessExactSol (Set.projIcc 0 1 zero_le_one 0) =
      witnessExactFun 0 := by
    rw [Set.projIcc_of_mem zero_le_one (by norm_num : (0 : ℝ) ∈ Icc 0 1),
      ← evalAtL_eq_toContinuousMapL_apply, evalAtL_witnessExactSol]
  have hp1 : toContinuousMapL witnessExactSol (Set.projIcc 0 1 zero_le_one (1 / 2)) =
      witnessExactFun (1 / 2) := by
    rw [Set.projIcc_of_mem zero_le_one (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1),
      ← evalAtL_eq_toContinuousMapL_apply, evalAtL_witnessExactSol]
  rw [hp0, hp1, AffineMap.lineMap_apply_module'] at heval
  simp [witnessExactFun_def] at heval
  norm_num at heval

/-- **Joint Intended-Domain Witness for Theorems `\label{Thm_convergence}` and
`\label{Thm_errest}`.**
On `[0, 1]` with `d = 2` and `r = 1 / 4`, the genuinely coupled nonlinear ODE
`y' = witnessField(y) + witnessForcingH1`, `y(0) = witnessInit` satisfies:
1. `D²F(0) ≠ 0` (genuine nonlinearity);
2. `witnessExactSol` is a strong solution not lying in the 2-cell `P₁` subspace;
3. All hypotheses of Theorem `\label{Thm_convergence}` (`lsfem_convergence_p1_mesh`) and
   unconditional Theorem `\label{Thm_errest}` (`optimal_lsfem_error_estimate_combined`) hold
   jointly, producing explicit `hBar > 0` and `C > 0` with unique global `P₁`-`lsfem` minimizers
   satisfying `‖toL2L yh - toL2L witnessExactSol‖ ≤ C * P.mesh ^ 2` for every strict subdivision
   with `P.mesh < hBar`. -/
theorem witness_convergence_and_optimal_error :
    fderiv ℝ (fderiv ℝ witnessField) (0 : State 2) ≠ 0 ∧
    IsStrongSolution witnessField (toL2L witnessForcingH1) witnessInit witnessExactSol ∧
    ∃ hBar > 0, ∃ C > 0,
      ∀ (P : IntervalSubdivision 0 1) (hP : StrictMono P.pts), P.mesh < hBar →
        (∃! yh : EnergySpace 2 1,
          IsLsfemMinimizer witnessField (toL2L witnessForcingH1) witnessInit
            (p1Submodule P hP) yh) ∧
        ∀ yh : EnergySpace 2 1,
          IsLsfemMinimizer witnessField (toL2L witnessForcingH1) witnessInit
            (p1Submodule P hP) yh →
          yh ∈ Metric.ball witnessExactSol (1 / 4) ∧
            ‖toL2L yh - toL2L witnessExactSol‖ ≤ C * P.mesh ^ 2 := by
  have hyStar_norm : ∀ t : Icc (0 : ℝ) 1, ‖evalAtL t witnessExactSol‖ ≤ 3 := by
    intro t
    rw [evalAtL_witnessExactSol, witnessExactFun_def]
    have hsq : ‖(WithLp.toLp 2 ![(t : ℝ) ^ 2, (t : ℝ) + 1] : State 2)‖ ^ 2 =
        ((t : ℝ) ^ 2) ^ 2 + ((t : ℝ) + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have htsq : (t : ℝ) ^ 2 ≤ 1 := by nlinarith
    have h1 : ((t : ℝ) ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (t : ℝ)]
    have h2 : ((t : ℝ) + 1) ^ 2 ≤ 4 := by nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(t : ℝ) ^ 2, (t : ℝ) + 1] : State 2)]
  have htube_sub : tubeSet witnessExactSol (1 / 4) ⊆ Metric.closedBall (0 : State 2) 4 := by
    intro p hp
    obtain ⟨t, ht⟩ := mem_tubeSet_iff.mp hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hc_le : embContConst 2 1 ≤ 2 := by
      have h1 := embContConst_le (d := 2) (T := 1)
      have h2 : Real.sqrt (1 + 1) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact h1.trans h2
    calc ‖p‖ = ‖(p - evalAtL t witnessExactSol) + evalAtL t witnessExactSol‖ := by abel_nf
      _ ≤ ‖p - evalAtL t witnessExactSol‖ + ‖evalAtL t witnessExactSol‖ := norm_add_le _ _
      _ ≤ embContConst 2 1 * (1 / 4) + 3 := add_le_add ht.le (hyStar_norm t)
      _ ≤ 2 * (1 / 4) + 3 := by linarith
      _ ≤ 4 := by norm_num
  -- Bound 1: `sup_t ‖DF(y_*(t))‖ < smallnessThreshold 2 1`.
  have hDF_traj :
      sSup ((fun t : Icc (0 : ℝ) 1 ↦ ‖fderiv ℝ witnessField (evalAtL t witnessExactSol)‖) ''
          Set.univ) <
        smallnessThreshold 2 1 := by
    have hsup_le :
        sSup ((fun t : Icc (0 : ℝ) 1 ↦ ‖fderiv ℝ witnessField (evalAtL t witnessExactSol)‖) ''
            Set.univ) ≤ 9 / 100 := by
      refine csSup_le ⟨_, leftEndpoint 0 1, Set.mem_univ _, rfl⟩ ?_
      rintro _ ⟨t, _, rfl⟩
      exact (norm_fderiv_witnessField_le _).trans (by linarith [hyStar_norm t])
    have hc_sq : embL2Const 2 1 ^ 2 ≤ 3 / 2 := by
      have h1 := pow_le_pow_left₀ (embL2Const_nonneg (d := 2) (T := 1))
        (embL2Const_le (d := 2) (T := 1)) 2
      rw [Real.sq_sqrt (by norm_num)] at h1
      linarith
    have hA_le : 2 * (1 : ℝ) ^ 2 + 1 + embL2Const 2 1 ^ 2 ≤ 9 / 2 := by linarith
    have hB_le : 2 * (1 : ℝ) * embL2Const 2 1 ^ 2 * (1 + 2 * 1) ≤ 9 := by linarith
    have hsqrt_le : Real.sqrt ((2 * (1 : ℝ) ^ 2 + 1 + embL2Const 2 1 ^ 2) ^ 2 +
        2 * 1 * embL2Const 2 1 ^ 2 * (1 + 2 * 1)) ≤ 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      apply Real.sqrt_le_sqrt
      have hA_nn : 0 ≤ 2 * (1 : ℝ) ^ 2 + 1 + embL2Const 2 1 ^ 2 := by positivity
      nlinarith
    have hden_le : 2 * (1 : ℝ) ^ 2 + 1 + embL2Const 2 1 ^ 2 +
        Real.sqrt ((2 * (1 : ℝ) ^ 2 + 1 + embL2Const 2 1 ^ 2) ^ 2 +
          2 * 1 * embL2Const 2 1 ^ 2 * (1 + 2 * 1)) ≤ 11 := by linarith
    have hsq_gt : (1 / 16 : ℝ) < smallnessThresholdSq 2 1 := by
      rw [smallnessThresholdSq_def]
      have hden_pos : 0 < 2 * (1 : ℝ) ^ 2 + 1 + embL2Const 2 1 ^ 2 +
          Real.sqrt ((2 * (1 : ℝ) ^ 2 + 1 + embL2Const 2 1 ^ 2) ^ 2 +
            2 * 1 * embL2Const 2 1 ^ 2 * (1 + 2 * 1)) := by
        have := Real.sqrt_nonneg ((2 * (1 : ℝ) ^ 2 + 1 + embL2Const 2 1 ^ 2) ^ 2 +
          2 * 1 * embL2Const 2 1 ^ 2 * (1 + 2 * 1))
        positivity
      exact (by norm_num : (1 / 16 : ℝ) < 1 / 11).trans_le
        (one_div_le_one_div_of_le hden_pos hden_le)
    have hthresh_gt : (1 / 4 : ℝ) < smallnessThreshold 2 1 := by
      rw [smallnessThreshold_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  -- Bound 2: `LipschitzOnWith (12 / 100) witnessField (tubeSet witnessExactSol (1 / 4))`.
  let L : ℝ≥0 := ⟨12 / 100, by norm_num⟩
  have hLip : LipschitzOnWith L witnessField (tubeSet witnessExactSol (1 / 4)) := by
    have hLip_ball : LipschitzOnWith L witnessField (Metric.closedBall (0 : State 2) 4) := by
      refine (convex_closedBall (0 : State 2) 4).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ ↦ contDiff_witnessField.differentiable (by norm_num) x) fun x hx ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      have hx4 : ‖x‖ ≤ 4 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      exact (norm_fderiv_witnessField_le x).trans (by change _ ≤ (12 / 100 : ℝ); linarith)
    exact hLip_ball.mono htube_sub
  have hLip_small : (L : ℝ) * (1 : ℝ) / Real.sqrt 2 < 1 := by
    have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hdiv : (12 / 100 : ℝ) / Real.sqrt 2 ≤ 12 / 100 :=
      div_le_self (by norm_num) hsq
    change (12 / 100 : ℝ) * 1 / Real.sqrt 2 < 1
    linarith
  -- Bound 3: `supFDerivOn witnessField (tubeSet witnessExactSol (1 / 4)) < 1 / embL2Const 2 1`.
  have hDF_small : supFDerivOn witnessField (tubeSet witnessExactSol (1 / 4)) <
      1 / embL2Const 2 1 := by
    have hsup_le : supFDerivOn witnessField (tubeSet witnessExactSol (1 / 4)) ≤ 12 / 100 := by
      rw [supFDerivOn_def]
      refine csSup_le ((nonempty_tubeSet witnessExactSol (by norm_num)).image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz4 : ‖z‖ ≤ 4 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using htube_sub hz
      exact (norm_fderiv_witnessField_le z).trans (by linarith)
    have hc_le : embL2Const 2 1 ≤ 2 := by
      have h1 := embL2Const_le (d := 2) (T := 1)
      have h2 : Real.sqrt ((1 : ℝ) + 1 ^ 2 / 2) ≤ 2 :=
        (Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) + 1 ^ 2 / 2 ≤ 2 ^ 2)).trans_eq
          (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2))
      exact h1.trans h2
    have hinv_ge : (1 / 2 : ℝ) ≤ 1 / embL2Const 2 1 :=
      one_div_le_one_div_of_le embL2Const_pos hc_le
    linarith
  exact ⟨fderiv2_witnessField_ne_zero, isStrongSolution_witnessExactSol,
    optimal_lsfem_error_estimate_combined contDiff_witnessField witnessForcingH1 witnessInit
      isStrongSolution_witnessExactSol hDF_traj (by norm_num) hLip hLip_small hDF_small⟩

end CoupledNonlinearWitness

/-! ### 2. Bridge Between Variational `lsfemObjective` and Kronecker Linear Normal Equations -/

section KroneckerBridge

variable {d m : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Constant-matrix linear vector field `F(x) = A *ᵥ x` on `State d`. -/
def linearFieldOfMatrix (A : Matrix (Fin d) (Fin d) ℝ) (x : State d) : State d :=
  WithLp.toLp 2 (A.mulVec x.ofLp)

/-- Unfolding identity for `linearFieldOfMatrix`. -/
theorem linearFieldOfMatrix_def (A : Matrix (Fin d) (Fin d) ℝ) (x : State d) :
    linearFieldOfMatrix A x = WithLp.toLp 2 (A.mulVec x.ofLp) := by rfl

private lemma continuous_linearFieldOfMatrix (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (linearFieldOfMatrix A) := by
  let L : State d →ₗ[ℝ] State d :=
    { toFun := linearFieldOfMatrix A
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective; exact Matrix.mulVec_add A x.ofLp y.ofLp
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective; exact Matrix.mulVec_smul A c x.ofLp }
  exact L.continuous_of_finiteDimensional

/-- `StateL2 d T` class represented by a continuous vector forcing `b : ℝ → Fin d → ℝ` on
`[0, T]`. -/
def contForcingLp {b : ℝ → Fin d → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) T)) : StateL2 d T :=
  (memLp_two_Ioo_of_continuousOn_Icc
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.continuous.comp_continuousOn
      hb)).toLp _

omit [Fact ((0 : ℝ) < T)] in
private lemma contForcingLp_ae_eq {b : ℝ → Fin d → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) T)) :
    (contForcingLp (T := T) hb : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ (WithLp.toLp 2 (b t) : State d) :=
  (memLp_two_Ioo_of_continuousOn_Icc
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.continuous.comp_continuousOn
      hb)).coeFn_toLp

private lemma contDiff_linearTrialFun_state {φ : Fin m → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    (x : Fin m × Fin d → ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ (WithLp.toLp 2 (linearTrialFun φ d x t) : State d)) := by
  have heq : (fun t : ℝ ↦ (WithLp.toLp 2 (linearTrialFun φ d x t) : State d)) =
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap ∘
        (fun t : ℝ ↦ linearTrialFun φ d x t) := rfl
  rw [heq]
  refine (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.contDiff.comp ?_
  rw [contDiff_pi]
  intro j
  have hj : (fun t ↦ linearTrialFun φ d x t j) = fun t ↦ ∑ i : Fin m, φ i t * x (i, j) := by
    funext t; exact linearTrialFun_apply φ d x t j
  rw [hj]
  exact ContDiff.sum fun i _ ↦ (hφ i).mul contDiff_const

/-- Energy-space realization of the Kronecker-product finite element trial function
`t ↦ (φ(t)ᵀ ⊗ I_d) x` on `[0, T]`. -/
def linearTrialEnergy (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    (x : Fin m × Fin d → ℝ) : EnergySpace d T :=
  ofContDiffOn (contDiff_linearTrialFun_state hφ x).contDiffOn

/-- Pointwise trace of `linearTrialEnergy φ hφ x`. -/
@[simp]
theorem evalAtL_linearTrialEnergy (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    (x : Fin m × Fin d → ℝ) (t : Icc (0 : ℝ) T) :
    evalAtL t (linearTrialEnergy (T := T) φ hφ x) =
      WithLp.toLp 2 (linearTrialFun φ d x (t : ℝ)) :=
  evalAtL_ofContDiffOn _ t

/-- Left boundary value of `linearTrialEnergy φ hφ x`. -/
@[simp]
theorem evalLeftL_linearTrialEnergy (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    (x : Fin m × Fin d → ℝ) :
    evalLeftL (linearTrialEnergy (T := T) φ hφ x) =
      WithLp.toLp 2 (linearTrialFun φ d x 0) :=
  evalLeftL_ofContDiffOn _

private lemma linearTrialEnergy_add (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    (x y : Fin m × Fin d → ℝ) :
    linearTrialEnergy (T := T) φ hφ (x + y) =
      linearTrialEnergy (T := T) φ hφ x + linearTrialEnergy (T := T) φ hφ y := by
  apply toContinuousMapL_injective
  refine ContinuousMap.ext fun t ↦ ?_
  rw [map_add, ContinuousMap.add_apply, ← evalAtL_eq_toContinuousMapL_apply,
    ← evalAtL_eq_toContinuousMapL_apply, ← evalAtL_eq_toContinuousMapL_apply,
    evalAtL_linearTrialEnergy, evalAtL_linearTrialEnergy, evalAtL_linearTrialEnergy]
  apply WithLp.ofLp_injective; ext j
  simp only [linearTrialFun_apply, WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma linearTrialEnergy_smul (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    (c : ℝ) (x : Fin m × Fin d → ℝ) :
    linearTrialEnergy (T := T) φ hφ (c • x) =
      c • linearTrialEnergy (T := T) φ hφ x := by
  apply toContinuousMapL_injective
  refine ContinuousMap.ext fun t ↦ ?_
  rw [map_smul, ContinuousMap.smul_apply, ← evalAtL_eq_toContinuousMapL_apply,
    ← evalAtL_eq_toContinuousMapL_apply, evalAtL_linearTrialEnergy, evalAtL_linearTrialEnergy]
  apply WithLp.ofLp_injective; ext j
  simp only [linearTrialFun_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private def linearTrialEnergyLM (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) :
    (Fin m × Fin d → ℝ) →ₗ[ℝ] EnergySpace d T where
  toFun := linearTrialEnergy (T := T) φ hφ
  map_add' := linearTrialEnergy_add φ hφ
  map_smul' := linearTrialEnergy_smul φ hφ

/-- Finite-dimensional trial subspace `X^h ⊆ EnergySpace d T` spanned by `linearTrialEnergy φ hφ`.
-/
def linearTrialSubmodule (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) :
    Submodule ℝ (EnergySpace d T) :=
  LinearMap.range (linearTrialEnergyLM (T := T) φ hφ)

/-- Membership characterization for `linearTrialSubmodule`. -/
@[simp]
theorem mem_linearTrialSubmodule_iff (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    (u : EnergySpace d T) :
    u ∈ linearTrialSubmodule (T := T) φ hφ ↔
      ∃ x : Fin m × Fin d → ℝ, linearTrialEnergy (T := T) φ hφ x = u := Iff.rfl

private lemma hasDerivAt_linearTrialFun_state {φ : Fin m → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    (x : Fin m × Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 (linearTrialFun φ d x s) : State d))
      (WithLp.toLp 2 (linearTrialFun (fun i s ↦ deriv (φ i) s) d x t)) t := by
  have hpi : HasDerivAt (fun s : ℝ ↦ linearTrialFun φ d x s)
      (linearTrialFun (fun i s ↦ deriv (φ i) s) d x t) t := by
    rw [hasDerivAt_pi]
    intro j
    exact hasDerivAt_linearTrialFun (fun i ↦ (hφ i).differentiable one_ne_zero t) d x j
  exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hpi

private lemma norm_sq_toLp2_eq_dotProduct (v : Fin d → ℝ) :
    ‖(WithLp.toLp 2 v : State d)‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ ↦ sq (v i)

/-- Exact objective equivalence between `Formulation.lsfemObjective` on `EnergySpace d T` and
`LinearNormalEquations.linearLsfemObjective` on `Fin m × Fin d → ℝ`. -/
theorem lsfemObjective_linearTrialEnergy_eq {φ : Fin m → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    (A : Matrix (Fin d) (Fin d) ℝ) {b : ℝ → Fin d → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) T))
    (g : Fin d → ℝ) (x : Fin m × Fin d → ℝ) :
    lsfemObjective (linearFieldOfMatrix A) (contForcingLp (T := T) hb) (WithLp.toLp 2 g)
        (linearTrialEnergy (T := T) φ hφ x) =
      linearLsfemObjective φ (fun _ ↦ A) b g 0 T x := by
  have hT : (0 : ℝ) < T := Fact.out
  rw [lsfemObjective_def, linearLsfemObjective_def]
  congr 1
  · congr 1
    rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [residualL2_ae_eq (continuous_linearFieldOfMatrix A) (contForcingLp hb)
        (linearTrialEnergy (T := T) φ hφ x),
      weakDerivL_ofContDiffOn_ae_eq (contDiff_linearTrialFun_state hφ x).contDiffOn,
      contForcingLp_ae_eq hb,
      ae_restrict_mem measurableSet_Ioo] with t hres hwd hbt htIoo
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htIoo
    rw [hres, linearTrialEnergy, hwd, (hasDerivAt_linearTrialFun_state hφ x t).deriv, hbt,
      evalExt_of_mem _ htIcc, evalAtL_ofContDiffOn, linearFieldOfMatrix_def]
    have hvec :
        (WithLp.toLp 2 (linearTrialFun (fun i s ↦ deriv (φ i) s) d x t) : State d) -
            WithLp.toLp 2 (A.mulVec (linearTrialFun φ d x t)) -
            WithLp.toLp 2 (b t) =
          WithLp.toLp 2 (linearResidualVec φ (fun _ ↦ A) b x t) := by
      apply WithLp.ofLp_injective
      rw [linearResidualVec_eq]
      rfl
    rw [hvec, norm_sq_toLp2_eq_dotProduct]
  · congr 1
    rw [evalLeftL_linearTrialEnergy]
    have hdiff : (WithLp.toLp 2 (linearTrialFun φ d x 0) : State d) - WithLp.toLp 2 g =
        WithLp.toLp 2 (linearTrialFun φ d x 0 - g) := rfl
    rw [hdiff, norm_sq_toLp2_eq_dotProduct]

/-- Equivalence between variational minimization `IsLsfemMinimizer` over `linearTrialSubmodule`
and the Kronecker-product normal equations `(Q + Rᵀ R) xStar = p + Rᵀ g`. -/
theorem isLsfemMinimizer_linearTrialSubmodule_iff_normalEq {φ : Fin m → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (A : Matrix (Fin d) (Fin d) ℝ) {b : ℝ → Fin d → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) T)) (g : Fin d → ℝ) (xStar : Fin m × Fin d → ℝ) :
    IsLsfemMinimizer (linearFieldOfMatrix A) (contForcingLp (T := T) hb) (WithLp.toLp 2 g)
        (linearTrialSubmodule (T := T) φ hφ) (linearTrialEnergy (T := T) φ hφ xStar) ↔
      (linearNormalMatrix φ (fun _ ↦ A) 0 T).mulVec xStar =
        linearNormalRhs φ (fun _ ↦ A) b g 0 T := by
  have hT : (0 : ℝ) < T := Fact.out
  rw [← forall_linearLsfemObjective_le_iff_normalEq g hT.le hφ continuousOn_const hb xStar,
    isLsfemMinimizer_def]
  constructor
  · intro h x
    have hle := h.2 (linearTrialEnergy (T := T) φ hφ x)
      ((mem_linearTrialSubmodule_iff φ hφ _).mpr ⟨x, rfl⟩)
    rwa [lsfemObjective_linearTrialEnergy_eq hφ A hb g xStar,
      lsfemObjective_linearTrialEnergy_eq hφ A hb g x] at hle
  · intro h
    refine ⟨(mem_linearTrialSubmodule_iff φ hφ _).mpr ⟨xStar, rfl⟩, fun v hv ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (mem_linearTrialSubmodule_iff φ hφ v).mp hv
    rw [lsfemObjective_linearTrialEnergy_eq hφ A hb g xStar,
      lsfemObjective_linearTrialEnergy_eq hφ A hb g x]
    exact h x

/-- Closed-form equivalence when `φ` is linearly independent on `[0, T]`:
`linearTrialEnergy φ hφ xStar` minimizes `lsfemObjective` over `linearTrialSubmodule φ hφ` if and
only if `xStar = (Q + Rᵀ R)⁻¹ (p + Rᵀ g)`. -/
theorem isLsfemMinimizer_linearTrialSubmodule_iff_eq_inv_mulVec {φ : Fin m → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (A : Matrix (Fin d) (Fin d) ℝ) {b : ℝ → Fin d → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) T)) (g : Fin d → ℝ)
    (hli : ∀ c : Fin m → ℝ, (∀ t ∈ Icc (0 : ℝ) T, ∑ i, c i * φ i t = 0) → c = 0)
    (xStar : Fin m × Fin d → ℝ) :
    IsLsfemMinimizer (linearFieldOfMatrix A) (contForcingLp (T := T) hb) (WithLp.toLp 2 g)
        (linearTrialSubmodule (T := T) φ hφ) (linearTrialEnergy (T := T) φ hφ xStar) ↔
      xStar = (linearNormalMatrix φ (fun _ ↦ A) 0 T)⁻¹.mulVec
        (linearNormalRhs φ (fun _ ↦ A) b g 0 T) := by
  have hT : (0 : ℝ) < T := Fact.out
  have hInv : IsUnit (linearNormalMatrix φ (fun _ ↦ A) 0 T).det :=
    isUnit_det_linearNormalMatrix hT hφ continuousOn_const hli
  rw [isLsfemMinimizer_linearTrialSubmodule_iff_normalEq hφ A hb g xStar,
    ← forall_linearLsfemObjective_le_iff_normalEq g hT.le hφ continuousOn_const hb xStar,
    forall_linearLsfemObjective_le_iff_eq_inv_mulVec g hT.le hφ continuousOn_const hb hInv xStar]

/-- Time-dependent linear vector field `F(t, x) = A(t) *ᵥ x` on `State d`. -/
def timeLinearField (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x : State d) : State d :=
  WithLp.toLp 2 ((A t).mulVec x.ofLp)

/-- Unfolding identity for `timeLinearField`. -/
theorem timeLinearField_def (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x : State d) :
    timeLinearField A t x = WithLp.toLp 2 ((A t).mulVec x.ofLp) := by rfl

private lemma continuousOn_timeLinearField_evalExt {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Icc (0 : ℝ) T)) (u : EnergySpace d T) :
    ContinuousOn (fun t ↦ timeLinearField A t (evalExt u t)) (Icc (0 : ℝ) T) := by
  have heq : (fun t ↦ timeLinearField A t (evalExt u t)) =
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap ∘
        fun t j ↦ ∑ k : Fin d, A t j k * (evalExt u t).ofLp k := rfl
  rw [heq]
  refine (WithLp.linearEquiv 2 ℝ
    (Fin d → ℝ)).symm.toContinuousLinearMap.continuous.comp_continuousOn ?_
  exact continuousOn_pi.mpr fun j ↦ continuousOn_finsetSum Finset.univ fun k _ ↦
    ((continuous_apply k).comp_continuousOn ((continuous_apply j).comp_continuousOn hA)).mul
      ((coordCLM k).continuous.comp (continuous_evalExt u)).continuousOn

private lemma nonautonomousComposeL2_timeLinearField_ae_eq
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : ContinuousOn A (Icc (0 : ℝ) T))
    (u : EnergySpace d T) :
    (nonautonomousComposeL2 (timeLinearField A) u : ℝ → State d) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ timeLinearField A t (evalExt u t) := by
  have h := memLp_two_Ioo_of_continuousOn_Icc (continuousOn_timeLinearField_evalExt hA u)
  rw [nonautonomousComposeL2_eq_toLp h]
  exact h.coeFn_toLp

/-- Exact objective equivalence between `Formulation.nonautonomousLsfemObjective` for
`y'(t) = A(t) y(t) + b(t)` on `EnergySpace d T` and `LinearNormalEquations.linearLsfemObjective`
on `Fin m × Fin d → ℝ`. -/
theorem nonautonomousLsfemObjective_linearTrialEnergy_eq {φ : Fin m → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContinuousOn A (Icc (0 : ℝ) T)) {b : ℝ → Fin d → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) T)) (g : Fin d → ℝ) (x : Fin m × Fin d → ℝ) :
    nonautonomousLsfemObjective (timeLinearField A) (contForcingLp (T := T) hb)
        (WithLp.toLp 2 g) (linearTrialEnergy (T := T) φ hφ x) =
      linearLsfemObjective φ A b g 0 T x := by
  have hT : (0 : ℝ) < T := Fact.out
  rw [nonautonomousLsfemObjective_def, linearLsfemObjective_def]
  congr 1
  · congr 1
    rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    let y : EnergySpace d T := linearTrialEnergy (T := T) φ hφ x
    filter_upwards
      [Lp.coeFn_sub (weakDerivL y - nonautonomousComposeL2 (timeLinearField A) y)
          (contForcingLp (T := T) hb),
        Lp.coeFn_sub (weakDerivL y) (nonautonomousComposeL2 (timeLinearField A) y),
        nonautonomousComposeL2_timeLinearField_ae_eq hA y,
        weakDerivL_ofContDiffOn_ae_eq (contDiff_linearTrialFun_state hφ x).contDiffOn,
        contForcingLp_ae_eq hb,
        ae_restrict_mem measurableSet_Ioo] with t hsub1 hsub2 hcomp hwd hbt htIoo
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htIoo
    change ‖(weakDerivL y - nonautonomousComposeL2 (timeLinearField A) y -
      contForcingLp (T := T) hb) t‖ ^ 2 =
      dotProduct (linearResidualVec φ A b x t) (linearResidualVec φ A b x t)
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hcomp]
    have hwd' : weakDerivL y t =
        WithLp.toLp 2 (linearTrialFun (fun i s ↦ deriv (φ i) s) d x t) := by
      dsimp only [y]
      rw [linearTrialEnergy, hwd, (hasDerivAt_linearTrialFun_state hφ x t).deriv]
    have hev' : evalExt y t = WithLp.toLp 2 (linearTrialFun φ d x t) := by
      rw [evalExt_of_mem _ htIcc]
      exact evalAtL_linearTrialEnergy φ hφ x ⟨t, htIcc⟩
    rw [hwd', hev', hbt, timeLinearField_def]
    have hvec :
        (WithLp.toLp 2 (linearTrialFun (fun i s ↦ deriv (φ i) s) d x t) : State d) -
            WithLp.toLp 2 ((A t).mulVec (linearTrialFun φ d x t)) -
            WithLp.toLp 2 (b t) =
          WithLp.toLp 2 (linearResidualVec φ A b x t) := by
      apply WithLp.ofLp_injective
      rw [linearResidualVec_eq]
      rfl
    rw [hvec, norm_sq_toLp2_eq_dotProduct]
  · congr 1
    rw [evalLeftL_linearTrialEnergy]
    have hdiff : (WithLp.toLp 2 (linearTrialFun φ d x 0) : State d) - WithLp.toLp 2 g =
        WithLp.toLp 2 (linearTrialFun φ d x 0 - g) := rfl
    rw [hdiff, norm_sq_toLp2_eq_dotProduct]

/-- Equivalence between variational minimization of `nonautonomousLsfemObjective` over
`linearTrialSubmodule` and the time-varying Kronecker-product normal equations
`(Q + Rᵀ R) xStar = p + Rᵀ g`. -/
theorem isNonautonomousLsfemMinimizer_linearTrialSubmodule_iff_normalEq
    {φ : Fin m → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : ContinuousOn A (Icc (0 : ℝ) T))
    {b : ℝ → Fin d → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) T))
    (g : Fin d → ℝ) (xStar : Fin m × Fin d → ℝ) :
    (linearTrialEnergy (T := T) φ hφ xStar ∈ linearTrialSubmodule (T := T) φ hφ ∧
        ∀ v ∈ linearTrialSubmodule (T := T) φ hφ,
          nonautonomousLsfemObjective (timeLinearField A) (contForcingLp (T := T) hb)
              (WithLp.toLp 2 g) (linearTrialEnergy (T := T) φ hφ xStar) ≤
            nonautonomousLsfemObjective (timeLinearField A) (contForcingLp (T := T) hb)
              (WithLp.toLp 2 g) v) ↔
      (linearNormalMatrix φ A 0 T).mulVec xStar = linearNormalRhs φ A b g 0 T := by
  have hT : (0 : ℝ) < T := Fact.out
  rw [← forall_linearLsfemObjective_le_iff_normalEq g hT.le hφ hA hb xStar]
  constructor
  · intro h x
    have hle := h.2 (linearTrialEnergy (T := T) φ hφ x)
      ((mem_linearTrialSubmodule_iff φ hφ _).mpr ⟨x, rfl⟩)
    rwa [nonautonomousLsfemObjective_linearTrialEnergy_eq hφ hA hb g xStar,
      nonautonomousLsfemObjective_linearTrialEnergy_eq hφ hA hb g x] at hle
  · intro h
    refine ⟨(mem_linearTrialSubmodule_iff φ hφ _).mpr ⟨xStar, rfl⟩, fun v hv ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (mem_linearTrialSubmodule_iff φ hφ v).mp hv
    rw [nonautonomousLsfemObjective_linearTrialEnergy_eq hφ hA hb g xStar,
      nonautonomousLsfemObjective_linearTrialEnergy_eq hφ hA hb g x]
    exact h x

/-- Closed-form equivalence for time-varying linear ODEs when `φ` is linearly independent on
`[0, T]`: `linearTrialEnergy φ hφ xStar` minimizes `nonautonomousLsfemObjective` over
`linearTrialSubmodule φ hφ` if and only if `xStar = (Q + Rᵀ R)⁻¹ (p + Rᵀ g)`. -/
theorem isNonautonomousLsfemMinimizer_linearTrialSubmodule_iff_eq_inv_mulVec
    {φ : Fin m → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : ContinuousOn A (Icc (0 : ℝ) T))
    {b : ℝ → Fin d → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) T))
    (g : Fin d → ℝ)
    (hli : ∀ c : Fin m → ℝ, (∀ t ∈ Icc (0 : ℝ) T, ∑ i, c i * φ i t = 0) → c = 0)
    (xStar : Fin m × Fin d → ℝ) :
    (linearTrialEnergy (T := T) φ hφ xStar ∈ linearTrialSubmodule (T := T) φ hφ ∧
        ∀ v ∈ linearTrialSubmodule (T := T) φ hφ,
          nonautonomousLsfemObjective (timeLinearField A) (contForcingLp (T := T) hb)
              (WithLp.toLp 2 g) (linearTrialEnergy (T := T) φ hφ xStar) ≤
            nonautonomousLsfemObjective (timeLinearField A) (contForcingLp (T := T) hb)
              (WithLp.toLp 2 g) v) ↔
      xStar = (linearNormalMatrix φ A 0 T)⁻¹.mulVec (linearNormalRhs φ A b g 0 T) := by
  have hT : (0 : ℝ) < T := Fact.out
  have hInv : IsUnit (linearNormalMatrix φ A 0 T).det :=
    isUnit_det_linearNormalMatrix hT hφ hA hli
  rw [isNonautonomousLsfemMinimizer_linearTrialSubmodule_iff_normalEq hφ hA hb g xStar,
    ← forall_linearLsfemObjective_le_iff_normalEq g hT.le hφ hA hb xStar,
    forall_linearLsfemObjective_le_iff_eq_inv_mulVec g hT.le hφ hA hb hInv xStar]

end KroneckerBridge

end Papers.arxiv_2109_15133
