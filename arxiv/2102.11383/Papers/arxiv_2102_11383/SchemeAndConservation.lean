module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A Generalized
   Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems", arXiv:2102.11383,
   https://arxiv.org/abs/2102.11383, DOI: https://doi.org/10.1016/j.jcp.2022.111160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11383.DynamicMesh
public import Papers.arxiv_2102_11383.ModalBasisAndRK

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# 1D GEL DG, EL DG, and SL DG Schemes and Periodic Mass Conservation

Semi-discrete and Shu–Osher Runge–Kutta fully discrete formulations of the one-dimensional
generalized Eulerian-Lagrangian discontinuous Galerkin (`GEL DG`), Eulerian-Lagrangian discontinuous
Galerkin (`EL DG`), and semi-Lagrangian discontinuous Galerkin (`SL DG`) schemes on dynamic
space-time partitions, upstream Petrov–Galerkin initialization, periodic broken-polynomial
extensions, and local and global periodic mass conservation from `arXiv:2102.11383v1` (*A
Generalized Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems*, Xue Hong and
Jing-Mei Qiu) under standard Lean axioms.

## Main declarations

* **Dynamic trial/test bases & Petrov–Galerkin mass matrices**: `geldgTrialBasis`, `geldgCellEval`,
  `geldgCellEval_eq_sum`, `geldgCellEval_tEnd`, `geldgCellEval_dynLeft`, `geldgCellEval_dynRight`,
  `integral_geldgCellEval`, `geldgTestBasis`, `geldgTestBasis_zero`, `geldgTestBasis_tEnd`,
  `deriv_geldgTestBasis_zero_x`, `geldgNormMassMatrix`, `geldgMassMatrix`,
  `geldgMassMatrix_entry_eq_integral`, `geldgMomentVec`, `geldgMomentVec_eq_mulVec`,
  `geldgNormMassMatrix_tEnd`, `geldgMassMatrix_tEnd`, `isUnit_geldgNormMassMatrix`,
  `isUnit_geldgMassMatrix`, `geldgMassMatrix_mulVec_zero_mode`,
  `geldgNormMassMatrix_inv_mulVec_test`.
* **Periodic traces, fluxes, stiffness matrices & semi-discrete schemes**: `periodicLeftCell`,
  `periodicRightCell`, `interfaceTraceMinus`, `interfaceTracePlus`,
  `interfaceTraceMinus_last_eq_zero`, `interfaceTracePlus_last_eq_zero`, `interfaceNumFlux`,
  `interfaceNumFlux_periodic`, `geldgStiffnessMatrix`, `geldgStiffnessMatrix_zero_row`,
  `geldgSpatialRHS`, `sum_geldgSpatialRHS_zero_mode`, `eldgStiffnessMatrix`, `eldgSpatialRHS`,
  `IsSemiDiscreteGELDG`, `IsSemiDiscreteELDG`, `IsSemiDiscreteSLDG`.
* **Periodic broken-polynomial extension & upstream projection**: `MeshPartition1D.periodicWrap`,
  `MeshPartition1D.periodicCell`, `periodicBrokenEval`, `periodicBrokenEval_periodic`,
  `periodicBrokenEval_eq_modalEval_of_mem_Ico`, `intervalIntegrable_periodicBrokenEval`,
  `integral_cell_periodicBrokenEval`, `geldgUpstreamMoment`, `geldgStageZero`, `sldgStep`,
  `geldgStageZero_eq_modalProject`.
* **Fully discrete Shu–Osher RK schemes & periodic mass conservation**: `DynamicMesh1D.stageTime`,
  `geldgRKStages`, `geldgRKStep`, `geldgPeriodicRKStep`, `eldgRKStages`, `eldgRKStep`,
  `eldgPeriodicRKStep`, `geldgMassMatrix_mulVec_geldgRKStages_succ`,
  `geldgRKStages_local_mass_balance`, `geldgRKStages_total_mass_eq`,
  `geldgRKStep_mass_conservation`, `geldgPeriodicRKStep_mass_conservation`,
  `geldgPeriodicRKStep_mass_conservation_sspRK2`, `geldgPeriodicRKStep_mass_conservation_sspRK3`,
  `geldgPeriodicRKStep_mass_conservation_rk4`, `geldgPeriodicRKStep_mass_conservation_p2_witness`.

## Source correspondence

* `algorithm_Q1.tex:178–243, 1068–1118` (`\label{1D GELDG scheme for scalar}`, `\label{eq: basis}`,
  `\label{eq: test function_t}`, `\label{tilde{u} for scalar}`, `\label{eq: basis function_t}`,
  `\label{representation of basis}`, `\label{eqn of time dependent matrix element}`,
  `\label{matrix representation of U}`, `\label{semi}`,
  `\label{transmision between basis function and test function}`): `geldgTrialBasis`,
  `geldgCellEval`, `geldgTestBasis`, `geldgNormMassMatrix`, `geldgMassMatrix`, `geldgMomentVec`,
  `geldgMomentVec_eq_mulVec`, `geldgNormMassMatrix_inv_mulVec_test`.
* `algorithm_Q1.tex:178–190, 237–243, 879–905, 1058–1105` (`\label{semi}`,
  `\label{the semi-discrete scheme for linear scaler equation}`,
  `\label{matrix form: semi-equivalence of ELDG}`,
  `\label{matrix form: semi-equivalence of GELDG}`): `interfaceTraceMinus`, `interfaceTracePlus`,
  `interfaceNumFlux`, `geldgStiffnessMatrix`, `geldgSpatialRHS`, `eldgStiffnessMatrix`,
  `eldgSpatialRHS`, `IsSemiDiscreteGELDG`, `IsSemiDiscreteELDG`, `IsSemiDiscreteSLDG`.
* `algorithm_Q1.tex:244–345` (`\label{(4)fully discrete scheme}`, `\label{table:ssprk}`):
  `periodicBrokenEval`, `geldgUpstreamMoment`, `geldgStageZero`, `sldgStep`,
  `geldgStageZero_eq_modalProject`, `DynamicMesh1D.stageTime`, `geldgRKStages`, `geldgRKStep`,
  `geldgPeriodicRKStep`, `eldgRKStages`, `eldgRKStep`.
* `algorithm_Q1.tex:347–358`: `geldgRKStages_local_mass_balance`, `geldgRKStep_mass_conservation`,
  `geldgPeriodicRKStep_mass_conservation`, `geldgPeriodicRKStep_mass_conservation_sspRK2`,
  `geldgPeriodicRKStep_mass_conservation_sspRK3`, `geldgPeriodicRKStep_mass_conservation_rk4`,
  `geldgPeriodicRKStep_mass_conservation_p2_witness`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Polynomial Matrix

namespace Papers.arxiv_2102_11383

private lemma poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma matrix_smul_inv {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ}
    {A : Matrix n n ℝ} (hc : c ≠ 0) (hA : IsUnit A.det) : (c • A)⁻¹ = c⁻¹ • A⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, Matrix.mul_nonsing_inv A hA, one_smul]

private lemma dynLeft_lt_dynRight_of_pos {N : ℕ} {D : DynamicMesh1D N} {j : Fin N} {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) : D.dynLeft j t < D.dynRight j t :=
  sub_pos.mp (D.dynCellWidth_def j t ▸ hw)

/-! ### 1. Dynamic trial/test bases, modal moments, and Petrov–Galerkin mass matrices -/

section BasesAndMass

variable {N : ℕ} (D : DynamicMesh1D N)

/-- Dynamic reference-mapped trial basis function
$\tilde{\psi}_{j, m}(x, t) = \Psi_{j, m}(\xi(x, t))$ on $\tilde{I}_j(t)$. -/
noncomputable def geldgTrialBasis (j : Fin N) (m : ℕ) (x t : ℝ) : ℝ :=
  (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).eval (D.dynToRef j t x)
theorem geldgTrialBasis_def (j : Fin N) (m : ℕ) (x t : ℝ) : geldgTrialBasis D j m x t =
    (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).eval (D.dynToRef j t x) := rfl

@[simp, grind =] theorem geldgTrialBasis_zero (j : Fin N) (x t : ℝ) :
    geldgTrialBasis D j 0 x t = 1 := by simp [geldgTrialBasis_def]

@[simp, grind =] theorem geldgTrialBasis_tEnd (j : Fin N) (m : ℕ) (x : ℝ) :
    geldgTrialBasis D j m x D.tEnd =
      (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).eval x := by
  simp [geldgTrialBasis_def]

@[simp, grind =] theorem geldgTrialBasis_dynLeft (j : Fin N) (m : ℕ) (t : ℝ) :
    geldgTrialBasis D j m (D.dynLeft j t) t =
      (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).eval (D.mesh.cellLeft j) := by
  simp [geldgTrialBasis_def]

/-- Right moving-boundary evaluation of `geldgTrialBasis` when $\Delta x_j(t) \ne 0$. -/
theorem geldgTrialBasis_dynRight {j : Fin N} (m : ℕ) {t : ℝ} (hw : D.dynCellWidth j t ≠ 0) :
    geldgTrialBasis D j m (D.dynRight j t) t =
      (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).eval (D.mesh.cellRight j) := by
  rw [geldgTrialBasis_def, D.dynToRef_dynRight hw]

/-- Reference-to-dynamic invariance $\tilde{\psi}_{j, m}(\tilde{x}(t; \xi), t) = \Psi_{j, m}(\xi)$
when $\Delta x_j(t) \ne 0$. -/
theorem geldgTrialBasis_refToDyn {j : Fin N} (m : ℕ) {t : ℝ} (hw : D.dynCellWidth j t ≠ 0)
    (ξ : ℝ) : geldgTrialBasis D j m (D.refToDyn j t ξ) t =
      (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).eval ξ := by
  rw [geldgTrialBasis_def, D.dynToRef_refToDyn hw]

/-- Pointwise agreement of `geldgTrialBasis` with `cellLegendrePoly` on $\tilde{I}_j(t)$. -/
theorem geldgTrialBasis_eq_cellLegendrePoly_dyn (j : Fin N) (m : ℕ) (x t : ℝ) :
    geldgTrialBasis D j m x t = (cellLegendrePoly (D.dynLeft j t) (D.dynRight j t) m).eval x := by
  rw [geldgTrialBasis_def, D.dynToRef_def, D.mesh.cellWidth_def, D.dynCellWidth_def]
  exact cellLegendrePoly_eval_affine (D.mesh.cellLeft_lt_cellRight j)
    (D.dynLeft j t) (D.dynRight j t) m x

/-- Spatial derivative of `geldgTrialBasis` on $\tilde{I}_j(t)$. -/
theorem hasDerivAt_geldgTrialBasis_x (j : Fin N) (m : ℕ) (x t : ℝ) :
    HasDerivAt (fun y ↦ geldgTrialBasis D j m y t)
      ((cellLegendrePoly (D.dynLeft j t) (D.dynRight j t) m).derivative.eval x) x := by
  simp_rw [geldgTrialBasis_eq_cellLegendrePoly_dyn]
  exact (cellLegendrePoly (D.dynLeft j t) (D.dynRight j t) m).hasDerivAt x

/-- Pointwise `deriv` formula for the spatial derivative of `geldgTrialBasis`. -/
theorem deriv_geldgTrialBasis_x (j : Fin N) (m : ℕ) (x t : ℝ) :
    deriv (fun y ↦ geldgTrialBasis D j m y t) x =
      (cellLegendrePoly (D.dynLeft j t) (D.dynRight j t) m).derivative.eval x :=
  (hasDerivAt_geldgTrialBasis_x D j m x t).deriv

/-- Spatial derivative of the constant `0`-th trial basis function vanishes identically. -/
theorem deriv_geldgTrialBasis_zero_x (j : Fin N) (x t : ℝ) :
    deriv (fun y ↦ geldgTrialBasis D j 0 y t) x = 0 := by simp

/-- Pointwise evaluation $u_h(x, t)$ of modal coefficients $U_j \in \mathbb{R}^{k+1}$ on
$\tilde{I}_j(t)$. -/
noncomputable def geldgCellEval (j : Fin N) {k : ℕ} (Uj : Fin (k + 1) → ℝ) (x t : ℝ) : ℝ :=
  modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj (D.dynToRef j t x)
theorem geldgCellEval_def (j : Fin N) {k : ℕ} (Uj : Fin (k + 1) → ℝ) (x t : ℝ) :
    geldgCellEval D j Uj x t =
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj (D.dynToRef j t x) := rfl

/-- Modal expansion $u_h(x, t) = \sum_{m=0}^k U_{j, m} \tilde{\psi}_{j, m}(x, t)$ on
$\tilde{I}_j(t)$. -/
theorem geldgCellEval_eq_sum (j : Fin N) {k : ℕ} (Uj : Fin (k + 1) → ℝ) (x t : ℝ) :
    geldgCellEval D j Uj x t = ∑ m : Fin (k + 1), Uj m * geldgTrialBasis D j m.val x t := by
  simp_rw [geldgCellEval_def, modalEval_def, geldgTrialBasis_def]

/-- Pointwise agreement of `geldgCellEval` with `modalEval` directly on $\tilde{I}_j(t)$. -/
theorem geldgCellEval_eq_modalEval_dyn (j : Fin N) {k : ℕ} (Uj : Fin (k + 1) → ℝ) (x t : ℝ) :
    geldgCellEval D j Uj x t = modalEval (D.dynLeft j t) (D.dynRight j t) Uj x := by
  simp_rw [geldgCellEval_eq_sum, geldgTrialBasis_eq_cellLegendrePoly_dyn, modalEval_def]

/-- At $t = t_{\mathrm{End}}$, `geldgCellEval` coincides with the Eulerian modal reconstruction. -/
@[simp, grind =] theorem geldgCellEval_tEnd (j : Fin N) {k : ℕ} (Uj : Fin (k + 1) → ℝ) (x : ℝ) :
    geldgCellEval D j Uj x D.tEnd = modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj x := by
  simp [geldgCellEval_def]

/-- Left moving-boundary trace of `geldgCellEval` equals the reference left-endpoint trace. -/
@[simp, grind =] theorem geldgCellEval_dynLeft (j : Fin N) {k : ℕ} (Uj : Fin (k + 1) → ℝ) (t : ℝ) :
    geldgCellEval D j Uj (D.dynLeft j t) t =
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj (D.mesh.cellLeft j) := by
  simp [geldgCellEval_def]

/-- Right moving-boundary trace of `geldgCellEval` when $\Delta x_j(t) \ne 0$. -/
theorem geldgCellEval_dynRight {j : Fin N} {k : ℕ} (Uj : Fin (k + 1) → ℝ) {t : ℝ}
    (hw : D.dynCellWidth j t ≠ 0) : geldgCellEval D j Uj (D.dynRight j t) t =
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj (D.mesh.cellRight j) := by
  rw [geldgCellEval_def, D.dynToRef_dynRight hw]

/-- Integrating `geldgCellEval` over $\tilde{I}_j(t)$ recovers $\Delta x_j(t)\, U_{j, 0}$ when
$\Delta x_j(t) > 0$. -/
theorem integral_geldgCellEval {j : Fin N} {k : ℕ} (Uj : Fin (k + 1) → ℝ) {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) :
    ∫ x in D.dynLeft j t..D.dynRight j t, geldgCellEval D j Uj x t =
      D.dynCellWidth j t * Uj 0 := by
  simp_rw [geldgCellEval_eq_modalEval_dyn]
  rw [integral_modalEval (dynLeft_lt_dynRight_of_pos hw) Uj, ← D.dynCellWidth_def]

/-- Frozen-velocity adjoint test basis function
$\psi_{j, m}(x, t) = \Psi_{j, m}(x - \alpha_j (t - t_{\mathrm{End}}))$. -/
noncomputable def geldgTestBasis (j : Fin N) (αj : ℝ) (m : ℕ) (x t : ℝ) : ℝ :=
  (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).eval (x - αj * (t - D.tEnd))
theorem geldgTestBasis_def (j : Fin N) (αj : ℝ) (m : ℕ) (x t : ℝ) : geldgTestBasis D j αj m x t =
    (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).eval
      (x - αj * (t - D.tEnd)) := rfl

/-- Identification of `geldgTestBasis` with `geldgAdjointSol` for terminal data $\Psi_{j, m}$. -/
theorem geldgTestBasis_eq_geldgAdjointSol (j : Fin N) (αj : ℝ) (m : ℕ) (x t : ℝ) :
    geldgTestBasis D j αj m x t = geldgAdjointSol
      (fun z ↦ (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).eval z)
      D.tEnd αj x t := rfl

/-- The `0`-th frozen-velocity adjoint test function is identically `1`. -/
@[simp, grind =] theorem geldgTestBasis_zero (j : Fin N) (αj x t : ℝ) :
    geldgTestBasis D j αj 0 x t = 1 := by simp [geldgTestBasis_def]

/-- At $t = t_{\mathrm{End}}$, `geldgTestBasis` evaluates to $\Psi_{j, m}(x)$. -/
@[simp, grind =] theorem geldgTestBasis_tEnd (j : Fin N) (αj : ℝ) (m : ℕ) (x : ℝ) :
    geldgTestBasis D j αj m x D.tEnd =
      (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).eval x := by
  simp [geldgTestBasis_def]

/-- At $t = t_{\mathrm{Start}}$, `geldgTestBasis` evaluates to $\Psi_{j, m}(x + \alpha_j \Delta t)$.
-/
theorem geldgTestBasis_tStart (j : Fin N) (αj : ℝ) (m : ℕ) (x : ℝ) :
    geldgTestBasis D j αj m x D.tStart =
      (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).eval (x + αj * D.dt) := by
  rw [geldgTestBasis_def, D.dt_def]; congr 1; ring

/-- Spatial derivative of `geldgTestBasis`. -/
theorem hasDerivAt_geldgTestBasis_x (j : Fin N) (αj : ℝ) (m : ℕ) (x t : ℝ) :
    HasDerivAt (fun y ↦ geldgTestBasis D j αj m y t)
      ((cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).derivative.eval
        (x - αj * (t - D.tEnd))) x := by
  simp_rw [geldgTestBasis_eq_geldgAdjointSol]
  exact hasDerivAt_geldgAdjointSol_x
    ((cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).hasDerivAt _)

/-- Time derivative of `geldgTestBasis`. -/
theorem hasDerivAt_geldgTestBasis_t (j : Fin N) (αj : ℝ) (m : ℕ) (x t : ℝ) :
    HasDerivAt (fun τ ↦ geldgTestBasis D j αj m x τ)
      (-αj * (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).derivative.eval
        (x - αj * (t - D.tEnd))) t := by
  simp_rw [geldgTestBasis_eq_geldgAdjointSol]
  exact hasDerivAt_geldgAdjointSol_t
    ((cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).hasDerivAt _)

/-- Pointwise `deriv` formula for the spatial derivative of `geldgTestBasis`. -/
theorem deriv_geldgTestBasis_x (j : Fin N) (αj : ℝ) (m : ℕ) (x t : ℝ) :
    deriv (fun y ↦ geldgTestBasis D j αj m y t) x =
      (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m).derivative.eval
        (x - αj * (t - D.tEnd)) := (hasDerivAt_geldgTestBasis_x D j αj m x t).deriv

/-- Spatial derivative of the constant `0`-th test function vanishes identically. -/
theorem deriv_geldgTestBasis_zero_x (j : Fin N) (αj x t : ℝ) :
    deriv (fun y ↦ geldgTestBasis D j αj 0 y t) x = 0 := by simp

/-- Cell-normalized $(k + 1) \times (k + 1)$ Petrov–Galerkin mass matrix on $\tilde{I}_j(t)$. -/
noncomputable def geldgNormMassMatrix (j : Fin N) (αj : ℝ) (k : ℕ) (t : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  shiftedLegendreGram (D.mesh.cellLeft j) (D.mesh.cellRight j)
    (D.dynLeft j t) (D.dynRight j t) (αj * (t - D.tEnd)) k
theorem geldgNormMassMatrix_def (j : Fin N) (αj : ℝ) (k : ℕ) (t : ℝ) :
    geldgNormMassMatrix D j αj k t = shiftedLegendreGram (D.mesh.cellLeft j) (D.mesh.cellRight j)
      (D.dynLeft j t) (D.dynRight j t) (αj * (t - D.tEnd)) k := rfl

/-- Integral representation of the `(i, m)`-entry of `geldgNormMassMatrix`. -/
theorem geldgNormMassMatrix_entry_eq_integral (j : Fin N) (αj : ℝ) (k : ℕ) (t : ℝ)
    (i m : Fin (k + 1)) : geldgNormMassMatrix D j αj k t i m = (D.dynCellWidth j t)⁻¹ *
      ∫ x in D.dynLeft j t..D.dynRight j t,
        geldgTrialBasis D j m.val x t * geldgTestBasis D j αj i.val x t := by
  rw [geldgNormMassMatrix_def, shiftedLegendreGram_apply, ← D.dynCellWidth_def,
    ← D.mesh.cellWidth_def]
  simp_rw [geldgTrialBasis_def, D.dynToRef_def, geldgTestBasis_def]

/-- Unscaled $(k + 1) \times (k + 1)$ Petrov–Galerkin mass matrix
$A_j(t) = \Delta x_j(t)\, A_j^{\mathrm{norm}}(t)$. -/
noncomputable def geldgMassMatrix (j : Fin N) (αj : ℝ) (k : ℕ) (t : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  D.dynCellWidth j t • geldgNormMassMatrix D j αj k t
theorem geldgMassMatrix_def (j : Fin N) (αj : ℝ) (k : ℕ) (t : ℝ) :
    geldgMassMatrix D j αj k t = D.dynCellWidth j t • geldgNormMassMatrix D j αj k t := rfl

/-- Exact integral formula $[A_j(t)]_{i, m} = \int_{\tilde{I}_j(t)} \tilde{\psi}_{j, m}(x, t)\,
\psi_{j, i}(x, t)\,\mathrm{d}x$ when $\Delta x_j(t) > 0$. -/
theorem geldgMassMatrix_entry_eq_integral {j : Fin N} (αj : ℝ) (k : ℕ) {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) (i m : Fin (k + 1)) :
    geldgMassMatrix D j αj k t i m = ∫ x in D.dynLeft j t..D.dynRight j t,
      geldgTrialBasis D j m.val x t * geldgTestBasis D j αj i.val x t := by
  rw [geldgMassMatrix_def, Matrix.smul_apply, smul_eq_mul,
    geldgNormMassMatrix_entry_eq_integral, mul_inv_cancel_left₀ hw.ne']

/-- At $t = t_{\mathrm{End}}$, `geldgNormMassMatrix` reduces to the identity matrix `1`. -/
@[simp, grind =] theorem geldgNormMassMatrix_tEnd (j : Fin N) (αj : ℝ) (k : ℕ) :
    geldgNormMassMatrix D j αj k D.tEnd = 1 := by
  simp [geldgNormMassMatrix_def, D.mesh.cellLeft_lt_cellRight j]

/-- At $t = t_{\mathrm{End}}$, `geldgMassMatrix` reduces to $\Delta x_j \cdot I_{k+1}$. -/
@[simp, grind =] theorem geldgMassMatrix_tEnd (j : Fin N) (αj : ℝ) (k : ℕ) :
    geldgMassMatrix D j αj k D.tEnd = D.mesh.cellWidth j • (1 : Matrix (Fin (k + 1)) _ ℝ) := by
  simp [geldgMassMatrix_def]

/-- Whenever $\Delta x_j(t) > 0$, `geldgNormMassMatrix` is invertible regardless of $\alpha_j$. -/
theorem isUnit_geldgNormMassMatrix {j : Fin N} (αj : ℝ) (k : ℕ) {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) : IsUnit (geldgNormMassMatrix D j αj k t) :=
  geldgNormMassMatrix_def D j αj k t ▸ isUnit_shiftedLegendreGram (D.mesh.cellLeft_lt_cellRight j)
    (dynLeft_lt_dynRight_of_pos hw) (αj * (t - D.tEnd)) k

/-- Whenever $\Delta x_j(t) > 0$, `geldgMassMatrix` is invertible regardless of $\alpha_j$. -/
theorem isUnit_geldgMassMatrix {j : Fin N} (αj : ℝ) (k : ℕ) {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) : IsUnit (geldgMassMatrix D j αj k t) := by
  rw [geldgMassMatrix_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact (IsUnit.mk0 _ (pow_ne_zero _ hw.ne')).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_geldgNormMassMatrix D αj k hw))

/-- Scaling relation `(geldgMassMatrix)⁻¹ = (Δx_j(t))⁻¹ • (geldgNormMassMatrix)⁻¹` when
$\Delta x_j(t) > 0$. -/
theorem geldgMassMatrix_inv_eq {j : Fin N} (αj : ℝ) (k : ℕ) {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) :
    (geldgMassMatrix D j αj k t)⁻¹ = (D.dynCellWidth j t)⁻¹ • (geldgNormMassMatrix D j αj k t)⁻¹ :=
  matrix_smul_inv hw.ne'
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_geldgNormMassMatrix D αj k hw))

/-- Row `0` of `geldgNormMassMatrix` is `(1, 0, ..., 0)` when $\Delta x_j(t) > 0$. -/
theorem geldgNormMassMatrix_zero_row {j : Fin N} (αj : ℝ) {k : ℕ} {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) (m : Fin (k + 1)) :
    geldgNormMassMatrix D j αj k t 0 m = if m.val = 0 then 1 else 0 :=
  geldgNormMassMatrix_def D j αj k t ▸ shiftedLegendreGram_zero_row
    (D.mesh.cellLeft_lt_cellRight j) (dynLeft_lt_dynRight_of_pos hw) (αj * (t - D.tEnd)) m

/-- Multiplying `geldgMassMatrix` against `Uj` gives $\Delta x_j(t)\, U_{j, 0}$ in mode `0` when
$\Delta x_j(t) > 0$. -/
theorem geldgMassMatrix_mulVec_zero_mode {j : Fin N} (αj : ℝ) {k : ℕ} (Uj : Fin (k + 1) → ℝ)
    {t : ℝ} (hw : 0 < D.dynCellWidth j t) :
    ((geldgMassMatrix D j αj k t).mulVec Uj) 0 = D.dynCellWidth j t * Uj 0 := by
  rw [geldgMassMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct]
  congr 1; simp_rw [geldgNormMassMatrix_zero_row D αj hw, Fin.val_eq_zero_iff]; simp

/-- Forward basis transmission: $A_j^{\mathrm{norm}}(t)\,\tilde{\bm{\psi}}_j(x, t) =
\bm{\psi}_j(x, t)$ when $\Delta x_j(t) > 0$. -/
theorem geldgNormMassMatrix_mulVec_basis {j : Fin N} (αj : ℝ) (k : ℕ) {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) (x : ℝ) :
    (geldgNormMassMatrix D j αj k t).mulVec (fun m ↦ geldgTrialBasis D j m.val x t) =
      fun i ↦ geldgTestBasis D j αj i.val x t := by
  rw [geldgNormMassMatrix_def]
  simpa only [geldgTrialBasis_def, D.dynToRef_def, D.mesh.cellWidth_def, D.dynCellWidth_def,
    geldgTestBasis_def] using shiftedLegendreGram_mulVec_basis (D.mesh.cellLeft_lt_cellRight j)
      (dynLeft_lt_dynRight_of_pos hw) (αj * (t - D.tEnd)) k x

/-- Inverse basis transmission: $A_j^{\mathrm{norm}}(t)^{-1}\,\bm{\psi}_j(x, t) =
\tilde{\bm{\psi}}_j(x, t)$ when $\Delta x_j(t) > 0$. -/
theorem geldgNormMassMatrix_inv_mulVec_test {j : Fin N} (αj : ℝ) (k : ℕ) {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) (x : ℝ) :
    (geldgNormMassMatrix D j αj k t)⁻¹.mulVec (fun i ↦ geldgTestBasis D j αj i.val x t) =
      fun m ↦ geldgTrialBasis D j m.val x t := by
  rw [geldgNormMassMatrix_def]
  simpa only [geldgTrialBasis_def, D.dynToRef_def, D.mesh.cellWidth_def, D.dynCellWidth_def,
    geldgTestBasis_def] using shiftedLegendreGram_inv_mulVec_test (D.mesh.cellLeft_lt_cellRight j)
      (dynLeft_lt_dynRight_of_pos hw) (αj * (t - D.tEnd)) k x

/-- Petrov–Galerkin moment vector
$\tilde{U}_{j, i}(t) = \int_{\tilde{I}_j(t)} u_h(x, t)\,\psi_{j, i}(x, t)\,\mathrm{d}x$. -/
noncomputable def geldgMomentVec (j : Fin N) (αj : ℝ) {k : ℕ} (Uj : Fin (k + 1) → ℝ) (t : ℝ) :
    Fin (k + 1) → ℝ :=
  fun i ↦ ∫ x in D.dynLeft j t..D.dynRight j t,
    geldgCellEval D j Uj x t * geldgTestBasis D j αj i.val x t
theorem geldgMomentVec_def (j : Fin N) (αj : ℝ) {k : ℕ} (Uj : Fin (k + 1) → ℝ) (t : ℝ) :
    geldgMomentVec D j αj Uj t = fun i ↦ ∫ x in D.dynLeft j t..D.dynRight j t,
      geldgCellEval D j Uj x t * geldgTestBasis D j αj i.val x t := rfl
@[simp, grind =] theorem geldgMomentVec_apply (j : Fin N) (αj : ℝ) {k : ℕ}
    (Uj : Fin (k + 1) → ℝ) (t : ℝ) (i : Fin (k + 1)) : geldgMomentVec D j αj Uj t i =
      ∫ x in D.dynLeft j t..D.dynRight j t,
        geldgCellEval D j Uj x t * geldgTestBasis D j αj i.val x t := rfl

/-- Matrix representation $\tilde{U}_j(t) = A_j(t)\,U_j(t)$ when $\Delta x_j(t) > 0$. -/
theorem geldgMomentVec_eq_mulVec {j : Fin N} (αj : ℝ) {k : ℕ} (Uj : Fin (k + 1) → ℝ) {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) :
    geldgMomentVec D j αj Uj t = (geldgMassMatrix D j αj k t).mulVec Uj := by
  ext i
  rw [geldgMomentVec_apply, geldgMassMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    geldgNormMassMatrix_def, D.dynCellWidth_def]
  simpa only [geldgCellEval_def, D.dynToRef_def, D.mesh.cellWidth_def, D.dynCellWidth_def,
    geldgTestBasis_def] using integral_modalEval_mul_shifted_test (D.mesh.cellLeft_lt_cellRight j)
      (dynLeft_lt_dynRight_of_pos hw) (αj * (t - D.tEnd)) Uj i

end BasesAndMass

/-! ### 2. Periodic interface traces, numerical fluxes, stiffness matrices, and ODE systems -/

section TracesAndOperators

variable {N : ℕ}

/-- Periodic left-adjacent cell index for interface `r : Fin (N + 1)` (`N - 1` at `r = 0`). -/
def periodicLeftCell (hN : 0 < N) (r : Fin (N + 1)) : Fin N :=
  if r.val = 0 then ⟨N - 1, by omega⟩ else ⟨r.val - 1, by omega⟩
theorem periodicLeftCell_def (hN : 0 < N) (r : Fin (N + 1)) :
    periodicLeftCell hN r = if r.val = 0 then ⟨N - 1, by omega⟩ else ⟨r.val - 1, by omega⟩ := rfl
@[simp, grind =] theorem periodicLeftCell_zero (hN : 0 < N) :
    periodicLeftCell hN 0 = ⟨N - 1, by omega⟩ := by simp [periodicLeftCell_def]
@[simp, grind =] theorem periodicLeftCell_last (hN : 0 < N) :
    periodicLeftCell hN (Fin.last N) = ⟨N - 1, by omega⟩ := by simp [periodicLeftCell_def, hN.ne']
@[simp, grind =] theorem periodicLeftCell_succ (hN : 0 < N) (j : Fin N) :
    periodicLeftCell hN j.succ = j := by ext; simp [periodicLeftCell_def]

/-- Periodic right-adjacent cell index for interface `r : Fin (N + 1)` (`0` at `r = N`). -/
def periodicRightCell (hN : 0 < N) (r : Fin (N + 1)) : Fin N :=
  if hr : r.val = N then ⟨0, hN⟩ else ⟨r.val, by omega⟩
theorem periodicRightCell_def (hN : 0 < N) (r : Fin (N + 1)) :
    periodicRightCell hN r = if hr : r.val = N then ⟨0, hN⟩ else ⟨r.val, by omega⟩ := rfl
@[simp, grind =] theorem periodicRightCell_zero (hN : 0 < N) :
    periodicRightCell hN 0 = ⟨0, hN⟩ := by simp [periodicRightCell_def, hN.ne]
@[simp, grind =] theorem periodicRightCell_last (hN : 0 < N) :
    periodicRightCell hN (Fin.last N) = ⟨0, hN⟩ := by simp [periodicRightCell_def]
@[simp, grind =] theorem periodicRightCell_castSucc (hN : 0 < N) (j : Fin N) :
    periodicRightCell hN j.castSucc = j := by ext; simp [periodicRightCell_def, j.isLt.ne]

/-- Left-limit polynomial trace $u_h(\tilde{x}_r^-(t), t)$ at interface `r`. -/
noncomputable def interfaceTraceMinus (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (r : Fin (N + 1)) : ℝ :=
  let jL := periodicLeftCell hN r
  modalEval (M.cellLeft jL) (M.cellRight jL) (U jL) (M.cellRight jL)
theorem interfaceTraceMinus_def (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (r : Fin (N + 1)) : interfaceTraceMinus M hN U r =
      let jL := periodicLeftCell hN r
      modalEval (M.cellLeft jL) (M.cellRight jL) (U jL) (M.cellRight jL) := rfl
@[simp, grind =] theorem interfaceTraceMinus_succ (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (j : Fin N) :
    interfaceTraceMinus M hN U j.succ =
      modalEval (M.cellLeft j) (M.cellRight j) (U j) (M.cellRight j) := by
  simp [interfaceTraceMinus_def]

/-- Periodic wraparound of the left-limit trace: $u_{N+1/2}^- = u_{1/2}^-$. -/
theorem interfaceTraceMinus_last_eq_zero (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) :
    interfaceTraceMinus M hN U (Fin.last N) = interfaceTraceMinus M hN U 0 := by
  simp [interfaceTraceMinus_def]

/-- Right-limit polynomial trace $u_h(\tilde{x}_r^+(t), t)$ at interface `r`. -/
noncomputable def interfaceTracePlus (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (r : Fin (N + 1)) : ℝ :=
  let jR := periodicRightCell hN r
  modalEval (M.cellLeft jR) (M.cellRight jR) (U jR) (M.cellLeft jR)
theorem interfaceTracePlus_def (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (r : Fin (N + 1)) : interfaceTracePlus M hN U r =
      let jR := periodicRightCell hN r
      modalEval (M.cellLeft jR) (M.cellRight jR) (U jR) (M.cellLeft jR) := rfl
@[simp, grind =] theorem interfaceTracePlus_castSucc (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (j : Fin N) :
    interfaceTracePlus M hN U j.castSucc =
      modalEval (M.cellLeft j) (M.cellRight j) (U j) (M.cellLeft j) := by
  simp [interfaceTracePlus_def]

/-- Periodic wraparound of the right-limit trace: $u_{N+1/2}^+ = u_{1/2}^+$. -/
theorem interfaceTracePlus_last_eq_zero (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) :
    interfaceTracePlus M hN U (Fin.last N) = interfaceTracePlus M hN U 0 := by
  simp [interfaceTracePlus_def]

section MeshOperators

variable (D : DynamicMesh1D N) (hN : 0 < N) (a : ℝ → ℝ → ℝ) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ)

/-- Single-valued numerical flux $\hat{F}_r(t)$ across moving interface $\tilde{x}_r(t)$. -/
noncomputable def interfaceNumFlux {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ)
    (r : Fin (N + 1)) : ℝ :=
  numFlux (a (D.dynNode r t) t) (D.interfaceVel r)
    (interfaceTraceMinus D.mesh hN U r) (interfaceTracePlus D.mesh hN U r)
theorem interfaceNumFlux_def {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (r : Fin (N + 1)) :
    interfaceNumFlux D hN a numFlux U t r = numFlux (a (D.dynNode r t) t) (D.interfaceVel r)
      (interfaceTraceMinus D.mesh hN U r) (interfaceTracePlus D.mesh hN U r) := rfl

/-- Volume stiffness matrix $[B_j(t)]_{i, m} = \int_{\tilde{I}_j(t)} (a(x, t) - \alpha_j)\,
\tilde{\psi}_{j, m}(x, t)\,\partial_x \psi_{j, i}(x, t)\,\mathrm{d}x$ of the GEL DG scheme. -/
noncomputable def geldgStiffnessMatrix (j : Fin N) (αj : ℝ) (k : ℕ) (t : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i m ↦ ∫ x in D.dynLeft j t..D.dynRight j t,
    (a x t - αj) * geldgTrialBasis D j m.val x t *
      deriv (fun y ↦ geldgTestBasis D j αj i.val y t) x
theorem geldgStiffnessMatrix_def (j : Fin N) (αj : ℝ) (k : ℕ) (t : ℝ) :
    geldgStiffnessMatrix D a j αj k t = Matrix.of fun i m ↦ ∫ x in D.dynLeft j t..D.dynRight j t,
      (a x t - αj) * geldgTrialBasis D j m.val x t *
        deriv (fun y ↦ geldgTestBasis D j αj i.val y t) x := rfl
@[grind =] theorem geldgStiffnessMatrix_apply (j : Fin N) (αj : ℝ) (k : ℕ) (t : ℝ)
    (i m : Fin (k + 1)) : geldgStiffnessMatrix D a j αj k t i m =
      ∫ x in D.dynLeft j t..D.dynRight j t,
        (a x t - αj) * geldgTrialBasis D j m.val x t *
          deriv (fun y ↦ geldgTestBasis D j αj i.val y t) x := rfl

/-- Row `0` of `geldgStiffnessMatrix` vanishes identically because $\partial_x \psi_{j, 0} = 0$. -/
@[simp, grind =] theorem geldgStiffnessMatrix_zero_row (j : Fin N) (αj : ℝ) (k : ℕ) (t : ℝ)
    (m : Fin (k + 1)) : geldgStiffnessMatrix D a j αj k t 0 m = 0 := by
  simp [geldgStiffnessMatrix_apply]

@[simp, grind =] theorem geldgStiffnessMatrix_mulVec_zero_mode (j : Fin N) (αj : ℝ) {k : ℕ}
    (Uj : Fin (k + 1) → ℝ) (t : ℝ) : ((geldgStiffnessMatrix D a j αj k t).mulVec Uj) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Semi-discrete GEL DG spatial discretization operator $\mathcal{L}_j(U, t)$ on cell $j$. -/
noncomputable def geldgSpatialRHS (α : Fin N → ℝ) {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ)
    (j : Fin N) : Fin (k + 1) → ℝ :=
  let Fhat := interfaceNumFlux D hN a numFlux U t
  fun i ↦ -Fhat j.succ * geldgTestBasis D j (α j) i.val (D.dynRight j t) t +
    Fhat j.castSucc * geldgTestBasis D j (α j) i.val (D.dynLeft j t) t +
    ((geldgStiffnessMatrix D a j (α j) k t).mulVec (U j)) i
theorem geldgSpatialRHS_def (α : Fin N → ℝ) {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ)
    (j : Fin N) : geldgSpatialRHS D hN a numFlux α U t j =
      let Fhat := interfaceNumFlux D hN a numFlux U t
      fun i ↦ -Fhat j.succ * geldgTestBasis D j (α j) i.val (D.dynRight j t) t +
        Fhat j.castSucc * geldgTestBasis D j (α j) i.val (D.dynLeft j t) t +
        ((geldgStiffnessMatrix D a j (α j) k t).mulVec (U j)) i := rfl
@[grind =] theorem geldgSpatialRHS_apply (α : Fin N → ℝ) {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ)
    (t : ℝ) (j : Fin N) (i : Fin (k + 1)) : geldgSpatialRHS D hN a numFlux α U t j i =
      -interfaceNumFlux D hN a numFlux U t j.succ *
          geldgTestBasis D j (α j) i.val (D.dynRight j t) t +
        interfaceNumFlux D hN a numFlux U t j.castSucc *
          geldgTestBasis D j (α j) i.val (D.dynLeft j t) t +
        ((geldgStiffnessMatrix D a j (α j) k t).mulVec (U j)) i := rfl

/-- Mode `0` of `geldgSpatialRHS` is $-\hat{F}_{j+1/2}(t) + \hat{F}_{j-1/2}(t)$, independent of
$\alpha_j$. -/
@[simp, grind =] theorem geldgSpatialRHS_zero_mode (α : Fin N → ℝ) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N) :
    geldgSpatialRHS D hN a numFlux α U t j 0 =
      -interfaceNumFlux D hN a numFlux U t j.succ +
        interfaceNumFlux D hN a numFlux U t j.castSucc := by simp [geldgSpatialRHS_apply]

/-- Volume stiffness matrix $[\tilde{B}_j(t)]_{i, m} = \int_{\tilde{I}_j(t)} (a(x, t) - \alpha(x,t))
\,\tilde{\psi}_{j, m}(x, t)\,\partial_x \tilde{\psi}_{j, i}(x, t)\,\mathrm{d}x$ of EL DG. -/
noncomputable def eldgStiffnessMatrix (j : Fin N) (k : ℕ) (t : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i m ↦ ∫ x in D.dynLeft j t..D.dynRight j t,
    (a x t - D.eldgAdjointVel j t x) * geldgTrialBasis D j m.val x t *
      deriv (fun y ↦ geldgTrialBasis D j i.val y t) x
theorem eldgStiffnessMatrix_def (j : Fin N) (k : ℕ) (t : ℝ) :
    eldgStiffnessMatrix D a j k t = Matrix.of fun i m ↦ ∫ x in D.dynLeft j t..D.dynRight j t,
      (a x t - D.eldgAdjointVel j t x) * geldgTrialBasis D j m.val x t *
        deriv (fun y ↦ geldgTrialBasis D j i.val y t) x := rfl
@[grind =] theorem eldgStiffnessMatrix_apply (j : Fin N) (k : ℕ) (t : ℝ) (i m : Fin (k + 1)) :
    eldgStiffnessMatrix D a j k t i m = ∫ x in D.dynLeft j t..D.dynRight j t,
      (a x t - D.eldgAdjointVel j t x) * geldgTrialBasis D j m.val x t *
        deriv (fun y ↦ geldgTrialBasis D j i.val y t) x := rfl

/-- Row `0` of `eldgStiffnessMatrix` vanishes identically. -/
@[simp, grind =] theorem eldgStiffnessMatrix_zero_row (j : Fin N) (k : ℕ) (t : ℝ)
    (m : Fin (k + 1)) : eldgStiffnessMatrix D a j k t 0 m = 0 := by simp [eldgStiffnessMatrix_apply]

@[simp, grind =] theorem eldgStiffnessMatrix_mulVec_zero_mode (j : Fin N) {k : ℕ}
    (Uj : Fin (k + 1) → ℝ) (t : ℝ) : ((eldgStiffnessMatrix D a j k t).mulVec Uj) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Semi-discrete EL DG spatial discretization operator on cell $j$. -/
noncomputable def eldgSpatialRHS {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N) :
    Fin (k + 1) → ℝ :=
  let Fhat := interfaceNumFlux D hN a numFlux U t
  fun i ↦ -Fhat j.succ * geldgTrialBasis D j i.val (D.dynRight j t) t +
    Fhat j.castSucc * geldgTrialBasis D j i.val (D.dynLeft j t) t +
    ((eldgStiffnessMatrix D a j k t).mulVec (U j)) i
theorem eldgSpatialRHS_def {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N) :
    eldgSpatialRHS D hN a numFlux U t j =
      let Fhat := interfaceNumFlux D hN a numFlux U t
      fun i ↦ -Fhat j.succ * geldgTrialBasis D j i.val (D.dynRight j t) t +
        Fhat j.castSucc * geldgTrialBasis D j i.val (D.dynLeft j t) t +
        ((eldgStiffnessMatrix D a j k t).mulVec (U j)) i := rfl
@[grind =] theorem eldgSpatialRHS_apply {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N)
    (i : Fin (k + 1)) : eldgSpatialRHS D hN a numFlux U t j i =
      -interfaceNumFlux D hN a numFlux U t j.succ * geldgTrialBasis D j i.val (D.dynRight j t) t +
        interfaceNumFlux D hN a numFlux U t j.castSucc *
          geldgTrialBasis D j i.val (D.dynLeft j t) t +
        ((eldgStiffnessMatrix D a j k t).mulVec (U j)) i := rfl

/-- Mode `0` of `eldgSpatialRHS` equals $-\hat{F}_{j+1/2}(t) + \hat{F}_{j-1/2}(t)$. -/
@[simp, grind =] theorem eldgSpatialRHS_zero_mode {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ)
    (j : Fin N) : eldgSpatialRHS D hN a numFlux U t j 0 =
      -interfaceNumFlux D hN a numFlux U t j.succ +
        interfaceNumFlux D hN a numFlux U t j.castSucc := by simp [eldgSpatialRHS_apply]

/-- Semi-discrete GEL DG evolution predicate
$\frac{\mathrm{d}}{\mathrm{d}t}(A_j(t)\,U_j(t)) = \mathcal{L}_j(U(t), t)$ on
$[t_{\mathrm{Start}}, t_{\mathrm{End}}]$. -/
def IsSemiDiscreteGELDG (α : Fin N → ℝ) {k : ℕ} (U : ℝ → Fin N → Fin (k + 1) → ℝ) : Prop :=
  ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, ∀ i : Fin (k + 1),
    HasDerivWithinAt (fun τ ↦ ((geldgMassMatrix D j (α j) k τ).mulVec (U τ j)) i)
      (geldgSpatialRHS D hN a numFlux α (U t) t j i) (Icc D.tStart D.tEnd) t
@[simp, grind =] theorem isSemiDiscreteGELDG_iff (α : Fin N → ℝ) {k : ℕ}
    (U : ℝ → Fin N → Fin (k + 1) → ℝ) : IsSemiDiscreteGELDG D hN a numFlux α U ↔
      ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, ∀ i : Fin (k + 1),
        HasDerivWithinAt (fun τ ↦ ((geldgMassMatrix D j (α j) k τ).mulVec (U τ j)) i)
          (geldgSpatialRHS D hN a numFlux α (U t) t j i) (Icc D.tStart D.tEnd) t := Iff.rfl

/-- Semi-discrete EL DG evolution predicate
$\frac{\mathrm{d}}{\mathrm{d}t}(\Delta x_j(t)\,U_j(t)) = \tilde{\mathcal{L}}_j(U(t), t)$ on
$[t_{\mathrm{Start}}, t_{\mathrm{End}}]$. -/
def IsSemiDiscreteELDG {k : ℕ} (U : ℝ → Fin N → Fin (k + 1) → ℝ) : Prop :=
  ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, ∀ i : Fin (k + 1),
    HasDerivWithinAt (fun τ ↦ D.dynCellWidth j τ * U τ j i)
      (eldgSpatialRHS D hN a numFlux (U t) t j i) (Icc D.tStart D.tEnd) t
@[simp, grind =] theorem isSemiDiscreteELDG_iff {k : ℕ} (U : ℝ → Fin N → Fin (k + 1) → ℝ) :
    IsSemiDiscreteELDG D hN a numFlux U ↔
      ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, ∀ i : Fin (k + 1),
        HasDerivWithinAt (fun τ ↦ D.dynCellWidth j τ * U τ j i)
          (eldgSpatialRHS D hN a numFlux (U t) t j i) (Icc D.tStart D.tEnd) t := Iff.rfl

/-- Semi-discrete SL DG evolution predicate $\frac{\mathrm{d}}{\mathrm{d}t} U_j(t) = 0$ on
$[t_{\mathrm{Start}}, t_{\mathrm{End}}]$. -/
def IsSemiDiscreteSLDG {k : ℕ} (U : ℝ → Fin N → Fin (k + 1) → ℝ) : Prop :=
  ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, ∀ i : Fin (k + 1),
    HasDerivWithinAt (fun τ ↦ U τ j i) 0 (Icc D.tStart D.tEnd) t
@[simp, grind =] theorem isSemiDiscreteSLDG_iff {k : ℕ} (U : ℝ → Fin N → Fin (k + 1) → ℝ) :
    IsSemiDiscreteSLDG D U ↔ ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, ∀ i : Fin (k + 1),
      HasDerivWithinAt (fun τ ↦ U τ j i) 0 (Icc D.tStart D.tEnd) t := Iff.rfl

/-- Every time-independent modal trajectory `fun _ ↦ U0` satisfies `IsSemiDiscreteSLDG`. -/
theorem isSemiDiscreteSLDG_const {k : ℕ} (U0 : Fin N → Fin (k + 1) → ℝ) :
    IsSemiDiscreteSLDG D (fun _ ↦ U0) :=
  fun j t _ i ↦ hasDerivWithinAt_const t (Icc D.tStart D.tEnd) (U0 j i)

end MeshOperators

/-- Under periodic endpoint velocities $\nu_0 = \nu_N$ and spatial periodicity of $x \mapsto a(x,t)$
with period $x_b - x_a$, the boundary numerical fluxes satisfy $\hat{F}_N(t) = \hat{F}_0(t)$. -/
theorem interfaceNumFlux_periodic {D : DynamicMesh1D N} (hN : 0 < N) {a : ℝ → ℝ → ℝ}
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) {t : ℝ}
    (hvel : D.IsPeriodicVel) (ha : Function.Periodic (fun x ↦ a x t) D.mesh.domainLength) :
    interfaceNumFlux D hN a numFlux U t (Fin.last N) = interfaceNumFlux D hN a numFlux U t 0 := by
  have hnode : D.dynNode (Fin.last N) t = D.dynNode 0 t + D.mesh.domainLength := by
    linarith [D.dynNode_last_sub_zero hvel t]
  rw [interfaceNumFlux_def, interfaceNumFlux_def, show a (D.dynNode (Fin.last N) t) t =
    a (D.dynNode 0 t) t from hnode ▸ ha (D.dynNode 0 t), ← D.isPeriodicVel_iff.mp hvel,
    interfaceTraceMinus_last_eq_zero, interfaceTracePlus_last_eq_zero]

/-- Telescoping cancellation of mode `0` of `geldgSpatialRHS` across all $N$ cells when
$\hat{F}_N(t) = \hat{F}_0(t)$. -/
theorem sum_geldgSpatialRHS_zero_mode {D : DynamicMesh1D N} (hN : 0 < N) {a : ℝ → ℝ → ℝ}
    {numFlux : ℝ → ℝ → ℝ → ℝ → ℝ} (α : Fin N → ℝ) {k : ℕ} {U : Fin N → Fin (k + 1) → ℝ} {t : ℝ}
    (hF : interfaceNumFlux D hN a numFlux U t (Fin.last N) =
      interfaceNumFlux D hN a numFlux U t 0) :
    (∑ j : Fin N, geldgSpatialRHS D hN a numFlux α U t j 0) = 0 := by
  simp only [geldgSpatialRHS_zero_mode, neg_add_eq_sub, Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ (interfaceNumFlux D hN a numFlux U t),
    Fin.sum_univ_castSucc (interfaceNumFlux D hN a numFlux U t), hF]

/-- Reference-endpoint representation of `eldgSpatialRHS` when $\Delta x_j(t) \ne 0$. -/
theorem eldgSpatialRHS_eq_eval_ref {D : DynamicMesh1D N} (hN : 0 < N) (a : ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) {t : ℝ} {j : Fin N}
    (hw : D.dynCellWidth j t ≠ 0) (i : Fin (k + 1)) :
    eldgSpatialRHS D hN a numFlux U t j i =
      -interfaceNumFlux D hN a numFlux U t j.succ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).eval
            (D.mesh.cellRight j) +
        interfaceNumFlux D hN a numFlux U t j.castSucc *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).eval
            (D.mesh.cellLeft j) +
        ((eldgStiffnessMatrix D a j k t).mulVec (U j)) i := by
  rw [eldgSpatialRHS_apply, geldgTrialBasis_dynRight D i.val hw, geldgTrialBasis_dynLeft]

/-- Telescoping cancellation of mode `0` of `eldgSpatialRHS` across all $N$ cells when
$\hat{F}_N(t) = \hat{F}_0(t)$. -/
theorem sum_eldgSpatialRHS_zero_mode {D : DynamicMesh1D N} (hN : 0 < N) {a : ℝ → ℝ → ℝ}
    {numFlux : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℕ} {U : Fin N → Fin (k + 1) → ℝ} {t : ℝ}
    (hF : interfaceNumFlux D hN a numFlux U t (Fin.last N) =
      interfaceNumFlux D hN a numFlux U t 0) :
    (∑ j : Fin N, eldgSpatialRHS D hN a numFlux U t j 0) = 0 := by
  simp only [eldgSpatialRHS_zero_mode, neg_add_eq_sub, Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ (interfaceNumFlux D hN a numFlux U t),
    Fin.sum_univ_castSucc (interfaceNumFlux D hN a numFlux U t), hF]

end TracesAndOperators

/-! ### 3. Periodic broken-polynomial extension and upstream initialization -/

private lemma exists_mem_Ico_nodes :
    ∀ {N : ℕ} (x : Fin (N + 1) → ℝ), StrictMono x → ∀ {y : ℝ},
      y ∈ Ico (x 0) (x (Fin.last N)) → ∃ j : Fin N, y ∈ Ico (x j.castSucc) (x j.succ)
  | 0, _, _, _, hy => absurd hy.2 (not_lt_of_ge (by simpa [Fin.last] using hy.1))
  | n + 1, x, hx, y, hy => by
    by_cases hlt : y < x (Fin.last n).castSucc
    · obtain ⟨j, hj⟩ := exists_mem_Ico_nodes (fun r ↦ x r.castSucc)
        (fun a b hab ↦ hx (Fin.castSucc_lt_castSucc_iff.mpr hab)) ⟨hy.1, hlt⟩
      exact ⟨j.castSucc, hj.1, hj.2⟩
    · exact ⟨Fin.last n, not_lt.mp hlt, by simpa [Fin.succ_last] using hy.2⟩

private lemma intervalIntegrable_of_cells :
    ∀ {N : ℕ} (x : Fin (N + 1) → ℝ) {f : ℝ → ℝ},
      (∀ j : Fin N, IntervalIntegrable f volume (x j.castSucc) (x j.succ)) →
      IntervalIntegrable f volume (x 0) (x (Fin.last N))
  | 0, _, _, _ => IntervalIntegrable.refl
  | n + 1, x, _, hf => by
    have ih := intervalIntegrable_of_cells (fun r ↦ x r.castSucc) (fun j ↦ hf j.castSucc)
    simpa [Fin.succ_last] using ih.trans (hf (Fin.last n))

namespace MeshPartition1D

variable {N : ℕ} (M : MeshPartition1D N)

/-- Periodic coordinate wraparound mapping `x : ℝ` into $[x_a, x_b)$ via fractional parts. -/
noncomputable def periodicWrap (x : ℝ) : ℝ :=
  M.leftDomain + Int.fract ((x - M.leftDomain) / M.domainLength) * M.domainLength
theorem periodicWrap_def (x : ℝ) : M.periodicWrap x =
    M.leftDomain + Int.fract ((x - M.leftDomain) / M.domainLength) * M.domainLength := rfl

/-- `periodicWrap` is periodic of period `M.domainLength`. -/
theorem periodicWrap_periodic : Function.Periodic M.periodicWrap M.domainLength := fun x ↦ by
  rcases eq_or_ne M.domainLength 0 with h0 | hne
  · simp [h0]
  · rw [periodicWrap_def, periodicWrap_def]
    have hshift : (x + M.domainLength - M.leftDomain) / M.domainLength =
        (x - M.leftDomain) / M.domainLength + 1 := by field_simp [hne]; ring
    rw [hshift, Int.fract_add_one]

/-- When $0 < N$, `periodicWrap x` lies in $[x_a, x_b)$. -/
theorem periodicWrap_mem_Ico (hN : 0 < N) (x : ℝ) :
    M.periodicWrap x ∈ Ico M.leftDomain M.rightDomain := by
  have hmem := Int.fract_div_mul_self_mem_Ico M.domainLength (x - M.leftDomain)
    (M.domainLength_pos hN)
  exact ⟨by rw [periodicWrap_def]; linarith [hmem.1],
    by rw [periodicWrap_def]; linarith [hmem.2, M.domainLength_def]⟩

/-- Points already in $[x_a, x_b)$ are fixed by `periodicWrap`. -/
theorem periodicWrap_eq_self {x : ℝ} (hx : x ∈ Ico M.leftDomain M.rightDomain) :
    M.periodicWrap x = x := by
  have hL : 0 < M.domainLength := by linarith [hx.1, hx.2, M.domainLength_def]
  have h0 : 0 ≤ (x - M.leftDomain) / M.domainLength := div_nonneg (sub_nonneg.mpr hx.1) hL.le
  have h1 : (x - M.leftDomain) / M.domainLength < 1 :=
    (div_lt_one hL).mpr (by linarith [hx.2, M.domainLength_def])
  rw [periodicWrap_def, Int.fract_eq_self.mpr ⟨h0, h1⟩, div_mul_cancel₀ _ hL.ne']; ring

/-- Every point of $[x_a, x_b)$ belongs to a half-open cell $[x_{j-1/2}, x_{j+1/2})$. -/
theorem exists_mem_Ico_cell {y : ℝ} (hy : y ∈ Ico M.leftDomain M.rightDomain) :
    ∃ j : Fin N, y ∈ Ico (M.cellLeft j) (M.cellRight j) := by
  simp_rw [M.cellLeft_def, M.cellRight_def]
  exact exists_mem_Ico_nodes M.node M.strictMono_node
    (by simpa [M.leftDomain_def, M.rightDomain_def] using hy)

/-- Half-open mesh cells $[x_{j-1/2}, x_{j+1/2})$ are pairwise disjoint. -/
theorem eq_of_mem_Ico_cell {j₁ j₂ : Fin N} {y : ℝ}
    (h₁ : y ∈ Ico (M.cellLeft j₁) (M.cellRight j₁))
    (h₂ : y ∈ Ico (M.cellLeft j₂) (M.cellRight j₂)) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · linarith [h₁.2, h₂.1, M.cellRight_def j₁ ▸ M.cellLeft_def j₂ ▸
      M.strictMono_node.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  · rfl
  · linarith [h₂.2, h₁.1, M.cellRight_def j₂ ▸ M.cellLeft_def j₁ ▸
      M.strictMono_node.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]

/-- Unique cell index `j : Fin N` whose half-open cell $[x_{j-1/2}, x_{j+1/2})$ contains
`M.periodicWrap x`. -/
noncomputable def periodicCell (hN : 0 < N) (x : ℝ) : Fin N :=
  Fin.find (fun j : Fin N ↦ M.periodicWrap x ∈ Ico (M.cellLeft j) (M.cellRight j))
    (M.exists_mem_Ico_cell (M.periodicWrap_mem_Ico hN x))

theorem periodicCell_mem_Ico (hN : 0 < N) (x : ℝ) :
    M.periodicWrap x ∈ Ico (M.cellLeft (M.periodicCell hN x)) (M.cellRight (M.periodicCell hN x)) :=
  Fin.find_spec (p := fun j : Fin N ↦ M.periodicWrap x ∈ Ico (M.cellLeft j) (M.cellRight j)) _

theorem periodicCell_periodic (hN : 0 < N) :
    Function.Periodic (M.periodicCell hN) M.domainLength := fun x ↦ by
  have h1 := M.periodicCell_mem_Ico hN (x + M.domainLength)
  rw [M.periodicWrap_periodic x] at h1
  exact M.eq_of_mem_Ico_cell h1 (M.periodicCell_mem_Ico hN x)

theorem periodicCell_eq_of_mem_Ico (hN : 0 < N) {j : Fin N} {x : ℝ}
    (hx : x ∈ Ico (M.cellLeft j) (M.cellRight j)) : M.periodicCell hN x = j := by
  have hdom : x ∈ Ico M.leftDomain M.rightDomain :=
    ⟨(M.leftDomain_def ▸ M.cellLeft_def j ▸
      M.strictMono_node.monotone (Fin.zero_le _)).trans hx.1,
      hx.2.trans_le (M.cellRight_def j ▸ M.rightDomain_def ▸
        M.strictMono_node.monotone (Fin.le_last _))⟩
  have hmem := M.periodicCell_mem_Ico hN x
  rw [M.periodicWrap_eq_self hdom] at hmem
  exact M.eq_of_mem_Ico_cell hmem hx

end MeshPartition1D

section UpstreamAndPeriodic

variable {N : ℕ}

/-- Periodic piecewise-polynomial extension $u_h^{\mathrm{per}} : \mathbb{R} \to \mathbb{R}$ of
broken modal data `U : Fin N → Fin (k + 1) → ℝ` from $[x_a, x_b)$ to all of $\mathbb{R}$. -/
noncomputable def periodicBrokenEval (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (x : ℝ) : ℝ :=
  let j := M.periodicCell hN x
  modalEval (M.cellLeft j) (M.cellRight j) (U j) (M.periodicWrap x)
theorem periodicBrokenEval_def (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (x : ℝ) : periodicBrokenEval M hN U x =
      let j := M.periodicCell hN x
      modalEval (M.cellLeft j) (M.cellRight j) (U j) (M.periodicWrap x) := rfl

/-- `periodicBrokenEval` is periodic with period `M.domainLength`. -/
theorem periodicBrokenEval_periodic (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) :
    Function.Periodic (periodicBrokenEval M hN U) M.domainLength := fun x ↦ by
  simp only [periodicBrokenEval_def, M.periodicCell_periodic hN x, M.periodicWrap_periodic x]

/-- On each half-open cell $[x_{j-1/2}, x_{j+1/2})$, `periodicBrokenEval` agrees with `modalEval`.
-/
theorem periodicBrokenEval_eq_modalEval_of_mem_Ico (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) {j : Fin N} {x : ℝ}
    (hx : x ∈ Ico (M.cellLeft j) (M.cellRight j)) :
    periodicBrokenEval M hN U x = modalEval (M.cellLeft j) (M.cellRight j) (U j) x := by
  have hdom : x ∈ Ico M.leftDomain M.rightDomain :=
    ⟨(M.leftDomain_def ▸ M.cellLeft_def j ▸
      M.strictMono_node.monotone (Fin.zero_le _)).trans hx.1,
      hx.2.trans_le (M.cellRight_def j ▸ M.rightDomain_def ▸
        M.strictMono_node.monotone (Fin.le_last _))⟩
  rw [periodicBrokenEval_def, M.periodicCell_eq_of_mem_Ico hN hx, M.periodicWrap_eq_self hdom]

/-- `periodicBrokenEval` is interval-integrable over every compact interval `[a, b]` in `ℝ`. -/
theorem intervalIntegrable_periodicBrokenEval (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (a b : ℝ) :
    IntervalIntegrable (periodicBrokenEval M hN U) volume a b := by
  have hcell : ∀ j : Fin N,
      IntervalIntegrable (periodicBrokenEval M hN U) volume (M.node j.castSucc) (M.node j.succ) :=
    fun j ↦ by
      rw [← M.cellLeft_def, ← M.cellRight_def]
      have hcont : Continuous (modalEval (M.cellLeft j) (M.cellRight j) (U j)) := by
        rw [show modalEval (M.cellLeft j) (M.cellRight j) (U j) =
            fun x ↦ (modalPoly (M.cellLeft j) (M.cellRight j) (U j)).eval x from
          funext fun x ↦ (eval_modalPoly _ _ (U j) x).symm]
        exact poly_eval_continuous _
      refine (hcont.intervalIntegrable _ _).congr_uIoo fun x hx ↦ ?_
      rw [uIoo_of_le (M.cellLeft_lt_cellRight j).le] at hx
      exact (periodicBrokenEval_eq_modalEval_of_mem_Ico M hN U (Ioo_subset_Ico_self hx)).symm
  have hdom : IntervalIntegrable (periodicBrokenEval M hN U) volume
      M.leftDomain (M.leftDomain + M.domainLength) := by
    rw [show M.leftDomain + M.domainLength = M.node (Fin.last N) by
      rw [M.domainLength_def, M.rightDomain_def]; ring, M.leftDomain_def]
    exact intervalIntegrable_of_cells M.node hcell
  exact (periodicBrokenEval_periodic M hN U).intervalIntegrable
    (M.domainLength_pos hN).ne' hdom a b

/-- Integrating `periodicBrokenEval` over cell $I_j$ recovers $\Delta x_j\, U_{j, 0}$. -/
theorem integral_cell_periodicBrokenEval (M : MeshPartition1D N) (hN : 0 < N) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (j : Fin N) :
    ∫ x in M.cellLeft j..M.cellRight j, periodicBrokenEval M hN U x = M.cellWidth j * U j 0 := by
  have heq : (uIoo (M.cellLeft j) (M.cellRight j)).EqOn (periodicBrokenEval M hN U)
      (modalEval (M.cellLeft j) (M.cellRight j) (U j)) := fun x hx ↦ by
    rw [uIoo_of_le (M.cellLeft_lt_cellRight j).le] at hx
    exact periodicBrokenEval_eq_modalEval_of_mem_Ico M hN U (Ioo_subset_Ico_self hx)
  rw [intervalIntegral.integral_congr_uIoo heq,
    integral_modalEval (M.cellLeft_lt_cellRight j) (U j), ← M.cellWidth_def]

/-- Upstream Petrov–Galerkin moment vector
$\tilde{U}_j^n = \left(\int_{I_j^\star} u_{\mathrm{prev}}(x)\,\psi_{j, i}(x, t_{\mathrm{Start}})\,
\mathrm{d}x\right)_{0 \le i \le k}$ at $t^n$. -/
noncomputable def geldgUpstreamMoment (D : DynamicMesh1D N) (α : Fin N → ℝ) (k : ℕ)
    (uPrev : ℝ → ℝ) (j : Fin N) : Fin (k + 1) → ℝ :=
  fun i ↦ ∫ x in D.upstreamLeft j..D.upstreamRight j,
    uPrev x * geldgTestBasis D j (α j) i.val x D.tStart
theorem geldgUpstreamMoment_def (D : DynamicMesh1D N) (α : Fin N → ℝ) (k : ℕ) (uPrev : ℝ → ℝ)
    (j : Fin N) : geldgUpstreamMoment D α k uPrev j = fun i ↦
      ∫ x in D.upstreamLeft j..D.upstreamRight j,
        uPrev x * geldgTestBasis D j (α j) i.val x D.tStart := rfl
@[simp, grind =] theorem geldgUpstreamMoment_apply (D : DynamicMesh1D N) (α : Fin N → ℝ) (k : ℕ)
    (uPrev : ℝ → ℝ) (j : Fin N) (i : Fin (k + 1)) : geldgUpstreamMoment D α k uPrev j i =
      ∫ x in D.upstreamLeft j..D.upstreamRight j,
        uPrev x * geldgTestBasis D j (α j) i.val x D.tStart := rfl

/-- Stage-`0` GEL DG modal vector $U_j^{(0)} = A_j(t^n)^{-1}\,\tilde{U}_j^n$ on $I_j^\star$. -/
noncomputable def geldgStageZero (D : DynamicMesh1D N) (α : Fin N → ℝ) (k : ℕ) (uPrev : ℝ → ℝ)
    (j : Fin N) : Fin (k + 1) → ℝ :=
  (geldgMassMatrix D j (α j) k D.tStart)⁻¹.mulVec (geldgUpstreamMoment D α k uPrev j)
theorem geldgStageZero_def (D : DynamicMesh1D N) (α : Fin N → ℝ) (k : ℕ) (uPrev : ℝ → ℝ)
    (j : Fin N) : geldgStageZero D α k uPrev j =
      (geldgMassMatrix D j (α j) k D.tStart)⁻¹.mulVec (geldgUpstreamMoment D α k uPrev j) := rfl

/-- Whenever $\Delta x_j^\star > 0$, $A_j(t^n)\,U_j^{(0)} = \tilde{U}_j^n$. -/
theorem geldgMassMatrix_mulVec_geldgStageZero {D : DynamicMesh1D N} (α : Fin N → ℝ) (k : ℕ)
    (uPrev : ℝ → ℝ) {j : Fin N} (hup : 0 < D.upstreamCellWidth j) :
    (geldgMassMatrix D j (α j) k D.tStart).mulVec (geldgStageZero D α k uPrev j) =
      geldgUpstreamMoment D α k uPrev j := by
  have hw : 0 < D.dynCellWidth j D.tStart := D.upstreamCellWidth_def j ▸ hup
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_geldgMassMatrix D (α j) k hw)
  rw [geldgStageZero_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Mode `0` of `geldgStageZero` satisfies $\Delta x_j^\star\,U_{j, 0}^{(0)} =
\int_{I_j^\star} u_{\mathrm{prev}}(x)\,\mathrm{d}x$ when $\Delta x_j^\star > 0$. -/
theorem upstreamCellWidth_mul_geldgStageZero_zero {D : DynamicMesh1D N} (α : Fin N → ℝ) (k : ℕ)
    (uPrev : ℝ → ℝ) {j : Fin N} (hup : 0 < D.upstreamCellWidth j) :
    D.upstreamCellWidth j * geldgStageZero D α k uPrev j 0 =
      ∫ x in D.upstreamLeft j..D.upstreamRight j, uPrev x := by
  have hw : 0 < D.dynCellWidth j D.tStart := D.upstreamCellWidth_def j ▸ hup
  have h0 := congrFun (geldgMassMatrix_mulVec_geldgStageZero α k uPrev hup) 0
  rw [geldgMassMatrix_mulVec_zero_mode D (α j) _ hw, ← D.upstreamCellWidth_def,
    geldgUpstreamMoment_apply] at h0
  simpa using h0

/-- Exact single-step semi-Lagrangian DG (`SL DG`) upstream $L^2$ projection onto $I_j^\star$. -/
noncomputable def sldgStep (D : DynamicMesh1D N) (k : ℕ) (uPrev : ℝ → ℝ) (j : Fin N) :
    Fin (k + 1) → ℝ :=
  modalProject (D.upstreamLeft j) (D.upstreamRight j) k uPrev
theorem sldgStep_def (D : DynamicMesh1D N) (k : ℕ) (uPrev : ℝ → ℝ) (j : Fin N) :
    sldgStep D k uPrev j = modalProject (D.upstreamLeft j) (D.upstreamRight j) k uPrev := rfl

/-- Exact upstream equivalence: when $\Delta x_j^\star > 0$ and `uPrev` is interval-integrable on
$I_j^\star$, `geldgStageZero` equals `modalProject` on $I_j^\star$, independent of $\alpha_j$. -/
theorem geldgStageZero_eq_modalProject {D : DynamicMesh1D N} (α : Fin N → ℝ) (k : ℕ)
    {uPrev : ℝ → ℝ} {j : Fin N} (hup : 0 < D.upstreamCellWidth j)
    (hu : IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j)) :
    geldgStageZero D α k uPrev j = modalProject (D.upstreamLeft j) (D.upstreamRight j) k uPrev := by
  have hw : 0 < D.dynCellWidth j D.tStart := D.upstreamCellWidth_def j ▸ hup
  let shift : ℝ := α j * (D.tStart - D.tEnd)
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := (geldgNormMassMatrix D j (α j) k D.tStart)⁻¹
  ext m
  rw [geldgStageZero_def, geldgMassMatrix_inv_eq D (α j) k hw, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, ← D.upstreamCellWidth_def, modalProject_apply,
    show D.upstreamRight j - D.upstreamLeft j = D.upstreamCellWidth j by
      rw [D.upstreamRight_def, D.upstreamLeft_def, ← D.dynCellWidth_def, D.upstreamCellWidth_def]]
  congr 1
  change (∑ i : Fin (k + 1), B m i * geldgUpstreamMoment D α k uPrev j i) = _
  have hterm : ∀ i : Fin (k + 1), B m i * geldgUpstreamMoment D α k uPrev j i =
      ∫ x in D.upstreamLeft j..D.upstreamRight j, B m i *
        (uPrev x * (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).eval
          (x - shift)) := fun i ↦ by
    rw [geldgUpstreamMoment_apply, ← intervalIntegral.integral_const_mul]; rfl
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
      IntervalIntegrable (fun x ↦ B m i *
        (uPrev x * (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).eval
          (x - shift))) volume (D.upstreamLeft j) (D.upstreamRight j) := fun i _ ↦
    (hu.mul_continuousOn ((poly_eval_continuous _).comp
      (continuous_id.sub continuous_const)).continuousOn).const_mul (B m i)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hsum : (∑ i : Fin (k + 1), B m i *
      (uPrev x * (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).eval
        (x - shift))) =
      uPrev x * (B.mulVec (fun i ↦ geldgTestBasis D j (α j) i.val x D.tStart)) m := by
    simp only [Matrix.mulVec, dotProduct, geldgTestBasis_def, shift, Finset.mul_sum]
    congr 1; ext i; ring
  rw [hsum, show B.mulVec (fun i ↦ geldgTestBasis D j (α j) i.val x D.tStart) =
      fun m' ↦ geldgTrialBasis D j m'.val x D.tStart from
    geldgNormMassMatrix_inv_mulVec_test D (α j) k hw x]
  dsimp only
  rw [geldgTrialBasis_eq_cellLegendrePoly_dyn, ← D.upstreamLeft_def, ← D.upstreamRight_def]

/-- Under $\Delta x_j^\star > 0$ and interval-integrability of `uPrev`, `geldgStageZero` coincides
with `sldgStep`. -/
theorem geldgStageZero_eq_sldgStep {D : DynamicMesh1D N} (α : Fin N → ℝ) (k : ℕ)
    {uPrev : ℝ → ℝ} {j : Fin N} (hup : 0 < D.upstreamCellWidth j)
    (hu : IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j)) :
    geldgStageZero D α k uPrev j = sldgStep D k uPrev j :=
  geldgStageZero_eq_modalProject α k hup hu

end UpstreamAndPeriodic

/-! ### 4. Fully discrete Shu–Osher Runge–Kutta evolution (`GEL DG` and `EL DG`) -/

namespace DynamicMesh1D

variable {N : ℕ} (D : DynamicMesh1D N)

/-- Physical stage time $t^{(r)} = t_{\mathrm{Start}} + d_r\,\Delta t$ of a Shu–Osher RK scheme. -/
def stageTime {s : ℕ} (rk : ShuOsherRK s) (r : Fin (s + 1)) : ℝ := D.tStart + rk.stageNode r * D.dt
theorem stageTime_def {s : ℕ} (rk : ShuOsherRK s) (r : Fin (s + 1)) :
    D.stageTime rk r = D.tStart + rk.stageNode r * D.dt := rfl

theorem stageTime_zero_of_rowNormalized {s : ℕ} {rk : ShuOsherRK s} (hrk : rk.IsRowNormalized) :
    D.stageTime rk 0 = D.tStart := by rw [stageTime_def, hrk.2.1, zero_mul, add_zero]

theorem stageTime_last_of_rowNormalized {s : ℕ} {rk : ShuOsherRK s} (hrk : rk.IsRowNormalized) :
    D.stageTime rk (Fin.last s) = D.tEnd := by
  rw [stageTime_def, hrk.2.2, one_mul, D.dt_def, add_sub_cancel]

/-- Whenever $d_r \in [0, 1]$, $t^{(r)} \in [t_{\mathrm{Start}}, t_{\mathrm{End}}]$. -/
theorem stageTime_mem_Icc {s : ℕ} {rk : ShuOsherRK s} {r : Fin (s + 1)}
    (hr : rk.stageNode r ∈ Icc (0 : ℝ) 1) : D.stageTime rk r ∈ Icc D.tStart D.tEnd := by
  rw [stageTime_def, D.dt_def]
  have hdt : 0 ≤ D.tEnd - D.tStart := sub_nonneg.mpr D.ht.le
  exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩

end DynamicMesh1D

section FullyDiscrete

variable {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N) (a : ℝ → ℝ → ℝ)
  (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ)

/-- Recursive `s`-stage Shu–Osher Runge–Kutta evolution of the fully discrete GEL DG scheme. -/
noncomputable def geldgRKStages (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (uPrev : ℝ → ℝ) (r : Fin (s + 1)) : Fin N → Fin (k + 1) → ℝ :=
  match r with
  | ⟨0, _⟩ => geldgStageZero D α k uPrev
  | ⟨i + 1, hm⟩ =>
    let iFin : Fin s := ⟨i, Nat.lt_of_succ_lt_succ hm⟩
    fun j ↦ (geldgMassMatrix D j (α j) k (D.stageTime rk iFin.succ))⁻¹.mulVec
      (∑ l : Fin (i + 1),
        (rk.alpha iFin l •
          (geldgMassMatrix D j (α j) k (D.stageTime rk ⟨l.val, by omega⟩)).mulVec
            (geldgRKStages α rk k uPrev ⟨l.val, by omega⟩ j) +
          (rk.beta iFin l * D.dt) • geldgSpatialRHS D hN a numFlux α
            (geldgRKStages α rk k uPrev ⟨l.val, by omega⟩) (D.stageTime rk ⟨l.val, by omega⟩) j))
termination_by r.val

@[simp, grind =] theorem geldgRKStages_zero (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (uPrev : ℝ → ℝ) : geldgRKStages D hN a numFlux α rk k uPrev 0 = geldgStageZero D α k uPrev := by
  change geldgRKStages D hN a numFlux α rk k uPrev ⟨0, Nat.zero_lt_succ s⟩ = _
  conv_lhs => unfold geldgRKStages

@[simp, grind =] theorem geldgRKStages_succ (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (uPrev : ℝ → ℝ) (i : Fin s) (j : Fin N) :
    geldgRKStages D hN a numFlux α rk k uPrev i.succ j =
      (geldgMassMatrix D j (α j) k (D.stageTime rk i.succ))⁻¹.mulVec
        (∑ l : Fin (i.val + 1),
          (rk.alpha i l •
            (geldgMassMatrix D j (α j) k (D.stageTime rk ⟨l.val, by omega⟩)).mulVec
              (geldgRKStages D hN a numFlux α rk k uPrev ⟨l.val, by omega⟩ j) +
            (rk.beta i l * D.dt) • geldgSpatialRHS D hN a numFlux α
              (geldgRKStages D hN a numFlux α rk k uPrev ⟨l.val, by omega⟩)
              (D.stageTime rk ⟨l.val, by omega⟩) j)) := by
  change geldgRKStages D hN a numFlux α rk k uPrev ⟨i.val + 1, i.succ.isLt⟩ j = _
  conv_lhs => unfold geldgRKStages

/-- Mass-matrix form $A_j(t^{(i+1)})\,U_j^{(i+1)} =
\sum_{l=0}^i [\alpha_{i,l} A_j(t^{(l)}) U_j^{(l)} + \beta_{i,l} \Delta t\,\mathcal{L}_j^{(l)}]$
when $\Delta x_j(t^{(i+1)}) > 0$. -/
theorem geldgMassMatrix_mulVec_geldgRKStages_succ (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (k : ℕ) (uPrev : ℝ → ℝ) (i : Fin s) {j : Fin N}
    (hw : 0 < D.dynCellWidth j (D.stageTime rk i.succ)) :
    (geldgMassMatrix D j (α j) k (D.stageTime rk i.succ)).mulVec
        (geldgRKStages D hN a numFlux α rk k uPrev i.succ j) =
      ∑ l : Fin (i.val + 1),
        (rk.alpha i l •
          (geldgMassMatrix D j (α j) k (D.stageTime rk ⟨l.val, by omega⟩)).mulVec
            (geldgRKStages D hN a numFlux α rk k uPrev ⟨l.val, by omega⟩ j) +
          (rk.beta i l * D.dt) • geldgSpatialRHS D hN a numFlux α
            (geldgRKStages D hN a numFlux α rk k uPrev ⟨l.val, by omega⟩)
            (D.stageTime rk ⟨l.val, by omega⟩) j) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_geldgMassMatrix D (α j) k hw)
  rw [geldgRKStages_succ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Single-step fully discrete GEL RK DG update $U^{n+1} = U^{(s)}$ from initial data `uPrev`. -/
noncomputable def geldgRKStep (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (uPrev : ℝ → ℝ) : Fin N → Fin (k + 1) → ℝ :=
  geldgRKStages D hN a numFlux α rk k uPrev (Fin.last s)
theorem geldgRKStep_def (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ) (uPrev : ℝ → ℝ) :
    geldgRKStep D hN a numFlux α rk k uPrev =
      geldgRKStages D hN a numFlux α rk k uPrev (Fin.last s) := rfl

/-- Single-step periodic fully discrete GEL RK DG operator advancing broken modal data `Un`. -/
noncomputable def geldgPeriodicRKStep (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (Un : Fin N → Fin (k + 1) → ℝ) : Fin N → Fin (k + 1) → ℝ :=
  geldgRKStep D hN a numFlux α rk k (periodicBrokenEval D.mesh hN Un)
theorem geldgPeriodicRKStep_def (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (Un : Fin N → Fin (k + 1) → ℝ) : geldgPeriodicRKStep D hN a numFlux α rk k Un =
      geldgRKStep D hN a numFlux α rk k (periodicBrokenEval D.mesh hN Un) := rfl

/-- Recursive `s`-stage Shu–Osher Runge–Kutta evolution of the fully discrete EL DG scheme. -/
noncomputable def eldgRKStages {s : ℕ} (rk : ShuOsherRK s) (k : ℕ) (uPrev : ℝ → ℝ)
    (r : Fin (s + 1)) : Fin N → Fin (k + 1) → ℝ :=
  match r with
  | ⟨0, _⟩ => sldgStep D k uPrev
  | ⟨i + 1, hm⟩ =>
    let iFin : Fin s := ⟨i, Nat.lt_of_succ_lt_succ hm⟩
    fun j ↦ (D.dynCellWidth j (D.stageTime rk iFin.succ))⁻¹ •
      ∑ l : Fin (i + 1),
        ((rk.alpha iFin l * D.dynCellWidth j (D.stageTime rk ⟨l.val, by omega⟩)) •
          eldgRKStages rk k uPrev ⟨l.val, by omega⟩ j +
          (rk.beta iFin l * D.dt) • eldgSpatialRHS D hN a numFlux
            (eldgRKStages rk k uPrev ⟨l.val, by omega⟩) (D.stageTime rk ⟨l.val, by omega⟩) j)
termination_by r.val

@[simp, grind =] theorem eldgRKStages_zero {s : ℕ} (rk : ShuOsherRK s) (k : ℕ) (uPrev : ℝ → ℝ) :
    eldgRKStages D hN a numFlux rk k uPrev 0 = sldgStep D k uPrev := by
  change eldgRKStages D hN a numFlux rk k uPrev ⟨0, Nat.zero_lt_succ s⟩ = _
  conv_lhs => unfold eldgRKStages

@[simp, grind =] theorem eldgRKStages_succ {s : ℕ} (rk : ShuOsherRK s) (k : ℕ) (uPrev : ℝ → ℝ)
    (i : Fin s) (j : Fin N) :
    eldgRKStages D hN a numFlux rk k uPrev i.succ j =
      (D.dynCellWidth j (D.stageTime rk i.succ))⁻¹ •
        ∑ l : Fin (i.val + 1),
          ((rk.alpha i l * D.dynCellWidth j (D.stageTime rk ⟨l.val, by omega⟩)) •
            eldgRKStages D hN a numFlux rk k uPrev ⟨l.val, by omega⟩ j +
            (rk.beta i l * D.dt) • eldgSpatialRHS D hN a numFlux
              (eldgRKStages D hN a numFlux rk k uPrev ⟨l.val, by omega⟩)
              (D.stageTime rk ⟨l.val, by omega⟩) j) := by
  change eldgRKStages D hN a numFlux rk k uPrev ⟨i.val + 1, i.succ.isLt⟩ j = _
  conv_lhs => unfold eldgRKStages

/-- Mass-scaled recurrence $\Delta x_j(t^{(i+1)})\,U_j^{(i+1)} = \sum_{l=0}^i [\alpha_{i,l}
\Delta x_j(t^{(l)}) U_j^{(l)} + \beta_{i,l} \Delta t\,\tilde{\mathcal{L}}_j^{(l)}]$ for EL DG. -/
theorem dynCellWidth_smul_eldgRKStages_succ {s : ℕ} (rk : ShuOsherRK s) (k : ℕ) (uPrev : ℝ → ℝ)
    (i : Fin s) {j : Fin N} (hw : 0 < D.dynCellWidth j (D.stageTime rk i.succ)) :
    D.dynCellWidth j (D.stageTime rk i.succ) • eldgRKStages D hN a numFlux rk k uPrev i.succ j =
      ∑ l : Fin (i.val + 1),
        ((rk.alpha i l * D.dynCellWidth j (D.stageTime rk ⟨l.val, by omega⟩)) •
          eldgRKStages D hN a numFlux rk k uPrev ⟨l.val, by omega⟩ j +
          (rk.beta i l * D.dt) • eldgSpatialRHS D hN a numFlux
            (eldgRKStages D hN a numFlux rk k uPrev ⟨l.val, by omega⟩)
            (D.stageTime rk ⟨l.val, by omega⟩) j) := by
  rw [eldgRKStages_succ, smul_inv_smul₀ hw.ne']

/-- Single-step fully discrete EL RK DG update $U^{n+1} = U^{(s)}$ from initial data `uPrev`. -/
noncomputable def eldgRKStep {s : ℕ} (rk : ShuOsherRK s) (k : ℕ) (uPrev : ℝ → ℝ) :
    Fin N → Fin (k + 1) → ℝ := eldgRKStages D hN a numFlux rk k uPrev (Fin.last s)
theorem eldgRKStep_def {s : ℕ} (rk : ShuOsherRK s) (k : ℕ) (uPrev : ℝ → ℝ) :
    eldgRKStep D hN a numFlux rk k uPrev =
      eldgRKStages D hN a numFlux rk k uPrev (Fin.last s) := rfl

/-- Single-step periodic fully discrete EL RK DG operator advancing broken modal data `Un`. -/
noncomputable def eldgPeriodicRKStep {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (Un : Fin N → Fin (k + 1) → ℝ) : Fin N → Fin (k + 1) → ℝ :=
  eldgRKStep D hN a numFlux rk k (periodicBrokenEval D.mesh hN Un)
theorem eldgPeriodicRKStep_def {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (Un : Fin N → Fin (k + 1) → ℝ) : eldgPeriodicRKStep D hN a numFlux rk k Un =
      eldgRKStep D hN a numFlux rk k (periodicBrokenEval D.mesh hN Un) := rfl

/-! ### 5. Local cell mass balance and global periodic mass conservation -/

/-- Exact local finite-volume cell mass balance at stage `i : Fin s` of `geldgRKStages`:
whenever $\Delta x_j^\star > 0$ and all RK abscissas lie in $[0, 1]$, the dynamic cell mass
$\Delta x_j(t^{(i+1)})\,U_{j, 0}^{(i+1)}$ equals the Shu–Osher combination of prior stage cell
masses and net interface numerical fluxes $-\hat{F}_{j+1/2}^{(l)} + \hat{F}_{j-1/2}^{(l)}$. -/
theorem geldgRKStages_local_mass_balance (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (uPrev : ℝ → ℝ) (i : Fin s) {j : Fin N} (hup : 0 < D.upstreamCellWidth j)
    (hnode : ∀ r : Fin (s + 1), rk.stageNode r ∈ Icc (0 : ℝ) 1) :
    D.dynCellWidth j (D.stageTime rk i.succ) *
        geldgRKStages D hN a numFlux α rk k uPrev i.succ j 0 =
      ∑ l : Fin (i.val + 1),
        (rk.alpha i l * (D.dynCellWidth j (D.stageTime rk ⟨l.val, by omega⟩) *
          geldgRKStages D hN a numFlux α rk k uPrev ⟨l.val, by omega⟩ j 0) +
          (rk.beta i l * D.dt) *
            (-interfaceNumFlux D hN a numFlux
                (geldgRKStages D hN a numFlux α rk k uPrev ⟨l.val, by omega⟩)
                (D.stageTime rk ⟨l.val, by omega⟩) j.succ +
              interfaceNumFlux D hN a numFlux
                (geldgRKStages D hN a numFlux α rk k uPrev ⟨l.val, by omega⟩)
                (D.stageTime rk ⟨l.val, by omega⟩) j.castSucc)) := by
  have hw_pos : ∀ r : Fin (s + 1), 0 < D.dynCellWidth j (D.stageTime rk r) := fun r ↦
    D.dynCellWidth_pos_of_upstream_pos hup (D.stageTime_mem_Icc (hnode r))
  have hvec := congrFun (geldgMassMatrix_mulVec_geldgRKStages_succ D hN a numFlux α rk k uPrev i
    (hw_pos i.succ)) 0
  rw [geldgMassMatrix_mulVec_zero_mode D (α j) _ (hw_pos i.succ), Finset.sum_apply] at hvec
  refine hvec.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    geldgMassMatrix_mulVec_zero_mode D (α j) _ (hw_pos ⟨l.val, by omega⟩),
    geldgSpatialRHS_zero_mode]

/-- Stage-wise global periodic mass invariance: under periodic endpoint velocities, positive
upstream cell widths, row-normalized RK weights with abscissas in $[0, 1]$, and spatial
periodicity of $a(\cdot, t)$, the total dynamic mass $\sum_j \Delta x_j(t^{(r)})\,U_{j, 0}^{(r)}$
at every stage $r$ equals the upstream integral sum $\sum_j \int_{I_j^\star} u_{\mathrm{prev}}$. -/
theorem geldgRKStages_total_mass_eq (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (uPrev : ℝ → ℝ) (hvel : D.IsPeriodicVel) (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j)
    (hrk : rk.IsRowNormalized) (hnode : ∀ r : Fin (s + 1), rk.stageNode r ∈ Icc (0 : ℝ) 1)
    (ha : ∀ t : ℝ, Function.Periodic (fun x ↦ a x t) D.mesh.domainLength) (r : Fin (s + 1)) :
    (∑ j : Fin N, D.dynCellWidth j (D.stageTime rk r) *
        geldgRKStages D hN a numFlux α rk k uPrev r j 0) =
      ∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, uPrev x := by
  let Mstage : Fin (s + 1) → ℝ := fun m ↦
    ∑ j : Fin N, D.dynCellWidth j (D.stageTime rk m) *
      geldgRKStages D hN a numFlux α rk k uPrev m j 0
  have hM0 : Mstage 0 = ∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, uPrev x := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [D.stageTime_zero_of_rowNormalized hrk, ← D.upstreamCellWidth_def, geldgRKStages_zero,
      upstreamCellWidth_mul_geldgStageZero_zero α k uPrev (hup j)]
  have hMsucc : ∀ i : Fin s, Mstage i.succ = ∑ l : Fin (i.val + 1),
      (rk.alpha i l • Mstage ⟨l.val, by omega⟩ + (D.dt * rk.beta i l) • (0 : ℝ)) := fun i ↦ by
    simp only [Mstage, smul_eq_mul]
    simp_rw [geldgRKStages_local_mass_balance D hN a numFlux α rk k uPrev i (hup _) hnode]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hflux : (∑ j : Fin N, (-interfaceNumFlux D hN a numFlux
          (geldgRKStages D hN a numFlux α rk k uPrev ⟨l.val, by omega⟩)
          (D.stageTime rk ⟨l.val, by omega⟩) j.succ +
        interfaceNumFlux D hN a numFlux
          (geldgRKStages D hN a numFlux α rk k uPrev ⟨l.val, by omega⟩)
          (D.stageTime rk ⟨l.val, by omega⟩) j.castSucc)) = 0 := by
      simpa only [geldgSpatialRHS_zero_mode] using sum_geldgSpatialRHS_zero_mode (α := α) hN
        (interfaceNumFlux_periodic hN numFlux _ hvel (ha _))
    rw [hflux]; ring
  simpa [Mstage] using hrk.eq_add_smul_sum_effectiveWeight (dt := D.dt) (g := fun _ ↦ (0 : ℝ))
    hM0 hMsucc r

/-- Global periodic mass conservation of `geldgRKStep` for any locally integrable periodic
initial profile `uPrev : ℝ → ℝ`, arbitrary degree `k`, arbitrary `α`, and any `numFlux`. -/
theorem geldgRKStep_mass_conservation (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    {uPrev : ℝ → ℝ} (hvel : D.IsPeriodicVel) (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j)
    (hrk : rk.IsRowNormalized) (hnode : ∀ r : Fin (s + 1), rk.stageNode r ∈ Icc (0 : ℝ) 1)
    (ha : ∀ t : ℝ, Function.Periodic (fun x ↦ a x t) D.mesh.domainLength)
    (hu_per : Function.Periodic uPrev D.mesh.domainLength)
    (hu_int : ∀ a₁ a₂ : ℝ, IntervalIntegrable uPrev volume a₁ a₂) :
    (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgRKStep D hN a numFlux α rk k uPrev j) x) =
      ∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j, uPrev x := by
  have hlast := geldgRKStages_total_mass_eq D hN a numFlux α rk k uPrev
    hvel hup hrk hnode ha (Fin.last s)
  rw [D.stageTime_last_of_rowNormalized hrk] at hlast
  have hlhs : (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
        (geldgRKStep D hN a numFlux α rk k uPrev j) x) =
      ∑ j : Fin N, D.dynCellWidth j D.tEnd *
        geldgRKStages D hN a numFlux α rk k uPrev (Fin.last s) j 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_modalEval (D.mesh.cellLeft_lt_cellRight j), ← D.mesh.cellWidth_def,
        D.dynCellWidth_tEnd, geldgRKStep_def]
  rw [hlhs, hlast, D.sum_upstream_intervalIntegral_periodic hvel hu_per hu_int]

/-- **Global Periodic Mass Conservation of the Fully Discrete GEL RK DG Scheme**: for every broken
modal state $U^n \in V_h^k$, periodic interface velocities $\nu_0 = \nu_N$, positive upstream cell
widths $\Delta x_j^\star > 0$, row-normalized Shu–Osher RK scheme with stage abscissas in $[0, 1]$,
spatial periodicity of $a(\cdot, t)$, arbitrary adjoint speeds $\alpha_j$, and any single-valued
numerical flux `numFlux`,
$\sum_{j=0}^{N-1} \int_{I_j} u_h^{n+1}(x)\,\mathrm{d}x =
\sum_{j=0}^{N-1} \int_{I_j} u_h^n(x)\,\mathrm{d}x$. -/
theorem geldgPeriodicRKStep_mass_conservation (α : Fin N → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (Un : Fin N → Fin (k + 1) → ℝ) (hvel : D.IsPeriodicVel)
    (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j) (hrk : rk.IsRowNormalized)
    (hnode : ∀ r : Fin (s + 1), rk.stageNode r ∈ Icc (0 : ℝ) 1)
    (ha : ∀ t : ℝ, Function.Periodic (fun x ↦ a x t) D.mesh.domainLength) :
    (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgPeriodicRKStep D hN a numFlux α rk k Un j) x) =
      ∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x := by
  rw [geldgPeriodicRKStep_def, geldgRKStep_mass_conservation D hN a numFlux α rk k hvel hup hrk
    hnode ha (periodicBrokenEval_periodic D.mesh hN Un)
    (intervalIntegrable_periodicBrokenEval D.mesh hN Un)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_cell_periodicBrokenEval D.mesh hN Un j,
    integral_modalEval (D.mesh.cellLeft_lt_cellRight j) (Un j), ← D.mesh.cellWidth_def]

end FullyDiscrete

/-! ### 6. Concrete RK specializations and non-degenerate `P^2` periodic witness -/

/-- All stage abscissas of `forwardEulerShuOsher` lie in `[0, 1]`. -/
theorem stageNode_mem_Icc_forwardEulerShuOsher (r : Fin 2) :
    forwardEulerShuOsher.stageNode r ∈ Icc (0 : ℝ) 1 := by
  fin_cases r
  · change (0 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num
  · change (1 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num

/-- All stage abscissas of `sspRK2ShuOsher` lie in `[0, 1]`. -/
theorem stageNode_mem_Icc_sspRK2ShuOsher (r : Fin 3) :
    sspRK2ShuOsher.stageNode r ∈ Icc (0 : ℝ) 1 := by
  fin_cases r
  · change (0 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num
  · change (1 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num
  · change (1 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num

/-- All stage abscissas of `sspRK3ShuOsher` lie in `[0, 1]`. -/
theorem stageNode_mem_Icc_sspRK3ShuOsher (r : Fin 4) :
    sspRK3ShuOsher.stageNode r ∈ Icc (0 : ℝ) 1 := by
  fin_cases r
  · change (0 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num
  · change (1 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num
  · change (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num
  · change (1 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num

/-- All stage abscissas of `rk4ShuOsher` lie in `[0, 1]`. -/
theorem stageNode_mem_Icc_rk4ShuOsher (r : Fin 5) :
    rk4ShuOsher.stageNode r ∈ Icc (0 : ℝ) 1 := by
  fin_cases r
  · change (0 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num
  · change (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num
  · change (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num
  · change (1 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num
  · change (1 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num

/-- Periodic mass conservation specialized to `sspRK2ShuOsher`. -/
theorem geldgPeriodicRKStep_mass_conservation_sspRK2 {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (a : ℝ → ℝ → ℝ) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) (k : ℕ)
    (Un : Fin N → Fin (k + 1) → ℝ) (hvel : D.IsPeriodicVel)
    (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j)
    (ha : ∀ t : ℝ, Function.Periodic (fun x ↦ a x t) D.mesh.domainLength) :
    (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgPeriodicRKStep D hN a numFlux α sspRK2ShuOsher k Un j) x) =
      ∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x :=
  geldgPeriodicRKStep_mass_conservation D hN a numFlux α sspRK2ShuOsher k Un hvel hup
    isStageTimeConsistent_sspRK2ShuOsher.1 stageNode_mem_Icc_sspRK2ShuOsher ha

/-- Periodic mass conservation specialized to `sspRK3ShuOsher`. -/
theorem geldgPeriodicRKStep_mass_conservation_sspRK3 {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (a : ℝ → ℝ → ℝ) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) (k : ℕ)
    (Un : Fin N → Fin (k + 1) → ℝ) (hvel : D.IsPeriodicVel)
    (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j)
    (ha : ∀ t : ℝ, Function.Periodic (fun x ↦ a x t) D.mesh.domainLength) :
    (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgPeriodicRKStep D hN a numFlux α sspRK3ShuOsher k Un j) x) =
      ∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x :=
  geldgPeriodicRKStep_mass_conservation D hN a numFlux α sspRK3ShuOsher k Un hvel hup
    isStageTimeConsistent_sspRK3ShuOsher.1 stageNode_mem_Icc_sspRK3ShuOsher ha

/-- Periodic mass conservation specialized to `rk4ShuOsher`. -/
theorem geldgPeriodicRKStep_mass_conservation_rk4 {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (a : ℝ → ℝ → ℝ) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) (k : ℕ)
    (Un : Fin N → Fin (k + 1) → ℝ) (hvel : D.IsPeriodicVel)
    (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j)
    (ha : ∀ t : ℝ, Function.Periodic (fun x ↦ a x t) D.mesh.domainLength) :
    (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgPeriodicRKStep D hN a numFlux α rk4ShuOsher k Un j) x) =
      ∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x :=
  geldgPeriodicRKStep_mass_conservation D hN a numFlux α rk4ShuOsher k Un hvel hup
    isStageTimeConsistent_rk4ShuOsher.1 stageNode_mem_Icc_rk4ShuOsher ha

/-- Non-degenerate periodic 4-cell dynamic mesh on $[0, 2\pi]$ with spatially varying interface
velocities for the concrete $P^2$ mass-conservation witness. -/
noncomputable def witnessPeriodicDynMesh4 : DynamicMesh1D 4 where
  mesh := MeshPartition1D.uniform 0 (2 * Real.pi) 4 Real.two_pi_pos (by decide)
  tStart := 0
  tEnd := 1 / 5
  ht := by norm_num
  interfaceVel r :=
    if r.val = 1 then 6 / 5 else if r.val = 2 then 4 / 5 else if r.val = 3 then 11 / 10 else 1

/-- Concrete non-degenerate `N = 4`, `k = 2` (`P^2`), `sspRK3ShuOsher` periodic GEL DG witness
with variable velocity $a(x, t) = 1 + \sin x \cos t$, cell-varying perturbed adjoint speeds
$\alpha_j$, relative Lax-Friedrichs numerical flux, and explicit positive conserved mass $5\pi$. -/
theorem geldgPeriodicRKStep_mass_conservation_p2_witness :
    let D := witnessPeriodicDynMesh4
    let a : ℝ → ℝ → ℝ := fun x t ↦ 1 + Real.sin x * Real.cos t
    let numFlux : ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun aVal νVal uM uP ↦ relLaxFriedrichsFlux aVal νVal 2 uM uP
    let α : Fin 4 → ℝ := fun j ↦ 1 + (j.val : ℝ) / 10
    let Un : Fin 4 → Fin 3 → ℝ := fun j m ↦ ((j.val + 1 : ℕ) : ℝ) / ((m.val + 1 : ℕ) : ℝ)
    D.IsPeriodicVel ∧ (∀ j : Fin 4, 0 < D.upstreamCellWidth j) ∧
      (∑ j : Fin 4, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
            (geldgPeriodicRKStep D (by decide) a numFlux α sspRK3ShuOsher 2 Un j) x) =
        5 * Real.pi := by
  intro D a numFlux α Un
  have hvel : D.IsPeriodicVel := by simp [D, witnessPeriodicDynMesh4]
  have hdt : D.dt = 1 / 5 := by rw [D.dt_def]; change (1 / 5 : ℝ) - 0 = 1 / 5; ring
  have hcw : ∀ j : Fin 4, D.mesh.cellWidth j = Real.pi / 2 := fun j ↦ by
    change (MeshPartition1D.uniform 0 (2 * Real.pi) 4 Real.two_pi_pos (by decide)).cellWidth j = _
    rw [MeshPartition1D.uniform_cellWidth]; ring
  have hup : ∀ j : Fin 4, 0 < D.upstreamCellWidth j := fun j ↦ by
    rw [D.upstreamCellWidth_eq, hcw j, hdt]
    fin_cases j <;>
      simp only [D, witnessPeriodicDynMesh4, Fin.val_castSucc, Fin.val_succ] <;>
      norm_num <;> linarith [Real.two_le_pi]
  have ha : ∀ t : ℝ, Function.Periodic (fun x ↦ a x t) D.mesh.domainLength := fun t x ↦ by
    have hlen : D.mesh.domainLength = 2 * Real.pi := by
      let u := MeshPartition1D.uniform 0 (2 * Real.pi) 4 Real.two_pi_pos (by decide)
      change u.domainLength = 2 * Real.pi
      rw [MeshPartition1D.uniform_domainLength]; ring
    rw [hlen]; simp only [a, Real.sin_periodic x]
  refine ⟨hvel, hup, ?_⟩
  rw [geldgPeriodicRKStep_mass_conservation_sspRK3 D (by decide) a numFlux α 2 Un hvel hup ha]
  have hcell : ∀ j : Fin 4,
      (∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x) =
        (Real.pi / 2) * ((j.val + 1 : ℕ) : ℝ) := fun j ↦ by
    rw [integral_modalEval (D.mesh.cellLeft_lt_cellRight j) (Un j), ← D.mesh.cellWidth_def, hcw j]
    simp [Un]
  simp_rw [hcell]
  rw [Fin.sum_univ_four]
  change (Real.pi / 2) * ((0 + 1 : ℕ) : ℝ) + (Real.pi / 2) * ((1 + 1 : ℕ) : ℝ) +
      (Real.pi / 2) * ((2 + 1 : ℕ) : ℝ) + (Real.pi / 2) * ((3 + 1 : ℕ) : ℝ) = 5 * Real.pi
  push_cast; ring

end Papers.arxiv_2102_11383
