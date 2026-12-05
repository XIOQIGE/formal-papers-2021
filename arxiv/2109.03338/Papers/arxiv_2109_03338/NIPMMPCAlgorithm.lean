module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Pfeiffer, Ludovic Righetti,
   "$\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model
   Predictive Control", arXiv:2109.03338, https://arxiv.org/abs/2109.03338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03338.BarrierCalculus
public import Papers.arxiv_2109_03338.MPCFormulation
public import Papers.arxiv_2109_03338.NullSpaceIPM
public import Papers.arxiv_2109_03338.SparseBasisAndCholesky
public import Papers.arxiv_2109_03338.SparseQR
public import Papers.arxiv_2109_03338.SparseQRSolve
public import Papers.arxiv_2109_03338.VirtualControlsGeometry

/-!
# Primal–Dual NIPM-MPC Algorithm

This module formalizes the complete primal–dual null-space interior-point method for linear model
predictive control (Section 8, Algorithm 1 `` / ``, lines
630–659 of Kai Pfeiffer and Ludovic Righetti, `arXiv:2109.03338`):

1. **Offline precomputed operators and `lamE`-free projected residuals**:
   `nipmProjIneqMat` ($A_i N$), `nipmProjHessian` ($N^\top H N$ with QP Hessian scaling
   $H = 2 H_{\mathrm{MPC}}$ matching `mpcObjStacked`), and `nipmProjR1FromF` ($N^\top r_1$
   computed directly without storing or evaluating $\lambda_e$), together with the exact
   equivalence `nipmProjR1FromF_eq_rhsR1FromF` under `P.bUe * C + P.aXe * P.bUe = 0`.
2. **Solver state, sparse-QR initialization, and convergence predicates**:
   `NIPMState` storing only `(y, wI, lamI)` (zero `lamE`), `IsNIPMInteriorFeas`,
   `nipmInitState` initialized from `sparseQRFeasPoint` (`isNIPMInteriorFeas_nipmInitState` and
   `exists_sparseQR_nipmInitState`), the paper's predictor-residual test
   `IsPaperPredResidualSmall`, and the sharp dual-multiplier-free KKT test
   `IsSharpNullSpaceKKTSmall` (`isSharpNullSpaceKKTSmall_zero_iff_exists_isKKTZero`).
3. **Single-Cholesky Mehrotra predictor–corrector iteration and `i_max` loop**:
   `nipmPhiDiag`, `nipmPhiSub`, `nipmPhiSup`, `nipmSolveProjectedNormal`, `nipmRecoverWI`,
   `nipmRecoverLamI`, `nipmPredictorStep`, `nipmCorrectorStep`, `nipmIter`, `nipmLoopStep`, and
   `nipmRun`, reusing the exact same block-tridiagonal components `(YDiag, YSub, YSup)` of
   $N^\top \Phi N$ across both the predictor and corrector solves.
4. **Feasibility invariants, block-Cholesky exactness, underactuated virtual-control pipeline,
   and concrete witnesses**: `isNIPMInteriorFeas_nipmIter`, `isNIPMInteriorFeas_nipmLoopStep`,
   `isNIPMInteriorFeas_nipmRun`, `nipmIter_single_cholesky_exact`,
   `nipmIter_single_cholesky_exact_of_projectedPosDef`, `exists_underactuated_nipmRun`,
   `sampleSparseMPC_nipmRun_verified`, and `vcSample_underactuated_nipmRun_zero`.

## Main declarations

In namespace `Papers.arxiv_2109_03338`:
- **Offline operators & projected residual**: `nipmProjIneqMat`, `nipmProjHessian`,
  `nipmProjR1FromF`, `nipmProjR1FromF_eq_rhsR1FromF`, `mpcObjStacked_eq_half_two_smul`.
- **State, initialization & convergence**: `NIPMState`, `IsNIPMInteriorFeas`, `nipmInitState`,
  `isNIPMInteriorFeas_nipmInitState`, `exists_sparseQR_nipmInitState`,
  `IsPaperPredResidualSmall`, `IsSharpNullSpaceKKTSmall`,
  `isSharpNullSpaceKKTSmall_zero_iff_exists_isKKTZero`.
- **Single-Cholesky predictor–corrector & loop**: `nipmPhiDiag`, `nipmPhiSub`, `nipmPhiSup`,
  `nipmSolveProjectedNormal`, `nipmRecoverWI`, `nipmRecoverLamI`, `nipmPredictorStep`,
  `nipmCorrectorStep`, `nipmIter`, `nipmLoopStep`, `nipmRun`.
- **Invariants, exactness, underactuated pipeline & witnesses**: `isNIPMInteriorFeas_nipmIter`,
  `isNIPMInteriorFeas_nipmLoopStep`, `isNIPMInteriorFeas_nipmRun`,
  `nipmIter_single_cholesky_exact`, `nipmIter_single_cholesky_exact_of_projectedPosDef`,
  `exists_underactuated_nipmRun`, `sampleSparseMPC_nipmRun_verified`,
  `vcSample_underactuated_nipmRun_zero`.

## Source correspondence

Corresponds to `mpcIntPt.tex` (`arXiv:2109.03338`), Section 8
(lines 630–659, `` / ``), Section 5 (lines 452–505), and
Section 3 (lines 287–350):
- Offline projections $A_i N$, $N^\top H N$ (lines 638, 658): `nipmProjIneqMat`,
  `nipmProjHessian`.
- Initial feasible point via sparse QR (line 639): `nipmInitState`,
  `isNIPMInteriorFeas_nipmInitState`, `exists_sparseQR_nipmInitState`.
- Predictor residual $N^\top r_1$ and stopping tests (lines 641–642, 658):
  `nipmProjR1FromF`, `IsPaperPredResidualSmall`, `IsSharpNullSpaceKKTSmall`,
  `isSharpNullSpaceKKTSmall_zero_iff_exists_isKKTZero`.
- Single block-Cholesky composition/solve reused across predictor and corrector steps with
  projection, line search, and underactuated virtual-control augmentation (lines 486–505,
  643–652): `nipmPhiDiag`, `nipmPhiSub`, `nipmPhiSup`, `nipmSolveProjectedNormal`,
  `nipmPredictorStep`, `nipmCorrectorStep`, `nipmIter`, `nipmLoopStep`, `nipmRun`,
  `isNIPMInteriorFeas_nipmRun`, `nipmIter_single_cholesky_exact`,
  `nipmIter_single_cholesky_exact_of_projectedPosDef`, `exists_underactuated_nipmRun`.

## Formalization Notes

Algorithm 1 (lines 641–642, 658) tests $\Vert N^\top r_1 \Vert < \epsilon$ with predictor $F$
as a stopping condition without evaluating $\lambda_e$. As demonstrated by the counterexamples in
`NullSpaceIPM.lean`, this test admits strictly non-KKT false positives and fails to vanish along
active-constraint KKT limits. Both `IsPaperPredResidualSmall` (the printed test) and
`IsSharpNullSpaceKKTSmall` (the sharp $\lambda_e$-free KKT convergence test, equivalent to
`∃ lamE, IsKKTZero ... 0` at $\epsilon = 0$) are formalized here.
-/

public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2109_03338

/-! ### 1. Offline Precomputed Operators and `lamE`-Free Projected Residuals -/

section OfflineOperators

variable {T nx nu mi : ℕ}

/-- Offline precomputed projected inequality matrix `A_i * N` for an MPC problem `P` and
null-space coupling matrix `C`. -/
noncomputable def nipmProjIneqMat (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) : Matrix (MPCIneqIdx T mi) (Fin T × Fin nu) ℝ :=
  mpcIneqMat P * sparseNullBasis (T := T) P.bUe C

/-- Definitional unfolding of `nipmProjIneqMat`. -/
theorem nipmProjIneqMat_def (P : MPCProblem T nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ) :
    nipmProjIneqMat P C = mpcIneqMat P * sparseNullBasis (T := T) P.bUe C := by rfl

/-- Offline precomputed projected QP Hessian `Nᵀ * (2 • mpcHessian P) * N` matching the
standard QP convention `(1 / 2) * yᵀ H y + gᵀ y = yᵀ H_MPC y + gᵀ y`. -/
noncomputable def nipmProjHessian (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) : Matrix (Fin T × Fin nu) (Fin T × Fin nu) ℝ :=
  (sparseNullBasis (T := T) P.bUe C)ᵀ * ((2 : ℝ) • mpcHessian P) *
    sparseNullBasis (T := T) P.bUe C

/-- Definitional unfolding of `nipmProjHessian`. -/
theorem nipmProjHessian_def (P : MPCProblem T nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ) :
    nipmProjHessian P C =
      (sparseNullBasis (T := T) P.bUe C)ᵀ * ((2 : ℝ) • mpcHessian P) *
        sparseNullBasis (T := T) P.bUe C := by rfl

/-- Exact scaling bridge showing that `mpcObjStacked P x0 y` equals the standard-form QP
objective `(1 / 2) * (y ⬝ᵥ (((2 : ℝ) • mpcHessian P) *ᵥ y)) + mpcGrad P x0 ⬝ᵥ y`. -/
theorem mpcObjStacked_eq_half_two_smul (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (y : MPCVarIdx T nu nx → ℝ) :
    mpcObjStacked P x0 y =
      (1 / 2 : ℝ) * (y ⬝ᵥ (((2 : ℝ) • mpcHessian P) *ᵥ y)) + mpcGrad P x0 ⬝ᵥ y := by
  rw [mpcObjStacked_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- Equality-multiplier-free projected right-hand side
`Nᵀ *ᵥ (-(2 • mpcHessian P *ᵥ y) - mpcGrad P x0 + (mpcIneqMat P)ᵀ *ᵥ F)`. -/
noncomputable def nipmProjR1FromF (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ)
    (y : MPCVarIdx T nu nx → ℝ) (F : MPCIneqIdx T mi → ℝ) : Fin T × Fin nu → ℝ :=
  (sparseNullBasis (T := T) P.bUe C)ᵀ *ᵥ
    (-(((2 : ℝ) • mpcHessian P) *ᵥ y) - mpcGrad P x0 + (mpcIneqMat P)ᵀ *ᵥ F)

/-- Definitional unfolding of `nipmProjR1FromF`. -/
theorem nipmProjR1FromF_def (P : MPCProblem T nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (x0 : Fin nx → ℝ) (y : MPCVarIdx T nu nx → ℝ) (F : MPCIneqIdx T mi → ℝ) :
    nipmProjR1FromF P C x0 y F =
      (sparseNullBasis (T := T) P.bUe C)ᵀ *ᵥ
        (-(((2 : ℝ) • mpcHessian P) *ᵥ y) - mpcGrad P x0 + (mpcIneqMat P)ᵀ *ᵥ F) := by rfl

/-- Equivalence with the precomputed projected inequality operator `nipmProjIneqMat`:
`Nᵀ *ᵥ (A_iᵀ *ᵥ F) = (nipmProjIneqMat P C)ᵀ *ᵥ F`. -/
theorem nipmProjR1FromF_eq_precomputed (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ)
    (y : MPCVarIdx T nu nx → ℝ) (F : MPCIneqIdx T mi → ℝ) :
    nipmProjR1FromF P C x0 y F =
      (sparseNullBasis (T := T) P.bUe C)ᵀ *ᵥ
          (-(((2 : ℝ) • mpcHessian P) *ᵥ y) - mpcGrad P x0) +
        (nipmProjIneqMat P C)ᵀ *ᵥ F := by
  rw [nipmProjR1FromF_def, nipmProjIneqMat_def, Matrix.mulVec_add, Matrix.transpose_mul,
    Matrix.mulVec_mulVec]

/-- Whenever `P.bUe * C + P.aXe * P.bUe = 0`, the `lamE`-free projected right-hand side
`nipmProjR1FromF P C x0 y F` coincides with `Nᵀ *ᵥ rhsR1FromF ... lamE F` for every
equality multiplier vector `lamE`. -/
theorem nipmProjR1FromF_eq_rhsR1FromF (P : MPCProblem T nx nu mi)
    {C : Matrix (Fin nu) (Fin nu) ℝ} (hC : P.bUe * C + P.aXe * P.bUe = 0)
    (x0 : Fin nx → ℝ) (y : MPCVarIdx T nu nx → ℝ) (lamE : Fin T × Fin nx → ℝ)
    (F : MPCIneqIdx T mi → ℝ) :
    (sparseNullBasis (T := T) P.bUe C)ᵀ *ᵥ
        rhsR1FromF ((2 : ℝ) • mpcHessian P) (mpcGrad P x0) (mpcEqMat P) (mpcIneqMat P)
          y lamE F =
      nipmProjR1FromF P C x0 y F := by
  have hAN : mpcEqMat P * sparseNullBasis (T := T) P.bUe C = 0 :=
    mpcEqMat_mul_sparseNullBasis_eq_zero_of_coupling P hC
  rw [nullSpace_rhsR1FromF_eq hAN, nipmProjR1FromF_def]

end OfflineOperators

/-! ### 2. Solver State, Sparse-QR Initialization, and Convergence Tests -/

section StateInitConvergence

/-- Primal–dual iterate of the null-space interior-point MPC solver, storing only `(y, wI, lamI)`
without evaluating or maintaining the equality multipliers `lamE`. -/
@[ext]
structure NIPMState (T nu nx mi : ℕ) where
  /-- Stacked primal iterate `y = [u(0), x(1), ..., u(T - 1), x(T)]`. -/
  y : MPCVarIdx T nu nx → ℝ
  /-- Strictly positive inequality slack vector `wI`. -/
  wI : MPCIneqIdx T mi → ℝ
  /-- Strictly positive inequality multiplier vector `lamI`. -/
  lamI : MPCIneqIdx T mi → ℝ

variable {T nx nu mi : ℕ}

/-- Interior feasibility invariant for an `NIPMState`: exact linear dynamics feasibility
`mpcEqMat P *ᵥ s.y = mpcEqVec P x0` and strict positivity `0 < s.wI j ∧ 0 < s.lamI j` for every
inequality constraint `j`. -/
def IsNIPMInteriorFeas (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (s : NIPMState T nu nx mi) : Prop :=
  mpcEqMat P *ᵥ s.y = mpcEqVec P x0 ∧ ∀ j, 0 < s.wI j ∧ 0 < s.lamI j

/-- Definitional unfolding of `IsNIPMInteriorFeas`. -/
theorem isNIPMInteriorFeas_def (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (s : NIPMState T nu nx mi) :
    IsNIPMInteriorFeas P x0 s =
      (mpcEqMat P *ᵥ s.y = mpcEqVec P x0 ∧ ∀ j, 0 < s.wI j ∧ 0 < s.lamI j) := by rfl

@[simp, grind =]
theorem isNIPMInteriorFeas_iff {P : MPCProblem T nx nu mi} {x0 : Fin nx → ℝ}
    {s : NIPMState T nu nx mi} :
    IsNIPMInteriorFeas P x0 s ↔
      mpcEqMat P *ᵥ s.y = mpcEqVec P x0 ∧ ∀ j, 0 < s.wI j ∧ 0 < s.lamI j := Iff.rfl

/-- An interior-feasible state has zero equality KKT residual `kktK2`. -/
theorem IsNIPMInteriorFeas.kktK2_eq_zero {P : MPCProblem T nx nu mi} {x0 : Fin nx → ℝ}
    {s : NIPMState T nu nx mi} (h : IsNIPMInteriorFeas P x0 s) :
    kktK2 (mpcEqMat P) (mpcEqVec P x0) s.y = 0 :=
  kktK2_eq_zero_iff.mpr h.1

/-- An interior-feasible state has zero augmented equality right-hand side `rhsR2`. -/
theorem IsNIPMInteriorFeas.rhsR2_eq_zero {P : MPCProblem T nx nu mi} {x0 : Fin nx → ℝ}
    {s : NIPMState T nu nx mi} (h : IsNIPMInteriorFeas P x0 s) :
    rhsR2 (mpcEqMat P) (mpcEqVec P x0) s.y = 0 :=
  rhsR2_eq_zero_iff.mpr h.1

/-- An interior-feasible state satisfies `IsInequalityFeas s.lamI s.wI`. -/
theorem IsNIPMInteriorFeas.isInequalityFeas {P : MPCProblem T nx nu mi} {x0 : Fin nx → ℝ}
    {s : NIPMState T nu nx mi} (h : IsNIPMInteriorFeas P x0 s) :
    IsInequalityFeas s.lamI s.wI :=
  isInequalityFeas_iff.mpr ⟨fun j ↦ (h.2 j).1.le, fun j ↦ (h.2 j).2.le⟩

/-- An interior-feasible state has strictly positive slacks and nonnegative multipliers. -/
theorem IsNIPMInteriorFeas.pos_nonneg {P : MPCProblem T nx nu mi} {x0 : Fin nx → ℝ}
    {s : NIPMState T nu nx mi} (h : IsNIPMInteriorFeas P x0 s) (j : MPCIneqIdx T mi) :
    0 < s.wI j ∧ 0 ≤ s.lamI j :=
  ⟨(h.2 j).1, (h.2 j).2.le⟩

/-- Initial solver state computed from a sparse QR factorization `(e, Q, R)` of `mpcEqMat P`
together with initial slack and multiplier vectors `wI0`, `lamI0`. -/
noncomputable def nipmInitState (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ)
    (wI0 lamI0 : MPCIneqIdx T mi → ℝ) : NIPMState T nu nx mi where
  y := sparseQRFeasPoint e Q R (mpcEqVec P x0)
  wI := wI0
  lamI := lamI0

/-- Definitional unfolding of `nipmInitState`. -/
theorem nipmInitState_def (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ)
    (wI0 lamI0 : MPCIneqIdx T mi → ℝ) :
    nipmInitState P x0 e Q R wI0 lamI0 =
      ⟨sparseQRFeasPoint e Q R (mpcEqVec P x0), wI0, lamI0⟩ := by rfl

@[simp, grind =]
theorem nipmInitState_y (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ)
    (wI0 lamI0 : MPCIneqIdx T mi → ℝ) :
    (nipmInitState P x0 e Q R wI0 lamI0).y = sparseQRFeasPoint e Q R (mpcEqVec P x0) := by rfl

@[simp, grind =]
theorem nipmInitState_wI (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ)
    (wI0 lamI0 : MPCIneqIdx T mi → ℝ) :
    (nipmInitState P x0 e Q R wI0 lamI0).wI = wI0 := by rfl

@[simp, grind =]
theorem nipmInitState_lamI (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ)
    (wI0 lamI0 : MPCIneqIdx T mi → ℝ) :
    (nipmInitState P x0 e Q R wI0 lamI0).lamI = lamI0 := by rfl

/-- Whenever `(e, Q, R)` is a sparse QR factorization of `eqMatLeftBlock P e` and `wI0, lamI0 > 0`,
`nipmInitState` satisfies `IsNIPMInteriorFeas P x0`. -/
theorem isNIPMInteriorFeas_nipmInitState (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    {e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx}
    {Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ}
    (hLeft : eqMatLeftBlock P e = Q * R) (hQ : Q ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ)
    (hR : IsUnit R) {wI0 lamI0 : MPCIneqIdx T mi → ℝ}
    (hpos : ∀ j, 0 < wI0 j ∧ 0 < lamI0 j) :
    IsNIPMInteriorFeas P x0 (nipmInitState P x0 e Q R wI0 lamI0) :=
  ⟨mpcEqMat_mulVec_sparseQRFeasPoint_eqVec P hLeft hQ hR x0, hpos⟩

/-- Unified sparse-QR initialization theorem: for any square-control MPC problem with invertible
`P.bUe` and `P.aXe`, the threshold-selected sparse QR factorization produces an interior-feasible
initial state `nipmInitState`. -/
theorem exists_sparseQR_nipmInitState (P : MPCProblem T nx nx mi) (x0 : Fin nx → ℝ)
    (hb : IsUnit P.bUe) (ha : IsUnit P.aXe)
    {wI0 lamI0 : MPCIneqIdx T mi → ℝ} (hpos : ∀ j, 0 < wI0 j ∧ 0 < lamI0 j) :
    ∃ (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nx nx)
      (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ),
      eqMatLeftBlock P e = Q * R ∧ Q ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ ∧ IsUnit R ∧
      IsNIPMInteriorFeas P x0 (nipmInitState P x0 e Q R wI0 lamI0) := by
  obtain ⟨_, rUe, _, rXe, _, _, _, _, _, _, _, _, Q, R, hQ, _, _, _, hR, hLeft, _, _⟩ :=
    exists_sparseQR_selected P hb ha
  exact ⟨selectSparseQRPerm T nx rUe rXe, Q, R, hLeft, hQ, hR,
    isNIPMInteriorFeas_nipmInitState P x0 hLeft hQ hR hpos⟩

/-- Projected predictor-residual stopping test `‖Nᵀ r_1(F_pred)‖ < ε` without evaluating `lamE`.
-/
noncomputable def IsPaperPredResidualSmall (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (ε : ℝ)
    (s : NIPMState T nu nx mi) : Prop :=
  Optimization.InteriorPoint.vecNorm
    (nipmProjR1FromF P C x0 s.y (predictorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI)) < ε

/-- Definitional unfolding of `IsPaperPredResidualSmall`. -/
theorem isPaperPredResidualSmall_def (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (ε : ℝ)
    (s : NIPMState T nu nx mi) :
    IsPaperPredResidualSmall P C x0 ε s =
      (Optimization.InteriorPoint.vecNorm
        (nipmProjR1FromF P C x0 s.y
          (predictorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI)) < ε) := by rfl

@[simp, grind =]
theorem isPaperPredResidualSmall_iff {P : MPCProblem T nx nu mi}
    {C : Matrix (Fin nu) (Fin nu) ℝ} {x0 : Fin nx → ℝ} {ε : ℝ}
    {s : NIPMState T nu nx mi} :
    IsPaperPredResidualSmall P C x0 ε s ↔
      Optimization.InteriorPoint.vecNorm
        (nipmProjR1FromF P C x0 s.y
          (predictorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI)) < ε := Iff.rfl

/-- Sharp equality-multiplier-free KKT convergence test checking projected stationarity
`‖Nᵀ (H y + g - A_iᵀ λ_i)‖ ≤ ε`, slack consistency `‖k_3‖ ≤ ε`, and complementarity
`‖k_4(0)‖ ≤ ε`. -/
noncomputable def IsSharpNullSpaceKKTSmall (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (ε : ℝ)
    (s : NIPMState T nu nx mi) : Prop :=
  Optimization.InteriorPoint.vecNorm
      ((sparseNullBasis (T := T) P.bUe C)ᵀ *ᵥ
        (((2 : ℝ) • mpcHessian P) *ᵥ s.y + mpcGrad P x0 - (mpcIneqMat P)ᵀ *ᵥ s.lamI)) ≤ ε ∧
    Optimization.InteriorPoint.vecNorm
      (kktK3 (mpcIneqMat P) (mpcIneqVec P x0) s.y s.wI) ≤ ε ∧
    Optimization.InteriorPoint.vecNorm (kktK4 s.lamI s.wI 0) ≤ ε

/-- Definitional unfolding of `IsSharpNullSpaceKKTSmall`. -/
theorem isSharpNullSpaceKKTSmall_def (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (ε : ℝ)
    (s : NIPMState T nu nx mi) :
    IsSharpNullSpaceKKTSmall P C x0 ε s =
      (Optimization.InteriorPoint.vecNorm
          ((sparseNullBasis (T := T) P.bUe C)ᵀ *ᵥ
            (((2 : ℝ) • mpcHessian P) *ᵥ s.y + mpcGrad P x0 - (mpcIneqMat P)ᵀ *ᵥ s.lamI)) ≤ ε ∧
        Optimization.InteriorPoint.vecNorm
          (kktK3 (mpcIneqMat P) (mpcIneqVec P x0) s.y s.wI) ≤ ε ∧
        Optimization.InteriorPoint.vecNorm (kktK4 s.lamI s.wI 0) ≤ ε) := by rfl

@[simp, grind =]
theorem isSharpNullSpaceKKTSmall_iff {P : MPCProblem T nx nu mi}
    {C : Matrix (Fin nu) (Fin nu) ℝ} {x0 : Fin nx → ℝ} {ε : ℝ}
    {s : NIPMState T nu nx mi} :
    IsSharpNullSpaceKKTSmall P C x0 ε s ↔
      Optimization.InteriorPoint.vecNorm
          ((sparseNullBasis (T := T) P.bUe C)ᵀ *ᵥ
            (((2 : ℝ) • mpcHessian P) *ᵥ s.y + mpcGrad P x0 - (mpcIneqMat P)ᵀ *ᵥ s.lamI)) ≤ ε ∧
        Optimization.InteriorPoint.vecNorm
          (kktK3 (mpcIneqMat P) (mpcIneqVec P x0) s.y s.wI) ≤ ε ∧
        Optimization.InteriorPoint.vecNorm (kktK4 s.lamI s.wI 0) ≤ ε := Iff.rfl

private lemma vecNorm_le_zero_iff {ι : Type*} [Fintype ι] {v : ι → ℝ} :
    Optimization.InteriorPoint.vecNorm v ≤ 0 ↔ v = 0 := by
  rw [← Optimization.InteriorPoint.vecNorm_eq_zero_iff]
  exact ⟨fun h ↦ le_antisymm h (Optimization.InteriorPoint.vecNorm_nonneg v), fun h ↦ h.le⟩

/-- **Exact KKT characterization of `IsSharpNullSpaceKKTSmall` at tolerance `ε = 0`**:
when `mpcEqMat P *ᵥ s.y = mpcEqVec P x0` and `P.bUe * bRinv = 1` with
`C = nullSpaceCoupling P.aXe P.bUe bRinv`, `IsSharpNullSpaceKKTSmall P C x0 0 s` holds if and
only if there exists an equality multiplier `lamE` making `(s.y, lamE, s.lamI, s.wI)` an exact
KKT solution (`IsKKTZero ... 0`). -/
theorem isSharpNullSpaceKKTSmall_zero_iff_exists_isKKTZero (P : MPCProblem T nx nu mi)
    {bRinv : Matrix (Fin nu) (Fin nx) ℝ} (hb : P.bUe * bRinv = 1)
    (x0 : Fin nx → ℝ) {s : NIPMState T nu nx mi}
    (heq : mpcEqMat P *ᵥ s.y = mpcEqVec P x0) :
    IsSharpNullSpaceKKTSmall P (nullSpaceCoupling P.aXe P.bUe bRinv) x0 0 s ↔
      ∃ lamE : Fin T × Fin nx → ℝ,
        IsKKTZero ((2 : ℝ) • mpcHessian P) (mpcGrad P x0)
          (mpcEqMat P) (mpcEqVec P x0) (mpcIneqMat P) (mpcIneqVec P x0)
          s.y lamE s.lamI s.wI 0 := by
  have hRange := ker_mpcEqMat_eq_range_sparseNullBasis P hb
  have hk2 : kktK2 (mpcEqMat P) (mpcEqVec P x0) s.y = 0 := kktK2_eq_zero_iff.mpr heq
  rw [isSharpNullSpaceKKTSmall_iff, vecNorm_le_zero_iff, vecNorm_le_zero_iff, vecNorm_le_zero_iff,
    kktK4_eq_zero_iff, exists_lamE_isKKTZero_iff_nullSpace_kkt hRange]
  simp only [hk2, true_and]

end StateInitConvergence

/-! ### 3. Single-Cholesky Mehrotra Predictor–Corrector Iteration and Loop -/

section PredictorCorrectorAndLoop

variable {m nx nu mi : ℕ}

/-- Diagonal block `Y_{k,k}` of the projected barrier matrix
`Nᵀ * phiMatrix (2 • mpcHessian P) (mpcIneqMat P) wI lamI * N` at stage `k : Fin (m + 1)`. -/
noncomputable def nipmPhiDiag (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (wI lamI : MPCIneqIdx (m + 1) mi → ℝ)
    (k : Fin (m + 1)) : Matrix (Fin nu) (Fin nu) ℝ :=
  (2 : ℝ) • mpcProjectedHessianDiag P C k + mpcProjectedIneqDiag P C wI lamI k

/-- Definitional unfolding of `nipmPhiDiag` as a stage-indexed family. -/
theorem nipmPhiDiag_def (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) :
    nipmPhiDiag P C wI lamI = fun k ↦
      (2 : ℝ) • mpcProjectedHessianDiag P C k + mpcProjectedIneqDiag P C wI lamI k := by rfl

/-- Pointwise evaluation of `nipmPhiDiag`. -/
@[simp]
theorem nipmPhiDiag_apply (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) (k : Fin (m + 1)) :
    nipmPhiDiag P C wI lamI k =
      (2 : ℝ) • mpcProjectedHessianDiag P C k + mpcProjectedIneqDiag P C wI lamI k := by rfl

/-- Subdiagonal block `Y_{k+1,k}` of the projected barrier matrix at stage `k : Fin m`. -/
noncomputable def nipmPhiSub (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (wI lamI : MPCIneqIdx (m + 1) mi → ℝ)
    (k : Fin m) : Matrix (Fin nu) (Fin nu) ℝ :=
  (2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C wI lamI k

/-- Definitional unfolding of `nipmPhiSub` as a stage-indexed family. -/
theorem nipmPhiSub_def (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) :
    nipmPhiSub P C wI lamI = fun k ↦
      (2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C wI lamI k := by rfl

/-- Pointwise evaluation of `nipmPhiSub`. -/
@[simp]
theorem nipmPhiSub_apply (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) (k : Fin m) :
    nipmPhiSub P C wI lamI k =
      (2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C wI lamI k := by rfl

/-- Superdiagonal block `Y_{k,k+1} = (nipmPhiSub P C wI lamI k)ᵀ` of the symmetric projected
barrier matrix at stage `k : Fin m`. -/
noncomputable def nipmPhiSup (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (wI lamI : MPCIneqIdx (m + 1) mi → ℝ)
    (k : Fin m) : Matrix (Fin nu) (Fin nu) ℝ :=
  (nipmPhiSub P C wI lamI k)ᵀ

/-- Definitional unfolding of `nipmPhiSup` as a stage-indexed family. -/
theorem nipmPhiSup_def (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) :
    nipmPhiSup P C wI lamI = fun k ↦ (nipmPhiSub P C wI lamI k)ᵀ := by rfl

/-- Pointwise evaluation of `nipmPhiSup`. -/
@[simp]
theorem nipmPhiSup_apply (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) (k : Fin m) :
    nipmPhiSup P C wI lamI k = (nipmPhiSub P C wI lamI k)ᵀ := by rfl

/-- Solve the block-tridiagonal projected normal system `(Nᵀ Φ N) dZ = rhsZ` using
`Matrix.blockTridiagSolve` on the single factorization components `(YDiag, YSub, YSup)`. -/
noncomputable def nipmSolveProjectedNormal (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (wI lamI : MPCIneqIdx (m + 1) mi → ℝ)
    (rhsZ : Fin (m + 1) × Fin nu → ℝ) : Fin (m + 1) × Fin nu → ℝ :=
  Matrix.blockTridiagSolve
      (nipmPhiDiag P C wI lamI) (nipmPhiSub P C wI lamI) (nipmPhiSup P C wI lamI)
      (rhsZ ∘ (horizonBlockEquiv m nu).symm) ∘
    horizonBlockEquiv m nu

/-- Definitional unfolding of `nipmSolveProjectedNormal`. -/
theorem nipmSolveProjectedNormal_def (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (wI lamI : MPCIneqIdx (m + 1) mi → ℝ)
    (rhsZ : Fin (m + 1) × Fin nu → ℝ) :
    nipmSolveProjectedNormal P C wI lamI rhsZ =
      Matrix.blockTridiagSolve
          (nipmPhiDiag P C wI lamI) (nipmPhiSub P C wI lamI) (nipmPhiSup P C wI lamI)
          (rhsZ ∘ (horizonBlockEquiv m nu).symm) ∘
        horizonBlockEquiv m nu := by rfl

/-- Explicit slack-step recovery `dWI = A_i *ᵥ dX - kktK3 A_i b_i y wI` from the projected
primal direction `dX`. -/
noncomputable def nipmRecoverWI {T : ℕ} (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (y : MPCVarIdx T nu nx → ℝ) (wI : MPCIneqIdx T mi → ℝ)
    (dX : MPCVarIdx T nu nx → ℝ) : MPCIneqIdx T mi → ℝ :=
  mpcIneqMat P *ᵥ dX - kktK3 (mpcIneqMat P) (mpcIneqVec P x0) y wI

/-- Definitional unfolding of `nipmRecoverWI`. -/
theorem nipmRecoverWI_def {T : ℕ} (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (y : MPCVarIdx T nu nx → ℝ) (wI : MPCIneqIdx T mi → ℝ)
    (dX : MPCVarIdx T nu nx → ℝ) :
    nipmRecoverWI P x0 y wI dX =
      mpcIneqMat P *ᵥ dX - kktK3 (mpcIneqMat P) (mpcIneqVec P x0) y wI := by rfl

/-- Explicit inequality-multiplier step recovery
`dLamI j = (lamI j * (kktK3 A_i b_i y wI j - (A_i *ᵥ dX) j) - k4rhs j) / wI j`. -/
noncomputable def nipmRecoverLamI {T : ℕ} (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (y : MPCVarIdx T nu nx → ℝ) (lamI wI k4rhs : MPCIneqIdx T mi → ℝ)
    (dX : MPCVarIdx T nu nx → ℝ) : MPCIneqIdx T mi → ℝ :=
  fun j ↦
    (lamI j * (kktK3 (mpcIneqMat P) (mpcIneqVec P x0) y wI j - (mpcIneqMat P *ᵥ dX) j) -
      k4rhs j) / wI j

/-- Definitional unfolding of `nipmRecoverLamI`. -/
theorem nipmRecoverLamI_def {T : ℕ} (P : MPCProblem T nx nu mi) (x0 : Fin nx → ℝ)
    (y : MPCVarIdx T nu nx → ℝ) (lamI wI k4rhs : MPCIneqIdx T mi → ℝ)
    (dX : MPCVarIdx T nu nx → ℝ) :
    nipmRecoverLamI P x0 y lamI wI k4rhs dX =
      fun j ↦
        (lamI j * (kktK3 (mpcIneqMat P) (mpcIneqVec P x0) y wI j - (mpcIneqMat P *ᵥ dX) j) -
          k4rhs j) / wI j := by rfl

/-- Direction bundle `(dZ, dX, dWI, dLamI, α)` produced by a predictor or corrector solve. -/
@[ext]
structure NIPMStepDir (T nu nx mi : ℕ) where
  /-- Null-space step `Δz`. -/
  dZ : Fin T × Fin nu → ℝ
  /-- Projected primal step `Δx = N *ᵥ Δz`. -/
  dX : MPCVarIdx T nu nx → ℝ
  /-- Recovered slack step `Δw_i`. -/
  dWI : MPCIneqIdx T mi → ℝ
  /-- Recovered inequality multiplier step `Δλ_i`. -/
  dLamI : MPCIneqIdx T mi → ℝ
  /-- Fraction-to-the-boundary line-search step size `α`. -/
  stepSize : ℝ

/-- Mehrotra affine-scaling predictor step solving `(Nᵀ Φ N) dZ = Nᵀ r_1` with `predictorF`,
projecting `dX = N *ᵥ dZ`, recovering `(dWI, dLamI)`, and computing the line-search step size
`α_aff = nipmStepSize τ s.wI dWI s.lamI dLamI`. -/
noncomputable def nipmPredictorStep (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (τ : ℝ)
    (s : NIPMState (m + 1) nu nx mi) : NIPMStepDir (m + 1) nu nx mi :=
  let F_pred := predictorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI
  let rhsZ := nipmProjR1FromF P C x0 s.y F_pred
  let dZ := nipmSolveProjectedNormal P C s.wI s.lamI rhsZ
  let dX := sparseNullBasis (T := m + 1) P.bUe C *ᵥ dZ
  let dWI := nipmRecoverWI P x0 s.y s.wI dX
  let dLamI := nipmRecoverLamI P x0 s.y s.lamI s.wI (fun j ↦ s.lamI j * s.wI j) dX
  let α := nipmStepSize τ s.wI dWI s.lamI dLamI
  ⟨dZ, dX, dWI, dLamI, α⟩

/-- Definitional unfolding of `nipmPredictorStep`. -/
theorem nipmPredictorStep_def (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (τ : ℝ)
    (s : NIPMState (m + 1) nu nx mi) :
    nipmPredictorStep P C x0 τ s =
      let F_pred := predictorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI
      let rhsZ := nipmProjR1FromF P C x0 s.y F_pred
      let dZ := nipmSolveProjectedNormal P C s.wI s.lamI rhsZ
      let dX := sparseNullBasis (T := m + 1) P.bUe C *ᵥ dZ
      let dWI := nipmRecoverWI P x0 s.y s.wI dX
      let dLamI := nipmRecoverLamI P x0 s.y s.lamI s.wI (fun j ↦ s.lamI j * s.wI j) dX
      let α := nipmStepSize τ s.wI dWI s.lamI dLamI
      ⟨dZ, dX, dWI, dLamI, α⟩ := by rfl

/-- Mehrotra corrector step reusing the same block-tridiagonal factorization components
`(nipmPhiDiag, nipmPhiSub, nipmPhiSup)` with `correctorF`, centering parameter `σ`, and barrier
duality measure `nipmDualityMeasure ((m + 1) * nu) s.lamI s.wI`. -/
noncomputable def nipmCorrectorStep (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (σ τ : ℝ)
    (s : NIPMState (m + 1) nu nx mi) (pred : NIPMStepDir (m + 1) nu nx mi) :
    NIPMStepDir (m + 1) nu nx mi :=
  let sigMu := σ * nipmDualityMeasure ((m + 1) * nu) s.lamI s.wI
  let F_corr := correctorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI
    pred.dLamI pred.dWI sigMu
  let rhsZ := nipmProjR1FromF P C x0 s.y F_corr
  let dZ := nipmSolveProjectedNormal P C s.wI s.lamI rhsZ
  let dX := sparseNullBasis (T := m + 1) P.bUe C *ᵥ dZ
  let dWI := nipmRecoverWI P x0 s.y s.wI dX
  let dLamI := nipmRecoverLamI P x0 s.y s.lamI s.wI
    (fun j ↦ s.lamI j * s.wI j - sigMu + pred.dLamI j * pred.dWI j) dX
  let α := nipmStepSize τ s.wI dWI s.lamI dLamI
  ⟨dZ, dX, dWI, dLamI, α⟩

/-- Definitional unfolding of `nipmCorrectorStep`. -/
theorem nipmCorrectorStep_def (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (σ τ : ℝ)
    (s : NIPMState (m + 1) nu nx mi) (pred : NIPMStepDir (m + 1) nu nx mi) :
    nipmCorrectorStep P C x0 σ τ s pred =
      let sigMu := σ * nipmDualityMeasure ((m + 1) * nu) s.lamI s.wI
      let F_corr := correctorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI
        pred.dLamI pred.dWI sigMu
      let rhsZ := nipmProjR1FromF P C x0 s.y F_corr
      let dZ := nipmSolveProjectedNormal P C s.wI s.lamI rhsZ
      let dX := sparseNullBasis (T := m + 1) P.bUe C *ᵥ dZ
      let dWI := nipmRecoverWI P x0 s.y s.wI dX
      let dLamI := nipmRecoverLamI P x0 s.y s.lamI s.wI
        (fun j ↦ s.lamI j * s.wI j - sigMu + pred.dLamI j * pred.dWI j) dX
      let α := nipmStepSize τ s.wI dWI s.lamI dLamI
      ⟨dZ, dX, dWI, dLamI, α⟩ := by rfl

/-- Single Mehrotra predictor–corrector iteration updating
`(s.y + α_corr • dX_corr, s.wI + α_corr • dWI_corr, s.lamI + α_corr • dLamI_corr)`. -/
noncomputable def nipmIter (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (σ τ : ℝ)
    (s : NIPMState (m + 1) nu nx mi) : NIPMState (m + 1) nu nx mi :=
  let pred := nipmPredictorStep P C x0 τ s
  let corr := nipmCorrectorStep P C x0 σ τ s pred
  ⟨s.y + corr.stepSize • corr.dX, s.wI + corr.stepSize • corr.dWI,
    s.lamI + corr.stepSize • corr.dLamI⟩

/-- Definitional unfolding of `nipmIter`. -/
theorem nipmIter_def (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (x0 : Fin nx → ℝ) (σ τ : ℝ) (s : NIPMState (m + 1) nu nx mi) :
    nipmIter P C x0 σ τ s =
      let pred := nipmPredictorStep P C x0 τ s
      let corr := nipmCorrectorStep P C x0 σ τ s pred
      ⟨s.y + corr.stepSize • corr.dX, s.wI + corr.stepSize • corr.dWI,
        s.lamI + corr.stepSize • corr.dLamI⟩ := by rfl

/-- Guarded loop body parameterized by a stopping predicate `converged`: returns `s` unchanged
once `converged s` holds, and otherwise advances by `nipmIter P C x0 σ τ s`. -/
noncomputable def nipmLoopStep (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (σ τ : ℝ)
    (converged : NIPMState (m + 1) nu nx mi → Prop)
    (s : NIPMState (m + 1) nu nx mi) : NIPMState (m + 1) nu nx mi :=
  by classical exact if converged s then s else nipmIter P C x0 σ τ s

/-- Definitional unfolding of `nipmLoopStep`. -/
theorem nipmLoopStep_def (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (x0 : Fin nx → ℝ) (σ τ : ℝ) (converged : NIPMState (m + 1) nu nx mi → Prop)
    (s : NIPMState (m + 1) nu nx mi) :
    nipmLoopStep P C x0 σ τ converged s =
      by classical exact if converged s then s else nipmIter P C x0 σ τ s := by rfl

/-- When `converged s` holds, `nipmLoopStep` leaves `s` fixed. -/
theorem nipmLoopStep_of_converged (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (σ τ : ℝ)
    {converged : NIPMState (m + 1) nu nx mi → Prop} {s : NIPMState (m + 1) nu nx mi}
    (hc : converged s) :
    nipmLoopStep P C x0 σ τ converged s = s := by
  classical
  rw [nipmLoopStep_def, ite_eq_left_iff]
  exact fun h ↦ absurd hc h

/-- When `¬ converged s` holds, `nipmLoopStep` executes `nipmIter`. -/
theorem nipmLoopStep_of_not_converged (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (σ τ : ℝ)
    {converged : NIPMState (m + 1) nu nx mi → Prop} {s : NIPMState (m + 1) nu nx mi}
    (hnc : ¬ converged s) :
    nipmLoopStep P C x0 σ τ converged s = nipmIter P C x0 σ τ s := by
  classical
  rw [nipmLoopStep_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hnc

/-- Bounded `iMax`-iteration NIPM-MPC driver `(nipmLoopStep ...)^[iMax] s0`. -/
noncomputable def nipmRun (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (x0 : Fin nx → ℝ) (σ τ : ℝ)
    (converged : NIPMState (m + 1) nu nx mi → Prop) (iMax : ℕ)
    (s0 : NIPMState (m + 1) nu nx mi) : NIPMState (m + 1) nu nx mi :=
  (nipmLoopStep P C x0 σ τ converged)^[iMax] s0

/-- Definitional unfolding of `nipmRun`. -/
theorem nipmRun_def (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (x0 : Fin nx → ℝ) (σ τ : ℝ) (converged : NIPMState (m + 1) nu nx mi → Prop)
    (iMax : ℕ) (s0 : NIPMState (m + 1) nu nx mi) :
    nipmRun P C x0 σ τ converged iMax s0 =
      (nipmLoopStep P C x0 σ τ converged)^[iMax] s0 := by rfl

@[simp, grind =]
theorem nipmRun_zero (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (x0 : Fin nx → ℝ) (σ τ : ℝ) (converged : NIPMState (m + 1) nu nx mi → Prop)
    (s0 : NIPMState (m + 1) nu nx mi) :
    nipmRun P C x0 σ τ converged 0 s0 = s0 := by
  simp [nipmRun_def]

theorem nipmRun_succ (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (x0 : Fin nx → ℝ) (σ τ : ℝ) (converged : NIPMState (m + 1) nu nx mi → Prop)
    (iMax : ℕ) (s0 : NIPMState (m + 1) nu nx mi) :
    nipmRun P C x0 σ τ converged (iMax + 1) s0 =
      nipmLoopStep P C x0 σ τ converged (nipmRun P C x0 σ τ converged iMax s0) := by
  simp [nipmRun_def, Function.iterate_succ_apply']

/-- **Single-iteration invariant preservation**: for `0 ≤ τ < 1` and
`P.bUe * C + P.aXe * P.bUe = 0`, `nipmIter` preserves `IsNIPMInteriorFeas P x0` (exact equality
feasibility `A_e y = b_e`, `kktK2 = 0`, `rhsR2 = 0`, and strict interior positivity
`wI > 0, lamI > 0`). -/
theorem isNIPMInteriorFeas_nipmIter (P : MPCProblem (m + 1) nx nu mi)
    {C : Matrix (Fin nu) (Fin nu) ℝ} (hC : P.bUe * C + P.aXe * P.bUe = 0)
    (x0 : Fin nx → ℝ) (σ : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {s : NIPMState (m + 1) nu nx mi} (hs : IsNIPMInteriorFeas P x0 s) :
    IsNIPMInteriorFeas P x0 (nipmIter P C x0 σ τ s) := by
  have hAN : mpcEqMat P * sparseNullBasis (T := m + 1) P.bUe C = 0 :=
    mpcEqMat_mul_sparseNullBasis_eq_zero_of_coupling P hC
  rw [nipmIter_def, isNIPMInteriorFeas_iff]
  dsimp only
  set pred := nipmPredictorStep P C x0 τ s
  set corr := nipmCorrectorStep P C x0 σ τ s pred
  have hdX : corr.dX = sparseNullBasis (T := m + 1) P.bUe C *ᵥ corr.dZ := by
    simp [corr, nipmCorrectorStep_def]
  have hα : corr.stepSize = nipmStepSize τ s.wI corr.dWI s.lamI corr.dLamI := by
    simp [corr, nipmCorrectorStep_def]
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [hdX]
    exact eqFeasible_add_smul_nullSpace hs.1 hAN corr.stepSize corr.dZ
  · rw [hα]
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      nipmStepSize_preserves_pos hτ0 hτ1 corr.dWI corr.dLamI hs.2 j

/-- **Loop-step invariant preservation**: `nipmLoopStep` preserves `IsNIPMInteriorFeas P x0` for
any stopping predicate `converged` whenever `0 ≤ τ < 1` and `P.bUe * C + P.aXe * P.bUe = 0`. -/
theorem isNIPMInteriorFeas_nipmLoopStep (P : MPCProblem (m + 1) nx nu mi)
    {C : Matrix (Fin nu) (Fin nu) ℝ} (hC : P.bUe * C + P.aXe * P.bUe = 0)
    (x0 : Fin nx → ℝ) (σ : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (converged : NIPMState (m + 1) nu nx mi → Prop)
    {s : NIPMState (m + 1) nu nx mi} (hs : IsNIPMInteriorFeas P x0 s) :
    IsNIPMInteriorFeas P x0 (nipmLoopStep P C x0 σ τ converged s) := by
  by_cases hc : converged s
  · rw [nipmLoopStep_of_converged P C x0 σ τ hc]; exact hs
  · rw [nipmLoopStep_of_not_converged P C x0 σ τ hc]
    exact isNIPMInteriorFeas_nipmIter P hC x0 σ hτ0 hτ1 hs

/-- **Multi-iteration invariant preservation**: for every iteration bound `iMax : ℕ`, `nipmRun`
preserves `IsNIPMInteriorFeas P x0` (hence `kktK2 = 0`, `rhsR2 = 0`, and `IsInequalityFeas`). -/
theorem isNIPMInteriorFeas_nipmRun (P : MPCProblem (m + 1) nx nu mi)
    {C : Matrix (Fin nu) (Fin nu) ℝ} (hC : P.bUe * C + P.aXe * P.bUe = 0)
    (x0 : Fin nx → ℝ) (σ : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (converged : NIPMState (m + 1) nu nx mi → Prop) (iMax : ℕ)
    {s0 : NIPMState (m + 1) nu nx mi} (hs0 : IsNIPMInteriorFeas P x0 s0) :
    IsNIPMInteriorFeas P x0 (nipmRun P C x0 σ τ converged iMax s0) := by
  induction iMax with
  | zero => simpa using hs0
  | succ k ih =>
    rw [nipmRun_succ]
    exact isNIPMInteriorFeas_nipmLoopStep P hC x0 σ hτ0 hτ1 converged ih

/-- **Single-Cholesky normal-equation and full 4-block KKT exactness**: when `P.stageWeightBlock`
and `P.qTerm` are positive definite, `P.bUe * bRinv = 1` with
`C = nullSpaceCoupling P.aXe P.bUe bRinv`, `(e, Q, R)` is a sparse QR factorization of
`eqMatLeftBlock P e`, and `s` satisfies `IsNIPMInteriorFeas P x0 s`:
1. The projected barrier matrix `Nᵀ Φ N` (reindexed under `horizonBlockEquiv m nu`) has a single
   block lower-bidiagonal Cholesky factorization `Lchol * Lcholᵀ = (Nᵀ Φ N).reindex ...` with
   strictly positive lower-triangular diagonal blocks `Ldiag k`.
2. Both the predictor direction `pred = nipmPredictorStep P C x0 τ s` and the corrector direction
   `corr = nipmCorrectorStep P C x0 σ τ s pred` uniquely satisfy `IsProjectedNormalStep Φ N` (for
   every `lamE`).
3. Together with `sparseQRDualStep` for `dLamE`, both the predictor and corrector directions
   satisfy the 2-block augmented system `IsAugmentedStep` and the full 4-block linearized KKT
   system `IsLinearizedKKTStep` (for every `lamE`). -/
theorem nipmIter_single_cholesky_exact (P : MPCProblem (m + 1) nx nu mi)
    {bRinv : Matrix (Fin nu) (Fin nx) ℝ} (hb : P.bUe * bRinv = 1)
    (hW : P.stageWeightBlock.PosDef) (hQf : P.qTerm.PosDef)
    {e : (Fin (m + 1) × Fin nx) ⊕ (Fin (m + 1) × Fin nx) ≃ MPCVarIdx (m + 1) nu nx}
    {Q R : Matrix (Fin (m + 1) × Fin nx) (Fin (m + 1) × Fin nx) ℝ}
    (hLeft : eqMatLeftBlock P e = Q * R) (hQ : Q ∈ Matrix.unitaryGroup (Fin (m + 1) × Fin nx) ℝ)
    (hR : IsUnit R) (x0 : Fin nx → ℝ) (σ τ : ℝ)
    {s : NIPMState (m + 1) nu nx mi} (hs : IsNIPMInteriorFeas P x0 s) :
    let C := nullSpaceCoupling P.aXe P.bUe bRinv
    let N := sparseNullBasis (T := m + 1) P.bUe C
    let H := (2 : ℝ) • mpcHessian P
    let Φ := phiMatrix H (mpcIneqMat P) s.wI s.lamI
    let pred := nipmPredictorStep P C x0 τ s
    let corr := nipmCorrectorStep P C x0 σ τ s pred
    let sigMu := σ * nipmDualityMeasure ((m + 1) * nu) s.lamI s.wI
    (∃ (Ldiag : ∀ _ : Fin (m + 1), Matrix (Fin nu) (Fin nu) ℝ)
      (Loff : ∀ _ : Fin m, Matrix (Fin nu) (Fin nu) ℝ),
      (∀ k, (Ldiag k).IsLowerTriangular) ∧ (∀ k i, 0 < Ldiag k i i) ∧
      Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0) *
          (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0))ᵀ =
        (Nᵀ * Φ * N).reindex (horizonBlockEquiv m nu) (horizonBlockEquiv m nu)) ∧
    (∀ lamE : Fin (m + 1) × Fin nx → ℝ,
      let r1_pred := rhsR1FromF H (mpcGrad P x0) (mpcEqMat P) (mpcIneqMat P) s.y lamE
        (predictorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI)
      let dLamE_pred := sparseQRDualStep e Q R (Φ *ᵥ pred.dX - r1_pred)
      let r1_corr := rhsR1FromF H (mpcGrad P x0) (mpcEqMat P) (mpcIneqMat P) s.y lamE
        (correctorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI pred.dLamI pred.dWI sigMu)
      let dLamE_corr := sparseQRDualStep e Q R (Φ *ᵥ corr.dX - r1_corr)
      IsProjectedNormalStep Φ N r1_pred pred.dZ ∧
      (∀ dZ', IsProjectedNormalStep Φ N r1_pred dZ' → dZ' = pred.dZ) ∧
      IsAugmentedStep Φ (mpcEqMat P) r1_pred (rhsR2 (mpcEqMat P) (mpcEqVec P x0) s.y)
        pred.dX dLamE_pred ∧
      IsLinearizedKKTStep H (mpcGrad P x0) (mpcEqMat P) (mpcEqVec P x0)
        (mpcIneqMat P) (mpcIneqVec P x0) s.y lamE s.lamI s.wI (fun j ↦ s.lamI j * s.wI j)
        pred.dX dLamE_pred pred.dLamI pred.dWI ∧
      IsProjectedNormalStep Φ N r1_corr corr.dZ ∧
      (∀ dZ', IsProjectedNormalStep Φ N r1_corr dZ' → dZ' = corr.dZ) ∧
      IsAugmentedStep Φ (mpcEqMat P) r1_corr (rhsR2 (mpcEqMat P) (mpcEqVec P x0) s.y)
        corr.dX dLamE_corr ∧
      IsLinearizedKKTStep H (mpcGrad P x0) (mpcEqMat P) (mpcEqVec P x0)
        (mpcIneqMat P) (mpcIneqVec P x0) s.y lamE s.lamI s.wI
        (fun j ↦ s.lamI j * s.wI j - sigMu + pred.dLamI j * pred.dWI j)
        corr.dX dLamE_corr corr.dLamI corr.dWI) := by
  intro C N H Φ pred corr sigMu
  have hC : P.bUe * C + P.aXe * P.bUe = 0 := by
    rw [show C = -(bRinv * P.aXe * P.bUe) from nullSpaceCoupling_def P.aXe P.bUe bRinv,
      Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.one_mul, neg_add_cancel]
  have hRange : LinearMap.range N.mulVecLin = LinearMap.ker (mpcEqMat P).mulVecLin :=
    ker_mpcEqMat_eq_range_sparseNullBasis P hb
  have hwne : ∀ j, s.wI j ≠ 0 := fun j ↦ (hs.2 j).1.ne'
  obtain ⟨Ldiag, Loff, htri, hpos, _, _, hfac, hsolve⟩ :=
    exists_projectedMPCPhi_two_smul_blockCholesky C hW hQf hs.pos_nonneg
  refine ⟨⟨Ldiag, Loff, htri, hpos, hfac⟩, fun lamE ↦ ?_⟩
  intro r1_pred dLamE_pred r1_corr dLamE_corr
  have hproj_pred : Nᵀ *ᵥ r1_pred =
      nipmProjR1FromF P C x0 s.y
        (predictorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI) :=
    nipmProjR1FromF_eq_rhsR1FromF P hC x0 s.y lamE _
  have hpred_dZ : pred.dZ =
      Matrix.blockTridiagSolve
          (fun k ↦ (2 : ℝ) • mpcProjectedHessianDiag P C k +
            mpcProjectedIneqDiag P C s.wI s.lamI k)
          (fun k ↦ (2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C s.wI s.lamI k)
          (fun k ↦ ((2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C s.wI s.lamI k)ᵀ)
          ((Nᵀ *ᵥ r1_pred) ∘ (horizonBlockEquiv m nu).symm) ∘
        horizonBlockEquiv m nu := by
    rw [hproj_pred]
    simp only [pred, nipmPredictorStep_def, nipmSolveProjectedNormal_def,
      nipmPhiDiag_def, nipmPhiSub_def, nipmPhiSup_def]
  have hp_pred : IsProjectedNormalStep Φ N r1_pred pred.dZ :=
    (hsolve r1_pred pred.dZ).mpr hpred_dZ
  have hp_pred_uniq : ∀ dZ', IsProjectedNormalStep Φ N r1_pred dZ' → dZ' = pred.dZ :=
    fun dZ' h' ↦ ((hsolve r1_pred dZ').mp h').trans hpred_dZ.symm
  have hpred_dX : pred.dX = N *ᵥ pred.dZ := by simp [pred, nipmPredictorStep_def, N]
  have hdual_pred : IsDualRecoveryStep Φ (mpcEqMat P) r1_pred pred.dX dLamE_pred := by
    rw [hpred_dX]
    exact isDualRecoveryStep_sparseQRDualStep_of_isProjectedNormalStep P hLeft hQ hR
      hRange hp_pred
  have haug_pred : IsAugmentedStep Φ (mpcEqMat P) r1_pred
      (rhsR2 (mpcEqMat P) (mpcEqVec P x0) s.y) pred.dX dLamE_pred := by
    rw [hs.rhsR2_eq_zero, isAugmentedStep_iff_isProjectedNormalStep hRange]
    exact ⟨pred.dZ, hpred_dX, hp_pred, hdual_pred⟩
  have hlin_pred : IsLinearizedKKTStep H (mpcGrad P x0) (mpcEqMat P) (mpcEqVec P x0)
      (mpcIneqMat P) (mpcIneqVec P x0) s.y lamE s.lamI s.wI (fun j ↦ s.lamI j * s.wI j)
      pred.dX dLamE_pred pred.dLamI pred.dWI := by
    rw [isLinearizedKKTStep_iff_isAugmentedStep hwne,
      rhsR1Raw_predictor_eq H (mpcGrad P x0) (mpcEqMat P) (mpcIneqMat P) (mpcIneqVec P x0)
        s.y lamE hwne]
    refine ⟨haug_pred, ?_, ?_⟩
    · simp [pred, nipmPredictorStep_def, nipmRecoverWI_def]
    · simp [pred, nipmPredictorStep_def, nipmRecoverLamI_def]
  have hproj_corr : Nᵀ *ᵥ r1_corr =
      nipmProjR1FromF P C x0 s.y
        (correctorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI pred.dLamI pred.dWI sigMu) :=
    nipmProjR1FromF_eq_rhsR1FromF P hC x0 s.y lamE _
  have hcorr_dZ : corr.dZ =
      Matrix.blockTridiagSolve
          (fun k ↦ (2 : ℝ) • mpcProjectedHessianDiag P C k +
            mpcProjectedIneqDiag P C s.wI s.lamI k)
          (fun k ↦ (2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C s.wI s.lamI k)
          (fun k ↦ ((2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C s.wI s.lamI k)ᵀ)
          ((Nᵀ *ᵥ r1_corr) ∘ (horizonBlockEquiv m nu).symm) ∘
        horizonBlockEquiv m nu := by
    rw [hproj_corr]
    simp only [corr, nipmCorrectorStep_def, nipmSolveProjectedNormal_def,
      nipmPhiDiag_def, nipmPhiSub_def, nipmPhiSup_def, sigMu]
  have hp_corr : IsProjectedNormalStep Φ N r1_corr corr.dZ :=
    (hsolve r1_corr corr.dZ).mpr hcorr_dZ
  have hp_corr_uniq : ∀ dZ', IsProjectedNormalStep Φ N r1_corr dZ' → dZ' = corr.dZ :=
    fun dZ' h' ↦ ((hsolve r1_corr dZ').mp h').trans hcorr_dZ.symm
  have hcorr_dX : corr.dX = N *ᵥ corr.dZ := by simp [corr, nipmCorrectorStep_def, N]
  have hdual_corr : IsDualRecoveryStep Φ (mpcEqMat P) r1_corr corr.dX dLamE_corr := by
    rw [hcorr_dX]
    exact isDualRecoveryStep_sparseQRDualStep_of_isProjectedNormalStep P hLeft hQ hR
      hRange hp_corr
  have haug_corr : IsAugmentedStep Φ (mpcEqMat P) r1_corr
      (rhsR2 (mpcEqMat P) (mpcEqVec P x0) s.y) corr.dX dLamE_corr := by
    rw [hs.rhsR2_eq_zero, isAugmentedStep_iff_isProjectedNormalStep hRange]
    exact ⟨corr.dZ, hcorr_dX, hp_corr, hdual_corr⟩
  have hlin_corr : IsLinearizedKKTStep H (mpcGrad P x0) (mpcEqMat P) (mpcEqVec P x0)
      (mpcIneqMat P) (mpcIneqVec P x0) s.y lamE s.lamI s.wI
      (fun j ↦ s.lamI j * s.wI j - sigMu + pred.dLamI j * pred.dWI j)
      corr.dX dLamE_corr corr.dLamI corr.dWI := by
    rw [isLinearizedKKTStep_iff_isAugmentedStep hwne,
      rhsR1Raw_corrector_eq H (mpcGrad P x0) (mpcEqMat P) (mpcIneqMat P) (mpcIneqVec P x0)
        s.y lamE pred.dLamI pred.dWI sigMu hwne]
    refine ⟨haug_corr, ?_, ?_⟩
    · simp [corr, nipmCorrectorStep_def, nipmRecoverWI_def]
    · simp [corr, nipmCorrectorStep_def, nipmRecoverLamI_def, sigMu]
  exact ⟨hp_pred, hp_pred_uniq, haug_pred, hlin_pred, hp_corr, hp_corr_uniq, haug_corr, hlin_corr⟩

end PredictorCorrectorAndLoop

/-! ### 4. Concrete Non-Degenerate Execution Witness on `sampleSparseMPCProblem` -/

section ConcreteWitness

private lemma sampleSparse_Q :
    sampleSparseMPCProblem.Q = Matrix.of ![![4, 1], ![1, 4]] := rfl

private lemma sampleSparse_S :
    sampleSparseMPCProblem.S = Matrix.of ![![1, 1], ![0, 1]] := rfl

private lemma sampleSparse_U :
    sampleSparseMPCProblem.U = Matrix.of ![![3, 1], ![1, 4]] := rfl

private lemma sampleSparse_qTerm :
    sampleSparseMPCProblem.qTerm = Matrix.of ![![3, 1], ![1, 3]] := rfl

private lemma posDef_sampleSparseStageWeightBlock_alg :
    sampleSparseMPCProblem.stageWeightBlock.PosDef := by
  have hsymm : sampleSparseMPCProblem.stageWeightBlock.IsHermitian := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [MPCProblem.stageWeightBlock_apply_inl_inl,
        MPCProblem.stageWeightBlock_apply_inl_inr,
        MPCProblem.stageWeightBlock_apply_inr_inl,
        MPCProblem.stageWeightBlock_apply_inr_inr,
        sampleSparse_Q, sampleSparse_S, sampleSparse_U]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hexp : star v ⬝ᵥ sampleSparseMPCProblem.stageWeightBlock *ᵥ v =
      (v (Sum.inl 0) + v (Sum.inl 1)) ^ 2 + (v (Sum.inl 0) + v (Sum.inr 0)) ^ 2 +
        (v (Sum.inl 0) + v (Sum.inr 1)) ^ 2 + (v (Sum.inl 1) + v (Sum.inr 1)) ^ 2 +
        (v (Sum.inr 0) + v (Sum.inr 1)) ^ 2 + v (Sum.inl 0) ^ 2 + 2 * v (Sum.inl 1) ^ 2 +
        v (Sum.inr 0) ^ 2 + v (Sum.inr 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.isValue, MPCProblem.stageWeightBlock_apply_inl_inl,
      MPCProblem.stageWeightBlock_apply_inl_inr, MPCProblem.stageWeightBlock_apply_inr_inl,
      MPCProblem.stageWeightBlock_apply_inr_inr, Matrix.transpose_apply,
      sampleSparse_Q, sampleSparse_S, sampleSparse_U,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hexp]
  have hne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inl 1) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 ∨ v (Sum.inr 1) ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hv
    ext (i | i) <;> fin_cases i <;> tauto
  have hsum_pos : 0 < v (Sum.inl 0) ^ 2 + 2 * v (Sum.inl 1) ^ 2 +
      v (Sum.inr 0) ^ 2 + v (Sum.inr 1) ^ 2 := by
    rcases hne with h0 | h1 | h2 | h3
    · have := sq_pos_of_ne_zero h0; positivity
    · have := sq_pos_of_ne_zero h1; positivity
    · have := sq_pos_of_ne_zero h2; positivity
    · have := sq_pos_of_ne_zero h3; positivity
  linarith [sq_nonneg (v (Sum.inl 0) + v (Sum.inl 1)), sq_nonneg (v (Sum.inl 0) + v (Sum.inr 0)),
    sq_nonneg (v (Sum.inl 0) + v (Sum.inr 1)), sq_nonneg (v (Sum.inl 1) + v (Sum.inr 1)),
    sq_nonneg (v (Sum.inr 0) + v (Sum.inr 1))]

private lemma posDef_sampleSparseQTerm_alg : sampleSparseMPCProblem.qTerm.PosDef := by
  have hsymm : sampleSparseMPCProblem.qTerm.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sampleSparse_qTerm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hexp : star v ⬝ᵥ sampleSparseMPCProblem.qTerm *ᵥ v =
      (v 0 + v 1) ^ 2 + 2 * v 0 ^ 2 + 2 * v 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      sampleSparse_qTerm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hexp]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hv; ext i; fin_cases i <;> tauto
  rcases hne with h0 | h1
  · have := sq_pos_of_ne_zero h0; linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
  · have := sq_pos_of_ne_zero h1; linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]

/-- Concrete end-to-end execution witness on the non-degenerate `T = 2, nx = 2, nu = 2, mi = 2`
problem `sampleSparseMPCProblem`: initializes `s0` via sparse QR, runs `nipmRun` for arbitrary
iteration budgets `iMax : ℕ` under `IsSharpNullSpaceKKTSmall`, and certifies exact equality
feasibility, strict interior positivity, single block-Cholesky factorization, and full 4-block
linearized KKT exactness at every iterate. -/
theorem sampleSparseMPC_nipmRun_verified (x0 : Fin 2 → ℝ) (iMax : ℕ) :
    let P := sampleSparseMPCProblem
    let C := nullSpaceCoupling P.aXe P.bUe P.bUe⁻¹
    let wI0 : MPCIneqIdx 2 2 → ℝ := fun _ ↦ 1
    let lamI0 : MPCIneqIdx 2 2 → ℝ := fun _ ↦ 1
    ∃ (e : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) ≃ MPCVarIdx 2 2 2)
      (Q R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      eqMatLeftBlock P e = Q * R ∧ Q ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℝ ∧ IsUnit R ∧
      let s0 := nipmInitState P x0 e Q R wI0 lamI0
      let sEnd := nipmRun P C x0 (1 / 5 : ℝ) (99 / 100 : ℝ)
        (IsSharpNullSpaceKKTSmall P C x0 (1 / 1000 : ℝ)) iMax s0
      IsNIPMInteriorFeas P x0 s0 ∧
      IsNIPMInteriorFeas P x0 sEnd ∧
      kktK2 (mpcEqMat P) (mpcEqVec P x0) sEnd.y = 0 ∧
      IsInequalityFeas sEnd.lamI sEnd.wI ∧
      0 < nipmDualityMeasure 4 sEnd.lamI sEnd.wI ∧
      (∃ (Ldiag : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ)
        (Loff : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ),
        (∀ k, (Ldiag k).IsLowerTriangular) ∧ (∀ k i, 0 < Ldiag k i i) ∧
        Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0) *
            (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0))ᵀ =
          ((sparseNullBasis (T := 2) P.bUe C)ᵀ *
            phiMatrix ((2 : ℝ) • mpcHessian P) (mpcIneqMat P) sEnd.wI sEnd.lamI *
            sparseNullBasis (T := 2) P.bUe C).reindex
              (horizonBlockEquiv 1 2) (horizonBlockEquiv 1 2)) ∧
      (∀ lamE : Fin 2 × Fin 2 → ℝ,
        let H := (2 : ℝ) • mpcHessian P
        let Φ := phiMatrix H (mpcIneqMat P) sEnd.wI sEnd.lamI
        let pred := nipmPredictorStep P C x0 (99 / 100 : ℝ) sEnd
        let r1_pred := rhsR1FromF H (mpcGrad P x0) (mpcEqMat P) (mpcIneqMat P) sEnd.y lamE
          (predictorF (mpcIneqMat P) (mpcIneqVec P x0) sEnd.y sEnd.lamI sEnd.wI)
        let dLamE_pred := sparseQRDualStep e Q R (Φ *ᵥ pred.dX - r1_pred)
        IsProjectedNormalStep Φ (sparseNullBasis (T := 2) P.bUe C) r1_pred pred.dZ ∧
        IsLinearizedKKTStep H (mpcGrad P x0) (mpcEqMat P) (mpcEqVec P x0)
          (mpcIneqMat P) (mpcIneqVec P x0) sEnd.y lamE sEnd.lamI sEnd.wI
          (fun j ↦ sEnd.lamI j * sEnd.wI j) pred.dX dLamE_pred pred.dLamI pred.dWI) := by
  intro P C wI0 lamI0
  have hv := sampleSparseMPC_verified
  have ha : IsUnit P.aXe := hv.1
  have hb : IsUnit P.bUe := hv.2.1
  have hb_inv : P.bUe * P.bUe⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P.bUe ((Matrix.isUnit_iff_isUnit_det P.bUe).mp hb)
  have hC : P.bUe * C + P.aXe * P.bUe = 0 := by
    rw [show C = -(P.bUe⁻¹ * P.aXe * P.bUe) from nullSpaceCoupling_def P.aXe P.bUe P.bUe⁻¹,
      Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb_inv, Matrix.one_mul,
      neg_add_cancel]
  obtain ⟨e, Q, R, hLeft, hQ, hR, hs0⟩ :=
    exists_sparseQR_nipmInitState P x0 hb ha (wI0 := wI0) (lamI0 := lamI0)
      (fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩)
  refine ⟨e, Q, R, hLeft, hQ, hR, ?_⟩
  intro s0 sEnd
  have hsEnd : IsNIPMInteriorFeas P x0 sEnd :=
    isNIPMInteriorFeas_nipmRun P hC x0 (1 / 5 : ℝ) (by norm_num) (by norm_num)
      (IsSharpNullSpaceKKTSmall P C x0 (1 / 1000 : ℝ)) iMax hs0
  have hexact := nipmIter_single_cholesky_exact P hb_inv
    posDef_sampleSparseStageWeightBlock_alg posDef_sampleSparseQTerm_alg
    hLeft hQ hR x0 (1 / 5 : ℝ) (99 / 100 : ℝ) hsEnd
  refine ⟨hs0, hsEnd, hsEnd.kktK2_eq_zero, hsEnd.isInequalityFeas,
    nipmDualityMeasure_pos 4 (fun j ↦ (hsEnd.2 j).1) (fun j ↦ (hsEnd.2 j).2),
    hexact.1, fun lamE ↦ ?_⟩
  have hstep := hexact.2 lamE
  exact ⟨hstep.1, hstep.2.2.2.1⟩

end ConcreteWitness

/-! ### 5. End-to-End Underactuated Virtual-Control NIPM-MPC Pipeline -/

section UnderactuatedPipeline

private lemma isSymm_vcMPCProblem_U {T nx nu mi : ℕ} {P : MPCProblem T nx nu mi} (h : nu ≤ nx)
    (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ)
    {rStar : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ}
    (hU : P.U.IsSymm) (hrStar : rStar.IsSymm) :
    (vcMPCProblem P h bV rStar).U.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, vcMPCProblem_U_def, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rcases (vcControlEquiv nu nx h).surjective i with ⟨ai | bi, rfl⟩ <;>
    rcases (vcControlEquiv nu nx h).surjective j with ⟨aj | bj, rfl⟩ <;>
    simp [hU.apply, hrStar.apply]

private lemma posDef_two_smul_projected {T nx nu mi : ℕ} {P : MPCProblem T nx nu mi}
    {C : Matrix (Fin nu) (Fin nu) ℝ}
    (hPD : ((sparseNullBasis (T := T) P.bUe C)ᵀ * mpcHessian P *
      sparseNullBasis (T := T) P.bUe C).PosDef) :
    ((sparseNullBasis (T := T) P.bUe C)ᵀ * ((2 : ℝ) • mpcHessian P) *
      sparseNullBasis (T := T) P.bUe C).PosDef := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  exact hPD.smul h2

/-- **Projected-SPD single-Cholesky exactness**: generalizes `nipmIter_single_cholesky_exact` to
require only symmetry of `P.U` and positive definiteness of the *projected* Hessian
`Nᵀ * mpcHessian P * N` (rather than positive definiteness of the unprojected `P.stageWeightBlock`),
covering virtual-control augmentations with semidefinite or zero virtual penalty `rStar = 0`. -/
theorem nipmIter_single_cholesky_exact_of_projectedPosDef {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi)
    {bRinv : Matrix (Fin nu) (Fin nx) ℝ} (hb : P.bUe * bRinv = 1)
    (hU : P.U.IsSymm)
    (hNHN : ((sparseNullBasis (T := m + 1) P.bUe (nullSpaceCoupling P.aXe P.bUe bRinv))ᵀ *
      mpcHessian P *
      sparseNullBasis (T := m + 1) P.bUe (nullSpaceCoupling P.aXe P.bUe bRinv)).PosDef)
    {e : (Fin (m + 1) × Fin nx) ⊕ (Fin (m + 1) × Fin nx) ≃ MPCVarIdx (m + 1) nu nx}
    {Q R : Matrix (Fin (m + 1) × Fin nx) (Fin (m + 1) × Fin nx) ℝ}
    (hLeft : eqMatLeftBlock P e = Q * R) (hQ : Q ∈ Matrix.unitaryGroup (Fin (m + 1) × Fin nx) ℝ)
    (hR : IsUnit R) (x0 : Fin nx → ℝ) (σ τ : ℝ)
    {s : NIPMState (m + 1) nu nx mi} (hs : IsNIPMInteriorFeas P x0 s) :
    let C := nullSpaceCoupling P.aXe P.bUe bRinv
    let N := sparseNullBasis (T := m + 1) P.bUe C
    let H := (2 : ℝ) • mpcHessian P
    let Φ := phiMatrix H (mpcIneqMat P) s.wI s.lamI
    let pred := nipmPredictorStep P C x0 τ s
    let corr := nipmCorrectorStep P C x0 σ τ s pred
    let sigMu := σ * nipmDualityMeasure ((m + 1) * nu) s.lamI s.wI
    (∃ (Ldiag : ∀ _ : Fin (m + 1), Matrix (Fin nu) (Fin nu) ℝ)
      (Loff : ∀ _ : Fin m, Matrix (Fin nu) (Fin nu) ℝ),
      (∀ k, (Ldiag k).IsLowerTriangular) ∧ (∀ k i, 0 < Ldiag k i i) ∧
      Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0) *
          (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0))ᵀ =
        (Nᵀ * Φ * N).reindex (horizonBlockEquiv m nu) (horizonBlockEquiv m nu)) ∧
    (∀ lamE : Fin (m + 1) × Fin nx → ℝ,
      let r1_pred := rhsR1FromF H (mpcGrad P x0) (mpcEqMat P) (mpcIneqMat P) s.y lamE
        (predictorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI)
      let dLamE_pred := sparseQRDualStep e Q R (Φ *ᵥ pred.dX - r1_pred)
      let r1_corr := rhsR1FromF H (mpcGrad P x0) (mpcEqMat P) (mpcIneqMat P) s.y lamE
        (correctorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI pred.dLamI pred.dWI sigMu)
      let dLamE_corr := sparseQRDualStep e Q R (Φ *ᵥ corr.dX - r1_corr)
      IsProjectedNormalStep Φ N r1_pred pred.dZ ∧
      (∀ dZ', IsProjectedNormalStep Φ N r1_pred dZ' → dZ' = pred.dZ) ∧
      IsAugmentedStep Φ (mpcEqMat P) r1_pred (rhsR2 (mpcEqMat P) (mpcEqVec P x0) s.y)
        pred.dX dLamE_pred ∧
      IsLinearizedKKTStep H (mpcGrad P x0) (mpcEqMat P) (mpcEqVec P x0)
        (mpcIneqMat P) (mpcIneqVec P x0) s.y lamE s.lamI s.wI (fun j ↦ s.lamI j * s.wI j)
        pred.dX dLamE_pred pred.dLamI pred.dWI ∧
      IsProjectedNormalStep Φ N r1_corr corr.dZ ∧
      (∀ dZ', IsProjectedNormalStep Φ N r1_corr dZ' → dZ' = corr.dZ) ∧
      IsAugmentedStep Φ (mpcEqMat P) r1_corr (rhsR2 (mpcEqMat P) (mpcEqVec P x0) s.y)
        corr.dX dLamE_corr ∧
      IsLinearizedKKTStep H (mpcGrad P x0) (mpcEqMat P) (mpcEqVec P x0)
        (mpcIneqMat P) (mpcIneqVec P x0) s.y lamE s.lamI s.wI
        (fun j ↦ s.lamI j * s.wI j - sigMu + pred.dLamI j * pred.dWI j)
        corr.dX dLamE_corr corr.dLamI corr.dWI) := by
  intro C N H Φ pred corr sigMu
  have hC : P.bUe * C + P.aXe * P.bUe = 0 := by
    rw [show C = -(bRinv * P.aXe * P.bUe) from nullSpaceCoupling_def P.aXe P.bUe bRinv,
      Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.one_mul, neg_add_cancel]
  have hRange : LinearMap.range N.mulVecLin = LinearMap.ker (mpcEqMat P).mulVecLin :=
    ker_mpcEqMat_eq_range_sparseNullBasis P hb
  have hwne : ∀ j, s.wI j ≠ 0 := fun j ↦ (hs.2 j).1.ne'
  let YDiag := fun k ↦ (2 : ℝ) • mpcProjectedHessianDiag P C k +
    mpcProjectedIneqDiag P C s.wI s.lamI k
  let YSub := fun k ↦ (2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C s.wI s.lamI k
  let YSup := fun k ↦ ((2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C s.wI s.lamI k)ᵀ
  have hbt : (Nᵀ * Φ * N).reindex (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
      Matrix.blockTridiag YDiag YSub YSup :=
    sparseNullBasis_transpose_mul_phiMatrix_two_smul P C s.wI s.lamI hU
  have hPhi_pd : (Nᵀ * Φ * N).PosDef :=
    posDef_projectedPhi (posDef_two_smul_projected hNHN) hs.pos_nonneg
  have hY_pd : (Matrix.blockTridiag YDiag YSub YSup).PosDef := by
    rw [← hbt]
    exact hPhi_pd.submatrix (horizonBlockEquiv m nu).symm.injective
  obtain ⟨Ldiag, Loff, htri, hpos, _, _, _, _, hfac, _⟩ := exists_blockLowerBidiagCholesky hY_pd
  have hsolve : ∀ (r1 : MPCVarIdx (m + 1) nu nx → ℝ) (dZ : Fin (m + 1) × Fin nu → ℝ),
      IsProjectedNormalStep Φ N r1 dZ ↔
        dZ = Matrix.blockTridiagSolve YDiag YSub YSup
          ((Nᵀ *ᵥ r1) ∘ (horizonBlockEquiv m nu).symm) ∘ horizonBlockEquiv m nu := by
    intro r1 dZ
    have hre : ((Nᵀ * Φ * N) *ᵥ dZ = Nᵀ *ᵥ r1) ↔
        ((Nᵀ * Φ * N).reindex (horizonBlockEquiv m nu) (horizonBlockEquiv m nu)) *ᵥ
          (dZ ∘ (horizonBlockEquiv m nu).symm) = (Nᵀ *ᵥ r1) ∘ (horizonBlockEquiv m nu).symm := by
      set M := Nᵀ * Φ * N
      set eEqv := horizonBlockEquiv m nu
      constructor
      · intro h0; ext sIdx
        have hs0 := congrFun h0 (eEqv.symm sIdx)
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Function.comp_apply] at hs0 ⊢
        exact (eEqv.symm.sum_comp fun x ↦ M (eEqv.symm sIdx) x * dZ x).trans hs0
      · intro h0; ext p
        have hp := congrFun h0 (eEqv p)
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Function.comp_apply, Equiv.symm_apply_apply] at hp ⊢
        exact (eEqv.symm.sum_comp fun x ↦ M p x * dZ x).symm.trans hp
    rw [isProjectedNormalStep_iff, hre, hbt, Matrix.blockTridiag_mulVec_eq_iff_of_posDef hY_pd]
    constructor
    · intro h0; ext p
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        congrFun h0 (horizonBlockEquiv m nu p)
    · intro h0; rw [h0]; ext ⟨k, a⟩; rfl
  refine ⟨⟨Ldiag, Loff, htri, hpos, hfac.trans hbt.symm⟩, fun lamE ↦ ?_⟩
  intro r1_pred dLamE_pred r1_corr dLamE_corr
  have hproj_pred : Nᵀ *ᵥ r1_pred =
      nipmProjR1FromF P C x0 s.y
        (predictorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI) :=
    nipmProjR1FromF_eq_rhsR1FromF P hC x0 s.y lamE _
  have hpred_dZ : pred.dZ =
      Matrix.blockTridiagSolve YDiag YSub YSup
          ((Nᵀ *ᵥ r1_pred) ∘ (horizonBlockEquiv m nu).symm) ∘
        horizonBlockEquiv m nu := by
    rw [hproj_pred]
    simp only [pred, nipmPredictorStep_def, nipmSolveProjectedNormal_def,
      nipmPhiDiag_def, nipmPhiSub_def, nipmPhiSup_def, YDiag, YSub, YSup]
  have hp_pred : IsProjectedNormalStep Φ N r1_pred pred.dZ :=
    (hsolve r1_pred pred.dZ).mpr hpred_dZ
  have hp_pred_uniq : ∀ dZ', IsProjectedNormalStep Φ N r1_pred dZ' → dZ' = pred.dZ :=
    fun dZ' h' ↦ ((hsolve r1_pred dZ').mp h').trans hpred_dZ.symm
  have hpred_dX : pred.dX = N *ᵥ pred.dZ := by simp [pred, nipmPredictorStep_def, N]
  have hdual_pred : IsDualRecoveryStep Φ (mpcEqMat P) r1_pred pred.dX dLamE_pred := by
    rw [hpred_dX]
    exact isDualRecoveryStep_sparseQRDualStep_of_isProjectedNormalStep P hLeft hQ hR
      hRange hp_pred
  have haug_pred : IsAugmentedStep Φ (mpcEqMat P) r1_pred
      (rhsR2 (mpcEqMat P) (mpcEqVec P x0) s.y) pred.dX dLamE_pred := by
    rw [hs.rhsR2_eq_zero, isAugmentedStep_iff_isProjectedNormalStep hRange]
    exact ⟨pred.dZ, hpred_dX, hp_pred, hdual_pred⟩
  have hlin_pred : IsLinearizedKKTStep H (mpcGrad P x0) (mpcEqMat P) (mpcEqVec P x0)
      (mpcIneqMat P) (mpcIneqVec P x0) s.y lamE s.lamI s.wI (fun j ↦ s.lamI j * s.wI j)
      pred.dX dLamE_pred pred.dLamI pred.dWI := by
    rw [isLinearizedKKTStep_iff_isAugmentedStep hwne,
      rhsR1Raw_predictor_eq H (mpcGrad P x0) (mpcEqMat P) (mpcIneqMat P) (mpcIneqVec P x0)
        s.y lamE hwne]
    refine ⟨haug_pred, ?_, ?_⟩
    · simp [pred, nipmPredictorStep_def, nipmRecoverWI_def]
    · simp [pred, nipmPredictorStep_def, nipmRecoverLamI_def]
  have hproj_corr : Nᵀ *ᵥ r1_corr =
      nipmProjR1FromF P C x0 s.y
        (correctorF (mpcIneqMat P) (mpcIneqVec P x0) s.y s.lamI s.wI pred.dLamI pred.dWI sigMu) :=
    nipmProjR1FromF_eq_rhsR1FromF P hC x0 s.y lamE _
  have hcorr_dZ : corr.dZ =
      Matrix.blockTridiagSolve YDiag YSub YSup
          ((Nᵀ *ᵥ r1_corr) ∘ (horizonBlockEquiv m nu).symm) ∘
        horizonBlockEquiv m nu := by
    rw [hproj_corr]
    simp only [corr, nipmCorrectorStep_def, nipmSolveProjectedNormal_def,
      nipmPhiDiag_def, nipmPhiSub_def, nipmPhiSup_def, sigMu, YDiag, YSub, YSup]
  have hp_corr : IsProjectedNormalStep Φ N r1_corr corr.dZ :=
    (hsolve r1_corr corr.dZ).mpr hcorr_dZ
  have hp_corr_uniq : ∀ dZ', IsProjectedNormalStep Φ N r1_corr dZ' → dZ' = corr.dZ :=
    fun dZ' h' ↦ ((hsolve r1_corr dZ').mp h').trans hcorr_dZ.symm
  have hcorr_dX : corr.dX = N *ᵥ corr.dZ := by simp [corr, nipmCorrectorStep_def, N]
  have hdual_corr : IsDualRecoveryStep Φ (mpcEqMat P) r1_corr corr.dX dLamE_corr := by
    rw [hcorr_dX]
    exact isDualRecoveryStep_sparseQRDualStep_of_isProjectedNormalStep P hLeft hQ hR
      hRange hp_corr
  have haug_corr : IsAugmentedStep Φ (mpcEqMat P) r1_corr
      (rhsR2 (mpcEqMat P) (mpcEqVec P x0) s.y) corr.dX dLamE_corr := by
    rw [hs.rhsR2_eq_zero, isAugmentedStep_iff_isProjectedNormalStep hRange]
    exact ⟨corr.dZ, hcorr_dX, hp_corr, hdual_corr⟩
  have hlin_corr : IsLinearizedKKTStep H (mpcGrad P x0) (mpcEqMat P) (mpcEqVec P x0)
      (mpcIneqMat P) (mpcIneqVec P x0) s.y lamE s.lamI s.wI
      (fun j ↦ s.lamI j * s.wI j - sigMu + pred.dLamI j * pred.dWI j)
      corr.dX dLamE_corr corr.dLamI corr.dWI := by
    rw [isLinearizedKKTStep_iff_isAugmentedStep hwne,
      rhsR1Raw_corrector_eq H (mpcGrad P x0) (mpcEqMat P) (mpcIneqMat P) (mpcIneqVec P x0)
        s.y lamE pred.dLamI pred.dWI sigMu hwne]
    refine ⟨haug_corr, ?_, ?_⟩
    · simp [corr, nipmCorrectorStep_def, nipmRecoverWI_def]
    · simp [corr, nipmCorrectorStep_def, nipmRecoverLamI_def, sigMu]
  exact ⟨hp_pred, hp_pred_uniq, haug_pred, hlin_pred, hp_corr, hp_corr_uniq, haug_corr, hlin_corr⟩

/-- **End-to-end underactuated NIPM-MPC pipeline**: for any full-column-rank underactuated MPC
problem `P` (`nu ≤ nx`, `P.bUe.rank = nu`, `IsUnit P.aXe`, `P.stageWeightBlock.PosDef`,
`P.qTerm.PosDef`) and any positive-semidefinite virtual-control penalty `rStar` (including
`rStar = 0` and `rStar = 1`), the QR-constructed virtual-control augmentation
`Paug = vcMPCProblem P h bV rStar`, sparse QR initialization `nipmInitState`, and Mehrotra
loop `nipmRun` preserve exact equality feasibility and strict interiority while guaranteeing
a single block-lower-bidiagonal Cholesky factorization of `Nᵀ Φ N` and exact predictor/corrector
solutions of the projected normal and 4-block linearized KKT systems at every iterate. -/
theorem exists_underactuated_nipmRun {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (h : nu ≤ nx) (hrank : P.bUe.rank = nu)
    (ha : IsUnit P.aXe) (hW : P.stageWeightBlock.PosDef) (hQf : P.qTerm.PosDef)
    {rStar : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ} (hrStar : rStar.PosSemidef)
    (x0 : Fin nx → ℝ) (σ : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (ε : ℝ) (iMax : ℕ)
    {wI0 lamI0 : MPCIneqIdx (m + 1) (mi + 2 * (nx - nu)) → ℝ}
    (hwlam0 : ∀ j, 0 < wI0 j ∧ 0 < lamI0 j) :
    ∃ (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ)
      (C : Matrix (Fin nx) (Fin nx) ℝ)
      (e : (Fin (m + 1) × Fin nx) ⊕ (Fin (m + 1) × Fin nx) ≃ MPCVarIdx (m + 1) nx nx)
      (Q R : Matrix (Fin (m + 1) × Fin nx) (Fin (m + 1) × Fin nx) ℝ),
      let Paug := vcMPCProblem P h bV rStar
      IsUnit Paug.bUe ∧
      C = nullSpaceCoupling Paug.aXe Paug.bUe Paug.bUe⁻¹ ∧
      eqMatLeftBlock Paug e = Q * R ∧ Q ∈ Matrix.unitaryGroup (Fin (m + 1) × Fin nx) ℝ ∧
      IsUnit R ∧
      (∀ u x, IsMPCTrajectoryFeasible P x0 u x ∧
          IsMinOn (fun p : (Fin (m + 1) → Fin nu → ℝ) × (Fin (m + 2) → Fin nx → ℝ) ↦
            mpcObj P p.1 p.2) { p | IsMPCTrajectoryFeasible P x0 p.1 p.2 } (u, x) ↔
        IsMPCTrajectoryFeasible Paug x0 (vcEmbedControl h u) x ∧
          IsMinOn (fun p : (Fin (m + 1) → Fin nx → ℝ) × (Fin (m + 2) → Fin nx → ℝ) ↦
            mpcObj Paug p.1 p.2) { p | IsMPCTrajectoryFeasible Paug x0 p.1 p.2 }
            (vcEmbedControl h u, x)) ∧
      let s0 := nipmInitState Paug x0 e Q R wI0 lamI0
      let sEnd := nipmRun Paug C x0 σ τ (IsSharpNullSpaceKKTSmall Paug C x0 ε) iMax s0
      IsNIPMInteriorFeas Paug x0 s0 ∧
      IsNIPMInteriorFeas Paug x0 sEnd ∧
      (∃ (Ldiag : ∀ _ : Fin (m + 1), Matrix (Fin nx) (Fin nx) ℝ)
        (Loff : ∀ _ : Fin m, Matrix (Fin nx) (Fin nx) ℝ),
        (∀ k, (Ldiag k).IsLowerTriangular) ∧ (∀ k i, 0 < Ldiag k i i) ∧
        Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0) *
            (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0))ᵀ =
          ((sparseNullBasis (T := m + 1) Paug.bUe C)ᵀ *
            phiMatrix ((2 : ℝ) • mpcHessian Paug) (mpcIneqMat Paug) sEnd.wI sEnd.lamI *
            sparseNullBasis (T := m + 1) Paug.bUe C).reindex
              (horizonBlockEquiv m nx) (horizonBlockEquiv m nx)) ∧
      (∀ lamE : Fin (m + 1) × Fin nx → ℝ,
        let H := (2 : ℝ) • mpcHessian Paug
        let Φ := phiMatrix H (mpcIneqMat Paug) sEnd.wI sEnd.lamI
        let pred := nipmPredictorStep Paug C x0 τ sEnd
        let r1_pred := rhsR1FromF H (mpcGrad Paug x0) (mpcEqMat Paug) (mpcIneqMat Paug)
          sEnd.y lamE (predictorF (mpcIneqMat Paug) (mpcIneqVec Paug x0) sEnd.y sEnd.lamI sEnd.wI)
        let dLamE_pred := sparseQRDualStep e Q R (Φ *ᵥ pred.dX - r1_pred)
        IsProjectedNormalStep Φ (sparseNullBasis (T := m + 1) Paug.bUe C) r1_pred pred.dZ ∧
        IsLinearizedKKTStep H (mpcGrad Paug x0) (mpcEqMat Paug) (mpcEqVec Paug x0)
          (mpcIneqMat Paug) (mpcIneqVec Paug x0) sEnd.y lamE sEnd.lamI sEnd.wI
          (fun j ↦ sEnd.lamI j * sEnd.wI j) pred.dX dLamE_pred pred.dLamI pred.dWI) := by
  obtain ⟨_, _, bV, C, _, _, _, _, _, _, hbUnit, _, _, _, hC_ns, hC_eq⟩ :=
    exists_vcQR_transfer h P.aXe P.bUe hrank
  let Paug := vcMPCProblem P h bV rStar
  have hbPaug : IsUnit Paug.bUe := by simpa only [Paug, vcMPCProblem_bUe] using hbUnit
  have haPaug : IsUnit Paug.aXe := by simpa only [Paug, vcMPCProblem_aXe] using ha
  obtain ⟨e, Q, R, hLeft, hQ, hR, hs0⟩ :=
    exists_sparseQR_nipmInitState Paug x0 hbPaug haPaug hwlam0
  refine ⟨bV, C, e, Q, R, hbPaug, ?_, hLeft, hQ, hR,
    fun u x ↦ isMinOn_vcMPCProblem_iff P h bV rStar x0 u x, ?_⟩
  · simpa only [Paug, vcMPCProblem_aXe, vcMPCProblem_bUe] using hC_ns
  · intro s0 sEnd
    have hC_paug : Paug.bUe * C + Paug.aXe * Paug.bUe = 0 := by
      simpa only [Paug, vcMPCProblem_aXe, vcMPCProblem_bUe] using hC_eq
    have hsEnd : IsNIPMInteriorFeas Paug x0 sEnd :=
      isNIPMInteriorFeas_nipmRun Paug hC_paug x0 σ hτ0 hτ1
        (IsSharpNullSpaceKKTSmall Paug C x0 ε) iMax hs0
    have hb_inv : Paug.bUe * Paug.bUe⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Paug.bUe ((Matrix.isUnit_iff_isUnit_det Paug.bUe).mp hbPaug)
    have hU_symm : P.U.IsSymm := by
      simpa [Matrix.IsSymm] using (posDef_U_of_posDef_stageWeightBlock hW).isHermitian.eq
    have hrStar_symm : rStar.IsSymm := by
      simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hrStar.isHermitian.eq
    have hPaugU : Paug.U.IsSymm := isSymm_vcMPCProblem_U h bV hU_symm hrStar_symm
    have hC_eq_ns : C = nullSpaceCoupling Paug.aXe Paug.bUe Paug.bUe⁻¹ := by
      simpa only [Paug, vcMPCProblem_aXe, vcMPCProblem_bUe] using hC_ns
    have hNHN : ((sparseNullBasis (T := m + 1) Paug.bUe
        (nullSpaceCoupling Paug.aXe Paug.bUe Paug.bUe⁻¹))ᵀ *
        mpcHessian Paug *
        sparseNullBasis (T := m + 1) Paug.bUe
          (nullSpaceCoupling Paug.aXe Paug.bUe Paug.bUe⁻¹)).PosDef :=
      posDef_projectedVCHessian (P := P) (h := h) (bV := bV) (rStar := rStar)
        (nullSpaceCoupling Paug.aXe Paug.bUe Paug.bUe⁻¹) hbUnit hW hQf hrStar
    have hexact := nipmIter_single_cholesky_exact_of_projectedPosDef Paug hb_inv hPaugU hNHN
      hLeft hQ hR x0 σ τ hsEnd
    rw [← hC_eq_ns] at hexact
    refine ⟨hs0, hsEnd, hexact.1, fun lamE ↦ ?_⟩
    have hstep := hexact.2 lamE
    exact ⟨hstep.1, hstep.2.2.2.1⟩

/-- Concrete underactuated double-integrator execution witness (`T = 2, nx = 2, nu = 1 < 2,
mi = 2`, `rStar = 0`): even with zero virtual-control cost regularization (where the unprojected
Hessian `mpcHessian Paug` is NOT positive definite), `nipmRun` executes with full projected
block-Cholesky positive definiteness and exact 4-block KKT steps for every `iMax : ℕ`. -/
theorem vcSample_underactuated_nipmRun_zero (iMax : ℕ) :
    ∃ (bV : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ)
      (e : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) ≃ MPCVarIdx 2 2 2)
      (Q R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      let Paug := vcMPCProblem sampleMPCProblem (by decide) bV 0
      ¬ (mpcHessian Paug).PosDef ∧
      IsUnit Paug.bUe ∧
      let s0 := nipmInitState Paug sampleInitialState e Q R (fun _ ↦ 1) (fun _ ↦ 1)
      let sEnd := nipmRun Paug C sampleInitialState (1 / 5 : ℝ) (99 / 100 : ℝ)
        (IsSharpNullSpaceKKTSmall Paug C sampleInitialState (1 / 1000 : ℝ)) iMax s0
      IsNIPMInteriorFeas Paug sampleInitialState s0 ∧
      IsNIPMInteriorFeas Paug sampleInitialState sEnd ∧
      ∃ (Ldiag : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ)
        (Loff : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ),
        (∀ k, (Ldiag k).IsLowerTriangular) ∧ (∀ k i, 0 < Ldiag k i i) ∧
        Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0) *
            (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0))ᵀ =
          ((sparseNullBasis (T := 2) Paug.bUe C)ᵀ *
            phiMatrix ((2 : ℝ) • mpcHessian Paug) (mpcIneqMat Paug) sEnd.wI sEnd.lamI *
            sparseNullBasis (T := 2) Paug.bUe C).reindex
              (horizonBlockEquiv 1 2) (horizonBlockEquiv 1 2) := by
  have ha : IsUnit sampleMPCProblem.aXe := by
    have haXe : sampleMPCProblem.aXe = Matrix.of ![![1, 1], ![0, 1]] := rfl
    rw [haXe, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    norm_num
  obtain ⟨bV, C, e, Q, R, hbUnit, _, _, _, _, _, hs0, hsEnd, hchol, _⟩ :=
    exists_underactuated_nipmRun sampleMPCProblem (by decide) rank_sampleBUe ha
      posDef_sampleStageWeightBlock posDef_sampleTerminalWeight Matrix.PosSemidef.zero
      sampleInitialState (1 / 5 : ℝ) (τ := 99 / 100) (by norm_num) (by norm_num)
      (1 / 1000 : ℝ) iMax (wI0 := fun _ ↦ 1) (lamI0 := fun _ ↦ 1)
      (fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩)
  exact ⟨bV, C, e, Q, R,
    not_posDef_vcHessian_zero sampleMPCProblem (by norm_num) (by norm_num) bV,
    hbUnit, hs0, hsEnd, hchol⟩

end UnderactuatedPipeline

end Papers.arxiv_2109_03338
