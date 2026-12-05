module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suprosanna Shit, Ivan Ezhov, Leon Mächler,
   Abinav R., Jana Lipkova, Johannes C. Paetzold, Florian Kofler, Marie Piraud, and Bjoern H.
   Menze, "Semi-Implicit Neural Solver for Time-dependent Partial Differential Equations",
   arXiv:2109.01467 (v1), https://arxiv.org/abs/2109.01467. Original paper copyright (c) 2021
   Shit and Ezhov et al. (the authors), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/
public import Papers.arxiv_2109_01467.Generalization

import Papers.arxiv_2109_01467.Convergence

/-!
# Implicit-Explicit Non-Linear PDEs and Multi-Step Rollout Convergence

Implicit-explicit (IMEX) semi-implicit and neural fixed-point iterators for time-dependent partial
differential equations with non-stiff explicit nonlinear operators, together with multi-step
temporal rollout operators and trajectory training losses with asymptotic exactness as the inner
iteration count tends to infinity.

## Main declarations

* **IMEX semi-implicit and neural iterators for non-stiff nonlinear PDEs**:
  `Papers.arxiv_2109_01467.imexRhsSource`, `Papers.arxiv_2109_01467.imex_step_iff_split_eq`,
  `Papers.arxiv_2109_01467.imexTildeC`, `Papers.arxiv_2109_01467.imexTildeC_eq_add`,
  `Papers.arxiv_2109_01467.imexIterConst`, `Papers.arxiv_2109_01467.imexSemiImplicitIter`,
  `Papers.arxiv_2109_01467.imexSemiImplicitIter_fixedPt_iff_pde_and_boundary`,
  `Papers.arxiv_2109_01467.imexNeuralMapIter`, `Papers.arxiv_2109_01467.imexNeuralIterConst`,
  `Papers.arxiv_2109_01467.imexNeuralIter`,
  `Papers.arxiv_2109_01467.imexNeuralIter_eq_affineIter`,
  `Papers.arxiv_2109_01467.imexNeuralMapIter_fixedPt_of_imexSemiImplicitIter_fixedPt`,
  `Papers.arxiv_2109_01467.imexNeuralIter_fixedPt_of_imexSemiImplicitIter_fixedPt`,
  `Papers.arxiv_2109_01467.isValidIterator_imexNeuralIter_iff_perronRoot_lt_one`,
  `Papers.arxiv_2109_01467.imexNeuralIter_offDiagStencil_eq_iterate_two`,
  `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_imexSemiImplicitIter_valid`,
  `Papers.arxiv_2109_01467.isValidIterator_imexNeuralIter_of_lambda_lt_inv_adjusted`,
  `Papers.arxiv_2109_01467.isValidIterator_imexNeuralIter_generalize_params`.
* **Multi-step temporal rollouts, training losses, and asymptotic exactness**:
  `Papers.arxiv_2109_01467.rolloutLoss`, `Papers.arxiv_2109_01467.rolloutLoss_nonneg`,
  `Papers.arxiv_2109_01467.rolloutLoss_eq_zero_iff`, `Papers.arxiv_2109_01467.rolloutMSELoss`,
  `Papers.arxiv_2109_01467.rolloutMSELoss_nonneg`,
  `Papers.arxiv_2109_01467.rolloutMSELoss_eq_zero_iff`,
  `Papers.arxiv_2109_01467.multiStepImexNeuralRollout`,
  `Papers.arxiv_2109_01467.multiStepNeuralRollout`,
  `Papers.arxiv_2109_01467.imexReferenceTrajectory`,
  `Papers.arxiv_2109_01467.referenceTrajectory`,
  `Papers.arxiv_2109_01467.imexReferenceTrajectory_succ_pde_and_boundary`,
  `Papers.arxiv_2109_01467.tendsto_multiStepImexNeuralRollout`,
  `Papers.arxiv_2109_01467.tendsto_multiStepNeuralRollout`,
  `Papers.arxiv_2109_01467.tendsto_rolloutLoss_zero`,
  `Papers.arxiv_2109_01467.tendsto_rolloutMSELoss_zero`.

## Source correspondence

Formalizes Sections 2.4–2.5 (`02_methodology.tex:153-171`) of `arXiv:2109.01467v1`:
* `02_methodology.tex:153-161` (`\label{eq:non_linear}`, Eq. 15):
  `Papers.arxiv_2109_01467.imexRhsSource`,
  `Papers.arxiv_2109_01467.imex_step_iff_split_eq`, `Papers.arxiv_2109_01467.imexTildeC`,
  `Papers.arxiv_2109_01467.imexTildeC_eq_add`, `Papers.arxiv_2109_01467.imexIterConst`,
  `Papers.arxiv_2109_01467.imexSemiImplicitIter`,
  `Papers.arxiv_2109_01467.imexSemiImplicitIter_fixedPt_iff_pde_and_boundary`,
  `Papers.arxiv_2109_01467.imexNeuralMapIter`, `Papers.arxiv_2109_01467.imexNeuralIterConst`,
  `Papers.arxiv_2109_01467.imexNeuralIter`,
  `Papers.arxiv_2109_01467.imexNeuralIter_eq_affineIter`,
  `Papers.arxiv_2109_01467.imexNeuralMapIter_fixedPt_of_imexSemiImplicitIter_fixedPt`,
  `Papers.arxiv_2109_01467.imexNeuralIter_fixedPt_of_imexSemiImplicitIter_fixedPt`,
  `Papers.arxiv_2109_01467.isValidIterator_imexNeuralIter_iff_perronRoot_lt_one`,
  `Papers.arxiv_2109_01467.imexNeuralIter_offDiagStencil_eq_iterate_two`,
  `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_imexSemiImplicitIter_valid`,
  `Papers.arxiv_2109_01467.isValidIterator_imexNeuralIter_of_lambda_lt_inv_adjusted`,
  `Papers.arxiv_2109_01467.isValidIterator_imexNeuralIter_generalize_params`.
* `02_methodology.tex:162-171` (`\label{eq:costfunc}`, Eq. 16):
  `Papers.arxiv_2109_01467.multiStepImexNeuralRollout`,
  `Papers.arxiv_2109_01467.multiStepNeuralRollout`,
  `Papers.arxiv_2109_01467.imexReferenceTrajectory`,
  `Papers.arxiv_2109_01467.referenceTrajectory`,
  `Papers.arxiv_2109_01467.imexReferenceTrajectory_succ_pde_and_boundary`,
  `Papers.arxiv_2109_01467.rolloutLoss`, `Papers.arxiv_2109_01467.rolloutLoss_nonneg`,
  `Papers.arxiv_2109_01467.rolloutLoss_eq_zero_iff`, `Papers.arxiv_2109_01467.rolloutMSELoss`,
  `Papers.arxiv_2109_01467.rolloutMSELoss_nonneg`,
  `Papers.arxiv_2109_01467.rolloutMSELoss_eq_zero_iff`,
  `Papers.arxiv_2109_01467.tendsto_multiStepImexNeuralRollout`,
  `Papers.arxiv_2109_01467.tendsto_multiStepNeuralRollout`,
  `Papers.arxiv_2109_01467.tendsto_rolloutLoss_zero`,
  `Papers.arxiv_2109_01467.tendsto_rolloutMSELoss_zero`.

## Formalization notes

Two minor formalization notes regarding `02_methodology.tex:153-171`:
1. In `02_methodology.tex:160-161`, because the explicit nonlinear term $\Delta t \, \mathcal{G}(u)$
   enters the inner iteration solely through the shift vector while leaving $L$ and $L'$ unchanged
   (`Papers.arxiv_2109_01467.imexNeuralIter_eq_affineIter`), the validity and
    parameter-generalization
   guarantees inherited by the IMEX neural iterator hold under the repaired $H$-adjusted step-size
   criterion $\|\Lambda_i\| < 1 / \sum_{j=1}^N (\|D_j - d_j I - H_j\| + \|H_j\|)$ via
   `Papers.arxiv_2109_01467.neuralAdjustedStencilSum`
   (`Papers.arxiv_2109_01467.isValidIterator_imexNeuralIter_of_lambda_lt_inv_adjusted`,
   `Papers.arxiv_2109_01467.isValidIterator_imexNeuralIter_generalize_params`), with no Lipschitz
    or
   boundedness assumption required on $\mathcal{G}$ for single-step validity.
2. In `02_methodology.tex:166-170` (`\label{eq:costfunc}`), the prose calls $\mathcal{L}$ a "mean
   squared loss function" whereas the displayed formula omits the exponent $2$ on the norm. Both
   the unsquared Euclidean norm average (`Papers.arxiv_2109_01467.rolloutLoss`) and the squared
    Euclidean
   norm average (`Papers.arxiv_2109_01467.rolloutMSELoss`) are formalized here, and both converge
    to `0`
   as $m \to \infty$ whenever $\rho(L) < 1$, $\rho(L') < 1$, and $\mathcal{G}$ is continuous
   (`Papers.arxiv_2109_01467.tendsto_rolloutLoss_zero`,
    `Papers.arxiv_2109_01467.tendsto_rolloutMSELoss_zero`).
-/

@[expose] public section

open Filter
open scoped BigOperators Matrix Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_01467

/-! ### 1. Implicit-explicit (IMEX) semi-implicit and neural iterators for nonlinear PDEs -/

private lemma sum_mulVec_imex_aux {ι : Type*} [Fintype ι] {N : ℕ} (M : Fin N → Matrix ι ι ℝ)
    (v : ι → ℝ) : (∑ i : Fin N, M i) *ᵥ v = ∑ i : Fin N, M i *ᵥ v := by
  ext x; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

section ImexScheme

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- Explicit IMEX source vector `semiImplicitRhsSource D a p dx dt θ u_t + dt • nonlinOp u_t`. -/
noncomputable def imexRhsSource (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (p : Fin N → ℕ)
    (nonlinOp : (ι → ℝ) → (ι → ℝ)) (dx dt θ : ℝ) (u_t : ι → ℝ) : ι → ℝ :=
  semiImplicitRhsSource D a p dx dt θ u_t + dt • nonlinOp u_t
theorem imexRhsSource_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (p : Fin N → ℕ)
    (nonlinOp : (ι → ℝ) → (ι → ℝ)) (dx dt θ : ℝ) (u_t : ι → ℝ) :
    imexRhsSource D a p nonlinOp dx dt θ u_t =
      semiImplicitRhsSource D a p dx dt θ u_t + dt • nonlinOp u_t := rfl
@[simp, grind =] theorem imexRhsSource_zero_nonlin (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (p : Fin N → ℕ) (dx dt θ : ℝ) (u_t : ι → ℝ) :
    imexRhsSource D a p 0 dx dt θ u_t = semiImplicitRhsSource D a p dx dt θ u_t := by
  simp [imexRhsSource_def]

private lemma imex_coord_iff (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) {dx dt θ : ℝ} (hdt : dt ≠ 0)
    (u_t uNext : ι → ℝ) (x : ι) :
    ((1 / dt) • (uNext - u_t)) x =
        (θ • spatialOp D a p dx uNext + (1 - θ) • spatialOp D a p dx u_t + nonlinOp u_t) x ↔
      (semiImplicitDiagMatrix a d p dx dt θ *ᵥ uNext) x =
        (((θ * dt) • ∑ i : Fin N,
            (1 / dx ^ p i) • (Matrix.diagonal (a i) * offDiagStencil (D i) (d i))) *ᵥ uNext +
          imexRhsSource D a p nonlinOp dx dt θ u_t) x := by
  have hmat : semiImplicitDiagMatrix a d p dx dt θ - (θ * dt) • ∑ i : Fin N,
      (1 / dx ^ p i) • (Matrix.diagonal (a i) * offDiagStencil (D i) (d i)) =
        1 - (θ * dt) • spatialOpMatrix D a p dx := by
    rw [semiImplicitDiagMatrix_def, spatialOpMatrix_def, sub_sub, ← smul_add,
      ← Finset.sum_add_distrib]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add, offDiagStencil_def, Matrix.mul_sub, mul_smul_comm, Matrix.mul_one,
      add_comm (d i • Matrix.diagonal (a i)), sub_add_cancel]
  have hx := congr_fun (congr_arg (· *ᵥ uNext) hmat) x
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, imexRhsSource_def,
    semiImplicitRhsSource_def, spatialOp_apply, Matrix.add_mulVec, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hx ⊢
  constructor <;> intro h
  · have hmul := congr_arg (dt * ·) h
    have hdt1 : dt * (1 / dt * (uNext x - u_t x)) = uNext x - u_t x := by field_simp [hdt]
    rw [hdt1] at hmul; linarith
  · have hlin : uNext x - u_t x = dt * (θ * (spatialOpMatrix D a p dx *ᵥ uNext) x +
        (1 - θ) * (spatialOpMatrix D a p dx *ᵥ u_t) x + nonlinOp u_t x) := by linarith
    rw [hlin]; field_simp [hdt]

/-- Exact equivalence, for nonzero time step `dt ≠ 0`, between the IMEX finite-difference update
and its diagonal/off-diagonal linear system splitting with right-hand side `imexRhsSource`. -/
theorem imex_step_iff_split_eq {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ} (d : Fin N → ℝ)
    {p : Fin N → ℕ} (nonlinOp : (ι → ℝ) → (ι → ℝ)) {dx dt θ : ℝ} (hdt : dt ≠ 0)
    {u_t uNext : ι → ℝ} :
    (1 / dt) • (uNext - u_t) =
        θ • spatialOp D a p dx uNext + (1 - θ) • spatialOp D a p dx u_t + nonlinOp u_t ↔
      semiImplicitDiagMatrix a d p dx dt θ *ᵥ uNext =
        ((θ * dt) • ∑ i : Fin N,
          (1 / dx ^ p i) • (Matrix.diagonal (a i) * offDiagStencil (D i) (d i))) *ᵥ uNext +
          imexRhsSource D a p nonlinOp dx dt θ u_t := by
  simp_rw [funext_iff, imex_coord_iff D a d p nonlinOp hdt u_t uNext]

/-- Preconditioned IMEX source vector `(semiImplicitDiagMatrix a d p dx dt θ)⁻¹ *ᵥ imexRhsSource`.
-/
noncomputable def imexTildeC (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (dx dt θ : ℝ) (u_t : ι → ℝ) : ι → ℝ :=
  (semiImplicitDiagMatrix a d p dx dt θ)⁻¹ *ᵥ imexRhsSource D a p nonlinOp dx dt θ u_t
theorem imexTildeC_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (dx dt θ : ℝ) (u_t : ι → ℝ) :
    imexTildeC D a d p nonlinOp dx dt θ u_t =
      (semiImplicitDiagMatrix a d p dx dt θ)⁻¹ *ᵥ imexRhsSource D a p nonlinOp dx dt θ u_t := rfl

/-- Additive splitting of `imexTildeC` into `semiImplicitTildeC` plus `dt • (M⁻¹ *ᵥ nonlinOp u_t)`.
-/
theorem imexTildeC_eq_add (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (dx dt θ : ℝ) (u_t : ι → ℝ) :
    imexTildeC D a d p nonlinOp dx dt θ u_t = semiImplicitTildeC D a d p dx dt θ u_t +
      dt • ((semiImplicitDiagMatrix a d p dx dt θ)⁻¹ *ᵥ nonlinOp u_t) := by
  rw [imexTildeC_def, imexRhsSource_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    semiImplicitTildeC_def]
@[simp, grind =] theorem imexTildeC_zero_nonlin (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (dx dt θ : ℝ) (u_t : ι → ℝ) :
    imexTildeC D a d p 0 dx dt θ u_t = semiImplicitTildeC D a d p dx dt θ u_t := by
  simp [imexTildeC_def, semiImplicitTildeC_def]

/-- Boundary-projected shift vector `G *ᵥ imexTildeC ... u_t + (1 - G) *ᵥ bNext`. -/
noncomputable def imexIterConst (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) : ι → ℝ := G *ᵥ imexTildeC D a d p nonlinOp dx dt θ u_t + (1 - G) *ᵥ bNext
theorem imexIterConst_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) : imexIterConst D a d p nonlinOp G dx dt θ u_t bNext =
      G *ᵥ imexTildeC D a d p nonlinOp dx dt θ u_t + (1 - G) *ᵥ bNext := rfl
@[simp, grind =] theorem imexIterConst_zero_nonlin (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ) :
    imexIterConst D a d p 0 G dx dt θ u_t bNext =
      semiImplicitIterConst D a d p G dx dt θ u_t bNext := by
  simp [imexIterConst_def, semiImplicitIterConst_def]

/-- Boundary-projected IMEX semi-implicit affine iterator `u ↦ L *ᵥ u + imexIterConst ...`. -/
noncomputable def imexSemiImplicitIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ)
    (dx dt θ : ℝ) (u_t bNext u : ι → ℝ) : ι → ℝ :=
  affineIter (semiImplicitIterMatrix D a d p G dx dt θ)
    (imexIterConst D a d p nonlinOp G dx dt θ u_t bNext) u
theorem imexSemiImplicitIter_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) : imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext =
      affineIter (semiImplicitIterMatrix D a d p G dx dt θ)
        (imexIterConst D a d p nonlinOp G dx dt θ u_t bNext) := rfl
@[simp, grind =] theorem imexSemiImplicitIter_apply (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ)
    (dx dt θ : ℝ) (u_t bNext u : ι → ℝ) :
    imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext u =
      semiImplicitIterMatrix D a d p G dx dt θ *ᵥ u +
        imexIterConst D a d p nonlinOp G dx dt θ u_t bNext := rfl

/-- For nonzero time step `dt ≠ 0`, nonsingular `semiImplicitDiagMatrix`, and binary boundary mask
`G`, fixed points of `imexSemiImplicitIter` are exactly the states satisfying the interior IMEX
equation and the Dirichlet boundary condition `(1 - G) *ᵥ u = (1 - G) *ᵥ bNext`. -/
theorem imexSemiImplicitIter_fixedPt_iff_pde_and_boundary {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} (nonlinOp : (ι → ℝ) → (ι → ℝ))
    {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) {dx dt θ : ℝ} (hdt : dt ≠ 0)
    (hM : IsUnit (semiImplicitDiagMatrix a d p dx dt θ)) (u_t bNext u : ι → ℝ) :
    imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext u = u ↔
      G *ᵥ ((1 / dt) • (u - u_t)) =
        G *ᵥ (θ • spatialOp D a p dx u + (1 - θ) • spatialOp D a p dx u_t + nonlinOp u_t) ∧
      (1 - G) *ᵥ u = (1 - G) *ᵥ bNext := by
  set M := semiImplicitDiagMatrix a d p dx dt θ
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hMG : M * G = G * M := by
    obtain ⟨g, _, rfl⟩ := isBinaryMask_iff.mp hG
    rw [show M = Matrix.diagonal (semiImplicitDiagEntry a d p dx dt θ) from
      semiImplicitDiagMatrix_eq_diagonal a d p dx dt θ,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext x; exact mul_comm _ _
  set q := (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * offDiagStencil (D i) (d i)) *ᵥ u +
    imexTildeC D a d p nonlinOp dx dt θ u_t
  have hMrhs : M *ᵥ q = ((θ * dt) • ∑ i : Fin N,
      (1 / dx ^ p i) • (Matrix.diagonal (a i) * offDiagStencil (D i) (d i))) *ᵥ u +
      imexRhsSource D a p nonlinOp dx dt θ u_t := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Finset.mul_sum, imexTildeC_def,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
    congr 2; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [semiImplicitLambda_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hdet, Matrix.one_mul, smul_mul_assoc, smul_smul]; congr 1; ring
  have hstep : imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext u =
      G *ᵥ q + (1 - G) *ᵥ bNext := by
    rw [imexSemiImplicitIter_apply, semiImplicitIterMatrix_def, imexIterConst_def,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  have hproj : ∀ w : ι → ℝ, w = u ↔ G *ᵥ w = G *ᵥ u ∧ (1 - G) *ᵥ w = (1 - G) *ᵥ u := fun w ↦
    ⟨fun hw ↦ ⟨hw ▸ rfl, hw ▸ rfl⟩, fun ⟨h1, h2⟩ ↦ by
      have hs : ∀ v : ι → ℝ, G *ᵥ v + (1 - G) *ᵥ v = v := fun v ↦ by
        rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
      rw [← hs w, h1, h2, hs u]⟩
  have hbdry : (1 - G) *ᵥ imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext u =
      (1 - G) *ᵥ bNext := by
    rw [hstep, Matrix.mulVec_add, Matrix.mulVec_mulVec, hG.one_sub_mul_self, Matrix.zero_mulVec,
      zero_add, Matrix.mulVec_mulVec, hG.one_sub.mul_self]
  rw [hproj, hbdry, eq_comm (b := (1 - G) *ᵥ u)]
  refine and_congr_left fun _ ↦ ?_
  rw [hstep, Matrix.mulVec_add, Matrix.mulVec_mulVec, hG.mul_self, Matrix.mulVec_mulVec,
    hG.mul_one_sub, Matrix.zero_mulVec, add_zero]
  have hint : G *ᵥ q = G *ᵥ u ↔ G *ᵥ (M *ᵥ u) = G *ᵥ (M *ᵥ q) := ⟨fun hGq ↦ by
    have h := congr_arg (M *ᵥ ·) hGq.symm
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMG, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec] at h, fun hGM ↦ by
    have hMc : M *ᵥ (G *ᵥ u) = M *ᵥ (G *ᵥ q) := by
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMG, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    have hinv := congr_arg (M⁻¹ *ᵥ ·) hMc.symm
    rwa [Matrix.mulVec_mulVec (G *ᵥ q) M⁻¹ M, Matrix.mulVec_mulVec (G *ᵥ u) M⁻¹ M,
      Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec, Matrix.one_mulVec] at hinv⟩
  rw [hint, hMrhs]; obtain ⟨g, _, rfl⟩ := isBinaryMask_iff.mp hG
  simp_rw [funext_iff, Matrix.mulVec_diagonal]; refine forall_congr' fun x ↦ ?_
  by_cases hgx : g x = 0
  · simp [hgx]
  · simp only [mul_eq_mul_left_iff, hgx, or_false]
    exact (imex_coord_iff D a d p nonlinOp hdt u_t u x).symm

/-- General trainable IMEX semi-implicit neural iterator parameterized by correction maps `H`. -/
noncomputable def imexNeuralMapIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) (H : Fin N → (ι → ℝ) → (ι → ℝ)) (u : ι → ℝ) : ι → ℝ :=
  imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext u + G *ᵥ ∑ i : Fin N,
    semiImplicitLambda a d p dx dt θ i *ᵥ
      H i (imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext u - u)
theorem imexNeuralMapIter_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) (H : Fin N → (ι → ℝ) → (ι → ℝ)) (u : ι → ℝ) :
    imexNeuralMapIter D a d p nonlinOp G dx dt θ u_t bNext H u =
      imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext u + G *ᵥ ∑ i : Fin N,
        semiImplicitLambda a d p dx dt θ i *ᵥ
          H i (imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext u - u) := rfl

/-- Constant shift vector `k_imex + (G * ∑ i, semiImplicitLambda ... i * H i) *ᵥ k_imex` of the
linear IMEX neural iterator. -/
noncomputable def imexNeuralIterConst (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ)
    (dx dt θ : ℝ) (u_t bNext : ι → ℝ) (H : Fin N → Matrix ι ι ℝ) : ι → ℝ :=
  imexIterConst D a d p nonlinOp G dx dt θ u_t bNext +
    (G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i) *ᵥ
      imexIterConst D a d p nonlinOp G dx dt θ u_t bNext
theorem imexNeuralIterConst_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) (H : Fin N → Matrix ι ι ℝ) :
    imexNeuralIterConst D a d p nonlinOp G dx dt θ u_t bNext H =
      imexIterConst D a d p nonlinOp G dx dt θ u_t bNext +
        (G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i) *ᵥ
          imexIterConst D a d p nonlinOp G dx dt θ u_t bNext := rfl
@[simp, grind =] theorem imexNeuralIterConst_zero_nonlin (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) (H : Fin N → Matrix ι ι ℝ) :
    imexNeuralIterConst D a d p 0 G dx dt θ u_t bNext H =
      neuralIterConst D a d p G dx dt θ u_t bNext H := by
  simp [imexNeuralIterConst_def, neuralIterConst_def]
@[simp, grind =] theorem imexNeuralIterConst_zero (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ)
    (dx dt θ : ℝ) (u_t bNext : ι → ℝ) :
    imexNeuralIterConst D a d p nonlinOp G dx dt θ u_t bNext 0 =
      imexIterConst D a d p nonlinOp G dx dt θ u_t bNext := by simp [imexNeuralIterConst_def]

/-- Linear IMEX neural iterator specializing `imexNeuralMapIter` to `fun i w ↦ H i *ᵥ w`. -/
noncomputable def imexNeuralIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) (H : Fin N → Matrix ι ι ℝ) (u : ι → ℝ) : ι → ℝ :=
  imexNeuralMapIter D a d p nonlinOp G dx dt θ u_t bNext (fun i w ↦ H i *ᵥ w) u
theorem imexNeuralIter_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) (H : Fin N → Matrix ι ι ℝ) (u : ι → ℝ) :
    imexNeuralIter D a d p nonlinOp G dx dt θ u_t bNext H u =
      imexNeuralMapIter D a d p nonlinOp G dx dt θ u_t bNext (fun i w ↦ H i *ᵥ w) u := rfl

/-- Affine representation `imexNeuralIter ... H u = neuralIterMatrix ... H *ᵥ u +
imexNeuralIterConst ... H`, with linear part `neuralIterMatrix` independent of `nonlinOp`. -/
theorem imexNeuralIter_eq_affineIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) (H : Fin N → Matrix ι ι ℝ) (u : ι → ℝ) :
    imexNeuralIter D a d p nonlinOp G dx dt θ u_t bNext H u =
      affineIter (neuralIterMatrix D a d p G dx dt θ H)
        (imexNeuralIterConst D a d p nonlinOp G dx dt θ u_t bNext H) u := by
  set L := semiImplicitIterMatrix D a d p G dx dt θ
  set k := imexIterConst D a d p nonlinOp G dx dt θ u_t bNext
  rw [imexNeuralIter_def, imexNeuralMapIter_def, imexSemiImplicitIter_apply, affineIter_apply,
    neuralIterMatrix_def, imexNeuralIterConst_def]
  have hw : L *ᵥ u + k - u = (L - 1) *ᵥ u + k := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have hsum : (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i *ᵥ (H i *ᵥ (L *ᵥ u + k - u))) =
      (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i * (L - 1)) *ᵥ u +
        (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i) *ᵥ k := by
    rw [hw, sum_mulVec_imex_aux, sum_mulVec_imex_aux, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec]
  rw [hsum, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.add_mulVec]; abel

@[simp, grind =] theorem imexNeuralIter_zero_nonlin (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) :
    imexNeuralIter D a d p 0 G dx dt θ u_t bNext H = neuralIter D a d p G dx dt θ u_t bNext H := by
  ext u x
  rw [imexNeuralIter_eq_affineIter, neuralIter_eq_affineIter, imexNeuralIterConst_zero_nonlin]
@[simp, grind =] theorem imexNeuralIter_zero (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ)
    (dx dt θ : ℝ) (u_t bNext u : ι → ℝ) :
    imexNeuralIter D a d p nonlinOp G dx dt θ u_t bNext 0 u =
      imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext u := by
  rw [imexNeuralIter_eq_affineIter, neuralIterMatrix_zero, imexNeuralIterConst_zero,
    ← imexSemiImplicitIter_def]

/-- Fixed-point preservation for `imexNeuralMapIter` whenever `∀ i, H i 0 = 0`. -/
theorem imexNeuralMapIter_fixedPt_of_imexSemiImplicitIter_fixedPt {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {nonlinOp : (ι → ℝ) → (ι → ℝ)}
    {G : Matrix ι ι ℝ} {dx dt θ : ℝ} {u_t bNext uStar : ι → ℝ}
    {H : Fin N → (ι → ℝ) → (ι → ℝ)} (hH : ∀ i : Fin N, H i 0 = 0)
    (hfix : imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext uStar = uStar) :
    imexNeuralMapIter D a d p nonlinOp G dx dt θ u_t bNext H uStar = uStar := by
  rw [imexNeuralMapIter_def, hfix, sub_self]
  have hzero : (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i *ᵥ H i 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hH i, Matrix.mulVec_zero]
  rw [hzero, Matrix.mulVec_zero, add_zero]

/-- Every fixed point `uStar` of `imexSemiImplicitIter` is also a fixed point of `imexNeuralIter`.
-/
theorem imexNeuralIter_fixedPt_of_imexSemiImplicitIter_fixedPt {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {nonlinOp : (ι → ℝ) → (ι → ℝ)}
    {G : Matrix ι ι ℝ} {dx dt θ : ℝ} {u_t bNext uStar : ι → ℝ} (H : Fin N → Matrix ι ι ℝ)
    (hfix : imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext uStar = uStar) :
    imexNeuralIter D a d p nonlinOp G dx dt θ u_t bNext H uStar = uStar :=
  imexNeuralMapIter_fixedPt_of_imexSemiImplicitIter_fixedPt (fun i ↦ Matrix.mulVec_zero (H i)) hfix

/-- Around any fixed point `uStar` of `imexSemiImplicitIter`, `imexNeuralIter` is a valid iterator
with limit `uStar` if and only if `(neuralIterMatrix D a d p G dx dt θ H).perronRoot < 1`. -/
theorem isValidIterator_imexNeuralIter_iff_perronRoot_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {nonlinOp : (ι → ℝ) → (ι → ℝ)}
    {G : Matrix ι ι ℝ} {dx dt θ : ℝ} {u_t bNext uStar : ι → ℝ} (H : Fin N → Matrix ι ι ℝ)
    (hfix : imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext uStar = uStar) :
    IsValidIterator (imexNeuralIter D a d p nonlinOp G dx dt θ u_t bNext H) uStar ↔
      (neuralIterMatrix D a d p G dx dt θ H).perronRoot < 1 := by
  have hfn := funext (imexNeuralIter_eq_affineIter D a d p nonlinOp G dx dt θ u_t bNext H)
  have hfix' : affineIter (neuralIterMatrix D a d p G dx dt θ H)
      (imexNeuralIterConst D a d p nonlinOp G dx dt θ u_t bNext H) uStar = uStar := by
    rw [← hfn]; exact imexNeuralIter_fixedPt_of_imexSemiImplicitIter_fixedPt H hfix
  rw [hfn, isValidIterator_affineIter_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfix', h⟩⟩

/-- Two-step equivalence of the IMEX neural iterator: choosing `H i = offDiagStencil (D i) (d i)`
makes one step of `imexNeuralIter` identical to `(imexSemiImplicitIter ...)^[2]`. -/
theorem imexNeuralIter_offDiagStencil_eq_iterate_two (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ))
    (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext u : ι → ℝ) :
    imexNeuralIter D a d p nonlinOp G dx dt θ u_t bNext (fun i ↦ offDiagStencil (D i) (d i)) u =
      (imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext)^[2] u := by
  have hc : imexNeuralIterConst D a d p nonlinOp G dx dt θ u_t bNext
      (fun i ↦ offDiagStencil (D i) (d i)) = semiImplicitIterMatrix D a d p G dx dt θ *ᵥ
        imexIterConst D a d p nonlinOp G dx dt θ u_t bNext +
          imexIterConst D a d p nonlinOp G dx dt θ u_t bNext := by
    rw [imexNeuralIterConst_def, ← semiImplicitIterMatrix_def, add_comm]
  rw [imexNeuralIter_eq_affineIter, neuralIterMatrix_offDiagStencil, hc, affineIter_apply,
    Function.iterate_succ_apply', Function.iterate_one, imexSemiImplicitIter_apply,
    imexSemiImplicitIter_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← sq, add_assoc]

private lemma isValidIterator_imexNeuralIter_of_l2_opNorm_lt_one_aux
    {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ}
    (nonlinOp : (ι → ℝ) → (ι → ℝ)) {G : Matrix ι ι ℝ} {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ}
    (hL : ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1)
    (hL' : ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1) (u_t bNext : ι → ℝ) :
    IsValidIterator (imexNeuralIter D a d p nonlinOp G dx dt θ u_t bNext H)
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        imexIterConst D a d p nonlinOp G dx dt θ u_t bNext) := by
  have hPsi := isValidIterator_affineIter_inv_one_sub ((perronRoot_le_l2_opNorm _).trans_lt hL)
    (imexIterConst D a d p nonlinOp G dx dt θ u_t bNext)
  have hfix : imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        imexIterConst D a d p nonlinOp G dx dt θ u_t bNext) =
      (1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        imexIterConst D a d p nonlinOp G dx dt θ u_t bNext := by
    rw [imexSemiImplicitIter_def]; exact (isValidIterator_iff.mp hPsi).1
  exact (isValidIterator_imexNeuralIter_iff_perronRoot_lt_one H hfix).mpr
    ((perronRoot_le_l2_opNorm _).trans_lt hL')

/-- Quantitative small-time-step validity of `imexSemiImplicitIter`: for `dx > 0`,
`θ ∈ Set.Ioc 0 1`, and binary mask `G`, there exists `dt₀ > 0` such that for all
`dt ∈ Set.Ioo 0 dt₀`, `semiImplicitDiagMatrix` is nonsingular, `‖semiImplicitIterMatrix ...‖ < 1`,
and `imexSemiImplicitIter` is a valid fixed-point iterator. -/
theorem exists_dt_pos_forall_lt_imexSemiImplicitIter_valid (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ))
    {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) (u_t bNext : ι → ℝ) {dx θ : ℝ} (hdx : 0 < dx)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ dt₀ > 0, ∀ dt ∈ Set.Ioo (0 : ℝ) dt₀,
      IsUnit (semiImplicitDiagMatrix a d p dx dt θ) ∧
        (∀ i : Fin N,
          ‖semiImplicitLambda a d p dx dt θ i‖ * (∑ j : Fin N, ‖offDiagStencil (D j) (d j)‖) < 1) ∧
        ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1 ∧
        IsValidIterator (imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext)
          ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
            imexIterConst D a d p nonlinOp G dx dt θ u_t bNext) ∧
        HasValidFixedPoint (imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext) := by
  obtain ⟨dt₀, hdt₀_pos, hdt₀⟩ :=
    exists_dt_pos_forall_lt_semiImplicitIter_valid D a d p hG 0 0 hdx hθ
  refine ⟨dt₀, hdt₀_pos, fun dt hdt ↦ ?_⟩
  obtain ⟨hM, hLam, hnorm_L, _⟩ := hdt₀ dt hdt
  have hvalid : IsValidIterator (imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext)
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        imexIterConst D a d p nonlinOp G dx dt θ u_t bNext) := by
    rw [imexSemiImplicitIter_def]
    exact isValidIterator_affineIter_inv_one_sub ((perronRoot_le_l2_opNorm _).trans_lt hnorm_L) _
  exact ⟨hM, hLam, hnorm_L, hvalid, ⟨_, hvalid⟩⟩

/-- Reciprocal $H$-adjusted step-size validity theorem for `imexNeuralIter`: when `G` is a binary
boundary mask, `0 < neuralAdjustedStencilSum D d H`, and
`‖Λ i‖ < 1 / neuralAdjustedStencilSum D d H` for all `i`, `imexNeuralIter` is a valid iterator
converging to `(1 - L)⁻¹ *ᵥ imexIterConst ...` for every explicit nonlinear operator `nonlinOp`. -/
theorem isValidIterator_imexNeuralIter_of_lambda_lt_inv_adjusted {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} (nonlinOp : (ι → ℝ) → (ι → ℝ))
    {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ}
    (hPos : 0 < neuralAdjustedStencilSum D d H)
    (hLam : ∀ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ <
      1 / neuralAdjustedStencilSum D d H) (u_t bNext : ι → ℝ) :
    IsValidIterator (imexNeuralIter D a d p nonlinOp G dx dt θ u_t bNext H)
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        imexIterConst D a d p nonlinOp G dx dt θ u_t bNext) := by
  obtain ⟨hL_lt, hL'_lt⟩ := l2_opNorm_lt_one_of_lambda_mul_adjusted_lt_one hG
    fun i ↦ (lt_div_iff₀ hPos).mp (hLam i)
  exact isValidIterator_imexNeuralIter_of_l2_opNorm_lt_one_aux nonlinOp hL_lt hL'_lt u_t bNext

/-- Full IMEX parameter generalization across PDE coefficients `a`, explicit nonlinear operator
`nonlinOp`, initial state `u_t`, Dirichlet boundary data `bNext`, and discretization parameters
`(dx, dt, θ)` under `‖Λ i‖ < 1 / neuralAdjustedStencilSum D d H`. -/
theorem isValidIterator_imexNeuralIter_generalize_params {D : Fin N → Matrix ι ι ℝ}
    {d : Fin N → ℝ} {p : Fin N → ℕ} (nonlinOp : (ι → ℝ) → (ι → ℝ)) {G : Matrix ι ι ℝ}
    (hG : IsBinaryMask G) {H : Fin N → Matrix ι ι ℝ} (hPos : 0 < neuralAdjustedStencilSum D d H)
    (a : Fin N → ι → ℝ) {dx dt θ : ℝ} (hdt : dt ≠ 0)
    (hM : IsUnit (semiImplicitDiagMatrix a d p dx dt θ))
    (hLam : ∀ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ <
      1 / neuralAdjustedStencilSum D d H) (u_t bNext : ι → ℝ) :
    let uStar := (1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
      imexIterConst D a d p nonlinOp G dx dt θ u_t bNext
    IsValidIterator (imexNeuralIter D a d p nonlinOp G dx dt θ u_t bNext H) uStar ∧
      G *ᵥ ((1 / dt) • (uStar - u_t)) =
        G *ᵥ (θ • spatialOp D a p dx uStar + (1 - θ) • spatialOp D a p dx u_t + nonlinOp u_t) ∧
      (1 - G) *ᵥ uStar = (1 - G) *ᵥ bNext := by
  intro uStar
  obtain ⟨hL_lt, _⟩ := l2_opNorm_lt_one_of_lambda_mul_adjusted_lt_one hG
    fun i ↦ (lt_div_iff₀ hPos).mp (hLam i)
  have hPsi := isValidIterator_affineIter_inv_one_sub ((perronRoot_le_l2_opNorm _).trans_lt hL_lt)
    (imexIterConst D a d p nonlinOp G dx dt θ u_t bNext)
  have hfix : imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext uStar = uStar := by
    rw [imexSemiImplicitIter_def]; exact (isValidIterator_iff.mp hPsi).1
  have hPDE :=
    (imexSemiImplicitIter_fixedPt_iff_pde_and_boundary nonlinOp hG hdt hM u_t bNext uStar).mp hfix
  exact ⟨isValidIterator_imexNeuralIter_of_lambda_lt_inv_adjusted nonlinOp hG hPos hLam u_t bNext,
    hPDE.1, hPDE.2⟩

end ImexScheme

/-! ### 2. Multi-step temporal rollouts, training losses, and asymptotic exactness -/

private lemma tendsto_sum_finset_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (nhds 0)) :
    Tendsto (fun m : ℕ ↦ ∑ a ∈ s, f a m) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

section RolloutLoss

variable {ι : Type*} [Fintype ι]

/-- Temporal rollout loss `(1 / T) * ∑ t ∈ Finset.Icc 1 T, ‖WithLp.toLp 2 (uRoll t - uRef t)‖`
averaging the Euclidean `L²` norm error over time steps `1, ..., T`. -/
noncomputable def rolloutLoss (T : ℕ) (uRoll uRef : ℕ → ι → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖WithLp.toLp 2 (uRoll t - uRef t)‖
theorem rolloutLoss_def (T : ℕ) (uRoll uRef : ℕ → ι → ℝ) : rolloutLoss T uRoll uRef =
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖WithLp.toLp 2 (uRoll t - uRef t)‖ := rfl

/-- `rolloutLoss` is always nonnegative. -/
theorem rolloutLoss_nonneg (T : ℕ) (uRoll uRef : ℕ → ι → ℝ) : 0 ≤ rolloutLoss T uRoll uRef :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- For `0 < T`, `rolloutLoss T uRoll uRef = 0` iff `uRoll t = uRef t` for all `t ∈ Icc 1 T`. -/
theorem rolloutLoss_eq_zero_iff {T : ℕ} (hT : 0 < T) (uRoll uRef : ℕ → ι → ℝ) :
    rolloutLoss T uRoll uRef = 0 ↔ ∀ t ∈ Finset.Icc 1 T, uRoll t = uRef t := by
  rw [rolloutLoss_def, mul_eq_zero, or_iff_right (one_div_ne_zero (Nat.cast_ne_zero.mpr hT.ne')),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  rw [norm_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero]

/-- Mean squared temporal rollout loss
`(1 / T) * ∑ t ∈ Finset.Icc 1 T, ‖WithLp.toLp 2 (uRoll t - uRef t)‖ ^ 2`. -/
noncomputable def rolloutMSELoss (T : ℕ) (uRoll uRef : ℕ → ι → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖WithLp.toLp 2 (uRoll t - uRef t)‖ ^ 2
theorem rolloutMSELoss_def (T : ℕ) (uRoll uRef : ℕ → ι → ℝ) : rolloutMSELoss T uRoll uRef =
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖WithLp.toLp 2 (uRoll t - uRef t)‖ ^ 2 := rfl

/-- `rolloutMSELoss` is always nonnegative. -/
theorem rolloutMSELoss_nonneg (T : ℕ) (uRoll uRef : ℕ → ι → ℝ) : 0 ≤ rolloutMSELoss T uRoll uRef :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < T`, `rolloutMSELoss T uRoll uRef = 0` iff `uRoll t = uRef t` for all `t ∈ Icc 1 T`. -/
theorem rolloutMSELoss_eq_zero_iff {T : ℕ} (hT : 0 < T) (uRoll uRef : ℕ → ι → ℝ) :
    rolloutMSELoss T uRoll uRef = 0 ↔ ∀ t ∈ Finset.Icc 1 T, uRoll t = uRef t := by
  rw [rolloutMSELoss_def, mul_eq_zero, or_iff_right (one_div_ne_zero (Nat.cast_ne_zero.mpr hT.ne')),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  rw [sq_eq_zero_iff, norm_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero]

private lemma tendsto_l2Norm_sub_zero {w : ℕ → ι → ℝ} {v : ι → ℝ}
    (hw : Tendsto w atTop (nhds v)) :
    Tendsto (fun m : ℕ ↦ ‖WithLp.toLp 2 (w m - v)‖) atTop (nhds 0) := by
  have hcont : Continuous (fun u : ι → ℝ ↦ ‖WithLp.toLp 2 u‖) := by
    simp_rw [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]; fun_prop
  have hsub : Tendsto (fun m : ℕ ↦ w m - v) atTop (nhds 0) := by
    simpa only [sub_self] using hw.sub_const v
  have h0 : ‖WithLp.toLp 2 (0 : ι → ℝ)‖ = 0 := by simp
  exact h0 ▸ (hcont.tendsto 0).comp hsub

private lemma tendsto_rolloutLoss_of_tendsto (T : ℕ) {uRoll : ℕ → ℕ → ι → ℝ} {uRef : ℕ → ι → ℝ}
    (hconv : ∀ t ∈ Finset.Icc 1 T, Tendsto (fun m : ℕ ↦ uRoll m t) atTop (nhds (uRef t))) :
    Tendsto (fun m : ℕ ↦ rolloutLoss T (uRoll m) uRef) atTop (nhds 0) := by
  simp_rw [rolloutLoss_def]
  simpa only [mul_zero] using (tendsto_sum_finset_zero (Finset.Icc 1 T) fun t ht ↦
    tendsto_l2Norm_sub_zero (hconv t ht)).const_mul (1 / (T : ℝ))

private lemma tendsto_rolloutMSELoss_of_tendsto (T : ℕ) {uRoll : ℕ → ℕ → ι → ℝ} {uRef : ℕ → ι → ℝ}
    (hconv : ∀ t ∈ Finset.Icc 1 T, Tendsto (fun m : ℕ ↦ uRoll m t) atTop (nhds (uRef t))) :
    Tendsto (fun m : ℕ ↦ rolloutMSELoss T (uRoll m) uRef) atTop (nhds 0) := by
  simp_rw [rolloutMSELoss_def]
  have hsum := tendsto_sum_finset_zero (Finset.Icc 1 T) fun t ht ↦ by
    simpa only [zero_pow two_ne_zero] using (tendsto_l2Norm_sub_zero (hconv t ht)).pow 2
  simpa only [mul_zero] using hsum.const_mul (1 / (T : ℝ))

private lemma continuous_mulVec_pair :
    Continuous (fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ p.1 *ᵥ p.2) := by
  refine continuous_pi fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop

end RolloutLoss

section MultiStepRollout

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- Multi-step temporal rollout `Φ_H^{t, m}(u₀)` of the linear IMEX neural solver: starting from
`u₀` at `t = 0`, each outer step `t + 1` applies `m` inner iterations of `imexNeuralIter`. -/
noncomputable def multiStepImexNeuralRollout (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ)
    (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ) (H : Fin N → Matrix ι ι ℝ) (m : ℕ) (u₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => u₀
  | t + 1 => (imexNeuralIter D a d p nonlinOp G dx dt θ
      (multiStepImexNeuralRollout D a d p nonlinOp G dx dt θ bSeq H m u₀ t) (bSeq t) H)^[m]
      (multiStepImexNeuralRollout D a d p nonlinOp G dx dt θ bSeq H m u₀ t)
@[simp, grind =] theorem multiStepImexNeuralRollout_zero (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ))
    (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ) (H : Fin N → Matrix ι ι ℝ) (m : ℕ)
    (u₀ : ι → ℝ) : multiStepImexNeuralRollout D a d p nonlinOp G dx dt θ bSeq H m u₀ 0 = u₀ := rfl
@[simp, grind =] theorem multiStepImexNeuralRollout_succ (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ))
    (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ) (H : Fin N → Matrix ι ι ℝ) (m : ℕ)
    (u₀ : ι → ℝ) (t : ℕ) :
    multiStepImexNeuralRollout D a d p nonlinOp G dx dt θ bSeq H m u₀ (t + 1) =
      (imexNeuralIter D a d p nonlinOp G dx dt θ
        (multiStepImexNeuralRollout D a d p nonlinOp G dx dt θ bSeq H m u₀ t) (bSeq t) H)^[m]
        (multiStepImexNeuralRollout D a d p nonlinOp G dx dt θ bSeq H m u₀ t) := rfl

/-- Multi-step temporal rollout `Φ_H^{t, m}(u₀)` for linear PDEs (`nonlinOp = 0`). -/
noncomputable def multiStepNeuralRollout (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (m : ℕ) (u₀ : ι → ℝ) (t : ℕ) : ι → ℝ :=
  multiStepImexNeuralRollout D a d p 0 G dx dt θ bSeq H m u₀ t
theorem multiStepNeuralRollout_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ) (H : Fin N → Matrix ι ι ℝ)
    (m : ℕ) (u₀ : ι → ℝ) (t : ℕ) : multiStepNeuralRollout D a d p G dx dt θ bSeq H m u₀ t =
      multiStepImexNeuralRollout D a d p 0 G dx dt θ bSeq H m u₀ t := rfl
@[simp, grind =] theorem multiStepNeuralRollout_zero (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (m : ℕ) (u₀ : ι → ℝ) :
    multiStepNeuralRollout D a d p G dx dt θ bSeq H m u₀ 0 = u₀ := rfl
@[simp, grind =] theorem multiStepNeuralRollout_succ (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (m : ℕ) (u₀ : ι → ℝ) (t : ℕ) :
    multiStepNeuralRollout D a d p G dx dt θ bSeq H m u₀ (t + 1) =
      (neuralIter D a d p G dx dt θ (multiStepNeuralRollout D a d p G dx dt θ bSeq H m u₀ t)
        (bSeq t) H)^[m] (multiStepNeuralRollout D a d p G dx dt θ bSeq H m u₀ t) := by
  simp [multiStepNeuralRollout_def]

/-- Exact IMEX semi-implicit reference trajectory `u_t^*`, mapping `0 ↦ u₀` and advancing each
outer step `t + 1` to `(1 - L)⁻¹ *ᵥ imexIterConst ... u_t^* (bSeq t)`. -/
noncomputable def imexReferenceTrajectory (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ)) (G : Matrix ι ι ℝ)
    (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ) (u₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => u₀
  | t + 1 => (1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ imexIterConst D a d p nonlinOp G
      dx dt θ (imexReferenceTrajectory D a d p nonlinOp G dx dt θ bSeq u₀ t) (bSeq t)
@[simp, grind =] theorem imexReferenceTrajectory_zero (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ))
    (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ) (u₀ : ι → ℝ) :
    imexReferenceTrajectory D a d p nonlinOp G dx dt θ bSeq u₀ 0 = u₀ := rfl
@[simp, grind =] theorem imexReferenceTrajectory_succ (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (nonlinOp : (ι → ℝ) → (ι → ℝ))
    (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ) (u₀ : ι → ℝ) (t : ℕ) :
    imexReferenceTrajectory D a d p nonlinOp G dx dt θ bSeq u₀ (t + 1) =
      (1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ imexIterConst D a d p nonlinOp G dx dt θ
        (imexReferenceTrajectory D a d p nonlinOp G dx dt θ bSeq u₀ t) (bSeq t) := rfl

/-- Exact semi-implicit reference trajectory `u_t^*` for linear PDEs (`nonlinOp = 0`). -/
noncomputable def referenceTrajectory (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ)
    (u₀ : ι → ℝ) (t : ℕ) : ι → ℝ := imexReferenceTrajectory D a d p 0 G dx dt θ bSeq u₀ t
theorem referenceTrajectory_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ) (u₀ : ι → ℝ) (t : ℕ) :
    referenceTrajectory D a d p G dx dt θ bSeq u₀ t =
      imexReferenceTrajectory D a d p 0 G dx dt θ bSeq u₀ t := rfl
@[simp, grind =] theorem referenceTrajectory_zero (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ)
    (u₀ : ι → ℝ) : referenceTrajectory D a d p G dx dt θ bSeq u₀ 0 = u₀ := rfl
@[simp, grind =] theorem referenceTrajectory_succ (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bSeq : ℕ → ι → ℝ)
    (u₀ : ι → ℝ) (t : ℕ) : referenceTrajectory D a d p G dx dt θ bSeq u₀ (t + 1) =
      (1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ semiImplicitIterConst D a d p G dx dt θ
        (referenceTrajectory D a d p G dx dt θ bSeq u₀ t) (bSeq t) := by
  simp [referenceTrajectory_def]

/-- Whenever `(semiImplicitIterMatrix ...).perronRoot < 1`, `G` is a binary boundary mask, `dt ≠ 0`,
and `semiImplicitDiagMatrix` is nonsingular, every outer step `t + 1` of `imexReferenceTrajectory`
solves the interior IMEX equation and satisfies the Dirichlet boundary condition `bSeq t`. -/
theorem imexReferenceTrajectory_succ_pde_and_boundary {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} (nonlinOp : (ι → ℝ) → (ι → ℝ))
    {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) {dx dt θ : ℝ} (hdt : dt ≠ 0)
    (hM : IsUnit (semiImplicitDiagMatrix a d p dx dt θ))
    (hL : (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot < 1)
    (bSeq : ℕ → ι → ℝ) (u₀ : ι → ℝ) (t : ℕ) :
    let uRef := imexReferenceTrajectory D a d p nonlinOp G dx dt θ bSeq u₀
    G *ᵥ ((1 / dt) • (uRef (t + 1) - uRef t)) =
      G *ᵥ (θ • spatialOp D a p dx (uRef (t + 1)) +
        (1 - θ) • spatialOp D a p dx (uRef t) + nonlinOp (uRef t)) ∧
    (1 - G) *ᵥ uRef (t + 1) = (1 - G) *ᵥ bSeq t := by
  intro uRef
  have hPsi := isValidIterator_affineIter_inv_one_sub hL
    (imexIterConst D a d p nonlinOp G dx dt θ (uRef t) (bSeq t))
  have hfix : imexSemiImplicitIter D a d p nonlinOp G dx dt θ (uRef t) (bSeq t) (uRef (t + 1)) =
      uRef (t + 1) := by rw [imexSemiImplicitIter_def]; exact (isValidIterator_iff.mp hPsi).1
  exact (imexSemiImplicitIter_fixedPt_iff_pde_and_boundary nonlinOp hG hdt hM (uRef t) (bSeq t)
    (uRef (t + 1))).mp hfix

private lemma continuous_imexNeuralIterConst (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) {nonlinOp : (ι → ℝ) → (ι → ℝ)} (hCont : Continuous nonlinOp)
    (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (bNext : ι → ℝ) (H : Fin N → Matrix ι ι ℝ) :
    Continuous (fun u : ι → ℝ ↦ imexNeuralIterConst D a d p nonlinOp G dx dt θ u bNext H) := by
  have hmv : ∀ M : Matrix ι ι ℝ, Continuous (fun v : ι → ℝ ↦ M *ᵥ v) := fun M ↦
    continuous_mulVec_pair.comp (continuous_const.prodMk continuous_id)
  have hrhs : Continuous (fun u : ι → ℝ ↦ imexRhsSource D a p nonlinOp dx dt θ u) := by
    simp_rw [imexRhsSource_def, semiImplicitRhsSource_def]; exact (hmv _).add (hCont.const_smul dt)
  have hconst : Continuous (fun u : ι → ℝ ↦ imexIterConst D a d p nonlinOp G dx dt θ u bNext) := by
    simp_rw [imexIterConst_def, imexTildeC_def]
    exact ((hmv G).comp ((hmv _).comp hrhs)).add continuous_const
  simp_rw [imexNeuralIterConst_def]; exact hconst.add ((hmv _).comp hconst)

/-- Multi-step temporal rollout asymptotic exactness for IMEX PDEs: if both `semiImplicitIterMatrix`
and `neuralIterMatrix` have real spectral radius strictly below `1` and `nonlinOp` is continuous,
then at every outer step `t : ℕ`, `multiStepImexNeuralRollout ... m u₀ t` converges as `m → ∞` to
`imexReferenceTrajectory ... u₀ t`. -/
theorem tendsto_multiStepImexNeuralRollout {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ}
    {d : Fin N → ℝ} {p : Fin N → ℕ} {nonlinOp : (ι → ℝ) → (ι → ℝ)} {G : Matrix ι ι ℝ}
    {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ}
    (hL : (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot < 1)
    (hL' : (neuralIterMatrix D a d p G dx dt θ H).perronRoot < 1)
    (hCont : Continuous nonlinOp) (bSeq : ℕ → ι → ℝ) (u₀ : ι → ℝ) (t : ℕ) :
    Tendsto (fun m : ℕ ↦ multiStepImexNeuralRollout D a d p nonlinOp G dx dt θ bSeq H m u₀ t)
      atTop (nhds (imexReferenceTrajectory D a d p nonlinOp G dx dt θ bSeq u₀ t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [multiStepImexNeuralRollout_succ, imexReferenceTrajectory_succ]
    set L := semiImplicitIterMatrix D a d p G dx dt θ
    set L' := neuralIterMatrix D a d p G dx dt θ H
    set uStar_t := imexReferenceTrajectory D a d p nonlinOp G dx dt θ bSeq u₀ t
    set uStar_next := (1 - L)⁻¹ *ᵥ imexIterConst D a d p nonlinOp G dx dt θ uStar_t (bSeq t)
    set cStar := imexNeuralIterConst D a d p nonlinOp G dx dt θ uStar_t (bSeq t) H
    let uRoll m := multiStepImexNeuralRollout D a d p nonlinOp G dx dt θ bSeq H m u₀ t
    let cSeq m := imexNeuralIterConst D a d p nonlinOp G dx dt θ (uRoll m) (bSeq t) H
    have hPsi_fix : imexSemiImplicitIter D a d p nonlinOp G dx dt θ uStar_t (bSeq t) uStar_next =
        uStar_next := by
      rw [imexSemiImplicitIter_def]
      exact (isValidIterator_iff.mp (isValidIterator_affineIter_inv_one_sub hL _)).1
    have hPhi_fix : affineIter L' cStar uStar_next = uStar_next := by
      rw [← imexNeuralIter_eq_affineIter]
      exact imexNeuralIter_fixedPt_of_imexSemiImplicitIter_fixedPt H hPsi_fix
    have hTarget_eq : (1 - L')⁻¹ *ᵥ cStar = uStar_next :=
      ((isValidIterator_affineIter_inv_one_sub hL' cStar).eq_of_fixedPt hPhi_fix).symm
    have hcm : Tendsto cSeq atTop (nhds cStar) :=
      ((continuous_imexNeuralIterConst D a d p hCont G dx dt θ (bSeq t) H).tendsto uStar_t).comp ih
    have hinv_cont : Continuous (fun v : ι → ℝ ↦ (1 - L')⁻¹ *ᵥ v) :=
      continuous_mulVec_pair.comp (continuous_const.prodMk continuous_id)
    have hzm : Tendsto (fun m : ℕ ↦ (1 - L')⁻¹ *ᵥ cSeq m) atTop (nhds uStar_next) := by
      rw [← hTarget_eq]; exact (hinv_cont.tendsto cStar).comp hcm
    have hpow := (tendsto_pow_atTop_nhds_zero_iff_perronRoot_lt_one L').mpr hL'
    have herr : Tendsto (fun m : ℕ ↦ (L' ^ m) *ᵥ (uRoll m - (1 - L')⁻¹ *ᵥ cSeq m))
        atTop (nhds 0) := by
      simpa only [Function.comp_def, Matrix.zero_mulVec] using
        (continuous_mulVec_pair.tendsto (0, uStar_t - uStar_next)).comp
          (hpow.prodMk_nhds (ih.sub hzm))
    have hsum : Tendsto
        (fun m : ℕ ↦ (L' ^ m) *ᵥ (uRoll m - (1 - L')⁻¹ *ᵥ cSeq m) + (1 - L')⁻¹ *ᵥ cSeq m)
        atTop (nhds uStar_next) := by simpa only [zero_add] using herr.add hzm
    refine hsum.congr fun m ↦ ?_
    have hfn :=
      funext (imexNeuralIter_eq_affineIter D a d p nonlinOp G dx dt θ (uRoll m) (bSeq t) H)
    have hfix_m : affineIter L' (cSeq m) ((1 - L')⁻¹ *ᵥ cSeq m) = (1 - L')⁻¹ *ᵥ cSeq m :=
      (isValidIterator_iff.mp (isValidIterator_affineIter_inv_one_sub hL' (cSeq m))).1
    rw [hfn, ← affineIter_iterate_sub_of_fixedPt hfix_m (uRoll m) m, sub_add_cancel]

/-- Multi-step temporal rollout asymptotic exactness for linear PDEs (`nonlinOp = 0`). -/
theorem tendsto_multiStepNeuralRollout {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ}
    {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ}
    (hL : (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot < 1)
    (hL' : (neuralIterMatrix D a d p G dx dt θ H).perronRoot < 1)
    (bSeq : ℕ → ι → ℝ) (u₀ : ι → ℝ) (t : ℕ) :
    Tendsto (fun m : ℕ ↦ multiStepNeuralRollout D a d p G dx dt θ bSeq H m u₀ t)
      atTop (nhds (referenceTrajectory D a d p G dx dt θ bSeq u₀ t)) :=
  tendsto_multiStepImexNeuralRollout hL hL' continuous_const bSeq u₀ t

/-- Asymptotic vanishing of `rolloutLoss` over any finite horizon `T : ℕ` for IMEX rollouts. -/
theorem tendsto_rolloutLoss_zero {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ}
    {d : Fin N → ℝ} {p : Fin N → ℕ} {nonlinOp : (ι → ℝ) → (ι → ℝ)} {G : Matrix ι ι ℝ}
    {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ}
    (hL : (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot < 1)
    (hL' : (neuralIterMatrix D a d p G dx dt θ H).perronRoot < 1)
    (hCont : Continuous nonlinOp) (T : ℕ) (bSeq : ℕ → ι → ℝ) (u₀ : ι → ℝ) :
    Tendsto (fun m : ℕ ↦ rolloutLoss T
      (multiStepImexNeuralRollout D a d p nonlinOp G dx dt θ bSeq H m u₀)
      (imexReferenceTrajectory D a d p nonlinOp G dx dt θ bSeq u₀)) atTop (nhds 0) :=
  tendsto_rolloutLoss_of_tendsto T fun t _ ↦
    tendsto_multiStepImexNeuralRollout hL hL' hCont bSeq u₀ t

/-- Asymptotic vanishing of `rolloutMSELoss` over any finite horizon `T : ℕ` for IMEX rollouts. -/
theorem tendsto_rolloutMSELoss_zero {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ}
    {d : Fin N → ℝ} {p : Fin N → ℕ} {nonlinOp : (ι → ℝ) → (ι → ℝ)} {G : Matrix ι ι ℝ}
    {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ}
    (hL : (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot < 1)
    (hL' : (neuralIterMatrix D a d p G dx dt θ H).perronRoot < 1)
    (hCont : Continuous nonlinOp) (T : ℕ) (bSeq : ℕ → ι → ℝ) (u₀ : ι → ℝ) :
    Tendsto (fun m : ℕ ↦ rolloutMSELoss T
      (multiStepImexNeuralRollout D a d p nonlinOp G dx dt θ bSeq H m u₀)
      (imexReferenceTrajectory D a d p nonlinOp G dx dt θ bSeq u₀)) atTop (nhds 0) :=
  tendsto_rolloutMSELoss_of_tendsto T fun t _ ↦
    tendsto_multiStepImexNeuralRollout hL hL' hCont bSeq u₀ t

end MultiStepRollout

end Papers.arxiv_2109_01467
