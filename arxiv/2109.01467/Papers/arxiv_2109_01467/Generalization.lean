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

public import Papers.arxiv_2109_01467.Defs

/-!
# Spectral Norm Bounds, Counterexamples, and Parameter Generalization of the Neural Solver

Operator-norm decomposition and spectral radius bounds for the linear semi-implicit neural
iteration matrix, analysis of the reversed triangle-inequality step in the unamended validity and
generalization claims on Toeplitz and periodic row-circulant 4-node 1D central-difference diffusion
discretizations with 3-layer bias-free linear convolutional operators, sharp repaired
contraction-budget and $H$-adjusted step-size criteria, and generalization across initial states,
Dirichlet boundary data, PDE coefficients, and step sizes.

## Main declarations

* **Operator-norm decomposition and spectral bounds**:
  `Papers.arxiv_2109_01467.neuralIterMatrix_eq_sub_add_mul`,
  `Papers.arxiv_2109_01467.l2_opNorm_neuralIterMatrix_le`,
  `Papers.arxiv_2109_01467.perronRoot_neuralIterMatrix_le`,
  `Papers.arxiv_2109_01467.l2_opNorm_neuralIterMatrix_le_of_binaryMask_of_le_one`.
* **$H$-adjusted stencil norm sum and reversed triangle-inequality bound**:
  `Papers.arxiv_2109_01467.neuralAdjustedStencilSum`,
  `Papers.arxiv_2109_01467.neuralAdjustedStencilSum_nonneg`,
  `Papers.arxiv_2109_01467.neuralAdjustedStencilSum_zero`,
  `Papers.arxiv_2109_01467.sum_offDiagStencil_norm_le_neuralAdjustedStencilSum`,
  `Papers.arxiv_2109_01467.one_le_neuralAdjustedStencilSum_div`.
* **Concrete 4-node Toeplitz and periodic row-circulant 1D diffusion counterexamples**:
  `Papers.arxiv_2109_01467.diffusionToeplitz4`, `Papers.arxiv_2109_01467.interiorMaskVec4`,
  `Papers.arxiv_2109_01467.interiorMask4`,
  `Papers.arxiv_2109_01467.isToeplitzMatrix_diffusionToeplitz4`,
  `Papers.arxiv_2109_01467.diag_offDiagStencil_diffusionToeplitz4`,
  `Papers.arxiv_2109_01467.isSymm_diffusionToeplitz4`,
  `Papers.arxiv_2109_01467.isBinaryMask_interiorMask4`,
  `Papers.arxiv_2109_01467.l2_opNorm_interiorMask4`,
  `Papers.arxiv_2109_01467.one_le_l2_opNorm_offDiagStencil_diffusionToeplitz4`,
  `Papers.arxiv_2109_01467.l2_opNorm_offDiagStencil_diffusionToeplitz4_le_two`,
  `Papers.arxiv_2109_01467.perronRoot_neuralIterMatrix_diffusionToeplitz4_ge`,
  `Papers.arxiv_2109_01467.not_hasValidFixedPoint_neuralIter_diffusionToeplitz4`,
  `Papers.arxiv_2109_01467.l2_opNorm_neuralIterMatrix_diffusionToeplitz4_eighth_le`,
  `Papers.arxiv_2109_01467.exists_counterexample_corollary5_diffusionToeplitz4`,
  `Papers.arxiv_2109_01467.circulantDiffusion4`,
  `Papers.arxiv_2109_01467.isToeplitzMatrix_circulantDiffusion4`,
  `Papers.arxiv_2109_01467.offDiagStencil_circulantDiffusion4_eq_rowCirculant`,
  `Papers.arxiv_2109_01467.diag_offDiagStencil_circulantDiffusion4`,
  `Papers.arxiv_2109_01467.isSymm_offDiagStencil_circulantDiffusion4`,
  `Papers.arxiv_2109_01467.l2_opNorm_offDiagStencil_circulantDiffusion4`,
  `Papers.arxiv_2109_01467.exists_circulant_counterexample_lemma4_and_corollary5`.
* **Repaired neural iterator validity criteria**:
  `Papers.arxiv_2109_01467.l2_opNorm_neuralIterMatrix_lt_one_of_norm_budget`,
  `Papers.arxiv_2109_01467.perronRoot_neuralIterMatrix_lt_one_of_norm_budget`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_norm_budget`,
  `Papers.arxiv_2109_01467.norm_budget_smul_offDiagStencil`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_smul_offDiagStencil`,
  `Papers.arxiv_2109_01467.l2_opNorm_lt_one_of_lambda_mul_adjusted_lt_one`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_lambda_mul_adjusted_lt_one`,
  `Papers.arxiv_2109_01467.l2_opNorm_neuralIterMatrix_lt_one_of_lambda_lt_inv_adjusted`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_lambda_lt_inv_adjusted`.
* **Generalization across initial states, boundaries, PDE coefficients, and step sizes**:
  `Papers.arxiv_2109_01467.hasValidFixedPoint_neuralIter_iff_perronRoot_lt_one`,
  `Papers.arxiv_2109_01467.hasValidFixedPoint_neuralIter_iff_other_state_boundary`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_generalize_state_boundary`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_generalize_params`,
  `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_neuralIter_valid`.

## Source correspondence

Formalizes Section 2.1–2.2, Section 2.5 (`02_methodology.tex:25, 98-117, 164`), and Appendix A
(`04_appendices.tex:20-37`) of `arXiv:2109.01467v1`:
* `04_appendices.tex:22-25` (`\label{lemma4}` norm decomposition):
  `Papers.arxiv_2109_01467.neuralIterMatrix_eq_sub_add_mul`,
  `Papers.arxiv_2109_01467.l2_opNorm_neuralIterMatrix_le`,
  `Papers.arxiv_2109_01467.perronRoot_neuralIterMatrix_le`,
  `Papers.arxiv_2109_01467.l2_opNorm_neuralIterMatrix_le_of_binaryMask_of_le_one`.
* `02_methodology.tex:25, 100-107, 164`, `04_appendices.tex:20-32` (`\label{lemma4}` discrepancy
  and repaired contraction criteria):
  `Papers.arxiv_2109_01467.one_le_neuralAdjustedStencilSum_div`,
  `Papers.arxiv_2109_01467.not_hasValidFixedPoint_neuralIter_diffusionToeplitz4`,
  `Papers.arxiv_2109_01467.circulantDiffusion4`,
  `Papers.arxiv_2109_01467.offDiagStencil_circulantDiffusion4_eq_rowCirculant`,
  `Papers.arxiv_2109_01467.l2_opNorm_offDiagStencil_circulantDiffusion4`,
  `Papers.arxiv_2109_01467.exists_circulant_counterexample_lemma4_and_corollary5`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_norm_budget`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_smul_offDiagStencil`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_lambda_mul_adjusted_lt_one`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_lambda_lt_inv_adjusted`.
* `02_methodology.tex:110-116, 164`, `04_appendices.tex:34-37` (`\label{coro5}` discrepancy and
  repaired parameter generalization):
  `Papers.arxiv_2109_01467.exists_counterexample_corollary5_diffusionToeplitz4`,
  `Papers.arxiv_2109_01467.exists_circulant_counterexample_lemma4_and_corollary5`,
  `Papers.arxiv_2109_01467.hasValidFixedPoint_neuralIter_iff_other_state_boundary`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_generalize_state_boundary`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_generalize_params`,
  `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_neuralIter_valid`.

## Formalization notes

Two related statement discrepancies in `02_methodology.tex:100-116` and `04_appendices.tex:22-37`
are documented and resolved here:
1. `04_appendices.tex:22-25` proves $\rho(L') \le \|L'\| \le \|G\| \sum_{i=1}^N \|\Lambda_i\|
   (\|D_i - d_i I - H_i\| + \|H_i\| \|L\|)$
    (`Papers.arxiv_2109_01467.l2_opNorm_neuralIterMatrix_le`),
   but `04_appendices.tex:28-30` claims $\bigl(\sum_i (\|D_i - d_i I - H_i\| + \|H_i\|)\bigr) /
   \bigl(\sum_j \|D_j - d_j I\|\bigr) < 1$ via the triangle inequality, whereas this ratio is
   $\ge 1$ for positive denominator
    (`Papers.arxiv_2109_01467.one_le_neuralAdjustedStencilSum_div`). On
   both `Papers.arxiv_2109_01467.diffusionToeplitz4` and the periodic row-circulant stencil
   `Papers.arxiv_2109_01467.circulantDiffusion4` (zero-diagonal row-circulant off-diagonal part of
    exact
   norm $2$) with `Papers.arxiv_2109_01467.interiorMask4`, $\Delta x = \Delta t = \theta = 1$, and
   3-layer zero-bias linear CNN $H_1 = 5 I$, $\|\Lambda_1\| = 1/3 < 1 / \|D_1 - d_1 I\|$ and
   $\|L\| < 1$ hold while $\rho(L') \ge 23/9 > 1$
   (`Papers.arxiv_2109_01467.not_hasValidFixedPoint_neuralIter_diffusionToeplitz4`,
   `Papers.arxiv_2109_01467.exists_circulant_counterexample_lemma4_and_corollary5`). Validity
    holds under
   $\sum_i \|\Lambda_i\| (\|D_i - d_i I - H_i\| + \|H_i\| \|L\|) < 1$
   (`Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_norm_budget`) or
   $\|\Lambda_i\| < 1 / \sum_j (\|D_j - d_j I - H_j\| + \|H_j\|)$
   (`Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_lambda_lt_inv_adjusted`).
2. In `\label{coro5}` (`02_methodology.tex:110-116`, `04_appendices.tex:34-37`), training validity
   at $(1, 1/8, 1)$ ($\|L'_{\mathrm{train}}\| \le 4/5 < 1$) plus $\|\Lambda_1\| < 1/\|D_1 - d_1 I\|$
   at $(1, 1, 1)$ fails to preserve validity on both the Toeplitz and periodic row-circulant 4-node
   diffusion operators with 3-layer linear CNN $H_1 = 5 I$, diverging with
   $\rho(L'_{\mathrm{test}}) \ge 23/9$
   (`Papers.arxiv_2109_01467.exists_counterexample_corollary5_diffusionToeplitz4`,
   `Papers.arxiv_2109_01467.exists_circulant_counterexample_lemma4_and_corollary5`).
    State/boundary
   generalization holds unconditionally
   (`Papers.arxiv_2109_01467.isValidIterator_neuralIter_generalize_state_boundary`), and full
    parameter
   generalization holds under the $H$-adjusted bound on a nonempty window $(0, \Delta t_0)$
   (`Papers.arxiv_2109_01467.isValidIterator_neuralIter_generalize_params`,
   `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_neuralIter_valid`).
-/

@[expose] public section

open Filter
open scoped BigOperators Matrix Topology Matrix.Norms.L2Operator ENNReal NNReal

namespace Papers.arxiv_2109_01467

/-! ### 1. Operator-norm decomposition and tight upper bound -/

section NormBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

private lemma l2_opNorm_semiImplicitIterMatrix_le_aux (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) :
    ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ≤
      ‖G‖ * ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖ := by
  rw [semiImplicitIterMatrix_def]
  refine (Matrix.l2_opNorm_mul G _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg G))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ Matrix.l2_opNorm_mul _ _)

private lemma l2_opNorm_semiImplicitIterMatrix_le_of_binaryMask_aux (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    (dx dt θ : ℝ) : ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ≤
      ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖ := by
  have hnn : 0 ≤ ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ *
      ‖offDiagStencil (D i) (d i)‖ := Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [l2_opNorm_semiImplicitIterMatrix_le_aux D a d p G dx dt θ,
    mul_le_mul_of_nonneg_right hG.l2_opNorm_le_one hnn]

private lemma isValidIterator_neuralIter_of_l2_opNorm_lt_one_aux
    {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ}
    {G : Matrix ι ι ℝ} {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ}
    (hL : ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1)
    (hL' : ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1) (u_t bNext : ι → ℝ) :
    IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H)
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        semiImplicitIterConst D a d p G dx dt θ u_t bNext) := by
  let uStar := (1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
    semiImplicitIterConst D a d p G dx dt θ u_t bNext
  have hPsi := isValidIterator_affineIter_inv_one_sub ((perronRoot_le_l2_opNorm _).trans_lt hL)
    (semiImplicitIterConst D a d p G dx dt θ u_t bNext)
  have hfix : semiImplicitIter D a d p G dx dt θ u_t bNext uStar = uStar := by
    rw [semiImplicitIter_def]; exact (isValidIterator_iff.mp hPsi).1
  exact (isValidIterator_neuralIter_iff_perronRoot_lt_one H hfix).mpr
    ((perronRoot_le_l2_opNorm _).trans_lt hL')

/-- Exact algebraic decomposition of `neuralIterMatrix` separating residual stencil terms
`offDiagStencil (D i) (d i) - H i` from the damped higher-order term `(Λ i * H i) * L`. -/
theorem neuralIterMatrix_eq_sub_add_mul (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (H : Fin N → Matrix ι ι ℝ) :
    neuralIterMatrix D a d p G dx dt θ H =
      G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * (offDiagStencil (D i) (d i) - H i) +
        G * ∑ i : Fin N, (semiImplicitLambda a d p dx dt θ i * H i) *
          semiImplicitIterMatrix D a d p G dx dt θ := by
  set L := semiImplicitIterMatrix D a d p G dx dt θ
  have hsum : (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i * (L - 1)) =
      (∑ i : Fin N, (semiImplicitLambda a d p dx dt θ i * H i) * L) -
        ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_sub, mul_one]
  have hdiff : G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * offDiagStencil (D i) (d i) -
        G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i =
      G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * (offDiagStencil (D i) (d i) - H i) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm)
  rw [neuralIterMatrix_def, hsum, mul_sub]
  change L + (G * ∑ i : Fin N, (semiImplicitLambda a d p dx dt θ i * H i) * L -
      G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i) = _
  rw [← hdiff, ← semiImplicitIterMatrix_def]; abel

/-- Euclidean `L²` operator-norm upper bound on `neuralIterMatrix` in terms of `‖G‖`, multiplier
norms `‖semiImplicitLambda ... i‖`, stencil residuals, and `‖semiImplicitIterMatrix ...‖`. -/
theorem l2_opNorm_neuralIterMatrix_le (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (H : Fin N → Matrix ι ι ℝ) :
    ‖neuralIterMatrix D a d p G dx dt θ H‖ ≤ ‖G‖ * ∑ i : Fin N,
      ‖semiImplicitLambda a d p dx dt θ i‖ * (‖offDiagStencil (D i) (d i) - H i‖ +
        ‖H i‖ * ‖semiImplicitIterMatrix D a d p G dx dt θ‖) := by
  set L := semiImplicitIterMatrix D a d p G dx dt θ
  rw [neuralIterMatrix_eq_sub_add_mul, ← mul_add, ← Finset.sum_add_distrib]
  refine (Matrix.l2_opNorm_mul G _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg G))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have h1 := Matrix.l2_opNorm_mul (semiImplicitLambda a d p dx dt θ i)
    (offDiagStencil (D i) (d i) - H i)
  have h2 := (Matrix.l2_opNorm_mul (semiImplicitLambda a d p dx dt θ i * H i) L).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg L))
  linarith [norm_add_le (semiImplicitLambda a d p dx dt θ i * (offDiagStencil (D i) (d i) - H i))
    ((semiImplicitLambda a d p dx dt θ i * H i) * L)]

/-- Spectral-radius upper bound on `neuralIterMatrix` induced by `l2_opNorm_neuralIterMatrix_le`. -/
theorem perronRoot_neuralIterMatrix_le (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (H : Fin N → Matrix ι ι ℝ) :
    (neuralIterMatrix D a d p G dx dt θ H).perronRoot ≤ ‖G‖ * ∑ i : Fin N,
      ‖semiImplicitLambda a d p dx dt θ i‖ * (‖offDiagStencil (D i) (d i) - H i‖ +
        ‖H i‖ * ‖semiImplicitIterMatrix D a d p G dx dt θ‖) :=
  (perronRoot_le_l2_opNorm _).trans (l2_opNorm_neuralIterMatrix_le D a d p G dx dt θ H)

/-- Under a binary mask `G` and `‖semiImplicitIterMatrix ...‖ ≤ 1`, `‖neuralIterMatrix ...‖` is at
most `∑ i, ‖semiImplicitLambda ... i‖ * (‖offDiagStencil (D i) (d i) - H i‖ + ‖H i‖)`. -/
theorem l2_opNorm_neuralIterMatrix_le_of_binaryMask_of_le_one (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    (dx dt θ : ℝ) (hL : ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ≤ 1)
    (H : Fin N → Matrix ι ι ℝ) : ‖neuralIterMatrix D a d p G dx dt θ H‖ ≤ ∑ i : Fin N,
      ‖semiImplicitLambda a d p dx dt θ i‖ * (‖offDiagStencil (D i) (d i) - H i‖ + ‖H i‖) := by
  have hnn : 0 ≤ ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ *
      (‖offDiagStencil (D i) (d i) - H i‖ + ‖H i‖ * ‖semiImplicitIterMatrix D a d p G dx dt θ‖) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1 := (l2_opNorm_neuralIterMatrix_le D a d p G dx dt θ H).trans
    ((mul_le_mul_of_nonneg_right hG.l2_opNorm_le_one hnn).trans_eq (one_mul _))
  refine h1.trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  linarith [(mul_le_mul_of_nonneg_left hL (norm_nonneg (H i))).trans_eq (mul_one _)]

end NormBound

/-! ### 2. Reversed triangle-inequality obstruction and 4-node 1D diffusion counterexamples -/

section AdjustedStencilSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- $H$-adjusted stencil norm sum `∑ j : Fin N, (‖offDiagStencil (D j) (d j) - H j‖ + ‖H j‖)`. -/
noncomputable def neuralAdjustedStencilSum (D : Fin N → Matrix ι ι ℝ) (d : Fin N → ℝ)
    (H : Fin N → Matrix ι ι ℝ) : ℝ := ∑ j : Fin N, (‖offDiagStencil (D j) (d j) - H j‖ + ‖H j‖)
theorem neuralAdjustedStencilSum_def (D : Fin N → Matrix ι ι ℝ) (d : Fin N → ℝ)
    (H : Fin N → Matrix ι ι ℝ) : neuralAdjustedStencilSum D d H =
      ∑ j : Fin N, (‖offDiagStencil (D j) (d j) - H j‖ + ‖H j‖) := rfl

/-- `neuralAdjustedStencilSum` is always nonnegative. -/
theorem neuralAdjustedStencilSum_nonneg (D : Fin N → Matrix ι ι ℝ) (d : Fin N → ℝ)
    (H : Fin N → Matrix ι ι ℝ) : 0 ≤ neuralAdjustedStencilSum D d H :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- At zero neural correction `H = 0`, `neuralAdjustedStencilSum` equals the unperturbed sum. -/
@[simp, grind =] theorem neuralAdjustedStencilSum_zero (D : Fin N → Matrix ι ι ℝ) (d : Fin N → ℝ) :
    neuralAdjustedStencilSum D d 0 = ∑ j : Fin N, ‖offDiagStencil (D j) (d j)‖ := by
  simp [neuralAdjustedStencilSum_def]

/-- The unperturbed stencil norm sum is bounded above by `neuralAdjustedStencilSum D d H`. -/
theorem sum_offDiagStencil_norm_le_neuralAdjustedStencilSum (D : Fin N → Matrix ι ι ℝ)
    (d : Fin N → ℝ) (H : Fin N → Matrix ι ι ℝ) :
    ∑ i : Fin N, ‖offDiagStencil (D i) (d i)‖ ≤ neuralAdjustedStencilSum D d H :=
  Finset.sum_le_sum fun i _ ↦ norm_le_norm_sub_add (offDiagStencil (D i) (d i)) (H i)

/-- Whenever `0 < ∑ j, ‖offDiagStencil (D j) (d j)‖`, the $H$-adjusted-to-unperturbed stencil norm
ratio is at least `1`. -/
theorem one_le_neuralAdjustedStencilSum_div {D : Fin N → Matrix ι ι ℝ} {d : Fin N → ℝ}
    (hpos : 0 < ∑ j : Fin N, ‖offDiagStencil (D j) (d j)‖) (H : Fin N → Matrix ι ι ℝ) :
    1 ≤ neuralAdjustedStencilSum D d H / ∑ j : Fin N, ‖offDiagStencil (D j) (d j)‖ :=
  (one_le_div hpos).mpr (sum_offDiagStencil_norm_le_neuralAdjustedStencilSum D d H)

end AdjustedStencilSum

section Counterexamples

private lemma abs_le_perronRoot_of_mulVec_eq_smul {ι : Type*} [Fintype ι] {T : Matrix ι ι ℝ}
    {v : ι → ℝ} (hv : v ≠ 0) {μ : ℝ} (hTv : T *ᵥ v = μ • v) : |μ| ≤ T.perronRoot := by
  classical
  let w : ι → ℂ := fun i ↦ (v i : ℂ)
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv (funext fun i ↦ Complex.ofReal_injective (congr_fun hw0 i))
  have hw_ker : (algebraMap ℂ (Matrix ι ι ℂ) (μ : ℂ) - T.map Complex.ofReal) *ᵥ w = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero]; ext i; have hi := congr_arg Complex.ofReal (congr_fun hTv i)
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, w] at hi ⊢
    push_cast at hi; exact hi.symm
  have hnot_unit : ¬ IsUnit (algebraMap ℂ (Matrix ι ι ℂ) (μ : ℂ) - T.map Complex.ofReal) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hw_ker⟩
  have hle_spec : (‖(μ : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (T.map Complex.ofReal) := by
    by_contra hlt; exact hnot_unit (spectrum.mem_resolventSet_of_spectralRadius_lt (not_le.mp hlt))
  rw [← T.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hle_spec
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_spec
  rwa [ENNReal.toReal_ofReal T.perronRoot_nonneg, ENNReal.coe_toReal, coe_nnNorm,
    Complex.norm_real, Real.norm_eq_abs] at hreal
private lemma l2_opNorm_le_of_sq {T : Matrix (Fin 4) (Fin 4) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : Fin 4 → ℝ, ∑ i, (T *ᵥ x) i ^ 2 ≤ c ^ 2 * ∑ i, x i ^ 2) : ‖T‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp ?_
  change ‖T.toEuclideanLin x‖ ^ 2 ≤ (c * ‖x‖) ^ 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply]
  simpa only [Real.norm_eq_abs, sq_abs] using h x.ofLp
private lemma le_l2_opNorm_of_unit {T : Matrix (Fin 4) (Fin 4) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (v : Fin 4 → ℝ) (hv : ∑ i, v i ^ 2 = 1) (hTv : ∑ i, (T *ᵥ v) i ^ 2 = c ^ 2) : c ≤ ‖T‖ := by
  let w : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 v
  have hw : ‖w‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, w] using hv)
  have hTw : ‖T.toEuclideanLin w‖ = c := (sq_eq_sq₀ (norm_nonneg _) hc).mp (by
    rw [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply]
    simpa [Real.norm_eq_abs, sq_abs, w] using hTv)
  have hmul := T.l2_opNorm_mulVec w; change ‖T.toEuclideanLin w‖ ≤ ‖T‖ * ‖w‖ at hmul
  rwa [hTw, hw, mul_one] at hmul

/-- Four-node 1D second-order central-difference Laplacian Toeplitz matrix. -/
def diffusionToeplitz4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 ↦
  if i = j then -2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0
theorem diffusionToeplitz4_def : diffusionToeplitz4 = Matrix.of fun i j : Fin 4 ↦
    if i = j then -2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := rfl
@[simp, grind =] theorem diffusionToeplitz4_apply (i j : Fin 4) : diffusionToeplitz4 i j =
    if i = j then -2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := rfl

/-- Binary interior indicator vector `![0, 1, 1, 0]` on `Fin 4`. -/
def interiorMaskVec4 : Fin 4 → ℝ := ![0, 1, 1, 0]
theorem interiorMaskVec4_def : interiorMaskVec4 = ![0, 1, 1, 0] := rfl
@[simp, grind =] theorem interiorMaskVec4_apply (i : Fin 4) :
    interiorMaskVec4 i = if i = 1 ∨ i = 2 then 1 else 0 := by fin_cases i <;> rfl

/-- Diagonal binary boundary mask `Matrix.diagonal interiorMaskVec4` on `Fin 4`. -/
def interiorMask4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal interiorMaskVec4
theorem interiorMask4_def : interiorMask4 = Matrix.diagonal interiorMaskVec4 := rfl
@[simp, grind =] theorem interiorMask4_apply (i j : Fin 4) :
    interiorMask4 i j = if i = j then interiorMaskVec4 i else 0 := by
  rw [interiorMask4_def, Matrix.diagonal_apply]
/-- `diffusionToeplitz4` is a Toeplitz matrix with symbol `τ(0) = -2`, `τ(±1) = 1`. -/
theorem isToeplitzMatrix_diffusionToeplitz4 : IsToeplitzMatrix diffusionToeplitz4 := by
  rw [isToeplitzMatrix_def]
  refine ⟨fun k ↦ if k = 0 then -2 else if k = 1 ∨ k = -1 then 1 else 0, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [diffusionToeplitz4_apply]
/-- Subtracting central weight `-2` from `diffusionToeplitz4` yields a zero-diagonal stencil. -/
theorem diag_offDiagStencil_diffusionToeplitz4 :
    Matrix.diag (offDiagStencil diffusionToeplitz4 (-2)) = 0 :=
  diag_offDiagStencil_eq_zero fun i ↦ by simp
/-- `diffusionToeplitz4` is symmetric. -/
theorem isSymm_diffusionToeplitz4 : diffusionToeplitz4.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- `interiorMask4` is a binary boundary mask. -/
theorem isBinaryMask_interiorMask4 : IsBinaryMask interiorMask4 := by
  rw [isBinaryMask_def]; refine ⟨interiorMaskVec4, ?_, interiorMask4_def⟩
  rw [isBinaryMaskVec_def]; intro x; fin_cases x <;> simp
/-- `interiorMask4` has Euclidean operator norm equal to `1`. -/
theorem l2_opNorm_interiorMask4 : ‖interiorMask4‖ = 1 :=
  isBinaryMask_interiorMask4.l2_opNorm_eq_one_iff.mpr ⟨1, by simp⟩
private lemma offDiagStencil_diffusionToeplitz4_mulVec (y : Fin 4 → ℝ) :
    offDiagStencil diffusionToeplitz4 (-2) *ᵥ y = ![y 1, y 0 + y 2, y 1 + y 3, y 2] := by
  ext i; fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, offDiagStencil_apply,
      diffusionToeplitz4_apply]
/-- `offDiagStencil diffusionToeplitz4 (-2)` has Euclidean operator norm at least `1`. -/
theorem one_le_l2_opNorm_offDiagStencil_diffusionToeplitz4 :
    1 ≤ ‖offDiagStencil diffusionToeplitz4 (-2)‖ :=
  le_l2_opNorm_of_unit zero_le_one ![1, 0, 0, 0] (by norm_num [Fin.sum_univ_four])
    (by rw [offDiagStencil_diffusionToeplitz4_mulVec]; norm_num [Fin.sum_univ_four])
/-- `offDiagStencil diffusionToeplitz4 (-2)` has Euclidean operator norm at most `2`. -/
theorem l2_opNorm_offDiagStencil_diffusionToeplitz4_le_two :
    ‖offDiagStencil diffusionToeplitz4 (-2)‖ ≤ 2 := l2_opNorm_le_of_sq zero_le_two fun x ↦ by
  rw [offDiagStencil_diffusionToeplitz4_mulVec x]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 3),
    sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private lemma isUnit_semiImplicitDiagMatrix_diffusion4 {dt : ℝ} (hdt : 0 < 1 + 2 * dt) :
    IsUnit (semiImplicitDiagMatrix (fun _ : Fin 1 ↦ fun _ : Fin 4 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ (-2 : ℝ)) (fun _ : Fin 1 ↦ 2) 1 dt 1) := by
  rw [isUnit_semiImplicitDiagMatrix_iff]; intro x; rw [semiImplicitDiagEntry_def]
  simp only [Fin.sum_univ_one]; linarith
private lemma semiImplicitLambda_diffusion4_eq {dt : ℝ} (hdt : 0 < 1 + 2 * dt) (i : Fin 1) :
    semiImplicitLambda (fun _ : Fin 1 ↦ fun _ : Fin 4 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ (-2 : ℝ)) (fun _ : Fin 1 ↦ 2) 1 dt 1 i =
      Matrix.diagonal fun _ : Fin 4 ↦ dt / (1 + 2 * dt) := by
  rw [semiImplicitLambda_eq_diagonal (isUnit_semiImplicitDiagMatrix_diffusion4 hdt) i]
  congr 1; ext x; rw [semiImplicitDiagEntry_def]; simp only [Fin.sum_univ_one]; ring
private lemma l2_opNorm_semiImplicitLambda_diffusion4 {dt : ℝ} (hdt : 0 ≤ dt) (i : Fin 1) :
    ‖semiImplicitLambda (fun _ : Fin 1 ↦ fun _ : Fin 4 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ (-2 : ℝ)) (fun _ : Fin 1 ↦ 2) 1 dt 1 i‖ = dt / (1 + 2 * dt) := by
  have hpos : 0 < 1 + 2 * dt := by linarith
  have hnn : 0 ≤ dt / (1 + 2 * dt) := div_nonneg hdt hpos.le
  rw [semiImplicitLambda_diffusion4_eq hpos i, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hnn).mpr fun _ ↦ by rw [Real.norm_of_nonneg hnn]) ?_
  simpa only [Real.norm_of_nonneg hnn] using norm_le_pi_norm (fun _ : Fin 4 ↦ dt / (1 + 2 * dt)) 0
private lemma neuralIterMatrix_diffusion4_mulVec {dt : ℝ} (hdt : 0 < 1 + 2 * dt) (x : Fin 4 → ℝ) :
    let μ := dt / (1 + 2 * dt)
    neuralIterMatrix (fun _ : Fin 1 ↦ diffusionToeplitz4) (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (-2 : ℝ))
      (fun _ ↦ 2) interiorMask4 1 dt 1 (fun _ ↦ (5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ x =
      ![0, μ * (1 + 5 * μ) * (x 0 + x 2) - 5 * μ * x 1,
        μ * (1 + 5 * μ) * (x 1 + x 3) - 5 * μ * x 2, 0] := by
  intro μ
  have hmask : ∀ z : Fin 4 → ℝ, interiorMask4 *ᵥ z = ![0, z 1, z 2, 0] := fun z ↦ by
    rw [interiorMask4_def]; ext i; rw [Matrix.mulVec_diagonal]; fin_cases i <;> simp
  have hdiag : ∀ (c : ℝ) (z : Fin 4 → ℝ), (Matrix.diagonal fun _ : Fin 4 ↦ c) *ᵥ z = c • z :=
    fun c z ↦ by ext i; simp
  have hL : ∀ y : Fin 4 → ℝ, semiImplicitIterMatrix (fun _ : Fin 1 ↦ diffusionToeplitz4)
      (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (-2 : ℝ)) (fun _ ↦ 2) interiorMask4 1 dt 1 *ᵥ y =
      ![0, μ * (y 0 + y 2), μ * (y 1 + y 3), 0] := fun y ↦ by
    rw [semiImplicitIterMatrix_def, Fin.sum_univ_one, semiImplicitLambda_diffusion4_eq hdt 0,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, offDiagStencil_diffusionToeplitz4_mulVec y,
      hdiag, hmask]; ext i; fin_cases i <;> simp [μ]
  rw [neuralIterMatrix_def, Fin.sum_univ_one, semiImplicitLambda_diffusion4_eq hdt 0,
    Matrix.add_mulVec, hL x, ← Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hL x, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hdiag, hmask]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.add_cons,
    Matrix.empty_add_empty, add_zero, μ]
  congr 1; congr 1
  · ring
  · congr 1; ring

/-- On the 4-node 1D diffusion problem at `(dx, dt, θ) = (1, 1, 1)` with `H 0 = (5 : ℝ) • 1`,
`![0, 1, -1, 0]` is an eigenvector with eigenvalue `-23 / 9`, giving `23 / 9 ≤ ρ(L')`. -/
theorem perronRoot_neuralIterMatrix_diffusionToeplitz4_ge :
    (23 / 9 : ℝ) ≤ (neuralIterMatrix (fun _ : Fin 1 ↦ diffusionToeplitz4)
      (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (-2 : ℝ)) (fun _ ↦ 2) interiorMask4 1 1 1
      (fun _ ↦ (5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))).perronRoot := by
  let v : Fin 4 → ℝ := ![0, 1, -1, 0]
  have hv_ne : v ≠ 0 := fun h ↦ by have h1 := congr_fun h 1; norm_num [v] at h1
  have hL'v : neuralIterMatrix (fun _ : Fin 1 ↦ diffusionToeplitz4) (fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ (-2 : ℝ)) (fun _ ↦ 2) interiorMask4 1 1 1
      (fun _ ↦ (5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ v = (-23 / 9 : ℝ) • v := by
    rw [neuralIterMatrix_diffusion4_mulVec (dt := 1) (by norm_num) v]
    ext i; fin_cases i <;> simp [v] <;> norm_num
  have habs := abs_le_perronRoot_of_mulVec_eq_smul hv_ne hL'v
  norm_num at habs; exact habs

/-- Counterexample on the 4-node 1D central-difference diffusion PDE showing that semi-implicit
validity and `‖Λ i‖ < 1 / ∑ j, ‖D j - d j • 1‖` do not imply validity of `neuralIter`. -/
theorem not_hasValidFixedPoint_neuralIter_diffusionToeplitz4 (u_t bNext : Fin 4 → ℝ) :
    let D : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ diffusionToeplitz4
    let a : Fin 1 → Fin 4 → ℝ := fun _ _ ↦ 1; let d : Fin 1 → ℝ := fun _ ↦ -2
    let p : Fin 1 → ℕ := fun _ ↦ 2; let H : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ (5 : ℝ) • 1
    let uStar := (1 - semiImplicitIterMatrix D a d p interiorMask4 1 1 1)⁻¹ *ᵥ
      semiImplicitIterConst D a d p interiorMask4 1 1 1 u_t bNext
    IsUnit (semiImplicitDiagMatrix a d p 1 1 1) ∧
      (∀ i : Fin 1, ‖semiImplicitLambda a d p 1 1 1 i‖ <
        1 / ∑ j : Fin 1, ‖offDiagStencil (D j) (d j)‖) ∧
      ‖semiImplicitIterMatrix D a d p interiorMask4 1 1 1‖ < 1 ∧
      IsValidIterator (semiImplicitIter D a d p interiorMask4 1 1 1 u_t bNext) uStar ∧
      HasValidFixedPoint (semiImplicitIter D a d p interiorMask4 1 1 1 u_t bNext) ∧
      1 < (neuralIterMatrix D a d p interiorMask4 1 1 1 H).perronRoot ∧
      ¬ HasValidFixedPoint (neuralIter D a d p interiorMask4 1 1 1 u_t bNext H) ∧
      ∀ u : Fin 4 → ℝ,
        ¬ IsValidIterator (neuralIter D a d p interiorMask4 1 1 1 u_t bNext H) u := by
  intro D a d p H uStar
  have hLamNorm : ∀ i : Fin 1, ‖semiImplicitLambda a d p 1 1 1 i‖ = 1 / 3 := fun i ↦ by
    rw [l2_opNorm_semiImplicitLambda_diffusion4 zero_le_one i]; norm_num
  have hStep : ∀ i : Fin 1, ‖semiImplicitLambda a d p 1 1 1 i‖ <
      1 / ∑ j : Fin 1, ‖offDiagStencil (D j) (d j)‖ := fun i ↦ by
    rw [hLamNorm i, Fin.sum_univ_one]
    exact (by norm_num : (1 / 3 : ℝ) < 1 / 2).trans_le (one_div_le_one_div_of_le
      (zero_lt_one.trans_le one_le_l2_opNorm_offDiagStencil_diffusionToeplitz4)
      l2_opNorm_offDiagStencil_diffusionToeplitz4_le_two)
  have hLlt : ‖semiImplicitIterMatrix D a d p interiorMask4 1 1 1‖ < 1 := by
    have hle := l2_opNorm_semiImplicitIterMatrix_le_of_binaryMask_aux D a d p
      isBinaryMask_interiorMask4 1 1 1
    rw [Fin.sum_univ_one, hLamNorm 0] at hle
    linarith [l2_opNorm_offDiagStencil_diffusionToeplitz4_le_two]
  have hItPsi : IsValidIterator (semiImplicitIter D a d p interiorMask4 1 1 1 u_t bNext) uStar := by
    rw [semiImplicitIter_def]
    exact isValidIterator_affineIter_inv_one_sub ((perronRoot_le_l2_opNorm _).trans_lt hLlt) _
  have hPerronGt : 1 < (neuralIterMatrix D a d p interiorMask4 1 1 1 H).perronRoot :=
    lt_of_lt_of_le (by norm_num) perronRoot_neuralIterMatrix_diffusionToeplitz4_ge
  have hNotHas : ¬ HasValidFixedPoint (neuralIter D a d p interiorMask4 1 1 1 u_t bNext H) := by
    rw [funext (neuralIter_eq_affineIter D a d p interiorMask4 1 1 1 u_t bNext H),
      hasValidFixedPoint_affineIter_iff]; exact not_lt.mpr hPerronGt.le
  exact ⟨isUnit_semiImplicitDiagMatrix_diffusion4 (by norm_num), hStep, hLlt, hItPsi,
    ⟨uStar, hItPsi⟩, hPerronGt, hNotHas, fun u hIt ↦ hNotHas ⟨u, hIt⟩⟩

/-- At training step size `dt' = 1 / 8` (with `dx' = 1`, `θ' = 1`), the 4-node diffusion neural
iteration matrix with `H 0 = (5 : ℝ) • 1` has Euclidean operator norm at most `4 / 5`. -/
theorem l2_opNorm_neuralIterMatrix_diffusionToeplitz4_eighth_le :
    ‖neuralIterMatrix (fun _ : Fin 1 ↦ diffusionToeplitz4) (fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ (-2 : ℝ)) (fun _ ↦ 2) interiorMask4 1 (1 / 8) 1
      (fun _ ↦ (5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))‖ ≤ 4 / 5 := by
  refine l2_opNorm_le_of_sq (by positivity) fun x ↦ ?_
  rw [neuralIterMatrix_diffusion4_mulVec (dt := 1 / 8) (by norm_num) x]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hquad : ∀ a b c : ℝ, (1 / 8 / (1 + 2 * (1 / 8)) * (1 + 5 * (1 / 8 / (1 + 2 * (1 / 8)))) *
        (a + c) - 5 * (1 / 8 / (1 + 2 * (1 / 8))) * b) ^ 2 ≤
      4 / 5 * (3 / 20 * a ^ 2 + 1 / 2 * b ^ 2 + 3 / 20 * c ^ 2) := fun a b c ↦ by
    have hid : 4 / 5 * (3 / 20 * a ^ 2 + 1 / 2 * b ^ 2 + 3 / 20 * c ^ 2) -
        (1 / 8 / (1 + 2 * (1 / 8)) * (1 + 5 * (1 / 8 / (1 + 2 * (1 / 8)))) * (a + c) -
          5 * (1 / 8 / (1 + 2 * (1 / 8))) * b) ^ 2 =
        3 / 400 * (10 * (a + b) ^ 2 + 10 * (b + c) ^ 2 + 3 * (a - c) ^ 2) := by ring
    linarith [sq_nonneg (a + b), sq_nonneg (b + c), sq_nonneg (a - c)]
  linarith [hquad (x 0) (x 1) (x 2), hquad (x 1) (x 2) (x 3),
    sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

/-- Counterexample on the 4-node Toeplitz diffusion PDE showing that training validity at
`(1, 1/8, 1)` plus `‖Λ i‖ < 1 / ∑ j, ‖D j - d j • 1‖` at `(1, 1, 1)` fails to preserve validity. -/
theorem exists_counterexample_corollary5_diffusionToeplitz4 :
    ∃ (D : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 1 → Fin 4 → ℝ) (d : Fin 1 → ℝ)
      (p : Fin 1 → ℕ) (G : Matrix (Fin 4) (Fin 4) ℝ) (H : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ)
      (dx' dt' θ' dx dt θ : ℝ),
      (∀ i, IsToeplitzMatrix (D i)) ∧ (∀ i, Matrix.diag (offDiagStencil (D i) (d i)) = 0) ∧
      IsBinaryMask G ∧ ‖G‖ = 1 ∧ (∀ i, H i *ᵥ 0 = 0) ∧
      (0 < dx' ∧ 0 < dt' ∧ θ' ∈ Set.Ioc (0 : ℝ) 1) ∧
      IsUnit (semiImplicitDiagMatrix a d p dx' dt' θ') ∧
      ‖neuralIterMatrix D a d p G dx' dt' θ' H‖ < 1 ∧
      (∀ u_t' bNext' : Fin 4 → ℝ,
        HasValidFixedPoint (neuralIter D a d p G dx' dt' θ' u_t' bNext' H) ∧
        IsValidIterator (neuralIter D a d p G dx' dt' θ' u_t' bNext' H)
          ((1 - semiImplicitIterMatrix D a d p G dx' dt' θ')⁻¹ *ᵥ
            semiImplicitIterConst D a d p G dx' dt' θ' u_t' bNext')) ∧
      (0 < dx ∧ 0 < dt ∧ θ ∈ Set.Ioc (0 : ℝ) 1) ∧ IsUnit (semiImplicitDiagMatrix a d p dx dt θ) ∧
      0 < ∑ j : Fin 1, ‖offDiagStencil (D j) (d j)‖ ∧
      (∀ i : Fin 1, ‖semiImplicitLambda a d p dx dt θ i‖ <
        1 / ∑ j : Fin 1, ‖offDiagStencil (D j) (d j)‖) ∧
      (∀ u_t bNext : Fin 4 → ℝ, ¬ HasValidFixedPoint (neuralIter D a d p G dx dt θ u_t bNext H) ∧
        ∀ uStar : Fin 4 → ℝ,
          ¬ IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H) uStar) := by
  let D : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ diffusionToeplitz4
  let a : Fin 1 → Fin 4 → ℝ := fun _ _ ↦ 1
  refine ⟨D, a, fun _ ↦ -2, fun _ ↦ 2, interiorMask4, fun _ ↦ (5 : ℝ) • 1, 1, 1 / 8, 1, 1, 1, 1,
    fun _ ↦ isToeplitzMatrix_diffusionToeplitz4, fun _ ↦ diag_offDiagStencil_diffusionToeplitz4,
    isBinaryMask_interiorMask4, l2_opNorm_interiorMask4, fun _ ↦ Matrix.mulVec_zero _,
    ⟨by norm_num, by norm_num, Set.mem_Ioc.mpr ⟨by norm_num, le_rfl⟩⟩,
    isUnit_semiImplicitDiagMatrix_diffusion4 (by norm_num),
    l2_opNorm_neuralIterMatrix_diffusionToeplitz4_eighth_le.trans_lt (by norm_num), ?_,
    ⟨by norm_num, by norm_num, Set.mem_Ioc.mpr ⟨by norm_num, le_rfl⟩⟩, ?_⟩
  · intro u_t' bNext'
    have hLam0 := l2_opNorm_semiImplicitLambda_diffusion4 (dt := 1 / 8) (by positivity) 0
    have hle := l2_opNorm_semiImplicitIterMatrix_le_of_binaryMask_aux D a (fun _ ↦ -2) (fun _ ↦ 2)
      isBinaryMask_interiorMask4 1 (1 / 8) 1
    rw [Fin.sum_univ_one, hLam0] at hle
    have hL_lt : ‖semiImplicitIterMatrix D a (fun _ ↦ -2) (fun _ ↦ 2) interiorMask4 1 (1 / 8) 1‖ <
        1 := by linarith [l2_opNorm_offDiagStencil_diffusionToeplitz4_le_two]
    have hValid := isValidIterator_neuralIter_of_l2_opNorm_lt_one_aux hL_lt
      (l2_opNorm_neuralIterMatrix_diffusionToeplitz4_eighth_le.trans_lt (by norm_num)) u_t' bNext'
    exact ⟨⟨_, hValid⟩, hValid⟩
  · have htest0 := not_hasValidFixedPoint_neuralIter_diffusionToeplitz4 0 0
    have hXpos : 0 < ∑ _ : Fin 1, ‖offDiagStencil diffusionToeplitz4 (-2)‖ := by
      rw [Fin.sum_univ_one]
      exact zero_lt_one.trans_le one_le_l2_opNorm_offDiagStencil_diffusionToeplitz4
    refine ⟨htest0.1, hXpos, htest0.2.1, fun u_t bNext ↦ ?_⟩
    have htest := not_hasValidFixedPoint_neuralIter_diffusionToeplitz4 u_t bNext
    exact ⟨htest.2.2.2.2.2.2.1, htest.2.2.2.2.2.2.2⟩

/-- Four-node periodic 1D central-difference Laplacian `Matrix.rowCirculant ![-2, 1, 0, 1]`. -/
def circulantDiffusion4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.rowCirculant ![-2, 1, 0, 1]
theorem circulantDiffusion4_def : circulantDiffusion4 = Matrix.rowCirculant ![-2, 1, 0, 1] := rfl
@[simp, grind =] theorem circulantDiffusion4_apply (i j : Fin 4) :
    circulantDiffusion4 i j = (![-2, 1, 0, 1] : Fin 4 → ℝ) (j - i) := rfl
/-- `circulantDiffusion4` is a Toeplitz matrix. -/
theorem isToeplitzMatrix_circulantDiffusion4 : IsToeplitzMatrix circulantDiffusion4 := by
  rw [circulantDiffusion4_def]; exact isToeplitzMatrix_rowCirculant _
/-- `offDiagStencil circulantDiffusion4 (-2)` equals `Matrix.rowCirculant ![0, 1, 0, 1]`. -/
theorem offDiagStencil_circulantDiffusion4_eq_rowCirculant :
    offDiagStencil circulantDiffusion4 (-2) = Matrix.rowCirculant ![0, 1, 0, 1] := by
  ext i j; rw [offDiagStencil_apply, circulantDiffusion4_apply, Matrix.rowCirculant_apply]
  fin_cases i <;> fin_cases j <;> norm_num
/-- `offDiagStencil circulantDiffusion4 (-2)` has zero main diagonal. -/
theorem diag_offDiagStencil_circulantDiffusion4 :
    Matrix.diag (offDiagStencil circulantDiffusion4 (-2)) = 0 :=
  diag_offDiagStencil_eq_zero fun i ↦ by simp
/-- `offDiagStencil circulantDiffusion4 (-2)` is symmetric. -/
theorem isSymm_offDiagStencil_circulantDiffusion4 :
    (offDiagStencil circulantDiffusion4 (-2)).IsSymm := by
  rw [offDiagStencil_circulantDiffusion4_eq_rowCirculant]
  ext i j; rw [Matrix.transpose_apply, Matrix.rowCirculant_apply, Matrix.rowCirculant_apply]
  fin_cases i <;> fin_cases j <;> rfl

private lemma offDiagStencil_circulantDiffusion4_mulVec (y : Fin 4 → ℝ) :
    offDiagStencil circulantDiffusion4 (-2) *ᵥ y =
      ![y 1 + y 3, y 0 + y 2, y 1 + y 3, y 0 + y 2] := by
  rw [offDiagStencil_circulantDiffusion4_eq_rowCirculant]; ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.rowCirculant_apply]

/-- `offDiagStencil circulantDiffusion4 (-2)` has exact Euclidean operator norm `2`. -/
theorem l2_opNorm_offDiagStencil_circulantDiffusion4 :
    ‖offDiagStencil circulantDiffusion4 (-2)‖ = 2 := by
  refine le_antisymm (l2_opNorm_le_of_sq zero_le_two fun x ↦ ?_)
    (le_l2_opNorm_of_unit zero_le_two ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
      (by norm_num [Fin.sum_univ_four])
      (by rw [offDiagStencil_circulantDiffusion4_mulVec]; norm_num [Fin.sum_univ_four]))
  rw [offDiagStencil_circulantDiffusion4_mulVec x]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 3)]

private lemma interiorMask4_mul_offDiagStencil_circulantDiffusion4 :
    interiorMask4 * offDiagStencil circulantDiffusion4 (-2) =
      interiorMask4 * offDiagStencil diffusionToeplitz4 (-2) := by
  ext i j; rw [interiorMask4_def, Matrix.diagonal_mul, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [interiorMaskVec4_apply, offDiagStencil_apply, circulantDiffusion4_apply,
      diffusionToeplitz4_apply]
private lemma semiImplicitIterMatrix_circulantDiffusion4_eq (a : Fin 1 → Fin 4 → ℝ)
    (p : Fin 1 → ℕ) (dx dt θ : ℝ) :
    semiImplicitIterMatrix (fun _ ↦ circulantDiffusion4) a (fun _ ↦ -2) p interiorMask4 dx dt θ =
      semiImplicitIterMatrix (fun _ ↦ diffusionToeplitz4) a (fun _ ↦ -2) p
        interiorMask4 dx dt θ := by
  have hcomm : interiorMask4 * semiImplicitLambda a (fun _ ↦ -2) p dx dt θ 0 =
      semiImplicitLambda a (fun _ ↦ -2) p dx dt θ 0 * interiorMask4 := by
    rw [interiorMask4_def, semiImplicitLambda_def, semiImplicitDiagMatrix_eq_diagonal,
      Matrix.inv_diagonal, ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal]
    exact (Matrix.commute_diagonal _ _).eq
  rw [semiImplicitIterMatrix_def, semiImplicitIterMatrix_def, Fin.sum_univ_one, Fin.sum_univ_one,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, Matrix.mul_assoc,
    interiorMask4_mul_offDiagStencil_circulantDiffusion4]
private lemma neuralIterMatrix_circulantDiffusion4_eq (a : Fin 1 → Fin 4 → ℝ) (p : Fin 1 → ℕ)
    (dx dt θ : ℝ) (H : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ) :
    neuralIterMatrix (fun _ ↦ circulantDiffusion4) a (fun _ ↦ -2) p interiorMask4 dx dt θ H =
      neuralIterMatrix (fun _ ↦ diffusionToeplitz4) a (fun _ ↦ -2) p interiorMask4 dx dt θ H := by
  rw [neuralIterMatrix_def, neuralIterMatrix_def,
    semiImplicitIterMatrix_circulantDiffusion4_eq a p dx dt θ]

/-- Periodic row-circulant stencil and 3-layer bias-free linear CNN counterexample on `Fin 4`
where `neuralIter` is contractive (`‖L'‖ ≤ 4/5`) and valid at `(1, 1/8, 1)` yet diverges
(`23/9 ≤ ρ(L')`) at `(1, 1, 1)` despite `‖Λ 0‖ < 1 / ‖D 0 - d 0 • 1‖` and `‖L‖ < 1`. -/
theorem exists_circulant_counterexample_lemma4_and_corollary5 :
    ∃ (D : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 1 → Fin 4 → ℝ) (d : Fin 1 → ℝ)
      (p : Fin 1 → ℕ) (G : Matrix (Fin 4) (Fin 4) ℝ) (H : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ)
      (dx' dt' θ' dx dt θ : ℝ),
      (∀ i, IsToeplitzMatrix (D i)) ∧
      (∀ i, ∃ r : Fin 4 → ℝ, offDiagStencil (D i) (d i) = Matrix.rowCirculant r) ∧
      (∀ i, Matrix.diag (offDiagStencil (D i) (d i)) = 0) ∧ IsBinaryMask G ∧ ‖G‖ = 1 ∧
      (∀ i, H i *ᵥ 0 = 0 ∧ ∃ c₁ c₂ c₃ : Fin 4 → ℝ,
        H i = Matrix.rowCirculant c₁ * Matrix.rowCirculant c₂ * Matrix.rowCirculant c₃) ∧
      ‖offDiagStencil (D 0) (d 0)‖ = 2 ∧ (0 < dx' ∧ 0 < dt' ∧ θ' ∈ Set.Ioc (0 : ℝ) 1) ∧
      IsUnit (semiImplicitDiagMatrix a d p dx' dt' θ') ∧
      ‖neuralIterMatrix D a d p G dx' dt' θ' H‖ ≤ 4 / 5 ∧
      (∀ u_t' bNext' : Fin 4 → ℝ, IsValidIterator (neuralIter D a d p G dx' dt' θ' u_t' bNext' H)
        ((1 - semiImplicitIterMatrix D a d p G dx' dt' θ')⁻¹ *ᵥ
          semiImplicitIterConst D a d p G dx' dt' θ' u_t' bNext')) ∧
      (0 < dx ∧ 0 < dt ∧ θ ∈ Set.Ioc (0 : ℝ) 1) ∧ IsUnit (semiImplicitDiagMatrix a d p dx dt θ) ∧
      (∀ i : Fin 1, ‖semiImplicitLambda a d p dx dt θ i‖ <
        1 / ∑ j : Fin 1, ‖offDiagStencil (D j) (d j)‖) ∧
      ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1 ∧
      (∀ u_t bNext : Fin 4 → ℝ, HasValidFixedPoint (semiImplicitIter D a d p G dx dt θ u_t bNext)) ∧
      (23 / 9 : ℝ) ≤ (neuralIterMatrix D a d p G dx dt θ H).perronRoot ∧
      (∀ u_t bNext : Fin 4 → ℝ,
        ¬ HasValidFixedPoint (neuralIter D a d p G dx dt θ u_t bNext H)) := by
  let D : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ circulantDiffusion4
  let a : Fin 1 → Fin 4 → ℝ := fun _ _ ↦ 1; let d : Fin 1 → ℝ := fun _ ↦ -2
  let p : Fin 1 → ℕ := fun _ ↦ 2; let H : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ (5 : ℝ) • 1
  have hrc1 : Matrix.rowCirculant (![1, 0, 0, 0] : Fin 4 → ℝ) = 1 := by
    ext r s; rw [Matrix.rowCirculant_apply, Matrix.one_apply]; fin_cases r <;> fin_cases s <;> rfl
  have hrc5 : Matrix.rowCirculant (![5, 0, 0, 0] : Fin 4 → ℝ) = (5 : ℝ) • 1 := by
    ext r s; rw [Matrix.rowCirculant_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases r <;> fin_cases s <;> norm_num
  have hL'_eighth : ‖neuralIterMatrix D a d p interiorMask4 1 (1 / 8) 1 H‖ ≤ 4 / 5 := by
    rw [neuralIterMatrix_circulantDiffusion4_eq]
    exact l2_opNorm_neuralIterMatrix_diffusionToeplitz4_eighth_le
  have hL_eighth : ‖semiImplicitIterMatrix D a d p interiorMask4 1 (1 / 8) 1‖ < 1 := by
    have hLam0 := l2_opNorm_semiImplicitLambda_diffusion4 (dt := 1 / 8) (by positivity) 0
    have hle := l2_opNorm_semiImplicitIterMatrix_le_of_binaryMask_aux D a d p
      isBinaryMask_interiorMask4 1 (1 / 8) 1
    rw [Fin.sum_univ_one, hLam0, l2_opNorm_offDiagStencil_circulantDiffusion4] at hle; linarith
  have hL_test : ‖semiImplicitIterMatrix D a d p interiorMask4 1 1 1‖ < 1 := by
    rw [semiImplicitIterMatrix_circulantDiffusion4_eq]
    exact (not_hasValidFixedPoint_neuralIter_diffusionToeplitz4 0 0).2.2.1
  have hPerron_test :
      (23 / 9 : ℝ) ≤ (neuralIterMatrix D a d p interiorMask4 1 1 1 H).perronRoot := by
    rw [neuralIterMatrix_circulantDiffusion4_eq]
    exact perronRoot_neuralIterMatrix_diffusionToeplitz4_ge
  refine ⟨D, a, d, p, interiorMask4, H, 1, 1 / 8, 1, 1, 1, 1,
    fun _ ↦ isToeplitzMatrix_circulantDiffusion4,
    fun _ ↦ ⟨![0, 1, 0, 1], offDiagStencil_circulantDiffusion4_eq_rowCirculant⟩,
    fun _ ↦ diag_offDiagStencil_circulantDiffusion4, isBinaryMask_interiorMask4,
    l2_opNorm_interiorMask4, fun _ ↦ ⟨Matrix.mulVec_zero _, ![5, 0, 0, 0], ![1, 0, 0, 0],
      ![1, 0, 0, 0], by rw [hrc1, hrc5, mul_one, mul_one]⟩,
    l2_opNorm_offDiagStencil_circulantDiffusion4,
    ⟨by norm_num, by norm_num, Set.mem_Ioc.mpr ⟨by norm_num, le_rfl⟩⟩,
    isUnit_semiImplicitDiagMatrix_diffusion4 (by norm_num), hL'_eighth,
    fun u_t' bNext' ↦ isValidIterator_neuralIter_of_l2_opNorm_lt_one_aux hL_eighth
      (hL'_eighth.trans_lt (by norm_num)) u_t' bNext',
    ⟨by norm_num, by norm_num, Set.mem_Ioc.mpr ⟨by norm_num, le_rfl⟩⟩,
    isUnit_semiImplicitDiagMatrix_diffusion4 (by norm_num), ?_, hL_test,
    fun u_t bNext ↦ by rw [semiImplicitIter_def, hasValidFixedPoint_affineIter_iff]; exact
      (perronRoot_le_l2_opNorm _).trans_lt hL_test,
    hPerron_test, fun u_t bNext ↦ by
      rw [funext (neuralIter_eq_affineIter D a d p interiorMask4 1 1 1 u_t bNext H),
        hasValidFixedPoint_affineIter_iff]; linarith⟩
  intro i; have hLam := l2_opNorm_semiImplicitLambda_diffusion4 (dt := 1) zero_le_one i
  rw [Fin.sum_univ_one, l2_opNorm_offDiagStencil_circulantDiffusion4, hLam]; norm_num

end Counterexamples

/-! ### 3. Repaired contraction-budget and $H$-adjusted validity criteria -/

section RepairedValidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

private lemma l2_opNorm_semiImplicitIterMatrix_lt_one_of_norm_budget
    {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ}
    {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ}
    (hBudget : ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ *
      (‖offDiagStencil (D i) (d i) - H i‖ +
        ‖H i‖ * ‖semiImplicitIterMatrix D a d p G dx dt θ‖) < 1) :
    ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1 := by
  set L := semiImplicitIterMatrix D a d p G dx dt θ
  by_contra hnot; have h1le : 1 ≤ ‖L‖ := not_lt.mp hnot
  have hsum_le : ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ *
        ‖offDiagStencil (D i) (d i)‖ ≤
      ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ *
        (‖offDiagStencil (D i) (d i) - H i‖ + ‖H i‖ * ‖L‖) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (by linarith [norm_le_norm_sub_add (offDiagStencil (D i) (d i)) (H i),
        mul_le_mul_of_nonneg_left h1le (norm_nonneg (H i))]) (norm_nonneg _)
  linarith [l2_opNorm_semiImplicitIterMatrix_le_of_binaryMask_aux D a d p hG dx dt θ]

/-- Under `∑ i, ‖Λ i‖ * (‖D i - d i • 1 - H i‖ + ‖H i‖ * ‖L‖) < 1` and binary mask `G`,
`neuralIterMatrix` has Euclidean operator norm `< 1`. -/
theorem l2_opNorm_neuralIterMatrix_lt_one_of_norm_budget {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ} (hBudget : ∑ i : Fin N,
      ‖semiImplicitLambda a d p dx dt θ i‖ * (‖offDiagStencil (D i) (d i) - H i‖ +
        ‖H i‖ * ‖semiImplicitIterMatrix D a d p G dx dt θ‖) < 1) :
    ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1 := by
  have hnn : 0 ≤ ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ *
      (‖offDiagStencil (D i) (d i) - H i‖ +
        ‖H i‖ * ‖semiImplicitIterMatrix D a d p G dx dt θ‖) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [(l2_opNorm_neuralIterMatrix_le D a d p G dx dt θ H).trans
    (mul_le_mul_of_nonneg_right hG.l2_opNorm_le_one hnn)]

/-- Under a binary mask `G` and the contraction-budget bound, `neuralIterMatrix` has spectral
radius `< 1`. -/
theorem perronRoot_neuralIterMatrix_lt_one_of_norm_budget {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ} (hBudget : ∑ i : Fin N,
      ‖semiImplicitLambda a d p dx dt θ i‖ * (‖offDiagStencil (D i) (d i) - H i‖ +
        ‖H i‖ * ‖semiImplicitIterMatrix D a d p G dx dt θ‖) < 1) :
    (neuralIterMatrix D a d p G dx dt θ H).perronRoot < 1 :=
  (perronRoot_le_l2_opNorm _).trans_lt (l2_opNorm_neuralIterMatrix_lt_one_of_norm_budget hG hBudget)

/-- Under a binary mask `G` and `∑ i, ‖Λ i‖ * (‖D i - d i • 1 - H i‖ + ‖H i‖ * ‖L‖) < 1`,
`neuralIter` is a valid iterator converging to `(1 - L)⁻¹ *ᵥ k`. -/
theorem isValidIterator_neuralIter_of_norm_budget {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ} (hBudget : ∑ i : Fin N,
      ‖semiImplicitLambda a d p dx dt θ i‖ * (‖offDiagStencil (D i) (d i) - H i‖ +
        ‖H i‖ * ‖semiImplicitIterMatrix D a d p G dx dt θ‖) < 1) (u_t bNext : ι → ℝ) :
    IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H)
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        semiImplicitIterConst D a d p G dx dt θ u_t bNext) :=
  isValidIterator_neuralIter_of_l2_opNorm_lt_one_aux
    (l2_opNorm_semiImplicitIterMatrix_lt_one_of_norm_budget hG hBudget)
    (l2_opNorm_neuralIterMatrix_lt_one_of_norm_budget hG hBudget) u_t bNext

/-- Relaxation budget bound `‖X - α • X‖ + ‖α • X‖ * L_norm ≤ ‖X‖` for `0 ≤ α` and
`α * (1 + L_norm) ≤ 2` when `L_norm ≤ 1`. -/
theorem norm_budget_smul_offDiagStencil (X : Matrix ι ι ℝ) {L_norm α : ℝ} (hL1 : L_norm ≤ 1)
    (hα0 : 0 ≤ α) (hα2 : α * (1 + L_norm) ≤ 2) :
    ‖X - α • X‖ + ‖α • X‖ * L_norm ≤ ‖X‖ := by
  rw [show X - α • X = (1 - α) • X by rw [sub_smul, one_smul], norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα0]
  have hcoeff : |1 - α| + α * L_norm ≤ 1 := by
    rcases le_or_gt α 1 with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; nlinarith
    · rw [abs_of_neg (sub_neg.mpr hgt)]; linarith
  linarith [mul_le_mul_of_nonneg_right hcoeff (norm_nonneg X)]

/-- Every relaxation family `H i = α i • offDiagStencil (D i) (d i)` with
`α i ∈ Set.Icc 0 (2 / (1 + ‖L‖))` yields a valid neural iterator under `∑ i, ‖Λ i‖ * ‖X i‖ < 1`. -/
theorem isValidIterator_neuralIter_smul_offDiagStencil {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} (hSum : ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ *
      ‖offDiagStencil (D i) (d i)‖ < 1) {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, α i ∈ Set.Icc 0 (2 / (1 + ‖semiImplicitIterMatrix D a d p G dx dt θ‖)))
    (u_t bNext : ι → ℝ) :
    IsValidIterator
      (neuralIter D a d p G dx dt θ u_t bNext (fun i ↦ α i • offDiagStencil (D i) (d i)))
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        semiImplicitIterConst D a d p G dx dt θ u_t bNext) := by
  set L := semiImplicitIterMatrix D a d p G dx dt θ
  have hL_le_one : ‖L‖ ≤ 1 :=
    (l2_opNorm_semiImplicitIterMatrix_le_of_binaryMask_aux D a d p hG dx dt θ).trans hSum.le
  refine isValidIterator_neuralIter_of_norm_budget hG (lt_of_le_of_lt ?_ hSum) u_t bNext
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (norm_budget_smul_offDiagStencil (offDiagStencil (D i) (d i)) hL_le_one (hα i).1
      ((le_div_iff₀ (by positivity : 0 < 1 + ‖L‖)).mp (hα i).2)) (norm_nonneg _)

private lemma sum_mul_lt_one_of_forall_mul_sum_lt_one {w c : Fin N → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i : Fin N, w i * (∑ j : Fin N, c j) < 1) : ∑ i : Fin N, w i * c i < 1 := by
  set S := ∑ j : Fin N, c j
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ hc j : 0 ≤ S) with hS0 | hSpos
  · have hc0 : ∀ i : Fin N, c i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hc j).mp hS0.symm i (Finset.mem_univ i)
    simp [hc0]
  · obtain ⟨i₀, _, hi₀⟩ : ∃ i₀ ∈ Finset.univ, 0 < c i₀ := by
      by_contra hall; push Not at hall
      have h0 : S = 0 :=
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j (Finset.mem_univ j)) (hc j)
      linarith
    have hmul_lt : (∑ i : Fin N, w i * c i) * S < 1 * S := by
      rw [Finset.sum_mul, one_mul]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · linarith [mul_le_mul_of_nonneg_right (h i).le (hc i)]
      · linarith [mul_lt_mul_of_pos_right (h i₀) hi₀]
    exact lt_of_mul_lt_mul_right hmul_lt hSpos.le

/-- Division-free $H$-adjusted step-size contraction bound for `semiImplicitIterMatrix` and
`neuralIterMatrix`. -/
theorem l2_opNorm_lt_one_of_lambda_mul_adjusted_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ}
    (hLam : ∀ i, ‖semiImplicitLambda a d p dx dt θ i‖ * neuralAdjustedStencilSum D d H < 1) :
    ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1 ∧
      ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1 := by
  have hAdjSum : ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ *
      (‖offDiagStencil (D i) (d i) - H i‖ + ‖H i‖) < 1 :=
    sum_mul_lt_one_of_forall_mul_sum_lt_one (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i ↦ by rw [← neuralAdjustedStencilSum_def]; exact hLam i)
  have hXSum : ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ *
      ‖offDiagStencil (D i) (d i)‖ < 1 :=
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (norm_nonneg _)) hAdjSum
  have hL_lt := (l2_opNorm_semiImplicitIterMatrix_le_of_binaryMask_aux D a d p hG dx dt θ).trans_lt
    hXSum
  exact ⟨hL_lt, (l2_opNorm_neuralIterMatrix_le_of_binaryMask_of_le_one D a d p hG dx dt θ hL_lt.le
    H).trans_lt hAdjSum⟩

/-- Division-free $H$-adjusted step-size validity theorem for `neuralIter`. -/
theorem isValidIterator_neuralIter_of_lambda_mul_adjusted_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ}
    (hLam : ∀ i, ‖semiImplicitLambda a d p dx dt θ i‖ * neuralAdjustedStencilSum D d H < 1)
    (u_t bNext : ι → ℝ) :
    IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H)
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        semiImplicitIterConst D a d p G dx dt θ u_t bNext) := by
  obtain ⟨hL_lt, hL'_lt⟩ := l2_opNorm_lt_one_of_lambda_mul_adjusted_lt_one hG hLam
  exact isValidIterator_neuralIter_of_l2_opNorm_lt_one_aux hL_lt hL'_lt u_t bNext

/-- Reciprocal $H$-adjusted step-size contraction bound `‖neuralIterMatrix ...‖ < 1`. -/
theorem l2_opNorm_neuralIterMatrix_lt_one_of_lambda_lt_inv_adjusted {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ} (hPos : 0 < neuralAdjustedStencilSum D d H)
    (hLam : ∀ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ <
      1 / neuralAdjustedStencilSum D d H) :
    ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1 :=
  (l2_opNorm_lt_one_of_lambda_mul_adjusted_lt_one hG fun i ↦ (lt_div_iff₀ hPos).mp (hLam i)).2

/-- Reciprocal $H$-adjusted step-size validity theorem for `neuralIter`. -/
theorem isValidIterator_neuralIter_of_lambda_lt_inv_adjusted {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} {H : Fin N → Matrix ι ι ℝ} (hPos : 0 < neuralAdjustedStencilSum D d H)
    (hLam : ∀ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ <
      1 / neuralAdjustedStencilSum D d H) (u_t bNext : ι → ℝ) :
    IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H)
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        semiImplicitIterConst D a d p G dx dt θ u_t bNext) :=
  isValidIterator_neuralIter_of_lambda_mul_adjusted_lt_one hG
    (fun i ↦ (lt_div_iff₀ hPos).mp (hLam i)) u_t bNext

end RepairedValidity

/-! ### 4. Parameter generalization across states, boundaries, coefficients, and step sizes -/

section Generalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- `neuralIter` admits a valid fixed point iff `(neuralIterMatrix ... H).perronRoot < 1`. -/
theorem hasValidFixedPoint_neuralIter_iff_perronRoot_lt_one (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) (H : Fin N → Matrix ι ι ℝ) :
    HasValidFixedPoint (neuralIter D a d p G dx dt θ u_t bNext H) ↔
      (neuralIterMatrix D a d p G dx dt θ H).perronRoot < 1 := by
  rw [funext (neuralIter_eq_affineIter D a d p G dx dt θ u_t bNext H),
    hasValidFixedPoint_affineIter_iff]

/-- Unconditional state and boundary invariance of `HasValidFixedPoint` at fixed PDE parameters. -/
theorem hasValidFixedPoint_neuralIter_iff_other_state_boundary (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t u_t' bNext bNext' : ι → ℝ) (H : Fin N → Matrix ι ι ℝ) :
    HasValidFixedPoint (neuralIter D a d p G dx dt θ u_t bNext H) ↔
      HasValidFixedPoint (neuralIter D a d p G dx dt θ u_t' bNext' H) := by
  rw [hasValidFixedPoint_neuralIter_iff_perronRoot_lt_one,
    hasValidFixedPoint_neuralIter_iff_perronRoot_lt_one]

/-- Unconditional generalization across initial state `u_t` and Dirichlet boundary data `bNext` at
fixed `(D, a, d, p, G, dx, dt, θ, H)` with no norm restriction on `semiImplicitLambda` or `H`. -/
theorem isValidIterator_neuralIter_generalize_state_boundary {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    {u_t u_t' bNext bNext' uStar uStar' : ι → ℝ} {H : Fin N → Matrix ι ι ℝ}
    (hValid' : IsValidIterator (neuralIter D a d p G dx dt θ u_t' bNext' H) uStar')
    (hfix : semiImplicitIter D a d p G dx dt θ u_t bNext uStar = uStar) :
    IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H) uStar :=
  (isValidIterator_neuralIter_iff_perronRoot_lt_one H hfix).mpr
    ((hasValidFixedPoint_neuralIter_iff_perronRoot_lt_one D a d p G dx dt θ u_t' bNext' H).mp
      ⟨uStar', hValid'⟩)

/-- Full parameter generalization across `(a, u_t, bNext, dx, dt, θ)` under the $H$-adjusted
step-size bound `‖Λ i‖ < 1 / neuralAdjustedStencilSum D d H`. -/
theorem isValidIterator_neuralIter_generalize_params {D : Fin N → Matrix ι ι ℝ} {d : Fin N → ℝ}
    {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) {H : Fin N → Matrix ι ι ℝ}
    (hPos : 0 < neuralAdjustedStencilSum D d H) (a : Fin N → ι → ℝ) {dx dt θ : ℝ} (hdt : dt ≠ 0)
    (hM : IsUnit (semiImplicitDiagMatrix a d p dx dt θ))
    (hLam : ∀ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ <
      1 / neuralAdjustedStencilSum D d H) (u_t bNext : ι → ℝ) :
    let uStar := (1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
      semiImplicitIterConst D a d p G dx dt θ u_t bNext
    IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H) uStar ∧
      G *ᵥ ((1 / dt) • (uStar - u_t)) =
        G *ᵥ (θ • spatialOp D a p dx uStar + (1 - θ) • spatialOp D a p dx u_t) ∧
      (1 - G) *ᵥ uStar = (1 - G) *ᵥ bNext := by
  intro uStar
  obtain ⟨hL_lt, _⟩ := l2_opNorm_lt_one_of_lambda_mul_adjusted_lt_one hG
    fun i ↦ (lt_div_iff₀ hPos).mp (hLam i)
  have hPsi := isValidIterator_affineIter_inv_one_sub ((perronRoot_le_l2_opNorm _).trans_lt hL_lt)
    (semiImplicitIterConst D a d p G dx dt θ u_t bNext)
  have hfix : semiImplicitIter D a d p G dx dt θ u_t bNext uStar = uStar := by
    rw [semiImplicitIter_def]; exact (isValidIterator_iff.mp hPsi).1
  have hPDE := (semiImplicitIter_fixedPt_iff_pde_and_boundary hG hdt hM u_t bNext uStar).mp hfix
  exact ⟨isValidIterator_neuralIter_of_lambda_lt_inv_adjusted hG hPos hLam u_t bNext,
    hPDE.1, hPDE.2⟩

/-- Existence of a positive valid time-step window `(0, dt₀)` for arbitrary learned linear
corrections `H`, spatial step `0 < dx`, and implicitness weight `θ ∈ Set.Ioc 0 1`. -/
theorem exists_dt_pos_forall_lt_neuralIter_valid (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    (H : Fin N → Matrix ι ι ℝ) (u_t bNext : ι → ℝ) {dx θ : ℝ} (hdx : 0 < dx)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) : ∃ dt₀ > 0, ∀ dt ∈ Set.Ioo 0 dt₀,
      IsUnit (semiImplicitDiagMatrix a d p dx dt θ) ∧ ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1 ∧
      IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H)
        ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
          semiImplicitIterConst D a d p G dx dt θ u_t bNext) := by
  let C₁ : ℝ := ∑ x : ι, ∑ j : Fin N, |a j x * d j| / dx ^ p j
  let C₂ : ℝ := ∑ i : Fin N, ∑ x : ι, 2 * (|a i x| / dx ^ p i)
  let S : ℝ := neuralAdjustedStencilSum D d H
  have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun j _ ↦
    div_nonneg (abs_nonneg _) (pow_pos hdx (p j)).le
  have hC₂_nn : 0 ≤ C₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg zero_le_two (div_nonneg (abs_nonneg _) (pow_pos hdx (p i)).le)
  have hS_nn : 0 ≤ S := neuralAdjustedStencilSum_nonneg D d H
  refine ⟨min (1 / (2 * (C₁ + 1))) (1 / (C₂ * S + 1)), lt_min (by positivity) (by positivity),
    fun dt hdt ↦ ?_⟩
  have hdt_pos : 0 < dt := hdt.1
  have hdtC₁ : dt * C₁ < 1 / 2 := by
    nlinarith [(lt_div_iff₀ (by positivity : 0 < 2 * (C₁ + 1))).mp
      (hdt.2.trans_le (min_le_left _ _))]
  have hDiag_half : ∀ x : ι, 1 / 2 < semiImplicitDiagEntry a d p dx dt θ x := fun x ↦ by
    rw [semiImplicitDiagEntry_def]
    have hsum_le : ∑ j : Fin N, a j x * d j / dx ^ p j ≤ C₁ :=
      (Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans_eq
        (by rw [abs_div, abs_of_pos (pow_pos hdx (p j))])).trans
        (Finset.single_le_sum (f := fun y : ι ↦ ∑ j : Fin N, |a j y * d j| / dx ^ p j)
          (fun y _ ↦ Finset.sum_nonneg fun j _ ↦
            div_nonneg (abs_nonneg _) (pow_pos hdx (p j)).le) (Finset.mem_univ x))
    have h1 := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hθ.1.le hdt_pos.le)
    have h2 := mul_le_mul_of_nonneg_right hθ.2 (mul_nonneg hdt_pos.le hC₁_nn)
    linarith
  have hUnit : IsUnit (semiImplicitDiagMatrix a d p dx dt θ) :=
    (isUnit_semiImplicitDiagMatrix_iff a d p dx dt θ).mpr fun x ↦ by linarith [hDiag_half x]
  have hLam_le : ∀ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ ≤ dt * C₂ := fun i ↦ by
    rw [l2_opNorm_semiImplicitLambda hUnit i]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hdt_pos.le hC₂_nn)).mpr fun x ↦ ?_
    have hDx_pos : 0 < semiImplicitDiagEntry a d p dx dt θ x := by linarith [hDiag_half x]
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hθ.1,
      abs_of_pos hdt_pos, abs_of_pos (pow_pos hdx (p i)), abs_of_pos hDx_pos]
    have hdiv_le : (θ * dt * |a i x| / dx ^ p i) / semiImplicitDiagEntry a d p dx dt θ x ≤
        (1 * dt * |a i x| / dx ^ p i) / (1 / 2) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (hDiag_half x).le
      gcongr; exact hθ.2
    have hle_C₂ : 2 * (|a i x| / dx ^ p i) ≤ C₂ :=
      (Finset.single_le_sum (f := fun y : ι ↦ 2 * (|a i y| / dx ^ p i))
        (fun y _ ↦ mul_nonneg zero_le_two (div_nonneg (abs_nonneg _) (pow_pos hdx (p i)).le))
        (Finset.mem_univ x)).trans
        (Finset.single_le_sum (f := fun k : Fin N ↦ ∑ y : ι, 2 * (|a k y| / dx ^ p k))
          (fun k _ ↦ Finset.sum_nonneg fun y _ ↦
            mul_nonneg zero_le_two (div_nonneg (abs_nonneg _) (pow_pos hdx (p k)).le))
          (Finset.mem_univ i))
    exact (hdiv_le.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hle_C₂ hdt_pos.le)
  have hLam_mul : ∀ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * S < 1 := fun i ↦ by
    have hmul : dt * (C₂ * S + 1) < 1 :=
      (lt_div_iff₀ (by positivity)).mp (hdt.2.trans_le (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_right (hLam_le i) hS_nn]
  exact ⟨hUnit, (l2_opNorm_lt_one_of_lambda_mul_adjusted_lt_one hG hLam_mul).2,
    isValidIterator_neuralIter_of_lambda_mul_adjusted_lt_one hG hLam_mul u_t bNext⟩

end Generalization

end Papers.arxiv_2109_01467
