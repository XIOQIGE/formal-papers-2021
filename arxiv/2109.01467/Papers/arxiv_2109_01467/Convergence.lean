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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2109_01467.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Convergence, Contraction Improvement, and Convexity of the Semi-Implicit Neural Solver

Spectral-radius and Euclidean operator-norm contraction bounds for the $\theta$-semi-implicit
Dirichlet solver, quantitative small-time-step validity of the standard iterator, two-step
squaring and strict contraction improvement under the off-diagonal stencil specialization of the
neural correction operators, and convexity and openness of the neural spectral-norm contraction
region in both matrix and Euclidean Fréchet-derivative formulations.

## Main declarations

* **Operator-norm contraction bounds and validity of the standard semi-implicit iterator**:
  `Papers.arxiv_2109_01467.l2_opNorm_semiImplicitIterMatrix_le`,
  `Papers.arxiv_2109_01467.perronRoot_semiImplicitIterMatrix_le`,
  `Papers.arxiv_2109_01467.l2_opNorm_semiImplicitIterMatrix_lt_one_of_sum_lt_one`,
  `Papers.arxiv_2109_01467.hasValidFixedPoint_semiImplicitIter_of_sum_lt_one`,
  `Papers.arxiv_2109_01467.l2_opNorm_semiImplicitIterMatrix_lt_one_of_lambda_mul_sum_lt_one`,
  `Papers.arxiv_2109_01467.isValidIterator_semiImplicitIter_of_lambda_lt_inv_sum`,
  `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_semiImplicitIter_valid`,
  `Papers.arxiv_2109_01467.exists_params_semiImplicitIter_valid`.
* **Neural iterator specializations, two-step squaring identity, and contraction improvement**:
  `Papers.arxiv_2109_01467.neuralIterMatrix_zero`,
  `Papers.arxiv_2109_01467.neuralIterConst_zero`,
  `Papers.arxiv_2109_01467.neuralIter_zero`,
  `Papers.arxiv_2109_01467.neuralIterMatrix_offDiagStencil`,
  `Papers.arxiv_2109_01467.neuralIterConst_offDiagStencil`,
  `Papers.arxiv_2109_01467.neuralIter_offDiagStencil_eq_add_mul_sub`,
  `Papers.arxiv_2109_01467.IsBinaryMask.neuralIter_offDiagStencil_eq_add_mul_sub`,
  `Papers.arxiv_2109_01467.neuralIter_offDiagStencil_eq_iterate_two`,
  `Papers.arxiv_2109_01467.perronRoot_neuralIterMatrix_offDiagStencil`,
  `Papers.arxiv_2109_01467.exists_H_neuralIterMatrix_norm_le_sq`,
  `Papers.arxiv_2109_01467.exists_H_neuralIterMatrix_norm_lt`.
* **Convexity, continuity, openness, and Euclidean Jacobian formulation of the neural solver**:
  `Papers.arxiv_2109_01467.neuralIterMatrix_affine_comb`,
  `Papers.arxiv_2109_01467.convexOn_l2_opNorm_neuralIterMatrix`,
  `Papers.arxiv_2109_01467.continuous_neuralIterMatrix`,
  `Papers.arxiv_2109_01467.continuous_l2_opNorm_neuralIterMatrix`,
  `Papers.arxiv_2109_01467.convex_and_isOpen_neuralIterMatrix_norm_lt_one`,
  `Papers.arxiv_2109_01467.neuralIterEuclidean`,
  `Papers.arxiv_2109_01467.neuralIterEuclidean_eq_toEuclideanCLM_add`,
  `Papers.arxiv_2109_01467.hasFDerivAt_neuralIterEuclidean`,
  `Papers.arxiv_2109_01467.differentiable_neuralIterEuclidean`,
  `Papers.arxiv_2109_01467.fderiv_neuralIterEuclidean`,
  `Papers.arxiv_2109_01467.norm_fderiv_neuralIterEuclidean`,
  `Papers.arxiv_2109_01467.convex_and_isOpen_norm_fderiv_neuralIterEuclidean_lt_one`,
  `Papers.arxiv_2109_01467.zero_mem_neuralIterMatrix_norm_lt_one`,
  `Papers.arxiv_2109_01467.offDiagStencil_mem_neuralIterMatrix_norm_lt_one`,
  `Papers.arxiv_2109_01467.nonempty_neuralIterMatrix_norm_lt_one_of_sum_lt_one`,
  `Papers.arxiv_2109_01467.hasValidFixedPoint_neuralIter_of_mem_norm_lt_one`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_mem_norm_lt_one`.
* **Concrete 1D Dirichlet central-difference diffusion witness on `Fin 3`**:
  `Papers.arxiv_2109_01467.fin3DiffusionMask`,
  `Papers.arxiv_2109_01467.fin3LaplacianStencil`,
  `Papers.arxiv_2109_01467.fin3_diffusion_semiImplicit_and_neural_witness`.

## Source correspondence

Formalizes `\label{thm1}`, Eq. (12), and `\label{thm3}` of `arXiv:2109.01467v1`
(`02_methodology.tex`, `04_appendices.tex`):
* `02_methodology.tex:42-50` (`\label{thm1}`), `04_appendices.tex:3-13`:
  `Papers.arxiv_2109_01467.l2_opNorm_semiImplicitIterMatrix_le`,
  `Papers.arxiv_2109_01467.perronRoot_semiImplicitIterMatrix_le`,
  `Papers.arxiv_2109_01467.l2_opNorm_semiImplicitIterMatrix_lt_one_of_sum_lt_one`,
  `Papers.arxiv_2109_01467.hasValidFixedPoint_semiImplicitIter_of_sum_lt_one`,
  `Papers.arxiv_2109_01467.l2_opNorm_semiImplicitIterMatrix_lt_one_of_lambda_mul_sum_lt_one`,
  `Papers.arxiv_2109_01467.isValidIterator_semiImplicitIter_of_lambda_lt_inv_sum`,
  `Papers.arxiv_2109_01467.exists_dt_pos_forall_lt_semiImplicitIter_valid`,
  `Papers.arxiv_2109_01467.exists_params_semiImplicitIter_valid`.
* `02_methodology.tex:81-86` (Eq. 12):
  `Papers.arxiv_2109_01467.neuralIterMatrix_zero`,
  `Papers.arxiv_2109_01467.neuralIterConst_zero`,
  `Papers.arxiv_2109_01467.neuralIter_zero`,
  `Papers.arxiv_2109_01467.neuralIterMatrix_offDiagStencil`,
  `Papers.arxiv_2109_01467.neuralIterConst_offDiagStencil`,
  `Papers.arxiv_2109_01467.neuralIter_offDiagStencil_eq_add_mul_sub`,
  `Papers.arxiv_2109_01467.IsBinaryMask.neuralIter_offDiagStencil_eq_add_mul_sub`,
  `Papers.arxiv_2109_01467.neuralIter_offDiagStencil_eq_iterate_two`,
  `Papers.arxiv_2109_01467.perronRoot_neuralIterMatrix_offDiagStencil`,
  `Papers.arxiv_2109_01467.exists_H_neuralIterMatrix_norm_le_sq`,
  `Papers.arxiv_2109_01467.exists_H_neuralIterMatrix_norm_lt`.
* `02_methodology.tex:90-96` (`\label{thm3}`), `04_appendices.tex:15-18`:
  `Papers.arxiv_2109_01467.neuralIterMatrix_affine_comb`,
  `Papers.arxiv_2109_01467.convexOn_l2_opNorm_neuralIterMatrix`,
  `Papers.arxiv_2109_01467.continuous_neuralIterMatrix`,
  `Papers.arxiv_2109_01467.continuous_l2_opNorm_neuralIterMatrix`,
  `Papers.arxiv_2109_01467.convex_and_isOpen_neuralIterMatrix_norm_lt_one`,
  `Papers.arxiv_2109_01467.neuralIterEuclidean`,
  `Papers.arxiv_2109_01467.fderiv_neuralIterEuclidean`,
  `Papers.arxiv_2109_01467.norm_fderiv_neuralIterEuclidean`,
  `Papers.arxiv_2109_01467.convex_and_isOpen_norm_fderiv_neuralIterEuclidean_lt_one`,
  `Papers.arxiv_2109_01467.zero_mem_neuralIterMatrix_norm_lt_one`,
  `Papers.arxiv_2109_01467.offDiagStencil_mem_neuralIterMatrix_norm_lt_one`,
  `Papers.arxiv_2109_01467.nonempty_neuralIterMatrix_norm_lt_one_of_sum_lt_one`,
  `Papers.arxiv_2109_01467.hasValidFixedPoint_neuralIter_of_mem_norm_lt_one`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_of_mem_norm_lt_one`.

## Formalization notes

Formalization notes regarding minor statement and proof details in `02_methodology.tex` and
`04_appendices.tex`:
* In `04_appendices.tex:7-12` (proof of `\label{thm1}`), the summation lower limits `\sum_{i=i}^N`
  and `\sum_{j=i}^N` are typographical variants of `\sum_{i=1}^N` and `\sum_{j=1}^N`. Moreover,
  when $G = 0$ (an all-boundary grid), $\|G\| = 0 \le 1$ rather than $\|G\| = 1$, so the inequality
  $\|L\| \le \sum_{i=1}^N \|\Lambda_i\| \|D_i - d_i I\|$ uses $\|G\| \le 1$
  (`IsBinaryMask.l2_opNorm_le_one`). The reciprocal condition
  $\|\Lambda_i\| < 1 / \sum_{j=1}^N \|D_j - d_j I\|$ requires
  $\sum_{j=1}^N \|D_j - d_j I\| > 0$ (`isValidIterator_semiImplicitIter_of_lambda_lt_inv_sum`),
  whereas the division-free product form
  $\|\Lambda_i\| \sum_{j=1}^N \|D_j - d_j I\| < 1$
  (`l2_opNorm_semiImplicitIterMatrix_lt_one_of_lambda_mul_sum_lt_one`) holds unconditionally.
* In `02_methodology.tex:82-85` (Eq. 12), because $L = G \sum_{i=1}^N \Lambda_i (D_i - d_i I)$
  already includes left multiplication by $G$, substituting $H_i = D_i - d_i I$ into
  $\Phi_H(u) = \Psi(u) + G \sum_{i=1}^N \Lambda_i H_i (\Psi(u) - u)$ yields
  $\Phi_H(u) = \Psi(u) + L(\Psi(u) - u) = \Psi^2(u)$ unconditionally for any matrix $G$
  (`neuralIter_offDiagStencil_eq_iterate_two`), while the intermediate expression
  $\Psi(u) + G L(\Psi(u) - u)$ holds whenever $G^2 = G$
  (`neuralIter_offDiagStencil_eq_add_mul_sub`).
* In `02_methodology.tex:90-96` (`\label{thm3}`) and `04_appendices.tex:15-18`, the map
  $H \mapsto L'(H) = L + G \sum_{i=1}^N \Lambda_i H_i (L - I)$ is affine (rather than homogeneous
  linear when $L \ne 0$) in $H$, which still preserves convexity of $H \mapsto \|L'(H)\|$
  (`neuralIterMatrix_affine_comb`, `convexOn_l2_opNorm_neuralIterMatrix`). Since $\Phi_H(u) =
  L' u + k'$ is affine in $u$, "the spectral norm of $\Phi_H(u)$" denotes the Euclidean operator
  norm $\|L'\|$, equivalently the operator norm of the Fréchet derivative $D\Phi_H(u)$ on
  `EuclideanSpace ℝ ι` (`norm_fderiv_neuralIterEuclidean`). Finally, because $\|L'(H)\| \ge 0$ may
  vanish, $\{H \mid \|L'(H)\| < 1\}$ is the preimage of $(-\infty, 1)$ under the continuous map
  $H \mapsto \|L'(H)\|$ (`convex_and_isOpen_neuralIterMatrix_norm_lt_one`).
-/

@[expose] public section

open scoped BigOperators Matrix Topology Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2109_01467

/-! ### 1. Operator-norm contraction bounds and validity of the standard semi-implicit iterator -/

section StandardConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- Submultiplicative and triangle-inequality upper bound on the Euclidean `L²` operator norm of
`semiImplicitIterMatrix`. -/
theorem l2_opNorm_semiImplicitIterMatrix_le (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) :
    ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ≤
      ‖G‖ * ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖ := by
  rw [semiImplicitIterMatrix_def]
  calc
    ‖G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * offDiagStencil (D i) (d i)‖
        ≤ ‖G‖ * ‖∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * offDiagStencil (D i) (d i)‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ ‖G‖ * ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i * offDiagStencil (D i) (d i)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg G)
    _ ≤ ‖G‖ * ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Matrix.l2_opNorm_mul _ _)
        (norm_nonneg G)

/-- Upper bound on the real spectral radius `perronRoot` of `semiImplicitIterMatrix` in terms of
`‖G‖` and the weighted off-diagonal stencil norms. -/
theorem perronRoot_semiImplicitIterMatrix_le (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) :
    (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot ≤
      ‖G‖ * ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖ :=
  (perronRoot_le_l2_opNorm _).trans (l2_opNorm_semiImplicitIterMatrix_le D a d p G dx dt θ)

/-- For any binary boundary mask `G`, if the weighted sum of off-diagonal stencil norms
`∑ i, ‖semiImplicitLambda ... i‖ * ‖offDiagStencil (D i) (d i)‖` is strictly less than `1`, then
`‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1`. -/
theorem l2_opNorm_semiImplicitIterMatrix_lt_one_of_sum_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ}
    (hsum :
      ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖ < 1) :
    ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1 := by
  have hnonneg :
      0 ≤ ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    ‖semiImplicitIterMatrix D a d p G dx dt θ‖
        ≤ ‖G‖ * ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖ :=
      l2_opNorm_semiImplicitIterMatrix_le D a d p G dx dt θ
    _ ≤ 1 * ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖ :=
      mul_le_mul_of_nonneg_right hG.l2_opNorm_le_one hnonneg
    _ < 1 := by simpa only [one_mul] using hsum

/-- When `G` is a binary boundary mask and
`∑ i, ‖semiImplicitLambda ... i‖ * ‖offDiagStencil (D i) (d i)‖ < 1`, the iteration matrix
`L = semiImplicitIterMatrix ...` has real spectral radius strictly below `1`, `1 - L` is
nonsingular, and `semiImplicitIter` is a valid fixed-point iterator converging from every initial
vector to `(1 - L)⁻¹ *ᵥ semiImplicitIterConst ...`. -/
theorem hasValidFixedPoint_semiImplicitIter_of_sum_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} (u_t bNext : ι → ℝ)
    (hsum :
      ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖ < 1) :
    (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot < 1 ∧
      IsUnit (1 - semiImplicitIterMatrix D a d p G dx dt θ) ∧
      IsValidIterator (semiImplicitIter D a d p G dx dt θ u_t bNext)
        ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
          semiImplicitIterConst D a d p G dx dt θ u_t bNext) ∧
      HasValidFixedPoint (semiImplicitIter D a d p G dx dt θ u_t bNext) := by
  have hnorm := l2_opNorm_semiImplicitIterMatrix_lt_one_of_sum_lt_one hG hsum
  have hρ : (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot < 1 :=
    (perronRoot_le_l2_opNorm _).trans_lt hnorm
  have hvalid : IsValidIterator (semiImplicitIter D a d p G dx dt θ u_t bNext)
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        semiImplicitIterConst D a d p G dx dt θ u_t bNext) := by
    rw [semiImplicitIter_def]
    exact isValidIterator_affineIter_inv_one_sub hρ _
  exact ⟨hρ, isUnit_one_sub_of_perronRoot_lt_one hρ, hvalid, hasValidFixedPoint_iff.mpr ⟨_, hvalid⟩⟩

/-- Division-free uniform multiplier contraction bound: if `G` is a binary boundary mask and
`‖semiImplicitLambda ... i‖ * (∑ j, ‖offDiagStencil (D j) (d j)‖) < 1` for every `i : Fin N`, then
`‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1`. -/
theorem l2_opNorm_semiImplicitIterMatrix_lt_one_of_lambda_mul_sum_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ}
    (hLam : ∀ i : Fin N,
      ‖semiImplicitLambda a d p dx dt θ i‖ * (∑ j : Fin N, ‖offDiagStencil (D j) (d j)‖) < 1) :
    ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1 := by
  refine l2_opNorm_semiImplicitIterMatrix_lt_one_of_sum_lt_one hG ?_
  rcases isEmpty_or_nonempty (Fin N) with hEmpty | hNonempty
  · simp
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin N ↦ ‖semiImplicitLambda a d p dx dt θ i‖) Finset.univ_nonempty
    calc
      ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖
          ≤ ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i₀‖ * ‖offDiagStencil (D i) (d i)‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (norm_nonneg _)
      _ = ‖semiImplicitLambda a d p dx dt θ i₀‖ * ∑ j : Fin N, ‖offDiagStencil (D j) (d j)‖ := by
        rw [← Finset.mul_sum]
      _ < 1 := hLam i₀

/-- Reciprocal-sum sufficient condition for contraction and validity of `semiImplicitIter`: when
`G` is a binary boundary mask, the total off-diagonal stencil norm
`∑ j, ‖offDiagStencil (D j) (d j)‖` is strictly positive, and every multiplier norm
`‖semiImplicitLambda ... i‖` lies strictly below `1 / ∑ j, ‖offDiagStencil (D j) (d j)‖`, the
iteration matrix has `L²` operator norm strictly below `1` and `semiImplicitIter` is a valid
iterator with fixed point `(1 - L)⁻¹ *ᵥ k`. -/
theorem isValidIterator_semiImplicitIter_of_lambda_lt_inv_sum {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} (u_t bNext : ι → ℝ)
    (hOff : 0 < ∑ j : Fin N, ‖offDiagStencil (D j) (d j)‖)
    (hLam : ∀ i : Fin N,
      ‖semiImplicitLambda a d p dx dt θ i‖ < 1 / ∑ j : Fin N, ‖offDiagStencil (D j) (d j)‖) :
    ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1 ∧
      IsValidIterator (semiImplicitIter D a d p G dx dt θ u_t bNext)
        ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
          semiImplicitIterConst D a d p G dx dt θ u_t bNext) := by
  have hprod : ∀ i : Fin N,
      ‖semiImplicitLambda a d p dx dt θ i‖ * (∑ j : Fin N, ‖offDiagStencil (D j) (d j)‖) < 1 :=
    fun i ↦ (lt_div_iff₀ hOff).mp (hLam i)
  have hnorm := l2_opNorm_semiImplicitIterMatrix_lt_one_of_lambda_mul_sum_lt_one hG hprod
  have hρ : (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot < 1 :=
    (perronRoot_le_l2_opNorm _).trans_lt hnorm
  refine ⟨hnorm, ?_⟩
  rw [semiImplicitIter_def]
  exact isValidIterator_affineIter_inv_one_sub hρ _

/-- Quantitative small-time-step validity of the standard semi-implicit solver: for every finite
grid `ι`, spatial stencils `D`, coefficient fields `a`, central weights `d`, derivative orders `p`,
binary boundary mask `G`, spatial step `dx > 0`, and implicitness parameter `θ ∈ (0, 1]`, there
exists a positive time-step threshold `dt₀ > 0` such that for every `dt ∈ (0, dt₀)`, the diagonal
preconditioner `semiImplicitDiagMatrix` is nonsingular, the uniform product contraction bound holds
for all `i : Fin N`, `‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1`, and `semiImplicitIter`
admits a valid fixed point. -/
theorem exists_dt_pos_forall_lt_semiImplicitIter_valid (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    (u_t bNext : ι → ℝ) {dx θ : ℝ} (hdx : 0 < dx) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ dt₀ > 0, ∀ dt ∈ Set.Ioo (0 : ℝ) dt₀,
      IsUnit (semiImplicitDiagMatrix a d p dx dt θ) ∧
        (∀ i : Fin N,
          ‖semiImplicitLambda a d p dx dt θ i‖ *
            (∑ j : Fin N, ‖offDiagStencil (D j) (d j)‖) < 1) ∧
        ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1 ∧
        HasValidFixedPoint (semiImplicitIter D a d p G dx dt θ u_t bNext) := by
  let K₁ : ℝ := ∑ j : Fin N, ‖a j‖ * |d j| / dx ^ p j
  let S_off : ℝ := ∑ j : Fin N, ‖offDiagStencil (D j) (d j)‖
  let K₂ : ℝ := (∑ i : Fin N, ‖a i‖ / dx ^ p i) * S_off
  have hK₁_nonneg : 0 ≤ K₁ := Finset.sum_nonneg fun j _ ↦
    div_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (pow_pos hdx (p j)).le
  have hS_nonneg : 0 ≤ S_off := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hK₂_nonneg : 0 ≤ K₂ := mul_nonneg
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (pow_pos hdx (p i)).le) hS_nonneg
  have hden₁ : 0 < 2 * (K₁ + 1) := by linarith
  have hden₂ : 0 < 2 * (K₂ + 1) := by linarith
  let dt₀ : ℝ := min (1 / (2 * (K₁ + 1))) (1 / (2 * (K₂ + 1)))
  refine ⟨dt₀, lt_min (one_div_pos.mpr hden₁) (one_div_pos.mpr hden₂), ?_⟩
  intro dt ⟨hdt_pos, hdt_lt⟩
  have hdt₁ : dt * K₁ < 1 / 2 := by
    have hlt : dt < 1 / (2 * (K₁ + 1)) := lt_of_lt_of_le hdt_lt (min_le_left _ _)
    have hmul : dt * (2 * (K₁ + 1)) < 1 := (lt_div_iff₀ hden₁).mp hlt
    linarith
  have hdt₂ : 2 * dt * K₂ < 1 := by
    have hlt : dt < 1 / (2 * (K₂ + 1)) := lt_of_lt_of_le hdt_lt (min_le_right _ _)
    have hmul : dt * (2 * (K₂ + 1)) < 1 := (lt_div_iff₀ hden₂).mp hlt
    linarith
  have hentry : ∀ x : ι, 1 / 2 < semiImplicitDiagEntry a d p dx dt θ x := fun x ↦ by
    rw [semiImplicitDiagEntry_def]
    have hsum_le : |∑ j : Fin N, a j x * d j / dx ^ p j| ≤ K₁ := by
      calc
        |∑ j : Fin N, a j x * d j / dx ^ p j|
            ≤ ∑ j : Fin N, |a j x * d j / dx ^ p j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin N, |a j x| * |d j| / dx ^ p j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_div, abs_mul, abs_of_pos (pow_pos hdx (p j))]
        _ ≤ K₁ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hax : |a j x| ≤ ‖a j‖ := Real.norm_eq_abs (a j x) ▸ norm_le_pi_norm (a j) x
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hax (abs_nonneg _)) (pow_pos hdx (p j)).le
    have hθdt_nonneg : 0 ≤ θ * dt := mul_nonneg hθ.1.le hdt_pos.le
    have hterm : θ * dt * ∑ j : Fin N, a j x * d j / dx ^ p j ≤ dt * K₁ := by
      calc
        θ * dt * ∑ j : Fin N, a j x * d j / dx ^ p j
            ≤ θ * dt * |∑ j : Fin N, a j x * d j / dx ^ p j| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hθdt_nonneg
        _ ≤ 1 * dt * |∑ j : Fin N, a j x * d j / dx ^ p j| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ.2 hdt_pos.le) (abs_nonneg _)
        _ ≤ 1 * dt * K₁ := mul_le_mul_of_nonneg_left hsum_le (by linarith)
        _ = dt * K₁ := by ring
    linarith
  have hM : IsUnit (semiImplicitDiagMatrix a d p dx dt θ) :=
    (isUnit_semiImplicitDiagMatrix_iff a d p dx dt θ).mpr fun x ↦ by linarith [hentry x]
  have hLam : ∀ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * S_off < 1 := fun i ↦ by
    rw [l2_opNorm_semiImplicitLambda hM i]
    have hbound_nonneg : 0 ≤ 2 * dt * (‖a i‖ / dx ^ p i) :=
      mul_nonneg (by linarith) (div_nonneg (norm_nonneg _) (pow_pos hdx (p i)).le)
    have hnorm_i :
        ‖fun x : ι ↦ (θ * dt * a i x / dx ^ p i) / semiImplicitDiagEntry a d p dx dt θ x‖ ≤
          2 * dt * (‖a i‖ / dx ^ p i) := by
      refine (pi_norm_le_iff_of_nonneg hbound_nonneg).mpr fun x ↦ ?_
      have he_half : 1 / 2 < semiImplicitDiagEntry a d p dx dt θ x := hentry x
      have he_pos : 0 < semiImplicitDiagEntry a d p dx dt θ x := by linarith
      have hinv_le : (semiImplicitDiagEntry a d p dx dt θ x)⁻¹ ≤ 2 := by
        have h1 : 1 / semiImplicitDiagEntry a d p dx dt θ x ≤ 1 / (1 / 2 : ℝ) :=
          one_div_le_one_div_of_le (by norm_num) he_half.le
        simpa only [one_div, inv_inv] using h1
      have hax : |a i x| ≤ ‖a i‖ := Real.norm_eq_abs (a i x) ▸ norm_le_pi_norm (a i) x
      rw [Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_mul,
        abs_of_pos hθ.1, abs_of_pos hdt_pos, abs_of_pos (pow_pos hdx (p i)), abs_of_pos he_pos,
        div_eq_mul_inv]
      have hnum : θ * dt * |a i x| / dx ^ p i ≤ dt * (‖a i‖ / dx ^ p i) := by
        calc
          θ * dt * |a i x| / dx ^ p i ≤ 1 * dt * ‖a i‖ / dx ^ p i := by
            refine div_le_div_of_nonneg_right ?_ (pow_pos hdx (p i)).le
            exact mul_le_mul (mul_le_mul_of_nonneg_right hθ.2 hdt_pos.le) hax (abs_nonneg _)
              (by linarith)
          _ = dt * (‖a i‖ / dx ^ p i) := by ring
      calc
        (θ * dt * |a i x| / dx ^ p i) * (semiImplicitDiagEntry a d p dx dt θ x)⁻¹
            ≤ (dt * (‖a i‖ / dx ^ p i)) * 2 :=
          mul_le_mul hnum hinv_le (inv_nonneg.mpr he_pos.le)
            (mul_nonneg hdt_pos.le (div_nonneg (norm_nonneg _) (pow_pos hdx (p i)).le))
        _ = 2 * dt * (‖a i‖ / dx ^ p i) := by ring
    have hai_le : ‖a i‖ / dx ^ p i ≤ ∑ k : Fin N, ‖a k‖ / dx ^ p k :=
      Finset.single_le_sum (fun k _ ↦ div_nonneg (norm_nonneg _) (pow_pos hdx (p k)).le)
        (Finset.mem_univ i)
    calc
      ‖fun x : ι ↦ (θ * dt * a i x / dx ^ p i) / semiImplicitDiagEntry a d p dx dt θ x‖ * S_off
          ≤ (2 * dt * (‖a i‖ / dx ^ p i)) * S_off :=
        mul_le_mul_of_nonneg_right hnorm_i hS_nonneg
      _ ≤ (2 * dt * ∑ k : Fin N, ‖a k‖ / dx ^ p k) * S_off :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hai_le (by linarith)) hS_nonneg
      _ = 2 * dt * K₂ := by ring
      _ < 1 := hdt₂
  have hnorm_L := l2_opNorm_semiImplicitIterMatrix_lt_one_of_lambda_mul_sum_lt_one hG hLam
  have hρ : (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot < 1 :=
    (perronRoot_le_l2_opNorm _).trans_lt hnorm_L
  have hvalid : HasValidFixedPoint (semiImplicitIter D a d p G dx dt θ u_t bNext) := by
    rw [semiImplicitIter_def, hasValidFixedPoint_affineIter_iff]
    exact hρ
  exact ⟨hM, hLam, hnorm_L, hvalid⟩

/-- Existence of valid discretization parameters `dx > 0`, `dt > 0`, and `θ ∈ (0, 1]` for any
discretized linear PDE problem `(D, a, d, p, G, u_t, bNext)` with binary boundary mask `G` such
that `semiImplicitDiagMatrix` is nonsingular and `semiImplicitIter` admits a valid fixed point. -/
theorem exists_params_semiImplicitIter_valid (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) (u_t bNext : ι → ℝ) :
    ∃ dx > 0, ∃ dt > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
      IsUnit (semiImplicitDiagMatrix a d p dx dt θ) ∧
        HasValidFixedPoint (semiImplicitIter D a d p G dx dt θ u_t bNext) := by
  obtain ⟨dt₀, hdt₀_pos, hdt₀⟩ :=
    exists_dt_pos_forall_lt_semiImplicitIter_valid D a d p hG u_t bNext zero_lt_one
      ⟨zero_lt_one, le_rfl⟩
  have hmem : dt₀ / 2 ∈ Set.Ioo (0 : ℝ) dt₀ := ⟨half_pos hdt₀_pos, half_lt_self hdt₀_pos⟩
  exact ⟨1, zero_lt_one, dt₀ / 2, half_pos hdt₀_pos, 1, ⟨zero_lt_one, le_rfl⟩,
    (hdt₀ (dt₀ / 2) hmem).1, (hdt₀ (dt₀ / 2) hmem).2.2.2⟩

end StandardConvergence

/-! ### 2. Neural iterator specializations, two-step squaring, and contraction improvement -/

section NeuralSpecializations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

private lemma map_ofReal_pow_eq (T : Matrix ι ι ℝ) (k : ℕ) :
    (T.map Complex.ofReal) ^ k = (T ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma perronRoot_pow_of_ne_zero (T : Matrix ι ι ℝ) {k : ℕ} (hk : k ≠ 0) :
    (T ^ k).perronRoot = T.perronRoot ^ k := by
  have h1 :
      ENNReal.ofReal T.perronRoot = ENNReal.ofReal (gelfandRadius (T.map Complex.ofReal)) := by
    rw [T.spectralRadius_map_ofReal_eq_ofReal_perronRoot, spectrum.spectralRadius_eq_gelfandRadius]
  have hT : T.perronRoot = gelfandRadius (T.map Complex.ofReal) := by
    have h := congr_arg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal T.perronRoot_nonneg,
      ENNReal.toReal_ofReal (gelfandRadius_nonneg _)] at h
  have h2 : ENNReal.ofReal (T ^ k).perronRoot =
      ENNReal.ofReal (gelfandRadius ((T ^ k).map Complex.ofReal)) := by
    rw [(T ^ k).spectralRadius_map_ofReal_eq_ofReal_perronRoot,
      spectrum.spectralRadius_eq_gelfandRadius]
  have hTk : (T ^ k).perronRoot = gelfandRadius ((T ^ k).map Complex.ofReal) := by
    have h := congr_arg ENNReal.toReal h2
    rwa [ENNReal.toReal_ofReal (T ^ k).perronRoot_nonneg,
      ENNReal.toReal_ofReal (gelfandRadius_nonneg _)] at h
  rw [hTk, ← map_ofReal_pow_eq, gelfandRadius_pow_of_ne_zero _ hk, hT]

/-- With zero learnable operators `H = 0`, `neuralIterMatrix` reduces to `semiImplicitIterMatrix`.
-/
@[simp, grind =] theorem neuralIterMatrix_zero (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) :
    neuralIterMatrix D a d p G dx dt θ 0 = semiImplicitIterMatrix D a d p G dx dt θ := by
  simp [neuralIterMatrix_def]

/-- With zero learnable operators `H = 0`, `neuralIterConst` reduces to `semiImplicitIterConst`. -/
@[simp, grind =] theorem neuralIterConst_zero (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ) :
    neuralIterConst D a d p G dx dt θ u_t bNext 0 =
      semiImplicitIterConst D a d p G dx dt θ u_t bNext := by
  simp [neuralIterConst_def]

/-- With zero learnable operators `H = 0`, `neuralIter` coincides pointwise with
`semiImplicitIter`. -/
@[simp, grind =] theorem neuralIter_zero (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext u : ι → ℝ) :
    neuralIter D a d p G dx dt θ u_t bNext 0 u =
      semiImplicitIter D a d p G dx dt θ u_t bNext u := by
  rw [neuralIter_eq_affineIter, neuralIterMatrix_zero, neuralIterConst_zero, ← semiImplicitIter_def]

/-- Choosing `H i = offDiagStencil (D i) (d i)` squares the iteration matrix:
`neuralIterMatrix ... (fun i ↦ offDiagStencil (D i) (d i)) = (semiImplicitIterMatrix ...) ^ 2`. -/
theorem neuralIterMatrix_offDiagStencil (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) :
    neuralIterMatrix D a d p G dx dt θ (fun i ↦ offDiagStencil (D i) (d i)) =
      (semiImplicitIterMatrix D a d p G dx dt θ) ^ 2 := by
  rw [neuralIterMatrix_def, ← Finset.sum_mul, ← Matrix.mul_assoc, ← semiImplicitIterMatrix_def,
    mul_sub, mul_one, ← sq]
  abel

/-- Choosing `H i = offDiagStencil (D i) (d i)` produces the two-step shift vector `L *ᵥ k + k`. -/
theorem neuralIterConst_offDiagStencil (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ) :
    neuralIterConst D a d p G dx dt θ u_t bNext (fun i ↦ offDiagStencil (D i) (d i)) =
      semiImplicitIterMatrix D a d p G dx dt θ *ᵥ
        semiImplicitIterConst D a d p G dx dt θ u_t bNext +
        semiImplicitIterConst D a d p G dx dt θ u_t bNext := by
  rw [neuralIterConst_def, ← semiImplicitIterMatrix_def, add_comm]

/-- When `G` is idempotent (`G * G = G`), specializing `neuralIter` to
`H i = offDiagStencil (D i) (d i)` satisfies the residual update identity
`Ψ u + (G * L) *ᵥ (Ψ u - u)`. -/
theorem neuralIter_offDiagStencil_eq_add_mul_sub (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) {G : Matrix ι ι ℝ} (hG : G * G = G) (dx dt θ : ℝ)
    (u_t bNext u : ι → ℝ) :
    neuralIter D a d p G dx dt θ u_t bNext (fun i ↦ offDiagStencil (D i) (d i)) u =
      semiImplicitIter D a d p G dx dt θ u_t bNext u +
        (G * semiImplicitIterMatrix D a d p G dx dt θ) *ᵥ
          (semiImplicitIter D a d p G dx dt θ u_t bNext u - u) := by
  rw [mul_semiImplicitIterMatrix_of_mul_self D a d p hG dx dt θ, neuralIter_eq_affineIter,
    neuralIterMatrix_offDiagStencil, neuralIterConst_offDiagStencil, affineIter_apply,
    semiImplicitIter_apply, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← sq]
  abel

/-- For any binary boundary mask `G`, specializing `neuralIter` to
`H i = offDiagStencil (D i) (d i)` satisfies `Ψ u + (G * L) *ᵥ (Ψ u - u)`. -/
theorem IsBinaryMask.neuralIter_offDiagStencil_eq_add_mul_sub {G : Matrix ι ι ℝ}
    (hG : IsBinaryMask G) (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (dx dt θ : ℝ) (u_t bNext u : ι → ℝ) :
    neuralIter D a d p G dx dt θ u_t bNext (fun i ↦ offDiagStencil (D i) (d i)) u =
      semiImplicitIter D a d p G dx dt θ u_t bNext u +
        (G * semiImplicitIterMatrix D a d p G dx dt θ) *ᵥ
          (semiImplicitIter D a d p G dx dt θ u_t bNext u - u) :=
  Papers.arxiv_2109_01467.neuralIter_offDiagStencil_eq_add_mul_sub
    D a d p hG.mul_self dx dt θ u_t bNext u

/-- Two-step equivalence of the neural iterator: choosing `H i = offDiagStencil (D i) (d i)` makes
one step of `neuralIter` identical to two iterations `(semiImplicitIter ...)^[2]` of the standard
semi-implicit solver. -/
theorem neuralIter_offDiagStencil_eq_iterate_two (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext u : ι → ℝ) :
    neuralIter D a d p G dx dt θ u_t bNext (fun i ↦ offDiagStencil (D i) (d i)) u =
      (semiImplicitIter D a d p G dx dt θ u_t bNext)^[2] u := by
  rw [neuralIter_eq_affineIter, neuralIterMatrix_offDiagStencil, neuralIterConst_offDiagStencil,
    affineIter_apply, Function.iterate_succ_apply', Function.iterate_one, semiImplicitIter_apply,
    semiImplicitIter_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← sq, add_assoc]

/-- Exact spectral-radius squaring under `H i = offDiagStencil (D i) (d i)`. -/
theorem perronRoot_neuralIterMatrix_offDiagStencil (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) :
    (neuralIterMatrix D a d p G dx dt θ (fun i ↦ offDiagStencil (D i) (d i))).perronRoot =
      (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot ^ 2 := by
  rw [neuralIterMatrix_offDiagStencil, perronRoot_pow_of_ne_zero _ two_ne_zero]

/-- Existence of linear operators `H : Fin N → Matrix ι ι ℝ` (namely `offDiagStencil`) whose neural
iteration matrix achieves `L²` operator norm at most `‖L‖ ^ 2` and spectral radius at most
`L.perronRoot ^ 2`. -/
theorem exists_H_neuralIterMatrix_norm_le_sq (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) :
    ∃ H : Fin N → Matrix ι ι ℝ,
      ‖neuralIterMatrix D a d p G dx dt θ H‖ ≤
        ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ^ 2 ∧
      (neuralIterMatrix D a d p G dx dt θ H).perronRoot ≤
        (semiImplicitIterMatrix D a d p G dx dt θ).perronRoot ^ 2 := by
  refine ⟨fun i ↦ offDiagStencil (D i) (d i), ?_, ?_⟩
  · rw [neuralIterMatrix_offDiagStencil, sq, sq]
    exact Matrix.l2_opNorm_mul _ _
  · exact (perronRoot_neuralIterMatrix_offDiagStencil D a d p G dx dt θ).le

/-- Strict contraction improvement: whenever `0 < ‖semiImplicitIterMatrix ...‖ < 1`, there exists
`H : Fin N → Matrix ι ι ℝ` whose neural iteration matrix has strictly smaller `L²` operator norm
`‖neuralIterMatrix ... H‖ < ‖semiImplicitIterMatrix ...‖ < 1`. -/
theorem exists_H_neuralIterMatrix_norm_lt {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ}
    {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    (hpos : 0 < ‖semiImplicitIterMatrix D a d p G dx dt θ‖)
    (hlt : ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1) :
    ∃ H : Fin N → Matrix ι ι ℝ,
      ‖neuralIterMatrix D a d p G dx dt θ H‖ < ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ∧
        ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1 := by
  obtain ⟨H, hle, _⟩ := exists_H_neuralIterMatrix_norm_le_sq D a d p G dx dt θ
  have hsq_lt : ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ^ 2 <
      ‖semiImplicitIterMatrix D a d p G dx dt θ‖ := by
    rw [sq]
    exact mul_lt_of_lt_one_right hpos hlt
  have hH_lt : ‖neuralIterMatrix D a d p G dx dt θ H‖ <
      ‖semiImplicitIterMatrix D a d p G dx dt θ‖ := hle.trans_lt hsq_lt
  exact ⟨H, hH_lt, hH_lt.trans hlt⟩

end NeuralSpecializations

/-! ### 3. Convexity and openness of the neural spectral-norm contraction region -/

section NeuralConvexityAndOpenness

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- Affine combination preservation of `neuralIterMatrix` in `H`: for `s + t = 1`,
`neuralIterMatrix ... (s • H₁ + t • H₂) = s • neuralIterMatrix ... H₁ +
  t • neuralIterMatrix ... H₂`. -/
theorem neuralIterMatrix_affine_comb (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    {s t : ℝ} (hst : s + t = 1) (H₁ H₂ : Fin N → Matrix ι ι ℝ) :
    neuralIterMatrix D a d p G dx dt θ (s • H₁ + t • H₂) =
      s • neuralIterMatrix D a d p G dx dt θ H₁ + t • neuralIterMatrix D a d p G dx dt θ H₂ := by
  set L := semiImplicitIterMatrix D a d p G dx dt θ
  rw [neuralIterMatrix_def, neuralIterMatrix_def, neuralIterMatrix_def]
  have hsum : (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * (s • H₁ + t • H₂) i * (L - 1)) =
      s • (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H₁ i * (L - 1)) +
        t • (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H₂ i * (L - 1)) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [hsum, mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_add]
  have hL : s • L + t • L = L := by
    rw [← add_smul, hst, one_smul]
  rw [add_add_add_comm, hL]

/-- The Euclidean `L²` operator norm `H ↦ ‖neuralIterMatrix D a d p G dx dt θ H‖` is convex on the
entire parameter space `Set.univ` of `Fin N → Matrix ι ι ℝ`. -/
theorem convexOn_l2_opNorm_neuralIterMatrix (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) :
    ConvexOn ℝ Set.univ
      (fun H : Fin N → Matrix ι ι ℝ ↦ ‖neuralIterMatrix D a d p G dx dt θ H‖) := by
  refine ⟨convex_univ, fun H₁ _ H₂ _ s t hs ht hst ↦ ?_⟩
  dsimp only
  rw [neuralIterMatrix_affine_comb D a d p G dx dt θ hst H₁ H₂]
  calc
    ‖s • neuralIterMatrix D a d p G dx dt θ H₁ + t • neuralIterMatrix D a d p G dx dt θ H₂‖
        ≤ ‖s • neuralIterMatrix D a d p G dx dt θ H₁‖ +
            ‖t • neuralIterMatrix D a d p G dx dt θ H₂‖ := norm_add_le _ _
    _ = s • ‖neuralIterMatrix D a d p G dx dt θ H₁‖ +
          t • ‖neuralIterMatrix D a d p G dx dt θ H₂‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, smul_eq_mul,
        smul_eq_mul]

/-- The map `H ↦ neuralIterMatrix D a d p G dx dt θ H` is continuous on `Fin N → Matrix ι ι ℝ`. -/
theorem continuous_neuralIterMatrix (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) :
    Continuous (fun H : Fin N → Matrix ι ι ℝ ↦ neuralIterMatrix D a d p G dx dt θ H) := by
  simp_rw [neuralIterMatrix_def]
  fun_prop

/-- The spectral-norm map `H ↦ ‖neuralIterMatrix D a d p G dx dt θ H‖` is continuous on
`Fin N → Matrix ι ι ℝ`. -/
theorem continuous_l2_opNorm_neuralIterMatrix (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) :
    Continuous (fun H : Fin N → Matrix ι ι ℝ ↦ ‖neuralIterMatrix D a d p G dx dt θ H‖) :=
  continuous_norm.comp (continuous_neuralIterMatrix D a d p G dx dt θ)

/-- Convexity of the neural spectral norm `H ↦ ‖neuralIterMatrix ... H‖` and convexity and openness
of the contractive parameter region `{H | ‖neuralIterMatrix ... H‖ < 1}`. -/
theorem convex_and_isOpen_neuralIterMatrix_norm_lt_one (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) :
    ConvexOn ℝ Set.univ (fun H : Fin N → Matrix ι ι ℝ ↦ ‖neuralIterMatrix D a d p G dx dt θ H‖) ∧
      Convex ℝ {H : Fin N → Matrix ι ι ℝ | ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1} ∧
      IsOpen {H : Fin N → Matrix ι ι ℝ | ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1} := by
  have hconv := convexOn_l2_opNorm_neuralIterMatrix D a d p G dx dt θ
  refine ⟨hconv, ?_, isOpen_lt (continuous_l2_opNorm_neuralIterMatrix D a d p G dx dt θ)
    continuous_const⟩
  simpa only [Set.mem_univ, true_and] using hconv.convex_lt (1 : ℝ)

/-- Euclidean state-space realization of the linear semi-implicit neural iterator `neuralIter` on
`EuclideanSpace ℝ ι`. -/
noncomputable def neuralIterEuclidean (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (neuralIter D a d p G dx dt θ u_t bNext H u.ofLp)

theorem neuralIterEuclidean_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    neuralIterEuclidean D a d p G dx dt θ u_t bNext H u =
      WithLp.toLp 2 (neuralIter D a d p G dx dt θ u_t bNext H u.ofLp) := rfl

@[simp, grind =] theorem neuralIterEuclidean_apply (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    neuralIterEuclidean D a d p G dx dt θ u_t bNext H u =
      WithLp.toLp 2 (neuralIter D a d p G dx dt θ u_t bNext H u.ofLp) := rfl

/-- Decomposition of `neuralIterEuclidean` as the continuous linear operator
`Matrix.toEuclideanCLM (neuralIterMatrix ... H)` plus a constant shift in `EuclideanSpace ℝ ι`. -/
theorem neuralIterEuclidean_eq_toEuclideanCLM_add (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    neuralIterEuclidean D a d p G dx dt θ u_t bNext H u =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (neuralIterMatrix D a d p G dx dt θ H) u +
        WithLp.toLp 2 (neuralIterConst D a d p G dx dt θ u_t bNext H) := by
  rw [neuralIterEuclidean_apply, neuralIter_eq_affineIter, affineIter_apply, WithLp.toLp_add,
    ← Matrix.toEuclideanCLM_toLp (neuralIterMatrix D a d p G dx dt θ H) u.ofLp]

/-- At every state `u : EuclideanSpace ℝ ι`, `neuralIterEuclidean` has Fréchet derivative
`Matrix.toEuclideanCLM (neuralIterMatrix D a d p G dx dt θ H)`. -/
theorem hasFDerivAt_neuralIterEuclidean (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    HasFDerivAt (neuralIterEuclidean D a d p G dx dt θ u_t bNext H)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (neuralIterMatrix D a d p G dx dt θ H)) u := by
  have hfn : neuralIterEuclidean D a d p G dx dt θ u_t bNext H =
      fun v ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (neuralIterMatrix D a d p G dx dt θ H) v +
        WithLp.toLp 2 (neuralIterConst D a d p G dx dt θ u_t bNext H) :=
    funext (neuralIterEuclidean_eq_toEuclideanCLM_add D a d p G dx dt θ u_t bNext H)
  rw [hfn]
  exact
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (neuralIterMatrix D a d p G dx dt θ H)).hasFDerivAt.add_const
      (WithLp.toLp 2 (neuralIterConst D a d p G dx dt θ u_t bNext H))

/-- The Euclidean neural iterator `neuralIterEuclidean` is Fréchet differentiable everywhere on
`EuclideanSpace ℝ ι`. -/
theorem differentiable_neuralIterEuclidean (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) :
    Differentiable ℝ (neuralIterEuclidean D a d p G dx dt θ u_t bNext H) :=
  fun u ↦ (hasFDerivAt_neuralIterEuclidean D a d p G dx dt θ u_t bNext H u).differentiableAt

/-- The Fréchet derivative of `neuralIterEuclidean` at any state `u : EuclideanSpace ℝ ι` equals
`Matrix.toEuclideanCLM (neuralIterMatrix D a d p G dx dt θ H)`. -/
theorem fderiv_neuralIterEuclidean (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    fderiv ℝ (neuralIterEuclidean D a d p G dx dt θ u_t bNext H) u =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (neuralIterMatrix D a d p G dx dt θ H) :=
  (hasFDerivAt_neuralIterEuclidean D a d p G dx dt θ u_t bNext H u).fderiv

/-- The operator norm of the Fréchet derivative of `neuralIterEuclidean` at any state `u` coincides
with the Euclidean `L²` operator norm of `neuralIterMatrix`. -/
@[simp] theorem norm_fderiv_neuralIterEuclidean (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (neuralIterEuclidean D a d p G dx dt θ u_t bNext H) u‖ =
      ‖neuralIterMatrix D a d p G dx dt θ H‖ := by
  rw [fderiv_neuralIterEuclidean, Matrix.l2_opNorm_toEuclideanCLM]

/-- Euclidean Jacobian formulation of convexity and openness for the neural iterator: for fixed PDE
parameters, boundary data, and state `u : EuclideanSpace ℝ ι`, the Jacobian spectral norm
`H ↦ ‖fderiv ℝ (neuralIterEuclidean ... H) u‖` is convex on `Set.univ`, and the strict contraction
set `{H | ‖fderiv ℝ (neuralIterEuclidean ... H) u‖ < 1}` is convex and open. -/
theorem convex_and_isOpen_norm_fderiv_neuralIterEuclidean_lt_one (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ)
    (u_t bNext : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ
        (fun H : Fin N → Matrix ι ι ℝ ↦
          ‖fderiv ℝ (neuralIterEuclidean D a d p G dx dt θ u_t bNext H) u‖) ∧
      Convex ℝ {H : Fin N → Matrix ι ι ℝ |
        ‖fderiv ℝ (neuralIterEuclidean D a d p G dx dt θ u_t bNext H) u‖ < 1} ∧
      IsOpen {H : Fin N → Matrix ι ι ℝ |
        ‖fderiv ℝ (neuralIterEuclidean D a d p G dx dt θ u_t bNext H) u‖ < 1} := by
  simp_rw [norm_fderiv_neuralIterEuclidean]
  exact convex_and_isOpen_neuralIterMatrix_norm_lt_one D a d p G dx dt θ

/-- Whenever `‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1`, the zero family `0` belongs to the
contractive neural parameter set `{H | ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1}`. -/
theorem zero_mem_neuralIterMatrix_norm_lt_one {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ}
    {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    (hL : ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1) :
    (0 : Fin N → Matrix ι ι ℝ) ∈
      {H : Fin N → Matrix ι ι ℝ | ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1} := by
  simpa only [Set.mem_ofPred_eq, neuralIterMatrix_zero] using hL

/-- Whenever `‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1`, the off-diagonal stencil family
`fun i ↦ offDiagStencil (D i) (d i)` belongs to `{H | ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1}`.
-/
theorem offDiagStencil_mem_neuralIterMatrix_norm_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    (hL : ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1) :
    (fun i ↦ offDiagStencil (D i) (d i)) ∈
      {H : Fin N → Matrix ι ι ℝ | ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1} := by
  rw [Set.mem_ofPred_eq, neuralIterMatrix_offDiagStencil, sq]
  calc
    ‖semiImplicitIterMatrix D a d p G dx dt θ * semiImplicitIterMatrix D a d p G dx dt θ‖
        ≤ ‖semiImplicitIterMatrix D a d p G dx dt θ‖ *
            ‖semiImplicitIterMatrix D a d p G dx dt θ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖semiImplicitIterMatrix D a d p G dx dt θ‖ :=
      mul_le_mul_of_nonneg_right hL.le (norm_nonneg _)
    _ < 1 := by simpa only [one_mul] using hL

/-- When `G` is a binary boundary mask and
`∑ i, ‖semiImplicitLambda ... i‖ * ‖offDiagStencil (D i) (d i)‖ < 1`, the open convex neural
contraction set `{H | ‖neuralIterMatrix ... H‖ < 1}` is nonempty. -/
theorem nonempty_neuralIterMatrix_norm_lt_one_of_sum_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ}
    (hsum :
      ∑ i : Fin N, ‖semiImplicitLambda a d p dx dt θ i‖ * ‖offDiagStencil (D i) (d i)‖ < 1) :
    {H : Fin N → Matrix ι ι ℝ | ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1}.Nonempty :=
  ⟨0, zero_mem_neuralIterMatrix_norm_lt_one
    (l2_opNorm_semiImplicitIterMatrix_lt_one_of_sum_lt_one hG hsum)⟩

/-- Every parameter family `H` in the contractive spectral-norm set
`{H | ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1}` has real spectral radius strictly below `1` and
yields a valid fixed-point iterator `neuralIter`. -/
theorem hasValidFixedPoint_neuralIter_of_mem_norm_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    (u_t bNext : ι → ℝ) {H : Fin N → Matrix ι ι ℝ}
    (hH : H ∈ {H : Fin N → Matrix ι ι ℝ | ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1}) :
    (neuralIterMatrix D a d p G dx dt θ H).perronRoot < 1 ∧
      HasValidFixedPoint (neuralIter D a d p G dx dt θ u_t bNext H) := by
  have hρ : (neuralIterMatrix D a d p G dx dt θ H).perronRoot < 1 :=
    (perronRoot_le_l2_opNorm _).trans_lt hH
  have hfn : neuralIter D a d p G dx dt θ u_t bNext H = affineIter
      (neuralIterMatrix D a d p G dx dt θ H) (neuralIterConst D a d p G dx dt θ u_t bNext H) :=
    funext (neuralIter_eq_affineIter D a d p G dx dt θ u_t bNext H)
  refine ⟨hρ, ?_⟩
  rw [hfn, hasValidFixedPoint_affineIter_iff]
  exact hρ

/-- Around any fixed point `uStar` of `semiImplicitIter`, every parameter family `H` in the
contractive spectral-norm set `{H | ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1}` makes `neuralIter`
a valid iterator converging to `uStar`. -/
theorem isValidIterator_neuralIter_of_mem_norm_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    {u_t bNext uStar : ι → ℝ} (hfix : semiImplicitIter D a d p G dx dt θ u_t bNext uStar = uStar)
    {H : Fin N → Matrix ι ι ℝ}
    (hH : H ∈ {H : Fin N → Matrix ι ι ℝ | ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1}) :
    IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H) uStar :=
  (isValidIterator_neuralIter_iff_perronRoot_lt_one H hfix).mpr
    (hasValidFixedPoint_neuralIter_of_mem_norm_lt_one u_t bNext hH).1

end NeuralConvexityAndOpenness

/-! ### 4. Concrete 1D Dirichlet central-difference diffusion witness on `Fin 3` -/

section ConcreteWitness

/-- Binary Dirichlet interior mask on `Fin 3` selecting interior node `1` and clamping boundary
nodes `0` and `2`. -/
def fin3DiffusionMask : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun x : Fin 3 ↦ if x = 1 then 1 else 0

theorem fin3DiffusionMask_def :
    fin3DiffusionMask = Matrix.diagonal fun x : Fin 3 ↦ if x = 1 then 1 else 0 := rfl

/-- Three-point row-circulant second-order central-difference Laplacian stencil on `Fin 3` with
first row `(-2, 1, 1)`. -/
def fin3LaplacianStencil : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.rowCirculant fun x : Fin 3 ↦ if x = 0 then -2 else 1

theorem fin3LaplacianStencil_def :
    fin3LaplacianStencil = Matrix.rowCirculant fun x : Fin 3 ↦ if x = 0 then -2 else 1 := rfl

private lemma isBinaryMask_fin3DiffusionMask : IsBinaryMask fin3DiffusionMask := by
  refine ⟨fun x ↦ if x = 1 then 1 else 0, fun x ↦ ?_, rfl⟩
  by_cases hx : x = 1 <;> simp [hx]

private lemma offDiagStencil_fin3LaplacianStencil_apply (i j : Fin 3) :
    offDiagStencil fin3LaplacianStencil (-2) i j = if i = j then 0 else 1 := by
  rw [offDiagStencil_apply, fin3LaplacianStencil_def, Matrix.rowCirculant_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hsub : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    simp [hij, hsub]

private lemma l2_opNorm_offDiagStencil_fin3_pos_and_le_two :
    0 < ‖offDiagStencil fin3LaplacianStencil (-2)‖ ∧
      ‖offDiagStencil fin3LaplacianStencil (-2)‖ ≤ 2 := by
  refine ⟨?_, ?_⟩
  · refine norm_pos_iff.mpr ?_
    intro h0
    have h01 : offDiagStencil fin3LaplacianStencil (-2) 0 1 = 0 := by rw [h0]; rfl
    rw [offDiagStencil_fin3LaplacianStencil_apply] at h01
    norm_num at h01
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    change ‖(offDiagStencil fin3LaplacianStencil (-2)).toEuclideanLin x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs, sq_abs]
    simp_rw [offDiagStencil_fin3LaplacianStencil_apply]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [ite_true, h01, h02, h10, h12, h20, h21, ite_false, zero_mul, one_mul, zero_add,
      add_zero]
    nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1), sq_nonneg (x.ofLp 1 - x.ofLp 2),
      sq_nonneg (x.ofLp 2 - x.ofLp 0)]

/-- Intended-domain verification on `Fin 3` for the 1D implicit diffusion step (`dx = 1`,
`dt = 1 / 4`, `θ = 1`) with Toeplitz central-difference stencil `fin3LaplacianStencil` and interior
Dirichlet mask `fin3DiffusionMask`: the reciprocal-sum hypothesis of
`isValidIterator_semiImplicitIter_of_lambda_lt_inv_sum` holds non-vacuously, the standard iteration
matrix satisfies `0 < ‖L‖ < 1`, and there exists a linear neural correction `H` achieving strict
operator-norm contraction `‖neuralIterMatrix ... H‖ < ‖L‖ < 1` inside the open convex contraction
set. -/
theorem fin3_diffusion_semiImplicit_and_neural_witness (u_t bNext : Fin 3 → ℝ) :
    let D : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ fin3LaplacianStencil
    let a : Fin 1 → Fin 3 → ℝ := fun _ _ ↦ 1
    let d : Fin 1 → ℝ := fun _ ↦ -2
    let p : Fin 1 → ℕ := fun _ ↦ 2
    IsBinaryMask fin3DiffusionMask ∧
      IsToeplitzMatrix (D 0) ∧
      0 < ∑ j : Fin 1, ‖offDiagStencil (D j) (d j)‖ ∧
      (∀ i : Fin 1,
        ‖semiImplicitLambda a d p 1 (1 / 4) 1 i‖ <
          1 / ∑ j : Fin 1, ‖offDiagStencil (D j) (d j)‖) ∧
      0 < ‖semiImplicitIterMatrix D a d p fin3DiffusionMask 1 (1 / 4) 1‖ ∧
      ‖semiImplicitIterMatrix D a d p fin3DiffusionMask 1 (1 / 4) 1‖ < 1 ∧
      ∃ H : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ,
        H ∈ {H' | ‖neuralIterMatrix D a d p fin3DiffusionMask 1 (1 / 4) 1 H'‖ < 1} ∧
          ‖neuralIterMatrix D a d p fin3DiffusionMask 1 (1 / 4) 1 H‖ <
            ‖semiImplicitIterMatrix D a d p fin3DiffusionMask 1 (1 / 4) 1‖ ∧
          HasValidFixedPoint
            (neuralIter D a d p fin3DiffusionMask 1 (1 / 4) 1 u_t bNext H) := by
  intro D a d p
  have hG : IsBinaryMask fin3DiffusionMask := isBinaryMask_fin3DiffusionMask
  have hToep : IsToeplitzMatrix (D 0) := isToeplitzMatrix_rowCirculant _
  obtain ⟨hO_pos, hO_le⟩ := l2_opNorm_offDiagStencil_fin3_pos_and_le_two
  have hsum_eq : (∑ j : Fin 1, ‖offDiagStencil (D j) (d j)‖) =
      ‖offDiagStencil fin3LaplacianStencil (-2)‖ := by simp [D, d]
  have hOff : 0 < ∑ j : Fin 1, ‖offDiagStencil (D j) (d j)‖ := by rwa [hsum_eq]
  have hentry : ∀ x : Fin 3, semiImplicitDiagEntry a d p 1 (1 / 4) 1 x = 3 / 2 := fun x ↦ by
    rw [semiImplicitDiagEntry_def]
    simp [a, d, p]
    norm_num
  have hM : IsUnit (semiImplicitDiagMatrix a d p 1 (1 / 4) 1) :=
    (isUnit_semiImplicitDiagMatrix_iff a d p 1 (1 / 4) 1).mpr fun x ↦ by rw [hentry x]; norm_num
  have hLam_norm : ∀ i : Fin 1, ‖semiImplicitLambda a d p 1 (1 / 4) 1 i‖ = 1 / 6 := fun i ↦ by
    rw [l2_opNorm_semiImplicitLambda hM i]
    have hfn : (fun x : Fin 3 ↦
        (1 * (1 / 4) * a i x / 1 ^ p i) / semiImplicitDiagEntry a d p 1 (1 / 4) 1 x) =
        fun _ : Fin 3 ↦ (1 / 6 : ℝ) := by
      ext x; rw [hentry x]; simp [a, p]; norm_num
    rw [hfn, pi_norm_const]
    norm_num
  have hLam : ∀ i : Fin 1,
      ‖semiImplicitLambda a d p 1 (1 / 4) 1 i‖ <
        1 / ∑ j : Fin 1, ‖offDiagStencil (D j) (d j)‖ := fun i ↦ by
    rw [hLam_norm i, hsum_eq]
    have hinv : (1 / 2 : ℝ) ≤ 1 / ‖offDiagStencil fin3LaplacianStencil (-2)‖ :=
      one_div_le_one_div_of_le hO_pos hO_le
    linarith
  have hL_lt_one : ‖semiImplicitIterMatrix D a d p fin3DiffusionMask 1 (1 / 4) 1‖ < 1 :=
    (isValidIterator_semiImplicitIter_of_lambda_lt_inv_sum hG u_t bNext hOff hLam).1
  have hL_pos : 0 < ‖semiImplicitIterMatrix D a d p fin3DiffusionMask 1 (1 / 4) 1‖ := by
    refine norm_pos_iff.mpr fun hL0 ↦ ?_
    have h10 : semiImplicitIterMatrix D a d p fin3DiffusionMask 1 (1 / 4) 1 1 0 = 0 := by
      rw [hL0]; rfl
    rw [semiImplicitIterMatrix_def, fin3DiffusionMask_def] at h10
    simp only [Fin.sum_univ_one, Matrix.diagonal_mul, ite_true, one_mul] at h10
    rw [semiImplicitLambda_eq_diagonal hM 0, Matrix.diagonal_mul, hentry 1,
      offDiagStencil_fin3LaplacianStencil_apply] at h10
    have hne10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [a, p, hne10, ite_false] at h10
    norm_num at h10
  obtain ⟨H, hH_lt_L, hH_lt_one⟩ := exists_H_neuralIterMatrix_norm_lt hL_pos hL_lt_one
  refine ⟨hG, hToep, hOff, hLam, hL_pos, hL_lt_one, H, hH_lt_one, hH_lt_L,
    (hasValidFixedPoint_neuralIter_of_mem_norm_lt_one u_t bNext hH_lt_one).2⟩

end ConcreteWitness

end Papers.arxiv_2109_01467
