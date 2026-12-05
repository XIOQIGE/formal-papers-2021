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

public import Papers.arxiv_2111_15088.FourierStencils

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Local Fourier Analysis for Exact Stiffness-Based and Diagonal-Mass Braess–Sarazin Smoothers

This module formalizes under standard Lean axioms the analytical local Fourier analysis (LFA)
results for Braess–Sarazin relaxation (BSR) schemes applied to the $Q_1$ finite element saddle-point
discretization of elliptic distributed optimal control problems:

1. **Block-stencil operators, $3 \times 3$ Fourier symbols, and generalized spectral calculus**:
   symmetric $3 \times 3$ saddle-point symbol constructor `saddleSymbolOfEntries`, coupled
   block-stencil operator `saddleStencilMatrix`, saddle-point symbol `saddleSymbol`, parameterized
   and exact 5-point-Laplacian stiffness-based BSR preconditioner and relaxation error symbols
   (`stiffnessBSRPrecondSymbol`, `exactStiffnessBSRPrecondSymbol`, `stiffnessBSRErrorSymbol`,
   `exactStiffnessBSRErrorSymbol`), exact $3 \times 3$ pencil determinant factorization, universal
   nonsingularity of `saddleSymbol` and high-frequency nonsingularity of
   `stiffnessBSRPrecondSymbol`, and closed-form spectra and spectral radii of the preconditioned
   operator, relaxation error symbol, and its powers.
2. **High-frequency symbol ratio enclosure and scalar mass–Laplacian smoothers**: sharp bounds
   $a / \hat{a} = \widetilde{M}\widetilde{A}_{fd} \in [8/9, 16/9]$ over $T^{\mathrm{high}}$ with
   exact attainment at $(\pi, \pi)$ and $(\pi/2, \pi/2)$, and optimal LFA smoothing factor $1/3$
   uniquely attained at $\omega = 3/4$ for both $I - \omega M A_{fd}$
   (`massApproxLaplaceErrorSymbol`) and $I - \omega A_{fd} M$ (`laplaceApproxMassErrorSymbol`).
3. **Exact stiffness-based BSR optimal smoothing factor and scaling invariance**: closed-form
   high-frequency smoothing factor $\max\{|1 - \omega_B|, |1 - \frac{16}{9}\omega_B|,
   |1 - \frac{8}{9}\omega_B|\}$, optimal smoothing factor $\mu_{\mathrm{opt}, B} = 1/3$ uniquely
   attained at $\omega_B = 3/4$ for $\alpha = 1$, joint $(\alpha, \omega_B)$ optimality over
   $\alpha > 0$, and the exact parameter characterization $\alpha \in [8/9, 16/9]$ (with
   $\omega_B = \frac{3}{4}\alpha$, including $\alpha = 3/2, \omega_B = 9/8$).
4. **Diagonal-mass Jacobi BSR comparison**: block-stencil preconditioner
   `jacobiBSRPrecondStencilMatrix`, symbol `jacobiBSRPrecondSymbol`, error symbol
   `jacobiBSRErrorSymbol`, sharp ratio bounds $a / a_D \in [1/4, 3/2]$ over $T^{\mathrm{high}}$,
   optimal smoothing factor $\mu_{\mathrm{opt}, D} = 5/7$ uniquely attained at $\omega_D = 8/7$,
   and strict superiority $1/3 < 5/7$ of stiffness-based BSR over diagonal-mass BSR.

## Main declarations

- `Papers.arxiv_2111_15088.saddleSymbolOfEntries`,
  `Papers.arxiv_2111_15088.saddleStencilMatrix`,
  `Papers.arxiv_2111_15088.saddleSymbol`,
  `Papers.arxiv_2111_15088.stiffnessBSRPrecondSymbol`,
  `Papers.arxiv_2111_15088.exactStiffnessBSRPrecondSymbol`,
  `Papers.arxiv_2111_15088.stiffnessBSRErrorSymbol`,
  `Papers.arxiv_2111_15088.exactStiffnessBSRErrorSymbol`,
  `Papers.arxiv_2111_15088.det_saddleSymbol_sub_smul_stiffnessBSRPrecondSymbol`,
  `Papers.arxiv_2111_15088.isUnit_saddleSymbol`,
  `Papers.arxiv_2111_15088.isUnit_stiffnessBSRPrecondSymbol`,
  `Papers.arxiv_2111_15088.spectrum_stiffnessBSRPrecondSymbol_inv_mul_saddleSymbol`,
  `Papers.arxiv_2111_15088.spectrum_stiffnessBSRErrorSymbol`,
  `Papers.arxiv_2111_15088.matrixSpectralRadius_stiffnessBSRErrorSymbol`.
- `Papers.arxiv_2111_15088.ratio_q1Mass_fdLaplacianInv_mem_Icc`,
  `Papers.arxiv_2111_15088.isLeast_ratio_q1Mass_fdLaplacianInv_highFreqDomain`,
  `Papers.arxiv_2111_15088.isGreatest_ratio_q1Mass_fdLaplacianInv_highFreqDomain`,
  `Papers.arxiv_2111_15088.massApproxLaplaceErrorSymbol`,
  `Papers.arxiv_2111_15088.optimalLFASmoothingFactor_massApproxLaplaceErrorSymbol`,
  `Papers.arxiv_2111_15088.lfaSmoothingFactor_massApproxLaplaceErrorSymbol_le_iff`,
  `Papers.arxiv_2111_15088.laplaceApproxMassErrorSymbol`,
  `Papers.arxiv_2111_15088.optimalLFASmoothingFactor_laplaceApproxMassErrorSymbol`,
  `Papers.arxiv_2111_15088.lfaSmoothingFactor_laplaceApproxMassErrorSymbol_le_iff`.
- `Papers.arxiv_2111_15088.lfaSmoothingFactor_exactStiffnessBSRErrorSymbol`,
  `Papers.arxiv_2111_15088.optimalLFASmoothingFactor_exactStiffnessBSRErrorSymbol`,
  `Papers.arxiv_2111_15088.lfaSmoothingFactor_exactStiffnessBSRErrorSymbol_le_iff`,
  `Papers.arxiv_2111_15088.optimalLFASmoothingFactor_stiffnessBSRErrorSymbol_joint`,
  `Papers.arxiv_2111_15088.optimalLFASmoothingFactor_stiffnessBSRErrorSymbol_eq_one_third_iff`.
- `Papers.arxiv_2111_15088.jacobiBSRPrecondStencilMatrix`,
  `Papers.arxiv_2111_15088.jacobiBSRPrecondSymbol`,
  `Papers.arxiv_2111_15088.jacobiBSRErrorSymbol`,
  `Papers.arxiv_2111_15088.ratio_q1Mass_diagMass_mem_Icc`,
  `Papers.arxiv_2111_15088.lfaSmoothingFactor_jacobiBSRErrorSymbol`,
  `Papers.arxiv_2111_15088.optimalLFASmoothingFactor_jacobiBSRErrorSymbol`,
  `Papers.arxiv_2111_15088.lfaSmoothingFactor_jacobiBSRErrorSymbol_le_iff`,
  `Papers.arxiv_2111_15088.optimalLFASmoothingFactor_exactStiffnessBSR_lt_jacobiBSR`.

## Source correspondence

- `mass_control.tex`,
  Subsection :
  - Block symbols $\widetilde{\mathcal{L}}$, $\widetilde{\mathcal{K}}_f$, and pencil determinant
    (lines 351–388, together with , ,
    , , ):
    `saddleSymbolOfEntries`, `saddleStencilMatrix`, `saddleSymbol`, `stiffnessBSRPrecondSymbol`,
    `exactStiffnessBSRPrecondSymbol`, `stiffnessBSRErrorSymbol`, `exactStiffnessBSRErrorSymbol`,
    `det_saddleSymbol_sub_smul_stiffnessBSRPrecondSymbol`,
    `spectrum_stiffnessBSRPrecondSymbol_inv_mul_saddleSymbol`.
  - Lemma  (lines 391–393): `ratio_q1Mass_fdLaplacianInv_mem_Icc`,
    `isLeast_ratio_q1Mass_fdLaplacianInv_highFreqDomain`,
    `isGreatest_ratio_q1Mass_fdLaplacianInv_highFreqDomain`.
  - Lemma  (lines 395–403) and Corollary
     (lines 407–415):
    `massApproxLaplaceErrorSymbol`, `optimalLFASmoothingFactor_massApproxLaplaceErrorSymbol`,
    `lfaSmoothingFactor_massApproxLaplaceErrorSymbol_le_iff`, `laplaceApproxMassErrorSymbol`,
    `optimalLFASmoothingFactor_laplaceApproxMassErrorSymbol`,
    `lfaSmoothingFactor_laplaceApproxMassErrorSymbol_le_iff`.
  - Theorem  (lines 419–439) and Remark (lines 441–443, plus
    Section , line 611 choice $\alpha_B = 1.5, \omega_B = \frac{3}{4}\alpha_B$):
    `lfaSmoothingFactor_exactStiffnessBSRErrorSymbol`,
    `optimalLFASmoothingFactor_exactStiffnessBSRErrorSymbol`,
    `lfaSmoothingFactor_exactStiffnessBSRErrorSymbol_le_iff`,
    `optimalLFASmoothingFactor_stiffnessBSRErrorSymbol_joint`,
    `optimalLFASmoothingFactor_stiffnessBSRErrorSymbol_eq_one_third_iff`,
    `lfaSmoothingFactor_stiffnessBSRErrorSymbol_three_halves_nine_eighths`.
  - Diagonal-mass preconditioner  and Theorem
    (lines 462–506): `jacobiBSRPrecondStencilMatrix`, `jacobiBSRPrecondSymbol`,
    `jacobiBSRErrorSymbol`, `ratio_q1Mass_diagMass_mem_Icc`,
    `optimalLFASmoothingFactor_jacobiBSRErrorSymbol`,
    `lfaSmoothingFactor_jacobiBSRErrorSymbol_le_iff`,
    `optimalLFASmoothingFactor_exactStiffnessBSR_lt_jacobiBSR`.

## Formalization Notes

None.
-/

public section

open Filter Polynomial Set
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2111_15088

/-! ### 1. Block-Stencil Symbols and $3 \times 3$ Generalized Eigenvalue Analysis -/

section SaddleBlockSymbols

/-- Symmetric $3 \times 3$ saddle-point block matrix
$\begin{pmatrix} d_1 & 0 & -c \\ 0 & d_2 & b \\ -c & b & 0 \end{pmatrix}$ over `ℂ`. -/
def saddleSymbolOfEntries (d₁ d₂ c b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => d₁
    | 0, 2 => -c
    | 1, 1 => d₂
    | 1, 2 => b
    | 2, 0 => -c
    | 2, 1 => b
    | _, _ => 0

/-- Definitional expansion of `saddleSymbolOfEntries`. -/
theorem saddleSymbolOfEntries_def (d₁ d₂ c b : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => d₁
        | 0, 2 => -c
        | 1, 1 => d₂
        | 1, 2 => b
        | 2, 0 => -c
        | 2, 1 => b
        | _, _ => 0 := by rfl

@[simp, grind =] theorem saddleSymbolOfEntries_zero_zero (d₁ d₂ c b : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b 0 0 = d₁ := by rfl
@[simp, grind =] theorem saddleSymbolOfEntries_zero_one (d₁ d₂ c b : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b 0 1 = 0 := by rfl
@[simp, grind =] theorem saddleSymbolOfEntries_zero_two (d₁ d₂ c b : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b 0 2 = -c := by rfl
@[simp, grind =] theorem saddleSymbolOfEntries_one_zero (d₁ d₂ c b : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b 1 0 = 0 := by rfl
@[simp, grind =] theorem saddleSymbolOfEntries_one_one (d₁ d₂ c b : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b 1 1 = d₂ := by rfl
@[simp, grind =] theorem saddleSymbolOfEntries_one_two (d₁ d₂ c b : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b 1 2 = b := by rfl
@[simp, grind =] theorem saddleSymbolOfEntries_two_zero (d₁ d₂ c b : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b 2 0 = -c := by rfl
@[simp, grind =] theorem saddleSymbolOfEntries_two_one (d₁ d₂ c b : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b 2 1 = b := by rfl
@[simp, grind =] theorem saddleSymbolOfEntries_two_two (d₁ d₂ c b : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b 2 2 = 0 := by rfl

/-- Symmetry `(saddleSymbolOfEntries d₁ d₂ c b)ᵀ = saddleSymbolOfEntries d₁ d₂ c b`. -/
theorem transpose_saddleSymbolOfEntries (d₁ d₂ c b : ℂ) :
    (saddleSymbolOfEntries d₁ d₂ c b)ᵀ = saddleSymbolOfEntries d₁ d₂ c b := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact determinant formula `(saddleSymbolOfEntries d₁ d₂ c b).det = -d₁ * b ^ 2 - d₂ * c ^ 2`. -/
theorem det_saddleSymbolOfEntries (d₁ d₂ c b : ℂ) :
    (saddleSymbolOfEntries d₁ d₂ c b).det = -d₁ * b ^ 2 - d₂ * c ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [saddleSymbolOfEntries_zero_zero, saddleSymbolOfEntries_zero_one,
    saddleSymbolOfEntries_zero_two, saddleSymbolOfEntries_one_zero,
    saddleSymbolOfEntries_one_one, saddleSymbolOfEntries_one_two,
    saddleSymbolOfEntries_two_zero, saddleSymbolOfEntries_two_one,
    saddleSymbolOfEntries_two_two]
  ring

private lemma saddleSymbolOfEntries_sub_smul (d₁ d₂ c b e₁ e₂ c' b' μ : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b - μ • saddleSymbolOfEntries e₁ e₂ c' b' =
      saddleSymbolOfEntries (d₁ - μ * e₁) (d₂ - μ * e₂) (c - μ * c') (b - μ * b') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [saddleSymbolOfEntries] <;> ring

private lemma stencilSymbol2D_neg (s : Stencil2D) (θ : ℝ × ℝ) :
    stencilSymbol2D (-s) θ = -stencilSymbol2D s θ := by
  rw [show -s = (-1 : ℝ) • s by simp, stencilSymbol2D_smul]
  simp

/-- Coupled $3 \times 3$ block-stencil operator
$\mathcal{L}_h = \begin{pmatrix} 2\beta M & 0 & -M \\ 0 & M & K \\ -M & K & 0 \end{pmatrix}$
of the $Q_1$ distributed control saddle-point system on the infinite grid $\mathbf{G}_h$. -/
noncomputable def saddleStencilMatrix (β h : ℝ) : Matrix (Fin 3) (Fin 3) Stencil2D :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (2 * β) • q1MassStencil2D h
    | 0, 2 => -q1MassStencil2D h
    | 1, 1 => q1MassStencil2D h
    | 1, 2 => q1StiffnessStencil2D h
    | 2, 0 => -q1MassStencil2D h
    | 2, 1 => q1StiffnessStencil2D h
    | _, _ => 0

/-- Definitional expansion of `saddleStencilMatrix`. -/
theorem saddleStencilMatrix_def (β h : ℝ) :
    saddleStencilMatrix β h =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (2 * β) • q1MassStencil2D h
        | 0, 2 => -q1MassStencil2D h
        | 1, 1 => q1MassStencil2D h
        | 1, 2 => q1StiffnessStencil2D h
        | 2, 0 => -q1MassStencil2D h
        | 2, 1 => q1StiffnessStencil2D h
        | _, _ => 0 := by rfl

/-- Closed-form $3 \times 3$ LFA symbol $\widetilde{\mathcal{L}}(\theta_1, \theta_2)$ of the
coupled optimal-control saddle-point operator $\mathcal{L}$. -/
noncomputable def saddleSymbol (β h : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  saddleSymbolOfEntries (2 * (β : ℂ) * (q1MassSymbol2D h θ : ℂ)) (q1MassSymbol2D h θ : ℂ)
    (q1MassSymbol2D h θ : ℂ) (q1StiffnessSymbol2D θ : ℂ)

/-- Definitional expansion of `saddleSymbol`. -/
theorem saddleSymbol_def (β h : ℝ) (θ : ℝ × ℝ) :
    saddleSymbol β h θ =
      saddleSymbolOfEntries (2 * (β : ℂ) * (q1MassSymbol2D h θ : ℂ)) (q1MassSymbol2D h θ : ℂ)
        (q1MassSymbol2D h θ : ℂ) (q1StiffnessSymbol2D θ : ℂ) := by rfl

/-- **Block-stencil symbol bridge for `saddleStencilMatrix`**: for `h ≠ 0`, applying
`stencilSymbol2D · θ` entrywise to `saddleStencilMatrix β h` yields `saddleSymbol β h θ`. -/
theorem map_stencilSymbol2D_saddleStencilMatrix {h : ℝ} (hh : h ≠ 0) (β : ℝ) (θ : ℝ × ℝ) :
    (saddleStencilMatrix β h).map (fun s ↦ stencilSymbol2D s θ) = saddleSymbol β h θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [saddleStencilMatrix_def, saddleSymbol_def,
      stencilSymbol2D_smul, stencilSymbol2D_neg, stencilSymbol2D_q1MassStencil2D,
      stencilSymbol2D_q1StiffnessStencil2D hh, mul_assoc]

/-- Parameterized $3 \times 3$ stiffness-based Braess–Sarazin preconditioner symbol
$\widetilde{\mathcal{K}}_f(\alpha, \theta_1, \theta_2)$ using $\hat{a} =
(\widetilde{A}_{fd})^{-1}$. -/
noncomputable def stiffnessBSRPrecondSymbol (α β h : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  saddleSymbolOfEntries (2 * (β : ℂ) * (α : ℂ) * (fdLaplacianInvSymbol2D h θ : ℂ))
    ((α : ℂ) * (fdLaplacianInvSymbol2D h θ : ℂ))
    (q1MassSymbol2D h θ : ℂ) (q1StiffnessSymbol2D θ : ℂ)

/-- Definitional expansion of `stiffnessBSRPrecondSymbol`. -/
theorem stiffnessBSRPrecondSymbol_def (α β h : ℝ) (θ : ℝ × ℝ) :
    stiffnessBSRPrecondSymbol α β h θ =
      saddleSymbolOfEntries (2 * (β : ℂ) * (α : ℂ) * (fdLaplacianInvSymbol2D h θ : ℂ))
        ((α : ℂ) * (fdLaplacianInvSymbol2D h θ : ℂ))
        (q1MassSymbol2D h θ : ℂ) (q1StiffnessSymbol2D θ : ℂ) := by rfl

/-- Unscaled ($\alpha = 1$) exact stiffness-based Braess–Sarazin preconditioner symbol
$\widetilde{\mathcal{K}}_f(\theta_1, \theta_2)$. -/
noncomputable def exactStiffnessBSRPrecondSymbol (β h : ℝ) (θ : ℝ × ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  stiffnessBSRPrecondSymbol 1 β h θ

/-- Definitional expansion of `exactStiffnessBSRPrecondSymbol`. -/
theorem exactStiffnessBSRPrecondSymbol_def (β h : ℝ) (θ : ℝ × ℝ) :
    exactStiffnessBSRPrecondSymbol β h θ = stiffnessBSRPrecondSymbol 1 β h θ := by rfl

/-- Parameterized stiffness-based Braess–Sarazin relaxation error-propagation symbol
$\widetilde{\mathcal{S}}_B(\alpha, \omega_B, \boldsymbol{\theta}) =
I - \omega_B \widetilde{\mathcal{K}}_f(\alpha)^{-1} \widetilde{\mathcal{L}}$. -/
noncomputable def stiffnessBSRErrorSymbol (α β h ω_B : ℝ) (θ : ℝ × ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  1 - (ω_B : ℂ) • ((stiffnessBSRPrecondSymbol α β h θ)⁻¹ * saddleSymbol β h θ)

/-- Definitional expansion of `stiffnessBSRErrorSymbol`. -/
theorem stiffnessBSRErrorSymbol_def (α β h ω_B : ℝ) (θ : ℝ × ℝ) :
    stiffnessBSRErrorSymbol α β h ω_B θ =
      1 - (ω_B : ℂ) • ((stiffnessBSRPrecondSymbol α β h θ)⁻¹ * saddleSymbol β h θ) := by rfl

/-- Exact ($\alpha = 1$) stiffness-based Braess–Sarazin relaxation error-propagation symbol
$\widetilde{\mathcal{S}}_B(\omega_B, \boldsymbol{\theta}) =
I - \omega_B \widetilde{\mathcal{K}}_f^{-1} \widetilde{\mathcal{L}}$. -/
noncomputable def exactStiffnessBSRErrorSymbol (β h ω_B : ℝ) (θ : ℝ × ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  stiffnessBSRErrorSymbol 1 β h ω_B θ

/-- Definitional expansion of `exactStiffnessBSRErrorSymbol`. -/
theorem exactStiffnessBSRErrorSymbol_def (β h ω_B : ℝ) (θ : ℝ × ℝ) :
    exactStiffnessBSRErrorSymbol β h ω_B θ = stiffnessBSRErrorSymbol 1 β h ω_B θ := by rfl

/-- **Exact $3 \times 3$ stiffness-BSR pencil determinant factorization**:
$\det(\widetilde{\mathcal{L}} - \lambda \widetilde{\mathcal{K}}_f(\alpha)) =
(1 - \lambda)^2 (a - \lambda \alpha \hat{a}) (-2\beta b^2 - a^2)$. -/
theorem det_saddleSymbol_sub_smul_stiffnessBSRPrecondSymbol
    (α β h : ℝ) (θ : ℝ × ℝ) (μ : ℂ) :
    (saddleSymbol β h θ - μ • stiffnessBSRPrecondSymbol α β h θ).det =
      (1 - μ) ^ 2 *
        ((q1MassSymbol2D h θ : ℂ) - μ * (α : ℂ) * (fdLaplacianInvSymbol2D h θ : ℂ)) *
        (-2 * (β : ℂ) * (q1StiffnessSymbol2D θ : ℂ) ^ 2 - (q1MassSymbol2D h θ : ℂ) ^ 2) := by
  rw [saddleSymbol_def, stiffnessBSRPrecondSymbol_def, saddleSymbolOfEntries_sub_smul,
    det_saddleSymbolOfEntries]
  ring

/-- Specialization of the pencil determinant formula to $\alpha = 1$. -/
theorem det_saddleSymbol_sub_smul_exactStiffnessBSRPrecondSymbol
    (β h : ℝ) (θ : ℝ × ℝ) (μ : ℂ) :
    (saddleSymbol β h θ - μ • exactStiffnessBSRPrecondSymbol β h θ).det =
      (1 - μ) ^ 2 *
        ((q1MassSymbol2D h θ : ℂ) - μ * (fdLaplacianInvSymbol2D h θ : ℂ)) *
        (-2 * (β : ℂ) * (q1StiffnessSymbol2D θ : ℂ) ^ 2 - (q1MassSymbol2D h θ : ℂ) ^ 2) := by
  simpa [exactStiffnessBSRPrecondSymbol_def] using
    det_saddleSymbol_sub_smul_stiffnessBSRPrecondSymbol 1 β h θ μ

/-- Closed-form determinant of `saddleSymbol β h θ`. -/
theorem det_saddleSymbol (β h : ℝ) (θ : ℝ × ℝ) :
    (saddleSymbol β h θ).det =
      (q1MassSymbol2D h θ : ℂ) *
        (-2 * (β : ℂ) * (q1StiffnessSymbol2D θ : ℂ) ^ 2 - (q1MassSymbol2D h θ : ℂ) ^ 2) := by
  rw [saddleSymbol_def, det_saddleSymbolOfEntries]; ring

/-- Closed-form determinant of `stiffnessBSRPrecondSymbol α β h θ`. -/
theorem det_stiffnessBSRPrecondSymbol (α β h : ℝ) (θ : ℝ × ℝ) :
    (stiffnessBSRPrecondSymbol α β h θ).det =
      (α : ℂ) * (fdLaplacianInvSymbol2D h θ : ℂ) *
        (-2 * (β : ℂ) * (q1StiffnessSymbol2D θ : ℂ) ^ 2 - (q1MassSymbol2D h θ : ℂ) ^ 2) := by
  rw [stiffnessBSRPrecondSymbol_def, det_saddleSymbolOfEntries]; ring

private lemma neg_two_beta_stiffness_sq_sub_mass_sq_ne_zero {β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0)
    (θ : ℝ × ℝ) :
    (-2 * (β : ℂ) * (q1StiffnessSymbol2D θ : ℂ) ^ 2 - (q1MassSymbol2D h θ : ℂ) ^ 2) ≠ 0 := by
  have ha : 0 < q1MassSymbol2D h θ := q1MassSymbol2D_pos hh θ
  have hreal : -2 * β * q1StiffnessSymbol2D θ ^ 2 - q1MassSymbol2D h θ ^ 2 < 0 := by
    have hb2 : 0 ≤ 2 * β * q1StiffnessSymbol2D θ ^ 2 := by positivity
    have ha2 : 0 < q1MassSymbol2D h θ ^ 2 := sq_pos_of_pos ha
    linarith
  have hcast :
      (-2 * (β : ℂ) * (q1StiffnessSymbol2D θ : ℂ) ^ 2 - (q1MassSymbol2D h θ : ℂ) ^ 2) =
        ((-2 * β * q1StiffnessSymbol2D θ ^ 2 - q1MassSymbol2D h θ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr hreal.ne

/-- **Universal nonsingularity of `saddleSymbol`**: for every `0 < β`, `h ≠ 0`, and frequency pair
`θ : ℝ × ℝ` (including `(-π / 2, -π / 2)` and `(0, 0)`), `saddleSymbol β h θ` is invertible. -/
theorem isUnit_saddleSymbol {β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0) (θ : ℝ × ℝ) :
    IsUnit (saddleSymbol β h θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_saddleSymbol]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (q1MassSymbol2D_pos hh θ).ne')
    (neg_two_beta_stiffness_sq_sub_mass_sq_ne_zero hβ hh θ)

/-- **Nonsingularity of `stiffnessBSRPrecondSymbol`** whenever `α ≠ 0`, `0 < β`, `h ≠ 0`, and
`fdLaplacianSymbol2D h θ ≠ 0`. -/
theorem isUnit_stiffnessBSRPrecondSymbol {α β h : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hh : h ≠ 0)
    {θ : ℝ × ℝ} (hfd : fdLaplacianSymbol2D h θ ≠ 0) :
    IsUnit (stiffnessBSRPrecondSymbol α β h θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_stiffnessBSRPrecondSymbol]
  have hinv : fdLaplacianInvSymbol2D h θ ≠ 0 := by
    rw [fdLaplacianInvSymbol2D_def]
    exact inv_ne_zero hfd
  exact mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) (Complex.ofReal_ne_zero.mpr hinv))
    (neg_two_beta_stiffness_sq_sub_mass_sq_ne_zero hβ hh θ)

/-- High-frequency nonsingularity of `stiffnessBSRPrecondSymbol` for `α ≠ 0`, `0 < β`, `h ≠ 0`,
and `θ ∈ highFreqDomain`. -/
theorem isUnit_stiffnessBSRPrecondSymbol_of_mem_highFreqDomain {α β h : ℝ} (hα : α ≠ 0)
    (hβ : 0 < β) (hh : h ≠ 0) {θ : ℝ × ℝ} (hθ : θ ∈ highFreqDomain) :
    IsUnit (stiffnessBSRPrecondSymbol α β h θ) :=
  isUnit_stiffnessBSRPrecondSymbol hα hβ hh
    (fdLaplacianSymbol2D_pos_of_mem_highFreqDomain hh hθ).ne'

/-- Nonsingularity of `stiffnessBSRPrecondSymbol` at the corner frequency `(-π / 2, -π / 2)`. -/
theorem isUnit_stiffnessBSRPrecondSymbol_neg_half_pi_pair {α β h : ℝ} (hα : α ≠ 0)
    (hβ : 0 < β) (hh : h ≠ 0) :
    IsUnit (stiffnessBSRPrecondSymbol α β h (-Real.pi / 2, -Real.pi / 2)) := by
  refine isUnit_stiffnessBSRPrecondSymbol hα hβ hh ?_
  rw [fdLaplacianSymbol2D_def, show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg,
    Real.cos_pi_div_two]
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  positivity

/-- High-frequency nonsingularity of `exactStiffnessBSRPrecondSymbol` ($\alpha = 1$). -/
theorem isUnit_exactStiffnessBSRPrecondSymbol_of_mem_highFreqDomain {β h : ℝ}
    (hβ : 0 < β) (hh : h ≠ 0) {θ : ℝ × ℝ} (hθ : θ ∈ highFreqDomain) :
    IsUnit (exactStiffnessBSRPrecondSymbol β h θ) :=
  isUnit_stiffnessBSRPrecondSymbol_of_mem_highFreqDomain one_ne_zero hβ hh hθ

/-- Nonsingularity of `exactStiffnessBSRPrecondSymbol` at `(-π / 2, -π / 2)`. -/
theorem isUnit_exactStiffnessBSRPrecondSymbol_neg_half_pi_pair {β h : ℝ}
    (hβ : 0 < β) (hh : h ≠ 0) :
    IsUnit (exactStiffnessBSRPrecondSymbol β h (-Real.pi / 2, -Real.pi / 2)) :=
  isUnit_stiffnessBSRPrecondSymbol_neg_half_pi_pair one_ne_zero hβ hh

private lemma mem_spectrum_inv_mul_iff_det_sub_smul_eq_zero
    {n : Type*} [Fintype n] [DecidableEq n] {K L : Matrix n n ℂ} (hK : IsUnit K) (μ : ℂ) :
    μ ∈ spectrum ℂ (K⁻¹ * L) ↔ (L - μ • K).det = 0 := by
  rw [spectrum.mem_iff, ← IsUnit.neg_iff, neg_sub, Algebra.algebraMap_eq_smul_one]
  have hmul : K * (K⁻¹ * L - μ • 1) = L - μ • K := by
    rw [mul_sub, ← mul_assoc, Matrix.mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp hK), one_mul,
      mul_smul_one]
  have hu : IsUnit (K⁻¹ * L - μ • (1 : Matrix n n ℂ)) ↔ IsUnit (L - μ • K) := by
    rw [← hmul]
    exact ⟨fun h ↦ hK.mul h, fun h ↦ isUnit_of_mul_isUnit_right h⟩
  rw [hu, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

private lemma spectrum_one_sub_smul_pair {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {z₁ z₂ : ℂ} (hspec : spectrum ℂ A = {z₁, z₂}) (ω : ℝ) :
    spectrum ℂ (1 - (ω : ℂ) • A) = {1 - (ω : ℂ) * z₁, 1 - (ω : ℂ) * z₂} := by
  have hne : (spectrum ℂ A).Nonempty := hspec ▸ ⟨z₁, Or.inl rfl⟩
  let p : ℂ[X] := 1 - C (ω : ℂ) * X
  have haeval : aeval A p = 1 - (ω : ℂ) • A := by
    simp [p, Algebra.smul_def]
  rw [← haeval, spectrum.map_polynomial_aeval_of_nonempty A p hne, hspec]
  ext w
  simp [p]

private lemma matrixSpectralRadius_eq_max_of_spectrum_pair
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} {z₁ z₂ : ℂ} (hspec : spectrum ℂ M = {z₁, z₂}) :
    matrixSpectralRadius M = max ‖z₁‖ ‖z₂‖ := by
  apply le_antisymm
  · rw [matrixSpectralRadius_le_iff]
    intro μ hμ
    rw [hspec] at hμ
    rcases hμ with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · exact norm_le_matrixSpectralRadius_of_mem_spectrum (hspec ▸ Or.inl rfl)
    · exact norm_le_matrixSpectralRadius_of_mem_spectrum (hspec ▸ Or.inr rfl)

/-- **Exact spectrum of $\widetilde{\mathcal{K}}_f(\alpha)^{-1} \widetilde{\mathcal{L}}$**:
whenever `α ≠ 0`, `0 < β`, `h ≠ 0`, and `fdLaplacianSymbol2D h θ ≠ 0`, the complex spectrum is
`{1, (a / â) / α}`. -/
theorem spectrum_stiffnessBSRPrecondSymbol_inv_mul_saddleSymbol
    {α β h : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hh : h ≠ 0)
    {θ : ℝ × ℝ} (hfd : fdLaplacianSymbol2D h θ ≠ 0) :
    spectrum ℂ ((stiffnessBSRPrecondSymbol α β h θ)⁻¹ * saddleSymbol β h θ) =
      {(1 : ℂ), (((q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ) / α : ℝ) : ℂ)} := by
  have hK := isUnit_stiffnessBSRPrecondSymbol hα hβ hh hfd
  have hinv : fdLaplacianInvSymbol2D h θ ≠ 0 := by
    rw [fdLaplacianInvSymbol2D_def]; exact inv_ne_zero hfd
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hinvc : (fdLaplacianInvSymbol2D h θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hinv
  have hfac3 := neg_two_beta_stiffness_sq_sub_mass_sq_ne_zero hβ hh θ
  ext μ
  rw [mem_spectrum_inv_mul_iff_det_sub_smul_eq_zero hK,
    det_saddleSymbol_sub_smul_stiffnessBSRPrecondSymbol, mul_eq_zero, mul_eq_zero]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hfac3, or_false, sq_eq_zero_iff]
  constructor
  · rintro (h1 | h2)
    · left; linear_combination -h1
    · right
      have hμ : μ * ((α : ℂ) * (fdLaplacianInvSymbol2D h θ : ℂ)) = (q1MassSymbol2D h θ : ℂ) := by
        linear_combination -h2
      have hμ' : μ = (q1MassSymbol2D h θ : ℂ) / ((α : ℂ) * (fdLaplacianInvSymbol2D h θ : ℂ)) :=
        (eq_div_iff (mul_ne_zero hαc hinvc)).mpr hμ
      rw [hμ']; push_cast; ring
  · rintro (rfl | rfl)
    · left; ring
    · right; push_cast; field_simp [hαc, hinvc]; ring

/-- Specialization of `spectrum_stiffnessBSRPrecondSymbol_inv_mul_saddleSymbol` to $\alpha = 1$:
the eigenvalues of $\widetilde{\mathcal{K}}_f^{-1}\widetilde{\mathcal{L}}$ are $1$ and
$a / \hat{a}$. -/
theorem spectrum_exactStiffnessBSRPrecondSymbol_inv_mul_saddleSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0) {θ : ℝ × ℝ} (hfd : fdLaplacianSymbol2D h θ ≠ 0) :
    spectrum ℂ ((exactStiffnessBSRPrecondSymbol β h θ)⁻¹ * saddleSymbol β h θ) =
      {(1 : ℂ), ((q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ : ℝ) : ℂ)} := by
  simpa [exactStiffnessBSRPrecondSymbol_def] using
    spectrum_stiffnessBSRPrecondSymbol_inv_mul_saddleSymbol one_ne_zero hβ hh hfd

/-- **Exact spectrum of `stiffnessBSRErrorSymbol α β h ω_B θ`**: whenever `α ≠ 0`, `0 < β`,
`h ≠ 0`, and `fdLaplacianSymbol2D h θ ≠ 0`, the eigenvalues are `1 - ω_B` and
`1 - (ω_B / α) * (a / â)`. -/
theorem spectrum_stiffnessBSRErrorSymbol
    {α β h : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hh : h ≠ 0) (ω_B : ℝ)
    {θ : ℝ × ℝ} (hfd : fdLaplacianSymbol2D h θ ≠ 0) :
    spectrum ℂ (stiffnessBSRErrorSymbol α β h ω_B θ) =
      {((1 - ω_B : ℝ) : ℂ),
        ((1 - (ω_B / α) * (q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ) : ℝ) : ℂ)} := by
  rw [stiffnessBSRErrorSymbol_def,
    spectrum_one_sub_smul_pair
      (spectrum_stiffnessBSRPrecondSymbol_inv_mul_saddleSymbol hα hβ hh hfd) ω_B]
  congr 1
  · push_cast; ring
  · congr 1; push_cast; ring

/-- Specialization of `spectrum_stiffnessBSRErrorSymbol` to $\alpha = 1$. -/
theorem spectrum_exactStiffnessBSRErrorSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0) (ω_B : ℝ)
    {θ : ℝ × ℝ} (hfd : fdLaplacianSymbol2D h θ ≠ 0) :
    spectrum ℂ (exactStiffnessBSRErrorSymbol β h ω_B θ) =
      {((1 - ω_B : ℝ) : ℂ),
        ((1 - ω_B * (q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ) : ℝ) : ℂ)} := by
  simpa [exactStiffnessBSRErrorSymbol_def] using
    spectrum_stiffnessBSRErrorSymbol one_ne_zero hβ hh ω_B hfd

/-- **Exact spectrum of `(stiffnessBSRErrorSymbol α β h ω_B θ) ^ ν`** for any step count `ν : ℕ`. -/
theorem spectrum_stiffnessBSRErrorSymbol_pow
    {α β h : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hh : h ≠ 0) (ω_B : ℝ) (ν : ℕ)
    {θ : ℝ × ℝ} (hfd : fdLaplacianSymbol2D h θ ≠ 0) :
    spectrum ℂ (stiffnessBSRErrorSymbol α β h ω_B θ ^ ν) =
      {(((1 - ω_B) ^ ν : ℝ) : ℂ),
        (((1 - (ω_B / α) * (q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ)) ^ ν : ℝ) : ℂ)} := by
  have hspec := spectrum_stiffnessBSRErrorSymbol hα hβ hh ω_B hfd
  have hne : (spectrum ℂ (stiffnessBSRErrorSymbol α β h ω_B θ)).Nonempty :=
    hspec ▸ ⟨((1 - ω_B : ℝ) : ℂ), Or.inl rfl⟩
  rw [spectrum.map_pow_of_nonempty hne ν, hspec]
  ext z
  simp [Complex.ofReal_pow]

/-- **Exact spectral radius of `stiffnessBSRErrorSymbol α β h ω_B θ`** whenever `α ≠ 0`, `0 < β`,
`h ≠ 0`, and `fdLaplacianSymbol2D h θ ≠ 0`. -/
theorem matrixSpectralRadius_stiffnessBSRErrorSymbol
    {α β h : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hh : h ≠ 0) (ω_B : ℝ)
    {θ : ℝ × ℝ} (hfd : fdLaplacianSymbol2D h θ ≠ 0) :
    matrixSpectralRadius (stiffnessBSRErrorSymbol α β h ω_B θ) =
      max |1 - ω_B| |1 - (ω_B / α) * (q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ)| := by
  rw [matrixSpectralRadius_eq_max_of_spectrum_pair
    (spectrum_stiffnessBSRErrorSymbol hα hβ hh ω_B hfd)]
  simp only [Complex.norm_real, Real.norm_eq_abs]

/-- Specialization of `matrixSpectralRadius_stiffnessBSRErrorSymbol` to $\alpha = 1$. -/
theorem matrixSpectralRadius_exactStiffnessBSRErrorSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0) (ω_B : ℝ)
    {θ : ℝ × ℝ} (hfd : fdLaplacianSymbol2D h θ ≠ 0) :
    matrixSpectralRadius (exactStiffnessBSRErrorSymbol β h ω_B θ) =
      max |1 - ω_B| |1 - ω_B * (q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ)| := by
  simpa [exactStiffnessBSRErrorSymbol_def] using
    matrixSpectralRadius_stiffnessBSRErrorSymbol one_ne_zero hβ hh ω_B hfd

/-- **Power law for the spectral radius of `stiffnessBSRErrorSymbol`**:
`matrixSpectralRadius (S ^ ν) = (matrixSpectralRadius S) ^ ν`. -/
theorem matrixSpectralRadius_stiffnessBSRErrorSymbol_pow
    {α β h : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hh : h ≠ 0) (ω_B : ℝ) (ν : ℕ)
    {θ : ℝ × ℝ} (hfd : fdLaplacianSymbol2D h θ ≠ 0) :
    matrixSpectralRadius (stiffnessBSRErrorSymbol α β h ω_B θ ^ ν) =
      matrixSpectralRadius (stiffnessBSRErrorSymbol α β h ω_B θ) ^ ν := by
  rw [matrixSpectralRadius_eq_max_of_spectrum_pair
      (spectrum_stiffnessBSRErrorSymbol_pow hα hβ hh ω_B ν hfd),
    matrixSpectralRadius_stiffnessBSRErrorSymbol hα hβ hh ω_B hfd]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_pow]
  rcases le_total |1 - ω_B|
      |1 - (ω_B / α) * (q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ)| with hle | hle
  · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ (abs_nonneg _) hle ν)]
  · rw [max_eq_left hle, max_eq_left (pow_le_pow_left₀ (abs_nonneg _) hle ν)]

/-- Specialization of `spectrum_stiffnessBSRErrorSymbol_pow` to $\alpha = 1$. -/
theorem spectrum_exactStiffnessBSRErrorSymbol_pow
    {β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0) (ω_B : ℝ) (ν : ℕ)
    {θ : ℝ × ℝ} (hfd : fdLaplacianSymbol2D h θ ≠ 0) :
    spectrum ℂ (exactStiffnessBSRErrorSymbol β h ω_B θ ^ ν) =
      {(((1 - ω_B) ^ ν : ℝ) : ℂ),
        (((1 - ω_B * (q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ)) ^ ν : ℝ) : ℂ)} := by
  simpa [exactStiffnessBSRErrorSymbol_def] using
    spectrum_stiffnessBSRErrorSymbol_pow one_ne_zero hβ hh ω_B ν hfd

/-- Power law for the spectral radius of `exactStiffnessBSRErrorSymbol` ($\alpha = 1$). -/
theorem matrixSpectralRadius_exactStiffnessBSRErrorSymbol_pow
    {β h : ℝ} (hβ : 0 < β) (hh : h ≠ 0) (ω_B : ℝ) (ν : ℕ)
    {θ : ℝ × ℝ} (hfd : fdLaplacianSymbol2D h θ ≠ 0) :
    matrixSpectralRadius (exactStiffnessBSRErrorSymbol β h ω_B θ ^ ν) =
      matrixSpectralRadius (exactStiffnessBSRErrorSymbol β h ω_B θ) ^ ν := by
  simpa [exactStiffnessBSRErrorSymbol_def] using
    matrixSpectralRadius_stiffnessBSRErrorSymbol_pow one_ne_zero hβ hh ω_B ν hfd

end SaddleBlockSymbols

/-! ### 2. High-Frequency Ratio Enclosure and Scalar Mass–Laplacian Smoothers -/

section MassLaplacianSmoothers

private lemma abs_one_sub_mul_le_max {a b t : ℝ} (ht : t ∈ Set.Icc a b) (c : ℝ) :
    |1 - c * t| ≤ max |1 - c * a| |1 - c * b| := by
  rcases ht with ⟨hat, htb⟩
  rw [abs_le]
  constructor
  · have h1 : -max |1 - c * a| |1 - c * b| ≤ 1 - c * a := by
      linarith [neg_abs_le (1 - c * a), le_max_left |1 - c * a| |1 - c * b|]
    have h2 : -max |1 - c * a| |1 - c * b| ≤ 1 - c * b := by
      linarith [neg_abs_le (1 - c * b), le_max_right |1 - c * a| |1 - c * b|]
    rcases le_total 0 c with hc | hc <;> nlinarith
  · have h1 : 1 - c * a ≤ max |1 - c * a| |1 - c * b| :=
      (le_abs_self _).trans (le_max_left _ _)
    have h2 : 1 - c * b ≤ max |1 - c * a| |1 - c * b| :=
      (le_abs_self _).trans (le_max_right _ _)
    rcases le_total 0 c with hc | hc <;> nlinarith

private lemma isGreatest_abs_one_sub_mul_image {X : Type*} {s : Set X} {f : X → ℝ} {a b : ℝ}
    (ha : IsLeast (f '' s) a) (hb : IsGreatest (f '' s) b) (c : ℝ) :
    IsGreatest ((fun x ↦ |1 - c * f x|) '' s) (max |1 - c * a| |1 - c * b|) := by
  refine ⟨?_, ?_⟩
  · rcases ha.1 with ⟨xa, hxa, hfa⟩
    rcases hb.1 with ⟨xb, hxb, hfb⟩
    rcases le_total |1 - c * a| |1 - c * b| with hle | hle
    · rw [max_eq_right hle]; exact ⟨xb, hxb, by dsimp only; rw [hfb]⟩
    · rw [max_eq_left hle]; exact ⟨xa, hxa, by dsimp only; rw [hfa]⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact abs_one_sub_mul_le_max ⟨ha.2 ⟨x, hx, rfl⟩, hb.2 ⟨x, hx, rfl⟩⟩ c

private lemma isGreatest_max_const_abs_one_sub_mul_image {X : Type*} {s : Set X} {f : X → ℝ}
    {a b : ℝ} (ha : IsLeast (f '' s) a) (hb : IsGreatest (f '' s) b) (d c : ℝ) :
    IsGreatest ((fun x ↦ max d |1 - c * f x|) '' s) (max d (max |1 - c * a| |1 - c * b|)) := by
  have hg := isGreatest_abs_one_sub_mul_image ha hb c
  refine ⟨?_, ?_⟩
  · obtain ⟨x₀, hx₀, hfx₀⟩ := hg.1
    dsimp only at hfx₀
    exact ⟨x₀, hx₀, by dsimp only; rw [hfx₀]⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact max_le_max le_rfl (hg.2 ⟨x, hx, rfl⟩)

private lemma two_point_minimax_lower_bound {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : (b - a) / (a + b) = c) (ω : ℝ) :
    c ≤ max |1 - a * ω| |1 - b * ω| := by
  subst hc
  have h1 : 1 - a * ω ≤ max |1 - a * ω| |1 - b * ω| :=
    (le_abs_self _).trans (le_max_left _ _)
  have h2 : b * ω - 1 ≤ max |1 - a * ω| |1 - b * ω| := by
    linarith [neg_abs_le (1 - b * ω), le_max_right |1 - a * ω| |1 - b * ω|]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma two_point_minimax_le_iff {a b c ω₀ : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : (b - a) / (a + b) = c) (hω₀ : 2 / (a + b) = ω₀) (ω : ℝ) :
    max |1 - a * ω| |1 - b * ω| ≤ c ↔ ω = ω₀ := by
  subst hc; subst hω₀
  have hb : 0 < b := ha.trans hab
  have hsum : 0 < a + b := by linarith
  constructor
  · intro hle
    have h1 : 1 - a * ω ≤ (b - a) / (a + b) :=
      ((le_abs_self _).trans (le_max_left _ _)).trans hle
    have h2 : b * ω - 1 ≤ (b - a) / (a + b) := by
      have hm : b * ω - 1 ≤ max |1 - a * ω| |1 - b * ω| := by
        linarith [neg_abs_le (1 - b * ω), le_max_right |1 - a * ω| |1 - b * ω|]
      exact hm.trans hle
    have h1' : (1 - a * ω) * (a + b) ≤ b - a := by
      simpa [div_mul_cancel₀ _ hsum.ne'] using mul_le_mul_of_nonneg_right h1 hsum.le
    have h2' : (b * ω - 1) * (a + b) ≤ b - a := by
      simpa [div_mul_cancel₀ _ hsum.ne'] using mul_le_mul_of_nonneg_right h2 hsum.le
    have hlo : 2 * a ≤ a * (ω * (a + b)) := by nlinarith
    have hhi : b * (ω * (a + b)) ≤ 2 * b := by nlinarith
    have heq : ω * (a + b) = 2 := by nlinarith
    exact (eq_div_iff hsum.ne').mpr heq
  · rintro rfl
    have eq1 : 1 - a * (2 / (a + b)) = (b - a) / (a + b) := by field_simp [hsum.ne']; ring
    have eq2 : 1 - b * (2 / (a + b)) = -((b - a) / (a + b)) := by field_simp [hsum.ne']; ring
    have hnn : 0 ≤ (b - a) / (a + b) := div_nonneg (by linarith) hsum.le
    rw [eq1, eq2, abs_neg, abs_of_nonneg hnn, max_self]

private lemma prod_cos_highFreq_mem_Icc {c₁ c₂ : ℝ} (hc1 : c₁ ∈ Set.Icc (-1) 1)
    (hc2 : c₂ ∈ Set.Icc (-1) 1) (hsign : c₁ ≤ 0 ∨ c₂ ≤ 0) :
    (2 / 9) * (2 + c₁) * (2 + c₂) * (2 - c₁ - c₂) ∈ Set.Icc (8 / 9) (16 / 9) := by
  have hhi : (2 + c₁) * (2 + c₂) * (2 - c₁ - c₂) ≤ 8 := by
    have hid :
        8 - (2 + c₁) * (2 + c₂) * (2 - c₁ - c₂) =
          (2 + c₁) * (c₂ + c₁ / 2) ^ 2 + c₁ ^ 2 * (6 - c₁) / 4 := by ring
    have hp1 : 0 ≤ 2 + c₁ := by linarith [hc1.1]
    have hp2 : 0 ≤ 6 - c₁ := by linarith [hc1.2]
    have hnn : 0 ≤ (2 + c₁) * (c₂ + c₁ / 2) ^ 2 + c₁ ^ 2 * (6 - c₁) / 4 := by positivity
    linarith
  have hlo_aux : ∀ u v : ℝ, -1 ≤ u → u ≤ 0 → -1 ≤ v → v ≤ 1 →
      4 ≤ (2 + u) * (2 + v) * (2 - u - v) := by
    intro u v hu1 hu0 hv1 hv2
    have hid :
        (2 + u) * (2 + v) * (2 - u - v) - 4 =
          ((1 - v) / 2) * ((1 + u) * (2 - u)) +
            ((1 + v) / 2) * (2 + 3 * (-u) * (1 + u)) +
            (2 + u) * ((1 - v) * (1 + v)) := by ring
    have p1 : 0 ≤ 1 + u := by linarith
    have p2 : 0 ≤ 2 - u := by linarith
    have p3 : 0 ≤ -u := by linarith
    have p4 : 0 ≤ 2 + u := by linarith
    have q1 : 0 ≤ 1 - v := by linarith
    have q2 : 0 ≤ 1 + v := by linarith
    have hnn :
        0 ≤ ((1 - v) / 2) * ((1 + u) * (2 - u)) +
              ((1 + v) / 2) * (2 + 3 * (-u) * (1 + u)) +
              (2 + u) * ((1 - v) * (1 + v)) := by positivity
    linarith
  have hlo : 4 ≤ (2 + c₁) * (2 + c₂) * (2 - c₁ - c₂) := by
    rcases hsign with hc1_np | hc2_np
    · exact hlo_aux c₁ c₂ hc1.1 hc1_np hc2.1 hc2.2
    · rw [show (2 + c₁) * (2 + c₂) * (2 - c₁ - c₂) =
          (2 + c₂) * (2 + c₁) * (2 - c₂ - c₁) by ring]
      exact hlo_aux c₂ c₁ hc2.1 hc2_np hc1.1 hc1.2
  exact ⟨by linarith, by linarith⟩

/-- **High-frequency symbol ratio enclosure**: for `h ≠ 0` and `θ ∈ highFreqDomain`,
$a / \hat{a} = \widetilde{M}\widetilde{A}_{fd} \in [8/9, 16/9]$. -/
theorem ratio_q1Mass_fdLaplacianInv_mem_Icc {h : ℝ} (hh : h ≠ 0) {θ : ℝ × ℝ}
    (hθ : θ ∈ highFreqDomain) :
    q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ ∈ Set.Icc (8 / 9) (16 / 9) := by
  rw [← q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq_div_invSymbol,
    q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq hh]
  have himg : (Real.cos θ.1, Real.cos θ.2) ∈
      (fun p : ℝ × ℝ ↦ (Real.cos p.1, Real.cos p.2)) '' highFreqDomain := ⟨θ, hθ, rfl⟩
  rw [cosPair_image_highFreqDomain] at himg
  exact prod_cos_highFreq_mem_Icc himg.1 himg.2.1 himg.2.2

/-- Exact value `(a / â)(π, π) = 8 / 9` for `h ≠ 0`. -/
theorem ratio_q1Mass_fdLaplacianInv_pi_pair {h : ℝ} (hh : h ≠ 0) :
    q1MassSymbol2D h (Real.pi, Real.pi) / fdLaplacianInvSymbol2D h (Real.pi, Real.pi) =
      8 / 9 := by
  rw [← q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq_div_invSymbol,
    q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq hh]
  simp only [Real.cos_pi]
  norm_num

/-- Exact value `(a / â)(π / 2, π / 2) = 16 / 9` for `h ≠ 0`. -/
theorem ratio_q1Mass_fdLaplacianInv_half_pi_pair {h : ℝ} (hh : h ≠ 0) :
    q1MassSymbol2D h (Real.pi / 2, Real.pi / 2) /
        fdLaplacianInvSymbol2D h (Real.pi / 2, Real.pi / 2) =
      16 / 9 := by
  rw [← q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq_div_invSymbol,
    q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq hh]
  simp only [Real.cos_pi_div_two]
  norm_num

/-- **Sharp lower bound `8 / 9` of `a / â` on `highFreqDomain`**, attained at `(π, π)`. -/
theorem isLeast_ratio_q1Mass_fdLaplacianInv_highFreqDomain {h : ℝ} (hh : h ≠ 0) :
    IsLeast ((fun θ ↦ q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ) '' highFreqDomain)
      (8 / 9) := by
  refine ⟨⟨(Real.pi, Real.pi), pi_pair_mem_highFreqDomain,
    ratio_q1Mass_fdLaplacianInv_pi_pair hh⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact (ratio_q1Mass_fdLaplacianInv_mem_Icc hh hθ).1

/-- **Sharp upper bound `16 / 9` of `a / â` on `highFreqDomain`**, attained at
`(π / 2, π / 2)`. -/
theorem isGreatest_ratio_q1Mass_fdLaplacianInv_highFreqDomain {h : ℝ} (hh : h ≠ 0) :
    IsGreatest ((fun θ ↦ q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ) '' highFreqDomain)
      (16 / 9) := by
  refine ⟨⟨(Real.pi / 2, Real.pi / 2), half_pi_pair_mem_highFreqDomain,
    ratio_q1Mass_fdLaplacianInv_half_pi_pair hh⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact (ratio_q1Mass_fdLaplacianInv_mem_Icc hh hθ).2

private lemma spectrum_matrix_fin_one (z : ℂ) :
    spectrum ℂ (Matrix.of fun _ _ : Fin 1 ↦ z) = {z, z} := by
  ext μ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Matrix.det_fin_one]
  simp [sub_eq_zero]

private lemma matrixSpectralRadius_matrix_fin_one (z : ℂ) :
    matrixSpectralRadius (Matrix.of fun _ _ : Fin 1 ↦ z) = ‖z‖ := by
  rw [matrixSpectralRadius_eq_max_of_spectrum_pair (spectrum_matrix_fin_one z), max_self]

/-- Scalar $1 \times 1$ LFA error-propagation symbol $\widetilde{\mathcal{S}}(\omega,
\boldsymbol{\theta}) = 1 - \omega \widetilde{M A_{fd}}(\boldsymbol{\theta})$ when using the $Q_1$
mass operator $M$ to approximate $A_{fd}^{-1}$. -/
noncomputable def massApproxLaplaceErrorSymbol (h ω : ℝ) (θ : ℝ × ℝ) :
    Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦
    1 - (ω : ℂ) * stencilSymbol2D (convStencil2D (q1MassStencil2D h) (fdLaplacianStencil2D h)) θ

/-- Definitional expansion of `massApproxLaplaceErrorSymbol`. -/
theorem massApproxLaplaceErrorSymbol_def (h ω : ℝ) (θ : ℝ × ℝ) :
    massApproxLaplaceErrorSymbol h ω θ =
      Matrix.of fun _ _ ↦
        1 - (ω : ℂ) *
          stencilSymbol2D (convStencil2D (q1MassStencil2D h) (fdLaplacianStencil2D h)) θ := by
  rfl

/-- Scalar $1 \times 1$ LFA error-propagation symbol $\widetilde{\mathcal{S}}_{fd}(\omega,
\boldsymbol{\theta}) = 1 - \omega \widetilde{A_{fd} M}(\boldsymbol{\theta})$ when using the
5-point Laplacian $A_{fd}$ to approximate $M^{-1}$. -/
noncomputable def laplaceApproxMassErrorSymbol (h ω : ℝ) (θ : ℝ × ℝ) :
    Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦
    1 - (ω : ℂ) * stencilSymbol2D (convStencil2D (fdLaplacianStencil2D h) (q1MassStencil2D h)) θ

/-- Definitional expansion of `laplaceApproxMassErrorSymbol`. -/
theorem laplaceApproxMassErrorSymbol_def (h ω : ℝ) (θ : ℝ × ℝ) :
    laplaceApproxMassErrorSymbol h ω θ =
      Matrix.of fun _ _ ↦
        1 - (ω : ℂ) *
          stencilSymbol2D (convStencil2D (fdLaplacianStencil2D h) (q1MassStencil2D h)) θ := by
  rfl

/-- Exact spectral radius `|1 - ω * q1MassSymbol2D h θ * fdLaplacianSymbol2D h θ|` of
`massApproxLaplaceErrorSymbol h ω θ`. -/
theorem matrixSpectralRadius_massApproxLaplaceErrorSymbol (h ω : ℝ) (θ : ℝ × ℝ) :
    matrixSpectralRadius (massApproxLaplaceErrorSymbol h ω θ) =
      |1 - ω * q1MassSymbol2D h θ * fdLaplacianSymbol2D h θ| := by
  rw [massApproxLaplaceErrorSymbol_def, matrixSpectralRadius_matrix_fin_one,
    stencilSymbol2D_convStencil2D, stencilSymbol2D_q1MassStencil2D,
    stencilSymbol2D_fdLaplacianStencil2D]
  have hcast :
      (1 : ℂ) - (ω : ℂ) * ((q1MassSymbol2D h θ : ℂ) * (fdLaplacianSymbol2D h θ : ℂ)) =
        ((1 - ω * q1MassSymbol2D h θ * fdLaplacianSymbol2D h θ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-- Exact spectral radius `|1 - ω * fdLaplacianSymbol2D h θ * q1MassSymbol2D h θ|` of
`laplaceApproxMassErrorSymbol h ω θ`. -/
theorem matrixSpectralRadius_laplaceApproxMassErrorSymbol (h ω : ℝ) (θ : ℝ × ℝ) :
    matrixSpectralRadius (laplaceApproxMassErrorSymbol h ω θ) =
      |1 - ω * fdLaplacianSymbol2D h θ * q1MassSymbol2D h θ| := by
  rw [laplaceApproxMassErrorSymbol_def, matrixSpectralRadius_matrix_fin_one,
    stencilSymbol2D_convStencil2D, stencilSymbol2D_fdLaplacianStencil2D,
    stencilSymbol2D_q1MassStencil2D]
  have hcast :
      (1 : ℂ) - (ω : ℂ) * ((fdLaplacianSymbol2D h θ : ℂ) * (q1MassSymbol2D h θ : ℂ)) =
        ((1 - ω * fdLaplacianSymbol2D h θ * q1MassSymbol2D h θ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-- Maximum high-frequency spectral radius of `massApproxLaplaceErrorSymbol h ω` for `0 < h`. -/
theorem isGreatest_massApproxLaplaceErrorSymbol_highFreqDomain {h : ℝ} (hh : 0 < h) (ω : ℝ) :
    IsGreatest
      ((fun θ ↦ matrixSpectralRadius (massApproxLaplaceErrorSymbol h ω θ)) '' highFreqDomain)
      (max |1 - (8 / 9) * ω| |1 - (16 / 9) * ω|) := by
  have hg := isGreatest_abs_one_sub_mul_image
    (isLeast_ratio_q1Mass_fdLaplacianInv_highFreqDomain hh.ne')
    (isGreatest_ratio_q1Mass_fdLaplacianInv_highFreqDomain hh.ne') ω
  have hfun :
      (fun θ ↦ matrixSpectralRadius (massApproxLaplaceErrorSymbol h ω θ)) =
        fun θ ↦ |1 - ω * (q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ)| := by
    funext θ
    rw [matrixSpectralRadius_massApproxLaplaceErrorSymbol,
      ← q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq_div_invSymbol, mul_assoc]
  rw [hfun, show (8 / 9 : ℝ) * ω = ω * (8 / 9) by ring,
    show (16 / 9 : ℝ) * ω = ω * (16 / 9) by ring]
  exact hg

/-- Closed-form LFA smoothing factor of `massApproxLaplaceErrorSymbol h` for `0 < h`. -/
theorem lfaSmoothingFactor_massApproxLaplaceErrorSymbol {h : ℝ} (hh : 0 < h) (ω : ℝ) :
    lfaSmoothingFactor (massApproxLaplaceErrorSymbol h) ω =
      max |1 - (8 / 9) * ω| |1 - (16 / 9) * ω| :=
  lfaSmoothingFactor_eq_of_isGreatest _ ω
    (isGreatest_massApproxLaplaceErrorSymbol_highFreqDomain hh ω)

/-- Evaluation `lfaSmoothingFactor (massApproxLaplaceErrorSymbol h) (3 / 4) = 1 / 3` for
`0 < h`. -/
theorem lfaSmoothingFactor_massApproxLaplaceErrorSymbol_three_quarters {h : ℝ} (hh : 0 < h) :
    lfaSmoothingFactor (massApproxLaplaceErrorSymbol h) (3 / 4) = 1 / 3 := by
  rw [lfaSmoothingFactor_massApproxLaplaceErrorSymbol hh]
  norm_num

/-- **Strict uniqueness of the optimal weight $\omega = 3/4$ for $I - \omega M A_{fd}$**:
`lfaSmoothingFactor (massApproxLaplaceErrorSymbol h) ω ≤ 1 / 3 ↔ ω = 3 / 4`. -/
theorem lfaSmoothingFactor_massApproxLaplaceErrorSymbol_le_iff {h : ℝ} (hh : 0 < h) (ω : ℝ) :
    lfaSmoothingFactor (massApproxLaplaceErrorSymbol h) ω ≤ 1 / 3 ↔ ω = 3 / 4 := by
  rw [lfaSmoothingFactor_massApproxLaplaceErrorSymbol hh]
  exact two_point_minimax_le_iff (a := 8 / 9) (b := 16 / 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ω

/-- `IsLeast` characterization of the optimal smoothing factor `1 / 3` for
`massApproxLaplaceErrorSymbol h`. -/
theorem isLeast_lfaSmoothingFactor_massApproxLaplaceErrorSymbol {h : ℝ} (hh : 0 < h) :
    IsLeast (lfaSmoothingFactor (massApproxLaplaceErrorSymbol h) '' Set.univ) (1 / 3) := by
  refine ⟨⟨3 / 4, Set.mem_univ _,
    lfaSmoothingFactor_massApproxLaplaceErrorSymbol_three_quarters hh⟩, ?_⟩
  rintro _ ⟨ω, -, rfl⟩
  rw [lfaSmoothingFactor_massApproxLaplaceErrorSymbol hh]
  exact two_point_minimax_lower_bound (a := 8 / 9) (b := 16 / 9)
    (by norm_num) (by norm_num) (by norm_num) ω

/-- **Optimal LFA smoothing factor `1 / 3` for $I - \omega M A_{fd}$** when `0 < h`. -/
theorem optimalLFASmoothingFactor_massApproxLaplaceErrorSymbol {h : ℝ} (hh : 0 < h) :
    optimalLFASmoothingFactor (massApproxLaplaceErrorSymbol h) Set.univ = 1 / 3 :=
  optimalLFASmoothingFactor_eq_of_isLeast _ _
    (isLeast_lfaSmoothingFactor_massApproxLaplaceErrorSymbol hh)

/-- Pointwise spectral-radius equality between `laplaceApproxMassErrorSymbol` and
`massApproxLaplaceErrorSymbol`. -/
theorem matrixSpectralRadius_laplaceApproxMassErrorSymbol_eq_massApprox (h ω : ℝ) (θ : ℝ × ℝ) :
    matrixSpectralRadius (laplaceApproxMassErrorSymbol h ω θ) =
      matrixSpectralRadius (massApproxLaplaceErrorSymbol h ω θ) := by
  rw [matrixSpectralRadius_laplaceApproxMassErrorSymbol,
    matrixSpectralRadius_massApproxLaplaceErrorSymbol]
  congr 1; ring

/-- Maximum high-frequency spectral radius of `laplaceApproxMassErrorSymbol h ω` for `0 < h`. -/
theorem isGreatest_laplaceApproxMassErrorSymbol_highFreqDomain {h : ℝ} (hh : 0 < h) (ω : ℝ) :
    IsGreatest
      ((fun θ ↦ matrixSpectralRadius (laplaceApproxMassErrorSymbol h ω θ)) '' highFreqDomain)
      (max |1 - (8 / 9) * ω| |1 - (16 / 9) * ω|) := by
  have hfun :
      (fun θ ↦ matrixSpectralRadius (laplaceApproxMassErrorSymbol h ω θ)) =
        fun θ ↦ matrixSpectralRadius (massApproxLaplaceErrorSymbol h ω θ) :=
    funext (matrixSpectralRadius_laplaceApproxMassErrorSymbol_eq_massApprox h ω)
  rw [hfun]
  exact isGreatest_massApproxLaplaceErrorSymbol_highFreqDomain hh ω

/-- Closed-form LFA smoothing factor of `laplaceApproxMassErrorSymbol h` for `0 < h`. -/
theorem lfaSmoothingFactor_laplaceApproxMassErrorSymbol {h : ℝ} (hh : 0 < h) (ω : ℝ) :
    lfaSmoothingFactor (laplaceApproxMassErrorSymbol h) ω =
      max |1 - (8 / 9) * ω| |1 - (16 / 9) * ω| :=
  lfaSmoothingFactor_eq_of_isGreatest _ ω
    (isGreatest_laplaceApproxMassErrorSymbol_highFreqDomain hh ω)

/-- Evaluation `lfaSmoothingFactor (laplaceApproxMassErrorSymbol h) (3 / 4) = 1 / 3` for
`0 < h`. -/
theorem lfaSmoothingFactor_laplaceApproxMassErrorSymbol_three_quarters {h : ℝ} (hh : 0 < h) :
    lfaSmoothingFactor (laplaceApproxMassErrorSymbol h) (3 / 4) = 1 / 3 := by
  rw [lfaSmoothingFactor_laplaceApproxMassErrorSymbol hh]
  norm_num

/-- **Strict uniqueness of the optimal weight $\omega = 3/4$ for $I - \omega A_{fd} M$**:
`lfaSmoothingFactor (laplaceApproxMassErrorSymbol h) ω ≤ 1 / 3 ↔ ω = 3 / 4`. -/
theorem lfaSmoothingFactor_laplaceApproxMassErrorSymbol_le_iff {h : ℝ} (hh : 0 < h) (ω : ℝ) :
    lfaSmoothingFactor (laplaceApproxMassErrorSymbol h) ω ≤ 1 / 3 ↔ ω = 3 / 4 := by
  rw [lfaSmoothingFactor_laplaceApproxMassErrorSymbol hh,
    ← lfaSmoothingFactor_massApproxLaplaceErrorSymbol hh]
  exact lfaSmoothingFactor_massApproxLaplaceErrorSymbol_le_iff hh ω

/-- `IsLeast` characterization of the optimal smoothing factor `1 / 3` for
`laplaceApproxMassErrorSymbol h`. -/
theorem isLeast_lfaSmoothingFactor_laplaceApproxMassErrorSymbol {h : ℝ} (hh : 0 < h) :
    IsLeast (lfaSmoothingFactor (laplaceApproxMassErrorSymbol h) '' Set.univ) (1 / 3) := by
  have hfun : lfaSmoothingFactor (laplaceApproxMassErrorSymbol h) =
      lfaSmoothingFactor (massApproxLaplaceErrorSymbol h) := by
    funext ω
    rw [lfaSmoothingFactor_laplaceApproxMassErrorSymbol hh,
      lfaSmoothingFactor_massApproxLaplaceErrorSymbol hh]
  rw [hfun]
  exact isLeast_lfaSmoothingFactor_massApproxLaplaceErrorSymbol hh

/-- **Optimal LFA smoothing factor `1 / 3` for $I - \omega A_{fd} M$** when `0 < h`. -/
theorem optimalLFASmoothingFactor_laplaceApproxMassErrorSymbol {h : ℝ} (hh : 0 < h) :
    optimalLFASmoothingFactor (laplaceApproxMassErrorSymbol h) Set.univ = 1 / 3 :=
  optimalLFASmoothingFactor_eq_of_isLeast _ _
    (isLeast_lfaSmoothingFactor_laplaceApproxMassErrorSymbol hh)

end MassLaplacianSmoothers

/-! ### 3. Optimal Smoothing Factor and Parameter Analysis for Exact Stiffness-Based BSR -/

section StiffnessBSROptimality

/-- Maximum high-frequency spectral radius of `stiffnessBSRErrorSymbol α β h ω_B` for `α ≠ 0`,
`0 < β`, and `0 < h`. -/
theorem isGreatest_stiffnessBSRErrorSymbol_highFreqDomain
    {α β h : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hh : 0 < h) (ω_B : ℝ) :
    IsGreatest
      ((fun θ ↦ matrixSpectralRadius (stiffnessBSRErrorSymbol α β h ω_B θ)) '' highFreqDomain)
      (max |1 - ω_B| (max |1 - (16 / 9) * (ω_B / α)| |1 - (8 / 9) * (ω_B / α)|)) := by
  have hg := isGreatest_max_const_abs_one_sub_mul_image
    (isLeast_ratio_q1Mass_fdLaplacianInv_highFreqDomain hh.ne')
    (isGreatest_ratio_q1Mass_fdLaplacianInv_highFreqDomain hh.ne') |1 - ω_B| (ω_B / α)
  have himg :
      ((fun θ ↦ matrixSpectralRadius (stiffnessBSRErrorSymbol α β h ω_B θ)) '' highFreqDomain) =
        ((fun θ ↦ max |1 - ω_B|
          |1 - (ω_B / α) * (q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ)|) '' highFreqDomain) :=
    Set.image_congr fun θ hθ ↦ matrixSpectralRadius_stiffnessBSRErrorSymbol hα hβ hh.ne' ω_B
      (fdLaplacianSymbol2D_pos_of_mem_highFreqDomain hh.ne' hθ).ne'
  rw [himg, max_comm |1 - (16 / 9) * (ω_B / α)| |1 - (8 / 9) * (ω_B / α)|,
    show (8 / 9 : ℝ) * (ω_B / α) = (ω_B / α) * (8 / 9) by ring,
    show (16 / 9 : ℝ) * (ω_B / α) = (ω_B / α) * (16 / 9) by ring]
  exact hg

/-- Closed-form LFA smoothing factor of `stiffnessBSRErrorSymbol α β h` for `α ≠ 0`, `0 < β`, and
`0 < h`. -/
theorem lfaSmoothingFactor_stiffnessBSRErrorSymbol
    {α β h : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hh : 0 < h) (ω_B : ℝ) :
    lfaSmoothingFactor (stiffnessBSRErrorSymbol α β h) ω_B =
      max |1 - ω_B| (max |1 - (16 / 9) * (ω_B / α)| |1 - (8 / 9) * (ω_B / α)|) :=
  lfaSmoothingFactor_eq_of_isGreatest _ ω_B
    (isGreatest_stiffnessBSRErrorSymbol_highFreqDomain hα hβ hh ω_B)

/-- Maximum high-frequency spectral radius of `exactStiffnessBSRErrorSymbol β h ω_B` ($\alpha = 1$)
for `0 < β` and `0 < h`. -/
theorem isGreatest_exactStiffnessBSRErrorSymbol_highFreqDomain
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (ω_B : ℝ) :
    IsGreatest
      ((fun θ ↦ matrixSpectralRadius (exactStiffnessBSRErrorSymbol β h ω_B θ)) '' highFreqDomain)
      (max |1 - ω_B| (max |1 - (16 / 9) * ω_B| |1 - (8 / 9) * ω_B|)) := by
  simpa [exactStiffnessBSRErrorSymbol_def] using
    isGreatest_stiffnessBSRErrorSymbol_highFreqDomain one_ne_zero hβ hh ω_B

/-- **Closed-form high-frequency LFA smoothing factor for exact stiffness-based BSR** ($\alpha = 1$)
when `0 < β` and `0 < h`. -/
theorem lfaSmoothingFactor_exactStiffnessBSRErrorSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (ω_B : ℝ) :
    lfaSmoothingFactor (exactStiffnessBSRErrorSymbol β h) ω_B =
      max |1 - ω_B| (max |1 - (16 / 9) * ω_B| |1 - (8 / 9) * ω_B|) :=
  lfaSmoothingFactor_eq_of_isGreatest _ ω_B
    (isGreatest_exactStiffnessBSRErrorSymbol_highFreqDomain hβ hh ω_B)

/-- Evaluation `lfaSmoothingFactor (exactStiffnessBSRErrorSymbol β h) (3 / 4) = 1 / 3`. -/
theorem lfaSmoothingFactor_exactStiffnessBSRErrorSymbol_three_quarters
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    lfaSmoothingFactor (exactStiffnessBSRErrorSymbol β h) (3 / 4) = 1 / 3 := by
  rw [lfaSmoothingFactor_exactStiffnessBSRErrorSymbol hβ hh]
  norm_num

private lemma one_third_le_lfaSmoothingFactor_stiffnessBSRErrorSymbol
    {α β h : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hh : 0 < h) (ω_B : ℝ) :
    1 / 3 ≤ lfaSmoothingFactor (stiffnessBSRErrorSymbol α β h) ω_B := by
  rw [lfaSmoothingFactor_stiffnessBSRErrorSymbol hα hβ hh,
    max_comm |1 - (16 / 9) * (ω_B / α)| |1 - (8 / 9) * (ω_B / α)|]
  exact (two_point_minimax_lower_bound (a := 8 / 9) (b := 16 / 9)
    (by norm_num) (by norm_num) (by norm_num) (ω_B / α)).trans (le_max_right _ _)

/-- **Strict uniqueness of $\omega_B = 3/4$ for exact stiffness-based BSR**:
`lfaSmoothingFactor (exactStiffnessBSRErrorSymbol β h) ω_B ≤ 1 / 3 ↔ ω_B = 3 / 4`. -/
theorem lfaSmoothingFactor_exactStiffnessBSRErrorSymbol_le_iff
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (ω_B : ℝ) :
    lfaSmoothingFactor (exactStiffnessBSRErrorSymbol β h) ω_B ≤ 1 / 3 ↔ ω_B = 3 / 4 := by
  constructor
  · intro hle
    rw [lfaSmoothingFactor_exactStiffnessBSRErrorSymbol hβ hh,
      max_comm |1 - (16 / 9) * ω_B| |1 - (8 / 9) * ω_B|] at hle
    exact (two_point_minimax_le_iff (a := 8 / 9) (b := 16 / 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ω_B).mp
      ((le_max_right _ _).trans hle)
  · rintro rfl
    exact (lfaSmoothingFactor_exactStiffnessBSRErrorSymbol_three_quarters hβ hh).le

/-- `IsLeast` characterization of `1 / 3` for `exactStiffnessBSRErrorSymbol β h`. -/
theorem isLeast_lfaSmoothingFactor_exactStiffnessBSRErrorSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    IsLeast (lfaSmoothingFactor (exactStiffnessBSRErrorSymbol β h) '' Set.univ) (1 / 3) := by
  refine ⟨⟨3 / 4, Set.mem_univ _,
    lfaSmoothingFactor_exactStiffnessBSRErrorSymbol_three_quarters hβ hh⟩, ?_⟩
  rintro _ ⟨ω_B, -, rfl⟩
  rw [show exactStiffnessBSRErrorSymbol β h = stiffnessBSRErrorSymbol 1 β h from rfl]
  exact one_third_le_lfaSmoothingFactor_stiffnessBSRErrorSymbol one_ne_zero hβ hh ω_B

/-- **Optimal LFA smoothing factor $\mu_{\mathrm{opt}, B} = 1/3$ for exact stiffness-based BSR**
when `0 < β` and `0 < h`. -/
theorem optimalLFASmoothingFactor_exactStiffnessBSRErrorSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    optimalLFASmoothingFactor (exactStiffnessBSRErrorSymbol β h) Set.univ = 1 / 3 :=
  optimalLFASmoothingFactor_eq_of_isLeast _ _
    (isLeast_lfaSmoothingFactor_exactStiffnessBSRErrorSymbol hβ hh)

/-- **Joint $(\alpha, \omega_B)$ optimal LFA smoothing factor** over `{p : ℝ × ℝ | 0 < p.1}`:
varying $\alpha > 0$ preserves the optimal smoothing factor `1 / 3`. -/
theorem optimalLFASmoothingFactor_stiffnessBSRErrorSymbol_joint
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    optimalLFASmoothingFactor (fun p : ℝ × ℝ ↦ stiffnessBSRErrorSymbol p.1 β h p.2)
      {p | 0 < p.1} = 1 / 3 := by
  have hpair : ∀ α ω_B : ℝ,
      lfaSmoothingFactor (fun p : ℝ × ℝ ↦ stiffnessBSRErrorSymbol p.1 β h p.2) (α, ω_B) =
        lfaSmoothingFactor (stiffnessBSRErrorSymbol α β h) ω_B := fun α ω_B ↦ by
    rw [lfaSmoothingFactor_def, lfaSmoothingFactor_def]
  refine optimalLFASmoothingFactor_eq_of_isLeast _ _ ⟨?_, ?_⟩
  · refine ⟨(1, 3 / 4), by norm_num, ?_⟩
    rw [hpair, show stiffnessBSRErrorSymbol 1 β h = exactStiffnessBSRErrorSymbol β h from rfl]
    exact lfaSmoothingFactor_exactStiffnessBSRErrorSymbol_three_quarters hβ hh
  · rintro _ ⟨⟨α, ω_B⟩, hα, rfl⟩
    rw [hpair]
    exact one_third_le_lfaSmoothingFactor_stiffnessBSRErrorSymbol
      (Set.mem_ofPred_eq.mp hα).ne' hβ hh ω_B

/-- Exact attainment `lfaSmoothingFactor (stiffnessBSRErrorSymbol α β h) ((3 / 4) * α) = 1 / 3`
for every `α ∈ Set.Icc (8 / 9) (16 / 9)`. -/
theorem lfaSmoothingFactor_stiffnessBSRErrorSymbol_three_quarters_mul
    {α β h : ℝ} (hα : α ∈ Set.Icc (8 / 9) (16 / 9)) (hβ : 0 < β) (hh : 0 < h) :
    lfaSmoothingFactor (stiffnessBSRErrorSymbol α β h) ((3 / 4) * α) = 1 / 3 := by
  have hα_pos : 0 < α := by linarith [hα.1]
  rw [lfaSmoothingFactor_stiffnessBSRErrorSymbol hα_pos.ne' hβ hh,
    mul_div_cancel_right₀ (3 / 4) hα_pos.ne']
  have hmax : max |1 - (16 / 9 : ℝ) * (3 / 4)| |1 - (8 / 9 : ℝ) * (3 / 4)| = 1 / 3 := by norm_num
  rw [hmax, max_eq_right_iff, abs_le]
  exact ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- **Exact optimal-$\alpha$ range for stiffness-based BSR**: for `0 < α`, `0 < β`, and `0 < h`,
`optimalLFASmoothingFactor (stiffnessBSRErrorSymbol α β h) Set.univ = 1 / 3 ↔
α ∈ Set.Icc (8 / 9) (16 / 9)`. -/
theorem optimalLFASmoothingFactor_stiffnessBSRErrorSymbol_eq_one_third_iff
    {α β h : ℝ} (hα : 0 < α) (hβ : 0 < β) (hh : 0 < h) :
    optimalLFASmoothingFactor (stiffnessBSRErrorSymbol α β h) Set.univ = 1 / 3 ↔
      α ∈ Set.Icc (8 / 9) (16 / 9) := by
  constructor
  · intro hopt
    constructor
    · by_contra hlt
      push Not at hlt
      have hden : 0 < 16 + 9 * α := by linarith
      have hgt : 1 / 3 < (16 - 9 * α) / (16 + 9 * α) := by
        rw [div_lt_div_iff₀ (by norm_num) hden]; linarith
      have hle : (16 - 9 * α) / (16 + 9 * α) ≤
          optimalLFASmoothingFactor (stiffnessBSRErrorSymbol α β h) Set.univ := by
        rw [optimalLFASmoothingFactor_def]
        refine le_csInf (Set.univ_nonempty.image _) ?_
        rintro _ ⟨ω_B, -, rfl⟩
        rw [lfaSmoothingFactor_stiffnessBSRErrorSymbol hα.ne' hβ hh]
        set M := max |1 - ω_B| (max |1 - (16 / 9) * (ω_B / α)| |1 - (8 / 9) * (ω_B / α)|)
        have h1 : 1 - ω_B ≤ M := (le_abs_self _).trans (le_max_left _ _)
        have h2 : (16 / 9) * (ω_B / α) - 1 ≤ M := by
          linarith [neg_abs_le (1 - (16 / 9) * (ω_B / α)),
            le_max_left |1 - (16 / 9) * (ω_B / α)| |1 - (8 / 9) * (ω_B / α)|,
            le_max_right |1 - ω_B| (max |1 - (16 / 9) * (ω_B / α)| |1 - (8 / 9) * (ω_B / α)|)]
        have h2' : 16 * ω_B - 9 * α ≤ 9 * α * M := by
          have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 9 * α)
          have hlhs : 9 * α * ((16 / 9) * (ω_B / α) - 1) = 16 * ω_B - 9 * α := by
            field_simp [hα.ne']
          linarith
        rw [div_le_iff₀ hden]; linarith
      linarith
    · by_contra hgt_α
      push Not at hgt_α
      have hden : 0 < 9 * α + 8 := by linarith
      have hgt : 1 / 3 < (9 * α - 8) / (9 * α + 8) := by
        rw [div_lt_div_iff₀ (by norm_num) hden]; linarith
      have hle : (9 * α - 8) / (9 * α + 8) ≤
          optimalLFASmoothingFactor (stiffnessBSRErrorSymbol α β h) Set.univ := by
        rw [optimalLFASmoothingFactor_def]
        refine le_csInf (Set.univ_nonempty.image _) ?_
        rintro _ ⟨ω_B, -, rfl⟩
        rw [lfaSmoothingFactor_stiffnessBSRErrorSymbol hα.ne' hβ hh]
        set M := max |1 - ω_B| (max |1 - (16 / 9) * (ω_B / α)| |1 - (8 / 9) * (ω_B / α)|)
        have h1 : ω_B - 1 ≤ M := by
          linarith [neg_abs_le (1 - ω_B),
            le_max_left |1 - ω_B| (max |1 - (16 / 9) * (ω_B / α)| |1 - (8 / 9) * (ω_B / α)|)]
        have h2 : 1 - (8 / 9) * (ω_B / α) ≤ M :=
          (le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _))
        have h2' : 9 * α - 8 * ω_B ≤ 9 * α * M := by
          have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 9 * α)
          have hlhs : 9 * α * (1 - (8 / 9) * (ω_B / α)) = 9 * α - 8 * ω_B := by
            field_simp [hα.ne']
          linarith
        rw [div_le_iff₀ hden]; linarith
      linarith
  · intro hα_mem
    refine optimalLFASmoothingFactor_eq_of_isLeast _ _ ⟨?_, ?_⟩
    · exact ⟨(3 / 4) * α, Set.mem_univ _,
        lfaSmoothingFactor_stiffnessBSRErrorSymbol_three_quarters_mul hα_mem hβ hh⟩
    · rintro _ ⟨ω_B, -, rfl⟩
      exact one_third_le_lfaSmoothingFactor_stiffnessBSRErrorSymbol hα.ne' hβ hh ω_B

/-- Concrete parameter pair $\alpha = 3/2, \omega_B = 9/8$ achieving the optimal smoothing factor
`1 / 3`. -/
theorem lfaSmoothingFactor_stiffnessBSRErrorSymbol_three_halves_nine_eighths
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    lfaSmoothingFactor (stiffnessBSRErrorSymbol (3 / 2) β h) (9 / 8) = 1 / 3 := by
  have heq : (9 / 8 : ℝ) = (3 / 4) * (3 / 2) := by norm_num
  rw [heq]
  exact lfaSmoothingFactor_stiffnessBSRErrorSymbol_three_quarters_mul
    ⟨by norm_num, by norm_num⟩ hβ hh

end StiffnessBSROptimality

/-! ### 4. Diagonal-Mass Jacobi Braess–Sarazin Relaxation and Optimal-Factor Comparison -/

section JacobiBSRSmoothing

/-- Diagonal-mass $3 \times 3$ Braess–Sarazin block-stencil preconditioner
$\mathcal{K}_D = \begin{pmatrix} 2\beta\,\mathrm{diag}(M) & 0 & -M \\ 0 & \mathrm{diag}(M) & K \\
-M & K & 0 \end{pmatrix}$ on $\mathbf{G}_h$. -/
noncomputable def jacobiBSRPrecondStencilMatrix (β h : ℝ) : Matrix (Fin 3) (Fin 3) Stencil2D :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (2 * β) • diagMassStencil2D h
    | 0, 2 => -q1MassStencil2D h
    | 1, 1 => diagMassStencil2D h
    | 1, 2 => q1StiffnessStencil2D h
    | 2, 0 => -q1MassStencil2D h
    | 2, 1 => q1StiffnessStencil2D h
    | _, _ => 0

/-- Definitional expansion of `jacobiBSRPrecondStencilMatrix`. -/
theorem jacobiBSRPrecondStencilMatrix_def (β h : ℝ) :
    jacobiBSRPrecondStencilMatrix β h =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => (2 * β) • diagMassStencil2D h
        | 0, 2 => -q1MassStencil2D h
        | 1, 1 => diagMassStencil2D h
        | 1, 2 => q1StiffnessStencil2D h
        | 2, 0 => -q1MassStencil2D h
        | 2, 1 => q1StiffnessStencil2D h
        | _, _ => 0 := by rfl

/-- Closed-form $3 \times 3$ LFA symbol $\widetilde{\mathcal{K}}_D(\theta_1, \theta_2)$ of the
diagonal-mass Braess–Sarazin preconditioner $\mathcal{K}_D$. -/
noncomputable def jacobiBSRPrecondSymbol (β h : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  saddleSymbolOfEntries (2 * (β : ℂ) * (diagMassSymbol2D h : ℂ)) (diagMassSymbol2D h : ℂ)
    (q1MassSymbol2D h θ : ℂ) (q1StiffnessSymbol2D θ : ℂ)

/-- Definitional expansion of `jacobiBSRPrecondSymbol`. -/
theorem jacobiBSRPrecondSymbol_def (β h : ℝ) (θ : ℝ × ℝ) :
    jacobiBSRPrecondSymbol β h θ =
      saddleSymbolOfEntries (2 * (β : ℂ) * (diagMassSymbol2D h : ℂ)) (diagMassSymbol2D h : ℂ)
        (q1MassSymbol2D h θ : ℂ) (q1StiffnessSymbol2D θ : ℂ) := by rfl

/-- Block-stencil symbol bridge for `jacobiBSRPrecondStencilMatrix` when `h ≠ 0`. -/
theorem map_stencilSymbol2D_jacobiBSRPrecondStencilMatrix {h : ℝ} (hh : h ≠ 0) (β : ℝ)
    (θ : ℝ × ℝ) :
    (jacobiBSRPrecondStencilMatrix β h).map (fun s ↦ stencilSymbol2D s θ) =
      jacobiBSRPrecondSymbol β h θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiBSRPrecondStencilMatrix_def, jacobiBSRPrecondSymbol_def,
      stencilSymbol2D_smul, stencilSymbol2D_neg, stencilSymbol2D_diagMassStencil2D,
      stencilSymbol2D_q1MassStencil2D, stencilSymbol2D_q1StiffnessStencil2D hh, mul_assoc]

/-- Diagonal-mass Braess–Sarazin relaxation error-propagation symbol
$\widetilde{\mathcal{S}}_D(\omega_D, \boldsymbol{\theta}) =
I - \omega_D \widetilde{\mathcal{K}}_D^{-1}\widetilde{\mathcal{L}}$. -/
noncomputable def jacobiBSRErrorSymbol (β h ω_D : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - (ω_D : ℂ) • ((jacobiBSRPrecondSymbol β h θ)⁻¹ * saddleSymbol β h θ)

/-- Definitional expansion of `jacobiBSRErrorSymbol`. -/
theorem jacobiBSRErrorSymbol_def (β h ω_D : ℝ) (θ : ℝ × ℝ) :
    jacobiBSRErrorSymbol β h ω_D θ =
      1 - (ω_D : ℂ) • ((jacobiBSRPrecondSymbol β h θ)⁻¹ * saddleSymbol β h θ) := by rfl

/-- Exact $3 \times 3$ Jacobi-BSR pencil determinant factorization. -/
theorem det_saddleSymbol_sub_smul_jacobiBSRPrecondSymbol
    (β h : ℝ) (θ : ℝ × ℝ) (μ : ℂ) :
    (saddleSymbol β h θ - μ • jacobiBSRPrecondSymbol β h θ).det =
      (1 - μ) ^ 2 * ((q1MassSymbol2D h θ : ℂ) - μ * (diagMassSymbol2D h : ℂ)) *
        (-2 * (β : ℂ) * (q1StiffnessSymbol2D θ : ℂ) ^ 2 - (q1MassSymbol2D h θ : ℂ) ^ 2) := by
  rw [saddleSymbol_def, jacobiBSRPrecondSymbol_def, saddleSymbolOfEntries_sub_smul,
    det_saddleSymbolOfEntries]
  ring

/-- Closed-form determinant of `jacobiBSRPrecondSymbol β h θ`. -/
theorem det_jacobiBSRPrecondSymbol (β h : ℝ) (θ : ℝ × ℝ) :
    (jacobiBSRPrecondSymbol β h θ).det =
      (diagMassSymbol2D h : ℂ) *
        (-2 * (β : ℂ) * (q1StiffnessSymbol2D θ : ℂ) ^ 2 - (q1MassSymbol2D h θ : ℂ) ^ 2) := by
  rw [jacobiBSRPrecondSymbol_def, det_saddleSymbolOfEntries]; ring

/-- **Universal nonsingularity of `jacobiBSRPrecondSymbol`** for `0 < β`, `0 < h`, and all
frequencies `θ : ℝ × ℝ`. -/
theorem isUnit_jacobiBSRPrecondSymbol {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (θ : ℝ × ℝ) :
    IsUnit (jacobiBSRPrecondSymbol β h θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_jacobiBSRPrecondSymbol]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (diagMassSymbol2D_pos hh.ne').ne')
    (neg_two_beta_stiffness_sq_sub_mass_sq_ne_zero hβ hh.ne' θ)

/-- Exact spectrum `{1, a / a_D}` of `(jacobiBSRPrecondSymbol β h θ)⁻¹ * saddleSymbol β h θ`. -/
theorem spectrum_jacobiBSRPrecondSymbol_inv_mul_saddleSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (θ : ℝ × ℝ) :
    spectrum ℂ ((jacobiBSRPrecondSymbol β h θ)⁻¹ * saddleSymbol β h θ) =
      {(1 : ℂ), ((q1MassSymbol2D h θ / diagMassSymbol2D h : ℝ) : ℂ)} := by
  have hK := isUnit_jacobiBSRPrecondSymbol hβ hh θ
  have had : (diagMassSymbol2D h : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (diagMassSymbol2D_pos hh.ne').ne'
  have hfac3 := neg_two_beta_stiffness_sq_sub_mass_sq_ne_zero hβ hh.ne' θ
  ext μ
  rw [mem_spectrum_inv_mul_iff_det_sub_smul_eq_zero hK,
    det_saddleSymbol_sub_smul_jacobiBSRPrecondSymbol, mul_eq_zero, mul_eq_zero]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hfac3, or_false, sq_eq_zero_iff]
  constructor
  · rintro (h1 | h2)
    · left; linear_combination -h1
    · right
      have hμ : μ * (diagMassSymbol2D h : ℂ) = (q1MassSymbol2D h θ : ℂ) := by
        linear_combination -h2
      rw [(eq_div_iff had).mpr hμ]; push_cast; ring
  · rintro (rfl | rfl)
    · left; ring
    · right; push_cast; field_simp [had]; ring

/-- Exact spectrum `{1 - ω_D, 1 - ω_D * (a / a_D)}` of `jacobiBSRErrorSymbol β h ω_D θ`. -/
theorem spectrum_jacobiBSRErrorSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (ω_D : ℝ) (θ : ℝ × ℝ) :
    spectrum ℂ (jacobiBSRErrorSymbol β h ω_D θ) =
      {((1 - ω_D : ℝ) : ℂ),
        ((1 - ω_D * (q1MassSymbol2D h θ / diagMassSymbol2D h) : ℝ) : ℂ)} := by
  rw [jacobiBSRErrorSymbol_def,
    spectrum_one_sub_smul_pair
      (spectrum_jacobiBSRPrecondSymbol_inv_mul_saddleSymbol hβ hh θ) ω_D]
  congr 1
  · push_cast; ring
  · congr 1; push_cast; ring

/-- **Exact spectral radius of `jacobiBSRErrorSymbol β h ω_D θ`** for `0 < β`, `0 < h`, and all
`θ : ℝ × ℝ`. -/
theorem matrixSpectralRadius_jacobiBSRErrorSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (ω_D : ℝ) (θ : ℝ × ℝ) :
    matrixSpectralRadius (jacobiBSRErrorSymbol β h ω_D θ) =
      max |1 - ω_D| |1 - ω_D * (q1MassSymbol2D h θ / diagMassSymbol2D h)| := by
  rw [matrixSpectralRadius_eq_max_of_spectrum_pair (spectrum_jacobiBSRErrorSymbol hβ hh ω_D θ)]
  simp only [Complex.norm_real, Real.norm_eq_abs]

/-- **High-frequency ratio enclosure $a / a_D \in [1/4, 3/2]$** for `0 < h` and
`θ ∈ highFreqDomain`. -/
theorem ratio_q1Mass_diagMass_mem_Icc {h : ℝ} (hh : 0 < h) {θ : ℝ × ℝ}
    (hθ : θ ∈ highFreqDomain) :
    q1MassSymbol2D h θ / diagMassSymbol2D h ∈ Set.Icc (1 / 4) (3 / 2) := by
  rw [q1MassSymbol2D_div_diagMassSymbol2D hh.ne']
  have himg : (Real.cos θ.1, Real.cos θ.2) ∈
      (fun p : ℝ × ℝ ↦ (Real.cos p.1, Real.cos p.2)) '' highFreqDomain := ⟨θ, hθ, rfl⟩
  rw [cosPair_image_highFreqDomain] at himg
  rcases himg with ⟨⟨hc1_lo, hc1_hi⟩, ⟨hc2_lo, hc2_hi⟩, hsign⟩
  have hfac :
      (1 / 4) * (4 + 2 * Real.cos θ.1 + 2 * Real.cos θ.2 + Real.cos θ.1 * Real.cos θ.2) =
        (1 / 4) * ((2 + Real.cos θ.1) * (2 + Real.cos θ.2)) := by ring
  rw [hfac]
  constructor
  · nlinarith
  · rcases hsign with hc1_np | hc2_np <;> nlinarith

/-- Exact value `(a / a_D)(π, π) = 1 / 4` for `0 < h`. -/
theorem ratio_q1Mass_diagMass_pi_pair {h : ℝ} (hh : 0 < h) :
    q1MassSymbol2D h (Real.pi, Real.pi) / diagMassSymbol2D h = 1 / 4 := by
  rw [q1MassSymbol2D_div_diagMassSymbol2D hh.ne']
  simp only [Real.cos_pi]
  norm_num

/-- Exact value `(a / a_D)(π / 2, 0) = 3 / 2` for `0 < h`. -/
theorem ratio_q1Mass_diagMass_half_pi_zero {h : ℝ} (hh : 0 < h) :
    q1MassSymbol2D h (Real.pi / 2, 0) / diagMassSymbol2D h = 3 / 2 := by
  rw [q1MassSymbol2D_div_diagMassSymbol2D hh.ne']
  simp only [Real.cos_pi_div_two, Real.cos_zero]
  norm_num

/-- **Sharp lower bound `1 / 4` of `a / a_D` on `highFreqDomain`**, attained at `(π, π)`. -/
theorem isLeast_ratio_q1Mass_diagMass_highFreqDomain {h : ℝ} (hh : 0 < h) :
    IsLeast ((fun θ ↦ q1MassSymbol2D h θ / diagMassSymbol2D h) '' highFreqDomain) (1 / 4) := by
  refine ⟨⟨(Real.pi, Real.pi), pi_pair_mem_highFreqDomain, ratio_q1Mass_diagMass_pi_pair hh⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact (ratio_q1Mass_diagMass_mem_Icc hh hθ).1

/-- **Sharp upper bound `3 / 2` of `a / a_D` on `highFreqDomain`**, attained at `(π / 2, 0)`. -/
theorem isGreatest_ratio_q1Mass_diagMass_highFreqDomain {h : ℝ} (hh : 0 < h) :
    IsGreatest ((fun θ ↦ q1MassSymbol2D h θ / diagMassSymbol2D h) '' highFreqDomain) (3 / 2) := by
  refine ⟨⟨(Real.pi / 2, 0), half_pi_zero_mem_highFreqDomain,
    ratio_q1Mass_diagMass_half_pi_zero hh⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact (ratio_q1Mass_diagMass_mem_Icc hh hθ).2

/-- Maximum high-frequency spectral radius of `jacobiBSRErrorSymbol β h ω_D` for `0 < β` and
`0 < h`. -/
theorem isGreatest_jacobiBSRErrorSymbol_highFreqDomain
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (ω_D : ℝ) :
    IsGreatest
      ((fun θ ↦ matrixSpectralRadius (jacobiBSRErrorSymbol β h ω_D θ)) '' highFreqDomain)
      (max |1 - ω_D| (max |1 - (1 / 4) * ω_D| |1 - (3 / 2) * ω_D|)) := by
  have hg := isGreatest_max_const_abs_one_sub_mul_image
    (isLeast_ratio_q1Mass_diagMass_highFreqDomain hh)
    (isGreatest_ratio_q1Mass_diagMass_highFreqDomain hh) |1 - ω_D| ω_D
  have hfun :
      (fun θ ↦ matrixSpectralRadius (jacobiBSRErrorSymbol β h ω_D θ)) =
        fun θ ↦ max |1 - ω_D| |1 - ω_D * (q1MassSymbol2D h θ / diagMassSymbol2D h)| :=
    funext (matrixSpectralRadius_jacobiBSRErrorSymbol hβ hh ω_D)
  rw [hfun, show (1 / 4 : ℝ) * ω_D = ω_D * (1 / 4) by ring,
    show (3 / 2 : ℝ) * ω_D = ω_D * (3 / 2) by ring]
  exact hg

/-- **Closed-form high-frequency LFA smoothing factor for diagonal-mass Jacobi BSR** when `0 < β`
and `0 < h`. -/
theorem lfaSmoothingFactor_jacobiBSRErrorSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (ω_D : ℝ) :
    lfaSmoothingFactor (jacobiBSRErrorSymbol β h) ω_D =
      max |1 - ω_D| (max |1 - (1 / 4) * ω_D| |1 - (3 / 2) * ω_D|) :=
  lfaSmoothingFactor_eq_of_isGreatest _ ω_D
    (isGreatest_jacobiBSRErrorSymbol_highFreqDomain hβ hh ω_D)

/-- Evaluation `lfaSmoothingFactor (jacobiBSRErrorSymbol β h) (8 / 7) = 5 / 7`. -/
theorem lfaSmoothingFactor_jacobiBSRErrorSymbol_eight_sevenths
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    lfaSmoothingFactor (jacobiBSRErrorSymbol β h) (8 / 7) = 5 / 7 := by
  rw [lfaSmoothingFactor_jacobiBSRErrorSymbol hβ hh]
  norm_num

/-- **Strict uniqueness of $\omega_D = 8/7$ for diagonal-mass Jacobi BSR**:
`lfaSmoothingFactor (jacobiBSRErrorSymbol β h) ω_D ≤ 5 / 7 ↔ ω_D = 8 / 7`. -/
theorem lfaSmoothingFactor_jacobiBSRErrorSymbol_le_iff
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (ω_D : ℝ) :
    lfaSmoothingFactor (jacobiBSRErrorSymbol β h) ω_D ≤ 5 / 7 ↔ ω_D = 8 / 7 := by
  constructor
  · intro hle
    rw [lfaSmoothingFactor_jacobiBSRErrorSymbol hβ hh] at hle
    exact (two_point_minimax_le_iff (a := 1 / 4) (b := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ω_D).mp
      ((le_max_right _ _).trans hle)
  · rintro rfl
    exact (lfaSmoothingFactor_jacobiBSRErrorSymbol_eight_sevenths hβ hh).le

/-- `IsLeast` characterization of `5 / 7` for `jacobiBSRErrorSymbol β h`. -/
theorem isLeast_lfaSmoothingFactor_jacobiBSRErrorSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    IsLeast (lfaSmoothingFactor (jacobiBSRErrorSymbol β h) '' Set.univ) (5 / 7) := by
  refine ⟨⟨8 / 7, Set.mem_univ _,
    lfaSmoothingFactor_jacobiBSRErrorSymbol_eight_sevenths hβ hh⟩, ?_⟩
  rintro _ ⟨ω_D, -, rfl⟩
  rw [lfaSmoothingFactor_jacobiBSRErrorSymbol hβ hh]
  exact (two_point_minimax_lower_bound (a := 1 / 4) (b := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) ω_D).trans (le_max_right _ _)

/-- **Optimal LFA smoothing factor $\mu_{\mathrm{opt}, D} = 5/7$ for diagonal-mass Jacobi BSR**
when `0 < β` and `0 < h`. -/
theorem optimalLFASmoothingFactor_jacobiBSRErrorSymbol
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    optimalLFASmoothingFactor (jacobiBSRErrorSymbol β h) Set.univ = 5 / 7 :=
  optimalLFASmoothingFactor_eq_of_isLeast _ _
    (isLeast_lfaSmoothingFactor_jacobiBSRErrorSymbol hβ hh)

/-- **Strict convergence superiority of stiffness-based BSR over diagonal-mass Jacobi BSR**:
$\mu_{\mathrm{opt}, B} = 1/3 < 5/7 = \mu_{\mathrm{opt}, D}$. -/
theorem optimalLFASmoothingFactor_exactStiffnessBSR_lt_jacobiBSR
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    optimalLFASmoothingFactor (exactStiffnessBSRErrorSymbol β h) Set.univ <
      optimalLFASmoothingFactor (jacobiBSRErrorSymbol β h) Set.univ := by
  rw [optimalLFASmoothingFactor_exactStiffnessBSRErrorSymbol hβ hh,
    optimalLFASmoothingFactor_jacobiBSRErrorSymbol hβ hh]
  norm_num

end JacobiBSRSmoothing

end Papers.arxiv_2111_15088
