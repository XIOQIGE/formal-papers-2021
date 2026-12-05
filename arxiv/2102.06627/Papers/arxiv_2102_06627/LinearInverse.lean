/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keyi Wu, Peng Chen, Omar Ghattas, "An
   efficient method for goal-oriented linear Bayesian optimal experimental design: Application
   to optimal sensor placement", arXiv:2102.06627, https://arxiv.org/abs/2102.06627. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDetLoewner
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Linear Bayesian Inverse Problems, EIG, and Sensor Design Matrices

This module formalizes Section 2 of Wu, Chen, and Ghattas (`arXiv:2102.06627v2`):

1. **Linear Bayesian inverse problem (Section 2.1)**: data-misfit Hessian
   $\mathbf{H}_m = \mathbf{F}^T \mathbf{\Gamma}_{\mathrm{n}}^{-1} \mathbf{F}$ (and weighted
   inner-product adjoint $\mathbf{F}^* = \mathbf{M}^{-1}\mathbf{F}^T\mathbf{M}_y$), posterior
   covariance
   $\mathbf{\Gamma}_{\mathrm{post}} = (\mathbf{H}_m + \mathbf{\Gamma}_{\mathrm{pr}}^{-1})^{-1}$,
   posterior mean $\mathbf{m}_{\mathrm{post}}$, and the Bayesian completing-the-square identity for
   the Gaussian negative log-posterior.
2. **Expected information gain (Equations (2.7)–(2.9))**:
   multivariate Gaussian KL divergence and the closed-form EIG identity
   $\Psi = \frac{1}{2} \log \det (\mathbf{I}_m + \mathbf{\Gamma}_{\mathrm{pr}}^{1/2}
   \mathbf{H}_m \mathbf{\Gamma}_{\mathrm{pr}}^{1/2})$.
3. **Boolean sensor placement matrices (Section 2.2.2, Equations (2.10)–(2.13))**:
   characterization of binary row-selection design
   matrices $W \in \{0, 1\}^{r \times d}$ via injective maps `Fin r ↪ Fin d`, row orthonormality
   $W W^T = \mathbf{I}_r$, projection contraction $W^T W \le \mathbf{I}_d$, diagonal noise
   covariance inversion
   $(W \mathbf{\Gamma}_{\mathrm{n}}^d W^T)^{-1} =
   W (\mathbf{\Gamma}_{\mathrm{n}}^d)^{-1} W^T$,
   and the lower eigenvalue bound
   $\sigma_{\min}^2 \mathbf{I}_r \le W \mathbf{\Gamma}_{\mathrm{n}}^d W^T$.

## Main declarations

- `dataMisfitHessian`, `weightedAdjoint`, `priorPrecondHessian`, `posteriorPrecision`,
  `posteriorCov`, `posteriorMean`, `bayes_quadratic_completing_square`.
- `gaussianKL`, `expectedInformationGain`,
  `expectedInformationGain_eq_half_neg_log_det_cov`, `expectedInformationGain_nonneg`.
- `IsSensorDesignMatrix`, `designMatrixOfEmb`, `isSensorDesignMatrix_iff_exists_emb`,
  `IsSensorDesignMatrix.mul_transpose_self`, `IsSensorDesignMatrix.transpose_mul_self_le_one`,
  `IsSensorDesignMatrix.sensorNoiseCov_inv_eq`,
  `IsSensorDesignMatrix.smul_one_le_sensorNoiseCov`.

## Source correspondence

`paper.tex` (`arXiv:2102.06627v2`, Section 2, lines 98–193):
- Equation (2.1) and lines 116–144: `dataMisfitHessian`, `posteriorCov`, `posteriorMean`,
  `bayes_quadratic_completing_square`.
- Equations (2.7)–(2.9): `gaussianKL`,
  `expectedInformationGain`, `expectedInformationGain_eq_half_neg_log_det_cov`.
- Equations (2.10)–(2.13): `IsSensorDesignMatrix`,
  `isSensorDesignMatrix_iff_exists_emb`, `IsSensorDesignMatrix.sensorNoiseCov_inv_eq`,
  `IsSensorDesignMatrix.smul_one_le_sensorNoiseCov`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2102_06627

/-! ### 1. Linear Bayesian Inverse Problem -/

section LinearInverseProblem

/-- The data-misfit Hessian
$\mathbf{H}_m = \mathbf{F}^T \mathbf{\Gamma}_{\mathrm{n}}^{-1} \mathbf{F}$
in the Euclidean inner product (Section 2.1, Equation (2.6)). -/
@[expose] def dataMisfitHessian {dm dy : Type*} [Fintype dy]
    (F : Matrix dy dm ℝ) (ΓnInv : Matrix dy dy ℝ) : Matrix dm dm ℝ :=
  Fᵀ * ΓnInv * F

/-- Unfolding lemma for `dataMisfitHessian`. -/
lemma dataMisfitHessian_def {dm dy : Type*} [Fintype dy]
    (F : Matrix dy dm ℝ) (ΓnInv : Matrix dy dy ℝ) :
    dataMisfitHessian F ΓnInv = Fᵀ * ΓnInv * F :=
  rfl

/-- Weighted inner-product adjoint $\mathbf{F}^* = \mathbf{M}^{-1} \mathbf{F}^T \mathbf{M}_y$
for finite-element mass matrices $\mathbf{M}$ and $\mathbf{M}_y$. -/
@[expose] def weightedAdjoint {dm dy : Type*} [Fintype dm] [Fintype dy]
    (MInv : Matrix dm dm ℝ) (F : Matrix dy dm ℝ) (My : Matrix dy dy ℝ) :
    Matrix dm dy ℝ :=
  MInv * Fᵀ * My

/-- The prior-preconditioned data-misfit Hessian
$\widetilde{\mathbf{H}}_m = \mathbf{\Gamma}_{\mathrm{pr}}^{1/2} \mathbf{H}_m
\mathbf{\Gamma}_{\mathrm{pr}}^{1/2}$ (`\label{eq:EIGdiscrete}`). -/
@[expose] def priorPrecondHessian {dm : Type*} [Fintype dm]
    (ΓprSqrt Hm : Matrix dm dm ℝ) : Matrix dm dm ℝ :=
  ΓprSqrt * Hm * ΓprSqrt

/-- Unfolding lemma for `priorPrecondHessian`. -/
lemma priorPrecondHessian_def {dm : Type*} [Fintype dm]
    (ΓprSqrt Hm : Matrix dm dm ℝ) :
    priorPrecondHessian ΓprSqrt Hm = ΓprSqrt * Hm * ΓprSqrt :=
  rfl

/-- Posterior precision matrix
$\mathbf{\Gamma}_{\mathrm{post}}^{-1} = \mathbf{H}_m + \mathbf{\Gamma}_{\mathrm{pr}}^{-1}$. -/
@[expose] def posteriorPrecision {dm dy : Type*} [Fintype dy]
    (ΓprInv : Matrix dm dm ℝ) (F : Matrix dy dm ℝ) (ΓnInv : Matrix dy dy ℝ) :
    Matrix dm dm ℝ :=
  dataMisfitHessian F ΓnInv + ΓprInv

/-- Unfolding lemma for `posteriorPrecision`. -/
lemma posteriorPrecision_def {dm dy : Type*} [Fintype dy]
    (ΓprInv : Matrix dm dm ℝ) (F : Matrix dy dm ℝ) (ΓnInv : Matrix dy dy ℝ) :
    posteriorPrecision ΓprInv F ΓnInv = dataMisfitHessian F ΓnInv + ΓprInv :=
  rfl

/-- Posterior covariance matrix
$\mathbf{\Gamma}_{\mathrm{post}} = (\mathbf{H}_m + \mathbf{\Gamma}_{\mathrm{pr}}^{-1})^{-1}$. -/
@[expose] noncomputable def posteriorCov {dm dy : Type*} [Fintype dm] [DecidableEq dm] [Fintype dy]
    (ΓprInv : Matrix dm dm ℝ) (F : Matrix dy dm ℝ) (ΓnInv : Matrix dy dy ℝ) :
    Matrix dm dm ℝ :=
  (posteriorPrecision ΓprInv F ΓnInv)⁻¹

/-- Unfolding lemma for `posteriorCov`. -/
lemma posteriorCov_def {dm dy : Type*} [Fintype dm] [DecidableEq dm] [Fintype dy]
    (ΓprInv : Matrix dm dm ℝ) (F : Matrix dy dm ℝ) (ΓnInv : Matrix dy dy ℝ) :
    posteriorCov ΓprInv F ΓnInv = (posteriorPrecision ΓprInv F ΓnInv)⁻¹ :=
  rfl

/-- Posterior mean
$\mathbf{m}_{\mathrm{post}} = \mathbf{\Gamma}_{\mathrm{post}}(\mathbf{F}^T
\mathbf{\Gamma}_{\mathrm{n}}^{-1} \mathbf{y} + \mathbf{\Gamma}_{\mathrm{pr}}^{-1}
\mathbf{m}_{\mathrm{pr}})$. -/
@[expose] def posteriorMean {dm dy : Type*} [Fintype dm] [Fintype dy]
    (Γpost : Matrix dm dm ℝ) (F : Matrix dy dm ℝ) (ΓnInv : Matrix dy dy ℝ)
    (ΓprInv : Matrix dm dm ℝ) (mpr : dm → ℝ) (y : dy → ℝ) : dm → ℝ :=
  Γpost.mulVec (Fᵀ.mulVec (ΓnInv.mulVec y) + ΓprInv.mulVec mpr)

/-- Negative log-prior quadratic form
$\frac{1}{2}(\mathbf{m} - \mathbf{m}_{\mathrm{pr}})^T \mathbf{\Gamma}_{\mathrm{pr}}^{-1}
(\mathbf{m} - \mathbf{m}_{\mathrm{pr}})$. -/
@[expose] noncomputable def negLogPriorQuad {dm : Type*} [Fintype dm]
    (ΓprInv : Matrix dm dm ℝ) (mpr m : dm → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (m - mpr) (ΓprInv.mulVec (m - mpr))

/-- Data-misfit likelihood potential
$\Phi(\mathbf{m}, \mathbf{y}) = \frac{1}{2}(\mathbf{F}\mathbf{m} - \mathbf{y})^T
\mathbf{\Gamma}_{\mathrm{n}}^{-1} (\mathbf{F}\mathbf{m} - \mathbf{y})$
(Section 2.1, Equation (2.5)). -/
@[expose] noncomputable def likelihoodPotential {dm dy : Type*} [Fintype dm] [Fintype dy]
    (F : Matrix dy dm ℝ) (ΓnInv : Matrix dy dy ℝ) (m : dm → ℝ) (y : dy → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (F.mulVec m - y) (ΓnInv.mulVec (F.mulVec m - y))

/-- Negative log-posterior quadratic form
$\frac{1}{2}(\mathbf{m} - \mathbf{m}_{\mathrm{post}})^T \mathbf{\Gamma}_{\mathrm{post}}^{-1}
(\mathbf{m} - \mathbf{m}_{\mathrm{post}})$. -/
@[expose] noncomputable def negLogPosteriorQuad {dm : Type*} [Fintype dm]
    (ΓpostInv : Matrix dm dm ℝ) (mpost m : dm → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (m - mpost) (ΓpostInv.mulVec (m - mpost))

private lemma dotProduct_mulVec_left {dm dy : Type*} [Fintype dm] [Fintype dy]
    (F : Matrix dy dm ℝ) (m : dm → ℝ) (z : dy → ℝ) :
    dotProduct (F.mulVec m) z = dotProduct m (Fᵀ.mulVec z) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Weighted adjoint property:
$\langle \mathbf{F}\mathbf{m}, \mathbf{y} \rangle_{\mathbf{M}_y} =
\langle \mathbf{m}, \mathbf{F}^* \mathbf{y} \rangle_{\mathbf{M}}$
when $\mathbf{M} \mathbf{M}^{-1} = \mathbf{I}$. -/
theorem dotProduct_weightedAdjoint {dm dy : Type*} [Fintype dm] [DecidableEq dm] [Fintype dy]
    (M MInv : Matrix dm dm ℝ) (F : Matrix dy dm ℝ)
    (My : Matrix dy dy ℝ) (hMM : M * MInv = 1) (m : dm → ℝ) (y : dy → ℝ) :
    dotProduct (F.mulVec m) (My.mulVec y) =
      dotProduct m (M.mulVec ((weightedAdjoint MInv F My).mulVec y)) := by
  have h1 : dotProduct (F.mulVec m) (My.mulVec y) = dotProduct m (Fᵀ.mulVec (My.mulVec y)) :=
    dotProduct_mulVec_left F m (My.mulVec y)
  have h2 : M.mulVec ((weightedAdjoint MInv F My).mulVec y) = Fᵀ.mulVec (My.mulVec y) := by
    have hmat : M * (MInv * Fᵀ * My) = Fᵀ * My := by
      calc M * (MInv * Fᵀ * My) = (M * MInv) * (Fᵀ * My) := by simp only [Matrix.mul_assoc]
        _ = (1 : Matrix dm dm ℝ) * (Fᵀ * My) := by rw [hMM]
        _ = Fᵀ * My := Matrix.one_mul _
    simp only [weightedAdjoint, Matrix.mulVec_mulVec, hmat]
  rw [h1, h2]

/-- The data-misfit Hessian
$\mathbf{H}_m = \mathbf{F}^T \mathbf{\Gamma}_{\mathrm{n}}^{-1} \mathbf{F}$
is positive semidefinite whenever $\mathbf{\Gamma}_{\mathrm{n}}^{-1}$ is positive semidefinite. -/
theorem dataMisfitHessian_posSemidef {dm dy : Type*} [Finite dm] [Fintype dy]
    (F : Matrix dy dm ℝ) {ΓnInv : Matrix dy dy ℝ} (hΓn : ΓnInv.PosSemidef) :
    (dataMisfitHessian F ΓnInv).PosSemidef := by
  rw [dataMisfitHessian_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓn.conjTranspose_mul_mul_same F

/-- The posterior precision matrix
$\mathbf{\Gamma}_{\mathrm{post}}^{-1} = \mathbf{H}_m + \mathbf{\Gamma}_{\mathrm{pr}}^{-1}$
is positive definite whenever $\mathbf{\Gamma}_{\mathrm{pr}}^{-1}$ is positive definite and
$\mathbf{\Gamma}_{\mathrm{n}}^{-1}$ is positive semidefinite. -/
theorem posteriorPrecision_posDef {dm dy : Type*} [Finite dm] [Fintype dy]
    {ΓprInv : Matrix dm dm ℝ} (hΓpr : ΓprInv.PosDef)
    (F : Matrix dy dm ℝ) {ΓnInv : Matrix dy dy ℝ} (hΓn : ΓnInv.PosSemidef) :
    (posteriorPrecision ΓprInv F ΓnInv).PosDef := by
  rw [posteriorPrecision_def, add_comm]
  exact hΓpr.add_posSemidef (dataMisfitHessian_posSemidef F hΓn)

/-- The posterior covariance matrix
$\mathbf{\Gamma}_{\mathrm{post}} = (\mathbf{H}_m + \mathbf{\Gamma}_{\mathrm{pr}}^{-1})^{-1}$
is positive definite whenever $\mathbf{\Gamma}_{\mathrm{pr}}^{-1}$ is positive definite and
$\mathbf{\Gamma}_{\mathrm{n}}^{-1}$ is positive semidefinite. -/
theorem posteriorCov_posDef {dm dy : Type*} [Fintype dm] [DecidableEq dm] [Fintype dy]
    {ΓprInv : Matrix dm dm ℝ} (hΓpr : ΓprInv.PosDef)
    (F : Matrix dy dm ℝ) {ΓnInv : Matrix dy dy ℝ} (hΓn : ΓnInv.PosSemidef) :
    (posteriorCov ΓprInv F ΓnInv).PosDef := by
  rw [posteriorCov_def]
  exact (posteriorPrecision_posDef hΓpr F hΓn).inv

private lemma symm_quad_sub {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (u v : ι → ℝ) :
    dotProduct (u - v) (A.mulVec (u - v)) =
      dotProduct u (A.mulVec u) - 2 * dotProduct u (A.mulVec v) + dotProduct v (A.mulVec v) := by
  have hsym : dotProduct v (A.mulVec u) = dotProduct u (A.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hsym]
  ring

/-- **Bayesian Gaussian completing-the-square identity**: for symmetric precision matrices
$\mathbf{\Gamma}_{\mathrm{pr}}^{-1}$ and $\mathbf{\Gamma}_{\mathrm{n}}^{-1}$ with invertible
posterior precision
$\mathbf{\Gamma}_{\mathrm{post}}^{-1} = \mathbf{F}^T \mathbf{\Gamma}_{\mathrm{n}}^{-1}
\mathbf{F} + \mathbf{\Gamma}_{\mathrm{pr}}^{-1}$,
the sum of the likelihood potential $\Phi(\mathbf{m}, \mathbf{y})$ and negative log-prior quadratic
form equals the negative log-posterior quadratic form centered at $\mathbf{m}_{\mathrm{post}}$
plus a $\mathbf{m}$-independent data term. -/
theorem bayes_quadratic_completing_square {dm dy : Type*} [Fintype dm] [DecidableEq dm]
    [Fintype dy] {ΓprInv : Matrix dm dm ℝ} (hΓpr : ΓprInv.IsSymm)
    (F : Matrix dy dm ℝ) {ΓnInv : Matrix dy dy ℝ} (hΓn : ΓnInv.IsSymm)
    (hpost : IsUnit (posteriorPrecision ΓprInv F ΓnInv).det)
    (mpr m : dm → ℝ) (y : dy → ℝ) :
    let Γpost := posteriorCov ΓprInv F ΓnInv
    let mpost := posteriorMean Γpost F ΓnInv ΓprInv mpr y
    likelihoodPotential F ΓnInv m y + negLogPriorQuad ΓprInv mpr m =
      negLogPosteriorQuad (posteriorPrecision ΓprInv F ΓnInv) mpost m +
        (1 / 2 : ℝ) * (dotProduct y (ΓnInv.mulVec y) +
          dotProduct mpr (ΓprInv.mulVec mpr) -
          dotProduct mpost ((posteriorPrecision ΓprInv F ΓnInv).mulVec mpost)) := by
  intro Γpost mpost
  let Ppost := posteriorPrecision ΓprInv F ΓnInv
  have hPpost_symm : Ppost.IsSymm := by
    have h1 : (dataMisfitHessian F ΓnInv).IsSymm := by
      ext i j
      simp only [dataMisfitHessian_def, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hΓn.apply]
      ring
    exact h1.add hΓpr
  have hmul : Ppost.mulVec mpost = Fᵀ.mulVec (ΓnInv.mulVec y) + ΓprInv.mulVec mpr := by
    change Ppost.mulVec (Ppost⁻¹.mulVec (Fᵀ.mulVec (ΓnInv.mulVec y) + ΓprInv.mulVec mpr)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ppost hpost, Matrix.one_mulVec]
  have hFquad : dotProduct (F.mulVec m) (ΓnInv.mulVec (F.mulVec m)) =
      dotProduct m ((dataMisfitHessian F ΓnInv).mulVec m) := by
    rw [dotProduct_mulVec_left, dataMisfitHessian_def, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  have hFy : dotProduct (F.mulVec m) (ΓnInv.mulVec y) =
      dotProduct m (Fᵀ.mulVec (ΓnInv.mulVec y)) :=
    dotProduct_mulVec_left F m (ΓnInv.mulVec y)
  have hPquad : dotProduct m (Ppost.mulVec m) =
      dotProduct m ((dataMisfitHessian F ΓnInv).mulVec m) + dotProduct m (ΓprInv.mulVec m) := by
    simp only [Ppost, posteriorPrecision_def, Matrix.add_mulVec, dotProduct_add]
  have hPmpost : dotProduct m (Ppost.mulVec mpost) =
      dotProduct m (Fᵀ.mulVec (ΓnInv.mulVec y)) + dotProduct m (ΓprInv.mulVec mpr) := by
    rw [hmul, dotProduct_add]
  simp only [likelihoodPotential, negLogPriorQuad, negLogPosteriorQuad]
  rw [symm_quad_sub ΓnInv hΓn (F.mulVec m) y,
    symm_quad_sub ΓprInv hΓpr m mpr,
    symm_quad_sub Ppost hPpost_symm m mpost,
    hFquad, hFy, hPquad, hPmpost]
  ring

end LinearInverseProblem

/-! ### 2. Gaussian KL Divergence and Expected Information Gain -/

section GaussianEIG

/-- Closed-form Kullback–Leibler divergence
$D_{\mathrm{KL}}(\mathcal{N}(\mu_1, S_1) \| \mathcal{N}(\mu_0, S_0))$
between two $d_m$-dimensional Gaussian distributions (`\label{eq:KL}`). -/
@[expose] noncomputable def gaussianKL {dm : Type*} [Fintype dm] [DecidableEq dm]
    (μ₁ : dm → ℝ) (S₁ : Matrix dm dm ℝ) (μ₀ : dm → ℝ) (S₀ : Matrix dm dm ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((S₀⁻¹ * S₁).trace - (Fintype.card dm : ℝ) +
      dotProduct (μ₁ - μ₀) (S₀⁻¹.mulVec (μ₁ - μ₀)) -
      Real.log (S₀⁻¹ * S₁).det)

/-- Closed-form expected information gain
$\Psi = \frac{1}{2} \log \det (\mathbf{I}_m + \mathbf{\Gamma}_{\mathrm{pr}}^{1/2}
\mathbf{H}_m \mathbf{\Gamma}_{\mathrm{pr}}^{1/2})$
for a linear Bayesian inverse problem (`\label{eq:EIGdiscrete}`). -/
@[expose] noncomputable def expectedInformationGain {dm : Type*} [Fintype dm] [DecidableEq dm]
    (ΓprSqrt Hm : Matrix dm dm ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + priorPrecondHessian ΓprSqrt Hm).det

/-- Unfolding lemma for `expectedInformationGain`. -/
lemma expectedInformationGain_def {dm : Type*} [Fintype dm] [DecidableEq dm]
    (ΓprSqrt Hm : Matrix dm dm ℝ) :
    expectedInformationGain ΓprSqrt Hm =
      (1 / 2 : ℝ) * Real.log (1 + priorPrecondHessian ΓprSqrt Hm).det :=
  rfl

/-- **EIG closed-form identity (`\label{eq:EIGdiscrete}`)**: when the prior covariance factors as
$\mathbf{\Gamma}_{\mathrm{pr}} = \mathbf{\Gamma}_{\mathrm{pr}}^{1/2}
\mathbf{\Gamma}_{\mathrm{pr}}^{1/2}$ with $\mathbf{\Gamma}_{\mathrm{pr}} > 0$ and
$\mathbf{\Gamma}_{\mathrm{post}} = (\mathbf{H}_m + \mathbf{\Gamma}_{\mathrm{pr}}^{-1})^{-1}$,
$-\frac{1}{2}\log\det(\mathbf{\Gamma}_{\mathrm{pr}}^{-1}\mathbf{\Gamma}_{\mathrm{post}}) =
\frac{1}{2}\log\det(\mathbf{I}_m + \mathbf{\Gamma}_{\mathrm{pr}}^{1/2} \mathbf{H}_m
\mathbf{\Gamma}_{\mathrm{pr}}^{1/2})$. -/
theorem expectedInformationGain_eq_half_neg_log_det_cov {dm : Type*} [Fintype dm] [DecidableEq dm]
    {Γpr ΓprSqrt Hm : Matrix dm dm ℝ}
    (hΓpr : Γpr.PosDef) (hsqrt : ΓprSqrt * ΓprSqrt = Γpr)
    (hHm : Hm.PosSemidef) :
    let Γpost := (Hm + Γpr⁻¹)⁻¹;
    -(1 / 2 : ℝ) * Real.log (Γpr⁻¹ * Γpost).det = expectedInformationGain ΓprSqrt Hm := by
  intro Γpost
  have hPpost : (Hm + Γpr⁻¹).PosDef := by
    rw [add_comm]
    exact hΓpr.inv.add_posSemidef hHm
  have hΓpr_unit : IsUnit Γpr.det := hΓpr.det_pos.ne'.isUnit
  have hPpost_unit : IsUnit (Hm + Γpr⁻¹).det := hPpost.det_pos.ne'.isUnit
  have hΓprSqrt_unit : IsUnit ΓprSqrt.det := by
    have hdet : ΓprSqrt.det * ΓprSqrt.det = Γpr.det := by rw [← Matrix.det_mul, hsqrt]
    exact isUnit_of_mul_isUnit_left (by rw [hdet]; exact hΓpr_unit)
  have hprod_id :
      ΓprSqrt * (Hm + Γpr⁻¹) * ΓprSqrt = 1 + priorPrecondHessian ΓprSqrt Hm := by
    have hmid : ΓprSqrt * Γpr⁻¹ * ΓprSqrt = 1 := by
      calc ΓprSqrt * Γpr⁻¹ * ΓprSqrt
          = ΓprSqrt * (Γpr⁻¹ * (ΓprSqrt * 1)) := by simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = ΓprSqrt * (Γpr⁻¹ * (ΓprSqrt * (ΓprSqrt * ΓprSqrt⁻¹))) := by
              rw [Matrix.mul_nonsing_inv ΓprSqrt hΓprSqrt_unit]
        _ = ΓprSqrt * ((Γpr⁻¹ * (ΓprSqrt * ΓprSqrt)) * ΓprSqrt⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = ΓprSqrt * ((Γpr⁻¹ * Γpr) * ΓprSqrt⁻¹) := by rw [hsqrt]
        _ = ΓprSqrt * (1 * ΓprSqrt⁻¹) := by rw [Matrix.nonsing_inv_mul Γpr hΓpr_unit]
        _ = 1 := by rw [Matrix.one_mul, Matrix.mul_nonsing_inv ΓprSqrt hΓprSqrt_unit]
    calc ΓprSqrt * (Hm + Γpr⁻¹) * ΓprSqrt
        = ΓprSqrt * Hm * ΓprSqrt + ΓprSqrt * Γpr⁻¹ * ΓprSqrt := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = 1 + priorPrecondHessian ΓprSqrt Hm := by
            rw [hmid, add_comm, priorPrecondHessian_def]
  have hdet_rel :
      (Γpr⁻¹ * Γpost).det * (1 + priorPrecondHessian ΓprSqrt Hm).det = 1 := by
    calc (Γpr⁻¹ * Γpost).det * (1 + priorPrecondHessian ΓprSqrt Hm).det
        = (Γpr⁻¹ * Γpost).det * (ΓprSqrt * (Hm + Γpr⁻¹) * ΓprSqrt).det := by rw [hprod_id]
      _ = Γpr⁻¹.det * Γpost.det * (ΓprSqrt.det * (Hm + Γpr⁻¹).det * ΓprSqrt.det) := by
            simp only [Matrix.det_mul]
      _ = (Γpr⁻¹.det * (ΓprSqrt.det * ΓprSqrt.det)) * (Γpost.det * (Hm + Γpr⁻¹).det) := by ring
      _ = (Γpr⁻¹ * Γpr).det * (Γpost * (Hm + Γpr⁻¹)).det := by
            rw [← Matrix.det_mul, hsqrt, ← Matrix.det_mul, ← Matrix.det_mul]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul Γpr hΓpr_unit,
              Matrix.nonsing_inv_mul (Hm + Γpr⁻¹) hPpost_unit, Matrix.det_one, one_mul]
  have hdet_pos : 0 < (Γpr⁻¹ * Γpost).det := by
    rw [Matrix.det_mul]
    exact mul_pos hΓpr.inv.det_pos hPpost.inv.det_pos
  have hdet1_pos : 0 < (1 + priorPrecondHessian ΓprSqrt Hm).det := by
    rw [eq_inv_of_mul_eq_one_right hdet_rel]
    exact inv_pos.mpr hdet_pos
  have hlog : Real.log (Γpr⁻¹ * Γpost).det +
      Real.log (1 + priorPrecondHessian ΓprSqrt Hm).det = 0 := by
    rw [← Real.log_mul hdet_pos.ne' hdet1_pos.ne', hdet_rel, Real.log_one]
  rw [expectedInformationGain_def]
  linarith

/-- Nonnegativity of the expected information gain for a symmetric prior square root and
positive-semidefinite data-misfit Hessian. -/
theorem expectedInformationGain_nonneg {dm : Type*} [Fintype dm] [DecidableEq dm]
    {ΓprSqrt Hm : Matrix dm dm ℝ} (hsqrt : ΓprSqrt.IsSymm) (hHm : Hm.PosSemidef) :
    0 ≤ expectedInformationGain ΓprSqrt Hm := by
  have hpre : (priorPrecondHessian ΓprSqrt Hm).PosSemidef := by
    rw [priorPrecondHessian_def]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hsqrt.eq] using
      hHm.conjTranspose_mul_mul_same ΓprSqrt
  rw [expectedInformationGain_def]
  exact mul_nonneg (by norm_num) hpre.log_det_one_add_nonneg

end GaussianEIG

/-! ### 3. Boolean Sensor Placement Design Matrices -/

section SensorDesign

/-- A Boolean sensor placement design matrix
$W \in \mathcal{W} \subset \mathbb{R}^{r \times d}$ (`sec:sensor`, `\label{eq:W}`):
every entry is $0$ or $1$, each of the $r$ rows selects exactly one candidate sensor
($\sum_{j=1}^d W_{ij} = 1$), and each of the $d$ candidate locations is selected at most once
($\sum_{i=1}^r W_{ij} \in \{0, 1\}$). -/
@[expose] def IsSensorDesignMatrix {r d : ℕ} (W : Matrix (Fin r) (Fin d) ℝ) : Prop :=
  (∀ i j, W i j = 0 ∨ W i j = 1) ∧
    (∀ i, ∑ j : Fin d, W i j = 1) ∧
    (∀ j, ∑ i : Fin r, W i j = 0 ∨ ∑ i : Fin r, W i j = 1)

/-- The Boolean design matrix $W \in \mathbb{R}^{r \times d}$ associated with an injective
sensor-index selection `f : Fin r ↪ Fin d`. -/
@[expose] def designMatrixOfEmb {r d : ℕ} (f : Fin r ↪ Fin d) : Matrix (Fin r) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if f i = j then 1 else 0

@[simp]
lemma designMatrixOfEmb_apply {r d : ℕ} (f : Fin r ↪ Fin d) (i : Fin r) (j : Fin d) :
    designMatrixOfEmb f i j = if f i = j then 1 else 0 :=
  rfl

/-- Every injective sensor selection `f : Fin r ↪ Fin d` defines a valid Boolean sensor
design matrix. -/
theorem isSensorDesignMatrix_designMatrixOfEmb {r d : ℕ} (f : Fin r ↪ Fin d) :
    IsSensorDesignMatrix (designMatrixOfEmb f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [designMatrixOfEmb_apply]
    split_ifs <;> simp
  · intro i
    simp [designMatrixOfEmb_apply]
  · intro j
    by_cases hj : ∃ i : Fin r, f i = j
    · obtain ⟨i₀, rfl⟩ := hj
      right
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        simp [f.injective.ne hne]
      · intro hmem
        exact (hmem (Finset.mem_univ i₀)).elim
    · left
      push Not at hj
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hj i]

/-- **Characterization of Boolean design matrices (`\label{eq:W}`)**: a matrix
$W \in \mathbb{R}^{r \times d}$ satisfies the sensor placement constraints (`\label{eq:W}`)
if and only if $W = \mathrm{designMatrixOfEmb}(f)$ for an injective sensor selection
`f : Fin r ↪ Fin d`. -/
theorem isSensorDesignMatrix_iff_exists_emb {r d : ℕ} (W : Matrix (Fin r) (Fin d) ℝ) :
    IsSensorDesignMatrix W ↔ ∃ f : Fin r ↪ Fin d, W = designMatrixOfEmb f := by
  constructor
  · rintro ⟨h01, hrow, hcol⟩
    have hex : ∀ i : Fin r, ∃ j : Fin d, W i j = 1 := by
      intro i
      by_contra! hall
      have hzero : ∀ j : Fin d, W i j = 0 := fun j ↦ (h01 i j).resolve_right (hall j)
      have hsum := hrow i
      simp [hzero] at hsum
    choose f hf using hex
    have hentry : ∀ i j, W i j = if f i = j then 1 else 0 := by
      intro i j
      split_ifs with hij
      · subst hij; exact hf i
      · by_contra hne
        have hone : W i j = 1 := (h01 i j).resolve_left hne
        have hnonneg : ∀ j' ∈ (Finset.univ : Finset (Fin d)), 0 ≤ W i j' := fun j' _ ↦ by
          rcases h01 i j' with h | h <;> linarith
        have hpair : ∑ j' ∈ ({j, f i} : Finset (Fin d)), W i j' ≤ ∑ j' : Fin d, W i j' :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j' _ _ ↦
            hnonneg j' (Finset.mem_univ _)
        rw [Finset.sum_pair (Ne.symm hij), hone, hf i, hrow i] at hpair
        linarith
    have hinj : Function.Injective f := by
      intro i₁ i₂ hfeq
      by_contra hne
      have hnonneg : ∀ i' ∈ (Finset.univ : Finset (Fin r)), 0 ≤ W i' (f i₁) := fun i' _ ↦ by
        rcases h01 i' (f i₁) with h | h <;> linarith
      have hpair : ∑ i' ∈ ({i₁, i₂} : Finset (Fin r)), W i' (f i₁) ≤
          ∑ i' : Fin r, W i' (f i₁) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i' _ _ ↦
          hnonneg i' (Finset.mem_univ _)
      have hfi2 : W i₂ (f i₁) = 1 := by rw [hfeq, hf i₂]
      rw [Finset.sum_pair hne, hf i₁, hfi2] at hpair
      rcases hcol (f i₁) with hc | hc <;> linarith
    refine ⟨⟨f, hinj⟩, ?_⟩
    ext i j
    exact hentry i j
  · rintro ⟨f, rfl⟩
    exact isSensorDesignMatrix_designMatrixOfEmb f

/-- Row-orthonormality of any sensor design matrix: $W W^T = \mathbf{I}_r$. -/
theorem IsSensorDesignMatrix.mul_transpose_self {r d : ℕ} {W : Matrix (Fin r) (Fin d) ℝ}
    (hW : IsSensorDesignMatrix W) :
    W * Wᵀ = 1 := by
  obtain ⟨f, rfl⟩ := (isSensorDesignMatrix_iff_exists_emb W).mp hW
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, designMatrixOfEmb_apply, Matrix.one_apply]
  by_cases h : i₁ = i₂
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with h1 h2
      · exact (h (f.injective (h1.trans h2.symm))).elim
      · ring
      · ring
      · ring

/-- Projection bound for any sensor design matrix:
$W^T W \le \mathbf{I}_d$ in the Loewner order. -/
theorem IsSensorDesignMatrix.transpose_mul_self_le_one {r d : ℕ} {W : Matrix (Fin r) (Fin d) ℝ}
    (hW : IsSensorDesignMatrix W) :
    Wᵀ * W ≤ 1 := by
  obtain ⟨f, rfl⟩ := (isSensorDesignMatrix_iff_exists_emb W).mp hW
  have hdiag : (designMatrixOfEmb f)ᵀ * designMatrixOfEmb f =
      Matrix.diagonal (fun j : Fin d ↦ if ∃ i : Fin r, f i = j then (1 : ℝ) else 0) := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, designMatrixOfEmb_apply,
      Matrix.diagonal_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte]
      by_cases hex : ∃ i : Fin r, f i = j₁
      · obtain ⟨i₀, rfl⟩ := hex
        simp only [exists_apply_eq_apply, ↓reduceIte]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne
          simp [f.injective.ne hne]
        · intro hmem
          exact (hmem (Finset.mem_univ i₀)).elim
      · simp only [hex, ↓reduceIte]
        push Not at hex
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hex i]
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h1 h2
        · exact (hj (h1.symm.trans h2)).elim
        · ring
        · ring
        · ring
  rw [Matrix.le_iff, hdiag]
  have hsub : (1 : Matrix (Fin d) (Fin d) ℝ) -
      Matrix.diagonal (fun j : Fin d ↦ if ∃ i : Fin r, f i = j then (1 : ℝ) else 0) =
      Matrix.diagonal (fun j : Fin d ↦ if ∃ i : Fin r, f i = j then (0 : ℝ) else 1) := by
    ext j₁ j₂
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp; split_ifs <;> norm_num
    · simp [hj]
  rw [hsub]
  refine Matrix.PosSemidef.diagonal fun j ↦ ?_
  split_ifs <;> norm_num

/-- Log-determinant compression under sensor selection: for any positive-semidefinite matrix
$C \in \mathbb{R}^{d \times d}$ and any sensor design matrix $W \in \mathcal{W}$,
$\log \det (\mathbf{I}_r + W C W^T) \le \log \det (\mathbf{I}_d + C)$. -/
theorem IsSensorDesignMatrix.log_det_one_add_conj_le {r d : ℕ} {W : Matrix (Fin r) (Fin d) ℝ}
    (hW : IsSensorDesignMatrix W) {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef) :
    Real.log (1 + W * C * Wᵀ).det ≤ Real.log (1 + C).det :=
  hC.log_det_one_add_conj_le hW.transpose_mul_self_le_one

private lemma inv_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℝ} (hv : ∀ j, v j ≠ 0) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun j ↦ (v j)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hv i)]
  · simp [hij]

/-- For uncorrelated candidate sensor noise
$\mathbf{\Gamma}_{\mathrm{n}}^d = \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2)$,
the design-selected noise covariance $W \mathbf{\Gamma}_{\mathrm{n}}^d W^T$ equals
$\mathrm{diag}(\sigma_{f(1)}^2, \dots, \sigma_{f(r)}^2)$ (`\label{eq:Gamma_n_d}`). -/
theorem IsSensorDesignMatrix.sensorNoiseCov_eq_diagonal {r d : ℕ} {W : Matrix (Fin r) (Fin d) ℝ}
    (hW : IsSensorDesignMatrix W) (σ : Fin d → ℝ) :
    ∃ f : Fin r ↪ Fin d, W = designMatrixOfEmb f ∧
      W * Matrix.diagonal (fun j ↦ σ j ^ 2) * Wᵀ =
        Matrix.diagonal (fun i : Fin r ↦ σ (f i) ^ 2) := by
  obtain ⟨f, rfl⟩ := (isSensorDesignMatrix_iff_exists_emb W).mp hW
  refine ⟨f, rfl, ?_⟩
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    designMatrixOfEmb_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (f i₁)]
    · simp
    · intro k _ hne
      simp [Ne.symm hne]
    · intro hmem
      exact (hmem (Finset.mem_univ (f i₁))).elim
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      split_ifs with h1
      · subst h1
        have hne : ¬ (f i₂ = f i₁) := fun h ↦ hi (f.injective h.symm)
        simp [hi]
      · ring

/-- Exact inverse identity
$(W \mathbf{\Gamma}_{\mathrm{n}}^d W^T)^{-1} =
W (\mathbf{\Gamma}_{\mathrm{n}}^d)^{-1} W^T$
for uncorrelated candidate sensors with positive noise variances
(Equations (2.11)–(2.12)). -/
theorem IsSensorDesignMatrix.sensorNoiseCov_inv_eq {r d : ℕ} {W : Matrix (Fin r) (Fin d) ℝ}
    (hW : IsSensorDesignMatrix W) {σ : Fin d → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    (W * Matrix.diagonal (fun j ↦ σ j ^ 2) * Wᵀ)⁻¹ =
      W * (Matrix.diagonal (fun j ↦ σ j ^ 2))⁻¹ * Wᵀ := by
  obtain ⟨f, rfl, hdiag⟩ := hW.sensorNoiseCov_eq_diagonal σ
  have hdiag2 := (isSensorDesignMatrix_designMatrixOfEmb f).sensorNoiseCov_eq_diagonal
    (fun j ↦ (σ j)⁻¹)
  obtain ⟨f', hf'_eq, hdiag'⟩ := hdiag2
  have hff' : f = f' := by
    ext i
    have h1 := congrFun (congrFun hf'_eq i) (f i)
    simp only [designMatrixOfEmb_apply, ↓reduceIte] at h1
    split_ifs at h1 with h2
    · exact congrArg Fin.val h2.symm
    · norm_num at h1
  subst hff'
  rw [hdiag, inv_diagonal_of_ne_zero fun i ↦ pow_ne_zero 2 (hσ (f i)),
    inv_diagonal_of_ne_zero fun j ↦ pow_ne_zero 2 (hσ j)]
  simpa only [inv_pow] using hdiag'.symm

/-- Lower Loewner bound $\sigma_{\min}^2 \mathbf{I}_r \le W \mathbf{\Gamma}_{\mathrm{n}}^d W^T$
for any sensor design matrix $W \in \mathcal{W}$ when $\sigma_{\min}^2 \le \sigma_j^2$
for all $j$. -/
theorem IsSensorDesignMatrix.smul_one_le_sensorNoiseCov {r d : ℕ} {W : Matrix (Fin r) (Fin d) ℝ}
    (hW : IsSensorDesignMatrix W) {σ : Fin d → ℝ} {σminSq : ℝ}
    (hmin : ∀ j, σminSq ≤ σ j ^ 2) :
    σminSq • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ W * Matrix.diagonal (fun j ↦ σ j ^ 2) * Wᵀ := by
  obtain ⟨f, rfl, hdiag⟩ := hW.sensorNoiseCov_eq_diagonal σ
  rw [Matrix.le_iff, hdiag]
  have hsub : Matrix.diagonal (fun i : Fin r ↦ σ (f i) ^ 2) -
      σminSq • (1 : Matrix (Fin r) (Fin r) ℝ) =
      Matrix.diagonal (fun i : Fin r ↦ σ (f i) ^ 2 - σminSq) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [hsub]
  exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hmin (f i))

end SensorDesign

end Papers.arxiv_2102_06627
