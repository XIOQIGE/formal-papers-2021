module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Krämer, Jonathan Schmidt, Philipp
   Hennig, "Probabilistic Numerical Method of Lines for Time-Dependent Partial Differential
   Equations", arXiv:2110.11847, https://arxiv.org/abs/2110.11847. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GaussianSum
public import PaperLib.Statistics.GaussianProcess.Calibration
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Probabilistic Numerical Discretisation, Localised Finite Differences, and BPNM Formulation

Formalization of Sections 2–3 and Supplements A–B of Krämer, Schmidt, and Hennig,
*Probabilistic Numerical Method of Lines for Time-Dependent Partial Differential Equations*
(`arXiv:2110.11847v1`):

1. **Global probabilistic numerical discretisation (`sec:probabilistic_discretisation`)**:
   Conditioned Gaussian-process derivative weights `pnWeight`, conditional mean `pnCondMean`,
   conditional covariance `pnCondCov`, global differentiation matrix `pnDiffMatrix`, and error
   covariance matrix `pnErrorCov`, together with covariance decomposition
   `pnDiffMatrix_mul_add_pnErrorCov`, Schur-complement positive semidefiniteness
   `posSemidef_pnErrorCov`, exactness on the kernel span `pnDiffMatrix_exact_on_kernel_span`,
   and vanishing uncertainty `pnErrorCov_eq_zero_of_featureMap` for feature-based kernels.
2. **Localised probabilistic finite differences (`sec:localisation`)**:
   Stencil-restricted weights `localPnRowWeights`, scalar error variance `localPnErrorVar`,
   sparse differentiation matrix `localPnDiffMatrix`, diagonal error covariance
   `localPnErrorCov`, stencil support `localPnDiffMatrix_eq_zero_of_not_mem`, and full-stencil
   recovery `localPnDiffMatrix_univ_eq_pnDiffMatrix` / `localPnErrorCov_univ_eq_diagonal`.
3. **Boundary-condition discretisation and Bayesian PN method (`sec:boundary-conditions`,
   `sec:bpnm`)**:
   Boundary differentiation matrix `pnBoundaryMatrix`, boundary error covariance
   `pnBoundaryErrorCov`, Dirichlet reduction (`pnBoundaryMatrix_dirichlet`,
   `pnBoundaryErrorCov_dirichlet`), and proof that the PN discretisation of
   $(\mathcal{D} u_x)(\Xbb)$ is a Bayesian probabilistic numerical method
   (`pnDiscretisation_isBayesianPNMethod`).

## Main declarations

- `Papers.«arxiv-2110.11847».pnWeight`, `Papers.«arxiv-2110.11847».pnCondMean`,
  `Papers.«arxiv-2110.11847».pnCondCov`, `Papers.«arxiv-2110.11847».pnDiffMatrix`,
  `Papers.«arxiv-2110.11847».pnErrorCov`
- `Papers.«arxiv-2110.11847».pnDiffMatrix_mul_add_pnErrorCov`,
  `Papers.«arxiv-2110.11847».posSemidef_pnErrorCov`,
  `Papers.«arxiv-2110.11847».hasLaw_pnDiffMatrix_add_error`,
  `Papers.«arxiv-2110.11847».pnDiffMatrix_exact_on_kernel_span`,
  `Papers.«arxiv-2110.11847».pnErrorCov_eq_zero_of_featureMap`
- `Papers.«arxiv-2110.11847».localPnRowWeights`, `Papers.«arxiv-2110.11847».localPnErrorVar`,
  `Papers.«arxiv-2110.11847».localPnDiffMatrix`, `Papers.«arxiv-2110.11847».localPnErrorCov`,
  `Papers.«arxiv-2110.11847».localPnDiffMatrix_univ_eq_pnDiffMatrix`,
  `Papers.«arxiv-2110.11847».localPnErrorCov_univ_eq_diagonal`
- `Papers.«arxiv-2110.11847».pnBoundaryMatrix`, `Papers.«arxiv-2110.11847».pnBoundaryErrorCov`,
  `Papers.«arxiv-2110.11847».pnBoundaryMatrix_dirichlet`,
  `Papers.«arxiv-2110.11847».pnBoundaryErrorCov_dirichlet`,
  `Papers.«arxiv-2110.11847».IsBayesianPNMethod`,
  `Papers.«arxiv-2110.11847».pnDiscretisation_isBayesianPNMethod`

## Source correspondence

- `\label{eq:conditioned_gp_moments}`, `\label{eq:error_matrix_E}` (`pnmol_paper.tex:181-207`):
  `pnWeight`, `pnCondMean`, `pnCondCov`, `pnDiffMatrix`, `pnErrorCov`.
- `\label{eq:approximation_of_d}`, `\label{eq:sum_independent_gp}` (`pnmol_paper.tex:192-203`):
  `pnCondCov_add_mul`, `pnDiffMatrix_mul_add_pnErrorCov`, `hasLaw_pnDiffMatrix_add_error`.
- `\label{sec:hyper_parameters}` (`pnmol_paper.tex:549-550`):
  `pnErrorCov_eq_zero_of_featureMap`, `pnErrorCov_eq_zero_of_featureMap_equiv`.
- `\label{eq:differentiation_matrix_D_localised}`, `\label{eq:error_matrix_E_localised}`
  (`pnmol_paper.tex:275-287`): `localPnRowWeights`, `localPnErrorVar`, `localPnDiffMatrix`,
  `localPnErrorCov`, `localPnDiffMatrix_eq_zero_of_not_mem`, `localPnErrorVar_nonneg`,
  `posSemidef_localPnErrorCov`, `localPnDiffMatrix_univ_eq_pnDiffMatrix`,
  `localPnErrorCov_univ_eq_diagonal`.
- `\label{sec:boundary-conditions}` (`pnmol_paper.tex:727-756`):
  `pnBoundaryMatrix`, `pnBoundaryErrorCov`, `pnBoundaryMatrix_dirichlet`,
  `pnBoundaryErrorCov_dirichlet`, `fullPnmolResidual`.
- `\label{sec:bpnm}` Proposition (`pnmol_paper.tex:788-796`):
  `IsBayesianPNMethod`, `pnDiscretisation_isBayesianPNMethod`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators MatrixOrder NNReal

namespace Papers.arxiv_2110_11847

/-! ### 1. Global Probabilistic Numerical Discretisation -/

section GlobalDiscretisation

variable {Ω_x ι : Type*}

/-- Kernel Gram matrix $k_x(\mathbb{X}, \mathbb{X})_{i, j} = k_x(x_i, x_j)$ on a spatial grid
`xs : ι → Ω_x`. -/
def kernelGramMatrix (kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ kx (xs i) (xs j)

/-- Definitional unfolding of `kernelGramMatrix`. -/
lemma kernelGramMatrix_def (kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) :
    kernelGramMatrix kx xs = Matrix.of fun i j ↦ kx (xs i) (xs j) := rfl

/-- Entry `(i, j)` of `kernelGramMatrix kx xs`. -/
@[simp, grind =]
lemma kernelGramMatrix_apply (kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (i j : ι) :
    kernelGramMatrix kx xs i j = kx (xs i) (xs j) := rfl

section WithFintypeDecidable

variable [Fintype ι] [DecidableEq ι]

/-- Conditioned Gaussian-process derivative weight row vector
$W_{\mathbb{X}}(z) = (\mathcal{D} k_x)(z, \mathbb{X})\, k_x(\mathbb{X}, \mathbb{X})^{-1}$. -/
def pnWeight (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (z : Ω_x) : ι → ℝ :=
  (kernelGramMatrix kx xs)⁻¹ᵀ *ᵥ (fun j ↦ Dkx z (xs j))

/-- Definitional unfolding of `pnWeight`. -/
lemma pnWeight_def (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (z : Ω_x) :
    pnWeight kx Dkx xs z = (kernelGramMatrix kx xs)⁻¹ᵀ *ᵥ (fun j ↦ Dkx z (xs j)) := rfl

/-- Coordinate `j` of `pnWeight kx Dkx xs z`. -/
@[simp, grind =]
lemma pnWeight_apply (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (z : Ω_x) (j : ι) :
    pnWeight kx Dkx xs z j = ((kernelGramMatrix kx xs)⁻¹ᵀ *ᵥ (fun r ↦ Dkx z (xs r))) j := rfl

/-- Conditional mean $\hat{m}(z) = W_{\mathbb{X}}(z)\, u_x(\mathbb{X})$ of $(\mathcal{D} u_x)(z)$
given grid observations $u_x(\mathbb{X})$. -/
def pnCondMean (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (ux : ι → ℝ) (z : Ω_x) : ℝ :=
  dotProduct (pnWeight kx Dkx xs z) ux

/-- Definitional unfolding of `pnCondMean`. -/
lemma pnCondMean_def (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (ux : ι → ℝ) (z : Ω_x) :
    pnCondMean kx Dkx xs ux z = dotProduct (pnWeight kx Dkx xs z) ux := rfl

/-- Conditional covariance kernel
$\hat{k}(z, z') = (\mathcal{D}^2 k_x)(z, z') - W_{\mathbb{X}}(z)\, k_x(\mathbb{X}, \mathbb{X})\,
W_{\mathbb{X}}(z')^\top$ of the residual derivative process $\xi_x$. -/
def pnCondCov (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (z z' : Ω_x) : ℝ :=
  D2kx z z' - dotProduct (pnWeight kx Dkx xs z) (kernelGramMatrix kx xs *ᵥ pnWeight kx Dkx xs z')

/-- Definitional unfolding of `pnCondCov`. -/
lemma pnCondCov_def (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (z z' : Ω_x) :
    pnCondCov kx Dkx D2kx xs z z' =
      D2kx z z' - dotProduct (pnWeight kx Dkx xs z)
        (kernelGramMatrix kx xs *ᵥ pnWeight kx Dkx xs z') := rfl

/-- Global probabilistic numerical differentiation matrix
$D = W_{\mathbb{X}}(\mathbb{X}) = (\mathcal{D} k_x)(\mathbb{X}, \mathbb{X})\,
k_x(\mathbb{X}, \mathbb{X})^{-1}$. -/
def pnDiffMatrix (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) : Matrix ι ι ℝ :=
  kernelGramMatrix Dkx xs * (kernelGramMatrix kx xs)⁻¹

/-- Definitional unfolding of `pnDiffMatrix`. -/
lemma pnDiffMatrix_def (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) :
    pnDiffMatrix kx Dkx xs = kernelGramMatrix Dkx xs * (kernelGramMatrix kx xs)⁻¹ := rfl

/-- Entry `(i, j)` of `pnDiffMatrix kx Dkx xs`. -/
@[simp, grind =]
lemma pnDiffMatrix_apply (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (i j : ι) :
    pnDiffMatrix kx Dkx xs i j = (kernelGramMatrix Dkx xs * (kernelGramMatrix kx xs)⁻¹) i j := rfl

/-- Global probabilistic numerical discretisation error covariance matrix
$E = \hat{k}(\mathbb{X}, \mathbb{X}) = (\mathcal{D}^2 k_x)(\mathbb{X}, \mathbb{X}) -
D\, k_x(\mathbb{X}, \mathbb{X})\, D^\top$. -/
def pnErrorCov (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) : Matrix ι ι ℝ :=
  kernelGramMatrix D2kx xs -
    pnDiffMatrix kx Dkx xs * kernelGramMatrix kx xs * (pnDiffMatrix kx Dkx xs)ᵀ

/-- Definitional unfolding of `pnErrorCov`. -/
lemma pnErrorCov_def (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) :
    pnErrorCov kx Dkx D2kx xs =
      kernelGramMatrix D2kx xs -
        pnDiffMatrix kx Dkx xs * kernelGramMatrix kx xs * (pnDiffMatrix kx Dkx xs)ᵀ := rfl

/-- Entry `(i, j)` of `pnErrorCov kx Dkx D2kx xs`. -/
@[simp, grind =]
lemma pnErrorCov_apply (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (i j : ι) :
    pnErrorCov kx Dkx D2kx xs i j =
      (kernelGramMatrix D2kx xs -
        pnDiffMatrix kx Dkx xs * kernelGramMatrix kx xs * (pnDiffMatrix kx Dkx xs)ᵀ) i j := rfl

/-- Row `i` of `pnDiffMatrix kx Dkx xs` coincides with `pnWeight kx Dkx xs (xs i)`. -/
lemma pnDiffMatrix_row_eq_pnWeight (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (i : ι) :
    pnDiffMatrix kx Dkx xs i = pnWeight kx Dkx xs (xs i) := by
  ext j
  simp only [pnDiffMatrix_apply, pnWeight_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, kernelGramMatrix_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Entry `(i, j)` of `pnErrorCov` equals `pnCondCov` evaluated at `(xs i, xs j)`. -/
lemma pnErrorCov_eq_pnCondCov (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (i j : ι) :
    pnErrorCov kx Dkx D2kx xs i j = pnCondCov kx Dkx D2kx xs (xs i) (xs j) := by
  rw [pnErrorCov_apply, pnCondCov_def, Matrix.sub_apply, kernelGramMatrix_apply,
    ← pnDiffMatrix_row_eq_pnWeight, ← pnDiffMatrix_row_eq_pnWeight]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Pointwise covariance decomposition
$W_{\mathbb{X}}(z)\, k_x(\mathbb{X}, \mathbb{X})\, W_{\mathbb{X}}(z')^\top + \hat{k}(z, z') =
(\mathcal{D}^2 k_x)(z, z')$. -/
theorem pnCondCov_add_mul (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (z z' : Ω_x) :
    dotProduct (pnWeight kx Dkx xs z) (kernelGramMatrix kx xs *ᵥ pnWeight kx Dkx xs z') +
      pnCondCov kx Dkx D2kx xs z z' = D2kx z z' := by
  rw [pnCondCov_def]; ring

/-- Grid covariance decomposition
$D\, k_x(\mathbb{X}, \mathbb{X})\, D^\top + E = (\mathcal{D}^2 k_x)(\mathbb{X}, \mathbb{X})$. -/
theorem pnDiffMatrix_mul_add_pnErrorCov (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) :
    pnDiffMatrix kx Dkx xs * kernelGramMatrix kx xs * (pnDiffMatrix kx Dkx xs)ᵀ +
      pnErrorCov kx Dkx D2kx xs = kernelGramMatrix D2kx xs := by
  rw [pnErrorCov_def, add_sub_cancel]

/-- Bridge identifying `pnErrorCov` with the multi-target Schur-complement predictive covariance
`ProbabilityTheory.simpleKrigingPredCov` when the kernel Gram matrix is symmetric and
invertible. -/
theorem pnErrorCov_eq_simpleKrigingPredCov {kx : Ω_x → Ω_x → ℝ} (Dkx D2kx : Ω_x → Ω_x → ℝ)
    (xs : ι → Ω_x) (hkx : (kernelGramMatrix kx xs).IsSymm)
    (hunit : IsUnit (kernelGramMatrix kx xs)) :
    pnErrorCov kx Dkx D2kx xs =
      simpleKrigingPredCov (kernelGramMatrix D2kx xs) (kernelGramMatrix Dkx xs)
        (kernelGramMatrix kx xs) := by
  rw [pnErrorCov_def, simpleKrigingPredCov_def, pnDiffMatrix_def, Matrix.transpose_mul,
    hkx.inv.eq, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (kernelGramMatrix kx xs)⁻¹ (kernelGramMatrix kx xs),
    Matrix.nonsing_inv_mul _ ((kernelGramMatrix kx xs).isUnit_iff_isUnit_det.mp hunit),
    Matrix.one_mul, Matrix.mul_assoc]

/-- Whenever $k_x(\mathbb{X}, \mathbb{X}) \succ 0$ and the joint prior covariance block matrix
$\begin{pmatrix} k_x(\mathbb{X}, \mathbb{X}) & (\mathcal{D} k_x)(\mathbb{X}, \mathbb{X})^\top \\
(\mathcal{D} k_x)(\mathbb{X}, \mathbb{X}) & (\mathcal{D}^2 k_x)(\mathbb{X}, \mathbb{X})
\end{pmatrix}$ is positive semidefinite, `pnErrorCov kx Dkx D2kx xs` is positive semidefinite. -/
theorem posSemidef_pnErrorCov {kx : Ω_x → Ω_x → ℝ} (Dkx D2kx : Ω_x → Ω_x → ℝ)
    (xs : ι → Ω_x) (hkx : (kernelGramMatrix kx xs).PosDef)
    (hblock : (Matrix.fromBlocks (kernelGramMatrix kx xs) (kernelGramMatrix Dkx xs)ᵀ
      (kernelGramMatrix Dkx xs) (kernelGramMatrix D2kx xs)).PosSemidef) :
    (pnErrorCov kx Dkx D2kx xs).PosSemidef := by
  rw [pnErrorCov_eq_simpleKrigingPredCov Dkx D2kx xs hkx.isHermitian.isSymm hkx.isUnit]
  exact posSemidef_simpleKrigingPredCov hkx hblock

/-- Distributional decomposition $(\mathcal{D} u_x)(\mathbb{X}) \stackrel{d}{=} D u_x(\mathbb{X}) +
\xi_x(\mathbb{X})$: if $U_0 \sim \mathcal{N}(0, \gamma^2 k_x(\mathbb{X}, \mathbb{X}))$ and
$\xi_0 \sim \mathcal{N}(0, \gamma^2 E)$ are independent with positive semidefinite covariances,
then $D U_0 + \xi_0 \sim \mathcal{N}(0, \gamma^2 (\mathcal{D}^2 k_x)(\mathbb{X}, \mathbb{X}))$. -/
theorem hasLaw_pnDiffMatrix_add_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {kx : Ω_x → Ω_x → ℝ} (Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (γ : ℝ)
    (hkx : (kernelGramMatrix kx xs).PosSemidef)
    (hE : (pnErrorCov kx Dkx D2kx xs).PosSemidef)
    {U₀ ξ₀ : Ω → EuclideanSpace ℝ ι} (hind : IndepFun U₀ ξ₀ P)
    (hU₀ : HasLaw U₀ (multivariateGaussian 0 (γ ^ 2 • kernelGramMatrix kx xs)) P)
    (hξ₀ : HasLaw ξ₀ (multivariateGaussian 0 (γ ^ 2 • pnErrorCov kx Dkx D2kx xs)) P) :
    HasLaw (fun ω ↦ (pnDiffMatrix kx Dkx xs).toEuclideanLin (U₀ ω) + ξ₀ ω)
      (multivariateGaussian 0 (γ ^ 2 • kernelGramMatrix D2kx xs)) P := by
  set D := pnDiffMatrix kx Dkx xs
  set K := kernelGramMatrix kx xs
  set E := pnErrorCov kx Dkx D2kx xs
  have hγ : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hD_meas : Measurable (D.toEuclideanLin.toContinuousLinearMap) :=
    (D.toEuclideanLin.toContinuousLinearMap).measurable
  have hDU_law : HasLaw (fun ω ↦ D.toEuclideanLin (U₀ ω))
      (multivariateGaussian 0 (D * (γ ^ 2 • K) * Dᵀ)) P := by
    refine ⟨hD_meas.comp_aemeasurable hU₀.aemeasurable, ?_⟩
    change P.map ((D.toEuclideanLin.toContinuousLinearMap) ∘ U₀) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hD_meas.aemeasurable hU₀.aemeasurable, hU₀.map_eq]
    simpa using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) (hkx.smul hγ) D 0
  have hDU_ind : IndepFun (fun ω ↦ D.toEuclideanLin (U₀ ω)) ξ₀ P :=
    hind.comp hD_meas measurable_id
  have hcov_DU : (D * (γ ^ 2 • K) * Dᵀ).PosSemidef :=
    (hkx.smul hγ).mul_mul_conjTranspose_same D
  have hsum := hDU_ind.hasLaw_add_multivariateGaussian_zero hDU_law hξ₀ hcov_DU (hE.smul hγ)
  have hcov_eq : D * (γ ^ 2 • K) * Dᵀ + γ ^ 2 • E = γ ^ 2 • kernelGramMatrix D2kx xs := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, pnDiffMatrix_mul_add_pnErrorCov]
  rwa [hcov_eq] at hsum

/-- Exactness of `pnDiffMatrix` on the reproducing kernel span: if $k_x(\mathbb{X}, \mathbb{X})$
is invertible and $f(z) = \sum_{j \in \iota} c_j k_x(z, x_j)$ has derivative
$(\mathcal{D} f)(z) = \sum_{j \in \iota} c_j (\mathcal{D} k_x)(z, x_j)$, then
$D\, f(\mathbb{X}) = (\mathcal{D} f)(\mathbb{X})$. -/
theorem pnDiffMatrix_exact_on_kernel_span {kx : Ω_x → Ω_x → ℝ} (Dkx : Ω_x → Ω_x → ℝ)
    (xs : ι → Ω_x) (hunit : IsUnit (kernelGramMatrix kx xs)) (c : ι → ℝ) :
    pnDiffMatrix kx Dkx xs *ᵥ (kernelGramMatrix kx xs *ᵥ c) =
      kernelGramMatrix Dkx xs *ᵥ c := by
  rw [pnDiffMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((kernelGramMatrix kx xs).isUnit_iff_isUnit_det.mp hunit),
    Matrix.mul_one]

/-- Vanishing discretisation uncertainty for finite-dimensional feature-based kernels
$k_x(x, y) = \Phi(x) \cdot \Phi(y)$ when the grid feature matrix $\Psi = \Phi(\mathbb{X})$
spans the feature space ($\Psi^\top K^{-1} \Psi = I_\kappa$). -/
theorem pnErrorCov_eq_zero_of_featureMap {κ : Type*} [Fintype κ] [DecidableEq κ]
    {kx Dkx D2kx : Ω_x → Ω_x → ℝ} (xs : ι → Ω_x) (Φ : Ω_x → κ → ℝ) (AD : Matrix κ κ ℝ)
    (hkx : ∀ x y, kx x y = dotProduct (Φ x) (Φ y))
    (hDkx : ∀ x y, Dkx x y = dotProduct (AD *ᵥ Φ x) (Φ y))
    (hD2kx : ∀ x y, D2kx x y = dotProduct (AD *ᵥ Φ x) (AD *ᵥ Φ y))
    (hunit : IsUnit (kernelGramMatrix kx xs))
    (hspan : (Matrix.of fun i r ↦ Φ (xs i) r)ᵀ * (kernelGramMatrix kx xs)⁻¹ *
      (Matrix.of fun i r ↦ Φ (xs i) r) = (1 : Matrix κ κ ℝ)) :
    pnErrorCov kx Dkx D2kx xs = 0 := by
  let Ψ : Matrix ι κ ℝ := Matrix.of fun i r ↦ Φ (xs i) r
  have hK : kernelGramMatrix kx xs = Ψ * Ψᵀ := by
    ext i j
    simp only [kernelGramMatrix_apply, hkx, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Ψ,
      Matrix.of_apply]
  have hDK : kernelGramMatrix Dkx xs = Ψ * ADᵀ * Ψᵀ := by
    ext i j
    simp only [kernelGramMatrix_apply, hDkx, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Ψ, Matrix.of_apply]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hD2K : kernelGramMatrix D2kx xs = Ψ * ADᵀ * AD * Ψᵀ := by
    ext i j
    rw [Matrix.mul_assoc (Ψ * ADᵀ) AD Ψᵀ]
    simp only [kernelGramMatrix_apply, hD2kx, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, Ψ, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun t _ ↦ by ring
  set K := kernelGramMatrix kx xs
  have hK_symm : K.IsSymm := by
    rw [show K = Ψ * Ψᵀ from hK, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hinv_symm : K⁻¹ᵀ = K⁻¹ := hK_symm.inv.eq
  have hKinvK : K⁻¹ * K = 1 :=
    Matrix.nonsing_inv_mul _ (K.isUnit_iff_isUnit_det.mp hunit)
  have hD : pnDiffMatrix kx Dkx xs = Ψ * ADᵀ * Ψᵀ * K⁻¹ := by
    rw [pnDiffMatrix_def, hDK]
  have hquad : pnDiffMatrix kx Dkx xs * K * (pnDiffMatrix kx Dkx xs)ᵀ =
      kernelGramMatrix D2kx xs := by
    calc pnDiffMatrix kx Dkx xs * K * (pnDiffMatrix kx Dkx xs)ᵀ
        = (Ψ * ADᵀ * Ψᵀ * K⁻¹) * K * (Ψ * ADᵀ * Ψᵀ * K⁻¹)ᵀ := by rw [hD]
      _ = Ψ * ADᵀ * Ψᵀ * (K⁻¹ * K) * (K⁻¹ᵀ * Ψ * AD * Ψᵀ) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Ψ * ADᵀ * (Ψᵀ * K⁻¹ * Ψ) * AD * Ψᵀ := by
        rw [hKinvK, Matrix.mul_one, hinv_symm]; simp [Matrix.mul_assoc]
      _ = Ψ * ADᵀ * (1 : Matrix κ κ ℝ) * AD * Ψᵀ := by rw [hspan]
      _ = kernelGramMatrix D2kx xs := by rw [Matrix.mul_one, hD2K]
  rw [pnErrorCov_def, hquad, sub_self]

/-- Corollary of `pnErrorCov_eq_zero_of_featureMap` when the spatial grid is indexed in bijection
`e : ι ≃ κ` with the feature basis (e.g. $N + 1$ distinct collocation nodes for degree-$N$
univariate polynomials): invertibility of $k_x(\mathbb{X}, \mathbb{X})$ automatically forces
$\Psi^\top K^{-1} \Psi = I_\kappa$ and hence `pnErrorCov kx Dkx D2kx xs = 0`. -/
theorem pnErrorCov_eq_zero_of_featureMap_equiv {κ : Type*} [Fintype κ]
    (e : ι ≃ κ) {kx Dkx D2kx : Ω_x → Ω_x → ℝ} (xs : ι → Ω_x) (Φ : Ω_x → κ → ℝ)
    (AD : Matrix κ κ ℝ)
    (hkx : ∀ x y, kx x y = dotProduct (Φ x) (Φ y))
    (hDkx : ∀ x y, Dkx x y = dotProduct (AD *ᵥ Φ x) (Φ y))
    (hD2kx : ∀ x y, D2kx x y = dotProduct (AD *ᵥ Φ x) (AD *ᵥ Φ y))
    (hunit : IsUnit (kernelGramMatrix kx xs)) :
    pnErrorCov kx Dkx D2kx xs = 0 := by
  classical
  let Ψ : Matrix ι κ ℝ := Matrix.of fun i r ↦ Φ (xs i) r
  have hK : kernelGramMatrix kx xs = Ψ * Ψᵀ := by
    ext i j
    simp only [kernelGramMatrix_apply, hkx, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Ψ,
      Matrix.of_apply]
  have hKKinv : kernelGramMatrix kx xs * (kernelGramMatrix kx xs)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((kernelGramMatrix kx xs).isUnit_iff_isUnit_det.mp hunit)
  have hright : Ψ * (Ψᵀ * (kernelGramMatrix kx xs)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, ← hK, hKKinv]
  let Ψ' : Matrix ι ι ℝ := Matrix.of fun i j ↦ Ψ i (e j)
  let R' : Matrix ι ι ℝ := Matrix.of fun j i ↦ (Ψᵀ * (kernelGramMatrix kx xs)⁻¹) (e j) i
  have hsq_right : Ψ' * R' = 1 := by
    ext i k
    have hik := congr_fun (congr_fun hright i) k
    simpa [Ψ', R', Matrix.mul_apply] using
      (e.sum_comp (fun r ↦ Ψ i r * (Ψᵀ * (kernelGramMatrix kx xs)⁻¹) r k)).trans hik
  have hdet_mul : Ψ'.det * R'.det = 1 := by
    rw [← Matrix.det_mul, hsq_right, Matrix.det_one]
  have hΨ'_unit : IsUnit Ψ' := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact left_ne_zero_of_mul_eq_one hdet_mul
  have hsq_left : R' * Ψ' = 1 := by
    have hR'_eq : R' = Ψ'⁻¹ := by
      calc R' = (Ψ'⁻¹ * Ψ') * R' := by
            rw [Matrix.nonsing_inv_mul _ (Ψ'.isUnit_iff_isUnit_det.mp hΨ'_unit), Matrix.one_mul]
        _ = Ψ'⁻¹ * (Ψ' * R') := by rw [Matrix.mul_assoc]
        _ = Ψ'⁻¹ := by rw [hsq_right, Matrix.mul_one]
    rw [hR'_eq]
    exact Matrix.nonsing_inv_mul _ (Ψ'.isUnit_iff_isUnit_det.mp hΨ'_unit)
  have hspan : Ψᵀ * (kernelGramMatrix kx xs)⁻¹ * Ψ = (1 : Matrix κ κ ℝ) := by
    ext r s
    have hrs := congr_fun (congr_fun hsq_left (e.symm r)) (e.symm s)
    simpa [Ψ', R', Matrix.mul_apply, Matrix.one_apply, e.symm_apply_eq] using hrs
  exact pnErrorCov_eq_zero_of_featureMap xs Φ AD hkx hDkx hD2kx hunit hspan

end WithFintypeDecidable

end GlobalDiscretisation

/-! ### 2. Localised Probabilistic Numerical Finite Differences -/

section LocalisedFiniteDifferences

variable {Ω_x ι : Type*}

/-- Stencil-restricted kernel Gram matrix $k_x(x_{\mathrm{loc}(n)}, x_{\mathrm{loc}(n)})$
on a finite stencil `S : Finset ι`. -/
def stencilGramMatrix (kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (S : Finset ι) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ kx (xs i.1) (xs j.1)

/-- Definitional unfolding of `stencilGramMatrix`. -/
lemma stencilGramMatrix_def (kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (S : Finset ι) :
    stencilGramMatrix kx xs S = Matrix.of fun i j ↦ kx (xs i.1) (xs j.1) := rfl

/-- Entry `(i, j)` of `stencilGramMatrix kx xs S`. -/
@[simp, grind =]
lemma stencilGramMatrix_apply (kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (S : Finset ι) (i j : S) :
    stencilGramMatrix kx xs S i j = kx (xs i.1) (xs j.1) := rfl

section WithDecidableEq

variable [DecidableEq ι]

/-- Localised PN finite-difference row weights
$d_n = (\mathcal{D} k_x)(x_n, x_{\mathrm{loc}(n)})\, k_x(x_{\mathrm{loc}(n)},
x_{\mathrm{loc}(n)})^{-1}$ at grid node `n` on stencil `S = loc n`. -/
def localPnRowWeights (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (S : Finset ι) (n : ι) :
    S → ℝ :=
  (stencilGramMatrix kx xs S)⁻¹ᵀ *ᵥ (fun j : S ↦ Dkx (xs n) (xs j.1))

/-- Definitional unfolding of `localPnRowWeights`. -/
lemma localPnRowWeights_def (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (S : Finset ι) (n : ι) :
    localPnRowWeights kx Dkx xs S n =
      (stencilGramMatrix kx xs S)⁻¹ᵀ *ᵥ (fun j : S ↦ Dkx (xs n) (xs j.1)) := rfl

/-- Localised PN finite-difference error variance
$e_n = (\mathcal{D}^2 k_x)(x_n, x_n) - d_n\, k_x(x_{\mathrm{loc}(n)}, x_{\mathrm{loc}(n)})\,
d_n^\top$ at grid node `n` on stencil `S = loc n`. -/
def localPnErrorVar (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (S : Finset ι) (n : ι) : ℝ :=
  D2kx (xs n) (xs n) -
    dotProduct (localPnRowWeights kx Dkx xs S n)
      (stencilGramMatrix kx xs S *ᵥ localPnRowWeights kx Dkx xs S n)

/-- Definitional unfolding of `localPnErrorVar`. -/
lemma localPnErrorVar_def (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (S : Finset ι) (n : ι) :
    localPnErrorVar kx Dkx D2kx xs S n =
      D2kx (xs n) (xs n) -
        dotProduct (localPnRowWeights kx Dkx xs S n)
          (stencilGramMatrix kx xs S *ᵥ localPnRowWeights kx Dkx xs S n) := rfl

/-- Assembled sparse localised differentiation matrix $D_{\mathrm{loc}} \in \mathbb{R}^{\iota
\times \iota}$ embedding each stencil vector $d_n$ into row `n` at columns `j ∈ loc n`. -/
def localPnDiffMatrix (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (loc : ι → Finset ι) :
    Matrix ι ι ℝ :=
  Matrix.of fun n j ↦
    if hj : j ∈ loc n then localPnRowWeights kx Dkx xs (loc n) n ⟨j, hj⟩ else 0

/-- Definitional unfolding of `localPnDiffMatrix`. -/
lemma localPnDiffMatrix_def (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (loc : ι → Finset ι) :
    localPnDiffMatrix kx Dkx xs loc =
      Matrix.of fun n j ↦
        if hj : j ∈ loc n then localPnRowWeights kx Dkx xs (loc n) n ⟨j, hj⟩ else 0 := rfl

/-- Entry `(n, j)` of `localPnDiffMatrix kx Dkx xs loc`. -/
@[simp, grind =]
lemma localPnDiffMatrix_apply (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (loc : ι → Finset ι)
    (n j : ι) :
    localPnDiffMatrix kx Dkx xs loc n j =
      if hj : j ∈ loc n then localPnRowWeights kx Dkx xs (loc n) n ⟨j, hj⟩ else 0 := rfl

/-- Diagonal localised error covariance matrix $E_{\mathrm{loc}} = \mathrm{diag}(e_n)_{n \in
\iota}$. -/
def localPnErrorCov (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (loc : ι → Finset ι) :
    Matrix ι ι ℝ :=
  Matrix.diagonal fun n ↦ localPnErrorVar kx Dkx D2kx xs (loc n) n

/-- Definitional unfolding of `localPnErrorCov`. -/
lemma localPnErrorCov_def (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (loc : ι → Finset ι) :
    localPnErrorCov kx Dkx D2kx xs loc =
      Matrix.diagonal fun n ↦ localPnErrorVar kx Dkx D2kx xs (loc n) n := rfl

/-- Entry `(i, j)` of `localPnErrorCov`. -/
@[simp, grind =]
lemma localPnErrorCov_apply (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) (loc : ι → Finset ι)
    (i j : ι) :
    localPnErrorCov kx Dkx D2kx xs loc i j =
      if i = j then localPnErrorVar kx Dkx D2kx xs (loc i) i else 0 := by
  simp [localPnErrorCov_def, Matrix.diagonal_apply]

/-- Stencil sparsity: if $(D_{\mathrm{loc}})_{n, j} \neq 0$, then $j \in \mathrm{loc}(n)$. -/
theorem localPnDiffMatrix_eq_zero_of_not_mem (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x)
    (loc : ι → Finset ι) {n j : ι} (hj : j ∉ loc n) :
    localPnDiffMatrix kx Dkx xs loc n j = 0 := by
  simp [localPnDiffMatrix_apply, hj]

/-- Nonnegativity of the scalar localised error variance $e_n \ge 0$ whenever the stencil Gram
matrix is positive definite and the joint stencil block matrix is positive semidefinite. -/
theorem localPnErrorVar_nonneg {kx : Ω_x → Ω_x → ℝ} (Dkx D2kx : Ω_x → Ω_x → ℝ)
    (xs : ι → Ω_x) (S : Finset ι) (n : ι)
    (hS : (stencilGramMatrix kx xs S).PosDef)
    (hblock : (Matrix.fromBlocks (stencilGramMatrix kx xs S)
      (Matrix.replicateCol (Fin 1) fun j : S ↦ Dkx (xs n) (xs j.1))
      (Matrix.replicateRow (Fin 1) fun j : S ↦ Dkx (xs n) (xs j.1))
      (Matrix.of fun _ _ : Fin 1 ↦ D2kx (xs n) (xs n))).PosSemidef) :
    0 ≤ localPnErrorVar kx Dkx D2kx xs S n := by
  let v : S → ℝ := fun j : S ↦ Dkx (xs n) (xs j.1)
  let K : Matrix S S ℝ := stencilGramMatrix kx xs S
  let rowV : Matrix (Fin 1) S ℝ := Matrix.replicateRow (Fin 1) v
  have hrowT : rowVᵀ = Matrix.replicateCol (Fin 1) v := by ext a b; rfl
  have hinv_symm : K⁻¹ᵀ = K⁻¹ := hS.isHermitian.isSymm.inv.eq
  have hKKinv : K * K⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (K.isUnit_iff_isUnit_det.mp hS.isUnit)
  have heq : localPnErrorVar kx Dkx D2kx xs S n =
      simpleKrigingPredCov (Matrix.of fun _ _ : Fin 1 ↦ D2kx (xs n) (xs n))
        rowV K 0 0 := by
    rw [localPnErrorVar_def, simpleKrigingPredCov_apply, Matrix.of_apply]
    congr 1
    have hw : localPnRowWeights kx Dkx xs S n = K⁻¹ *ᵥ v := by
      rw [localPnRowWeights_def, hinv_symm]
    rw [hw, Matrix.mulVec_mulVec, hKKinv, Matrix.one_mulVec, dotProduct_comm,
      Matrix.dotProduct_mulVec]
    simp [dotProduct, Matrix.mul_apply, Matrix.vecMul, rowV]
  rw [heq]
  have hblock' : (Matrix.fromBlocks K rowVᵀ rowV
      (Matrix.of fun _ _ : Fin 1 ↦ D2kx (xs n) (xs n))).PosSemidef := by
    rwa [hrowT]
  have hpsd := posSemidef_simpleKrigingPredCov hS hblock'
  have hquad := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec] using hquad

/-- Positive semidefiniteness of the diagonal localised error covariance matrix
$E_{\mathrm{loc}} \succeq 0$ when every stencil variance $e_n \ge 0$. -/
theorem posSemidef_localPnErrorCov {kx Dkx D2kx : Ω_x → Ω_x → ℝ} {xs : ι → Ω_x}
    {loc : ι → Finset ι} (he : ∀ n, 0 ≤ localPnErrorVar kx Dkx D2kx xs (loc n) n) :
    (localPnErrorCov kx Dkx D2kx xs loc).PosSemidef :=
  Matrix.PosSemidef.diagonal he

section FullStencil

variable [Fintype ι]

/-- Full-stencil recovery of $D$: when $\mathrm{loc}(n) = \mathrm{Finset.univ}$ for every node
`n` (the full grid), `localPnDiffMatrix` coincides with the global differentiation matrix
`pnDiffMatrix`. -/
theorem localPnDiffMatrix_univ_eq_pnDiffMatrix (kx Dkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) :
    localPnDiffMatrix kx Dkx xs (fun _ ↦ Finset.univ) = pnDiffMatrix kx Dkx xs := by
  ext n j
  simp only [localPnDiffMatrix_apply, Finset.mem_univ, ↓reduceDIte]
  rw [pnDiffMatrix_row_eq_pnWeight, localPnRowWeights_def, pnWeight_def]
  let e : {x : ι // x ∈ (Finset.univ : Finset ι)} ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hK : stencilGramMatrix kx xs Finset.univ =
      (kernelGramMatrix kx xs).submatrix e e := by
    ext a b; rfl
  have hinv : (stencilGramMatrix kx xs Finset.univ)⁻¹ =
      (kernelGramMatrix kx xs)⁻¹.submatrix e e := by
    rw [hK, Matrix.inv_submatrix_equiv]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hinv, Matrix.submatrix_apply]
  exact e.sum_comp (fun r ↦ (kernelGramMatrix kx xs)⁻¹ r j * Dkx (xs n) (xs r))

/-- Full-stencil recovery of the diagonal of $E$: when $\mathrm{loc}(n) = \mathrm{Finset.univ}$
for every node `n`, `localPnErrorCov` equals the diagonal matrix formed from the diagonal
entries of the global error covariance `pnErrorCov`. -/
theorem localPnErrorCov_univ_eq_diagonal (kx Dkx D2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) :
    localPnErrorCov kx Dkx D2kx xs (fun _ ↦ Finset.univ) =
      Matrix.diagonal (Matrix.diag (pnErrorCov kx Dkx D2kx xs)) := by
  ext i j
  rw [localPnErrorCov_apply, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    rw [Matrix.diag_apply, pnErrorCov_eq_pnCondCov, pnCondCov_def, localPnErrorVar_def]
    congr 1
    let e : {x : ι // x ∈ (Finset.univ : Finset ι)} ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
    have hw : ∀ a : {x : ι // x ∈ (Finset.univ : Finset ι)},
        localPnRowWeights kx Dkx xs Finset.univ i a = pnWeight kx Dkx xs (xs i) (e a) := by
      intro a
      have hrow := congr_fun (congr_fun
        (localPnDiffMatrix_univ_eq_pnDiffMatrix kx Dkx xs) i) (e a)
      simp only [localPnDiffMatrix_apply, Finset.mem_univ, ↓reduceDIte,
        pnDiffMatrix_row_eq_pnWeight] at hrow
      exact hrow
    simp only [dotProduct, Matrix.mulVec, hw, stencilGramMatrix_apply, kernelGramMatrix_apply]
    refine (e.sum_comp (fun a ↦ pnWeight kx Dkx xs (xs i) a *
      ∑ b : {x : ι // x ∈ (Finset.univ : Finset ι)},
        kx (xs a) (xs b.1) * pnWeight kx Dkx xs (xs i) (e b))).trans ?_
    refine Finset.sum_congr rfl fun a _ ↦ congr_arg _ ?_
    exact e.sum_comp (fun b ↦ kx (xs a) (xs b) * pnWeight kx Dkx xs (xs i) b)
  · rfl

/-- Localised RKHS exactness: if the stencil Gram matrix $k_x(x_{\mathrm{loc}(n)},
x_{\mathrm{loc}(n)})$ is invertible, then $(D_{\mathrm{loc}} f(\mathbb{X}))_n =
(\mathcal{D} f)(x_n)$ for every kernel combination $f(z) = \sum_{j \in \mathrm{loc}(n)} c_j
k_x(z, x_j)$ supported on the stencil $\mathrm{loc}(n)$. -/
theorem localPnDiffMatrix_exact_on_stencil_span {kx : Ω_x → Ω_x → ℝ} (Dkx : Ω_x → Ω_x → ℝ)
    (xs : ι → Ω_x) (loc : ι → Finset ι) (n : ι)
    (hunit : IsUnit (stencilGramMatrix kx xs (loc n))) (c : loc n → ℝ) :
    (localPnDiffMatrix kx Dkx xs loc *ᵥ
      (fun i ↦ ∑ j : loc n, c j * kx (xs i) (xs j.1))) n =
      ∑ j : loc n, c j * Dkx (xs n) (xs j.1) := by
  let S := loc n
  have hsum : (localPnDiffMatrix kx Dkx xs loc *ᵥ
      (fun i ↦ ∑ j : loc n, c j * kx (xs i) (xs j.1))) n =
      ∑ a : S, localPnRowWeights kx Dkx xs S n a *
        ∑ b : S, c b * kx (xs a.1) (xs b.1) := by
    simp only [Matrix.mulVec, dotProduct, localPnDiffMatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.sum_coe_sort S (fun a : ι ↦
        (if hj : a ∈ S then localPnRowWeights kx Dkx xs S n ⟨a, hj⟩ else 0) *
          ∑ j : S, c j * kx (xs a) (xs j.1))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [a.2]
    · intro i _ hi
      have hnot : i ∉ loc n := hi
      simp [hnot]
  rw [hsum]
  have hvec : (fun a : S ↦ ∑ b : S, c b * kx (xs a.1) (xs b.1)) =
      stencilGramMatrix kx xs S *ᵥ c := by
    ext a
    simp only [Matrix.mulVec, dotProduct, stencilGramMatrix_apply]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  change dotProduct (localPnRowWeights kx Dkx xs S n)
      (fun a : S ↦ ∑ b : S, c b * kx (xs a.1) (xs b.1)) =
    ∑ j : S, c j * Dkx (xs n) (xs j.1)
  rw [hvec, localPnRowWeights_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ ((stencilGramMatrix kx xs S).isUnit_iff_isUnit_det.mp hunit),
    Matrix.transpose_one, Matrix.one_mulVec]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end FullStencil

end WithDecidableEq

end LocalisedFiniteDifferences

/-! ### 3. Boundary Conditions and Bayesian Probabilistic Numerical Method -/

section BoundaryAndBPNM

variable {Ω_x ι ι_B : Type*}

section BoundaryOperators

variable [Fintype ι]

/-- Full boundary-augmented PNMOL information residual
$r_{\mathrm{full}}(t) = (\dot{U}(t) - F(t, U(t), D U(t) + \xi(t)), \;
(B U(t))|_{\mathbb{X}_B} - g(\mathbb{X}_B) - \vartheta(t))$
combining interior PDE residual and discretised boundary residual. -/
def fullPnmolResidual (F : ℝ → (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (D B : Matrix ι ι ℝ) (bIdx : ι_B → ι) (gB : ι_B → ℝ)
    (t : ℝ) (U dU ξ ϑ : ι → ℝ) : (ι → ℝ) × (ι_B → ℝ) :=
  (fun i ↦ dU i - F t U (D *ᵥ U + ξ) i,
   fun b ↦ (B *ᵥ U) (bIdx b) - gB b - ϑ (bIdx b))

/-- Definitional unfolding of `fullPnmolResidual`. -/
lemma fullPnmolResidual_def (F : ℝ → (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (D B : Matrix ι ι ℝ) (bIdx : ι_B → ι) (gB : ι_B → ℝ)
    (t : ℝ) (U dU ξ ϑ : ι → ℝ) :
    fullPnmolResidual F D B bIdx gB t U dU ξ ϑ =
      (fun i ↦ dU i - F t U (D *ᵥ U + ξ) i,
       fun b ↦ (B *ᵥ U) (bIdx b) - gB b - ϑ (bIdx b)) := rfl

section WithDecidableEqBoundary

variable [DecidableEq ι]

/-- Probabilistic boundary differentiation matrix
$B = (\mathcal{B} k_x)(\mathbb{X}, \mathbb{X})\, k_x(\mathbb{X}, \mathbb{X})^{-1}$. -/
def pnBoundaryMatrix (kx Bkx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) : Matrix ι ι ℝ :=
  pnDiffMatrix kx Bkx xs

/-- Probabilistic boundary discretisation error covariance
$R = (\mathcal{B}^2 k_x)(\mathbb{X}, \mathbb{X}) - B\, k_x(\mathbb{X}, \mathbb{X})\, B^\top$. -/
def pnBoundaryErrorCov (kx Bkx B2kx : Ω_x → Ω_x → ℝ) (xs : ι → Ω_x) : Matrix ι ι ℝ :=
  pnErrorCov kx Bkx B2kx xs

/-- For Dirichlet boundary conditions ($\mathcal{B} = \mathrm{id}$, so $\mathcal{B} k_x = k_x$)
with invertible Gram matrix $k_x(\mathbb{X}, \mathbb{X})$, the boundary differentiation matrix is
the identity $B = I$. -/
theorem pnBoundaryMatrix_dirichlet {kx : Ω_x → Ω_x → ℝ} (xs : ι → Ω_x)
    (hunit : IsUnit (kernelGramMatrix kx xs)) :
    pnBoundaryMatrix kx kx xs = 1 := by
  rw [pnBoundaryMatrix, pnDiffMatrix_def]
  exact Matrix.mul_nonsing_inv _ ((kernelGramMatrix kx xs).isUnit_iff_isUnit_det.mp hunit)

/-- For Dirichlet boundary conditions ($\mathcal{B} = \mathrm{id}$, so $\mathcal{B} k_x =
\mathcal{B}^2 k_x = k_x$) with invertible Gram matrix $k_x(\mathbb{X}, \mathbb{X})$, the boundary
error covariance vanishes identically: $R = 0$. -/
theorem pnBoundaryErrorCov_dirichlet {kx : Ω_x → Ω_x → ℝ} (xs : ι → Ω_x)
    (hunit : IsUnit (kernelGramMatrix kx xs)) :
    pnBoundaryErrorCov kx kx kx xs = 0 := by
  rw [pnBoundaryErrorCov, pnErrorCov_def, ← pnBoundaryMatrix,
    pnBoundaryMatrix_dirichlet xs hunit, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
    sub_self]

end WithDecidableEqBoundary

end BoundaryOperators

/-- Cockayne et al. (2019) Bayesian Probabilistic Numerical Method (BPNM) condition:
for a prior measure `μ₀` on state space `X`, measurable information operator `info : X → Y`,
quantity of interest `qoi : X → Z`, Markov belief-update kernel `beliefUpdate : Y → Measure X`,
and target posterior family `post : Y → Measure Z`, `beliefUpdate` restricts/conditions `μ₀`
consistently (`∀ y, (beliefUpdate y).map info = Measure.dirac y` and disintegrates `μ₀`), and
pushing `beliefUpdate y` forward through `qoi` yields `post y`. -/
def IsBayesianPNMethod {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ₀ : Measure X) (info : X → Y) (qoi : X → Z)
    (beliefUpdate : Y → Measure X) (post : Y → Measure Z) : Prop :=
  Measurable info ∧ Measurable qoi ∧
    (∀ y, IsProbabilityMeasure (beliefUpdate y)) ∧
    (∀ y, (beliefUpdate y).map info = Measure.dirac y) ∧
    (∀ y, (beliefUpdate y).map qoi = post y) ∧
    (∀ s : Set X, MeasurableSet s → ∫⁻ y, beliefUpdate y s ∂(μ₀.map info) = μ₀ s)

/-- **Proposition 4 (`sec:bpnm`)**: The probabilistic numerical discretisation of
$(\mathcal{D} u_x)(\mathbb{X})$ via $D = W_{\mathbb{X}}(\mathbb{X})$ and
$E = \hat{k}(\mathbb{X}, \mathbb{X})$ is a Bayesian probabilistic numerical method in the sense
of Cockayne et al. (2019): on the joint state space
$X = \mathrm{EuclideanSpace}\;\mathbb{R}\;\iota \times \mathrm{EuclideanSpace}\;\mathbb{R}\;\iota$
with prior $\mu_0 = \mu_{\mathrm{grid}}.\mathrm{bind}\; B$, information operator
$\mathcal{I}(u, v) = u$, quantity of interest $Q(u, v) = v$, and Gaussian conditioning belief
update $B(y) = \mathrm{dirac}(y) \otimes \mathcal{N}(D y, \gamma^2 E)$ (for $E \succeq 0$),
every updated belief concentrates on $\{u = y\}$, disintegrates $\mu_0$, and pushes forward
under $Q$ to $\mathcal{N}(D y, \gamma^2 E)$. -/
theorem pnDiscretisation_isBayesianPNMethod [Fintype ι] [DecidableEq ι]
    {kx : Ω_x → Ω_x → ℝ} (Dkx D2kx : Ω_x → Ω_x → ℝ)
    (xs : ι → Ω_x) (γ : ℝ)
    (hE : (pnErrorCov kx Dkx D2kx xs).PosSemidef)
    (μ_grid : Measure (EuclideanSpace ℝ ι)) :
    let beliefUpdate : EuclideanSpace ℝ ι →
        Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
      fun y ↦ (Measure.dirac y).prod
        (multivariateGaussian ((pnDiffMatrix kx Dkx xs).toEuclideanLin y)
          (γ ^ 2 • pnErrorCov kx Dkx D2kx xs))
    IsBayesianPNMethod (μ_grid.bind beliefUpdate) Prod.fst Prod.snd beliefUpdate
      (fun y : EuclideanSpace ℝ ι ↦
        multivariateGaussian ((pnDiffMatrix kx Dkx xs).toEuclideanLin y)
          (γ ^ 2 • pnErrorCov kx Dkx D2kx xs)) := by
  have _ : (γ ^ 2 • pnErrorCov kx Dkx D2kx xs).PosSemidef := hE.smul (sq_nonneg γ)
  let D := pnDiffMatrix kx Dkx xs
  let covMat := γ ^ 2 • pnErrorCov kx Dkx D2kx xs
  let beliefUpdate : EuclideanSpace ℝ ι →
      Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    fun y ↦ (Measure.dirac y).prod (multivariateGaussian (D.toEuclideanLin y) covMat)
  have hbu_meas : AEMeasurable beliefUpdate μ_grid := by
    have hcov_psd : covMat.PosSemidef := hE.smul (sq_nonneg γ)
    have hD_meas : Measurable (fun y : EuclideanSpace ℝ ι ↦ D.toEuclideanLin y) :=
      (D.toEuclideanLin.toContinuousLinearMap).measurable
    have hbu_eq : beliefUpdate = fun y ↦
        (multivariateGaussian 0 covMat).map (fun z ↦ (y, D.toEuclideanLin y + z)) := by
      funext y
      have hshift : multivariateGaussian (D.toEuclideanLin y) covMat =
          (multivariateGaussian 0 covMat).map (fun z ↦ D.toEuclideanLin y + z) := by
        simpa [add_comm] using
          (TauCeti.Probability.map_add_smul_multivariateGaussian
            (0 : EuclideanSpace ℝ ι) hcov_psd (D.toEuclideanLin y) 1).symm
      rw [show beliefUpdate y =
          (Measure.dirac y).prod (multivariateGaussian (D.toEuclideanLin y) covMat) from rfl,
        Measure.dirac_prod, hshift, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hbu_eq]
    refine (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_).aemeasurable
    have hmap_apply : (fun y ↦
        ((multivariateGaussian 0 covMat).map (fun z ↦ (y, D.toEuclideanLin y + z))) s) =
        fun y ↦ ∫⁻ z, Set.indicator s (fun _ ↦ (1 : ENNReal))
          (y, D.toEuclideanLin y + z) ∂(multivariateGaussian 0 covMat) := by
      funext y
      rw [Measure.map_apply (by fun_prop) hs, ← lintegral_indicator_one (hs.preimage (by fun_prop))]
      rfl
    rw [hmap_apply]
    have hjoint : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        Set.indicator s (fun _ ↦ (1 : ENNReal)) (p.1, D.toEuclideanLin p.1 + p.2)) :=
      (measurable_const.indicator hs).comp (by fun_prop)
    exact hjoint.lintegral_prod_right'
  have hmap_fst : (μ_grid.bind beliefUpdate).map Prod.fst = μ_grid := by
    rw [Measure.map_bind hbu_meas measurable_fst.aemeasurable]
    have hcongr : (fun y ↦ (beliefUpdate y).map Prod.fst) = fun y ↦ Measure.dirac y := by
      funext y; simp [beliefUpdate, Measure.map_fst_prod]
    rw [hcongr, Measure.bind_dirac]
  refine ⟨measurable_fst, measurable_snd, fun y ↦ inferInstance,
    fun y ↦ by simp [Measure.map_fst_prod],
    fun y ↦ by simp [Measure.map_snd_prod],
    fun s hs ↦ ?_⟩
  rw [hmap_fst, Measure.bind_apply hs hbu_meas]

end BoundaryAndBPNM

end Papers.arxiv_2110_11847
