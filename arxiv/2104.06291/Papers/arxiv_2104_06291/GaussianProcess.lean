module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akil Narayan, Liang Yan, Tao Zhou, "Optimal
   design for kernel interpolation: applications to uncertainty quantification",
   arXiv:2104.06291, https://arxiv.org/abs/2104.06291. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Covariance
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Papers.arxiv_2104_06291.KernelInterpolation
public import Papers.arxiv_2104_06291.GradientHermite

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Simple Kriging and Gradient-Enhanced Gaussian Process Covariance

This module formalizes Appendices A and B (lines 585–651) of Akil Narayan, Liang Yan, and Tao
Zhou, *Optimal design for kernel interpolation: applications to uncertainty quantification*
(`arXiv:2104.06291`), establishing the exact equivalence between simple kriging / Gaussian process
regression and radial basis function (RBF) kernel interpolation, canonical bridges to
`ProbabilityTheory.IsMeanCovGaussianProcess`, `ProbabilityTheory.covariance`, and
`ProbabilityTheory.simpleKrigingMean`, as well as the equivalence between gradient-enhanced
Gaussian process covariance matrices and Hermite RBF design matrices. Concrete stationary
Gaussian process witnesses are provided in `Papers.arxiv_2104_06291.GaussianProcessWitness`.

## Main declarations

* **Appendix A (`\label{app: GP}`, `\eqref{gpeq}`, simple kriging, BLUE uniqueness & RBF
  equivalence)**:
  `ZeroMeanSecondOrderField`, `ZeroMeanSecondOrderField.ofIsMeanCovGaussianProcess`,
  `fieldCov`, `fieldCov_def`, `fieldCov_integrable`, `fieldCov_symm`, `fieldCov_self_nonneg`,
  `fieldCov_eq_covariance`, `fieldCov_ofIsMeanCovGaussianProcess`, `linearPredictor`,
  `linearPredictor_def`, `memLp_linearPredictor`, `integral_linearPredictor_eq_zero`,
  `krigingMSPE`, `krigingMSPE_def`, `krigingMSPE_nonneg`, `krigingMSPE_eq_quadratic`,
  `simpleKrigingWeights`, `simpleKrigingWeights_def`, `simpleKrigingPredictor`,
  `simpleKrigingPredictor_def`, `mulVec_simpleKrigingWeights`,
  `mulVec_eq_iff_eq_simpleKrigingWeights`, `fieldCovMatrix_isSymm`, `krigingMSPE_eq_min_add_quad`,
  `krigingMSPE_simpleKrigingWeights`, `simpleKrigingWeights_mspe_le`, `krigingMSPE_eq_min_iff`,
  `simpleKrigingPredictor_eq_simpleKrigingMean`, `simpleKrigingPredictor_eq_rbfInterpolant`,
  `simpleKrigingPredictor_field_eq_rbfInterpolant`.
* **Appendix B (`\label{app: ge-GP}`, derivative covariance identities & Hermite equivalence)**:
  `HasLocGradDomination`, `hasLocGradDomination_def`, `hasDerivAt_integral_field_mul`,
  `integral_fderiv_apply_eq_zero`, `fieldCov_stationary`, `integral_field_mul_fderiv_right`,
  `integral_fderiv_left_mul_field`, `integral_fderiv_left_mul_fderiv_right`, `gegpCovBlock`,
  `gegpCovBlock_zero_zero`, `gegpCovBlock_zero_succ`, `gegpCovBlock_succ_zero`,
  `gegpCovBlock_succ_succ`, `gegpCovMatrix`, `gegpCovMatrix_apply`, `gegpCovMatrixFlat`,
  `gegpCovMatrixFlat_def`, `gegpCovMatrix_isSymm`, `gegpCovMatrixFlat_isSymm`,
  `gegpCovMatrix_entry_eq_cov`, `gegpCovMatrix_entry_eq_covariance`,
  `gegpCovMatrix_posSemidef_of_stationary`, `gegpCovMatrix_eq_hermiteDesignMatrix`,
  `gegpCovMatrixFlat_eq_hermiteDesignMatrixFlat`.

## Source correspondence

`main-arxiv.tex` (`arXiv:2104.06291`):
* Lines 590–594 (linear predictors & Gaussian process realization): `ZeroMeanSecondOrderField`,
  `ZeroMeanSecondOrderField.ofIsMeanCovGaussianProcess`, `linearPredictor`,
  `integral_linearPredictor_eq_zero`.
* Lines 597–612 (`\eqref{gpeq}`, simple kriging linear system, uniqueness & BLUE optimality):
  `fieldCov`, `fieldCov_eq_covariance`, `krigingMSPE`, `krigingMSPE_eq_quadratic`,
  `simpleKrigingWeights`, `simpleKrigingPredictor`, `mulVec_simpleKrigingWeights`,
  `mulVec_eq_iff_eq_simpleKrigingWeights`, `krigingMSPE_simpleKrigingWeights`,
  `simpleKrigingWeights_mspe_le`, `krigingMSPE_eq_min_iff`,
  `simpleKrigingPredictor_eq_simpleKrigingMean`.
* Lines 614–615 (equivalence between simple kriging and RBF interpolant):
  `simpleKrigingPredictor_eq_rbfInterpolant`, `simpleKrigingPredictor_field_eq_rbfInterpolant`.
* Lines 621–648 (gradient-enhanced GP covariance block matrix $\mathbf{K}$ and derivative
  covariances): `integral_fderiv_apply_eq_zero`, `fieldCov_stationary`,
  `integral_field_mul_fderiv_right`, `integral_fderiv_left_mul_field`,
  `integral_fderiv_left_mul_fderiv_right`, `gegpCovBlock`, `gegpCovMatrix`,
  `gegpCovMatrix_isSymm`, `gegpCovMatrix_entry_eq_cov`, `gegpCovMatrix_entry_eq_covariance`.
* Line 650 (identity $\mathbf{K} = \mathbf{B}$ when $\phi$ coincides with $\Phi$):
  `gegpCovMatrix_eq_hermiteDesignMatrix`, `gegpCovMatrixFlat_eq_hermiteDesignMatrixFlat`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Topology InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2104_06291

/-! ### 1. Zero-Mean Second-Order Random Fields and Simple Kriging (Appendix A) -/

section SimpleKriging

/-- A zero-mean second-order random field $\{Y(Z) : Z \in I_Z\}$ over a probability space
$(\Omega, \mathcal{F}, \mathbb{P})$ (Appendix A, lines 590–597 of `arXiv:2104.06291`). -/
structure ZeroMeanSecondOrderField (I_Z : Type*) (Ω : Type*) [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] where
  /-- Sample-path evaluation $Y(z, \omega)$. -/
  Y : I_Z → Ω → ℝ
  /-- Finite second moment $Y(z) \in L^2(\mathbb{P})$ at every index $z \in I_Z$. -/
  memLp : ∀ z : I_Z, MemLp (Y z) 2 (ℙ : Measure Ω)
  /-- Zero mean $\mathbb{E}[Y(z)] = 0$ at every index $z \in I_Z$. -/
  mean_zero : ∀ z : I_Z, ∫ ω, Y z ω ∂(ℙ : Measure Ω) = 0

instance {I_Z Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] :
    CoeFun (ZeroMeanSecondOrderField I_Z Ω) (fun _ ↦ I_Z → Ω → ℝ) where
  coe F := F.Y

/-- Pointwise evaluation of a `ZeroMeanSecondOrderField`. -/
@[simp]
theorem zeroMeanSecondOrderField_coe_mk {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (Y : I_Z → Ω → ℝ)
    (hmem : ∀ z : I_Z, MemLp (Y z) 2 (ℙ : Measure Ω))
    (hmean : ∀ z : I_Z, ∫ ω, Y z ω ∂(ℙ : Measure Ω) = 0) (z : I_Z) (ω : Ω) :
    (ZeroMeanSecondOrderField.mk Y hmem hmean) z ω = Y z ω :=
  rfl

/-- Covariance kernel $K(x, y) = \mathrm{Cov}(Y(x), Y(y)) = \mathbb{E}[Y(x) Y(y)]$ of a
zero-mean second-order random field (line 597 of `arXiv:2104.06291`). -/
noncomputable def fieldCov {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField I_Z Ω) (x y : I_Z) : ℝ :=
  ∫ ω, Y x ω * Y y ω ∂(ℙ : Measure Ω)

/-- Definitional unfolding of `fieldCov`. -/
theorem fieldCov_def {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField I_Z Ω) (x y : I_Z) :
    fieldCov Y x y = ∫ ω, Y x ω * Y y ω ∂(ℙ : Measure Ω) :=
  rfl

/-- Product integrability $\omega \mapsto Y(x, \omega) Y(y, \omega) \in L^1(\mathbb{P})$ for a
second-order random field. -/
theorem fieldCov_integrable {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField I_Z Ω) (x y : I_Z) :
    Integrable (fun ω ↦ Y x ω * Y y ω) (ℙ : Measure Ω) :=
  (Y.memLp x).integrable_mul (Y.memLp y)

/-- Symmetry of the field covariance kernel: $K(x, y) = K(y, x)$. -/
theorem fieldCov_symm {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField I_Z Ω) (x y : I_Z) :
    fieldCov Y x y = fieldCov Y y x := by
  simp only [fieldCov_def, mul_comm]

/-- Nonnegativity of the diagonal covariance (variance): $K(x, x) \ge 0$. -/
theorem fieldCov_self_nonneg {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField I_Z Ω) (x : I_Z) :
    0 ≤ fieldCov Y x x :=
  integral_nonneg fun ω ↦ mul_self_nonneg (Y x ω)

/-- Agreement between `fieldCov` and `ProbabilityTheory.covariance` for any zero-mean
second-order random field. -/
theorem fieldCov_eq_covariance {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField I_Z Ω) (x y : I_Z) :
    fieldCov Y x y = ProbabilityTheory.covariance (Y x) (Y y) (ℙ : Measure Ω) := by
  rw [ProbabilityTheory.covariance_eq_sub (Y.memLp x) (Y.memLp y), Y.mean_zero x, Y.mean_zero y,
    zero_mul, sub_zero, fieldCov_def]
  rfl

/-- Every zero-mean Gaussian process `ProbabilityTheory.IsMeanCovGaussianProcess X 0 K ℙ`
canonically induces a `ZeroMeanSecondOrderField`. -/
noncomputable def ZeroMeanSecondOrderField.ofIsMeanCovGaussianProcess
    {I_Z Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : I_Z → Ω → ℝ} {K : I_Z → I_Z → ℝ}
    (hX : ProbabilityTheory.IsMeanCovGaussianProcess X 0 K (ℙ : Measure Ω)) :
    ZeroMeanSecondOrderField I_Z Ω where
  Y := X
  memLp z := by
    have hlaw := hX.hasLaw_eval z
    have hgauss : MemLp (id : ℝ → ℝ) 2 (Measure.map (X z) (ℙ : Measure Ω)) := by
      rw [hlaw.map_eq]
      exact memLp_id_gaussianReal' 2 (by simp)
    exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp hgauss
  mean_zero z := hX.integral_eq z

/-- The field covariance of `ZeroMeanSecondOrderField.ofIsMeanCovGaussianProcess hX` coincides
with the prescribed covariance kernel `K`. -/
theorem fieldCov_ofIsMeanCovGaussianProcess
    {I_Z Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : I_Z → Ω → ℝ} {K : I_Z → I_Z → ℝ}
    (hX : ProbabilityTheory.IsMeanCovGaussianProcess X 0 K (ℙ : Measure Ω))
    (x y : I_Z) :
    fieldCov (ZeroMeanSecondOrderField.ofIsMeanCovGaussianProcess hX) x y = K x y := by
  rw [fieldCov_eq_covariance]
  exact hX.covariance_eq x y

private theorem memLp_sum_of_mem {ι Ω : Type*} [MeasureSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 (ℙ : Measure Ω)) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 (ℙ : Measure Ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_mem : MemLp (f a) 2 (ℙ : Measure Ω) := hf a (Finset.mem_insert_self a s)
    have hs_mem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 (ℙ : Measure Ω) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact ha_mem.add hs_mem

private theorem integrable_sum_of_mem {ι Ω : Type*} [MeasureSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) (ℙ : Measure Ω)) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) (ℙ : Measure Ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) (ℙ : Measure Ω) := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) (ℙ : Measure Ω) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact ha_int.add hs_int

private theorem integral_sum_of_mem {ι Ω : Type*} [MeasureSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) (ℙ : Measure Ω)) :
    ∫ ω, ∑ i ∈ s, f i ω ∂(ℙ : Measure Ω) = ∑ i ∈ s, ∫ ω, f i ω ∂(ℙ : Measure Ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) (ℙ : Measure Ω) := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) (ℙ : Measure Ω) :=
      integrable_sum_of_mem s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq, integral_add ha_int hs_int, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Linear predictor $\hat{Y}(Z) = \sum_{i=1}^N w_i Y(z_i)$ formed from observations at nodes
$z_1, \ldots, z_N$ (line 592 of `arXiv:2104.06291`). -/
def linearPredictor {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (w : Fin N → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin N, w i * Y (z i) ω

/-- Definitional unfolding of `linearPredictor`. -/
theorem linearPredictor_def {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (w : Fin N → ℝ) (ω : Ω) :
    linearPredictor Y z w ω = ∑ i : Fin N, w i * Y (z i) ω :=
  rfl

/-- Every linear predictor belongs to $L^2(\mathbb{P})$. -/
theorem memLp_linearPredictor {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (w : Fin N → ℝ) :
    MemLp (linearPredictor Y z w) 2 (ℙ : Measure Ω) :=
  memLp_sum_of_mem Finset.univ (fun i ω ↦ w i * Y (z i) ω) fun i _ ↦
    (Y.memLp (z i)).const_mul (w i)

/-- Every linear predictor is unbiased for a zero-mean field:
$\mathbb{E}[\sum_{i=1}^N w_i Y(z_i)] = 0 = \mathbb{E}[Y(Z)]$ (line 597 of `arXiv:2104.06291`). -/
theorem integral_linearPredictor_eq_zero {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (w : Fin N → ℝ) :
    ∫ ω, linearPredictor Y z w ω ∂(ℙ : Measure Ω) = 0 := by
  simp only [linearPredictor_def]
  rw [integral_sum_of_mem Finset.univ (fun i ω ↦ w i * Y (z i) ω) fun i _ ↦
    ((Y.memLp (z i)).integrable (by norm_num)).const_mul (w i)]
  simp [integral_const_mul, Y.mean_zero]

/-- Mean-squared prediction error (MSPE)
$\mathbb{E}[(Y(Z) - \sum_{i=1}^N w_i Y(z_i))^2]$ of a linear predictor at target $Z \in I_Z$. -/
noncomputable def krigingMSPE {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (Z : I_Z) (w : Fin N → ℝ) : ℝ :=
  ∫ ω, (Y Z ω - linearPredictor Y z w ω) ^ 2 ∂(ℙ : Measure Ω)

/-- Definitional unfolding of `krigingMSPE`. -/
theorem krigingMSPE_def {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (Z : I_Z) (w : Fin N → ℝ) :
    krigingMSPE Y z Z w = ∫ ω, (Y Z ω - linearPredictor Y z w ω) ^ 2 ∂(ℙ : Measure Ω) :=
  rfl

/-- Nonnegativity of the mean-squared prediction error. -/
theorem krigingMSPE_nonneg {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (Z : I_Z) (w : Fin N → ℝ) :
    0 ≤ krigingMSPE Y z Z w :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- **Quadratic expansion of the kriging MSPE**:
$$\mathbb{E}[(Y(Z) - \sum_{i=1}^N w_i Y(z_i))^2] = K(Z, Z) - 2 w^T k_Z + w^T C w$$
where $C_{ij} = K(z_i, z_j)$ and $(k_Z)_i = K(Z, z_i)$. -/
theorem krigingMSPE_eq_quadratic {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (Z : I_Z) (w : Fin N → ℝ) :
    krigingMSPE Y z Z w =
      fieldCov Y Z Z - 2 * dotProduct w (fun i ↦ fieldCov Y Z (z i)) +
        dotProduct w ((Matrix.of fun i j ↦ fieldCov Y (z i) (z j)) *ᵥ w) := by
  let f1 : Ω → ℝ := fun ω ↦ Y Z ω * Y Z ω
  let f2 : Ω → ℝ := fun ω ↦ 2 * ∑ i : Fin N, w i * (Y Z ω * Y (z i) ω)
  let f3 : Ω → ℝ := fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, w i * (w j * (Y (z i) ω * Y (z j) ω))
  have hint_self : Integrable f1 (ℙ : Measure Ω) := fieldCov_integrable Y Z Z
  have hint_cross : Integrable f2 (ℙ : Measure Ω) :=
    (integrable_sum_of_mem Finset.univ (fun i ω ↦ w i * (Y Z ω * Y (z i) ω)) fun i _ ↦
      (fieldCov_integrable Y Z (z i)).const_mul (w i)).const_mul 2
  have hint_quad : Integrable f3 (ℙ : Measure Ω) :=
    integrable_sum_of_mem Finset.univ
      (fun i ω ↦ ∑ j : Fin N, w i * (w j * (Y (z i) ω * Y (z j) ω))) fun i _ ↦
        integrable_sum_of_mem Finset.univ
          (fun j ω ↦ w i * (w j * (Y (z i) ω * Y (z j) ω))) fun j _ ↦
            ((fieldCov_integrable Y (z i) (z j)).const_mul (w j)).const_mul (w i)
  have hpoint : (fun ω ↦ (Y Z ω - linearPredictor Y z w ω) ^ 2) = fun ω ↦ (f1 ω - f2 ω) + f3 ω := by
    ext ω
    simp only [f1, f2, f3, linearPredictor_def, sq]
    have h1 : (∑ i : Fin N, w i * Y (z i) ω) * Y Z ω =
        ∑ i : Fin N, w i * (Y Z ω * Y (z i) ω) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : Y Z ω * ∑ i : Fin N, w i * Y (z i) ω =
        ∑ i : Fin N, w i * (Y Z ω * Y (z i) ω) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 : (∑ i : Fin N, w i * Y (z i) ω) * ∑ j : Fin N, w j * Y (z j) ω =
        ∑ i : Fin N, ∑ j : Fin N, w i * (w j * (Y (z i) ω * Y (z j) ω)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc (Y Z ω - ∑ i : Fin N, w i * Y (z i) ω) * (Y Z ω - ∑ i : Fin N, w i * Y (z i) ω)
        = Y Z ω * Y Z ω - Y Z ω * (∑ i : Fin N, w i * Y (z i) ω) -
            (∑ i : Fin N, w i * Y (z i) ω) * Y Z ω +
            (∑ i : Fin N, w i * Y (z i) ω) * (∑ j : Fin N, w j * Y (z j) ω) := by ring
      _ = Y Z ω * Y Z ω - 2 * ∑ i : Fin N, w i * (Y Z ω * Y (z i) ω) +
            ∑ i : Fin N, ∑ j : Fin N, w i * (w j * (Y (z i) ω * Y (z j) ω)) := by
          rw [h1, h2, h3]
          ring
  rw [krigingMSPE_def, hpoint,
    integral_add (f := fun ω ↦ f1 ω - f2 ω) (g := f3) (hint_self.sub hint_cross) hint_quad,
    integral_sub (f := f1) (g := f2) hint_self hint_cross]
  congr 1
  · congr 1
    dsimp only [f2]
    rw [integral_const_mul, integral_sum_of_mem Finset.univ
      (fun i ω ↦ w i * (Y Z ω * Y (z i) ω)) fun i _ ↦
        (fieldCov_integrable Y Z (z i)).const_mul (w i)]
    simp only [dotProduct, integral_const_mul, fieldCov_def]
  · dsimp only [f3]
    rw [integral_sum_of_mem Finset.univ
      (fun i ω ↦ ∑ j : Fin N, w i * (w j * (Y (z i) ω * Y (z j) ω))) fun i _ ↦
        integrable_sum_of_mem Finset.univ
          (fun j ω ↦ w i * (w j * (Y (z i) ω * Y (z j) ω))) fun j _ ↦
            ((fieldCov_integrable Y (z i) (z j)).const_mul (w j)).const_mul (w i)]
    simp only [dotProduct, mulVec, Matrix.of_apply, fieldCov_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_of_mem Finset.univ
      (fun j ω ↦ w i * (w j * (Y (z i) ω * Y (z j) ω))) fun j _ ↦
        ((fieldCov_integrable Y (z i) (z j)).const_mul (w j)).const_mul (w i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    ring

/-- Simple kriging weight vector $\omega(Z) = K(\Xi, \Xi)^{-1} K(Z, \Xi)^T$ (lines 600–609 of
`arXiv:2104.06291`). -/
noncomputable def simpleKrigingWeights {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    (kZ : Fin N → ℝ) : Fin N → ℝ :=
  C⁻¹ *ᵥ kZ

/-- Definitional unfolding of `simpleKrigingWeights`. -/
theorem simpleKrigingWeights_def {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    (kZ : Fin N → ℝ) :
    simpleKrigingWeights C kZ = C⁻¹ *ᵥ kZ :=
  rfl

/-- Simple kriging predictor $\hat{f}(Z) = \omega(Z)^T \mathbf{u}$ (`\eqref{gpeq}`, line 611 of
`arXiv:2104.06291`). -/
noncomputable def simpleKrigingPredictor {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    (kZ : Fin N → ℝ) (u : Fin N → ℝ) : ℝ :=
  dotProduct (simpleKrigingWeights C kZ) u

/-- Definitional unfolding of `simpleKrigingPredictor`. -/
theorem simpleKrigingPredictor_def {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    (kZ : Fin N → ℝ) (u : Fin N → ℝ) :
    simpleKrigingPredictor C kZ u = dotProduct (simpleKrigingWeights C kZ) u :=
  rfl

/-- Simple kriging linear system $K(\Xi, \Xi) \omega(Z) = K(Z, \Xi)^T$ when $K(\Xi, \Xi)$ is
positive definite (line 609 of `arXiv:2104.06291`). -/
theorem mulVec_simpleKrigingWeights {N : ℕ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hC : C.PosDef) (kZ : Fin N → ℝ) :
    C *ᵥ simpleKrigingWeights C kZ = kZ := by
  rw [simpleKrigingWeights_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit),
    Matrix.one_mulVec]

/-- Uniqueness of the simple kriging linear system solution when $C$ is positive definite
(Appendix A, line 599 of `arXiv:2104.06291`): $C w = k_Z \iff w = C^{-1} k_Z$. -/
theorem mulVec_eq_iff_eq_simpleKrigingWeights {N : ℕ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hC : C.PosDef) (kZ w : Fin N → ℝ) :
    C *ᵥ w = kZ ↔ w = simpleKrigingWeights C kZ := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ mulVec_simpleKrigingWeights hC kZ⟩
  rw [simpleKrigingWeights_def, ← hw, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit),
    Matrix.one_mulVec]

/-- Symmetry of the sample covariance matrix $C_{ij} = K(z_i, z_j)$. -/
theorem fieldCovMatrix_isSymm {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) :
    (Matrix.of fun i j ↦ fieldCov Y (z i) (z j)).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [fieldCov_symm]

/-- **Orthogonal decomposition of kriging MSPE around simple kriging weights**:
when $C = (K(z_i, z_j))_{i,j}$ is positive definite, for every weight vector $w \in \mathbb{R}^N$,
$$\mathrm{MSPE}(w) = \bigl(K(Z, Z) - k_Z^T C^{-1} k_Z\bigr) + (w - w^*)^T C (w - w^*)$$
where $w^* = C^{-1} k_Z$. -/
theorem krigingMSPE_eq_min_add_quad {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (Z : I_Z)
    (hC : (Matrix.of fun i j ↦ fieldCov Y (z i) (z j)).PosDef) (w : Fin N → ℝ) :
    let C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ fieldCov Y (z i) (z j)
    let kZ : Fin N → ℝ := fun i ↦ fieldCov Y Z (z i)
    let wStar : Fin N → ℝ := simpleKrigingWeights C kZ
    krigingMSPE Y z Z w =
      (fieldCov Y Z Z - dotProduct kZ (C⁻¹ *ᵥ kZ)) +
        dotProduct (w - wStar) (C *ᵥ (w - wStar)) := by
  intro C kZ wStar
  have hsymm : C.IsSymm := fieldCovMatrix_isSymm Y z
  have hCwStar : C *ᵥ wStar = kZ := mulVec_simpleKrigingWeights hC kZ
  have hsymm_bilinear : ∀ u v : Fin N → ℝ, dotProduct u (C *ᵥ v) = dotProduct v (C *ᵥ u) := by
    intro u v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]
  have hwkZ : dotProduct w kZ = dotProduct wStar (C *ᵥ w) := by
    rw [← hCwStar, hsymm_bilinear]
  have hwStarkZ : dotProduct wStar kZ = dotProduct kZ (C⁻¹ *ᵥ kZ) := by
    rw [dotProduct_comm]
    rfl
  have hwStarkZ' : dotProduct wStar (C *ᵥ wStar) = dotProduct kZ (C⁻¹ *ᵥ kZ) := by
    rw [hCwStar, hwStarkZ]
  have hquad_diff : dotProduct (w - wStar) (C *ᵥ (w - wStar)) =
      dotProduct w (C *ᵥ w) - 2 * dotProduct wStar (C *ᵥ w) + dotProduct wStar (C *ᵥ wStar) := by
    simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_neg, add_dotProduct, neg_dotProduct]
    have hcross : dotProduct wStar (C *ᵥ w) = dotProduct w (C *ᵥ wStar) := hsymm_bilinear wStar w
    linarith
  rw [krigingMSPE_eq_quadratic Y z Z w]
  change fieldCov Y Z Z - 2 * dotProduct w kZ + dotProduct w (C *ᵥ w) =
    (fieldCov Y Z Z - dotProduct kZ (C⁻¹ *ᵥ kZ)) + dotProduct (w - wStar) (C *ᵥ (w - wStar))
  rw [hquad_diff, hwkZ, hwStarkZ']
  ring

/-- **Exact minimum MSPE of simple kriging**:
$$\mathrm{MSPE}(C^{-1} k_Z) = K(Z, Z) - k_Z^T C^{-1} k_Z.$$ -/
theorem krigingMSPE_simpleKrigingWeights {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (Z : I_Z)
    (hC : (Matrix.of fun i j ↦ fieldCov Y (z i) (z j)).PosDef) :
    let C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ fieldCov Y (z i) (z j)
    let kZ : Fin N → ℝ := fun i ↦ fieldCov Y Z (z i)
    krigingMSPE Y z Z (simpleKrigingWeights C kZ) =
      fieldCov Y Z Z - dotProduct kZ (C⁻¹ *ᵥ kZ) := by
  intro C kZ
  rw [krigingMSPE_eq_min_add_quad Y z Z hC (simpleKrigingWeights C kZ)]
  dsimp only [C, kZ]
  simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero]

/-- **BLUE optimality of simple kriging weights** (lines 597–609 of `arXiv:2104.06291`):
when $C = (K(z_i, z_j))_{i,j}$ is positive definite, the simple kriging weights $C^{-1} k_Z$
minimize the mean-squared prediction error among all linear predictors $w \in \mathbb{R}^N$. -/
theorem simpleKrigingWeights_mspe_le {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (Z : I_Z)
    (hC : (Matrix.of fun i j ↦ fieldCov Y (z i) (z j)).PosDef) (w : Fin N → ℝ) :
    let C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ fieldCov Y (z i) (z j)
    let kZ : Fin N → ℝ := fun i ↦ fieldCov Y Z (z i)
    krigingMSPE Y z Z (simpleKrigingWeights C kZ) ≤ krigingMSPE Y z Z w := by
  intro C kZ
  rw [krigingMSPE_eq_min_add_quad Y z Z hC w, krigingMSPE_simpleKrigingWeights Y z Z hC]
  have hpsd : 0 ≤ dotProduct (w - simpleKrigingWeights C kZ)
      (C *ᵥ (w - simpleKrigingWeights C kZ)) := by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC.posSemidef).2
      (w - simpleKrigingWeights C kZ)
    simpa using h0
  linarith

/-- **Strict BLUE uniqueness of simple kriging weights** (Appendix A, lines 597–609 of
`arXiv:2104.06291`): when $C$ is positive definite, $w$ achieves the minimum MSPE if and only if
$w = C^{-1} k_Z$. -/
theorem krigingMSPE_eq_min_iff {I_Z Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {N : ℕ}
    (Y : ZeroMeanSecondOrderField I_Z Ω) (z : Fin N → I_Z) (Z : I_Z)
    (hC : (Matrix.of fun i j ↦ fieldCov Y (z i) (z j)).PosDef) (w : Fin N → ℝ) :
    let C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ fieldCov Y (z i) (z j)
    let kZ : Fin N → ℝ := fun i ↦ fieldCov Y Z (z i)
    krigingMSPE Y z Z w = krigingMSPE Y z Z (simpleKrigingWeights C kZ) ↔
      w = simpleKrigingWeights C kZ := by
  intro C kZ
  refine ⟨fun hmin ↦ ?_, fun hw ↦ hw ▸ rfl⟩
  rw [krigingMSPE_eq_min_add_quad Y z Z hC w, krigingMSPE_simpleKrigingWeights Y z Z hC] at hmin
  by_contra hne
  have hpos : 0 < dotProduct (w - simpleKrigingWeights C kZ)
      (C *ᵥ (w - simpleKrigingWeights C kZ)) := by
    simpa using hC.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Agreement between `simpleKrigingPredictor` and zero-mean
`ProbabilityTheory.simpleKrigingMean` on symmetric covariance matrices. -/
theorem simpleKrigingPredictor_eq_simpleKrigingMean {N : ℕ}
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.IsSymm) (kZ u : Fin N → ℝ) :
    simpleKrigingPredictor C kZ u = ProbabilityTheory.simpleKrigingMean C kZ u 0 := by
  have hsymm : C⁻¹ᵀ = C⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hC.eq]
  rw [simpleKrigingPredictor_def, simpleKrigingWeights_def,
    ProbabilityTheory.simpleKrigingMean_def, zero_smul, sub_zero, zero_add,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]

/-- **Equivalence of simple kriging predictor and RBF kernel interpolant** (`\eqref{interplant}`,
`\eqref{gpeq}`, line 615 of `arXiv:2104.06291`): when the covariance kernel coincides with the RBF
kernel $K(x, y) = \Phi(\varepsilon \|x - y\|)$, the simple kriging estimator $\hat{f}(Z)$ equals
the RBF interpolant $u_N(Z) = \sum_{j=1}^N c_j \Phi(\varepsilon \|Z - z_j\|)$. -/
theorem simpleKrigingPredictor_eq_rbfInterpolant {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (Z : EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ) :
    simpleKrigingPredictor (rbfMatrix Φ ε z) (fun i ↦ Φ (ε * ‖Z - z i‖)) u =
      rbfInterpolant Φ ε z (rbfInterpCoeffs Φ ε z u) Z := by
  have hsymm : (rbfMatrix Φ ε z)⁻¹ᵀ = (rbfMatrix Φ ε z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (rbfMatrix_isSymm Φ ε z).eq]
  rw [simpleKrigingPredictor_def, simpleKrigingWeights_def, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, ← rbfInterpCoeffs_def,
    dotProduct, rbfInterpolant_def]

/-- **Field-level simple kriging / RBF equivalence** (line 615 of `arXiv:2104.06291`): for any
zero-mean second-order random field $Y$ whose covariance kernel matches `rbfKernel Φ ε`, its
simple kriging predictor coincides with `rbfInterpolant Φ ε z (rbfInterpCoeffs Φ ε z u) Z`. -/
theorem simpleKrigingPredictor_field_eq_rbfInterpolant {d N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (Φ : ℝ → ℝ) (ε : ℝ)
    (hcov : ∀ x y : EuclideanSpace ℝ (Fin d), fieldCov Y x y = rbfKernel Φ ε x y)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (Z : EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ) :
    simpleKrigingPredictor (Matrix.of fun i j ↦ fieldCov Y (z i) (z j))
      (fun i ↦ fieldCov Y Z (z i)) u =
      rbfInterpolant Φ ε z (rbfInterpCoeffs Φ ε z u) Z := by
  have hmat : (Matrix.of fun i j ↦ fieldCov Y (z i) (z j)) = rbfMatrix Φ ε z := by
    ext i j
    rw [Matrix.of_apply, hcov, rbfKernel_def, rbfMatrix_apply]
  have hvec : (fun i ↦ fieldCov Y Z (z i)) = fun i ↦ Φ (ε * ‖Z - z i‖) := by
    ext i
    rw [hcov, rbfKernel_def]
  rw [hmat, hvec, simpleKrigingPredictor_eq_rbfInterpolant]

end SimpleKriging

/-! ### 2. Derivative Covariance Identities for Stationary Fields (Appendix B) -/

section DerivativeCovariance

private theorem hasDerivAt_line_eval {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (x₀ v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x₀ + s • v)) (fderiv ℝ f (x₀ + t • v) v) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
  have h2 : HasFDerivAt f (fderiv ℝ f (x₀ + t • v)) (x₀ + t • v) :=
    (hf (x₀ + t • v)).hasFDerivAt
  change HasDerivAt (f ∘ fun s : ℝ ↦ x₀ + s • v) (fderiv ℝ f (x₀ + t • v) v) t
  exact h2.comp_hasDerivAt t h1

private theorem aestronglyMeasurable_fderiv_apply {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (hY_diff : ∀ ω : Ω, Differentiable ℝ (fun x ↦ Y x ω))
    (x₀ v : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun ω ↦ fderiv ℝ (fun x ↦ Y x ω) x₀ v) (ℙ : Measure Ω) := by
  let q : ℕ → Ω → ℝ := fun n ω ↦
    ((n : ℝ) + 1) • (Y (x₀ + (((n : ℝ) + 1)⁻¹) • v) ω - Y x₀ ω)
  have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (q n) (ℙ : Measure Ω) := fun n ↦
    (((Y.memLp (x₀ + (((n : ℝ) + 1)⁻¹) • v)).aestronglyMeasurable.sub
      (Y.memLp x₀).aestronglyMeasurable)).const_smul ((n : ℝ) + 1)
  have htendsto : ∀ ω : Ω, Filter.Tendsto (fun n : ℕ ↦ q n ω) Filter.atTop
      (𝓝 (fderiv ℝ (fun x ↦ Y x ω) x₀ v)) := by
    intro ω
    have hline : HasDerivAt (fun t : ℝ ↦ Y (x₀ + t • v) ω)
        (fderiv ℝ (fun x ↦ Y x ω) x₀ v) 0 := by
      simpa using hasDerivAt_line_eval (hY_diff ω) x₀ v 0
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hline
    have hseq : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
      · simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · exact inv_ne_zero (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hcomp := hslope.comp hseq
    convert hcomp using 1
    ext n
    simp [q, inv_inv]
  exact aestronglyMeasurable_of_tendsto_ae Filter.atTop hq_meas
    (Filter.Eventually.of_forall htendsto)

/-- **Directional differentiation under the expectation**: for a pathwise differentiable
second-order field $Y$ and a random variable $Z$ with a local integrable domination bound on
$|D_v Y(x_0 + t v, \omega) \cdot Z(\omega)|$ around $t = 0$,
$$\left.\frac{d}{dt}\right|_{t=0} \mathbb{E}[Y(x_0 + t v) Z] =
\mathbb{E}[D_v Y(x_0) Z].$$ -/
theorem hasDerivAt_integral_field_mul {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (hY_diff : ∀ ω : Ω, Differentiable ℝ (fun x ↦ Y x ω))
    (x₀ v : EuclideanSpace ℝ (Fin d)) (Z : Ω → ℝ) (hZ_meas : AEStronglyMeasurable Z (ℙ : Measure Ω))
    (hZ_int : ∀ x, Integrable (fun ω ↦ Y x ω * Z ω) (ℙ : Measure Ω))
    {r : ℝ} (hr : 0 < r) {bound : Ω → ℝ} (hbound_int : Integrable bound (ℙ : Measure Ω))
    (hbound : ∀ᵐ ω ∂(ℙ : Measure Ω), ∀ t ∈ Metric.ball (0 : ℝ) r,
      ‖fderiv ℝ (fun x ↦ Y x ω) (x₀ + t • v) v * Z ω‖ ≤ bound ω) :
    HasDerivAt (fun t : ℝ ↦ ∫ ω, Y (x₀ + t • v) ω * Z ω ∂(ℙ : Measure Ω))
      (∫ ω, fderiv ℝ (fun x ↦ Y x ω) x₀ v * Z ω ∂(ℙ : Measure Ω)) 0 := by
  let F : ℝ → Ω → ℝ := fun t ω ↦ Y (x₀ + t • v) ω * Z ω
  let F' : Ω → ℝ := fun ω ↦ fderiv ℝ (fun x ↦ Y x ω) x₀ v * Z ω
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (ℙ : Measure Ω) :=
    Filter.Eventually.of_forall fun t ↦
      (Y.memLp (x₀ + t • v)).aestronglyMeasurable.mul hZ_meas
  have hF_int : Integrable (F 0) (ℙ : Measure Ω) := by
    simpa [F] using hZ_int x₀
  have hF'_meas : AEStronglyMeasurable F' (ℙ : Measure Ω) :=
    (aestronglyMeasurable_fderiv_apply Y hY_diff x₀ v).mul hZ_meas
  have h_pt_diff : ∀ (ω : Ω) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ F s ω) (fderiv ℝ (fun x ↦ Y x ω) (x₀ + t • v) v * Z ω) t :=
    fun ω t ↦ (hasDerivAt_line_eval (hY_diff ω) x₀ v t).mul_const (Z ω)
  have h_lipsch : ∀ᵐ ω ∂(ℙ : Measure Ω),
      LipschitzOnWith (Real.nnabs (bound ω)) (F · ω) (Metric.ball (0 : ℝ) r) := by
    filter_upwards [hbound] with ω hω
    refine (convex_ball (0 : ℝ) r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t _ ↦ (h_pt_diff ω t).hasDerivWithinAt) fun t ht ↦ ?_
    have hle : ‖fderiv ℝ (fun x ↦ Y x ω) (x₀ + t • v) v * Z ω‖ ≤ bound ω := hω t ht
    rw [← coe_nnNorm] at hle
    exact_mod_cast hle.trans (le_abs_self (bound ω))
  have h_diff0 : ∀ᵐ ω ∂(ℙ : Measure Ω), HasDerivAt (F · ω) (F' ω) 0 := by
    filter_upwards with ω
    simpa [F, F'] using h_pt_diff ω 0
  exact (hasDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds 0 hr) hF_meas hF_int hF'_meas h_lipsch hbound_int h_diff0).2

/-- Local $L^2$ gradient domination condition allowing differentiation under the expectation along
every direction $v \in \mathbb{R}^d$ (Appendix B, lines 641–647 of `arXiv:2104.06291`). -/
def HasLocGradDomination {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω) : Prop :=
  ∀ (x₀ v : EuclideanSpace ℝ (Fin d)),
    ∃ r > 0, ∃ G : Ω → ℝ, MemLp G 2 (ℙ : Measure Ω) ∧
      ∀ᵐ ω ∂(ℙ : Measure Ω), ∀ t ∈ Metric.ball (0 : ℝ) r,
        |fderiv ℝ (fun x ↦ Y x ω) (x₀ + t • v) v| ≤ G ω

/-- Definitional unfolding of `HasLocGradDomination`. -/
theorem hasLocGradDomination_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω) :
    HasLocGradDomination Y =
      (∀ (x₀ v : EuclideanSpace ℝ (Fin d)),
        ∃ r > 0, ∃ G : Ω → ℝ, MemLp G 2 (ℙ : Measure Ω) ∧
          ∀ᵐ ω ∂(ℙ : Measure Ω), ∀ t ∈ Metric.ball (0 : ℝ) r,
            |fderiv ℝ (fun x ↦ Y x ω) (x₀ + t • v) v| ≤ G ω) :=
  rfl

/-- Under `HasLocGradDomination`, every directional derivative $D_v Y(x_0)$ belongs to
$L^2(\mathbb{P})$. -/
theorem memLp_fderiv_apply_of_hasLocGradDomination {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (hY_diff : ∀ ω : Ω, Differentiable ℝ (fun x ↦ Y x ω))
    (hdom : HasLocGradDomination Y) (x₀ v : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω ↦ fderiv ℝ (fun x ↦ Y x ω) x₀ v) 2 (ℙ : Measure Ω) := by
  obtain ⟨r, hr, G, hG_mem, hG_bound⟩ := hdom x₀ v
  refine hG_mem.mono' (aestronglyMeasurable_fderiv_apply Y hY_diff x₀ v) ?_
  filter_upwards [hG_bound] with ω hω
  have h0 := hω 0 (Metric.mem_ball_self hr)
  simpa [Real.norm_eq_abs] using h0

/-- Under `HasLocGradDomination`, every directional derivative $D_v Y(x_0)$ of a zero-mean
second-order random field has zero expectation: $\mathbb{E}[D_v Y(x_0)] = 0$. -/
theorem integral_fderiv_apply_eq_zero {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (hY_diff : ∀ ω : Ω, Differentiable ℝ (fun x ↦ Y x ω))
    (hdom : HasLocGradDomination Y) (x₀ v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, fderiv ℝ (fun x ↦ Y x ω) x₀ v ∂(ℙ : Measure Ω) = 0 := by
  obtain ⟨r, hr, G, hG_mem, hG_bound⟩ := hdom x₀ v
  have hbound_int : Integrable G (ℙ : Measure Ω) :=
    hG_mem.integrable (by norm_num)
  have hbound : ∀ᵐ ω ∂(ℙ : Measure Ω), ∀ t ∈ Metric.ball (0 : ℝ) r,
      ‖fderiv ℝ (fun x ↦ Y x ω) (x₀ + t • v) v * (1 : ℝ)‖ ≤ G ω := by
    filter_upwards [hG_bound] with ω hω t ht
    simpa [Real.norm_eq_abs] using hω t ht
  have hd_int := hasDerivAt_integral_field_mul Y hY_diff x₀ v (fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const
    (fun x ↦ by simpa using (Y.memLp x).integrable (by norm_num)) hr hbound_int hbound
  have heq_fun : (fun t : ℝ ↦ ∫ ω, Y (x₀ + t • v) ω * (1 : ℝ) ∂(ℙ : Measure Ω)) =
      fun _ ↦ (0 : ℝ) := by
    ext t
    simp [Y.mean_zero]
  rw [heq_fun] at hd_int
  have huniq := hd_int.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa using huniq

/-- **Block $(0, 0)$ covariance identity** (line 642 of `arXiv:2104.06291`):
$\mathrm{Cov}(Y(z_i), Y(z_j)) = \phi(z_i - z_j)$. -/
theorem fieldCov_stationary {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hcov : ∀ x y : EuclideanSpace ℝ (Fin d), fieldCov Y x y = φ (x - y))
    (x y : EuclideanSpace ℝ (Fin d)) :
    fieldCov Y x y = φ (x - y) :=
  hcov x y

/-- **Block $(0, l + 1)$ cross-covariance identity** (line 643 of `arXiv:2104.06291`):
$$\mathbb{E}\!\left[Y(z_i) \frac{\partial Y}{\partial y^{(l)}}(z_j)\right] =
-\phi'_l(z_i - z_j).$$ -/
theorem integral_field_mul_fderiv_right {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (hY_diff : ∀ ω : Ω, Differentiable ℝ (fun x ↦ Y x ω))
    (hdom : HasLocGradDomination Y)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hcov : ∀ x y : EuclideanSpace ℝ (Fin d), fieldCov Y x y = φ (x - y))
    (x y : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    ∫ ω, Y x ω * fderiv ℝ (fun u ↦ Y u ω) y (EuclideanSpace.single l 1) ∂(ℙ : Measure Ω) =
      -fderiv ℝ φ (x - y) (EuclideanSpace.single l 1) := by
  let el : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single l 1
  obtain ⟨r, hr, G, hG_mem, hG_bound⟩ := hdom y el
  have hbound_int : Integrable (fun ω ↦ G ω * |Y x ω|) (ℙ : Measure Ω) :=
    hG_mem.integrable_mul (Y.memLp x).norm
  have hbound : ∀ᵐ ω ∂(ℙ : Measure Ω), ∀ t ∈ Metric.ball (0 : ℝ) r,
      ‖fderiv ℝ (fun u ↦ Y u ω) (y + t • el) el * Y x ω‖ ≤ G ω * |Y x ω| := by
    filter_upwards [hG_bound] with ω hω t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hω t ht) (abs_nonneg _)
  have hd_int := hasDerivAt_integral_field_mul Y hY_diff y el (Y x)
    (Y.memLp x).aestronglyMeasurable (fun u ↦ fieldCov_integrable Y u x) hr hbound_int hbound
  have heq_fun : (fun t : ℝ ↦ ∫ ω, Y (y + t • el) ω * Y x ω ∂(ℙ : Measure Ω)) =
      fun t : ℝ ↦ φ (x - (y + t • el)) := by
    ext t
    have hcomm : (∫ ω, Y (y + t • el) ω * Y x ω ∂(ℙ : Measure Ω)) =
        fieldCov Y x (y + t • el) := by
      simp only [fieldCov_def, mul_comm]
    rw [hcomm, hcov]
  have hd_cov : HasDerivAt (fun t : ℝ ↦ φ (x - (y + t • el)))
      (-fderiv ℝ φ (x - y) el) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x - (y + t • el)) (-el) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • el) el 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const el).const_add y
      simpa using hline.const_sub x
    have h2 : HasFDerivAt φ (fderiv ℝ φ (x - y)) (x - (y + (0 : ℝ) • el)) := by
      simpa using (hφ.differentiable (by decide) (x - y)).hasFDerivAt
    change HasDerivAt (φ ∘ fun t : ℝ ↦ x - (y + t • el)) (-fderiv ℝ φ (x - y) el) 0
    have h3 := h2.comp_hasDerivAt 0 h1
    simpa [map_neg] using h3
  rw [heq_fun] at hd_int
  have huniq := hd_int.unique hd_cov
  have hswap : (∫ ω, Y x ω * fderiv ℝ (fun u ↦ Y u ω) y el ∂(ℙ : Measure Ω)) =
      ∫ ω, fderiv ℝ (fun u ↦ Y u ω) y el * Y x ω ∂(ℙ : Measure Ω) := by
    simp only [mul_comm]
  rw [hswap]
  exact huniq

/-- **Block $(k + 1, 0)$ cross-covariance identity** (line 644 of `arXiv:2104.06291`):
$$\mathbb{E}\!\left[\frac{\partial Y}{\partial x^{(k)}}(z_i) Y(z_j)\right] =
\phi'_k(z_i - z_j).$$ -/
theorem integral_fderiv_left_mul_field {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (hY_diff : ∀ ω : Ω, Differentiable ℝ (fun x ↦ Y x ω))
    (hdom : HasLocGradDomination Y)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hcov : ∀ x y : EuclideanSpace ℝ (Fin d), fieldCov Y x y = φ (x - y))
    (x y : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ∫ ω, fderiv ℝ (fun u ↦ Y u ω) x (EuclideanSpace.single k 1) * Y y ω ∂(ℙ : Measure Ω) =
      fderiv ℝ φ (x - y) (EuclideanSpace.single k 1) := by
  let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  obtain ⟨r, hr, G, hG_mem, hG_bound⟩ := hdom x ek
  have hbound_int : Integrable (fun ω ↦ G ω * |Y y ω|) (ℙ : Measure Ω) :=
    hG_mem.integrable_mul (Y.memLp y).norm
  have hbound : ∀ᵐ ω ∂(ℙ : Measure Ω), ∀ t ∈ Metric.ball (0 : ℝ) r,
      ‖fderiv ℝ (fun u ↦ Y u ω) (x + t • ek) ek * Y y ω‖ ≤ G ω * |Y y ω| := by
    filter_upwards [hG_bound] with ω hω t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hω t ht) (abs_nonneg _)
  have hd_int := hasDerivAt_integral_field_mul Y hY_diff x ek (Y y)
    (Y.memLp y).aestronglyMeasurable (fun u ↦ fieldCov_integrable Y u y) hr hbound_int hbound
  have heq_fun : (fun t : ℝ ↦ ∫ ω, Y (x + t • ek) ω * Y y ω ∂(ℙ : Measure Ω)) =
      fun t : ℝ ↦ φ ((x + t • ek) - y) := by
    ext t
    exact hcov (x + t • ek) y
  have hd_cov : HasDerivAt (fun t : ℝ ↦ φ ((x + t • ek) - y))
      (fderiv ℝ φ (x - y) ek) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (x + t • ek) - y) ek 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • ek) ek 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add x
      simpa using hline.sub_const y
    have h2 : HasFDerivAt φ (fderiv ℝ φ (x - y)) ((x + (0 : ℝ) • ek) - y) := by
      simpa using (hφ.differentiable (by decide) (x - y)).hasFDerivAt
    change HasDerivAt (φ ∘ fun t : ℝ ↦ (x + t • ek) - y) (fderiv ℝ φ (x - y) ek) 0
    simpa using h2.comp_hasDerivAt 0 h1
  rw [heq_fun] at hd_int
  exact hd_int.unique hd_cov

/-- **Block $(k + 1, l + 1)$ gradient-gradient covariance identity** (line 645 of
`arXiv:2104.06291`):
$$\mathbb{E}\!\left[\frac{\partial Y}{\partial x^{(k)}}(z_i)
\frac{\partial Y}{\partial y^{(l)}}(z_j)\right] = -\phi''_{k,l}(z_i - z_j).$$ -/
theorem integral_fderiv_left_mul_fderiv_right {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (hY_diff : ∀ ω : Ω, Differentiable ℝ (fun x ↦ Y x ω))
    (hdom : HasLocGradDomination Y)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hcov : ∀ x y : EuclideanSpace ℝ (Fin d), fieldCov Y x y = φ (x - y))
    (x y : EuclideanSpace ℝ (Fin d)) (k l : Fin d) :
    ∫ ω, fderiv ℝ (fun u ↦ Y u ω) x (EuclideanSpace.single k 1) *
        fderiv ℝ (fun u ↦ Y u ω) y (EuclideanSpace.single l 1) ∂(ℙ : Measure Ω) =
      -fderiv ℝ (fun r ↦ fderiv ℝ φ r (EuclideanSpace.single l 1))
        (x - y) (EuclideanSpace.single k 1) := by
  let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  let el : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single l 1
  let Z : Ω → ℝ := fun ω ↦ fderiv ℝ (fun u ↦ Y u ω) y el
  have hZ_mem : MemLp Z 2 (ℙ : Measure Ω) :=
    memLp_fderiv_apply_of_hasLocGradDomination Y hY_diff hdom y el
  obtain ⟨r, hr, G, hG_mem, hG_bound⟩ := hdom x ek
  have hbound_int : Integrable (fun ω ↦ G ω * |Z ω|) (ℙ : Measure Ω) :=
    hG_mem.integrable_mul hZ_mem.norm
  have hbound : ∀ᵐ ω ∂(ℙ : Measure Ω), ∀ t ∈ Metric.ball (0 : ℝ) r,
      ‖fderiv ℝ (fun u ↦ Y u ω) (x + t • ek) ek * Z ω‖ ≤ G ω * |Z ω| := by
    filter_upwards [hG_bound] with ω hω t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hω t ht) (abs_nonneg _)
  have hd_int := hasDerivAt_integral_field_mul Y hY_diff x ek Z
    hZ_mem.aestronglyMeasurable (fun u ↦ (Y.memLp u).integrable_mul hZ_mem) hr hbound_int hbound
  have heq_fun : (fun t : ℝ ↦ ∫ ω, Y (x + t • ek) ω * Z ω ∂(ℙ : Measure Ω)) =
      fun t : ℝ ↦ -fderiv ℝ φ ((x + t • ek) - y) el := by
    ext t
    exact integral_field_mul_fderiv_right Y hY_diff hdom φ hφ hcov (x + t • ek) y l
  have hφ_deriv1 : ContDiff ℝ 1 (fun r ↦ fderiv ℝ φ r el) :=
    (ContinuousLinearMap.apply ℝ ℝ el).contDiff.comp
      (hφ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hd_cov : HasDerivAt (fun t : ℝ ↦ -fderiv ℝ φ ((x + t • ek) - y) el)
      (-fderiv ℝ (fun r ↦ fderiv ℝ φ r el) (x - y) ek) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (x + t • ek) - y) ek 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • ek) ek 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add x
      simpa using hline.sub_const y
    have h2 : HasFDerivAt (fun r ↦ fderiv ℝ φ r el)
        (fderiv ℝ (fun r ↦ fderiv ℝ φ r el) (x - y)) ((x + (0 : ℝ) • ek) - y) := by
      simpa using (hφ_deriv1.differentiable (by decide) (x - y)).hasFDerivAt
    have hcomp : HasDerivAt ((fun r ↦ fderiv ℝ φ r el) ∘ fun t : ℝ ↦ (x + t • ek) - y)
        (fderiv ℝ (fun r ↦ fderiv ℝ φ r el) (x - y) ek) 0 :=
      h2.comp_hasDerivAt 0 h1
    exact hcomp.neg
  rw [heq_fun] at hd_int
  exact hd_int.unique hd_cov

end DerivativeCovariance

/-! ### 3. Gradient-Enhanced GP Covariance Matrix and Hermite Equivalence (Appendix B) -/

section GradientEnhancedGPMatrix

/-- The $(k, l)$-th $N \times N$ covariance block $\mathbf{P}_{k, l}$ of a stationary
gradient-enhanced Gaussian process with covariance kernel $\phi$ (lines 631–647 of
`arXiv:2104.06291`). -/
noncomputable def gegpCovBlock {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (k l : Fin (d + 1)) : Matrix (Fin N) (Fin N) ℝ :=
  Fin.cases
    (Fin.cases
      (Matrix.of fun i j ↦ φ (z i - z j))
      (fun l' ↦ Matrix.of fun i j ↦ -fderiv ℝ φ (z i - z j) (EuclideanSpace.single l' 1))
      l)
    (fun k' ↦ Fin.cases
      (Matrix.of fun i j ↦ fderiv ℝ φ (z i - z j) (EuclideanSpace.single k' 1))
      (fun l' ↦ Matrix.of fun i j ↦
        -fderiv ℝ (fun r ↦ fderiv ℝ φ r (EuclideanSpace.single l' 1))
          (z i - z j) (EuclideanSpace.single k' 1))
      l)
    k

/-- Entry $(0, 0)$ of `gegpCovBlock`. -/
@[simp]
theorem gegpCovBlock_zero_zero {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    gegpCovBlock φ z 0 0 i j = φ (z i - z j) :=
  rfl

/-- Entry $(0, l + 1)$ of `gegpCovBlock`. -/
@[simp]
theorem gegpCovBlock_zero_succ {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin d) (i j : Fin N) :
    gegpCovBlock φ z 0 l.succ i j = -fderiv ℝ φ (z i - z j) (EuclideanSpace.single l 1) :=
  rfl

/-- Entry $(k + 1, 0)$ of `gegpCovBlock`. -/
@[simp]
theorem gegpCovBlock_succ_zero {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d) (i j : Fin N) :
    gegpCovBlock φ z k.succ 0 i j = fderiv ℝ φ (z i - z j) (EuclideanSpace.single k 1) :=
  rfl

/-- Entry $(k + 1, l + 1)$ of `gegpCovBlock`. -/
@[simp]
theorem gegpCovBlock_succ_succ {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (k l : Fin d) (i j : Fin N) :
    gegpCovBlock φ z k.succ l.succ i j =
      -fderiv ℝ (fun r ↦ fderiv ℝ φ r (EuclideanSpace.single l 1))
        (z i - z j) (EuclideanSpace.single k 1) :=
  rfl

/-- Joint gradient-enhanced Gaussian process covariance matrix $\mathbf{K}$ indexed by
$\mathrm{Fin}(d + 1) \times \mathrm{Fin}\,N$ (lines 631–648 of `arXiv:2104.06291`). -/
noncomputable def gegpCovMatrix {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ :=
  Matrix.of fun p q ↦ gegpCovBlock φ z p.1 q.1 p.2 q.2

/-- Definitional unfolding of `gegpCovMatrix`. -/
theorem gegpCovMatrix_apply {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (p q : Fin (d + 1) × Fin N) :
    gegpCovMatrix φ z p q = gegpCovBlock φ z p.1 q.1 p.2 q.2 :=
  rfl

/-- Flattened $(d + 1)N \times (d + 1)N$ form of the gradient-enhanced GP covariance matrix
$\mathbf{K}$ via `finProdFinEquiv` (line 648 of `arXiv:2104.06291`). -/
noncomputable def gegpCovMatrixFlat {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin ((d + 1) * N)) (Fin ((d + 1) * N)) ℝ :=
  (gegpCovMatrix φ z).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional unfolding of `gegpCovMatrixFlat`. -/
theorem gegpCovMatrixFlat_def {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    gegpCovMatrixFlat φ z =
      (gegpCovMatrix φ z).reindex finProdFinEquiv finProdFinEquiv :=
  rfl

private theorem fderiv_even_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : Differentiable ℝ φ) (heven : ∀ r : E, φ (-r) = φ r) (r v : E) :
    fderiv ℝ φ (-r) v = -fderiv ℝ φ r v := by
  have heq : φ = φ ∘ (fun y : E ↦ -y) := by
    ext y
    exact (heven y).symm
  have hneg_fderiv : fderiv ℝ (fun y : E ↦ -y) r v = -v := by
    have hneg : (fun y : E ↦ -y) = ⇑(-(ContinuousLinearMap.id ℝ E)) := rfl
    rw [hneg, ContinuousLinearMap.fderiv]
    simp
  have hcomp : fderiv ℝ φ r v = fderiv ℝ φ (-r) (fderiv ℝ (fun y : E ↦ -y) r v) := by
    conv_lhs => rw [heq]
    rw [fderiv_comp r (hφ (-r)) differentiable_id.neg.differentiableAt,
      ContinuousLinearMap.comp_apply]
  rw [hneg_fderiv, map_neg] at hcomp
  linarith

private theorem snd_fderiv_even_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (heven : ∀ r : E, φ (-r) = φ r) (r v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y w) (-r) v = fderiv ℝ (fun y ↦ fderiv ℝ φ y w) r v := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hd1 : Differentiable ℝ (fun y ↦ fderiv ℝ φ y w) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp
      (hφ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable (by decide)
  have heq : (fun y ↦ fderiv ℝ φ (-y) w) = fun y ↦ -fderiv ℝ φ y w := by
    ext y
    exact fderiv_even_neg hd heven y w
  have hneg_fderiv : fderiv ℝ (fun y : E ↦ -y) r v = -v := by
    have hneg : (fun y : E ↦ -y) = ⇑(-(ContinuousLinearMap.id ℝ E)) := rfl
    rw [hneg, ContinuousLinearMap.fderiv]
    simp
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ φ (-y) w) r v =
      -fderiv ℝ (fun y ↦ fderiv ℝ φ y w) (-r) v := by
    change fderiv ℝ ((fun y ↦ fderiv ℝ φ y w) ∘ (fun y : E ↦ -y)) r v = _
    rw [fderiv_comp r (hd1 (-r)) differentiable_id.neg.differentiableAt,
      ContinuousLinearMap.comp_apply, hneg_fderiv, map_neg]
  have h2 : fderiv ℝ (fun y ↦ -fderiv ℝ φ y w) r v =
      -fderiv ℝ (fun y ↦ fderiv ℝ φ y w) r v := by
    change fderiv ℝ (-(fun y ↦ fderiv ℝ φ y w)) r v = _
    rw [fderiv_neg, neg_apply]
  rw [heq] at h1
  linarith

private theorem snd_fderiv_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (r v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y w) r v = fderiv ℝ (fun y ↦ fderiv ℝ φ y v) r w := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) r :=
    (hφ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by decide) r
  have heval : ∀ u : E,
      fderiv ℝ (fun y ↦ fderiv ℝ φ y u) r =
        (ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ φ) r) := by
    intro u
    have hL : (fun y ↦ fderiv ℝ φ y u) =
        (ContinuousLinearMap.apply ℝ ℝ u) ∘ (fderiv ℝ φ) := rfl
    rw [hL, fderiv_comp r (ContinuousLinearMap.differentiableAt _) h1,
      ContinuousLinearMap.fderiv]
  rw [heval w, heval v, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

/-- **Symmetry of the gradient-enhanced GP covariance matrix $\mathbf{K}$** (line 648 of
`arXiv:2104.06291`): whenever $\phi$ is $C^2$ and even ($\phi(-r) = \phi(r)$),
$\mathbf{K}^T = \mathbf{K}$. -/
theorem gegpCovMatrix_isSymm {d N : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (heven : ∀ r, φ (-r) = φ r)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    (gegpCovMatrix φ z).IsSymm := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [transpose_apply, gegpCovMatrix_apply]
  have hd : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hdiff : z j - z i = -(z i - z j) := (neg_sub (z i) (z j)).symm
  refine Fin.cases ?_ ?_ k <;> refine Fin.cases ?_ ?_ l
  · rw [gegpCovBlock_zero_zero, gegpCovBlock_zero_zero, hdiff, heven]
  · intro l'
    rw [gegpCovBlock_succ_zero, gegpCovBlock_zero_succ, hdiff, fderiv_even_neg hd heven]
  · intro k'
    rw [gegpCovBlock_zero_succ, gegpCovBlock_succ_zero, hdiff, fderiv_even_neg hd heven, neg_neg]
  · intro k' l'
    rw [gegpCovBlock_succ_succ, gegpCovBlock_succ_succ, hdiff,
      snd_fderiv_even_neg hφ heven, snd_fderiv_symm_apply hφ]

/-- Symmetry of the flattened $(d + 1)N \times (d + 1)N$ gradient-enhanced GP covariance matrix
$\mathbf{K}$ (line 648 of `arXiv:2104.06291`). -/
theorem gegpCovMatrixFlat_isSymm {d N : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (heven : ∀ r, φ (-r) = φ r)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    (gegpCovMatrixFlat φ z).IsSymm :=
  (gegpCovMatrix_isSymm hφ heven z).reindex finProdFinEquiv

/-- **Entrywise covariance realization of `gegpCovMatrix`** (lines 621–648 of
`arXiv:2104.06291`): every entry of $\mathbf{K}$ equals the expectation $\mathbb{E}[U_p U_q]$
of the augmented observation vector
$U = (Y(z_1), \ldots, Y(z_N), \partial_1 Y(z_1), \ldots, \partial_d Y(z_N))^T$. -/
theorem gegpCovMatrix_entry_eq_cov {d N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (hY_diff : ∀ ω : Ω, Differentiable ℝ (fun x ↦ Y x ω))
    (hdom : HasLocGradDomination Y)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hcov : ∀ x y : EuclideanSpace ℝ (Fin d), fieldCov Y x y = φ (x - y))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (p q : Fin (d + 1) × Fin N) :
    let augObs : Fin (d + 1) × Fin N → Ω → ℝ := fun r ω ↦
      Fin.cases (fun i ↦ Y (z i) ω)
        (fun m i ↦ fderiv ℝ (fun u ↦ Y u ω) (z i) (EuclideanSpace.single m 1)) r.1 r.2
    gegpCovMatrix φ z p q = ∫ ω, augObs p ω * augObs q ω ∂(ℙ : Measure Ω) := by
  intro augObs
  rcases p with ⟨k, i⟩
  rcases q with ⟨l, j⟩
  rw [gegpCovMatrix_apply]
  refine Fin.cases ?_ ?_ k
  · refine Fin.cases ?_ ?_ l
    · dsimp only [augObs]
      rw [gegpCovBlock_zero_zero, ← fieldCov_stationary Y φ hcov (z i) (z j), fieldCov_def]
      rfl
    · intro l'
      dsimp only [augObs]
      simp only [Fin.cases_zero, Fin.cases_succ, gegpCovBlock_zero_succ]
      exact (integral_field_mul_fderiv_right Y hY_diff hdom φ hφ hcov (z i) (z j) l').symm
  · intro k'
    refine Fin.cases ?_ ?_ l
    · dsimp only [augObs]
      simp only [Fin.cases_zero, Fin.cases_succ, gegpCovBlock_succ_zero]
      exact (integral_fderiv_left_mul_field Y hY_diff hdom φ hφ hcov (z i) (z j) k').symm
    · intro l'
      dsimp only [augObs]
      simp only [Fin.cases_succ, gegpCovBlock_succ_succ]
      exact (integral_fderiv_left_mul_fderiv_right Y hY_diff hdom φ hφ hcov (z i) (z j) k' l').symm

/-- **Entrywise `ProbabilityTheory.covariance` realization of `gegpCovMatrix`** (lines 621–648
of `arXiv:2104.06291`): every entry of $\mathbf{K}$ equals
$\mathrm{Cov}(U_p, U_q)$ for the zero-mean augmented observation vector $U$. -/
theorem gegpCovMatrix_entry_eq_covariance {d N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (hY_diff : ∀ ω : Ω, Differentiable ℝ (fun x ↦ Y x ω))
    (hdom : HasLocGradDomination Y)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hcov : ∀ x y : EuclideanSpace ℝ (Fin d), fieldCov Y x y = φ (x - y))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (p q : Fin (d + 1) × Fin N) :
    let augObs : Fin (d + 1) × Fin N → Ω → ℝ := fun r ω ↦
      Fin.cases (fun i ↦ Y (z i) ω)
        (fun m i ↦ fderiv ℝ (fun u ↦ Y u ω) (z i) (EuclideanSpace.single m 1)) r.1 r.2
    gegpCovMatrix φ z p q =
      ProbabilityTheory.covariance (augObs p) (augObs q) (ℙ : Measure Ω) := by
  intro augObs
  have hobs_mem : ∀ r : Fin (d + 1) × Fin N, MemLp (augObs r) 2 (ℙ : Measure Ω) := by
    rintro ⟨k, i⟩
    refine Fin.cases ?_ ?_ k
    · exact Y.memLp (z i)
    · intro m
      exact memLp_fderiv_apply_of_hasLocGradDomination Y hY_diff hdom (z i)
        (EuclideanSpace.single m 1)
  have hobs_mean : ∀ r : Fin (d + 1) × Fin N, ∫ ω, augObs r ω ∂(ℙ : Measure Ω) = 0 := by
    rintro ⟨k, i⟩
    refine Fin.cases ?_ ?_ k
    · exact Y.mean_zero (z i)
    · intro m
      exact integral_fderiv_apply_eq_zero Y hY_diff hdom (z i) (EuclideanSpace.single m 1)
  rw [ProbabilityTheory.covariance_eq_sub (hobs_mem p) (hobs_mem q),
    hobs_mean p, hobs_mean q, zero_mul, sub_zero,
    gegpCovMatrix_entry_eq_cov Y hY_diff hdom φ hφ hcov z p q]
  rfl

/-- **Positive semidefiniteness of `gegpCovMatrix` for stationary fields**: since $\mathbf{K}$
is the covariance Gram matrix of square-integrable value and gradient observations,
$x^T \mathbf{K} x = \mathbb{E}[(\sum_p x_p U_p)^2] \ge 0$. -/
theorem gegpCovMatrix_posSemidef_of_stationary {d N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (Y : ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin d)) Ω)
    (hY_diff : ∀ ω : Ω, Differentiable ℝ (fun x ↦ Y x ω))
    (hdom : HasLocGradDomination Y)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hcov : ∀ x y : EuclideanSpace ℝ (Fin d), fieldCov Y x y = φ (x - y))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    (gegpCovMatrix φ z).PosSemidef := by
  have heven : ∀ r, φ (-r) = φ r := fun r ↦ by
    have h0 : -r = 0 - r := (zero_sub r).symm
    have h1 : r = r - 0 := (sub_zero r).symm
    rw [h0, ← hcov 0 r, fieldCov_symm, hcov r 0, ← h1]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact gegpCovMatrix_isSymm hφ heven z
  · intro x
    let augObs : Fin (d + 1) × Fin N → Ω → ℝ := fun r ω ↦
      Fin.cases (fun i ↦ Y (z i) ω)
        (fun m i ↦ fderiv ℝ (fun u ↦ Y u ω) (z i) (EuclideanSpace.single m 1)) r.1 r.2
    have hobs_mem : ∀ r : Fin (d + 1) × Fin N, MemLp (augObs r) 2 (ℙ : Measure Ω) := by
      rintro ⟨k, i⟩
      refine Fin.cases ?_ ?_ k
      · exact Y.memLp (z i)
      · intro m
        exact memLp_fderiv_apply_of_hasLocGradDomination Y hY_diff hdom (z i)
          (EuclideanSpace.single m 1)
    have hquad : star x ⬝ᵥ (gegpCovMatrix φ z *ᵥ x) =
        ∫ ω, (∑ p : Fin (d + 1) × Fin N, x p * augObs p ω) ^ 2 ∂(ℙ : Measure Ω) := by
      have hsq_eq : (fun ω ↦ (∑ p : Fin (d + 1) × Fin N, x p * augObs p ω) ^ 2) =
          fun ω ↦ ∑ p : Fin (d + 1) × Fin N, ∑ q : Fin (d + 1) × Fin N,
            x p * (x q * (augObs p ω * augObs q ω)) := by
        ext ω
        simp only [sq, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsq_eq, integral_sum_of_mem Finset.univ
        (fun p ω ↦ ∑ q : Fin (d + 1) × Fin N,
          x p * (x q * (augObs p ω * augObs q ω))) fun p _ ↦
            integrable_sum_of_mem Finset.univ
              (fun q ω ↦ x p * (x q * (augObs p ω * augObs q ω))) fun q _ ↦
                (((hobs_mem p).integrable_mul (hobs_mem q)).const_mul (x q)).const_mul (x p)]
      simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_sum_of_mem Finset.univ
        (fun q ω ↦ x p * (x q * (augObs p ω * augObs q ω))) fun q _ ↦
          (((hobs_mem p).integrable_mul (hobs_mem q)).const_mul (x q)).const_mul (x p)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_const_mul, integral_const_mul,
        gegpCovMatrix_entry_eq_cov Y hY_diff hdom φ hφ hcov]
      ring
    rw [hquad]
    exact integral_nonneg fun ω ↦ sq_nonneg _

/-- **Equivalence between gradient-enhanced GP covariance matrix and Hermite design matrix**
(line 650 of `arXiv:2104.06291`): when the stationary covariance kernel $\phi$ coincides with the
RBF profile $r \mapsto \Phi(\varepsilon \|r\|)$, the joint covariance matrix $\mathbf{K}$ and the
gradient-enhanced Hermite design matrix $\mathbf{B}$ are identical. -/
theorem gegpCovMatrix_eq_hermiteDesignMatrix {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    gegpCovMatrix (radialProfileEval Φ ε) z = hermiteDesignMatrix Φ ε z := by
  ext ⟨k, i⟩ ⟨l, j⟩
  rw [gegpCovMatrix_apply, hermiteDesignMatrix_apply]
  refine Fin.cases ?_ ?_ k <;> refine Fin.cases ?_ ?_ l
  · rfl
  · intro l'
    rw [gegpCovBlock_zero_succ, hermiteBlockEntry_zero_succ, radialPartial₁_def]
  · intro k'
    rw [gegpCovBlock_succ_zero, hermiteBlockEntry_succ_zero, radialPartial₁_def]
  · intro k' l'
    rw [gegpCovBlock_succ_succ, hermiteBlockEntry_succ_succ, radialPartial₂_def]
    rfl

/-- Flattened $(d + 1)N \times (d + 1)N$ identity $\mathbf{K} = \mathbf{B}$ (line 650 of
`arXiv:2104.06291`). -/
theorem gegpCovMatrixFlat_eq_hermiteDesignMatrixFlat {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    gegpCovMatrixFlat (radialProfileEval Φ ε) z = hermiteDesignMatrixFlat Φ ε z := by
  rw [gegpCovMatrixFlat_def, hermiteDesignMatrixFlat_def, gegpCovMatrix_eq_hermiteDesignMatrix]

end GradientEnhancedGPMatrix

end Papers.arxiv_2104_06291
