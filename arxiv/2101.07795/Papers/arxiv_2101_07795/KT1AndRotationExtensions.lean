module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leigh A Roberts, "On the derivation of the
   Khmaladze transforms", arXiv:2101.07795, https://arxiv.org/abs/2101.07795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2101_07795.KhmaladzeRotation
public import Papers.arxiv_2101_07795.MultivariateAndKT1

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Extensions of Khmaladze Rotation, Symmetrized Folding, and KT1 Regression

This module extends `Papers.arxiv_2101_07795.KhmaladzeRotation` and
`Papers.arxiv_2101_07795.MultivariateAndKT1` with remaining results and non-degenerate witnesses
from Leigh A Roberts, *On the derivation of the Khmaladze transforms* (`arXiv:2101.07795`),
under standard Lean axioms:

* **Sections 2.2 & 2.5**: Exact identification of `unitReflectMatrix` and `pearsonReflectMatrix`
  with `Matrix.householder`, orthogonal group membership, and determinant `±1`.
* **Section 2.6**: Cross-term cancellation `(B Γ⁻¹ Bᵀ) * (√p √pᵀ) = 0`, projected matrix
  factorization `(I - B Γ⁻¹ Bᵀ) π_{√p} = \widehat{\pi}_{\sqrt{p}}`, positive semidefiniteness,
  primal–standardized increment intertwining `D_p^{1/2} \widehat{Y} = \Pi_P^q \Delta w_P`,
  pushforward Gaussian law and covariance matrices of `\widehat{Y}` and `Δ\widehat{v}_P`, the
  point-parametric `q`-projected Brownian bridge `qProjBbAt`, and a concrete parametric score
  witness on `Fin 3`.
* **Section 2.8**: `IsGaussianProcess` bridge and non-degenerate Gaussian witness for
  `brownianPillow2D`, plus explicit instantiations of the general Khmaladze rotation covariance
  equivalence on the planar product grid `Fin N × Fin N` (dimension `N^2`) and the colour-blind
  folded index type `UpperPair N` (dimension `N(N+1)/2`), with a concrete `UpperPair 2` witness
  via `foldedSimplex`.
* **Sections 3.1 & 3.3**: Exact parameter recovery in the two-regressor linear model,
  diagonalization of `twoRegCovMatrix` via `centeredScoreRegressor`, exact centered KT1 predictor
  representation, the Sherman–Morrison equivalence with `futureSecondMomentMatrix` explaining the
  uncentered Koul–Swordson formula, a divergence witness for the uncentered vs. centered
  predictors, and concrete non-degenerate i.i.d. KT1 and `futureSecondMomentMatrix` witnesses on
  `ℕ → Fin 3`.

## Main declarations

* `Papers.arxiv_2101_07795.unitReflectMatrix_eq_householder`
* `Papers.arxiv_2101_07795.pearsonReflectMatrix_eq_householder`
* `Papers.arxiv_2101_07795.pearsonReflectMatrix_mem_unitaryGroup`
* `Papers.arxiv_2101_07795.det_pearsonReflectMatrix_of_ne`
* `Papers.arxiv_2101_07795.det_pearsonReflectMatrix_self`
* `Papers.arxiv_2101_07795.pearsonJacobianMatrix_mul_inv_mul_transpose_mul_vecMulVec_sqrtProbVec`
* `Papers.arxiv_2101_07795.one_sub_hatMatrix_mul_pearsonProjMatrix`
* `Papers.arxiv_2101_07795.posSemidef_hatProjMatrix`
* `Papers.arxiv_2101_07795.diagSqrtProbMatrix_qProjGaussianMap_eq_qPrimalProj_bmIncrementVec`
* `Papers.arxiv_2101_07795.map_qProjGaussianMap_stdGaussian`
* `Papers.arxiv_2101_07795.covMatrix_map_qProjGaussianMap_stdGaussian`
* `Papers.arxiv_2101_07795.covMatrix_map_diagSqrtProbMatrix_qProjGaussianMap_stdGaussian`
* `Papers.arxiv_2101_07795.qProjBbAt`, `Papers.arxiv_2101_07795.qProjBbAt_eq_bmAt_sub`
* `Papers.arxiv_2101_07795.exists_fin_three_augScoreVec_witness`
* `Papers.arxiv_2101_07795.isGaussianProcess_brownianPillow2D`
* `Papers.arxiv_2101_07795.exists_isGaussianProcess_brownianPillow2D_witness`
* `Papers.arxiv_2101_07795.covariance_qProjBbFunc_khmaladzeRotation_prod_fin`
* `Papers.arxiv_2101_07795.covariance_qProjBbFunc_khmaladzeRotation_upperPair`
* `Papers.arxiv_2101_07795.exists_upperPair_two_khmaladze_rotation_witness`
* `Papers.arxiv_2101_07795.twoRegCovMatrix_inv_mulVec_of_linear_model`
* `Papers.arxiv_2101_07795.twoRegCovMatrix_survival_centeredScore_diag`
* `Papers.arxiv_2101_07795.twoRegCenteredPredictor_survival_score_intervalCount`
* `Papers.arxiv_2101_07795.shermanMorrison_moment_sub_outer_mulVec`
* `Papers.arxiv_2101_07795.futureSecondMomentMatrix`
* `Papers.arxiv_2101_07795.twoRegCovMatrix_survival_score_eq_smul_sub`
* `Papers.arxiv_2101_07795.twoRegCovMatrix_inv_mulVec_eq_futureSecondMoment_inv`
* `Papers.arxiv_2101_07795.twoRegCovMatrix_inv_mulVec_sub_eq_smul_futureSecondMoment_inv`
* `Papers.arxiv_2101_07795.exists_e28_and_e29_divergence_witness`
* `Papers.arxiv_2101_07795.exists_kt1_regression_witness`
* `Papers.arxiv_2101_07795.exists_futureSecondMoment_kt1_witness`
-/

public section

noncomputable section

namespace Papers.arxiv_2101_07795

open Convexity Filter MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Part A0: Sections 2.2 & 2.5 Householder Reflection Bridge -/

section Section22And25Householder

/-- Identification of `unitReflectMatrix u v` with `Matrix.householder` applied to `u - v`. -/
theorem unitReflectMatrix_eq_householder {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → ℝ) :
    unitReflectMatrix u v = Matrix.householder (WithLp.toLp 2 (u - v)) := by
  by_cases huv : u = v
  · subst huv
    simp
  · let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (u - v)
    have hw : w ≠ 0 := by
      intro h0
      apply huv
      ext j
      have hj := congrArg (fun x : EuclideanSpace ℝ ι ↦ x j) h0
      exact sub_eq_zero.mp hj
    have hnorm : ‖w‖ ^ 2 = (u - v) ⬝ᵥ (u - v) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w, dotProduct, sq]
    rw [unitReflectMatrix_def, Matrix.householder_of_ne_zero hw, unitReflectCoeff_def, hnorm]
    congr 1

/-- Identification of `pearsonReflectMatrix p r` with `Matrix.householder` applied to
`sqrtProbEuclid p - sqrtProbEuclid r`. -/
theorem pearsonReflectMatrix_eq_householder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p r : StdSimplex ℝ≥0 ι) :
    pearsonReflectMatrix p r = Matrix.householder (sqrtProbEuclid p - sqrtProbEuclid r) := by
  rw [pearsonReflectMatrix_def, unitReflectMatrix_eq_householder]
  have hsub : WithLp.toLp 2 (sqrtProbVec p - sqrtProbVec r) =
      sqrtProbEuclid p - sqrtProbEuclid r := by
    ext j
    rfl
  rw [hsub]

/-- Every Pearson reflection matrix `pearsonReflectMatrix p r` lies in the orthogonal group
`Matrix.unitaryGroup ι ℝ`. -/
theorem pearsonReflectMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p r : StdSimplex ℝ≥0 ι) :
    pearsonReflectMatrix p r ∈ Matrix.unitaryGroup ι ℝ := by
  rw [pearsonReflectMatrix_eq_householder]
  exact Matrix.householder_mem_unitaryGroup _

/-- For distinct simplex points `p ≠ r`, `pearsonReflectMatrix p r` is an improper reflection with
determinant `-1`. -/
theorem det_pearsonReflectMatrix_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : StdSimplex ℝ≥0 ι} (hpr : p ≠ r) :
    (pearsonReflectMatrix p r).det = -1 := by
  have hne : sqrtProbEuclid p - sqrtProbEuclid r ≠ 0 := by
    intro h0
    apply hpr
    apply sqrtProbVec_injective
    ext j
    have hj := congrArg (fun x : EuclideanSpace ℝ ι ↦ x j) h0
    simpa [sqrtProbEuclid_apply, sqrtProbVec_apply] using sub_eq_zero.mp hj
  rw [pearsonReflectMatrix_eq_householder]
  exact Matrix.det_householder_of_ne_zero hne

/-- At equal simplex points `p = r`, `pearsonReflectMatrix p p = 1` has determinant `1`. -/
theorem det_pearsonReflectMatrix_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) :
    (pearsonReflectMatrix p p).det = 1 := by
  rw [pearsonReflectMatrix_self, Matrix.det_one]

end Section22And25Householder

/-! ### Part A: Section 2.6 Projection Algebra, Gaussian Laws, and Point-Parametric Bridge -/

section Section26Extensions

/-- Cross-term cancellation `(B Γ⁻¹ Bᵀ) (√p √pᵀ) = 0` when column sums of `dP` vanish. -/
theorem pearsonJacobianMatrix_mul_inv_mul_transpose_mul_vecMulVec_sqrtProbVec
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j)
    {dP : ι → κ → ℝ} (hdP : ∀ k, ∑ j : ι, dP j k = 0) :
    (pearsonJacobianMatrix p dP * (fisherInfoMatrix p dP)⁻¹ * (pearsonJacobianMatrix p dP)ᵀ) *
        Matrix.vecMulVec (sqrtProbVec p) (sqrtProbVec p) =
      0 := by
  have hBT :
      (pearsonJacobianMatrix p dP)ᵀ * Matrix.vecMulVec (sqrtProbVec p) (sqrtProbVec p) = 0 := by
    ext k j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, ← mul_assoc]
    rw [← Finset.sum_mul]
    have h0 :
        ((pearsonJacobianMatrix p dP)ᵀ *ᵥ sqrtProbVec p) k = 0 := by
      rw [transpose_pearsonJacobianMatrix_mulVec_sqrtProbVec hp hdP]
      rfl
    change ((pearsonJacobianMatrix p dP)ᵀ *ᵥ sqrtProbVec p) k * sqrtProbVec p j = 0
    rw [h0, zero_mul]
  rw [Matrix.mul_assoc (pearsonJacobianMatrix p dP * (fisherInfoMatrix p dP)⁻¹), hBT,
    Matrix.mul_zero]

/-- Factorized projection identity `(I - B Γ⁻¹ Bᵀ) π_{√p} = \widehat{π}_{√p}`. -/
theorem one_sub_hatMatrix_mul_pearsonProjMatrix
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {p : StdSimplex ℝ≥0 ι} (hp : ∀ j, 0 < p.weights j)
    {dP : ι → κ → ℝ} (hdP : ∀ k, ∑ j : ι, dP j k = 0)
    {ginvSqrt : Matrix κ κ ℝ} (hginv_sq : ginvSqrt * ginvSqrtᵀ = (fisherInfoMatrix p dP)⁻¹) :
    (1 - pearsonJacobianMatrix p dP * (fisherInfoMatrix p dP)⁻¹ *
          (pearsonJacobianMatrix p dP)ᵀ) *
        pearsonProjMatrix p =
      hatProjMatrix p (augScoreVec p dP ginvSqrt) := by
  let H :=
    pearsonJacobianMatrix p dP * (fisherInfoMatrix p dP)⁻¹ * (pearsonJacobianMatrix p dP)ᵀ
  let V := Matrix.vecMulVec (sqrtProbVec p) (sqrtProbVec p)
  have hHV : H * V = 0 :=
    pearsonJacobianMatrix_mul_inv_mul_transpose_mul_vecMulVec_sqrtProbVec hp hdP
  change (1 - H) * pearsonProjMatrix p = hatProjMatrix p (augScoreVec p dP ginvSqrt)
  calc
    (1 - H) * pearsonProjMatrix p
        = pearsonProjMatrix p - H * (1 - V) := by
          rw [sub_mul, Matrix.one_mul, pearsonProjMatrix_eq_one_sub_vecMulVec]
    _ = pearsonProjMatrix p - H := by
          rw [mul_sub, Matrix.mul_one, hHV, sub_zero]
    _ = hatProjMatrix p (augScoreVec p dP ginvSqrt) :=
          pearsonProjMatrix_sub_proj_eq_hatProjMatrix hp dP hginv_sq

/-- Positive semidefiniteness of the standardized projection matrix `hatProjMatrix p q`. -/
theorem posSemidef_hatProjMatrix {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) :
    (hatProjMatrix p q).PosSemidef := by
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_hatProjMatrix, hatProjMatrix_mul_self hq] using
    Matrix.PosSemidef.one.mul_mul_conjTranspose_same (hatProjMatrix p q)

/-- Primal–standardized increment intertwining `D_p^{1/2} \widehat{Y} = \Pi_P^q \Delta w_P`
relating `qProjGaussianMap` to `qPrimalProj` applied to `bmIncrementVec`. -/
theorem diagSqrtProbMatrix_qProjGaussianMap_eq_qPrimalProj_bmIncrementVec
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (q : α → ι → ℝ) (z : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (diagSqrtProbMatrix p) (qProjGaussianMap p q z) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (qPrimalProj p q) (bmIncrementVec p z) := by
  rw [qProjGaussianMap_def, bmIncrementVec_def]
  have h1 := DFunLike.congr_fun
    (map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)) (diagSqrtProbMatrix p) (hatProjMatrix p q)) z
  have h2 := DFunLike.congr_fun
    (map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)) (qPrimalProj p q) (diagSqrtProbMatrix p)) z
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at h1 h2
  rw [← h1, ← h2, diagSqrtProbMatrix_mul_hatProjMatrix]

/-- Pushforward of `stdGaussian (EuclideanSpace ℝ ι)` under `qProjGaussianMap p q` is the
centered multivariate Gaussian with covariance `hatProjMatrix p q`. -/
theorem map_qProjGaussianMap_stdGaussian {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (qProjGaussianMap p q) =
      multivariateGaussian 0 (hatProjMatrix p q) := by
  have hfun : (qProjGaussianMap p q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      fun x ↦ (hatProjMatrix p q).toEuclideanLin x + 0 := by
    ext x j
    simp [qProjGaussianMap_def]
  have hstd : stdGaussian (EuclideanSpace ℝ ι) = multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
    simp
  rw [hstd, hfun, map_affine_multivariateGaussian 0 Matrix.PosSemidef.one (hatProjMatrix p q) 0]
  simp [transpose_hatProjMatrix, hatProjMatrix_mul_self hq]

/-- Covariance matrix of `qProjGaussianMap p q` under `stdGaussian` equals `hatProjMatrix p q`. -/
@[simp]
theorem covMatrix_map_qProjGaussianMap_stdGaussian {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ} (hq : IsProbOrthonormal p q) :
    TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ ι)).map (qProjGaussianMap p q)) =
      hatProjMatrix p q := by
  rw [map_qProjGaussianMap_stdGaussian hq,
    covMatrix_multivariateGaussian 0 (posSemidef_hatProjMatrix hq)]

/-- Covariance matrix of `Δ\widehat{v}_P = D_p^{1/2} \widehat{Y}` under `stdGaussian` equals
`Π_P^q D_p (Π_P^q)ᵀ`. -/
theorem covMatrix_map_diagSqrtProbMatrix_qProjGaussianMap_stdGaussian {ι α : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype α] {p : StdSimplex ℝ≥0 ι} {q : α → ι → ℝ}
    (hq : IsProbOrthonormal p q) :
    TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ ι)).map
        (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (diagSqrtProbMatrix p)
          (qProjGaussianMap p q z))) =
      qPrimalProj p q * diagProbMatrix p * (qPrimalProj p q)ᵀ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (diagSqrtProbMatrix p)
  have hcomp :
      (fun z ↦ L (qProjGaussianMap p q z)) = (fun y ↦ (diagSqrtProbMatrix p).toEuclideanLin y + 0) ∘
        qProjGaussianMap p q := by
    ext z j
    simp [L]
  have hlaw :
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ L (qProjGaussianMap p q z)) =
        multivariateGaussian 0
          (diagSqrtProbMatrix p * hatProjMatrix p q * (diagSqrtProbMatrix p)ᵀ) := by
    rw [hcomp, ← Measure.map_map (by fun_prop) (qProjGaussianMap p q).continuous.measurable,
      map_qProjGaussianMap_stdGaussian hq,
      map_affine_multivariateGaussian 0 (posSemidef_hatProjMatrix hq) (diagSqrtProbMatrix p) 0]
    simp
  have hcov_eq :
      diagSqrtProbMatrix p * hatProjMatrix p q * (diagSqrtProbMatrix p)ᵀ =
        qPrimalProj p q * diagProbMatrix p * (qPrimalProj p q)ᵀ := by
    calc
      diagSqrtProbMatrix p * hatProjMatrix p q * (diagSqrtProbMatrix p)ᵀ
          = qPrimalProj p q * (diagSqrtProbMatrix p * diagSqrtProbMatrix p) := by
            rw [transpose_diagSqrtProbMatrix, diagSqrtProbMatrix_mul_hatProjMatrix,
              Matrix.mul_assoc]
      _ = qPrimalProj p q * diagProbMatrix p := by rw [diagSqrtProbMatrix_mul_self]
      _ = qPrimalProj p q * diagProbMatrix p * (qPrimalProj p q)ᵀ := by
            rw [qPrimalProj_mul_diagProbMatrix_mul_transpose hq]
            exact qPrimalProj_mul_diagProbMatrix p q
  have hpsd : (qPrimalProj p q * diagProbMatrix p * (qPrimalProj p q)ᵀ).PosSemidef := by
    rw [← hcov_eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_hatProjMatrix hq).mul_mul_conjTranspose_same (diagSqrtProbMatrix p)
  change TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ ι)).map
    (fun z ↦ L (qProjGaussianMap p q z))) = _
  rw [hlaw, hcov_eq, covMatrix_multivariateGaussian 0 hpsd]

/-- Point-parametric `q`-projected `P`-Brownian motion evaluated at `t : ℝ`. -/
def qProjBbAt {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (q : α → ι → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ ι) : ℝ :=
  qProjBbFunc p q (fun j ↦ (Set.Iic t).indicator 1 (x j)) z

/-- Unfolding lemma for `Papers.arxiv_2101_07795.qProjBbAt`. -/
lemma qProjBbAt_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (q : α → ι → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ ι) :
    qProjBbAt p x q t z = qProjBbFunc p q (fun j ↦ (Set.Iic t).indicator 1 (x j)) z := by
  unfold qProjBbAt; rfl

/-- Expansion of the point-parametric `q`-projected `P`-Brownian motion in terms of `bmAt` and
`bmFunc` on the score basis. -/
theorem qProjBbAt_eq_bmAt_sub {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (q : α → ι → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ ι) :
    qProjBbAt p x q t z =
      bmAt p x t z -
        ∑ a : α,
          (∑ j : ι, if x j ≤ t then (p.weights j : ℝ) * q a j else 0) * bmFunc p (q a) z := by
  rw [qProjBbAt_def, qProjBbFunc_eq_bmFunc_sub, bmFunc_indicator_Iic_eq_bmAt]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [probInner_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : x j ≤ t <;> simp [hj]

/-- Concrete three-cell, one-parameter parametric score witness on `Fin 3` with uniform simplex
`p = (1/3, 1/3, 1/3)` and `dP = (1, -1, 0)ᵀ`, verifying all Fisher normalization and projection
identities. -/
theorem exists_fin_three_augScoreVec_witness :
    ∃ (p : StdSimplex ℝ≥0 (Fin 3)) (dP : Fin 3 → Fin 1 → ℝ) (ginvSqrt : Matrix (Fin 1) (Fin 1) ℝ),
      (∀ j, 0 < p.weights j) ∧
      (∀ k, ∑ j : Fin 3, dP j k = 0) ∧
      ginvSqrtᵀ * fisherInfoMatrix p dP * ginvSqrt = 1 ∧
      ginvSqrt * ginvSqrtᵀ = (fisherInfoMatrix p dP)⁻¹ ∧
      IsProbOrthonormal p (augScoreVec p dP ginvSqrt) ∧
      (1 - pearsonJacobianMatrix p dP * (fisherInfoMatrix p dP)⁻¹ *
            (pearsonJacobianMatrix p dP)ᵀ) *
          pearsonProjMatrix p =
        hatProjMatrix p (augScoreVec p dP ginvSqrt) ∧
      hatProjMatrix p (augScoreVec p dP ginvSqrt) =
        Matrix.of ![![1 / 6, 1 / 6, -(1 / 3)], ![1 / 6, 1 / 6, -(1 / 3)],
          ![-(1 / 3), -(1 / 3), 2 / 3]] := by
  let wp : Fin 3 → ℝ≥0 := fun _ ↦ 1 / 3
  let p : StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm wp
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
        ext
        push_cast
        norm_num [wp] }
  let dP : Fin 3 → Fin 1 → ℝ := fun j _ ↦ (![1, -1, 0] : Fin 3 → ℝ) j
  let ginvSqrt : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / Real.sqrt 6]]
  have hp : ∀ j, 0 < p.weights j := fun _ ↦ by
    change (0 : ℝ≥0) < 1 / 3
    norm_num
  have hdP : ∀ k, ∑ j : Fin 3, dP j k = 0 := fun k ↦ by
    fin_cases k
    simp [dP, Fin.sum_univ_three]
  have hsq3 : Real.sqrt (1 / 3 : ℝ) * Real.sqrt (1 / 3 : ℝ) = 1 / 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hfisher : fisherInfoMatrix p dP = Matrix.of ![![6]] := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [fisherInfoMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      pearsonJacobianMatrix_apply, Fin.sum_univ_three, dP, p, wp,
      Finsupp.coe_equivFunOnFinite_symm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hdiv (c : ℝ) :
        (c / Real.sqrt (1 / 3)) * (c / Real.sqrt (1 / 3)) = 3 * (c * c) := by
      have hs : Real.sqrt (1 / 3 : ℝ) ≠ 0 := by positivity
      calc
        (c / Real.sqrt (1 / 3)) * (c / Real.sqrt (1 / 3))
            = (c * c) / (Real.sqrt (1 / 3) * Real.sqrt (1 / 3)) := by ring
        _ = 3 * (c * c) := by rw [hsq3]; ring
    rw [hdiv 1, hdiv (-1), hdiv 0]
    norm_num
  have hinv : (fisherInfoMatrix p dP)⁻¹ = Matrix.of ![![1 / 6]] := by
    rw [hfisher]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hginv : ginvSqrtᵀ * fisherInfoMatrix p dP * ginvSqrt = 1 := by
    rw [hfisher]
    ext i j
    fin_cases i
    fin_cases j
    simp only [ginvSqrt, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.one_apply, ↓reduceIte]
    have hs6 : Real.sqrt 6 ≠ 0 := by positivity
    calc
      1 / Real.sqrt 6 * 6 * (1 / Real.sqrt 6) = 6 / (Real.sqrt 6 * Real.sqrt 6) := by ring
      _ = 1 := by rw [hsq6]; norm_num
  have hginv_sq : ginvSqrt * ginvSqrtᵀ = (fisherInfoMatrix p dP)⁻¹ := by
    rw [hinv]
    ext i j
    fin_cases i
    fin_cases j
    simp only [ginvSqrt, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.of_apply]
    calc
      1 / Real.sqrt 6 * (1 / Real.sqrt 6) = 1 / (Real.sqrt 6 * Real.sqrt 6) := by ring
      _ = 1 / 6 := by rw [hsq6]
  have hhat :
      hatProjMatrix p (augScoreVec p dP ginvSqrt) =
        Matrix.of ![![1 / 6, 1 / 6, -(1 / 3)], ![1 / 6, 1 / 6, -(1 / 3)],
          ![-(1 / 3), -(1 / 3), 2 / 3]] := by
    have hsq3' : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    ext i j
    simp only [hatProjMatrix_apply, Fintype.sum_option, augScoreVec_none, augScoreVec_some,
      onesVec_apply, normScoreMatrix_def, Matrix.mul_apply, rawScoreMatrix_apply,
      Fin.sum_univ_one, p, wp, dP, ginvSqrt, Finsupp.coe_equivFunOnFinite_symm,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.one_apply, ↓reduceIte, Matrix.cons_val_zero, Fin.isValue, mul_one] <;>
      ring_nf <;>
      simp only [hsq3'] <;>
      norm_num
  exact ⟨p, dP, ginvSqrt, hp, hdP, hginv, hginv_sq,
    isProbOrthonormal_augScoreVec hp hdP hginv,
    one_sub_hatMatrix_mul_pearsonProjMatrix hp hdP hginv_sq, hhat⟩

end Section26Extensions

/-! ### Part B: Higher-Dimensional and Colour-Blind Rotations -/

section Section28Extensions

/-- If `w : ℝ → ℝ → Ω → ℝ` is a two-parameter Gaussian process under `P`, then its 2D Brownian
pillow `brownianPillow2D (fun a b ↦ w a b ω) x y` is also a Gaussian process on `ℝ × ℝ`. -/
theorem isGaussianProcess_brownianPillow2D {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {w : ℝ → ℝ → Ω → ℝ} (hw_gp : IsGaussianProcess (fun p : ℝ × ℝ ↦ w p.1 p.2) P) :
    IsGaussianProcess (fun p : ℝ × ℝ ↦ fun ω ↦ brownianPillow2D (fun a b ↦ w a b ω) p.1 p.2)
      P := by
  classical
  refine hw_gp.of_isGaussianProcess fun p ↦ ?_
  let I : Finset (ℝ × ℝ) := {p, (1, p.2), (p.1, 1), (1, 1)}
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun := fun g ↦
        g ⟨p, by simp [I]⟩ - p.1 * g ⟨(1, p.2), by simp [I]⟩ -
          p.2 * g ⟨(p.1, 1), by simp [I]⟩ + p.1 * p.2 * g ⟨(1, 1), by simp [I]⟩
      map_add' := fun g h ↦ by simp; ring
      map_smul' := fun c g ↦ by simp; ring }
  refine ⟨I, L, fun ω ↦ ?_⟩
  rw [brownianPillow2D_def]
  simp [L, Finset.restrict_def]

/-- Explicit non-degenerate `IsGaussianProcess` witness for `brownianPillow2D` constructed on
`stdGaussian (EuclideanSpace ℝ (Fin 2 × Fin 2))`, verifying Gaussian process structure, zero means,
exact covariance `min a a' * min b b'` on `{0, 1 / 2, 1}`, nonzero value at `(1 / 2, 1 / 2)`, and
strictly positive pillow variance `1 / 16` at `(1 / 2, 1 / 2)`. -/
theorem exists_isGaussianProcess_brownianPillow2D_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (w : ℝ → ℝ → Ω → ℝ),
      IsGaussianProcess (fun p : ℝ × ℝ ↦ w p.1 p.2) P ∧
      IsGaussianProcess
        (fun p : ℝ × ℝ ↦ fun ω ↦ brownianPillow2D (fun a b ↦ w a b ω) p.1 p.2) P ∧
      (∀ a b, ∫ ω, w a b ω ∂P = 0) ∧
      (∀ a b, ∫ ω, brownianPillow2D (fun a' b' ↦ w a' b' ω) a b ∂P = 0) ∧
      (∀ a ∈ ({0, 1 / 2, 1} : Set ℝ), ∀ b ∈ ({0, 1 / 2, 1} : Set ℝ),
        ∀ a' ∈ ({0, 1 / 2, 1} : Set ℝ), ∀ b' ∈ ({0, 1 / 2, 1} : Set ℝ),
          cov[w a b, w a' b'; P] = min a a' * min b b') ∧
      (∃ ω, w (1 / 2) (1 / 2) ω ≠ 0) ∧
      0 < Var[fun ω ↦ brownianPillow2D (fun a b ↦ w a b ω) (1 / 2) (1 / 2); P] ∧
      Var[fun ω ↦ brownianPillow2D (fun a b ↦ w a b ω) (1 / 2) (1 / 2); P] = 1 / 16 := by
  let Ω := EuclideanSpace ℝ (Fin 2 × Fin 2)
  let P : Measure Ω := stdGaussian Ω
  have hP : IsProbabilityMeasure P := inferInstance
  let u : ℝ → ℝ → (Fin 2 × Fin 2) → ℝ := fun a b k ↦
    if ((k.1 : ℝ) + 1) / 2 ≤ a ∧ ((k.2 : ℝ) + 1) / 2 ≤ b then 1 / 2 else 0
  let w : ℝ → ℝ → Ω → ℝ := fun a b z ↦
    ∑ i : Fin 2, ∑ j : Fin 2,
      if ((i : ℝ) + 1) / 2 ≤ a ∧ ((j : ℝ) + 1) / 2 ≤ b then (1 / 2 : ℝ) * z (i, j) else 0
  have hw_eq (a b : ℝ) : w a b = ⇑(innerSL ℝ (WithLp.toLp 2 (u a b))) := by
    ext z
    simp only [w, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (if ((i : ℝ) + 1) / 2 ≤ a ∧ ((j : ℝ) + 1) / 2 ≤ b then (1 / 2 : ℝ) * z (i, j) else 0) =
      z (i, j) * u a b (i, j)
    dsimp only [u]
    split_ifs <;> ring
  have hw_gp : IsGaussianProcess (fun p : ℝ × ℝ ↦ w p.1 p.2) P := by
    refine ⟨fun I ↦ ?_⟩
    let L : Ω →L[ℝ] (I → ℝ) :=
      { toFun := fun z p ↦ innerSL ℝ (WithLp.toLp 2 (u p.1.1 p.1.2)) z
        map_add' := fun z₁ z₂ ↦ by ext p; simp only [map_add, Pi.add_apply]
        map_smul' := fun c z ↦ by
          ext p; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
    have hL : (fun z : Ω ↦ I.restrict (fun p : ℝ × ℝ ↦ w p.1 p.2 z)) = L ∘ id := by
      ext z p
      simp [L, hw_eq]
    rw [hL]
    exact IsGaussian.hasGaussianLaw_id.map L
  have hpil_gp := isGaussianProcess_brownianPillow2D hw_gp
  have hw_mean : ∀ a b, ∫ ω, w a b ω ∂P = 0 := fun a b ↦ by
    rw [hw_eq a b]
    exact integral_strongDual_stdGaussian _
  have hw_int : ∀ a b, Integrable (w a b) P := fun a b ↦ by
    rw [hw_eq a b]
    exact (innerSL ℝ (WithLp.toLp 2 (u a b))).integrable_comp IsGaussian.integrable_id
  have hpil_mean : ∀ a b, ∫ ω, brownianPillow2D (fun a' b' ↦ w a' b' ω) a b ∂P = 0 :=
    integral_brownianPillow2D w hw_int hw_mean
  have hcov_all (a b a' b' : ℝ) : cov[w a b, w a' b'; P] = u a b ⬝ᵥ u a' b' := by
    rw [hw_eq a b, hw_eq a' b']
    change cov[fun z ↦ ⟪WithLp.toLp 2 (u a b), z⟫,
      fun z ↦ ⟪WithLp.toLp 2 (u a' b'), z⟫; P] = _
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      innerSL_apply_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change u a' b' k * u a b k = u a b k * u a' b' k
    ring
  have hsum_half {x : ℝ} (hx : x ∈ ({0, 1 / 2, 1} : Set ℝ)) :
      ∑ i : Fin 2, (if ((i : ℝ) + 1) / 2 ≤ x then (1 / 2 : ℝ) else 0) = x := by
    rcases hx with rfl | rfl | rfl <;>
      · rw [Fin.sum_univ_two]
        norm_num
  have hmin_mem {x y : ℝ} (hx : x ∈ ({0, 1 / 2, 1} : Set ℝ))
      (hy : y ∈ ({0, 1 / 2, 1} : Set ℝ)) : min x y ∈ ({0, 1 / 2, 1} : Set ℝ) := by
    rcases le_total x y with h | h <;> [rwa [min_eq_left h]; rwa [min_eq_right h]]
  have hw_cov : ∀ a ∈ ({0, 1 / 2, 1} : Set ℝ), ∀ b ∈ ({0, 1 / 2, 1} : Set ℝ),
      ∀ a' ∈ ({0, 1 / 2, 1} : Set ℝ), ∀ b' ∈ ({0, 1 / 2, 1} : Set ℝ),
        cov[w a b, w a' b'; P] = min a a' * min b b' := by
    intro a ha b hb a' ha' b' hb'
    rw [hcov_all, dotProduct, Fintype.sum_prod_type]
    have hterm (i j : Fin 2) :
        u a b (i, j) * u a' b' (i, j) =
          (if ((i : ℝ) + 1) / 2 ≤ min a a' then (1 / 2 : ℝ) else 0) *
            (if ((j : ℝ) + 1) / 2 ≤ min b b' then (1 / 2 : ℝ) else 0) := by
      dsimp only [u]
      by_cases h1 : ((i : ℝ) + 1) / 2 ≤ a <;> by_cases h2 : ((i : ℝ) + 1) / 2 ≤ a' <;>
        by_cases h3 : ((j : ℝ) + 1) / 2 ≤ b <;> by_cases h4 : ((j : ℝ) + 1) / 2 ≤ b' <;>
        simp [le_min_iff, h1, h2, h3, h4]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul,
      hsum_half (hmin_mem ha ha'), hsum_half (hmin_mem hb hb')]
  have hw_nz : ∃ ω, w (1 / 2) (1 / 2) ω ≠ 0 := by
    refine ⟨EuclideanSpace.single (0, 0) 1, ?_⟩
    simp [w, Fin.sum_univ_two]
  let v : (Fin 2 × Fin 2) → ℝ :=
    u (1 / 2) (1 / 2) - (1 / 2 : ℝ) • u 1 (1 / 2) - (1 / 2 : ℝ) • u (1 / 2) 1 +
      ((1 / 2 : ℝ) * (1 / 2)) • u 1 1
  have hp_eq : (fun ω : Ω ↦ brownianPillow2D (fun a b ↦ w a b ω) (1 / 2) (1 / 2)) =
      ⇑(innerSL ℝ (WithLp.toLp 2 v)) := by
    have hv_eq : WithLp.toLp 2 v =
        WithLp.toLp 2 (u (1 / 2) (1 / 2)) - (1 / 2 : ℝ) • WithLp.toLp 2 (u 1 (1 / 2)) -
          (1 / 2 : ℝ) • WithLp.toLp 2 (u (1 / 2) 1) +
          ((1 / 2 : ℝ) * (1 / 2)) • WithLp.toLp 2 (u 1 1) := by
      ext k
      simp [v]
    ext z
    rw [brownianPillow2D_def, hw_eq, hw_eq, hw_eq, hw_eq]
    simp only [innerSL_apply_apply]
    rw [hv_eq, inner_add_left, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_smul_left]
    simp only [conj_trivial]
  have hvar : Var[fun ω ↦ brownianPillow2D (fun a b ↦ w a b ω) (1 / 2) (1 / 2); P] = 1 / 16 := by
    rw [hp_eq, ← covariance_self (innerSL ℝ (WithLp.toLp 2 v)).continuous.aemeasurable]
    change cov[fun z ↦ ⟪WithLp.toLp 2 v, z⟫, fun z ↦ ⟪WithLp.toLp 2 v, z⟫; P] = 1 / 16
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      innerSL_apply_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    change (v (0, 0) * v (0, 0) + v (0, 1) * v (0, 1)) +
        (v (1, 0) * v (1, 0) + v (1, 1) * v (1, 1)) = 1 / 16
    simp [v, u]
    norm_num
  exact ⟨Ω, inferInstance, P, hP, w, hw_gp, hpil_gp, hw_mean, hpil_mean, hw_cov, hw_nz,
    by rw [hvar]; norm_num, hvar⟩

/-- General Khmaladze rotation covariance equivalence instantiated on the vectorized planar grid
`Fin N × Fin N` of dimension `N ^ 2`. -/
theorem covariance_qProjBbFunc_khmaladzeRotation_prod_fin {N m : ℕ}
    {p r : StdSimplex ℝ≥0 (Fin N × Fin N)} (hp : ∀ j, 0 < p.weights j)
    {q s : Fin m → (Fin N × Fin N) → ℝ} (hq : IsProbOrthonormal p q)
    (hs : IsProbOrthonormal r s) (ψ₁ ψ₂ : (Fin N × Fin N) → ℝ) :
    Fintype.card (Fin N × Fin N) = N ^ 2 ∧
      cov[qProjBbFunc p q
            (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ₁)),
          qProjBbFunc p q
            (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ₂));
          stdGaussian (EuclideanSpace ℝ (Fin N × Fin N))] =
        cov[qProjBbFunc r s ψ₁, qProjBbFunc r s ψ₂;
            stdGaussian (EuclideanSpace ℝ (Fin N × Fin N))] :=
  ⟨card_prod_fin N, covariance_qProjBbFunc_khmaladzeRotation hp hq hs ψ₁ ψ₂⟩

/-- General Khmaladze rotation covariance equivalence instantiated on the colour-blind folded
index type `UpperPair N` of dimension `N * (N + 1) / 2`. -/
theorem covariance_qProjBbFunc_khmaladzeRotation_upperPair {N m : ℕ}
    {p r : StdSimplex ℝ≥0 (UpperPair N)} (hp : ∀ j, 0 < p.weights j)
    {q s : Fin m → UpperPair N → ℝ} (hq : IsProbOrthonormal p q)
    (hs : IsProbOrthonormal r s) (ψ₁ ψ₂ : UpperPair N → ℝ) :
    Fintype.card (UpperPair N) = N * (N + 1) / 2 ∧
      cov[qProjBbFunc p q
            (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ₁)),
          qProjBbFunc p q
            (khmaladzeRotationMatrix p r q s *ᵥ (likelihoodRatioDiag p r *ᵥ ψ₂));
          stdGaussian (EuclideanSpace ℝ (UpperPair N))] =
        cov[qProjBbFunc r s ψ₁, qProjBbFunc r s ψ₂;
            stdGaussian (EuclideanSpace ℝ (UpperPair N))] :=
  ⟨card_upperPair N, covariance_qProjBbFunc_khmaladzeRotation hp hq hs ψ₁ ψ₂⟩

private lemma sum_upperPair_two (f : UpperPair 2 → ℝ) :
    ∑ u : UpperPair 2, f u =
      f ⟨(0, 0), by decide⟩ + f ⟨(0, 1), by decide⟩ + f ⟨(1, 1), by decide⟩ := by
  let u00 : UpperPair 2 := ⟨(0, 0), by decide⟩
  let u01 : UpperPair 2 := ⟨(0, 1), by decide⟩
  let u11 : UpperPair 2 := ⟨(1, 1), by decide⟩
  have huniv : (Finset.univ : Finset (UpperPair 2)) = {u00, u01, u11} := by
    ext u
    rcases u with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> first | contradiction | simp_all [u00, u01, u11]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-- Concrete non-degenerate Khmaladze rotation witness on `UpperPair 2` obtained by folding two
distinct joint simplices on `Fin 2 × Fin 2` via `foldedSimplex`. -/
theorem exists_upperPair_two_khmaladze_rotation_witness :
    ∃ (h₁ h₂ : StdSimplex ℝ≥0 (Fin 2 × Fin 2)) (q s : Fin 2 → UpperPair 2 → ℝ),
      h₁ ≠ h₂ ∧
      foldedSimplex h₁ ≠ foldedSimplex h₂ ∧
      Fintype.card (UpperPair 2) = 3 ∧
      (∀ u, 0 < (foldedSimplex h₁).weights u) ∧
      (∀ u, 0 < (foldedSimplex h₂).weights u) ∧
      IsProbOrthonormal (foldedSimplex h₁) q ∧
      IsProbOrthonormal (foldedSimplex h₂) s ∧
      (khmaladzeRotationMatrix (foldedSimplex h₁) (foldedSimplex h₂) q s)ᵀ *
          diagProbMatrix (foldedSimplex h₁) *
          khmaladzeRotationMatrix (foldedSimplex h₁) (foldedSimplex h₂) q s =
        diagProbMatrix (foldedSimplex h₁) ∧
      (∀ k : Fin 2,
        khmaladzeRotationMatrix (foldedSimplex h₁) (foldedSimplex h₂) q s *ᵥ
            (likelihoodRatioDiag (foldedSimplex h₁) (foldedSimplex h₂) *ᵥ s k) =
          q k) ∧
      (∀ ψ₁ ψ₂ : UpperPair 2 → ℝ,
        cov[qProjBbFunc (foldedSimplex h₁) q
              (khmaladzeRotationMatrix (foldedSimplex h₁) (foldedSimplex h₂) q s *ᵥ
                (likelihoodRatioDiag (foldedSimplex h₁) (foldedSimplex h₂) *ᵥ ψ₁)),
            qProjBbFunc (foldedSimplex h₁) q
              (khmaladzeRotationMatrix (foldedSimplex h₁) (foldedSimplex h₂) q s *ᵥ
                (likelihoodRatioDiag (foldedSimplex h₁) (foldedSimplex h₂) *ᵥ ψ₂));
            stdGaussian (EuclideanSpace ℝ (UpperPair 2))] =
          cov[qProjBbFunc (foldedSimplex h₂) s ψ₁, qProjBbFunc (foldedSimplex h₂) s ψ₂;
              stdGaussian (EuclideanSpace ℝ (UpperPair 2))]) := by
  let w₁ : Fin 2 × Fin 2 → ℝ≥0 := fun a ↦
    if a = (0, 0) then 1 / 9 else if a = (1, 1) then 4 / 9 else 2 / 9
  let w₂ : Fin 2 × Fin 2 → ℝ≥0 := fun a ↦
    if a = (0, 0) then 4 / 9 else if a = (1, 1) then 4 / 9 else 1 / 18
  let h₁ : StdSimplex ℝ≥0 (Fin 2 × Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm w₁
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [Finsupp.coe_equivFunOnFinite_symm, w₁]
        ext
        push_cast
        norm_num }
  let h₂ : StdSimplex ℝ≥0 (Fin 2 × Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm w₂
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [Finsupp.coe_equivFunOnFinite_symm, w₂]
        ext
        push_cast
        norm_num }
  let p := foldedSimplex h₁
  let r := foldedSimplex h₂
  let q : Fin 2 → UpperPair 2 → ℝ := fun i u ↦
    if i = 0 then 1
    else if u.1 = (0, 0) then 0
    else if u.1 = (0, 1) then 3 / Real.sqrt 8
    else -(3 / Real.sqrt 8)
  let s : Fin 2 → UpperPair 2 → ℝ := fun i u ↦
    if i = 0 then 1
    else if u.1 = (0, 0) then 3 / Real.sqrt 8
    else if u.1 = (0, 1) then 0
    else -(3 / Real.sqrt 8)
  have hpr : p ≠ r := by
    intro heq
    have h00 : p.weights ⟨(0, 0), by decide⟩ = r.weights ⟨(0, 0), by decide⟩ :=
      congrArg (fun v : StdSimplex ℝ≥0 (UpperPair 2) ↦ v.weights ⟨(0, 0), by decide⟩) heq
    have h00' : ((p.weights ⟨(0, 0), by decide⟩ : ℝ≥0) : ℝ) =
        ((r.weights ⟨(0, 0), by decide⟩ : ℝ≥0) : ℝ) := congrArg NNReal.toReal h00
    simp only [p, r, foldedSimplex_weights_apply, ↓reduceIte, h₁, h₂, w₁, w₂,
      Finsupp.coe_equivFunOnFinite_symm] at h00'
    norm_num at h00'
  have hh_ne : h₁ ≠ h₂ := fun h ↦ hpr (congrArg foldedSimplex h)
  have hp_pos : ∀ u : UpperPair 2, 0 < p.weights u := fun u ↦ by
    rcases u with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp_all [p, foldedSimplex_weights_apply, h₁, w₁]
  have hr_pos : ∀ u : UpperPair 2, 0 < r.weights u := fun u ↦ by
    rcases u with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp_all [r, foldedSimplex_weights_apply, h₂, w₂]
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hterm : (3 / Real.sqrt 8) * (3 / Real.sqrt 8) = 9 / 8 := by
    rw [← sq, div_pow, hsq8]
    norm_num
  have hp00 : (p.weights ⟨(0, 0), by decide⟩ : ℝ) = 1 / 9 := by
    simp [p, foldedSimplex_weights_apply, h₁, w₁]
  have hp01 : (p.weights ⟨(0, 1), by decide⟩ : ℝ) = 4 / 9 := by
    simp [p, foldedSimplex_weights_apply, h₁, w₁]; norm_num
  have hp11 : (p.weights ⟨(1, 1), by decide⟩ : ℝ) = 4 / 9 := by
    simp [p, foldedSimplex_weights_apply, h₁, w₁]
  have hr00 : (r.weights ⟨(0, 0), by decide⟩ : ℝ) = 4 / 9 := by
    simp [r, foldedSimplex_weights_apply, h₂, w₂]
  have hr01 : (r.weights ⟨(0, 1), by decide⟩ : ℝ) = 1 / 9 := by
    simp [r, foldedSimplex_weights_apply, h₂, w₂]; norm_num
  have hr11 : (r.weights ⟨(1, 1), by decide⟩ : ℝ) = 4 / 9 := by
    simp [r, foldedSimplex_weights_apply, h₂, w₂]
  have hq_orth : IsProbOrthonormal p q := by
    intro a b
    fin_cases a <;> fin_cases b
    · simpa [probInner_eq_sum, q, onesVec_apply] using probInner_onesVec_self p
    · simp only [probInner_eq_sum, sum_upperPair_two, q, ↓reduceIte, Fin.isValue, hp00, hp01,
        hp11]
      norm_num
    · simp only [probInner_eq_sum, sum_upperPair_two, q, ↓reduceIte, Fin.isValue, hp00, hp01,
        hp11]
      norm_num
    · simp only [probInner_eq_sum, sum_upperPair_two, q, ↓reduceIte, Fin.isValue, hp00, hp01,
        hp11]
      norm_num [hterm]
  have hs_orth : IsProbOrthonormal r s := by
    intro a b
    fin_cases a <;> fin_cases b
    · simpa [probInner_eq_sum, s, onesVec_apply] using probInner_onesVec_self r
    · simp only [probInner_eq_sum, sum_upperPair_two, s, ↓reduceIte, Fin.isValue, hr00, hr01,
        hr11]
      norm_num
    · simp only [probInner_eq_sum, sum_upperPair_two, s, ↓reduceIte, Fin.isValue, hr00, hr01,
        hr11]
      norm_num
    · simp only [probInner_eq_sum, sum_upperPair_two, s, ↓reduceIte, Fin.isValue, hr00, hr01,
        hr11]
      norm_num [hterm]
  exact ⟨h₁, h₂, q, s, hh_ne, hpr, card_upperPair 2, hp_pos, hr_pos, hq_orth, hs_orth,
    khmaladzeRotationMatrix_isometry p r q s,
    khmaladzeRotationMatrix_mulVec hp_pos hq_orth hs_orth,
    fun ψ₁ ψ₂ ↦ (covariance_qProjBbFunc_khmaladzeRotation_upperPair hp_pos hq_orth hs_orth ψ₁ ψ₂).2⟩

end Section28Extensions

/-! ### Part C: Section 3.1 & 3.3 KT1 Regression Completions and Witnesses -/

section Section3Extensions

private lemma integral_sub_mean_mul_eq_cov_ext {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, (X ω - P[X]) * Y ω ∂P = cov[X, Y; P] := by
  have h1 : Integrable (fun ω ↦ (X ω - P[X]) * (Y ω - P[Y])) P :=
    (hX.sub (memLp_const _)).integrable_mul (hY.sub (memLp_const _))
  have h2 : Integrable (fun ω ↦ (X ω - P[X]) * P[Y]) P :=
    ((hX.integrable one_le_two).sub (integrable_const _)).mul_const _
  have h_eq : (fun ω ↦ (X ω - P[X]) * Y ω) =
      fun ω ↦ (X ω - P[X]) * (Y ω - P[Y]) + (X ω - P[X]) * P[Y] := by
    ext ω; ring
  rw [h_eq, integral_add h1 h2, integral_mul_const,
    integral_sub (hX.integrable one_le_two) (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self, zero_mul, add_zero]
  rfl

private lemma integral_indicator_Ioi_one_eq_one_sub_ext {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (t : ℝ) :
    ∫ x, (Set.Ioi t).indicator (1 : ℝ → ℝ) x ∂μ = 1 - μ.real (Set.Iic t) := by
  have hcompl := measureReal_add_measureReal_compl (μ := μ) (s := Set.Iic t) measurableSet_Iic
  rw [probReal_univ] at hcompl
  rw [integral_indicator measurableSet_Ioi]
  simp only [Pi.one_apply]
  rw [setIntegral_const, smul_eq_mul, mul_one, ← Set.compl_Iic]
  linarith

private lemma memLp_empSampleMean_ext {α Ω : Type*} {mα : MeasurableSpace α}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure α} {X : ℕ → Ω → α}
    (hlaw : ∀ i, HasLaw (X i) μ P) {g : α → ℝ} (hg : MemLp g 2 μ) (n : ℕ) :
    MemLp (empSampleMean X n g) 2 P := by
  have hsum : MemLp (∑ i ∈ Finset.range n, fun ω ↦ g (X i ω)) 2 P :=
    memLp_finsetSum' (Finset.range n) fun i _ ↦ (hlaw i).memLp_fun_comp hg
  have h_eq : empSampleMean X n g =
      fun ω ↦ (1 / (n : ℝ)) * (∑ i ∈ Finset.range n, fun ω' ↦ g (X i ω')) ω := by
    ext ω; simp [empSampleMean_def]
  rw [h_eq]
  exact hsum.const_mul (1 / (n : ℝ))

/-- Exact parameter recovery in the two-regressor linear model `Y = a * X₁ + b * X₂ + ε` when
`cov[X₁, ε; P] = 0`, `cov[X₂, ε; P] = 0`, and `twoRegCovMatrix X₁ X₂ P` is invertible. -/
theorem twoRegCovMatrix_inv_mulVec_of_linear_model {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ Y ε : Ω → ℝ} {a b : ℝ}
    (hY_eq : Y = fun ω ↦ a * X₁ ω + b * X₂ ω + ε ω)
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hε : MemLp ε 2 P)
    (hcov₁ : cov[X₁, ε; P] = 0) (hcov₂ : cov[X₂, ε; P] = 0)
    (hdet : (twoRegCovMatrix X₁ X₂ P).det ≠ 0) :
    (twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ
        ![∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P, ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P] =
      ![a, b] ∧
      ∀ ω, twoRegCenteredPredictor X₁ X₂ Y P ω = a * X₁ ω + b * X₂ ω := by
  have hY : MemLp Y 2 P := by
    rw [hY_eq]
    exact ((hX₁.const_mul a).add (hX₂.const_mul b)).add hε
  have hcovY (X : Ω → ℝ) (hX : MemLp X 2 P) (hXc : cov[X, ε; P] = 0) :
      cov[X, Y; P] = a * cov[X, X₁; P] + b * cov[X, X₂; P] := by
    rw [hY_eq]
    change cov[X, (fun ω ↦ a * X₁ ω) + (fun ω ↦ b * X₂ ω) + ε; P] = _
    rw [covariance_add_right hX ((hX₁.const_mul a).add (hX₂.const_mul b)) hε, hXc, add_zero,
      covariance_add_right hX (hX₁.const_mul a) (hX₂.const_mul b),
      covariance_const_mul_right, covariance_const_mul_right]
  have hrhs :
      ![∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P, ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P] =
        twoRegCovMatrix X₁ X₂ P *ᵥ ![a, b] := by
    rw [integral_sub_mean_mul_eq_cov_ext hX₁ hY, integral_sub_mean_mul_eq_cov_ext hX₂ hY,
      hcovY X₁ hX₁ hcov₁, hcovY X₂ hX₂ hcov₂, covariance_self hX₁.aemeasurable,
      covariance_self hX₂.aemeasurable]
    ext i
    fin_cases i <;> simp [twoRegCovMatrix_def, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hbeta :
      (twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ
          ![∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P, ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P] =
        ![a, b] := by
    rw [hrhs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.one_mulVec]
  refine ⟨hbeta, fun ω ↦ ?_⟩
  rw [twoRegCenteredPredictor_def, hbeta]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- Diagonalization of the two-regressor covariance matrix when replacing `scoreRegressor` by
`centeredScoreRegressor`. -/
theorem twoRegCovMatrix_survival_centeredScore_diag {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {h : ℝ → ℝ} (hh : MemLp h 2 μ) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (hsurv : 1 - μ.real (Set.Iic t) ≠ 0) :
    twoRegCovMatrix (survivalRegressor X n t) (centeredScoreRegressor μ X n h t) P =
      Matrix.diagonal
        ![Var[survivalRegressor X n t; P], Var[centeredScoreRegressor μ X n h t; P]] := by
  have h01 : cov[survivalRegressor X n t, centeredScoreRegressor μ X n h t; P] = 0 :=
    cov_survivalRegressor_centeredScoreRegressor_eq_zero hind hlaw hh hn hsurv
  have h10 : cov[centeredScoreRegressor μ X n h t, survivalRegressor X n t; P] = 0 := by
    rw [covariance_comm, h01]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10]

/-- Exact centered KT1 linear predictor formula for `intervalCountRegressand` on
`survivalRegressor` and `scoreRegressor`. -/
theorem twoRegCenteredPredictor_survival_score_intervalCount {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {h : ℝ → ℝ} (hh : MemLp h 2 μ) {n : ℕ} (hn : 0 < n) {t Δt : ℝ} (hΔ : 0 ≤ Δt) (ω : Ω) :
    twoRegCenteredPredictor (survivalRegressor X n t) (scoreRegressor X n h t)
        (intervalCountRegressand X n t Δt) P ω =
      ![survivalRegressor X n t ω, scoreRegressor X n h t ω] ⬝ᵥ
        ((twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P)⁻¹ *ᵥ
          ((1 / (n : ℝ)) •
            ![(μ.real (Set.Iic (t + Δt)) - μ.real (Set.Iic t)) -
                (μ.real (Set.Iic (t + Δt)) - μ.real (Set.Iic t)) * (1 - μ.real (Set.Iic t)),
              (∫ x, (Set.Ioc t (t + Δt)).indicator h x ∂μ) -
                (μ.real (Set.Iic (t + Δt)) - μ.real (Set.Iic t)) *
                  (∫ x, (Set.Ioi t).indicator h x ∂μ)])) := by
  have hx₁ : MemLp (survivalRegressor X n t) 2 P := by
    rw [show survivalRegressor X n t = empSampleMean X n ((Set.Ioi t).indicator 1) from
      funext fun ω' ↦ survivalRegressor_def X n t ω']
    exact memLp_empSampleMean_ext hlaw
      ((memLp_const (1 : ℝ)).indicator measurableSet_Ioi.nullMeasurableSet) n
  have hx₂ : MemLp (scoreRegressor X n h t) 2 P := by
    rw [show scoreRegressor X n h t = empSampleMean X n ((Set.Ioi t).indicator h) from
      funext fun ω' ↦ scoreRegressor_def X n h t ω']
    exact memLp_empSampleMean_ext hlaw (hh.indicator measurableSet_Ioi.nullMeasurableSet) n
  have hy : MemLp (intervalCountRegressand X n t Δt) 2 P := by
    rw [show intervalCountRegressand X n t Δt =
        empSampleMean X n ((Set.Ioc t (t + Δt)).indicator 1) from
      funext fun ω' ↦ intervalCountRegressand_def X n t Δt ω']
    exact memLp_empSampleMean_ext hlaw
      ((memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet) n
  have h1 :
      ∫ ω', (survivalRegressor X n t ω' - P[survivalRegressor X n t]) *
          intervalCountRegressand X n t Δt ω' ∂P =
        cov[intervalCountRegressand X n t Δt, survivalRegressor X n t; P] := by
    rw [integral_sub_mean_mul_eq_cov_ext hx₁ hy, covariance_comm]
  have h2 :
      ∫ ω', (scoreRegressor X n h t ω' - P[scoreRegressor X n h t]) *
          intervalCountRegressand X n t Δt ω' ∂P =
        cov[intervalCountRegressand X n t Δt, scoreRegressor X n h t; P] := by
    rw [integral_sub_mean_mul_eq_cov_ext hx₂ hy, covariance_comm]
  rw [twoRegCenteredPredictor_def, h1, h2,
    cov_intervalCountRegressand_survivalRegressor hind hlaw hn hΔ,
    cov_intervalCountRegressand_scoreRegressor hind hlaw hh hn hΔ]
  rfl

/-- Sherman–Morrison moment inversion identity: if `Cᵀ = C`, `C *ᵥ e₀ = m`, and `g 0 = 1`,
then `(C - m mᵀ)⁻¹ *ᵥ (g - m) = C⁻¹ *ᵥ g`. -/
theorem shermanMorrison_moment_sub_outer_mulVec {k : ℕ} [NeZero k]
    (C : Matrix (Fin k) (Fin k) ℝ) (m g : Fin k → ℝ)
    (hCsym : Cᵀ = C) (hCe : C *ᵥ (fun j ↦ if j = 0 then 1 else 0) = m)
    (hg0 : g 0 = 1) (hC_det : IsUnit C.det)
    (hS_det : IsUnit (C - Matrix.vecMulVec m m).det) :
    (C - Matrix.vecMulVec m m)⁻¹ *ᵥ (g - m) = C⁻¹ *ᵥ g := by
  let e₀ : Fin k → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hC_inv : C *ᵥ (C⁻¹ *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC_det, Matrix.one_mulVec]
  have hdot_m : m ⬝ᵥ (C⁻¹ *ᵥ g) = 1 := by
    calc
      m ⬝ᵥ (C⁻¹ *ᵥ g) = (C *ᵥ e₀) ⬝ᵥ (C⁻¹ *ᵥ g) := by rw [hCe]
      _ = e₀ ⬝ᵥ (Cᵀ *ᵥ (C⁻¹ *ᵥ g)) := by
            symm
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = e₀ ⬝ᵥ g := by rw [hCsym, hC_inv]
      _ = g 0 := by simp [e₀, dotProduct]
      _ = 1 := hg0
  have hmul_S : (C - Matrix.vecMulVec m m) *ᵥ (C⁻¹ *ᵥ g) = g - m := by
    rw [Matrix.sub_mulVec, hC_inv]
    congr 1
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_assoc, ← Finset.mul_sum]
    change m i * (m ⬝ᵥ (C⁻¹ *ᵥ g)) = m i
    rw [hdot_m, mul_one]
  rw [← hmul_S, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mulVec]

/-- Future conditional second-moment matrix on `(t, ∞)` of `(1, h)` under `μ`. -/
def futureSecondMomentMatrix (μ : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![∫ x, (Set.Ioi t).indicator 1 x ∂μ, ∫ x, (Set.Ioi t).indicator h x ∂μ;
     ∫ x, (Set.Ioi t).indicator h x ∂μ, ∫ x, (Set.Ioi t).indicator (fun y ↦ h y * h y) x ∂μ]

/-- Unfolding lemma for `Papers.arxiv_2101_07795.futureSecondMomentMatrix`. -/
lemma futureSecondMomentMatrix_def (μ : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) :
    futureSecondMomentMatrix μ h t =
      !![∫ x, (Set.Ioi t).indicator 1 x ∂μ, ∫ x, (Set.Ioi t).indicator h x ∂μ;
         ∫ x, (Set.Ioi t).indicator h x ∂μ,
         ∫ x, (Set.Ioi t).indicator (fun y ↦ h y * h y) x ∂μ] := by
  unfold futureSecondMomentMatrix; rfl

@[simp, grind =]
lemma futureSecondMomentMatrix_zero_zero (μ : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) :
    futureSecondMomentMatrix μ h t 0 0 = ∫ x, (Set.Ioi t).indicator 1 x ∂μ := by
  rw [futureSecondMomentMatrix_def]; rfl

@[simp, grind =]
lemma futureSecondMomentMatrix_zero_one (μ : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) :
    futureSecondMomentMatrix μ h t 0 1 = ∫ x, (Set.Ioi t).indicator h x ∂μ := by
  rw [futureSecondMomentMatrix_def]; rfl

@[simp, grind =]
lemma futureSecondMomentMatrix_one_zero (μ : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) :
    futureSecondMomentMatrix μ h t 1 0 = ∫ x, (Set.Ioi t).indicator h x ∂μ := by
  rw [futureSecondMomentMatrix_def]; rfl

@[simp, grind =]
lemma futureSecondMomentMatrix_one_one (μ : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) :
    futureSecondMomentMatrix μ h t 1 1 =
      ∫ x, (Set.Ioi t).indicator (fun y ↦ h y * h y) x ∂μ := by
  rw [futureSecondMomentMatrix_def]; rfl

/-- Exact rank-one decomposition `(1/n)(C - m mᵀ) = Covar(x₁ₜ, x₂ₜ)` connecting
`futureSecondMomentMatrix` to `twoRegCovMatrix`. -/
theorem twoRegCovMatrix_survival_score_eq_smul_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {h : ℝ → ℝ} (hh : MemLp h 2 μ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    let m : Fin 2 → ℝ := ![1 - μ.real (Set.Iic t), ∫ x, (Set.Ioi t).indicator h x ∂μ]
    (1 / (n : ℝ)) • (futureSecondMomentMatrix μ h t - Matrix.vecMulVec m m) =
      twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P := by
  dsimp only
  have hg₂ : MemLp ((Set.Ioi t).indicator h) 2 μ := hh.indicator measurableSet_Ioi.nullMeasurableSet
  have hvar2 :
      Var[scoreRegressor X n h t; P] =
        (1 / (n : ℝ)) *
          ((∫ x, (Set.Ioi t).indicator (fun y ↦ h y * h y) x ∂μ) -
            (∫ x, (Set.Ioi t).indicator h x ∂μ) * (∫ x, (Set.Ioi t).indicator h x ∂μ)) := by
    have h2_eq : scoreRegressor X n h t = empSampleMean X n ((Set.Ioi t).indicator h) :=
      funext fun ω ↦ scoreRegressor_def X n h t ω
    have hmeas : AEMeasurable (scoreRegressor X n h t) P := by
      rw [h2_eq]
      exact (memLp_empSampleMean_ext hlaw hg₂ n).aemeasurable
    have hprod :
        ∀ x, ((Set.Ioi t).indicator h x) * ((Set.Ioi t).indicator h x) =
          (Set.Ioi t).indicator (fun y ↦ h y * h y) x := fun x ↦ by
      by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
    rw [← covariance_self hmeas, h2_eq, cov_empSampleMean_eq hind hlaw hg₂ hg₂ hn]
    simp_rw [hprod]
  have h01 := cov_survivalRegressor_scoreRegressor hind hlaw hh hn t
  have h10 :
      cov[scoreRegressor X n h t, survivalRegressor X n t; P] =
        (1 / (n : ℝ)) * (μ.real (Set.Iic t) * ∫ x, (Set.Ioi t).indicator h x ∂μ) := by
    rw [covariance_comm, h01]
  have h00 := variance_survivalRegressor hind hlaw hn t
  have hI1 := integral_indicator_Ioi_one_eq_one_sub_ext (μ := μ) t
  ext i j
  fin_cases i <;> fin_cases j
  · change (1 / (n : ℝ)) * (futureSecondMomentMatrix μ h t 0 0 -
        (1 - μ.real (Set.Iic t)) * (1 - μ.real (Set.Iic t))) =
      twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P 0 0
    rw [futureSecondMomentMatrix_zero_zero, twoRegCovMatrix_zero_zero, hI1, h00]; ring
  · change (1 / (n : ℝ)) * (futureSecondMomentMatrix μ h t 0 1 -
        (1 - μ.real (Set.Iic t)) * ∫ x, (Set.Ioi t).indicator h x ∂μ) =
      twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P 0 1
    rw [futureSecondMomentMatrix_zero_one, twoRegCovMatrix_zero_one, h01]; ring
  · change (1 / (n : ℝ)) * (futureSecondMomentMatrix μ h t 1 0 -
        (∫ x, (Set.Ioi t).indicator h x ∂μ) * (1 - μ.real (Set.Iic t))) =
      twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P 1 0
    rw [futureSecondMomentMatrix_one_zero, twoRegCovMatrix_one_zero, h10]; ring
  · change (1 / (n : ℝ)) * (futureSecondMomentMatrix μ h t 1 1 -
        (∫ x, (Set.Ioi t).indicator h x ∂μ) * ∫ x, (Set.Ioi t).indicator h x ∂μ) =
      twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P 1 1
    rw [futureSecondMomentMatrix_one_one, twoRegCovMatrix_one_one, hvar2]

/-- Sherman–Morrison Koul–Swordson equivalence: inverting `twoRegCovMatrix` on the centered score
increment `(1/n)(g - m)` recovers `C⁻¹ *ᵥ g` cleanly. -/
theorem twoRegCovMatrix_inv_mulVec_eq_futureSecondMoment_inv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {h : ℝ → ℝ} (hh : MemLp h 2 μ) {n : ℕ} (hn : 0 < n) (t h_t : ℝ)
    (hC_det : (futureSecondMomentMatrix μ h t).det ≠ 0)
    (hS_det : (twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P).det ≠ 0) :
    let m : Fin 2 → ℝ := ![1 - μ.real (Set.Iic t), ∫ x, (Set.Ioi t).indicator h x ∂μ]
    (twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P)⁻¹ *ᵥ
        ((1 / (n : ℝ)) • (![1, h_t] - m)) =
      (futureSecondMomentMatrix μ h t)⁻¹ *ᵥ ![1, h_t] := by
  dsimp only
  let C := futureSecondMomentMatrix μ h t
  let m : Fin 2 → ℝ := ![1 - μ.real (Set.Iic t), ∫ x, (Set.Ioi t).indicator h x ∂μ]
  let S := C - Matrix.vecMulVec m m
  have hcov :
      twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P = (1 / (n : ℝ)) • S :=
    (twoRegCovMatrix_survival_score_eq_smul_sub hind hlaw hh hn t).symm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdet_S : S.det ≠ 0 := by
    intro h0
    apply hS_det
    rw [hcov, Matrix.det_smul, h0, mul_zero]
  have hinv : ((1 / (n : ℝ)) • S)⁻¹ = (n : ℝ) • S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv _ (Ne.isUnit hdet_S), one_div, inv_mul_cancel₀ hn_ne, one_smul]
  have hCsym : Cᵀ = C := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C]
  have hCe : C *ᵥ (fun j : Fin 2 ↦ if j = 0 then 1 else 0) = m := by
    ext i
    fin_cases i
    · simp [C, m, mulVec, dotProduct, integral_indicator_Ioi_one_eq_one_sub_ext t]
    · simp [C, m, mulVec, dotProduct]
  have hSM := shermanMorrison_moment_sub_outer_mulVec C m ![1, h_t] hCsym hCe rfl
    (Ne.isUnit hC_det) (Ne.isUnit hdet_S)
  rw [hcov, hinv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, one_div, mul_inv_cancel₀ hn_ne,
    one_smul]
  exact hSM

/-- Unscaled version of `twoRegCovMatrix_inv_mulVec_eq_futureSecondMoment_inv` matching the factored
equation with `(n : ℝ) •` on the right-hand side. -/
theorem twoRegCovMatrix_inv_mulVec_sub_eq_smul_futureSecondMoment_inv {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {h : ℝ → ℝ} (hh : MemLp h 2 μ)
    {n : ℕ} (hn : 0 < n) (t h_t : ℝ) (hC_det : (futureSecondMomentMatrix μ h t).det ≠ 0)
    (hS_det : (twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P).det ≠ 0) :
    let m : Fin 2 → ℝ := ![1 - μ.real (Set.Iic t), ∫ x, (Set.Ioi t).indicator h x ∂μ]
    (twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P)⁻¹ *ᵥ (![1, h_t] - m) =
      (n : ℝ) • ((futureSecondMomentMatrix μ h t)⁻¹ *ᵥ ![1, h_t]) := by
  dsimp only
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hbase :=
    twoRegCovMatrix_inv_mulVec_eq_futureSecondMoment_inv hind hlaw hh hn t h_t hC_det hS_det
  calc
    (twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P)⁻¹ *ᵥ (![1, h_t] - _)
        = (n : ℝ) •
            ((twoRegCovMatrix (survivalRegressor X n t) (scoreRegressor X n h t) P)⁻¹ *ᵥ
              ((1 / (n : ℝ)) • (![1, h_t] - _))) := by
          rw [Matrix.mulVec_smul, smul_smul, one_div, mul_inv_cancel₀ hn_ne, one_smul]
    _ = (n : ℝ) • ((futureSecondMomentMatrix μ h t)⁻¹ *ᵥ ![1, h_t]) := by rw [hbase]

private def uniformFin3 : Measure (Fin 3) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (1 / 3 : ℝ≥0∞) • Measure.dirac 1 +
    (1 / 3 : ℝ≥0∞) • Measure.dirac 2

private lemma isProbabilityMeasure_uniformFin3 : IsProbabilityMeasure uniformFin3 := ⟨by
  simp only [uniformFin3, add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [show (1 / 3 : ℝ≥0∞) + 1 / 3 + 1 / 3 = (3 : ℝ≥0∞) * (1 / 3) by ring, one_div,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

private lemma integral_uniformFin3 (g : ℝ → ℝ) :
    ∫ x, g x ∂(uniformFin3.map (fun j : Fin 3 ↦ ((j : ℕ) : ℝ))) =
      (g 0 + g 1 + g 2) / 3 := by
  have hm : Measurable (fun j : Fin 3 ↦ ((j : ℕ) : ℝ)) := measurable_of_countable _
  let μ0 : Measure ℝ := (1 / 3 : ℝ≥0∞) • Measure.dirac (0 : ℝ)
  let μ1 : Measure ℝ := (1 / 3 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  let μ2 : Measure ℝ := (1 / 3 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
  have hmap : uniformFin3.map (fun j : Fin 3 ↦ ((j : ℕ) : ℝ)) = μ0 + μ1 + μ2 := by
    rw [uniformFin3, Measure.map_add _ _ hm, Measure.map_add _ _ hm,
      Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm,
      Measure.map_dirac' hm]
    norm_num [μ0, μ1, μ2]
  have hi0 : Integrable g μ0 := (integrable_dirac (by simp)).smul_measure (by simp)
  have hi1 : Integrable g μ1 := (integrable_dirac (by simp)).smul_measure (by simp)
  have hi2 : Integrable g μ2 := (integrable_dirac (by simp)).smul_measure (by simp)
  rw [hmap, integral_add_measure (hi0.add_measure hi1) hi2, integral_add_measure hi0 hi1,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac]
  norm_num
  ring

private lemma measureReal_uniformFin3 (s : Set ℝ) (hs : MeasurableSet s) :
    (uniformFin3.map (fun j : Fin 3 ↦ ((j : ℕ) : ℝ))).real s =
      (s.indicator (1 : ℝ → ℝ) 0 + s.indicator (1 : ℝ → ℝ) 1 +
        s.indicator (1 : ℝ → ℝ) 2) / 3 := by
  have h := integral_uniformFin3 (s.indicator (1 : ℝ → ℝ))
  rw [integral_indicator hs] at h
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

private lemma kt1_witness_setup :
    let _ := isProbabilityMeasure_uniformFin3
    let P : Measure (ℕ → Fin 3) := Measure.infinitePi (fun _ ↦ uniformFin3)
    let X : ℕ → (ℕ → Fin 3) → ℝ := fun i ω ↦ ((ω i : ℕ) : ℝ)
    let μ : Measure ℝ := uniformFin3.map (fun j : Fin 3 ↦ ((j : ℕ) : ℝ))
    IsProbabilityMeasure P ∧
    IsProbabilityMeasure μ ∧
    iIndepFun X P ∧
    (∀ i, HasLaw (X i) μ P) ∧
    MemLp (id : ℝ → ℝ) 2 μ ∧
    1 - μ.real (Set.Iic (1 / 2 : ℝ)) ≠ 0 ∧
    twoRegCovMatrix (survivalRegressor X 2 (1 / 2)) (scoreRegressor X 2 id (1 / 2)) P =
      !![1 / 9, 1 / 6; 1 / 6, 1 / 3] ∧
    (twoRegCovMatrix (survivalRegressor X 2 (1 / 2)) (scoreRegressor X 2 id (1 / 2)) P).det ≠ 0 ∧
    (futureSecondMomentMatrix μ id (1 / 2)).det ≠ 0 := by
  let _ := isProbabilityMeasure_uniformFin3
  let P : Measure (ℕ → Fin 3) := Measure.infinitePi (fun _ ↦ uniformFin3)
  let X : ℕ → (ℕ → Fin 3) → ℝ := fun i ω ↦ ((ω i : ℕ) : ℝ)
  let μ : Measure ℝ := uniformFin3.map (fun j : Fin 3 ↦ ((j : ℕ) : ℝ))
  have hm : Measurable (fun j : Fin 3 ↦ ((j : ℕ) : ℝ)) := measurable_of_countable _
  have hP : IsProbabilityMeasure P := inferInstance
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr isProbabilityMeasure_uniformFin3
  have hind : iIndepFun X P := iIndepFun_infinitePi (fun _ ↦ hm)
  have hlaw : ∀ i, HasLaw (X i) μ P := fun i ↦
    { aemeasurable := (hm.comp (measurable_pi_apply i)).aemeasurable
      map_eq := by
        change (Measure.infinitePi (fun _ ↦ uniformFin3)).map
          ((fun j : Fin 3 ↦ ((j : ℕ) : ℝ)) ∘ fun ω : ℕ → Fin 3 ↦ ω i) = μ
        rw [← Measure.map_map hm (measurable_pi_apply i), Measure.infinitePi_map_eval] }
  have hmem : MemLp (id : ℝ → ℝ) 2 μ := by
    have hmap : MemLp (id : ℝ → ℝ) 2 (uniformFin3.map (fun j : Fin 3 ↦ ((j : ℕ) : ℝ))) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mpr
        (MemLp.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun j ↦ by
          fin_cases j <;> norm_num))
    exact hmap
  have hIic : μ.real (Set.Iic (1 / 2 : ℝ)) = 1 / 3 := by
    rw [measureReal_uniformFin3 _ measurableSet_Iic]
    norm_num [Set.indicator]
  have hsurv : 1 - μ.real (Set.Iic (1 / 2 : ℝ)) ≠ 0 := by
    rw [hIic]; norm_num
  have hI1 : ∫ x, (Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) x ∂μ = 2 / 3 := by
    rw [integral_indicator_Ioi_one_eq_one_sub_ext, hIic]
    norm_num
  have hIh : ∫ x, (Set.Ioi (1 / 2 : ℝ)).indicator id x ∂μ = 1 := by
    rw [integral_uniformFin3]
    norm_num [Set.indicator]
  have hIhh : ∫ x, (Set.Ioi (1 / 2 : ℝ)).indicator (fun y : ℝ ↦ y * y) x ∂μ = 5 / 3 := by
    rw [integral_uniformFin3]
    norm_num [Set.indicator]
  have hcov_eq :
      twoRegCovMatrix (survivalRegressor X 2 (1 / 2)) (scoreRegressor X 2 id (1 / 2)) P =
        !![1 / 9, 1 / 6; 1 / 6, 1 / 3] := by
    rw [← twoRegCovMatrix_survival_score_eq_smul_sub hind hlaw hmem zero_lt_two (1 / 2)]
    ext i j
    fin_cases i <;> fin_cases j
    · change (1 / (2 : ℝ)) * (futureSecondMomentMatrix μ id (1 / 2) 0 0 -
          (1 - μ.real (Set.Iic (1 / 2))) * (1 - μ.real (Set.Iic (1 / 2)))) = 1 / 9
      rw [futureSecondMomentMatrix_zero_zero, hI1, hIic]; norm_num
    · change (1 / (2 : ℝ)) * (futureSecondMomentMatrix μ id (1 / 2) 0 1 -
          (1 - μ.real (Set.Iic (1 / 2))) * ∫ x, (Set.Ioi (1 / 2 : ℝ)).indicator id x ∂μ) = 1 / 6
      rw [futureSecondMomentMatrix_zero_one, hIh, hIic]; norm_num
    · change (1 / (2 : ℝ)) * (futureSecondMomentMatrix μ id (1 / 2) 1 0 -
          (∫ x, (Set.Ioi (1 / 2 : ℝ)).indicator id x ∂μ) * (1 - μ.real (Set.Iic (1 / 2)))) = 1 / 6
      rw [futureSecondMomentMatrix_one_zero, hIh, hIic]; norm_num
    · change (1 / (2 : ℝ)) * (futureSecondMomentMatrix μ id (1 / 2) 1 1 -
          (∫ x, (Set.Ioi (1 / 2 : ℝ)).indicator id x ∂μ) *
            ∫ x, (Set.Ioi (1 / 2 : ℝ)).indicator id x ∂μ) = 1 / 3
      rw [futureSecondMomentMatrix_one_one]; dsimp only [id]; rw [hIhh, hIh]; norm_num
  have hdet :
      (twoRegCovMatrix (survivalRegressor X 2 (1 / 2)) (scoreRegressor X 2 id (1 / 2)) P).det ≠
        0 := by
    rw [hcov_eq, Matrix.det_fin_two_of]
    norm_num
  have hC_eq : futureSecondMomentMatrix μ id (1 / 2) = !![2 / 3, 1; 1, 5 / 3] := by
    ext i j
    fin_cases i <;> fin_cases j
    · change futureSecondMomentMatrix μ id (1 / 2) 0 0 = 2 / 3
      rw [futureSecondMomentMatrix_zero_zero, hI1]
    · change futureSecondMomentMatrix μ id (1 / 2) 0 1 = 1
      rw [futureSecondMomentMatrix_zero_one, hIh]
    · change futureSecondMomentMatrix μ id (1 / 2) 1 0 = 1
      rw [futureSecondMomentMatrix_one_zero, hIh]
    · change futureSecondMomentMatrix μ id (1 / 2) 1 1 = 5 / 3
      rw [futureSecondMomentMatrix_one_one]; dsimp only [id]; rw [hIhh]
  have hC_det : (futureSecondMomentMatrix μ id (1 / 2)).det ≠ 0 := by
    rw [hC_eq, Matrix.det_fin_two_of]
    norm_num
  exact ⟨hP, hμ, hind, hlaw, hmem, hsurv, hcov_eq, hdet, hC_det⟩

/-- Concrete divergence witness showing that when `E[Y] ≠ 0`, the uncentered predictor
(`\eqref{e 28}`) differs from the centered predictor (`\eqref{e 45}`), fails to satisfy the normal
equation `Cov(X₁, Y - \widehat{Y}) = 0`, and its RHS `(1/n) • ![1, h_t]` differs from
`(1/n) • (![1, h_t] - m)`. -/
theorem exists_e28_and_e29_divergence_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (X : ℕ → Ω → ℝ) (h : ℝ → ℝ)
      (t Δt h_t : ℝ) (ω : Ω),
      let X₁ := survivalRegressor X 2 t
      let X₂ := scoreRegressor X 2 h t
      let Y := intervalCountRegressand X 2 t Δt
      let m : Fin 2 → ℝ := ![1 - μ.real (Set.Iic t), ∫ x, (Set.Ioi t).indicator h x ∂μ]
      iIndepFun X P ∧
      (∀ i, HasLaw (X i) μ P) ∧
      MemLp h 2 μ ∧
      (twoRegCovMatrix X₁ X₂ P).det ≠ 0 ∧
      ∫ ω', Y ω' ∂P ≠ 0 ∧
      twoRegUncenteredPredictor X₁ X₂ Y P ω ≠ twoRegCenteredPredictor X₁ X₂ Y P ω ∧
      cov[X₁, fun ω' ↦ Y ω' - twoRegUncenteredPredictor X₁ X₂ Y P ω'; P] ≠ 0 ∧
      (twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ ((1 / (2 : ℝ)) • ![1, h_t]) ≠
        (twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ ((1 / (2 : ℝ)) • (![1, h_t] - m)) := by
  let _ := isProbabilityMeasure_uniformFin3
  let P : Measure (ℕ → Fin 3) := Measure.infinitePi (fun _ ↦ uniformFin3)
  let X : ℕ → (ℕ → Fin 3) → ℝ := fun i ω ↦ ((ω i : ℕ) : ℝ)
  let μ : Measure ℝ := uniformFin3.map (fun j : Fin 3 ↦ ((j : ℕ) : ℝ))
  rcases kt1_witness_setup with ⟨hP, hμ, hind, hlaw, hmem, _, hcov_eq, hdet, _⟩
  let t : ℝ := 1 / 2
  let Δt : ℝ := 1
  let h_t : ℝ := 1 / 2
  let X₁ := survivalRegressor X 2 t
  let X₂ := scoreRegressor X 2 id t
  let Y := intervalCountRegressand X 2 t Δt
  let ω₀ : ℕ → Fin 3 := fun _ ↦ 1
  have hx₁_mem : MemLp X₁ 2 P := by
    rw [show X₁ = empSampleMean X 2 ((Set.Ioi t).indicator 1) from
      funext fun ω' ↦ survivalRegressor_def X 2 t ω']
    exact memLp_empSampleMean_ext hlaw
      ((memLp_const (1 : ℝ)).indicator measurableSet_Ioi.nullMeasurableSet) 2
  have hx₂_mem : MemLp X₂ 2 P := by
    rw [show X₂ = empSampleMean X 2 ((Set.Ioi t).indicator id) from
      funext fun ω' ↦ scoreRegressor_def X 2 id t ω']
    exact memLp_empSampleMean_ext hlaw (hmem.indicator measurableSet_Ioi.nullMeasurableSet) 2
  have hy_mem : MemLp Y 2 P := by
    rw [show Y = empSampleMean X 2 ((Set.Ioc t (t + Δt)).indicator 1) from
      funext fun ω' ↦ intervalCountRegressand_def X 2 t Δt ω']
    exact memLp_empSampleMean_ext hlaw
      ((memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet) 2
  have hEX1 : ∫ ω', X₁ ω' ∂P = 2 / 3 := by
    have hmean : ∀ ω', X₁ ω' = (1 / (2 : ℝ)) * ∑ i ∈ Finset.range 2,
        (Set.Ioi t).indicator (1 : ℝ → ℝ) (X i ω') := fun ω' ↦ by
      simp [X₁, survivalRegressor_def, empSampleMean_def]
    have hcomp (i : ℕ) : ∫ ω', (Set.Ioi t).indicator (1 : ℝ → ℝ) (X i ω') ∂P = 2 / 3 := by
      have hm_ind : Measurable ((Set.Ioi t).indicator (1 : ℝ → ℝ)) :=
        measurable_const.indicator measurableSet_Ioi
      have heq := (hlaw i).integral_comp hm_ind.aestronglyMeasurable
      simp only [Function.comp_def] at heq
      rw [heq, integral_uniformFin3]
      norm_num [t, Set.indicator]
    rw [integral_congr_ae (Eventually.of_forall hmean), integral_const_mul]
    simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hi (i : ℕ) : Integrable (fun ω' ↦ (Set.Ioi t).indicator (1 : ℝ → ℝ) (X i ω')) P :=
      (hlaw i).integrable_fun_comp ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
    rw [integral_add (hi 0) (hi 1), hcomp 0, hcomp 1]
    norm_num
  have hEX2 : ∫ ω', X₂ ω' ∂P = 1 := by
    have hmean : ∀ ω', X₂ ω' = (1 / (2 : ℝ)) * ∑ i ∈ Finset.range 2,
        (Set.Ioi t).indicator id (X i ω') := fun ω' ↦ by
      simp [X₂, scoreRegressor_def, empSampleMean_def]
    have hcomp (i : ℕ) : ∫ ω', (Set.Ioi t).indicator id (X i ω') ∂P = 1 := by
      have hi : Integrable ((Set.Ioi t).indicator id) μ :=
        (hmem.integrable one_le_two).indicator measurableSet_Ioi
      have heq := (hlaw i).integral_comp hi.aestronglyMeasurable
      simp only [Function.comp_def] at heq
      rw [heq, integral_uniformFin3]
      norm_num [t, Set.indicator]
    rw [integral_congr_ae (Eventually.of_forall hmean), integral_const_mul]
    simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hi (i : ℕ) : Integrable (fun ω' ↦ (Set.Ioi t).indicator id (X i ω')) P :=
      (hlaw i).integrable_fun_comp ((hmem.integrable one_le_two).indicator measurableSet_Ioi)
    rw [integral_add (hi 0) (hi 1), hcomp 0, hcomp 1]
    norm_num
  have hEY : ∫ ω', Y ω' ∂P = 1 / 3 := by
    have hmean : ∀ ω', Y ω' = (1 / (2 : ℝ)) * ∑ i ∈ Finset.range 2,
        (Set.Ioc t (t + Δt)).indicator (1 : ℝ → ℝ) (X i ω') := fun ω' ↦ by
      simp [Y, intervalCountRegressand_def, empSampleMean_def]
    have hcomp (i : ℕ) :
        ∫ ω', (Set.Ioc t (t + Δt)).indicator (1 : ℝ → ℝ) (X i ω') ∂P = 1 / 3 := by
      have hm_ind : Measurable ((Set.Ioc t (t + Δt)).indicator (1 : ℝ → ℝ)) :=
        measurable_const.indicator measurableSet_Ioc
      have heq := (hlaw i).integral_comp hm_ind.aestronglyMeasurable
      simp only [Function.comp_def] at heq
      rw [heq, integral_uniformFin3]
      norm_num [t, Δt, Set.indicator]
    rw [integral_congr_ae (Eventually.of_forall hmean), integral_const_mul]
    simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hi (i : ℕ) :
        Integrable (fun ω' ↦ (Set.Ioc t (t + Δt)).indicator (1 : ℝ → ℝ) (X i ω')) P :=
      (hlaw i).integrable_fun_comp ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc)
    rw [integral_add (hi 0) (hi 1), hcomp 0, hcomp 1]
    norm_num
  have hdiff_vec :
      ![∫ ω', X₁ ω' * Y ω' ∂P, ∫ ω', X₂ ω' * Y ω' ∂P] -
          ![∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P, ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P] =
        twoRegCovMatrix X₁ X₂ P *ᵥ ![2, 0] := by
    have hterm (Z : (ℕ → Fin 3) → ℝ) (hZ : MemLp Z 2 P) :
        ∫ ω', Z ω' * Y ω' ∂P - ∫ ω', (Z ω' - P[Z]) * Y ω' ∂P = P[Z] * P[Y] := by
      have hsub : (fun ω' ↦ Z ω' * Y ω' - (Z ω' - P[Z]) * Y ω') = fun ω' ↦ P[Z] * Y ω' := by
        ext ω'; ring
      calc
        (∫ ω', Z ω' * Y ω' ∂P) - ∫ ω', (Z ω' - P[Z]) * Y ω' ∂P
            = ∫ ω', (Z ω' * Y ω' - (Z ω' - P[Z]) * Y ω') ∂P :=
              (integral_sub (hZ.integrable_mul hy_mem)
                ((hZ.sub (memLp_const _)).integrable_mul hy_mem)).symm
        _ = P[Z] * P[Y] := by rw [hsub, integral_const_mul]
    ext i
    fin_cases i
    · have h0 := hterm X₁ hx₁_mem
      change ∫ ω', X₁ ω' * Y ω' ∂P - ∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P = _
      rw [h0, hcov_eq]
      change P[X₁] * P[Y] = _
      rw [hEX1, hEY]
      simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · have h1 := hterm X₂ hx₂_mem
      change ∫ ω', X₂ ω' * Y ω' ∂P - ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P = _
      rw [h1, hcov_eq]
      change P[X₂] * P[Y] = _
      rw [hEX2, hEY]
      simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hpred_diff :
      ∀ ω', twoRegUncenteredPredictor X₁ X₂ Y P ω' - twoRegCenteredPredictor X₁ X₂ Y P ω' =
        2 * X₁ ω' := fun ω' ↦ by
    have hbeta_diff :
        (twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ ![∫ ω', X₁ ω' * Y ω' ∂P, ∫ ω', X₂ ω' * Y ω' ∂P] -
            (twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ
              ![∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P, ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P] =
          ![2, 0] := by
      rw [← Matrix.mulVec_sub, hdiff_vec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.one_mulVec]
    rw [twoRegUncenteredPredictor_def, twoRegCenteredPredictor_def, ← dotProduct_sub, hbeta_diff]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hX1_ω0 : X₁ ω₀ = 1 := by
    simp [X₁, survivalRegressor_def, empSampleMean_def, X, ω₀, t]
    norm_num
  have hpred_ne : twoRegUncenteredPredictor X₁ X₂ Y P ω₀ ≠
      twoRegCenteredPredictor X₁ X₂ Y P ω₀ := by
    intro heq
    have hd := hpred_diff ω₀
    rw [heq, sub_self, hX1_ω0] at hd
    norm_num at hd
  have hcov_unc_ne : cov[X₁, fun ω' ↦ Y ω' - twoRegUncenteredPredictor X₁ X₂ Y P ω'; P] ≠ 0 := by
    have hfun : (fun ω' ↦ Y ω' - twoRegUncenteredPredictor X₁ X₂ Y P ω') =
        fun ω' ↦ (Y ω' - twoRegCenteredPredictor X₁ X₂ Y P ω') - 2 * X₁ ω' := by
      ext ω'
      linarith [hpred_diff ω']
    have hmem_res : MemLp (fun ω' ↦ Y ω' - twoRegCenteredPredictor X₁ X₂ Y P ω') 2 P := by
      let β := (twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ
        ![∫ ω', (X₁ ω' - P[X₁]) * Y ω' ∂P, ∫ ω', (X₂ ω' - P[X₂]) * Y ω' ∂P]
      have hpred : twoRegCenteredPredictor X₁ X₂ Y P = fun ω' ↦ β 0 * X₁ ω' + β 1 * X₂ ω' := by
        ext ω'
        simp only [twoRegCenteredPredictor_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, β]
        ring
      exact hy_mem.sub (hpred ▸ (hx₁_mem.const_mul (β 0)).add (hx₂_mem.const_mul (β 1)))
    rw [hfun, covariance_fun_sub_right hx₁_mem hmem_res (hx₁_mem.const_mul 2),
      cov_fst_sub_twoRegCenteredPredictor_eq_zero hx₁_mem hx₂_mem hy_mem hdet, zero_sub,
      covariance_const_mul_right, covariance_self hx₁_mem.aemeasurable]
    have hvar1 : Var[X₁; P] = 1 / 9 := by
      have hv : twoRegCovMatrix X₁ X₂ P 0 0 = 1 / 9 := by
        rw [hcov_eq]
        norm_num
      rwa [twoRegCovMatrix_zero_zero] at hv
    rw [hvar1]
    norm_num
  have he29_ne :
      (twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ ((1 / (2 : ℝ)) • ![1, h_t]) ≠
        (twoRegCovMatrix X₁ X₂ P)⁻¹ *ᵥ
          ((1 / (2 : ℝ)) • (![1, h_t] - ![1 - μ.real (Set.Iic t),
            ∫ x, (Set.Ioi t).indicator id x ∂μ])) := by
    intro heq
    have hmul := congrArg (twoRegCovMatrix X₁ X₂ P *ᵥ ·) heq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    have h0 := congrFun hmul 0
    have hIic : μ.real (Set.Iic t) = 1 / 3 := by
      rw [measureReal_uniformFin3 _ measurableSet_Iic]
      norm_num [t, Set.indicator]
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_zero, hIic] at h0
    norm_num at h0
  exact ⟨ℕ → Fin 3, inferInstance, P, hP, μ, hμ, X, id, t, Δt, h_t, ω₀,
    hind, hlaw, hmem, hdet, by rw [hEY]; norm_num, hpred_ne, hcov_unc_ne, he29_ne⟩

/-- Concrete non-degenerate KT1 regression witness on `Ω := ℕ → Fin 3` under
`Measure.infinitePi`, verifying all Section 3.3 hypotheses jointly together with diagonalization
and KT1 innovation orthogonality. -/
theorem exists_kt1_regression_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (X : ℕ → Ω → ℝ) (h : ℝ → ℝ) (t Δt : ℝ),
      iIndepFun X P ∧
      (∀ i, HasLaw (X i) μ P) ∧
      MemLp h 2 μ ∧
      1 - μ.real (Set.Iic t) ≠ 0 ∧
      (twoRegCovMatrix (survivalRegressor X 2 t) (scoreRegressor X 2 h t) P).det ≠ 0 ∧
      cov[survivalRegressor X 2 t, centeredScoreRegressor μ X 2 h t; P] = 0 ∧
      cov[survivalRegressor X 2 t,
          kt1Innovation (survivalRegressor X 2 t) (scoreRegressor X 2 h t)
            (intervalCountRegressand X 2 t Δt) P 2; P] = 0 ∧
      cov[scoreRegressor X 2 h t,
          kt1Innovation (survivalRegressor X 2 t) (scoreRegressor X 2 h t)
            (intervalCountRegressand X 2 t Δt) P 2; P] = 0 := by
  let _ := isProbabilityMeasure_uniformFin3
  let P : Measure (ℕ → Fin 3) := Measure.infinitePi (fun _ ↦ uniformFin3)
  let X : ℕ → (ℕ → Fin 3) → ℝ := fun i ω ↦ ((ω i : ℕ) : ℝ)
  let μ : Measure ℝ := uniformFin3.map (fun j : Fin 3 ↦ ((j : ℕ) : ℝ))
  rcases kt1_witness_setup with ⟨hP, hμ, hind, hlaw, hmem, hsurv, _, hdet, _⟩
  exact ⟨ℕ → Fin 3, inferInstance, P, hP, μ, hμ, X, id, 1 / 2, 1,
    hind, hlaw, hmem, hsurv, hdet,
    cov_survivalRegressor_centeredScoreRegressor_eq_zero hind hlaw hmem zero_lt_two hsurv,
    cov_survivalRegressor_kt1Innovation_eq_zero hlaw hmem hdet,
    cov_scoreRegressor_kt1Innovation_eq_zero hlaw hmem hdet⟩

/-- Concrete non-degenerate `futureSecondMomentMatrix` witness on `ℕ → Fin 3`, verifying
`det (futureSecondMomentMatrix μ id (1 / 2)) ≠ 0` together with the Koul–Swordson Sherman–Morrison
inverse equivalence `twoRegCovMatrix_inv_mulVec_eq_futureSecondMoment_inv`. -/
theorem exists_futureSecondMoment_kt1_witness :
    ∃ (P : Measure (ℕ → Fin 3)) (_ : IsProbabilityMeasure P)
      (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (X : ℕ → (ℕ → Fin 3) → ℝ),
      iIndepFun X P ∧
      (∀ i, HasLaw (X i) μ P) ∧
      MemLp (id : ℝ → ℝ) 2 μ ∧
      (futureSecondMomentMatrix μ id (1 / 2)).det ≠ 0 ∧
      (twoRegCovMatrix (survivalRegressor X 2 (1 / 2))
        (scoreRegressor X 2 id (1 / 2)) P).det ≠ 0 ∧
      (∀ h_t : ℝ,
        let m : Fin 2 → ℝ :=
          ![1 - μ.real (Set.Iic (1 / 2)), ∫ x, (Set.Ioi (1 / 2 : ℝ)).indicator id x ∂μ]
        (twoRegCovMatrix (survivalRegressor X 2 (1 / 2))
            (scoreRegressor X 2 id (1 / 2)) P)⁻¹ *ᵥ
            ((1 / (2 : ℝ)) • (![1, h_t] - m)) =
          (futureSecondMomentMatrix μ id (1 / 2))⁻¹ *ᵥ ![1, h_t]) := by
  let _ := isProbabilityMeasure_uniformFin3
  let P : Measure (ℕ → Fin 3) := Measure.infinitePi (fun _ ↦ uniformFin3)
  let X : ℕ → (ℕ → Fin 3) → ℝ := fun i ω ↦ ((ω i : ℕ) : ℝ)
  let μ : Measure ℝ := uniformFin3.map (fun j : Fin 3 ↦ ((j : ℕ) : ℝ))
  rcases kt1_witness_setup with ⟨hP, hμ, hind, hlaw, hmem, _, _, hdet, hC_det⟩
  exact ⟨P, hP, μ, hμ, X, hind, hlaw, hmem, hC_det, hdet, fun h_t ↦
    twoRegCovMatrix_inv_mulVec_eq_futureSecondMoment_inv hind hlaw hmem zero_lt_two
      (1 / 2) h_t hC_det hdet⟩

end Section3Extensions

end Papers.arxiv_2101_07795
