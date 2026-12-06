module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.Positivity

/-!
# Core Model Definitions for Ensembling vs. Merging (`arXiv:2106.02589`)

Foundational definitions and finite-sample identities for comparing cluster-wise ensembling against
merged estimation under covariate shift in both ordinary least squares (OLS) and centered random
forest regression.

## Main declarations

* `Papers.arxiv_2106_02589.mergedDesign`, `Papers.arxiv_2106_02589.mergedResponse`,
  `Papers.arxiv_2106_02589.gramMatrix_mergedDesign_eq_sum`,
  `Papers.arxiv_2106_02589.posDef_gramMatrix_mergedDesign`: cluster block-design stacking over
  `Σ t : Fin K, Fin (m t)` and additive Gram decomposition.
* `Papers.arxiv_2106_02589.olsClusterEstimate`,
  `Papers.arxiv_2106_02589.olsClusterPrediction`,
  `Papers.arxiv_2106_02589.olsMergedPrediction`,
  `Papers.arxiv_2106_02589.olsEnsemblePrediction`: cluster-level, weighted-ensemble, and merged
  OLS predictors together with exact unbiasedness (`olsClusterPrediction_integral_eq`,
  `olsEnsemblePrediction_integral_eq`) and noise-variance formulas
  (`olsClusterPrediction_variance_eq`, `olsEnsemblePrediction_variance_eq`,
  `olsMergedPrediction_variance_eq`).
* `Papers.arxiv_2106_02589.clusterCondVar`, `Papers.arxiv_2106_02589.ivwWeight`,
  `Papers.arxiv_2106_02589.ensembleOptCondVar`, `Papers.arxiv_2106_02589.mergedCondVar`,
  `Papers.arxiv_2106_02589.mergedCondVar_le_ensembleOptCondVar`: Eqs. (1)--(2) conditional
  variance functionals and finite-sample Cauchy--Schwarz superiority of merging over IVW
  ensembling.
* `Papers.arxiv_2106_02589.clusterAvgVar`, `Papers.arxiv_2106_02589.ensembleAvgCondVar`,
  `Papers.arxiv_2106_02589.mergedAvgCondVar`: trace-averaged OLS variance functionals for the
  fixed-dimension analysis.
* `Papers.arxiv_2106_02589.treeDepth`, `Papers.arxiv_2106_02589.splitCount`,
  `Papers.arxiv_2106_02589.splitMeasure`, `Papers.arxiv_2106_02589.dyadicIndex`,
  `Papers.arxiv_2106_02589.dyadicLeftEndpoint`, `Papers.arxiv_2106_02589.dyadicRightEndpoint`,
  `Papers.arxiv_2106_02589.dyadicCell`, `Papers.arxiv_2106_02589.rfMergedWeight`,
  `Papers.arxiv_2106_02589.rfClusterWeight`, `Papers.arxiv_2106_02589.rfEnsembleWeight`,
  `Papers.arxiv_2106_02589.rfTreePrediction`, `Papers.arxiv_2106_02589.rfForestPrediction`,
  `Papers.arxiv_2106_02589.linearRegFun`: centered random forest cells, weights, and predictions.

## Source correspondence

* `main.tex` (`arXiv:2106.02589`, lines 1--1370):
  - Section 2.1 (lines 141--160)
  - Section 2.2 (Eqs. (1)--(2), lines 189--225; lines 469--474)
  - Section 2.4 & Appendix A.6 (lines 363--396, 818--897, 1157--1177)

## Formalization Notes

None in the foundational setup; equation-level and theorem-level discrepancies are documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2106_02589

/-! ### Section 1: Clustered Linear Model, OLS Predictors, and Conditional Variances -/

section ClusteredDesign

variable {K p : ℕ} {m : Fin K → ℕ}

/-- Vertically stacked merged design matrix over all `K` clusters, indexed by
`Σ t : Fin K, Fin (m t)`. -/
@[nolint defsWithUnderscore]
def mergedDesign (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) :
    Matrix (Σ t : Fin K, Fin (m t)) (Fin p) ℝ :=
  Matrix.of fun i j ↦ X i.1 i.2 j

lemma mergedDesign_def (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) :
    mergedDesign X = Matrix.of fun i j ↦ X i.1 i.2 j := by rfl

@[simp, grind =]
lemma mergedDesign_apply (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ)
    (i : Σ t : Fin K, Fin (m t)) (j : Fin p) :
    mergedDesign X i j = X i.1 i.2 j := by rfl

/-- Vertically stacked response vector across all `K` clusters. -/
@[nolint defsWithUnderscore]
def mergedResponse (y : ∀ t : Fin K, Fin (m t) → ℝ) :
    (Σ t : Fin K, Fin (m t)) → ℝ :=
  fun i ↦ y i.1 i.2

lemma mergedResponse_def (y : ∀ t : Fin K, Fin (m t) → ℝ) :
    mergedResponse y = fun i ↦ y i.1 i.2 := by rfl

@[simp, grind =]
lemma mergedResponse_apply (y : ∀ t : Fin K, Fin (m t) → ℝ)
    (i : Σ t : Fin K, Fin (m t)) :
    mergedResponse y i = y i.1 i.2 := by rfl

/-- The Gram matrix of the stacked merged design equals the sum of cluster Gram matrices:
`Xᵀ * X = ∑ t, X_tᵀ * X_t`. -/
theorem gramMatrix_mergedDesign_eq_sum
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) :
    ProbabilityTheory.gramMatrix (mergedDesign X) =
      ∑ t : Fin K, ProbabilityTheory.gramMatrix (X t) := by
  ext j k
  simp only [ProbabilityTheory.gramMatrix_apply, mergedDesign_apply, Matrix.sum_apply,
    Fintype.sum_sigma]

/-- If `K > 0` and every cluster Gram matrix is positive definite, then the merged Gram matrix
is positive definite. -/
theorem posDef_gramMatrix_mergedDesign (hK : 0 < K)
    {X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t : Fin K, (ProbabilityTheory.gramMatrix (X t)).PosDef) :
    (ProbabilityTheory.gramMatrix (mergedDesign X)).PosDef := by
  classical
  have hsymm : (ProbabilityTheory.gramMatrix (mergedDesign X)).IsHermitian :=
    ProbabilityTheory.gramMatrix_isSymm (mergedDesign X)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  rw [gramMatrix_mergedDesign_eq_sum]
  simp_rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun t _ ↦ ?_) ⟨⟨0, hK⟩, Finset.mem_univ _, ?_⟩
  · exact le_of_lt (by simpa using (hX t).dotProduct_mulVec_pos hv)
  · simpa using (hX ⟨0, hK⟩).dotProduct_mulVec_pos hv

end ClusteredDesign

section OLSPredictors

/-- Single-cluster OLS coefficient estimator `(Xᵀ X)⁻¹ Xᵀ y`. -/
@[nolint defsWithUnderscore]
def olsClusterEstimate {ι : Type*} [Fintype ι] {p : ℕ} (X : Matrix ι (Fin p) ℝ)
    (y : ι → ℝ) : Fin p → ℝ :=
  ProbabilityTheory.multipleOlsEstimate X y

lemma olsClusterEstimate_def {ι : Type*} [Fintype ι] {p : ℕ} (X : Matrix ι (Fin p) ℝ)
    (y : ι → ℝ) :
    olsClusterEstimate X y = ProbabilityTheory.multipleOlsEstimate X y := by rfl

@[simp, grind =]
lemma olsClusterEstimate_apply {ι : Type*} [Fintype ι] {p : ℕ} (X : Matrix ι (Fin p) ℝ)
    (y : ι → ℝ) (j : Fin p) :
    olsClusterEstimate X y j = ProbabilityTheory.multipleOlsEstimate X y j := by rfl

/-- Single-cluster OLS prediction `x_*^T β̂` at a test covariate vector `x_*`. -/
@[nolint defsWithUnderscore]
def olsClusterPrediction {ι : Type*} [Fintype ι] {p : ℕ} (X : Matrix ι (Fin p) ℝ)
    (y : ι → ℝ) (xStar : Fin p → ℝ) : ℝ :=
  xStar ⬝ᵥ olsClusterEstimate X y

lemma olsClusterPrediction_def {ι : Type*} [Fintype ι] {p : ℕ} (X : Matrix ι (Fin p) ℝ)
    (y : ι → ℝ) (xStar : Fin p → ℝ) :
    olsClusterPrediction X y xStar = xStar ⬝ᵥ olsClusterEstimate X y := by rfl

/-- Merged OLS prediction `x_*^T (X^T X)⁻¹ X^T Y` trained on all clusters combined. -/
@[nolint defsWithUnderscore]
def olsMergedPrediction {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ)
    (y : ∀ t : Fin K, Fin (m t) → ℝ) (xStar : Fin p → ℝ) : ℝ :=
  xStar ⬝ᵥ ProbabilityTheory.multipleOlsEstimate (mergedDesign X) (mergedResponse y)

lemma olsMergedPrediction_def {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ)
    (y : ∀ t : Fin K, Fin (m t) → ℝ) (xStar : Fin p → ℝ) :
    olsMergedPrediction X y xStar =
      xStar ⬝ᵥ ProbabilityTheory.multipleOlsEstimate (mergedDesign X) (mergedResponse y) := by rfl

/-- Weighted ensemble OLS prediction `∑ t, w_t * Ŷ_t(x_*)`. -/
@[nolint defsWithUnderscore]
def olsEnsemblePrediction {K p : ℕ} {m : Fin K → ℕ} (w : Fin K → ℝ)
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ)
    (y : ∀ t : Fin K, Fin (m t) → ℝ) (xStar : Fin p → ℝ) : ℝ :=
  ∑ t : Fin K, w t * olsClusterPrediction (X t) (y t) xStar

lemma olsEnsemblePrediction_def {K p : ℕ} {m : Fin K → ℕ} (w : Fin K → ℝ)
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ)
    (y : ∀ t : Fin K, Fin (m t) → ℝ) (xStar : Fin p → ℝ) :
    olsEnsemblePrediction w X y xStar =
      ∑ t : Fin K, w t * olsClusterPrediction (X t) (y t) xStar := by rfl

private lemma olsClusterPrediction_expansion {ι : Type*} [Fintype ι] {p : ℕ}
    {X : Matrix ι (Fin p) ℝ} (hX : (ProbabilityTheory.gramMatrix X).PosDef) (β : Fin p → ℝ)
    (e : ι → ℝ) (xStar : Fin p → ℝ) :
    olsClusterPrediction X (X *ᵥ β + e) xStar =
      xStar ⬝ᵥ β +
        ∑ i : ι, (X *ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar)) i * e i := by
  have hunit : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    isUnit_iff_ne_zero.mpr hX.det_pos.ne'
  rw [olsClusterPrediction_def, olsClusterEstimate_def,
    ProbabilityTheory.multipleOlsEstimate_mulVec_add hunit β e, dotProduct_add,
    ProbabilityTheory.multipleOlsEstimate_def]
  congr 1
  have hsymm : ((ProbabilityTheory.gramMatrix X)⁻¹)ᵀ = (ProbabilityTheory.gramMatrix X)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hX.inv.isHermitian.eq]
  calc
    xStar ⬝ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ e))
        = (xStar ᵥ* (ProbabilityTheory.gramMatrix X)⁻¹) ⬝ᵥ (Xᵀ *ᵥ e) := by
          rw [Matrix.dotProduct_mulVec]
    _ = ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar) ⬝ᵥ (Xᵀ *ᵥ e) := by
          rw [← Matrix.mulVec_transpose, hsymm]
    _ = (X *ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar)) ⬝ᵥ e := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ∑ i : ι, (X *ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar)) i * e i := rfl

private lemma olsLinearComb_sq_eq {ι : Type*} [Fintype ι] {p : ℕ}
    {X : Matrix ι (Fin p) ℝ} (hX : (ProbabilityTheory.gramMatrix X).PosDef)
    (xStar : Fin p → ℝ) :
    (∑ i : ι, (X *ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar)) i ^ 2) =
      xStar ⬝ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar) := by
  have hunit : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    isUnit_iff_ne_zero.mpr hX.det_pos.ne'
  set v : Fin p → ℝ := (ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar
  calc
    (∑ i : ι, (X *ᵥ v) i ^ 2)
        = v ⬝ᵥ (ProbabilityTheory.gramMatrix X *ᵥ v) :=
          (ProbabilityTheory.dotProduct_gramMatrix_mulVec X v).symm
    _ = v ⬝ᵥ xStar := by
          rw [show v = (ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar from rfl,
            Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    _ = xStar ⬝ᵥ v := dotProduct_comm v xStar

/-- **Unbiasedness of single-cluster OLS prediction**: given full-rank design `X` and zero-mean
integrable noise `ε`, `E[Ŷ(x_*)] = x_*^T β`. -/
theorem olsClusterPrediction_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {p : ℕ} {X : Matrix ι (Fin p) ℝ}
    (hX : (ProbabilityTheory.gramMatrix X).PosDef) (β : Fin p → ℝ) {ε : ι → Ω → ℝ}
    (hInt : ∀ i, Integrable (ε i) P) (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (xStar : Fin p → ℝ) :
    ∫ ω, olsClusterPrediction X (X *ᵥ β + fun i ↦ ε i ω) xStar ∂P = xStar ⬝ᵥ β := by
  set a : ι → ℝ := X *ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar)
  have hfun : (fun ω ↦ olsClusterPrediction X (X *ᵥ β + fun i ↦ ε i ω) xStar) =
      fun ω ↦ xStar ⬝ᵥ β + ∑ i : ι, a i * ε i ω := funext fun ω ↦
    olsClusterPrediction_expansion hX β (fun i ↦ ε i ω) xStar
  rw [hfun, integral_add (integrable_const _)
      (integrable_finsetSum Finset.univ fun i _ ↦ (hInt i).const_mul (a i)),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ fun i _ ↦ (hInt i).const_mul (a i)]
  simp only [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero, add_zero]

/-- **Exact conditional variance of single-cluster OLS prediction**: given full-rank design `X`
and pairwise independent centered `L²` noise `ε_i` with common variance `σSq`,
`Var[x_*^T β̂] = σSq * (x_*^T (X^T X)⁻¹ x_*)`. -/
theorem olsClusterPrediction_variance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {p : ℕ} {σSq : ℝ}
    {X : Matrix ι (Fin p) ℝ} (hX : (ProbabilityTheory.gramMatrix X).PosDef) (β : Fin p → ℝ)
    {ε : ι → Ω → ℝ} (hmem : ∀ i, MemLp (ε i) 2 P) (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ε i ω ^ 2 ∂P = σSq)
    (hindep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P) (xStar : Fin p → ℝ) :
    Var[fun ω ↦ olsClusterPrediction X (X *ᵥ β + fun i ↦ ε i ω) xStar; P] =
      σSq * (xStar ⬝ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar)) := by
  classical
  set a : ι → ℝ := X *ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar)
  have hfun : (fun ω ↦ olsClusterPrediction X (X *ᵥ β + fun i ↦ ε i ω) xStar) =
      fun ω ↦ (∑ i : ι, a i * ε i ω) + xStar ⬝ᵥ β := funext fun ω ↦ by
    rw [olsClusterPrediction_expansion hX β (fun i ↦ ε i ω) xStar, add_comm]
  have ha_mem : ∀ i, MemLp (fun ω ↦ a i * ε i ω) 2 P := fun i ↦ (hmem i).const_mul (a i)
  have hsum_mem : MemLp (fun ω ↦ ∑ i : ι, a i * ε i ω) 2 P :=
    (memLp_finsetSum' Finset.univ fun i _ ↦ ha_mem i).ae_eq
      (.of_forall fun ω ↦ by simp [Finset.sum_apply])
  rw [hfun, ProbabilityTheory.variance_add_const hsum_mem.aestronglyMeasurable,
    ProbabilityTheory.variance_fun_sum ha_mem]
  have hcov_diag : ∀ i : ι,
      cov[fun ω ↦ a i * ε i ω, fun ω ↦ a i * ε i ω; P] = a i ^ 2 * σSq := fun i ↦ by
    rw [ProbabilityTheory.covariance_self (ha_mem i).aemeasurable,
      ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.variance_eq_sub (hmem i), hmean i, zero_pow two_ne_zero, sub_zero]
    rw [show (∫ ω, (ε i ^ 2) ω ∂P) = ∫ ω, ε i ω ^ 2 ∂P from rfl, hvar i]
  have hcov_off : ∀ {i j : ι}, i ≠ j →
      cov[fun ω ↦ a i * ε i ω, fun ω ↦ a j * ε j ω; P] = 0 := fun {i j} hij ↦
    ((hindep hij).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)).covariance_eq_zero (ha_mem i) (ha_mem j)
  calc
    ∑ i : ι, ∑ j : ι, cov[fun ω ↦ a i * ε i ω, fun ω ↦ a j * ε j ω; P]
        = ∑ i : ι, a i ^ 2 * σSq := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hne ↦ hcov_off hne.symm)
            (fun h ↦ absurd (Finset.mem_univ i) h), hcov_diag i]
    _ = σSq * (xStar ⬝ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar)) := by
          rw [← Finset.sum_mul, olsLinearComb_sq_eq hX xStar, mul_comm]

/-- **Unbiasedness of convex-weighted OLS ensemble**: when `∑ t, w_t = 1`,
`E[Ŷ_{w,E}(x_*)] = x_*^T β`. -/
theorem olsEnsemblePrediction_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K p : ℕ} {m : Fin K → ℕ} {w : Fin K → ℝ}
    (hw : ∑ t : Fin K, w t = 1) {X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t, (ProbabilityTheory.gramMatrix (X t)).PosDef) (β : Fin p → ℝ)
    {ε : ∀ t : Fin K, Fin (m t) → Ω → ℝ}
    (hInt : ∀ t i, Integrable (ε t i) P) (hmean : ∀ t i, ∫ ω, ε t i ω ∂P = 0)
    (xStar : Fin p → ℝ) :
    ∫ ω, olsEnsemblePrediction w X (fun t i ↦ (X t *ᵥ β) i + ε t i ω) xStar ∂P =
      xStar ⬝ᵥ β := by
  have hint : ∀ t : Fin K,
      Integrable
        (fun ω ↦ w t * olsClusterPrediction (X t) (fun i ↦ (X t *ᵥ β) i + ε t i ω) xStar) P :=
    fun t ↦ by
      have hexp : (fun ω ↦ olsClusterPrediction (X t) (fun i ↦ (X t *ᵥ β) i + ε t i ω) xStar) =
          fun ω ↦ xStar ⬝ᵥ β +
            ∑ i : Fin (m t),
              (X t *ᵥ ((ProbabilityTheory.gramMatrix (X t))⁻¹ *ᵥ xStar)) i * ε t i ω :=
        funext fun ω ↦ olsClusterPrediction_expansion (hX t) β (fun i ↦ ε t i ω) xStar
      rw [show (fun ω ↦ w t * olsClusterPrediction (X t) (fun i ↦ (X t *ᵥ β) i + ε t i ω) xStar) =
          fun ω ↦ w t * (xStar ⬝ᵥ β + ∑ i : Fin (m t),
            (X t *ᵥ ((ProbabilityTheory.gramMatrix (X t))⁻¹ *ᵥ xStar)) i * ε t i ω) from
        funext fun ω ↦ congrArg (w t * ·) (congrFun hexp ω)]
      exact ((integrable_const _).add (integrable_finsetSum Finset.univ fun i _ ↦
        (hInt t i).const_mul _)).const_mul (w t)
  simp_rw [olsEnsemblePrediction_def]
  rw [integral_finsetSum Finset.univ fun t _ ↦ hint t]
  have hterm : ∀ t : Fin K,
      ∫ ω, w t * olsClusterPrediction (X t) (fun i ↦ (X t *ᵥ β) i + ε t i ω) xStar ∂P =
        w t * (xStar ⬝ᵥ β) := fun t ↦ by
    rw [integral_const_mul]
    have harg : (fun ω ↦ olsClusterPrediction (X t) (fun i ↦ (X t *ᵥ β) i + ε t i ω) xStar) =
        fun ω ↦ olsClusterPrediction (X t) (X t *ᵥ β + fun i ↦ ε t i ω) xStar := rfl
    rw [harg, olsClusterPrediction_integral_eq (hX t) β (hInt t) (hmean t) xStar]
  simp_rw [hterm, ← Finset.sum_mul, hw, one_mul]

/-- **Conditional variance of weighted OLS ensemble**: under independent zero-mean noise across all
clusters `(t, i)` with variance `σSq`,
`Var[Ŷ_{w,E}(x_*)] = ∑ t, w_t^2 * σSq * x_*^T (X_t^T X_t)⁻¹ x_*`. -/
theorem olsEnsemblePrediction_variance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K p : ℕ} {m : Fin K → ℕ} {σSq : ℝ} (w : Fin K → ℝ)
    {X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t, (ProbabilityTheory.gramMatrix (X t)).PosDef) (β : Fin p → ℝ)
    {ε : ∀ t : Fin K, Fin (m t) → Ω → ℝ}
    (hmem : ∀ t i, MemLp (ε t i) 2 P) (hmean : ∀ t i, ∫ ω, ε t i ω ∂P = 0)
    (hvar : ∀ t i, ∫ ω, ε t i ω ^ 2 ∂P = σSq)
    (hindep : Pairwise fun a b : Σ t : Fin K, Fin (m t) ↦ IndepFun (ε a.1 a.2) (ε b.1 b.2) P)
    (xStar : Fin p → ℝ) :
    Var[fun ω ↦ olsEnsemblePrediction w X (fun t i ↦ (X t *ᵥ β) i + ε t i ω) xStar; P] =
      ∑ t : Fin K,
        w t ^ 2 * (σSq * (xStar ⬝ᵥ ((ProbabilityTheory.gramMatrix (X t))⁻¹ *ᵥ xStar))) := by
  classical
  let a : ∀ t : Fin K, Fin (m t) → ℝ :=
    fun t ↦ X t *ᵥ ((ProbabilityTheory.gramMatrix (X t))⁻¹ *ᵥ xStar)
  have hfun : (fun ω ↦ olsEnsemblePrediction w X (fun t i ↦ (X t *ᵥ β) i + ε t i ω) xStar) =
      fun ω ↦ (∑ p : Σ t : Fin K, Fin (m t), (w p.1 * a p.1 p.2) * ε p.1 p.2 ω) +
        (∑ t : Fin K, w t * (xStar ⬝ᵥ β)) := by
    funext ω
    rw [olsEnsemblePrediction_def]
    have hterm : ∀ t : Fin K,
        w t * olsClusterPrediction (X t) (fun i ↦ (X t *ᵥ β) i + ε t i ω) xStar =
          w t * (xStar ⬝ᵥ β) + ∑ i : Fin (m t), (w t * a t i) * ε t i ω := fun t ↦ by
      have hexp := olsClusterPrediction_expansion (hX t) β (fun i ↦ ε t i ω) xStar
      change w t * olsClusterPrediction (X t) (X t *ᵥ β + fun i ↦ ε t i ω) xStar = _
      rw [hexp, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hterm, Finset.sum_add_distrib, add_comm, Fintype.sum_sigma]
  have ha_mem : ∀ q : Σ t : Fin K, Fin (m t),
      MemLp (fun ω ↦ (w q.1 * a q.1 q.2) * ε q.1 q.2 ω) 2 P :=
    fun q ↦ (hmem q.1 q.2).const_mul _
  have hsum_mem : MemLp (fun ω ↦ ∑ q : Σ t : Fin K, Fin (m t),
      (w q.1 * a q.1 q.2) * ε q.1 q.2 ω) 2 P :=
    (memLp_finsetSum' Finset.univ fun q _ ↦ ha_mem q).ae_eq
      (.of_forall fun ω ↦ by simp [Finset.sum_apply])
  rw [hfun, ProbabilityTheory.variance_add_const hsum_mem.aestronglyMeasurable,
    ProbabilityTheory.variance_fun_sum ha_mem]
  have hcov_diag : ∀ q₁ : Σ t : Fin K, Fin (m t),
      cov[fun ω ↦ (w q₁.1 * a q₁.1 q₁.2) * ε q₁.1 q₁.2 ω,
          fun ω ↦ (w q₁.1 * a q₁.1 q₁.2) * ε q₁.1 q₁.2 ω; P] =
        (w q₁.1 * a q₁.1 q₁.2) ^ 2 * σSq := fun q₁ ↦ by
    rw [ProbabilityTheory.covariance_self (ha_mem q₁).aemeasurable,
      ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.variance_eq_sub (hmem q₁.1 q₁.2), hmean q₁.1 q₁.2,
      zero_pow two_ne_zero, sub_zero]
    rw [show (∫ ω, ((ε q₁.1 q₁.2) ^ 2) ω ∂P) = ∫ ω, ε q₁.1 q₁.2 ω ^ 2 ∂P from rfl,
      hvar q₁.1 q₁.2]
  have hcov_off : ∀ {q₁ q₂ : Σ t : Fin K, Fin (m t)}, q₁ ≠ q₂ →
      cov[fun ω ↦ (w q₁.1 * a q₁.1 q₁.2) * ε q₁.1 q₁.2 ω,
          fun ω ↦ (w q₂.1 * a q₂.1 q₂.2) * ε q₂.1 q₂.2 ω; P] = 0 := fun {q₁ q₂} hq ↦
    ((hindep hq).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)).covariance_eq_zero (ha_mem q₁) (ha_mem q₂)
  have hsum :
      (∑ q₁ : Σ t : Fin K, Fin (m t), ∑ q₂ : Σ t : Fin K, Fin (m t),
        cov[fun ω ↦ (w q₁.1 * a q₁.1 q₁.2) * ε q₁.1 q₁.2 ω,
            fun ω ↦ (w q₂.1 * a q₂.1 q₂.2) * ε q₂.1 q₂.2 ω; P]) =
        ∑ q₁ : Σ t : Fin K, Fin (m t), (w q₁.1 * a q₁.1 q₁.2) ^ 2 * σSq := by
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.sum_eq_single q₁ (fun q₂ _ hne ↦ hcov_off hne.symm)
      (fun h ↦ absurd (Finset.mem_univ q₁) h), hcov_diag q₁]
  rw [hsum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  calc
    (∑ i : Fin (m t), (w t * a t i) ^ 2 * σSq)
        = w t ^ 2 * (σSq * ∑ i : Fin (m t), a t i ^ 2) := by
          simp_rw [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ = w t ^ 2 * (σSq * (xStar ⬝ᵥ ((ProbabilityTheory.gramMatrix (X t))⁻¹ *ᵥ xStar))) := by
          rw [olsLinearComb_sq_eq (hX t) xStar]

/-- **Conditional variance of merged OLS prediction**: under `K > 0`, full-rank clusters, and
independent zero-mean noise with variance `σSq`,
`Var[Ŷ_M(x_*)] = σSq * (x_*^T (∑ t, X_t^T X_t)⁻¹ x_*)`. -/
theorem olsMergedPrediction_variance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K p : ℕ} {m : Fin K → ℕ} {σSq : ℝ} (hK : 0 < K)
    {X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t, (ProbabilityTheory.gramMatrix (X t)).PosDef) (β : Fin p → ℝ)
    {ε : ∀ t : Fin K, Fin (m t) → Ω → ℝ}
    (hmem : ∀ t i, MemLp (ε t i) 2 P) (hmean : ∀ t i, ∫ ω, ε t i ω ∂P = 0)
    (hvar : ∀ t i, ∫ ω, ε t i ω ^ 2 ∂P = σSq)
    (hindep : Pairwise fun a b : Σ t : Fin K, Fin (m t) ↦ IndepFun (ε a.1 a.2) (ε b.1 b.2) P)
    (xStar : Fin p → ℝ) :
    Var[fun ω ↦ olsMergedPrediction X (fun t i ↦ (X t *ᵥ β) i + ε t i ω) xStar; P] =
      σSq * (xStar ⬝ᵥ ((∑ t : Fin K, ProbabilityTheory.gramMatrix (X t))⁻¹ *ᵥ xStar)) := by
  have hXM : (ProbabilityTheory.gramMatrix (mergedDesign X)).PosDef :=
    posDef_gramMatrix_mergedDesign hK hX
  have hfun : (fun ω ↦ olsMergedPrediction X (fun t i ↦ (X t *ᵥ β) i + ε t i ω) xStar) =
      fun ω ↦ olsClusterPrediction (mergedDesign X)
        (mergedDesign X *ᵥ β + fun a ↦ ε a.1 a.2 ω) xStar := by
    funext ω
    have hy : mergedResponse (fun t i ↦ (X t *ᵥ β) i + ε t i ω) =
        mergedDesign X *ᵥ β + fun a ↦ ε a.1 a.2 ω := by
      ext ⟨t, i⟩
      simp [Matrix.mulVec, dotProduct]
    rw [olsMergedPrediction_def, hy, olsClusterPrediction_def, olsClusterEstimate_def]
  rw [hfun, olsClusterPrediction_variance_eq hXM β (fun a ↦ hmem a.1 a.2)
    (fun a ↦ hmean a.1 a.2) (fun a ↦ hvar a.1 a.2) hindep xStar, gramMatrix_mergedDesign_eq_sum]

end OLSPredictors

section ConditionalVariances

/-- Normalized single-cluster OLS conditional prediction variance `x_*^T (X^T X)⁻¹ x_*`
(Eqs. (1)--(2) with `σ^2 = 1`). -/
@[nolint defsWithUnderscore]
def clusterCondVar {ι : Type*} [Fintype ι] {p : ℕ} (X : Matrix ι (Fin p) ℝ)
    (xStar : Fin p → ℝ) : ℝ :=
  xStar ⬝ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar)

lemma clusterCondVar_def {ι : Type*} [Fintype ι] {p : ℕ} (X : Matrix ι (Fin p) ℝ)
    (xStar : Fin p → ℝ) :
    clusterCondVar X xStar = xStar ⬝ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ xStar) := by rfl

lemma clusterCondVar_nonneg {ι : Type*} [Fintype ι] {p : ℕ} {X : Matrix ι (Fin p) ℝ}
    (hX : (ProbabilityTheory.gramMatrix X).PosDef) (xStar : Fin p → ℝ) :
    0 ≤ clusterCondVar X xStar := by
  rw [clusterCondVar_def, ← star_trivial xStar]
  exact hX.inv.posSemidef.dotProduct_mulVec_nonneg xStar

lemma clusterCondVar_pos {ι : Type*} [Fintype ι] {p : ℕ} {X : Matrix ι (Fin p) ℝ}
    (hX : (ProbabilityTheory.gramMatrix X).PosDef) {xStar : Fin p → ℝ} (hx : xStar ≠ 0) :
    0 < clusterCondVar X xStar := by
  rw [clusterCondVar_def, ← star_trivial xStar]
  exact hX.inv.dotProduct_mulVec_pos hx

/-- Inverse-variance weights `w_t^opt(x_*) = (∑_s σ_s⁻²)⁻¹ σ_t⁻²` for predicting at `x_*`. -/
@[nolint defsWithUnderscore]
def ivwWeight {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) (xStar : Fin p → ℝ) (t : Fin K) : ℝ :=
  (∑ s : Fin K, (clusterCondVar (X s) xStar)⁻¹)⁻¹ * (clusterCondVar (X t) xStar)⁻¹

lemma ivwWeight_def {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) (xStar : Fin p → ℝ) (t : Fin K) :
    ivwWeight X xStar t =
      (∑ s : Fin K, (clusterCondVar (X s) xStar)⁻¹)⁻¹ * (clusterCondVar (X t) xStar)⁻¹ := by rfl

/-- Optimal IVW ensemble conditional variance `[∑_{t=1}^K (x_*^T (X_t^T X_t)⁻¹ x_*)⁻¹]⁻¹`
(Eq. (1)). -/
@[nolint defsWithUnderscore]
def ensembleOptCondVar {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) (xStar : Fin p → ℝ) : ℝ :=
  (∑ t : Fin K, (clusterCondVar (X t) xStar)⁻¹)⁻¹

lemma ensembleOptCondVar_def {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) (xStar : Fin p → ℝ) :
    ensembleOptCondVar X xStar = (∑ t : Fin K, (clusterCondVar (X t) xStar)⁻¹)⁻¹ := by rfl

/-- Merged OLS conditional variance `x_*^T (∑_{t=1}^K X_t^T X_t)⁻¹ x_*` (Eq. (2)). -/
@[nolint defsWithUnderscore]
def mergedCondVar {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) (xStar : Fin p → ℝ) : ℝ :=
  xStar ⬝ᵥ ((∑ t : Fin K, ProbabilityTheory.gramMatrix (X t))⁻¹ *ᵥ xStar)

lemma mergedCondVar_def {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) (xStar : Fin p → ℝ) :
    mergedCondVar X xStar =
      xStar ⬝ᵥ ((∑ t : Fin K, ProbabilityTheory.gramMatrix (X t))⁻¹ *ᵥ xStar) := by rfl

lemma mergedCondVar_eq_clusterCondVar {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) (xStar : Fin p → ℝ) :
    mergedCondVar X xStar = clusterCondVar (mergedDesign X) xStar := by
  rw [mergedCondVar_def, clusterCondVar_def, gramMatrix_mergedDesign_eq_sum]

lemma mergedCondVar_nonneg {K p : ℕ} {m : Fin K → ℕ} (hK : 0 < K)
    {X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t, (ProbabilityTheory.gramMatrix (X t)).PosDef) (xStar : Fin p → ℝ) :
    0 ≤ mergedCondVar X xStar := by
  rw [mergedCondVar_eq_clusterCondVar]
  exact clusterCondVar_nonneg (posDef_gramMatrix_mergedDesign hK hX) xStar

lemma mergedCondVar_pos {K p : ℕ} {m : Fin K → ℕ} (hK : 0 < K)
    {X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t, (ProbabilityTheory.gramMatrix (X t)).PosDef) {xStar : Fin p → ℝ}
    (hx : xStar ≠ 0) :
    0 < mergedCondVar X xStar := by
  rw [mergedCondVar_eq_clusterCondVar]
  exact clusterCondVar_pos (posDef_gramMatrix_mergedDesign hK hX) hx

/-- **Finite-sample Cauchy--Schwarz superiority of merging over optimal IVW ensembling**:
whenever every cluster Gram matrix is positive definite, for every test covariate vector `x_*`,
`mergedCondVar X x_* ≤ ensembleOptCondVar X x_*`. -/
theorem mergedCondVar_le_ensembleOptCondVar {K p : ℕ} {m : Fin K → ℕ} (hK : 0 < K)
    {X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t, (ProbabilityTheory.gramMatrix (X t)).PosDef) (xStar : Fin p → ℝ) :
    mergedCondVar X xStar ≤ ensembleOptCondVar X xStar := by
  by_cases hx : xStar = 0
  · subst hx
    simp [mergedCondVar_def, ensembleOptCondVar_def, clusterCondVar_def]
  have hm_pos : 0 < mergedCondVar X xStar := mergedCondVar_pos hK hX hx
  have hc_pos : ∀ t : Fin K, 0 < clusterCondVar (X t) xStar :=
    fun t ↦ clusterCondVar_pos (hX t) hx
  set M : Matrix (Fin p) (Fin p) ℝ := ∑ t : Fin K, ProbabilityTheory.gramMatrix (X t)
  set y : Fin p → ℝ := M⁻¹ *ᵥ xStar
  have hcs_t : ∀ t : Fin K,
      (xStar ⬝ᵥ y) ^ 2 ≤
        clusterCondVar (X t) xStar * (y ⬝ᵥ (ProbabilityTheory.gramMatrix (X t) *ᵥ y)) :=
    fun t ↦ by
      have hunit : IsUnit (ProbabilityTheory.gramMatrix (X t)).det :=
        isUnit_iff_ne_zero.mpr (hX t).det_pos.ne'
      set u : Fin p → ℝ := (ProbabilityTheory.gramMatrix (X t))⁻¹ *ᵥ xStar
      have hx_eq : xStar = (X t)ᵀ *ᵥ (X t *ᵥ u) := by
        rw [Matrix.mulVec_mulVec, ← ProbabilityTheory.gramMatrix_def,
          show (ProbabilityTheory.gramMatrix (X t)) *ᵥ u = xStar by
            dsimp only [u]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]]
      have hxy : xStar ⬝ᵥ y = (X t *ᵥ u) ⬝ᵥ (X t *ᵥ y) := by
        calc
          xStar ⬝ᵥ y = ((X t)ᵀ *ᵥ (X t *ᵥ u)) ⬝ᵥ y := by rw [hx_eq]
          _ = (X t *ᵥ u) ⬝ᵥ (X t *ᵥ y) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ (X t *ᵥ u) i)
        (fun i ↦ (X t *ᵥ y) i)
      have hsum_u : (∑ i : Fin (m t), (X t *ᵥ u) i ^ 2) = clusterCondVar (X t) xStar := by
        rw [olsLinearComb_sq_eq (hX t) xStar, clusterCondVar_def]
      have hsum_y : (∑ i : Fin (m t), (X t *ᵥ y) i ^ 2) =
          y ⬝ᵥ (ProbabilityTheory.gramMatrix (X t) *ᵥ y) :=
        (ProbabilityTheory.dotProduct_gramMatrix_mulVec (X t) y).symm
      rw [hxy]
      simpa only [dotProduct, hsum_u, hsum_y] using hcs
  have hinv_le : ∀ t : Fin K,
      (mergedCondVar X xStar) ^ 2 * (clusterCondVar (X t) xStar)⁻¹ ≤
        y ⬝ᵥ (ProbabilityTheory.gramMatrix (X t) *ᵥ y) := fun t ↦ by
    rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ (hc_pos t), mul_comm]
    exact hcs_t t
  have hsum_yM : ∑ t : Fin K, y ⬝ᵥ (ProbabilityTheory.gramMatrix (X t) *ᵥ y) =
      mergedCondVar X xStar := by
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
      dsimp only [M]
      rw [← gramMatrix_mergedDesign_eq_sum]
      exact (posDef_gramMatrix_mergedDesign hK hX).det_pos.ne')
    calc
      ∑ t : Fin K, y ⬝ᵥ (ProbabilityTheory.gramMatrix (X t) *ᵥ y)
          = y ⬝ᵥ (M *ᵥ y) := by
            simp_rw [← dotProduct_sum, ← Matrix.sum_mulVec]; rfl
      _ = y ⬝ᵥ xStar := by
            dsimp only [y]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_unit, Matrix.one_mulVec]
      _ = mergedCondVar X xStar := dotProduct_comm y xStar
  have hbound : (mergedCondVar X xStar) ^ 2 *
      ∑ t : Fin K, (clusterCondVar (X t) xStar)⁻¹ ≤ mergedCondVar X xStar := by
    calc
      (mergedCondVar X xStar) ^ 2 * ∑ t : Fin K, (clusterCondVar (X t) xStar)⁻¹
          = ∑ t : Fin K, (mergedCondVar X xStar) ^ 2 * (clusterCondVar (X t) xStar)⁻¹ := by
            rw [Finset.mul_sum]
      _ ≤ ∑ t : Fin K, y ⬝ᵥ (ProbabilityTheory.gramMatrix (X t) *ᵥ y) :=
            Finset.sum_le_sum fun t _ ↦ hinv_le t
      _ = mergedCondVar X xStar := hsum_yM
  have hsum_pos : 0 < ∑ t : Fin K, (clusterCondVar (X t) xStar)⁻¹ :=
    Finset.sum_pos (fun t _ ↦ inv_pos.mpr (hc_pos t)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rw [ensembleOptCondVar_def, inv_eq_one_div, le_div_iff₀ hsum_pos]
  exact (mul_le_mul_iff_right₀ hm_pos).mp (by linarith [hbound])

/-- Trace-averaged single-cluster variance `tr((X^T X)⁻¹)` (expectation over `x_* ~ N(0, I)`). -/
@[nolint defsWithUnderscore]
def clusterAvgVar {ι : Type*} [Fintype ι] {p : ℕ} (X : Matrix ι (Fin p) ℝ) : ℝ :=
  (ProbabilityTheory.gramMatrix X)⁻¹.trace

lemma clusterAvgVar_def {ι : Type*} [Fintype ι] {p : ℕ} (X : Matrix ι (Fin p) ℝ) :
    clusterAvgVar X = (ProbabilityTheory.gramMatrix X)⁻¹.trace := by rfl

/-- Trace-averaged optimal ensemble variance `[∑_{t=1}^K (tr((X_t^T X_t)⁻¹))⁻¹]⁻¹`. -/
@[nolint defsWithUnderscore]
def ensembleAvgCondVar {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) : ℝ :=
  (∑ t : Fin K, (clusterAvgVar (X t))⁻¹)⁻¹

lemma ensembleAvgCondVar_def {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) :
    ensembleAvgCondVar X = (∑ t : Fin K, (clusterAvgVar (X t))⁻¹)⁻¹ := by rfl

/-- Trace-averaged merged variance `tr((∑_{t=1}^K X_t^T X_t)⁻¹)`. -/
@[nolint defsWithUnderscore]
def mergedAvgCondVar {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) : ℝ :=
  (∑ t : Fin K, ProbabilityTheory.gramMatrix (X t))⁻¹.trace

lemma mergedAvgCondVar_def {K p : ℕ} {m : Fin K → ℕ}
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) :
    mergedAvgCondVar X = (∑ t : Fin K, ProbabilityTheory.gramMatrix (X t))⁻¹.trace := by rfl

end ConditionalVariances

/-! ### Section 2: Centered Random Forest Partition, Weights, and Linear Outcome Model -/

section CenteredRandomForest

/-- Tree split depth `⌈log₂ k_n⌉` for leaf budget parameter `k_n`. -/
@[nolint defsWithUnderscore]
def treeDepth (k_n : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 k_n)

lemma treeDepth_def (k_n : ℝ) : treeDepth k_n = Nat.ceil (Real.logb 2 k_n) := by rfl

/-- Number of times coordinate `j : Fin p` is chosen across `L` random splits
`θ : Fin L → Fin p`. -/
@[nolint defsWithUnderscore]
def splitCount {L p : ℕ} (θ : Fin L → Fin p) (j : Fin p) : ℕ :=
  by classical exact (Finset.univ.filter fun ℓ : Fin L ↦ θ ℓ = j).card

lemma splitCount_def {L p : ℕ} (θ : Fin L → Fin p) (j : Fin p) :
    splitCount θ j =
      by classical exact (Finset.univ.filter fun ℓ : Fin L ↦ θ ℓ = j).card := by rfl

lemma sum_splitCount {L p : ℕ} (θ : Fin L → Fin p) :
    ∑ j : Fin p, splitCount θ j = L := by
  classical
  simp only [splitCount_def]
  rw [← Finset.card_biUnion]
  · have hbi : Finset.univ.biUnion (fun j : Fin p ↦ Finset.univ.filter fun ℓ : Fin L ↦ θ ℓ = j) =
        Finset.univ := by
      ext ℓ
      simp
    rw [hbi, Finset.card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun ℓ h1 h2 ↦
      hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Discrete categorical probability measure on `Fin p` with coordinate weights `prob`. -/
@[nolint defsWithUnderscore]
def splitMeasure {p : ℕ} (prob : Fin p → unitInterval) : Measure (Fin p) :=
  ∑ j : Fin p, ENNReal.ofReal (prob j : ℝ) • Measure.dirac j

lemma splitMeasure_def {p : ℕ} (prob : Fin p → unitInterval) :
    splitMeasure prob = ∑ j : Fin p, ENNReal.ofReal (prob j : ℝ) • Measure.dirac j := by rfl

lemma isProbabilityMeasure_splitMeasure {p : ℕ} (prob : Fin p → unitInterval)
    (hsum : ∑ j : Fin p, (prob j : ℝ) = 1) :
    IsProbabilityMeasure (splitMeasure prob) := by
  constructor
  have hsum_meas : ∀ s : Finset (Fin p),
      (∑ j ∈ s, ENNReal.ofReal (prob j : ℝ) • Measure.dirac j) Set.univ =
        ∑ j ∈ s, ENNReal.ofReal (prob j : ℝ) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha,
        smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ a), mul_one]
  rw [splitMeasure_def, hsum_meas Finset.univ,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (prob j).2.1), hsum, ENNReal.ofReal_one]

/-- Dyadic bin index in `{0, ..., 2^K - 1}` for a point `u ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
def dyadicIndex (K : ℕ) (u : ℝ) : ℕ :=
  min (2 ^ K - 1) (Nat.floor (u * (2 : ℝ) ^ K))

lemma dyadicIndex_def (K : ℕ) (u : ℝ) :
    dyadicIndex K u = min (2 ^ K - 1) (Nat.floor (u * (2 : ℝ) ^ K)) := by rfl

lemma dyadicIndex_lt (K : ℕ) (u : ℝ) : dyadicIndex K u < 2 ^ K := by
  rw [dyadicIndex_def]
  exact Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (Nat.one_le_two_pow) Nat.one_pos)

/-- Left endpoint of the `K`-split dyadic cell on `[a, a + ω]` containing `a + ω * u`. -/
@[nolint defsWithUnderscore]
def dyadicLeftEndpoint (a ω : ℝ) (K : ℕ) (u : ℝ) : ℝ :=
  a + ω * ((dyadicIndex K u : ℝ) / (2 : ℝ) ^ K)

lemma dyadicLeftEndpoint_def (a ω : ℝ) (K : ℕ) (u : ℝ) :
    dyadicLeftEndpoint a ω K u = a + ω * ((dyadicIndex K u : ℝ) / (2 : ℝ) ^ K) := by rfl

/-- Right endpoint of the `K`-split dyadic cell on `[a, a + ω]` containing `a + ω * u`. -/
@[nolint defsWithUnderscore]
def dyadicRightEndpoint (a ω : ℝ) (K : ℕ) (u : ℝ) : ℝ :=
  a + ω * (((dyadicIndex K u : ℝ) + 1) / (2 : ℝ) ^ K)

lemma dyadicRightEndpoint_def (a ω : ℝ) (K : ℕ) (u : ℝ) :
    dyadicRightEndpoint a ω K u = a + ω * (((dyadicIndex K u : ℝ) + 1) / (2 : ℝ) ^ K) := by rfl

lemma dyadicRightEndpoint_sub_left (a ω : ℝ) (K : ℕ) (u : ℝ) :
    dyadicRightEndpoint a ω K u - dyadicLeftEndpoint a ω K u = ω * (2 : ℝ) ^ (-(K : ℤ)) := by
  rw [dyadicRightEndpoint_def, dyadicLeftEndpoint_def, _root_.zpow_neg, zpow_natCast]
  ring

/-- Dyadic rectangular cell `∏_j (a_{nj}, b_{nj}]` containing `xStar` inside
`∏_j [a j, a j + ω j]`. -/
@[nolint defsWithUnderscore]
def dyadicCell {p : ℕ} (a ω : Fin p → ℝ) (K : Fin p → ℕ) (xStar : Fin p → ℝ) :
    Set (Fin p → ℝ) :=
  Set.univ.pi fun j ↦
    Set.Ioc (dyadicLeftEndpoint (a j) (ω j) (K j) ((xStar j - a j) / ω j))
      (dyadicRightEndpoint (a j) (ω j) (K j) ((xStar j - a j) / ω j))

lemma dyadicCell_def {p : ℕ} (a ω : Fin p → ℝ) (K : Fin p → ℕ) (xStar : Fin p → ℝ) :
    dyadicCell a ω K xStar =
      Set.univ.pi fun j ↦
        Set.Ioc (dyadicLeftEndpoint (a j) (ω j) (K j) ((xStar j - a j) / ω j))
          (dyadicRightEndpoint (a j) (ω j) (K j) ((xStar j - a j) / ω j)) := by rfl

/-- Number of training points `x_i` falling in `cell` (`N_n(x_*, θ)`). -/
@[nolint defsWithUnderscore]
def rfCellCount {n p : ℕ} (x : Fin n → Fin p → ℝ) (cell : Set (Fin p → ℝ)) : ℕ :=
  by classical exact (Finset.univ.filter fun i : Fin n ↦ x i ∈ cell).card

lemma rfCellCount_def {n p : ℕ} (x : Fin n → Fin p → ℝ) (cell : Set (Fin p → ℝ)) :
    rfCellCount x cell =
      by classical exact (Finset.univ.filter fun i : Fin n ↦ x i ∈ cell).card := by rfl

/-- Number of cluster training points falling in `cell` when `x_*` also belongs to `clusterBox`
(`N_t(x_*, θ)`). -/
@[nolint defsWithUnderscore]
def rfClusterCellCount {n p : ℕ} (x : Fin n → Fin p → ℝ) (inCluster : Fin n → Bool)
    (clusterBox cell : Set (Fin p → ℝ)) (xStar : Fin p → ℝ) : ℕ :=
  by classical exact
    (Finset.univ.filter fun i : Fin n ↦
      inCluster i = true ∧ xStar ∈ clusterBox ∧ x i ∈ clusterBox ∧ x i ∈ cell).card

lemma rfClusterCellCount_def {n p : ℕ} (x : Fin n → Fin p → ℝ) (inCluster : Fin n → Bool)
    (clusterBox cell : Set (Fin p → ℝ)) (xStar : Fin p → ℝ) :
    rfClusterCellCount x inCluster clusterBox cell xStar =
      by classical exact
        (Finset.univ.filter fun i : Fin n ↦
          inCluster i = true ∧ xStar ∈ clusterBox ∧ x i ∈ clusterBox ∧ x i ∈ cell).card := by rfl

/-- Merged centered-tree weight `H_i(x_*, θ)` (`1_{x_i ∈ cell} / N_n`, `0` when `N_n = 0`). -/
@[nolint defsWithUnderscore]
def rfMergedWeight {n p : ℕ} (x : Fin n → Fin p → ℝ) (cell : Set (Fin p → ℝ))
    (i : Fin n) : ℝ :=
  by classical exact if x i ∈ cell then ((rfCellCount x cell : ℝ))⁻¹ else 0

lemma rfMergedWeight_def {n p : ℕ} (x : Fin n → Fin p → ℝ) (cell : Set (Fin p → ℝ))
    (i : Fin n) :
    rfMergedWeight x cell i =
      by classical exact if x i ∈ cell then ((rfCellCount x cell : ℝ))⁻¹ else 0 := by rfl

/-- Cluster-level centered-tree weight `W_{it}(x_*, θ)`. -/
@[nolint defsWithUnderscore]
def rfClusterWeight {n p : ℕ} (x : Fin n → Fin p → ℝ) (inCluster : Fin n → Bool)
    (clusterBox cell : Set (Fin p → ℝ)) (xStar : Fin p → ℝ) (i : Fin n) : ℝ :=
  by classical exact
    if inCluster i = true ∧ xStar ∈ clusterBox ∧ x i ∈ clusterBox ∧ x i ∈ cell
    then ((rfClusterCellCount x inCluster clusterBox cell xStar : ℝ))⁻¹
    else 0

lemma rfClusterWeight_def {n p : ℕ} (x : Fin n → Fin p → ℝ) (inCluster : Fin n → Bool)
    (clusterBox cell : Set (Fin p → ℝ)) (xStar : Fin p → ℝ) (i : Fin n) :
    rfClusterWeight x inCluster clusterBox cell xStar i =
      by classical exact
        if inCluster i = true ∧ xStar ∈ clusterBox ∧ x i ∈ clusterBox ∧ x i ∈ cell
        then ((rfClusterCellCount x inCluster clusterBox cell xStar : ℝ))⁻¹
        else 0 := by rfl

/-- Total ensemble weight `W_i(x_*, θ) = ∑_{t=1}^K W_{it}(x_*, θ)`. -/
@[nolint defsWithUnderscore]
def rfEnsembleWeight {K n p : ℕ} (x : Fin n → Fin p → ℝ) (clusterOf : Fin n → Fin K)
    (clusterBox : Fin K → Set (Fin p → ℝ)) (cell : Fin K → Set (Fin p → ℝ))
    (xStar : Fin p → ℝ) (i : Fin n) : ℝ :=
  ∑ t : Fin K,
    rfClusterWeight x (fun k ↦ decide (clusterOf k = t)) (clusterBox t) (cell t) xStar i

lemma rfEnsembleWeight_def {K n p : ℕ} (x : Fin n → Fin p → ℝ)
    (clusterOf : Fin n → Fin K) (clusterBox : Fin K → Set (Fin p → ℝ))
    (cell : Fin K → Set (Fin p → ℝ)) (xStar : Fin p → ℝ) (i : Fin n) :
    rfEnsembleWeight x clusterOf clusterBox cell xStar i =
      ∑ t : Fin K,
        rfClusterWeight x (fun k ↦ decide (clusterOf k = t)) (clusterBox t) (cell t) xStar i := by
  rfl

/-- Single-tree weighted average prediction `∑_{i=1}^n Y_i W_i`. -/
@[nolint defsWithUnderscore]
def rfTreePrediction {n : ℕ} (W Y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Y i * W i

lemma rfTreePrediction_def {n : ℕ} (W Y : Fin n → ℝ) :
    rfTreePrediction W Y = ∑ i : Fin n, Y i * W i := by rfl

/-- Forest prediction `∑_{i=1}^n Y_i E_θ[W_i(θ)]` obtained by averaging tree weights over `Pθ`. -/
@[nolint defsWithUnderscore]
def rfForestPrediction {Ωθ : Type*} [MeasurableSpace Ωθ] (Pθ : Measure Ωθ) {n : ℕ}
    (W : Ωθ → Fin n → ℝ) (Y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Y i * ∫ θ, W θ i ∂Pθ

lemma rfForestPrediction_def {Ωθ : Type*} [MeasurableSpace Ωθ] (Pθ : Measure Ωθ) {n : ℕ}
    (W : Ωθ → Fin n → ℝ) (Y : Fin n → ℝ) :
    rfForestPrediction Pθ W Y = ∑ i : Fin n, Y i * ∫ θ, W θ i ∂Pθ := by rfl

/-- Sparse linear regression function `f(x) = x_S^T β_S = ∑_{j ∈ S} β_j x_j`. -/
@[nolint defsWithUnderscore]
def linearRegFun {p : ℕ} (S : Finset (Fin p)) (β x : Fin p → ℝ) : ℝ :=
  ∑ j ∈ S, β j * x j

lemma linearRegFun_def {p : ℕ} (S : Finset (Fin p)) (β x : Fin p → ℝ) :
    linearRegFun S β x = ∑ j ∈ S, β j * x j := by rfl

end CenteredRandomForest

end Papers.arxiv_2106_02589
