module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jackson P. Lautier, Vladimir Pozdnyakov, and Jun Yan, "Estimating a discrete distribution
subject to random left-truncation with an application to structured finance" (published as
"Estimating a distribution function for discrete data subject to random truncation with an
application to structured finance", https://doi.org/10.1016/j.ecosta.2023.05.005),
arXiv:2108.04854, https://arxiv.org/abs/2108.04854. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2108_04854.Defs

/-!
# Discrete Random Left-Truncation: Estimators, Matrices, Test Statistics, and Measurability

This module defines the finite-sample Woodroofe-type discrete estimators, Euclidean parameter and
estimator vectors, asymptotic covariance and Jacobian matrices, goodness-of-fit chi-squared test
statistics, and almost-everywhere measurability lemmas for sample sequences.

## Main declarations

- **Scalar estimators**: `samplePrefix`, `empPMF`, `empFStar`, `empGStar`, `empAtRisk`,
  `empJointAtRisk`, `empHazard`, `empRevHazard`, `empSurvival`, `empCdfF`, `empCdfG`.
- **Euclidean vectors**: `atRiskVec`, `hazardVec`, `revHazardVec`, `revHazardTestVec`,
  `unifRevHazardTestVec`, `survVec`, `cdfGVec`, `empAtRiskVec`, `empHazardVec`,
  `rawEmpHazardVec`, `empRevHazardVec`, `rawEmpRevHazardVec`, `empRevHazardTestVec`,
  `empSurvivalVec`, `empCdfGVec`.
- **Covariance and Jacobian matrices**: `atRiskCovMatrix`, `hazardCovMatrix`,
  `revHazardCovMatrix`, `revHazardTestCovMatrix`, `empUnifRevHazardTestCovMatrix`,
  `survDiagMatrix`, `survLogJacobian`, `survCovMatrix`, `cdfGDiagMatrix`, `cdfGLogJacobian`,
  `cdfGCovMatrix`.
- **Goodness-of-fit test statistics**: `truncTestStat`, `unifTruncTestStat`.
- **Measurability**: `aemeasurable_empFStar` through `aemeasurable_unifTruncTestStat`.

## Source correspondence

- `arXiv:2108.04854`, Section 2.3 (``): estimators `\hat{\lambda}_n`,
  `\hat{C}_n`, `\hat{F}_n`, `\hat{\beta}_n`, `\hat{G}_n`, and vectors `\hat{\bm{\Lambda}}_n`,
  `\hat{\mathbf{B}}_n` (``–``, ``,
  ``).
- `arXiv:2108.04854`, Section 3 (``): `\hat{S}_n` (``),
  covariance and Jacobian matrices `\bm{\Sigma}_c`, `\bm{\Sigma}_f`, `\bm{\Sigma}_g`, `\mathbf{R}`,
  `\mathbf{K}`, `\mathbf{W}`, `\mathbf{M}`, `\bm{\Sigma}_g^*`, `\bm{\Sigma}_{g,U}^*`, and test
  statistics `\mathbb{Q}_G`, `\mathbb{Q}_U` (``, ``,
  ``, ``, ``, ``,
  ``).

## Formalization Notes

In `cdfGLogJacobian` (`\mathbf{M}` in ``), the index condition is strict (`y < k`),
matching the strict product `k > y` in `` and ``; see
`README.md#formalization-notes`.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2108_04854

/-! ### Finite-sample scalar estimators -/

/-- Extracts the first `n` observations of a sample sequence `S : ℕ → Ω → ℕ × ℕ` at outcome `ω`. -/
def samplePrefix {Ω : Type*} (S : ℕ → Ω → ℕ × ℕ) (n : ℕ) (ω : Ω) : Fin n → ℕ × ℕ :=
  fun i ↦ S i.1 ω

lemma samplePrefix_def {Ω : Type*} (S : ℕ → Ω → ℕ × ℕ) (n : ℕ) (ω : Ω) :
    samplePrefix S n ω = fun i ↦ S i.1 ω := by rfl

@[simp, grind =]
lemma samplePrefix_apply {Ω : Type*} (S : ℕ → Ω → ℕ × ℕ) (n : ℕ) (ω : Ω) (i : Fin n) :
    samplePrefix S n ω i = S i.1 ω := by rfl

/-- Empirical joint probability mass
`\hat{h}_{vu} = n^{-1} \sum_{i=1}^n \mathbf{1}_{(X_i,Y_i)=(u,v)}`. -/
noncomputable def empPMF {n : ℕ} (obs : Fin n → ℕ × ℕ) (u v : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if obs i = (u, v) then (1 : ℝ) else 0

/-- Empirical conditional `X`-marginal
`\hat{f}_{*,n}(x) = n^{-1} \sum_{i=1}^n \mathbf{1}_{X_i = x}`. -/
noncomputable def empFStar {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if (obs i).1 = x then (1 : ℝ) else 0

/-- Empirical conditional `Y`-marginal
`\hat{g}_{*,n}(y) = n^{-1} \sum_{i=1}^n \mathbf{1}_{Y_i = y}`. -/
noncomputable def empGStar {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if (obs i).2 = y then (1 : ℝ) else 0

/-- Empirical at-risk proportion
`\hat{C}_n(x) = n^{-1} \sum_{i=1}^n \mathbf{1}_{Y_i \le x \le X_i}`. -/
noncomputable def empAtRisk {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if (obs i).2 ≤ x ∧ x ≤ (obs i).1 then (1 : ℝ) else 0

/-- Empirical joint at-risk proportion
`\hat{c}_n(u, v) = n^{-1} \sum_{i=1}^n \mathbf{1}_{Y_i \le \min(u, v),\, \max(u, v) \le X_i}`. -/
noncomputable def empJointAtRisk {n : ℕ} (obs : Fin n → ℕ × ℕ) (u v : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if (obs i).2 ≤ min u v ∧ max u v ≤ (obs i).1 then (1 : ℝ) else 0

/-- Woodroofe-type discrete hazard rate estimator
`\hat{\lambda}_n(x) = \hat{f}_{*,n}(x) / \hat{C}_n(x)`. -/
noncomputable def empHazard {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) : ℝ :=
  empFStar obs x / empAtRisk obs x

/-- Woodroofe-type discrete reverse hazard rate estimator
`\hat{\beta}_n(y) = \hat{g}_{*,n}(y) / \hat{C}_n(y)`. -/
noncomputable def empRevHazard {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : ℕ) : ℝ :=
  empGStar obs y / empAtRisk obs y

/-- Product-limit survival estimator
`\hat{S}_n(x) = \prod_{k = \Delta + 1}^x (1 - \hat{\lambda}_n(k))`. -/
noncomputable def empSurvival (Δ : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc (Δ + 1) x, (1 - empHazard obs k)

/-- Product-limit lifetime cdf estimator `\hat{F}_n(x) = 1 - \hat{S}_n(x)`. -/
noncomputable def empCdfF (Δ : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) : ℝ :=
  1 - empSurvival Δ obs x

/-- Product-limit truncation cdf estimator
`\hat{G}_n(y) = \prod_{k = y + 1}^{\Delta + m} (1 - \hat{\beta}_n(k))`. -/
noncomputable def empCdfG (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ioc y (Δ + m), (1 - empRevHazard obs k)

lemma empPMF_def {n : ℕ} (obs : Fin n → ℕ × ℕ) (u v : ℕ) :
    empPMF obs u v = (n : ℝ)⁻¹ * ∑ i : Fin n, if obs i = (u, v) then (1 : ℝ) else 0 := by rfl
lemma empFStar_def {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) :
    empFStar obs x = (n : ℝ)⁻¹ * ∑ i : Fin n, if (obs i).1 = x then (1 : ℝ) else 0 := by rfl
lemma empGStar_def {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : ℕ) :
    empGStar obs y = (n : ℝ)⁻¹ * ∑ i : Fin n, if (obs i).2 = y then (1 : ℝ) else 0 := by rfl
lemma empAtRisk_def {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) :
    empAtRisk obs x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, if (obs i).2 ≤ x ∧ x ≤ (obs i).1 then (1 : ℝ) else 0 := by rfl
lemma empJointAtRisk_def {n : ℕ} (obs : Fin n → ℕ × ℕ) (u v : ℕ) :
    empJointAtRisk obs u v =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        if (obs i).2 ≤ min u v ∧ max u v ≤ (obs i).1 then (1 : ℝ) else 0 := by rfl
lemma empHazard_def {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) :
    empHazard obs x = empFStar obs x / empAtRisk obs x := by rfl
lemma empRevHazard_def {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : ℕ) :
    empRevHazard obs y = empGStar obs y / empAtRisk obs y := by rfl
lemma empSurvival_def (Δ : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) :
    empSurvival Δ obs x = ∏ k ∈ Finset.Icc (Δ + 1) x, (1 - empHazard obs k) := by rfl
lemma empCdfF_def (Δ : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) :
    empCdfF Δ obs x = 1 - empSurvival Δ obs x := by rfl
lemma empCdfG_def (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : ℕ) :
    empCdfG Δ m obs y = ∏ k ∈ Finset.Ioc y (Δ + m), (1 - empRevHazard obs k) := by rfl

lemma empPMF_samplePrefix_eq_range {Ω : Type*} (S : ℕ → Ω → ℕ × ℕ) (n : ℕ) (ω : Ω) (u v : ℕ) :
    empPMF (samplePrefix S n ω) u v =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if S i ω = (u, v) then (1 : ℝ) else 0 := by
  rw [empPMF_def]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i ↦ if S i ω = (u, v) then (1 : ℝ) else 0) n

lemma empFStar_samplePrefix_eq_range {Ω : Type*} (S : ℕ → Ω → ℕ × ℕ) (n : ℕ) (ω : Ω) (x : ℕ) :
    empFStar (samplePrefix S n ω) x =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if (S i ω).1 = x then (1 : ℝ) else 0 := by
  rw [empFStar_def]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i ↦ if (S i ω).1 = x then (1 : ℝ) else 0) n

lemma empGStar_samplePrefix_eq_range {Ω : Type*} (S : ℕ → Ω → ℕ × ℕ) (n : ℕ) (ω : Ω) (y : ℕ) :
    empGStar (samplePrefix S n ω) y =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if (S i ω).2 = y then (1 : ℝ) else 0 := by
  rw [empGStar_def]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i ↦ if (S i ω).2 = y then (1 : ℝ) else 0) n

lemma empAtRisk_samplePrefix_eq_range {Ω : Type*} (S : ℕ → Ω → ℕ × ℕ) (n : ℕ) (ω : Ω) (x : ℕ) :
    empAtRisk (samplePrefix S n ω) x =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (S i ω).2 ≤ x ∧ x ≤ (S i ω).1 then (1 : ℝ) else 0 := by
  rw [empAtRisk_def]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ if (S i ω).2 ≤ x ∧ x ≤ (S i ω).1 then (1 : ℝ) else 0) n

lemma empJointAtRisk_samplePrefix_eq_range {Ω : Type*} (S : ℕ → Ω → ℕ × ℕ) (n : ℕ) (ω : Ω)
    (u v : ℕ) :
    empJointAtRisk (samplePrefix S n ω) u v =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (S i ω).2 ≤ min u v ∧ max u v ≤ (S i ω).1 then (1 : ℝ) else 0 := by
  rw [empJointAtRisk_def]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ if (S i ω).2 ≤ min u v ∧ max u v ≤ (S i ω).1 then (1 : ℝ) else 0) n

private lemma empAvg_indicator_nonneg {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, if P i then (1 : ℝ) else 0 := by
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> norm_num

lemma empPMF_nonneg {n : ℕ} (obs : Fin n → ℕ × ℕ) (u v : ℕ) : 0 ≤ empPMF obs u v :=
  empAvg_indicator_nonneg fun i ↦ obs i = (u, v)

lemma empFStar_nonneg {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) : 0 ≤ empFStar obs x :=
  empAvg_indicator_nonneg fun i ↦ (obs i).1 = x

lemma empGStar_nonneg {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : ℕ) : 0 ≤ empGStar obs y :=
  empAvg_indicator_nonneg fun i ↦ (obs i).2 = y

lemma empAtRisk_nonneg {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) : 0 ≤ empAtRisk obs x :=
  empAvg_indicator_nonneg fun i ↦ (obs i).2 ≤ x ∧ x ≤ (obs i).1

lemma empJointAtRisk_nonneg {n : ℕ} (obs : Fin n → ℕ × ℕ) (u v : ℕ) :
    0 ≤ empJointAtRisk obs u v :=
  empAvg_indicator_nonneg fun i ↦ (obs i).2 ≤ min u v ∧ max u v ≤ (obs i).1

lemma empHazard_nonneg {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : ℕ) : 0 ≤ empHazard obs x :=
  div_nonneg (empFStar_nonneg obs x) (empAtRisk_nonneg obs x)

lemma empRevHazard_nonneg {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : ℕ) : 0 ≤ empRevHazard obs y :=
  div_nonneg (empGStar_nonneg obs y) (empAtRisk_nonneg obs y)

/-- When all observations lie in `trapezoid Δ m ω`, the at-risk proportion at the upper endpoint
`ω` equals the empirical marginal `\hat{f}_{*,n}(\omega)`. -/
lemma empAtRisk_top_eq_empFStar {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) :
    empAtRisk obs ω = empFStar obs ω := by
  rw [empAtRisk_def, empFStar_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := mem_trapezoid.mp (hobs i)
  have hiff : ((obs i).2 ≤ ω ∧ ω ≤ (obs i).1) ↔ (obs i).1 = ω :=
    ⟨fun h ↦ le_antisymm hi.1.2 h.2, fun h ↦ ⟨hi.2.2.trans (le_of_eq h), le_of_eq h.symm⟩⟩
  rw [if_congr hiff rfl rfl]

/-- When all observations lie in `trapezoid Δ m ω`, the at-risk proportion at the lower endpoint
`Δ + 1` equals the empirical marginal `\hat{g}_{*,n}(\Delta + 1)`. -/
lemma empAtRisk_bot_eq_empGStar {Δ m ω n : ℕ} {obs : Fin n → ℕ × ℕ}
    (hobs : ∀ i, obs i ∈ trapezoid Δ m ω) :
    empAtRisk obs (Δ + 1) = empGStar obs (Δ + 1) := by
  rw [empAtRisk_def, empGStar_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := mem_trapezoid.mp (hobs i)
  have hiff : ((obs i).2 ≤ Δ + 1 ∧ Δ + 1 ≤ (obs i).1) ↔ (obs i).2 = Δ + 1 :=
    ⟨fun h ↦ le_antisymm h.1 hi.2.1.1, fun h ↦ ⟨le_of_eq h, hi.1.1⟩⟩
  rw [if_congr hiff rfl rfl]

/-! ### Vector forms in `EuclideanSpace ℝ` -/

/-- Population at-risk vector `\mathbf{C} = (C(\Delta + 1), ..., C(\omega))^\top`. -/
noncomputable def atRiskVec (Δ ω : ℕ) (μX μY : Measure ℕ) : EuclideanSpace ℝ (xSupport Δ ω) :=
  WithLp.toLp 2 fun x : xSupport Δ ω ↦ atRiskProb μX μY x.1

/-- Population hazard rate vector
`\bm{\Lambda} = (\lambda(\Delta + 1), ..., \lambda(\omega))^\top`. -/
noncomputable def hazardVec (Δ ω : ℕ) (μX : Measure ℕ) : EuclideanSpace ℝ (xSupport Δ ω) :=
  WithLp.toLp 2 fun x : xSupport Δ ω ↦ hazardRate μX x.1

/-- Population reverse hazard rate vector
`\mathbf{B} = (\beta(\Delta + 1), ..., \beta(\Delta + m))^\top`. -/
noncomputable def revHazardVec (Δ m : ℕ) (μY : Measure ℕ) : EuclideanSpace ℝ (ySupport Δ m) :=
  WithLp.toLp 2 fun y : ySupport Δ m ↦ revHazardRate μY y.1

/-- Non-degenerate population reverse hazard vector
`\mathbf{B}^* = (\beta(\Delta + 2), ..., \beta(\Delta + m))^\top`. -/
noncomputable def revHazardTestVec (Δ m : ℕ) (μY : Measure ℕ) :
    EuclideanSpace ℝ (yTestSupport Δ m) :=
  WithLp.toLp 2 fun y : yTestSupport Δ m ↦ revHazardRate μY y.1

/-- Null discrete-uniform reverse hazard vector
`\mathbf{B}_U^* = (1/2, 1/3, ..., 1/m)^\top` on `yTestSupport Δ m`. -/
noncomputable def unifRevHazardTestVec (Δ m : ℕ) : EuclideanSpace ℝ (yTestSupport Δ m) :=
  WithLp.toLp 2 fun y : yTestSupport Δ m ↦ ((y.1 : ℝ) - (Δ : ℝ))⁻¹

/-- Population survival vector `\mathbf{S} = (S(\Delta + 1), ..., S(\omega))^\top`. -/
noncomputable def survVec (Δ ω : ℕ) (μX : Measure ℕ) : EuclideanSpace ℝ (xSupport Δ ω) :=
  WithLp.toLp 2 fun x : xSupport Δ ω ↦ survX μX x.1

/-- Population truncation cdf vector `\mathbf{G} = (G(\Delta + 1), ..., G(\Delta + m))^\top`. -/
noncomputable def cdfGVec (Δ m : ℕ) (μY : Measure ℕ) : EuclideanSpace ℝ (ySupport Δ m) :=
  WithLp.toLp 2 fun y : ySupport Δ m ↦ cdfY μY y.1

/-- Empirical at-risk vector
`\hat{\mathbf{C}}_n = (\hat{C}_n(\Delta + 1), ..., \hat{C}_n(\omega))^\top`. -/
noncomputable def empAtRiskVec (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    EuclideanSpace ℝ (xSupport Δ ω) :=
  WithLp.toLp 2 fun x : xSupport Δ ω ↦ empAtRisk obs x.1

/-- Empirical hazard vector
`\hat{\bm{\Lambda}}_n = (\hat{\lambda}_n(\Delta + 1), ..., \hat{\lambda}_n(\omega - 1), 1)^\top`,
fixing the top endpoint to `1`. -/
noncomputable def empHazardVec (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    EuclideanSpace ℝ (xSupport Δ ω) :=
  WithLp.toLp 2 fun x : xSupport Δ ω ↦ if x.1 = ω then 1 else empHazard obs x.1

/-- Unmodified empirical hazard vector
`(\hat{\lambda}_n(\Delta + 1), ..., \hat{\lambda}_n(\omega))^\top`. -/
noncomputable def rawEmpHazardVec (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    EuclideanSpace ℝ (xSupport Δ ω) :=
  WithLp.toLp 2 fun x : xSupport Δ ω ↦ empHazard obs x.1

/-- Empirical reverse hazard vector
`\hat{\mathbf{B}}_n = (1, \hat{\beta}_n(\Delta + 2), ..., \hat{\beta}_n(\Delta + m))^\top`,
fixing the bottom endpoint to `1`. -/
noncomputable def empRevHazardVec (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    EuclideanSpace ℝ (ySupport Δ m) :=
  WithLp.toLp 2 fun y : ySupport Δ m ↦ if y.1 = Δ + 1 then 1 else empRevHazard obs y.1

/-- Unmodified empirical reverse hazard vector
`(\hat{\beta}_n(\Delta + 1), ..., \hat{\beta}_n(\Delta + m))^\top`. -/
noncomputable def rawEmpRevHazardVec (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    EuclideanSpace ℝ (ySupport Δ m) :=
  WithLp.toLp 2 fun y : ySupport Δ m ↦ empRevHazard obs y.1

/-- Non-degenerate empirical reverse hazard vector
`\hat{\mathbf{B}}_n^* = (\hat{\beta}_n(\Delta + 2), ..., \hat{\beta}_n(\Delta + m))^\top`. -/
noncomputable def empRevHazardTestVec (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    EuclideanSpace ℝ (yTestSupport Δ m) :=
  WithLp.toLp 2 fun y : yTestSupport Δ m ↦ empRevHazard obs y.1

/-- Empirical survival vector
`\hat{\mathbf{S}}_n = (\hat{S}_n(\Delta + 1), ..., \hat{S}_n(\omega))^\top`. -/
noncomputable def empSurvivalVec (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    EuclideanSpace ℝ (xSupport Δ ω) :=
  WithLp.toLp 2 fun x : xSupport Δ ω ↦ empSurvival Δ obs x.1

/-- Empirical truncation cdf vector
`\hat{\mathbf{G}}_n = (\hat{G}_n(\Delta + 1), ..., \hat{G}_n(\Delta + m))^\top`. -/
noncomputable def empCdfGVec (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    EuclideanSpace ℝ (ySupport Δ m) :=
  WithLp.toLp 2 fun y : ySupport Δ m ↦ empCdfG Δ m obs y.1

lemma atRiskVec_def (Δ ω : ℕ) (μX μY : Measure ℕ) :
    atRiskVec Δ ω μX μY = WithLp.toLp 2 fun x : xSupport Δ ω ↦ atRiskProb μX μY x.1 := by rfl
lemma hazardVec_def (Δ ω : ℕ) (μX : Measure ℕ) :
    hazardVec Δ ω μX = WithLp.toLp 2 fun x : xSupport Δ ω ↦ hazardRate μX x.1 := by rfl
lemma revHazardVec_def (Δ m : ℕ) (μY : Measure ℕ) :
    revHazardVec Δ m μY = WithLp.toLp 2 fun y : ySupport Δ m ↦ revHazardRate μY y.1 := by rfl
lemma revHazardTestVec_def (Δ m : ℕ) (μY : Measure ℕ) :
    revHazardTestVec Δ m μY =
      WithLp.toLp 2 fun y : yTestSupport Δ m ↦ revHazardRate μY y.1 := by rfl
lemma unifRevHazardTestVec_def (Δ m : ℕ) :
    unifRevHazardTestVec Δ m =
      WithLp.toLp 2 fun y : yTestSupport Δ m ↦ ((y.1 : ℝ) - (Δ : ℝ))⁻¹ := by rfl
lemma survVec_def (Δ ω : ℕ) (μX : Measure ℕ) :
    survVec Δ ω μX = WithLp.toLp 2 fun x : xSupport Δ ω ↦ survX μX x.1 := by rfl
lemma cdfGVec_def (Δ m : ℕ) (μY : Measure ℕ) :
    cdfGVec Δ m μY = WithLp.toLp 2 fun y : ySupport Δ m ↦ cdfY μY y.1 := by rfl
lemma empAtRiskVec_def (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    empAtRiskVec Δ ω obs = WithLp.toLp 2 fun x : xSupport Δ ω ↦ empAtRisk obs x.1 := by rfl
lemma empHazardVec_def (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    empHazardVec Δ ω obs =
      WithLp.toLp 2 fun x : xSupport Δ ω ↦ if x.1 = ω then 1 else empHazard obs x.1 := by rfl
lemma rawEmpHazardVec_def (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    rawEmpHazardVec Δ ω obs = WithLp.toLp 2 fun x : xSupport Δ ω ↦ empHazard obs x.1 := by rfl
lemma empRevHazardVec_def (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    empRevHazardVec Δ m obs =
      WithLp.toLp 2 fun y : ySupport Δ m ↦ if y.1 = Δ + 1 then 1 else empRevHazard obs y.1 := by rfl
lemma rawEmpRevHazardVec_def (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    rawEmpRevHazardVec Δ m obs = WithLp.toLp 2 fun y : ySupport Δ m ↦ empRevHazard obs y.1 := by rfl
lemma empRevHazardTestVec_def (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    empRevHazardTestVec Δ m obs =
      WithLp.toLp 2 fun y : yTestSupport Δ m ↦ empRevHazard obs y.1 := by rfl
lemma empSurvivalVec_def (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    empSurvivalVec Δ ω obs = WithLp.toLp 2 fun x : xSupport Δ ω ↦ empSurvival Δ obs x.1 := by rfl
lemma empCdfGVec_def (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    empCdfGVec Δ m obs = WithLp.toLp 2 fun y : ySupport Δ m ↦ empCdfG Δ m obs y.1 := by rfl

@[simp, grind =]
lemma atRiskVec_apply (Δ ω : ℕ) (μX μY : Measure ℕ) (x : xSupport Δ ω) :
    atRiskVec Δ ω μX μY x = atRiskProb μX μY x.1 := by rfl

@[simp, grind =]
lemma hazardVec_apply (Δ ω : ℕ) (μX : Measure ℕ) (x : xSupport Δ ω) :
    hazardVec Δ ω μX x = hazardRate μX x.1 := by rfl

@[simp, grind =]
lemma revHazardVec_apply (Δ m : ℕ) (μY : Measure ℕ) (y : ySupport Δ m) :
    revHazardVec Δ m μY y = revHazardRate μY y.1 := by rfl

@[simp, grind =]
lemma revHazardTestVec_apply (Δ m : ℕ) (μY : Measure ℕ) (y : yTestSupport Δ m) :
    revHazardTestVec Δ m μY y = revHazardRate μY y.1 := by rfl

@[simp, grind =]
lemma unifRevHazardTestVec_apply (Δ m : ℕ) (y : yTestSupport Δ m) :
    unifRevHazardTestVec Δ m y = ((y.1 : ℝ) - (Δ : ℝ))⁻¹ := by rfl

@[simp, grind =]
lemma survVec_apply (Δ ω : ℕ) (μX : Measure ℕ) (x : xSupport Δ ω) :
    survVec Δ ω μX x = survX μX x.1 := by rfl

@[simp, grind =]
lemma cdfGVec_apply (Δ m : ℕ) (μY : Measure ℕ) (y : ySupport Δ m) :
    cdfGVec Δ m μY y = cdfY μY y.1 := by rfl

@[simp, grind =]
lemma empAtRiskVec_apply (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : xSupport Δ ω) :
    empAtRiskVec Δ ω obs x = empAtRisk obs x.1 := by rfl

@[simp, grind =]
lemma empHazardVec_apply (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : xSupport Δ ω) :
    empHazardVec Δ ω obs x = if x.1 = ω then 1 else empHazard obs x.1 := by rfl

@[simp, grind =]
lemma rawEmpHazardVec_apply (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : xSupport Δ ω) :
    rawEmpHazardVec Δ ω obs x = empHazard obs x.1 := by rfl

@[simp, grind =]
lemma empRevHazardVec_apply (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : ySupport Δ m) :
    empRevHazardVec Δ m obs y = if y.1 = Δ + 1 then 1 else empRevHazard obs y.1 := by rfl

@[simp, grind =]
lemma rawEmpRevHazardVec_apply (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : ySupport Δ m) :
    rawEmpRevHazardVec Δ m obs y = empRevHazard obs y.1 := by rfl

@[simp, grind =]
lemma empRevHazardTestVec_apply (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : yTestSupport Δ m) :
    empRevHazardTestVec Δ m obs y = empRevHazard obs y.1 := by rfl

@[simp, grind =]
lemma empSurvivalVec_apply (Δ ω : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (x : xSupport Δ ω) :
    empSurvivalVec Δ ω obs x = empSurvival Δ obs x.1 := by rfl

@[simp, grind =]
lemma empCdfGVec_apply (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) (y : ySupport Δ m) :
    empCdfGVec Δ m obs y = empCdfG Δ m obs y.1 := by rfl

/-! ### Asymptotic covariance and Jacobian matrices -/

/-- Asymptotic covariance matrix `\bm{\Sigma}_c` of `\sqrt{n}(\hat{\mathbf{C}}_n - \mathbf{C})`,
with `(x, y)` entry `c(x, y) - C(x) C(y)`. -/
noncomputable def atRiskCovMatrix (Δ ω : ℕ) (μX μY : Measure ℕ) :
    Matrix (xSupport Δ ω) (xSupport Δ ω) ℝ :=
  Matrix.of fun x y ↦ jointAtRiskProb μX μY x.1 y.1 - atRiskProb μX μY x.1 * atRiskProb μX μY y.1

/-- Asymptotic diagonal covariance matrix `\bm{\Sigma}_f` of
`\sqrt{n}(\hat{\bm{\Lambda}}_n - \bm{\Lambda})`. -/
noncomputable def hazardCovMatrix (Δ ω : ℕ) (μX μY : Measure ℕ) :
    Matrix (xSupport Δ ω) (xSupport Δ ω) ℝ :=
  Matrix.diagonal fun x ↦
    if x.1 = ω then 0
    else margXCondPmf μX μY x.1 * jointAtRiskProb μX μY x.1 (x.1 + 1) / (atRiskProb μX μY x.1) ^ 3

/-- Asymptotic diagonal covariance matrix `\bm{\Sigma}_g` of
`\sqrt{n}(\hat{\mathbf{B}}_n - \mathbf{B})`. -/
noncomputable def revHazardCovMatrix (Δ m : ℕ) (μX μY : Measure ℕ) :
    Matrix (ySupport Δ m) (ySupport Δ m) ℝ :=
  Matrix.diagonal fun y ↦
    if y.1 = Δ + 1 then 0
    else margYCondPmf μX μY y.1 * jointAtRiskProb μX μY (y.1 - 1) y.1 / (atRiskProb μX μY y.1) ^ 3

/-- Non-degenerate asymptotic diagonal covariance matrix `\bm{\Sigma}_g^*` of
`\sqrt{n}(\hat{\mathbf{B}}_n^* - \mathbf{B}^*)`. -/
noncomputable def revHazardTestCovMatrix (Δ m : ℕ) (μX μY : Measure ℕ) :
    Matrix (yTestSupport Δ m) (yTestSupport Δ m) ℝ :=
  Matrix.diagonal fun y ↦
    margYCondPmf μX μY y.1 * jointAtRiskProb μX μY (y.1 - 1) y.1 / (atRiskProb μX μY y.1) ^ 3

/-- Empirical plug-in diagonal covariance matrix `\bm{\Sigma}_{g,U}^*` under the discrete-uniform
null hypothesis on `yTestSupport Δ m`. -/
noncomputable def empUnifRevHazardTestCovMatrix (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    Matrix (yTestSupport Δ m) (yTestSupport Δ m) ℝ :=
  Matrix.diagonal fun y : yTestSupport Δ m ↦
    (((y.1 : ℝ) - (Δ : ℝ))⁻¹) ^ 2 * (1 - ((y.1 : ℝ) - (Δ : ℝ))⁻¹) / empGStar obs y.1

/-- Survival diagonal scaling matrix `\mathbf{R} = \mathrm{diag}(S(\Delta + 1), ..., S(\omega))`. -/
noncomputable def survDiagMatrix (Δ ω : ℕ) (μX : Measure ℕ) :
    Matrix (xSupport Δ ω) (xSupport Δ ω) ℝ :=
  Matrix.diagonal fun x ↦ survX μX x.1

/-- Lower-triangular log-survival Jacobian matrix `\mathbf{K}` on `xSupport Δ ω`, with entry
`-(1 - \lambda(k))⁻¹` for `k \le x` and `k < \omega` and `0` on the degenerate column `k = \omega`
(where `S(\omega) = 0` and `(\bm{\Sigma}_f)_{\omega, \omega} = 0`). -/
noncomputable def survLogJacobian (Δ ω : ℕ) (μX : Measure ℕ) :
    Matrix (xSupport Δ ω) (xSupport Δ ω) ℝ :=
  Matrix.of fun x k ↦ if k.1 ≤ x.1 ∧ k.1 < ω then -(1 - hazardRate μX k.1)⁻¹ else 0

/-- Asymptotic covariance matrix `\mathbf{R}\mathbf{K}\bm{\Sigma}_f[\mathbf{R}\mathbf{K}]^\top` of
`\sqrt{n}(\hat{\mathbf{S}}_n - \mathbf{S})`. -/
noncomputable def survCovMatrix (Δ ω : ℕ) (μX μY : Measure ℕ) :
    Matrix (xSupport Δ ω) (xSupport Δ ω) ℝ :=
  (survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX) * hazardCovMatrix Δ ω μX μY *
    (survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX).transpose

/-- Truncation cdf diagonal scaling matrix
`\mathbf{W} = \mathrm{diag}(G(\Delta + 1), ..., G(\Delta + m))`. -/
noncomputable def cdfGDiagMatrix (Δ m : ℕ) (μY : Measure ℕ) :
    Matrix (ySupport Δ m) (ySupport Δ m) ℝ :=
  Matrix.diagonal fun y ↦ cdfY μY y.1

/-- Strict upper-triangular log-cdf Jacobian matrix `\mathbf{M}` on `ySupport Δ m`, with entry
`-(1 - \beta(k))⁻¹` for `y < k` (where `k \in yTestSupport \Delta m`, so `1 - \beta(k) > 0`). -/
noncomputable def cdfGLogJacobian (Δ m : ℕ) (μY : Measure ℕ) :
    Matrix (ySupport Δ m) (ySupport Δ m) ℝ :=
  Matrix.of fun y k ↦ if y.1 < k.1 then -(1 - revHazardRate μY k.1)⁻¹ else 0

/-- Asymptotic covariance matrix `\mathbf{W}\mathbf{M}\bm{\Sigma}_g[\mathbf{W}\mathbf{M}]^\top` of
`\sqrt{n}(\hat{\mathbf{G}}_n - \mathbf{G})`. -/
noncomputable def cdfGCovMatrix (Δ m : ℕ) (μX μY : Measure ℕ) :
    Matrix (ySupport Δ m) (ySupport Δ m) ℝ :=
  (cdfGDiagMatrix Δ m μY * cdfGLogJacobian Δ m μY) * revHazardCovMatrix Δ m μX μY *
    (cdfGDiagMatrix Δ m μY * cdfGLogJacobian Δ m μY).transpose

lemma atRiskCovMatrix_def (Δ ω : ℕ) (μX μY : Measure ℕ) :
    atRiskCovMatrix Δ ω μX μY =
      Matrix.of fun x y ↦
        jointAtRiskProb μX μY x.1 y.1 - atRiskProb μX μY x.1 * atRiskProb μX μY y.1 := by rfl

lemma hazardCovMatrix_def (Δ ω : ℕ) (μX μY : Measure ℕ) :
    hazardCovMatrix Δ ω μX μY =
      Matrix.diagonal fun x ↦
        if x.1 = ω then 0
        else
          margXCondPmf μX μY x.1 * jointAtRiskProb μX μY x.1 (x.1 + 1) /
            (atRiskProb μX μY x.1) ^ 3 := by rfl

lemma revHazardCovMatrix_def (Δ m : ℕ) (μX μY : Measure ℕ) :
    revHazardCovMatrix Δ m μX μY =
      Matrix.diagonal fun y ↦
        if y.1 = Δ + 1 then 0
        else
          margYCondPmf μX μY y.1 * jointAtRiskProb μX μY (y.1 - 1) y.1 /
            (atRiskProb μX μY y.1) ^ 3 := by rfl

lemma revHazardTestCovMatrix_def (Δ m : ℕ) (μX μY : Measure ℕ) :
    revHazardTestCovMatrix Δ m μX μY =
      Matrix.diagonal fun y ↦
        margYCondPmf μX μY y.1 * jointAtRiskProb μX μY (y.1 - 1) y.1 /
          (atRiskProb μX μY y.1) ^ 3 := by rfl

lemma empUnifRevHazardTestCovMatrix_def (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    empUnifRevHazardTestCovMatrix Δ m obs =
      Matrix.diagonal fun y : yTestSupport Δ m ↦
        (((y.1 : ℝ) - (Δ : ℝ))⁻¹) ^ 2 * (1 - ((y.1 : ℝ) - (Δ : ℝ))⁻¹) / empGStar obs y.1 := by rfl

lemma survDiagMatrix_def (Δ ω : ℕ) (μX : Measure ℕ) :
    survDiagMatrix Δ ω μX = Matrix.diagonal fun x ↦ survX μX x.1 := by rfl

lemma survLogJacobian_def (Δ ω : ℕ) (μX : Measure ℕ) :
    survLogJacobian Δ ω μX =
      Matrix.of fun x k ↦ if k.1 ≤ x.1 ∧ k.1 < ω then -(1 - hazardRate μX k.1)⁻¹ else 0 := by rfl

lemma survCovMatrix_def (Δ ω : ℕ) (μX μY : Measure ℕ) :
    survCovMatrix Δ ω μX μY =
      (survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX) * hazardCovMatrix Δ ω μX μY *
        (survDiagMatrix Δ ω μX * survLogJacobian Δ ω μX).transpose := by rfl

lemma cdfGDiagMatrix_def (Δ m : ℕ) (μY : Measure ℕ) :
    cdfGDiagMatrix Δ m μY = Matrix.diagonal fun y ↦ cdfY μY y.1 := by rfl

lemma cdfGLogJacobian_def (Δ m : ℕ) (μY : Measure ℕ) :
    cdfGLogJacobian Δ m μY =
      Matrix.of fun y k ↦ if y.1 < k.1 then -(1 - revHazardRate μY k.1)⁻¹ else 0 := by rfl

lemma cdfGCovMatrix_def (Δ m : ℕ) (μX μY : Measure ℕ) :
    cdfGCovMatrix Δ m μX μY =
      (cdfGDiagMatrix Δ m μY * cdfGLogJacobian Δ m μY) * revHazardCovMatrix Δ m μX μY *
        (cdfGDiagMatrix Δ m μY * cdfGLogJacobian Δ m μY).transpose := by rfl

@[simp, grind =]
lemma atRiskCovMatrix_apply (Δ ω : ℕ) (μX μY : Measure ℕ) (x y : xSupport Δ ω) :
    atRiskCovMatrix Δ ω μX μY x y =
      jointAtRiskProb μX μY x.1 y.1 - atRiskProb μX μY x.1 * atRiskProb μX μY y.1 := by rfl

@[simp]
lemma hazardCovMatrix_apply (Δ ω : ℕ) (μX μY : Measure ℕ) (x y : xSupport Δ ω) :
    hazardCovMatrix Δ ω μX μY x y =
      if x = y then
        (if x.1 = ω then 0
        else
          margXCondPmf μX μY x.1 * jointAtRiskProb μX μY x.1 (x.1 + 1) /
            (atRiskProb μX μY x.1) ^ 3)
      else 0 := by
  simp [hazardCovMatrix, Matrix.diagonal]

@[simp]
lemma revHazardCovMatrix_apply (Δ m : ℕ) (μX μY : Measure ℕ) (x y : ySupport Δ m) :
    revHazardCovMatrix Δ m μX μY x y =
      if x = y then
        (if x.1 = Δ + 1 then 0
        else
          margYCondPmf μX μY x.1 * jointAtRiskProb μX μY (x.1 - 1) x.1 /
            (atRiskProb μX μY x.1) ^ 3)
      else 0 := by
  simp [revHazardCovMatrix, Matrix.diagonal]

@[simp]
lemma revHazardTestCovMatrix_apply (Δ m : ℕ) (μX μY : Measure ℕ) (x y : yTestSupport Δ m) :
    revHazardTestCovMatrix Δ m μX μY x y =
      if x = y then
        margYCondPmf μX μY x.1 * jointAtRiskProb μX μY (x.1 - 1) x.1 /
          (atRiskProb μX μY x.1) ^ 3
      else 0 := by
  simp [revHazardTestCovMatrix, Matrix.diagonal]

@[simp]
lemma empUnifRevHazardTestCovMatrix_apply (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ)
    (x y : yTestSupport Δ m) :
    empUnifRevHazardTestCovMatrix Δ m obs x y =
      if x = y then
        (((x.1 : ℝ) - (Δ : ℝ))⁻¹) ^ 2 * (1 - ((x.1 : ℝ) - (Δ : ℝ))⁻¹) / empGStar obs x.1
      else 0 := by
  simp [empUnifRevHazardTestCovMatrix, Matrix.diagonal]

@[simp]
lemma survDiagMatrix_apply (Δ ω : ℕ) (μX : Measure ℕ) (x k : xSupport Δ ω) :
    survDiagMatrix Δ ω μX x k = if x = k then survX μX x.1 else 0 := by
  simp [survDiagMatrix, Matrix.diagonal]

@[simp, grind =]
lemma survLogJacobian_apply (Δ ω : ℕ) (μX : Measure ℕ) (x k : xSupport Δ ω) :
    survLogJacobian Δ ω μX x k =
      if k.1 ≤ x.1 ∧ k.1 < ω then -(1 - hazardRate μX k.1)⁻¹ else 0 := by rfl

@[simp]
lemma cdfGDiagMatrix_apply (Δ m : ℕ) (μY : Measure ℕ) (y k : ySupport Δ m) :
    cdfGDiagMatrix Δ m μY y k = if y = k then cdfY μY y.1 else 0 := by
  simp [cdfGDiagMatrix, Matrix.diagonal]

@[simp, grind =]
lemma cdfGLogJacobian_apply (Δ m : ℕ) (μY : Measure ℕ) (y k : ySupport Δ m) :
    cdfGLogJacobian Δ m μY y k = if y.1 < k.1 then -(1 - revHazardRate μY k.1)⁻¹ else 0 := by rfl

/-! ### Goodness-of-fit chi-squared test statistics -/

/-- Goodness-of-fit test statistic
`\mathbb{Q}_G = [\sqrt{n}(\hat{\mathbf{B}}_n^* - \mathbf{B}^*)]^\top [\bm{\Sigma}_g^*]^{-1}
[\sqrt{n}(\hat{\mathbf{B}}_n^* - \mathbf{B}^*)]` for a known truncation distribution `μY`. -/
noncomputable def truncTestStat (Δ m : ℕ) (μX μY : Measure ℕ) {n : ℕ}
    (obs : Fin n → ℕ × ℕ) : ℝ :=
  let diff := √(n : ℝ) • (empRevHazardTestVec Δ m obs - revHazardTestVec Δ m μY)
  diff.ofLp ⬝ᵥ (revHazardTestCovMatrix Δ m μX μY)⁻¹.mulVec diff.ofLp

/-- Plug-in goodness-of-fit test statistic
`\mathbb{Q}_U = [\sqrt{n}(\hat{\mathbf{B}}_n^* - \mathbf{B}_U^*)]^\top [\bm{\Sigma}_{g,U}^*]^{-1}
[\sqrt{n}(\hat{\mathbf{B}}_n^* - \mathbf{B}_U^*)]` for discrete-uniform `G`. -/
noncomputable def unifTruncTestStat (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) : ℝ :=
  let diff := √(n : ℝ) • (empRevHazardTestVec Δ m obs - unifRevHazardTestVec Δ m)
  diff.ofLp ⬝ᵥ (empUnifRevHazardTestCovMatrix Δ m obs)⁻¹.mulVec diff.ofLp

lemma truncTestStat_def (Δ m : ℕ) (μX μY : Measure ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    truncTestStat Δ m μX μY obs =
      (√(n : ℝ) • (empRevHazardTestVec Δ m obs - revHazardTestVec Δ m μY)).ofLp ⬝ᵥ
        (revHazardTestCovMatrix Δ m μX μY)⁻¹.mulVec
          (√(n : ℝ) • (empRevHazardTestVec Δ m obs - revHazardTestVec Δ m μY)).ofLp := by rfl

lemma unifTruncTestStat_def (Δ m : ℕ) {n : ℕ} (obs : Fin n → ℕ × ℕ) :
    unifTruncTestStat Δ m obs =
      (√(n : ℝ) • (empRevHazardTestVec Δ m obs - unifRevHazardTestVec Δ m)).ofLp ⬝ᵥ
        (empUnifRevHazardTestCovMatrix Δ m obs)⁻¹.mulVec
          (√(n : ℝ) • (empRevHazardTestVec Δ m obs - unifRevHazardTestVec Δ m)).ofLp := by rfl

/-! ### Almost-everywhere measurability of sequence estimators -/

section AEMeasurability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : ℕ → Ω → ℕ × ℕ}

private lemma aemeasurable_toLp_of_coord {ι : Type*} [Finite ι] {f : Ω → ι → ℝ}
    (hf : ∀ i, AEMeasurable (fun ω ↦ f ω i) P) :
    AEMeasurable (fun ω ↦ WithLp.toLp 2 (f ω)) P :=
  (WithLp.measurable_toLp 2 (ι → ℝ)).comp_aemeasurable (AEMeasurable.of_eval hf)

private lemma aemeasurable_sampleAvg (hS : ∀ i, AEMeasurable (S i) P) (n : ℕ)
    (g : ℕ × ℕ → ℝ) :
    AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (S i.1 ω)) P := by
  refine AEMeasurable.const_mul ?_ _
  refine Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
  exact Measurable.of_discrete.comp_aemeasurable (hS i.1)

/-- Almost-everywhere measurability of `\omega \mapsto \hat{f}_{*,n}(x)`. -/
lemma aemeasurable_empFStar (hS : ∀ i, AEMeasurable (S i) P) (n x : ℕ) :
    AEMeasurable (fun ω ↦ empFStar (samplePrefix S n ω) x) P :=
  aemeasurable_sampleAvg hS n fun p ↦ if p.1 = x then (1 : ℝ) else 0

/-- Almost-everywhere measurability of `\omega \mapsto \hat{g}_{*,n}(y)`. -/
lemma aemeasurable_empGStar (hS : ∀ i, AEMeasurable (S i) P) (n y : ℕ) :
    AEMeasurable (fun ω ↦ empGStar (samplePrefix S n ω) y) P :=
  aemeasurable_sampleAvg hS n fun p ↦ if p.2 = y then (1 : ℝ) else 0

/-- Almost-everywhere measurability of `\omega \mapsto \hat{C}_n(x)`. -/
lemma aemeasurable_empAtRisk (hS : ∀ i, AEMeasurable (S i) P) (n x : ℕ) :
    AEMeasurable (fun ω ↦ empAtRisk (samplePrefix S n ω) x) P :=
  aemeasurable_sampleAvg hS n fun p ↦ if p.2 ≤ x ∧ x ≤ p.1 then (1 : ℝ) else 0

/-- Almost-everywhere measurability of `\omega \mapsto \hat{\lambda}_n(x)`. -/
lemma aemeasurable_empHazard (hS : ∀ i, AEMeasurable (S i) P) (n x : ℕ) :
    AEMeasurable (fun ω ↦ empHazard (samplePrefix S n ω) x) P :=
  (aemeasurable_empFStar hS n x).div (aemeasurable_empAtRisk hS n x)

/-- Almost-everywhere measurability of `\omega \mapsto \hat{\beta}_n(y)`. -/
lemma aemeasurable_empRevHazard (hS : ∀ i, AEMeasurable (S i) P) (n y : ℕ) :
    AEMeasurable (fun ω ↦ empRevHazard (samplePrefix S n ω) y) P :=
  (aemeasurable_empGStar hS n y).div (aemeasurable_empAtRisk hS n y)

/-- Almost-everywhere measurability of `\omega \mapsto \hat{S}_n(x)`. -/
lemma aemeasurable_empSurvival (hS : ∀ i, AEMeasurable (S i) P) (Δ n x : ℕ) :
    AEMeasurable (fun ω ↦ empSurvival Δ (samplePrefix S n ω) x) P :=
  Finset.aemeasurable_fun_prod (Finset.Icc (Δ + 1) x) fun k _ ↦
    aemeasurable_const.sub (aemeasurable_empHazard hS n k)

/-- Almost-everywhere measurability of `\omega \mapsto \hat{G}_n(y)`. -/
lemma aemeasurable_empCdfG (hS : ∀ i, AEMeasurable (S i) P) (Δ m n y : ℕ) :
    AEMeasurable (fun ω ↦ empCdfG Δ m (samplePrefix S n ω) y) P :=
  Finset.aemeasurable_fun_prod (Finset.Ioc y (Δ + m)) fun k _ ↦
    aemeasurable_const.sub (aemeasurable_empRevHazard hS n k)

/-- Almost-everywhere measurability of the empirical at-risk vector `\hat{\mathbf{C}}_n`. -/
lemma aemeasurable_empAtRiskVec (hS : ∀ i, AEMeasurable (S i) P) (Δ ω n : ℕ) :
    AEMeasurable (fun s ↦ empAtRiskVec Δ ω (samplePrefix S n s)) P :=
  aemeasurable_toLp_of_coord fun x ↦ aemeasurable_empAtRisk hS n x.1

/-- Almost-everywhere measurability of the empirical hazard vector `\hat{\bm{\Lambda}}_n`. -/
lemma aemeasurable_empHazardVec (hS : ∀ i, AEMeasurable (S i) P) (Δ ω n : ℕ) :
    AEMeasurable (fun s ↦ empHazardVec Δ ω (samplePrefix S n s)) P :=
  aemeasurable_toLp_of_coord fun x ↦ by
    by_cases hx : x.1 = ω
    · simp [hx, aemeasurable_const]
    · simp only [hx, ↓reduceIte]
      exact aemeasurable_empHazard hS n x.1

/-- Almost-everywhere measurability of the unmodified empirical hazard vector. -/
lemma aemeasurable_rawEmpHazardVec (hS : ∀ i, AEMeasurable (S i) P) (Δ ω n : ℕ) :
    AEMeasurable (fun s ↦ rawEmpHazardVec Δ ω (samplePrefix S n s)) P :=
  aemeasurable_toLp_of_coord fun x ↦ aemeasurable_empHazard hS n x.1

/-- Almost-everywhere measurability of the empirical reverse hazard vector `\hat{\mathbf{B}}_n`. -/
lemma aemeasurable_empRevHazardVec (hS : ∀ i, AEMeasurable (S i) P) (Δ m n : ℕ) :
    AEMeasurable (fun s ↦ empRevHazardVec Δ m (samplePrefix S n s)) P :=
  aemeasurable_toLp_of_coord fun y ↦ by
    by_cases hy : y.1 = Δ + 1
    · simp [hy, aemeasurable_const]
    · simp only [hy, ↓reduceIte]
      exact aemeasurable_empRevHazard hS n y.1

/-- Almost-everywhere measurability of the unmodified empirical reverse hazard vector. -/
lemma aemeasurable_rawEmpRevHazardVec (hS : ∀ i, AEMeasurable (S i) P) (Δ m n : ℕ) :
    AEMeasurable (fun s ↦ rawEmpRevHazardVec Δ m (samplePrefix S n s)) P :=
  aemeasurable_toLp_of_coord fun y ↦ aemeasurable_empRevHazard hS n y.1

/-- Almost-everywhere measurability of the test reverse hazard vector `\hat{\mathbf{B}}_n^*`. -/
lemma aemeasurable_empRevHazardTestVec (hS : ∀ i, AEMeasurable (S i) P) (Δ m n : ℕ) :
    AEMeasurable (fun s ↦ empRevHazardTestVec Δ m (samplePrefix S n s)) P :=
  aemeasurable_toLp_of_coord fun y ↦ aemeasurable_empRevHazard hS n y.1

/-- Almost-everywhere measurability of the empirical survival vector `\hat{\mathbf{S}}_n`. -/
lemma aemeasurable_empSurvivalVec (hS : ∀ i, AEMeasurable (S i) P) (Δ ω n : ℕ) :
    AEMeasurable (fun s ↦ empSurvivalVec Δ ω (samplePrefix S n s)) P :=
  aemeasurable_toLp_of_coord fun x ↦ aemeasurable_empSurvival hS Δ n x.1

/-- Almost-everywhere measurability of the empirical truncation cdf vector `\hat{\mathbf{G}}_n`. -/
lemma aemeasurable_empCdfGVec (hS : ∀ i, AEMeasurable (S i) P) (Δ m n : ℕ) :
    AEMeasurable (fun s ↦ empCdfGVec Δ m (samplePrefix S n s)) P :=
  aemeasurable_toLp_of_coord fun y ↦ aemeasurable_empCdfG hS Δ m n y.1

/-- Almost-everywhere measurability of the plug-in uniform covariance matrix
`\bm{\Sigma}_{g,U}^*`. -/
lemma aemeasurable_empUnifRevHazardTestCovMatrix (hS : ∀ i, AEMeasurable (S i) P) (Δ m n : ℕ) :
    AEMeasurable (fun s ↦ empUnifRevHazardTestCovMatrix Δ m (samplePrefix S n s)) P := by
  refine AEMeasurable.of_eval fun x ↦ AEMeasurable.of_eval fun y ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    simp only [empUnifRevHazardTestCovMatrix_apply, ↓reduceIte]
    exact aemeasurable_const.div (aemeasurable_empGStar hS n x.1)
  · simp [empUnifRevHazardTestCovMatrix_apply, hxy, aemeasurable_const]

/-- Almost-everywhere measurability of the goodness-of-fit test statistic `\mathbb{Q}_G`. -/
lemma aemeasurable_truncTestStat (hS : ∀ i, AEMeasurable (S i) P) (Δ m n : ℕ)
    (μX μY : Measure ℕ) :
    AEMeasurable (fun s ↦ truncTestStat Δ m μX μY (samplePrefix S n s)) P := by
  have hdiff : AEMeasurable
      (fun s ↦ √(n : ℝ) •
        (empRevHazardTestVec Δ m (samplePrefix S n s) - revHazardTestVec Δ m μY)) P :=
    (measurable_const_smul (√(n : ℝ))).comp_aemeasurable
      ((aemeasurable_empRevHazardTestVec hS Δ m n).sub_const _)
  have hquad : Continuous
      (fun v : EuclideanSpace ℝ (yTestSupport Δ m) ↦
        v.ofLp ⬝ᵥ (revHazardTestCovMatrix Δ m μX μY)⁻¹.mulVec v.ofLp) := by
    fun_prop
  exact hquad.measurable.comp_aemeasurable hdiff

/-- Almost-everywhere measurability of the uniform goodness-of-fit test statistic
`\mathbb{Q}_U`. -/
lemma aemeasurable_unifTruncTestStat (hS : ∀ i, AEMeasurable (S i) P) (Δ m n : ℕ) :
    AEMeasurable (fun s ↦ unifTruncTestStat Δ m (samplePrefix S n s)) P := by
  have hdiff : AEMeasurable
      (fun s ↦ √(n : ℝ) •
        (empRevHazardTestVec Δ m (samplePrefix S n s) - unifRevHazardTestVec Δ m)) P :=
    (measurable_const_smul (√(n : ℝ))).comp_aemeasurable
      ((aemeasurable_empRevHazardTestVec hS Δ m n).sub_const _)
  have hinv : AEMeasurable
      (fun s ↦ (empUnifRevHazardTestCovMatrix Δ m (samplePrefix S n s))⁻¹) P := by
    refine AEMeasurable.of_eval fun x ↦ AEMeasurable.of_eval fun y ↦ ?_
    have hM := aemeasurable_empUnifRevHazardTestCovMatrix hS Δ m n
    have hdet : AEMeasurable
        (fun s ↦ (empUnifRevHazardTestCovMatrix Δ m (samplePrefix S n s)).det) P :=
      (Continuous.matrix_det continuous_id).measurable.comp_aemeasurable hM
    have hadj : AEMeasurable
        (fun s ↦ (empUnifRevHazardTestCovMatrix Δ m (samplePrefix S n s)).adjugate x y) P :=
      ((Continuous.matrix_adjugate continuous_id).matrix_elem x y).measurable.comp_aemeasurable hM
    have heq : (fun s ↦ (empUnifRevHazardTestCovMatrix Δ m (samplePrefix S n s))⁻¹ x y) =
        fun s ↦ ((empUnifRevHazardTestCovMatrix Δ m (samplePrefix S n s)).det)⁻¹ *
          (empUnifRevHazardTestCovMatrix Δ m (samplePrefix S n s)).adjugate x y := by
      ext s
      simp [Matrix.inv_def]
    rw [heq]
    exact hdet.inv.mul hadj
  have hquad : Continuous
      (fun p : EuclideanSpace ℝ (yTestSupport Δ m) ×
          Matrix (yTestSupport Δ m) (yTestSupport Δ m) ℝ ↦
        p.1.ofLp ⬝ᵥ p.2.mulVec p.1.ofLp) := by
    fun_prop
  exact hquad.measurable.comp_aemeasurable (hdiff.prodMk hinv)

end AEMeasurability

end Papers.arxiv_2108_04854
