module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwu Guo, Andrea Manzoni, Maurice Amendt,
   Paolo Conti, Jan S. Hesthaven, "Multi-fidelity regression using artificial neural networks:
   efficient approximation of parameter-dependent output quantities", arXiv:2102.13403,
   https://arxiv.org/abs/2102.13403, DOI: https://doi.org/10.1016/j.cma.2021.114378. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import Papers.arxiv_2102_13403.MultiFidelityNetworks

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multi-Fidelity Regression Benchmarks, Cross-Validation, and Goodness-of-Fit Metrics

Formalization of Section 4 (`Numerical results (I): benchmark test cases`, Eq. (14) and
Sections 4.1–4.4) and Appendix A of Mengwu Guo, Andrea Manzoni, Maurice Amendt, Paolo Conti, and
Jan S. Hesthaven, *Multi-fidelity regression using artificial neural networks: efficient
approximation of parameter-dependent output quantities* (`arXiv:2102.13403v1`).

## Main declarations

* `MultiFidelityBenchmarks.r2Score`: cross-benchmark $R^2$ score (Eq. (14)) bridging
  `Statistics.varianceAccountedFor` and `NeuralNetwork.sampleMse`, with upper bound $\le 1$, exact
  attainment at $1$, sample-mean vanishing, and nonzero affine equivariance.
* `MultiFidelityBenchmarks.foldValidationMse`, `MultiFidelityBenchmarks.kFoldCrossValMse`,
  `MultiFidelityBenchmarks.loocvMse`: $k$-fold cross-validation and LOOCV mean squared errors,
  singleton-partition equivalence, and exact partition identity against `NeuralNetwork.sampleMse`.
* `MultiFidelityBenchmarks.tpeScoreRatio`: Tree-Structured Parzen Estimator (TPE) expected
  improvement surrogate ratio and strict monotonicity in the density ratio `l / g`.
* `MultiFidelityBenchmarks.bench1HF`, `MultiFidelityBenchmarks.bench1LF`,
  `MultiFidelityBenchmarks.equispacedGrid`: Benchmark Case 1 linear-correlation test functions,
  affine inversion, smoothness, 3-step `affineCorrLinChain` exactness (`sampleMse = 0`, `r2Score =
  1`), and nested AR(1)-cokriging exactness.
* `MultiFidelityBenchmarks.bench2LF`, `MultiFidelityBenchmarks.bench2HF`: Benchmark Case 2
  discontinuous piecewise-linear functions, exact jump amplitudes ($3$ vs $10$) at $x = 0.5$,
  impossibility for continuous or `Real.tanh` neural networks, and global non-affine separation.
* `MultiFidelityBenchmarks.bench3LF`, `MultiFidelityBenchmarks.bench3HF`,
  `MultiFidelityBenchmarks.bench3QuadCorrelationChain`: Benchmark Case 3 nonlinear-correlation
  functions, double-frequency identity, linear envelope bounds, non-affine and non-LF-only
  separations, and constructive exact 2-hidden-layer quadratic-activation realization.
* `MultiFidelityBenchmarks.bench4HF`, `MultiFidelityBenchmarks.bench4LF`,
  `MultiFidelityBenchmarks.bench4Opt`: Benchmark Case 4 (20-D) functions, global minimizer
  classification in $[-3, 3]^{20}$, exact inversion, non-affine separation, cokriging sample size
  $35000$, and Appendix A $\alpha$-weighting consistency.

## Source correspondence

From `main.tex` (`arXiv:2102.13403v1`):

* Section 4 intro & Eq. (14): `r2Score`, `r2Score_eq_one_sub_mse_div_var`,
  `r2Score_eq_one_sub_sampleMse_div_totalVariance`, `r2Score_eq_one_sub_sampleMse_div_meanMse`,
  `r2Score_le_one`, `r2Score_eq_one_iff`, `r2Score_const_sampleMean_eq_zero`, `r2Score_affine`,
  `foldValidationMse`, `kFoldCrossValMse`, `loocvMse`, `kFoldCrossValMse_singleton_eq_loocvMse`,
  `kFoldCrossValMse_eq_sampleMse_of_partition`, `tpeScoreRatio`, `tpeScoreRatio_lt_iff`,
  `isMaxOn_tpeScoreRatio_iff`.
* Section 4.1 (`\label{1dcase}`, Benchmark case 1): `bench1HF`, `bench1LF`, `bench1LF_eq`,
  `bench1HF_eq_affine`, `contDiff_bench1HF`, `contDiff_bench1LF`, `bench1_threeStepLinEval_exact`,
  `bench1_sampleMse_threeStepLinEval_eq_zero`, `bench1_r2Score_threeStepLinEval_eq_one`,
  `equispacedGrid`, `equispacedGrid_mem_Icc`, `strictMono_equispacedGrid`,
  `bench1_arOneCokrigingMean_noiseless_eq`, `bench1_arOneCokrigingMean_noiseless_interp`,
  `exists_bench1_nested_five_thirtyTwo_arOneCokriging`.
* Section 4.2 (Benchmark case 2): `bench2LF`, `bench2HF`, `bench2LF_tendsto_nhdsLT`,
  `bench2LF_tendsto_nhdsGT`, `bench2HF_tendsto_nhdsLT`, `bench2HF_tendsto_nhdsGT`,
  `bench2_jump_amplitudes`, `not_continuousAt_bench2LF`, `not_continuousAt_bench2HF`,
  `bench2HF_ne_of_continuousAt`, `bench2HF_ne_threeStepEval_tanh`, `bench2_not_global_affine_corr`.
* Section 4.3 (Benchmark case 3): `bench3LF`, `bench3HF`, `bench3HF_eq_double_freq`,
  `bench3LF_periodic`, `bench3HF_mem_Icc_envelope`, `bench3HF_eq_zero_iff`,
  `bench3HF_envelope_strictAntiOn`, `bench3_not_affine_corr`, `bench3_not_lf_only`,
  `bench3QuadCorrelationChain`, `hasPosDims_bench3QuadCorrelationChain`,
  `realize_bench3QuadCorrelationChain`, `realize_bench3QuadCorrelationChain_exact`,
  `twoStepEval_bench3QuadCorrelationChain`.
* Section 4.4 (Benchmark case 4): `bench4HF`, `bench4LF`, `bench4HF_nonneg`, `bench4OptSeq`,
  `bench4Opt`, `bench4Opt_mem_domain`, `bench4HF_bench4Opt_eq_zero`, `isMinOn_bench4HF_bench4Opt`,
  `bench4HF_eq_zero_iff`, `bench4HF_eq_inversion`, `bench4_not_affine_corr`,
  `bench4_cokriging_sample_size`.
* Appendix A (`\label{summary}`): `allInOneLoss_lf_dominates_of_lt`,
  `appendixA_alpha_consistency`.

## Formalization notes

* In Appendix A (`\label{summary}`), the first bullet states that in all test cases the
  hyperparameter optimization procedure chooses $\alpha < 0.1$, whereas Table A.1 reports
  $\alpha = 9.74 \times 10^{-1} \ge 0.1$ for `GPmimic` on Benchmark Case 3 (where `GPmimic`
  achieves $R^2 = 0.128$ under nonlinear correlation).
-/

@[expose] public section

namespace Papers.arxiv_2102_13403

open _root_.NeuralNetwork _root_.ProbabilityTheory

namespace MultiFidelityBenchmarks

open Filter Topology
open scoped Topology

/-! ### Section 4: Cross-Benchmark $R^2$ Score, Cross-Validation, and TPE Acquisition -/

section R2Score

/-- Cross-benchmark $R^2$ score (coefficient of determination) evaluating predictions `fReg`
against high-fidelity reference values `yHF` on a finite test input family `xTest`. -/
noncomputable def r2Score {ι X : Type*} [Fintype ι] (xTest : ι → X) (yHF fReg : X → ℝ) : ℝ :=
  Statistics.varianceAccountedFor (fun i ↦ fReg (xTest i)) (fun i ↦ yHF (xTest i))

lemma r2Score_def {ι X : Type*} [Fintype ι] (xTest : ι → X) (yHF fReg : X → ℝ) :
    r2Score xTest yHF fReg =
      Statistics.varianceAccountedFor (fun i ↦ fReg (xTest i)) (fun i ↦ yHF (xTest i)) := rfl

/-- Exact Eq. (14) formula for `r2Score`. -/
theorem r2Score_eq_one_sub_mse_div_var {ι X : Type*} [Fintype ι] (xTest : ι → X)
    (yHF fReg : X → ℝ) :
    r2Score xTest yHF fReg =
      1 - (∑ i : ι, (yHF (xTest i) - fReg (xTest i)) ^ 2) /
        (∑ i : ι, (yHF (xTest i) - Statistics.sampleMean (yHF ∘ xTest)) ^ 2) := by
  rw [r2Score_def, Statistics.varianceAccountedFor_def, Statistics.residualSumSquares_symm,
    Statistics.residualSumSquares_def, Statistics.totalSumSquares_def]
  rfl

/-- Bridge expressing `r2Score` via `NeuralNetwork.sampleMse` and total sample variance. -/
theorem r2Score_eq_one_sub_sampleMse_div_totalVariance {ι X : Type*} [Fintype ι]
    (xTest : ι → X) (yHF fReg : X → ℝ) :
    r2Score xTest yHF fReg =
      1 - NeuralNetwork.sampleMse xTest (yHF ∘ xTest) fReg /
        (Statistics.totalSumSquares (yHF ∘ xTest) / (Fintype.card ι : ℝ)) := by
  by_cases hcard : (Fintype.card ι : ℝ) = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hcard)
    simp [r2Score_def, Statistics.varianceAccountedFor_def, Statistics.totalSumSquares_def,
      NeuralNetwork.sampleMse_def]
  · rw [r2Score_def, Statistics.varianceAccountedFor_def, Statistics.residualSumSquares_symm,
      Statistics.residualSumSquares_def, NeuralNetwork.sampleMse_def]
    change 1 - (∑ i : ι, (yHF (xTest i) - fReg (xTest i)) ^ 2) /
        Statistics.totalSumSquares (yHF ∘ xTest) =
      1 - ((∑ i : ι, (yHF (xTest i) - fReg (xTest i)) ^ 2) / (Fintype.card ι : ℝ)) /
        (Statistics.totalSumSquares (yHF ∘ xTest) / (Fintype.card ι : ℝ))
    field_simp [hcard]

/-- Bridge expressing `r2Score` as $1 - \mathrm{MSE}(f_{\mathrm{reg}}) / \mathrm{MSE}(\bar{y})$. -/
theorem r2Score_eq_one_sub_sampleMse_div_meanMse {ι X : Type*} [Fintype ι]
    (xTest : ι → X) (yHF fReg : X → ℝ) :
    r2Score xTest yHF fReg =
      1 - NeuralNetwork.sampleMse xTest (yHF ∘ xTest) fReg /
        NeuralNetwork.sampleMse xTest (yHF ∘ xTest)
          (fun _ ↦ Statistics.sampleMean (yHF ∘ xTest)) := by
  rw [r2Score_eq_one_sub_sampleMse_div_totalVariance, Statistics.totalSumSquares_def,
    NeuralNetwork.sampleMse_def]
  rfl

/-- `r2Score` is always bounded above by $1$. -/
theorem r2Score_le_one {ι X : Type*} [Fintype ι] (xTest : ι → X) (yHF fReg : X → ℝ) :
    r2Score xTest yHF fReg ≤ 1 :=
  Statistics.varianceAccountedFor_le_one _ _

/-- On any nonconstant test target, `r2Score = 1` iff `fReg` matches `yHF` on every test point. -/
theorem r2Score_eq_one_iff {ι X : Type*} [Fintype ι] {xTest : ι → X} {yHF : X → ℝ}
    (htss : 0 < Statistics.totalSumSquares (yHF ∘ xTest)) (fReg : X → ℝ) :
    r2Score xTest yHF fReg = 1 ↔ ∀ i : ι, fReg (xTest i) = yHF (xTest i) := by
  have htss' : 0 < Statistics.totalSumSquares (fun i ↦ yHF (xTest i)) := htss
  rw [r2Score_def, Statistics.varianceAccountedFor_eq_one_iff htss', funext_iff]

/-- On any nonconstant test target, predicting the constant sample mean yields `r2Score = 0`. -/
theorem r2Score_const_sampleMean_eq_zero {ι X : Type*} [Fintype ι] {xTest : ι → X}
    {yHF : X → ℝ} (htss : 0 < Statistics.totalSumSquares (yHF ∘ xTest)) :
    r2Score xTest yHF (fun _ ↦ Statistics.sampleMean (yHF ∘ xTest)) = 0 :=
  Statistics.varianceAccountedFor_const_sampleMean htss

/-- Affine equivariance of `r2Score` under $y \mapsto a y + b$ for $a \ne 0$. -/
theorem r2Score_affine {ι X : Type*} [Fintype ι] (xTest : ι → X) (yHF fReg : X → ℝ)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    r2Score xTest (fun x ↦ a * yHF x + b) (fun x ↦ a * fReg x + b) = r2Score xTest yHF fReg := by
  rw [r2Score_def, Statistics.varianceAccountedFor_add_const]
  exact Statistics.varianceAccountedFor_smul ha (fun i ↦ fReg (xTest i)) (fun i ↦ yHF (xTest i))

end R2Score

section CrossValidation

/-- Validation mean squared error over a single fold `foldIndices : Finset ι`. -/
noncomputable def foldValidationMse {ι X : Type*} (foldIndices : Finset ι) (x : ι → X)
    (y : ι → ℝ) (fVal : X → ℝ) : ℝ :=
  (∑ i ∈ foldIndices, (y i - fVal (x i)) ^ 2) / (foldIndices.card : ℝ)

lemma foldValidationMse_def {ι X : Type*} (foldIndices : Finset ι) (x : ι → X)
    (y : ι → ℝ) (fVal : X → ℝ) :
    foldValidationMse foldIndices x y fVal =
      (∑ i ∈ foldIndices, (y i - fVal (x i)) ^ 2) / (foldIndices.card : ℝ) := rfl

/-- Nonnegativity of `foldValidationMse`. -/
theorem foldValidationMse_nonneg {ι X : Type*} (foldIndices : Finset ι) (x : ι → X)
    (y : ι → ℝ) (fVal : X → ℝ) : 0 ≤ foldValidationMse foldIndices x y fVal :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty fold, `foldValidationMse` vanishes iff `fVal` interpolates `y` on the fold. -/
theorem foldValidationMse_eq_zero_iff {ι X : Type*} {foldIndices : Finset ι}
    (hnon : foldIndices.Nonempty) (x : ι → X) (y : ι → ℝ) (fVal : X → ℝ) :
    foldValidationMse foldIndices x y fVal = 0 ↔ ∀ i ∈ foldIndices, fVal (x i) = y i := by
  have hcard : (foldIndices.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hnon).ne'
  rw [foldValidationMse_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i hi ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp (h i hi))).symm,
    fun h i hi ↦ by simp [h i hi]⟩

/-- Evaluating `foldValidationMse` on `Finset.univ` equals `NeuralNetwork.sampleMse`. -/
theorem foldValidationMse_univ_eq_sampleMse {ι X : Type*} [Fintype ι] (x : ι → X) (y : ι → ℝ)
    (fVal : X → ℝ) :
    foldValidationMse Finset.univ x y fVal = NeuralNetwork.sampleMse x y fVal := by
  rw [foldValidationMse_def, NeuralNetwork.sampleMse_def, Finset.card_univ]

/-- $K$-fold cross-validation MSE across `folds : Fin K → Finset ι` and predictors `fFold`. -/
noncomputable def kFoldCrossValMse {K : ℕ} {ι X : Type*} (folds : Fin K → Finset ι) (x : ι → X)
    (y : ι → ℝ) (fFold : Fin K → X → ℝ) : ℝ :=
  (∑ k : Fin K, foldValidationMse (folds k) x y (fFold k)) / (K : ℝ)

lemma kFoldCrossValMse_def {K : ℕ} {ι X : Type*} (folds : Fin K → Finset ι) (x : ι → X)
    (y : ι → ℝ) (fFold : Fin K → X → ℝ) :
    kFoldCrossValMse folds x y fFold =
      (∑ k : Fin K, foldValidationMse (folds k) x y (fFold k)) / (K : ℝ) := rfl

/-- Nonnegativity of `kFoldCrossValMse`. -/
theorem kFoldCrossValMse_nonneg {K : ℕ} {ι X : Type*} (folds : Fin K → Finset ι) (x : ι → X)
    (y : ι → ℝ) (fFold : Fin K → X → ℝ) : 0 ≤ kFoldCrossValMse folds x y fFold :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ foldValidationMse_nonneg (folds k) x y (fFold k))
    (Nat.cast_nonneg _)

/-- For `0 < K` and nonempty folds, `kFoldCrossValMse` vanishes iff every fold predictor
interpolates `y` on its validation fold. -/
theorem kFoldCrossValMse_eq_zero_iff {K : ℕ} {ι X : Type*} (hK : 0 < K)
    {folds : Fin K → Finset ι} (hfolds : ∀ k : Fin K, (folds k).Nonempty)
    (x : ι → X) (y : ι → ℝ) (fFold : Fin K → X → ℝ) :
    kFoldCrossValMse folds x y fFold = 0 ↔ ∀ k : Fin K, ∀ i ∈ folds k, fFold k (x i) = y i := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [kFoldCrossValMse_def, div_eq_zero_iff, or_iff_left hKne,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ foldValidationMse_nonneg (folds k) x y (fFold k)]
  exact ⟨fun h k i hi ↦ (foldValidationMse_eq_zero_iff (hfolds k) x y (fFold k)).mp
      (h k (Finset.mem_univ k)) i hi,
    fun h k _ ↦ (foldValidationMse_eq_zero_iff (hfolds k) x y (fFold k)).mpr (h k)⟩

/-- Leave-one-out cross-validation (LOOCV) mean squared error across `i : ι`. -/
noncomputable def loocvMse {ι X : Type*} [Fintype ι] (x : ι → X) (y : ι → ℝ)
    (fLeave : ι → X → ℝ) : ℝ :=
  (∑ i : ι, (y i - fLeave i (x i)) ^ 2) / (Fintype.card ι : ℝ)

lemma loocvMse_def {ι X : Type*} [Fintype ι] (x : ι → X) (y : ι → ℝ) (fLeave : ι → X → ℝ) :
    loocvMse x y fLeave = (∑ i : ι, (y i - fLeave i (x i)) ^ 2) / (Fintype.card ι : ℝ) := rfl

/-- Nonnegativity of `loocvMse`. -/
theorem loocvMse_nonneg {ι X : Type*} [Fintype ι] (x : ι → X) (y : ι → ℝ)
    (fLeave : ι → X → ℝ) : 0 ≤ loocvMse x y fLeave :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty finite dataset, `loocvMse` vanishes iff every held-out model matches its
left-out observation. -/
theorem loocvMse_eq_zero_iff {ι X : Type*} [Fintype ι] [Nonempty ι] (x : ι → X) (y : ι → ℝ)
    (fLeave : ι → X → ℝ) : loocvMse x y fLeave = 0 ↔ ∀ i : ι, fLeave i (x i) = y i := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [loocvMse_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))).symm,
    fun h i _ ↦ by simp [h i]⟩

/-- Equivalence of `kFoldCrossValMse` on singleton folds `{e k}` and `loocvMse`. -/
theorem kFoldCrossValMse_singleton_eq_loocvMse {K : ℕ} {ι X : Type*} [Fintype ι]
    (e : Fin K ≃ ι) (x : ι → X) (y : ι → ℝ) (fLeave : ι → X → ℝ) :
    kFoldCrossValMse (fun k ↦ {e k}) x y (fun k ↦ fLeave (e k)) = loocvMse x y fLeave := by
  rw [kFoldCrossValMse_def, loocvMse_def]
  have hfold : ∀ k : Fin K, foldValidationMse ({e k}) x y (fLeave (e k)) =
      (y (e k) - fLeave (e k) (x (e k))) ^ 2 := fun k ↦ by
    rw [foldValidationMse_def, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
  simp_rw [hfold]
  rw [e.sum_comp fun i ↦ (y i - fLeave i (x i)) ^ 2, Fintype.card_congr e.symm, Fintype.card_fin]

/-- Exact in-sample vs. cross-validation identity: for any fixed predictor `fFixed` and any
partition of `Finset.univ` into `K` disjoint folds of equal size `m`, `kFoldCrossValMse` equals
`NeuralNetwork.sampleMse x y fFixed`. -/
theorem kFoldCrossValMse_eq_sampleMse_of_partition {K m : ℕ} {ι X : Type*} [Fintype ι]
    [DecidableEq ι] (folds : Fin K → Finset ι)
    (hDisj : Pairwise (fun k₁ k₂ ↦ Disjoint (folds k₁) (folds k₂)))
    (hCover : Finset.univ.biUnion folds = Finset.univ)
    (hCard : ∀ k : Fin K, (folds k).card = m)
    (x : ι → X) (y : ι → ℝ) (fFixed : X → ℝ) :
    kFoldCrossValMse folds x y (fun _ ↦ fFixed) = NeuralNetwork.sampleMse x y fFixed := by
  have hcard_univ : Fintype.card ι = K * m := by
    rw [← Finset.card_univ, ← hCover, Finset.card_biUnion (fun _ _ _ _ hne ↦ hDisj hne)]
    simp [hCard]
  by_cases hKm : (K * m : ℕ) = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hcard_univ.trans hKm)
    rcases Nat.mul_eq_zero.mp hKm with rfl | rfl
    · simp [kFoldCrossValMse_def, NeuralNetwork.sampleMse_def]
    · have hfe : ∀ k : Fin K, folds k = ∅ := fun k ↦ Finset.card_eq_zero.mp (hCard k)
      simp [kFoldCrossValMse_def, foldValidationMse_def, hfe, NeuralNetwork.sampleMse_def]
  · have hsum : (∑ k : Fin K, ∑ i ∈ folds k, (y i - fFixed (x i)) ^ 2) =
        ∑ i : ι, (y i - fFixed (x i)) ^ 2 := by
      rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ hDisj hne), hCover]
    rw [kFoldCrossValMse_def, NeuralNetwork.sampleMse_def, hcard_univ]
    simp_rw [foldValidationMse_def, hCard]
    rw [← Finset.sum_div, hsum, div_div, Nat.cast_mul, mul_comm (m : ℝ) (K : ℝ)]

end CrossValidation

section TPEAcquisition

/-- Tree-Structured Parzen Estimator (TPE) expected-improvement surrogate ratio
$(\gamma + (1 - \gamma) (g / l))^{-1}$ of Bergstra et al. (2011). -/
noncomputable def tpeScoreRatio (γ lVal gVal : ℝ) : ℝ :=
  (γ + (1 - γ) * (gVal / lVal))⁻¹

lemma tpeScoreRatio_def (γ lVal gVal : ℝ) :
    tpeScoreRatio γ lVal gVal = (γ + (1 - γ) * (gVal / lVal))⁻¹ := rfl

/-- Strict positivity of `tpeScoreRatio` for `γ ∈ (0, 1)`, `0 < lVal`, and `0 < gVal`. -/
theorem tpeScoreRatio_pos {γ lVal gVal : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hl : 0 < lVal) (hg : 0 < gVal) : 0 < tpeScoreRatio γ lVal gVal := by
  have hγ0 : 0 < γ := hγ.1
  have hsub : 0 < 1 - γ := sub_pos.mpr hγ.2
  rw [tpeScoreRatio_def]
  positivity

/-- Strict monotonicity of `tpeScoreRatio` in `l / g` for `γ ∈ (0, 1)`. -/
theorem tpeScoreRatio_lt_iff {γ l₁ g₁ l₂ g₂ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hl₁ : 0 < l₁) (hg₁ : 0 < g₁) (hl₂ : 0 < l₂) (hg₂ : 0 < g₂) :
    tpeScoreRatio γ l₁ g₁ < tpeScoreRatio γ l₂ g₂ ↔ l₁ / g₁ < l₂ / g₂ := by
  have hsub : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hd₁ : 0 < γ + (1 - γ) * (g₁ / l₁) := add_pos hγ.1 (mul_pos hsub (div_pos hg₁ hl₁))
  have hd₂ : 0 < γ + (1 - γ) * (g₂ / l₂) := add_pos hγ.1 (mul_pos hsub (div_pos hg₂ hl₂))
  rw [tpeScoreRatio_def, tpeScoreRatio_def, inv_lt_inv₀ hd₁ hd₂, add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ hsub, show g₂ / l₂ = (l₂ / g₂)⁻¹ from (inv_div l₂ g₂).symm,
    show g₁ / l₁ = (l₁ / g₁)⁻¹ from (inv_div l₁ g₁).symm,
    inv_lt_inv₀ (div_pos hl₂ hg₂) (div_pos hl₁ hg₁)]

/-- Maximizing `tpeScoreRatio γ (l x) (g x)` on `S` is equivalent to maximizing `l x / g x`. -/
theorem isMaxOn_tpeScoreRatio_iff {X : Type*} {S : Set X} {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {l g : X → ℝ} (hl : ∀ x ∈ S, 0 < l x) (hg : ∀ x ∈ S, 0 < g x)
    {xStar : X} (hx : xStar ∈ S) :
    IsMaxOn (fun x ↦ tpeScoreRatio γ (l x) (g x)) S xStar ↔
      IsMaxOn (fun x ↦ l x / g x) S xStar := by
  have hle : ∀ x ∈ S, tpeScoreRatio γ (l x) (g x) ≤ tpeScoreRatio γ (l xStar) (g xStar) ↔
      l x / g x ≤ l xStar / g xStar := fun x hxS ↦ by
    rw [← not_lt, ← not_lt, tpeScoreRatio_lt_iff hγ (hl xStar hx) (hg xStar hx) (hl x hxS)
      (hg x hxS)]
  exact ⟨fun hm x hxS ↦ (hle x hxS).mp (hm hxS), fun hm x hxS ↦ (hle x hxS).mpr (hm hxS)⟩

end TPEAcquisition

/-! ### Section 4.1: Benchmark Case 1 — Linear Correlation -/

section Benchmark1

/-- High-fidelity test function for Benchmark Case 1: $f_{\mathrm{HF}}(x) = (6x - 2)^2 \sin(12x
- 4)$. -/
noncomputable def bench1HF (x : ℝ) : ℝ :=
  (6 * x - 2) ^ 2 * Real.sin (12 * x - 4)

lemma bench1HF_def (x : ℝ) : bench1HF x = (6 * x - 2) ^ 2 * Real.sin (12 * x - 4) := rfl

/-- Low-fidelity test function for Benchmark Case 1: $f_{\mathrm{LF}}(x) = 0.5 f_{\mathrm{HF}}(x)
+ 10 (x - 0.5) + 5$. -/
noncomputable def bench1LF (x : ℝ) : ℝ :=
  0.5 * bench1HF x + 10 * (x - 0.5) + 5

lemma bench1LF_def (x : ℝ) : bench1LF x = 0.5 * bench1HF x + 10 * (x - 0.5) + 5 := rfl

/-- Simplified linear correlation identity $f_{\mathrm{LF}}(x) = 0.5 f_{\mathrm{HF}}(x) + 10x$. -/
theorem bench1LF_eq (x : ℝ) : bench1LF x = 0.5 * bench1HF x + 10 * x := by
  rw [bench1LF_def]; ring

/-- Exact affine inversion $f_{\mathrm{HF}}(x) = 2 f_{\mathrm{LF}}(x) - 20x$ for all $x$. -/
theorem bench1HF_eq_affine (x : ℝ) : bench1HF x = 2 * bench1LF x - 20 * x := by
  rw [bench1LF_eq]; ring

/-- Smoothness (`ContDiff ℝ ⊤`) of `bench1HF`. -/
theorem contDiff_bench1HF : ContDiff ℝ ⊤ bench1HF := by
  have heq : bench1HF = fun x : ℝ ↦ (6 * x - 2) ^ 2 * Real.sin (12 * x - 4) := rfl
  rw [heq]
  exact (((contDiff_const.mul contDiff_id).sub contDiff_const).pow 2).mul
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Smoothness (`ContDiff ℝ ⊤`) of `bench1LF`. -/
theorem contDiff_bench1LF : ContDiff ℝ ⊤ bench1LF := by
  have heq : bench1LF = fun x : ℝ ↦ 0.5 * bench1HF x + 10 * (x - 0.5) + 5 := rfl
  rw [heq]
  exact ((contDiff_const.mul contDiff_bench1HF).add
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).add contDiff_const

/-- Point values of `bench1HF` and `bench1LF` at $x = 1/3$, $x = 0.5$, and $x = 1$. -/
theorem bench1_point_values :
    bench1HF (1 / 3) = 0 ∧ bench1LF (1 / 3) = 10 / 3 ∧
      bench1HF 0.5 = Real.sin 2 ∧ bench1HF 1 = 16 * Real.sin 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [bench1HF_def, bench1LF_def] <;> norm_num

/-- Exact 3-step linear correlation recovery on Benchmark Case 1. -/
theorem bench1_threeStepLinEval_exact {nnLF : NeuralNetwork.ANNChain 1 1} {ϕ : ℝ → ℝ} (x : ℝ)
    (hLF : nnLF.realize ϕ ![x] 0 = bench1LF x) :
    NeuralNetwork.threeStepLinEval nnLF
      (NeuralNetwork.affineCorrLinChain (fun _ : Fin 1 ↦ (-20 : ℝ)) 2 0) ϕ ![x] =
      bench1HF x := by
  refine NeuralNetwork.threeStepLinEval_affineCorrLinChain_eq
    (fHF := fun v : Fin 1 → ℝ ↦ bench1HF (v 0))
    (fLF := fun v : Fin 1 → ℝ ↦ bench1LF (v 0)) ?_ hLF
  simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
  linarith [bench1HF_eq_affine x]

/-- Exact zero `sampleMse` on any test grid for the 3-step affine correlation chain on Benchmark
Case 1 when `nnLF` reproduces `bench1LF`. -/
theorem bench1_sampleMse_threeStepLinEval_eq_zero {ι : Type*} [Fintype ι]
    (xTest : ι → Fin 1 → ℝ) {nnLF : NeuralNetwork.ANNChain 1 1} {ϕ : ℝ → ℝ}
    (hLF : ∀ i : ι, nnLF.realize ϕ (xTest i) 0 = bench1LF (xTest i 0)) :
    NeuralNetwork.sampleMse xTest (fun i ↦ bench1HF (xTest i 0))
      (NeuralNetwork.threeStepLinEval nnLF
        (NeuralNetwork.affineCorrLinChain (fun _ : Fin 1 ↦ (-20 : ℝ)) 2 0) ϕ) = 0 := by
  refine NeuralNetwork.sampleMse_threeStepLinEval_affineCorrLinChain_eq_zero xTest
    (fun i ↦ bench1HF (xTest i 0)) (fun v ↦ bench1LF (v 0)) (fun _ : Fin 1 ↦ (-20 : ℝ)) 2 0
    (fun i ↦ by simp only [dotProduct, Fin.sum_univ_one]; linarith [bench1HF_eq_affine (xTest i 0)])
    hLF

/-- Exact $R^2 = 1$ on any nonconstant test grid for the 3-step affine correlation chain on
Benchmark Case 1 when `nnLF` reproduces `bench1LF`. -/
theorem bench1_r2Score_threeStepLinEval_eq_one {ι : Type*} [Fintype ι]
    {xTest : ι → Fin 1 → ℝ}
    (htss : 0 < Statistics.totalSumSquares (fun i ↦ bench1HF (xTest i 0)))
    {nnLF : NeuralNetwork.ANNChain 1 1} {ϕ : ℝ → ℝ}
    (hLF : ∀ i : ι, nnLF.realize ϕ (xTest i) 0 = bench1LF (xTest i 0)) :
    r2Score xTest (fun v ↦ bench1HF (v 0))
      (NeuralNetwork.threeStepLinEval nnLF
        (NeuralNetwork.affineCorrLinChain (fun _ : Fin 1 ↦ (-20 : ℝ)) 2 0) ϕ) = 1 := by
  refine (r2Score_eq_one_iff htss _).mpr fun i ↦ ?_
  have hvec : xTest i = ![xTest i 0] := by ext j; fin_cases j; rfl
  rw [hvec]
  exact bench1_threeStepLinEval_exact (xTest i 0) (by simpa [← hvec] using hLF i)

/-- Nonconstant test-grid witness for Benchmark Case 1 on $\{1/3, 0.5\}$. -/
theorem bench1_totalSumSquares_pos_two_point :
    0 < Statistics.totalSumSquares
      (fun i : Fin 2 ↦ bench1HF ((![![(1 / 3 : ℝ)], ![(0.5 : ℝ)]] : Fin 2 → Fin 1 → ℝ) i 0)) := by
  refine Statistics.totalSumSquares_pos_of_ne (s := 0) (t := 1) ?_
  change bench1HF (1 / 3) ≠ bench1HF 0.5
  rw [bench1_point_values.1, bench1_point_values.2.2.1]
  exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (lt_trans (by norm_num) Real.pi_gt_three)).ne

/-- Equispaced $N$-point grid $x_i = i / (N - 1)$ on $[0, 1]$ for $i \in \mathrm{Fin}\,N$. -/
noncomputable def equispacedGrid (N : ℕ) (i : Fin N) : ℝ :=
  (i : ℝ) / ((N - 1 : ℕ) : ℝ)

lemma equispacedGrid_def (N : ℕ) (i : Fin N) :
    equispacedGrid N i = (i : ℝ) / ((N - 1 : ℕ) : ℝ) := rfl

/-- Every point of `equispacedGrid N` lies in $[0, 1]$ when $2 \le N$. -/
theorem equispacedGrid_mem_Icc {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    equispacedGrid N i ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨div_nonneg (Nat.cast_nonneg i.1) hden.le,
    (div_le_one hden).mpr (by exact_mod_cast Nat.le_pred_of_lt i.2)⟩

/-- Endpoints of `equispacedGrid N`: $0$ at index $0$ and $1$ at index $N - 1$ for $2 \le N$. -/
theorem equispacedGrid_endpoints {N : ℕ} (hN : 2 ≤ N) :
    equispacedGrid N ⟨0, by omega⟩ = 0 ∧ equispacedGrid N ⟨N - 1, by omega⟩ = 1 := by
  have hden : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨by simp [equispacedGrid_def], by simp [equispacedGrid_def, div_self hden]⟩

/-- Strict monotonicity (hence injectivity) of `equispacedGrid N` for $2 \le N$. -/
theorem strictMono_equispacedGrid {N : ℕ} (hN : 2 ≤ N) : StrictMono (equispacedGrid N) := by
  intro i j hij
  rw [equispacedGrid_def, equispacedGrid_def]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr (by omega))

/-- Exact AR(1)-cokriging decomposition on Benchmark Case 1: for any nested design `XH = XL ∘ ι`,
the noiseless AR(1)-cokriging mean with $\rho = 2$ splits into $2 \hat{f}_{\mathrm{LF}}(s)$ plus
the GP interpolant of the linear discrepancy $x \mapsto -20 x$. -/
theorem bench1_arOneCokrigingMean_noiseless_eq {nH nL : Type*} [Fintype nH] [Fintype nL]
    [DecidableEq nH] [DecidableEq nL] {κ₁ κ₂ : ℝ → ℝ → ℝ}
    (hκ₁ : ProbabilityTheory.IsCovarianceKernel κ₁)
    (hκ₂ : ProbabilityTheory.IsCovarianceKernel κ₂)
    {XH : nH → ℝ} {XL : nL → ℝ} (ι : nH → nL) (hXH : XH = XL ∘ ι)
    (hG₁ : (ProbabilityTheory.kernelGramMatrix κ₁ XL).PosDef)
    (hG₂ : (ProbabilityTheory.kernelGramMatrix κ₂ XH).PosDef) (s : ℝ) :
    ProbabilityTheory.arOneCokrigingMean 2 κ₁ κ₂ XH XL (bench1HF ∘ XH) (bench1LF ∘ XL) 0 s =
      2 * ProbabilityTheory.gprPosteriorMean κ₁ XL (bench1LF ∘ XL) 0 s +
        ProbabilityTheory.gprPosteriorMean κ₂ XH (fun i ↦ -20 * XH i) 0 s := by
  rw [ProbabilityTheory.arOneCokrigingMean_noiseless_exact 2 hκ₁ hκ₂ ι hXH hG₁ hG₂
    (bench1HF ∘ XH) (bench1LF ∘ XL) s]
  congr 2; ext i
  have hxi : XL (ι i) = XH i := (congrFun hXH i).symm
  simp only [Function.comp_apply, hxi]
  linarith [bench1HF_eq_affine (XH i)]

/-- Noiseless AR(1)-cokriging with $\rho = 2$ on any nested Benchmark Case 1 design recovers
`bench1HF (XH i)` identically at every high-fidelity sample location `XH i`. -/
theorem bench1_arOneCokrigingMean_noiseless_interp {nH nL : Type*} [Fintype nH] [Fintype nL]
    [DecidableEq nH] [DecidableEq nL] {κ₁ κ₂ : ℝ → ℝ → ℝ}
    (hκ₁ : ProbabilityTheory.IsCovarianceKernel κ₁)
    (hκ₂ : ProbabilityTheory.IsCovarianceKernel κ₂)
    {XH : nH → ℝ} {XL : nL → ℝ} (ι : nH → nL) (hXH : XH = XL ∘ ι)
    (hG₁ : (ProbabilityTheory.kernelGramMatrix κ₁ XL).PosDef)
    (hG₂ : (ProbabilityTheory.kernelGramMatrix κ₂ XH).PosDef) (i : nH) :
    ProbabilityTheory.arOneCokrigingMean 2 κ₁ κ₂ XH XL (bench1HF ∘ XH) (bench1LF ∘ XL) 0
      (XH i) = bench1HF (XH i) := by
  rw [bench1_arOneCokrigingMean_noiseless_eq hκ₁ hκ₂ ι hXH hG₁ hG₂ (XH i)]
  have hL : ProbabilityTheory.gprPosteriorMean κ₁ XL (bench1LF ∘ XL) 0 (XH i) =
      bench1LF (XH i) := by
    rw [congrFun hXH i]
    exact ProbabilityTheory.gprPosteriorMean_noiseless_eq hκ₁ hG₁ (bench1LF ∘ XL) (ι i)
  have hδ : ProbabilityTheory.gprPosteriorMean κ₂ XH (fun j ↦ -20 * XH j) 0 (XH i) =
      -20 * XH i :=
    ProbabilityTheory.gprPosteriorMean_noiseless_eq hκ₂ hG₂ (fun j ↦ -20 * XH j) i
  rw [hL, hδ]
  linarith [bench1HF_eq_affine (XH i)]

private lemma posDef_kroneckerGram {m : Type*} {X : m → ℝ} (hX : Function.Injective X) :
    (ProbabilityTheory.kernelGramMatrix (fun x y : ℝ ↦ if x = y then 1 else 0) X).PosDef := by
  classical
  have heq : ProbabilityTheory.kernelGramMatrix (fun x y : ℝ ↦ if x = y then 1 else 0) X =
      (1 : Matrix m m ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [ProbabilityTheory.kernelGramMatrix_apply]
    · simp [ProbabilityTheory.kernelGramMatrix_apply, hX.ne hij, hij]
  exact heq ▸ Matrix.PosDef.one

/-- Concrete 5-point HF design nested inside the 32-point equispaced LF grid on $[0, 1]$,
verifying exact AR(1)-cokriging recovery of `bench1HF` at all 5 HF points. -/
theorem exists_bench1_nested_five_thirtyTwo_arOneCokriging :
    ∃ (κ₁ κ₂ : ℝ → ℝ → ℝ) (ι : Fin 5 → Fin 32),
      ProbabilityTheory.IsCovarianceKernel κ₁ ∧ ProbabilityTheory.IsCovarianceKernel κ₂ ∧
      Function.Injective ι ∧
      (∀ i : Fin 5, equispacedGrid 32 (ι i) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 5,
        ProbabilityTheory.arOneCokrigingMean 2 κ₁ κ₂
          (equispacedGrid 32 ∘ ι) (equispacedGrid 32)
          (bench1HF ∘ (equispacedGrid 32 ∘ ι)) (bench1LF ∘ equispacedGrid 32) 0
          (equispacedGrid 32 (ι i)) = bench1HF (equispacedGrid 32 (ι i))) := by
  let κ : ℝ → ℝ → ℝ := fun x y ↦ if x = y then 1 else 0
  have hκ : ProbabilityTheory.IsCovarianceKernel κ := fun I ↦ by
    have heq : (Matrix.of fun i j : I ↦ κ i.1 j.1) = (1 : Matrix I I ℝ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [κ]
      · simp [κ, hij]
    exact heq ▸ Matrix.PosDef.one.posSemidef
  let XL : Fin 32 → ℝ := equispacedGrid 32
  let ι : Fin 5 → Fin 32 := fun i ↦ ⟨7 * i.1, by omega⟩
  have hι : Function.Injective ι := fun i j hij ↦ Fin.ext <| by
    have hv := congrArg Fin.val hij; dsimp [ι] at hv; omega
  have hXL_inj : Function.Injective XL := (strictMono_equispacedGrid (N := 32) (by omega)).injective
  exact ⟨κ, κ, ι, hκ, hκ, hι, fun i ↦ equispacedGrid_mem_Icc (by omega) (ι i),
    fun i ↦ bench1_arOneCokrigingMean_noiseless_interp hκ hκ ι rfl
      (posDef_kroneckerGram hXL_inj) (posDef_kroneckerGram (hXL_inj.comp hι)) i⟩

end Benchmark1

/-! ### Section 4.2: Benchmark Case 2 — Discontinuous Piecewise-Linear Correlation -/

section Benchmark2

/-- Low-fidelity discontinuous test function for Benchmark Case 2 with jump at $x = 0.5$. -/
noncomputable def bench2LF (x : ℝ) : ℝ :=
  if x < 0.5 then
    0.5 * (6 * x - 2) ^ 2 * Real.sin (12 * x - 4) + 10 * (x - 0.5) - 5
  else
    3 + 0.5 * (6 * x - 2) ^ 2 * Real.sin (12 * x - 4) + 10 * (x - 0.5) - 5

lemma bench2LF_def (x : ℝ) :
    bench2LF x =
      if x < 0.5 then
        0.5 * (6 * x - 2) ^ 2 * Real.sin (12 * x - 4) + 10 * (x - 0.5) - 5
      else
        3 + 0.5 * (6 * x - 2) ^ 2 * Real.sin (12 * x - 4) + 10 * (x - 0.5) - 5 := rfl

/-- High-fidelity discontinuous test function for Benchmark Case 2. -/
noncomputable def bench2HF (x : ℝ) : ℝ :=
  if x < 0.5 then 2 * bench2LF x - 20 * (x - 1) else 4 + 2 * bench2LF x - 20 * (x - 1)

lemma bench2HF_def (x : ℝ) :
    bench2HF x =
      if x < 0.5 then 2 * bench2LF x - 20 * (x - 1) else 4 + 2 * bench2LF x - 20 * (x - 1) := rfl

/-- Piecewise branch identities for `bench2LF` and `bench2HF` on $[0, 0.5)$ and $(0.5, 1]$. -/
theorem bench2_branches :
    (∀ x ∈ Set.Ico (0 : ℝ) 0.5, bench2LF x = 0.5 * bench1HF x + 10 * (x - 0.5) - 5 ∧
      bench2HF x = 2 * bench2LF x - 20 * (x - 1)) ∧
    (∀ x ∈ Set.Ioc (0.5 : ℝ) 1, bench2LF x = 3 + 0.5 * bench1HF x + 10 * (x - 0.5) - 5 ∧
      bench2HF x = 4 + 2 * bench2LF x - 20 * (x - 1)) := by
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
  · simp only [bench2LF_def, bench1HF_def, hx.2, ↓reduceIte]; ring
  · simp only [bench2HF_def, hx.2, ↓reduceIte]
  · simp only [bench2LF_def, bench1HF_def, not_lt.mpr hx.1.le, ↓reduceIte]; ring
  · simp only [bench2HF_def, not_lt.mpr hx.1.le, ↓reduceIte]

/-- Closed form of `bench2HF` for $x < 0.5$: `bench2HF x = bench1HF x`. -/
theorem bench2HF_eq_bench1HF_of_lt {x : ℝ} (hx : x < 0.5) : bench2HF x = bench1HF x := by
  simp only [bench2HF_def, bench2LF_def, bench1HF_def, hx, ↓reduceIte]; ring

/-- Closed form of `bench2HF` for $0.5 \le x$: `bench2HF x = bench1HF x + 10`. -/
theorem bench2HF_eq_bench1HF_add_of_ge {x : ℝ} (hx : 0.5 ≤ x) :
    bench2HF x = bench1HF x + 10 := by
  simp only [bench2HF_def, bench2LF_def, bench1HF_def, not_lt.mpr hx, ↓reduceIte]; ring

private lemma bench2_branch_tendsto {f g : ℝ → ℝ} {a L : ℝ} (s : Set ℝ) (hg : Continuous g)
    (hval : g a = L) (heq : ∀ x ∈ s, f x = g x) : Tendsto f (𝓝[s] a) (𝓝 L) :=
  (hval ▸ hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (heq x hx).symm)

/-- Exact left-hand limit of `bench2LF` as $x \to 0.5^-$: $0.5 \sin 2 - 5$. -/
theorem bench2LF_tendsto_nhdsLT :
    Tendsto bench2LF (𝓝[<] (0.5 : ℝ)) (𝓝 (0.5 * Real.sin 2 - 5)) := by
  refine bench2_branch_tendsto (g := fun x ↦ 0.5 * bench1HF x + 10 * (x - 0.5) - 5)
    (Set.Iio 0.5) ?_ ?_ fun x hx ↦ ?_
  · exact ((continuous_const.mul contDiff_bench1HF.continuous).add
      (continuous_const.mul (continuous_id.sub continuous_const))).sub continuous_const
  · rw [bench1_point_values.2.2.1]; ring
  · simp only [bench2LF_def, bench1HF_def, Set.mem_Iio.mp hx, ↓reduceIte]; ring

/-- Exact right-hand limit of `bench2LF` as $x \to 0.5^+$: $0.5 \sin 2 - 2$. -/
theorem bench2LF_tendsto_nhdsGT :
    Tendsto bench2LF (𝓝[>] (0.5 : ℝ)) (𝓝 (0.5 * Real.sin 2 - 2)) := by
  refine bench2_branch_tendsto (g := fun x ↦ 3 + 0.5 * bench1HF x + 10 * (x - 0.5) - 5)
    (Set.Ioi 0.5) ?_ ?_ fun x hx ↦ ?_
  · exact ((continuous_const.add (continuous_const.mul contDiff_bench1HF.continuous)).add
      (continuous_const.mul (continuous_id.sub continuous_const))).sub continuous_const
  · rw [bench1_point_values.2.2.1]; ring
  · simp only [bench2LF_def, bench1HF_def, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hx)), ↓reduceIte]
    ring

/-- Exact left-hand limit of `bench2HF` as $x \to 0.5^-$: $\sin 2$. -/
theorem bench2HF_tendsto_nhdsLT :
    Tendsto bench2HF (𝓝[<] (0.5 : ℝ)) (𝓝 (Real.sin 2)) :=
  bench2_branch_tendsto (Set.Iio 0.5) contDiff_bench1HF.continuous bench1_point_values.2.2.1
    fun _ hx ↦ bench2HF_eq_bench1HF_of_lt hx

/-- Exact right-hand limit of `bench2HF` as $x \to 0.5^+$: $\sin 2 + 10$. -/
theorem bench2HF_tendsto_nhdsGT :
    Tendsto bench2HF (𝓝[>] (0.5 : ℝ)) (𝓝 (Real.sin 2 + 10)) :=
  bench2_branch_tendsto (Set.Ioi 0.5) (contDiff_bench1HF.continuous.add continuous_const)
    (by change bench1HF 0.5 + 10 = Real.sin 2 + 10; rw [bench1_point_values.2.2.1])
    fun _ hx ↦ bench2HF_eq_bench1HF_add_of_ge (le_of_lt hx)

/-- Distinct jump amplitudes at $x = 0.5$: `bench2LF` jumps by $3$, `bench2HF` jumps by
$10 = 4 + 2 \cdot 3$, and $3 \ne 10$. -/
theorem bench2_jump_amplitudes :
    let lMinus := 0.5 * Real.sin 2 - 5
    let lPlus := 0.5 * Real.sin 2 - 2
    let hMinus := Real.sin 2
    let hPlus := Real.sin 2 + 10
    Tendsto bench2LF (𝓝[<] (0.5 : ℝ)) (𝓝 lMinus) ∧
    Tendsto bench2LF (𝓝[>] (0.5 : ℝ)) (𝓝 lPlus) ∧
    Tendsto bench2HF (𝓝[<] (0.5 : ℝ)) (𝓝 hMinus) ∧
    Tendsto bench2HF (𝓝[>] (0.5 : ℝ)) (𝓝 hPlus) ∧
    lPlus - lMinus = 3 ∧ hMinus = 2 * lMinus + 10 ∧
    hPlus = 4 + 2 * lPlus + 10 ∧ hPlus - hMinus = 10 ∧ (3 : ℝ) ≠ 10 :=
  ⟨bench2LF_tendsto_nhdsLT, bench2LF_tendsto_nhdsGT, bench2HF_tendsto_nhdsLT,
    bench2HF_tendsto_nhdsGT, by ring, by ring, by ring, by ring, by norm_num⟩

/-- `bench2LF` is discontinuous at $x = 0.5$. -/
theorem not_continuousAt_bench2LF : ¬ ContinuousAt bench2LF 0.5 := by
  intro hc
  have heq := tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0.5)))
    bench2LF_tendsto_nhdsLT
  have hval : bench2LF 0.5 = 0.5 * Real.sin 2 - 2 := by
    simp only [bench2LF_def, lt_irrefl (0.5 : ℝ), ↓reduceIte]
    norm_num
    ring
  linarith

/-- `bench2HF` is discontinuous at $x = 0.5$. -/
theorem not_continuousAt_bench2HF : ¬ ContinuousAt bench2HF 0.5 := by
  intro hc
  have heq := tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0.5)))
    bench2HF_tendsto_nhdsLT
  have hval : bench2HF 0.5 = Real.sin 2 + 10 := by
    rw [bench2HF_eq_bench1HF_add_of_ge le_rfl, bench1_point_values.2.2.1]
  linarith

/-- Any function $f : \mathbb{R} \to \mathbb{R}$ continuous at $x = 0.5$ differs from `bench2HF`
somewhere on $[0, 1]$. -/
theorem bench2HF_ne_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0.5) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f x ≠ bench2HF x := by
  by_contra h
  push Not at h
  exact not_continuousAt_bench2HF (hf.congr (Filter.eventually_of_mem
    (Icc_mem_nhds (by norm_num) (by norm_num)) h))

/-- No `Real.tanh`-activated 3-step neural network can match `bench2HF` on $[0, 1]$. -/
theorem bench2HF_ne_threeStepEval_tanh (nnLF : NeuralNetwork.ANNChain 1 1)
    (nnLin : NeuralNetwork.ANNChain 2 1) (nnHF : NeuralNetwork.ANNChain 3 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1,
      NeuralNetwork.threeStepEval nnLF nnLin nnHF Real.tanh ![x] ≠ bench2HF x := by
  have hpi : Continuous (fun x : ℝ ↦ (![x] : Fin 1 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i; exact continuous_id
  exact bench2HF_ne_of_continuousAt
    (((NeuralNetwork.contDiff_threeStepEval_tanh nnLF nnLin nnHF).continuous.comp hpi).continuousAt)

/-- Global non-affine-correlation separation on Benchmark Case 2: there exist no constants
$(\rho, c, b_0)$ satisfying $f_{\mathrm{HF}}(x) = \rho f_{\mathrm{LF}}(x) + c x + b_0$ across
$[0, 0.5) \cup (0.5, 1]$. -/
theorem bench2_not_global_affine_corr :
    ¬ ∃ ρ c b₀ : ℝ, ∀ x ∈ Set.Ico (0 : ℝ) 0.5 ∪ Set.Ioc (0.5 : ℝ) 1,
      bench2HF x = ρ * bench2LF x + c * x + b₀ := by
  rintro ⟨ρ, c, b₀, h⟩
  have hIco : ∀ x ∈ Set.Ico (0 : ℝ) 0.5,
      (1 - 0.5 * ρ) * bench1HF x = (10 * ρ + c) * x + (b₀ - 10 * ρ) := by
    intro x hx
    have hEq := h x (Or.inl hx)
    rw [bench2HF_eq_bench1HF_of_lt hx.2, (bench2_branches.1 x hx).1] at hEq
    linarith
  have hx1_eq : (10 * ρ + c) * (1 / 3 : ℝ) + (b₀ - 10 * ρ) = 0 := by
    have := hIco (1 / 3) ⟨by norm_num, by norm_num⟩
    rw [bench1_point_values.1, mul_zero] at this
    exact this.symm
  have hx2_val : bench1HF (1 / 3 - Real.pi / 12) = 0 := by
    rw [bench1HF_def, show 12 * (1 / 3 - Real.pi / 12) - 4 = -Real.pi by ring]
    simp
  have hx2_eq : (10 * ρ + c) * (1 / 3 - Real.pi / 12) + (b₀ - 10 * ρ) = 0 := by
    have := hIco (1 / 3 - Real.pi / 12) ⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_pos]⟩
    rw [hx2_val, mul_zero] at this
    exact this.symm
  have hc_eq : 10 * ρ + c = 0 :=
    (mul_eq_zero.mp (by linarith : (10 * ρ + c) * (Real.pi / 12) = 0)).resolve_right
      (div_ne_zero Real.pi_ne_zero (by norm_num))
  have hb0_eq : b₀ - 10 * ρ = 0 := by rw [hc_eq, zero_mul, zero_add] at hx1_eq; exact hx1_eq
  have hx3_val : bench1HF (1 / 3 + Real.pi / 24) = (Real.pi / 4) ^ 2 := by
    rw [bench1HF_def, show 6 * (1 / 3 + Real.pi / 24) - 2 = Real.pi / 4 by ring,
      show 12 * (1 / 3 + Real.pi / 24) - 4 = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hrho : (1 - 0.5 * ρ) * (Real.pi / 4) ^ 2 = 0 := by
    have := hIco (1 / 3 + Real.pi / 24) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_four]⟩
    rw [hx3_val, hc_eq, hb0_eq] at this
    linarith
  have hrho_val : ρ = 2 := by
    have h1 : 1 - 0.5 * ρ = 0 :=
      (mul_eq_zero.mp hrho).resolve_right
        (pow_ne_zero 2 (div_ne_zero Real.pi_ne_zero (by norm_num)))
    linarith
  have hc_val : c = -20 := by linarith
  have hb_val : b₀ = 20 := by linarith
  have h1_eq := h 1 (Or.inr ⟨by norm_num, le_rfl⟩)
  rw [(bench2_branches.2 1 ⟨by norm_num, le_rfl⟩).2, hrho_val, hc_val, hb_val] at h1_eq
  linarith

end Benchmark2

/-! ### Section 4.3: Benchmark Case 3 — Nonlinear Correlation -/

section Benchmark3

/-- Low-fidelity test function for Benchmark Case 3: $f_{\mathrm{LF}}(x) = \sin(8 \pi x)$. -/
noncomputable def bench3LF (x : ℝ) : ℝ :=
  Real.sin (8 * Real.pi * x)

lemma bench3LF_def (x : ℝ) : bench3LF x = Real.sin (8 * Real.pi * x) := rfl

/-- High-fidelity test function for Benchmark Case 3: $f_{\mathrm{HF}}(x) = (x - \sqrt{2})
f_{\mathrm{LF}}(x)^2$. -/
noncomputable def bench3HF (x : ℝ) : ℝ :=
  (x - Real.sqrt 2) * (bench3LF x) ^ 2

lemma bench3HF_def (x : ℝ) : bench3HF x = (x - Real.sqrt 2) * (bench3LF x) ^ 2 := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `bench3LF` and `bench3HF`. -/
theorem contDiff_bench3 : ContDiff ℝ ⊤ bench3LF ∧ ContDiff ℝ ⊤ bench3HF := by
  have hLF : ContDiff ℝ ⊤ bench3LF := by
    have heq : bench3LF = fun x : ℝ ↦ Real.sin (8 * Real.pi * x) := rfl
    rw [heq]; exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hHF : ContDiff ℝ ⊤ bench3HF := by
    have heq : bench3HF = fun x : ℝ ↦ (x - Real.sqrt 2) * (bench3LF x) ^ 2 := rfl
    rw [heq]; exact (contDiff_id.sub contDiff_const).mul (hLF.pow 2)
  exact ⟨hLF, hHF⟩

/-- Double-frequency trigonometric identity for Benchmark Case 3:
$f_{\mathrm{HF}}(x) = \frac{1}{2}(x - \sqrt{2})(1 - \cos(16 \pi x))$. -/
theorem bench3HF_eq_double_freq (x : ℝ) :
    bench3HF x = (x - Real.sqrt 2) * (1 - Real.cos (16 * Real.pi * x)) / 2 := by
  rw [bench3HF_def, bench3LF_def,
    show 16 * Real.pi * x = 2 * (8 * Real.pi * x) by ring, Real.cos_two_mul]
  have hsq : Real.sin (8 * Real.pi * x) ^ 2 =
      (1 - (2 * Real.cos (8 * Real.pi * x) ^ 2 - 1)) / 2 := by
    linarith [Real.sin_sq_add_cos_sq (8 * Real.pi * x)]
  rw [hsq]; ring

/-- Periodicity of `bench3LF` with period $1 / 4$ (4 cycles on $[0, 1]$). -/
theorem bench3LF_periodic (x : ℝ) : bench3LF (x + 1 / 4) = bench3LF x := by
  rw [bench3LF_def, bench3LF_def, show 8 * Real.pi * (x + 1 / 4) = 8 * Real.pi * x + 2 * Real.pi
    by ring, Real.sin_add_two_pi]

/-- Linear envelope bounds for `bench3HF` on $[0, 1]$: $x - \sqrt{2} < 0$ and
$x - \sqrt{2} \le f_{\mathrm{HF}}(x) \le 0$. -/
theorem bench3HF_mem_Icc_envelope {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x - Real.sqrt 2 < 0 ∧ x - Real.sqrt 2 ≤ bench3HF x ∧ bench3HF x ≤ 0 := by
  have hsqrt : (1 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hneg : x - Real.sqrt 2 < 0 := by linarith [hx.2]
  have hsq_nn : 0 ≤ (bench3LF x) ^ 2 := sq_nonneg _
  have hsq_le : (bench3LF x) ^ 2 ≤ 1 := by rw [bench3LF_def]; exact Real.sin_sq_le_one _
  rw [bench3HF_def]
  exact ⟨hneg, by nlinarith, mul_nonpos_of_nonpos_of_nonneg hneg.le hsq_nn⟩

/-- Zero-set characterization of `bench3HF` on $[0, 1]$: $f_{\mathrm{HF}}(x) = 0 \iff \sin(8\pi x)
= 0$, vanishing at all nodes $k / 8$. -/
theorem bench3HF_eq_zero_iff {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    bench3HF x = 0 ↔ Real.sin (8 * Real.pi * x) = 0 := by
  rw [bench3HF_def, bench3LF_def, mul_eq_zero,
    or_iff_right (bench3HF_mem_Icc_envelope hx).1.ne, sq_eq_zero_iff]

/-- Every nodal grid point $x = k / 8$ ($k \in \mathbb{Z}$) is a zero of `bench3HF`. -/
theorem bench3HF_node_eq_zero (k : ℤ) : bench3HF ((k : ℝ) / 8) = 0 := by
  rw [bench3HF_def, bench3LF_def, show 8 * Real.pi * ((k : ℝ) / 8) = (k : ℝ) * Real.pi by ring,
    Real.sin_int_mul_pi, zero_pow two_ne_zero, mul_zero]

/-- Strict linear decrease of the Benchmark Case 3 envelope amplitude $|x - \sqrt{2}|$ on
$[0, 1]$. -/
theorem bench3HF_envelope_strictAntiOn :
    StrictAntiOn (fun x : ℝ ↦ |x - Real.sqrt 2|) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  dsimp only
  rw [abs_of_neg (bench3HF_mem_Icc_envelope hx).1, abs_of_neg (bench3HF_mem_Icc_envelope hy).1]
  linarith

/-- Non-affine-correlation separation on Benchmark Case 3: there exist no constants
$(\rho, c, b_0)$ satisfying $f_{\mathrm{HF}}(x) = \rho f_{\mathrm{LF}}(x) + c x + b_0$ on
$[0, 1]$. -/
theorem bench3_not_affine_corr :
    ¬ ∃ ρ c b₀ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      bench3HF x = ρ * bench3LF x + c * x + b₀ := by
  rintro ⟨ρ, c, b₀, h⟩
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  have h1 := h (1 / 8) ⟨by norm_num, by norm_num⟩
  have h2 := h (1 / 16) ⟨by norm_num, by norm_num⟩
  have h3 := h (3 / 16) ⟨by norm_num, by norm_num⟩
  have hl0 : bench3LF 0 = 0 := by simp [bench3LF_def]
  have hl1 : bench3LF (1 / 8) = 0 := by
    rw [bench3LF_def, show (8 : ℝ) * Real.pi * (1 / 8) = Real.pi by ring, Real.sin_pi]
  have hl2 : bench3LF (1 / 16) = 1 := by
    rw [bench3LF_def, show (8 : ℝ) * Real.pi * (1 / 16) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hl3 : bench3LF (3 / 16) = -1 := by
    rw [bench3LF_def, show (8 : ℝ) * Real.pi * (3 / 16) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  rw [bench3HF_def, hl0] at h0
  rw [bench3HF_def, hl1] at h1
  rw [bench3HF_def, hl2] at h2
  rw [bench3HF_def, hl3] at h3
  norm_num at h0 h1 h2 h3
  have hsqrt : (1 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

/-- Non-LF-only separation: `bench3HF` cannot be expressed as $g(f_{\mathrm{LF}}(x))$ alone. -/
theorem bench3_not_lf_only :
    ¬ ∃ g : ℝ → ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, bench3HF x = g (bench3LF x) := by
  rintro ⟨g, h⟩
  have h1 := h (1 / 16) ⟨by norm_num, by norm_num⟩
  have h5 := h (5 / 16) ⟨by norm_num, by norm_num⟩
  have hl1 : bench3LF (1 / 16) = 1 := by
    rw [bench3LF_def, show (8 : ℝ) * Real.pi * (1 / 16) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hl5 : bench3LF (5 / 16) = 1 := by
    rw [bench3LF_def, show (8 : ℝ) * Real.pi * (5 / 16) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
  rw [bench3HF_def, hl1, one_pow, mul_one] at h1
  rw [bench3HF_def, hl5, one_pow, mul_one] at h5
  linarith

/-- Exact 2-hidden-layer quadratic-activation (`ϕ t = t ^ 2`) neural network mapping
`(x, y_LF)` to `(x - √2) * y_LF ^ 2` via polarization. -/
noncomputable def bench3QuadCorrelationChain : NeuralNetwork.ANNChain 2 1 :=
  NeuralNetwork.ANNChain.cons
    ⟨Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ match i, j with
      | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | _, _ => 0,
     fun i : Fin 3 ↦ match i with | 0 => 1 - Real.sqrt 2 | 1 => 1 + Real.sqrt 2 | 2 => 0⟩
    (NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ match i, j with
        | 0, 0 => 1 / 4 | 0, 1 => -1 / 4 | 0, 2 => 1
        | 1, 0 => 1 / 4 | 1, 1 => -1 / 4 | 1, 2 => -1,
       fun _ ↦ 0⟩
      (NeuralNetwork.ANNChain.single
        ⟨Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ match j with | 0 => 1 / 4 | 1 => -1 / 4,
         fun _ ↦ 0⟩))

lemma bench3QuadCorrelationChain_def :
    bench3QuadCorrelationChain =
      NeuralNetwork.ANNChain.cons
        ⟨Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ match i, j with
          | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | _, _ => 0,
         fun i : Fin 3 ↦ match i with | 0 => 1 - Real.sqrt 2 | 1 => 1 + Real.sqrt 2 | 2 => 0⟩
        (NeuralNetwork.ANNChain.cons
          ⟨Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ match i, j with
            | 0, 0 => 1 / 4 | 0, 1 => -1 / 4 | 0, 2 => 1
            | 1, 0 => 1 / 4 | 1, 1 => -1 / 4 | 1, 2 => -1,
           fun _ ↦ 0⟩
          (NeuralNetwork.ANNChain.single
            ⟨Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ match j with | 0 => 1 / 4 | 1 => -1 / 4,
             fun _ ↦ 0⟩)) := rfl

/-- Every layer of `bench3QuadCorrelationChain` has strictly positive dimension (`[2, 3, 2, 1]`). -/
theorem hasPosDims_bench3QuadCorrelationChain : bench3QuadCorrelationChain.HasPosDims := by
  simp [bench3QuadCorrelationChain_def, NeuralNetwork.ANNChain.hasPosDims_cons,
    NeuralNetwork.ANNChain.hasPosDims_single]

/-- `bench3QuadCorrelationChain` with quadratic activation `t ↦ t ^ 2` computes `(x - √2) *
y ^ 2` identically on `![x, y]`. -/
theorem realize_bench3QuadCorrelationChain (x y : ℝ) :
    bench3QuadCorrelationChain.realize (fun t ↦ t ^ 2) ![x, y] 0 = (x - Real.sqrt 2) * y ^ 2 := by
  rw [bench3QuadCorrelationChain_def, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single]
  simp only [NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.multidimAct_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  ring

/-- `bench3QuadCorrelationChain` reproduces `bench3HF x` identically from `(x, bench3LF x)`. -/
theorem realize_bench3QuadCorrelationChain_exact (x : ℝ) :
    bench3QuadCorrelationChain.realize (fun t ↦ t ^ 2) ![x, bench3LF x] 0 = bench3HF x := by
  rw [realize_bench3QuadCorrelationChain, bench3HF_def]

/-- Exact 2-step evaluation identity for `bench3QuadCorrelationChain`. -/
theorem twoStepEval_bench3QuadCorrelationChain (nnLF : NeuralNetwork.ANNChain 1 1) (x : ℝ) :
    NeuralNetwork.twoStepEval nnLF bench3QuadCorrelationChain (fun t ↦ t ^ 2) ![x] =
      (x - Real.sqrt 2) * (nnLF.realize (fun t ↦ t ^ 2) ![x] 0) ^ 2 := by
  rw [NeuralNetwork.twoStepEval_def,
    show Fin.snoc ![x] (nnLF.realize (fun t ↦ t ^ 2) ![x] 0) =
      ![x, nnLF.realize (fun t ↦ t ^ 2) ![x] 0] by ext i; fin_cases i <;> rfl,
    realize_bench3QuadCorrelationChain]

end Benchmark3

/-! ### Section 4.4: Benchmark Case 4 (20-D) & Appendix A Hyperparameters -/

section Benchmark4

/-- High-fidelity 20-dimensional test function for Benchmark Case 4:
$f_{\mathrm{HF}}(\mathbf{x}) = (x_1 - 1)^2 + \sum_{i=2}^{20} (2 x_i^2 - x_{i-1})^2$. -/
noncomputable def bench4HF (x : Fin 20 → ℝ) : ℝ :=
  (x 0 - 1) ^ 2 + ∑ i : Fin 19, (2 * (x i.succ) ^ 2 - x i.castSucc) ^ 2

lemma bench4HF_def (x : Fin 20 → ℝ) :
    bench4HF x = (x 0 - 1) ^ 2 + ∑ i : Fin 19, (2 * (x i.succ) ^ 2 - x i.castSucc) ^ 2 := rfl

/-- Low-fidelity 20-dimensional test function for Benchmark Case 4:
$f_{\mathrm{LF}}(\mathbf{x}) = 0.8 f_{\mathrm{HF}}(\mathbf{x}) - \sum_{i=2}^{20} 0.4 x_{i-1} x_i
- 50$. -/
noncomputable def bench4LF (x : Fin 20 → ℝ) : ℝ :=
  0.8 * bench4HF x - (∑ i : Fin 19, 0.4 * x i.castSucc * x i.succ) - 50

lemma bench4LF_def (x : Fin 20 → ℝ) :
    bench4LF x = 0.8 * bench4HF x - (∑ i : Fin 19, 0.4 * x i.castSucc * x i.succ) - 50 := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `bench4HF` and `bench4LF`. -/
theorem contDiff_bench4 : ContDiff ℝ ⊤ bench4HF ∧ ContDiff ℝ ⊤ bench4LF := by
  have hHF : ContDiff ℝ ⊤ bench4HF := by
    have heq : bench4HF = fun x : Fin 20 → ℝ ↦
        (x 0 - 1) ^ 2 + ∑ i : Fin 19, (2 * (x i.succ) ^ 2 - x i.castSucc) ^ 2 := rfl
    rw [heq]
    exact (((contDiff_apply ℝ (fun _ : Fin 20 ↦ ℝ) 0).sub contDiff_const).pow 2).add
      (ContDiff.sum fun i _ ↦
        ((contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 20 ↦ ℝ) i.succ).pow 2)).sub
          (contDiff_apply ℝ (fun _ : Fin 20 ↦ ℝ) i.castSucc)).pow 2)
  have hLF : ContDiff ℝ ⊤ bench4LF := by
    have heq : bench4LF = fun x : Fin 20 → ℝ ↦
        0.8 * bench4HF x - (∑ i : Fin 19, 0.4 * x i.castSucc * x i.succ) - 50 := rfl
    rw [heq]
    exact ((contDiff_const.mul hHF).sub (ContDiff.sum fun i _ ↦
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 20 ↦ ℝ) i.castSucc)).mul
        (contDiff_apply ℝ (fun _ : Fin 20 ↦ ℝ) i.succ))).sub contDiff_const
  exact ⟨hHF, hLF⟩

/-- Global nonnegativity of `bench4HF`. -/
theorem bench4HF_nonneg (x : Fin 20 → ℝ) : 0 ≤ bench4HF x := by
  rw [bench4HF_def]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Recursive coordinate sequence $a_0 = 1$, $a_{n+1} = \sqrt{a_n / 2}$ generating the global
minimizer of `bench4HF`. -/
noncomputable def bench4OptSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 => Real.sqrt (bench4OptSeq n / 2)

/-- Canonical positive global minimizer of `bench4HF`, given by $x_0 = 1$ and $x_{k+1} =
\sqrt{x_k / 2}$. -/
noncomputable def bench4Opt (i : Fin 20) : ℝ :=
  bench4OptSeq i.1

lemma bench4Opt_def (i : Fin 20) : bench4Opt i = bench4OptSeq i.1 := rfl

private lemma bench4OptSeq_pos (n : ℕ) : 0 < bench4OptSeq n := by
  induction n with
  | zero => simp [bench4OptSeq]
  | succ n ih => exact Real.sqrt_pos.mpr (half_pos ih)

private lemma bench4OptSeq_le_one (n : ℕ) : bench4OptSeq n ≤ 1 := by
  induction n with
  | zero => simp [bench4OptSeq]
  | succ n ih => rw [bench4OptSeq]; exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩

/-- Every coordinate of `bench4Opt` lies in $(0, 1] \subseteq [-3, 3]$. -/
theorem bench4Opt_mem_domain (i : Fin 20) :
    bench4Opt i ∈ Set.Ioc (0 : ℝ) 1 ∧ bench4Opt i ∈ Set.Icc (-3 : ℝ) 3 := by
  have hpos : 0 < bench4Opt i := bench4OptSeq_pos i.1
  have hle : bench4Opt i ≤ 1 := bench4OptSeq_le_one i.1
  exact ⟨⟨hpos, hle⟩, ⟨by linarith, by linarith⟩⟩

private lemma bench4Opt_sq_succ (i : Fin 19) :
    (bench4Opt i.succ) ^ 2 = bench4Opt i.castSucc / 2 := by
  rw [bench4Opt_def, bench4Opt_def, Fin.val_succ, Fin.val_castSucc, bench4OptSeq]
  exact Real.sq_sqrt (half_pos (bench4OptSeq_pos i.1)).le

/-- `bench4HF` vanishes at `bench4Opt`, making `bench4Opt` a global minimizer on $[-3, 3]^{20}$. -/
theorem bench4HF_bench4Opt_eq_zero : bench4HF bench4Opt = 0 := by
  rw [bench4HF_def]
  have h0 : bench4Opt 0 = 1 := by simp [bench4Opt_def, bench4OptSeq]
  have hstep : ∀ i : Fin 19, 2 * (bench4Opt i.succ) ^ 2 - bench4Opt i.castSucc = 0 := fun i ↦ by
    linarith [bench4Opt_sq_succ i]
  simp [h0, hstep]

/-- `bench4Opt` is a global minimizer of `bench4HF` on the domain $[-3, 3]^{20}$. -/
theorem isMinOn_bench4HF_bench4Opt :
    IsMinOn bench4HF {x : Fin 20 → ℝ | ∀ i : Fin 20, x i ∈ Set.Icc (-3 : ℝ) 3} bench4Opt := by
  intro x _; rw [bench4HF_bench4Opt_eq_zero]; exact bench4HF_nonneg x

/-- Complete classification of global zeros of `bench4HF`: the first 19 coordinates equal
`bench4Opt i`, while $x_{19} = \pm \mathrm{bench4Opt}\,19$ (exactly two global minimizers). -/
theorem bench4HF_eq_zero_iff (x : Fin 20 → ℝ) :
    bench4HF x = 0 ↔
      (∀ i : Fin 19, x i.castSucc = bench4Opt i.castSucc) ∧
        (x 19 = bench4Opt 19 ∨ x 19 = -bench4Opt 19) := by
  constructor
  · intro h
    rw [bench4HF_def, add_eq_zero_iff_of_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff, sub_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
    have hstep : ∀ i : Fin 19, 2 * (x i.succ) ^ 2 = x i.castSucc := fun i ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h.2 i (Finset.mem_univ i)))
    have hind : ∀ k : ℕ, (hk : k < 19) → x ⟨k, by omega⟩ = bench4Opt ⟨k, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; simpa [bench4Opt_def, bench4OptSeq] using h.1
      | succ k ih =>
        intro hk
        have hsq := hstep ⟨k, by omega⟩
        have hnext := hstep ⟨k + 1, hk⟩
        have hnn : 0 ≤ x ⟨k + 1, by omega⟩ := by
          change 2 * (x ⟨k + 2, by omega⟩) ^ 2 = x ⟨k + 1, by omega⟩ at hnext
          nlinarith [sq_nonneg (x ⟨k + 2, by omega⟩)]
        change 2 * (x ⟨k + 1, by omega⟩) ^ 2 = x ⟨k, by omega⟩ at hsq
        rw [ih (by omega)] at hsq
        have hopt := bench4Opt_sq_succ ⟨k, by omega⟩
        change (bench4Opt ⟨k + 1, by omega⟩) ^ 2 = bench4Opt ⟨k, by omega⟩ / 2 at hopt
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith :
            (x ⟨k + 1, by omega⟩) ^ 2 = (bench4Opt ⟨k + 1, by omega⟩) ^ 2) with hp | hn
        · exact hp
        · linarith [hnn, (bench4Opt_mem_domain ⟨k + 1, by omega⟩).1.1]
    refine ⟨fun i ↦ hind i.1 i.2, ?_⟩
    have h19 := hstep ⟨18, by omega⟩
    have h18 : x 18 = bench4Opt 18 := hind 18 (by omega)
    have h19opt := bench4Opt_sq_succ ⟨18, by omega⟩
    change (bench4Opt 19) ^ 2 = bench4Opt 18 / 2 at h19opt
    change 2 * (x 19) ^ 2 = x 18 at h19
    rw [h18] at h19
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
  · rintro ⟨hcast, hlast⟩
    rw [bench4HF_def]
    have hx0 : x 0 = 1 := by simpa [bench4Opt_def, bench4OptSeq] using hcast 0
    have hterm : ∀ i : Fin 19, 2 * (x i.succ) ^ 2 - x i.castSucc = 0 := fun i ↦ by
      rw [hcast i]
      by_cases hi : i.1 < 18
      · have hsucc : x i.succ = bench4Opt i.succ := by
          have heq : (⟨i.1 + 1, by omega⟩ : Fin 19).castSucc = i.succ := Fin.ext rfl
          rw [← heq]; exact hcast ⟨i.1 + 1, by omega⟩
        rw [hsucc]; linarith [bench4Opt_sq_succ i]
      · have hi18 : i.1 = 18 := by omega
        have hi_eq : i = ⟨18, by omega⟩ := Fin.ext hi18
        rw [hi_eq]
        have hsq19 : (x 19) ^ 2 = (bench4Opt 19) ^ 2 := by
          rcases hlast with h | h
          · rw [h]
          · rw [h, neg_sq]
        have h19opt := bench4Opt_sq_succ ⟨18, by omega⟩
        change (bench4Opt 19) ^ 2 = bench4Opt 18 / 2 at h19opt
        change 2 * (x 19) ^ 2 - bench4Opt 18 = 0
        rw [hsq19]; linarith
    simp [hx0, hterm]

/-- Origin evaluations `bench4HF 0 = 1` and `bench4LF 0 = -49.2`. -/
theorem bench4_zero : bench4HF 0 = 1 ∧ bench4LF 0 = -49.2 := by
  have hHF : bench4HF 0 = 1 := by simp [bench4HF_def]
  exact ⟨hHF, by rw [bench4LF_def, hHF]; norm_num⟩

/-- Exact multi-fidelity inversion for Benchmark Case 4:
$f_{\mathrm{HF}}(\mathbf{x}) = \frac{5}{4} f_{\mathrm{LF}}(\mathbf{x}) +
\frac{1}{2} \sum_{i=2}^{20} x_{i-1} x_i + 62.5$. -/
theorem bench4HF_eq_inversion (x : Fin 20 → ℝ) :
    bench4HF x = (5 / 4 : ℝ) * bench4LF x +
      (1 / 2 : ℝ) * (∑ i : Fin 19, x i.castSucc * x i.succ) + 62.5 := by
  rw [bench4LF_def]
  have hsum : (∑ i : Fin 19, 0.4 * x i.castSucc * x i.succ) =
      0.4 * ∑ i : Fin 19, x i.castSucc * x i.succ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

private lemma sum_fin19_of_ge_two (f : Fin 19 → ℝ) (hf : ∀ i : Fin 19, 2 ≤ i.1 → f i = 0) :
    ∑ i : Fin 19, f i = f 0 + f 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · rfl
  · intro i _
    exact hf i.succ.succ (by simp)

private lemma bench4_support_two {x : Fin 20 → ℝ} (hx : ∀ k : Fin 20, 2 ≤ k.1 → x k = 0) :
    bench4HF x = (x 0 - 1) ^ 2 + (2 * (x 1) ^ 2 - x 0) ^ 2 + (x 1) ^ 2 ∧
      bench4LF x = 0.8 * bench4HF x - 0.4 * (x 0 * x 1) - 50 := by
  have hx2 : x 2 = 0 := hx 2 (by simp)
  have hsumHF : (∑ i : Fin 19, (2 * (x i.succ) ^ 2 - x i.castSucc) ^ 2) =
      (2 * (x 1) ^ 2 - x 0) ^ 2 + (x 1) ^ 2 := by
    rw [sum_fin19_of_ge_two _ fun i hi ↦ by
      rw [hx i.succ (by simp; omega), hx i.castSucc (by simp; omega)]; ring]
    change (2 * (x 1) ^ 2 - x 0) ^ 2 + (2 * (x 2) ^ 2 - x 1) ^ 2 = _
    rw [hx2]; ring
  have hsumLF : (∑ i : Fin 19, 0.4 * x i.castSucc * x i.succ) = 0.4 * (x 0 * x 1) := by
    rw [sum_fin19_of_ge_two _ fun i hi ↦ by
      rw [hx i.castSucc (by simp; omega), hx i.succ (by simp; omega)]; ring]
    change 0.4 * x 0 * x 1 + 0.4 * x 1 * x 2 = _
    rw [hx2]; ring
  exact ⟨by rw [bench4HF_def, hsumHF]; ring, by rw [bench4LF_def, hsumLF]⟩

/-- Non-affine-correlation separation on Benchmark Case 4 over $[-3, 3]^{20}$. -/
theorem bench4_not_affine_corr :
    ¬ ∃ (c : Fin 20 → ℝ) (ρ b₀ : ℝ),
      ∀ x ∈ {x : Fin 20 → ℝ | ∀ i : Fin 20, x i ∈ Set.Icc (-3 : ℝ) 3},
        bench4HF x = dotProduct c x + ρ * bench4LF x + b₀ := by
  rintro ⟨c, ρ, b₀, h⟩
  let e0 : Fin 20 → ℝ := Pi.single 0 1
  let e1 : Fin 20 → ℝ := Pi.single 1 1
  have hmem : ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ i : Fin 20, (a • e0 + b • e1) i ∈ Set.Icc (-3 : ℝ) 3 := fun a b ha hb i ↦ by
    by_cases h0 : i = 0
    · subst h0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, e1, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 20) ≠ 1), mul_one, mul_zero, add_zero]
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · by_cases h1 : i = 1
      · subst h1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, e1, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Fin 20) ≠ 0), mul_one, mul_zero, zero_add]
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · simp [e0, e1, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
  have hsupp : ∀ a b : ℝ, ∀ k : Fin 20, 2 ≤ k.1 → (a • e0 + b • e1) k = 0 := fun a b k hk ↦ by
    have hk0 : k ≠ 0 := fun h' ↦ by simp [h'] at hk
    have hk1 : k ≠ 1 := fun h' ↦ by simp [h'] at hk
    simp [e0, e1, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
  have heval : ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 →
      (a - 1) ^ 2 + (2 * b ^ 2 - a) ^ 2 + b ^ 2 =
        a * (c ⬝ᵥ e0) + b * (c ⬝ᵥ e1) +
          ρ * (0.8 * ((a - 1) ^ 2 + (2 * b ^ 2 - a) ^ 2 + b ^ 2) - 0.4 * (a * b) - 50) + b₀ := by
    intro a b ha hb
    have hpt := h (a • e0 + b • e1) (hmem a b ha hb)
    obtain ⟨hHF, hLF⟩ := bench4_support_two (hsupp a b)
    have hx0 : (a • e0 + b • e1) 0 = a := by simp [e0, e1]
    have hx1 : (a • e0 + b • e1) 1 = b := by simp [e0, e1]
    rw [hx0, hx1] at hHF hLF
    have hdot : dotProduct c (a • e0 + b • e1) = a * (c ⬝ᵥ e0) + b * (c ⬝ᵥ e1) := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [hLF, hHF, hdot] at hpt; exact hpt
  have h00 := heval 0 0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have h10 := heval 1 0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have h01 := heval 0 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have h0m1 := heval 0 (-1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have h11 := heval 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have h1m1 := heval 1 (-1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  norm_num at h00 h10 h01 h0m1 h11 h1m1
  linarith

/-- Combined observation count (`5000` HF + `30000` LF = `35000`) for Benchmark Case 4. -/
theorem bench4_cokriging_sample_size : Fintype.card (Fin 5000 ⊕ Fin 30000) = 35000 := by
  simp

/-- In `NeuralNetwork.allInOneLoss`, choosing $\alpha \in (0, 0.1)$ weights the low-fidelity MSE
more than nine times as strongly as the high-fidelity MSE. -/
theorem allInOneLoss_lf_dominates_of_lt {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 0.1) :
    9 * α < 1 - α ∧ 9 < (1 - α) / α :=
  ⟨by linarith [hα.2], (lt_div_iff₀ hα.1).mpr (by linarith [hα.2])⟩

/-- Appendix A $\alpha$-parameter check across Benchmarks 1–3 (`Intermediate` and Benchmark 1–2
`GPmimic` lie in $(0, 0.1)$, while Benchmark 3 `GPmimic` reports $\alpha = 9.74 \times 10^{-1}$). -/
theorem appendixA_alpha_consistency :
    ((4.59e-4 : ℝ) ∈ Set.Ioo (0 : ℝ) 0.1 ∧ (9.22e-3 : ℝ) ∈ Set.Ioo (0 : ℝ) 0.1 ∧
      (4.02e-4 : ℝ) ∈ Set.Ioo (0 : ℝ) 0.1 ∧ (5.01e-4 : ℝ) ∈ Set.Ioo (0 : ℝ) 0.1 ∧
      (2.71e-2 : ℝ) ∈ Set.Ioo (0 : ℝ) 0.1) ∧
      ((9.74e-1 : ℝ) ∉ Set.Iio (0.1 : ℝ) ∧ 1 - (9.74e-1 : ℝ) < 9.74e-1) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, by norm_num⟩⟩

end Benchmark4

end MultiFidelityBenchmarks

end Papers.arxiv_2102_13403
