/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sample Autocovariances, Yule–Walker AR Coefficients, Moore–Penrose Pseudoinverse, and Perturbation

Sample autocovariance and autocorrelation estimators (`sampleAutocovLag`, `sampleAutocorrLag`)
bridged to `ProbabilityTheory.sampleAutocov`, population Yule–Walker autoregressive coefficients
(`IsARCoeffs`) with $L^2$ one-step-ahead prediction-error minimization equivalence and AR($p$)
consistency, matrix Moore–Penrose pseudoinverse (`matrixMoorePenrose`), sample Yule–Walker
estimator (`sampleARCoeffs`), Toeplitz operator-norm bounds, second-order matrix-inverse
perturbation bounds, and exact AR($p$) linearization identities for `arXiv:2110.14067`.

## Main declarations

* `sampleAutocovLag`, `sampleAutocorrLag`, `sampleAutocovLag_eq_sampleAutocov`,
  `autocovariance_eq_integral_mul_of_integral_zero`.
* `toeplitzCovMatrix`, `lagCovVec`, `IsARCoeffs`, `isARCoeffs_iff_mulVec`,
  `isARCoeffs_iff_mse_minimizer`, `existsUnique_isARCoeffs_of_posDef`, `isARCoeffs_of_arProcess`,
  `eq_inv_mulVec_of_arProcess_of_posDef`.
* `matrixMoorePenrose`, `matrixMoorePenrose_eq_inv_of_isUnit`, `sampleARCoeffs`,
  `toeplitzBasisMatrix`, `arLinearizationCol`, `arLinearization_eq_sum`.
* `opNorm_toEuclideanCLM_toeplitzBasisMatrix_le`, `opNorm_toEuclideanCLM_toeplitzCovMatrix_le`,
  `inner_toEuclideanCLM_ge_of_eigenvalues_ge`, `posDef_isUnit_opNorm_inv_le_of_coercive`,
  `isUnit_and_opNorm_inv_perturbation_le`, `norm_mulVec_sub_linearization_le`,
  `norm_arLinearizationCol_sub_le`.

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`):
* `\label{section.autocovariance}` (`\label{eq.def_sigma}`, lines 451–457):
  `autocovariance_eq_integral_mul_of_integral_zero`, `sampleAutocovLag`, `sampleAutocorrLag`.
* `\label{section.AR_coef}` (`\label{eq.Yule_walker}`, `\label{eq.def_SAMPLEAR}`,
  `\label{eq.def_YULE_WALKER}`, `\label{def.AR_coef}`, Corollary 1, `\label{eq.def_ARcoef}`):
  `IsARCoeffs`, `isARCoeffs_iff_mse_minimizer`, `isARCoeffs_of_arProcess`, `sampleARCoeffs`.
* Perturbation & linearization (`\label{eq.diff_Covariance_Matrix}`,
  `\label{eq.diff_Covariance_Inverse}`, `\label{eq.delta_beta}`): `matrixMoorePenrose`,
  `arLinearizationCol`, `arLinearization_eq_sum`, `isUnit_and_opNorm_inv_perturbation_le`,
  `norm_mulVec_sub_linearization_le`, `norm_arLinearizationCol_sub_le`.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### Section 1: Sample Autocovariances, Autocorrelations, and Yule–Walker AR Coefficients -/

section YuleWalker

/-- Sample lag-$j$ autocovariance $\widehat{\sigma}_j = T^{-1}\sum_{i=j+1}^T X_i X_{i-j}$. -/
noncomputable def sampleAutocovLag (X : ℤ → ℝ) (T j : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (j + 1) T, X (i : ℤ) * X ((i : ℤ) - (j : ℤ))
lemma sampleAutocovLag_def (X : ℤ → ℝ) (T j : ℕ) :
    sampleAutocovLag X T j =
      (T : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (j + 1) T, X (i : ℤ) * X ((i : ℤ) - (j : ℤ)) := by rfl
@[simp, grind =] lemma sampleAutocovLag_apply (X : ℤ → ℝ) (T j : ℕ) :
    sampleAutocovLag X T j =
      (T : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (j + 1) T, X (i : ℤ) * X ((i : ℤ) - (j : ℤ)) := by rfl

/-- Bridge from `sampleAutocovLag X T j` on $X_1, \dots, X_T$ to the canonical empirical
autocovariance `ProbabilityTheory.sampleAutocov` on `Fin T → ℝ`. -/
theorem sampleAutocovLag_eq_sampleAutocov (X : ℤ → ℝ) (T j : ℕ) :
    sampleAutocovLag X T j =
      ProbabilityTheory.sampleAutocov (fun k : Fin T ↦ X ((k.1 : ℤ) + 1)) (j : ℤ) := by
  rw [sampleAutocovLag_def, ProbabilityTheory.sampleAutocov_apply]; congr 1
  refine Finset.sum_bij (fun i hi ↦
      (⟨i - 1, by simp only [Finset.mem_Icc] at hi; omega⟩,
       ⟨i - 1 - j, by simp only [Finset.mem_Icc] at hi; omega⟩))
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; omega
  · simp only [Finset.mem_Icc] at hi₁ hi₂
    have : i₁ - 1 = i₂ - 1 := congrArg (fun q : Fin T × Fin T ↦ q.1.1) heq; omega
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have := p.1.isLt; have := p.2.isLt
    exact ⟨p.1.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))⟩
  · simp only [Finset.mem_Icc] at hi
    rw [show ((i - 1 : ℕ) : ℤ) + 1 = i by omega, show ((i - 1 - j : ℕ) : ℤ) + 1 = i - j by omega]
/-- The lag-$0$ sample autocovariance is nonnegative. -/
theorem sampleAutocovLag_zero_nonneg (X : ℤ → ℝ) (T : ℕ) : 0 ≤ sampleAutocovLag X T 0 :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun i _ ↦ by simpa using mul_self_nonneg (X (i : ℤ)))

/-- Sample lag-$j$ autocorrelation $\widehat{\rho}_j = \widehat{\sigma}_j / \widehat{\sigma}_0$. -/
noncomputable def sampleAutocorrLag (X : ℤ → ℝ) (T j : ℕ) : ℝ :=
  sampleAutocovLag X T j / sampleAutocovLag X T 0
lemma sampleAutocorrLag_def (X : ℤ → ℝ) (T j : ℕ) :
    sampleAutocorrLag X T j = sampleAutocovLag X T j / sampleAutocovLag X T 0 := by rfl
@[simp, grind =] lemma sampleAutocorrLag_apply (X : ℤ → ℝ) (T j : ℕ) :
    sampleAutocorrLag X T j = sampleAutocovLag X T j / sampleAutocovLag X T 0 := by rfl

/-- For a weakly stationary process `X` with zero expectation `∫ ω, X 0 ω ∂P = 0`, the uncentered
lagged product expectation `∫ ω, X i ω * X (i - j) ω ∂P` equals `autocovariance X P j`. -/
theorem autocovariance_eq_integral_mul_of_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (i j : ℤ) :
    ∫ ω, X i ω * X (i - j) ω ∂P = autocovariance X P j := by
  rw [← hX.cov_sub_eq_autocovariance i j, covariance, hX.integral_eq i,
    hX.integral_eq (i - j), hmean]; simp only [sub_zero]

/-- The $p \times p$ symmetric Toeplitz covariance matrix $\{\sigma_{|j - k|}\}_{j, k}$. -/
def toeplitzCovMatrix (p : ℕ) (σ : ℕ → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ σ (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)))
lemma toeplitzCovMatrix_def (p : ℕ) (σ : ℕ → ℝ) :
    toeplitzCovMatrix p σ = Matrix.of fun j k ↦ σ (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ))) := by rfl
@[simp, grind =] lemma toeplitzCovMatrix_apply (p : ℕ) (σ : ℕ → ℝ) (j k : Fin p) :
    toeplitzCovMatrix p σ j k = σ (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ))) := by rfl

/-- Every Toeplitz covariance matrix is symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_toeplitzCovMatrix (p : ℕ) (σ : ℕ → ℝ) :
    (toeplitzCovMatrix p σ).IsHermitian := by
  ext j k; simp only [Matrix.conjTranspose_apply, star_trivial, toeplitzCovMatrix_apply]
  rw [← Int.natAbs_neg, neg_sub]

/-- Subtraction law for `toeplitzCovMatrix`. -/
theorem toeplitzCovMatrix_sub (p : ℕ) (σ₁ σ₂ : ℕ → ℝ) :
    toeplitzCovMatrix p (fun k ↦ σ₁ k - σ₂ k) =
      toeplitzCovMatrix p σ₁ - toeplitzCovMatrix p σ₂ := by ext j k; simp

/-- The lag-$1, \dots, p$ autocovariance vector $\gamma = (\sigma_1, \dots, \sigma_p)^\top$. -/
def lagCovVec (p : ℕ) (σ : ℕ → ℝ) : Fin p → ℝ := fun k ↦ σ (k.1 + 1)
lemma lagCovVec_def (p : ℕ) (σ : ℕ → ℝ) : lagCovVec p σ = fun k ↦ σ (k.1 + 1) := by rfl
@[simp, grind =] lemma lagCovVec_apply (p : ℕ) (σ : ℕ → ℝ) (k : Fin p) :
    lagCovVec p σ k = σ (k.1 + 1) := by rfl

/-- Subtraction law for `lagCovVec`. -/
theorem lagCovVec_sub (p : ℕ) (σ₁ σ₂ : ℕ → ℝ) :
    lagCovVec p (fun k ↦ σ₁ k - σ₂ k) = lagCovVec p σ₁ - lagCovVec p σ₂ := by ext k; simp

/-- Order-$p$ autoregressive (AR) coefficients for autocovariance sequence `σ`. -/
def IsARCoeffs (p : ℕ) (σ : ℕ → ℝ) (a : Fin p → ℝ) : Prop :=
  ∀ k : Fin p, σ (k.1 + 1) = ∑ j : Fin p, a j * σ (Int.natAbs ((k.1 : ℤ) - (j.1 : ℤ)))
lemma isARCoeffs_def (p : ℕ) (σ : ℕ → ℝ) (a : Fin p → ℝ) :
    IsARCoeffs p σ a =
      (∀ k : Fin p, σ (k.1 + 1) = ∑ j : Fin p, a j * σ (Int.natAbs ((k.1 : ℤ) - (j.1 : ℤ)))) := by
  rfl
@[grind =] lemma isARCoeffs_iff {p : ℕ} {σ : ℕ → ℝ} {a : Fin p → ℝ} :
    IsARCoeffs p σ a ↔
      ∀ k : Fin p, σ (k.1 + 1) = ∑ j : Fin p, a j * σ (Int.natAbs ((k.1 : ℤ) - (j.1 : ℤ))) :=
  Iff.rfl

/-- Matrix-vector form of the Yule–Walker system. -/
theorem isARCoeffs_iff_mulVec {p : ℕ} {σ : ℕ → ℝ} {a : Fin p → ℝ} :
    IsARCoeffs p σ a ↔ (toeplitzCovMatrix p σ).mulVec a = lagCovVec p σ := by
  rw [isARCoeffs_iff, funext_iff]; refine forall_congr' fun k ↦ ?_
  simp only [Matrix.mulVec, dotProduct, toeplitzCovMatrix_apply, lagCovVec_apply]; rw [eq_comm]
  exact Iff.of_eq (congrArg (· = σ (k.1 + 1)) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))

/-- Equivalence between the Yule–Walker system `IsARCoeffs` and minimization of the mean-square
one-step-ahead linear prediction error $\mathbf{E}(X_i - \sum_{j=1}^p b_j X_{i-j})^2$ for a
mean-zero weakly stationary process. -/
theorem isARCoeffs_iff_mse_minimizer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} {p : ℕ} {a : Fin p → ℝ} (hX : IsWeaklyStationary X P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) :
    IsARCoeffs p (fun k ↦ autocovariance X P (k : ℤ)) a ↔
      ∀ (b : Fin p → ℝ) (i : ℤ),
        ∫ ω, (X i ω - ∑ j : Fin p, a j * X (i - (j.1 + 1 : ℤ)) ω) ^ 2 ∂P ≤
          ∫ ω, (X i ω - ∑ j : Fin p, b j * X (i - (j.1 + 1 : ℤ)) ω) ^ 2 ∂P := by
  have hmem_lin : ∀ (d : Fin p → ℝ) (i : ℤ),
      MemLp (fun ω ↦ ∑ j : Fin p, d j * X (i - (j.1 + 1 : ℤ)) ω) 2 P := fun d i ↦ by
    suffices ∀ s : Finset (Fin p),
        MemLp (fun ω ↦ ∑ j ∈ s, d j * X (i - (j.1 + 1 : ℤ)) ω) 2 P from this Finset.univ
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hjs ih =>
      rw [show (fun ω ↦ ∑ l ∈ insert j s, d l * X (i - (l.1 + 1 : ℤ)) ω) =
          (fun ω ↦ d j * X (i - (j.1 + 1 : ℤ)) ω) +
            (fun ω ↦ ∑ l ∈ s, d l * X (i - (l.1 + 1 : ℤ)) ω) by
        ext ω; simp [Finset.sum_insert hjs]]
      exact ((hX.memLp (i - (j.1 + 1 : ℤ))).const_mul (d j)).add ih
  have hmem_res : ∀ (d : Fin p → ℝ) (i : ℤ),
      MemLp (fun ω ↦ X i ω - ∑ j : Fin p, d j * X (i - (j.1 + 1 : ℤ)) ω) 2 P :=
    fun d i ↦ (hX.memLp i).sub (hmem_lin d i)
  let c : Fin p → ℝ := fun k ↦ autocovariance X P ((k.1 + 1 : ℕ) : ℤ) -
    ∑ j : Fin p, a j * autocovariance X P ((Int.natAbs ((k.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℤ)
  have horth_coord : ∀ (i : ℤ) (k : Fin p),
      ∫ ω, (X i ω - ∑ j : Fin p, a j * X (i - (j.1 + 1 : ℤ)) ω) *
        X (i - (k.1 + 1 : ℤ)) ω ∂P = c k := fun i k ↦ by
    have hsub_eq : (fun ω ↦ (X i ω - ∑ j : Fin p, a j * X (i - (j.1 + 1 : ℤ)) ω) *
        X (i - (k.1 + 1 : ℤ)) ω) = fun ω ↦ X i ω * X (i - (k.1 + 1 : ℤ)) ω -
          ∑ j : Fin p, a j * (X (i - (j.1 + 1 : ℤ)) ω * X (i - (k.1 + 1 : ℤ)) ω) := by
      ext ω; rw [sub_mul, Finset.sum_mul]
      exact congrArg (X i ω * X (i - (k.1 + 1 : ℤ)) ω - ·)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hint1 : Integrable (fun ω ↦ X i ω * X (i - (k.1 + 1 : ℤ)) ω) P :=
      (hX.memLp i).integrable_mul (hX.memLp _)
    have hint2 : ∀ j : Fin p, Integrable
        (fun ω ↦ a j * (X (i - (j.1 + 1 : ℤ)) ω * X (i - (k.1 + 1 : ℤ)) ω)) P :=
      fun j ↦ ((hX.memLp _).integrable_mul (hX.memLp _)).const_mul (a j)
    rw [hsub_eq, integral_sub hint1 (integrable_finsetSum _ fun j _ ↦ hint2 j),
      autocovariance_eq_integral_mul_of_integral_zero hX hmean i (k.1 + 1 : ℤ),
      integral_finsetSum _ fun j _ ↦ hint2 j]
    dsimp only [c]; rw [show ((k.1 + 1 : ℕ) : ℤ) = (k.1 : ℤ) + 1 by omega]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]; congr 1
    rw [show i - (k.1 + 1 : ℤ) = (i - (j.1 + 1 : ℤ)) - ((k.1 : ℤ) - (j.1 : ℤ)) by ring,
      autocovariance_eq_integral_mul_of_integral_zero hX hmean
        (i - (j.1 + 1 : ℤ)) ((k.1 : ℤ) - (j.1 : ℤ))]
    rcases le_total 0 ((k.1 : ℤ) - (j.1 : ℤ)) with hnn | hnp
    · exact congrArg (autocovariance X P) (Int.natAbs_of_nonneg hnn).symm
    · rw [← hX.autocovariance_neg, Int.ofNat_natAbs_of_nonpos hnp]
  have hexpand : ∀ (b : Fin p → ℝ) (i : ℤ),
      ∫ ω, (X i ω - ∑ j : Fin p, b j * X (i - (j.1 + 1 : ℤ)) ω) ^ 2 ∂P =
        ∫ ω, (X i ω - ∑ j : Fin p, a j * X (i - (j.1 + 1 : ℤ)) ω) ^ 2 ∂P +
          2 * ∑ k : Fin p, (a k - b k) * c k +
          ∫ ω, (∑ k : Fin p, (a k - b k) * X (i - (k.1 + 1 : ℤ)) ω) ^ 2 ∂P := fun b i ↦ by
    let R : Ω → ℝ := fun ω ↦ X i ω - ∑ j : Fin p, a j * X (i - (j.1 + 1 : ℤ)) ω
    let W : Ω → ℝ := fun ω ↦ ∑ k : Fin p, (a k - b k) * X (i - (k.1 + 1 : ℤ)) ω
    have hR : MemLp R 2 P := hmem_res a i
    have hW : MemLp W 2 P := hmem_lin (fun k ↦ a k - b k) i
    have hpt : (fun ω ↦ (X i ω - ∑ j : Fin p, b j * X (i - (j.1 + 1 : ℤ)) ω) ^ 2) =
        fun ω ↦ (R ω ^ 2 + 2 * (R ω * W ω)) + W ω ^ 2 := by
      ext ω
      have hlin : ∑ j : Fin p, a j * X (i - (j.1 + 1 : ℤ)) ω -
          ∑ j : Fin p, b j * X (i - (j.1 + 1 : ℤ)) ω = W ω := by
        dsimp only [W]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hdiff : X i ω - ∑ j : Fin p, b j * X (i - (j.1 + 1 : ℤ)) ω = R ω + W ω := by
        dsimp only [R]; linarith
      rw [hdiff]; ring
    have hR2 : Integrable (fun ω ↦ R ω ^ 2) P := hR.integrable_sq
    have hW2 : Integrable (fun ω ↦ W ω ^ 2) P := hW.integrable_sq
    have h2RW : Integrable (fun ω ↦ 2 * (R ω * W ω)) P := (hR.integrable_mul hW).const_mul 2
    have hR2_add : Integrable (fun ω ↦ R ω ^ 2 + 2 * (R ω * W ω)) P := hR2.add h2RW
    have hcross_term : ∀ k : Fin p,
        Integrable (fun ω ↦ (a k - b k) * (R ω * X (i - (k.1 + 1 : ℤ)) ω)) P :=
      fun k ↦ (hR.integrable_mul (hX.memLp _)).const_mul (a k - b k)
    have hcross : ∫ ω, R ω * W ω ∂P = ∑ k : Fin p, (a k - b k) * c k := by
      have hsum : (fun ω ↦ R ω * W ω) =
          fun ω ↦ ∑ k : Fin p, (a k - b k) * (R ω * X (i - (k.1 + 1 : ℤ)) ω) := by
        ext ω; dsimp only [W]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, integral_finsetSum _ fun k _ ↦ hcross_term k]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, horth_coord i k]
    rw [hpt, integral_add hR2_add hW2, integral_add hR2 h2RW, integral_const_mul, hcross]
  rw [isARCoeffs_iff]; refine ⟨fun ha b i ↦ ?_, fun hmin k ↦ sub_eq_zero.mp ?_⟩
  · have hsum0 : ∑ k : Fin p, (a k - b k) * c k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [show c k = 0 from sub_eq_zero.mpr (ha k), mul_zero]
    linarith [hexpand b i, integral_nonneg (μ := P) fun ω ↦
      sq_nonneg (∑ k : Fin p, (a k - b k) * X (i - (k.1 + 1 : ℤ)) ω)]
  · let M : ℝ := ∫ ω, X (0 - (k.1 + 1 : ℤ)) ω ^ 2 ∂P
    have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
    let t : ℝ := -c k / (M + 1); let b : Fin p → ℝ := fun j ↦ a j - if j = k then t else 0
    have hineq := hmin b 0; rw [hexpand b 0] at hineq
    have hdiff : ∀ j : Fin p, a j - b j = if j = k then t else 0 := fun j ↦ by dsimp only [b]; ring
    have hlin_t : ∑ j : Fin p, (a j - b j) * c j = t * c k := by
      simp_rw [hdiff, ite_mul, zero_mul]; simp
    have hsq_t : ∫ ω, (∑ j : Fin p, (a j - b j) * X (0 - (j.1 + 1 : ℤ)) ω) ^ 2 ∂P = t ^ 2 * M := by
      rw [show (fun ω ↦ (∑ j : Fin p, (a j - b j) * X (0 - (j.1 + 1 : ℤ)) ω) ^ 2) =
          fun ω ↦ t ^ 2 * (X (0 - (k.1 + 1 : ℤ)) ω ^ 2) by
        ext ω; simp_rw [hdiff, ite_mul, zero_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring, integral_const_mul]
    rw [hlin_t, hsq_t] at hineq; have hMp : 0 < M + 1 := by linarith
    have hquad : 0 ≤ -((c k) ^ 2 * (M + 2)) / (M + 1) ^ 2 :=
      (by linarith : 0 ≤ 2 * (t * c k) + t ^ 2 * M).trans_eq
        (by dsimp only [t]; field_simp [hMp.ne']; ring)
    have h1 := mul_nonneg hquad (sq_nonneg (M + 1))
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hMp.ne')] at h1
    exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))

/-- Existence and uniqueness of Yule–Walker AR coefficients when `toeplitzCovMatrix p σ` is
positive definite. -/
theorem existsUnique_isARCoeffs_of_posDef {p : ℕ} {σ : ℕ → ℝ}
    (hS : (toeplitzCovMatrix p σ).PosDef) : ∃! a : Fin p → ℝ, IsARCoeffs p σ a := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  refine ⟨(toeplitzCovMatrix p σ)⁻¹.mulVec (lagCovVec p σ), ?_, fun b hb ↦ ?_⟩
  · dsimp only
    rw [isARCoeffs_iff_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  · dsimp only at hb; rw [isARCoeffs_iff_mulVec] at hb
    calc b = ((toeplitzCovMatrix p σ)⁻¹ * toeplitzCovMatrix p σ).mulVec b := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (toeplitzCovMatrix p σ)⁻¹.mulVec (lagCovVec p σ) := by rw [← Matrix.mulVec_mulVec, hb]

/-- Explicit Yule–Walker solution formula under positive definiteness. -/
theorem isARCoeffs_inv_mulVec_of_posDef {p : ℕ} {σ : ℕ → ℝ}
    (hS : (toeplitzCovMatrix p σ).PosDef) :
    IsARCoeffs p σ ((toeplitzCovMatrix p σ)⁻¹.mulVec (lagCovVec p σ)) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  rw [isARCoeffs_iff_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Centered weakly stationary AR($p$) processes satisfy the Yule–Walker equations. -/
theorem isARCoeffs_of_arProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ε : ℤ → Ω → ℝ} {p : ℕ} {a : Fin p → ℝ}
    (hstat : IsWeaklyStationary X P) (hmean : ∀ i : ℤ, ∫ ω, X i ω ∂P = 0)
    (hε_lp : ∀ i : ℤ, MemLp (ε i) 2 P)
    (har : ∀ i : ℤ, X i =ᵐ[P] fun ω ↦ ε i ω + ∑ j : Fin p, a j * X (i - (j.1 + 1 : ℤ)) ω)
    (horth : ∀ (i : ℤ) (k : Fin p), ∫ ω, ε i ω * X (i - (k.1 + 1 : ℤ)) ω ∂P = 0) :
    IsARCoeffs p (fun k ↦ autocovariance X P (k : ℤ)) a := by
  intro k; dsimp only
  have hlhs := (autocovariance_eq_integral_mul_of_integral_zero hstat (hmean 0) 0
    (k.1 + 1 : ℤ)).symm
  rw [show ((k.1 + 1 : ℕ) : ℤ) = (k.1 : ℤ) + 1 by omega, hlhs]
  have hprod_ae : (fun ω ↦ X 0 ω * X (0 - ((k.1 : ℤ) + 1)) ω) =ᵐ[P]
      fun ω ↦ ε 0 ω * X (0 - ((k.1 : ℤ) + 1)) ω +
        ∑ j : Fin p, a j * (X (0 - (j.1 + 1 : ℤ)) ω * X (0 - ((k.1 : ℤ) + 1)) ω) := by
    filter_upwards [har 0] with ω hω
    rw [hω, add_mul, Finset.sum_mul]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hint_ε : Integrable (fun ω ↦ ε 0 ω * X (0 - ((k.1 : ℤ) + 1)) ω) P :=
    (hε_lp 0).integrable_mul (hstat.memLp _)
  have hint_t : ∀ j : Fin p,
      Integrable (fun ω ↦ a j * (X (0 - (j.1 + 1 : ℤ)) ω * X (0 - ((k.1 : ℤ) + 1)) ω)) P :=
    fun j ↦ ((hstat.memLp _).integrable_mul (hstat.memLp _)).const_mul (a j)
  rw [integral_congr_ae hprod_ae,
    integral_add hint_ε (integrable_finsetSum _ fun j _ ↦ hint_t j),
    horth 0 k, zero_add, integral_finsetSum _ fun j _ ↦ hint_t j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul,
    show (0 : ℤ) - ((k.1 : ℤ) + 1) = (0 - (j.1 + 1 : ℤ)) - ((k.1 : ℤ) - (j.1 : ℤ)) by ring,
    autocovariance_eq_integral_mul_of_integral_zero hstat (hmean 0)]
  rcases le_total 0 ((k.1 : ℤ) - (j.1 : ℤ)) with hnn | hnp
  · exact congrArg (a j * autocovariance X P ·) (Int.natAbs_of_nonneg hnn).symm
  · rw [← hstat.autocovariance_neg, Int.ofNat_natAbs_of_nonpos hnp]

/-- Under positive definiteness, the parameters `a` of a centered weakly stationary AR($p$) process
uniquely equal `(toeplitzCovMatrix p σ)⁻¹ *ᵥ lagCovVec p σ`. -/
theorem eq_inv_mulVec_of_arProcess_of_posDef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ε : ℤ → Ω → ℝ} {p : ℕ} {a : Fin p → ℝ}
    (hstat : IsWeaklyStationary X P) (hmean : ∀ i : ℤ, ∫ ω, X i ω ∂P = 0)
    (hS : (toeplitzCovMatrix p (fun k ↦ autocovariance X P (k : ℤ))).PosDef)
    (hε_lp : ∀ i : ℤ, MemLp (ε i) 2 P)
    (har : ∀ i : ℤ, X i =ᵐ[P] fun ω ↦ ε i ω + ∑ j : Fin p, a j * X (i - (j.1 + 1 : ℤ)) ω)
    (horth : ∀ (i : ℤ) (k : Fin p), ∫ ω, ε i ω * X (i - (k.1 + 1 : ℤ)) ω ∂P = 0) :
    IsARCoeffs p (fun k ↦ autocovariance X P (k : ℤ)) a ∧
      a = (toeplitzCovMatrix p (fun k ↦ autocovariance X P (k : ℤ)))⁻¹.mulVec
        (lagCovVec p (fun k ↦ autocovariance X P (k : ℤ))) := by
  have ha := isARCoeffs_of_arProcess hstat hmean hε_lp har horth
  obtain ⟨_, _, huniq⟩ := existsUnique_isARCoeffs_of_posDef hS
  exact ⟨ha, (huniq a ha).trans (huniq _ (isARCoeffs_inv_mulVec_of_posDef hS)).symm⟩

end YuleWalker

/-! ### Section 2: Matrix Moore–Penrose, Toeplitz Operator Norms, and AR Linearization Algebra -/

section MatrixAlgebra

/-- The Moore–Penrose pseudoinverse of `A : Matrix (Fin p) (Fin p) ℝ`, constructed via
`ContinuousLinearMap.moorePenrose` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def matrixMoorePenrose {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).moorePenrose (Submodule.isClosed_of_finiteDimensional _))
lemma matrixMoorePenrose_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    matrixMoorePenrose A = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _)) := by rfl
@[simp, grind =] lemma toEuclideanCLM_matrixMoorePenrose {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixMoorePenrose A) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) := by simp [matrixMoorePenrose_def]

/-- For an invertible square matrix `A`, `matrixMoorePenrose A` coincides with `A⁻¹`. -/
theorem matrixMoorePenrose_eq_inv_of_isUnit {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsUnit A) : matrixMoorePenrose A = A⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A; let S := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹
  have hTS : (T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ∘ₗ
      (S : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap
      (show T * S = 1 by rw [← map_mul, Matrix.mul_nonsing_inv A hdet, map_one])
  have hST : (S : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ∘ₗ
      (T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap
      (show S * T = 1 by rw [← map_mul, Matrix.nonsing_inv_mul A hdet, map_one])
  have hmp : LinearMap.IsMoorePenroseInverse
      (T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
      (S : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) :=
    ⟨by rw [← LinearMap.comp_assoc, hTS, LinearMap.id_comp],
     by rw [← LinearMap.comp_assoc, hST, LinearMap.id_comp],
     by rw [hTS]; intro _ _; rfl, by rw [hST]; intro _ _; rfl⟩
  have hSeq :=
    (T.eq_moorePenrose_iff_isMoorePenroseInverse
      (Submodule.isClosed_of_finiteDimensional _) S).mp hmp
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixMoorePenrose A) = S
  rw [toEuclideanCLM_matrixMoorePenrose, ← hSeq]

/-- Sample Yule–Walker AR($p$) estimator $\widehat{a} = \widehat{\Sigma}^\dagger \widehat{\gamma}$.
-/
noncomputable def sampleARCoeffs (X : ℤ → ℝ) (T p : ℕ) : Fin p → ℝ :=
  (matrixMoorePenrose (toeplitzCovMatrix p (sampleAutocovLag X T))).mulVec
    (lagCovVec p (sampleAutocovLag X T))
lemma sampleARCoeffs_def (X : ℤ → ℝ) (T p : ℕ) :
    sampleARCoeffs X T p =
      (matrixMoorePenrose (toeplitzCovMatrix p (sampleAutocovLag X T))).mulVec
        (lagCovVec p (sampleAutocovLag X T)) := by rfl
@[simp, grind =] lemma sampleARCoeffs_apply (X : ℤ → ℝ) (T p : ℕ) (k : Fin p) :
    sampleARCoeffs X T p k =
      ((matrixMoorePenrose (toeplitzCovMatrix p (sampleAutocovLag X T))).mulVec
        (lagCovVec p (sampleAutocovLag X T))) k := by rfl

/-- The lag-$l$ symmetric Toeplitz basis matrix $T_l$: `1` when $|j - k| = l$, `0` otherwise. -/
def toeplitzBasisMatrix (p : ℕ) (l : Fin p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ if Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) = l.1 then 1 else 0
lemma toeplitzBasisMatrix_def (p : ℕ) (l : Fin p) :
    toeplitzBasisMatrix p l =
      Matrix.of fun j k ↦ if Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) = l.1 then 1 else 0 := by rfl
@[simp, grind =] lemma toeplitzBasisMatrix_apply (p : ℕ) (l j k : Fin p) :
    toeplitzBasisMatrix p l j k = if Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) = l.1 then 1 else 0 := by
  rfl

/-- The lag-$0$ Toeplitz basis matrix equals the identity matrix. -/
lemma toeplitzBasisMatrix_zero {p : ℕ} (hp : 0 < p) : toeplitzBasisMatrix p ⟨0, hp⟩ = 1 := by
  ext j k; simp only [toeplitzBasisMatrix_apply, Matrix.one_apply, Int.natAbs_eq_zero,
    sub_eq_zero, Nat.cast_inj, Fin.ext_iff]

/-- Basis decomposition of any symmetric Toeplitz covariance matrix. -/
theorem toeplitzCovMatrix_eq_sum (p : ℕ) (σ : ℕ → ℝ) :
    toeplitzCovMatrix p σ = ∑ l : Fin p, σ l.1 • toeplitzBasisMatrix p l := by
  ext j k
  simp only [toeplitzCovMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    toeplitzBasisMatrix_apply, mul_ite, mul_one, mul_zero]
  let l₀ : Fin p := ⟨Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)), by omega⟩
  rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ by
    simp [show Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) ≠ l.1 from fun h ↦ hl (Fin.ext h.symm)])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [l₀]

/-- Column $\mathbf{b}_k$ ($k = 0, \dots, p$) of the AR($p$) linearization matrix. -/
def arLinearizationCol (p : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) (γ : Fin p → ℝ)
    (k : Fin (p + 1)) : Fin p → ℝ :=
  if hk0 : k.1 = 0 then -(M * M).mulVec γ
  else if hkp : k.1 < p then
    M.mulVec (Pi.single ⟨k.1 - 1, by omega⟩ 1) -
      (M * toeplitzBasisMatrix p ⟨k.1, hkp⟩ * M).mulVec γ
  else M.mulVec (Pi.single ⟨p - 1, by omega⟩ 1)
lemma arLinearizationCol_def (p : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) (γ : Fin p → ℝ)
    (k : Fin (p + 1)) :
    arLinearizationCol p M γ k =
      if hk0 : k.1 = 0 then -(M * M).mulVec γ
      else if hkp : k.1 < p then
        M.mulVec (Pi.single ⟨k.1 - 1, by omega⟩ 1) -
          (M * toeplitzBasisMatrix p ⟨k.1, hkp⟩ * M).mulVec γ
      else M.mulVec (Pi.single ⟨p - 1, by omega⟩ 1) := by rfl
@[simp, grind =] lemma arLinearizationCol_zero (p : ℕ) (M : Matrix (Fin p) (Fin p) ℝ)
    (γ : Fin p → ℝ) : arLinearizationCol p M γ 0 = -(M * M).mulVec γ := by
  simp [arLinearizationCol_def]
/-- Evaluation of `arLinearizationCol` at interior indices `0 < k < p`. -/
lemma arLinearizationCol_mid (p : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) (γ : Fin p → ℝ)
    {k : Fin (p + 1)} (hk0 : k.1 ≠ 0) (hkp : k.1 < p) :
    arLinearizationCol p M γ k = M.mulVec (Pi.single ⟨k.1 - 1, by omega⟩ 1) -
      (M * toeplitzBasisMatrix p ⟨k.1, hkp⟩ * M).mulVec γ := by
  simp [arLinearizationCol_def, hk0, hkp]
@[simp, grind =] lemma arLinearizationCol_last {p : ℕ} (hp : 1 ≤ p) (M : Matrix (Fin p) (Fin p) ℝ)
    (γ : Fin p → ℝ) :
    arLinearizationCol p M γ (Fin.last p) = M.mulVec (Pi.single ⟨p - 1, by omega⟩ 1) := by
  have hne : p ≠ 0 := by omega
  simp only [arLinearizationCol_def, Fin.val_last, hne, ↓reduceDIte, lt_self_iff_false]

/-- Exact AR($p$) linearization identity: for `p ≥ 1`,
`M *ᵥ lagCovVec p δ - (M * toeplitzCovMatrix p δ * M) *ᵥ γ = ∑ k : Fin (p + 1), δ k • b_k`. -/
theorem arLinearization_eq_sum {p : ℕ} (hp : 1 ≤ p) (M : Matrix (Fin p) (Fin p) ℝ)
    (γ : Fin p → ℝ) (δ : ℕ → ℝ) :
    M.mulVec (lagCovVec p δ) - (M * toeplitzCovMatrix p δ * M).mulVec γ =
      ∑ k : Fin (p + 1), δ k.1 • arLinearizationCol p M γ k := by
  have hlag : M.mulVec (lagCovVec p δ) =
      ∑ k : Fin (p + 1), if hk : k.1 = 0 then (0 : Fin p → ℝ)
        else δ k.1 • M.mulVec (Pi.single ⟨k.1 - 1, by omega⟩ 1) := by
    have hvec : lagCovVec p δ = ∑ j : Fin p, δ (j.1 + 1) • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul]; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Nat.succ_ne_zero,
      Nat.add_sub_cancel, Fin.eta]
  have htoep : (M * toeplitzCovMatrix p δ * M).mulVec γ =
      ∑ k : Fin (p + 1), if hk : k.1 < p then
        δ k.1 • (M * toeplitzBasisMatrix p ⟨k.1, hk⟩ * M).mulVec γ else 0 := by
    rw [toeplitzCovMatrix_eq_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec]; rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false,
      add_zero]
  rw [hlag, htoep, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk0 : k.1 = 0
  · have h0lt : 0 < p := by omega
    simp only [hk0, ↓reduceDIte, h0lt, zero_sub, toeplitzBasisMatrix_zero h0lt, Matrix.mul_one,
      arLinearizationCol_def, smul_neg]
  · by_cases hkp : k.1 < p
    · simp only [hk0, ↓reduceDIte, hkp, arLinearizationCol_def, smul_sub]
    · have hidx : (⟨k.1 - 1, by omega⟩ : Fin p) = ⟨p - 1, by omega⟩ :=
        Fin.ext (show k.1 - 1 = p - 1 by omega)
      simp only [hk0, ↓reduceDIte, hkp, sub_zero, arLinearizationCol_def, hidx]

private lemma opNorm_toEuclideanCLM_shift_le (p l : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.of fun j k : Fin p ↦ if k.1 = j.1 + l then (1 : ℝ) else 0)‖ ≤ 1 := by
  set U : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun j k : Fin p ↦ if k.1 = j.1 + l then (1 : ℝ) else 0
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hentry : ∀ j : Fin p, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) U v) j‖ ^ 2 =
      if h : j.1 + l < p then ‖v ⟨j.1 + l, h⟩‖ ^ 2 else 0 := fun j ↦ by
    change ‖(U.mulVec v.ofLp) j‖ ^ 2 = _
    simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases h : j.1 + l < p
    · rw [Finset.sum_eq_single ⟨j.1 + l, h⟩
        (fun k _ hk ↦ by simp [show k.1 ≠ j.1 + l from fun heq ↦ hk (Fin.ext heq)])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp [h]
    · rw [Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 ≠ j.1 + l by omega]]; simp [h]
  simp_rw [hentry]
  let f : Fin p → Fin p := fun j ↦ if h : j.1 + l < p then ⟨j.1 + l, h⟩ else j
  calc ∑ j : Fin p, (if h : j.1 + l < p then ‖v ⟨j.1 + l, h⟩‖ ^ 2 else 0)
      = ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 + l < p), ‖v (f j)‖ ^ 2 := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [f]; by_cases h : j.1 + l < p <;> simp [h]
    _ = ∑ k ∈ (Finset.univ.filter (fun j : Fin p ↦ j.1 + l < p)).image f, ‖v k‖ ^ 2 := by
        symm; refine Finset.sum_image fun a ha b hb hab ↦ ?_
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        simp only [f, ha', hb', ↓reduceDIte, Fin.mk.injEq] at hab; exact Fin.ext (by omega)
    _ ≤ ∑ k : Fin p, ‖v k‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Operator norm bound for every symmetric Toeplitz basis matrix: `‖T_l‖₂ ≤ 2`. -/
theorem opNorm_toEuclideanCLM_toeplitzBasisMatrix_le (p : ℕ) (l : Fin p) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (toeplitzBasisMatrix p l)‖ ≤ 2 := by
  by_cases hl : l.1 = 0
  · have hT0 : toeplitzBasisMatrix p l = 1 := by
      convert toeplitzBasisMatrix_zero (Nat.pos_of_ne_zero (by omega : p ≠ 0)) using 2
      exact Fin.ext hl
    rw [hT0, map_one]
    exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin p))).trans
      (by norm_num)
  · let U : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.of fun j k : Fin p ↦ if k.1 = j.1 + l.1 then (1 : ℝ) else 0
    have hdecomp : toeplitzBasisMatrix p l = U + Uᴴ := by
      ext j k
      simp only [toeplitzBasisMatrix_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
        star_trivial, U, Matrix.of_apply]
      by_cases h1 : k.1 = j.1 + l.1
      · have hne : j.1 ≠ j.1 + l.1 + l.1 := by omega
        rw [ite_eq_left (by omega : Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) = l.1)]; simp [h1, hne]
      · by_cases h2 : j.1 = k.1 + l.1
        · have hne : k.1 ≠ k.1 + l.1 + l.1 := by omega
          rw [ite_eq_left (by omega : Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) = l.1)]; simp [h2, hne]
        · have habs : Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) ≠ l.1 := by omega
          simp [h1, h2, habs]
    have hU := opNorm_toEuclideanCLM_shift_le p l.1
    have hUh : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Uᴴ‖ ≤ 1 := by
      rwa [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_conjTranspose,
        ← Matrix.l2_opNorm_toEuclideanCLM]
    rw [hdecomp, map_add]; exact (norm_add_le _ _).trans (by linarith)

/-- Schur's-test $L^2$ operator-norm bound for symmetric Toeplitz covariance matrices:
`‖Matrix.toEuclideanCLM (toeplitzCovMatrix p δ)‖ ≤ 2 * ∑ l : Fin p, |δ l.1|`. -/
theorem opNorm_toEuclideanCLM_toeplitzCovMatrix_le (p : ℕ) (δ : ℕ → ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (toeplitzCovMatrix p δ)‖ ≤ 2 * ∑ l : Fin p, |δ l.1| := by
  rw [toeplitzCovMatrix_eq_sum, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm 2 |δ l.1|]
  exact mul_le_mul_of_nonneg_left (opNorm_toEuclideanCLM_toeplitzBasisMatrix_le p l) (abs_nonneg _)

/-- Bridge from a uniform lower bound `c` on the eigenvalues of a real symmetric matrix `A` to
quadratic-form coercivity `c * ‖v‖ ^ 2 ≤ ⟪v, toEuclideanCLM A v⟫`. -/
theorem inner_toEuclideanCLM_ge_of_eigenvalues_ge {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (heig : ∀ i : Fin p, c ≤ hA.eigenvalues i)
    (v : EuclideanSpace ℝ (Fin p)) :
    c * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ := by
  let b := hA.eigenvectorBasis
  have hv : v = ∑ i : Fin p, ⟪b i, v⟫ • b i := (b.sum_repr' v).symm
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin p, ⟪b i, v⟫ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right v).symm
  have hAb : ∀ i : Fin p, Matrix.toEuclideanCLM (𝕜 := ℝ) A (b i) = hA.eigenvalues i • b i :=
    fun i ↦ WithLp.ofLp_injective 2 <| by
      rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]; exact hA.mulVec_eigenvectorBasis i
  have hAv : Matrix.toEuclideanCLM (𝕜 := ℝ) A v =
      ∑ i : Fin p, (hA.eigenvalues i * ⟪b i, v⟫) • b i := by
    conv_lhs => rw [hv]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hAb i, smul_smul, mul_comm]
  have hinner : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ =
      ∑ i : Fin p, hA.eigenvalues i * ⟪b i, v⟫ ^ 2 := by
    rw [show ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ =
        ⟪∑ i : Fin p, ⟪b i, v⟫ • b i, ∑ i : Fin p, (hA.eigenvalues i * ⟪b i, v⟫) • b i⟫ by
      rw [← hv, ← hAv], sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i
      (fun j _ hji ↦ by
        rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hji.symm, mul_zero, mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim), inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow, mul_one]; ring
  rw [hinner, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i) (sq_nonneg _)

/-- A real symmetric matrix `A` satisfying `c * ‖v‖ ^ 2 ≤ ⟪v, toEuclideanCLM A v⟫` (`0 < c`) is
positive definite, invertible, and satisfies `‖toEuclideanCLM A⁻¹‖ ≤ c⁻¹`. -/
theorem posDef_isUnit_opNorm_inv_le_of_coercive {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : EuclideanSpace ℝ (Fin p),
      c * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫) :
    A.PosDef ∧ IsUnit A ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ ≤ c⁻¹ := by
  have hpos : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hA, fun x hx ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h ↦ hx (by simpa [v] using congrArg WithLp.ofLp h)
    have h1 : 0 < c * ‖v‖ ^ 2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv))
    have h2 : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ = star x ⬝ᵥ A.mulVec x := by
      rw [Matrix.inner_toEuclideanCLM]; simp [v]
    linarith [hcoerc v]
  have hunit : IsUnit A := hpos.isUnit
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  refine ⟨hpos, hunit, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun w ↦ ?_⟩
  let v := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ w
  have hAv : Matrix.toEuclideanCLM (𝕜 := ℝ) A v = w := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) A * Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) w = w
    rw [← map_mul, Matrix.mul_nonsing_inv A hdet, map_one, one_apply_eq_self]
  have hle : c * ‖v‖ ^ 2 ≤ ‖v‖ * ‖w‖ := (hcoerc v).trans (hAv ▸ real_inner_le_norm v w)
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]; positivity
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    exact (show ‖v‖ = c⁻¹ * (c * ‖v‖) by field_simp [hc.ne']).trans_le
      (mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hc.le))

/-- Exact second-order matrix inverse perturbation theorem. -/
theorem isUnit_and_opNorm_inv_perturbation_le {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hB : IsUnit B)
    (hsmall : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B)‖ ≤
      1 / 2) :
    IsUnit A ∧ matrixMoorePenrose A = A⁻¹ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ ≤ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹‖ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹ - B⁻¹)‖ ≤
        2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹‖ ^ 2 *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B)‖ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹ - B⁻¹ + B⁻¹ * (A - B) * B⁻¹)‖ ≤
        2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹‖ ^ 3 *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B)‖ ^ 2 := by
  have hdetB := (Matrix.isUnit_iff_isUnit_det B).mp hB
  let M := Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹; let E := Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B)
  have hA_inj : Function.Injective A.mulVec := fun x y hxy ↦ by
    let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (x - y)
    have hAv : Matrix.toEuclideanCLM (𝕜 := ℝ) A v = 0 := WithLp.ofLp_injective 2 <| by simp [v, hxy]
    have hident : v + M (E v) = 0 := by
      have hdecomp : B⁻¹ * A = 1 + B⁻¹ * (A - B) := by
        rw [Matrix.mul_sub, Matrix.nonsing_inv_mul B hdetB, add_sub_cancel]
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (B⁻¹ * A) v = 0 := by
        rw [map_mul]; change M (Matrix.toEuclideanCLM (𝕜 := ℝ) A v) = 0; rw [hAv, map_zero]
      rw [hdecomp, map_add, map_one, map_mul] at h1; simpa [M, E] using h1
    have hv_eq : v = -(M (E v)) := eq_neg_of_add_eq_zero_left hident
    have hv_le : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
      have h1 : ‖v‖ = ‖M (E v)‖ := by conv_lhs => rw [hv_eq]; rw [norm_neg]
      have hME : ‖M (E v)‖ ≤ (‖M‖ * ‖E‖) * ‖v‖ := by
        rw [mul_assoc]
        exact (M.le_opNorm (E v)).trans (mul_le_mul_of_nonneg_left (E.le_opNorm v) (norm_nonneg M))
      exact h1.trans_le (hME.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)))
    have hv0 : v = 0 := norm_eq_zero.mp (by linarith [norm_nonneg v])
    exact sub_eq_zero.mp (by simpa [v] using congrArg WithLp.ofLp hv0)
  have hA : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hA_inj
  have hdetA := (Matrix.isUnit_iff_isUnit_det A).mp hA; let N := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹
  have hres : A⁻¹ - B⁻¹ = -(B⁻¹ * (A - B) * A⁻¹) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdetA,
      Matrix.mul_one, Matrix.nonsing_inv_mul B hdetB, Matrix.one_mul, neg_sub]
  have hop3 : ∀ X Y Z : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p),
      ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := fun X Y Z ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg Z))
  have hN_le : ‖N‖ ≤ 2 * ‖M‖ := by
    have hN_eq : N = M - M * E * N := by
      have hAeq : A⁻¹ = B⁻¹ - B⁻¹ * (A - B) * A⁻¹ := by
        have h := congrArg (· + B⁻¹) hres; simpa [sub_eq_add_neg, add_comm] using h
      simpa [N, M, E, map_sub, map_mul] using congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ)) hAeq
    have htri : ‖N‖ ≤ ‖M‖ + (1 / 2) * ‖N‖ := by
      calc ‖N‖ = ‖M - M * E * N‖ := by conv_lhs => rw [hN_eq]
        _ ≤ ‖M‖ + ‖M * E * N‖ := norm_sub_le _ _
        _ ≤ ‖M‖ + ‖M‖ * ‖E‖ * ‖N‖ := by gcongr; exact hop3 M E N
        _ ≤ ‖M‖ + (1 / 2) * ‖N‖ := by gcongr
    linarith
  have hdiff1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹ - B⁻¹)‖ ≤ 2 * ‖M‖ ^ 2 * ‖E‖ := by
    rw [hres, map_neg, norm_neg, map_mul, map_mul]
    exact ((hop3 M E N).trans (mul_le_mul_of_nonneg_left hN_le
      (mul_nonneg (norm_nonneg M) (norm_nonneg E)))).trans_eq (by ring)
  have hdiff2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹ - B⁻¹ + B⁻¹ * (A - B) * B⁻¹)‖ ≤
      2 * ‖M‖ ^ 3 * ‖E‖ ^ 2 := by
    rw [show A⁻¹ - B⁻¹ + B⁻¹ * (A - B) * B⁻¹ = -(B⁻¹ * (A - B) * (A⁻¹ - B⁻¹)) by
        rw [Matrix.mul_sub (B⁻¹ * (A - B)) A⁻¹ B⁻¹, neg_sub, hres]; abel,
      map_neg, norm_neg, map_mul, map_mul]
    exact ((hop3 _ _ _).trans (mul_le_mul_of_nonneg_left hdiff1
      (mul_nonneg (norm_nonneg M) (norm_nonneg E)))).trans_eq (by ring)
  exact ⟨hA, matrixMoorePenrose_eq_inv_of_isUnit hA, hN_le, hdiff1, hdiff2⟩

private lemma norm_toLp_mulVec_le {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    ‖WithLp.toLp 2 (A.mulVec x)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖WithLp.toLp 2 x‖ := by
  rw [← Matrix.toEuclideanCLM_toLp]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 x)

/-- Second-order AR coefficient linearization error bound. -/
theorem norm_mulVec_sub_linearization_le {p : ℕ} (Mhat M E : Matrix (Fin p) (Fin p) ℝ)
    (γhat γ : Fin p → ℝ) :
    ‖(Mhat.mulVec γhat - M.mulVec γ) - (M.mulVec (γhat - γ) - (M * E * M).mulVec γ)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mhat - M)‖ * ‖WithLp.toLp 2 (γhat - γ)‖ +
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mhat - M + M * E * M)‖ * ‖WithLp.toLp 2 γ‖ := by
  have halg : (Mhat.mulVec γhat - M.mulVec γ) - (M.mulVec (γhat - γ) - (M * E * M).mulVec γ) =
      (Mhat - M).mulVec (γhat - γ) + (Mhat - M + M * E * M).mulVec γ := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub]; abel
  refine ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    PiLp.norm_apply_le (WithLp.toLp 2 _) i).trans ?_
  rw [halg, WithLp.toLp_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_toLp_mulVec_le _ _) (norm_toLp_mulVec_le _ _))

private lemma norm_toLp_triple_mulVec_sub_le {p : ℕ} (Mhat M T : Matrix (Fin p) (Fin p) ℝ)
    (γhat γ : Fin p → ℝ) :
    ‖WithLp.toLp 2 ((Mhat * T * Mhat).mulVec γhat - (M * T * M).mulVec γ)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ *
        ((‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mhat - M)‖) ^ 2 *
            (‖WithLp.toLp 2 γ‖ + ‖WithLp.toLp 2 (γhat - γ)‖) -
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 * ‖WithLp.toLp 2 γ‖) := by
  let Δ := Mhat - M; let δ := γhat - γ
  have hexpand : (Mhat * T * Mhat).mulVec γhat - (M * T * M).mulVec γ =
      (Δ * T * M).mulVec γ + (M * T * Δ).mulVec γ + (Δ * T * Δ).mulVec γ +
      (M * T * M).mulVec δ + (Δ * T * M).mulVec δ + (M * T * Δ).mulVec δ +
      (Δ * T * Δ).mulVec δ := by
    rw [show Mhat = M + Δ by dsimp only [Δ]; abel, show γhat = γ + δ by dsimp only [δ]; abel]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_mulVec, Matrix.mulVec_add]; abel
  have htr : ∀ (A B : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ),
      ‖WithLp.toLp 2 ((A * T * B).mulVec v)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * ‖WithLp.toLp 2 v‖) := fun A B v ↦ by
    refine (norm_toLp_mulVec_le (A * T * B) v).trans ?_
    have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * T * B)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
      rw [map_mul, map_mul]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    have := mul_le_mul_of_nonneg_right hop (norm_nonneg (WithLp.toLp 2 v)); linarith
  rw [hexpand]; simp only [WithLp.toLp_add]
  grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le]
  linarith [htr Δ M γ, htr M Δ γ, htr Δ Δ γ, htr M M δ, htr Δ M δ, htr M Δ δ, htr Δ Δ δ]

/-- Uniform Euclidean perturbation bound on `arLinearizationCol`. -/
theorem norm_arLinearizationCol_sub_le {p : ℕ} (Mhat M : Matrix (Fin p) (Fin p) ℝ)
    (γhat γ : Fin p → ℝ) (k : Fin (p + 1)) :
    ‖WithLp.toLp 2 (arLinearizationCol p Mhat γhat k - arLinearizationCol p M γ k)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mhat - M)‖ +
        2 * ((‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ +
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mhat - M)‖) ^ 2 *
            (‖WithLp.toLp 2 γ‖ + ‖WithLp.toLp 2 (γhat - γ)‖) -
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 * ‖WithLp.toLp 2 γ‖) := by
  let m := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖; let d := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mhat - M)‖
  let g := ‖WithLp.toLp 2 γ‖; let e := ‖WithLp.toLp 2 (γhat - γ)‖
  have hpoly : 0 ≤ (m + d) ^ 2 * (g + e) - m ^ 2 * g := by
    rw [show (m + d) ^ 2 * (g + e) - m ^ 2 * g =
        2 * m * d * g + d ^ 2 * g + m ^ 2 * e + 2 * m * d * e + d ^ 2 * e by ring]; positivity
  have hsingle : ∀ i : Fin p,
      ‖WithLp.toLp 2 (Mhat.mulVec (Pi.single i (1 : ℝ)) - M.mulVec (Pi.single i (1 : ℝ)))‖ ≤ d :=
    fun i ↦ by
      rw [← Matrix.sub_mulVec]
      have hu : ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin p → ℝ)‖ = 1 := by simp
      simpa [d, hu] using norm_toLp_mulVec_le (Mhat - M) (Pi.single i (1 : ℝ))
  rw [arLinearizationCol_def, arLinearizationCol_def]; split_ifs with hk0 hkp
  · rw [show -(Mhat * Mhat).mulVec γhat - -(M * M).mulVec γ =
        -((Mhat * 1 * Mhat).mulVec γhat - (M * 1 * M).mulVec γ) by simp; abel,
      WithLp.toLp_neg, norm_neg]
    have hone : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := by
      rw [map_one]; exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin p))
    have h1 := (norm_toLp_triple_mulVec_sub_le Mhat M 1 γhat γ).trans
      (mul_le_of_le_one_left hpoly hone)
    linarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (Mhat - M))]
  · let i : Fin p := ⟨k.1 - 1, by omega⟩; let T := toeplitzBasisMatrix p ⟨k.1, hkp⟩
    rw [show (Mhat.mulVec (Pi.single i (1 : ℝ)) - (Mhat * T * Mhat).mulVec γhat) -
        (M.mulVec (Pi.single i (1 : ℝ)) - (M * T * M).mulVec γ) =
        (Mhat.mulVec (Pi.single i (1 : ℝ)) - M.mulVec (Pi.single i (1 : ℝ))) -
        ((Mhat * T * Mhat).mulVec γhat - (M * T * M).mulVec γ) by abel, WithLp.toLp_sub]
    have htri := norm_sub_le
      (WithLp.toLp 2 (Mhat.mulVec (Pi.single i (1 : ℝ)) - M.mulVec (Pi.single i (1 : ℝ))))
      (WithLp.toLp 2 ((Mhat * T * Mhat).mulVec γhat - (M * T * M).mulVec γ))
    have htr := (norm_toLp_triple_mulVec_sub_le Mhat M T γhat γ).trans
      (mul_le_mul_of_nonneg_right (opNorm_toEuclideanCLM_toeplitzBasisMatrix_le p ⟨k.1, hkp⟩) hpoly)
    linarith [hsingle i]
  · linarith [hsingle ⟨p - 1, by omega⟩]

/-- Nontrivial `Fin 2` witness for Yule–Walker AR coefficients and `matrixMoorePenrose`: AR(1)
autocovariance `σ k = (1 / 2) ^ k` yields `PosDef`, unique Yule–Walker coefficients
`a = ![1 / 2, 0]`, and `matrixMoorePenrose` equals the inverse on invertible matrices and fixes the
singular rank-1 projection `P`. -/
theorem exists_nontrivial_ar_and_moorePenrose_witness_finTwo :
    ∃ (σ : ℕ → ℝ) (a : Fin 2 → ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ),
      (toeplitzCovMatrix 2 σ).PosDef ∧ IsARCoeffs 2 σ a ∧ ¬ IsARCoeffs 2 σ 0 ∧
      matrixMoorePenrose (toeplitzCovMatrix 2 σ) = (toeplitzCovMatrix 2 σ)⁻¹ ∧
      ¬ IsUnit P ∧ matrixMoorePenrose P = P := by
  let σ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let a : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) else 0
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hS_pos : (toeplitzCovMatrix 2 σ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_toeplitzCovMatrix 2 σ, fun x hx ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, toeplitzCovMatrix_apply,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_self, Int.natAbs_zero,
      zero_sub, Int.natAbs_neg, Int.natAbs_one, sub_zero, σ, pow_zero, pow_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rw [show x 0 * (1 * x 0 + 1 / 2 * x 1) + x 1 * (1 / 2 * x 0 + 1 * x 1) =
        (x 0 + x 1 / 2) ^ 2 + 3 / 4 * x 1 ^ 2 by ring]
    rcases hne with h0 | h1
    · by_cases hx1 : x 1 = 0
      · rw [hx1]; norm_num; exact sq_pos_of_ne_zero h0
      · linarith [sq_nonneg (x 0 + x 1 / 2), show (0 : ℝ) < 3 / 4 * x 1 ^ 2 by positivity]
    · linarith [sq_nonneg (x 0 + x 1 / 2), show (0 : ℝ) < 3 / 4 * x 1 ^ 2 by positivity]
  have ha : IsARCoeffs 2 σ a := fun k ↦ by fin_cases k <;> simp [σ, a]; norm_num
  have hnot0 : ¬ IsARCoeffs 2 σ 0 := fun h0 ↦ by have h := h0 0; simp [σ] at h
  have hP_not_unit : ¬ IsUnit P := fun hU ↦
    ((Matrix.isUnit_iff_isUnit_det P).mp hU).ne_zero (by simp [Matrix.det_fin_two, P])
  have hmp_P : matrixMoorePenrose P = P := by
    let E := EuclideanSpace ℝ (Fin 2); let T : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) P
    have hPP : P * P = P := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, P]
    have hTT : (T : E →ₗ[ℝ] E) ∘ₗ (T : E →ₗ[ℝ] E) = (T : E →ₗ[ℝ] E) :=
      congrArg ContinuousLinearMap.toLinearMap (show T * T = T by rw [← map_mul, hPP])
    have hsymm : (T : E →ₗ[ℝ] E).IsSymmetric := fun x y ↦ by
      change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) P x, y⟫ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) P y⟫
      rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, P]; ring
    have hmp : LinearMap.IsMoorePenroseInverse (T : E →ₗ[ℝ] E) (T : E →ₗ[ℝ] E) :=
      ⟨by rw [hTT, hTT], by rw [hTT, hTT], by rw [hTT]; exact hsymm, by rw [hTT]; exact hsymm⟩
    apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixMoorePenrose P) = T
    rw [toEuclideanCLM_matrixMoorePenrose]
    exact ((T.eq_moorePenrose_iff_isMoorePenroseInverse _ T).mp hmp).symm
  exact ⟨σ, a, P, hS_pos, ha, hnot0, matrixMoorePenrose_eq_inv_of_isUnit hS_pos.isUnit,
    hP_not_unit, hmp_P⟩

end MatrixAlgebra

end Papers.arxiv_2110_14067
