/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan O. Bauer, "Correlation Based Principal
   Loading Analysis", arXiv:2102.09912 (v1), https://arxiv.org/abs/2102.09912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.Whitening.Basic
public import PaperLib.Statistics.Whitening.Procedures
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Moments.Covariance

/-!
# Core Definitions and Canonical Carrier Bridges for Principal Loading Analysis

Formalizes the setup and foundational definitions from Section 2 (``) and Section 3.2
(``) of Jan O. Bauer, *"Correlation Based Principal Loading Analysis"*
(`arXiv:2102.09912v1`), grounded directly in canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Matrix.covToCorr`, `Matrix.IsSortedEigenDecomp`, `ProbabilityTheory.vecCov`,
`ProbabilityTheory.IsVecUncorrelated`, `ProbabilityTheory.pearsonCorr`, `TauCeti.covMatrix`, and
`Matrix.sampleCovariance`):

1. **Perturbed population and sample covariance matrices (`s:setup`)**: `perturbedCov`
   ($\tilde{\bm{\Sigma}} = \bm{\Sigma} + \mathbf{E}$), `samplePerturbedCov`
   ($\hat{\tilde{\bm{\Sigma}}} = \bm{\Sigma} + \mathbf{E} + \mathbf{H}_N$), and sparse perturbation
   predicate `IsSparsePerturb` ($\varepsilon_{i,j} \neq 0 \Rightarrow \sigma_{i,j} = 0$).
2. **Sorted eigendecompositions and correlation bridges**: column eigenvector accessor `eigCol`,
   orthonormality/eigenpair/trace API for `Matrix.IsSortedEigenDecomp`, entrywise identification of
   `Matrix.covToCorr (vecCov P X)` and `Matrix.covToCorr (TauCeti.covMatrix μ)` with
   `ProbabilityTheory.pearsonCorr`, and exact realization of every positive-definite matrix as a
   `Matrix.sampleCovariance`.
3. **Uncorrelatedness and Definition 2.1 ($\varepsilon$-uncorrelatedness)**: `IsBlockUncorrelated`
   bridged to `ProbabilityTheory.IsVecUncorrelated`, `IsEpsUncorrelated`, and exact additivity
   equivalence.
4. **Discard index pairs and block partitions**: `IsDiscardIndexPair` ($(\mathcal{D}, \Delta)$ with
   $1 \le \lvert\mathcal{D}\rvert = \lvert\Delta\rvert < M$), `IsBlockDiagMatrix`, `IsEpsBlockDiag`,
   `blockIndices`, and `multiBlockIndices`.

## Main declarations

* `Papers.arxiv_2102_09912.perturbedCov`, `Papers.arxiv_2102_09912.samplePerturbedCov`,
  `Papers.arxiv_2102_09912.IsSparsePerturb`
* `Papers.arxiv_2102_09912.eigCol`, `Papers.arxiv_2102_09912.covToCorr_vecCov_apply`,
  `Papers.arxiv_2102_09912.covToCorr_covMatrix_apply`,
  `Papers.arxiv_2102_09912.posDef_eq_sampleCovariance`
* `Papers.arxiv_2102_09912.IsBlockUncorrelated`, `Papers.arxiv_2102_09912.IsEpsUncorrelated`
* `Papers.arxiv_2102_09912.IsDiscardIndexPair`, `Papers.arxiv_2102_09912.IsBlockDiagMatrix`,
  `Papers.arxiv_2102_09912.IsEpsBlockDiag`, `Papers.arxiv_2102_09912.blockIndices`,
  `Papers.arxiv_2102_09912.multiBlockIndices`

## Source correspondence

`CorrPLA.tex` (`arXiv:2102.09912v1`):
* Section 2 (``, ``, Definition at L97–99): `perturbedCov`,
  `samplePerturbedCov`, `IsSparsePerturb`, `eigCol`, `IsBlockUncorrelated`, `IsEpsUncorrelated`,
  `IsDiscardIndexPair`.
* Section 3.2 (``, ``): `IsBlockDiagMatrix`,
  `IsEpsBlockDiag`, `blockIndices`, `multiBlockIndices`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_09912

open Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Perturbed Covariance Matrices and Sparse Perturbations -/

section SetupMatrices

variable {ι : Type*}

/-- Population perturbed covariance matrix $\tilde{\bm{\Sigma}} = \bm{\Sigma} + \mathbf{E}$. -/
def perturbedCov (Sigma Eps : Matrix ι ι ℝ) : Matrix ι ι ℝ := Sigma + Eps

/-- Definitional expansion of `perturbedCov`. -/
theorem perturbedCov_def (Sigma Eps : Matrix ι ι ℝ) : perturbedCov Sigma Eps = Sigma + Eps := by
  rfl

@[simp, grind =]
theorem perturbedCov_apply (Sigma Eps : Matrix ι ι ℝ) (i j : ι) :
    perturbedCov Sigma Eps i j = Sigma i j + Eps i j := by
  rfl

/-- Symmetry of $\tilde{\bm{\Sigma}} = \bm{\Sigma} + \mathbf{E}$ when both summands are
symmetric. -/
theorem isHermitian_perturbedCov {Sigma Eps : Matrix ι ι ℝ}
    (hSigma : Sigma.IsHermitian) (hEps : Eps.IsHermitian) :
    (perturbedCov Sigma Eps).IsHermitian := by
  rw [perturbedCov_def]
  exact hSigma.add hEps

/-- Positive semidefiniteness of $\tilde{\bm{\Sigma}} = \bm{\Sigma} + \mathbf{E}$ for positive
semidefinite summands. -/
theorem posSemidef_perturbedCov {Sigma Eps : Matrix ι ι ℝ}
    (hSigma : Sigma.PosSemidef) (hEps : Eps.PosSemidef) :
    (perturbedCov Sigma Eps).PosSemidef := by
  rw [perturbedCov_def]
  exact hSigma.add hEps

/-- Sample perturbed covariance matrix
$\hat{\tilde{\bm{\Sigma}}} = \bm{\Sigma} + \mathbf{E} + \mathbf{H}_N$. -/
def samplePerturbedCov (Sigma Eps Eta : Matrix ι ι ℝ) : Matrix ι ι ℝ := Sigma + Eps + Eta

/-- Definitional expansion of `samplePerturbedCov`. -/
theorem samplePerturbedCov_def (Sigma Eps Eta : Matrix ι ι ℝ) :
    samplePerturbedCov Sigma Eps Eta = Sigma + Eps + Eta := by
  rfl

@[simp, grind =]
theorem samplePerturbedCov_apply (Sigma Eps Eta : Matrix ι ι ℝ) (i j : ι) :
    samplePerturbedCov Sigma Eps Eta i j = Sigma i j + Eps i j + Eta i j := by
  rfl

/-- Decomposition $\hat{\tilde{\bm{\Sigma}}} = \tilde{\bm{\Sigma}} + \mathbf{H}_N$. -/
theorem samplePerturbedCov_eq_perturbedCov_add (Sigma Eps Eta : Matrix ι ι ℝ) :
    samplePerturbedCov Sigma Eps Eta = perturbedCov Sigma Eps + Eta := by
  rw [samplePerturbedCov_def, perturbedCov_def]

/-- Symmetry of $\hat{\tilde{\bm{\Sigma}}} = \bm{\Sigma} + \mathbf{E} + \mathbf{H}_N$. -/
theorem isHermitian_samplePerturbedCov {Sigma Eps Eta : Matrix ι ι ℝ}
    (hSigma : Sigma.IsHermitian) (hEps : Eps.IsHermitian) (hEta : Eta.IsHermitian) :
    (samplePerturbedCov Sigma Eps Eta).IsHermitian := by
  rw [samplePerturbedCov_eq_perturbedCov_add]
  exact (isHermitian_perturbedCov hSigma hEps).add hEta

/-- Sparsity support condition $\varepsilon_{i,j} \neq 0 \Rightarrow \sigma_{i,j} = 0$ on the
perturbation matrix $\mathbf{E}$ relative to population covariance $\bm{\Sigma}$. -/
def IsSparsePerturb (Sigma Eps : Matrix ι ι ℝ) : Prop :=
  ∀ i j, Eps i j ≠ 0 → Sigma i j = 0

/-- Definitional expansion of `IsSparsePerturb`. -/
theorem isSparsePerturb_def (Sigma Eps : Matrix ι ι ℝ) :
    IsSparsePerturb Sigma Eps ↔ ∀ i j, Eps i j ≠ 0 → Sigma i j = 0 := by
  rfl

@[simp, grind =]
theorem isSparsePerturb_iff {Sigma Eps : Matrix ι ι ℝ} :
    IsSparsePerturb Sigma Eps ↔ ∀ i j, Eps i j ≠ 0 → Sigma i j = 0 := by
  rfl

/-- The zero perturbation matrix satisfies `IsSparsePerturb` for every population covariance. -/
theorem isSparsePerturb_zero (Sigma : Matrix ι ι ℝ) : IsSparsePerturb Sigma 0 := by
  intro i j h
  simp at h

end SetupMatrices

/-! ### 2. Sorted Eigenvector Column API and Sample/Correlation Bridges -/

section EigenAndCorrBridges

/-- The `j`-th eigenvector column `fun i ↦ V i j` of an orthogonal eigenmatrix `V`. -/
def eigCol {ι κ : Type*} (V : Matrix ι κ ℝ) (j : κ) : ι → ℝ := fun i ↦ V i j

/-- Definitional expansion of `eigCol`. -/
theorem eigCol_def {ι κ : Type*} (V : Matrix ι κ ℝ) (j : κ) :
    eigCol V j = fun i ↦ V i j := by
  rfl

@[simp, grind =]
theorem eigCol_apply {ι κ : Type*} (V : Matrix ι κ ℝ) (j : κ) (i : ι) :
    eigCol V j i = V i j := by
  rfl

section SortedAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]

/-- Any matrix admitting a sorted orthogonal eigendecomposition `S = V * diag(lam) * Vᵀ` is
symmetric (`IsHermitian`). -/
theorem isHermitian_of_isSortedEigenDecomp {S : Matrix ι ι ℝ} {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp S lam V) : S.IsHermitian := by
  rcases (isSortedEigenDecomp_iff).1 heig with ⟨_, _, hdecomp⟩
  rw [hdecomp]
  ext i j
  simp only [conjTranspose_apply, star_trivial]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Orthonormality of eigenvector columns `eigCol V j` and `eigCol V k` (``). -/
theorem eigCol_dot_eigCol {S : Matrix ι ι ℝ} {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp S lam V) (j k : ι) :
    eigCol V j ⬝ᵥ eigCol V k = if j = k then 1 else 0 := by
  rcases (isSortedEigenDecomp_iff).1 heig with ⟨hV, _, _⟩
  have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
  have h := congrFun (congrFun hVtV j) k
  simpa [dotProduct, Matrix.mul_apply, Matrix.one_apply] using h

/-- Unit Euclidean norm `eigCol V j ⬝ᵥ eigCol V j = 1` of each eigenvector column. -/
theorem eigCol_dot_self {S : Matrix ι ι ℝ} {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp S lam V) (j : ι) :
    eigCol V j ⬝ᵥ eigCol V j = 1 := by
  simp [eigCol_dot_eigCol heig j j]

/-- Column sum of squared loadings $\sum_i V_{i,j}^2 = 1$. -/
theorem sum_sq_eigCol {S : Matrix ι ι ℝ} {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp S lam V) (j : ι) :
    ∑ i, (V i j) ^ 2 = 1 := by
  have h := eigCol_dot_self heig j
  simpa [dotProduct, sq] using h

/-- Row sum of squared loadings $\sum_j V_{i,j}^2 = 1$ (used in Corollary 4.2). -/
theorem sum_sq_row_of_isSortedEigenDecomp {S : Matrix ι ι ℝ} {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp S lam V) (i : ι) :
    ∑ j, (V i j) ^ 2 = 1 := by
  rcases (isSortedEigenDecomp_iff).1 heig with ⟨hV, _, _⟩
  have hVVt : V * Vᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hV
  have h := congrFun (congrFun hVVt i) i
  simpa [Matrix.mul_apply, sq] using h

/-- Eigenpair equation $S \mathbf{v}_j = \lambda_j \mathbf{v}_j$ for the `j`-th column of `V`. -/
theorem mulVec_eigCol {S : Matrix ι ι ℝ} {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp S lam V) (j : ι) :
    S *ᵥ eigCol V j = lam j • eigCol V j := by
  rcases (isSortedEigenDecomp_iff).1 heig with ⟨hV, _, hdecomp⟩
  have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
  rw [hdecomp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hVt_col : Vᵀ *ᵥ eigCol V j = Pi.single j 1 := by
    ext r
    have h := congrFun (congrFun hVtV r) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using h
  rw [hVt_col, Matrix.diagonal_mulVec_single, mul_one, Matrix.mulVec_single]
  ext i
  simp [mul_comm]

/-- Quadratic-form identity $\mathbf{v}_j^\top S \mathbf{v}_j = \lambda_j$. -/
theorem eigCol_dot_mulVec_eigCol {S : Matrix ι ι ℝ} {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp S lam V) (j : ι) :
    eigCol V j ⬝ᵥ (S *ᵥ eigCol V j) = lam j := by
  rw [mulVec_eigCol heig j, dotProduct_smul, eigCol_dot_self heig j, smul_eq_mul, mul_one]

/-- Trace identity $\mathrm{tr}(S) = \sum_j \lambda_j$ (``). -/
theorem trace_eq_sum_of_isSortedEigenDecomp {S : Matrix ι ι ℝ} {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp S lam V) :
    S.trace = ∑ j, lam j := by
  rcases (isSortedEigenDecomp_iff).1 heig with ⟨hV, _, hdecomp⟩
  have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
  rw [hdecomp, Matrix.trace_mul_cycle, hVtV, one_mul, Matrix.trace_diagonal]

/-- Spectral entry expansion $S_{i,k} = \sum_j V_{i,j} \lambda_j V_{k,j}$. -/
theorem entry_eq_sum_eigen {S : Matrix ι ι ℝ} {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp S lam V) (i k : ι) :
    S i k = ∑ j, V i j * lam j * V k j := by
  rcases (isSortedEigenDecomp_iff).1 heig with ⟨_, _, hdecomp⟩
  conv_lhs => rw [hdecomp, Matrix.mul_apply]
  simp [Matrix.mul_diagonal]

end SortedAPI

section SampleAndCorr

/-- Entrywise identification of `Matrix.covToCorr (vecCov P X)` with
`ProbabilityTheory.pearsonCorr` between coordinate random variables. -/
theorem covToCorr_vecCov_apply {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ι → ℝ} (hX : ∀ k, AEMeasurable (fun ω ↦ X ω k) P) (i j : ι) :
    Matrix.covToCorr (vecCov P X) i j =
      pearsonCorr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P := by
  rw [Matrix.covToCorr_apply, pearsonCorr_def, vecCov_apply, vecCov_apply, vecCov_apply,
    covariance_self (hX i), covariance_self (hX j), div_eq_mul_inv, mul_inv]
  ring

/-- Entrywise identification of `Matrix.covToCorr (TauCeti.covMatrix μ)` with
`ProbabilityTheory.pearsonCorr` on coordinate projections of `EuclideanSpace ℝ ι`. -/
theorem covToCorr_covMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (i j : ι) :
    Matrix.covToCorr (TauCeti.covMatrix μ) i j =
      pearsonCorr (fun z : EuclideanSpace ℝ ι ↦ z i) (fun z : EuclideanSpace ℝ ι ↦ z j) μ := by
  have hm : ∀ k : ι, AEMeasurable (fun z : EuclideanSpace ℝ ι ↦ z k) μ := fun k ↦
    (EuclideanSpace.proj k).continuous.measurable.aemeasurable
  rw [Matrix.covToCorr_apply, pearsonCorr_def, TauCeti.covMatrix_apply, TauCeti.covMatrix_apply,
    TauCeti.covMatrix_apply, covariance_self (hm i), covariance_self (hm j), div_eq_mul_inv,
    mul_inv]
  ring

/-- Every positive-definite matrix `S : Matrix (Fin M) (Fin M) ℝ` with `0 < M` is realized
as the `Matrix.sampleCovariance` of a finite `M`-observation data matrix. -/
theorem posDef_eq_sampleCovariance {M : ℕ} (hM : 0 < M) {S : Matrix (Fin M) (Fin M) ℝ}
    (hS : S.PosDef) :
    ∃ X : Matrix (Fin M) (Fin M) ℝ, Matrix.sampleCovariance X = S := by
  let X : Matrix (Fin M) (Fin M) ℝ := (Real.sqrt (M : ℝ)) • Matrix.covSqrt S
  refine ⟨X, ?_⟩
  have hsymm : (Matrix.covSqrt S)ᵀ = Matrix.covSqrt S := (Matrix.isSymm_covSqrt S).eq
  have hmul : Matrix.covSqrt S * Matrix.covSqrt S = S := hS.posSemidef.covSqrt_mul_self
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [Matrix.sampleCovariance_def, Fintype.card_fin]
  simp only [X, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, hsymm,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul]
  rw [one_div, Real.mul_self_sqrt hMpos.le, inv_mul_cancel₀ hMpos.ne', one_smul]

end SampleAndCorr

end EigenAndCorrBridges

/-! ### 3. Uncorrelatedness and Definition 2.1 ($\varepsilon$-Uncorrelatedness) -/

section Uncorrelatedness

variable {ι : Type*}

/-- Block uncorrelatedness between index subsets $I$ and $J$: all cross-covariances $\sigma_{i,j}$
vanish for $i \in I, j \in J$. -/
def IsBlockUncorrelated (Sigma : Matrix ι ι ℝ) (I J : Set ι) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, Sigma i j = 0

/-- Definitional expansion of `IsBlockUncorrelated`. -/
theorem isBlockUncorrelated_def (Sigma : Matrix ι ι ℝ) (I J : Set ι) :
    IsBlockUncorrelated Sigma I J ↔ ∀ i ∈ I, ∀ j ∈ J, Sigma i j = 0 := by
  rfl

@[simp, grind =]
theorem isBlockUncorrelated_iff {Sigma : Matrix ι ι ℝ} {I J : Set ι} :
    IsBlockUncorrelated Sigma I J ↔ ∀ i ∈ I, ∀ j ∈ J, Sigma i j = 0 := by
  rfl

/-- Symmetry of `IsBlockUncorrelated` for symmetric covariance matrices. -/
theorem IsBlockUncorrelated.symm {Sigma : Matrix ι ι ℝ} (hSymm : Sigma.IsHermitian)
    {I J : Set ι} (h : IsBlockUncorrelated Sigma I J) :
    IsBlockUncorrelated Sigma J I := fun j hj i hi ↦ by
  have hT := congrFun (congrFun hSymm.eq j) i
  simp only [conjTranspose_apply, star_trivial] at hT
  rw [isBlockUncorrelated_iff] at h
  rw [← hT, h i hi j hj]

/-- Equivalence between `IsBlockUncorrelated (vecCov P X) I J` and canonical
`ProbabilityTheory.IsVecUncorrelated` on restricted random subvectors. -/
theorem isBlockUncorrelated_vecCov_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : Ω → ι → ℝ) (I J : Set ι) :
    IsBlockUncorrelated (vecCov P X) I J ↔
      IsVecUncorrelated P (fun ω (i : I) ↦ X ω i.1) (fun ω (j : J) ↦ X ω j.1) := by
  rw [isBlockUncorrelated_iff, isVecUncorrelated_iff]
  constructor
  · intro h ⟨i, hi⟩ ⟨j, hj⟩
    simpa [vecCov_apply] using h i hi j hj
  · intro h i hi j hj
    simpa [vecCov_apply] using h ⟨i, hi⟩ ⟨j, hj⟩

/-- **Definition 2.1 ($\varepsilon$-uncorrelatedness)**: two blocks indexed by `I, J : Set ι`
are $\varepsilon$-uncorrelated with respect to perturbed covariance `SigmaTilde` and sparse
perturbation `Eps` if $\tilde{\sigma}_{i,j} = \varepsilon_{i,j}$ for all $i \in I, j \in J$. -/
def IsEpsUncorrelated (SigmaTilde Eps : Matrix ι ι ℝ) (I J : Set ι) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, SigmaTilde i j = Eps i j

/-- Definitional expansion of `IsEpsUncorrelated`. -/
theorem isEpsUncorrelated_def (SigmaTilde Eps : Matrix ι ι ℝ) (I J : Set ι) :
    IsEpsUncorrelated SigmaTilde Eps I J ↔ ∀ i ∈ I, ∀ j ∈ J, SigmaTilde i j = Eps i j := by
  rfl

@[simp, grind =]
theorem isEpsUncorrelated_iff {SigmaTilde Eps : Matrix ι ι ℝ} {I J : Set ι} :
    IsEpsUncorrelated SigmaTilde Eps I J ↔ ∀ i ∈ I, ∀ j ∈ J, SigmaTilde i j = Eps i j := by
  rfl

/-- Under $\tilde{\bm{\Sigma}} = \bm{\Sigma} + \mathbf{E}$, $\varepsilon$-uncorrelatedness holds
if and only if the underlying blocks of $\bm{\Sigma}$ are uncorrelated. -/
theorem isEpsUncorrelated_add_iff {Sigma Eps : Matrix ι ι ℝ} {I J : Set ι} :
    IsEpsUncorrelated (perturbedCov Sigma Eps) Eps I J ↔ IsBlockUncorrelated Sigma I J := by
  simp only [isEpsUncorrelated_iff, isBlockUncorrelated_iff, perturbedCov_apply,
    add_eq_right]

/-- For zero perturbation $\mathbf{E} = 0$, $\varepsilon$-uncorrelatedness reduces to exact block
uncorrelatedness. -/
theorem isEpsUncorrelated_zero_iff {SigmaTilde : Matrix ι ι ℝ} {I J : Set ι} :
    IsEpsUncorrelated SigmaTilde 0 I J ↔ IsBlockUncorrelated SigmaTilde I J := by
  simp

/-- Symmetry of `IsEpsUncorrelated` when both `SigmaTilde` and `Eps` are symmetric. -/
theorem IsEpsUncorrelated.symm {SigmaTilde Eps : Matrix ι ι ℝ}
    (hS : SigmaTilde.IsHermitian) (hE : Eps.IsHermitian) {I J : Set ι}
    (h : IsEpsUncorrelated SigmaTilde Eps I J) :
    IsEpsUncorrelated SigmaTilde Eps J I := fun j hj i hi ↦ by
  have hST := congrFun (congrFun hS.eq j) i
  have hET := congrFun (congrFun hE.eq j) i
  simp only [conjTranspose_apply, star_trivial] at hST hET
  rw [isEpsUncorrelated_iff] at h
  rw [← hST, ← hET, h i hi j hj]

/-- Cross-entries of the correlation matrix of $\tilde{\bm{\Sigma}} = \bm{\Sigma} + \mathbf{E}$
between uncorrelated blocks depend solely on the sparse perturbation $\mathbf{E}$ and diagonal
variances. -/
theorem covToCorr_perturbedCov_of_isBlockUncorrelated [Fintype ι] [DecidableEq ι]
    {Sigma Eps : Matrix ι ι ℝ} {I J : Set ι} (hunc : IsBlockUncorrelated Sigma I J)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ J) :
    Matrix.covToCorr (perturbedCov Sigma Eps) i j =
      (Real.sqrt (Sigma i i + Eps i i))⁻¹ * Eps i j * (Real.sqrt (Sigma j j + Eps j j))⁻¹ := by
  rw [isBlockUncorrelated_iff] at hunc
  rw [Matrix.covToCorr_apply, perturbedCov_apply, perturbedCov_apply, perturbedCov_apply,
    hunc i hi j hj, zero_add]

end Uncorrelatedness

/-! ### 4. Discard Index Pairs and Block Partitions -/

section Partitions

/-- Valid PLA discard-subset / eigen-index pair $(\mathcal{D}, \Delta)$ with
$1 \le \lvert\mathcal{D}\rvert = \lvert\Delta\rvert < \lvert\iota\rvert$. -/
def IsDiscardIndexPair {ι : Type*} [Fintype ι] (D Delta : Finset ι) : Prop :=
  D.Nonempty ∧ D ≠ Finset.univ ∧ D.card = Delta.card

/-- Definitional expansion of `IsDiscardIndexPair`. -/
theorem isDiscardIndexPair_def {ι : Type*} [Fintype ι] (D Delta : Finset ι) :
    IsDiscardIndexPair D Delta ↔ D.Nonempty ∧ D ≠ Finset.univ ∧ D.card = Delta.card := by
  rfl

@[simp, grind =]
theorem isDiscardIndexPair_iff {ι : Type*} [Fintype ι] {D Delta : Finset ι} :
    IsDiscardIndexPair D Delta ↔ D.Nonempty ∧ D ≠ Finset.univ ∧ D.card = Delta.card := by
  rfl

/-- Strict positivity $0 < \lvert\mathcal{D}\rvert$ of the discarded variable count $M^\ast$. -/
theorem IsDiscardIndexPair.card_pos {ι : Type*} [Fintype ι] {D Delta : Finset ι}
    (h : IsDiscardIndexPair D Delta) : 0 < D.card := by
  rw [isDiscardIndexPair_iff] at h
  exact h.1.card_pos

/-- Properness $\lvert\mathcal{D}\rvert < M$ of a discard index set. -/
theorem IsDiscardIndexPair.card_lt_univ {ι : Type*} [Fintype ι] {D Delta : Finset ι}
    (h : IsDiscardIndexPair D Delta) : D.card < Fintype.card ι := by
  rw [isDiscardIndexPair_iff] at h
  have hss : D ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr h.2.1
  simpa using Finset.card_lt_card hss

/-- Nonemptiness of the retained variable index set $\mathcal{D}^c$. -/
theorem IsDiscardIndexPair.compl_nonempty_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D Delta : Finset ι} (h : IsDiscardIndexPair D Delta) : Dᶜ.Nonempty := by
  rw [isDiscardIndexPair_iff] at h
  rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
  exact h.2.1

/-- Nonemptiness of the retained eigenvector index set $\Delta^c$. -/
theorem IsDiscardIndexPair.compl_nonempty_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D Delta : Finset ι} (h : IsDiscardIndexPair D Delta) : Deltaᶜ.Nonempty := by
  have hlt := h.card_lt_univ
  rw [isDiscardIndexPair_iff] at h
  rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
  intro huniv
  rw [h.2.2, huniv, Finset.card_univ] at hlt
  exact lt_irrefl _ hlt

/-- Matrix block-diagonality relative to a block assignment `blockOf : ι → κ`: off-block entries
vanish whenever `blockOf i ≠ blockOf j`. -/
def IsBlockDiagMatrix {ι κ : Type*} (A : Matrix ι ι ℝ) (blockOf : ι → κ) : Prop :=
  ∀ i j, blockOf i ≠ blockOf j → A i j = 0

/-- Definitional expansion of `IsBlockDiagMatrix`. -/
theorem isBlockDiagMatrix_def {ι κ : Type*} (A : Matrix ι ι ℝ) (blockOf : ι → κ) :
    IsBlockDiagMatrix A blockOf ↔ ∀ i j, blockOf i ≠ blockOf j → A i j = 0 := by
  rfl

@[simp, grind =]
theorem isBlockDiagMatrix_iff {ι κ : Type*} {A : Matrix ι ι ℝ} {blockOf : ι → κ} :
    IsBlockDiagMatrix A blockOf ↔ ∀ i j, blockOf i ≠ blockOf j → A i j = 0 := by
  rfl

/-- Block-diagonal $\varepsilon$-uncorrelatedness across blocks assigned by `blockOf : ι → κ`. -/
def IsEpsBlockDiag {ι κ : Type*} (SigmaTilde Eps : Matrix ι ι ℝ) (blockOf : ι → κ) : Prop :=
  ∀ i j, blockOf i ≠ blockOf j → SigmaTilde i j = Eps i j

/-- Definitional expansion of `IsEpsBlockDiag`. -/
theorem isEpsBlockDiag_def {ι κ : Type*} (SigmaTilde Eps : Matrix ι ι ℝ) (blockOf : ι → κ) :
    IsEpsBlockDiag SigmaTilde Eps blockOf ↔
      ∀ i j, blockOf i ≠ blockOf j → SigmaTilde i j = Eps i j := by
  rfl

@[simp, grind =]
theorem isEpsBlockDiag_iff {ι κ : Type*} {SigmaTilde Eps : Matrix ι ι ℝ} {blockOf : ι → κ} :
    IsEpsBlockDiag SigmaTilde Eps blockOf ↔
      ∀ i j, blockOf i ≠ blockOf j → SigmaTilde i j = Eps i j := by
  rfl

/-- Equivalence between `IsEpsBlockDiag (perturbedCov Sigma Eps) Eps` and
`IsBlockDiagMatrix Sigma`. -/
theorem isEpsBlockDiag_add_iff {ι κ : Type*} {Sigma Eps : Matrix ι ι ℝ} {blockOf : ι → κ} :
    IsEpsBlockDiag (perturbedCov Sigma Eps) Eps blockOf ↔ IsBlockDiagMatrix Sigma blockOf := by
  simp only [isEpsBlockDiag_iff, isBlockDiagMatrix_iff, perturbedCov_apply, add_eq_right]

/-- The finset of variable indices belonging to block `l : κ` under `blockOf : ι → κ`. -/
def blockIndices {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (blockOf : ι → κ) (l : κ) : Finset ι :=
  Finset.univ.filter fun i ↦ blockOf i = l

/-- Definitional expansion of `blockIndices`. -/
theorem blockIndices_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (blockOf : ι → κ) (l : κ) :
    blockIndices blockOf l = Finset.univ.filter fun i ↦ blockOf i = l := by
  rfl

@[simp, grind =]
theorem mem_blockIndices_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {blockOf : ι → κ} {l : κ} {i : ι} :
    i ∈ blockIndices blockOf l ↔ blockOf i = l := by
  simp [blockIndices]

/-- Distinct blocks of a block-diagonal covariance matrix are mutually uncorrelated. -/
theorem isBlockUncorrelated_blockIndices {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {Sigma : Matrix ι ι ℝ} {blockOf : ι → κ} (hblk : IsBlockDiagMatrix Sigma blockOf)
    {l₁ l₂ : κ} (hl : l₁ ≠ l₂) :
    IsBlockUncorrelated Sigma (blockIndices blockOf l₁ : Set ι) (blockIndices blockOf l₂) := by
  rw [isBlockDiagMatrix_iff] at hblk
  rw [isBlockUncorrelated_iff]
  intro i hi j hj
  simp only [Finset.mem_coe, mem_blockIndices_iff] at hi hj
  exact hblk i j (by rw [hi, hj]; exact hl)

/-- Combined variable index finset $\bigcup_{\beta \in B} \mathcal{I}_\beta$ when discarding a
collection `Bset : Finset κ` of blocks (``, ``,
``). -/
def multiBlockIndices {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (blockOf : ι → κ) (Bset : Finset κ) : Finset ι :=
  Bset.biUnion (blockIndices blockOf)

/-- Definitional expansion of `multiBlockIndices`. -/
theorem multiBlockIndices_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (blockOf : ι → κ) (Bset : Finset κ) :
    multiBlockIndices blockOf Bset = Bset.biUnion (blockIndices blockOf) := by
  rfl

@[simp, grind =]
theorem mem_multiBlockIndices_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {blockOf : ι → κ} {Bset : Finset κ} {i : ι} :
    i ∈ multiBlockIndices blockOf Bset ↔ blockOf i ∈ Bset := by
  simp [multiBlockIndices]

end Partitions

end Papers.arxiv_2102_09912
