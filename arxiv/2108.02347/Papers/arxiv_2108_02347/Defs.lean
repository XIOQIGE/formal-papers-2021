module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan M. Nguyen, Vai Suliafu, Stanley J.
   Osher, Long Chen, Bao Wang, "FMMformer: Efficient and Flexible Transformer via Decomposed
   Near-field and Far-field Attention", arXiv:2108.02347 (v1), https://arxiv.org/abs/2108.02347.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import PaperLib.NumericalAnalysis.LinearAlgebra.Semiseparable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Definitions and Attention Operators for FMMformer (`arXiv:2108.02347v1`)

This module formalizes the core mathematical objects, attention mechanisms, distance-kernel
hypotheses, well-separation predicates, banded near-field operators, kernelized far-field
operators, and feature maps of Tan M. Nguyen, Vai Suliafu, Stanley J. Osher, Long Chen, and
Bao Wang, *FMMformer: Efficient and Flexible Transformer via Decomposed Near-field and Far-field
Attention* (`arXiv:2108.02347v1`), stated on canonical shared `Matrix`, `EuclideanSpace`,
`Finset.softmax`, `Matrix.IsBanded`, `Matrix.numericalRank`, `Matrix.IsSemiseparable`, and
`Matrix.IsDiagPlusSemiseparable` carriers.

## Main declarations

- `Papers.arxiv_2108_02347.linearProject`, `Papers.arxiv_2108_02347.rowSoftmax`,
  `Papers.arxiv_2108_02347.softmaxAttentionMatrix`, `Papers.arxiv_2108_02347.softmaxAttention`,
  `Papers.arxiv_2108_02347.softmaxAttentionVec`,
  `Papers.arxiv_2108_02347.softmaxAttention_row_eq_softmaxAttentionVec`: standard scaled
  dot-product self-attention and vector-versus-matrix equivalence.
- `Papers.arxiv_2108_02347.decomposedAttention`, `Papers.arxiv_2108_02347.blendedAttention`,
  `Papers.arxiv_2108_02347.sigmoidBlendedAttention`: near-field plus far-field decomposed and
  positively blended FMMformer attention operators.
- `Papers.arxiv_2108_02347.distanceKernelMatrix`, `Papers.arxiv_2108_02347.IsSmoothOffZero`,
  `Papers.arxiv_2108_02347.IsMultiplicativeKernel`,
  `Papers.arxiv_2108_02347.IsPosMultiplicativeKernel`,
  `Papers.arxiv_2108_02347.inverseSquareKernel`,
  `Papers.arxiv_2108_02347.IsWellSeparatedWith`, `Papers.arxiv_2108_02347.AreWellSeparated`,
  `Papers.arxiv_2108_02347.indexBlockSubmatrix`,
  `Papers.arxiv_2108_02347.relativeNumericalRank`: FMM kernel assumptions `(A1)`–`(A3)`,
  well-separated index sets, block submatrices, and relative `ε`-rank.
- `Papers.arxiv_2108_02347.bandIndices`, `Papers.arxiv_2108_02347.bandTruncate`,
  `Papers.arxiv_2108_02347.bandedRowSoftmax`,
  `Papers.arxiv_2108_02347.nearFieldBandedAttentionMatrix`: banded near-field attention and its
  `Matrix.IsBanded` and row-stochastic properties.
- `Papers.arxiv_2108_02347.sumRankOne`,
  `Papers.arxiv_2108_02347.generalizedKernelAttentionRow`,
  `Papers.arxiv_2108_02347.linearizedSingleKernelAttention`,
  `Papers.arxiv_2108_02347.fmmformerMultiKernelAttention`,
  `Papers.arxiv_2108_02347.causalLinearizedKernelAttentionRow`,
  `Papers.arxiv_2108_02347.multiKernelMatrix`, `Papers.arxiv_2108_02347.elu`,
  `Papers.arxiv_2108_02347.fmmFeature₁`, `Papers.arxiv_2108_02347.fmmFeature₂`,
  `Papers.arxiv_2108_02347.fmmFeature₃`, `Papers.arxiv_2108_02347.fmmFeatureFamily`:
  kernelized low-rank far-field attention, causal prefix form, and the three FMMformer feature maps.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.02347v1`):
- `main.tex:270-282` (`Eq. (1)`): `linearProject`, `rowSoftmax`,
  `softmaxAttentionMatrix`, `softmaxAttention`, `softmaxAttentionVec`,
  `softmaxAttention_row_eq_softmaxAttentionVec`.
- `main.tex:287-292` (`Eq. (2)`) and `main.tex:455-460`
  (`Eq. (11)`): `decomposedAttention`, `blendedAttention`,
  `sigmoidBlendedAttention`.
- `main.tex:309-329` (Assumptions `(A1)`–`(A3)` and Well-Separated Sets): `distanceKernelMatrix`,
  `IsSmoothOffZero`, `IsMultiplicativeKernel`, `IsPosMultiplicativeKernel`, `inverseSquareKernel`,
  `IsWellSeparatedWith`, `AreWellSeparated`, `indexBlockSubmatrix`.
- `main.tex:340-369` (`Definition 2` and relative `ε`-rank): reuses canonical
  `Matrix.IsSemiseparable` and `Matrix.IsDiagPlusSemiseparable` from
  `PaperLib.NumericalAnalysis.LinearAlgebra.Semiseparable`, together with
  `relativeNumericalRank` and `bandedPlusFeatureOuterSum`.
- `main.tex:399-452` (`Eq. (3)`–`Eq. (10)`): `bandIndices`, `bandTruncate`,
  `bandedRowSoftmax`, `nearFieldBandedAttentionMatrix`, `sumRankOne`,
  `generalizedKernelAttentionRow`, `linearizedSingleKernelAttention`,
  `fmmformerMultiKernelAttention`, `causalLinearizedKernelAttentionRow`, `multiKernelMatrix`,
  `elu`, `fmmFeature₁`, `fmmFeature₂`, `fmmFeature₃`, `fmmFeature₃_def`, `fmmFeatureFamily`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` and
`Papers.arxiv_2108_02347.MultipoleApprox` for the statement and proof discrepancies in
`Lemma 1` and `Appendix A`.
-/

public section

namespace Papers.arxiv_2108_02347

open Matrix
open scoped ContDiff

/-! ### Section 1.1–1.2: Standard Self-Attention and Near/Far-Field Decomposition -/

/-- Linear projection `X * Wᵀ` mapping an `N × D_in` sequence matrix `X` by weight matrix
`W ∈ ℝ^{D_out × D_in}` to query, key, or value representations in `ℝ^{N × D_out}`. -/
def linearProject {N D_in D_out : ℕ}
    (X : Matrix (Fin N) (Fin D_in) ℝ) (W : Matrix (Fin D_out) (Fin D_in) ℝ) :
    Matrix (Fin N) (Fin D_out) ℝ :=
  X * Wᵀ

theorem linearProject_def {N D_in D_out : ℕ}
    (X : Matrix (Fin N) (Fin D_in) ℝ) (W : Matrix (Fin D_out) (Fin D_in) ℝ) :
    linearProject X W = X * Wᵀ := by
  rfl

@[simp]
theorem linearProject_apply {N D_in D_out : ℕ}
    (X : Matrix (Fin N) (Fin D_in) ℝ) (W : Matrix (Fin D_out) (Fin D_in) ℝ)
    (i : Fin N) (d : Fin D_out) :
    linearProject X W i d = dotProduct (X i) (W d) := by
  simp [linearProject, Matrix.mul_apply, dotProduct]

/-- Row-wise softmax of an `N × N` score matrix `S`, built from canonical `Finset.softmax` on each
row over `Finset.univ`. -/
noncomputable def rowSoftmax {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Finset.univ.softmax (S i) j

theorem rowSoftmax_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) :
    rowSoftmax S = Matrix.of fun i j ↦ Finset.univ.softmax (S i) j := by
  rfl

@[simp]
theorem rowSoftmax_apply {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    rowSoftmax S i j = Finset.univ.softmax (S i) j := by
  rfl

/-- Every entry of `rowSoftmax S` is nonnegative, and strictly positive when `N ≥ 1`. -/
theorem rowSoftmax_nonneg {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 ≤ rowSoftmax S i j :=
  Finset.softmax_nonneg Finset.univ (S i) j

/-- For `N ≥ 1`, every entry of `rowSoftmax S` is strictly positive. -/
theorem rowSoftmax_pos {N : ℕ} [NeZero N] (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 < rowSoftmax S i j :=
  Finset.softmax_pos Finset.univ_nonempty (S i) j

/-- For `N ≥ 1`, every row of `rowSoftmax S` sums to `1`. -/
theorem sum_rowSoftmax {N : ℕ} [NeZero N] (S : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, rowSoftmax S i j = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (S i)

/-- Standard scaled dot-product attention matrix `A = softmax((Q * Kᵀ) / √D)`. -/
noncomputable def softmaxAttentionMatrix {N D : ℕ}
    (Q K : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  rowSoftmax ((1 / Real.sqrt D) • (Q * Kᵀ))

theorem softmaxAttentionMatrix_def {N D : ℕ}
    (Q K : Matrix (Fin N) (Fin D) ℝ) :
    softmaxAttentionMatrix Q K = rowSoftmax ((1 / Real.sqrt D) • (Q * Kᵀ)) := by
  rfl

@[simp]
theorem softmaxAttentionMatrix_apply {N D : ℕ}
    (Q K : Matrix (Fin N) (Fin D) ℝ) (i j : Fin N) :
    softmaxAttentionMatrix Q K i j =
      Finset.univ.softmax (fun j' : Fin N ↦ dotProduct (Q i) (K j') / Real.sqrt D) j := by
  rw [softmaxAttentionMatrix, rowSoftmax_apply]
  congr 1
  ext j'
  simp [Matrix.smul_apply, Matrix.mul_apply, dotProduct, div_eq_inv_mul]

/-- Matrix-form scaled dot-product self-attention output `V̂ = softmax((Q * Kᵀ) / √D) * V`. -/
noncomputable def softmaxAttention {N D D_v : ℕ}
    (Q K : Matrix (Fin N) (Fin D) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    Matrix (Fin N) (Fin D_v) ℝ :=
  softmaxAttentionMatrix Q K * V

theorem softmaxAttention_def {N D D_v : ℕ}
    (Q K : Matrix (Fin N) (Fin D) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    softmaxAttention Q K V = softmaxAttentionMatrix Q K * V := by
  rfl

/-- Vector-form scaled dot-product self-attention output
`v̂_i = ∑_j softmax_j((q_iᵀ k_·) / √D) v_j` for query index `i`. -/
noncomputable def softmaxAttentionVec {N D D_v : ℕ}
    (Q K : Matrix (Fin N) (Fin D) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    Fin D_v → ℝ :=
  ∑ j : Fin N,
    Finset.univ.softmax (fun j' : Fin N ↦ dotProduct (Q i) (K j') / Real.sqrt D) j • V j

theorem softmaxAttentionVec_def {N D D_v : ℕ}
    (Q K : Matrix (Fin N) (Fin D) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    softmaxAttentionVec Q K V i =
      ∑ j : Fin N,
        Finset.univ.softmax (fun j' : Fin N ↦ dotProduct (Q i) (K j') / Real.sqrt D) j • V j := by
  rfl

/-- Exact equivalence between the row-wise vector attention formula and the matrix product
`softmax((Q * Kᵀ) / √D) * V` in Equation `(1)`. -/
theorem softmaxAttention_row_eq_softmaxAttentionVec {N D D_v : ℕ}
    (Q K : Matrix (Fin N) (Fin D) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    softmaxAttention Q K V i = softmaxAttentionVec Q K V i := by
  ext d
  simp [softmaxAttention, softmaxAttentionVec, Matrix.mul_apply]

/-- Unweighted FMMformer decomposed attention output `V̂ = (D_mat + L_mat) * V` combining
near-field banded attention `D_mat` and far-field low-rank attention `L_mat`. -/
def decomposedAttention {N D_v : ℕ}
    (D_mat L_mat : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    Matrix (Fin N) (Fin D_v) ℝ :=
  (D_mat + L_mat) * V

theorem decomposedAttention_def {N D_v : ℕ}
    (D_mat L_mat : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    decomposedAttention D_mat L_mat V = (D_mat + L_mat) * V := by
  rfl

/-- Bilinear splitting `(D_mat + L_mat) * V = D_mat * V + L_mat * V` into separate near-field and
far-field matrix-matrix products. -/
theorem decomposedAttention_eq_add {N D_v : ℕ}
    (D_mat L_mat : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    decomposedAttention D_mat L_mat V = D_mat * V + L_mat * V :=
  Matrix.add_mul D_mat L_mat V

/-- Blended FMMformer attention output `V̂ = (w₁ • D_mat + w₂ • L_mat) * V` with scalar blending
weights `w₁, w₂ ∈ ℝ`. -/
def blendedAttention {N D_v : ℕ} (w₁ w₂ : ℝ)
    (D_mat L_mat : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    Matrix (Fin N) (Fin D_v) ℝ :=
  (w₁ • D_mat + w₂ • L_mat) * V

theorem blendedAttention_def {N D_v : ℕ} (w₁ w₂ : ℝ)
    (D_mat L_mat : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    blendedAttention w₁ w₂ D_mat L_mat V = (w₁ • D_mat + w₂ • L_mat) * V := by
  rfl

theorem blendedAttention_eq_smul_add {N D_v : ℕ} (w₁ w₂ : ℝ)
    (D_mat L_mat : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    blendedAttention w₁ w₂ D_mat L_mat V = w₁ • (D_mat * V) + w₂ • (L_mat * V) := by
  rw [blendedAttention, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]

@[simp]
theorem blendedAttention_one_one {N D_v : ℕ}
    (D_mat L_mat : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    blendedAttention 1 1 D_mat L_mat V = decomposedAttention D_mat L_mat V := by
  simp [blendedAttention, decomposedAttention]

/-- Sigmoid-parameterized blended FMMformer attention
`(sigmoid θ₁ • D_mat + sigmoid θ₂ • L_mat) * V`, enforcing strict positivity of both blending
weights for unconstrained learnable parameters `θ₁, θ₂ ∈ ℝ`. -/
noncomputable def sigmoidBlendedAttention {N D_v : ℕ} (θ₁ θ₂ : ℝ)
    (D_mat L_mat : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    Matrix (Fin N) (Fin D_v) ℝ :=
  blendedAttention (Real.sigmoid θ₁) (Real.sigmoid θ₂) D_mat L_mat V

theorem sigmoidBlendedAttention_def {N D_v : ℕ} (θ₁ θ₂ : ℝ)
    (D_mat L_mat : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    sigmoidBlendedAttention θ₁ θ₂ D_mat L_mat V =
      blendedAttention (Real.sigmoid θ₁) (Real.sigmoid θ₂) D_mat L_mat V := by
  rfl

/-! ### Section 2.1: Distance Kernels, Well-Separated Groups, and Structured Matrices -/

/-- Assumption `(A1)`: `N × N` interaction matrix `A_{i, j} = g(‖q_i - k_j‖)` determined by a
radial kernel `g : ℝ → ℝ` applied to Euclidean query-key distances in `ℝ^d`. -/
noncomputable def distanceKernelMatrix {N d : ℕ} (g : ℝ → ℝ)
    (q k : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ g ‖q i - k j‖

theorem distanceKernelMatrix_def {N d : ℕ} (g : ℝ → ℝ)
    (q k : Fin N → EuclideanSpace ℝ (Fin d)) :
    distanceKernelMatrix g q k = Matrix.of fun i j ↦ g ‖q i - k j‖ := by
  rfl

@[simp]
theorem distanceKernelMatrix_apply {N d : ℕ} (g : ℝ → ℝ)
    (q k : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    distanceKernelMatrix g q k i j = g ‖q i - k j‖ := by
  rfl

/-- Assumption `(A2)`: `g : ℝ → ℝ` is smooth (`C^∞`) away from `0`. -/
def IsSmoothOffZero (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g {s : ℝ | s ≠ 0}

theorem isSmoothOffZero_def (g : ℝ → ℝ) :
    IsSmoothOffZero g = ContDiffOn ℝ ∞ g {s : ℝ | s ≠ 0} := by
  rfl

@[simp]
theorem isSmoothOffZero_iff {g : ℝ → ℝ} :
    IsSmoothOffZero g ↔ ContDiffOn ℝ ∞ g {s : ℝ | s ≠ 0} := by
  rfl

/-- Assumption `(A3)` on all of `ℝ`: `g(s t) = g(s) g(t)` for all `s, t ∈ ℝ`. -/
def IsMultiplicativeKernel (g : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, g (s * t) = g s * g t

theorem isMultiplicativeKernel_def (g : ℝ → ℝ) :
    IsMultiplicativeKernel g = ∀ s t : ℝ, g (s * t) = g s * g t := by
  rfl

theorem isMultiplicativeKernel_iff {g : ℝ → ℝ} :
    IsMultiplicativeKernel g ↔ ∀ s t : ℝ, g (s * t) = g s * g t := by
  rfl

/-- Positive-ray form of Assumption `(A3)`: `g(s t) = g(s) g(t)` for all positive distances
`s, t > 0`. -/
def IsPosMultiplicativeKernel (g : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, 0 < s → 0 < t → g (s * t) = g s * g t

theorem isPosMultiplicativeKernel_def (g : ℝ → ℝ) :
    IsPosMultiplicativeKernel g = ∀ s t : ℝ, 0 < s → 0 < t → g (s * t) = g s * g t := by
  rfl

theorem isPosMultiplicativeKernel_iff {g : ℝ → ℝ} :
    IsPosMultiplicativeKernel g ↔ ∀ s t : ℝ, 0 < s → 0 < t → g (s * t) = g s * g t := by
  rfl

theorem IsMultiplicativeKernel.isPosMultiplicativeKernel {g : ℝ → ℝ}
    (hg : IsMultiplicativeKernel g) : IsPosMultiplicativeKernel g :=
  fun s t _ _ ↦ hg s t

/-- Flagship physical inverse-square kernel `g(s) = 1 / s²` (totalized to `0` at `s = 0`). -/
noncomputable def inverseSquareKernel (s : ℝ) : ℝ :=
  1 / s ^ 2

theorem inverseSquareKernel_def (s : ℝ) : inverseSquareKernel s = 1 / s ^ 2 := by
  rfl

@[simp]
theorem inverseSquareKernel_apply (s : ℝ) : inverseSquareKernel s = 1 / s ^ 2 := by
  rfl

/-- Explicit well-separation witness `(kStar, δ)`: `0 < δ < 1` and
`‖k_j - kStar‖ ≤ δ ‖q_i - kStar‖` for all `i ∈ T₁` and `j ∈ T₂`. -/
def IsWellSeparatedWith {N d : ℕ}
    (q k : Fin N → EuclideanSpace ℝ (Fin d))
    (T₁ T₂ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ ∀ i ∈ T₁, ∀ j ∈ T₂, ‖k j - kStar‖ ≤ δ * ‖q i - kStar‖

theorem isWellSeparatedWith_def {N d : ℕ}
    (q k : Fin N → EuclideanSpace ℝ (Fin d))
    (T₁ T₂ : Finset (Fin N)) (kStar : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IsWellSeparatedWith q k T₁ T₂ kStar δ =
      (0 < δ ∧ δ < 1 ∧ ∀ i ∈ T₁, ∀ j ∈ T₂, ‖k j - kStar‖ ≤ δ * ‖q i - kStar‖) := by
  rfl

theorem isWellSeparatedWith_iff {N d : ℕ}
    {q k : Fin N → EuclideanSpace ℝ (Fin d)}
    {T₁ T₂ : Finset (Fin N)} {kStar : EuclideanSpace ℝ (Fin d)} {δ : ℝ} :
    IsWellSeparatedWith q k T₁ T₂ kStar δ ↔
      0 < δ ∧ δ < 1 ∧ ∀ i ∈ T₁, ∀ j ∈ T₂, ‖k j - kStar‖ ≤ δ * ‖q i - kStar‖ := by
  rfl

/-- Group `T₁` is well-separated from `T₂` if there exist a representative center `kStar ∈ ℝ^d`
and a ratio `δ ∈ (0, 1)` witnessing `IsWellSeparatedWith q k T₁ T₂ kStar δ`. -/
def AreWellSeparated {N d : ℕ}
    (q k : Fin N → EuclideanSpace ℝ (Fin d)) (T₁ T₂ : Finset (Fin N)) : Prop :=
  ∃ (kStar : EuclideanSpace ℝ (Fin d)) (δ : ℝ), IsWellSeparatedWith q k T₁ T₂ kStar δ

theorem areWellSeparated_def {N d : ℕ}
    (q k : Fin N → EuclideanSpace ℝ (Fin d)) (T₁ T₂ : Finset (Fin N)) :
    AreWellSeparated q k T₁ T₂ =
      ∃ (kStar : EuclideanSpace ℝ (Fin d)) (δ : ℝ), IsWellSeparatedWith q k T₁ T₂ kStar δ := by
  rfl

theorem areWellSeparated_iff {N d : ℕ}
    {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)} :
    AreWellSeparated q k T₁ T₂ ↔
      ∃ (kStar : EuclideanSpace ℝ (Fin d)) (δ : ℝ), IsWellSeparatedWith q k T₁ T₂ kStar δ := by
  rfl

/-- Rectangular submatrix `A(I, J)` indexed by row finset `I` and column finset `J`. -/
def indexBlockSubmatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I J : Finset (Fin N)) : Matrix I J ℝ :=
  A.submatrix Subtype.val Subtype.val

theorem indexBlockSubmatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I J : Finset (Fin N)) :
    indexBlockSubmatrix A I J = A.submatrix Subtype.val Subtype.val := by
  rfl

@[simp]
theorem indexBlockSubmatrix_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I J : Finset (Fin N)) (i : I) (j : J) :
    indexBlockSubmatrix A I J i j = A i.1 j.1 := by
  rfl

open scoped Matrix.Norms.L2Operator in
/-- Relative numerical `ε`-rank of a matrix `K ∈ ℝ^{m × n}` with respect to its spectral norm
`‖K‖₂`, defined via canonical `Matrix.numericalRank` at threshold `ε * ‖K‖`. -/
noncomputable def relativeNumericalRank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (ε : ℝ) (K : Matrix m n ℝ) : ℕ :=
  K.numericalRank (ε * ‖K‖)

open scoped Matrix.Norms.L2Operator in
theorem relativeNumericalRank_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (ε : ℝ) (K : Matrix m n ℝ) :
    relativeNumericalRank ε K = K.numericalRank (ε * ‖K‖) := by
  rfl

open scoped Matrix.Norms.L2Operator in
/-- For `ε ≥ 0`, `relativeNumericalRank ε K` equals the exact count of singular values of `K`
strictly exceeding `ε * ‖K‖₂`. -/
theorem relativeNumericalRank_eq_card_singularValues_gt_fintype {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {ε : ℝ} (hε : 0 ≤ ε) (K : Matrix m n ℝ) :
    relativeNumericalRank ε K =
      ((Finset.range (min (Fintype.card n) (Fintype.card m))).filter fun j : ℕ ↦
        ε * ‖K‖ < (Matrix.toEuclideanLin K).singularValues j).card := by
  have hprod : 0 ≤ ε * ‖K‖ := mul_nonneg hε (norm_nonneg K)
  rw [relativeNumericalRank, Matrix.numericalRank_eq_card_singularValues_gt K hprod]
  let M := min (Fintype.card n) (Fintype.card m)
  let e : Fin M ↪ ℕ := ⟨Fin.val, fun a b h ↦ Fin.ext h⟩
  have hmap : (Finset.univ.filter fun j : Fin M ↦
        ε * ‖K‖ < (Matrix.toEuclideanLin K).singularValues j.1).map e =
      (Finset.range M).filter fun j : ℕ ↦
        ε * ‖K‖ < (Matrix.toEuclideanLin K).singularValues j := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, e]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.2, hj⟩
    · rintro ⟨hk, hval⟩
      exact ⟨⟨k, hk⟩, hval, rfl⟩
  rw [← hmap, Finset.card_map]

open scoped Matrix.Norms.L2Operator in
/-- Specialization of `relativeNumericalRank_eq_card_singularValues_gt_fintype` to
`Fin m × Fin n`. -/
theorem relativeNumericalRank_eq_card_singularValues_gt {m n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    relativeNumericalRank ε K =
      ((Finset.range (min n m)).filter fun j : ℕ ↦
        ε * ‖K‖ < (Matrix.toEuclideanLin K).singularValues j).card := by
  simpa [Fintype.card_fin] using relativeNumericalRank_eq_card_singularValues_gt_fintype hε K

/-- Banded-plus-feature-sum decomposition `D_mat + ∑_{l=1}^r φ_l(Q) φ_l(K)ᵀ` extending
diagonal-plus-semiseparable structure to banded near-field plus multi-kernel far-field matrices. -/
def bandedPlusFeatureOuterSum {N r : ℕ}
    (D_mat : Matrix (Fin N) (Fin N) ℝ) (φQ φK : Fin r → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  D_mat + ∑ l : Fin r, Matrix.vecMulVec (φQ l) (φK l)

theorem bandedPlusFeatureOuterSum_def {N r : ℕ}
    (D_mat : Matrix (Fin N) (Fin N) ℝ) (φQ φK : Fin r → Fin N → ℝ) :
    bandedPlusFeatureOuterSum D_mat φQ φK =
      D_mat + ∑ l : Fin r, Matrix.vecMulVec (φQ l) (φK l) := by
  rfl

/-! ### Section 3.1: Banded Matrix Modeling of Near-Field Attention -/

/-- Column indices within half-bandwidth `k` of row `i`: `{j : Fin N | |i - j| ≤ k}`. -/
def bandIndices {N : ℕ} (k : ℕ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k

theorem bandIndices_def {N : ℕ} (k : ℕ) (i : Fin N) :
    bandIndices k i = Finset.univ.filter fun j : Fin N ↦ i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k := by
  rfl

theorem mem_bandIndices_iff {N : ℕ} {k : ℕ} {i j : Fin N} :
    j ∈ bandIndices k i ↔ i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k := by
  simp [bandIndices]

theorem self_mem_bandIndices {N : ℕ} (k : ℕ) (i : Fin N) : i ∈ bandIndices k i := by
  simp [mem_bandIndices_iff]

theorem bandIndices_nonempty {N : ℕ} (k : ℕ) (i : Fin N) : (bandIndices k i).Nonempty :=
  ⟨i, self_mem_bandIndices k i⟩

/-- Entrywise band truncation `band_k(S)` zeroing entries outside half-bandwidth `k`. -/
def bandTruncate {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j ∈ bandIndices k i then S i j else 0

theorem bandTruncate_def {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) :
    bandTruncate k S = Matrix.of fun i j ↦ if j ∈ bandIndices k i then S i j else 0 := by
  rfl

@[simp]
theorem bandTruncate_apply {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    bandTruncate k S i j = if j ∈ bandIndices k i then S i j else 0 := by
  rfl

/-- `bandTruncate k S` is `(2k + 1)`-banded in the canonical sense of `Matrix.IsBanded k`. -/
theorem isBanded_bandTruncate {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) :
    (bandTruncate k S).IsBanded k := by
  rw [Matrix.isBanded_iff]
  intro i j hij
  have hnot : j ∉ bandIndices k i := by
    rw [mem_bandIndices_iff]
    omega
  simp [hnot]

/-- Row-wise softmax restricted to the active band `bandIndices k i` (with `0` outside the band),
producing a genuine row-stochastic banded near-field matrix computed exclusively from in-band
score entries. -/
noncomputable def bandedRowSoftmax {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j ∈ bandIndices k i then (bandIndices k i).softmax (S i) j else 0

theorem bandedRowSoftmax_def {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) :
    bandedRowSoftmax k S =
      Matrix.of fun i j ↦ if j ∈ bandIndices k i then (bandIndices k i).softmax (S i) j else 0 := by
  rfl

@[simp]
theorem bandedRowSoftmax_apply {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    bandedRowSoftmax k S i j =
      if j ∈ bandIndices k i then (bandIndices k i).softmax (S i) j else 0 := by
  rfl

/-- Near-field banded attention matrix `D = softmax(band_k((Q * Kᵀ) / √D))` in Equation `(3)`. -/
noncomputable def nearFieldBandedAttentionMatrix {N D : ℕ} (k : ℕ)
    (Q K : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  bandedRowSoftmax k ((1 / Real.sqrt D) • (Q * Kᵀ))

theorem nearFieldBandedAttentionMatrix_def {N D : ℕ} (k : ℕ)
    (Q K : Matrix (Fin N) (Fin D) ℝ) :
    nearFieldBandedAttentionMatrix k Q K = bandedRowSoftmax k ((1 / Real.sqrt D) • (Q * Kᵀ)) := by
  rfl

/-- `bandedRowSoftmax k S` depends only on the in-band truncation `bandTruncate k S`. -/
theorem bandedRowSoftmax_bandTruncate {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) :
    bandedRowSoftmax k (bandTruncate k S) = bandedRowSoftmax k S := by
  ext i j
  simp only [bandedRowSoftmax_apply]
  split_ifs with hj
  · rw [Finset.softmax_apply, Finset.softmax_apply]
    have hnum : bandTruncate k S i j = S i j := by
      rw [bandTruncate_apply]
      split_ifs
      rfl
    rw [hnum]
    congr 1
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hden : bandTruncate k S i j' = S i j' := by
      rw [bandTruncate_apply]
      split_ifs
      rfl
    rw [hden]
  · rfl

/-- Every `bandedRowSoftmax k S` matrix satisfies canonical `Matrix.IsBanded k`. -/
theorem isBanded_bandedRowSoftmax {N : ℕ} (k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) :
    (bandedRowSoftmax k S).IsBanded k := by
  rw [Matrix.isBanded_iff]
  intro i j hij
  have hnot : j ∉ bandIndices k i := by
    rw [mem_bandIndices_iff]
    omega
  simp [hnot]

/-- Every `nearFieldBandedAttentionMatrix k Q K` satisfies canonical `Matrix.IsBanded k`. -/
theorem isBanded_nearFieldBandedAttentionMatrix {N D : ℕ} (k : ℕ)
    (Q K : Matrix (Fin N) (Fin D) ℝ) :
    (nearFieldBandedAttentionMatrix k Q K).IsBanded k :=
  isBanded_bandedRowSoftmax k _

/-! ### Section 3.2: Kernelized Low-Rank Far-Field Attention and Feature Maps -/

/-- Sum of `r` rank-one outer products `∑_{l=1}^r a_l b_lᵀ` in Equation `(4)`. -/
def sumRankOne {N r : ℕ} (a b : Fin r → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ l : Fin r, Matrix.vecMulVec (a l) (b l)

theorem sumRankOne_def {N r : ℕ} (a b : Fin r → Fin N → ℝ) :
    sumRankOne a b = ∑ l : Fin r, Matrix.vecMulVec (a l) (b l) := by
  rfl

@[simp]
theorem sumRankOne_apply {N r : ℕ} (a b : Fin r → Fin N → ℝ) (i j : Fin N) :
    sumRankOne a b i j = ∑ l : Fin r, a l i * b l j := by
  simp [sumRankOne, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Generalized kernel self-attention row `(∑_j kern(q_i, k_j))⁻¹ • ∑_j kern(q_i, k_j) v_j` in
Equation `(6)`. -/
noncomputable def generalizedKernelAttentionRow {N D D_v : ℕ}
    (kern : (Fin D → ℝ) → (Fin D → ℝ) → ℝ)
    (Q K : Matrix (Fin N) (Fin D) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    Fin D_v → ℝ :=
  (∑ j : Fin N, kern (Q i) (K j))⁻¹ • ∑ j : Fin N, kern (Q i) (K j) • V j

theorem generalizedKernelAttentionRow_def {N D D_v : ℕ}
    (kern : (Fin D → ℝ) → (Fin D → ℝ) → ℝ)
    (Q K : Matrix (Fin N) (Fin D) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    generalizedKernelAttentionRow kern Q K V i =
      (∑ j : Fin N, kern (Q i) (K j))⁻¹ • ∑ j : Fin N, kern (Q i) (K j) • V j := by
  rfl

/-- Compact linearized single-kernel attention `(φ(Q) (φ(K)ᵀ V)) ./ (φ(Q) φ(K)ᵀ 1)` in
Equations `(7)`–`(8)`, normalized row-wise by `⟨φ(q_i), ∑_j φ(k_j)⟩`. -/
noncomputable def linearizedSingleKernelAttention {N M D_v : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    Matrix (Fin N) (Fin D_v) ℝ :=
  Matrix.of fun i d ↦
    (dotProduct (φQ i) (∑ j : Fin N, φK j))⁻¹ * ((φQ * (φKᵀ * V)) i d)

theorem linearizedSingleKernelAttention_def {N M D_v : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    linearizedSingleKernelAttention φQ φK V =
      Matrix.of fun i d ↦
        (dotProduct (φQ i) (∑ j : Fin N, φK j))⁻¹ * ((φQ * (φKᵀ * V)) i d) := by
  rfl

@[simp]
theorem linearizedSingleKernelAttention_apply {N M D_v : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ)
    (i : Fin N) (d : Fin D_v) :
    linearizedSingleKernelAttention φQ φK V i d =
      (dotProduct (φQ i) (∑ j : Fin N, φK j))⁻¹ * ((φQ * (φKᵀ * V)) i d) := by
  rfl

/-- Full multi-kernel + banded FMMformer attention
`V̂ = D_mat * V + ∑_{l=1}^r (φ_l(Q) (φ_l(K)ᵀ V)) / (φ_l(Q) φ_l(K)ᵀ 1)` in Equation `(9)`. -/
noncomputable def fmmformerMultiKernelAttention {N M D_v r : ℕ}
    (D_mat : Matrix (Fin N) (Fin N) ℝ)
    (φQ φK : Fin r → Matrix (Fin N) (Fin M) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    Matrix (Fin N) (Fin D_v) ℝ :=
  D_mat * V + ∑ l : Fin r, linearizedSingleKernelAttention (φQ l) (φK l) V

theorem fmmformerMultiKernelAttention_def {N M D_v r : ℕ}
    (D_mat : Matrix (Fin N) (Fin N) ℝ)
    (φQ φK : Fin r → Matrix (Fin N) (Fin M) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) :
    fmmformerMultiKernelAttention D_mat φQ φK V =
      D_mat * V + ∑ l : Fin r, linearizedSingleKernelAttention (φQ l) (φK l) V := by
  rfl

/-- Causal-masked linearized kernel attention row truncating the key/value sum to `j ≤ i`. -/
noncomputable def causalLinearizedKernelAttentionRow {N M D_v : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    Fin D_v → ℝ :=
  let prefixIdx := Finset.univ.filter fun j : Fin N ↦ j ≤ i
  (dotProduct (φQ i) (∑ j ∈ prefixIdx, φK j))⁻¹ •
    Matrix.vecMul (φQ i) (∑ j ∈ prefixIdx, Matrix.vecMulVec (φK j) (V j))

theorem causalLinearizedKernelAttentionRow_def {N M D_v : ℕ}
    (φQ φK : Matrix (Fin N) (Fin M) ℝ) (V : Matrix (Fin N) (Fin D_v) ℝ) (i : Fin N) :
    causalLinearizedKernelAttentionRow φQ φK V i =
      (dotProduct (φQ i) (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ i), φK j))⁻¹ •
        Matrix.vecMul (φQ i)
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ i), Matrix.vecMulVec (φK j) (V j)) := by
  rfl

/-- Symmetric multi-feature outer-product matrix
`L(x) = ∑_{l=1}^r φ_l(x) φ_l(x)ᵀ ∈ ℝ^{N × N}` in Equation `(10)`. -/
def multiKernelMatrix {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ l : Fin r, Matrix.vecMulVec (φ l x) (φ l x)

theorem multiKernelMatrix_def {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) :
    multiKernelMatrix φ x = ∑ l : Fin r, Matrix.vecMulVec (φ l x) (φ l x) := by
  rfl

@[simp]
theorem multiKernelMatrix_apply {N n r : ℕ}
    (φ : Fin r → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) (i j : Fin N) :
    multiKernelMatrix φ x i j = ∑ l : Fin r, φ l x i * φ l x j := by
  simp [multiKernelMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Exponential Linear Unit activation `elu(t) = t` for `t ≥ 0` and `exp(t) - 1` for `t < 0`. -/
noncomputable def elu (t : ℝ) : ℝ :=
  if 0 ≤ t then t else Real.exp t - 1

theorem elu_def (t : ℝ) : elu t = if 0 ≤ t then t else Real.exp t - 1 := by
  rfl

@[simp]
theorem elu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : elu t = t := by
  rw [elu]
  split_ifs
  rfl

@[simp]
theorem elu_of_neg {t : ℝ} (ht : t < 0) : elu t = Real.exp t - 1 := by
  rw [elu]
  split_ifs
  · linarith
  · rfl

/-- First FMMformer feature map `φ₁(x)_i = elu(x_i) + 1`. -/
noncomputable def fmmFeature₁ {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ elu (x i) + 1

theorem fmmFeature₁_def {N : ℕ} (x : Fin N → ℝ) :
    fmmFeature₁ x = fun i ↦ elu (x i) + 1 := by
  rfl

@[simp]
theorem fmmFeature₁_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    fmmFeature₁ x i = elu (x i) + 1 := by
  rfl

/-- Second FMMformer feature map `φ₂(x)_i = elu(-x_i) + 1`. -/
noncomputable def fmmFeature₂ {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ elu (-x i) + 1

theorem fmmFeature₂_def {N : ℕ} (x : Fin N → ℝ) :
    fmmFeature₂ x = fun i ↦ elu (-x i) + 1 := by
  rfl

@[simp]
theorem fmmFeature₂_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    fmmFeature₂ x i = elu (-x i) + 1 := by
  rfl

/-- Third FMMformer feature map `φ₃(x)_i = tanh(x_i)`. -/
noncomputable def fmmFeature₃ {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ Real.tanh (x i)

theorem fmmFeature₃_def {N : ℕ} (x : Fin N → ℝ) :
    fmmFeature₃ x = fun i ↦ Real.tanh (x i) := by
  rfl

@[simp]
theorem fmmFeature₃_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    fmmFeature₃ x i = Real.tanh (x i) := by
  rfl

/-- Indexed family `(φ₁, φ₂, φ₃)` of the three FMMformer feature maps on `ℝ^N`. -/
noncomputable def fmmFeatureFamily {N : ℕ} : Fin 3 → (Fin N → ℝ) → (Fin N → ℝ)
  | 0 => fmmFeature₁
  | 1 => fmmFeature₂
  | 2 => fmmFeature₃

@[simp]
theorem fmmFeatureFamily_zero {N : ℕ} :
    (fmmFeatureFamily 0 : (Fin N → ℝ) → (Fin N → ℝ)) = fmmFeature₁ := by
  rfl

@[simp]
theorem fmmFeatureFamily_one {N : ℕ} :
    (fmmFeatureFamily 1 : (Fin N → ℝ) → (Fin N → ℝ)) = fmmFeature₂ := by
  rfl

@[simp]
theorem fmmFeatureFamily_two {N : ℕ} :
    (fmmFeatureFamily 2 : (Fin N → ℝ) → (Fin N → ℝ)) = fmmFeature₃ := by
  rfl

end Papers.arxiv_2108_02347
