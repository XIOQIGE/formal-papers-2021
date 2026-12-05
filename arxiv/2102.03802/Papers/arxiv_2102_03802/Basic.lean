module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "Dimension Free
   Generalization Bounds for Non Linear Metric Learning", arXiv:2102.03802 (v1),
   https://arxiv.org/abs/2102.03802. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.Analysis.Matrix.Order

/-!
# Foundations for Nonlinear Metric Learning Generalization Bounds

Core definitions, matrix-norm comparisons, Lipschitz estimates, and PAC Rademacher generalization
bounds for single-layer nonlinear metric learning embeddings $f^*_A(x) = \phi(A^{\mathsf{T}} x)$
with normalized squared Euclidean distance $\zeta_k(x, x') = \frac{1}{k}\|x - x'\|_2^2$.

## Source correspondence

- Equations ``, ``,
  ``: `normalizedSqDist`, `inducedDistance`,
  `embeddingDistanceClass`, `sampleDistanceVectors`, `singleLayerEmbedding`.
- Section 2 (``), Equations ``,
  ``, ``,
  ``, ``:
  `marginLoss`, `empiricalRisk`, `expectedRisk`, `quadraticMetricRisk`, `colL2L1Ball`,
  `spectralColL2L1Ball`, `boundedAmplificationBall`, `empiricalPairwiseLoss`,
  `pac_generalization_bound_metricLearning_loss`, `pac_generalization_bound_metricLearning_abs`.
- Appendix A (``, ``) & Appendix B
  (``): `abs_normalizedSqDist_sub_le`,
  `norm_singleLayerEmbedding_le`, `euclDist_sampleDistance_le_frobeniusNorm`,
  `colL2L1Norm_le_mul_maxColEuclideanNorm`, `spectralNorm_le_sqrt_mul_maxColEuclideanNorm`,
  `boundedAmplificationBall_subset_spectralColL2L1Ball`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Sections 3 and
4.2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2102_03802

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a]

/-! ### Row/Column Euclidean Embeddings and Normalized Distance -/

section EmbeddingsAndDistance

/-- The $i$-th row of a real $n \times d$ matrix in `EuclideanSpace ℝ (Fin d)`. -/
def rowVec {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (X.row i)

lemma rowVec_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    rowVec X i = (EuclideanSpace.equiv (Fin d) ℝ).symm (X.row i) := rfl

@[simp, grind =] theorem rowVec_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) (r : Fin d) : (rowVec X i).ofLp r = X i r := rfl

/-- Squared Euclidean norm of `rowVec X i`. -/
theorem norm_rowVec_sq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    ‖rowVec X i‖ ^ 2 = ∑ r : Fin d, X i r ^ 2 := by
  rw [rowVec_def, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

/-- `‖rowVec X i‖` equals `X.rowL2Norm i`. -/
theorem norm_rowVec_eq_rowL2Norm {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    ‖rowVec X i‖ = X.rowL2Norm i := by rw [rowVec_def, X.rowL2Norm_eq_norm_toLp]; rfl

/-- Continuity of `X ↦ rowVec X i`. -/
@[fun_prop] theorem continuous_rowVec {n d : ℕ} (i : Fin n) :
    Continuous (fun X : Matrix (Fin n) (Fin d) ℝ ↦ rowVec X i) := by
  change Continuous ((EuclideanSpace.equiv (Fin d) ℝ).symm ∘
    fun (X : Matrix (Fin n) (Fin d) ℝ) (r : Fin d) ↦ X i r)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun r ↦ continuous_apply_apply i r)

/-- The $j$-th column of a real $d \times k$ matrix in `EuclideanSpace ℝ (Fin d)`. -/
def colVec {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (A.col j)

lemma colVec_def {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (j : Fin k) :
    colVec A j = (EuclideanSpace.equiv (Fin d) ℝ).symm (A.col j) := rfl

@[simp, grind =] theorem colVec_apply {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (j : Fin k) (r : Fin d) : (colVec A j).ofLp r = A r j := rfl

/-- Squared Euclidean norm of `colVec A j`. -/
theorem norm_colVec_sq {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (j : Fin k) :
    ‖colVec A j‖ ^ 2 = ∑ r : Fin d, A r j ^ 2 := by
  rw [colVec_def, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

/-- `‖colVec A j‖` equals `A.colL2Norm j`. -/
theorem norm_colVec_eq_colL2Norm {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (j : Fin k) :
    ‖colVec A j‖ = A.colL2Norm j := by
  rw [colVec_def, Matrix.colL2Norm_def, Aᵀ.rowL2Norm_eq_norm_toLp]; rfl

/-- Continuity of `A ↦ colVec A j`. -/
@[fun_prop] theorem continuous_colVec {d k : ℕ} (j : Fin k) :
    Continuous (fun A : Matrix (Fin d) (Fin k) ℝ ↦ colVec A j) := by
  change Continuous ((EuclideanSpace.equiv (Fin d) ℝ).symm ∘
    fun (A : Matrix (Fin d) (Fin k) ℝ) (r : Fin d) ↦ A r j)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun r ↦ continuous_apply_apply r j)

/-- Normalized squared Euclidean distance $\zeta_k(x, x') = \frac{1}{k}\|x - x'\|_2^2$ on
`EuclideanSpace ℝ (Fin k)`. -/
def normalizedSqDist (k : ℕ) (x x' : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (k : ℝ)⁻¹ * ‖x - x'‖ ^ 2

lemma normalizedSqDist_def (k : ℕ) (x x' : EuclideanSpace ℝ (Fin k)) :
    normalizedSqDist k x x' = (k : ℝ)⁻¹ * ‖x - x'‖ ^ 2 := rfl

/-- Coordinate sum formula $\zeta_k(x, x') = \frac{1}{k}\sum_{j=1}^k (x_j - x'_j)^2$. -/
theorem normalizedSqDist_eq_sum (k : ℕ) (x x' : EuclideanSpace ℝ (Fin k)) :
    normalizedSqDist k x x' = (k : ℝ)⁻¹ * ∑ j : Fin k, (x.ofLp j - x'.ofLp j) ^ 2 := by
  rw [normalizedSqDist_def, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

/-- `normalizedSqDist` is nonnegative. -/
theorem normalizedSqDist_nonneg (k : ℕ) (x x' : EuclideanSpace ℝ (Fin k)) :
    0 ≤ normalizedSqDist k x x' := by rw [normalizedSqDist_def]; positivity

/-- Symmetry of `normalizedSqDist`. -/
theorem normalizedSqDist_symm (k : ℕ) (x x' : EuclideanSpace ℝ (Fin k)) :
    normalizedSqDist k x x' = normalizedSqDist k x' x := by
  rw [normalizedSqDist_def, normalizedSqDist_def, norm_sub_rev]

@[simp] theorem normalizedSqDist_self (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    normalizedSqDist k x x = 0 := by simp [normalizedSqDist_def]

/-- Continuity of `normalizedSqDist`. -/
@[fun_prop] theorem continuous_normalizedSqDist (k : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      normalizedSqDist k p.1 p.2) := by
  simp_rw [normalizedSqDist_def]; fun_prop

/-- Row-wise normalized squared distance $\hat{\zeta}_k : \mathbb{R}^{n \times 2k} \to \mathbb{R}^n$
applying $\zeta_k$ to the left and right $k$-column blocks of each row. -/
def pairedRowNormalizedSqDist (n k : ℕ) (W : Matrix (Fin n) (Fin (2 * k)) ℝ) (i : Fin n) : ℝ :=
  normalizedSqDist k
    ((EuclideanSpace.equiv (Fin k) ℝ).symm fun j ↦
      W i (Fin.cast (two_mul k).symm (Fin.castAdd k j)))
    ((EuclideanSpace.equiv (Fin k) ℝ).symm fun j ↦
      W i (Fin.cast (two_mul k).symm (Fin.natAdd k j)))

/-- Definitional expansion of `pairedRowNormalizedSqDist`. -/
lemma pairedRowNormalizedSqDist_def (n k : ℕ) (W : Matrix (Fin n) (Fin (2 * k)) ℝ) (i : Fin n) :
    pairedRowNormalizedSqDist n k W i =
      normalizedSqDist k
        ((EuclideanSpace.equiv (Fin k) ℝ).symm fun j ↦
          W i (Fin.cast (two_mul k).symm (Fin.castAdd k j)))
        ((EuclideanSpace.equiv (Fin k) ℝ).symm fun j ↦
          W i (Fin.cast (two_mul k).symm (Fin.natAdd k j))) := rfl

/-- Coordinate sum formula for `pairedRowNormalizedSqDist`. -/
theorem pairedRowNormalizedSqDist_eq_sum (n k : ℕ) (W : Matrix (Fin n) (Fin (2 * k)) ℝ)
    (i : Fin n) :
    pairedRowNormalizedSqDist n k W i =
      (k : ℝ)⁻¹ * ∑ j : Fin k,
        (W i (Fin.cast (two_mul k).symm (Fin.castAdd k j)) -
          W i (Fin.cast (two_mul k).symm (Fin.natAdd k j))) ^ 2 := by
  rw [pairedRowNormalizedSqDist_def, normalizedSqDist_eq_sum]
  rfl

/-- Single-layer neural embedding $f^*_A(x) = \phi(A^{\mathsf{T}} x) \in \mathbb{R}^k$ with
coordinatewise nonlinearity $\phi : \mathbb{R} \to \mathbb{R}$. -/
def singleLayerEmbedding {d k : ℕ} (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm fun j ↦ ϕ ⟪colVec A j, x⟫

/-- Definitional expansion of `singleLayerEmbedding`. -/
lemma singleLayerEmbedding_def {d k : ℕ} (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    singleLayerEmbedding ϕ A x =
      (EuclideanSpace.equiv (Fin k) ℝ).symm fun j ↦ ϕ ⟪colVec A j, x⟫ := rfl

@[simp, grind =]
theorem singleLayerEmbedding_apply {d k : ℕ} (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin k) :
    (singleLayerEmbedding ϕ A x).ofLp j = ϕ ⟪colVec A j, x⟫ := rfl

/-- Matrix-vector product expression `(singleLayerEmbedding ϕ A x).ofLp j = ϕ ((Aᵀ *ᵥ x.ofLp) j)`.
-/
theorem singleLayerEmbedding_apply_mulVec {d k : ℕ} (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin k) :
    (singleLayerEmbedding ϕ A x).ofLp j = ϕ ((Aᵀ *ᵥ x.ofLp) j) := by
  rw [singleLayerEmbedding_apply]
  congr 1
  rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, colVec_apply, Matrix.transpose_apply, mul_comm]

/-- Product-matrix entry expression on sample rows:
`(singleLayerEmbedding ϕ A (rowVec X i)).ofLp j = ϕ ((X * A) i j)`. -/
theorem singleLayerEmbedding_apply_rowVec {n d k : ℕ} (ϕ : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (A : Matrix (Fin d) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    (singleLayerEmbedding ϕ A (rowVec X i)).ofLp j = ϕ ((X * A) i j) := by
  simp only [singleLayerEmbedding_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    colVec_apply, rowVec_apply, Matrix.mul_apply]

/-- Continuity of `A ↦ singleLayerEmbedding ϕ A x` when `ϕ` is continuous. -/
@[fun_prop]
theorem continuous_singleLayerEmbedding {d k : ℕ} {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun A : Matrix (Fin d) (Fin k) ℝ ↦ singleLayerEmbedding ϕ A x) := by
  change Continuous ((EuclideanSpace.equiv (Fin k) ℝ).symm ∘
    fun (A : Matrix (Fin d) (Fin k) ℝ) (j : Fin k) ↦ ϕ ⟪colVec A j, x⟫)
  exact (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ hϕ.comp ((continuous_colVec j).inner continuous_const))

/-- Induced pseudo-distance $\rho_{k, f^*_A}(x, x') = \frac{1}{k}\|\phi(A^{\mathsf{T}} x) -
\phi(A^{\mathsf{T}} x')\|_2^2$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
def inducedDistance {d k : ℕ} (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  normalizedSqDist k (singleLayerEmbedding ϕ A x) (singleLayerEmbedding ϕ A x')

/-- Definitional expansion of `inducedDistance`. -/
lemma inducedDistance_def {d k : ℕ} (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    inducedDistance ϕ A x x' =
      normalizedSqDist k (singleLayerEmbedding ϕ A x) (singleLayerEmbedding ϕ A x') := rfl

/-- Coordinate sum formula for `inducedDistance`. -/
theorem inducedDistance_eq_sum {d k : ℕ} (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    inducedDistance ϕ A x x' =
      (k : ℝ)⁻¹ * ∑ j : Fin k, (ϕ ⟪colVec A j, x⟫ - ϕ ⟪colVec A j, x'⟫) ^ 2 := by
  rw [inducedDistance_def, normalizedSqDist_eq_sum]
  rfl

/-- `inducedDistance` is nonnegative. -/
theorem inducedDistance_nonneg {d k : ℕ} (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : 0 ≤ inducedDistance ϕ A x x' :=
  normalizedSqDist_nonneg _ _ _

/-- Symmetry of `inducedDistance`. -/
theorem inducedDistance_symm {d k : ℕ} (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    inducedDistance ϕ A x x' = inducedDistance ϕ A x' x :=
  normalizedSqDist_symm _ _ _

@[simp]
theorem inducedDistance_self {d k : ℕ} (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : inducedDistance ϕ A x x = 0 :=
  normalizedSqDist_self _ _

/-- Continuity of `A ↦ inducedDistance ϕ A x x'` when `ϕ` is continuous. -/
@[fun_prop]
theorem continuous_inducedDistance {d k : ℕ} {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun A : Matrix (Fin d) (Fin k) ℝ ↦ inducedDistance ϕ A x x') := by
  unfold inducedDistance
  fun_prop

/-- Family $\mathcal{F}(\mathcal{G}) = \{ (x, x') \mapsto \rho_{k, f^*_A}(x, x') \mid A \in
\mathcal{G} \}$ of pairwise distance functions induced by $\mathcal{G} \subseteq \mathbb{R}^{d
\times k}$. -/
def embeddingDistanceClass {d k : ℕ} (ϕ : ℝ → ℝ) (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ A ∈ 𝒢, f = fun p ↦ inducedDistance ϕ A p.1 p.2}

/-- Definitional expansion of `embeddingDistanceClass`. -/
lemma embeddingDistanceClass_def {d k : ℕ} (ϕ : ℝ → ℝ) (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) :
    embeddingDistanceClass ϕ 𝒢 =
      {f | ∃ A ∈ 𝒢, f = fun p ↦ inducedDistance ϕ A p.1 p.2} := rfl

@[simp, grind =]
theorem mem_embeddingDistanceClass_iff {d k : ℕ} (ϕ : ℝ → ℝ)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ))
    (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    f ∈ embeddingDistanceClass ϕ 𝒢 ↔ ∃ A ∈ 𝒢, f = fun p ↦ inducedDistance ϕ A p.1 p.2 :=
  Iff.rfl

/-- Sample evaluation vector family $\mathcal{F}_{X, X', k}(\mathcal{G}) \subset \mathbb{R}^n$
for row pairs $(x_i, x'_i)$ of $X, X' \in \mathbb{R}^{n \times d}$. -/
def sampleDistanceVectors {n d k : ℕ} (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) : Set (Fin n → ℝ) :=
  {v | ∃ A ∈ 𝒢, v = fun i ↦ inducedDistance ϕ A (rowVec X i) (rowVec X' i)}

/-- Definitional expansion of `sampleDistanceVectors`. -/
lemma sampleDistanceVectors_def {n d k : ℕ} (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) :
    sampleDistanceVectors X X' ϕ 𝒢 =
      {v | ∃ A ∈ 𝒢, v = fun i ↦ inducedDistance ϕ A (rowVec X i) (rowVec X' i)} := rfl

@[simp, grind =]
theorem mem_sampleDistanceVectors_iff {n d k : ℕ} (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) (v : Fin n → ℝ) :
    v ∈ sampleDistanceVectors X X' ϕ 𝒢 ↔
      ∃ A ∈ 𝒢, v = fun i ↦ inducedDistance ϕ A (rowVec X i) (rowVec X' i) :=
  Iff.rfl

/-- Nonemptiness of `sampleDistanceVectors X X' ϕ 𝒢` is equivalent to `𝒢.Nonempty`. -/
theorem sampleDistanceVectors_nonempty_iff {n d k : ℕ} (X X' : Matrix (Fin n) (Fin d) ℝ)
    (ϕ : ℝ → ℝ) (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) :
    (sampleDistanceVectors X X' ϕ 𝒢).Nonempty ↔ 𝒢.Nonempty := by
  constructor
  · rintro ⟨_, A, hA, rfl⟩; exact ⟨A, hA⟩
  · rintro ⟨A, hA⟩; exact ⟨_, A, hA, rfl⟩

/-- `sampleDistanceVectors X X' ϕ 𝒢` is the sample restriction of `embeddingDistanceClass ϕ 𝒢`.
-/
theorem sampleDistanceVectors_eq_image {n d k : ℕ} (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) :
    sampleDistanceVectors X X' ϕ 𝒢 =
      (fun f i ↦ f (rowVec X i, rowVec X' i)) '' embeddingDistanceClass ϕ 𝒢 := by
  ext v
  simp only [mem_sampleDistanceVectors_iff, mem_image, mem_embeddingDistanceClass_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨fun p ↦ inducedDistance ϕ A p.1 p.2, ⟨A, hA, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, rfl⟩

/-- Coordinatewise Rademacher complexity of `sampleDistanceVectors` equals the empirical Rademacher
complexity of `embeddingDistanceClass` on the sample pairs. -/
theorem rademacherComplexity_sampleDistanceVectors_eq_empirical {n d k : ℕ}
    (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ) (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) :
    ProbabilityTheory.rademacherComplexity (sampleDistanceVectors X X' ϕ 𝒢) =
      ProbabilityTheory.empiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢)
        (fun i ↦ (rowVec X i, rowVec X' i)) := by
  rw [sampleDistanceVectors_eq_image,
    ← ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity]

/-- Absolute Rademacher complexity of `sampleDistanceVectors` equals the absolute empirical
Rademacher complexity of `embeddingDistanceClass` on the sample pairs. -/
theorem absRademacherComplexity_sampleDistanceVectors_eq_absEmpirical {n d k : ℕ}
    (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ) (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) :
    ProbabilityTheory.absRademacherComplexity (sampleDistanceVectors X X' ϕ 𝒢) =
      ProbabilityTheory.absEmpiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢)
        (fun i ↦ (rowVec X i, rowVec X' i)) := by
  rw [sampleDistanceVectors_eq_image,
    ← ProbabilityTheory.absEmpiricalRademacherComplexity_eq_absRademacherComplexity]

end EmbeddingsAndDistance

/-! ### Frobenius and Spectral Norm Lemmas, Parameter Balls, and Norm Comparisons -/

section MatrixNormsAndBalls

/-- Squared Frobenius norm identity `‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2` for real matrices. -/
theorem frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared Frobenius norm equals the sum of squared Euclidean column norms. -/
theorem frobenius_norm_sq_eq_sum_colL2Norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ j : n, A.colL2Norm j ^ 2 := by
  rw [frobenius_norm_sq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (A.colL2Norm_sq j).symm

private lemma frobenius_norm_sub_sq {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ‖A - B‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j - B i j) ^ 2 := by
  simpa using frobenius_norm_sq (A - B)

/-- Every Euclidean column norm is bounded by the Frobenius norm `‖A‖`. -/
theorem colL2Norm_le_frobenius_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (j : n) : A.colL2Norm j ≤ ‖A‖ := by
  refine le_of_sq_le_sq_nonneg (norm_nonneg A) ?_
  rw [frobenius_norm_sq_eq_sum_colL2Norm_sq]
  exact Finset.single_le_sum (fun r _ ↦ sq_nonneg (A.colL2Norm r)) (Finset.mem_univ j)

/-- Frobenius norm is at most the mixed $(2,1)$ column norm: `‖A‖ ≤ A.colL2L1Norm`. -/
theorem frobenius_norm_le_colL2L1Norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ≤ A.colL2L1Norm := by
  refine le_of_sq_le_sq_nonneg A.colL2L1Norm_nonneg ?_
  rw [frobenius_norm_sq_eq_sum_colL2Norm_sq, A.colL2L1Norm_eq_sum_colL2Norm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ A.colL2Norm_nonneg j

private lemma norm_mulVec_toLp_le_spectralNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x.ofLp)‖ ≤ Matrix.spectralNorm A * ‖x‖ :=
  Matrix.norm_toEuclideanLin_le_spectralNorm A x

/-- Transpose matrix-vector Euclidean norm bound
`‖toEuclidean (Aᵀ *ᵥ x)‖ ≤ Matrix.spectralNorm A * ‖x‖`. -/
theorem norm_transpose_mulVec_toLp_le_spectralNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ m) :
    ‖(EuclideanSpace.equiv n ℝ).symm (Aᵀ *ᵥ x.ofLp)‖ ≤ Matrix.spectralNorm A * ‖x‖ := by
  classical
  rw [← Matrix.spectralNorm_transpose]
  exact norm_mulVec_toLp_le_spectralNorm Aᵀ x

/-- Every Euclidean column norm is bounded by `Matrix.spectralNorm A`. -/
theorem colL2Norm_le_spectralNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (j : n) : A.colL2Norm j ≤ Matrix.spectralNorm A := by
  rw [Matrix.colL2Norm_def]
  let e : EuclideanSpace ℝ n := PiLp.single 2 j 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hmul : A *ᵥ e.ofLp = Aᵀ.row j := by
    ext i
    simp [Matrix.mulVec, dotProduct, e]
  have hnorm : ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ e.ofLp)‖ = Aᵀ.rowL2Norm j := by
    rw [hmul, Aᵀ.rowL2Norm_eq_norm_toLp]
    rfl
  calc Aᵀ.rowL2Norm j
      = ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ e.ofLp)‖ := hnorm.symm
    _ ≤ Matrix.spectralNorm A * ‖e‖ := norm_mulVec_toLp_le_spectralNorm A e
    _ = Matrix.spectralNorm A := by rw [he, mul_one]

/-- Mixed $(2,1)$-norm ball $\mathcal{J}_a^k = \{A \in \mathbb{R}^{d \times k} \mid \|A\|_{2,1}
\le a\}$. -/
def colL2L1Ball (d k : ℕ) (a : ℝ) : Set (Matrix (Fin d) (Fin k) ℝ) :=
  {A | A.colL2L1Norm ≤ a}

/-- Definitional expansion of `colL2L1Ball`. -/
lemma colL2L1Ball_def (d k : ℕ) (a : ℝ) :
    colL2L1Ball d k a = {A : Matrix (Fin d) (Fin k) ℝ | A.colL2L1Norm ≤ a} := rfl

@[simp, grind =]
theorem mem_colL2L1Ball_iff {d k : ℕ} {a : ℝ} {A : Matrix (Fin d) (Fin k) ℝ} :
    A ∈ colL2L1Ball d k a ↔ A.colL2L1Norm ≤ a :=
  Iff.rfl

/-- Spectrally and $(2,1)$-norm bounded matrix ball $\mathcal{J}_{a, a'}^k = \{A \in \mathbb{R}^{d
\times k} \mid \|A\|_{2,1} \le a \text{ and } \|A\|_{\mathrm{op}} \le a'\}$. -/
def spectralColL2L1Ball (d k : ℕ) (a a' : ℝ) : Set (Matrix (Fin d) (Fin k) ℝ) :=
  {A | A.colL2L1Norm ≤ a ∧ Matrix.spectralNorm A ≤ a'}

/-- Definitional expansion of `spectralColL2L1Ball`. -/
lemma spectralColL2L1Ball_def (d k : ℕ) (a a' : ℝ) :
    spectralColL2L1Ball d k a a' =
      {A : Matrix (Fin d) (Fin k) ℝ | A.colL2L1Norm ≤ a ∧ Matrix.spectralNorm A ≤ a'} := rfl

@[simp, grind =]
theorem mem_spectralColL2L1Ball_iff {d k : ℕ} {a a' : ℝ} {A : Matrix (Fin d) (Fin k) ℝ} :
    A ∈ spectralColL2L1Ball d k a a' ↔ A.colL2L1Norm ≤ a ∧ Matrix.spectralNorm A ≤ a' :=
  Iff.rfl

/-- Bounded amplification ball $\mathcal{G}_a^k = \{A \in \mathbb{R}^{d \times k} \mid
\|A\|_{2,\infty} \le a\}$. -/
def boundedAmplificationBall (d k : ℕ) (a : ℝ) : Set (Matrix (Fin d) (Fin k) ℝ) :=
  {A | A.maxColEuclideanNorm ≤ a}

/-- Definitional expansion of `boundedAmplificationBall`. -/
lemma boundedAmplificationBall_def (d k : ℕ) (a : ℝ) :
    boundedAmplificationBall d k a =
      {A : Matrix (Fin d) (Fin k) ℝ | A.maxColEuclideanNorm ≤ a} := rfl

@[simp, grind =]
theorem mem_boundedAmplificationBall_iff {d k : ℕ} {a : ℝ} {A : Matrix (Fin d) (Fin k) ℝ} :
    A ∈ boundedAmplificationBall d k a ↔ A.maxColEuclideanNorm ≤ a :=
  Iff.rfl

/-- Zero matrix belongs to `boundedAmplificationBall d k a` whenever `0 ≤ a`. -/
theorem zero_mem_boundedAmplificationBall {d k : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    (0 : Matrix (Fin d) (Fin k) ℝ) ∈ boundedAmplificationBall d k a := by
  simp [ha]

/-- Mixed $(2,1)$-norm bound: $\|A\|_{2,1} \le k \|A\|_{2,\infty}$. -/
theorem colL2L1Norm_le_mul_maxColEuclideanNorm {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) :
    A.colL2L1Norm ≤ (k : ℝ) * A.maxColEuclideanNorm := by
  rw [A.colL2L1Norm_eq_sum_colL2Norm]
  refine (Finset.sum_le_sum fun j _ ↦ A.colL2Norm_le_maxColEuclideanNorm j).trans_eq ?_
  simp

/-- Spectral norm bound in terms of the $(2,\infty)$-norm: $\|A\|_{\mathrm{op}} \le \sqrt{k}
\|A\|_{2,\infty}$. -/
theorem spectralNorm_le_sqrt_mul_maxColEuclideanNorm {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) :
    Matrix.spectralNorm A ≤ Real.sqrt k * A.maxColEuclideanNorm := by
  rw [← Matrix.spectralNorm_transpose]
  have hC : 0 ≤ Real.sqrt k * A.maxColEuclideanNorm :=
    mul_nonneg (Real.sqrt_nonneg _) A.maxColEuclideanNorm_nonneg
  refine (Matrix.spectralNorm_le_iff hC).mpr fun v ↦ ?_
  refine le_of_sq_le_sq_nonneg (mul_nonneg hC (norm_nonneg v)) ?_
  have hTv_sq : ‖Aᵀ.toEuclideanLin v‖ ^ 2 = ∑ j : Fin k, ⟪colVec A j, v⟫ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    change (Aᵀ *ᵥ v.ofLp) j = _
    rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, colVec_apply, Matrix.transpose_apply, mul_comm]
  rw [hTv_sq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  calc ∑ j : Fin k, ⟪colVec A j, v⟫ ^ 2
      ≤ ∑ j : Fin k, (‖colVec A j‖ * ‖v‖) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← sq_abs ⟪colVec A j, v⟫]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (colVec A j) v) 2
    _ ≤ ∑ _j : Fin k, (A.maxColEuclideanNorm * ‖v‖) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hcol : ‖colVec A j‖ ≤ A.maxColEuclideanNorm := by
          rw [norm_colVec_eq_colL2Norm]
          exact A.colL2Norm_le_maxColEuclideanNorm j
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hcol (norm_nonneg v)) 2
    _ = (k : ℝ) * A.maxColEuclideanNorm ^ 2 * ‖v‖ ^ 2 := by
        simp [mul_pow, mul_assoc]

/-- Every bounded-amplification matrix lies in the corresponding spectral-$(2,1)$ ball:
$\mathcal{G}_a^k \subseteq \mathcal{J}_{ka, \sqrt{k}a}^k$. -/
theorem boundedAmplificationBall_subset_spectralColL2L1Ball {d k : ℕ} {a : ℝ} :
    boundedAmplificationBall d k a ⊆ spectralColL2L1Ball d k ((k : ℝ) * a) (Real.sqrt k * a) := by
  intro A hA
  rw [mem_boundedAmplificationBall_iff] at hA
  rw [mem_spectralColL2L1Ball_iff]
  exact ⟨(colL2L1Norm_le_mul_maxColEuclideanNorm A).trans
      (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg k)),
    (spectralNorm_le_sqrt_mul_maxColEuclideanNorm A).trans
      (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg k))⟩

end MatrixNormsAndBalls

/-! ### Lipschitz Continuity of `normalizedSqDist` and Embedding Stability -/

section LipschitzAndStability

/-- Sharp constant-$4$ local Lipschitz bound for $\zeta_k$:
$|\zeta_k(x, x') - \zeta_k(y, y')| \le \frac{4\gamma}{k} (\|x - y\|_2 + \|x' - y'\|_2)$. -/
theorem abs_normalizedSqDist_sub_le_four {k : ℕ} (hk : 0 < k)
    (x x' y y' : EuclideanSpace ℝ (Fin k)) :
    let γ := max (max ‖x‖ ‖x'‖) (max ‖y‖ ‖y'‖)
    |normalizedSqDist k x x' - normalizedSqDist k y y'| ≤
      (4 * γ / k) * (‖x - y‖ + ‖x' - y'‖) := by
  intro γ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hx : ‖x‖ ≤ γ := (le_max_left _ _).trans (le_max_left _ _)
  have hx' : ‖x'‖ ≤ γ := (le_max_right _ _).trans (le_max_left _ _)
  have hy : ‖y‖ ≤ γ := (le_max_left _ _).trans (le_max_right _ _)
  have hy' : ‖y'‖ ≤ γ := (le_max_right _ _).trans (le_max_right _ _)
  set u := x - x'
  set v := y - y'
  have huv_eq : ‖u‖ ^ 2 - ‖v‖ ^ 2 = ⟪u + v, u - v⟫ := by
    rw [inner_add_left, inner_sub_right u u v, inner_sub_right v u v,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
    ring
  have huv_sum : ‖u + v‖ ≤ 4 * γ := by
    calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ ≤ (‖x‖ + ‖x'‖) + (‖y‖ + ‖y'‖) := add_le_add (norm_sub_le x x') (norm_sub_le y y')
      _ ≤ (γ + γ) + (γ + γ) := add_le_add (add_le_add hx hx') (add_le_add hy hy')
      _ = 4 * γ := by ring
  have huv_sub : ‖u - v‖ ≤ ‖x - y‖ + ‖x' - y'‖ := by
    have hrew : u - v = (x - y) - (x' - y') := by dsimp [u, v]; abel
    rw [hrew]
    exact norm_sub_le (x - y) (x' - y')
  have hnorm_sq : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 4 * γ * (‖x - y‖ + ‖x' - y'‖) := by
    rw [huv_eq]
    calc |⟪u + v, u - v⟫|
        ≤ ‖u + v‖ * ‖u - v‖ := abs_real_inner_le_norm (u + v) (u - v)
      _ ≤ (4 * γ) * (‖x - y‖ + ‖x' - y'‖) :=
          mul_le_mul huv_sum huv_sub (norm_nonneg (u - v)) (by positivity)
  rw [normalizedSqDist_def, normalizedSqDist_def, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hk_pos)]
  calc (k : ℝ)⁻¹ * |‖u‖ ^ 2 - ‖v‖ ^ 2|
      ≤ (k : ℝ)⁻¹ * (4 * γ * (‖x - y‖ + ‖x' - y'‖)) :=
        mul_le_mul_of_nonneg_left hnorm_sq (inv_nonneg.mpr hk_pos.le)
    _ = (4 * γ / k) * (‖x - y‖ + ‖x' - y'‖) := by ring

/-- Local Lipschitz bound for $\zeta_k$ with factor $8$:
$|\zeta_k(x, x') - \zeta_k(y, y')| \le \frac{8\gamma}{k} (\|x - y\|_2 + \|x' - y'\|_2)$. -/
theorem abs_normalizedSqDist_sub_le {k : ℕ} (hk : 0 < k)
    (x x' y y' : EuclideanSpace ℝ (Fin k)) :
    let γ := max (max ‖x‖ ‖x'‖) (max ‖y‖ ‖y'‖)
    |normalizedSqDist k x x' - normalizedSqDist k y y'| ≤
      (8 * γ / k) * (‖x - y‖ + ‖x' - y'‖) := by
  intro γ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hγ_nn : 0 ≤ γ := le_trans (norm_nonneg x) ((le_max_left _ _).trans (le_max_left _ _))
  refine (abs_normalizedSqDist_sub_le_four hk x x' y y').trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  exact div_le_div_of_nonneg_right (by linarith) hk_pos.le

/-- Euclidean norm bound on single-layer embeddings:
$\|\phi(A^{\mathsf{T}} x)\|_2 \le L \|A\|_{\mathrm{op}} \|x\|_2$ whenever $\phi(0) = 0$ and
$\phi$ is $L$-Lipschitz. -/
theorem norm_singleLayerEmbedding_le {d k : ℕ} {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|) (A : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖singleLayerEmbedding ϕ A x‖ ≤ L * Matrix.spectralNorm A * ‖x‖ := by
  have hA_nn : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  have hϕ_abs : ∀ u : ℝ, |ϕ u| ≤ L * |u| := fun u ↦ by
    simpa [hϕ0] using hϕlip u 0
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum : (∑ j : Fin k, ‖(singleLayerEmbedding ϕ A x).ofLp j‖ ^ 2) ≤
      L ^ 2 * ‖(EuclideanSpace.equiv (Fin k) ℝ).symm (Aᵀ *ᵥ x.ofLp)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change |(singleLayerEmbedding ϕ A x).ofLp j| ^ 2 ≤ L ^ 2 * |(Aᵀ *ᵥ x.ofLp) j| ^ 2
    rw [singleLayerEmbedding_apply_mulVec, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hϕ_abs ((Aᵀ *ᵥ x.ofLp) j)) 2
  calc (∑ j : Fin k, ‖(singleLayerEmbedding ϕ A x).ofLp j‖ ^ 2)
      ≤ L ^ 2 * ‖(EuclideanSpace.equiv (Fin k) ℝ).symm (Aᵀ *ᵥ x.ofLp)‖ ^ 2 := hsum
    _ ≤ L ^ 2 * (Matrix.spectralNorm A * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_transpose_mulVec_toLp_le_spectralNorm A x) 2)
          (sq_nonneg L)
    _ = (L * Matrix.spectralNorm A * ‖x‖) ^ 2 := by ring

/-- Bounded-input single-layer embedding norm estimate:
$\|\phi(A^{\mathsf{T}} x)\|_2 \le b a' L$ when $\|x\|_2 \le b$ and $\|A\|_{\mathrm{op}} \le a'$. -/
theorem norm_singleLayerEmbedding_le_of_le {d k : ℕ} {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ}
    (hL : 0 ≤ L) (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {A : Matrix (Fin d) (Fin k) ℝ} {a' b : ℝ} (hA : Matrix.spectralNorm A ≤ a')
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ b) :
    ‖singleLayerEmbedding ϕ A x‖ ≤ b * a' * L := by
  have hb : 0 ≤ b := (norm_nonneg x).trans hx
  calc ‖singleLayerEmbedding ϕ A x‖
      ≤ L * Matrix.spectralNorm A * ‖x‖ := norm_singleLayerEmbedding_le hϕ0 hL hϕlip A x
    _ ≤ L * a' * b := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hA hL) hx (norm_nonneg x) ?_
        exact mul_nonneg hL (le_trans (Matrix.spectralNorm_nonneg A) hA)
    _ = b * a' * L := by ring

/-- Coordinatewise embedding bound in the bounded-amplification regime:
$|\phi(\langle A_{\cdot j}, x \rangle)| \le a b L$ whenever $A \in \mathcal{G}_a^k$ and
$\|x\|_2 \le b$. -/
theorem abs_singleLayerEmbedding_apply_le {d k : ℕ} {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ}
    (hL : 0 ≤ L) (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {A : Matrix (Fin d) (Fin k) ℝ} {a b : ℝ} (hA : A ∈ boundedAmplificationBall d k a)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ b) (j : Fin k) :
    |(singleLayerEmbedding ϕ A x).ofLp j| ≤ a * b * L := by
  rw [mem_boundedAmplificationBall_iff] at hA
  have hcol : ‖colVec A j‖ ≤ a := by
    rw [norm_colVec_eq_colL2Norm]
    exact (A.colL2Norm_le_maxColEuclideanNorm j).trans hA
  have hinn : abs ⟪colVec A j, x⟫ ≤ a * b :=
    (abs_real_inner_le_norm (colVec A j) x).trans
      (mul_le_mul hcol hx (norm_nonneg x) ((norm_nonneg (colVec A j)).trans hcol))
  have hϕ_abs : |(singleLayerEmbedding ϕ A x).ofLp j| ≤ L * abs ⟪colVec A j, x⟫ := by
    rw [singleLayerEmbedding_apply]
    simpa [hϕ0] using hϕlip ⟪colVec A j, x⟫ 0
  exact hϕ_abs.trans ((mul_le_mul_of_nonneg_left hinn hL).trans_eq (by ring))

/-- Uniform metric magnitude bound in the bounded-amplification regime:
$0 \le \rho_{k, f^*_A}(x, x') \le 4 a^2 b^2 L^2$ for $A \in \mathcal{G}_a^k$ and
$\|x\|_2, \|x'\|_2 \le b$. -/
theorem inducedDistance_le_of_mem_boundedAmplificationBall {d k : ℕ} (hk : 0 < k) {ϕ : ℝ → ℝ}
    (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L) (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {A : Matrix (Fin d) (Fin k) ℝ} {a b : ℝ} (hA : A ∈ boundedAmplificationBall d k a)
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ b) (hx' : ‖x'‖ ≤ b) :
    0 ≤ inducedDistance ϕ A x x' ∧ inducedDistance ϕ A x x' ≤ 4 * a ^ 2 * b ^ 2 * L ^ 2 := by
  refine ⟨inducedDistance_nonneg ϕ A x x', ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [inducedDistance_def, normalizedSqDist_eq_sum]
  have hcoord : ∀ j : Fin k,
      ((singleLayerEmbedding ϕ A x).ofLp j - (singleLayerEmbedding ϕ A x').ofLp j) ^ 2 ≤
        4 * a ^ 2 * b ^ 2 * L ^ 2 := fun j ↦ by
    have h1 := abs_singleLayerEmbedding_apply_le hϕ0 hL hϕlip hA hx j
    have h2 := abs_singleLayerEmbedding_apply_le hϕ0 hL hϕlip hA hx' j
    have hdiff : |(singleLayerEmbedding ϕ A x).ofLp j - (singleLayerEmbedding ϕ A x').ofLp j| ≤
        2 * (a * b * L) :=
      (abs_sub _ _).trans (by linarith)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq (by ring)
  calc (k : ℝ)⁻¹ * ∑ j : Fin k,
        ((singleLayerEmbedding ϕ A x).ofLp j - (singleLayerEmbedding ϕ A x').ofLp j) ^ 2
      ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, (4 * a ^ 2 * b ^ 2 * L ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcoord j)
          (inv_nonneg.mpr hk_pos.le)
    _ = 4 * a ^ 2 * b ^ 2 * L ^ 2 := by
        simp [hk_pos.ne']

/-- Frobenius-norm Lipschitz transfer from matrix pairs $(X A, X' A)$ to sample distance vectors
$\mathcal{F}_{X, X', k}(\mathcal{G})$:
$\|f_A - f_B\|_2 \le \frac{8 \sqrt{2} b a' L^2}{k}
\sqrt{\|X A - X B\|_F^2 + \|X' A - X' B\|_F^2}$. -/
theorem euclDist_sampleDistance_le_frobeniusNorm {n d k : ℕ} (hk : 0 < k)
    (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {a a' : ℝ} {A B : Matrix (Fin d) (Fin k) ℝ}
    (hA : A ∈ spectralColL2L1Ball d k a a') (hB : B ∈ spectralColL2L1Ball d k a a') :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
      (fun i ↦ inducedDistance ϕ A (rowVec X i) (rowVec X' i) -
        inducedDistance ϕ B (rowVec X i) (rowVec X' i))‖ ≤
      (8 * Real.sqrt 2 * b * a' * L ^ 2 / k) *
        Real.sqrt (‖X * A - X * B‖ ^ 2 + ‖X' * A - X' * B‖ ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hA_op : Matrix.spectralNorm A ≤ a' := (mem_spectralColL2L1Ball_iff.mp hA).2
  have hB_op : Matrix.spectralNorm B ≤ a' := (mem_spectralColL2L1Ball_iff.mp hB).2
  have ha' : 0 ≤ a' := (Matrix.spectralNorm_nonneg A).trans hA_op
  set C : ℝ := 8 * Real.sqrt 2 * b * a' * L ^ 2 / k
  have hC : 0 ≤ C := by positivity
  refine le_of_sq_le_sq_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hpt : ∀ i : Fin n,
      (inducedDistance ϕ A (rowVec X i) (rowVec X' i) -
        inducedDistance ϕ B (rowVec X i) (rowVec X' i)) ^ 2 ≤
      C ^ 2 * (∑ j : Fin k, ((X * A) i j - (X * B) i j) ^ 2 +
        ∑ j : Fin k, ((X' * A) i j - (X' * B) i j) ^ 2) := fun i ↦ by
    set uA := singleLayerEmbedding ϕ A (rowVec X i)
    set uA' := singleLayerEmbedding ϕ A (rowVec X' i)
    set uB := singleLayerEmbedding ϕ B (rowVec X i)
    set uB' := singleLayerEmbedding ϕ B (rowVec X' i)
    have hγ : max (max ‖uA‖ ‖uA'‖) (max ‖uB‖ ‖uB'‖) ≤ b * a' * L := by
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · exact norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX i)
      · exact norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX' i)
      · exact norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hB_op (hX i)
      · exact norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hB_op (hX' i)
    have hlip_i := abs_normalizedSqDist_sub_le hk uA uA' uB uB'
    have hγ_le : (8 * max (max ‖uA‖ ‖uA'‖) (max ‖uB‖ ‖uB'‖) / k) *
        (‖uA - uB‖ + ‖uA' - uB'‖) ≤
        (8 * (b * a' * L) / k) * (‖uA - uB‖ + ‖uA' - uB'‖) := by
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hγ (by norm_num)) hk_pos.le
    have habs_i : |inducedDistance ϕ A (rowVec X i) (rowVec X' i) -
        inducedDistance ϕ B (rowVec X i) (rowVec X' i)| ≤
        (8 * (b * a' * L) / k) * (‖uA - uB‖ + ‖uA' - uB'‖) :=
      hlip_i.trans hγ_le
    have huA : ‖uA - uB‖ ^ 2 ≤ L ^ 2 * ∑ j : Fin k, ((X * A) i j - (X * B) i j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change |(singleLayerEmbedding ϕ A (rowVec X i)).ofLp j -
        (singleLayerEmbedding ϕ B (rowVec X i)).ofLp j| ^ 2 ≤
        L ^ 2 * ((X * A) i j - (X * B) i j) ^ 2
      rw [singleLayerEmbedding_apply_rowVec, singleLayerEmbedding_apply_rowVec]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hϕlip ((X * A) i j) ((X * B) i j)) 2).trans_eq
        (by rw [mul_pow, sq_abs])
    have huA' : ‖uA' - uB'‖ ^ 2 ≤ L ^ 2 * ∑ j : Fin k, ((X' * A) i j - (X' * B) i j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change |(singleLayerEmbedding ϕ A (rowVec X' i)).ofLp j -
        (singleLayerEmbedding ϕ B (rowVec X' i)).ofLp j| ^ 2 ≤
        L ^ 2 * ((X' * A) i j - (X' * B) i j) ^ 2
      rw [singleLayerEmbedding_apply_rowVec, singleLayerEmbedding_apply_rowVec]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hϕlip ((X' * A) i j) ((X' * B) i j)) 2).trans_eq
        (by rw [mul_pow, sq_abs])
    have hsum_sq : (‖uA - uB‖ + ‖uA' - uB'‖) ^ 2 ≤
        2 * L ^ 2 * (∑ j : Fin k, ((X * A) i j - (X * B) i j) ^ 2 +
          ∑ j : Fin k, ((X' * A) i j - (X' * B) i j) ^ 2) := by
      have h2ab : (‖uA - uB‖ + ‖uA' - uB'‖) ^ 2 ≤ 2 * (‖uA - uB‖ ^ 2 + ‖uA' - uB'‖ ^ 2) := by
        nlinarith [sq_nonneg (‖uA - uB‖ - ‖uA' - uB'‖)]
      calc (‖uA - uB‖ + ‖uA' - uB'‖) ^ 2
          ≤ 2 * (‖uA - uB‖ ^ 2 + ‖uA' - uB'‖ ^ 2) := h2ab
        _ ≤ 2 * (L ^ 2 * ∑ j : Fin k, ((X * A) i j - (X * B) i j) ^ 2 +
              L ^ 2 * ∑ j : Fin k, ((X' * A) i j - (X' * B) i j) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add huA huA') zero_le_two
        _ = 2 * L ^ 2 * (∑ j : Fin k, ((X * A) i j - (X * B) i j) ^ 2 +
              ∑ j : Fin k, ((X' * A) i j - (X' * B) i j) ^ 2) := by ring
    have hC_sq : C ^ 2 = (8 * (b * a' * L) / k) ^ 2 * (2 * L ^ 2) := by
      dsimp [C]
      have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      calc (8 * Real.sqrt 2 * b * a' * L ^ 2 / k) ^ 2
          = 64 * (Real.sqrt 2) ^ 2 * b ^ 2 * a' ^ 2 * L ^ 4 / (k : ℝ) ^ 2 := by ring
        _ = 64 * 2 * b ^ 2 * a' ^ 2 * L ^ 4 / (k : ℝ) ^ 2 := by rw [hsqrt2]
        _ = (8 * (b * a' * L) / k) ^ 2 * (2 * L ^ 2) := by ring
    rw [← sq_abs (inducedDistance ϕ A _ _ - inducedDistance ϕ B _ _)]
    calc |inducedDistance ϕ A (rowVec X i) (rowVec X' i) -
            inducedDistance ϕ B (rowVec X i) (rowVec X' i)| ^ 2
        ≤ ((8 * (b * a' * L) / k) * (‖uA - uB‖ + ‖uA' - uB'‖)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_i 2
      _ = (8 * (b * a' * L) / k) ^ 2 * (‖uA - uB‖ + ‖uA' - uB'‖) ^ 2 := by ring
      _ ≤ (8 * (b * a' * L) / k) ^ 2 * (2 * L ^ 2 *
            (∑ j : Fin k, ((X * A) i j - (X * B) i j) ^ 2 +
              ∑ j : Fin k, ((X' * A) i j - (X' * B) i j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
      _ = C ^ 2 * (∑ j : Fin k, ((X * A) i j - (X * B) i j) ^ 2 +
            ∑ j : Fin k, ((X' * A) i j - (X' * B) i j) ^ 2) := by
          rw [hC_sq]; ring
  calc ∑ i : Fin n, ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
          (fun r ↦ inducedDistance ϕ A (rowVec X r) (rowVec X' r) -
            inducedDistance ϕ B (rowVec X r) (rowVec X' r)) |>.ofLp i‖ ^ 2
      ≤ ∑ i : Fin n, C ^ 2 * (∑ j : Fin k, ((X * A) i j - (X * B) i j) ^ 2 +
          ∑ j : Fin k, ((X' * A) i j - (X' * B) i j) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
        exact hpt i
    _ = C ^ 2 * ((∑ i : Fin n, ∑ j : Fin k, ((X * A) i j - (X * B) i j) ^ 2) +
          (∑ i : Fin n, ∑ j : Fin k, ((X' * A) i j - (X' * B) i j) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = C ^ 2 * (‖X * A - X * B‖ ^ 2 + ‖X' * A - X' * B‖ ^ 2) := by
        rw [frobenius_norm_sub_sq, frobenius_norm_sub_sq]

end LipschitzAndStability

/-! ### Margin Loss, Empirical Risks, and PAC Generalization -/

section LossesAndPAC

/-- Metric learning margin loss $\ell_{S, D}^\lambda(\rho, y) \in [0, 1]$:
$\min(1, \lambda \max(0, \rho - S))$ if $y = \mathrm{true}$, and
$\min(1, \lambda \max(0, D - \rho))$ if $y = \mathrm{false}$. -/
def marginLoss (S D lam : ℝ) (ρ : ℝ) (y : Bool) : ℝ :=
  if y then min 1 (lam * max 0 (ρ - S)) else min 1 (lam * max 0 (D - ρ))

lemma marginLoss_def (S D lam : ℝ) (ρ : ℝ) (y : Bool) :
    marginLoss S D lam ρ y =
      if y then min 1 (lam * max 0 (ρ - S)) else min 1 (lam * max 0 (D - ρ)) := rfl

@[simp, grind =] theorem marginLoss_true (S D lam ρ : ℝ) :
    marginLoss S D lam ρ true = min 1 (lam * max 0 (ρ - S)) := rfl

@[simp, grind =] theorem marginLoss_false (S D lam ρ : ℝ) :
    marginLoss S D lam ρ false = min 1 (lam * max 0 (D - ρ)) := rfl

/-- Nonnegativity of `marginLoss` when `0 ≤ lam`. -/
theorem marginLoss_nonneg {S D lam : ℝ} (hlam : 0 ≤ lam) (ρ : ℝ) (y : Bool) :
    0 ≤ marginLoss S D lam ρ y := by
  cases y <;> exact le_min zero_le_one (mul_nonneg hlam (le_max_left 0 _))

/-- Upper bound `marginLoss ≤ 1`. -/
theorem marginLoss_le_one (S D lam ρ : ℝ) (y : Bool) :
    marginLoss S D lam ρ y ≤ 1 := by cases y <;> simp

/-- Boundedness `marginLoss S D lam ρ y ∈ Set.Icc 0 1` when `0 ≤ lam`. -/
theorem marginLoss_mem_Icc {S D lam : ℝ} (hlam : 0 ≤ lam) (ρ : ℝ) (y : Bool) :
    marginLoss S D lam ρ y ∈ Set.Icc 0 1 :=
  ⟨marginLoss_nonneg hlam ρ y, marginLoss_le_one S D lam ρ y⟩

/-- Lipschitz continuity of `marginLoss` in $\rho$ with constant `lam` when `0 ≤ lam`. -/
theorem abs_marginLoss_sub_le {S D lam : ℝ} (hlam : 0 ≤ lam) (ρ₁ ρ₂ : ℝ) (y : Bool) :
    |marginLoss S D lam ρ₁ y - marginLoss S D lam ρ₂ y| ≤ lam * |ρ₁ - ρ₂| := by
  have hmin : ∀ u v : ℝ, |min 1 u - min 1 v| ≤ |u - v| := fun u v ↦ by
    rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv <;>
      simp [hu, hv, abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := fun u v ↦ by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
      simp [hu, hv, abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  cases y
  · simp only [marginLoss_false]
    refine (hmin _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left ((hmax _ _).trans_eq
      (by rw [show D - ρ₁ - (D - ρ₂) = -(ρ₁ - ρ₂) by ring, abs_neg])) hlam
  · simp only [marginLoss_true]
    refine (hmin _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left ((hmax _ _).trans_eq
      (by rw [show ρ₁ - S - (ρ₂ - S) = ρ₁ - ρ₂ by ring])) hlam

/-- Continuity of `ρ ↦ marginLoss S D lam ρ y`. -/
@[fun_prop]
theorem continuous_marginLoss (S D lam : ℝ) (y : Bool) :
    Continuous (fun ρ : ℝ ↦ marginLoss S D lam ρ y) := by
  cases y <;> simp only [marginLoss, ↓reduceIte, Bool.false_eq_true] <;> fun_prop

/-- Borel measurability of `(ρ, y) ↦ marginLoss S D lam ρ y`. -/
theorem measurable_marginLoss (S D lam : ℝ) :
    Measurable (Function.uncurry (marginLoss S D lam)) := by
  have hrew : Function.uncurry (marginLoss S D lam) =
      fun p : ℝ × Bool ↦ if p.2 = true then marginLoss S D lam p.1 true
        else marginLoss S D lam p.1 false := by ext ⟨r, b⟩; cases b <;> rfl
  rw [hrew]
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    ((continuous_marginLoss S D lam true).measurable.comp measurable_fst)
    ((continuous_marginLoss S D lam false).measurable.comp measurable_fst)

/-- Empirical pairwise hinge-type loss $\ell(x, x', l, l') = 9 \cdot \mathrm{ReLU}(\rho)
\mathbb{I}_{l = l'} + \mathrm{ReLU}(D - \rho)\mathbb{I}_{l \ne l'}$. -/
def empiricalPairwiseLoss (D : ℝ) (ρ : ℝ) (l l' : ℕ) : ℝ :=
  if l = l' then 9 * max 0 ρ else max 0 (D - ρ)

lemma empiricalPairwiseLoss_def (D : ℝ) (ρ : ℝ) (l l' : ℕ) :
    empiricalPairwiseLoss D ρ l l' =
      if l = l' then 9 * max 0 ρ else max 0 (D - ρ) := rfl

@[simp] theorem empiricalPairwiseLoss_eq {D ρ : ℝ} {l l' : ℕ} (h : l = l') :
    empiricalPairwiseLoss D ρ l l' = 9 * max 0 ρ := by simp [empiricalPairwiseLoss_def, h]

@[simp] theorem empiricalPairwiseLoss_ne {D ρ : ℝ} {l l' : ℕ} (h : l ≠ l') :
    empiricalPairwiseLoss D ρ l l' = max 0 (D - ρ) := by simp [empiricalPairwiseLoss_def, h]

/-- Nonnegativity of `empiricalPairwiseLoss`. -/
theorem empiricalPairwiseLoss_nonneg (D ρ : ℝ) (l l' : ℕ) :
    0 ≤ empiricalPairwiseLoss D ρ l l' := by by_cases h : l = l' <;> simp [h]

/-- Empirical risk
$\hat{R}_{f^*_A} = \frac{1}{n}\sum_{i=1}^n \ell(\rho_{k, f^*_A}(x_i, x'_i), y_i)$. -/
def empiricalRisk {n d k : ℕ} {Y : Type*} (ϕ : ℝ → ℝ) (ℓ : ℝ → Y → ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ)
    (z : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y) : ℝ :=
  ProbabilityTheory.empiricalExpectation z
    fun p ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2

lemma empiricalRisk_def {n d k : ℕ} {Y : Type*} (ϕ : ℝ → ℝ) (ℓ : ℝ → Y → ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ)
    (z : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y) :
    empiricalRisk ϕ ℓ A z =
      ProbabilityTheory.empiricalExpectation z
        fun p ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2 := rfl

/-- Sum formula $\hat{R}_{f^*_A} = \frac{1}{n}\sum_{i=1}^n \ell(\rho_{k,f^*_A}(x_i, x'_i), y_i)$.
-/
theorem empiricalRisk_eq_sum {n d k : ℕ} {Y : Type*} (ϕ : ℝ → ℝ) (ℓ : ℝ → Y → ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ)
    (z : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y) :
    empiricalRisk ϕ ℓ A z =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (inducedDistance ϕ A (z i).1.1 (z i).1.2) (z i).2 := by
  rw [empiricalRisk_def, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]

/-- Expected population risk $R_{f^*_A} = \mathbb{E}_{((x,x'),y) \sim \mathcal{D}}
[\ell(\rho_{k, f^*_A}(x, x'), y)]$. -/
def expectedRisk {d k : ℕ} {Y : Type*} [MeasurableSpace Y]
    (P : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y))
    (ϕ : ℝ → ℝ) (ℓ : ℝ → Y → ℝ) (A : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  ∫ p, ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2 ∂P

/-- Definitional expansion of `expectedRisk`. -/
lemma expectedRisk_def {d k : ℕ} {Y : Type*} [MeasurableSpace Y]
    (P : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y))
    (ϕ : ℝ → ℝ) (ℓ : ℝ → Y → ℝ) (A : Matrix (Fin d) (Fin k) ℝ) :
    expectedRisk P ϕ ℓ A = ∫ p, ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2 ∂P := rfl

/-- Clean pairwise U-statistic risk
$\tilde{R}_A = \frac{1}{n(n-1)}\sum_{i=1}^n \sum_{j \ne i}
\ell(\rho_{k, f^*_A}(x_i, x_j), \mathbb{I}_{l_i \ne l_j})$. -/
def quadraticMetricRisk {n d k : ℕ} {L : Type*} [DecidableEq L] (ϕ : ℝ → ℝ)
    (ℓ : ℝ → Bool → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (label : Fin n → L) : ℝ :=
  ((n * (n - 1) : ℕ) : ℝ)⁻¹ *
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ℓ (inducedDistance ϕ A (x i) (x j)) (decide (label i ≠ label j))

/-- Definitional expansion of `quadraticMetricRisk`. -/
lemma quadraticMetricRisk_def {n d k : ℕ} {L : Type*} [DecidableEq L] (ϕ : ℝ → ℝ)
    (ℓ : ℝ → Bool → ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (label : Fin n → L) :
    quadraticMetricRisk ϕ ℓ A x label =
      ((n * (n - 1) : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ℓ (inducedDistance ϕ A (x i) (x j)) (decide (label i ≠ label j)) := rfl

private lemma radPair_fin_add {n : ℕ} (ε : Fin n → ℤˣ) (u v : Fin n → ℝ) :
    ((n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * (u i + v i)) =
      ((n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * u i) +
      ((n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i) := by
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]

/-- Coordinatewise Talagrand contraction for one-sided empirical Rademacher complexity without
assuming $\psi_a(0) = 0$. -/
theorem empiricalRademacherComplexity_comp_coord_lipschitz_le {α : Type*} {n : ℕ}
    {ℱ : Set (α → ℝ)} {x : Fin n → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ C)
    {L : ℝ} (hL : 0 ≤ L) (ψ : α → ℝ → ℝ)
    (hψ : ∀ ha : α, ∀ u v : ℝ, |ψ ha u - ψ ha v| ≤ L * |u - v|) :
    ProbabilityTheory.empiricalRademacherComplexity
        {g : α → ℝ | ∃ f ∈ ℱ, g = fun a ↦ ψ a (f a)} x ≤
      L * ProbabilityTheory.empiricalRademacherComplexity ℱ x := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC f₀ hf₀ ⟨0, hn⟩)
  let 𝒢 := {g : α → ℝ | ∃ f ∈ ℱ, g = fun a ↦ ψ a (f a)}
  have h𝒢_ne : 𝒢.Nonempty := ⟨fun a ↦ ψ a (f₀ a), f₀, hf₀, rfl⟩
  let rad : (Fin n → ℤˣ) → (Fin n → ℝ) → ℝ :=
    fun ε v ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i
  have hnn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : Fin n → ℤˣ, ∃ f ∈ ℱ,
      sSup ((fun g : α → ℝ ↦ rad ε (fun i ↦ g (x i))) '' 𝒢) - η <
        rad ε (fun i ↦ ψ (x i) (f (x i))) := fun ε ↦ by
    obtain ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup (h𝒢_ne.image _) (sub_lt_self _ hη)
    exact ⟨f, hf, hlt⟩
  choose f hf_mem hf_lt using hex
  let T₀ : Finset (Fin n → ℝ) := Finset.univ.image fun δ i ↦ f δ (x i)
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image _
  have hsup_eq : ∀ φ : Fin n → ℝ → ℝ, ∀ ε : Fin n → ℤˣ,
      (n : ℝ)⁻¹ * (T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (t i)) =
        T₀.sup' hT₀ fun t ↦ rad ε (fun i ↦ φ i (t i)) := fun φ ε ↦ by
    rw [← Finset.mul₀_sup' hnn _ T₀ hT₀]
  have hcon : (𝔼 ε : Fin n → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * ψ (x i) (t i)) ≤
      L * 𝔼 ε : Fin n → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * t i :=
    ProbabilityTheory.expect_sup'_sum_rademacher_lipschitz_le hT₀ hL (fun i u ↦ ψ (x i) u)
      fun i ↦ hψ (x i)
  have hlhs : ProbabilityTheory.empiricalRademacherComplexity 𝒢 x - η ≤
      (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
        T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * ψ (x i) (t i) := by
    have hfin : (𝔼 ε : Fin n → ℤˣ, sSup ((fun g : α → ℝ ↦ rad ε (fun i ↦ g (x i))) '' 𝒢)) - η ≤
        (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
          T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * ψ (x i) (t i) := by
      rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin n → ℤˣ))) Finset.univ_nonempty η,
        ← Finset.expect_sub_distrib, Finset.mul_expect]
      refine Finset.expect_le_expect fun ε _ ↦ ?_
      rw [hsup_eq]
      exact (hf_lt ε).le.trans (Finset.le_sup' (fun t : Fin n → ℝ ↦ rad ε fun i ↦ ψ (x i) (t i))
        (Finset.mem_image_of_mem (fun δ i ↦ f δ (x i)) (Finset.mem_univ ε)))
    refine hfin.trans_eq' ?_
    rw [ProbabilityTheory.empiricalRademacherComplexity_def, Fintype.card_fin]
    congr 1
    exact Finset.expect_congr (by ext; simp) fun ε _ ↦ rfl
  have hrhs : (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ,
        T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * t i) ≤
      ProbabilityTheory.empiricalRademacherComplexity ℱ x := by
    have hfin : (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ,
          T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * t i) ≤
        𝔼 ε : Fin n → ℤˣ, sSup ((fun u : α → ℝ ↦ rad ε (fun i ↦ u (x i))) '' ℱ) := by
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun ε _ ↦ ?_
      have hsub_bdd : BddAbove ((fun u : α → ℝ ↦ rad ε (fun i ↦ u (x i))) '' ℱ) := by
        refine ⟨C, fun _ ⟨u, hu, h⟩ ↦ h ▸ (le_abs_self _).trans ?_⟩
        dsimp only [rad]
        rw [abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (g := fun _ ↦ C) fun i _ ↦ ?_)) hnn).trans_eq ?_
        · rcases Int.units_eq_one_or (ε i) with hε | hε <;> simp [hε, hC u hu i]
        · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          exact inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne' C
      rw [show (T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * t i) =
          T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * (id (t i)) from rfl, hsup_eq]
      refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
      obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
      exact le_csSup hsub_bdd (mem_image_of_mem _ (hf_mem δ))
    refine hfin.trans_eq ?_
    rw [ProbabilityTheory.empiricalRademacherComplexity_def, Fintype.card_fin]
    exact Finset.expect_congr (by ext; simp) fun ε _ ↦ rfl
  have hmid : (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ,
        T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * ψ (x i) (t i)) ≤
      L * ((n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
        T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * t i) := by
    calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (L * _) := mul_le_mul_of_nonneg_left hcon hnn
      _ = L * ((n : ℝ)⁻¹ * _) := by ring
  have hfull := hlhs.trans (hmid.trans (mul_le_mul_of_nonneg_left hrhs hL))
  exact sub_le_iff_le_add.mp hfull

/-- Two-sided empirical Rademacher bound for bounded loss compositions over zero-containing classes:
if $0 \in \mathcal{F}$, $|\psi_a(u) - \psi_a(v)| \le L |u - v|$, and $|\psi_a(0)| \le M_0$, then
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\psi \circ \mathcal{F}) \le 2 L
\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{F}) + M_0 \sqrt{\frac{2 \log 2}{n}}$. -/
theorem absEmpiricalRademacherComplexity_comp_coord_lipschitz_le {α : Type*} {n : ℕ}
    (hn : 0 < n) {ℱ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℱ) {x : Fin n → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : Fin n, |f (x i)| ≤ C) {L M₀ : ℝ} (hL : 0 ≤ L)
    (hM₀ : 0 ≤ M₀) (ψ : α → ℝ → ℝ) (hψ0 : ∀ a : α, |ψ a 0| ≤ M₀)
    (hψ : ∀ a : α, ∀ u v : ℝ, |ψ a u - ψ a v| ≤ L * |u - v|) :
    ProbabilityTheory.absEmpiricalRademacherComplexity
        {g : α → ℝ | ∃ f ∈ ℱ, g = fun a ↦ ψ a (f a)} x ≤
      2 * L * ProbabilityTheory.absEmpiricalRademacherComplexity ℱ x +
        M₀ * Real.sqrt (2 * Real.log 2 / n) := by
  classical
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 h0 ⟨0, hn⟩)
  let ψtilde : α → ℝ → ℝ := fun a u ↦ ψ a u - ψ a 0
  let 𝒢 := {g : α → ℝ | ∃ f ∈ ℱ, g = fun a ↦ ψ a (f a)}
  let 𝒢tilde := {g : α → ℝ | ∃ f ∈ ℱ, g = fun a ↦ ψtilde a (f a)}
  have h0_tilde : (0 : α → ℝ) ∈ 𝒢tilde :=
    ⟨0, h0, by ext a; simp [ψtilde]⟩
  have h𝒢tilde_bdd_x : ∀ g ∈ 𝒢tilde, ∀ i : Fin n, |g (x i)| ≤ L * C := by
    rintro _ ⟨f, hf, rfl⟩ i
    exact (hψ (x i) (f (x i)) 0).trans_eq (by rw [sub_zero]) |>.trans
      (mul_le_mul_of_nonneg_left (hC f hf i) hL)
  let rad : (Fin n → ℤˣ) → (Fin n → ℝ) → ℝ :=
    fun ε v ↦ (n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i
  have hnn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hpt : ∀ ε : Fin n → ℤˣ,
      sSup ((fun g : α → ℝ ↦ |rad ε (fun i ↦ g (x i))|) '' 𝒢) ≤
        sSup ((fun g : α → ℝ ↦ |rad ε (fun i ↦ g (x i))|) '' 𝒢tilde) +
        |rad ε (fun i ↦ ψ (x i) 0)| := fun ε ↦ by
    refine csSup_le (Set.Nonempty.image _ ⟨fun a ↦ ψ a 0, 0, h0, rfl⟩) ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have hsplit : rad ε (fun i ↦ ψ (x i) (f (x i))) =
        rad ε (fun i ↦ ψtilde (x i) (f (x i))) + rad ε (fun i ↦ ψ (x i) 0) := by
      rw [← radPair_fin_add]
      congr 1; ext i; simp [ψtilde]
    have hbd_tilde : BddAbove ((fun g : α → ℝ ↦ |rad ε (fun i ↦ g (x i))|) '' 𝒢tilde) := by
      refine ⟨L * C, fun _ ⟨g, hg, h⟩ ↦ h ▸ ?_⟩
      dsimp only [rad]
      rw [abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (g := fun _ ↦ L * C) fun i _ ↦ ?_)) hnn).trans_eq ?_
      · rcases Int.units_eq_one_or (ε i) with hε | hε <;> simp [hε, h𝒢tilde_bdd_x g hg i]
      · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne' (L * C)
    change |rad ε fun i ↦ ψ (x i) (f (x i))| ≤ _
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add
      (le_csSup hbd_tilde ⟨fun a ↦ ψtilde a (f a), ⟨f, hf, rfl⟩, rfl⟩) le_rfl)
  have hexp_split : ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢 x ≤
      ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢tilde x +
        𝔼 ε : Fin n → ℤˣ, |rad ε (fun i ↦ ψ (x i) 0)| := by
    have hsum_le :
        (𝔼 ε : Fin n → ℤˣ, sSup ((fun g : α → ℝ ↦ |rad ε (fun i ↦ g (x i))|) '' 𝒢)) ≤
        𝔼 ε : Fin n → ℤˣ, (sSup ((fun g : α → ℝ ↦ |rad ε (fun i ↦ g (x i))|) '' 𝒢tilde) +
          |rad ε (fun i ↦ ψ (x i) 0)|) :=
      Finset.expect_le_expect fun ε _ ↦ hpt ε
    rw [Finset.expect_add_distrib] at hsum_le
    rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def,
      ProbabilityTheory.absEmpiricalRademacherComplexity_def, Fintype.card_fin]
    convert hsum_le
  have h1 : ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢tilde x ≤
      2 * ProbabilityTheory.empiricalRademacherComplexity 𝒢tilde x := by
    let cut : (α → ℝ) → (α → ℝ) := fun g a ↦ if ∃ i, x i = a then g a else 0
    have himg : ∀ (φ : (α → ℝ) → ℝ), (∀ g, φ (cut g) = φ g) →
        φ '' (cut '' 𝒢tilde) = φ '' 𝒢tilde := fun φ hφ ↦ by
      ext r; exact ⟨by rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, (hφ g).symm⟩,
        by rintro ⟨g, hg, rfl⟩; exact ⟨cut g, mem_image_of_mem cut hg, hφ g⟩⟩
    have hsum : ∀ (ε : Fin n → ℤˣ) (g : α → ℝ),
        ∑ i, ((ε i : ℤ) : ℝ) * cut g (x i) = ∑ i, ((ε i : ℤ) : ℝ) * g (x i) := fun ε g ↦
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp [cut]
        split_ifs with h
        · rfl
        · exact False.elim (h ⟨i, rfl⟩)
    have heq1 : ProbabilityTheory.absEmpiricalRademacherComplexity (cut '' 𝒢tilde) x =
        ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢tilde x := by
      simp_rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def]
      exact Finset.expect_congr rfl fun ε _ ↦ congrArg sSup (himg _ fun g ↦ by rw [hsum])
    have heq2 : ProbabilityTheory.empiricalRademacherComplexity (cut '' 𝒢tilde) x =
        ProbabilityTheory.empiricalRademacherComplexity 𝒢tilde x := by
      simp_rw [ProbabilityTheory.empiricalRademacherComplexity_def]
      exact Finset.expect_congr rfl fun ε _ ↦ congrArg sSup (himg _ fun g ↦ by rw [hsum])
    rw [← heq1, ← heq2]
    refine ProbabilityTheory.absEmpiricalRademacherComplexity_le_two_mul_of_zero_mem
      (by refine ⟨0, h0_tilde, ?_⟩; ext a; dsimp [cut]; split_ifs <;> rfl) (C := L * C) ?_ x
    rintro _ ⟨g, hg, rfl⟩ a
    dsimp [cut]
    split_ifs with ha
    · obtain ⟨i, rfl⟩ := ha; exact h𝒢tilde_bdd_x g hg i
    · simp only [abs_zero]; positivity
  have h2 : ProbabilityTheory.empiricalRademacherComplexity 𝒢tilde x ≤
      L * ProbabilityTheory.empiricalRademacherComplexity ℱ x :=
    empiricalRademacherComplexity_comp_coord_lipschitz_le ⟨C, hC⟩ hL ψtilde
      (fun a u v ↦ by simpa [ψtilde, sub_sub_sub_cancel_right] using hψ a u v)
  have h3 : ProbabilityTheory.empiricalRademacherComplexity ℱ x ≤
      ProbabilityTheory.absEmpiricalRademacherComplexity ℱ x :=
    ProbabilityTheory.empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity ⟨C, hC⟩
  have hconst_rad : (𝔼 ε : Fin n → ℤˣ, |rad ε (fun i ↦ ψ (x i) 0)|) ≤
      M₀ * Real.sqrt (2 * Real.log 2 / n) := by
    let v₀ : Fin n → ℝ := fun i ↦ ψ (x i) 0
    have hmass := ProbabilityTheory.absRademacherComplexity_finset_le {v₀}
      (Finset.singleton_nonempty v₀) (R := M₀ * Real.sqrt n) (by positivity)
      fun v hv ↦ by
        rw [Finset.mem_singleton.mp hv]
        refine le_of_sq_le_sq_nonneg (by positivity) ?_
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]
        calc ∑ i : Fin n, v₀ i ^ 2
            ≤ ∑ _i : Fin n, M₀ ^ 2 := Finset.sum_le_sum fun i _ ↦
              (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hψ0 (x i)) 2)
          _ = M₀ ^ 2 * n := by simp [mul_comm]
    rw [Fintype.card_fin, Finset.coe_singleton] at hmass
    have heq_mass : (𝔼 ε : Fin n → ℤˣ, |rad ε (fun i ↦ ψ (x i) 0)|) =
        ProbabilityTheory.absRademacherComplexity ({v₀} : Set (Fin n → ℝ)) := by
      rw [ProbabilityTheory.absRademacherComplexity_def, Fintype.card_fin]
      refine Finset.expect_congr (by ext; simp) fun ε _ ↦ ?_
      simp [rad, v₀, abs_mul, abs_of_nonneg hnn]
    rw [heq_mass]
    refine hmass.trans_eq ?_
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog2 : 0 ≤ 2 * Real.log 2 := mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))
    rw [mul_assoc M₀, mul_div_assoc M₀]
    congr 1
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hlog2,
      Real.sq_sqrt (div_nonneg hlog2 hn_pos.le)]
    field_simp
  refine hexp_split.trans ?_
  have hcomb : ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢tilde x ≤
      2 * L * ProbabilityTheory.absEmpiricalRademacherComplexity ℱ x := by
    calc ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢tilde x
        ≤ 2 * ProbabilityTheory.empiricalRademacherComplexity 𝒢tilde x := h1
      _ ≤ 2 * (L * ProbabilityTheory.empiricalRademacherComplexity ℱ x) :=
          mul_le_mul_of_nonneg_left h2 zero_le_two
      _ ≤ 2 * (L * ProbabilityTheory.absEmpiricalRademacherComplexity ℱ x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hL) zero_le_two
      _ = 2 * L * ProbabilityTheory.absEmpiricalRademacherComplexity ℱ x := by ring
  exact add_le_add hcomb hconst_rad

/-- One-sided Lipschitz contraction for metric-learning losses: if $\ell(\cdot, y)$ is
$L_\ell$-Lipschitz ($0 \le L_\ell$) and sample distances over $\mathcal{G}$ are bounded on $z$,
then the empirical Rademacher complexity of the composed loss class on $z$ is at most $L_\ell$
times the Rademacher complexity of $\mathcal{F}_{X(z), X'(z), k}(\mathcal{G})$. -/
theorem empiricalRademacherComplexity_lossSampleClass_le {n d k : ℕ} {Y : Type*}
    (ϕ : ℝ → ℝ) (ℓ : ℝ → Y → ℝ) {Lℓ : ℝ} (hLℓ : 0 ≤ Lℓ)
    (hℓlip : ∀ ρ₁ ρ₂ : ℝ, ∀ y : Y, |ℓ ρ₁ y - ℓ ρ₂ y| ≤ Lℓ * |ρ₁ - ρ₂|)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ))
    (z : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y)
    (hbdd : ∃ C, ∀ A ∈ 𝒢, ∀ i : Fin n, inducedDistance ϕ A (z i).1.1 (z i).1.2 ≤ C) :
    ProbabilityTheory.empiricalRademacherComplexity
        {f : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y → ℝ |
          ∃ A ∈ 𝒢, f = fun p ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2} z ≤
      Lℓ * ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors
          (Matrix.of fun i r ↦ (z i).1.1.ofLp r)
          (Matrix.of fun i r ↦ (z i).1.2.ofLp r) ϕ 𝒢) := by
  let α := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y
  let X : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i r ↦ (z i).1.1.ofLp r
  let X' : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i r ↦ (z i).1.2.ofLp r
  have hX_row : ∀ i : Fin n, rowVec X i = (z i).1.1 := fun i ↦ by
    ext r; simp [rowVec_apply, X]
  have hX'_row : ∀ i : Fin n, rowVec X' i = (z i).1.2 := fun i ↦ by
    ext r; simp [rowVec_apply, X']
  let ℱ_lift : Set (α → ℝ) :=
    {g | ∃ A ∈ 𝒢, g = fun p ↦ inducedDistance ϕ A p.1.1 p.1.2}
  let ψ : α → ℝ → ℝ := fun p ρ ↦ ℓ ρ p.2
  have hclass_eq : {f : α → ℝ | ∃ A ∈ 𝒢, f = fun p ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2} =
      {g : α → ℝ | ∃ f ∈ ℱ_lift, g = fun p ↦ ψ p (f p)} := by
    ext f
    simp only [Set.mem_ofPred_eq, ℱ_lift, ψ]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨fun p ↦ inducedDistance ϕ A p.1.1 p.1.2, ⟨A, hA, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨A, hA, rfl⟩
  have hℱ_bdd : ∃ C, ∀ f ∈ ℱ_lift, ∀ i : Fin n, |f (z i)| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, fun f ⟨A, hA, hEq⟩ i ↦ hEq ▸
      (abs_of_nonneg (inducedDistance_nonneg ϕ A (z i).1.1 (z i).1.2)).trans_le (hC A hA i)⟩
  have hrad_eq : ProbabilityTheory.empiricalRademacherComplexity ℱ_lift z =
      ProbabilityTheory.rademacherComplexity (sampleDistanceVectors X X' ϕ 𝒢) := by
    rw [ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity]
    congr 1
    ext v
    simp only [Set.mem_image, ℱ_lift, Set.mem_ofPred_eq, mem_sampleDistanceVectors_iff]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨A, hA, funext fun i ↦ by rw [hX_row i, hX'_row i]⟩
    · rintro ⟨A, hA, rfl⟩
      exact ⟨fun p ↦ inducedDistance ϕ A p.1.1 p.1.2, ⟨A, hA, rfl⟩,
        funext fun i ↦ by rw [hX_row i, hX'_row i]⟩
  rw [hclass_eq, ← hrad_eq]
  exact empiricalRademacherComplexity_comp_coord_lipschitz_le hℱ_bdd hLℓ ψ
    (fun p ρ₁ ρ₂ ↦ hℓlip ρ₁ ρ₂ p.2)

private lemma measureReal_compl_ge_one_sub_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (huniv : Set.univ ⊆ A ∪ B) {δ : ℝ} (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real A := by
  have hun : 1 ≤ μ.real A + μ.real B := (probReal_univ (μ := μ)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

private lemma measureReal_empiricalSupExcess_neg_le_pac {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {𝒢 : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    (hbdd01 : ∀ g ∈ 𝒢, ∀ a : α, g a ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → α | ∀ g ∈ 𝒢,
        (∫ a, g a ∂P) - ProbabilityTheory.empiricalExpectation z g ≤
          2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P 𝒢 +
            Real.sqrt (Real.log (1 / δ) / (2 * n))} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let 𝒢neg : Set (α → ℝ) := (-·) '' 𝒢
  obtain ⟨ℱ₀, hsub₀, hcnt₀, hlim₀⟩ := hsep.neg
  have hmeas_neg : ∀ f ∈ 𝒢neg, Measurable f := by
    rintro _ ⟨g, hg, rfl⟩; exact (hmeas g hg).neg
  have hbdd_neg : ∀ f ∈ 𝒢neg, ∀ a : α, |f a| ≤ (1 : ℝ) := by
    rintro _ ⟨g, hg, rfl⟩ a
    change |-g a| ≤ 1
    rw [abs_neg]
    exact abs_le.mpr ⟨by linarith [(hbdd01 g hg a).1], (hbdd01 g hg a).2⟩
  have hosc_neg : ∀ f ∈ 𝒢neg, ∀ a b : α, |f a - f b| ≤ (1 : ℝ) := by
    rintro _ ⟨g, hg, rfl⟩ a b
    change |-g a - (-g b)| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hbdd01 g hg a).2, (hbdd01 g hg b).1],
      by linarith [(hbdd01 g hg a).1, (hbdd01 g hg b).2]⟩
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas_neg f (hsub₀ hf)
  have hbd₀ : ∀ f ∈ ℱ₀, ∀ a : α, |f a| ≤ (1 : ℝ) := fun f hf ↦ hbdd_neg f (hsub₀ hf)
  have hint₀ : ∀ f ∈ ℱ₀, Integrable f P := fun f hf ↦
    Integrable.of_bound (hm₀ f hf).aestronglyMeasurable 1
      (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hbd₀ f hf a))
  have hosc₀ : ∀ f ∈ ℱ₀, ∀ a b : α, |f a - f b| ≤ (1 : ℝ) :=
    fun f hf ↦ hosc_neg f (hsub₀ hf)
  have hsym := ProbabilityTheory.integral_empiricalSupExcess_le_two_mul_of_bdd
    (κ := Fin n) P hcnt₀ hm₀ zero_le_one hbd₀
  have heq_exc : ∀ z : Fin n → α,
      ProbabilityTheory.empiricalSupExcess P 𝒢neg z =
        ProbabilityTheory.empiricalSupExcess P ℱ₀ z :=
    ProbabilityTheory.empiricalSupExcess_eq_of_pointwiseDense
      (κ := Fin n) P hsub₀ hmeas_neg hbdd_neg hlim₀
  have heq_rad : ProbabilityTheory.populationRademacherComplexity (Fin n) P 𝒢neg =
      ProbabilityTheory.populationRademacherComplexity (Fin n) P ℱ₀ :=
    ProbabilityTheory.populationRademacherComplexity_eq_of_pointwiseDense
      P (Fin n) hsub₀ hbdd_neg hlim₀
  have hrad_neg : ProbabilityTheory.populationRademacherComplexity (Fin n) P 𝒢neg =
      ProbabilityTheory.populationRademacherComplexity (Fin n) P 𝒢 := by
    simp_rw [ProbabilityTheory.populationRademacherComplexity_def, 𝒢neg,
      ProbabilityTheory.empiricalRademacherComplexity_neg]
  let t : ℝ := Real.sqrt (Real.log (1 / δ) / (2 * n))
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hmc := ProbabilityTheory.measureReal_empiricalSupExcess_sub_ge_le_of_osc
    (κ := Fin n) P hcnt₀ hm₀ hint₀ zero_lt_one hosc₀ ht_nn
  have hexp : Real.exp (-2 * (Fintype.card (Fin n) : ℝ) * t ^ 2 / (1 : ℝ) ^ 2) = δ := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have harg : -2 * (Fintype.card (Fin n) : ℝ) * t ^ 2 / (1 : ℝ) ^ 2 = -Real.log (1 / δ) := by
      dsimp [t]
      rw [Fintype.card_fin, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
      field_simp
    rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ)]
    field_simp
  let K : ℝ := 2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P 𝒢 + t
  have htail : (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → α | K ≤ ProbabilityTheory.empiricalSupExcess P 𝒢neg z} ≤ δ := by
    have hset : {z : Fin n → α | K ≤ ProbabilityTheory.empiricalSupExcess P 𝒢neg z} ⊆
        {z : Fin n → α | t ≤ ProbabilityTheory.empiricalSupExcess P ℱ₀ z -
          ∫ y, ProbabilityTheory.empiricalSupExcess P ℱ₀ y
            ∂Measure.pi (fun _ : Fin n ↦ P)} := fun z hz ↦ by
      have hz' : K ≤ ProbabilityTheory.empiricalSupExcess P 𝒢neg z := hz
      rw [heq_exc z] at hz'
      have hK : K = 2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P ℱ₀ + t := by
        dsimp [K]; rw [← hrad_neg, heq_rad]
      rw [hK] at hz'
      change t ≤ ProbabilityTheory.empiricalSupExcess P ℱ₀ z - _
      linarith
    exact ((MeasureTheory.measureReal_mono hset).trans hmc).trans_eq hexp
  have hcompl := measureReal_compl_ge_one_sub_aux
    (A := {z : Fin n → α | ProbabilityTheory.empiricalSupExcess P 𝒢neg z ≤ K})
    (fun z _ ↦ (le_total (ProbabilityTheory.empiricalSupExcess P 𝒢neg z) K).elim Or.inl Or.inr)
    htail
  refine hcompl.trans (MeasureTheory.measureReal_mono fun z hz g hg ↦ ?_)
  have hz' : ProbabilityTheory.empiricalSupExcess P 𝒢neg z ≤ K := hz
  have hneg_mem : -g ∈ 𝒢neg := ⟨g, hg, rfl⟩
  have hbdd_exc : BddAbove ((fun f : α → ℝ ↦
      ProbabilityTheory.empiricalExpectation z f - ∫ a, f a ∂P) '' 𝒢neg) := by
    refine ⟨2, fun _ ⟨f, hf, h⟩ ↦ h ▸ ?_⟩
    have hint : Integrable f P :=
      Integrable.of_bound (hmeas_neg f hf).aestronglyMeasurable 1
        (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hbdd_neg f hf a))
    have h1 : |ProbabilityTheory.empiricalExpectation z f| ≤ 1 := by
      rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hbdd_neg f hf (z i)))
        (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by simp [(Nat.cast_pos.mpr hn).ne'])
    have h2 : |∫ a, f a ∂P| ≤ 1 := by
      calc |∫ a, f a ∂P| ≤ ∫ a, |f a| ∂P := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
        _ ≤ ∫ _ : α, (1 : ℝ) ∂P := integral_mono hint.abs (integrable_const 1) (hbdd_neg f hf)
        _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith [le_abs_self (ProbabilityTheory.empiricalExpectation z f),
      neg_le_abs (∫ a, f a ∂P)]
  have hle := (ProbabilityTheory.le_empiricalSupExcess hbdd_exc hneg_mem).trans hz'
  have heq_emp : ProbabilityTheory.empiricalExpectation z (-g) =
      -ProbabilityTheory.empiricalExpectation z g := by
    simp [ProbabilityTheory.empiricalExpectation_def, Finset.sum_neg_distrib]
  have heq_int : (∫ a, (-g) a ∂P) = -∫ a, g a ∂P := integral_neg g
  linarith

/-- One-sided uniform PAC Rademacher generalization bound for metric learning: for any continuous
nonlinearity $\phi$, any measurable bounded loss $\ell : \mathbb{R} \times Y \to [0, 1]$ continuous
in its first coordinate, and any matrix class $\mathcal{G}$, with probability at least $1 - \delta$
over i.i.d. samples $z \sim P^n$, every $A \in \mathcal{G}$ satisfies
$R_{f^*_A} - \hat{R}_{f^*_A}(z) \le 2 \mathfrak{R}_n(\ell \circ \mathcal{F}) +
\sqrt{\frac{\log(1/\delta)}{2n}}$. -/
theorem pac_generalization_bound_metricLearning_loss {n d k : ℕ} (hn : 0 < n) {Y : Type*}
    [MeasurableSpace Y]
    (P : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y))
    [IsProbabilityMeasure P] (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (ℓ : ℝ → Y → ℝ)
    (hℓmeas : Measurable (Function.uncurry ℓ))
    (hℓcont : ∀ y : Y, Continuous (fun ρ : ℝ ↦ ℓ ρ y))
    (hℓbdd : ∀ ρ : ℝ, ∀ y : Y, ℓ ρ y ∈ Set.Icc 0 1)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let α := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y
    let 𝒢loss : Set (α → ℝ) :=
      (fun (A : Matrix (Fin d) (Fin k) ℝ) (p : α) ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2) '' 𝒢
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → α | ∀ A ∈ 𝒢,
        expectedRisk P ϕ ℓ A - empiricalRisk ϕ ℓ A z ≤
          2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P 𝒢loss +
            Real.sqrt (Real.log (1 / δ) / (2 * n))} := by
  intro α 𝒢loss
  let fromEucl : EuclideanSpace ℝ (Fin d × Fin k) → Matrix (Fin d) (Fin k) ℝ :=
    fun v i j ↦ v.ofLp (i, j)
  have hfrom_cont : Continuous fromEucl :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      PiLp.continuous_apply 2 (fun _ : Fin d × Fin k ↦ ℝ) (i, j)
  have hgloss_eq : 𝒢loss = (fun (v : EuclideanSpace ℝ (Fin d × Fin k)) (p : α) ↦
      ℓ (inducedDistance ϕ (fromEucl v) p.1.1 p.1.2) p.2) '' (fromEucl ⁻¹' 𝒢) := by
    ext g; simp only [Set.mem_image, Set.mem_preimage, 𝒢loss]
    exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨(EuclideanSpace.equiv (Fin d × Fin k) ℝ).symm fun q ↦ A q.1 q.2, hA,
      h⟩, fun ⟨v, hv, h⟩ ↦ ⟨fromEucl v, hv, h⟩⟩
  have hsep : ProbabilityTheory.HasCountablePointwiseDense 𝒢loss := by
    rw [hgloss_eq]
    exact ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous (fromEucl ⁻¹' 𝒢) _
      fun p ↦ (hℓcont p.2).comp ((continuous_inducedDistance hϕ p.1.1 p.1.2).comp hfrom_cont)
  have hmeas : ∀ g ∈ 𝒢loss, Measurable g := by
    rintro _ ⟨A, _, rfl⟩
    have hcont_pair : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        inducedDistance ϕ A q.1 q.2) := by
      have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          inducedDistance ϕ A q.1 q.2) =
          fun q ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, (ϕ ⟪colVec A j, q.1⟫ - ϕ ⟪colVec A j, q.2⟫) ^ 2 :=
        funext fun q ↦ inducedDistance_eq_sum ϕ A q.1 q.2
      rw [heq]; fun_prop
    exact hℓmeas.comp ((hcont_pair.measurable.comp measurable_fst).prodMk measurable_snd)
  have hbdd01 : ∀ g ∈ 𝒢loss, ∀ p : α, g p ∈ Set.Icc 0 1 := by
    rintro _ ⟨A, _, rfl⟩ p; exact hℓbdd _ _
  have hpac := measureReal_empiricalSupExcess_neg_le_pac P hn hsep hmeas hbdd01 hδ hδ1
  refine hpac.trans (MeasureTheory.measureReal_mono fun z hz A hA ↦ ?_)
  exact hz (fun p ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2) ⟨A, hA, rfl⟩

/-- Two-sided uniform PAC Rademacher generalization inequality for metric learning: with
probability at least $1 - \delta$ over i.i.d. samples $z \sim P^n$, every $A \in \mathcal{G}$
satisfies $|R_{f^*_A} - \hat{R}_{f^*_A}(z)| \le 2 \mathfrak{R}_n^{\mathrm{abs}}(\ell \circ
\mathcal{F}) + 4\sqrt{\frac{2 \log(4/\delta)}{n}}$. -/
theorem pac_generalization_bound_metricLearning_abs {n d k : ℕ} (hn : 0 < n) {Y : Type*}
    [MeasurableSpace Y]
    (P : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y))
    [IsProbabilityMeasure P] (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (ℓ : ℝ → Y → ℝ)
    (hℓmeas : Measurable (Function.uncurry ℓ))
    (hℓcont : ∀ y : Y, Continuous (fun ρ : ℝ ↦ ℓ ρ y))
    (hℓbdd : ∀ ρ : ℝ, ∀ y : Y, ℓ ρ y ∈ Set.Icc 0 1)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let α := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y
    let 𝒢loss : Set (α → ℝ) :=
      (fun (A : Matrix (Fin d) (Fin k) ℝ) (p : α) ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2) '' 𝒢
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → α | ∀ A ∈ 𝒢,
        |expectedRisk P ϕ ℓ A - empiricalRisk ϕ ℓ A z| ≤
          2 * ProbabilityTheory.absPopulationRademacherComplexity (Fin n) P 𝒢loss +
            4 * Real.sqrt (2 * Real.log (4 / δ) / n)} := by
  intro α 𝒢loss
  let fromEucl : EuclideanSpace ℝ (Fin d × Fin k) → Matrix (Fin d) (Fin k) ℝ :=
    fun v i j ↦ v.ofLp (i, j)
  have hfrom_cont : Continuous fromEucl :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      PiLp.continuous_apply 2 (fun _ : Fin d × Fin k ↦ ℝ) (i, j)
  have hgloss_eq : 𝒢loss = (fun (v : EuclideanSpace ℝ (Fin d × Fin k)) (p : α) ↦
      ℓ (inducedDistance ϕ (fromEucl v) p.1.1 p.1.2) p.2) '' (fromEucl ⁻¹' 𝒢) := by
    ext g; simp only [Set.mem_image, Set.mem_preimage, 𝒢loss]
    exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨(EuclideanSpace.equiv (Fin d × Fin k) ℝ).symm fun q ↦ A q.1 q.2,
      hA, h⟩, fun ⟨v, hv, h⟩ ↦ ⟨fromEucl v, hv, h⟩⟩
  have hsep : ProbabilityTheory.HasCountablePointwiseDense 𝒢loss := by
    rw [hgloss_eq]
    exact ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous (fromEucl ⁻¹' 𝒢) _
      fun p ↦ (hℓcont p.2).comp ((continuous_inducedDistance hϕ p.1.1 p.1.2).comp hfrom_cont)
  have hmeas : ∀ g ∈ 𝒢loss, Measurable g := by
    rintro _ ⟨A, _, rfl⟩
    have hcont_pair : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        inducedDistance ϕ A q.1 q.2) := by
      have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          inducedDistance ϕ A q.1 q.2) =
          fun q ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, (ϕ ⟪colVec A j, q.1⟫ - ϕ ⟪colVec A j, q.2⟫) ^ 2 :=
        funext fun q ↦ inducedDistance_eq_sum ϕ A q.1 q.2
      rw [heq]; fun_prop
    exact hℓmeas.comp ((hcont_pair.measurable.comp measurable_fst).prodMk measurable_snd)
  have hbdd : ∀ g ∈ 𝒢loss, ∀ p : α, |g p| ≤ (1 : ℝ) := by
    rintro _ ⟨A, _, rfl⟩ p
    have hp := hℓbdd (inducedDistance ϕ A p.1.1 p.1.2) p.2
    exact abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
  have hpac := ProbabilityTheory.measureReal_empiricalSupDiscrepancy_le_pac_ge
    P hn hsep hmeas zero_le_one hbdd hδ hδ1
  refine hpac.trans (MeasureTheory.measureReal_mono fun z hz A hA ↦ ?_)
  simp only [Set.mem_ofPred_eq, mul_one] at hz ⊢
  let gA : α → ℝ := fun p ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2
  have hgA : gA ∈ 𝒢loss := ⟨A, hA, rfl⟩
  have hdisc_bdd : BddAbove ((fun f : α → ℝ ↦
      |ProbabilityTheory.empiricalExpectation z f - ∫ p, f p ∂P|) '' 𝒢loss) := by
    refine ⟨2, fun _ ⟨g, hg, h⟩ ↦ h ▸ ?_⟩
    have hint : Integrable g P :=
      Integrable.of_bound (hmeas g hg).aestronglyMeasurable 1
        (ae_of_all P fun p ↦ (Real.norm_eq_abs _).trans_le (hbdd g hg p))
    have h1 : |ProbabilityTheory.empiricalExpectation z g| ≤ 1 := by
      rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hbdd g hg (z i)))
        (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by simp [(Nat.cast_pos.mpr hn).ne'])
    have h2 : |∫ p, g p ∂P| ≤ 1 := by
      calc |∫ p, g p ∂P| ≤ ∫ p, |g p| ∂P := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
        _ ≤ ∫ _ : α, (1 : ℝ) ∂P := integral_mono hint.abs (integrable_const 1) (hbdd g hg)
        _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith [abs_sub (ProbabilityTheory.empiricalExpectation z g) (∫ p, g p ∂P)]
  have hsub := ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy hdisc_bdd hgA
  have heq_risk : |expectedRisk P ϕ ℓ A - empiricalRisk ϕ ℓ A z| =
      |ProbabilityTheory.empiricalExpectation z gA - ∫ p, gA p ∂P| := by
    rw [abs_sub_comm, empiricalRisk_def, expectedRisk_def]
  exact heq_risk ▸ hsub.trans hz

end LossesAndPAC

end Papers.arxiv_2102_03802
