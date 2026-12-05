module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Khosravi and Roy S. Smith, "On Robustness of Kernel-Based Regularized System
Identification", arXiv:2105.12516, https://arxiv.org/abs/2105.12516. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

/-!
# Notation, Weighted Inner Products, and Kernel Factorizations

This module formalizes Section 2 of Khosravi and Smith, *On Robustness of
Kernel-Based Regularized System Identification* (`arXiv:2105.12516`), together with the kernel
matrix factorization bridges `K = R * Rᵀ` (both the symmetric matrix square root `CFC.sqrt K`
and the lower-triangular Cholesky factor) used in the robustness equivalence theorem.

## Main declarations

- **Kernel-weighted vector inner product and norm**:
  `Papers.arxiv_2105_12516.kernelVecInner`, `Papers.arxiv_2105_12516.kernelVecInner_def`,
  `Papers.arxiv_2105_12516.kernelVecInner_apply`,
  `Papers.arxiv_2105_12516.kernelVecInner_eq_inner_toEuclideanLin`,
  `Papers.arxiv_2105_12516.kernelVecInner_one`,
  `Papers.arxiv_2105_12516.kernelVecInner_comm_of_isSymm`,
  `Papers.arxiv_2105_12516.kernelVecInner_add_left`,
  `Papers.arxiv_2105_12516.kernelVecInner_add_right`,
  `Papers.arxiv_2105_12516.kernelVecInner_sub_left`,
  `Papers.arxiv_2105_12516.kernelVecInner_sub_right`,
  `Papers.arxiv_2105_12516.kernelVecInner_smul_left`,
  `Papers.arxiv_2105_12516.kernelVecInner_smul_right`,
  `Papers.arxiv_2105_12516.kernelVecInner_zero_left`,
  `Papers.arxiv_2105_12516.kernelVecInner_zero_right`,
  `Papers.arxiv_2105_12516.kernelVecInner_neg_left`,
  `Papers.arxiv_2105_12516.kernelVecInner_neg_right`,
  `Papers.arxiv_2105_12516.kernelVecInner_self_nonneg`,
  `Papers.arxiv_2105_12516.kernelVecInner_self_eq_zero_iff_of_posDef`,
  `Papers.arxiv_2105_12516.kernelVecInner_self_pos`,
  `Papers.arxiv_2105_12516.kernelVecNorm`, `Papers.arxiv_2105_12516.kernelVecNorm_def`,
  `Papers.arxiv_2105_12516.kernelVecNorm_eq_sqrt_kernelVecInner`,
  `Papers.arxiv_2105_12516.kernelVecNorm_one`,
  `Papers.arxiv_2105_12516.kernelVecNorm_nonneg`,
  `Papers.arxiv_2105_12516.kernelVecNorm_zero`, `Papers.arxiv_2105_12516.kernelVecNorm_neg`,
  `Papers.arxiv_2105_12516.kernelVecNorm_smul`,
  `Papers.arxiv_2105_12516.kernelVecNorm_sq_of_posSemidef`,
  `Papers.arxiv_2105_12516.kernelVecNorm_eq_zero_iff_of_posDef`,
  `Papers.arxiv_2105_12516.kernelVecNorm_add_le_of_posSemidef`,
  `Papers.arxiv_2105_12516.abs_kernelVecInner_le_mul`.
- **Frobenius inner product and norm bridges**:
  `Papers.arxiv_2105_12516.frobeniusInner_eq_trace`,
  `Papers.arxiv_2105_12516.frobeniusNorm_sq_eq_trace`,
  `Papers.arxiv_2105_12516.frobeniusNorm_eq_sqrt_trace`,
  `Papers.arxiv_2105_12516.frobeniusNorm_sq_eq_sum_sq`,
  `Papers.arxiv_2105_12516.frobeniusNorm_vecMulVec`,
  `Papers.arxiv_2105_12516.frobeniusNorm_transpose`.
- **Kernel-weighted matrix inner product and norm**:
  `Papers.arxiv_2105_12516.kernelMatInner`, `Papers.arxiv_2105_12516.kernelMatInner_def`,
  `Papers.arxiv_2105_12516.kernelMatInner_one`,
  `Papers.arxiv_2105_12516.kernelMatInner_comm_of_isSymm`,
  `Papers.arxiv_2105_12516.kernelMatInner_add_left`,
  `Papers.arxiv_2105_12516.kernelMatInner_add_right`,
  `Papers.arxiv_2105_12516.kernelMatInner_sub_left`,
  `Papers.arxiv_2105_12516.kernelMatInner_sub_right`,
  `Papers.arxiv_2105_12516.kernelMatInner_smul_left`,
  `Papers.arxiv_2105_12516.kernelMatInner_smul_right`,
  `Papers.arxiv_2105_12516.kernelMatInner_zero_left`,
  `Papers.arxiv_2105_12516.kernelMatInner_zero_right`,
  `Papers.arxiv_2105_12516.kernelMatInner_neg_left`,
  `Papers.arxiv_2105_12516.kernelMatInner_neg_right`,
  `Papers.arxiv_2105_12516.kernelMatInner_self_nonneg`,
  `Papers.arxiv_2105_12516.kernelMatInner_self_eq_zero_iff_of_posDef`,
  `Papers.arxiv_2105_12516.kernelMatInner_self_pos`,
  `Papers.arxiv_2105_12516.kernelMatNorm`, `Papers.arxiv_2105_12516.kernelMatNorm_def`,
  `Papers.arxiv_2105_12516.kernelMatNorm_eq_sqrt_kernelMatInner`,
  `Papers.arxiv_2105_12516.kernelMatNorm_one`,
  `Papers.arxiv_2105_12516.kernelMatNorm_nonneg`,
  `Papers.arxiv_2105_12516.kernelMatNorm_zero`, `Papers.arxiv_2105_12516.kernelMatNorm_neg`,
  `Papers.arxiv_2105_12516.kernelMatNorm_smul`,
  `Papers.arxiv_2105_12516.kernelMatNorm_sq_of_posSemidef`,
  `Papers.arxiv_2105_12516.kernelMatNorm_eq_zero_iff_of_posDef`,
  `Papers.arxiv_2105_12516.kernelMatNorm_add_le_of_posSemidef`,
  `Papers.arxiv_2105_12516.abs_kernelMatInner_le_mul`.
- **Kernel factorization bridges (`K = R * Rᵀ`), square root, and Cholesky**:
  `Papers.arxiv_2105_12516.kernelMatInner_eq_inner_mul`,
  `Papers.arxiv_2105_12516.kernelMatNorm_eq_norm_mul`,
  `Papers.arxiv_2105_12516.transpose_inv_mulVec_inv_eq_inv_mulVec`,
  `Papers.arxiv_2105_12516.kernelVecNorm_inv_eq_norm_inv_mulVec`,
  `Papers.arxiv_2105_12516.isUnit_iff_posDef_of_mul_transpose_eq`,
  `Papers.arxiv_2105_12516.cfcSqrt_posSemidef`, `Papers.arxiv_2105_12516.cfcSqrt_isSymm`,
  `Papers.arxiv_2105_12516.cfcSqrt_mul_transpose_eq`,
  `Papers.arxiv_2105_12516.cfcSqrt_posDef`, `Papers.arxiv_2105_12516.isUnit_cfcSqrt`,
  `Papers.arxiv_2105_12516.exists_isLowerTriangular_isUnit_mul_transpose_eq`.
- **Non-vacuity and separation witness on `Fin 2`**:
  `Papers.arxiv_2105_12516.witnessKernelFinTwo`,
  `Papers.arxiv_2105_12516.witnessKernelFinTwo_def`,
  `Papers.arxiv_2105_12516.witnessKernelFinTwo_apply`,
  `Papers.arxiv_2105_12516.witnessKernelFinTwo_posDef`,
  `Papers.arxiv_2105_12516.kernel_norm_separation_fin_two`.

## Source correspondence

- `sec_02_preli.tex`:
  - Vector inner product and norm (lines 7–8): `Papers.arxiv_2105_12516.kernelVecInner`,
    `Papers.arxiv_2105_12516.kernelVecNorm`.
  - Frobenius and matrix weighted inner product and norm (lines 9–10):
    `Papers.arxiv_2105_12516.frobeniusInner_eq_trace`,
    `Papers.arxiv_2105_12516.frobeniusNorm_eq_sqrt_trace`,
    `Papers.arxiv_2105_12516.kernelMatInner`, `Papers.arxiv_2105_12516.kernelMatNorm`.
- `sec_04_RobustnessRegSysID.tex` (line 29):
  - Matrix factorization `K = R * Rᵀ` via symmetric square root and Cholesky factor:
    `Papers.arxiv_2105_12516.cfcSqrt_posDef`,
    `Papers.arxiv_2105_12516.cfcSqrt_mul_transpose_eq`,
    `Papers.arxiv_2105_12516.exists_isLowerTriangular_isUnit_mul_transpose_eq`,
    `Papers.arxiv_2105_12516.kernelMatNorm_eq_norm_mul`,
    `Papers.arxiv_2105_12516.kernelVecNorm_inv_eq_norm_inv_mulVec`,
    `Papers.arxiv_2105_12516.transpose_inv_mulVec_inv_eq_inv_mulVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_12516

open scoped Matrix InnerProductSpace RealInnerProductSpace MatrixOrder Matrix.Norms.Frobenius

noncomputable section

/-! ### Kernel-Weighted Vector Inner Product and Norm -/

section VectorWeighted

variable {n : ℕ}

/-- The kernel-weighted inner product `⟪a, b⟫_K := aᵀ K b` on `EuclideanSpace ℝ (Fin n)`. -/
def kernelVecInner (K : Matrix (Fin n) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  a.ofLp ⬝ᵥ K *ᵥ b.ofLp

/-- Unfolded definition of `Papers.arxiv_2105_12516.kernelVecInner`. -/
theorem kernelVecInner_def (K : Matrix (Fin n) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K a b = a.ofLp ⬝ᵥ K *ᵥ b.ofLp := by rfl

@[simp, grind =]
theorem kernelVecInner_apply (K : Matrix (Fin n) (Fin n) ℝ) (a b : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K a b = a.ofLp ⬝ᵥ K *ᵥ b.ofLp := by rfl

/-- Expression of `kernelVecInner K a b` in terms of `Matrix.toEuclideanLin`. -/
theorem kernelVecInner_eq_inner_toEuclideanLin (K : Matrix (Fin n) (Fin n) ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K a b = ⟪a, K.toEuclideanLin b⟫_ℝ := by
  rw [kernelVecInner_def]
  simpa only [Matrix.toEuclideanCLM_apply] using (Matrix.inner_toEuclideanCLM K a b).symm

/-- For the identity matrix `1`, `kernelVecInner 1 a b` is the Euclidean inner product `⟪a, b⟫_ℝ`.
-/
theorem kernelVecInner_one (a b : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner (1 : Matrix (Fin n) (Fin n) ℝ) a b = ⟪a, b⟫_ℝ := by
  rw [kernelVecInner_eq_inner_toEuclideanLin, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Symmetry of `kernelVecInner K` when `K.IsSymm`. -/
theorem kernelVecInner_comm_of_isSymm {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (a b : EuclideanSpace ℝ (Fin n)) : kernelVecInner K a b = kernelVecInner K b a := by
  rw [kernelVecInner_eq_inner_toEuclideanLin, kernelVecInner_eq_inner_toEuclideanLin,
    Matrix.inner_toEuclideanLin_comm_of_isSymm hK a b]

/-- Left additivity of `kernelVecInner`. -/
theorem kernelVecInner_add_left (K : Matrix (Fin n) (Fin n) ℝ)
    (a₁ a₂ b : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K (a₁ + a₂) b = kernelVecInner K a₁ b + kernelVecInner K a₂ b := by
  simp only [kernelVecInner_def, WithLp.ofLp_add, add_dotProduct]

/-- Right additivity of `kernelVecInner`. -/
theorem kernelVecInner_add_right (K : Matrix (Fin n) (Fin n) ℝ)
    (a b₁ b₂ : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K a (b₁ + b₂) = kernelVecInner K a b₁ + kernelVecInner K a b₂ := by
  simp only [kernelVecInner_def, WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add]

/-- Left subtraction of `kernelVecInner`. -/
theorem kernelVecInner_sub_left (K : Matrix (Fin n) (Fin n) ℝ)
    (a₁ a₂ b : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K (a₁ - a₂) b = kernelVecInner K a₁ b - kernelVecInner K a₂ b := by
  simp only [kernelVecInner_def, WithLp.ofLp_sub, sub_dotProduct]

/-- Right subtraction of `kernelVecInner`. -/
theorem kernelVecInner_sub_right (K : Matrix (Fin n) (Fin n) ℝ)
    (a b₁ b₂ : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K a (b₁ - b₂) = kernelVecInner K a b₁ - kernelVecInner K a b₂ := by
  simp only [kernelVecInner_def, WithLp.ofLp_sub, Matrix.mulVec_sub, dotProduct_sub]

/-- Left homogeneity of `kernelVecInner`. -/
theorem kernelVecInner_smul_left (K : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K (c • a) b = c * kernelVecInner K a b := by
  simp only [kernelVecInner_def, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]

/-- Right homogeneity of `kernelVecInner`. -/
theorem kernelVecInner_smul_right (K : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K a (c • b) = c * kernelVecInner K a b := by
  simp only [kernelVecInner_def, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul]

/-- Zero on the left in `kernelVecInner`. -/
theorem kernelVecInner_zero_left (K : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K 0 b = 0 := by
  simp only [kernelVecInner_def, WithLp.ofLp_zero, zero_dotProduct]

/-- Zero on the right in `kernelVecInner`. -/
theorem kernelVecInner_zero_right (K : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K a 0 = 0 := by
  simp only [kernelVecInner_def, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero]

/-- Negation on the left in `kernelVecInner`. -/
theorem kernelVecInner_neg_left (K : Matrix (Fin n) (Fin n) ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K (-a) b = -kernelVecInner K a b := by
  simp only [kernelVecInner_def, WithLp.ofLp_neg, neg_dotProduct]

/-- Negation on the right in `kernelVecInner`. -/
theorem kernelVecInner_neg_right (K : Matrix (Fin n) (Fin n) ℝ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    kernelVecInner K a (-b) = -kernelVecInner K a b := by
  simp only [kernelVecInner_def, WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg]

/-- Nonnegativity of `kernelVecInner K a a` for positive-semidefinite `K`. -/
theorem kernelVecInner_self_nonneg {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (a : EuclideanSpace ℝ (Fin n)) : 0 ≤ kernelVecInner K a a := by
  rw [kernelVecInner_def]
  simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg a.ofLp

/-- Strict positivity of `kernelVecInner K a a` for positive-definite `K` and nonzero `a`. -/
theorem kernelVecInner_self_pos {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) : 0 < kernelVecInner K a a := by
  rw [kernelVecInner_def]
  simpa only [star_trivial] using
    hK.dotProduct_mulVec_pos (fun h ↦ ha (WithLp.ofLp_injective 2 h))

/-- Definiteness of `kernelVecInner K a a` for positive-definite `K`. -/
theorem kernelVecInner_self_eq_zero_iff_of_posDef {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    {a : EuclideanSpace ℝ (Fin n)} : kernelVecInner K a a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ kernelVecInner_zero_left K 0⟩
  by_contra hne
  exact (kernelVecInner_self_pos hK hne).ne' h

/-- The kernel-weighted Euclidean norm `‖a‖_K := √(aᵀ K a)` on `EuclideanSpace ℝ (Fin n)`. -/
def kernelVecNorm (K : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Matrix.weightedNorm K a

/-- Unfolded definition of `Papers.arxiv_2105_12516.kernelVecNorm`. -/
theorem kernelVecNorm_def (K : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    kernelVecNorm K a = Matrix.weightedNorm K a := by rfl

/-- Expression of `kernelVecNorm K a` as `Real.sqrt (kernelVecInner K a a)`. -/
theorem kernelVecNorm_eq_sqrt_kernelVecInner (K : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    kernelVecNorm K a = Real.sqrt (kernelVecInner K a a) := by
  rw [kernelVecNorm_def, Matrix.weightedNorm_def, kernelVecInner_eq_inner_toEuclideanLin]

/-- For `K = 1`, `kernelVecNorm 1 a` reduces to the Euclidean norm `‖a‖`. -/
@[simp, grind =]
theorem kernelVecNorm_one (a : EuclideanSpace ℝ (Fin n)) :
    kernelVecNorm (1 : Matrix (Fin n) (Fin n) ℝ) a = ‖a‖ := by
  rw [kernelVecNorm_def, Matrix.weightedNorm_one]

/-- Nonnegativity of `kernelVecNorm`. -/
theorem kernelVecNorm_nonneg (K : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    0 ≤ kernelVecNorm K a := by
  rw [kernelVecNorm_def]
  exact Matrix.weightedNorm_nonneg K a

@[simp, grind =]
theorem kernelVecNorm_zero (K : Matrix (Fin n) (Fin n) ℝ) : kernelVecNorm K 0 = 0 := by
  rw [kernelVecNorm_def, Matrix.weightedNorm_zero]

@[simp, grind =]
theorem kernelVecNorm_neg (K : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    kernelVecNorm K (-a) = kernelVecNorm K a := by
  rw [kernelVecNorm_def, Matrix.weightedNorm_neg, kernelVecNorm_def]

@[simp, grind =]
theorem kernelVecNorm_smul (K : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    kernelVecNorm K (c • a) = |c| * kernelVecNorm K a := by
  rw [kernelVecNorm_def, Matrix.weightedNorm_smul, kernelVecNorm_def]

/-- Squared kernel-weighted vector norm for positive-semidefinite `K`. -/
theorem kernelVecNorm_sq_of_posSemidef {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (a : EuclideanSpace ℝ (Fin n)) : kernelVecNorm K a ^ 2 = kernelVecInner K a a := by
  rw [kernelVecNorm_def, Matrix.weightedNorm_sq_of_posSemidef hK,
    kernelVecInner_eq_inner_toEuclideanLin]

/-- Definiteness of `kernelVecNorm` for positive-definite `K`: `kernelVecNorm K a = 0 ↔ a = 0`. -/
theorem kernelVecNorm_eq_zero_iff_of_posDef {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    {a : EuclideanSpace ℝ (Fin n)} : kernelVecNorm K a = 0 ↔ a = 0 := by
  rw [kernelVecNorm_def, Matrix.weightedNorm_eq_zero_iff_of_posDef hK]

/-- Triangle inequality for `kernelVecNorm` when `K.PosSemidef`. -/
theorem kernelVecNorm_add_le_of_posSemidef {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (a b : EuclideanSpace ℝ (Fin n)) :
    kernelVecNorm K (a + b) ≤ kernelVecNorm K a + kernelVecNorm K b := by
  rw [kernelVecNorm_def, kernelVecNorm_def, kernelVecNorm_def]
  exact Matrix.weightedNorm_add_le_of_posSemidef hK a b

/-- Cauchy–Schwarz inequality for `kernelVecInner` when `K.PosSemidef`. -/
theorem abs_kernelVecInner_le_mul {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (a b : EuclideanSpace ℝ (Fin n)) :
    |kernelVecInner K a b| ≤ kernelVecNorm K a * kernelVecNorm K b := by
  let R := CFC.sqrt K
  have hRs : R.IsSymm := by
    rw [← Matrix.isHermitian_iff_isSymm]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  have hRR : Rᵀ * R = K := by
    rw [hRs.eq]
    exact CFC.sqrt_mul_sqrt_self K hK.nonneg
  have hinner : kernelVecInner K a b = ⟪R.toEuclideanLin a, R.toEuclideanLin b⟫_ℝ := by
    rw [kernelVecInner_eq_inner_toEuclideanLin, ← hRR, Matrix.mul_toEuclideanLin_apply,
      Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose]
  have ha : kernelVecNorm K a = ‖R.toEuclideanLin a‖ := by
    rw [kernelVecNorm_def, Matrix.weightedNorm_eq_norm_toEuclideanLin hRR]
  have hb : kernelVecNorm K b = ‖R.toEuclideanLin b‖ := by
    rw [kernelVecNorm_def, Matrix.weightedNorm_eq_norm_toEuclideanLin hRR]
  rw [hinner, ha, hb]
  exact abs_real_inner_le_norm (R.toEuclideanLin a) (R.toEuclideanLin b)

end VectorWeighted

/-! ### Frobenius Inner Product, Frobenius Norm Bridges, and Kernel-Weighted Matrix Inner Product -/

section MatrixWeighted

variable {m n : ℕ}

/-- Identification of the `TauCeti` Frobenius inner product `⟪A, B⟫_ℝ` with `trace(A * Bᵀ)`. -/
theorem frobeniusInner_eq_trace (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, B⟫_ℝ = (A * Bᵀ).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.trace_transpose (Aᵀ * B),
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

/-- Squared Frobenius norm identity `‖A‖ ^ 2 = (A * Aᵀ).trace`. -/
theorem frobeniusNorm_sq_eq_trace (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [← real_inner_self_eq_norm_sq, frobeniusInner_eq_trace]

/-- Trace formula `‖A‖ = √trace(A * Aᵀ)` for the Frobenius norm. -/
theorem frobeniusNorm_eq_sqrt_trace (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Real.sqrt (A * Aᵀ).trace := by
  rw [← frobeniusNorm_sq_eq_trace, Real.sqrt_sq (norm_nonneg A)]

/-- Entrywise sum-of-squares identity `‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2`. -/
theorem frobeniusNorm_sq_eq_sum_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [frobeniusNorm_sq_eq_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Frobenius norm of a rank-one outer product `Matrix.vecMulVec u.ofLp v.ofLp`. -/
theorem frobeniusNorm_vecMulVec (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.vecMulVec u.ofLp v.ofLp‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖Matrix.vecMulVec u.ofLp v.ofLp‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum_sq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.vecMulVec_apply, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have h1 : 0 ≤ ‖Matrix.vecMulVec u.ofLp v.ofLp‖ := norm_nonneg _
  have h2 : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  nlinarith

/-- Transposition invariance of the Frobenius norm. -/
theorem frobeniusNorm_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  have hsq : ‖Aᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobeniusNorm_sq_eq_trace, frobeniusNorm_sq_eq_trace, Matrix.transpose_transpose,
      Matrix.trace_mul_comm, ← Matrix.trace_transpose (A * Aᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have h1 : 0 ≤ ‖Aᵀ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖A‖ := norm_nonneg _
  nlinarith

/-- The kernel-weighted matrix inner product `⟪A, B⟫_K := trace(A * K * Bᵀ)`. -/
def kernelMatInner (K : Matrix (Fin n) (Fin n) ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (A * K * Bᵀ).trace

/-- Unfolded definition of `Papers.arxiv_2105_12516.kernelMatInner`. -/
theorem kernelMatInner_def (K : Matrix (Fin n) (Fin n) ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K A B = (A * K * Bᵀ).trace := by rfl

/-- For `K = 1`, `kernelMatInner 1 A B` coincides with the Frobenius inner product `⟪A, B⟫_ℝ`. -/
theorem kernelMatInner_one (A B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner (1 : Matrix (Fin n) (Fin n) ℝ) A B = ⟪A, B⟫_ℝ := by
  rw [kernelMatInner_def, Matrix.mul_one, frobeniusInner_eq_trace]

/-- Symmetry of `kernelMatInner K` when `K.IsSymm`. -/
theorem kernelMatInner_comm_of_isSymm {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K A B = kernelMatInner K B A := by
  rw [kernelMatInner_def, kernelMatInner_def, ← Matrix.trace_transpose (A * K * Bᵀ),
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hK.eq,
    Matrix.mul_assoc]

/-- Left additivity of `kernelMatInner`. -/
theorem kernelMatInner_add_left (K : Matrix (Fin n) (Fin n) ℝ)
    (A₁ A₂ B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K (A₁ + A₂) B = kernelMatInner K A₁ B + kernelMatInner K A₂ B := by
  simp only [kernelMatInner_def, Matrix.add_mul, Matrix.trace_add]

/-- Right additivity of `kernelMatInner`. -/
theorem kernelMatInner_add_right (K : Matrix (Fin n) (Fin n) ℝ)
    (A B₁ B₂ : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K A (B₁ + B₂) = kernelMatInner K A B₁ + kernelMatInner K A B₂ := by
  simp only [kernelMatInner_def, Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add]

/-- Left subtraction of `kernelMatInner`. -/
theorem kernelMatInner_sub_left (K : Matrix (Fin n) (Fin n) ℝ)
    (A₁ A₂ B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K (A₁ - A₂) B = kernelMatInner K A₁ B - kernelMatInner K A₂ B := by
  simp only [kernelMatInner_def, Matrix.sub_mul, Matrix.trace_sub]

/-- Right subtraction of `kernelMatInner`. -/
theorem kernelMatInner_sub_right (K : Matrix (Fin n) (Fin n) ℝ)
    (A B₁ B₂ : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K A (B₁ - B₂) = kernelMatInner K A B₁ - kernelMatInner K A B₂ := by
  simp only [kernelMatInner_def, Matrix.transpose_sub, Matrix.mul_sub, Matrix.trace_sub]

/-- Left homogeneity of `kernelMatInner`. -/
theorem kernelMatInner_smul_left (K : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K (c • A) B = c * kernelMatInner K A B := by
  simp only [kernelMatInner_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Right homogeneity of `kernelMatInner`. -/
theorem kernelMatInner_smul_right (K : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K A (c • B) = c * kernelMatInner K A B := by
  simp only [kernelMatInner_def, Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]

/-- Zero on the left in `kernelMatInner`. -/
theorem kernelMatInner_zero_left (K : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K 0 B = 0 := by
  simp only [kernelMatInner_def, Matrix.zero_mul, Matrix.trace_zero]

/-- Zero on the right in `kernelMatInner`. -/
theorem kernelMatInner_zero_right (K : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K A 0 = 0 := by
  simp only [kernelMatInner_def, Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero]

/-- Negation on the left in `kernelMatInner`. -/
theorem kernelMatInner_neg_left (K : Matrix (Fin n) (Fin n) ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K (-A) B = -kernelMatInner K A B := by
  simp only [kernelMatInner_def, Matrix.neg_mul, Matrix.trace_neg]

/-- Negation on the right in `kernelMatInner`. -/
theorem kernelMatInner_neg_right (K : Matrix (Fin n) (Fin n) ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K A (-B) = -kernelMatInner K A B := by
  simp only [kernelMatInner_def, Matrix.transpose_neg, Matrix.mul_neg, Matrix.trace_neg]

/-- Nonnegativity of `kernelMatInner K A A` for positive-semidefinite `K`. -/
theorem kernelMatInner_self_nonneg {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ kernelMatInner K A A := by
  rw [kernelMatInner_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hK.mul_mul_conjTranspose_same A).trace_nonneg

/-- The kernel-weighted matrix norm `‖A‖_K := √trace(A * K * Aᵀ)`. -/
def kernelMatNorm (K : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (A * K * Aᵀ).trace

/-- Unfolded definition of `Papers.arxiv_2105_12516.kernelMatNorm`. -/
theorem kernelMatNorm_def (K : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatNorm K A = Real.sqrt (A * K * Aᵀ).trace := by rfl

/-- Expression of `kernelMatNorm K A` as `Real.sqrt (kernelMatInner K A A)`. -/
theorem kernelMatNorm_eq_sqrt_kernelMatInner (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatNorm K A = Real.sqrt (kernelMatInner K A A) := by rfl

/-- For `K = 1`, `kernelMatNorm 1 A` reduces to the Frobenius norm `‖A‖`. -/
theorem kernelMatNorm_one (A : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatNorm (1 : Matrix (Fin n) (Fin n) ℝ) A = ‖A‖ := by
  rw [kernelMatNorm_def, Matrix.mul_one, frobeniusNorm_eq_sqrt_trace]

/-- Nonnegativity of `kernelMatNorm`. -/
theorem kernelMatNorm_nonneg (K : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ kernelMatNorm K A :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem kernelMatNorm_zero (K : Matrix (Fin n) (Fin n) ℝ) :
    kernelMatNorm K (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [kernelMatNorm_def]

@[simp, grind =]
theorem kernelMatNorm_neg (K : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatNorm K (-A) = kernelMatNorm K A := by
  simp [kernelMatNorm_def]

@[simp, grind =]
theorem kernelMatNorm_smul (K : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatNorm K (c • A) = |c| * kernelMatNorm K A := by
  rw [kernelMatNorm_eq_sqrt_kernelMatInner, kernelMatInner_smul_left, kernelMatInner_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    kernelMatNorm_eq_sqrt_kernelMatInner]

/-- Squared kernel-weighted matrix norm for positive-semidefinite `K`. -/
theorem kernelMatNorm_sq_of_posSemidef {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) : kernelMatNorm K A ^ 2 = kernelMatInner K A A := by
  rw [kernelMatNorm_eq_sqrt_kernelMatInner, Real.sq_sqrt (kernelMatInner_self_nonneg hK A)]

end MatrixWeighted

/-! ### Matrix Factorization Bridges (`K = R * Rᵀ`), Square Root, and Cholesky Factor -/

section FactorizationBridges

variable {m n : ℕ}

/-- Under any factorization `R * Rᵀ = K`,
`kernelMatInner K A B = ⟪A * R, B * R⟫_ℝ`. -/
theorem kernelMatInner_eq_inner_mul {K R : Matrix (Fin n) (Fin n) ℝ}
    (hKR : R * Rᵀ = K) (A B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatInner K A B = ⟪A * R, B * R⟫_ℝ := by
  rw [kernelMatInner_def, frobeniusInner_eq_trace, ← hKR, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Under any factorization `R * Rᵀ = K`, `kernelMatNorm K A = ‖A * R‖`. -/
theorem kernelMatNorm_eq_norm_mul {K R : Matrix (Fin n) (Fin n) ℝ}
    (hKR : R * Rᵀ = K) (A : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatNorm K A = ‖A * R‖ := by
  rw [kernelMatNorm_def, frobeniusNorm_eq_sqrt_trace, ← hKR, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Under `R * Rᵀ = K`, invertibility of `R` is equivalent to positive definiteness of `K`. -/
theorem isUnit_iff_posDef_of_mul_transpose_eq {K R : Matrix (Fin n) (Fin n) ℝ}
    (hKR : R * Rᵀ = K) : IsUnit R ↔ K.PosDef := by
  have hRT : (Rᵀ)ᵀ * Rᵀ = K := by rwa [Matrix.transpose_transpose]
  have hU : IsUnit R ↔ IsUnit Rᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det R, Matrix.isUnit_iff_isUnit_det Rᵀ, Matrix.det_transpose]
  rw [hU]
  exact Matrix.isUnit_iff_posDef_of_transpose_mul_self hRT

/-- Matrix-inverse factorization identity `(Rᵀ)⁻¹ *ᵥ (R⁻¹ *ᵥ g) = K⁻¹ *ᵥ g` when `R * Rᵀ = K`.
-/
theorem transpose_inv_mulVec_inv_eq_inv_mulVec {K R : Matrix (Fin n) (Fin n) ℝ}
    (hKR : R * Rᵀ = K) (g : EuclideanSpace ℝ (Fin n)) :
    Rᵀ⁻¹ *ᵥ (R⁻¹ *ᵥ g.ofLp) = K⁻¹ *ᵥ g.ofLp := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_inv_rev R Rᵀ, hKR]

/-- Dual weighted vector norm identity `‖g‖_{K⁻¹} = ‖R⁻¹ g‖` when `R * Rᵀ = K`. -/
theorem kernelVecNorm_inv_eq_norm_inv_mulVec {K R : Matrix (Fin n) (Fin n) ℝ}
    (hKR : R * Rᵀ = K) (g : EuclideanSpace ℝ (Fin n)) :
    kernelVecNorm K⁻¹ g = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ g.ofLp)‖ := by
  have hfac : R⁻¹ᵀ * R⁻¹ = K⁻¹ := by
    rw [← hKR, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  rw [kernelVecNorm_def, Matrix.weightedNorm_eq_norm_toEuclideanLin hfac]
  rfl

/-- The CFC square root `CFC.sqrt K` of any square matrix `K` is positive semidefinite. -/
theorem cfcSqrt_posSemidef (K : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt K).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)

/-- Symmetry of the CFC square root `CFC.sqrt K`. -/
theorem cfcSqrt_isSymm (K : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt K).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm]
  exact (cfcSqrt_posSemidef K).isHermitian

/-- Reconstruction identity `CFC.sqrt K * (CFC.sqrt K)ᵀ = K` for positive-semidefinite `K`. -/
theorem cfcSqrt_mul_transpose_eq {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    CFC.sqrt K * (CFC.sqrt K)ᵀ = K := by
  rw [(cfcSqrt_isSymm K).eq]
  exact CFC.sqrt_mul_sqrt_self K hK.nonneg

/-- Invertibility of `CFC.sqrt K` when `K.PosDef`. -/
theorem isUnit_cfcSqrt {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) : IsUnit (CFC.sqrt K) := by
  have hmul : CFC.sqrt K * (CFC.sqrt K)ᵀ = K := cfcSqrt_mul_transpose_eq hK.posSemidef
  have hdet : (CFC.sqrt K).det ^ 2 = K.det := by
    calc
      (CFC.sqrt K).det ^ 2 = (CFC.sqrt K).det * (CFC.sqrt K)ᵀ.det := by
        rw [sq, Matrix.det_transpose]
      _ = (CFC.sqrt K * (CFC.sqrt K)ᵀ).det := (Matrix.det_mul _ _).symm
      _ = K.det := by rw [hmul]
  have hne : (CFC.sqrt K).det ≠ 0 := fun hzero ↦
    hK.det_pos.ne' (by rw [← hdet, hzero, zero_pow two_ne_zero])
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)

/-- Positive definiteness of `CFC.sqrt K` when `K.PosDef`. -/
theorem cfcSqrt_posDef {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) : (CFC.sqrt K).PosDef :=
  (cfcSqrt_posSemidef K).posDef_iff_isUnit.mpr (isUnit_cfcSqrt hK)

/-- Existence of a lower-triangular Cholesky factor `L` with strictly positive diagonal,
invertible, and satisfying `L * Lᵀ = K` for any positive-definite real matrix `K`. -/
theorem exists_isLowerTriangular_isUnit_mul_transpose_eq
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧ L * Lᵀ = K := by
  let A : TauCeti.PosDefMatrix n :=
    ⟨⟨K, Matrix.isHermitian_iff_isSelfAdjoint.mp hK.isHermitian⟩, hK⟩
  let L := TauCeti.cholesky A
  have hdet : L.1.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L.1 L.2.1]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (L.2.2 i).ne'
  refine ⟨L.1, L.2.1, L.2.2, (Matrix.isUnit_iff_isUnit_det L.1).mpr (isUnit_iff_ne_zero.mpr hdet),
    ?_⟩
  exact TauCeti.cholesky_mul_transpose A

/-- Definiteness of `kernelMatInner K A A` for positive-definite `K`. -/
theorem kernelMatInner_self_eq_zero_iff_of_posDef {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} : kernelMatInner K A A = 0 ↔ A = 0 := by
  let R := CFC.sqrt K
  have hKR : R * Rᵀ = K := cfcSqrt_mul_transpose_eq hK.posSemidef
  have hR : IsUnit R := isUnit_cfcSqrt hK
  rw [kernelMatInner_eq_inner_mul hKR, inner_self_eq_zero]
  refine ⟨fun hAR ↦ ?_, fun hA ↦ by rw [hA, Matrix.zero_mul]⟩
  calc
    A = A * (R * R⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det R).mp hR), Matrix.mul_one]
    _ = (A * R) * R⁻¹ := (Matrix.mul_assoc A R R⁻¹).symm
    _ = 0 := by rw [hAR, Matrix.zero_mul]

/-- Strict positivity of `kernelMatInner K A A` for positive-definite `K` and nonzero `A`. -/
theorem kernelMatInner_self_pos {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) : 0 < kernelMatInner K A A :=
  lt_of_le_of_ne (kernelMatInner_self_nonneg hK.posSemidef A)
    (fun h ↦ hA ((kernelMatInner_self_eq_zero_iff_of_posDef hK).mp h.symm))

/-- Definiteness of `kernelMatNorm` for positive-definite `K`: `kernelMatNorm K A = 0 ↔ A = 0`. -/
theorem kernelMatNorm_eq_zero_iff_of_posDef {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} : kernelMatNorm K A = 0 ↔ A = 0 := by
  let R := CFC.sqrt K
  have hKR : R * Rᵀ = K := cfcSqrt_mul_transpose_eq hK.posSemidef
  have hR : IsUnit R := isUnit_cfcSqrt hK
  rw [kernelMatNorm_eq_norm_mul hKR, norm_eq_zero]
  refine ⟨fun hAR ↦ ?_, fun hA ↦ by rw [hA, Matrix.zero_mul]⟩
  calc
    A = A * (R * R⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det R).mp hR), Matrix.mul_one]
    _ = (A * R) * R⁻¹ := (Matrix.mul_assoc A R R⁻¹).symm
    _ = 0 := by rw [hAR, Matrix.zero_mul]

/-- Triangle inequality for `kernelMatNorm` when `K.PosSemidef`. -/
theorem kernelMatNorm_add_le_of_posSemidef {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    kernelMatNorm K (A + B) ≤ kernelMatNorm K A + kernelMatNorm K B := by
  have hKR : CFC.sqrt K * (CFC.sqrt K)ᵀ = K := cfcSqrt_mul_transpose_eq hK
  rw [kernelMatNorm_eq_norm_mul hKR, kernelMatNorm_eq_norm_mul hKR,
    kernelMatNorm_eq_norm_mul hKR, Matrix.add_mul]
  exact norm_add_le (A * CFC.sqrt K) (B * CFC.sqrt K)

/-- Cauchy–Schwarz inequality for `kernelMatInner` when `K.PosSemidef`. -/
theorem abs_kernelMatInner_le_mul {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    |kernelMatInner K A B| ≤ kernelMatNorm K A * kernelMatNorm K B := by
  have hKR : CFC.sqrt K * (CFC.sqrt K)ᵀ = K := cfcSqrt_mul_transpose_eq hK
  rw [kernelMatInner_eq_inner_mul hKR, kernelMatNorm_eq_norm_mul hKR,
    kernelMatNorm_eq_norm_mul hKR]
  exact abs_real_inner_le_norm (A * CFC.sqrt K) (B * CFC.sqrt K)

end FactorizationBridges

/-! ### Non-Vacuity and Separation Witness on `Fin 2` -/

section Witnesses

/-- Non-diagonal `2 × 2` symmetric positive-definite kernel matrix `[[2, 1], [1, 2]]`. -/
def witnessKernelFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Unfolded definition of `Papers.arxiv_2105_12516.witnessKernelFinTwo`. -/
theorem witnessKernelFinTwo_def :
    witnessKernelFinTwo = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1 := by rfl

@[simp, grind =]
theorem witnessKernelFinTwo_apply (i j : Fin 2) :
    witnessKernelFinTwo i j = if i = j then 2 else 1 := by rfl

/-- Positive definiteness of `Papers.arxiv_2105_12516.witnessKernelFinTwo`. -/
theorem witnessKernelFinTwo_posDef : witnessKernelFinTwo.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ witnessKernelFinTwo *ᵥ x =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hboth.1, hboth.2])
    rcases hne with h0 | h1
    · linarith [sq_nonneg (x 0 + x 1), sq_pos_iff.mpr h0, sq_nonneg (x 1)]
    · linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_pos_iff.mpr h1]

/-- Non-vacuity and separation witness on `Fin 2`: `witnessKernelFinTwo` is non-diagonal and
positive definite, yields strictly positive vector and matrix weighted norms, and differs strictly
from the unweighted Euclidean and Frobenius norms. -/
theorem kernel_norm_separation_fin_two :
    let K := witnessKernelFinTwo
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    K.PosDef ∧ K 0 1 ≠ 0 ∧ 0 < kernelVecNorm K v ∧ kernelVecNorm K v ≠ ‖v‖ ∧
      0 < kernelMatNorm K A ∧ kernelMatNorm K A ≠ ‖A‖ := by
  dsimp only
  set K := witnessKernelFinTwo
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hv_inner : kernelVecInner K v v = 6 := by
    simp [K, v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hv_norm : kernelVecNorm K v = Real.sqrt 6 := by
    rw [kernelVecNorm_eq_sqrt_kernelVecInner, hv_inner]
  have hv_eucl : ‖v‖ = Real.sqrt 2 := by
    simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  have hA_inner : kernelMatInner K A A = 6 := by
    simp [kernelMatInner_def, K, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hA_norm : kernelMatNorm K A = Real.sqrt 6 := by
    rw [kernelMatNorm_eq_sqrt_kernelMatInner, hA_inner]
  have hA_frob : ‖A‖ = Real.sqrt 2 := by
    simp [frobeniusNorm_eq_sqrt_trace, A, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine ⟨witnessKernelFinTwo_posDef, by simp [K], ?_, ?_, ?_, ?_⟩
  · rw [hv_norm]; exact Real.sqrt_pos.mpr (by norm_num)
  · rw [hv_norm, hv_eucl]
    intro heq
    have hsq := congrArg (· ^ 2) heq
    norm_num at hsq
  · rw [hA_norm]; exact Real.sqrt_pos.mpr (by norm_num)
  · rw [hA_norm, hA_frob]
    intro heq
    have hsq := congrArg (· ^ 2) heq
    norm_num at hsq

end Witnesses

end

end Papers.arxiv_2105_12516

end
