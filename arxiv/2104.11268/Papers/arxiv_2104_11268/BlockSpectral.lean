module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dihan Dai, Yekaterina Epshteyn, Akil
   Narayan, "Hyperbolicity-Preserving and Well-Balanced Stochastic Galerkin Method for
   Two-Dimensional Shallow Water Equations", arXiv:2104.11268, https://arxiv.org/abs/2104.11268,
   DOI: https://doi.org/10.1016/j.jcp.2021.110901. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SimilarityNorm
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Block Spectral Theory and Real Eigenvalue Extremal Bounds

Develops the linear-algebraic and spectral machinery for the $3 \times 3$ block flux Jacobians of
the stochastic Galerkin shallow water system:

1. **Block $3 \times 3$ matrices of $K \times K$ blocks**: `block3` on `Fin 3 × Fin K`, linearity,
   multiplication, transposition, and symmetry criteria.
2. **Characteristic-polynomial and spectral reduction for decoupled blocks**: `charpoly` and
   `spectrum` invariance when zeroing off-diagonal blocks in row 2 (when column 2 off-diagonals
   vanish) or row 1 (when column 1 off-diagonals vanish), formalizing the flux-Jacobian
   eigenvalue reduction strategy.
3. **Real diagonalizability from symmetric similarity and extremal eigenvalues**:
   `minRealEigenvalue` ($\lambda_1$) and `maxRealEigenvalue` ($\lambda_{3K}$) via
   `sInf`/`sSup (spectrum ℝ A)`, invariance under similarity and block decoupling, Rayleigh quotient
   bounds on symmetric matrices, and the strict spectral gap $\lambda_1 < \lambda_{3K}$ forced by a
   positive-definite diagonal block difference $J_{11} - J_{33} = 4 E$.

## Main declarations

- `Papers.arxiv_2104_11268.block3`, `Papers.arxiv_2104_11268.block3_def`,
  `Papers.arxiv_2104_11268.block3_mul`, `Papers.arxiv_2104_11268.block3_transpose`,
  `Papers.arxiv_2104_11268.isSymm_block3_iff`.
- `Papers.arxiv_2104_11268.charpoly_block3_eq_zeroRowTwo`,
  `Papers.arxiv_2104_11268.spectrum_block3_eq_zeroRowTwo`,
  `Papers.arxiv_2104_11268.charpoly_block3_eq_zeroRowOne`,
  `Papers.arxiv_2104_11268.spectrum_block3_eq_zeroRowOne`.
- `Papers.arxiv_2104_11268.isRealDiagonalizable_of_isSymm`,
  `Papers.arxiv_2104_11268.isRealDiagonalizable_of_conj_isSymm`,
  `Papers.arxiv_2104_11268.charpoly_eq_of_conj_eq`,
  `Papers.arxiv_2104_11268.spectrum_eq_of_conj_eq`.
- `Papers.arxiv_2104_11268.minRealEigenvalue`, `Papers.arxiv_2104_11268.maxRealEigenvalue`,
  `Papers.arxiv_2104_11268.spectrum_finite`,
  `Papers.arxiv_2104_11268.spectrum_eq_range_of_diag`,
  `Papers.arxiv_2104_11268.spectrum_nonempty_of_isRealDiagonalizable`,
  `Papers.arxiv_2104_11268.minRealEigenvalue_le_maxRealEigenvalue_of_nonempty`,
  `Papers.arxiv_2104_11268.minRealEigenvalue_eq_iInf_of_diag`,
  `Papers.arxiv_2104_11268.maxRealEigenvalue_eq_iSup_of_diag`,
  `Papers.arxiv_2104_11268.minRealEigenvalue_block3_eq_zeroRowTwo`,
  `Papers.arxiv_2104_11268.maxRealEigenvalue_block3_eq_zeroRowTwo`,
  `Papers.arxiv_2104_11268.minRealEigenvalue_block3_eq_zeroRowOne`,
  `Papers.arxiv_2104_11268.maxRealEigenvalue_block3_eq_zeroRowOne`,
  `Papers.arxiv_2104_11268.minRealEigenvalue_lt_maxRealEigenvalue_of_block3_gap`.

## Source correspondence

- `Dai_Epshteyn_Narayan_2D.tex`:
  - Section 2.2, Remark 2.1: `charpoly_block3_eq_zeroRowTwo`, `spectrum_block3_eq_zeroRowTwo`,
    `charpoly_block3_eq_zeroRowOne`, `spectrum_block3_eq_zeroRowOne`,
    `minRealEigenvalue_block3_eq_zeroRowTwo` through `maxRealEigenvalue_block3_eq_zeroRowOne`.
  - Section 3: `isRealDiagonalizable_of_conj_isSymm`, `block3`.
  - Section 4.1:
    `minRealEigenvalue`, `maxRealEigenvalue`,
    `minRealEigenvalue_lt_maxRealEigenvalue_of_block3_gap`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2104_11268

noncomputable section BlockThree

/-- Block $3 \times 3$ matrix on `Fin 3 × Fin K` built from a $3 \times 3$ table of $K \times K$
real matrices. -/
def block3 {K : ℕ} (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ :=
  Matrix.of fun (a, i) (b, j) ↦ M a b i j

/-- Unfolded definition of `block3`. -/
theorem block3_def {K : ℕ} (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    block3 M = Matrix.of fun (a, i) (b, j) ↦ M a b i j := rfl

@[simp, grind =]
theorem block3_apply {K : ℕ} (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ)
    (a b : Fin 3) (i j : Fin K) :
    block3 M (a, i) (b, j) = M a b i j := rfl

@[simp, grind =]
theorem block3_add {K : ℕ} (A B : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    block3 A + block3 B = block3 (fun a b ↦ A a b + B a b) := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

@[simp, grind =]
theorem block3_sub {K : ℕ} (A B : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    block3 A - block3 B = block3 (fun a b ↦ A a b - B a b) := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

@[simp, grind =]
theorem block3_smul {K : ℕ} (c : ℝ) (A : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    c • block3 A = block3 (fun a b ↦ c • A a b) := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

/-- Block matrix multiplication on `Fin 3 × Fin K`. -/
@[simp, grind =]
theorem block3_mul {K : ℕ} (A B : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    block3 A * block3 B = block3 (fun a c ↦ ∑ b : Fin 3, A a b * B b c) := by
  ext ⟨a, i⟩ ⟨c, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [block3_apply, Matrix.sum_apply, Matrix.mul_apply]

/-- Identity matrix in `block3` form. -/
theorem block3_one (K : ℕ) :
    (1 : Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ) =
      block3 (fun a b ↦ if a = b then 1 else 0) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> by_cases hij : i = j <;>
    simp [Matrix.one_apply, hab, hij]

/-- Transpose of a `block3` matrix transposes each block and swaps block indices. -/
@[simp, grind =]
theorem block3_transpose {K : ℕ} (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    (block3 M)ᵀ = block3 (fun a b ↦ (M b a)ᵀ) := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

/-- Characterization of symmetry for `block3 M`. -/
theorem isSymm_block3_iff {K : ℕ} (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    (block3 M).IsSymm ↔ ∀ a b : Fin 3, (M b a)ᵀ = M a b := by
  constructor
  · intro h a b
    ext i j
    exact congrArg (fun N : Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ ↦ N (a, i) (b, j)) h
  · intro h
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [block3_transpose, block3_apply, h a b]

private def fin3SumEquivLast (K : ℕ) : Fin 3 × Fin K ≃ (Fin 2 × Fin K) ⊕ Fin K where
  toFun p := match p.1 with
    | 0 => Sum.inl (0, p.2)
    | 1 => Sum.inl (1, p.2)
    | 2 => Sum.inr p.2
  invFun s := match s with
    | Sum.inl (0, i) => (0, i)
    | Sum.inl (1, i) => (1, i)
    | Sum.inr i => (2, i)
  left_inv p := by
    rcases p with ⟨a, i⟩
    fin_cases a <;> rfl
  right_inv s := by
    rcases s with ⟨a, i⟩ | i
    · fin_cases a <;> rfl
    · rfl

private def fin3SumEquivMid (K : ℕ) : Fin 3 × Fin K ≃ (Fin 2 × Fin K) ⊕ Fin K where
  toFun p := match p.1 with
    | 0 => Sum.inl (0, p.2)
    | 1 => Sum.inr p.2
    | 2 => Sum.inl (1, p.2)
  invFun s := match s with
    | Sum.inl (0, i) => (0, i)
    | Sum.inl (1, i) => (2, i)
    | Sum.inr i => (1, i)
  left_inv p := by
    rcases p with ⟨a, i⟩
    fin_cases a <;> rfl
  right_inv s := by
    rcases s with ⟨a, i⟩ | i
    · fin_cases a <;> rfl
    · rfl

private lemma reindex_block3_last {K : ℕ} (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ)
    (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    Matrix.reindex (fin3SumEquivLast K) (fin3SumEquivLast K) (block3 M) =
      Matrix.fromBlocks
        (Matrix.of fun (p q : Fin 2 × Fin K) ↦ M ⟨p.1.1, by omega⟩ ⟨q.1.1, by omega⟩ p.2 q.2)
        0
        (Matrix.of fun (i : Fin K) (q : Fin 2 × Fin K) ↦ M 2 ⟨q.1.1, by omega⟩ i q.2)
        (M 2 2) := by
  ext s t
  rcases s with ⟨a, i⟩ | i <;> rcases t with ⟨b, j⟩ | j
  · fin_cases a <;> fin_cases b <;> simp [fin3SumEquivLast, Matrix.fromBlocks_apply₁₁]
  · fin_cases a <;> simp [fin3SumEquivLast, Matrix.fromBlocks_apply₁₂, h02, h12]
  · fin_cases b <;> simp [fin3SumEquivLast, Matrix.fromBlocks_apply₂₁]
  · simp [fin3SumEquivLast, Matrix.fromBlocks_apply₂₂]

private lemma reindex_block3_mid {K : ℕ} (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ)
    (h01 : M 0 1 = 0) (h21 : M 2 1 = 0) :
    Matrix.reindex (fin3SumEquivMid K) (fin3SumEquivMid K) (block3 M) =
      Matrix.fromBlocks
        (Matrix.of fun (p q : Fin 2 × Fin K) ↦
          M (if p.1 = 0 then 0 else 2) (if q.1 = 0 then 0 else 2) p.2 q.2)
        0
        (Matrix.of fun (i : Fin K) (q : Fin 2 × Fin K) ↦ M 1 (if q.1 = 0 then 0 else 2) i q.2)
        (M 1 1) := by
  ext s t
  rcases s with ⟨a, i⟩ | i <;> rcases t with ⟨b, j⟩ | j
  · fin_cases a <;> fin_cases b <;> simp [fin3SumEquivMid, Matrix.fromBlocks_apply₁₁]
  · fin_cases a <;> simp [fin3SumEquivMid, Matrix.fromBlocks_apply₁₂, h01, h21]
  · fin_cases b <;> simp [fin3SumEquivMid, Matrix.fromBlocks_apply₂₁]
  · simp [fin3SumEquivMid, Matrix.fromBlocks_apply₂₂]

/-- Characteristic-polynomial factorization of `block3 M` when column 2 has zero off-diagonal
blocks (`M 0 2 = 0` and `M 1 2 = 0`). -/
theorem charpoly_block3_eq_mul_of_colTwoZero {K : ℕ}
    (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    (block3 M).charpoly =
      (Matrix.of fun (p q : Fin 2 × Fin K) ↦
        M ⟨p.1.1, by omega⟩ ⟨q.1.1, by omega⟩ p.2 q.2).charpoly * (M 2 2).charpoly := by
  rw [← Matrix.charpoly_reindex (fin3SumEquivLast K) (block3 M),
    reindex_block3_last M h02 h12, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Zeroing the off-diagonal blocks in row 2 leaves `(block3 M).charpoly` invariant whenever
column 2 off-diagonal blocks vanish (`M 0 2 = 0` and `M 1 2 = 0`). -/
theorem charpoly_block3_eq_zeroRowTwo {K : ℕ}
    (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    (block3 M).charpoly =
      (block3 fun a b ↦ if a = 2 ∧ b ≠ 2 then 0 else M a b).charpoly := by
  have hM := charpoly_block3_eq_mul_of_colTwoZero M h02 h12
  let M' : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ :=
    fun a b ↦ if a = 2 ∧ b ≠ 2 then 0 else M a b
  have h02' : M' 0 2 = 0 := by simp [M', h02]
  have h12' : M' 1 2 = 0 := by simp [M', h12]
  have hM' := charpoly_block3_eq_mul_of_colTwoZero M' h02' h12'
  have hsub : (Matrix.of fun (p q : Fin 2 × Fin K) ↦
      M' ⟨p.1.1, by omega⟩ ⟨q.1.1, by omega⟩ p.2 q.2) =
      Matrix.of fun (p q : Fin 2 × Fin K) ↦
        M ⟨p.1.1, by omega⟩ ⟨q.1.1, by omega⟩ p.2 q.2 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have ha2 : (⟨a.1, by omega⟩ : Fin 3) ≠ 2 := by fin_cases a <;> decide
    simp [M', ha2]
  have h22 : M' 2 2 = M 2 2 := by simp [M']
  rw [hM, hM', hsub, h22]

/-- Spectrum invariance under zeroing row-2 off-diagonal blocks when column-2 off-diagonals
vanish. -/
theorem spectrum_block3_eq_zeroRowTwo {K : ℕ}
    (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    spectrum ℝ (block3 M) =
      spectrum ℝ (block3 fun a b ↦ if a = 2 ∧ b ≠ 2 then 0 else M a b) := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_block3_eq_zeroRowTwo M h02 h12]

/-- Characteristic-polynomial factorization of `block3 M` when column 1 has zero off-diagonal
blocks (`M 0 1 = 0` and `M 2 1 = 0`). -/
theorem charpoly_block3_eq_mul_of_colOneZero {K : ℕ}
    (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) (h01 : M 0 1 = 0) (h21 : M 2 1 = 0) :
    (block3 M).charpoly =
      (Matrix.of fun (p q : Fin 2 × Fin K) ↦
        M (if p.1 = 0 then 0 else 2) (if q.1 = 0 then 0 else 2) p.2 q.2).charpoly *
        (M 1 1).charpoly := by
  rw [← Matrix.charpoly_reindex (fin3SumEquivMid K) (block3 M),
    reindex_block3_mid M h01 h21, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Zeroing the off-diagonal blocks in row 1 leaves `(block3 M).charpoly` invariant whenever
column 1 off-diagonal blocks vanish (`M 0 1 = 0` and `M 2 1 = 0`). -/
theorem charpoly_block3_eq_zeroRowOne {K : ℕ}
    (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) (h01 : M 0 1 = 0) (h21 : M 2 1 = 0) :
    (block3 M).charpoly =
      (block3 fun a b ↦ if a = 1 ∧ b ≠ 1 then 0 else M a b).charpoly := by
  have hM := charpoly_block3_eq_mul_of_colOneZero M h01 h21
  let M' : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ :=
    fun a b ↦ if a = 1 ∧ b ≠ 1 then 0 else M a b
  have h01' : M' 0 1 = 0 := by simp [M', h01]
  have h21' : M' 2 1 = 0 := by simp [M', h21]
  have hM' := charpoly_block3_eq_mul_of_colOneZero M' h01' h21'
  have hsub : (Matrix.of fun (p q : Fin 2 × Fin K) ↦
      M' (if p.1 = 0 then 0 else 2) (if q.1 = 0 then 0 else 2) p.2 q.2) =
      Matrix.of fun (p q : Fin 2 × Fin K) ↦
        M (if p.1 = 0 then 0 else 2) (if q.1 = 0 then 0 else 2) p.2 q.2 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have ha1 : (if a = 0 then (0 : Fin 3) else 2) ≠ 1 := by fin_cases a <;> decide
    simp [M', ha1]
  have h11 : M' 1 1 = M 1 1 := by simp [M']
  rw [hM, hM', hsub, h11]

/-- Spectrum invariance under zeroing row-1 off-diagonal blocks when column-1 off-diagonals
vanish. -/
theorem spectrum_block3_eq_zeroRowOne {K : ℕ}
    (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) (h01 : M 0 1 = 0) (h21 : M 2 1 = 0) :
    spectrum ℝ (block3 M) =
      spectrum ℝ (block3 fun a b ↦ if a = 1 ∧ b ≠ 1 then 0 else M a b) := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_block3_eq_zeroRowOne M h01 h21]

end BlockThree

noncomputable section SpectralBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isSymm_spectral_factors {J : Matrix n n ℝ} (hJ : J.IsSymm) :
    let hJh : J.IsHermitian := hJ
    let U : Matrix n n ℝ := hJh.eigenvectorUnitary
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ IsUnit U.det ∧ U⁻¹ = Uᵀ ∧
      U⁻¹ * J * U = Matrix.diagonal hJh.eigenvalues ∧
      J = U * Matrix.diagonal hJh.eigenvalues * Uᵀ := by
  intro hJh U
  have hU_mul : Uᵀ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hJh.eigenvectorUnitary
  have hU_mul' : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hJh.eigenvectorUnitary
  have hU_det : IsUnit U.det := isUnit_iff_exists_inv.mpr ⟨U.det, by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det hU_mul⟩
  have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hU_mul
  have hJ_spec : J = U * Matrix.diagonal hJh.eigenvalues * Uᵀ := by
    have h := hJh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.id_comp, RCLike.ofReal_real_eq_id] using h
  have hdiag : U⁻¹ * J * U = Matrix.diagonal hJh.eigenvalues := by
    calc U⁻¹ * J * U = Uᵀ * (U * Matrix.diagonal hJh.eigenvalues * Uᵀ) * U := by
          conv_lhs => rw [hU_inv, hJ_spec]
      _ = (Uᵀ * U) * Matrix.diagonal hJh.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hJh.eigenvalues := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hU_mul, hU_mul', hU_det, hU_inv, hdiag, hJ_spec⟩

/-- Every real symmetric matrix is real-diagonalizable via its orthogonal eigenvector basis. -/
theorem isRealDiagonalizable_of_isSymm {J : Matrix n n ℝ} (hJ : J.IsSymm) :
    J.IsRealDiagonalizable := by
  have hJh : J.IsHermitian := hJ
  obtain ⟨_, _, hU_det, _, hdiag, _⟩ := isSymm_spectral_factors hJ
  exact ⟨hJh.eigenvectorUnitary, hJh.eigenvalues, hU_det, hdiag⟩

/-- If $A$ is similar to a real symmetric matrix ($P^{-1} A P = J$ with $J^{\mathsf{T}} = J$), then
$A$ is real-diagonalizable. -/
theorem isRealDiagonalizable_of_conj_isSymm {A P J : Matrix n n ℝ} (hP : IsUnit P.det)
    (hconj : P⁻¹ * A * P = J) (hJ : J.IsSymm) :
    A.IsRealDiagonalizable := by
  obtain ⟨U, d, hU, hUdiag⟩ := isRealDiagonalizable_of_isSymm hJ
  have hPU : IsUnit (P * U).det := by rw [Matrix.det_mul]; exact hP.mul hU
  refine ⟨P * U, d, hPU, (Matrix.inv_mul_mul_eq_diagonal_iff hPU).mpr ?_⟩
  have hAP : A * P = P * J := by
    calc A * P = (P * P⁻¹) * (A * P) := by rw [Matrix.mul_nonsing_inv P hP, Matrix.one_mul]
      _ = P * (P⁻¹ * A * P) := by simp only [Matrix.mul_assoc]
      _ = P * J := by rw [hconj]
  have hJU : J * U = U * Matrix.diagonal d := (Matrix.inv_mul_mul_eq_diagonal_iff hU).mp hUdiag
  calc A * (P * U) = (A * P) * U := (Matrix.mul_assoc A P U).symm
    _ = (P * J) * U := by rw [hAP]
    _ = P * (J * U) := Matrix.mul_assoc P J U
    _ = P * (U * Matrix.diagonal d) := by rw [hJU]
    _ = (P * U) * Matrix.diagonal d := (Matrix.mul_assoc P U _).symm

/-- Similar real matrices have identical characteristic polynomials. -/
theorem charpoly_eq_of_conj_eq {A P J : Matrix n n ℝ} (hP : IsUnit P.det)
    (hconj : P⁻¹ * A * P = J) : A.charpoly = J.charpoly := by
  rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP,
    Matrix.one_mul]

/-- Similar real matrices have identical real spectra. -/
theorem spectrum_eq_of_conj_eq {A P J : Matrix n n ℝ} (hP : IsUnit P.det)
    (hconj : P⁻¹ * A * P = J) : spectrum ℝ A = spectrum ℝ J := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_eq_of_conj_eq hP hconj]

/-- Every real matrix $A$ on a finite index set has finite real spectrum. -/
theorem spectrum_finite (A : Matrix n n ℝ) : (spectrum ℝ A).Finite := by
  have hsub : spectrum ℝ A ⊆ (A.charpoly.roots.toFinset : Set ℝ) := by
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hμ
  exact (A.charpoly.roots.toFinset : Finset ℝ).finite_toSet.subset hsub

/-- Real spectrum of a real-diagonalizable matrix equals the range of its diagonal entries. -/
theorem spectrum_eq_range_of_diag {A V : Matrix n n ℝ} {d : n → ℝ} (hV : IsUnit V.det)
    (hdiag : V⁻¹ * A * V = Matrix.diagonal d) :
    spectrum ℝ A = Set.range d := by
  rw [spectrum_eq_of_conj_eq hV hdiag]
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_diagonal, Polynomial.IsRoot,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Set.mem_range]
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero, eq_comm]

/-- On a nonempty index set, every real-diagonalizable matrix has nonempty real spectrum. -/
theorem spectrum_nonempty_of_isRealDiagonalizable [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsRealDiagonalizable) : (spectrum ℝ A).Nonempty := by
  obtain ⟨V, d, hV, hdiag⟩ := hA
  rw [spectrum_eq_range_of_diag hV hdiag]
  exact Set.range_nonempty d

/-- Smallest real eigenvalue $\lambda_1(A) = \inf \sigma_{\mathbb{R}}(A)$. -/
def minRealEigenvalue (A : Matrix n n ℝ) : ℝ :=
  sInf (spectrum ℝ A)

/-- Unfolded definition of `minRealEigenvalue`. -/
theorem minRealEigenvalue_def (A : Matrix n n ℝ) :
    minRealEigenvalue A = sInf (spectrum ℝ A) := rfl

/-- Largest real eigenvalue $\lambda_{\max}(A) = \sup \sigma_{\mathbb{R}}(A)$. -/
def maxRealEigenvalue (A : Matrix n n ℝ) : ℝ :=
  sSup (spectrum ℝ A)

/-- Unfolded definition of `maxRealEigenvalue`. -/
theorem maxRealEigenvalue_def (A : Matrix n n ℝ) :
    maxRealEigenvalue A = sSup (spectrum ℝ A) := rfl

/-- Invariance of `minRealEigenvalue` and `maxRealEigenvalue` under spectral equality. -/
theorem minRealEigenvalue_congr_spectrum {A B : Matrix n n ℝ}
    (hspec : spectrum ℝ A = spectrum ℝ B) :
    minRealEigenvalue A = minRealEigenvalue B := by
  rw [minRealEigenvalue_def, minRealEigenvalue_def, hspec]

/-- Invariance of `maxRealEigenvalue` under spectral equality. -/
theorem maxRealEigenvalue_congr_spectrum {A B : Matrix n n ℝ}
    (hspec : spectrum ℝ A = spectrum ℝ B) :
    maxRealEigenvalue A = maxRealEigenvalue B := by
  rw [maxRealEigenvalue_def, maxRealEigenvalue_def, hspec]

/-- Ordering $\lambda_1(A) \le \lambda_{\max}(A)$ whenever $\sigma_{\mathbb{R}}(A)$ is nonempty. -/
theorem minRealEigenvalue_le_maxRealEigenvalue_of_nonempty {A : Matrix n n ℝ}
    (hne : (spectrum ℝ A).Nonempty) :
    minRealEigenvalue A ≤ maxRealEigenvalue A := by
  obtain ⟨μ, hμ⟩ := hne
  exact (csInf_le (spectrum_finite A).bddBelow hμ).trans
    (le_csSup (spectrum_finite A).bddAbove hμ)

/-- Exact evaluation of `minRealEigenvalue` when $V^{-1} A V = \mathrm{diag}(d)$ on a finite index
set. -/
theorem minRealEigenvalue_eq_iInf_of_diag {A V : Matrix n n ℝ} {d : n → ℝ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = Matrix.diagonal d) :
    minRealEigenvalue A = ⨅ i, d i := by
  rw [minRealEigenvalue_def, spectrum_eq_range_of_diag hV hdiag]
  rfl

/-- Exact evaluation of `maxRealEigenvalue` when $V^{-1} A V = \mathrm{diag}(d)$ on a finite index
set. -/
theorem maxRealEigenvalue_eq_iSup_of_diag {A V : Matrix n n ℝ} {d : n → ℝ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = Matrix.diagonal d) :
    maxRealEigenvalue A = ⨆ i, d i := by
  rw [maxRealEigenvalue_def, spectrum_eq_range_of_diag hV hdiag]
  rfl

/-- Zeroing row-2 off-diagonal blocks preserves `minRealEigenvalue` and `maxRealEigenvalue`
when column-2 off-diagonals vanish. -/
theorem minRealEigenvalue_block3_eq_zeroRowTwo {K : ℕ}
    (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    minRealEigenvalue (block3 M) =
      minRealEigenvalue (block3 fun a b ↦ if a = 2 ∧ b ≠ 2 then 0 else M a b) :=
  minRealEigenvalue_congr_spectrum (spectrum_block3_eq_zeroRowTwo M h02 h12)

/-- Zeroing row-2 off-diagonal blocks preserves `maxRealEigenvalue` when column-2 off-diagonals
vanish. -/
theorem maxRealEigenvalue_block3_eq_zeroRowTwo {K : ℕ}
    (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    maxRealEigenvalue (block3 M) =
      maxRealEigenvalue (block3 fun a b ↦ if a = 2 ∧ b ≠ 2 then 0 else M a b) :=
  maxRealEigenvalue_congr_spectrum (spectrum_block3_eq_zeroRowTwo M h02 h12)

/-- Zeroing row-1 off-diagonal blocks preserves `minRealEigenvalue` when column-1 off-diagonals
vanish. -/
theorem minRealEigenvalue_block3_eq_zeroRowOne {K : ℕ}
    (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) (h01 : M 0 1 = 0) (h21 : M 2 1 = 0) :
    minRealEigenvalue (block3 M) =
      minRealEigenvalue (block3 fun a b ↦ if a = 1 ∧ b ≠ 1 then 0 else M a b) :=
  minRealEigenvalue_congr_spectrum (spectrum_block3_eq_zeroRowOne M h01 h21)

/-- Zeroing row-1 off-diagonal blocks preserves `maxRealEigenvalue` when column-1 off-diagonals
vanish. -/
theorem maxRealEigenvalue_block3_eq_zeroRowOne {K : ℕ}
    (M : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ) (h01 : M 0 1 = 0) (h21 : M 2 1 = 0) :
    maxRealEigenvalue (block3 M) =
      maxRealEigenvalue (block3 fun a b ↦ if a = 1 ∧ b ≠ 1 then 0 else M a b) :=
  maxRealEigenvalue_congr_spectrum (spectrum_block3_eq_zeroRowOne M h01 h21)

/-- Rayleigh-quotient spectral enclosure for real symmetric matrices on a finite index type:
$\lambda_1(J) \|v\|_2^2 \le v^{\mathsf{T}} J v \le \lambda_{\max}(J) \|v\|_2^2$. -/
theorem rayleigh_bounds_of_isSymm {J : Matrix n n ℝ} (hJ : J.IsSymm) (v : n → ℝ) :
    minRealEigenvalue J * dotProduct v v ≤ dotProduct v (J *ᵥ v) ∧
      dotProduct v (J *ᵥ v) ≤ maxRealEigenvalue J * dotProduct v v := by
  have hJh : J.IsHermitian := hJ
  let U : Matrix n n ℝ := hJh.eigenvectorUnitary
  obtain ⟨_, hU_mul', hU_det, _, hdiag, hJ_eq⟩ := isSymm_spectral_factors hJ
  let w : n → ℝ := Uᵀ *ᵥ v
  have hvv : dotProduct v v = ∑ i, w i ^ 2 := by
    calc dotProduct v v = dotProduct v (1 *ᵥ v) := by rw [Matrix.one_mulVec]
      _ = dotProduct v ((U * Uᵀ) *ᵥ v) := by rw [hU_mul']
      _ = dotProduct v (U *ᵥ (Uᵀ *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct (v ᵥ* U) (Uᵀ *ᵥ v) := by rw [Matrix.dotProduct_mulVec]
      _ = dotProduct (Uᵀ *ᵥ v) (Uᵀ *ᵥ v) := by
          rw [← Matrix.transpose_transpose U, Matrix.vecMul_transpose, Matrix.transpose_transpose]
      _ = ∑ i, w i ^ 2 := by simp only [w, dotProduct, sq]
  have hvJv : dotProduct v (J *ᵥ v) = ∑ i, hJh.eigenvalues i * w i ^ 2 := by
    have hquad : dotProduct v (J *ᵥ v) = dotProduct w (Matrix.diagonal hJh.eigenvalues *ᵥ w) := by
      calc dotProduct v (J *ᵥ v)
          = dotProduct v ((U * Matrix.diagonal hJh.eigenvalues * Uᵀ) *ᵥ v) := by
            nth_rw 1 [hJ_eq]
        _ = dotProduct v (U *ᵥ ((Matrix.diagonal hJh.eigenvalues * Uᵀ) *ᵥ v)) := by
            rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = dotProduct (v ᵥ* U) ((Matrix.diagonal hJh.eigenvalues * Uᵀ) *ᵥ v) := by
            rw [Matrix.dotProduct_mulVec]
        _ = dotProduct w (Matrix.diagonal hJh.eigenvalues *ᵥ w) := by
            rw [← Matrix.transpose_transpose U, Matrix.vecMul_transpose, Matrix.transpose_transpose,
              ← Matrix.mulVec_mulVec]
    rw [hquad]
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmin_eq : minRealEigenvalue J = ⨅ i, hJh.eigenvalues i :=
    minRealEigenvalue_eq_iInf_of_diag hU_det hdiag
  have hmax_eq : maxRealEigenvalue J = ⨆ i, hJh.eigenvalues i :=
    maxRealEigenvalue_eq_iSup_of_diag hU_det hdiag
  have hbddB : BddBelow (Set.range hJh.eigenvalues) := (Set.finite_range _).bddBelow
  have hbddA : BddAbove (Set.range hJh.eigenvalues) := (Set.finite_range _).bddAbove
  rw [hvv, hvJv, hmin_eq, hmax_eq, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (ciInf_le hbddB i) (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (le_ciSup hbddA i) (sq_nonneg _)⟩

/-- Strict spectral gap $\lambda_1(A) < \lambda_{3K}(A)$ for any $3K \times 3K$ matrix $A$
similar to a symmetric block matrix $\frac{1}{2} J$ whose corner diagonal blocks satisfy
$J_{00} - J_{22} = 4 E$ with $E > 0$ (`E.PosDef`) and $K > 0$. -/
theorem minRealEigenvalue_lt_maxRealEigenvalue_of_block3_gap {K : ℕ} [NeZero K]
    {A P : Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ}
    {J : Fin 3 → Fin 3 → Matrix (Fin K) (Fin K) ℝ} {E : Matrix (Fin K) (Fin K) ℝ}
    (hP : IsUnit P.det) (hconj : P⁻¹ * A * P = (1 / 2 : ℝ) • block3 J)
    (hJsym : (block3 J).IsSymm) (hgap : J 0 0 - J 2 2 = (4 : ℝ) • E) (hE : E.PosDef) :
    minRealEigenvalue A < maxRealEigenvalue A := by
  let S : Matrix (Fin 3 × Fin K) (Fin 3 × Fin K) ℝ := (1 / 2 : ℝ) • block3 J
  have hSsym : S.IsSymm := hJsym.smul (1 / 2 : ℝ)
  have hmin_eq : minRealEigenvalue A = minRealEigenvalue S :=
    minRealEigenvalue_congr_spectrum (spectrum_eq_of_conj_eq hP hconj)
  have hmax_eq : maxRealEigenvalue A = maxRealEigenvalue S :=
    maxRealEigenvalue_congr_spectrum (spectrum_eq_of_conj_eq hP hconj)
  rw [hmin_eq, hmax_eq]
  let u : Fin K → ℝ := Pi.single 0 1
  have hu_ne : u ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    simp [u] at this
  let v1 : Fin 3 × Fin K → ℝ := fun (a, i) ↦ if a = 0 then u i else 0
  let v3 : Fin 3 × Fin K → ℝ := fun (a, i) ↦ if a = 2 then u i else 0
  have hu_sq : ∑ i : Fin K, u i * u i = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [u]
    · intro k _ hk; simp [u, Pi.single_eq_of_ne hk]
    · intro hmem; exact absurd (Finset.mem_univ (0 : Fin K)) hmem
  have hv_norm : dotProduct v1 v1 = 1 ∧ dotProduct v3 v3 = 1 := by
    constructor
    · simp only [dotProduct, Fintype.sum_prod_type, v1, Fin.sum_univ_three]
      simp [hu_sq]
    · simp only [dotProduct, Fintype.sum_prod_type, v3, Fin.sum_univ_three]
      simp [hu_sq]
  have hq1 : dotProduct v1 (S *ᵥ v1) = (1 / 2 : ℝ) * dotProduct u (J 0 0 *ᵥ u) := by
    simp only [S, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, block3_apply, v1,
      Fin.sum_univ_three]
    simp [Finset.mul_sum]
  have hq3 : dotProduct v3 (S *ᵥ v3) = (1 / 2 : ℝ) * dotProduct u (J 2 2 *ᵥ u) := by
    simp only [S, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, block3_apply, v3,
      Fin.sum_univ_three]
    simp [Finset.mul_sum]
  have hb1 := (rayleigh_bounds_of_isSymm hSsym v1).2
  have hb3 := (rayleigh_bounds_of_isSymm hSsym v3).1
  rw [hv_norm.1, mul_one] at hb1
  rw [hv_norm.2, mul_one] at hb3
  have hdiff : dotProduct v1 (S *ᵥ v1) - dotProduct v3 (S *ᵥ v3) =
      2 * dotProduct u (E *ᵥ u) := by
    rw [hq1, hq3, ← mul_sub, ← dotProduct_sub, ← Matrix.sub_mulVec, hgap, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    ring
  have hEpos : 0 < dotProduct u (E *ᵥ u) := by
    simpa only [star_trivial] using hE.dotProduct_mulVec_pos hu_ne
  linarith

end SpectralBounds

end Papers.arxiv_2104_11268
