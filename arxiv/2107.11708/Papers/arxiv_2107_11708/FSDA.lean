module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Yu, Ning Dong, "Large-Scale Algebraic
   Riccati Equations with High-Rank Nonlinear Terms and Constant Terms", arXiv:2107.11708v1,
   https://arxiv.org/abs/2107.11708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2107_11708.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Tactic.Abel

/-!
# Factorized Structure-Preserving Doubling Algorithm (FSDA) for High-Rank DARE

Formalization of the banded-plus-low-rank FSDA iteration (`k = 1` and general `k ≥ 2`) and the
underlying symmetric `(2 × 2)`-block Sherman–Morrison–Woodbury capacitance identities inside
`namespace Papers.arxiv_2107_11708`.

## Main declarations

* `finFromCols`, `finFromRows`, `finFromBlocks`: `Fin`-indexed block matrix constructors and their
  multiplication, transpose, and symmetry laws.
* `fsdaThetaH`, `fsdaThetaG`, `fsdaThetaHG`, `fsdaThetaA`, `fsdaTheta1A`, `fsdaTheta2A`,
  `fsdaTheta1AH`, `fsdaTheta1AG`, `fsdaTheta2AH`, `fsdaTheta2AG`: low-rank Gram blocks.
* `fsdaB1`, `fsdaThetaBlk`, `fsdaKBlk`, `fsdaKGH`, `fsdaKGHG`, `fsdaKHGH`: capacitance kernels,
  invertibility equivalence `fsda_isUnit_one_add_mul_iff`, symmetry theorems `fsdaKGHG_isSymm` and
  `fsdaKHGH_isSymm`, and exact inverse identities `fsda_inv_one_add_mul`,
  `fsda_inv_one_add_mul_mul`, `fsda_inv_one_add_mul_comm_mul`.
* `fsdaK1L1A`, `fsdaK1L2A`, `fsdaK1LG`, `fsdaK1LH`, `fsdaK1KA`, `fsdaK1KG`, `fsdaK1KH`,
  `fsdaStepOne`: first FSDA step (`k = 1`) and reconstruction `fsdaStepOne_toA`, `fsdaStepOne_toG`,
  `fsdaStepOne_toH`, `fsdaStepOne_isSymmFactors`.
* `fsdaStepL1A`, `fsdaStepL2A`, `fsdaStepLG`, `fsdaStepLH`, `fsdaStepKA`, `fsdaStepKG`,
  `fsdaStepKH`, `fsdaStep`, `fsdaDims`, `fsdaStateSeq`: general `k ≥ 2` FSDA step and sequence,
  reconstruction theorems `fsdaStep_toA`, `fsdaStep_toG`, `fsdaStep_toH`,
  `fsdaStep_isSymmFactors`, and `fsdaStateSeq_eq_sdaSeq_of_posSemidef`.
* `finFourWitness_fsdaStepOne`, `finFourWitness_fsdaStepTwo`, `finFourWitness_fsdaStateSeq`:
  non-degenerate `Fin 4` witness instantiations.

## Source correspondence

Corresponds to `HrGH.tex` (`arXiv:2107.11708`), Section 2.1:
* Eq. (7)–(11) (lines 194–253): `fsdaK1L1A`, `fsdaK1L2A`, `fsdaK1LG`,
  `fsdaK1LH`, `fsdaK1KA`, `fsdaK1KG`, `fsdaK1KH`, `fsdaStepOne`.
* Eq. (12)–(16) (lines 256–345): `fsdaStepLG`, `fsdaStepL1A`, `fsdaStepLH`,
  `fsdaStepL2A`.
* Lines 347–377: `fsdaThetaH`–`fsdaTheta2AG`.
* Eq. (17)–(22) (lines 379–499): `fsdaKGH`, `fsdaKGHG`, `fsdaKHGH`,
  `fsdaKAGHG`–`fsdaKAGHA`, `fsdaStepKG`, `fsdaStepKH`, `fsdaStepKA`, `fsdaStep`.

## Formalization Notes

None in Section 2.1.
-/

open scoped Matrix

@[expose] public section

namespace Papers.arxiv_2107_11708

/-! ### 1. Fin-Indexed Block Matrix Constructors and Algebraic Laws -/

section FinBlockMatrices

/-- Horizontal block concatenation into `Matrix (Fin r) (Fin (c₁ + c₂)) ℝ`. -/
def finFromCols {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) : Matrix (Fin r) (Fin (c₁ + c₂)) ℝ :=
  Matrix.reindex (Equiv.refl (Fin r)) finSumFinEquiv (Matrix.fromCols A B)
/-- Definitional unfolding of `finFromCols`. -/
theorem finFromCols_def {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) : finFromCols A B =
    Matrix.reindex (Equiv.refl (Fin r)) finSumFinEquiv (Matrix.fromCols A B) := rfl

/-- Vertical block concatenation into `Matrix (Fin (r₁ + r₂)) (Fin c) ℝ`. -/
def finFromRows {r₁ r₂ c : ℕ} (A : Matrix (Fin r₁) (Fin c) ℝ)
    (B : Matrix (Fin r₂) (Fin c) ℝ) : Matrix (Fin (r₁ + r₂)) (Fin c) ℝ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl (Fin c)) (Matrix.fromRows A B)
/-- Definitional unfolding of `finFromRows`. -/
theorem finFromRows_def {r₁ r₂ c : ℕ} (A : Matrix (Fin r₁) (Fin c) ℝ)
    (B : Matrix (Fin r₂) (Fin c) ℝ) : finFromRows A B =
    Matrix.reindex finSumFinEquiv (Equiv.refl (Fin c)) (Matrix.fromRows A B) := rfl

/-- `2 × 2` block concatenation into `Matrix (Fin (r₁ + r₂)) (Fin (c₁ + c₂)) ℝ`. -/
def finFromBlocks {r₁ r₂ c₁ c₂ : ℕ} (A : Matrix (Fin r₁) (Fin c₁) ℝ)
    (B : Matrix (Fin r₁) (Fin c₂) ℝ) (C : Matrix (Fin r₂) (Fin c₁) ℝ)
    (D : Matrix (Fin r₂) (Fin c₂) ℝ) : Matrix (Fin (r₁ + r₂)) (Fin (c₁ + c₂)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)
/-- Definitional unfolding of `finFromBlocks`. -/
theorem finFromBlocks_def {r₁ r₂ c₁ c₂ : ℕ} (A : Matrix (Fin r₁) (Fin c₁) ℝ)
    (B : Matrix (Fin r₁) (Fin c₂) ℝ) (C : Matrix (Fin r₂) (Fin c₁) ℝ)
    (D : Matrix (Fin r₂) (Fin c₂) ℝ) : finFromBlocks A B C D =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D) := rfl
private theorem reindex_mul_reindex {m n p m' n' p' : Type*} [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (e₃ : p ≃ p') (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  simpa only [Matrix.reindex_apply] using Matrix.submatrix_mul_equiv A B e₁.symm e₂.symm e₃.symm
private theorem reindex_add {m n m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (A B : Matrix m n ℝ) :
    Matrix.reindex e₁ e₂ A + Matrix.reindex e₁ e₂ B = Matrix.reindex e₁ e₂ (A + B) := rfl
private theorem reindex_neg {m n m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (A : Matrix m n ℝ) : -Matrix.reindex e₁ e₂ A = Matrix.reindex e₁ e₂ (-A) := rfl
private theorem reindex_zero {m n m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n') :
    Matrix.reindex e₁ e₂ (0 : Matrix m n ℝ) = 0 := by ext i j; simp
private theorem reindex_one {m m' : Type*} [DecidableEq m] [DecidableEq m'] (e : m ≃ m') :
    Matrix.reindex e e (1 : Matrix m m ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply, e.symm.apply_eq_iff_eq]

@[simp] theorem finFromCols_transpose {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) : (finFromCols A B)ᵀ = finFromRows Aᵀ Bᵀ := by
  rw [finFromCols_def, finFromRows_def, Matrix.transpose_reindex, Matrix.transpose_fromCols]
@[simp] theorem finFromRows_transpose {r₁ r₂ c : ℕ} (A : Matrix (Fin r₁) (Fin c) ℝ)
    (B : Matrix (Fin r₂) (Fin c) ℝ) : (finFromRows A B)ᵀ = finFromCols Aᵀ Bᵀ := by
  rw [finFromRows_def, finFromCols_def, Matrix.transpose_reindex, Matrix.transpose_fromRows]
@[simp] theorem finFromBlocks_transpose {r₁ r₂ c₁ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) ℝ) (B : Matrix (Fin r₁) (Fin c₂) ℝ)
    (C : Matrix (Fin r₂) (Fin c₁) ℝ) (D : Matrix (Fin r₂) (Fin c₂) ℝ) :
    (finFromBlocks A B C D)ᵀ = finFromBlocks Aᵀ Cᵀ Bᵀ Dᵀ := by
  rw [finFromBlocks_def, finFromBlocks_def, Matrix.transpose_reindex, Matrix.fromBlocks_transpose]
@[simp] theorem finFromCols_zero {r c₁ c₂ : ℕ} :
    finFromCols (0 : Matrix (Fin r) (Fin c₁) ℝ) (0 : Matrix (Fin r) (Fin c₂) ℝ) = 0 := by
  rw [finFromCols_def, Matrix.fromCols_zero, reindex_zero]
@[simp] theorem finFromRows_zero {r₁ r₂ c : ℕ} :
    finFromRows (0 : Matrix (Fin r₁) (Fin c) ℝ) (0 : Matrix (Fin r₂) (Fin c) ℝ) = 0 := by
  rw [finFromRows_def, Matrix.fromRows_zero, reindex_zero]
@[simp] theorem finFromBlocks_zero {r₁ r₂ c₁ c₂ : ℕ} :
    finFromBlocks (0 : Matrix (Fin r₁) (Fin c₁) ℝ) 0 0 (0 : Matrix (Fin r₂) (Fin c₂) ℝ) = 0 := by
  rw [finFromBlocks_def, Matrix.fromBlocks_zero, reindex_zero]
@[simp] theorem finFromBlocks_one {r₁ r₂ : ℕ} :
    finFromBlocks (1 : Matrix (Fin r₁) (Fin r₁) ℝ) 0 0 (1 : Matrix (Fin r₂) (Fin r₂) ℝ) = 1 := by
  rw [finFromBlocks_def, Matrix.fromBlocks_one, reindex_one]
@[simp] theorem finFromBlocks_neg {r₁ r₂ c₁ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) ℝ) (B : Matrix (Fin r₁) (Fin c₂) ℝ)
    (C : Matrix (Fin r₂) (Fin c₁) ℝ) (D : Matrix (Fin r₂) (Fin c₂) ℝ) :
    -finFromBlocks A B C D = finFromBlocks (-A) (-B) (-C) (-D) := by
  rw [finFromBlocks_def, finFromBlocks_def, reindex_neg, Matrix.fromBlocks_neg]
@[simp] theorem finFromCols_neg {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) : -finFromCols A B = finFromCols (-A) (-B) := by
  rw [finFromCols_def, finFromCols_def, reindex_neg, Matrix.fromCols_neg]
@[simp] theorem finFromRows_neg {r₁ r₂ c : ℕ} (A : Matrix (Fin r₁) (Fin c) ℝ)
    (B : Matrix (Fin r₂) (Fin c) ℝ) : -finFromRows A B = finFromRows (-A) (-B) := by
  rw [finFromRows_def, finFromRows_def, reindex_neg, Matrix.fromRows_neg]

/-- Blockwise addition of `finFromBlocks` matrices. -/
theorem finFromBlocks_add {r₁ r₂ c₁ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) ℝ) (B : Matrix (Fin r₁) (Fin c₂) ℝ)
    (C : Matrix (Fin r₂) (Fin c₁) ℝ) (D : Matrix (Fin r₂) (Fin c₂) ℝ)
    (A' : Matrix (Fin r₁) (Fin c₁) ℝ) (B' : Matrix (Fin r₁) (Fin c₂) ℝ)
    (C' : Matrix (Fin r₂) (Fin c₁) ℝ) (D' : Matrix (Fin r₂) (Fin c₂) ℝ) :
    finFromBlocks A B C D + finFromBlocks A' B' C' D' =
      finFromBlocks (A + A') (B + B') (C + C') (D + D') := by
  rw [finFromBlocks_def, finFromBlocks_def, finFromBlocks_def, reindex_add, Matrix.fromBlocks_add]

/-- Blockwise addition of `finFromCols` matrices. -/
theorem finFromCols_add {r c₁ c₂ : ℕ}
    (A : Matrix (Fin r) (Fin c₁) ℝ) (B : Matrix (Fin r) (Fin c₂) ℝ)
    (A' : Matrix (Fin r) (Fin c₁) ℝ) (B' : Matrix (Fin r) (Fin c₂) ℝ) :
    finFromCols A B + finFromCols A' B' = finFromCols (A + A') (B + B') := by
  rw [finFromCols_def, finFromCols_def, finFromCols_def, reindex_add]
  congr 1; ext i (j | j) <;> rfl

/-- Blockwise addition of `finFromRows` matrices. -/
theorem finFromRows_add {r₁ r₂ c : ℕ} (A : Matrix (Fin r₁) (Fin c) ℝ)
    (B : Matrix (Fin r₂) (Fin c) ℝ) (A' : Matrix (Fin r₁) (Fin c) ℝ)
    (B' : Matrix (Fin r₂) (Fin c) ℝ) :
    finFromRows A B + finFromRows A' B' = finFromRows (A + A') (B + B') := by
  rw [finFromRows_def, finFromRows_def, finFromRows_def, reindex_add]
  congr 1; ext (i | i) j <;> rfl

/-- Blockwise subtraction of `finFromBlocks` matrices. -/
theorem finFromBlocks_sub {r₁ r₂ c₁ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) ℝ) (B : Matrix (Fin r₁) (Fin c₂) ℝ)
    (C : Matrix (Fin r₂) (Fin c₁) ℝ) (D : Matrix (Fin r₂) (Fin c₂) ℝ)
    (A' : Matrix (Fin r₁) (Fin c₁) ℝ) (B' : Matrix (Fin r₁) (Fin c₂) ℝ)
    (C' : Matrix (Fin r₂) (Fin c₁) ℝ) (D' : Matrix (Fin r₂) (Fin c₂) ℝ) :
    finFromBlocks A B C D - finFromBlocks A' B' C' D' =
      finFromBlocks (A - A') (B - B') (C - C') (D - D') := by
  rw [sub_eq_add_neg, finFromBlocks_neg, finFromBlocks_add]; rfl

/-- Blockwise subtraction of `finFromCols` matrices. -/
theorem finFromCols_sub {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) (A' : Matrix (Fin r) (Fin c₁) ℝ)
    (B' : Matrix (Fin r) (Fin c₂) ℝ) :
    finFromCols A B - finFromCols A' B' = finFromCols (A - A') (B - B') := by
  rw [sub_eq_add_neg, finFromCols_neg, finFromCols_add]; rfl

/-- Blockwise subtraction of `finFromRows` matrices. -/
theorem finFromRows_sub {r₁ r₂ c : ℕ} (A : Matrix (Fin r₁) (Fin c) ℝ)
    (B : Matrix (Fin r₂) (Fin c) ℝ) (A' : Matrix (Fin r₁) (Fin c) ℝ)
    (B' : Matrix (Fin r₂) (Fin c) ℝ) :
    finFromRows A B - finFromRows A' B' = finFromRows (A - A') (B - B') := by
  rw [sub_eq_add_neg, finFromRows_neg, finFromRows_add]; rfl

@[simp] theorem mul_finFromCols {r s c₁ c₂ : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    (A : Matrix (Fin s) (Fin c₁) ℝ) (B : Matrix (Fin s) (Fin c₂) ℝ) :
    M * finFromCols A B = finFromCols (M * A) (M * B) := by
  rw [finFromCols_def, finFromCols_def, ← Matrix.mul_fromCols,
    ← reindex_mul_reindex (Equiv.refl (Fin r)) (Equiv.refl (Fin s)) finSumFinEquiv M,
    Matrix.reindex_refl_refl]

@[simp] theorem finFromRows_mul {r₁ r₂ s c : ℕ} (A : Matrix (Fin r₁) (Fin s) ℝ)
    (B : Matrix (Fin r₂) (Fin s) ℝ) (M : Matrix (Fin s) (Fin c) ℝ) :
    finFromRows A B * M = finFromRows (A * M) (B * M) := by
  rw [finFromRows_def, finFromRows_def, ← Matrix.fromRows_mul,
    ← reindex_mul_reindex finSumFinEquiv (Equiv.refl (Fin s)) (Equiv.refl (Fin c)) _ M,
    Matrix.reindex_refl_refl]

@[simp] theorem finFromCols_mul_finFromRows {r c₁ c₂ s : ℕ}
    (A : Matrix (Fin r) (Fin c₁) ℝ) (B : Matrix (Fin r) (Fin c₂) ℝ)
    (C : Matrix (Fin c₁) (Fin s) ℝ) (D : Matrix (Fin c₂) (Fin s) ℝ) :
    finFromCols A B * finFromRows C D = A * C + B * D := by
  rw [finFromCols_def, finFromRows_def, reindex_mul_reindex, Matrix.fromCols_mul_fromRows,
    Matrix.reindex_refl_refl]

/-- Outer product of `finFromRows` and `finFromCols` as a `2 × 2` block matrix. -/
theorem finFromRows_mul_finFromCols {r₁ r₂ s c₁ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin s) ℝ) (B : Matrix (Fin r₂) (Fin s) ℝ)
    (C : Matrix (Fin s) (Fin c₁) ℝ) (D : Matrix (Fin s) (Fin c₂) ℝ) :
    finFromRows A B * finFromCols C D = finFromBlocks (A * C) (A * D) (B * C) (B * D) := by
  rw [finFromRows_def, finFromCols_def, finFromBlocks_def, reindex_mul_reindex,
    Matrix.fromRows_mul_fromCols]

@[simp] theorem finFromCols_mul_finFromBlocks {r c₁ c₂ d₁ d₂ : ℕ}
    (A : Matrix (Fin r) (Fin c₁) ℝ) (B : Matrix (Fin r) (Fin c₂) ℝ)
    (C₁₁ : Matrix (Fin c₁) (Fin d₁) ℝ) (C₁₂ : Matrix (Fin c₁) (Fin d₂) ℝ)
    (C₂₁ : Matrix (Fin c₂) (Fin d₁) ℝ) (C₂₂ : Matrix (Fin c₂) (Fin d₂) ℝ) :
    finFromCols A B * finFromBlocks C₁₁ C₁₂ C₂₁ C₂₂ =
      finFromCols (A * C₁₁ + B * C₂₁) (A * C₁₂ + B * C₂₂) := by
  rw [finFromCols_def, finFromBlocks_def, finFromCols_def, reindex_mul_reindex,
    Matrix.fromCols_mul_fromBlocks]

@[simp] theorem finFromBlocks_mul_finFromRows {r₁ r₂ c₁ c₂ d : ℕ}
    (A₁₁ : Matrix (Fin r₁) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin r₁) (Fin c₂) ℝ)
    (A₂₁ : Matrix (Fin r₂) (Fin c₁) ℝ) (A₂₂ : Matrix (Fin r₂) (Fin c₂) ℝ)
    (B₁ : Matrix (Fin c₁) (Fin d) ℝ) (B₂ : Matrix (Fin c₂) (Fin d) ℝ) :
    finFromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * finFromRows B₁ B₂ =
      finFromRows (A₁₁ * B₁ + A₁₂ * B₂) (A₂₁ * B₁ + A₂₂ * B₂) := by
  rw [finFromBlocks_def, finFromRows_def, finFromRows_def, reindex_mul_reindex,
    Matrix.fromBlocks_mul_fromRows]

@[simp] theorem finFromBlocks_mul_finFromBlocks {r₁ r₂ c₁ c₂ d₁ d₂ : ℕ}
    (A₁₁ : Matrix (Fin r₁) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin r₁) (Fin c₂) ℝ)
    (A₂₁ : Matrix (Fin r₂) (Fin c₁) ℝ) (A₂₂ : Matrix (Fin r₂) (Fin c₂) ℝ)
    (B₁₁ : Matrix (Fin c₁) (Fin d₁) ℝ) (B₁₂ : Matrix (Fin c₁) (Fin d₂) ℝ)
    (B₂₁ : Matrix (Fin c₂) (Fin d₁) ℝ) (B₂₂ : Matrix (Fin c₂) (Fin d₂) ℝ) :
    finFromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * finFromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      finFromBlocks (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
  rw [finFromBlocks_def, finFromBlocks_def, finFromBlocks_def, reindex_mul_reindex,
    Matrix.fromBlocks_multiply]

/-- Symmetry of a `2 × 2` block matrix with symmetric diagonals and transposed off-diagonals. -/
theorem finFromBlocks_isSymm {r₁ r₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin r₁) ℝ} {B : Matrix (Fin r₁) (Fin r₂) ℝ}
    {D : Matrix (Fin r₂) (Fin r₂) ℝ} (hA : A.IsSymm) (hD : D.IsSymm) :
    (finFromBlocks A B Bᵀ D).IsSymm := by
  rw [Matrix.IsSymm, finFromBlocks_transpose, hA.eq, hD.eq, Matrix.transpose_transpose]
private theorem isSymm_cong {r c : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsSymm)
    (L : Matrix (Fin c) (Fin r) ℝ) : (L * M * Lᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]
private theorem isSymm_cong_right {r c : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsSymm)
    (R : Matrix (Fin r) (Fin c) ℝ) : (Rᵀ * M * R).IsSymm := by
  simpa only [Matrix.transpose_transpose] using isSymm_cong hM Rᵀ
private theorem inv_one_add_mul_transpose {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} :
    ((1 + A * B)⁻¹)ᵀ = (1 + Bᵀ * Aᵀ)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_mul]
private theorem inv_one_add_mul_comm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (hu : IsUnit (1 + A * B)) :
    (1 + A * B)⁻¹ * A = A * (1 + B * A)⁻¹ := Matrix.one_add_mul_inv_mul_eq hu
private theorem isSymm_mul_inv_one_add_mul {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hu : IsUnit (1 + A * B)) :
    (B * (1 + A * B)⁻¹).IsSymm := by
  have hcomm : B * (1 + A * B)⁻¹ = (1 + B * A)⁻¹ * B :=
    (inv_one_add_mul_comm B A ((Matrix.isUnit_one_add_mul_iff A B).mp hu)).symm
  rw [Matrix.IsSymm, Matrix.transpose_mul, inv_one_add_mul_transpose, hA.eq, hB.eq, hcomm]
private theorem isSymm_inv_one_add_mul_mul {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hu : IsUnit (1 + A * B)) :
    ((1 + A * B)⁻¹ * A).IsSymm := by
  rw [inv_one_add_mul_comm A B hu]
  exact isSymm_mul_inv_one_add_mul hB hA ((Matrix.isUnit_one_add_mul_iff A B).mp hu)

end FinBlockMatrices

/-! ### 2. Symmetric `(2 × 2)`-Block SMW and Capacitance Identities -/

section BlockSMW

variable {N ma₁ ma₂ mg mh : ℕ}

/-- Low-rank Gram block $\Theta_{k-1}^H = (L_{k-1}^H)^\top D_{k-1}^{GHG} L_{k-1}^H$. -/
noncomputable def fsdaThetaH (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin mh) (Fin mh) ℝ :=
  s.lHᵀ * fsdaDGHG s.dG s.dH * s.lH
/-- Definitional unfolding of `fsdaThetaH`. -/
theorem fsdaThetaH_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaThetaH s = s.lHᵀ * fsdaDGHG s.dG s.dH * s.lH := rfl

/-- Low-rank Gram block $\Theta_{k-1}^G = (L_{k-1}^G)^\top D_{k-1}^{HGH} L_{k-1}^G$. -/
noncomputable def fsdaThetaG (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin mg) (Fin mg) ℝ :=
  s.lGᵀ * fsdaDHGH s.dG s.dH * s.lG
/-- Definitional unfolding of `fsdaThetaG`. -/
theorem fsdaThetaG_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaThetaG s = s.lGᵀ * fsdaDHGH s.dG s.dH * s.lG := rfl

/-- Low-rank Gram block $\Theta_{k-1}^{HG} = (L_{k-1}^H)^\top D_{k-1}^{GH} L_{k-1}^G$. -/
noncomputable def fsdaThetaHG (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin mh) (Fin mg) ℝ :=
  s.lHᵀ * fsdaDGH s.dG s.dH * s.lG
/-- Definitional unfolding of `fsdaThetaHG`. -/
theorem fsdaThetaHG_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaThetaHG s = s.lHᵀ * fsdaDGH s.dG s.dH * s.lG := rfl

/-- Low-rank Gram block $\Theta_{k-1}^A = (L_{2,k-1}^A)^\top D_{k-1}^{GH} L_{1,k-1}^A$. -/
noncomputable def fsdaThetaA (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin ma₂) (Fin ma₁) ℝ :=
  s.l2Aᵀ * fsdaDGH s.dG s.dH * s.l1A
/-- Definitional unfolding of `fsdaThetaA`. -/
theorem fsdaThetaA_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaThetaA s = s.l2Aᵀ * fsdaDGH s.dG s.dH * s.l1A := rfl

/-- Low-rank Gram block $\Theta_{1,k-1}^A = (L_{1,k-1}^A)^\top D_{k-1}^{HGH} L_{1,k-1}^A$. -/
noncomputable def fsdaTheta1A (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin ma₁) (Fin ma₁) ℝ :=
  s.l1Aᵀ * fsdaDHGH s.dG s.dH * s.l1A
/-- Definitional unfolding of `fsdaTheta1A`. -/
theorem fsdaTheta1A_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaTheta1A s = s.l1Aᵀ * fsdaDHGH s.dG s.dH * s.l1A := rfl

/-- Low-rank Gram block $\Theta_{2,k-1}^A = (L_{2,k-1}^A)^\top D_{k-1}^{GHG} L_{2,k-1}^A$. -/
noncomputable def fsdaTheta2A (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin ma₂) (Fin ma₂) ℝ :=
  s.l2Aᵀ * fsdaDGHG s.dG s.dH * s.l2A
/-- Definitional unfolding of `fsdaTheta2A`. -/
theorem fsdaTheta2A_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaTheta2A s = s.l2Aᵀ * fsdaDGHG s.dG s.dH * s.l2A := rfl

/-- Low-rank Gram block $\Theta_{1,k-1}^{AH} = (L_{1,k-1}^A)^\top D_{k-1}^{HG} L_{k-1}^H$. -/
noncomputable def fsdaTheta1AH (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin ma₁) (Fin mh) ℝ :=
  s.l1Aᵀ * fsdaDHG s.dG s.dH * s.lH
/-- Definitional unfolding of `fsdaTheta1AH`. -/
theorem fsdaTheta1AH_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaTheta1AH s = s.l1Aᵀ * fsdaDHG s.dG s.dH * s.lH := rfl

/-- Low-rank Gram block $\Theta_{1,k-1}^{AG} = (L_{1,k-1}^A)^\top D_{k-1}^{HGH} L_{k-1}^G$. -/
noncomputable def fsdaTheta1AG (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin ma₁) (Fin mg) ℝ :=
  s.l1Aᵀ * fsdaDHGH s.dG s.dH * s.lG
/-- Definitional unfolding of `fsdaTheta1AG`. -/
theorem fsdaTheta1AG_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaTheta1AG s = s.l1Aᵀ * fsdaDHGH s.dG s.dH * s.lG := rfl

/-- Low-rank Gram block $\Theta_{2,k-1}^{AH} = (L_{2,k-1}^A)^\top D_{k-1}^{GHG} L_{k-1}^H$. -/
noncomputable def fsdaTheta2AH (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin ma₂) (Fin mh) ℝ :=
  s.l2Aᵀ * fsdaDGHG s.dG s.dH * s.lH
/-- Definitional unfolding of `fsdaTheta2AH`. -/
theorem fsdaTheta2AH_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaTheta2AH s = s.l2Aᵀ * fsdaDGHG s.dG s.dH * s.lH := rfl

/-- Low-rank Gram block $\Theta_{2,k-1}^{AG} = (L_{2,k-1}^A)^\top D_{k-1}^{GH} L_{k-1}^G$. -/
noncomputable def fsdaTheta2AG (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin ma₂) (Fin mg) ℝ :=
  s.l2Aᵀ * fsdaDGH s.dG s.dH * s.lG
/-- Definitional unfolding of `fsdaTheta2AG`. -/
theorem fsdaTheta2AG_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaTheta2AG s = s.l2Aᵀ * fsdaDGH s.dG s.dH * s.lG := rfl

/-- Off-diagonal kernel block `[[0, K^G], [K^H, 0]]` in the capacitance formula for `K^{GH}`. -/
def fsdaB1 (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin (mg + mh)) (Fin (mh + mg)) ℝ :=
  finFromBlocks 0 s.kG s.kH 0
/-- Definitional unfolding of `fsdaB1`. -/
theorem fsdaB1_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaB1 s = finFromBlocks 0 s.kG s.kH 0 := rfl

/-- Block Gram matrix `[[-Θ^H, Θ^{HG}], [(Θ^{HG})ᵀ, Θ^G]]` in the capacitance matrix. -/
noncomputable def fsdaThetaBlk (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin (mh + mg)) (Fin (mh + mg)) ℝ :=
  finFromBlocks (-fsdaThetaH s) (fsdaThetaHG s) (fsdaThetaHG s)ᵀ (fsdaThetaG s)
/-- Definitional unfolding of `fsdaThetaBlk`. -/
theorem fsdaThetaBlk_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaThetaBlk s =
      finFromBlocks (-fsdaThetaH s) (fsdaThetaHG s) (fsdaThetaHG s)ᵀ (fsdaThetaG s) := rfl

/-- Block kernel matrix `[[-K^H, 0], [0, K^G]]` in the capacitance matrix. -/
def fsdaKBlk (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin (mh + mg)) (Fin (mh + mg)) ℝ :=
  finFromBlocks (-s.kH) 0 0 s.kG
/-- Definitional unfolding of `fsdaKBlk`. -/
theorem fsdaKBlk_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaKBlk s = finFromBlocks (-s.kH) 0 0 s.kG := rfl

/-- Coupling kernel $K_{k-1}^{GH}$ appearing in the `(2 × 2)`-block SMW inverse of
$(I + G_{k-1} H_{k-1})^{-1}$. -/
noncomputable def fsdaKGH (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin (mg + mh)) (Fin (mh + mg)) ℝ :=
  fsdaB1 s * (1 + fsdaThetaBlk s * fsdaKBlk s)⁻¹
/-- Definitional unfolding of `fsdaKGH`. -/
theorem fsdaKGH_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaKGH s = fsdaB1 s * (1 + fsdaThetaBlk s * fsdaKBlk s)⁻¹ := rfl

private def fsdaJ1 (mh mg : ℕ) : Matrix (Fin (mh + mg)) (Fin (mg + mh)) ℝ :=
  finFromBlocks 0 (1 : Matrix (Fin mh) (Fin mh) ℝ) (-(1 : Matrix (Fin mg) (Fin mg) ℝ)) 0
private def fsdaJ2 (mh mg : ℕ) : Matrix (Fin (mh + mg)) (Fin (mg + mh)) ℝ :=
  finFromBlocks 0 (-(1 : Matrix (Fin mh) (Fin mh) ℝ)) (1 : Matrix (Fin mg) (Fin mg) ℝ) 0
private def fsdaS (mg mh : ℕ) : Matrix (Fin (mg + mh)) (Fin (mh + mg)) ℝ :=
  finFromBlocks 0 (1 : Matrix (Fin mg) (Fin mg) ℝ) (-(1 : Matrix (Fin mh) (Fin mh) ℝ)) 0

/-- Coupling kernel $K_{k-1}^{GHG} = K_{k-1}^{GH} [[0, I], [-I, 0]]$. -/
noncomputable def fsdaKGHG (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin (mg + mh)) (Fin (mg + mh)) ℝ :=
  fsdaKGH s * finFromBlocks 0 (1 : Matrix (Fin mh) (Fin mh) ℝ) (-(1 : Matrix (Fin mg) (Fin mg) ℝ)) 0
/-- Definitional unfolding of `fsdaKGHG`. -/
theorem fsdaKGHG_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaKGHG s = fsdaKGH s * finFromBlocks 0 1 (-1) 0 := rfl

/-- Coupling kernel $K_{k-1}^{HGH} = [[0, -I], [I, 0]] K_{k-1}^{GH}$. -/
noncomputable def fsdaKHGH (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin (mh + mg)) (Fin (mh + mg)) ℝ :=
  finFromBlocks 0 (-(1 : Matrix (Fin mh) (Fin mh) ℝ)) (1 : Matrix (Fin mg) (Fin mg) ℝ) 0 * fsdaKGH s
/-- Definitional unfolding of `fsdaKHGH`. -/
theorem fsdaKHGH_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaKHGH s = finFromBlocks 0 (-1) 1 0 * fsdaKGH s := rfl

/-- Left basis factor `[D^{GH} L^G, D^{GHG} L^H]` for the SMW inverse of `I + G * H`. -/
noncomputable def fsdaUGH (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin N) (Fin (mg + mh)) ℝ :=
  finFromCols (fsdaDGH s.dG s.dH * s.lG) (fsdaDGHG s.dG s.dH * s.lH)
/-- Definitional unfolding of `fsdaUGH`. -/
theorem fsdaUGH_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaUGH s = finFromCols (fsdaDGH s.dG s.dH * s.lG) (fsdaDGHG s.dG s.dH * s.lH) := rfl

/-- Right basis factor `[D^{HG} L^H, D^{HGH} L^G]` for the SMW inverse of `I + G * H`. -/
noncomputable def fsdaVGH (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin N) (Fin (mh + mg)) ℝ :=
  finFromCols (fsdaDHG s.dG s.dH * s.lH) (fsdaDHGH s.dG s.dH * s.lG)
/-- Definitional unfolding of `fsdaVGH`. -/
theorem fsdaVGH_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaVGH s = finFromCols (fsdaDHG s.dG s.dH * s.lH) (fsdaDHGH s.dG s.dH * s.lG) := rfl
private theorem fsdaS_mul_kBlk (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaS mg mh * fsdaKBlk s = fsdaB1 s := by simp [fsdaS, fsdaKBlk_def, fsdaB1_def]
private theorem fsdaJ2_mul_b1 (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaJ2 mh mg * fsdaB1 s = fsdaKBlk s := by simp [fsdaJ2, fsdaB1_def, fsdaKBlk_def]
private theorem fsdaJ1_eq_neg_transpose_fsdaS (mg mh : ℕ) :
    fsdaJ1 mh mg = -(fsdaS mg mh)ᵀ := by simp [fsdaJ1, fsdaS]

/-- Exact simplification `K^{HGH} = K_{blk} (I + \Theta_{blk} K_{blk})^{-1}`. -/
theorem fsdaKHGH_eq_kBlk_mul (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaKHGH s = fsdaKBlk s * (1 + fsdaThetaBlk s * fsdaKBlk s)⁻¹ := by
  rw [fsdaKHGH_def, fsdaKGH_def, ← Matrix.mul_assoc]
  exact congrArg (· * (1 + fsdaThetaBlk s * fsdaKBlk s)⁻¹) (fsdaJ2_mul_b1 s)

/-- Symmetry of $K_{k-1}^{HGH}$ when `s.IsSymmFactors`, `IsUnit (1 + s.dG * s.dH)`, and
`IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s)`. -/
theorem fsdaKHGH_isSymm {s : BandedLRState N ma₁ ma₂ mg mh} (hs : s.IsSymmFactors)
    (huGH : IsUnit (1 + s.dG * s.dH))
    (huCap : IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s)) :
    (fsdaKHGH s).IsSymm := by
  rw [fsdaKHGH_eq_kBlk_mul]
  have hdGHG : (fsdaDGHG s.dG s.dH).IsSymm := by
    rw [fsdaDGHG_apply]; exact isSymm_inv_one_add_mul_mul hs.1 hs.2.1 huGH
  have hdHGH : (fsdaDHGH s.dG s.dH).IsSymm := by
    rw [fsdaDHGH_apply]
    exact isSymm_inv_one_add_mul_mul hs.2.1 hs.1 ((Matrix.isUnit_one_add_mul_iff s.dG s.dH).mp huGH)
  have hTh : (fsdaThetaBlk s).IsSymm := by
    rw [fsdaThetaBlk_def]
    refine finFromBlocks_isSymm ?_ (by rw [fsdaThetaG_def]; exact isSymm_cong_right hdHGH s.lG)
    rw [Matrix.IsSymm, Matrix.transpose_neg, fsdaThetaH_def, (isSymm_cong_right hdGHG s.lH).eq]
  have hK : (fsdaKBlk s).IsSymm := by
    rw [fsdaKBlk_def]; exact finFromBlocks_isSymm hs.2.2.2.neg hs.2.2.1
  exact isSymm_mul_inv_one_add_mul hTh hK huCap

/-- Symmetry of $K_{k-1}^{GHG}$ when `s.IsSymmFactors`, `IsUnit (1 + s.dG * s.dH)`, and
`IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s)`. -/
theorem fsdaKGHG_isSymm {s : BandedLRState N ma₁ ma₂ mg mh} (hs : s.IsSymmFactors)
    (huGH : IsUnit (1 + s.dG * s.dH))
    (huCap : IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s)) :
    (fsdaKGHG s).IsSymm := by
  have hKHGH := fsdaKHGH_isSymm hs huGH huCap
  have hrep : fsdaKGHG s = -(fsdaS mg mh * fsdaKHGH s * (fsdaS mg mh)ᵀ) := by
    rw [fsdaKGHG_def, fsdaKGH_def, ← fsdaS_mul_kBlk, Matrix.mul_assoc (fsdaS mg mh),
      ← fsdaKHGH_eq_kBlk_mul, ← fsdaJ1, fsdaJ1_eq_neg_transpose_fsdaS, Matrix.mul_neg,
      Matrix.mul_assoc]
  rw [hrep]
  exact (isSymm_cong hKHGH (fsdaS mg mh)).neg

private noncomputable def fsdaP (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin N) (Fin (mg + mh)) ℝ := finFromCols s.lG (s.dG * s.lH)
private noncomputable def fsdaQ (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin (mh + mg)) (Fin N) ℝ := finFromRows s.lHᵀ (s.lGᵀ * s.dH)
private def fsdaMmid (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin (mg + mh)) (Fin (mh + mg)) ℝ :=
  finFromBlocks (s.kG * s.lGᵀ * s.lH * s.kH) s.kG s.kH 0
private def fsdaW (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin (mh + mg)) (Fin (mh + mg)) ℝ := finFromBlocks 0 0 (s.lGᵀ * s.lH) 0
private theorem dGH_mul_dG_eq {dG dH : Matrix (Fin N) (Fin N) ℝ} (hu : IsUnit (1 + dG * dH)) :
    fsdaDGH dG dH * dG = dG * fsdaDHG dG dH := by
  rw [fsdaDGH_apply, fsdaDHG_apply]; exact inv_one_add_mul_comm dG dH hu
private theorem dHG_mul_dH_eq {dG dH : Matrix (Fin N) (Fin N) ℝ} (hu : IsUnit (1 + dG * dH)) :
    fsdaDHG dG dH * dH = dH * fsdaDGH dG dH := by
  rw [fsdaDHG_apply, fsdaDGH_apply]
  exact inv_one_add_mul_comm dH dG ((Matrix.isUnit_one_add_mul_iff dG dH).mp hu)
private theorem dGH_mul_fsdaP (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaDGH s.dG s.dH * fsdaP s = fsdaUGH s := by
  rw [fsdaP, fsdaUGH_def, mul_finFromCols, fsdaDGHG_apply, ← fsdaDGH_apply, Matrix.mul_assoc]
private theorem one_add_mul_fsdaUGH (s : BandedLRState N ma₁ ma₂ mg mh)
    (hu : IsUnit (1 + s.dG * s.dH)) :
    (1 + s.dG * s.dH) * fsdaUGH s = fsdaP s := by
  rw [← dGH_mul_fsdaP s, ← Matrix.mul_assoc, fsdaDGH_apply,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mul]
private theorem fsdaQ_mul_dGH (s : BandedLRState N ma₁ ma₂ mg mh)
    (hdG : s.dG.IsSymm) (hdH : s.dH.IsSymm) :
    fsdaQ s * fsdaDGH s.dG s.dH = (fsdaVGH s)ᵀ := by
  have h1 : (fsdaDHG s.dG s.dH)ᵀ = fsdaDGH s.dG s.dH := by
    rw [fsdaDHG_apply, inv_one_add_mul_transpose, hdH.eq, hdG.eq, fsdaDGH_apply]
  have h2 : (fsdaDHGH s.dG s.dH)ᵀ = s.dH * fsdaDGH s.dG s.dH := by
    rw [fsdaDHGH_apply, Matrix.transpose_mul, hdH.eq, ← fsdaDHG_apply, h1]
  rw [fsdaQ, fsdaVGH_def, finFromRows_mul, finFromCols_transpose, Matrix.transpose_mul,
    Matrix.transpose_mul, h1, h2, Matrix.mul_assoc]
private theorem one_add_toG_mul_toH_eq (s : BandedLRState N ma₁ ma₂ mg mh) :
    1 + s.toG * s.toH = (1 + s.dG * s.dH) + fsdaP s * fsdaMmid s * fsdaQ s := by
  rw [BandedLRState.toG_apply, BandedLRState.toH_apply, fsdaP, fsdaMmid, fsdaQ,
    finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows]
  simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel
private theorem fsdaH_mul_dGHG_eq {dG dH : Matrix (Fin N) (Fin N) ℝ}
    (hu : IsUnit (1 + dG * dH)) :
    dH * fsdaDGHG dG dH = 1 - fsdaDHG dG dH := by
  have hhu : IsUnit (1 + dH * dG) := (Matrix.isUnit_one_add_mul_iff dG dH).mp hu
  have hd : (1 + dH * dG) * (1 - fsdaDHG dG dH) = dH * dG := by
    rw [Matrix.mul_sub, Matrix.mul_one, fsdaDHG_apply,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hhu)]
    abel
  calc dH * fsdaDGHG dG dH
      = dH * (fsdaDGH dG dH * dG) := by rw [fsdaDGHG_apply, fsdaDGH_apply]
    _ = dH * (dG * fsdaDHG dG dH) := by rw [dGH_mul_dG_eq hu]
    _ = (dH * dG) * fsdaDHG dG dH := (Matrix.mul_assoc _ _ _).symm
    _ = ((1 + dH * dG) * (1 - fsdaDHG dG dH)) * fsdaDHG dG dH := by rw [hd]
    _ = (1 + dH * dG) * fsdaDHG dG dH * (1 - fsdaDHG dG dH) := by
        simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    _ = 1 - fsdaDHG dG dH := by
        rw [fsdaDHG_apply,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hhu), Matrix.one_mul]
private theorem fsdaQ_mul_fsdaUGH (s : BandedLRState N ma₁ ma₂ mg mh)
    (hdG : s.dG.IsSymm) (hdH : s.dH.IsSymm) (hu : IsUnit (1 + s.dG * s.dH)) :
    fsdaQ s * fsdaUGH s =
      finFromBlocks (fsdaThetaHG s) (fsdaThetaH s) (fsdaThetaG s)
        (s.lGᵀ * s.lH - (fsdaThetaHG s)ᵀ) := by
  rw [fsdaQ, fsdaUGH_def, finFromRows_mul_finFromCols]
  have h11 : s.lHᵀ * (fsdaDGH s.dG s.dH * s.lG) = fsdaThetaHG s := by
    rw [fsdaThetaHG_def, Matrix.mul_assoc]
  have h12 : s.lHᵀ * (fsdaDGHG s.dG s.dH * s.lH) = fsdaThetaH s := by
    rw [fsdaThetaH_def, Matrix.mul_assoc]
  have h21 : s.lGᵀ * s.dH * (fsdaDGH s.dG s.dH * s.lG) = fsdaThetaG s := by
    rw [fsdaThetaG_def, fsdaDHGH_apply, ← fsdaDHG_apply, dHG_mul_dH_eq hu]
    simp only [Matrix.mul_assoc]
  have h22 : s.lGᵀ * s.dH * (fsdaDGHG s.dG s.dH * s.lH) = s.lGᵀ * s.lH - (fsdaThetaHG s)ᵀ := by
    calc s.lGᵀ * s.dH * (fsdaDGHG s.dG s.dH * s.lH)
        = s.lGᵀ * (s.dH * fsdaDGHG s.dG s.dH) * s.lH := by simp only [Matrix.mul_assoc]
      _ = s.lGᵀ * (1 - fsdaDHG s.dG s.dH) * s.lH := by rw [fsdaH_mul_dGHG_eq hu]
      _ = s.lGᵀ * s.lH - s.lGᵀ * fsdaDHG s.dG s.dH * s.lH := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = s.lGᵀ * s.lH - (fsdaThetaHG s)ᵀ := by
          congr 1; rw [fsdaThetaHG_def, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, fsdaDGH_apply, inv_one_add_mul_transpose,
            hdG.eq, hdH.eq, fsdaDHG_apply, Matrix.mul_assoc]
  rw [h11, h12, h21, h22]
private theorem fsdaQ_mul_fsdaUGH_mul_fsdaS (s : BandedLRState N ma₁ ma₂ mg mh)
    (hdG : s.dG.IsSymm) (hdH : s.dH.IsSymm) (hu : IsUnit (1 + s.dG * s.dH)) :
    fsdaQ s * fsdaUGH s * fsdaS mg mh = fsdaThetaBlk s - fsdaW s := by
  rw [fsdaQ_mul_fsdaUGH s hdG hdH hu, fsdaS, finFromBlocks_mul_finFromBlocks, fsdaThetaBlk_def,
    fsdaW, finFromBlocks_sub]
  simp [sub_eq_add_neg, add_comm]
private theorem fsdaW_mul_kBlk_sq (s : BandedLRState N ma₁ ma₂ mg mh) :
    (fsdaW s * fsdaKBlk s) * (fsdaW s * fsdaKBlk s) = 0 := by simp [fsdaW, fsdaKBlk_def]
private theorem fsdaW_mul_kBlk_mul_W (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaW s * fsdaKBlk s * fsdaW s = 0 := by simp [fsdaW, fsdaKBlk_def]
private theorem fsdaMmid_eq_fsdaS_mul (s : BandedLRState N ma₁ ma₂ mg mh) :
    fsdaMmid s = fsdaS mg mh * fsdaKBlk s * (1 - fsdaW s * fsdaKBlk s) := by
  have h1 : 1 - fsdaW s * fsdaKBlk s =
      finFromBlocks 1 0 (s.lGᵀ * s.lH * s.kH) (1 : Matrix (Fin mg) (Fin mg) ℝ) := by
    rw [← finFromBlocks_one, fsdaW, fsdaKBlk_def, finFromBlocks_mul_finFromBlocks,
      finFromBlocks_sub]
    simp [Matrix.mul_assoc]
  rw [h1, fsdaS_mul_kBlk, fsdaB1_def, finFromBlocks_mul_finFromBlocks, fsdaMmid]
  simp [Matrix.mul_assoc]
private theorem isUnit_one_sub_fsdaW_mul_kBlk (s : BandedLRState N ma₁ ma₂ mg mh) :
    IsUnit (1 - fsdaW s * fsdaKBlk s) := by
  refine ⟨⟨1 - fsdaW s * fsdaKBlk s, 1 + fsdaW s * fsdaKBlk s, ?_, ?_⟩, rfl⟩
  · calc (1 - fsdaW s * fsdaKBlk s) * (1 + fsdaW s * fsdaKBlk s)
        = 1 - (fsdaW s * fsdaKBlk s) * (fsdaW s * fsdaKBlk s) := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
      _ = 1 := by rw [fsdaW_mul_kBlk_sq, sub_zero]
  · calc (1 + fsdaW s * fsdaKBlk s) * (1 - fsdaW s * fsdaKBlk s)
        = 1 - (fsdaW s * fsdaKBlk s) * (fsdaW s * fsdaKBlk s) := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      _ = 1 := by rw [fsdaW_mul_kBlk_sq, sub_zero]
private theorem one_sub_W_mul_cap_eq (s : BandedLRState N ma₁ ma₂ mg mh)
    (hdG : s.dG.IsSymm) (hdH : s.dH.IsSymm) (hu : IsUnit (1 + s.dG * s.dH)) :
    (1 - fsdaW s * fsdaKBlk s) * (1 + fsdaThetaBlk s * fsdaKBlk s) =
      1 + ((1 - fsdaW s * fsdaKBlk s) * fsdaQ s) * (fsdaUGH s * fsdaS mg mh * fsdaKBlk s) := by
  have hkill : fsdaW s * (fsdaKBlk s * (fsdaW s * fsdaKBlk s)) = 0 := by
    rw [← Matrix.mul_assoc]; exact fsdaW_mul_kBlk_sq s
  calc (1 - fsdaW s * fsdaKBlk s) * (1 + fsdaThetaBlk s * fsdaKBlk s)
      = 1 - fsdaW s * fsdaKBlk s + (1 - fsdaW s * fsdaKBlk s) * fsdaThetaBlk s * fsdaKBlk s := by
        simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 + ((1 - fsdaW s * fsdaKBlk s) * (fsdaThetaBlk s - fsdaW s)) * fsdaKBlk s := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hkill]
        abel
    _ = 1 + ((1 - fsdaW s * fsdaKBlk s) * fsdaQ s) * (fsdaUGH s * fsdaS mg mh * fsdaKBlk s) := by
        rw [← fsdaQ_mul_fsdaUGH_mul_fsdaS s hdG hdH hu]; simp only [Matrix.mul_assoc]

/-- **Bidirectional capacitance invertibility equivalence**: when `dG, dH` are symmetric and
`1 + dG * dH` is invertible, `1 + G * H` is invertible if and only if the capacitance matrix
`1 + fsdaThetaBlk s * fsdaKBlk s` is invertible (without requiring `K^G` or `K^H` to be units). -/
theorem fsda_isUnit_one_add_mul_iff {s : BandedLRState N ma₁ ma₂ mg mh}
    (hdG : s.dG.IsSymm) (hdH : s.dH.IsSymm) (huGH : IsUnit (1 + s.dG * s.dH)) :
    IsUnit (1 + s.toG * s.toH) ↔ IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s) := by
  have h1 : fsdaDGH s.dG s.dH * (1 + s.toG * s.toH) =
      1 + (fsdaUGH s * fsdaS mg mh * fsdaKBlk s) * ((1 - fsdaW s * fsdaKBlk s) * fsdaQ s) := by
    rw [one_add_toG_mul_toH_eq, Matrix.mul_add, fsdaDGH_apply,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huGH), ← fsdaDGH_apply,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, dGH_mul_fsdaP s, fsdaMmid_eq_fsdaS_mul]
    simp only [Matrix.mul_assoc]
  have hdGHU : IsUnit (fsdaDGH s.dG s.dH) := by
    rw [fsdaDGH_apply, Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp huGH).ringInverse
  have hW : IsUnit (1 - fsdaW s * fsdaKBlk s) := isUnit_one_sub_fsdaW_mul_kBlk s
  calc IsUnit (1 + s.toG * s.toH)
      ↔ IsUnit (fsdaDGH s.dG s.dH * (1 + s.toG * s.toH)) := by
          rw [IsUnit.mul_iff, and_iff_right hdGHU]
    _ ↔ IsUnit (1 + (fsdaUGH s * fsdaS mg mh * fsdaKBlk s) *
          ((1 - fsdaW s * fsdaKBlk s) * fsdaQ s)) := by rw [h1]
    _ ↔ IsUnit (1 + ((1 - fsdaW s * fsdaKBlk s) * fsdaQ s) *
          (fsdaUGH s * fsdaS mg mh * fsdaKBlk s)) := Matrix.isUnit_one_add_mul_iff _ _
    _ ↔ IsUnit ((1 - fsdaW s * fsdaKBlk s) * (1 + fsdaThetaBlk s * fsdaKBlk s)) := by
        rw [one_sub_W_mul_cap_eq s hdG hdH huGH]
    _ ↔ IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s) := by
        rw [IsUnit.mul_iff, and_iff_right hW]

/-- Automatic invertibility of the capacitance matrix `1 + fsdaThetaBlk s * fsdaKBlk s` when
`dG, dH, s.toG, s.toH` are positive semidefinite. -/
theorem fsda_isUnit_capacitance_of_posSemidef {s : BandedLRState N ma₁ ma₂ mg mh}
    (hdG : s.dG.PosSemidef) (hdH : s.dH.PosSemidef)
    (hG : s.toG.PosSemidef) (hH : s.toH.PosSemidef) :
    IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s) :=
  (fsda_isUnit_one_add_mul_iff hdG.isHermitian hdH.isHermitian
    (isUnit_one_add_mul_of_posSemidef hdG hdH)).mp
      (isUnit_one_add_mul_of_posSemidef hG hH)
private theorem fsda_mid_identity (s : BandedLRState N ma₁ ma₂ mg mh)
    (hdG : s.dG.IsSymm) (hdH : s.dH.IsSymm) (huGH : IsUnit (1 + s.dG * s.dH)) :
    fsdaMmid s * (1 + fsdaThetaBlk s * fsdaKBlk s) =
      (1 + fsdaMmid s * (fsdaQ s * fsdaUGH s)) * fsdaB1 s := by
  have h1 : fsdaMmid s * (1 + fsdaThetaBlk s * fsdaKBlk s) =
      fsdaS mg mh * (fsdaKBlk s * (1 - fsdaW s * fsdaKBlk s) *
        (1 + fsdaThetaBlk s * fsdaKBlk s)) := by
    rw [fsdaMmid_eq_fsdaS_mul]; simp only [Matrix.mul_assoc]
  have h2 : fsdaKBlk s * (1 - fsdaW s * fsdaKBlk s) * (1 + fsdaThetaBlk s * fsdaKBlk s) =
      fsdaKBlk s * (1 + (1 - fsdaW s * fsdaKBlk s) * (fsdaQ s * fsdaUGH s * fsdaS mg mh) *
        fsdaKBlk s) := by
    rw [Matrix.mul_assoc (fsdaKBlk s), one_sub_W_mul_cap_eq s hdG hdH huGH]
    simp only [Matrix.mul_assoc]
  have h3 : fsdaS mg mh *
      (fsdaKBlk s * (1 + (1 - fsdaW s * fsdaKBlk s) * (fsdaQ s * fsdaUGH s * fsdaS mg mh) *
        fsdaKBlk s)) =
      (1 + fsdaMmid s * (fsdaQ s * fsdaUGH s)) * fsdaB1 s := by
    calc fsdaS mg mh *
          (fsdaKBlk s * (1 + (1 - fsdaW s * fsdaKBlk s) * (fsdaQ s * fsdaUGH s * fsdaS mg mh) *
            fsdaKBlk s))
        = fsdaS mg mh * fsdaKBlk s +
            (fsdaS mg mh * fsdaKBlk s * (1 - fsdaW s * fsdaKBlk s)) *
              (fsdaQ s * fsdaUGH s) * (fsdaS mg mh * fsdaKBlk s) := by
          simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = fsdaB1 s + fsdaMmid s * (fsdaQ s * fsdaUGH s) * fsdaB1 s := by
          rw [← fsdaMmid_eq_fsdaS_mul, fsdaS_mul_kBlk]
      _ = (1 + fsdaMmid s * (fsdaQ s * fsdaUGH s)) * fsdaB1 s := by
          rw [Matrix.add_mul, Matrix.one_mul]
  rw [h1, h2, h3]

/-- **Symmetric `(2 × 2)`-block SMW inverse formula** for `(1 + G * H)⁻¹`. -/
theorem fsda_inv_one_add_mul {s : BandedLRState N ma₁ ma₂ mg mh}
    (hdG : s.dG.IsSymm) (hdH : s.dH.IsSymm)
    (huGH : IsUnit (1 + s.dG * s.dH)) (huCap : IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s)) :
    (1 + s.toG * s.toH)⁻¹ =
      fsdaDGH s.dG s.dH - fsdaUGH s * fsdaKGH s * (fsdaVGH s)ᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  have hcancel : fsdaMmid s - (1 + fsdaMmid s * (fsdaQ s * fsdaUGH s)) * fsdaKGH s = 0 := by
    rw [fsdaKGH_def, ← Matrix.mul_assoc, ← fsda_mid_identity s hdG hdH huGH, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huCap), Matrix.mul_one,
      sub_self]
  set A := 1 + s.dG * s.dH
  have hAD : A * fsdaDGH s.dG s.dH = 1 := by
    rw [fsdaDGH_apply, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huGH)]
  have hAU : A * fsdaUGH s = fsdaP s := one_add_mul_fsdaUGH s huGH
  calc (1 + s.toG * s.toH) * (fsdaDGH s.dG s.dH - fsdaUGH s * fsdaKGH s * (fsdaVGH s)ᵀ)
      = (A + fsdaP s * fsdaMmid s * fsdaQ s) *
          (fsdaDGH s.dG s.dH - fsdaUGH s * fsdaKGH s * (fsdaQ s * fsdaDGH s.dG s.dH)) := by
        rw [one_add_toG_mul_toH_eq, ← fsdaQ_mul_dGH s hdG hdH]
    _ = A * fsdaDGH s.dG s.dH + fsdaP s * fsdaMmid s * (fsdaQ s * fsdaDGH s.dG s.dH) -
          (A * fsdaUGH s + fsdaP s * fsdaMmid s * (fsdaQ s * fsdaUGH s)) *
            fsdaKGH s * (fsdaQ s * fsdaDGH s.dG s.dH) := by
        simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 + fsdaP s * (fsdaMmid s - (1 + fsdaMmid s * (fsdaQ s * fsdaUGH s)) * fsdaKGH s) *
          (fsdaQ s * fsdaDGH s.dG s.dH) := by
        rw [hAD, hAU]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
          Matrix.mul_assoc]
        abel
    _ = 1 := by rw [hcancel, Matrix.mul_zero, Matrix.zero_mul, add_zero]
private theorem fsdaQ_mul_dGHG (s : BandedLRState N ma₁ ma₂ mg mh)
    (hdG : s.dG.IsSymm) (hdH : s.dH.IsSymm) (huGH : IsUnit (1 + s.dG * s.dH)) :
    fsdaQ s * fsdaDGHG s.dG s.dH =
      fsdaJ1 mh mg * (fsdaUGH s)ᵀ + finFromRows 0 s.lGᵀ := by
  have hbot : s.lGᵀ * (s.dH * fsdaDGHG s.dG s.dH) = -(s.lGᵀ * (fsdaDGH s.dG s.dH)ᵀ) + s.lGᵀ := by
    rw [fsdaH_mul_dGHG_eq huGH, Matrix.mul_sub, Matrix.mul_one, fsdaDGH_apply,
      inv_one_add_mul_transpose, hdG.eq, hdH.eq, fsdaDHG_apply]
    abel
  have hdGHG : (fsdaDGHG s.dG s.dH).IsSymm := by
    rw [fsdaDGHG_apply]; exact isSymm_inv_one_add_mul_mul hdG hdH huGH
  rw [fsdaQ, finFromRows_mul, fsdaJ1, fsdaUGH_def, finFromCols_transpose,
    finFromBlocks_mul_finFromRows, finFromRows_add]
  simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul, zero_add, add_zero,
    Matrix.transpose_mul, hdGHG.eq, Matrix.mul_assoc]
  rw [hbot]

/-- **Symmetric `(2 × 2)`-block SMW inverse formula** for `(1 + G * H)⁻¹ * G`. -/
theorem fsda_inv_one_add_mul_mul {s : BandedLRState N ma₁ ma₂ mg mh}
    (hdG : s.dG.IsSymm) (hdH : s.dH.IsSymm)
    (huGH : IsUnit (1 + s.dG * s.dH)) (huCap : IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s)) :
    (1 + s.toG * s.toH)⁻¹ * s.toG =
      fsdaDGHG s.dG s.dH - fsdaUGH s * fsdaKGHG s * (fsdaUGH s)ᵀ := by
  have huTop : IsUnit (1 + s.toG * s.toH) :=
    (fsda_isUnit_one_add_mul_iff hdG hdH huGH).mpr huCap
  have hEq : (1 + s.toG * s.toH) *
      (fsdaDGHG s.dG s.dH - fsdaUGH s * fsdaKGHG s * (fsdaUGH s)ᵀ) = s.toG := by
    have hcancel : fsdaMmid s - (1 + fsdaMmid s * (fsdaQ s * fsdaUGH s)) * fsdaKGH s = 0 := by
      rw [fsdaKGH_def, ← Matrix.mul_assoc, ← fsda_mid_identity s hdG hdH huGH, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huCap), Matrix.mul_one,
        sub_self]
    have hrem : fsdaP s * fsdaMmid s * finFromRows 0 s.lGᵀ = s.lG * s.kG * s.lGᵀ := by
      rw [fsdaP, fsdaMmid, finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows]
      simp [Matrix.mul_assoc]
    set A := 1 + s.dG * s.dH
    have hADG : A * fsdaDGHG s.dG s.dH = s.dG := by
      rw [fsdaDGHG_apply]
      exact Matrix.mul_nonsing_inv_cancel_left (1 + s.dG * s.dH) s.dG
        ((Matrix.isUnit_iff_isUnit_det _).mp huGH)
    have hAU : A * fsdaUGH s = fsdaP s := one_add_mul_fsdaUGH s huGH
    calc (1 + s.toG * s.toH) * (fsdaDGHG s.dG s.dH - fsdaUGH s * fsdaKGHG s * (fsdaUGH s)ᵀ)
        = (A + fsdaP s * fsdaMmid s * fsdaQ s) *
            (fsdaDGHG s.dG s.dH - fsdaUGH s * fsdaKGH s * (fsdaJ1 mh mg * (fsdaUGH s)ᵀ)) := by
          rw [one_add_toG_mul_toH_eq, fsdaKGHG_def, ← fsdaJ1]
          simp only [Matrix.mul_assoc]; rfl
      _ = A * fsdaDGHG s.dG s.dH + fsdaP s * fsdaMmid s * (fsdaQ s * fsdaDGHG s.dG s.dH) -
            (A * fsdaUGH s + fsdaP s * fsdaMmid s * (fsdaQ s * fsdaUGH s)) *
              fsdaKGH s * (fsdaJ1 mh mg * (fsdaUGH s)ᵀ) := by
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
      _ = s.dG + fsdaP s * fsdaMmid s * finFromRows 0 s.lGᵀ +
            fsdaP s * (fsdaMmid s - (1 + fsdaMmid s * (fsdaQ s * fsdaUGH s)) * fsdaKGH s) *
              (fsdaJ1 mh mg * (fsdaUGH s)ᵀ) := by
          rw [hADG, hAU, fsdaQ_mul_dGHG s hdG hdH huGH]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
            Matrix.mul_assoc]
          abel
      _ = s.toG := by
          rw [hcancel, Matrix.mul_zero, Matrix.zero_mul, add_zero, hrem, BandedLRState.toG_apply]
  calc (1 + s.toG * s.toH)⁻¹ * s.toG
      = (1 + s.toG * s.toH)⁻¹ * ((1 + s.toG * s.toH) *
          (fsdaDGHG s.dG s.dH - fsdaUGH s * fsdaKGHG s * (fsdaUGH s)ᵀ)) := by rw [hEq]
    _ = fsdaDGHG s.dG s.dH - fsdaUGH s * fsdaKGHG s * (fsdaUGH s)ᵀ :=
        Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp huTop)

/-- **Symmetric `(2 × 2)`-block SMW inverse formula** for `(1 + H * G)⁻¹ * H` (and equivalently
`H * (1 + G * H)⁻¹`). -/
theorem fsda_inv_one_add_mul_comm_mul {s : BandedLRState N ma₁ ma₂ mg mh}
    (hs : s.IsSymmFactors)
    (huGH : IsUnit (1 + s.dG * s.dH)) (huCap : IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s)) :
    (1 + s.toH * s.toG)⁻¹ * s.toH =
      fsdaDHGH s.dG s.dH - fsdaVGH s * fsdaKHGH s * (fsdaVGH s)ᵀ := by
  have huTop : IsUnit (1 + s.toG * s.toH) :=
    (fsda_isUnit_one_add_mul_iff hs.1 hs.2.1 huGH).mpr huCap
  have huTopT : IsUnit (1 + s.toH * s.toG) :=
    (Matrix.isUnit_one_add_mul_iff s.toG s.toH).mp huTop
  have hcomm : (1 + s.toH * s.toG)⁻¹ * s.toH = s.toH * (1 + s.toG * s.toH)⁻¹ :=
    inv_one_add_mul_comm s.toH s.toG huTopT
  have hdH_mul : s.dH * fsdaDGH s.dG s.dH = fsdaDHGH s.dG s.dH := by
    rw [fsdaDHGH_apply, ← fsdaDHG_apply, fsdaDGH_apply, ← fsdaDGH_apply, dHG_mul_dH_eq huGH]
  have hdH_ugh : s.dH * fsdaUGH s = fsdaVGH s * fsdaJ2 mh mg + finFromCols 0 s.lH := by
    rw [fsdaUGH_def, fsdaVGH_def, fsdaJ2, mul_finFromCols, finFromCols_mul_finFromBlocks,
      finFromCols_add]
    simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
      ← Matrix.mul_assoc, hdH_mul, fsdaH_mul_dGHG_eq huGH, Matrix.sub_mul, Matrix.one_mul]
    congr 1; simp [sub_eq_add_neg, add_comm]
  have hlH_ugh : s.lHᵀ * fsdaUGH s = finFromCols (fsdaThetaHG s) (fsdaThetaH s) := by
    rw [fsdaUGH_def, mul_finFromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fsdaThetaHG_def,
      fsdaThetaH_def]
  have hrowB :
      (finFromCols 0 (1 : Matrix (Fin mh) (Fin mh) ℝ) +
          s.kH * finFromCols (fsdaThetaHG s) (fsdaThetaH s)) * fsdaB1 s =
        finFromCols s.kH 0 * (1 + fsdaThetaBlk s * fsdaKBlk s) := by
    rw [← finFromBlocks_one, mul_finFromCols, fsdaB1_def, fsdaThetaBlk_def, fsdaKBlk_def,
      finFromCols_add, finFromCols_mul_finFromBlocks, finFromBlocks_mul_finFromBlocks,
      finFromBlocks_add, finFromCols_mul_finFromBlocks]
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hrowK :
      (finFromCols 0 (1 : Matrix (Fin mh) (Fin mh) ℝ) +
          s.kH * finFromCols (fsdaThetaHG s) (fsdaThetaH s)) * fsdaKGH s =
        finFromCols s.kH 0 := by
    rw [fsdaKGH_def, ← Matrix.mul_assoc, hrowB, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huCap), Matrix.mul_one]
  have htoH_ugh : s.toH * fsdaUGH s * fsdaKGH s =
      fsdaVGH s * fsdaKHGH s + finFromCols (s.lH * s.kH) 0 := by
    have hfac : finFromCols 0 s.lH + s.lH * (s.kH * finFromCols (fsdaThetaHG s) (fsdaThetaH s)) =
        s.lH * (finFromCols 0 (1 : Matrix (Fin mh) (Fin mh) ℝ) +
          s.kH * finFromCols (fsdaThetaHG s) (fsdaThetaH s)) := by
      rw [Matrix.mul_add]
      congr 1; rw [mul_finFromCols, Matrix.mul_zero, Matrix.mul_one]
    calc s.toH * fsdaUGH s * fsdaKGH s
        = ((s.dH + s.lH * s.kH * s.lHᵀ) * fsdaUGH s) * fsdaKGH s := by
          rw [BandedLRState.toH_apply]
      _ = (fsdaVGH s * fsdaJ2 mh mg +
            s.lH * (finFromCols 0 (1 : Matrix (Fin mh) (Fin mh) ℝ) +
              s.kH * finFromCols (fsdaThetaHG s) (fsdaThetaH s))) * fsdaKGH s := by
          rw [Matrix.add_mul, hdH_ugh, Matrix.mul_assoc, Matrix.mul_assoc, hlH_ugh, add_assoc, hfac]
      _ = fsdaVGH s * fsdaKHGH s + finFromCols (s.lH * s.kH) 0 := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc s.lH, hrowK, mul_finFromCols,
            Matrix.mul_zero, fsdaKHGH_def, fsdaJ2]
  have htail : finFromCols (s.lH * s.kH) 0 * (fsdaVGH s)ᵀ =
      s.lH * s.kH * s.lHᵀ * fsdaDGH s.dG s.dH := by
    rw [← fsdaQ_mul_dGH s hs.1 hs.2.1, fsdaQ, finFromRows_mul, finFromCols_mul_finFromRows]
    simp [Matrix.mul_assoc]
  rw [hcomm, fsda_inv_one_add_mul hs.1 hs.2.1 huGH huCap, Matrix.mul_sub,
    BandedLRState.toH_apply, Matrix.add_mul, hdH_mul, ← BandedLRState.toH_apply,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, htoH_ugh, Matrix.add_mul, htail]
  simp only [Matrix.mul_assoc]
  abel

end BlockSMW

/-! ### 3. First FSDA Iteration (`k = 1`) -/

section StepOne

variable {N ma : ℕ}

/-- Left low-rank factor $L_{1,1}^A$ at step `k = 1`. -/
noncomputable def fsdaK1L1A (init : BandedLRInit N ma) : Matrix (Fin N) (Fin (ma + ma)) ℝ :=
  finFromCols init.l10 (fsdaDAGH init.dA0 init.dG0 init.dH0 * init.l10)

/-- Right low-rank factor $L_{2,1}^A$ at step `k = 1`. -/
noncomputable def fsdaK1L2A (init : BandedLRInit N ma) : Matrix (Fin N) (Fin (ma + ma)) ℝ :=
  finFromCols init.l20 (fsdaDAtHG init.dA0 init.dG0 init.dH0 * init.l20)

/-- Low-rank factor $L_1^G$ at step `k = 1`. -/
noncomputable def fsdaK1LG (init : BandedLRInit N ma) : Matrix (Fin N) (Fin (ma + ma)) ℝ :=
  finFromCols init.l10 (fsdaDAGHG init.dA0 init.dG0 init.dH0 * init.l20)

/-- Low-rank factor $L_1^H$ at step `k = 1`. -/
noncomputable def fsdaK1LH (init : BandedLRInit N ma) : Matrix (Fin N) (Fin (ma + ma)) ℝ :=
  finFromCols init.l20 (fsdaDAtHGH init.dA0 init.dG0 init.dH0 * init.l10)

/-- Coupling kernel $K_1^A$ at step `k = 1`. -/
noncomputable def fsdaK1KA (init : BandedLRInit N ma) :
    Matrix (Fin (ma + ma)) (Fin (ma + ma)) ℝ :=
  finFromBlocks (init.l20ᵀ * fsdaDGH init.dG0 init.dH0 * init.l10) 1 1 0

/-- Coupling kernel $K_1^G$ at step `k = 1`. -/
noncomputable def fsdaK1KG (init : BandedLRInit N ma) :
    Matrix (Fin (ma + ma)) (Fin (ma + ma)) ℝ :=
  finFromBlocks (init.l20ᵀ * fsdaDGHG init.dG0 init.dH0 * init.l20) 1 1 0

/-- Coupling kernel $K_1^H$ at step `k = 1`. -/
noncomputable def fsdaK1KH (init : BandedLRInit N ma) :
    Matrix (Fin (ma + ma)) (Fin (ma + ma)) ℝ :=
  finFromBlocks (init.l10ᵀ * fsdaDHGH init.dG0 init.dH0 * init.l10) 1 1 0

/-- First FSDA iteration (`k = 1`) mapping `init : BandedLRInit N ma` to a factored state with
low-rank dimensions `(ma + ma, ma + ma, ma + ma, ma + ma)`. -/
noncomputable def fsdaStepOne (init : BandedLRInit N ma) :
    BandedLRState N (ma + ma) (ma + ma) (ma + ma) (ma + ma) where
  dA := fsdaDAGH init.dA0 init.dG0 init.dH0 * init.dA0
  dG := init.dG0 + fsdaDAGHG init.dA0 init.dG0 init.dH0 * init.dA0ᵀ
  dH := init.dH0 + fsdaDAtHGH init.dA0 init.dG0 init.dH0 * init.dA0
  l1A := fsdaK1L1A init
  l2A := fsdaK1L2A init
  lG := fsdaK1LG init
  lH := fsdaK1LH init
  kA := fsdaK1KA init
  kG := fsdaK1KG init
  kH := fsdaK1KH init

@[simp] theorem fsdaStepOne_dA (init : BandedLRInit N ma) :
    (fsdaStepOne init).dA = fsdaDAGH init.dA0 init.dG0 init.dH0 * init.dA0 := rfl
@[simp] theorem fsdaStepOne_dG (init : BandedLRInit N ma) :
    (fsdaStepOne init).dG = init.dG0 + fsdaDAGHG init.dA0 init.dG0 init.dH0 * init.dA0ᵀ := rfl
@[simp] theorem fsdaStepOne_dH (init : BandedLRInit N ma) :
    (fsdaStepOne init).dH = init.dH0 + fsdaDAtHGH init.dA0 init.dG0 init.dH0 * init.dA0 := rfl
@[simp] theorem fsdaStepOne_l1A (init : BandedLRInit N ma) :
    (fsdaStepOne init).l1A = fsdaK1L1A init := rfl
@[simp] theorem fsdaStepOne_l2A (init : BandedLRInit N ma) :
    (fsdaStepOne init).l2A = fsdaK1L2A init := rfl
@[simp] theorem fsdaStepOne_lG (init : BandedLRInit N ma) :
    (fsdaStepOne init).lG = fsdaK1LG init := rfl
@[simp] theorem fsdaStepOne_lH (init : BandedLRInit N ma) :
    (fsdaStepOne init).lH = fsdaK1LH init := rfl
@[simp] theorem fsdaStepOne_kA (init : BandedLRInit N ma) :
    (fsdaStepOne init).kA = fsdaK1KA init := rfl
@[simp] theorem fsdaStepOne_kG (init : BandedLRInit N ma) :
    (fsdaStepOne init).kG = fsdaK1KG init := rfl
@[simp] theorem fsdaStepOne_kH (init : BandedLRInit N ma) :
    (fsdaStepOne init).kH = fsdaK1KH init := rfl

/-- Exact reconstruction of `A₁ = sdaNextA A₀ G₀ H₀` from `fsdaStepOne init`. -/
theorem fsdaStepOne_toA (init : BandedLRInit N ma) :
    (fsdaStepOne init).toA = sdaNextA init.toA init.toG init.toH := by
  have hdHG : (1 + init.dH0 * init.dG0)⁻¹ᵀ = fsdaDGH init.dG0 init.dH0 := by
    rw [← fsdaDHG_apply, fsdaDHG_apply, inv_one_add_mul_transpose, init.dH0_isSymm.eq,
      init.dG0_isSymm.eq, fsdaDGH_apply]
  have h20T : (fsdaDAtHG init.dA0 init.dG0 init.dH0 * init.l20)ᵀ =
      init.l20ᵀ * fsdaDGH init.dG0 init.dH0 * init.dA0 := by
    rw [fsdaDAtHG_apply, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hdHG, Matrix.mul_assoc]
  rw [BandedLRState.toA_apply, sdaNextA_apply, BandedLRInit.toA_apply, BandedLRInit.toG_apply,
    BandedLRInit.toH_apply, fsdaStepOne_dA, fsdaStepOne_l1A, fsdaStepOne_kA, fsdaStepOne_l2A,
    fsdaK1L1A, fsdaK1KA, fsdaK1L2A, finFromCols_transpose, finFromCols_mul_finFromBlocks,
    finFromCols_mul_finFromRows, h20T, fsdaDAGH_apply, ← fsdaDGH_apply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  abel

/-- Exact reconstruction of `G₁ = sdaNextG A₀ G₀ H₀` from `fsdaStepOne init`. -/
theorem fsdaStepOne_toG (init : BandedLRInit N ma) (huGH : IsUnit (1 + init.dG0 * init.dH0)) :
    (fsdaStepOne init).toG = sdaNextG init.toA init.toG init.toH := by
  have hdGHG : (fsdaDGHG init.dG0 init.dH0).IsSymm := by
    rw [fsdaDGHG_apply]; exact isSymm_inv_one_add_mul_mul init.dG0_isSymm init.dH0_isSymm huGH
  have h20T : (fsdaDAGHG init.dA0 init.dG0 init.dH0 * init.l20)ᵀ =
      init.l20ᵀ * fsdaDGHG init.dG0 init.dH0 * init.dA0ᵀ := by
    rw [fsdaDAGHG_apply, Matrix.transpose_mul, Matrix.transpose_mul, ← fsdaDGHG_apply, hdGHG.eq,
      Matrix.mul_assoc]
  rw [BandedLRState.toG_apply, sdaNextG_apply, BandedLRInit.toG_apply, BandedLRInit.toH_apply,
    fsdaStepOne_dG, fsdaStepOne_lG, fsdaStepOne_kG, fsdaK1LG, fsdaK1KG,
    finFromCols_transpose, finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows, h20T,
    fsdaDAGHG_apply, ← fsdaDGHG_apply, Matrix.mul_assoc init.toA]
  have hG : (1 + init.dG0 * init.dH0)⁻¹ * init.dG0 = fsdaDGHG init.dG0 init.dH0 :=
    (fsdaDGHG_apply _ _).symm
  rw [hG, BandedLRInit.toA_apply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Exact reconstruction of `H₁ = sdaNextH A₀ G₀ H₀` from `fsdaStepOne init`. -/
theorem fsdaStepOne_toH (init : BandedLRInit N ma) (huGH : IsUnit (1 + init.dG0 * init.dH0)) :
    (fsdaStepOne init).toH = sdaNextH init.toA init.toG init.toH := by
  have huHG : IsUnit (1 + init.dH0 * init.dG0) :=
    (Matrix.isUnit_one_add_mul_iff init.dG0 init.dH0).mp huGH
  have hdHGH : (fsdaDHGH init.dG0 init.dH0).IsSymm := by
    rw [fsdaDHGH_apply]; exact isSymm_inv_one_add_mul_mul init.dH0_isSymm init.dG0_isSymm huHG
  have h10T : (fsdaDAtHGH init.dA0 init.dG0 init.dH0 * init.l10)ᵀ =
      init.l10ᵀ * fsdaDHGH init.dG0 init.dH0 * init.dA0 := by
    rw [fsdaDAtHGH_apply, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← fsdaDHGH_apply, hdHGH.eq, Matrix.mul_assoc]
  have hH : init.dH0 * (1 + init.dG0 * init.dH0)⁻¹ = fsdaDHGH init.dG0 init.dH0 := by
    rw [← inv_one_add_mul_comm init.dH0 init.dG0 huHG, fsdaDHGH_apply]
  rw [BandedLRState.toH_apply, sdaNextH_apply, BandedLRInit.toG_apply, BandedLRInit.toH_apply,
    fsdaStepOne_dH, fsdaStepOne_lH, fsdaStepOne_kH, fsdaK1LH, fsdaK1KH,
    finFromCols_transpose, finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows, h10T,
    fsdaDAtHGH_apply, ← fsdaDHGH_apply, Matrix.mul_assoc init.toAᵀ, hH, BandedLRInit.toA_apply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Symmetry preservation at step `k = 1`. -/
theorem fsdaStepOne_isSymmFactors (init : BandedLRInit N ma)
    (huGH : IsUnit (1 + init.dG0 * init.dH0)) :
    (fsdaStepOne init).IsSymmFactors := by
  have huHG : IsUnit (1 + init.dH0 * init.dG0) :=
    (Matrix.isUnit_one_add_mul_iff init.dG0 init.dH0).mp huGH
  have hdGHG : (fsdaDGHG init.dG0 init.dH0).IsSymm := by
    rw [fsdaDGHG_apply]; exact isSymm_inv_one_add_mul_mul init.dG0_isSymm init.dH0_isSymm huGH
  have hdHGH : (fsdaDHGH init.dG0 init.dH0).IsSymm := by
    rw [fsdaDHGH_apply]; exact isSymm_inv_one_add_mul_mul init.dH0_isSymm init.dG0_isSymm huHG
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fsdaStepOne_dG, fsdaDAGHG_apply]
    exact init.dG0_isSymm.add (isSymm_cong hdGHG init.dA0)
  · rw [fsdaStepOne_dH, fsdaDAtHGH_apply]
    exact init.dH0_isSymm.add (isSymm_cong_right hdHGH init.dA0)
  · rw [fsdaStepOne_kG, fsdaK1KG]
    have h := finFromBlocks_isSymm (B := (1 : Matrix (Fin ma) (Fin ma) ℝ))
      (isSymm_cong_right hdGHG init.l20) Matrix.isSymm_zero
    simpa only [Matrix.transpose_one] using h
  · rw [fsdaStepOne_kH, fsdaK1KH]
    have h := finFromBlocks_isSymm (B := (1 : Matrix (Fin ma) (Fin ma) ℝ))
      (isSymm_cong_right hdHGH init.l10) Matrix.isSymm_zero
    simpa only [Matrix.transpose_one] using h

/-- Positivity-driven reconstruction and preservation for `fsdaStepOne`. -/
theorem fsdaStepOne_eq_sdaNext_of_posSemidef {init : BandedLRInit N ma}
    (hdG : init.dG0.PosSemidef) (hdH : init.dH0.PosSemidef) :
    let s1 := fsdaStepOne init
    s1.toA = sdaNextA init.toA init.toG init.toH ∧
      s1.toG = sdaNextG init.toA init.toG init.toH ∧
      s1.toH = sdaNextH init.toA init.toG init.toH ∧
      s1.IsSymmFactors ∧
      s1.dG.PosSemidef ∧ s1.dH.PosSemidef ∧ s1.toG.PosSemidef ∧ s1.toH.PosSemidef := by
  have huGH := isUnit_one_add_mul_of_posSemidef hdG hdH
  have hA := fsdaStepOne_toA init
  have hG := fsdaStepOne_toG init huGH
  have hH := fsdaStepOne_toH init huGH
  have hS := fsdaStepOne_isSymmFactors init huGH
  have hd1 := fsdaBandedStep_eq_sda_of_posSemidef init.dA0 hdG hdH
  have hdG1 : (fsdaStepOne init).dG.PosSemidef := by
    have := congrArg (fun x => x.2.1) hd1
    rw [fsdaBandedStep_def, sdaNextG_apply] at this
    change (fsdaStepOne init).dG = sdaNextG init.dA0 init.dG0 init.dH0 at this
    rw [this]; exact sdaNextG_posSemidef init.dA0 hdG hdH
  have hdH1 : (fsdaStepOne init).dH.PosSemidef := by
    have := congrArg (fun x => x.2.2) hd1
    rw [fsdaBandedStep_def, sdaNextH_apply] at this
    change (fsdaStepOne init).dH = sdaNextH init.dA0 init.dG0 init.dH0 at this
    rw [this]; exact sdaNextH_posSemidef init.dA0 hdG hdH
  refine ⟨hA, hG, hH, hS, hdG1, hdH1, ?_, ?_⟩
  · rw [hG]; exact sdaNextG_posSemidef init.toA hdG hdH
  · rw [hH]; exact sdaNextH_posSemidef init.toA hdG hdH

end StepOne

/-! ### 4. General FSDA Iteration (`k ≥ 2`) and Sequence Equivalence -/

section StepGeneral

variable {N ma₁ ma₂ mg mh : ℕ}

/-- Cross coupling kernel $K_k^{AGHG}$. -/
noncomputable def fsdaKAGHG (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin ma₁) (Fin (mg + mh)) ℝ :=
  -s.kA * finFromCols (fsdaTheta2AG s) (fsdaTheta2AH s) * fsdaKGHG s

/-- Cross coupling kernel $K_k^{A^\top HGH}$. -/
noncomputable def fsdaKATHGH (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin ma₂) (Fin (mh + mg)) ℝ :=
  -s.kAᵀ * finFromCols (fsdaTheta1AH s) (fsdaTheta1AG s) * fsdaKHGH s

/-- Diagonal coupling kernel $K_k^{AGHGA^\top}$. -/
noncomputable def fsdaKAGHGAT (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin ma₁) (Fin ma₁) ℝ :=
  s.kA * fsdaTheta2A s * s.kAᵀ +
    fsdaKAGHG s * (finFromCols (fsdaTheta2AG s) (fsdaTheta2AH s))ᵀ * s.kAᵀ

/-- Diagonal coupling kernel $K_k^{A^\top HGHA}$. -/
noncomputable def fsdaKATHGHA (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin ma₂) (Fin ma₂) ℝ :=
  s.kAᵀ * fsdaTheta1A s * s.kA +
    fsdaKATHGH s * (finFromCols (fsdaTheta1AH s) (fsdaTheta1AG s))ᵀ * s.kA

/-- Cross coupling kernel $K_k^{AGH}$. -/
noncomputable def fsdaKAGH (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin ma₁) (Fin (mh + mg)) ℝ :=
  -s.kA * finFromCols (fsdaTheta2AG s) (fsdaTheta2AH s) * fsdaKGH s

/-- Cross coupling kernel $K_k^{A^\top GH}$. -/
noncomputable def fsdaKATGH (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin ma₂) (Fin (mg + mh)) ℝ :=
  -s.kAᵀ * finFromCols (fsdaTheta1AH s) (fsdaTheta1AG s) * (fsdaKGH s)ᵀ

/-- Coupling kernel $K_k^{AGHA}$. -/
noncomputable def fsdaKAGHA (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin ma₁) (Fin ma₂) ℝ :=
  s.kA * fsdaThetaA s * s.kA +
    fsdaKAGH s * (finFromCols (fsdaTheta1AH s) (fsdaTheta1AG s))ᵀ * s.kA

/-- Left low-rank factor $L_{1,k}^A$ for general step `k ≥ 2`. -/
noncomputable def fsdaStepL1A (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin N) (Fin (ma₁ + (mg + mh) + ma₁)) ℝ :=
  finFromCols (finFromCols s.l1A (finFromCols (fsdaDAGH s.dA s.dG s.dH * s.lG)
    (fsdaDAGHG s.dA s.dG s.dH * s.lH))) (fsdaDAGH s.dA s.dG s.dH * s.l1A)

/-- Right low-rank factor $L_{2,k}^A$ for general step `k ≥ 2`. -/
noncomputable def fsdaStepL2A (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin N) (Fin (ma₂ + (mh + mg) + ma₂)) ℝ :=
  finFromCols (finFromCols s.l2A (finFromCols (fsdaDAtHG s.dA s.dG s.dH * s.lH)
    (fsdaDAtHGH s.dA s.dG s.dH * s.lG))) (fsdaDAtHG s.dA s.dG s.dH * s.l2A)

/-- Low-rank factor $L_k^G$ for general step `k ≥ 2`. -/
noncomputable def fsdaStepLG (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin N) (Fin (mg + ma₁ + (mg + mh) + ma₂)) ℝ :=
  finFromCols (finFromCols (finFromCols s.lG s.l1A) (finFromCols (fsdaDAGH s.dA s.dG s.dH * s.lG)
    (fsdaDAGHG s.dA s.dG s.dH * s.lH))) (fsdaDAGHG s.dA s.dG s.dH * s.l2A)

/-- Low-rank factor $L_k^H$ for general step `k ≥ 2`. -/
noncomputable def fsdaStepLH (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin N) (Fin (mh + ma₂ + (mh + mg) + ma₁)) ℝ :=
  finFromCols (finFromCols (finFromCols s.lH s.l2A) (finFromCols (fsdaDAtHG s.dA s.dG s.dH * s.lH)
    (fsdaDAtHGH s.dA s.dG s.dH * s.lG))) (fsdaDAtHGH s.dA s.dG s.dH * s.l1A)

/-- Coupling kernel $K_k^A$ for general step `k ≥ 2`. -/
noncomputable def fsdaStepKA (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin (ma₁ + (mg + mh) + ma₁)) (Fin (ma₂ + (mh + mg) + ma₂)) ℝ :=
  finFromBlocks (finFromBlocks (fsdaKAGHA s) (fsdaKAGH s) (fsdaKATGH s)ᵀ (-fsdaKGH s))
    (finFromRows s.kA 0) (finFromCols s.kA 0) 0

/-- Coupling kernel $K_k^G$ for general step `k ≥ 2`. -/
noncomputable def fsdaStepKG (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin (mg + ma₁ + (mg + mh) + ma₂)) (Fin (mg + ma₁ + (mg + mh) + ma₂)) ℝ :=
  finFromBlocks (finFromBlocks (finFromBlocks s.kG 0 0 (fsdaKAGHGAT s))
    (finFromRows 0 (fsdaKAGHG s)) (finFromCols 0 (fsdaKAGHG s)ᵀ) (-fsdaKGHG s))
    (finFromRows (finFromRows 0 s.kA) 0) (finFromCols (finFromCols 0 s.kAᵀ) 0) 0

/-- Coupling kernel $K_k^H$ for general step `k ≥ 2`. -/
noncomputable def fsdaStepKH (s : BandedLRState N ma₁ ma₂ mg mh) :
    Matrix (Fin (mh + ma₂ + (mh + mg) + ma₁)) (Fin (mh + ma₂ + (mh + mg) + ma₁)) ℝ :=
  finFromBlocks (finFromBlocks (finFromBlocks s.kH 0 0 (fsdaKATHGHA s))
    (finFromRows 0 (fsdaKATHGH s)) (finFromCols 0 (fsdaKATHGH s)ᵀ) (-fsdaKHGH s))
    (finFromRows (finFromRows 0 s.kAᵀ) 0) (finFromCols (finFromCols 0 s.kA) 0) 0

/-- General FSDA step (`k ≥ 2`) updating the banded triple `(dA, dG, dH)` and the low-rank
factors `(l1A, l2A, lG, lH, kA, kG, kH)`. -/
noncomputable def fsdaStep (s : BandedLRState N ma₁ ma₂ mg mh) :
    BandedLRState N (ma₁ + (mg + mh) + ma₁) (ma₂ + (mh + mg) + ma₂)
      (mg + ma₁ + (mg + mh) + ma₂) (mh + ma₂ + (mh + mg) + ma₁) where
  dA := fsdaDAGH s.dA s.dG s.dH * s.dA
  dG := s.dG + fsdaDAGHG s.dA s.dG s.dH * s.dAᵀ
  dH := s.dH + fsdaDAtHGH s.dA s.dG s.dH * s.dA
  l1A := fsdaStepL1A s; l2A := fsdaStepL2A s; lG := fsdaStepLG s; lH := fsdaStepLH s
  kA := fsdaStepKA s; kG := fsdaStepKG s; kH := fsdaStepKH s

@[simp] theorem fsdaStep_dA (s : BandedLRState N ma₁ ma₂ mg mh) :
    (fsdaStep s).dA = fsdaDAGH s.dA s.dG s.dH * s.dA := rfl
@[simp] theorem fsdaStep_dG (s : BandedLRState N ma₁ ma₂ mg mh) :
    (fsdaStep s).dG = s.dG + fsdaDAGHG s.dA s.dG s.dH * s.dAᵀ := rfl
@[simp] theorem fsdaStep_dH (s : BandedLRState N ma₁ ma₂ mg mh) :
    (fsdaStep s).dH = s.dH + fsdaDAtHGH s.dA s.dG s.dH * s.dA := rfl
@[simp] theorem fsdaStep_l1A (s : BandedLRState N ma₁ ma₂ mg mh) :
    (fsdaStep s).l1A = fsdaStepL1A s := rfl
@[simp] theorem fsdaStep_l2A (s : BandedLRState N ma₁ ma₂ mg mh) :
    (fsdaStep s).l2A = fsdaStepL2A s := rfl
@[simp] theorem fsdaStep_lG (s : BandedLRState N ma₁ ma₂ mg mh) :
    (fsdaStep s).lG = fsdaStepLG s := rfl
@[simp] theorem fsdaStep_lH (s : BandedLRState N ma₁ ma₂ mg mh) :
    (fsdaStep s).lH = fsdaStepLH s := rfl
@[simp] theorem fsdaStep_kA (s : BandedLRState N ma₁ ma₂ mg mh) :
    (fsdaStep s).kA = fsdaStepKA s := rfl
@[simp] theorem fsdaStep_kG (s : BandedLRState N ma₁ ma₂ mg mh) :
    (fsdaStep s).kG = fsdaStepKG s := rfl
@[simp] theorem fsdaStep_kH (s : BandedLRState N ma₁ ma₂ mg mh) :
    (fsdaStep s).kH = fsdaStepKH s := rfl
private theorem dA_mul_fsdaUGH (s : BandedLRState N ma₁ ma₂ mg mh) :
    s.dA * fsdaUGH s =
      finFromCols (fsdaDAGH s.dA s.dG s.dH * s.lG) (fsdaDAGHG s.dA s.dG s.dH * s.lH) := by
  rw [fsdaUGH_def, mul_finFromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fsdaDAGH_apply,
    fsdaDAGHG_apply, fsdaDGH_apply, fsdaDGHG_apply]
private theorem dAT_mul_fsdaVGH (s : BandedLRState N ma₁ ma₂ mg mh) :
    s.dAᵀ * fsdaVGH s =
      finFromCols (fsdaDAtHG s.dA s.dG s.dH * s.lH) (fsdaDAtHGH s.dA s.dG s.dH * s.lG) := by
  rw [fsdaVGH_def, mul_finFromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fsdaDAtHG_apply,
    fsdaDAtHGH_apply, fsdaDHG_apply, fsdaDHGH_apply]
private theorem l2A_mul_fsdaUGH (s : BandedLRState N ma₁ ma₂ mg mh) :
    s.l2Aᵀ * fsdaUGH s = finFromCols (fsdaTheta2AG s) (fsdaTheta2AH s) := by
  rw [fsdaUGH_def, mul_finFromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fsdaTheta2AG_def,
    fsdaTheta2AH_def]
private theorem l1A_mul_fsdaVGH (s : BandedLRState N ma₁ ma₂ mg mh) :
    s.l1Aᵀ * fsdaVGH s = finFromCols (fsdaTheta1AH s) (fsdaTheta1AG s) := by
  rw [fsdaVGH_def, mul_finFromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fsdaTheta1AH_def,
    fsdaTheta1AG_def]

/-- Exact reconstruction of `sdaNextA s.toA s.toG s.toH` from `fsdaStep s`. -/
theorem fsdaStep_toA {s : BandedLRState N ma₁ ma₂ mg mh} (hs : s.IsSymmFactors)
    (huGH : IsUnit (1 + s.dG * s.dH)) (huCap : IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s)) :
    (fsdaStep s).toA = sdaNextA s.toA s.toG s.toH := by
  have hdHG : (fsdaDHG s.dG s.dH)ᵀ = fsdaDGH s.dG s.dH := by
    rw [fsdaDHG_apply, inv_one_add_mul_transpose, hs.2.1.eq, hs.1.eq, fsdaDGH_apply]
  have h2T : (fsdaDAtHG s.dA s.dG s.dH * s.l2A)ᵀ = s.l2Aᵀ * fsdaDGH s.dG s.dH * s.dA := by
    rw [fsdaDAtHG_apply, ← fsdaDHG_apply, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hdHG, Matrix.mul_assoc]
  have hKATT : (fsdaKATGH s)ᵀ = -fsdaKGH s * (fsdaVGH s)ᵀ * s.l1A * s.kA := by
    rw [fsdaKATGH, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, Matrix.transpose_transpose, ← l1A_mul_fsdaVGH,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rw [BandedLRState.toA_apply, fsdaStep_dA, fsdaStep_l1A, fsdaStep_kA, fsdaStep_l2A,
    fsdaStepL1A, fsdaStepKA, fsdaStepL2A, ← dA_mul_fsdaUGH, ← dAT_mul_fsdaVGH]
  simp only [finFromCols_transpose, finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows,
    mul_finFromCols, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [h2T, hKATT, fsdaKAGHA, fsdaKAGH, ← l2A_mul_fsdaUGH, ← l1A_mul_fsdaVGH, fsdaThetaA_def,
    fsdaDAGH_apply, ← fsdaDGH_apply, sdaNextA_apply, Matrix.mul_assoc s.toA,
    fsda_inv_one_add_mul hs.1 hs.2.1 huGH huCap, BandedLRState.toA_apply]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- Exact reconstruction of `sdaNextG s.toA s.toG s.toH` from `fsdaStep s`. -/
theorem fsdaStep_toG {s : BandedLRState N ma₁ ma₂ mg mh} (hs : s.IsSymmFactors)
    (huGH : IsUnit (1 + s.dG * s.dH)) (huCap : IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s)) :
    (fsdaStep s).toG = sdaNextG s.toA s.toG s.toH := by
  have hdGHG : (fsdaDGHG s.dG s.dH).IsSymm := by
    rw [fsdaDGHG_apply]; exact isSymm_inv_one_add_mul_mul hs.1 hs.2.1 huGH
  have hKGHG := fsdaKGHG_isSymm hs huGH huCap
  have h2T : (fsdaDAGHG s.dA s.dG s.dH * s.l2A)ᵀ = s.l2Aᵀ * fsdaDGHG s.dG s.dH * s.dAᵀ := by
    rw [fsdaDAGHG_apply, ← fsdaDGHG_apply, Matrix.transpose_mul, Matrix.transpose_mul, hdGHG.eq,
      Matrix.mul_assoc]
  have hKAGT : (fsdaKAGHG s)ᵀ = -fsdaKGHG s * (fsdaUGH s)ᵀ * s.l2A * s.kAᵀ := by
    rw [fsdaKAGHG, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg, hKGHG.eq,
      ← l2A_mul_fsdaUGH, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rw [BandedLRState.toG_apply, fsdaStep_dG, fsdaStep_lG, fsdaStep_kG, fsdaStepLG, fsdaStepKG,
    ← dA_mul_fsdaUGH]
  simp only [finFromCols_transpose, finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows,
    mul_finFromCols, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [h2T, hKAGT, fsdaKAGHGAT, fsdaKAGHG, ← l2A_mul_fsdaUGH, fsdaTheta2A_def, fsdaDAGHG_apply,
    ← fsdaDGHG_apply, sdaNextG_apply, Matrix.mul_assoc s.toA,
    fsda_inv_one_add_mul_mul hs.1 hs.2.1 huGH huCap, BandedLRState.toA_apply,
    BandedLRState.toG_apply]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]
  abel

/-- Exact reconstruction of `sdaNextH s.toA s.toG s.toH` from `fsdaStep s`. -/
theorem fsdaStep_toH {s : BandedLRState N ma₁ ma₂ mg mh} (hs : s.IsSymmFactors)
    (huGH : IsUnit (1 + s.dG * s.dH)) (huCap : IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s)) :
    (fsdaStep s).toH = sdaNextH s.toA s.toG s.toH := by
  have huHG : IsUnit (1 + s.dH * s.dG) := (Matrix.isUnit_one_add_mul_iff s.dG s.dH).mp huGH
  have hdHGH : (fsdaDHGH s.dG s.dH).IsSymm := by
    rw [fsdaDHGH_apply]; exact isSymm_inv_one_add_mul_mul hs.2.1 hs.1 huHG
  have hKHGH := fsdaKHGH_isSymm hs huGH huCap
  have huTop : IsUnit (1 + s.toG * s.toH) :=
    (fsda_isUnit_one_add_mul_iff hs.1 hs.2.1 huGH).mpr huCap
  have huTopT : IsUnit (1 + s.toH * s.toG) :=
    (Matrix.isUnit_one_add_mul_iff s.toG s.toH).mp huTop
  have hcomm : s.toH * (1 + s.toG * s.toH)⁻¹ = (1 + s.toH * s.toG)⁻¹ * s.toH :=
    (inv_one_add_mul_comm s.toH s.toG huTopT).symm
  have h1T : (fsdaDAtHGH s.dA s.dG s.dH * s.l1A)ᵀ = s.l1Aᵀ * fsdaDHGH s.dG s.dH * s.dA := by
    rw [fsdaDAtHGH_apply, ← fsdaDHGH_apply, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hdHGH.eq, Matrix.mul_assoc]
  have hKATHT : (fsdaKATHGH s)ᵀ = -fsdaKHGH s * (fsdaVGH s)ᵀ * s.l1A * s.kA := by
    rw [fsdaKATHGH, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, hKHGH.eq, ← l1A_mul_fsdaVGH, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rw [BandedLRState.toH_apply, fsdaStep_dH, fsdaStep_lH, fsdaStep_kH, fsdaStepLH, fsdaStepKH,
    ← dAT_mul_fsdaVGH]
  simp only [finFromCols_transpose, finFromCols_mul_finFromBlocks, finFromCols_mul_finFromRows,
    mul_finFromCols, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [h1T, hKATHT, fsdaKATHGHA, fsdaKATHGH, ← l1A_mul_fsdaVGH, fsdaTheta1A_def, fsdaDAtHGH_apply,
    ← fsdaDHGH_apply, sdaNextH_apply, Matrix.mul_assoc s.toAᵀ, hcomm,
    fsda_inv_one_add_mul_comm_mul hs huGH huCap, BandedLRState.toA_apply, BandedLRState.toH_apply]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]
  abel

/-- Symmetry preservation for `fsdaStep`. -/
theorem fsdaStep_isSymmFactors {s : BandedLRState N ma₁ ma₂ mg mh} (hs : s.IsSymmFactors)
    (huGH : IsUnit (1 + s.dG * s.dH)) (huCap : IsUnit (1 + fsdaThetaBlk s * fsdaKBlk s)) :
    (fsdaStep s).IsSymmFactors := by
  have huHG : IsUnit (1 + s.dH * s.dG) := (Matrix.isUnit_one_add_mul_iff s.dG s.dH).mp huGH
  have hdGHG : (fsdaDGHG s.dG s.dH).IsSymm := by
    rw [fsdaDGHG_apply]; exact isSymm_inv_one_add_mul_mul hs.1 hs.2.1 huGH
  have hdHGH : (fsdaDHGH s.dG s.dH).IsSymm := by
    rw [fsdaDHGH_apply]; exact isSymm_inv_one_add_mul_mul hs.2.1 hs.1 huHG
  have hKGHG := fsdaKGHG_isSymm hs huGH huCap
  have hKHGH := fsdaKHGH_isSymm hs huGH huCap
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fsdaStep_dG, fsdaDAGHG_apply]
    exact hs.1.add (isSymm_cong hdGHG s.dA)
  · rw [fsdaStep_dH, fsdaDAtHGH_apply]
    exact hs.2.1.add (isSymm_cong_right hdHGH s.dA)
  · rw [fsdaStep_kG, fsdaStepKG]
    have hKA : (fsdaKAGHGAT s).IsSymm := by
      rw [fsdaKAGHGAT, fsdaKAGHG, fsdaTheta2A_def]
      have h1 : s.kA * (s.l2Aᵀ * fsdaDGHG s.dG s.dH * s.l2A) * s.kAᵀ =
          (s.kA * s.l2Aᵀ) * fsdaDGHG s.dG s.dH * (s.kA * s.l2Aᵀ)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have h2 : -s.kA * finFromCols (fsdaTheta2AG s) (fsdaTheta2AH s) * fsdaKGHG s *
          (finFromCols (fsdaTheta2AG s) (fsdaTheta2AH s))ᵀ * s.kAᵀ =
          -((s.kA * finFromCols (fsdaTheta2AG s) (fsdaTheta2AH s)) * fsdaKGHG s *
            (s.kA * finFromCols (fsdaTheta2AG s) (fsdaTheta2AH s))ᵀ) := by
        simp only [Matrix.neg_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, h2]
      exact (isSymm_cong hdGHG (s.kA * s.l2Aᵀ)).add (isSymm_cong hKGHG _).neg
    have htl : (finFromBlocks (finFromBlocks s.kG 0 0 (fsdaKAGHGAT s))
        (finFromRows 0 (fsdaKAGHG s)) (finFromCols 0 (fsdaKAGHG s)ᵀ) (-fsdaKGHG s)).IsSymm := by
      have htr : (finFromRows (0 : Matrix (Fin mg) (Fin (mg + mh)) ℝ) (fsdaKAGHG s))ᵀ =
          finFromCols 0 (fsdaKAGHG s)ᵀ := by
        rw [finFromRows_transpose, Matrix.transpose_zero]
      rw [← htr]
      exact finFromBlocks_isSymm (finFromBlocks_isSymm hs.2.2.1 hKA) hKGHG.neg
    have htr2 : (finFromRows (finFromRows (0 : Matrix (Fin mg) (Fin ma₂) ℝ) s.kA)
        (0 : Matrix (Fin (mg + mh)) (Fin ma₂) ℝ))ᵀ =
        finFromCols (finFromCols 0 s.kAᵀ) 0 := by
      simp only [finFromRows_transpose, Matrix.transpose_zero]
    rw [← htr2]
    exact finFromBlocks_isSymm htl Matrix.isSymm_zero
  · rw [fsdaStep_kH, fsdaStepKH]
    have hKA : (fsdaKATHGHA s).IsSymm := by
      rw [fsdaKATHGHA, fsdaKATHGH, fsdaTheta1A_def]
      have h1 : s.kAᵀ * (s.l1Aᵀ * fsdaDHGH s.dG s.dH * s.l1A) * s.kA =
          (s.kAᵀ * s.l1Aᵀ) * fsdaDHGH s.dG s.dH * (s.kAᵀ * s.l1Aᵀ)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have h2 : -s.kAᵀ * finFromCols (fsdaTheta1AH s) (fsdaTheta1AG s) * fsdaKHGH s *
          (finFromCols (fsdaTheta1AH s) (fsdaTheta1AG s))ᵀ * s.kA =
          -((s.kAᵀ * finFromCols (fsdaTheta1AH s) (fsdaTheta1AG s)) * fsdaKHGH s *
            (s.kAᵀ * finFromCols (fsdaTheta1AH s) (fsdaTheta1AG s))ᵀ) := by
        simp only [Matrix.neg_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      rw [h1, h2]
      exact (isSymm_cong hdHGH (s.kAᵀ * s.l1Aᵀ)).add (isSymm_cong hKHGH _).neg
    have htl : (finFromBlocks (finFromBlocks s.kH 0 0 (fsdaKATHGHA s))
        (finFromRows 0 (fsdaKATHGH s)) (finFromCols 0 (fsdaKATHGH s)ᵀ) (-fsdaKHGH s)).IsSymm := by
      have htr : (finFromRows (0 : Matrix (Fin mh) (Fin (mh + mg)) ℝ) (fsdaKATHGH s))ᵀ =
          finFromCols 0 (fsdaKATHGH s)ᵀ := by
        rw [finFromRows_transpose, Matrix.transpose_zero]
      rw [← htr]
      exact finFromBlocks_isSymm (finFromBlocks_isSymm hs.2.2.2 hKA) hKHGH.neg
    have htr2 : (finFromRows (finFromRows (0 : Matrix (Fin mh) (Fin ma₁) ℝ) s.kAᵀ)
        (0 : Matrix (Fin (mh + mg)) (Fin ma₁) ℝ))ᵀ =
        finFromCols (finFromCols 0 s.kA) 0 := by
      simp only [finFromRows_transpose, Matrix.transpose_zero, Matrix.transpose_transpose]
    rw [← htr2]
    exact finFromBlocks_isSymm htl Matrix.isSymm_zero

/-- Positivity-driven reconstruction and preservation for `fsdaStep`. -/
theorem fsdaStep_eq_sdaNext_of_posSemidef {s : BandedLRState N ma₁ ma₂ mg mh}
    (hs : s.IsSymmFactors) (hdG : s.dG.PosSemidef) (hdH : s.dH.PosSemidef)
    (hG : s.toG.PosSemidef) (hH : s.toH.PosSemidef) :
    let s' := fsdaStep s
    s'.toA = sdaNextA s.toA s.toG s.toH ∧
      s'.toG = sdaNextG s.toA s.toG s.toH ∧
      s'.toH = sdaNextH s.toA s.toG s.toH ∧
      s'.IsSymmFactors ∧
      s'.dG.PosSemidef ∧ s'.dH.PosSemidef ∧ s'.toG.PosSemidef ∧ s'.toH.PosSemidef := by
  have huGH := isUnit_one_add_mul_of_posSemidef hdG hdH
  have huCap := fsda_isUnit_capacitance_of_posSemidef hdG hdH hG hH
  have hA := fsdaStep_toA hs huGH huCap
  have hG' := fsdaStep_toG hs huGH huCap
  have hH' := fsdaStep_toH hs huGH huCap
  have hS := fsdaStep_isSymmFactors hs huGH huCap
  have hd := fsdaBandedStep_eq_sda_of_posSemidef s.dA hdG hdH
  have hdG' : (fsdaStep s).dG.PosSemidef := by
    have := congrArg (fun x => x.2.1) hd
    rw [fsdaBandedStep_def, sdaNextG_apply] at this
    change (fsdaStep s).dG = sdaNextG s.dA s.dG s.dH at this
    rw [this]; exact sdaNextG_posSemidef s.dA hdG hdH
  have hdH' : (fsdaStep s).dH.PosSemidef := by
    have := congrArg (fun x => x.2.2) hd
    rw [fsdaBandedStep_def, sdaNextH_apply] at this
    change (fsdaStep s).dH = sdaNextH s.dA s.dG s.dH at this
    rw [this]; exact sdaNextH_posSemidef s.dA hdG hdH
  refine ⟨hA, hG', hH', hS, hdG', hdH', ?_, ?_⟩
  · rw [hG']; exact sdaNextG_posSemidef s.toA hG hH
  · rw [hH']; exact sdaNextH_posSemidef s.toA hG hH

end StepGeneral

section Sequence

variable {N ma : ℕ}

/-- Low-rank dimensions `(ma₁, ma₂, mg, mh)` at step `k` of the FSDA sequence. -/
def fsdaDims (ma : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (ma, ma, 0, 0)
  | 1 => (ma + ma, ma + ma, ma + ma, ma + ma)
  | k + 2 =>
    let d := fsdaDims ma (k + 1)
    (d.1 + (d.2.2.1 + d.2.2.2) + d.1,
     d.2.1 + (d.2.2.2 + d.2.2.1) + d.2.1,
     d.2.2.1 + d.1 + (d.2.2.1 + d.2.2.2) + d.2.1,
     d.2.2.2 + d.2.1 + (d.2.2.2 + d.2.2.1) + d.1)

/-- Dependent sequence of FSDA factored states `fsdaStateSeq init k` for `k : ℕ`. -/
noncomputable def fsdaStateSeq (init : BandedLRInit N ma) :
    ∀ k : ℕ, let d := fsdaDims ma k; BandedLRState N d.1 d.2.1 d.2.2.1 d.2.2.2
  | 0 => init.toState
  | 1 => fsdaStepOne init
  | k + 2 => fsdaStep (fsdaStateSeq init (k + 1))

/-- Full induction equivalence: for every `k : ℕ`, `fsdaStateSeq init k` reconstructs `sdaSeq`
and its banded part matches `fsdaBandedSeq` whenever `init.dG0` and `init.dH0` are PSD. -/
theorem fsdaStateSeq_eq_sdaSeq_of_posSemidef {init : BandedLRInit N ma}
    (hdG : init.dG0.PosSemidef) (hdH : init.dH0.PosSemidef) :
    ∀ k : ℕ,
      let sk := fsdaStateSeq init k
      let sda := sdaSeq init.toA init.toG init.toH k
      let bd := fsdaBandedSeq init.dA0 init.dG0 init.dH0 k
      sk.toA = sda.1 ∧ sk.toG = sda.2.1 ∧ sk.toH = sda.2.2 ∧
        sk.dA = bd.1 ∧ sk.dG = bd.2.1 ∧ sk.dH = bd.2.2 ∧
        sk.IsSymmFactors ∧
        sk.dG.PosSemidef ∧ sk.dH.PosSemidef ∧ sk.toG.PosSemidef ∧ sk.toH.PosSemidef := by
  intro k
  induction k with
  | zero =>
    have hS : init.toState.IsSymmFactors :=
      ⟨init.dG0_isSymm, init.dH0_isSymm, Matrix.isSymm_zero, Matrix.isSymm_zero⟩
    have hg0 : init.toState.toG = init.dG0 :=
      (BandedLRInit.toState_toG init).trans (BandedLRInit.toG_apply init)
    have hh0 : init.toState.toH = init.dH0 :=
      (BandedLRInit.toState_toH init).trans (BandedLRInit.toH_apply init)
    refine ⟨?_, ?_, ?_, rfl, rfl, rfl, hS, hdG, hdH, ?_, ?_⟩
    · exact BandedLRInit.toState_toA init
    · exact BandedLRInit.toState_toG init
    · exact BandedLRInit.toState_toH init
    · change init.toState.toG.PosSemidef; rw [hg0]; exact hdG
    · change init.toState.toH.PosSemidef; rw [hh0]; exact hdH
  | succ k ih =>
    cases k with
    | zero =>
      have h1 := fsdaStepOne_eq_sdaNext_of_posSemidef hdG hdH
      rcases h1 with ⟨hA, hG, hH, hS, hdG1, hdH1, hG1, hH1⟩
      refine ⟨hA, hG, hH, rfl, rfl, rfl, hS, hdG1, hdH1, hG1, hH1⟩
    | succ k =>
      rcases ih with ⟨hA, hG, hH, hdA, hdG_eq, hdH_eq, hS, hdGk, hdHk, hGk, hHk⟩
      have hstep := fsdaStep_eq_sdaNext_of_posSemidef hS hdGk hdHk hGk hHk
      rcases hstep with ⟨hA', hG', hH', hS', hdG', hdH', hG'', hH''⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hS', hdG', hdH', hG'', hH''⟩
      · rw [fsdaStateSeq, sdaSeq_succ]; dsimp only; rw [← hA, ← hG, ← hH]; exact hA'
      · rw [fsdaStateSeq, sdaSeq_succ]; dsimp only; rw [← hA, ← hG, ← hH]; exact hG'
      · rw [fsdaStateSeq, sdaSeq_succ]; dsimp only; rw [← hA, ← hG, ← hH]; exact hH'
      · rw [fsdaStateSeq, fsdaStep_dA, fsdaBandedSeq_succ, fsdaBandedStep_def, hdA, hdG_eq, hdH_eq]
      · rw [fsdaStateSeq, fsdaStep_dG, fsdaBandedSeq_succ, fsdaBandedStep_def, hdA, hdG_eq, hdH_eq]
      · rw [fsdaStateSeq, fsdaStep_dH, fsdaBandedSeq_succ, fsdaBandedStep_def, hdA, hdG_eq, hdH_eq]

end Sequence

/-! ### 5. Non-Degenerate `Fin 4` Witness Instantiations -/

section WitnessInstantiation
private theorem finFourWitness_psd :
    finFourWitnessInit.dG0.PosSemidef ∧ finFourWitnessInit.dH0.PosSemidef := by
  have hw := finFourWitnessInit_nondegenerate
  exact ⟨by rw [← BandedLRInit.toG_apply]; exact hw.2.1.posSemidef,
    by rw [← BandedLRInit.toH_apply]; exact hw.2.2.1.posSemidef⟩

/-- Concrete step-1 (`k = 1`) FSDA verification on `finFourWitnessInit`. -/
theorem finFourWitness_fsdaStepOne :
    let s1 := fsdaStepOne finFourWitnessInit
    s1.toA = sdaNextA finFourWitnessInit.toA finFourWitnessInit.toG finFourWitnessInit.toH ∧
      s1.toG = sdaNextG finFourWitnessInit.toA finFourWitnessInit.toG finFourWitnessInit.toH ∧
      s1.toH = sdaNextH finFourWitnessInit.toA finFourWitnessInit.toG finFourWitnessInit.toH ∧
      s1.IsSymmFactors := by
  rcases finFourWitness_psd with ⟨hdG, hdH⟩
  rcases fsdaStepOne_eq_sdaNext_of_posSemidef hdG hdH with ⟨hA, hG, hH, hS, _⟩
  exact ⟨hA, hG, hH, hS⟩

/-- Concrete step-2 (`k = 2`) FSDA verification on `finFourWitnessInit`. -/
theorem finFourWitness_fsdaStepTwo :
    let s2 := fsdaStep (fsdaStepOne finFourWitnessInit)
    let sda2 := sdaSeq finFourWitnessInit.toA finFourWitnessInit.toG finFourWitnessInit.toH 2
    s2.toA = sda2.1 ∧ s2.toG = sda2.2.1 ∧ s2.toH = sda2.2.2 ∧ s2.IsSymmFactors := by
  rcases finFourWitness_psd with ⟨hdG, hdH⟩
  rcases fsdaStateSeq_eq_sdaSeq_of_posSemidef hdG hdH 2 with ⟨hA, hG, hH, _, _, _, hS, _⟩
  exact ⟨hA, hG, hH, hS⟩

/-- Full sequence verification on `finFourWitnessInit` for all `k : ℕ`. -/
theorem finFourWitness_fsdaStateSeq (k : ℕ) :
    let sk := fsdaStateSeq finFourWitnessInit k
    let sda := sdaSeq finFourWitnessInit.toA finFourWitnessInit.toG finFourWitnessInit.toH k
    sk.toA = sda.1 ∧ sk.toG = sda.2.1 ∧ sk.toH = sda.2.2 ∧ sk.IsSymmFactors := by
  rcases finFourWitness_psd with ⟨hdG, hdH⟩
  rcases fsdaStateSeq_eq_sdaSeq_of_posSemidef hdG hdH k with ⟨hA, hG, hH, _, _, _, hS, _⟩
  exact ⟨hA, hG, hH, hS⟩

end WitnessInstantiation

end Papers.arxiv_2107_11708

end
