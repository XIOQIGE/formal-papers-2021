module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Towards a Singular Value
   Decomposition and spectral theory for all rings", arXiv:2112.10247,
   https://arxiv.org/abs/2112.10247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Direct-Sum Matrix Monoids over Rings (`arXiv:2112.10247`, §§1–2)

This module formalizes the three direct-sum matrix monoids of Ran Gutin,
*"Towards a Singular Value Decomposition and spectral theory for all rings"*
(`arXiv:2112.10247v1`, `svds_via_monoids.tex`):

1. `Mat R`: all finite-dimensional matrices over `R` of arbitrary dimensions `rows × cols`
   (including `0` rows or `0` columns) under block direct sum `⊕` (`AddMonoid (Mat R)`), together
   with the degenerate matrices `0_{1,0}` (`Mat.zeroOneZero`), `0_{0,1}` (`Mat.zeroZeroOne`), and
   `1 × 1` matrices `[x]` (`Mat.singleton x`).
2. `Sq R`: all finite-dimensional square matrices over a ring `R` under block direct sum `⊕`
   (`AddMonoid (Sq R)`).
3. `Herm R`: all finite-dimensional self-adjoint (`matrixᴴ = matrix`) square matrices over a
   `*-ring` `R` under block direct sum `⊕` (`AddMonoid (Herm R)`).

## Main declarations

- `Papers.arxiv_2112_10247.castMatrix`
- `Papers.arxiv_2112_10247.blockDiagMat`
- `Papers.arxiv_2112_10247.Mat`, `Papers.arxiv_2112_10247.Mat.zeroOneZero`,
  `Papers.arxiv_2112_10247.Mat.zeroZeroOne`, `Papers.arxiv_2112_10247.Mat.singleton`
- `Papers.arxiv_2112_10247.Sq`, `Papers.arxiv_2112_10247.Sq.singleton`
- `Papers.arxiv_2112_10247.Herm`, `Papers.arxiv_2112_10247.Herm.singleton`

## Source correspondence

- §1.2 (`svds_via_monoids.tex:115-139`): `Mat.zeroOneZero`, `Mat.zeroZeroOne`,
  `Mat.add_zeroZeroOne_padding`, `Mat.add_zeroOneZero_padding`.
- §2 (`svds_via_monoids.tex:210-225`): `Mat`, `Sq`, `Herm`, `instAddMonoidMat`,
  `instAddMonoidSq`, `instAddMonoidHerm`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_10247

open Matrix

universe u v

/-! ### 1. Reindexing and Block Direct-Sum Helpers -/

/-- Reindexing a matrix along `Fin.cast` on rows and columns. -/
@[expose]
def castMatrix {R : Type u} {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (Fin m₁) (Fin n₁) R) : Matrix (Fin m₂) (Fin n₂) R :=
  A.submatrix (Fin.cast hm.symm) (Fin.cast hn.symm)

/-- Unfolding equation for `castMatrix`. -/
theorem castMatrix_def {R : Type u} {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (Fin m₁) (Fin n₁) R) :
    castMatrix hm hn A = A.submatrix (Fin.cast hm.symm) (Fin.cast hn.symm) :=
  rfl

@[simp]
theorem castMatrix_apply {R : Type u} {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (Fin m₁) (Fin n₁) R) (i : Fin m₂) (j : Fin n₂) :
    castMatrix hm hn A i j = A (Fin.cast hm.symm i) (Fin.cast hn.symm j) :=
  rfl

@[simp]
theorem castMatrix_rfl {R : Type u} {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    castMatrix rfl rfl A = A := by
  ext i j
  rfl

@[simp]
theorem castMatrix_castMatrix {R : Type u} {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (hm₁ : m₁ = m₂) (hm₂ : m₂ = m₃) (hn₁ : n₁ = n₂) (hn₂ : n₂ = n₃)
    (A : Matrix (Fin m₁) (Fin n₁) R) :
    castMatrix hm₂ hn₂ (castMatrix hm₁ hn₁ A) =
      castMatrix (hm₁.trans hm₂) (hn₁.trans hn₂) A := by
  ext i j
  rfl

@[simp]
theorem castMatrix_zero {R : Type u} [Zero R] {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) :
    castMatrix hm hn (0 : Matrix (Fin m₁) (Fin n₁) R) = 0 := by
  ext i j
  rfl

@[simp]
theorem castMatrix_one {R : Type u} [Zero R] [One R] {n₁ n₂ : ℕ} (hn : n₁ = n₂) :
    castMatrix hn hn (1 : Matrix (Fin n₁) (Fin n₁) R) = 1 := by
  subst hn
  exact castMatrix_rfl 1

/-- Reindexing distributes over matrix multiplication. -/
theorem castMatrix_mul {R : Type u} [NonUnitalNonAssocSemiring R]
    {m₁ m₂ k₁ k₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (A : Matrix (Fin m₁) (Fin k₁) R) (B : Matrix (Fin k₁) (Fin n₁) R) :
    castMatrix hm hn (A * B) = castMatrix hm hk A * castMatrix hk hn B := by
  subst hm hk hn
  rfl

/-- Reindexing commutes with conjugate transpose. -/
theorem castMatrix_conjTranspose {R : Type u} [Star R] {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (A : Matrix (Fin m₁) (Fin n₁) R) :
    (castMatrix hm hn A)ᴴ = castMatrix hn hm Aᴴ := by
  subst hm hn
  rfl

/-- Reindexing commutes with matrix transpose. -/
theorem castMatrix_transpose {R : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (A : Matrix (Fin m₁) (Fin n₁) R) :
    (castMatrix hm hn A)ᵀ = castMatrix hn hm Aᵀ := by
  subst hm hn
  rfl

/-- Direct sum `A ⊕ B` of an `m₁ × n₁` matrix `A` and an `m₂ × n₂` matrix `B`, realized as
a `(m₁ + m₂) × (n₁ + n₂)` matrix by reindexing `Matrix.fromBlocks A 0 0 B` along
`finSumFinEquiv`. -/
@[expose]
def blockDiagMat {R : Type u} [Zero R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

/-- Unfolding equation for `blockDiagMat`. -/
theorem blockDiagMat_def {R : Type u} [Zero R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    blockDiagMat A B =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B) :=
  rfl

@[simp]
theorem blockDiagMat_apply_natAdd_natAdd {R : Type u} [Zero R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (i : Fin m₂) (j : Fin n₂) :
    blockDiagMat A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [blockDiagMat, finSumFinEquiv_symm_apply_natAdd]

@[simp]
theorem blockDiagMat_apply_castAdd_castAdd {R : Type u} [Zero R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (i : Fin m₁) (j : Fin n₁) :
    blockDiagMat A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [blockDiagMat, finSumFinEquiv_symm_apply_castAdd]

@[simp]
theorem blockDiagMat_apply_castAdd_natAdd {R : Type u} [Zero R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (i : Fin m₁) (j : Fin n₂) :
    blockDiagMat A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [blockDiagMat, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

@[simp]
theorem blockDiagMat_apply_natAdd_castAdd {R : Type u} [Zero R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (i : Fin m₂) (j : Fin n₁) :
    blockDiagMat A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [blockDiagMat, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

@[simp]
theorem blockDiagMat_one {R : Type u} [Zero R] [One R] (n₁ n₂ : ℕ) :
    blockDiagMat (1 : Matrix (Fin n₁) (Fin n₁) R) (1 : Matrix (Fin n₂) (Fin n₂) R) = 1 := by
  dsimp [blockDiagMat]
  rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Block direct sum distributes over matrix multiplication of compatible dimensions. -/
theorem blockDiagMat_mul {R : Type u} [NonUnitalNonAssocSemiring R]
    {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin k₁) R) (A₂ : Matrix (Fin m₂) (Fin k₂) R)
    (B₁ : Matrix (Fin k₁) (Fin n₁) R) (B₂ : Matrix (Fin k₂) (Fin n₂) R) :
    blockDiagMat A₁ A₂ * blockDiagMat B₁ B₂ = blockDiagMat (A₁ * B₁) (A₂ * B₂) := by
  dsimp [blockDiagMat]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

/-- Conjugate transpose commutes with block direct sum. -/
theorem blockDiagMat_conjTranspose {R : Type u} [AddMonoid R] [StarAddMonoid R]
    {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    (blockDiagMat A B)ᴴ = blockDiagMat Aᴴ Bᴴ := by
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨i, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨j, rfl⟩
  cases i <;> cases j <;> simp [blockDiagMat]

/-- Matrix transpose commutes with block direct sum. -/
theorem blockDiagMat_transpose {R : Type u} [Zero R]
    {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    (blockDiagMat A B)ᵀ = blockDiagMat Aᵀ Bᵀ := by
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨i, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨j, rfl⟩
  cases i <;> cases j <;> simp [blockDiagMat]

/-- Left identity law for `blockDiagMat` with the `0 × 0` matrix. -/
theorem blockDiagMat_empty_left {R : Type u} [Zero R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    blockDiagMat (0 : Matrix (Fin 0) (Fin 0) R) A =
      castMatrix (Nat.zero_add m).symm (Nat.zero_add n).symm A := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hi' :
      (⟨i, hi⟩ : Fin (0 + m)) = Fin.natAdd 0 ⟨i, Nat.lt_of_lt_of_eq hi (Nat.zero_add m)⟩ := by
    ext; simp
  have hj' :
      (⟨j, hj⟩ : Fin (0 + n)) = Fin.natAdd 0 ⟨j, Nat.lt_of_lt_of_eq hj (Nat.zero_add n)⟩ := by
    ext; simp
  simp only [castMatrix_apply]
  conv_lhs => rw [hi', hj', blockDiagMat_apply_natAdd_natAdd]
  rfl

/-- Right identity law for `blockDiagMat` with the `0 × 0` matrix. -/
theorem blockDiagMat_empty_right {R : Type u} [Zero R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    blockDiagMat A (0 : Matrix (Fin 0) (Fin 0) R) =
      castMatrix (Nat.add_zero m).symm (Nat.add_zero n).symm A := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hi' : (⟨i, hi⟩ : Fin (m + 0)) = Fin.castAdd 0 ⟨i, hi⟩ := rfl
  have hj' : (⟨j, hj⟩ : Fin (n + 0)) = Fin.castAdd 0 ⟨j, hj⟩ := rfl
  simp only [castMatrix_apply]
  conv_lhs => rw [hi', hj', blockDiagMat_apply_castAdd_castAdd]
  rfl

private lemma fin_add_assoc_cases {a b c : ℕ} (i : Fin (a + (b + c))) :
    (∃ i₁ : Fin a,
      i = Fin.castAdd (b + c) i₁ ∧
        Fin.cast (Nat.add_assoc a b c).symm i = Fin.castAdd c (Fin.castAdd b i₁)) ∨
    (∃ i₂ : Fin b,
      i = Fin.natAdd a (Fin.castAdd c i₂) ∧
        Fin.cast (Nat.add_assoc a b c).symm i = Fin.castAdd c (Fin.natAdd a i₂)) ∨
    (∃ i₃ : Fin c,
      i = Fin.natAdd a (Fin.natAdd b i₃) ∧
        Fin.cast (Nat.add_assoc a b c).symm i = Fin.natAdd (a + b) i₃) := by
  rcases i with ⟨i, hi⟩
  by_cases h₁ : i < a
  · left
    exact ⟨⟨i, h₁⟩, rfl, rfl⟩
  · by_cases h₂ : i - a < b
    · right; left
      refine ⟨⟨i - a, h₂⟩, ?_, ?_⟩
      · ext; dsimp [Fin.natAdd, Fin.castAdd]; omega
      · ext; dsimp [Fin.natAdd, Fin.castAdd]; omega
    · right; right
      have h₃ : i - a - b < c := by omega
      refine ⟨⟨i - a - b, h₃⟩, ?_, ?_⟩
      · ext; dsimp [Fin.natAdd]; omega
      · ext; dsimp [Fin.natAdd]; omega

/-- Associativity of `blockDiagMat` up to `Nat.add_assoc` dimension reindexing. -/
theorem blockDiagMat_assoc {R : Type u} [Zero R] {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (C : Matrix (Fin m₃) (Fin n₃) R) :
    castMatrix (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
      (blockDiagMat (blockDiagMat A B) C) = blockDiagMat A (blockDiagMat B C) := by
  ext i j
  simp only [castMatrix_apply]
  rcases fin_add_assoc_cases i with ⟨i₁, hiR, hiL⟩ | ⟨i₂, hiR, hiL⟩ | ⟨i₃, hiR, hiL⟩ <;>
    rcases fin_add_assoc_cases j with ⟨j₁, hjR, hjL⟩ | ⟨j₂, hjR, hjL⟩ | ⟨j₃, hjR, hjL⟩ <;>
    rw [hiL, hjL, hiR, hjR] <;> simp

/-! ### 2. The Monoids `Mat(R, *)`, `Sq(R)`, and `Herm(R, *)` -/

/-- A finite-dimensional matrix over `R` of arbitrary dimensions `rows × cols` (including `0` rows
or `0` columns). -/
structure Mat (R : Type u) where
  /-- Number of rows (`m ∈ ℕ`). -/
  rows : ℕ
  /-- Number of columns (`n ∈ ℕ`). -/
  cols : ℕ
  /-- The underlying `rows × cols` matrix over `R`. -/
  matrix : Matrix (Fin rows) (Fin cols) R

/-- Equality characterization for `Mat R` via dimension equalities and `castMatrix`. -/
theorem Mat.ext_iff' {R : Type u} {A B : Mat R} :
    A = B ↔ ∃ (hr : A.rows = B.rows) (hc : A.cols = B.cols),
      castMatrix hr hc A.matrix = B.matrix := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, castMatrix_rfl _⟩
  · rintro ⟨hr, hc, hmat⟩
    cases A
    cases B
    dsimp at hr hc hmat
    subst hr hc
    simpa using hmat

/-- Extensionality lemma for `Mat R`. -/
@[ext (iff := false)]
theorem Mat.ext {R : Type u} {A B : Mat R}
    (hr : A.rows = B.rows) (hc : A.cols = B.cols)
    (hmat : castMatrix hr hc A.matrix = B.matrix) : A = B :=
  Mat.ext_iff'.mpr ⟨hr, hc, hmat⟩

/-- The `0 × 0` empty matrix, serving as the identity element of `Mat R` under direct sum. -/
@[expose]
def Mat.empty (R : Type u) : Mat R :=
  ⟨0, 0, fun i ↦ Fin.elim0 i⟩

/-- Direct sum `A ⊕ B` in `Mat R`. -/
@[expose]
def Mat.directSum {R : Type u} [Zero R] (A B : Mat R) : Mat R where
  rows := A.rows + B.rows
  cols := A.cols + B.cols
  matrix := blockDiagMat A.matrix B.matrix

/-- Zero instance on `Mat R` given by the `0 × 0` empty matrix. -/
instance instZeroMat (R : Type u) : Zero (Mat R) :=
  ⟨Mat.empty R⟩

/-- Addition instance on `Mat R` given by block direct sum. -/
instance instAddMat {R : Type u} [Zero R] : Add (Mat R) :=
  ⟨Mat.directSum⟩

@[simp]
theorem Mat.zero_rows (R : Type u) : (0 : Mat R).rows = 0 := rfl

@[simp]
theorem Mat.zero_cols (R : Type u) : (0 : Mat R).cols = 0 := rfl

@[simp]
theorem Mat.add_rows {R : Type u} [Zero R] (A B : Mat R) :
    (A + B).rows = A.rows + B.rows := rfl

@[simp]
theorem Mat.add_cols {R : Type u} [Zero R] (A B : Mat R) :
    (A + B).cols = A.cols + B.cols := rfl

@[simp]
theorem Mat.add_matrix {R : Type u} [Zero R] (A B : Mat R) :
    (A + B).matrix = blockDiagMat A.matrix B.matrix := rfl

/-- Direct-sum additive monoid structure on `Mat R`. -/
instance instAddMonoidMat {R : Type u} [Zero R] : AddMonoid (Mat R) where
  zero := 0
  add := (· + ·)
  add_assoc A B C :=
    Mat.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
      (blockDiagMat_assoc A.matrix B.matrix C.matrix)
  zero_add A := by
    refine Mat.ext (Nat.zero_add _) (Nat.zero_add _) ?_
    have h0 : (0 : Mat R).matrix = (0 : Matrix (Fin 0) (Fin 0) R) := by
      ext i; exact Fin.elim0 i
    change castMatrix (Nat.zero_add A.rows) (Nat.zero_add A.cols)
      (blockDiagMat (0 : Mat R).matrix A.matrix) = A.matrix
    rw [h0, blockDiagMat_empty_left, castMatrix_castMatrix, castMatrix_rfl]
  add_zero A := by
    refine Mat.ext (Nat.add_zero _) (Nat.add_zero _) ?_
    have h0 : (0 : Mat R).matrix = (0 : Matrix (Fin 0) (Fin 0) R) := by
      ext i; exact Fin.elim0 i
    change castMatrix (Nat.add_zero A.rows) (Nat.add_zero A.cols)
      (blockDiagMat A.matrix (0 : Mat R).matrix) = A.matrix
    rw [h0, blockDiagMat_empty_right, castMatrix_castMatrix, castMatrix_rfl]
  nsmul := nsmulRec

/-- The unique `1 × 0` degenerate matrix `0_{1,0}`. -/
@[expose]
def Mat.zeroOneZero (R : Type u) : Mat R :=
  ⟨1, 0, fun _ j ↦ Fin.elim0 j⟩

/-- The unique `0 × 1` degenerate matrix `0_{0,1}`. -/
@[expose]
def Mat.zeroZeroOne (R : Type u) : Mat R :=
  ⟨0, 1, fun i _ ↦ Fin.elim0 i⟩

/-- The `1 × 1` matrix `[x]` with single entry `x`. -/
@[expose]
def Mat.singleton {R : Type u} (x : R) : Mat R :=
  ⟨1, 1, fun _ _ ↦ x⟩

@[simp]
theorem Mat.zeroOneZero_rows (R : Type u) : (Mat.zeroOneZero R).rows = 1 := rfl

@[simp]
theorem Mat.zeroOneZero_cols (R : Type u) : (Mat.zeroOneZero R).cols = 0 := rfl

@[simp]
theorem Mat.zeroZeroOne_rows (R : Type u) : (Mat.zeroZeroOne R).rows = 0 := rfl

@[simp]
theorem Mat.zeroZeroOne_cols (R : Type u) : (Mat.zeroZeroOne R).cols = 1 := rfl

@[simp]
theorem Mat.singleton_rows {R : Type u} (x : R) : (Mat.singleton x).rows = 1 := rfl

@[simp]
theorem Mat.singleton_cols {R : Type u} (x : R) : (Mat.singleton x).cols = 1 := rfl

@[simp]
theorem Mat.singleton_matrix_apply {R : Type u} (x : R) (i j : Fin 1) :
    (Mat.singleton x).matrix i j = x := rfl

/-- Direct sum `K ⊕ 0_{0,1}` has the same number of rows as `K`, one additional zero column, and
agrees with `K` on the first `K.cols` columns. -/
theorem Mat.add_zeroZeroOne_padding {R : Type u} [Zero R] (K : Mat R) :
    (K + Mat.zeroZeroOne R).rows = K.rows ∧
      (K + Mat.zeroZeroOne R).cols = K.cols + 1 ∧
      (∀ (i : Fin K.rows) (j : Fin K.cols),
        (K + Mat.zeroZeroOne R).matrix (Fin.castAdd 0 i) (Fin.castAdd 1 j) = K.matrix i j) ∧
      (∀ (i : Fin K.rows),
        (K + Mat.zeroZeroOne R).matrix
          (Fin.castAdd 0 i) (Fin.natAdd K.cols ⟨0, Nat.zero_lt_one⟩) = 0) := by
  refine ⟨Nat.add_zero K.rows, rfl, ?_, ?_⟩
  · intro i j
    exact blockDiagMat_apply_castAdd_castAdd K.matrix (Mat.zeroZeroOne R).matrix i j
  · intro i
    exact blockDiagMat_apply_castAdd_natAdd
      K.matrix (Mat.zeroZeroOne R).matrix i ⟨0, Nat.zero_lt_one⟩

/-- Direct sum `K ⊕ 0_{1,0}` has one additional zero row, the same number of columns as `K`, and
agrees with `K` on the first `K.rows` rows. -/
theorem Mat.add_zeroOneZero_padding {R : Type u} [Zero R] (K : Mat R) :
    (K + Mat.zeroOneZero R).rows = K.rows + 1 ∧
      (K + Mat.zeroOneZero R).cols = K.cols ∧
      (∀ (i : Fin K.rows) (j : Fin K.cols),
        (K + Mat.zeroOneZero R).matrix (Fin.castAdd 1 i) (Fin.castAdd 0 j) = K.matrix i j) ∧
      (∀ (j : Fin K.cols),
        (K + Mat.zeroOneZero R).matrix
          (Fin.natAdd K.rows ⟨0, Nat.zero_lt_one⟩) (Fin.castAdd 0 j) = 0) := by
  refine ⟨rfl, Nat.add_zero K.cols, ?_, ?_⟩
  · intro i j
    exact blockDiagMat_apply_castAdd_castAdd K.matrix (Mat.zeroOneZero R).matrix i j
  · intro j
    exact blockDiagMat_apply_natAdd_castAdd
      K.matrix (Mat.zeroOneZero R).matrix ⟨0, Nat.zero_lt_one⟩ j

/-- A finite-dimensional square matrix over `R` of dimension `dim × dim` (including `0 × 0`). -/
structure Sq (R : Type u) where
  /-- Dimension `n ∈ ℕ` of the square matrix. -/
  dim : ℕ
  /-- The underlying `dim × dim` matrix over `R`. -/
  matrix : Matrix (Fin dim) (Fin dim) R

/-- Equality characterization for `Sq R` via dimension equality and `castMatrix`. -/
theorem Sq.ext_iff' {R : Type u} {A B : Sq R} :
    A = B ↔ ∃ h : A.dim = B.dim, castMatrix h h A.matrix = B.matrix := by
  constructor
  · rintro rfl
    exact ⟨rfl, castMatrix_rfl _⟩
  · rintro ⟨h, hmat⟩
    cases A
    cases B
    dsimp at h hmat
    subst h
    simpa using hmat

/-- Extensionality lemma for `Sq R`. -/
@[ext (iff := false)]
theorem Sq.ext {R : Type u} {A B : Sq R} (h : A.dim = B.dim)
    (hmat : castMatrix h h A.matrix = B.matrix) : A = B :=
  Sq.ext_iff'.mpr ⟨h, hmat⟩

/-- The `0 × 0` empty square matrix. -/
@[expose]
def Sq.empty (R : Type u) : Sq R :=
  ⟨0, fun i ↦ Fin.elim0 i⟩

/-- Direct sum `A ⊕ B` in `Sq R`. -/
@[expose]
def Sq.directSum {R : Type u} [Zero R] (A B : Sq R) : Sq R where
  dim := A.dim + B.dim
  matrix := blockDiagMat A.matrix B.matrix

/-- Zero instance on `Sq R` given by the `0 × 0` empty square matrix. -/
instance instZeroSq (R : Type u) : Zero (Sq R) :=
  ⟨Sq.empty R⟩

/-- Addition instance on `Sq R` given by block direct sum. -/
instance instAddSq {R : Type u} [Zero R] : Add (Sq R) :=
  ⟨Sq.directSum⟩

@[simp]
theorem Sq.zero_dim (R : Type u) : (0 : Sq R).dim = 0 := rfl

@[simp]
theorem Sq.add_dim {R : Type u} [Zero R] (A B : Sq R) :
    (A + B).dim = A.dim + B.dim := rfl

@[simp]
theorem Sq.add_matrix {R : Type u} [Zero R] (A B : Sq R) :
    (A + B).matrix = blockDiagMat A.matrix B.matrix := rfl

/-- Direct-sum additive monoid structure on `Sq R`. -/
instance instAddMonoidSq {R : Type u} [Zero R] : AddMonoid (Sq R) where
  zero := 0
  add := (· + ·)
  add_assoc A B C :=
    Sq.ext (Nat.add_assoc _ _ _) (blockDiagMat_assoc A.matrix B.matrix C.matrix)
  zero_add A := by
    refine Sq.ext (Nat.zero_add _) ?_
    have h0 : (0 : Sq R).matrix = (0 : Matrix (Fin 0) (Fin 0) R) := by
      ext i; exact Fin.elim0 i
    change castMatrix (Nat.zero_add A.dim) (Nat.zero_add A.dim)
      (blockDiagMat (0 : Sq R).matrix A.matrix) = A.matrix
    rw [h0, blockDiagMat_empty_left, castMatrix_castMatrix, castMatrix_rfl]
  add_zero A := by
    refine Sq.ext (Nat.add_zero _) ?_
    have h0 : (0 : Sq R).matrix = (0 : Matrix (Fin 0) (Fin 0) R) := by
      ext i; exact Fin.elim0 i
    change castMatrix (Nat.add_zero A.dim) (Nat.add_zero A.dim)
      (blockDiagMat A.matrix (0 : Sq R).matrix) = A.matrix
    rw [h0, blockDiagMat_empty_right, castMatrix_castMatrix, castMatrix_rfl]
  nsmul := nsmulRec

/-- The `1 × 1` square matrix `[x]`. -/
@[expose]
def Sq.singleton {R : Type u} (x : R) : Sq R :=
  ⟨1, fun _ _ ↦ x⟩

/-- Canonical submonoid inclusion `Sq(R) →+ Mat(R)`. -/
@[expose]
def Sq.toMat {R : Type u} [Zero R] : Sq R →+ Mat R where
  toFun A := ⟨A.dim, A.dim, A.matrix⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A finite-dimensional self-adjoint (`matrixᴴ = matrix`) square matrix over a `*-ring` `R`. -/
structure Herm (R : Type u) [Star R] extends Sq R where
  /-- Self-adjointness (`matrixᴴ = matrix`). -/
  isHermitian : matrix.IsHermitian

/-- Equality of elements of `Herm R` reduces to equality of the underlying `Sq R` values. -/
theorem Herm.ext_iff' {R : Type u} [Star R] {A B : Herm R} :
    A = B ↔ A.toSq = B.toSq := by
  constructor
  · rintro rfl
    rfl
  · cases A
    cases B
    dsimp
    rintro rfl
    rfl

/-- Extensionality lemma for `Herm R`. -/
@[ext (iff := false)]
theorem Herm.ext {R : Type u} [Star R] {A B : Herm R} (h : A.dim = B.dim)
    (hmat : castMatrix h h A.matrix = B.matrix) : A = B :=
  Herm.ext_iff'.mpr (Sq.ext h hmat)

/-- The `0 × 0` empty self-adjoint matrix. -/
@[expose]
def Herm.empty (R : Type u) [Star R] : Herm R where
  toSq := Sq.empty R
  isHermitian := by
    ext i
    exact Fin.elim0 i

/-- Direct sum `A ⊕ B` in `Herm R`. -/
@[expose]
def Herm.directSum {R : Type u} [AddMonoid R] [StarAddMonoid R] (A B : Herm R) : Herm R where
  toSq := A.toSq + B.toSq
  isHermitian := by
    change (blockDiagMat A.matrix B.matrix)ᴴ = blockDiagMat A.matrix B.matrix
    rw [blockDiagMat_conjTranspose, A.isHermitian.eq, B.isHermitian.eq]

/-- Zero instance on `Herm R` given by the `0 × 0` empty self-adjoint matrix. -/
instance instZeroHerm (R : Type u) [Star R] : Zero (Herm R) :=
  ⟨Herm.empty R⟩

/-- Addition instance on `Herm R` given by block direct sum. -/
instance instAddHerm {R : Type u} [AddMonoid R] [StarAddMonoid R] : Add (Herm R) :=
  ⟨Herm.directSum⟩

@[simp]
theorem Herm.zero_toSq (R : Type u) [Star R] : (0 : Herm R).toSq = 0 := rfl

@[simp]
theorem Herm.add_toSq {R : Type u} [AddMonoid R] [StarAddMonoid R] (A B : Herm R) :
    (A + B).toSq = A.toSq + B.toSq := rfl

@[simp]
theorem Herm.zero_dim (R : Type u) [Star R] :
    (0 : Herm R).dim = 0 := rfl

@[simp]
theorem Herm.add_dim {R : Type u} [AddMonoid R] [StarAddMonoid R] (A B : Herm R) :
    (A + B).dim = A.dim + B.dim := rfl

@[simp]
theorem Herm.add_matrix {R : Type u} [AddMonoid R] [StarAddMonoid R] (A B : Herm R) :
    (A + B).matrix = blockDiagMat A.matrix B.matrix := rfl

/-- Direct-sum additive monoid structure on `Herm R`. -/
instance instAddMonoidHerm {R : Type u} [AddMonoid R] [StarAddMonoid R] : AddMonoid (Herm R) where
  zero := 0
  add := (· + ·)
  add_assoc A B C := Herm.ext_iff'.mpr (add_assoc A.toSq B.toSq C.toSq)
  zero_add A := Herm.ext_iff'.mpr (zero_add A.toSq)
  add_zero A := Herm.ext_iff'.mpr (add_zero A.toSq)
  nsmul := nsmulRec

/-- The `1 × 1` self-adjoint matrix `[x]` for a self-adjoint scalar `star x = x`. -/
@[expose]
def Herm.singleton {R : Type u} [Star R] (x : R) (hx : star x = x) : Herm R where
  toSq := Sq.singleton x
  isHermitian := by
    ext i j
    exact hx

/-- Canonical submonoid inclusion `Herm(R, *) →+ Sq(R)`. -/
@[expose]
def Herm.toSqHom {R : Type u} [AddMonoid R] [StarAddMonoid R] : Herm R →+ Sq R where
  toFun A := A.toSq
  map_zero' := rfl
  map_add' _ _ := rfl

end Papers.arxiv_2112_10247
