/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Sho Suda, Akane Urano,
   "Mutually orthogonal Sudoku Latin squares and their graphs", arXiv:2111.04992,
   https://arxiv.org/abs/2111.04992, DOI: https://doi.org/10.1007/s00373-023-02718-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Sudoku Latin Squares, Permutation Matrices, and Block-Permutational Structure

This module formalizes Section 3.1 (`\subsection{Mutually orthogonal Sudoku Latin squares and
some properties}`) of `arXiv:2111.04992` (S. Kubota, S. Suda, and A. Urano, *Mutually orthogonal
Sudoku Latin squares and their graphs*):

1. **Permutation matrices and all-ones matrices (`Matrix`)**: `IsPermMatrix`, closure under
   identity, transpose, multiplication, inverse (`inv_eq_transpose`), and Kronecker product,
   commutation with `allOnes` (`J`), and `map_eq_inv_mul_mul_iff_blockComparisonMatrix_eq_kronecker`
   (`\label{lem:adj2}`): for `q × r` matrices `M, M'` with distinct entries and permutation
   matrices `P, Q`, `M' = P⁻¹ M Q` holds if and only if the block comparison matrix equals `P ⊗ₖ Q`.
2. **Row/column block decompositions and Sudoku Latin squares (`LatinSquare`)**:
   `sudokuRowEquiv`, `sudokuColEquiv`, `sudokuBlock`, `IsSudokuPartition`, `IsSudoku`,
   `IsBlockPermutationalPartition`, `IsBlockPermutational`, isotopism transfer (`reindexSudoku`),
   and transpose invariance (`IsSudoku.transpose`, `IsBlockPermutational.transpose`).
3. **Order-9 Sudoku example**: `orderNineSudoku`, `isSudoku_orderNineSudoku`, and
   `isBlockPermutational_orderNineSudoku`.

## Main declarations

- `IsPermMatrix`, `IsPermMatrix.mul_transpose`,
  `IsPermMatrix.inv_eq_transpose`, `IsPermMatrix.kronecker`,
  `allOnes`, `IsPermMatrix.commute_allOnes`,
  `IsPermMatrix.commute_kronecker_blockKernel`: permutation matrices and all-ones API.
- `blockComparisonMatrix`,
  `map_eq_inv_mul_mul_iff_blockComparisonMatrix_eq_kronecker`:
  block comparison Kronecker equivalence (`\label{lem:adj2}`).
- `sudokuRowEquiv`, `sudokuColEquiv`, `sudokuBlockOf`,
  `sudokuBlock`: row/column block decompositions and subarrays.
- `IsSudokuPartition`, `IsSudoku`,
  `IsBlockPermutationalPartition`, `IsBlockPermutational`,
  `finRealSymbol`: Sudoku and block-permutational Latin square predicates.
- `reindexSudoku`, `sudokuTranspose`, `isSudoku_of_one_right`,
  `isBlockPermutational_of_one_right`, `isSudoku_of_one_left`,
  `isBlockPermutational_of_one_left`: isotopisms, transposes, and `(q, 1)`/`(1, r)`
  seeds.
- `orderNineTable`, `orderNineSudoku`,
  `isSudoku_orderNineSudoku`, `isBlockPermutational_orderNineSudoku`:
  explicit order-9 Sudoku Latin square of type `(3, 3)`.

## Source correspondence

Corresponds to `main.tex`, Section 3.1:
- Sudoku Latin square of type `(q, r)` (`main.tex:203-210`): `IsSudoku`,
  `IsSudokuPartition`.
- Order-9 type-`(3, 3)` example (`main.tex:213-229`): `orderNineSudoku`,
  `isSudoku_orderNineSudoku`.
- Block-permutational Sudoku Latin square (`main.tex:232-235`):
  `IsBlockPermutational`, `IsBlockPermutationalPartition`.
- Block comparison Kronecker lemma (`\label{lem:adj2}`, `main.tex:237-253`):
  `blockComparisonMatrix`,
  `map_eq_inv_mul_mul_iff_blockComparisonMatrix_eq_kronecker`.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2111_04992

open Equiv.Perm Matrix LatinSquare

/-! ### 1. Permutation Matrices, All-Ones Matrices, and Block Comparisons -/

section PermMatrix

variable {α β R : Type*}

/-- A square matrix `P : Matrix α α R` is a permutation matrix if it equals `σ.permMatrix R` for
some permutation `σ : Equiv.Perm α`. -/
def IsPermMatrix [DecidableEq α] [Zero R] [One R] (P : Matrix α α R) : Prop :=
  ∃ σ : Equiv.Perm α, P = σ.permMatrix R

/-- Definitional expansion of `IsPermMatrix`. -/
theorem isPermMatrix_def [DecidableEq α] [Zero R] [One R] (P : Matrix α α R) :
    IsPermMatrix P ↔ ∃ σ : Equiv.Perm α, P = σ.permMatrix R := Iff.rfl

@[simp, grind =]
theorem isPermMatrix_iff [DecidableEq α] [Zero R] [One R] (P : Matrix α α R) :
    IsPermMatrix P ↔ ∃ σ : Equiv.Perm α, P = σ.permMatrix R := Iff.rfl

/-- Every permutation `σ` yields a permutation matrix `σ.permMatrix R`. -/
theorem isPermMatrix_permMatrix [DecidableEq α] [Zero R] [One R] (σ : Equiv.Perm α) :
    IsPermMatrix (σ.permMatrix R) := ⟨σ, rfl⟩

/-- The identity matrix is a permutation matrix. -/
theorem isPermMatrix_one [DecidableEq α] [Zero R] [One R] :
    IsPermMatrix (1 : Matrix α α R) := ⟨1, permMatrix_one.symm⟩

/-- The transpose of a permutation matrix is a permutation matrix. -/
theorem IsPermMatrix.transpose [DecidableEq α] [Zero R] [One R] {P : Matrix α α R}
    (hP : IsPermMatrix P) : IsPermMatrix Pᵀ := by
  obtain ⟨σ, rfl⟩ := hP
  exact ⟨σ⁻¹, transpose_permMatrix σ⟩

/-- The product of two permutation matrices is a permutation matrix. -/
theorem IsPermMatrix.mul [Fintype α] [DecidableEq α] [NonAssocSemiring R] {P Q : Matrix α α R}
    (hP : IsPermMatrix P) (hQ : IsPermMatrix Q) : IsPermMatrix (P * Q) := by
  obtain ⟨σ, rfl⟩ := hP; obtain ⟨τ, rfl⟩ := hQ
  exact ⟨τ * σ, (permMatrix_mul τ σ).symm⟩

/-- Any finite permutation matrix satisfies `P * Pᵀ = 1`. -/
theorem IsPermMatrix.mul_transpose [Fintype α] [DecidableEq α] [NonAssocSemiring R]
    {P : Matrix α α R} (hP : IsPermMatrix P) : P * Pᵀ = 1 := by
  obtain ⟨σ, rfl⟩ := hP
  rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Any finite permutation matrix satisfies `Pᵀ * P = 1`. -/
theorem IsPermMatrix.transpose_mul [Fintype α] [DecidableEq α] [NonAssocSemiring R]
    {P : Matrix α α R} (hP : IsPermMatrix P) : Pᵀ * P = 1 := by
  obtain ⟨σ, rfl⟩ := hP
  rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- Any finite permutation matrix over a commutative ring is a matrix unit. -/
theorem IsPermMatrix.isUnit [Fintype α] [DecidableEq α] [CommRing R] {P : Matrix α α R}
    (hP : IsPermMatrix P) : IsUnit P :=
  ⟨⟨P, Pᵀ, hP.mul_transpose, hP.transpose_mul⟩, rfl⟩

/-- The inverse of a finite permutation matrix over a commutative ring equals its transpose. -/
theorem IsPermMatrix.inv_eq_transpose [Fintype α] [DecidableEq α] [CommRing R] {P : Matrix α α R}
    (hP : IsPermMatrix P) : P⁻¹ = Pᵀ :=
  Matrix.inv_eq_right_inv hP.mul_transpose

/-- The Kronecker product of two permutation matrices is a permutation matrix. -/
theorem IsPermMatrix.kronecker [DecidableEq α] [DecidableEq β] [MonoidWithZero R]
    {P : Matrix α α R} {Q : Matrix β β R} (hP : IsPermMatrix P) (hQ : IsPermMatrix Q) :
    IsPermMatrix (P ⊗ₖ Q) := by
  obtain ⟨σ, rfl⟩ := hP; obtain ⟨τ, rfl⟩ := hQ
  refine ⟨σ.prodCongr τ, ?_⟩
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply, Option.mem_def,
    Option.some.injEq, Equiv.prodCongr_apply]
  by_cases h₁ : σ i₁ = j₁ <;> by_cases h₂ : τ i₂ = j₂ <;> simp [h₁, h₂]

/-- All-ones square matrix of order `α` over `R`. -/
def allOnes (α R : Type*) [One R] : Matrix α α R :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `allOnes`. -/
theorem allOnes_def (α R : Type*) [One R] :
    allOnes α R = Matrix.of fun _ _ ↦ (1 : R) := rfl

@[simp, grind =]
theorem allOnes_apply [One R] (i j : α) : allOnes α R i j = 1 := rfl

@[simp]
theorem transpose_allOnes [One R] : (allOnes α R)ᵀ = allOnes α R := rfl

/-- Squaring `allOnes α R` scales it by `Fintype.card α`. -/
theorem allOnes_mul_allOnes [Fintype α] [NonAssocSemiring R] :
    allOnes α R * allOnes α R = (Fintype.card α : R) • allOnes α R := by
  ext i j; simp [Matrix.mul_apply]

/-- The Kronecker product of two all-ones matrices is the product all-ones matrix. -/
theorem allOnes_kronecker_allOnes [MulOneClass R] :
    allOnes α R ⊗ₖ allOnes β R = allOnes (α × β) R := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

/-- Multiplying `allOnes` on the left by a permutation matrix leaves `allOnes` unchanged. -/
theorem IsPermMatrix.mul_allOnes [Fintype α] [DecidableEq α] [Semiring R] {P : Matrix α α R}
    (hP : IsPermMatrix P) : P * allOnes α R = allOnes α R := by
  obtain ⟨σ, rfl⟩ := hP
  ext i j
  rw [Matrix.mul_apply]
  simp only [allOnes_apply, mul_one, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ (σ i)) h

/-- Multiplying `allOnes` on the right by a permutation matrix leaves `allOnes` unchanged. -/
theorem IsPermMatrix.allOnes_mul [Fintype α] [DecidableEq α] [Semiring R] {P : Matrix α α R}
    (hP : IsPermMatrix P) : allOnes α R * P = allOnes α R := by
  have hT := congrArg Matrix.transpose hP.transpose.mul_allOnes
  ext i j
  have hij := congrArg (fun M : Matrix α α R ↦ M i j) hT
  simpa [Matrix.mul_apply] using hij

/-- Every permutation matrix commutes with `allOnes`. -/
theorem IsPermMatrix.commute_allOnes [Fintype α] [DecidableEq α] [Semiring R] {P : Matrix α α R}
    (hP : IsPermMatrix P) : Commute P (allOnes α R) :=
  hP.mul_allOnes.trans hP.allOnes_mul.symm

/-- `P ⊗ₖ Q` commutes with `allOnes α R ⊗ₖ 1` whenever `P` is a permutation matrix. -/
theorem IsPermMatrix.commute_kronecker_allOnes_left [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [CommSemiring R] {P : Matrix α α R} (Q : Matrix β β R) (hP : IsPermMatrix P) :
    Commute (P ⊗ₖ Q) (allOnes α R ⊗ₖ (1 : Matrix β β R)) := by
  rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hP.mul_allOnes, hP.allOnes_mul, mul_one, one_mul]

/-- `P ⊗ₖ Q` commutes with `1 ⊗ₖ allOnes β R` whenever `Q` is a permutation matrix. -/
theorem IsPermMatrix.commute_kronecker_allOnes_right [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [CommSemiring R] (P : Matrix α α R) {Q : Matrix β β R} (hQ : IsPermMatrix Q) :
    Commute (P ⊗ₖ Q) ((1 : Matrix α α R) ⊗ₖ allOnes β R) := by
  rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hQ.mul_allOnes, hQ.allOnes_mul, mul_one, one_mul]

/-- `P ⊗ₖ Q` commutes with `(allOnes α R - 1) ⊗ₖ (allOnes β R - 1)` when `P, Q` are permutation
matrices. -/
theorem IsPermMatrix.commute_kronecker_blockKernel [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [CommRing R] {P : Matrix α α R} {Q : Matrix β β R}
    (hP : IsPermMatrix P) (hQ : IsPermMatrix Q) :
    Commute (P ⊗ₖ Q) ((allOnes α R - 1) ⊗ₖ (allOnes β R - 1)) := by
  rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    hP.mul_allOnes, hP.allOnes_mul, hQ.mul_allOnes, hQ.allOnes_mul]

end PermMatrix

section BlockComparison

variable {α : Type*} {q r : ℕ}

/-- The `(q * r) × (q * r)` `(0, 1)`-matrix indexed by `Fin q × Fin r` whose `((i, j), (i', j'))`
entry is `1` if and only if `M i j = M' i' j'`. -/
def blockComparisonMatrix [DecidableEq α] (M M' : Matrix (Fin q) (Fin r) α) :
    Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ :=
  Matrix.of fun u v ↦ if M u.1 u.2 = M' v.1 v.2 then 1 else 0

/-- Definitional expansion of `blockComparisonMatrix`. -/
theorem blockComparisonMatrix_def [DecidableEq α] (M M' : Matrix (Fin q) (Fin r) α) :
    blockComparisonMatrix M M' = Matrix.of fun u v ↦ if M u.1 u.2 = M' v.1 v.2 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem blockComparisonMatrix_apply [DecidableEq α] (M M' : Matrix (Fin q) (Fin r) α)
    (u v : Fin q × Fin r) :
    blockComparisonMatrix M M' u v = if M u.1 u.2 = M' v.1 v.2 then 1 else 0 := rfl

private lemma Matrix.permMatrix_inv_mul_mul_apply {R : Type*} [Fintype (Fin q)] [Fintype (Fin r)]
    [CommRing R] (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)) (N : Matrix (Fin q) (Fin r) R)
    (i' : Fin q) (j' : Fin r) :
    ((σ.permMatrix R)⁻¹ * N * (τ.permMatrix R)) i' j' = N (σ⁻¹ i') (τ⁻¹ j') := by
  rw [(isPermMatrix_permMatrix σ).inv_eq_transpose, transpose_permMatrix, Matrix.mul_assoc,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- **Block comparison Kronecker equivalence** (`\label{lem:adj2}`): for `q × r` matrices `M, M'`
with distinct entries embedded via an injective map `f : α → ℝ` and permutation matrices `P, Q`,
`M'.map f = P⁻¹ * M.map f * Q` holds if and only if `blockComparisonMatrix M M' = P ⊗ₖ Q`. -/
theorem map_eq_inv_mul_mul_iff_blockComparisonMatrix_eq_kronecker [DecidableEq α]
    {M M' : Matrix (Fin q) (Fin r) α} (hM : Function.Injective (Function.uncurry M))
    {f : α → ℝ} (hf : Function.Injective f) {P : Matrix (Fin q) (Fin q) ℝ}
    {Q : Matrix (Fin r) (Fin r) ℝ} (hP : IsPermMatrix P) (hQ : IsPermMatrix Q) :
    M'.map f = P⁻¹ * M.map f * Q ↔ blockComparisonMatrix M M' = P ⊗ₖ Q := by
  obtain ⟨σ, rfl⟩ := hP
  obtain ⟨τ, rfl⟩ := hQ
  have hinv : ∀ (i' : Fin q) (j' : Fin r),
      ((σ.permMatrix ℝ)⁻¹ * M.map f * τ.permMatrix ℝ) i' j' = f (M (σ.symm i') (τ.symm j')) :=
    fun i' j' ↦ Matrix.permMatrix_inv_mul_mul_apply σ τ (M.map f) i' j'
  have hkron : ∀ (i i' : Fin q) (j j' : Fin r),
      (σ.permMatrix ℝ ⊗ₖ τ.permMatrix ℝ) (i, j) (i', j') =
        if i = σ.symm i' ∧ j = τ.symm j' then (1 : ℝ) else 0 := fun i i' j j' ↦ by
    simp only [Matrix.kroneckerMap_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def,
      Option.some.injEq, ← σ.eq_symm_apply, ← τ.eq_symm_apply]
    by_cases hi : i = σ.symm i' <;> by_cases hj : j = τ.symm j' <;> simp [hi, hj]
  constructor
  · intro h
    ext ⟨i, j⟩ ⟨i', j'⟩
    rw [blockComparisonMatrix_apply, hkron]
    have hij' : f (M' i' j') = f (M (σ.symm i') (τ.symm j')) := by
      have h1 := congrArg (fun N : Matrix (Fin q) (Fin r) ℝ ↦ N i' j') h
      simpa only [Matrix.map_apply, hinv i' j'] using h1
    have hM' : M' i' j' = M (σ.symm i') (τ.symm j') := hf hij'
    have hiff : M i j = M' i' j' ↔ i = σ.symm i' ∧ j = τ.symm j' := by
      rw [hM']
      exact ⟨fun heq ↦ Prod.ext_iff.mp (hM (show Function.uncurry M (i, j) =
          Function.uncurry M (σ.symm i', τ.symm j') from heq)),
        by rintro ⟨rfl, rfl⟩; rfl⟩
    by_cases hc : i = σ.symm i' ∧ j = τ.symm j'
    · rcases hc with ⟨rfl, rfl⟩
      simp [hM']
    · simp [hc, mt hiff.mp hc]
  · intro h
    ext i' j'
    rw [Matrix.map_apply, hinv]
    have h1 := congrArg (fun N : Matrix (Fin q × Fin r) (Fin q × Fin r) ℝ ↦
      N (σ.symm i', τ.symm j') (i', j')) h
    rw [blockComparisonMatrix_apply, hkron] at h1
    simp only [and_self, ↓reduceIte] at h1
    have heq : M (σ.symm i') (τ.symm j') = M' i' j' := by
      by_contra hne
      simp [hne] at h1
    rw [heq]

end BlockComparison

/-! ### 2. Sudoku Latin Squares of Type `(q, r)` and Block-Permutational Structure -/

section SudokuDefs

/-- Row-block equivalence `Fin r × Fin q ≃ Fin (q * r)` sending `(i, k)` to `i * q + k`
(identifying the `i`-th row-block of height `q`). -/
def sudokuRowEquiv (q r : ℕ) : Fin r × Fin q ≃ Fin (q * r) where
  toFun x :=
    ⟨x.2.val + q * x.1.val,
      calc
        x.2.val + q * x.1.val + 1 = x.1.val * q + x.2.val + 1 := by ac_rfl
        _ ≤ x.1.val * q + q := Nat.add_le_add_left x.2.isLt _
        _ = (x.1.val + 1) * q := (Nat.succ_mul _ _).symm
        _ ≤ r * q := Nat.mul_le_mul_right _ x.1.isLt
        _ = q * r := mul_comm r q⟩
  invFun u :=
    (⟨u.val / q, Nat.div_lt_of_lt_mul u.isLt⟩,
     ⟨u.val % q, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hq ↦
        Nat.not_lt_zero u.val (by simpa [hq] using u.isLt))⟩)
  left_inv x := by
    have hq : 0 < q := Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero x.2.val (h ▸ x.2.isLt)
    ext
    · dsimp only
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt x.2.isLt, Nat.zero_add]
    · dsimp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt]
  right_inv u := Fin.ext (Nat.mod_add_div u.val q)

/-- Definitional expansion of `sudokuRowEquiv`. -/
theorem sudokuRowEquiv_def (q r : ℕ) (p : Fin r × Fin q) :
    (sudokuRowEquiv q r p).val = p.2.val + q * p.1.val := rfl

@[simp, grind =]
theorem sudokuRowEquiv_val (q r : ℕ) (p : Fin r × Fin q) :
    (sudokuRowEquiv q r p).val = p.2.val + q * p.1.val := rfl

/-- Column-block equivalence `Fin q × Fin r ≃ Fin (q * r)` sending `(j, l)` to `j * r + l`
(identifying the `j`-th column-block of width `r`). -/
def sudokuColEquiv (q r : ℕ) : Fin q × Fin r ≃ Fin (q * r) :=
  finProdFinEquiv

/-- Definitional expansion of `sudokuColEquiv`. -/
theorem sudokuColEquiv_def (q r : ℕ) :
    sudokuColEquiv q r = finProdFinEquiv := rfl

@[simp, grind =]
theorem sudokuColEquiv_val (q r : ℕ) (p : Fin q × Fin r) :
    (sudokuColEquiv q r p).val = p.2.val + r * p.1.val := rfl

/-- The `(i, j)`-block subarray `L[i, j]` (`i : Fin r`, `j : Fin q`) of a Latin square `L` on
`α` with respect to explicit row-block partition `eRow : Fin r × Fin q ≃ α` and column-block
partition `eCol : Fin q × Fin r ≃ α`. -/
def sudokuBlockOf {α : Type*} {q r : ℕ} (L : LatinSquare α) (eRow : Fin r × Fin q ≃ α)
    (eCol : Fin q × Fin r ≃ α) (i : Fin r) (j : Fin q) : Matrix (Fin q) (Fin r) α :=
  Matrix.of fun k l ↦ L (eRow (i, k)) (eCol (j, l))

/-- Definitional expansion of `sudokuBlockOf`. -/
theorem sudokuBlockOf_def {α : Type*} {q r : ℕ} (L : LatinSquare α) (eRow : Fin r × Fin q ≃ α)
    (eCol : Fin q × Fin r ≃ α) (i : Fin r) (j : Fin q) :
    (sudokuBlockOf L) eRow eCol i j = Matrix.of fun k l ↦ L (eRow (i, k)) (eCol (j, l)) := rfl

@[simp, grind =]
theorem sudokuBlockOf_apply {α : Type*} {q r : ℕ} (L : LatinSquare α) (eRow : Fin r × Fin q ≃ α)
    (eCol : Fin q × Fin r ≃ α) (i : Fin r) (j : Fin q) (k : Fin q) (l : Fin r) :
    (sudokuBlockOf L) eRow eCol i j k l = L (eRow (i, k)) (eCol (j, l)) := rfl

/-- The `(i, j)`-block subarray `L[i, j]` (`i : Fin r`, `j : Fin q`) of a Latin square `L` on
`Fin (q * r)` of type `(q, r)`. -/
def sudokuBlock {q r : ℕ} (L : LatinSquare (Fin (q * r))) (i : Fin r) (j : Fin q) :
    Matrix (Fin q) (Fin r) (Fin (q * r)) :=
  (sudokuBlockOf L) (sudokuRowEquiv q r) (sudokuColEquiv q r) i j

/-- Definitional expansion of `sudokuBlock`. -/
theorem sudokuBlock_def {q r : ℕ} (L : LatinSquare (Fin (q * r))) (i : Fin r) (j : Fin q) :
    (sudokuBlock L) i j = (sudokuBlockOf L) (sudokuRowEquiv q r) (sudokuColEquiv q r) i j := rfl

@[simp, grind =]
theorem sudokuBlock_apply {q r : ℕ} (L : LatinSquare (Fin (q * r))) (i : Fin r) (j : Fin q)
    (k : Fin q) (l : Fin r) :
    (sudokuBlock L) i j k l = L (sudokuRowEquiv q r (i, k)) (sudokuColEquiv q r (j, l)) := rfl

/-- A Latin square `L` on `α` is a **Sudoku Latin square of type `(q, r)`** with respect to
row/column block partitions `eRow : Fin r × Fin q ≃ α` and `eCol : Fin q × Fin r ≃ α` if every
`(i, j)`-block contains every symbol of `α` exactly once. -/
def IsSudokuPartition {α : Type*} {q r : ℕ} (L : LatinSquare α) (eRow : Fin r × Fin q ≃ α)
    (eCol : Fin q × Fin r ≃ α) : Prop :=
  ∀ (i : Fin r) (j : Fin q), Function.Bijective (Function.uncurry ((sudokuBlockOf L) eRow eCol i j))

/-- Definitional expansion of `IsSudokuPartition`. -/
theorem isSudokuPartition_def {α : Type*} {q r : ℕ} (L : LatinSquare α)
    (eRow : Fin r × Fin q ≃ α) (eCol : Fin q × Fin r ≃ α) :
    (IsSudokuPartition L) eRow eCol ↔
      ∀ (i : Fin r) (j : Fin q),
        Function.Bijective (Function.uncurry ((sudokuBlockOf L) eRow eCol i j)) := Iff.rfl

@[simp, grind =]
theorem isSudokuPartition_iff {α : Type*} {q r : ℕ} (L : LatinSquare α)
    (eRow : Fin r × Fin q ≃ α) (eCol : Fin q × Fin r ≃ α) :
    (IsSudokuPartition L) eRow eCol ↔
      ∀ (i : Fin r) (j : Fin q),
        Function.Bijective (Function.uncurry ((sudokuBlockOf L) eRow eCol i j)) := Iff.rfl

theorem isSudokuPartition_iff_injective {α : Type*} [Finite α] {q r : ℕ}
    (hcard : Nat.card α = q * r) (L : LatinSquare α) (eRow : Fin r × Fin q ≃ α)
    (eCol : Fin q × Fin r ≃ α) :
    (IsSudokuPartition L) eRow eCol ↔
      ∀ (i : Fin r) (j : Fin q),
        Function.Injective (Function.uncurry ((sudokuBlockOf L) eRow eCol i j)) := by
  have : Fintype α := Fintype.ofFinite α
  have hcard' : Fintype.card (Fin q × Fin r) = Fintype.card α := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  exact forall₂_congr fun _ _ ↦ (Fintype.bijective_iff_injective_and_card _).trans
    (and_iff_left hcard')

/-- A Latin square `L` on `Fin (q * r)` is a **Sudoku Latin square of type `(q, r)`** if every
`(i, j)`-block (`i : Fin r`, `j : Fin q`) contains every symbol in `Fin (q * r)` exactly once. -/
def IsSudoku {q r : ℕ} (L : LatinSquare (Fin (q * r))) : Prop :=
  (IsSudokuPartition L) (sudokuRowEquiv q r) (sudokuColEquiv q r)

/-- Definitional expansion of `IsSudoku`. -/
theorem isSudoku_def {q r : ℕ} (L : LatinSquare (Fin (q * r))) :
    (IsSudoku L) ↔ (IsSudokuPartition L) (sudokuRowEquiv q r) (sudokuColEquiv q r) := Iff.rfl

@[simp, grind =]
theorem isSudoku_iff {q r : ℕ} (L : LatinSquare (Fin (q * r))) :
    (IsSudoku L) ↔
      ∀ (i : Fin r) (j : Fin q), Function.Bijective (Function.uncurry ((sudokuBlock L) i j)) :=
  Iff.rfl

theorem isSudoku_iff_injective {q r : ℕ} (L : LatinSquare (Fin (q * r))) :
    (IsSudoku L) ↔
      ∀ (i : Fin r) (j : Fin q), Function.Injective (Function.uncurry ((sudokuBlock L) i j)) :=
  isSudokuPartition_iff_injective (Nat.card_fin (q * r)) L (sudokuRowEquiv q r) (sudokuColEquiv q r)

/-- Every Sudoku block of a partition-Sudoku Latin square is injective. -/
theorem IsSudokuPartition.block_injective {α : Type*} {q r : ℕ} {L : LatinSquare α}
    {eRow : Fin r × Fin q ≃ α} {eCol : Fin q × Fin r ≃ α}
    (hL : (IsSudokuPartition L) eRow eCol) (i : Fin r) (j : Fin q) :
    Function.Injective (Function.uncurry ((sudokuBlockOf L) eRow eCol i j)) :=
  (hL i j).injective

/-- Every Sudoku block of a Sudoku Latin square is injective. -/
theorem IsSudoku.block_injective {q r : ℕ} {L : LatinSquare (Fin (q * r))}
    (hL : (IsSudoku L)) (i : Fin r) (j : Fin q) :
    Function.Injective (Function.uncurry ((sudokuBlock L) i j)) :=
  (hL i j).injective

/-- A Sudoku Latin square `L` on `α` (with partitions `eRow, eCol` and injective real symbol
coding `val : α → ℝ`) is **block-permutational** if every pair of blocks `L[i₁, j₁]` and
`L[i₂, j₂]` are related by `L[i₁, j₁] = P⁻¹ * L[i₂, j₂] * Q` for permutation matrices `P, Q`. -/
def IsBlockPermutationalPartition {α : Type*} {q r : ℕ} (L : LatinSquare α)
    (eRow : Fin r × Fin q ≃ α) (eCol : Fin q × Fin r ≃ α) (val : α → ℝ) : Prop :=
  ∀ (i₁ i₂ : Fin r) (j₁ j₂ : Fin q),
    ∃ (P : Matrix (Fin q) (Fin q) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ),
      IsPermMatrix P ∧ IsPermMatrix Q ∧
        ((sudokuBlockOf L) eRow eCol i₁ j₁).map val =
          P⁻¹ * ((sudokuBlockOf L) eRow eCol i₂ j₂).map val * Q

/-- Definitional expansion of `IsBlockPermutationalPartition`. -/
theorem isBlockPermutationalPartition_def {α : Type*} {q r : ℕ} (L : LatinSquare α)
    (eRow : Fin r × Fin q ≃ α) (eCol : Fin q × Fin r ≃ α) (val : α → ℝ) :
    (IsBlockPermutationalPartition L) eRow eCol val ↔
      ∀ (i₁ i₂ : Fin r) (j₁ j₂ : Fin q),
        ∃ (P : Matrix (Fin q) (Fin q) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ),
          IsPermMatrix P ∧ IsPermMatrix Q ∧
            ((sudokuBlockOf L) eRow eCol i₁ j₁).map val =
              P⁻¹ * ((sudokuBlockOf L) eRow eCol i₂ j₂).map val * Q := Iff.rfl

@[simp, grind =]
theorem isBlockPermutationalPartition_iff {α : Type*} {q r : ℕ} (L : LatinSquare α)
    (eRow : Fin r × Fin q ≃ α) (eCol : Fin q × Fin r ≃ α) (val : α → ℝ) :
    (IsBlockPermutationalPartition L) eRow eCol val ↔
      ∀ (i₁ i₂ : Fin r) (j₁ j₂ : Fin q),
        ∃ (P : Matrix (Fin q) (Fin q) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ),
          IsPermMatrix P ∧ IsPermMatrix Q ∧
            ((sudokuBlockOf L) eRow eCol i₁ j₁).map val =
              P⁻¹ * ((sudokuBlockOf L) eRow eCol i₂ j₂).map val * Q := Iff.rfl

/-- Canonical real symbol embedding `Fin n → ℝ` mapping `x` to `(x.val : ℝ) + 1`. -/
def finRealSymbol (n : ℕ) (x : Fin n) : ℝ := (x.val : ℝ) + 1

/-- The canonical real symbol embedding `finRealSymbol n` is injective. -/
theorem finRealSymbol_injective (n : ℕ) : Function.Injective (finRealSymbol n) := fun _ _ h ↦ by
  simp only [finRealSymbol, add_left_inj, Nat.cast_inj] at h
  exact Fin.ext h

/-- A Sudoku Latin square `L` on `Fin (q * r)` of type `(q, r)` is **block-permutational** if
every `(i, j)`-block satisfies `L[i, j] = P⁻¹ * L[0, 0] * Q` (equivalently any two blocks are
related by permutation matrices `P, Q`). -/
def IsBlockPermutational {q r : ℕ} (L : LatinSquare (Fin (q * r))) : Prop :=
  IsBlockPermutationalPartition L (sudokuRowEquiv q r) (sudokuColEquiv q r) (finRealSymbol (q * r))

/-- Definitional expansion of `IsBlockPermutational`. -/
theorem isBlockPermutational_def {q r : ℕ} (L : LatinSquare (Fin (q * r))) :
    (IsBlockPermutational L) ↔
      (IsBlockPermutationalPartition L) (sudokuRowEquiv q r) (sudokuColEquiv q r)
        (finRealSymbol (q * r)) := Iff.rfl

@[simp, grind =]
theorem isBlockPermutational_iff {q r : ℕ} (L : LatinSquare (Fin (q * r))) :
    (IsBlockPermutational L) ↔
      ∀ (i₁ i₂ : Fin r) (j₁ j₂ : Fin q),
        ∃ (P : Matrix (Fin q) (Fin q) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ),
          IsPermMatrix P ∧ IsPermMatrix Q ∧
            ((sudokuBlock L) i₁ j₁).map (finRealSymbol (q * r)) =
              P⁻¹ * ((sudokuBlock L) i₂ j₂).map (finRealSymbol (q * r)) * Q := Iff.rfl

/-- Permutation-based characterization of `IsBlockPermutationalPartition`. -/
theorem isBlockPermutationalPartition_iff_exists_perm {α : Type*} {q r : ℕ} (L : LatinSquare α)
    (eRow : Fin r × Fin q ≃ α) (eCol : Fin q × Fin r ≃ α) {val : α → ℝ}
    (hval : Function.Injective val) :
    (IsBlockPermutationalPartition L) eRow eCol val ↔
      ∀ (i₁ i₂ : Fin r) (j₁ j₂ : Fin q),
        ∃ (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)), ∀ k l,
          sudokuBlockOf L eRow eCol i₁ j₁ k l = sudokuBlockOf L eRow eCol i₂ j₂ (σ k) (τ l) := by
  constructor
  · intro h i₁ i₂ j₁ j₂
    obtain ⟨P, Q, ⟨σ, rfl⟩, ⟨τ, rfl⟩, hmat⟩ := h i₁ i₂ j₁ j₂
    refine ⟨σ⁻¹, τ⁻¹, fun k l ↦ hval ?_⟩
    have hkl := congrArg (fun M : Matrix (Fin q) (Fin r) ℝ ↦ M k l) hmat
    simpa only [Matrix.map_apply, Matrix.permMatrix_inv_mul_mul_apply] using hkl
  · intro h i₁ i₂ j₁ j₂
    obtain ⟨σ, τ, hkl⟩ := h i₁ i₂ j₁ j₂
    refine ⟨σ⁻¹.permMatrix ℝ, τ⁻¹.permMatrix ℝ, isPermMatrix_permMatrix _,
      isPermMatrix_permMatrix _, ?_⟩
    ext k l
    simp only [Matrix.map_apply, Matrix.permMatrix_inv_mul_mul_apply, inv_inv, hkl]

/-- Permutation-based characterization of `IsBlockPermutational`. -/
theorem isBlockPermutational_iff_exists_perm {q r : ℕ} (L : LatinSquare (Fin (q * r))) :
    (IsBlockPermutational L) ↔
      ∀ (i₁ i₂ : Fin r) (j₁ j₂ : Fin q),
        ∃ (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin r)), ∀ k l,
          (sudokuBlock L) i₁ j₁ k l = (sudokuBlock L) i₂ j₂ (σ k) (τ l) :=
  (isBlockPermutationalPartition_iff_exists_perm L) _ _ (finRealSymbol_injective (q * r))

/-- When `q, r ≠ 0`, `(IsBlockPermutational L)` holds iff every `(i, j)`-block is permutation-matrix
equivalent to `(sudokuBlock L) 0 0`. -/
theorem isBlockPermutational_iff_zero {q r : ℕ} [NeZero q] [NeZero r]
    (L : LatinSquare (Fin (q * r))) :
    (IsBlockPermutational L) ↔
      ∀ (i : Fin r) (j : Fin q),
        ∃ (P : Matrix (Fin q) (Fin q) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ),
          IsPermMatrix P ∧ IsPermMatrix Q ∧
            ((sudokuBlock L) i j).map (finRealSymbol (q * r)) =
              P⁻¹ * ((sudokuBlock L) 0 0).map (finRealSymbol (q * r)) * Q := by
  constructor
  · intro h i j
    have h' := (isBlockPermutational_iff_exists_perm L).mp h
    obtain ⟨σ, τ, hkl⟩ := h' i 0 j 0
    refine ⟨σ⁻¹.permMatrix ℝ, τ⁻¹.permMatrix ℝ, isPermMatrix_permMatrix _,
      isPermMatrix_permMatrix _, ?_⟩
    ext k l
    simp only [Matrix.map_apply, Matrix.permMatrix_inv_mul_mul_apply, inv_inv, hkl]
  · intro h
    rw [isBlockPermutational_iff]
    intro i₁ i₂ j₁ j₂
    obtain ⟨P₁, Q₁, ⟨σ₁, rfl⟩, ⟨τ₁, rfl⟩, h₁⟩ := h i₁ j₁
    obtain ⟨P₂, Q₂, ⟨σ₂, rfl⟩, ⟨τ₂, rfl⟩, h₂⟩ := h i₂ j₂
    refine ⟨(σ₁ * σ₂⁻¹).permMatrix ℝ, (τ₁ * τ₂⁻¹).permMatrix ℝ,
      isPermMatrix_permMatrix _, isPermMatrix_permMatrix _, ?_⟩
    ext k l
    have e₁ := congrArg (fun M : Matrix (Fin q) (Fin r) ℝ ↦ M k l) h₁
    have e₂ := congrArg (fun M : Matrix (Fin q) (Fin r) ℝ ↦ M (σ₂ (σ₁⁻¹ k)) (τ₂ (τ₁⁻¹ l))) h₂
    simp only [Matrix.map_apply, Matrix.permMatrix_inv_mul_mul_apply, _root_.mul_inv_rev,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply] at e₁ e₂ ⊢
    exact e₁.trans e₂.symm

end SudokuDefs

/-! ### 3. Isotopic Reindexing, Transpose, and Type `(q, 1)` / `(1, r)` Seeds -/

section TransferAndTranspose

/-- Reindex a Latin square `L` on `α` equipped with row/column block partitions `eRow, eCol` and
a symbol bijection `eSym : α ≃ Fin (q * r)` to a canonical Latin square on `Fin (q * r)`. -/
def reindexSudoku {α : Type*} {q r : ℕ} (L : LatinSquare α) (eRow : Fin r × Fin q ≃ α)
    (eCol : Fin q × Fin r ≃ α) (eSym : α ≃ Fin (q * r)) : LatinSquare (Fin (q * r)) where
  toFun u v := eSym (L (eRow ((sudokuRowEquiv q r).symm u)) (eCol ((sudokuColEquiv q r).symm v)))
  row_bijective _ :=
    eSym.bijective.comp ((L.row_bijective _).comp
      (eCol.bijective.comp (sudokuColEquiv q r).symm.bijective))
  col_bijective _ :=
    eSym.bijective.comp ((L.col_bijective _).comp
      (eRow.bijective.comp (sudokuRowEquiv q r).symm.bijective))

/-- Definitional expansion of `reindexSudoku`. -/
theorem reindexSudoku_def {α : Type*} {q r : ℕ} (L : LatinSquare α) (eRow : Fin r × Fin q ≃ α)
    (eCol : Fin q × Fin r ≃ α) (eSym : α ≃ Fin (q * r)) (u v : Fin (q * r)) :
    (reindexSudoku L eRow eCol eSym) u v =
      eSym (L (eRow ((sudokuRowEquiv q r).symm u)) (eCol ((sudokuColEquiv q r).symm v))) := rfl

@[simp, grind =]
theorem reindexSudoku_apply {α : Type*} {q r : ℕ} (L : LatinSquare α) (eRow : Fin r × Fin q ≃ α)
    (eCol : Fin q × Fin r ≃ α) (eSym : α ≃ Fin (q * r)) (u v : Fin (q * r)) :
    (reindexSudoku L eRow eCol eSym) u v =
      eSym (L (eRow ((sudokuRowEquiv q r).symm u)) (eCol ((sudokuColEquiv q r).symm v))) := rfl

/-- Evaluating a Sudoku block of a reindexed Latin square. -/
theorem sudokuBlock_reindexSudoku {α : Type*} {q r : ℕ} (L : LatinSquare α)
    (eRow : Fin r × Fin q ≃ α) (eCol : Fin q × Fin r ≃ α) (eSym : α ≃ Fin (q * r))
    (i : Fin r) (j : Fin q) (k : Fin q) (l : Fin r) :
    (sudokuBlock (reindexSudoku L eRow eCol eSym)) i j k l =
      eSym ((sudokuBlockOf L) eRow eCol i j k l) := by
  simp [sudokuBlock_apply, sudokuBlockOf_apply]

/-- `reindexSudoku` preserves the Sudoku property with respect to `(eRow, eCol)`. -/
theorem isSudoku_reindexSudoku_iff {α : Type*} {q r : ℕ} (L : LatinSquare α)
    (eRow : Fin r × Fin q ≃ α) (eCol : Fin q × Fin r ≃ α) (eSym : α ≃ Fin (q * r)) :
    (IsSudoku (reindexSudoku L eRow eCol eSym)) ↔ (IsSudokuPartition L) eRow eCol := by
  refine forall₂_congr fun i j ↦ ?_
  have hcomp : Function.uncurry ((sudokuBlock (reindexSudoku L eRow eCol eSym)) i j) =
      eSym ∘ Function.uncurry ((sudokuBlockOf L) eRow eCol i j) := by
    funext ⟨k, l⟩; exact sudokuBlock_reindexSudoku L eRow eCol eSym i j k l
  change Function.Bijective
    (Function.uncurry (sudokuBlock (reindexSudoku L eRow eCol eSym) i j)) ↔
    _
  rw [hcomp]
  exact ⟨fun h ↦ by simpa [← Function.comp_assoc] using eSym.symm.bijective.comp h,
    fun h ↦ eSym.bijective.comp h⟩

/-- `reindexSudoku` preserves the block-permutational property with respect to `(eRow, eCol)`. -/
theorem isBlockPermutational_reindexSudoku_iff {α : Type*} {q r : ℕ} (L : LatinSquare α)
    (eRow : Fin r × Fin q ≃ α) (eCol : Fin q × Fin r ≃ α) (eSym : α ≃ Fin (q * r))
    {val : α → ℝ} (hval : Function.Injective val) :
    (IsBlockPermutational (reindexSudoku L eRow eCol eSym)) ↔
      (IsBlockPermutationalPartition L) eRow eCol val := by
  rw [isBlockPermutational_iff_exists_perm,
    isBlockPermutationalPartition_iff_exists_perm _ _ _ hval]
  refine forall₄_congr fun _ _ _ _ ↦ exists₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp [eSym.apply_eq_iff_eq]

/-- `reindexSudoku` with common block partitions and arbitrary symbol bijections preserves mutual
orthogonality. -/
theorem orthogonal_reindexSudoku {α ι : Type*} {q r : ℕ} {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) (eRow : Fin r × Fin q ≃ α) (eCol : Fin q × Fin r ≃ α)
    (eSym : ι → (α ≃ Fin (q * r))) :
    AreMutuallyOrthogonal (fun m ↦ (reindexSudoku (L m) eRow eCol (eSym m))) := by
  intro m₁ m₂ hm
  have hcomp :
      (fun p : Fin (q * r) × Fin (q * r) ↦
          (reindexSudoku (L m₁) eRow eCol (eSym m₁) p.1 p.2,
            reindexSudoku (L m₂) eRow eCol (eSym m₂) p.1 p.2)) =
        ((eSym m₁).prodCongr (eSym m₂)) ∘
          (fun p : α × α ↦ (L m₁ p.1 p.2, L m₂ p.1 p.2)) ∘
          (((sudokuRowEquiv q r).symm.trans eRow).prodCongr
            ((sudokuColEquiv q r).symm.trans eCol)) := by
    ext ⟨u, v⟩ <;> rfl
  rw [orthogonal_iff, hcomp]
  exact ((eSym m₁).prodCongr (eSym m₂)).bijective.comp
    ((hL hm).comp (((sudokuRowEquiv q r).symm.trans eRow).prodCongr
      ((sudokuColEquiv q r).symm.trans eCol)).bijective)

/-- Canonical transpose of a Sudoku Latin square of type `(q, r)` to type `(r, q)`: swaps the
row and column arguments of `L` and reindexes `Fin (q * r)` to `Fin (r * q)`. -/
def sudokuTranspose {q r : ℕ} (L : LatinSquare (Fin (q * r))) : LatinSquare (Fin (r * q)) where
  toFun u v := Fin.cast (mul_comm q r) (L (Fin.cast (mul_comm r q) v) (Fin.cast (mul_comm r q) u))
  row_bijective _ :=
    (Fin.castOrderIso (mul_comm q r)).bijective.comp
      ((L.col_bijective _).comp (Fin.castOrderIso (mul_comm r q)).bijective)
  col_bijective _ :=
    (Fin.castOrderIso (mul_comm q r)).bijective.comp
      ((L.row_bijective _).comp (Fin.castOrderIso (mul_comm r q)).bijective)

/-- Definitional expansion of `sudokuTranspose`. -/
theorem sudokuTranspose_def {q r : ℕ} (L : LatinSquare (Fin (q * r))) (u v : Fin (r * q)) :
    (sudokuTranspose L) u v =
      Fin.cast (mul_comm q r) (L (Fin.cast (mul_comm r q) v) (Fin.cast (mul_comm r q) u)) := rfl

@[simp, grind =]
theorem sudokuTranspose_apply {q r : ℕ} (L : LatinSquare (Fin (q * r))) (u v : Fin (r * q)) :
    (sudokuTranspose L) u v =
      Fin.cast (mul_comm q r) (L (Fin.cast (mul_comm r q) v) (Fin.cast (mul_comm r q) u)) := rfl

/-- The `(i, j)`-block of `(sudokuTranspose L)` is the transpose of `(sudokuBlock L) j i`. -/
theorem sudokuBlock_sudokuTranspose {q r : ℕ} (L : LatinSquare (Fin (q * r)))
    (i : Fin q) (j : Fin r) (k : Fin r) (l : Fin q) :
    sudokuBlock (sudokuTranspose L) i j k l =
      Fin.cast (mul_comm q r) ((sudokuBlock L) j i l k) := by
  apply Fin.ext
  simp only [sudokuBlock_apply, sudokuTranspose_apply, Fin.val_cast]
  have h1 : Fin.cast (mul_comm r q) (sudokuColEquiv r q (j, l)) = sudokuRowEquiv q r (j, l) :=
    Fin.ext (by simp)
  have h2 : Fin.cast (mul_comm r q) (sudokuRowEquiv r q (i, k)) = sudokuColEquiv q r (i, k) :=
    Fin.ext (by simp)
  rw [h1, h2]

/-- Transposing a type-`(q, r)` Sudoku Latin square yields a type-`(r, q)` Sudoku Latin square. -/
theorem IsSudoku.transpose {q r : ℕ} {L : LatinSquare (Fin (q * r))}
    (hL : (IsSudoku L)) : IsSudoku (sudokuTranspose L) := by
  intro i j
  have hcomp : Function.uncurry (sudokuBlock (sudokuTranspose L) i j) =
      (Fin.castOrderIso (mul_comm q r)).toEquiv ∘ Function.uncurry ((sudokuBlock L) j i) ∘
        Equiv.prodComm (Fin r) (Fin q) := by
    funext ⟨k, l⟩; exact sudokuBlock_sudokuTranspose L i j k l
  change Function.Bijective (Function.uncurry (sudokuBlock (sudokuTranspose L) i j))
  rw [hcomp]
  exact (Fin.castOrderIso (mul_comm q r)).toEquiv.bijective.comp
    ((hL j i).comp (Equiv.prodComm (Fin r) (Fin q)).bijective)

/-- Transposing preserves the block-permutational property. -/
theorem IsBlockPermutational.transpose {q r : ℕ} {L : LatinSquare (Fin (q * r))}
    (hL : (IsBlockPermutational L)) : IsBlockPermutational (sudokuTranspose L) := by
  rw [isBlockPermutational_iff_exists_perm] at hL ⊢
  intro i₁ i₂ j₁ j₂
  obtain ⟨σ, τ, hkl⟩ := hL j₁ j₂ i₁ i₂
  refine ⟨τ, σ, fun k l ↦ ?_⟩
  simp only [sudokuBlock_sudokuTranspose, hkl]

/-- Transposing preserves mutual orthogonality. -/
theorem areMutuallyOrthogonal_sudokuTranspose {ι : Type*} {q r : ℕ}
    {L : ι → LatinSquare (Fin (q * r))} (hL : AreMutuallyOrthogonal L) :
    AreMutuallyOrthogonal (fun m ↦ sudokuTranspose (L m)) := by
  intro m₁ m₂ hm
  have hcomp :
      (fun p : Fin (r * q) × Fin (r * q) ↦
          (sudokuTranspose (L m₁) p.1 p.2, sudokuTranspose (L m₂) p.1 p.2)) =
        ((Fin.castOrderIso (mul_comm q r)).toEquiv.prodCongr
          (Fin.castOrderIso (mul_comm q r)).toEquiv) ∘
          (fun a : Fin (q * r) × Fin (q * r) ↦ (L m₁ a.1 a.2, L m₂ a.1 a.2)) ∘
          (Equiv.prodComm _ _) ∘
          ((Fin.castOrderIso (mul_comm r q)).toEquiv.prodCongr
            (Fin.castOrderIso (mul_comm r q)).toEquiv) := by
    ext ⟨u, v⟩ <;> rfl
  rw [orthogonal_iff, hcomp]
  exact ((Fin.castOrderIso (mul_comm q r)).toEquiv.prodCongr
      (Fin.castOrderIso (mul_comm q r)).toEquiv).bijective.comp
    ((hL hm).comp ((Equiv.prodComm _ _).bijective.comp
      ((Fin.castOrderIso (mul_comm r q)).toEquiv.prodCongr
        (Fin.castOrderIso (mul_comm r q)).toEquiv).bijective))

/-- Every Latin square of order `q` on `Fin (q * 1)` is a block-permutational Sudoku Latin square
of type `(q, 1)`. -/
theorem isSudoku_of_one_right {q : ℕ} (L : LatinSquare (Fin (q * 1))) : (IsSudoku L) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · intro _ j; exact j.elim0
  have : NeZero q := ⟨hq.ne'⟩
  rw [isSudoku_iff_injective]
  intro i j ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
  fin_cases i; fin_cases l₁; fin_cases l₂
  have hinj : Function.Injective
      (fun k : Fin q ↦ L (sudokuRowEquiv q 1 (0, k)) (sudokuColEquiv q 1 (j, 0))) := by
    intro a b hab
    have hrow : sudokuRowEquiv q 1 (0, a) = sudokuRowEquiv q 1 (0, b) :=
      L.col_injective (sudokuColEquiv q 1 (j, 0)) hab
    exact (Prod.ext_iff.mp ((sudokuRowEquiv q 1).injective hrow)).2
  exact Prod.ext (hinj h) rfl

/-- Every Latin square of order `q` on `Fin (q * 1)` is block-permutational of type `(q, 1)`. -/
theorem isBlockPermutational_of_one_right {q : ℕ} (L : LatinSquare (Fin (q * 1))) :
    (IsBlockPermutational L) := by
  classical
  rw [isBlockPermutational_iff_exists_perm]
  intro i₁ i₂ j₁ j₂
  fin_cases i₁; fin_cases i₂
  have hinj₁ : Function.Injective (fun k : Fin q ↦ (sudokuBlock L) 0 j₁ k 0) := by
    intro a b hab
    have hrow : sudokuRowEquiv q 1 (0, a) = sudokuRowEquiv q 1 (0, b) :=
      L.col_injective (sudokuColEquiv q 1 (j₁, 0)) hab
    exact (Prod.ext_iff.mp ((sudokuRowEquiv q 1).injective hrow)).2
  have hinj₂ : Function.Injective (fun k : Fin q ↦ (sudokuBlock L) 0 j₂ k 0) := by
    intro a b hab
    have hrow : sudokuRowEquiv q 1 (0, a) = sudokuRowEquiv q 1 (0, b) :=
      L.col_injective (sudokuColEquiv q 1 (j₂, 0)) hab
    exact (Prod.ext_iff.mp ((sudokuRowEquiv q 1).injective hrow)).2
  have hbij₁ : Function.Bijective (fun k : Fin q ↦ (sudokuBlock L) 0 j₁ k 0) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj₁, by simp only [Fintype.card_fin, mul_one]⟩
  have hbij₂ : Function.Bijective (fun k : Fin q ↦ (sudokuBlock L) 0 j₂ k 0) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj₂, by simp only [Fintype.card_fin, mul_one]⟩
  let e₁ : Fin q ≃ Fin (q * 1) := Equiv.ofBijective _ hbij₁
  let e₂ : Fin q ≃ Fin (q * 1) := Equiv.ofBijective _ hbij₂
  refine ⟨e₁.trans e₂.symm, Equiv.refl (Fin 1), fun k l ↦ ?_⟩
  fin_cases l
  change e₁ k = e₂ (e₂.symm (e₁ k))
  simp

/-- Every Latin square of order `r` on `Fin (1 * r)` is a block-permutational Sudoku Latin square
of type `(1, r)`. -/
theorem isSudoku_of_one_left {r : ℕ} (L : LatinSquare (Fin (1 * r))) : IsSudoku L := by
  have hTT : IsSudoku (q := r) (r := 1) (sudokuTranspose L) :=
    isSudoku_of_one_right (sudokuTranspose L)
  intro i j
  have hcomp : Function.uncurry (sudokuBlock L i j) =
      (Fin.castOrderIso (mul_comm r 1)).toEquiv ∘
        Function.uncurry (sudokuBlock (sudokuTranspose L) (q := r) (r := 1) j i) ∘
        Equiv.prodComm (Fin 1) (Fin r) := by
    funext ⟨k, l⟩
    have h1 : Fin.cast (mul_comm r 1) (sudokuColEquiv r 1 (i, k)) = sudokuRowEquiv 1 r (i, k) :=
      Fin.ext (by simp)
    have h2 : Fin.cast (mul_comm r 1) (sudokuRowEquiv r 1 (j, l)) = sudokuColEquiv 1 r (j, l) :=
      Fin.ext (by simp)
    change L (sudokuRowEquiv 1 r (i, k)) (sudokuColEquiv 1 r (j, l)) =
      L (Fin.cast (mul_comm r 1) (sudokuColEquiv r 1 (i, k)))
        (Fin.cast (mul_comm r 1) (sudokuRowEquiv r 1 (j, l)))
    rw [h1, h2]
  change Function.Bijective (Function.uncurry (sudokuBlock L i j))
  rw [hcomp]
  exact (Fin.castOrderIso (mul_comm r 1)).toEquiv.bijective.comp
    ((hTT j i).comp (Equiv.prodComm (Fin 1) (Fin r)).bijective)

/-- Every Latin square of order `r` on `Fin (1 * r)` is block-permutational of type `(1, r)`. -/
theorem isBlockPermutational_of_one_left {r : ℕ} (L : LatinSquare (Fin (1 * r))) :
    IsBlockPermutational L := by
  have hTT : IsBlockPermutational (q := r) (r := 1) (sudokuTranspose L) :=
    isBlockPermutational_of_one_right (sudokuTranspose L)
  rw [isBlockPermutational_iff_exists_perm] at hTT ⊢
  intro i₁ i₂ j₁ j₂
  obtain ⟨σ, τ, hkl⟩ := hTT j₁ j₂ i₁ i₂
  refine ⟨τ, σ, fun k l ↦ ?_⟩
  have h1 := congrArg Fin.val (hkl l k)
  have h2 := congrArg Fin.val (sudokuBlock_sudokuTranspose (q := 1) (r := r) L j₁ i₁ l k)
  have h3 := congrArg Fin.val (sudokuBlock_sudokuTranspose (q := 1) (r := r) L j₂ i₂ (σ l) (τ k))
  apply Fin.ext
  simpa using h2.symm.trans (h1.trans h3)

end TransferAndTranspose

/-! ### 4. Order-9 Sudoku Latin Square Example (`main.tex:213-229`) -/

section OrderNineExample

/-- Explicit `9 × 9` table for the order-`9` Sudoku Latin square of type `(3, 3)` (`0`-indexed,
corresponding to `main.tex:216-227`). -/
def orderNineTable : Fin 9 → Fin 9 → Fin 9 :=
  ![![4, 5, 3, 7, 8, 6, 1, 2, 0],
    ![8, 6, 7, 2, 0, 1, 5, 3, 4],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8],
    ![2, 0, 1, 5, 3, 4, 8, 6, 7],
    ![3, 4, 5, 6, 7, 8, 0, 1, 2],
    ![7, 8, 6, 1, 2, 0, 4, 5, 3],
    ![6, 7, 8, 0, 1, 2, 3, 4, 5],
    ![1, 2, 0, 4, 5, 3, 7, 8, 6],
    ![5, 3, 4, 8, 6, 7, 2, 0, 1]]

/-- Explicit order-`9` Sudoku Latin square of type `(3, 3)` (`0`-indexed, corresponding to the
`1`-indexed `9 × 9` array in `main.tex:216-227`). -/
def orderNineSudoku : LatinSquare (Fin (3 * 3)) where
  toFun := orderNineTable
  row_bijective i := by rw [← Finite.injective_iff_bijective]; fin_cases i <;> decide
  col_bijective j := by rw [← Finite.injective_iff_bijective]; fin_cases j <;> decide

/-- Definitional expansion of `orderNineSudoku`. -/
theorem orderNineSudoku_def (i j : Fin 9) :
    orderNineSudoku i j = orderNineTable i j := rfl

@[simp, grind =]
theorem orderNineSudoku_apply (i j : Fin 9) :
    orderNineSudoku i j = orderNineTable i j := rfl

/-- `orderNineSudoku` is a Sudoku Latin square of type `(3, 3)`. -/
theorem isSudoku_orderNineSudoku : IsSudoku orderNineSudoku := by
  rw [isSudoku_iff_injective]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- `orderNineSudoku` is block-permutational of type `(3, 3)`. -/
theorem isBlockPermutational_orderNineSudoku : IsBlockPermutational orderNineSudoku := by
  rw [isBlockPermutational_iff_exists_perm]
  intro i₁ i₂ j₁ j₂
  let c₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have h0 : ∀ (i j : Fin 3), ∃ (σ τ : Equiv.Perm (Fin 3)),
      ∀ k l, sudokuBlock orderNineSudoku i j k l = sudokuBlock orderNineSudoku 0 0 (σ k) (τ l) := by
    intro i j
    fin_cases i <;> fin_cases j
    · refine ⟨1, 1, fun k l ↦ ?_⟩; fin_cases k <;> fin_cases l <;> rfl
    · refine ⟨c₁, c₂, fun k l ↦ ?_⟩; fin_cases k <;> fin_cases l <;> decide
    · refine ⟨c₂, c₁, fun k l ↦ ?_⟩; fin_cases k <;> fin_cases l <;> decide
    · refine ⟨c₂, c₂, fun k l ↦ ?_⟩; fin_cases k <;> fin_cases l <;> decide
    · refine ⟨1, c₁, fun k l ↦ ?_⟩; fin_cases k <;> fin_cases l <;> decide
    · refine ⟨c₁, 1, fun k l ↦ ?_⟩; fin_cases k <;> fin_cases l <;> decide
    · refine ⟨c₁, c₁, fun k l ↦ ?_⟩; fin_cases k <;> fin_cases l <;> decide
    · refine ⟨c₂, 1, fun k l ↦ ?_⟩; fin_cases k <;> fin_cases l <;> decide
    · refine ⟨1, c₂, fun k l ↦ ?_⟩; fin_cases k <;> fin_cases l <;> decide
  obtain ⟨σ₁, τ₁, h₁⟩ := h0 i₁ j₁
  obtain ⟨σ₂, τ₂, h₂⟩ := h0 i₂ j₂
  refine ⟨σ₂⁻¹ * σ₁, τ₂⁻¹ * τ₁, fun k l ↦ ?_⟩
  simp only [Equiv.Perm.mul_apply, h₁, h₂, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

end OrderNineExample

end Papers.arxiv_2111_04992
