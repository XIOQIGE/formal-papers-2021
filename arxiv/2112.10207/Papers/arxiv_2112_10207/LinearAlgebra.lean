module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyung Kyu Jun, "On the non primality of
   certain symmetric ideals", arXiv:2112.10207, https://arxiv.org/abs/2112.10207. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Binomial Submatrices and Anti-Diagonal Transposition

This module formalizes the preliminary linear algebra results used to prove the non-primality of
even-power difference ideals in the infinite-variable polynomial ring, proved unconditionally in
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2112.10207».binomialLowerMatrix`: the `N × N` lower-triangular unipotent matrix
  with `(i, j)`-entry `N.choose (i - j)` for `j ≤ i`.
* `Papers.«arxiv-2112.10207».binomialLowerLeftSubmatrix`: the `m × m` lower-left submatrix of
  `binomialLowerMatrix R N` for `m ≤ N`.
* `Papers.«arxiv-2112.10207».binomialToeplitzMatrix`: the `k × k` Toeplitz binomial matrix with
  `(i, j)`-entry `n.choose (m + i - j)` for `j ≤ m + i` and `0` otherwise.
* `Papers.«arxiv-2112.10207».det_binomialToeplitzMatrix_pos`: over `ℤ`, when `m ≤ n`, the
  determinant of `binomialToeplitzMatrix ℤ n m k` is strictly positive.
* `Papers.«arxiv-2112.10207».isUnit_binomialLowerLeftSubmatrix`: over any characteristic-zero
  field, every `m × m` lower-left submatrix of `binomialLowerMatrix` (`m ≤ N`) is invertible.
* `Papers.«arxiv-2112.10207».antiDiagPermMatrix` and `Papers.«arxiv-2112.10207».antiTranspose`:
  the anti-diagonal permutation matrix `J` and the anti-diagonal transposition `A^τ = J Aᵀ J`.
* `Papers.«arxiv-2112.10207».upperRightSubmatrix`: the `m × m` upper-right submatrix of an `n × n`
  matrix `A` for `m ≤ n`.
* `Papers.«arxiv-2112.10207».IsStrictlyLowerTriangular`: predicate for strictly lower-triangular
  `n × n` matrices.
* `Papers.«arxiv-2112.10207».existsUnique_strictlyLowerTriangular_sub_antiTranspose`: existence and
  uniqueness of a strictly lower-triangular matrix `X` solving `A * X - antiTranspose (A * X) = B`
  whenever all upper-right submatrices of `A` are nonsingular and `B` is anti-skew-symmetric with
  zero anti-diagonal.
* `Papers.«arxiv-2112.10207».exists_strictlyLowerTriangular_binomial_sylvester`: corollary solving
  `Λ * C + (-antiTranspose C) * Λ = B` for strictly lower-triangular `C`, where
  `Λ = (binomialLowerMatrix R N).transpose`.

## Source correspondence

* Section 2.1, Proposition 2.1 (`\label{prop:minormatrix}`): `binomialLowerMatrix`,
  `binomialLowerLeftSubmatrix`, `isUnit_binomialLowerLeftSubmatrix`.
* Section 2.1, Remark 2.2: `binomialToeplitzMatrix`, `det_binomialToeplitzMatrix_pos`,
  `det_binomialToeplitzMatrix_ne_zero`, `isUnit_binomialToeplitzMatrix`.
* Section 2.2, Anti-diagonal transposition and Lemma 2.3 (`\label{anti-diagonal}`):
  `antiDiagPermMatrix`, `antiTranspose`, `antiTranspose_add`, `antiTranspose_mul`,
  `upperRightSubmatrix`, `IsStrictlyLowerTriangular`,
  `existsUnique_strictlyLowerTriangular_sub_antiTranspose`,
  `existsUnique_strictlyLowerTriangular_sub_antiTranspose_field`.
* Section 3.2, Equation (6) (`\label{eqn:theeqn}`) linear-algebraic interface:
  `existsUnique_strictlyLowerTriangular_binomial_sylvester`,
  `exists_strictlyLowerTriangular_binomial_sylvester`,
  `exists_strictlyLowerTriangular_binomial_sylvester_charZero`.
-/

public section

namespace Papers.arxiv_2112_10207

/-! ### Section 2.1: Binomial Lower-Triangular Matrix and Minor Determinants -/

/-- The `N × N` lower-triangular unipotent matrix whose `(i, j)`-entry is `N.choose (i - j)` when
`j ≤ i` and `0` otherwise. -/
def binomialLowerMatrix (R : Type*) [Semiring R] (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if j ≤ i then (Nat.choose N (i.val - j.val) : R) else 0

/-- Definitional unfolding of `binomialLowerMatrix`. -/
theorem binomialLowerMatrix_def (R : Type*) [Semiring R] (N : ℕ) :
    binomialLowerMatrix R N =
      Matrix.of fun i j ↦ if j ≤ i then (Nat.choose N (i.val - j.val) : R) else 0 := by
  rfl

/-- Entrywise formula for `binomialLowerMatrix`. -/
@[simp, grind =]
theorem binomialLowerMatrix_apply (R : Type*) [Semiring R] (N : ℕ) (i j : Fin N) :
    binomialLowerMatrix R N i j = if j ≤ i then (Nat.choose N (i.val - j.val) : R) else 0 := by
  rfl

/-- Every diagonal entry of `binomialLowerMatrix` is `1`. -/
theorem binomialLowerMatrix_diag (R : Type*) [Semiring R] (N : ℕ) (i : Fin N) :
    binomialLowerMatrix R N i i = 1 := by
  simp

/-- Entries of `binomialLowerMatrix` strictly above the main diagonal vanish. -/
theorem binomialLowerMatrix_of_lt (R : Type*) [Semiring R] {N : ℕ} {i j : Fin N} (hij : i < j) :
    binomialLowerMatrix R N i j = 0 := by
  simp [not_le_of_gt hij]

/-- Because `binomialLowerMatrix` is lower-triangular with unit diagonal, its determinant is `1`. -/
@[simp]
theorem det_binomialLowerMatrix (R : Type*) [CommRing R] (N : ℕ) :
    (binomialLowerMatrix R N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    exact binomialLowerMatrix_of_lt R hij

/-- Over any commutative ring, `binomialLowerMatrix R N` is an invertible matrix. -/
theorem isUnit_binomialLowerMatrix (R : Type*) [CommRing R] (N : ℕ) :
    IsUnit (binomialLowerMatrix R N) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_binomialLowerMatrix]
  exact isUnit_one

/-- The `m × m` lower-left submatrix of `binomialLowerMatrix R N` for `m ≤ N`, obtained by
taking the last `m` rows and the first `m` columns. -/
def binomialLowerLeftSubmatrix (R : Type*) [Semiring R] (N m : ℕ) (hm : m ≤ N) :
    Matrix (Fin m) (Fin m) R :=
  (binomialLowerMatrix R N).submatrix
    (fun i ↦ ⟨N - m + i.val, by omega⟩)
    (fun j ↦ ⟨j.val, by omega⟩)

/-- Definitional unfolding of `binomialLowerLeftSubmatrix`. -/
theorem binomialLowerLeftSubmatrix_def (R : Type*) [Semiring R] (N m : ℕ) (hm : m ≤ N) :
    binomialLowerLeftSubmatrix R N m hm =
      (binomialLowerMatrix R N).submatrix
        (fun i ↦ ⟨N - m + i.val, by omega⟩)
        (fun j ↦ ⟨j.val, by omega⟩) := by
  rfl

/-- Entrywise formula for `binomialLowerLeftSubmatrix`. -/
@[simp, grind =]
theorem binomialLowerLeftSubmatrix_apply (R : Type*) [Semiring R] (N m : ℕ) (hm : m ≤ N)
    (i j : Fin m) :
    binomialLowerLeftSubmatrix R N m hm i j =
      if j.val ≤ N - m + i.val then (Nat.choose N (N - m + i.val - j.val) : R) else 0 := by
  simp [binomialLowerLeftSubmatrix, Fin.le_iff_val_le_val]

/-- The `k × k` Toeplitz binomial matrix whose `(i, j)`-entry is `n.choose (m + i - j)` when
`j ≤ m + i` and `0` otherwise. -/
def binomialToeplitzMatrix (R : Type*) [Semiring R] (n m k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ if j.val ≤ m + i.val then (Nat.choose n (m + i.val - j.val) : R) else 0

/-- Definitional unfolding of `binomialToeplitzMatrix`. -/
theorem binomialToeplitzMatrix_def (R : Type*) [Semiring R] (n m k : ℕ) :
    binomialToeplitzMatrix R n m k =
      Matrix.of fun i j ↦
        if j.val ≤ m + i.val then (Nat.choose n (m + i.val - j.val) : R) else 0 := by
  rfl

/-- Entrywise formula for `binomialToeplitzMatrix`. -/
@[simp, grind =]
theorem binomialToeplitzMatrix_apply (R : Type*) [Semiring R] (n m k : ℕ) (i j : Fin k) :
    binomialToeplitzMatrix R n m k i j =
      if j.val ≤ m + i.val then (Nat.choose n (m + i.val - j.val) : R) else 0 := by
  rfl

/-- The `m × m` lower-left submatrix of `binomialLowerMatrix R N` coincides with the Toeplitz
binomial matrix `binomialToeplitzMatrix R N (N - m) m`. -/
theorem binomialLowerLeftSubmatrix_eq_binomialToeplitzMatrix (R : Type*) [Semiring R]
    {N m : ℕ} (hm : m ≤ N) :
    binomialLowerLeftSubmatrix R N m hm = binomialToeplitzMatrix R N (N - m) m := by
  ext i j
  simp

/-! #### Elementary Determinant Positivity via Shifted Binomial Matrices -/

private def shiftedBinomMatrix (n c k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j ↦ (Nat.choose (n + i.val) (c + j.val) : ℤ)

private def lowerPascalMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i r ↦ if r ≤ i then (Nat.choose i.val r.val : ℤ) else 0

private theorem det_lowerPascalMatrix (k : ℕ) : (lowerPascalMatrix k).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [lowerPascalMatrix]
  · intro i j hij
    have hnot : ¬j ≤ i := not_le_of_gt hij
    simp [lowerPascalMatrix, hnot]

private theorem sum_fin_le_eq_sum_range {α : Type*} [AddCommMonoid α] {k : ℕ} (b : Fin k)
    (f : ℕ → α) :
    (∑ r : Fin k, if r ≤ b then f r.val else 0) = ∑ r ∈ Finset.range (b.val + 1), f r := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hr
    rw [Finset.mem_range]
    omega
  · intro r₁ _ r₂ _ h
    exact Fin.ext h
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨⟨m, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    omega
  · intro _ _
    rfl

private theorem vandermonde_toeplitz_entry {n m : ℕ} (hmn : m ≤ n) (i j : ℕ) :
    (∑ r ∈ Finset.range (i + 1),
        Nat.choose i r * (if j ≤ m + r then Nat.choose n (m + r - j) else 0)) =
      Nat.choose (n + i) (n - m + j) := by
  set c := n - m
  have hmc : m + c = n := by omega
  let f : ℕ → ℕ := fun r ↦ Nat.choose i r * (if j ≤ m + r then Nat.choose n (m + r - j) else 0)
  let g : ℕ → ℕ := fun r ↦ if r ≤ c + j then Nat.choose i r * Nat.choose n (c + j - r) else 0
  have hfg : ∀ r, f r = g r := by
    intro r
    dsimp only [f, g]
    split_ifs with hjr hrc hrc'
    · have hle : m + r - j ≤ n := by omega
      have hsub : n - (m + r - j) = c + j - r := by omega
      rw [← Nat.choose_symm hle, hsub]
    · have hgt : n < m + r - j := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
    · have hgt : n < c + j - r := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
    · rfl
  change ∑ r ∈ Finset.range (i + 1), f r = Nat.choose (n + i) (c + j)
  simp_rw [hfg]
  have hsum_eq :
      ∑ r ∈ Finset.range (i + 1), g r = ∑ r ∈ Finset.range (c + j + 1), g r := by
    rcases le_total (i + 1) (c + j + 1) with hle | hle
    · refine Finset.sum_subset (Finset.range_mono hle) ?_
      intro r _ hri
      rw [Finset.mem_range] at hri
      dsimp only [g]
      rw [Nat.choose_eq_zero_of_lt (by omega : i < r), zero_mul, ite_self]
    · symm
      refine Finset.sum_subset (Finset.range_mono hle) ?_
      intro r _ hrc
      rw [Finset.mem_range] at hrc
      have hnot : ¬r ≤ c + j := by omega
      simp [g, hnot]
  rw [hsum_eq, add_comm n i, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hle : r ≤ c + j := by omega
  simp [g, hle]

private theorem lowerPascalMatrix_mul_binomialToeplitzMatrix {n m : ℕ} (hmn : m ≤ n) (k : ℕ) :
    lowerPascalMatrix k * binomialToeplitzMatrix ℤ n m k = shiftedBinomMatrix n (n - m) k := by
  ext i j
  simp only [Matrix.mul_apply, lowerPascalMatrix, binomialToeplitzMatrix, shiftedBinomMatrix,
    Matrix.of_apply]
  let φ : ℕ → ℤ := fun r ↦
    ((Nat.choose i.val r * if j.val ≤ m + r then Nat.choose n (m + r - j.val) else 0 : ℕ) : ℤ)
  have hterm :
      (∑ r : Fin k,
          (if r ≤ i then (Nat.choose i.val r.val : ℤ) else 0) *
            if j.val ≤ m + r.val then (Nat.choose n (m + r.val - j.val) : ℤ) else 0) =
        ∑ r : Fin k, if r ≤ i then φ r.val else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [φ]
    split_ifs <;> simp [Nat.cast_mul]
  rw [hterm, sum_fin_le_eq_sum_range i φ]
  dsimp only [φ]
  rw [← Nat.cast_sum, vandermonde_toeplitz_entry hmn i.val j.val]

private theorem det_binomialToeplitzMatrix_eq_det_shiftedBinomMatrix {n m : ℕ} (hmn : m ≤ n)
    (k : ℕ) :
    (binomialToeplitzMatrix ℤ n m k).det = (shiftedBinomMatrix n (n - m) k).det := by
  calc
    (binomialToeplitzMatrix ℤ n m k).det
      = (lowerPascalMatrix k).det * (binomialToeplitzMatrix ℤ n m k).det := by
          rw [det_lowerPascalMatrix, one_mul]
    _ = (lowerPascalMatrix k * binomialToeplitzMatrix ℤ n m k).det := (Matrix.det_mul _ _).symm
    _ = (shiftedBinomMatrix n (n - m) k).det := by
          rw [lowerPascalMatrix_mul_binomialToeplitzMatrix hmn]

private theorem det_shiftedBinomMatrix_zero (d k : ℕ) :
    (shiftedBinomMatrix d 0 k).det = 1 := by
  let U : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun r j ↦ if r ≤ j then (Nat.choose d (j.val - r.val) : ℤ) else 0
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U]
    · intro i j hij
      have hnot : ¬i ≤ j := not_le_of_gt hij
      simp [U, hnot]
  have hLU : lowerPascalMatrix k * U = shiftedBinomMatrix d 0 k := by
    ext i j
    simp only [Matrix.mul_apply, lowerPascalMatrix, U, shiftedBinomMatrix, Matrix.of_apply,
      zero_add]
    let ψ : ℕ → ℤ := fun r ↦ ((Nat.choose i.val r * Nat.choose d (j.val - r) : ℕ) : ℤ)
    have hsum :
        (∑ r : Fin k,
            (if r ≤ i then (Nat.choose i.val r.val : ℤ) else 0) *
              if r ≤ j then (Nat.choose d (j.val - r.val) : ℤ) else 0) =
          ∑ r : Fin k, if r ≤ j then ψ r.val else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [ψ]
      by_cases hrj : r ≤ j
      · by_cases hri : r ≤ i
        · simp [hrj, hri, Nat.cast_mul]
        · have hgt : i.val < r.val := not_le.mp hri
          simp [hrj, hri, Nat.choose_eq_zero_of_lt hgt]
      · simp [hrj]
    rw [hsum, sum_fin_le_eq_sum_range j ψ]
    dsimp only [ψ]
    rw [← Nat.cast_sum, add_comm d i.val, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← hLU, Matrix.det_mul, det_lowerPascalMatrix, hU_det, one_mul]

private theorem shiftedBinomMatrix_succ_mul_diagonal (d c k : ℕ) :
    shiftedBinomMatrix (d + 1) (c + 1) k *
        Matrix.diagonal (fun j : Fin k ↦ ((c + 1 + j.val : ℕ) : ℤ)) =
      Matrix.diagonal (fun i : Fin k ↦ ((d + 1 + i.val : ℕ) : ℤ)) * shiftedBinomMatrix d c k := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, shiftedBinomMatrix, Matrix.of_apply]
  norm_cast
  have h1 : d + 1 + i.val = d + i.val + 1 := by omega
  have h2 : c + 1 + j.val = c + j.val + 1 := by omega
  rw [h1, h2, ← Nat.add_one_mul_choose_eq]

private theorem det_shiftedBinomMatrix_pos (m c k : ℕ) :
    0 < (shiftedBinomMatrix (m + c) c k).det := by
  induction c with
  | zero =>
    rw [det_shiftedBinomMatrix_zero]
    exact zero_lt_one
  | succ c ih =>
    have hmul :
        (shiftedBinomMatrix (m + c + 1) (c + 1) k).det *
            ∏ j : Fin k, ((c + 1 + j.val : ℕ) : ℤ) =
          (∏ i : Fin k, ((m + c + 1 + i.val : ℕ) : ℤ)) *
            (shiftedBinomMatrix (m + c) c k).det := by
      have hmat := shiftedBinomMatrix_succ_mul_diagonal (m + c) c k
      have hdet := congr_arg Matrix.det hmat
      simpa only [Matrix.det_mul, Matrix.det_diagonal] using hdet
    have hprod_c : 0 < ∏ j : Fin k, ((c + 1 + j.val : ℕ) : ℤ) := by
      refine Finset.prod_pos fun j _ ↦ ?_
      exact_mod_cast (by omega : 0 < c + 1 + j.val)
    have hprod_d : 0 < ∏ i : Fin k, ((m + c + 1 + i.val : ℕ) : ℤ) := by
      refine Finset.prod_pos fun i _ ↦ ?_
      exact_mod_cast (by omega : 0 < m + c + 1 + i.val)
    have hrhs :
        0 < (∏ i : Fin k, ((m + c + 1 + i.val : ℕ) : ℤ)) *
          (shiftedBinomMatrix (m + c) c k).det :=
      mul_pos hprod_d ih
    rw [← hmul] at hrhs
    have hadd : m + (c + 1) = m + c + 1 := by omega
    rw [hadd]
    exact pos_of_mul_pos_left hrhs (le_of_lt hprod_c)

/-- Over `ℤ`, when `m ≤ n`, the Toeplitz binomial matrix `binomialToeplitzMatrix ℤ n m k` has
strictly positive determinant. -/
theorem det_binomialToeplitzMatrix_pos {n m : ℕ} (hmn : m ≤ n) (k : ℕ) :
    0 < (binomialToeplitzMatrix ℤ n m k).det := by
  rw [det_binomialToeplitzMatrix_eq_det_shiftedBinomMatrix hmn]
  have hmc : m + (n - m) = n := by omega
  have heq : shiftedBinomMatrix n (n - m) k = shiftedBinomMatrix (m + (n - m)) (n - m) k := by
    rw [hmc]
  rw [heq]
  exact det_shiftedBinomMatrix_pos m (n - m) k

private theorem map_intCast_binomialToeplitzMatrix (R : Type*) [Ring R] (n m k : ℕ) :
    (Int.castRingHom R).mapMatrix (binomialToeplitzMatrix ℤ n m k) =
      binomialToeplitzMatrix R n m k := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, binomialToeplitzMatrix_apply]
  split_ifs <;> simp

/-- Over any characteristic-zero field, when `m ≤ n`, the Toeplitz binomial matrix
`binomialToeplitzMatrix K n m k` has nonzero determinant. -/
theorem det_binomialToeplitzMatrix_ne_zero (K : Type*) [Field K] [CharZero K] {n m : ℕ}
    (hmn : m ≤ n) (k : ℕ) :
    (binomialToeplitzMatrix K n m k).det ≠ 0 := by
  rw [← map_intCast_binomialToeplitzMatrix K n m k, ← RingHom.map_det, Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr (ne_of_gt (det_binomialToeplitzMatrix_pos hmn k))

/-- Over any characteristic-zero field, when `m ≤ n`, the Toeplitz binomial matrix
`binomialToeplitzMatrix K n m k` is invertible. -/
theorem isUnit_binomialToeplitzMatrix (K : Type*) [Field K] [CharZero K] {n m : ℕ}
    (hmn : m ≤ n) (k : ℕ) :
    IsUnit (binomialToeplitzMatrix K n m k) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (det_binomialToeplitzMatrix_ne_zero K hmn k).isUnit

/-- Over `ℤ`, every `m × m` lower-left submatrix (`m ≤ N`) of `binomialLowerMatrix ℤ N` has
strictly positive determinant. -/
theorem det_binomialLowerLeftSubmatrix_pos {N m : ℕ} (hm : m ≤ N) :
    0 < (binomialLowerLeftSubmatrix ℤ N m hm).det := by
  rw [binomialLowerLeftSubmatrix_eq_binomialToeplitzMatrix]
  exact det_binomialToeplitzMatrix_pos (Nat.sub_le N m) m

/-- Over any characteristic-zero field, every `m × m` lower-left submatrix (`m ≤ N`) of
`binomialLowerMatrix k N` has nonzero determinant. -/
theorem det_binomialLowerLeftSubmatrix_ne_zero (k : Type*) [Field k] [CharZero k] {N m : ℕ}
    (hm : m ≤ N) :
    (binomialLowerLeftSubmatrix k N m hm).det ≠ 0 := by
  rw [binomialLowerLeftSubmatrix_eq_binomialToeplitzMatrix]
  exact det_binomialToeplitzMatrix_ne_zero k (Nat.sub_le N m) m

/-- Over any characteristic-zero field, every `m × m` lower-left submatrix (`m ≤ N`) of
`binomialLowerMatrix k N` is invertible. -/
theorem isUnit_binomialLowerLeftSubmatrix (k : Type*) [Field k] [CharZero k] {N m : ℕ}
    (hm : m ≤ N) :
    IsUnit (binomialLowerLeftSubmatrix k N m hm) := by
  rw [binomialLowerLeftSubmatrix_eq_binomialToeplitzMatrix]
  exact isUnit_binomialToeplitzMatrix k (Nat.sub_le N m) m

/-! ### Section 2.2: Anti-Diagonal Transposition and Triangular Matrix Equations -/

/-- The `n × n` anti-diagonal permutation matrix `J` with `1` on the anti-diagonal (`j = i.rev`)
and `0` elsewhere. -/
def antiDiagPermMatrix (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j = i.rev then 1 else 0

/-- Definitional unfolding of `antiDiagPermMatrix`. -/
theorem antiDiagPermMatrix_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    antiDiagPermMatrix R n = Matrix.of fun i j ↦ if j = i.rev then 1 else 0 := by
  rfl

/-- Entrywise formula for `antiDiagPermMatrix`. -/
@[simp, grind =]
theorem antiDiagPermMatrix_apply (R : Type*) [Zero R] [One R] (n : ℕ) (i j : Fin n) :
    antiDiagPermMatrix R n i j = if j = i.rev then 1 else 0 := by
  rfl

/-- The anti-diagonal permutation matrix `J` is an involution (`J * J = 1`). -/
@[simp]
theorem antiDiagPermMatrix_mul_self (R : Type*) [Semiring R] (n : ℕ) :
    antiDiagPermMatrix R n * antiDiagPermMatrix R n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, antiDiagPermMatrix_apply, Matrix.one_apply]
  have h1 : ∀ k : Fin n,
      (if k = i.rev then (1 : R) else 0) * (if j = k.rev then 1 else 0) =
        if k = i.rev then (if j = k.rev then 1 else 0) else 0 := by
    intro k
    split_ifs <;> simp
  simp_rw [h1]
  simp [eq_comm]

/-- The anti-diagonal transpose `A^τ = J Aᵀ J` of an `n × n` matrix `A`, reflecting entries across
the anti-diagonal. -/
def antiTranspose {R : Type*} [Semiring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  antiDiagPermMatrix R n * A.transpose * antiDiagPermMatrix R n

/-- Definitional unfolding of `antiTranspose`. -/
theorem antiTranspose_def {R : Type*} [Semiring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    antiTranspose A = antiDiagPermMatrix R n * A.transpose * antiDiagPermMatrix R n := by
  rfl

/-- Entrywise formula for the anti-diagonal transpose: `(A^τ)_{i, j} = A_{j.rev, i.rev}`. -/
@[simp, grind =]
theorem antiTranspose_apply {R : Type*} [Semiring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    antiTranspose A i j = A j.rev i.rev := by
  simp only [antiTranspose_def, Matrix.mul_apply, antiDiagPermMatrix_apply, Matrix.transpose_apply]
  have h1 : ∀ k : Fin n, (∑ l : Fin n, (if l = i.rev then (1 : R) else 0) * A k l) = A k i.rev := by
    intro k
    simp
  simp_rw [h1]
  have h2 : ∀ k : Fin n, (j = k.rev) ↔ (k = j.rev) := by
    intro k
    rw [eq_comm, Fin.rev_eq_iff, eq_comm]
  simp_rw [h2]
  simp

/-- Anti-diagonal transposition is additive: `(A + B)^τ = A^τ + B^τ`. -/
@[simp]
theorem antiTranspose_add {R : Type*} [Semiring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    antiTranspose (A + B) = antiTranspose A + antiTranspose B := by
  ext i j
  simp

/-- Anti-diagonal transposition reverses matrix multiplication over a commutative semiring:
`(A * B)^τ = B^τ * A^τ`. -/
@[simp]
theorem antiTranspose_mul {R : Type*} [CommSemiring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    antiTranspose (A * B) = antiTranspose B * antiTranspose A := by
  calc
    antiTranspose (A * B)
      = antiDiagPermMatrix R n * (B.transpose * A.transpose) * antiDiagPermMatrix R n := by
          rw [antiTranspose_def, Matrix.transpose_mul]
    _ = antiDiagPermMatrix R n *
          (B.transpose * (antiDiagPermMatrix R n * antiDiagPermMatrix R n) * A.transpose) *
          antiDiagPermMatrix R n := by
          rw [antiDiagPermMatrix_mul_self, Matrix.mul_one]
    _ = antiTranspose B * antiTranspose A := by
          simp only [antiTranspose_def, Matrix.mul_assoc]

/-- Anti-diagonal transposition is an involution: `(A^τ)^τ = A`. -/
@[simp]
theorem antiTranspose_antiTranspose {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    antiTranspose (antiTranspose A) = A := by
  ext i j
  simp

/-- The anti-diagonal transpose of the zero matrix is zero. -/
@[simp]
theorem antiTranspose_zero (R : Type*) [Semiring R] (n : ℕ) :
    antiTranspose (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j
  simp

/-- Anti-diagonal transposition commutes with negation. -/
@[simp]
theorem antiTranspose_neg {R : Type*} [Ring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    antiTranspose (-A) = -antiTranspose A := by
  ext i j
  simp

/-- Anti-diagonal transposition commutes with subtraction. -/
theorem antiTranspose_sub {R : Type*} [Ring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    antiTranspose (A - B) = antiTranspose A - antiTranspose B := by
  ext i j
  simp

/-- The upper-triangular binomial matrix `(binomialLowerMatrix R N).transpose` is invariant under
anti-diagonal transposition. -/
@[simp]
theorem antiTranspose_binomialLowerMatrix_transpose (R : Type*) [Semiring R] (N : ℕ) :
    antiTranspose (binomialLowerMatrix R N).transpose = (binomialLowerMatrix R N).transpose := by
  ext i j
  rw [antiTranspose_apply, Matrix.transpose_apply, Matrix.transpose_apply,
    binomialLowerMatrix_apply, binomialLowerMatrix_apply]
  by_cases hij : i ≤ j
  · have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    have hsub : i.rev.val - j.rev.val = j.val - i.val := by
      simp only [Fin.val_rev]
      have hi : i.val ≤ j.val := hij
      omega
    simp only [hij, hrev, ↓reduceIte, hsub]
  · have hrev : ¬j.rev ≤ i.rev := by
      rwa [Fin.rev_le_rev]
    simp only [hij, hrev, ↓reduceIte]

/-- The `m × m` upper-right submatrix of an `n × n` matrix `A` for `m ≤ n`, obtained by selecting
the first `m` rows and the last `m` columns. -/
def upperRightSubmatrix {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (hm : m ≤ n) :
    Matrix (Fin m) (Fin m) R :=
  A.submatrix (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨n - m + j.val, by omega⟩)

/-- Definitional unfolding of `upperRightSubmatrix`. -/
theorem upperRightSubmatrix_def {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (m : ℕ)
    (hm : m ≤ n) :
    upperRightSubmatrix A m hm =
      A.submatrix (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨n - m + j.val, by omega⟩) := by
  rfl

/-- Entrywise formula for `upperRightSubmatrix`. -/
@[simp, grind =]
theorem upperRightSubmatrix_apply {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (m : ℕ)
    (hm : m ≤ n) (i j : Fin m) :
    upperRightSubmatrix A m hm i j = A ⟨i.val, by omega⟩ ⟨n - m + j.val, by omega⟩ := by
  rfl

/-- Every `m × m` upper-right submatrix of `(binomialLowerMatrix R N).transpose` equals the
transpose of `binomialLowerLeftSubmatrix R N m hm`. -/
theorem upperRightSubmatrix_binomialLowerMatrix_transpose (R : Type*) [Semiring R] {N m : ℕ}
    (hm : m ≤ N) :
    upperRightSubmatrix (binomialLowerMatrix R N).transpose m hm =
      (binomialLowerLeftSubmatrix R N m hm).transpose := by
  ext i j
  rfl

/-- An `n × n` matrix `X` is strictly lower-triangular if `X i j = 0` whenever `i ≤ j`. -/
def IsStrictlyLowerTriangular {R : Type*} [Zero R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i ≤ j → X i j = 0

/-- Unfolding equivalence for `IsStrictlyLowerTriangular`. -/
@[simp, grind =]
theorem isStrictlyLowerTriangular_iff {R : Type*} [Zero R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) :
    IsStrictlyLowerTriangular X ↔ ∀ i j : Fin n, i ≤ j → X i j = 0 :=
  Iff.rfl

/-- Strictly lower-triangular matrices are closed under anti-diagonal transposition. -/
theorem IsStrictlyLowerTriangular.antiTranspose {R : Type*} [Semiring R] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) R} (hX : IsStrictlyLowerTriangular X) :
    IsStrictlyLowerTriangular (Papers.arxiv_2112_10207.antiTranspose X) := by
  intro i j hij
  rw [antiTranspose_apply]
  exact hX j.rev i.rev (Fin.rev_le_rev.mpr hij)

/-- Strictly lower-triangular matrices are closed under negation. -/
theorem IsStrictlyLowerTriangular.neg {R : Type*} [NegZeroClass R] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) R} (hX : IsStrictlyLowerTriangular X) :
    IsStrictlyLowerTriangular (-X) := by
  intro i j hij
  simp [hX i j hij]

/-! #### Existence and Uniqueness of Strictly Lower-Triangular Solutions -/

private def PartialAntiSylvester {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (k : ℕ) (X : Matrix (Fin n) (Fin n) R) : Prop :=
  IsStrictlyLowerTriangular X ∧
    (∀ i j : Fin n, j.val < n - k → X i j = 0) ∧
    (∀ i j : Fin n, n - k ≤ j.val → i.val + j.val < n - 1 →
      (A * X - antiTranspose (A * X)) i j = B i j)

private theorem existsUnique_partialAntiSylvester {R : Type*} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ (m : ℕ), 1 ≤ m → ∀ (hmn : m ≤ n), IsUnit (upperRightSubmatrix A m hmn).det) :
    ∀ k : ℕ, k ≤ n → ∃! X : Matrix (Fin n) (Fin n) R, PartialAntiSylvester A B k X := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_⟩
    · refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun i j hj _ ↦ ?_⟩
      omega
    · intro X ⟨_, hzero, _⟩
      ext i j
      exact hzero i j (by simp)
  | succ k ih =>
    intro hk1
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · refine ⟨0, ?_, ?_⟩
      · refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun i j hj hij ↦ ?_⟩
        omega
      · intro X ⟨hlow, hzero, _⟩
        ext i j
        by_cases hj : j.val < n - 1
        · exact hzero i j hj
        · have hij : i ≤ j := by
            rw [Fin.le_iff_val_le_val]
            omega
          exact hlow i j hij
    · have hk_le : k ≤ n := by omega
      obtain ⟨X₀, hX₀, hX₀_uniq⟩ := ih hk_le
      let j₀ : Fin n := ⟨n - 1 - k, by omega⟩
      let emb : Fin k ↪ Fin n :=
        ⟨fun s ↦ ⟨n - k + s.val, by omega⟩, fun s₁ s₂ hs ↦ by
          ext
          have hv := congr_arg Fin.val hs
          dsimp only at hv
          omega⟩
      have hemb_val : ∀ s : Fin k, (emb s).val = n - k + s.val := fun _ ↦ rfl
      let extCol : (Fin k → R) → Matrix (Fin n) (Fin n) R := fun v ↦
        Matrix.of fun i j ↦
          if j = j₀ then
            if h : n - k ≤ i.val then v ⟨i.val - (n - k), by omega⟩ else 0
          else X₀ i j
      let M : Matrix (Fin k) (Fin k) R := upperRightSubmatrix A k hk_le
      let rhs : Fin k → R := fun i' ↦
        B ⟨i'.val, by omega⟩ j₀ + (A * X₀) j₀.rev (⟨i'.val, by omega⟩ : Fin n).rev
      have hU : IsUnit M.det := hA k hk_pos hk_le
      have hext_mul_other :
          ∀ (v : Fin k → R) (i j : Fin n), j ≠ j₀ → (A * extCol v) i j = (A * X₀) i j := by
        intro v i j hj
        simp only [Matrix.mul_apply, extCol, Matrix.of_apply, hj, ↓reduceIte]
      have hext_mul_j0 :
          ∀ (v : Fin k → R) (i' : Fin k),
            (A * extCol v) ⟨i'.val, by omega⟩ j₀ = M.mulVec v i' := by
        intro v i'
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        have hsub :
            (∑ r : Fin n, A ⟨i'.val, by omega⟩ r * extCol v r j₀) =
              ∑ r ∈ Finset.univ.map emb, A ⟨i'.val, by omega⟩ r * extCol v r j₀ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
          have hlt : ¬n - k ≤ r.val := by
            intro hge
            apply hr
            rw [Finset.mem_map]
            refine ⟨⟨r.val - (n - k), by omega⟩, Finset.mem_univ _, ?_⟩
            apply Fin.ext
            rw [hemb_val]
            dsimp only
            omega
          have hentry : extCol v r j₀ = 0 := by
            simp only [extCol, Matrix.of_apply, ↓reduceIte]
            exact dite_eq_right_iff.mpr fun hge ↦ absurd hge hlt
          rw [hentry, mul_zero]
        rw [hsub, Finset.sum_map]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hge : n - k ≤ (emb s).val := by
          rw [hemb_val]
          omega
        have hidx : (⟨(emb s).val - (n - k), by omega⟩ : Fin k) = s := by
          apply Fin.ext
          dsimp only
          rw [hemb_val]
          omega
        have hentry : extCol v (emb s) j₀ = v s := by
          simp only [extCol, Matrix.of_apply, ↓reduceIte, hidx, dite_eq_left_iff]
          omega
        rw [hentry]
        rfl
      have hext_iff :
          ∀ v : Fin k → R, PartialAntiSylvester A B (k + 1) (extCol v) ↔ M.mulVec v = rhs := by
        intro v
        constructor
        · rintro ⟨_, _, h_eq⟩
          ext i'
          let i : Fin n := ⟨i'.val, by omega⟩
          have hj0_ge : n - (k + 1) ≤ j₀.val := by
            dsimp only [j₀]
            omega
          have hij0 : i.val + j₀.val < n - 1 := by
            dsimp only [i, j₀]
            omega
          have hi_rev_ne : i.rev ≠ j₀ := by
            intro heq
            have hv := congr_arg Fin.val heq
            simp only [Fin.val_rev, i, j₀] at hv
            omega
          have hstep := h_eq i j₀ hj0_ge hij0
          rw [Matrix.sub_apply, antiTranspose_apply] at hstep
          rw [hext_mul_j0 v i', hext_mul_other v j₀.rev i.rev hi_rev_ne] at hstep
          dsimp only [rhs, i] at hstep ⊢
          exact eq_add_of_sub_eq hstep
        · intro hv
          refine ⟨?_, ?_, ?_⟩
          · intro i j hij
            by_cases hj : j = j₀
            · subst hj
              have hlt : ¬n - k ≤ i.val := by
                have hle : i.val ≤ j₀.val := hij
                dsimp only [j₀] at hle
                omega
              simp only [extCol, Matrix.of_apply, ↓reduceIte]
              exact dite_eq_right_iff.mpr fun hge ↦ absurd hge hlt
            · simp only [extCol, Matrix.of_apply, hj, ↓reduceIte]
              exact hX₀.1 i j hij
          · intro i j hj
            have hj_ne : j ≠ j₀ := by
              intro heq
              subst heq
              dsimp only [j₀] at hj
              omega
            simp only [extCol, Matrix.of_apply, hj_ne, ↓reduceIte]
            exact hX₀.2.1 i j (by omega)
          · intro i j hj hij
            by_cases hjj0 : j = j₀
            · subst hjj0
              have hi_lt : i.val < k := by
                dsimp only [j₀] at hij
                omega
              let i' : Fin k := ⟨i.val, hi_lt⟩
              have hi_eq : i = ⟨i'.val, by omega⟩ := rfl
              have hi_rev_ne : i.rev ≠ j₀ := by
                intro heq
                have hv := congr_arg Fin.val heq
                simp only [Fin.val_rev, j₀] at hv
                omega
              rw [Matrix.sub_apply, antiTranspose_apply]
              rw [hi_eq, hext_mul_j0 v i', hext_mul_other v j₀.rev _ hi_rev_ne]
              have hv_i := congr_fun hv i'
              dsimp only [rhs, i'] at hv_i ⊢
              rw [hv_i]
              ring
            · have hj_ge : n - k ≤ j.val := by
                have hne_val : j.val ≠ j₀.val := fun h ↦ hjj0 (Fin.ext h)
                dsimp only [j₀] at hne_val
                omega
              have hi_rev_ne : i.rev ≠ j₀ := by
                intro heq
                have hv := congr_arg Fin.val heq
                simp only [Fin.val_rev, j₀] at hv
                omega
              have hprev := hX₀.2.2 i j hj_ge hij
              rw [Matrix.sub_apply, antiTranspose_apply] at hprev ⊢
              rw [hext_mul_other v i j hjj0, hext_mul_other v j.rev i.rev hi_rev_ne]
              exact hprev
      let v₀ : Fin k → R := M⁻¹.mulVec rhs
      have hv₀ : M.mulVec v₀ = rhs := by
        dsimp only [v₀]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hU, Matrix.one_mulVec]
      refine ⟨extCol v₀, (hext_iff v₀).mpr hv₀, ?_⟩
      intro X hX
      let truncX : Matrix (Fin n) (Fin n) R :=
        Matrix.of fun i j ↦ if j = j₀ then 0 else X i j
      have htrunc : PartialAntiSylvester A B k truncX := by
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij
          by_cases hj : j = j₀
          · simp [truncX, hj]
          · simp [truncX, hj, hX.1 i j hij]
        · intro i j hj
          by_cases hjj0 : j = j₀
          · simp [truncX, hjj0]
          · have hlt : j.val < n - (k + 1) := by
              have hne : j.val ≠ j₀.val := fun h ↦ hjj0 (Fin.ext h)
              dsimp only [j₀] at hne
              omega
            simp [truncX, hjj0, hX.2.1 i j hlt]
        · intro i j hj hij
          have hj_ne : j ≠ j₀ := by
            intro heq
            subst heq
            dsimp only [j₀] at hj
            omega
          have hi_rev_ne : i.rev ≠ j₀ := by
            intro heq
            have hv := congr_arg Fin.val heq
            simp only [Fin.val_rev, j₀] at hv
            omega
          have hmul1 : (A * truncX) i j = (A * X) i j := by
            simp [Matrix.mul_apply, truncX, hj_ne]
          have hmul2 : (A * truncX) j.rev i.rev = (A * X) j.rev i.rev := by
            simp [Matrix.mul_apply, truncX, hi_rev_ne]
          have hprev := hX.2.2 i j (by omega) hij
          rw [Matrix.sub_apply, antiTranspose_apply] at hprev ⊢
          rw [hmul1, hmul2]
          exact hprev
      have htrunc_eq : truncX = X₀ := hX₀_uniq truncX htrunc
      let vX : Fin k → R := fun s ↦ X (emb s) j₀
      have hX_eq_ext : X = extCol vX := by
        ext i j
        by_cases hjj0 : j = j₀
        · subst hjj0
          by_cases hge : n - k ≤ i.val
          · have h_emb : emb ⟨i.val - (n - k), by omega⟩ = i := by
              apply Fin.ext
              rw [hemb_val]
              dsimp only
              omega
            simp only [extCol, Matrix.of_apply, ↓reduceIte, vX, h_emb]
            symm
            rw [dite_eq_left_iff]
            omega
          · have hle : i ≤ j₀ := by
              rw [Fin.le_iff_val_le_val]
              dsimp only [j₀]
              omega
            have hXi : X i j₀ = 0 := hX.1 i j₀ hle
            simp only [extCol, Matrix.of_apply, ↓reduceIte, hXi]
            symm
            exact dite_eq_right_iff.mpr fun hge' ↦ absurd hge' hge
        · have ht := congr_fun (congr_fun htrunc_eq i) j
          simpa [truncX, extCol, hjj0] using ht
      rw [hX_eq_ext] at hX ⊢
      have hvX : M.mulVec vX = rhs := (hext_iff vX).mp hX
      have hv_eq : vX = v₀ := by
        calc
          vX = (1 : Matrix (Fin k) (Fin k) R).mulVec vX := (Matrix.one_mulVec vX).symm
          _ = (M⁻¹ * M).mulVec vX := by rw [Matrix.nonsing_inv_mul M hU]
          _ = M⁻¹.mulVec (M.mulVec vX) := (Matrix.mulVec_mulVec vX M⁻¹ M).symm
          _ = v₀ := by rw [hvX]
      rw [hv_eq]

/-- Over any commutative ring, if every `m × m` upper-right submatrix of `A` (`1 ≤ m ≤ n`) has unit
determinant and `B` is anti-skew-symmetric with zero anti-diagonal, then there exists a unique
strictly lower-triangular matrix `X` satisfying `A * X - antiTranspose (A * X) = B`. -/
theorem existsUnique_strictlyLowerTriangular_sub_antiTranspose {R : Type*} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ (m : ℕ), 1 ≤ m → ∀ (hmn : m ≤ n), IsUnit (upperRightSubmatrix A m hmn).det)
    (hB_diag : ∀ i : Fin n, B i i.rev = 0)
    (hB_anti : antiTranspose B = -B) :
    ∃! X : Matrix (Fin n) (Fin n) R,
      IsStrictlyLowerTriangular X ∧ A * X - antiTranspose (A * X) = B := by
  have hpart := existsUnique_partialAntiSylvester (B := B) hA n le_rfl
  suffices hiff :
      ∀ X : Matrix (Fin n) (Fin n) R,
        PartialAntiSylvester A B n X ↔
          IsStrictlyLowerTriangular X ∧ A * X - antiTranspose (A * X) = B by
    simpa only [hiff] using hpart
  intro X
  constructor
  · rintro ⟨hlow, _, h_upper⟩
    refine ⟨hlow, ?_⟩
    ext i j
    rcases lt_trichotomy (i.val + j.val) (n - 1) with hlt | heq | hgt
    · exact h_upper i j (by simp) hlt
    · have hj_rev : j = i.rev := by
        ext
        simp only [Fin.val_rev]
        have hi := i.isLt
        omega
      subst hj_rev
      rw [Matrix.sub_apply, antiTranspose_apply, Fin.rev_rev, sub_self, hB_diag i]
    · have hrev_lt : j.rev.val + i.rev.val < n - 1 := by
        simp only [Fin.val_rev]
        have hi := i.isLt
        have hj := j.isLt
        omega
      have h_symm := h_upper j.rev i.rev (by simp) hrev_lt
      rw [Matrix.sub_apply, antiTranspose_apply, Fin.rev_rev, Fin.rev_rev] at h_symm
      rw [Matrix.sub_apply, antiTranspose_apply]
      have hB_ij : B j.rev i.rev = -B i j := by
        have h := congr_fun (congr_fun hB_anti i) j
        simpa using h
      rw [hB_ij] at h_symm
      calc
        (A * X) i j - (A * X) j.rev i.rev = -((A * X) j.rev i.rev - (A * X) i j) := by ring
        _ = -(-B i j) := by rw [h_symm]
        _ = B i j := neg_neg (B i j)
  · rintro ⟨hlow, hEq⟩
    refine ⟨hlow, fun _ j hj ↦ ?_, fun i j _ _ ↦ ?_⟩
    · omega
    · rw [hEq]

/-- Over any field, if every `m × m` upper-right submatrix of `A` (`1 ≤ m ≤ n`) has nonzero
determinant and `B` is anti-skew-symmetric with zero anti-diagonal, then there exists a unique
strictly lower-triangular matrix `X` satisfying `A * X - antiTranspose (A * X) = B`. -/
theorem existsUnique_strictlyLowerTriangular_sub_antiTranspose_field {k : Type*} [Field k] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) k}
    (hA : ∀ (m : ℕ), 1 ≤ m → ∀ (hmn : m ≤ n), (upperRightSubmatrix A m hmn).det ≠ 0)
    (hB_diag : ∀ i : Fin n, B i i.rev = 0)
    (hB_anti : antiTranspose B = -B) :
    ∃! X : Matrix (Fin n) (Fin n) k,
      IsStrictlyLowerTriangular X ∧ A * X - antiTranspose (A * X) = B :=
  existsUnique_strictlyLowerTriangular_sub_antiTranspose
    (fun m hm hmn ↦ (hA m hm hmn).isUnit) hB_diag hB_anti

/-- Over any commutative ring where the lower-left binomial minors of `binomialLowerMatrix R N`
are units, for every anti-skew-symmetric `B` with zero anti-diagonal there exists a unique strictly
lower-triangular `C` solving `Λ * C + (-antiTranspose C) * Λ = B` for
`Λ = (binomialLowerMatrix R N).transpose`. -/
theorem existsUnique_strictlyLowerTriangular_binomial_sylvester {R : Type*} [CommRing R] {N : ℕ}
    {B : Matrix (Fin N) (Fin N) R}
    (hA : ∀ (m : ℕ), 1 ≤ m → ∀ (hm : m ≤ N), IsUnit (binomialLowerLeftSubmatrix R N m hm).det)
    (hB_diag : ∀ i : Fin N, B i i.rev = 0)
    (hB_anti : antiTranspose B = -B) :
    ∃! C : Matrix (Fin N) (Fin N) R,
      IsStrictlyLowerTriangular C ∧
        (binomialLowerMatrix R N).transpose * C +
          (-antiTranspose C) * (binomialLowerMatrix R N).transpose = B := by
  have hA' : ∀ (m : ℕ), 1 ≤ m → ∀ (hm : m ≤ N),
      IsUnit (upperRightSubmatrix (binomialLowerMatrix R N).transpose m hm).det := by
    intro m hm1 hm
    rw [upperRightSubmatrix_binomialLowerMatrix_transpose, Matrix.det_transpose]
    exact hA m hm1 hm
  have heq : ∀ C : Matrix (Fin N) (Fin N) R,
      (binomialLowerMatrix R N).transpose * C -
          antiTranspose ((binomialLowerMatrix R N).transpose * C) =
        (binomialLowerMatrix R N).transpose * C +
          (-antiTranspose C) * (binomialLowerMatrix R N).transpose := by
    intro C
    rw [antiTranspose_mul, antiTranspose_binomialLowerMatrix_transpose, sub_eq_add_neg, neg_mul]
  simpa only [heq] using
    existsUnique_strictlyLowerTriangular_sub_antiTranspose hA' hB_diag hB_anti

/-- Over any commutative ring where the lower-left binomial minors of `binomialLowerMatrix R N`
are units, for every anti-skew-symmetric `B` with zero anti-diagonal there exists a strictly
lower-triangular `C` solving `Λ * C + (-antiTranspose C) * Λ = B` for
`Λ = (binomialLowerMatrix R N).transpose`. -/
theorem exists_strictlyLowerTriangular_binomial_sylvester {R : Type*} [CommRing R] {N : ℕ}
    {B : Matrix (Fin N) (Fin N) R}
    (hA : ∀ (m : ℕ), 1 ≤ m → ∀ (hm : m ≤ N), IsUnit (binomialLowerLeftSubmatrix R N m hm).det)
    (hB_diag : ∀ i : Fin N, B i i.rev = 0)
    (hB_anti : antiTranspose B = -B) :
    ∃ C : Matrix (Fin N) (Fin N) R,
      IsStrictlyLowerTriangular C ∧
        (binomialLowerMatrix R N).transpose * C +
          (-antiTranspose C) * (binomialLowerMatrix R N).transpose = B :=
  (existsUnique_strictlyLowerTriangular_binomial_sylvester hA hB_diag hB_anti).exists

/-- Over any characteristic-zero field, for every anti-skew-symmetric `B` with zero anti-diagonal
there exists a unique strictly lower-triangular `C` solving `Λ * C + (-antiTranspose C) * Λ = B`
for `Λ = (binomialLowerMatrix k N).transpose`. -/
theorem existsUnique_strictlyLowerTriangular_binomial_sylvester_charZero {k : Type*} [Field k]
    [CharZero k] {N : ℕ} {B : Matrix (Fin N) (Fin N) k}
    (hB_diag : ∀ i : Fin N, B i i.rev = 0)
    (hB_anti : antiTranspose B = -B) :
    ∃! C : Matrix (Fin N) (Fin N) k,
      IsStrictlyLowerTriangular C ∧
        (binomialLowerMatrix k N).transpose * C +
          (-antiTranspose C) * (binomialLowerMatrix k N).transpose = B :=
  existsUnique_strictlyLowerTriangular_binomial_sylvester
    (fun _ _ hm ↦ (det_binomialLowerLeftSubmatrix_ne_zero k hm).isUnit) hB_diag hB_anti

/-- Over any characteristic-zero field, for every anti-skew-symmetric `B` with zero anti-diagonal
there exists a strictly lower-triangular `C` solving `Λ * C + (-antiTranspose C) * Λ = B` for
`Λ = (binomialLowerMatrix k N).transpose`. -/
theorem exists_strictlyLowerTriangular_binomial_sylvester_charZero {k : Type*} [Field k]
    [CharZero k] {N : ℕ} {B : Matrix (Fin N) (Fin N) k}
    (hB_diag : ∀ i : Fin N, B i i.rev = 0)
    (hB_anti : antiTranspose B = -B) :
    ∃ C : Matrix (Fin N) (Fin N) k,
      IsStrictlyLowerTriangular C ∧
        (binomialLowerMatrix k N).transpose * C +
          (-antiTranspose C) * (binomialLowerMatrix k N).transpose = B :=
  (existsUnique_strictlyLowerTriangular_binomial_sylvester_charZero hB_diag hB_anti).exists

end Papers.arxiv_2112_10207
