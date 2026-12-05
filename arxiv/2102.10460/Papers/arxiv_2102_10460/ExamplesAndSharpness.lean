module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of Matrices into Potent and Square-Zero Matrices", arXiv:2102.10460v1,
   https://arxiv.org/abs/2102.10460v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2102_10460.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Concrete Decomposition Example, Sharpness Counterexamples, and Open Conjecture

This module formalizes the parametric $8 \times 8$ decomposition example over $\mathbb{Z}_4$,
both sharpness counterexamples showing that the square-zero Jacobson radical hypothesis cannot be
dropped, and the closing open conjecture on matrices over $\mathbb{Z}_{p^m}$, formalized under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.10460».exampleBaseMatrix`,
  `Papers.«arxiv-2102.10460».exampleMatrix`,
  `Papers.«arxiv-2102.10460».examplePotentPart`,
  `Papers.«arxiv-2102.10460».exampleSqZeroPart`:
  parametric $8 \times 8$ matrix family over `ZMod 4` together with its $43$-potent and
  square-zero Peirce summands (`examplePotentPart_pow_43`, `isSquareZero_exampleSqZeroPart`,
  `isPotentAddSquareZero_exampleMatrix`).
* `Papers.«arxiv-2102.10460».not_isPotentAddSquareZero_of_commute_of_pow_three_eq_zero`:
  general algebraic obstruction showing that no central element `A` with `A ^ 2 ≠ 0` and
  `A ^ 3 = 0` admits a potent-plus-square-zero decomposition.
* `Papers.«arxiv-2102.10460».not_isPotentAddSquareZero_two_mul_one_zmod_eight`:
  counterexample `2 • 1` in `Matrix (Fin n) (Fin n) (ZMod 8)` for every `n ≥ 1`.
* `Papers.«arxiv-2102.10460».CharFourCubeZeroRing`,
  `Papers.«arxiv-2102.10460».charFourCubeZeroElem`,
  `Papers.«arxiv-2102.10460».not_isPotentAddSquareZero_scalar_charFourCubeZeroRing`:
  finite commutative ring $\mathbb{Z}_4[x]/((x^2+x+1)^3)$ of characteristic $4$ whose Jacobson
  radical does not have square zero, together with the induced non-decomposable scalar matrix for
  every `n ≥ 1`.
* `Papers.«arxiv-2102.10460».PrimeSqCubeZeroRing`,
  `Papers.«arxiv-2102.10460».primeSqCubeZeroElem`,
  `Papers.«arxiv-2102.10460».not_isPotentAddSquareZero_scalar_primeSqCubeZeroRing`,
  `Papers.«arxiv-2102.10460».exists_finite_commRing_charP_prime_sq_not_isPotentAddSquareZero`:
  arbitrary-prime family $\mathbb{Z}_{p^2}[x]/(x^3)$ of finite commutative rings of characteristic
  $p^2$ whose Jacobson radical does not have square zero, witnessing non-decomposable scalar
  matrices for every prime `p` and every `n ≥ 1`.
* `Papers.«arxiv-2102.10460».IsPotentAddNilpotentOrderLE`,
  `Papers.«arxiv-2102.10460».PotentNilpotentBoundConjecture`:
  formalization of the closing conjecture for `Matrix (Fin n) (Fin n) (ZMod (p ^ m))` and proof
  that the nilpotency bound `m` is sharp at `(m, p) = (3, 2)`.

## Source correspondence

In `main.tex` (arXiv:2102.10460v1):

* Example 2.8 (lines 264–425): `exampleBaseMatrix`, `exampleMatrix`, `exampleHatP`, `exampleHatN`,
  `exampleIdempotentE`, `examplePotentPart`, `exampleSqZeroPart`, `exampleHatP_pow_42`,
  `examplePotentPart_pow_43`, `isSquareZero_exampleSqZeroPart`, and
  `isPotentAddSquareZero_exampleMatrix`. In `0`-indexed `Fin 8`, the boxed `1` and `3` in the
  displayed $8 \times 8$ matrices (lines 311, 325, 368, 398) sit at `(3, 5)` (top-right corner of
  the second $3 \times 3$ diagonal block; the subscripts `e_{4,7}` on lines 319, 333, 335 carry a
  column-index typo for 1-indexed row 4, column 6).
* Remark 2.9 (lines 429–441):
  `not_isPotentAddSquareZero_of_commute_of_pow_three_eq_zero`,
  `not_isPotentAddSquareZero_two_mul_one_zmod_eight`, `CharFourCubeZeroRing`,
  `finite_charFourCubeZeroRing`, `charP_charFourCubeZeroRing`,
  `ringJacobson_sq_ne_bot_charFourCubeZeroRing`,
  `not_isPotentAddSquareZero_scalar_charFourCubeZeroRing`, `PrimeSqCubeZeroRing`,
  `primeSqCubeZeroElem`, `finite_primeSqCubeZeroRing`, `charP_primeSqCubeZeroRing`,
  `primeSqCubeZeroElem_sq_ne_zero`, `primeSqCubeZeroElem_cube_eq_zero`,
  `ringJacobson_sq_ne_bot_primeSqCubeZeroRing`,
  `not_isPotentAddSquareZero_scalar_primeSqCubeZeroRing`, and
  `exists_finite_commRing_charP_prime_sq_not_isPotentAddSquareZero`.
* Conjecture (lines 497–501): `IsPotentAddNilpotentOrderLE`, `PotentNilpotentBoundConjecture`,
  `isPotentAddNilpotentOrderLE_two_iff`, and `sharpness_potentNilpotentBound_three_two`.
-/

@[expose] public section

namespace Papers.arxiv_2102_10460

/-! ### Parametric $8 \times 8$ example over `ZMod 4` -/

section ConcreteExample

/-- Base matrix $\bar{A} \in M_8(\mathbb{Z}_4)$ in rational canonical form modulo $2$, with
diagonal companion blocks for $x^3 + x^2 + 1$, $x^3$, $x$, and $x$. -/
def exampleBaseMatrix : Matrix (Fin 8) (Fin 8) (ZMod 4) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => 1
    | 1, 0 => 1
    | 2, 1 => 1
    | 2, 2 => 1
    | 4, 3 => 1
    | 5, 4 => 1
    | _, _ => 0

/-- Parametric $8 \times 8$ matrix `exampleBaseMatrix + 2 * B` over `ZMod 4`. -/
def exampleMatrix (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) : Matrix (Fin 8) (Fin 8) (ZMod 4) :=
  exampleBaseMatrix + 2 * B

/-- Definitional expansion of `exampleMatrix`. -/
theorem exampleMatrix_def (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) :
    exampleMatrix B = exampleBaseMatrix + 2 * B :=
  rfl

/-- Lift `P̂` obtained from `exampleBaseMatrix` by adding `1` in the top-right entry `(3, 5)` of
the second $3 \times 3$ diagonal block. -/
def exampleHatP : Matrix (Fin 8) (Fin 8) (ZMod 4) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => 1
    | 1, 0 => 1
    | 2, 1 => 1
    | 2, 2 => 1
    | 3, 5 => 1
    | 4, 3 => 1
    | 5, 4 => 1
    | _, _ => 0

/-- Square-zero lift `N̂` with `3` (`= -1` in `ZMod 4`) at entry `(3, 5)` and `0` elsewhere. -/
def exampleHatN : Matrix (Fin 8) (Fin 8) (ZMod 4) :=
  Matrix.of fun i j ↦ if i.1 = 3 ∧ j.1 = 5 then 3 else 0

/-- Diagonal idempotent `E = diag(1, 1, 1, 1, 1, 1, 0, 0)` in `M₈(ZMod 4)`. -/
def exampleIdempotentE : Matrix (Fin 8) (Fin 8) (ZMod 4) :=
  Matrix.of fun i j ↦ if i = j ∧ i.1 < 6 then 1 else 0

/-- Peirce potent summand of `exampleMatrix B`. -/
def examplePotentPart (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) : Matrix (Fin 8) (Fin 8) (ZMod 4) :=
  exampleHatP +
    exampleIdempotentE * (2 * B) * exampleIdempotentE +
    (1 - exampleIdempotentE) * (2 * B) * exampleIdempotentE +
    exampleIdempotentE * (2 * B) * (1 - exampleIdempotentE)

/-- Peirce square-zero summand of `exampleMatrix B`. -/
def exampleSqZeroPart (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) : Matrix (Fin 8) (Fin 8) (ZMod 4) :=
  exampleHatN + (1 - exampleIdempotentE) * (2 * B) * (1 - exampleIdempotentE)

private def exBlock1 : Matrix (Fin 3) (Fin 3) (ZMod 4) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => 1
    | 1, 0 => 1
    | 2, 1 => 1
    | 2, 2 => 1
    | _, _ => 0

private def exBlock2 : Matrix (Fin 3) (Fin 3) (ZMod 4) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => 1
    | 1, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

private def exBlock1Residual : Matrix (Fin 3) (Fin 3) (ZMod 4) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 2, 1 => 1
    | _, _ => 0

private def block8 {R : Type*} [Zero R] (A B : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j ↦
    if hi : i.1 < 3 then
      if hj : j.1 < 3 then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if hi6 : i.1 < 6 then
      if hj3 : 3 ≤ j.1 then
        if hj6 : j.1 < 6 then B ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ else 0
      else 0
    else 0

private lemma block8_add {R : Type*} [AddZeroClass R] (A₁ A₂ B₁ B₂ : Matrix (Fin 3) (Fin 3) R) :
    block8 A₁ B₁ + block8 A₂ B₂ = block8 (A₁ + A₂) (B₁ + B₂) := by
  ext i j
  simp only [Matrix.add_apply, block8, Matrix.of_apply]
  split_ifs <;> simp

private lemma block8_smul {R : Type*} [Zero R] [SMulZeroClass ℕ R] (c : ℕ)
    (A B : Matrix (Fin 3) (Fin 3) R) :
    c • block8 A B = block8 (c • A) (c • B) := by
  ext i j
  simp only [Matrix.smul_apply, block8, Matrix.of_apply]
  split_ifs <;> simp

private lemma block8_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    (A₁ A₂ B₁ B₂ : Matrix (Fin 3) (Fin 3) R) :
    block8 A₁ B₁ * block8 A₂ B₂ = block8 (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [block8, Matrix.of_apply]
  by_cases hi3 : i.1 < 3
  · by_cases hj3 : j.1 < 3
    · simp only [hi3, hj3, ↓reduceDIte]
      rw [Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_three]
      simp
    · simp only [hi3, hj3, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk3 : k.1 < 3
      · simp [hk3]
      · simp [hk3]
  · by_cases hi6 : i.1 < 6
    · by_cases hj3 : 3 ≤ j.1
      · by_cases hj6 : j.1 < 6
        · simp only [hi3, hi6, hj3, hj6, ↓reduceDIte]
          rw [Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_three]
          simp
        · simp only [hi3, hi6, hj3, hj6, ↓reduceDIte]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk3 : 3 ≤ k.1 <;> by_cases hk6 : k.1 < 6 <;> simp [hk3, hk6]
      · simp only [hi3, hi6, hj3, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk3 : 3 ≤ k.1 <;> by_cases hk6 : k.1 < 6 <;> simp [hk3, hk6]
    · simp only [hi3, hi6, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp

private lemma block8_pow {R : Type*} [Semiring R] (A B : Matrix (Fin 3) (Fin 3) R) :
    ∀ k : ℕ, 1 ≤ k → block8 A B ^ k = block8 (A ^ k) (B ^ k)
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    rw [pow_succ, block8_pow A B (k + 1) (by omega), block8_mul, pow_succ A (k + 1),
      pow_succ B (k + 1)]

private lemma exampleHatP_eq_block8 : exampleHatP = block8 exBlock1 exBlock2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma exampleIdempotentE_eq_block8 :
    exampleIdempotentE = block8 (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma exBlock1_pow_seven : exBlock1 ^ 7 = 1 + 2 * exBlock1Residual := by
  have h2 : exBlock1 ^ 2 = (Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 1 => 1 | 0, 2 => 1
      | 1, 2 => 1
      | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1
      | _, _ => 0 : Matrix (Fin 3) (Fin 3) (ZMod 4)) := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h4 : exBlock1 ^ 4 = (Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 2
      | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1
      | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3
      | _, _ => 0 : Matrix (Fin 3) (Fin 3) (ZMod 4)) := by
    rw [show exBlock1 ^ 4 = exBlock1 ^ 2 * exBlock1 ^ 2 from by rw [← pow_add], h2]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [show exBlock1 ^ 7 = exBlock1 * (exBlock1 ^ 2 * exBlock1 ^ 4) from by
    rw [← pow_add, ← pow_succ'], h2, h4]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma exBlock1_pow_fourteen : exBlock1 ^ 14 = 1 := by
  rw [show (14 : ℕ) = 7 * 2 from rfl, pow_mul, exBlock1_pow_seven]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma exBlock1_pow_twentyone : exBlock1 ^ 21 = 1 + 2 * exBlock1Residual := by
  rw [show (21 : ℕ) = 14 + 7 from rfl, pow_add, exBlock1_pow_fourteen, one_mul,
    exBlock1_pow_seven]

private lemma exBlock1_pow_fortytwo : exBlock1 ^ 42 = 1 := by
  rw [show (42 : ℕ) = 14 * 3 from rfl, pow_mul, exBlock1_pow_fourteen, one_pow]

private lemma exBlock2_pow_three : exBlock2 ^ 3 = 1 := by
  rw [pow_succ, pow_succ, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma exBlock2_pow_twentyone : exBlock2 ^ 21 = 1 := by
  rw [show (21 : ℕ) = 3 * 7 from rfl, pow_mul, exBlock2_pow_three, one_pow]

private lemma exBlock2_pow_fortytwo : exBlock2 ^ 42 = 1 := by
  rw [show (42 : ℕ) = 3 * 14 from rfl, pow_mul, exBlock2_pow_three, one_pow]

private lemma two_mul_eq_nsmul {n : ℕ} (X : Matrix (Fin n) (Fin n) (ZMod 4)) :
    (2 : Matrix (Fin n) (Fin n) (ZMod 4)) * X = (2 : ℕ) • X :=
  (nsmul_eq_mul 2 X).symm

private lemma two_mul_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) (ZMod 4)) (i j : Fin n) :
    ((2 : Matrix (Fin n) (Fin n) (ZMod 4)) * X) i j = 2 * X i j := by
  rw [two_mul_eq_nsmul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]

private lemma two_mul_mul_two_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) (ZMod 4)) :
    (2 * X) * (2 * Y) = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [two_mul_apply X i k, two_mul_apply Y k j]
  calc
    2 * X i k * (2 * Y k j) = (4 : ZMod 4) * (X i k * Y k j) := by ring
    _ = 0 := by rw [show (4 : ZMod 4) = 0 from by decide, zero_mul]

private lemma four_eq_zero_matrix {n : ℕ} : (4 : Matrix (Fin n) (Fin n) (ZMod 4)) = 0 := by
  change ((4 : ℕ) : Matrix (Fin n) (Fin n) (ZMod 4)) = 0
  rw [← Matrix.diagonal_natCast, show ((4 : ℕ) : ZMod 4) = 0 from by decide, Matrix.diagonal_zero]

private lemma four_mul_eq_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) (ZMod 4)) :
    (4 : Matrix (Fin n) (Fin n) (ZMod 4)) * X = 0 := by
  rw [four_eq_zero_matrix, zero_mul]

private lemma two_mul_comm_left {n : ℕ} (L X : Matrix (Fin n) (Fin n) (ZMod 4)) :
    L * (2 * X) = 2 * (L * X) := by
  rw [two_mul_eq_nsmul, mul_smul_comm, ← two_mul_eq_nsmul]

private lemma two_mul_comm_right {n : ℕ} (X R : Matrix (Fin n) (Fin n) (ZMod 4)) :
    (2 * X) * R = 2 * (X * R) := by
  rw [two_mul_eq_nsmul, smul_mul_assoc, ← two_mul_eq_nsmul]

private lemma two_mul_mul_mid_two_mul {n : ℕ} (X Z Y : Matrix (Fin n) (Fin n) (ZMod 4)) :
    (2 * X) * Z * (2 * Y) = 0 := by
  rw [two_mul_comm_right, two_mul_mul_two_mul]

private lemma pow_add_two_mul_exists {n : ℕ} (A W : Matrix (Fin n) (Fin n) (ZMod 4)) :
    ∀ k : ℕ, ∃ Z : Matrix (Fin n) (Fin n) (ZMod 4), (A + 2 * W) ^ k = A ^ k + 2 * Z
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨Z, hZ⟩ := pow_add_two_mul_exists A W k
    refine ⟨A ^ k * W + Z * A, ?_⟩
    rw [pow_succ, hZ, add_mul, mul_add, mul_add, two_mul_mul_two_mul, add_zero, ← pow_succ,
      two_mul_comm_left, two_mul_comm_right, mul_add, add_assoc]

/-- `exampleHatP + exampleHatN = exampleBaseMatrix`. -/
theorem exampleHatP_add_exampleHatN : exampleHatP + exampleHatN = exampleBaseMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `exampleHatN` is square-zero. -/
theorem isSquareZero_exampleHatN : IsSquareZero exampleHatN := by
  rw [isSquareZero_iff, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `exampleHatP ^ 42 = exampleIdempotentE`. -/
theorem exampleHatP_pow_42 : exampleHatP ^ 42 = exampleIdempotentE := by
  rw [exampleHatP_eq_block8, block8_pow _ _ 42 (by decide), exBlock1_pow_fortytwo,
    exBlock2_pow_fortytwo, exampleIdempotentE_eq_block8]

/-- `exampleIdempotentE` is idempotent. -/
theorem isIdempotentElem_exampleIdempotentE : IsIdempotentElem exampleIdempotentE := by
  rw [IsIdempotentElem, exampleIdempotentE_eq_block8, block8_mul, one_mul]

/-- `exampleIdempotentE * exampleHatP = exampleHatP`. -/
theorem exampleIdempotentE_mul_exampleHatP : exampleIdempotentE * exampleHatP = exampleHatP := by
  rw [exampleIdempotentE_eq_block8, exampleHatP_eq_block8, block8_mul, one_mul, one_mul]

/-- `exampleHatP * exampleIdempotentE = exampleHatP`. -/
theorem exampleHatP_mul_exampleIdempotentE : exampleHatP * exampleIdempotentE = exampleHatP := by
  rw [exampleIdempotentE_eq_block8, exampleHatP_eq_block8, block8_mul, mul_one, mul_one]

/-- `exampleIdempotentE * exampleHatN = exampleHatN`. -/
theorem exampleIdempotentE_mul_exampleHatN : exampleIdempotentE * exampleHatN = exampleHatN := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `exampleHatN * exampleIdempotentE = exampleHatN`. -/
theorem exampleHatN_mul_exampleIdempotentE : exampleHatN * exampleIdempotentE = exampleHatN := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma E_mul_apply (M : Matrix (Fin 8) (Fin 8) (ZMod 4)) (i j : Fin 8) :
    (exampleIdempotentE * M) i j = if i.1 < 6 then M i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [exampleIdempotentE, Matrix.of_apply, true_and]
    split_ifs <;> simp
  · intro k _ hki
    simp [exampleIdempotentE, hki.symm]
  · simp

private lemma mul_E_apply (M : Matrix (Fin 8) (Fin 8) (ZMod 4)) (i j : Fin 8) :
    (M * exampleIdempotentE) i j = if j.1 < 6 then M i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [exampleIdempotentE, Matrix.of_apply, true_and]
    split_ifs <;> simp
  · intro k _ hkj
    simp [exampleIdempotentE, hkj]
  · simp

private lemma one_sub_E_mul_apply (M : Matrix (Fin 8) (Fin 8) (ZMod 4)) (i j : Fin 8) :
    ((1 - exampleIdempotentE) * M) i j = if 6 ≤ i.1 then M i j else 0 := by
  rw [sub_mul, one_mul, Matrix.sub_apply, E_mul_apply]
  by_cases hi : i.1 < 6
  · have hi6 : ¬ 6 ≤ i.1 := by omega
    simp [hi, hi6]
  · have hi6 : 6 ≤ i.1 := by omega
    simp [hi, hi6]

private lemma mul_one_sub_E_apply (M : Matrix (Fin 8) (Fin 8) (ZMod 4)) (i j : Fin 8) :
    (M * (1 - exampleIdempotentE)) i j = if 6 ≤ j.1 then M i j else 0 := by
  rw [mul_sub, mul_one, Matrix.sub_apply, mul_E_apply]
  by_cases hj : j.1 < 6
  · have hj6 : ¬ 6 ≤ j.1 := by omega
    simp [hj, hj6]
  · have hj6 : 6 ≤ j.1 := by omega
    simp [hj, hj6]

/-- Entrywise characterization of `examplePotentPart B`: it adds `2 * B i j` to `exampleHatP i j`
outside the bottom-right $2 \times 2$ block `6 ≤ i.1 ∧ 6 ≤ j.1`. -/
theorem examplePotentPart_apply (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) (i j : Fin 8) :
    examplePotentPart B i j =
      exampleHatP i j + if 6 ≤ i.1 ∧ 6 ≤ j.1 then 0 else 2 * B i j := by
  let V : Matrix (Fin 8) (Fin 8) (ZMod 4) := 2 * B
  have hV : V i j = 2 * B i j := two_mul_apply B i j
  rw [examplePotentPart, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
  change exampleHatP i j + (exampleIdempotentE * V * exampleIdempotentE) i j +
      ((1 - exampleIdempotentE) * V * exampleIdempotentE) i j +
      (exampleIdempotentE * V * (1 - exampleIdempotentE)) i j =
    exampleHatP i j + if 6 ≤ i.1 ∧ 6 ≤ j.1 then 0 else 2 * B i j
  rw [mul_E_apply, E_mul_apply, mul_E_apply, one_sub_E_mul_apply, mul_one_sub_E_apply, E_mul_apply,
    hV]
  by_cases hi : i.1 < 6 <;> by_cases hj : j.1 < 6
  · have hi6 : ¬ 6 ≤ i.1 := by omega
    have hj6 : ¬ 6 ≤ j.1 := by omega
    simp [hi, hj, hi6, hj6]
  · have hi6 : ¬ 6 ≤ i.1 := by omega
    have hj6 : 6 ≤ j.1 := by omega
    simp [hi, hj, hi6, hj6]
  · have hi6 : 6 ≤ i.1 := by omega
    have hj6 : ¬ 6 ≤ j.1 := by omega
    simp [hi, hj, hi6, hj6]
  · have hi6 : 6 ≤ i.1 := by omega
    have hj6 : 6 ≤ j.1 := by omega
    simp [hi, hj, hi6, hj6]

/-- Entrywise characterization of `exampleSqZeroPart B`: it adds `2 * B i j` to `exampleHatN i j`
on the bottom-right $2 \times 2$ block `6 ≤ i.1 ∧ 6 ≤ j.1`. -/
theorem exampleSqZeroPart_apply (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) (i j : Fin 8) :
    exampleSqZeroPart B i j =
      exampleHatN i j + if 6 ≤ i.1 ∧ 6 ≤ j.1 then 2 * B i j else 0 := by
  let V : Matrix (Fin 8) (Fin 8) (ZMod 4) := 2 * B
  have hV : V i j = 2 * B i j := two_mul_apply B i j
  rw [exampleSqZeroPart, Matrix.add_apply]
  change exampleHatN i j + ((1 - exampleIdempotentE) * V * (1 - exampleIdempotentE)) i j =
    exampleHatN i j + if 6 ≤ i.1 ∧ 6 ≤ j.1 then 2 * B i j else 0
  rw [mul_one_sub_E_apply, one_sub_E_mul_apply, hV]
  by_cases hi6 : 6 ≤ i.1 <;> by_cases hj6 : 6 ≤ j.1 <;> simp [hi6, hj6]

private lemma sq_idem_add_two_mul {E W : Matrix (Fin 8) (Fin 8) (ZMod 4)}
    (hE : IsIdempotentElem E) (hEW : E * (2 * W) = 2 * W) (hWE : (2 * W) * E = 2 * W) :
    (E + 2 * W) ^ 2 = E := by
  rw [sq, add_mul, mul_add, mul_add, hE.eq, hEW, hWE, two_mul_mul_two_mul, add_zero]
  have h4 : 2 * W + 2 * W = 0 := by
    rw [← add_mul, show (2 : Matrix (Fin 8) (Fin 8) (ZMod 4)) + 2 = 4 from by norm_num,
      four_mul_eq_zero]
  rw [add_assoc, h4, add_zero]

private lemma corner_potent_pow_42 (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) :
    (exampleHatP + exampleIdempotentE * (2 * B) * exampleIdempotentE) ^ 42 =
      exampleIdempotentE := by
  let E := exampleIdempotentE
  let P0 := exampleHatP + E * (2 * B) * E
  have hE : IsIdempotentElem E := isIdempotentElem_exampleIdempotentE
  have hEP0 : E * P0 = P0 := by
    dsimp [P0]
    rw [mul_add, exampleIdempotentE_mul_exampleHatP]
    have hE2 : E * (E * (2 * B) * E) = E * (2 * B) * E := by
      calc
        E * (E * (2 * B) * E) = (E * E) * (2 * B) * E := by noncomm_ring
        _ = E * (2 * B) * E := by rw [hE.eq]
    rw [hE2]
  have hP0E : P0 * E = P0 := by
    dsimp [P0]
    rw [add_mul, exampleHatP_mul_exampleIdempotentE]
    have hE2 : E * (2 * B) * E * E = E * (2 * B) * E := by
      calc
        E * (2 * B) * E * E = E * (2 * B) * (E * E) := by noncomm_ring
        _ = E * (2 * B) * E := by rw [hE.eq]
    rw [hE2]
  have hE_P0_pow : ∀ k : ℕ, 1 ≤ k → E * P0 ^ k = P0 ^ k := fun k hk ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ', ← mul_assoc, hEP0]
  have hP0_pow_E : ∀ k : ℕ, 1 ≤ k → P0 ^ k * E = P0 ^ k := fun k hk ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ, mul_assoc, hP0E]
  have hU_eq : E * (2 * B) * E = 2 * (E * B * E) := by
    rw [two_mul_comm_left, two_mul_comm_right]
  have hP0_21 : ∃ W : Matrix (Fin 8) (Fin 8) (ZMod 4), P0 ^ 21 = exampleHatP ^ 21 + 2 * W := by
    dsimp [P0]
    rw [hU_eq]
    exact pow_add_two_mul_exists exampleHatP (E * B * E) 21
  have hhat21 : exampleHatP ^ 21 = E + 2 * block8 exBlock1Residual 0 := by
    change exampleHatP ^ 21 = exampleIdempotentE + 2 * block8 exBlock1Residual 0
    rw [exampleHatP_eq_block8, block8_pow _ _ 21 (by decide), exBlock1_pow_twentyone,
      exBlock2_pow_twentyone, exampleIdempotentE_eq_block8, two_mul_eq_nsmul,
      two_mul_eq_nsmul, block8_smul, smul_zero, block8_add, add_zero]
  obtain ⟨W, hW⟩ := hP0_21
  rw [hhat21] at hW
  let Z : Matrix (Fin 8) (Fin 8) (ZMod 4) := block8 exBlock1Residual 0 + W
  have hP0_21_eq : P0 ^ 21 = E + 2 * Z := by
    rw [hW, add_assoc, ← mul_add]
  have hEZ : E * (2 * Z) = 2 * Z := by
    have hsub : 2 * Z = P0 ^ 21 - E := eq_sub_of_add_eq' hP0_21_eq.symm
    rw [hsub, mul_sub, hE_P0_pow 21 (by decide), hE.eq]
  have hZE : (2 * Z) * E = 2 * Z := by
    have hsub : 2 * Z = P0 ^ 21 - E := eq_sub_of_add_eq' hP0_21_eq.symm
    rw [hsub, sub_mul, hP0_pow_E 21 (by decide), hE.eq]
  change P0 ^ 42 = E
  rw [show (42 : ℕ) = 21 * 2 from rfl, pow_mul, hP0_21_eq]
  exact sq_idem_add_two_mul hE hEZ hZE

private lemma peirce_potent_pow_formula (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) :
    let E := exampleIdempotentE
    let P0 := exampleHatP + E * (2 * B) * E
    let X := (1 - E) * (2 * B) * E
    let Y := E * (2 * B) * (1 - E)
    ∀ k : ℕ, 1 ≤ k → (P0 + X + Y) ^ k = P0 ^ k + X * P0 ^ (k - 1) + P0 ^ (k - 1) * Y := by
  intro E P0 X Y k hk
  have hE : IsIdempotentElem E := isIdempotentElem_exampleIdempotentE
  have hE1E : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE.eq, sub_self]
  have h1EE : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hE.eq, sub_self]
  have hP0E : P0 * E = P0 := by
    dsimp [P0]
    rw [add_mul, exampleHatP_mul_exampleIdempotentE]
    have hE2 : E * (2 * B) * E * E = E * (2 * B) * E := by
      calc
        E * (2 * B) * E * E = E * (2 * B) * (E * E) := by noncomm_ring
        _ = E * (2 * B) * E := by rw [hE.eq]
    rw [hE2]
  have hEP0 : E * P0 = P0 := by
    dsimp [P0]
    rw [mul_add, exampleIdempotentE_mul_exampleHatP]
    have hE2 : E * (E * (2 * B) * E) = E * (2 * B) * E := by
      calc
        E * (E * (2 * B) * E) = (E * E) * (2 * B) * E := by noncomm_ring
        _ = E * (2 * B) * E := by rw [hE.eq]
    rw [hE2]
  have hP0X : P0 * X = 0 := by
    dsimp [X]
    calc
      P0 * ((1 - E) * (2 * B) * E) = (P0 * E) * ((1 - E) * (2 * B) * E) := by rw [hP0E]
      _ = P0 * (E * (1 - E)) * (2 * B) * E := by noncomm_ring
      _ = 0 := by rw [hE1E, mul_zero, zero_mul, zero_mul]
  have hYP0 : Y * P0 = 0 := by
    dsimp [Y]
    calc
      (E * (2 * B) * (1 - E)) * P0 = (E * (2 * B) * (1 - E)) * (E * P0) := by rw [hEP0]
      _ = E * (2 * B) * ((1 - E) * E) * P0 := by noncomm_ring
      _ = 0 := by rw [h1EE, mul_zero, zero_mul]
  have hX_two : X = 2 * ((1 - E) * B * E) := by
    dsimp [X]
    rw [two_mul_comm_left, two_mul_comm_right]
  have hY_two : Y = 2 * (E * B * (1 - E)) := by
    dsimp [Y]
    rw [two_mul_comm_left, two_mul_comm_right]
  have hXZ : ∀ Z : Matrix (Fin 8) (Fin 8) (ZMod 4), X * Z * X = 0 := fun Z ↦ by
    rw [hX_two]
    exact two_mul_mul_mid_two_mul _ Z _
  have hXZY : ∀ Z : Matrix (Fin 8) (Fin 8) (ZMod 4), X * Z * Y = 0 := fun Z ↦ by
    rw [hX_two, hY_two]
    exact two_mul_mul_mid_two_mul _ Z _
  have hYX : Y * X = 0 := by
    rw [hY_two, hX_two, two_mul_mul_two_mul]
  have hYY : Y * Y = 0 := by
    rw [hY_two, two_mul_mul_two_mul]
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hP0_k_X : P0 ^ k * X = 0 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [pow_succ, mul_assoc, hP0X, mul_zero]
    rw [pow_succ, ih]
    calc
      (P0 ^ k + X * P0 ^ (k - 1) + P0 ^ (k - 1) * Y) * (P0 + X + Y)
          = (P0 ^ k * P0 + P0 ^ k * X + P0 ^ k * Y) +
              (X * P0 ^ (k - 1) * P0 + X * P0 ^ (k - 1) * X + X * P0 ^ (k - 1) * Y) +
              (P0 ^ (k - 1) * (Y * P0) + P0 ^ (k - 1) * (Y * X) + P0 ^ (k - 1) * (Y * Y)) := by
          noncomm_ring
      _ = P0 ^ (k + 1) + X * P0 ^ k + P0 ^ k * Y := by
          rw [hP0_k_X, hXZ, hXZY, hYP0, hYX, hYY, ← pow_succ, mul_assoc X (P0 ^ (k - 1)) P0,
            ← pow_succ, Nat.sub_add_cancel hk]
          noncomm_ring

/-- `examplePotentPart B ^ 43 = examplePotentPart B` for every
`B : Matrix (Fin 8) (Fin 8) (ZMod 4)`. -/
theorem examplePotentPart_pow_43 (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) :
    examplePotentPart B ^ 43 = examplePotentPart B := by
  let E := exampleIdempotentE
  let P0 := exampleHatP + E * (2 * B) * E
  let X := (1 - E) * (2 * B) * E
  let Y := E * (2 * B) * (1 - E)
  have hE : IsIdempotentElem E := isIdempotentElem_exampleIdempotentE
  have hP_eq : examplePotentPart B = P0 + X + Y := by
    simp [examplePotentPart, P0, X, Y, E, add_assoc]
  have hP0_42 : P0 ^ 42 = E := corner_potent_pow_42 B
  have hP0_43 : P0 ^ 43 = P0 := by
    rw [pow_succ, hP0_42]
    dsimp [P0]
    rw [mul_add, exampleIdempotentE_mul_exampleHatP]
    calc
      exampleHatP + E * (E * (2 * B) * E) = exampleHatP + (E * E) * (2 * B) * E := by
        noncomm_ring
      _ = exampleHatP + E * (2 * B) * E := by rw [hE.eq]
  have hXE : X * E = X := by
    dsimp [X]
    calc
      (1 - E) * (2 * B) * E * E = (1 - E) * (2 * B) * (E * E) := by noncomm_ring
      _ = (1 - E) * (2 * B) * E := by rw [hE.eq]
  have hEY : E * Y = Y := by
    dsimp [Y]
    calc
      E * (E * (2 * B) * (1 - E)) = (E * E) * (2 * B) * (1 - E) := by noncomm_ring
      _ = E * (2 * B) * (1 - E) := by rw [hE.eq]
  rw [hP_eq, peirce_potent_pow_formula B 43 (by decide)]
  change P0 ^ 43 + X * P0 ^ 42 + P0 ^ 42 * Y = P0 + X + Y
  rw [hP0_43, hP0_42, hXE, hEY]

/-- `examplePotentPart B` is `43`-potent for every `B : Matrix (Fin 8) (Fin 8) (ZMod 4)`. -/
theorem isMPotent_examplePotentPart (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) :
    IsMPotent 43 (examplePotentPart B) :=
  ⟨by decide, examplePotentPart_pow_43 B⟩

/-- `examplePotentPart B` is potent for every `B : Matrix (Fin 8) (Fin 8) (ZMod 4)`. -/
theorem isPotent_examplePotentPart (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) :
    IsPotent (examplePotentPart B) :=
  (isMPotent_examplePotentPart B).isPotent

/-- `exampleSqZeroPart B` is square-zero for every `B : Matrix (Fin 8) (Fin 8) (ZMod 4)`. -/
theorem isSquareZero_exampleSqZeroPart (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) :
    IsSquareZero (exampleSqZeroPart B) := by
  let E := exampleIdempotentE
  let V := (1 - E) * (2 * B) * (1 - E)
  have hE : IsIdempotentElem E := isIdempotentElem_exampleIdempotentE
  have hE1E : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE.eq, sub_self]
  have h1EE : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hE.eq, sub_self]
  have hNV : exampleHatN * V = 0 := by
    dsimp [V]
    calc
      exampleHatN * ((1 - E) * (2 * B) * (1 - E))
          = (exampleHatN * E) * ((1 - E) * (2 * B) * (1 - E)) := by
            rw [exampleHatN_mul_exampleIdempotentE]
      _ = exampleHatN * (E * (1 - E)) * (2 * B) * (1 - E) := by noncomm_ring
      _ = 0 := by rw [hE1E, mul_zero, zero_mul, zero_mul]
  have hVN : V * exampleHatN = 0 := by
    dsimp [V]
    calc
      ((1 - E) * (2 * B) * (1 - E)) * exampleHatN
          = ((1 - E) * (2 * B) * (1 - E)) * (E * exampleHatN) := by
            rw [exampleIdempotentE_mul_exampleHatN]
      _ = (1 - E) * (2 * B) * ((1 - E) * E) * exampleHatN := by noncomm_ring
      _ = 0 := by rw [h1EE, mul_zero, zero_mul]
  have hVV : V * V = 0 := by
    have hV2 : V = 2 * ((1 - E) * B * (1 - E)) := by
      dsimp [V]
      rw [two_mul_comm_left, two_mul_comm_right]
    rw [hV2, two_mul_mul_two_mul]
  rw [isSquareZero_iff_mul_self_eq_zero]
  change (exampleHatN + V) * (exampleHatN + V) = 0
  rw [add_mul, mul_add, mul_add, isSquareZero_exampleHatN.mul_self, hNV, hVN, hVV, add_zero,
    add_zero]

/-- Decomposition `exampleMatrix B = examplePotentPart B + exampleSqZeroPart B`. -/
theorem exampleMatrix_eq_add (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) :
    exampleMatrix B = examplePotentPart B + exampleSqZeroPart B := by
  let E := exampleIdempotentE
  have hpeirce :
      E * (2 * B) * E + (1 - E) * (2 * B) * E + E * (2 * B) * (1 - E) +
          (1 - E) * (2 * B) * (1 - E) = 2 * B := by
    noncomm_ring
  calc
    exampleMatrix B = exampleBaseMatrix + 2 * B := rfl
    _ = (exampleHatP + exampleHatN) +
          (E * (2 * B) * E + (1 - E) * (2 * B) * E + E * (2 * B) * (1 - E) +
            (1 - E) * (2 * B) * (1 - E)) := by
          rw [exampleHatP_add_exampleHatN, hpeirce]
    _ = examplePotentPart B + exampleSqZeroPart B := by
          simp only [examplePotentPart, exampleSqZeroPart, E]
          abel

/-- Every matrix in the parametric family `exampleMatrix B` is potent plus square-zero. -/
theorem isPotentAddSquareZero_exampleMatrix (B : Matrix (Fin 8) (Fin 8) (ZMod 4)) :
    IsPotentAddSquareZero (exampleMatrix B) :=
  ⟨examplePotentPart B, exampleSqZeroPart B, isPotent_examplePotentPart B,
    isSquareZero_exampleSqZeroPart B, exampleMatrix_eq_add B⟩

end ConcreteExample

/-! ### Sharpness counterexamples -/

section SharpnessCounterexamples

/-- In any ring `S`, a central element `A` with `A ^ 2 ≠ 0` and `A ^ 3 = 0` cannot be written as a
sum of a potent element and a square-zero element. -/
theorem not_isPotentAddSquareZero_of_commute_of_pow_three_eq_zero {S : Type*} [Ring S] {A : S}
    (hA_comm : ∀ x : S, Commute A x) (hA2 : A ^ 2 ≠ 0) (hA3 : A ^ 3 = 0) :
    ¬ IsPotentAddSquareZero A := by
  rintro ⟨P, N, ⟨m, hm, hPm⟩, hN, hsum⟩
  have hP_ne : P ≠ 0 := by
    intro hP0
    rw [hP0, zero_add] at hsum
    exact hA2 (by rw [hsum, hN.eq])
  have hP_eq : P = A + (-N) := by
    rw [← sub_eq_add_neg]
    exact eq_sub_of_add_eq hsum.symm
  have hcomm : Commute A (-N) := (hA_comm N).neg_right
  have hP4 : P ^ 4 = 0 := by
    rw [hP_eq, hcomm.add_pow]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi3 : 3 ≤ i
    · rw [pow_eq_zero_of_le hi3 hA3, zero_mul, zero_mul]
    · have hni : 2 ≤ 4 - i := by omega
      have hnegN2 : (-N) ^ 2 = 0 := by rw [neg_sq]; exact hN.eq
      rw [pow_eq_zero_of_le hni hnegN2, mul_zero, zero_mul]
  have hPm_obj : IsMPotent m P := ⟨hm, hPm⟩
  have hP_iter : P = P ^ (1 + 3 * (m - 1)) := (hPm_obj.pow_one_add_mul_sub_one 3).symm
  have h4_le : 4 ≤ 1 + 3 * (m - 1) := by omega
  exact hP_ne (hP_iter.trans (pow_eq_zero_of_le h4_le hP4))

/-- For any commutative ring `R`, `n ≥ 1`, and element `a : R` with `a ^ 2 ≠ 0` and `a ^ 3 = 0`,
the scalar matrix `algebraMap R (Matrix (Fin n) (Fin n) R) a` is not potent plus square-zero. -/
theorem not_isPotentAddSquareZero_scalar_matrix {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {a : R} (ha2 : a ^ 2 ≠ 0) (ha3 : a ^ 3 = 0) :
    ¬ IsPotentAddSquareZero (algebraMap R (Matrix (Fin n) (Fin n) R) a) := by
  refine not_isPotentAddSquareZero_of_commute_of_pow_three_eq_zero
    (fun X ↦ Algebra.commutes a X) ?_ ?_
  · intro hsq
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M ⟨0, hn⟩ ⟨0, hn⟩) hsq
    simp only [← map_pow, Matrix.algebraMap_matrix_apply, ite_true, Matrix.zero_apply] at h00
    change a ^ 2 = 0 at h00
    exact ha2 h00
  · rw [← map_pow, ha3, map_zero]

/-- First sharpness counterexample over `ZMod 8`: for every `n ≥ 1`, `A = 2 • 1` satisfies
`A ^ 2 ≠ 0`, `A ^ 3 = 0`, and `¬ IsPotentAddSquareZero A`. -/
theorem not_isPotentAddSquareZero_two_mul_one_zmod_eight {n : ℕ} (hn : 1 ≤ n) :
    let A : Matrix (Fin n) (Fin n) (ZMod 8) := 2 • 1
    A ^ 2 ≠ 0 ∧ A ^ 3 = 0 ∧ ¬ IsPotentAddSquareZero A := by
  let A : Matrix (Fin n) (Fin n) (ZMod 8) := 2 • 1
  have hA_eq : A = algebraMap (ZMod 8) (Matrix (Fin n) (Fin n) (ZMod 8)) 2 := by
    ext i j
    simp only [A, Matrix.algebraMap_matrix_apply]
    by_cases hij : i = j <;> simp [hij]
  have ha2 : (2 : ZMod 8) ^ 2 ≠ 0 := by decide
  have ha3 : (2 : ZMod 8) ^ 3 = 0 := by decide
  have hA2 : A ^ 2 ≠ 0 := by
    rw [hA_eq]
    intro hsq
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod 8) ↦ M ⟨0, hn⟩ ⟨0, hn⟩) hsq
    simp only [← map_pow, Matrix.algebraMap_matrix_apply, ite_true, Matrix.zero_apply] at h00
    exact ha2 h00
  have hA3 : A ^ 3 = 0 := by
    rw [hA_eq, ← map_pow, ha3, map_zero]
  have hAnot : ¬ IsPotentAddSquareZero A := by
    rw [hA_eq]
    exact not_isPotentAddSquareZero_scalar_matrix hn ha2 ha3
  exact ⟨hA2, hA3, hAnot⟩

/-- The finite commutative ring $\mathbb{Z}_4[x]/((x^2 + x + 1)^3)$. -/
abbrev CharFourCubeZeroRing : Type :=
  Polynomial (ZMod 4) ⧸
    Ideal.span ({(Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) ^ 3} :
      Set (Polynomial (ZMod 4)))

/-- Residue class of $x^2 + x + 1$ in `CharFourCubeZeroRing`. -/
noncomputable def charFourCubeZeroElem : CharFourCubeZeroRing :=
  Ideal.Quotient.mk _ (Polynomial.X ^ 2 + Polynomial.X + 1)

private noncomputable def charFourBasePoly : Polynomial (ZMod 4) :=
  Polynomial.X ^ 2 + Polynomial.X + 1

private noncomputable def charFourGenPoly : Polynomial (ZMod 4) :=
  charFourBasePoly ^ 3

private lemma charFourGenPoly_eq :
    charFourGenPoly = (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 4)) ^ 3 :=
  rfl

private lemma charFourBasePoly_monic : charFourBasePoly.Monic := by
  let _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  rw [charFourBasePoly, add_assoc]
  refine (Polynomial.monic_X_pow 2).add_of_left ?_
  have hdegX1 : (Polynomial.X + 1 : Polynomial (ZMod 4)).degree ≤ (1 : ℕ) :=
    le_trans (Polynomial.degree_add_le _ _)
      (max_le Polynomial.degree_X_le
        (le_trans Polynomial.degree_one_le (by decide)))
  exact lt_of_le_of_lt hdegX1 (by rw [Polynomial.degree_X_pow]; decide)

private lemma charFourBasePoly_natDegree : charFourBasePoly.natDegree = 2 := by
  let _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  rw [charFourBasePoly, add_assoc]
  have hdegX1 : (Polynomial.X + 1 : Polynomial (ZMod 4)).degree <
      (Polynomial.X ^ 2 : Polynomial (ZMod 4)).degree := by
    have h1 : (Polynomial.X + 1 : Polynomial (ZMod 4)).degree ≤ (1 : ℕ) :=
      le_trans (Polynomial.degree_add_le _ _)
        (max_le Polynomial.degree_X_le
          (le_trans Polynomial.degree_one_le (by decide)))
    exact lt_of_le_of_lt h1 (by rw [Polynomial.degree_X_pow]; decide)
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdegX1, Polynomial.natDegree_X_pow]

private lemma charFourGenPoly_monic : charFourGenPoly.Monic :=
  charFourBasePoly_monic.pow 3

private lemma charFourGenPoly_natDegree : charFourGenPoly.natDegree = 6 := by
  rw [charFourGenPoly, charFourBasePoly_monic.natDegree_pow, charFourBasePoly_natDegree]

private lemma modByMonic_eq_of_sub_mem {p q : Polynomial (ZMod 4)}
    (hpq : p - q ∈ Ideal.span ({charFourGenPoly} : Set (Polynomial (ZMod 4)))) :
    Polynomial.modByMonic p charFourGenPoly = Polynomial.modByMonic q charFourGenPoly := by
  let _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hpq
  have heq : Polynomial.modByMonic q charFourGenPoly +
      charFourGenPoly * (Polynomial.divByMonic q charFourGenPoly + k) = p := by
    calc
      Polynomial.modByMonic q charFourGenPoly +
          charFourGenPoly * (Polynomial.divByMonic q charFourGenPoly + k)
          = (Polynomial.modByMonic q charFourGenPoly +
              charFourGenPoly * Polynomial.divByMonic q charFourGenPoly) +
              charFourGenPoly * k := by ring
      _ = q + (p - q) := by rw [Polynomial.modByMonic_add_div, ← hk]
      _ = p := by ring
  exact (Polynomial.div_modByMonic_unique (Polynomial.divByMonic q charFourGenPoly + k)
    (Polynomial.modByMonic q charFourGenPoly) charFourGenPoly_monic
    ⟨heq, Polynomial.degree_modByMonic_lt q charFourGenPoly_monic⟩).2

/-- `CharFourCubeZeroRing` is finite (every element is uniquely represented by a remainder of degree
`< 6` over `ZMod 4`). -/
theorem finite_charFourCubeZeroRing : Finite CharFourCubeZeroRing := by
  classical
  let _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  let g := charFourGenPoly
  let toVec : CharFourCubeZeroRing → (Fin 6 → ZMod 4) :=
    Quotient.lift (fun p i ↦ (Polynomial.modByMonic p g).coeff i.1) fun p q hpq ↦ by
      have hpq' : p - q ∈ Ideal.span ({g} : Set (Polynomial (ZMod 4))) := by
        have hrel : p - q ∈ Ideal.span ({charFourGenPoly} : Set (Polynomial (ZMod 4))) := by
          rw [charFourGenPoly_eq]
          exact (Submodule.quotientRel_def _).mp hpq
        exact hrel
      ext i
      rw [modByMonic_eq_of_sub_mem hpq']
  have hdeg : g.degree ≤ (6 : ℕ) := by
    rw [g.degree_eq_natDegree charFourGenPoly_monic.ne_zero, charFourGenPoly_natDegree]
  have hinj : Function.Injective toVec := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hcoeff : ∀ i : Fin 6,
        (Polynomial.modByMonic p g).coeff i.1 = (Polynomial.modByMonic q g).coeff i.1 :=
      congrFun hxy
    have hrem : Polynomial.modByMonic p g = Polynomial.modByMonic q g := by
      conv_lhs => rw [← Polynomial.sum_modByMonic_coeff charFourGenPoly_monic hdeg]
      conv_rhs => rw [← Polynomial.sum_modByMonic_coeff charFourGenPoly_monic hdeg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoeff i]
    rw [Ideal.Quotient.eq]
    change p - q ∈ Ideal.span ({charFourGenPoly} : Set (Polynomial (ZMod 4)))
    rw [Ideal.mem_span_singleton]
    refine ⟨Polynomial.divByMonic p g - Polynomial.divByMonic q g, ?_⟩
    calc
      p - q = (Polynomial.modByMonic p g + g * Polynomial.divByMonic p g) -
          (Polynomial.modByMonic q g + g * Polynomial.divByMonic q g) := by
            rw [Polynomial.modByMonic_add_div, Polynomial.modByMonic_add_div]
      _ = g * (Polynomial.divByMonic p g - Polynomial.divByMonic q g) := by
            rw [hrem]
            ring
  exact Finite.of_injective toVec hinj

/-- `CharFourCubeZeroRing` has characteristic `4`. -/
theorem charP_charFourCubeZeroRing : CharP CharFourCubeZeroRing 4 := by
  refine ⟨fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩⟩
  · have hk_eq : Ideal.Quotient.mk
        (Ideal.span ({charFourGenPoly} : Set (Polynomial (ZMod 4))))
        (Polynomial.C (k : ZMod 4)) = 0 := by
      have hC : Polynomial.C (k : ZMod 4) = ((k : ℕ) : Polynomial (ZMod 4)) := by simp
      rw [hC, map_natCast]
      exact hk
    have hk_mem : Polynomial.C (k : ZMod 4) ∈
        Ideal.span ({charFourGenPoly} : Set (Polynomial (ZMod 4))) :=
      (Ideal.Quotient.eq_zero_iff_mem).mp hk_eq
    have hdvd : charFourGenPoly ∣ Polynomial.C (k : ZMod 4) :=
      Ideal.mem_span_singleton.mp hk_mem
    by_contra h4
    have hk_ne : (k : ZMod 4) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hC_ne : Polynomial.C (k : ZMod 4) ≠ 0 := Polynomial.C_ne_zero.mpr hk_ne
    have hlt : (Polynomial.C (k : ZMod 4)).natDegree < charFourGenPoly.natDegree := by
      rw [Polynomial.natDegree_C, charFourGenPoly_natDegree]
      decide
    exact charFourGenPoly_monic.not_dvd_of_natDegree_lt hC_ne hlt hdvd
  · have hk0 : (k : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff k 4).mpr hk
    calc
      (k : CharFourCubeZeroRing) = Ideal.Quotient.mk _ ((k : ℕ) : Polynomial (ZMod 4)) := by
          rw [map_natCast]
      _ = Ideal.Quotient.mk _ (Polynomial.C (k : ZMod 4)) := by simp
      _ = 0 := by rw [hk0, Polynomial.C_0, map_zero]

/-- `ringChar CharFourCubeZeroRing = 4`. -/
theorem ringChar_charFourCubeZeroRing : ringChar CharFourCubeZeroRing = 4 :=
  ringChar.eq_iff.mpr charP_charFourCubeZeroRing

/-- `charFourCubeZeroElem ^ 2 ≠ 0` in `CharFourCubeZeroRing`. -/
theorem charFourCubeZeroElem_sq_ne_zero : charFourCubeZeroElem ^ 2 ≠ 0 := by
  let _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  intro hsq
  have hsq' : Ideal.Quotient.mk
      (Ideal.span ({charFourGenPoly} : Set (Polynomial (ZMod 4)))) (charFourBasePoly ^ 2) = 0 := by
    rw [map_pow]
    exact hsq
  have hdvd : charFourGenPoly ∣ charFourBasePoly ^ 2 :=
    Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hsq')
  have h2_monic : (charFourBasePoly ^ 2).Monic := charFourBasePoly_monic.pow 2
  have hlt : (charFourBasePoly ^ 2).natDegree < charFourGenPoly.natDegree := by
    rw [charFourBasePoly_monic.natDegree_pow, charFourBasePoly_natDegree, charFourGenPoly_natDegree]
    decide
  exact charFourGenPoly_monic.not_dvd_of_natDegree_lt h2_monic.ne_zero hlt hdvd

/-- `charFourCubeZeroElem ^ 3 = 0` in `CharFourCubeZeroRing`. -/
theorem charFourCubeZeroElem_cube_eq_zero : charFourCubeZeroElem ^ 3 = 0 := by
  rw [charFourCubeZeroElem, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- The Jacobson radical of `CharFourCubeZeroRing` does not have square zero. -/
theorem ringJacobson_sq_ne_bot_charFourCubeZeroRing :
    Ring.jacobson CharFourCubeZeroRing ^ 2 ≠ ⊥ := by
  have hmem : charFourCubeZeroElem ∈ Ring.jacobson CharFourCubeZeroRing := by
    refine Ring.mem_jacobson_iff.mpr fun y ↦ IsNilpotent.isUnit_add_one ?_
    exact ⟨3, by rw [mul_pow, charFourCubeZeroElem_cube_eq_zero, zero_mul]⟩
  have hmem_sq : charFourCubeZeroElem ^ 2 ∈ Ring.jacobson CharFourCubeZeroRing ^ 2 := by
    rw [sq charFourCubeZeroElem, sq (Ring.jacobson CharFourCubeZeroRing)]
    exact Ideal.mul_mem_mul hmem hmem
  intro hbot
  rw [hbot, Ideal.mem_bot] at hmem_sq
  exact charFourCubeZeroElem_sq_ne_zero hmem_sq

/-- Second sharpness counterexample over `CharFourCubeZeroRing`: for every `n ≥ 1`, the scalar
matrix of `charFourCubeZeroElem` has `A ^ 2 ≠ 0`, `A ^ 3 = 0`, and `¬ IsPotentAddSquareZero A`. -/
theorem not_isPotentAddSquareZero_scalar_charFourCubeZeroRing {n : ℕ} (hn : 1 ≤ n) :
    let A : Matrix (Fin n) (Fin n) CharFourCubeZeroRing :=
      algebraMap CharFourCubeZeroRing (Matrix (Fin n) (Fin n) CharFourCubeZeroRing)
        charFourCubeZeroElem
    A ^ 2 ≠ 0 ∧ A ^ 3 = 0 ∧ ¬ IsPotentAddSquareZero A := by
  let A : Matrix (Fin n) (Fin n) CharFourCubeZeroRing :=
    algebraMap CharFourCubeZeroRing (Matrix (Fin n) (Fin n) CharFourCubeZeroRing)
      charFourCubeZeroElem
  have hA2 : A ^ 2 ≠ 0 := by
    intro hsq
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) CharFourCubeZeroRing ↦
      M ⟨0, hn⟩ ⟨0, hn⟩) hsq
    simp only [A, ← map_pow, Matrix.algebraMap_matrix_apply, ite_true, Matrix.zero_apply] at h00
    change charFourCubeZeroElem ^ 2 = 0 at h00
    exact charFourCubeZeroElem_sq_ne_zero h00
  have hA3 : A ^ 3 = 0 := by
    simp only [A, ← map_pow, charFourCubeZeroElem_cube_eq_zero, map_zero]
  exact ⟨hA2, hA3, not_isPotentAddSquareZero_scalar_matrix hn charFourCubeZeroElem_sq_ne_zero
    charFourCubeZeroElem_cube_eq_zero⟩

/-- The finite commutative ring $\mathbb{Z}_{p^2}[x]/(x^3)$. -/
abbrev PrimeSqCubeZeroRing (p : ℕ) : Type :=
  Polynomial (ZMod (p ^ 2)) ⧸
    Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 3} : Set (Polynomial (ZMod (p ^ 2))))

/-- Residue class of $x$ in `PrimeSqCubeZeroRing p`. -/
noncomputable def primeSqCubeZeroElem (p : ℕ) : PrimeSqCubeZeroRing p :=
  Ideal.Quotient.mk _ Polynomial.X

/-- `PrimeSqCubeZeroRing p` is finite for every prime `p`. -/
theorem finite_primeSqCubeZeroRing {p : ℕ} (hp : p.Prime) : Finite (PrimeSqCubeZeroRing p) := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let toVec : PrimeSqCubeZeroRing p → (Fin 3 → ZMod (p ^ 2)) :=
    Quotient.lift (fun f i ↦ f.coeff i.1) fun f g hfg ↦ by
      have hmem : f - g ∈
          Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 3} :
            Set (Polynomial (ZMod (p ^ 2)))) :=
        (Submodule.quotientRel_def _).mp hfg
      have hdvd : (Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 3 ∣ f - g :=
        Ideal.mem_span_singleton.mp hmem
      have hcoeff := Polynomial.X_pow_dvd_iff.mp hdvd
      ext i
      have hi : (f - g).coeff i.1 = 0 := hcoeff i.1 i.2
      rw [Polynomial.coeff_sub] at hi
      exact sub_eq_zero.mp hi
  have hinj : Function.Injective toVec := by
    intro x y hxy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hcoeff : ∀ d < 3, (f - g).coeff d = 0 := fun d hd ↦ by
      rw [Polynomial.coeff_sub, sub_eq_zero]
      exact congrFun hxy ⟨d, hd⟩
    rw [Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr (Polynomial.X_pow_dvd_iff.mpr hcoeff)
  exact Finite.of_injective toVec hinj

/-- `PrimeSqCubeZeroRing p` has characteristic `p ^ 2` for every prime `p`. -/
theorem charP_primeSqCubeZeroRing {p : ℕ} (hp : p.Prime) :
    CharP (PrimeSqCubeZeroRing p) (p ^ 2) := by
  let _ : Nontrivial (ZMod (p ^ 2)) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp.one_lt (by decide)).ne'
  refine ⟨fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩⟩
  · have hk_eq : Ideal.Quotient.mk
        (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 3} :
          Set (Polynomial (ZMod (p ^ 2)))))
        (Polynomial.C (k : ZMod (p ^ 2))) = 0 := by
      have hC : Polynomial.C (k : ZMod (p ^ 2)) = ((k : ℕ) : Polynomial (ZMod (p ^ 2))) := by simp
      rw [hC, map_natCast]
      exact hk
    have hdvd : (Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 3 ∣
        Polynomial.C (k : ZMod (p ^ 2)) :=
      Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hk_eq)
    by_contra hpk
    have hk_ne : (k : ZMod (p ^ 2)) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hC_ne : Polynomial.C (k : ZMod (p ^ 2)) ≠ 0 := Polynomial.C_ne_zero.mpr hk_ne
    have hlt : (Polynomial.C (k : ZMod (p ^ 2))).natDegree <
        ((Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 3).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      decide
    exact (Polynomial.monic_X_pow 3).not_dvd_of_natDegree_lt hC_ne hlt hdvd
  · have hk0 : (k : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff k (p ^ 2)).mpr hk
    calc
      (k : PrimeSqCubeZeroRing p) = Ideal.Quotient.mk _ ((k : ℕ) : Polynomial (ZMod (p ^ 2))) := by
          rw [map_natCast]
      _ = Ideal.Quotient.mk _ (Polynomial.C (k : ZMod (p ^ 2))) := by simp
      _ = 0 := by rw [hk0, Polynomial.C_0, map_zero]

/-- `primeSqCubeZeroElem p ^ 2 ≠ 0` in `PrimeSqCubeZeroRing p` for every prime `p`. -/
theorem primeSqCubeZeroElem_sq_ne_zero {p : ℕ} (hp : p.Prime) :
    primeSqCubeZeroElem p ^ 2 ≠ 0 := by
  let _ : Nontrivial (ZMod (p ^ 2)) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp.one_lt (by decide)).ne'
  intro hsq
  have hsq' : Ideal.Quotient.mk
      (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 3} :
        Set (Polynomial (ZMod (p ^ 2)))))
      ((Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 2) = 0 := by
    rw [map_pow]
    exact hsq
  have hdvd : (Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 3 ∣
      (Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ 2 :=
    Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hsq')
  have hcoeff := Polynomial.X_pow_dvd_iff.mp hdvd 2 (by decide)
  rw [Polynomial.coeff_X_pow_self] at hcoeff
  exact one_ne_zero hcoeff

/-- `primeSqCubeZeroElem p ^ 3 = 0` in `PrimeSqCubeZeroRing p`. -/
theorem primeSqCubeZeroElem_cube_eq_zero (p : ℕ) : primeSqCubeZeroElem p ^ 3 = 0 := by
  rw [primeSqCubeZeroElem, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- The Jacobson radical of `PrimeSqCubeZeroRing p` does not have square zero for any prime `p`. -/
theorem ringJacobson_sq_ne_bot_primeSqCubeZeroRing {p : ℕ} (hp : p.Prime) :
    Ring.jacobson (PrimeSqCubeZeroRing p) ^ 2 ≠ ⊥ := by
  have hmem : primeSqCubeZeroElem p ∈ Ring.jacobson (PrimeSqCubeZeroRing p) := by
    refine Ring.mem_jacobson_iff.mpr fun y ↦ IsNilpotent.isUnit_add_one ?_
    exact ⟨3, by rw [mul_pow, primeSqCubeZeroElem_cube_eq_zero, zero_mul]⟩
  have hmem_sq : primeSqCubeZeroElem p ^ 2 ∈ Ring.jacobson (PrimeSqCubeZeroRing p) ^ 2 := by
    rw [sq (primeSqCubeZeroElem p), sq (Ring.jacobson (PrimeSqCubeZeroRing p))]
    exact Ideal.mul_mem_mul hmem hmem
  intro hbot
  rw [hbot, Ideal.mem_bot] at hmem_sq
  exact primeSqCubeZeroElem_sq_ne_zero hp hmem_sq

/-- Sharpness counterexample over `PrimeSqCubeZeroRing p`: for every prime `p` and `n ≥ 1`, the
scalar matrix of `primeSqCubeZeroElem p` satisfies `A ^ 2 ≠ 0`, `A ^ 3 = 0`, and
`¬ IsPotentAddSquareZero A`. -/
theorem not_isPotentAddSquareZero_scalar_primeSqCubeZeroRing {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) :
    let A : Matrix (Fin n) (Fin n) (PrimeSqCubeZeroRing p) :=
      algebraMap (PrimeSqCubeZeroRing p) (Matrix (Fin n) (Fin n) (PrimeSqCubeZeroRing p))
        (primeSqCubeZeroElem p)
    A ^ 2 ≠ 0 ∧ A ^ 3 = 0 ∧ ¬ IsPotentAddSquareZero A := by
  let A : Matrix (Fin n) (Fin n) (PrimeSqCubeZeroRing p) :=
    algebraMap (PrimeSqCubeZeroRing p) (Matrix (Fin n) (Fin n) (PrimeSqCubeZeroRing p))
      (primeSqCubeZeroElem p)
  have hA2 : A ^ 2 ≠ 0 := by
    intro hsq
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) (PrimeSqCubeZeroRing p) ↦
      M ⟨0, hn⟩ ⟨0, hn⟩) hsq
    simp only [A, ← map_pow, Matrix.algebraMap_matrix_apply, ite_true, Matrix.zero_apply] at h00
    change primeSqCubeZeroElem p ^ 2 = 0 at h00
    exact primeSqCubeZeroElem_sq_ne_zero hp h00
  have hA3 : A ^ 3 = 0 := by
    simp only [A, ← map_pow, primeSqCubeZeroElem_cube_eq_zero, map_zero]
  exact ⟨hA2, hA3, not_isPotentAddSquareZero_scalar_matrix hn (primeSqCubeZeroElem_sq_ne_zero hp)
    (primeSqCubeZeroElem_cube_eq_zero p)⟩

/-- For every prime `p` and every `n ≥ 1`, there exists a finite commutative ring `R` of
characteristic `p ^ 2` whose Jacobson radical does not have square zero and an `n × n` matrix `A`
over `R` with `A ^ 2 ≠ 0`, `A ^ 3 = 0`, and `¬ IsPotentAddSquareZero A`. -/
theorem exists_finite_commRing_charP_prime_sq_not_isPotentAddSquareZero {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) :
    ∃ (R : Type) (_ : CommRing R),
      Finite R ∧ CharP R (p ^ 2) ∧ Ring.jacobson R ^ 2 ≠ ⊥ ∧
        ∃ A : Matrix (Fin n) (Fin n) R, A ^ 2 ≠ 0 ∧ A ^ 3 = 0 ∧ ¬ IsPotentAddSquareZero A :=
  ⟨PrimeSqCubeZeroRing p, inferInstance, finite_primeSqCubeZeroRing hp,
    charP_primeSqCubeZeroRing hp, ringJacobson_sq_ne_bot_primeSqCubeZeroRing hp,
    algebraMap (PrimeSqCubeZeroRing p) (Matrix (Fin n) (Fin n) (PrimeSqCubeZeroRing p))
      (primeSqCubeZeroElem p),
    not_isPotentAddSquareZero_scalar_primeSqCubeZeroRing hp hn⟩

end SharpnessCounterexamples

/-! ### Open conjecture on $\mathbb{M}_n(\mathbb{Z}_{p^m})$ -/

section OpenConjecture

/-- An element `a` of a semiring `R` is *potent plus nilpotent of order at most `m`* if
`a = P + N` for some potent element `P` and nilpotent element `N` with `N ^ m = 0`. -/
def IsPotentAddNilpotentOrderLE {R : Type*} [Semiring R] (m : ℕ) (a : R) : Prop :=
  ∃ P N : R, IsPotent P ∧ N ^ m = 0 ∧ a = P + N

/-- Definitional expansion of `IsPotentAddNilpotentOrderLE`. -/
theorem isPotentAddNilpotentOrderLE_def {R : Type*} [Semiring R] (m : ℕ) (a : R) :
    IsPotentAddNilpotentOrderLE m a = (∃ P N : R, IsPotent P ∧ N ^ m = 0 ∧ a = P + N) :=
  rfl

/-- Characterization of `IsPotentAddNilpotentOrderLE`. -/
@[grind =]
theorem isPotentAddNilpotentOrderLE_iff {R : Type*} [Semiring R] {m : ℕ} {a : R} :
    IsPotentAddNilpotentOrderLE m a ↔ ∃ P N : R, IsPotent P ∧ N ^ m = 0 ∧ a = P + N :=
  Iff.rfl

/-- Being potent plus nilpotent of order at most `2` is equivalent to `IsPotentAddSquareZero`. -/
@[simp]
theorem isPotentAddNilpotentOrderLE_two_iff {R : Type*} [Semiring R] {a : R} :
    IsPotentAddNilpotentOrderLE 2 a ↔ IsPotentAddSquareZero a := by
  rw [isPotentAddNilpotentOrderLE_iff, isPotentAddSquareZero_iff]
  simp only [isSquareZero_iff]

/-- Monotonicity of `IsPotentAddNilpotentOrderLE` in the nilpotency bound `m`. -/
theorem IsPotentAddNilpotentOrderLE.mono {R : Type*} [Semiring R] {m k : ℕ} {a : R} (hmk : m ≤ k)
    (ha : IsPotentAddNilpotentOrderLE m a) : IsPotentAddNilpotentOrderLE k a := by
  rcases ha with ⟨P, N, hP, hN, rfl⟩
  exact ⟨P, N, hP, pow_eq_zero_of_le hmk hN, rfl⟩

/-- Any element `a` satisfying `a ^ m = 0` is potent plus nilpotent of order at most `m`. -/
theorem isPotentAddNilpotentOrderLE_of_pow_eq_zero {R : Type*} [Semiring R] {m : ℕ} {a : R}
    (ha : a ^ m = 0) : IsPotentAddNilpotentOrderLE m a :=
  ⟨0, a, isPotent_zero, ha, (zero_add a).symm⟩

/-- Open conjecture of Danchev, García, and Gómez Lozano: for every `m ≥ 2`, `n ≥ 2`, and prime
`p`, every `n × n` matrix over `ZMod (p ^ m)` is a sum of a potent matrix and a nilpotent matrix
of order at most `m`. -/
def PotentNilpotentBoundConjecture : Prop :=
  ∀ (m n p : ℕ), 2 ≤ m → 2 ≤ n → p.Prime →
    ∀ A : Matrix (Fin n) (Fin n) (ZMod (p ^ m)), IsPotentAddNilpotentOrderLE m A

/-- Definitional expansion of `PotentNilpotentBoundConjecture`. -/
theorem potentNilpotentBoundConjecture_def :
    PotentNilpotentBoundConjecture =
      (∀ (m n p : ℕ), 2 ≤ m → 2 ≤ n → p.Prime →
        ∀ A : Matrix (Fin n) (Fin n) (ZMod (p ^ m)), IsPotentAddNilpotentOrderLE m A) :=
  rfl

/-- Characterization of `PotentNilpotentBoundConjecture`. -/
@[grind =]
theorem potentNilpotentBoundConjecture_iff :
    PotentNilpotentBoundConjecture ↔
      ∀ (m n p : ℕ), 2 ≤ m → 2 ≤ n → p.Prime →
        ∀ A : Matrix (Fin n) (Fin n) (ZMod (p ^ m)), IsPotentAddNilpotentOrderLE m A :=
  Iff.rfl

/-- Sharpness of the nilpotency bound `m` at `(m, p) = (3, 2)`: for every `n ≥ 1`,
`2 • 1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ 3))` is potent plus nilpotent of order at most `3`,
but not of order at most `2`. -/
theorem sharpness_potentNilpotentBound_three_two {n : ℕ} (hn : 1 ≤ n) :
    let A : Matrix (Fin n) (Fin n) (ZMod (2 ^ 3)) := 2 • 1
    IsPotentAddNilpotentOrderLE 3 A ∧ ¬ IsPotentAddNilpotentOrderLE 2 A := by
  let A : Matrix (Fin n) (Fin n) (ZMod (2 ^ 3)) := 2 • 1
  obtain ⟨_, hA3, hnot⟩ := not_isPotentAddSquareZero_two_mul_one_zmod_eight hn
  refine ⟨isPotentAddNilpotentOrderLE_of_pow_eq_zero ?_, ?_⟩
  · simpa [A] using hA3
  · rw [isPotentAddNilpotentOrderLE_two_iff]
    simpa [A] using hnot

end OpenConjecture

end Papers.arxiv_2102_10460
