module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Coordinate-free
   exponentials of general multivector (MV) in Cl(p,q) algebras for p+q=3", arXiv:2108.01371
   (v1), https://arxiv.org/abs/2108.01371. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01371.CoreExp
public import Papers.arxiv_2108_01371.Defs

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Multivector Exponentials in `Cl(2, 1)`

Formalization of Section 5 (`sec:Cl21`) of Acus and Dargys (`exp3Brno.tex`), covering the
scalar mixing parameters `a₋²` and `a₊²`, the general coordinate-free exponential formula
(`exp21free`) via `co` and `si` across all positive, negative, and null parameter regimes,
Subsection 5.1 special cases (scalar + pseudoscalar, pure vector, pure bivector), and
worked Examples 4, 5, 6, and 7.

## Main declarations

* `aMinusSq21`, `aPlusSq21`, `aMinusSq21_eq_coord`, `aPlusSq21_eq_coord`: scalar parameters
  `a₋²` and `a₊²` in `Cl(2, 1)`, their Clifford wedge representations, and coordinate formulas.
* `exp21_eq`, `exp21_eq_of_pos_pos`, `exp21_eq_of_pos_neg`, `exp21_eq_of_neg_pos`,
  `exp21_eq_of_neg_neg`, `exp21_eq_of_aPlusSq_zero`, `exp21_eq_of_aMinusSq_zero`,
  `exp21_eq_of_zero_pos`, `exp21_eq_of_zero_neg`, `exp21_eq_of_pos_zero`,
  `exp21_eq_of_neg_zero`, `exp21_eq_of_zero_zero`: unconditional coordinate-free exponential in
  `Cl(2, 1)` and explicit sign-branch specializations.
* `exp21_scalar_psI`, `exp21_vec_eq`, `exp21_vec_cases`, `exp21_vec_of_scalar_psI`,
  `exp21_vec_of_scalar_psI_cases`, `exp21_bivec_eq`, `exp21_bivec_cases`,
  `exp21_bivec_of_scalar_psI`, `exp21_bivec_of_scalar_psI_cases`: Subsection 5.1 special cases.
* `ex4MV`, `exp21_ex4MV`, `ex5MV`, `exp21_ex5MV`, `ex6MV`, `exp21_ex6MV`, `ex7MV`,
  `exp21_ex7MV`: worked Examples 4, 5, 6, and 7.

## Source correspondence

* `exp3Brno.tex`, Sec. 5 (`sec:Cl21`, lines 635–772), Eqs. `exp21free`, `apliusminuscl21`,
  Subsection 5.1, and Examples 4–7.

## Formalization Notes

None in Section 5.
-/

public section

open CliffordAlgebra TauCeti
open scoped Topology

namespace Papers.arxiv_2108_01371

section Cl21Scalars

/-- Signed square parameter `a₋² = -(ba · ba + 𝒜 · 𝒜) + 2 I (ba ∧ 𝒜)` in `Cl(2, 1)`
(Eq. `apliusminuscl21`). -/
noncomputable def aMinusSq21 (A : CliffordAlgebra (realCliffordForm 2 1)) : ℝ :=
  -(dotScalar 2 1 (vecPart (rfl : (2 + 1 : ℕ) = 3) A)
      (vecPart (rfl : (2 + 1 : ℕ) = 3) A) +
    dotScalar 2 1 (bivecPart (rfl : (2 + 1 : ℕ) = 3) A)
      (bivecPart (rfl : (2 + 1 : ℕ) = 3) A)) +
    2 * trivecWedgeCoeff (rfl : (2 + 1 : ℕ) = 3) A

/-- Signed square parameter `a₊² = -(ba · ba + 𝒜 · 𝒜) - 2 I (ba ∧ 𝒜)` in `Cl(2, 1)`
(Eq. `apliusminuscl21`). -/
noncomputable def aPlusSq21 (A : CliffordAlgebra (realCliffordForm 2 1)) : ℝ :=
  -(dotScalar 2 1 (vecPart (rfl : (2 + 1 : ℕ) = 3) A)
      (vecPart (rfl : (2 + 1 : ℕ) = 3) A) +
    dotScalar 2 1 (bivecPart (rfl : (2 + 1 : ℕ) = 3) A)
      (bivecPart (rfl : (2 + 1 : ℕ) = 3) A)) -
    2 * trivecWedgeCoeff (rfl : (2 + 1 : ℕ) = 3) A

theorem aMinusSq21_def (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) :
    aMinusSq21 A =
      -(dotScalar 2 1 (vecPart h21 A) (vecPart h21 A) +
        dotScalar 2 1 (bivecPart h21 A) (bivecPart h21 A)) +
        2 * trivecWedgeCoeff h21 A := (rfl)

theorem aPlusSq21_def (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) :
    aPlusSq21 A =
      -(dotScalar 2 1 (vecPart h21 A) (vecPart h21 A) +
        dotScalar 2 1 (bivecPart h21 A) (bivecPart h21 A)) -
        2 * trivecWedgeCoeff h21 A := (rfl)

/-- Algebra-embedded pseudoscalar wedge term `2 I (ba ∧ 𝒜)` in `Cl(2, 1)`. -/
theorem two_smul_psI_mul_wedgeBV_21 (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) :
    algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) (2 * trivecWedgeCoeff h21 A) =
      (2 : ℝ) • psI h21 * wedgeBV (vecPart h21 A) (bivecPart h21 A) := by
  rw [wedgeBV_eq_trivecWedgeCoeff, smul_mul_assoc, mul_smul_comm, psI_mul_self_21,
    smul_smul, Algebra.algebraMap_eq_smul_one]

/-- Coordinate-free Clifford identity for `a₋²` matching Eq. `apliusminuscl21`. -/
theorem algebraMap_aMinusSq21 (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) :
    algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) (aMinusSq21 A) =
      -(algebraMap ℝ _ (dotScalar 2 1 (vecPart h21 A) (vecPart h21 A) +
        dotScalar 2 1 (bivecPart h21 A) (bivecPart h21 A))) +
        (2 : ℝ) • psI h21 * wedgeBV (vecPart h21 A) (bivecPart h21 A) := by
  rw [aMinusSq21_def h21 A, map_add, map_neg, two_smul_psI_mul_wedgeBV_21 h21 A]

/-- Coordinate-free Clifford identity for `a₊²` matching Eq. `apliusminuscl21`. -/
theorem algebraMap_aPlusSq21 (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) :
    algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) (aPlusSq21 A) =
      -(algebraMap ℝ _ (dotScalar 2 1 (vecPart h21 A) (vecPart h21 A) +
        dotScalar 2 1 (bivecPart h21 A) (bivecPart h21 A))) -
        (2 : ℝ) • psI h21 * wedgeBV (vecPart h21 A) (bivecPart h21 A) := by
  rw [aPlusSq21_def h21 A, map_sub, map_neg, two_smul_psI_mul_wedgeBV_21 h21 A]

/-- Coordinate expansion of `ba · ba = a₁² + a₂² - a₃²` in `Cl(2, 1)`. -/
theorem dotScalar_vecPart_21 (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) :
    dotScalar 2 1 (vecPart h21 A) (vecPart h21 A) =
      vecCoeff h21 0 A ^ 2 + vecCoeff h21 1 A ^ 2 - vecCoeff h21 2 A ^ 2 := by
  rw [dotScalar_vecPart, realCliffordWeight_21, realCliffordWeight_21, realCliffordWeight_21]
  norm_num
  ring

/-- Coordinate expansion of `𝒜 · 𝒜 = -a₁₂² + a₁₃² + a₂₃²` in `Cl(2, 1)`. -/
theorem dotScalar_bivecPart_21 (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) :
    dotScalar 2 1 (bivecPart h21 A) (bivecPart h21 A) =
      -(bivecCoord₁₂ h21 A) ^ 2 + (bivecCoord₁₃ h21 A) ^ 2 + (bivecCoord₂₃ h21 A) ^ 2 := by
  rw [dotScalar_bivecPart, realCliffordWeight_21, realCliffordWeight_21, realCliffordWeight_21]
  norm_num
  ring

/-- Coordinate expansion of `a₋² = (a₃ + a₁₂)² - (a₁ - a₂₃)² - (a₂ + a₁₃)²`. -/
theorem aMinusSq21_eq_coord (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) :
    aMinusSq21 A =
      (vecCoeff h21 2 A + bivecCoord₁₂ h21 A) ^ 2 -
        (vecCoeff h21 0 A - bivecCoord₂₃ h21 A) ^ 2 -
        (vecCoeff h21 1 A + bivecCoord₁₃ h21 A) ^ 2 := by
  rw [aMinusSq21_def h21 A, dotScalar_vecPart_21 h21 A, dotScalar_bivecPart_21 h21 A,
    trivecWedgeCoeff_def]
  ring

/-- Coordinate expansion of `a₊² = (a₃ - a₁₂)² - (a₁ + a₂₃)² - (a₂ - a₁₃)²`. -/
theorem aPlusSq21_eq_coord (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) :
    aPlusSq21 A =
      (vecCoeff h21 2 A - bivecCoord₁₂ h21 A) ^ 2 -
        (vecCoeff h21 0 A + bivecCoord₂₃ h21 A) ^ 2 -
        (vecCoeff h21 1 A - bivecCoord₁₃ h21 A) ^ 2 := by
  rw [aPlusSq21_def h21 A, dotScalar_vecPart_21 h21 A, dotScalar_bivecPart_21 h21 A,
    trivecWedgeCoeff_def]
  ring

end Cl21Scalars

section Cl21ExpFree

/-- Master coordinate-free exponential formula in `Cl(2, 1)` (`exp21free`), valid unconditionally
for all multivectors `A` (including null parameters `a₊² = 0` or `a₋² = 0`). -/
theorem exp21_eq (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 2 1 A) •
        ((Real.exp (trivecCoeff h21 A) • (1 + psI h21)) *
            (co (aPlusSq21 A) • 1 + si (aPlusSq21 A) • vecBivecPart h21 A) +
          (Real.exp (-trivecCoeff h21 A) • (1 - psI h21)) *
            (co (aMinusSq21 A) • 1 + si (aMinusSq21 A) • vecBivecPart h21 A)) := by
  have h := exp_split_eq h21 (psI_mul_self_21 h21) A
  dsimp only at h
  rw [← aPlusSq21_def h21 A, ← aMinusSq21_def h21 A] at h
  exact h

/-- Sign specialization of `exp21_eq` when `a₊² > 0` and `a₋² > 0`. -/
theorem exp21_eq_of_pos_pos (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (hp : 0 < aPlusSq21 A) (hm : 0 < aMinusSq21 A) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 2 1 A) •
        ((Real.exp (trivecCoeff h21 A) • (1 + psI h21)) *
            (Real.cos (Real.sqrt (aPlusSq21 A)) • 1 +
              (Real.sin (Real.sqrt (aPlusSq21 A)) / Real.sqrt (aPlusSq21 A)) •
                vecBivecPart h21 A) +
          (Real.exp (-trivecCoeff h21 A) • (1 - psI h21)) *
            (Real.cos (Real.sqrt (aMinusSq21 A)) • 1 +
              (Real.sin (Real.sqrt (aMinusSq21 A)) / Real.sqrt (aMinusSq21 A)) •
                vecBivecPart h21 A)) := by
  rw [exp21_eq h21 A, co_of_pos hp, si_of_pos hp, co_of_pos hm, si_of_pos hm]

/-- Sign specialization of `exp21_eq` when `a₊² > 0` and `a₋² < 0`. -/
theorem exp21_eq_of_pos_neg (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (hp : 0 < aPlusSq21 A) (hm : aMinusSq21 A < 0) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 2 1 A) •
        ((Real.exp (trivecCoeff h21 A) • (1 + psI h21)) *
            (Real.cos (Real.sqrt (aPlusSq21 A)) • 1 +
              (Real.sin (Real.sqrt (aPlusSq21 A)) / Real.sqrt (aPlusSq21 A)) •
                vecBivecPart h21 A) +
          (Real.exp (-trivecCoeff h21 A) • (1 - psI h21)) *
            (Real.cosh (Real.sqrt (-aMinusSq21 A)) • 1 +
              (Real.sinh (Real.sqrt (-aMinusSq21 A)) / Real.sqrt (-aMinusSq21 A)) •
                vecBivecPart h21 A)) := by
  rw [exp21_eq h21 A, co_of_pos hp, si_of_pos hp, co_of_neg hm, si_of_neg hm]

/-- Sign specialization of `exp21_eq` when `a₊² < 0` and `a₋² > 0`. -/
theorem exp21_eq_of_neg_pos (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (hp : aPlusSq21 A < 0) (hm : 0 < aMinusSq21 A) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 2 1 A) •
        ((Real.exp (trivecCoeff h21 A) • (1 + psI h21)) *
            (Real.cosh (Real.sqrt (-aPlusSq21 A)) • 1 +
              (Real.sinh (Real.sqrt (-aPlusSq21 A)) / Real.sqrt (-aPlusSq21 A)) •
                vecBivecPart h21 A) +
          (Real.exp (-trivecCoeff h21 A) • (1 - psI h21)) *
            (Real.cos (Real.sqrt (aMinusSq21 A)) • 1 +
              (Real.sin (Real.sqrt (aMinusSq21 A)) / Real.sqrt (aMinusSq21 A)) •
                vecBivecPart h21 A)) := by
  rw [exp21_eq h21 A, co_of_neg hp, si_of_neg hp, co_of_pos hm, si_of_pos hm]

/-- Sign specialization of `exp21_eq` when `a₊² < 0` and `a₋² < 0`. -/
theorem exp21_eq_of_neg_neg (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (hp : aPlusSq21 A < 0) (hm : aMinusSq21 A < 0) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 2 1 A) •
        ((Real.exp (trivecCoeff h21 A) • (1 + psI h21)) *
            (Real.cosh (Real.sqrt (-aPlusSq21 A)) • 1 +
              (Real.sinh (Real.sqrt (-aPlusSq21 A)) / Real.sqrt (-aPlusSq21 A)) •
                vecBivecPart h21 A) +
          (Real.exp (-trivecCoeff h21 A) • (1 - psI h21)) *
            (Real.cosh (Real.sqrt (-aMinusSq21 A)) • 1 +
              (Real.sinh (Real.sqrt (-aMinusSq21 A)) / Real.sqrt (-aMinusSq21 A)) •
                vecBivecPart h21 A)) := by
  rw [exp21_eq h21 A, co_of_neg hp, si_of_neg hp, co_of_neg hm, si_of_neg hm]

/-- Null specialization of `exp21_eq` when `a₊² = 0` (`co 0 = 1`, `si 0 = 1`). -/
theorem exp21_eq_of_aPlusSq_zero (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) (hp : aPlusSq21 A = 0) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 2 1 A) •
        ((Real.exp (trivecCoeff h21 A) • (1 + psI h21)) * (1 + vecBivecPart h21 A) +
          (Real.exp (-trivecCoeff h21 A) • (1 - psI h21)) *
            (co (aMinusSq21 A) • 1 + si (aMinusSq21 A) • vecBivecPart h21 A)) := by
  rw [exp21_eq h21 A, hp, co_zero, si_zero, one_smul, one_smul]

/-- Null specialization of `exp21_eq` when `a₋² = 0` (`co 0 = 1`, `si 0 = 1`). -/
theorem exp21_eq_of_aMinusSq_zero (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) (hm : aMinusSq21 A = 0) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 2 1 A) •
        ((Real.exp (trivecCoeff h21 A) • (1 + psI h21)) *
            (co (aPlusSq21 A) • 1 + si (aPlusSq21 A) • vecBivecPart h21 A) +
          (Real.exp (-trivecCoeff h21 A) • (1 - psI h21)) * (1 + vecBivecPart h21 A)) := by
  rw [exp21_eq h21 A, hm, co_zero, si_zero, one_smul, one_smul]

/-- Null-positive specialization of `exp21_eq` when `a₊² = 0` and `a₋² > 0`. -/
theorem exp21_eq_of_zero_pos (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (hp : aPlusSq21 A = 0) (hm : 0 < aMinusSq21 A) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 2 1 A) •
        ((Real.exp (trivecCoeff h21 A) • (1 + psI h21)) * (1 + vecBivecPart h21 A) +
          (Real.exp (-trivecCoeff h21 A) • (1 - psI h21)) *
            (Real.cos (Real.sqrt (aMinusSq21 A)) • 1 +
              (Real.sin (Real.sqrt (aMinusSq21 A)) / Real.sqrt (aMinusSq21 A)) •
                vecBivecPart h21 A)) := by
  rw [exp21_eq_of_aPlusSq_zero h21 A hp, co_of_pos hm, si_of_pos hm]

/-- Null-negative specialization of `exp21_eq` when `a₊² = 0` and `a₋² < 0`. -/
theorem exp21_eq_of_zero_neg (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (hp : aPlusSq21 A = 0) (hm : aMinusSq21 A < 0) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 2 1 A) •
        ((Real.exp (trivecCoeff h21 A) • (1 + psI h21)) * (1 + vecBivecPart h21 A) +
          (Real.exp (-trivecCoeff h21 A) • (1 - psI h21)) *
            (Real.cosh (Real.sqrt (-aMinusSq21 A)) • 1 +
              (Real.sinh (Real.sqrt (-aMinusSq21 A)) / Real.sqrt (-aMinusSq21 A)) •
                vecBivecPart h21 A)) := by
  rw [exp21_eq_of_aPlusSq_zero h21 A hp, co_of_neg hm, si_of_neg hm]

/-- Positive-null specialization of `exp21_eq` when `a₊² > 0` and `a₋² = 0`. -/
theorem exp21_eq_of_pos_zero (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (hp : 0 < aPlusSq21 A) (hm : aMinusSq21 A = 0) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 2 1 A) •
        ((Real.exp (trivecCoeff h21 A) • (1 + psI h21)) *
            (Real.cos (Real.sqrt (aPlusSq21 A)) • 1 +
              (Real.sin (Real.sqrt (aPlusSq21 A)) / Real.sqrt (aPlusSq21 A)) •
                vecBivecPart h21 A) +
          (Real.exp (-trivecCoeff h21 A) • (1 - psI h21)) * (1 + vecBivecPart h21 A)) := by
  rw [exp21_eq_of_aMinusSq_zero h21 A hm, co_of_pos hp, si_of_pos hp]

/-- Negative-null specialization of `exp21_eq` when `a₊² < 0` and `a₋² = 0`. -/
theorem exp21_eq_of_neg_zero (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (hp : aPlusSq21 A < 0) (hm : aMinusSq21 A = 0) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 2 1 A) •
        ((Real.exp (trivecCoeff h21 A) • (1 + psI h21)) *
            (Real.cosh (Real.sqrt (-aPlusSq21 A)) • 1 +
              (Real.sinh (Real.sqrt (-aPlusSq21 A)) / Real.sqrt (-aPlusSq21 A)) •
                vecBivecPart h21 A) +
          (Real.exp (-trivecCoeff h21 A) • (1 - psI h21)) * (1 + vecBivecPart h21 A)) := by
  rw [exp21_eq_of_aMinusSq_zero h21 A hm, co_of_neg hp, si_of_neg hp]

/-- Doubly-null specialization of `exp21_eq` when `a₊² = 0` and `a₋² = 0`. -/
theorem exp21_eq_of_zero_zero (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (hp : aPlusSq21 A = 0) (hm : aMinusSq21 A = 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff 2 1 A) •
        ((Real.cosh (trivecCoeff h21 A) • 1 + Real.sinh (trivecCoeff h21 A) • psI h21) *
          (1 + vecBivecPart h21 A)) := by
  rw [exp21_eq h21 A, hp, hm, co_zero, si_zero, one_smul, one_smul, ← add_mul,
    smul_comm (1 / 2 : ℝ) (Real.exp (scalarCoeff 2 1 A)), ← smul_mul_assoc,
    ← exp_split_psI h21 (psI_mul_self_21 h21), exp_split_psI_cosh_sinh h21 (psI_mul_self_21 h21)]

end Cl21ExpFree

section Cl21SpecialCases

private theorem bivec_coords_zero_of_bivecPart_eq_zero_21 (h21 : (2 + 1 : ℕ) = 3)
    {A : CliffordAlgebra (realCliffordForm 2 1)} (hbiv : bivecPart h21 A = 0) :
    bivecCoord₁₂ h21 A = 0 ∧ bivecCoord₁₃ h21 A = 0 ∧ bivecCoord₂₃ h21 A = 0 := by
  have h12 := congrArg (bivecCoord₁₂ h21) hbiv
  have h13 := congrArg (bivecCoord₁₃ h21) hbiv
  have h23 := congrArg (bivecCoord₂₃ h21) hbiv
  rw [bivecPart_def] at h12 h13 h23
  simp only [map_add, map_smul, map_zero, smul_eq_mul, bivecCoord₁₂_e₁₂, bivecCoord₁₂_e₁₃,
    bivecCoord₁₂_e₂₃, bivecCoord₁₃_e₁₂, bivecCoord₁₃_e₁₃, bivecCoord₁₃_e₂₃,
    bivecCoord₂₃_e₁₂, bivecCoord₂₃_e₁₃, bivecCoord₂₃_e₂₃, mul_one, mul_zero, add_zero,
    zero_add] at h12 h13 h23
  exact ⟨h12, h13, h23⟩

private theorem vec_coords_zero_of_vecPart_eq_zero_21 (h21 : (2 + 1 : ℕ) = 3)
    {A : CliffordAlgebra (realCliffordForm 2 1)} (hvec : vecPart h21 A = 0) :
    vecCoeff h21 0 A = 0 ∧ vecCoeff h21 1 A = 0 ∧ vecCoeff h21 2 A = 0 := by
  have h0 := congrArg (vecCoeff h21 0) hvec
  have h1 := congrArg (vecCoeff h21 1) hvec
  have h2 := congrArg (vecCoeff h21 2) hvec
  rw [vecPart_def] at h0 h1 h2
  simp only [map_add, map_smul, map_zero, smul_eq_mul, vecCoeff_e₁, vecCoeff_e₂, vecCoeff_e₃,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

private theorem aPlusSq21_of_bivec_zero (h21 : (2 + 1 : ℕ) = 3)
    {A : CliffordAlgebra (realCliffordForm 2 1)} (hbiv : bivecPart h21 A = 0) :
    aPlusSq21 A = -dotScalar 2 1 (vecPart h21 A) (vecPart h21 A) := by
  obtain ⟨h12, h13, h23⟩ := bivec_coords_zero_of_bivecPart_eq_zero_21 h21 hbiv
  rw [aPlusSq21_def h21 A, dotScalar_bivecPart_21 h21 A, trivecWedgeCoeff_def, h12, h13, h23]
  ring

private theorem aMinusSq21_of_bivec_zero (h21 : (2 + 1 : ℕ) = 3)
    {A : CliffordAlgebra (realCliffordForm 2 1)} (hbiv : bivecPart h21 A = 0) :
    aMinusSq21 A = -dotScalar 2 1 (vecPart h21 A) (vecPart h21 A) := by
  obtain ⟨h12, h13, h23⟩ := bivec_coords_zero_of_bivecPart_eq_zero_21 h21 hbiv
  rw [aMinusSq21_def h21 A, dotScalar_bivecPart_21 h21 A, trivecWedgeCoeff_def, h12, h13, h23]
  ring

private theorem aPlusSq21_of_vec_zero (h21 : (2 + 1 : ℕ) = 3)
    {A : CliffordAlgebra (realCliffordForm 2 1)} (hvec : vecPart h21 A = 0) :
    aPlusSq21 A = -dotScalar 2 1 (bivecPart h21 A) (bivecPart h21 A) := by
  obtain ⟨h0, h1, h2⟩ := vec_coords_zero_of_vecPart_eq_zero_21 h21 hvec
  rw [aPlusSq21_def h21 A, dotScalar_vecPart_21 h21 A, trivecWedgeCoeff_def, h0, h1, h2]
  ring

private theorem aMinusSq21_of_vec_zero (h21 : (2 + 1 : ℕ) = 3)
    {A : CliffordAlgebra (realCliffordForm 2 1)} (hvec : vecPart h21 A = 0) :
    aMinusSq21 A = -dotScalar 2 1 (bivecPart h21 A) (bivecPart h21 A) := by
  obtain ⟨h0, h1, h2⟩ := vec_coords_zero_of_vecPart_eq_zero_21 h21 hvec
  rw [aMinusSq21_def h21 A, dotScalar_vecPart_21 h21 A, trivecWedgeCoeff_def, h0, h1, h2]
  ring

/-- Special case `ba = 0` and `𝒜 = 0` in `Cl(2, 1)`:
`exp(a₀ + I a₁₂₃) = e^{a₀}(cosh a₁₂₃ + I sinh a₁₂₃)`. -/
theorem exp21_scalar_psI (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (hba : vecPart h21 A = 0) (h𝒜 : bivecPart h21 A = 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff 2 1 A) •
        (Real.cosh (trivecCoeff h21 A) • 1 + Real.sinh (trivecCoeff h21 A) • psI h21) := by
  rw [exp_decompose h21 A, vecBivecPart_def, hba, h𝒜, add_zero, NormedSpace.exp_zero, mul_one,
    exp_split_psI_cosh_sinh h21 (psI_mul_self_21 h21)]

/-- Unified pure-vector exponential with scalar and pseudoscalar parts (`𝒜 = 0`) in `Cl(2, 1)`. -/
theorem exp21_vec_of_scalar_psI (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) (h𝒜 : bivecPart h21 A = 0) :
    let s := dotScalar 2 1 (vecPart h21 A) (vecPart h21 A)
    NormedSpace.exp A =
      Real.exp (scalarCoeff 2 1 A) •
        ((Real.cosh (trivecCoeff h21 A) • 1 + Real.sinh (trivecCoeff h21 A) • psI h21) *
          (co (-s) • 1 + si (-s) • vecPart h21 A)) := by
  intro s
  rw [exp21_eq h21 A, aPlusSq21_of_bivec_zero h21 h𝒜, aMinusSq21_of_bivec_zero h21 h𝒜,
    vecBivecPart_def, h𝒜, add_zero, ← add_mul,
    smul_comm (1 / 2 : ℝ) (Real.exp (scalarCoeff 2 1 A)), ← smul_mul_assoc,
    ← exp_split_psI h21 (psI_mul_self_21 h21), exp_split_psI_cosh_sinh h21 (psI_mul_self_21 h21)]

/-- Sign branches (`ba² < 0`, `ba² > 0`, and null `ba² = 0`) for a vector with arbitrary
scalar and pseudoscalar parts (`𝒜 = 0`) in `Cl(2, 1)`. -/
theorem exp21_vec_of_scalar_psI_cases (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) (h𝒜 : bivecPart h21 A = 0) :
    let ba := vecPart h21 A
    let s := dotScalar 2 1 ba ba
    let pref := Real.exp (scalarCoeff 2 1 A) •
      (Real.cosh (trivecCoeff h21 A) • 1 + Real.sinh (trivecCoeff h21 A) • psI h21)
    (s < 0 → NormedSpace.exp A =
      pref * (Real.cos (Real.sqrt (-s)) • 1 +
        (Real.sin (Real.sqrt (-s)) / Real.sqrt (-s)) • ba)) ∧
    (0 < s → NormedSpace.exp A =
      pref * (Real.cosh (Real.sqrt s) • 1 +
        (Real.sinh (Real.sqrt s) / Real.sqrt s) • ba)) ∧
    (s = 0 → NormedSpace.exp A = pref * (1 + ba)) := by
  intro ba s pref
  have hunif := exp21_vec_of_scalar_psI h21 A h𝒜
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    have hpos : 0 < -s := neg_pos.mpr hs
    rw [hunif, co_of_pos hpos, si_of_pos hpos, smul_mul_assoc]
  · intro hs
    have hneg : -s < 0 := neg_lt_zero.mpr hs
    rw [hunif, co_of_neg hneg, si_of_neg hneg, neg_neg, smul_mul_assoc]
  · intro hs
    dsimp only [s] at hs
    rw [hunif, hs, neg_zero, co_zero, si_zero, one_smul, one_smul, smul_mul_assoc]

/-- Unified exponential of a pure vector (`a₀ = a₁₂₃ = 0`, `𝒜 = 0`) in `Cl(2, 1)`. -/
theorem exp21_vec_eq (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (ha0 : scalarCoeff 2 1 A = 0) (ha123 : trivecCoeff h21 A = 0)
    (h𝒜 : bivecPart h21 A = 0) :
    let s := dotScalar 2 1 (vecPart h21 A) (vecPart h21 A)
    NormedSpace.exp A = co (-s) • 1 + si (-s) • vecPart h21 A := by
  intro s
  have h := exp21_vec_of_scalar_psI h21 A h𝒜
  simp only [ha0, ha123, Real.exp_zero, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
    add_zero, one_mul] at h
  exact h

/-- Explicit sign branches (`ba² < 0`, `ba² > 0`, `ba² = 0`) for a pure vector
(`a₀ = a₁₂₃ = 0`, `𝒜 = 0`) in `Cl(2, 1)`. -/
theorem exp21_vec_cases (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (ha0 : scalarCoeff 2 1 A = 0) (ha123 : trivecCoeff h21 A = 0)
    (h𝒜 : bivecPart h21 A = 0) :
    let ba := vecPart h21 A
    let s := dotScalar 2 1 ba ba
    (s < 0 → NormedSpace.exp A =
      Real.cos (Real.sqrt (-s)) • 1 +
        (Real.sin (Real.sqrt (-s)) / Real.sqrt (-s)) • ba) ∧
    (0 < s → NormedSpace.exp A =
      Real.cosh (Real.sqrt s) • 1 +
        (Real.sinh (Real.sqrt s) / Real.sqrt s) • ba) ∧
    (s = 0 → NormedSpace.exp A = 1 + ba) := by
  intro ba s
  have hc := exp21_vec_of_scalar_psI_cases h21 A h𝒜
  simp only [ha0, ha123, Real.exp_zero, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
    add_zero, one_mul] at hc
  exact hc

/-- Unified pure-bivector exponential with scalar and pseudoscalar parts (`ba = 0`)
in `Cl(2, 1)`. -/
theorem exp21_bivec_of_scalar_psI (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) (hba : vecPart h21 A = 0) :
    let s := dotScalar 2 1 (bivecPart h21 A) (bivecPart h21 A)
    NormedSpace.exp A =
      Real.exp (scalarCoeff 2 1 A) •
        ((Real.cosh (trivecCoeff h21 A) • 1 + Real.sinh (trivecCoeff h21 A) • psI h21) *
          (co (-s) • 1 + si (-s) • bivecPart h21 A)) := by
  intro s
  rw [exp21_eq h21 A, aPlusSq21_of_vec_zero h21 hba, aMinusSq21_of_vec_zero h21 hba,
    vecBivecPart_def, hba, zero_add, ← add_mul,
    smul_comm (1 / 2 : ℝ) (Real.exp (scalarCoeff 2 1 A)), ← smul_mul_assoc,
    ← exp_split_psI h21 (psI_mul_self_21 h21), exp_split_psI_cosh_sinh h21 (psI_mul_self_21 h21)]

/-- Sign branches (`𝒜² < 0`, `𝒜² > 0`, and null `𝒜² = 0`) for a bivector with arbitrary scalar and
pseudoscalar parts (`ba = 0`) in `Cl(2, 1)`. -/
theorem exp21_bivec_of_scalar_psI_cases (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) (hba : vecPart h21 A = 0) :
    let 𝒜 := bivecPart h21 A
    let s := dotScalar 2 1 𝒜 𝒜
    let pref := Real.exp (scalarCoeff 2 1 A) •
      (Real.cosh (trivecCoeff h21 A) • 1 + Real.sinh (trivecCoeff h21 A) • psI h21)
    (s < 0 → NormedSpace.exp A =
      pref * (Real.cos (Real.sqrt (-s)) • 1 +
        (Real.sin (Real.sqrt (-s)) / Real.sqrt (-s)) • 𝒜)) ∧
    (0 < s → NormedSpace.exp A =
      pref * (Real.cosh (Real.sqrt s) • 1 +
        (Real.sinh (Real.sqrt s) / Real.sqrt s) • 𝒜)) ∧
    (s = 0 → NormedSpace.exp A = pref * (1 + 𝒜)) := by
  intro 𝒜 s pref
  have hunif := exp21_bivec_of_scalar_psI h21 A hba
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    have hpos : 0 < -s := neg_pos.mpr hs
    rw [hunif, co_of_pos hpos, si_of_pos hpos, smul_mul_assoc]
  · intro hs
    have hneg : -s < 0 := neg_lt_zero.mpr hs
    rw [hunif, co_of_neg hneg, si_of_neg hneg, neg_neg, smul_mul_assoc]
  · intro hs
    dsimp only [s] at hs
    rw [hunif, hs, neg_zero, co_zero, si_zero, one_smul, one_smul, smul_mul_assoc]

/-- Unified exponential of a pure bivector (`a₀ = a₁₂₃ = 0`, `ba = 0`) in `Cl(2, 1)`. -/
theorem exp21_bivec_eq (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (ha0 : scalarCoeff 2 1 A = 0) (ha123 : trivecCoeff h21 A = 0)
    (hba : vecPart h21 A = 0) :
    let s := dotScalar 2 1 (bivecPart h21 A) (bivecPart h21 A)
    NormedSpace.exp A = co (-s) • 1 + si (-s) • bivecPart h21 A := by
  intro s
  have h := exp21_bivec_of_scalar_psI h21 A hba
  simp only [ha0, ha123, Real.exp_zero, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
    add_zero, one_mul] at h
  exact h

/-- Explicit sign branches (`𝒜² < 0`, `𝒜² > 0`, `𝒜² = 0`) for a pure bivector
(`a₀ = a₁₂₃ = 0`, `ba = 0`) in `Cl(2, 1)`. -/
theorem exp21_bivec_cases (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1))
    (ha0 : scalarCoeff 2 1 A = 0) (ha123 : trivecCoeff h21 A = 0)
    (hba : vecPart h21 A = 0) :
    let 𝒜 := bivecPart h21 A
    let s := dotScalar 2 1 𝒜 𝒜
    (s < 0 → NormedSpace.exp A =
      Real.cos (Real.sqrt (-s)) • 1 +
        (Real.sin (Real.sqrt (-s)) / Real.sqrt (-s)) • 𝒜) ∧
    (0 < s → NormedSpace.exp A =
      Real.cosh (Real.sqrt s) • 1 +
        (Real.sinh (Real.sqrt s) / Real.sqrt s) • 𝒜) ∧
    (s = 0 → NormedSpace.exp A = 1 + 𝒜) := by
  intro 𝒜 s
  have hc := exp21_bivec_of_scalar_psI_cases h21 A hba
  simp only [ha0, ha123, Real.exp_zero, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
    add_zero, one_mul] at hc
  exact hc

end Cl21SpecialCases

section Cl21Examples

/-- Multivector from Example 4 (`exp3Brno.tex:723–724`):
`-8 - 6 e₂ - 9 e₃ + 5 e₁₂ - 5 e₁₃ + 6 e₂₃ - 4 I`. -/
noncomputable def ex4MV : CliffordAlgebra (realCliffordForm 2 1) :=
  (-8 : ℝ) • 1 - (6 : ℝ) • e₂ (rfl : (2 + 1 : ℕ) = 3) -
    (9 : ℝ) • e₃ (rfl : (2 + 1 : ℕ) = 3) + (5 : ℝ) • e₁₂ (rfl : (2 + 1 : ℕ) = 3) -
    (5 : ℝ) • e₁₃ (rfl : (2 + 1 : ℕ) = 3) + (6 : ℝ) • e₂₃ (rfl : (2 + 1 : ℕ) = 3) -
    (4 : ℝ) • psI (rfl : (2 + 1 : ℕ) = 3)

theorem ex4MV_def (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    ex4MV = (-8 : ℝ) • 1 - (6 : ℝ) • e₂ h21 - (9 : ℝ) • e₃ h21 + (5 : ℝ) • e₁₂ h21 -
      (5 : ℝ) • e₁₃ h21 + (6 : ℝ) • e₂₃ h21 - (4 : ℝ) • psI h21 := (rfl)

private theorem ex4MV_coeffs (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    scalarCoeff 2 1 ex4MV = -8 ∧ trivecCoeff h21 ex4MV = -4 ∧
      vecCoeff h21 0 ex4MV = 0 ∧ vecCoeff h21 1 ex4MV = -6 ∧ vecCoeff h21 2 ex4MV = -9 ∧
      bivecCoord₁₂ h21 ex4MV = 5 ∧ bivecCoord₁₃ h21 ex4MV = -5 ∧ bivecCoord₂₃ h21 ex4MV = 6 := by
  rw [ex4MV_def h21]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [map_sub, map_add, map_smul, smul_eq_mul, scalarCoeff_one, scalarCoeff_e₂,
        scalarCoeff_e₃, scalarCoeff_e₁₂, scalarCoeff_e₁₃, scalarCoeff_e₂₃, scalarCoeff_psI,
        trivecCoeff_one, trivecCoeff_e₂, trivecCoeff_e₃, trivecCoeff_e₁₂, trivecCoeff_e₁₃,
        trivecCoeff_e₂₃, trivecCoeff_psI, vecCoeff_one, vecCoeff_e₂, vecCoeff_e₃,
        vecCoeff_e₁₂, vecCoeff_e₁₃, vecCoeff_e₂₃, vecCoeff_psI, bivecCoord₁₂_one,
        bivecCoord₁₂_e₂, bivecCoord₁₂_e₃, bivecCoord₁₂_e₁₂, bivecCoord₁₂_e₁₃,
        bivecCoord₁₂_e₂₃, bivecCoord₁₂_psI, bivecCoord₁₃_one, bivecCoord₁₃_e₂,
        bivecCoord₁₃_e₃, bivecCoord₁₃_e₁₂, bivecCoord₁₃_e₁₃, bivecCoord₁₃_e₂₃,
        bivecCoord₁₃_psI, bivecCoord₂₃_one, bivecCoord₂₃_e₂, bivecCoord₂₃_e₃,
        bivecCoord₂₃_e₁₂, bivecCoord₂₃_e₁₃, bivecCoord₂₃_e₂₃, bivecCoord₂₃_psI,
        Fin.reduceEq, ↓reduceIte]
      norm_num

theorem aMinusSq21_ex4MV : aMinusSq21 ex4MV = -141 := by
  obtain ⟨_, _, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex4MV_coeffs (rfl : (2 + 1 : ℕ) = 3)
  rw [aMinusSq21_eq_coord (rfl : (2 + 1 : ℕ) = 3) ex4MV, hv0, hv1, hv2, hb12, hb13, hb23]
  norm_num

theorem aPlusSq21_ex4MV : aPlusSq21 ex4MV = 159 := by
  obtain ⟨_, _, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex4MV_coeffs (rfl : (2 + 1 : ℕ) = 3)
  rw [aPlusSq21_eq_coord (rfl : (2 + 1 : ℕ) = 3) ex4MV, hv0, hv1, hv2, hb12, hb13, hb23]
  norm_num

/-- Exact evaluation of `exp(ex4MV)` matching Example 4 (`exp3Brno.tex:728–734`). -/
theorem exp21_ex4MV (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    let X := -(6 : ℝ) • e₂ h21 - (9 : ℝ) • e₃ h21 + (5 : ℝ) • e₁₂ h21 -
      (5 : ℝ) • e₁₃ h21 + (6 : ℝ) • e₂₃ h21
    NormedSpace.exp ex4MV =
      (1 / 2 : ℝ) • (Real.exp 8)⁻¹ •
        (((Real.exp 4)⁻¹ • (1 + psI h21)) *
            (Real.cos (Real.sqrt 159) • 1 +
              (Real.sin (Real.sqrt 159) / Real.sqrt 159) • X) +
          (Real.exp 4 • (1 - psI h21)) *
            (Real.cosh (Real.sqrt 141) • 1 +
              (Real.sinh (Real.sqrt 141) / Real.sqrt 141) • X)) := by
  intro X
  obtain ⟨ha0, ha123, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex4MV_coeffs h21
  have hvb : vecBivecPart h21 ex4MV = X := by
    rw [vecBivecPart_def, vecPart_def, bivecPart_def, hv0, hv1, hv2, hb12, hb13, hb23]
    dsimp only [X]
    module
  have hp : 0 < aPlusSq21 ex4MV := by rw [aPlusSq21_ex4MV]; norm_num
  have hm : aMinusSq21 ex4MV < 0 := by rw [aMinusSq21_ex4MV]; norm_num
  rw [exp21_eq_of_pos_neg h21 ex4MV hp hm, ha0, ha123, aPlusSq21_ex4MV, aMinusSq21_ex4MV, hvb,
    Real.exp_neg, Real.exp_neg]
  norm_num

/-- Multivector from Example 5 (`exp3Brno.tex:738–739`): `-6 e₂ + 5 e₁₂ + I`. -/
noncomputable def ex5MV : CliffordAlgebra (realCliffordForm 2 1) :=
  -(6 : ℝ) • e₂ (rfl : (2 + 1 : ℕ) = 3) + (5 : ℝ) • e₁₂ (rfl : (2 + 1 : ℕ) = 3) +
    psI (rfl : (2 + 1 : ℕ) = 3)

theorem ex5MV_def (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    ex5MV = -(6 : ℝ) • e₂ h21 + (5 : ℝ) • e₁₂ h21 + psI h21 := (rfl)

private theorem ex5MV_coeffs (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    scalarCoeff 2 1 ex5MV = 0 ∧ trivecCoeff h21 ex5MV = 1 ∧
      vecCoeff h21 0 ex5MV = 0 ∧ vecCoeff h21 1 ex5MV = -6 ∧ vecCoeff h21 2 ex5MV = 0 ∧
      bivecCoord₁₂ h21 ex5MV = 5 ∧ bivecCoord₁₃ h21 ex5MV = 0 ∧ bivecCoord₂₃ h21 ex5MV = 0 := by
  rw [ex5MV_def h21]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [map_add, map_smul, smul_eq_mul, scalarCoeff_e₂, scalarCoeff_e₁₂,
        scalarCoeff_psI, trivecCoeff_e₂, trivecCoeff_e₁₂, trivecCoeff_psI, vecCoeff_e₂,
        vecCoeff_e₁₂, vecCoeff_psI, bivecCoord₁₂_e₂, bivecCoord₁₂_e₁₂, bivecCoord₁₂_psI,
        bivecCoord₁₃_e₂, bivecCoord₁₃_e₁₂, bivecCoord₁₃_psI, bivecCoord₂₃_e₂, bivecCoord₂₃_e₁₂,
        bivecCoord₂₃_psI, Fin.reduceEq, ↓reduceIte]
      norm_num

theorem aMinusSq21_ex5MV : aMinusSq21 ex5MV = -11 := by
  obtain ⟨_, _, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex5MV_coeffs (rfl : (2 + 1 : ℕ) = 3)
  rw [aMinusSq21_eq_coord (rfl : (2 + 1 : ℕ) = 3) ex5MV, hv0, hv1, hv2, hb12, hb13, hb23]
  norm_num

theorem aPlusSq21_ex5MV : aPlusSq21 ex5MV = -11 := by
  obtain ⟨_, _, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex5MV_coeffs (rfl : (2 + 1 : ℕ) = 3)
  rw [aPlusSq21_eq_coord (rfl : (2 + 1 : ℕ) = 3) ex5MV, hv0, hv1, hv2, hb12, hb13, hb23]
  norm_num

/-- Exact evaluation of `exp(ex5MV)` matching Example 5 (`exp3Brno.tex:743–744`). -/
theorem exp21_ex5MV (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    NormedSpace.exp ex5MV =
      (1 / 2 : ℝ) •
        ((Real.exp 1 • (1 + psI h21) + Real.exp (-1 : ℝ) • (1 - psI h21)) *
          (Real.cosh (Real.sqrt 11) • 1 +
            (Real.sinh (Real.sqrt 11) / Real.sqrt 11) •
              (-(6 : ℝ) • e₂ h21 + (5 : ℝ) • e₁₂ h21))) := by
  obtain ⟨ha0, ha123, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex5MV_coeffs h21
  have hvb : vecBivecPart h21 ex5MV = -(6 : ℝ) • e₂ h21 + (5 : ℝ) • e₁₂ h21 := by
    rw [vecBivecPart_def, vecPart_def, bivecPart_def, hv0, hv1, hv2, hb12, hb13, hb23]
    module
  have hp : aPlusSq21 ex5MV < 0 := by rw [aPlusSq21_ex5MV]; norm_num
  have hm : aMinusSq21 ex5MV < 0 := by rw [aMinusSq21_ex5MV]; norm_num
  rw [exp21_eq_of_neg_neg h21 ex5MV hp hm, ha0, ha123, aPlusSq21_ex5MV, aMinusSq21_ex5MV, hvb,
    Real.exp_zero, one_smul, ← add_mul]
  norm_num

/-- Multivector from Example 6 (`exp3Brno.tex:750`): `2 + e₃ + 6 e₁₂ + 3 I`. -/
noncomputable def ex6MV : CliffordAlgebra (realCliffordForm 2 1) :=
  (2 : ℝ) • 1 + e₃ (rfl : (2 + 1 : ℕ) = 3) + (6 : ℝ) • e₁₂ (rfl : (2 + 1 : ℕ) = 3) +
    (3 : ℝ) • psI (rfl : (2 + 1 : ℕ) = 3)

theorem ex6MV_def (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    ex6MV = (2 : ℝ) • 1 + e₃ h21 + (6 : ℝ) • e₁₂ h21 + (3 : ℝ) • psI h21 := (rfl)

private theorem ex6MV_coeffs (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    scalarCoeff 2 1 ex6MV = 2 ∧ trivecCoeff h21 ex6MV = 3 ∧
      vecCoeff h21 0 ex6MV = 0 ∧ vecCoeff h21 1 ex6MV = 0 ∧ vecCoeff h21 2 ex6MV = 1 ∧
      bivecCoord₁₂ h21 ex6MV = 6 ∧ bivecCoord₁₃ h21 ex6MV = 0 ∧ bivecCoord₂₃ h21 ex6MV = 0 := by
  rw [ex6MV_def h21]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [map_add, map_smul, smul_eq_mul, scalarCoeff_one, scalarCoeff_e₃,
        scalarCoeff_e₁₂, scalarCoeff_psI, trivecCoeff_one, trivecCoeff_e₃, trivecCoeff_e₁₂,
        trivecCoeff_psI, vecCoeff_one, vecCoeff_e₃, vecCoeff_e₁₂, vecCoeff_psI,
        bivecCoord₁₂_one, bivecCoord₁₂_e₃, bivecCoord₁₂_e₁₂, bivecCoord₁₂_psI,
        bivecCoord₁₃_one, bivecCoord₁₃_e₃, bivecCoord₁₃_e₁₂, bivecCoord₁₃_psI,
        bivecCoord₂₃_one, bivecCoord₂₃_e₃, bivecCoord₂₃_e₁₂, bivecCoord₂₃_psI,
        Fin.reduceEq, ↓reduceIte]
      norm_num

theorem aMinusSq21_ex6MV : aMinusSq21 ex6MV = 49 := by
  obtain ⟨_, _, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex6MV_coeffs (rfl : (2 + 1 : ℕ) = 3)
  rw [aMinusSq21_eq_coord (rfl : (2 + 1 : ℕ) = 3) ex6MV, hv0, hv1, hv2, hb12, hb13, hb23]
  norm_num

theorem aPlusSq21_ex6MV : aPlusSq21 ex6MV = 25 := by
  obtain ⟨_, _, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex6MV_coeffs (rfl : (2 + 1 : ℕ) = 3)
  rw [aPlusSq21_eq_coord (rfl : (2 + 1 : ℕ) = 3) ex6MV, hv0, hv1, hv2, hb12, hb13, hb23]
  norm_num

/-- Exact evaluation of `exp(ex6MV)` matching Example 6 (`exp3Brno.tex:754–757`). -/
theorem exp21_ex6MV (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    let X := e₃ h21 + (6 : ℝ) • e₁₂ h21
    NormedSpace.exp ex6MV =
      (1 / 2 : ℝ) • Real.exp 2 •
        ((Real.exp 3 • (1 + psI h21)) * (Real.cos 5 • 1 + (Real.sin 5 / 5) • X) +
          (Real.exp (-3 : ℝ) • (1 - psI h21)) * (Real.cos 7 • 1 + (Real.sin 7 / 7) • X)) := by
  intro X
  obtain ⟨ha0, ha123, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex6MV_coeffs h21
  have hvb : vecBivecPart h21 ex6MV = X := by
    rw [vecBivecPart_def, vecPart_def, bivecPart_def, hv0, hv1, hv2, hb12, hb13, hb23]
    dsimp only [X]
    module
  have hp : 0 < aPlusSq21 ex6MV := by rw [aPlusSq21_ex6MV]; norm_num
  have hm : 0 < aMinusSq21 ex6MV := by rw [aMinusSq21_ex6MV]; norm_num
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h49 : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [exp21_eq_of_pos_pos h21 ex6MV hp hm, ha0, ha123, aPlusSq21_ex6MV, aMinusSq21_ex6MV,
    h25, h49, hvb]

/-- Multivector from Example 7 (`exp3Brno.tex:762–763`):
`2 - 10 e₂ - 10 e₃ + 2 e₁₃ + e₂₃ + I`. -/
noncomputable def ex7MV : CliffordAlgebra (realCliffordForm 2 1) :=
  (2 : ℝ) • 1 - (10 : ℝ) • e₂ (rfl : (2 + 1 : ℕ) = 3) -
    (10 : ℝ) • e₃ (rfl : (2 + 1 : ℕ) = 3) + (2 : ℝ) • e₁₃ (rfl : (2 + 1 : ℕ) = 3) +
    e₂₃ (rfl : (2 + 1 : ℕ) = 3) + psI (rfl : (2 + 1 : ℕ) = 3)

theorem ex7MV_def (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    ex7MV = (2 : ℝ) • 1 - (10 : ℝ) • e₂ h21 - (10 : ℝ) • e₃ h21 + (2 : ℝ) • e₁₃ h21 +
      e₂₃ h21 + psI h21 := (rfl)

private theorem ex7MV_coeffs (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    scalarCoeff 2 1 ex7MV = 2 ∧ trivecCoeff h21 ex7MV = 1 ∧
      vecCoeff h21 0 ex7MV = 0 ∧ vecCoeff h21 1 ex7MV = -10 ∧ vecCoeff h21 2 ex7MV = -10 ∧
      bivecCoord₁₂ h21 ex7MV = 0 ∧ bivecCoord₁₃ h21 ex7MV = 2 ∧ bivecCoord₂₃ h21 ex7MV = 1 := by
  rw [ex7MV_def h21]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [map_add, map_sub, map_smul, smul_eq_mul, scalarCoeff_one, scalarCoeff_e₂,
        scalarCoeff_e₃, scalarCoeff_e₁₃, scalarCoeff_e₂₃, scalarCoeff_psI, trivecCoeff_one,
        trivecCoeff_e₂, trivecCoeff_e₃, trivecCoeff_e₁₃, trivecCoeff_e₂₃, trivecCoeff_psI,
        vecCoeff_one, vecCoeff_e₂, vecCoeff_e₃, vecCoeff_e₁₃, vecCoeff_e₂₃, vecCoeff_psI,
        bivecCoord₁₂_one, bivecCoord₁₂_e₂, bivecCoord₁₂_e₃, bivecCoord₁₂_e₁₃,
        bivecCoord₁₂_e₂₃, bivecCoord₁₂_psI, bivecCoord₁₃_one, bivecCoord₁₃_e₂,
        bivecCoord₁₃_e₃, bivecCoord₁₃_e₁₃, bivecCoord₁₃_e₂₃, bivecCoord₁₃_psI,
        bivecCoord₂₃_one, bivecCoord₂₃_e₂, bivecCoord₂₃_e₃, bivecCoord₂₃_e₁₃,
        bivecCoord₂₃_e₂₃, bivecCoord₂₃_psI, Fin.reduceEq, ↓reduceIte]
      norm_num

theorem aMinusSq21_ex7MV : aMinusSq21 ex7MV = 35 := by
  obtain ⟨_, _, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex7MV_coeffs (rfl : (2 + 1 : ℕ) = 3)
  rw [aMinusSq21_eq_coord (rfl : (2 + 1 : ℕ) = 3) ex7MV, hv0, hv1, hv2, hb12, hb13, hb23]
  norm_num

theorem aPlusSq21_ex7MV : aPlusSq21 ex7MV = -45 := by
  obtain ⟨_, _, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex7MV_coeffs (rfl : (2 + 1 : ℕ) = 3)
  rw [aPlusSq21_eq_coord (rfl : (2 + 1 : ℕ) = 3) ex7MV, hv0, hv1, hv2, hb12, hb13, hb23]
  norm_num

/-- Exact evaluation of `exp(ex7MV)` matching Example 7 (`exp3Brno.tex:767–770`). -/
theorem exp21_ex7MV (h21 : (2 + 1 : ℕ) = 3 := rfl) :
    let X := -(10 : ℝ) • e₂ h21 - (10 : ℝ) • e₃ h21 + (2 : ℝ) • e₁₃ h21 + e₂₃ h21
    NormedSpace.exp ex7MV =
      (1 / 2 : ℝ) • Real.exp 2 •
        ((Real.exp 1 • (1 + psI h21)) *
            (Real.cosh (3 * Real.sqrt 5) • 1 +
              (Real.sinh (3 * Real.sqrt 5) / (3 * Real.sqrt 5)) • X) +
          (Real.exp (-1 : ℝ) • (1 - psI h21)) *
            (Real.cos (Real.sqrt 35) • 1 +
              (Real.sin (Real.sqrt 35) / Real.sqrt 35) • X)) := by
  intro X
  obtain ⟨ha0, ha123, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex7MV_coeffs h21
  have hvb : vecBivecPart h21 ex7MV = X := by
    rw [vecBivecPart_def, vecPart_def, bivecPart_def, hv0, hv1, hv2, hb12, hb13, hb23]
    dsimp only [X]
    module
  have hp : aPlusSq21 ex7MV < 0 := by rw [aPlusSq21_ex7MV]; norm_num
  have hm : 0 < aMinusSq21 ex7MV := by rw [aMinusSq21_ex7MV]; norm_num
  have h45 : Real.sqrt 45 = 3 * Real.sqrt 5 := by
    rw [show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [exp21_eq_of_neg_pos h21 ex7MV hp hm, ha0, ha123, aPlusSq21_ex7MV, aMinusSq21_ex7MV, hvb]
  norm_num
  rw [h45]

end Cl21Examples

section Cl21Factorization

/-- Multiplicative factorization of `exp A` in `Cl(2, 1)` when `𝒜 = 0`:
`exp(a₀ + ba + I a₁₂₃) = e^{a₀}(cosh a₁₂₃ + I sinh a₁₂₃) exp(ba)`. -/
theorem exp21_add_vec_eq_mul (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) (h𝒜 : bivecPart h21 A = 0) :
    NormedSpace.exp A =
      (Real.exp (scalarCoeff 2 1 A) •
        (Real.cosh (trivecCoeff h21 A) • 1 + Real.sinh (trivecCoeff h21 A) • psI h21)) *
      NormedSpace.exp (vecPart h21 A) := by
  rw [exp_decompose h21 A, vecBivecPart_def, h𝒜, add_zero,
    exp_split_psI_cosh_sinh h21 (psI_mul_self_21 h21), smul_mul_assoc]

/-- Multiplicative factorization of `exp A` in `Cl(2, 1)` when `ba = 0`:
`exp(a₀ + 𝒜 + I a₁₂₃) = e^{a₀}(cosh a₁₂₃ + I sinh a₁₂₃) exp(𝒜)`. -/
theorem exp21_add_bivec_eq_mul (h21 : (2 + 1 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 2 1)) (hba : vecPart h21 A = 0) :
    NormedSpace.exp A =
      (Real.exp (scalarCoeff 2 1 A) •
        (Real.cosh (trivecCoeff h21 A) • 1 + Real.sinh (trivecCoeff h21 A) • psI h21)) *
      NormedSpace.exp (bivecPart h21 A) := by
  rw [exp_decompose h21 A, vecBivecPart_def, hba, zero_add,
    exp_split_psI_cosh_sinh h21 (psI_mul_self_21 h21), smul_mul_assoc]

end Cl21Factorization

end Papers.arxiv_2108_01371
