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

public import Papers.arxiv_2108_01371.Defs
public import Papers.arxiv_2108_01371.CoreExp

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Multivector Exponentials in `Cl(0, 3)`

Formalization of Section 3 (`sec:Cl03`) of Acus and Dargys (`exp3Brno.tex`), covering the
coordinate-free exponential formula in `Cl(0, 3)`, its scalar parameters `a₋` and `a₊`,
the `sin x / x → 1` boundary limit (`Real.sinc`), multivector magnitudes and de Moivre special
cases, Example 1, and Subsection 3.2 on vector-bivector entanglement.

## Main declarations

* `aMinusSq03`, `aPlusSq03`, `aMinus03`, `aPlus03`: the scalar parameters `a₋` and `a₊`, their
  coordinate-free wedge forms, and their sum-of-squares coordinate expansions.
* `exp03_eq_sinc`, `exp03_eq_of_ne_zero`, `tendsto_sin_div_self_zero`: the general
  coordinate-free exponential in `Cl(0, 3)` (`exp03free`), valid unconditionally via `Real.sinc`.
* `mag03`, `exp03_vec_eq`, `exp03_bivec_eq`, `exp03_scalar_psI`: magnitudes and de Moivre
  specializations (`MoivreA`, `MoivreB`).
* `ex1MV`, `aMinus03_ex1MV`, `aPlus03_ex1MV`, `exp03_ex1MV`: Example 1.
* `exp03_entangleA`, `entangleB_false`, `entangleB_not_forall`, `exp03_entangleB_sharp`:
  Subsection 3.2 (`entangleA`), concrete counterexample refuting `entangleB`, and exact sharp
  formula for `exp(a₃ e₃ + a₁₂ e₁₂)`.

## Source correspondence

* `exp3Brno.tex`, Sec. 3 (`sec:Cl03`, lines 366–535).

## Formalization Notes

* Eq. `entangleB` (`exp3Brno.tex:526–528`) is false (for example at `a₃ = 1, a₁₂ = 2`, where
  `a₁₂ - a₃ = 1 ≠ 0` and all other coordinates vanish): `entangleB_false` and
  `entangleB_not_forall` disprove it under standard Lean axioms, and `exp03_entangleB_sharp`
  gives the exact closed form for all `a₃, a₁₂ : ℝ`.
-/

public section

open CliffordAlgebra TauCeti
open scoped Topology

namespace Papers.arxiv_2108_01371

section Cl03Scalars

/-- Square of the scalar parameter `a₋` in `Cl(0, 3)` in coordinate-free form:
`-(ba · ba + 𝒜 · 𝒜) + 2 (I (ba ∧ 𝒜))₀`. -/
noncomputable def aMinusSq03 (A : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  -(dotScalar 0 3 (vecPart (rfl : (0 + 3 : ℕ) = 3) A)
      (vecPart (rfl : (0 + 3 : ℕ) = 3) A) +
    dotScalar 0 3 (bivecPart (rfl : (0 + 3 : ℕ) = 3) A)
      (bivecPart (rfl : (0 + 3 : ℕ) = 3) A)) +
    2 * trivecWedgeCoeff (rfl : (0 + 3 : ℕ) = 3) A

/-- Square of the scalar parameter `a₊` in `Cl(0, 3)` in coordinate-free form:
`-(ba · ba + 𝒜 · 𝒜) - 2 (I (ba ∧ 𝒜))₀`. -/
noncomputable def aPlusSq03 (A : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  -(dotScalar 0 3 (vecPart (rfl : (0 + 3 : ℕ) = 3) A)
      (vecPart (rfl : (0 + 3 : ℕ) = 3) A) +
    dotScalar 0 3 (bivecPart (rfl : (0 + 3 : ℕ) = 3) A)
      (bivecPart (rfl : (0 + 3 : ℕ) = 3) A)) -
    2 * trivecWedgeCoeff (rfl : (0 + 3 : ℕ) = 3) A

theorem aMinusSq03_def (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aMinusSq03 A =
      -(dotScalar 0 3 (vecPart h03 A) (vecPart h03 A) +
        dotScalar 0 3 (bivecPart h03 A) (bivecPart h03 A)) +
        2 * trivecWedgeCoeff h03 A := (rfl)

theorem aPlusSq03_def (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aPlusSq03 A =
      -(dotScalar 0 3 (vecPart h03 A) (vecPart h03 A) +
        dotScalar 0 3 (bivecPart h03 A) (bivecPart h03 A)) -
        2 * trivecWedgeCoeff h03 A := (rfl)

/-- Algebra-embedded pseudoscalar wedge term `2 I (ba ∧ 𝒜)` in `Cl(0, 3)`. -/
theorem two_smul_psI_mul_wedgeBV (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 3)) (2 * trivecWedgeCoeff h03 A) =
      (2 : ℝ) • psI h03 * wedgeBV (vecPart h03 A) (bivecPart h03 A) := by
  rw [wedgeBV_eq_trivecWedgeCoeff, smul_mul_assoc, mul_smul_comm, psI_mul_self_03,
    smul_smul, Algebra.algebraMap_eq_smul_one]

/-- Coordinate-free Clifford identity for `a₋²` matching Eq. `aplius`. -/
theorem algebraMap_aMinusSq03 (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 3)) (aMinusSq03 A) =
      -(algebraMap ℝ _ (dotScalar 0 3 (vecPart h03 A) (vecPart h03 A) +
        dotScalar 0 3 (bivecPart h03 A) (bivecPart h03 A))) +
        (2 : ℝ) • psI h03 * wedgeBV (vecPart h03 A) (bivecPart h03 A) := by
  rw [aMinusSq03_def h03 A, map_add, map_neg, two_smul_psI_mul_wedgeBV h03 A]

/-- Coordinate-free Clifford identity for `a₊²` matching Eq. `aminus`. -/
theorem algebraMap_aPlusSq03 (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 3)) (aPlusSq03 A) =
      -(algebraMap ℝ _ (dotScalar 0 3 (vecPart h03 A) (vecPart h03 A) +
        dotScalar 0 3 (bivecPart h03 A) (bivecPart h03 A))) -
        (2 : ℝ) • psI h03 * wedgeBV (vecPart h03 A) (bivecPart h03 A) := by
  rw [aPlusSq03_def h03 A, map_sub, map_neg, two_smul_psI_mul_wedgeBV h03 A]

/-- Sum-of-squares coordinate expansion for `a₋²` (Eq. `aplius`). -/
theorem aMinusSq03_eq_coord (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aMinusSq03 A =
      (vecCoeff h03 2 A + bivecCoord₁₂ h03 A) ^ 2 +
        (vecCoeff h03 1 A - bivecCoord₁₃ h03 A) ^ 2 +
        (vecCoeff h03 0 A + bivecCoord₂₃ h03 A) ^ 2 := by
  rw [aMinusSq03_def h03 A, dotScalar_vecPart, dotScalar_bivecPart, trivecWedgeCoeff_def]
  simp only [realCliffordWeight_03]
  ring

/-- Sum-of-squares coordinate expansion for `a₊²` (Eq. `aminus`). -/
theorem aPlusSq03_eq_coord (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aPlusSq03 A =
      (vecCoeff h03 2 A - bivecCoord₁₂ h03 A) ^ 2 +
        (vecCoeff h03 1 A + bivecCoord₁₃ h03 A) ^ 2 +
        (vecCoeff h03 0 A - bivecCoord₂₃ h03 A) ^ 2 := by
  rw [aPlusSq03_def h03 A, dotScalar_vecPart, dotScalar_bivecPart, trivecWedgeCoeff_def]
  simp only [realCliffordWeight_03]
  ring

theorem aMinusSq03_nonneg (A : CliffordAlgebra (realCliffordForm 0 3)) :
    0 ≤ aMinusSq03 A := by
  rw [aMinusSq03_eq_coord (rfl : (0 + 3 : ℕ) = 3) A]
  positivity

theorem aPlusSq03_nonneg (A : CliffordAlgebra (realCliffordForm 0 3)) :
    0 ≤ aPlusSq03 A := by
  rw [aPlusSq03_eq_coord (rfl : (0 + 3 : ℕ) = 3) A]
  positivity

/-- Scalar mixing parameter `a₋` in `Cl(0, 3)`. -/
noncomputable def aMinus03 (A : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  Real.sqrt (aMinusSq03 A)

/-- Scalar mixing parameter `a₊` in `Cl(0, 3)`. -/
noncomputable def aPlus03 (A : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  Real.sqrt (aPlusSq03 A)

theorem aMinus03_def (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aMinus03 A = Real.sqrt (aMinusSq03 A) := (rfl)

theorem aPlus03_def (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aPlus03 A = Real.sqrt (aPlusSq03 A) := (rfl)

theorem aMinus03_nonneg (A : CliffordAlgebra (realCliffordForm 0 3)) : 0 ≤ aMinus03 A :=
  Real.sqrt_nonneg _

theorem aPlus03_nonneg (A : CliffordAlgebra (realCliffordForm 0 3)) : 0 ≤ aPlus03 A :=
  Real.sqrt_nonneg _

@[simp]
theorem aMinus03_sq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aMinus03 A ^ 2 = aMinusSq03 A :=
  Real.sq_sqrt (aMinusSq03_nonneg A)

@[simp]
theorem aPlus03_sq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aPlus03 A ^ 2 = aPlusSq03 A :=
  Real.sq_sqrt (aPlusSq03_nonneg A)

theorem aMinus03_eq_coord (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aMinus03 A = Real.sqrt ((vecCoeff h03 2 A + bivecCoord₁₂ h03 A) ^ 2 +
      (vecCoeff h03 1 A - bivecCoord₁₃ h03 A) ^ 2 +
      (vecCoeff h03 0 A + bivecCoord₂₃ h03 A) ^ 2) := by
  rw [aMinus03_def, aMinusSq03_eq_coord h03 A]

theorem aPlus03_eq_coord (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aPlus03 A = Real.sqrt ((vecCoeff h03 2 A - bivecCoord₁₂ h03 A) ^ 2 +
      (vecCoeff h03 1 A + bivecCoord₁₃ h03 A) ^ 2 +
      (vecCoeff h03 0 A - bivecCoord₂₃ h03 A) ^ 2) := by
  rw [aPlus03_def, aPlusSq03_eq_coord h03 A]

end Cl03Scalars

section Cl03ExpFree

/-- Coordinate-free exponential formula in `Cl(0, 3)` (`exp03free`), unconditionally valid for
all multivectors `A` (including `a₊ = 0` or `a₋ = 0`) via `Real.sinc`. -/
theorem exp03_eq_sinc (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 0 3 A) •
        ((Real.exp (trivecCoeff h03 A) • (1 + psI h03)) *
            (Real.cos (aPlus03 A) • 1 + Real.sinc (aPlus03 A) • vecBivecPart h03 A) +
          (Real.exp (-trivecCoeff h03 A) • (1 - psI h03)) *
            (Real.cos (aMinus03 A) • 1 + Real.sinc (aMinus03 A) • vecBivecPart h03 A)) := by
  have h := exp_split_eq h03 (psI_mul_self_03 h03) A
  dsimp only at h
  rw [← aPlusSq03_def h03 A, ← aMinusSq03_def h03 A, ← aPlus03_sq A, ← aMinus03_sq A,
    co_sq, si_sq, co_sq, si_sq] at h
  exact h

/-- Generic coordinate-free exponential formula in `Cl(0, 3)` when `a₊ ≠ 0` and `a₋ ≠ 0`
(Eq. `exp03free`). -/
theorem exp03_eq_of_ne_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3))
    (hp : aPlus03 A ≠ 0) (hm : aMinus03 A ≠ 0) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 0 3 A) •
        ((Real.exp (trivecCoeff h03 A) • (1 + psI h03)) *
            (Real.cos (aPlus03 A) • 1 +
              (Real.sin (aPlus03 A) / aPlus03 A) • vecBivecPart h03 A) +
          (Real.exp (-trivecCoeff h03 A) • (1 - psI h03)) *
            (Real.cos (aMinus03 A) • 1 +
              (Real.sin (aMinus03 A) / aMinus03 A) • vecBivecPart h03 A)) := by
  rw [exp03_eq_sinc h03 A, Real.sinc_of_ne_zero hp, Real.sinc_of_ne_zero hm]

/-- Removable singularity limit justifying `exp03_eq_sinc` at `a± = 0` (`Real.sinc 0 = 1`). -/
theorem tendsto_sin_div_self_zero :
    Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hlim : Filter.Tendsto Real.sinc (𝓝[≠] 0) (𝓝 1) := by
    rw [← Real.sinc_zero]
    exact Real.continuous_sinc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact Real.sinc_of_ne_zero hx

/-- Specialization of `exp03_eq_sinc` at the null boundary `a₊ = 0` using `Real.sinc 0 = 1`. -/
theorem exp03_eq_of_aPlus_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hp : aPlus03 A = 0) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 0 3 A) •
        ((Real.exp (trivecCoeff h03 A) • (1 + psI h03)) * (1 + vecBivecPart h03 A) +
          (Real.exp (-trivecCoeff h03 A) • (1 - psI h03)) *
            (Real.cos (aMinus03 A) • 1 + Real.sinc (aMinus03 A) • vecBivecPart h03 A)) := by
  rw [exp03_eq_sinc h03 A, hp, Real.cos_zero, Real.sinc_zero, one_smul, one_smul]

/-- Specialization of `exp03_eq_sinc` at the null boundary `a₋ = 0` using `Real.sinc 0 = 1`. -/
theorem exp03_eq_of_aMinus_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hm : aMinus03 A = 0) :
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff 0 3 A) •
        ((Real.exp (trivecCoeff h03 A) • (1 + psI h03)) *
            (Real.cos (aPlus03 A) • 1 + Real.sinc (aPlus03 A) • vecBivecPart h03 A) +
          (Real.exp (-trivecCoeff h03 A) • (1 - psI h03)) * (1 + vecBivecPart h03 A)) := by
  rw [exp03_eq_sinc h03 A, hm, Real.cos_zero, Real.sinc_zero, one_smul, one_smul]

end Cl03ExpFree

section Cl03MagnitudesAndMoivre

/-- `ba * star ba = a₁² + a₂² + a₃²` in `Cl(0, 3)`. -/
theorem vecPart_mul_star_03 (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    vecPart h03 A * star (vecPart h03 A) =
      algebraMap ℝ _ (vecCoeff h03 0 A ^ 2 + vecCoeff h03 1 A ^ 2 + vecCoeff h03 2 A ^ 2) := by
  rw [star_vecPart, mul_neg, vecPart_mul_self, ← map_neg]
  simp only [realCliffordWeight_03]
  congr 1
  ring

/-- `𝒜 * star 𝒜 = a₁₂² + a₁₃² + a₂₃²` in `Cl(0, 3)`. -/
theorem bivecPart_mul_star_03 (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    bivecPart h03 A * star (bivecPart h03 A) =
      algebraMap ℝ _
        (bivecCoord₁₂ h03 A ^ 2 + bivecCoord₁₃ h03 A ^ 2 + bivecCoord₂₃ h03 A ^ 2) := by
  rw [star_bivecPart, mul_neg, bivecPart_mul_self, ← map_neg]
  simp only [realCliffordWeight_03]
  congr 1
  ring

/-- Euclidean magnitude `|x| = √((x * star x)₀)` in `Cl(0, 3)`. -/
noncomputable def mag03 (x : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  Real.sqrt (scalarCoeff 0 3 (x * star x))

theorem mag03_def (x : CliffordAlgebra (realCliffordForm 0 3)) :
    mag03 x = Real.sqrt (scalarCoeff 0 3 (x * star x)) := (rfl)

theorem mag03_nonneg (x : CliffordAlgebra (realCliffordForm 0 3)) : 0 ≤ mag03 x :=
  Real.sqrt_nonneg _

theorem mag03_vec (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    mag03 (vecPart h03 A) =
      Real.sqrt (vecCoeff h03 0 A ^ 2 + vecCoeff h03 1 A ^ 2 + vecCoeff h03 2 A ^ 2) := by
  rw [mag03_def, vecPart_mul_star_03 h03 A, scalarCoeff_algebraMap]

theorem mag03_bivec (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    mag03 (bivecPart h03 A) =
      Real.sqrt (bivecCoord₁₂ h03 A ^ 2 + bivecCoord₁₃ h03 A ^ 2 + bivecCoord₂₃ h03 A ^ 2) := by
  rw [mag03_def, bivecPart_mul_star_03 h03 A, scalarCoeff_algebraMap]

@[simp]
theorem mag03_vec_sq (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    mag03 (vecPart h03 A) ^ 2 =
      vecCoeff h03 0 A ^ 2 + vecCoeff h03 1 A ^ 2 + vecCoeff h03 2 A ^ 2 := by
  rw [mag03_vec h03 A]
  exact Real.sq_sqrt (by positivity)

@[simp]
theorem mag03_bivec_sq (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    mag03 (bivecPart h03 A) ^ 2 =
      bivecCoord₁₂ h03 A ^ 2 + bivecCoord₁₃ h03 A ^ 2 + bivecCoord₂₃ h03 A ^ 2 := by
  rw [mag03_bivec h03 A]
  exact Real.sq_sqrt (by positivity)

/-- Every vector in `Cl(0, 3)` satisfies `ba² = -|ba|² ≤ 0`. -/
theorem vecPart_mul_self_03 (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    vecPart h03 A * vecPart h03 A = algebraMap ℝ _ (-(mag03 (vecPart h03 A) ^ 2)) := by
  rw [vecPart_mul_self, mag03_vec_sq h03 A]
  simp only [realCliffordWeight_03]
  congr 1
  ring

/-- Every bivector in `Cl(0, 3)` satisfies `𝒜² = -|𝒜|² ≤ 0`. -/
theorem bivecPart_mul_self_03 (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    bivecPart h03 A * bivecPart h03 A = algebraMap ℝ _ (-(mag03 (bivecPart h03 A) ^ 2)) := by
  rw [bivecPart_mul_self, mag03_bivec_sq h03 A]
  simp only [realCliffordWeight_03]
  congr 1
  ring

private theorem bivec_coords_zero_of_bivecPart_eq_zero (h03 : (0 + 3 : ℕ) = 3)
    {A : CliffordAlgebra (realCliffordForm 0 3)} (hbiv : bivecPart h03 A = 0) :
    bivecCoord₁₂ h03 A = 0 ∧ bivecCoord₁₃ h03 A = 0 ∧ bivecCoord₂₃ h03 A = 0 := by
  have h12 := congrArg (bivecCoord₁₂ h03) hbiv
  have h13 := congrArg (bivecCoord₁₃ h03) hbiv
  have h23 := congrArg (bivecCoord₂₃ h03) hbiv
  rw [bivecPart_def] at h12 h13 h23
  simp only [map_add, map_smul, map_zero, smul_eq_mul, bivecCoord₁₂_e₁₂, bivecCoord₁₂_e₁₃,
    bivecCoord₁₂_e₂₃, bivecCoord₁₃_e₁₂, bivecCoord₁₃_e₁₃, bivecCoord₁₃_e₂₃,
    bivecCoord₂₃_e₁₂, bivecCoord₂₃_e₁₃, bivecCoord₂₃_e₂₃, mul_one, mul_zero, add_zero,
    zero_add] at h12 h13 h23
  exact ⟨h12, h13, h23⟩

private theorem vec_coords_zero_of_vecPart_eq_zero (h03 : (0 + 3 : ℕ) = 3)
    {A : CliffordAlgebra (realCliffordForm 0 3)} (hvec : vecPart h03 A = 0) :
    vecCoeff h03 0 A = 0 ∧ vecCoeff h03 1 A = 0 ∧ vecCoeff h03 2 A = 0 := by
  have h0 := congrArg (vecCoeff h03 0) hvec
  have h1 := congrArg (vecCoeff h03 1) hvec
  have h2 := congrArg (vecCoeff h03 2) hvec
  rw [vecPart_def] at h0 h1 h2
  simp only [map_add, map_smul, map_zero, smul_eq_mul, vecCoeff_e₁, vecCoeff_e₂, vecCoeff_e₃,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

theorem aPlus03_eq_mag_of_bivec_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hbiv : bivecPart h03 A = 0) :
    aPlus03 A = mag03 (vecPart h03 A) := by
  obtain ⟨h12, h13, h23⟩ := bivec_coords_zero_of_bivecPart_eq_zero h03 hbiv
  rw [aPlus03_eq_coord h03 A, mag03_vec h03 A, h12, h13, h23]
  congr 1
  ring

theorem aMinus03_eq_mag_of_bivec_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hbiv : bivecPart h03 A = 0) :
    aMinus03 A = mag03 (vecPart h03 A) := by
  obtain ⟨h12, h13, h23⟩ := bivec_coords_zero_of_bivecPart_eq_zero h03 hbiv
  rw [aMinus03_eq_coord h03 A, mag03_vec h03 A, h12, h13, h23]
  congr 1
  ring

theorem aPlus03_eq_mag_of_vec_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hvec : vecPart h03 A = 0) :
    aPlus03 A = mag03 (bivecPart h03 A) := by
  obtain ⟨h0, h1, h2⟩ := vec_coords_zero_of_vecPart_eq_zero h03 hvec
  rw [aPlus03_eq_coord h03 A, mag03_bivec h03 A, h0, h1, h2]
  congr 1
  ring

theorem aMinus03_eq_mag_of_vec_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hvec : vecPart h03 A = 0) :
    aMinus03 A = mag03 (bivecPart h03 A) := by
  obtain ⟨h0, h1, h2⟩ := vec_coords_zero_of_vecPart_eq_zero h03 hvec
  rw [aMinus03_eq_coord h03 A, mag03_bivec h03 A, h0, h1, h2]
  congr 1
  ring

theorem aPlus03_eq_aMinus03_of_bivec_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hbiv : bivecPart h03 A = 0) :
    aPlus03 A = aMinus03 A := by
  rw [aPlus03_eq_mag_of_bivec_zero h03 A hbiv, aMinus03_eq_mag_of_bivec_zero h03 A hbiv]

theorem aPlus03_eq_aMinus03_of_vec_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hvec : vecPart h03 A = 0) :
    aPlus03 A = aMinus03 A := by
  rw [aPlus03_eq_mag_of_vec_zero h03 A hvec, aMinus03_eq_mag_of_vec_zero h03 A hvec]

private theorem two_smul_eq_half_add_idem (h03 : (0 + 3 : ℕ) = 3)
    (Y : CliffordAlgebra (realCliffordForm 0 3)) :
    (1 / 2 : ℝ) • ((1 + psI h03) * Y + (1 - psI h03) * Y) = Y := by
  rw [← add_mul,
    show (1 + psI h03) + (1 - psI h03) = (2 : ℝ) • (1 : _) by rw [two_smul]; abel,
    smul_mul_assoc, one_mul, smul_smul]
  norm_num

/-- De Moivre exponential formula for a pure vector in `Cl(0, 3)` (`MoivreA`) via `Real.sinc`. -/
theorem exp03_vec_eq (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3))
    (ha0 : scalarCoeff 0 3 A = 0) (ha123 : trivecCoeff h03 A = 0)
    (hbiv : bivecPart h03 A = 0) :
    NormedSpace.exp A =
      Real.cos (mag03 (vecPart h03 A)) • 1 +
        Real.sinc (mag03 (vecPart h03 A)) • vecPart h03 A := by
  rw [exp03_eq_sinc h03 A, ha0, ha123, Real.exp_zero, neg_zero, Real.exp_zero, one_smul,
    one_smul, one_smul, aPlus03_eq_mag_of_bivec_zero h03 A hbiv,
    aMinus03_eq_mag_of_bivec_zero h03 A hbiv, vecBivecPart_def, hbiv, add_zero,
    two_smul_eq_half_add_idem]

/-- De Moivre exponential formula for a nonzero pure vector in `Cl(0, 3)` (`MoivreA`). -/
theorem exp03_vec_eq_of_ne_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3))
    (ha0 : scalarCoeff 0 3 A = 0) (ha123 : trivecCoeff h03 A = 0)
    (hbiv : bivecPart h03 A = 0) (hne : vecPart h03 A ≠ 0) :
    NormedSpace.exp A =
      Real.cos (mag03 (vecPart h03 A)) • 1 +
        Real.sin (mag03 (vecPart h03 A)) • ((mag03 (vecPart h03 A))⁻¹ • vecPart h03 A) := by
  have hmag_ne : mag03 (vecPart h03 A) ≠ 0 := by
    intro h0
    have hsq := mag03_vec_sq h03 A
    rw [h0, zero_pow two_ne_zero] at hsq
    have hc0 : vecCoeff h03 0 A ^ 2 = 0 := by
      nlinarith [sq_nonneg (vecCoeff h03 1 A), sq_nonneg (vecCoeff h03 2 A)]
    have hc1 : vecCoeff h03 1 A ^ 2 = 0 := by
      nlinarith [sq_nonneg (vecCoeff h03 0 A), sq_nonneg (vecCoeff h03 2 A)]
    have hc2 : vecCoeff h03 2 A ^ 2 = 0 := by
      nlinarith [sq_nonneg (vecCoeff h03 0 A), sq_nonneg (vecCoeff h03 1 A)]
    rw [sq_eq_zero_iff] at hc0 hc1 hc2
    apply hne
    rw [vecPart_def, hc0, hc1, hc2]
    simp
  rw [exp03_vec_eq h03 A ha0 ha123 hbiv, Real.sinc_of_ne_zero hmag_ne, smul_smul, div_eq_mul_inv]

/-- De Moivre exponential formula for a pure bivector in `Cl(0, 3)` (`MoivreA`)
via `Real.sinc`. -/
theorem exp03_bivec_eq (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3))
    (ha0 : scalarCoeff 0 3 A = 0) (ha123 : trivecCoeff h03 A = 0)
    (hvec : vecPart h03 A = 0) :
    NormedSpace.exp A =
      Real.cos (mag03 (bivecPart h03 A)) • 1 +
        Real.sinc (mag03 (bivecPart h03 A)) • bivecPart h03 A := by
  rw [exp03_eq_sinc h03 A, ha0, ha123, Real.exp_zero, neg_zero, Real.exp_zero, one_smul,
    one_smul, one_smul, aPlus03_eq_mag_of_vec_zero h03 A hvec,
    aMinus03_eq_mag_of_vec_zero h03 A hvec, vecBivecPart_def, hvec, zero_add (bivecPart h03 A),
    two_smul_eq_half_add_idem]

/-- De Moivre exponential formula for a nonzero pure bivector in `Cl(0, 3)` (`MoivreA`). -/
theorem exp03_bivec_eq_of_ne_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3))
    (ha0 : scalarCoeff 0 3 A = 0) (ha123 : trivecCoeff h03 A = 0)
    (hvec : vecPart h03 A = 0) (hne : bivecPart h03 A ≠ 0) :
    NormedSpace.exp A =
      Real.cos (mag03 (bivecPart h03 A)) • 1 +
        Real.sin (mag03 (bivecPart h03 A)) •
          ((mag03 (bivecPart h03 A))⁻¹ • bivecPart h03 A) := by
  have hmag_ne : mag03 (bivecPart h03 A) ≠ 0 := by
    intro h0
    have hsq := mag03_bivec_sq h03 A
    rw [h0, zero_pow two_ne_zero] at hsq
    have hc12 : bivecCoord₁₂ h03 A ^ 2 = 0 := by
      nlinarith [sq_nonneg (bivecCoord₁₃ h03 A), sq_nonneg (bivecCoord₂₃ h03 A)]
    have hc13 : bivecCoord₁₃ h03 A ^ 2 = 0 := by
      nlinarith [sq_nonneg (bivecCoord₁₂ h03 A), sq_nonneg (bivecCoord₂₃ h03 A)]
    have hc23 : bivecCoord₂₃ h03 A ^ 2 = 0 := by
      nlinarith [sq_nonneg (bivecCoord₁₂ h03 A), sq_nonneg (bivecCoord₁₃ h03 A)]
    rw [sq_eq_zero_iff] at hc12 hc13 hc23
    apply hne
    rw [bivecPart_def, hc12, hc13, hc23]
    simp
  rw [exp03_bivec_eq h03 A ha0 ha123 hvec, Real.sinc_of_ne_zero hmag_ne, smul_smul,
    div_eq_mul_inv]

/-- Hyperbolic de Moivre formula for a scalar + pseudoscalar multivector in `Cl(0, 3)`
(`MoivreB`). -/
theorem exp03_scalar_psI (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3))
    (hvec : vecPart h03 A = 0) (hbiv : bivecPart h03 A = 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff 0 3 A) •
        (Real.cosh (trivecCoeff h03 A) • 1 + Real.sinh (trivecCoeff h03 A) • psI h03) := by
  rw [exp_decompose h03 A, vecBivecPart_def, hvec, hbiv, add_zero, NormedSpace.exp_zero, mul_one,
    exp_split_psI_cosh_sinh h03 (psI_mul_self_03 h03)]

end Cl03MagnitudesAndMoivre

section Cl03Example1

/-- Multivector from Example 1 (`exp3Brno.tex:460–461`):
`-8 - 6 e₂ - 9 e₃ + 5 e₁₂ - 5 e₁₃ + 6 e₂₃ - 4 e₁₂₃`. -/
noncomputable def ex1MV : CliffordAlgebra (realCliffordForm 0 3) :=
  (-8 : ℝ) • 1 - (6 : ℝ) • e₂ (rfl : (0 + 3 : ℕ) = 3) -
    (9 : ℝ) • e₃ (rfl : (0 + 3 : ℕ) = 3) + (5 : ℝ) • e₁₂ (rfl : (0 + 3 : ℕ) = 3) -
    (5 : ℝ) • e₁₃ (rfl : (0 + 3 : ℕ) = 3) + (6 : ℝ) • e₂₃ (rfl : (0 + 3 : ℕ) = 3) -
    (4 : ℝ) • psI (rfl : (0 + 3 : ℕ) = 3)

theorem ex1MV_def (h03 : (0 + 3 : ℕ) = 3 := rfl) :
    ex1MV = (-8 : ℝ) • 1 - (6 : ℝ) • e₂ h03 - (9 : ℝ) • e₃ h03 + (5 : ℝ) • e₁₂ h03 -
      (5 : ℝ) • e₁₃ h03 + (6 : ℝ) • e₂₃ h03 - (4 : ℝ) • psI h03 := (rfl)

private theorem ex1MV_coeffs (h03 : (0 + 3 : ℕ) = 3 := rfl) :
    scalarCoeff 0 3 ex1MV = -8 ∧ trivecCoeff h03 ex1MV = -4 ∧
      vecCoeff h03 0 ex1MV = 0 ∧ vecCoeff h03 1 ex1MV = -6 ∧ vecCoeff h03 2 ex1MV = -9 ∧
      bivecCoord₁₂ h03 ex1MV = 5 ∧ bivecCoord₁₃ h03 ex1MV = -5 ∧ bivecCoord₂₃ h03 ex1MV = 6 := by
  rw [ex1MV_def h03]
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

theorem aMinus03_ex1MV : aMinus03 ex1MV = Real.sqrt 53 := by
  obtain ⟨_, _, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex1MV_coeffs (rfl : (0 + 3 : ℕ) = 3)
  rw [aMinus03_eq_coord (rfl : (0 + 3 : ℕ) = 3) ex1MV, hv0, hv1, hv2, hb12, hb13, hb23]
  norm_num

theorem aPlus03_ex1MV : aPlus03 ex1MV = Real.sqrt 353 := by
  obtain ⟨_, _, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex1MV_coeffs (rfl : (0 + 3 : ℕ) = 3)
  rw [aPlus03_eq_coord (rfl : (0 + 3 : ℕ) = 3) ex1MV, hv0, hv1, hv2, hb12, hb13, hb23]
  norm_num

/-- Exact evaluation of `exp(ex1MV)` matching Example 1 (`exp3Brno.tex:464–472`). -/
theorem exp03_ex1MV (h03 : (0 + 3 : ℕ) = 3 := rfl) :
    NormedSpace.exp ex1MV =
      (1 / 2 : ℝ) • Real.exp (-8 : ℝ) •
        ((Real.exp (4 : ℝ) • (1 - psI h03)) *
            (Real.cos (Real.sqrt 53) • 1 +
              (Real.sin (Real.sqrt 53) / Real.sqrt 53) •
                (-(6 : ℝ) • e₂ h03 - (9 : ℝ) • e₃ h03 + (5 : ℝ) • e₁₂ h03 -
                  (5 : ℝ) • e₁₃ h03 + (6 : ℝ) • e₂₃ h03)) +
          (Real.exp (-4 : ℝ) • (1 + psI h03)) *
            (Real.cos (Real.sqrt 353) • 1 +
              (Real.sin (Real.sqrt 353) / Real.sqrt 353) •
                (-(6 : ℝ) • e₂ h03 - (9 : ℝ) • e₃ h03 + (5 : ℝ) • e₁₂ h03 -
                  (5 : ℝ) • e₁₃ h03 + (6 : ℝ) • e₂₃ h03))) := by
  obtain ⟨ha0, ha123, hv0, hv1, hv2, hb12, hb13, hb23⟩ := ex1MV_coeffs h03
  have hvb : vecBivecPart h03 ex1MV =
      -(6 : ℝ) • e₂ h03 - (9 : ℝ) • e₃ h03 + (5 : ℝ) • e₁₂ h03 -
        (5 : ℝ) • e₁₃ h03 + (6 : ℝ) • e₂₃ h03 := by
    rw [vecBivecPart_def, vecPart_def, bivecPart_def, hv0, hv1, hv2, hb12, hb13, hb23]
    module
  have hp : aPlus03 ex1MV ≠ 0 := by rw [aPlus03_ex1MV]; positivity
  have hm : aMinus03 ex1MV ≠ 0 := by rw [aMinus03_ex1MV]; positivity
  rw [exp03_eq_of_ne_zero h03 ex1MV hp hm, ha0, ha123, aPlus03_ex1MV, aMinus03_ex1MV, hvb,
    show -(-4 : ℝ) = (4 : ℝ) by norm_num,
    add_comm (Real.exp (-4 : ℝ) • (1 + psI h03) * _)]

end Cl03Example1

section Cl03Entanglement

/-- When `ba ∧ 𝒜 = 0`, the two mixing scalars coincide: `a₊ = a₋`. -/
theorem aPlus03_eq_aMinus03_of_trivecWedge_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hw : trivecWedgeCoeff h03 A = 0) :
    aPlus03 A = aMinus03 A := by
  rw [aPlus03_def, aMinus03_def, aPlusSq03_def h03 A, aMinusSq03_def h03 A, hw, mul_zero,
    sub_zero, add_zero]

/-- Magnitude of `ba + 𝒜` in `Cl(0, 3)`: `|ba + 𝒜| = √(|ba|² + |𝒜|²)`. -/
theorem mag03_vecBivecPart (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    mag03 (vecBivecPart h03 A) =
      Real.sqrt (mag03 (vecPart h03 A) ^ 2 + mag03 (bivecPart h03 A) ^ 2) := by
  rw [mag03_def, vecBivecPart_def, star_add, star_vecPart, star_bivecPart, ← neg_add, mul_neg,
    show (vecPart h03 A + bivecPart h03 A) * (vecPart h03 A + bivecPart h03 A) =
      vecBivecPart h03 A * vecBivecPart h03 A by rw [vecBivecPart_def],
    vecBivecPart_sq_eq, neg_add, ← map_neg, map_add, scalarCoeff_algebraMap, map_neg,
    map_smul, scalarCoeff_psI, smul_zero, neg_zero, add_zero, dotScalar_vecPart,
    dotScalar_bivecPart, mag03_vec_sq h03 A, mag03_bivec_sq h03 A]
  simp only [realCliffordWeight_03]
  congr 1
  ring

/-- When `ba ∧ 𝒜 = 0`, `(ba + 𝒜) * star (ba + 𝒜) = |ba|² + |𝒜|²`. -/
theorem vecBivecPart_mul_star_of_trivecWedge_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hw : trivecWedgeCoeff h03 A = 0) :
    vecBivecPart h03 A * star (vecBivecPart h03 A) =
      algebraMap ℝ _ (mag03 (vecPart h03 A) ^ 2 + mag03 (bivecPart h03 A) ^ 2) := by
  rw [vecBivecPart_def, star_add, star_vecPart, star_bivecPart, ← neg_add, mul_neg,
    show (vecPart h03 A + bivecPart h03 A) * (vecPart h03 A + bivecPart h03 A) =
      vecBivecPart h03 A * vecBivecPart h03 A by rw [vecBivecPart_def],
    vecBivecPart_sq_eq, hw, mul_zero, zero_smul, add_zero, ← map_neg, dotScalar_vecPart,
    dotScalar_bivecPart, mag03_vec_sq h03 A, mag03_bivec_sq h03 A]
  simp only [realCliffordWeight_03]
  congr 1
  ring

theorem aMinus03_eq_mag_of_trivecWedge_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hw : trivecWedgeCoeff h03 A = 0) :
    aMinus03 A = mag03 (vecBivecPart h03 A) := by
  rw [aMinus03_def, aMinusSq03_def h03 A, hw, mul_zero, add_zero, dotScalar_vecPart,
    dotScalar_bivecPart, mag03_vecBivecPart h03 A, mag03_vec_sq h03 A, mag03_bivec_sq h03 A]
  simp only [realCliffordWeight_03]
  congr 1
  ring

/-- Disentangled exponential formula (`entangleA`, `exp3Brno.tex:500–516`) when `ba ∧ 𝒜 = 0`,
valid unconditionally via `Real.sinc`. -/
theorem exp03_entangleA (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hw : trivecWedgeCoeff h03 A = 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff 0 3 A) •
        ((Real.cosh (trivecCoeff h03 A) • 1 + Real.sinh (trivecCoeff h03 A) • psI h03) *
          (Real.cos (mag03 (vecBivecPart h03 A)) • 1 +
            Real.sinc (mag03 (vecBivecPart h03 A)) • vecBivecPart h03 A)) := by
  have hm : aMinus03 A = mag03 (vecBivecPart h03 A) :=
    aMinus03_eq_mag_of_trivecWedge_zero h03 A hw
  have hp : aPlus03 A = mag03 (vecBivecPart h03 A) := by
    rw [aPlus03_eq_aMinus03_of_trivecWedge_zero h03 A hw, hm]
  set Y := Real.cos (mag03 (vecBivecPart h03 A)) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
    Real.sinc (mag03 (vecBivecPart h03 A)) • vecBivecPart h03 A
  rw [exp03_eq_sinc h03 A, hp, hm]
  change (1 / 2 : ℝ) • Real.exp (scalarCoeff 0 3 A) •
      ((Real.exp (trivecCoeff h03 A) • (1 + psI h03)) * Y +
        (Real.exp (-trivecCoeff h03 A) • (1 - psI h03)) * Y) = _
  rw [← add_mul, smul_comm (1 / 2 : ℝ) (Real.exp (scalarCoeff 0 3 A)), ← smul_mul_assoc,
    ← exp_split_psI h03 (psI_mul_self_03 h03), exp_split_psI_cosh_sinh h03 (psI_mul_self_03 h03)]

/-- Disentangled exponential formula (`entangleA`) when `a_m = |ba + 𝒜| ≠ 0`. -/
theorem exp03_entangleA_of_ne_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hw : trivecWedgeCoeff h03 A = 0)
    (ham : mag03 (vecBivecPart h03 A) ≠ 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff 0 3 A) •
        ((Real.cosh (trivecCoeff h03 A) • 1 + Real.sinh (trivecCoeff h03 A) • psI h03) *
          (Real.cos (mag03 (vecBivecPart h03 A)) • 1 +
            (Real.sin (mag03 (vecBivecPart h03 A)) / mag03 (vecBivecPart h03 A)) •
              vecBivecPart h03 A)) := by
  rw [exp03_entangleA h03 A hw, Real.sinc_of_ne_zero ham]

private theorem commute_e₃_e₁₂ (h03 : (0 + 3 : ℕ) = 3) :
    Commute (e₃ h03) (e₁₂ h03) := by
  have h13 := basisVec_mul_comm_neg h03 (by decide : (2 : Fin 3) ≠ 0)
  have h23 := basisVec_mul_comm_neg h03 (by decide : (2 : Fin 3) ≠ 1)
  rw [Commute, SemiconjBy, e₁₂_def, e₁_def, e₂_def, e₃_def]
  calc basisVec h03 2 * (basisVec h03 0 * basisVec h03 1)
      = (basisVec h03 2 * basisVec h03 0) * basisVec h03 1 := by noncomm_ring
    _ = (-(basisVec h03 0 * basisVec h03 2)) * basisVec h03 1 := by rw [h13]
    _ = -(basisVec h03 0 * (basisVec h03 2 * basisVec h03 1)) := by noncomm_ring
    _ = -(basisVec h03 0 * (-(basisVec h03 1 * basisVec h03 2))) := by rw [h23]
    _ = basisVec h03 0 * basisVec h03 1 * basisVec h03 2 := by noncomm_ring

private theorem e₃_mul_e₁₂ (h03 : (0 + 3 : ℕ) = 3) : e₃ h03 * e₁₂ h03 = psI h03 := by
  rw [(commute_e₃_e₁₂ h03).eq, e₁₂_def, psI_def]

private theorem exp03_smul_e₃ (h03 : (0 + 3 : ℕ) = 3) (a : ℝ) :
    NormedSpace.exp (a • e₃ h03) = Real.cos a • 1 + Real.sin a • e₃ h03 := by
  set A : CliffordAlgebra (realCliffordForm 0 3) := a • e₃ h03
  have ha0 : scalarCoeff 0 3 A = 0 := by
    simp only [A, map_smul, scalarCoeff_e₃, smul_zero]
  have ha123 : trivecCoeff h03 A = 0 := by
    simp only [A, map_smul, trivecCoeff_e₃, smul_zero]
  have hv0 : vecCoeff h03 0 A = 0 := by
    simp only [A, map_smul, vecCoeff_e₃, Fin.reduceEq, ↓reduceIte, smul_zero]
  have hv1 : vecCoeff h03 1 A = 0 := by
    simp only [A, map_smul, vecCoeff_e₃, Fin.reduceEq, ↓reduceIte, smul_zero]
  have hv2 : vecCoeff h03 2 A = a := by
    simp only [A, map_smul, vecCoeff_e₃, ↓reduceIte, smul_eq_mul, mul_one]
  have hbiv : bivecPart h03 A = 0 := by
    rw [bivecPart_def]
    simp only [A, map_smul, bivecCoord₁₂_e₃, bivecCoord₁₃_e₃, bivecCoord₂₃_e₃, smul_zero,
      zero_smul, add_zero]
  have hvec : vecPart h03 A = a • e₃ h03 := by
    rw [vecPart_def, hv0, hv1, hv2]
    simp only [zero_smul, zero_add]
  have hmag : mag03 (vecPart h03 A) = |a| := by
    rw [mag03_vec h03 A, hv0, hv1, hv2]
    simpa using Real.sqrt_sq_eq_abs a
  have hsinc : Real.sinc |a| * a = Real.sin a := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [Real.sinc_of_ne_zero (abs_ne_zero.mpr ha)]
      rcases le_or_gt 0 a with h | h
      · rw [abs_of_nonneg h, div_mul_cancel₀ _ ha]
      · rw [abs_of_neg h, Real.sin_neg, neg_div_neg_eq, div_mul_cancel₀ _ ha]
  have h := exp03_vec_eq h03 A ha0 ha123 hbiv
  rw [hmag, hvec, Real.cos_abs, smul_smul, hsinc] at h
  exact h

private theorem exp03_smul_e₁₂ (h03 : (0 + 3 : ℕ) = 3) (a : ℝ) :
    NormedSpace.exp (a • e₁₂ h03) = Real.cos a • 1 + Real.sin a • e₁₂ h03 := by
  set A : CliffordAlgebra (realCliffordForm 0 3) := a • e₁₂ h03
  have ha0 : scalarCoeff 0 3 A = 0 := by
    simp only [A, map_smul, scalarCoeff_e₁₂, smul_zero]
  have ha123 : trivecCoeff h03 A = 0 := by
    simp only [A, map_smul, trivecCoeff_e₁₂, smul_zero]
  have hb12 : bivecCoord₁₂ h03 A = a := by
    simp only [A, map_smul, bivecCoord₁₂_e₁₂, smul_eq_mul, mul_one]
  have hb13 : bivecCoord₁₃ h03 A = 0 := by
    simp only [A, map_smul, bivecCoord₁₃_e₁₂, smul_zero]
  have hb23 : bivecCoord₂₃ h03 A = 0 := by
    simp only [A, map_smul, bivecCoord₂₃_e₁₂, smul_zero]
  have hvec : vecPart h03 A = 0 := by
    rw [vecPart_def]
    simp only [A, map_smul, vecCoeff_e₁₂, smul_zero, zero_smul, add_zero]
  have hbiv : bivecPart h03 A = a • e₁₂ h03 := by
    rw [bivecPart_def, hb12, hb13, hb23]
    simp only [zero_smul, add_zero]
  have hmag : mag03 (bivecPart h03 A) = |a| := by
    rw [mag03_bivec h03 A, hb12, hb13, hb23]
    simpa using Real.sqrt_sq_eq_abs a
  have hsinc : Real.sinc |a| * a = Real.sin a := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [Real.sinc_of_ne_zero (abs_ne_zero.mpr ha)]
      rcases le_or_gt 0 a with h | h
      · rw [abs_of_nonneg h, div_mul_cancel₀ _ ha]
      · rw [abs_of_neg h, Real.sin_neg, neg_div_neg_eq, div_mul_cancel₀ _ ha]
  have h := exp03_bivec_eq h03 A ha0 ha123 hvec
  rw [hmag, hbiv, Real.cos_abs, smul_smul, hsinc] at h
  exact h

/-- Exact sharp closed form for `exp(a₃ e₃ + a₁₂ e₁₂)` in `Cl(0, 3)` for all `a₃, a₁₂ : ℝ`,
repairing Eq. `entangleB`. -/
theorem exp03_entangleB_sharp (h03 : (0 + 3 : ℕ) = 3 := rfl) (a₃ a₁₂ : ℝ) :
    NormedSpace.exp (a₃ • e₃ h03 + a₁₂ • e₁₂ h03) =
      (Real.cos a₃ * Real.cos a₁₂) • 1 +
        (Real.sin a₃ * Real.cos a₁₂) • e₃ h03 +
        (Real.cos a₃ * Real.sin a₁₂) • e₁₂ h03 +
        (Real.sin a₃ * Real.sin a₁₂) • psI h03 := by
  let +nondep : NormedAlgebra ℚ (CliffordAlgebra (realCliffordForm 0 3)) :=
    .restrictScalars ℚ ℝ _
  have hc : Commute (a₃ • e₃ h03) (a₁₂ • e₁₂ h03) :=
    (commute_e₃_e₁₂ h03).smul_left a₃ |>.smul_right a₁₂
  rw [NormedSpace.exp_add_of_commute hc, exp03_smul_e₃ h03 a₃, exp03_smul_e₁₂ h03 a₁₂]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    e₃_mul_e₁₂ h03]
  simp only [smul_add, smul_smul]
  rw [mul_comm (Real.cos a₁₂) (Real.cos a₃), mul_comm (Real.cos a₁₂) (Real.sin a₃),
    mul_comm (Real.sin a₁₂) (Real.cos a₃), mul_comm (Real.sin a₁₂) (Real.sin a₃)]
  abel

/-- Direct specialization of `exp03free` to `a₃ e₃ + a₁₂ e₁₂`, showing `a₊ = |a₁₂ - a₃|` and
`a₋ = |a₁₂ + a₃|`. -/
theorem exp03_entangleB_split (h03 : (0 + 3 : ℕ) = 3 := rfl) (a₃ a₁₂ : ℝ) :
    NormedSpace.exp (a₃ • e₃ h03 + a₁₂ • e₁₂ h03) =
      (1 / 2 : ℝ) •
        ((1 + psI h03) * (Real.cos (a₁₂ - a₃) • 1 +
            Real.sinc (a₁₂ - a₃) • (a₃ • e₃ h03 + a₁₂ • e₁₂ h03)) +
          (1 - psI h03) * (Real.cos (a₁₂ + a₃) • 1 +
            Real.sinc (a₁₂ + a₃) • (a₃ • e₃ h03 + a₁₂ • e₁₂ h03))) := by
  set A : CliffordAlgebra (realCliffordForm 0 3) := a₃ • e₃ h03 + a₁₂ • e₁₂ h03
  have ha0 : scalarCoeff 0 3 A = 0 := by
    simp only [A, map_add, map_smul, scalarCoeff_e₃, scalarCoeff_e₁₂, smul_zero, add_zero]
  have ha123 : trivecCoeff h03 A = 0 := by
    simp only [A, map_add, map_smul, trivecCoeff_e₃, trivecCoeff_e₁₂, smul_zero, add_zero]
  have hvb : vecBivecPart h03 A = A := by
    rw [vecBivecPart_def, vecPart_def, bivecPart_def]
    simp only [A, map_add, map_smul, smul_eq_mul, vecCoeff_e₃, vecCoeff_e₁₂, bivecCoord₁₂_e₃,
      bivecCoord₁₂_e₁₂, bivecCoord₁₃_e₃, bivecCoord₁₃_e₁₂, bivecCoord₂₃_e₃, bivecCoord₂₃_e₁₂,
      Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add, zero_smul]
  have hp2 : aPlusSq03 A = (a₁₂ - a₃) ^ 2 := by
    rw [aPlusSq03_eq_coord h03 A]
    simp only [A, map_add, map_smul, smul_eq_mul, vecCoeff_e₃, vecCoeff_e₁₂, bivecCoord₁₂_e₃,
      bivecCoord₁₂_e₁₂, bivecCoord₁₃_e₃, bivecCoord₁₃_e₁₂, bivecCoord₂₃_e₃, bivecCoord₂₃_e₁₂,
      Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    ring
  have hm2 : aMinusSq03 A = (a₁₂ + a₃) ^ 2 := by
    rw [aMinusSq03_eq_coord h03 A]
    simp only [A, map_add, map_smul, smul_eq_mul, vecCoeff_e₃, vecCoeff_e₁₂, bivecCoord₁₂_e₃,
      bivecCoord₁₂_e₁₂, bivecCoord₁₃_e₃, bivecCoord₁₃_e₁₂, bivecCoord₂₃_e₃, bivecCoord₂₃_e₁₂,
      Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    ring
  have h := exp_split_eq h03 (psI_mul_self_03 h03) A
  dsimp only at h
  rw [← aPlusSq03_def h03 A, ← aMinusSq03_def h03 A, hp2, hm2, co_sq, si_sq, co_sq, si_sq,
    ha0, ha123, hvb] at h
  simp only [Real.exp_zero, neg_zero, one_smul] at h
  exact h

/-- Concrete counterexample refuting Eq. `entangleB` (`exp3Brno.tex:526–528`) at
`a₃ = 1, a₁₂ = 2` (so `a₁₂ - a₃ = 1 ≠ 0` and `a₀ = a₁₂₃ = a₁ = a₂ = a₁₃ = a₂₃ = 0`). -/
theorem entangleB_false (h03 : (0 + 3 : ℕ) = 3 := rfl) :
    NormedSpace.exp ((1 : ℝ) • e₃ h03 + (2 : ℝ) • e₁₂ h03) ≠
      -(Real.cos (2 - 1 : ℝ) • 1 +
        (Real.sin (2 - 1 : ℝ) / (2 - 1 : ℝ)) • ((2 : ℝ) • e₁₂ h03 + (1 : ℝ) • e₃ h03)) := by
  intro heq
  have hsc := congrArg (scalarCoeff 0 3) heq
  rw [exp03_entangleB_sharp h03 1 2] at hsc
  simp only [map_neg, map_add, map_smul, smul_eq_mul, scalarCoeff_one, scalarCoeff_e₃,
    scalarCoeff_e₁₂, scalarCoeff_psI, mul_one, mul_zero, add_zero] at hsc
  have hcos1_pos : 0 < Real.cos 1 := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_gt_three]
  have hcos2_gt : -1 < Real.cos 2 := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (by linarith [Real.pi_gt_three])
  have hprod_pos : 0 < Real.cos 1 * (Real.cos 2 + 1) :=
    mul_pos hcos1_pos (by linarith)
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  rw [h21] at hsc
  linarith

/-- Negation of the universally quantified Eq. `entangleB` for nondegenerate `a₃, a₁₂` with
`a₁₂ - a₃ ≠ 0`. -/
theorem entangleB_not_forall (h03 : (0 + 3 : ℕ) = 3 := rfl) :
    ¬ ∀ (a₃ a₁₂ : ℝ), a₃ ≠ 0 → a₁₂ ≠ 0 → a₁₂ - a₃ ≠ 0 →
      NormedSpace.exp (a₃ • e₃ h03 + a₁₂ • e₁₂ h03) =
        -(Real.cos (a₁₂ - a₃) • 1 +
          (Real.sin (a₁₂ - a₃) / (a₁₂ - a₃)) • (a₁₂ • e₁₂ h03 + a₃ • e₃ h03)) := by
  intro hall
  exact entangleB_false h03 (hall 1 2 one_ne_zero two_ne_zero (by norm_num))

end Cl03Entanglement

/-- Both mixing scalars `a₊` and `a₋` vanish in `Cl(0, 3)` if and only if both the vector
and bivector parts vanish (`ba = 0` and `𝒜 = 0`). -/
theorem aPlus03_eq_zero_and_aMinus03_eq_zero_iff (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aPlus03 A = 0 ∧ aMinus03 A = 0 ↔ vecPart h03 A = 0 ∧ bivecPart h03 A = 0 := by
  constructor
  · rintro ⟨hp, hm⟩
    have hp2 : aPlusSq03 A = 0 := by rw [← aPlus03_sq A, hp, zero_pow two_ne_zero]
    have hm2 : aMinusSq03 A = 0 := by rw [← aMinus03_sq A, hm, zero_pow two_ne_zero]
    rw [aPlusSq03_eq_coord h03 A] at hp2
    rw [aMinusSq03_eq_coord h03 A] at hm2
    have hp_z : (vecCoeff h03 2 A - bivecCoord₁₂ h03 A) ^ 2 = 0 ∧
        (vecCoeff h03 1 A + bivecCoord₁₃ h03 A) ^ 2 = 0 ∧
        (vecCoeff h03 0 A - bivecCoord₂₃ h03 A) ^ 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg (vecCoeff h03 2 A - bivecCoord₁₂ h03 A),
          sq_nonneg (vecCoeff h03 1 A + bivecCoord₁₃ h03 A),
          sq_nonneg (vecCoeff h03 0 A - bivecCoord₂₃ h03 A)]
    have hm_z : (vecCoeff h03 2 A + bivecCoord₁₂ h03 A) ^ 2 = 0 ∧
        (vecCoeff h03 1 A - bivecCoord₁₃ h03 A) ^ 2 = 0 ∧
        (vecCoeff h03 0 A + bivecCoord₂₃ h03 A) ^ 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg (vecCoeff h03 2 A + bivecCoord₁₂ h03 A),
          sq_nonneg (vecCoeff h03 1 A - bivecCoord₁₃ h03 A),
          sq_nonneg (vecCoeff h03 0 A + bivecCoord₂₃ h03 A)]
    obtain ⟨hp1, hp2', hp3⟩ := hp_z
    obtain ⟨hm1, hm2', hm3⟩ := hm_z
    rw [sq_eq_zero_iff] at hp1 hp2' hp3 hm1 hm2' hm3
    have hv0 : vecCoeff h03 0 A = 0 := by linarith
    have hv1 : vecCoeff h03 1 A = 0 := by linarith
    have hv2 : vecCoeff h03 2 A = 0 := by linarith
    have hb12 : bivecCoord₁₂ h03 A = 0 := by linarith
    have hb13 : bivecCoord₁₃ h03 A = 0 := by linarith
    have hb23 : bivecCoord₂₃ h03 A = 0 := by linarith
    refine ⟨?_, ?_⟩
    · rw [vecPart_def, hv0, hv1, hv2]
      simp only [zero_smul, add_zero]
    · rw [bivecPart_def, hb12, hb13, hb23]
      simp only [zero_smul, add_zero]
  · rintro ⟨hvec, hbiv⟩
    obtain ⟨hv0, hv1, hv2⟩ := vec_coords_zero_of_vecPart_eq_zero h03 hvec
    obtain ⟨hb12, hb13, hb23⟩ := bivec_coords_zero_of_bivecPart_eq_zero h03 hbiv
    refine ⟨?_, ?_⟩
    · rw [aPlus03_eq_coord h03 A, hv0, hv1, hv2, hb12, hb13, hb23,
        show (0 - 0 : ℝ) ^ 2 + (0 + 0) ^ 2 + (0 - 0) ^ 2 = 0 by norm_num, Real.sqrt_zero]
    · rw [aMinus03_eq_coord h03 A, hv0, hv1, hv2, hb12, hb13, hb23,
        show (0 + 0 : ℝ) ^ 2 + (0 - 0) ^ 2 + (0 + 0) ^ 2 = 0 by norm_num, Real.sqrt_zero]

/-- Specialization of `exp03free` when both mixing parameters vanish (`a₊ = 0` and `a₋ = 0`),
reducing to `exp(a₀) (cosh a₁₂₃ + I sinh a₁₂₃)`. -/
theorem exp03_eq_of_aPlus_zero_of_aMinus_zero (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hp : aPlus03 A = 0) (hm : aMinus03 A = 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff 0 3 A) •
        (Real.cosh (trivecCoeff h03 A) • 1 + Real.sinh (trivecCoeff h03 A) • psI h03) := by
  obtain ⟨hvec, hbiv⟩ := (aPlus03_eq_zero_and_aMinus03_eq_zero_iff h03 A).mp ⟨hp, hm⟩
  exact exp03_scalar_psI h03 A hvec hbiv

/-- Disentangled exponential formula (`entangleA`) written in factored `exp(a₁₂₃ I)` form when
`a_m = |ba + 𝒜| ≠ 0`. -/
theorem exp03_entangleA_exp_psI (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) (hw : trivecWedgeCoeff h03 A = 0)
    (ham : mag03 (vecBivecPart h03 A) ≠ 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff 0 3 A) •
        (NormedSpace.exp (trivecCoeff h03 A • psI h03) *
          (Real.cos (mag03 (vecBivecPart h03 A)) • 1 +
            (Real.sin (mag03 (vecBivecPart h03 A)) / mag03 (vecBivecPart h03 A)) •
              vecBivecPart h03 A)) := by
  rw [exp03_entangleA_of_ne_zero h03 A hw ham,
    exp_split_psI_cosh_sinh h03 (psI_mul_self_03 h03)]

/-- Full exponential of `a₀ + a₃ e₃ + a₁₂ e₁₂ + a₁₂₃ I` in `Cl(0, 3)` for all
`a₀, a₃, a₁₂, a₁₂₃ : ℝ`. -/
theorem exp03_entangleB_full (h03 : (0 + 3 : ℕ) = 3 := rfl) (a₀ a₃ a₁₂ a₁₂₃ : ℝ) :
    NormedSpace.exp (a₀ • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
        a₃ • e₃ h03 + a₁₂ • e₁₂ h03 + a₁₂₃ • psI h03) =
      Real.exp a₀ •
        ((Real.cosh a₁₂₃ • 1 + Real.sinh a₁₂₃ • psI h03) *
          ((Real.cos a₃ * Real.cos a₁₂) • 1 +
            (Real.sin a₃ * Real.cos a₁₂) • e₃ h03 +
            (Real.cos a₃ * Real.sin a₁₂) • e₁₂ h03 +
            (Real.sin a₃ * Real.sin a₁₂) • psI h03)) := by
  set A : CliffordAlgebra (realCliffordForm 0 3) :=
    a₀ • 1 + a₃ • e₃ h03 + a₁₂ • e₁₂ h03 + a₁₂₃ • psI h03
  have ha0 : scalarCoeff 0 3 A = a₀ := by
    simp only [A, map_add, map_smul, smul_eq_mul, scalarCoeff_one, scalarCoeff_e₃,
      scalarCoeff_e₁₂, scalarCoeff_psI, mul_one, mul_zero, add_zero]
  have ha123 : trivecCoeff h03 A = a₁₂₃ := by
    simp only [A, map_add, map_smul, smul_eq_mul, trivecCoeff_one, trivecCoeff_e₃,
      trivecCoeff_e₁₂, trivecCoeff_psI, mul_zero, mul_one, zero_add]
  have hvb : vecBivecPart h03 A = a₃ • e₃ h03 + a₁₂ • e₁₂ h03 := by
    rw [vecBivecPart_def, vecPart_def, bivecPart_def]
    simp only [A, map_add, map_smul, smul_eq_mul, vecCoeff_one, vecCoeff_e₃, vecCoeff_e₁₂,
      vecCoeff_psI, bivecCoord₁₂_one, bivecCoord₁₂_e₃, bivecCoord₁₂_e₁₂, bivecCoord₁₂_psI,
      bivecCoord₁₃_one, bivecCoord₁₃_e₃, bivecCoord₁₃_e₁₂, bivecCoord₁₃_psI,
      bivecCoord₂₃_one, bivecCoord₂₃_e₃, bivecCoord₂₃_e₁₂, bivecCoord₂₃_psI,
      Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero, zero_smul]
  have h := exp_decompose h03 A
  rw [ha0, ha123, hvb, exp_split_psI_cosh_sinh h03 (psI_mul_self_03 h03),
    exp03_entangleB_sharp h03 a₃ a₁₂] at h
  exact h

end Papers.arxiv_2108_01371
