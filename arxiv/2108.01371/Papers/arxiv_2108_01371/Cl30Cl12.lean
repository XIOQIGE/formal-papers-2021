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

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2108_01371.CoreExp
public import Papers.arxiv_2108_01371.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Topology.Algebra.CliffordAlgebra.Basic

/-!
# Multivector Exponentials in `Cl(3, 0)` and `Cl(1, 2)`

Coordinate-free and coordinate formulas for `NormedSpace.exp A` in the two complex-pseudoscalar
(`I² = -1`) three-dimensional Clifford algebras `Cl(3, 0)` and `Cl(1, 2)`, together with Case-1
errata and sharp repairs for the degenerate determinant (`Det(ba + 𝒜) = 0`), the `Cl(1, 2)`
vector/bivector sign rules, and the disentanglement condition `ba ∧ 𝒜 = 0`.

## Main declarations

* `aPlus30`, `aMinus30`, `aPlus30_sq_sub_aMinus30_sq`, `two_mul_aPlus30_mul_aMinus30`,
  `aPlus30_sq_add_aMinus30_sq`, `vecBivecPart_sq_eq_complexLift`, `mvDet_vecBivecPart_30_12`:
  mixing parameters `a₊`, `a₋` and determinant identity.
* `exp30_eq`, `exp30_eq_30`, `exp12_eq_12`: coordinate-free exponential formula when
  `mvDet (vecBivecPart hpq A) ≠ 0`.
* `det_zero_exp_counterexample_30`, `det_zero_exp_counterexample_12`, `exp30_of_det_eq_zero`:
  nilpotent counterexamples and sharp repair when `mvDet (vecBivecPart hpq A) = 0`.
* `exp30_scalar_psI`, `exp30_bivec_eq`, `exp30_vec_eq`, `cl12_bivec_formula_false`,
  `cl12_vec_formula_false`, `exp_bivecPart_sharp`, `exp_vecPart_sharp`: special cases and
  `Cl(1, 2)` sign counterexamples and sharp `co`/`si` formulas.
* `entangleCL03_false_30`, `entangleCL03_false_12`, `entangleCL03_false_12_example3`,
  `exp30_entangle_uniform`, `exp30_entangle_sharp`: disentanglement counterexamples and sharp
  formulas when `ba ∧ 𝒜 = 0`.
* `ex2MV`, `exp_ex2MV`, `ex3MV`, `exp_ex3MV`: worked numerical examples (Examples 2 and 3).

## Source correspondence

* `exp3Brno.tex`, Sec. 4 (`sec:Cl30`): Eqs. `exp30free`, `speccl30`, `entangleCL03`, `example2`,
  and Examples 2–3.

## Formalization Notes

* `Det(ba + 𝒜) = 0` (Sec. 4): vanishing determinant implies `(ba + 𝒜)² = 0` (nilpotent) rather
  than `ba + 𝒜 = 0`; the exponential carries a `(1 + ba + 𝒜)` factor.
* `Cl(1, 2)` pure vector/bivector formulas (Sec. 4): basis squares in `Cl(1, 2)` are indefinite
  (`e₁₂² = 1`, `e₂² = -1`), flipping circular and hyperbolic types.
* Disentanglement Eq. `entangleCL03` (Sec. 4): the conditions `ba² ≷ 𝒜²` and expressions
  `|ba|² - |𝒜|²` are misstated; the true discriminant is `u = ba · ba + 𝒜 · 𝒜`.
-/

public section

open CliffordAlgebra TauCeti
open scoped Nat Topology

namespace Papers.arxiv_2108_01371

section ParametersAndDeterminant

variable {p q : ℕ}

/-- Coordinate expansion of `ba · ba` in `Cl(3, 0)`. -/
theorem dotScalar_vecPart_30 (h30 : (3 + 0 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 3 0)) :
    dotScalar 3 0 (vecPart h30 A) (vecPart h30 A) =
      vecCoeff h30 0 A ^ 2 + vecCoeff h30 1 A ^ 2 + vecCoeff h30 2 A ^ 2 := by
  rw [dotScalar_vecPart, realCliffordWeight_30, realCliffordWeight_30, realCliffordWeight_30]
  ring

/-- Coordinate expansion of `𝒜 · 𝒜` in `Cl(3, 0)`. -/
theorem dotScalar_bivecPart_30 (h30 : (3 + 0 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 3 0)) :
    dotScalar 3 0 (bivecPart h30 A) (bivecPart h30 A) =
      -(bivecCoord₁₂ h30 A ^ 2 + bivecCoord₁₃ h30 A ^ 2 + bivecCoord₂₃ h30 A ^ 2) := by
  rw [dotScalar_bivecPart, realCliffordWeight_30, realCliffordWeight_30, realCliffordWeight_30]
  ring

/-- Coordinate expansion of `ba · ba + 𝒜 · 𝒜` in `Cl(3, 0)`. -/
theorem dotScalar_sum_30 (h30 : (3 + 0 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 3 0)) :
    dotScalar 3 0 (vecPart h30 A) (vecPart h30 A) +
      dotScalar 3 0 (bivecPart h30 A) (bivecPart h30 A) =
      vecCoeff h30 0 A ^ 2 + vecCoeff h30 1 A ^ 2 + vecCoeff h30 2 A ^ 2 -
        (bivecCoord₁₂ h30 A ^ 2 + bivecCoord₁₃ h30 A ^ 2 + bivecCoord₂₃ h30 A ^ 2) := by
  rw [dotScalar_vecPart_30, dotScalar_bivecPart_30]; ring

/-- Coordinate expansion of `ba · ba` in `Cl(1, 2)`. -/
theorem dotScalar_vecPart_12 (h12 : (1 + 2 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 1 2)) :
    dotScalar 1 2 (vecPart h12 A) (vecPart h12 A) =
      vecCoeff h12 0 A ^ 2 - vecCoeff h12 1 A ^ 2 - vecCoeff h12 2 A ^ 2 := by
  rw [dotScalar_vecPart, realCliffordWeight_12, realCliffordWeight_12, realCliffordWeight_12]
  norm_num; ring

/-- Coordinate expansion of `𝒜 · 𝒜` in `Cl(1, 2)`. -/
theorem dotScalar_bivecPart_12 (h12 : (1 + 2 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 1 2)) :
    dotScalar 1 2 (bivecPart h12 A) (bivecPart h12 A) =
      bivecCoord₁₂ h12 A ^ 2 + bivecCoord₁₃ h12 A ^ 2 - bivecCoord₂₃ h12 A ^ 2 := by
  rw [dotScalar_bivecPart, realCliffordWeight_12, realCliffordWeight_12, realCliffordWeight_12]
  norm_num; ring

/-- Coordinate expansion of `ba · ba + 𝒜 · 𝒜` in `Cl(1, 2)`. -/
theorem dotScalar_sum_12 (h12 : (1 + 2 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 1 2)) :
    dotScalar 1 2 (vecPart h12 A) (vecPart h12 A) +
      dotScalar 1 2 (bivecPart h12 A) (bivecPart h12 A) =
      vecCoeff h12 0 A ^ 2 - vecCoeff h12 1 A ^ 2 - vecCoeff h12 2 A ^ 2 +
        bivecCoord₁₂ h12 A ^ 2 + bivecCoord₁₃ h12 A ^ 2 - bivecCoord₂₃ h12 A ^ 2 := by
  rw [dotScalar_vecPart_12, dotScalar_bivecPart_12]; ring

/-- Square of `ba ∧ 𝒜` when `I² = -1`: `(ba ∧ 𝒜)² = -(w²) • 1`. -/
theorem wedgeBV_sq_eq (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    wedgeBV (vecPart hpq A) (bivecPart hpq A) ^ 2 =
      -(trivecWedgeCoeff hpq A ^ 2) • (1 : CliffordAlgebra (realCliffordForm p q)) := by
  rw [sq, wedgeBV_eq_trivecWedgeCoeff, smul_mul_assoc, mul_smul_comm, smul_smul, hI, smul_neg,
    neg_smul, sq]

/-- Evaluation `-2 * I * (ba ∧ 𝒜) = algebraMap ℝ _ (2 * w)` when `I² = -1`. -/
theorem neg_two_mul_psI_mul_wedgeBV (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    -2 * psI hpq * wedgeBV (vecPart hpq A) (bivecPart hpq A) =
      algebraMap ℝ _ (2 * trivecWedgeCoeff hpq A) := by
  have h2 : (2 : CliffordAlgebra (realCliffordForm p q)) = (2 : ℝ) • 1 := by
    rw [← map_ofNat (algebraMap ℝ _) 2, Algebra.algebraMap_eq_smul_one]
  rw [wedgeBV_eq_trivecWedgeCoeff, mul_assoc, mul_smul_comm, hI, neg_mul, h2,
    smul_mul_assoc, one_mul, smul_neg, smul_neg, neg_neg, smul_smul,
    Algebra.algebraMap_eq_smul_one]

/-- Evaluation `-4 * (ba ∧ 𝒜)² = algebraMap ℝ _ (4 * w²)` when `I² = -1`. -/
theorem neg_four_mul_wedgeBV_sq (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    -4 * wedgeBV (vecPart hpq A) (bivecPart hpq A) ^ 2 =
      algebraMap ℝ _ (4 * trivecWedgeCoeff hpq A ^ 2) := by
  have h4 : (4 : CliffordAlgebra (realCliffordForm p q)) = (4 : ℝ) • 1 := by
    rw [← map_ofNat (algebraMap ℝ _) 4, Algebra.algebraMap_eq_smul_one]
  rw [wedgeBV_sq_eq hpq hI, neg_mul, h4, smul_mul_assoc, one_mul, smul_smul, mul_neg, neg_smul,
    neg_neg, Algebra.algebraMap_eq_smul_one]

/-- Mixing parameter `a₊` for `Cl(3, 0)` and `Cl(1, 2)`. -/
noncomputable def aPlus30 (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  let u := dotScalar p q (vecPart hpq A) (vecPart hpq A) +
    dotScalar p q (bivecPart hpq A) (bivecPart hpq A)
  let w := trivecWedgeCoeff hpq A
  if w = 0 then
    if 0 < u then Real.sqrt u else 0
  else
    Real.sqrt (u + Real.sqrt (u ^ 2 + 4 * w ^ 2)) / Real.sqrt 2

/-- Mixing parameter `a₋` for `Cl(3, 0)` and `Cl(1, 2)`. -/
noncomputable def aMinus30 (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  let u := dotScalar p q (vecPart hpq A) (vecPart hpq A) +
    dotScalar p q (bivecPart hpq A) (bivecPart hpq A)
  let w := trivecWedgeCoeff hpq A
  if w = 0 then
    if u < 0 then Real.sqrt (-u) else 0
  else
    (2 * w) / (Real.sqrt 2 * Real.sqrt (u + Real.sqrt (u ^ 2 + 4 * w ^ 2)))

theorem aPlus30_def (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    aPlus30 hpq A =
      let u := dotScalar p q (vecPart hpq A) (vecPart hpq A) +
        dotScalar p q (bivecPart hpq A) (bivecPart hpq A)
      let w := trivecWedgeCoeff hpq A
      if w = 0 then
        if 0 < u then Real.sqrt u else 0
      else
        Real.sqrt (u + Real.sqrt (u ^ 2 + 4 * w ^ 2)) / Real.sqrt 2 := (rfl)

theorem aMinus30_def (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    aMinus30 hpq A =
      let u := dotScalar p q (vecPart hpq A) (vecPart hpq A) +
        dotScalar p q (bivecPart hpq A) (bivecPart hpq A)
      let w := trivecWedgeCoeff hpq A
      if w = 0 then
        if u < 0 then Real.sqrt (-u) else 0
      else
        (2 * w) / (Real.sqrt 2 * Real.sqrt (u + Real.sqrt (u ^ 2 + 4 * w ^ 2))) := (rfl)

theorem aPlus30_of_wedge_ne (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q))
    (hw : trivecWedgeCoeff hpq A ≠ 0) :
    aPlus30 hpq A =
      Real.sqrt ((dotScalar p q (vecPart hpq A) (vecPart hpq A) +
        dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) +
        Real.sqrt ((dotScalar p q (vecPart hpq A) (vecPart hpq A) +
          dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) ^ 2 +
          4 * trivecWedgeCoeff hpq A ^ 2)) / Real.sqrt 2 := by
  simp only [aPlus30_def, hw, ↓reduceIte]

theorem aMinus30_of_wedge_ne (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q))
    (hw : trivecWedgeCoeff hpq A ≠ 0) :
    aMinus30 hpq A =
      (2 * trivecWedgeCoeff hpq A) /
        (Real.sqrt 2 * Real.sqrt ((dotScalar p q (vecPart hpq A) (vecPart hpq A) +
          dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) +
          Real.sqrt ((dotScalar p q (vecPart hpq A) (vecPart hpq A) +
            dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) ^ 2 +
            4 * trivecWedgeCoeff hpq A ^ 2))) := by
  simp only [aMinus30_def, hw, ↓reduceIte]

theorem aPlus30_of_wedge_eq_zero (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) (hw : trivecWedgeCoeff hpq A = 0) :
    aPlus30 hpq A =
      if 0 < dotScalar p q (vecPart hpq A) (vecPart hpq A) +
          dotScalar p q (bivecPart hpq A) (bivecPart hpq A) then
        Real.sqrt (dotScalar p q (vecPart hpq A) (vecPart hpq A) +
          dotScalar p q (bivecPart hpq A) (bivecPart hpq A))
      else 0 := by
  simp only [aPlus30_def, hw, ↓reduceIte]

theorem aMinus30_of_wedge_eq_zero (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) (hw : trivecWedgeCoeff hpq A = 0) :
    aMinus30 hpq A =
      if dotScalar p q (vecPart hpq A) (vecPart hpq A) +
          dotScalar p q (bivecPart hpq A) (bivecPart hpq A) < 0 then
        Real.sqrt (-(dotScalar p q (vecPart hpq A) (vecPart hpq A) +
          dotScalar p q (bivecPart hpq A) (bivecPart hpq A)))
      else 0 := by
  simp only [aMinus30_def, hw, ↓reduceIte]

theorem aPlus30_nonneg (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    0 ≤ aPlus30 hpq A := by
  rw [aPlus30_def]
  dsimp only
  split_ifs <;> positivity

private theorem aPlus_aMinus_real_identities (u w : ℝ) :
    let p := if w = 0 then (if 0 < u then Real.sqrt u else 0)
      else Real.sqrt (u + Real.sqrt (u ^ 2 + 4 * w ^ 2)) / Real.sqrt 2
    let m := if w = 0 then (if u < 0 then Real.sqrt (-u) else 0)
      else (2 * w) / (Real.sqrt 2 * Real.sqrt (u + Real.sqrt (u ^ 2 + 4 * w ^ 2)))
    p ^ 2 - m ^ 2 = u ∧ 2 * p * m = 2 * w ∧
      p ^ 2 + m ^ 2 = Real.sqrt (u ^ 2 + 4 * w ^ 2) := by
  intro p m
  by_cases hw : w = 0
  · subst hw
    simp only [p, m, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, Real.sqrt_sq_eq_abs]
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have hnot : ¬(0 < u) := not_lt.mpr hu.le
      simp only [hnot, hu, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_mul, zero_sub, zero_add]
      have hsq : Real.sqrt (-u) ^ 2 = -u := Real.sq_sqrt (neg_pos.mpr hu).le
      rw [hsq, abs_of_neg hu]
      exact ⟨by ring, by simp, by simp⟩
    · simp
    · have hnot : ¬(u < 0) := not_lt.mpr hu.le
      simp only [hu, hnot, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, mul_zero, add_zero]
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
      rw [hsq, abs_of_pos hu]
      exact ⟨by simp, by simp, by simp⟩
  · have hp_eq : p = Real.sqrt (u + Real.sqrt (u ^ 2 + 4 * w ^ 2)) / Real.sqrt 2 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hw
    have hm_eq : m =
        (2 * w) / (Real.sqrt 2 * Real.sqrt (u + Real.sqrt (u ^ 2 + 4 * w ^ 2))) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hw
    set D := Real.sqrt (u ^ 2 + 4 * w ^ 2)
    have hD_nonneg : 0 ≤ u ^ 2 + 4 * w ^ 2 := by positivity
    have hDsq : D ^ 2 = u ^ 2 + 4 * w ^ 2 := Real.sq_sqrt hD_nonneg
    have hwsq : 0 < 4 * w ^ 2 := by positivity
    have hlt : u ^ 2 < u ^ 2 + 4 * w ^ 2 := lt_add_of_pos_right _ hwsq
    have hD_gt_abs : |u| < D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) hlt
    have hu_add_D_pos : 0 < u + D := by
      have := neg_le_abs u
      linarith
    set S := Real.sqrt (u + D)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hu_add_D_pos
    have hSsq : S ^ 2 = u + D := Real.sq_sqrt hu_add_D_pos.le
    set R2 := Real.sqrt 2
    have hR2_pos : 0 < R2 := Real.sqrt_pos.mpr (by norm_num)
    have hR2sq : R2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hp_eq, hm_eq]
    change (S / R2) ^ 2 - ((2 * w) / (R2 * S)) ^ 2 = u ∧
      2 * (S / R2) * ((2 * w) / (R2 * S)) = 2 * w ∧
      (S / R2) ^ 2 + ((2 * w) / (R2 * S)) ^ 2 = D
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hR2_pos.ne', hS_pos.ne']
      rw [hR2sq, hSsq]
      nlinarith [hDsq]
    · field_simp [hR2_pos.ne', hS_pos.ne']
      rw [hR2sq]
    · field_simp [hR2_pos.ne', hS_pos.ne']
      rw [hR2sq, hSsq]
      nlinarith [hDsq]

/-- Fundamental identity `a₊² - a₋² = ba · ba + 𝒜 · 𝒜`. -/
theorem aPlus30_sq_sub_aMinus30_sq (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    aPlus30 hpq A ^ 2 - aMinus30 hpq A ^ 2 =
      dotScalar p q (vecPart hpq A) (vecPart hpq A) +
        dotScalar p q (bivecPart hpq A) (bivecPart hpq A) := by
  rw [aPlus30_def, aMinus30_def]
  exact (aPlus_aMinus_real_identities _ _).1

/-- Fundamental identity `2 a₊ a₋ = 2 w`. -/
theorem two_mul_aPlus30_mul_aMinus30 (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    2 * aPlus30 hpq A * aMinus30 hpq A = 2 * trivecWedgeCoeff hpq A := by
  rw [aPlus30_def, aMinus30_def]
  exact (aPlus_aMinus_real_identities _ _).2.1

/-- Fundamental identity `a₊² + a₋² = √((ba · ba + 𝒜 · 𝒜)² + 4 w²)`. -/
theorem aPlus30_sq_add_aMinus30_sq (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 =
      Real.sqrt ((dotScalar p q (vecPart hpq A) (vecPart hpq A) +
        dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) ^ 2 +
        4 * trivecWedgeCoeff hpq A ^ 2) := by
  rw [aPlus30_def, aMinus30_def]
  exact (aPlus_aMinus_real_identities _ _).2.2

/-- Complex lift representation of `(ba + 𝒜)² = complexLift ((a₊ + i a₋)²)` when `I² = -1`. -/
theorem vecBivecPart_sq_eq_complexLift (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    vecBivecPart hpq A * vecBivecPart hpq A =
      complexLift hpq hI (((aPlus30 hpq A : ℂ) + (aMinus30 hpq A : ℂ) * Complex.I) ^ 2) := by
  set ap := aPlus30 hpq A
  set am := aMinus30 hpq A
  have hzsq : ((ap : ℂ) + (am : ℂ) * Complex.I) ^ 2 =
      ((ap ^ 2 - am ^ 2 : ℝ) : ℂ) + ((2 * ap * am : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (am : ℂ) ^ 2 * Complex.I_sq
  rw [hzsq, map_add, map_mul, complexLift_ofReal, complexLift_ofReal, complexLift_I,
    aPlus30_sq_sub_aMinus30_sq, two_mul_aPlus30_mul_aMinus30, ← Algebra.smul_def,
    vecBivecPart_sq_eq]

/-- Determinant identity `\Det(ba + 𝒜) = (a₊² + a₋²)²` for `Cl(3, 0)` and `Cl(1, 2)`. -/
theorem mvDet_vecBivecPart_30_12 (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    mvDet (vecBivecPart hpq A) =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm p q))
        ((aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2) ^ 2) := by
  set u := dotScalar p q (vecPart hpq A) (vecPart hpq A) +
    dotScalar p q (bivecPart hpq A) (bivecPart hpq A)
  set w := trivecWedgeCoeff hpq A
  have hW : ((2 : ℝ) • wedgeBV (vecPart hpq A) (bivecPart hpq A)) ^ 2 =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (-(4 * w ^ 2)) := by
    rw [smul_pow, wedgeBV_sq_eq hpq hI, smul_smul, Algebra.algebraMap_eq_smul_one]
    congr 1
    ring
  rw [mvDet_vecBivecPart, hW, ← map_pow, ← map_sub]
  congr 1
  rw [aPlus30_sq_add_aMinus30_sq]
  have hnonneg : 0 ≤ u ^ 2 + 4 * w ^ 2 := by positivity
  rw [Real.sq_sqrt hnonneg]
  ring

theorem mvDet_vecBivecPart_ne_zero_iff (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    mvDet (vecBivecPart hpq A) ≠ 0 ↔ aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0 := by
  rw [mvDet_vecBivecPart_30_12 hpq hI, ← map_zero (algebraMap ℝ _),
    (algebraMap_injective (realCliffordForm p q)).ne_iff]
  simp

theorem mvDet_vecBivecPart_eq_zero_iff (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    mvDet (vecBivecPart hpq A) = 0 ↔
      dotScalar p q (vecPart hpq A) (vecPart hpq A) +
        dotScalar p q (bivecPart hpq A) (bivecPart hpq A) = 0 ∧
        trivecWedgeCoeff hpq A = 0 := by
  rw [mvDet_vecBivecPart_30_12 hpq hI, aPlus30_sq_add_aMinus30_sq,
    ← map_zero (algebraMap ℝ _), (algebraMap_injective (realCliffordForm p q)).eq_iff,
    sq_eq_zero_iff, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have h1 : (dotScalar p q (vecPart hpq A) (vecPart hpq A) +
        dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) ^ 2 = 0 := by nlinarith
    have h2 : trivecWedgeCoeff hpq A ^ 2 = 0 := by nlinarith
    exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    norm_num

end ParametersAndDeterminant

section CoordinateFreeExponential

variable {p q : ℕ}

private theorem complexLift_ofReal_add_mul_I (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (x y : ℝ) :
    complexLift hpq hI ((x : ℂ) + (y : ℂ) * Complex.I) =
      x • (1 : CliffordAlgebra (realCliffordForm p q)) + y • psI hpq := by
  rw [map_add, map_mul, complexLift_ofReal, complexLift_ofReal, complexLift_I,
    Algebra.algebraMap_eq_smul_one, ← Algebra.smul_def]

private theorem complexLift_ofReal_sub_mul_I (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (x y : ℝ) :
    complexLift hpq hI ((x : ℂ) - (y : ℂ) * Complex.I) =
      x • (1 : CliffordAlgebra (realCliffordForm p q)) - y • psI hpq := by
  rw [sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, complexLift_ofReal_add_mul_I hpq hI,
    neg_smul, sub_eq_add_neg]

private theorem complex_cosh_add_mul_I (a b : ℝ) :
    Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.cos b * Real.cosh a : ℝ) : ℂ) +
        ((Real.sin b * Real.sinh a : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private theorem complex_sinh_div_add_mul_I {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I) / ((a : ℂ) + (b : ℂ) * Complex.I) =
      (((a ^ 2 + b ^ 2)⁻¹ : ℝ) : ℂ) *
        ((((Real.cosh a * Real.sin b : ℝ) : ℂ) -
          ((Real.cos b * Real.sinh a : ℝ) : ℂ) * Complex.I) *
          ((b : ℂ) + (a : ℂ) * Complex.I)) := by
  have hz : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    exact hab (by rw [hre, him]; norm_num)
  have hden : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    simpa [Complex.ofReal_add, Complex.ofReal_pow] using Complex.ofReal_ne_zero.mpr hab
  rw [div_eq_iff hz, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_cosh, Complex.ofReal_sinh, Complex.ofReal_cos, Complex.ofReal_sin]
  have h1 : ((b : ℂ) + (a : ℂ) * Complex.I) * ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * Complex.I := by
    linear_combination (a : ℂ) * (b : ℂ) *
      (by rw [Complex.I_sq]; ring : (Complex.I ^ 2 + 1 : ℂ) = 0)
  have h2 : (Complex.cosh a * Complex.sin b - Complex.cos b * Complex.sinh a * Complex.I) *
      (((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * Complex.I) =
      ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) *
        (Complex.sinh a * Complex.cos b + Complex.cosh a * (Complex.sin b * Complex.I)) := by
    linear_combination -(((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * Complex.cos b * Complex.sinh a) *
      (by rw [Complex.I_sq]; ring : (Complex.I ^ 2 + 1 : ℂ) = 0)
  rw [mul_assoc, mul_assoc, h1, h2, inv_mul_cancel_left₀ hden]

/-- Master coordinate-free exponential formula in `Cl(3, 0)` and `Cl(1, 2)` (Eq. `exp30free`),
valid whenever `\Det(ba + 𝒜) ≠ 0`. -/
theorem exp30_eq (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q))
    (hdet : mvDet (vecBivecPart hpq A) ≠ 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff p q A) •
        ((Real.cos (trivecCoeff hpq A) • 1 + Real.sin (trivecCoeff hpq A) • psI hpq) *
          ((Real.cos (aMinus30 hpq A) * Real.cosh (aPlus30 hpq A)) • 1 +
            (Real.sin (aMinus30 hpq A) * Real.sinh (aPlus30 hpq A)) • psI hpq +
            (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2)⁻¹ •
              (((Real.cosh (aPlus30 hpq A) * Real.sin (aMinus30 hpq A)) • 1 -
                  (Real.cos (aMinus30 hpq A) * Real.sinh (aPlus30 hpq A)) • psI hpq) *
                (aMinus30 hpq A • vecBivecPart hpq A +
                  aPlus30 hpq A • (psI hpq * vecBivecPart hpq A))))) := by
  have hne : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0 :=
    (mvDet_vecBivecPart_ne_zero_iff hpq hI A).mp hdet
  set ap := aPlus30 hpq A
  set am := aMinus30 hpq A
  set X := vecBivecPart hpq A
  have hz : (ap : ℂ) + (am : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    exact hne (by rw [hre, him]; norm_num)
  rw [exp_decompose hpq A, exp_complex_psI hpq hI,
    exp_complex_vecBivecPart_of_sq_eq hpq hI A hz (vecBivecPart_sq_eq_complexLift hpq hI A),
    complex_cosh_add_mul_I, complex_sinh_div_add_mul_I hne,
    complexLift_ofReal_add_mul_I hpq hI, map_mul, map_mul, complexLift_ofReal,
    complexLift_ofReal_sub_mul_I hpq hI, complexLift_ofReal_add_mul_I hpq hI,
    ← Algebra.smul_def, smul_mul_assoc, mul_assoc]
  congr 3
  rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]

/-- Coordinate-free exponential formula in `Cl(3, 0)` and `Cl(1, 2)` under `a₊² + a₋² ≠ 0`. -/
theorem exp30_eq_of_sum_sq_ne_zero (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q))
    (hne : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff p q A) •
        ((Real.cos (trivecCoeff hpq A) • 1 + Real.sin (trivecCoeff hpq A) • psI hpq) *
          ((Real.cos (aMinus30 hpq A) * Real.cosh (aPlus30 hpq A)) • 1 +
            (Real.sin (aMinus30 hpq A) * Real.sinh (aPlus30 hpq A)) • psI hpq +
            (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2)⁻¹ •
              (((Real.cosh (aPlus30 hpq A) * Real.sin (aMinus30 hpq A)) • 1 -
                  (Real.cos (aMinus30 hpq A) * Real.sinh (aPlus30 hpq A)) • psI hpq) *
                (aMinus30 hpq A • vecBivecPart hpq A +
                  aPlus30 hpq A • (psI hpq * vecBivecPart hpq A))))) :=
  exp30_eq hpq hI A ((mvDet_vecBivecPart_ne_zero_iff hpq hI A).mpr hne)

/-- Coordinate-free exponential formula instantiated in `Cl(3, 0)`. -/
theorem exp30_eq_30 (h30 : (3 + 0 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 3 0))
    (hdet : mvDet (vecBivecPart h30 A) ≠ 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff 3 0 A) •
        ((Real.cos (trivecCoeff h30 A) • 1 + Real.sin (trivecCoeff h30 A) • psI h30) *
          ((Real.cos (aMinus30 h30 A) * Real.cosh (aPlus30 h30 A)) • 1 +
            (Real.sin (aMinus30 h30 A) * Real.sinh (aPlus30 h30 A)) • psI h30 +
            (aPlus30 h30 A ^ 2 + aMinus30 h30 A ^ 2)⁻¹ •
              (((Real.cosh (aPlus30 h30 A) * Real.sin (aMinus30 h30 A)) • 1 -
                  (Real.cos (aMinus30 h30 A) * Real.sinh (aPlus30 h30 A)) • psI h30) *
                (aMinus30 h30 A • vecBivecPart h30 A +
                  aPlus30 h30 A • (psI h30 * vecBivecPart h30 A))))) :=
  exp30_eq h30 (psI_mul_self_30 h30) A hdet

/-- Coordinate-free exponential formula instantiated in `Cl(1, 2)`. -/
theorem exp12_eq_12 (h12 : (1 + 2 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 1 2))
    (hdet : mvDet (vecBivecPart h12 A) ≠ 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff 1 2 A) •
        ((Real.cos (trivecCoeff h12 A) • 1 + Real.sin (trivecCoeff h12 A) • psI h12) *
          ((Real.cos (aMinus30 h12 A) * Real.cosh (aPlus30 h12 A)) • 1 +
            (Real.sin (aMinus30 h12 A) * Real.sinh (aPlus30 h12 A)) • psI h12 +
            (aPlus30 h12 A ^ 2 + aMinus30 h12 A ^ 2)⁻¹ •
              (((Real.cosh (aPlus30 h12 A) * Real.sin (aMinus30 h12 A)) • 1 -
                  (Real.cos (aMinus30 h12 A) * Real.sinh (aPlus30 h12 A)) • psI h12) *
                (aMinus30 h12 A • vecBivecPart h12 A +
                  aPlus30 h12 A • (psI h12 * vecBivecPart h12 A))))) :=
  exp30_eq h12 (psI_mul_self_12 h12) A hdet

end CoordinateFreeExponential

section DegenerateDeterminantErratum

variable {p q : ℕ}

/-- Sharp repair for `\Det(ba + 𝒜) = 0`: `(ba + 𝒜)² = 0` gives the nilpotent factor
`1 + ba + 𝒜` instead of collapsing `exp(ba + 𝒜)` to `1`. -/
theorem exp30_of_det_eq_zero (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q))
    (hdet : mvDet (vecBivecPart hpq A) = 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff p q A) •
        (Real.cos (trivecCoeff hpq A) • 1 + Real.sin (trivecCoeff hpq A) • psI hpq) *
        (1 + vecBivecPart hpq A) := by
  obtain ⟨hu, hw⟩ := (mvDet_vecBivecPart_eq_zero_iff hpq hI A).mp hdet
  have hsq : vecBivecPart hpq A * vecBivecPart hpq A = 0 := by
    rw [vecBivecPart_sq_eq, hu, hw, map_zero, mul_zero, zero_smul, add_zero]
  rw [exp_decompose hpq A, exp_complex_psI hpq hI,
    exp_complex_vecBivecPart_of_sq_eq_zero hpq A hsq, smul_mul_assoc]

private noncomputable def linComb3 (hpq : p + q = 3)
    (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) : CliffordAlgebra (realCliffordForm p q) :=
  c0 • (1 : CliffordAlgebra (realCliffordForm p q)) +
    c1 • e₁ hpq + c2 • e₂ hpq + c3 • e₃ hpq +
    c12 • e₁₂ hpq + c13 • e₁₃ hpq + c23 • e₂₃ hpq + ci • psI hpq

private theorem linComb3_def (hpq : p + q = 3) (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) :
    linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci =
      c0 • (1 : CliffordAlgebra (realCliffordForm p q)) +
        c1 • e₁ hpq + c2 • e₂ hpq + c3 • e₃ hpq +
        c12 • e₁₂ hpq + c13 • e₁₃ hpq + c23 • e₂₃ hpq + ci • psI hpq := (rfl)

private theorem scalarCoeff_linComb3 (hpq : p + q = 3) (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) :
    scalarCoeff p q (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) = c0 := by
  rw [linComb3_def]
  simp only [map_add, map_smul, smul_eq_mul, scalarCoeff_one, scalarCoeff_e₁, scalarCoeff_e₂,
    scalarCoeff_e₃, scalarCoeff_e₁₂, scalarCoeff_e₁₃, scalarCoeff_e₂₃, scalarCoeff_psI,
    mul_one, mul_zero, add_zero]

private theorem vecCoeff_linComb3 (hpq : p + q = 3) (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) :
    vecCoeff hpq 0 (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) = c1 ∧
      vecCoeff hpq 1 (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) = c2 ∧
      vecCoeff hpq 2 (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) = c3 := by
  rw [linComb3_def]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [map_add, map_smul, smul_eq_mul, vecCoeff_one, vecCoeff_e₁, vecCoeff_e₂,
      vecCoeff_e₃, vecCoeff_e₁₂, vecCoeff_e₁₃, vecCoeff_e₂₃, vecCoeff_psI]
    norm_num

private theorem bivecCoord_linComb3 (hpq : p + q = 3) (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) :
    bivecCoord₁₂ hpq (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) = c12 ∧
      bivecCoord₁₃ hpq (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) = c13 ∧
      bivecCoord₂₃ hpq (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) = c23 := by
  rw [linComb3_def]
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul, bivecCoord₁₂_one, bivecCoord₁₂_e₁,
      bivecCoord₁₂_e₂, bivecCoord₁₂_e₃, bivecCoord₁₂_e₁₂, bivecCoord₁₂_e₁₃, bivecCoord₁₂_e₂₃,
      bivecCoord₁₂_psI, mul_one, mul_zero, add_zero, zero_add]
  · simp only [map_add, map_smul, smul_eq_mul, bivecCoord₁₃_one, bivecCoord₁₃_e₁,
      bivecCoord₁₃_e₂, bivecCoord₁₃_e₃, bivecCoord₁₃_e₁₂, bivecCoord₁₃_e₁₃, bivecCoord₁₃_e₂₃,
      bivecCoord₁₃_psI, mul_one, mul_zero, add_zero, zero_add]
  · simp only [map_add, map_smul, smul_eq_mul, bivecCoord₂₃_one, bivecCoord₂₃_e₁,
      bivecCoord₂₃_e₂, bivecCoord₂₃_e₃, bivecCoord₂₃_e₁₂, bivecCoord₂₃_e₁₃, bivecCoord₂₃_e₂₃,
      bivecCoord₂₃_psI, mul_one, mul_zero, add_zero, zero_add]

private theorem trivecCoeff_linComb3 (hpq : p + q = 3) (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) :
    trivecCoeff hpq (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) = ci := by
  rw [linComb3_def]
  simp only [map_add, map_smul, smul_eq_mul, trivecCoeff_one, trivecCoeff_e₁, trivecCoeff_e₂,
    trivecCoeff_e₃, trivecCoeff_e₁₂, trivecCoeff_e₁₃, trivecCoeff_e₂₃, trivecCoeff_psI,
    mul_one, mul_zero, zero_add]

private theorem vecPart_linComb3 (hpq : p + q = 3) (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) :
    vecPart hpq (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) =
      c1 • e₁ hpq + c2 • e₂ hpq + c3 • e₃ hpq := by
  obtain ⟨h1, h2, h3⟩ := vecCoeff_linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci
  rw [vecPart_def, h1, h2, h3]

private theorem bivecPart_linComb3 (hpq : p + q = 3) (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) :
    bivecPart hpq (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) =
      c12 • e₁₂ hpq + c13 • e₁₃ hpq + c23 • e₂₃ hpq := by
  obtain ⟨h12, h13, h23⟩ := bivecCoord_linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci
  rw [bivecPart_def, h12, h13, h23]

private theorem vecBivecPart_linComb3 (hpq : p + q = 3) (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) :
    vecBivecPart hpq (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) =
      c1 • e₁ hpq + c2 • e₂ hpq + c3 • e₃ hpq +
        c12 • e₁₂ hpq + c13 • e₁₃ hpq + c23 • e₂₃ hpq := by
  rw [vecBivecPart_def, vecPart_linComb3, bivecPart_linComb3]
  module

private theorem trivecWedgeCoeff_linComb3 (hpq : p + q = 3) (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) :
    trivecWedgeCoeff hpq (linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci) =
      c1 * c23 - c2 * c13 + c3 * c12 := by
  obtain ⟨h1, h2, h3⟩ := vecCoeff_linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci
  obtain ⟨h12, h13, h23⟩ := bivecCoord_linComb3 hpq c0 c1 c2 c3 c12 c13 c23 ci
  rw [trivecWedgeCoeff_def, h1, h2, h3, h12, h13, h23]

private theorem dotScalar_30_linComb3 (h30 : (3 + 0 : ℕ) = 3 := rfl)
    (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) :
    dotScalar 3 0 (vecPart h30 (linComb3 h30 c0 c1 c2 c3 c12 c13 c23 ci))
        (vecPart h30 (linComb3 h30 c0 c1 c2 c3 c12 c13 c23 ci)) = c1 ^ 2 + c2 ^ 2 + c3 ^ 2 ∧
      dotScalar 3 0 (bivecPart h30 (linComb3 h30 c0 c1 c2 c3 c12 c13 c23 ci))
        (bivecPart h30 (linComb3 h30 c0 c1 c2 c3 c12 c13 c23 ci)) =
        -(c12 ^ 2 + c13 ^ 2 + c23 ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := vecCoeff_linComb3 h30 c0 c1 c2 c3 c12 c13 c23 ci
  obtain ⟨h12, h13, h23⟩ := bivecCoord_linComb3 h30 c0 c1 c2 c3 c12 c13 c23 ci
  rw [dotScalar_vecPart_30, dotScalar_bivecPart_30, h1, h2, h3, h12, h13, h23]
  exact ⟨rfl, rfl⟩

private theorem dotScalar_12_linComb3 (h12 : (1 + 2 : ℕ) = 3 := rfl)
    (c0 c1 c2 c3 c12 c13 c23 ci : ℝ) :
    dotScalar 1 2 (vecPart h12 (linComb3 h12 c0 c1 c2 c3 c12 c13 c23 ci))
        (vecPart h12 (linComb3 h12 c0 c1 c2 c3 c12 c13 c23 ci)) = c1 ^ 2 - c2 ^ 2 - c3 ^ 2 ∧
      dotScalar 1 2 (bivecPart h12 (linComb3 h12 c0 c1 c2 c3 c12 c13 c23 ci))
        (bivecPart h12 (linComb3 h12 c0 c1 c2 c3 c12 c13 c23 ci)) =
        c12 ^ 2 + c13 ^ 2 - c23 ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := vecCoeff_linComb3 h12 c0 c1 c2 c3 c12 c13 c23 ci
  obtain ⟨hb12, hb13, hb23⟩ := bivecCoord_linComb3 h12 c0 c1 c2 c3 c12 c13 c23 ci
  rw [dotScalar_vecPart_12, dotScalar_bivecPart_12, h1, h2, h3, hb12, hb13, hb23]
  exact ⟨rfl, rfl⟩

private theorem det_zero_counterexample_aux (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (c1 c2 c3 c12 c13 c23 : ℝ)
    (hu : dotScalar p q (vecPart hpq (linComb3 hpq 0 c1 c2 c3 c12 c13 c23 0))
        (vecPart hpq (linComb3 hpq 0 c1 c2 c3 c12 c13 c23 0)) +
      dotScalar p q (bivecPart hpq (linComb3 hpq 0 c1 c2 c3 c12 c13 c23 0))
        (bivecPart hpq (linComb3 hpq 0 c1 c2 c3 c12 c13 c23 0)) = 0)
    (hw : c1 * c23 - c2 * c13 + c3 * c12 = 0)
    (hne : linComb3 hpq 0 c1 c2 c3 c12 c13 c23 0 ≠ 0) :
    let A := linComb3 hpq 0 c1 c2 c3 c12 c13 c23 0
    mvDet (vecBivecPart hpq A) = 0 ∧
      NormedSpace.exp A = 1 + A ∧
      NormedSpace.exp A ≠
        Real.exp (scalarCoeff p q A) •
          (Real.cos (trivecCoeff hpq A) • 1 + Real.sin (trivecCoeff hpq A) • psI hpq) := by
  intro A
  have hvb : vecBivecPart hpq A = A := by
    dsimp only [A]; rw [vecBivecPart_linComb3, linComb3_def]; module
  have hwc : trivecWedgeCoeff hpq A = 0 := by
    dsimp only [A]; rw [trivecWedgeCoeff_linComb3, hw]
  have hdet : mvDet (vecBivecPart hpq A) = 0 :=
    (mvDet_vecBivecPart_eq_zero_iff hpq hI A).mpr ⟨hu, hwc⟩
  have hexp : NormedSpace.exp A = 1 + A := by
    have h := exp30_of_det_eq_zero hpq hI A hdet
    rw [scalarCoeff_linComb3, trivecCoeff_linComb3, hvb] at h
    simpa only [Real.exp_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
      one_mul] using h
  refine ⟨hdet, hexp, fun heq ↦ hne ?_⟩
  rw [hexp, scalarCoeff_linComb3, trivecCoeff_linComb3, Real.exp_zero, Real.cos_zero,
    Real.sin_zero] at heq
  simp only [one_smul, zero_smul, add_zero] at heq
  calc A = (1 + A) - 1 := by abel
    _ = 1 - 1 := by rw [heq]
    _ = 0 := sub_self 1

/-- Case-1 counterexample in `Cl(3, 0)` to the claim that `\Det(ba + 𝒜) = 0` forces
`exp(A) = exp(a₀)(cos a₁₂₃ + I sin a₁₂₃)`: `A = e₁ + e₁₂` is nonzero and nilpotent. -/
theorem det_zero_exp_counterexample_30 (h30 : (3 + 0 : ℕ) = 3 := rfl) :
    let A : CliffordAlgebra (realCliffordForm 3 0) := e₁ h30 + e₁₂ h30
    mvDet (vecBivecPart h30 A) = 0 ∧
      NormedSpace.exp A = 1 + A ∧
      NormedSpace.exp A ≠
        Real.exp (scalarCoeff 3 0 A) •
          (Real.cos (trivecCoeff h30 A) • 1 + Real.sin (trivecCoeff h30 A) • psI h30) := by
  intro A
  have hAe : A = linComb3 h30 0 1 0 0 1 0 0 0 := by dsimp only [A]; rw [linComb3_def]; module
  rw [hAe]
  have hu : dotScalar 3 0 (vecPart h30 (linComb3 h30 0 1 0 0 1 0 0 0))
      (vecPart h30 (linComb3 h30 0 1 0 0 1 0 0 0)) +
    dotScalar 3 0 (bivecPart h30 (linComb3 h30 0 1 0 0 1 0 0 0))
      (bivecPart h30 (linComb3 h30 0 1 0 0 1 0 0 0)) = 0 := by
    rw [(dotScalar_30_linComb3 h30 0 1 0 0 1 0 0 0).1,
      (dotScalar_30_linComb3 h30 0 1 0 0 1 0 0 0).2]
    norm_num
  refine det_zero_counterexample_aux h30 (psI_mul_self_30 h30) 1 0 0 1 0 0 hu (by norm_num) ?_
  intro h0
  have hc := congrArg (vecCoeff h30 0) h0
  rw [(vecCoeff_linComb3 h30 0 1 0 0 1 0 0 0).1, map_zero] at hc
  norm_num at hc

/-- Case-1 counterexample in `Cl(1, 2)` to the claim that `\Det(ba + 𝒜) = 0` forces
`exp(A) = exp(a₀)(cos a₁₂₃ + I sin a₁₂₃)`: `A = e₁ + e₂` is nonzero and nilpotent. -/
theorem det_zero_exp_counterexample_12 (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    let A : CliffordAlgebra (realCliffordForm 1 2) := e₁ h12 + e₂ h12
    mvDet (vecBivecPart h12 A) = 0 ∧
      NormedSpace.exp A = 1 + A ∧
      NormedSpace.exp A ≠
        Real.exp (scalarCoeff 1 2 A) •
          (Real.cos (trivecCoeff h12 A) • 1 + Real.sin (trivecCoeff h12 A) • psI h12) := by
  intro A
  have hAe : A = linComb3 h12 0 1 1 0 0 0 0 0 := by dsimp only [A]; rw [linComb3_def]; module
  rw [hAe]
  have hu : dotScalar 1 2 (vecPart h12 (linComb3 h12 0 1 1 0 0 0 0 0))
      (vecPart h12 (linComb3 h12 0 1 1 0 0 0 0 0)) +
    dotScalar 1 2 (bivecPart h12 (linComb3 h12 0 1 1 0 0 0 0 0))
      (bivecPart h12 (linComb3 h12 0 1 1 0 0 0 0 0)) = 0 := by
    rw [(dotScalar_12_linComb3 h12 0 1 1 0 0 0 0 0).1,
      (dotScalar_12_linComb3 h12 0 1 1 0 0 0 0 0).2]
    norm_num
  refine det_zero_counterexample_aux h12 (psI_mul_self_12 h12) 1 1 0 0 0 0 hu (by norm_num) ?_
  intro h0
  have hc := congrArg (vecCoeff h12 0) h0
  rw [(vecCoeff_linComb3 h12 0 1 1 0 0 0 0 0).1, map_zero] at hc
  norm_num at hc

end DegenerateDeterminantErratum

section SpecialCasesAndSignErratum

variable {p q : ℕ}

@[simp]
theorem vecBivecPart_vecPart (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    vecBivecPart hpq (vecPart hpq A) = vecPart hpq A := by
  have h : vecPart hpq A =
      linComb3 hpq 0 (vecCoeff hpq 0 A) (vecCoeff hpq 1 A) (vecCoeff hpq 2 A) 0 0 0 0 := by
    rw [vecPart_def, linComb3_def]; module
  conv_lhs => rw [h, vecBivecPart_linComb3]
  rw [vecPart_def]; module

@[simp]
theorem vecBivecPart_bivecPart (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    vecBivecPart hpq (bivecPart hpq A) = bivecPart hpq A := by
  have h : bivecPart hpq A =
      linComb3 hpq 0 0 0 0 (bivecCoord₁₂ hpq A) (bivecCoord₁₃ hpq A)
        (bivecCoord₂₃ hpq A) 0 := by
    rw [bivecPart_def, linComb3_def]; module
  conv_lhs => rw [h, vecBivecPart_linComb3]
  rw [bivecPart_def]; module

/-- Uniform exponential of `ba + 𝒜` whenever `(ba + 𝒜)² = algebraMap ℝ _ s` (`I² = -1`). -/
theorem exp_vecBivecPart_of_sq_scalar (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) {s : ℝ}
    (hsq : vecBivecPart hpq A * vecBivecPart hpq A = algebraMap ℝ _ s) :
    NormedSpace.exp (vecBivecPart hpq A) =
      co (-s) • 1 + si (-s) • vecBivecPart hpq A := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hneg : 0 < -s := neg_pos.mpr hs
    set r := Real.sqrt (-s)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hneg
    have hrsq : r ^ 2 = -s := Real.sq_sqrt hneg.le
    set z : ℂ := (r : ℂ) * Complex.I
    have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') Complex.I_ne_zero
    have hzsq : complexLift hpq hI (z ^ 2) = vecBivecPart hpq A * vecBivecPart hpq A := by
      have hz2 : z ^ 2 = (s : ℂ) := by
        dsimp only [z]
        rw [mul_pow, Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow, hrsq, Complex.ofReal_neg,
          neg_neg]
      rw [hz2, complexLift_ofReal, hsq]
    rw [exp_complex_vecBivecPart_of_sq_eq hpq hI A hz hzsq.symm]
    have hcosh : Complex.cosh z = (Real.cos r : ℂ) := by
      dsimp only [z]
      rw [Complex.cosh_mul_I, ← Complex.ofReal_cos]
    have hsinh : Complex.sinh z / z = ((Real.sin r / r : ℝ) : ℂ) := by
      dsimp only [z]
      rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, mul_div_mul_right _ _ Complex.I_ne_zero,
        Complex.ofReal_div]
    rw [hcosh, hsinh, complexLift_ofReal, complexLift_ofReal, Algebra.algebraMap_eq_smul_one,
      ← Algebra.smul_def, co_of_pos hneg, si_of_pos hneg]
  · rw [map_zero] at hsq
    rw [exp_complex_vecBivecPart_of_sq_eq_zero hpq A hsq, neg_zero, co_zero, si_zero, one_smul,
      one_smul]
  · have hneg : -s < 0 := neg_lt_zero.mpr hs
    set r := Real.sqrt s
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hs
    have hrsq : r ^ 2 = s := Real.sq_sqrt hs.le
    set z : ℂ := (r : ℂ)
    have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hzsq : complexLift hpq hI (z ^ 2) = vecBivecPart hpq A * vecBivecPart hpq A := by
      have hz2 : z ^ 2 = (s : ℂ) := by
        dsimp only [z]
        rw [← Complex.ofReal_pow, hrsq]
      rw [hz2, complexLift_ofReal, hsq]
    rw [exp_complex_vecBivecPart_of_sq_eq hpq hI A hz hzsq.symm]
    have hcosh : Complex.cosh z = (Real.cosh r : ℂ) := (Complex.ofReal_cosh r).symm
    have hsinh : Complex.sinh z / z = ((Real.sinh r / r : ℝ) : ℂ) := by
      dsimp only [z]
      rw [← Complex.ofReal_sinh, ← Complex.ofReal_div]
    rw [hcosh, hsinh, complexLift_ofReal, complexLift_ofReal, Algebra.algebraMap_eq_smul_one,
      ← Algebra.smul_def, co_of_neg hneg, si_of_neg hneg, neg_neg]

/-- Special case `ba = 𝒜 = 0` (Eq. `speccl30`): `exp A = e^{a₀}(cos a₁₂₃ + I sin a₁₂₃)`. -/
theorem exp30_scalar_psI (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q))
    (hba : vecPart hpq A = 0) (h𝒜 : bivecPart hpq A = 0) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff p q A) •
        (Real.cos (trivecCoeff hpq A) • 1 + Real.sin (trivecCoeff hpq A) • psI hpq) := by
  rw [exp_decompose hpq A, vecBivecPart_def, hba, h𝒜, add_zero, NormedSpace.exp_zero, mul_one,
    exp_complex_psI hpq hI]

/-- Sharp signed exponential of a pure bivector `𝒜` when `I² = -1`. -/
theorem exp_bivecPart_sharp (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    NormedSpace.exp (bivecPart hpq A) =
      co (-dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) • 1 +
        si (-dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) • bivecPart hpq A := by
  have hsq : vecBivecPart hpq (bivecPart hpq A) * vecBivecPart hpq (bivecPart hpq A) =
      algebraMap ℝ _ (dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) := by
    rw [vecBivecPart_bivecPart, bivecPart_mul_self_eq_dotScalar]
  have h := exp_vecBivecPart_of_sq_scalar hpq hI (bivecPart hpq A) hsq
  simpa only [vecBivecPart_bivecPart] using h

/-- Sharp signed exponential of a pure vector `ba` when `I² = -1`. -/
theorem exp_vecPart_sharp (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    NormedSpace.exp (vecPart hpq A) =
      co (-dotScalar p q (vecPart hpq A) (vecPart hpq A)) • 1 +
        si (-dotScalar p q (vecPart hpq A) (vecPart hpq A)) • vecPart hpq A := by
  have hsq : vecBivecPart hpq (vecPart hpq A) * vecBivecPart hpq (vecPart hpq A) =
      algebraMap ℝ _ (dotScalar p q (vecPart hpq A) (vecPart hpq A)) := by
    rw [vecBivecPart_vecPart, vecPart_mul_self_eq_dotScalar]
  have h := exp_vecBivecPart_of_sq_scalar hpq hI (vecPart hpq A) hsq
  simpa only [vecBivecPart_vecPart] using h

private theorem dotScalar_bivecPart_neg_of_ne_30 (h30 : (3 + 0 : ℕ) = 3 := rfl)
    {A : CliffordAlgebra (realCliffordForm 3 0)} (h𝒜 : bivecPart h30 A ≠ 0) :
    0 < -dotScalar 3 0 (bivecPart h30 A) (bivecPart h30 A) := by
  rw [dotScalar_bivecPart_30, neg_neg]
  by_contra hle
  push Not at hle
  have h0 : bivecCoord₁₂ h30 A ^ 2 + bivecCoord₁₃ h30 A ^ 2 + bivecCoord₂₃ h30 A ^ 2 = 0 :=
    le_antisymm hle (by positivity)
  have h12 : bivecCoord₁₂ h30 A = 0 :=
    sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (bivecCoord₁₃ h30 A), sq_nonneg (bivecCoord₂₃ h30 A)])
  have h13 : bivecCoord₁₃ h30 A = 0 :=
    sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (bivecCoord₁₂ h30 A), sq_nonneg (bivecCoord₂₃ h30 A)])
  have h23 : bivecCoord₂₃ h30 A = 0 :=
    sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (bivecCoord₁₂ h30 A), sq_nonneg (bivecCoord₁₃ h30 A)])
  apply h𝒜
  rw [bivecPart_def, h12, h13, h23]
  simp only [zero_smul, add_zero]

private theorem dotScalar_vecPart_pos_of_ne_30 (h30 : (3 + 0 : ℕ) = 3 := rfl)
    {A : CliffordAlgebra (realCliffordForm 3 0)} (hba : vecPart h30 A ≠ 0) :
    0 < dotScalar 3 0 (vecPart h30 A) (vecPart h30 A) := by
  rw [dotScalar_vecPart_30]
  by_contra hle
  push Not at hle
  have h0 : vecCoeff h30 0 A ^ 2 + vecCoeff h30 1 A ^ 2 + vecCoeff h30 2 A ^ 2 = 0 :=
    le_antisymm hle (by positivity)
  have h1 : vecCoeff h30 0 A = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (vecCoeff h30 1 A), sq_nonneg (vecCoeff h30 2 A)])
  have h2 : vecCoeff h30 1 A = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (vecCoeff h30 0 A), sq_nonneg (vecCoeff h30 2 A)])
  have h3 : vecCoeff h30 2 A = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (vecCoeff h30 0 A), sq_nonneg (vecCoeff h30 1 A)])
  apply hba
  rw [vecPart_def, h1, h2, h3]
  simp only [zero_smul, add_zero]

/-- Pure bivector exponential in `Cl(3, 0)`: `exp 𝒜 = cos |𝒜| + (𝒜 / |𝒜|) sin |𝒜|` when
`𝒜 ≠ 0`. -/
theorem exp30_bivec_eq (h30 : (3 + 0 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 3 0)) (h𝒜 : bivecPart h30 A ≠ 0) :
    let norm𝒜 := Real.sqrt (-dotScalar 3 0 (bivecPart h30 A) (bivecPart h30 A))
    NormedSpace.exp (bivecPart h30 A) =
      Real.cos norm𝒜 • 1 + Real.sin norm𝒜 • (norm𝒜⁻¹ • bivecPart h30 A) := by
  intro norm𝒜
  have hpos : 0 < -dotScalar 3 0 (bivecPart h30 A) (bivecPart h30 A) :=
    dotScalar_bivecPart_neg_of_ne_30 h30 h𝒜
  rw [exp_bivecPart_sharp h30 (psI_mul_self_30 h30), co_of_pos hpos, si_of_pos hpos,
    smul_smul, div_eq_mul_inv]

/-- Pure vector exponential in `Cl(3, 0)`: `exp ba = cosh |ba| + (ba / |ba|) sinh |ba|` when
`ba ≠ 0`. -/
theorem exp30_vec_eq (h30 : (3 + 0 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 3 0)) (hba : vecPart h30 A ≠ 0) :
    let normba := Real.sqrt (dotScalar 3 0 (vecPart h30 A) (vecPart h30 A))
    NormedSpace.exp (vecPart h30 A) =
      Real.cosh normba • 1 + Real.sinh normba • (normba⁻¹ • vecPart h30 A) := by
  intro normba
  have hpos : 0 < dotScalar 3 0 (vecPart h30 A) (vecPart h30 A) :=
    dotScalar_vecPart_pos_of_ne_30 h30 hba
  have hneg : -dotScalar 3 0 (vecPart h30 A) (vecPart h30 A) < 0 := neg_lt_zero.mpr hpos
  rw [exp_vecPart_sharp h30 (psI_mul_self_30 h30), co_of_neg hneg, si_of_neg hneg, neg_neg,
    smul_smul, div_eq_mul_inv]

/-- Pure bivector exponential for general `A` in `Cl(3, 0)` when
`a₀ = a₁₂₃ = ba = 0` and `𝒜 ≠ 0`. -/
theorem exp30_bivec_full_eq (h30 : (3 + 0 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 3 0))
    (h0 : scalarCoeff 3 0 A = 0) (h123 : trivecCoeff h30 A = 0)
    (hba : vecPart h30 A = 0) (h𝒜 : bivecPart h30 A ≠ 0) :
    let norm𝒜 := Real.sqrt (-dotScalar 3 0 (bivecPart h30 A) (bivecPart h30 A))
    NormedSpace.exp A =
      Real.cos norm𝒜 • 1 + Real.sin norm𝒜 • (norm𝒜⁻¹ • bivecPart h30 A) := by
  intro norm𝒜
  have hA : A = bivecPart h30 A := by
    conv_lhs => rw [decompose_eq h30 A, h0, hba, h123]
    simp only [map_zero, zero_smul, zero_add, add_zero]
  conv_lhs => rw [hA]
  exact exp30_bivec_eq h30 A h𝒜

/-- Pure vector exponential for general `A` in `Cl(3, 0)` when
`a₀ = a₁₂₃ = 𝒜 = 0` and `ba ≠ 0`. -/
theorem exp30_vec_full_eq (h30 : (3 + 0 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 3 0))
    (h0 : scalarCoeff 3 0 A = 0) (h123 : trivecCoeff h30 A = 0)
    (h𝒜 : bivecPart h30 A = 0) (hba : vecPart h30 A ≠ 0) :
    let normba := Real.sqrt (dotScalar 3 0 (vecPart h30 A) (vecPart h30 A))
    NormedSpace.exp A =
      Real.cosh normba • 1 + Real.sinh normba • (normba⁻¹ • vecPart h30 A) := by
  intro normba
  have hA : A = vecPart h30 A := by
    conv_lhs => rw [decompose_eq h30 A, h0, h𝒜, h123]
    simp only [map_zero, zero_smul, zero_add, add_zero]
  conv_lhs => rw [hA]
  exact exp30_vec_eq h30 A hba

/-- Sharp signed pure-bivector exponential in `Cl(1, 2)`. -/
theorem exp12_bivec_eq (h12 : (1 + 2 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 1 2)) :
    NormedSpace.exp (bivecPart h12 A) =
      co (-dotScalar 1 2 (bivecPart h12 A) (bivecPart h12 A)) • 1 +
        si (-dotScalar 1 2 (bivecPart h12 A) (bivecPart h12 A)) • bivecPart h12 A :=
  exp_bivecPart_sharp h12 (psI_mul_self_12 h12) A

/-- Sharp signed pure-vector exponential in `Cl(1, 2)`. -/
theorem exp12_vec_eq (h12 : (1 + 2 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 1 2)) :
    NormedSpace.exp (vecPart h12 A) =
      co (-dotScalar 1 2 (vecPart h12 A) (vecPart h12 A)) • 1 +
        si (-dotScalar 1 2 (vecPart h12 A) (vecPart h12 A)) • vecPart h12 A :=
  exp_vecPart_sharp h12 (psI_mul_self_12 h12) A

private theorem one_le_cosh_real (r : ℝ) : 1 ≤ Real.cosh r := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hexp : 0 < Real.exp r := Real.exp_pos r
  have hsq : 0 ≤ (Real.exp r - 1) ^ 2 := sq_nonneg _
  have h2 : 2 ≤ Real.exp r + (Real.exp r)⁻¹ := by
    rw [← mul_le_mul_iff_right₀ hexp, mul_add, mul_inv_cancel₀ hexp.ne']
    nlinarith
  linarith

private theorem one_lt_cosh_one : 1 < Real.cosh 1 := by
  rw [Real.cosh_eq]
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h2 : 0 < Real.exp (-1) := Real.exp_pos _
  linarith

private theorem cos_one_lt_one : Real.cos 1 < 1 := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨by norm_num, by linarith [Real.two_le_pi]⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, by linarith [Real.two_le_pi]⟩
  simpa [Real.cos_zero] using Real.strictAntiOn_cos h0 h1 (by norm_num)

/-- Counterexample in `Cl(1, 2)` showing the pure-bivector `cos |𝒜|` formula fails:
`e₁₂² = 1` gives `exp(e₁₂) = cosh 1 + sinh 1 e₁₂ ≠ cos r + c e₁₂` for all `r, c : ℝ`. -/
theorem cl12_bivec_formula_false (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    let 𝒜 : CliffordAlgebra (realCliffordForm 1 2) := e₁₂ h12
    bivecPart h12 𝒜 = 𝒜 ∧
      𝒜 * 𝒜 = 1 ∧
      NormedSpace.exp 𝒜 = Real.cosh 1 • 1 + Real.sinh 1 • 𝒜 ∧
      (∀ r c : ℝ, NormedSpace.exp 𝒜 ≠ Real.cos r • 1 + c • 𝒜) := by
  intro 𝒜
  have h𝒜 : bivecPart h12 𝒜 = 𝒜 := by
    dsimp only [𝒜]
    rw [bivecPart_def]
    simp only [bivecCoord₁₂_e₁₂, bivecCoord₁₃_e₁₂, bivecCoord₂₃_e₁₂, one_smul, zero_smul,
      add_zero]
  have hsq : 𝒜 * 𝒜 = 1 := by
    dsimp only [𝒜]
    rw [e₁₂_mul_self, realCliffordWeight_12, realCliffordWeight_12]
    norm_num
  have hdot : dotScalar 1 2 (bivecPart h12 𝒜) (bivecPart h12 𝒜) = 1 := by
    apply algebraMap_injective (realCliffordForm 1 2)
    rw [← bivecPart_mul_self_eq_dotScalar, h𝒜, hsq, map_one]
  have hexp : NormedSpace.exp 𝒜 = Real.cosh 1 • 1 + Real.sinh 1 • 𝒜 := by
    conv_lhs => rw [← h𝒜]
    rw [exp12_bivec_eq, hdot, co_of_neg (by norm_num), si_of_neg (by norm_num), h𝒜]
    norm_num
  refine ⟨h𝒜, hsq, hexp, ?_⟩
  intro r c heq
  have hs := congrArg (scalarCoeff 1 2) heq
  rw [hexp] at hs
  simp only [𝒜, map_add, map_smul, scalarCoeff_one, scalarCoeff_e₁₂, smul_eq_mul, mul_one,
    mul_zero, add_zero] at hs
  have hle : Real.cos r ≤ 1 := Real.cos_le_one r
  linarith [one_lt_cosh_one]

/-- Counterexample in `Cl(1, 2)` showing the pure-vector `cosh |ba|` formula fails:
`e₂² = -1` gives `exp(e₂) = cos 1 + sin 1 e₂ ≠ cosh r + c e₂` for all `r, c : ℝ`. -/
theorem cl12_vec_formula_false (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    let ba : CliffordAlgebra (realCliffordForm 1 2) := e₂ h12
    vecPart h12 ba = ba ∧
      ba * ba = -1 ∧
      NormedSpace.exp ba = Real.cos 1 • 1 + Real.sin 1 • ba ∧
      (∀ r c : ℝ, NormedSpace.exp ba ≠ Real.cosh r • 1 + c • ba) := by
  intro ba
  have hba : vecPart h12 ba = ba := by
    dsimp only [ba]
    rw [vecPart_def]
    simp only [vecCoeff_e₂]
    norm_num
  have hsq : ba * ba = -1 := by
    dsimp only [ba]
    rw [e₂_def, basisVec_mul_self, realCliffordWeight_12]
    norm_num
  have hdot : dotScalar 1 2 (vecPart h12 ba) (vecPart h12 ba) = -1 := by
    apply algebraMap_injective (realCliffordForm 1 2)
    rw [← vecPart_mul_self_eq_dotScalar, hba, hsq, map_neg, map_one]
  have hexp : NormedSpace.exp ba = Real.cos 1 • 1 + Real.sin 1 • ba := by
    conv_lhs => rw [← hba]
    rw [exp12_vec_eq, hdot, co_of_pos (by norm_num), si_of_pos (by norm_num), hba]
    norm_num
  refine ⟨hba, hsq, hexp, ?_⟩
  intro r c heq
  have hs := congrArg (scalarCoeff 1 2) heq
  rw [hexp] at hs
  simp only [ba, map_add, map_smul, scalarCoeff_one, scalarCoeff_e₂, smul_eq_mul, mul_one,
    mul_zero, add_zero] at hs
  have hge : 1 ≤ Real.cosh r := one_le_cosh_real r
  linarith [cos_one_lt_one]

end SpecialCasesAndSignErratum

section DisentanglementErratum

variable {p q : ℕ}

/-- Uniform sharp disentanglement formula when `ba ∧ 𝒜 = 0` (`I² = -1`). -/
theorem exp30_entangle_uniform (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q))
    (hw : trivecWedgeCoeff hpq A = 0) :
    let u := dotScalar p q (vecPart hpq A) (vecPart hpq A) +
      dotScalar p q (bivecPart hpq A) (bivecPart hpq A)
    NormedSpace.exp A =
      Real.exp (scalarCoeff p q A) •
        ((Real.cos (trivecCoeff hpq A) • 1 + Real.sin (trivecCoeff hpq A) • psI hpq) *
          (co (-u) • 1 + si (-u) • vecBivecPart hpq A)) := by
  intro u
  have hsq : vecBivecPart hpq A * vecBivecPart hpq A = algebraMap ℝ _ u := by
    rw [vecBivecPart_sq_eq, hw, mul_zero, zero_smul, add_zero]
  rw [exp_decompose hpq A, exp_complex_psI hpq hI,
    exp_vecBivecPart_of_sq_scalar hpq hI A hsq]

/-- Sharp three-branch disentanglement theorem when `ba ∧ 𝒜 = 0` (`I² = -1`), keyed on the
sign of `u = ba · ba + 𝒜 · 𝒜`. -/
theorem exp30_entangle_sharp (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q))
    (hw : trivecWedgeCoeff hpq A = 0) :
    let u := dotScalar p q (vecPart hpq A) (vecPart hpq A) +
      dotScalar p q (bivecPart hpq A) (bivecPart hpq A)
    let pref := Real.exp (scalarCoeff p q A) •
      (Real.cos (trivecCoeff hpq A) • 1 + Real.sin (trivecCoeff hpq A) • psI hpq)
    (u < 0 → NormedSpace.exp A =
      pref * (Real.cos (Real.sqrt (-u)) • 1 +
        (Real.sin (Real.sqrt (-u)) / Real.sqrt (-u)) • vecBivecPart hpq A)) ∧
    (0 < u → NormedSpace.exp A =
      pref * (Real.cosh (Real.sqrt u) • 1 +
        (Real.sinh (Real.sqrt u) / Real.sqrt u) • vecBivecPart hpq A)) ∧
    (u = 0 → NormedSpace.exp A = pref * (1 + vecBivecPart hpq A)) := by
  intro u pref
  have hunif := exp30_entangle_uniform hpq hI A hw
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    have hneg : 0 < -u := neg_pos.mpr hu
    rw [hunif, co_of_pos hneg, si_of_pos hneg, smul_mul_assoc]
  · intro hu
    have hneg : -u < 0 := neg_lt_zero.mpr hu
    rw [hunif, co_of_neg hneg, si_of_neg hneg, neg_neg, smul_mul_assoc]
  · intro hu
    dsimp only [u] at hu
    rw [hunif, hu, neg_zero, co_zero, si_zero, one_smul, one_smul, smul_mul_assoc]

private theorem cos_sqrt_three_lt_one : Real.cos (Real.sqrt 3) < 1 := by
  have hlt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 3 ∈ Set.Icc 0 Real.pi := ⟨hpos.le, by linarith [Real.two_le_pi]⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, by linarith [Real.two_le_pi]⟩
  simpa [Real.cos_zero] using Real.strictAntiOn_cos h0 hs hpos

private theorem scalarCoeff_vecBivecPart (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    scalarCoeff p q (vecBivecPart hpq A) = 0 := by
  rw [vecBivecPart_def, vecPart_def, bivecPart_def]
  simp only [map_add, map_smul, smul_eq_mul, scalarCoeff_e₁, scalarCoeff_e₂, scalarCoeff_e₃,
    scalarCoeff_e₁₂, scalarCoeff_e₁₃, scalarCoeff_e₂₃, mul_zero, add_zero]

/-- Case-1 counterexample in `Cl(3, 0)` to Eq. `entangleCL03`: `A = e₁ + 2 e₁₂` satisfies
`ba ∧ 𝒜 = 0` and `ba² > 𝒜²` (`1 > -4`), yet `exp(A)` is trigonometric (`cos √3`), not
hyperbolic (`cosh r` for any `r : ℝ`). -/
theorem entangleCL03_false_30 (h30 : (3 + 0 : ℕ) = 3 := rfl) :
    let A : CliffordAlgebra (realCliffordForm 3 0) := e₁ h30 + (2 : ℝ) • e₁₂ h30
    trivecWedgeCoeff h30 A = 0 ∧
      dotScalar 3 0 (bivecPart h30 A) (bivecPart h30 A) <
        dotScalar 3 0 (vecPart h30 A) (vecPart h30 A) ∧
      NormedSpace.exp A =
        Real.cos (Real.sqrt 3) • 1 +
          (Real.sin (Real.sqrt 3) / Real.sqrt 3) • vecBivecPart h30 A ∧
      (∀ r c : ℝ, NormedSpace.exp A ≠ Real.cosh r • 1 + c • vecBivecPart h30 A) := by
  intro A
  have hAe : A = linComb3 h30 0 1 0 0 2 0 0 0 := by dsimp only [A]; rw [linComb3_def]; module
  have hw : trivecWedgeCoeff h30 A = 0 := by rw [hAe, trivecWedgeCoeff_linComb3]; norm_num
  have hba2 : dotScalar 3 0 (vecPart h30 A) (vecPart h30 A) = 1 := by
    rw [hAe, (dotScalar_30_linComb3 h30 0 1 0 0 2 0 0 0).1]; norm_num
  have h𝒜2 : dotScalar 3 0 (bivecPart h30 A) (bivecPart h30 A) = -4 := by
    rw [hAe, (dotScalar_30_linComb3 h30 0 1 0 0 2 0 0 0).2]; norm_num
  have h0 : scalarCoeff 3 0 A = 0 := by rw [hAe, scalarCoeff_linComb3]
  have h123 : trivecCoeff h30 A = 0 := by rw [hAe, trivecCoeff_linComb3]
  have hu : dotScalar 3 0 (vecPart h30 A) (vecPart h30 A) +
      dotScalar 3 0 (bivecPart h30 A) (bivecPart h30 A) = -3 := by linarith
  have hexp : NormedSpace.exp A = Real.cos (Real.sqrt 3) • 1 +
      (Real.sin (Real.sqrt 3) / Real.sqrt 3) • vecBivecPart h30 A := by
    have hbr := (exp30_entangle_sharp h30 (psI_mul_self_30 h30) A hw).1 (by linarith)
    simpa only [hu, h0, h123, Real.exp_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
      add_zero, one_mul, neg_neg] using hbr
  refine ⟨hw, by linarith, hexp, fun r c heq ↦ ?_⟩
  have hs := congrArg (scalarCoeff 3 0) heq
  rw [hexp] at hs
  simp only [map_add, map_smul, scalarCoeff_one, scalarCoeff_vecBivecPart, smul_eq_mul, mul_one,
    mul_zero, add_zero] at hs
  have hge : 1 ≤ Real.cosh r := one_le_cosh_real r
  linarith [cos_sqrt_three_lt_one]

/-- Case-1 counterexample in `Cl(1, 2)` to Eq. `entangleCL03` (`A = e₂`): `ba ∧ 𝒜 = 0` and
`ba² < 𝒜²` (`-1 < 0`), yet the Euclidean radicand `|𝒜|² - |ba|² = -1 < 0` has no real square
root (`d² ≠ |𝒜|² - |ba|²` for all `d : ℝ`), while `exp(e₂) = cos 1 + sin 1 · e₂`. -/
theorem entangleCL03_false_12 (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    let A : CliffordAlgebra (realCliffordForm 1 2) := e₂ h12
    let rad : ℝ :=
      (bivecCoord₁₂ h12 A ^ 2 + bivecCoord₁₃ h12 A ^ 2 + bivecCoord₂₃ h12 A ^ 2) -
        (vecCoeff h12 0 A ^ 2 + vecCoeff h12 1 A ^ 2 + vecCoeff h12 2 A ^ 2)
    trivecWedgeCoeff h12 A = 0 ∧
      dotScalar 1 2 (vecPart h12 A) (vecPart h12 A) <
        dotScalar 1 2 (bivecPart h12 A) (bivecPart h12 A) ∧
      NormedSpace.exp A = Real.cos 1 • 1 + Real.sin 1 • vecBivecPart h12 A ∧
      rad < 0 ∧
      (∀ d : ℝ, d ^ 2 ≠ rad) := by
  intro A rad
  have hAe : A = linComb3 h12 0 0 1 0 0 0 0 0 := by dsimp only [A]; rw [linComb3_def]; module
  have hw : trivecWedgeCoeff h12 A = 0 := by rw [hAe, trivecWedgeCoeff_linComb3]; norm_num
  have hba2 : dotScalar 1 2 (vecPart h12 A) (vecPart h12 A) = -1 := by
    rw [hAe, (dotScalar_12_linComb3 h12 0 0 1 0 0 0 0 0).1]; norm_num
  have h𝒜2 : dotScalar 1 2 (bivecPart h12 A) (bivecPart h12 A) = 0 := by
    rw [hAe, (dotScalar_12_linComb3 h12 0 0 1 0 0 0 0 0).2]; norm_num
  have h0 : scalarCoeff 1 2 A = 0 := by rw [hAe, scalarCoeff_linComb3]
  have h123 : trivecCoeff h12 A = 0 := by rw [hAe, trivecCoeff_linComb3]
  have hrad : rad = -1 := by
    dsimp only [rad]
    rw [hAe]
    obtain ⟨hv1, hv2, hv3⟩ := vecCoeff_linComb3 h12 0 0 1 0 0 0 0 0
    obtain ⟨hb12, hb13, hb23⟩ := bivecCoord_linComb3 h12 0 0 1 0 0 0 0 0
    rw [hv1, hv2, hv3, hb12, hb13, hb23]
    norm_num
  have hu : dotScalar 1 2 (vecPart h12 A) (vecPart h12 A) +
      dotScalar 1 2 (bivecPart h12 A) (bivecPart h12 A) = -1 := by linarith
  have hexp : NormedSpace.exp A = Real.cos 1 • 1 + Real.sin 1 • vecBivecPart h12 A := by
    have hbr := (exp30_entangle_sharp h12 (psI_mul_self_12 h12) A hw).1 (by linarith)
    simpa only [hu, h0, h123, Real.exp_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
      add_zero, one_mul, neg_neg, Real.sqrt_one, div_one] using hbr
  refine ⟨hw, by linarith, hexp, by linarith, fun d hd ↦ ?_⟩
  linarith [sq_nonneg d]

/-- Second `Cl(1, 2)` counterexample to Eq. `entangleCL03` (`A = -e₁ + 2 e₁₂`): `ba ∧ 𝒜 = 0`
and `ba² < 𝒜²` (`1 < 4`), yet `exp(A)` is hyperbolic (`cosh √5`), not trigonometric. -/
theorem entangleCL03_false_12_example3 (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    let A : CliffordAlgebra (realCliffordForm 1 2) := -e₁ h12 + (2 : ℝ) • e₁₂ h12
    trivecWedgeCoeff h12 A = 0 ∧
      dotScalar 1 2 (vecPart h12 A) (vecPart h12 A) <
        dotScalar 1 2 (bivecPart h12 A) (bivecPart h12 A) ∧
      NormedSpace.exp A =
        Real.cosh (Real.sqrt 5) • 1 +
          (Real.sinh (Real.sqrt 5) / Real.sqrt 5) • vecBivecPart h12 A ∧
      (∀ r c : ℝ, NormedSpace.exp A ≠ Real.cos r • 1 + c • vecBivecPart h12 A) := by
  intro A
  have hAe : A = linComb3 h12 0 (-1) 0 0 2 0 0 0 := by dsimp only [A]; rw [linComb3_def]; module
  have hw : trivecWedgeCoeff h12 A = 0 := by rw [hAe, trivecWedgeCoeff_linComb3]; norm_num
  have hba2 : dotScalar 1 2 (vecPart h12 A) (vecPart h12 A) = 1 := by
    rw [hAe, (dotScalar_12_linComb3 h12 0 (-1) 0 0 2 0 0 0).1]; norm_num
  have h𝒜2 : dotScalar 1 2 (bivecPart h12 A) (bivecPart h12 A) = 4 := by
    rw [hAe, (dotScalar_12_linComb3 h12 0 (-1) 0 0 2 0 0 0).2]; norm_num
  have h0 : scalarCoeff 1 2 A = 0 := by rw [hAe, scalarCoeff_linComb3]
  have h123 : trivecCoeff h12 A = 0 := by rw [hAe, trivecCoeff_linComb3]
  have hu : dotScalar 1 2 (vecPart h12 A) (vecPart h12 A) +
      dotScalar 1 2 (bivecPart h12 A) (bivecPart h12 A) = 5 := by linarith
  have hexp : NormedSpace.exp A = Real.cosh (Real.sqrt 5) • 1 +
      (Real.sinh (Real.sqrt 5) / Real.sqrt 5) • vecBivecPart h12 A := by
    have hbr := (exp30_entangle_sharp h12 (psI_mul_self_12 h12) A hw).2.1 (by linarith)
    simpa only [hu, h0, h123, Real.exp_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
      add_zero, one_mul] using hbr
  refine ⟨hw, by linarith, hexp, fun r c heq ↦ ?_⟩
  have hs := congrArg (scalarCoeff 1 2) heq
  rw [hexp] at hs
  simp only [map_add, map_smul, scalarCoeff_one, scalarCoeff_vecBivecPart, smul_eq_mul, mul_one,
    mul_zero, add_zero] at hs
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hexp1 := Real.add_one_lt_exp hpos.ne'
  have hsq : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexp2 : 0 < Real.exp (-Real.sqrt 5) := Real.exp_pos _
  have hcosh5 : 1 < Real.cosh (Real.sqrt 5) := by rw [Real.cosh_eq]; linarith
  have hle : Real.cos r ≤ 1 := Real.cos_le_one r
  linarith

end DisentanglementErratum

section WorkedExamples

/-- Multivector of Example 2 in `Cl(3, 0)`:
`-8 - 6 e₂ - 9 e₃ + 5 e₁₂ - 5 e₁₃ + 6 e₂₃ - 4 e₁₂₃`. -/
noncomputable def ex2MV (h30 : (3 + 0 : ℕ) = 3 := rfl) :
    CliffordAlgebra (realCliffordForm 3 0) :=
  (-8 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) - (6 : ℝ) • e₂ h30 -
    (9 : ℝ) • e₃ h30 + (5 : ℝ) • e₁₂ h30 - (5 : ℝ) • e₁₃ h30 + (6 : ℝ) • e₂₃ h30 -
    (4 : ℝ) • psI h30

theorem ex2MV_def (h30 : (3 + 0 : ℕ) = 3 := rfl) :
    ex2MV h30 =
      (-8 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) - (6 : ℝ) • e₂ h30 -
        (9 : ℝ) • e₃ h30 + (5 : ℝ) • e₁₂ h30 - (5 : ℝ) • e₁₃ h30 + (6 : ℝ) • e₂₃ h30 -
        (4 : ℝ) • psI h30 := (rfl)

private theorem ex2MV_eq_linComb3 (h30 : (3 + 0 : ℕ) = 3 := rfl) :
    ex2MV h30 = linComb3 h30 (-8) 0 (-6) (-9) 5 (-5) 6 (-4) := by
  rw [ex2MV_def, linComb3_def]; module

/-- Parameter verification for Example 2 in `Cl(3, 0)`:
`u = 31`, `2 * w = -150`, `a₊ = √((31 + √23461) / 2)`,
`a₋ = -75 √(2 / (31 + √23461))`, and `a₊² + a₋² = √23461`. -/
theorem ex2MV_params (h30 : (3 + 0 : ℕ) = 3 := rfl) :
    dotScalar 3 0 (vecPart h30 (ex2MV h30)) (vecPart h30 (ex2MV h30)) +
        dotScalar 3 0 (bivecPart h30 (ex2MV h30)) (bivecPart h30 (ex2MV h30)) = 31 ∧
      2 * trivecWedgeCoeff h30 (ex2MV h30) = -150 ∧
      aPlus30 h30 (ex2MV h30) = Real.sqrt ((31 + Real.sqrt 23461) / 2) ∧
      aMinus30 h30 (ex2MV h30) = -75 * Real.sqrt (2 / (31 + Real.sqrt 23461)) ∧
      aPlus30 h30 (ex2MV h30) ^ 2 + aMinus30 h30 (ex2MV h30) ^ 2 = Real.sqrt 23461 := by
  have hu : dotScalar 3 0 (vecPart h30 (ex2MV h30)) (vecPart h30 (ex2MV h30)) +
      dotScalar 3 0 (bivecPart h30 (ex2MV h30)) (bivecPart h30 (ex2MV h30)) = 31 := by
    rw [ex2MV_eq_linComb3 h30, (dotScalar_30_linComb3 h30 (-8) 0 (-6) (-9) 5 (-5) 6 (-4)).1,
      (dotScalar_30_linComb3 h30 (-8) 0 (-6) (-9) 5 (-5) 6 (-4)).2]
    norm_num
  have hw : trivecWedgeCoeff h30 (ex2MV h30) = -75 := by
    rw [ex2MV_eq_linComb3 h30, trivecWedgeCoeff_linComb3]; norm_num
  have hwne : trivecWedgeCoeff h30 (ex2MV h30) ≠ 0 := by rw [hw]; norm_num
  have hsq_val : (31 : ℝ) ^ 2 + 4 * (-75) ^ 2 = 23461 := by norm_num
  have hDpos : 0 < 31 + Real.sqrt 23461 := by positivity
  have hap : aPlus30 h30 (ex2MV h30) = Real.sqrt ((31 + Real.sqrt 23461) / 2) := by
    rw [aPlus30_of_wedge_ne h30 _ hwne, hu, hw, hsq_val, Real.sqrt_div hDpos.le]
  have ham : aMinus30 h30 (ex2MV h30) = -75 * Real.sqrt (2 / (31 + Real.sqrt 23461)) := by
    rw [aMinus30_of_wedge_ne h30 _ hwne, hu, hw, hsq_val, Real.sqrt_div (by norm_num)]
    have hR2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hRD : Real.sqrt (31 + Real.sqrt 23461) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
    field_simp [hR2, hRD]
    rw [Real.sq_sqrt (by norm_num)]
  have hsum : aPlus30 h30 (ex2MV h30) ^ 2 + aMinus30 h30 (ex2MV h30) ^ 2 = Real.sqrt 23461 := by
    rw [aPlus30_sq_add_aMinus30_sq, hu, hw, hsq_val]
  exact ⟨hu, by rw [hw]; norm_num, hap, ham, hsum⟩

/-- Exact numerical evaluation of `exp(ex2MV)` in `Cl(3, 0)` (Eq. `example2`). -/
theorem exp_ex2MV (h30 : (3 + 0 : ℕ) = 3 := rfl) :
    let am := (75 : ℝ) * Real.sqrt (2 / (31 + Real.sqrt 23461))
    let ap := Real.sqrt ((31 + Real.sqrt 23461) / 2)
    let X := -(6 : ℝ) • e₂ h30 - (9 : ℝ) • e₃ h30 + (5 : ℝ) • e₁₂ h30 -
      (5 : ℝ) • e₁₃ h30 + (6 : ℝ) • e₂₃ h30
    NormedSpace.exp (ex2MV h30) =
      (Real.exp 8)⁻¹ • ((Real.cos 4 • 1 - Real.sin 4 • psI h30) *
        ((Real.cos am * Real.cosh ap) • 1 - (Real.sin am * Real.sinh ap) • psI h30 +
          (Real.sqrt 23461)⁻¹ •
            (((-am) • X + ap • (X * psI h30)) *
              ((-Real.sin am * Real.cosh ap) • 1 -
                (Real.cos am * Real.sinh ap) • psI h30)))) := by
  intro am ap X
  obtain ⟨_, _, hap, ham, hsum⟩ := ex2MV_params h30
  have hdet : aPlus30 h30 (ex2MV h30) ^ 2 + aMinus30 h30 (ex2MV h30) ^ 2 ≠ 0 := by
    rw [hsum]; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h0 : scalarCoeff 3 0 (ex2MV h30) = -8 := by
    rw [ex2MV_eq_linComb3 h30, scalarCoeff_linComb3]
  have h123 : trivecCoeff h30 (ex2MV h30) = -4 := by
    rw [ex2MV_eq_linComb3 h30, trivecCoeff_linComb3]
  have hvb : vecBivecPart h30 (ex2MV h30) = X := by
    rw [ex2MV_eq_linComb3 h30, vecBivecPart_linComb3]; dsimp only [X]; module
  have ham_eq : aMinus30 h30 (ex2MV h30) = -am := by rw [ham]; dsimp only [am]; ring
  have hcomm_part :
      (((Real.cosh ap * Real.sin (-am)) • 1 - (Real.cos (-am) * Real.sinh ap) • psI h30) *
        ((-am) • X + ap • (psI h30 * X))) =
      (((-am) • X + ap • (X * psI h30)) *
        ((-Real.sin am * Real.cosh ap) • 1 - (Real.cos am * Real.sinh ap) • psI h30)) := by
    rw [Real.sin_neg, Real.cos_neg, (commute_psI h30 X).eq,
      show Real.cosh ap * -Real.sin am = -Real.sin am * Real.cosh ap by ring]
    set C := (-Real.sin am * Real.cosh ap) • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
      (Real.cos am * Real.sinh ap) • psI h30
    set Y := (-am) • X + ap • (X * psI h30)
    have hCcomm : Commute C Y := by
      dsimp only [C]
      exact ((Commute.one_left Y).smul_left _).sub_left ((commute_psI h30 Y).smul_left _)
    exact hCcomm.eq
  have hexp := exp30_eq_of_sum_sq_ne_zero h30 (psI_mul_self_30 h30) (ex2MV h30) hdet
  rw [hexp, h0, h123, Real.exp_neg, hsum, hap, ham_eq, hvb, hcomm_part,
    Real.cos_neg, Real.sin_neg, neg_smul, ← sub_eq_add_neg,
    Real.cos_neg, Real.sin_neg, neg_mul, neg_smul, ← sub_eq_add_neg]

/-- Multivector of Example 3 in `Cl(1, 2)`: `3 - e₁ + 2 e₁₂`. -/
noncomputable def ex3MV (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    CliffordAlgebra (realCliffordForm 1 2) :=
  (3 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 1 2)) - e₁ h12 + (2 : ℝ) • e₁₂ h12

theorem ex3MV_def (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    ex3MV h12 =
      (3 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 1 2)) - e₁ h12 + (2 : ℝ) • e₁₂ h12 :=
  (rfl)

private theorem ex3MV_eq_linComb3 (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    ex3MV h12 = linComb3 h12 3 (-1) 0 0 2 0 0 0 := by
  rw [ex3MV_def, linComb3_def]; module

/-- Parameter verification for Example 3 in `Cl(1, 2)`:
`w = 0`, `u = 5`, `a₊ = √5`, and `a₋ = 0`. -/
theorem ex3MV_params (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    trivecWedgeCoeff h12 (ex3MV h12) = 0 ∧
      dotScalar 1 2 (vecPart h12 (ex3MV h12)) (vecPart h12 (ex3MV h12)) +
        dotScalar 1 2 (bivecPart h12 (ex3MV h12)) (bivecPart h12 (ex3MV h12)) = 5 ∧
      aPlus30 h12 (ex3MV h12) = Real.sqrt 5 ∧
      aMinus30 h12 (ex3MV h12) = 0 := by
  have hw : trivecWedgeCoeff h12 (ex3MV h12) = 0 := by
    rw [ex3MV_eq_linComb3 h12, trivecWedgeCoeff_linComb3]; norm_num
  have hu : dotScalar 1 2 (vecPart h12 (ex3MV h12)) (vecPart h12 (ex3MV h12)) +
      dotScalar 1 2 (bivecPart h12 (ex3MV h12)) (bivecPart h12 (ex3MV h12)) = 5 := by
    rw [ex3MV_eq_linComb3 h12, (dotScalar_12_linComb3 h12 3 (-1) 0 0 2 0 0 0).1,
      (dotScalar_12_linComb3 h12 3 (-1) 0 0 2 0 0 0).2]
    norm_num
  have hap : aPlus30 h12 (ex3MV h12) = Real.sqrt 5 := by
    rw [aPlus30_of_wedge_eq_zero h12 _ hw, hu]
    simp only [show (0 : ℝ) < 5 by norm_num, ↓reduceIte]
  have ham : aMinus30 h12 (ex3MV h12) = 0 := by
    rw [aMinus30_of_wedge_eq_zero h12 _ hw, hu]
    exact ite_eq_right_iff.mpr fun h ↦ by linarith
  exact ⟨hw, hu, hap, ham⟩

/-- Exact evaluation of `exp(ex3MV)` in `Cl(1, 2)` (Example 3). -/
theorem exp_ex3MV (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    NormedSpace.exp (ex3MV h12) =
      Real.exp 3 •
        (Real.cosh (Real.sqrt 5) • 1 +
          (Real.sinh (Real.sqrt 5) / Real.sqrt 5) • (-e₁ h12 + (2 : ℝ) • e₁₂ h12)) := by
  obtain ⟨hw, hu, _, _⟩ := ex3MV_params h12
  have h0 : scalarCoeff 1 2 (ex3MV h12) = 3 := by
    rw [ex3MV_eq_linComb3 h12, scalarCoeff_linComb3]
  have h123 : trivecCoeff h12 (ex3MV h12) = 0 := by
    rw [ex3MV_eq_linComb3 h12, trivecCoeff_linComb3]
  have hvb : vecBivecPart h12 (ex3MV h12) = -e₁ h12 + (2 : ℝ) • e₁₂ h12 := by
    rw [ex3MV_eq_linComb3 h12, vecBivecPart_linComb3]; module
  have hbr := (exp30_entangle_sharp h12 (psI_mul_self_12 h12) (ex3MV h12) hw).2.1 (by linarith)
  simpa only [hu, h0, h123, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
    smul_mul_assoc, one_mul, hvb] using hbr

end WorkedExamples

end Papers.arxiv_2108_01371
