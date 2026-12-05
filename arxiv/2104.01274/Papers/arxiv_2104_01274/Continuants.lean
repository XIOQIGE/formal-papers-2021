module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian H. A. Streib,
   "Minimal Presentation of PSL(2, Z) Using Continuant Matrices with Integer Coefficients",
   arXiv:2104.01274 (v1), https://arxiv.org/abs/2104.01274. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Continuant Matrices, Quiddity Cycles, and Surgery Operations

This module formalizes Section 2.1 ("Continuant Matrices and Quiddity Cycles") and Section 2.2
("Surgery Operations") of Christian H. A. Streib, *Minimal Presentation of $PSL(2,\Z)$ Using
Continuant Matrices with Integer Coefficients* (`arXiv:2104.01274v1`). All declarations reside in
`namespace Papers.arxiv_2104_01274` (names below are given relative to that namespace).

## Main declarations

* `Matrix.singleContinuant`, `Matrix.continuant`: elementary `2 × 2` continuant matrix
  `M(c) = [[c, -1], [1, 0]]` and ordered continuant product `M(c₁, …, cₙ)` over a ring,
  together with determinant-one, left-multiplication recurrence (`Matrix.singleContinuant_mul`),
  and list concatenation APIs.
* `Matrix.SpecialLinearGroup.singleContinuant`, `Matrix.SpecialLinearGroup.continuant`:
  `SL(2, R)` lifts of continuant matrices, inverse formulas, special identities (`[0, 0]`,
  `[1, 1, 1]`, `[c, 0, -c, 0]`), and `SL(2, ℤ)` identifications with `ModularGroup.S` and
  `ModularGroup.T`.
* `Matrix.ProjectiveSpecialLinearGroup.singleContinuant`,
  `Matrix.ProjectiveSpecialLinearGroup.continuant`: `PSL(2, R)` classes of continuants and
  quotient identities.
* `Matrix.continuant_example_three_five_neg_two`: explicit evaluation `M(3, 5, -2)`.
* `Matrix.IsQuiddityCycleWithSign`, `Matrix.IsQuiddityCycle`,
  `Matrix.IsQuiddityCycleWithSign.sign_unique`, `Matrix.isQuiddityCycle_iff_continuant_eq_one`,
  `Matrix.isQuiddityCycleWithSign_example`: quiddity cycles with sign `ε ∈ {±1}`, characterization
  as nonempty sequences representing `1` in `PSL(2, ℤ)`, and the example `[1, 3, 1, 2, 2]`.
* `Matrix.continuant_append_pair_eq_add_one`, `Matrix.continuant_append_pair_eq_neg_sub_one`,
  `Matrix.continuant_append_zero_shift`, `Matrix.continuant_append_zero_collapse` (and `SL`/`PSL`
  counterparts): the three basic continuant matrix identities over arbitrary rings.
* `Matrix.IsQuiddityCycleWithSign.rotate`, `Matrix.isQuiddityCycleWithSign_iff_of_isRotated`,
  `Matrix.isQuiddityCycle_iff_of_isRotated`: cyclic-permutation invariance of quiddity cycles.
* `Matrix.surgeryOne`, `Matrix.surgeryNegOne`, `Matrix.surgeryZero`: surgery reductions on
  sequences of length `≥ 3` at interior and boundary indices, preserving quiddity cycles with
  exact length and sign laws (and preserving `PSL(2, ℤ)` continuant at interior indices).
* `Matrix.invSurgeryOne`, `Matrix.invSurgeryNegOne`, `Matrix.invSurgeryZeroSub`,
  `Matrix.invSurgeryZeroAdd`: inverse surgery expansions preserving `PSL(2, ℤ)` continuants and
  quiddity cycles, together with explicit left/right inverse theorems.

## Source correspondence

From `01_ordner/01_Continuants.tex` (``,
``):

* Definition 2.1 (``): `Matrix.singleContinuant`, `Matrix.continuant`,
  `Matrix.SpecialLinearGroup.singleContinuant`, `Matrix.SpecialLinearGroup.continuant`,
  `Matrix.ProjectiveSpecialLinearGroup.singleContinuant`,
  `Matrix.ProjectiveSpecialLinearGroup.continuant`.
* Example 2.2: `Matrix.continuant_example_three_five_neg_two`.
* Definition 2.3 (``): `Matrix.IsQuiddityCycleWithSign`, `Matrix.IsQuiddityCycle`,
  `Matrix.IsQuiddityCycleWithSign.sign_unique`, `Matrix.isQuiddityCycle_iff_continuant_eq_one`.
* Example 2.4 (``): `Matrix.isQuiddityCycleWithSign_example`.
* Lemma 2.5 (``, ``–``):
  `Matrix.singleContinuant_mul_singleContinuant_eq_add_one`,
  `Matrix.singleContinuant_mul_singleContinuant_eq_neg_sub_one`,
  `Matrix.singleContinuant_mul_zero_mul`, `Matrix.singleContinuant_mul_zero_mul_shift`, and the
  `Matrix`, `SpecialLinearGroup`, and `ProjectiveSpecialLinearGroup` list identities.
* Lemma 2.6 (``): `Matrix.IsQuiddityCycleWithSign.rotate`,
  `Matrix.isQuiddityCycleWithSign_iff_of_isRotated`, `Matrix.isQuiddityCycle_iff_of_isRotated`.
* Lemma 2.7 (``, ``–``):
  `Matrix.surgeryOne`, `Matrix.surgeryNegOne`, `Matrix.surgeryZero`,
  `Matrix.IsQuiddityCycleWithSign.surgeryOne`, `Matrix.IsQuiddityCycleWithSign.surgeryNegOne`,
  `Matrix.IsQuiddityCycleWithSign.surgeryZero`.
* Item 2.8 (``, ``–``):
  `Matrix.invSurgeryOne`, `Matrix.invSurgeryNegOne`, `Matrix.invSurgeryZeroSub`,
  `Matrix.invSurgeryZeroAdd`, `Matrix.invSurgeryZeroAdd_sub_eq_invSurgeryZeroSub`, and the
  corresponding continuant preservation, sign, and left/right inverse theorems.

## Formalization Notes

None.
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2104_01274.Matrix

open _root_.Matrix

private lemma mul_of_fin_two {R : Type*} [NonUnitalNonAssocSemiring R]
    (a b c d e f g h : R) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![e, f], ![g, h]] =
      Matrix.of ![![a * e + b * g, a * f + b * h], ![c * e + d * g, c * f + d * h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Elementary and List Continuant Matrices -/

section SingleContinuant

variable {R : Type*} [Zero R] [One R] [Neg R]

/-- The elementary `2 × 2` continuant matrix `[[c, -1], [1, 0]]`. -/
def singleContinuant (c : R) : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![c, -1], ![1, 0]]

/-- Defining formula for `Matrix.singleContinuant`. -/
theorem singleContinuant_def (c : R) :
    singleContinuant c = Matrix.of ![![c, -1], ![1, 0]] := by rfl
/-- The `(0, 0)` entry of `singleContinuant c` is `c`. -/
@[simp, grind =] theorem singleContinuant_apply_zero_zero (c : R) :
    singleContinuant c 0 0 = c := by rfl
/-- The `(0, 1)` entry of `singleContinuant c` is `-1`. -/
@[simp, grind =] theorem singleContinuant_apply_zero_one (c : R) :
    singleContinuant c 0 1 = -1 := by rfl
/-- The `(1, 0)` entry of `singleContinuant c` is `1`. -/
@[simp, grind =] theorem singleContinuant_apply_one_zero (c : R) :
    singleContinuant c 1 0 = 1 := by rfl
/-- The `(1, 1)` entry of `singleContinuant c` is `0`. -/
@[simp, grind =] theorem singleContinuant_apply_one_one (c : R) :
    singleContinuant c 1 1 = 0 := by rfl

end SingleContinuant

/-- Every elementary continuant matrix over a commutative ring has determinant `1`. -/
@[simp] theorem det_singleContinuant {R : Type*} [CommRing R] (c : R) :
    (singleContinuant c).det = 1 := by rw [Matrix.det_fin_two]; simp

section ContinuantList

variable {R : Type*} [Ring R]

/-- The continuant matrix `M(c₁, …, cₙ) = M(c₁) ⋯ M(cₙ)` associated to a list of entries
over a ring `R`. -/
def continuant (c : List R) : Matrix (Fin 2) (Fin 2) R := (c.map singleContinuant).prod
/-- Defining ordered-product formula for `Matrix.continuant`. -/
theorem continuant_def (c : List R) : continuant c = (c.map singleContinuant).prod := by rfl
/-- The continuant matrix of the empty list is the identity matrix. -/
@[simp, grind =] theorem continuant_nil : continuant ([] : List R) = 1 := by rfl
/-- Cons recurrence `continuant (a :: c) = singleContinuant a * continuant c`. -/
@[simp, grind =] theorem continuant_cons (a : R) (c : List R) :
    continuant (a :: c) = singleContinuant a * continuant c := by simp [continuant]
/-- Continuant matrix of a singleton list `[a]`. -/
@[grind =] theorem continuant_singleton (a : R) : continuant [a] = singleContinuant a := by simp
/-- Multiplicativity of `Matrix.continuant` under list concatenation. -/
@[simp, grind =] theorem continuant_append (c₁ c₂ : List R) :
    continuant (c₁ ++ c₂) = continuant c₁ * continuant c₂ := by simp [continuant, List.prod_append]

/-- Left-multiplication recurrence by an elementary continuant matrix `singleContinuant c`. -/
theorem singleContinuant_mul (c : R) (A : Matrix (Fin 2) (Fin 2) R) :
    singleContinuant c * A =
      Matrix.of ![![c * A 0 0 - A 1 0, c * A 0 1 - A 1 1], ![A 0 0, A 0 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

end ContinuantList

/-- Every continuant matrix over a commutative ring has determinant `1`. -/
@[simp] theorem det_continuant {R : Type*} [CommRing R] (c : List R) : (continuant c).det = 1 := by
  induction c with
  | nil => simp
  | cons a rest ih => simp [Matrix.det_mul, ih]

/-- Explicit evaluation of `continuant [3, 5, -2]` over `ℤ`. -/
theorem continuant_example_three_five_neg_two :
    continuant ([3, 5, -2] : List ℤ) = Matrix.of ![![-31, -14], ![-11, -5]] := by
  simp only [continuant_cons, continuant_nil, mul_one, singleContinuant_def, mul_of_fin_two]
  norm_num

/-! ### Continuant Matrices in `SL(2, R)` and `PSL(2, R)` -/

namespace SpecialLinearGroup
open _root_.Matrix.SpecialLinearGroup
section CommRing
variable {R : Type*} [CommRing R]

/-- The elementary continuant matrix `[[c, -1], [1, 0]]` as an element of `SL(2, R)`. -/
def singleContinuant (c : R) : SL(2, R) :=
  ⟨Matrix.singleContinuant c, Matrix.det_singleContinuant c⟩
/-- Defining formula for `Matrix.SpecialLinearGroup.singleContinuant`. -/
theorem singleContinuant_def (c : R) :
    singleContinuant c = ⟨Matrix.singleContinuant c, Matrix.det_singleContinuant c⟩ := by rfl
/-- Coercing `SpecialLinearGroup.singleContinuant c` to a matrix recovers
`Matrix.singleContinuant c`. -/
@[simp, grind =] theorem coe_singleContinuant (c : R) :
    ((singleContinuant c : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.singleContinuant c := by rfl
/-- The continuant product `(c.map singleContinuant).prod` in `SL(2, R)`. -/
def continuant (c : List R) : SL(2, R) := (c.map singleContinuant).prod
/-- Defining ordered-product formula for `Matrix.SpecialLinearGroup.continuant`. -/
theorem continuant_def (c : List R) : continuant c = (c.map singleContinuant).prod := by rfl
/-- The `SL(2, R)` continuant of the empty list is `1`. -/
@[simp, grind =] theorem continuant_nil : continuant ([] : List R) = 1 := by rfl
/-- Cons recurrence for `SpecialLinearGroup.continuant`. -/
@[simp, grind =] theorem continuant_cons (a : R) (c : List R) :
    continuant (a :: c) = singleContinuant a * continuant c := by simp [continuant]
/-- `SL(2, R)` continuant of a singleton list `[a]`. -/
@[grind =] theorem continuant_singleton (a : R) : continuant [a] = singleContinuant a := by simp
/-- Multiplicativity of `SpecialLinearGroup.continuant` under list concatenation. -/
@[simp, grind =] theorem continuant_append (c₁ c₂ : List R) :
    continuant (c₁ ++ c₂) = continuant c₁ * continuant c₂ := by simp [continuant, List.prod_append]
/-- Coercing `SpecialLinearGroup.continuant c` to a matrix recovers `Matrix.continuant c`. -/
@[simp, grind =] theorem coe_continuant (c : List R) :
    ((continuant c : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = Matrix.continuant c := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    rw [continuant_cons, coe_mul, coe_singleContinuant, ih, Matrix.continuant_cons]

/-- Explicit matrix entries of `(singleContinuant c)⁻¹` in `SL(2, R)`. -/
theorem singleContinuant_inv_coe (c : R) :
    (((singleContinuant c)⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![0, 1], ![-1, c]] := by
  rw [coe_inv, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit continuant expression `(singleContinuant c)⁻¹ = continuant [0, -c, 0]` in `SL(2, R)`.
-/
theorem singleContinuant_inv_eq_continuant (c : R) :
    (singleContinuant c)⁻¹ = continuant [0, -c, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- In `SL(2, R)`, `continuant [0, 0] = -1`. -/
theorem continuant_zero_zero : continuant ([0, 0] : List R) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- In `SL(2, R)`, `continuant [1, 1, 1] = -1`. -/
theorem continuant_one_one_one : continuant ([1, 1, 1] : List R) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- In `SL(2, R)`, `continuant [c, 0, -c, 0] = 1` for every `c : R`. -/
theorem continuant_quad_zero (c : R) : continuant [c, 0, -c, 0] = 1 := by
  rw [show ([c, 0, -c, 0] : List R) = [c] ++ [0, -c, 0] from rfl, continuant_append,
    continuant_singleton, ← singleContinuant_inv_eq_continuant, mul_inv_cancel]

end CommRing

section Int

/-- In `SL(2, ℤ)`, `singleContinuant 0` equals `ModularGroup.S`. -/
theorem singleContinuant_zero : singleContinuant (0 : ℤ) = ModularGroup.S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- In `SL(2, ℤ)`, `singleContinuant c = ModularGroup.T ^ c * ModularGroup.S`. -/
theorem singleContinuant_eq_T_zpow_mul_S (c : ℤ) :
    singleContinuant c = ModularGroup.T ^ c * ModularGroup.S := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

/-- In `SL(2, ℤ)`, `(singleContinuant c)⁻¹ = -ModularGroup.S * ModularGroup.T ^ (-c)`. -/
theorem singleContinuant_inv_eq_neg_S_mul_T_zpow (c : ℤ) :
    (singleContinuant c)⁻¹ = -ModularGroup.S * ModularGroup.T ^ (-c) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_mul, coe_neg, ModularGroup.coe_T_zpow]

/-- In `SL(2, ℤ)`, `continuant [m, 0] = -ModularGroup.T ^ m`. -/
theorem continuant_pair_zero (m : ℤ) : continuant [m, 0] = -ModularGroup.T ^ m := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_neg, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

/-- In `SL(2, ℤ)`, `continuant [m + 1, 1, 1] = -ModularGroup.T ^ m`. -/
theorem continuant_add_one_one_one (m : ℤ) : continuant [m + 1, 1, 1] = -ModularGroup.T ^ m := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_neg, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

end Int
end SpecialLinearGroup

namespace ProjectiveSpecialLinearGroup
open _root_.Matrix.ProjectiveSpecialLinearGroup
variable {R : Type*} [CommRing R]

/-- The elementary continuant matrix `[[c, -1], [1, 0]]` as an element of `PSL(2, R)`. -/
def singleContinuant (c : R) : PSL(2, R) := (SpecialLinearGroup.singleContinuant c : PSL(2, R))
/-- Defining formula for `Matrix.ProjectiveSpecialLinearGroup.singleContinuant`. -/
theorem singleContinuant_def (c : R) :
    singleContinuant c = (SpecialLinearGroup.singleContinuant c : PSL(2, R)) := by rfl
/-- Quotient projection of `SpecialLinearGroup.singleContinuant c` to `PSL(2, R)`. -/
@[simp, grind =] theorem mk_singleContinuant (c : R) :
    (SpecialLinearGroup.singleContinuant c : PSL(2, R)) = singleContinuant c := by rfl
/-- The continuant product `(c.map singleContinuant).prod` in `PSL(2, R)`. -/
def continuant (c : List R) : PSL(2, R) := (c.map singleContinuant).prod
/-- Defining ordered-product formula for `Matrix.ProjectiveSpecialLinearGroup.continuant`. -/
theorem continuant_def (c : List R) : continuant c = (c.map singleContinuant).prod := by rfl
/-- Quotient projection of `SpecialLinearGroup.continuant c` to `PSL(2, R)`. -/
@[simp, grind =] theorem mk_continuant (c : List R) :
    (SpecialLinearGroup.continuant c : PSL(2, R)) = continuant c := by
  induction c with
  | nil => rfl
  | cons a rest ih => simp [continuant, ih]
/-- The `PSL(2, R)` continuant of the empty list is `1`. -/
@[simp, grind =] theorem continuant_nil : continuant ([] : List R) = 1 := by rfl
/-- Cons recurrence for `ProjectiveSpecialLinearGroup.continuant`. -/
@[simp, grind =] theorem continuant_cons (a : R) (c : List R) :
    continuant (a :: c) = singleContinuant a * continuant c := by simp [continuant]
/-- `PSL(2, R)` continuant of a singleton list `[a]`. -/
@[grind =] theorem continuant_singleton (a : R) : continuant [a] = singleContinuant a := by simp
/-- Multiplicativity of `ProjectiveSpecialLinearGroup.continuant` under list concatenation. -/
@[simp, grind =] theorem continuant_append (c₁ c₂ : List R) :
    continuant (c₁ ++ c₂) = continuant c₁ * continuant c₂ := by simp [continuant, List.prod_append]
/-- In `PSL(2, R)`, `continuant [0, 0] = 1`. -/
theorem continuant_zero_zero : continuant ([0, 0] : List R) = 1 := by
  rw [← mk_continuant, SpecialLinearGroup.continuant_zero_zero, mk_neg, QuotientGroup.mk_one]
/-- In `PSL(2, R)`, `continuant [1, 1, 1] = 1`. -/
theorem continuant_one_one_one : continuant ([1, 1, 1] : List R) = 1 := by
  rw [← mk_continuant, SpecialLinearGroup.continuant_one_one_one, mk_neg, QuotientGroup.mk_one]
/-- In `PSL(2, R)`, `(singleContinuant c)⁻¹ = continuant [0, -c, 0]`. -/
theorem singleContinuant_inv_eq_continuant (c : R) :
    (singleContinuant c)⁻¹ = continuant [0, -c, 0] := by
  rw [← mk_singleContinuant, ← QuotientGroup.mk_inv,
    SpecialLinearGroup.singleContinuant_inv_eq_continuant, mk_continuant]
/-- In `PSL(2, R)`, `continuant [c, 0, -c, 0] = 1` for every `c : R`. -/
theorem continuant_quad_zero (c : R) : continuant [c, 0, -c, 0] = 1 := by
  rw [← mk_continuant, SpecialLinearGroup.continuant_quad_zero, QuotientGroup.mk_one]
/-- In `PSL(2, R)`, `continuant [m + 1, 1, 1] = continuant [m, 0]` over any commutative ring. -/
theorem continuant_add_one_one_one_eq_pair_zero (m : R) :
    continuant [m + 1, 1, 1] = continuant [m, 0] := by
  rw [← mk_continuant, ← mk_continuant]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end ProjectiveSpecialLinearGroup

/-! ### Quiddity Cycles -/

section QuiddityCycle

/-- A nonempty integer list `c` is a **quiddity cycle with sign `ε`** if `ε ∈ {1, -1}` and
`Matrix.continuant c = ε • 1`. -/
def IsQuiddityCycleWithSign (ε : ℤ) (c : List ℤ) : Prop :=
  c ≠ [] ∧ (ε = 1 ∨ ε = -1) ∧ continuant c = ε • (1 : Matrix (Fin 2) (Fin 2) ℤ)

/-- Defining equivalence for `Matrix.IsQuiddityCycleWithSign`. -/
theorem isQuiddityCycleWithSign_def (ε : ℤ) (c : List ℤ) :
    IsQuiddityCycleWithSign ε c ↔
      c ≠ [] ∧ (ε = 1 ∨ ε = -1) ∧ continuant c = ε • (1 : Matrix (Fin 2) (Fin 2) ℤ) := Iff.rfl
/-- Characterization of `Matrix.IsQuiddityCycleWithSign`. -/
@[simp, grind =] theorem isQuiddityCycleWithSign_iff (ε : ℤ) (c : List ℤ) :
    IsQuiddityCycleWithSign ε c ↔
      c ≠ [] ∧ (ε = 1 ∨ ε = -1) ∧ continuant c = ε • (1 : Matrix (Fin 2) (Fin 2) ℤ) := Iff.rfl
/-- A quiddity cycle is nonempty. -/
theorem IsQuiddityCycleWithSign.ne_nil {ε : ℤ} {c : List ℤ}
    (h : IsQuiddityCycleWithSign ε c) : c ≠ [] := h.1
/-- The sign of a quiddity cycle is `1` or `-1`. -/
theorem IsQuiddityCycleWithSign.sign_eq {ε : ℤ} {c : List ℤ}
    (h : IsQuiddityCycleWithSign ε c) : ε = 1 ∨ ε = -1 := h.2.1
/-- The continuant matrix of a quiddity cycle with sign `ε` equals `ε • 1`. -/
theorem IsQuiddityCycleWithSign.continuant_eq {ε : ℤ} {c : List ℤ}
    (h : IsQuiddityCycleWithSign ε c) :
    continuant c = ε • (1 : Matrix (Fin 2) (Fin 2) ℤ) := h.2.2

/-- The sign of a quiddity cycle is unique. -/
theorem IsQuiddityCycleWithSign.sign_unique {ε₁ ε₂ : ℤ} {c : List ℤ}
    (h₁ : IsQuiddityCycleWithSign ε₁ c) (h₂ : IsQuiddityCycleWithSign ε₂ c) : ε₁ = ε₂ := by
  have hmat : ε₁ • (1 : Matrix (Fin 2) (Fin 2) ℤ) = ε₂ • (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
    h₁.continuant_eq.symm.trans h₂.continuant_eq
  simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hmat

/-- Characterization of `IsQuiddityCycleWithSign` in `SL(2, ℤ)`. -/
theorem isQuiddityCycleWithSign_iff_specialLinearGroup (ε : ℤ) (c : List ℤ) :
    IsQuiddityCycleWithSign ε c ↔
      c ≠ [] ∧ ((ε = 1 ∧ SpecialLinearGroup.continuant c = 1) ∨
        (ε = -1 ∧ SpecialLinearGroup.continuant c = -1)) := by
  rw [isQuiddityCycleWithSign_def, ← SpecialLinearGroup.coe_continuant]
  constructor
  · rintro ⟨hne, rfl | rfl, hmat⟩
    · exact ⟨hne, Or.inl ⟨rfl, Subtype.ext (by simpa using hmat)⟩⟩
    · exact ⟨hne, Or.inr ⟨rfl, Subtype.ext (by simpa [SpecialLinearGroup.coe_neg] using hmat)⟩⟩
  · rintro ⟨hne, ⟨rfl, hsl⟩ | ⟨rfl, hsl⟩⟩
    · exact ⟨hne, Or.inl rfl, by simp [hsl]⟩
    · exact ⟨hne, Or.inr rfl, by simp [hsl]⟩

/-- A nonempty integer list `c` is a **quiddity cycle** if there exists `ε ∈ {1, -1}` such that
`Matrix.continuant c = ε • 1`. -/
def IsQuiddityCycle (c : List ℤ) : Prop := ∃ ε, IsQuiddityCycleWithSign ε c
/-- Defining equivalence for `Matrix.IsQuiddityCycle`. -/
theorem isQuiddityCycle_def (c : List ℤ) :
    IsQuiddityCycle c ↔ ∃ ε, IsQuiddityCycleWithSign ε c := Iff.rfl
/-- Characterization of `Matrix.IsQuiddityCycle`. -/
@[simp, grind =] theorem isQuiddityCycle_iff (c : List ℤ) :
    IsQuiddityCycle c ↔ ∃ ε, IsQuiddityCycleWithSign ε c := Iff.rfl
/-- Dropping the sign from `IsQuiddityCycleWithSign ε c` yields `IsQuiddityCycle c`. -/
theorem IsQuiddityCycleWithSign.isQuiddityCycle {ε : ℤ} {c : List ℤ}
    (h : IsQuiddityCycleWithSign ε c) : IsQuiddityCycle c := ⟨ε, h⟩

/-- A nonempty integer list is a quiddity cycle if and only if its `PSL(2, ℤ)` continuant is `1`.
-/
theorem isQuiddityCycle_iff_continuant_eq_one (c : List ℤ) :
    IsQuiddityCycle c ↔ c ≠ [] ∧ ProjectiveSpecialLinearGroup.continuant c = 1 := by
  rw [isQuiddityCycle_def]
  constructor
  · rintro ⟨ε, h⟩
    rw [isQuiddityCycleWithSign_iff_specialLinearGroup] at h
    rcases h with ⟨hne, ⟨rfl, hsl⟩ | ⟨rfl, hsl⟩⟩
    · exact ⟨hne, by rw [← ProjectiveSpecialLinearGroup.mk_continuant, hsl, QuotientGroup.mk_one]⟩
    · exact ⟨hne, by
        rw [← ProjectiveSpecialLinearGroup.mk_continuant, hsl,
          ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]⟩
  · rintro ⟨hne, hpsl⟩
    rw [← ProjectiveSpecialLinearGroup.mk_continuant, QuotientGroup.eq_one_iff,
      SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hpsl
    rcases hpsl with hsl | hsl
    · exact ⟨1, (isQuiddityCycleWithSign_iff_specialLinearGroup 1 c).2 ⟨hne, Or.inl ⟨rfl, hsl⟩⟩⟩
    · exact ⟨-1, (isQuiddityCycleWithSign_iff_specialLinearGroup (-1) c).2
        ⟨hne, Or.inr ⟨rfl, hsl⟩⟩⟩

/-- Concrete quiddity cycle witness `[1, 3, 1, 2, 2]` with sign `-1`. -/
theorem isQuiddityCycleWithSign_example : IsQuiddityCycleWithSign (-1) [1, 3, 1, 2, 2] := by
  refine ⟨List.cons_ne_nil _ _, Or.inr rfl, ?_⟩
  simp only [continuant_cons, continuant_nil, mul_one, singleContinuant_def, mul_of_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

end QuiddityCycle

/-! ### Basic Continuant Identities -/

section IdentitiesRing

variable {R : Type*} [Ring R]

/-- Elementary continuant identity `M(a) M(b) = M(a + 1) M(1) M(b + 1)` over any ring `R`. -/
theorem singleContinuant_mul_singleContinuant_eq_add_one (a b : R) :
    singleContinuant a * singleContinuant b =
      singleContinuant (a + 1) * singleContinuant 1 * singleContinuant (b + 1) := by
  simp only [singleContinuant_def, mul_of_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]; abel

/-- Elementary continuant identity `M(a) M(b) = -M(a - 1) M(-1) M(b - 1)` over any ring `R`. -/
theorem singleContinuant_mul_singleContinuant_eq_neg_sub_one (a b : R) :
    singleContinuant a * singleContinuant b =
      -(singleContinuant (a - 1) * singleContinuant (-1) * singleContinuant (b - 1)) := by
  simp only [singleContinuant_def, mul_of_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add, sub_eq_add_neg]; abel

/-- Elementary zero-collapse identity `M(a) M(0) M(b) = -M(a + b)` over any ring `R`. -/
theorem singleContinuant_mul_zero_mul (a b : R) :
    singleContinuant a * singleContinuant 0 * singleContinuant b = -singleContinuant (a + b) := by
  simp only [singleContinuant_def, mul_of_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Elementary zero-shift identity `M(a) M(0) M(b) = M(a + u) M(0) M(b - u)` over any ring `R`. -/
theorem singleContinuant_mul_zero_mul_shift (a b u : R) :
    singleContinuant a * singleContinuant 0 * singleContinuant b =
      singleContinuant (a + u) * singleContinuant 0 * singleContinuant (b - u) := by
  rw [singleContinuant_mul_zero_mul, singleContinuant_mul_zero_mul,
    show a + u + (b - u) = a + b by abel]

/-- Pair identity `continuant [a, b] = continuant [a + 1, 1, b + 1]` over any ring `R`. -/
theorem continuant_pair_eq_add_one (a b : R) :
    continuant [a, b] = continuant [a + 1, 1, b + 1] := by
  simpa [continuant_cons, continuant_nil, mul_assoc] using
    singleContinuant_mul_singleContinuant_eq_add_one a b

/-- Signed pair identity `continuant [a, b] = -continuant [a - 1, -1, b - 1]` over any ring `R`.
-/
theorem continuant_pair_eq_neg_sub_one (a b : R) :
    continuant [a, b] = -continuant [a - 1, -1, b - 1] := by
  simpa [continuant_cons, continuant_nil, mul_assoc] using
    singleContinuant_mul_singleContinuant_eq_neg_sub_one a b

/-- Signed triple zero-collapse `continuant [a, 0, b] = -continuant [a + b]` over any ring `R`.
-/
theorem continuant_triple_zero (a b : R) : continuant [a, 0, b] = -continuant [a + b] := by
  simpa [continuant_cons, continuant_nil, mul_assoc] using singleContinuant_mul_zero_mul a b

/-- Triple zero-shift `continuant [a, 0, b] = continuant [a + u, 0, b - u]` over any ring `R`.
-/
theorem continuant_triple_zero_shift (a b u : R) :
    continuant [a, 0, b] = continuant [a + u, 0, b - u] := by
  simpa [continuant_cons, continuant_nil, mul_assoc] using
    singleContinuant_mul_zero_mul_shift a b u

/-- List-context identity replacing `[a, b]` by `[a + 1, 1, b + 1]` in `Matrix.continuant`. -/
theorem continuant_append_pair_eq_add_one (u v : List R) (a b : R) :
    continuant (u ++ [a, b] ++ v) = continuant (u ++ [a + 1, 1, b + 1] ++ v) := by
  rw [continuant_append, continuant_append, continuant_pair_eq_add_one, ← continuant_append,
    ← continuant_append]

/-- List-context identity replacing `[a, b]` by `[a - 1, -1, b - 1]` up to sign in
`Matrix.continuant`. -/
theorem continuant_append_pair_eq_neg_sub_one (u v : List R) (a b : R) :
    continuant (u ++ [a, b] ++ v) = -continuant (u ++ [a - 1, -1, b - 1] ++ v) := by
  rw [continuant_append, continuant_append, continuant_pair_eq_neg_sub_one, mul_neg, neg_mul,
    ← continuant_append, ← continuant_append]

/-- List-context identity shifting `[a, 0, b]` to `[a + z, 0, b - z]` in `Matrix.continuant`. -/
theorem continuant_append_zero_shift (u v : List R) (a b z : R) :
    continuant (u ++ [a, 0, b] ++ v) = continuant (u ++ [a + z, 0, b - z] ++ v) := by
  rw [continuant_append, continuant_append, continuant_triple_zero_shift a b z,
    ← continuant_append, ← continuant_append]

/-- List-context identity collapsing `[a, 0, b]` to `[a + b]` up to sign in `Matrix.continuant`.
-/
theorem continuant_append_zero_collapse (u v : List R) (a b : R) :
    continuant (u ++ [a, 0, b] ++ v) = -continuant (u ++ [a + b] ++ v) := by
  rw [continuant_append, continuant_append, continuant_triple_zero, mul_neg, neg_mul,
    ← continuant_append, ← continuant_append]

end IdentitiesRing

namespace SpecialLinearGroup
open _root_.Matrix.SpecialLinearGroup
section Identities
variable {R : Type*} [CommRing R]

/-- Pair identity `continuant [a, b] = continuant [a + 1, 1, b + 1]` in `SL(2, R)`. -/
theorem continuant_pair_eq_add_one (a b : R) : continuant [a, b] = continuant [a + 1, 1, b + 1] :=
  Subtype.ext (by simpa [coe_continuant] using Matrix.continuant_pair_eq_add_one a b)
/-- Signed pair identity `continuant [a, b] = -continuant [a - 1, -1, b - 1]` in `SL(2, R)`. -/
theorem continuant_pair_eq_neg_sub_one (a b : R) :
    continuant [a, b] = -continuant [a - 1, -1, b - 1] :=
  Subtype.ext (by simpa [coe_continuant, coe_neg] using Matrix.continuant_pair_eq_neg_sub_one a b)
/-- Signed triple zero-collapse `continuant [a, 0, b] = -continuant [a + b]` in `SL(2, R)`. -/
theorem continuant_triple_zero (a b : R) : continuant [a, 0, b] = -continuant [a + b] :=
  Subtype.ext (by simpa [coe_continuant, coe_neg] using Matrix.continuant_triple_zero a b)
/-- Triple zero-shift `continuant [a, 0, b] = continuant [a + u, 0, b - u]` in `SL(2, R)`. -/
theorem continuant_triple_zero_shift (a b u : R) :
    continuant [a, 0, b] = continuant [a + u, 0, b - u] :=
  Subtype.ext (by simpa [coe_continuant] using Matrix.continuant_triple_zero_shift a b u)
/-- List-context identity replacing `[a, b]` by `[a + 1, 1, b + 1]` in
`SpecialLinearGroup.continuant`. -/
theorem continuant_append_pair_eq_add_one (u v : List R) (a b : R) :
    continuant (u ++ [a, b] ++ v) = continuant (u ++ [a + 1, 1, b + 1] ++ v) := by
  rw [continuant_append, continuant_append, continuant_pair_eq_add_one, ← continuant_append,
    ← continuant_append]
/-- List-context identity replacing `[a, b]` by `[a - 1, -1, b - 1]` up to sign in
`SpecialLinearGroup.continuant`. -/
theorem continuant_append_pair_eq_neg_sub_one (u v : List R) (a b : R) :
    continuant (u ++ [a, b] ++ v) = -continuant (u ++ [a - 1, -1, b - 1] ++ v) := by
  rw [continuant_append, continuant_append, continuant_pair_eq_neg_sub_one, mul_neg, neg_mul,
    ← continuant_append, ← continuant_append]
/-- List-context identity shifting `[a, 0, b]` to `[a + z, 0, b - z]` in
`SpecialLinearGroup.continuant`. -/
theorem continuant_append_zero_shift (u v : List R) (a b z : R) :
    continuant (u ++ [a, 0, b] ++ v) = continuant (u ++ [a + z, 0, b - z] ++ v) := by
  rw [continuant_append, continuant_append, continuant_triple_zero_shift a b z,
    ← continuant_append, ← continuant_append]
/-- List-context identity collapsing `[a, 0, b]` to `[a + b]` up to sign in
`SpecialLinearGroup.continuant`. -/
theorem continuant_append_zero_collapse (u v : List R) (a b : R) :
    continuant (u ++ [a, 0, b] ++ v) = -continuant (u ++ [a + b] ++ v) := by
  rw [continuant_append, continuant_append, continuant_triple_zero, mul_neg, neg_mul,
    ← continuant_append, ← continuant_append]

end Identities
end SpecialLinearGroup

namespace ProjectiveSpecialLinearGroup
open _root_.Matrix.ProjectiveSpecialLinearGroup
section Identities
variable {R : Type*} [CommRing R]

/-- Pair identity `continuant [a, b] = continuant [a + 1, 1, b + 1]` in `PSL(2, R)`. -/
theorem continuant_pair_eq_add_one (a b : R) :
    continuant [a, b] = continuant [a + 1, 1, b + 1] := by
  rw [← mk_continuant, ← mk_continuant, SpecialLinearGroup.continuant_pair_eq_add_one]

/-- Pair identity `continuant [a, b] = continuant [a - 1, -1, b - 1]` in `PSL(2, R)`. -/
theorem continuant_pair_eq_sub_one (a b : R) :
    continuant [a, b] = continuant [a - 1, -1, b - 1] := by
  rw [← mk_continuant, ← mk_continuant, SpecialLinearGroup.continuant_pair_eq_neg_sub_one, mk_neg]

/-- Triple zero-collapse `continuant [a, 0, b] = continuant [a + b]` in `PSL(2, R)`. -/
theorem continuant_triple_zero (a b : R) : continuant [a, 0, b] = continuant [a + b] := by
  rw [← mk_continuant, ← mk_continuant, SpecialLinearGroup.continuant_triple_zero, mk_neg]

/-- Triple zero-shift `continuant [a, 0, b] = continuant [a + u, 0, b - u]` in `PSL(2, R)`. -/
theorem continuant_triple_zero_shift (a b u : R) :
    continuant [a, 0, b] = continuant [a + u, 0, b - u] := by
  rw [← mk_continuant, ← mk_continuant, SpecialLinearGroup.continuant_triple_zero_shift]

/-- List-context identity replacing `[a, b]` by `[a + 1, 1, b + 1]` in
`ProjectiveSpecialLinearGroup.continuant`. -/
theorem continuant_append_pair_eq_add_one (u v : List R) (a b : R) :
    continuant (u ++ [a, b] ++ v) = continuant (u ++ [a + 1, 1, b + 1] ++ v) := by
  rw [continuant_append, continuant_append, continuant_pair_eq_add_one, ← continuant_append,
    ← continuant_append]

/-- List-context identity replacing `[a, b]` by `[a - 1, -1, b - 1]` in
`ProjectiveSpecialLinearGroup.continuant`. -/
theorem continuant_append_pair_eq_sub_one (u v : List R) (a b : R) :
    continuant (u ++ [a, b] ++ v) = continuant (u ++ [a - 1, -1, b - 1] ++ v) := by
  rw [continuant_append, continuant_append, continuant_pair_eq_sub_one, ← continuant_append,
    ← continuant_append]

/-- List-context identity shifting `[a, 0, b]` to `[a + z, 0, b - z]` in
`ProjectiveSpecialLinearGroup.continuant`. -/
theorem continuant_append_zero_shift (u v : List R) (a b z : R) :
    continuant (u ++ [a, 0, b] ++ v) = continuant (u ++ [a + z, 0, b - z] ++ v) := by
  rw [continuant_append, continuant_append, continuant_triple_zero_shift a b z,
    ← continuant_append, ← continuant_append]

/-- List-context identity collapsing `[a, 0, b]` to `[a + b]` in
`ProjectiveSpecialLinearGroup.continuant`. -/
theorem continuant_append_zero_collapse (u v : List R) (a b : R) :
    continuant (u ++ [a, 0, b] ++ v) = continuant (u ++ [a + b] ++ v) := by
  rw [continuant_append, continuant_append, continuant_triple_zero, ← continuant_append,
    ← continuant_append]

/-- Cyclic swapping of list blocks conjugates the `PSL(2, R)` continuant. -/
theorem continuant_append_comm_conj (u v : List R) :
    continuant (v ++ u) = (continuant u)⁻¹ * continuant (u ++ v) * continuant u := by
  simp [continuant_append]

end Identities

end ProjectiveSpecialLinearGroup

/-! ### Cyclic Invariance of Quiddity Cycles -/

section CyclicInvariance

private lemma isQuiddityCycleWithSign_append_comm {ε : ℤ} {u v : List ℤ}
    (h : IsQuiddityCycleWithSign ε (u ++ v)) : IsQuiddityCycleWithSign ε (v ++ u) := by
  rw [isQuiddityCycleWithSign_iff_specialLinearGroup] at h ⊢
  have hconj : SpecialLinearGroup.continuant (v ++ u) =
      (SpecialLinearGroup.continuant u)⁻¹ * SpecialLinearGroup.continuant (u ++ v) *
        SpecialLinearGroup.continuant u := by
    simp only [SpecialLinearGroup.continuant_append, inv_mul_cancel_left]
  have hne_vu : u ++ v ≠ [] → v ++ u ≠ [] := fun hne heq ↦ by
    rw [List.append_eq_nil_iff] at heq; exact hne (by simp [heq.1, heq.2])
  rcases h with ⟨hne, ⟨rfl, hsl⟩ | ⟨rfl, hsl⟩⟩
  · exact ⟨hne_vu hne, Or.inl ⟨rfl, by rw [hconj, hsl, mul_one, inv_mul_cancel]⟩⟩
  · exact ⟨hne_vu hne, Or.inr ⟨rfl, by rw [hconj, hsl, mul_neg, mul_one, neg_mul, inv_mul_cancel]⟩⟩

/-- Every cyclic rotation `c.rotate k` of a quiddity cycle `c` of sign `ε` is again a quiddity
cycle of the same sign `ε`. -/
theorem IsQuiddityCycleWithSign.rotate {ε : ℤ} {c : List ℤ}
    (h : IsQuiddityCycleWithSign ε c) (k : ℕ) : IsQuiddityCycleWithSign ε (c.rotate k) := by
  rw [List.rotate_eq_drop_append_take_mod]
  apply isQuiddityCycleWithSign_append_comm
  rwa [List.take_append_drop]

/-- Rotating a list preserves the property of being a quiddity cycle with sign `ε`. -/
theorem isQuiddityCycleWithSign_rotate_iff {ε : ℤ} {c : List ℤ} {k : ℕ} :
    IsQuiddityCycleWithSign ε (c.rotate k) ↔ IsQuiddityCycleWithSign ε c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rotate k⟩
  have hrot := h.rotate (c.length - k % c.length)
  rcases eq_or_ne c [] with rfl | hne
  · simp at h
  · have hlt : k % c.length < c.length := Nat.mod_lt k (List.length_pos_of_ne_nil hne)
    rw [List.rotate_rotate, ← List.rotate_mod, ← Nat.mod_add_mod,
      Nat.add_sub_of_le hlt.le, Nat.mod_self, List.rotate_zero] at hrot
    exact hrot

/-- Every cyclic rotation `c.rotate k` of a quiddity cycle `c` is again a quiddity cycle. -/
theorem IsQuiddityCycle.rotate {c : List ℤ} (h : IsQuiddityCycle c) (k : ℕ) :
    IsQuiddityCycle (c.rotate k) :=
  let ⟨ε, hε⟩ := h; ⟨ε, hε.rotate k⟩

/-- Cyclic equivalence preserves `IsQuiddityCycleWithSign ε`. -/
theorem isQuiddityCycleWithSign_iff_of_isRotated {ε : ℤ} {c₁ c₂ : List ℤ}
    (h : List.IsRotated c₁ c₂) :
    IsQuiddityCycleWithSign ε c₁ ↔ IsQuiddityCycleWithSign ε c₂ := by
  obtain ⟨k, rfl⟩ := h; exact isQuiddityCycleWithSign_rotate_iff.symm

/-- Cyclic equivalence preserves `IsQuiddityCycle`. -/
theorem isQuiddityCycle_iff_of_isRotated {c₁ c₂ : List ℤ} (h : List.IsRotated c₁ c₂) :
    IsQuiddityCycle c₁ ↔ IsQuiddityCycle c₂ := by
  simp only [isQuiddityCycle_iff, isQuiddityCycleWithSign_iff_of_isRotated h]

end CyclicInvariance

/-! ### Surgery and Inverse Surgery Operations -/

section Surgery

private lemma list_split_interior {α : Type*} (c : List α) {i : ℕ}
    (hi₀ : 1 ≤ i) (hi₁ : i + 1 < c.length) :
    c = c.take (i - 1) ++ [c[i - 1], c[i], c[i + 1]] ++ c.drop (i + 2) := by
  have hd0 : c.drop (i - 1) = c[i - 1] :: c.drop i := by
    simpa [Nat.sub_add_cancel hi₀] using List.drop_eq_getElem_cons (l := c) (i := i - 1) (by omega)
  have hd1 : c.drop i = c[i] :: c.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
  have hd2 : c.drop (i + 1) = c[i + 1] :: c.drop (i + 2) := List.drop_eq_getElem_cons hi₁
  conv_lhs => rw [← List.take_append_drop (i - 1) c, hd0, hd1, hd2]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

private lemma list_split_pair {α : Type*} (c : List α) {i : ℕ} (hi : i + 1 < c.length) :
    c = c.take i ++ [c[i], c[i + 1]] ++ c.drop (i + 2) := by
  have hd0 : c.drop i = c[i] :: c.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
  have hd1 : c.drop (i + 1) = c[i + 1] :: c.drop (i + 2) := List.drop_eq_getElem_cons hi
  conv_lhs => rw [← List.take_append_drop i c, hd0, hd1]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

private lemma list_split_single {α : Type*} (c : List α) {i : ℕ} (hi : i < c.length) :
    c = c.take i ++ [c[i]] ++ c.drop (i + 1) := by
  have hd0 : c.drop i = c[i] :: c.drop (i + 1) := List.drop_eq_getElem_cons hi
  conv_lhs => rw [← List.take_append_drop i c, hd0]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

private lemma list_split_boundaries {α : Type*} (c : List α) (h : 3 ≤ c.length) :
    c = [c[0], c[1]] ++ (c.drop 2).dropLast ++ [c[c.length - 1]] := by
  have h0 : c.drop 0 = c[0] :: c.drop 1 := List.drop_eq_getElem_cons (by omega)
  have h1 : c.drop 1 = c[1] :: c.drop 2 := List.drop_eq_getElem_cons (by omega)
  simp only [List.drop_zero] at h0
  have hne : c.drop 2 ≠ [] := by rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
  have hlast : (c.drop 2).getLast hne = c[c.length - 1] := by
    rw [List.getLast_eq_getElem, List.getElem_drop]; congr 1; rw [List.length_drop]; omega
  have hdrop : (c.drop 2).dropLast ++ [c[c.length - 1]] = c.drop 2 := by
    rw [← hlast, List.dropLast_append_getLast hne]
  conv_lhs => rw [h0, h1, ← hdrop]
  simp only [List.cons_append, List.nil_append]

private lemma list_split_boundaries_right {α : Type*} (c : List α) (h : 3 ≤ c.length) :
    c = [c[0]] ++ (c.drop 1).dropLast.dropLast ++ [c[c.length - 2], c[c.length - 1]] := by
  have h0 : c.drop 0 = c[0] :: c.drop 1 := List.drop_eq_getElem_cons (by omega)
  simp only [List.drop_zero] at h0
  have hne1 : c.drop 1 ≠ [] := by rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
  have hlast1 : (c.drop 1).getLast hne1 = c[c.length - 1] := by
    rw [List.getLast_eq_getElem, List.getElem_drop]; congr 1; rw [List.length_drop]; omega
  have hdrop1 : (c.drop 1).dropLast ++ [c[c.length - 1]] = c.drop 1 := by
    rw [← hlast1, List.dropLast_append_getLast hne1]
  have hne2 : (c.drop 1).dropLast ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_dropLast, List.length_drop]; omega
  have hlast2 : ((c.drop 1).dropLast).getLast hne2 = c[c.length - 2] := by
    rw [List.getLast_eq_getElem, List.getElem_dropLast, List.getElem_drop]
    congr 1; rw [List.length_dropLast, List.length_drop]; omega
  have hdrop2 : (c.drop 1).dropLast.dropLast ++ [c[c.length - 2]] = (c.drop 1).dropLast := by
    rw [← hlast2, List.dropLast_append_getLast hne2]
  conv_lhs => rw [h0, ← hdrop1, ← hdrop2]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

private lemma splice_take_eq {α : Type*} {u mid v : List α} {k : ℕ} (hk : u.length = k) :
    (u ++ mid ++ v).take k = u := by
  rw [List.append_assoc, ← hk, List.take_left]

private lemma splice_drop_eq {α : Type*} {u mid v : List α} {k : ℕ}
    (hk : (u ++ mid).length = k) :
    (u ++ mid ++ v).drop k = v := by
  rw [← hk, List.drop_left]

private lemma splice_getElem_eq {α : Type*} {u mid v : List α} {k idx : ℕ}
    (hk : u.length = k) (hidx : idx < mid.length) (hb : k + idx < (u ++ mid ++ v).length) :
    (u ++ mid ++ v)[k + idx]'hb = mid[idx]'hidx := by
  rw [List.getElem_append_left (by simp [hk]; omega), List.getElem_append_right (by omega)]
  simp [hk]

private lemma psl_continuant_eq_of_matrix_eq {c₁ c₂ : List ℤ}
    (h : continuant c₁ = continuant c₂) :
    ProjectiveSpecialLinearGroup.continuant c₁ = ProjectiveSpecialLinearGroup.continuant c₂ := by
  rw [← ProjectiveSpecialLinearGroup.mk_continuant,
    ← ProjectiveSpecialLinearGroup.mk_continuant]
  exact congrArg QuotientGroup.mk
    (Subtype.ext (by simpa [SpecialLinearGroup.coe_continuant] using h))

private lemma psl_continuant_eq_of_matrix_neg {c₁ c₂ : List ℤ}
    (h : continuant c₁ = -continuant c₂) :
    ProjectiveSpecialLinearGroup.continuant c₁ = ProjectiveSpecialLinearGroup.continuant c₂ := by
  rw [← ProjectiveSpecialLinearGroup.mk_continuant,
    ← ProjectiveSpecialLinearGroup.mk_continuant,
    ← ProjectiveSpecialLinearGroup.mk_neg]
  refine congrArg QuotientGroup.mk ?_
  ext i j
  simp [SpecialLinearGroup.coe_continuant, SpecialLinearGroup.coe_neg, h]

private def surgeryShift (d : ℤ) (c : List ℤ) (i : ℕ) : List ℤ :=
  if h : 3 ≤ c.length ∧ i < c.length then
    if h0 : i = 0 then [c[1] + d] ++ (c.drop 2).dropLast ++ [c[c.length - 1] + d]
    else if h1 : i + 1 < c.length then
      c.take (i - 1) ++ [c[i - 1] + d, c[i + 1] + d] ++ c.drop (i + 2)
    else [c[0] + d] ++ (c.drop 1).dropLast.dropLast ++ [c[c.length - 2] + d]
  else c

private def invSurgeryShift (d : ℤ) (c : List ℤ) (i : ℕ) : List ℤ :=
  if h : i + 1 < c.length then
    c.take i ++ [c[i] + d, d, c[i + 1] + d] ++ c.drop (i + 2)
  else c

/-- Surgery operation removing `1` at index `i` (requiring `3 ≤ c.length` and `i < c.length`)
and subtracting `1` from its two cyclic neighbors; returns `c` unchanged out of bounds. -/
def surgeryOne (c : List ℤ) (i : ℕ) : List ℤ := surgeryShift (-1) c i

/-- Surgery operation removing `-1` at index `i` (requiring `3 ≤ c.length` and `i < c.length`)
and adding `1` to its two cyclic neighbors; returns `c` unchanged out of bounds. -/
def surgeryNegOne (c : List ℤ) (i : ℕ) : List ℤ := surgeryShift 1 c i

/-- Surgery operation removing `0` at index `i` (requiring `3 ≤ c.length` and `i < c.length`)
and adding its two cyclic neighbors; returns `c` unchanged out of bounds. -/
def surgeryZero (c : List ℤ) (i : ℕ) : List ℤ :=
  if h : 3 ≤ c.length ∧ i < c.length then
    if h0 : i = 0 then (c.drop 2).dropLast ++ [c[c.length - 1] + c[1]]
    else if h1 : i + 1 < c.length then
      c.take (i - 1) ++ [c[i - 1] + c[i + 1]] ++ c.drop (i + 2)
    else [c[c.length - 2] + c[0]] ++ (c.drop 1).dropLast.dropLast
  else c

/-- Inverse surgery inserting `1` between indices `i` and `i + 1` and increasing both neighbors
by `1` (requiring `i + 1 < c.length`); returns `c` unchanged out of bounds. -/
def invSurgeryOne (c : List ℤ) (i : ℕ) : List ℤ := invSurgeryShift 1 c i

/-- Inverse surgery inserting `-1` between indices `i` and `i + 1` and decreasing both neighbors
by `1` (requiring `i + 1 < c.length`); returns `c` unchanged out of bounds. -/
def invSurgeryNegOne (c : List ℤ) (i : ℕ) : List ℤ := invSurgeryShift (-1) c i

/-- Inverse surgery splitting `c[i]` into `c[i] - z, 0, z` (requiring `i < c.length`); returns
`c` unchanged out of bounds. -/
def invSurgeryZeroSub (c : List ℤ) (i : ℕ) (z : ℤ) : List ℤ :=
  if h : i < c.length then c.take i ++ [c[i] - z, 0, z] ++ c.drop (i + 1) else c

/-- Inverse surgery splitting `c[i]` into `z, 0, c[i] - z` (requiring `i < c.length`); returns
`c` unchanged out of bounds. -/
def invSurgeryZeroAdd (c : List ℤ) (i : ℕ) (z : ℤ) : List ℤ :=
  if h : i < c.length then c.take i ++ [z, 0, c[i] - z] ++ c.drop (i + 1) else c

private lemma surgeryShift_zero {d : ℤ} {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryShift d c 0 = [c[1] + d] ++ (c.drop 2).dropLast ++ [c[c.length - 1] + d] := by
  have hi : 0 < c.length := by omega
  simp [surgeryShift, h, hi]

private lemma surgeryShift_interior {d : ℤ} {c : List ℤ} {i : ℕ}
    (hi₀ : 1 ≤ i) (hi₁ : i + 1 < c.length) :
    surgeryShift d c i =
      c.take (i - 1) ++ [c[i - 1] + d, c[i + 1] + d] ++ c.drop (i + 2) := by
  have hlen : 3 ≤ c.length := by omega
  have hi : i < c.length := by omega
  have hne : i ≠ 0 := by omega
  simp [surgeryShift, hlen, hi, hne, hi₁]

private lemma surgeryShift_last {d : ℤ} {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryShift d c (c.length - 1) =
      [c[0] + d] ++ (c.drop 1).dropLast.dropLast ++ [c[c.length - 2] + d] := by
  have hi : c.length - 1 < c.length := by omega
  have hne : c.length - 1 ≠ 0 := by omega
  have hnot : ¬ (c.length - 1 + 1 < c.length) := by omega
  simp [surgeryShift, h, hi, hne, hnot]

private lemma surgeryShift_length {d : ℤ} {c : List ℤ} (h : 3 ≤ c.length)
    {i : ℕ} (hi : i < c.length) : (surgeryShift d c i).length = c.length - 1 := by
  by_cases h0 : i = 0
  · subst h0; rw [surgeryShift_zero h]; simp [List.length_dropLast]; omega
  · by_cases hi1 : i + 1 < c.length
    · rw [surgeryShift_interior (by omega) hi1]; simp [List.length_take, List.length_drop]; omega
    · have hilast : i = c.length - 1 := by omega
      subst hilast; rw [surgeryShift_last h]; simp [List.length_dropLast]; omega

private lemma invSurgeryShift_eq {d : ℤ} {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    invSurgeryShift d c i = c.take i ++ [c[i] + d, d, c[i + 1] + d] ++ c.drop (i + 2) := by
  simp [invSurgeryShift, hi]

private lemma invSurgeryShift_length {d : ℤ} {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    (invSurgeryShift d c i).length = c.length + 1 := by
  rw [invSurgeryShift_eq hi]; simp [List.length_take, List.length_drop]; omega

/-- Defining formula for `Matrix.surgeryOne` at `i = 0` when `3 ≤ c.length`. -/
theorem surgeryOne_zero {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryOne c 0 = [c[1] - 1] ++ (c.drop 2).dropLast ++ [c[c.length - 1] - 1] := by
  simpa [surgeryOne, sub_eq_add_neg] using surgeryShift_zero (d := -1) h
/-- Defining formula for `Matrix.surgeryOne` at an interior index `1 ≤ i`, `i + 1 < c.length`. -/
theorem surgeryOne_interior {c : List ℤ} {i : ℕ} (hi₀ : 1 ≤ i) (hi₁ : i + 1 < c.length) :
    surgeryOne c i = c.take (i - 1) ++ [c[i - 1] - 1, c[i + 1] - 1] ++ c.drop (i + 2) := by
  simpa [surgeryOne, sub_eq_add_neg] using surgeryShift_interior (d := -1) hi₀ hi₁
/-- Defining formula for `Matrix.surgeryOne` at `i = c.length - 1` when `3 ≤ c.length`. -/
theorem surgeryOne_last {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryOne c (c.length - 1) =
      [c[0] - 1] ++ (c.drop 1).dropLast.dropLast ++ [c[c.length - 2] - 1] := by
  simpa [surgeryOne, sub_eq_add_neg] using surgeryShift_last (d := -1) h
/-- Length of `surgeryOne c i` when `3 ≤ c.length` and `i < c.length`. -/
@[simp] theorem surgeryOne_length {c : List ℤ} (h : 3 ≤ c.length) {i : ℕ} (hi : i < c.length) :
    (surgeryOne c i).length = c.length - 1 := surgeryShift_length h hi
/-- Defining formula for `Matrix.surgeryNegOne` at `i = 0` when `3 ≤ c.length`. -/
theorem surgeryNegOne_zero {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryNegOne c 0 = [c[1] + 1] ++ (c.drop 2).dropLast ++ [c[c.length - 1] + 1] :=
  surgeryShift_zero h
/-- Defining formula for `Matrix.surgeryNegOne` at an interior index `1 ≤ i`, `i + 1 < c.length`.
-/
theorem surgeryNegOne_interior {c : List ℤ} {i : ℕ} (hi₀ : 1 ≤ i) (hi₁ : i + 1 < c.length) :
    surgeryNegOne c i = c.take (i - 1) ++ [c[i - 1] + 1, c[i + 1] + 1] ++ c.drop (i + 2) :=
  surgeryShift_interior hi₀ hi₁
/-- Defining formula for `Matrix.surgeryNegOne` at `i = c.length - 1` when `3 ≤ c.length`. -/
theorem surgeryNegOne_last {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryNegOne c (c.length - 1) =
      [c[0] + 1] ++ (c.drop 1).dropLast.dropLast ++ [c[c.length - 2] + 1] := surgeryShift_last h
/-- Length of `surgeryNegOne c i` when `3 ≤ c.length` and `i < c.length`. -/
@[simp] theorem surgeryNegOne_length {c : List ℤ} (h : 3 ≤ c.length) {i : ℕ} (hi : i < c.length) :
    (surgeryNegOne c i).length = c.length - 1 := surgeryShift_length h hi
/-- Defining formula for `Matrix.surgeryZero` at `i = 0` when `3 ≤ c.length`. -/
theorem surgeryZero_zero {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryZero c 0 = (c.drop 2).dropLast ++ [c[c.length - 1] + c[1]] := by
  have hi : 0 < c.length := by omega
  simp [surgeryZero, h, hi]
/-- Defining formula for `Matrix.surgeryZero` at an interior index `1 ≤ i`, `i + 1 < c.length`.
-/
theorem surgeryZero_interior {c : List ℤ} {i : ℕ} (hi₀ : 1 ≤ i) (hi₁ : i + 1 < c.length) :
    surgeryZero c i = c.take (i - 1) ++ [c[i - 1] + c[i + 1]] ++ c.drop (i + 2) := by
  have hlen : 3 ≤ c.length := by omega
  have hi : i < c.length := by omega
  have hne : i ≠ 0 := by omega
  simp [surgeryZero, hlen, hi, hne, hi₁]
/-- Defining formula for `Matrix.surgeryZero` at `i = c.length - 1` when `3 ≤ c.length`. -/
theorem surgeryZero_last {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryZero c (c.length - 1) =
      [c[c.length - 2] + c[0]] ++ (c.drop 1).dropLast.dropLast := by
  have hi : c.length - 1 < c.length := by omega
  have hne : c.length - 1 ≠ 0 := by omega
  have hnot : ¬ (c.length - 1 + 1 < c.length) := by omega
  simp [surgeryZero, h, hi, hne, hnot]
/-- Length of `surgeryZero c i` when `3 ≤ c.length` and `i < c.length`. -/
@[simp] theorem surgeryZero_length {c : List ℤ} (h : 3 ≤ c.length) {i : ℕ} (hi : i < c.length) :
    (surgeryZero c i).length = c.length - 2 := by
  by_cases h0 : i = 0
  · subst h0; rw [surgeryZero_zero h]; simp [List.length_dropLast]; omega
  · by_cases hi1 : i + 1 < c.length
    · rw [surgeryZero_interior (by omega) hi1]; simp [List.length_take, List.length_drop]; omega
    · have hilast : i = c.length - 1 := by omega
      subst hilast; rw [surgeryZero_last h]; simp [List.length_dropLast]; omega
/-- Explicit formula for `invSurgeryOne c i` when `i + 1 < c.length`. -/
theorem invSurgeryOne_eq {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    invSurgeryOne c i = c.take i ++ [c[i] + 1, 1, c[i + 1] + 1] ++ c.drop (i + 2) :=
  invSurgeryShift_eq hi
/-- Length of `invSurgeryOne c i` when `i + 1 < c.length`. -/
@[simp] theorem invSurgeryOne_length {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    (invSurgeryOne c i).length = c.length + 1 := invSurgeryShift_length hi
/-- Explicit formula for `invSurgeryNegOne c i` when `i + 1 < c.length`. -/
theorem invSurgeryNegOne_eq {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    invSurgeryNegOne c i = c.take i ++ [c[i] - 1, -1, c[i + 1] - 1] ++ c.drop (i + 2) := by
  simpa [invSurgeryNegOne, sub_eq_add_neg] using invSurgeryShift_eq (d := -1) hi
/-- Length of `invSurgeryNegOne c i` when `i + 1 < c.length`. -/
@[simp] theorem invSurgeryNegOne_length {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    (invSurgeryNegOne c i).length = c.length + 1 := invSurgeryShift_length hi
/-- Explicit formula for `invSurgeryZeroSub c i z` when `i < c.length`. -/
theorem invSurgeryZeroSub_eq {c : List ℤ} {i : ℕ} (hi : i < c.length) (z : ℤ) :
    invSurgeryZeroSub c i z = c.take i ++ [c[i] - z, 0, z] ++ c.drop (i + 1) := by
  simp [invSurgeryZeroSub, hi]
/-- Length of `invSurgeryZeroSub c i z` when `i < c.length`. -/
@[simp] theorem invSurgeryZeroSub_length {c : List ℤ} {i : ℕ} (hi : i < c.length) (z : ℤ) :
    (invSurgeryZeroSub c i z).length = c.length + 2 := by
  rw [invSurgeryZeroSub_eq hi z]; simp [List.length_take, List.length_drop]; omega
/-- Explicit formula for `invSurgeryZeroAdd c i z` when `i < c.length`. -/
theorem invSurgeryZeroAdd_eq {c : List ℤ} {i : ℕ} (hi : i < c.length) (z : ℤ) :
    invSurgeryZeroAdd c i z = c.take i ++ [z, 0, c[i] - z] ++ c.drop (i + 1) := by
  simp [invSurgeryZeroAdd, hi]
/-- Reparametrization connecting the two zero-splitting inverse surgery operations:
`invSurgeryZeroAdd c i (c[i] - z) = invSurgeryZeroSub c i z`. -/
theorem invSurgeryZeroAdd_sub_eq_invSurgeryZeroSub {c : List ℤ} {i : ℕ}
    (hi : i < c.length) (z : ℤ) :
    invSurgeryZeroAdd c i (c[i] - z) = invSurgeryZeroSub c i z := by
  rw [invSurgeryZeroAdd_eq hi, invSurgeryZeroSub_eq hi]; simp
private lemma invSurgeryZeroAdd_eq_invSurgeryZeroSub {c : List ℤ} {i : ℕ}
    (hi : i < c.length) (z : ℤ) :
    invSurgeryZeroAdd c i z = invSurgeryZeroSub c i (c[i] - z) := by
  rw [← invSurgeryZeroAdd_sub_eq_invSurgeryZeroSub hi (c[i] - z)]; simp

/-- Length of `invSurgeryZeroAdd c i z` when `i < c.length`. -/
@[simp]
theorem invSurgeryZeroAdd_length {c : List ℤ} {i : ℕ} (hi : i < c.length) (z : ℤ) :
    (invSurgeryZeroAdd c i z).length = c.length + 2 := by
  rw [invSurgeryZeroAdd_eq_invSurgeryZeroSub hi z, invSurgeryZeroSub_length hi]

/-! #### Continuant Preservation and Quiddity-Cycle Surgery Theorems -/

/-- At an interior index with `c[i] = 1`, `surgeryOne` preserves `Matrix.continuant`. -/
theorem continuant_surgeryOne_interior {c : List ℤ} {i : ℕ}
    (hi₀ : 1 ≤ i) (hi₁ : i + 1 < c.length) (hci : c[i] = 1) :
    continuant (surgeryOne c i) = continuant c := by
  rw [surgeryOne_interior hi₀ hi₁]
  conv_rhs => rw [list_split_interior c hi₀ hi₁, hci]
  have hid := continuant_append_pair_eq_add_one (c.take (i - 1)) (c.drop (i + 2))
    (c[i - 1] - 1) (c[i + 1] - 1)
  simpa using hid

/-- At an interior index with `c[i] = 1`, `surgeryOne` preserves
`ProjectiveSpecialLinearGroup.continuant`. -/
theorem psl_continuant_surgeryOne_interior {c : List ℤ} {i : ℕ}
    (hi₀ : 1 ≤ i) (hi₁ : i + 1 < c.length) (hci : c[i] = 1) :
    ProjectiveSpecialLinearGroup.continuant (surgeryOne c i) =
      ProjectiveSpecialLinearGroup.continuant c :=
  psl_continuant_eq_of_matrix_eq (continuant_surgeryOne_interior hi₀ hi₁ hci)

/-- At an interior index with `c[i] = -1`, `surgeryNegOne` negates `Matrix.continuant`. -/
theorem continuant_surgeryNegOne_interior {c : List ℤ} {i : ℕ}
    (hi₀ : 1 ≤ i) (hi₁ : i + 1 < c.length) (hci : c[i] = -1) :
    continuant (surgeryNegOne c i) = -continuant c := by
  rw [surgeryNegOne_interior hi₀ hi₁]
  conv_rhs => rw [list_split_interior c hi₀ hi₁, hci]
  have hid := continuant_append_pair_eq_neg_sub_one (c.take (i - 1)) (c.drop (i + 2))
    (c[i - 1] + 1) (c[i + 1] + 1)
  simpa using hid

/-- At an interior index with `c[i] = -1`, `surgeryNegOne` preserves
`ProjectiveSpecialLinearGroup.continuant`. -/
theorem psl_continuant_surgeryNegOne_interior {c : List ℤ} {i : ℕ}
    (hi₀ : 1 ≤ i) (hi₁ : i + 1 < c.length) (hci : c[i] = -1) :
    ProjectiveSpecialLinearGroup.continuant (surgeryNegOne c i) =
      ProjectiveSpecialLinearGroup.continuant c :=
  psl_continuant_eq_of_matrix_neg (continuant_surgeryNegOne_interior hi₀ hi₁ hci)

/-- At an interior index with `c[i] = 0`, `surgeryZero` negates `Matrix.continuant`. -/
theorem continuant_surgeryZero_interior {c : List ℤ} {i : ℕ}
    (hi₀ : 1 ≤ i) (hi₁ : i + 1 < c.length) (hci : c[i] = 0) :
    continuant (surgeryZero c i) = -continuant c := by
  rw [surgeryZero_interior hi₀ hi₁]
  conv_rhs => rw [list_split_interior c hi₀ hi₁, hci]
  have hid := continuant_append_zero_collapse (c.take (i - 1)) (c.drop (i + 2))
    c[i - 1] c[i + 1]
  rw [hid, neg_neg]

/-- At an interior index with `c[i] = 0`, `surgeryZero` preserves
`ProjectiveSpecialLinearGroup.continuant`. -/
theorem psl_continuant_surgeryZero_interior {c : List ℤ} {i : ℕ}
    (hi₀ : 1 ≤ i) (hi₁ : i + 1 < c.length) (hci : c[i] = 0) :
    ProjectiveSpecialLinearGroup.continuant (surgeryZero c i) =
      ProjectiveSpecialLinearGroup.continuant c :=
  psl_continuant_eq_of_matrix_neg (continuant_surgeryZero_interior hi₀ hi₁ hci)

private lemma surgeryShift_splice (d : ℤ) (u v : List ℤ) (a x b : ℤ) :
    surgeryShift d (u ++ [a, x, b] ++ v) (u.length + 1) = u ++ [a + d, b + d] ++ v := by
  have h1 : u.length + 1 + 1 < (u ++ [a, x, b] ++ v).length := by simp; omega
  rw [surgeryShift_interior (by omega) h1]
  have ht : (u ++ [a, x, b] ++ v).take (u.length + 1 - 1) = u := by
    rw [Nat.add_sub_cancel]; exact splice_take_eq rfl
  have hd : (u ++ [a, x, b] ++ v).drop (u.length + 1 + 2) = v :=
    splice_drop_eq (u := u) (mid := [a, x, b]) (v := v) (by simp)
  have hg1 : (u ++ [a, x, b] ++ v)[u.length + 1 - 1]'(by simp) = a := by simp
  have hg2 : (u ++ [a, x, b] ++ v)[u.length + 1 + 1]'(by simp; omega) = b := by
    simp [Nat.add_assoc]
  simp only [ht, hd, hg1, hg2]

private lemma surgeryZero_splice (u v : List ℤ) (a x b : ℤ) :
    surgeryZero (u ++ [a, x, b] ++ v) (u.length + 1) = u ++ [a + b] ++ v := by
  have h1 : u.length + 1 + 1 < (u ++ [a, x, b] ++ v).length := by simp; omega
  rw [surgeryZero_interior (by omega) h1]
  have ht : (u ++ [a, x, b] ++ v).take (u.length + 1 - 1) = u := by
    rw [Nat.add_sub_cancel]; exact splice_take_eq rfl
  have hd : (u ++ [a, x, b] ++ v).drop (u.length + 1 + 2) = v :=
    splice_drop_eq (u := u) (mid := [a, x, b]) (v := v) (by simp)
  have hg1 : (u ++ [a, x, b] ++ v)[u.length + 1 - 1]'(by simp) = a := by simp
  have hg2 : (u ++ [a, x, b] ++ v)[u.length + 1 + 1]'(by simp; omega) = b := by
    simp [Nat.add_assoc]
  simp only [ht, hd, hg1, hg2]

private lemma invSurgeryShift_splice (d : ℤ) (u v : List ℤ) (a b : ℤ) :
    invSurgeryShift d (u ++ [a, b] ++ v) u.length = u ++ [a + d, d, b + d] ++ v := by
  have hlt : u.length + 1 < (u ++ [a, b] ++ v).length := by simp
  rw [invSurgeryShift_eq hlt]
  have ht : (u ++ [a, b] ++ v).take u.length = u := splice_take_eq rfl
  have hd : (u ++ [a, b] ++ v).drop (u.length + 2) = v :=
    splice_drop_eq (u := u) (mid := [a, b]) (v := v) (by simp)
  have hg1 : (u ++ [a, b] ++ v)[u.length]'(by simp) = a := by simp
  have hg2 : (u ++ [a, b] ++ v)[u.length + 1]'(by simp) = b := by simp
  simp only [ht, hd, hg1, hg2]

private lemma invSurgeryZeroSub_splice (u v : List ℤ) (a z : ℤ) :
    invSurgeryZeroSub (u ++ [a] ++ v) u.length z = u ++ [a - z, 0, z] ++ v := by
  have hlt : u.length < (u ++ [a] ++ v).length := by simp
  rw [invSurgeryZeroSub_eq hlt]
  have ht : (u ++ [a] ++ v).take u.length = u := splice_take_eq rfl
  have hd : (u ++ [a] ++ v).drop (u.length + 1) = v :=
    splice_drop_eq (u := u) (mid := [a]) (v := v) (by simp)
  have hg1 : (u ++ [a] ++ v)[u.length]'(by simp) = a := by simp
  simp only [ht, hd, hg1]

private lemma rotate_last_eq_cons_drop_dropLast {α : Type*} (c : List α) (h : 3 ≤ c.length) :
    c.rotate (c.length - 1) = [c[c.length - 1], c[0], c[1]] ++ (c.drop 2).dropLast := by
  have hsp := list_split_boundaries c h
  have hlen : ([c[0], c[1]] ++ (c.drop 2).dropLast).length = c.length - 1 := by
    simp [List.length_dropLast]; omega
  have hr := List.rotate_append_length_eq ([c[0], c[1]] ++ (c.drop 2).dropLast) [c[c.length - 1]]
  rw [hlen, ← hsp] at hr; simpa [List.append_assoc] using hr

private lemma rotate_one_eq_mid_append {α : Type*} (c : List α) (h : 3 ≤ c.length) :
    c.rotate 1 =
      (c.drop 1).dropLast.dropLast ++ [c[c.length - 2], c[c.length - 1], c[0]] := by
  have hsp := list_split_boundaries_right c h
  have hr := List.rotate_append_length_eq [c[0]]
    ((c.drop 1).dropLast.dropLast ++ [c[c.length - 2], c[c.length - 1]])
  simp only [List.length_singleton] at hr
  rw [← List.append_assoc, ← hsp] at hr; simpa [List.append_assoc] using hr

private lemma surgeryShift_zero_isRotated (d : ℤ) {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryShift d c 0 = (surgeryShift d (c.rotate (c.length - 1)) 1).rotate 1 := by
  have hrot := rotate_last_eq_cons_drop_dropLast c h
  have h1 : surgeryShift d (c.rotate (c.length - 1)) 1 =
      [c[c.length - 1] + d] ++ ([c[1] + d] ++ (c.drop 2).dropLast) := by
    have hsp := surgeryShift_splice d [] (c.drop 2).dropLast c[c.length - 1] c[0] c[1]
    simpa [← hrot] using hsp
  have hr := List.rotate_append_length_eq [c[c.length - 1] + d] ([c[1] + d] ++ (c.drop 2).dropLast)
  simp only [List.length_singleton] at hr
  rw [h1, hr, surgeryShift_zero h, List.append_assoc]

private lemma surgeryShift_last_isRotated (d : ℤ) {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryShift d c (c.length - 1) =
      (surgeryShift d (c.rotate 1) (c.length - 2)).rotate (c.length - 2) := by
  have hrot := rotate_one_eq_mid_append c h
  set mid := (c.drop 1).dropLast.dropLast
  have hmid : mid.length = c.length - 3 := by simp [mid, List.length_dropLast]; omega
  have h1 : surgeryShift d (c.rotate 1) (c.length - 2) =
      (mid ++ [c[c.length - 2] + d]) ++ [c[0] + d] := by
    have hsp := surgeryShift_splice d mid [] c[c.length - 2] c[c.length - 1] c[0]
    rw [show mid.length + 1 = c.length - 2 by omega, List.append_nil, ← hrot] at hsp
    simpa [List.append_assoc] using hsp
  have hlen : (mid ++ [c[c.length - 2] + d]).length = c.length - 2 := by simp [hmid]; omega
  have hr := List.rotate_append_length_eq (mid ++ [c[c.length - 2] + d]) [c[0] + d]
  rw [hlen] at hr; rw [h1, hr, surgeryShift_last h]; simp [mid]

private lemma surgeryZero_zero_isRotated {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryZero c 0 = (surgeryZero (c.rotate (c.length - 1)) 1).rotate 1 := by
  have hrot := rotate_last_eq_cons_drop_dropLast c h
  have h1 : surgeryZero (c.rotate (c.length - 1)) 1 =
      [c[c.length - 1] + c[1]] ++ (c.drop 2).dropLast := by
    have hsp := surgeryZero_splice [] (c.drop 2).dropLast c[c.length - 1] c[0] c[1]
    simpa [← hrot] using hsp
  have hr := List.rotate_append_length_eq [c[c.length - 1] + c[1]] (c.drop 2).dropLast
  simp only [List.length_singleton] at hr
  rw [h1, hr, surgeryZero_zero h]

private lemma surgeryZero_last_isRotated {c : List ℤ} (h : 3 ≤ c.length) :
    surgeryZero c (c.length - 1) =
      (surgeryZero (c.rotate 1) (c.length - 2)).rotate (c.length - 3) := by
  have hrot := rotate_one_eq_mid_append c h
  set mid := (c.drop 1).dropLast.dropLast
  have hmid : mid.length = c.length - 3 := by simp [mid, List.length_dropLast]; omega
  have h1 : surgeryZero (c.rotate 1) (c.length - 2) =
      mid ++ [c[c.length - 2] + c[0]] := by
    have hsp := surgeryZero_splice mid [] c[c.length - 2] c[c.length - 1] c[0]
    rw [show mid.length + 1 = c.length - 2 by omega, List.append_nil, ← hrot] at hsp
    simpa using hsp
  have hr := List.rotate_append_length_eq mid [c[c.length - 2] + c[0]]
  rw [hmid] at hr
  rw [h1, hr, surgeryZero_last h]

private lemma isQuiddityCycleWithSign_rotate_one_index {c : List ℤ} (h : 3 ≤ c.length)
    {x : ℤ} (hc0 : c[0] = x) :
    (c.rotate (c.length - 1))[1]'(by rw [List.length_rotate]; omega) = x := by
  rw [List.getElem_rotate]; convert hc0 using 2; rw [Nat.add_sub_of_le (by omega), Nat.mod_self]

private lemma isQuiddityCycleWithSign_rotate_last_index {c : List ℤ} (h : 3 ≤ c.length)
    {x : ℤ} (hclast : c[c.length - 1] = x) :
    (c.rotate 1)[c.length - 2]'(by rw [List.length_rotate]; omega) = x := by
  rw [List.getElem_rotate]; convert hclast using 2
  rw [show c.length - 2 + 1 = c.length - 1 from by omega, Nat.mod_eq_of_lt (by omega)]

private lemma isQuiddityCycleWithSign_surgery_aux
    {f : List ℤ → ℕ → List ℤ} {target s : ℤ} (hs : s = 1 ∨ s = -1)
    (hf_len : ∀ {l : List ℤ}, 3 ≤ l.length → ∀ {j : ℕ}, j < l.length → 1 ≤ (f l j).length)
    (hf_int : ∀ {l : List ℤ} {j : ℕ}, 1 ≤ j → ∀ hj : j + 1 < l.length,
      l[j]'(by omega) = target → continuant (f l j) = s • continuant l)
    (hf_zero : ∀ {l : List ℤ}, 3 ≤ l.length →
      f l 0 = (f (l.rotate (l.length - 1)) 1).rotate 1)
    (hf_last : ∀ {l : List ℤ}, 3 ≤ l.length →
      ∃ r : ℕ, f l (l.length - 1) = (f (l.rotate 1) (l.length - 2)).rotate r)
    {ε : ℤ} {c : List ℤ} (hc : IsQuiddityCycleWithSign ε c) (hlen : 3 ≤ c.length)
    {i : ℕ} (hi : i < c.length) (hci : c[i] = target) :
    IsQuiddityCycleWithSign (s * ε) (f c i) := by
  have hsign : s * ε = 1 ∨ s * ε = -1 := by
    rcases hs with rfl | rfl <;> rcases hc.sign_eq with rfl | rfl <;> simp
  by_cases h0 : i = 0
  · subst h0; rw [hf_zero hlen]; apply IsQuiddityCycleWithSign.rotate
    have hrot := hc.rotate (c.length - 1)
    have hrot_len : (c.rotate (c.length - 1)).length = c.length := List.length_rotate _ _
    have hlen' : 3 ≤ (c.rotate (c.length - 1)).length := by omega
    have hi1 : 1 + 1 < (c.rotate (c.length - 1)).length := by omega
    refine ⟨List.ne_nil_of_length_pos (hf_len hlen' (by omega)), hsign, ?_⟩
    rw [hf_int le_rfl hi1 (isQuiddityCycleWithSign_rotate_one_index hlen hci),
      hrot.continuant_eq, smul_smul]
  · by_cases hi1 : i + 1 < c.length
    · refine ⟨List.ne_nil_of_length_pos (hf_len hlen hi), hsign, ?_⟩
      rw [hf_int (by omega) hi1 hci, hc.continuant_eq, smul_smul]
    · have hilast : i = c.length - 1 := by omega
      subst hilast; obtain ⟨r, hr⟩ := hf_last hlen; rw [hr]; apply IsQuiddityCycleWithSign.rotate
      have hrot := hc.rotate 1
      have hrot_len : (c.rotate 1).length = c.length := List.length_rotate _ _
      have hlen' : 3 ≤ (c.rotate 1).length := by omega
      have hi1' : c.length - 2 + 1 < (c.rotate 1).length := by omega
      refine ⟨List.ne_nil_of_length_pos (hf_len hlen' (by omega)), hsign, ?_⟩
      rw [hf_int (by omega) hi1' (isQuiddityCycleWithSign_rotate_last_index hlen hci),
        hrot.continuant_eq, smul_smul]

/-- **Surgery operation for `c[i] = 1`**: on a quiddity cycle `c` of length `≥ 3` and sign `ε`,
removing `c[i] = 1` and subtracting `1` from its cyclic neighbors yields a quiddity cycle of the
same sign `ε` (and length `c.length - 1`). -/
theorem IsQuiddityCycleWithSign.surgeryOne {ε : ℤ} {c : List ℤ}
    (hc : IsQuiddityCycleWithSign ε c) (hlen : 3 ≤ c.length) {i : ℕ} (hi : i < c.length)
    (hci : c[i] = 1) : IsQuiddityCycleWithSign ε (Matrix.surgeryOne c i) := by
  simpa using isQuiddityCycleWithSign_surgery_aux (f := Matrix.surgeryOne) (target := 1) (s := 1)
    (Or.inl rfl) (fun hlen _ hj ↦ by rw [surgeryOne_length hlen hj]; omega)
    (fun hi₀ hi₁ hc ↦ by simpa using continuant_surgeryOne_interior hi₀ hi₁ hc)
    (fun hlen ↦ surgeryShift_zero_isRotated (-1) hlen)
    (fun hlen ↦ ⟨_, surgeryShift_last_isRotated (-1) hlen⟩) hc hlen hi hci

/-- **Surgery operation for `c[i] = -1`**: on a quiddity cycle `c` of length `≥ 3` and sign `ε`,
removing `c[i] = -1` and adding `1` to its cyclic neighbors yields a quiddity cycle of the
opposite sign `-ε` (and length `c.length - 1`). -/
theorem IsQuiddityCycleWithSign.surgeryNegOne {ε : ℤ} {c : List ℤ}
    (hc : IsQuiddityCycleWithSign ε c) (hlen : 3 ≤ c.length) {i : ℕ} (hi : i < c.length)
    (hci : c[i] = -1) : IsQuiddityCycleWithSign (-ε) (Matrix.surgeryNegOne c i) := by
  simpa using isQuiddityCycleWithSign_surgery_aux (f := Matrix.surgeryNegOne) (target := -1)
    (s := -1) (Or.inr rfl) (fun hlen _ hj ↦ by rw [surgeryNegOne_length hlen hj]; omega)
    (fun hi₀ hi₁ hc ↦ by simpa using continuant_surgeryNegOne_interior hi₀ hi₁ hc)
    (fun hlen ↦ surgeryShift_zero_isRotated 1 hlen)
    (fun hlen ↦ ⟨_, surgeryShift_last_isRotated 1 hlen⟩) hc hlen hi hci

/-- **Surgery operation for `c[i] = 0`**: on a quiddity cycle `c` of length `≥ 3` and sign `ε`,
removing `c[i] = 0` and adding its cyclic neighbors yields a quiddity cycle of the opposite sign
`-ε` (and length `c.length - 2`). -/
theorem IsQuiddityCycleWithSign.surgeryZero {ε : ℤ} {c : List ℤ}
    (hc : IsQuiddityCycleWithSign ε c) (hlen : 3 ≤ c.length) {i : ℕ} (hi : i < c.length)
    (hci : c[i] = 0) : IsQuiddityCycleWithSign (-ε) (Matrix.surgeryZero c i) := by
  simpa using isQuiddityCycleWithSign_surgery_aux (f := Matrix.surgeryZero) (target := 0)
    (s := -1) (Or.inr rfl) (fun hlen _ hj ↦ by rw [surgeryZero_length hlen hj]; omega)
    (fun hi₀ hi₁ hc ↦ by simpa using continuant_surgeryZero_interior hi₀ hi₁ hc)
    (fun hlen ↦ surgeryZero_zero_isRotated hlen)
    (fun hlen ↦ ⟨_, surgeryZero_last_isRotated hlen⟩) hc hlen hi hci

/-- Unsigned `IsQuiddityCycle` preservation under `surgeryOne`. -/
theorem IsQuiddityCycle.surgeryOne {c : List ℤ} (hc : IsQuiddityCycle c)
    (hlen : 3 ≤ c.length) {i : ℕ} (hi : i < c.length) (hci : c[i] = 1) :
    IsQuiddityCycle (Matrix.surgeryOne c i) :=
  let ⟨ε, hε⟩ := hc; ⟨ε, hε.surgeryOne hlen hi hci⟩

/-- Unsigned `IsQuiddityCycle` preservation under `surgeryNegOne`. -/
theorem IsQuiddityCycle.surgeryNegOne {c : List ℤ} (hc : IsQuiddityCycle c)
    (hlen : 3 ≤ c.length) {i : ℕ} (hi : i < c.length) (hci : c[i] = -1) :
    IsQuiddityCycle (Matrix.surgeryNegOne c i) :=
  let ⟨ε, hε⟩ := hc; ⟨-ε, hε.surgeryNegOne hlen hi hci⟩

/-- Unsigned `IsQuiddityCycle` preservation under `surgeryZero`. -/
theorem IsQuiddityCycle.surgeryZero {c : List ℤ} (hc : IsQuiddityCycle c)
    (hlen : 3 ≤ c.length) {i : ℕ} (hi : i < c.length) (hci : c[i] = 0) :
    IsQuiddityCycle (Matrix.surgeryZero c i) :=
  let ⟨ε, hε⟩ := hc; ⟨-ε, hε.surgeryZero hlen hi hci⟩

/-- Inverse surgery `invSurgeryOne` preserves `Matrix.continuant` when `i + 1 < c.length`. -/
theorem continuant_invSurgeryOne {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    continuant (invSurgeryOne c i) = continuant c := by
  rw [invSurgeryOne_eq hi]; conv_rhs => rw [list_split_pair c hi]
  exact (continuant_append_pair_eq_add_one (c.take i) (c.drop (i + 2)) c[i] c[i + 1]).symm

/-- Inverse surgery `invSurgeryOne` preserves `ProjectiveSpecialLinearGroup.continuant` when
`i + 1 < c.length`. -/
theorem psl_continuant_invSurgeryOne {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    ProjectiveSpecialLinearGroup.continuant (invSurgeryOne c i) =
      ProjectiveSpecialLinearGroup.continuant c :=
  psl_continuant_eq_of_matrix_eq (continuant_invSurgeryOne hi)

/-- Inverse surgery `invSurgeryOne` preserves quiddity cycles and their sign. -/
theorem IsQuiddityCycleWithSign.invSurgeryOne {ε : ℤ} {c : List ℤ}
    (hc : IsQuiddityCycleWithSign ε c) {i : ℕ} (hi : i + 1 < c.length) :
    IsQuiddityCycleWithSign ε (Matrix.invSurgeryOne c i) := by
  refine ⟨?_, hc.sign_eq, ?_⟩
  · rw [← List.length_pos_iff_ne_nil, invSurgeryOne_length hi]; omega
  · rw [continuant_invSurgeryOne hi, hc.continuant_eq]

/-- Inverse surgery `invSurgeryNegOne` negates `Matrix.continuant` when `i + 1 < c.length`. -/
theorem continuant_invSurgeryNegOne {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    continuant (invSurgeryNegOne c i) = -continuant c := by
  rw [invSurgeryNegOne_eq hi]; conv_rhs => rw [list_split_pair c hi]
  rw [continuant_append_pair_eq_neg_sub_one (c.take i) (c.drop (i + 2)) c[i] c[i + 1], neg_neg]

/-- Inverse surgery `invSurgeryNegOne` preserves `ProjectiveSpecialLinearGroup.continuant` when
`i + 1 < c.length`. -/
theorem psl_continuant_invSurgeryNegOne {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    ProjectiveSpecialLinearGroup.continuant (invSurgeryNegOne c i) =
      ProjectiveSpecialLinearGroup.continuant c :=
  psl_continuant_eq_of_matrix_neg (continuant_invSurgeryNegOne hi)

/-- Inverse surgery `invSurgeryNegOne` flips the sign of a quiddity cycle. -/
theorem IsQuiddityCycleWithSign.invSurgeryNegOne {ε : ℤ} {c : List ℤ}
    (hc : IsQuiddityCycleWithSign ε c) {i : ℕ} (hi : i + 1 < c.length) :
    IsQuiddityCycleWithSign (-ε) (Matrix.invSurgeryNegOne c i) := by
  have hsign : -ε = 1 ∨ -ε = -1 := by rcases hc.sign_eq with rfl | rfl <;> simp
  refine ⟨?_, hsign, ?_⟩
  · rw [← List.length_pos_iff_ne_nil, invSurgeryNegOne_length hi]; omega
  · rw [continuant_invSurgeryNegOne hi, hc.continuant_eq, neg_smul]

/-- Inverse surgery `invSurgeryZeroSub` negates `Matrix.continuant` when `i < c.length`. -/
theorem continuant_invSurgeryZeroSub {c : List ℤ} {i : ℕ} (hi : i < c.length) (z : ℤ) :
    continuant (invSurgeryZeroSub c i z) = -continuant c := by
  rw [invSurgeryZeroSub_eq hi z]; conv_rhs => rw [list_split_single c hi]
  have hcol := continuant_append_zero_collapse (c.take i) (c.drop (i + 1)) (c[i] - z) z
  simpa [sub_add_cancel] using hcol

/-- Inverse surgery `invSurgeryZeroSub` preserves `ProjectiveSpecialLinearGroup.continuant` when
`i < c.length`. -/
theorem psl_continuant_invSurgeryZeroSub {c : List ℤ} {i : ℕ} (hi : i < c.length) (z : ℤ) :
    ProjectiveSpecialLinearGroup.continuant (invSurgeryZeroSub c i z) =
      ProjectiveSpecialLinearGroup.continuant c :=
  psl_continuant_eq_of_matrix_neg (continuant_invSurgeryZeroSub hi z)

/-- Inverse surgery `invSurgeryZeroSub` flips the sign of a quiddity cycle. -/
theorem IsQuiddityCycleWithSign.invSurgeryZeroSub {ε : ℤ} {c : List ℤ}
    (hc : IsQuiddityCycleWithSign ε c) {i : ℕ} (hi : i < c.length) (z : ℤ) :
    IsQuiddityCycleWithSign (-ε) (Matrix.invSurgeryZeroSub c i z) := by
  have hsign : -ε = 1 ∨ -ε = -1 := by rcases hc.sign_eq with rfl | rfl <;> simp
  refine ⟨?_, hsign, ?_⟩
  · rw [← List.length_pos_iff_ne_nil, invSurgeryZeroSub_length hi z]; omega
  · rw [continuant_invSurgeryZeroSub hi z, hc.continuant_eq, neg_smul]

/-- Inverse surgery `invSurgeryZeroAdd` negates `Matrix.continuant` when `i < c.length`. -/
theorem continuant_invSurgeryZeroAdd {c : List ℤ} {i : ℕ} (hi : i < c.length) (z : ℤ) :
    continuant (invSurgeryZeroAdd c i z) = -continuant c := by
  rw [invSurgeryZeroAdd_eq_invSurgeryZeroSub hi z]; exact continuant_invSurgeryZeroSub hi _

/-- Inverse surgery `invSurgeryZeroAdd` preserves `ProjectiveSpecialLinearGroup.continuant` when
`i < c.length`. -/
theorem psl_continuant_invSurgeryZeroAdd {c : List ℤ} {i : ℕ} (hi : i < c.length) (z : ℤ) :
    ProjectiveSpecialLinearGroup.continuant (invSurgeryZeroAdd c i z) =
      ProjectiveSpecialLinearGroup.continuant c :=
  psl_continuant_eq_of_matrix_neg (continuant_invSurgeryZeroAdd hi z)

/-- Inverse surgery `invSurgeryZeroAdd` flips the sign of a quiddity cycle. -/
theorem IsQuiddityCycleWithSign.invSurgeryZeroAdd {ε : ℤ} {c : List ℤ}
    (hc : IsQuiddityCycleWithSign ε c) {i : ℕ} (hi : i < c.length) (z : ℤ) :
    IsQuiddityCycleWithSign (-ε) (Matrix.invSurgeryZeroAdd c i z) := by
  rw [invSurgeryZeroAdd_eq_invSurgeryZeroSub hi z]; exact hc.invSurgeryZeroSub hi (c[i] - z)

/-- Unsigned `IsQuiddityCycle` preservation under `invSurgeryOne`. -/
theorem IsQuiddityCycle.invSurgeryOne {c : List ℤ} (hc : IsQuiddityCycle c)
    {i : ℕ} (hi : i + 1 < c.length) : IsQuiddityCycle (Matrix.invSurgeryOne c i) :=
  let ⟨ε, hε⟩ := hc; ⟨ε, hε.invSurgeryOne hi⟩
/-- Unsigned `IsQuiddityCycle` preservation under `invSurgeryNegOne`. -/
theorem IsQuiddityCycle.invSurgeryNegOne {c : List ℤ} (hc : IsQuiddityCycle c)
    {i : ℕ} (hi : i + 1 < c.length) : IsQuiddityCycle (Matrix.invSurgeryNegOne c i) :=
  let ⟨ε, hε⟩ := hc; ⟨-ε, hε.invSurgeryNegOne hi⟩
/-- Unsigned `IsQuiddityCycle` preservation under `invSurgeryZeroSub`. -/
theorem IsQuiddityCycle.invSurgeryZeroSub {c : List ℤ} (hc : IsQuiddityCycle c)
    {i : ℕ} (hi : i < c.length) (z : ℤ) : IsQuiddityCycle (Matrix.invSurgeryZeroSub c i z) :=
  let ⟨ε, hε⟩ := hc; ⟨-ε, hε.invSurgeryZeroSub hi z⟩
/-- Unsigned `IsQuiddityCycle` preservation under `invSurgeryZeroAdd`. -/
theorem IsQuiddityCycle.invSurgeryZeroAdd {c : List ℤ} (hc : IsQuiddityCycle c)
    {i : ℕ} (hi : i < c.length) (z : ℤ) : IsQuiddityCycle (Matrix.invSurgeryZeroAdd c i z) :=
  let ⟨ε, hε⟩ := hc; ⟨-ε, hε.invSurgeryZeroAdd hi z⟩

/-! #### Explicit Left and Right Inverse Theorems -/

/-- `surgeryOne` at `i + 1` is a left inverse to `invSurgeryOne` at `i` (when `i + 1 < c.length`).
-/
theorem surgeryOne_invSurgeryOne {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    surgeryOne (invSurgeryOne c i) (i + 1) = c := by
  have hsp := surgeryShift_splice (-1) (c.take i) (c.drop (i + 2)) (c[i] + 1) 1 (c[i + 1] + 1)
  rw [List.length_take_of_le (by omega), ← invSurgeryOne_eq hi] at hsp
  change surgeryOne (invSurgeryOne c i) (i + 1) = _ at hsp
  rw [hsp]; simp only [add_neg_cancel_right]; exact (list_split_pair c hi).symm

/-- `surgeryNegOne` at `i + 1` is a left inverse to `invSurgeryNegOne` at `i`
(when `i + 1 < c.length`). -/
theorem surgeryNegOne_invSurgeryNegOne {c : List ℤ} {i : ℕ} (hi : i + 1 < c.length) :
    surgeryNegOne (invSurgeryNegOne c i) (i + 1) = c := by
  have hsp := surgeryShift_splice 1 (c.take i) (c.drop (i + 2)) (c[i] - 1) (-1) (c[i + 1] - 1)
  rw [List.length_take_of_le (by omega), ← invSurgeryNegOne_eq hi] at hsp
  change surgeryNegOne (invSurgeryNegOne c i) (i + 1) = _ at hsp
  rw [hsp]; simp only [sub_add_cancel]; exact (list_split_pair c hi).symm

/-- `surgeryZero` at `i + 1` is a left inverse to `invSurgeryZeroSub` at `i`
(when `i < c.length`). -/
theorem surgeryZero_invSurgeryZeroSub {c : List ℤ} {i : ℕ} (hi : i < c.length) (z : ℤ) :
    surgeryZero (invSurgeryZeroSub c i z) (i + 1) = c := by
  have hsp := surgeryZero_splice (c.take i) (c.drop (i + 1)) (c[i] - z) 0 z
  rw [List.length_take_of_le (by omega), ← invSurgeryZeroSub_eq hi z] at hsp
  rw [hsp]; simp only [sub_add_cancel]; exact (list_split_single c hi).symm

/-- `surgeryZero` at `i + 1` is a left inverse to `invSurgeryZeroAdd` at `i`
(when `i < c.length`). -/
theorem surgeryZero_invSurgeryZeroAdd {c : List ℤ} {i : ℕ} (hi : i < c.length) (z : ℤ) :
    surgeryZero (invSurgeryZeroAdd c i z) (i + 1) = c := by
  rw [invSurgeryZeroAdd_eq_invSurgeryZeroSub hi z]
  exact surgeryZero_invSurgeryZeroSub hi (c[i] - z)

/-- On an interior index `1 ≤ i`, `i + 1 < c.length` with `c[i] = 1`, `invSurgeryOne` at `i - 1`
is a left inverse to `surgeryOne` at `i`. -/
theorem invSurgeryOne_surgeryOne {c : List ℤ} {i : ℕ} (hi₀ : 1 ≤ i)
    (hi₁ : i + 1 < c.length) (hci : c[i] = 1) : invSurgeryOne (surgeryOne c i) (i - 1) = c := by
  have hsp := invSurgeryShift_splice 1 (c.take (i - 1)) (c.drop (i + 2))
    (c[i - 1] - 1) (c[i + 1] - 1)
  rw [List.length_take_of_le (by omega), ← surgeryOne_interior hi₀ hi₁] at hsp
  change invSurgeryOne (surgeryOne c i) (i - 1) = _ at hsp
  rw [hsp]; simpa [hci] using (list_split_interior c hi₀ hi₁).symm

/-- On an interior index `1 ≤ i`, `i + 1 < c.length` with `c[i] = -1`, `invSurgeryNegOne` at
`i - 1` is a left inverse to `surgeryNegOne` at `i`. -/
theorem invSurgeryNegOne_surgeryNegOne {c : List ℤ} {i : ℕ} (hi₀ : 1 ≤ i)
    (hi₁ : i + 1 < c.length) (hci : c[i] = -1) :
    invSurgeryNegOne (surgeryNegOne c i) (i - 1) = c := by
  have hsp := invSurgeryShift_splice (-1) (c.take (i - 1)) (c.drop (i + 2))
    (c[i - 1] + 1) (c[i + 1] + 1)
  rw [List.length_take_of_le (by omega), ← surgeryNegOne_interior hi₀ hi₁] at hsp
  change invSurgeryNegOne (surgeryNegOne c i) (i - 1) = _ at hsp
  rw [hsp]; simpa [hci, sub_eq_add_neg] using (list_split_interior c hi₀ hi₁).symm

/-- On an interior index `1 ≤ i`, `i + 1 < c.length` with `c[i] = 0`, `invSurgeryZeroSub` at
`i - 1` with `z = c[i + 1]` is a left inverse to `surgeryZero` at `i`. -/
theorem invSurgeryZeroSub_surgeryZero {c : List ℤ} {i : ℕ} (hi₀ : 1 ≤ i)
    (hi₁ : i + 1 < c.length) (hci : c[i] = 0) :
    invSurgeryZeroSub (surgeryZero c i) (i - 1) c[i + 1] = c := by
  have hsp := invSurgeryZeroSub_splice (c.take (i - 1)) (c.drop (i + 2))
    (c[i - 1] + c[i + 1]) c[i + 1]
  rw [List.length_take_of_le (by omega), ← surgeryZero_interior hi₀ hi₁] at hsp
  rw [hsp]; simpa [hci] using (list_split_interior c hi₀ hi₁).symm

/-- On an interior index `1 ≤ i`, `i + 1 < c.length` with `c[i] = 0`, `invSurgeryZeroAdd` at
`i - 1` with `z = c[i - 1]` is a left inverse to `surgeryZero` at `i`. -/
theorem invSurgeryZeroAdd_surgeryZero {c : List ℤ} {i : ℕ} (hi₀ : 1 ≤ i)
    (hi₁ : i + 1 < c.length) (hci : c[i] = 0) :
    invSurgeryZeroAdd (surgeryZero c i) (i - 1) c[i - 1] = c := by
  have hlen : (surgeryZero c i).length = c.length - 2 := surgeryZero_length (by omega) (by omega)
  have hlt : i - 1 < (surgeryZero c i).length := by omega
  have hg : (surgeryZero c i)[i - 1]'hlt = c[i - 1] + c[i + 1] := by
    simp only [surgeryZero_interior hi₀ hi₁]
    have hu : (c.take (i - 1)).length = i - 1 := List.length_take_of_le (by omega)
    simpa using splice_getElem_eq (u := c.take (i - 1)) (mid := [c[i - 1] + c[i + 1]])
      (v := c.drop (i + 2)) hu (idx := 0) (by simp) (by simp [hu])
  have hsub : c[i - 1] = (surgeryZero c i)[i - 1]'hlt - c[i + 1] := by rw [hg]; omega
  rw [hsub, invSurgeryZeroAdd_sub_eq_invSurgeryZeroSub hlt]
  exact invSurgeryZeroSub_surgeryZero hi₀ hi₁ hci

/-- Boundary left-inverse recovery for `surgeryOne` at `i = 0` via rotation. -/
theorem invSurgeryOne_surgeryOne_zero_rotate {c : List ℤ} (h : 3 ≤ c.length) (hc0 : c[0] = 1) :
    (invSurgeryOne ((surgeryOne c 0).rotate 1) (c.length - 3)).rotate (c.length - 2) = c := by
  set mid := (c.drop 2).dropLast
  have hmid : mid.length = c.length - 3 := by simp [mid, List.length_dropLast]; omega
  have hrot1 : (surgeryOne c 0).rotate 1 = mid ++ [c[c.length - 1] - 1, c[1] - 1] := by
    have hr := List.rotate_append_length_eq [c[1] - 1] (mid ++ [c[c.length - 1] - 1])
    simp only [List.length_singleton] at hr
    rw [surgeryOne_zero h, List.append_assoc, hr]; simp [mid, List.append_assoc]
  have hsp := invSurgeryShift_splice 1 mid [] (c[c.length - 1] - 1) (c[1] - 1)
  rw [hmid, List.append_nil, ← hrot1] at hsp
  change invSurgeryOne ((surgeryOne c 0).rotate 1) (c.length - 3) = _ at hsp
  rw [hsp]
  have hlen_m : (mid ++ [c[c.length - 1]]).length = c.length - 2 := by simp [hmid]; omega
  have hr2 := List.rotate_append_length_eq (mid ++ [c[c.length - 1]]) [(1 : ℤ), c[1]]
  rw [hlen_m] at hr2; simp only [List.append_nil, sub_add_cancel]
  rw [show mid ++ [c[c.length - 1], (1 : ℤ), c[1]] =
      (mid ++ [c[c.length - 1]]) ++ [(1 : ℤ), c[1]] by simp, hr2, ← hc0]
  simpa [mid, List.append_assoc] using (list_split_boundaries c h).symm

/-- Boundary left-inverse recovery for `surgeryOne` at `i = c.length - 1` via rotation. -/
theorem invSurgeryOne_surgeryOne_last_rotate {c : List ℤ} (h : 3 ≤ c.length)
    (hclast : c[c.length - 1] = 1) :
    (invSurgeryOne ((surgeryOne c (c.length - 1)).rotate (c.length - 2)) 0).rotate 2 = c := by
  set mid := (c.drop 1).dropLast.dropLast
  have hmid : mid.length = c.length - 3 := by simp [mid, List.length_dropLast]; omega
  have hlen_app : ([c[0] - 1] ++ mid).length = c.length - 2 := by simp [hmid]; omega
  have hrot1 : (surgeryOne c (c.length - 1)).rotate (c.length - 2) =
      [c[c.length - 2] - 1, c[0] - 1] ++ mid := by
    have hr := List.rotate_append_length_eq ([c[0] - 1] ++ mid) [c[c.length - 2] - 1]
    rw [hlen_app] at hr; rw [surgeryOne_last h, hr]; simp [mid]
  have hsp := invSurgeryShift_splice 1 [] mid (c[c.length - 2] - 1) (c[0] - 1)
  rw [List.length_nil, List.nil_append, ← hrot1] at hsp
  change invSurgeryOne ((surgeryOne c (c.length - 1)).rotate (c.length - 2)) 0 = _ at hsp
  rw [hsp]
  have hr2 := List.rotate_append_length_eq [c[c.length - 2], (1 : ℤ)] ([c[0]] ++ mid)
  simp only [List.length_cons, List.length_nil, List.nil_append, sub_add_cancel] at hr2 ⊢
  rw [show [c[c.length - 2], (1 : ℤ), c[0]] ++ mid =
      [c[c.length - 2], (1 : ℤ)] ++ ([c[0]] ++ mid) by simp, hr2, ← hclast]
  simpa [mid, List.append_assoc] using (list_split_boundaries_right c h).symm

/-- Boundary left-inverse recovery for `surgeryZero` at `i = 0` via rotation. -/
theorem invSurgeryZeroSub_surgeryZero_zero_rotate {c : List ℤ} (h : 3 ≤ c.length)
    (hc0 : c[0] = 0) :
    (invSurgeryZeroSub (surgeryZero c 0) (c.length - 3) c[1]).rotate (c.length - 2) = c := by
  set mid := (c.drop 2).dropLast
  have hmid : mid.length = c.length - 3 := by simp [mid, List.length_dropLast]; omega
  have hsp := invSurgeryZeroSub_splice mid [] (c[c.length - 1] + c[1]) c[1]
  rw [hmid, List.append_nil, ← surgeryZero_zero h] at hsp; rw [hsp]
  have hlen_m : (mid ++ [c[c.length - 1]]).length = c.length - 2 := by simp [hmid]; omega
  have hr := List.rotate_append_length_eq (mid ++ [c[c.length - 1]]) [(0 : ℤ), c[1]]
  rw [hlen_m] at hr; simp only [add_sub_cancel_right, List.append_nil]
  rw [show mid ++ [c[c.length - 1], (0 : ℤ), c[1]] =
      (mid ++ [c[c.length - 1]]) ++ [(0 : ℤ), c[1]] by simp, hr, ← hc0]
  simpa [mid, List.append_assoc] using (list_split_boundaries c h).symm

/-- Boundary left-inverse recovery for `surgeryZero` at `i = c.length - 1` via rotation. -/
theorem invSurgeryZeroSub_surgeryZero_last_rotate {c : List ℤ} (h : 3 ≤ c.length)
    (hclast : c[c.length - 1] = 0) :
    (invSurgeryZeroSub (surgeryZero c (c.length - 1)) 0 c[0]).rotate 2 = c := by
  set mid := (c.drop 1).dropLast.dropLast
  have hsp := invSurgeryZeroSub_splice [] mid (c[c.length - 2] + c[0]) c[0]
  rw [List.length_nil, List.nil_append, ← surgeryZero_last h] at hsp; rw [hsp]
  have hr := List.rotate_append_length_eq [c[c.length - 2], (0 : ℤ)] ([c[0]] ++ mid)
  simp only [List.length_cons, List.length_nil, List.nil_append, add_sub_cancel_right] at hr ⊢
  rw [show [c[c.length - 2], (0 : ℤ), c[0]] ++ mid =
      [c[c.length - 2], (0 : ℤ)] ++ ([c[0]] ++ mid) by simp, hr, ← hclast]
  simpa [mid, List.append_assoc] using (list_split_boundaries_right c h).symm

end Surgery

end Papers.arxiv_2104_01274.Matrix
