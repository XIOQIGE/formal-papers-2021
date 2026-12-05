module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven T. Dougherty, Joe Gildea, Adrian
   Korban, Adam M. Roberts, "Group LCD and Group Reversible LCD Codes", arXiv:2108.05056 (v1),
   https://arxiv.org/abs/2108.05056. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.InformationTheory.Coding.LCD
public import Papers.arxiv_2108_05056.Defs
public import Papers.arxiv_2108_05056.GrayAndHull

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix Normal Forms and Dihedral $D_6$ Classification for Group LCD Codes

This module formalizes Section 3 (Example 2) and Section 4 (Equations (7)–(12)) of Dougherty,
Gildea, Korban, and Roberts (`arXiv:2108.05056v1`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

1. **Right-shift circulant matrices (`rightCirculant`)**:
   Following Section 2.2 (`main.tex` L167), $\mathrm{circ}(\alpha_1, \dots, \alpha_n)$ shifts each
   row one position to the right (`(rightCirculant w) i j = w (j - i)`), whereas Mathlib's
   `Matrix.circulant w` shifts to the left (`w (i - j)`). When `w (-m) = w m`, both matrices are
   symmetric and coincide.
2. **Example 2 — Binary dihedral $D_6$ group LCD codes (`main.tex` L346–400)**:
   Over $\mathbb{F}_2 D_6$, the involution condition $v = v^T$ forces $\alpha_{a^2} = \alpha_a$,
   reducing the 6-parameter matrix $\sigma(v)$ to the 5-parameter matrix $\sigma'(v)$. Across all
   $2^5 = 32$ symmetric group ring elements, `groupCode v` is LCD if and only if it equals one of
   the four binary dihedral LCD codes $C_1, C_2, C_3, C_4$ of dimensions $0, 6, 4, 2$.
3. **Section 4 — Structured matrix forms of $\sigma(v)$ when $v = v^T$ (`main.tex` L402–468)**:
   * Cyclic groups $C_{2k}$ and $C_{2k+1}$ (Equations (7)–(8)): palindromic circulant matrices.
   * Dihedral groups $D_{2n}$ ($n = 2k$ and $n = 2k+1$) under the ordering
     $\{e, a, \dots, a^{n-1}, b, ab, \dots, a^{n-1}b\}$ (Equations (9)–(10)): block form
     $\begin{pmatrix} A & B \\ B^T & A^T \end{pmatrix}$ with $A, B$ right-circulant and $A^T = A$.
   * Dihedral groups $D_{2n}$ ($n = 2k$ and $n = 2k+1$) under the ordering
     $\{e, a, \dots, a^{n-1}, b, ba, \dots, ba^{n-1}\}$ (Equations (11)–(12)): block form
     $\begin{pmatrix} A & B \\ B & A \end{pmatrix}$ with $A$ right-circulant ($A^T = A$) and
     $B$ reverse-circulant.

## Main declarations

* `rightCirculant`, `rightCirculant_apply`, `rightCirculant_transpose_eq_circulant`,
  `rightCirculant_eq_circulant_of_even`, `rightCirculant_transpose_of_even`.
* `dihedral3Equiv`, `example2SymmetricMat`, `example2Elem`,
  `groupRingTranspose_eq_self_dihedral3_coeff_r_two`,
  `sigmaMatrix_dihedral3_eq_example2SymmetricMat`, `example2Mat1`, `example2Mat2`,
  `example2Mat3`, `example2Mat4`, `example2Elem1`, `example2Elem2`, `example2Elem3`,
  `example2Elem4`, `example2Code1_isLCD_and_isLeftGCode`,
  `example2Code2_isLCD_and_isLeftGCode`, `example2Code3_isLCD_and_isLeftGCode`,
  `example2Code4_isLCD_and_isLeftGCode`, `example2_classification`,
  `example2_classification_all`.
* `cyclicCoeff`, `sigmaMatrix_multiplicative_zmod_eq_rightCirculant`,
  `cyclicCoeff_neg_of_groupRingTranspose_eq_self`, `sigmaMatrix_cyclic_even`,
  `sigmaMatrix_cyclic_odd`.
* `dihedralEquivAB`, `dihedralEquivBA`, `dihedralRotCoeff`, `dihedralReflABCoeff`,
  `dihedralReflBACoeff`, `sigmaMatrix_dihedral_ab_eq_fromBlocks`,
  `sigmaMatrix_dihedral_ba_eq_fromBlocks`, `sigmaMatrix_dihedral_ab_even`,
  `sigmaMatrix_dihedral_ab_odd`, `sigmaMatrix_dihedral_ba_even`,
  `sigmaMatrix_dihedral_ba_odd`.

## Source correspondence

* `main.tex` (`arXiv:2108.05056v1`):
  * Section 2.2 (L167): `rightCirculant` (right-shift circulant convention).
  * Section 3, Example 2 (L346–400): `dihedral3Equiv`, `example2SymmetricMat`,
    `sigmaMatrix_dihedral3_eq_example2SymmetricMat`, `example2Mat1`–`example2Mat4`,
    `example2Elem1`–`example2Elem4`, `example2_classification`.
  * Section 4, Item 1, Equation (7) (L406–410): `sigmaMatrix_cyclic_even`.
  * Section 4, Item 2, Equation (8) (L413–417): `sigmaMatrix_cyclic_odd`.
  * Section 4, Item 3, Equation (9) (L420–430): `sigmaMatrix_dihedral_ab_even`.
  * Section 4, Item 4, Equation (10) (L432–442): `sigmaMatrix_dihedral_ab_odd`.
  * Section 4, Item 5, Equation (11) (L444–454): `sigmaMatrix_dihedral_ba_even`.
  * Section 4, Item 6, Equation (12) (L456–466): `sigmaMatrix_dihedral_ba_odd`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2108_05056

/-! ### 1. Right-shift circulant matrices -/

section RightCirculant

variable {α n : Type*}

/-- The right-shift circulant matrix `rightCirculant w` with first row `w`, where each row is
shifted one position to the right relative to the preceding row:
`(rightCirculant w) i j = w (j - i)`. -/
@[expose] def rightCirculant [Sub n] (w : n → α) : Matrix n n α :=
  Matrix.of fun i j ↦ w (j - i)

/-- Entry evaluation of `rightCirculant`. -/
@[simp]
theorem rightCirculant_apply [Sub n] (w : n → α) (i j : n) :
    rightCirculant w i j = w (j - i) :=
  rfl

/-- Transposing `rightCirculant w` yields Mathlib's left-shift `Matrix.circulant w`. -/
theorem rightCirculant_transpose_eq_circulant [Sub n] (w : n → α) :
    (rightCirculant w)ᵀ = Matrix.circulant w := by
  ext i j
  rfl

/-- When `w` is an even function (`w (-m) = w m`), the right-shift circulant matrix
`rightCirculant w` equals Mathlib's left-shift `Matrix.circulant w`. -/
theorem rightCirculant_eq_circulant_of_even [AddGroup n] (w : n → α)
    (hw : ∀ m : n, w (-m) = w m) :
    rightCirculant w = Matrix.circulant w := by
  ext i j
  simp only [rightCirculant_apply, Matrix.circulant_apply]
  rw [← hw (j - i), neg_sub]

/-- When `w` is an even function (`w (-m) = w m`), `rightCirculant w` is symmetric:
`(rightCirculant w)ᵀ = rightCirculant w`. -/
theorem rightCirculant_transpose_of_even [AddGroup n] (w : n → α)
    (hw : ∀ m : n, w (-m) = w m) :
    (rightCirculant w)ᵀ = rightCirculant w := by
  rw [rightCirculant_transpose_eq_circulant, rightCirculant_eq_circulant_of_even w hw]

end RightCirculant

/-! ### 2. Example 2: Binary dihedral $D_6$ group LCD codes -/

section Example2

/-- Ordering of `DihedralGroup 3` by `Fin 6` as `(r 0, r 1, r 2, sr 0, sr 2, sr 1)`, matching
`(1, a, a^2, b, ab, a^2 b)` (since $a b = \mathrm{r}(1)\mathrm{sr}(0) = \mathrm{sr}(2)$ and
$a^2 b = \mathrm{r}(2)\mathrm{sr}(0) = \mathrm{sr}(1)$) in Section 3, Example 2 of
`arXiv:2108.05056v1`. -/
@[expose] def dihedral3Equiv : Fin 6 ≃ DihedralGroup 3 where
  toFun
    | ⟨0, _⟩ => DihedralGroup.r 0
    | ⟨1, _⟩ => DihedralGroup.r 1
    | ⟨2, _⟩ => DihedralGroup.r 2
    | ⟨3, _⟩ => DihedralGroup.sr 0
    | ⟨4, _⟩ => DihedralGroup.sr 2
    | ⟨5, _⟩ => DihedralGroup.sr 1
  invFun
    | DihedralGroup.r 0 => 0
    | DihedralGroup.r 1 => 1
    | DihedralGroup.r 2 => 2
    | DihedralGroup.sr 0 => 3
    | DihedralGroup.sr 2 => 4
    | DihedralGroup.sr 1 => 5
  left_inv i := by
    fin_cases i <;> rfl
  right_inv g := by
    rcases g with i | i <;> fin_cases i <;> rfl

@[simp] theorem dihedral3Equiv_zero : dihedral3Equiv 0 = DihedralGroup.r 0 := rfl
@[simp] theorem dihedral3Equiv_one : dihedral3Equiv 1 = DihedralGroup.r 1 := rfl
@[simp] theorem dihedral3Equiv_two : dihedral3Equiv 2 = DihedralGroup.r 2 := rfl
@[simp] theorem dihedral3Equiv_three : dihedral3Equiv 3 = DihedralGroup.sr 0 := rfl
@[simp] theorem dihedral3Equiv_four : dihedral3Equiv 4 = DihedralGroup.sr 2 := rfl
@[simp] theorem dihedral3Equiv_five : dihedral3Equiv 5 = DihedralGroup.sr 1 := rfl

/-- Entry lookup for the 5-parameter matrix $\sigma'(v)$ on `Fin 6`. -/
@[expose] def example2SymmetricMat (α₁ αa αb αab αa2b : ZMod 2) :
    Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => α₁
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => αa
    | 3, 4 | 3, 5 | 4, 3 | 4, 5 | 5, 3 | 5, 4 => αa
    | 0, 3 | 1, 4 | 2, 5 | 3, 0 | 4, 1 | 5, 2 => αb
    | 0, 4 | 1, 5 | 2, 3 | 3, 2 | 4, 0 | 5, 1 => αab
    | 0, 5 | 1, 3 | 2, 4 | 3, 1 | 4, 2 | 5, 0 => αa2b

/-- The 5-parameter symmetric group ring element in $\mathbb{F}_2 D_6$ with coefficients
$(\alpha_1, \alpha_a, \alpha_a, \alpha_b, \alpha_{ab}, \alpha_{a^2b})$ where
$ab = \mathrm{sr}(2)$ and $a^2 b = \mathrm{sr}(1)$. -/
@[expose] noncomputable def example2Elem (α₁ αa αb αab αa2b : ZMod 2) :
    MonoidAlgebra (ZMod 2) (DihedralGroup 3) :=
  MonoidAlgebra.single (DihedralGroup.r 0) α₁ +
    MonoidAlgebra.single (DihedralGroup.r 1) αa +
    MonoidAlgebra.single (DihedralGroup.r 2) αa +
    MonoidAlgebra.single (DihedralGroup.sr 0) αb +
    MonoidAlgebra.single (DihedralGroup.sr 2) αab +
    MonoidAlgebra.single (DihedralGroup.sr 1) αa2b

/-- In $\mathbb{F}_2 D_6$, the condition $v^T = v$ forces the coefficients of $a^2$ (`r 2`) and
$a$ (`r 1`) to coincide. -/
theorem groupRingTranspose_eq_self_dihedral3_coeff_r_two
    {v : MonoidAlgebra (ZMod 2) (DihedralGroup 3)} (hv : groupRingTranspose v = v) :
    v.coeff (DihedralGroup.r 2) = v.coeff (DihedralGroup.r 1) := by
  have h1 : (DihedralGroup.r (1 : ZMod 3))⁻¹ = DihedralGroup.r 2 := by
    rw [DihedralGroup.inv_r]
    rfl
  calc
    v.coeff (DihedralGroup.r 2) = v.coeff (DihedralGroup.r 1)⁻¹ := by rw [h1]
    _ = (groupRingTranspose v).coeff (DihedralGroup.r 1) := (groupRingTranspose_coeff v _).symm
    _ = v.coeff (DihedralGroup.r 1) := by rw [hv]

private theorem single_coeff_eq_ite {g h : DihedralGroup 3} (a : ZMod 2) :
    (MonoidAlgebra.single g a).coeff h = if g = h then a else 0 := by
  classical
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem example2Elem_coeff_apply (α₁ αa αb αab αa2b : ZMod 2) (g : DihedralGroup 3) :
    (example2Elem α₁ αa αb αab αa2b).coeff g =
      (if DihedralGroup.r 0 = g then α₁ else 0) +
      (if DihedralGroup.r 1 = g then αa else 0) +
      (if DihedralGroup.r 2 = g then αa else 0) +
      (if DihedralGroup.sr 0 = g then αb else 0) +
      (if DihedralGroup.sr 2 = g then αab else 0) +
      (if DihedralGroup.sr 1 = g then αa2b else 0) := by
  simp only [example2Elem, MonoidAlgebra.coeff_add, Finsupp.add_apply, single_coeff_eq_ite]

private theorem ite_eq_zero_of_ne {α : Type*} [Zero α] {p : Prop} [Decidable p]
    (h : ¬ p) (a : α) : (if p then a else 0) = 0 := ite_eq_right h

private theorem ite_eq_self_of_eq {α : Type*} [Zero α] {p : Prop} [Decidable p]
    (h : p) (a : α) : (if p then a else 0) = a := ite_eq_left h

private theorem example2Elem_coeff (α₁ αa αb αab αa2b : ZMod 2) :
    (example2Elem α₁ αa αb αab αa2b).coeff (DihedralGroup.r 0) = α₁ ∧
    (example2Elem α₁ αa αb αab αa2b).coeff (DihedralGroup.r 1) = αa ∧
    (example2Elem α₁ αa αb αab αa2b).coeff (DihedralGroup.r 2) = αa ∧
    (example2Elem α₁ αa αb αab αa2b).coeff (DihedralGroup.sr 0) = αb ∧
    (example2Elem α₁ αa αb αab αa2b).coeff (DihedralGroup.sr 2) = αab ∧
    (example2Elem α₁ αa αb αab αa2b).coeff (DihedralGroup.sr 1) = αa2b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [example2Elem_coeff_apply,
      ite_eq_self_of_eq (rfl : DihedralGroup.r 0 = DihedralGroup.r 0),
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 1 ≠ DihedralGroup.r 0),
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 2 ≠ DihedralGroup.r 0),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 0 ≠ DihedralGroup.r 0),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 2 ≠ DihedralGroup.r 0),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 1 ≠ DihedralGroup.r 0)]
    ring
  · rw [example2Elem_coeff_apply,
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 0 ≠ DihedralGroup.r 1),
      ite_eq_self_of_eq (rfl : DihedralGroup.r 1 = DihedralGroup.r 1),
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 2 ≠ DihedralGroup.r 1),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 0 ≠ DihedralGroup.r 1),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 2 ≠ DihedralGroup.r 1),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 1 ≠ DihedralGroup.r 1)]
    ring
  · rw [example2Elem_coeff_apply,
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 0 ≠ DihedralGroup.r 2),
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 1 ≠ DihedralGroup.r 2),
      ite_eq_self_of_eq (rfl : DihedralGroup.r 2 = DihedralGroup.r 2),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 0 ≠ DihedralGroup.r 2),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 2 ≠ DihedralGroup.r 2),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 1 ≠ DihedralGroup.r 2)]
    ring
  · rw [example2Elem_coeff_apply,
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 0 ≠ DihedralGroup.sr 0),
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 1 ≠ DihedralGroup.sr 0),
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 2 ≠ DihedralGroup.sr 0),
      ite_eq_self_of_eq (rfl : DihedralGroup.sr 0 = DihedralGroup.sr 0),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 2 ≠ DihedralGroup.sr 0),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 1 ≠ DihedralGroup.sr 0)]
    ring
  · rw [example2Elem_coeff_apply,
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 0 ≠ DihedralGroup.sr 2),
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 1 ≠ DihedralGroup.sr 2),
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 2 ≠ DihedralGroup.sr 2),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 0 ≠ DihedralGroup.sr 2),
      ite_eq_self_of_eq (rfl : DihedralGroup.sr 2 = DihedralGroup.sr 2),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 1 ≠ DihedralGroup.sr 2)]
    ring
  · rw [example2Elem_coeff_apply,
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 0 ≠ DihedralGroup.sr 1),
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 1 ≠ DihedralGroup.sr 1),
      ite_eq_zero_of_ne (by decide : DihedralGroup.r 2 ≠ DihedralGroup.sr 1),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 0 ≠ DihedralGroup.sr 1),
      ite_eq_zero_of_ne (by decide : DihedralGroup.sr 2 ≠ DihedralGroup.sr 1),
      ite_eq_self_of_eq (rfl : DihedralGroup.sr 1 = DihedralGroup.sr 1)]
    ring

private def example2Table (i j : Fin 6) : DihedralGroup 3 :=
  (dihedral3Equiv i)⁻¹ * dihedral3Equiv j

private def example2Expected (i j : Fin 6) : DihedralGroup 3 :=
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => DihedralGroup.r 0
  | 0, 1 | 1, 2 | 2, 0 | 3, 5 | 4, 3 | 5, 4 => DihedralGroup.r 1
  | 0, 2 | 1, 0 | 2, 1 | 3, 4 | 4, 5 | 5, 3 => DihedralGroup.r 2
  | 0, 3 | 1, 4 | 2, 5 | 3, 0 | 4, 1 | 5, 2 => DihedralGroup.sr 0
  | 0, 4 | 1, 5 | 2, 3 | 3, 2 | 4, 0 | 5, 1 => DihedralGroup.sr 2
  | 0, 5 | 1, 3 | 2, 4 | 3, 1 | 4, 2 | 5, 0 => DihedralGroup.sr 1

private theorem example2Table_eq (i j : Fin 6) :
    example2Table i j = example2Expected i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- For any $v \in \mathbb{F}_2 D_6$ satisfying $v^T = v$, the matrix $\sigma(v)$ ordered by
`dihedral3Equiv` equals the 5-parameter matrix $\sigma'(v)$ (`main.tex` L357–364). -/
theorem sigmaMatrix_dihedral3_eq_example2SymmetricMat
    {v : MonoidAlgebra (ZMod 2) (DihedralGroup 3)} (hv : groupRingTranspose v = v) :
    (sigmaMatrix v).submatrix dihedral3Equiv dihedral3Equiv =
      example2SymmetricMat
        (v.coeff (DihedralGroup.r 0))
        (v.coeff (DihedralGroup.r 1))
        (v.coeff (DihedralGroup.sr 0))
        (v.coeff (DihedralGroup.sr 2))
        (v.coeff (DihedralGroup.sr 1)) := by
  have hr2 := groupRingTranspose_eq_self_dihedral3_coeff_r_two hv
  ext i j
  change v.coeff (example2Table i j) =
    example2SymmetricMat (v.coeff (DihedralGroup.r 0)) (v.coeff (DihedralGroup.r 1))
      (v.coeff (DihedralGroup.sr 0)) (v.coeff (DihedralGroup.sr 2))
      (v.coeff (DihedralGroup.sr 1)) i j
  rw [example2Table_eq]
  fin_cases i <;> fin_cases j <;> simp [example2Expected, example2SymmetricMat, hr2]

private theorem dihedral3_cases (g : DihedralGroup 3) :
    g = DihedralGroup.r 0 ∨ g = DihedralGroup.r 1 ∨ g = DihedralGroup.r 2 ∨
      g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 1 ∨ g = DihedralGroup.sr 2 := by
  revert g
  decide

/-- Every `example2Elem α₁ αa αb αab αa2b` is fixed by `groupRingTranspose`. -/
theorem groupRingTranspose_example2Elem (α₁ αa αb αab αa2b : ZMod 2) :
    groupRingTranspose (example2Elem α₁ αa αb αab αa2b) =
      example2Elem α₁ αa αb αab αa2b := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := example2Elem_coeff α₁ αa αb αab αa2b
  ext g
  change (groupRingTranspose (example2Elem α₁ αa αb αab αa2b)).coeff g =
    (example2Elem α₁ αa αb αab αa2b).coeff g
  rw [groupRingTranspose_coeff]
  rcases dihedral3_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [DihedralGroup.inv_r, neg_zero]
  · rw [DihedralGroup.inv_r, show (-1 : ZMod 3) = 2 by decide, c2, c1]
  · rw [DihedralGroup.inv_r, show (-2 : ZMod 3) = 1 by decide, c1, c2]
  · rw [DihedralGroup.inv_sr]
  · rw [DihedralGroup.inv_sr]
  · rw [DihedralGroup.inv_sr]

/-- Every symmetric element $v \in \mathbb{F}_2 D_6$ ($v^T = v$) equals `example2Elem` for its
five independent coefficients. -/
theorem eq_example2Elem_of_groupRingTranspose_eq_self
    {v : MonoidAlgebra (ZMod 2) (DihedralGroup 3)} (hv : groupRingTranspose v = v) :
    v = example2Elem
      (v.coeff (DihedralGroup.r 0))
      (v.coeff (DihedralGroup.r 1))
      (v.coeff (DihedralGroup.sr 0))
      (v.coeff (DihedralGroup.sr 2))
      (v.coeff (DihedralGroup.sr 1)) := by
  have hr2 := groupRingTranspose_eq_self_dihedral3_coeff_r_two hv
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := example2Elem_coeff
    (v.coeff (DihedralGroup.r 0)) (v.coeff (DihedralGroup.r 1))
    (v.coeff (DihedralGroup.sr 0)) (v.coeff (DihedralGroup.sr 2))
    (v.coeff (DihedralGroup.sr 1))
  ext g
  rcases g with i | i <;> fin_cases i
  · exact c0.symm
  · exact c1.symm
  · exact hr2.trans c2.symm
  · exact c3.symm
  · exact c5.symm
  · exact c4.symm

/-- The matrix of `example2Elem α₁ αa αb αab αa2b` under `dihedral3Equiv` is
`example2SymmetricMat α₁ αa αb αab αa2b`. -/
theorem sigmaMatrix_example2Elem (α₁ αa αb αab αa2b : ZMod 2) :
    (sigmaMatrix (example2Elem α₁ αa αb αab αa2b)).submatrix dihedral3Equiv dihedral3Equiv =
      example2SymmetricMat α₁ αa αb αab αa2b := by
  obtain ⟨c0, c1, _, c3, c4, c5⟩ := example2Elem_coeff α₁ αa αb αab αa2b
  rw [sigmaMatrix_dihedral3_eq_example2SymmetricMat
    (groupRingTranspose_example2Elem α₁ αa αb αab αa2b), c0, c1, c3, c4, c5]

/-- First generator matrix $C_1$ (the zero matrix) in Example 2 (`main.tex` L368–375). -/
@[expose] def example2Mat1 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  example2SymmetricMat 0 0 0 0 0

/-- Second generator matrix $C_2$ (a permutation matrix of rank 6) in Example 2
(`main.tex` L375–382). -/
@[expose] def example2Mat2 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  example2SymmetricMat 0 0 0 0 1

/-- Third generator matrix $C_3$ (rank 4) in Example 2 (`main.tex` L382–389). -/
@[expose] def example2Mat3 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  example2SymmetricMat 0 0 0 1 1

/-- Fourth generator matrix $C_4$ (rank 2) in Example 2 (`main.tex` L391–398). -/
@[expose] def example2Mat4 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  example2SymmetricMat 0 0 1 1 1

/-- Symmetric element $v_1 = 0 \in \mathbb{F}_2 D_6$ generating `example2Mat1`. -/
@[expose] noncomputable def example2Elem1 : MonoidAlgebra (ZMod 2) (DihedralGroup 3) :=
  example2Elem 0 0 0 0 0

/-- Symmetric element $v_2 = a^2 b \in \mathbb{F}_2 D_6$ generating `example2Mat2`. -/
@[expose] noncomputable def example2Elem2 : MonoidAlgebra (ZMod 2) (DihedralGroup 3) :=
  example2Elem 0 0 0 0 1

/-- Symmetric element $v_3 = ab + a^2 b \in \mathbb{F}_2 D_6$ generating `example2Mat3`. -/
@[expose] noncomputable def example2Elem3 : MonoidAlgebra (ZMod 2) (DihedralGroup 3) :=
  example2Elem 0 0 0 1 1

/-- Symmetric element $v_4 = b + ab + a^2 b \in \mathbb{F}_2 D_6$ generating `example2Mat4`. -/
@[expose] noncomputable def example2Elem4 : MonoidAlgebra (ZMod 2) (DihedralGroup 3) :=
  example2Elem 0 0 1 1 1

theorem groupRingTranspose_example2Elem1 : groupRingTranspose example2Elem1 = example2Elem1 :=
  groupRingTranspose_example2Elem 0 0 0 0 0

theorem groupRingTranspose_example2Elem2 : groupRingTranspose example2Elem2 = example2Elem2 :=
  groupRingTranspose_example2Elem 0 0 0 0 1

theorem groupRingTranspose_example2Elem3 : groupRingTranspose example2Elem3 = example2Elem3 :=
  groupRingTranspose_example2Elem 0 0 0 1 1

theorem groupRingTranspose_example2Elem4 : groupRingTranspose example2Elem4 = example2Elem4 :=
  groupRingTranspose_example2Elem 0 0 1 1 1

theorem sigmaMatrix_example2Elem1 :
    (sigmaMatrix example2Elem1).submatrix dihedral3Equiv dihedral3Equiv = example2Mat1 :=
  sigmaMatrix_example2Elem 0 0 0 0 0

theorem sigmaMatrix_example2Elem2 :
    (sigmaMatrix example2Elem2).submatrix dihedral3Equiv dihedral3Equiv = example2Mat2 :=
  sigmaMatrix_example2Elem 0 0 0 0 1

theorem sigmaMatrix_example2Elem3 :
    (sigmaMatrix example2Elem3).submatrix dihedral3Equiv dihedral3Equiv = example2Mat3 :=
  sigmaMatrix_example2Elem 0 0 0 1 1

theorem sigmaMatrix_example2Elem4 :
    (sigmaMatrix example2Elem4).submatrix dihedral3Equiv dihedral3Equiv = example2Mat4 :=
  sigmaMatrix_example2Elem 0 0 1 1 1

private def bitVec6 (n : ℕ) (i : Fin 6) : ZMod 2 :=
  (((n >>> i.val) &&& 1 : ℕ) : ZMod 2)

private theorem bitVec6_surjective (c : Fin 6 → ZMod 2) :
    ∃ n < 64, bitVec6 n = c := by
  have h0 := ZMod.val_lt (c 0); have h1 := ZMod.val_lt (c 1); have h2 := ZMod.val_lt (c 2)
  have h3 := ZMod.val_lt (c 3); have h4 := ZMod.val_lt (c 4); have h5 := ZMod.val_lt (c 5)
  let m : ℕ :=
    (c 0).val + 2 * (c 1).val + 4 * (c 2).val +
      8 * (c 3).val + 16 * (c 4).val + 32 * (c 5).val
  refine ⟨m, by omega, ?_⟩
  ext i
  fin_cases i
  · have hbit : ((m >>> 0) &&& 1) = (c 0).val := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; dsimp [m]; omega
    change (((m >>> 0) &&& 1 : ℕ) : ZMod 2) = c 0
    rw [hbit, ZMod.natCast_zmod_val]
  · have hbit : ((m >>> 1) &&& 1) = (c 1).val := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; dsimp [m]; omega
    change (((m >>> 1) &&& 1 : ℕ) : ZMod 2) = c 1
    rw [hbit, ZMod.natCast_zmod_val]
  · have hbit : ((m >>> 2) &&& 1) = (c 2).val := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; dsimp [m]; omega
    change (((m >>> 2) &&& 1 : ℕ) : ZMod 2) = c 2
    rw [hbit, ZMod.natCast_zmod_val]
  · have hbit : ((m >>> 3) &&& 1) = (c 3).val := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; dsimp [m]; omega
    change (((m >>> 3) &&& 1 : ℕ) : ZMod 2) = c 3
    rw [hbit, ZMod.natCast_zmod_val]
  · have hbit : ((m >>> 4) &&& 1) = (c 4).val := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; dsimp [m]; omega
    change (((m >>> 4) &&& 1 : ℕ) : ZMod 2) = c 4
    rw [hbit, ZMod.natCast_zmod_val]
  · have hbit : ((m >>> 5) &&& 1) = (c 5).val := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; dsimp [m]; omega
    change (((m >>> 5) &&& 1 : ℕ) : ZMod 2) = c 5
    rw [hbit, ZMod.natCast_zmod_val]

private def bitVec5 (m : ℕ) (i : Fin 5) : ZMod 2 :=
  (((m >>> i.val) &&& 1 : ℕ) : ZMod 2)

private theorem bitVec5_surjective (c : Fin 5 → ZMod 2) :
    ∃ m < 32, bitVec5 m = c := by
  have h0 := ZMod.val_lt (c 0); have h1 := ZMod.val_lt (c 1); have h2 := ZMod.val_lt (c 2)
  have h3 := ZMod.val_lt (c 3); have h4 := ZMod.val_lt (c 4)
  let n : ℕ :=
    (c 0).val + 2 * (c 1).val + 4 * (c 2).val + 8 * (c 3).val + 16 * (c 4).val
  refine ⟨n, by omega, ?_⟩
  ext i
  fin_cases i
  · have hbit : ((n >>> 0) &&& 1) = (c 0).val := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; dsimp [n]; omega
    change (((n >>> 0) &&& 1 : ℕ) : ZMod 2) = c 0
    rw [hbit, ZMod.natCast_zmod_val]
  · have hbit : ((n >>> 1) &&& 1) = (c 1).val := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; dsimp [n]; omega
    change (((n >>> 1) &&& 1 : ℕ) : ZMod 2) = c 1
    rw [hbit, ZMod.natCast_zmod_val]
  · have hbit : ((n >>> 2) &&& 1) = (c 2).val := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; dsimp [n]; omega
    change (((n >>> 2) &&& 1 : ℕ) : ZMod 2) = c 2
    rw [hbit, ZMod.natCast_zmod_val]
  · have hbit : ((n >>> 3) &&& 1) = (c 3).val := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; dsimp [n]; omega
    change (((n >>> 3) &&& 1 : ℕ) : ZMod 2) = c 3
    rw [hbit, ZMod.natCast_zmod_val]
  · have hbit : ((n >>> 4) &&& 1) = (c 4).val := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; dsimp [n]; omega
    change (((n >>> 4) &&& 1 : ℕ) : ZMod 2) = c 4
    rw [hbit, ZMod.natCast_zmod_val]

private def vecMul6 (c : Fin 6 → ZMod 2) (M : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (j : Fin 6) : ZMod 2 :=
  c 0 * M 0 j + c 1 * M 1 j + c 2 * M 2 j + c 3 * M 3 j + c 4 * M 4 j + c 5 * M 5 j

private theorem vecMul6_eq_vecMul (c : Fin 6 → ZMod 2)
    (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) :
    vecMul6 c M = Matrix.vecMul c M := by
  ext j
  simp only [vecMul6, Matrix.vecMul, dotProduct, Fin.sum_univ_six, add_assoc]

private def dot6 (u v : Fin 6 → ZMod 2) : ZMod 2 :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5

private theorem dot6_eq_dotProduct (u v : Fin 6 → ZMod 2) :
    dot6 u v = u ⬝ᵥ v := by
  simp only [dot6, dotProduct, Fin.sum_univ_six, add_assoc]

private def rowCode6 (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) :
    Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range M)

private theorem mem_rowCode6_iff (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) (x : Fin 6 → ZMod 2) :
    x ∈ rowCode6 M ↔ ∃ n < 64, vecMul6 (bitVec6 n) M = x := by
  change x ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin 6 ↦ M i) ↔ _
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨n, hn, hnc⟩ := bitVec6_surjective (fun i ↦ c i)
    refine ⟨n, hn, ?_⟩
    rw [hnc, vecMul6_eq_vecMul]
    ext j
    simp [Matrix.vecMul, dotProduct, Finsupp.sum_fintype]
  · rintro ⟨n, _, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm (bitVec6 n), ?_⟩
    rw [vecMul6_eq_vecMul]
    ext j
    simp [Matrix.vecMul, dotProduct, Finsupp.sum_fintype]

private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allLt k p

private theorem allLt_iff (k : ℕ) (p : ℕ → Bool) :
    allLt k p = true ↔ ∀ n < k, p n = true := by
  induction k with
  | zero =>
    simp [allLt]
  | succ k ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ n hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | rfl
      · exact hlt n h
      · exact hk
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun n hn ↦ h n (Nat.lt_succ_of_lt hn)⟩

private def anyLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p k || anyLt k p

private theorem anyLt_iff (k : ℕ) (p : ℕ → Bool) :
    anyLt k p = true ↔ ∃ n < k, p n = true := by
  induction k with
  | zero =>
    simp [anyLt]
  | succ k ih =>
    simp only [anyLt, Bool.or_eq_true, ih]
    constructor
    · rintro (hk | ⟨n, hn, hpn⟩)
      · exact ⟨k, Nat.lt_succ_self k, hk⟩
      · exact ⟨n, Nat.lt_succ_of_lt hn, hpn⟩
    · rintro ⟨n, hn, hpn⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | rfl
      · exact Or.inr ⟨n, h, hpn⟩
      · exact Or.inl hpn

private def isLCDBool (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) : Bool :=
  allLt 64 fun n ↦
    !(allLt 64 fun m ↦ decide (dot6 (vecMul6 (bitVec6 m) M) (vecMul6 (bitVec6 n) M) = 0)) ||
      decide (vecMul6 (bitVec6 n) M = 0)

private theorem rowCode6_isLCD_iff (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) :
    (rowCode6 M).IsLCD ↔ isLCDBool M = true := by
  rw [Submodule.isLCD_iff_forall]
  simp only [isLCDBool, allLt_iff, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
  constructor
  · intro h n hn
    by_cases hperp : ∀ m < 64, dot6 (vecMul6 (bitVec6 m) M) (vecMul6 (bitVec6 n) M) = 0
    · right
      apply h (vecMul6 (bitVec6 n) M) ((mem_rowCode6_iff M _).mpr ⟨n, hn, rfl⟩)
      intro y hy
      obtain ⟨m, hm, rfl⟩ := (mem_rowCode6_iff M y).mp hy
      rw [← dot6_eq_dotProduct]
      exact hperp m hm
    · left
      exact hperp
  · intro h x hx hperp
    obtain ⟨n, hn, rfl⟩ := (mem_rowCode6_iff M x).mp hx
    rcases h n hn with hne | h0
    · exfalso
      apply hne
      intro m hm
      rw [dot6_eq_dotProduct]
      exact hperp _ ((mem_rowCode6_iff M _).mpr ⟨m, hm, rfl⟩)
    · exact h0

private def fin6OfNat (i : ℕ) : Fin 6 :=
  ⟨i % 6, Nat.mod_lt i (by decide)⟩

private theorem fin6OfNat_of_lt {i : ℕ} (hi : i < 6) :
    fin6OfNat i = ⟨i, hi⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hi)

private def isRowCodeEqBool (M₁ M₂ : Matrix (Fin 6) (Fin 6) (ZMod 2)) : Bool :=
  (allLt 6 fun i ↦ anyLt 64 fun n ↦ decide (vecMul6 (bitVec6 n) M₂ = M₁ (fin6OfNat i))) &&
    (allLt 6 fun i ↦ anyLt 64 fun n ↦ decide (vecMul6 (bitVec6 n) M₁ = M₂ (fin6OfNat i)))

private theorem rowCode6_eq_iff (M₁ M₂ : Matrix (Fin 6) (Fin 6) (ZMod 2)) :
    rowCode6 M₁ = rowCode6 M₂ ↔ isRowCodeEqBool M₁ M₂ = true := by
  simp only [isRowCodeEqBool, Bool.and_eq_true, allLt_iff, anyLt_iff, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hmem : M₁ ⟨i, hi⟩ ∈ rowCode6 M₂ := h ▸ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      rw [fin6OfNat_of_lt hi]
      exact (mem_rowCode6_iff M₂ _).mp hmem
    · have hmem : M₂ ⟨i, hi⟩ ∈ rowCode6 M₁ := h.symm ▸ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      rw [fin6OfNat_of_lt hi]
      exact (mem_rowCode6_iff M₁ _).mp hmem
  · rintro ⟨h12, h21⟩
    apply le_antisymm
    · rw [rowCode6, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h' := h12 i.val i.isLt
      rw [fin6OfNat_of_lt i.isLt] at h'
      exact (mem_rowCode6_iff M₂ _).mpr h'
    · rw [rowCode6, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h' := h21 i.val i.isLt
      rw [fin6OfNat_of_lt i.isLt] at h'
      exact (mem_rowCode6_iff M₁ _).mpr h'

private theorem mem_groupCode_iff_comp_mem_rowCode6
    (v : MonoidAlgebra (ZMod 2) (DihedralGroup 3)) (w : DihedralGroup 3 → ZMod 2) :
    w ∈ groupCode v ↔
      (w ∘ dihedral3Equiv) ∈
        rowCode6 ((sigmaMatrix v).submatrix dihedral3Equiv dihedral3Equiv) := by
  rw [groupCode_eq_range_vecMulLinear, LinearMap.mem_range, mem_rowCode6_iff]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨n, hnlt, hn⟩ := bitVec6_surjective (c ∘ dihedral3Equiv)
    refine ⟨n, hnlt, ?_⟩
    ext j
    have hnj := congrFun hn
    rw [vecMul6_eq_vecMul]
    simp only [Matrix.vecMulLinear_apply, Function.comp_apply, Matrix.vecMul, dotProduct,
      Matrix.submatrix_apply]
    rw [← Equiv.sum_comp dihedral3Equiv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hnj i]
    rfl
  · rintro ⟨n, _, hn⟩
    refine ⟨bitVec6 n ∘ dihedral3Equiv.symm, ?_⟩
    ext g
    obtain ⟨j, rfl⟩ := dihedral3Equiv.surjective g
    have hnj := congrFun hn j
    rw [vecMul6_eq_vecMul] at hnj
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Function.comp_apply] at hnj
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Function.comp_apply]
    rw [← Equiv.sum_comp dihedral3Equiv]
    exact hnj

private theorem groupCode_dihedral3_isLCD_iff
    (v : MonoidAlgebra (ZMod 2) (DihedralGroup 3)) :
    (groupCode v).IsLCD ↔
      (rowCode6 ((sigmaMatrix v).submatrix dihedral3Equiv dihedral3Equiv)).IsLCD := by
  rw [Submodule.isLCD_iff_forall, Submodule.isLCD_iff_forall]
  constructor
  · intro h x hx hperp
    have hx' : (x ∘ dihedral3Equiv.symm) ∈ groupCode v := by
      rw [mem_groupCode_iff_comp_mem_rowCode6]
      simpa [Function.comp_def] using hx
    have h0 := h (x ∘ dihedral3Equiv.symm) hx' fun y hy ↦ by
      have hy' := (mem_groupCode_iff_comp_mem_rowCode6 v y).mp hy
      have hd := hperp (y ∘ dihedral3Equiv) hy'
      simp only [dotProduct] at hd ⊢
      rw [← Equiv.sum_comp dihedral3Equiv]
      simpa [Function.comp_apply] using hd
    ext i
    have h0i := congrFun h0 (dihedral3Equiv i)
    simpa using h0i
  · intro h x hx hperp
    have hx' := (mem_groupCode_iff_comp_mem_rowCode6 v x).mp hx
    have h0 := h (x ∘ dihedral3Equiv) hx' fun y hy ↦ by
      have hy' : (y ∘ dihedral3Equiv.symm) ∈ groupCode v := by
        rw [mem_groupCode_iff_comp_mem_rowCode6]
        simpa [Function.comp_def] using hy
      have hd := hperp (y ∘ dihedral3Equiv.symm) hy'
      simp only [dotProduct] at hd ⊢
      rw [← Equiv.sum_comp dihedral3Equiv] at hd
      simpa [Function.comp_apply] using hd
    ext g
    obtain ⟨i, rfl⟩ := dihedral3Equiv.surjective g
    exact congrFun h0 i

private theorem groupCode_dihedral3_eq_iff
    (u v : MonoidAlgebra (ZMod 2) (DihedralGroup 3)) :
    groupCode u = groupCode v ↔
      rowCode6 ((sigmaMatrix u).submatrix dihedral3Equiv dihedral3Equiv) =
        rowCode6 ((sigmaMatrix v).submatrix dihedral3Equiv dihedral3Equiv) := by
  constructor
  · intro h
    ext x
    have hx1 : x ∈ rowCode6 ((sigmaMatrix u).submatrix dihedral3Equiv dihedral3Equiv) ↔
        (x ∘ dihedral3Equiv.symm) ∈ groupCode u := by
      rw [mem_groupCode_iff_comp_mem_rowCode6]
      simp [Function.comp_def]
    have hx2 : x ∈ rowCode6 ((sigmaMatrix v).submatrix dihedral3Equiv dihedral3Equiv) ↔
        (x ∘ dihedral3Equiv.symm) ∈ groupCode v := by
      rw [mem_groupCode_iff_comp_mem_rowCode6]
      simp [Function.comp_def]
    rw [hx1, hx2, h]
  · intro h
    ext w
    rw [mem_groupCode_iff_comp_mem_rowCode6, mem_groupCode_iff_comp_mem_rowCode6, h]

/-- `groupCode example2Elem1` ($C_1$) is an LCD left $D_6$-code (`main.tex` L368–375). -/
theorem example2Code1_isLCD_and_isLeftGCode :
    (groupCode example2Elem1).IsLCD ∧ IsLeftGCode (groupCode example2Elem1) := by
  refine ⟨?_, isLeftGCode_groupCode example2Elem1⟩
  rw [groupCode_dihedral3_isLCD_iff, sigmaMatrix_example2Elem1, rowCode6_isLCD_iff]
  rfl

/-- `groupCode example2Elem2` ($C_2$) is an LCD left $D_6$-code (`main.tex` L375–382). -/
theorem example2Code2_isLCD_and_isLeftGCode :
    (groupCode example2Elem2).IsLCD ∧ IsLeftGCode (groupCode example2Elem2) := by
  refine ⟨?_, isLeftGCode_groupCode example2Elem2⟩
  rw [groupCode_dihedral3_isLCD_iff, sigmaMatrix_example2Elem2, rowCode6_isLCD_iff]
  rfl

/-- `groupCode example2Elem3` ($C_3$) is an LCD left $D_6$-code (`main.tex` L382–389). -/
theorem example2Code3_isLCD_and_isLeftGCode :
    (groupCode example2Elem3).IsLCD ∧ IsLeftGCode (groupCode example2Elem3) := by
  refine ⟨?_, isLeftGCode_groupCode example2Elem3⟩
  rw [groupCode_dihedral3_isLCD_iff, sigmaMatrix_example2Elem3, rowCode6_isLCD_iff]
  rfl

/-- `groupCode example2Elem4` ($C_4$) is an LCD left $D_6$-code (`main.tex` L391–398). -/
theorem example2Code4_isLCD_and_isLeftGCode :
    (groupCode example2Elem4).IsLCD ∧ IsLeftGCode (groupCode example2Elem4) := by
  refine ⟨?_, isLeftGCode_groupCode example2Elem4⟩
  rw [groupCode_dihedral3_isLCD_iff, sigmaMatrix_example2Elem4, rowCode6_isLCD_iff]
  rfl

private def example2CheckPred (m : ℕ) : Bool :=
  let M := example2SymmetricMat
    (bitVec5 m 0) (bitVec5 m 1) (bitVec5 m 2) (bitVec5 m 3) (bitVec5 m 4)
  isLCDBool M ==
    (isRowCodeEqBool M example2Mat1 ||
     isRowCodeEqBool M example2Mat2 ||
     isRowCodeEqBool M example2Mat3 ||
     isRowCodeEqBool M example2Mat4)

private theorem example2_check_chunk0 :
    allLt 8 (fun i ↦ example2CheckPred i) = true := rfl

private theorem example2_check_chunk1 :
    allLt 8 (fun i ↦ example2CheckPred (8 + i)) = true := rfl

private theorem example2_check_chunk2 :
    allLt 8 (fun i ↦ example2CheckPred (16 + i)) = true := rfl

private theorem example2_check_chunk3 :
    allLt 8 (fun i ↦ example2CheckPred (24 + i)) = true := rfl

private theorem example2_exhaustive_check :
    ∀ m < 32, example2CheckPred m = true := by
  intro m hm
  by_cases h0 : m < 8
  · exact (allLt_iff 8 _).mp example2_check_chunk0 m h0
  · by_cases h1 : m < 16
    · have := (allLt_iff 8 _).mp example2_check_chunk1 (m - 8) (by omega)
      rwa [show 8 + (m - 8) = m by omega] at this
    · by_cases h2 : m < 24
      · have := (allLt_iff 8 _).mp example2_check_chunk2 (m - 16) (by omega)
        rwa [show 16 + (m - 16) = m by omega] at this
      · have := (allLt_iff 8 _).mp example2_check_chunk3 (m - 24) (by omega)
        rwa [show 24 + (m - 24) = m by omega] at this

/-- Complete classification in Example 2 (`main.tex` L367–400): for any $v \in \mathbb{F}_2 D_6$
with $v^T = v$, the group code $C(v)$ is LCD if and only if $C(v)$ is one of the four codes
$C(v_1), C(v_2), C(v_3), C(v_4)$. -/
theorem example2_classification (v : MonoidAlgebra (ZMod 2) (DihedralGroup 3))
    (hv : groupRingTranspose v = v) :
    (groupCode v).IsLCD ↔
      groupCode v = groupCode example2Elem1 ∨
      groupCode v = groupCode example2Elem2 ∨
      groupCode v = groupCode example2Elem3 ∨
      groupCode v = groupCode example2Elem4 := by
  rw [groupCode_dihedral3_isLCD_iff,
    groupCode_dihedral3_eq_iff v example2Elem1,
    groupCode_dihedral3_eq_iff v example2Elem2,
    groupCode_dihedral3_eq_iff v example2Elem3,
    groupCode_dihedral3_eq_iff v example2Elem4,
    sigmaMatrix_dihedral3_eq_example2SymmetricMat hv,
    sigmaMatrix_example2Elem1, sigmaMatrix_example2Elem2,
    sigmaMatrix_example2Elem3, sigmaMatrix_example2Elem4,
    rowCode6_isLCD_iff, rowCode6_eq_iff, rowCode6_eq_iff, rowCode6_eq_iff, rowCode6_eq_iff]
  let c : Fin 5 → ZMod 2 :=
    ![v.coeff (DihedralGroup.r 0), v.coeff (DihedralGroup.r 1),
      v.coeff (DihedralGroup.sr 0), v.coeff (DihedralGroup.sr 2),
      v.coeff (DihedralGroup.sr 1)]
  obtain ⟨m, hmlt, hm⟩ := bitVec5_surjective c
  have h0 : bitVec5 m 0 = v.coeff (DihedralGroup.r 0) := congrFun hm 0
  have h1 : bitVec5 m 1 = v.coeff (DihedralGroup.r 1) := congrFun hm 1
  have h2 : bitVec5 m 2 = v.coeff (DihedralGroup.sr 0) := congrFun hm 2
  have h3 : bitVec5 m 3 = v.coeff (DihedralGroup.sr 2) := congrFun hm 3
  have h4 : bitVec5 m 4 = v.coeff (DihedralGroup.sr 1) := congrFun hm 4
  rw [← h0, ← h1, ← h2, ← h3, ← h4]
  have hcheck := example2_exhaustive_check m hmlt
  dsimp [example2CheckPred] at hcheck
  rw [beq_iff_eq] at hcheck
  rw [hcheck]
  simp only [Bool.or_eq_true, or_assoc]

/-- Complete classification in Example 2 over all of $\mathbb{F}_2 D_6$ (`main.tex` L367–400):
for any $v \in \mathbb{F}_2 D_6$ (without assuming $v^T = v$ a priori), $C(v)$ is LCD if and
only if $C(v)$ is one of the four symmetric dihedral group codes $C(v_1), C(v_2), C(v_3),
C(v_4)$. -/
theorem example2_classification_all (v : MonoidAlgebra (ZMod 2) (DihedralGroup 3)) :
    (groupCode v).IsLCD ↔
      groupCode v = groupCode example2Elem1 ∨
      groupCode v = groupCode example2Elem2 ∨
      groupCode v = groupCode example2Elem3 ∨
      groupCode v = groupCode example2Elem4 := by
  constructor
  · intro hlcd
    obtain ⟨e, _, hsym, hcode⟩ := exists_symmetric_idempotent_of_isLCD v hlcd
    rw [hcode] at hlcd ⊢
    exact (example2_classification e hsym).mp hlcd
  · rintro (h | h | h | h) <;> rw [h]
    · exact example2Code1_isLCD_and_isLeftGCode.1
    · exact example2Code2_isLCD_and_isLeftGCode.1
    · exact example2Code3_isLCD_and_isLeftGCode.1
    · exact example2Code4_isLCD_and_isLeftGCode.1

end Example2

/-! ### 3. Section 4: Matrix forms of $\sigma(v)$ with $v = v^T$ for cyclic and dihedral groups -/

section Section4Helpers

private theorem even_zmod_two_mul_midpoint {α : Type*} (k : ℕ) (w : ZMod (2 * k) → α)
    (hw : ∀ i : ZMod (2 * k), w (-i) = w i) (j : ZMod (2 * k)) :
    w ((k : ZMod (2 * k)) + j) = w ((k : ZMod (2 * k)) - j) := by
  have h2k : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self (2 * k)
  have hneg : -((k : ZMod (2 * k)) + j) = (k : ZMod (2 * k)) - j := by
    apply neg_eq_of_add_eq_zero_right
    calc
      ((k : ZMod (2 * k)) + j) + ((k : ZMod (2 * k)) - j) =
          ((2 * k : ℕ) : ZMod (2 * k)) := by
        push_cast
        ring
      _ = 0 := h2k
  rw [← hw ((k : ZMod (2 * k)) + j), hneg]

private theorem even_zmod_two_mul_add_one_midpoint {α : Type*} (k : ℕ) (w : ZMod (2 * k + 1) → α)
    (hw : ∀ i : ZMod (2 * k + 1), w (-i) = w i) (j : ZMod (2 * k + 1)) :
    w ((k : ZMod (2 * k + 1)) + 1 + j) = w ((k : ZMod (2 * k + 1)) - j) := by
  have h2k1 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self (2 * k + 1)
  have hneg : -((k : ZMod (2 * k + 1)) + 1 + j) = (k : ZMod (2 * k + 1)) - j := by
    apply neg_eq_of_add_eq_zero_right
    calc
      ((k : ZMod (2 * k + 1)) + 1 + j) + ((k : ZMod (2 * k + 1)) - j) =
          ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) := by
        push_cast
        ring
      _ = 0 := h2k1
  rw [← hw ((k : ZMod (2 * k + 1)) + 1 + j), hneg]

end Section4Helpers

section Section4Cyclic

variable {R : Type*} [CommRing R]

/-- The first-row coefficient vector $(\alpha_e, \alpha_a, \dots, \alpha_{a^{m-1}})$ of an element
$v \in R C_m$ where $C_m = \mathrm{Multiplicative}(\mathrm{ZMod}\ m)$. -/
@[expose] noncomputable def cyclicCoeff {m : ℕ}
    (v : MonoidAlgebra R (Multiplicative (ZMod m))) (i : ZMod m) : R :=
  v.coeff (Multiplicative.ofAdd i)

/-- Over $C_m = \mathrm{Multiplicative}(\mathrm{ZMod}\ m)$, reindexing $\sigma(v)$ along
`Multiplicative.ofAdd` gives `rightCirculant (cyclicCoeff v)`. -/
theorem sigmaMatrix_multiplicative_zmod_eq_rightCirculant {m : ℕ}
    (v : MonoidAlgebra R (Multiplicative (ZMod m))) :
    (sigmaMatrix v).submatrix Multiplicative.ofAdd Multiplicative.ofAdd =
      rightCirculant (cyclicCoeff v) := by
  ext i j
  simp only [Matrix.submatrix_apply, sigmaMatrix_apply, rightCirculant_apply, cyclicCoeff,
    ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]

/-- When $v^T = v$ in $R C_m$, the coefficient sequence `cyclicCoeff v` is even:
`cyclicCoeff v (-i) = cyclicCoeff v i`. -/
theorem cyclicCoeff_neg_of_groupRingTranspose_eq_self {m : ℕ}
    {v : MonoidAlgebra R (Multiplicative (ZMod m))} (hv : groupRingTranspose v = v)
    (i : ZMod m) :
    cyclicCoeff v (-i) = cyclicCoeff v i := by
  calc
    cyclicCoeff v (-i) = v.coeff (Multiplicative.ofAdd i)⁻¹ := by
      simp [cyclicCoeff, ofAdd_neg]
    _ = (groupRingTranspose v).coeff (Multiplicative.ofAdd i) :=
      (groupRingTranspose_coeff v _).symm
    _ = cyclicCoeff v i := by
      rw [hv]
      rfl

/-- **Section 4, Item 1 (`main.tex` L406–410, Equation (7))**:
For $C_{2k} = \mathrm{Multiplicative}(\mathrm{ZMod}(2k))$ and $v \in R C_{2k}$ with $v^T = v$,
$\sigma(v)$ is the palindromic circulant matrix
$\mathrm{circ}(\alpha_e, \alpha_a, \dots, \alpha_{a^k}, \alpha_{a^{k-1}}, \dots, \alpha_a)$. -/
theorem sigmaMatrix_cyclic_even (k : ℕ)
    (v : MonoidAlgebra R (Multiplicative (ZMod (2 * k))))
    (hv : groupRingTranspose v = v) :
    (sigmaMatrix v).submatrix Multiplicative.ofAdd Multiplicative.ofAdd =
        rightCirculant (cyclicCoeff v) ∧
      (sigmaMatrix v).submatrix Multiplicative.ofAdd Multiplicative.ofAdd =
        Matrix.circulant (cyclicCoeff v) ∧
      (∀ i : ZMod (2 * k), cyclicCoeff v (-i) = cyclicCoeff v i) ∧
      (∀ j : ZMod (2 * k),
        cyclicCoeff v ((k : ZMod (2 * k)) + j) = cyclicCoeff v ((k : ZMod (2 * k)) - j)) := by
  have heven := cyclicCoeff_neg_of_groupRingTranspose_eq_self hv
  exact ⟨sigmaMatrix_multiplicative_zmod_eq_rightCirculant v,
    by rw [sigmaMatrix_multiplicative_zmod_eq_rightCirculant,
      rightCirculant_eq_circulant_of_even _ heven],
    heven, even_zmod_two_mul_midpoint k (cyclicCoeff v) heven⟩

/-- **Section 4, Item 2 (`main.tex` L413–417, Equation (8))**:
For $C_{2k+1} = \mathrm{Multiplicative}(\mathrm{ZMod}(2k+1))$ and $v \in R C_{2k+1}$ with
$v^T = v$, $\sigma(v)$ is the palindromic circulant matrix
$\mathrm{circ}(\alpha_e, \alpha_a, \dots, \alpha_{a^k}, \alpha_{a^k}, \alpha_{a^{k-1}}, \dots,
\alpha_a)$. -/
theorem sigmaMatrix_cyclic_odd (k : ℕ)
    (v : MonoidAlgebra R (Multiplicative (ZMod (2 * k + 1))))
    (hv : groupRingTranspose v = v) :
    (sigmaMatrix v).submatrix Multiplicative.ofAdd Multiplicative.ofAdd =
        rightCirculant (cyclicCoeff v) ∧
      (sigmaMatrix v).submatrix Multiplicative.ofAdd Multiplicative.ofAdd =
        Matrix.circulant (cyclicCoeff v) ∧
      (∀ i : ZMod (2 * k + 1), cyclicCoeff v (-i) = cyclicCoeff v i) ∧
      (∀ j : ZMod (2 * k + 1),
        cyclicCoeff v ((k : ZMod (2 * k + 1)) + 1 + j) =
          cyclicCoeff v ((k : ZMod (2 * k + 1)) - j)) := by
  have heven := cyclicCoeff_neg_of_groupRingTranspose_eq_self hv
  exact ⟨sigmaMatrix_multiplicative_zmod_eq_rightCirculant v,
    by rw [sigmaMatrix_multiplicative_zmod_eq_rightCirculant,
      rightCirculant_eq_circulant_of_even _ heven],
    heven, even_zmod_two_mul_add_one_midpoint k (cyclicCoeff v) heven⟩

end Section4Cyclic

section Section4Dihedral

variable {R : Type*} [CommRing R]

/-- Listing $\{e, a, \dots, a^{n-1}, b, ab, \dots, a^{n-1}b\}$ of `DihedralGroup n` indexed by
`ZMod n ⊕ ZMod n`: `Sum.inl i ↦ r i` ($a^i$) and `Sum.inr i ↦ sr (-i)` ($a^i b = r\ i \cdot sr\ 0$).
-/
@[expose] def dihedralEquivAB (n : ℕ) : ZMod n ⊕ ZMod n ≃ DihedralGroup n where
  toFun
    | Sum.inl i => DihedralGroup.r i
    | Sum.inr i => DihedralGroup.sr (-i)
  invFun
    | DihedralGroup.r i => Sum.inl i
    | DihedralGroup.sr i => Sum.inr (-i)
  left_inv x := by
    rcases x with i | i <;> simp
  right_inv g := by
    rcases g with i | i <;> simp

/-- Listing $\{e, a, \dots, a^{n-1}, b, ba, \dots, ba^{n-1}\}$ of `DihedralGroup n` indexed by
`ZMod n ⊕ ZMod n`: `Sum.inl i ↦ r i` ($a^i$) and `Sum.inr i ↦ sr i` ($b a^i = sr\ 0 \cdot r\ i$).
-/
@[expose] def dihedralEquivBA (n : ℕ) : ZMod n ⊕ ZMod n ≃ DihedralGroup n where
  toFun
    | Sum.inl i => DihedralGroup.r i
    | Sum.inr i => DihedralGroup.sr i
  invFun
    | DihedralGroup.r i => Sum.inl i
    | DihedralGroup.sr i => Sum.inr i
  left_inv x := by
    rcases x with i | i <;> rfl
  right_inv g := by
    rcases g with i | i <;> rfl

/-- Rotation coefficients $(\alpha_e, \alpha_a, \dots, \alpha_{a^{n-1}})$ of
$v \in R D_{2n}$. -/
@[expose] noncomputable def dihedralRotCoeff {n : ℕ}
    (v : MonoidAlgebra R (DihedralGroup n)) (i : ZMod n) : R :=
  v.coeff (DihedralGroup.r i)

/-- Reflection coefficients $(\alpha_b, \alpha_{ab}, \dots, \alpha_{a^{n-1}b})$ of
$v \in R D_{2n}$, where $a^i b = \mathrm{r}(i) \cdot \mathrm{sr}(0) = \mathrm{sr}(-i)$. -/
@[expose] noncomputable def dihedralReflABCoeff {n : ℕ}
    (v : MonoidAlgebra R (DihedralGroup n)) (i : ZMod n) : R :=
  v.coeff (DihedralGroup.sr (-i))

/-- Reflection coefficients $(\alpha_b, \alpha_{ba}, \dots, \alpha_{ba^{n-1}})$ of
$v \in R D_{2n}$, where $b a^i = \mathrm{sr}(0) \cdot \mathrm{r}(i) = \mathrm{sr}(i)$. -/
@[expose] noncomputable def dihedralReflBACoeff {n : ℕ}
    (v : MonoidAlgebra R (DihedralGroup n)) (i : ZMod n) : R :=
  v.coeff (DihedralGroup.sr i)

/-- When $v^T = v$ in $R D_{2n}$, the rotation coefficient sequence `dihedralRotCoeff v` is even:
`dihedralRotCoeff v (-i) = dihedralRotCoeff v i`. -/
theorem dihedralRotCoeff_neg_of_groupRingTranspose_eq_self {n : ℕ}
    {v : MonoidAlgebra R (DihedralGroup n)} (hv : groupRingTranspose v = v) (i : ZMod n) :
    dihedralRotCoeff v (-i) = dihedralRotCoeff v i := by
  calc
    dihedralRotCoeff v (-i) = v.coeff (DihedralGroup.r i)⁻¹ := by
      simp [dihedralRotCoeff, DihedralGroup.inv_r]
    _ = (groupRingTranspose v).coeff (DihedralGroup.r i) :=
      (groupRingTranspose_coeff v _).symm
    _ = dihedralRotCoeff v i := by
      rw [hv]
      rfl

/-- Under `dihedralEquivAB n`, $\sigma(v)$ has block form
$\begin{pmatrix} A & B \\ B^T & A^T \end{pmatrix}$ where
$A = \mathrm{rightCirculant}(\mathrm{dihedralRotCoeff}\ v)$ and
$B = \mathrm{rightCirculant}(\mathrm{dihedralReflABCoeff}\ v)$. -/
theorem sigmaMatrix_dihedral_ab_eq_fromBlocks {n : ℕ}
    (v : MonoidAlgebra R (DihedralGroup n)) :
    (sigmaMatrix v).submatrix (dihedralEquivAB n) (dihedralEquivAB n) =
      Matrix.fromBlocks
        (rightCirculant (dihedralRotCoeff v))
        (rightCirculant (dihedralReflABCoeff v))
        (rightCirculant (dihedralReflABCoeff v))ᵀ
        (rightCirculant (dihedralRotCoeff v))ᵀ := by
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · simp [dihedralEquivAB, sigmaMatrix_apply, rightCirculant_apply, dihedralRotCoeff,
      DihedralGroup.inv_r, DihedralGroup.r_mul_r, neg_add_eq_sub]
  · simp [dihedralEquivAB, sigmaMatrix_apply, rightCirculant_apply, dihedralReflABCoeff,
      DihedralGroup.inv_r, DihedralGroup.r_mul_sr, sub_eq_add_neg, add_comm]
  · simp [dihedralEquivAB, sigmaMatrix_apply, rightCirculant_apply, dihedralReflABCoeff,
      DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, sub_eq_add_neg, add_comm]
  · simp [dihedralEquivAB, sigmaMatrix_apply, rightCirculant_apply, dihedralRotCoeff,
      DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, sub_eq_add_neg, add_comm]

/-- Under `dihedralEquivBA n`, $\sigma(v)$ has block form
$\begin{pmatrix} A & B \\ B & A \end{pmatrix}$ where
$A = \mathrm{rightCirculant}(\mathrm{dihedralRotCoeff}\ v)$ and
$B = \mathrm{revCirculant}(\mathrm{dihedralReflBACoeff}\ v)$. -/
theorem sigmaMatrix_dihedral_ba_eq_fromBlocks {n : ℕ}
    (v : MonoidAlgebra R (DihedralGroup n)) :
    (sigmaMatrix v).submatrix (dihedralEquivBA n) (dihedralEquivBA n) =
      Matrix.fromBlocks
        (rightCirculant (dihedralRotCoeff v))
        (revCirculant (dihedralReflBACoeff v))
        (revCirculant (dihedralReflBACoeff v))
        (rightCirculant (dihedralRotCoeff v)) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · simp [dihedralEquivBA, sigmaMatrix_apply, rightCirculant_apply, dihedralRotCoeff,
      DihedralGroup.inv_r, DihedralGroup.r_mul_r, neg_add_eq_sub]
  · simp [dihedralEquivBA, sigmaMatrix_apply, revCirculant_apply, dihedralReflBACoeff,
      DihedralGroup.inv_r, DihedralGroup.r_mul_sr, sub_neg_eq_add, add_comm]
  · simp [dihedralEquivBA, sigmaMatrix_apply, revCirculant_apply, dihedralReflBACoeff,
      DihedralGroup.inv_sr, DihedralGroup.sr_mul_r]
  · simp [dihedralEquivBA, sigmaMatrix_apply, rightCirculant_apply, dihedralRotCoeff,
      DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr]

/-- **Section 4, Item 3 (`main.tex` L420–430, Equation (9))**:
For $D_{2n}$ with $n = 2k$ under the listing
$\{e, a, \dots, a^{n-1}, b, ab, \dots, a^{n-1}b\}$ (`dihedralEquivAB (2 * k)`), if $v^T = v$, then
$\sigma(v) = \begin{pmatrix} A & B \\ B^T & A^T \end{pmatrix}$ where
$A = \mathrm{circ}(\alpha_e, \alpha_a, \dots, \alpha_{a^k}, \alpha_{a^{k-1}}, \dots, \alpha_a)$
satisfies $A^T = A$ and $B = \mathrm{circ}(\alpha_b, \alpha_{ab}, \dots, \alpha_{a^{n-1}b})$. -/
theorem sigmaMatrix_dihedral_ab_even (k : ℕ)
    (v : MonoidAlgebra R (DihedralGroup (2 * k)))
    (hv : groupRingTranspose v = v) :
    let A := rightCirculant (dihedralRotCoeff v)
    let B := rightCirculant (dihedralReflABCoeff v)
    (sigmaMatrix v).submatrix (dihedralEquivAB (2 * k)) (dihedralEquivAB (2 * k)) =
        Matrix.fromBlocks A B Bᵀ Aᵀ ∧
      Aᵀ = A ∧
      A = Matrix.circulant (dihedralRotCoeff v) ∧
      (∀ j : ZMod (2 * k),
        dihedralRotCoeff v ((k : ZMod (2 * k)) + j) =
          dihedralRotCoeff v ((k : ZMod (2 * k)) - j)) := by
  have heven := dihedralRotCoeff_neg_of_groupRingTranspose_eq_self hv
  exact ⟨sigmaMatrix_dihedral_ab_eq_fromBlocks v,
    rightCirculant_transpose_of_even _ heven,
    rightCirculant_eq_circulant_of_even _ heven,
    even_zmod_two_mul_midpoint k (dihedralRotCoeff v) heven⟩

/-- **Section 4, Item 4 (`main.tex` L432–442, Equation (10))**:
For $D_{2n}$ with $n = 2k + 1$ under the listing
$\{e, a, \dots, a^{n-1}, b, ab, \dots, a^{n-1}b\}$ (`dihedralEquivAB (2 * k + 1)`), if $v^T = v$,
then $\sigma(v) = \begin{pmatrix} A & B \\ B^T & A^T \end{pmatrix}$ where
$A = \mathrm{circ}(\alpha_e, \alpha_a, \dots, \alpha_{a^k}, \alpha_{a^k}, \alpha_{a^{k-1}}, \dots,
\alpha_a)$ satisfies $A^T = A$ and
$B = \mathrm{circ}(\alpha_b, \alpha_{ab}, \dots, \alpha_{a^{n-1}b})$. -/
theorem sigmaMatrix_dihedral_ab_odd (k : ℕ)
    (v : MonoidAlgebra R (DihedralGroup (2 * k + 1)))
    (hv : groupRingTranspose v = v) :
    let A := rightCirculant (dihedralRotCoeff v)
    let B := rightCirculant (dihedralReflABCoeff v)
    (sigmaMatrix v).submatrix (dihedralEquivAB (2 * k + 1)) (dihedralEquivAB (2 * k + 1)) =
        Matrix.fromBlocks A B Bᵀ Aᵀ ∧
      Aᵀ = A ∧
      A = Matrix.circulant (dihedralRotCoeff v) ∧
      (∀ j : ZMod (2 * k + 1),
        dihedralRotCoeff v ((k : ZMod (2 * k + 1)) + 1 + j) =
          dihedralRotCoeff v ((k : ZMod (2 * k + 1)) - j)) := by
  have heven := dihedralRotCoeff_neg_of_groupRingTranspose_eq_self hv
  exact ⟨sigmaMatrix_dihedral_ab_eq_fromBlocks v,
    rightCirculant_transpose_of_even _ heven,
    rightCirculant_eq_circulant_of_even _ heven,
    even_zmod_two_mul_add_one_midpoint k (dihedralRotCoeff v) heven⟩

/-- **Section 4, Item 5 (`main.tex` L444–454, Equation (11))**:
For $D_{2n}$ with $n = 2k$ under the listing
$\{e, a, \dots, a^{n-1}, b, ba, \dots, ba^{n-1}\}$ (`dihedralEquivBA (2 * k)`), if $v^T = v$, then
$\sigma(v) = \begin{pmatrix} A & B \\ B & A \end{pmatrix}$ where
$A = \mathrm{circ}(\alpha_e, \alpha_a, \dots, \alpha_{a^k}, \alpha_{a^{k-1}}, \dots, \alpha_a)$
satisfies $A^T = A$ and $B = \mathrm{revcirc}(\alpha_b, \alpha_{ba}, \dots, \alpha_{ba^{n-1}})$
satisfies $B^T = B$. -/
theorem sigmaMatrix_dihedral_ba_even (k : ℕ)
    (v : MonoidAlgebra R (DihedralGroup (2 * k)))
    (hv : groupRingTranspose v = v) :
    let A := rightCirculant (dihedralRotCoeff v)
    let B := revCirculant (dihedralReflBACoeff v)
    (sigmaMatrix v).submatrix (dihedralEquivBA (2 * k)) (dihedralEquivBA (2 * k)) =
        Matrix.fromBlocks A B B A ∧
      Aᵀ = A ∧
      A = Matrix.circulant (dihedralRotCoeff v) ∧
      Bᵀ = B ∧
      (∀ j : ZMod (2 * k),
        dihedralRotCoeff v ((k : ZMod (2 * k)) + j) =
          dihedralRotCoeff v ((k : ZMod (2 * k)) - j)) := by
  have heven := dihedralRotCoeff_neg_of_groupRingTranspose_eq_self hv
  exact ⟨sigmaMatrix_dihedral_ba_eq_fromBlocks v,
    rightCirculant_transpose_of_even _ heven,
    rightCirculant_eq_circulant_of_even _ heven,
    revCirculant_transpose _,
    even_zmod_two_mul_midpoint k (dihedralRotCoeff v) heven⟩

/-- **Section 4, Item 6 (`main.tex` L456–466, Equation (12))**:
For $D_{2n}$ with $n = 2k + 1$ under the listing
$\{e, a, \dots, a^{n-1}, b, ba, \dots, ba^{n-1}\}$ (`dihedralEquivBA (2 * k + 1)`), if $v^T = v$,
then $\sigma(v) = \begin{pmatrix} A & B \\ B & A \end{pmatrix}$ where
$A = \mathrm{circ}(\alpha_e, \alpha_a, \dots, \alpha_{a^k}, \alpha_{a^k}, \alpha_{a^{k-1}}, \dots,
\alpha_a)$ satisfies $A^T = A$ and
$B = \mathrm{revcirc}(\alpha_b, \alpha_{ba}, \dots, \alpha_{ba^{n-1}})$ satisfies $B^T = B$. -/
theorem sigmaMatrix_dihedral_ba_odd (k : ℕ)
    (v : MonoidAlgebra R (DihedralGroup (2 * k + 1)))
    (hv : groupRingTranspose v = v) :
    let A := rightCirculant (dihedralRotCoeff v)
    let B := revCirculant (dihedralReflBACoeff v)
    (sigmaMatrix v).submatrix (dihedralEquivBA (2 * k + 1)) (dihedralEquivBA (2 * k + 1)) =
        Matrix.fromBlocks A B B A ∧
      Aᵀ = A ∧
      A = Matrix.circulant (dihedralRotCoeff v) ∧
      Bᵀ = B ∧
      (∀ j : ZMod (2 * k + 1),
        dihedralRotCoeff v ((k : ZMod (2 * k + 1)) + 1 + j) =
          dihedralRotCoeff v ((k : ZMod (2 * k + 1)) - j)) := by
  have heven := dihedralRotCoeff_neg_of_groupRingTranspose_eq_self hv
  exact ⟨sigmaMatrix_dihedral_ba_eq_fromBlocks v,
    rightCirculant_transpose_of_even _ heven,
    rightCirculant_eq_circulant_of_even _ heven,
    revCirculant_transpose _,
    even_zmod_two_mul_add_one_midpoint k (dihedralRotCoeff v) heven⟩

end Section4Dihedral

end Papers.arxiv_2108_05056
