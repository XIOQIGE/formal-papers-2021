/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2112_07933.CharacteristicPolynomial
public import Papers.arxiv_2112_07933.Conjugation

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.Sl2.Classification

/-!
# Hu–Zhang Conjugation and Irreducible Characteristic Polynomials of $\mathfrak{sl}(2, \mathbb{C})$

This module proves automorphism invariance of the four-variable characteristic polynomial
$f_\varphi(z_0, z_1, z_2, z_3)$ of finite-dimensional representations of
$\mathfrak{sl}(2, \mathbb{C})$, establishes the explicit Hu–Zhang conjugated
$\mathfrak{sl}_2$-triple $(h', e_1', e_2')$ and its evaluation formula \eqref{fbsc}, derives
the closed form \eqref{fpi} for all finite-dimensional irreducible representations, and resolves
the Hu–Zhang conjecture \eqref{fm} together with its off-by-one boundary erratum.

## Main declarations

- **Automorphism invariance and Hu–Zhang conjugation**:
  - `LieAlgebra.Sl2Charpoly.charPolyRep_comp_lieEquiv`,
    `LieAlgebra.Sl2Charpoly.eval_charPolyRep_lieEquiv`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_lieEquiv`: invariance under Lie algebra
    automorphisms of $\mathfrak{sl}(2, \mathbb{C})$.
  - `LieAlgebra.Sl2Charpoly.hzConjP`, `LieAlgebra.Sl2Charpoly.hzConjP_def`,
    `LieAlgebra.Sl2Charpoly.hzConjP_coe`, `LieAlgebra.Sl2Charpoly.hzH'`,
    `LieAlgebra.Sl2Charpoly.hzH'_def`, `LieAlgebra.Sl2Charpoly.hzH'_val`,
    `LieAlgebra.Sl2Charpoly.hzE1'`, `LieAlgebra.Sl2Charpoly.hzE1'_def`,
    `LieAlgebra.Sl2Charpoly.hzE1'_val`, `LieAlgebra.Sl2Charpoly.hzE2'`,
    `LieAlgebra.Sl2Charpoly.hzE2'_def`, `LieAlgebra.Sl2Charpoly.hzE2'_val`: the explicit
    Hu–Zhang conjugation matrix in $GL(2, \mathbb{C})$ and conjugated $\mathfrak{sl}_2$-triple.
  - `LieAlgebra.Sl2Charpoly.conjMatrixLieEquiv_hzConjP_two`,
    `LieAlgebra.Sl2Charpoly.conjMatrixLieEquiv_hzConjP_zero`,
    `LieAlgebra.Sl2Charpoly.conjMatrixLieEquiv_hzConjP_one`,
    `LieAlgebra.Sl2Charpoly.hzH'_eq`,
    `LieAlgebra.Sl2Charpoly.hzE1'_add_hzE2'`,
    `LieAlgebra.Sl2Charpoly.isSl2Triple_hzTriple`.
  - `LieAlgebra.Sl2Charpoly.eval_charPolyRep_hzTriple`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_hzTriple`: formula \eqref{fbsc}.
  - `LieAlgebra.Sl2Charpoly.eval_charPolyRep_one_one_eq`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_one_one_eq`: the symmetry
    $f_\varphi(z_0, z_1, 1, 1) = f_\varphi(z_0, 1, z_1, z_1)$ for any finite-dimensional
    representation.
- **Irreducible characteristic polynomial**:
  - `LieAlgebra.Sl2Charpoly.sl2IrredPoly`, `LieAlgebra.Sl2Charpoly.sl2IrredPoly_def`,
    `LieAlgebra.Sl2Charpoly.sl2IrredPoly_of_dvd_two`,
    `LieAlgebra.Sl2Charpoly.sl2IrredPoly_of_not_dvd_two`,
    `LieAlgebra.Sl2Charpoly.prod_fin_add_one_eq_eval_sl2IrredPoly`.
  - `LieAlgebra.Sl2Charpoly.charPoly_sl2Std`, `LieAlgebra.Sl2Charpoly.charPoly_sl2Std_of_dvd_two`,
    `LieAlgebra.Sl2Charpoly.charPoly_sl2Std_of_not_dvd_two`: formula \eqref{fpi} for standard
    irreducible modules.
  - `LieAlgebra.Sl2Charpoly.charPoly_of_isIrreducible`,
    `LieAlgebra.Sl2Charpoly.charPoly_of_isIrreducible_of_dvd_two`,
    `LieAlgebra.Sl2Charpoly.charPoly_of_isIrreducible_of_not_dvd_two`,
    `LieAlgebra.Sl2Charpoly.charPolyRep_of_isIrreducible`: formula \eqref{fpi} for arbitrary
    finite-dimensional irreducible $\mathfrak{sl}(2, \mathbb{C})$-modules and representations.
- **Hu–Zhang conjecture, erratum, and split form**:
  - `LieAlgebra.Sl2Charpoly.erratum_huZhang_printed_false_zero`,
    `LieAlgebra.Sl2Charpoly.erratum_huZhang_printed_false_one`,
    `LieAlgebra.Sl2Charpoly.erratum_huZhang_printed_false`: disproof of the printed lower index
    $i = 1$.
  - `LieAlgebra.Sl2Charpoly.eval_charPoly_sl2Std_huZhang`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_sl2Std_huZhang_sub`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_sl2Std_huZhang_cpow`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_sl2Std_huZhang_sub_cpow`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_of_isIrreducible_huZhang`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_of_isIrreducible_huZhang_sub`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_of_isIrreducible_huZhang_cpow`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_of_isIrreducible_huZhang_sub_cpow`: the repaired
    product formulas starting at $i = 0$.
  - `LieAlgebra.Sl2Charpoly.eval_charPoly_sl2Std_huZhang_split`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_of_isIrreducible_huZhang_split`: equation \eqref{fm}.
  - `LieAlgebra.Sl2Charpoly.charPoly_sl2Std_two_benchmark`: concrete verification on the
    $3$-dimensional irreducible representation.

## Source correspondence

`main.tex`:
- Section 1, equation `\eqref{fpi}` (lines 388–396): `sl2IrredPoly`, `charPoly_sl2Std`,
  `charPoly_of_isIrreducible`.
- Section 3,  (lines 466–541):
  - Equation `\eqref{fbsc}` (lines 471–499): `hzConjP`, `hzH'`, `hzE1'`, `hzE2'`,
    `isSl2Triple_hzTriple`, `eval_charPolyRep_hzTriple`, `eval_charPoly_hzTriple`.
  - Hu–Zhang formula (lines 466–467, 500–522) and equation `\eqref{fm}` (lines 523–529):
    `eval_charPoly_sl2Std_huZhang`, `eval_charPoly_sl2Std_huZhang_split`,
    `eval_charPoly_of_isIrreducible_huZhang_split`.
  - Remark (lines 532–541): `eval_charPolyRep_one_one_eq`, `eval_charPoly_one_one_eq`.

## Formalization Notes

- Section 3,  (line 467): the printed statement of the Hu–Zhang conjecture
  writes $\prod_{i=1}^{m} (z_0 - (m - 2i)\sqrt{z_1^2 + 1})$, starting the product at $i = 1$
  instead of $i = 0$ (contrast line 522, which has $\prod_{i=0}^{m}$). At $m = 0$, $z_0 = 0$,
  $z_1 = 0$, the LHS is $0$ while the empty product is $1$; at $m = 1$, $z_0 = 0$, $z_1 = 0$, the
  LHS is $-1$ while the RHS is $1$. Formalized in `erratum_huZhang_printed_false_zero`,
  `erratum_huZhang_printed_false_one`, and `erratum_huZhang_printed_false`; the sharp repaired
  theorems index over `Finset.Icc 0 m`.
-/

public section

namespace LieAlgebra.Sl2Charpoly

open LieAlgebra LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Automorphism Invariance and Hu–Zhang Conjugation -/

section AutomorphismInvariance

/-- Composing a finite-dimensional $\mathfrak{sl}(2, \mathbb{C})$-representation with a Lie
algebra automorphism leaves its four-variable characteristic polynomial invariant. -/
theorem charPolyRep_comp_lieEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ) :
    charPolyRep (φ.comp (τ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)) =
      charPolyRep φ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_conj_rep_of_lieEquiv φ τ
  refine charPolyRep_congr e fun x v ↦ ?_
  have hxe := LinearMap.congr_fun (he x) (e v)
  simpa only [LieHom.comp_apply, LieEquiv.coe_toLieHom, LinearMap.comp_apply,
    LinearEquiv.coe_coe, e.symm_apply_apply] using hxe

/-- Evaluating `charPolyRep φ` at `(z₀, z₁, z₂, z₃)` computes the determinant of the pencil along
the image of the standard basis under any Lie automorphism `τ`. -/
theorem eval_charPolyRep_lieEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)
    (z₀ z₁ z₂ z₃ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, z₂, z₃] (charPolyRep φ) =
      LinearMap.det (z₀ • 1 + z₁ • φ (τ (TauCeti.slFinTwoBasis ℂ 2)) +
        z₂ • φ (τ (TauCeti.slFinTwoBasis ℂ 0)) +
        z₃ • φ (τ (TauCeti.slFinTwoBasis ℂ 1))) := by
  rw [← charPolyRep_comp_lieEquiv φ τ, eval_charPolyRep]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    LieHom.comp_apply, LieEquiv.coe_toLieHom]

/-- Evaluating `charPoly ℂ V` at `(z₀, z₁, z₂, z₃)` computes the determinant of the pencil along
the image of the standard basis under any Lie automorphism `τ`. -/
theorem eval_charPoly_lieEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    (τ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)
    (z₀ z₁ z₂ z₃ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, z₂, z₃] (charPoly ℂ V) =
      LinearMap.det (z₀ • 1 +
        z₁ • LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V
          (τ (TauCeti.slFinTwoBasis ℂ 2)) +
        z₂ • LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V
          (τ (TauCeti.slFinTwoBasis ℂ 0)) +
        z₃ • LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V
          (τ (TauCeti.slFinTwoBasis ℂ 1))) := by
  rw [charPoly_def]
  exact eval_charPolyRep_lieEquiv _ τ z₀ z₁ z₂ z₃

end AutomorphismInvariance

section HuZhangTriple

/-- The invertible matrix `[[1, 1], [1, -1]]` in `GL(2, ℂ)` (with determinant `-2 ≠ 0`) that
conjugates the standard $\mathfrak{sl}_2$-triple `(h, e₁, e₂)` to the Hu–Zhang triple
`(h', e₁', e₂')`. -/
noncomputable def hzConjP : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 : ℂ)
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => -1)
    (by rw [Matrix.det_fin_two]; norm_num)

/-- Definitional matrix formula for `hzConjP`. -/
theorem hzConjP_def :
    (hzConjP : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (1 : ℂ)
        | 0, 1 => 1
        | 1, 0 => 1
        | 1, 1 => -1 :=
  (rfl)

/-- Coordinate formula for `hzConjP`. -/
@[simp]
theorem hzConjP_coe (i j : Fin 2) :
    (hzConjP : Matrix (Fin 2) (Fin 2) ℂ) i j = match i, j with
      | 0, 0 => (1 : ℂ)
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => -1 :=
  (rfl)

private theorem hzConjP_inv_coe (i j : Fin 2) :
    ((hzConjP : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) i j =
      match i, j with
        | 0, 0 => (1 / 2 : ℂ)
        | 0, 1 => 1 / 2
        | 1, 0 => 1 / 2
        | 1, 1 => -1 / 2 := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun a b : Fin 2 ↦ match a, b with
      | 0, 0 => (1 / 2 : ℂ)
      | 0, 1 => 1 / 2
      | 1, 0 => 1 / 2
      | 1, 1 => -1 / 2
  have hQ : Q * (hzConjP : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv : (hzConjP : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = Q := by
    calc (hzConjP : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
        = (↑(hzConjP⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) := (Matrix.coe_units_inv hzConjP).symm
      _ = 1 * (↑(hzConjP⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) := (Matrix.one_mul _).symm
      _ = Q * (hzConjP : Matrix (Fin 2) (Fin 2) ℂ) *
            (↑(hzConjP⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
              Matrix (Fin 2) (Fin 2) ℂ) := by rw [hQ]
      _ = Q * ((hzConjP : Matrix (Fin 2) (Fin 2) ℂ) *
            (↑(hzConjP⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
              Matrix (Fin 2) (Fin 2) ℂ)) := Matrix.mul_assoc _ _ _
      _ = Q := by
            rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one]
  rw [hinv]
  rfl

/-- The Hu–Zhang Cartan element $h' = e_1 + e_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in
$\mathfrak{sl}(2, \mathbb{C})$. -/
def hzH' : SpecialLinear.sl (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (0 : ℂ)
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 0,
    by
      refine LinearMap.mem_ker.2 ?_
      rw [Matrix.traceLinearMap_apply, Matrix.trace_fin_two]
      norm_num⟩

/-- Definitional matrix formula for `hzH'`. -/
theorem hzH'_def :
    hzH'.val = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (0 : ℂ)
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 0 :=
  (rfl)

/-- Coordinate formula for `hzH'`. -/
@[simp]
theorem hzH'_val (i j : Fin 2) :
    hzH'.val i j = match i, j with
      | 0, 0 => (0 : ℂ)
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 0 :=
  (rfl)

/-- The Hu–Zhang raising element
$e_1' = \frac{1}{2} \begin{pmatrix} 1 & -1 \\ 1 & -1 \end{pmatrix}$ in
$\mathfrak{sl}(2, \mathbb{C})$. -/
noncomputable def hzE1' : SpecialLinear.sl (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 / 2 : ℂ)
      | 0, 1 => -1 / 2
      | 1, 0 => 1 / 2
      | 1, 1 => -1 / 2,
    by
      refine LinearMap.mem_ker.2 ?_
      rw [Matrix.traceLinearMap_apply, Matrix.trace_fin_two]
      norm_num⟩

/-- Definitional matrix formula for `hzE1'`. -/
theorem hzE1'_def :
    hzE1'.val = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 / 2 : ℂ)
      | 0, 1 => -1 / 2
      | 1, 0 => 1 / 2
      | 1, 1 => -1 / 2 :=
  (rfl)

/-- Coordinate formula for `hzE1'`. -/
@[simp]
theorem hzE1'_val (i j : Fin 2) :
    hzE1'.val i j = match i, j with
      | 0, 0 => (1 / 2 : ℂ)
      | 0, 1 => -1 / 2
      | 1, 0 => 1 / 2
      | 1, 1 => -1 / 2 :=
  (rfl)

/-- The Hu–Zhang lowering element
$e_2' = \frac{1}{2} \begin{pmatrix} 1 & 1 \\ -1 & -1 \end{pmatrix}$ in
$\mathfrak{sl}(2, \mathbb{C})$. -/
noncomputable def hzE2' : SpecialLinear.sl (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 / 2 : ℂ)
      | 0, 1 => 1 / 2
      | 1, 0 => -1 / 2
      | 1, 1 => -1 / 2,
    by
      refine LinearMap.mem_ker.2 ?_
      rw [Matrix.traceLinearMap_apply, Matrix.trace_fin_two]
      norm_num⟩

/-- Definitional matrix formula for `hzE2'`. -/
theorem hzE2'_def :
    hzE2'.val = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 / 2 : ℂ)
      | 0, 1 => 1 / 2
      | 1, 0 => -1 / 2
      | 1, 1 => -1 / 2 :=
  (rfl)

/-- Coordinate formula for `hzE2'`. -/
@[simp]
theorem hzE2'_val (i j : Fin 2) :
    hzE2'.val i j = match i, j with
      | 0, 0 => (1 / 2 : ℂ)
      | 0, 1 => 1 / 2
      | 1, 0 => -1 / 2
      | 1, 1 => -1 / 2 :=
  (rfl)

private theorem conjMatrixLieEquiv_hzConjP_eq {x y : SpecialLinear.sl (Fin 2) ℂ}
    (hxy : ∀ i j : Fin 2,
      ((hzConjP : Matrix (Fin 2) (Fin 2) ℂ) * x.val *
        (↑(hzConjP⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) i j =
      y.val i j) :
    conjMatrixLieEquiv hzConjP x = y := by
  apply Subtype.ext
  rw [conjMatrixLieEquiv_apply_val]
  ext i j
  exact hxy i j

/-- Conjugation by `hzConjP` sends the standard Cartan element `h` to `hzH'`. -/
theorem conjMatrixLieEquiv_hzConjP_two :
    conjMatrixLieEquiv hzConjP (TauCeti.slFinTwoBasis ℂ 2) = hzH' := by
  refine conjMatrixLieEquiv_hzConjP_eq fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hzConjP_inv_coe] <;> norm_num

/-- Conjugation by `hzConjP` sends the standard raising element `e₁` to `hzE1'`. -/
theorem conjMatrixLieEquiv_hzConjP_zero :
    conjMatrixLieEquiv hzConjP (TauCeti.slFinTwoBasis ℂ 0) = hzE1' := by
  refine conjMatrixLieEquiv_hzConjP_eq fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hzConjP_inv_coe]

/-- Conjugation by `hzConjP` sends the standard lowering element `e₂` to `hzE2'`. -/
theorem conjMatrixLieEquiv_hzConjP_one :
    conjMatrixLieEquiv hzConjP (TauCeti.slFinTwoBasis ℂ 1) = hzE2' := by
  refine conjMatrixLieEquiv_hzConjP_eq fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hzConjP_inv_coe] <;> norm_num

/-- The Hu–Zhang Cartan element decomposes as `hzH' = e₁ + e₂`. -/
theorem hzH'_eq :
    hzH' = TauCeti.slFinTwoBasis ℂ 0 + TauCeti.slFinTwoBasis ℂ 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The sum of the Hu–Zhang raising and lowering elements recovers the standard Cartan element:
`hzE1' + hzE2' = h`. -/
theorem hzE1'_add_hzE2' :
    hzE1' + hzE2' = TauCeti.slFinTwoBasis ℂ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The Hu–Zhang triple `(hzH', hzE1', hzE2')` is an $\mathfrak{sl}_2$-triple in
$\mathfrak{sl}(2, \mathbb{C})$. -/
theorem isSl2Triple_hzTriple : IsSl2Triple hzH' hzE1' hzE2' := by
  rw [← conjMatrixLieEquiv_hzConjP_two, ← conjMatrixLieEquiv_hzConjP_zero,
    ← conjMatrixLieEquiv_hzConjP_one]
  exact isSl2Triple_conj_of_det_eq_neg_one hzConjP

/-- Formula \eqref{fbsc} for an explicit finite-dimensional representation `φ`:
$f_\varphi(z_0, z_1, z_2, z_3) =
  \det(z_0 I + z_1 \varphi(h') + z_2 \varphi(e_1') + z_3 \varphi(e_2'))$. -/
theorem eval_charPolyRep_hzTriple {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (z₀ z₁ z₂ z₃ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, z₂, z₃] (charPolyRep φ) =
      LinearMap.det (z₀ • 1 + z₁ • φ hzH' + z₂ • φ hzE1' + z₃ • φ hzE2') := by
  rw [eval_charPolyRep_lieEquiv φ (conjMatrixLieEquiv hzConjP),
    conjMatrixLieEquiv_hzConjP_two, conjMatrixLieEquiv_hzConjP_zero,
    conjMatrixLieEquiv_hzConjP_one]

/-- Formula \eqref{fbsc} for a finite-dimensional $\mathfrak{sl}(2, \mathbb{C})$-module `V`:
$f_V(z_0, z_1, z_2, z_3) = \det(z_0 I + z_1 h'_V + z_2 (e_1')_V + z_3 (e_2')_V)$. -/
theorem eval_charPoly_hzTriple {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] (z₀ z₁ z₂ z₃ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, z₂, z₃] (charPoly ℂ V) =
      LinearMap.det (z₀ • 1 +
        z₁ • LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V hzH' +
        z₂ • LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V hzE1' +
        z₃ • LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V hzE2') := by
  rw [charPoly_def]
  exact eval_charPolyRep_hzTriple _ z₀ z₁ z₂ z₃

/-- For any finite-dimensional representation `φ`, substituting `(z₀, z₁, 1, 1)` equals
substituting `(z₀, 1, z₁, z₁)`. -/
theorem eval_charPolyRep_one_one_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (z₀ z₁ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPolyRep φ) =
      MvPolynomial.eval ![z₀, 1, z₁, z₁] (charPolyRep φ) := by
  have hlin : z₀ • (1 : Module.End ℂ V) + z₁ • φ hzH' + φ hzE1' + φ hzE2' =
      z₀ • 1 + φ (TauCeti.slFinTwoBasis ℂ 2) + z₁ • φ (TauCeti.slFinTwoBasis ℂ 0) +
        z₁ • φ (TauCeti.slFinTwoBasis ℂ 1) := by
    rw [hzH'_eq, map_add, smul_add, add_assoc (z₀ • (1 : Module.End ℂ V) + _),
      ← map_add, hzE1'_add_hzE2']
    abel
  rw [eval_charPolyRep_hzTriple, eval_charPolyRep]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul]
  rw [hlin]

/-- For any finite-dimensional $\mathfrak{sl}(2, \mathbb{C})$-module `V`, substituting
`(z₀, z₁, 1, 1)` equals substituting `(z₀, 1, z₁, z₁)`. -/
theorem eval_charPoly_one_one_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] (z₀ z₁ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ V) =
      MvPolynomial.eval ![z₀, 1, z₁, z₁] (charPoly ℂ V) := by
  rw [charPoly_def]
  exact eval_charPolyRep_one_one_eq _ z₀ z₁

end HuZhangTriple

/-! ### Irreducible Characteristic Polynomial \eqref{fpi} -/

section IrreduciblePoly

/-- The explicit closed-form polynomial \eqref{fpi} for the $(m + 1)$-dimensional irreducible
representation of $\mathfrak{sl}(2, \mathbb{C})$:
$z_0 \prod_{l=1}^{m/2} (z_0^2 - 4l^2 (z_1^2 + z_2 z_3))$ for even $m$, and
$\prod_{l=0}^{(m-1)/2} (z_0^2 - (2l + 1)^2 (z_1^2 + z_2 z_3))$ for odd $m$. -/
noncomputable def sl2IrredPoly (m : ℕ) : MvPolynomial (Fin 4) ℂ :=
  if 2 ∣ m then
    MvPolynomial.X 0 * ∏ l ∈ Finset.Icc 1 (m / 2),
      (MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C (4 * (l : ℂ) ^ 2) *
          (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3))
  else
    ∏ l ∈ Finset.Icc 0 ((m - 1) / 2),
      (MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C ((2 * (l : ℂ) + 1) ^ 2) *
          (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3))

/-- Definitional unfolding of `sl2IrredPoly`. -/
theorem sl2IrredPoly_def (m : ℕ) :
    sl2IrredPoly m =
      if 2 ∣ m then
        MvPolynomial.X 0 * ∏ l ∈ Finset.Icc 1 (m / 2),
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C (4 * (l : ℂ) ^ 2) *
              (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3))
      else
        ∏ l ∈ Finset.Icc 0 ((m - 1) / 2),
          (MvPolynomial.X 0 ^ 2 -
            MvPolynomial.C ((2 * (l : ℂ) + 1) ^ 2) *
              (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) :=
  (rfl)

/-- Explicit expression of `sl2IrredPoly m` when `m` is even. -/
theorem sl2IrredPoly_of_dvd_two {m : ℕ} (hm : 2 ∣ m) :
    sl2IrredPoly m =
      MvPolynomial.X 0 * ∏ l ∈ Finset.Icc 1 (m / 2),
        (MvPolynomial.X 0 ^ 2 -
          MvPolynomial.C (4 * (l : ℂ) ^ 2) *
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := by
  rw [sl2IrredPoly_def, ite_eq_left hm]

/-- Explicit expression of `sl2IrredPoly m` when `m` is odd. -/
theorem sl2IrredPoly_of_not_dvd_two {m : ℕ} (hm : ¬ 2 ∣ m) :
    sl2IrredPoly m =
      ∏ l ∈ Finset.Icc 0 ((m - 1) / 2),
        (MvPolynomial.X 0 ^ 2 -
          MvPolynomial.C ((2 * (l : ℂ) + 1) ^ 2) *
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := by
  rw [sl2IrredPoly_def, ite_eq_right hm]

private theorem prod_fin_add_one_eq_split (m : ℕ) (c₀ s : ℂ) :
    ∏ i : Fin (m + 1), (c₀ + ((m : ℂ) - 2 * (i : ℕ)) * s) =
      if 2 ∣ m then
        c₀ * ∏ l ∈ Finset.Icc 1 (m / 2), (c₀ ^ 2 - 4 * (l : ℂ) ^ 2 * s ^ 2)
      else
        ∏ l ∈ Finset.Icc 0 ((m - 1) / 2), (c₀ ^ 2 - (2 * (l : ℂ) + 1) ^ 2 * s ^ 2) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [Fin.prod_univ_two]
    have hnot : ¬ (2 ∣ 1) := by decide
    rw [ite_eq_right hnot]
    norm_num
    ring
  | more m ih _ =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, Fin.val_succ,
      Fin.val_castSucc, Fin.val_last]
    have hlast : (((m + 2 : ℕ) : ℂ) - 2 * ((m + 1 : ℕ) + 1 : ℕ)) = -((m + 2 : ℕ) : ℂ) := by
      push_cast
      ring
    have hmid : (∏ i : Fin (m + 1), (c₀ + (((m + 2 : ℕ) : ℂ) - 2 * ((i : ℕ) + 1 : ℕ)) * s)) =
        ∏ i : Fin (m + 1), (c₀ + ((m : ℂ) - 2 * (i : ℕ)) * s) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    have hmid' : (∏ i : Fin (m + 1), (c₀ + ((m : ℂ) + 2 - 2 * ((i : ℕ) + 1 : ℂ)) * s)) =
        ∏ i : Fin (m + 1), (c₀ + ((m : ℂ) - 2 * (i : ℕ)) * s) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hmid
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hlast ⊢
    rw [hlast, hmid', ih]
    by_cases hm : 2 ∣ m
    · have hm2 : 2 ∣ m + 2 := by omega
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      have hsq : (4 : ℂ) * ((m / 2 + 1 : ℕ) : ℂ) ^ 2 = ((m : ℂ) + 2) ^ 2 := by
        have hnat : 2 * (m / 2 + 1) = m + 2 := by omega
        have hsqn : 4 * (m / 2 + 1) ^ 2 = (m + 2) ^ 2 := by nlinarith [hnat]
        exact_mod_cast hsqn
      rw [ite_eq_left hm, ite_eq_left hm2, hdiv,
        Finset.prod_Icc_succ_top (by omega : 1 ≤ m / 2 + 1), hsq]
      ring
    · have hm2 : ¬ 2 ∣ m + 2 := by omega
      have hdiv : (m + 2 - 1) / 2 = (m - 1) / 2 + 1 := by omega
      have hsq : (2 * (((m - 1) / 2 + 1 : ℕ) : ℂ) + 1) ^ 2 = ((m : ℂ) + 2) ^ 2 := by
        have hnat : 2 * ((m - 1) / 2 + 1) + 1 = m + 2 := by omega
        have hsqn : (2 * ((m - 1) / 2 + 1) + 1) ^ 2 = (m + 2) ^ 2 := by rw [hnat]
        exact_mod_cast hsqn
      rw [ite_eq_right hm, ite_eq_right hm2, hdiv,
        Finset.prod_Icc_succ_top (Nat.zero_le _), hsq]
      ring

/-- Relating the linear product $\prod_{i=0}^{m} (c_0 + (m - 2i) s)$ to the evaluation of
`sl2IrredPoly m` at `(c₀, c₁, c₂, c₃)` whenever `s ^ 2 = c₁ ^ 2 + c₂ * c₃`. -/
theorem prod_fin_add_one_eq_eval_sl2IrredPoly (m : ℕ) {c₀ c₁ c₂ c₃ s : ℂ}
    (hs : s ^ 2 = c₁ ^ 2 + c₂ * c₃) :
    ∏ i : Fin (m + 1), (c₀ + ((m : ℂ) - 2 * (i : ℕ)) * s) =
      MvPolynomial.eval ![c₀, c₁, c₂, c₃] (sl2IrredPoly m) := by
  rw [prod_fin_add_one_eq_split, sl2IrredPoly_def]
  by_cases hm : 2 ∣ m
  · rw [ite_eq_left hm, ite_eq_left hm]
    simp only [map_mul, map_prod, map_sub, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C, map_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hs]
  · rw [ite_eq_right hm, ite_eq_right hm]
    simp only [map_prod, map_sub, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C, map_mul, map_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hs]

/-- **Irreducible characteristic polynomial formula \eqref{fpi} for standard modules**:
for every `m : ℕ`, `charPoly ℂ (TauCeti.Sl2Std ℂ m) = sl2IrredPoly m`. -/
theorem charPoly_sl2Std (m : ℕ) :
    charPoly ℂ (TauCeti.Sl2Std ℂ m) = sl2IrredPoly m := by
  let q : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3
  have hq : q ≠ 0 := by
    intro hzero
    have hev := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) hzero
    simp [q] at hev
  have hmul : charPoly ℂ (TauCeti.Sl2Std ℂ m) * q = sl2IrredPoly m * q := by
    refine MvPolynomial.funext fun c ↦ ?_
    simp only [map_mul]
    by_cases hcz : c 1 ^ 2 + c 2 * c 3 = 0
    · have hqc : MvPolynomial.eval c q = 0 := by
        simp [q, hcz]
      rw [hqc, mul_zero, mul_zero]
    · congr 1
      have hc_eq : c = ![c 0, c 1, c 2, c 3] := by
        ext i
        fin_cases i <;> rfl
      rw [hc_eq]
      let s : ℂ := (c 1 ^ 2 + c 2 * c 3) ^ ((2 : ℂ)⁻¹)
      have hs2 : s ^ 2 = c 1 ^ 2 + c 2 * c 3 := Complex.cpow_ofNat_inv_pow _ 2
      have hs0 : s ≠ 0 := by
        intro hsz
        apply hcz
        rw [← hs2, hsz]
        norm_num
      let x : SpecialLinear.sl (Fin 2) ℂ :=
        c 1 • TauCeti.slFinTwoBasis ℂ 2 + c 2 • TauCeti.slFinTwoBasis ℂ 0 +
          c 3 • TauCeti.slFinTwoBasis ℂ 1
      let h' : SpecialLinear.sl (Fin 2) ℂ := s⁻¹ • x
      have hxmat : x.val = Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => c 1
          | 0, 1 => c 2
          | 1, 0 => c 3
          | 1, 1 => -c 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [x]
      have hxdet : x.val.det = -(c 1 ^ 2 + c 2 * c 3) := by
        rw [hxmat, Matrix.det_fin_two]
        simp only [Matrix.of_apply]
        ring
      have hh'det : h'.val.det = -1 := by
        change (s⁻¹ • x.val).det = -1
        rw [Matrix.det_smul, Fintype.card_fin, hxdet, ← hs2]
        field_simp [hs0]
      obtain ⟨P, hP⟩ := exists_gl_conj_eq_of_det_eq_neg_one h' hh'det
      let φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (TauCeti.Sl2Std ℂ m) :=
        LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ m)
      let τ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ :=
        conjMatrixLieEquiv P
      have hx_eq : x = s • τ (TauCeti.slFinTwoBasis ℂ 2) := by
        rw [hP]
        simp [h', smul_smul, hs0]
      rw [eval_charPoly_eq_det_add]
      change LinearMap.det (c 0 • (1 : Module.End ℂ (TauCeti.Sl2Std ℂ m)) + φ x) =
        MvPolynomial.eval ![c 0, c 1, c 2, c 3] (sl2IrredPoly m)
      have hdet_eq :
          LinearMap.det (c 0 • (1 : Module.End ℂ (TauCeti.Sl2Std ℂ m)) + φ x) =
            MvPolynomial.eval ![c 0, s, 0, 0]
              (charPolyRep (φ.comp (τ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆
                SpecialLinear.sl (Fin 2) ℂ))) := by
        rw [eval_charPolyRep]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul,
          add_zero, LieHom.comp_apply, LieEquiv.coe_toLieHom]
        rw [hx_eq, map_smul]
      rw [hdet_eq, charPolyRep_comp_lieEquiv]
      dsimp only [φ]
      rw [← charPoly_def (K := ℂ) (V := TauCeti.Sl2Std ℂ m), ← MvPolynomial.aeval_eq_eval,
        aeval_charPoly_sl2Std_diag, prod_fin_add_one_eq_eval_sl2IrredPoly m hs2]
  exact mul_right_cancel₀ hq hmul

/-- Formula \eqref{fpi} for `TauCeti.Sl2Std ℂ m` when `m` is even. -/
theorem charPoly_sl2Std_of_dvd_two {m : ℕ} (hm : 2 ∣ m) :
    charPoly ℂ (TauCeti.Sl2Std ℂ m) =
      MvPolynomial.X 0 * ∏ l ∈ Finset.Icc 1 (m / 2),
        (MvPolynomial.X 0 ^ 2 -
          MvPolynomial.C (4 * (l : ℂ) ^ 2) *
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := by
  rw [charPoly_sl2Std, sl2IrredPoly_of_dvd_two hm]

/-- Formula \eqref{fpi} for `TauCeti.Sl2Std ℂ m` when `m` is odd. -/
theorem charPoly_sl2Std_of_not_dvd_two {m : ℕ} (hm : ¬ 2 ∣ m) :
    charPoly ℂ (TauCeti.Sl2Std ℂ m) =
      ∏ l ∈ Finset.Icc 0 ((m - 1) / 2),
        (MvPolynomial.X 0 ^ 2 -
          MvPolynomial.C ((2 * (l : ℂ) + 1) ^ 2) *
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := by
  rw [charPoly_sl2Std, sl2IrredPoly_of_not_dvd_two hm]

/-- **Irreducible characteristic polynomial formula \eqref{fpi} for arbitrary finite-dimensional
irreducible $\mathfrak{sl}(2, \mathbb{C})$-modules**: any irreducible module of dimension
`m + 1` has characteristic polynomial `sl2IrredPoly m`. -/
theorem charPoly_of_isIrreducible {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {m : ℕ} (hm : Module.finrank ℂ V = m + 1) :
    charPoly ℂ V = sl2IrredPoly m := by
  obtain ⟨n, ⟨e⟩, -⟩ := TauCeti.Sl2Std.existsUnique_nonempty_lieModuleEquiv (K := ℂ) (M := V)
  have hrank : n = m := by
    have h1 := e.toLinearEquiv.finrank_eq
    rw [hm, TauCeti.Sl2Std.finrank_eq] at h1
    omega
  rcases hrank with rfl
  rw [charPoly_congr e, charPoly_sl2Std]

/-- Explicit even-dimension case of \eqref{fpi} for an arbitrary irreducible module `V` of
dimension `m + 1`. -/
theorem charPoly_of_isIrreducible_of_dvd_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {m : ℕ} (hm : Module.finrank ℂ V = m + 1) (hdvd : 2 ∣ m) :
    charPoly ℂ V =
      MvPolynomial.X 0 * ∏ l ∈ Finset.Icc 1 (m / 2),
        (MvPolynomial.X 0 ^ 2 -
          MvPolynomial.C (4 * (l : ℂ) ^ 2) *
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := by
  rw [charPoly_of_isIrreducible hm, sl2IrredPoly_of_dvd_two hdvd]

/-- Explicit odd-dimension case of \eqref{fpi} for an arbitrary irreducible module `V` of
dimension `m + 1`. -/
theorem charPoly_of_isIrreducible_of_not_dvd_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {m : ℕ} (hm : Module.finrank ℂ V = m + 1) (hdvd : ¬ 2 ∣ m) :
    charPoly ℂ V =
      ∏ l ∈ Finset.Icc 0 ((m - 1) / 2),
        (MvPolynomial.X 0 ^ 2 -
          MvPolynomial.C ((2 * (l : ℂ) + 1) ^ 2) *
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := by
  rw [charPoly_of_isIrreducible hm, sl2IrredPoly_of_not_dvd_two hdvd]

/-- Formula \eqref{fpi} for an explicit irreducible representation
$\varphi : \mathfrak{sl}(2, \mathbb{C}) \to \mathfrak{gl}(V)$ of dimension `m + 1`. -/
theorem charPolyRep_of_isIrreducible {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hirr : @LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V _ _ _ _
      (LieRingModule.compLieHom V φ))
    {m : ℕ} (hm : Module.finrank ℂ V = m + 1) :
    charPolyRep φ = sl2IrredPoly m := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V := LieModule.compLieHom V φ
  have _ : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V := hirr
  rw [← charPoly_compLieHom φ]
  exact charPoly_of_isIrreducible hm

end IrreduciblePoly

/-! ### Hu–Zhang Conjecture, Erratum 2, Repaired Formula & \eqref{fm} -/

section HuZhangConjecture

/-- Counterexample at `m = 0, z₀ = 0, z₁ = 0` showing that the printed lower index `i = 1` in the
Hu–Zhang conjecture fails regardless of the square-root choice `s`: the LHS is `0` while the empty
product is `1`. -/
theorem erratum_huZhang_printed_false_zero (s : ℂ) :
    MvPolynomial.eval ![(0 : ℂ), 0, 1, 1] (charPoly ℂ (TauCeti.Sl2Std ℂ 0)) ≠
      ∏ i ∈ Finset.Icc (1 : ℕ) 0, ((0 : ℂ) - (((0 : ℕ) : ℂ) - 2 * (i : ℂ)) * s) := by
  rw [charPoly_sl2Std_zero]
  simp

/-- Counterexample at `m = 1, z₀ = 0, z₁ = 0` showing that the printed lower index `i = 1` in the
Hu–Zhang conjecture fails: the LHS is `-1` while the RHS is `1`. -/
theorem erratum_huZhang_printed_false_one :
    MvPolynomial.eval ![(0 : ℂ), 0, 1, 1] (charPoly ℂ (TauCeti.Sl2Std ℂ 1)) ≠
      ∏ i ∈ Finset.Icc (1 : ℕ) 1,
        ((0 : ℂ) - (((1 : ℕ) : ℂ) - 2 * (i : ℂ)) * ((0 : ℂ) ^ 2 + 1) ^ ((2 : ℂ)⁻¹)) := by
  rw [charPoly_sl2Std_one]
  norm_num

/-- Disproof of the literal printed Hu–Zhang conjecture in  (where the product
starts at `i = 1` instead of `i = 0`). -/
theorem erratum_huZhang_printed_false :
    ¬ (∀ (m : ℕ) (z₀ z₁ : ℂ),
      MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ (TauCeti.Sl2Std ℂ m)) =
        ∏ i ∈ Finset.Icc 1 m,
          (z₀ - ((m : ℂ) - 2 * (i : ℂ)) * (z₁ ^ 2 + 1) ^ ((2 : ℂ)⁻¹))) := by
  intro hall
  exact erratum_huZhang_printed_false_one (hall 1 0 0)

/-- **Repaired Hu–Zhang formula (additive sign) for `Sl2Std ℂ m`**: for any square root `s` of
`z₁ ^ 2 + 1`, $f_{\mathrm{Sl2Std}_m}(z_0, z_1, 1, 1) = \prod_{i=0}^{m} (z_0 + (m - 2i) s)$. -/
theorem eval_charPoly_sl2Std_huZhang (m : ℕ) (z₀ z₁ s : ℂ) (hs : s ^ 2 = z₁ ^ 2 + 1) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ (TauCeti.Sl2Std ℂ m)) =
      ∏ i ∈ Finset.Icc 0 m, (z₀ + ((m : ℂ) - 2 * (i : ℂ)) * s) := by
  have hs' : s ^ 2 = z₁ ^ 2 + 1 * 1 := by simpa using hs
  rw [charPoly_sl2Std m, ← prod_fin_add_one_eq_eval_sl2IrredPoly m hs',
    Fin.prod_univ_eq_prod_range (fun i ↦ z₀ + ((m : ℂ) - 2 * (i : ℂ)) * s),
    Nat.range_succ_eq_Icc_zero]

/-- **Repaired Hu–Zhang formula (subtractive sign) for `Sl2Std ℂ m`**: for any square root `s` of
`z₁ ^ 2 + 1`, $f_{\mathrm{Sl2Std}_m}(z_0, z_1, 1, 1) = \prod_{i=0}^{m} (z_0 - (m - 2i) s)$. -/
theorem eval_charPoly_sl2Std_huZhang_sub (m : ℕ) (z₀ z₁ s : ℂ) (hs : s ^ 2 = z₁ ^ 2 + 1) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ (TauCeti.Sl2Std ℂ m)) =
      ∏ i ∈ Finset.Icc 0 m, (z₀ - ((m : ℂ) - 2 * (i : ℂ)) * s) := by
  simpa [sub_eq_add_neg, mul_neg] using
    eval_charPoly_sl2Std_huZhang m z₀ z₁ (-s) (by simpa using hs)

/-- Canonical `cpow` form of the repaired Hu–Zhang formula (additive sign) for `Sl2Std ℂ m`. -/
theorem eval_charPoly_sl2Std_huZhang_cpow (m : ℕ) (z₀ z₁ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ (TauCeti.Sl2Std ℂ m)) =
      ∏ i ∈ Finset.Icc 0 m,
        (z₀ + ((m : ℂ) - 2 * (i : ℂ)) * (z₁ ^ 2 + 1) ^ ((2 : ℂ)⁻¹)) :=
  eval_charPoly_sl2Std_huZhang m z₀ z₁ _ (Complex.cpow_ofNat_inv_pow _ 2)

/-- Canonical `cpow` form of the repaired Hu–Zhang formula (subtractive sign) for
`Sl2Std ℂ m`. -/
theorem eval_charPoly_sl2Std_huZhang_sub_cpow (m : ℕ) (z₀ z₁ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ (TauCeti.Sl2Std ℂ m)) =
      ∏ i ∈ Finset.Icc 0 m,
        (z₀ - ((m : ℂ) - 2 * (i : ℂ)) * (z₁ ^ 2 + 1) ^ ((2 : ℂ)⁻¹)) :=
  eval_charPoly_sl2Std_huZhang_sub m z₀ z₁ _ (Complex.cpow_ofNat_inv_pow _ 2)

/-- Repaired Hu–Zhang formula (additive sign) for any finite-dimensional irreducible
$\mathfrak{sl}(2, \mathbb{C})$-module `V` of dimension `m + 1`. -/
theorem eval_charPoly_of_isIrreducible_huZhang {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {m : ℕ} (hm : Module.finrank ℂ V = m + 1) (z₀ z₁ s : ℂ) (hs : s ^ 2 = z₁ ^ 2 + 1) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ V) =
      ∏ i ∈ Finset.Icc 0 m, (z₀ + ((m : ℂ) - 2 * (i : ℂ)) * s) := by
  rw [charPoly_of_isIrreducible hm, ← charPoly_sl2Std m]
  exact eval_charPoly_sl2Std_huZhang m z₀ z₁ s hs

/-- Repaired Hu–Zhang formula (subtractive sign) for any finite-dimensional irreducible
$\mathfrak{sl}(2, \mathbb{C})$-module `V` of dimension `m + 1`. -/
theorem eval_charPoly_of_isIrreducible_huZhang_sub {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {m : ℕ} (hm : Module.finrank ℂ V = m + 1) (z₀ z₁ s : ℂ) (hs : s ^ 2 = z₁ ^ 2 + 1) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ V) =
      ∏ i ∈ Finset.Icc 0 m, (z₀ - ((m : ℂ) - 2 * (i : ℂ)) * s) := by
  rw [charPoly_of_isIrreducible hm, ← charPoly_sl2Std m]
  exact eval_charPoly_sl2Std_huZhang_sub m z₀ z₁ s hs

/-- Canonical `cpow` form of the repaired Hu–Zhang formula (additive sign) for any
finite-dimensional irreducible $\mathfrak{sl}(2, \mathbb{C})$-module `V` of dimension `m + 1`. -/
theorem eval_charPoly_of_isIrreducible_huZhang_cpow {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {m : ℕ} (hm : Module.finrank ℂ V = m + 1) (z₀ z₁ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ V) =
      ∏ i ∈ Finset.Icc 0 m,
        (z₀ + ((m : ℂ) - 2 * (i : ℂ)) * (z₁ ^ 2 + 1) ^ ((2 : ℂ)⁻¹)) :=
  eval_charPoly_of_isIrreducible_huZhang hm z₀ z₁ _ (Complex.cpow_ofNat_inv_pow _ 2)

/-- Canonical `cpow` form of the repaired Hu–Zhang formula (subtractive sign) for any
finite-dimensional irreducible $\mathfrak{sl}(2, \mathbb{C})$-module `V` of dimension `m + 1`. -/
theorem eval_charPoly_of_isIrreducible_huZhang_sub_cpow {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {m : ℕ} (hm : Module.finrank ℂ V = m + 1) (z₀ z₁ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ V) =
      ∏ i ∈ Finset.Icc 0 m,
        (z₀ - ((m : ℂ) - 2 * (i : ℂ)) * (z₁ ^ 2 + 1) ^ ((2 : ℂ)⁻¹)) :=
  eval_charPoly_of_isIrreducible_huZhang_sub hm z₀ z₁ _ (Complex.cpow_ofNat_inv_pow _ 2)

/-- Equation \eqref{fm} for `TauCeti.Sl2Std ℂ m`: the Hu–Zhang polynomial in even/odd split
form without square roots. -/
theorem eval_charPoly_sl2Std_huZhang_split (m : ℕ) (z₀ z₁ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ (TauCeti.Sl2Std ℂ m)) =
      if 2 ∣ m then
        z₀ * ∏ l ∈ Finset.Icc 1 (m / 2), (z₀ ^ 2 - 4 * (l : ℂ) ^ 2 * (1 + z₁ ^ 2))
      else
        ∏ l ∈ Finset.Icc 0 ((m - 1) / 2), (z₀ ^ 2 - (2 * (l : ℂ) + 1) ^ 2 * (1 + z₁ ^ 2)) := by
  rw [charPoly_sl2Std m, sl2IrredPoly_def]
  split_ifs
  · simp only [map_mul, map_prod, map_sub, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C, map_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    ring
  · simp only [map_prod, map_sub, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C, map_mul, map_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    ring

/-- Equation \eqref{fm} for any finite-dimensional irreducible $\mathfrak{sl}(2, \mathbb{C})$-module
`V` of dimension `m + 1`. -/
theorem eval_charPoly_of_isIrreducible_huZhang_split {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {m : ℕ} (hm : Module.finrank ℂ V = m + 1) (z₀ z₁ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ V) =
      if 2 ∣ m then
        z₀ * ∏ l ∈ Finset.Icc 1 (m / 2), (z₀ ^ 2 - 4 * (l : ℂ) ^ 2 * (1 + z₁ ^ 2))
      else
        ∏ l ∈ Finset.Icc 0 ((m - 1) / 2), (z₀ ^ 2 - (2 * (l : ℂ) + 1) ^ 2 * (1 + z₁ ^ 2)) := by
  rw [charPoly_of_isIrreducible hm, ← charPoly_sl2Std m]
  exact eval_charPoly_sl2Std_huZhang_split m z₀ z₁

/-- Benchmark verification on the $3$-dimensional irreducible representation `TauCeti.Sl2Std ℂ 2`,
checking `sl2IrredPoly 2`, formula \eqref{fbsc}, formula \eqref{fm}, and a concrete numerical
specialization at `(3, 0, 1, 1)`. -/
theorem charPoly_sl2Std_two_benchmark (z₀ z₁ : ℂ) :
    charPoly ℂ (TauCeti.Sl2Std ℂ 2) =
      MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C 4 * (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ∧
    MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ (TauCeti.Sl2Std ℂ 2)) =
      z₀ * (z₀ ^ 2 - 4 * (1 + z₁ ^ 2)) ∧
    LinearMap.det (z₀ • (1 : Module.End ℂ (TauCeti.Sl2Std ℂ 2)) +
      z₁ • LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 2) hzH' +
      LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 2) hzE1' +
      LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 2) hzE2') =
      z₀ * (z₀ ^ 2 - 4 * (1 + z₁ ^ 2)) ∧
    MvPolynomial.eval ![(3 : ℂ), 0, 1, 1] (charPoly ℂ (TauCeti.Sl2Std ℂ 2)) = 15 := by
  have hcp : charPoly ℂ (TauCeti.Sl2Std ℂ 2) =
      MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C 4 * (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := by
    rw [charPoly_sl2Std_of_dvd_two (by decide)]
    simp
  have hev : MvPolynomial.eval ![z₀, z₁, 1, 1] (charPoly ℂ (TauCeti.Sl2Std ℂ 2)) =
      z₀ * (z₀ ^ 2 - 4 * (1 + z₁ ^ 2)) := by
    rw [eval_charPoly_sl2Std_huZhang_split]
    norm_num
  refine ⟨hcp, hev, ?_, ?_⟩
  · rw [← hev, eval_charPoly_hzTriple]
    simp only [one_smul]
  · rw [hcp]
    norm_num

end HuZhangConjecture

end LieAlgebra.Sl2Charpoly
