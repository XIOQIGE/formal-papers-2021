/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Lie.Sl2.Standard

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.Sl2.Decomposition
import TauCeti.Algebra.Lie.Sl2.Spectrum

/-!
# Conjugation Automorphisms of $\mathfrak{sl}(2, \mathbb{C})$ (`arXiv:2112.07933`, Section 2)

Matrix conjugation automorphisms $\sigma_P(x) = P x P^{-1}$ of $\mathfrak{sl}(n, R)$, the
conjugation of trace-zero $2 \times 2$ complex matrices of determinant $-1$ to the standard
Cartan element $h = E_{00} - E_{11}$, conjugation of finite-dimensional
$\mathfrak{sl}(2, \mathbb{C})$-representations under arbitrary Lie automorphisms, and the
resulting spectral invariance for the Cartan operator.

## Main declarations

- `LieAlgebra.Sl2Charpoly.conjMatrixLieEquiv`, `conjMatrixLieEquiv_def`,
  `conjMatrixLieEquiv_apply_val`, `conjMatrixLieEquiv_symm_apply_val`,
  `conjMatrixLieEquiv_one`, `conjMatrixLieEquiv_mul`
- `LieAlgebra.Sl2Charpoly.erratum_hinsl2_printed_false`
- `LieAlgebra.Sl2Charpoly.exists_gl_conj_eq_of_det_eq_neg_one`,
  `LieAlgebra.Sl2Charpoly.isSl2Triple_conj_of_det_eq_neg_one`,
  `LieAlgebra.Sl2Charpoly.exists_isSl2Triple_conj_of_det_eq_neg_one`
- `LieAlgebra.Sl2Charpoly.exists_linearEquiv_conj_lie_of_lieEquiv`,
  `LieAlgebra.Sl2Charpoly.exists_linearEquiv_conj_toEnd_of_lieEquiv`,
  `LieAlgebra.Sl2Charpoly.exists_linearEquiv_conj_rep_of_lieEquiv`
- `LieAlgebra.Sl2Charpoly.hasEigenvalue_toEnd_iff_conj`,
  `LieAlgebra.Sl2Charpoly.hasEigenvalue_toEnd_of_det_eq_neg_one`,
  `LieAlgebra.Sl2Charpoly.finrank_eigenspace_toEnd_of_det_eq_neg_one`,
  `LieAlgebra.Sl2Charpoly.hasEigenvalue_toEnd_sl2Std_of_det_eq_neg_one`,
  `LieAlgebra.Sl2Charpoly.iSup_eigenspace_toEnd_eq_top_of_det_eq_neg_one`

## Source correspondence

`main.tex` (Section 2–3, lines 410–498):
- , `\sigma_A` (lines 447–450): `conjMatrixLieEquiv`.
-  (lines 435–440): `exists_gl_conj_eq_of_det_eq_neg_one`,
  `isSl2Triple_conj_of_det_eq_neg_one`, `exists_isSl2Triple_conj_of_det_eq_neg_one`.
-  (lines 456–461) and `\eqref{fbsc}` (lines 495–498):
  `exists_linearEquiv_conj_lie_of_lieEquiv`, `exists_linearEquiv_conj_toEnd_of_lieEquiv`,
  `exists_linearEquiv_conj_rep_of_lieEquiv`, `hasEigenvalue_toEnd_iff_conj`,
  `hasEigenvalue_toEnd_of_det_eq_neg_one`, `finrank_eigenspace_toEnd_of_det_eq_neg_one`,
  `hasEigenvalue_toEnd_sl2Std_of_det_eq_neg_one`, `iSup_eigenspace_toEnd_eq_top_of_det_eq_neg_one`.

## Formalization Notes

- Section 2, Theorem  (line 436, and again in its proof on line 442): the paper
  prints `Suppose that we have a matrix h' \in \mathfrak{sl}(2, \C) with \det(h) = -1` (writing
  `h` instead of `h'`). Because the standard diagonal element `h` always satisfies `\det(h) = -1`,
  this literal condition fails on `h' = 0`; `erratum_hinsl2_printed_false` formalizes the negation
  of the printed quantifier, while `exists_gl_conj_eq_of_det_eq_neg_one` formalizes the
  mathematically intended hypothesis `\det(h') = -1`.
-/

public section

namespace LieAlgebra.Sl2Charpoly

open LieAlgebra LieModule
open scoped DirectSum

section ConjMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

private theorem conj_mem_sl (P : Matrix.GeneralLinearGroup n R) (x : SpecialLinear.sl n R) :
    (P : Matrix n n R) * x.val * (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) ∈
      SpecialLinear.sl n R := by
  change Matrix.trace
      ((P : Matrix n n R) * x.val *
        (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) = 0
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
  exact x.2

/-- Conjugation by an invertible matrix `P : GL n R` as a Lie algebra automorphism of
`SpecialLinear.sl n R`, sending `x` to `P * x * P⁻¹`. -/
def conjMatrixLieEquiv (P : Matrix.GeneralLinearGroup n R) :
    SpecialLinear.sl n R ≃ₗ⁅R⁆ SpecialLinear.sl n R where
  toFun x :=
    ⟨(P : Matrix n n R) * x.val * (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R),
      conj_mem_sl P x⟩
  invFun y :=
    ⟨(↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) * y.val * (P : Matrix n n R), by
      have h := conj_mem_sl P⁻¹ y
      simpa only [inv_inv] using h⟩
  map_add' x y := Subtype.ext <| by
    change (P : Matrix n n R) * (x.val + y.val) *
        (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) =
      (P : Matrix n n R) * x.val *
          (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) +
        (P : Matrix n n R) * y.val *
          (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := Subtype.ext <| by
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
  map_lie' {x y} := Subtype.ext <| by
    simp only [SpecialLinear.sl_bracket, Matrix.mul_sub, Matrix.sub_mul]
    have hqp : (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) * (P : Matrix n n R) = 1 :=
      by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one]
    have h1 : (P : Matrix n n R) * (x.val * y.val) *
        (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) =
        ((P : Matrix n n R) * x.val *
          (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) *
        ((P : Matrix n n R) * y.val *
          (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) := by
      calc (P : Matrix n n R) * (x.val * y.val) *
            (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)
          = (P : Matrix n n R) * x.val * 1 * y.val *
              (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) := by
            simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = (P : Matrix n n R) * x.val *
              ((↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) * (P : Matrix n n R)) *
              y.val * (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) := by rw [hqp]
        _ = ((P : Matrix n n R) * x.val *
              (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) *
            ((P : Matrix n n R) * y.val *
              (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) := by
            simp only [Matrix.mul_assoc]
    have h2 : (P : Matrix n n R) * (y.val * x.val) *
        (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) =
        ((P : Matrix n n R) * y.val *
          (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) *
        ((P : Matrix n n R) * x.val *
          (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) := by
      calc (P : Matrix n n R) * (y.val * x.val) *
            (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)
          = (P : Matrix n n R) * y.val * 1 * x.val *
              (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) := by
            simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = (P : Matrix n n R) * y.val *
              ((↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) * (P : Matrix n n R)) *
              x.val * (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) := by rw [hqp]
        _ = ((P : Matrix n n R) * y.val *
              (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) *
            ((P : Matrix n n R) * x.val *
              (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) := by
            simp only [Matrix.mul_assoc]
    rw [h1, h2]
  left_inv x := Subtype.ext <| by
    have hqp : (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) * (P : Matrix n n R) = 1 :=
      by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one]
    calc (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) *
          ((P : Matrix n n R) * x.val *
            (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) *
          (P : Matrix n n R)
        = ((↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) * (P : Matrix n n R)) *
            x.val *
            ((↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) * (P : Matrix n n R)) := by
          simp only [Matrix.mul_assoc]
      _ = x.val := by rw [hqp, Matrix.one_mul, Matrix.mul_one]
  right_inv y := Subtype.ext <| by
    have hpq : (P : Matrix n n R) * (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) = 1 :=
      by rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one]
    calc (P : Matrix n n R) *
          ((↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) * y.val *
            (P : Matrix n n R)) *
          (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)
        = ((P : Matrix n n R) * (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) *
            y.val *
            ((P : Matrix n n R) * (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) := by
          simp only [Matrix.mul_assoc]
      _ = y.val := by rw [hpq, Matrix.one_mul, Matrix.mul_one]

/-- Definitional characterization of `conjMatrixLieEquiv` as matrix conjugation `P * x * P⁻¹`
on the coerced matrix carrier. -/
theorem conjMatrixLieEquiv_def (P : Matrix.GeneralLinearGroup n R) (x : SpecialLinear.sl n R) :
    (conjMatrixLieEquiv P x : Matrix n n R) =
      (P : Matrix n n R) * (x : Matrix n n R) *
        (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) :=
  (rfl)

@[simp]
theorem conjMatrixLieEquiv_apply_val (P : Matrix.GeneralLinearGroup n R)
    (x : SpecialLinear.sl n R) :
    (conjMatrixLieEquiv P x).val =
      (P : Matrix n n R) * x.val * (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) :=
  (rfl)

@[simp]
theorem conjMatrixLieEquiv_symm_apply_val (P : Matrix.GeneralLinearGroup n R)
    (x : SpecialLinear.sl n R) :
    ((conjMatrixLieEquiv P).symm x).val =
      (↑(P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) * x.val * (P : Matrix n n R) :=
  (rfl)

/-- Conjugation by the identity matrix is the identity Lie algebra automorphism. -/
theorem conjMatrixLieEquiv_one :
    conjMatrixLieEquiv (1 : Matrix.GeneralLinearGroup n R) = LieEquiv.refl :=
  LieEquiv.ext fun _ ↦ Subtype.ext <| by simp

/-- Matrix conjugation is multiplicative: conjugating by `P * Q` equals conjugating first by `Q`
and then by `P`. -/
theorem conjMatrixLieEquiv_mul (P Q : Matrix.GeneralLinearGroup n R) :
    conjMatrixLieEquiv (P * Q) = (conjMatrixLieEquiv Q).trans (conjMatrixLieEquiv P) :=
  LieEquiv.ext fun _ ↦ Subtype.ext <| by
    simp only [LieEquiv.trans_apply, conjMatrixLieEquiv_apply_val,
      Matrix.GeneralLinearGroup.coe_mul, mul_inv_rev, Matrix.mul_assoc]

end ConjMatrix

section Sl2Conj

/-- Disproof of the literal printed hypothesis in the conjugation theorem: because the printed
determinant condition is placed on the standard Cartan matrix `h` rather than on `h'`, the
universal statement fails at `h' = 0`. -/
theorem erratum_hinsl2_printed_false :
    ¬ (∀ h' : SpecialLinear.sl (Fin 2) ℂ,
      (TauCeti.slFinTwoBasis ℂ 2).val.det = -1 →
      ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℂ,
        conjMatrixLieEquiv P (TauCeti.slFinTwoBasis ℂ 2) = h') := by
  intro hall
  have hdet : (TauCeti.slFinTwoBasis ℂ 2).val.det = -1 := by
    rw [TauCeti.slFinTwoBasis_two, SpecialLinear.val_singleSubSingle, Matrix.det_fin_two]
    simp
  obtain ⟨P, hP⟩ := hall 0 hdet
  have hzero : TauCeti.slFinTwoBasis ℂ 2 = 0 :=
    (conjMatrixLieEquiv P).injective (hP.trans (map_zero (conjMatrixLieEquiv P)).symm)
  exact (TauCeti.slFinTwoBasis ℂ).ne_zero 2 hzero

private theorem conj_slFinTwoBasis_two_eq (h' : SpecialLinear.sl (Fin 2) ℂ)
    (P : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hcomm : h'.val * (P : Matrix (Fin 2) (Fin 2) ℂ) =
      (P : Matrix (Fin 2) (Fin 2) ℂ) * (TauCeti.slFinTwoBasis ℂ 2).val) :
    conjMatrixLieEquiv P (TauCeti.slFinTwoBasis ℂ 2) = h' := by
  apply Subtype.ext
  rw [conjMatrixLieEquiv_apply_val, ← hcomm, Matrix.mul_assoc,
    ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one]

/-- Every trace-zero $2 \times 2$ complex matrix $h'$ of determinant $-1$ is conjugate via
$GL(2, \mathbb{C})$ to the standard Cartan element $h = E_{00} - E_{11}$. -/
theorem exists_gl_conj_eq_of_det_eq_neg_one (h' : SpecialLinear.sl (Fin 2) ℂ)
    (hdet : h'.val.det = -1) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      conjMatrixLieEquiv P (TauCeti.slFinTwoBasis ℂ 2) = h' := by
  set a : ℂ := h'.val 0 0
  set b : ℂ := h'.val 0 1
  set c : ℂ := h'.val 1 0
  have h11 : h'.val 1 1 = -a := TauCeti.val_one_one_eq_neg_val_zero_zero h'
  have hsq : a ^ 2 + b * c = 1 := by
    rw [Matrix.det_fin_two] at hdet
    change a * h'.val 1 1 - b * c = -1 at hdet
    rw [h11] at hdet
    linear_combination -hdet
  have hh0 : (TauCeti.slFinTwoBasis ℂ 2).val =
      Matrix.of (fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (1 : ℂ)
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => -1) := by
    rw [TauCeti.slFinTwoBasis_two, SpecialLinear.val_singleSubSingle]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  by_cases hb : b ≠ 0
  · let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of (fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => b
        | 0, 1 => b
        | 1, 0 => 1 - a
        | 1, 1 => -1 - a)
    have hMdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.of_apply]
      have hval : b * (-1 - a) - b * (1 - a) = -(2 * b) := by ring
      rw [hval, neg_ne_zero]
      exact mul_ne_zero two_ne_zero hb
    let P := Matrix.GeneralLinearGroup.mkOfDetNeZero M hMdet
    have hPval : (P : Matrix (Fin 2) (Fin 2) ℂ) = M := rfl
    refine ⟨P, conj_slFinTwoBasis_two_eq h' P ?_⟩
    rw [hh0, hPval]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply]
    · change a * b + b * (1 - a) = b * 1 + b * 0; ring
    · change a * b + b * (-1 - a) = b * 0 + b * (-1); ring
    · change c * b + h'.val 1 1 * (1 - a) = (1 - a) * 1 + (-1 - a) * 0
      rw [h11]; linear_combination hsq
    · change c * b + h'.val 1 1 * (-1 - a) = (1 - a) * 0 + (-1 - a) * (-1)
      rw [h11]; linear_combination hsq
  · push Not at hb
    have ha2 : a ^ 2 = 1 := by simpa [hb] using hsq
    rcases sq_eq_one_iff.mp ha2 with ha | ha
    · let M : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of (fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => 2
          | 0, 1 => 0
          | 1, 0 => c
          | 1, 1 => 1)
      have hMdet : M.det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simp [M]
      let P := Matrix.GeneralLinearGroup.mkOfDetNeZero M hMdet
      have hPval : (P : Matrix (Fin 2) (Fin 2) ℂ) = M := rfl
      refine ⟨P, conj_slFinTwoBasis_two_eq h' P ?_⟩
      rw [hh0, hPval]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply]
      · change a * 2 + b * c = 2 * 1 + 0 * 0; rw [ha, hb]; ring
      · change a * 0 + b * 1 = 2 * 0 + 0 * (-1); rw [hb]; ring
      · change c * 2 + h'.val 1 1 * c = c * 1 + 1 * 0; rw [h11, ha]; ring
      · change c * 0 + h'.val 1 1 * 1 = c * 0 + 1 * (-1); rw [h11, ha]; ring
    · let M : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of (fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => 0
          | 0, 1 => 2
          | 1, 0 => 1
          | 1, 1 => -c)
      have hMdet : M.det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simp [M]
      let P := Matrix.GeneralLinearGroup.mkOfDetNeZero M hMdet
      have hPval : (P : Matrix (Fin 2) (Fin 2) ℂ) = M := rfl
      refine ⟨P, conj_slFinTwoBasis_two_eq h' P ?_⟩
      rw [hh0, hPval]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply]
      · change a * 0 + b * 1 = 0 * 1 + 2 * 0; rw [hb]; ring
      · change a * 2 + b * (-c) = 0 * 0 + 2 * (-1); rw [ha, hb]; ring
      · change c * 0 + h'.val 1 1 * 1 = 1 * 1 + (-c) * 0; rw [h11, ha]; ring
      · change c * 2 + h'.val 1 1 * (-c) = 1 * 0 + (-c) * (-1); rw [h11, ha]; ring

/-- Conjugating the standard basis of `SpecialLinear.sl (Fin 2) ℂ` by any `P : GL (Fin 2) ℂ`
yields an $\mathfrak{sl}_2$-triple. -/
theorem isSl2Triple_conj_of_det_eq_neg_one (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    IsSl2Triple (conjMatrixLieEquiv P (TauCeti.slFinTwoBasis ℂ 2))
      (conjMatrixLieEquiv P (TauCeti.slFinTwoBasis ℂ 0))
      (conjMatrixLieEquiv P (TauCeti.slFinTwoBasis ℂ 1)) := by
  have hbase : IsSl2Triple (TauCeti.slFinTwoBasis ℂ 2) (TauCeti.slFinTwoBasis ℂ 0)
      (TauCeti.slFinTwoBasis ℂ 1) := by
    rw [TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one, TauCeti.slFinTwoBasis_two]
    exact TauCeti.isSl2Triple_single (R := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1)
  refine hbase.map (conjMatrixLieEquiv P : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆
      SpecialLinear.sl (Fin 2) ℂ) ?_
  intro hzero
  exact (TauCeti.slFinTwoBasis ℂ).ne_zero 2
    ((conjMatrixLieEquiv P).injective (hzero.trans (map_zero (conjMatrixLieEquiv P)).symm))

/-- Any $h' \in \mathfrak{sl}(2, \mathbb{C})$ with $\det(h') = -1$ extends via matrix
conjugation to an $\mathfrak{sl}_2$-triple in $\mathfrak{sl}(2, \mathbb{C})$. -/
theorem exists_isSl2Triple_conj_of_det_eq_neg_one (h' : SpecialLinear.sl (Fin 2) ℂ)
    (hdet : h'.val.det = -1) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      conjMatrixLieEquiv P (TauCeti.slFinTwoBasis ℂ 2) = h' ∧
      IsSl2Triple h' (conjMatrixLieEquiv P (TauCeti.slFinTwoBasis ℂ 0))
        (conjMatrixLieEquiv P (TauCeti.slFinTwoBasis ℂ 1)) := by
  obtain ⟨P, hP⟩ := exists_gl_conj_eq_of_det_eq_neg_one h' hdet
  refine ⟨P, hP, ?_⟩
  rw [← hP]
  exact isSl2Triple_conj_of_det_eq_neg_one P

end Sl2Conj

section RepConj

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

private def LiePullback
    (_τ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)
    (V : Type u) : Type u :=
  V

namespace LiePullback

variable (τ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)
  (V : Type u) [AddCommGroup V] [Module ℂ V]

private instance : AddCommGroup (LiePullback τ V) := inferInstanceAs (AddCommGroup V)

private instance : Module ℂ (LiePullback τ V) := inferInstanceAs (Module ℂ V)

private instance [FiniteDimensional ℂ V] : FiniteDimensional ℂ (LiePullback τ V) :=
  inferInstanceAs (FiniteDimensional ℂ V)

private instance [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V] :
    LieRingModule (SpecialLinear.sl (Fin 2) ℂ) (LiePullback τ V) :=
  LieRingModule.compLieHom V τ

private instance [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] :
    LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) (LiePullback τ V) :=
  LieModule.compLieHom V τ

private def equiv : V ≃ₗ[ℂ] LiePullback τ V := LinearEquiv.refl ℂ V

private theorem lie_equiv [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    (x : SpecialLinear.sl (Fin 2) ℂ) (v : V) :
    ⁅x, equiv τ V v⁆ = equiv τ V ⁅τ x, v⁆ :=
  rfl

private theorem isIrreducible [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    (hτ : Function.Surjective τ)
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V] :
    LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) (LiePullback τ V) := by
  let _ : Nontrivial V :=
    LieModule.nontrivial_of_isIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V
  let _ : Nontrivial (LiePullback τ V) := (equiv τ V).injective.nontrivial
  refine LieModule.IsIrreducible.mk fun P hP ↦ ?_
  let Q : LieSubmodule ℂ (SpecialLinear.sl (Fin 2) ℂ) V :=
    { (P : Submodule ℂ (LiePullback τ V)).comap (equiv τ V).toLinearMap with
      lie_mem := fun {y n} hn ↦ by
        obtain ⟨x, rfl⟩ := hτ y
        simp only [Submodule.mem_carrier, SetLike.mem_coe, Submodule.mem_comap,
          LinearEquiv.coe_coe] at hn ⊢
        rw [← lie_equiv]
        exact P.lie_mem hn }
  have hmem (m : LiePullback τ V) : m ∈ P ↔ (equiv τ V).symm m ∈ Q := by
    simp [Q, ← LieSubmodule.mem_toSubmodule]
  rcases IsSimpleOrder.eq_bot_or_eq_top Q with hQ | hQ
  · refine absurd ((LieSubmodule.eq_bot_iff P).mpr fun m hm ↦ ?_) hP
    rw [hmem, hQ, LieSubmodule.mem_bot] at hm
    simpa using congrArg (equiv τ V) hm
  · exact eq_top_iff.mpr fun m _ ↦ (hmem m).mpr (hQ ▸ LieSubmodule.mem_top _)

end LiePullback

private def LieRepPullback {V : Type u} [AddCommGroup V] [Module ℂ V]
    (_φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) : Type u :=
  V

namespace LieRepPullback

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
  (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)

private instance : AddCommGroup (LieRepPullback φ) := inferInstanceAs (AddCommGroup V)

private instance : Module ℂ (LieRepPullback φ) := inferInstanceAs (Module ℂ V)

private instance [FiniteDimensional ℂ V] : FiniteDimensional ℂ (LieRepPullback φ) :=
  inferInstanceAs (FiniteDimensional ℂ V)

private instance : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) (LieRepPullback φ) :=
  LieRingModule.compLieHom V φ

private instance : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) (LieRepPullback φ) :=
  LieModule.compLieHom V φ

private def equiv : V ≃ₗ[ℂ] LieRepPullback φ := LinearEquiv.refl ℂ V

private theorem lie_equiv (x : SpecialLinear.sl (Fin 2) ℂ) (v : V) :
    ⁅x, equiv φ v⁆ = equiv φ (φ x v) :=
  rfl

end LieRepPullback

private theorem exists_linearEquiv_conj_sl2Std
    (τ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ) (m : ℕ) :
    ∃ u : TauCeti.Sl2Std ℂ m ≃ₗ[ℂ] TauCeti.Sl2Std ℂ m,
      ∀ (x : SpecialLinear.sl (Fin 2) ℂ) (w : TauCeti.Sl2Std ℂ m),
        u ⁅τ x, w⁆ = ⁅x, u w⁆ := by
  let _ : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ)
      (LiePullback (τ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)
        (TauCeti.Sl2Std ℂ m)) :=
    LiePullback.isIrreducible (τ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)
      (TauCeti.Sl2Std ℂ m) τ.surjective
  obtain ⟨n, ⟨e⟩, -⟩ := TauCeti.Sl2Std.existsUnique_nonempty_lieModuleEquiv (K := ℂ)
    (M := LiePullback (τ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)
      (TauCeti.Sl2Std ℂ m))
  have hrank : n = m := by
    have h1 := e.toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℂ (LiePullback
        (τ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)
        (TauCeti.Sl2Std ℂ m)) = m + 1 := by
      rw [← (LiePullback.equiv _ _).finrank_eq, TauCeti.Sl2Std.finrank_eq]
    rw [h2, TauCeti.Sl2Std.finrank_eq] at h1
    omega
  rcases hrank with rfl
  refine ⟨(LiePullback.equiv
      (τ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)
      (TauCeti.Sl2Std ℂ n)).trans e.toLinearEquiv, fun x w ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, LieModuleEquiv.coe_toLinearEquiv]
  rw [← LieEquiv.coe_toLieHom τ, ← LiePullback.lie_equiv, ← LieModuleEquiv.coe_coe,
    LieModuleHom.map_lie]

/-- Any Lie algebra automorphism $\tau$ of $\mathfrak{sl}(2, \mathbb{C})$ is realized on every
finite-dimensional $\mathfrak{sl}(2, \mathbb{C})$-module $V$ by a linear automorphism $e$ such
that $e \cdot \tau(x) \cdot v = x \cdot (e v)$. -/
theorem exists_linearEquiv_conj_lie_of_lieEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] [FiniteDimensional ℂ V]
    (τ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ (x : SpecialLinear.sl (Fin 2) ℂ) (v : V), e ⁅τ x, v⁆ = ⁅x, e v⁆ := by
  obtain ⟨k, N, n, hint, hn⟩ :=
    TauCeti.Sl2Std.exists_isInternal_lieModuleEquiv ℂ V
  have hex : ∀ i : Fin k, ∃ f : N i ≃ₗ[ℂ] N i,
      ∀ (x : SpecialLinear.sl (Fin 2) ℂ) (w : N i), f ⁅τ x, w⁆ = ⁅x, f w⁆ := by
    intro i
    obtain ⟨φ⟩ := hn i
    obtain ⟨u, hu⟩ := exists_linearEquiv_conj_sl2Std τ (n i)
    refine ⟨φ.toLinearEquiv.trans (u.trans φ.symm.toLinearEquiv), fun x w ↦ ?_⟩
    simp only [LinearEquiv.trans_apply, LieModuleEquiv.coe_toLinearEquiv]
    have h1 : φ ⁅τ x, w⁆ = ⁅τ x, φ w⁆ := φ.map_lie _ _
    rw [h1, hu x (φ w), ← LieModuleEquiv.coe_coe, ← LieModuleHom.map_lie]
  choose f hf using hex
  let d : (⨁ i, (N i).toSubmodule) ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ (N i).toSubmodule) hint
  let F : (⨁ i, (N i).toSubmodule) ≃ₗ[ℂ] (⨁ i, (N i).toSubmodule) :=
    DFinsupp.mapRange.linearEquiv fun i ↦ f i
  let e : V ≃ₗ[ℂ] V := d.symm.trans (F.trans d)
  have he_of (j : Fin k) (u : (N j).toSubmodule) : e (u : V) = ((f j u : N j) : V) := by
    have hdu : d (DirectSum.of (fun i ↦ ((N i).toSubmodule : Type _)) j u) = (u : V) :=
      DirectSum.coeLinearMap_of (fun i ↦ (N i).toSubmodule) j u
    have hFu : F (DirectSum.of (fun i ↦ ((N i).toSubmodule : Type _)) j u) =
        DirectSum.of (fun i ↦ ((N i).toSubmodule : Type _)) j (f j u) := by
      change DFinsupp.mapRange (fun i ↦ (f i : N i →ₗ[ℂ] N i)) (fun _ ↦ map_zero _)
        (DFinsupp.single j u) = DFinsupp.single j (f j u)
      rw [DFinsupp.mapRange_single]
      rfl
    simp only [e, LinearEquiv.trans_apply]
    rw [← hdu, d.symm_apply_apply, hFu]
    exact DirectSum.coeLinearMap_of (fun i ↦ (N i).toSubmodule) j (f j u)
  refine ⟨e, fun x v ↦ ?_⟩
  obtain ⟨s, rfl⟩ := d.surjective v
  induction s using DirectSum.induction_on with
  | zero => simp
  | of i w =>
    have hd_of : d (DirectSum.of (fun i ↦ ((N i).toSubmodule : Type _)) i w) = (w : V) :=
      DirectSum.coeLinearMap_of (fun i ↦ (N i).toSubmodule) i w
    let wN : N i := ⟨w.1, w.2⟩
    have hlie_mem : ⁅τ x, (w : V)⁆ ∈ (N i).toSubmodule := (N i).lie_mem w.2
    let wl : (N i).toSubmodule := ⟨⁅τ x, (w : V)⁆, hlie_mem⟩
    have hwl : wl = ⁅τ x, wN⁆ := rfl
    rw [hd_of, show ⁅τ x, (w : V)⁆ = (wl : V) from rfl, he_of i wl, he_of i w, hwl, hf i x wN]
    rfl
  | add a b ha hb =>
    simp only [map_add, lie_add, ha, hb]

/-- Endomorphism conjugation form of `exists_linearEquiv_conj_lie_of_lieEquiv`: for any
Lie automorphism $\tau$ of $\mathfrak{sl}(2, \mathbb{C})$ and finite-dimensional module $V$,
there exists $e : V \simeqₗ[\mathbb{C}] V$ with $e \circ \mathrm{toEnd}(\tau x) \circ e^{-1} =
\mathrm{toEnd}(x)$. -/
theorem exists_linearEquiv_conj_toEnd_of_lieEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] [FiniteDimensional ℂ V]
    (τ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ x,
      (e : V →ₗ[ℂ] V) ∘ₗ LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V (τ x) ∘ₗ
        (e.symm : V →ₗ[ℂ] V) = LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V x := by
  obtain ⟨e, he⟩ := exists_linearEquiv_conj_lie_of_lieEquiv (V := V) τ
  refine ⟨e, fun x ↦ LinearMap.ext fun v ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieModule.toEnd_apply_apply]
  rw [he x (e.symm v), e.apply_symm_apply]

/-- Representation homomorphism form of `exists_linearEquiv_conj_lie_of_lieEquiv`: for any
representation $\varphi : \mathfrak{sl}(2, \mathbb{C}) \to \mathfrak{gl}(V)$ on a
finite-dimensional complex vector space $V$ and any Lie automorphism $\tau$ of
$\mathfrak{sl}(2, \mathbb{C})$, there exists $e : V \simeqₗ[\mathbb{C}] V$ with
$e \circ \varphi(\tau x) \circ e^{-1} = \varphi(x)$. -/
theorem exists_linearEquiv_conj_rep_of_lieEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ x,
      (e : V →ₗ[ℂ] V) ∘ₗ φ (τ x) ∘ₗ (e.symm : V →ₗ[ℂ] V) = φ x := by
  obtain ⟨e', he'⟩ := exists_linearEquiv_conj_lie_of_lieEquiv (V := LieRepPullback φ) τ
  let e : V ≃ₗ[ℂ] V := (LieRepPullback.equiv φ).trans (e'.trans (LieRepPullback.equiv φ).symm)
  refine ⟨e, fun x ↦ LinearMap.ext fun v ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hv := he' x (LieRepPullback.equiv φ (e.symm v))
  have hrhs : e' (LieRepPullback.equiv φ (e.symm v)) = LieRepPullback.equiv φ v := by
    simp [e]
  rw [LieRepPullback.lie_equiv, hrhs, LieRepPullback.lie_equiv] at hv
  have hret := congrArg (LieRepPullback.equiv φ).symm hv
  simpa only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using hret

end RepConj

section Spectral

private def eigenspaceLinearEquivOfConj {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] V) {f g : Module.End ℂ V} (h : ∀ v, e (f v) = g (e v)) (μ : ℂ) :
    f.eigenspace μ ≃ₗ[ℂ] g.eigenspace μ where
  toFun v := ⟨e v.1, Module.End.mem_eigenspace_iff.2 <| by
    rw [← h, Module.End.mem_eigenspace_iff.1 v.2, map_smul]⟩
  invFun w := ⟨e.symm w.1, Module.End.mem_eigenspace_iff.2 <| e.injective <| by
    rw [h, e.apply_symm_apply, Module.End.mem_eigenspace_iff.1 w.2, map_smul, e.apply_symm_apply]⟩
  map_add' _ _ := Subtype.ext (e.map_add _ _)
  map_smul' _ _ := Subtype.ext (e.map_smul _ _)
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)

/-- Intertwining linear equivalences preserve eigenvalues of endomorphisms. -/
theorem hasEigenvalue_toEnd_iff_conj {V : Type*} [AddCommGroup V] [Module ℂ V]
    {e : V ≃ₗ[ℂ] V} {f g : Module.End ℂ V} (h : ∀ v, e (f v) = g (e v)) (μ : ℂ) :
    f.HasEigenvalue μ ↔ g.HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff,
    ← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact (eigenspaceLinearEquivOfConj e h μ).toEquiv.nontrivial_congr

private theorem exists_linearEquiv_intertwine_of_det_eq_neg_one {V : Type*} [AddCommGroup V]
    [Module ℂ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] [FiniteDimensional ℂ V]
    {h' : SpecialLinear.sl (Fin 2) ℂ} (hdet : h'.val.det = -1) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ v : V,
      e (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V h' v) =
        LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V (TauCeti.slFinTwoBasis ℂ 2) (e v) := by
  obtain ⟨P, hP⟩ := exists_gl_conj_eq_of_det_eq_neg_one h' hdet
  obtain ⟨e, he⟩ := exists_linearEquiv_conj_toEnd_of_lieEquiv (V := V) (conjMatrixLieEquiv P)
  refine ⟨e, fun v ↦ ?_⟩
  have h2 := LinearMap.congr_fun (he (TauCeti.slFinTwoBasis ℂ 2)) (e v)
  rw [hP] at h2
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply] using h2

/-- Any trace-zero $2 \times 2$ complex matrix $h'$ of determinant $-1$ has the exact same
eigenvalues as the standard Cartan element $h = E_{00} - E_{11}$ on every finite-dimensional
$\mathfrak{sl}(2, \mathbb{C})$-module. -/
theorem hasEigenvalue_toEnd_of_det_eq_neg_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] [FiniteDimensional ℂ V]
    {h' : SpecialLinear.sl (Fin 2) ℂ} (hdet : h'.val.det = -1) (μ : ℂ) :
    (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V h').HasEigenvalue μ ↔
      (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V
        (TauCeti.slFinTwoBasis ℂ 2)).HasEigenvalue μ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_intertwine_of_det_eq_neg_one (V := V) hdet
  exact hasEigenvalue_toEnd_iff_conj he μ

/-- On any finite-dimensional $\mathfrak{sl}(2, \mathbb{C})$-module, every eigenspace of any
$h' \in \mathfrak{sl}(2, \mathbb{C})$ with $\det(h') = -1$ has the same dimension as the
corresponding eigenspace of the standard Cartan element $h = E_{00} - E_{11}$. -/
theorem finrank_eigenspace_toEnd_of_det_eq_neg_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] [FiniteDimensional ℂ V]
    {h' : SpecialLinear.sl (Fin 2) ℂ} (hdet : h'.val.det = -1) (μ : ℂ) :
    Module.finrank ℂ ((LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V h').eigenspace μ) =
      Module.finrank ℂ ((LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V
        (TauCeti.slFinTwoBasis ℂ 2)).eigenspace μ) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_intertwine_of_det_eq_neg_one (V := V) hdet
  exact (eigenspaceLinearEquivOfConj e he μ).finrank_eq

/-- On the standard $(m + 1)$-dimensional irreducible $\mathfrak{sl}(2, \mathbb{C})$-module, the
eigenvalues of any $h' \in \mathfrak{sl}(2, \mathbb{C})$ with $\det(h') = -1$ are precisely
$m, m - 2, \dots, -m$. -/
theorem hasEigenvalue_toEnd_sl2Std_of_det_eq_neg_one (m : ℕ)
    {h' : SpecialLinear.sl (Fin 2) ℂ} (hdet : h'.val.det = -1) (μ : ℂ) :
    (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ m) h').HasEigenvalue μ ↔
      ∃ i : Fin (m + 1), μ = (m : ℂ) - 2 * (i : ℕ) := by
  rw [hasEigenvalue_toEnd_of_det_eq_neg_one hdet μ]
  have hdiag : LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ m)
      (TauCeti.slFinTwoBasis ℂ 2) = TauCeti.Sl2Std.diag ℂ m := by
    ext1 v
    exact TauCeti.Sl2Std.lie_slFinTwoBasis_two v
  rw [hdiag]
  constructor
  · intro hμ
    by_contra! hcon
    exact hμ (TauCeti.Sl2Std.eigenspace_diag_eq_bot hcon)
  · rintro ⟨i, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, (TauCeti.Sl2Std.basis ℂ m).ne_zero i⟩
    exact Module.End.mem_eigenspace_iff.2 (TauCeti.Sl2Std.diag_basis i)

/-- Every $h' \in \mathfrak{sl}(2, \mathbb{C})$ with $\det(h') = -1$ acts diagonalizably on any
finite-dimensional $\mathfrak{sl}(2, \mathbb{C})$-module. -/
theorem iSup_eigenspace_toEnd_eq_top_of_det_eq_neg_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V] [FiniteDimensional ℂ V]
    {h' : SpecialLinear.sl (Fin 2) ℂ} (hdet : h'.val.det = -1) :
    ⨆ μ : ℂ, (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) V h').eigenspace μ = ⊤ := by
  obtain ⟨P, -, ht⟩ := exists_isSl2Triple_conj_of_det_eq_neg_one h' hdet
  exact TauCeti.iSup_eigenspace_toEnd_eq_top (M := V) ht

end Spectral

end LieAlgebra.Sl2Charpoly
