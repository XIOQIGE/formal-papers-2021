/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import TauCeti.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Sl2.Standard

import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.Algebra.Lie.Sl2.WeightMultiplicity
import TauCeti.Algebra.Lie.Submodule.DirectSum
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Characteristic Polynomials and Cartan Multiplicities of `sl(2)` Representations

This module defines the four-variable characteristic polynomial $f_\varphi(z_0, z_1, z_2, z_3)$
of a finite-dimensional representation of $\mathfrak{sl}(2, K)$ and the Cartan weight
multiplicities $d_{n, \varphi}$, together with their invariance, evaluation, base-change, and
direct-sum APIs.

## Main declarations

- **Characteristic polynomials**:
  - `LieAlgebra.Sl2Charpoly.charPolyRep`, `LieAlgebra.Sl2Charpoly.charPoly`: the characteristic
    polynomial $\det(z_0 I + z_1 \varphi(h) + z_2 \varphi(e_1) + z_3 \varphi(e_2))$ in
    $K[z_0, z_1, z_2, z_3]$ (`MvPolynomial (Fin 4) K`).
  - `LieAlgebra.Sl2Charpoly.charPolyRep_def`, `LieAlgebra.Sl2Charpoly.charPoly_def`,
    `LieAlgebra.Sl2Charpoly.charPoly_eq_det`, `LieAlgebra.Sl2Charpoly.charPoly_compLieHom`,
    `LieAlgebra.Sl2Charpoly.charPolyRep_eq_det_toMatrix`,
    `LieAlgebra.Sl2Charpoly.charPoly_eq_det_toMatrix`.
  - `LieAlgebra.Sl2Charpoly.aeval_charPolyRep`, `LieAlgebra.Sl2Charpoly.aeval_charPoly`,
    `LieAlgebra.Sl2Charpoly.eval_charPolyRep`, `LieAlgebra.Sl2Charpoly.eval_charPoly`,
    `LieAlgebra.Sl2Charpoly.eval_charPolyRep_eq_det_add`,
    `LieAlgebra.Sl2Charpoly.eval_charPoly_eq_det_add`,
    `LieAlgebra.Sl2Charpoly.aeval_charPolyRep_zero_right`,
    `LieAlgebra.Sl2Charpoly.aeval_charPoly_zero_right`.
  - `LieAlgebra.Sl2Charpoly.charPolyRep_congr`, `LieAlgebra.Sl2Charpoly.charPoly_congr`,
    `LieAlgebra.Sl2Charpoly.charPolyRep_subsingleton`,
    `LieAlgebra.Sl2Charpoly.charPoly_subsingleton`,
    `LieAlgebra.Sl2Charpoly.charPolyRep_prod`, `LieAlgebra.Sl2Charpoly.charPoly_prod`,
    `LieAlgebra.Sl2Charpoly.charPoly_eq_prod_of_isInternal`.
  - `LieAlgebra.Sl2Charpoly.baseChangeRep`, `LieAlgebra.Sl2Charpoly.charPolyRep_baseChangeRep`,
    `LieAlgebra.Sl2Charpoly.charPoly_baseChangeRep`.
  - `LieAlgebra.Sl2Charpoly.charPoly_sl2Std_zero`, `LieAlgebra.Sl2Charpoly.charPoly_sl2Std_one`,
    `LieAlgebra.Sl2Charpoly.aeval_charPoly_sl2Std_diag`.
- **Cartan weight multiplicities**:
  - `LieAlgebra.Sl2Charpoly.cartanMultRep`, `LieAlgebra.Sl2Charpoly.cartanMult`: the dimension
    $d_{n, \varphi} = \dim \{v \in V \mid \varphi(h) v = n v\}$ for $n \in \mathbb{Z}$.
  - `LieAlgebra.Sl2Charpoly.cartanMultRep_congr`, `LieAlgebra.Sl2Charpoly.cartanMult_congr`,
    `LieAlgebra.Sl2Charpoly.cartanMultRep_prod`, `LieAlgebra.Sl2Charpoly.cartanMult_prod`,
    `LieAlgebra.Sl2Charpoly.cartanMult_eq_sum_of_isInternal`,
    `LieAlgebra.Sl2Charpoly.cartanMultRep_neg`, `LieAlgebra.Sl2Charpoly.cartanMult_neg`,
    `LieAlgebra.Sl2Charpoly.finite_support_cartanMult`,
    `LieAlgebra.Sl2Charpoly.exists_nat_lt_forall_cartanMult_eq_zero`,
    `LieAlgebra.Sl2Charpoly.finsum_cartanMult_eq_finrank`,
    `LieAlgebra.Sl2Charpoly.cartanMultRep_baseChangeRep`,
    `LieAlgebra.Sl2Charpoly.cartanMult_sl2Std`.

## Source correspondence

`main.tex`:
- Section 3, Definition (lines 462–465): `charPolyRep`, `charPoly`, `eval_charPoly`,
  `aeval_charPoly`.
- Section 4, lines 546–547 (`d_{n, \phi}`): `cartanMultRep`, `cartanMult`,
  `cartanMult_neg`, `finsum_cartanMult_eq_finrank`.

## Formalization Notes

None for the characteristic polynomial definition and Cartan multiplicities.
-/

public section

namespace LieAlgebra.Sl2Charpoly

open LieAlgebra LieModule Module
open scoped DirectSum TensorProduct

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Definition and Matrix / Evaluation Formulas -/

section Definition

variable {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V]

/-- **The multiparameter characteristic polynomial of an explicit `sl (Fin 2) K`-representation**:
$f_\varphi(z_0, z_1, z_2, z_3) = \det(z_0 I + z_1 \varphi(h) + z_2 \varphi(e_1) + z_3 \varphi(e_2))$
in `MvPolynomial (Fin 4) K`, where `(e₁, e₂, h)` is `TauCeti.slFinTwoBasis K`. -/
noncomputable def charPolyRep [Module.Free K V] [Module.Finite K V]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) : MvPolynomial (Fin 4) K :=
  let _ := Classical.decEq (Module.Free.ChooseBasisIndex K V)
  let b := Module.Free.chooseBasis K V
  Matrix.det
    ((MvPolynomial.X 0 : MvPolynomial (Fin 4) K) •
        (1 : Matrix _ _ (MvPolynomial (Fin 4) K)) +
      (MvPolynomial.X 1 : MvPolynomial (Fin 4) K) •
        ((LinearMap.toMatrix b b (φ (TauCeti.slFinTwoBasis K 2))).map MvPolynomial.C) +
      (MvPolynomial.X 2 : MvPolynomial (Fin 4) K) •
        ((LinearMap.toMatrix b b (φ (TauCeti.slFinTwoBasis K 0))).map MvPolynomial.C) +
      (MvPolynomial.X 3 : MvPolynomial (Fin 4) K) •
        ((LinearMap.toMatrix b b (φ (TauCeti.slFinTwoBasis K 1))).map MvPolynomial.C))

private lemma toMatrix_baseChange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (A : Type*) [CommRing A] [Algebra K A] (g : Module.End K V) :
    LinearMap.toMatrix (b.baseChange A) (b.baseChange A) (g.baseChange A) =
      (LinearMap.toMatrix b b g).map (algebraMap K A) := by
  ext i j
  simp [LinearMap.toMatrix_apply, Algebra.smul_def]

/-- Definitional unfolding of `charPolyRep`. -/
theorem charPolyRep_def [Module.Free K V] [Module.Finite K V]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    charPolyRep φ = LinearMap.det
      ((MvPolynomial.X 0 : MvPolynomial (Fin 4) K) •
          (1 : Module.End (MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K ⊗[K] V)) +
        (MvPolynomial.X 1 : MvPolynomial (Fin 4) K) •
          (φ (TauCeti.slFinTwoBasis K 2)).baseChange (MvPolynomial (Fin 4) K) +
        (MvPolynomial.X 2 : MvPolynomial (Fin 4) K) •
          (φ (TauCeti.slFinTwoBasis K 0)).baseChange (MvPolynomial (Fin 4) K) +
        (MvPolynomial.X 3 : MvPolynomial (Fin 4) K) •
          (φ (TauCeti.slFinTwoBasis K 1)).baseChange (MvPolynomial (Fin 4) K)) := by
  classical
  rw [charPolyRep, ← LinearMap.det_toMatrix
    ((Module.Free.chooseBasis K V).baseChange (MvPolynomial (Fin 4) K))]
  simp only [map_add, map_smul, LinearMap.toMatrix_one, toMatrix_baseChange,
    MvPolynomial.algebraMap_eq]

variable (K V) in
/-- **The multiparameter characteristic polynomial of a finite-rank `sl (Fin 2) K`-module**:
$f_V(z_0, z_1, z_2, z_3) = \det(z_0 I + z_1 h_V + z_2 (e_1)_V + z_3 (e_2)_V)$
in `MvPolynomial (Fin 4) K`. -/
noncomputable def charPoly [Module.Free K V] [Module.Finite K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] : MvPolynomial (Fin 4) K :=
  charPolyRep (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V)

/-- Definitional unfolding of `charPoly` in terms of `charPolyRep`. -/
theorem charPoly_def [Module.Free K V] [Module.Finite K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] :
    charPoly K V = charPolyRep (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V) :=
  (rfl)

/-- Definitional determinant formula for `charPoly`. -/
theorem charPoly_eq_det [Module.Free K V] [Module.Finite K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] :
    charPoly K V = LinearMap.det
      ((MvPolynomial.X 0 : MvPolynomial (Fin 4) K) •
          (1 : Module.End (MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K ⊗[K] V)) +
        (MvPolynomial.X 1 : MvPolynomial (Fin 4) K) •
          (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
            (TauCeti.slFinTwoBasis K 2)).baseChange (MvPolynomial (Fin 4) K) +
        (MvPolynomial.X 2 : MvPolynomial (Fin 4) K) •
          (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
            (TauCeti.slFinTwoBasis K 0)).baseChange (MvPolynomial (Fin 4) K) +
        (MvPolynomial.X 3 : MvPolynomial (Fin 4) K) •
          (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
            (TauCeti.slFinTwoBasis K 1)).baseChange (MvPolynomial (Fin 4) K)) :=
  charPolyRep_def _

/-- The `charPoly` of a representation lifted via `LieModule.compLieHom` equals `charPolyRep`. -/
@[simp]
theorem charPoly_compLieHom [Module.Free K V] [Module.Finite K V]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    @charPoly K _ V _ _ _ _ (LieRingModule.compLieHom V φ) (LieModule.compLieHom V φ) =
      charPolyRep φ := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V := LieRingModule.compLieHom V φ
  let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V := LieModule.compLieHom V φ
  rw [charPoly_def]
  congr 1

/-- In any finite basis `b` of `V`, `charPolyRep φ` is the determinant of the polynomial matrix
`X₀ I + X₁ [φ(h)]_b + X₂ [φ(e₁)]_b + X₃ [φ(e₂)]_b`. -/
theorem charPolyRep_eq_det_toMatrix [Module.Free K V] [Module.Finite K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    charPolyRep φ = Matrix.det
      ((MvPolynomial.X 0 : MvPolynomial (Fin 4) K) •
          (1 : Matrix ι ι (MvPolynomial (Fin 4) K)) +
        (MvPolynomial.X 1 : MvPolynomial (Fin 4) K) •
          ((LinearMap.toMatrix b b (φ (TauCeti.slFinTwoBasis K 2))).map MvPolynomial.C) +
        (MvPolynomial.X 2 : MvPolynomial (Fin 4) K) •
          ((LinearMap.toMatrix b b (φ (TauCeti.slFinTwoBasis K 0))).map MvPolynomial.C) +
        (MvPolynomial.X 3 : MvPolynomial (Fin 4) K) •
          ((LinearMap.toMatrix b b (φ (TauCeti.slFinTwoBasis K 1))).map MvPolynomial.C)) := by
  rw [charPolyRep_def, ← LinearMap.det_toMatrix (b.baseChange (MvPolynomial (Fin 4) K))]
  simp only [map_add, map_smul, LinearMap.toMatrix_one, toMatrix_baseChange,
    MvPolynomial.algebraMap_eq]

/-- In any finite basis `b` of `V`, `charPoly K V` is the determinant of the polynomial matrix
`X₀ I + X₁ [h_V]_b + X₂ [(e₁)_V]_b + X₃ [(e₂)_V]_b`. -/
theorem charPoly_eq_det_toMatrix [Module.Free K V] [Module.Finite K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] (b : Module.Basis ι K V) :
    charPoly K V = Matrix.det
      ((MvPolynomial.X 0 : MvPolynomial (Fin 4) K) •
          (1 : Matrix ι ι (MvPolynomial (Fin 4) K)) +
        (MvPolynomial.X 1 : MvPolynomial (Fin 4) K) •
          ((LinearMap.toMatrix b b (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
            (TauCeti.slFinTwoBasis K 2))).map MvPolynomial.C) +
        (MvPolynomial.X 2 : MvPolynomial (Fin 4) K) •
          ((LinearMap.toMatrix b b (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
            (TauCeti.slFinTwoBasis K 0))).map MvPolynomial.C) +
        (MvPolynomial.X 3 : MvPolynomial (Fin 4) K) •
          ((LinearMap.toMatrix b b (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
            (TauCeti.slFinTwoBasis K 1))).map MvPolynomial.C)) :=
  charPolyRep_eq_det_toMatrix b _

/-- Evaluating `charPolyRep φ` in any `K`-algebra `A` at `z : Fin 4 → A` computes the determinant
of the scalar-extended linear pencil `z₀ I + z₁ φ(h) + z₂ φ(e₁) + z₃ φ(e₂)`. -/
theorem aeval_charPolyRep [Module.Free K V] [Module.Finite K V]
    {A : Type*} [CommRing A] [Algebra K A]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) (z : Fin 4 → A) :
    MvPolynomial.aeval z (charPolyRep φ) =
      LinearMap.det
        (z 0 • (1 : Module.End A (A ⊗[K] V)) +
          z 1 • (φ (TauCeti.slFinTwoBasis K 2)).baseChange A +
          z 2 • (φ (TauCeti.slFinTwoBasis K 0)).baseChange A +
          z 3 • (φ (TauCeti.slFinTwoBasis K 1)).baseChange A) := by
  classical
  let b := Module.Free.chooseBasis K V
  rw [charPolyRep_eq_det_toMatrix b φ, AlgHom.map_det,
    ← LinearMap.det_toMatrix (b.baseChange A)]
  congr 1
  ext i j
  simp only [map_add, map_smul, LinearMap.toMatrix_one, toMatrix_baseChange, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, AlgHom.mapMatrix_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Evaluating `charPoly K V` in any `K`-algebra `A` at `z : Fin 4 → A` computes the determinant
of the scalar-extended linear pencil `z₀ I + z₁ h_V + z₂ (e₁)_V + z₃ (e₂)_V`. -/
theorem aeval_charPoly [Module.Free K V] [Module.Finite K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] {A : Type*} [CommRing A] [Algebra K A]
    (z : Fin 4 → A) :
    MvPolynomial.aeval z (charPoly K V) =
      LinearMap.det
        (z 0 • (1 : Module.End A (A ⊗[K] V)) +
          z 1 • (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
            (TauCeti.slFinTwoBasis K 2)).baseChange A +
          z 2 • (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
            (TauCeti.slFinTwoBasis K 0)).baseChange A +
          z 3 • (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
            (TauCeti.slFinTwoBasis K 1)).baseChange A) :=
  aeval_charPolyRep _ z

/-- Evaluating `charPolyRep φ` at `z : Fin 4 → K` computes the determinant of
`z₀ I + z₁ φ(h) + z₂ φ(e₁) + z₃ φ(e₂)` on `V`. -/
theorem eval_charPolyRep [Module.Free K V] [Module.Finite K V]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) (z : Fin 4 → K) :
    MvPolynomial.eval z (charPolyRep φ) =
      LinearMap.det
        (z 0 • (1 : Module.End K V) +
          z 1 • φ (TauCeti.slFinTwoBasis K 2) +
          z 2 • φ (TauCeti.slFinTwoBasis K 0) +
          z 3 • φ (TauCeti.slFinTwoBasis K 1)) := by
  classical
  let b := Module.Free.chooseBasis K V
  rw [charPolyRep_eq_det_toMatrix b φ, (MvPolynomial.eval z).map_det,
    ← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  simp only [map_add, map_smul, LinearMap.toMatrix_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, RingHom.mapMatrix_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Evaluating `charPoly K V` at `z : Fin 4 → K` computes the determinant of
`z₀ I + z₁ h_V + z₂ (e₁)_V + z₃ (e₂)_V` on `V`. -/
theorem eval_charPoly [Module.Free K V] [Module.Finite K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] (z : Fin 4 → K) :
    MvPolynomial.eval z (charPoly K V) =
      LinearMap.det
        (z 0 • (1 : Module.End K V) +
          z 1 • LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V (TauCeti.slFinTwoBasis K 2) +
          z 2 • LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V (TauCeti.slFinTwoBasis K 0) +
          z 3 • LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V (TauCeti.slFinTwoBasis K 1)) :=
  eval_charPolyRep _ z

/-- Evaluating `charPolyRep φ` at `(c₀, c₁, c₂, c₃)` computes
$\det(c_0 I + \varphi(c_1 h + c_2 e_1 + c_3 e_2))$. -/
theorem eval_charPolyRep_eq_det_add [Module.Free K V] [Module.Finite K V]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V)
    (c₀ c₁ c₂ c₃ : K) :
    MvPolynomial.eval ![c₀, c₁, c₂, c₃] (charPolyRep φ) =
      LinearMap.det (c₀ • (1 : Module.End K V) +
        φ (c₁ • TauCeti.slFinTwoBasis K 2 + c₂ • TauCeti.slFinTwoBasis K 0 +
          c₃ • TauCeti.slFinTwoBasis K 1)) := by
  rw [eval_charPolyRep]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul,
    add_assoc]

/-- Evaluating `charPoly K V` at `(c₀, c₁, c₂, c₃)` computes
$\det(c_0 I + (c_1 h + c_2 e_1 + c_3 e_2)_V)$. -/
theorem eval_charPoly_eq_det_add [Module.Free K V] [Module.Finite K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] (c₀ c₁ c₂ c₃ : K) :
    MvPolynomial.eval ![c₀, c₁, c₂, c₃] (charPoly K V) =
      LinearMap.det (c₀ • (1 : Module.End K V) +
        LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
          (c₁ • TauCeti.slFinTwoBasis K 2 + c₂ • TauCeti.slFinTwoBasis K 0 +
            c₃ • TauCeti.slFinTwoBasis K 1)) :=
  eval_charPolyRep_eq_det_add _ c₀ c₁ c₂ c₃

/-- Evaluating `charPolyRep φ` at `(a₀, 0, 0, 0)` gives `a₀ ^ Module.finrank K V`. -/
theorem aeval_charPolyRep_zero_right [Module.Free K V] [Module.Finite K V]
    [StrongRankCondition K] {A : Type*} [CommRing A] [Algebra K A]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) (a₀ : A) :
    MvPolynomial.aeval ![a₀, 0, 0, 0] (charPolyRep φ) = a₀ ^ Module.finrank K V := by
  classical
  rw [aeval_charPolyRep]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero]
  let b := Module.Free.chooseBasis K V
  rw [← LinearMap.det_toMatrix (b.baseChange A), map_smul, LinearMap.toMatrix_one,
    Matrix.det_smul, Matrix.det_one, mul_one, Module.finrank_eq_card_chooseBasisIndex]

/-- Evaluating `charPoly K V` at `(a₀, 0, 0, 0)` gives `a₀ ^ Module.finrank K V`. -/
theorem aeval_charPoly_zero_right [Module.Free K V] [Module.Finite K V]
    [StrongRankCondition K] [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] {A : Type*} [CommRing A] [Algebra K A]
    (a₀ : A) :
    MvPolynomial.aeval ![a₀, 0, 0, 0] (charPoly K V) = a₀ ^ Module.finrank K V :=
  aeval_charPolyRep_zero_right _ a₀

end Definition

/-! ### Invariance, Direct Sums, and Base Change -/

section Invariance

variable {K : Type u} [CommRing K]
variable {V : Type v} [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
variable {W : Type w} [AddCommGroup W] [Module K W] [Module.Free K W] [Module.Finite K W]

/-- Intertwining representations have the same characteristic polynomial. -/
theorem charPolyRep_congr {φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V}
    {ψ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K W} (e : V ≃ₗ[K] W)
    (he : ∀ x v, e (φ x v) = ψ x (e v)) :
    charPolyRep φ = charPolyRep ψ := by
  let P := MvPolynomial (Fin 4) K
  let E : P ⊗[K] V ≃ₗ[P] P ⊗[K] W := e.baseChange K P V W
  rw [charPolyRep_def, charPolyRep_def, ← LinearMap.det_conj _ E]
  refine congrArg LinearMap.det (LinearMap.ext fun t ↦ ?_)
  induction t using TensorProduct.inductionOn with
  | tmul p w =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
      LinearMap.smul_apply, one_apply_eq_self, LinearMap.baseChange_tmul, E,
      LinearEquiv.baseChange_symm_tmul, LinearEquiv.baseChange_tmul, map_add,
      TensorProduct.smul_tmul', he, LinearEquiv.apply_symm_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Equivalent `sl (Fin 2) K`-modules have the same characteristic polynomial. -/
theorem charPoly_congr [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) W]
    [LieModule K (SpecialLinear.sl (Fin 2) K) W]
    (e : V ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ W) :
    charPoly K V = charPoly K W :=
  charPolyRep_congr e.toLinearEquiv fun x v ↦ e.map_lie x v

/-- The zero-dimensional representation has characteristic polynomial `1`. -/
@[simp]
theorem charPolyRep_subsingleton [Subsingleton V]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    charPolyRep φ = 1 := by
  rw [charPolyRep_def]
  exact LinearMap.det_eq_one_of_subsingleton _

/-- A zero-dimensional `sl (Fin 2) K`-module has characteristic polynomial `1`. -/
@[simp]
theorem charPoly_subsingleton [Subsingleton V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] :
    charPoly K V = 1 :=
  charPolyRep_subsingleton _

/-- The characteristic polynomial of a product representation is the product of the characteristic
polynomials. -/
theorem charPolyRep_prod (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V)
    (ψ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K W) :
    charPolyRep (φ.prodRepresentation ψ) = charPolyRep φ * charPolyRep ψ := by
  let P := MvPolynomial (Fin 4) K
  let E : P ⊗[K] (V × W) ≃ₗ[P] (P ⊗[K] V) × (P ⊗[K] W) := TensorProduct.prodRight K P P V W
  rw [charPolyRep_def, charPolyRep_def, charPolyRep_def, ← LinearMap.det_prodMap,
    ← LinearMap.det_conj _ E.symm]
  refine congrArg LinearMap.det (LinearMap.ext fun t ↦ E.injective ?_)
  induction t using TensorProduct.inductionOn with
  | tmul a vw =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply, E, TensorProduct.prodRight_tmul, LinearMap.add_apply,
      LinearMap.smul_apply, one_apply_eq_self, LinearMap.baseChange_tmul,
      LieHom.prodRepresentation_apply, LinearMap.prodMap_apply, map_add,
      TensorProduct.smul_tmul']
    ext <;> simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The characteristic polynomial of a binary product of `sl (Fin 2) K`-modules is the product of
the characteristic polynomials. -/
theorem charPoly_prod [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) W]
    [LieModule K (SpecialLinear.sl (Fin 2) K) W] :
    charPoly K (V × W) = charPoly K V * charPoly K W := by
  have htoEnd : LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) (V × W) =
      (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V).prodRepresentation
        (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) W) := by
    refine LieHom.ext fun x ↦ LinearMap.ext fun p ↦ ?_
    simp [TauCeti.lie_prod_apply]
  rw [charPoly_def, htoEnd, charPolyRep_prod, charPoly_def, charPoly_def]

end Invariance

section InternalDirectSum

variable {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V]
  [Module.Free K V] [Module.Finite K V]
  [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
  [LieModule K (SpecialLinear.sl (Fin 2) K) V]

/-- **Multiplicativity over an internal direct sum of Lie submodules.** If `V` is the internal
direct sum of finite free `sl (Fin 2) K`-submodules `N i`, then
`charPoly K V = ∏ i, charPoly K (N i)`. -/
theorem charPoly_eq_prod_of_isInternal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ι → LieSubmodule K (SpecialLinear.sl (Fin 2) K) V}
    [∀ i, Module.Free K (N i)] [∀ i, Module.Finite K (N i)]
    (hN : DirectSum.IsInternal fun i ↦ (N i).toSubmodule) :
    charPoly K V = ∏ i, charPoly K (N i) := by
  classical
  let b : (i : ι) → Module.Basis (Module.Free.ChooseBasisIndex K (N i)) K (N i) :=
    fun i ↦ Module.Free.chooseBasis K (N i)
  let B := hN.collectedBasis b
  have hmaps : ∀ (x : SpecialLinear.sl (Fin 2) K) (i : ι),
      Set.MapsTo (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V x)
        (N i).toSubmodule (N i).toSubmodule :=
    fun x i m hm ↦ (N i).lie_mem hm
  have htoMat (x : SpecialLinear.sl (Fin 2) K) :
      LinearMap.toMatrix B B (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V x) =
        Matrix.blockDiagonal' fun i ↦
          LinearMap.toMatrix (b i) (b i)
            (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) (N i) x) := by
    rw [LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal' hN hN b b (hmaps x)]
    rfl
  rw [charPoly_eq_det_toMatrix B, htoMat, htoMat, htoMat]
  simp_rw [← Matrix.blockDiagonal'_one,
    Matrix.blockDiagonal'_map _ _ (map_zero MvPolynomial.C),
    ← Matrix.blockDiagonal'_smul, ← Matrix.blockDiagonal'_add,
    Matrix.det_blockDiagonal']
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (charPoly_eq_det_toMatrix (b i)).symm

end InternalDirectSum

section BaseChange

variable {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V]

private lemma lie_baseChange_eq (A : Type w) [CommRing A] [Algebra K A]
    (f g : Module.End K V) :
    ⁅f.baseChange A, g.baseChange A⁆ = (⁅f, g⁆).baseChange A := by
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul a v =>
    simp [LieRing.of_associative_ring_bracket, mul_apply_eq_comp]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Scalar extension of an `sl (Fin 2) K`-representation `φ` on `V` to an
`sl (Fin 2) A`-representation on `A ⊗[K] V` for any `K`-algebra `A`, sending
`slFinTwoBasis A i` to `(φ (slFinTwoBasis K i)).baseChange A`. -/
noncomputable def baseChangeRep (A : Type w) [CommRing A] [Algebra K A]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    SpecialLinear.sl (Fin 2) A →ₗ⁅A⁆ Module.End A (A ⊗[K] V) :=
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis A)
    (TauCeti.lie_slFinTwoBasis_zero_one A)
    (TauCeti.lie_slFinTwoBasis_two_zero A)
    (TauCeti.lie_slFinTwoBasis_two_one A)
    ((φ (TauCeti.slFinTwoBasis K 0)).baseChange A)
    ((φ (TauCeti.slFinTwoBasis K 1)).baseChange A)
    ((φ (TauCeti.slFinTwoBasis K 2)).baseChange A)
    (by
      rw [lie_baseChange_eq, ← LieHom.map_lie, TauCeti.lie_slFinTwoBasis_zero_one K])
    (by
      rw [lie_baseChange_eq, ← LieHom.map_lie, TauCeti.lie_slFinTwoBasis_two_zero K,
        map_smul, LinearMap.baseChange_smul, two_smul, two_smul])
    (by
      rw [lie_baseChange_eq, ← LieHom.map_lie, TauCeti.lie_slFinTwoBasis_two_one K,
        map_neg, map_smul, ← neg_one_smul K, LinearMap.baseChange_smul,
        LinearMap.baseChange_smul, neg_one_smul, two_smul, two_smul])

/-- Action of `baseChangeRep A φ` on the raising element `slFinTwoBasis A 0`. -/
theorem baseChangeRep_apply_zero (A : Type w) [CommRing A] [Algebra K A]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    baseChangeRep A φ (TauCeti.slFinTwoBasis A 0) =
      (φ (TauCeti.slFinTwoBasis K 0)).baseChange A := by
  unfold baseChangeRep
  rw [TauCeti.lieHomOfSl2Basis_apply]
  rfl

/-- Action of `baseChangeRep A φ` on the lowering element `slFinTwoBasis A 1`. -/
theorem baseChangeRep_apply_one (A : Type w) [CommRing A] [Algebra K A]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    baseChangeRep A φ (TauCeti.slFinTwoBasis A 1) =
      (φ (TauCeti.slFinTwoBasis K 1)).baseChange A := by
  unfold baseChangeRep
  rw [TauCeti.lieHomOfSl2Basis_apply]
  rfl

/-- Action of `baseChangeRep A φ` on the Cartan element `slFinTwoBasis A 2`. -/
theorem baseChangeRep_apply_two (A : Type w) [CommRing A] [Algebra K A]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    baseChangeRep A φ (TauCeti.slFinTwoBasis A 2) =
      (φ (TauCeti.slFinTwoBasis K 2)).baseChange A := by
  unfold baseChangeRep
  rw [TauCeti.lieHomOfSl2Basis_apply]
  rfl

/-- Scalar extension commutes with the characteristic polynomial `charPolyRep`. -/
theorem charPolyRep_baseChangeRep [Module.Free K V] [Module.Finite K V]
    (A : Type w) [CommRing A] [Algebra K A]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    charPolyRep (baseChangeRep A φ) = MvPolynomial.map (algebraMap K A) (charPolyRep φ) := by
  classical
  let b := Module.Free.chooseBasis K V
  rw [charPolyRep_eq_det_toMatrix (b.baseChange A), charPolyRep_eq_det_toMatrix b,
    (MvPolynomial.map (algebraMap K A)).map_det]
  congr 1
  ext i j
  simp only [map_add, baseChangeRep_apply_zero, baseChangeRep_apply_one,
    baseChangeRep_apply_two, toMatrix_baseChange, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, RingHom.mapMatrix_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Scalar extension commutes with the characteristic polynomial `charPoly`. -/
theorem charPoly_baseChangeRep [Module.Free K V] [Module.Finite K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V]
    (A : Type w) [CommRing A] [Algebra K A] :
    charPolyRep (baseChangeRep A (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V)) =
      MvPolynomial.map (algebraMap K A) (charPoly K V) :=
  charPolyRep_baseChangeRep A _

end BaseChange

/-! ### Standard Modules and Cartan Weight Multiplicities -/

section StandardExamples

variable {K : Type u} [CommRing K]

private lemma toEnd_sl2Std_zero (m : ℕ) :
    LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K m)
        (TauCeti.slFinTwoBasis K 0) =
      TauCeti.Sl2Std.raise K m :=
  LinearMap.ext fun v ↦ TauCeti.Sl2Std.lie_slFinTwoBasis_zero v

private lemma toEnd_sl2Std_one (m : ℕ) :
    LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K m)
        (TauCeti.slFinTwoBasis K 1) =
      TauCeti.Sl2Std.lower K m :=
  LinearMap.ext fun v ↦ TauCeti.Sl2Std.lie_slFinTwoBasis_one v

private lemma toEnd_sl2Std_two (m : ℕ) :
    LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) (TauCeti.Sl2Std K m)
        (TauCeti.slFinTwoBasis K 2) =
      TauCeti.Sl2Std.diag K m :=
  LinearMap.ext fun v ↦ TauCeti.Sl2Std.lie_slFinTwoBasis_two v

/-- The trivial representation `Sl2Std K 0` has characteristic polynomial `z₀`. -/
theorem charPoly_sl2Std_zero :
    charPoly K (TauCeti.Sl2Std K 0) = MvPolynomial.X 0 := by
  rw [charPoly_eq_det_toMatrix (TauCeti.Sl2Std.basis K 0)]
  rw [toEnd_sl2Std_zero, toEnd_sl2Std_one, toEnd_sl2Std_two]
  have hdiag0 : TauCeti.Sl2Std.diag K 0 = 0 := by
    apply (TauCeti.Sl2Std.basis K 0).ext
    intro i
    fin_cases i
    simp [TauCeti.Sl2Std.diag_basis]
  rw [hdiag0, TauCeti.Sl2Std.raise_zero, TauCeti.Sl2Std.lower_zero]
  simp

/-- The defining `2`-dimensional representation `Sl2Std K 1` has characteristic polynomial
$z_0^2 - (z_1^2 + z_2 z_3)$. -/
theorem charPoly_sl2Std_one :
    charPoly K (TauCeti.Sl2Std K 1) =
      MvPolynomial.X 0 ^ 2 - (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3) := by
  rw [charPoly_eq_det_toMatrix (TauCeti.Sl2Std.basis K 1)]
  rw [toEnd_sl2Std_zero, toEnd_sl2Std_one, toEnd_sl2Std_two]
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    LinearMap.toMatrix_apply, TauCeti.Sl2Std.diag_basis, TauCeti.Sl2Std.raise_basis,
    map_smul, Basis.repr_self, smul_eq_mul, Finsupp.smul_single, Finsupp.single_apply]
  have hlow0 : TauCeti.Sl2Std.lower K 1 (TauCeti.Sl2Std.basis K 1 0) =
      TauCeti.Sl2Std.basis K 1 1 := by
    rw [TauCeti.Sl2Std.lower_basis 0 (by decide)]
    simp
  simp [hlow0, map_ofNat]
  ring

/-- Evaluating `charPoly K (Sl2Std K m)` on the Cartan line `(a₀, a₁, 0, 0)` yields
$\prod_{i=0}^{m} (a_0 + (m - 2i) a_1)$. -/
theorem aeval_charPoly_sl2Std_diag {A : Type*} [CommRing A] [Algebra K A]
    (m : ℕ) (a₀ a₁ : A) :
    MvPolynomial.aeval ![a₀, a₁, 0, 0] (charPoly K (TauCeti.Sl2Std K m)) =
      ∏ i : Fin (m + 1), (a₀ + ((m : A) - 2 * (i : ℕ)) * a₁) := by
  let b := TauCeti.Sl2Std.basis K m
  rw [aeval_charPoly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero,
    toEnd_sl2Std_two]
  rw [← LinearMap.det_toMatrix (b.baseChange A)]
  have hmat :
      LinearMap.toMatrix (b.baseChange A) (b.baseChange A)
          (a₀ • (1 : Module.End A (A ⊗[K] TauCeti.Sl2Std K m)) +
            a₁ • (TauCeti.Sl2Std.diag K m).baseChange A) =
        Matrix.diagonal fun i : Fin (m + 1) ↦ a₀ + ((m : A) - 2 * (i : ℕ)) * a₁ := by
    rw [map_add, map_smul, map_smul, LinearMap.toMatrix_one, toMatrix_baseChange]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      Matrix.diagonal_apply, LinearMap.toMatrix_apply, b, TauCeti.Sl2Std.diag_basis, smul_eq_mul]
    split_ifs with hij
    · subst hij
      simp [mul_comm, map_ofNat]
    · simp [hij]
  rw [hmat, Matrix.det_diagonal]

end StandardExamples

section CartanMultiplicity

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- **The Cartan weight multiplicity $d_{n, \varphi}$** of an integer weight $n \in \mathbb{Z}$ for
an explicit `sl (Fin 2) K`-representation `φ`: the dimension of the $n$-eigenspace of `φ(h)`. -/
noncomputable def cartanMultRep
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) (n : ℤ) : ℕ :=
  Module.finrank K ((φ (TauCeti.slFinTwoBasis K 2)).eigenspace (n : K))

/-- Definitional unfolding of `cartanMultRep`. -/
theorem cartanMultRep_def
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) (n : ℤ) :
    cartanMultRep φ n =
      Module.finrank K ((φ (TauCeti.slFinTwoBasis K 2)).eigenspace (n : K)) :=
  (rfl)

variable (K V) in
/-- **The Cartan weight multiplicity $d_{n, V}$** of an integer weight $n \in \mathbb{Z}$ for an
`sl (Fin 2) K`-module `V`: the dimension of the $n$-eigenspace of `h = E₀₀ - E₁₁`. -/
noncomputable def cartanMult
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] (n : ℤ) : ℕ :=
  cartanMultRep (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V) n

/-- Definitional unfolding of `cartanMult` in terms of `cartanMultRep`. -/
theorem cartanMult_def
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] (n : ℤ) :
    cartanMult K V n = cartanMultRep (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V) n :=
  (rfl)

/-- The `cartanMult` of a representation lifted via `LieModule.compLieHom` equals
`cartanMultRep`. -/
@[simp]
theorem cartanMult_compLieHom
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) (n : ℤ) :
    @cartanMult K _ V _ _ (LieRingModule.compLieHom V φ) (LieModule.compLieHom V φ) n =
      cartanMultRep φ n := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V := LieRingModule.compLieHom V φ
  let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V := LieModule.compLieHom V φ
  rw [cartanMult_def]
  congr 1

variable {W : Type w} [AddCommGroup W] [Module K W]

/-- Intertwining representations have the same Cartan weight multiplicities. -/
theorem cartanMultRep_congr
    {φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V}
    {ψ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K W} (e : V ≃ₗ[K] W)
    (he : ∀ x v, e (φ x v) = ψ x (e v)) (n : ℤ) :
    cartanMultRep φ n = cartanMultRep ψ n := by
  rw [cartanMultRep_def, cartanMultRep_def]
  have hcomap : (φ (TauCeti.slFinTwoBasis K 2)).eigenspace (n : K) =
      ((ψ (TauCeti.slFinTwoBasis K 2)).eigenspace (n : K)).comap e.toLinearMap :=
    TauCeti.eigenspace_eq_comap_of_intertwine (he _) (n : K)
  rw [hcomap]
  exact ((Submodule.equivMapOfInjective e.toLinearMap e.injective _).trans
    (LinearEquiv.ofEq _ _ (by
      rw [Submodule.map_comap_eq, LinearMap.range_eq_top.mpr e.surjective, top_inf_eq]))).finrank_eq

/-- Equivalent `sl (Fin 2) K`-modules have the same Cartan weight multiplicities. -/
theorem cartanMult_congr
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) W]
    [LieModule K (SpecialLinear.sl (Fin 2) K) W]
    (e : V ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ W) (n : ℤ) :
    cartanMult K V n = cartanMult K W n :=
  cartanMultRep_congr e.toLinearEquiv (fun x v ↦ e.map_lie x v) n

/-- A zero-dimensional representation has zero Cartan multiplicities. -/
@[simp]
theorem cartanMultRep_subsingleton [Subsingleton V]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) (n : ℤ) :
    cartanMultRep φ n = 0 :=
  Module.finrank_zero_of_subsingleton

/-- A zero-dimensional `sl (Fin 2) K`-module has zero Cartan multiplicities. -/
@[simp]
theorem cartanMult_subsingleton [Subsingleton V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] (n : ℤ) :
    cartanMult K V n = 0 :=
  cartanMultRep_subsingleton _ n

private def piMapEigenspaceEquiv {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (f : ∀ i, Module.End K (M i)) (μ : K) :
    Module.End.eigenspace (LinearMap.piMap f) μ ≃ₗ[K] (i : ι) → (f i).eigenspace μ where
  toFun v i := ⟨v.1 i, Module.End.mem_eigenspace_iff.2
    (congr_fun (Module.End.mem_eigenspace_iff.1 v.2) i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun i ↦ (w i).1, Module.End.mem_eigenspace_iff.2
    (funext fun i ↦ Module.End.mem_eigenspace_iff.1 (w i).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def prodMapEigenspaceEquiv {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (f₁ : Module.End K M₁) (f₂ : Module.End K M₂) (μ : K) :
    Module.End.eigenspace (f₁.prodMap f₂) μ ≃ₗ[K] f₁.eigenspace μ × f₂.eigenspace μ where
  toFun v :=
    (⟨v.1.1, Module.End.mem_eigenspace_iff.2
        (congrArg Prod.fst (Module.End.mem_eigenspace_iff.1 v.2))⟩,
      ⟨v.1.2, Module.End.mem_eigenspace_iff.2
        (congrArg Prod.snd (Module.End.mem_eigenspace_iff.1 v.2))⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨(w.1.1, w.2.1), Module.End.mem_eigenspace_iff.2
    (Prod.ext (Module.End.mem_eigenspace_iff.1 w.1.2) (Module.End.mem_eigenspace_iff.1 w.2.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cartan weight multiplicities add over product representations. -/
theorem cartanMultRep_prod [FiniteDimensional K V] [FiniteDimensional K W]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V)
    (ψ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K W) (n : ℤ) :
    cartanMultRep (φ.prodRepresentation ψ) n = cartanMultRep φ n + cartanMultRep ψ n := by
  rw [cartanMultRep_def, cartanMultRep_def, cartanMultRep_def]
  have hprod : (φ.prodRepresentation ψ) (TauCeti.slFinTwoBasis K 2) =
      (φ (TauCeti.slFinTwoBasis K 2)).prodMap (ψ (TauCeti.slFinTwoBasis K 2)) := by
    ext p <;> simp [LieHom.prodRepresentation_apply]
  rw [hprod, (prodMapEigenspaceEquiv _ _ (n : K)).finrank_eq, Module.finrank_prod]

/-- Cartan weight multiplicities add over binary products of `sl (Fin 2) K`-modules. -/
theorem cartanMult_prod [FiniteDimensional K V] [FiniteDimensional K W]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) W]
    [LieModule K (SpecialLinear.sl (Fin 2) K) W] (n : ℤ) :
    cartanMult K (V × W) n = cartanMult K V n + cartanMult K W n := by
  have htoEnd : LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) (V × W) =
      (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V).prodRepresentation
        (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) W) := by
    refine LieHom.ext fun x ↦ LinearMap.ext fun p ↦ ?_
    simp [TauCeti.lie_prod_apply]
  rw [cartanMult_def, htoEnd, cartanMultRep_prod, cartanMult_def, cartanMult_def]

/-- **Additivity of Cartan multiplicities over an internal direct sum of Lie submodules.** -/
theorem cartanMult_eq_sum_of_isInternal [FiniteDimensional K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ι → LieSubmodule K (SpecialLinear.sl (Fin 2) K) V}
    (hN : DirectSum.IsInternal fun i ↦ (N i).toSubmodule) (n : ℤ) :
    cartanMult K V n = ∑ i, cartanMult K (N i) n := by
  let e : V ≃ₗ[K] (i : ι) → N i :=
    (DirectSum.lieModuleEquivOfIsInternal N hN).symm.toLinearEquiv.trans
      (DirectSum.linearEquivFunOnFintype K ι fun i ↦ N i)
  let f : ∀ i, Module.End K (N i) :=
    fun i ↦ LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) (N i) (TauCeti.slFinTwoBasis K 2)
  have hint : ∀ v : V, e (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
      (TauCeti.slFinTwoBasis K 2) v) = LinearMap.piMap f (e v) := by
    intro v
    refine funext fun i ↦ ?_
    have hlie := congrArg (fun d : ⨁ j, N j ↦ d i)
      ((DirectSum.lieModuleEquivOfIsInternal N hN).symm.map_lie
        (TauCeti.slFinTwoBasis K 2) v)
    rw [DirectSum.lie_module_bracket_apply] at hlie
    simpa only [e, f, LinearMap.coe_piMap, LinearEquiv.trans_apply,
      LieModuleEquiv.coe_toLinearEquiv, LieModuleEquiv.coe_toLieModuleHom,
      DirectSum.linearEquivFunOnFintype_apply, LieModule.toEnd_apply_apply, Pi.map_apply] using hlie
  have hcomap : (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
      (TauCeti.slFinTwoBasis K 2)).eigenspace (n : K) =
      (Module.End.eigenspace (LinearMap.piMap f) (n : K)).comap e.toLinearMap :=
    TauCeti.eigenspace_eq_comap_of_intertwine hint (n : K)
  have hdim : Module.finrank K ((LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
      (TauCeti.slFinTwoBasis K 2)).eigenspace (n : K)) =
      Module.finrank K (Module.End.eigenspace (LinearMap.piMap f) (n : K)) := by
    rw [hcomap]
    exact ((Submodule.equivMapOfInjective e.toLinearMap e.injective _).trans
      (LinearEquiv.ofEq _ _ (by
        rw [Submodule.map_comap_eq, LinearMap.range_eq_top.mpr e.surjective,
          top_inf_eq]))).finrank_eq
  rw [cartanMult_def, cartanMultRep_def, hdim, (piMapEigenspaceEquiv f (n : K)).finrank_eq,
    Module.finrank_pi_fintype]
  rfl

/-- Scalar extension to a field `A` preserves Cartan weight multiplicities. -/
theorem cartanMultRep_baseChangeRep {A : Type w} [Field A] [Algebra K A]
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) (n : ℤ) :
    cartanMultRep (baseChangeRep A φ) n = cartanMultRep φ n := by
  rw [cartanMultRep_def, cartanMultRep_def, baseChangeRep_apply_two,
    Module.End.eigenspace_def, Module.End.eigenspace_def]
  have hbc : (φ (TauCeti.slFinTwoBasis K 2)).baseChange A - (n : A) • 1 =
      (φ (TauCeti.slFinTwoBasis K 2) - (n : K) • 1).baseChange A := by
    refine LinearMap.ext fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        LinearMap.baseChange_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hbc]
  calc Module.finrank A (LinearMap.ker ((φ (TauCeti.slFinTwoBasis K 2) - (n : K) • 1).baseChange A))
      = Module.finrank A (A ⊗[K] LinearMap.ker (φ (TauCeti.slFinTwoBasis K 2) - (n : K) • 1)) :=
        (LinearMap.tensorKerEquiv A A _).finrank_eq.symm
    _ = Module.finrank K (LinearMap.ker (φ (TauCeti.slFinTwoBasis K 2) - (n : K) • 1)) :=
        Module.finrank_baseChange

section CharZero

variable [CharZero K]

/-- The Cartan weight multiplicities of the standard irreducible `Sl2Std K m`:
`1` when `-(m : ℤ) ≤ n ≤ m` and `n ≡ m (mod 2)`, and `0` otherwise. -/
theorem cartanMult_sl2Std (m : ℕ) (n : ℤ) :
    cartanMult K (TauCeti.Sl2Std K m) n =
      if -(m : ℤ) ≤ n ∧ n ≤ (m : ℤ) ∧ 2 ∣ ((m : ℤ) - n) then 1 else 0 := by
  rw [cartanMult_def, cartanMultRep_def, toEnd_sl2Std_two]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h.2.2
    have hle : k ≤ m := by omega
    have hnonneg : 0 ≤ k := by omega
    let i : Fin (m + 1) := ⟨k.toNat, by omega⟩
    have hi : ((m : K) - 2 * (i : ℕ)) = (n : K) := by
      have hki : ((i : ℕ) : ℤ) = k := Int.toNat_of_nonneg hnonneg
      have hcast : ((m : ℤ) - 2 * (i : ℕ)) = n := by omega
      exact_mod_cast hcast
    rw [← hi]
    exact TauCeti.Sl2Std.finrank_eigenspace_diag i
  · have hne : ∀ i : Fin (m + 1), (n : K) ≠ (m : K) - 2 * (i : ℕ) := by
      intro i hc
      have hzi : n = (m : ℤ) - 2 * ((i : ℕ) : ℤ) := by exact_mod_cast hc
      have hilt := i.isLt
      exact h ⟨by omega, by omega, ⟨i, by omega⟩⟩
    rw [TauCeti.Sl2Std.eigenspace_diag_eq_bot hne, finrank_bot]

variable [FiniteDimensional K V]

/-- Weight symmetry $d_{-n, V} = d_{n, V}$ for `sl (Fin 2) K`-modules over characteristic zero. -/
theorem cartanMult_neg [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] (n : ℤ) :
    cartanMult K V (-n) = cartanMult K V n := by
  rw [cartanMult_def, cartanMultRep_def, cartanMult_def, cartanMultRep_def,
    TauCeti.slFinTwoBasis_two, Int.cast_neg]
  exact (TauCeti.finrank_eigenspace_toEnd_neg
    (TauCeti.isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)) (n : K)).symm

/-- Weight symmetry $d_{-n, \varphi} = d_{n, \varphi}$ for explicit `sl (Fin 2) K`-representations
over characteristic zero. -/
theorem cartanMultRep_neg (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) (n : ℤ) :
    cartanMultRep φ (-n) = cartanMultRep φ n := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V := LieRingModule.compLieHom V φ
  let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V := LieModule.compLieHom V φ
  rw [← cartanMult_compLieHom φ (-n), ← cartanMult_compLieHom φ n]
  exact cartanMult_neg (K := K) (V := V) n

/-- Only finitely many integer weights have nonzero Cartan multiplicity on a finite-dimensional
`sl (Fin 2) K`-module. -/
theorem finite_support_cartanMult [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] :
    (Function.support (cartanMult K V)).Finite := by
  have hind : iSupIndep fun z : ℤ ↦
      (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
        (TauCeti.slFinTwoBasis K 2)).eigenspace (z : K) :=
    (TauCeti.isInternal_eigenspace_toEnd_intCast_slFinTwo (K := K) (M := V)).submodule_iSupIndep
  have hne : {z : ℤ | (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
      (TauCeti.slFinTwoBasis K 2)).eigenspace (z : K) ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  refine hne.subset fun z hz ↦ ?_
  rw [Set.mem_ofPred_eq]
  intro hbot
  apply hz
  rw [cartanMult_def, cartanMultRep_def, hbot, finrank_bot]

/-- Only finitely many integer weights have nonzero Cartan multiplicity for an explicit
`sl (Fin 2) K`-representation. -/
theorem finite_support_cartanMultRep (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    (Function.support (cartanMultRep φ)).Finite := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V := LieRingModule.compLieHom V φ
  let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V := LieModule.compLieHom V φ
  have hsup : Function.support (cartanMultRep φ) = Function.support (cartanMult K V) := by
    ext n
    simp only [Function.mem_support, cartanMult_compLieHom]
  rw [hsup]
  exact finite_support_cartanMult (K := K) (V := V)

/-- There is a bound `N : ℕ` above which all Cartan multiplicities vanish. -/
theorem exists_nat_lt_forall_cartanMult_eq_zero [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → cartanMult K V n = 0 := by
  classical
  have hfin := finite_support_cartanMult (K := K) (V := V)
  refine ⟨(hfin.toFinset.sup fun z ↦ z.natAbs), fun n hn ↦ ?_⟩
  by_contra hnz
  have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.2 hnz
  have hle : n.natAbs ≤ hfin.toFinset.sup fun z ↦ z.natAbs := Finset.le_sup hmem
  have habs : |n| = (n.natAbs : ℤ) := Int.abs_eq_natAbs n
  omega

/-- There is a bound `N : ℕ` above which all Cartan multiplicities of `φ` vanish. -/
theorem exists_nat_lt_forall_cartanMultRep_eq_zero
    (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → cartanMultRep φ n = 0 := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V := LieRingModule.compLieHom V φ
  let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V := LieModule.compLieHom V φ
  simp only [← cartanMult_compLieHom φ]
  exact exists_nat_lt_forall_cartanMult_eq_zero (K := K) (V := V)

/-- The Cartan multiplicities sum to the total dimension of `V`. -/
theorem finsum_cartanMult_eq_finrank [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] :
    ∑ᶠ n : ℤ, cartanMult K V n = Module.finrank K V := by
  have hint := TauCeti.isInternal_eigenspace_toEnd_intCast_slFinTwo (K := K) (M := V)
  have hne : {z : ℤ | (LieModule.toEnd K (SpecialLinear.sl (Fin 2) K) V
      (TauCeti.slFinTwoBasis K 2)).eigenspace (z : K) ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hint.submodule_iSupIndep
  exact TauCeti.finsum_finrank_eq_finrank_of_isInternal hint hne

/-- The Cartan multiplicities of `φ` sum to the total dimension of `V`. -/
theorem finsum_cartanMultRep_eq_finrank (φ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    ∑ᶠ n : ℤ, cartanMultRep φ n = Module.finrank K V := by
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V := LieRingModule.compLieHom V φ
  let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V := LieModule.compLieHom V φ
  simp only [← cartanMult_compLieHom φ]
  exact finsum_cartanMult_eq_finrank (K := K) (V := V)

end CharZero

end CartanMultiplicity

end LieAlgebra.Sl2Charpoly
