module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif, "Eigenvalue
   Bounds for Double Saddle-Point Systems", arXiv:2110.13328, https://arxiv.org/abs/2110.13328.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13328.Defs
public import PaperLib.KnotTheory.TristramLevine.Nullity

import PaperLib.LinearAlgebra.Matrix.SymmetricSignature
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Solvability, Inertia, and Characteristic Cubic Roots for Double Saddle-Point Systems

Block-`LDLᵀ` factorization, Proposition 1 (necessary and sufficient invertibility conditions),
Lemma 1 (`\label{lem:inertia1}`, exact inertia `(n + p, m, 0)` of `saddleK`), the `E = 0` full-rank
inertia variant, Corollary 1 (`\label{cor:cubic-poly}`), degenerate zero-root characterization,
polynomial sign characterizations, and root separation for `precCubicPoly` and `modelCubicPoly`.

## Main declarations

- Block factorization and Proposition 1: `saddleKLower`, `saddleKDiag`, `saddleKUpper`,
  `saddleK_eq_ldu`, `saddleK_eq_ldlt`, `prop1_necessary_i`, `prop1_necessary_ii`,
  `prop1_necessary_iii`, `prop1_sufficient`, `prop1_iff_isUnit_schur2`, `prop1_solvability`.
- Lemma 1 and inertia utilities: `posInertia_of_posDef`, `negInertia_of_posDef`,
  `posInertia_congr_eq`, `negInertia_congr_eq`, `eigenvaluesInc_lt_zero_iff_of_nullity_zero`,
  `eigenvaluesInc_pos_iff_of_nullity_zero`, `lem1_posInertia_saddleK`, `lem1_negInertia_saddleK`,
  `lem1_nullity_saddleK`, `lem1_isUnit_saddleK`, `lem1_inertia_saddleK`, `lem1_inertia_saddleKE0`.
- Corollary 1 and cubic root bounds: `cubicPoly_eq_prod_roots`, `cubicPoly_eval_eq_prod`,
  `cor1_cubicPoly_roots`, `cubicMidRoot_eq_zero_of_c_zero`,
  `cubicPoly_pos_roots_mem_of_nonpos`, `cubicPoly_neg_root_le_of_nonneg`,
  `cor1_modelCubicPoly`, `precCubicPoly_root_mem_intervals`, `precCubicPoly_exists_three_roots`.

## Source correspondence

Corresponds to `bg22_tech_report.tex` (`arXiv:2110.13328`):
- Section 2.1 (`\label{eqn:ldlt_k}`): `saddleKLower`, `saddleKDiag`, `saddleKUpper`,
  `saddleK_eq_ldu`, `saddleK_eq_ldlt`, `prop1_*`.
- Section 2.1 (`\label{lem:inertia1}`): `lem1_posInertia_saddleK`, `lem1_negInertia_saddleK`,
  `lem1_inertia_saddleK`.
- Section 2.1 (`\label{cor:cubic-poly}`): `cor1_cubicPoly_roots`, `cubicPoly_eq_prod_roots`.
- Section 3 (`\label{eqn:cubic_j}`, `\label{thm:bounds_prec}`): `cor1_modelCubicPoly`,
  `precCubicPoly_root_mem_intervals`, `precCubicPoly_exists_three_roots`.

## Formalization notes

None in Section 2.1. In Section 2.2 (`bg22_tech_report.tex:432`), the claim that `K` and `K_{E=0}`
always share the same inertia holds when `C` has full row rank (`lem1_inertia_saddleKE0`), whereas
for rank-deficient `C` the lower positive bound `p^+_min = 0` (`cubicMidRoot_eq_zero_of_c_zero`).
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_2110_13328

/-! ### 1. Block-LDLᵀ Factorization and Proposition 1 -/

section FactorizationAndProp1

section Factors

section DiagFactor

variable {ι₁ ι₂ ι₃ R : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [CommRing R]

/-- Block-diagonal factor `diag(A, -S₁, S₂)` in the block `L D U` factorization of `saddleK`
(`\eqref{eqn:ldlt_k}`). -/
noncomputable def saddleKDiag (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) R :=
  fromBlocks3 A 0 0 0 (-schur1 A B D) 0 0 0 (schur2 A B C D E)

theorem saddleKDiag_def (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) :
    saddleKDiag A B C D E = fromBlocks3 A 0 0 0 (-schur1 A B D) 0 0 0 (schur2 A B C D E) := by
  rfl

end DiagFactor

variable {ι₁ ι₂ ι₃ R : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [DecidableEq ι₃] [CommRing R]

/-- Lower unit block-triangular factor `L` in the block `L D U` factorization of `saddleK`
(`\eqref{eqn:ldlt_k}`). -/
noncomputable def saddleKLower (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) R :=
  fromBlocks3 1 0 0 (B * A⁻¹) 1 0 0 (-(C * (schur1 A B D)⁻¹)) 1

/-- Upper unit block-triangular factor `U` in the block `L D U` factorization of `saddleK`. -/
noncomputable def saddleKUpper (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) R :=
  fromBlocks3 1 (A⁻¹ * Bᵀ) 0 0 1 (-((schur1 A B D)⁻¹ * Cᵀ)) 0 0 1

theorem saddleKLower_def (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) :
    saddleKLower A B C D = fromBlocks3 1 0 0 (B * A⁻¹) 1 0 0 (-(C * (schur1 A B D)⁻¹)) 1 := by
  rfl

theorem saddleKUpper_def (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) :
    saddleKUpper A B C D = fromBlocks3 1 (A⁻¹ * Bᵀ) 0 0 1 (-((schur1 A B D)⁻¹ * Cᵀ)) 0 0 1 := by
  rfl

/-- When `A` and `D` are symmetric, `(saddleKLower A B C D)ᵀ = saddleKUpper A B C D`. -/
theorem saddleKLower_transpose_eq_saddleKUpper {A : Matrix ι₁ ι₁ R} {D : Matrix ι₂ ι₂ R}
    (hA : A.IsSymm) (hD : D.IsSymm) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R) :
    (saddleKLower A B C D)ᵀ = saddleKUpper A B C D := by
  have hS₁ : (schur1 A B D).IsSymm := by
    rw [schur1_def, Matrix.IsSymm, transpose_add, transpose_mul, transpose_mul,
      transpose_transpose, transpose_nonsing_inv, hA.eq, hD.eq, Matrix.mul_assoc]
  rw [saddleKLower_def, saddleKUpper_def, fromBlocks3_transpose]
  simp only [transpose_one, transpose_zero, transpose_neg, transpose_mul, transpose_nonsing_inv,
    hA.eq, hS₁.eq]

end Factors

section Prop1Section

variable {ι₁ ι₂ ι₃ R : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃] [CommRing R]

theorem det_saddleKLower (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) : (saddleKLower A B C D).det = 1 := by
  rw [saddleKLower_def, det_fromBlocks3_lowerTriangular]
  simp only [det_one, mul_one]

theorem isUnit_saddleKLower (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) : IsUnit (saddleKLower A B C D) :=
  (isUnit_iff_isUnit_det _).mpr (by rw [det_saddleKLower]; exact isUnit_one)

theorem det_saddleKUpper (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) : (saddleKUpper A B C D).det = 1 := by
  rw [saddleKUpper_def, det_fromBlocks3_upperTriangular]
  simp only [det_one, mul_one]

theorem isUnit_saddleKUpper (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) : IsUnit (saddleKUpper A B C D) :=
  (isUnit_iff_isUnit_det _).mpr (by rw [det_saddleKUpper]; exact isUnit_one)

/-- Block `L D U` factorization of `saddleK` when `A` and `schur1 A B D` are invertible. -/
theorem saddleK_eq_ldu {A : Matrix ι₁ ι₁ R} (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    {D : Matrix ι₂ ι₂ R} (E : Matrix ι₃ ι₃ R) (hA : IsUnit A) (hS₁ : IsUnit (schur1 A B D)) :
    saddleK A B C D E =
      saddleKLower A B C D * saddleKDiag A B C D E * saddleKUpper A B C D := by
  have hAinv : A⁻¹ * A = 1 := nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA)
  have hAinv' : A * A⁻¹ = 1 := mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA)
  have hSinv : (schur1 A B D)⁻¹ * schur1 A B D = 1 :=
    nonsing_inv_mul _ ((schur1 A B D).isUnit_iff_isUnit_det.mp hS₁)
  have hSinv' : schur1 A B D * (schur1 A B D)⁻¹ = 1 :=
    mul_nonsing_inv _ ((schur1 A B D).isUnit_iff_isUnit_det.mp hS₁)
  rw [saddleKLower_def, saddleKDiag_def, saddleKUpper_def, fromBlocks3_mul, fromBlocks3_mul,
    saddleK_def]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, neg_zero, neg_neg, Matrix.mul_assoc]
  congr 1 <;>
    simp only [← Matrix.mul_assoc, hAinv, hAinv', hSinv, hSinv', Matrix.mul_one, Matrix.one_mul]
  · rw [schur1_def]; abel
  · rw [schur2_def]; abel

/-- Symmetric block `L D Lᵀ` factorization of `saddleK` (`\eqref{eqn:ldlt_k}`). -/
theorem saddleK_eq_ldlt {A : Matrix ι₁ ι₁ R} (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    {D : Matrix ι₂ ι₂ R} (E : Matrix ι₃ ι₃ R) (hA_sym : A.IsSymm) (hD_sym : D.IsSymm)
    (hA : IsUnit A) (hS₁ : IsUnit (schur1 A B D)) :
    saddleK A B C D E =
      saddleKLower A B C D * saddleKDiag A B C D E * (saddleKLower A B C D)ᵀ := by
  rw [saddleKLower_transpose_eq_saddleKUpper hA_sym hD_sym]
  exact saddleK_eq_ldu B C E hA hS₁

/-- Determinant identity for `saddleK` via block `L D U`. -/
theorem det_saddleK_eq {A : Matrix ι₁ ι₁ R} (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    {D : Matrix ι₂ ι₂ R} (E : Matrix ι₃ ι₃ R) (hA : IsUnit A) (hS₁ : IsUnit (schur1 A B D)) :
    (saddleK A B C D E).det = A.det * (-schur1 A B D).det * (schur2 A B C D E).det := by
  rw [saddleK_eq_ldu B C E hA hS₁, det_mul, det_mul, det_saddleKLower, det_saddleKUpper,
    one_mul, mul_one, saddleKDiag_def, det_fromBlocks3_diagonal]

private lemma mulVec_eq_zero_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} (hM : IsUnit M) {v : ι → R} (hv : M *ᵥ v = 0) : v = 0 := by
  obtain ⟨u, hu⟩ := hM
  have huv : (↑u : Matrix ι ι R) *ᵥ v = 0 := hu.symm ▸ hv
  calc v = (↑u⁻¹ : Matrix ι ι R) *ᵥ ((↑u : Matrix ι ι R) *ᵥ v) := by
          rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    _ = (↑u⁻¹ : Matrix ι ι R) *ᵥ 0 := by rw [huv]
    _ = 0 := mulVec_zero _

/-- Proposition 1(i): if `saddleK` is invertible, then `ker(A) ⊓ ker(B) = ⊥`. -/
theorem prop1_necessary_i {A : Matrix ι₁ ι₁ R} {B : Matrix ι₂ ι₁ R} {C : Matrix ι₃ ι₂ R}
    {D : Matrix ι₂ ι₂ R} {E : Matrix ι₃ ι₃ R} (hK : IsUnit (saddleK A B C D E)) :
    LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  have hmul : saddleK A B C D E *ᵥ vec3 x 0 0 = 0 := by
    simp only [saddleK_mulVec_vec3, hx.1, hx.2, mulVec_zero, sub_zero, add_zero, vec3_zero]
  have hvec := mulVec_eq_zero_of_isUnit hK hmul
  rw [← vec3_zero, vec3_ext_iff] at hvec
  exact hvec.1

/-- Proposition 1(ii): if `saddleK` is invertible, then `ker(Bᵀ) ⊓ ker(D) ⊓ ker(C) = ⊥`. -/
theorem prop1_necessary_ii {A : Matrix ι₁ ι₁ R} {B : Matrix ι₂ ι₁ R} {C : Matrix ι₃ ι₂ R}
    {D : Matrix ι₂ ι₂ R} {E : Matrix ι₃ ι₃ R} (hK : IsUnit (saddleK A B C D E)) :
    LinearMap.ker Bᵀ.mulVecLin ⊓ LinearMap.ker D.mulVecLin ⊓ LinearMap.ker C.mulVecLin = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
  have hmul : saddleK A B C D E *ᵥ vec3 0 y 0 = 0 := by
    simp only [saddleK_mulVec_vec3, mulVec_zero, hy.1.1, hy.1.2, sub_self, hy.2,
      add_zero, vec3_zero]
  have hvec := mulVec_eq_zero_of_isUnit hK hmul
  rw [← vec3_zero, vec3_ext_iff] at hvec
  exact hvec.2.1

/-- Proposition 1(iii): if `saddleK` is invertible, then `ker(Cᵀ) ⊓ ker(E) = ⊥`. -/
theorem prop1_necessary_iii {A : Matrix ι₁ ι₁ R} {B : Matrix ι₂ ι₁ R} {C : Matrix ι₃ ι₂ R}
    {D : Matrix ι₂ ι₂ R} {E : Matrix ι₃ ι₃ R} (hK : IsUnit (saddleK A B C D E)) :
    LinearMap.ker Cᵀ.mulVecLin ⊓ LinearMap.ker E.mulVecLin = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
  have hmul : saddleK A B C D E *ᵥ vec3 0 0 z = 0 := by
    simp only [saddleK_mulVec_vec3, mulVec_zero, add_zero, sub_self, hz.1, hz.2,
      vec3_zero]
  have hvec := mulVec_eq_zero_of_isUnit hK hmul
  rw [← vec3_zero, vec3_ext_iff] at hvec
  exact hvec.2.2

/-- Proposition 1 sufficiency: if `A`, `schur1 A B D`, and `schur2 A B C D E` are invertible,
then `saddleK A B C D E` is invertible. -/
theorem prop1_sufficient {A : Matrix ι₁ ι₁ R} {B : Matrix ι₂ ι₁ R} {C : Matrix ι₃ ι₂ R}
    {D : Matrix ι₂ ι₂ R} {E : Matrix ι₃ ι₃ R} (hA : IsUnit A) (hS₁ : IsUnit (schur1 A B D))
    (hS₂ : IsUnit (schur2 A B C D E)) : IsUnit (saddleK A B C D E) := by
  rw [isUnit_iff_isUnit_det, det_saddleK_eq B C E hA hS₁]
  refine IsUnit.mul (IsUnit.mul (A.isUnit_iff_isUnit_det.mp hA) ?_)
    ((schur2 A B C D E).isUnit_iff_isUnit_det.mp hS₂)
  rw [Matrix.det_neg]
  exact IsUnit.mul (IsUnit.pow _ isUnit_one.neg) ((schur1 A B D).isUnit_iff_isUnit_det.mp hS₁)

/-- When `A` and `schur1 A B D` are invertible, `saddleK` is invertible iff `schur2` is. -/
theorem prop1_iff_isUnit_schur2 {A : Matrix ι₁ ι₁ R} {B : Matrix ι₂ ι₁ R} {C : Matrix ι₃ ι₂ R}
    {D : Matrix ι₂ ι₂ R} {E : Matrix ι₃ ι₃ R} (hA : IsUnit A) (hS₁ : IsUnit (schur1 A B D)) :
    IsUnit (saddleK A B C D E) ↔ IsUnit (schur2 A B C D E) := by
  refine ⟨fun hK ↦ ?_, fun hS₂ ↦ prop1_sufficient hA hS₁ hS₂⟩
  rw [isUnit_iff_isUnit_det] at hK ⊢
  rw [det_saddleK_eq B C E hA hS₁] at hK
  exact (IsUnit.mul_iff.mp hK).2

/-- Combined Proposition 1: necessary kernel conditions and sufficient Schur condition for
invertibility of `saddleK`. -/
theorem prop1_solvability (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) :
    (IsUnit (saddleK A B C D E) →
      LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin = ⊥ ∧
      LinearMap.ker Bᵀ.mulVecLin ⊓ LinearMap.ker D.mulVecLin ⊓ LinearMap.ker C.mulVecLin = ⊥ ∧
      LinearMap.ker Cᵀ.mulVecLin ⊓ LinearMap.ker E.mulVecLin = ⊥) ∧
    (IsUnit A → IsUnit (schur1 A B D) → IsUnit (schur2 A B C D E) →
      IsUnit (saddleK A B C D E)) :=
  ⟨fun hK ↦ ⟨prop1_necessary_i hK, prop1_necessary_ii hK, prop1_necessary_iii hK⟩,
    fun hA hS₁ hS₂ ↦ prop1_sufficient hA hS₁ hS₂⟩

end Prop1Section

end FactorizationAndProp1

/-! ### 2. Inertia of Double Saddle-Point Matrices (Lemma 1) -/

section Lemma1Inertia

section GenericInertia

section PosDefInertia

variable {ι : Type*} [Fintype ι]

/-- Positive definite real matrices have full positive inertia equal to `Fintype.card ι`. -/
theorem posInertia_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    hA.isHermitian.posInertia = Fintype.card ι := by
  classical
  rw [IsHermitian.posInertia_def, Finset.card_eq_iff_eq_univ, Finset.filter_eq_self]
  intro i _
  exact (hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA) i

/-- Positive definite real matrices have zero negative inertia. -/
theorem negInertia_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    hA.isHermitian.negInertia = 0 := by
  have hsum := hA.isHermitian.posInertia_add_negInertia_add_nullity
  rw [posInertia_of_posDef hA] at hsum
  omega

end PosDefInertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Congruence by `P * A * Pᵀ` with invertible `P` preserves positive and negative inertia. -/
theorem posInertia_congr_eq {A B : Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (hB_eq : B = P * A * Pᵀ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hB.posInertia = hA.posInertia := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hconj : (P * A * Pᴴ).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose P hA
  have h1 := hA.posInertia_congr hPdet
  have hEq : B = P * A * Pᴴ := by simpa only [conjTranspose_eq_transpose_of_trivial] using hB_eq
  subst hEq
  exact h1

theorem negInertia_congr_eq {A B : Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (hB_eq : B = P * A * Pᵀ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hB.negInertia = hA.negInertia := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hconj : (P * A * Pᴴ).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose P hA
  have h1 := hA.negInertia_congr hPdet
  have hEq : B = P * A * Pᴴ := by simpa only [conjTranspose_eq_transpose_of_trivial] using hB_eq
  subst hEq
  exact h1

/-- If `A` is Hermitian with `A.nullity = 0`, its negative ascending eigenvalues are precisely the
first `hA.negInertia` indices. -/
theorem eigenvaluesInc_lt_zero_iff_of_nullity_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hnull : A.nullity = 0) (i : Fin (Fintype.card ι)) :
    hA.eigenvaluesInc i < 0 ↔ i.1 < hA.negInertia := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let perm : Fin (Fintype.card ι) ≃ ι := Fin.revPerm.trans e
  have happly : ∀ k : Fin (Fintype.card ι), hA.eigenvaluesInc k = hA.eigenvalues (perm k) := by
    intro k
    rw [IsHermitian.eigenvaluesInc_def, ← hA.eigenvalues_apply_equivOfCardEq k.rev]
    rfl
  have hnegCard :
      (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ hA.eigenvaluesInc k < 0).card =
        hA.negInertia := by
    rw [IsHermitian.negInertia_def]
    refine Finset.card_bij (fun k _ ↦ perm k)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rwa [← happly k])
      (fun _ _ _ _ h ↦ perm.injective h)
      (fun j hj ↦ ⟨perm.symm j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa only [happly, Equiv.apply_symm_apply] using hj,
        Equiv.apply_symm_apply perm j⟩)
  let S := Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ hA.eigenvaluesInc k < 0
  let T := Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < hA.negInertia
  have hle_card : hA.negInertia ≤ Fintype.card ι := by
    have hsum := hA.posInertia_add_negInertia_add_nullity; omega
  have hTcard : T.card = hA.negInertia := by
    rw [show T = Finset.univ.filter (fun k : Fin (Fintype.card ι) ↦ k.1 < hA.negInertia) from rfl]
    have hbij : T.card = (Finset.range hA.negInertia).card := by
      refine Finset.card_bij (fun k _ ↦ k.1)
        (fun k hk ↦ by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hk ⊢; exact hk)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩, by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hm ⊢
          exact hm, rfl⟩)
    rw [hbij, Finset.card_range]
  have hST : S ⊆ T := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    push Not at hge
    have hsub : (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ j ≤ k) ⊆ S := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hA.eigenvaluesInc_mono hj).trans_lt hk
    have hcard_le := Finset.card_le_card hsub
    have hdown : (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ j ≤ k).card = k.1 + 1 := by
      have hbij : (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ j ≤ k).card =
          (Finset.range (k.1 + 1)).card := by
        refine Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
            exact Nat.lt_succ_of_le hj)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
              Fin.le_def] at hm ⊢
            omega, rfl⟩)
      rw [hbij, Finset.card_range]
    rw [hnegCard, hdown] at hcard_le
    omega
  have hSeqT : S = T := Finset.eq_of_subset_of_card_le hST (by rw [hnegCard, hTcard])
  have hi : i ∈ S ↔ i ∈ T := by rw [hSeqT]
  simpa only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] using hi

/-- If `A` is Hermitian with `A.nullity = 0`, its positive ascending eigenvalues are precisely
the indices `hA.negInertia ≤ i.1`. -/
theorem eigenvaluesInc_pos_iff_of_nullity_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hnull : A.nullity = 0) (i : Fin (Fintype.card ι)) :
    0 < hA.eigenvaluesInc i ↔ hA.negInertia ≤ i.1 := by
  have hne : hA.eigenvaluesInc i ≠ 0 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let perm : Fin (Fintype.card ι) ≃ ι := Fin.revPerm.trans e
    have happly : hA.eigenvaluesInc i = hA.eigenvalues (perm i) := by
      rw [IsHermitian.eigenvaluesInc_def, ← hA.eigenvalues_apply_equivOfCardEq i.rev]; rfl
    rw [happly]
    intro h0
    have hcard := hA.card_eigenvalues_eq_zero
    rw [hnull, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    exact hcard (Finset.mem_univ (perm i)) h0
  rw [← not_iff_not, not_lt, not_le]
  constructor
  · intro hle
    exact (eigenvaluesInc_lt_zero_iff_of_nullity_zero hA hnull i).mp (lt_of_le_of_ne hle hne)
  · intro hlt
    exact le_of_lt ((eigenvaluesInc_lt_zero_iff_of_nullity_zero hA hnull i).mpr hlt)

end GenericInertia

section DoubleSaddleInertia

section SaddleInertiaNoDec3

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃]

theorem lem1_nullity_saddleK {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hS₁ : (schur1 A B D).PosDef)
    (hS₂ : (schur2 A B C D E).PosDef) : (saddleK A B C D E).nullity = 0 := by
  classical
  exact (nullity_eq_zero_iff_det_ne_zero _).mpr
    ((isUnit_iff_isUnit_det _).mp (prop1_sufficient hA.isUnit hS₁.isUnit hS₂.isUnit)).ne_zero

/-- Lemma 1 (`\label{lem:inertia1}`), positive inertia: under SPD `A`, `S₁`, `S₂` and symmetric
`D`, `E`, `saddleK A B C D E` has `card ι₁ + card ι₃` positive eigenvalues. -/
theorem lem1_posInertia_saddleK {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.IsSymm) (hE : E.IsSymm)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    (isHermitian_iff_isSymm.mpr
      (isSymm_saddleK (isHermitian_iff_isSymm.mp hA.isHermitian) hD hE B C)).posInertia =
      Fintype.card ι₁ + Fintype.card ι₃ := by
  classical
  have hAs := isHermitian_iff_isSymm.mp hA.isHermitian
  have hK := isHermitian_iff_isSymm.mpr (isSymm_saddleK hAs hD hE B C)
  have hS₁n : (-schur1 A B D).IsHermitian := hS₁.isHermitian.neg
  let Dblk := fromBlocks (fromBlocks A 0 0 (-schur1 A B D)) 0 0 (schur2 A B C D E)
  let hA12 := hA.isHermitian.fromBlocks conjTranspose_zero hS₁n
  have hDblk : Dblk.IsHermitian := hA12.fromBlocks conjTranspose_zero hS₂.isHermitian
  have hfac := saddleK_eq_ldlt B C E hAs hD hA.isUnit hS₁.isUnit
  have hfac' : saddleK A B C D E =
      saddleKLower A B C D * Dblk * (saddleKLower A B C D)ᵀ := by
    rw [hfac, saddleKDiag_def, fromBlocks3_def, fromRows_zero, fromCols_zero]
  rw [posInertia_congr_eq (isUnit_saddleKLower A B C D) hfac' hDblk hK]
  have h1 := IsHermitian.posInertia_fromBlocks_zero hA12 hS₂.isHermitian
  have h2 := IsHermitian.posInertia_fromBlocks_zero hA.isHermitian hS₁n
  change (hA12.fromBlocks conjTranspose_zero hS₂.isHermitian).posInertia =
    Fintype.card ι₁ + Fintype.card ι₃
  rw [h1, h2, IsHermitian.posInertia_neg hS₁.isHermitian, posInertia_of_posDef hA,
    negInertia_of_posDef hS₁, posInertia_of_posDef hS₂, add_zero]

/-- Lemma 1 (`\label{lem:inertia1}`), negative inertia: under SPD `A`, `S₁`, `S₂` and symmetric
`D`, `E`, `saddleK A B C D E` has `card ι₂` negative eigenvalues. -/
theorem lem1_negInertia_saddleK {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.IsSymm) (hE : E.IsSymm)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    (isHermitian_iff_isSymm.mpr
      (isSymm_saddleK (isHermitian_iff_isSymm.mp hA.isHermitian) hD hE B C)).negInertia =
      Fintype.card ι₂ := by
  classical
  have hAs := isHermitian_iff_isSymm.mp hA.isHermitian
  have hK := isHermitian_iff_isSymm.mpr (isSymm_saddleK hAs hD hE B C)
  have hS₁n : (-schur1 A B D).IsHermitian := hS₁.isHermitian.neg
  let Dblk := fromBlocks (fromBlocks A 0 0 (-schur1 A B D)) 0 0 (schur2 A B C D E)
  let hA12 := hA.isHermitian.fromBlocks conjTranspose_zero hS₁n
  have hDblk : Dblk.IsHermitian := hA12.fromBlocks conjTranspose_zero hS₂.isHermitian
  have hfac := saddleK_eq_ldlt B C E hAs hD hA.isUnit hS₁.isUnit
  have hfac' : saddleK A B C D E =
      saddleKLower A B C D * Dblk * (saddleKLower A B C D)ᵀ := by
    rw [hfac, saddleKDiag_def, fromBlocks3_def, fromRows_zero, fromCols_zero]
  rw [negInertia_congr_eq (isUnit_saddleKLower A B C D) hfac' hDblk hK]
  have h1 := IsHermitian.negInertia_fromBlocks_zero hA12 hS₂.isHermitian
  have h2 := IsHermitian.negInertia_fromBlocks_zero hA.isHermitian hS₁n
  change (hA12.fromBlocks conjTranspose_zero hS₂.isHermitian).negInertia = Fintype.card ι₂
  rw [h1, h2, IsHermitian.negInertia_neg hS₁.isHermitian, negInertia_of_posDef hA,
    posInertia_of_posDef hS₁, negInertia_of_posDef hS₂, zero_add, add_zero]

/-- Combined Lemma 1 (`\label{lem:inertia1}`): inertia `(n + p, m, 0)` of `saddleK`. -/
theorem lem1_inertia_saddleK {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.IsSymm) (hE : E.IsSymm)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    let hK := isHermitian_iff_isSymm.mpr
      (isSymm_saddleK (isHermitian_iff_isSymm.mp hA.isHermitian) hD hE B C)
    hK.posInertia = Fintype.card ι₁ + Fintype.card ι₃ ∧
      hK.negInertia = Fintype.card ι₂ ∧
      (saddleK A B C D E).nullity = 0 :=
  ⟨lem1_posInertia_saddleK hA hD hE hS₁ hS₂, lem1_negInertia_saddleK hA hD hE hS₁ hS₂,
    lem1_nullity_saddleK hA hS₁ hS₂⟩

end SaddleInertiaNoDec3

section SaddleInertiaE0

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [Fintype ι₃]

/-- When `C` has full row rank, `saddleKE0` shares the exact inertia `(n + p, m, 0)` of
`saddleK`. -/
theorem lem1_inertia_saddleKE0 {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (hD : D.IsSymm) (hS₁ : (schur1 A B D).PosDef)
    (hC : C.HasFullRowRank) :
    let hKE0 := isHermitian_iff_isSymm.mpr
      (isSymm_saddleK (isHermitian_iff_isSymm.mp hA.isHermitian) hD isSymm_zero B C)
    hKE0.posInertia = Fintype.card ι₁ + Fintype.card ι₃ ∧
      hKE0.negInertia = Fintype.card ι₂ ∧
      (saddleKE0 A B C D).nullity = 0 := by
  classical
  have hS₂0 : (schur2 A B C D 0).PosDef :=
    posDef_schur2_of_hasFullRowRank hS₁ PosSemidef.zero hC
  simpa only [saddleKE0_def] using lem1_inertia_saddleK hA hD isSymm_zero hS₁ hS₂0

end SaddleInertiaE0

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]

/-- Under SPD `A`, `S₁`, `S₂`, `saddleK A B C D E` is invertible and has zero nullity. -/
theorem lem1_isUnit_saddleK {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hS₁ : (schur1 A B D).PosDef)
    (hS₂ : (schur2 A B C D E).PosDef) : IsUnit (saddleK A B C D E) :=
  prop1_sufficient hA.isUnit hS₁.isUnit hS₂.isUnit

/-- Under Lemma 1 assumptions, the negative eigenvalues of `saddleK` are precisely indices
`i < card ι₂` and the positive eigenvalues are indices `card ι₂ ≤ i`. -/
theorem lem1_eigenvaluesInc_lt_zero_iff {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hD : D.IsSymm) (hE : E.IsSymm) (hS₁ : (schur1 A B D).PosDef)
    (hS₂ : (schur2 A B C D E).PosDef)
    (i : Fin (Fintype.card ((ι₁ ⊕ ι₂) ⊕ ι₃))) :
    (isHermitian_iff_isSymm.mpr
      (isSymm_saddleK (isHermitian_iff_isSymm.mp hA.isHermitian) hD hE B C)).eigenvaluesInc i < 0 ↔
      i.1 < Fintype.card ι₂ := by
  have hK := isHermitian_iff_isSymm.mpr
    (isSymm_saddleK (isHermitian_iff_isSymm.mp hA.isHermitian) hD hE B C)
  rw [eigenvaluesInc_lt_zero_iff_of_nullity_zero hK (lem1_nullity_saddleK hA hS₁ hS₂),
    lem1_negInertia_saddleK hA hD hE hS₁ hS₂]

theorem lem1_eigenvaluesInc_pos_iff {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hD : D.IsSymm) (hE : E.IsSymm) (hS₁ : (schur1 A B D).PosDef)
    (hS₂ : (schur2 A B C D E).PosDef)
    (i : Fin (Fintype.card ((ι₁ ⊕ ι₂) ⊕ ι₃))) :
    0 < (isHermitian_iff_isSymm.mpr
      (isSymm_saddleK (isHermitian_iff_isSymm.mp hA.isHermitian) hD hE B C)).eigenvaluesInc i ↔
      Fintype.card ι₂ ≤ i.1 := by
  have hK := isHermitian_iff_isSymm.mpr
    (isSymm_saddleK (isHermitian_iff_isSymm.mp hA.isHermitian) hD hE B C)
  rw [eigenvaluesInc_pos_iff_of_nullity_zero hK (lem1_nullity_saddleK hA hS₁ hS₂),
    lem1_negInertia_saddleK hA hD hE hS₁ hS₂]

end DoubleSaddleInertia

end Lemma1Inertia

/-! ### 3. Corollary 1, Cubic Polynomial Factorization, and Root Separation -/

section CubicRoots

/-- Unconditional linear factorization of `cubicPoly a b c d e` over `ℝ` via `tripleMat`. -/
theorem cubicPoly_eq_prod_roots (a b c d e : ℝ) :
    cubicPoly a b c d e =
      (X - C (cubicNegRoot a b c d e)) * (X - C (cubicMidRoot a b c d e)) *
        (X - C (cubicMaxRoot a b c d e)) := by
  have hP := isHermitian_iff_isSymm.mpr (tripleMat_isSymm a b c d e)
  rw [← charpoly_tripleMat, hP.charpoly_eq_prod_ascEigenvaluesFin, Fin.prod_univ_three]
  rw [cubicNegRoot_def, cubicMidRoot_def, cubicMaxRoot_def]
  simp only [IsHermitian.ascEigenvaluesFin_apply, IsHermitian.eigenvaluesInc_def, Fin.isValue]
  have h0 : hP.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (0 : Fin 3).rev) =
      hP.eigenvalues₀ ((0 : Fin (Fintype.card (Fin 3))).rev) :=
    congrArg hP.eigenvalues₀ (Fin.ext (by simp))
  have h1 : hP.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (1 : Fin 3).rev) =
      hP.eigenvalues₀ ((1 : Fin (Fintype.card (Fin 3))).rev) :=
    congrArg hP.eigenvalues₀ (Fin.ext (by simp))
  have h2 : hP.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (2 : Fin 3).rev) =
      hP.eigenvalues₀ ((2 : Fin (Fintype.card (Fin 3))).rev) :=
    congrArg hP.eigenvalues₀ (Fin.ext (by simp))
  rw [h0, h1, h2]

/-- Evaluation factorization of `cubicPoly a b c d e`. -/
theorem cubicPoly_eval_eq_prod (a b c d e x : ℝ) :
    (cubicPoly a b c d e).eval x =
      (x - cubicNegRoot a b c d e) * (x - cubicMidRoot a b c d e) *
        (x - cubicMaxRoot a b c d e) := by
  rw [cubicPoly_eq_prod_roots]
  simp only [eval_mul, eval_sub, eval_X, eval_C]

theorem cubicPoly_eval_cubicNegRoot (a b c d e : ℝ) :
    (cubicPoly a b c d e).eval (cubicNegRoot a b c d e) = 0 := by
  rw [cubicPoly_eval_eq_prod, sub_self, zero_mul, zero_mul]

theorem cubicPoly_eval_cubicMidRoot (a b c d e : ℝ) :
    (cubicPoly a b c d e).eval (cubicMidRoot a b c d e) = 0 := by
  rw [cubicPoly_eval_eq_prod, sub_self, mul_zero, zero_mul]

theorem cubicPoly_eval_cubicMaxRoot (a b c d e : ℝ) :
    (cubicPoly a b c d e).eval (cubicMaxRoot a b c d e) = 0 := by
  rw [cubicPoly_eval_eq_prod, sub_self, mul_zero]

/-- Equivalence between `(Fin 1 ⊕ Fin 1) ⊕ Fin 1` and `Fin 3`. -/
private def equivFin3 : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 ≃ Fin 3 where
  toFun
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr _) => 1
    | Sum.inr _ => 2
  invFun
    | 0 => Sum.inl (Sum.inl 0)
    | 1 => Sum.inl (Sum.inr 0)
    | 2 => Sum.inr 0
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Under `a > 0`, `s₁ = d + b²/a > 0`, and `s₂ = e + c²/s₁ > 0`, `cubicPoly a b c d e` has
one negative real root and two positive real roots (generalizing the `d, e ≥ 0` case). -/
theorem cor1_cubicPoly_roots {a b c d e : ℝ} (ha : 0 < a)
    (hs₁ : 0 < d + b ^ 2 / a) (hs₂ : 0 < e + c ^ 2 / (d + b ^ 2 / a)) :
    cubicNegRoot a b c d e < 0 ∧
      0 < cubicMidRoot a b c d e ∧
      cubicMidRoot a b c d e ≤ cubicMaxRoot a b c d e ∧
      (cubicPoly a b c d e).IsRoot (cubicNegRoot a b c d e) ∧
      (cubicPoly a b c d e).IsRoot (cubicMidRoot a b c d e) ∧
      (cubicPoly a b c d e).IsRoot (cubicMaxRoot a b c d e) := by
  let A1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ a
  let B1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ b
  let C1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
  let D1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ d
  let E1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ e
  have hA1 : A1.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by ext i j; rfl)) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    have hmul : star x ⬝ᵥ (A1 *ᵥ x) = a * (x 0) ^ 2 := by
      simp [A1, dotProduct, mulVec, sq]; ring
    rw [hmul]
    exact mul_pos ha (sq_pos_of_ne_zero hx0)
  have hD1 : D1.IsSymm := by ext i j; rfl
  have hE1 : E1.IsSymm := by ext i j; rfl
  have hS1 : schur1 A1 B1 D1 = Matrix.of fun _ _ ↦ d + b ^ 2 / a := by
    ext i j
    fin_cases i; fin_cases j
    have hAinv : A1⁻¹ = (Matrix.of (fun _ _ ↦ a⁻¹) : Matrix (Fin 1) (Fin 1) ℝ) := by
      apply Matrix.inv_eq_left_inv
      ext i j; fin_cases i; fin_cases j
      let A1inv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ a⁻¹
      change (A1inv * A1) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      rw [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Matrix.one_apply_eq]
      change a⁻¹ * a = 1
      exact inv_mul_cancel₀ ha.ne'
    rw [schur1_def, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
      Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, hAinv]
    change d + b * a⁻¹ * b = d + b ^ 2 / a
    ring
  have hS₁ : (schur1 A1 B1 D1).PosDef := by
    rw [hS1]
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by ext i j; rfl)) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    have hmul : star x ⬝ᵥ ((Matrix.of fun _ _ ↦ d + b ^ 2 / a) *ᵥ x) =
        (d + b ^ 2 / a) * (x 0) ^ 2 := by
      simp [dotProduct, mulVec, sq]; ring
    rw [hmul]
    exact mul_pos hs₁ (sq_pos_of_ne_zero hx0)
  have hS2 : schur2 A1 B1 C1 D1 E1 = Matrix.of fun _ _ ↦ e + c ^ 2 / (d + b ^ 2 / a) := by
    ext i j
    fin_cases i; fin_cases j
    have hSinv : (schur1 A1 B1 D1)⁻¹ =
        (Matrix.of (fun _ _ ↦ (d + b ^ 2 / a)⁻¹) : Matrix (Fin 1) (Fin 1) ℝ) := by
      apply Matrix.inv_eq_left_inv
      rw [hS1]
      ext i j; fin_cases i; fin_cases j
      let S1inv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (d + b ^ 2 / a)⁻¹
      let S1m : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ d + b ^ 2 / a
      change (S1inv * S1m) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      rw [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Matrix.one_apply_eq]
      change (d + b ^ 2 / a)⁻¹ * (d + b ^ 2 / a) = 1
      exact inv_mul_cancel₀ hs₁.ne'
    rw [schur2_def, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
      Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, hSinv]
    change e + c * (d + b ^ 2 / a)⁻¹ * c = e + c ^ 2 / (d + b ^ 2 / a)
    ring
  have hS₂ : (schur2 A1 B1 C1 D1 E1).PosDef := by
    rw [hS2]
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by ext i j; rfl)) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    have hmul : star x ⬝ᵥ ((Matrix.of fun _ _ ↦ e + c ^ 2 / (d + b ^ 2 / a)) *ᵥ x) =
        (e + c ^ 2 / (d + b ^ 2 / a)) * (x 0) ^ 2 := by
      simp [dotProduct, mulVec, sq]; ring
    rw [hmul]
    exact mul_pos hs₂ (sq_pos_of_ne_zero hx0)
  let hK := isHermitian_iff_isSymm.mpr
    (isSymm_saddleK (isHermitian_iff_isSymm.mp hA1.isHermitian) hD1 hE1 B1 C1)
  have hKpos := lem1_posInertia_saddleK hA1 hD1 hE1 hS₁ hS₂
  have hKneg := lem1_negInertia_saddleK hA1 hD1 hE1 hS₁ hS₂
  have hKnull := lem1_nullity_saddleK hA1 hS₁ hS₂
  have hsub : (saddleK A1 B1 C1 D1 E1).submatrix equivFin3.symm equivFin3.symm =
      tripleMat a b c d e := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.submatrix_apply, equivFin3, Equiv.coe_fn_symm_mk,
        saddleK_apply₁₁, saddleK_apply₁₂, saddleK_apply₁₃, saddleK_apply₂₁, saddleK_apply₂₂,
        saddleK_apply₂₃, saddleK_apply₃₁, saddleK_apply₃₂, saddleK_apply₃₃,
        tripleMat_apply, Fin.isValue] <;>
      simp only [A1, B1, C1, D1, E1, Matrix.of_apply] <;> rfl
  have hP := isHermitian_iff_isSymm.mpr (tripleMat_isSymm a b c d e)
  have hP_pos : hP.posInertia = 2 := by
    have hre : (hK.submatrix equivFin3.symm).posInertia = hK.posInertia :=
      IsHermitian.posInertia_submatrix_equiv_self equivFin3 hK
    have hEq : hP.posInertia = (hK.submatrix equivFin3.symm).posInertia :=
      posInertia_congr_eq isUnit_one (by rw [hsub, Matrix.one_mul, transpose_one, Matrix.mul_one])
        (hK.submatrix equivFin3.symm) hP
    rw [hEq, hre, hKpos]; decide
  have hP_neg : hP.negInertia = 1 := by
    have hre : (hK.submatrix equivFin3.symm).negInertia = hK.negInertia :=
      IsHermitian.negInertia_submatrix_equiv_self equivFin3 hK
    have hEq : hP.negInertia = (hK.submatrix equivFin3.symm).negInertia :=
      negInertia_congr_eq isUnit_one (by rw [hsub, Matrix.one_mul, transpose_one, Matrix.mul_one])
        (hK.submatrix equivFin3.symm) hP
    rw [hEq, hre, hKneg]; decide
  have hP_null : (tripleMat a b c d e).nullity = 0 := by
    have hsum := hP.posInertia_add_negInertia_add_nullity
    rw [hP_pos, hP_neg, Fintype.card_fin] at hsum
    omega
  have h0 : cubicNegRoot a b c d e < 0 := by
    rw [cubicNegRoot_def]
    exact (eigenvaluesInc_lt_zero_iff_of_nullity_zero hP hP_null 0).mpr (by rw [hP_neg]; decide)
  have h1 : 0 < cubicMidRoot a b c d e := by
    rw [cubicMidRoot_def]
    exact (eigenvaluesInc_pos_iff_of_nullity_zero hP hP_null 1).mpr (by rw [hP_neg]; decide)
  exact ⟨h0, h1, cubicMidRoot_le_cubicMaxRoot a b c d e,
    cubicPoly_eval_cubicNegRoot a b c d e,
    cubicPoly_eval_cubicMidRoot a b c d e,
    cubicPoly_eval_cubicMaxRoot a b c d e⟩

/-- Degenerate `c = 0, e = 0` case: when `0 < a` and `0 ≤ d`, the middle root
`cubicMidRoot a b 0 d 0` equals `0`. -/
theorem cubicMidRoot_eq_zero_of_c_zero {a b d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    cubicMidRoot a b 0 d 0 = 0 := by
  set r₀ := cubicNegRoot a b 0 d 0
  set r₁ := cubicMidRoot a b 0 d 0
  set r₂ := cubicMaxRoot a b 0 d 0
  have h01 : r₀ ≤ r₁ := cubicNegRoot_le_cubicMidRoot a b 0 d 0
  have h12 : r₁ ≤ r₂ := cubicMidRoot_le_cubicMaxRoot a b 0 d 0
  have hpoly : cubicPoly a b 0 d 0 = (X - C r₀) * (X - C r₁) * (X - C r₂) :=
    cubicPoly_eq_prod_roots a b 0 d 0
  have hc0 : (cubicPoly a b 0 d 0).eval 0 = 0 := by simp [cubicPoly_eval]
  have hprod0 : r₀ * r₁ * r₂ = 0 := by
    have he0 := congrArg (eval 0) hpoly
    simp only [hc0, eval_mul, eval_sub, eval_X, eval_C, zero_sub] at he0
    linarith
  have hp : (X - C r₀) * (X - C r₁) * (X - C r₂) =
      X ^ 3 - C (r₀ + r₁ + r₂) * X ^ 2 + C (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) * X -
        C (r₀ * r₁ * r₂) := by
    apply Polynomial.funext
    intro x
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring
  have hsum : r₀ + r₁ + r₂ = a - d := by
    have he2 := congrArg (·.coeff 2) hpoly
    rw [cubicPoly_def, hp] at he2
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at he2
    norm_num at he2
    linarith
  have hpair : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a * d + b ^ 2) := by
    have he1 := congrArg (·.coeff 1) hpoly
    rw [cubicPoly_def, hp] at he1
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at he1
    norm_num at he1
    linarith
  by_cases hbd : b = 0 ∧ d = 0
  · obtain ⟨rfl, rfl⟩ := hbd
    have heval : ∀ x : ℝ, (x - r₀) * (x - r₁) * (x - r₂) = x ^ 2 * (x - a) := by
      intro x
      have h1 := congrArg (eval x) hpoly
      simp only [cubicPoly_eval, eval_mul, eval_sub, eval_X, eval_C] at h1
      linarith
    have hroot : ∀ r ∈ ({r₀, r₁, r₂} : Set ℝ), r = 0 ∨ r = a := by
      intro r hr
      have h := heval r
      rcases hr with rfl | rfl | rfl <;>
        · simp only [sub_self, zero_mul, mul_zero] at h
          rcases mul_eq_zero.mp h.symm with hsq | ha'
          · exact Or.inl (eq_zero_of_pow_eq_zero hsq)
          · exact Or.inr (sub_eq_zero.mp ha')
    rcases hroot r₀ (by simp) with h₀ | h₀ <;>
      rcases hroot r₁ (by simp) with h₁ | h₁ <;>
      rcases hroot r₂ (by simp) with h₂ | h₂ <;>
      linarith
  · have hneg : a * d + b ^ 2 > 0 := by
      rcases not_and_or.mp hbd with hb | hd0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hd) (sq_pos_of_ne_zero hb)
      · have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
        exact add_pos_of_pos_of_nonneg (mul_pos ha hdp) (sq_nonneg b)
    rcases mul_eq_zero.mp hprod0 with hr01 | hr2
    · rcases mul_eq_zero.mp hr01 with hr0 | hr1
      · exfalso
        have h10 : 0 ≤ r₁ := hr0 ▸ h01
        have h20 : 0 ≤ r₂ := h10.trans h12
        rw [hr0, zero_mul, zero_mul, zero_add, zero_add] at hpair
        nlinarith [mul_nonneg h10 h20]
      · exact hr1
    · exfalso
      have h10 : r₁ ≤ 0 := h12.trans_eq hr2
      have h00 : r₀ ≤ 0 := h01.trans h10
      rw [hr2, mul_zero, mul_zero, add_zero, add_zero] at hpair
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h00 h10]

/-- Sign lemma for positive `x`: if `cubicNegRoot ≤ 0`, `x > 0`, and `(cubicPoly ...).eval x ≤ 0`,
then `x ∈ Set.Icc (cubicMidRoot ...) (cubicMaxRoot ...)`. -/
theorem cubicPoly_pos_roots_mem_of_nonpos {a b c d e x : ℝ}
    (hr0 : cubicNegRoot a b c d e ≤ 0) (hx : 0 < x)
    (heval : (cubicPoly a b c d e).eval x ≤ 0) :
    cubicMidRoot a b c d e ≤ x ∧ x ≤ cubicMaxRoot a b c d e := by
  rw [cubicPoly_eval_eq_prod] at heval
  have hx0 : 0 < x - cubicNegRoot a b c d e := by linarith
  have hprod : (x - cubicMidRoot a b c d e) * (x - cubicMaxRoot a b c d e) ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have := mul_pos hx0 hgt
    linarith
  have h12 := cubicMidRoot_le_cubicMaxRoot a b c d e
  rcases mul_nonpos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- Sign lemma for negative `x`: if `0 ≤ cubicMidRoot`, `x < 0`, and `0 ≤ (cubicPoly ...).eval x`,
then `cubicNegRoot ... ≤ x`. -/
theorem cubicPoly_neg_root_le_of_nonneg {a b c d e x : ℝ}
    (hr1 : 0 ≤ cubicMidRoot a b c d e) (hx : x < 0)
    (heval : 0 ≤ (cubicPoly a b c d e).eval x) :
    cubicNegRoot a b c d e ≤ x := by
  rw [cubicPoly_eval_eq_prod] at heval
  have hr2 : 0 ≤ cubicMaxRoot a b c d e := hr1.trans (cubicMidRoot_le_cubicMaxRoot a b c d e)
  have h1 : x - cubicMidRoot a b c d e < 0 := by linarith
  have h2 : x - cubicMaxRoot a b c d e < 0 := by linarith
  have hprod : 0 < (x - cubicMidRoot a b c d e) * (x - cubicMaxRoot a b c d e) :=
    mul_pos_of_neg_of_neg h1 h2
  nlinarith

/-- Corollary 1 specialized to `modelCubicPoly = λ³ - λ² - 2λ + 1`: `zetaMinus < 0 < zetaPlusMin ≤
zetaPlusMax`, with tight numerical bounds separating them from `(1 ± √5) / 2` and `1`. -/
theorem cor1_modelCubicPoly :
    zetaMinus < 0 ∧ 0 < zetaPlusMin ∧ zetaPlusMin < zetaPlusMax ∧
      zetaMinus ∈ Set.Ioo (-1.25 : ℝ) (-1.24) ∧
      zetaPlusMin ∈ Set.Ioo (0.44 : ℝ) 0.45 ∧
      zetaPlusMax ∈ Set.Ioo (1.80 : ℝ) 1.81 ∧
      -(1 + Real.sqrt 5) / 2 < zetaMinus ∧
      zetaMinus < (1 - Real.sqrt 5) / 2 ∧
      zetaPlusMin < 1 ∧
      (1 + Real.sqrt 5) / 2 < zetaPlusMax := by
  have hc := cor1_cubicPoly_roots (a := 1) (b := 1) (c := 1) (d := 0) (e := 0)
    zero_lt_one (by norm_num) (by norm_num)
  obtain ⟨hneg, hmid, hle, -, -, -⟩ := hc
  rw [← zetaMinus_def] at hneg
  rw [← zetaPlusMin_def] at hmid hle
  rw [← zetaPlusMax_def] at hle
  have hm : ∀ x : ℝ, modelCubicPoly.eval x =
      (x - zetaMinus) * (x - zetaPlusMin) * (x - zetaPlusMax) := by
    intro x
    rw [modelCubicPoly_def, zetaMinus_def, zetaPlusMin_def, zetaPlusMax_def]
    exact cubicPoly_eval_eq_prod 1 1 1 0 0 x
  have hm1_neg : modelCubicPoly.eval 1 < 0 := by simp [modelCubicPoly_eval]
  rw [hm 1] at hm1_neg
  have h1z : 0 < 1 - zetaMinus := by linarith
  have h23 : (1 - zetaPlusMin) * (1 - zetaPlusMax) < 0 := by
    by_contra hge
    push Not at hge
    nlinarith [mul_nonneg h1z.le hge]
  have hstrict : zetaPlusMin < zetaPlusMax := by
    by_contra hge
    have heq : zetaPlusMin = zetaPlusMax := le_antisymm hle (not_lt.mp hge)
    rw [heq, ← sq] at h23
    linarith [sq_nonneg (1 - zetaPlusMax)]
  have hzp1 : zetaPlusMin < 1 := by
    by_contra hge; push Not at hge
    have a1 : 1 - zetaPlusMin ≤ 0 := by linarith
    have a2 : 1 - zetaPlusMax ≤ 0 := by linarith
    linarith [mul_nonneg_of_nonpos_of_nonpos a1 a2]
  have h1zx : 1 < zetaPlusMax := by
    by_contra hge; push Not at hge
    have a1 : 0 ≤ 1 - zetaPlusMin := by linarith
    have a2 : 0 ≤ 1 - zetaPlusMax := by linarith
    linarith [mul_nonneg a1 a2]
  have hn_low : -1.25 < zetaMinus := by
    by_contra hle'; push Not at hle'
    have hev : modelCubicPoly.eval (-1.25) < 0 := by simp [modelCubicPoly_eval]; norm_num
    rw [hm (-1.25)] at hev
    have h1 : 0 ≤ -1.25 - zetaMinus := by linarith
    have h2 : -1.25 - zetaPlusMin < 0 := by linarith
    have h3 : -1.25 - zetaPlusMax < 0 := by linarith
    linarith [mul_nonneg h1 (mul_pos_of_neg_of_neg h2 h3).le]
  have hn_hi : zetaMinus < -1.24 := by
    by_contra hle'; push Not at hle'
    have hev : 0 < modelCubicPoly.eval (-1.24) := by simp [modelCubicPoly_eval]; norm_num
    rw [hm (-1.24)] at hev
    have h1 : -1.24 - zetaMinus ≤ 0 := by linarith
    have h2 : -1.24 - zetaPlusMin < 0 := by linarith
    have h3 : -1.24 - zetaPlusMax < 0 := by linarith
    linarith [mul_nonpos_of_nonpos_of_nonneg h1 (mul_pos_of_neg_of_neg h2 h3).le]
  have hm_low : 0.44 < zetaPlusMin := by
    by_contra hle'; push Not at hle'
    have hev : 0 < modelCubicPoly.eval 0.44 := by simp [modelCubicPoly_eval]; norm_num
    rw [hm 0.44] at hev
    have h1 : 0 < 0.44 - zetaMinus := by linarith
    have h2 : 0 ≤ 0.44 - zetaPlusMin := by linarith
    have h3 : 0.44 - zetaPlusMax < 0 := by linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1.le h2) h3.le]
  have hm_hi : zetaPlusMin < 0.45 := by
    by_contra hle'; push Not at hle'
    have hev : modelCubicPoly.eval 0.45 < 0 := by simp [modelCubicPoly_eval]; norm_num
    rw [hm 0.45] at hev
    have h1 : 0 < 0.45 - zetaMinus := by linarith
    have h2 : 0.45 - zetaPlusMin ≤ 0 := by linarith
    have h3 : 0.45 - zetaPlusMax < 0 := by linarith
    linarith [mul_nonneg h1.le (mul_nonneg_of_nonpos_of_nonpos h2 h3.le)]
  have hx_low : 1.80 < zetaPlusMax := by
    by_contra hle'; push Not at hle'
    have hev : modelCubicPoly.eval 1.80 < 0 := by simp [modelCubicPoly_eval]; norm_num
    rw [hm 1.80] at hev
    have h1 : 0 < 1.80 - zetaMinus := by linarith
    have h2 : 0 < 1.80 - zetaPlusMin := by linarith
    have h3 : 0 ≤ 1.80 - zetaPlusMax := by linarith
    linarith [mul_nonneg (mul_pos h1 h2).le h3]
  have hx_hi : zetaPlusMax < 1.81 := by
    by_contra hle'; push Not at hle'
    have hev : 0 < modelCubicPoly.eval 1.81 := by simp [modelCubicPoly_eval]; norm_num
    rw [hm 1.81] at hev
    have h1 : 0 < 1.81 - zetaMinus := by linarith
    have h2 : 0 < 1.81 - zetaPlusMin := by linarith
    have h3 : 1.81 - zetaPlusMax ≤ 0 := by linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos h1 h2).le h3]
  have hsqrt5_low : (2.23 : ℝ) < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt5_hi : Real.sqrt 5 < 2.24 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨hneg, hmid, hstrict, ⟨hn_low, hn_hi⟩, ⟨hm_low, hm_hi⟩, ⟨hx_low, hx_hi⟩,
    by linarith, by linarith, hzp1, by linarith⟩

/-- Any root of `precCubicPoly δ` for `δ ∈ (0, 1]` lies in the union of the three intervals
`[ζ⁻, (1 - √5)/2) ∪ [ζ⁺_min, 1) ∪ ((1 + √5)/2, ζ⁺_max]`. -/
theorem precCubicPoly_root_mem_intervals {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : (precCubicPoly δ).eval x = 0) :
    (zetaMinus ≤ x ∧ x < (1 - Real.sqrt 5) / 2) ∨
      (zetaPlusMin ≤ x ∧ x < 1) ∨
      ((1 + Real.sqrt 5) / 2 < x ∧ x ≤ zetaPlusMax) := by
  have hconv : (precCubicPoly δ).eval x =
      (1 - δ) * ((x - 1) * (x ^ 2 - x - 1)) + δ * modelCubicPoly.eval x := by
    rw [precCubicPoly_eval, modelCubicPoly_eval]; ring
  have hzero : (1 - δ) * ((x - 1) * (x ^ 2 - x - 1)) + δ * modelCubicPoly.eval x = 0 := by
    linarith
  have hm : modelCubicPoly.eval x =
      (x - zetaMinus) * (x - zetaPlusMin) * (x - zetaPlusMax) := by
    rw [modelCubicPoly_def, zetaMinus_def, zetaPlusMin_def, zetaPlusMax_def]
    exact cubicPoly_eval_eq_prod 1 1 1 0 0 x
  have hgold : x ^ 2 - x - 1 = (x - (1 - Real.sqrt 5) / 2) * (x - (1 + Real.sqrt 5) / 2) := by
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hs]; ring
  obtain ⟨_, _, _, _, _, _, _, _, hm1, _⟩ := cor1_modelCubicPoly
  have hg_ord1 : (1 - Real.sqrt 5) / 2 < 1 := by
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hg_ord2 : 1 < (1 + Real.sqrt 5) / 2 := by
    have : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hI1, hI2, hI3⟩
  by_cases hx1 : x < zetaMinus
  · have hmodel : modelCubicPoly.eval x < 0 := by
      rw [hm]
      have a1 : x - zetaMinus < 0 := by linarith
      have a2 : x - zetaPlusMin < 0 := by linarith [cor1_modelCubicPoly.2.1]
      have a3 : x - zetaPlusMax < 0 := by linarith [cor1_modelCubicPoly.2.2.1]
      exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg a1 a2) a3
    have hgold_neg : (x - 1) * (x ^ 2 - x - 1) < 0 := by
      rw [hgold]
      have a1 : x - 1 < 0 := by linarith [cor1_modelCubicPoly.1]
      have a2 : x - (1 - Real.sqrt 5) / 2 < 0 := by linarith [cor1_modelCubicPoly.2.2.2.2.2.2.2.1]
      have a3 : x - (1 + Real.sqrt 5) / 2 < 0 := by linarith
      exact mul_neg_of_neg_of_pos a1 (mul_pos_of_neg_of_neg a2 a3)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h1δ hgold_neg.le]
  · have hzx : zetaMinus ≤ x := not_lt.mp hx1
    have hgold_ge : (1 - Real.sqrt 5) / 2 ≤ x := hI1 hzx
    by_cases hx2 : x < zetaPlusMin
    · have hmodel : 0 < modelCubicPoly.eval x := by
        rw [hm]
        have a1 : 0 < x - zetaMinus := by linarith [cor1_modelCubicPoly.2.2.2.2.2.2.2.1]
        have a2 : x - zetaPlusMin < 0 := by linarith
        have a3 : x - zetaPlusMax < 0 := by linarith [cor1_modelCubicPoly.2.2.1]
        exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg a1 a2) a3
      have hgold_nonneg : 0 ≤ (x - 1) * (x ^ 2 - x - 1) := by
        rw [hgold]
        have a1 : x - 1 ≤ 0 := by linarith
        have a2 : 0 ≤ x - (1 - Real.sqrt 5) / 2 := by linarith
        have a3 : x - (1 + Real.sqrt 5) / 2 ≤ 0 := by linarith
        exact mul_nonneg_of_nonpos_of_nonpos a1 (mul_nonpos_of_nonneg_of_nonpos a2 a3)
      nlinarith [mul_nonneg h1δ hgold_nonneg]
    · have hmx : zetaPlusMin ≤ x := not_lt.mp hx2
      have h1x : 1 ≤ x := hI2 hmx
      by_cases hx3 : x ≤ (1 + Real.sqrt 5) / 2
      · have hmodel : modelCubicPoly.eval x < 0 := by
          rw [hm]
          have a1 : 0 < x - zetaMinus := by linarith [cor1_modelCubicPoly.1]
          have a2 : 0 < x - zetaPlusMin := by linarith
          have a3 : x - zetaPlusMax < 0 := by linarith [cor1_modelCubicPoly.2.2.2.2.2.2.2.2.2]
          exact mul_neg_of_pos_of_neg (mul_pos a1 a2) a3
        have hgold_nonpos : (x - 1) * (x ^ 2 - x - 1) ≤ 0 := by
          rw [hgold]
          have a1 : 0 ≤ x - 1 := by linarith
          have a2 : 0 ≤ x - (1 - Real.sqrt 5) / 2 := by linarith
          have a3 : x - (1 + Real.sqrt 5) / 2 ≤ 0 := by linarith
          exact mul_nonpos_of_nonneg_of_nonpos a1 (mul_nonpos_of_nonneg_of_nonpos a2 a3)
        nlinarith [mul_nonpos_of_nonneg_of_nonpos h1δ hgold_nonpos]
      · have hgx : (1 + Real.sqrt 5) / 2 < x := not_le.mp hx3
        have hZx : zetaPlusMax < x := hI3 hgx
        have hmodel : 0 < modelCubicPoly.eval x := by
          rw [hm]
          have a1 : 0 < x - zetaMinus := by
            linarith [cor1_modelCubicPoly.1, cor1_modelCubicPoly.2.1,
              cor1_modelCubicPoly.2.2.1]
          have a2 : 0 < x - zetaPlusMin := by linarith [cor1_modelCubicPoly.2.2.1]
          have a3 : 0 < x - zetaPlusMax := by linarith
          exact mul_pos (mul_pos a1 a2) a3
        have hgold_pos : 0 ≤ (x - 1) * (x ^ 2 - x - 1) := by
          rw [hgold]
          have a1 : 0 ≤ x - 1 := by linarith
          have a2 : 0 ≤ x - (1 - Real.sqrt 5) / 2 := by linarith
          have a3 : 0 ≤ x - (1 + Real.sqrt 5) / 2 := by linarith
          exact mul_nonneg a1 (mul_nonneg a2 a3)
        nlinarith [mul_nonneg h1δ hgold_pos]

/-- For `δ ∈ (0, 1]`, `precCubicPoly δ` has three distinct real roots, one in each of the three
intervals `[ζ⁻, (1 - √5)/2)`, `[ζ⁺_min, 1)`, and `((1 + √5)/2, ζ⁺_max]`. -/
theorem precCubicPoly_exists_three_roots {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ r₁ r₂ r₃ : ℝ,
      (zetaMinus ≤ r₁ ∧ r₁ < (1 - Real.sqrt 5) / 2) ∧
      (zetaPlusMin ≤ r₂ ∧ r₂ < 1) ∧
      ((1 + Real.sqrt 5) / 2 < r₃ ∧ r₃ ≤ zetaPlusMax) ∧
      precCubicPoly δ = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  have hconv : ∀ x : ℝ, (precCubicPoly δ).eval x =
      (1 - δ) * ((x - 1) * (x ^ 2 - x - 1)) + δ * modelCubicPoly.eval x := fun x ↦ by
    rw [precCubicPoly_eval, modelCubicPoly_eval]; ring
  have hm : ∀ x : ℝ, modelCubicPoly.eval x =
      (x - zetaMinus) * (x - zetaPlusMin) * (x - zetaPlusMax) := fun x ↦ by
    rw [modelCubicPoly_def, zetaMinus_def, zetaPlusMin_def, zetaPlusMax_def]
    exact cubicPoly_eval_eq_prod 1 1 1 0 0 x
  have hgold : ∀ x : ℝ,
      x ^ 2 - x - 1 = (x - (1 - Real.sqrt 5) / 2) * (x - (1 + Real.sqrt 5) / 2) := fun x ↦ by
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hs]; ring
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hcont : Continuous (fun x : ℝ ↦ (precCubicPoly δ).eval x) :=
    (precCubicPoly δ).continuous
  obtain ⟨_, _, _, _, _, _, _, hgm, hm1, hgp⟩ := cor1_modelCubicPoly
  have hg12 : (1 - Real.sqrt 5) / 2 < 1 := by
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hgm_neg : (1 - Real.sqrt 5) / 2 < 0 := by
    have : 1 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  have h1gp : 1 < (1 + Real.sqrt 5) / 2 := by
    have : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  have hev_zm : (precCubicPoly δ).eval zetaMinus ≤ 0 := by
    rw [hconv, hm, sub_self, zero_mul, zero_mul, mul_zero, add_zero, hgold]
    have a1 : zetaMinus - 1 ≤ 0 := by linarith [cor1_modelCubicPoly.1]
    have a2 : zetaMinus - (1 - Real.sqrt 5) / 2 ≤ 0 := by linarith
    have a3 : zetaMinus - (1 + Real.sqrt 5) / 2 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos h1δ
      (mul_nonpos_of_nonpos_of_nonneg a1 (mul_nonneg_of_nonpos_of_nonpos a2 a3))
  have hev_gm : 0 < (precCubicPoly δ).eval ((1 - Real.sqrt 5) / 2) := by
    rw [hconv, hgold, sub_self, zero_mul, mul_zero, mul_zero, zero_add, hm]
    have a1 : 0 < (1 - Real.sqrt 5) / 2 - zetaMinus := by linarith
    have a2 : (1 - Real.sqrt 5) / 2 - zetaPlusMin < 0 := by linarith [cor1_modelCubicPoly.2.1]
    have a3 : (1 - Real.sqrt 5) / 2 - zetaPlusMax < 0 := by
      linarith [cor1_modelCubicPoly.2.1, cor1_modelCubicPoly.2.2.1]
    exact mul_pos hδ0 (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg a1 a2) a3)
  have hev_zp : 0 ≤ (precCubicPoly δ).eval zetaPlusMin := by
    rw [hconv, hm, sub_self, mul_zero, zero_mul, mul_zero, add_zero, hgold]
    have a1 : zetaPlusMin - 1 ≤ 0 := by linarith
    have a2 : 0 ≤ zetaPlusMin - (1 - Real.sqrt 5) / 2 := by linarith [cor1_modelCubicPoly.2.1]
    have a3 : zetaPlusMin - (1 + Real.sqrt 5) / 2 ≤ 0 := by linarith
    exact mul_nonneg h1δ
      (mul_nonneg_of_nonpos_of_nonpos a1 (mul_nonpos_of_nonneg_of_nonpos a2 a3))
  have hev_1 : (precCubicPoly δ).eval 1 < 0 := by
    rw [hconv, sub_self, zero_mul, mul_zero, zero_add, modelCubicPoly_eval]; linarith
  have hev_gp : (precCubicPoly δ).eval ((1 + Real.sqrt 5) / 2) < 0 := by
    rw [hconv, hgold, sub_self, mul_zero, mul_zero, mul_zero, zero_add, hm]
    have a1 : 0 < (1 + Real.sqrt 5) / 2 - zetaMinus := by linarith [cor1_modelCubicPoly.1]
    have a2 : 0 < (1 + Real.sqrt 5) / 2 - zetaPlusMin := by linarith
    have a3 : (1 + Real.sqrt 5) / 2 - zetaPlusMax < 0 := by linarith
    exact mul_neg_of_pos_of_neg hδ0 (mul_neg_of_pos_of_neg (mul_pos a1 a2) a3)
  have hev_zx : 0 ≤ (precCubicPoly δ).eval zetaPlusMax := by
    rw [hconv, hm, sub_self, mul_zero, mul_zero, add_zero, hgold]
    have a1 : 0 ≤ zetaPlusMax - 1 := by linarith
    have a2 : 0 ≤ zetaPlusMax - (1 - Real.sqrt 5) / 2 := by linarith
    have a3 : 0 ≤ zetaPlusMax - (1 + Real.sqrt 5) / 2 := by linarith
    exact mul_nonneg h1δ (mul_nonneg a1 (mul_nonneg a2 a3))
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hgm.le hcont.continuousOn
    ⟨hev_zm, hev_gm.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc' hm1.le hcont.continuousOn
    ⟨hev_1.le, hev_zp⟩
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ := intermediate_value_Icc hgp.le hcont.continuousOn
    ⟨hev_gp.le, hev_zx⟩
  have hr₁_lt : r₁ < (1 - Real.sqrt 5) / 2 :=
    lt_of_le_of_ne hr₁_mem.2 fun h ↦ by rw [h] at hr₁_eq; linarith
  have hr₂_lt : r₂ < 1 :=
    lt_of_le_of_ne hr₂_mem.2 fun h ↦ by rw [h] at hr₂_eq; linarith
  have hr₃_gt : (1 + Real.sqrt 5) / 2 < r₃ :=
    lt_of_le_of_ne hr₃_mem.1 fun h ↦ by rw [← h] at hr₃_eq; linarith
  have hr12 : r₁ ≠ r₂ := by linarith [cor1_modelCubicPoly.2.1, hr₂_mem.1, hgm_neg]
  have hr13 : r₁ ≠ r₃ := by linarith
  have hr23 : r₂ ≠ r₃ := by linarith
  have hdvd1 : X - C r₁ ∣ precCubicPoly δ := Polynomial.dvd_iff_isRoot.mpr hr₁_eq
  obtain ⟨q₁, hq₁⟩ := hdvd1
  have hr₂_q1 : q₁.IsRoot r₂ := by
    have h2 : (precCubicPoly δ).eval r₂ = 0 := hr₂_eq
    rw [hq₁, eval_mul, eval_sub, eval_X, eval_C] at h2
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hr12.symm)
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂_q1
  have hr₃_q2 : q₂.IsRoot r₃ := by
    have h3 : (precCubicPoly δ).eval r₃ = 0 := hr₃_eq
    rw [hq₁, hq₂] at h3
    simp only [eval_mul, eval_sub, eval_X, eval_C] at h3
    rcases mul_eq_zero.mp h3 with h1' | h23'
    · exact absurd (sub_eq_zero.mp h1').symm hr13
    · rcases mul_eq_zero.mp h23' with h2' | hq2
      · exact absurd (sub_eq_zero.mp h2').symm hr23
      · exact hq2
  obtain ⟨q₃, hq₃⟩ := Polynomial.dvd_iff_isRoot.mpr hr₃_q2
  have hfac : precCubicPoly δ = (X - C r₁) * (X - C r₂) * (X - C r₃) * q₃ := by
    rw [hq₁, hq₂, hq₃]; ring
  have hdeg_p : (precCubicPoly δ).natDegree = 3 := by
    rw [precCubicPoly_def]
    compute_degree!
  have hmon_p : (precCubicPoly δ).Monic := by
    rw [precCubicPoly_def]
    monicity!
  have hmon_prod : ((X - C r₁) * (X - C r₂) * (X - C r₃)).Monic :=
    ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).mul (monic_X_sub_C r₃)
  have hdeg_prod : ((X - C r₁) * (X - C r₂) * (X - C r₃)).natDegree = 3 := by
    rw [Polynomial.natDegree_mul ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).ne_zero
      (monic_X_sub_C r₃).ne_zero,
      Polynomial.natDegree_mul (monic_X_sub_C r₁).ne_zero (monic_X_sub_C r₂).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hq3_ne : q₃ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfac; exact hmon_p.ne_zero hfac
  have hdeg_q3 : q₃.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hfac
    rw [hdeg_p, Polynomial.natDegree_mul hmon_prod.ne_zero hq3_ne, hdeg_prod] at hd
    omega
  have hlc : q₃.leadingCoeff = 1 := by
    have hl := congrArg Polynomial.leadingCoeff hfac
    rw [hmon_p.leadingCoeff, Polynomial.leadingCoeff_mul, hmon_prod.leadingCoeff, one_mul] at hl
    exact hl.symm
  have hq3_one : q₃ = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_q3]
    have hcoeff0 : q₃.coeff 0 = 1 := by
      rw [Polynomial.leadingCoeff, hdeg_q3] at hlc
      exact hlc
    rw [hcoeff0, map_one]
  rw [hq3_one, mul_one] at hfac
  exact ⟨r₁, r₂, r₃, ⟨hr₁_mem.1, hr₁_lt⟩, ⟨hr₂_mem.1, hr₂_lt⟩, ⟨hr₃_gt, hr₃_mem.2⟩, hfac⟩

end CubicRoots

end Papers.arxiv_2110_13328
