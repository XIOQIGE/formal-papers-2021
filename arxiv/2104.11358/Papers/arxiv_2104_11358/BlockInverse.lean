module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Motta, "Joint Mean-Vector and
   Var-Matrix estimation for Locally Stationary VAR(1) processes", arXiv:2104.11358 (v1),
   https://arxiv.org/abs/2104.11358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Partitioned Block-Matrix Inversion Formulas

This module formalizes the two `2 × 2` partitioned matrix inversion identities stated in
Appendices A and B of Motta (`arXiv:2104.11358v1`), building on
`Mathlib.LinearAlgebra.Matrix.SchurComplement`.

## Main declarations

* `Papers.arxiv_2104_11358.isUnit_det_fromBlocks_of_isUnit₁₁` and
  `Papers.arxiv_2104_11358.partinv_fromBlocks_eq`: nonsingularity and explicit block inverse of
  `Matrix.fromBlocks A B C D` via the top-left pivot `A` and Schur complement `D - C * A⁻¹ * B`.
* `Papers.arxiv_2104_11358.isUnit_det_fromBlocks_of_isUnit₂₂` and
  `Papers.arxiv_2104_11358.partinv2_fromBlocks_eq`: nonsingularity and explicit block inverse of
  `Matrix.fromBlocks A B C D` via the bottom-right pivot `D` and Schur complement
  `A - B * D⁻¹ * C`.
* `Papers.arxiv_2104_11358.mul_partinv_fromBlocks_unit_eq`: closed-form product
  `fromBlocks M₁ M₂ 0 0 * (fromBlocks A B C D)⁻¹` for a `1 × 1` (`Unit`) top-left scalar pivot.
* `Papers.arxiv_2104_11358.mul_partinv2_fromBlocks_left_eq`: closed-form extraction of the left
  `m`-column block of `fromBlocks M₁ M₂ 0 0 * (fromBlocks A B C D)⁻¹` via the bottom-right pivot
  `D`.

## Source correspondence

* Appendix A, Lemma (``):
  `Papers.arxiv_2104_11358.isUnit_det_fromBlocks_of_isUnit₁₁`,
  `Papers.arxiv_2104_11358.partinv_fromBlocks_eq`.
* Appendix B, Lemma (``):
  `Papers.arxiv_2104_11358.isUnit_det_fromBlocks_of_isUnit₂₂`,
  `Papers.arxiv_2104_11358.partinv2_fromBlocks_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_11358

section GeneralBlockInverse

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- If `A` and the Schur complement `D - C * A⁻¹ * B` have unit determinants over a commutative
ring, then the `2 × 2` block matrix `Matrix.fromBlocks A B C D` has unit determinant. -/
theorem isUnit_det_fromBlocks_of_isUnit₁₁ (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hA : IsUnit A.det) (hS : IsUnit (D - C * A⁻¹ * B).det) :
    IsUnit (Matrix.fromBlocks A B C D).det := by
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  have hSu : IsUnit (D - C * A⁻¹ * B) := (Matrix.isUnit_iff_isUnit_det _).mpr hS
  rcases hAu.nonempty_invertible with ⟨iA⟩
  rw [← Matrix.invOf_eq_nonsing_inv] at hSu
  rcases hSu.nonempty_invertible with ⟨iS⟩
  let := Matrix.fromBlocks₁₁Invertible A B C D
  exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_invertible (Matrix.fromBlocks A B C D))

/-- Closed-form inverse of a `2 × 2` partitioned matrix `Matrix.fromBlocks A B C D` when the
top-left block `A` and the Schur complement `D - C * A⁻¹ * B` are nonsingular. -/
theorem partinv_fromBlocks_eq (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hA : IsUnit A.det) (hS : IsUnit (D - C * A⁻¹ * B).det) :
    (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks
        (A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹)
        (-(A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹))
        (-((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹))
        (D - C * A⁻¹ * B)⁻¹ := by
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  have hSu : IsUnit (D - C * A⁻¹ * B) := (Matrix.isUnit_iff_isUnit_det _).mpr hS
  rcases hAu.nonempty_invertible with ⟨iA⟩
  rw [← Matrix.invOf_eq_nonsing_inv] at hSu
  rcases hSu.nonempty_invertible with ⟨iS⟩
  let := Matrix.fromBlocks₁₁Invertible A B C D
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
  simp only [Matrix.invOf_eq_nonsing_inv]

/-- If `D` and the Schur complement `A - B * D⁻¹ * C` have unit determinants over a commutative
ring, then the `2 × 2` block matrix `Matrix.fromBlocks A B C D` has unit determinant. -/
theorem isUnit_det_fromBlocks_of_isUnit₂₂ (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hD : IsUnit D.det) (hS : IsUnit (A - B * D⁻¹ * C).det) :
    IsUnit (Matrix.fromBlocks A B C D).det := by
  have hDu : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr hD
  have hSu : IsUnit (A - B * D⁻¹ * C) := (Matrix.isUnit_iff_isUnit_det _).mpr hS
  rcases hDu.nonempty_invertible with ⟨iD⟩
  rw [← Matrix.invOf_eq_nonsing_inv] at hSu
  rcases hSu.nonempty_invertible with ⟨iS⟩
  let := Matrix.fromBlocks₂₂Invertible A B C D
  exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_invertible (Matrix.fromBlocks A B C D))

/-- Closed-form inverse of a `2 × 2` partitioned matrix `Matrix.fromBlocks A B C D` when the
bottom-right block `D` and the Schur complement `A - B * D⁻¹ * C` are nonsingular. -/
theorem partinv2_fromBlocks_eq (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hD : IsUnit D.det) (hS : IsUnit (A - B * D⁻¹ * C).det) :
    (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks
        (A - B * D⁻¹ * C)⁻¹
        (-((A - B * D⁻¹ * C)⁻¹ * B * D⁻¹))
        (-(D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹))
        (D⁻¹ + D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ * B * D⁻¹) := by
  have hDu : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr hD
  have hSu : IsUnit (A - B * D⁻¹ * C) := (Matrix.isUnit_iff_isUnit_det _).mpr hS
  rcases hDu.nonempty_invertible with ⟨iD⟩
  rw [← Matrix.invOf_eq_nonsing_inv] at hSu
  rcases hSu.nonempty_invertible with ⟨iS⟩
  let := Matrix.fromBlocks₂₂Invertible A B C D
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq]
  simp only [Matrix.invOf_eq_nonsing_inv]

/-- Left-block extraction when multiplying `[M₁ | M₂]` by `(Matrix.fromBlocks A B C D)⁻¹`
using the bottom-right pivot `D` and Schur complement `S := A - B * D⁻¹ * C`. -/
theorem mul_partinv2_fromBlocks_toBlocks₁₁ {p : Type*}
    (M₁ : Matrix p m R) (M₂ : Matrix p n R)
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (hD : IsUnit D.det) (hS : IsUnit (A - B * D⁻¹ * C).det) :
    ((Matrix.fromBlocks M₁ M₂ (0 : Matrix Empty m R) (0 : Matrix Empty n R)) *
      (Matrix.fromBlocks A B C D)⁻¹).toBlocks₁₁ =
      (M₁ - M₂ * D⁻¹ * C) * (A - B * D⁻¹ * C)⁻¹ := by
  rw [partinv2_fromBlocks_eq A B C D hD hS, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc,
    ← sub_eq_add_neg, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]

end GeneralBlockInverse

section ScalarPivotBlockInverse

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Closed-form inverse of a `(Unit ⊕ n) × (Unit ⊕ n)` partitioned matrix when the `1 × 1`
top-left block `A : Matrix Unit Unit R` and Schur complement `S := D - C * A⁻¹ * B` are
nonsingular. -/
theorem partinv_fromBlocks_unit_eq (A : Matrix Unit Unit R) (B : Matrix Unit n R)
    (C : Matrix n Unit R) (D : Matrix n n R)
    (hA : IsUnit (A () ())) (hS : IsUnit (D - C * A⁻¹ * B).det) :
    (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks
        (A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹)
        (-(A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹))
        (-((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹))
        (D - C * A⁻¹ * B)⁻¹ := by
  refine partinv_fromBlocks_eq A B C D ?_ hS
  simpa only [Matrix.det_unique] using hA

end ScalarPivotBlockInverse

end Papers.arxiv_2104_11358
