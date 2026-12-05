module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "A four-mean
   theorem and its application to pseudospectra", arXiv:2109.14472,
   https://arxiv.org/abs/2109.14472. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Super-Identical Pseudospectra and Sharpness in Dimension Four

This module formalizes the definition of super-identical pseudospectra (Section 1) and the
four-dimensional sharpness results (Section 5) from Thomas Ransford and Nathan Walsh, *"A four-mean
theorem and its application to pseudospectra"* (`arXiv:2109.14472`).

Two $N \times N$ complex matrices $A, B$ have super-identical pseudospectra if
$s_j(A - z I) = s_j(B - z I)$ for all $z \in \mathbb{C}$ and $j \in \{0, \dots, N - 1\}$.
Using the explicit $4 \times 4$ upper-triangular nilpotent matrices `sharpnessMatrixA α β` and
`sharpnessMatrixB α β` (originally due to Fortier Bourque and Ransford), we prove directly via the
characteristic polynomial of $(A - z I)^* (A - z I)$ that they have super-identical
pseudospectra, compute their singular value ratios for $A^2$ and $B^2$, establish sharpness of the
$\sqrt{N - 2}$ bound when $N = 4$, and prove that the similarity condition numbers
$\inf \{\|W\| \|W^{-1}\| : B = W^{-1} A W\}$ can be arbitrarily large.

## Main declarations

- `Papers.arxiv_2109_14472.HasSuperIdenticalPseudospectra`: predicate that two $N \times N$
  complex matrices have matching singular values $s_j(A - zI) = s_j(B - zI)$ for all $z$,
  with `_def`, `_iff`, symmetry/transitivity, `Finsupp` equality, and Gram characteristic
  polynomial characterizations.
- `Papers.arxiv_2109_14472.sharpnessMatrixA`, `Papers.arxiv_2109_14472.sharpnessMatrixB`:
  the explicit $4 \times 4$ family parameterized by $\alpha, \beta \in (0, \pi / 4]$.
- `Papers.arxiv_2109_14472.sharpnessExample4x4`: super-identical pseudospectra and exact
  singular-value ratios $s_0(A^2) / s_0(B^2) = \cos \alpha / \cos \beta$ and
  $s_1(A^2) / s_1(B^2) = \sin \alpha / \sin \beta$.
- `Papers.arxiv_2109_14472.norm_aeval_lt_sqrt_sub_two_mul_sharp_four`: sharpness of the
  $\sqrt{N - 2}$ constant in dimension $N = 4$.
- `Papers.arxiv_2109_14472.quantitativeSimilarity_unbounded`: unboundedness of similarity
  condition numbers $\inf \{\|W\| \|W^{-1}\| : B = W^{-1} A W\}$ among $4 \times 4$ matrices
  with super-identical pseudospectra.

## Source correspondence

Corresponds to `paper_v6.tex`:
- `` (super-identical pseudospectra definition):
  `HasSuperIdenticalPseudospectra`.
- ``: `sharpnessMatrixA`, `sharpnessMatrixB`, `sharpnessExample4x4`.
- `` (sharpness statement for $N = 4$):
  `norm_aeval_lt_sqrt_sub_two_mul_sharp_four`.
- ``: `quantitativeSimilarity_unbounded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_14472

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Super-identical pseudospectra -/

section SuperIdenticalPseudospectra

/-- Two complex $N \times N$ matrices `A` and `B` have super-identical pseudospectra if all
singular values of `A - z • 1` and `B - z • 1` agree for every `z : ℂ`. -/
def HasSuperIdenticalPseudospectra {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ (z : ℂ) (j : Fin N),
    (Matrix.toEuclideanLin (A - z • 1)).singularValues j =
      (Matrix.toEuclideanLin (B - z • 1)).singularValues j

/-- Definitional unfolding of `HasSuperIdenticalPseudospectra`. -/
theorem hasSuperIdenticalPseudospectra_def {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    HasSuperIdenticalPseudospectra A B ↔
      ∀ (z : ℂ) (j : Fin N),
        (Matrix.toEuclideanLin (A - z • 1)).singularValues j =
          (Matrix.toEuclideanLin (B - z • 1)).singularValues j :=
  Iff.rfl

/-- Characterization of `HasSuperIdenticalPseudospectra` in terms of `Matrix.toEuclideanLin`. -/
@[simp, grind =]
theorem hasSuperIdenticalPseudospectra_iff {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    HasSuperIdenticalPseudospectra A B ↔
      ∀ (z : ℂ) (j : Fin N),
        (Matrix.toEuclideanLin A - z • LinearMap.id).singularValues j =
          (Matrix.toEuclideanLin B - z • LinearMap.id).singularValues j := by
  simp only [hasSuperIdenticalPseudospectra_def, map_sub, map_smul, Matrix.toLpLin_one]

/-- Every square complex matrix has super-identical pseudospectra with itself. -/
theorem HasSuperIdenticalPseudospectra.refl {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    HasSuperIdenticalPseudospectra A A := fun _ _ ↦ rfl

/-- Having super-identical pseudospectra is a symmetric relation. -/
theorem HasSuperIdenticalPseudospectra.symm {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : HasSuperIdenticalPseudospectra A B) : HasSuperIdenticalPseudospectra B A :=
  fun z j ↦ (h z j).symm

/-- Symmetry iff lemma for `HasSuperIdenticalPseudospectra`. -/
theorem hasSuperIdenticalPseudospectra_comm {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} :
    HasSuperIdenticalPseudospectra A B ↔ HasSuperIdenticalPseudospectra B A :=
  ⟨HasSuperIdenticalPseudospectra.symm, HasSuperIdenticalPseudospectra.symm⟩

/-- Having super-identical pseudospectra is a transitive relation. -/
theorem HasSuperIdenticalPseudospectra.trans {N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℂ}
    (hAB : HasSuperIdenticalPseudospectra A B) (hBC : HasSuperIdenticalPseudospectra B C) :
    HasSuperIdenticalPseudospectra A C :=
  fun z j ↦ (hAB z j).trans (hBC z j)

/-- Super-identical pseudospectra means full equality of `LinearMap.singularValues` as finitely
supported sequences on `ℕ`, for every shift `z : ℂ`. -/
theorem hasSuperIdenticalPseudospectra_iff_singularValues_eq {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    HasSuperIdenticalPseudospectra A B ↔
      ∀ z : ℂ,
        (Matrix.toEuclideanLin (A - z • 1)).singularValues =
          (Matrix.toEuclideanLin (B - z • 1)).singularValues := by
  constructor
  · intro h z
    ext k
    rcases lt_or_ge k N with hk | hk
    · exact h z ⟨k, hk⟩
    · have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) ≤ k := by
        simpa [finrank_euclideanSpace_fin] using hk
      rw [LinearMap.singularValues_of_finrank_le _ hfin,
        LinearMap.singularValues_of_finrank_le _ hfin]
  · intro h z j
    exact congrArg (fun f ↦ f j) (h z)

/-- Equality of `k`-th singular values of `A - z • 1` and `B - z • 1` for all `k : ℕ`. -/
theorem HasSuperIdenticalPseudospectra.singularValues_eq {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (h : HasSuperIdenticalPseudospectra A B) (z : ℂ) (k : ℕ) :
    (Matrix.toEuclideanLin (A - z • 1)).singularValues k =
      (Matrix.toEuclideanLin (B - z • 1)).singularValues k :=
  congrArg (fun f ↦ f k) ((hasSuperIdenticalPseudospectra_iff_singularValues_eq A B).mp h z)

private lemma charpoly_adjoint_comp_toEuclideanLin {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ((Matrix.toEuclideanLin M).adjoint ∘ₗ Matrix.toEuclideanLin M).charpoly =
      (Mᴴ * M).charpoly := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hmul : (Matrix.toEuclideanLin Mᴴ ∘ₗ Matrix.toEuclideanLin M) =
      Matrix.toEuclideanLin (Mᴴ * M) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hmul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]

/-- Super-identical pseudospectra is equivalent to equality of the characteristic polynomials
of `(A - z • 1)ᴴ * (A - z • 1)` and `(B - z • 1)ᴴ * (B - z • 1)` for all `z : ℂ`. -/
theorem hasSuperIdenticalPseudospectra_iff_charpoly_conjTranspose_mul {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    HasSuperIdenticalPseudospectra A B ↔
      ∀ z : ℂ, ((A - z • 1)ᴴ * (A - z • 1)).charpoly = ((B - z • 1)ᴴ * (B - z • 1)).charpoly := by
  constructor
  · intro h z
    let TA := Matrix.toEuclideanLin (A - z • 1)
    let TB := Matrix.toEuclideanLin (B - z • 1)
    have heig :
        TA.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace_fin =
          TB.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace_fin := by
      funext j
      rw [← TA.sq_singularValues_fin finrank_euclideanSpace_fin j,
        ← TB.sq_singularValues_fin finrank_euclideanSpace_fin j, h z j]
    rw [← charpoly_adjoint_comp_toEuclideanLin (A - z • 1),
      ← charpoly_adjoint_comp_toEuclideanLin (B - z • 1)]
    exact (TA.isSymmetric_adjoint_comp_self.eigenvalues_eq_eigenvalues_iff
      finrank_euclideanSpace_fin TB.isSymmetric_adjoint_comp_self
      finrank_euclideanSpace_fin).mp heig
  · intro h z j
    let TA := Matrix.toEuclideanLin (A - z • 1)
    let TB := Matrix.toEuclideanLin (B - z • 1)
    have heig :
        TA.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace_fin =
          TB.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace_fin := by
      rw [TA.isSymmetric_adjoint_comp_self.eigenvalues_eq_eigenvalues_iff
        finrank_euclideanSpace_fin TB.isSymmetric_adjoint_comp_self
        finrank_euclideanSpace_fin, charpoly_adjoint_comp_toEuclideanLin (A - z • 1),
        charpoly_adjoint_comp_toEuclideanLin (B - z • 1)]
      exact h z
    have hsq := congrArg (fun f ↦ f j) heig
    rw [← TA.sq_singularValues_fin finrank_euclideanSpace_fin j,
      ← TB.sq_singularValues_fin finrank_euclideanSpace_fin j] at hsq
    exact (sq_eq_sq₀ (TA.singularValues_nonneg _) (TB.singularValues_nonneg _)).mp hsq

end SuperIdenticalPseudospectra

/-! ### Explicit 4×4 sharpness family -/

section Sharpness4x4

/-- The first $4 \times 4$ matrix in the Fortier Bourque–Ransford sharpness family parameterized by
real angles `α, β`. -/
noncomputable def sharpnessMatrixA (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => (((Real.cos α)⁻¹ : ℝ) : ℂ)
    | 0, 3 => 1
    | 1, 2 => (((Real.cos β * Real.sin β)⁻¹ : ℝ) : ℂ)
    | 2, 3 => (((Real.sin α)⁻¹ : ℝ) : ℂ)
    | _, _ => 0

/-- The second $4 \times 4$ matrix in the Fortier Bourque–Ransford sharpness family, obtained from
`sharpnessMatrixA` by swapping `α` and `β`. -/
noncomputable def sharpnessMatrixB (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  sharpnessMatrixA β α

private noncomputable def modelMatrix (a₁ a₂ b : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => (a₁ : ℂ)
    | 0, 3 => 1
    | 1, 2 => (b : ℂ)
    | 2, 3 => (a₂ : ℂ)
    | _, _ => 0

private lemma sharpnessMatrixA_eq_modelMatrix (α β : ℝ) :
    sharpnessMatrixA α β =
      modelMatrix (Real.cos α)⁻¹ (Real.sin α)⁻¹ (Real.cos β * Real.sin β)⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma sharpnessMatrixB_eq_modelMatrix (α β : ℝ) :
    sharpnessMatrixB α β =
      modelMatrix (Real.cos β)⁻¹ (Real.sin β)⁻¹ (Real.cos α * Real.sin α)⁻¹ :=
  sharpnessMatrixA_eq_modelMatrix β α

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
        M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
        M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
        M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
        M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
        M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
        M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
        M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
        M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have hs1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by decide
  have hs2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by decide
  have hs3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by decide
  simp only [Fin.zero_succAbove, hs1, hs2, hs3, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

private lemma charpoly_gram_modelMatrix (a₁ a₂ b : ℝ) (z : ℂ) :
    let M := modelMatrix a₁ a₂ b - z • 1
    (Mᴴ * M).charpoly =
      Polynomial.X ^ 4 -
        Polynomial.C (4 * (z * star z) + ((a₁ : ℂ) ^ 2 + (a₂ : ℂ) ^ 2) + (b : ℂ) ^ 2 + 1) *
          Polynomial.X ^ 3 +
        Polynomial.C (6 * (z * star z) ^ 2 +
            2 * (z * star z) * (((a₁ : ℂ) ^ 2 + (a₂ : ℂ) ^ 2) + (b : ℂ) ^ 2 + 1) +
            (a₁ : ℂ) ^ 2 * (a₂ : ℂ) ^ 2 + ((a₁ : ℂ) ^ 2 + (a₂ : ℂ) ^ 2) * (b : ℂ) ^ 2 +
            (b : ℂ) ^ 2) * Polynomial.X ^ 2 -
        Polynomial.C (4 * (z * star z) ^ 3 +
            (z * star z) ^ 2 * (((a₁ : ℂ) ^ 2 + (a₂ : ℂ) ^ 2) + (b : ℂ) ^ 2 + 1) +
            (z ^ 2 + (star z) ^ 2) * ((a₁ : ℂ) * (a₂ : ℂ) * (b : ℂ)) +
            (z * star z) * ((a₁ : ℂ) ^ 2 + (a₂ : ℂ) ^ 2) * (b : ℂ) ^ 2 +
            (a₁ : ℂ) ^ 2 * (a₂ : ℂ) ^ 2 * (b : ℂ) ^ 2) * Polynomial.X +
        Polynomial.C ((z * star z) ^ 4) := by
  intro M
  set G := Mᴴ * M
  have h00 : G 0 0 = z * star z := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
    ring
  have h01 : G 0 1 = -(star z * (a₁ : ℂ)) := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  have h02 : G 0 2 = 0 := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  have h03 : G 0 3 = -star z := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  have h10 : G 1 0 = -(z * (a₁ : ℂ)) := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
    ring
  have h11 : G 1 1 = z * star z + (a₁ : ℂ) ^ 2 := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
    ring
  have h12 : G 1 2 = -(star z * (b : ℂ)) := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  have h13 : G 1 3 = (a₁ : ℂ) := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  have h20 : G 2 0 = 0 := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  have h21 : G 2 1 = -(z * (b : ℂ)) := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
    ring
  have h22 : G 2 2 = z * star z + (b : ℂ) ^ 2 := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
    ring
  have h23 : G 2 3 = -(star z * (a₂ : ℂ)) := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  have h30 : G 3 0 = -z := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  have h31 : G 3 1 = (a₁ : ℂ) := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  have h32 : G 3 2 = -(z * (a₂ : ℂ)) := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
    ring
  have h33 : G 3 3 = z * star z + 1 + (a₂ : ℂ) ^ 2 := by
    simp [G, M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
    ring
  rw [Matrix.charpoly, det_fin_four]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue]
  simp only [Fin.reduceEq, ↓reduceIte, zero_sub, h00, h01, h02, h03, h10, h11, h12, h13,
    h20, h21, h22, h23, h30, h31, h32, h33, map_zero, map_add, map_mul, map_neg, map_pow,
    map_one, map_ofNat]
  ring

private lemma inv_cos_sq_add_inv_sin_sq {θ : ℝ} (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    (((Real.cos θ)⁻¹ : ℝ) : ℂ) ^ 2 + (((Real.sin θ)⁻¹ : ℝ) : ℂ) ^ 2 =
      (((Real.cos θ * Real.sin θ)⁻¹ : ℝ) : ℂ) ^ 2 := by
  have hc' : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hs' : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  simp only [Complex.ofReal_inv, Complex.ofReal_mul]
  field_simp [hc', hs']
  linear_combination htrig

/-- For any real `α, β` where `cos` and `sin` do not vanish, `sharpnessMatrixA α β` and
`sharpnessMatrixB α β` have super-identical pseudospectra. -/
theorem hasSuperIdenticalPseudospectra_sharpnessMatrix {α β : ℝ}
    (hcα : Real.cos α ≠ 0) (hsα : Real.sin α ≠ 0) (hcβ : Real.cos β ≠ 0) (hsβ : Real.sin β ≠ 0) :
    HasSuperIdenticalPseudospectra (sharpnessMatrixA α β) (sharpnessMatrixB α β) := by
  rw [hasSuperIdenticalPseudospectra_iff_charpoly_conjTranspose_mul]
  intro z
  rw [sharpnessMatrixA_eq_modelMatrix, sharpnessMatrixB_eq_modelMatrix,
    charpoly_gram_modelMatrix, charpoly_gram_modelMatrix]
  set pα : ℂ := (((Real.cos α * Real.sin α)⁻¹ : ℝ) : ℂ)
  set pβ : ℂ := (((Real.cos β * Real.sin β)⁻¹ : ℝ) : ℂ)
  have hα_sum : (((Real.cos α)⁻¹ : ℝ) : ℂ) ^ 2 + (((Real.sin α)⁻¹ : ℝ) : ℂ) ^ 2 = pα ^ 2 :=
    inv_cos_sq_add_inv_sin_sq hcα hsα
  have hβ_sum : (((Real.cos β)⁻¹ : ℝ) : ℂ) ^ 2 + (((Real.sin β)⁻¹ : ℝ) : ℂ) ^ 2 = pβ ^ 2 :=
    inv_cos_sq_add_inv_sin_sq hcβ hsβ
  have hα_prod : (((Real.cos α)⁻¹ : ℝ) : ℂ) * (((Real.sin α)⁻¹ : ℝ) : ℂ) = pα := by
    dsimp only [pα]
    rw [← Complex.ofReal_mul, ← mul_inv]
  have hβ_prod : (((Real.cos β)⁻¹ : ℝ) : ℂ) * (((Real.sin β)⁻¹ : ℝ) : ℂ) = pβ := by
    dsimp only [pβ]
    rw [← Complex.ofReal_mul, ← mul_inv]
  have hα_sq : (((Real.cos α)⁻¹ : ℝ) : ℂ) ^ 2 * (((Real.sin α)⁻¹ : ℝ) : ℂ) ^ 2 = pα ^ 2 := by
    rw [← mul_pow, hα_prod]
  have hβ_sq : (((Real.cos β)⁻¹ : ℝ) : ℂ) ^ 2 * (((Real.sin β)⁻¹ : ℝ) : ℂ) ^ 2 = pβ ^ 2 := by
    rw [← mul_pow, hβ_prod]
  rw [hα_sum, hβ_sum, hα_sq, hβ_sq]
  have htripleA :
      (((Real.cos α)⁻¹ : ℝ) : ℂ) * (((Real.sin α)⁻¹ : ℝ) : ℂ) * pβ = pα * pβ := by
    rw [hα_prod]
  have htripleB :
      (((Real.cos β)⁻¹ : ℝ) : ℂ) * (((Real.sin β)⁻¹ : ℝ) : ℂ) * pα = pα * pβ := by
    rw [hβ_prod, mul_comm]
  rw [htripleA, htripleB]
  simp only [map_add, map_mul, map_pow]
  ring

private lemma modelMatrix_sq_mul_conjTranspose_mul_self (a₁ a₂ b : ℝ) :
    let M := modelMatrix a₁ a₂ b
    (M ^ 2)ᴴ * (M ^ 2) =
      Matrix.diagonal ![0, 0, ((a₁ * b : ℝ) : ℂ) ^ 2, ((a₂ * b : ℝ) : ℂ) ^ 2] := by
  intro M
  have hM2 : M ^ 2 =
      Matrix.of fun i j : Fin 4 ↦ match i, j with
        | 0, 2 => ((a₁ * b : ℝ) : ℂ)
        | 1, 3 => ((a₂ * b : ℝ) : ℂ)
        | _, _ => 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, modelMatrix, Matrix.mul_apply, Fin.sum_univ_four]; ring
  rw [hM2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply] <;> ring

private lemma singularValues_modelMatrix_sq (a₁ a₂ b : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : a₁ ≤ a₂)
    (hb : 0 ≤ b) :
    (Matrix.toEuclideanLin (modelMatrix a₁ a₂ b ^ 2)).singularValues 0 = a₂ * b ∧
      (Matrix.toEuclideanLin (modelMatrix a₁ a₂ b ^ 2)).singularValues 1 = a₁ * b := by
  let M2 := modelMatrix a₁ a₂ b ^ 2
  let T := Matrix.toEuclideanLin M2
  let π : Fin 4 ≃ Fin 4 :=
    { toFun := ![3, 2, 0, 1]
      invFun := ![2, 3, 1, 0]
      left_inv := by decide
      right_inv := by decide }
  let e : OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4)) :=
    (EuclideanSpace.basisFun (Fin 4) ℂ).reindex π.symm
  let μ : Fin 4 → ℝ := ![(a₂ * b) ^ 2, (a₁ * b) ^ 2, 0, 0]
  have hμ : Antitone μ := by
    have h12 : (a₁ * b) ^ 2 ≤ (a₂ * b) ^ 2 := by
      exact pow_le_pow_left₀ (mul_nonneg ha₁ hb) (mul_le_mul_of_nonneg_right ha₂ hb) 2
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [μ, sq_nonneg]
  have he : ∀ i : Fin 4, (LinearMap.adjoint T ∘ₗ T) (e i) = (μ i : ℂ) • e i := by
    intro i
    have hadj : LinearMap.adjoint T ∘ₗ T = Matrix.toEuclideanLin (M2ᴴ * M2) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hadj]
    have hgram := modelMatrix_sq_mul_conjTranspose_mul_self a₁ a₂ b
    change Matrix.toEuclideanLin ((modelMatrix a₁ a₂ b ^ 2)ᴴ * modelMatrix a₁ a₂ b ^ 2) (e i) =
      (μ i : ℂ) • e i
    rw [hgram]
    have he_eq : e i = EuclideanSpace.basisFun (Fin 4) ℂ (π i) := by
      simp [e]
    rw [he_eq]
    apply WithLp.ofLp_injective 2
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [π, μ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  have h0sq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ he 0
  have h1sq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ he 1
  simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0sq h1sq
  have ha₂' : 0 ≤ a₂ := ha₁.trans ha₂
  constructor
  · exact (sq_eq_sq₀ (T.singularValues_nonneg 0) (mul_nonneg ha₂' hb)).mp h0sq
  · exact (sq_eq_sq₀ (T.singularValues_nonneg 1) (mul_nonneg ha₁ hb)).mp h1sq

private lemma trig_pos_and_sin_le_cos_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 (Real.pi / 4)) :
    0 < Real.sin θ ∧ 0 < Real.cos θ ∧ Real.sin θ ≤ Real.cos θ := by
  have hlt_pi : θ < Real.pi := hθ.2.trans_lt (by linarith [Real.pi_pos])
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hlt_pi
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (by linarith [Real.pi_pos])).trans hθ.1,
      hθ.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hle : Real.sin θ ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨hθ.1.le, hθ.2.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
      (by linarith [hθ.2])
  exact ⟨hsin, hcos, hle⟩

private lemma singularValues_sharpnessMatrixA_sq {α β : ℝ}
    (hα : α ∈ Set.Ioc 0 (Real.pi / 4)) (hβ : β ∈ Set.Ioc 0 (Real.pi / 4)) :
    (Matrix.toEuclideanLin (sharpnessMatrixA α β ^ 2)).singularValues 0 =
        (Real.sin α)⁻¹ * (Real.cos β * Real.sin β)⁻¹ ∧
      (Matrix.toEuclideanLin (sharpnessMatrixA α β ^ 2)).singularValues 1 =
        (Real.cos α)⁻¹ * (Real.cos β * Real.sin β)⁻¹ := by
  obtain ⟨hsα, hcα, hscα⟩ := trig_pos_and_sin_le_cos_of_mem_Ioc hα
  obtain ⟨hsβ, hcβ, _⟩ := trig_pos_and_sin_le_cos_of_mem_Ioc hβ
  have ha₁ : 0 ≤ (Real.cos α)⁻¹ := (inv_pos.mpr hcα).le
  have ha₂ : (Real.cos α)⁻¹ ≤ (Real.sin α)⁻¹ :=
    (inv_le_inv₀ hcα hsα).mpr hscα
  have hb : 0 ≤ (Real.cos β * Real.sin β)⁻¹ := (inv_pos.mpr (mul_pos hcβ hsβ)).le
  rw [sharpnessMatrixA_eq_modelMatrix]
  exact singularValues_modelMatrix_sq (Real.cos α)⁻¹ (Real.sin α)⁻¹
    (Real.cos β * Real.sin β)⁻¹ ha₁ ha₂ hb

/-- The explicit $4 \times 4$ matrices `sharpnessMatrixA α β` and `sharpnessMatrixB α β` for
$\alpha, \beta \in (0, \pi / 4]$ have super-identical pseudospectra and satisfy
$s_0(A^2) / s_0(B^2) = \cos \alpha / \cos \beta$ and
$s_1(A^2) / s_1(B^2) = \sin \alpha / \sin \beta$. -/
theorem sharpnessExample4x4 {α β : ℝ}
    (hα : α ∈ Set.Ioc 0 (Real.pi / 4)) (hβ : β ∈ Set.Ioc 0 (Real.pi / 4)) :
    let A := sharpnessMatrixA α β
    let B := sharpnessMatrixB α β
    HasSuperIdenticalPseudospectra A B ∧
      (Matrix.toEuclideanLin (A ^ 2)).singularValues 0 /
          (Matrix.toEuclideanLin (B ^ 2)).singularValues 0 =
        Real.cos α / Real.cos β ∧
      (Matrix.toEuclideanLin (A ^ 2)).singularValues 1 /
          (Matrix.toEuclideanLin (B ^ 2)).singularValues 1 =
        Real.sin α / Real.sin β := by
  obtain ⟨hsα, hcα, _⟩ := trig_pos_and_sin_le_cos_of_mem_Ioc hα
  obtain ⟨hsβ, hcβ, _⟩ := trig_pos_and_sin_le_cos_of_mem_Ioc hβ
  obtain ⟨hA0, hA1⟩ := singularValues_sharpnessMatrixA_sq hα hβ
  obtain ⟨hB0, hB1⟩ := singularValues_sharpnessMatrixA_sq hβ hα
  refine ⟨hasSuperIdenticalPseudospectra_sharpnessMatrix hcα.ne' hsα.ne' hcβ.ne' hsβ.ne', ?_, ?_⟩
  · change (Matrix.toEuclideanLin (sharpnessMatrixA α β ^ 2)).singularValues 0 /
      (Matrix.toEuclideanLin (sharpnessMatrixA β α ^ 2)).singularValues 0 =
        Real.cos α / Real.cos β
    rw [hA0, hB0]
    field_simp [hcα.ne', hsα.ne', hcβ.ne', hsβ.ne']
  · change (Matrix.toEuclideanLin (sharpnessMatrixA α β ^ 2)).singularValues 1 /
      (Matrix.toEuclideanLin (sharpnessMatrixA β α ^ 2)).singularValues 1 =
        Real.sin α / Real.sin β
    rw [hA1, hB1]
    field_simp [hcα.ne', hsα.ne', hcβ.ne', hsβ.ne']

/-! ### Sharpness of √(N - 2) for N = 4 and unbounded similarity condition numbers -/

private lemma l2_opNorm_eq_singularValues_zero {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ‖M‖ = (Matrix.toEuclideanLin M).singularValues 0 := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

/-- In dimension $N = 4$, the constant $\sqrt{N - 2} = \sqrt{2}$ in the norm bound
$\|p(A)\| < \sqrt{N - 2} \|p(B)\|$ for matrices with super-identical pseudospectra is sharp. -/
theorem norm_aeval_lt_sqrt_sub_two_mul_sharp_four :
    ∀ ε : ℝ, 0 < ε → ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, ∃ p : Polynomial ℂ,
      HasSuperIdenticalPseudospectra A B ∧
        (Real.sqrt 2 - ε) * ‖Polynomial.aeval B p‖ < ‖Polynomial.aeval A p‖ := by
  intro ε hε
  have htend : Filter.Tendsto (fun θ : ℝ ↦ Real.sqrt 2 * Real.cos θ) (nhds 0)
      (nhds (Real.sqrt 2)) := by
    simpa using (tendsto_const_nhds.mul (Real.continuous_cos.tendsto 0))
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp htend (Real.sqrt 2 - (Real.sqrt 2 - ε))
    (by linarith)
  set α : ℝ := min (Real.pi / 4) (δ / 2)
  have hα_pos : 0 < α := lt_min (by positivity) (half_pos hδ)
  have hα_mem : α ∈ Set.Ioc 0 (Real.pi / 4) := ⟨hα_pos, min_le_left _ _⟩
  have hβ_mem : Real.pi / 4 ∈ Set.Ioc 0 (Real.pi / 4) := ⟨by positivity, le_rfl⟩
  have hdist : dist α 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hcos_lt : Real.sqrt 2 - ε < Real.sqrt 2 * Real.cos α := by
    have h := hδ_lt hdist
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  obtain ⟨hsuper, hratio, _⟩ := sharpnessExample4x4 hα_mem hβ_mem
  obtain ⟨hsα, hcα, _⟩ := trig_pos_and_sin_le_cos_of_mem_Ioc hα_mem
  refine ⟨sharpnessMatrixA α (Real.pi / 4), sharpnessMatrixB α (Real.pi / 4),
    Polynomial.X ^ 2, hsuper, ?_⟩
  have haevalA : Polynomial.aeval (sharpnessMatrixA α (Real.pi / 4)) (Polynomial.X ^ 2 :
      Polynomial ℂ) = sharpnessMatrixA α (Real.pi / 4) ^ 2 := by
    simp
  have haevalB : Polynomial.aeval (sharpnessMatrixB α (Real.pi / 4)) (Polynomial.X ^ 2 :
      Polynomial ℂ) = sharpnessMatrixB α (Real.pi / 4) ^ 2 := by
    simp
  rw [haevalA, haevalB, l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero]
  have hBpos :
      0 < (Matrix.toEuclideanLin (sharpnessMatrixB α (Real.pi / 4) ^ 2)).singularValues 0 := by
    change 0 < (Matrix.toEuclideanLin (sharpnessMatrixA (Real.pi / 4) α ^ 2)).singularValues 0
    rw [(singularValues_sharpnessMatrixA_sq hβ_mem hα_mem).1]
    have hsin4 : 0 < Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      positivity
    positivity
  have hratio' :
      (Matrix.toEuclideanLin (sharpnessMatrixA α (Real.pi / 4) ^ 2)).singularValues 0 /
        (Matrix.toEuclideanLin (sharpnessMatrixB α (Real.pi / 4) ^ 2)).singularValues 0 =
        Real.sqrt 2 * Real.cos α := by
    rw [hratio, Real.cos_pi_div_four]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq2]
    ring_nf
    simp
  calc
    (Real.sqrt 2 - ε) *
        (Matrix.toEuclideanLin (sharpnessMatrixB α (Real.pi / 4) ^ 2)).singularValues 0
      < (Real.sqrt 2 * Real.cos α) *
          (Matrix.toEuclideanLin (sharpnessMatrixB α (Real.pi / 4) ^ 2)).singularValues 0 :=
        mul_lt_mul_of_pos_right hcos_lt hBpos
    _ = (Matrix.toEuclideanLin (sharpnessMatrixA α (Real.pi / 4) ^ 2)).singularValues 0 := by
        rw [← hratio', div_mul_cancel₀ _ hBpos.ne']

private noncomputable def jordan4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 3 => 1
    | _, _ => 0

private lemma units_mul_inv_coe {N : ℕ} (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (W : Matrix (Fin N) (Fin N) ℂ) * (W : Matrix (Fin N) (Fin N) ℂ)⁻¹ = 1 := by
  rw [← Matrix.coe_units_inv W, ← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma units_inv_mul_coe {N : ℕ} (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (W : Matrix (Fin N) (Fin N) ℂ)⁻¹ * (W : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  rw [← Matrix.coe_units_inv W, ← Units.val_mul, inv_mul_cancel, Units.val_one]

private noncomputable def modelJordanConj (a₁ a₂ b : ℝ) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hb : b ≠ 0) : (Matrix (Fin 4) (Fin 4) ℂ)ˣ where
  val := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ((a₁ * a₂ * b : ℝ) : ℂ)
    | 0, 2 => 1
    | 1, 1 => ((a₂ * b : ℝ) : ℂ)
    | 2, 2 => (a₂ : ℂ)
    | 3, 3 => 1
    | _, _ => 0
  inv := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (((a₁ * a₂ * b)⁻¹ : ℝ) : ℂ)
    | 0, 2 => -(((a₁ * a₂ ^ 2 * b)⁻¹ : ℝ) : ℂ)
    | 1, 1 => (((a₂ * b)⁻¹ : ℝ) : ℂ)
    | 2, 2 => ((a₂⁻¹ : ℝ) : ℂ)
    | 3, 3 => 1
    | _, _ => 0
  val_inv := by
    have ha₁' : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁
    have ha₂' : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₂
    have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp [ha₁', ha₂', hb']; ring
  inv_val := by
    have ha₁' : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁
    have ha₂' : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₂
    have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp [ha₁', ha₂', hb']; ring

private lemma modelJordanConj_conj (a₁ a₂ b : ℝ) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b ≠ 0) :
    (modelJordanConj a₁ a₂ b ha₁ ha₂ hb : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ *
        modelMatrix a₁ a₂ b *
        (modelJordanConj a₁ a₂ b ha₁ ha₂ hb : Matrix (Fin 4) (Fin 4) ℂ) =
      jordan4 := by
  have hmul : modelMatrix a₁ a₂ b *
      (modelJordanConj a₁ a₂ b ha₁ ha₂ hb : Matrix (Fin 4) (Fin 4) ℂ) =
      (modelJordanConj a₁ a₂ b ha₁ ha₂ hb : Matrix (Fin 4) (Fin 4) ℂ) * jordan4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [modelMatrix, modelJordanConj, jordan4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, units_inv_mul_coe, Matrix.one_mul]

private lemma singularValues_toEuclideanLin_mul_mul_le {N : ℕ}
    (X Y Z : Matrix (Fin N) (Fin N) ℂ) (i : ℕ) :
    (Matrix.toEuclideanLin (X * Y * Z)).singularValues i ≤
      ‖X‖ * (Matrix.toEuclideanLin Y).singularValues i * ‖Z‖ := by
  have hnorm (M : Matrix (Fin N) (Fin N) ℂ) (y : EuclideanSpace ℂ (Fin N)) :
      ‖Matrix.toEuclideanLin M y‖ ≤ ‖M‖ * ‖y‖ := by
    simpa [Matrix.l2_opNorm_def] using
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm y
  have hcomp1 : (Matrix.toEuclideanLin (X * Y * Z)).singularValues i ≤
      ‖X‖ * (Matrix.toEuclideanLin (Y * Z)).singularValues i := by
    rw [Matrix.mul_assoc]
    have hm : Matrix.toEuclideanLin (X * (Y * Z)) =
        Matrix.toEuclideanLin X ∘ₗ Matrix.toEuclideanLin (Y * Z) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hm]
    exact LinearMap.singularValues_comp_le _ _ (hnorm X) i
  have hcomp2 : (Matrix.toEuclideanLin (Y * Z)).singularValues i ≤
      ‖Z‖ * (Matrix.toEuclideanLin Y).singularValues i := by
    rw [← LinearMap.singularValues_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_mul]
    have hm : Matrix.toEuclideanLin (Zᴴ * Yᴴ) =
        Matrix.toEuclideanLin Zᴴ ∘ₗ Matrix.toEuclideanLin Yᴴ := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hm]
    have hle := LinearMap.singularValues_comp_le (Matrix.toEuclideanLin Zᴴ)
      (Matrix.toEuclideanLin Yᴴ) (hnorm Zᴴ) i
    rw [Matrix.l2_opNorm_conjTranspose] at hle
    rw [← LinearMap.singularValues_adjoint (Matrix.toEuclideanLin Y),
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint Y]
    exact hle
  calc
    (Matrix.toEuclideanLin (X * Y * Z)).singularValues i
      ≤ ‖X‖ * (Matrix.toEuclideanLin (Y * Z)).singularValues i := hcomp1
    _ ≤ ‖X‖ * (‖Z‖ * (Matrix.toEuclideanLin Y).singularValues i) :=
        mul_le_mul_of_nonneg_left hcomp2 (norm_nonneg X)
    _ = ‖X‖ * (Matrix.toEuclideanLin Y).singularValues i * ‖Z‖ := by ring

/-- Given any $M > 0$, there exist $4 \times 4$ complex matrices $A, B$ with super-identical
pseudospectra such that $\inf \{ \|W\| \|W^{-1}\| : B = W^{-1} A W \} > M$. -/
theorem quantitativeSimilarity_unbounded (M : ℝ) (hM : 0 < M) :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ,
      HasSuperIdenticalPseudospectra A B ∧
        M < sInf {r : ℝ | ∃ W : (Matrix (Fin 4) (Fin 4) ℂ)ˣ,
          B = (W : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ * A * W ∧
            r = ‖(W : Matrix (Fin 4) (Fin 4) ℂ)‖ *
              ‖(W : Matrix (Fin 4) (Fin 4) ℂ)⁻¹‖} := by
  set β : ℝ := Real.pi / 4
  have hsinβ_pos : 0 < Real.sin β := by
    rw [Real.sin_pi_div_four]
    positivity
  set α : ℝ := min (Real.pi / 4) (Real.sin β / (M + 1))
  have hα_pos : 0 < α := lt_min (by positivity) (div_pos hsinβ_pos (by linarith))
  have hα_mem : α ∈ Set.Ioc 0 (Real.pi / 4) := ⟨hα_pos, min_le_left _ _⟩
  have hβ_mem : β ∈ Set.Ioc 0 (Real.pi / 4) := ⟨by positivity, le_rfl⟩
  obtain ⟨hsα, hcα, _⟩ := trig_pos_and_sin_le_cos_of_mem_Ioc hα_mem
  obtain ⟨hsβ, hcβ, _⟩ := trig_pos_and_sin_le_cos_of_mem_Ioc hβ_mem
  have hα_le : α ≤ Real.sin β / (M + 1) := min_le_right _ _
  have hsinα_le : Real.sin α ≤ Real.sin β / (M + 1) :=
    (Real.sin_le hα_pos.le).trans hα_le
  have hratio_gt : M + 1 ≤ Real.sin β / Real.sin α := by
    rw [le_div_iff₀ hsα]
    have hmul := mul_le_mul_of_nonneg_left hsinα_le (by linarith : 0 ≤ M + 1)
    rw [mul_div_cancel₀ _ (by linarith : M + 1 ≠ 0)] at hmul
    linarith
  set A := sharpnessMatrixA α β
  set B := sharpnessMatrixB α β
  obtain ⟨hsuper, _, hs2ratio⟩ := sharpnessExample4x4 hα_mem hβ_mem
  refine ⟨A, B, hsuper, ?_⟩
  set S : Set ℝ := {r : ℝ | ∃ W : (Matrix (Fin 4) (Fin 4) ℂ)ˣ,
    B = (W : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ * A * W ∧
      r = ‖(W : Matrix (Fin 4) (Fin 4) ℂ)‖ * ‖(W : Matrix (Fin 4) (Fin 4) ℂ)⁻¹‖}
  have hS_ne : S.Nonempty := by
    let PA := modelJordanConj (Real.cos α)⁻¹ (Real.sin α)⁻¹ (Real.cos β * Real.sin β)⁻¹
      (inv_ne_zero hcα.ne') (inv_ne_zero hsα.ne') (inv_ne_zero (mul_pos hcβ hsβ).ne')
    let PB := modelJordanConj (Real.cos β)⁻¹ (Real.sin β)⁻¹ (Real.cos α * Real.sin α)⁻¹
      (inv_ne_zero hcβ.ne') (inv_ne_zero hsβ.ne') (inv_ne_zero (mul_pos hcα hsα).ne')
    let W₀ : (Matrix (Fin 4) (Fin 4) ℂ)ˣ := PA * PB⁻¹
    refine ⟨‖(W₀ : Matrix (Fin 4) (Fin 4) ℂ)‖ * ‖(W₀ : Matrix (Fin 4) (Fin 4) ℂ)⁻¹‖,
      W₀, ?_, rfl⟩
    let PAmat : Matrix (Fin 4) (Fin 4) ℂ := PA
    let PBmat : Matrix (Fin 4) (Fin 4) ℂ := PB
    let W₀mat : Matrix (Fin 4) (Fin 4) ℂ := W₀
    have hPA : PAmat⁻¹ * A * PAmat = jordan4 := by
      rw [show A = sharpnessMatrixA α β from rfl, sharpnessMatrixA_eq_modelMatrix]
      exact modelJordanConj_conj (Real.cos α)⁻¹ (Real.sin α)⁻¹ (Real.cos β * Real.sin β)⁻¹
        (inv_ne_zero hcα.ne') (inv_ne_zero hsα.ne') (inv_ne_zero (mul_pos hcβ hsβ).ne')
    have hPB : PBmat⁻¹ * B * PBmat = jordan4 := by
      rw [show B = sharpnessMatrixB α β from rfl, sharpnessMatrixB_eq_modelMatrix]
      exact modelJordanConj_conj (Real.cos β)⁻¹ (Real.sin β)⁻¹ (Real.cos α * Real.sin α)⁻¹
        (inv_ne_zero hcβ.ne') (inv_ne_zero hsβ.ne') (inv_ne_zero (mul_pos hcα hsα).ne')
    have hB_eq : B = PBmat * jordan4 * PBmat⁻¹ := by
      calc
        B = (PBmat * PBmat⁻¹) * B * (PBmat * PBmat⁻¹) := by
          rw [units_mul_inv_coe PB, Matrix.one_mul, Matrix.mul_one]
        _ = PBmat * (PBmat⁻¹ * B * PBmat) * PBmat⁻¹ := by
          simp only [Matrix.mul_assoc]
        _ = PBmat * jordan4 * PBmat⁻¹ := by rw [hPB]
    have hW₀_val : W₀mat = PAmat * PBmat⁻¹ := by
      simp [W₀mat, PAmat, PBmat, W₀, Units.val_mul, Matrix.coe_units_inv]
    have hW₀_inv : W₀mat⁻¹ = PBmat * PAmat⁻¹ := by
      rw [show W₀mat⁻¹ = (↑(W₀⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) from (Matrix.coe_units_inv W₀).symm,
        show W₀⁻¹ = PB * PA⁻¹ from by simp [W₀, mul_inv_rev], Units.val_mul,
        Matrix.coe_units_inv]
    change B = W₀mat⁻¹ * A * W₀mat
    rw [hB_eq, ← hPA, hW₀_inv, hW₀_val]
    simp only [Matrix.mul_assoc]
  have hS_lb : ∀ r ∈ S, Real.sin β / Real.sin α ≤ r := by
    rintro r ⟨W, hW_conj, rfl⟩
    let Wmat : Matrix (Fin 4) (Fin 4) ℂ := W
    have hB2 : B ^ 2 = Wmat⁻¹ * A ^ 2 * Wmat := by
      calc
        B ^ 2 = B * B := sq B
        _ = (Wmat⁻¹ * A * Wmat) * (Wmat⁻¹ * A * Wmat) := by rw [hW_conj]
        _ = Wmat⁻¹ * A * (Wmat * Wmat⁻¹) * A * Wmat := by simp only [Matrix.mul_assoc]
        _ = Wmat⁻¹ * A ^ 2 * Wmat := by
          rw [units_mul_inv_coe W, Matrix.mul_one, sq]
          simp only [Matrix.mul_assoc]
    have hsv := singularValues_toEuclideanLin_mul_mul_le Wmat⁻¹ (A ^ 2) Wmat 1
    rw [← hB2] at hsv
    obtain ⟨_, hA1⟩ := singularValues_sharpnessMatrixA_sq hα_mem hβ_mem
    have hA1_pos : 0 < (Matrix.toEuclideanLin (A ^ 2)).singularValues 1 := by
      change 0 < (Matrix.toEuclideanLin (sharpnessMatrixA α β ^ 2)).singularValues 1
      rw [hA1]
      positivity
    have hdiv :
        (Matrix.toEuclideanLin (B ^ 2)).singularValues 1 /
          (Matrix.toEuclideanLin (A ^ 2)).singularValues 1 ≤
          ‖(W : Matrix (Fin 4) (Fin 4) ℂ)‖ * ‖(W : Matrix (Fin 4) (Fin 4) ℂ)⁻¹‖ := by
      rw [div_le_iff₀ hA1_pos]
      linarith [hsv]
    have hswap :
        (Matrix.toEuclideanLin (B ^ 2)).singularValues 1 /
          (Matrix.toEuclideanLin (A ^ 2)).singularValues 1 =
          Real.sin β / Real.sin α := by
      have hsin_inv : (Real.sin α / Real.sin β)⁻¹ = Real.sin β / Real.sin α := by
        field_simp [hsα.ne', hsβ.ne']
      rw [← hsin_inv, ← hs2ratio, inv_div]
    exact hswap ▸ hdiv
  have hle : Real.sin β / Real.sin α ≤ sInf S := le_csInf hS_ne hS_lb
  linarith

end Sharpness4x4

end Papers.arxiv_2109_14472
