module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yan Xi, Fuzhen Zhang, "Some matrix
   inequalities of log-majorization type", arXiv:2103.06174 (v1), https://arxiv.org/abs/2103.06174,
   DOI: https://doi.org/10.4153/s0008439521000102. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Contractive Matrices and Ordered Singular Values

This module defines contractive matrices (`\mathcal{C}_{m \times n}`), strictly contractive
matrices (`\mathcal{SC}_{m \times n}`), and the decreasingly ordered singular values
`\sigma_1(A) \ge \cdots \ge \sigma_n(A)` of a rectangular matrix `A` over an `RCLike` scalar
field `𝕜`.

## Main declarations

* `Papers.arxiv_2103_06174.IsContractive`: predicate `(1 - Aᴴ * A).PosSemidef`, characterized by
  `‖A‖ ≤ 1` (`isContractive_iff_opNorm_le_one`) and invariant under conjugate transpose.
* `Papers.arxiv_2103_06174.IsStrictContractive`: predicate `(1 - Aᴴ * A).PosDef`, characterized by
  `‖A‖ < 1` (`isStrictContractive_iff_opNorm_lt_one`) and implying invertibility of both
  `1 - Aᴴ * A` and `1 - A * Aᴴ`.
* `Papers.arxiv_2103_06174.singularValue₀`: the `j`-th singular value
  `√((isHermitian_conjTranspose_mul_self A).eigenvalues₀ j)` indexed by `Fin (Fintype.card n)`,
  with `singularValue₀_def`, `singularValue₀_nonneg`, `singularValue₀_antitone`,
  `singularValue₀_sq`, `singularValue₀_eq_linearMap_singularValues`,
  `singularValue₀_conjTranspose`, `prod_singularValue₀_eq_norm_det`, and
  `prod_singularValue₀_sq_eq_norm_det_sq`.

## Source correspondence

* `main.tex` (Section 1, lines 74–78; Section 4, lines 594–599) of
  `arXiv:2103.06174v1`.

## Formalization notes

None.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2103_06174

section Contractive

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq n]

/-- An `m × n` matrix `A` over an `RCLike` field `𝕜` is *contractive* (`A ∈ \mathcal{C}_{m × n}`)
if `1 - Aᴴ * A` is positive semidefinite. -/
@[expose]
def IsContractive (A : Matrix m n 𝕜) : Prop :=
  (1 - Aᴴ * A).PosSemidef

/-- Unfolding lemma for `IsContractive`. -/
theorem isContractive_def (A : Matrix m n 𝕜) :
    IsContractive A ↔ (1 - Aᴴ * A).PosSemidef :=
  Iff.rfl

/-- An `m × n` matrix is contractive if and only if its Euclidean operator norm is at most `1`. -/
theorem isContractive_iff_opNorm_le_one [Fintype n] (A : Matrix m n 𝕜) :
    IsContractive A ↔ ‖A‖ ≤ 1 := by
  rw [isContractive_def]
  let hG := isHermitian_conjTranspose_mul_self A
  have hdiag : (1 - Aᴴ * A).PosSemidef ↔ ∀ j : n, 0 ≤ 1 - hG.eigenvalues j := by
    let U : Matrix n n 𝕜 := hG.eigenvectorUnitary
    let D : Matrix n n 𝕜 := diagonal fun j ↦ ((1 - hG.eigenvalues j : ℝ) : 𝕜)
    have heq : 1 - Aᴴ * A = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hG.one_sub_smul_eq_conjStarAlgAut_diagonal (1 : 𝕜)
    rw [heq]
    constructor
    · intro h j
      have hconj : (Uᴴ * (U * D * Uᴴ) * U).PosSemidef := h.conjTranspose_mul_mul_same U
      have hUU : Uᴴ * U = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hG.eigenvectorUnitary
      have hsimpl : Uᴴ * (U * D * Uᴴ) * U = D := by
        calc
          Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = D := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      rw [hsimpl, posSemidef_diagonal_iff] at hconj
      exact RCLike.ofReal_nonneg.mp (hconj j)
    · intro h
      have hd : D.PosSemidef :=
        posSemidef_diagonal_iff.mpr fun j ↦ RCLike.ofReal_nonneg.mpr (h j)
      exact hd.mul_mul_conjTranspose_same U
  rw [hdiag]
  by_cases hn : Nonempty n
  · have h0 : ‖A‖ ^ 2 = hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self A
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    constructor
    · intro h
      have hle0 : hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 1 := by
        have h1 := h (e ⟨0, Fintype.card_pos⟩)
        have he : hG.eigenvalues (e ⟨0, Fintype.card_pos⟩) =
            hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
          simp [IsHermitian.eigenvalues, e]
        linarith
      nlinarith [norm_nonneg A]
    · intro h j
      have hsq : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A]
      have hj : hG.eigenvalues j ≤ hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
        simpa [IsHermitian.eigenvalues, e] using
          hG.eigenvalues₀_antitone (Fin.zero_le (e.symm j))
      linarith
  · have hempty : IsEmpty n := not_nonempty_iff.mp hn
    have hzero : A = 0 := Subsingleton.elim A 0
    simp [hzero]

/-- Taking the conjugate transpose preserves contractivity. -/
@[simp]
theorem isContractive_conjTranspose_iff [DecidableEq m] [Fintype n] (A : Matrix m n 𝕜) :
    IsContractive Aᴴ ↔ IsContractive A := by
  rw [isContractive_iff_opNorm_le_one, isContractive_iff_opNorm_le_one, l2_opNorm_conjTranspose]

/-- Every eigenvalue of `Aᴴ * A` for a contractive matrix `A` is at most `1`. -/
theorem IsContractive.one_sub_eigenvalues₀_nonneg [Fintype n] {A : Matrix m n 𝕜}
    (hA : IsContractive A) (j : Fin (Fintype.card n)) :
    0 ≤ 1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ j := by
  have hn : Nonempty n := ⟨(Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) j⟩
  have hnorm : ‖A‖ ≤ 1 := (isContractive_iff_opNorm_le_one A).mp hA
  have h0 : ‖A‖ ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ :=
    l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self A
  have hant : (isHermitian_conjTranspose_mul_self A).eigenvalues₀ j ≤
      (isHermitian_conjTranspose_mul_self A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    (isHermitian_conjTranspose_mul_self A).eigenvalues₀_antitone (Fin.zero_le j)
  nlinarith [norm_nonneg A]

/-- An `m × n` matrix `A` over an `RCLike` field `𝕜` is *strictly contractive*
(`A ∈ \mathcal{SC}_{m × n}`) if `1 - Aᴴ * A` is positive definite. -/
@[expose]
def IsStrictContractive (A : Matrix m n 𝕜) : Prop :=
  (1 - Aᴴ * A).PosDef

/-- Unfolding lemma for `IsStrictContractive`. -/
theorem isStrictContractive_def (A : Matrix m n 𝕜) :
    IsStrictContractive A ↔ (1 - Aᴴ * A).PosDef :=
  Iff.rfl

/-- An `m × n` matrix is strictly contractive if and only if its Euclidean operator norm is
strictly less than `1`. -/
theorem isStrictContractive_iff_opNorm_lt_one [Fintype n] (A : Matrix m n 𝕜) :
    IsStrictContractive A ↔ ‖A‖ < 1 := by
  rw [isStrictContractive_def]
  let hG := isHermitian_conjTranspose_mul_self A
  have hdiag : (1 - Aᴴ * A).PosDef ↔ ∀ j : n, hG.eigenvalues j < 1 := by
    simpa using hG.posDef_one_sub_smul_iff (1 : ℝ)
  rw [hdiag]
  by_cases hn : Nonempty n
  · have h0 : ‖A‖ ^ 2 = hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self A
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    constructor
    · intro h
      have hlt0 : hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < 1 := by
        have h1 := h (e ⟨0, Fintype.card_pos⟩)
        have he : hG.eigenvalues (e ⟨0, Fintype.card_pos⟩) =
            hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
          simp [IsHermitian.eigenvalues, e]
        linarith
      nlinarith [norm_nonneg A]
    · intro h j
      have hsq : ‖A‖ ^ 2 < 1 := by nlinarith [norm_nonneg A]
      have hj : hG.eigenvalues j ≤ hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
        simpa [IsHermitian.eigenvalues, e] using
          hG.eigenvalues₀_antitone (Fin.zero_le (e.symm j))
      linarith
  · have hempty : IsEmpty n := not_nonempty_iff.mp hn
    have hzero : A = 0 := Subsingleton.elim A 0
    simp [hzero]

/-- Taking the conjugate transpose preserves strict contractivity. -/
@[simp]
theorem isStrictContractive_conjTranspose_iff [DecidableEq m] [Fintype n] (A : Matrix m n 𝕜) :
    IsStrictContractive Aᴴ ↔ IsStrictContractive A := by
  rw [isStrictContractive_iff_opNorm_lt_one, isStrictContractive_iff_opNorm_lt_one,
    l2_opNorm_conjTranspose]

/-- Every strictly contractive matrix is contractive. -/
theorem IsStrictContractive.isContractive {A : Matrix m n 𝕜} (hA : IsStrictContractive A) :
    IsContractive A :=
  hA.posSemidef

/-- Every eigenvalue of `Aᴴ * A` for a strictly contractive matrix `A` is strictly less than
`1`. -/
theorem IsStrictContractive.one_sub_eigenvalues₀_pos [Fintype n] {A : Matrix m n 𝕜}
    (hA : IsStrictContractive A) (j : Fin (Fintype.card n)) :
    0 < 1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ j := by
  have hn : Nonempty n := ⟨(Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) j⟩
  have hnorm : ‖A‖ < 1 := (isStrictContractive_iff_opNorm_lt_one A).mp hA
  have h0 : ‖A‖ ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ :=
    l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self A
  have hant : (isHermitian_conjTranspose_mul_self A).eigenvalues₀ j ≤
      (isHermitian_conjTranspose_mul_self A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    (isHermitian_conjTranspose_mul_self A).eigenvalues₀_antitone (Fin.zero_le j)
  nlinarith [norm_nonneg A]

/-- If `A` is strictly contractive, then `1 - Aᴴ * A` is invertible. -/
theorem IsStrictContractive.isUnit_one_sub_conjTranspose_mul_self [Fintype n]
    {A : Matrix m n 𝕜} (hA : IsStrictContractive A) :
    IsUnit (1 - Aᴴ * A) :=
  hA.isUnit

/-- If `A` is strictly contractive, then `1 - A * Aᴴ` is positive definite. -/
theorem IsStrictContractive.one_sub_mul_conjTranspose_self_posDef [DecidableEq m] [Fintype n]
    {A : Matrix m n 𝕜} (hA : IsStrictContractive A) :
    (1 - A * Aᴴ).PosDef := by
  have hA' : IsStrictContractive Aᴴ := (isStrictContractive_conjTranspose_iff A).mpr hA
  rw [isStrictContractive_def, conjTranspose_conjTranspose] at hA'
  exact hA'

/-- If `A` is strictly contractive, then `1 - A * Aᴴ` is invertible. -/
theorem IsStrictContractive.isUnit_one_sub_mul_conjTranspose_self [DecidableEq m] [Fintype n]
    {A : Matrix m n 𝕜} (hA : IsStrictContractive A) :
    IsUnit (1 - A * Aᴴ) :=
  hA.one_sub_mul_conjTranspose_self_posDef.isUnit

end Contractive

section SingularValues

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The `j`-th singular value `\sigma_{j+1}(A)` of an `m × n` matrix `A`, defined as the
square root of the `j`-th decreasing eigenvalue of `Aᴴ * A`. -/
@[expose]
noncomputable def singularValue₀ (A : Matrix m n 𝕜) (j : Fin (Fintype.card n)) : ℝ :=
  √((isHermitian_conjTranspose_mul_self A).eigenvalues₀ j)

/-- Unapplied definition of `singularValue₀`. -/
theorem singularValue₀_def (A : Matrix m n 𝕜) :
    singularValue₀ A = fun j ↦ √((isHermitian_conjTranspose_mul_self A).eigenvalues₀ j) :=
  rfl

/-- Evaluation of `singularValue₀` at index `j`. -/
@[simp]
theorem singularValue₀_apply (A : Matrix m n 𝕜) (j : Fin (Fintype.card n)) :
    singularValue₀ A j = √((isHermitian_conjTranspose_mul_self A).eigenvalues₀ j) :=
  rfl

/-- Every singular value is nonnegative. -/
theorem singularValue₀_nonneg (A : Matrix m n 𝕜) (j : Fin (Fintype.card n)) :
    0 ≤ singularValue₀ A j :=
  Real.sqrt_nonneg _

/-- Singular values are arranged in nonincreasing order. -/
theorem singularValue₀_antitone (A : Matrix m n 𝕜) :
    Antitone (singularValue₀ A) := fun _ _ hij ↦
  Real.sqrt_le_sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues₀_antitone hij)

/-- The square of the `j`-th singular value equals the `j`-th decreasing eigenvalue of `Aᴴ * A`. -/
theorem singularValue₀_sq (A : Matrix m n 𝕜) (j : Fin (Fintype.card n)) :
    singularValue₀ A j ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues₀ j :=
  Real.sq_sqrt (Matrix.PosSemidef.eigenvalues₀_nonneg (posSemidef_conjTranspose_mul_self A) j)

/-- `singularValue₀ A j` agrees with `(toEuclideanLin A).singularValues j`. -/
theorem singularValue₀_eq_linearMap_singularValues (A : Matrix m n 𝕜)
    (j : Fin (Fintype.card n)) :
    singularValue₀ A j = (toEuclideanLin A).singularValues j := by
  classical
  rw [singularValue₀_apply,
    (toEuclideanLin A).singularValues_fin finrank_euclideanSpace j]
  congr 2
  have hadj : (Aᴴ * A).toEuclideanLin =
      LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A := by
    ext v : 1
    rw [LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint]
    apply WithLp.ofLp_injective 2
    simp [toLpLin_apply, mulVec_mulVec]
  have hsymm :
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self A)).eigenvalues
        finrank_euclideanSpace =
      (toEuclideanLin A).isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace := by
    congr 1
  exact congr_fun hsymm j

/-- For a square matrix `A`, `Aᴴ` and `A` have the same singular values. -/
theorem singularValue₀_conjTranspose (A : Matrix n n 𝕜) (j : Fin (Fintype.card n)) :
    singularValue₀ Aᴴ j = singularValue₀ A j := by
  rw [singularValue₀_eq_linearMap_singularValues, singularValue₀_eq_linearMap_singularValues,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- The product of the singular values of a square matrix equals `‖A.det‖`. -/
theorem prod_singularValue₀_eq_norm_det (A : Matrix n n 𝕜) :
    ∏ j : Fin (Fintype.card n), singularValue₀ A j = ‖A.det‖ := by
  have hsq : (∏ j : Fin (Fintype.card n), singularValue₀ A j) ^ 2 = ‖A.det‖ ^ 2 := by
    rw [← Finset.prod_pow]
    simp_rw [singularValue₀_sq]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have hprod : ∏ j : Fin (Fintype.card n),
        (isHermitian_conjTranspose_mul_self A).eigenvalues₀ j =
        ∏ i : n, (isHermitian_conjTranspose_mul_self A).eigenvalues i := by
      refine Fintype.prod_equiv e _ _ fun j ↦ ?_
      simp [IsHermitian.eigenvalues, e]
    rw [hprod]
    have hdet : ((∏ i : n, (isHermitian_conjTranspose_mul_self A).eigenvalues i : ℝ) : 𝕜) =
        (Aᴴ * A).det := by
      rw [RCLike.ofReal_prod, ← (isHermitian_conjTranspose_mul_self A).det_eq_prod_eigenvalues]
    have hdet' : (Aᴴ * A).det = ((‖A.det‖ ^ 2 : ℝ) : 𝕜) := by
      rw [det_mul, det_conjTranspose, mul_comm, RCLike.star_def,
        RCLike.mul_conj, RCLike.ofReal_pow]
    have hcast : ((∏ i : n, (isHermitian_conjTranspose_mul_self A).eigenvalues i : ℝ) : 𝕜) =
        ((‖A.det‖ ^ 2 : ℝ) : 𝕜) := hdet.trans hdet'
    exact_mod_cast hcast
  exact (sq_eq_sq₀ (Finset.prod_nonneg fun j _ ↦ singularValue₀_nonneg A j) (norm_nonneg _)).mp hsq

/-- The square of the product of the singular values of a square matrix equals `‖A.det‖ ^ 2`. -/
theorem prod_singularValue₀_sq_eq_norm_det_sq (A : Matrix n n 𝕜) :
    (∏ j : Fin (Fintype.card n), singularValue₀ A j) ^ 2 = ‖A.det‖ ^ 2 := by
  rw [prod_singularValue₀_eq_norm_det]

end SingularValues

/-- Canonical cast from `Fin n` to `Fin (Fintype.card (Fin n))` for indexing `eigenvalues₀`. -/
abbrev finIdx {n : ℕ} (j : Fin n) : Fin (Fintype.card (Fin n)) :=
  Fin.cast (Fintype.card_fin n).symm j

@[simp]
lemma finIdx_val {n : ℕ} (j : Fin n) : (finIdx j : ℕ) = j := rfl

end Papers.arxiv_2103_06174
