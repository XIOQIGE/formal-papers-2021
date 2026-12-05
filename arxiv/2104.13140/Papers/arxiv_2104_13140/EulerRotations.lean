module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanti V. Mardia, Stuart Barber, Philippa M.
   Burdett, John T. Kent, Thomas Hamelryck, "Mixture models for spherical data with applications
   to protein bioinformatics", arXiv:2104.13140, https://arxiv.org/abs/2104.13140. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Euler ZYZ Rotations on SO(3) and Matrix Derivatives

Formalization of the Euler ZYZ rotation parameterization `Γ = R_φ R_η R_ω` of `3 × 3`
orientation matrices in `SO(3, ℝ)` and its analytic partial derivatives from Mardia, Barber,
Burdett, Kent, and Hamelryck (*Mixture models for spherical data with applications to protein
bioinformatics*, `arXiv:2104.13140`, §§2.1, 2.3).

## Main declarations

* `Papers.arxiv_2104_13140.rotZ`, `Papers.arxiv_2104_13140.rotY`: elementary `z`-axis and
  `y`-axis rotation matrices in `Matrix (Fin 3) (Fin 3) ℝ`, together with algebraic identities,
  orthogonal and special orthogonal group membership, and bundled elements `rotZSO`, `rotYSO`.
* `Papers.arxiv_2104_13140.eulerMatrix`, `Papers.arxiv_2104_13140.eulerSO`,
  `Papers.arxiv_2104_13140.eulerOrthogonal`: Euler ZYZ product `rotZ φ * rotY η * rotZ ω`,
  explicit entries (`eulerMatrix_apply`) and columns (`eulerMatrix_col_zero`,
  `eulerMatrix_col_one`, `eulerMatrix_col_two`), frame reconstruction via
  `TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame`, and surjectivity onto
  `Matrix.specialOrthogonalGroup (Fin 3) ℝ` (`exists_eulerMatrix_eq_of_mem_specialOrthogonalGroup`)
  with `η ∈ Set.Icc 0 Real.pi`.
* `Papers.arxiv_2104_13140.rotZDeriv`, `Papers.arxiv_2104_13140.rotYDeriv`: analytic
  derivative matrices and `HasDerivAt` / `deriv` theorems for `rotZ`, `rotY`, and `eulerMatrix`
  (as matrices, entries, and columns) with respect to `φ`, `η`, and `ω`.
* `Papers.arxiv_2104_13140.paperEulerColTwo`,
  `Papers.arxiv_2104_13140.eulerMatrix_col_two_ne_paperEulerColTwo`,
  `Papers.arxiv_2104_13140.paperRotZDeriv`,
  `Papers.arxiv_2104_13140.deriv_eulerMatrix_phi_ne_paperRotZDeriv`:
  disproof witnesses for the compiled-source discrepancies in Eq. (4) and `R'_φ`.

## Source correspondence

* `d23-for-arxiv.tex`, §2.1 (Eq. (3), Eq. (4), lines 276–306):
  - `rotZ`, `rotY`, `eulerMatrix`, `eulerMatrix_col_zero`, `eulerMatrix_col_one`,
    `eulerMatrix_col_two`, `exists_eulerMatrix_eq_of_mem_specialOrthogonalGroup`.
* `d23-for-arxiv.tex`, §2.3 (lines 432–445):
  - `rotZDeriv`, `rotYDeriv`, `hasDerivAt_rotZ`, `hasDerivAt_rotY`, `hasDerivAt_eulerMatrix_phi`,
    `hasDerivAt_eulerMatrix_eta`, `hasDerivAt_eulerMatrix_omega`.

## Formalization notes

* In Eq. (4) (lines 300–304 of `d23-for-arxiv.tex`), the third column of
  `Γ = R_φ R_η R_ω` is written as `[sin η sin φ, sin η cos φ, cos η]ᵀ`, swapping `sin φ` and
  `cos φ` in `γ₁₃` and `γ₂₃`. Direct expansion of `R_φ R_η R_ω` yields
  `[sin η cos φ, sin η sin φ, cos η]ᵀ` (`eulerMatrix_col_two`), and
  `eulerMatrix_col_two_ne_paperEulerColTwo` exhibits the discrepancy at `(φ, η, ω) = (0, π/2, 0)`.
* In §2.3 (lines 437–441 of `d23-for-arxiv.tex`), the derivative matrix `R'_φ` is printed with
  `(3, 3)` entry `1` rather than `0`. Differentiating the constant `1` entry yields `0`
  (`rotZDeriv`, `hasDerivAt_rotZ`), and `deriv_eulerMatrix_phi_ne_paperRotZDeriv` exhibits the
  discrepancy at `(φ, η, ω) = (0, 0, 0)`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2104_13140

/-! ### Elementary Rotation Matrices -/

/-- Elementary `3 × 3` rotation matrix around the `z`-axis through angle `θ`. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ
    | 2, 2 => 1
    | _, _ => 0

/-- Definitional unfolding of `rotZ`. -/
theorem rotZ_def (θ : ℝ) :
    rotZ θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos θ
      | 0, 1 => -Real.sin θ
      | 1, 0 => Real.sin θ
      | 1, 1 => Real.cos θ
      | 2, 2 => 1
      | _, _ => 0 :=
  rfl

/-- Elementary `3 × 3` rotation matrix around the `y`-axis through angle `η`. -/
noncomputable def rotY (η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos η
    | 0, 2 => Real.sin η
    | 1, 1 => 1
    | 2, 0 => -Real.sin η
    | 2, 2 => Real.cos η
    | _, _ => 0

/-- Definitional unfolding of `rotY`. -/
theorem rotY_def (η : ℝ) :
    rotY η = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos η
      | 0, 2 => Real.sin η
      | 1, 1 => 1
      | 2, 0 => -Real.sin η
      | 2, 2 => Real.cos η
      | _, _ => 0 :=
  rfl

@[simp, grind =] theorem rotZ_apply_zero_zero (θ : ℝ) : rotZ θ 0 0 = Real.cos θ := rfl
@[simp, grind =] theorem rotZ_apply_zero_one (θ : ℝ) : rotZ θ 0 1 = -Real.sin θ := rfl
@[simp, grind =] theorem rotZ_apply_zero_two (θ : ℝ) : rotZ θ 0 2 = 0 := rfl
@[simp, grind =] theorem rotZ_apply_one_zero (θ : ℝ) : rotZ θ 1 0 = Real.sin θ := rfl
@[simp, grind =] theorem rotZ_apply_one_one (θ : ℝ) : rotZ θ 1 1 = Real.cos θ := rfl
@[simp, grind =] theorem rotZ_apply_one_two (θ : ℝ) : rotZ θ 1 2 = 0 := rfl
@[simp, grind =] theorem rotZ_apply_two_zero (θ : ℝ) : rotZ θ 2 0 = 0 := rfl
@[simp, grind =] theorem rotZ_apply_two_one (θ : ℝ) : rotZ θ 2 1 = 0 := rfl
@[simp, grind =] theorem rotZ_apply_two_two (θ : ℝ) : rotZ θ 2 2 = 1 := rfl

@[simp, grind =] theorem rotY_apply_zero_zero (η : ℝ) : rotY η 0 0 = Real.cos η := rfl
@[simp, grind =] theorem rotY_apply_zero_one (η : ℝ) : rotY η 0 1 = 0 := rfl
@[simp, grind =] theorem rotY_apply_zero_two (η : ℝ) : rotY η 0 2 = Real.sin η := rfl
@[simp, grind =] theorem rotY_apply_one_zero (η : ℝ) : rotY η 1 0 = 0 := rfl
@[simp, grind =] theorem rotY_apply_one_one (η : ℝ) : rotY η 1 1 = 1 := rfl
@[simp, grind =] theorem rotY_apply_one_two (η : ℝ) : rotY η 1 2 = 0 := rfl
@[simp, grind =] theorem rotY_apply_two_zero (η : ℝ) : rotY η 2 0 = -Real.sin η := rfl
@[simp, grind =] theorem rotY_apply_two_one (η : ℝ) : rotY η 2 1 = 0 := rfl
@[simp, grind =] theorem rotY_apply_two_two (η : ℝ) : rotY η 2 2 = Real.cos η := rfl

/-- Rotation around the `z`-axis by `0` is the identity matrix. -/
@[simp, grind =]
theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Rotation around the `y`-axis by `0` is the identity matrix. -/
@[simp, grind =]
theorem rotY_zero : rotY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `z`-axis rotations are additive in the angle parameter. -/
theorem rotZ_add (θ₁ θ₂ : ℝ) : rotZ (θ₁ + θ₂) = rotZ θ₁ * rotZ θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

/-- `y`-axis rotations are additive in the angle parameter. -/
theorem rotY_add (η₁ η₂ : ℝ) : rotY (η₁ + η₂) = rotY η₁ * rotY η₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

/-- The transpose of `rotZ θ` is `rotZ (-θ)`. -/
@[simp, grind =]
theorem transpose_rotZ (θ : ℝ) : (rotZ θ)ᵀ = rotZ (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]

/-- The transpose of `rotY η` is `rotY (-η)`. -/
@[simp, grind =]
theorem transpose_rotY (η : ℝ) : (rotY η)ᵀ = rotY (-η) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]

/-- Negating the angle of `rotZ` takes the transpose. -/
theorem rotZ_neg (θ : ℝ) : rotZ (-θ) = (rotZ θ)ᵀ :=
  (transpose_rotZ θ).symm

/-- Negating the angle of `rotY` takes the transpose. -/
theorem rotY_neg (η : ℝ) : rotY (-η) = (rotY η)ᵀ :=
  (transpose_rotY η).symm

/-- The determinant of `rotZ θ` is `1`. -/
@[simp, grind =]
theorem det_rotZ (θ : ℝ) : (rotZ θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [Fin.isValue, rotZ_apply_zero_zero, rotZ_apply_one_one, rotZ_apply_two_two,
    rotZ_apply_one_two, rotZ_apply_two_one, rotZ_apply_zero_one, rotZ_apply_one_zero,
    rotZ_apply_two_zero, rotZ_apply_zero_two]
  linear_combination Real.sin_sq_add_cos_sq θ

/-- The determinant of `rotY η` is `1`. -/
@[simp, grind =]
theorem det_rotY (η : ℝ) : (rotY η).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [Fin.isValue, rotY_apply_zero_zero, rotY_apply_one_one, rotY_apply_two_two,
    rotY_apply_one_two, rotY_apply_two_one, rotY_apply_zero_one, rotY_apply_one_zero,
    rotY_apply_two_zero, rotY_apply_zero_two]
  linear_combination Real.sin_sq_add_cos_sq η

/-- Every `rotZ θ` belongs to the orthogonal group `O(3, ℝ)`. -/
theorem rotZ_mem_orthogonalGroup (θ : ℝ) : rotZ θ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, transpose_rotZ, ← rotZ_add, add_neg_cancel, rotZ_zero]

/-- Every `rotY η` belongs to the orthogonal group `O(3, ℝ)`. -/
theorem rotY_mem_orthogonalGroup (η : ℝ) : rotY η ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, transpose_rotY, ← rotY_add, add_neg_cancel, rotY_zero]

/-- Every `rotZ θ` belongs to the special orthogonal group `SO(3, ℝ)`. -/
theorem rotZ_mem_specialOrthogonalGroup (θ : ℝ) :
    rotZ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotZ_mem_orthogonalGroup θ, det_rotZ θ⟩

/-- Every `rotY η` belongs to the special orthogonal group `SO(3, ℝ)`. -/
theorem rotY_mem_specialOrthogonalGroup (η : ℝ) :
    rotY η ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotY_mem_orthogonalGroup η, det_rotY η⟩

/-- Bundled element of `SO(3, ℝ)` given by `rotZ θ`. -/
noncomputable def rotZSO (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotZ θ, rotZ_mem_specialOrthogonalGroup θ⟩

/-- Bundled element of `SO(3, ℝ)` given by `rotY η`. -/
noncomputable def rotYSO (η : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotY η, rotY_mem_specialOrthogonalGroup η⟩

@[simp, grind =]
theorem coe_rotZSO (θ : ℝ) : (rotZSO θ : Matrix (Fin 3) (Fin 3) ℝ) = rotZ θ :=
  rfl

@[simp, grind =]
theorem coe_rotYSO (η : ℝ) : (rotYSO η : Matrix (Fin 3) (Fin 3) ℝ) = rotY η :=
  rfl

@[simp, grind =]
theorem rotZSO_zero : rotZSO 0 = 1 :=
  Subtype.ext rotZ_zero

@[simp, grind =]
theorem rotYSO_zero : rotYSO 0 = 1 :=
  Subtype.ext rotY_zero

/-- `rotZSO` is additive in the rotation angle. -/
theorem rotZSO_add (θ₁ θ₂ : ℝ) : rotZSO (θ₁ + θ₂) = rotZSO θ₁ * rotZSO θ₂ :=
  Subtype.ext (rotZ_add θ₁ θ₂)

/-- `rotYSO` is additive in the rotation angle. -/
theorem rotYSO_add (η₁ η₂ : ℝ) : rotYSO (η₁ + η₂) = rotYSO η₁ * rotYSO η₂ :=
  Subtype.ext (rotY_add η₁ η₂)

@[simp, grind =]
theorem rotZSO_neg (θ : ℝ) : rotZSO (-θ) = (rotZSO θ)⁻¹ := by
  ext i j
  change rotZ (-θ) i j = (rotZ θ)ᵀ i j
  rw [rotZ_neg]

@[simp, grind =]
theorem rotYSO_neg (η : ℝ) : rotYSO (-η) = (rotYSO η)⁻¹ := by
  ext i j
  change rotY (-η) i j = (rotY η)ᵀ i j
  rw [rotY_neg]

/-! ### Euler ZYZ Factorization and Surjectivity onto SO(3, ℝ) -/

/-- Euler ZYZ orientation matrix `Γ = R_φ R_η R_ω`. -/
noncomputable def eulerMatrix (φ η ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotZ φ * rotY η * rotZ ω

/-- Definitional unfolding of `eulerMatrix`. -/
theorem eulerMatrix_def (φ η ω : ℝ) : eulerMatrix φ η ω = rotZ φ * rotY η * rotZ ω :=
  rfl

/-- Every `eulerMatrix φ η ω` belongs to `O(3, ℝ)`. -/
theorem eulerMatrix_mem_orthogonalGroup (φ η ω : ℝ) :
    eulerMatrix φ η ω ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (rotZ_mem_orthogonalGroup φ) (rotY_mem_orthogonalGroup η))
    (rotZ_mem_orthogonalGroup ω)

/-- Every `eulerMatrix φ η ω` belongs to `SO(3, ℝ)`. -/
theorem eulerMatrix_mem_specialOrthogonalGroup (φ η ω : ℝ) :
    eulerMatrix φ η ω ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (rotZ_mem_specialOrthogonalGroup φ) (rotY_mem_specialOrthogonalGroup η))
    (rotZ_mem_specialOrthogonalGroup ω)

/-- The determinant of `eulerMatrix φ η ω` is `1`. -/
@[simp, grind =]
theorem det_eulerMatrix (φ η ω : ℝ) : (eulerMatrix φ η ω).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (eulerMatrix_mem_specialOrthogonalGroup φ η ω)).2

/-- The transpose of `eulerMatrix φ η ω` reverses the Euler angles and negates them. -/
@[simp, grind =]
theorem transpose_eulerMatrix (φ η ω : ℝ) :
    (eulerMatrix φ η ω)ᵀ = eulerMatrix (-ω) (-η) (-φ) := by
  simp [eulerMatrix_def, Matrix.mul_assoc]

/-- Bundled element of `O(3, ℝ)` given by `eulerMatrix φ η ω`. -/
noncomputable def eulerOrthogonal (φ η ω : ℝ) : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨eulerMatrix φ η ω, eulerMatrix_mem_orthogonalGroup φ η ω⟩

/-- Bundled element of `SO(3, ℝ)` given by `eulerMatrix φ η ω`. -/
noncomputable def eulerSO (φ η ω : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨eulerMatrix φ η ω, eulerMatrix_mem_specialOrthogonalGroup φ η ω⟩

@[simp, grind =]
theorem coe_eulerOrthogonal (φ η ω : ℝ) :
    (eulerOrthogonal φ η ω : Matrix (Fin 3) (Fin 3) ℝ) = eulerMatrix φ η ω :=
  rfl

@[simp, grind =]
theorem coe_eulerSO (φ η ω : ℝ) :
    (eulerSO φ η ω : Matrix (Fin 3) (Fin 3) ℝ) = eulerMatrix φ η ω :=
  rfl

/-- Evaluating `eulerMatrix` at `(0, 0, 0)` yields the identity matrix. -/
@[simp, grind =]
theorem eulerMatrix_zero : eulerMatrix 0 0 0 = 1 := by
  simp [eulerMatrix_def]

/-- Evaluating `eulerSO` at `(0, 0, 0)` yields the identity in `SO(3, ℝ)`. -/
@[simp, grind =]
theorem eulerSO_zero : eulerSO 0 0 0 = 1 :=
  Subtype.ext eulerMatrix_zero

/-- Explicit entrywise formula for `eulerMatrix φ η ω`. -/
theorem eulerMatrix_apply (φ η ω : ℝ) (i j : Fin 3) :
    eulerMatrix φ η ω i j = match i, j with
      | 0, 0 => Real.cos φ * Real.cos η * Real.cos ω - Real.sin φ * Real.sin ω
      | 0, 1 => -(Real.cos φ * Real.cos η * Real.sin ω) - Real.sin φ * Real.cos ω
      | 0, 2 => Real.sin η * Real.cos φ
      | 1, 0 => Real.sin φ * Real.cos η * Real.cos ω + Real.cos φ * Real.sin ω
      | 1, 1 => -(Real.sin φ * Real.cos η * Real.sin ω) + Real.cos φ * Real.cos ω
      | 1, 2 => Real.sin η * Real.sin φ
      | 2, 0 => -(Real.sin η * Real.cos ω)
      | 2, 1 => Real.sin η * Real.sin ω
      | 2, 2 => Real.cos η := by
  fin_cases i <;> fin_cases j <;>
    simp [eulerMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- Explicit formula for the first column `γ_{(1)}` of `eulerMatrix φ η ω`. -/
@[simp, grind =]
theorem eulerMatrix_col_zero (φ η ω : ℝ) :
    (eulerMatrix φ η ω).col 0 =
      ![Real.cos φ * Real.cos η * Real.cos ω - Real.sin φ * Real.sin ω,
        Real.sin φ * Real.cos η * Real.cos ω + Real.cos φ * Real.sin ω,
        -(Real.sin η * Real.cos ω)] := by
  ext i
  fin_cases i <;> simp [Matrix.col_apply, eulerMatrix_apply]

/-- Explicit formula for the second column `γ_{(2)}` of `eulerMatrix φ η ω`. -/
@[simp, grind =]
theorem eulerMatrix_col_one (φ η ω : ℝ) :
    (eulerMatrix φ η ω).col 1 =
      ![-(Real.cos φ * Real.cos η * Real.sin ω) - Real.sin φ * Real.cos ω,
        -(Real.sin φ * Real.cos η * Real.sin ω) + Real.cos φ * Real.cos ω,
        Real.sin η * Real.sin ω] := by
  ext i
  fin_cases i <;> simp [Matrix.col_apply, eulerMatrix_apply]

/-- Exact formula for the third column `γ_{(3)}` of `eulerMatrix φ η ω` (repaired
Eq. (4)). -/
@[simp, grind =]
theorem eulerMatrix_col_two (φ η ω : ℝ) :
    (eulerMatrix φ η ω).col 2 =
      ![Real.sin η * Real.cos φ, Real.sin η * Real.sin φ, Real.cos η] := by
  ext i
  fin_cases i <;> simp [Matrix.col_apply, eulerMatrix_apply]

/-- Frame reconstruction: `eulerMatrix φ η ω` equals `ofFrame` applied to its first two
columns. -/
theorem ofFrame_eulerMatrix_col_zero_col_one (φ η ω : ℝ) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
        ((eulerMatrix φ η ω).col 0) ((eulerMatrix φ η ω).col 1) =
      eulerMatrix φ η ω :=
  TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero_col_one
    (eulerMatrix_mem_specialOrthogonalGroup φ η ω)

/-- The columns of `eulerMatrix φ η ω` are unit vectors for the dot product. -/
@[simp, grind =]
theorem eulerMatrix_col_dot_self (φ η ω : ℝ) (j : Fin 3) :
    (eulerMatrix φ η ω).col j ⬝ᵥ (eulerMatrix φ η ω).col j = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp (eulerMatrix_mem_specialOrthogonalGroup φ η ω)).1
  have hjj := congrFun₂ h j j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.col_apply,
    Matrix.one_apply_eq] using hjj

/-- Distinct columns of `eulerMatrix φ η ω` are orthogonal. -/
theorem eulerMatrix_col_dot_of_ne (φ η ω : ℝ) {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂) :
    (eulerMatrix φ η ω).col j₁ ⬝ᵥ (eulerMatrix φ η ω).col j₂ = 0 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp (eulerMatrix_mem_specialOrthogonalGroup φ η ω)).1
  have hj12 := congrFun₂ h j₁ j₂
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.col_apply,
    Matrix.one_apply_ne hj] using hj12

/-- The third column of `eulerMatrix φ η ω` is the cross product of the first two columns. -/
theorem eulerMatrix_col_zero_cross_col_one (φ η ω : ℝ) :
    (eulerMatrix φ η ω).col 0 ⨯₃ (eulerMatrix φ η ω).col 1 = (eulerMatrix φ η ω).col 2 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.col 2)
    (ofFrame_eulerMatrix_col_zero_col_one φ η ω)
  simpa using h

private lemma exists_cos_sin_eq {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hs : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases h0 : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
    rwa [abs_of_nonneg h0] at hs
  · refine ⟨-Real.arccos c, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hc1 hc2]
    · rw [Real.sin_neg, hs, abs_of_neg (lt_of_not_ge h0), neg_neg]

private lemma rotZ_mul_rotY_col_two (φ η : ℝ) :
    (rotZ φ * rotY η).col 2 = ![Real.sin η * Real.cos φ, Real.sin η * Real.sin φ, Real.cos η] := by
  simpa [eulerMatrix_def] using eulerMatrix_col_two φ η 0

/-- Any matrix `B ∈ SO(3, ℝ)` whose third column is `[0, 0, 1]ᵀ` is a z-axis rotation `rotZ ω`. -/
theorem exists_rotZ_eq_of_col_two {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hcol : B.col 2 = ![0, 0, 1]) :
    ∃ ω : ℝ, rotZ ω = B := by
  obtain ⟨hB_orth, hB_det⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hB
  have hBBt : B * Bᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hB_orth
  have hBtB : Bᵀ * B = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hB_orth
  have hb02 : B 0 2 = 0 := by simpa [Matrix.col_apply] using congrFun hcol 0
  have hb12 : B 1 2 = 0 := by simpa [Matrix.col_apply] using congrFun hcol 1
  have hb22 : B 2 2 = 1 := by simpa [Matrix.col_apply] using congrFun hcol 2
  have hrow2 : B 2 0 ^ 2 + B 2 1 ^ 2 + B 2 2 ^ 2 = 1 := by
    have h22 := congrFun₂ hBBt 2 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h22
  have hb20 : B 2 0 = 0 := by nlinarith [sq_nonneg (B 2 0), sq_nonneg (B 2 1)]
  have hb21 : B 2 1 = 0 := by nlinarith [sq_nonneg (B 2 0), sq_nonneg (B 2 1)]
  have h00 : B 0 0 ^ 2 + B 1 0 ^ 2 = 1 := by
    have hcol0 := congrFun₂ hBtB 0 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
      hb20, mul_zero, add_zero] at hcol0
    nlinarith
  have h11 : B 0 1 ^ 2 + B 1 1 ^ 2 = 1 := by
    have hcol1 := congrFun₂ hBtB 1 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
      hb21, mul_zero, add_zero] at hcol1
    nlinarith
  have hdet2 : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    rw [Matrix.det_fin_three] at hB_det
    simpa [hb02, hb12, hb20, hb21, hb22] using hB_det
  have hb01 : B 0 1 = -B 1 0 := by
    nlinarith [sq_nonneg (B 0 0 - B 1 1), sq_nonneg (B 0 1 + B 1 0)]
  have hb11 : B 1 1 = B 0 0 := by
    nlinarith [sq_nonneg (B 0 0 - B 1 1), sq_nonneg (B 0 1 + B 1 0)]
  obtain ⟨ω, hcos, hsin⟩ := exists_cos_sin_eq h00
  refine ⟨ω, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hcos, hsin, hb01, hb11, hb02, hb12, hb20, hb21, hb22]

/-- **Surjectivity of Euler ZYZ angles onto `SO(3, ℝ)`**: every orientation matrix `Γ ∈ SO(3, ℝ)`
admits Euler angles `(φ, η, ω)` with `η ∈ [0, π]` such that `eulerMatrix φ η ω = Γ`. -/
theorem exists_eulerMatrix_eq_of_mem_specialOrthogonalGroup {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hΓ : Γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ φ η ω : ℝ, η ∈ Set.Icc 0 Real.pi ∧ eulerMatrix φ η ω = Γ := by
  have hΓt : Γᵀ * Γ = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hΓ).1
  have hcol2 : Γ 0 2 ^ 2 + Γ 1 2 ^ 2 + Γ 2 2 ^ 2 = 1 := by
    have h22 := congrFun₂ hΓt 2 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq] at h22
    nlinarith
  have hz1 : -1 ≤ Γ 2 2 := by nlinarith [sq_nonneg (Γ 0 2), sq_nonneg (Γ 1 2)]
  have hz2 : Γ 2 2 ≤ 1 := by nlinarith [sq_nonneg (Γ 0 2), sq_nonneg (Γ 1 2)]
  let η : ℝ := Real.arccos (Γ 2 2)
  have hη : η ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosη : Real.cos η = Γ 2 2 := Real.cos_arccos hz1 hz2
  have hsinη : Real.sin η = Real.sqrt (Γ 0 2 ^ 2 + Γ 1 2 ^ 2) := by
    rw [Real.sin_arccos, show 1 - Γ 2 2 ^ 2 = Γ 0 2 ^ 2 + Γ 1 2 ^ 2 by linarith]
  have hxy : ∃ φ : ℝ, Real.sin η * Real.cos φ = Γ 0 2 ∧ Real.sin η * Real.sin φ = Γ 1 2 := by
    by_cases hr : Γ 0 2 ^ 2 + Γ 1 2 ^ 2 = 0
    · have hx0 : Γ 0 2 = 0 := by nlinarith [sq_nonneg (Γ 0 2), sq_nonneg (Γ 1 2)]
      have hy0 : Γ 1 2 = 0 := by nlinarith [sq_nonneg (Γ 0 2), sq_nonneg (Γ 1 2)]
      refine ⟨0, ?_, ?_⟩ <;> simp [hsinη, hx0, hy0]
    · have hrpos : 0 < Γ 0 2 ^ 2 + Γ 1 2 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hr)
      have hspos : 0 < Real.sin η := by rw [hsinη]; exact Real.sqrt_pos.mpr hrpos
      have hunit : (Γ 0 2 / Real.sin η) ^ 2 + (Γ 1 2 / Real.sin η) ^ 2 = 1 := by
        have hsq : Real.sin η ^ 2 = Γ 0 2 ^ 2 + Γ 1 2 ^ 2 := by
          rw [hsinη, Real.sq_sqrt hrpos.le]
        field_simp [hspos.ne']
        exact hsq.symm
      obtain ⟨φ, hcosφ, hsinφ⟩ := exists_cos_sin_eq hunit
      refine ⟨φ, ?_, ?_⟩
      · rw [hcosφ, mul_div_cancel₀ _ hspos.ne']
      · rw [hsinφ, mul_div_cancel₀ _ hspos.ne']
  obtain ⟨φ, hφx, hφy⟩ := hxy
  let A : Matrix (Fin 3) (Fin 3) ℝ := rotZ φ * rotY η
  have hA_mem : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (rotZ_mem_specialOrthogonalGroup φ) (rotY_mem_specialOrthogonalGroup η)
  have hAt_mem : Aᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    have hAt : Aᵀ = rotY (-η) * rotZ (-φ) := by simp [A, Matrix.transpose_mul]
    rw [hAt]
    exact Submonoid.mul_mem _ (rotY_mem_specialOrthogonalGroup (-η))
      (rotZ_mem_specialOrthogonalGroup (-φ))
  have hAAt : A * Aᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hA_mem).1
  have hAtA : Aᵀ * A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hA_mem).1
  have hA_col2 : A.col 2 = Γ.col 2 := by
    ext i
    have hcol := congrFun (rotZ_mul_rotY_col_two φ η) i
    fin_cases i
    · simpa [A, Matrix.col_apply] using hcol.trans hφx
    · simpa [A, Matrix.col_apply] using hcol.trans hφy
    · simpa [A, Matrix.col_apply] using hcol.trans hcosη
  let B : Matrix (Fin 3) (Fin 3) ℝ := Aᵀ * Γ
  have hB_mem : B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ hAt_mem hΓ
  have hB_col2 : B.col 2 = ![0, 0, 1] := by
    ext i
    have hcol_i : B i 2 = (Aᵀ * A) i 2 := by
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := congrFun hA_col2 k
      simp only [Matrix.col_apply] at hk
      rw [hk]
    fin_cases i <;>
      simpa [Matrix.col_apply, hAtA, Matrix.one_apply] using hcol_i
  obtain ⟨ω, hω⟩ := exists_rotZ_eq_of_col_two hB_mem hB_col2
  refine ⟨φ, η, ω, hη, ?_⟩
  calc
    eulerMatrix φ η ω = A * rotZ ω := rfl
    _ = A * (Aᵀ * Γ) := by rw [hω]
    _ = (A * Aᵀ) * Γ := (Matrix.mul_assoc A Aᵀ Γ).symm
    _ = Γ := by rw [hAAt, Matrix.one_mul]

/-! ### Analytic Matrix Derivatives -/

/-- Analytic derivative `R'_φ` of `rotZ φ`. -/
noncomputable def rotZDeriv (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -Real.sin φ
    | 0, 1 => -Real.cos φ
    | 1, 0 => Real.cos φ
    | 1, 1 => -Real.sin φ
    | _, _ => 0

/-- Definitional unfolding of `rotZDeriv`. -/
theorem rotZDeriv_def (φ : ℝ) :
    rotZDeriv φ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -Real.sin φ
      | 0, 1 => -Real.cos φ
      | 1, 0 => Real.cos φ
      | 1, 1 => -Real.sin φ
      | _, _ => 0 :=
  rfl

/-- Analytic derivative `R'_η` of `rotY η`. -/
noncomputable def rotYDeriv (η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -Real.sin η
    | 0, 2 => Real.cos η
    | 2, 0 => -Real.cos η
    | 2, 2 => -Real.sin η
    | _, _ => 0

/-- Definitional unfolding of `rotYDeriv`. -/
theorem rotYDeriv_def (η : ℝ) :
    rotYDeriv η = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -Real.sin η
      | 0, 2 => Real.cos η
      | 2, 0 => -Real.cos η
      | 2, 2 => -Real.sin η
      | _, _ => 0 :=
  rfl

@[simp, grind =] theorem rotZDeriv_apply_zero_zero (φ : ℝ) : rotZDeriv φ 0 0 = -Real.sin φ := rfl
@[simp, grind =] theorem rotZDeriv_apply_zero_one (φ : ℝ) : rotZDeriv φ 0 1 = -Real.cos φ := rfl
@[simp, grind =] theorem rotZDeriv_apply_zero_two (φ : ℝ) : rotZDeriv φ 0 2 = 0 := rfl
@[simp, grind =] theorem rotZDeriv_apply_one_zero (φ : ℝ) : rotZDeriv φ 1 0 = Real.cos φ := rfl
@[simp, grind =] theorem rotZDeriv_apply_one_one (φ : ℝ) : rotZDeriv φ 1 1 = -Real.sin φ := rfl
@[simp, grind =] theorem rotZDeriv_apply_one_two (φ : ℝ) : rotZDeriv φ 1 2 = 0 := rfl
@[simp, grind =] theorem rotZDeriv_apply_two_zero (φ : ℝ) : rotZDeriv φ 2 0 = 0 := rfl
@[simp, grind =] theorem rotZDeriv_apply_two_one (φ : ℝ) : rotZDeriv φ 2 1 = 0 := rfl
@[simp, grind =] theorem rotZDeriv_apply_two_two (φ : ℝ) : rotZDeriv φ 2 2 = 0 := rfl

@[simp, grind =] theorem rotYDeriv_apply_zero_zero (η : ℝ) : rotYDeriv η 0 0 = -Real.sin η := rfl
@[simp, grind =] theorem rotYDeriv_apply_zero_one (η : ℝ) : rotYDeriv η 0 1 = 0 := rfl
@[simp, grind =] theorem rotYDeriv_apply_zero_two (η : ℝ) : rotYDeriv η 0 2 = Real.cos η := rfl
@[simp, grind =] theorem rotYDeriv_apply_one_zero (η : ℝ) : rotYDeriv η 1 0 = 0 := rfl
@[simp, grind =] theorem rotYDeriv_apply_one_one (η : ℝ) : rotYDeriv η 1 1 = 0 := rfl
@[simp, grind =] theorem rotYDeriv_apply_one_two (η : ℝ) : rotYDeriv η 1 2 = 0 := rfl
@[simp, grind =] theorem rotYDeriv_apply_two_zero (η : ℝ) : rotYDeriv η 2 0 = -Real.cos η := rfl
@[simp, grind =] theorem rotYDeriv_apply_two_one (η : ℝ) : rotYDeriv η 2 1 = 0 := rfl
@[simp, grind =] theorem rotYDeriv_apply_two_two (η : ℝ) : rotYDeriv η 2 2 = -Real.sin η := rfl

private noncomputable def matrixOfCLM :
    (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun := Matrix.of
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_matrix fun _ _ ↦ continuous_id.matrix_elem _ _

private noncomputable def matrixEntryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_elem i j

private lemma hasDerivAt_matrix_of_entries {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f' : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ}
    (h : ∀ i j : Fin 3, HasDerivAt (fun t ↦ f t i j) (f' i j) x) :
    HasDerivAt f f' x := by
  have hpi : HasDerivAt (fun t (i j : Fin 3) ↦ f t i j) (fun i j ↦ f' i j) x :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j
  have hcomp := (matrixOfCLM.hasFDerivAt (x := fun i j ↦ f x i j)).comp x hpi.hasFDerivAt
  have hclm : matrixOfCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ fun i j ↦ f' i j) =
      ContinuousLinearMap.toSpanSingleton ℝ f' := by
    ext i j
    rfl
  rw [hclm] at hcomp
  exact hcomp

private lemma hasDerivAt_matrix_entry {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f' : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ} (h : HasDerivAt f f' x) (i j : Fin 3) :
    HasDerivAt (fun t ↦ f t i j) (f' i j) x := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at h ⊢
  have hlin := (matrixEntryCLM i j).isBigOTVS_fun_comp.trans_isLittleOTVS h
  refine hlin.congr_left fun p ↦ ?_
  simp only [map_sub, map_smul, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rfl

private lemma hasDerivAt_matrix_deriv {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f' : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ} (h : HasDerivAt f f' x) :
    deriv f x = f' := by
  have hfd : fderiv ℝ f x = ContinuousLinearMap.toSpanSingleton ℝ f' :=
    h.hasFDerivAt.fderiv
  have h1 := DFunLike.congr_fun hfd 1
  simpa [deriv] using h1

private lemma hasDerivAt_const_mul_matrix {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f' : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ A * f t) (A * f') x := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_matrix_entry hf k j).const_mul (A i k)

private lemma hasDerivAt_matrix_mul_const {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f' : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t * B) (f' * B) x := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_matrix_entry hf i k).mul_const (B k j)

/-- `rotZ` is differentiable everywhere with derivative `rotZDeriv φ`. -/
theorem hasDerivAt_rotZ (φ : ℝ) : HasDerivAt rotZ (rotZDeriv φ) φ := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
    Fin.reduceFinMk, rotZ_apply_zero_zero, rotZ_apply_zero_one, rotZ_apply_zero_two,
    rotZ_apply_one_zero, rotZ_apply_one_one, rotZ_apply_one_two, rotZ_apply_two_zero,
    rotZ_apply_two_one, rotZ_apply_two_two, rotZDeriv_apply_zero_zero, rotZDeriv_apply_zero_one,
    rotZDeriv_apply_zero_two, rotZDeriv_apply_one_zero, rotZDeriv_apply_one_one,
    rotZDeriv_apply_one_two, rotZDeriv_apply_two_zero, rotZDeriv_apply_two_one,
    rotZDeriv_apply_two_two]
  · exact Real.hasDerivAt_cos φ
  · exact (Real.hasDerivAt_sin φ).neg
  · exact hasDerivAt_const φ 0
  · exact Real.hasDerivAt_sin φ
  · exact Real.hasDerivAt_cos φ
  · exact hasDerivAt_const φ 0
  · exact hasDerivAt_const φ 0
  · exact hasDerivAt_const φ 0
  · exact hasDerivAt_const φ 1

/-- `rotY` is differentiable everywhere with derivative `rotYDeriv η`. -/
theorem hasDerivAt_rotY (η : ℝ) : HasDerivAt rotY (rotYDeriv η) η := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
    Fin.reduceFinMk, rotY_apply_zero_zero, rotY_apply_zero_one, rotY_apply_zero_two,
    rotY_apply_one_zero, rotY_apply_one_one, rotY_apply_one_two, rotY_apply_two_zero,
    rotY_apply_two_one, rotY_apply_two_two, rotYDeriv_apply_zero_zero, rotYDeriv_apply_zero_one,
    rotYDeriv_apply_zero_two, rotYDeriv_apply_one_zero, rotYDeriv_apply_one_one,
    rotYDeriv_apply_one_two, rotYDeriv_apply_two_zero, rotYDeriv_apply_two_one,
    rotYDeriv_apply_two_two]
  · exact Real.hasDerivAt_cos η
  · exact hasDerivAt_const η 0
  · exact Real.hasDerivAt_sin η
  · exact hasDerivAt_const η 0
  · exact hasDerivAt_const η 1
  · exact hasDerivAt_const η 0
  · exact (Real.hasDerivAt_sin η).neg
  · exact hasDerivAt_const η 0
  · exact Real.hasDerivAt_cos η

/-- Partial derivative of `eulerMatrix φ η ω` with respect to `φ`. -/
theorem hasDerivAt_eulerMatrix_phi (φ η ω : ℝ) :
    HasDerivAt (fun φ' ↦ eulerMatrix φ' η ω) (rotZDeriv φ * rotY η * rotZ ω) φ := by
  simpa only [eulerMatrix_def] using
    hasDerivAt_matrix_mul_const (rotZ ω) (hasDerivAt_matrix_mul_const (rotY η) (hasDerivAt_rotZ φ))

/-- Partial derivative of `eulerMatrix φ η ω` with respect to `η`. -/
theorem hasDerivAt_eulerMatrix_eta (φ η ω : ℝ) :
    HasDerivAt (fun η' ↦ eulerMatrix φ η' ω) (rotZ φ * rotYDeriv η * rotZ ω) η := by
  simpa only [eulerMatrix_def] using
    hasDerivAt_matrix_mul_const (rotZ ω) (hasDerivAt_const_mul_matrix (rotZ φ) (hasDerivAt_rotY η))

/-- Partial derivative of `eulerMatrix φ η ω` with respect to `ω`. -/
theorem hasDerivAt_eulerMatrix_omega (φ η ω : ℝ) :
    HasDerivAt (fun ω' ↦ eulerMatrix φ η ω') (rotZ φ * rotY η * rotZDeriv ω) ω := by
  simpa only [eulerMatrix_def] using
    hasDerivAt_const_mul_matrix (rotZ φ * rotY η) (hasDerivAt_rotZ ω)

/-- `deriv` form of `hasDerivAt_eulerMatrix_phi`. -/
theorem deriv_eulerMatrix_phi (φ η ω : ℝ) :
    deriv (fun φ' ↦ eulerMatrix φ' η ω) φ = rotZDeriv φ * rotY η * rotZ ω :=
  hasDerivAt_matrix_deriv (hasDerivAt_eulerMatrix_phi φ η ω)

/-- `deriv` form of `hasDerivAt_eulerMatrix_eta`. -/
theorem deriv_eulerMatrix_eta (φ η ω : ℝ) :
    deriv (fun η' ↦ eulerMatrix φ η' ω) η = rotZ φ * rotYDeriv η * rotZ ω :=
  hasDerivAt_matrix_deriv (hasDerivAt_eulerMatrix_eta φ η ω)

/-- `deriv` form of `hasDerivAt_eulerMatrix_omega`. -/
theorem deriv_eulerMatrix_omega (φ η ω : ℝ) :
    deriv (fun ω' ↦ eulerMatrix φ η ω') ω = rotZ φ * rotY η * rotZDeriv ω :=
  hasDerivAt_matrix_deriv (hasDerivAt_eulerMatrix_omega φ η ω)

/-- Entrywise partial derivative of `eulerMatrix φ η ω` with respect to `φ`. -/
theorem hasDerivAt_eulerMatrix_apply_phi (φ η ω : ℝ) (i j : Fin 3) :
    HasDerivAt (fun φ' ↦ eulerMatrix φ' η ω i j)
      ((rotZDeriv φ * rotY η * rotZ ω) i j) φ :=
  hasDerivAt_matrix_entry (hasDerivAt_eulerMatrix_phi φ η ω) i j

/-- Entrywise partial derivative of `eulerMatrix φ η ω` with respect to `η`. -/
theorem hasDerivAt_eulerMatrix_apply_eta (φ η ω : ℝ) (i j : Fin 3) :
    HasDerivAt (fun η' ↦ eulerMatrix φ η' ω i j)
      ((rotZ φ * rotYDeriv η * rotZ ω) i j) η :=
  hasDerivAt_matrix_entry (hasDerivAt_eulerMatrix_eta φ η ω) i j

/-- Entrywise partial derivative of `eulerMatrix φ η ω` with respect to `ω`. -/
theorem hasDerivAt_eulerMatrix_apply_omega (φ η ω : ℝ) (i j : Fin 3) :
    HasDerivAt (fun ω' ↦ eulerMatrix φ η ω' i j)
      ((rotZ φ * rotY η * rotZDeriv ω) i j) ω :=
  hasDerivAt_matrix_entry (hasDerivAt_eulerMatrix_omega φ η ω) i j

/-- Column-wise partial derivative of `eulerMatrix φ η ω` with respect to `φ`. -/
theorem hasDerivAt_eulerMatrix_col_phi (φ η ω : ℝ) (j : Fin 3) :
    HasDerivAt (fun φ' ↦ (eulerMatrix φ' η ω).col j)
      ((rotZDeriv φ * rotY η * rotZ ω).col j) φ :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_eulerMatrix_apply_phi φ η ω i j

/-- Column-wise partial derivative of `eulerMatrix φ η ω` with respect to `η`. -/
theorem hasDerivAt_eulerMatrix_col_eta (φ η ω : ℝ) (j : Fin 3) :
    HasDerivAt (fun η' ↦ (eulerMatrix φ η' ω).col j)
      ((rotZ φ * rotYDeriv η * rotZ ω).col j) η :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_eulerMatrix_apply_eta φ η ω i j

/-- Column-wise partial derivative of `eulerMatrix φ η ω` with respect to `ω`. -/
theorem hasDerivAt_eulerMatrix_col_omega (φ η ω : ℝ) (j : Fin 3) :
    HasDerivAt (fun ω' ↦ (eulerMatrix φ η ω').col j)
      ((rotZ φ * rotY η * rotZDeriv ω).col j) ω :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_eulerMatrix_apply_omega φ η ω i j

/-- The third column of `eulerMatrix φ η ω` is independent of `ω`, so its `ω`-derivative is `0`. -/
theorem hasDerivAt_eulerMatrix_col_two_omega (φ η ω : ℝ) :
    HasDerivAt (fun ω' ↦ (eulerMatrix φ η ω').col 2) 0 ω := by
  simpa only [eulerMatrix_col_two] using
    hasDerivAt_const ω ![Real.sin η * Real.cos φ, Real.sin η * Real.sin φ, Real.cos η]

/-! ### Compiled-Source Discrepancy Disproof Witnesses -/

/-- Third column formula as printed in Eq. (4) of the source paper, with `sin φ` and
`cos φ` swapped in the first two coordinates. -/
noncomputable def paperEulerColTwo (φ η : ℝ) : Fin 3 → ℝ :=
  ![Real.sin η * Real.sin φ, Real.sin η * Real.cos φ, Real.cos η]

/-- Definitional unfolding of `paperEulerColTwo`. -/
theorem paperEulerColTwo_def (φ η : ℝ) :
    paperEulerColTwo φ η = ![Real.sin η * Real.sin φ, Real.sin η * Real.cos φ, Real.cos η] :=
  rfl

/-- Counterexample witnessing that the formula in Eq. (4) differs from the third column
of `eulerMatrix φ η ω = rotZ φ * rotY η * rotZ ω` at `(φ, η, ω) = (0, π/2, 0)`. -/
theorem eulerMatrix_col_two_ne_paperEulerColTwo :
    (eulerMatrix 0 (Real.pi / 2) 0).col 2 ≠ paperEulerColTwo 0 (Real.pi / 2) := by
  intro h
  rw [eulerMatrix_col_two, paperEulerColTwo_def] at h
  have h0 := congrFun h 0
  norm_num at h0

/-- Derivative matrix `R'_φ` as printed in §2.3 of the source paper, with `(3, 3)` entry `1`
rather than `0`. -/
noncomputable def paperRotZDeriv (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -Real.sin φ
    | 0, 1 => -Real.cos φ
    | 1, 0 => Real.cos φ
    | 1, 1 => -Real.sin φ
    | 2, 2 => 1
    | _, _ => 0

/-- Definitional unfolding of `paperRotZDeriv`. -/
theorem paperRotZDeriv_def (φ : ℝ) :
    paperRotZDeriv φ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -Real.sin φ
      | 0, 1 => -Real.cos φ
      | 1, 0 => Real.cos φ
      | 1, 1 => -Real.sin φ
      | 2, 2 => 1
      | _, _ => 0 :=
  rfl

/-- Counterexample witnessing that `paperRotZDeriv` is not the derivative of `rotZ` at any `φ`. -/
theorem not_hasDerivAt_rotZ_paperRotZDeriv (φ : ℝ) :
    ¬ HasDerivAt rotZ (paperRotZDeriv φ) φ := by
  intro h
  have hfd : ContinuousLinearMap.toSpanSingleton ℝ (rotZDeriv φ) =
      ContinuousLinearMap.toSpanSingleton ℝ (paperRotZDeriv φ) :=
    (hasDerivAt_rotZ φ).hasFDerivAt.unique h.hasFDerivAt
  have h1 := DFunLike.congr_fun hfd 1
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
  have h22 := congrFun₂ h1 2 2
  simp [paperRotZDeriv] at h22

/-- Counterexample witnessing that the printed derivative formula
`paperRotZDeriv 0 * rotY 0 * rotZ 0` in §2.3 differs from `∂(eulerMatrix φ 0 0)/∂φ` at `φ = 0`. -/
theorem deriv_eulerMatrix_phi_ne_paperRotZDeriv :
    deriv (fun φ' ↦ eulerMatrix φ' 0 0) 0 ≠ paperRotZDeriv 0 * rotY 0 * rotZ 0 := by
  rw [deriv_eulerMatrix_phi, rotY_zero, rotZ_zero, mul_one, mul_one, mul_one, mul_one]
  intro h
  have h22 := congrFun₂ h 2 2
  simp [paperRotZDeriv] at h22

end Papers.arxiv_2104_13140
