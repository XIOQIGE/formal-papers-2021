module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, "Solving Large Scale Quadratic
   Constrained Basis Pursuit", arXiv:2104.02475, https://arxiv.org/abs/2104.02475. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_02475.GraphProjection

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Algebra.Order.Star.Real

/-!
# Gram Elimination Forms, Cholesky Factorization, and Complexity Bounds for QCBP

Formalization of the primal and dual Gram elimination formulas, positive definiteness of
$A A^{\mathrm{T}} + I_m$ and $A^{\mathrm{T}} A + I_d$, Cholesky decomposition
$A A^{\mathrm{T}} + I_m = L L^{\mathrm{T}}$, backward triangular solve, and dimensional
complexity comparisons from `arXiv:2104.02475v1` (`qcbp_main.tex`).

## Main declarations

- `Papers.arxiv_2104_02475.gramMatRow`, `Papers.arxiv_2104_02475.gramMatCol`,
  `Papers.arxiv_2104_02475.gramMatRow_posDef`, `Papers.arxiv_2104_02475.gramMatCol_posDef`,
  `Papers.arxiv_2104_02475.elimForm1`, `Papers.arxiv_2104_02475.elimForm2`,
  `Papers.arxiv_2104_02475.toLp_elimForm1_eq_qcbpGraphProj`,
  `Papers.arxiv_2104_02475.elimForm2_eq_elimForm1`,
  `Papers.arxiv_2104_02475.toLp_elimForm2_eq_qcbpGraphProj`,
  `Papers.arxiv_2104_02475.gramMatRowPosDef`, `Papers.arxiv_2104_02475.gramRowCholesky`,
  `Papers.arxiv_2104_02475.gramRowCholesky_mul_transpose`,
  `Papers.arxiv_2104_02475.gramRowCholesky_eq_minimalCholesky`,
  `Papers.arxiv_2104_02475.isUnit_det_gramRowCholesky`,
  `Papers.arxiv_2104_02475.gramRowCholesky_backward_solve`,
  `Papers.arxiv_2104_02475.elimForm1_space_lt`, `Papers.arxiv_2104_02475.elimForm1_cost_lt`.

## Source correspondence

- `\eqref{Eq:EliminationForm1}`, `\eqref{Eq:EliminationForm2}`, and Remarks 1--6
  (`qcbp_main.tex`, lines 474--501): `elimForm1`, `elimForm2`, `gramMatRow`, `gramMatCol`,
  `gramRowCholesky`, backward solve `gramRowCholesky_backward_solve`, and complexity bounds
  `elimForm1_space_lt` and `elimForm1_cost_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02475

open scoped Matrix InnerProductSpace

variable {m d : ℕ}

/-! ### Elimination Forms, Positive Definiteness, and Cholesky Solve -/

section EliminationAndCholesky

/-- Row-dimension Gram-regularized matrix $A A^{\mathrm{T}} + I_m$. -/
def gramMatRow (A : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A * Aᵀ + 1

/-- Definitional unfolding of `gramMatRow`. -/
theorem gramMatRow_def (A : Matrix (Fin m) (Fin d) ℝ) :
    gramMatRow A = A * Aᵀ + 1 :=
  rfl

/-- Column-dimension Gram-regularized matrix $A^{\mathrm{T}} A + I_d$. -/
def gramMatCol (A : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Aᵀ * A + 1

/-- Definitional unfolding of `gramMatCol`. -/
theorem gramMatCol_def (A : Matrix (Fin m) (Fin d) ℝ) :
    gramMatCol A = Aᵀ * A + 1 :=
  rfl

/-- The row Gram matrix $A A^{\mathrm{T}} + I_m$ is positive definite. -/
@[simp]
theorem gramMatRow_posDef (A : Matrix (Fin m) (Fin d) ℝ) : (gramMatRow A).PosDef := by
  rw [gramMatRow_def]
  have hpsd : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  exact Matrix.PosDef.posSemidef_add hpsd Matrix.PosDef.one

/-- The column Gram matrix $A^{\mathrm{T}} A + I_d$ is positive definite. -/
@[simp]
theorem gramMatCol_posDef (A : Matrix (Fin m) (Fin d) ℝ) : (gramMatCol A).PosDef := by
  rw [gramMatCol_def]
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact Matrix.PosDef.posSemidef_add hpsd Matrix.PosDef.one

/-- Symmetry of the row Gram matrix `gramMatRow A`. -/
@[simp]
theorem gramMatRow_isSymm (A : Matrix (Fin m) (Fin d) ℝ) : (gramMatRow A).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (gramMatRow_posDef A).isHermitian

/-- Symmetry of the column Gram matrix `gramMatCol A`. -/
@[simp]
theorem gramMatCol_isSymm (A : Matrix (Fin m) (Fin d) ℝ) : (gramMatCol A).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (gramMatCol_posDef A).isHermitian

/-- Strict positivity of `(gramMatRow A).det`. -/
@[simp]
theorem gramMatRow_det_pos (A : Matrix (Fin m) (Fin d) ℝ) : 0 < (gramMatRow A).det :=
  (gramMatRow_posDef A).det_pos

/-- Strict positivity of `(gramMatCol A).det`. -/
@[simp]
theorem gramMatCol_det_pos (A : Matrix (Fin m) (Fin d) ℝ) : 0 < (gramMatCol A).det :=
  (gramMatCol_posDef A).det_pos

/-- Unit determinant of `gramMatRow A`. -/
theorem isUnit_det_gramMatRow (A : Matrix (Fin m) (Fin d) ℝ) : IsUnit (gramMatRow A).det :=
  isUnit_iff_ne_zero.mpr (gramMatRow_det_pos A).ne'

/-- Unit determinant of `gramMatCol A`. -/
theorem isUnit_det_gramMatCol (A : Matrix (Fin m) (Fin d) ℝ) : IsUnit (gramMatCol A).det :=
  isUnit_iff_ne_zero.mpr (gramMatCol_det_pos A).ne'

/-- Invertibility of `gramMatRow A`. -/
theorem isUnit_gramMatRow (A : Matrix (Fin m) (Fin d) ℝ) : IsUnit (gramMatRow A) :=
  (Matrix.isUnit_iff_isUnit_det (gramMatRow A)).mpr (isUnit_det_gramMatRow A)

/-- Invertibility of `gramMatCol A`. -/
theorem isUnit_gramMatCol (A : Matrix (Fin m) (Fin d) ℝ) : IsUnit (gramMatCol A) :=
  (Matrix.isUnit_iff_isUnit_det (gramMatCol A)).mpr (isUnit_det_gramMatCol A)

/-- Elimination Form 1 solving the graph projection subproblem via
$(A A^{\mathrm{T}} + I_m)^{-1}$. -/
noncomputable def elimForm1 (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) :=
  let z' := (gramMatRow A)⁻¹.toEuclideanLin
    (A.toEuclideanLin (Aᵀ.toEuclideanLin z) + A.toEuclideanLin x)
  (Aᵀ.toEuclideanLin (z - z') + x, z')

/-- Definitional unfolding of `elimForm1`. -/
theorem elimForm1_def (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    elimForm1 A x z =
      let z' := (gramMatRow A)⁻¹.toEuclideanLin
        (A.toEuclideanLin (Aᵀ.toEuclideanLin z) + A.toEuclideanLin x)
      (Aᵀ.toEuclideanLin (z - z') + x, z') :=
  rfl

/-- Second component of `elimForm1 A x z`. -/
@[simp]
theorem elimForm1_snd (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    (elimForm1 A x z).2 = (gramMatRow A)⁻¹.toEuclideanLin
      (A.toEuclideanLin (Aᵀ.toEuclideanLin z) + A.toEuclideanLin x) :=
  rfl

/-- First component of `elimForm1 A x z`. -/
@[simp]
theorem elimForm1_fst (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    (elimForm1 A x z).1 = Aᵀ.toEuclideanLin (z - (elimForm1 A x z).2) + x :=
  rfl

/-- Elimination Form 2 solving the graph projection subproblem via
$(A^{\mathrm{T}} A + I_d)^{-1}$. -/
noncomputable def elimForm2 (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) :=
  let x' := (gramMatCol A)⁻¹.toEuclideanLin (x + Aᵀ.toEuclideanLin z)
  (x', A.toEuclideanLin x')

/-- Definitional unfolding of `elimForm2`. -/
theorem elimForm2_def (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    elimForm2 A x z =
      let x' := (gramMatCol A)⁻¹.toEuclideanLin (x + Aᵀ.toEuclideanLin z)
      (x', A.toEuclideanLin x') :=
  rfl

/-- First component of `elimForm2 A x z`. -/
@[simp]
theorem elimForm2_fst (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    (elimForm2 A x z).1 = (gramMatCol A)⁻¹.toEuclideanLin (x + Aᵀ.toEuclideanLin z) :=
  rfl

/-- Second component of `elimForm2 A x z`. -/
@[simp]
theorem elimForm2_snd (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    (elimForm2 A x z).2 = A.toEuclideanLin (elimForm2 A x z).1 :=
  rfl

/-- Elimination Form 1 computes the exact nearest-point projection onto `qcbpGraphSet A`. -/
theorem toLp_elimForm1_eq_qcbpGraphProj (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (elimForm1 A x z) = qcbpGraphProj A (WithLp.toLp 2 (x, z)) := by
  rw [← Prod.mk.eta (p := elimForm1 A x z), toLp_eq_qcbpGraphProj_iff_kktEqs]
  set rhs := A.toEuclideanLin (Aᵀ.toEuclideanLin z) + A.toEuclideanLin x
  have hz'_mul : (gramMatRow A).toEuclideanLin (elimForm1 A x z).2 = rhs := by
    rw [elimForm1_snd, ← Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv _ (isUnit_det_gramMatRow A)]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one, rhs]
  have hz'_expand : A.toEuclideanLin (Aᵀ.toEuclideanLin (elimForm1 A x z).2) +
      (elimForm1 A x z).2 = rhs := by
    rw [← hz'_mul, gramMatRow_def, map_add, LinearMap.add_apply, Matrix.mul_toEuclideanLin_apply]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  refine ⟨?_, ?_⟩
  · rw [elimForm1_fst,
      show A.toEuclideanLin (Aᵀ.toEuclideanLin (z - (elimForm1 A x z).2) + x) -
          (elimForm1 A x z).2 =
        rhs - (A.toEuclideanLin (Aᵀ.toEuclideanLin (elimForm1 A x z).2) +
            (elimForm1 A x z).2) by simp only [rhs, map_add, map_sub]; abel,
      hz'_expand, sub_self]
  · rw [elimForm1_fst, map_sub]
    abel

/-- Elimination Form 2 computes the exact nearest-point projection onto `qcbpGraphSet A`. -/
theorem toLp_elimForm2_eq_qcbpGraphProj (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (elimForm2 A x z) = qcbpGraphProj A (WithLp.toLp 2 (x, z)) := by
  rw [← Prod.mk.eta (p := elimForm2 A x z), toLp_eq_qcbpGraphProj_iff_kktEqs]
  refine ⟨by rw [elimForm2_snd, sub_self], ?_⟩
  have hmul : (gramMatCol A).toEuclideanLin (elimForm2 A x z).1 = x + Aᵀ.toEuclideanLin z := by
    rw [elimForm2_fst, ← Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv _ (isUnit_det_gramMatCol A)]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hexpand : (elimForm2 A x z).1 + Aᵀ.toEuclideanLin (A.toEuclideanLin (elimForm2 A x z).1) =
      x + Aᵀ.toEuclideanLin z := by
    rw [← hmul, gramMatCol_def, map_add, LinearMap.add_apply, Matrix.mul_toEuclideanLin_apply]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [add_comm]
  rw [elimForm2_snd]
  exact hexpand.trans (add_comm x _)

/-- Elimination Form 2 agrees identically with Elimination Form 1. -/
theorem elimForm2_eq_elimForm1 (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    elimForm2 A x z = elimForm1 A x z := by
  apply WithLp.toLp_injective 2
  rw [toLp_elimForm2_eq_qcbpGraphProj, toLp_elimForm1_eq_qcbpGraphProj]

/-- The row Gram matrix $A A^{\mathrm{T}} + I_m$ packaged as a `TauCeti.PosDefMatrix m`. -/
noncomputable def gramMatRowPosDef (A : Matrix (Fin m) (Fin d) ℝ) : TauCeti.PosDefMatrix m :=
  ⟨⟨gramMatRow A, Matrix.isHermitian_iff_isSelfAdjoint.mp (gramMatRow_posDef A).isHermitian⟩,
    gramMatRow_posDef A⟩

/-- Definitional unfolding of `gramMatRowPosDef`. -/
theorem gramMatRowPosDef_def (A : Matrix (Fin m) (Fin d) ℝ) :
    gramMatRowPosDef A =
      ⟨⟨gramMatRow A, Matrix.isHermitian_iff_isSelfAdjoint.mp (gramMatRow_posDef A).isHermitian⟩,
        gramMatRow_posDef A⟩ :=
  rfl

/-- Underlying matrix coercion of `gramMatRowPosDef A` equals `gramMatRow A`. -/
@[simp]
theorem coe_gramMatRowPosDef (A : Matrix (Fin m) (Fin d) ℝ) :
    ((gramMatRowPosDef A).1 : Matrix (Fin m) (Fin m) ℝ) = gramMatRow A :=
  rfl

/-- Lower-triangular positive-diagonal Cholesky factor $L$ of $A A^{\mathrm{T}} + I_m$. -/
noncomputable def gramRowCholesky (A : Matrix (Fin m) (Fin d) ℝ) :
    TauCeti.PosDiagLowerTriangular m :=
  TauCeti.cholesky (gramMatRowPosDef A)

/-- Definitional unfolding of `gramRowCholesky`. -/
theorem gramRowCholesky_def (A : Matrix (Fin m) (Fin d) ℝ) :
    gramRowCholesky A = TauCeti.cholesky (gramMatRowPosDef A) :=
  rfl

/-- The Cholesky factor `(gramRowCholesky A).1` is positive-diagonal lower triangular. -/
theorem gramRowCholesky_isPosDiagLowerTriangular (A : Matrix (Fin m) (Fin d) ℝ) :
    (gramRowCholesky A).1.IsPosDiagLowerTriangular :=
  Matrix.isPosDiagLowerTriangular_of_tauCeti (gramRowCholesky A)

/-- The Cholesky factor `(gramRowCholesky A).1` is lower triangular. -/
theorem gramRowCholesky_isLowerTriangular (A : Matrix (Fin m) (Fin d) ℝ) :
    (gramRowCholesky A).1.IsLowerTriangular :=
  (gramRowCholesky_isPosDiagLowerTriangular A).isLowerTriangular

/-- Every diagonal entry of `(gramRowCholesky A).1` is strictly positive. -/
theorem gramRowCholesky_diag_pos (A : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) :
    0 < (gramRowCholesky A).1 i i :=
  (gramRowCholesky_isPosDiagLowerTriangular A).diag_pos i

/-- Cholesky reconstruction identity $L L^{\mathrm{T}} = A A^{\mathrm{T}} + I_m$. -/
theorem gramRowCholesky_mul_transpose (A : Matrix (Fin m) (Fin d) ℝ) :
    (gramRowCholesky A).1 * (gramRowCholesky A).1ᵀ = gramMatRow A :=
  TauCeti.cholesky_mul_transpose (gramMatRowPosDef A)

/-- Agreement between `gramRowCholesky A` and the canonical minimal Cholesky factor of
`gramMatRow A`. -/
theorem gramRowCholesky_eq_minimalCholesky (A : Matrix (Fin m) (Fin d) ℝ) :
    (gramRowCholesky A).1 = (gramMatRow_posDef A).posSemidef.minimalCholesky :=
  (Matrix.PosSemidef.minimalCholesky_eq_tauCeti_cholesky (gramMatRowPosDef A)).symm

/-- Invertibility of the Cholesky factor `(gramRowCholesky A).1` via its unit determinant. -/
theorem isUnit_det_gramRowCholesky (A : Matrix (Fin m) (Fin d) ℝ) :
    IsUnit (gramRowCholesky A).1.det :=
  (gramRowCholesky_isPosDiagLowerTriangular A).isUnit_det

/-- Invertibility of the Cholesky factor `(gramRowCholesky A).1`. -/
theorem isUnit_gramRowCholesky (A : Matrix (Fin m) (Fin d) ℝ) :
    IsUnit (gramRowCholesky A).1 :=
  (gramRowCholesky_isPosDiagLowerTriangular A).isUnit

/-- Exact backward triangular solve $L^{-\mathrm{T}} L^{-1} (A A^{\mathrm{T}} z + A x) = z'$,
recovering the second component `(elimForm1 A x z).2`. -/
theorem gramRowCholesky_backward_solve (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    ((gramRowCholesky A).1ᵀ)⁻¹.toEuclideanLin
        ((gramRowCholesky A).1⁻¹.toEuclideanLin
          (A.toEuclideanLin (Aᵀ.toEuclideanLin z) + A.toEuclideanLin x)) =
      (elimForm1 A x z).2 := by
  set L : Matrix (Fin m) (Fin m) ℝ := (gramRowCholesky A).1
  have hLdet : IsUnit L.det := isUnit_det_gramRowCholesky A
  have hLtdet : IsUnit Lᵀ.det := by simpa only [Matrix.det_transpose] using hLdet
  let _ : Invertible L := Matrix.invertibleOfIsUnitDet L hLdet
  let _ : Invertible Lᵀ := Matrix.invertibleOfIsUnitDet Lᵀ hLtdet
  have hinv : Lᵀ⁻¹ * L⁻¹ = (gramMatRow A)⁻¹ := by
    rw [← gramRowCholesky_mul_transpose A]
    refine (Matrix.inv_eq_left_inv ?_).symm
    calc (Lᵀ⁻¹ * L⁻¹) * (L * Lᵀ)
        = Lᵀ⁻¹ * (L⁻¹ * L) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = Lᵀ⁻¹ * Lᵀ := by rw [Matrix.nonsing_inv_mul L hLdet, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul Lᵀ hLtdet
  rw [← Matrix.mul_toEuclideanLin_apply, hinv, elimForm1_snd]

/-- Quadratic memory complexity comparison: when $m < d$, the $m \times m$ storage size $m^2$ is
strictly smaller than the $d \times d$ storage size $d^2$. -/
theorem elimForm1_space_lt {m d : ℕ} (hmd : m < d) : m ^ 2 < d ^ 2 := by
  nlinarith

/-- Cubic time complexity comparison: when $0 < m < d$, the Cholesky solve cost $d m^2$ is
strictly smaller than $m d^2$. -/
theorem elimForm1_cost_lt {m d : ℕ} (hm : 0 < m) (hmd : m < d) : d * m ^ 2 < m * d ^ 2 := by
  have hd : 0 < d := hm.trans hmd
  calc d * m ^ 2 = m * (d * m) := by ring
    _ < m * (d * d) := by gcongr
    _ = m * d ^ 2 := by ring

end EliminationAndCholesky

end Papers.arxiv_2104_02475
