module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolfas Dargys, Arturas Acus, "Exponentials
   of general multivector (MV) in 3D Clifford algebras", arXiv:2104.01905,
   https://arxiv.org/abs/2104.01905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01905.Algebra3D

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Four
import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.ThreeOne
import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.TwoTwo

/-!
# Multivector Determinant, Multiplicativity, and Explicit Inverse in 3D Clifford Algebras

This module establishes closed coordinate formulas for the 3D multivector determinant `mvDet` and
`mvDetReal` (`Eq. (7.7)`), proves multiplicativity `mvDet (x * y) = mvDet x * mvDet y` via
canonical `TauCeti` quaternion/matrix algebra equivalences for `(0, 3)`, `(1, 2)`, and `(2, 1)`
and the Pauli representation for `(3, 0)`, and constructs the explicit multivector inverse `mvInv`
(`Eq. (7.6)`).

## Main declarations

- `Papers.arxiv_2104_01905.mvDetReal`: scalar determinant `Det(x) ∈ ℝ`.
- `Papers.arxiv_2104_01905.mvDet_mkMV`, `mvDet_eq_algebraMap_mvDetReal`, `mvDetReal_mkMV`:
  closed coordinate formula (`Eq. (7.7)`).
- `Papers.arxiv_2104_01905.mvDetReal_mul`, `mvDet_mul`: multiplicativity of `mvDet`.
- `Papers.arxiv_2104_01905.mvInv`, `mul_mvInv`, `mvInv_mul`: two-sided inverse when
  `mvDetReal x ≠ 0` (`Eq. (7.6)`).

## Source correspondence

Formalizes Eqs. `\ref{invDef}`–`\ref{det3}` of Section 7 and the determinant multiplicativity
property used in Appendix A of `expdim3D.tex` (`arXiv:2104.01905`). Source discrepancies and
repairs across the package are catalogued in `Papers/arxiv_2104_01905/README.md`
(`## Formalization Notes`).
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

/-! ### 1. Coordinate Formula for `mvDet` and `mvDetReal` -/

/-- Scalar determinant `Det(x) ∈ ℝ` in a 3D real Clifford algebra (`Eq. (7.7)`). -/
noncomputable def mvDetReal {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  coeff₀ p q (mvDet x)

theorem mvDetReal_def {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    mvDetReal x = coeff₀ p q (mvDet x) := by
  unfold mvDetReal; rfl

private lemma involute_reversion_mkMV (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    gradeInvolution (reversion (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃)) =
      cliffordConjugate (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) := by
  rw [reversion_mkMV, gradeInvolution_mkMV, cliffordConjugate_mkMV, neg_neg]

private lemma mul_reversion_mkMV (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    let s₁ := sigWeight₀ p q hpq
    let s₂ := sigWeight₁ p q hpq
    let s₃ := sigWeight₂ p q hpq
    mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ *
        reversion (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV p q hpq
        (a₀ ^ 2 + s₁ * a₁ ^ 2 + s₂ * a₂ ^ 2 + s₃ * a₃ ^ 2 +
          s₁ * s₂ * a₁₂ ^ 2 + s₁ * s₃ * a₁₃ ^ 2 + s₂ * s₃ * a₂₃ ^ 2 +
          s₁ * s₂ * s₃ * a₁₂₃ ^ 2)
        (2 * (a₀ * a₁ + s₂ * a₂ * a₁₂ + s₃ * a₃ * a₁₃ + s₂ * s₃ * a₂₃ * a₁₂₃))
        (2 * (a₀ * a₂ - s₁ * a₁ * a₁₂ + s₃ * a₃ * a₂₃ - s₁ * s₃ * a₁₃ * a₁₂₃))
        (2 * (a₀ * a₃ - s₁ * a₁ * a₁₃ - s₂ * a₂ * a₂₃ + s₁ * s₂ * a₁₂ * a₁₂₃))
        0 0 0 0 := by
  rw [reversion_mkMV, mkMV_mul]
  dsimp only
  generalize sigWeight₀ p q hpq = s₁
  generalize sigWeight₁ p q hpq = s₂
  generalize sigWeight₂ p q hpq = s₃
  congr 1 <;> ring

private lemma paravec_mul_involute (p q : ℕ) (hpq : p + q = 3) (u₀ u₁ u₂ u₃ : ℝ) :
    let s₁ := sigWeight₀ p q hpq
    let s₂ := sigWeight₁ p q hpq
    let s₃ := sigWeight₂ p q hpq
    mkMV p q hpq u₀ u₁ u₂ u₃ 0 0 0 0 *
        gradeInvolution (mkMV p q hpq u₀ u₁ u₂ u₃ 0 0 0 0) =
      mkMV p q hpq (u₀ ^ 2 - s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2) 0 0 0 0 0 0 0 := by
  rw [gradeInvolution_mkMV, mkMV_mul]
  dsimp only
  generalize sigWeight₀ p q hpq = s₁
  generalize sigWeight₁ p q hpq = s₂
  generalize sigWeight₂ p q hpq = s₃
  congr 1 <;> ring

/-- In any 3D real Clifford algebra `Cl(p, q)` (`p + q = 3`), `mvDet x` is a pure scalar
`algebraMap ℝ _ d` (`Eq. (7.7)`). -/
theorem mvDet_mkMV (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    let s₁ := sigWeight₀ p q hpq
    let s₂ := sigWeight₁ p q hpq
    let s₃ := sigWeight₂ p q hpq
    mvDet (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      algebraMap ℝ _
        ((a₀ ^ 2 - s₁ * a₁ ^ 2 - s₂ * a₂ ^ 2 - s₃ * a₃ ^ 2 +
            s₁ * s₂ * a₁₂ ^ 2 + s₁ * s₃ * a₁₃ ^ 2 + s₂ * s₃ * a₂₃ ^ 2 -
            s₁ * s₂ * s₃ * a₁₂₃ ^ 2) ^ 2 +
          4 * s₁ * s₂ * s₃ *
            (a₀ * a₁₂₃ - a₃ * a₁₂ + a₂ * a₁₃ - a₁ * a₂₃) ^ 2) := by
  have hfact : mvDet (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ *
        reversion (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃)) *
      gradeInvolution (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ *
        reversion (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃)) := by
    rw [mvDet_def, mul_assoc]
    congr 1
    rw [← involute_reversion_mkMV]
    simp only [gradeInvolution_def, map_mul]
  rw [hfact, mul_reversion_mkMV, paravec_mul_involute]
  dsimp only
  have hzero : ∀ d : ℝ, mkMV p q hpq d 0 0 0 0 0 0 0 = algebraMap ℝ _ d := fun d => by
    simp [mkMV_def]
  rw [hzero]
  congr 1
  generalize sigWeight₀ p q hpq = s₁
  generalize sigWeight₁ p q hpq = s₂
  generalize sigWeight₂ p q hpq = s₃
  ring

theorem mvDet_eq_algebraMap_mvDetReal (p q : ℕ) (hpq : p + q = 3)
    (x : CliffordAlgebra (realCliffordForm p q)) :
    mvDet x = algebraMap ℝ _ (mvDetReal x) := by
  rw [eq_mkMV p q hpq x, mvDetReal_def, mvDet_mkMV]
  have hzero : ∀ d : ℝ, algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) d =
      mkMV p q hpq d 0 0 0 0 0 0 0 := fun d => by
    simp [mkMV_def]
  rw [hzero _]
  simp only [coeff₀_mkMV]
  exact (hzero _).symm

theorem mvDetReal_mkMV (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    let s₁ := sigWeight₀ p q hpq
    let s₂ := sigWeight₁ p q hpq
    let s₃ := sigWeight₂ p q hpq
    mvDetReal (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      (a₀ ^ 2 - s₁ * a₁ ^ 2 - s₂ * a₂ ^ 2 - s₃ * a₃ ^ 2 +
          s₁ * s₂ * a₁₂ ^ 2 + s₁ * s₃ * a₁₃ ^ 2 + s₂ * s₃ * a₂₃ ^ 2 -
          s₁ * s₂ * s₃ * a₁₂₃ ^ 2) ^ 2 +
        4 * s₁ * s₂ * s₃ *
          (a₀ * a₁₂₃ - a₃ * a₁₂ + a₂ * a₁₃ - a₁ * a₂₃) ^ 2 := by
  rw [mvDetReal_def, mvDet_mkMV]
  have hzero : ∀ d : ℝ, algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) d =
      mkMV p q hpq d 0 0 0 0 0 0 0 := fun d => by
    simp [mkMV_def]
  rw [hzero _]
  simp only [coeff₀_mkMV]

/-! ### 2. Multiplicativity of `mvDetReal` and `mvDet` (`Appendix A`) -/

private lemma mvDetReal_eq_quat03 (x : CliffordAlgebra (realCliffordForm 0 3)) :
    mvDetReal x =
      Quaternion.normSq (realCliffordZeroThreeEquivQuaternionProd x).1 *
        Quaternion.normSq (realCliffordZeroThreeEquivQuaternionProd x).2 := by
  rw [eq_mkMV 0 3 rfl x, mvDetReal_mkMV]
  simp only [sigWeight_03]
  set a₀ := coeff₀ 0 3 x; set a₁ := coeff₁ 0 3 rfl x
  set a₂ := coeff₂ 0 3 rfl x; set a₃ := coeff₃ 0 3 rfl x
  set a₁₂ := coeff₁₂ 0 3 rfl x; set a₁₃ := coeff₁₃ 0 3 rfl x
  set a₂₃ := coeff₂₃ 0 3 rfl x; set a₁₂₃ := coeff₁₂₃ 0 3 rfl x
  have he1 : realCliffordZeroThreeEquivQuaternionProd (e₁ 0 3 rfl) =
      (⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩) := by
    rw [e₁_def, basisVec_def, realCliffordZeroThreeEquivQuaternionProd_ι]
    simp
  have he2 : realCliffordZeroThreeEquivQuaternionProd (e₂ 0 3 rfl) =
      (⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩) := by
    rw [e₂_def, basisVec_def, realCliffordZeroThreeEquivQuaternionProd_ι]
    simp
  have he3 : realCliffordZeroThreeEquivQuaternionProd (e₃ 0 3 rfl) =
      (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩) := by
    rw [e₃_def, basisVec_def, realCliffordZeroThreeEquivQuaternionProd_ι]
    simp
  have he12 : realCliffordZeroThreeEquivQuaternionProd (e₁₂ 0 3 rfl) =
      (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩) := by
    rw [e₁₂_def, map_mul, he1, he2]; ext <;> simp
  have he13 : realCliffordZeroThreeEquivQuaternionProd (e₁₃ 0 3 rfl) =
      (⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩) := by
    rw [e₁₃_def, map_mul, he1, he3]; ext <;> simp
  have he23 : realCliffordZeroThreeEquivQuaternionProd (e₂₃ 0 3 rfl) =
      (⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩) := by
    rw [e₂₃_def, map_mul, he2, he3]; ext <;> simp
  have heI : realCliffordZeroThreeEquivQuaternionProd (pseudoscalarI 0 3 rfl) =
      (⟨-1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩) := by
    rw [pseudoscalarI_def, ← e₁₂_def, map_mul, he12, he3]; ext <;> simp
  have hmk : realCliffordZeroThreeEquivQuaternionProd
      (mkMV 0 3 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      (⟨a₀ - a₁₂₃, a₁ + a₂₃, a₂ - a₁₃, a₃ + a₁₂⟩,
       ⟨a₀ + a₁₂₃, a₁ - a₂₃, a₂ + a₁₃, -a₃ + a₁₂⟩) := by
    simp only [mkMV_def, map_add, map_smul, AlgEquiv.commutes, he1, he2, he3,
      he12, he13, he23, heI]
    ext <;> simp [Algebra.algebraMap_eq_smul_one] <;> ring
  rw [hmk]
  simp only [Quaternion.normSq_def']
  ring

private def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private lemma mat2_00 {α : Type*} (a b c d : α) : mat2 a b c d 0 0 = a := by simp [mat2]
private lemma mat2_01 {α : Type*} (a b c d : α) : mat2 a b c d 0 1 = b := by simp [mat2]
private lemma mat2_10 {α : Type*} (a b c d : α) : mat2 a b c d 1 0 = c := by simp [mat2]
private lemma mat2_11 {α : Type*} (a b c d : α) : mat2 a b c d 1 1 = d := by simp [mat2]

private lemma mat2_add {α : Type*} [Add α] (a b c d e f g h : α) :
    mat2 a b c d + mat2 e f g h = mat2 (a + e) (b + f) (c + g) (d + h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma mat2_smul {R α : Type*} [SMul R α] (r : R) (a b c d : α) :
    r • mat2 a b c d = mat2 (r • a) (r • b) (r • c) (r • d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma mat2_mul {α : Type*} [NonUnitalNonAssocSemiring α] (a b c d e f g h : α) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_one {α : Type*} [Zero α] [One α] :
    (1 : Matrix (Fin 2) (Fin 2) α) = mat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma mvDetReal_eq_mat12 (x : CliffordAlgebra (realCliffordForm 1 2)) :
    mvDetReal x = Complex.normSq (Matrix.det (realCliffordOneTwoEquivComplexMatrix x)) := by
  rw [eq_mkMV 1 2 rfl x, mvDetReal_mkMV]
  simp only [sigWeight_12]
  set a₀ := coeff₀ 1 2 x; set a₁ := coeff₁ 1 2 rfl x
  set a₂ := coeff₂ 1 2 rfl x; set a₃ := coeff₃ 1 2 rfl x
  set a₁₂ := coeff₁₂ 1 2 rfl x; set a₁₃ := coeff₁₃ 1 2 rfl x
  set a₂₃ := coeff₂₃ 1 2 rfl x; set a₁₂₃ := coeff₁₂₃ 1 2 rfl x
  have he1 : realCliffordOneTwoEquivComplexMatrix (e₁ 1 2 rfl) =
      mat2 (1 : ℂ) 0 0 (-1) := by
    rw [e₁_def, basisVec_def, realCliffordOneTwoEquivComplexMatrix_ι]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]
  have he2 : realCliffordOneTwoEquivComplexMatrix (e₂ 1 2 rfl) =
      mat2 (0 : ℂ) Complex.I Complex.I 0 := by
    rw [e₂_def, basisVec_def, realCliffordOneTwoEquivComplexMatrix_ι]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]
  have he3 : realCliffordOneTwoEquivComplexMatrix (e₃ 1 2 rfl) =
      mat2 (0 : ℂ) 1 (-1) 0 := by
    rw [e₃_def, basisVec_def, realCliffordOneTwoEquivComplexMatrix_ι]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]
  have hmk : realCliffordOneTwoEquivComplexMatrix
      (mkMV 1 2 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mat2 ⟨a₀ + a₁, -a₂₃ - a₁₂₃⟩ ⟨a₃ + a₁₃, a₂ + a₁₂⟩
        ⟨-a₃ + a₁₃, a₂ - a₁₂⟩ ⟨a₀ - a₁, a₂₃ - a₁₂₃⟩ := by
    simp only [mkMV_def, e₁₂_def, e₁₃_def, e₂₃_def, pseudoscalarI_def,
      map_add, map_smul, map_mul, Algebra.algebraMap_eq_smul_one, map_one,
      he1, he2, he3, mat2_one, mat2_mul, mat2_smul, mat2_add]
    congr 1 <;> (apply Complex.ext <;> simp [Complex.real_smul] <;> ring)
  rw [hmk, Matrix.det_fin_two, mat2_00, mat2_11, mat2_01, mat2_10]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private lemma mvDetReal_eq_mat21 (x : CliffordAlgebra (realCliffordForm 2 1)) :
    mvDetReal x =
      Matrix.det (realCliffordTwoOneEquivMatrixProd x).1 *
        Matrix.det (realCliffordTwoOneEquivMatrixProd x).2 := by
  rw [eq_mkMV 2 1 rfl x, mvDetReal_mkMV]
  simp only [sigWeight_21]
  set a₀ := coeff₀ 2 1 x; set a₁ := coeff₁ 2 1 rfl x
  set a₂ := coeff₂ 2 1 rfl x; set a₃ := coeff₃ 2 1 rfl x
  set a₁₂ := coeff₁₂ 2 1 rfl x; set a₁₃ := coeff₁₃ 2 1 rfl x
  set a₂₃ := coeff₂₃ 2 1 rfl x; set a₁₂₃ := coeff₁₂₃ 2 1 rfl x
  have he1 : realCliffordTwoOneEquivMatrixProd (e₁ 2 1 rfl) =
      (mat2 (0 : ℝ) 1 1 0, mat2 (0 : ℝ) (-1) (-1) 0) := by
    rw [e₁_def, basisVec_def, realCliffordTwoOneEquivMatrixProd_ι]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [mat2]
  have he2 : realCliffordTwoOneEquivMatrixProd (e₂ 2 1 rfl) =
      (mat2 (1 : ℝ) 0 0 (-1), mat2 (1 : ℝ) 0 0 (-1)) := by
    rw [e₂_def, basisVec_def, realCliffordTwoOneEquivMatrixProd_ι]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [mat2]
  have he3 : realCliffordTwoOneEquivMatrixProd (e₃ 2 1 rfl) =
      (mat2 (0 : ℝ) 1 (-1) 0, mat2 (0 : ℝ) 1 (-1) 0) := by
    rw [e₃_def, basisVec_def, realCliffordTwoOneEquivMatrixProd_ι]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [mat2]
  have hmk : realCliffordTwoOneEquivMatrixProd
      (mkMV 2 1 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      (mat2 (a₀ + a₂ - a₁₃ + a₁₂₃) (a₁ + a₃ - a₁₂ + a₂₃)
         (a₁ - a₃ + a₁₂ + a₂₃) (a₀ - a₂ + a₁₃ + a₁₂₃),
       mat2 (a₀ + a₂ + a₁₃ - a₁₂₃) (-a₁ + a₃ + a₁₂ + a₂₃)
         (-a₁ - a₃ - a₁₂ + a₂₃) (a₀ - a₂ - a₁₃ - a₁₂₃)) := by
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) =
        (mat2 1 0 0 1, mat2 1 0 0 1) := by
      ext1 <;> exact mat2_one
    simp only [mkMV_def, e₁₂_def, e₁₃_def, e₂₃_def, pseudoscalarI_def,
      map_add, map_smul, map_mul, Algebra.algebraMap_eq_smul_one, map_one, hone,
      he1, he2, he3, Prod.smul_mk, Prod.mk_mul_mk, Prod.mk_add_mk,
      mat2_mul, mat2_smul, mat2_add, smul_eq_mul]
    ext1 <;> congr 1 <;> ring
  rw [hmk, Matrix.det_fin_two, Matrix.det_fin_two]
  dsimp only
  simp only [mat2_00, mat2_11, mat2_01, mat2_10]
  ring

private def pauli1C : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 1 1 0
private def pauli2C : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 (-Complex.I) Complex.I 0
private def pauli3C : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 0 (-1)

private noncomputable def rep30 :
    CliffordAlgebra (realCliffordForm 3 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift (realCliffordForm 3 0)
    ⟨{ toFun := fun x => x 0 • pauli1C + x 1 • pauli2C + x 2 • pauli3C
       map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
       map_smul' := fun c x => by
         simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }, by
      intro x; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hq : realCliffordForm 3 0 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [realCliffordForm_apply, Fin.sum_univ_three]
        have w0 : realCliffordWeight 3 0 0 = 1 := realCliffordWeight_of_lt (by decide)
        have w1 : realCliffordWeight 3 0 1 = 1 := realCliffordWeight_of_lt (by decide)
        have w2 : realCliffordWeight 3 0 2 = 1 := realCliffordWeight_of_lt (by decide)
        rw [w0, w1, w2]; ring
      rw [hq]
      simp only [pauli1C, pauli2C, pauli3C, Algebra.algebraMap_eq_smul_one, mat2_one,
        mat2_smul, mat2_add, mat2_mul]
      congr 1 <;> (apply Complex.ext <;> simp [Complex.real_smul, sq] <;> ring)⟩

private lemma mvDetReal_eq_rep30 (x : CliffordAlgebra (realCliffordForm 3 0)) :
    mvDetReal x = Complex.normSq (Matrix.det (rep30 x)) := by
  rw [eq_mkMV 3 0 rfl x, mvDetReal_mkMV]
  simp only [sigWeight_30]
  have he1 : rep30 (e₁ 3 0 rfl) = pauli1C := by
    rw [e₁_def, basisVec_def]; unfold rep30; rw [CliffordAlgebra.lift_ι_apply]; simp [Fin.ext_iff]
  have he2 : rep30 (e₂ 3 0 rfl) = pauli2C := by
    rw [e₂_def, basisVec_def]; unfold rep30; rw [CliffordAlgebra.lift_ι_apply]; simp [Fin.ext_iff]
  have he3 : rep30 (e₃ 3 0 rfl) = pauli3C := by
    rw [e₃_def, basisVec_def]; unfold rep30; rw [CliffordAlgebra.lift_ι_apply]; simp [Fin.ext_iff]
  set a₀ := coeff₀ 3 0 x; set a₁ := coeff₁ 3 0 rfl x
  set a₂ := coeff₂ 3 0 rfl x; set a₃ := coeff₃ 3 0 rfl x
  set a₁₂ := coeff₁₂ 3 0 rfl x; set a₁₃ := coeff₁₃ 3 0 rfl x
  set a₂₃ := coeff₂₃ 3 0 rfl x; set a₁₂₃ := coeff₁₂₃ 3 0 rfl x
  have hmk : rep30 (mkMV 3 0 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mat2 ⟨a₀ + a₃, a₁₂₃ + a₁₂⟩ ⟨a₁ - a₁₃, -a₂ + a₂₃⟩
        ⟨a₁ + a₁₃, a₂ + a₂₃⟩ ⟨a₀ - a₃, a₁₂₃ - a₁₂⟩ := by
    simp only [mkMV_def, e₁₂_def, e₁₃_def, e₂₃_def, pseudoscalarI_def,
      map_add, map_smul, map_mul, Algebra.algebraMap_eq_smul_one, map_one,
      he1, he2, he3, pauli1C, pauli2C, pauli3C, mat2_one, mat2_mul, mat2_smul, mat2_add]
    congr 1 <;> (apply Complex.ext <;> simp [Complex.real_smul] <;> ring)
  rw [hmk, Matrix.det_fin_two, mat2_00, mat2_11, mat2_01, mat2_10]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Multiplicativity of the scalar determinant `mvDetReal (x * y) = mvDetReal x * mvDetReal y`
in any 3D real Clifford algebra (`Appendix A`). -/
theorem mvDetReal_mul (p q : ℕ) (hpq : p + q = 3)
    (x y : CliffordAlgebra (realCliffordForm p q)) :
    mvDetReal (x * y) = mvDetReal x * mvDetReal y := by
  have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hp_cases with rfl | rfl | rfl | rfl
  · obtain rfl : q = 3 := by omega
    simp only [mvDetReal_eq_quat03, map_mul, Prod.fst_mul, Prod.snd_mul]
    ring
  · obtain rfl : q = 2 := by omega
    simp only [mvDetReal_eq_mat12, map_mul, Matrix.det_mul]
  · obtain rfl : q = 1 := by omega
    simp only [mvDetReal_eq_mat21, map_mul, Prod.fst_mul, Prod.snd_mul, Matrix.det_mul]
    ring
  · obtain rfl : q = 0 := by omega
    simp only [mvDetReal_eq_rep30, map_mul, Matrix.det_mul]

/-- Multiplicativity of the multivector determinant `Det(x * y) = Det(x) * Det(y)` in 3D real
Clifford algebras (`Appendix A`). -/
theorem mvDet_mul (p q : ℕ) (hpq : p + q = 3)
    (x y : CliffordAlgebra (realCliffordForm p q)) :
    mvDet (x * y) = mvDet x * mvDet y := by
  rw [mvDet_eq_algebraMap_mvDetReal p q hpq (x * y),
    mvDet_eq_algebraMap_mvDetReal p q hpq x,
    mvDet_eq_algebraMap_mvDetReal p q hpq y,
    mvDetReal_mul p q hpq x y, map_mul]

/-! ### 3. Explicit Multivector Inverse `mvInv` (`Eq. (7.6)`) -/

/-- Explicit multivector inverse `x⁻¹ = (Det x)⁻¹ • Adj(x)` in 3D Clifford algebras
(`Eq. (7.6)`). -/
noncomputable def mvInv {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  (mvDetReal x)⁻¹ • mvAdj x

theorem mvInv_def {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    mvInv x = (mvDetReal x)⁻¹ • mvAdj x := by
  unfold mvInv; rfl

theorem mul_mvInv (p q : ℕ) (hpq : p + q = 3)
    {x : CliffordAlgebra (realCliffordForm p q)} (hdet : mvDetReal x ≠ 0) :
    x * mvInv x = 1 := by
  have hprod : x * mvAdj x = mvDet x := by
    rw [mvDet_def, mvAdj_def]
    simp only [mul_assoc]
  rw [mvInv_def, mul_smul_comm, hprod, mvDet_eq_algebraMap_mvDetReal p q hpq x,
    Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hdet, one_smul]

theorem mvInv_mul (p q : ℕ) (hpq : p + q = 3)
    {x : CliffordAlgebra (realCliffordForm p q)} (hdet : mvDetReal x ≠ 0) :
    mvInv x * x = 1 := by
  have hright : x * mvInv x = 1 := mul_mvInv p q hpq hdet
  have hsurj : Function.Surjective (LinearMap.mulLeft ℝ x) := by
    intro y
    refine ⟨mvInv x * y, ?_⟩
    rw [LinearMap.mulLeft_apply, ← mul_assoc, hright, one_mul]
  have hinj : Function.Injective (LinearMap.mulLeft ℝ x) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  apply hinj
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, hright, one_mul, mul_one]

end Papers.arxiv_2104_01905
