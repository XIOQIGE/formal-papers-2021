module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owe Axelsson, Maeddeh Pourbagher, Davod
   Khojasteh Salkuyeh, "Robust iteration methods for complex systems with an indefinite matrix
   term", arXiv:2110.00537v1, https://arxiv.org/abs/2110.00537v1. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic

/-!
# Definitions for Matrix Splitting Methods for Indefinite Complex Systems

Core definitions and algebraic/spectral API for the complex symmetric linear systems with an
indefinite real part studied in Axelsson, Pourbagher, and Salkuyeh (`arXiv:2110.00537v1`):

1. **System and block formulations**: complex indefinite system `A = (W₁ - W₂) + i T`, two-by-two
   real block system `realFormMatrix`, and PRESB preconditioner `presbMatrix`.
2. **Hermitian positive-definite square roots**: `posDefSqrt`, `posDefInvSqrt`, and symmetric
   similarity scaling `scaledMat W T = T⁻¹ᐟ² W T⁻¹ᐟ²`.
3. **Alternating matrix splitting schemes**: Method I (`methodISweep`, `methodIM`, `methodIN`,
   `methodIB`, `methodIG`), Method II (`methodIISweep`, `methodIIM`, `methodIIN`, `methodIIB`,
   `methodIIG`), Method III (`methodIIISweep`, `methodIIIM`, `methodIIIN`, `methodIIIB`,
   `methodIIIG`), and SNSS (`snssM`, `snssN`).

## Main declarations

- `Papers.arxiv_2110_00537.systemMatrix`, `Papers.arxiv_2110_00537.realFormMatrix`,
  `Papers.arxiv_2110_00537.presbMatrix`, `Papers.arxiv_2110_00537.realToComplexMatrix`,
  `Papers.arxiv_2110_00537.posDef_realToComplexMatrix`,
  `Papers.arxiv_2110_00537.posDefSqrt`, `Papers.arxiv_2110_00537.posDefInvSqrt`,
  `Papers.arxiv_2110_00537.scaledMat`.
- `Papers.arxiv_2110_00537.methodISweep`, `Papers.arxiv_2110_00537.methodIM`,
  `Papers.arxiv_2110_00537.methodIN`, `Papers.arxiv_2110_00537.methodIB`,
  `Papers.arxiv_2110_00537.methodIG`.
- `Papers.arxiv_2110_00537.methodIISweep`, `Papers.arxiv_2110_00537.methodIIM`,
  `Papers.arxiv_2110_00537.methodIIN`, `Papers.arxiv_2110_00537.methodIIB`,
  `Papers.arxiv_2110_00537.methodIIG`.
- `Papers.arxiv_2110_00537.methodIIISweep`, `Papers.arxiv_2110_00537.methodIIIM`,
  `Papers.arxiv_2110_00537.methodIIIN`, `Papers.arxiv_2110_00537.methodIIIB`,
  `Papers.arxiv_2110_00537.methodIIIG`, `Papers.arxiv_2110_00537.snssM`,
  `Papers.arxiv_2110_00537.snssN`.

## Source correspondence

- `OA-MP-DKS.tex` (`arXiv:2110.00537v1`):
  - Section 1, Eqs. (1)–(3): `systemMatrix`, `realFormMatrix`,
    `presbMatrix`, `snssM`, `snssN`.
  - Section 2, Eq. (4): `methodISweep`, `methodIM`, `methodIN`,
    `methodIB`, `methodIG`.
  - Section 2, Eqs. (6)–(7): `methodIISweep`, `methodIIM`,
    `methodIIN`, `methodIIB`, `methodIIG`.
  - Section 2, Eq. (8): `methodIIISweep`, `methodIIIM`,
    `methodIIIN`, `methodIIIB`, `methodIIIG`.

## Formalization notes

- In `OA-MP-DKS.tex`, line 320 displays the Method III shift vector without inverse exponents and
  with reversed factor order; `methodIIIG` defines the exact shift `(2α - 1) i (α T - i W₁)⁻¹ T
  (α T + i W₂)⁻¹ b = -M⁻¹ b` matching `x^{(k+1)} = B x^{(k)} - g`.
-/

public section

open Matrix Complex Unitary
open scoped ComplexOrder

namespace Papers.arxiv_2110_00537

section SystemAndBlockMatrices

variable {n : Type*}

/-- The complex system matrix `A = (W₁ - W₂) + i T` with indefinite real part `W₁ - W₂` and
positive definite imaginary part `T`. -/
noncomputable def systemMatrix (W₁ W₂ T : Matrix n n ℂ) : Matrix n n ℂ :=
  (W₁ - W₂) + Complex.I • T

/-- Definitional unfolding of `systemMatrix`. -/
theorem systemMatrix_def (W₁ W₂ T : Matrix n n ℂ) :
    systemMatrix W₁ W₂ T = (W₁ - W₂) + Complex.I • T := by rfl

/-- The two-by-two real block matrix `[[K, -ω M], [ω M, K]]` equivalent to `(K + i ω M) u = f`. -/
def realFormMatrix {R : Type*} [Ring R] (K M : Matrix n n R) (ω : R) :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks K (-(ω • M)) (ω • M) K

/-- Definitional unfolding of `realFormMatrix`. -/
theorem realFormMatrix_def {R : Type*} [Ring R] (K M : Matrix n n R) (ω : R) :
    realFormMatrix K M ω = Matrix.fromBlocks K (-(ω • M)) (ω • M) K := by rfl

/-- The PRESB preconditioning matrix `[[K, -ω M], [ω M, K + 2 ω M]]`. -/
def presbMatrix {R : Type*} [Ring R] (K M : Matrix n n R) (ω : R) :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks K (-(ω • M)) (ω • M) (K + (2 : R) • (ω • M))

/-- Definitional unfolding of `presbMatrix`. -/
theorem presbMatrix_def {R : Type*} [Ring R] (K M : Matrix n n R) (ω : R) :
    presbMatrix K M ω = Matrix.fromBlocks K (-(ω • M)) (ω • M) (K + (2 : R) • (ω • M)) := by rfl

/-- Real-to-complex entrywise embedding `M.map Complex.ofReal`. -/
noncomputable def realToComplexMatrix (M : Matrix n n ℝ) : Matrix n n ℂ :=
  M.map Complex.ofReal

/-- Definitional unfolding of `realToComplexMatrix`. -/
theorem realToComplexMatrix_def (M : Matrix n n ℝ) :
    realToComplexMatrix M = M.map Complex.ofReal := by rfl

/-- Entrywise evaluation of `realToComplexMatrix`. -/
@[simp, grind =]
theorem realToComplexMatrix_apply (M : Matrix n n ℝ) (i j : n) :
    realToComplexMatrix M i j = (M i j : ℂ) := by rfl

/-- `realToComplexMatrix` preserves `1`. -/
@[simp]
theorem realToComplexMatrix_one [DecidableEq n] :
    realToComplexMatrix (1 : Matrix n n ℝ) = (1 : Matrix n n ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- `realToComplexMatrix` preserves addition. -/
@[simp]
theorem realToComplexMatrix_add (A B : Matrix n n ℝ) :
    realToComplexMatrix (A + B) = realToComplexMatrix A + realToComplexMatrix B := by
  ext i j; simp

/-- `realToComplexMatrix` preserves subtraction. -/
@[simp]
theorem realToComplexMatrix_sub (A B : Matrix n n ℝ) :
    realToComplexMatrix (A - B) = realToComplexMatrix A - realToComplexMatrix B := by
  ext i j; simp

/-- `realToComplexMatrix` preserves real scalar multiplication. -/
@[simp]
theorem realToComplexMatrix_smul (c : ℝ) (A : Matrix n n ℝ) :
    realToComplexMatrix (c • A) = (c : ℂ) • realToComplexMatrix A := by
  ext i j; simp

/-- `realToComplexMatrix` preserves matrix multiplication. -/
@[simp]
theorem realToComplexMatrix_mul [Fintype n] (A B : Matrix n n ℝ) :
    realToComplexMatrix (A * B) = realToComplexMatrix A * realToComplexMatrix B := by
  ext i j; simp [Matrix.mul_apply]

/-- A real symmetric positive definite matrix embeds as a complex Hermitian positive definite
matrix. -/
theorem posDef_realToComplexMatrix [Finite n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    (realToComplexMatrix M).PosDef := by
  cases nonempty_fintype n
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun z hz ↦ ?_⟩
  · ext i j
    have hsym : M j i = M i j := by simpa using hM.isHermitian.apply i j
    simp [Matrix.conjTranspose_apply, hsym]
  · have hsym : M.IsSymm := by simpa using hM.isHermitian
    rw [realToComplexMatrix_def, hsym.star_dotProduct_map_ofReal_mulVec_eq_ofReal z]
    exact_mod_cast hM.complexQuadForm_pos hz

end SystemAndBlockMatrices

section SquareRootAndScaling

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Principal Hermitian positive-definite square root `T¹ᐟ²` constructed via the Hermitian
spectral functional calculus. -/
noncomputable def posDefSqrt {T : Matrix n n ℂ} (hT : T.PosDef) : Matrix n n ℂ :=
  hT.isHermitian.cfc Real.sqrt

/-- Definitional unfolding of `posDefSqrt`. -/
theorem posDefSqrt_def {T : Matrix n n ℂ} (hT : T.PosDef) :
    posDefSqrt hT = hT.isHermitian.cfc Real.sqrt := by rfl

/-- Principal Hermitian positive-definite inverse square root `T⁻¹ᐟ²`. -/
noncomputable def posDefInvSqrt {T : Matrix n n ℂ} (hT : T.PosDef) : Matrix n n ℂ :=
  hT.isHermitian.cfc fun x ↦ (Real.sqrt x)⁻¹

/-- Definitional unfolding of `posDefInvSqrt`. -/
theorem posDefInvSqrt_def {T : Matrix n n ℂ} (hT : T.PosDef) :
    posDefInvSqrt hT = hT.isHermitian.cfc fun x ↦ (Real.sqrt x)⁻¹ := by rfl

/-- `posDefSqrt hT` is positive definite. -/
theorem posDefSqrt_posDef {T : Matrix n n ℂ} (hT : T.PosDef) :
    (posDefSqrt hT).PosDef := by
  rw [posDefSqrt_def, IsHermitian.cfc, conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff isUnit_coe, Matrix.posDef_diagonal_iff]
  intro i
  simpa using Real.sqrt_pos.mpr (hT.eigenvalues_pos i)

/-- `posDefInvSqrt hT` is positive definite. -/
theorem posDefInvSqrt_posDef {T : Matrix n n ℂ} (hT : T.PosDef) :
    (posDefInvSqrt hT).PosDef := by
  rw [posDefInvSqrt_def, IsHermitian.cfc, conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff isUnit_coe, Matrix.posDef_diagonal_iff]
  intro i
  simpa using inv_pos.mpr (Real.sqrt_pos.mpr (hT.eigenvalues_pos i))

/-- `posDefSqrt hT` is invertible. -/
theorem posDefSqrt_isUnit {T : Matrix n n ℂ} (hT : T.PosDef) :
    IsUnit (posDefSqrt hT) :=
  (posDefSqrt_posDef hT).isUnit

/-- `posDefInvSqrt hT` is invertible. -/
theorem posDefInvSqrt_isUnit {T : Matrix n n ℂ} (hT : T.PosDef) :
    IsUnit (posDefInvSqrt hT) :=
  (posDefInvSqrt_posDef hT).isUnit

/-- `posDefSqrt hT * posDefSqrt hT = T`. -/
theorem posDefSqrt_mul_self {T : Matrix n n ℂ} (hT : T.PosDef) :
    posDefSqrt hT * posDefSqrt hT = T := by
  rw [posDefSqrt_def, IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  conv_rhs => rw [hT.isHermitian.spectral_theorem]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast Real.mul_self_sqrt (hT.eigenvalues_pos i).le
  · simp [hij]

omit [Fintype n] in
private lemma diagonal_eq_one_of_forall {f : n → ℂ} (hf : ∀ i, f i = 1) :
    diagonal f = (1 : Matrix n n ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hf]
  · simp [hij]

/-- `posDefInvSqrt hT * posDefInvSqrt hT = T⁻¹`. -/
theorem posDefInvSqrt_mul_self {T : Matrix n n ℂ} (hT : T.PosDef) :
    posDefInvSqrt hT * posDefInvSqrt hT = T⁻¹ := by
  have h1 : (posDefSqrt hT * posDefSqrt hT) * (posDefInvSqrt hT * posDefInvSqrt hT) = 1 := by
    rw [posDefSqrt_def, posDefInvSqrt_def, IsHermitian.cfc, IsHermitian.cfc]
    simp only [← map_mul, diagonal_mul_diagonal]
    rw [diagonal_eq_one_of_forall fun i ↦ ?_, map_one]
    have hpos : Real.sqrt (hT.isHermitian.eigenvalues i) ≠ 0 :=
      (Real.sqrt_pos.mpr (hT.eigenvalues_pos i)).ne'
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast (by field_simp [hpos] :
      (Real.sqrt (hT.isHermitian.eigenvalues i) * Real.sqrt (hT.isHermitian.eigenvalues i)) *
      ((Real.sqrt (hT.isHermitian.eigenvalues i))⁻¹ *
        (Real.sqrt (hT.isHermitian.eigenvalues i))⁻¹) = 1)
  rw [posDefSqrt_mul_self hT] at h1
  exact hT.isUnit.mul_left_cancel (by
    rw [h1, Matrix.mul_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT.isUnit)])

/-- `posDefSqrt hT * posDefInvSqrt hT = 1`. -/
theorem posDefSqrt_mul_posDefInvSqrt {T : Matrix n n ℂ} (hT : T.PosDef) :
    posDefSqrt hT * posDefInvSqrt hT = 1 := by
  rw [posDefSqrt_def, posDefInvSqrt_def, IsHermitian.cfc, IsHermitian.cfc,
    ← map_mul, diagonal_mul_diagonal, diagonal_eq_one_of_forall fun i ↦ ?_, map_one]
  have hpos : Real.sqrt (hT.isHermitian.eigenvalues i) ≠ 0 :=
    (Real.sqrt_pos.mpr (hT.eigenvalues_pos i)).ne'
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  exact_mod_cast mul_inv_cancel₀ hpos

/-- `posDefInvSqrt hT * posDefSqrt hT = 1`. -/
theorem posDefInvSqrt_mul_posDefSqrt {T : Matrix n n ℂ} (hT : T.PosDef) :
    posDefInvSqrt hT * posDefSqrt hT = 1 := by
  rw [posDefSqrt_def, posDefInvSqrt_def, IsHermitian.cfc, IsHermitian.cfc,
    ← map_mul, diagonal_mul_diagonal, diagonal_eq_one_of_forall fun i ↦ ?_, map_one]
  have hpos : Real.sqrt (hT.isHermitian.eigenvalues i) ≠ 0 :=
    (Real.sqrt_pos.mpr (hT.eigenvalues_pos i)).ne'
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  exact_mod_cast inv_mul_cancel₀ hpos

/-- Inverse of `posDefSqrt hT` equals `posDefInvSqrt hT`. -/
theorem posDefSqrt_inv {T : Matrix n n ℂ} (hT : T.PosDef) :
    (posDefSqrt hT)⁻¹ = posDefInvSqrt hT :=
  (posDefSqrt_isUnit hT).mul_left_cancel (by
    rw [Matrix.mul_nonsing_inv _ ((posDefSqrt hT).isUnit_iff_isUnit_det.mp (posDefSqrt_isUnit hT)),
      posDefSqrt_mul_posDefInvSqrt hT])

/-- The symmetrically scaled matrix `Ŵ = T⁻¹ᐟ² W T⁻¹ᐟ²`. -/
noncomputable def scaledMat (W : Matrix n n ℂ) {T : Matrix n n ℂ} (hT : T.PosDef) :
    Matrix n n ℂ :=
  posDefInvSqrt hT * W * posDefInvSqrt hT

/-- Definitional unfolding of `scaledMat`. -/
theorem scaledMat_def (W : Matrix n n ℂ) {T : Matrix n n ℂ} (hT : T.PosDef) :
    scaledMat W hT = posDefInvSqrt hT * W * posDefInvSqrt hT := by rfl

/-- If `W` and `T` are positive definite, then `scaledMat W hT` is positive definite. -/
theorem scaledMat_posDef {W T : Matrix n n ℂ} (hW : W.PosDef) (hT : T.PosDef) :
    (scaledMat W hT).PosDef := by
  have hinv := posDefInvSqrt_posDef hT
  have hstar : star (posDefInvSqrt hT) = posDefInvSqrt hT := hinv.isHermitian.eq
  have hconj : (star (posDefInvSqrt hT) * W * posDefInvSqrt hT).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (posDefInvSqrt_isUnit hT)).mpr hW
  rw [scaledMat_def]
  nth_rw 1 [← hstar]
  exact hconj

/-- Reconstruction `T¹ᐟ² Ŵ T¹ᐟ² = W`. -/
theorem posDefSqrt_mul_scaledMat_mul_posDefSqrt (W : Matrix n n ℂ) {T : Matrix n n ℂ}
    (hT : T.PosDef) :
    posDefSqrt hT * scaledMat W hT * posDefSqrt hT = W := by
  rw [scaledMat_def]
  calc posDefSqrt hT * (posDefInvSqrt hT * W * posDefInvSqrt hT) * posDefSqrt hT
      = (posDefSqrt hT * posDefInvSqrt hT) * W * (posDefInvSqrt hT * posDefSqrt hT) := by
          simp only [Matrix.mul_assoc]
    _ = W := by rw [posDefSqrt_mul_posDefInvSqrt hT, posDefInvSqrt_mul_posDefSqrt hT,
          Matrix.one_mul, Matrix.mul_one]

end SquareRootAndScaling

section IterationMethods

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- First half-step of Method I: `(W₁ + i T)⁻¹ *ᵥ (W₂ *ᵥ x + b)`. -/
noncomputable def methodIHalfStep (W₁ W₂ T : Matrix n n ℂ) (b x : n → ℂ) : n → ℂ :=
  (W₁ + Complex.I • T)⁻¹ *ᵥ (W₂ *ᵥ x + b)

/-- Definitional unfolding of `methodIHalfStep`. -/
theorem methodIHalfStep_def (W₁ W₂ T : Matrix n n ℂ) (b x : n → ℂ) :
    methodIHalfStep W₁ W₂ T b x = (W₁ + Complex.I • T)⁻¹ *ᵥ (W₂ *ᵥ x + b) := by rfl

/-- Full step `x^{(k+1)}` of Method I (Eq. (4)). -/
noncomputable def methodISweep (W₁ W₂ T : Matrix n n ℂ) (b x : n → ℂ) : n → ℂ :=
  (W₂ - Complex.I • T)⁻¹ *ᵥ (W₁ *ᵥ methodIHalfStep W₁ W₂ T b x - b)

/-- Definitional unfolding of `methodISweep`. -/
theorem methodISweep_def (W₁ W₂ T : Matrix n n ℂ) (b x : n → ℂ) :
    methodISweep W₁ W₂ T b x =
      (W₂ - Complex.I • T)⁻¹ *ᵥ (W₁ *ᵥ methodIHalfStep W₁ W₂ T b x - b) := by rfl

/-- Preconditioner matrix `M = i (W₁ + i T) T⁻¹ (W₂ - i T)` of Method I. -/
noncomputable def methodIM (W₁ W₂ T : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • ((W₁ + Complex.I • T) * T⁻¹ * (W₂ - Complex.I • T))

/-- Definitional unfolding of `methodIM`. -/
theorem methodIM_def (W₁ W₂ T : Matrix n n ℂ) :
    methodIM W₁ W₂ T = Complex.I • ((W₁ + Complex.I • T) * T⁻¹ * (W₂ - Complex.I • T)) := by rfl

/-- Remainder matrix `N = i W₁ T⁻¹ W₂` of Method I. -/
noncomputable def methodIN (W₁ W₂ T : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • (W₁ * T⁻¹ * W₂)

/-- Definitional unfolding of `methodIN`. -/
theorem methodIN_def (W₁ W₂ T : Matrix n n ℂ) :
    methodIN W₁ W₂ T = Complex.I • (W₁ * T⁻¹ * W₂) := by rfl

/-- Iteration matrix `B = M⁻¹ N` of Method I. -/
noncomputable def methodIB (W₁ W₂ T : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.splittingIterMatrix (methodIM W₁ W₂ T) (methodIN W₁ W₂ T)

/-- Definitional unfolding of `methodIB`. -/
theorem methodIB_def (W₁ W₂ T : Matrix n n ℂ) :
    methodIB W₁ W₂ T = Matrix.splittingIterMatrix (methodIM W₁ W₂ T) (methodIN W₁ W₂ T) := by rfl

/-- Shift vector `g = i (W₂ - i T)⁻¹ T (W₁ + i T)⁻¹ *ᵥ b` of Method I. -/
noncomputable def methodIG (W₁ W₂ T : Matrix n n ℂ) (b : n → ℂ) : n → ℂ :=
  (Complex.I • ((W₂ - Complex.I • T)⁻¹ * T * (W₁ + Complex.I • T)⁻¹)) *ᵥ b

/-- Definitional unfolding of `methodIG`. -/
theorem methodIG_def (W₁ W₂ T : Matrix n n ℂ) (b : n → ℂ) :
    methodIG W₁ W₂ T b =
      (Complex.I • ((W₂ - Complex.I • T)⁻¹ * T * (W₁ + Complex.I • T)⁻¹)) *ᵥ b := by rfl

/-- First half-step of Method II: `(T - i W₁)⁻¹ *ᵥ (-i W₂ *ᵥ x - i b)`. -/
noncomputable def methodIIHalfStep (W₁ W₂ T : Matrix n n ℂ) (b x : n → ℂ) : n → ℂ :=
  (T - Complex.I • W₁)⁻¹ *ᵥ (-(Complex.I • (W₂ *ᵥ x)) - Complex.I • b)

/-- Definitional unfolding of `methodIIHalfStep`. -/
theorem methodIIHalfStep_def (W₁ W₂ T : Matrix n n ℂ) (b x : n → ℂ) :
    methodIIHalfStep W₁ W₂ T b x =
      (T - Complex.I • W₁)⁻¹ *ᵥ (-(Complex.I • (W₂ *ᵥ x)) - Complex.I • b) := by rfl

/-- Full step `x^{(k+1)}` of Method II (Eq. (6)). -/
noncomputable def methodIISweep (W₁ W₂ T : Matrix n n ℂ) (b x : n → ℂ) : n → ℂ :=
  (T + Complex.I • W₂)⁻¹ *ᵥ (Complex.I • (W₁ *ᵥ methodIIHalfStep W₁ W₂ T b x) - Complex.I • b)

/-- Definitional unfolding of `methodIISweep`. -/
theorem methodIISweep_def (W₁ W₂ T : Matrix n n ℂ) (b x : n → ℂ) :
    methodIISweep W₁ W₂ T b x =
      (T + Complex.I • W₂)⁻¹ *ᵥ
        (Complex.I • (W₁ *ᵥ methodIIHalfStep W₁ W₂ T b x) - Complex.I • b) := by rfl

/-- Preconditioner matrix `M = i (T - i W₁) T⁻¹ (T + i W₂)` of Method II. -/
noncomputable def methodIIM (W₁ W₂ T : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • ((T - Complex.I • W₁) * T⁻¹ * (T + Complex.I • W₂))

/-- Definitional unfolding of `methodIIM`. -/
theorem methodIIM_def (W₁ W₂ T : Matrix n n ℂ) :
    methodIIM W₁ W₂ T = Complex.I • ((T - Complex.I • W₁) * T⁻¹ * (T + Complex.I • W₂)) := by rfl

/-- Remainder matrix `N = i W₁ T⁻¹ W₂` of Method II. -/
noncomputable def methodIIN (W₁ W₂ T : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • (W₁ * T⁻¹ * W₂)

/-- Definitional unfolding of `methodIIN`. -/
theorem methodIIN_def (W₁ W₂ T : Matrix n n ℂ) :
    methodIIN W₁ W₂ T = Complex.I • (W₁ * T⁻¹ * W₂) := by rfl

/-- Iteration matrix `B = M⁻¹ N` of Method II (Eq. (7)). -/
noncomputable def methodIIB (W₁ W₂ T : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.splittingIterMatrix (methodIIM W₁ W₂ T) (methodIIN W₁ W₂ T)

/-- Definitional unfolding of `methodIIB`. -/
theorem methodIIB_def (W₁ W₂ T : Matrix n n ℂ) :
    methodIIB W₁ W₂ T = Matrix.splittingIterMatrix (methodIIM W₁ W₂ T) (methodIIN W₁ W₂ T) := by rfl

/-- Shift vector `g = i (T + i W₂)⁻¹ T (T - i W₁)⁻¹ *ᵥ b` of Method II. -/
noncomputable def methodIIG (W₁ W₂ T : Matrix n n ℂ) (b : n → ℂ) : n → ℂ :=
  (Complex.I • ((T + Complex.I • W₂)⁻¹ * T * (T - Complex.I • W₁)⁻¹)) *ᵥ b

/-- Definitional unfolding of `methodIIG`. -/
theorem methodIIG_def (W₁ W₂ T : Matrix n n ℂ) (b : n → ℂ) :
    methodIIG W₁ W₂ T b =
      (Complex.I • ((T + Complex.I • W₂)⁻¹ * T * (T - Complex.I • W₁)⁻¹)) *ᵥ b := by rfl

/-- First half-step of Method III (Eq. (8)):
`(α T + i W₂)⁻¹ *ᵥ (((α - 1) T + i W₁) *ᵥ x - i b)`. -/
noncomputable def methodIIIHalfStep (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) (b x : n → ℂ) : n → ℂ :=
  ((α : ℂ) • T + Complex.I • W₂)⁻¹ *ᵥ
    ((((α - 1 : ℝ) : ℂ) • T + Complex.I • W₁) *ᵥ x - Complex.I • b)

/-- Definitional unfolding of `methodIIIHalfStep`. -/
theorem methodIIIHalfStep_def (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) (b x : n → ℂ) :
    methodIIIHalfStep W₁ W₂ T α b x =
      ((α : ℂ) • T + Complex.I • W₂)⁻¹ *ᵥ
        ((((α - 1 : ℝ) : ℂ) • T + Complex.I • W₁) *ᵥ x - Complex.I • b) := by rfl

/-- Full step `x^{(k+1)}` of Method III (Eq. (8)). -/
noncomputable def methodIIISweep (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) (b x : n → ℂ) : n → ℂ :=
  ((α : ℂ) • T - Complex.I • W₁)⁻¹ *ᵥ
    ((((α - 1 : ℝ) : ℂ) • T - Complex.I • W₂) *ᵥ methodIIIHalfStep W₁ W₂ T α b x - Complex.I • b)

/-- Definitional unfolding of `methodIIISweep`. -/
theorem methodIIISweep_def (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) (b x : n → ℂ) :
    methodIIISweep W₁ W₂ T α b x =
      ((α : ℂ) • T - Complex.I • W₁)⁻¹ *ᵥ
        ((((α - 1 : ℝ) : ℂ) • T - Complex.I • W₂) *ᵥ
          methodIIIHalfStep W₁ W₂ T α b x - Complex.I • b) := by rfl

/-- Preconditioner matrix `M = ((1 - 2α) i)⁻¹ (α T + i W₂) T⁻¹ (α T - i W₁)` of Method III. -/
noncomputable def methodIIIM (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) : Matrix n n ℂ :=
  ((((1 - 2 * α : ℝ) : ℂ) * Complex.I)⁻¹) •
    (((α : ℂ) • T + Complex.I • W₂) * T⁻¹ * ((α : ℂ) • T - Complex.I • W₁))

/-- Definitional unfolding of `methodIIIM`. -/
theorem methodIIIM_def (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) :
    methodIIIM W₁ W₂ T α =
      ((((1 - 2 * α : ℝ) : ℂ) * Complex.I)⁻¹) •
        (((α : ℂ) • T + Complex.I • W₂) * T⁻¹ * ((α : ℂ) • T - Complex.I • W₁)) := by rfl

/-- Remainder matrix `N = ((1 - 2α) i)⁻¹ ((1 - α) T - i W₂) T⁻¹ ((1 - α) T + i W₁)` of
Method III. -/
noncomputable def methodIIIN (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) : Matrix n n ℂ :=
  ((((1 - 2 * α : ℝ) : ℂ) * Complex.I)⁻¹) •
    ((((1 - α : ℝ) : ℂ) • T - Complex.I • W₂) * T⁻¹ * (((1 - α : ℝ) : ℂ) • T + Complex.I • W₁))

/-- Definitional unfolding of `methodIIIN`. -/
theorem methodIIIN_def (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) :
    methodIIIN W₁ W₂ T α =
      ((((1 - 2 * α : ℝ) : ℂ) * Complex.I)⁻¹) •
        ((((1 - α : ℝ) : ℂ) • T - Complex.I • W₂) * T⁻¹ *
          (((1 - α : ℝ) : ℂ) • T + Complex.I • W₁)) := by rfl

/-- Iteration matrix `B = M⁻¹ N` of Method III. -/
noncomputable def methodIIIB (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) : Matrix n n ℂ :=
  Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T α) (methodIIIN W₁ W₂ T α)

/-- Definitional unfolding of `methodIIIB`. -/
theorem methodIIIB_def (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) :
    methodIIIB W₁ W₂ T α =
      Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T α) (methodIIIN W₁ W₂ T α) := by rfl

/-- Shift vector `g = (2α - 1) i (α T - i W₁)⁻¹ T (α T + i W₂)⁻¹ *ᵥ b = -M⁻¹ *ᵥ b` of Method III. -/
noncomputable def methodIIIG (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) (b : n → ℂ) : n → ℂ :=
  ((((2 * α - 1 : ℝ) : ℂ) * Complex.I) •
    (((α : ℂ) • T - Complex.I • W₁)⁻¹ * T * ((α : ℂ) • T + Complex.I • W₂)⁻¹)) *ᵥ b

/-- Definitional unfolding of `methodIIIG`. -/
theorem methodIIIG_def (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) (b : n → ℂ) :
    methodIIIG W₁ W₂ T α b =
      ((((2 * α - 1 : ℝ) : ℂ) * Complex.I) •
        (((α : ℂ) • T - Complex.I • W₁)⁻¹ * T * ((α : ℂ) • T + Complex.I • W₂)⁻¹)) *ᵥ b := by rfl

/-- The SNSS preconditioner `B_{α,β} = (α - i β)⁻¹ (α T + W₂) T⁻¹ (i (β + 1) T + W₁)` from
Section 1 (Eq. (3)). -/
noncomputable def snssM (W₁ W₂ T : Matrix n n ℂ) (α β : ℝ) : Matrix n n ℂ :=
  (((α : ℂ) - (β : ℂ) * Complex.I)⁻¹) •
    (((α : ℂ) • T + W₂) * T⁻¹ * ((((β + 1 : ℝ) : ℂ) * Complex.I) • T + W₁))

/-- Definitional unfolding of `snssM`. -/
theorem snssM_def (W₁ W₂ T : Matrix n n ℂ) (α β : ℝ) :
    snssM W₁ W₂ T α β =
      (((α : ℂ) - (β : ℂ) * Complex.I)⁻¹) •
        (((α : ℂ) • T + W₂) * T⁻¹ * ((((β + 1 : ℝ) : ℂ) * Complex.I) • T + W₁)) := by rfl

/-- The SNSS remainder matrix `C_{α,β} = (α - i β)⁻¹ (i β T + W₂) T⁻¹ ((α + i) T + W₁)` from
Section 1 (Eq. (3)). -/
noncomputable def snssN (W₁ W₂ T : Matrix n n ℂ) (α β : ℝ) : Matrix n n ℂ :=
  (((α : ℂ) - (β : ℂ) * Complex.I)⁻¹) •
    (((((β : ℂ) * Complex.I) • T + W₂) * T⁻¹ * (((α : ℂ) + Complex.I) • T + W₁)))

/-- Definitional unfolding of `snssN`. -/
theorem snssN_def (W₁ W₂ T : Matrix n n ℂ) (α β : ℝ) :
    snssN W₁ W₂ T α β =
      (((α : ℂ) - (β : ℂ) * Complex.I)⁻¹) •
        (((((β : ℂ) * Complex.I) • T + W₂) * T⁻¹ * (((α : ℂ) + Complex.I) • T + W₁))) := by rfl

end IterationMethods

end Papers.arxiv_2110_00537
