module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owe Axelsson, Maeddeh Pourbagher, Davod
   Khojasteh Salkuyeh, "Robust iteration methods for complex systems with an indefinite matrix
   term", arXiv:2110.00537, https://arxiv.org/abs/2110.00537. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Papers.arxiv_2110_00537.Defs
public import Papers.arxiv_2110_00537.SpectralBounds

/-!
# Factor Invertibility and Matrix Splitting Identities for Methods I and II

Invertibility of shifted complex matrices `α T ± i W`, `T ± i W`, and `W ± i T`, together with
nonsingular matrix splittings, closed-form iteration matrices, shift vectors, and stationary
sweep equivalences for Method I and Method II (`\label{eq5}`–`\label{eq6}`) in
Section 2 of Axelsson, Pourbagher, and Salkuyeh (`arXiv:2110.00537`).

## Main declarations

- `Papers.arxiv_2110_00537.isUnit_real_smul_add_I_smul`,
  `Papers.arxiv_2110_00537.isUnit_real_smul_sub_I_smul`,
  `Papers.arxiv_2110_00537.isUnit_T_add_I_smul`,
  `Papers.arxiv_2110_00537.isUnit_T_sub_I_smul`,
  `Papers.arxiv_2110_00537.isUnit_add_I_smul`,
  `Papers.arxiv_2110_00537.isUnit_sub_I_smul`.
- `Papers.arxiv_2110_00537.methodIM_sub_methodIN`,
  `Papers.arxiv_2110_00537.isUnit_methodIM`,
  `Papers.arxiv_2110_00537.methodI_isMatrixSplitting`,
  `Papers.arxiv_2110_00537.methodIB_eq`,
  `Papers.arxiv_2110_00537.methodIG_eq_neg_inv_mulVec`,
  `Papers.arxiv_2110_00537.methodISweep_eq`,
  `Papers.arxiv_2110_00537.methodISweep_eq_splittingStep`.
- `Papers.arxiv_2110_00537.methodIIM_sub_methodIIN`,
  `Papers.arxiv_2110_00537.isUnit_methodIIM`,
  `Papers.arxiv_2110_00537.methodII_isMatrixSplitting`,
  `Papers.arxiv_2110_00537.methodIIB_eq`,
  `Papers.arxiv_2110_00537.methodIIG_eq_neg_inv_mulVec`,
  `Papers.arxiv_2110_00537.methodIISweep_eq`,
  `Papers.arxiv_2110_00537.methodIISweep_eq_splittingStep`.

## Source correspondence

- `OA-MP-DKS.tex` (`arXiv:2110.00537`, Section `\label{sec02}`):
  - Eq. `\label{eq3}` and lines 211–225: `methodIM_sub_methodIN`, `isUnit_methodIM`,
    `methodI_isMatrixSplitting`, `methodIB_eq`, `methodIG_eq_neg_inv_mulVec`,
    `methodISweep_eq`, `methodISweep_eq_splittingStep`.
  - Eq. `\label{eq5}`–`\label{eq6}` and lines 286–301: `methodIIM_sub_methodIIN`,
    `isUnit_methodIIM`, `methodII_isMatrixSplitting`, `methodIIB_eq`,
    `methodIIG_eq_neg_inv_mulVec`, `methodIISweep_eq`, `methodIISweep_eq_splittingStep`.

## Formalization Notes

None.
-/

public section

open Matrix Complex
open scoped ComplexOrder

namespace Papers.arxiv_2110_00537

section AlgebraicHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mul_inv_self_of_isUnit {A : Matrix n n ℂ} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)

private lemma inv_mul_self_of_isUnit {A : Matrix n n ℂ} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)

private lemma isUnit_inv_of_isUnit {A : Matrix n n ℂ} (hA : IsUnit A) :
    IsUnit A⁻¹ :=
  isUnit_iff_exists_inv.mpr ⟨A, inv_mul_self_of_isUnit hA⟩

private lemma inv_smul_matrix {c : ℂ} (hc : c ≠ 0) (X : Matrix n n ℂ) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  by_cases hX : IsUnit X
  · refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, mul_inv_self_of_isUnit hX, one_smul]
  · have hnotX : ¬ IsUnit X.det := mt X.isUnit_iff_isUnit_det.mpr hX
    have hdet0 : X.det = 0 := by
      by_contra hne
      exact hnotX (Ne.isUnit hne)
    rw [Matrix.nonsing_inv_apply_not_isUnit X hnotX,
      Matrix.nonsing_inv_apply_not_isUnit (c • X)
        (by rw [Matrix.det_smul, hdet0, mul_zero]; exact not_isUnit_zero),
      smul_zero]

private lemma inv_mul_of_isUnit {A B : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  calc (A * B) * (B⁻¹ * A⁻¹)
      = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * 1 * A⁻¹ := by rw [mul_inv_self_of_isUnit hB]
    _ = 1 := by rw [Matrix.mul_one, mul_inv_self_of_isUnit hA]

end AlgebraicHelpers

section FactorInvertibility

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `α T + i W` is invertible when `W` is Hermitian, `T` is positive definite, and `α ≠ 0`. -/
theorem isUnit_real_smul_add_I_smul {W T : Matrix n n ℂ} (hW : W.IsHermitian) (hT : T.PosDef)
    {α : ℝ} (hα : α ≠ 0) :
    IsUnit ((α : ℂ) • T + Complex.I • W) := by
  have hscaled : (scaledMat W hT).IsHermitian := by
    rw [scaledMat_def]
    have hinv_herm := (posDefInvSqrt_posDef hT).isHermitian
    calc (posDefInvSqrt hT * W * posDefInvSqrt hT)ᴴ
        = (posDefInvSqrt hT)ᴴ * Wᴴ * (posDefInvSqrt hT)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = posDefInvSqrt hT * W * posDefInvSqrt hT := by
            rw [hinv_herm.eq, hW.eq]
  have hfac : (α : ℂ) • T + Complex.I • W =
      posDefSqrt hT * ((α : ℂ) • (1 : Matrix n n ℂ) + Complex.I • scaledMat W hT) *
        posDefSqrt hT := by
    rw [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_one, posDefSqrt_mul_self hT, mul_smul_comm, smul_mul_assoc,
      posDefSqrt_mul_scaledMat_mul_posDefSqrt W hT]
  rw [hfac]
  exact ((posDefSqrt_isUnit hT).mul
    (isUnit_real_smul_one_add_I_smul hscaled hα)).mul (posDefSqrt_isUnit hT)

/-- `α T - i W` is invertible when `W` is Hermitian, `T` is positive definite, and `α ≠ 0`. -/
theorem isUnit_real_smul_sub_I_smul {W T : Matrix n n ℂ} (hW : W.IsHermitian) (hT : T.PosDef)
    {α : ℝ} (hα : α ≠ 0) :
    IsUnit ((α : ℂ) • T - Complex.I • W) := by
  have hscaled : (scaledMat W hT).IsHermitian := by
    rw [scaledMat_def]
    have hinv_herm := (posDefInvSqrt_posDef hT).isHermitian
    calc (posDefInvSqrt hT * W * posDefInvSqrt hT)ᴴ
        = (posDefInvSqrt hT)ᴴ * Wᴴ * (posDefInvSqrt hT)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = posDefInvSqrt hT * W * posDefInvSqrt hT := by
            rw [hinv_herm.eq, hW.eq]
  have hfac : (α : ℂ) • T - Complex.I • W =
      posDefSqrt hT * ((α : ℂ) • (1 : Matrix n n ℂ) - Complex.I • scaledMat W hT) *
        posDefSqrt hT := by
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_one, posDefSqrt_mul_self hT, mul_smul_comm, smul_mul_assoc,
      posDefSqrt_mul_scaledMat_mul_posDefSqrt W hT]
  rw [hfac]
  exact ((posDefSqrt_isUnit hT).mul
    (isUnit_real_smul_one_sub_I_smul hscaled hα)).mul (posDefSqrt_isUnit hT)

/-- `T + i W` is invertible when `W` is Hermitian and `T` is positive definite. -/
theorem isUnit_T_add_I_smul {W T : Matrix n n ℂ} (hW : W.IsHermitian) (hT : T.PosDef) :
    IsUnit (T + Complex.I • W) := by
  simpa using isUnit_real_smul_add_I_smul hW hT one_ne_zero

/-- `T - i W` is invertible when `W` is Hermitian and `T` is positive definite. -/
theorem isUnit_T_sub_I_smul {W T : Matrix n n ℂ} (hW : W.IsHermitian) (hT : T.PosDef) :
    IsUnit (T - Complex.I • W) := by
  simpa using isUnit_real_smul_sub_I_smul hW hT one_ne_zero

/-- `W + i T` is invertible when `W` is Hermitian and `T` is positive definite. -/
theorem isUnit_add_I_smul {W T : Matrix n n ℂ} (hW : W.IsHermitian) (hT : T.PosDef) :
    IsUnit (W + Complex.I • T) := by
  have hI : IsUnit (Complex.I • (1 : Matrix n n ℂ)) :=
    isUnit_iff_exists_inv.mpr ⟨(-Complex.I) • 1, by rw [smul_mul_smul_comm]; simp⟩
  have heq : W + Complex.I • T = (Complex.I • (1 : Matrix n n ℂ)) * (T - Complex.I • W) := by
    rw [smul_mul_assoc, Matrix.one_mul, smul_sub, smul_smul, Complex.I_mul_I,
      neg_one_smul, sub_neg_eq_add, add_comm]
  rw [heq]
  exact hI.mul (isUnit_T_sub_I_smul hW hT)

/-- `W - i T` is invertible when `W` is Hermitian and `T` is positive definite. -/
theorem isUnit_sub_I_smul {W T : Matrix n n ℂ} (hW : W.IsHermitian) (hT : T.PosDef) :
    IsUnit (W - Complex.I • T) := by
  have hI : IsUnit ((-Complex.I) • (1 : Matrix n n ℂ)) :=
    isUnit_iff_exists_inv.mpr ⟨Complex.I • 1, by rw [smul_mul_smul_comm]; simp⟩
  have heq : W - Complex.I • T = ((-Complex.I) • (1 : Matrix n n ℂ)) * (T + Complex.I • W) := by
    rw [smul_mul_assoc, Matrix.one_mul, smul_add, smul_smul, neg_mul, Complex.I_mul_I,
      neg_neg, one_smul, neg_smul, add_comm, sub_eq_add_neg]
  rw [heq]
  exact hI.mul (isUnit_T_add_I_smul hW hT)

end FactorInvertibility

/-! ### Method I Splitting Identities -/

section MethodISplitting

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `methodIM - methodIN = systemMatrix` whenever `T` is invertible. -/
theorem methodIM_sub_methodIN {W₁ W₂ T : Matrix n n ℂ} (hT : IsUnit T) :
    methodIM W₁ W₂ T - methodIN W₁ W₂ T = systemMatrix W₁ W₂ T := by
  have hTT : T * T⁻¹ = 1 := mul_inv_self_of_isUnit hT
  have hTinvT : T⁻¹ * T = 1 := inv_mul_self_of_isUnit hT
  rw [methodIM_def, methodIN_def, systemMatrix_def, ← smul_sub]
  have hexp : (W₁ + Complex.I • T) * T⁻¹ * (W₂ - Complex.I • T) - W₁ * T⁻¹ * W₂ =
      (-Complex.I) • W₁ + Complex.I • W₂ + T := by
    calc (W₁ + Complex.I • T) * T⁻¹ * (W₂ - Complex.I • T) - W₁ * T⁻¹ * W₂
        = (W₁ * T⁻¹ + Complex.I • (1 : Matrix n n ℂ)) * (W₂ - Complex.I • T) - W₁ * T⁻¹ * W₂ := by
            rw [Matrix.add_mul, smul_mul_assoc, hTT]
      _ = (W₁ * T⁻¹ * W₂ + Complex.I • W₂ -
            (Complex.I • (W₁ * (T⁻¹ * T)) + (Complex.I * Complex.I) • T)) - W₁ * T⁻¹ * W₂ := by
            rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, smul_mul_assoc,
              Matrix.one_mul, mul_smul_comm, smul_mul_assoc, Matrix.one_mul,
              smul_smul, Matrix.mul_assoc W₁ T⁻¹ T]
      _ = (-Complex.I) • W₁ + Complex.I • W₂ + T := by
            rw [hTinvT, Matrix.mul_one, Complex.I_mul_I, neg_one_smul, neg_smul]
            abel
  rw [hexp, smul_add, smul_add, smul_smul, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul, neg_one_smul]
  abel

/-- `methodIM` is invertible when `W₁`, `W₂`, and `T` are Hermitian positive definite. -/
theorem isUnit_methodIM {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) :
    IsUnit (methodIM W₁ W₂ T) := by
  rw [methodIM_def]
  have hI : IsUnit (Complex.I • (1 : Matrix n n ℂ)) :=
    isUnit_iff_exists_inv.mpr ⟨(-Complex.I) • 1, by rw [smul_mul_smul_comm]; simp⟩
  have hprod : Complex.I • ((W₁ + Complex.I • T) * T⁻¹ * (W₂ - Complex.I • T)) =
      (Complex.I • (1 : Matrix n n ℂ)) * ((W₁ + Complex.I • T) * T⁻¹ * (W₂ - Complex.I • T)) := by
    rw [smul_mul_assoc, Matrix.one_mul]
  rw [hprod]
  exact hI.mul (((isUnit_add_I_smul hW₁.isHermitian hT).mul (isUnit_inv_of_isUnit hT.isUnit)).mul
    (isUnit_sub_I_smul hW₂.isHermitian hT))

/-- `(methodIM, methodIN)` is a nonsingular matrix splitting of `systemMatrix`. -/
theorem methodI_isMatrixSplitting {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) :
    (systemMatrix W₁ W₂ T).IsMatrixSplitting (methodIM W₁ W₂ T) (methodIN W₁ W₂ T) :=
  Matrix.isMatrixSplitting_iff.mpr
    ⟨isUnit_methodIM hW₁ hW₂ hT, (methodIM_sub_methodIN hT.isUnit).symm⟩

private lemma methodIM_inv_eq {W₁ W₂ T : Matrix n n ℂ}
    (h1 : IsUnit (W₁ + Complex.I • T)) (h2 : IsUnit (W₂ - Complex.I • T)) (hT : IsUnit T) :
    (methodIM W₁ W₂ T)⁻¹ =
      (-Complex.I) • ((W₂ - Complex.I • T)⁻¹ * T * (W₁ + Complex.I • T)⁻¹) := by
  have hTinv : IsUnit T⁻¹ := isUnit_inv_of_isUnit hT
  rw [methodIM_def, inv_smul_matrix Complex.I_ne_zero, inv_mul_of_isUnit (h1.mul hTinv) h2,
    inv_mul_of_isUnit h1 hTinv,
    Matrix.nonsing_inv_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT),
    inv_I, Matrix.mul_assoc]

/-- Closed-form iteration matrix `B = (W₂ - i T)⁻¹ W₁ (W₁ + i T)⁻¹ W₂` of Method I. -/
theorem methodIB_eq {W₁ W₂ T : Matrix n n ℂ}
    (h1 : IsUnit (W₁ + Complex.I • T)) (h2 : IsUnit (W₂ - Complex.I • T)) (hT : IsUnit T) :
    methodIB W₁ W₂ T = (W₂ - Complex.I • T)⁻¹ * W₁ * (W₁ + Complex.I • T)⁻¹ * W₂ := by
  rw [methodIB_def, Matrix.splittingIterMatrix_def, methodIM_inv_eq h1 h2 hT, methodIN_def,
    smul_mul_smul_comm, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hcomm : T * (W₁ + Complex.I • T)⁻¹ * W₁ = W₁ * (W₁ + Complex.I • T)⁻¹ * T := by
    have hW₁_eq : W₁ = (W₁ + Complex.I • T) - Complex.I • T := by abel
    calc T * (W₁ + Complex.I • T)⁻¹ * W₁
        = T * (W₁ + Complex.I • T)⁻¹ * ((W₁ + Complex.I • T) - Complex.I • T) := by
            nth_rw 2 [hW₁_eq]
      _ = T * ((W₁ + Complex.I • T)⁻¹ * (W₁ + Complex.I • T)) -
            Complex.I • (T * (W₁ + Complex.I • T)⁻¹ * T) := by
            rw [Matrix.mul_sub, mul_smul_comm, Matrix.mul_assoc]
      _ = ((W₁ + Complex.I • T) * (W₁ + Complex.I • T)⁻¹) * T -
            Complex.I • (T * (W₁ + Complex.I • T)⁻¹ * T) := by
            rw [inv_mul_self_of_isUnit h1, mul_inv_self_of_isUnit h1, Matrix.mul_one,
              Matrix.one_mul]
      _ = ((W₁ + Complex.I • T) - Complex.I • T) * (W₁ + Complex.I • T)⁻¹ * T := by
            simp only [Matrix.sub_mul, smul_mul_assoc, Matrix.mul_assoc]
      _ = W₁ * (W₁ + Complex.I • T)⁻¹ * T := by rw [← hW₁_eq]
  calc (W₂ - Complex.I • T)⁻¹ * T * (W₁ + Complex.I • T)⁻¹ * (W₁ * T⁻¹ * W₂)
      = (W₂ - Complex.I • T)⁻¹ * (T * (W₁ + Complex.I • T)⁻¹ * W₁) * T⁻¹ * W₂ := by
          simp only [Matrix.mul_assoc]
    _ = (W₂ - Complex.I • T)⁻¹ * (W₁ * (W₁ + Complex.I • T)⁻¹ * T) * T⁻¹ * W₂ := by
          rw [hcomm]
    _ = (W₂ - Complex.I • T)⁻¹ * W₁ * (W₁ + Complex.I • T)⁻¹ * (T * T⁻¹) * W₂ := by
          simp only [Matrix.mul_assoc]
    _ = (W₂ - Complex.I • T)⁻¹ * W₁ * (W₁ + Complex.I • T)⁻¹ * W₂ := by
          rw [mul_inv_self_of_isUnit hT, Matrix.mul_one]

/-- The Method I shift vector equals `-(methodIM⁻¹ *ᵥ b)`. -/
theorem methodIG_eq_neg_inv_mulVec {W₁ W₂ T : Matrix n n ℂ}
    (h1 : IsUnit (W₁ + Complex.I • T)) (h2 : IsUnit (W₂ - Complex.I • T)) (hT : IsUnit T)
    (b : n → ℂ) :
    methodIG W₁ W₂ T b = -((methodIM W₁ W₂ T)⁻¹ *ᵥ b) := by
  rw [methodIG_def, methodIM_inv_eq h1 h2 hT, neg_smul, neg_mulVec, neg_neg]

/-- Stationary affine form
`methodISweep W₁ W₂ T b x = methodIB W₁ W₂ T *ᵥ x - methodIG W₁ W₂ T b`. -/
theorem methodISweep_eq {W₁ W₂ T : Matrix n n ℂ}
    (h1 : IsUnit (W₁ + Complex.I • T)) (h2 : IsUnit (W₂ - Complex.I • T)) (hT : IsUnit T)
    (b x : n → ℂ) :
    methodISweep W₁ W₂ T b x = methodIB W₁ W₂ T *ᵥ x - methodIG W₁ W₂ T b := by
  rw [methodISweep_def, methodIHalfStep_def, methodIB_eq h1 h2 hT, methodIG_def]
  have hb : W₁ *ᵥ ((W₁ + Complex.I • T)⁻¹ *ᵥ b) - b =
      (-(Complex.I • T)) *ᵥ ((W₁ + Complex.I • T)⁻¹ *ᵥ b) := by
    have hW₁_eq : W₁ = (W₁ + Complex.I • T) - Complex.I • T := by abel
    calc W₁ *ᵥ ((W₁ + Complex.I • T)⁻¹ *ᵥ b) - b
        = ((W₁ + Complex.I • T) - Complex.I • T) *ᵥ ((W₁ + Complex.I • T)⁻¹ *ᵥ b) - b := by
            nth_rw 1 [hW₁_eq]
      _ = ((W₁ + Complex.I • T) * (W₁ + Complex.I • T)⁻¹) *ᵥ b -
            (Complex.I • T) *ᵥ ((W₁ + Complex.I • T)⁻¹ *ᵥ b) - b := by
            rw [sub_mulVec, mulVec_mulVec]
      _ = (-(Complex.I • T)) *ᵥ ((W₁ + Complex.I • T)⁻¹ *ᵥ b) := by
            rw [mul_inv_self_of_isUnit h1, one_mulVec, neg_mulVec]
            abel
  calc (W₂ - Complex.I • T)⁻¹ *ᵥ (W₁ *ᵥ ((W₁ + Complex.I • T)⁻¹ *ᵥ (W₂ *ᵥ x + b)) - b)
      = (W₂ - Complex.I • T)⁻¹ *ᵥ (W₁ *ᵥ ((W₁ + Complex.I • T)⁻¹ *ᵥ (W₂ *ᵥ x)) +
          (W₁ *ᵥ ((W₁ + Complex.I • T)⁻¹ *ᵥ b) - b)) := by
          rw [mulVec_add, mulVec_add, add_sub_assoc]
    _ = (W₂ - Complex.I • T)⁻¹ *ᵥ (W₁ *ᵥ ((W₁ + Complex.I • T)⁻¹ *ᵥ (W₂ *ᵥ x)) +
          (-(Complex.I • T)) *ᵥ ((W₁ + Complex.I • T)⁻¹ *ᵥ b)) := by rw [hb]
    _ = ((W₂ - Complex.I • T)⁻¹ * W₁ * (W₁ + Complex.I • T)⁻¹ * W₂) *ᵥ x -
          (Complex.I • ((W₂ - Complex.I • T)⁻¹ * T * (W₁ + Complex.I • T)⁻¹)) *ᵥ b := by
          rw [mulVec_add, neg_mulVec, mulVec_neg, ← sub_eq_add_neg,
            smul_mulVec, smul_mulVec, mulVec_smul]
          simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- `methodISweep` coincides with `Matrix.splittingStep (methodIM W₁ W₂ T) (methodIN W₁ W₂ T)`. -/
theorem methodISweep_eq_splittingStep {W₁ W₂ T : Matrix n n ℂ}
    (h1 : IsUnit (W₁ + Complex.I • T)) (h2 : IsUnit (W₂ - Complex.I • T)) (hT : IsUnit T)
    (b x : n → ℂ) :
    methodISweep W₁ W₂ T b x =
      Matrix.splittingStep (methodIM W₁ W₂ T) (methodIN W₁ W₂ T) b x := by
  rw [methodISweep_eq h1 h2 hT b x, methodIG_eq_neg_inv_mulVec h1 h2 hT b,
    Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add, methodIB_def, sub_neg_eq_add]

end MethodISplitting

/-! ### Method II Splitting Identities -/

section MethodIISplitting

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `methodIIM - methodIIN = systemMatrix` whenever `T` is invertible. -/
theorem methodIIM_sub_methodIIN {W₁ W₂ T : Matrix n n ℂ} (hT : IsUnit T) :
    methodIIM W₁ W₂ T - methodIIN W₁ W₂ T = systemMatrix W₁ W₂ T := by
  have hTT : T * T⁻¹ = 1 := mul_inv_self_of_isUnit hT
  have hTinvT : T⁻¹ * T = 1 := inv_mul_self_of_isUnit hT
  rw [methodIIM_def, methodIIN_def, systemMatrix_def, ← smul_sub]
  have hexp : (T - Complex.I • W₁) * T⁻¹ * (T + Complex.I • W₂) - W₁ * T⁻¹ * W₂ =
      (-Complex.I) • W₁ + Complex.I • W₂ + T := by
    calc (T - Complex.I • W₁) * T⁻¹ * (T + Complex.I • W₂) - W₁ * T⁻¹ * W₂
        = ((1 : Matrix n n ℂ) - Complex.I • (W₁ * T⁻¹)) * (T + Complex.I • W₂) -
            W₁ * T⁻¹ * W₂ := by
            rw [Matrix.sub_mul, hTT, smul_mul_assoc]
      _ = (T + Complex.I • W₂ -
            (Complex.I • (W₁ * (T⁻¹ * T)) + (Complex.I * Complex.I) • (W₁ * T⁻¹ * W₂))) -
            W₁ * T⁻¹ * W₂ := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, smul_mul_assoc,
              Matrix.mul_smul, smul_mul_assoc, smul_smul, Matrix.mul_assoc W₁ T⁻¹ T]
      _ = (-Complex.I) • W₁ + Complex.I • W₂ + T := by
            rw [hTinvT, Matrix.mul_one, Complex.I_mul_I, neg_one_smul, neg_smul]
            abel
  rw [hexp, smul_add, smul_add, smul_smul, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul, neg_one_smul]
  abel

/-- `methodIIM` is invertible when `W₁`, `W₂`, and `T` are Hermitian positive definite. -/
theorem isUnit_methodIIM {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) :
    IsUnit (methodIIM W₁ W₂ T) := by
  rw [methodIIM_def]
  have hI : IsUnit (Complex.I • (1 : Matrix n n ℂ)) :=
    isUnit_iff_exists_inv.mpr ⟨(-Complex.I) • 1, by rw [smul_mul_smul_comm]; simp⟩
  have hprod : Complex.I • ((T - Complex.I • W₁) * T⁻¹ * (T + Complex.I • W₂)) =
      (Complex.I • (1 : Matrix n n ℂ)) * ((T - Complex.I • W₁) * T⁻¹ * (T + Complex.I • W₂)) := by
    rw [smul_mul_assoc, Matrix.one_mul]
  rw [hprod]
  exact hI.mul (((isUnit_T_sub_I_smul hW₁.isHermitian hT).mul (isUnit_inv_of_isUnit hT.isUnit)).mul
    (isUnit_T_add_I_smul hW₂.isHermitian hT))

/-- `(methodIIM, methodIIN)` is a nonsingular matrix splitting of `systemMatrix`. -/
theorem methodII_isMatrixSplitting {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) :
    (systemMatrix W₁ W₂ T).IsMatrixSplitting (methodIIM W₁ W₂ T) (methodIIN W₁ W₂ T) :=
  Matrix.isMatrixSplitting_iff.mpr
    ⟨isUnit_methodIIM hW₁ hW₂ hT, (methodIIM_sub_methodIIN hT.isUnit).symm⟩

private lemma methodIIM_inv_eq {W₁ W₂ T : Matrix n n ℂ}
    (h1 : IsUnit (T - Complex.I • W₁)) (h2 : IsUnit (T + Complex.I • W₂)) (hT : IsUnit T) :
    (methodIIM W₁ W₂ T)⁻¹ =
      (-Complex.I) • ((T + Complex.I • W₂)⁻¹ * T * (T - Complex.I • W₁)⁻¹) := by
  have hTinv : IsUnit T⁻¹ := isUnit_inv_of_isUnit hT
  rw [methodIIM_def, inv_smul_matrix Complex.I_ne_zero, inv_mul_of_isUnit (h1.mul hTinv) h2,
    inv_mul_of_isUnit h1 hTinv,
    Matrix.nonsing_inv_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT),
    inv_I, Matrix.mul_assoc]

/-- Closed-form iteration matrix `B = (T + i W₂)⁻¹ W₁ (T - i W₁)⁻¹ W₂` of Method II. -/
theorem methodIIB_eq {W₁ W₂ T : Matrix n n ℂ}
    (h1 : IsUnit (T - Complex.I • W₁)) (h2 : IsUnit (T + Complex.I • W₂)) (hT : IsUnit T) :
    methodIIB W₁ W₂ T = (T + Complex.I • W₂)⁻¹ * W₁ * (T - Complex.I • W₁)⁻¹ * W₂ := by
  rw [methodIIB_def, Matrix.splittingIterMatrix_def, methodIIM_inv_eq h1 h2 hT, methodIIN_def,
    smul_mul_smul_comm, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hcomm : T * (T - Complex.I • W₁)⁻¹ * W₁ = W₁ * (T - Complex.I • W₁)⁻¹ * T := by
    have hW₁_eq : W₁ = (-Complex.I) • (T - (T - Complex.I • W₁)) := by
      rw [sub_sub_cancel, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    calc T * (T - Complex.I • W₁)⁻¹ * W₁
        = (-Complex.I) • (T * (T - Complex.I • W₁)⁻¹ * (T - (T - Complex.I • W₁))) := by
            nth_rw 2 [hW₁_eq]
            rw [mul_smul_comm]
      _ = (-Complex.I) • (T * ((T - Complex.I • W₁)⁻¹ * T) -
            T * ((T - Complex.I • W₁)⁻¹ * (T - Complex.I • W₁))) := by
            simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = (-Complex.I) • (T * ((T - Complex.I • W₁)⁻¹ * T) -
            ((T - Complex.I • W₁) * (T - Complex.I • W₁)⁻¹) * T) := by
            rw [inv_mul_self_of_isUnit h1, mul_inv_self_of_isUnit h1, Matrix.mul_one,
              Matrix.one_mul]
      _ = ((-Complex.I) • (T - (T - Complex.I • W₁))) * (T - Complex.I • W₁)⁻¹ * T := by
            simp only [Matrix.mul_assoc, smul_mul_assoc, Matrix.sub_mul]
      _ = W₁ * (T - Complex.I • W₁)⁻¹ * T := by rw [← hW₁_eq]
  calc (T + Complex.I • W₂)⁻¹ * T * (T - Complex.I • W₁)⁻¹ * (W₁ * T⁻¹ * W₂)
      = (T + Complex.I • W₂)⁻¹ * (T * (T - Complex.I • W₁)⁻¹ * W₁) * T⁻¹ * W₂ := by
          simp only [Matrix.mul_assoc]
    _ = (T + Complex.I • W₂)⁻¹ * (W₁ * (T - Complex.I • W₁)⁻¹ * T) * T⁻¹ * W₂ := by
          rw [hcomm]
    _ = (T + Complex.I • W₂)⁻¹ * W₁ * (T - Complex.I • W₁)⁻¹ * (T * T⁻¹) * W₂ := by
          simp only [Matrix.mul_assoc]
    _ = (T + Complex.I • W₂)⁻¹ * W₁ * (T - Complex.I • W₁)⁻¹ * W₂ := by
          rw [mul_inv_self_of_isUnit hT, Matrix.mul_one]

/-- The Method II shift vector equals `-(methodIIM⁻¹ *ᵥ b)`. -/
theorem methodIIG_eq_neg_inv_mulVec {W₁ W₂ T : Matrix n n ℂ}
    (h1 : IsUnit (T - Complex.I • W₁)) (h2 : IsUnit (T + Complex.I • W₂)) (hT : IsUnit T)
    (b : n → ℂ) :
    methodIIG W₁ W₂ T b = -((methodIIM W₁ W₂ T)⁻¹ *ᵥ b) := by
  rw [methodIIG_def, methodIIM_inv_eq h1 h2 hT, neg_smul, neg_mulVec, neg_neg]

/-- Stationary affine form
`methodIISweep W₁ W₂ T b x = methodIIB W₁ W₂ T *ᵥ x - methodIIG W₁ W₂ T b`. -/
theorem methodIISweep_eq {W₁ W₂ T : Matrix n n ℂ}
    (h1 : IsUnit (T - Complex.I • W₁)) (h2 : IsUnit (T + Complex.I • W₂)) (hT : IsUnit T)
    (b x : n → ℂ) :
    methodIISweep W₁ W₂ T b x = methodIIB W₁ W₂ T *ᵥ x - methodIIG W₁ W₂ T b := by
  rw [methodIISweep_def, methodIIHalfStep_def, methodIIB_eq h1 h2 hT, methodIIG_def]
  have hb : W₁ *ᵥ ((T - Complex.I • W₁)⁻¹ *ᵥ b) - Complex.I • b =
      (-(Complex.I • T)) *ᵥ ((T - Complex.I • W₁)⁻¹ *ᵥ b) := by
    have hW₁_eq : W₁ - Complex.I • (T - Complex.I • W₁) = -(Complex.I • T) := by
      ext i
      simp [sub_eq_add_neg, smul_smul]
    calc W₁ *ᵥ ((T - Complex.I • W₁)⁻¹ *ᵥ b) - Complex.I • b
        = W₁ *ᵥ ((T - Complex.I • W₁)⁻¹ *ᵥ b) -
            (Complex.I • ((T - Complex.I • W₁) * (T - Complex.I • W₁)⁻¹)) *ᵥ b := by
            rw [mul_inv_self_of_isUnit h1, smul_mulVec, one_mulVec]
      _ = (W₁ - Complex.I • (T - Complex.I • W₁)) *ᵥ ((T - Complex.I • W₁)⁻¹ *ᵥ b) := by
            rw [sub_mulVec, smul_mulVec]
            congr 1
            rw [smul_mulVec, mulVec_mulVec]
      _ = (-(Complex.I • T)) *ᵥ ((T - Complex.I • W₁)⁻¹ *ᵥ b) := by rw [hW₁_eq]
  have hmid :
      Complex.I • (W₁ *ᵥ ((T - Complex.I • W₁)⁻¹ *ᵥ (-(Complex.I • (W₂ *ᵥ x)) - Complex.I • b))) -
          Complex.I • b =
        W₁ *ᵥ ((T - Complex.I • W₁)⁻¹ *ᵥ (W₂ *ᵥ x)) +
          (-(Complex.I • T)) *ᵥ ((T - Complex.I • W₁)⁻¹ *ᵥ b) := by
    rw [← hb]
    simp only [mulVec_sub, mulVec_neg, mulVec_smul, smul_sub, smul_neg, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_neg]
    abel
  rw [hmid, mulVec_add, neg_mulVec, mulVec_neg, ← sub_eq_add_neg,
    smul_mulVec, smul_mulVec, mulVec_smul]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- `methodIISweep` coincides with
`Matrix.splittingStep (methodIIM W₁ W₂ T) (methodIIN W₁ W₂ T)`. -/
theorem methodIISweep_eq_splittingStep {W₁ W₂ T : Matrix n n ℂ}
    (h1 : IsUnit (T - Complex.I • W₁)) (h2 : IsUnit (T + Complex.I • W₂)) (hT : IsUnit T)
    (b x : n → ℂ) :
    methodIISweep W₁ W₂ T b x =
      Matrix.splittingStep (methodIIM W₁ W₂ T) (methodIIN W₁ W₂ T) b x := by
  rw [methodIISweep_eq h1 h2 hT b x, methodIIG_eq_neg_inv_mulVec h1 h2 hT b,
    Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add, methodIIB_def, sub_neg_eq_add]

end MethodIISplitting

end Papers.arxiv_2110_00537
