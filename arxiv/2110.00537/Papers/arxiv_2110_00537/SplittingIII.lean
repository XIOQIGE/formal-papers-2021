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
public import Papers.arxiv_2110_00537.SplittingIAndII

/-!
# Method III Matrix Splitting Identities and Shift Correction

Algebraic splitting structure for Method III in Section 2
of Axelsson, Pourbagher, and Salkuyeh (`arXiv:2110.00537`):

1. **Method II equivalence at `α = 1`**: half-step identification with Method II in swapped
   order (`methodIII_one_halfSteps_eq_methodII`).
2. **Exact splitting and iteration matrix**: corrected remainder `methodIIINExact`, nonsingular
   matrix splitting `methodIII_isMatrixSplitting`, closed-form iteration matrix
   `methodIIIB_exact_eq`, exact shift `methodIIIG_eq_neg_inv_mulVec`, and stationary sweep
   equivalence `methodIIISweep_eq`, `methodIIISweep_eq_splittingStep`.

## Main declarations

- `Papers.arxiv_2110_00537.methodIII_one_halfSteps_eq_methodII`,
  `Papers.arxiv_2110_00537.methodIIINExact`,
  `Papers.arxiv_2110_00537.methodIIINExact_def`,
  `Papers.arxiv_2110_00537.methodIIIM_sub_methodIIINExact`,
  `Papers.arxiv_2110_00537.isUnit_methodIIIM`,
  `Papers.arxiv_2110_00537.methodIII_isMatrixSplitting`,
  `Papers.arxiv_2110_00537.methodIIIB_exact_eq`,
  `Papers.arxiv_2110_00537.methodIIIG_eq_neg_inv_mulVec`,
  `Papers.arxiv_2110_00537.methodIIISweep_eq`,
  `Papers.arxiv_2110_00537.methodIIISweep_eq_splittingStep`.

## Source correspondence

- `OA-MP-DKS.tex` (`arXiv:2110.00537`, Section `\label{sec02}`):
  - Eq. `\label{MetIII}` and lines 304–327: `methodIII_one_halfSteps_eq_methodII`,
    `methodIIINExact`, `methodIIIM_sub_methodIIINExact`, `isUnit_methodIIIM`,
    `methodIII_isMatrixSplitting`, `methodIIIB_exact_eq`, `methodIIIG_eq_neg_inv_mulVec`,
    `methodIIISweep_eq`, `methodIIISweep_eq_splittingStep`.

## Formalization Notes

- In `OA-MP-DKS.tex`, line 325 displays the Method III remainder matrix `N` with `- i W₂` and
  `+ i W₁` instead of `+ i W₂` and `- i W₁`; `methodIIINExact` records the corrected remainder
  satisfying `methodIIIM - methodIIINExact = systemMatrix` and
  `Matrix.splittingIterMatrix methodIIIM methodIIINExact = B` for all `α ≠ 1/2`.
- In `OA-MP-DKS.tex`, line 320 omits inverse exponents and reverses factors in `g`;
  `methodIIIG_eq_neg_inv_mulVec` and `methodIIISweep_eq` establish the exact shift vector.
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

section MethodIIISplitting

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At `α = 1`, the two half-step equations of Method III coincide with the
two half-step equations of Method II in swapped order (`OA-MP-DKS.tex`, line 311).
-/
theorem methodIII_one_halfSteps_eq_methodII (W₁ W₂ T : Matrix n n ℂ) (b x : n → ℂ) :
    methodIIIHalfStep W₁ W₂ T 1 b x =
      (T + Complex.I • W₂)⁻¹ *ᵥ (Complex.I • (W₁ *ᵥ x) - Complex.I • b) ∧
    methodIIISweep W₁ W₂ T 1 b x =
      (T - Complex.I • W₁)⁻¹ *ᵥ
        (-(Complex.I • (W₂ *ᵥ methodIIIHalfStep W₁ W₂ T 1 b x)) - Complex.I • b) := by
  refine ⟨?_, ?_⟩
  · simp [methodIIIHalfStep_def, smul_mulVec]
  · simp [methodIIISweep_def, neg_mulVec, smul_mulVec]

/-- Corrected remainder matrix `N = ((1 - 2α) i)⁻¹ ((1 - α) T + i W₂) T⁻¹ ((1 - α) T - i W₁)`
of Method III (`OA-MP-DKS.tex`, line 325, repairing the signs of `i W₁` and `i W₂` so that
`M - N = A` and `M⁻¹ N = B`). -/
noncomputable def methodIIINExact (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) : Matrix n n ℂ :=
  ((((1 - 2 * α : ℝ) : ℂ) * Complex.I)⁻¹) •
    ((((1 - α : ℝ) : ℂ) • T + Complex.I • W₂) * T⁻¹ * (((1 - α : ℝ) : ℂ) • T - Complex.I • W₁))

/-- Definitional unfolding of `methodIIINExact`. -/
theorem methodIIINExact_def (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) :
    methodIIINExact W₁ W₂ T α =
      ((((1 - 2 * α : ℝ) : ℂ) * Complex.I)⁻¹) •
        ((((1 - α : ℝ) : ℂ) • T + Complex.I • W₂) * T⁻¹ *
          (((1 - α : ℝ) : ℂ) • T - Complex.I • W₁)) := by rfl

/-- `methodIIIM - methodIIINExact = systemMatrix` whenever `T` is invertible and
`1 - 2 α ≠ 0`. -/
theorem methodIIIM_sub_methodIIINExact {W₁ W₂ T : Matrix n n ℂ} (hT : IsUnit T)
    {α : ℝ} (hα : 1 - 2 * α ≠ 0) :
    methodIIIM W₁ W₂ T α - methodIIINExact W₁ W₂ T α = systemMatrix W₁ W₂ T := by
  have hTT : T * T⁻¹ = 1 := mul_inv_self_of_isUnit hT
  have hTinvT : T⁻¹ * T = 1 := inv_mul_self_of_isUnit hT
  set c : ℂ := ((1 - 2 * α : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) Complex.I_ne_zero
  rw [methodIIIM_def, methodIIINExact_def, systemMatrix_def, ← smul_sub]
  have hM_exp : (((α : ℂ) • T + Complex.I • W₂) * T⁻¹ * ((α : ℂ) • T - Complex.I • W₁)) =
      ((α : ℂ) * (α : ℂ)) • T - ((α : ℂ) * Complex.I) • W₁ + ((α : ℂ) * Complex.I) • W₂ +
        W₂ * T⁻¹ * W₁ := by
    simp only [Matrix.add_mul, Matrix.mul_sub, smul_mul_assoc, Matrix.mul_smul, smul_add,
      smul_smul, Complex.I_mul_I, Matrix.one_mul, hTT, Matrix.mul_assoc W₂ T⁻¹ T, hTinvT,
      Matrix.mul_one]
    module
  have hN_exp : ((((1 - α : ℝ) : ℂ) • T + Complex.I • W₂) * T⁻¹ *
        (((1 - α : ℝ) : ℂ) • T - Complex.I • W₁)) =
      (((1 - α : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ)) • T - (((1 - α : ℝ) : ℂ) * Complex.I) • W₁ +
        (((1 - α : ℝ) : ℂ) * Complex.I) • W₂ + W₂ * T⁻¹ * W₁ := by
    simp only [Matrix.add_mul, Matrix.mul_sub, smul_mul_assoc, Matrix.mul_smul, smul_add,
      smul_smul, Complex.I_mul_I, Matrix.one_mul, hTT, Matrix.mul_assoc W₂ T⁻¹ T, hTinvT,
      Matrix.mul_one]
    module
  rw [hM_exp, hN_exp]
  have hdiff :
      (((α : ℂ) * (α : ℂ)) • T - ((α : ℂ) * Complex.I) • W₁ + ((α : ℂ) * Complex.I) • W₂ +
          W₂ * T⁻¹ * W₁) -
        ((((1 - α : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ)) • T - (((1 - α : ℝ) : ℂ) * Complex.I) • W₁ +
          (((1 - α : ℝ) : ℂ) * Complex.I) • W₂ + W₂ * T⁻¹ * W₁) =
      c • ((W₁ - W₂) + Complex.I • T) := by
    have hcoeffT : (α : ℂ) * (α : ℂ) - ((1 - α : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) =
        c * Complex.I := by
      have hI2 : Complex.I ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat, c]
      linear_combination -(1 - 2 * (α : ℂ)) * hI2
    have hcoeffW₁ : -((α : ℂ) * Complex.I) - (-(((1 - α : ℝ) : ℂ) * Complex.I)) = c := by
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat, c]
      ring
    have hcoeffW₂ : ((α : ℂ) * Complex.I) - (((1 - α : ℝ) : ℂ) * Complex.I) = -c := by
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat, c]
      ring
    calc (((α : ℂ) * (α : ℂ)) • T - ((α : ℂ) * Complex.I) • W₁ + ((α : ℂ) * Complex.I) • W₂ +
            W₂ * T⁻¹ * W₁) -
          ((((1 - α : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ)) • T - (((1 - α : ℝ) : ℂ) * Complex.I) • W₁ +
            (((1 - α : ℝ) : ℂ) * Complex.I) • W₂ + W₂ * T⁻¹ * W₁)
        = ((α : ℂ) * (α : ℂ) - ((1 - α : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ)) • T +
            (-((α : ℂ) * Complex.I) - (-(((1 - α : ℝ) : ℂ) * Complex.I))) • W₁ +
            (((α : ℂ) * Complex.I) - (((1 - α : ℝ) : ℂ) * Complex.I)) • W₂ := by
              simp only [sub_smul, neg_smul]
              abel
      _ = (c * Complex.I) • T + c • W₁ + (-c) • W₂ := by
            rw [hcoeffT, hcoeffW₁, hcoeffW₂]
      _ = c • ((W₁ - W₂) + Complex.I • T) := by
            rw [smul_add, smul_sub, smul_smul, neg_smul]
            abel
  rw [hdiff, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- `methodIIIM` is invertible when `W₁`, `W₂`, and `T` are Hermitian positive definite and
`1 ≤ α`. -/
theorem isUnit_methodIIIM {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) {α : ℝ} (hα : 1 ≤ α) :
    IsUnit (methodIIIM W₁ W₂ T α) := by
  have hα_ne : α ≠ 0 := by linarith
  have h12α : 1 - 2 * α ≠ 0 := by linarith
  set c : ℂ := ((1 - 2 * α : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr h12α) Complex.I_ne_zero
  rw [methodIIIM_def]
  have hcinv : IsUnit (c⁻¹ • (1 : Matrix n n ℂ)) :=
    isUnit_iff_exists_inv.mpr ⟨c • 1, by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Matrix.one_mul]⟩
  have hprod : c⁻¹ • (((α : ℂ) • T + Complex.I • W₂) * T⁻¹ * ((α : ℂ) • T - Complex.I • W₁)) =
      (c⁻¹ • (1 : Matrix n n ℂ)) *
        (((α : ℂ) • T + Complex.I • W₂) * T⁻¹ * ((α : ℂ) • T - Complex.I • W₁)) := by
    rw [smul_mul_assoc, Matrix.one_mul]
  rw [hprod]
  exact hcinv.mul (((isUnit_real_smul_add_I_smul hW₂.isHermitian hT hα_ne).mul
    (isUnit_inv_of_isUnit hT.isUnit)).mul
    (isUnit_real_smul_sub_I_smul hW₁.isHermitian hT hα_ne))

/-- `(methodIIIM, methodIIINExact)` is a nonsingular matrix splitting of `systemMatrix` for all
`1 ≤ α`. -/
theorem methodIII_isMatrixSplitting {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) {α : ℝ} (hα : 1 ≤ α) :
    (systemMatrix W₁ W₂ T).IsMatrixSplitting (methodIIIM W₁ W₂ T α)
      (methodIIINExact W₁ W₂ T α) :=
  Matrix.isMatrixSplitting_iff.mpr
    ⟨isUnit_methodIIIM hW₁ hW₂ hT hα, (methodIIIM_sub_methodIIINExact hT.isUnit (by linarith)).symm⟩

private lemma methodIIIM_inv_eq {W₁ W₂ T : Matrix n n ℂ} {α : ℝ}
    (h1 : IsUnit ((α : ℂ) • T - Complex.I • W₁))
    (h2 : IsUnit ((α : ℂ) • T + Complex.I • W₂)) (hT : IsUnit T)
    (hα : 1 - 2 * α ≠ 0) :
    (methodIIIM W₁ W₂ T α)⁻¹ =
      (((1 - 2 * α : ℝ) : ℂ) * Complex.I) •
        (((α : ℂ) • T - Complex.I • W₁)⁻¹ * T * ((α : ℂ) • T + Complex.I • W₂)⁻¹) := by
  have hTinv : IsUnit T⁻¹ := isUnit_inv_of_isUnit hT
  set c : ℂ := ((1 - 2 * α : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) Complex.I_ne_zero
  rw [methodIIIM_def, inv_smul_matrix (inv_ne_zero hc), inv_inv,
    inv_mul_of_isUnit (h2.mul hTinv) h1, inv_mul_of_isUnit h2 hTinv,
    Matrix.nonsing_inv_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT), Matrix.mul_assoc]

/-- Closed-form iteration matrix
`B = (α T - i W₁)⁻¹ ((α - 1) T - i W₂) (α T + i W₂)⁻¹ ((α - 1) T + i W₁)` of Method III
(`OA-MP-DKS.tex`, line 319). -/
theorem methodIIIB_exact_eq {W₁ W₂ T : Matrix n n ℂ} {α : ℝ}
    (h1 : IsUnit ((α : ℂ) • T - Complex.I • W₁))
    (h2 : IsUnit ((α : ℂ) • T + Complex.I • W₂)) (hT : IsUnit T)
    (hα : 1 - 2 * α ≠ 0) :
    Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T α) (methodIIINExact W₁ W₂ T α) =
      ((α : ℂ) • T - Complex.I • W₁)⁻¹ * (((α - 1 : ℝ) : ℂ) • T - Complex.I • W₂) *
        ((α : ℂ) • T + Complex.I • W₂)⁻¹ * (((α - 1 : ℝ) : ℂ) • T + Complex.I • W₁) := by
  set c : ℂ := ((1 - 2 * α : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) Complex.I_ne_zero
  rw [Matrix.splittingIterMatrix_def, methodIIIM_inv_eq h1 h2 hT hα, methodIIINExact_def,
    smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul]
  set A₂ : Matrix n n ℂ := (α : ℂ) • T + Complex.I • W₂
  set B₂ : Matrix n n ℂ := ((1 - α : ℝ) : ℂ) • T + Complex.I • W₂
  have hB₂_eq : B₂ = A₂ - ((2 * α - 1 : ℝ) : ℂ) • T := by
    simp only [A₂, B₂]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hcomm : T * A₂⁻¹ * B₂ = B₂ * A₂⁻¹ * T := by
    calc T * A₂⁻¹ * B₂
        = T * A₂⁻¹ * (A₂ - ((2 * α - 1 : ℝ) : ℂ) • T) := by rw [hB₂_eq]
      _ = T * (A₂⁻¹ * A₂) - ((2 * α - 1 : ℝ) : ℂ) • (T * A₂⁻¹ * T) := by
            simp only [Matrix.mul_sub, mul_smul_comm, Matrix.mul_assoc]
      _ = (A₂ * A₂⁻¹) * T - ((2 * α - 1 : ℝ) : ℂ) • (T * A₂⁻¹ * T) := by
            rw [inv_mul_self_of_isUnit h2, mul_inv_self_of_isUnit h2, Matrix.mul_one,
              Matrix.one_mul]
      _ = (A₂ - ((2 * α - 1 : ℝ) : ℂ) • T) * A₂⁻¹ * T := by
            simp only [Matrix.sub_mul, smul_mul_assoc]
      _ = B₂ * A₂⁻¹ * T := by rw [← hB₂_eq]
  have hneg₂ : B₂ = -(((α - 1 : ℝ) : ℂ) • T - Complex.I • W₂) := by
    simp only [B₂]
    ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  have hneg₁ : (((1 - α : ℝ) : ℂ) • T - Complex.I • W₁) =
      -(((α - 1 : ℝ) : ℂ) • T + Complex.I • W₁) := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  calc ((α : ℂ) • T - Complex.I • W₁)⁻¹ * T * A₂⁻¹ *
          (B₂ * T⁻¹ * (((1 - α : ℝ) : ℂ) • T - Complex.I • W₁))
      = ((α : ℂ) • T - Complex.I • W₁)⁻¹ * (T * A₂⁻¹ * B₂) * T⁻¹ *
          (((1 - α : ℝ) : ℂ) • T - Complex.I • W₁) := by
          simp only [Matrix.mul_assoc]
    _ = ((α : ℂ) • T - Complex.I • W₁)⁻¹ * (B₂ * A₂⁻¹ * T) * T⁻¹ *
          (((1 - α : ℝ) : ℂ) • T - Complex.I • W₁) := by
          rw [hcomm]
    _ = ((α : ℂ) • T - Complex.I • W₁)⁻¹ * B₂ * A₂⁻¹ * (T * T⁻¹) *
          (((1 - α : ℝ) : ℂ) • T - Complex.I • W₁) := by
          simp only [Matrix.mul_assoc]
    _ = ((α : ℂ) • T - Complex.I • W₁)⁻¹ * B₂ * A₂⁻¹ *
          (((1 - α : ℝ) : ℂ) • T - Complex.I • W₁) := by
          rw [mul_inv_self_of_isUnit hT, Matrix.mul_one]
    _ = ((α : ℂ) • T - Complex.I • W₁)⁻¹ * (-(((α - 1 : ℝ) : ℂ) • T - Complex.I • W₂)) *
          A₂⁻¹ * (-(((α - 1 : ℝ) : ℂ) • T + Complex.I • W₁)) := by
          rw [hneg₂, hneg₁]
    _ = ((α : ℂ) • T - Complex.I • W₁)⁻¹ * (((α - 1 : ℝ) : ℂ) • T - Complex.I • W₂) *
          A₂⁻¹ * (((α - 1 : ℝ) : ℂ) • T + Complex.I • W₁) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-- The Method III shift vector equals `-(methodIIIM⁻¹ *ᵥ b)` (`OA-MP-DKS.tex`, line 320
erratum repair). -/
theorem methodIIIG_eq_neg_inv_mulVec {W₁ W₂ T : Matrix n n ℂ} {α : ℝ}
    (h1 : IsUnit ((α : ℂ) • T - Complex.I • W₁))
    (h2 : IsUnit ((α : ℂ) • T + Complex.I • W₂)) (hT : IsUnit T)
    (hα : 1 - 2 * α ≠ 0) (b : n → ℂ) :
    methodIIIG W₁ W₂ T α b = -((methodIIIM W₁ W₂ T α)⁻¹ *ᵥ b) := by
  rw [methodIIIG_def, methodIIIM_inv_eq h1 h2 hT hα]
  have hcoeff : (((2 * α - 1 : ℝ) : ℂ) * Complex.I) = -(((1 - 2 * α : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hcoeff, neg_smul, neg_mulVec]

/-- Stationary affine form of Method III:
`methodIIISweep W₁ W₂ T α b x = B_III *ᵥ x - methodIIIG W₁ W₂ T α b`. -/
theorem methodIIISweep_eq {W₁ W₂ T : Matrix n n ℂ} {α : ℝ}
    (h1 : IsUnit ((α : ℂ) • T - Complex.I • W₁))
    (h2 : IsUnit ((α : ℂ) • T + Complex.I • W₂)) (hT : IsUnit T)
    (hα : 1 - 2 * α ≠ 0) (b x : n → ℂ) :
    methodIIISweep W₁ W₂ T α b x =
      Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T α) (methodIIINExact W₁ W₂ T α) *ᵥ x -
        methodIIIG W₁ W₂ T α b := by
  rw [methodIIISweep_def, methodIIIHalfStep_def, methodIIIB_exact_eq h1 h2 hT hα, methodIIIG_def]
  set A₁ : Matrix n n ℂ := (α : ℂ) • T - Complex.I • W₁
  set A₂ : Matrix n n ℂ := (α : ℂ) • T + Complex.I • W₂
  set B₁ : Matrix n n ℂ := ((α - 1 : ℝ) : ℂ) • T + Complex.I • W₁
  set B₂ : Matrix n n ℂ := ((α - 1 : ℝ) : ℂ) • T - Complex.I • W₂
  have hsum : B₂ + A₂ = ((2 * α - 1 : ℝ) : ℂ) • T := by
    simp only [A₂, B₂]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hb : B₂ *ᵥ (A₂⁻¹ *ᵥ (Complex.I • b)) + Complex.I • b =
      (((2 * α - 1 : ℝ) : ℂ) * Complex.I) • ((T * A₂⁻¹) *ᵥ b) := by
    calc B₂ *ᵥ (A₂⁻¹ *ᵥ (Complex.I • b)) + Complex.I • b
        = Complex.I • ((B₂ * A₂⁻¹) *ᵥ b + (A₂ * A₂⁻¹) *ᵥ b) := by
            rw [mulVec_smul, mulVec_smul, mulVec_mulVec, mul_inv_self_of_isUnit h2, one_mulVec,
              smul_add]
      _ = Complex.I • (((B₂ + A₂) * A₂⁻¹) *ᵥ b) := by
            rw [← add_mulVec, ← Matrix.add_mul]
      _ = (((2 * α - 1 : ℝ) : ℂ) * Complex.I) • ((T * A₂⁻¹) *ᵥ b) := by
            rw [hsum, smul_mul_assoc, smul_mulVec, smul_smul, mul_comm Complex.I]
  have hstep : B₂ *ᵥ (A₂⁻¹ *ᵥ (B₁ *ᵥ x - Complex.I • b)) - Complex.I • b =
      (B₂ * A₂⁻¹ * B₁) *ᵥ x -
        ((((2 * α - 1 : ℝ) : ℂ) * Complex.I) • ((T * A₂⁻¹) *ᵥ b)) := by
    rw [mulVec_sub, mulVec_sub, sub_sub, hb, mulVec_mulVec, mulVec_mulVec]
  calc A₁⁻¹ *ᵥ (B₂ *ᵥ (A₂⁻¹ *ᵥ (B₁ *ᵥ x - Complex.I • b)) - Complex.I • b)
      = A₁⁻¹ *ᵥ ((B₂ * A₂⁻¹ * B₁) *ᵥ x -
          ((((2 * α - 1 : ℝ) : ℂ) * Complex.I) • ((T * A₂⁻¹) *ᵥ b))) := by rw [hstep]
    _ = (A₁⁻¹ * B₂ * A₂⁻¹ * B₁) *ᵥ x -
          ((((2 * α - 1 : ℝ) : ℂ) * Complex.I) • (A₁⁻¹ * T * A₂⁻¹)) *ᵥ b := by
          simp only [mulVec_sub, mulVec_smul, smul_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- `methodIIISweep` coincides with
`Matrix.splittingStep (methodIIIM W₁ W₂ T α) (methodIIINExact W₁ W₂ T α)`. -/
theorem methodIIISweep_eq_splittingStep {W₁ W₂ T : Matrix n n ℂ} {α : ℝ}
    (h1 : IsUnit ((α : ℂ) • T - Complex.I • W₁))
    (h2 : IsUnit ((α : ℂ) • T + Complex.I • W₂)) (hT : IsUnit T)
    (hα : 1 - 2 * α ≠ 0) (b x : n → ℂ) :
    methodIIISweep W₁ W₂ T α b x =
      Matrix.splittingStep (methodIIIM W₁ W₂ T α) (methodIIINExact W₁ W₂ T α) b x := by
  rw [methodIIISweep_eq h1 h2 hT hα b x, methodIIIG_eq_neg_inv_mulVec h1 h2 hT hα b,
    Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add, sub_neg_eq_add]

end MethodIIISplitting

end Papers.arxiv_2110_00537
