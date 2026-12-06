module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Germano, Carolyn E Phelan, Daniele
   Marazzina, Gianluca Fusai, "Solution of Wiener-Hopf and Fredholm integral equations by fast
   Hilbert and Fourier transforms", arXiv:2106.05326, https://arxiv.org/abs/2106.05326. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2106_05326.FourierHilbert

/-!
# Noble and Voronin Matrix Formulations and Voronin Iteration

This module formalizes Sections 4.4, 4.5, and 4.6 of Guido Germano, Carolyn E. Phelan,
Daniele Marazzina, and Gianluca Fusai, *"Solution of Wiener-Hopf and Fredholm integral
equations by fast Hilbert and Fourier transforms"* (`arXiv:2106.05326`), under standard
Lean axioms.

## Main declarations
- `nobleGenMat1`, `nobleGenMat2`, `nobleGenMat3`, `nobleGenVecPos`, `nobleGenVecNeg`,
  `nobleGenVecRhs`, `noble_gen_matrix_eq`: Noble's general `(c, d)`-parameterized `2 × 2` matrix
  system for the coupled Wiener-Hopf equations of the finite-interval Fredholm problem.
- `nobleL1`, `nobleL2`, `nobleL1Inv`, `nobleL2Inv`, `nobleL`, `nobleLInv`, `nobleVecPos`,
  `nobleVecNeg`, `nobleVecGPlus`, `noble_spec_matrix_eq`, `noble_reduced_eq`,
  `noble_reduced_inv_eq`: specialization to `c = a, d = b`, exact two-sided matrix inverses,
  triangular reduction `L = L₂⁻¹ L₁` and `L⁻¹ = L₁⁻¹ L₂`, and reduced matrix systems.
- `voronin_f0_identity`, `voronin_f0_eq_iff`, `voroninMrMinusInv`, `voroninMrMinus`,
  `voroninMrPlus`, `voroninM`, `voroninPhiPlus`, `voroninPhiMinus`, `voroninVecG`,
  `voronin_matrix_eq`, `voronin_reduced_matrix_eq`: Voronin's kernel-splitting decomposition,
  `2 × 2` right-factor matrices, exact inverse `M_{r-} M_{r-}⁻¹ = I`, product `M = M_{r-} M_{r+}`,
  and coupled systems.
- `voroninStep1C`, `voroninStep1Phi1Plus`, `voroninStep1Phi1Minus`, `voroninStep1F0`,
  `voroninStep2C`, `voroninStep2Phi2Minus`, `voroninStep2Phi2Plus`, `voroninStep2F0`,
  `voroninIterStep`, `voroninIterSeq`, `voroninIterSeqAlt`, `voroninStep1_eq`,
  `voroninStep2_eq`, `voroninIter_fixedPoint_solves`: Voronin's alternating two-step iterative
  solver and fixed-point consistency with the Fourier-space Fredholm equation.

## Source correspondence
- Section 4.4 (`sec:Noble`): Eqs. `(4.14)`--`(4.21)` (`nobleGenMat1`--`noble_reduced_inv_eq`).
- Section 4.5 (`sec:Voronin`): Eqs. `(4.22)`--`(4.29)` (`voronin_f0_identity` through
  `voronin_reduced_matrix_eq`).
- Section 4.6 (`sec:iterative_Voronin`): Eqs. `(4.31)`--`(4.39)` (`voroninStep1C` through
  `voroninIter_fixedPoint_solves`).

## Formalization Notes
In `arXiv:2106.05326`, Section 4.5 Eq. `(4.26)` omits the diagonal-normalization remainder
`((1 - λ) / 2) f̂₀` when `λ ≠ 1` (vanishing when `λ = 1`, i.e., when `λ` is absorbed into
`k̂₋, k̂₊`); `voronin_matrix_eq_general` records the exact identity for arbitrary `λ` and
`voronin_matrix_eq` recovers Eq. `(4.26)` for `λ = 1`. In Section 4.6, Eqs. `(4.31)` and
`(4.32)` print a minus sign before `(1 - k̂₋)⁻¹ φ̂₁₋` and `(1 - k̂₊)⁻¹ φ̂₂₊` instead of `+`, and
Eq. `(4.37)` prints `ĝ₀ - φ̂₁₊` instead of `ĝ₀ + φ̂₁₊`; `voroninStep1_eq`, `voroninStep2_eq`,
and `voroninIter_fixedPoint_solves` formalize the algebraically consistent equations.
-/

@[expose] public section

open Complex Matrix

namespace Papers.arxiv_2106_05326

private lemma exp_I_sub_mul_neg (u v ξ : ℝ) :
    Complex.exp (Complex.I * (u - v) * ξ) * Complex.exp (-Complex.I * u * ξ) =
      Complex.exp (-Complex.I * v * ξ) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma exp_I_sub_mul_symm (u v ξ : ℝ) :
    Complex.exp (Complex.I * (u - v) * ξ) * Complex.exp (Complex.I * (v - u) * ξ) = 1 := by
  rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring

/-! ### Section 4.4: Noble's `2 × 2` Matrix Factorisation Approach -/

/-- First `2 × 2` matrix in Noble's general `(c, d)`-parameterized Wiener-Hopf system. -/
noncomputable def nobleGenMat1 (l_hat : ℂ) (a b d ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then l_hat
    else Complex.exp (Complex.I * (d - a) * ξ))
    else (if j = 0 then 0 else Complex.exp (Complex.I * (d - b) * ξ))
/-- Definitional unfolding lemma for `nobleGenMat1`. -/
theorem nobleGenMat1_def (l_hat : ℂ) (a b d ξ : ℝ) :
    nobleGenMat1 l_hat a b d ξ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then l_hat else Complex.exp (Complex.I * (d - a) * ξ))
      else (if j = 0 then 0 else Complex.exp (Complex.I * (d - b) * ξ)) := rfl
/-- Entrywise evaluation of `nobleGenMat1`. -/
@[simp, grind =] theorem nobleGenMat1_apply (l_hat : ℂ) (a b d ξ : ℝ) (i j : Fin 2) :
    nobleGenMat1 l_hat a b d ξ i j =
      if i = 0 then (if j = 0 then l_hat else Complex.exp (Complex.I * (d - a) * ξ))
      else (if j = 0 then 0 else Complex.exp (Complex.I * (d - b) * ξ)) := rfl

/-- Second `2 × 2` matrix in Noble's general `(c, d)`-parameterized Wiener-Hopf system. -/
noncomputable def nobleGenMat2 (l_hat : ℂ) (a b c ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 0
    else Complex.exp (Complex.I * (c - a) * ξ))
    else (if j = 0 then l_hat else Complex.exp (Complex.I * (c - b) * ξ))
/-- Definitional unfolding lemma for `nobleGenMat2`. -/
theorem nobleGenMat2_def (l_hat : ℂ) (a b c ξ : ℝ) :
    nobleGenMat2 l_hat a b c ξ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else Complex.exp (Complex.I * (c - a) * ξ))
      else (if j = 0 then l_hat else Complex.exp (Complex.I * (c - b) * ξ)) := rfl
/-- Entrywise evaluation of `nobleGenMat2`. -/
@[simp, grind =] theorem nobleGenMat2_apply (l_hat : ℂ) (a b c ξ : ℝ) (i j : Fin 2) :
    nobleGenMat2 l_hat a b c ξ i j =
      if i = 0 then (if j = 0 then 0 else Complex.exp (Complex.I * (c - a) * ξ))
      else (if j = 0 then l_hat else Complex.exp (Complex.I * (c - b) * ξ)) := rfl

/-- Right-hand-side `2 × 2` matrix in Noble's general Wiener-Hopf system. -/
noncomputable def nobleGenMat3 (l_hat : ℂ) (a b ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then l_hat else Complex.exp (Complex.I * (a - b) * ξ))
/-- Definitional unfolding lemma for `nobleGenMat3`. -/
theorem nobleGenMat3_def (l_hat : ℂ) (a b ξ : ℝ) :
    nobleGenMat3 l_hat a b ξ = Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then l_hat else Complex.exp (Complex.I * (a - b) * ξ)) := rfl
/-- Entrywise evaluation of `nobleGenMat3`. -/
@[simp, grind =] theorem nobleGenMat3_apply (l_hat : ℂ) (a b ξ : ℝ) (i j : Fin 2) :
    nobleGenMat3 l_hat a b ξ i j = if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then l_hat else Complex.exp (Complex.I * (a - b) * ξ)) := rfl

/-- Positive unknown vector `(f̂₀ e^{-i a ξ}, f̂₊ e^{-i d ξ})ᵀ` in Noble's general system. -/
noncomputable def nobleGenVecPos (f0 f_plus : ℂ) (a d ξ : ℝ) : Fin 2 → ℂ := fun i : Fin 2 ↦
  if i = 0 then f0 * Complex.exp (-Complex.I * a * ξ) else f_plus * Complex.exp (-Complex.I * d * ξ)
/-- Definitional unfolding lemma for `nobleGenVecPos`. -/
theorem nobleGenVecPos_def (f0 f_plus : ℂ) (a d ξ : ℝ) :
    nobleGenVecPos f0 f_plus a d ξ = fun i : Fin 2 ↦
      if i = 0 then f0 * Complex.exp (-Complex.I * a * ξ)
      else f_plus * Complex.exp (-Complex.I * d * ξ) := rfl
/-- Componentwise evaluation of `nobleGenVecPos`. -/
@[simp, grind =] theorem nobleGenVecPos_apply (f0 f_plus : ℂ) (a d ξ : ℝ) (i : Fin 2) :
    nobleGenVecPos f0 f_plus a d ξ i = if i = 0 then f0 * Complex.exp (-Complex.I * a * ξ)
      else f_plus * Complex.exp (-Complex.I * d * ξ) := rfl

/-- Negative unknown vector `(f̂₀ e^{-i b ξ}, f̂₋ e^{-i c ξ})ᵀ` in Noble's general system. -/
noncomputable def nobleGenVecNeg (f0 f_minus : ℂ) (b c ξ : ℝ) : Fin 2 → ℂ := fun i : Fin 2 ↦
  if i = 0 then f0 * Complex.exp (-Complex.I * b * ξ)
    else f_minus * Complex.exp (-Complex.I * c * ξ)
/-- Definitional unfolding lemma for `nobleGenVecNeg`. -/
theorem nobleGenVecNeg_def (f0 f_minus : ℂ) (b c ξ : ℝ) :
    nobleGenVecNeg f0 f_minus b c ξ = fun i : Fin 2 ↦
      if i = 0 then f0 * Complex.exp (-Complex.I * b * ξ)
      else f_minus * Complex.exp (-Complex.I * c * ξ) := rfl
/-- Componentwise evaluation of `nobleGenVecNeg`. -/
@[simp, grind =] theorem nobleGenVecNeg_apply (f0 f_minus : ℂ) (b c ξ : ℝ) (i : Fin 2) :
    nobleGenVecNeg f0 f_minus b c ξ i = if i = 0 then f0 * Complex.exp (-Complex.I * b * ξ)
      else f_minus * Complex.exp (-Complex.I * c * ξ) := rfl

/-- Forcing vector `(0, ĝ₀ e^{-i a ξ})ᵀ` in Noble's system. -/
noncomputable def nobleGenVecRhs (g0 : ℂ) (a ξ : ℝ) : Fin 2 → ℂ := fun i : Fin 2 ↦
  if i = 0 then 0 else g0 * Complex.exp (-Complex.I * a * ξ)
/-- Definitional unfolding lemma for `nobleGenVecRhs`. -/
theorem nobleGenVecRhs_def (g0 : ℂ) (a ξ : ℝ) :
    nobleGenVecRhs g0 a ξ = fun i : Fin 2 ↦
      if i = 0 then 0 else g0 * Complex.exp (-Complex.I * a * ξ) := rfl
/-- Componentwise evaluation of `nobleGenVecRhs`. -/
@[simp, grind =] theorem nobleGenVecRhs_apply (g0 : ℂ) (a ξ : ℝ) (i : Fin 2) :
    nobleGenVecRhs g0 a ξ i = if i = 0 then 0 else g0 * Complex.exp (-Complex.I * a * ξ) := rfl

/-- Noble's general `(c, d)`-parameterized `2 × 2` matrix equation equivalent to
`l̂ f̂₀ + f̂₋ + f̂₊ = ĝ₀` modulated by `e^{-i a ξ}` and `e^{-i b ξ}`. -/
theorem noble_gen_matrix_eq (l_hat f0 f_minus f_plus g0 : ℂ) (a b c d ξ : ℝ)
    (heq : l_hat * f0 + f_minus + f_plus = g0) :
    (nobleGenMat1 l_hat a b d ξ).mulVec (nobleGenVecPos f0 f_plus a d ξ) +
      (nobleGenMat2 l_hat a b c ξ).mulVec (nobleGenVecNeg f0 f_minus b c ξ) =
      (nobleGenMat3 l_hat a b ξ).mulVec (nobleGenVecRhs g0 a ξ) := by
  ext i; fin_cases i
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Fin.isValue, nobleGenMat1_apply, nobleGenMat2_apply, nobleGenMat3_apply,
      nobleGenVecPos_apply, nobleGenVecNeg_apply, nobleGenVecRhs_apply, ↓reduceIte, one_ne_zero]
    have hd := exp_I_sub_mul_neg d a ξ; have hc := exp_I_sub_mul_neg c a ξ
    linear_combination Complex.exp (-Complex.I * a * ξ) * heq + f_plus * hd + f_minus * hc
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
      Fin.isValue, nobleGenMat1_apply, nobleGenMat2_apply, nobleGenMat3_apply,
      nobleGenVecPos_apply, nobleGenVecNeg_apply, nobleGenVecRhs_apply, ↓reduceIte, one_ne_zero]
    have hd := exp_I_sub_mul_neg d b ξ; have hc := exp_I_sub_mul_neg c b ξ
    have ha := exp_I_sub_mul_neg a b ξ
    linear_combination Complex.exp (-Complex.I * b * ξ) * heq + f_plus * hd + f_minus * hc - g0 * ha

/-- Matrix `L̂₁` obtained by specializing `c = a, d = b` in Noble's formulation. -/
noncomputable def nobleL1 (l_hat : ℂ) (a b ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then l_hat
    else Complex.exp (Complex.I * (b - a) * ξ)) else (if j = 0 then 0 else 1)
/-- Definitional unfolding lemma for `nobleL1`. -/
theorem nobleL1_def (l_hat : ℂ) (a b ξ : ℝ) :
    nobleL1 l_hat a b ξ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then l_hat else Complex.exp (Complex.I * (b - a) * ξ))
      else (if j = 0 then 0 else 1) := rfl
/-- Entrywise evaluation of `nobleL1`. -/
@[simp, grind =] theorem nobleL1_apply (l_hat : ℂ) (a b ξ : ℝ) (i j : Fin 2) :
    nobleL1 l_hat a b ξ i j =
      if i = 0 then (if j = 0 then l_hat else Complex.exp (Complex.I * (b - a) * ξ))
      else (if j = 0 then 0 else 1) := rfl

/-- `nobleL1` equals `nobleGenMat1` specialized to `d = b`. -/
theorem nobleL1_eq_nobleGenMat1 (l_hat : ℂ) (a b ξ : ℝ) :
    nobleL1 l_hat a b ξ = nobleGenMat1 l_hat a b b ξ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix `L̂₂` obtained by specializing `c = a, d = b` in Noble's formulation. -/
noncomputable def nobleL2 (l_hat : ℂ) (a b ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then l_hat else Complex.exp (Complex.I * (a - b) * ξ))
/-- Definitional unfolding lemma for `nobleL2`. -/
theorem nobleL2_def (l_hat : ℂ) (a b ξ : ℝ) :
    nobleL2 l_hat a b ξ = Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then l_hat else Complex.exp (Complex.I * (a - b) * ξ)) := rfl
/-- Entrywise evaluation of `nobleL2`. -/
@[simp, grind =] theorem nobleL2_apply (l_hat : ℂ) (a b ξ : ℝ) (i j : Fin 2) :
    nobleL2 l_hat a b ξ i j = if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then l_hat else Complex.exp (Complex.I * (a - b) * ξ)) := rfl

/-- `nobleL2` equals `nobleGenMat2` specialized to `c = a`. -/
theorem nobleL2_eq_nobleGenMat2 (l_hat : ℂ) (a b ξ : ℝ) :
    nobleL2 l_hat a b ξ = nobleGenMat2 l_hat a b a ξ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `nobleL2` equals `nobleGenMat3`. -/
theorem nobleL2_eq_nobleGenMat3 (l_hat : ℂ) (a b ξ : ℝ) :
    nobleL2 l_hat a b ξ = nobleGenMat3 l_hat a b ξ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Specialized positive vector `f̂₊ = (f̂₀ e^{-i a ξ}, f̂₊ e^{-i b ξ})ᵀ` for `c = a, d = b`. -/
noncomputable def nobleVecPos (f0 f_plus : ℂ) (a b ξ : ℝ) : Fin 2 → ℂ :=
  nobleGenVecPos f0 f_plus a b ξ
/-- Definitional unfolding lemma for `nobleVecPos`. -/
theorem nobleVecPos_def (f0 f_plus : ℂ) (a b ξ : ℝ) :
    nobleVecPos f0 f_plus a b ξ = nobleGenVecPos f0 f_plus a b ξ := rfl
/-- Componentwise evaluation of `nobleVecPos`. -/
@[simp, grind =] theorem nobleVecPos_apply (f0 f_plus : ℂ) (a b ξ : ℝ) (i : Fin 2) :
    nobleVecPos f0 f_plus a b ξ i = nobleGenVecPos f0 f_plus a b ξ i := rfl

/-- Specialized negative vector `f̂₋ = (f̂₀ e^{-i b ξ}, f̂₋ e^{-i a ξ})ᵀ` for `c = a, d = b`. -/
noncomputable def nobleVecNeg (f0 f_minus : ℂ) (a b ξ : ℝ) : Fin 2 → ℂ :=
  nobleGenVecNeg f0 f_minus b a ξ
/-- Definitional unfolding lemma for `nobleVecNeg`. -/
theorem nobleVecNeg_def (f0 f_minus : ℂ) (a b ξ : ℝ) :
    nobleVecNeg f0 f_minus a b ξ = nobleGenVecNeg f0 f_minus b a ξ := rfl
/-- Componentwise evaluation of `nobleVecNeg`. -/
@[simp, grind =] theorem nobleVecNeg_apply (f0 f_minus : ℂ) (a b ξ : ℝ) (i : Fin 2) :
    nobleVecNeg f0 f_minus a b ξ i = nobleGenVecNeg f0 f_minus b a ξ i := rfl

/-- Specialized right-hand-side vector `ĝ₊ = (0, ĝ₀ e^{-i a ξ})ᵀ`. -/
noncomputable def nobleVecGPlus (g0 : ℂ) (a ξ : ℝ) : Fin 2 → ℂ := nobleGenVecRhs g0 a ξ
/-- Definitional unfolding lemma for `nobleVecGPlus`. -/
theorem nobleVecGPlus_def (g0 : ℂ) (a ξ : ℝ) : nobleVecGPlus g0 a ξ = nobleGenVecRhs g0 a ξ := rfl
/-- Componentwise evaluation of `nobleVecGPlus`. -/
@[simp, grind =] theorem nobleVecGPlus_apply (g0 : ℂ) (a ξ : ℝ) (i : Fin 2) :
    nobleVecGPlus g0 a ξ i = nobleGenVecRhs g0 a ξ i := rfl

/-- Explicit inverse `L̂₂⁻¹ = l̂⁻¹ [[-e^{i(a-b)ξ}, 1], [l̂, 0]]` of `nobleL2`. -/
noncomputable def nobleL2Inv (l_hat : ℂ) (a b ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  l_hat⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0
    then -Complex.exp (Complex.I * (a - b) * ξ) else 1) else (if j = 0 then l_hat else 0)
/-- Definitional unfolding lemma for `nobleL2Inv`. -/
theorem nobleL2Inv_def (l_hat : ℂ) (a b ξ : ℝ) :
    nobleL2Inv l_hat a b ξ = l_hat⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -Complex.exp (Complex.I * (a - b) * ξ) else 1)
      else (if j = 0 then l_hat else 0) := rfl
/-- Entrywise evaluation of `nobleL2Inv`. -/
@[simp, grind =] theorem nobleL2Inv_apply (l_hat : ℂ) (a b ξ : ℝ) (i j : Fin 2) :
    nobleL2Inv l_hat a b ξ i j = l_hat⁻¹ *
      (if i = 0 then (if j = 0 then -Complex.exp (Complex.I * (a - b) * ξ) else 1)
      else (if j = 0 then l_hat else 0)) := rfl

/-- Explicit inverse `L̂₁⁻¹ = l̂⁻¹ [[1, -e^{i(b-a)ξ}], [0, l̂]]` of `nobleL1`. -/
noncomputable def nobleL1Inv (l_hat : ℂ) (a b ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  l_hat⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1
    else -Complex.exp (Complex.I * (b - a) * ξ)) else (if j = 0 then 0 else l_hat)
/-- Definitional unfolding lemma for `nobleL1Inv`. -/
theorem nobleL1Inv_def (l_hat : ℂ) (a b ξ : ℝ) :
    nobleL1Inv l_hat a b ξ = l_hat⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else -Complex.exp (Complex.I * (b - a) * ξ))
      else (if j = 0 then 0 else l_hat) := rfl
/-- Entrywise evaluation of `nobleL1Inv`. -/
@[simp, grind =] theorem nobleL1Inv_apply (l_hat : ℂ) (a b ξ : ℝ) (i j : Fin 2) :
    nobleL1Inv l_hat a b ξ i j = l_hat⁻¹ *
      (if i = 0 then (if j = 0 then 1 else -Complex.exp (Complex.I * (b - a) * ξ))
      else (if j = 0 then 0 else l_hat)) := rfl

/-- Reduced lower-triangular Noble matrix `L̂ = [[-e^{i(a-b)ξ}, 0], [l̂, e^{i(b-a)ξ}]]`. -/
noncomputable def nobleL (l_hat : ℂ) (a b ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0
    then -Complex.exp (Complex.I * (a - b) * ξ) else 0)
    else (if j = 0 then l_hat else Complex.exp (Complex.I * (b - a) * ξ))
/-- Definitional unfolding lemma for `nobleL`. -/
theorem nobleL_def (l_hat : ℂ) (a b ξ : ℝ) :
    nobleL l_hat a b ξ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -Complex.exp (Complex.I * (a - b) * ξ) else 0)
      else (if j = 0 then l_hat else Complex.exp (Complex.I * (b - a) * ξ)) := rfl
/-- Entrywise evaluation of `nobleL`. -/
@[simp, grind =] theorem nobleL_apply (l_hat : ℂ) (a b ξ : ℝ) (i j : Fin 2) :
    nobleL l_hat a b ξ i j =
      if i = 0 then (if j = 0 then -Complex.exp (Complex.I * (a - b) * ξ) else 0)
      else (if j = 0 then l_hat else Complex.exp (Complex.I * (b - a) * ξ)) := rfl

/-- Inverse reduced matrix `L̂⁻¹ = [[-e^{i(b-a)ξ}, 0], [l̂, e^{i(a-b)ξ}]]`. -/
noncomputable def nobleLInv (l_hat : ℂ) (a b ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0
    then -Complex.exp (Complex.I * (b - a) * ξ) else 0)
    else (if j = 0 then l_hat else Complex.exp (Complex.I * (a - b) * ξ))
/-- Definitional unfolding lemma for `nobleLInv`. -/
theorem nobleLInv_def (l_hat : ℂ) (a b ξ : ℝ) :
    nobleLInv l_hat a b ξ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -Complex.exp (Complex.I * (b - a) * ξ) else 0)
      else (if j = 0 then l_hat else Complex.exp (Complex.I * (a - b) * ξ)) := rfl
/-- Entrywise evaluation of `nobleLInv`. -/
@[simp, grind =] theorem nobleLInv_apply (l_hat : ℂ) (a b ξ : ℝ) (i j : Fin 2) :
    nobleLInv l_hat a b ξ i j =
      if i = 0 then (if j = 0 then -Complex.exp (Complex.I * (b - a) * ξ) else 0)
      else (if j = 0 then l_hat else Complex.exp (Complex.I * (a - b) * ξ)) := rfl

/-- Specialized Noble matrix equation `L̂₁ f̂₊ + L̂₂ f̂₋ = L̂₂ ĝ₊` for `c = a, d = b`. -/
theorem noble_spec_matrix_eq (l_hat f0 f_minus f_plus g0 : ℂ) (a b ξ : ℝ)
    (heq : l_hat * f0 + f_minus + f_plus = g0) :
    (nobleL1 l_hat a b ξ).mulVec (nobleVecPos f0 f_plus a b ξ) +
      (nobleL2 l_hat a b ξ).mulVec (nobleVecNeg f0 f_minus a b ξ) =
      (nobleL2 l_hat a b ξ).mulVec (nobleVecGPlus g0 a ξ) := by
  rw [nobleL1_eq_nobleGenMat1, nobleL2_eq_nobleGenMat3, nobleVecPos_def, nobleVecNeg_def,
    nobleVecGPlus_def]
  conv_lhs => rw [← nobleL2_eq_nobleGenMat3, nobleL2_eq_nobleGenMat2]
  exact noble_gen_matrix_eq l_hat f0 f_minus f_plus g0 a b a b ξ heq

/-- Left inverse identity `L̂₂⁻¹ L̂₂ = I` for `l̂ ≠ 0`. -/
theorem nobleL2Inv_mul_nobleL2 {l_hat : ℂ} (hl : l_hat ≠ 0) (a b ξ : ℝ) :
    nobleL2Inv l_hat a b ξ * nobleL2 l_hat a b ξ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hl]

/-- Right inverse identity `L̂₂ L̂₂⁻¹ = I` for `l̂ ≠ 0`. -/
theorem nobleL2_mul_nobleL2Inv {l_hat : ℂ} (hl : l_hat ≠ 0) (a b ξ : ℝ) :
    nobleL2 l_hat a b ξ * nobleL2Inv l_hat a b ξ = 1 := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, inv_mul_cancel₀ hl]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]; field_simp [hl]; ring
  · simp [Matrix.mul_apply, mul_inv_cancel₀ hl]

/-- Left inverse identity `L̂₁⁻¹ L̂₁ = I` for `l̂ ≠ 0`. -/
theorem nobleL1Inv_mul_nobleL1 {l_hat : ℂ} (hl : l_hat ≠ 0) (a b ξ : ℝ) :
    nobleL1Inv l_hat a b ξ * nobleL1 l_hat a b ξ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hl]

/-- Right inverse identity `L̂₁ L̂₁⁻¹ = I` for `l̂ ≠ 0`. -/
theorem nobleL1_mul_nobleL1Inv {l_hat : ℂ} (hl : l_hat ≠ 0) (a b ξ : ℝ) :
    nobleL1 l_hat a b ξ * nobleL1Inv l_hat a b ξ = 1 := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, mul_inv_cancel₀ hl]
  · simp [Matrix.mul_apply]; field_simp [hl]; ring
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, inv_mul_cancel₀ hl]

/-- Triangular matrix identity `L̂₂⁻¹ L̂₁ = L̂` for `l̂ ≠ 0`. -/
theorem nobleL2Inv_mul_nobleL1_eq_nobleL {l_hat : ℂ} (hl : l_hat ≠ 0) (a b ξ : ℝ) :
    nobleL2Inv l_hat a b ξ * nobleL1 l_hat a b ξ = nobleL l_hat a b ξ := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply]; field_simp [hl]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -l_hat⁻¹ * exp_I_sub_mul_symm a b ξ
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]; field_simp [hl]

/-- Triangular inverse matrix identity `L̂₁⁻¹ L̂₂ = L̂⁻¹` for `l̂ ≠ 0`. -/
theorem nobleL1Inv_mul_nobleL2_eq_nobleLInv {l_hat : ℂ} (hl : l_hat ≠ 0) (a b ξ : ℝ) :
    nobleL1Inv l_hat a b ξ * nobleL2 l_hat a b ξ = nobleLInv l_hat a b ξ := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply]; field_simp [hl]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -l_hat⁻¹ * exp_I_sub_mul_symm b a ξ
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]; field_simp [hl]

/-- Exact right inverse `L̂ L̂⁻¹ = I`. -/
theorem nobleL_mul_nobleLInv (l_hat : ℂ) (a b ξ : ℝ) :
    nobleL l_hat a b ξ * nobleLInv l_hat a b ξ = 1 := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, exp_I_sub_mul_symm a b ξ]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, exp_I_sub_mul_symm b a ξ]

/-- Exact left inverse `L̂⁻¹ L̂ = I`. -/
theorem nobleLInv_mul_nobleL (l_hat : ℂ) (a b ξ : ℝ) :
    nobleLInv l_hat a b ξ * nobleL l_hat a b ξ = 1 := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, exp_I_sub_mul_symm b a ξ]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, exp_I_sub_mul_symm a b ξ]

/-- Reduced Noble matrix equation `L̂ f̂₊ + f̂₋ = ĝ₊`. -/
theorem noble_reduced_eq (l_hat f0 f_minus f_plus g0 : ℂ) (a b ξ : ℝ)
    (heq : l_hat * f0 + f_minus + f_plus = g0) :
    (nobleL l_hat a b ξ).mulVec (nobleVecPos f0 f_plus a b ξ) +
      nobleVecNeg f0 f_minus a b ξ = nobleVecGPlus g0 a ξ := by
  ext i; fin_cases i
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Fin.isValue, nobleL_apply, nobleVecPos_apply, nobleGenVecPos_apply, nobleVecNeg_apply,
      nobleGenVecNeg_apply, nobleVecGPlus_apply, nobleGenVecRhs_apply, ↓reduceIte, one_ne_zero]
    have h := exp_I_sub_mul_neg a b ξ
    linear_combination -f0 * h
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
      Fin.isValue, nobleL_apply, nobleVecPos_apply, nobleGenVecPos_apply, nobleVecNeg_apply,
      nobleGenVecNeg_apply, nobleVecGPlus_apply, nobleGenVecRhs_apply, ↓reduceIte, one_ne_zero]
    have h := exp_I_sub_mul_neg b a ξ
    linear_combination Complex.exp (-Complex.I * a * ξ) * heq + f_plus * h

/-- Dual reduced Noble matrix equation `f̂₊ + L̂⁻¹ f̂₋ = L̂⁻¹ ĝ₊`. -/
theorem noble_reduced_inv_eq (l_hat f0 f_minus f_plus g0 : ℂ) (a b ξ : ℝ)
    (heq : l_hat * f0 + f_minus + f_plus = g0) :
    nobleVecPos f0 f_plus a b ξ +
      (nobleLInv l_hat a b ξ).mulVec (nobleVecNeg f0 f_minus a b ξ) =
      (nobleLInv l_hat a b ξ).mulVec (nobleVecGPlus g0 a ξ) := by
  have hred := noble_reduced_eq l_hat f0 f_minus f_plus g0 a b ξ heq
  have hmul := congrArg (nobleLInv l_hat a b ξ).mulVec hred
  simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, nobleLInv_mul_nobleL,
    Matrix.one_mulVec] using hmul

/-! ### Section 4.5: Voronin's Matrix Factorisation Approach -/

/-- Algebraic equivalence between `f̂₀ - φ̂₁₊ - φ̂₂₋` and `(λ - (k̂₋ + k̂₊)) f̂₀ + φ̂₁₋ + φ̂₂₊`
under Voronin's definitions `φ̂₁₊ + φ̂₁₋ = (k̂₋ + (1 - λ)/2) f̂₀` and
`φ̂₂₊ + φ̂₂₋ = (k̂₊ + (1 - λ)/2) f̂₀`. -/
theorem voronin_f0_identity (l k_minus k_plus f0 phi1_plus phi1_minus phi2_plus phi2_minus : ℂ)
    (hphi1 : phi1_plus + phi1_minus = (k_minus + (1 - l) / 2) * f0)
    (hphi2 : phi2_plus + phi2_minus = (k_plus + (1 - l) / 2) * f0) :
    f0 - phi1_plus - phi2_minus = (l - (k_minus + k_plus)) * f0 + phi1_minus + phi2_plus := by
  linear_combination -hphi1 - hphi2

/-- Equivalence between `f̂₀ - φ̂₁₊ - φ̂₂₋ = ĝ₀` and the split Fourier-space Fredholm
equation `(λ - (k̂₋ + k̂₊)) f̂₀ + φ̂₁₋ + φ̂₂₊ = ĝ₀`. -/
theorem voronin_f0_eq_iff (l k_minus k_plus f0 g0 phi1_plus phi1_minus phi2_plus phi2_minus : ℂ)
    (hphi1 : phi1_plus + phi1_minus = (k_minus + (1 - l) / 2) * f0)
    (hphi2 : phi2_plus + phi2_minus = (k_plus + (1 - l) / 2) * f0) :
    f0 - phi1_plus - phi2_minus = g0 ↔
      (l - (k_minus + k_plus)) * f0 + phi1_minus + phi2_plus = g0 := by
  rw [voronin_f0_identity l k_minus k_plus f0 phi1_plus phi1_minus phi2_plus phi2_minus hphi1 hphi2]

/-- Vector `φ̂₊ = (φ̂₁₊ e^{-i a ξ}, φ̂₂₊ e^{-i b ξ})ᵀ` in Voronin's matrix formulation. -/
noncomputable def voroninPhiPlus (phi1_plus phi2_plus : ℂ) (a b ξ : ℝ) : Fin 2 → ℂ :=
  fun i : Fin 2 ↦ if i = 0 then phi1_plus * Complex.exp (-Complex.I * a * ξ)
    else phi2_plus * Complex.exp (-Complex.I * b * ξ)
/-- Definitional unfolding lemma for `voroninPhiPlus`. -/
theorem voroninPhiPlus_def (phi1_plus phi2_plus : ℂ) (a b ξ : ℝ) :
    voroninPhiPlus phi1_plus phi2_plus a b ξ = fun i : Fin 2 ↦
      if i = 0 then phi1_plus * Complex.exp (-Complex.I * a * ξ)
      else phi2_plus * Complex.exp (-Complex.I * b * ξ) := rfl
/-- Componentwise evaluation of `voroninPhiPlus`. -/
@[simp, grind =] theorem voroninPhiPlus_apply (phi1_plus phi2_plus : ℂ) (a b ξ : ℝ) (i : Fin 2) :
    voroninPhiPlus phi1_plus phi2_plus a b ξ i = if i = 0
      then phi1_plus * Complex.exp (-Complex.I * a * ξ)
      else phi2_plus * Complex.exp (-Complex.I * b * ξ) := rfl

/-- Vector `φ̂₋ = (φ̂₁₋ e^{-i a ξ}, φ̂₂₋ e^{-i b ξ})ᵀ` in Voronin's matrix formulation. -/
noncomputable def voroninPhiMinus (phi1_minus phi2_minus : ℂ) (a b ξ : ℝ) : Fin 2 → ℂ :=
  fun i : Fin 2 ↦ if i = 0 then phi1_minus * Complex.exp (-Complex.I * a * ξ)
    else phi2_minus * Complex.exp (-Complex.I * b * ξ)
/-- Definitional unfolding lemma for `voroninPhiMinus`. -/
theorem voroninPhiMinus_def (phi1_minus phi2_minus : ℂ) (a b ξ : ℝ) :
    voroninPhiMinus phi1_minus phi2_minus a b ξ = fun i : Fin 2 ↦
      if i = 0 then phi1_minus * Complex.exp (-Complex.I * a * ξ)
      else phi2_minus * Complex.exp (-Complex.I * b * ξ) := rfl
/-- Componentwise evaluation of `voroninPhiMinus`. -/
@[simp, grind =] theorem voroninPhiMinus_apply (phi1_minus phi2_minus : ℂ) (a b ξ : ℝ)
    (i : Fin 2) : voroninPhiMinus phi1_minus phi2_minus a b ξ i = if i = 0
      then phi1_minus * Complex.exp (-Complex.I * a * ξ)
      else phi2_minus * Complex.exp (-Complex.I * b * ξ) := rfl

/-- Forcing vector `ĝ = (k̂₋ ĝ₀ e^{-i a ξ}, k̂₊ ĝ₀ e^{-i b ξ})ᵀ` in Voronin's formulation. -/
noncomputable def voroninVecG (k_minus k_plus g0 : ℂ) (a b ξ : ℝ) : Fin 2 → ℂ :=
  fun i : Fin 2 ↦ if i = 0 then k_minus * g0 * Complex.exp (-Complex.I * a * ξ)
    else k_plus * g0 * Complex.exp (-Complex.I * b * ξ)
/-- Definitional unfolding lemma for `voroninVecG`. -/
theorem voroninVecG_def (k_minus k_plus g0 : ℂ) (a b ξ : ℝ) :
    voroninVecG k_minus k_plus g0 a b ξ = fun i : Fin 2 ↦
      if i = 0 then k_minus * g0 * Complex.exp (-Complex.I * a * ξ)
      else k_plus * g0 * Complex.exp (-Complex.I * b * ξ) := rfl
/-- Componentwise evaluation of `voroninVecG`. -/
@[simp, grind =] theorem voroninVecG_apply (k_minus k_plus g0 : ℂ) (a b ξ : ℝ) (i : Fin 2) :
    voroninVecG k_minus k_plus g0 a b ξ i = if i = 0
      then k_minus * g0 * Complex.exp (-Complex.I * a * ξ)
      else k_plus * g0 * Complex.exp (-Complex.I * b * ξ) := rfl

/-- Normalization shift vector `(((1 - λ)/2) f̂₀ e^{-i a ξ}, ((1 - λ)/2) f̂₀ e^{-i b ξ})ᵀ`
when `λ ≠ 1`. -/
noncomputable def voroninVecLambdaShift (l f0 : ℂ) (a b ξ : ℝ) : Fin 2 → ℂ :=
  fun i : Fin 2 ↦ if i = 0 then ((1 - l) / 2) * f0 * Complex.exp (-Complex.I * a * ξ)
    else ((1 - l) / 2) * f0 * Complex.exp (-Complex.I * b * ξ)
/-- Definitional unfolding lemma for `voroninVecLambdaShift`. -/
theorem voroninVecLambdaShift_def (l f0 : ℂ) (a b ξ : ℝ) :
    voroninVecLambdaShift l f0 a b ξ = fun i : Fin 2 ↦
      if i = 0 then ((1 - l) / 2) * f0 * Complex.exp (-Complex.I * a * ξ)
      else ((1 - l) / 2) * f0 * Complex.exp (-Complex.I * b * ξ) := rfl
/-- Componentwise evaluation of `voroninVecLambdaShift`. -/
@[simp, grind =] theorem voroninVecLambdaShift_apply (l f0 : ℂ) (a b ξ : ℝ) (i : Fin 2) :
    voroninVecLambdaShift l f0 a b ξ i = if i = 0
      then ((1 - l) / 2) * f0 * Complex.exp (-Complex.I * a * ξ)
      else ((1 - l) / 2) * f0 * Complex.exp (-Complex.I * b * ξ) := rfl

/-- Matrix `M̂_{r-}⁻¹ = [[1 - k̂₋, 0], [-k̂₊ e^{i(a-b)ξ}, 1]]` in Voronin's coupled system. -/
noncomputable def voroninMrMinusInv (k_minus k_plus : ℂ) (a b ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 - k_minus else 0)
    else (if j = 0 then -k_plus * Complex.exp (Complex.I * (a - b) * ξ) else 1)
/-- Definitional unfolding lemma for `voroninMrMinusInv`. -/
theorem voroninMrMinusInv_def (k_minus k_plus : ℂ) (a b ξ : ℝ) :
    voroninMrMinusInv k_minus k_plus a b ξ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 - k_minus else 0)
      else (if j = 0 then -k_plus * Complex.exp (Complex.I * (a - b) * ξ) else 1) := rfl
/-- Entrywise evaluation of `voroninMrMinusInv`. -/
@[simp, grind =] theorem voroninMrMinusInv_apply (k_minus k_plus : ℂ) (a b ξ : ℝ) (i j : Fin 2) :
    voroninMrMinusInv k_minus k_plus a b ξ i j = if i = 0 then (if j = 0 then 1 - k_minus else 0)
      else (if j = 0 then -k_plus * Complex.exp (Complex.I * (a - b) * ξ) else 1) := rfl

/-- Matrix `M̂_{r-} = (1 - k̂₋)⁻¹ [[1, 0], [k̂₊ e^{i(a-b)ξ}, 1 - k̂₋]]` in Voronin's system. -/
noncomputable def voroninMrMinus (k_minus k_plus : ℂ) (a b ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 - k_minus)⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then k_plus * Complex.exp (Complex.I * (a - b) * ξ) else 1 - k_minus)
/-- Definitional unfolding lemma for `voroninMrMinus`. -/
theorem voroninMrMinus_def (k_minus k_plus : ℂ) (a b ξ : ℝ) :
    voroninMrMinus k_minus k_plus a b ξ = (1 - k_minus)⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then k_plus * Complex.exp (Complex.I * (a - b) * ξ) else 1 - k_minus) := rfl
/-- Entrywise evaluation of `voroninMrMinus`. -/
@[simp, grind =] theorem voroninMrMinus_apply (k_minus k_plus : ℂ) (a b ξ : ℝ) (i j : Fin 2) :
    voroninMrMinus k_minus k_plus a b ξ i j = (1 - k_minus)⁻¹ * (if i = 0 then (if j = 0 then 1
      else 0) else (if j = 0 then k_plus * Complex.exp (Complex.I * (a - b) * ξ)
        else 1 - k_minus)) := rfl

/-- Matrix `M̂_{r+} = [[1, -k̂₋ e^{i(b-a)ξ}], [0, 1 - k̂₊]]` in Voronin's coupled system. -/
noncomputable def voroninMrPlus (k_minus k_plus : ℂ) (a b ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1
    else -k_minus * Complex.exp (Complex.I * (b - a) * ξ)) else (if j = 0 then 0 else 1 - k_plus)
/-- Definitional unfolding lemma for `voroninMrPlus`. -/
theorem voroninMrPlus_def (k_minus k_plus : ℂ) (a b ξ : ℝ) :
    voroninMrPlus k_minus k_plus a b ξ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else -k_minus * Complex.exp (Complex.I * (b - a) * ξ))
      else (if j = 0 then 0 else 1 - k_plus) := rfl
/-- Entrywise evaluation of `voroninMrPlus`. -/
@[simp, grind =] theorem voroninMrPlus_apply (k_minus k_plus : ℂ) (a b ξ : ℝ) (i j : Fin 2) :
    voroninMrPlus k_minus k_plus a b ξ i j = if i = 0 then (if j = 0 then 1
      else -k_minus * Complex.exp (Complex.I * (b - a) * ξ))
      else (if j = 0 then 0 else 1 - k_plus) := rfl

/-- Voronin's kernel matrix
`M̂ = (1 - k̂₋)⁻¹ [[1, -k̂₋ e^{i(b-a)ξ}], [k̂₊ e^{i(a-b)ξ}, 1 - (k̂₋ + k̂₊)]]`. -/
noncomputable def voroninM (k_minus k_plus : ℂ) (a b ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 - k_minus)⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1
    else -k_minus * Complex.exp (Complex.I * (b - a) * ξ))
    else (if j = 0 then k_plus * Complex.exp (Complex.I * (a - b) * ξ)
      else 1 - (k_minus + k_plus))
/-- Definitional unfolding lemma for `voroninM`. -/
theorem voroninM_def (k_minus k_plus : ℂ) (a b ξ : ℝ) :
    voroninM k_minus k_plus a b ξ = (1 - k_minus)⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else -k_minus * Complex.exp (Complex.I * (b - a) * ξ))
      else (if j = 0 then k_plus * Complex.exp (Complex.I * (a - b) * ξ)
        else 1 - (k_minus + k_plus)) := rfl
/-- Entrywise evaluation of `voroninM`. -/
@[simp, grind =] theorem voroninM_apply (k_minus k_plus : ℂ) (a b ξ : ℝ) (i j : Fin 2) :
    voroninM k_minus k_plus a b ξ i j = (1 - k_minus)⁻¹ * (if i = 0 then (if j = 0 then 1
      else -k_minus * Complex.exp (Complex.I * (b - a) * ξ))
      else (if j = 0 then k_plus * Complex.exp (Complex.I * (a - b) * ξ)
        else 1 - (k_minus + k_plus))) := rfl

/-- Exact right inverse `M̂_{r-} M̂_{r-}⁻¹ = I` for `1 - k̂₋ ≠ 0`. -/
theorem voroninMrMinus_mul_inv {k_minus : ℂ} (hk : 1 - k_minus ≠ 0) (k_plus : ℂ) (a b ξ : ℝ) :
    voroninMrMinus k_minus k_plus a b ξ * voroninMrMinusInv k_minus k_plus a b ξ = 1 := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hk]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hk]

/-- Exact left inverse `M̂_{r-}⁻¹ M̂_{r-} = I` for `1 - k̂₋ ≠ 0`. -/
theorem voroninMrMinusInv_mul {k_minus : ℂ} (hk : 1 - k_minus ≠ 0) (k_plus : ℂ) (a b ξ : ℝ) :
    voroninMrMinusInv k_minus k_plus a b ξ * voroninMrMinus k_minus k_plus a b ξ = 1 := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hk]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hk]

/-- Matrix product factorization `M̂_{r-} M̂_{r+} = M̂`. -/
theorem voroninMrMinus_mul_voroninMrPlus_eq (k_minus k_plus : ℂ) (a b ξ : ℝ) :
    voroninMrMinus k_minus k_plus a b ξ * voroninMrPlus k_minus k_plus a b ξ =
      voroninM k_minus k_plus a b ξ := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -(1 - k_minus)⁻¹ * k_plus * k_minus * exp_I_sub_mul_symm a b ξ

/-- General coupled Voronin matrix identity for arbitrary `λ`. -/
theorem voronin_matrix_eq_general
    (l k_minus k_plus f0 g0 phi1_plus phi1_minus phi2_plus phi2_minus : ℂ) (a b ξ : ℝ)
    (hf0 : f0 - phi1_plus - phi2_minus = g0)
    (hphi1 : phi1_plus + phi1_minus = (k_minus + (1 - l) / 2) * f0)
    (hphi2 : phi2_plus + phi2_minus = (k_plus + (1 - l) / 2) * f0) :
    (voroninMrMinusInv k_minus k_plus a b ξ).mulVec (voroninPhiPlus phi1_plus phi2_plus a b ξ) +
      (voroninMrPlus k_minus k_plus a b ξ).mulVec (voroninPhiMinus phi1_minus phi2_minus a b ξ) =
      voroninVecG k_minus k_plus g0 a b ξ + voroninVecLambdaShift l f0 a b ξ := by
  ext i; fin_cases i
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Fin.isValue, voroninMrMinusInv_apply, voroninMrPlus_apply, voroninPhiPlus_apply,
      voroninPhiMinus_apply, voroninVecG_apply, voroninVecLambdaShift_apply, ↓reduceIte,
      one_ne_zero]
    have h2 := exp_I_sub_mul_neg b a ξ
    linear_combination Complex.exp (-Complex.I * a * ξ) * (hphi1 + k_minus * hf0) -
      k_minus * phi2_minus * h2
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
      Fin.isValue, voroninMrMinusInv_apply, voroninMrPlus_apply, voroninPhiPlus_apply,
      voroninPhiMinus_apply, voroninVecG_apply, voroninVecLambdaShift_apply, ↓reduceIte,
      one_ne_zero]
    have h1 := exp_I_sub_mul_neg a b ξ
    linear_combination Complex.exp (-Complex.I * b * ξ) * (hphi2 + k_plus * hf0) -
      k_plus * phi1_plus * h1

/-- Voronin's coupled `2 × 2` matrix equation `M̂_{r-}⁻¹ φ̂₊ + M̂_{r+} φ̂₋ = ĝ` for `λ = 1`. -/
theorem voronin_matrix_eq
    (k_minus k_plus f0 g0 phi1_plus phi1_minus phi2_plus phi2_minus : ℂ) (a b ξ : ℝ)
    (hf0 : f0 - phi1_plus - phi2_minus = g0)
    (hphi1 : phi1_plus + phi1_minus = (k_minus + (1 - 1) / 2) * f0)
    (hphi2 : phi2_plus + phi2_minus = (k_plus + (1 - 1) / 2) * f0) :
    (voroninMrMinusInv k_minus k_plus a b ξ).mulVec (voroninPhiPlus phi1_plus phi2_plus a b ξ) +
      (voroninMrPlus k_minus k_plus a b ξ).mulVec (voroninPhiMinus phi1_minus phi2_minus a b ξ) =
      voroninVecG k_minus k_plus g0 a b ξ := by
  have hgen := voronin_matrix_eq_general 1 k_minus k_plus f0 g0
    phi1_plus phi1_minus phi2_plus phi2_minus a b ξ hf0 hphi1 hphi2
  have hzero : voroninVecLambdaShift 1 f0 a b ξ = 0 := by ext i; fin_cases i <;> simp
  rw [hzero, add_zero] at hgen
  exact hgen

/-- Reduced Voronin matrix equation `φ̂₊ + M̂ φ̂₋ = M̂_{r-} ĝ` for `λ = 1` and `1 - k̂₋ ≠ 0`. -/
theorem voronin_reduced_matrix_eq
    {k_minus : ℂ} (hk : 1 - k_minus ≠ 0)
    (k_plus f0 g0 phi1_plus phi1_minus phi2_plus phi2_minus : ℂ) (a b ξ : ℝ)
    (hf0 : f0 - phi1_plus - phi2_minus = g0)
    (hphi1 : phi1_plus + phi1_minus = (k_minus + (1 - 1) / 2) * f0)
    (hphi2 : phi2_plus + phi2_minus = (k_plus + (1 - 1) / 2) * f0) :
    voroninPhiPlus phi1_plus phi2_plus a b ξ +
      (voroninM k_minus k_plus a b ξ).mulVec (voroninPhiMinus phi1_minus phi2_minus a b ξ) =
      (voroninMrMinus k_minus k_plus a b ξ).mulVec (voroninVecG k_minus k_plus g0 a b ξ) := by
  have heq := voronin_matrix_eq k_minus k_plus f0 g0
    phi1_plus phi1_minus phi2_plus phi2_minus a b ξ hf0 hphi1 hphi2
  have hmul := congrArg (voroninMrMinus k_minus k_plus a b ξ).mulVec heq
  simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, voroninMrMinus_mul_inv hk,
    Matrix.one_mulVec, voroninMrMinus_mul_voroninMrPlus_eq] using hmul

/-! ### Section 4.6: Iterative Solution Based on Voronin's Approach -/

/-- Auxiliary function `ĉ₁ = (k̂₋ / (1 - k̂₋)) (ĝ₀ + φ̂₂₋)` in half-step 1 of Voronin's
iteration. -/
noncomputable def voroninStep1C (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (k_minus ξ / (1 - k_minus ξ)) * (g0 ξ + phi2_minus ξ)
/-- Definitional unfolding lemma for `voroninStep1C`. -/
theorem voroninStep1C_def (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep1C k_minus g0 phi2_minus ξ = (k_minus ξ / (1 - k_minus ξ)) * (g0 ξ + phi2_minus ξ) :=
  rfl
/-- Pointwise evaluation of `voroninStep1C`. -/
@[simp, grind =] theorem voroninStep1C_apply (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep1C k_minus g0 phi2_minus ξ = (k_minus ξ / (1 - k_minus ξ)) * (g0 ξ + phi2_minus ξ) :=
  rfl

/-- Positive component `φ̂₁₊ = P_{a,+}(ĉ₁)` produced by half-step 1. -/
noncomputable def voroninStep1Phi1Plus
    (P_a_pos : (ℝ → ℂ) → (ℝ → ℂ)) (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  P_a_pos (voroninStep1C k_minus g0 phi2_minus) ξ
/-- Definitional unfolding lemma for `voroninStep1Phi1Plus`. -/
theorem voroninStep1Phi1Plus_def (P_a_pos : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) : voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus ξ =
    P_a_pos (voroninStep1C k_minus g0 phi2_minus) ξ := rfl
/-- Pointwise evaluation of `voroninStep1Phi1Plus`. -/
@[simp, grind =] theorem voroninStep1Phi1Plus_apply (P_a_pos : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) : voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus ξ =
    P_a_pos (voroninStep1C k_minus g0 phi2_minus) ξ := rfl

/-- Negative component `φ̂₁₋ = (1 - k̂₋) P_{a,-}(ĉ₁)` produced by half-step 1. -/
noncomputable def voroninStep1Phi1Minus
    (P_a_neg : (ℝ → ℂ) → (ℝ → ℂ)) (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (1 - k_minus ξ) * P_a_neg (voroninStep1C k_minus g0 phi2_minus) ξ
/-- Definitional unfolding lemma for `voroninStep1Phi1Minus`. -/
theorem voroninStep1Phi1Minus_def (P_a_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep1Phi1Minus P_a_neg k_minus g0 phi2_minus ξ =
      (1 - k_minus ξ) * P_a_neg (voroninStep1C k_minus g0 phi2_minus) ξ := rfl
/-- Pointwise evaluation of `voroninStep1Phi1Minus`. -/
@[simp, grind =] theorem voroninStep1Phi1Minus_apply (P_a_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep1Phi1Minus P_a_neg k_minus g0 phi2_minus ξ =
      (1 - k_minus ξ) * P_a_neg (voroninStep1C k_minus g0 phi2_minus) ξ := rfl

/-- Reconstructed `f̂₀` from half-step 1: `(k̂₋ + (1 - λ)/2)⁻¹ (φ̂₁₊ + φ̂₁₋)`. -/
noncomputable def voroninStep1F0
    (P_a_pos P_a_neg : (ℝ → ℂ) → (ℝ → ℂ)) (l : ℂ) (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (1 / (k_minus ξ + (1 - l) / 2)) * (voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus ξ +
    voroninStep1Phi1Minus P_a_neg k_minus g0 phi2_minus ξ)
/-- Definitional unfolding lemma for `voroninStep1F0`. -/
theorem voroninStep1F0_def (P_a_pos P_a_neg : (ℝ → ℂ) → (ℝ → ℂ)) (l : ℂ)
    (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep1F0 P_a_pos P_a_neg l k_minus g0 phi2_minus ξ =
      (1 / (k_minus ξ + (1 - l) / 2)) * (voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus ξ +
        voroninStep1Phi1Minus P_a_neg k_minus g0 phi2_minus ξ) := rfl
/-- Pointwise evaluation of `voroninStep1F0`. -/
@[simp, grind =] theorem voroninStep1F0_apply (P_a_pos P_a_neg : (ℝ → ℂ) → (ℝ → ℂ)) (l : ℂ)
    (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep1F0 P_a_pos P_a_neg l k_minus g0 phi2_minus ξ =
      (1 / (k_minus ξ + (1 - l) / 2)) * (voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus ξ +
        voroninStep1Phi1Minus P_a_neg k_minus g0 phi2_minus ξ) := rfl

/-- Auxiliary function `ĉ₂ = (k̂₊ / (1 - k̂₊)) (ĝ₀ + φ̂₁₊)` in half-step 2 of Voronin's
iteration. -/
noncomputable def voroninStep2C (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (k_plus ξ / (1 - k_plus ξ)) * (g0 ξ + phi1_plus ξ)
/-- Definitional unfolding lemma for `voroninStep2C`. -/
theorem voroninStep2C_def (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep2C k_plus g0 phi1_plus ξ = (k_plus ξ / (1 - k_plus ξ)) * (g0 ξ + phi1_plus ξ) := rfl
/-- Pointwise evaluation of `voroninStep2C`. -/
@[simp, grind =] theorem voroninStep2C_apply (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep2C k_plus g0 phi1_plus ξ = (k_plus ξ / (1 - k_plus ξ)) * (g0 ξ + phi1_plus ξ) := rfl

/-- Negative component `φ̂₂₋ = P_{b,-}(ĉ₂)` produced by half-step 2. -/
noncomputable def voroninStep2Phi2Minus
    (P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)) (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  P_b_neg (voroninStep2C k_plus g0 phi1_plus) ξ
/-- Definitional unfolding lemma for `voroninStep2Phi2Minus`. -/
theorem voroninStep2Phi2Minus_def (P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) : voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus ξ =
    P_b_neg (voroninStep2C k_plus g0 phi1_plus) ξ := rfl
/-- Pointwise evaluation of `voroninStep2Phi2Minus`. -/
@[simp, grind =] theorem voroninStep2Phi2Minus_apply (P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) : voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus ξ =
    P_b_neg (voroninStep2C k_plus g0 phi1_plus) ξ := rfl

/-- Positive component `φ̂₂₊ = (1 - k̂₊) P_{b,+}(ĉ₂)` produced by half-step 2. -/
noncomputable def voroninStep2Phi2Plus
    (P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (1 - k_plus ξ) * P_b_pos (voroninStep2C k_plus g0 phi1_plus) ξ
/-- Definitional unfolding lemma for `voroninStep2Phi2Plus`. -/
theorem voroninStep2Phi2Plus_def (P_b_pos : (ℝ → ℂ) → (ℝ → ℂ))
    (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep2Phi2Plus P_b_pos k_plus g0 phi1_plus ξ =
      (1 - k_plus ξ) * P_b_pos (voroninStep2C k_plus g0 phi1_plus) ξ := rfl
/-- Pointwise evaluation of `voroninStep2Phi2Plus`. -/
@[simp, grind =] theorem voroninStep2Phi2Plus_apply (P_b_pos : (ℝ → ℂ) → (ℝ → ℂ))
    (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep2Phi2Plus P_b_pos k_plus g0 phi1_plus ξ =
      (1 - k_plus ξ) * P_b_pos (voroninStep2C k_plus g0 phi1_plus) ξ := rfl

/-- Reconstructed `f̂₀` from half-step 2: `(k̂₊ + (1 - λ)/2)⁻¹ (φ̂₂₋ + φ̂₂₊)`. -/
noncomputable def voroninStep2F0
    (P_b_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)) (l : ℂ) (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (1 / (k_plus ξ + (1 - l) / 2)) * (voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus ξ +
    voroninStep2Phi2Plus P_b_pos k_plus g0 phi1_plus ξ)
/-- Definitional unfolding lemma for `voroninStep2F0`. -/
theorem voroninStep2F0_def (P_b_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)) (l : ℂ)
    (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep2F0 P_b_pos P_b_neg l k_plus g0 phi1_plus ξ =
      (1 / (k_plus ξ + (1 - l) / 2)) * (voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus ξ +
        voroninStep2Phi2Plus P_b_pos k_plus g0 phi1_plus ξ) := rfl
/-- Pointwise evaluation of `voroninStep2F0`. -/
@[simp, grind =] theorem voroninStep2F0_apply (P_b_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)) (l : ℂ)
    (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) :
    voroninStep2F0 P_b_pos P_b_neg l k_plus g0 phi1_plus ξ =
      (1 / (k_plus ξ + (1 - l) / 2)) * (voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus ξ +
        voroninStep2Phi2Plus P_b_pos k_plus g0 phi1_plus ξ) := rfl

/-- Full Voronin iteration step updating `φ̂₂₋ ↦ φ̂₂₋'`. -/
noncomputable def voroninIterStep
    (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)) (k_minus k_plus g0 phi2_minus : ℝ → ℂ) : ℝ → ℂ :=
  voroninStep2Phi2Minus P_b_neg k_plus g0 (voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus)
/-- Definitional unfolding lemma for `voroninIterStep`. -/
theorem voroninIterStep_def (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus k_plus g0 phi2_minus : ℝ → ℂ) :
    voroninIterStep P_a_pos P_b_neg k_minus k_plus g0 phi2_minus =
      voroninStep2Phi2Minus P_b_neg k_plus g0
        (voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus) := rfl
/-- Pointwise evaluation of `voroninIterStep`. -/
@[simp, grind =] theorem voroninIterStep_apply (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus k_plus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ) :
    voroninIterStep P_a_pos P_b_neg k_minus k_plus g0 phi2_minus ξ =
      voroninStep2Phi2Minus P_b_neg k_plus g0
        (voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus) ξ := rfl

/-- Voronin iterate sequence `φ̂₂₋^{(n)}` starting from an arbitrary initial guess
`phi2_init`. -/
noncomputable def voroninIterSeqFrom
    (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)) (k_minus k_plus g0 phi2_init : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => phi2_init
  | n + 1 => voroninIterStep P_a_pos P_b_neg k_minus k_plus g0
      (voroninIterSeqFrom P_a_pos P_b_neg k_minus k_plus g0 phi2_init n)
/-- Base case `voroninIterSeqFrom ... 0 = phi2_init`. -/
@[simp, grind =] theorem voroninIterSeqFrom_zero (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus k_plus g0 phi2_init : ℝ → ℂ) :
    voroninIterSeqFrom P_a_pos P_b_neg k_minus k_plus g0 phi2_init 0 = phi2_init := rfl
/-- Recurrence step for `voroninIterSeqFrom`. -/
@[simp, grind =] theorem voroninIterSeqFrom_succ (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus k_plus g0 phi2_init : ℝ → ℂ) (n : ℕ) :
    voroninIterSeqFrom P_a_pos P_b_neg k_minus k_plus g0 phi2_init (n + 1) =
      voroninIterStep P_a_pos P_b_neg k_minus k_plus g0
        (voroninIterSeqFrom P_a_pos P_b_neg k_minus k_plus g0 phi2_init n) := rfl

/-- Voronin iterate sequence `φ̂₂₋^{(n)}` initialized at `φ̂₂₋^{(0)} = 0`. -/
noncomputable def voroninIterSeq
    (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)) (k_minus k_plus g0 : ℝ → ℂ) : ℕ → ℝ → ℂ :=
  voroninIterSeqFrom P_a_pos P_b_neg k_minus k_plus g0 0
/-- Base case `voroninIterSeq ... 0 = 0`. -/
@[simp, grind =] theorem voroninIterSeq_zero (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus k_plus g0 : ℝ → ℂ) : voroninIterSeq P_a_pos P_b_neg k_minus k_plus g0 0 = 0 := rfl
/-- Recurrence step for `voroninIterSeq`. -/
@[simp, grind =] theorem voroninIterSeq_succ (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus k_plus g0 : ℝ → ℂ) (n : ℕ) :
    voroninIterSeq P_a_pos P_b_neg k_minus k_plus g0 (n + 1) =
      voroninIterStep P_a_pos P_b_neg k_minus k_plus g0
        (voroninIterSeq P_a_pos P_b_neg k_minus k_plus g0 n) := rfl

/-- Dual Voronin iteration step updating `φ̂₁₊ ↦ φ̂₁₊'`. -/
noncomputable def voroninIterStepAlt
    (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)) (k_minus k_plus g0 phi1_plus : ℝ → ℂ) : ℝ → ℂ :=
  voroninStep1Phi1Plus P_a_pos k_minus g0 (voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus)
/-- Definitional unfolding lemma for `voroninIterStepAlt`. -/
theorem voroninIterStepAlt_def (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus k_plus g0 phi1_plus : ℝ → ℂ) :
    voroninIterStepAlt P_a_pos P_b_neg k_minus k_plus g0 phi1_plus =
      voroninStep1Phi1Plus P_a_pos k_minus g0
        (voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus) := rfl
/-- Pointwise evaluation of `voroninIterStepAlt`. -/
@[simp, grind =] theorem voroninIterStepAlt_apply (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ) :
    voroninIterStepAlt P_a_pos P_b_neg k_minus k_plus g0 phi1_plus ξ =
      voroninStep1Phi1Plus P_a_pos k_minus g0
        (voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus) ξ := rfl

/-- Dual Voronin iterate sequence `φ̂₁₊^{(n)}` initialized at `φ̂₁₊^{(0)} = 0`. -/
noncomputable def voroninIterSeqAlt
    (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)) (k_minus k_plus g0 : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => 0
  | n + 1 => voroninIterStepAlt P_a_pos P_b_neg k_minus k_plus g0
      (voroninIterSeqAlt P_a_pos P_b_neg k_minus k_plus g0 n)
/-- Base case `voroninIterSeqAlt ... 0 = 0`. -/
@[simp, grind =] theorem voroninIterSeqAlt_zero (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus k_plus g0 : ℝ → ℂ) : voroninIterSeqAlt P_a_pos P_b_neg k_minus k_plus g0 0 = 0 := rfl
/-- Recurrence step for `voroninIterSeqAlt`. -/
@[simp, grind =] theorem voroninIterSeqAlt_succ (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus k_plus g0 : ℝ → ℂ) (n : ℕ) :
    voroninIterSeqAlt P_a_pos P_b_neg k_minus k_plus g0 (n + 1) =
      voroninIterStepAlt P_a_pos P_b_neg k_minus k_plus g0
        (voroninIterSeqAlt P_a_pos P_b_neg k_minus k_plus g0 n) := rfl

/-- Interleaving equivalence between starting Voronin's iteration from `φ̂₁₊^{(0)} = 0` and
starting `voroninIterSeqFrom` after the initial half-step `φ̂₂₋^{(1)} = P_{b,-}(ĉ₂(0))`. -/
theorem voroninIterSeq_alt_relation
    (P_a_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)) (k_minus k_plus g0 : ℝ → ℂ) (n : ℕ) :
    voroninStep1Phi1Plus P_a_pos k_minus g0
        (voroninIterSeqFrom P_a_pos P_b_neg k_minus k_plus g0
          (voroninStep2Phi2Minus P_b_neg k_plus g0 0) n) =
      voroninIterSeqAlt P_a_pos P_b_neg k_minus k_plus g0 (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [voroninIterSeqFrom_succ, voroninIterStep_def, voroninIterSeqAlt_succ,
      voroninIterStepAlt_def, ih]

/-- Half-step 1 of Voronin's iteration satisfies the first coupled scalar equation and (for
`λ = 1`) reconstructs `f̂₀` satisfying `f̂₀ - φ̂₁₊ - φ̂₂₋ = ĝ₀`. -/
theorem voroninStep1_eq
    (P_a_pos P_a_neg : (ℝ → ℂ) → (ℝ → ℂ)) (k_minus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ)
    (hPa : ∀ u : ℝ → ℂ, P_a_pos u ξ + P_a_neg u ξ = u ξ)
    (h1k : 1 - k_minus ξ ≠ 0) (hk : k_minus ξ ≠ 0) :
    voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus ξ +
        (1 / (1 - k_minus ξ)) * voroninStep1Phi1Minus P_a_neg k_minus g0 phi2_minus ξ -
        (k_minus ξ / (1 - k_minus ξ)) * phi2_minus ξ =
      (k_minus ξ / (1 - k_minus ξ)) * g0 ξ ∧
      voroninStep1F0 P_a_pos P_a_neg 1 k_minus g0 phi2_minus ξ -
        voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus ξ - phi2_minus ξ = g0 ξ := by
  set p1 := voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus ξ
  set m1 := voroninStep1Phi1Minus P_a_neg k_minus g0 phi2_minus ξ
  have hsum : p1 + (1 / (1 - k_minus ξ)) * m1 =
      (k_minus ξ / (1 - k_minus ξ)) * (g0 ξ + phi2_minus ξ) := by
    have hc : (1 / (1 - k_minus ξ)) *
        ((1 - k_minus ξ) * P_a_neg (voroninStep1C k_minus g0 phi2_minus) ξ) =
        P_a_neg (voroninStep1C k_minus g0 phi2_minus) ξ := by field_simp [h1k]
    change voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus ξ +
      (1 / (1 - k_minus ξ)) * voroninStep1Phi1Minus P_a_neg k_minus g0 phi2_minus ξ = _
    rw [voroninStep1Phi1Plus_apply, voroninStep1Phi1Minus_apply, hc, hPa, voroninStep1C_apply]
  refine ⟨by linear_combination hsum, ?_⟩
  have hmul : (1 - k_minus ξ) * p1 + m1 = k_minus ξ * (g0 ξ + phi2_minus ξ) := by
    have h := congrArg (fun z ↦ (1 - k_minus ξ) * z) hsum
    have h1 : (1 - k_minus ξ) * (p1 + (1 / (1 - k_minus ξ)) * m1) =
        (1 - k_minus ξ) * p1 + m1 := by field_simp [h1k]
    have h2 : (1 - k_minus ξ) * ((k_minus ξ / (1 - k_minus ξ)) * (g0 ξ + phi2_minus ξ)) =
        k_minus ξ * (g0 ξ + phi2_minus ξ) := by field_simp [h1k]
    rw [h1, h2] at h; exact h
  have hpm : p1 + m1 = k_minus ξ * (g0 ξ + p1 + phi2_minus ξ) := by linear_combination hmul
  have hf0 : voroninStep1F0 P_a_pos P_a_neg 1 k_minus g0 phi2_minus ξ =
      g0 ξ + p1 + phi2_minus ξ := by
    change (1 / (k_minus ξ + (1 - 1) / 2)) * (p1 + m1) = _
    simp only [sub_self, zero_div, add_zero, one_div]; rw [hpm, inv_mul_cancel_left₀ hk]
  linear_combination hf0

/-- Half-step 2 of Voronin's iteration satisfies the second coupled scalar equation and (for
`λ = 1`) reconstructs `f̂₀` satisfying `f̂₀ - φ̂₁₊ - φ̂₂₋ = ĝ₀`. -/
theorem voroninStep2_eq
    (P_b_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)) (k_plus g0 phi1_plus : ℝ → ℂ) (ξ : ℝ)
    (hPb : ∀ u : ℝ → ℂ, P_b_pos u ξ + P_b_neg u ξ = u ξ)
    (h1k : 1 - k_plus ξ ≠ 0) (hk : k_plus ξ ≠ 0) :
    voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus ξ +
        (1 / (1 - k_plus ξ)) * voroninStep2Phi2Plus P_b_pos k_plus g0 phi1_plus ξ -
        (k_plus ξ / (1 - k_plus ξ)) * phi1_plus ξ =
      (k_plus ξ / (1 - k_plus ξ)) * g0 ξ ∧
      voroninStep2F0 P_b_pos P_b_neg 1 k_plus g0 phi1_plus ξ -
        phi1_plus ξ - voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus ξ = g0 ξ := by
  set m2 := voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus ξ
  set p2 := voroninStep2Phi2Plus P_b_pos k_plus g0 phi1_plus ξ
  have hsum : m2 + (1 / (1 - k_plus ξ)) * p2 =
      (k_plus ξ / (1 - k_plus ξ)) * (g0 ξ + phi1_plus ξ) := by
    have hc : (1 / (1 - k_plus ξ)) *
        ((1 - k_plus ξ) * P_b_pos (voroninStep2C k_plus g0 phi1_plus) ξ) =
        P_b_pos (voroninStep2C k_plus g0 phi1_plus) ξ := by field_simp [h1k]
    change voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus ξ +
      (1 / (1 - k_plus ξ)) * voroninStep2Phi2Plus P_b_pos k_plus g0 phi1_plus ξ = _
    rw [voroninStep2Phi2Minus_apply, voroninStep2Phi2Plus_apply, hc, add_comm, hPb,
      voroninStep2C_apply]
  refine ⟨by linear_combination hsum, ?_⟩
  have hmul : (1 - k_plus ξ) * m2 + p2 = k_plus ξ * (g0 ξ + phi1_plus ξ) := by
    have h := congrArg (fun z ↦ (1 - k_plus ξ) * z) hsum
    have h1 : (1 - k_plus ξ) * (m2 + (1 / (1 - k_plus ξ)) * p2) =
        (1 - k_plus ξ) * m2 + p2 := by field_simp [h1k]
    have h2 : (1 - k_plus ξ) * ((k_plus ξ / (1 - k_plus ξ)) * (g0 ξ + phi1_plus ξ)) =
        k_plus ξ * (g0 ξ + phi1_plus ξ) := by field_simp [h1k]
    rw [h1, h2] at h; exact h
  have hmp : m2 + p2 = k_plus ξ * (g0 ξ + phi1_plus ξ + m2) := by linear_combination hmul
  have hf0 : voroninStep2F0 P_b_pos P_b_neg 1 k_plus g0 phi1_plus ξ =
      g0 ξ + phi1_plus ξ + m2 := by
    change (1 / (k_plus ξ + (1 - 1) / 2)) * (m2 + p2) = _
    simp only [sub_self, zero_div, add_zero, one_div]; rw [hmp, inv_mul_cancel_left₀ hk]
  linear_combination hf0

/-- At any fixed point of `voroninIterStep` (for `λ = 1`), the two reconstructed `f̂₀`
expressions agree and solve the Fourier-space Fredholm equation
`(1 - (k̂₋ + k̂₊)) f̂₀ + φ̂₁₋ + φ̂₂₊ = ĝ₀`. -/
theorem voroninIter_fixedPoint_solves
    (P_a_pos P_a_neg P_b_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (k_minus k_plus g0 phi2_minus : ℝ → ℂ) (ξ : ℝ)
    (hfix : voroninIterStep P_a_pos P_b_neg k_minus k_plus g0 phi2_minus = phi2_minus)
    (hPa : ∀ u : ℝ → ℂ, P_a_pos u ξ + P_a_neg u ξ = u ξ)
    (hPb : ∀ u : ℝ → ℂ, P_b_pos u ξ + P_b_neg u ξ = u ξ)
    (h1km : 1 - k_minus ξ ≠ 0) (h1kp : 1 - k_plus ξ ≠ 0)
    (hkm : k_minus ξ ≠ 0) (hkp : k_plus ξ ≠ 0) :
    let phi1_plus := voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus
    let phi1_minus := voroninStep1Phi1Minus P_a_neg k_minus g0 phi2_minus
    let phi2_plus := voroninStep2Phi2Plus P_b_pos k_plus g0 phi1_plus
    let f0_1 := voroninStep1F0 P_a_pos P_a_neg 1 k_minus g0 phi2_minus
    let f0_2 := voroninStep2F0 P_b_pos P_b_neg 1 k_plus g0 phi1_plus
    f0_1 ξ = f0_2 ξ ∧ f0_1 ξ - phi1_plus ξ - phi2_minus ξ = g0 ξ ∧
      (1 - (k_minus ξ + k_plus ξ)) * f0_1 ξ + phi1_minus ξ + phi2_plus ξ = g0 ξ := by
  dsimp only
  set phi1_plus := voroninStep1Phi1Plus P_a_pos k_minus g0 phi2_minus
  set phi1_minus := voroninStep1Phi1Minus P_a_neg k_minus g0 phi2_minus
  set phi2_plus := voroninStep2Phi2Plus P_b_pos k_plus g0 phi1_plus
  set f0_1 := voroninStep1F0 P_a_pos P_a_neg 1 k_minus g0 phi2_minus
  set f0_2 := voroninStep2F0 P_b_pos P_b_neg 1 k_plus g0 phi1_plus
  have hs1 := (voroninStep1_eq P_a_pos P_a_neg k_minus g0 phi2_minus ξ hPa h1km hkm).2
  have hs2 := (voroninStep2_eq P_b_pos P_b_neg k_plus g0 phi1_plus ξ hPb h1kp hkp).2
  have hphi2_eq : voroninStep2Phi2Minus P_b_neg k_plus g0 phi1_plus ξ = phi2_minus ξ :=
    congrFun hfix ξ
  rw [hphi2_eq] at hs2
  have hf_eq : f0_1 ξ = f0_2 ξ := by linear_combination hs1 - hs2
  have hphi1_sum : phi1_plus ξ + phi1_minus ξ = (k_minus ξ + (1 - 1) / 2) * f0_1 ξ := by
    have h : f0_1 ξ = (k_minus ξ)⁻¹ * (phi1_plus ξ + phi1_minus ξ) := by
      change voroninStep1F0 P_a_pos P_a_neg 1 k_minus g0 phi2_minus ξ = _
      simp only [voroninStep1F0_apply, sub_self, zero_div, add_zero, one_div]; rfl
    simp only [sub_self, zero_div, add_zero]
    rw [h, mul_inv_cancel_left₀ hkm]
  have hphi2_sum : phi2_plus ξ + phi2_minus ξ = (k_plus ξ + (1 - 1) / 2) * f0_1 ξ := by
    have h : f0_2 ξ = (k_plus ξ)⁻¹ * (phi2_minus ξ + phi2_plus ξ) := by
      change voroninStep2F0 P_b_pos P_b_neg 1 k_plus g0 phi1_plus ξ = _
      simp only [voroninStep2F0_apply, sub_self, zero_div, add_zero, one_div]; rw [hphi2_eq]
    simp only [sub_self, zero_div, add_zero]
    rw [hf_eq, h, mul_inv_cancel_left₀ hkp, add_comm]
  exact ⟨hf_eq, hs1, (voronin_f0_eq_iff 1 (k_minus ξ) (k_plus ξ) (f0_1 ξ) (g0 ξ)
    (phi1_plus ξ) (phi1_minus ξ) (phi2_plus ξ) (phi2_minus ξ) hphi1_sum hphi2_sum).mp hs1⟩

end Papers.arxiv_2106_05326
