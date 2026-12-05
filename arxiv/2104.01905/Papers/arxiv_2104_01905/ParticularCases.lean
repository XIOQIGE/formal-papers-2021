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

public import Papers.arxiv_2104_01905.ExpCl03
public import Papers.arxiv_2104_01905.ExpCl21
public import Papers.arxiv_2104_01905.ExpCl30Cl12

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Particular Cases of 3D Multivector Exponentials

This module formalizes Section 6 of Dargys and Acus (`arXiv:2104.01905`), deriving closed
exponentials for pure bivectors (`Subsection 6.1`, `Eq. (6.1)`), pure vectors (`Subsection 6.2`,
`Eq. (6.2)`), and scalar-plus-pseudoscalar elements (`Subsection 6.3`, `Eq. (6.3)`) in `Cl(0, 3)`,
`Cl(3, 0)`, `Cl(1, 2)`, and `Cl(2, 1)` from Theorems 3.1 (`exp_cl03`), 4.1 (`exp_cl30`,
`exp_cl12`, `exp_cl3012_of_normC_eq_zero`), and 5.1 (`exp_cl21`), covering positive, negative, and
null (`B^2 = 0`, `v^2 = 0`) cases, together with the exponential inverse identities.

## Main declarations

- `Papers.arxiv_2104_01905.bivector_sq_cl03`, `bivector_sq_cl30`, `bivector_sq_cl12`,
  `bivector_sq_cl21`, `vector_sq_cl03`, `vector_sq_cl30`, `vector_sq_cl12`, `vector_sq_cl21`.
- `Papers.arxiv_2104_01905.exp_bivector_cl03`, `exp_bivector_cl03_sinc`, `exp_bivector_cl30`,
  `exp_bivector_cl30_sinc`, `exp_bivector_cl12_pos`, `exp_bivector_cl12_neg`,
  `exp_bivector_cl12_null`, `exp_bivector_cl21_pos`, `exp_bivector_cl21_neg`,
  `exp_bivector_cl21_null`.
- `Papers.arxiv_2104_01905.exp_vector_cl30`, `exp_vector_cl30_sinhc`, `exp_vector_cl03`,
  `exp_vector_cl03_sinc`, `exp_vector_cl12_pos`, `exp_vector_cl12_neg`, `exp_vector_cl12_null`,
  `exp_vector_cl21_pos`, `exp_vector_cl21_neg`, `exp_vector_cl21_null`.
- `Papers.arxiv_2104_01905.exp_scalar_pseudoscalar_cl30`, `exp_scalar_pseudoscalar_cl12`,
  `exp_scalar_pseudoscalar_cl03`, `exp_scalar_pseudoscalar_cl21`.
- `Papers.arxiv_2104_01905.exp_mul_exp_neg_3d`, `exp_neg_mul_exp_3d`,
  `blade_exp_mul_neg_of_sq_neg`, `blade_exp_mul_neg_of_sq_pos`, `blade_exp_mul_neg_of_sq_zero`,
  `scalar_pseudoscalar_exp_mul_neg_of_sq_neg`, `scalar_pseudoscalar_exp_mul_neg_of_sq_pos`.

## Source correspondence

Formalizes Section 6 (`sec:particularCases`, Eqs. `\ref{pureBivector}`, `\ref{pureVector}`,
`\ref{scalarPseudosacalar}`, and the inverse identity) of `expdim3D.tex` (`arXiv:2104.01905`),
using standard Lean axioms.
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

/-! ### 0. Private Coordinate Helpers -/

private lemma algebraMap_eq_mkMV (p q : ℕ) (hpq : p + q = 3) (d : ℝ) :
    algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) d = mkMV p q hpq d 0 0 0 0 0 0 0 := by
  simp [mkMV_def]

private lemma algebraMap_eq_zero_coeff {p q : ℕ} (hpq : p + q = 3) {r : ℝ}
    (hr : algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) r = 0) : r = 0 := by
  have h := congrArg (coeff₀ p q) hr
  rwa [algebraMap_eq_mkMV p q hpq r, ← mkMV_zero p q hpq, coeff₀_mkMV, coeff₀_mkMV] at h

private lemma mkMV_blade_comb (p q : ℕ) (hpq : p + q = 3) (c s a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    c • (1 : CliffordAlgebra (realCliffordForm p q)) +
        s • mkMV p q hpq 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0 =
      mkMV p q hpq c (s * a₁) (s * a₂) (s * a₃) (s * a₁₂) (s * a₁₃) (s * a₂₃) 0 := by
  rw [← Algebra.algebraMap_eq_smul_one, algebraMap_eq_mkMV p q hpq c, mkMV_smul, mkMV_add]
  congr 1 <;> ring

private lemma mkMV_scalar_pseudoscalar (p q : ℕ) (hpq : p + q = 3) (a₀ a₁₂₃ : ℝ) :
    a₀ • (1 : CliffordAlgebra (realCliffordForm p q)) + a₁₂₃ • pseudoscalarI p q hpq =
      mkMV p q hpq a₀ 0 0 0 0 0 0 a₁₂₃ := by
  simp [mkMV_def, Algebra.algebraMap_eq_smul_one]

private lemma sum_three_sq_eq_zero {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have h0 : x ^ 2 + y ^ 2 + z ^ 2 = 0 := le_antisymm h (by positivity)
  exact ⟨by nlinarith [sq_nonneg y, sq_nonneg z], by nlinarith [sq_nonneg x, sq_nonneg z],
    by nlinarith [sq_nonneg x, sq_nonneg y]⟩

private lemma bivector_ne_zero_sum_sq_pos (p q : ℕ) (hpq : p + q = 3) {a₁₂ a₁₃ a₂₃ : ℝ}
    (hB : mkMV p q hpq 0 0 0 0 a₁₂ a₁₃ a₂₃ 0 ≠ 0) : 0 < a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 := by
  by_contra hle; push Not at hle
  obtain ⟨rfl, rfl, rfl⟩ := sum_three_sq_eq_zero hle; exact hB (mkMV_zero p q hpq)

private lemma vector_ne_zero_sum_sq_pos (p q : ℕ) (hpq : p + q = 3) {a₁ a₂ a₃ : ℝ}
    (hv : mkMV p q hpq 0 a₁ a₂ a₃ 0 0 0 0 ≠ 0) : 0 < a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 := by
  by_contra hle; push Not at hle
  obtain ⟨rfl, rfl, rfl⟩ := sum_three_sq_eq_zero hle; exact hv (mkMV_zero p q hpq)

private lemma bivector_sq_general (p q : ℕ) (hpq : p + q = 3) (a₁₂ a₁₃ a₂₃ : ℝ) :
    mkMV p q hpq 0 0 0 0 a₁₂ a₁₃ a₂₃ 0 ^ 2 =
      algebraMap ℝ _ (-(sigWeight₀ p q hpq * sigWeight₁ p q hpq * a₁₂ ^ 2 +
        sigWeight₀ p q hpq * sigWeight₂ p q hpq * a₁₃ ^ 2 +
        sigWeight₁ p q hpq * sigWeight₂ p q hpq * a₂₃ ^ 2)) := by
  rw [sq, mkMV_mul, algebraMap_eq_mkMV p q hpq]
  apply ext_mv p q hpq <;> simp only [coeff₀_mkMV, coeff₁_mkMV, coeff₂_mkMV, coeff₃_mkMV,
    coeff₁₂_mkMV, coeff₁₃_mkMV, coeff₂₃_mkMV, coeff₁₂₃_mkMV] <;> ring

private lemma vector_sq_general (p q : ℕ) (hpq : p + q = 3) (a₁ a₂ a₃ : ℝ) :
    mkMV p q hpq 0 a₁ a₂ a₃ 0 0 0 0 ^ 2 = algebraMap ℝ _ (sigWeight₀ p q hpq * a₁ ^ 2 +
      sigWeight₁ p q hpq * a₂ ^ 2 + sigWeight₂ p q hpq * a₃ ^ 2) := by
  rw [sq, mkMV_mul, algebraMap_eq_mkMV p q hpq]
  apply ext_mv p q hpq <;> simp only [coeff₀_mkMV, coeff₁_mkMV, coeff₂_mkMV, coeff₃_mkMV,
    coeff₁₂_mkMV, coeff₁₃_mkMV, coeff₂₃_mkMV, coeff₁₂₃_mkMV] <;> ring

private lemma expCl3012_of_aS_neg (p q : ℕ) (hpq : p + q = 3)
    (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ r : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (haS : expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = -r)
    (haI : expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0) (hr : 0 < r)
    (hexp : expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ≠ 0 →
      NormedSpace.exp (mkMV p q hpq 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0) =
        expCl3012Coeffs p q hpq sgn 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0) :
    let mag := Real.sqrt r
    NormedSpace.exp (mkMV p q hpq 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0) =
      Real.cos mag • 1 + (Real.sin mag / mag) • mkMV p q hpq 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0 := by
  dsimp only
  set mag := Real.sqrt r; have hmag : mag ≠ 0 := Real.sqrt_ne_zero'.mpr hr
  have hnorm : expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = r := by
    rw [expCl3012NormC_def, haS, haI, show (-r) ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 by ring,
      Real.sqrt_sq hr.le]
  rw [hexp (by rw [hnorm]; exact hr.ne'), expCl3012Coeffs_def]
  dsimp only
  rw [show expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0 by
      rw [expCl3012APos_def]; dsimp only; rw [haI, haS]; simp [not_lt.mpr (by linarith : -r ≤ 0)],
    show expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = mag by
      rw [expCl3012ANeg_def]; dsimp only; rw [haI, haS]
      simp [not_lt.mpr (by linarith : -r ≤ 0), show -r < 0 by linarith, mag],
    show expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = mag ^ 2 by rw [hnorm, Real.sq_sqrt hr.le],
    mkMV_blade_comb]
  simp only [mul_zero, zero_mul, Real.exp_zero, Real.cos_zero, Real.sin_zero, Real.cosh_zero,
    Real.sinh_zero, one_mul, mul_one, sub_zero, add_zero, zero_add]
  rcases hsgn with rfl | rfl <;> congr 1 <;> field_simp [hmag] <;> ring

private lemma expCl3012_of_aS_pos (p q : ℕ) (hpq : p + q = 3)
    (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ r : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (haS : expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = r)
    (haI : expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0) (hr : 0 < r)
    (hexp : expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ≠ 0 →
      NormedSpace.exp (mkMV p q hpq 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0) =
        expCl3012Coeffs p q hpq sgn 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0) :
    let mag := Real.sqrt r
    NormedSpace.exp (mkMV p q hpq 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0) =
      Real.cosh mag • 1 + (Real.sinh mag / mag) • mkMV p q hpq 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0 := by
  dsimp only
  set mag := Real.sqrt r; have hmag : mag ≠ 0 := Real.sqrt_ne_zero'.mpr hr
  have hnorm : expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = r := by
    rw [expCl3012NormC_def, haS, haI, show r ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 by ring,
      Real.sqrt_sq hr.le]
  rw [hexp (by rw [hnorm]; exact hr.ne'), expCl3012Coeffs_def]
  dsimp only
  rw [show expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = mag by
      rw [expCl3012APos_def]; dsimp only; rw [haI, haS]; simp [hr, mag],
    show expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0 by
      rw [expCl3012ANeg_def]; dsimp only; rw [haI, haS]; simp [hr],
    show expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = mag ^ 2 by rw [hnorm, Real.sq_sqrt hr.le],
    mkMV_blade_comb]
  simp only [mul_zero, zero_mul, Real.exp_zero, Real.cos_zero, Real.sin_zero,
    one_mul, mul_one, sub_zero, add_zero, zero_add]
  rcases hsgn with rfl | rfl <;> congr 1 <;> field_simp [hmag] <;> ring

private lemma exp_cl12_null_of_aS {a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ}
    (haS : expCl3012AS (-1) a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0)
    (haI : expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0) :
    NormedSpace.exp (mkMV 1 2 rfl 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0) =
      1 + mkMV 1 2 rfl 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0 := by
  have hnc : expCl3012NormC (-1) a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0 := by
    rw [expCl3012NormC_def, haS, haI]; norm_num
  rw [(exp_cl3012_of_normC_eq_zero 1 2 rfl (-1) (Or.inr ⟨rfl, rfl, rfl⟩)
    0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0 hnc).2]; simp

private lemma mul_conj_blade {p q : ℕ} (c s : ℝ) (X : CliffordAlgebra (realCliffordForm p q)) :
    (c • (1 : CliffordAlgebra (realCliffordForm p q)) + s • X) * (c • 1 + s • (-X)) =
      c ^ 2 • 1 - s ^ 2 • (X * X) := by
  rw [show (c • (1 : CliffordAlgebra (realCliffordForm p q)) + s • X) * (c • 1 + s • (-X)) =
      (c * c) • 1 - (s * s) • (X * X) by
    simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, mul_neg,
      smul_neg, mul_comm c s]; abel, ← sq c, ← sq s]

/-! ### 1. Exponential of Pure Bivector (`Subsection 6.1`, `Eq. (6.1)`) -/

/-- Square `B^2 = -a₁₂^2 - a₁₃^2 - a₂₃^2` of a pure bivector in `Cl(0, 3)`. -/
theorem bivector_sq_cl03 (a₁₂ a₁₃ a₂₃ : ℝ) :
    mkMV 0 3 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0 ^ 2 = algebraMap ℝ _ (-a₁₂ ^ 2 - a₁₃ ^ 2 - a₂₃ ^ 2) := by
  rw [bivector_sq_general, sigWeight_03.1, sigWeight_03.2.1, sigWeight_03.2.2]; congr 1; ring

/-- Square `B^2 = -a₁₂^2 - a₁₃^2 - a₂₃^2` of a pure bivector in `Cl(3, 0)`. -/
theorem bivector_sq_cl30 (a₁₂ a₁₃ a₂₃ : ℝ) :
    mkMV 3 0 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0 ^ 2 = algebraMap ℝ _ (-a₁₂ ^ 2 - a₁₃ ^ 2 - a₂₃ ^ 2) := by
  rw [bivector_sq_general, sigWeight_30.1, sigWeight_30.2.1, sigWeight_30.2.2]; congr 1; ring

/-- Square `B^2 = a₁₂^2 + a₁₃^2 - a₂₃^2` of a pure bivector in `Cl(1, 2)`. -/
theorem bivector_sq_cl12 (a₁₂ a₁₃ a₂₃ : ℝ) :
    mkMV 1 2 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0 ^ 2 = algebraMap ℝ _ (a₁₂ ^ 2 + a₁₃ ^ 2 - a₂₃ ^ 2) := by
  rw [bivector_sq_general, sigWeight_12.1, sigWeight_12.2.1, sigWeight_12.2.2]; congr 1; ring

/-- Square `B^2 = -a₁₂^2 + a₁₃^2 + a₂₃^2` of a pure bivector in `Cl(2, 1)`. -/
theorem bivector_sq_cl21 (a₁₂ a₁₃ a₂₃ : ℝ) :
    mkMV 2 1 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0 ^ 2 = algebraMap ℝ _ (-a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2) := by
  rw [bivector_sq_general, sigWeight_21.1, sigWeight_21.2.1, sigWeight_21.2.2]; congr 1; ring

/-- Uniform `Real.sinc` form of the pure bivector exponential in `Cl(0, 3)`. -/
theorem exp_bivector_cl03_sinc (a₁₂ a₁₃ a₂₃ : ℝ) :
    let B := mkMV 0 3 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    let mag := Real.sqrt (a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2)
    NormedSpace.exp B = Real.cos mag • 1 + Real.sinc mag • B := by
  dsimp only; rw [exp_cl03, expCl03Coeffs_def, mkMV_blade_comb]; dsimp only
  rw [show expCl03APos 0 0 0 a₁₂ a₁₃ a₂₃ = Real.sqrt (a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2) by
      rw [expCl03APos_def]; congr 1; ring,
    show expCl03ANeg 0 0 0 a₁₂ a₁₃ a₂₃ = Real.sqrt (a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2) by
      rw [expCl03ANeg_def]; congr 1; ring]
  simp only [Real.exp_zero, neg_zero, mul_one, zero_sub, zero_add]; congr 1 <;> ring

/-- Pure bivector exponential `exp B = cos |B| + (sin |B| / |B|) B` in `Cl(0, 3)` (`B ≠ 0`). -/
theorem exp_bivector_cl03 (a₁₂ a₁₃ a₂₃ : ℝ) (hB : mkMV 0 3 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0 ≠ 0) :
    let B := mkMV 0 3 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    let mag := Real.sqrt (a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2)
    NormedSpace.exp B = Real.cos mag • 1 + (Real.sin mag / mag) • B := by
  dsimp only; rw [exp_bivector_cl03_sinc, Real.sinc_of_ne_zero
    (Real.sqrt_ne_zero'.mpr (bivector_ne_zero_sum_sq_pos 0 3 rfl hB))]

/-- Pure bivector exponential `exp B = cos |B| + (sin |B| / |B|) B` in `Cl(3, 0)` (`B ≠ 0`). -/
theorem exp_bivector_cl30 (a₁₂ a₁₃ a₂₃ : ℝ) (hB : mkMV 3 0 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0 ≠ 0) :
    let B := mkMV 3 0 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    let mag := Real.sqrt (a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2)
    NormedSpace.exp B = Real.cos mag • 1 + (Real.sin mag / mag) • B :=
  expCl3012_of_aS_neg 3 0 rfl 1 0 0 0 a₁₂ a₁₃ a₂₃ (a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2) (Or.inl rfl)
    (by rw [expCl3012AS_def]; ring) (by rw [expCl3012AI_def]; ring)
    (bivector_ne_zero_sum_sq_pos 3 0 rfl hB) (exp_cl30 0 0 0 0 a₁₂ a₁₃ a₂₃ 0)

/-- Uniform `Real.sinc` form of the pure bivector exponential in `Cl(3, 0)`. -/
theorem exp_bivector_cl30_sinc (a₁₂ a₁₃ a₂₃ : ℝ) :
    let B := mkMV 3 0 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    let mag := Real.sqrt (a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2)
    NormedSpace.exp B = Real.cos mag • 1 + Real.sinc mag • B := by
  dsimp only
  by_cases h0 : a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := sum_three_sq_eq_zero h0.le
    have hnc : expCl3012NormC 1 0 0 0 0 0 0 = 0 := by
      rw [expCl3012NormC_def, expCl3012AS_def, expCl3012AI_def]; norm_num
    rw [(exp_cl3012_of_normC_eq_zero 3 0 rfl 1 (Or.inl ⟨rfl, rfl, rfl⟩)
      0 0 0 0 0 0 0 0 hnc).2]; simp [mkMV_zero]
  · have hpos : 0 < a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [expCl3012_of_aS_neg 3 0 rfl 1 0 0 0 a₁₂ a₁₃ a₂₃ (a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2) (Or.inl rfl)
      (by rw [expCl3012AS_def]; ring) (by rw [expCl3012AI_def]; ring) hpos
      (exp_cl30 0 0 0 0 a₁₂ a₁₃ a₂₃ 0), Real.sinc_of_ne_zero (Real.sqrt_ne_zero'.mpr hpos)]

/-- Pure bivector exponential in `Cl(1, 2)` when `B^2 > 0` (`Eq. (6.1)`). -/
theorem exp_bivector_cl12_pos (a₁₂ a₁₃ a₂₃ : ℝ) (hpos : 0 < a₁₂ ^ 2 + a₁₃ ^ 2 - a₂₃ ^ 2) :
    let B := mkMV 1 2 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    let mag := Real.sqrt (a₁₂ ^ 2 + a₁₃ ^ 2 - a₂₃ ^ 2)
    NormedSpace.exp B = Real.cosh mag • 1 + (Real.sinh mag / mag) • B :=
  expCl3012_of_aS_pos 1 2 rfl (-1) 0 0 0 a₁₂ a₁₃ a₂₃ (a₁₂ ^ 2 + a₁₃ ^ 2 - a₂₃ ^ 2) (Or.inr rfl)
    (by rw [expCl3012AS_def]; ring) (by rw [expCl3012AI_def]; ring) hpos
    (exp_cl12 0 0 0 0 a₁₂ a₁₃ a₂₃ 0)

/-- Pure bivector exponential in `Cl(1, 2)` when `B^2 < 0` (`Eq. (6.1)`). -/
theorem exp_bivector_cl12_neg (a₁₂ a₁₃ a₂₃ : ℝ) (hneg : a₁₂ ^ 2 + a₁₃ ^ 2 - a₂₃ ^ 2 < 0) :
    let B := mkMV 1 2 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    let mag := Real.sqrt (-(a₁₂ ^ 2 + a₁₃ ^ 2 - a₂₃ ^ 2))
    NormedSpace.exp B = Real.cos mag • 1 + (Real.sin mag / mag) • B :=
  expCl3012_of_aS_neg 1 2 rfl (-1) 0 0 0 a₁₂ a₁₃ a₂₃ (-(a₁₂ ^ 2 + a₁₃ ^ 2 - a₂₃ ^ 2)) (Or.inr rfl)
    (by rw [expCl3012AS_def]; ring) (by rw [expCl3012AI_def]; ring) (neg_pos.mpr hneg)
    (exp_cl12 0 0 0 0 a₁₂ a₁₃ a₂₃ 0)

/-- Pure bivector exponential in `Cl(1, 2)` when `B` is null (`B^2 = 0`): `exp B = 1 + B`. -/
theorem exp_bivector_cl12_null (a₁₂ a₁₃ a₂₃ : ℝ)
    (hnull : mkMV 1 2 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0 ^ 2 = 0) :
    let B := mkMV 1 2 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    NormedSpace.exp B = 1 + B := by
  dsimp only; rw [bivector_sq_cl12] at hnull
  exact exp_cl12_null_of_aS (by rw [expCl3012AS_def]; linarith [algebraMap_eq_zero_coeff rfl hnull])
    (by rw [expCl3012AI_def]; ring)

private lemma exp_bivector_cl21_uniform (a₁₂ a₁₃ a₂₃ : ℝ) :
    let B := mkMV 2 1 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    let b2 := -a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2
    NormedSpace.exp B = cl21Co b2 • 1 + cl21Si b2 • B := by
  dsimp only; rw [exp_cl21, expCl21Coeffs_def, mkMV_blade_comb]; dsimp only
  rw [show expCl21APosSq 0 0 0 a₁₂ a₁₃ a₂₃ = -a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 by
      rw [expCl21APosSq_def]; ring,
    show expCl21ANegSq 0 0 0 a₁₂ a₁₃ a₂₃ = -a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 by
      rw [expCl21ANegSq_def]; ring]
  simp only [Real.exp_zero, neg_zero, mul_one, zero_sub, zero_add]; congr 1 <;> ring

/-- Pure bivector exponential in `Cl(2, 1)` when `B^2 > 0` (`Eq. (6.1)`). -/
theorem exp_bivector_cl21_pos (a₁₂ a₁₃ a₂₃ : ℝ) (hpos : 0 < -a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2) :
    let B := mkMV 2 1 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    let mag := Real.sqrt (-a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2)
    NormedSpace.exp B = Real.cosh mag • 1 + (Real.sinh mag / mag) • B := by
  dsimp only; rw [exp_bivector_cl21_uniform, cl21Co_of_pos hpos, cl21Si_of_pos hpos]

/-- Pure bivector exponential in `Cl(2, 1)` when `B^2 < 0` (`Eq. (6.1)`). -/
theorem exp_bivector_cl21_neg (a₁₂ a₁₃ a₂₃ : ℝ) (hneg : -a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 < 0) :
    let B := mkMV 2 1 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    let mag := Real.sqrt (-(-a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2))
    NormedSpace.exp B = Real.cos mag • 1 + (Real.sin mag / mag) • B := by
  dsimp only; rw [exp_bivector_cl21_uniform, cl21Co_of_neg hneg, cl21Si_of_neg hneg]

/-- Pure bivector exponential in `Cl(2, 1)` when `B` is null (`B^2 = 0`): `exp B = 1 + B`. -/
theorem exp_bivector_cl21_null (a₁₂ a₁₃ a₂₃ : ℝ)
    (hnull : mkMV 2 1 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0 ^ 2 = 0) :
    let B := mkMV 2 1 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    NormedSpace.exp B = 1 + B := by
  dsimp only; rw [bivector_sq_cl21] at hnull
  rw [exp_bivector_cl21_uniform, algebraMap_eq_zero_coeff rfl hnull,
    cl21Co_zero, cl21Si_zero, one_smul, one_smul]

/-! ### 2. Exponential of Pure Vector (`Subsection 6.2`, `Eq. (6.2)`) -/

/-- Square `v^2 = -a₁^2 - a₂^2 - a₃^2` of a pure vector in `Cl(0, 3)`. -/
theorem vector_sq_cl03 (a₁ a₂ a₃ : ℝ) :
    mkMV 0 3 rfl 0 a₁ a₂ a₃ 0 0 0 0 ^ 2 = algebraMap ℝ _ (-a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) := by
  rw [vector_sq_general, sigWeight_03.1, sigWeight_03.2.1, sigWeight_03.2.2]; congr 1; ring

/-- Square `v^2 = a₁^2 + a₂^2 + a₃^2` of a pure vector in `Cl(3, 0)`. -/
theorem vector_sq_cl30 (a₁ a₂ a₃ : ℝ) :
    mkMV 3 0 rfl 0 a₁ a₂ a₃ 0 0 0 0 ^ 2 = algebraMap ℝ _ (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
  rw [vector_sq_general, sigWeight_30.1, sigWeight_30.2.1, sigWeight_30.2.2]; congr 1; ring

/-- Square `v^2 = a₁^2 - a₂^2 - a₃^2` of a pure vector in `Cl(1, 2)`. -/
theorem vector_sq_cl12 (a₁ a₂ a₃ : ℝ) :
    mkMV 1 2 rfl 0 a₁ a₂ a₃ 0 0 0 0 ^ 2 = algebraMap ℝ _ (a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) := by
  rw [vector_sq_general, sigWeight_12.1, sigWeight_12.2.1, sigWeight_12.2.2]; congr 1; ring

/-- Square `v^2 = a₁^2 + a₂^2 - a₃^2` of a pure vector in `Cl(2, 1)`. -/
theorem vector_sq_cl21 (a₁ a₂ a₃ : ℝ) :
    mkMV 2 1 rfl 0 a₁ a₂ a₃ 0 0 0 0 ^ 2 = algebraMap ℝ _ (a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2) := by
  rw [vector_sq_general, sigWeight_21.1, sigWeight_21.2.1, sigWeight_21.2.2]; congr 1; ring

/-- Pure vector exponential `exp v = cosh |v| + (sinh |v| / |v|) v` in `Cl(3, 0)` (`v ≠ 0`). -/
theorem exp_vector_cl30 (a₁ a₂ a₃ : ℝ) (hv : mkMV 3 0 rfl 0 a₁ a₂ a₃ 0 0 0 0 ≠ 0) :
    let v := mkMV 3 0 rfl 0 a₁ a₂ a₃ 0 0 0 0
    let mag := Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)
    NormedSpace.exp v = Real.cosh mag • 1 + (Real.sinh mag / mag) • v :=
  expCl3012_of_aS_pos 3 0 rfl 1 a₁ a₂ a₃ 0 0 0 (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) (Or.inl rfl)
    (by rw [expCl3012AS_def]; ring) (by rw [expCl3012AI_def]; ring)
    (vector_ne_zero_sum_sq_pos 3 0 rfl hv) (exp_cl30 0 a₁ a₂ a₃ 0 0 0 0)

/-- Uniform `sinhc` form of the pure vector exponential in `Cl(3, 0)`. -/
theorem exp_vector_cl30_sinhc (a₁ a₂ a₃ : ℝ) :
    let v := mkMV 3 0 rfl 0 a₁ a₂ a₃ 0 0 0 0
    let mag := Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)
    NormedSpace.exp v = Real.cosh mag • 1 + sinhc mag • v := by
  dsimp only
  by_cases h0 : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := sum_three_sq_eq_zero h0.le
    have hnc : expCl3012NormC 1 0 0 0 0 0 0 = 0 := by
      rw [expCl3012NormC_def, expCl3012AS_def, expCl3012AI_def]; norm_num
    rw [(exp_cl3012_of_normC_eq_zero 3 0 rfl 1 (Or.inl ⟨rfl, rfl, rfl⟩)
      0 0 0 0 0 0 0 0 hnc).2]; simp [mkMV_zero]
  · have hpos : 0 < a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [expCl3012_of_aS_pos 3 0 rfl 1 a₁ a₂ a₃ 0 0 0 (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) (Or.inl rfl)
      (by rw [expCl3012AS_def]; ring) (by rw [expCl3012AI_def]; ring) hpos
      (exp_cl30 0 a₁ a₂ a₃ 0 0 0 0), sinhc_of_ne_zero (Real.sqrt_ne_zero'.mpr hpos)]

/-- Uniform `Real.sinc` form of the pure vector exponential in `Cl(0, 3)`. -/
theorem exp_vector_cl03_sinc (a₁ a₂ a₃ : ℝ) :
    let v := mkMV 0 3 rfl 0 a₁ a₂ a₃ 0 0 0 0
    let mag := Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)
    NormedSpace.exp v = Real.cos mag • 1 + Real.sinc mag • v := by
  dsimp only; rw [exp_cl03, expCl03Coeffs_def, mkMV_blade_comb]; dsimp only
  rw [show expCl03APos a₁ a₂ a₃ 0 0 0 = Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) by
      rw [expCl03APos_def]; congr 1; ring,
    show expCl03ANeg a₁ a₂ a₃ 0 0 0 = Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) by
      rw [expCl03ANeg_def]; congr 1; ring]
  simp only [Real.exp_zero, neg_zero, mul_one, sub_zero, add_zero]; congr 1 <;> ring

/-- Pure vector exponential `exp v = cos |v| + (sin |v| / |v|) v` in `Cl(0, 3)` (`v ≠ 0`). -/
theorem exp_vector_cl03 (a₁ a₂ a₃ : ℝ) (hv : mkMV 0 3 rfl 0 a₁ a₂ a₃ 0 0 0 0 ≠ 0) :
    let v := mkMV 0 3 rfl 0 a₁ a₂ a₃ 0 0 0 0
    let mag := Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)
    NormedSpace.exp v = Real.cos mag • 1 + (Real.sin mag / mag) • v := by
  dsimp only; rw [exp_vector_cl03_sinc, Real.sinc_of_ne_zero
    (Real.sqrt_ne_zero'.mpr (vector_ne_zero_sum_sq_pos 0 3 rfl hv))]

/-- Pure vector exponential in `Cl(1, 2)` when `v^2 > 0` (`Eq. (6.2)`). -/
theorem exp_vector_cl12_pos (a₁ a₂ a₃ : ℝ) (hpos : 0 < a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) :
    let v := mkMV 1 2 rfl 0 a₁ a₂ a₃ 0 0 0 0
    let mag := Real.sqrt (a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)
    NormedSpace.exp v = Real.cosh mag • 1 + (Real.sinh mag / mag) • v :=
  expCl3012_of_aS_pos 1 2 rfl (-1) a₁ a₂ a₃ 0 0 0 (a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) (Or.inr rfl)
    (by rw [expCl3012AS_def]; ring) (by rw [expCl3012AI_def]; ring) hpos
    (exp_cl12 0 a₁ a₂ a₃ 0 0 0 0)

/-- Pure vector exponential in `Cl(1, 2)` when `v^2 < 0` (`Eq. (6.2)`). -/
theorem exp_vector_cl12_neg (a₁ a₂ a₃ : ℝ) (hneg : a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 < 0) :
    let v := mkMV 1 2 rfl 0 a₁ a₂ a₃ 0 0 0 0
    let mag := Real.sqrt (-(a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
    NormedSpace.exp v = Real.cos mag • 1 + (Real.sin mag / mag) • v :=
  expCl3012_of_aS_neg 1 2 rfl (-1) a₁ a₂ a₃ 0 0 0 (-(a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) (Or.inr rfl)
    (by rw [expCl3012AS_def]; ring) (by rw [expCl3012AI_def]; ring) (neg_pos.mpr hneg)
    (exp_cl12 0 a₁ a₂ a₃ 0 0 0 0)

/-- Pure vector exponential in `Cl(1, 2)` when `v` is null (`v^2 = 0`): `exp v = 1 + v`. -/
theorem exp_vector_cl12_null (a₁ a₂ a₃ : ℝ)
    (hnull : mkMV 1 2 rfl 0 a₁ a₂ a₃ 0 0 0 0 ^ 2 = 0) :
    let v := mkMV 1 2 rfl 0 a₁ a₂ a₃ 0 0 0 0
    NormedSpace.exp v = 1 + v := by
  dsimp only; rw [vector_sq_cl12] at hnull
  exact exp_cl12_null_of_aS (by rw [expCl3012AS_def]; linarith [algebraMap_eq_zero_coeff rfl hnull])
    (by rw [expCl3012AI_def]; ring)

private lemma exp_vector_cl21_uniform (a₁ a₂ a₃ : ℝ) :
    let v := mkMV 2 1 rfl 0 a₁ a₂ a₃ 0 0 0 0
    let v2 := a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2
    NormedSpace.exp v = cl21Co v2 • 1 + cl21Si v2 • v := by
  dsimp only; rw [exp_cl21, expCl21Coeffs_def, mkMV_blade_comb]; dsimp only
  rw [show expCl21APosSq a₁ a₂ a₃ 0 0 0 = a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2 by
      rw [expCl21APosSq_def]; ring,
    show expCl21ANegSq a₁ a₂ a₃ 0 0 0 = a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2 by
      rw [expCl21ANegSq_def]; ring]
  simp only [Real.exp_zero, neg_zero, mul_one, sub_zero, add_zero]; congr 1 <;> ring

/-- Pure vector exponential in `Cl(2, 1)` when `v^2 > 0` (`Eq. (6.2)`). -/
theorem exp_vector_cl21_pos (a₁ a₂ a₃ : ℝ) (hpos : 0 < a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2) :
    let v := mkMV 2 1 rfl 0 a₁ a₂ a₃ 0 0 0 0
    let mag := Real.sqrt (a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2)
    NormedSpace.exp v = Real.cosh mag • 1 + (Real.sinh mag / mag) • v := by
  dsimp only; rw [exp_vector_cl21_uniform, cl21Co_of_pos hpos, cl21Si_of_pos hpos]

/-- Pure vector exponential in `Cl(2, 1)` when `v^2 < 0` (`Eq. (6.2)`). -/
theorem exp_vector_cl21_neg (a₁ a₂ a₃ : ℝ) (hneg : a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2 < 0) :
    let v := mkMV 2 1 rfl 0 a₁ a₂ a₃ 0 0 0 0
    let mag := Real.sqrt (-(a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2))
    NormedSpace.exp v = Real.cos mag • 1 + (Real.sin mag / mag) • v := by
  dsimp only; rw [exp_vector_cl21_uniform, cl21Co_of_neg hneg, cl21Si_of_neg hneg]

/-- Pure vector exponential in `Cl(2, 1)` when `v` is null (`v^2 = 0`): `exp v = 1 + v`. -/
theorem exp_vector_cl21_null (a₁ a₂ a₃ : ℝ)
    (hnull : mkMV 2 1 rfl 0 a₁ a₂ a₃ 0 0 0 0 ^ 2 = 0) :
    let v := mkMV 2 1 rfl 0 a₁ a₂ a₃ 0 0 0 0
    NormedSpace.exp v = 1 + v := by
  dsimp only; rw [vector_sq_cl21] at hnull
  rw [exp_vector_cl21_uniform, algebraMap_eq_zero_coeff rfl hnull,
    cl21Co_zero, cl21Si_zero, one_smul, one_smul]

/-! ### 3. Exponential of Scalar + Pseudoscalar (`Subsection 6.3`, `Eq. (6.3)`) -/

/-- Exponential of `a₀ + a₁₂₃ I` in `Cl(3, 0)` (`Eq. (6.3)`). -/
theorem exp_scalar_pseudoscalar_cl30 (a₀ a₁₂₃ : ℝ) :
    NormedSpace.exp
        (a₀ • (1 : CliffordAlgebra (realCliffordForm 3 0)) + a₁₂₃ • pseudoscalarI 3 0 rfl) =
      Real.exp a₀ • (Real.cos a₁₂₃ • 1 + Real.sin a₁₂₃ • pseudoscalarI 3 0 rfl) := by
  rw [mkMV_scalar_pseudoscalar, (exp_cl3012_of_normC_eq_zero 3 0 rfl 1 (Or.inl ⟨rfl, rfl, rfl⟩)
    a₀ 0 0 0 0 0 0 a₁₂₃
    (by rw [expCl3012NormC_def, expCl3012AS_def, expCl3012AI_def]; norm_num)).2]; simp [mkMV_zero]

/-- Exponential of `a₀ + a₁₂₃ I` in `Cl(1, 2)` (`Eq. (6.3)`). -/
theorem exp_scalar_pseudoscalar_cl12 (a₀ a₁₂₃ : ℝ) :
    NormedSpace.exp
        (a₀ • (1 : CliffordAlgebra (realCliffordForm 1 2)) + a₁₂₃ • pseudoscalarI 1 2 rfl) =
      Real.exp a₀ • (Real.cos a₁₂₃ • 1 + Real.sin a₁₂₃ • pseudoscalarI 1 2 rfl) := by
  rw [mkMV_scalar_pseudoscalar, (exp_cl3012_of_normC_eq_zero 1 2 rfl (-1) (Or.inr ⟨rfl, rfl, rfl⟩)
    a₀ 0 0 0 0 0 0 a₁₂₃
    (by rw [expCl3012NormC_def, expCl3012AS_def, expCl3012AI_def]; norm_num)).2]; simp [mkMV_zero]

/-- Exponential of `a₀ + a₁₂₃ I` in `Cl(0, 3)` (`Eq. (6.3)`). -/
theorem exp_scalar_pseudoscalar_cl03 (a₀ a₁₂₃ : ℝ) :
    NormedSpace.exp
        (a₀ • (1 : CliffordAlgebra (realCliffordForm 0 3)) + a₁₂₃ • pseudoscalarI 0 3 rfl) =
      Real.exp a₀ • (Real.cosh a₁₂₃ • 1 + Real.sinh a₁₂₃ • pseudoscalarI 0 3 rfl) := by
  rw [mkMV_scalar_pseudoscalar, exp_cl03_of_aPos_aNeg_eq_zero a₀ 0 0 0 0 0 0 a₁₂₃
      (by rw [expCl03APos_def]; norm_num) (by rw [expCl03ANeg_def]; norm_num),
    smul_add, smul_smul, smul_smul, mkMV_scalar_pseudoscalar, Real.cosh_eq, Real.sinh_eq]
  congr 1 <;> ring

/-- Exponential of `a₀ + a₁₂₃ I` in `Cl(2, 1)` (`Eq. (6.3)`). -/
theorem exp_scalar_pseudoscalar_cl21 (a₀ a₁₂₃ : ℝ) :
    NormedSpace.exp
        (a₀ • (1 : CliffordAlgebra (realCliffordForm 2 1)) + a₁₂₃ • pseudoscalarI 2 1 rfl) =
      Real.exp a₀ • (Real.cosh a₁₂₃ • 1 + Real.sinh a₁₂₃ • pseudoscalarI 2 1 rfl) := by
  rw [mkMV_scalar_pseudoscalar, exp_cl21_of_both_zero a₀ 0 0 0 0 0 0 a₁₂₃
      (by rw [expCl21APosSq_def]; ring) (by rw [expCl21ANegSq_def]; ring),
    smul_add, smul_smul, smul_smul, mkMV_scalar_pseudoscalar, Real.cosh_eq, Real.sinh_eq]
  congr 1 <;> ring

/-! ### 4. Inverse Property of the Exponential (`Section 6`) -/

/-- Right inverse `exp A * exp (-A) = 1` on coordinate multivectors `mkMV` (`Section 6`). -/
theorem exp_mul_exp_neg_3d (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    NormedSpace.exp (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) *
        NormedSpace.exp (mkMV p q hpq (-a₀) (-a₁) (-a₂) (-a₃) (-a₁₂) (-a₁₃) (-a₂₃) (-a₁₂₃)) =
      1 := by rw [← mkMV_neg]; exact exp_mul_exp_neg_clifford _

/-- Left inverse `exp (-A) * exp A = 1` on coordinate multivectors `mkMV` (`Section 6`). -/
theorem exp_neg_mul_exp_3d (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    NormedSpace.exp (mkMV p q hpq (-a₀) (-a₁) (-a₂) (-a₃) (-a₁₂) (-a₁₃) (-a₂₃) (-a₁₂₃)) *
        NormedSpace.exp (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      1 := by rw [← mkMV_neg]; exact exp_neg_mul_exp_clifford _

/-- Algebraic inverse verification for negative-square blades `X^2 = -m^2`. -/
theorem blade_exp_mul_neg_of_sq_neg {p q : ℕ} {X : CliffordAlgebra (realCliffordForm p q)}
    {m : ℝ} (hm : m ≠ 0) (hsq : X ^ 2 = algebraMap ℝ _ (-(m ^ 2))) :
    (Real.cos m • (1 : CliffordAlgebra (realCliffordForm p q)) + (Real.sin m / m) • X) *
        (Real.cos m • 1 + (Real.sin m / m) • (-X)) = 1 := by
  rw [mul_conj_blade, show X * X = -(m ^ 2) • (1 : CliffordAlgebra (realCliffordForm p q)) by
    rw [← sq, hsq, Algebra.algebraMap_eq_smul_one], smul_smul, mul_neg, neg_smul, sub_neg_eq_add,
    ← add_smul, show Real.cos m ^ 2 + (Real.sin m / m) ^ 2 * m ^ 2 = 1 by
    field_simp [hm]; exact Real.cos_sq_add_sin_sq m, one_smul]

/-- Algebraic inverse verification for positive-square blades `X^2 = m^2`. -/
theorem blade_exp_mul_neg_of_sq_pos {p q : ℕ} {X : CliffordAlgebra (realCliffordForm p q)}
    {m : ℝ} (hm : m ≠ 0) (hsq : X ^ 2 = algebraMap ℝ _ (m ^ 2)) :
    (Real.cosh m • (1 : CliffordAlgebra (realCliffordForm p q)) + (Real.sinh m / m) • X) *
        (Real.cosh m • 1 + (Real.sinh m / m) • (-X)) = 1 := by
  rw [mul_conj_blade, show X * X = (m ^ 2) • (1 : CliffordAlgebra (realCliffordForm p q)) by
    rw [← sq, hsq, Algebra.algebraMap_eq_smul_one], smul_smul, ← sub_smul,
    show Real.cosh m ^ 2 - (Real.sinh m / m) ^ 2 * m ^ 2 = 1 by
    field_simp [hm]; exact Real.cosh_sq_sub_sinh_sq m, one_smul]

/-- Algebraic inverse verification for null blades `X^2 = 0`: `(1 + X)(1 - X) = 1`. -/
theorem blade_exp_mul_neg_of_sq_zero {p q : ℕ} {X : CliffordAlgebra (realCliffordForm p q)}
    (hsq : X ^ 2 = 0) : (1 + X) * (1 + (-X)) = 1 := by
  rw [show (1 + X) * (1 + (-X)) = 1 - X ^ 2 by
    simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, ← sq]; abel, hsq, sub_zero]

/-- Algebraic inverse for `exp(a₀ + a₁₂₃ I)` when `I^2 = -1` (`Cl(3, 0)`, `Cl(1, 2)`). -/
theorem scalar_pseudoscalar_exp_mul_neg_of_sq_neg {p q : ℕ} (hpq : p + q = 3)
    (hI : pseudoscalarI p q hpq * pseudoscalarI p q hpq = -1) (a₀ a₁₂₃ : ℝ) :
    (Real.exp a₀ • (Real.cos a₁₂₃ • 1 + Real.sin a₁₂₃ • pseudoscalarI p q hpq)) *
        (Real.exp (-a₀) • (Real.cos (-a₁₂₃) • 1 + Real.sin (-a₁₂₃) • pseudoscalarI p q hpq)) =
      1 := by
  rw [smul_mul_smul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
    Real.cos_neg, Real.sin_neg, neg_smul, ← smul_neg, mul_conj_blade, hI, smul_neg,
    sub_neg_eq_add, ← add_smul, Real.cos_sq_add_sin_sq, one_smul]

/-- Algebraic inverse for `exp(a₀ + a₁₂₃ I)` when `I^2 = 1` (`Cl(0, 3)`, `Cl(2, 1)`). -/
theorem scalar_pseudoscalar_exp_mul_neg_of_sq_pos {p q : ℕ} (hpq : p + q = 3)
    (hI : pseudoscalarI p q hpq * pseudoscalarI p q hpq = 1) (a₀ a₁₂₃ : ℝ) :
    (Real.exp a₀ • (Real.cosh a₁₂₃ • 1 + Real.sinh a₁₂₃ • pseudoscalarI p q hpq)) *
        (Real.exp (-a₀) •
          (Real.cosh (-a₁₂₃) • 1 + Real.sinh (-a₁₂₃) • pseudoscalarI p q hpq)) =
      1 := by
  rw [smul_mul_smul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
    Real.cosh_neg, Real.sinh_neg, neg_smul, ← smul_neg, mul_conj_blade, hI, ← sub_smul,
    Real.cosh_sq_sub_sinh_sq, one_smul]

end Papers.arxiv_2104_01905
