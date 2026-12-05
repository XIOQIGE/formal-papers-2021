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

public import Papers.arxiv_2104_01905.Determinant

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Multivector Exponentials in `Cl(3, 0)` and `Cl(1, 2)`

This module formalizes Section 4 of Dargys and Acus (`arXiv:2104.01905`), establishing closed-form
coordinate formulas for `NormedSpace.exp A` in the 3D real Clifford algebras `Cl(3, 0)`
(`sgn = 1`) and `Cl(1, 2)` (`sgn = -1`), the center norm identity `c * c̃ = a_S^2 + a_I^2` and
determinant identities (`Eqs. (4.3)–(4.4)`), and the degenerate nilpotent case `|c| = 0`
(`a_S = a_I = 0`) together with a counterexample showing that `|c| = 0` does not force vector
and bivector exponential coefficients to vanish.

## Main declarations

- `Papers.arxiv_2104_01905.expCl3012AS`, `expCl3012AI`, `expCl3012NormC`, `expCl3012APos`,
  `expCl3012ANeg`: auxiliary parameters `a_S`, `a_I`, `|c|`, `a₊`, `a₋` and their identities.
- `Papers.arxiv_2104_01905.expCl3012Coeffs`, `exp_cl30`, `exp_cl12`: closed-form multivector
  exponentials in `Cl(3, 0)` and `Cl(1, 2)` when `|c| ≠ 0` (`Theorem 4.1`, `Eq. (4.1)`).
- `Papers.arxiv_2104_01905.cl3012_vec_biv_sq`, `cl3012_det_vec_biv`, `cl3012_c_mul_rev_c`,
  `cl3012_aPos_aNeg_sq`, `cl3012_center_sqrt`, `exp_cl3012_of_normC_eq_zero`,
  `cl30_normC_eq_zero_counterexample`: special-case center/determinant identities and degenerate
  `|c| = 0` exponential formula.
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

/-! ### 1. Parameters `a_S`, `a_I`, `|c|`, `a₊`, `a₋` and Algebraic Identities -/

/-- Scalar part `a_S = a₁^2 + sgn * a₂^2 + sgn * a₃^2 - sgn * a₁₂^2 - sgn * a₁₃^2 - a₂₃^2` of
`(v + B)^2` in `Cl(3, 0)` (`sgn = 1`) and `Cl(1, 2)` (`sgn = -1`). -/
def expCl3012AS (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  a₁ ^ 2 + sgn * a₂ ^ 2 + sgn * a₃ ^ 2 - sgn * a₁₂ ^ 2 - sgn * a₁₃ ^ 2 - a₂₃ ^ 2

theorem expCl3012AS_def (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      a₁ ^ 2 + sgn * a₂ ^ 2 + sgn * a₃ ^ 2 - sgn * a₁₂ ^ 2 - sgn * a₁₃ ^ 2 - a₂₃ ^ 2 := by
  unfold expCl3012AS; rfl

/-- Pseudoscalar coefficient `a_I = 2 * (a₃ * a₁₂ - a₂ * a₁₃ + a₁ * a₂₃)` of `(v + B)^2` in
`Cl(3, 0)` and `Cl(1, 2)`. -/
def expCl3012AI (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  2 * (a₃ * a₁₂ - a₂ * a₁₃ + a₁ * a₂₃)

theorem expCl3012AI_def (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 2 * (a₃ * a₁₂ - a₂ * a₁₃ + a₁ * a₂₃) := by
  unfold expCl3012AI; rfl

/-- Norm `|c| = √(a_S^2 + a_I^2)` of the central element `c = a_S + a_I I`. -/
noncomputable def expCl3012NormC (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  Real.sqrt (expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 + expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2)

theorem expCl3012NormC_def (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      Real.sqrt (expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 +
        expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2) := by
  unfold expCl3012NormC; rfl

/-- Real part `a₊` of the principal square root of `c = a_S + a_I I` in `Cl(3, 0)` and
`Cl(1, 2)`. -/
noncomputable def expCl3012APos (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  let aS := expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  let aI := expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  let nc := expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  if aI ≠ 0 then (1 / Real.sqrt 2) * Real.sqrt (aS + nc)
  else if 0 < aS then Real.sqrt aS else 0

theorem expCl3012APos_def (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      let aS := expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let aI := expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let nc := expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      if aI ≠ 0 then (1 / Real.sqrt 2) * Real.sqrt (aS + nc)
      else if 0 < aS then Real.sqrt aS else 0 := by
  unfold expCl3012APos; rfl

/-- Pseudoscalar part `a₋` of the principal square root of `c = a_S + a_I I` in `Cl(3, 0)` and
`Cl(1, 2)`. -/
noncomputable def expCl3012ANeg (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  let aS := expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  let aI := expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  let nc := expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  if aI ≠ 0 then (1 / Real.sqrt 2) * (aI / Real.sqrt (aS + nc))
  else if 0 < aS then 0 else if aS < 0 then Real.sqrt (-aS) else 0

theorem expCl3012ANeg_def (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      let aS := expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let aI := expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let nc := expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      if aI ≠ 0 then (1 / Real.sqrt 2) * (aI / Real.sqrt (aS + nc))
      else if 0 < aS then 0 else if aS < 0 then Real.sqrt (-aS) else 0 := by
  unfold expCl3012ANeg; rfl

theorem expCl3012NormC_nonneg (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    0 ≤ expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [expCl3012NormC_def]; exact Real.sqrt_nonneg _

theorem expCl3012NormC_sq (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 =
      expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 + expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 := by
  rw [expCl3012NormC_def]; exact Real.sq_sqrt (by positivity)

theorem expCl3012_aS_add_normC_pos_of_aI_ne_zero {sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ}
    (haI : expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ≠ 0) :
    0 < expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ + expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  set aS := expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  set nc := expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  have hnc_nn := expCl3012NormC_nonneg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  have hnc_sq := expCl3012NormC_sq sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  have haI_pos : 0 < expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 := sq_pos_of_ne_zero haI
  by_cases hS : 0 ≤ aS
  · have hnc_pos : 0 < nc := by
      by_contra h0; have hnc0 : nc = 0 := le_antisymm (not_lt.mp h0) hnc_nn
      nlinarith [sq_nonneg aS]
    linarith
  · push Not at hS; have hsq : (-aS) ^ 2 < nc ^ 2 := by nlinarith
    have habs : -aS < nc := by nlinarith
    linarith

private lemma aS_pos_of_aI_eq_zero_of_add_normC_pos {sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ}
    (haI : expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0)
    (hpos : 0 < expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ +
      expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) :
    0 < expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  by_contra hle; push Not at hle
  set aS := expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  have hnc : expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = -aS := by
    rw [expCl3012NormC_def, haI, show aS ^ 2 + (0 : ℝ) ^ 2 = aS ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_nonpos hle]
  linarith

theorem expCl3012_aPos_eq_of_aS_add_normC_pos {sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ}
    (hpos : 0 < expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ +
      expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) :
    expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      (1 / Real.sqrt 2) * Real.sqrt (expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ +
        expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) := by
  rw [expCl3012APos_def]; dsimp only
  set aS := expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  set aI := expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  by_cases haI : aI ≠ 0
  · simp [haI]
  · push Not at haI
    have haS_pos : 0 < aS := aS_pos_of_aI_eq_zero_of_add_normC_pos haI hpos
    have hnc : expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = aS := by
      change Real.sqrt (aS ^ 2 + aI ^ 2) = aS
      rw [haI, show aS ^ 2 + (0 : ℝ) ^ 2 = aS ^ 2 by ring, Real.sqrt_sq haS_pos.le]
    simp only [haI, ne_eq, not_true_eq_false, ↓reduceIte, haS_pos, hnc]
    rw [show aS + aS = 2 * aS by ring, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hs2]

theorem expCl3012_aNeg_eq_of_aS_add_normC_pos {sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ}
    (hpos : 0 < expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ +
      expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) :
    expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      (1 / Real.sqrt 2) * (expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ /
        Real.sqrt (expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ +
          expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃)) := by
  rw [expCl3012ANeg_def]; dsimp only
  by_cases haI : expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ≠ 0
  · simp [haI]
  · push Not at haI; simp [haI, aS_pos_of_aI_eq_zero_of_add_normC_pos haI hpos]

private lemma aPos_aNeg_identities (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    (expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 -
        expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 =
      expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) ∧
    (2 * expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ *
        expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) ∧
    (expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 +
        expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 =
      expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) := by
  rw [expCl3012APos_def, expCl3012ANeg_def]; dsimp only
  set aS := expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  set aI := expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  set nc := expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  by_cases haI : aI ≠ 0
  · simp only [haI, ne_eq, not_false_eq_true, ↓reduceIte]
    have hpos := expCl3012_aS_add_normC_pos_of_aI_ne_zero (sgn := sgn) haI
    have hnc_sq := expCl3012NormC_sq sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
    have hne : aS + nc ≠ 0 := hpos.ne'
    have hs1 : Real.sqrt (aS + nc) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hsq1 : Real.sqrt (aS + nc) ^ 2 = aS + nc := Real.sq_sqrt hpos.le
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have h1 : ((1 / Real.sqrt 2) * Real.sqrt (aS + nc)) ^ 2 = (aS + nc) / 2 := by
      rw [mul_pow, div_pow, one_pow, hsq2, hsq1]; ring
    have h2 : ((1 / Real.sqrt 2) * (aI / Real.sqrt (aS + nc))) ^ 2 = aI ^ 2 / (2 * (aS + nc)) := by
      rw [mul_pow, div_pow, div_pow, one_pow, hsq2, hsq1]; field_simp [hne]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h2, show (aS + nc) / 2 - aI ^ 2 / (2 * (aS + nc)) =
          ((aS + nc) ^ 2 - aI ^ 2) / (2 * (aS + nc)) by field_simp [hne],
        show (aS + nc) ^ 2 - aI ^ 2 = 2 * aS * (aS + nc) by linarith [hnc_sq]]; field_simp [hne]
    · field_simp [hs1, hs2]; linarith [hsq2]
    · rw [h1, h2, show (aS + nc) / 2 + aI ^ 2 / (2 * (aS + nc)) =
          ((aS + nc) ^ 2 + aI ^ 2) / (2 * (aS + nc)) by field_simp [hne],
        show (aS + nc) ^ 2 + aI ^ 2 = 2 * nc * (aS + nc) by linarith [hnc_sq]]; field_simp [hne]
  · push Not at haI; simp only [haI, ne_eq, not_true_eq_false, ↓reduceIte]
    have hnc_eq : nc = Real.sqrt (aS ^ 2) := by
      change Real.sqrt (aS ^ 2 + aI ^ 2) = Real.sqrt (aS ^ 2)
      rw [haI, show aS ^ 2 + (0 : ℝ) ^ 2 = aS ^ 2 by ring]
    split_ifs with hgt hlt
    · refine ⟨by simp [Real.sq_sqrt hgt.le], by ring, ?_⟩
      simp [Real.sq_sqrt hgt.le, hnc_eq, Real.sqrt_sq hgt.le]
    · refine ⟨by simp [Real.sq_sqrt (show 0 ≤ -aS by linarith)], by ring, ?_⟩
      simp [Real.sq_sqrt (show 0 ≤ -aS by linarith), hnc_eq, Real.sqrt_sq_eq_abs, abs_of_neg hlt]
    · have haS0 : aS = 0 := by linarith
      refine ⟨by linarith, by ring, by simp [hnc_eq, haS0]⟩

theorem expCl3012_aPos_sq_sub_aNeg_sq (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 - expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 =
      expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ :=
  (aPos_aNeg_identities sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃).1

theorem expCl3012_two_aPos_mul_aNeg (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    2 * expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ * expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ :=
  (aPos_aNeg_identities sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃).2.1

theorem expCl3012_aPos_sq_add_aNeg_sq (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 + expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 =
      expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ :=
  (aPos_aNeg_identities sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃).2.2

theorem expCl3012_normC_eq_zero_iff (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0 ↔
      expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0 ∧ expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0 := by
  rw [expCl3012NormC_def, Real.sqrt_eq_zero (by positivity)]
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]; ring⟩ <;>
    nlinarith [sq_nonneg (expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃),
      sq_nonneg (expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃)]

/-! ### 2. Closed-Form Exponential Theorem in `Cl(3, 0)` and `Cl(1, 2)` -/

private noncomputable def expCl3012Ray (p q : ℕ) (hpq : p + q = 3)
    (sgn a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ aPos aNeg normC t : ℝ) :
    CliffordAlgebra (realCliffordForm p q) :=
  let u := t * aNeg; let v := t * aPos; let w := t * a₁₂₃; let e₀ := Real.exp (t * a₀)
  let cw := Real.cos w; let sw := Real.sin w; let cu := Real.cos u; let su := Real.sin u
  let ch := Real.cosh v; let sh := Real.sinh v
  let b₀ := cw * cu * ch - sw * su * sh
  let b₁ := ch * su * ((aNeg * a₁ - aPos * a₂₃) * cw - (aPos * a₁ + aNeg * a₂₃) * sw) +
    sh * cu * ((aPos * a₁ + aNeg * a₂₃) * cw + (aNeg * a₁ - aPos * a₂₃) * sw)
  let b₂ := sgn * ch * su *
      ((sgn * aNeg * a₂ + aPos * a₁₃) * cw + (-sgn * aPos * a₂ + aNeg * a₁₃) * sw) +
    sh * cu * ((aPos * a₂ - sgn * aNeg * a₁₃) * cw + (aNeg * a₂ + sgn * aPos * a₁₃) * sw)
  let b₃ := ch * su *
      ((aNeg * a₃ - sgn * aPos * a₁₂) * cw - sgn * (sgn * aPos * a₃ + aNeg * a₁₂) * sw) +
    sh * cu * ((aPos * a₃ + sgn * aNeg * a₁₂) * cw + (aNeg * a₃ - sgn * aPos * a₁₂) * sw)
  let b₁₂ := ch * su *
      ((sgn * aPos * a₃ + aNeg * a₁₂) * cw + sgn * (aNeg * a₃ - sgn * aPos * a₁₂) * sw) +
    sh * cu * ((-sgn * aNeg * a₃ + aPos * a₁₂) * cw + (sgn * aPos * a₃ + aNeg * a₁₂) * sw)
  let b₁₃ := -sgn * ch * su *
      ((aPos * a₂ - sgn * aNeg * a₁₃) * cw + (aNeg * a₂ + sgn * aPos * a₁₃) * sw) +
    sh * cu * ((sgn * aNeg * a₂ + aPos * a₁₃) * cw + (-sgn * aPos * a₂ + aNeg * a₁₃) * sw)
  let b₂₃ := ch * su * ((aPos * a₁ + aNeg * a₂₃) * cw + (aNeg * a₁ - aPos * a₂₃) * sw) +
    sh * cu * ((-aNeg * a₁ + aPos * a₂₃) * cw + (aPos * a₁ + aNeg * a₂₃) * sw)
  let b₁₂₃ := sw * cu * ch + cw * su * sh
  mkMV p q hpq (e₀ * b₀) (e₀ * (b₁ / normC)) (e₀ * (b₂ / normC)) (e₀ * (b₃ / normC))
    (e₀ * (b₁₂ / normC)) (e₀ * (b₁₃ / normC)) (e₀ * (b₂₃ / normC)) (e₀ * b₁₂₃)

/-- Closed-form multivector exponential expression (`Eq. (4.1)`) in `Cl(3, 0)` (`sgn = 1`) and
`Cl(1, 2)` (`sgn = -1`) when `|c| ≠ 0`. -/
noncomputable def expCl3012Coeffs (p q : ℕ) (hpq : p + q = 3)
    (sgn a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) : CliffordAlgebra (realCliffordForm p q) :=
  expCl3012Ray p q hpq sgn a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃
    (expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) (expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃)
    (expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) 1

theorem expCl3012Coeffs_def (p q : ℕ) (hpq : p + q = 3)
    (sgn a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    expCl3012Coeffs p q hpq sgn a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ =
      let aPos := expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let aNeg := expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let normC := expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let e₀ := Real.exp (1 * a₀)
      let cw := Real.cos (1 * a₁₂₃); let sw := Real.sin (1 * a₁₂₃)
      let cu := Real.cos (1 * aNeg); let su := Real.sin (1 * aNeg)
      let ch := Real.cosh (1 * aPos); let sh := Real.sinh (1 * aPos)
      let b₀ := cw * cu * ch - sw * su * sh
      let b₁ := ch * su * ((aNeg * a₁ - aPos * a₂₃) * cw - (aPos * a₁ + aNeg * a₂₃) * sw) +
        sh * cu * ((aPos * a₁ + aNeg * a₂₃) * cw + (aNeg * a₁ - aPos * a₂₃) * sw)
      let b₂ := sgn * ch * su *
          ((sgn * aNeg * a₂ + aPos * a₁₃) * cw + (-sgn * aPos * a₂ + aNeg * a₁₃) * sw) +
        sh * cu * ((aPos * a₂ - sgn * aNeg * a₁₃) * cw + (aNeg * a₂ + sgn * aPos * a₁₃) * sw)
      let b₃ := ch * su *
          ((aNeg * a₃ - sgn * aPos * a₁₂) * cw - sgn * (sgn * aPos * a₃ + aNeg * a₁₂) * sw) +
        sh * cu * ((aPos * a₃ + sgn * aNeg * a₁₂) * cw + (aNeg * a₃ - sgn * aPos * a₁₂) * sw)
      let b₁₂ := ch * su *
          ((sgn * aPos * a₃ + aNeg * a₁₂) * cw + sgn * (aNeg * a₃ - sgn * aPos * a₁₂) * sw) +
        sh * cu * ((-sgn * aNeg * a₃ + aPos * a₁₂) * cw + (sgn * aPos * a₃ + aNeg * a₁₂) * sw)
      let b₁₃ := -sgn * ch * su *
          ((aPos * a₂ - sgn * aNeg * a₁₃) * cw + (aNeg * a₂ + sgn * aPos * a₁₃) * sw) +
        sh * cu * ((sgn * aNeg * a₂ + aPos * a₁₃) * cw + (-sgn * aPos * a₂ + aNeg * a₁₃) * sw)
      let b₂₃ := ch * su * ((aPos * a₁ + aNeg * a₂₃) * cw + (aNeg * a₁ - aPos * a₂₃) * sw) +
        sh * cu * ((-aNeg * a₁ + aPos * a₂₃) * cw + (aPos * a₁ + aNeg * a₂₃) * sw)
      let b₁₂₃ := sw * cu * ch + cw * su * sh
      mkMV p q hpq (e₀ * b₀) (e₀ * (b₁ / normC)) (e₀ * (b₂ / normC)) (e₀ * (b₃ / normC))
        (e₀ * (b₁₂ / normC)) (e₀ * (b₁₃ / normC)) (e₀ * (b₂₃ / normC)) (e₀ * b₁₂₃) := by
  unfold expCl3012Coeffs expCl3012Ray; rfl

private lemma hasDerivAt_expCl3012Ray (p q : ℕ) (hpq : p + q = 3) (sgn : ℝ)
    (hcase : (p = 3 ∧ q = 0 ∧ sgn = 1) ∨ (p = 1 ∧ q = 2 ∧ sgn = -1))
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ aPos aNeg normC : ℝ) (hnc : normC ≠ 0)
    (ha_sub : aPos ^ 2 - aNeg ^ 2 = expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃)
    (ha_prod : 2 * aPos * aNeg = expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃)
    (ha_sum : aPos ^ 2 + aNeg ^ 2 = normC) (t : ℝ) :
    HasDerivAt (expCl3012Ray p q hpq sgn a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ aPos aNeg normC)
      (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ *
        expCl3012Ray p q hpq sgn a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ aPos aNeg normC t) t := by
  have dcomp {f f' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u) (c : ℝ) :
      HasDerivAt (fun x => f (x * c)) (f' (t * c) * c) t := by
    have hmul : HasDerivAt (fun x : ℝ => x * c) (1 * c) t := (hasDerivAt_id t).mul_const c
    have hcomp : HasDerivAt (f ∘ fun x : ℝ => x * c) (f' (t * c) * (1 * c)) t :=
      (hf (t * c)).comp t hmul
    rw [one_mul] at hcomp
    exact hcomp
  have he₀ := dcomp Real.hasDerivAt_exp a₀
  have hcosu := dcomp Real.hasDerivAt_cos aNeg; have hsinu := dcomp Real.hasDerivAt_sin aNeg
  have hcoshv := dcomp Real.hasDerivAt_cosh aPos; have hsinhv := dcomp Real.hasDerivAt_sinh aPos
  have hcosw := dcomp Real.hasDerivAt_cos a₁₂₃; have hsinw := dcomp Real.hasDerivAt_sin a₁₂₃
  have h0 := he₀.mul (((hcosw.mul hcosu).mul hcoshv).sub ((hsinw.mul hsinu).mul hsinhv))
  have h1 := he₀.mul (((((hcoshv.mul hsinu).mul ((hcosw.const_mul (aNeg * a₁ - aPos * a₂₃)).sub
    (hsinw.const_mul (aPos * a₁ + aNeg * a₂₃)))).add ((hsinhv.mul hcosu).mul
    ((hcosw.const_mul (aPos * a₁ + aNeg * a₂₃)).add
      (hsinw.const_mul (aNeg * a₁ - aPos * a₂₃)))))).div_const normC)
  have h2 := he₀.mul ((((((hcoshv.const_mul sgn).mul hsinu).mul
    ((hcosw.const_mul (sgn * aNeg * a₂ + aPos * a₁₃)).add
      (hsinw.const_mul (-sgn * aPos * a₂ + aNeg * a₁₃)))).add ((hsinhv.mul hcosu).mul
    ((hcosw.const_mul (aPos * a₂ - sgn * aNeg * a₁₃)).add
      (hsinw.const_mul (aNeg * a₂ + sgn * aPos * a₁₃)))))).div_const normC)
  have h3 := he₀.mul (((((hcoshv.mul hsinu).mul
    ((hcosw.const_mul (aNeg * a₃ - sgn * aPos * a₁₂)).sub
      ((hsinw.const_mul (sgn * aPos * a₃ + aNeg * a₁₂)).const_mul sgn))).add
    ((hsinhv.mul hcosu).mul ((hcosw.const_mul (aPos * a₃ + sgn * aNeg * a₁₂)).add
      (hsinw.const_mul (aNeg * a₃ - sgn * aPos * a₁₂)))))).div_const normC)
  have h12 := he₀.mul (((((hcoshv.mul hsinu).mul
    ((hcosw.const_mul (sgn * aPos * a₃ + aNeg * a₁₂)).add
      ((hsinw.const_mul (aNeg * a₃ - sgn * aPos * a₁₂)).const_mul sgn))).add
    ((hsinhv.mul hcosu).mul ((hcosw.const_mul (-sgn * aNeg * a₃ + aPos * a₁₂)).add
      (hsinw.const_mul (sgn * aPos * a₃ + aNeg * a₁₂)))))).div_const normC)
  have h13 := he₀.mul ((((((hcoshv.const_mul (-sgn)).mul hsinu).mul
    ((hcosw.const_mul (aPos * a₂ - sgn * aNeg * a₁₃)).add
      (hsinw.const_mul (aNeg * a₂ + sgn * aPos * a₁₃)))).add ((hsinhv.mul hcosu).mul
    ((hcosw.const_mul (sgn * aNeg * a₂ + aPos * a₁₃)).add
      (hsinw.const_mul (-sgn * aPos * a₂ + aNeg * a₁₃)))))).div_const normC)
  have h23 := he₀.mul (((((hcoshv.mul hsinu).mul ((hcosw.const_mul (aPos * a₁ + aNeg * a₂₃)).add
    (hsinw.const_mul (aNeg * a₁ - aPos * a₂₃)))).add ((hsinhv.mul hcosu).mul
    ((hcosw.const_mul (-aNeg * a₁ + aPos * a₂₃)).add
      (hsinw.const_mul (aPos * a₁ + aNeg * a₂₃)))))).div_const normC)
  have h123 := he₀.mul (((hsinw.mul hcosu).mul hcoshv).add ((hcosw.mul hsinu).mul hsinhv))
  convert hasDerivAt_mkMV p q hpq h0 h1 h2 h3 h12 h13 h23 h123 using 1
  · funext u; simp only [expCl3012Ray, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; congr 1 <;> ring
  · unfold expCl3012Ray; rw [mkMV_mul]
    dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    have hS : aPos ^ 2 - aNeg ^ 2 =
        a₁ ^ 2 + sgn * a₂ ^ 2 + sgn * a₃ ^ 2 - sgn * a₁₂ ^ 2 - sgn * a₁₃ ^ 2 - a₂₃ ^ 2 :=
      ha_sub.trans (expCl3012AS_def sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃)
    have hI : 2 * aPos * aNeg = 2 * (a₃ * a₁₂ - a₂ * a₁₃ + a₁ * a₂₃) :=
      ha_prod.trans (expCl3012AI_def a₁ a₂ a₃ a₁₂ a₁₃ a₂₃)
    set cw := Real.cos (t * a₁₂₃); set sw := Real.sin (t * a₁₂₃)
    set cu := Real.cos (t * aNeg); set su := Real.sin (t * aNeg)
    set chv := Real.cosh (t * aPos); set shv := Real.sinh (t * aPos)
    let p₁ := cw * su * chv; let p₂ := sw * su * chv
    let p₃ := cw * cu * shv; let p₄ := sw * cu * shv
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp only [sigWeight_30, sigWeight_12]
    · congr 1 <;> (field_simp [hnc]; rw [← ha_sum])
      · linear_combination (-aNeg * p₁ + aPos * p₂ - aPos * p₃ - aNeg * p₄) * hS +
          (aPos * p₁ + aNeg * p₂ - aNeg * p₃ + aPos * p₄) * hI
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · linear_combination (-aPos * p₁ - aNeg * p₂ + aNeg * p₃ - aPos * p₄) * hS +
          (-aNeg * p₁ + aPos * p₂ - aPos * p₃ - aNeg * p₄) * hI
    · congr 1 <;> (field_simp [hnc]; rw [← ha_sum])
      · linear_combination (-aNeg * p₁ + aPos * p₂ - aPos * p₃ - aNeg * p₄) * hS +
          (aPos * p₁ + aNeg * p₂ - aNeg * p₃ + aPos * p₄) * hI
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · linear_combination (-aPos * p₁ - aNeg * p₂ + aNeg * p₃ - aPos * p₄) * hS +
          (-aNeg * p₁ + aPos * p₂ - aPos * p₃ - aNeg * p₄) * hI

private theorem exp_cl3012_of_normC_ne_zero (p q : ℕ) (hpq : p + q = 3) (sgn : ℝ)
    (hcase : (p = 3 ∧ q = 0 ∧ sgn = 1) ∨ (p = 1 ∧ q = 2 ∧ sgn = -1))
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (hnc : expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ≠ 0) :
    NormedSpace.exp (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      expCl3012Coeffs p q hpq sgn a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ :=
  (eq_exp_of_hasDerivAt _ (expCl3012Ray p q hpq sgn a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ _ _ _)
    (by simp [expCl3012Ray, mkMV_one])
    (hasDerivAt_expCl3012Ray p q hpq sgn hcase a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ _ _ _ hnc
      (expCl3012_aPos_sq_sub_aNeg_sq sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃)
      (expCl3012_two_aPos_mul_aNeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃)
      (expCl3012_aPos_sq_add_aNeg_sq sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃))).2.symm

/-- **Theorem 4.1 (`Cl(3, 0)`)**: closed-form exponential of a general multivector in
`CliffordAlgebra (realCliffordForm 3 0)` when `|c| ≠ 0` (`Eq. (4.1)`, upper signs). -/
theorem exp_cl30 (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (hnc : expCl3012NormC 1 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ≠ 0) :
    NormedSpace.exp (mkMV 3 0 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      expCl3012Coeffs 3 0 rfl 1 a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ :=
  exp_cl3012_of_normC_ne_zero 3 0 rfl 1 (Or.inl ⟨rfl, rfl, rfl⟩)
    a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ hnc

/-- **Theorem 4.1 (`Cl(1, 2)`)**: closed-form exponential of a general multivector in
`CliffordAlgebra (realCliffordForm 1 2)` when `|c| ≠ 0` (`Eq. (4.1)`, lower signs). -/
theorem exp_cl12 (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (hnc : expCl3012NormC (-1) a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ≠ 0) :
    NormedSpace.exp (mkMV 1 2 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      expCl3012Coeffs 1 2 rfl (-1) a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ :=
  exp_cl3012_of_normC_ne_zero 1 2 rfl (-1) (Or.inr ⟨rfl, rfl, rfl⟩)
    a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ hnc

/-! ### 3. Special Cases, Center Norm, and Nilpotent Counterexample for `|c| = 0` -/

/-- Square of the vector-plus-bivector part `(v + B)^2 = a_S + a_I I` in `Cl(3, 0)` (`sgn = 1`)
and `Cl(1, 2)` (`sgn = -1`). -/
theorem cl3012_vec_biv_sq (p q : ℕ) (hpq : p + q = 3) (sgn : ℝ)
    (hcase : (p = 3 ∧ q = 0 ∧ sgn = 1) ∨ (p = 1 ∧ q = 2 ∧ sgn = -1))
    (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    mkMV p q hpq 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0 * mkMV p q hpq 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0 =
      algebraMap ℝ _ (expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) +
        expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI p q hpq := by
  rw [mkMV_mul, show algebraMap ℝ _ (expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) +
      expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI p q hpq =
      mkMV p q hpq (expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) 0 0 0 0 0 0
        (expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) by simp [mkMV_def],
    expCl3012AS_def, expCl3012AI_def]
  apply ext_mv p q hpq <;>
    simp only [coeff₀_mkMV, coeff₁_mkMV, coeff₂_mkMV, coeff₃_mkMV,
      coeff₁₂_mkMV, coeff₁₃_mkMV, coeff₂₃_mkMV, coeff₁₂₃_mkMV] <;>
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (try simp only [sigWeight_30, sigWeight_12]) <;> ring

/-- Multivector determinant of the vector-plus-bivector part `Det(v + B) = a_S^2 + a_I^2 =
(a₊^2 + a₋^2)^2` in `Cl(3, 0)` (`sgn = 1`) and `Cl(1, 2)` (`sgn = -1`) (repaired `Eq. (4.3)`). -/
theorem cl3012_det_vec_biv (p q : ℕ) (hpq : p + q = 3) (sgn : ℝ)
    (hcase : (p = 3 ∧ q = 0 ∧ sgn = 1) ∨ (p = 1 ∧ q = 2 ∧ sgn = -1))
    (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    mvDetReal (mkMV p q hpq 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0) =
      expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 + expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 ∧
    expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 + expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 =
      (expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 +
        expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2) ^ 2 := by
  refine ⟨?_, by rw [expCl3012_aPos_sq_add_aNeg_sq, expCl3012NormC_sq]⟩
  rw [mvDetReal_mkMV, expCl3012AS_def, expCl3012AI_def]
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [sigWeight_30, sigWeight_12] <;> ring

/-- Norm identity `c * c̃ = a_S^2 + a_I^2` and determinant `Det(c) = (a_S^2 + a_I^2)^2` for
`c = a_S + a_I I` in `Cl(3, 0)` and `Cl(1, 2)` (`Eq. (4.4)`). -/
theorem cl3012_c_mul_rev_c (p q : ℕ) (hpq : p + q = 3)
    (hcase : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2)) (aS aI : ℝ) :
    let c := algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) aS +
      aI • pseudoscalarI p q hpq
    c * reversion c = algebraMap ℝ _ (aS ^ 2 + aI ^ 2) ∧
      mvDetReal c = (aS ^ 2 + aI ^ 2) ^ 2 := by
  dsimp only
  have hc : algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) aS +
      aI • pseudoscalarI p q hpq = mkMV p q hpq aS 0 0 0 0 0 0 aI := by
    rw [mkMV_def]
    simp only [zero_smul, add_zero]
  refine ⟨?_, ?_⟩
  · rw [hc, reversion_mkMV, mkMV_mul, show algebraMap ℝ
        (CliffordAlgebra (realCliffordForm p q)) (aS ^ 2 + aI ^ 2) =
        mkMV p q hpq (aS ^ 2 + aI ^ 2) 0 0 0 0 0 0 0 by simp [mkMV_def]]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [sigWeight_30, sigWeight_12] <;> congr 1 <;> ring
  · rw [hc, mvDetReal_mkMV]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [sigWeight_30, sigWeight_12] <;> ring

/-- Both `±(a₊ + a₋ I)` square to `a_S + a_I I` in `Cl(3, 0)` and `Cl(1, 2)`. -/
theorem cl3012_aPos_aNeg_sq (p q : ℕ) (hpq : p + q = 3)
    (hcase : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2))
    (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ε : ℝ) (hε : ε ^ 2 = 1) :
    (ε • (expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • (1 : CliffordAlgebra (realCliffordForm p q)) +
        expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI p q hpq)) *
      (ε • (expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • (1 : CliffordAlgebra (realCliffordForm p q)) +
        expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI p q hpq)) =
      expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • (1 : CliffordAlgebra (realCliffordForm p q)) +
        expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI p q hpq := by
  set aPos := expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  set aNeg := expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  rw [show aPos • (1 : CliffordAlgebra (realCliffordForm p q)) + aNeg • pseudoscalarI p q hpq =
      mkMV p q hpq aPos 0 0 0 0 0 0 aNeg by simp [mkMV_def, Algebra.algebraMap_eq_smul_one],
    show expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • (1 : CliffordAlgebra (realCliffordForm p q)) +
      expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI p q hpq =
      mkMV p q hpq (expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) 0 0 0 0 0 0
        (expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) by simp [mkMV_def, Algebra.algebraMap_eq_smul_one],
    smul_mul_smul_comm, mkMV_mul, mkMV_smul]
  have hsub := expCl3012_aPos_sq_sub_aNeg_sq sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  have hprod := expCl3012_two_aPos_mul_aNeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  apply ext_mv p q hpq
  · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [coeff₀_mkMV, sigWeight_30, sigWeight_12] <;>
      · ring_nf; rw [← mul_sub, hε, one_mul, hsub]
  case h₁₂₃ =>
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [coeff₁₂₃_mkMV, sigWeight_30, sigWeight_12] <;>
      · ring_nf; rw [show ε ^ 2 * aPos * aNeg * 2 = ε ^ 2 * (2 * aPos * aNeg) by ring,
          hε, one_mul, hprod]
  all_goals simp

/-- Isolated square roots `±((a_S + |c|) + a_I I) / (√2 √(a_S + |c|)) = ±(a₊ + a₋ I)` of
`c = a_S + a_I I` (`Eq. (4.4)`). -/
theorem cl3012_center_sqrt (p q : ℕ) (hpq : p + q = 3)
    (hcase : (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2))
    (sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ε : ℝ) (hε : ε ^ 2 = 1)
    (hpos : 0 < expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ +
      expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) :
    ε • ((Real.sqrt 2 * Real.sqrt (expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ +
          expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃))⁻¹ •
        ((expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ + expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) •
            (1 : CliffordAlgebra (realCliffordForm p q)) +
          expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI p q hpq)) =
      ε • (expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • (1 : CliffordAlgebra (realCliffordForm p q)) +
          expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI p q hpq) ∧
    (ε • (expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • (1 : CliffordAlgebra (realCliffordForm p q)) +
        expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI p q hpq)) *
      (ε • (expCl3012APos sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • (1 : CliffordAlgebra (realCliffordForm p q)) +
        expCl3012ANeg sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI p q hpq)) =
      expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • (1 : CliffordAlgebra (realCliffordForm p q)) +
        expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI p q hpq := by
  refine ⟨?_, cl3012_aPos_aNeg_sq p q hpq hcase sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ε hε⟩
  congr 1
  rw [expCl3012_aPos_eq_of_aS_add_normC_pos hpos, expCl3012_aNeg_eq_of_aS_add_normC_pos hpos,
    smul_add, smul_smul, smul_smul]
  set r := expCl3012AS sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ + expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  have hs1 : Real.sqrt r ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hpos.le
  congr 1
  · congr 1; field_simp [hs1, hs2]; linarith [hsq]
  · congr 1; field_simp [hs1, hs2]

/-- Degenerate `|c| = 0` (`a_S = a_I = 0`) formula in `Cl(3, 0)` and `Cl(1, 2)`: the vector-plus-
bivector part `v + B` is nilpotent (`(v + B)^2 = 0`), and
`exp A = e^{a₀} • ((cos a₁₂₃ + sin a₁₂₃ I) * (1 + v + B))`. -/
theorem exp_cl3012_of_normC_eq_zero (p q : ℕ) (hpq : p + q = 3) (sgn : ℝ)
    (hcase : (p = 3 ∧ q = 0 ∧ sgn = 1) ∨ (p = 1 ∧ q = 2 ∧ sgn = -1))
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (hnc : expCl3012NormC sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0) :
    let vB := mkMV p q hpq 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0
    vB * vB = 0 ∧
    NormedSpace.exp (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      Real.exp a₀ • ((Real.cos a₁₂₃ • (1 : CliffordAlgebra (realCliffordForm p q)) +
            Real.sin a₁₂₃ • pseudoscalarI p q hpq) * (1 + vB)) := by
  intro vB
  obtain ⟨haS, haI⟩ := (expCl3012_normC_eq_zero_iff sgn a₁ a₂ a₃ a₁₂ a₁₃ a₂₃).mp hnc
  have hvB_sq : vB * vB = 0 := by
    have hsq := cl3012_vec_biv_sq p q hpq sgn hcase a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
    change vB * vB = _ at hsq; rw [hsq, haS, haI]; simp
  refine ⟨hvB_sq, ?_⟩
  let A := mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃
  let γ : ℝ → CliffordAlgebra (realCliffordForm p q) := fun t =>
    Real.exp (t * a₀) • ((Real.cos (t * a₁₂₃) • (1 : CliffordAlgebra (realCliffordForm p q)) +
        Real.sin (t * a₁₂₃) • pseudoscalarI p q hpq) * (1 + t • vB))
  have hI_sq : pseudoscalarI p q hpq * pseudoscalarI p q hpq = -1 := by
    rw [pseudoscalarI_sq]; rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [sigWeight_30, sigWeight_12]
  have hderiv : ∀ t : ℝ, HasDerivAt γ (A * γ t) t := by
    intro t
    have he₀ : HasDerivAt (fun u => Real.exp (u * a₀)) (Real.exp (t * a₀) * a₀) t := by
      simpa using ((hasDerivAt_id t).mul_const a₀).exp
    have hcos : HasDerivAt (fun u => Real.cos (u * a₁₂₃)) (-Real.sin (t * a₁₂₃) * a₁₂₃) t := by
      simpa using ((hasDerivAt_id t).mul_const a₁₂₃).cos
    have hsin : HasDerivAt (fun u => Real.sin (u * a₁₂₃)) (Real.cos (t * a₁₂₃) * a₁₂₃) t := by
      simpa using ((hasDerivAt_id t).mul_const a₁₂₃).sin
    convert he₀.smul (((hcos.smul_const (1 : CliffordAlgebra (realCliffordForm p q))).add
      (hsin.smul_const (pseudoscalarI p q hpq))).mul
      (((hasDerivAt_id t).smul_const vB).const_add
        (1 : CliffordAlgebra (realCliffordForm p q)))) using 1
    · rfl
    · dsimp only [γ, Pi.add_apply, id_eq]
      have hA_split : A = a₀ • (1 : CliffordAlgebra (realCliffordForm p q)) +
          a₁₂₃ • pseudoscalarI p q hpq + vB := by
        simp only [A, vB, mkMV_def, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]; abel_nf
      have hvB_mul : vB * (1 + t • vB) = vB := by
        rw [mul_add, mul_one, mul_smul_comm, hvB_sq, smul_zero, add_zero]
      have hI_rot : (a₁₂₃ • pseudoscalarI p q hpq) *
          (Real.cos (t * a₁₂₃) • (1 : CliffordAlgebra (realCliffordForm p q)) +
            Real.sin (t * a₁₂₃) • pseudoscalarI p q hpq) =
          (-Real.sin (t * a₁₂₃) * a₁₂₃) • (1 : CliffordAlgebra (realCliffordForm p q)) +
            (Real.cos (t * a₁₂₃) * a₁₂₃) • pseudoscalarI p q hpq := by
        simp only [mul_add, smul_mul_smul_comm, mul_one, hI_sq, smul_neg]; module
      have hvB_comm_rot : vB *
          (Real.cos (t * a₁₂₃) • (1 : CliffordAlgebra (realCliffordForm p q)) +
            Real.sin (t * a₁₂₃) • pseudoscalarI p q hpq) =
          (Real.cos (t * a₁₂₃) • (1 : CliffordAlgebra (realCliffordForm p q)) +
            Real.sin (t * a₁₂₃) • pseudoscalarI p q hpq) * vB := by
        rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
          mul_smul_comm, smul_mul_assoc, (pseudoscalarI_commute p q hpq vB).eq]
      rw [hA_split, add_mul, add_mul, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, one_mul, ← mul_assoc, hI_rot, ← mul_assoc, hvB_comm_rot, mul_assoc,
        hvB_mul, one_smul, smul_add, smul_smul]
      simp only [mul_comm (Real.exp (t * a₀)) a₀]
      module
  have h1 := (eq_exp_of_hasDerivAt A γ (by simp [γ]) hderiv).2
  dsimp only [γ, A] at h1; simpa using h1.symm

/-- Counterexample in `Cl(3, 0)` showing that `|c| = 0` does not force the vector and bivector
coefficients of `exp(A)` to vanish: for `A = e₁ + e₁₂`, we have `|c| = 0` and
`exp(A) = 1 + e₁ + e₁₂`, so `coeff₁ (exp A) = 1 ≠ 0` and `coeff₁₂ (exp A) = 1 ≠ 0`. -/
theorem cl30_normC_eq_zero_counterexample :
    expCl3012NormC 1 1 0 0 1 0 0 = 0 ∧
    coeff₁ 3 0 rfl (NormedSpace.exp (e₁ 3 0 rfl + e₁₂ 3 0 rfl)) ≠ 0 ∧
    coeff₁₂ 3 0 rfl (NormedSpace.exp (e₁ 3 0 rfl + e₁₂ 3 0 rfl)) ≠ 0 := by
  have hnc : expCl3012NormC 1 1 0 0 1 0 0 = 0 := by
    rw [expCl3012NormC_def, expCl3012AS_def, expCl3012AI_def]; norm_num
  have hA : e₁ 3 0 rfl + e₁₂ 3 0 rfl = mkMV 3 0 rfl 0 1 0 0 1 0 0 0 := by simp [mkMV_def]
  have hexp := (exp_cl3012_of_normC_eq_zero 3 0 rfl 1 (Or.inl ⟨rfl, rfl, rfl⟩)
    0 1 0 0 1 0 0 0 hnc).2
  rw [← hA] at hexp
  have hexp_simpl : NormedSpace.exp (e₁ 3 0 rfl + e₁₂ 3 0 rfl) =
      mkMV 3 0 rfl 1 1 0 0 1 0 0 0 := by
    rw [hexp, hA, Real.exp_zero, Real.cos_zero, Real.sin_zero]
    simp only [one_smul, zero_smul, add_zero, one_mul, mkMV_def, map_one, map_zero]; abel
  refine ⟨hnc, ?_, ?_⟩
  · rw [hexp_simpl, coeff₁_mkMV]; norm_num
  · rw [hexp_simpl, coeff₁₂_mkMV]; norm_num

end Papers.arxiv_2104_01905
