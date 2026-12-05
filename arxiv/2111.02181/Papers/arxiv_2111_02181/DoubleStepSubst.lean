module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Kn\"odel walks in a
   B\"ohm-Hornik environment", arXiv:2111.02181, https://arxiv.org/abs/2111.02181. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02181.DoubleStepKernel
public import PaperLib.Combinatorics.Analytic.LagrangeInversion
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Knödel Walks in a Böhm–Hornik Environment: Joukowsky Substitution and Odd Steps

This module formalizes the rational substitution `z(v)`, Lagrange/Cauchy `[z^N]` extraction,
odd-step transfer formulas, and Section 3 errata counterexamples for Helmut Prodinger's
*Knödel walks in a Böhm–Hornik environment* under standard Lean axioms.

## Main declarations

* `zSubst`, `zSubstDenomSeries`, `zSubstSeries`: the Joukowsky-type rational substitution
  `z = v / ((α + v * (1 - α)) * ((1 - α) + v * α))` in analytic (`ℝ`) and formal (`ℝ⟦X⟧`) forms.
* `evenUpperEval_zSubst_zero`, `evenLowerEval_zSubst_zero`, `evenBivarF_zSubst`,
  `evenBivarG_zSubst`, `evenLowerEval_zSubst`, `evenUpperEval_zSubst_of_pos`: rationalized
  closed forms for `f₀`, `g₀`, `F`, `G`, `[u^j] G`, and repaired `[u^j] F` (`1 ≤ j`).
* `coeff_subst_zSubstSeries`: repaired Lagrange/Cauchy `[z^N]` coefficient extraction identity
  for `1 ≤ N` with exponent `N - 1`.
* `reachProb_odd_upper_add_one`, `reachProb_odd_lower_two_mul`, `reachProb_odd_extraP`: exact
  odd-step reachability laws in terms of step `2 * m`.
* `erratum_coeff_upper_even_zero_ne`, `erratum_coeff_upper_even_one_zSubst_ne`,
  `erratum_cauchy_extract_N_eq_one_ne`: counterexamples for typographical discrepancies in
  `main.tex` lines 744–749, 778–781, and 791.

## Source correspondence

* Substitution `z(v)`, rationalized `F, G, f₀, g₀, [u^j]`, Lagrange/Cauchy `[z^N]` extraction:
  Section 3, `main.tex`, lines 754–792.
* Walks with an odd number of steps: Section 3, `main.tex`,
  lines 794–808.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2111_02181

/-! ### 4. Joukowsky-type substitution `z(v)`, rationalized functions, and Lagrange/Cauchy -/

/-- Joukowsky-type rational substitution `z(v) = v / ((α + v * (1 - α)) * ((1 - α) + v * α))`
(`main.tex` line 758). -/
noncomputable def zSubst (α v : ℝ) : ℝ := v / ((α + v * (1 - α)) * ((1 - α) + v * α))

/-- Explicit definition of `zSubst`. -/
theorem zSubst_def (α v : ℝ) :
    zSubst α v = v / ((α + v * (1 - α)) * ((1 - α) + v * α)) := by rfl

/-- Expanded denominator identity for `zSubst` (`main.tex` line 758). -/
theorem zSubst_eq_expanded (α v : ℝ) :
    zSubst α v = v / (α * (1 - α) + (α ^ 2 + (1 - α) ^ 2) * v + α * (1 - α) * v ^ 2) := by
  rw [zSubst_def]
  congr 1
  ring

/-- At `v = 0`, `zSubst α 0 = 0`. -/
@[simp, grind =] theorem zSubst_zero (α : ℝ) : zSubst α 0 = 0 := by simp [zSubst_def]

/-- `1 - zSubst α v` factored identity showing positivity for `0 < α < 1` and `|v| < 1`. -/
theorem one_sub_zSubst {α v : ℝ} (hden : (α + v * (1 - α)) * ((1 - α) + v * α) ≠ 0) :
    1 - zSubst α v = α * (1 - α) * (1 - v) ^ 2 / ((α + v * (1 - α)) * ((1 - α) + v * α)) := by
  rw [zSubst_def, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
  ring

/-- `1 + zSubst α v` factored identity. -/
theorem one_add_zSubst {α v : ℝ} (hden : (α + v * (1 - α)) * ((1 - α) + v * α) ≠ 0) :
    1 + zSubst α v =
      (α * (1 - α) * (1 + v) ^ 2 + ((2 * α - 1) ^ 2 + 1) * v) /
        ((α + v * (1 - α)) * ((1 - α) + v * α)) := by
  rw [zSubst_def, eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
  ring

/-- For `0 < α < 1` and `0 ≤ v < 1`, the denominator of `zSubst α v` is positive and
`0 ≤ zSubst α v < 1`. -/
theorem zSubst_nonneg_and_lt_one {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 ≤ v)
    (hv1 : v < 1) :
    0 < (α + v * (1 - α)) * ((1 - α) + v * α) ∧ 0 ≤ zSubst α v ∧ zSubst α v < 1 := by
  have h1 : 0 < α + v * (1 - α) :=
    add_pos_of_pos_of_nonneg hα0 (mul_nonneg hv0 (sub_nonneg.mpr hα1.le))
  have h2 : 0 < (1 - α) + v * α :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hα1) (mul_nonneg hv0 hα0.le)
  have hden : 0 < (α + v * (1 - α)) * ((1 - α) + v * α) := mul_pos h1 h2
  have hz0 : 0 ≤ zSubst α v := div_nonneg hv0 hden.le
  have hsub : 0 < 1 - zSubst α v := by
    rw [one_sub_zSubst hden.ne']
    exact div_pos (mul_pos (mul_pos hα0 (sub_pos.mpr hα1)) (sq_pos_of_pos (sub_pos.mpr hv1))) hden
  exact ⟨hden, hz0, by linarith⟩

/-- For `0 < α < 1` and `0 < v < 1`, `0 < zSubst α v` and `zSubst α v < 1`. -/
theorem zSubst_pos_and_lt_one {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    0 < zSubst α v ∧ zSubst α v < 1 := by
  obtain ⟨hden, _, hlt⟩ := zSubst_nonneg_and_lt_one hα0 hα1 hv0.le hv1
  exact ⟨div_pos hv0 hden, hlt⟩

/-- Radicand identity under `z = zSubst α v`:
`r2Radicand α (zSubst α v) = ((1 - v^2) * α * (1 - α) / ...)^2`. -/
theorem r2Radicand_zSubst {α v : ℝ} (hden : (α + v * (1 - α)) * ((1 - α) + v * α) ≠ 0) :
    r2Radicand α (zSubst α v) =
      (α * (1 - α) * (1 - v ^ 2) / ((α + v * (1 - α)) * ((1 - α) + v * α))) ^ 2 := by
  have h1 : α + v * (1 - α) ≠ 0 := left_ne_zero_of_mul hden
  have h2 : (1 - α) + v * α ≠ 0 := right_ne_zero_of_mul hden
  rw [r2Radicand_def, zSubst_def]
  field_simp [h1, h2]
  ring

/-- `1 - z * (α^2 + (1 - α)^2)` under `z = zSubst α v`. -/
theorem one_sub_sum_sq_zSubst {α v : ℝ} (hden : (α + v * (1 - α)) * ((1 - α) + v * α) ≠ 0) :
    1 - zSubst α v * α ^ 2 - zSubst α v * (1 - α) ^ 2 =
      α * (1 - α) * (1 + v ^ 2) / ((α + v * (1 - α)) * ((1 - α) + v * α)) := by
  rw [zSubst_def, eq_div_iff hden]
  calc
    (1 - v / ((α + v * (1 - α)) * ((1 - α) + v * α)) * α ^ 2 -
        v / ((α + v * (1 - α)) * ((1 - α) + v * α)) * (1 - α) ^ 2) *
      ((α + v * (1 - α)) * ((1 - α) + v * α))
      = (α + v * (1 - α)) * ((1 - α) + v * α) -
          (v / ((α + v * (1 - α)) * ((1 - α) + v * α)) *
            ((α + v * (1 - α)) * ((1 - α) + v * α))) * (α ^ 2 + (1 - α) ^ 2) := by ring
    _ = (α + v * (1 - α)) * ((1 - α) + v * α) - v * (α ^ 2 + (1 - α) ^ 2) := by
        rw [div_mul_cancel₀ _ hden]
    _ = α * (1 - α) * (1 + v ^ 2) := by ring

/-- For `0 < α < 1` and `|v| < 1` whenever the `zSubst` denominator is positive,
`r2Smooth α (zSubst α v) = v`. -/
theorem r2Smooth_zSubst_of_pos {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv : |v| < 1)
    (hden : 0 < (α + v * (1 - α)) * ((1 - α) + v * α)) :
    r2Smooth α (zSubst α v) = v := by
  have h1mv : 0 < α * (1 - α) * (1 - v ^ 2) :=
    mul_pos (mul_pos hα0 (sub_pos.mpr hα1)) (by nlinarith [abs_lt.mp hv])
  have hsqrt : Real.sqrt (r2Radicand α (zSubst α v)) =
      α * (1 - α) * (1 - v ^ 2) / ((α + v * (1 - α)) * ((1 - α) + v * α)) := by
    rw [r2Radicand_zSubst hden.ne', Real.sqrt_sq (div_nonneg h1mv.le hden.le)]
  rw [r2Smooth_def, hsqrt, one_sub_sum_sq_zSubst hden.ne', zSubst_def]
  set D := (α + v * (1 - α)) * ((1 - α) + v * α)
  have hsum_pos : 0 < α * (1 - α) * (1 + v ^ 2) + α * (1 - α) * (1 - v ^ 2) := by
    have : α * (1 - α) * (1 + v ^ 2) + α * (1 - α) * (1 - v ^ 2) = 2 * α * (1 - α) := by ring
    rw [this]; positivity
  have hden2 : (α * (1 - α) * (1 + v ^ 2) / D + α * (1 - α) * (1 - v ^ 2) / D) ≠ 0 := by
    rw [← add_div]; exact div_ne_zero hsum_pos.ne' hden.ne'
  rw [div_eq_iff hden2]
  calc
    2 * (v / D) * α * (1 - α) = (2 * α * (1 - α) * v) / D := by ring
    _ = v * ((2 * α * (1 - α)) / D) := by ring
    _ = v * (α * (1 - α) * (1 + v ^ 2) / D + α * (1 - α) * (1 - v ^ 2) / D) := by
        rw [← add_div]; congr 2; ring

/-- For `0 < α < 1` and `0 ≤ v < 1`, `r2Smooth α (zSubst α v) = v`. -/
theorem r2Smooth_zSubst {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    r2Smooth α (zSubst α v) = v := by
  have hden := (zSubst_nonneg_and_lt_one hα0 hα1 hv0 hv1).1
  exact r2Smooth_zSubst_of_pos hα0 hα1 (abs_lt.mpr ⟨by linarith, hv1⟩) hden

/-- For `0 < α < 1` and `0 < v < 1`, `r2Root α (zSubst α v) = v` (`main.tex` line 761). -/
theorem r2Root_zSubst {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    r2Root α (zSubst α v) = v := by
  obtain ⟨hz0, hz1⟩ := zSubst_pos_and_lt_one hα0 hα1 hv0 hv1
  have hz : |zSubst α v| < 1 := abs_lt.mpr ⟨by linarith, hz1⟩
  rw [← r2Smooth_eq_r2Root hα0 hα1 hz hz0.ne']
  exact r2Smooth_zSubst hα0 hα1 hv0.le hv1

private theorem zSubst_denom_ne_zero_of_nonneg {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 ≤ v)
    (hv1 : v < 1) : (α + v * (1 - α)) * ((1 - α) + v * α) ≠ 0 :=
  (zSubst_nonneg_and_lt_one hα0 hα1 hv0 hv1).1.ne'

private theorem neg_one_add_zSubst_mul_sq_ne_zero {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hv0 : 0 < v) (hv1 : v < 1) : -1 + zSubst α v * α ^ 2 ≠ 0 := by
  obtain ⟨hz0, hz1⟩ := zSubst_pos_and_lt_one hα0 hα1 hv0 hv1
  have hz : |zSubst α v| < 1 := abs_lt.mpr ⟨by linarith, hz1⟩
  have h1 := one_sub_mul_sq_ne_zero hα0.le hα1.le hz
  intro h; exact h1 (by linarith)

private theorem zSubst_pos_setup {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    1 - α ≠ 0 ∧ 1 - v ≠ 0 ∧ v ^ 2 + v + 1 ≠ 0 ∧ 0 < zSubst α v ∧
      |zSubst α v| < 1 ∧ r2Root α (zSubst α v) = v ∧
      (α + v * (1 - α)) * ((1 - α) + v * α) ≠ 0 ∧ -1 + zSubst α v * α ^ 2 ≠ 0 := by
  obtain ⟨hz0, hz1⟩ := zSubst_pos_and_lt_one hα0 hα1 hv0 hv1
  have hz : |zSubst α v| < 1 := abs_lt.mpr ⟨by linarith, hz1⟩
  refine ⟨sub_ne_zero.mpr hα1.ne', sub_ne_zero.mpr hv1.ne', by nlinarith, hz0, hz,
    r2Root_zSubst hα0 hα1 hv0 hv1, zSubst_denom_ne_zero_of_nonneg hα0 hα1 hv0.le hv1,
    neg_one_add_zSubst_mul_sq_ne_zero hα0 hα1 hv0 hv1⟩

private theorem neg_one_add_zSubst_mul_sq_eq {α v : ℝ}
    (hden : (α + v * (1 - α)) * ((1 - α) + v * α) ≠ 0) :
    -1 + zSubst α v * α ^ 2 =
      -(1 - α) * (α + α * v ^ 2 + v * (1 - α)) /
        ((α + v * (1 - α)) * ((1 - α) + v * α)) := by
  rw [zSubst_def, eq_div_iff hden, add_mul, neg_one_mul, mul_right_comm, div_mul_cancel₀ _ hden]
  ring

private theorem neg_one_add_zSubst_mul_lin_eq {α v : ℝ}
    (hden : (α + v * (1 - α)) * ((1 - α) + v * α) ≠ 0) :
    -1 + zSubst α v * α ^ 2 + v * zSubst α v * α * (1 - α) =
      -(1 - α) / ((1 - α) + v * α) := by
  have h1 : (1 - α) + v * α ≠ 0 := right_ne_zero_of_mul hden
  rw [zSubst_def, eq_div_iff h1]
  have heq : (v / ((α + v * (1 - α)) * ((1 - α) + v * α))) * ((1 - α) + v * α) =
      v / (α + v * (1 - α)) := by
    rw [div_mul_eq_mul_div, mul_comm v _,
      show (α + v * (1 - α)) * ((1 - α) + v * α) = ((1 - α) + v * α) * (α + v * (1 - α)) from
        mul_comm _ _,
      mul_div_mul_left _ _ h1]
  calc
    (-1 + v / ((α + v * (1 - α)) * ((1 - α) + v * α)) * α ^ 2 +
        v * (v / ((α + v * (1 - α)) * ((1 - α) + v * α))) * α * (1 - α)) * ((1 - α) + v * α)
      = -((1 - α) + v * α) +
          ((v / ((α + v * (1 - α)) * ((1 - α) + v * α))) * ((1 - α) + v * α)) *
            (α ^ 2 + v * α * (1 - α)) := by ring
    _ = -((1 - α) + v * α) + (v / (α + v * (1 - α))) * (α ^ 2 + v * α * (1 - α)) := by
        rw [heq]
    _ = -((1 - α) + v * α) + v * α * ((α + v * (1 - α)) / (α + v * (1 - α))) := by ring
    _ = -(1 - α) := by
        rw [div_self (left_ne_zero_of_mul hden), mul_one]; ring

/-- Rationalized formula for `evenUpperEval α (zSubst α v) 0` (`main.tex` lines 763–764). -/
theorem evenUpperEval_zSubst_zero {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 ≤ v)
    (hv1 : v < 1) :
    evenUpperEval α (zSubst α v) 0 =
      (v * α + (1 - α)) * (α + v * (1 - α)) / (α * (1 - α) * (1 - v) * (v ^ 2 + v + 1)) := by
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · simp; field_simp [hα0.ne', sub_ne_zero.mpr hα1.ne']
  · obtain ⟨h1a, h1v, hv2, hz0, hz, hr2, hden_z, hneQ⟩ := zSubst_pos_setup hα0 hα1 hv_pos hv1
    have h0 := evenUpperEval_zero_eq_r1Root hα0 hα1 hz hz0.ne'
    have hg0_eq := evenLowerEval_zero_eq_r1Root hα0 hα1 hz hz0.ne'
    rw [r1Root_def, hr2] at h0 hg0_eq
    set z := zSubst α v
    set f0 := evenUpperEval α z 0
    set g0 := evenLowerEval α z 0
    have hden : z * α * (1 - α) ≠ 0 := mul_ne_zero (mul_ne_zero hz0.ne' hα0.ne') h1a
    have hA : f0 * (z * α * (1 - α) * (-1 + z * α ^ 2)) =
        -v * (v * z ^ 2 * (1 - α) ^ 3 * α * g0 - z * α ^ 2 +
          z ^ 2 * α ^ 2 * (1 - α) ^ 2 * g0 + 1) := by
      have h0' := congrArg (· * (z * α * (1 - α) * (-1 + z * α ^ 2) * -(1 / v))) h0
      rw [div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hden hneQ)
        (neg_ne_zero.mpr (one_div_ne_zero hv_pos.ne')))] at h0'
      have h0v := congrArg (· * v) h0'
      have hvL : f0 * (z * α * (1 - α) * (-1 + z * α ^ 2) * -(1 / v)) * v =
          -(f0 * (z * α * (1 - α) * (-1 + z * α ^ 2))) := by
        rw [mul_assoc, mul_assoc, neg_mul, one_div_mul_cancel hv_pos.ne']
        ring
      rw [hvL] at h0v
      linarith
    have hB : g0 * ((-1 + z * α ^ 2) * (1 / v)) =
        -z * α * (1 - α) * g0 + z * α ^ 2 * f0 - f0 := by
      nth_rw 1 [hg0_eq]
      rw [div_mul_cancel₀ _ (mul_ne_zero hneQ (one_div_ne_zero hv_pos.ne'))]
    have hB' : g0 * (-1 + z * α ^ 2 + v * z * α * (1 - α)) = v * (-1 + z * α ^ 2) * f0 := by
      have hv_eq : g0 * ((-1 + z * α ^ 2) * (1 / v)) * v = g0 * (-1 + z * α ^ 2) := by
        rw [mul_assoc, mul_assoc, one_div, inv_mul_cancel₀ hv_pos.ne', mul_one]
      have hBv := congrArg (· * v) hB
      rw [hv_eq] at hBv
      linarith
    have hfg : f0 * (z * α * (1 - α) * (-1 + z * α ^ 2) * (-1 + z * α ^ 2 + v * z * α * (1 - α)) +
        v * (v * z ^ 2 * (1 - α) ^ 3 * α + z ^ 2 * α ^ 2 * (1 - α) ^ 2) * (v * (-1 + z * α ^ 2))) =
        (-v * (-z * α ^ 2 + 1)) * (-1 + z * α ^ 2 + v * z * α * (1 - α)) := by
      have hA' : f0 * (z * α * (1 - α) * (-1 + z * α ^ 2)) +
          v * (v * z ^ 2 * (1 - α) ^ 3 * α + z ^ 2 * α ^ 2 * (1 - α) ^ 2) * g0 =
          -v * (-z * α ^ 2 + 1) := by linarith
      linear_combination (-1 + z * α ^ 2 + v * z * α * (1 - α)) * hA' -
        v * (v * z ^ 2 * (1 - α) ^ 3 * α + z ^ 2 * α ^ 2 * (1 - α) ^ 2) * hB'
    set D := (α + v * (1 - α)) * ((1 - α) + v * α)
    have hzD : z * D = v := by dsimp [z, D]; rw [zSubst_def, div_mul_cancel₀ _ hden_z]
    have hL1 :
        (-1 + z * α ^ 2 + v * z * α * (1 - α)) * D = -D + v * α ^ 2 + v ^ 2 * α * (1 - α) := by
      calc (-1 + z * α ^ 2 + v * z * α * (1 - α)) * D
          = -D + (z * D) * α ^ 2 + v * (z * D) * α * (1 - α) := by ring
      _ = -D + v * α ^ 2 + v ^ 2 * α * (1 - α) := by rw [hzD]; ring
    have hQ1 : (-z * α ^ 2 + 1) * D = D - v * α ^ 2 := by
      calc (-z * α ^ 2 + 1) * D = D - (z * D) * α ^ 2 := by ring
      _ = D - v * α ^ 2 := by rw [hzD]
    have hfgD :
        f0 * ((-1 + z * α ^ 2) *
            (α * (1 - α) * (z * D) * ((-1 + z * α ^ 2 + v * z * α * (1 - α)) * D) +
              v ^ 2 * (z * D) ^ 2 * (v * (1 - α) ^ 3 * α + α ^ 2 * (1 - α) ^ 2))) =
          (-v * ((-z * α ^ 2 + 1) * D)) * ((-1 + z * α ^ 2 + v * z * α * (1 - α)) * D) := by
      calc
        f0 * ((-1 + z * α ^ 2) * (α * (1 - α) * (z * D) *
              ((-1 + z * α ^ 2 + v * z * α * (1 - α)) * D) +
              v ^ 2 * (z * D) ^ 2 * (v * (1 - α) ^ 3 * α + α ^ 2 * (1 - α) ^ 2)))
          = D ^ 2 * (f0 * (z * α * (1 - α) * (-1 + z * α ^ 2) *
                (-1 + z * α ^ 2 + v * z * α * (1 - α)) +
              v * (v * z ^ 2 * (1 - α) ^ 3 * α + z ^ 2 * α ^ 2 * (1 - α) ^ 2) *
                (v * (-1 + z * α ^ 2)))) := by ring
        _ = D ^ 2 * ((-v * (-z * α ^ 2 + 1)) * (-1 + z * α ^ 2 + v * z * α * (1 - α))) := by
              rw [hfg]
        _ = (-v * ((-z * α ^ 2 + 1) * D)) * ((-1 + z * α ^ 2 + v * z * α * (1 - α)) * D) := by ring
    rw [hzD, hL1, hQ1] at hfgD
    have h_alg_L :
        α * (1 - α) * v * (-D + v * α ^ 2 + v ^ 2 * α * (1 - α)) +
          v ^ 2 * v ^ 2 * (v * (1 - α) ^ 3 * α + α ^ 2 * (1 - α) ^ 2) =
        -(v * α * (1 - α) ^ 2 * (1 - v) * (v ^ 2 + v + 1) * (α + v * (1 - α))) := by
      dsimp [D]; ring
    have h_alg_R :
        (-v * (D - v * α ^ 2)) * (-D + v * α ^ 2 + v ^ 2 * α * (1 - α)) =
        v * (1 - α) ^ 2 * (α + α * v ^ 2 + v * (1 - α)) * (α + v * (1 - α)) := by
      dsimp [D]; ring
    have h_neg1 : -1 + z * α ^ 2 = -(1 - α) * (α + α * v ^ 2 + v * (1 - α)) / D :=
      neg_one_add_zSubst_mul_sq_eq hden_z
    rw [h_alg_L, h_alg_R, h_neg1] at hfgD
    have hden_a : (1 - α) + v * α ≠ 0 := by positivity
    have hden_b : α + v * (1 - α) ≠ 0 := by positivity
    have hpoly : α + α * v ^ 2 + v * (1 - α) ≠ 0 := by positivity
    have hD_nz : D ≠ 0 := hden_z
    have hfgD' := congrArg (· * D) hfgD
    have hD_cancel :
        f0 * (-(1 - α) * (α + α * v ^ 2 + v * (1 - α)) / D *
          -(v * α * (1 - α) ^ 2 * (1 - v) * (v ^ 2 + v + 1) * (α + v * (1 - α)))) * D =
        f0 * (-(1 - α) * (α + α * v ^ 2 + v * (1 - α)) *
          -(v * α * (1 - α) ^ 2 * (1 - v) * (v ^ 2 + v + 1) * (α + v * (1 - α)))) := by
      field_simp [hD_nz]
    rw [hD_cancel] at hfgD'
    have hL_nz :
        (-(1 - α) * (α + α * v ^ 2 + v * (1 - α)) *
          -(v * α * (1 - α) ^ 2 * (1 - v) * (v ^ 2 + v + 1) * (α + v * (1 - α)))) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1a) hpoly) (neg_ne_zero.mpr ?_)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hv_pos.ne'
        hα0.ne') (pow_ne_zero 2 h1a)) h1v) hv2) hden_b
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hα0.ne' h1a) h1v) hv2)]
    apply mul_left_cancel₀ hL_nz
    calc
      (-(1 - α) * (α + α * v ^ 2 + v * (1 - α)) *
            -(v * α * (1 - α) ^ 2 * (1 - v) * (v ^ 2 + v + 1) * (α + v * (1 - α)))) *
          (f0 * (α * (1 - α) * (1 - v) * (v ^ 2 + v + 1)))
        = f0 * (-(1 - α) * (α + α * v ^ 2 + v * (1 - α)) *
              -(v * α * (1 - α) ^ 2 * (1 - v) * (v ^ 2 + v + 1) * (α + v * (1 - α)))) *
            (α * (1 - α) * (1 - v) * (v ^ 2 + v + 1)) := by ring
      _ = v * (1 - α) ^ 2 * (α + α * v ^ 2 + v * (1 - α)) * (α + v * (1 - α)) * D *
            (α * (1 - α) * (1 - v) * (v ^ 2 + v + 1)) := by rw [hfgD']
      _ = (-(1 - α) * (α + α * v ^ 2 + v * (1 - α)) *
            -(v * α * (1 - α) ^ 2 * (1 - v) * (v ^ 2 + v + 1) * (α + v * (1 - α)))) *
          ((v * α + (1 - α)) * (α + v * (1 - α))) := by dsimp [D]; ring

/-- Rationalized formula for `evenLowerEval α (zSubst α v) 0` (`main.tex` lines 765–766). -/
theorem evenLowerEval_zSubst_zero {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 ≤ v)
    (hv1 : v < 1) :
    evenLowerEval α (zSubst α v) 0 =
      v * (α + α * v ^ 2 + v * (1 - α)) * (v * α + (1 - α)) /
        (α * (1 - α) * (1 - v) * (v ^ 2 + v + 1)) := by
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · simp
  · obtain ⟨h1a, h1v, hv2, hz0, hz, hr2, hden_z, hneQ⟩ := zSubst_pos_setup hα0 hα1 hv_pos hv1
    have hf0 := evenUpperEval_zSubst_zero hα0 hα1 hv0 hv1
    have hg0_eq := evenLowerEval_zero_eq_r1Root hα0 hα1 hz hz0.ne'
    rw [r1Root_def, hr2] at hg0_eq
    have hB' : evenLowerEval α (zSubst α v) 0 * (-1 + zSubst α v * α ^ 2 +
        v * zSubst α v * α * (1 - α)) = v * (-1 + zSubst α v * α ^ 2) *
        evenUpperEval α (zSubst α v) 0 := by
      have hg0' : evenLowerEval α (zSubst α v) 0 * ((-1 + zSubst α v * α ^ 2) * (1 / v)) =
          -zSubst α v * α * (1 - α) * evenLowerEval α (zSubst α v) 0 +
            zSubst α v * α ^ 2 * evenUpperEval α (zSubst α v) 0 -
            evenUpperEval α (zSubst α v) 0 := by
        nth_rw 1 [hg0_eq]
        rw [div_mul_cancel₀ _ (mul_ne_zero hneQ (one_div_ne_zero hv_pos.ne'))]
      have hv_eq : evenLowerEval α (zSubst α v) 0 * ((-1 + zSubst α v * α ^ 2) * (1 / v)) * v =
          evenLowerEval α (zSubst α v) 0 * (-1 + zSubst α v * α ^ 2) := by
        rw [mul_assoc, mul_assoc, one_div, inv_mul_cancel₀ hv_pos.ne', mul_one]
      have hBv := congrArg (· * v) hg0'
      rw [hv_eq] at hBv
      linarith
    have hLfac : -1 + zSubst α v * α ^ 2 + v * zSubst α v * α * (1 - α) =
        -(1 - α) / ((1 - α) + v * α) := neg_one_add_zSubst_mul_lin_eq hden_z
    have hRfac : -1 + zSubst α v * α ^ 2 =
        -(1 - α) * (α + α * v ^ 2 + v * (1 - α)) /
          ((α + v * (1 - α)) * ((1 - α) + v * α)) := neg_one_add_zSubst_mul_sq_eq hden_z
    rw [hLfac, hRfac, hf0] at hB'
    have hden_a : (1 - α) + v * α ≠ 0 := by positivity
    have hden_b : α + v * (1 - α) ≠ 0 := by positivity
    have hL_nz : -(1 - α) / ((1 - α) + v * α) ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1a) hden_a
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hα0.ne' h1a) h1v) hv2)]
    apply mul_left_cancel₀ hL_nz
    have hB'' : (-(1 - α) / ((1 - α) + v * α)) *
        (evenLowerEval α (zSubst α v) 0 * (α * (1 - α) * (1 - v) * (v ^ 2 + v + 1))) =
        (evenLowerEval α (zSubst α v) 0 * (-(1 - α) / ((1 - α) + v * α))) *
          (α * (1 - α) * (1 - v) * (v ^ 2 + v + 1)) := by ring
    rw [hB'', hB']
    field_simp [hα0.ne', h1a, h1v, hv2, hden_a, hden_b]

private theorem zSubst_pos_field_setup {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 < v)
    (hden_z : (α + v * (1 - α)) * ((1 - α) + v * α) ≠ 0) :
    zSubst α v = v / ((α + v * (1 - α)) * ((1 - α) + v * α)) ∧
      -1 + zSubst α v * α ^ 2 =
        -(1 - α) * (α + α * v ^ 2 + v * (1 - α)) / ((α + v * (1 - α)) * ((1 - α) + v * α)) ∧
      (1 - α) + v * α ≠ 0 ∧ α + v * (1 - α) ≠ 0 ∧ α + α * v ^ 2 + v * (1 - α) ≠ 0 :=
  ⟨zSubst_def α v, neg_one_add_zSubst_mul_sq_eq hden_z, by positivity, by positivity, by positivity⟩

/-- Rationalized bivariate `evenBivarF α (zSubst α v) u` (`main.tex` lines 771–772), valid for
all `u` satisfying `|u * v| < 1`. -/
theorem evenBivarF_zSubst {α v u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hu : |u * v| < 1) :
    evenBivarF α (zSubst α v) u =
      (u * v ^ 3 * (1 - α) + α + v * (1 - α)) * (v * α + (1 - α)) /
        ((1 - α) * α * (1 - u * v) * (1 - v) * (v ^ 2 + v + 1)) := by
  have huv : 1 - u * v ≠ 0 := by linarith [abs_lt.mp hu]
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · rw [zSubst_zero, evenBivarF_def, tsum_eq_single 0]
    · simp only [pow_zero, evenUpperEval_zero_zero, mul_zero, zero_mul, add_zero,
        zero_add, sub_zero, mul_one]
      field_simp [hα0.ne', sub_ne_zero.mpr hα1.ne']
      ring
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [evenUpperEval_zero_succ]
  · obtain ⟨h1a, h1v, hv2, hz0, hz, hr2, hden_z, _⟩ := zSubst_pos_setup hα0 hα1 hv_pos hv1
    obtain ⟨hz_eq, hne_eq, hden_a, hden_b, hpoly⟩ := zSubst_pos_field_setup hα0 hα1 hv_pos hden_z
    have hF := evenBivarF_eq_of_mul_r2Root_lt_one hα0 hα1 hz hz0.ne' (by rwa [hr2])
    have hg0 := evenLowerEval_zSubst_zero hα0 hα1 hv0 hv1
    rw [hr2, r1Root_def, hr2] at hF
    rw [hF, hg0, hne_eq, hz_eq, show u - 1 / v = -(1 - u * v) / v by field_simp [hv_pos.ne']; ring]
    field_simp [hden_a, hden_b, hpoly, hv_pos.ne', hα0.ne', h1a, h1v, hv2, huv]
    ring

/-- Rationalized bivariate `evenBivarG α (zSubst α v) u` (`main.tex` lines 773–774), valid for
all `u` satisfying `|u * v| < 1`. -/
theorem evenBivarG_zSubst {α v u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hu : |u * v| < 1) :
    evenBivarG α (zSubst α v) u =
      v * (α + α * v ^ 2 + v * (1 - α)) * (v * α + (1 - α)) /
        ((1 - α) * α * (1 - u * v) * (1 - v) * (v ^ 2 + v + 1)) := by
  have huv : 1 - u * v ≠ 0 := by linarith [abs_lt.mp hu]
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · simp [evenBivarG_def]
  · obtain ⟨h1a, h1v, hv2, hz0, hz, hr2, hden_z, _⟩ := zSubst_pos_setup hα0 hα1 hv_pos hv1
    obtain ⟨hz_eq, hne_eq, hden_a, hden_b, hpoly⟩ := zSubst_pos_field_setup hα0 hα1 hv_pos hden_z
    have hG := evenBivarG_eq_of_mul_r2Root_lt_one hα0 hα1 hz hz0.ne' (by rwa [hr2])
    have hf0 := evenUpperEval_zSubst_zero hα0 hα1 hv0 hv1
    have hg0 := evenLowerEval_zSubst_zero hα0 hα1 hv0 hv1
    rw [r1Root_def, hr2] at hG
    rw [hG, hf0, hg0, hne_eq, hz_eq,
      show u - 1 / v = -(1 - u * v) / v by field_simp [hv_pos.ne']; ring]
    field_simp [hden_a, hden_b, hpoly, hv_pos.ne', hα0.ne', h1a, h1v, hv2, huv]
    ring

/-- Rationalized `[u^j] G` formula (`main.tex` lines 784–785) for all `j : ℕ`. -/
theorem evenLowerEval_zSubst {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 ≤ v) (hv1 : v < 1)
    (j : ℕ) :
    evenLowerEval α (zSubst α v) j =
      v ^ (j + 1) * (α + α * v ^ 2 + v * (1 - α)) * (v * α + (1 - α)) /
        ((1 - α) * α * (1 - v) * (v ^ 2 + v + 1)) := by
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · simp
  · obtain ⟨h1a, h1v, hv2, hz0, hz, hr2, hden_z, _⟩ := zSubst_pos_setup hα0 hα1 hv_pos hv1
    obtain ⟨hz_eq, hne_eq, hden_a, hden_b, hpoly⟩ := zSubst_pos_field_setup hα0 hα1 hv_pos hden_z
    have hG := evenLowerEval_eq hα0 hα1 hz hz0.ne' j
    have hf0 := evenUpperEval_zSubst_zero hα0 hα1 hv0 hv1
    have hg0 := evenLowerEval_zSubst_zero hα0 hα1 hv0 hv1
    rw [hG, hr2, hf0, hg0]
    have hfacQ :
        (-zSubst α v * α * (1 - α) *
              (v * (α + α * v ^ 2 + v * (1 - α)) * (v * α + (1 - α)) /
                (α * (1 - α) * (1 - v) * (v ^ 2 + v + 1))) +
            zSubst α v * α ^ 2 *
              ((v * α + (1 - α)) * (α + v * (1 - α)) / (α * (1 - α) * (1 - v) * (v ^ 2 + v + 1))) -
            (v * α + (1 - α)) * (α + v * (1 - α)) / (α * (1 - α) * (1 - v) * (v ^ 2 + v + 1))) /
          (-1 + zSubst α v * α ^ 2) =
        (α + α * v ^ 2 + v * (1 - α)) * (v * α + (1 - α)) /
          ((1 - α) * α * (1 - v) * (v ^ 2 + v + 1)) := by
      rw [hne_eq, hz_eq]
      field_simp [hden_a, hden_b, hpoly, hv_pos.ne', hα0.ne', h1a, h1v, hv2]
      ring
    rw [hfacQ]
    ring

/-- Repaired `[u^j] F` formula after substituting `z = zSubst α v` (`main.tex` lines 778–781,
repaired with `v ^ (j + 2)` in the second summand and `1 ≤ j`). -/
theorem evenUpperEval_zSubst_of_pos {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hv0 : 0 ≤ v)
    (hv1 : v < 1) {j : ℕ} (hj : 1 ≤ j) :
    evenUpperEval α (zSubst α v) j =
      v ^ j * (α + v * (1 - α)) * (v * α + (1 - α)) /
          ((1 - α) * α * (1 - v) * (v ^ 2 + v + 1)) +
        v ^ (j + 2) * (v * α + (1 - α)) / (α * (1 - v) * (v ^ 2 + v + 1)) := by
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp
  · obtain ⟨h1a, h1v, hv2, hz0, hz, hr2, hden_z, _⟩ := zSubst_pos_setup hα0 hα1 hv_pos hv1
    obtain ⟨hz_eq, hne_eq, hden_a, hden_b, hpoly⟩ := zSubst_pos_field_setup hα0 hα1 hv_pos hden_z
    have hF := evenUpperEval_eq_of_pos hα0 hα1 hz hz0.ne' hj
    have hg0 := evenLowerEval_zSubst_zero hα0 hα1 hv0 hv1
    rw [hF, hr2, hg0]
    have hp1 : v ^ (j + 1) = v ^ j * v := pow_succ _ _
    have hp2 : v ^ (j + 2) = v ^ j * v ^ 2 := by rw [pow_add]
    rw [hp1, hp2]
    set g0_val := v * (α + α * v ^ 2 + v * (1 - α)) * (v * α + (1 - α)) /
      (α * (1 - α) * (1 - v) * (v ^ 2 + v + 1))
    have hD1 :
        -(v ^ j * v) *
              (v * zSubst α v ^ 2 * (1 - α) ^ 3 * α * g0_val -
                zSubst α v * α ^ 2 +
                zSubst α v ^ 2 * α ^ 2 * (1 - α) ^ 2 * g0_val + 1) /
            (zSubst α v * α * (1 - α) * (-1 + zSubst α v * α ^ 2)) -
          v ^ j * (zSubst α v * (1 - α) ^ 2 * g0_val) / (-1 + zSubst α v * α ^ 2) =
        v ^ j *
          (-(v * (v * zSubst α v ^ 2 * (1 - α) ^ 3 * α * g0_val - zSubst α v * α ^ 2 +
                zSubst α v ^ 2 * α ^ 2 * (1 - α) ^ 2 * g0_val + 1)) /
            (zSubst α v * α * (1 - α) * (-1 + zSubst α v * α ^ 2)) -
          (zSubst α v * (1 - α) ^ 2 * g0_val) / (-1 + zSubst α v * α ^ 2)) := by ring
    have hcoeff :
        -(v * (v * zSubst α v ^ 2 * (1 - α) ^ 3 * α * g0_val - zSubst α v * α ^ 2 +
              zSubst α v ^ 2 * α ^ 2 * (1 - α) ^ 2 * g0_val + 1)) /
          (zSubst α v * α * (1 - α) * (-1 + zSubst α v * α ^ 2)) -
        (zSubst α v * (1 - α) ^ 2 * g0_val) / (-1 + zSubst α v * α ^ 2) =
        (α + v * (1 - α)) * (v * α + (1 - α)) / ((1 - α) * α * (1 - v) * (v ^ 2 + v + 1)) +
          v ^ 2 * (v * α + (1 - α)) / (α * (1 - v) * (v ^ 2 + v + 1)) := by
      dsimp [g0_val]
      rw [hne_eq, hz_eq]
      field_simp [hden_a, hden_b, hpoly, hv_pos.ne', hα0.ne', h1a, h1v, hv2]
      ring
    rw [hD1, hcoeff]
    ring

/-! #### Erratum 1 compiling counterexamples (`main.tex` lines 744–749 and 778–781) -/

private theorem zSubst_third_fifth : zSubst (1 / 3) (1 / 5) = 45 / 77 := by
  rw [zSubst_def]; norm_num

private theorem evenUpperEval_zSubst_third_fifth_zero :
    evenUpperEval (1 / 3) (zSubst (1 / 3) (1 / 5)) 0 = 385 / 248 := by
  rw [evenUpperEval_zSubst_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

private theorem evenUpperEval_zSubst_third_fifth_one :
    evenUpperEval (1 / 3) (zSubst (1 / 3) (1 / 5)) 1 = 407 / 1240 := by
  rw [evenUpperEval_zSubst_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_refl 1)]
  norm_num

private theorem evenLowerEval_zSubst_third_fifth_zero :
    evenLowerEval (1 / 3) (zSubst (1 / 3) (1 / 5)) 0 = 99 / 310 := by
  rw [evenLowerEval_zSubst_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Erratum 1a counterexample: the `[u^j] F(u)` formula (`main.tex` lines 744–749) fails at
`j = 0` (`α = 1/3`, `v = 1/5`, `z = 45/77 ∈ (0, 1)`), where LHS is `385/248` and printed RHS is
`407/248`. -/
theorem erratum_coeff_upper_even_zero_ne :
    let α : ℝ := 1 / 3
    let z : ℝ := zSubst α (1 / 5)
    evenUpperEval α z 0 ≠
      -r2Root α z ^ (0 + 1) *
          (r2Root α z * z ^ 2 * (1 - α) ^ 3 * α * evenLowerEval α z 0 - z * α ^ 2 +
            z ^ 2 * α ^ 2 * (1 - α) ^ 2 * evenLowerEval α z 0 + 1) /
          (z * α * (1 - α) * (-1 + z * α ^ 2)) -
        r2Root α z ^ 0 * (z * (1 - α) ^ 2 * evenLowerEval α z 0) / (-1 + z * α ^ 2) := by
  intro α z
  have hr2 : r2Root α z = 1 / 5 :=
    r2Root_zSubst (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz : z = 45 / 77 := zSubst_third_fifth
  rw [evenUpperEval_zSubst_third_fifth_zero, hr2, evenLowerEval_zSubst_third_fifth_zero, hz]
  norm_num

/-- Erratum 1b counterexample: the printed `[u^j] F` formula after `z(v)` substitution (`main.tex`
lines 778–781) fails at `j = 1`, `α = 1/3`, `v = 1/5`, where LHS is `407/1240` and printed RHS
with `v^{j+1}` is `107/248`. -/
theorem erratum_coeff_upper_even_one_zSubst_ne :
    let α : ℝ := 1 / 3
    let v : ℝ := 1 / 5
    evenUpperEval α (zSubst α v) 1 ≠
      v ^ 1 * (α + v * (1 - α)) * (v * α + (1 - α)) /
          ((1 - α) * α * (1 - v) * (v ^ 2 + v + 1)) +
        v ^ (1 + 1) / (α * (1 - v) * (v ^ 2 + v + 1)) := by
  intro α v
  rw [evenUpperEval_zSubst_third_fifth_one]
  norm_num

/-! #### Formal substitution series & Lagrange/Cauchy `[z^N]` extraction (`main.tex` 788–792) -/

/-- Quadratic denominator polynomial `(α + (1 - α) X) * ((1 - α) + α X)` in `ℝ⟦X⟧`. -/
noncomputable def zSubstDenomSeries (α : ℝ) : ℝ⟦X⟧ :=
  (PowerSeries.C α + PowerSeries.C (1 - α) * PowerSeries.X) *
    (PowerSeries.C (1 - α) + PowerSeries.C α * PowerSeries.X)

/-- Explicit definition of `zSubstDenomSeries`. -/
theorem zSubstDenomSeries_def (α : ℝ) : zSubstDenomSeries α =
    (PowerSeries.C α + PowerSeries.C (1 - α) * PowerSeries.X) *
      (PowerSeries.C (1 - α) + PowerSeries.C α * PowerSeries.X) := by rfl

/-- Constant term of `zSubstDenomSeries α` is `α * (1 - α)`. -/
@[simp, grind =] theorem constantCoeff_zSubstDenomSeries (α : ℝ) :
    PowerSeries.constantCoeff (zSubstDenomSeries α) = α * (1 - α) := by
  simp [zSubstDenomSeries_def]

/-- Expanded form of `zSubstDenomSeries α`. -/
theorem zSubstDenomSeries_eq_expanded (α : ℝ) : zSubstDenomSeries α =
    PowerSeries.C (α * (1 - α)) + PowerSeries.C (α ^ 2 + (1 - α) ^ 2) * PowerSeries.X +
      PowerSeries.C (α * (1 - α)) * PowerSeries.X ^ 2 := by
  rw [zSubstDenomSeries_def]
  simp only [map_sub, map_one, map_add, map_mul, map_pow]
  ring

/-- Formal substitution series `z(X) = X / zSubstDenomSeries α` as a `PowerSeries.lagrangeParam`
in `ℝ⟦X⟧`. -/
noncomputable def zSubstSeries (α : ℝ) (hα : α * (1 - α) ≠ 0) : ℝ⟦X⟧ :=
  PowerSeries.lagrangeParam (zSubstDenomSeries α) (by simpa using isUnit_iff_ne_zero.mpr hα)

/-- Explicit definition of `zSubstSeries`. -/
theorem zSubstSeries_def (α : ℝ) (hα : α * (1 - α) ≠ 0) : zSubstSeries α hα =
    PowerSeries.lagrangeParam (zSubstDenomSeries α) (by simpa using isUnit_iff_ne_zero.mpr hα) := by
  rfl

/-- Constant term of `zSubstSeries α hα` is `0`. -/
@[simp, grind =] theorem constantCoeff_zSubstSeries (α : ℝ) (hα : α * (1 - α) ≠ 0) :
    PowerSeries.constantCoeff (zSubstSeries α hα) = 0 :=
  PowerSeries.constantCoeff_lagrangeParam _ _

/-- `HasSubst` holds for `zSubstSeries α hα`. -/
theorem hasSubst_zSubstSeries (α : ℝ) (hα : α * (1 - α) ≠ 0) :
    PowerSeries.HasSubst (zSubstSeries α hα) :=
  .of_constantCoeff_zero' (constantCoeff_zSubstSeries α hα)

/-- Key defining relation `zSubstSeries α hα * zSubstDenomSeries α = X`. -/
theorem zSubstSeries_mul_denom (α : ℝ) (hα : α * (1 - α) ≠ 0) :
    zSubstSeries α hα * zSubstDenomSeries α = PowerSeries.X :=
  PowerSeries.lagrangeParam_mul_self _ _

private theorem derivative_zSubstDenomSeries (α : ℝ) :
    zSubstDenomSeries α - PowerSeries.X * PowerSeries.derivative (zSubstDenomSeries α) =
      PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) := by
  rw [zSubstDenomSeries_eq_expanded]
  have hd : PowerSeries.derivative (PowerSeries.C (α * (1 - α)) +
      PowerSeries.C (α ^ 2 + (1 - α) ^ 2) * PowerSeries.X +
      PowerSeries.C (α * (1 - α)) * PowerSeries.X ^ 2) =
      PowerSeries.C (α ^ 2 + (1 - α) ^ 2) +
        2 * PowerSeries.C (α * (1 - α)) * PowerSeries.X := by
    rw [map_add, map_add, Derivation.leibniz, Derivation.leibniz,
      PowerSeries.derivative_C, PowerSeries.derivative_C,
      PowerSeries.derivative_pow, PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_one, zero_add, Nat.cast_ofNat]
    ring
  rw [hd]
  simp only [map_sub, map_one, map_mul]
  ring

/-- Repaired Lagrange/Cauchy `[z^N]` coefficient extraction identity (`main.tex` line 791) for
every formal series `H : ℝ⟦X⟧` and every `N ≥ 1`. -/
theorem coeff_subst_zSubstSeries (α : ℝ) (hα : α * (1 - α) ≠ 0) (H : ℝ⟦X⟧) {N : ℕ}
    (hN : 1 ≤ N) :
    PowerSeries.coeff N H =
      PowerSeries.coeff N
        (PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) *
          (PowerSeries.C α + PowerSeries.C (1 - α) * PowerSeries.X) ^ (N - 1) *
          (PowerSeries.C (1 - α) + PowerSeries.C α * PowerSeries.X) ^ (N - 1) *
          H.subst (zSubstSeries α hα)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel]
  set φ := zSubstDenomSeries α
  have hφ : IsUnit (PowerSeries.constantCoeff φ) := by simpa [φ] using isUnit_iff_ne_zero.mpr hα
  set g := H.subst (PowerSeries.lagrangeParam φ hφ)
  have hP0 : PowerSeries.constantCoeff (PowerSeries.lagrangeParam φ hφ) = 0 :=
    PowerSeries.constantCoeff_lagrangeParam φ hφ
  have hT_subst : PowerSeries.subst (PowerSeries.lagrangeSeries φ hφ) g = H := by
    dsimp [g]
    rw [PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hP0)
      (PowerSeries.hasSubst_lagrangeSeries φ hφ), PowerSeries.subst_lagrangeSeries_right,
      PowerSeries.X_subst]
  have hlag := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries φ g hφ n
  rw [hT_subst] at hlag
  have hprod_deriv : PowerSeries.derivative (g * φ ^ (n + 1)) =
      PowerSeries.derivative g * φ ^ (n + 1) +
        (n + 1) • (g * φ ^ n * PowerSeries.derivative φ) := by
    rw [Derivation.leibniz, PowerSeries.derivative_pow]
    simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hc := congrArg (PowerSeries.coeff n) hprod_deriv
  rw [PowerSeries.coeff_derivative, map_add, map_nsmul, mul_comm] at hc
  have hc' : (n + 1) • PowerSeries.coeff (n + 1) (g * φ ^ (n + 1)) =
      PowerSeries.coeff n (PowerSeries.derivative g * φ ^ (n + 1)) +
        (n + 1) • PowerSeries.coeff n (g * φ ^ n * PowerSeries.derivative φ) := by
    simpa only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using hc
  have hdiff : (n + 1) • PowerSeries.coeff (n + 1) H =
      (n + 1) • PowerSeries.coeff (n + 1) (g * φ ^ (n + 1)) -
        (n + 1) • PowerSeries.coeff n (g * φ ^ n * PowerSeries.derivative φ) := by
    rw [hlag]; exact eq_sub_of_add_eq hc'.symm
  have hX : PowerSeries.coeff n (g * φ ^ n * PowerSeries.derivative φ) =
      PowerSeries.coeff (n + 1) (PowerSeries.X * (g * φ ^ n * PowerSeries.derivative φ)) := by
    rw [PowerSeries.coeff_succ_X_mul]
  have hcomb :
      g * φ ^ (n + 1) - PowerSeries.X * (g * φ ^ n * PowerSeries.derivative φ) =
        PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) *
          (PowerSeries.C α + PowerSeries.C (1 - α) * PowerSeries.X) ^ n *
          (PowerSeries.C (1 - α) + PowerSeries.C α * PowerSeries.X) ^ n * g := by
    have hpow : φ ^ (n + 1) = φ * φ ^ n := pow_succ' φ n
    have hd := derivative_zSubstDenomSeries α
    change φ - PowerSeries.X * PowerSeries.derivative φ =
      PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) at hd
    have hphi : φ ^ n =
        (PowerSeries.C α + PowerSeries.C (1 - α) * PowerSeries.X) ^ n *
          (PowerSeries.C (1 - α) + PowerSeries.C α * PowerSeries.X) ^ n := by
      dsimp [φ]; rw [zSubstDenomSeries_def, mul_pow]
    calc
      g * φ ^ (n + 1) - PowerSeries.X * (g * φ ^ n * PowerSeries.derivative φ)
        = (φ - PowerSeries.X * PowerSeries.derivative φ) * φ ^ n * g := by rw [hpow]; ring
      _ = PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) *
            (PowerSeries.C α + PowerSeries.C (1 - α) * PowerSeries.X) ^ n *
            (PowerSeries.C (1 - α) + PowerSeries.C α * PowerSeries.X) ^ n * g := by
          rw [hd, hphi]; ring
  have hrhs_nsmul :
      (n + 1) • PowerSeries.coeff (n + 1) H =
        (n + 1) • PowerSeries.coeff (n + 1)
          (PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) *
            (PowerSeries.C α + PowerSeries.C (1 - α) * PowerSeries.X) ^ n *
            (PowerSeries.C (1 - α) + PowerSeries.C α * PowerSeries.X) ^ n * g) := by
    rw [hdiff, hX, ← smul_sub, ← map_sub, hcomb]
  have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [nsmul_eq_mul] at hrhs_nsmul
  exact mul_left_cancel₀ hn0 hrhs_nsmul

/-- Erratum 2 counterexample (`main.tex` line 791): the printed Cauchy extraction formula with
exponents `N` instead of `N - 1` fails at `N = 1`, `α = 1/3`, `H = evenUpperGF (1/3) 0` (LHS is
`5/9`, printed RHS is `20/81`). -/
theorem erratum_cauchy_extract_N_eq_one_ne :
    let α : ℝ := 1 / 3
    have hα : α * (1 - α) ≠ 0 := by norm_num
    let H : ℝ⟦X⟧ := evenUpperGF α 0
    PowerSeries.coeff 1 H ≠
      PowerSeries.coeff 1
        (PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) *
          (PowerSeries.C α + PowerSeries.C (1 - α) * PowerSeries.X) ^ 1 *
          (PowerSeries.C (1 - α) + PowerSeries.C α * PowerSeries.X) ^ 1 *
          H.subst (zSubstSeries α hα)) := by
  intro α hα H
  have hLHS : PowerSeries.coeff 1 H = 5 / 9 := by
    simp only [H, coeff_evenUpperGF, mul_one]
    rw [show (2 : ℕ) = 1 + 1 by decide, reachProb_succ_upper_zero]
    simp only [reachProb_succ_extraP, reachProb_succ_upper_one, reachProb_zero_upper_zero,
      reachProb_zero_upper_succ, reachProb_zero_extraQ]
    norm_num [α]
  have hc0 : PowerSeries.coeff 0 (H.subst (zSubstSeries α hα)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    change MvPowerSeries.constantCoeff (PowerSeries.subst (zSubstSeries α hα) H) = 1
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (constantCoeff_zSubstSeries α hα) H]
    simp [H, α]
  have hc1 : PowerSeries.coeff 1 (H.subst (zSubstSeries α hα)) = 5 / 2 := by
    have h1 := coeff_subst_zSubstSeries α hα H (le_refl 1)
    rw [hLHS, Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one] at h1
    have hX : PowerSeries.coeff 1
        (PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) *
          H.subst (zSubstSeries α hα)) =
        α * (1 - α) * PowerSeries.coeff 1 (H.subst (zSubstSeries α hα)) := by
      have hsub : PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) *
          H.subst (zSubstSeries α hα) =
          PowerSeries.C (α * (1 - α)) * H.subst (zSubstSeries α hα) -
            PowerSeries.X ^ 2 * (PowerSeries.C (α * (1 - α)) * H.subst (zSubstSeries α hα)) := by
        ring
      rw [hsub, map_sub, PowerSeries.coeff_C_mul]
      have hz2 : PowerSeries.coeff 1
          (PowerSeries.X ^ 2 *
            (PowerSeries.C (α * (1 - α)) * H.subst (zSubstSeries α hα))) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp
      rw [hz2, sub_zero]
    rw [hX] at h1
    have hval : α * (1 - α) = 2 / 9 := by norm_num [α]
    linarith
  have hRHS : PowerSeries.coeff 1
      (PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) *
        (PowerSeries.C α + PowerSeries.C (1 - α) * PowerSeries.X) ^ 1 *
        (PowerSeries.C (1 - α) + PowerSeries.C α * PowerSeries.X) ^ 1 *
        H.subst (zSubstSeries α hα)) = 20 / 81 := by
    have hprod :
        PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) *
            (PowerSeries.C α + PowerSeries.C (1 - α) * PowerSeries.X) ^ 1 *
            (PowerSeries.C (1 - α) + PowerSeries.C α * PowerSeries.X) ^ 1 =
          PowerSeries.C (α ^ 2 * (1 - α) ^ 2) +
            PowerSeries.C (α * (1 - α) * (α ^ 2 + (1 - α) ^ 2)) * PowerSeries.X +
            PowerSeries.X ^ 2 *
              (PowerSeries.C (α * (1 - α)) *
                (-PowerSeries.C (α * (1 - α)) -
                  PowerSeries.C (α ^ 2 + (1 - α) ^ 2) * PowerSeries.X -
                  PowerSeries.C (α * (1 - α)) * PowerSeries.X ^ 2 +
                  PowerSeries.C (α * (1 - α)))) := by
      simp only [pow_one, map_sub, map_one, map_mul, map_add, map_pow]
      ring
    have hexp :
        PowerSeries.C (α * (1 - α)) * (1 - PowerSeries.X ^ 2) *
          (PowerSeries.C α + PowerSeries.C (1 - α) * PowerSeries.X) ^ 1 *
          (PowerSeries.C (1 - α) + PowerSeries.C α * PowerSeries.X) ^ 1 *
          H.subst (zSubstSeries α hα) =
        PowerSeries.C (α ^ 2 * (1 - α) ^ 2) * H.subst (zSubstSeries α hα) +
          PowerSeries.C (α * (1 - α) * (α ^ 2 + (1 - α) ^ 2)) *
            (PowerSeries.X * H.subst (zSubstSeries α hα)) +
          PowerSeries.X ^ 2 *
            (PowerSeries.C (α * (1 - α)) *
              (-PowerSeries.C (α * (1 - α)) -
                PowerSeries.C (α ^ 2 + (1 - α) ^ 2) * PowerSeries.X -
                PowerSeries.C (α * (1 - α)) * PowerSeries.X ^ 2 +
                PowerSeries.C (α * (1 - α))) *
              H.subst (zSubstSeries α hα)) := by
      rw [hprod]; ring
    rw [hexp, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
    simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, add_zero, hc0, hc1]
    norm_num [α]
  rw [hLHS, hRHS]
  norm_num

/-! ### 5. Walks with an odd number of steps (`main.tex` lines 794–808) -/

section OddSteps

variable {R : Type*} [CommRing R]

/-- Odd-step reachability to `.upper (2 * k + 1)` from double-step probabilities at time `2 * m`
(`main.tex` lines 799–802). -/
theorem reachProb_odd_upper_add_one (α : R) (m k : ℕ) :
    reachProb α (2 * m + 1) (.upper (2 * k + 1)) =
      α * reachProb α (2 * m) (.upper (2 * k)) +
        (1 - α) * reachProb α (2 * m) (.upper (2 * k + 2)) +
        (if k = 0 then (1 - α) * reachProb α (2 * m) .extraQ else 0) := by
  rcases k with _ | k'
  · simp only [mul_zero, zero_add, ↓reduceIte, reachProb_succ_upper_one]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
    rw [show 2 * (k' + 1) + 1 = 2 * k' + 3 by omega, reachProb_succ_upper_odd]
    simp only [show 2 * k' + 2 = 2 * (k' + 1) by omega,
      show 2 * k' + 4 = 2 * (k' + 1) + 2 by omega]

/-- Odd-step reachability to `.lower (2 * k)` (`k ≥ 1`) from double-step probabilities at time
`2 * m` (`main.tex` lines 803–805). -/
theorem reachProb_odd_lower_two_mul (α : R) (m k : ℕ) :
    reachProb α (2 * m + 1) (.lower (2 * k)) =
      (if k = 0 then α * reachProb α (2 * m) .extraQ +
          (1 - α) * reachProb α (2 * m) (.lower 1)
       else α * reachProb α (2 * m) (.lower (2 * (k - 1) + 1)) +
          (1 - α) * reachProb α (2 * m) (.lower (2 * k + 1))) := by
  rcases k with _ | k'
  · simp only [mul_zero, ↓reduceIte, reachProb_succ_lower_zero]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [show 2 * (k' + 1) = 2 * k' + 2 by omega, reachProb_succ_lower_even]

/-- Odd-step reachability to `.extraP` (`main.tex` line 807). -/
theorem reachProb_odd_extraP (α : R) (m : ℕ) :
    reachProb α (2 * m + 1) .extraP = (1 - α) * reachProb α (2 * m) (.upper 0) :=
  reachProb_succ_extraP α (2 * m)

end OddSteps

end Papers.arxiv_2111_02181


