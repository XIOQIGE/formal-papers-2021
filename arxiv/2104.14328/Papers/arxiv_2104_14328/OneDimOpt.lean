module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doheon Kim, Myeong-Su Lee, Seok-Bae Yun,
   "Entropy production estimate for the ES-BGK model with the correct Prandtl number",
   arXiv:2104.14328, https://arxiv.org/abs/2104.14328, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126323. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# One-Dimensional Entropy Production Optimization for the ES-BGK Model

This module develops the one-dimensional variational problem governing the optimal entropy-entropy
production constant $C_\nu$ for the ellipsoidal BGK (ES-BGK) model across the full Prandtl
parameter range $-1/2 \le \nu < 1$.

## Main declarations

- **Core functions and API**:
  `Papers.arxiv_2104_14328.oneDimNum`, `Papers.arxiv_2104_14328.oneDimDen`,
  `Papers.arxiv_2104_14328.oneDimRatio`, `Papers.arxiv_2104_14328.optConst`,
  `oneDimNum_def`, `oneDimDen_def`, `oneDimRatio_def`, `optConst_def`,
  `oneDimNum_zero`, `oneDimNum_apply_zero`, `oneDimDen_zero`,
  `oneDimRatio_zero`, `oneDimRatio_apply_zero`, `oneDimNum_one`, `oneDimRatio_one`.
- **Positivity and basic bounds**:
  `oneDimDen_pos`, `oneDimDen_nonneg`, `oneDimNum_nonneg`, `oneDimNum_pos`,
  `oneDimRatio_nonneg`, `oneDimRatio_pos`.
- **Explicit upper bound and comparison**:
  `oneDimRatio_le_upperBound`, `bddAbove_oneDimRatio`, `oneDimRatio_le_optConst`,
  `optConst_nonneg`, `optConst_le_upperBound`, `upperBound_lt_one`, `optConst_lt_one`,
  `upperBound_le_max_neg_two_mul_self`, `upperBound_eq_max_neg_two_mul_self_iff`,
  `optConst_neg_half_lt_max`.
- **Derivatives and exact characterization of `optConst`**:
  `hasDerivAt_oneDimNum`, `hasDerivAt_oneDimDen`, `deriv_oneDimNum`, `deriv_oneDimDen`,
  `deriv_oneDimNum_div_deriv_oneDimDen`, `hasDerivAt_oneDimRatio`, `optConst_zero`,
  `strictMonoOn_oneDimRatio_neg_half`, `tendsto_oneDimRatio_neg_half_atTop`,
  `oneDimRatio_neg_half_lt_half`, `optConst_neg_half`, `existsUnique_oneDimRatio_crit`,
  `optConst_eq_oneDimRatio_of_crit`, `exists_optConst_eq_oneDimRatio_crit`.

## Source correspondence

Formalization of `Entropy_production_optimal.tex`:
- Definition of $C_\nu$ (``, lines 123–127): `oneDimNum`, `oneDimDen`, `oneDimRatio`,
  `optConst`.
- Main bound, strict sub-unit bound, and comparison (``, lines 130–164,
  217–265): `oneDimRatio_le_upperBound`, `optConst_le_upperBound`, `upperBound_lt_one`,
  `optConst_lt_one`, `upperBound_le_max_neg_two_mul_self`,
  `upperBound_eq_max_neg_two_mul_self_iff`, `optConst_neg_half_lt_max`.
- Exact characterization (``, lines 524–628): `optConst_zero`,
  `strictMonoOn_oneDimRatio_neg_half`, `tendsto_oneDimRatio_neg_half_atTop`,
  `oneDimRatio_neg_half_lt_half`, `optConst_neg_half`, `existsUnique_oneDimRatio_crit`,
  `optConst_eq_oneDimRatio_of_crit`, `exists_optConst_eq_oneDimRatio_crit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_14328

open Filter Set
open scoped Topology

/-! ### Core definitions and elementary API -/

/-- Numerator of the one-dimensional entropy-production ratio for parameter `ν` and variable `x`. -/
noncomputable def oneDimNum (ν x : ℝ) : ℝ :=
  3 * Real.log (1 + x / 3) - Real.log (1 + (1 + 2 * ν) / 3 * x) -
    2 * Real.log (1 + (1 - ν) / 3 * x)

/-- Denominator of the one-dimensional entropy-production ratio at variable `x`. -/
noncomputable def oneDimDen (x : ℝ) : ℝ :=
  3 * Real.log (1 + x / 3) - Real.log (1 + x)

/-- One-dimensional entropy-production ratio `oneDimNum ν x / oneDimDen x`. -/
noncomputable def oneDimRatio (ν x : ℝ) : ℝ :=
  oneDimNum ν x / oneDimDen x

/-- Optimal one-dimensional entropy-production constant `C_ν = sup_{x > 0} oneDimRatio ν x`. -/
noncomputable def optConst (ν : ℝ) : ℝ :=
  sSup (oneDimRatio ν '' Set.Ioi 0)

/-- Definitional unfolding of `oneDimNum`. -/
theorem oneDimNum_def (ν x : ℝ) :
    oneDimNum ν x =
      3 * Real.log (1 + x / 3) - Real.log (1 + (1 + 2 * ν) / 3 * x) -
        2 * Real.log (1 + (1 - ν) / 3 * x) := rfl

/-- Definitional unfolding of `oneDimDen`. -/
theorem oneDimDen_def (x : ℝ) :
    oneDimDen x = 3 * Real.log (1 + x / 3) - Real.log (1 + x) := rfl

/-- Definitional unfolding of `oneDimRatio`. -/
theorem oneDimRatio_def (ν x : ℝ) :
    oneDimRatio ν x = oneDimNum ν x / oneDimDen x := rfl

/-- Definitional unfolding of `optConst`. -/
theorem optConst_def (ν : ℝ) :
    optConst ν = sSup (oneDimRatio ν '' Set.Ioi 0) := rfl

/-- At `ν = 0`, the numerator `oneDimNum 0 x` vanishes identically. -/
@[simp, grind =]
theorem oneDimNum_zero (x : ℝ) : oneDimNum 0 x = 0 := by
  rw [oneDimNum_def]
  ring_nf

/-- At `x = 0`, the numerator `oneDimNum ν 0` vanishes for every `ν`. -/
@[simp, grind =]
theorem oneDimNum_apply_zero (ν : ℝ) : oneDimNum ν 0 = 0 := by
  simp [oneDimNum_def]

/-- At `x = 0`, the denominator `oneDimDen 0` vanishes. -/
@[simp, grind =]
theorem oneDimDen_zero : oneDimDen 0 = 0 := by
  simp [oneDimDen_def]

/-- At `ν = 0`, the ratio `oneDimRatio 0 x` vanishes identically. -/
@[simp, grind =]
theorem oneDimRatio_zero (x : ℝ) : oneDimRatio 0 x = 0 := by
  simp [oneDimRatio_def]

/-- At `x = 0`, the ratio `oneDimRatio ν 0` vanishes for every `ν`. -/
@[simp, grind =]
theorem oneDimRatio_apply_zero (ν : ℝ) : oneDimRatio ν 0 = 0 := by
  simp [oneDimRatio_def]

/-- At `ν = 1`, `oneDimNum 1 x` coincides with `oneDimDen x`. -/
theorem oneDimNum_one (x : ℝ) : oneDimNum 1 x = oneDimDen x := by
  rw [oneDimNum_def, oneDimDen_def]
  have h1 : (1 + 2 * (1 : ℝ)) / 3 * x = x := by ring
  have h2 : (1 - (1 : ℝ)) / 3 * x = 0 := by ring
  rw [h1, h2, add_zero, Real.log_one, mul_zero, sub_zero]

/-! ### Positivity and basic bounds -/

private lemma one_add_mul_pos_of_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 < 1 + c * x := by
  positivity

private lemma one_add_third_pos {x : ℝ} (hx : -1 < x) : 0 < 1 + x / 3 := by
  linarith

private lemma one_add_pos {x : ℝ} (hx : -1 < x) : 0 < 1 + x := by
  linarith

/-- For `0 < x`, the denominator `oneDimDen x` is strictly positive. -/
theorem oneDimDen_pos {x : ℝ} (hx : 0 < x) : 0 < oneDimDen x := by
  rw [oneDimDen_def, sub_pos]
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + x / 3 := by linarith
  have hlt : 1 + x < (1 + x / 3) ^ 3 := by
    have hdiff : (1 + x / 3) ^ 3 - (1 + x) = x ^ 2 / 3 + x ^ 3 / 27 := by ring
    nlinarith [sq_nonneg x, pow_pos hx 3]
  calc
    Real.log (1 + x) < Real.log ((1 + x / 3) ^ 3) := Real.log_lt_log h1 hlt
    _ = 3 * Real.log (1 + x / 3) := by rw [Real.log_pow]; norm_num

/-- For `0 ≤ x`, the denominator `oneDimDen x` is nonnegative. -/
theorem oneDimDen_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ oneDimDen x := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp
  · exact (oneDimDen_pos hx').le

/-- At `ν = 1`, `oneDimRatio 1 x = 1` for every `0 < x`. -/
theorem oneDimRatio_one {x : ℝ} (hx : 0 < x) : oneDimRatio 1 x = 1 := by
  rw [oneDimRatio_def, oneDimNum_one, div_self (oneDimDen_pos hx).ne']

private lemma oneDimNum_poly_diff (ν x : ℝ) :
    (1 + x / 3) ^ 3 - (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x) ^ 2 =
      ν ^ 2 * x ^ 2 * (9 + (3 - 2 * ν) * x) / 27 := by
  ring

private lemma log_prod_sq_num {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hx : 0 ≤ x) :
    Real.log (1 + (1 + 2 * ν) / 3 * x) + 2 * Real.log (1 + (1 - ν) / 3 * x) =
      Real.log ((1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x) ^ 2) := by
  have ha : 0 < 1 + (1 + 2 * ν) / 3 * x :=
    one_add_mul_pos_of_nonneg (by linarith) hx
  have hb : 0 < 1 + (1 - ν) / 3 * x :=
    one_add_mul_pos_of_nonneg (by linarith) hx
  have hsq : 0 < (1 + (1 - ν) / 3 * x) ^ 2 := sq_pos_of_pos hb
  rw [Real.log_mul ha.ne' hsq.ne', Real.log_pow]
  norm_num

/-- For `-1 / 2 ≤ ν ≤ 1` and `0 ≤ x`, the numerator `oneDimNum ν x` is nonnegative. -/
theorem oneDimNum_nonneg {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hx : 0 ≤ x) :
    0 ≤ oneDimNum ν x := by
  rw [oneDimNum_def, sub_sub, sub_nonneg, log_prod_sq_num hν0 hν1 hx]
  have ha : 0 < 1 + (1 + 2 * ν) / 3 * x :=
    one_add_mul_pos_of_nonneg (by linarith) hx
  have hb : 0 < 1 + (1 - ν) / 3 * x :=
    one_add_mul_pos_of_nonneg (by linarith) hx
  have hprod : 0 < (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x) ^ 2 :=
    mul_pos ha (sq_pos_of_pos hb)
  have hle :
      (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x) ^ 2 ≤ (1 + x / 3) ^ 3 := by
    rw [← sub_nonneg, oneDimNum_poly_diff]
    have h9 : 0 ≤ 9 + (3 - 2 * ν) * x := by nlinarith
    positivity
  calc
    Real.log ((1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x) ^ 2)
        ≤ Real.log ((1 + x / 3) ^ 3) := Real.log_le_log hprod hle
    _ = 3 * Real.log (1 + x / 3) := by rw [Real.log_pow]; norm_num

/-- For `-1 / 2 ≤ ν ≤ 1`, `ν ≠ 0`, and `0 < x`, `oneDimNum ν x` is strictly positive. -/
theorem oneDimNum_pos {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hνne : ν ≠ 0)
    (hx : 0 < x) : 0 < oneDimNum ν x := by
  rw [oneDimNum_def, sub_sub, sub_pos, log_prod_sq_num hν0 hν1 hx.le]
  have ha : 0 < 1 + (1 + 2 * ν) / 3 * x :=
    one_add_mul_pos_of_nonneg (by linarith) hx.le
  have hb : 0 < 1 + (1 - ν) / 3 * x :=
    one_add_mul_pos_of_nonneg (by linarith) hx.le
  have hprod : 0 < (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x) ^ 2 :=
    mul_pos ha (sq_pos_of_pos hb)
  have hlt :
      (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x) ^ 2 < (1 + x / 3) ^ 3 := by
    rw [← sub_pos, oneDimNum_poly_diff]
    have h9 : 0 < 9 + (3 - 2 * ν) * x := by nlinarith
    have hν2 : 0 < ν ^ 2 := sq_pos_of_ne_zero hνne
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    positivity
  calc
    Real.log ((1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x) ^ 2)
        < Real.log ((1 + x / 3) ^ 3) := Real.log_lt_log hprod hlt
    _ = 3 * Real.log (1 + x / 3) := by rw [Real.log_pow]; norm_num

/-- For `-1 / 2 ≤ ν ≤ 1` and `0 ≤ x`, the ratio `oneDimRatio ν x` is nonnegative. -/
theorem oneDimRatio_nonneg {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hx : 0 ≤ x) :
    0 ≤ oneDimRatio ν x := by
  rw [oneDimRatio_def]
  exact div_nonneg (oneDimNum_nonneg hν0 hν1 hx) (oneDimDen_nonneg hx)

/-- For `-1 / 2 ≤ ν ≤ 1`, `ν ≠ 0`, and `0 < x`, `oneDimRatio ν x` is strictly positive. -/
theorem oneDimRatio_pos {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hνne : ν ≠ 0)
    (hx : 0 < x) : 0 < oneDimRatio ν x := by
  rw [oneDimRatio_def]
  exact div_pos (oneDimNum_pos hν0 hν1 hνne hx) (oneDimDen_pos hx)

/-! ### Explicit upper bound and comparison -/

private lemma log_three_comb_le {w₁ w₂ w₃ a₁ a₂ a₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    w₁ * Real.log a₁ + w₂ * Real.log a₂ + w₃ * Real.log a₃ ≤
      Real.log (w₁ * a₁ + w₂ * a₂ + w₃ * a₃) := by
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with hs0 | hspos
  · have hw1z : w₁ = 0 := by linarith
    have hw2z : w₂ = 0 := by linarith
    have hw3o : w₃ = 1 := by linarith
    simp [hw1z, hw2z, hw3o]
  · set s := w₁ + w₂
    have hs1 : s + w₃ = 1 := hsum
    have ha12 : 0 < (w₁ / s) * a₁ + (w₂ / s) * a₂ := by
      rcases lt_or_eq_of_le hw₁ with hw1p | rfl
      · have h1 : 0 < (w₁ / s) * a₁ := mul_pos (div_pos hw1p hspos) ha₁
        have h2 : 0 ≤ (w₂ / s) * a₂ := by positivity
        linarith
      · have hw2p : 0 < w₂ := by linarith
        have h2 : 0 < (w₂ / s) * a₂ := mul_pos (div_pos hw2p hspos) ha₂
        rw [zero_div, zero_mul, zero_add]
        exact h2
    have hstep1 :
        (w₁ / s) * Real.log a₁ + (w₂ / s) * Real.log a₂ ≤
          Real.log ((w₁ / s) * a₁ + (w₂ / s) * a₂) := by
      have := hconc.2 (mem_Ioi.mpr ha₁) (mem_Ioi.mpr ha₂)
        (div_nonneg hw₁ hspos.le) (div_nonneg hw₂ hspos.le)
        (by field_simp [hspos.ne']; rfl)
      simpa only [smul_eq_mul] using this
    have hstep2 :
        s * Real.log ((w₁ / s) * a₁ + (w₂ / s) * a₂) + w₃ * Real.log a₃ ≤
          Real.log (s * ((w₁ / s) * a₁ + (w₂ / s) * a₂) + w₃ * a₃) := by
      have := hconc.2 (mem_Ioi.mpr ha12) (mem_Ioi.mpr ha₃) hspos.le hw₃ hs1
      simpa only [smul_eq_mul] using this
    have hmul :
        w₁ * Real.log a₁ + w₂ * Real.log a₂ + w₃ * Real.log a₃ ≤
          s * Real.log ((w₁ / s) * a₁ + (w₂ / s) * a₂) + w₃ * Real.log a₃ := by
      have hlin : w₁ * Real.log a₁ + w₂ * Real.log a₂ =
          s * ((w₁ / s) * Real.log a₁ + (w₂ / s) * Real.log a₂) := by
        field_simp [hspos.ne']
      nlinarith [hspos.le]
    have harg : s * ((w₁ / s) * a₁ + (w₂ / s) * a₂) + w₃ * a₃ = w₁ * a₁ + w₂ * a₂ + w₃ * a₃ := by
      field_simp [hspos.ne']
    rw [← harg]
    exact hmul.trans hstep2

/-- For `-1 / 2 ≤ ν < 1` and `0 < x`, the ratio `oneDimRatio ν x` is bounded above by
`1 / 3 * ν ^ 2 * (5 - 2 * ν)`. -/
theorem oneDimRatio_le_upperBound {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) (hx : 0 < x) :
    oneDimRatio ν x ≤ 1 / 3 * ν ^ 2 * (5 - 2 * ν) := by
  have hden : 0 < oneDimDen x := oneDimDen_pos hx
  rw [oneDimRatio_def, div_le_iff₀ hden]
  set c := 1 / 3 * ν ^ 2 * (5 - 2 * ν)
  set w₁ := ν ^ 2 * (1 + 2 * ν) / 3
  set w₂ := 8 * ν ^ 2 * (1 - ν) / 3
  set w₃ := (1 + 2 * ν) * (1 - ν) ^ 2
  set a₁ := 1 + x
  set a₂ := 1 + x + x ^ 2 / 4
  set a₃ := (1 + x / 3) ^ 3
  have hw₁ : 0 ≤ w₁ := by
    have : 0 ≤ 1 + 2 * ν := by linarith
    positivity
  have hw₂ : 0 ≤ w₂ := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  have hw₃ : 0 ≤ w₃ := by
    have : 0 ≤ 1 + 2 * ν := by linarith
    positivity
  have hsum : w₁ + w₂ + w₃ = 1 := by
    dsimp [w₁, w₂, w₃]
    ring
  have ha₁ : 0 < a₁ := by linarith
  have ha₂ : 0 < a₂ := by positivity
  have ha₃ : 0 < a₃ := by
    have : 0 < 1 + x / 3 := by linarith
    positivity
  have hmid : Real.log a₁ + Real.log a₃ ≤ 2 * Real.log a₂ := by
    have ha13 : 0 < a₁ * a₃ := mul_pos ha₁ ha₃
    have ha2sq : 0 < a₂ ^ 2 := sq_pos_of_pos ha₂
    have hpoly : a₁ * a₃ ≤ a₂ ^ 2 := by
      dsimp [a₁, a₂, a₃]
      have hdiff :
          (1 + x + x ^ 2 / 4) ^ 2 - (1 + x) * (1 + x / 3) ^ 3 =
            x ^ 2 / 6 + 7 / 54 * x ^ 3 + 11 / 432 * x ^ 4 := by ring
      nlinarith [sq_nonneg x, pow_pos hx 3, pow_pos hx 4]
    calc
      Real.log a₁ + Real.log a₃ = Real.log (a₁ * a₃) := (Real.log_mul ha₁.ne' ha₃.ne').symm
      _ ≤ Real.log (a₂ ^ 2) := Real.log_le_log ha13 hpoly
      _ = 2 * Real.log a₂ := by rw [Real.log_pow]; norm_num
  have hjensen :
      w₁ * Real.log a₁ + w₂ * Real.log a₂ + w₃ * Real.log a₃ ≤
        Real.log (w₁ * a₁ + w₂ * a₂ + w₃ * a₃) :=
    log_three_comb_le hw₁ hw₂ hw₃ hsum ha₁ ha₂ ha₃
  have harg :
      w₁ * a₁ + w₂ * a₂ + w₃ * a₃ =
        (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x) ^ 2 := by
    dsimp [w₁, w₂, w₃, a₁, a₂, a₃]
    ring
  have ha₃_log : Real.log a₃ = 3 * Real.log (1 + x / 3) := by
    dsimp [a₃]
    rw [Real.log_pow]
    norm_num
  have hcomb :
      c * Real.log a₁ + (1 - c) * Real.log a₃ ≤
        w₁ * Real.log a₁ + w₂ * Real.log a₂ + w₃ * Real.log a₃ := by
    have hc1 : c = w₁ + w₂ / 2 := by dsimp [c, w₁, w₂]; ring
    have hc2 : 1 - c = w₂ / 2 + w₃ := by linarith [hsum, hc1]
    rw [hc2, hc1]
    nlinarith [hw₂, hmid]
  have hgoal :
      c * Real.log a₁ + (1 - c) * (3 * Real.log (1 + x / 3)) ≤
        Real.log (1 + (1 + 2 * ν) / 3 * x) + 2 * Real.log (1 + (1 - ν) / 3 * x) := by
    rw [log_prod_sq_num hν0 hν1.le hx.le, ← harg, ← ha₃_log]
    exact hcomb.trans hjensen
  rw [oneDimNum_def, oneDimDen_def]
  dsimp [a₁] at hgoal
  linarith

/-- For `-1 / 2 ≤ ν < 1`, the image of `(0, ∞)` under `oneDimRatio ν` is bounded above. -/
theorem bddAbove_oneDimRatio {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) :
    BddAbove (oneDimRatio ν '' Set.Ioi 0) := by
  refine ⟨1 / 3 * ν ^ 2 * (5 - 2 * ν), ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact oneDimRatio_le_upperBound hν0 hν1 hx

/-- For `-1 / 2 ≤ ν < 1` and `0 < x`, `oneDimRatio ν x ≤ optConst ν`. -/
theorem oneDimRatio_le_optConst {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) (hx : 0 < x) :
    oneDimRatio ν x ≤ optConst ν :=
  le_csSup (bddAbove_oneDimRatio hν0 hν1) ⟨x, hx, rfl⟩

/-- For `-1 / 2 ≤ ν < 1`, `optConst ν` is nonnegative. -/
theorem optConst_nonneg {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) : 0 ≤ optConst ν :=
  (oneDimRatio_nonneg hν0 hν1.le zero_le_one).trans (oneDimRatio_le_optConst hν0 hν1 zero_lt_one)

/-- For `-1 / 2 ≤ ν < 1`, `optConst ν ≤ 1 / 3 * ν ^ 2 * (5 - 2 * ν)`. -/
theorem optConst_le_upperBound {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) :
    optConst ν ≤ 1 / 3 * ν ^ 2 * (5 - 2 * ν) := by
  rw [optConst_def]
  refine csSup_le ⟨oneDimRatio ν 1, 1, zero_lt_one, rfl⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  exact oneDimRatio_le_upperBound hν0 hν1 hx

/-- For `-1 / 2 ≤ ν < 1`, the explicit bound `1 / 3 * ν ^ 2 * (5 - 2 * ν)` is strictly less
than `1`. -/
theorem upperBound_lt_one {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) :
    1 / 3 * ν ^ 2 * (5 - 2 * ν) < 1 := by
  rw [← sub_pos]
  have hfac :
      1 - 1 / 3 * ν ^ 2 * (5 - 2 * ν) =
        (1 - ν) * ((2 * ν + 1) * (1 - ν) + 2 * (ν + 1)) / 3 := by ring
  rw [hfac]
  have h1 : 0 < 1 - ν := by linarith
  have h2 : 0 ≤ 2 * ν + 1 := by linarith
  have h3 : 0 < ν + 1 := by linarith
  positivity

/-- For `-1 / 2 ≤ ν < 1`, the optimal constant `optConst ν` is strictly less than `1`. -/
theorem optConst_lt_one {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) : optConst ν < 1 :=
  (optConst_le_upperBound hν0 hν1).trans_lt (upperBound_lt_one hν0 hν1)

private lemma upperBound_lt_neg_two_mul {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hνneg : ν < 0) :
    1 / 3 * ν ^ 2 * (5 - 2 * ν) < -2 * ν := by
  rw [← sub_pos]
  have hfac :
      -2 * ν - 1 / 3 * ν ^ 2 * (5 - 2 * ν) =
        (-ν) * (3 + 5 * (ν + 1 / 2) + 2 * (1 / 2 - ν) * (1 / 2 + ν)) / 3 := by ring
  rw [hfac]
  have h1 : 0 < -ν := by linarith
  have h2 : 0 ≤ ν + 1 / 2 := by linarith
  have h3 : 0 < 1 / 2 - ν := by linarith
  have h4 : 0 ≤ 1 / 2 + ν := by linarith
  positivity

private lemma upperBound_lt_self {ν : ℝ} (hνpos : 0 < ν) (hν1 : ν < 1) :
    1 / 3 * ν ^ 2 * (5 - 2 * ν) < ν := by
  rw [← sub_pos]
  have hfac : ν - 1 / 3 * ν ^ 2 * (5 - 2 * ν) = ν * (1 - ν) * (3 - 2 * ν) / 3 := by ring
  rw [hfac]
  have h1 : 0 < 1 - ν := by linarith
  have h2 : 0 < 3 - 2 * ν := by linarith
  positivity

/-- For `-1 / 2 ≤ ν < 1`, `1 / 3 * ν ^ 2 * (5 - 2 * ν) ≤ max (-2 * ν) ν`. -/
theorem upperBound_le_max_neg_two_mul_self {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) :
    1 / 3 * ν ^ 2 * (5 - 2 * ν) ≤ max (-2 * ν) ν := by
  rcases lt_trichotomy ν 0 with hneg | rfl | hpos
  · exact (upperBound_lt_neg_two_mul hν0 hneg).le.trans (le_max_left _ _)
  · norm_num
  · exact (upperBound_lt_self hpos hν1).le.trans (le_max_right _ _)

/-- For `-1 / 2 ≤ ν < 1`, equality `1 / 3 * ν ^ 2 * (5 - 2 * ν) = max (-2 * ν) ν` holds if and
only if `ν = 0`. -/
theorem upperBound_eq_max_neg_two_mul_self_iff {ν : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν < 1) :
    1 / 3 * ν ^ 2 * (5 - 2 * ν) = max (-2 * ν) ν ↔ ν = 0 := by
  constructor
  · intro heq
    rcases lt_trichotomy ν 0 with hneg | rfl | hpos
    · have hmax : max (-2 * ν) ν = -2 * ν := max_eq_left (by linarith)
      linarith [upperBound_lt_neg_two_mul hν0 hneg]
    · rfl
    · have hmax : max (-2 * ν) ν = ν := max_eq_right (by linarith)
      linarith [upperBound_lt_self hpos hν1]
  · rintro rfl
    norm_num

/-! ### Derivatives and exact critical-point characterization -/

private lemma hasDerivAt_one_add_mul (c x : ℝ) :
    HasDerivAt (fun y ↦ 1 + c * y) c x := by
  have h := ((hasDerivAt_id x).const_mul c).const_add (1 : ℝ)
  rwa [mul_one] at h

/-- Derivative of `oneDimNum ν` at `x ≥ 0` for `-1 / 2 ≤ ν ≤ 1`. -/
theorem hasDerivAt_oneDimNum {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hx : 0 ≤ x) :
    HasDerivAt (oneDimNum ν)
      ((2 / 3 * ν ^ 2 * x) /
        ((1 + x / 3) * (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x))) x := by
  have h1 : 1 + x / 3 ≠ 0 := (one_add_third_pos (by linarith)).ne'
  have h2 : 1 + (1 + 2 * ν) / 3 * x ≠ 0 :=
    (one_add_mul_pos_of_nonneg (by linarith) hx).ne'
  have h3 : 1 + (1 - ν) / 3 * x ≠ 0 :=
    (one_add_mul_pos_of_nonneg (by linarith) hx).ne'
  have hd1 : HasDerivAt (fun y ↦ 1 + y / 3) (1 / 3) x := by
    have hfun : (fun y : ℝ ↦ 1 + y / 3) = fun y ↦ 1 + (1 / 3) * y := funext fun y ↦ by ring
    rw [hfun]
    exact hasDerivAt_one_add_mul (1 / 3) x
  have hd2 := hasDerivAt_one_add_mul ((1 + 2 * ν) / 3) x
  have hd3 := hasDerivAt_one_add_mul ((1 - ν) / 3) x
  have hcomb :=
    (((hd1.log h1).const_mul 3).fun_sub (hd2.log h2)).fun_sub ((hd3.log h3).const_mul 2)
  have heq :
      ((2 / 3 * ν ^ 2 * x) /
        ((1 + x / 3) * (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x))) =
        3 * (1 / 3 / (1 + x / 3)) - (1 + 2 * ν) / 3 / (1 + (1 + 2 * ν) / 3 * x) -
          2 * ((1 - ν) / 3 / (1 + (1 - ν) / 3 * x)) := by
    symm
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) h3)]
    calc
      (3 * (1 / 3 / (1 + x / 3)) - (1 + 2 * ν) / 3 / (1 + (1 + 2 * ν) / 3 * x) -
          2 * ((1 - ν) / 3 / (1 + (1 - ν) / 3 * x))) *
          ((1 + x / 3) * (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x))
          = 3 * ((1 / 3 / (1 + x / 3)) * (1 + x / 3)) *
              ((1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x)) -
            ((1 + 2 * ν) / 3 / (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 + 2 * ν) / 3 * x)) *
              ((1 + x / 3) * (1 + (1 - ν) / 3 * x)) -
            2 * ((1 - ν) / 3 / (1 + (1 - ν) / 3 * x) * (1 + (1 - ν) / 3 * x)) *
              ((1 + x / 3) * (1 + (1 + 2 * ν) / 3 * x)) := by ring
      _ = 3 * (1 / 3) * ((1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x)) -
            (1 + 2 * ν) / 3 * ((1 + x / 3) * (1 + (1 - ν) / 3 * x)) -
            2 * ((1 - ν) / 3) * ((1 + x / 3) * (1 + (1 + 2 * ν) / 3 * x)) := by
          rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h3]
      _ = 2 / 3 * ν ^ 2 * x := by ring
  rw [heq]
  exact hcomb

/-- Derivative of `oneDimDen` at `x > -1`. -/
theorem hasDerivAt_oneDimDen {x : ℝ} (hx : -1 < x) :
    HasDerivAt oneDimDen ((2 / 3 * x) / ((1 + x / 3) * (1 + x))) x := by
  have h1 : 1 + x / 3 ≠ 0 := (one_add_third_pos hx).ne'
  have h2 : 1 + x ≠ 0 := (one_add_pos hx).ne'
  have hd1 : HasDerivAt (fun y ↦ 1 + y / 3) (1 / 3) x := by
    have hfun : (fun y : ℝ ↦ 1 + y / 3) = fun y ↦ 1 + (1 / 3) * y := funext fun y ↦ by ring
    rw [hfun]
    exact hasDerivAt_one_add_mul (1 / 3) x
  have hd2 : HasDerivAt (fun y ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
  have hcomb := ((hd1.log h1).const_mul 3).fun_sub (hd2.log h2)
  have h1' : 3 + x ≠ 0 := by linarith
  have heq :
      (2 / 3 * x) / ((1 + x / 3) * (1 + x)) = 3 * (1 / 3 / (1 + x / 3)) - 1 / (1 + x) := by
    field_simp
    ring
  rw [heq]
  exact hcomb

/-- Value of `deriv (oneDimNum ν) x` for `-1 / 2 ≤ ν ≤ 1` and `0 ≤ x`. -/
theorem deriv_oneDimNum {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hx : 0 ≤ x) :
    deriv (oneDimNum ν) x =
      (2 / 3 * ν ^ 2 * x) /
        ((1 + x / 3) * (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x)) :=
  (hasDerivAt_oneDimNum hν0 hν1 hx).deriv

/-- Value of `deriv oneDimDen x` for `-1 < x`. -/
theorem deriv_oneDimDen {x : ℝ} (hx : -1 < x) :
    deriv oneDimDen x = (2 / 3 * x) / ((1 + x / 3) * (1 + x)) :=
  (hasDerivAt_oneDimDen hx).deriv

private noncomputable def oneDimAuxRatio (ν x : ℝ) : ℝ :=
  ν ^ 2 * (1 + x) / ((1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x))

/-- Ratio of derivatives `deriv (oneDimNum ν) x / deriv oneDimDen x` for `-1 / 2 ≤ ν ≤ 1` and
`0 < x`. -/
theorem deriv_oneDimNum_div_deriv_oneDimDen {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    (hx : 0 < x) :
    deriv (oneDimNum ν) x / deriv oneDimDen x =
      ν ^ 2 * (1 + x) / ((1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x)) := by
  rw [deriv_oneDimNum hν0 hν1 hx.le, deriv_oneDimDen (by linarith)]
  have hx0 : x ≠ 0 := hx.ne'
  have h1 : 1 + x / 3 ≠ 0 := (one_add_third_pos (by linarith)).ne'
  have h2 : 1 + x ≠ 0 := (one_add_pos (by linarith)).ne'
  have h3 : 1 + (1 + 2 * ν) / 3 * x ≠ 0 := (one_add_mul_pos_of_nonneg (by linarith) hx.le).ne'
  have h4 : 1 + (1 - ν) / 3 * x ≠ 0 := (one_add_mul_pos_of_nonneg (by linarith) hx.le).ne'
  field_simp

/-- Quotient-rule derivative of `oneDimRatio ν` at `x > 0` for `-1 / 2 ≤ ν ≤ 1`. -/
theorem hasDerivAt_oneDimRatio {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hx : 0 < x) :
    HasDerivAt (oneDimRatio ν)
      ((deriv (oneDimNum ν) x * oneDimDen x - oneDimNum ν x * deriv oneDimDen x) /
        oneDimDen x ^ 2) x := by
  have hdNum := hasDerivAt_oneDimNum hν0 hν1 hx.le
  have hdDen := hasDerivAt_oneDimDen (by linarith : -1 < x)
  rw [deriv_oneDimNum hν0 hν1 hx.le, deriv_oneDimDen (by linarith : -1 < x)]
  exact hdNum.fun_div hdDen (oneDimDen_pos hx).ne'

/-- At `ν = 0`, `optConst 0 = 0`. -/
theorem optConst_zero : optConst 0 = 0 := by
  simp [optConst_def]

private noncomputable def oneDimGap (ν x : ℝ) : ℝ :=
  oneDimDen x * oneDimAuxRatio ν x - oneDimNum ν x

private lemma oneDimGap_zero (ν : ℝ) : oneDimGap ν 0 = 0 := by
  simp [oneDimGap]

private lemma hasDerivAt_oneDimAuxRatio {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hx : 0 ≤ x) :
    HasDerivAt (oneDimAuxRatio ν)
      (ν ^ 2 * ((1 - ν) / 3) * ((4 + 2 * ν) / 3 - (1 + 2 * ν) / 3 * (1 + x) ^ 2) /
        ((1 + (1 + 2 * ν) / 3 * x) ^ 2 * (1 + (1 - ν) / 3 * x) ^ 2)) x := by
  have h2 : 1 + (1 + 2 * ν) / 3 * x ≠ 0 :=
    (one_add_mul_pos_of_nonneg (by linarith) hx).ne'
  have h3 : 1 + (1 - ν) / 3 * x ≠ 0 :=
    (one_add_mul_pos_of_nonneg (by linarith) hx).ne'
  have hnum : HasDerivAt (fun y ↦ ν ^ 2 * (1 + y)) (ν ^ 2) x := by
    have h := ((hasDerivAt_id x).const_add (1 : ℝ)).const_mul (ν ^ 2)
    rwa [mul_one] at h
  have hd2 := hasDerivAt_one_add_mul ((1 + 2 * ν) / 3) x
  have hd3 := hasDerivAt_one_add_mul ((1 - ν) / 3) x
  have hden := hd2.fun_mul hd3
  have hdiv := hnum.fun_div hden (mul_ne_zero h2 h3)
  have heq :
      ν ^ 2 * ((1 - ν) / 3) * ((4 + 2 * ν) / 3 - (1 + 2 * ν) / 3 * (1 + x) ^ 2) /
        ((1 + (1 + 2 * ν) / 3 * x) ^ 2 * (1 + (1 - ν) / 3 * x) ^ 2) =
        (ν ^ 2 * ((1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x)) -
          ν ^ 2 * (1 + x) *
            ((1 + 2 * ν) / 3 * (1 + (1 - ν) / 3 * x) +
              (1 + (1 + 2 * ν) / 3 * x) * ((1 - ν) / 3))) /
          ((1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x)) ^ 2 := by
    field_simp
    ring
  rw [heq]
  exact hdiv

private lemma hasDerivAt_oneDimGap {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1) (hx : 0 ≤ x) :
    HasDerivAt (oneDimGap ν)
      (oneDimDen x *
        (ν ^ 2 * ((1 - ν) / 3) * ((4 + 2 * ν) / 3 - (1 + 2 * ν) / 3 * (1 + x) ^ 2) /
          ((1 + (1 + 2 * ν) / 3 * x) ^ 2 * (1 + (1 - ν) / 3 * x) ^ 2))) x := by
  have hdDen := hasDerivAt_oneDimDen (by linarith : -1 < x)
  have hdAux := hasDerivAt_oneDimAuxRatio hν0 hν1 hx
  have hdNum := hasDerivAt_oneDimNum hν0 hν1 hx
  have hcomb := (hdDen.fun_mul hdAux).fun_sub hdNum
  have h1 : 1 + x / 3 ≠ 0 := (one_add_third_pos (by linarith)).ne'
  have h2 : 1 + x ≠ 0 := (one_add_pos (by linarith)).ne'
  have h3 : 1 + (1 + 2 * ν) / 3 * x ≠ 0 := (one_add_mul_pos_of_nonneg (by linarith) hx).ne'
  have h4 : 1 + (1 - ν) / 3 * x ≠ 0 := (one_add_mul_pos_of_nonneg (by linarith) hx).ne'
  have heq :
      oneDimDen x *
        (ν ^ 2 * ((1 - ν) / 3) * ((4 + 2 * ν) / 3 - (1 + 2 * ν) / 3 * (1 + x) ^ 2) /
          ((1 + (1 + 2 * ν) / 3 * x) ^ 2 * (1 + (1 - ν) / 3 * x) ^ 2)) =
        2 / 3 * x / ((1 + x / 3) * (1 + x)) * oneDimAuxRatio ν x +
          oneDimDen x *
            (ν ^ 2 * ((1 - ν) / 3) * ((4 + 2 * ν) / 3 - (1 + 2 * ν) / 3 * (1 + x) ^ 2) /
              ((1 + (1 + 2 * ν) / 3 * x) ^ 2 * (1 + (1 - ν) / 3 * x) ^ 2)) -
          2 / 3 * ν ^ 2 * x /
            ((1 + x / 3) * (1 + (1 + 2 * ν) / 3 * x) * (1 + (1 - ν) / 3 * x)) := by
    dsimp [oneDimAuxRatio]
    field_simp
    ring
  rw [heq]
  exact hcomb

private lemma deriv_oneDimDen_pos {x : ℝ} (hx : 0 < x) : 0 < deriv oneDimDen x := by
  rw [deriv_oneDimDen (by linarith)]
  have h1 : 0 < 1 + x / 3 := one_add_third_pos (by linarith)
  have h2 : 0 < 1 + x := one_add_pos (by linarith)
  positivity

private lemma deriv_oneDimRatio_eq_mul_oneDimGap {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    (hx : 0 < x) :
    deriv (oneDimRatio ν) x = deriv oneDimDen x * oneDimGap ν x / oneDimDen x ^ 2 := by
  rw [(hasDerivAt_oneDimRatio hν0 hν1 hx).deriv]
  have hd : deriv (oneDimNum ν) x = deriv oneDimDen x * oneDimAuxRatio ν x := by
    have hden' : deriv oneDimDen x ≠ 0 := (deriv_oneDimDen_pos hx).ne'
    dsimp [oneDimAuxRatio]
    rw [← deriv_oneDimNum_div_deriv_oneDimDen hν0 hν1 hx]
    field_simp
  rw [hd, oneDimGap]
  ring

private lemma oneDimGap_neg_half_pos {x : ℝ} (hx : 0 < x) : 0 < oneDimGap (-1 / 2) x := by
  have hmono : StrictMonoOn (oneDimGap (-1 / 2)) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro y hy
      rw [Set.mem_Ici] at hy
      exact (hasDerivAt_oneDimGap (by norm_num) (by norm_num) hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici, Set.mem_Ioi] at hy
      rw [(hasDerivAt_oneDimGap (by norm_num) (by norm_num) hy.le).deriv]
      have hden : 0 < oneDimDen y := oneDimDen_pos hy
      have h1 : (1 + 2 * (-1 / 2 : ℝ)) / 3 = 0 := by norm_num
      have h2 : (1 - (-1 / 2 : ℝ)) / 3 = 1 / 2 := by norm_num
      have h3 : (4 + 2 * (-1 / 2 : ℝ)) / 3 = 1 := by norm_num
      have hy2 : 0 < 1 + y / 2 := by linarith
      have hval :
          oneDimDen y *
            ((-1 / 2 : ℝ) ^ 2 * ((1 - (-1 / 2)) / 3) *
              ((4 + 2 * (-1 / 2)) / 3 - (1 + 2 * (-1 / 2)) / 3 * (1 + y) ^ 2) /
              ((1 + (1 + 2 * (-1 / 2)) / 3 * y) ^ 2 *
                (1 + (1 - (-1 / 2)) / 3 * y) ^ 2)) =
            oneDimDen y / (8 * (1 + y / 2) ^ 2) := by
        rw [h1, h2, h3]
        field_simp [hy2.ne']
        ring
      rw [hval]
      positivity
  rw [← oneDimGap_zero (-1 / 2)]
  exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx

/-- At `ν = -1 / 2`, the ratio `oneDimRatio (-1 / 2)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_oneDimRatio_neg_half : StrictMonoOn (oneDimRatio (-1 / 2)) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    rw [Set.mem_Ioi] at hx
    exact (hasDerivAt_oneDimRatio (by norm_num) (by norm_num) hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi, Set.mem_Ioi] at hx
    rw [deriv_oneDimRatio_eq_mul_oneDimGap (by norm_num) (by norm_num) hx]
    have hdDen : 0 < deriv oneDimDen x := deriv_oneDimDen_pos hx
    have hgap : 0 < oneDimGap (-1 / 2) x := oneDimGap_neg_half_pos hx
    have hden : 0 < oneDimDen x := oneDimDen_pos hx
    positivity

private lemma tendsto_log_add_inv_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log (c + x⁻¹)) atTop (nhds (Real.log c)) := by
  have h1 : Tendsto (fun x : ℝ ↦ c + x⁻¹) atTop (nhds (c + 0)) :=
    tendsto_const_nhds.add tendsto_inv_atTop_zero
  rw [add_zero] at h1
  exact (Real.continuousAt_log hc.ne').tendsto.comp h1

private lemma tendsto_log_div_log_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log (c + x⁻¹) / Real.log x) atTop (nhds 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  simpa [div_eq_mul_inv] using (tendsto_log_add_inv_atTop hc).mul hinv

private lemma log_one_add_mul_eq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.log (1 + c * x) = Real.log x + Real.log (c + x⁻¹) := by
  have harg : 1 + c * x = x * (c + x⁻¹) := by
    field_simp [hx.ne']
    ring
  have hcx : 0 < c + x⁻¹ := by positivity
  rw [harg, Real.log_mul hx.ne' hcx.ne']

/-- At `ν = -1 / 2`, `oneDimRatio (-1 / 2) x` converges to `1 / 2` as `x → ∞`. -/
theorem tendsto_oneDimRatio_neg_half_atTop :
    Tendsto (oneDimRatio (-1 / 2)) atTop (nhds (1 / 2)) := by
  have hrew :
      oneDimRatio (-1 / 2) =ᶠ[atTop] fun x ↦
        (1 + (3 * Real.log (1 / 3 + x⁻¹) - 2 * Real.log (1 / 2 + x⁻¹)) / Real.log x) /
          (2 + (3 * Real.log (1 / 3 + x⁻¹) - Real.log (1 + x⁻¹)) / Real.log x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have hnum :
        oneDimNum (-1 / 2) x =
          Real.log x + (3 * Real.log (1 / 3 + x⁻¹) - 2 * Real.log (1 / 2 + x⁻¹)) := by
      rw [oneDimNum_def]
      have hz : (1 + 2 * (-1 / 2 : ℝ)) / 3 * x = 0 := by ring
      have hh : (1 - (-1 / 2 : ℝ)) / 3 * x = (1 / 2) * x := by ring
      have ht : x / 3 = (1 / 3) * x := by ring
      rw [hz, hh, ht, add_zero, Real.log_one, sub_zero,
        log_one_add_mul_eq (by norm_num) hx0, log_one_add_mul_eq (by norm_num) hx0]
      ring
    have hden :
        oneDimDen x =
          2 * Real.log x + (3 * Real.log (1 / 3 + x⁻¹) - Real.log (1 + x⁻¹)) := by
      rw [oneDimDen_def]
      have ht : x / 3 = (1 / 3) * x := by ring
      have ho : x = (1 : ℝ) * x := by ring
      rw [ht, log_one_add_mul_eq (by norm_num) hx0]
      conv_lhs => rhs; rw [ho, log_one_add_mul_eq one_pos hx0]
      ring
    rw [oneDimRatio_def, hnum, hden]
    field_simp [hlogx]
  have htop :
      Tendsto
        (fun x ↦
          (3 * Real.log (1 / 3 + x⁻¹) - 2 * Real.log (1 / 2 + x⁻¹)) / Real.log x)
        atTop (nhds 0) := by
    have ha := (tendsto_log_div_log_atTop (c := 1 / 3) (by norm_num)).const_mul 3
    have hb := (tendsto_log_div_log_atTop (c := 1 / 2) (by norm_num)).const_mul 2
    simpa [sub_div, mul_div_assoc] using ha.sub hb
  have hbot :
      Tendsto
        (fun x ↦
          (3 * Real.log (1 / 3 + x⁻¹) - Real.log (1 + x⁻¹)) / Real.log x)
        atTop (nhds 0) := by
    have ha := (tendsto_log_div_log_atTop (c := 1 / 3) (by norm_num)).const_mul 3
    have hb := tendsto_log_div_log_atTop (c := 1) (by norm_num)
    simpa [sub_div, mul_div_assoc] using ha.sub hb
  refine Tendsto.congr' hrew.symm ?_
  have hnum_lim :
      Tendsto
        (fun x ↦ 1 + (3 * Real.log (1 / 3 + x⁻¹) - 2 * Real.log (1 / 2 + x⁻¹)) / Real.log x)
        atTop (nhds (1 + 0)) := tendsto_const_nhds.add htop
  have hden_lim :
      Tendsto
        (fun x ↦ 2 + (3 * Real.log (1 / 3 + x⁻¹) - Real.log (1 + x⁻¹)) / Real.log x)
        atTop (nhds (2 + 0)) := tendsto_const_nhds.add hbot
  rw [add_zero] at hnum_lim hden_lim
  exact hnum_lim.div hden_lim two_ne_zero

/-- For every `0 < x`, `oneDimRatio (-1 / 2) x < 1 / 2`. -/
theorem oneDimRatio_neg_half_lt_half {x : ℝ} (hx : 0 < x) :
    oneDimRatio (-1 / 2) x < 1 / 2 := by
  have hle : ∀ y > 0, oneDimRatio (-1 / 2) y ≤ 1 / 2 := fun y hy ↦ by
    refine ge_of_tendsto tendsto_oneDimRatio_neg_half_atTop ?_
    filter_upwards [eventually_ge_atTop y] with z hz
    rcases hz.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_oneDimRatio_neg_half hy (hy.trans hlt) hlt).le
  have hx1 : 0 < x + 1 := by linarith
  have hlt : oneDimRatio (-1 / 2) x < oneDimRatio (-1 / 2) (x + 1) :=
    strictMonoOn_oneDimRatio_neg_half hx hx1 (by linarith)
  exact hlt.trans_le (hle (x + 1) hx1)

/-- At `ν = -1 / 2`, the optimal constant equals `1 / 2`. -/
theorem optConst_neg_half : optConst (-1 / 2) = 1 / 2 := by
  apply le_antisymm
  · rw [optConst_def]
    refine csSup_le ⟨oneDimRatio (-1 / 2) 1, 1, zero_lt_one, rfl⟩ ?_
    rintro y ⟨x, hx, rfl⟩
    exact (oneDimRatio_neg_half_lt_half hx).le
  · refine le_of_tendsto tendsto_oneDimRatio_neg_half_atTop ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact oneDimRatio_le_optConst (by norm_num) (by norm_num) hx

/-- Strict gap between `optConst (-1 / 2)` and Yun's bound `max (-2 * (-1 / 2)) (-1 / 2) = 1`. -/
theorem optConst_neg_half_lt_max :
    optConst (-1 / 2) < max (-2 * (-1 / 2 : ℝ)) (-1 / 2) := by
  rw [optConst_neg_half]
  norm_num

private noncomputable def peakX (ν : ℝ) : ℝ :=
  Real.sqrt ((4 + 2 * ν) / (1 + 2 * ν)) - 1

private lemma peakX_pos {ν : ℝ} (hν0 : -1 / 2 < ν) : 0 < peakX ν := by
  have hpos : 0 < 1 + 2 * ν := by linarith
  have hgt : 1 < (4 + 2 * ν) / (1 + 2 * ν) := by
    rw [one_lt_div hpos]
    linarith
  have hsqrt : 1 < Real.sqrt ((4 + 2 * ν) / (1 + 2 * ν)) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  dsimp [peakX]
  linarith

private lemma peakX_factor {ν x : ℝ} (hν0 : -1 / 2 < ν) :
    (4 + 2 * ν) / 3 - (1 + 2 * ν) / 3 * (1 + x) ^ 2 =
      (1 + 2 * ν) / 3 * (peakX ν - x) * (peakX ν + x + 2) := by
  have hpos : 0 < 1 + 2 * ν := by linarith
  have h4pos : 0 < 4 + 2 * ν := by linarith
  have hnonneg : 0 ≤ (4 + 2 * ν) / (1 + 2 * ν) := div_nonneg h4pos.le hpos.le
  have hsq : (peakX ν + 1) ^ 2 = (4 + 2 * ν) / (1 + 2 * ν) := by
    dsimp [peakX]
    rw [sub_add_cancel, Real.sq_sqrt hnonneg]
  have h4 : (4 + 2 * ν) / 3 = (1 + 2 * ν) / 3 * (peakX ν + 1) ^ 2 := by
    rw [hsq]
    field_simp [hpos.ne']
  rw [h4]
  ring

private lemma deriv_oneDimGap_aux_pos {ν x : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1)
    (hνne : ν ≠ 0) (hx0 : 0 < x) :
    0 < oneDimDen x ∧ 0 < ν ^ 2 * ((1 - ν) / 3) ∧
      0 < (1 + 2 * ν) / 3 * (peakX ν + x + 2) ∧
      0 < (1 + (1 + 2 * ν) / 3 * x) ^ 2 * (1 + (1 - ν) / 3 * x) ^ 2 := by
  have hden : 0 < oneDimDen x := oneDimDen_pos hx0
  have hν2 : 0 < ν ^ 2 := sq_pos_of_ne_zero hνne
  have ha : 0 < 1 + 2 * ν := by linarith
  have hb : 0 < 1 - ν := by linarith
  have hpx2 : 0 < peakX ν + x + 2 := by linarith [peakX_pos hν0]
  have h3 : 0 < 1 + (1 + 2 * ν) / 3 * x := one_add_mul_pos_of_nonneg (by linarith) hx0.le
  have h4 : 0 < 1 + (1 - ν) / 3 * x := one_add_mul_pos_of_nonneg (by linarith) hx0.le
  exact ⟨hden, by positivity, by positivity, by positivity⟩

private lemma deriv_oneDimGap_pos_of_lt_peakX {ν x : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1)
    (hνne : ν ≠ 0) (hx0 : 0 < x) (hx : x < peakX ν) :
    0 < deriv (oneDimGap ν) x := by
  rw [(hasDerivAt_oneDimGap hν0.le hν1.le hx0.le).deriv, peakX_factor hν0]
  obtain ⟨hden, hcoef, hlin, hquad⟩ := deriv_oneDimGap_aux_pos hν0 hν1 hνne hx0
  have hpx : 0 < peakX ν - x := by linarith
  have hmul :
      oneDimDen x * (ν ^ 2 * ((1 - ν) / 3) * ((1 + 2 * ν) / 3 * (peakX ν - x) *
        (peakX ν + x + 2)) /
        ((1 + (1 + 2 * ν) / 3 * x) ^ 2 * (1 + (1 - ν) / 3 * x) ^ 2)) =
        oneDimDen x * (ν ^ 2 * ((1 - ν) / 3) *
          ((peakX ν - x) * ((1 + 2 * ν) / 3 * (peakX ν + x + 2))) /
          ((1 + (1 + 2 * ν) / 3 * x) ^ 2 * (1 + (1 - ν) / 3 * x) ^ 2)) := by ring
  rw [hmul]
  positivity

private lemma deriv_oneDimGap_neg_of_peakX_lt {ν x : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1)
    (hνne : ν ≠ 0) (hx : peakX ν < x) :
    deriv (oneDimGap ν) x < 0 := by
  have hx0 : 0 < x := (peakX_pos hν0).trans hx
  rw [(hasDerivAt_oneDimGap hν0.le hν1.le hx0.le).deriv, peakX_factor hν0]
  obtain ⟨hden, hcoef, hlin, hquad⟩ := deriv_oneDimGap_aux_pos hν0 hν1 hνne hx0
  have hpx : peakX ν - x < 0 := by linarith
  have hneg : (1 + 2 * ν) / 3 * (peakX ν - x) * (peakX ν + x + 2) < 0 := by
    have heq : (1 + 2 * ν) / 3 * (peakX ν - x) * (peakX ν + x + 2) =
        (peakX ν - x) * ((1 + 2 * ν) / 3 * (peakX ν + x + 2)) := by ring
    rw [heq]
    exact mul_neg_of_neg_of_pos hpx hlin
  exact mul_neg_of_pos_of_neg hden (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcoef hneg) hquad)

private lemma oneDimGap_pos_on_Ioc_peakX {ν x : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1)
    (hνne : ν ≠ 0) (hx0 : 0 < x) (hx : x ≤ peakX ν) :
    0 < oneDimGap ν x := by
  have hmono : StrictMonoOn (oneDimGap ν) (Set.Icc 0 (peakX ν)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (peakX ν)) ?_ ?_
    · intro y hy
      exact (hasDerivAt_oneDimGap hν0.le hν1.le hy.1).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact deriv_oneDimGap_pos_of_lt_peakX hν0 hν1 hνne hy.1 hy.2
  rw [← oneDimGap_zero ν]
  exact hmono ⟨le_rfl, (peakX_pos hν0).le⟩ ⟨hx0.le, hx⟩ hx0

private lemma strictAntiOn_oneDimGap_Ici_peakX {ν : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1)
    (hνne : ν ≠ 0) : StrictAntiOn (oneDimGap ν) (Set.Ici (peakX ν)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (peakX ν)) ?_ ?_
  · intro y hy
    rw [Set.mem_Ici] at hy
    have hy0 : 0 ≤ y := (peakX_pos hν0).le.trans hy
    exact (hasDerivAt_oneDimGap hν0.le hν1.le hy0).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici, Set.mem_Ioi] at hy
    exact deriv_oneDimGap_neg_of_peakX_lt hν0 hν1 hνne hy

private lemma tendsto_log_one_add_mul_div_id_atTop (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log (1 + c * x) / x) atTop (nhds 0) := by
  have hcongr :
      (fun x : ℝ ↦ Real.log (1 + c * x) / x) =ᶠ[atTop] fun x : ℝ ↦
        Real.log x / x + Real.log (c + x⁻¹) * x⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [log_one_add_mul_eq hc hx]
    ring
  refine Tendsto.congr' hcongr.symm ?_
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ ↦ Real.log (c + x⁻¹) * x⁻¹) atTop (nhds (Real.log c * 0)) :=
    (tendsto_log_add_inv_atTop hc).mul tendsto_inv_atTop_zero
  rw [mul_zero] at h2
  simpa using h1.add h2

private lemma tendsto_oneDimDen_mul_auxRatio_atTop {ν : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1) :
    Tendsto (fun x : ℝ ↦ oneDimDen x * oneDimAuxRatio ν x) atTop (nhds 0) := by
  have ha : 0 < (1 + 2 * ν) / 3 := by linarith
  have hb : 0 < (1 - ν) / 3 := by linarith
  have hden : Tendsto (fun x : ℝ ↦ oneDimDen x / x) atTop (nhds 0) := by
    have hcongr :
        (fun x : ℝ ↦ oneDimDen x / x) =ᶠ[atTop] fun x : ℝ ↦
          3 * (Real.log (1 + (1 / 3) * x) / x) - Real.log (1 + 1 * x) / x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      rw [oneDimDen_def]
      ring_nf
    refine Tendsto.congr' hcongr.symm ?_
    have h1 := (tendsto_log_one_add_mul_div_id_atTop (1 / 3) (by norm_num)).const_mul 3
    have h2 := tendsto_log_one_add_mul_div_id_atTop 1 one_pos
    simpa using h1.sub h2
  have haux :
      Tendsto (fun x : ℝ ↦ x * oneDimAuxRatio ν x) atTop
        (nhds (ν ^ 2 * 1 / (((1 + 2 * ν) / 3) * ((1 - ν) / 3)))) := by
    have hcongr :
        (fun x : ℝ ↦ x * oneDimAuxRatio ν x) =ᶠ[atTop] fun x : ℝ ↦
          ν ^ 2 * (x⁻¹ + 1) / ((x⁻¹ + (1 + 2 * ν) / 3) * (x⁻¹ + (1 - ν) / 3)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp [oneDimAuxRatio]
      field_simp [hx.ne']
    refine Tendsto.congr' hcongr.symm ?_
    have hn : Tendsto (fun x : ℝ ↦ ν ^ 2 * (x⁻¹ + 1)) atTop (nhds (ν ^ 2 * (0 + 1))) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.add tendsto_const_nhds)
    have hd1 : Tendsto (fun x : ℝ ↦ x⁻¹ + (1 + 2 * ν) / 3) atTop (nhds (0 + (1 + 2 * ν) / 3)) :=
      tendsto_inv_atTop_zero.add tendsto_const_nhds
    have hd2 : Tendsto (fun x : ℝ ↦ x⁻¹ + (1 - ν) / 3) atTop (nhds (0 + (1 - ν) / 3)) :=
      tendsto_inv_atTop_zero.add tendsto_const_nhds
    rw [zero_add] at hn hd1 hd2
    exact hn.div (hd1.mul hd2) (mul_ne_zero ha.ne' hb.ne')
  have hcongr :
      (fun x : ℝ ↦ oneDimDen x * oneDimAuxRatio ν x) =ᶠ[atTop] fun x : ℝ ↦
        (oneDimDen x / x) * (x * oneDimAuxRatio ν x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  refine Tendsto.congr' hcongr.symm ?_
  simpa using hden.mul haux

private lemma tendsto_oneDimGap_atTop {ν : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1) :
    Tendsto (oneDimGap ν) atTop (nhds (Real.log ((1 + 2 * ν) * (1 - ν) ^ 2))) := by
  have ha : 0 < (1 + 2 * ν) / 3 := by linarith
  have hb : 0 < (1 - ν) / 3 := by linarith
  have hc : 0 < (1 : ℝ) / 3 := by norm_num
  have hnum_lim :
      Tendsto (oneDimNum ν) atTop
        (nhds (3 * Real.log (1 / 3) - Real.log ((1 + 2 * ν) / 3) -
          2 * Real.log ((1 - ν) / 3))) := by
    have hcongr :
        oneDimNum ν =ᶠ[atTop] fun x : ℝ ↦
          3 * Real.log (1 / 3 + x⁻¹) - Real.log ((1 + 2 * ν) / 3 + x⁻¹) -
            2 * Real.log ((1 - ν) / 3 + x⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [oneDimNum_def]
      have ht : x / 3 = (1 / 3) * x := by ring
      rw [ht, log_one_add_mul_eq hc hx, log_one_add_mul_eq ha hx, log_one_add_mul_eq hb hx]
      ring
    refine Tendsto.congr' hcongr.symm ?_
    exact (((tendsto_log_add_inv_atTop hc).const_mul 3).sub
      (tendsto_log_add_inv_atTop ha)).sub
      ((tendsto_log_add_inv_atTop hb).const_mul 2)
  have hlim_eq :
      -(3 * Real.log (1 / 3) - Real.log ((1 + 2 * ν) / 3) - 2 * Real.log ((1 - ν) / 3)) =
        Real.log ((1 + 2 * ν) * (1 - ν) ^ 2) := by
    have hpos_prod : 0 < ((1 + 2 * ν) / 3) * ((1 - ν) / 3) ^ 2 := mul_pos ha (sq_pos_of_pos hb)
    have hlog3 : 3 * Real.log (1 / 3 : ℝ) = Real.log ((1 / 3 : ℝ) ^ 3) := by
      rw [Real.log_pow]; norm_num
    have hlog2 : 2 * Real.log ((1 - ν) / 3) = Real.log (((1 - ν) / 3) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [hlog3, hlog2, sub_sub, ← Real.log_mul ha.ne' (sq_pos_of_pos hb).ne',
      ← Real.log_div (by norm_num : (1 / 3 : ℝ) ^ 3 ≠ 0) hpos_prod.ne']
    have hdiv : ((1 / 3 : ℝ) ^ 3) / (((1 + 2 * ν) / 3) * ((1 - ν) / 3) ^ 2) =
        ((1 + 2 * ν) * (1 - ν) ^ 2)⁻¹ := by
      field_simp [ha.ne', hb.ne']
    rw [hdiv, Real.log_inv, neg_neg]
  have hgap :
      Tendsto (oneDimGap ν) atTop
        (nhds (0 - (3 * Real.log (1 / 3) - Real.log ((1 + 2 * ν) / 3) -
          2 * Real.log ((1 - ν) / 3)))) :=
    (tendsto_oneDimDen_mul_auxRatio_atTop hν0 hν1).sub hnum_lim
  rw [zero_sub, hlim_eq] at hgap
  exact hgap

private lemma exists_oneDimGap_root {ν : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1) (hνne : ν ≠ 0) :
    ∃ x : ℝ, peakX ν < x ∧ oneDimGap ν x = 0 := by
  have hlim := tendsto_oneDimGap_atTop hν0 hν1
  have hL_pos : 0 < (1 + 2 * ν) * (1 - ν) ^ 2 := by
    have ha : 0 < 1 + 2 * ν := by linarith
    have hb : 0 < 1 - ν := by linarith
    positivity
  have hL_lt_one : (1 + 2 * ν) * (1 - ν) ^ 2 < 1 := by
    have hsub : 1 - (1 + 2 * ν) * (1 - ν) ^ 2 = ν ^ 2 * (3 - 2 * ν) := by ring
    rw [← sub_pos, hsub]
    have hν2 : 0 < ν ^ 2 := sq_pos_of_ne_zero hνne
    have h3 : 0 < 3 - 2 * ν := by linarith
    positivity
  have hlog_neg : Real.log ((1 + 2 * ν) * (1 - ν) ^ 2) < 0 := Real.log_neg hL_pos hL_lt_one
  have hev : ∀ᶠ x in atTop, oneDimGap ν x < 0 :=
    hlim.eventually (Iio_mem_nhds hlog_neg)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  set b := max M (peakX ν + 1)
  have hpb : peakX ν < b := (lt_add_one (peakX ν)).trans_le (le_max_right _ _)
  have hMb : oneDimGap ν b < 0 := hM b (le_max_left _ _)
  have hp_pos : 0 < oneDimGap ν (peakX ν) :=
    oneDimGap_pos_on_Ioc_peakX hν0 hν1 hνne (peakX_pos hν0) le_rfl
  have hcont : ContinuousOn (oneDimGap ν) (Set.Icc (peakX ν) b) := by
    intro y hy
    have hy0 : 0 ≤ y := (peakX_pos hν0).le.trans hy.1
    exact (hasDerivAt_oneDimGap hν0.le hν1.le hy0).continuousAt.continuousWithinAt
  obtain ⟨x, hxmem, hxeq⟩ := intermediate_value_Ioo' hpb.le hcont ⟨hMb, hp_pos⟩
  exact ⟨x, hxmem.1, hxeq⟩

private lemma oneDimGap_eq_zero_iff_crit {ν x : ℝ} (hν0 : -1 / 2 ≤ ν) (hν1 : ν ≤ 1)
    (hx : 0 < x) :
    oneDimGap ν x = 0 ↔
      oneDimNum ν x / oneDimDen x = deriv (oneDimNum ν) x / deriv oneDimDen x := by
  rw [deriv_oneDimNum_div_deriv_oneDimDen hν0 hν1 hx]
  change oneDimDen x * oneDimAuxRatio ν x - oneDimNum ν x = 0 ↔
    oneDimNum ν x / oneDimDen x = oneDimAuxRatio ν x
  have hden : oneDimDen x ≠ 0 := (oneDimDen_pos hx).ne'
  rw [sub_eq_zero, eq_comm, div_eq_iff hden, mul_comm]

private lemma oneDimGap_sign_of_root {ν x₀ : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1)
    (hνne : ν ≠ 0) (hx₀_pos : 0 < x₀) (hx₀_eq : oneDimGap ν x₀ = 0) :
    (∀ y, 0 < y → y < x₀ → 0 < oneDimGap ν y) ∧
      (∀ y, x₀ < y → oneDimGap ν y < 0) := by
  have hanti := strictAntiOn_oneDimGap_Ici_peakX hν0 hν1 hνne
  have hpx_lt : peakX ν < x₀ := by
    by_contra hle
    push Not at hle
    exact (oneDimGap_pos_on_Ioc_peakX hν0 hν1 hνne hx₀_pos hle).ne' hx₀_eq
  refine ⟨fun y hy0 hyx ↦ ?_, fun y hxy ↦ ?_⟩
  · rcases le_or_gt y (peakX ν) with hyp | hyp
    · exact oneDimGap_pos_on_Ioc_peakX hν0 hν1 hνne hy0 hyp
    · have hgt := hanti hyp.le hpx_lt.le hyx
      rwa [hx₀_eq] at hgt
  · have hlt := hanti hpx_lt.le (hpx_lt.le.trans hxy.le) hxy
    rwa [hx₀_eq] at hlt

/-- For `-1 / 2 < ν < 1` with `ν ≠ 0`, there exists a unique `0 < x` satisfying the critical-point
equation `oneDimNum ν x / oneDimDen x = deriv (oneDimNum ν) x / deriv oneDimDen x`. -/
theorem existsUnique_oneDimRatio_crit {ν : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1) (hνne : ν ≠ 0) :
    ∃! x : ℝ, 0 < x ∧ oneDimNum ν x / oneDimDen x = deriv (oneDimNum ν) x / deriv oneDimDen x := by
  obtain ⟨x₀, hx₀p, hx₀eq⟩ := exists_oneDimGap_root hν0 hν1 hνne
  have hx₀_pos : 0 < x₀ := (peakX_pos hν0).trans hx₀p
  have hsign := oneDimGap_sign_of_root hν0 hν1 hνne hx₀_pos hx₀eq
  refine ⟨x₀, ⟨hx₀_pos, (oneDimGap_eq_zero_iff_crit hν0.le hν1.le hx₀_pos).mp hx₀eq⟩, ?_⟩
  rintro y ⟨hy0, hycrit⟩
  have hygap : oneDimGap ν y = 0 :=
    (oneDimGap_eq_zero_iff_crit hν0.le hν1.le hy0).mpr hycrit
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · exact ((hsign.1 y hy0 hlt).ne' hygap).elim
  · rfl
  · exact ((hsign.2 y hgt).ne hygap).elim

/-- For `-1 / 2 < ν < 1` with `ν ≠ 0`, any positive critical point `x` uniquely maximizes
`oneDimRatio ν` on `(0, ∞)` and achieves `optConst ν = oneDimRatio ν x`. -/
theorem optConst_eq_oneDimRatio_of_crit {ν x : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1)
    (hνne : ν ≠ 0) (hx : 0 < x)
    (hcrit : oneDimNum ν x / oneDimDen x = deriv (oneDimNum ν) x / deriv oneDimDen x) :
    optConst ν = oneDimRatio ν x ∧ ∀ y ∈ Set.Ioi 0, y ≠ x → oneDimRatio ν y < oneDimRatio ν x := by
  have hgap : oneDimGap ν x = 0 :=
    (oneDimGap_eq_zero_iff_crit hν0.le hν1.le hx).mpr hcrit
  obtain ⟨hpos_left, hneg_right⟩ := oneDimGap_sign_of_root hν0 hν1 hνne hx hgap
  have hmono_left : StrictMonoOn (oneDimRatio ν) (Set.Ioc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x) ?_ ?_
    · intro y hy
      exact (hasDerivAt_oneDimRatio hν0.le hν1.le hy.1).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioc] at hy
      rw [deriv_oneDimRatio_eq_mul_oneDimGap hν0.le hν1.le hy.1]
      have hden' : 0 < deriv oneDimDen y := deriv_oneDimDen_pos hy.1
      have hgap' : 0 < oneDimGap ν y := hpos_left y hy.1 hy.2
      have hden : 0 < oneDimDen y := oneDimDen_pos hy.1
      positivity
  have hanti_right : StrictAntiOn (oneDimRatio ν) (Set.Ici x) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici x) ?_ ?_
    · intro y hy
      rw [Set.mem_Ici] at hy
      exact (hasDerivAt_oneDimRatio hν0.le hν1.le (hx.trans_le hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici, Set.mem_Ioi] at hy
      rw [deriv_oneDimRatio_eq_mul_oneDimGap hν0.le hν1.le (hx.trans hy)]
      have hden' : 0 < deriv oneDimDen y := deriv_oneDimDen_pos (hx.trans hy)
      have hgap' : oneDimGap ν y < 0 := hneg_right y hy
      have hden : 0 < oneDimDen y := oneDimDen_pos (hx.trans hy)
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hden' hgap') (sq_pos_of_pos hden)
  have hmax : ∀ y ∈ Set.Ioi 0, y ≠ x → oneDimRatio ν y < oneDimRatio ν x := by
    intro y hy hyne
    rw [Set.mem_Ioi] at hy
    rcases hyne.lt_or_gt with hlt | hgt
    · exact hmono_left ⟨hy, hlt.le⟩ ⟨hx, le_rfl⟩ hlt
    · exact hanti_right (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt
  refine ⟨?_, hmax⟩
  apply le_antisymm
  · rw [optConst_def]
    refine csSup_le ⟨oneDimRatio ν x, x, hx, rfl⟩ ?_
    rintro z ⟨y, hy, rfl⟩
    rcases eq_or_ne y x with rfl | hyne
    · exact le_rfl
    · exact (hmax y hy hyne).le
  · exact oneDimRatio_le_optConst hν0.le hν1 hx

/-- For `-1 / 2 < ν < 1` with `ν ≠ 0`, there exists `x > 0` satisfying the critical-point
equation and attaining `optConst ν = oneDimRatio ν x`. -/
theorem exists_optConst_eq_oneDimRatio_crit {ν : ℝ} (hν0 : -1 / 2 < ν) (hν1 : ν < 1)
    (hνne : ν ≠ 0) :
    ∃ x : ℝ, 0 < x ∧
      (oneDimNum ν x / oneDimDen x = deriv (oneDimNum ν) x / deriv oneDimDen x) ∧
      optConst ν = oneDimRatio ν x := by
  obtain ⟨x, ⟨hx, hcrit⟩, -⟩ := existsUnique_oneDimRatio_crit hν0 hν1 hνne
  exact ⟨x, hx, hcrit, (optConst_eq_oneDimRatio_of_crit hν0 hν1 hνne hx hcrit).1⟩

end Papers.arxiv_2104_14328
