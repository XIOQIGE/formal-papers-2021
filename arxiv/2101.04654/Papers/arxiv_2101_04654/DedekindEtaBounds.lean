module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "On the
   growth and zeros of polynomials attached to arithmetic functions", arXiv:2101.04654,
   https://arxiv.org/abs/2101.04654. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04654.DedekindEta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Quantitative Growth Bounds and Zero-Free Regions for D'Arcais Polynomials

Formalization of the Section 3.4 quantitative estimates, Table 4, Corollary `top`, Remark (a)-(c),
Proposition (`κ = 10.815`), Introduction Eq (`improve`) (`κ = 10.82`), and quadratic non-vanishing /
negative-ray sign bounds (`r > n^2 - 1`, `x < -(n^2 + 1)`) of Heim and Neuhauser
(`arXiv:2101.04654`).

## Main declarations

* `one_add_log_le_div_four_add_log_four`, `log_four_lt_three_halves`, `sigma_one_le_choose_two`,
  `sigma1_abs_diff_le_four_mul_choose`: upper bounds on $\sigma(k)$ (via
  `ArithmeticFunction.sigma_one_le_mul_one_add_log` from
  `PaperLib.Combinatorics.Enumerative.DArcais`) and $|\sigma(k+1) - 3\sigma(k)|$ for $k \ge 4$.
* `table4_sigma1_diff_values`, `table4_sigma1_diff_norms`: exact Table 4 values of
  $|\sigma(k+1) - 3\sigma(k)|$ for $1 \le k \le 14$.
* `gTwoRadius_sigma1_ge_one`, `gTwoSeries_sigma1_le_deg7`, `gTwoSeries_sigma1_le_deg11`:
  convergence radius and closed-form polynomial/rational majorants for $G_2(T)$ with $g = \sigma$.
* `gTwoSeries_sigma1_at_two_elevenths`, `dArcais_ne_zero_cor_top`,
  `dArcais_real_sign_cor_top`, `attachedPoly_sigma1_remark_a`, `kappaB_cor_top_bounds`:
  Corollary `top` ($\varepsilon = 3/14$, $T = 2/11$, $\kappa = 119/11$) and Remarks (a)--(c).
* `gTwoSeries_sigma1_at_prop`, `dArcais_ne_zero_prop`, `dArcais_real_sign_prop`,
  `etaPowerCoeff_ne_zero_of_gt_10815`, `etaPowerCoeff_ne_zero_improve`:
  Proposition ($\varepsilon = 0.217$, $T = 0.18289$, $\kappa = 10.815$) and Eq (`improve`)
  ($\kappa = 10.82$).
* `dArcais_real_sign_neg_sq_sub_one`, `dArcais_real_sign_neg_sq_add_one`,
  `etaPowerCoeff_ne_zero_of_gt_sq_sub_one`, `table5_dArcais_small_minimal_zeros`: alternating-sign
  bound on $x < -(n^2 + 1)$, quadratic non-vanishing $a_n(r) \ne 0$ for $r > n^2 - 1$, and exact
  minimal real part of complex zeros of $P_n^{\sigma}(x)$ for $n = 1, 2, 3, 4$ (Table 5).

## Source correspondence

* `main.tex` (`arXiv:2101.04654`):
  * Section 3.4, Corollary `top`, and L871--901:
    `ArithmeticFunction.sigma_one_le_mul_one_add_log`,
    `one_add_log_le_div_four_add_log_four`, `log_four_lt_three_halves`, `sigma_one_le_choose_two`,
    `gTwoSeries_sigma1_le_deg7`, `gTwoSeries_sigma1_at_two_elevenths`,
    `dArcais_ne_zero_cor_top`, `dArcais_real_sign_cor_top`.
  * Section 3.4, Remark (a)--(c) (L902--912): `attachedPoly_sigma1_remark_a`,
    `kappaB_cor_top_bounds`.
  * Section 3.4, Proposition (`κ = 10.815`, L915--961) and Table 4 (L964--999):
    `table4_sigma1_diff_values`, `table4_sigma1_diff_norms`, `gTwoSeries_sigma1_le_deg11`,
    `gTwoSeries_sigma1_at_prop`, `dArcais_ne_zero_prop`, `dArcais_real_sign_prop`.
  * Table 5 (`roots`, L1243--1246): `table5_dArcais_small_minimal_zeros`.
  * Introduction, Eq (`improve`) (`κ = 10.82`, L177--182), L175 ($r > n^2 - 1$), and L213
    ($(-1)^n P_n^{\sigma}(x) > 0$ for $x < -(n^2 + 1)$):
    `etaPowerCoeff_ne_zero_of_gt_10815`, `etaPowerCoeff_ne_zero_improve`,
    `dArcais_real_sign_neg_sq_sub_one`, `dArcais_real_sign_neg_sq_add_one`,
    `etaPowerCoeff_ne_zero_of_gt_sq_sub_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04654

open Polynomial
open scoped ENNReal

section DivisorAndSeriesBounds

/-- Linear-in-$k$ bound $1 + \ln k \le k/4 + \ln 4$ for $k \ge 4$ (`L883`, `L933`). -/
theorem one_add_log_le_div_four_add_log_four {k : ℕ} (hk : 4 ≤ k) :
    1 + Real.log k ≤ (k : ℝ) / 4 + Real.log 4 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk4_pos : (0 : ℝ) < (k : ℝ) / 4 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hk4_pos
  rw [Real.log_div hk_pos.ne' (by norm_num)] at hlog
  linarith

/-- Sharp rational upper bound $\ln 4 < 3 / 2$. -/
theorem log_four_lt_three_halves : Real.log 4 < 3 / 2 := by
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_cube : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
    pow_lt_pow_left₀ hexp (by norm_num) (by decide)
  have he3 : Real.exp 1 ^ 3 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h16 : (16 : ℝ) < Real.exp 3 := by
    linarith [show (16 : ℝ) < (2.7182818283 : ℝ) ^ 3 by norm_num]
  have he2 : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hsq : (4 : ℝ) ^ 2 < Real.exp (3 / 2) ^ 2 := by
    linarith [show (4 : ℝ) ^ 2 = (16 : ℝ) by norm_num]
  have h4 : (4 : ℝ) < Real.exp (3 / 2) :=
    lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos (3 / 2)).le hsq
  have hlog := Real.log_lt_log (by norm_num) h4
  rwa [Real.log_exp] at hlog

/-- Binomial upper bound $\sigma(k) \le \binom{k + 1}{2}$ for $k \ge 4$ (`L883`, `L933`). -/
theorem sigma_one_le_choose_two {k : ℕ} (hk : 4 ≤ k) :
    (ArithmeticFunction.sigma 1 k : ℝ) ≤ ((k + 1).choose 2 : ℝ) := by
  have h1 := ArithmeticFunction.sigma_one_le_mul_one_add_log (by omega : 1 ≤ k)
  have h2 := one_add_log_le_div_four_add_log_four hk
  have h3 := log_four_lt_three_halves
  have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlin : 1 + Real.log k ≤ ((k : ℝ) + 1) / 2 := by linarith
  have hmul : (k : ℝ) * (1 + Real.log k) ≤ (k : ℝ) * (((k : ℝ) + 1) / 2) :=
    mul_le_mul_of_nonneg_left hlin (by positivity)
  have hch_nat : 2 * (k + 1).choose 2 = (k + 1) * k := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd)
  have hch : (((k + 1).choose 2 : ℕ) : ℝ) = (k : ℝ) * (((k : ℝ) + 1) / 2) := by
    have hch_r : (2 : ℝ) * ((k + 1).choose 2 : ℝ) = ((k : ℝ) + 1) * (k : ℝ) := by
      exact_mod_cast hch_nat
    linarith
  linarith

/-- Majorant $|\sigma(k + 1) - 3\sigma(k)| \le 4 \binom{k + 2}{2}$ for $k \ge 4$
(`L880--884`, `L929--935`). -/
theorem sigma1_abs_diff_le_four_mul_choose {k : ℕ} (hk : 4 ≤ k) :
    ‖sigma1Seq ℂ (k + 1) - sigma1Seq ℂ 2 * sigma1Seq ℂ k‖ ≤
      4 * ((k + 2).choose 2 : ℝ) := by
  have htri :
      ‖sigma1Seq ℂ (k + 1) - sigma1Seq ℂ 2 * sigma1Seq ℂ k‖ ≤
        (ArithmeticFunction.sigma 1 (k + 1) : ℝ) + 3 * (ArithmeticFunction.sigma 1 k : ℝ) := by
    calc
      ‖sigma1Seq ℂ (k + 1) - sigma1Seq ℂ 2 * sigma1Seq ℂ k‖
          ≤ ‖sigma1Seq ℂ (k + 1)‖ + ‖sigma1Seq ℂ 2 * sigma1Seq ℂ k‖ := norm_sub_le _ _
      _ = (ArithmeticFunction.sigma 1 (k + 1) : ℝ) + 3 * (ArithmeticFunction.sigma 1 k : ℝ) := by
          rw [sigma1Seq_apply, sigma1Seq_two, sigma1Seq_apply, norm_mul, Complex.norm_natCast,
            Complex.norm_natCast, Complex.norm_ofNat]
  have hs1 : (ArithmeticFunction.sigma 1 (k + 1) : ℝ) ≤ ((k + 2).choose 2 : ℝ) :=
    sigma_one_le_choose_two (by omega)
  have hs0 : (ArithmeticFunction.sigma 1 k : ℝ) ≤ ((k + 2).choose 2 : ℝ) := by
    refine (sigma_one_le_choose_two hk).trans ?_
    exact_mod_cast Nat.choose_le_choose 2 (Nat.le_succ (k + 1))
  linarith

private lemma sigma1_val_of_lt {i v : ℕ} (hi : i < 15)
    (hv : ([1, 3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28, 14, 24, 24] : List ℕ)[i]? = some v) :
    ArithmeticFunction.sigma 1 (i + 1) = v := by
  have h := congrArg (fun l : List ℕ ↦ l[i]?) sigma1_one_to_fifteen
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, hv] at h
  exact Option.some.inj h

private lemma s1_1 : ArithmeticFunction.sigma 1 1 = 1 := sigma1_val_of_lt (by decide) rfl
private lemma s1_2 : ArithmeticFunction.sigma 1 2 = 3 := sigma1_val_of_lt (by decide) rfl
private lemma s1_3 : ArithmeticFunction.sigma 1 3 = 4 := sigma1_val_of_lt (by decide) rfl
private lemma s1_4 : ArithmeticFunction.sigma 1 4 = 7 := sigma1_val_of_lt (by decide) rfl
private lemma s1_5 : ArithmeticFunction.sigma 1 5 = 6 := sigma1_val_of_lt (by decide) rfl
private lemma s1_6 : ArithmeticFunction.sigma 1 6 = 12 := sigma1_val_of_lt (by decide) rfl
private lemma s1_7 : ArithmeticFunction.sigma 1 7 = 8 := sigma1_val_of_lt (by decide) rfl
private lemma s1_8 : ArithmeticFunction.sigma 1 8 = 15 := sigma1_val_of_lt (by decide) rfl
private lemma s1_9 : ArithmeticFunction.sigma 1 9 = 13 := sigma1_val_of_lt (by decide) rfl
private lemma s1_10 : ArithmeticFunction.sigma 1 10 = 18 := sigma1_val_of_lt (by decide) rfl
private lemma s1_11 : ArithmeticFunction.sigma 1 11 = 12 := sigma1_val_of_lt (by decide) rfl
private lemma s1_12 : ArithmeticFunction.sigma 1 12 = 28 := sigma1_val_of_lt (by decide) rfl
private lemma s1_13 : ArithmeticFunction.sigma 1 13 = 14 := sigma1_val_of_lt (by decide) rfl
private lemma s1_14 : ArithmeticFunction.sigma 1 14 = 24 := sigma1_val_of_lt (by decide) rfl
private lemma s1_15 : ArithmeticFunction.sigma 1 15 = 24 := sigma1_val_of_lt (by decide) rfl

private lemma sigma1_norm_diff_eq (a b : ℤ) (k : ℕ)
    (hk : (ArithmeticFunction.sigma 1 (k + 1) : ℤ) - 3 * (ArithmeticFunction.sigma 1 k : ℤ) = a)
    (hb : |a| = b) :
    ‖sigma1Seq ℂ (k + 1) - sigma1Seq ℂ 2 * sigma1Seq ℂ k‖ = (b : ℝ) := by
  have hc : sigma1Seq ℂ (k + 1) - sigma1Seq ℂ 2 * sigma1Seq ℂ k = ((a : ℝ) : ℂ) := by
    rw [sigma1Seq_apply, sigma1Seq_two, sigma1Seq_apply]
    have ha : ((ArithmeticFunction.sigma 1 (k + 1) : ℂ) - 3 * (ArithmeticFunction.sigma 1 k : ℂ)) =
        (a : ℂ) := by
      exact_mod_cast hk
    simpa using ha
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast hb

private lemma norm_g2_s1_2 : ‖sigma1Seq ℂ 3 - sigma1Seq ℂ 2 * sigma1Seq ℂ 2‖ = 5 :=
  sigma1_norm_diff_eq (-5) 5 2 (by simp [s1_2, s1_3]) (by decide)
private lemma norm_g2_s1_3 : ‖sigma1Seq ℂ 4 - sigma1Seq ℂ 2 * sigma1Seq ℂ 3‖ = 5 :=
  sigma1_norm_diff_eq (-5) 5 3 (by simp [s1_3, s1_4]) (by decide)
private lemma norm_g2_s1_4 : ‖sigma1Seq ℂ 5 - sigma1Seq ℂ 2 * sigma1Seq ℂ 4‖ = 15 :=
  sigma1_norm_diff_eq (-15) 15 4 (by simp [s1_4, s1_5]) (by decide)
private lemma norm_g2_s1_5 : ‖sigma1Seq ℂ 6 - sigma1Seq ℂ 2 * sigma1Seq ℂ 5‖ = 6 :=
  sigma1_norm_diff_eq (-6) 6 5 (by simp [s1_5, s1_6]) (by decide)
private lemma norm_g2_s1_6 : ‖sigma1Seq ℂ 7 - sigma1Seq ℂ 2 * sigma1Seq ℂ 6‖ = 28 :=
  sigma1_norm_diff_eq (-28) 28 6 (by simp [s1_6, s1_7]) (by decide)
private lemma norm_g2_s1_7 : ‖sigma1Seq ℂ 8 - sigma1Seq ℂ 2 * sigma1Seq ℂ 7‖ = 9 :=
  sigma1_norm_diff_eq (-9) 9 7 (by simp [s1_7, s1_8]) (by decide)
private lemma norm_g2_s1_8 : ‖sigma1Seq ℂ 9 - sigma1Seq ℂ 2 * sigma1Seq ℂ 8‖ = 32 :=
  sigma1_norm_diff_eq (-32) 32 8 (by simp [s1_8, s1_9]) (by decide)
private lemma norm_g2_s1_9 : ‖sigma1Seq ℂ 10 - sigma1Seq ℂ 2 * sigma1Seq ℂ 9‖ = 21 :=
  sigma1_norm_diff_eq (-21) 21 9 (by simp [s1_9, s1_10]) (by decide)
private lemma norm_g2_s1_10 : ‖sigma1Seq ℂ 11 - sigma1Seq ℂ 2 * sigma1Seq ℂ 10‖ = 42 :=
  sigma1_norm_diff_eq (-42) 42 10 (by simp [s1_10, s1_11]) (by decide)
private lemma norm_g2_s1_11 : ‖sigma1Seq ℂ 12 - sigma1Seq ℂ 2 * sigma1Seq ℂ 11‖ = 8 :=
  sigma1_norm_diff_eq (-8) 8 11 (by simp [s1_11, s1_12]) (by decide)

/-- Exact verification of Table 4 (`L964--999`): integer values of
$|\sigma(k + 1) - 3\sigma(k)|$ for $1 \le k \le 14$. -/
theorem table4_sigma1_diff_values :
    ((List.range 14).map fun i ↦
        Int.natAbs ((ArithmeticFunction.sigma 1 (i + 2) : ℤ) -
          3 * (ArithmeticFunction.sigma 1 (i + 1) : ℤ))) =
      [0, 5, 5, 15, 6, 28, 9, 32, 21, 42, 8, 70, 18, 48] := by
  have hr : List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by decide
  rw [hr]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd]
  rw [s1_1, s1_2, s1_3, s1_4, s1_5, s1_6, s1_7, s1_8, s1_9, s1_10, s1_11, s1_12, s1_13, s1_14,
    s1_15]
  decide

/-- Complex-norm Table 4 (`L964--999`) values
`‖sigma1Seq ℂ (k + 1) - sigma1Seq ℂ 2 * sigma1Seq ℂ k‖` for $1 \le k \le 14$. -/
theorem table4_sigma1_diff_norms :
    ((List.range 14).map fun i ↦
        ‖sigma1Seq ℂ (i + 2) - sigma1Seq ℂ 2 * sigma1Seq ℂ (i + 1)‖) =
      [0, 5, 5, 15, 6, 28, 9, 32, 21, 42, 8, 70, 18, 48] := by
  have hr : List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by decide
  rw [hr]
  simp only [List.map_cons, List.map_nil]
  have h1 : ‖sigma1Seq ℂ 2 - sigma1Seq ℂ 2 * sigma1Seq ℂ 1‖ = (0 : ℝ) := by simp
  have h12 : ‖sigma1Seq ℂ 13 - sigma1Seq ℂ 2 * sigma1Seq ℂ 12‖ = (70 : ℝ) :=
    sigma1_norm_diff_eq (-70) 70 12 (by simp [s1_12, s1_13]) (by decide)
  have h13 : ‖sigma1Seq ℂ 14 - sigma1Seq ℂ 2 * sigma1Seq ℂ 13‖ = (18 : ℝ) :=
    sigma1_norm_diff_eq (-18) 18 13 (by simp [s1_13, s1_14]) (by decide)
  have h14 : ‖sigma1Seq ℂ 15 - sigma1Seq ℂ 2 * sigma1Seq ℂ 14‖ = (48 : ℝ) :=
    sigma1_norm_diff_eq (-48) 48 14 (by simp [s1_14, s1_15]) (by decide)
  rw [h1, norm_g2_s1_2, norm_g2_s1_3, norm_g2_s1_4, norm_g2_s1_5, norm_g2_s1_6, norm_g2_s1_7,
    norm_g2_s1_8, norm_g2_s1_9, norm_g2_s1_10, norm_g2_s1_11, h12, h13, h14]

private lemma hasSum_choose_two_mul_pow {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    HasSum (fun k : ℕ ↦ ((k + 2).choose 2 : ℝ) * T ^ k) (1 / (1 - T) ^ 3) := by
  have hnorm : ‖T‖ < 1 := by
    rw [Real.norm_of_nonneg hT₀]
    exact hT₁
  simpa using hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hnorm

private lemma gTwoTerm_sigma1_le_four_mul_choose {T : ℝ} (hT₀ : 0 ≤ T) {k : ℕ} (hk : 4 ≤ k) :
    gTwoTerm (sigma1Seq ℂ) T k ≤ 4 * (((k + 2).choose 2 : ℝ) * T ^ k) := by
  rw [gTwoTerm_of_two_le _ _ (by omega)]
  have hbd := sigma1_abs_diff_le_four_mul_choose hk
  calc
    ‖sigma1Seq ℂ (k + 1) - sigma1Seq ℂ 2 * sigma1Seq ℂ k‖ * T ^ k
        ≤ (4 * ((k + 2).choose 2 : ℝ)) * T ^ k := by gcongr
    _ = 4 * (((k + 2).choose 2 : ℝ) * T ^ k) := by ring

private lemma summable_gTwoTerm_sigma1 {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    Summable (gTwoTerm (sigma1Seq ℂ) T) := by
  have hmaj : Summable (fun k : ℕ ↦ 4 * (((k + 2).choose 2 : ℝ) * T ^ k)) :=
    (hasSum_choose_two_mul_pow hT₀ hT₁).summable.mul_left 4
  have hmaj4 : Summable (fun k : ℕ ↦ 4 * (((k + 4 + 2).choose 2 : ℝ) * T ^ (k + 4))) :=
    (summable_nat_add_iff 4).mpr hmaj
  rw [← summable_nat_add_iff 4]
  refine Summable.of_nonneg_of_le (fun k ↦ gTwoTerm_nonneg _ hT₀ (k + 4)) (fun k ↦ ?_) hmaj4
  exact gTwoTerm_sigma1_le_four_mul_choose hT₀ (by omega)

/-- The second growth series $G_2(T)$ for $g = \sigma$ has convergence radius at least `1`. -/
theorem gTwoRadius_sigma1_ge_one : (1 : ℝ≥0∞) ≤ gTwoRadius (sigma1Seq ℂ) := by
  by_contra hlt
  push Not at hlt
  have hne : gTwoRadius (sigma1Seq ℂ) ≠ ⊤ := ne_top_of_lt hlt
  have hr_nn : 0 ≤ (gTwoRadius (sigma1Seq ℂ)).toReal := ENNReal.toReal_nonneg
  have hr_lt : (gTwoRadius (sigma1Seq ℂ)).toReal < 1 := by
    have h := (ENNReal.toReal_lt_toReal hne (by simp)).mpr hlt
    simpa using h
  let T : ℝ := ((gTwoRadius (sigma1Seq ℂ)).toReal + 1) / 2
  have hT₀ : 0 ≤ T := by dsimp [T]; linarith
  have hT₁ : T < 1 := by dsimp [T]; linarith
  have hle_R : ENNReal.ofReal T ≤ gTwoRadius (sigma1Seq ℂ) :=
    le_gTwoRadius_of_summable hT₀ (summable_gTwoTerm_sigma1 hT₀ hT₁)
  have hR_lt_T : gTwoRadius (sigma1Seq ℂ) < ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [T]; linarith)).mpr (by dsimp [T]; linarith)
  exact not_lt_of_ge hle_R hR_lt_T

private lemma tsum_le_tsum_sub_range {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g) (N : ℕ)
    (hrest : ∀ k, N ≤ k → f k ≤ g k) :
    (∑' k : ℕ, f k) ≤ (∑' k : ℕ, g k) - (∑ k ∈ Finset.range N, (g k - f k)) := by
  have hsplit_f :
      (∑' k : ℕ, f k) = (∑ k ∈ Finset.range N, f k) + ∑' k : ℕ, f (k + N) :=
    (hf.sum_add_tsum_nat_add N).symm
  have hsplit_g :
      (∑' k : ℕ, g k) = (∑ k ∈ Finset.range N, g k) + ∑' k : ℕ, g (k + N) :=
    (hg.sum_add_tsum_nat_add N).symm
  have htail : (∑' k : ℕ, f (k + N)) ≤ ∑' k : ℕ, g (k + N) :=
    ((summable_nat_add_iff N).mpr hf).tsum_le_tsum (fun k ↦ hrest (k + N) (by omega))
      ((summable_nat_add_iff N).mpr hg)
  rw [hsplit_f, hsplit_g, Finset.sum_sub_distrib]
  linarith

private lemma choose_two_small :
    Nat.choose 2 2 = 1 ∧ Nat.choose 3 2 = 3 ∧ Nat.choose 4 2 = 6 ∧
      Nat.choose 5 2 = 10 ∧ Nat.choose 6 2 = 15 ∧ Nat.choose 7 2 = 21 ∧
      Nat.choose 8 2 = 28 ∧ Nat.choose 9 2 = 36 ∧ Nat.choose 10 2 = 45 ∧
      Nat.choose 11 2 = 55 ∧ Nat.choose 12 2 = 66 ∧ Nat.choose 13 2 = 78 := by
  decide

/-- Degree-`7` tail majorant for $G_2(T)$ with $g = \sigma$ (`L891--896`):
$G_2(T) \le 4 / (1 - T)^3 - 4 - 12T - 19T^2 - 35T^3 - 45T^4 - 78T^5 - 84T^6 - 135T^7$. -/
theorem gTwoSeries_sigma1_le_deg7 {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    gTwoSeries (sigma1Seq ℂ) T ≤
      4 / (1 - T) ^ 3 - 4 - 12 * T - 19 * T ^ 2 - 35 * T ^ 3 - 45 * T ^ 4 -
        78 * T ^ 5 - 84 * T ^ 6 - 135 * T ^ 7 := by
  have hs := summable_gTwoTerm_sigma1 hT₀ hT₁
  have hmaj_sum : HasSum (fun k : ℕ ↦ 4 * (((k + 2).choose 2 : ℝ) * T ^ k)) (4 / (1 - T) ^ 3) := by
    have h := (hasSum_choose_two_mul_pow hT₀ hT₁).mul_left 4
    rwa [mul_one_div] at h
  have hle := tsum_le_tsum_sub_range hs hmaj_sum.summable 8
    fun k hk ↦ gTwoTerm_sigma1_le_four_mul_choose hT₀ (by omega)
  rw [gTwoSeries_def]
  rw [hmaj_sum.tsum_eq] at hle
  obtain ⟨hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, _, _, _, _⟩ := choose_two_small
  have hfin :
      ∑ k ∈ Finset.range 8,
          (4 * (((k + 2).choose 2 : ℝ) * T ^ k) - gTwoTerm (sigma1Seq ℂ) T k) =
        4 + 12 * T + 19 * T ^ 2 + 35 * T ^ 3 + 45 * T ^ 4 + 78 * T ^ 5 + 84 * T ^ 6 +
          135 * T ^ 7 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [gTwoTerm_lt_two _ _ (by decide), gTwoTerm_lt_two _ _ (by decide),
      gTwoTerm_of_two_le _ _ (by decide), gTwoTerm_of_two_le _ _ (by decide),
      gTwoTerm_of_two_le _ _ (by decide), gTwoTerm_of_two_le _ _ (by decide),
      gTwoTerm_of_two_le _ _ (by decide), gTwoTerm_of_two_le _ _ (by decide),
      norm_g2_s1_2, norm_g2_s1_3, norm_g2_s1_4, norm_g2_s1_5, norm_g2_s1_6, norm_g2_s1_7,
      hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
    norm_num
    ring
  linarith

/-- Degree-`11` tail majorant for $G_2(T)$ with $g = \sigma$ (`L947--952`). -/
theorem gTwoSeries_sigma1_le_deg11 {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    gTwoSeries (sigma1Seq ℂ) T ≤
      4 / (1 - T) ^ 3 - 4 - 12 * T - 19 * T ^ 2 - 35 * T ^ 3 - 45 * T ^ 4 -
        78 * T ^ 5 - 84 * T ^ 6 - 135 * T ^ 7 - 148 * T ^ 8 - 199 * T ^ 9 -
        222 * T ^ 10 - 304 * T ^ 11 := by
  have hs := summable_gTwoTerm_sigma1 hT₀ hT₁
  have hmaj_sum : HasSum (fun k : ℕ ↦ 4 * (((k + 2).choose 2 : ℝ) * T ^ k)) (4 / (1 - T) ^ 3) := by
    have h := (hasSum_choose_two_mul_pow hT₀ hT₁).mul_left 4
    rwa [mul_one_div] at h
  have hle := tsum_le_tsum_sub_range hs hmaj_sum.summable 12
    fun k hk ↦ gTwoTerm_sigma1_le_four_mul_choose hT₀ (by omega)
  rw [gTwoSeries_def]
  rw [hmaj_sum.tsum_eq] at hle
  obtain ⟨hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13⟩ := choose_two_small
  have hfin :
      ∑ k ∈ Finset.range 12,
          (4 * (((k + 2).choose 2 : ℝ) * T ^ k) - gTwoTerm (sigma1Seq ℂ) T k) =
        4 + 12 * T + 19 * T ^ 2 + 35 * T ^ 3 + 45 * T ^ 4 + 78 * T ^ 5 + 84 * T ^ 6 +
          135 * T ^ 7 + 148 * T ^ 8 + 199 * T ^ 9 + 222 * T ^ 10 + 304 * T ^ 11 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [gTwoTerm_lt_two _ _ (by decide), gTwoTerm_lt_two _ _ (by decide),
      gTwoTerm_of_two_le _ _ (by decide), gTwoTerm_of_two_le _ _ (by decide),
      gTwoTerm_of_two_le _ _ (by decide), gTwoTerm_of_two_le _ _ (by decide),
      gTwoTerm_of_two_le _ _ (by decide), gTwoTerm_of_two_le _ _ (by decide),
      gTwoTerm_of_two_le _ _ (by decide), gTwoTerm_of_two_le _ _ (by decide),
      gTwoTerm_of_two_le _ _ (by decide), gTwoTerm_of_two_le _ _ (by decide),
      norm_g2_s1_2, norm_g2_s1_3, norm_g2_s1_4, norm_g2_s1_5, norm_g2_s1_6, norm_g2_s1_7,
      norm_g2_s1_8, norm_g2_s1_9, norm_g2_s1_10, norm_g2_s1_11,
      hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]
    norm_num
    ring
  linarith

end DivisorAndSeriesBounds

section CorollaryTopAndProp

private lemma idSeq_pos_fn : ∀ k, 1 ≤ k → 0 < idSeq ℝ k := fun k hk ↦ by
  simp only [idSeq_apply]
  exact_mod_cast hk

private lemma idSeq_mono_fn : ∀ k, 1 ≤ k → idSeq ℝ k ≤ idSeq ℝ (k + 1) := fun k _ ↦ by
  simp only [idSeq_apply]
  exact_mod_cast Nat.le_succ k

private lemma idSeq_cast_c : (fun k : ℕ ↦ (idSeq ℝ k : ℂ)) = idSeq ℂ := by
  ext k
  simp [idSeq_apply]

private lemma sigma1Seq_cast_c : (fun k : ℕ ↦ (sigma1Seq ℝ k : ℂ)) = sigma1Seq ℂ := by
  ext k
  simp [sigma1Seq_apply]

/-- Quantitative evaluation for Corollary `top` (`L897--900`) at $\varepsilon = 3 / 14$ and
$T = 2 / 11$. -/
theorem gTwoSeries_sigma1_at_two_elevenths :
    gTwoSeries (sigma1Seq ℂ) (2 / 11) ≤ 3043993780 / 14206147659 ∧
      gTwoSeries (sigma1Seq ℂ) (2 / 11) < 3 / 14 ∧
      kappaB (sigma1Seq ℂ) (3 / 14) (2 / 11) = 119 / 11 := by
  have hle := gTwoSeries_sigma1_le_deg7 (T := 2 / 11) (by norm_num) (by norm_num)
  have hval :
      (4 : ℝ) / (1 - 2 / 11) ^ 3 - 4 - 12 * (2 / 11) - 19 * (2 / 11) ^ 2 - 35 * (2 / 11) ^ 3 -
          45 * (2 / 11) ^ 4 - 78 * (2 / 11) ^ 5 - 84 * (2 / 11) ^ 6 - 135 * (2 / 11) ^ 7 =
        3043993780 / 14206147659 := by
    norm_num
  rw [hval] at hle
  have hlt : gTwoSeries (sigma1Seq ℂ) (2 / 11) < 3 / 14 := hle.trans_lt (by norm_num)
  have hκ : kappaB (sigma1Seq ℂ) (3 / 14) (2 / 11) = 119 / 11 := by
    rw [kappaB_def, sigma1Seq_two, Complex.norm_ofNat]
    norm_num
  exact ⟨hle, hlt, hκ⟩

/-- Corollary `top` (`L867--869`): $P_n^{\sigma}(z) \ne 0$ for all $z \in \mathbb{C}$ with
$|z| > \frac{119}{11} (n - 1)$. -/
theorem dArcais_ne_zero_cor_top {n : ℕ} {z : ℂ}
    (hz : (119 / 11 : ℝ) * ((n : ℝ) - 1) < ‖z‖) :
    (Polynomial.dArcais ℂ n).eval z ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hrad : ENNReal.ofReal (2 / 11) < gTwoRadius (sigma1Seq ℂ) := by
      have hlt : ENNReal.ofReal (2 / 11) < (1 : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      exact lt_of_lt_of_le hlt gTwoRadius_sigma1_ge_one
    have hG := gTwoSeries_sigma1_at_two_elevenths.2.1.le
    have hκ := gTwoSeries_sigma1_at_two_elevenths.2.2
    have hm : (119 / 11 : ℝ) * (m : ℝ) < ‖z‖ := by
      have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rwa [hsub] at hz
    have hz' : kappaB (sigma1Seq ℂ) (3 / 14) (2 / 11) * idSeq ℝ ((m + 1) - 1) < ‖z‖ := by
      rw [hκ, Nat.add_sub_cancel, idSeq_apply]
      exact hm
    have hne := eval_attachedPoly_ne_zero_B (sigma1Seq_one ℂ) (by simp [idSeq_apply]) idSeq_pos_fn
      idSeq_mono_fn (by norm_num) (by norm_num) (by norm_num) hrad hG hz'
    rwa [idSeq_cast_c, ← pPoly_def, pPoly_sigma1Seq_eq_dArcais] at hne

/-- Real alternating-sign consequence of Corollary `top`: $(-1)^n P_n^{\sigma}(x) > 0$ for real
$x < -\frac{119}{11} (n - 1)$. -/
theorem dArcais_real_sign_cor_top {n : ℕ} {x : ℝ}
    (hx : x < -(119 / 11 : ℝ) * ((n : ℝ) - 1)) :
    0 < (-1 : ℝ) ^ n * (Polynomial.dArcais ℝ n).eval x := by
  cases n with
  | zero => simp
  | succ m =>
    have hrad : ENNReal.ofReal (2 / 11) < gTwoRadius (fun k ↦ (sigma1Seq ℝ k : ℂ)) := by
      rw [sigma1Seq_cast_c]
      have hlt : ENNReal.ofReal (2 / 11) < (1 : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      exact lt_of_lt_of_le hlt gTwoRadius_sigma1_ge_one
    have hG : gTwoSeries (fun k ↦ (sigma1Seq ℝ k : ℂ)) (2 / 11) ≤ 3 / 14 := by
      rw [sigma1Seq_cast_c]
      exact gTwoSeries_sigma1_at_two_elevenths.2.1.le
    have hm : x < -(119 / 11 : ℝ) * (m : ℝ) := by
      have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rwa [hsub] at hx
    have hx' :
        x < -(kappaB (fun k ↦ (sigma1Seq ℝ k : ℂ)) (3 / 14) (2 / 11)) *
          idSeq ℝ ((m + 1) - 1) := by
      rw [sigma1Seq_cast_c, gTwoSeries_sigma1_at_two_elevenths.2.2, Nat.add_sub_cancel, idSeq_apply]
      exact hm
    have hs := eval_attachedPoly_real_sign_B (sigma1Seq_one ℝ) (by simp [idSeq_apply])
      idSeq_pos_fn idSeq_mono_fn (by norm_num) (by norm_num) (by norm_num) hrad hG hx'
    rwa [← pPoly_def, pPoly_sigma1Seq_eq_dArcais] at hs

/-- Remark (a) (`L905--907`): for any sequence $h$ with $0 < h(n) \le h(n + 1)$, the polynomials
$P_n^{\sigma, h}(x)$ satisfy (B1), (B2), and (B3) with $\varepsilon = 3/14$, $T = 2/11$, and
$\kappa = 119/11$. -/
theorem attachedPoly_sigma1_remark_a {h : ℕ → ℝ} (hh₀ : h 0 = 0)
    (hh_pos : ∀ k, 1 ≤ k → 0 < h k) (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1)) :
    (∀ {n : ℕ} {x : ℂ}, 1 ≤ n → (119 / 11 : ℝ) * h (n - 1) < ‖x‖ →
      ‖(attachedPoly (sigma1Seq ℂ) (fun k ↦ (h k : ℂ)) n).eval x -
          ((x + sigma1Seq ℂ 2 * (h (n - 1) : ℂ)) / (h n : ℂ)) *
            (attachedPoly (sigma1Seq ℂ) (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ <
        (3 / 14 : ℝ) * (‖x‖ / h n) *
          ‖(attachedPoly (sigma1Seq ℂ) (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖) ∧
    (∀ {n : ℕ} {x : ℂ}, 1 ≤ n → (119 / 11 : ℝ) * h (n - 1) < ‖x‖ →
      ((‖x + sigma1Seq ℂ 2 * (h (n - 1) : ℂ)‖ - (3 / 14 : ℝ) * ‖x‖) / h n) *
            ‖(attachedPoly (sigma1Seq ℂ) (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ <
          ‖(attachedPoly (sigma1Seq ℂ) (fun k ↦ (h k : ℂ)) n).eval x‖ ∧
        ‖(attachedPoly (sigma1Seq ℂ) (fun k ↦ (h k : ℂ)) n).eval x‖ <
          ((‖x + sigma1Seq ℂ 2 * (h (n - 1) : ℂ)‖ + (3 / 14 : ℝ) * ‖x‖) / h n) *
            ‖(attachedPoly (sigma1Seq ℂ) (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖) ∧
    (∀ {n : ℕ} {x : ℂ}, (119 / 11 : ℝ) * h (n - 1) < ‖x‖ →
      (attachedPoly (sigma1Seq ℂ) (fun k ↦ (h k : ℂ)) n).eval x ≠ 0) := by
  have hrad : ENNReal.ofReal (2 / 11) < gTwoRadius (sigma1Seq ℂ) := by
    have hlt : ENNReal.ofReal (2 / 11) < (1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact lt_of_lt_of_le hlt gTwoRadius_sigma1_ge_one
  have hG := gTwoSeries_sigma1_at_two_elevenths.2.1.le
  have hκ := gTwoSeries_sigma1_at_two_elevenths.2.2
  refine ⟨fun hn hx ↦ ?_, fun hn hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hκ] at hx
    exact eval_attachedPoly_sub_shift_lt (sigma1Seq_one ℂ) hh₀ hh_pos hh_mono
      (by norm_num) (by norm_num) (by norm_num) hrad hG hn hx
  · rw [← hκ] at hx
    exact norm_eval_attachedPoly_bounds_B (sigma1Seq_one ℂ) hh₀ hh_pos hh_mono
      (by norm_num) (by norm_num) (by norm_num) hrad hG hn hx
  · rw [← hκ] at hx
    exact eval_attachedPoly_ne_zero_B (sigma1Seq_one ℂ) hh₀ hh_pos hh_mono
      (by norm_num) (by norm_num) (by norm_num) hrad hG hx

/-- Remarks (b)--(c) (`L908--911`): $\kappa_{3/14} = 119/11 \in (10.818, 10.819)$ improves the
previous bound $\kappa = 15$ of `[HN20B]`. -/
theorem kappaB_cor_top_bounds :
    kappaB (sigma1Seq ℂ) (3 / 14) (2 / 11) = 119 / 11 ∧
      (10.818 : ℝ) < 119 / 11 ∧ (119 / 11 : ℝ) < 10.819 ∧ (119 / 11 : ℝ) < 15 := by
  refine ⟨gTwoSeries_sigma1_at_two_elevenths.2.2, by norm_num, by norm_num, by norm_num⟩

/-- Proposition (`L915--961`): at $\varepsilon = 0.217$ and $T_\varepsilon = 0.18289$, we have
$G_2(T_\varepsilon) < 0.216998 < \varepsilon$ and $\kappa_\varepsilon < 10.815$. -/
theorem gTwoSeries_sigma1_at_prop :
    gTwoSeries (sigma1Seq ℂ) 0.18289 < 0.216998 ∧
      (0.216998 : ℝ) < 0.217 ∧
      kappaB (sigma1Seq ℂ) 0.217 0.18289 < 10.815 := by
  have hle := gTwoSeries_sigma1_le_deg11 (T := 0.18289) (by norm_num) (by norm_num)
  have hlt : gTwoSeries (sigma1Seq ℂ) 0.18289 < 0.216998 := hle.trans_lt (by norm_num)
  have hκ : kappaB (sigma1Seq ℂ) 0.217 0.18289 < 10.815 := by
    rw [kappaB_def, sigma1Seq_two, Complex.norm_ofNat]
    norm_num
  exact ⟨hlt, by norm_num, hκ⟩

private lemma sigma1_prop_admissible :
    ENNReal.ofReal 0.18289 < gTwoRadius (sigma1Seq ℂ) ∧
      gTwoSeries (sigma1Seq ℂ) 0.18289 ≤ 0.217 ∧
      kappaB (sigma1Seq ℂ) 0.217 0.18289 < 10.815 := by
  have hrad : ENNReal.ofReal 0.18289 < gTwoRadius (sigma1Seq ℂ) := by
    have hlt : ENNReal.ofReal 0.18289 < (1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact lt_of_lt_of_le hlt gTwoRadius_sigma1_ge_one
  have hp := gTwoSeries_sigma1_at_prop
  exact ⟨hrad, (hp.1.trans hp.2.1).le, hp.2.2⟩

/-- Non-vanishing for $\kappa = 10.815$ (`L917`): $P_n^{\sigma}(z) \ne 0$ whenever
$|z| > 10.815 (n - 1)$. -/
theorem dArcais_ne_zero_prop {n : ℕ} {z : ℂ}
    (hz : (10.815 : ℝ) * ((n : ℝ) - 1) < ‖z‖) :
    (Polynomial.dArcais ℂ n).eval z ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨hrad, hG, hκ⟩ := sigma1_prop_admissible
    have hm : (10.815 : ℝ) * (m : ℝ) < ‖z‖ := by
      have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rwa [hsub] at hz
    have hnn : 0 ≤ idSeq ℝ m := by simp [idSeq_apply]
    have hz' : kappaB (sigma1Seq ℂ) 0.217 0.18289 * idSeq ℝ ((m + 1) - 1) < ‖z‖ := by
      rw [Nat.add_sub_cancel]
      have hmul : kappaB (sigma1Seq ℂ) 0.217 0.18289 * idSeq ℝ m ≤ (10.815 : ℝ) * (m : ℝ) := by
        rw [idSeq_apply]
        exact mul_le_mul_of_nonneg_right hκ.le (by simp only [idSeq_apply] at hnn; exact hnn)
      exact hmul.trans_lt hm
    have hne := eval_attachedPoly_ne_zero_B (sigma1Seq_one ℂ) (by simp [idSeq_apply]) idSeq_pos_fn
      idSeq_mono_fn (by norm_num) (by norm_num) (by norm_num) hrad hG hz'
    rwa [idSeq_cast_c, ← pPoly_def, pPoly_sigma1Seq_eq_dArcais] at hne

/-- Real alternating-sign property for $\kappa = 10.815$: $(-1)^n P_n^{\sigma}(x) > 0$ for real
$x < -10.815 (n - 1)$. -/
theorem dArcais_real_sign_prop {n : ℕ} {x : ℝ}
    (hx : x < -(10.815 : ℝ) * ((n : ℝ) - 1)) :
    0 < (-1 : ℝ) ^ n * (Polynomial.dArcais ℝ n).eval x := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨hrad, hG, hκ⟩ := sigma1_prop_admissible
    have hrad' : ENNReal.ofReal 0.18289 < gTwoRadius (fun k ↦ (sigma1Seq ℝ k : ℂ)) := by
      rwa [sigma1Seq_cast_c]
    have hG' : gTwoSeries (fun k ↦ (sigma1Seq ℝ k : ℂ)) 0.18289 ≤ 0.217 := by
      rwa [sigma1Seq_cast_c]
    have hm : x < -(10.815 : ℝ) * (m : ℝ) := by
      have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rwa [hsub] at hx
    have hx' :
        x < -(kappaB (fun k ↦ (sigma1Seq ℝ k : ℂ)) 0.217 0.18289) * idSeq ℝ ((m + 1) - 1) := by
      rw [sigma1Seq_cast_c, Nat.add_sub_cancel, idSeq_apply]
      have hnn : (0 : ℝ) ≤ (m : ℝ) := by positivity
      nlinarith
    have hs := eval_attachedPoly_real_sign_B (sigma1Seq_one ℝ) (by simp [idSeq_apply])
      idSeq_pos_fn idSeq_mono_fn (by norm_num) (by norm_num) (by norm_num) hrad' hG' hx'
    rwa [← pPoly_def, pPoly_sigma1Seq_eq_dArcais] at hs

/-- Fourier-coefficient non-vanishing for $\kappa = 10.815$: $a_n(r) \ne 0$ for all integers
$r > 10.815 (n - 1)$. -/
theorem etaPowerCoeff_ne_zero_of_gt_10815 {r : ℤ} {n : ℕ}
    (hr : (10.815 : ℝ) * ((n : ℝ) - 1) < (r : ℝ)) :
    etaPowerCoeff r n ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hm : (10.815 : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) < ‖(-r : ℂ)‖ := by
      simp only [norm_neg, Complex.norm_intCast]
      have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      have hr' : (10.815 : ℝ) * (m : ℝ) < (r : ℝ) := by rwa [hsub] at hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt (by positivity) hr'
      rwa [hsub, abs_of_pos hr_pos]
    have hne := dArcais_ne_zero_prop hm
    intro ha0
    have hq_val : (Polynomial.dArcais ℚ (m + 1)).eval (-r : ℚ) = 0 := by
      rw [dArcais_eval_neg_int, ha0, Int.cast_zero]
    have hmap := Polynomial.map_dArcais (algebraMap ℚ ℂ) (m + 1)
    have hc_val : (Polynomial.dArcais ℂ (m + 1)).eval (-r : ℂ) = 0 := by
      have hhom :
          ((Polynomial.dArcais ℚ (m + 1)).map (algebraMap ℚ ℂ)).eval (algebraMap ℚ ℂ (-r : ℚ)) =
            algebraMap ℚ ℂ ((Polynomial.dArcais ℚ (m + 1)).eval (-r : ℚ)) := by
        rw [Polynomial.eval_map_apply]
      rw [hmap, hq_val, map_zero] at hhom
      simpa using hhom
    exact hne hc_val

/-- Introduction Eq (`improve`) (`L177--182`): $a_n(r) \ne 0$ holds for all integers
$r > 10.82 (n - 1)$. -/
theorem etaPowerCoeff_ne_zero_improve {r : ℤ} {n : ℕ}
    (hr : (10.82 : ℝ) * ((n : ℝ) - 1) < (r : ℝ)) :
    etaPowerCoeff r n ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hr' : (10.815 : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) < (r : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
      linarith
    exact etaPowerCoeff_ne_zero_of_gt_10815 hr'

end CorollaryTopAndProp

section SmallDegreeAndIntroSignBounds

private lemma sum_Icc_one_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), f k = (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) := by
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp [Finset.mem_Icc]), add_comm]

private lemma eval_dArcais_1 (x : ℝ) : (Polynomial.dArcais ℝ 1).eval x = x := by
  rw [Polynomial.dArcais_one, eval_X]

private lemma eval_dArcais_2 (x : ℝ) :
    (Polynomial.dArcais ℝ 2).eval x = (x ^ 2 + 3 * x) / 2 := by
  rw [Polynomial.dArcais_two]
  simp
  ring

private lemma eval_dArcais_3 (x : ℝ) :
    (Polynomial.dArcais ℝ 3).eval x = (x ^ 3 + 9 * x ^ 2 + 8 * x) / 6 := by
  rw [Polynomial.dArcais_three]
  simp
  ring

private lemma eval_dArcais_4 (x : ℝ) :
    (Polynomial.dArcais ℝ 4).eval x = (x ^ 4 + 18 * x ^ 3 + 59 * x ^ 2 + 42 * x) / 24 := by
  have h := Polynomial.eval_dArcais_of_one_le (K := ℝ) (by decide : 1 ≤ 4) x
  rw [sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, Finset.Icc_self,
    Finset.sum_singleton] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Polynomial.dArcais_zero, eval_one] at h
  rw [s1_1, s1_2, s1_3, s1_4, eval_dArcais_1 x, eval_dArcais_2 x, eval_dArcais_3 x] at h
  rw [h]
  norm_num
  ring

private lemma eval_dArcais_5 (x : ℝ) :
    (Polynomial.dArcais ℝ 5).eval x =
      (x ^ 5 + 30 * x ^ 4 + 215 * x ^ 3 + 450 * x ^ 2 + 144 * x) / 120 := by
  have h := Polynomial.eval_dArcais_of_one_le (K := ℝ) (by decide : 1 ≤ 5) x
  rw [sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
    Finset.Icc_self, Finset.sum_singleton] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Polynomial.dArcais_zero, eval_one] at h
  rw [s1_1, s1_2, s1_3, s1_4, s1_5, eval_dArcais_1 x, eval_dArcais_2 x,
    eval_dArcais_3 x, eval_dArcais_4 x] at h
  rw [h]
  norm_num
  ring

private lemma eval_dArcais_6 (x : ℝ) :
    (Polynomial.dArcais ℝ 6).eval x =
      (x ^ 6 + 45 * x ^ 5 + 565 * x ^ 4 + 2475 * x ^ 3 + 3394 * x ^ 2 + 1440 * x) / 720 := by
  have h := Polynomial.eval_dArcais_of_one_le (K := ℝ) (by decide : 1 ≤ 6) x
  rw [sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
    Finset.Icc_self, Finset.sum_singleton] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Polynomial.dArcais_zero, eval_one] at h
  rw [s1_1, s1_2, s1_3, s1_4, s1_5, s1_6, eval_dArcais_1 x, eval_dArcais_2 x,
    eval_dArcais_3 x, eval_dArcais_4 x, eval_dArcais_5 x] at h
  rw [h]
  norm_num
  ring

private lemma eval_dArcais_7 (x : ℝ) :
    (Polynomial.dArcais ℝ 7).eval x =
      (x ^ 7 + 63 * x ^ 6 + 1225 * x ^ 5 + 9345 * x ^ 4 + 28294 * x ^ 3 +
        30912 * x ^ 2 + 5760 * x) / 5040 := by
  have h := Polynomial.eval_dArcais_of_one_le (K := ℝ) (by decide : 1 ≤ 7) x
  rw [sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
    sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Polynomial.dArcais_zero, eval_one] at h
  rw [s1_1, s1_2, s1_3, s1_4, s1_5, s1_6, s1_7, eval_dArcais_1 x, eval_dArcais_2 x,
    eval_dArcais_3 x, eval_dArcais_4 x, eval_dArcais_5 x, eval_dArcais_6 x] at h
  rw [h]
  norm_num
  ring

private lemma eval_dArcais_8 (x : ℝ) :
    (Polynomial.dArcais ℝ 8).eval x =
      (x ^ 8 + 84 * x ^ 7 + 2338 * x ^ 6 + 27720 * x ^ 5 + 147889 * x ^ 4 +
        340116 * x ^ 3 + 293292 * x ^ 2 + 75600 * x) / 40320 := by
  have h := Polynomial.eval_dArcais_of_one_le (K := ℝ) (by decide : 1 ≤ 8) x
  rw [sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
    sum_Icc_one_succ, sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Polynomial.dArcais_zero, eval_one] at h
  rw [s1_1, s1_2, s1_3, s1_4, s1_5, s1_6, s1_7, s1_8, eval_dArcais_1 x,
    eval_dArcais_2 x, eval_dArcais_3 x, eval_dArcais_4 x, eval_dArcais_5 x,
    eval_dArcais_6 x, eval_dArcais_7 x] at h
  rw [h]
  norm_num
  ring

private lemma eval_dArcais_9 (x : ℝ) :
    (Polynomial.dArcais ℝ 9).eval x =
      (x ^ 9 + 108 * x ^ 8 + 4074 * x ^ 7 + 69552 * x ^ 6 + 579369 * x ^ 5 +
        2341332 * x ^ 4 + 4335596 * x ^ 3 + 3032208 * x ^ 2 + 524160 * x) / 362880 := by
  have h := Polynomial.eval_dArcais_of_one_le (K := ℝ) (by decide : 1 ≤ 9) x
  rw [sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
    sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, Finset.Icc_self,
    Finset.sum_singleton] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Polynomial.dArcais_zero, eval_one] at h
  rw [s1_1, s1_2, s1_3, s1_4, s1_5, s1_6, s1_7, s1_8, s1_9, eval_dArcais_1 x,
    eval_dArcais_2 x, eval_dArcais_3 x, eval_dArcais_4 x, eval_dArcais_5 x,
    eval_dArcais_6 x, eval_dArcais_7 x, eval_dArcais_8 x] at h
  rw [h]
  norm_num
  ring

private lemma sign_neg_sq_sub_one_le_nine {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) {x : ℝ}
    (hx : x < -((n : ℝ) ^ 2 - 1)) :
    0 < (-1 : ℝ) ^ n * (Polynomial.dArcais ℝ n).eval x := by
  let t : ℝ := -((n : ℝ) ^ 2 - 1) - x
  have ht : 0 < t := by dsimp [t]; linarith
  have hxt : x = -(((n : ℝ) ^ 2 - 1) + t) := by dsimp [t]; ring
  rw [hxt]
  interval_cases n
  · simp only [Nat.cast_one]
    rw [eval_dArcais_1]
    have hpoly : (-1 : ℝ) ^ 1 * -(((1 : ℝ) ^ 2 - 1) + t) = t := by ring
    rwa [hpoly]
  · simp only [Nat.cast_ofNat]
    rw [eval_dArcais_2]
    have hpoly :
        (-1 : ℝ) ^ 2 *
            (((-(((2 : ℝ) ^ 2 - 1) + t)) ^ 2 + 3 * -(((2 : ℝ) ^ 2 - 1) + t)) / 2) =
          (t ^ 2 + 3 * t) / 2 := by ring
    rw [hpoly]
    positivity
  · simp only [Nat.cast_ofNat]
    rw [eval_dArcais_3]
    have hpoly :
        (-1 : ℝ) ^ 3 *
            (((-(((3 : ℝ) ^ 2 - 1) + t)) ^ 3 + 9 * (-(((3 : ℝ) ^ 2 - 1) + t)) ^ 2 +
              8 * -(((3 : ℝ) ^ 2 - 1) + t)) / 6) =
          (t ^ 3 + 15 * t ^ 2 + 56 * t) / 6 := by ring
    rw [hpoly]
    positivity
  · simp only [Nat.cast_ofNat]
    rw [eval_dArcais_4]
    have hpoly :
        (-1 : ℝ) ^ 4 *
            (((-(((4 : ℝ) ^ 2 - 1) + t)) ^ 4 + 18 * (-(((4 : ℝ) ^ 2 - 1) + t)) ^ 3 +
              59 * (-(((4 : ℝ) ^ 2 - 1) + t)) ^ 2 + 42 * -(((4 : ℝ) ^ 2 - 1) + t)) / 24) =
          (t ^ 4 + 42 * t ^ 3 + 599 * t ^ 2 + 3078 * t + 2520) / 24 := by ring
    rw [hpoly]
    positivity
  · simp only [Nat.cast_ofNat]
    rw [eval_dArcais_5]
    have hpoly :
        (-1 : ℝ) ^ 5 *
            (((-(((5 : ℝ) ^ 2 - 1) + t)) ^ 5 + 30 * (-(((5 : ℝ) ^ 2 - 1) + t)) ^ 4 +
              215 * (-(((5 : ℝ) ^ 2 - 1) + t)) ^ 3 + 450 * (-(((5 : ℝ) ^ 2 - 1) + t)) ^ 2 +
              144 * -(((5 : ℝ) ^ 2 - 1) + t)) / 120) =
          (t ^ 5 + 90 * t ^ 4 + 3095 * t ^ 3 + 49590 * t ^ 2 + 350064 * t + 725760) / 120 := by
      ring
    rw [hpoly]
    positivity
  · simp only [Nat.cast_ofNat]
    rw [eval_dArcais_6]
    have hpoly :
        (-1 : ℝ) ^ 6 *
            (((-(((6 : ℝ) ^ 2 - 1) + t)) ^ 6 + 45 * (-(((6 : ℝ) ^ 2 - 1) + t)) ^ 5 +
              565 * (-(((6 : ℝ) ^ 2 - 1) + t)) ^ 4 + 2475 * (-(((6 : ℝ) ^ 2 - 1) + t)) ^ 3 +
              3394 * (-(((6 : ℝ) ^ 2 - 1) + t)) ^ 2 + 1440 * -(((6 : ℝ) ^ 2 - 1) + t)) / 720) =
          (t ^ 6 + 165 * t ^ 5 + 11065 * t ^ 4 + 382875 * t ^ 3 + 7111894 * t ^ 2 +
            65528640 * t + 220626000) / 720 := by ring
    rw [hpoly]
    positivity
  · simp only [Nat.cast_ofNat]
    rw [eval_dArcais_7]
    have hpoly :
        (-1 : ℝ) ^ 7 *
            (((-(((7 : ℝ) ^ 2 - 1) + t)) ^ 7 + 63 * (-(((7 : ℝ) ^ 2 - 1) + t)) ^ 6 +
              1225 * (-(((7 : ℝ) ^ 2 - 1) + t)) ^ 5 + 9345 * (-(((7 : ℝ) ^ 2 - 1) + t)) ^ 4 +
              28294 * (-(((7 : ℝ) ^ 2 - 1) + t)) ^ 3 + 30912 * (-(((7 : ℝ) ^ 2 - 1) + t)) ^ 2 +
              5760 * -(((7 : ℝ) ^ 2 - 1) + t)) / 5040) =
          (t ^ 7 + 273 * t ^ 6 + 31465 * t ^ 5 + 1978095 * t ^ 4 + 72906694 * t ^ 3 +
            1564040352 * t ^ 2 + 17870958720 * t + 82127001600) / 5040 := by ring
    rw [hpoly]
    positivity
  · simp only [Nat.cast_ofNat]
    rw [eval_dArcais_8]
    have hpoly :
        (-1 : ℝ) ^ 8 *
            (((-(((8 : ℝ) ^ 2 - 1) + t)) ^ 8 + 84 * (-(((8 : ℝ) ^ 2 - 1) + t)) ^ 7 +
              2338 * (-(((8 : ℝ) ^ 2 - 1) + t)) ^ 6 + 27720 * (-(((8 : ℝ) ^ 2 - 1) + t)) ^ 5 +
              147889 * (-(((8 : ℝ) ^ 2 - 1) + t)) ^ 4 +
              340116 * (-(((8 : ℝ) ^ 2 - 1) + t)) ^ 3 +
              293292 * (-(((8 : ℝ) ^ 2 - 1) + t)) ^ 2 + 75600 * -(((8 : ℝ) ^ 2 - 1) + t)) / 40320) =
          (t ^ 8 + 420 * t ^ 7 + 76426 * t ^ 6 + 7857360 * t ^ 5 + 498178009 * t ^ 4 +
            19891659900 * t ^ 3 + 486601153884 * t ^ 2 + 6630469166160 * t +
            38196817747200) / 40320 := by ring
    rw [hpoly]
    positivity
  · simp only [Nat.cast_ofNat]
    rw [eval_dArcais_9]
    have hpoly :
        (-1 : ℝ) ^ 9 *
            (((-(((9 : ℝ) ^ 2 - 1) + t)) ^ 9 + 108 * (-(((9 : ℝ) ^ 2 - 1) + t)) ^ 8 +
              4074 * (-(((9 : ℝ) ^ 2 - 1) + t)) ^ 7 + 69552 * (-(((9 : ℝ) ^ 2 - 1) + t)) ^ 6 +
              579369 * (-(((9 : ℝ) ^ 2 - 1) + t)) ^ 5 +
              2341332 * (-(((9 : ℝ) ^ 2 - 1) + t)) ^ 4 +
              4335596 * (-(((9 : ℝ) ^ 2 - 1) + t)) ^ 3 +
              3032208 * (-(((9 : ℝ) ^ 2 - 1) + t)) ^ 2 +
              524160 * -(((9 : ℝ) ^ 2 - 1) + t)) / 362880) =
          (t ^ 9 + 612 * t ^ 8 + 165354 * t ^ 7 + 25866288 * t ^ 6 + 2579124009 * t ^ 5 +
            169777694268 * t ^ 4 + 7366618245356 * t ^ 3 + 202739362042032 * t ^ 2 +
            3202418232478080 * t + 22033904033433600) / 362880 := by ring
    rw [hpoly]
    positivity

/-- Sharp alternating-sign property on $x < -(n^2 - 1)$ for $1 \le n$:
$(-1)^n P_n^{\sigma}(x) > 0$ (`L175`, `L213`). -/
theorem dArcais_real_sign_neg_sq_sub_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x < -((n : ℝ) ^ 2 - 1)) :
    0 < (-1 : ℝ) ^ n * (Polynomial.dArcais ℝ n).eval x := by
  by_cases hn9 : n ≤ 9
  · exact sign_neg_sq_sub_one_le_nine hn hn9 hx
  · have hn10 : 10 ≤ n := by omega
    have hn_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    have hcomp : (10.815 : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
    have hx' : x < -(10.815 : ℝ) * ((n : ℝ) - 1) := by linarith
    exact dArcais_real_sign_prop hx'

/-- Introduction (`L213`): $(-1)^n P_n^{\sigma}(x) > 0$ for all real $x < -(n^2 + 1)$. -/
theorem dArcais_real_sign_neg_sq_add_one {n : ℕ} {x : ℝ}
    (hx : x < -((n : ℝ) ^ 2 + 1)) :
    0 < (-1 : ℝ) ^ n * (Polynomial.dArcais ℝ n).eval x := by
  cases n with
  | zero => simp
  | succ m =>
    have hx' : x < -(((m + 1 : ℕ) : ℝ) ^ 2 - 1) := by linarith
    exact dArcais_real_sign_neg_sq_sub_one (Nat.succ_pos m) hx'

/-- Introduction (`L175`, citing `[Ha10, NO06]`): $a_n(r) \ne 0$ for all integers
$r > n^2 - 1$. -/
theorem etaPowerCoeff_ne_zero_of_gt_sq_sub_one {r : ℤ} {n : ℕ}
    (hr : (n : ℤ) ^ 2 - 1 < r) :
    etaPowerCoeff r n ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hr_r : (-r : ℝ) < -(((m + 1 : ℕ) : ℝ) ^ 2 - 1) := by
      have h : (((m + 1 : ℕ) : ℤ) ^ 2 - 1 : ℤ) < r := hr
      have h' : ((m + 1 : ℕ) : ℝ) ^ 2 - 1 < (r : ℝ) := by exact_mod_cast h
      linarith
    have hpos := dArcais_real_sign_neg_sq_sub_one (Nat.succ_pos m) hr_r
    intro ha0
    have hq_val : (Polynomial.dArcais ℚ (m + 1)).eval (-r : ℚ) = 0 := by
      rw [dArcais_eval_neg_int, ha0, Int.cast_zero]
    have hmap := Polynomial.map_dArcais (algebraMap ℚ ℝ) (m + 1)
    have hr_val : (Polynomial.dArcais ℝ (m + 1)).eval (-r : ℝ) = 0 := by
      have hhom :
          ((Polynomial.dArcais ℚ (m + 1)).map (algebraMap ℚ ℝ)).eval (algebraMap ℚ ℝ (-r : ℚ)) =
            algebraMap ℚ ℝ ((Polynomial.dArcais ℚ (m + 1)).eval (-r : ℚ)) := by
        rw [Polynomial.eval_map_apply]
      rw [hmap, hq_val, map_zero] at hhom
      simpa using hhom
    rw [hr_val, mul_zero] at hpos
    exact lt_irrefl _ hpos

private lemma eval_dArcais_complex_1 (z : ℂ) : (Polynomial.dArcais ℂ 1).eval z = z := by
  rw [Polynomial.dArcais_one, eval_X]

private lemma eval_dArcais_complex_2 (z : ℂ) :
    (Polynomial.dArcais ℂ 2).eval z = (z ^ 2 + 3 * z) / 2 := by
  rw [Polynomial.dArcais_two]
  simp
  ring

private lemma eval_dArcais_complex_3 (z : ℂ) :
    (Polynomial.dArcais ℂ 3).eval z = (z ^ 3 + 9 * z ^ 2 + 8 * z) / 6 := by
  rw [Polynomial.dArcais_three]
  simp
  ring

private lemma eval_dArcais_complex_4 (z : ℂ) :
    (Polynomial.dArcais ℂ 4).eval z = (z ^ 4 + 18 * z ^ 3 + 59 * z ^ 2 + 42 * z) / 24 := by
  have h := Polynomial.eval_dArcais_of_one_le (K := ℂ) (by decide : 1 ≤ 4) z
  rw [sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, Finset.Icc_self,
    Finset.sum_singleton] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Polynomial.dArcais_zero, eval_one] at h
  rw [s1_1, s1_2, s1_3, s1_4, eval_dArcais_complex_1 z, eval_dArcais_complex_2 z,
    eval_dArcais_complex_3 z] at h
  rw [h]
  norm_num
  ring

/-- Table 5 (``, `main.tex:1243--1246`), exact minimal real part of complex zeros
for $n = 1, 2, 3, 4$: $\min \{\mathrm{Re}(x) : x \in \mathbb{C},\, P_n^{\sigma}(x) = 0\}$
equals $0, -3, -8, -14$ respectively. -/
theorem table5_dArcais_small_minimal_zeros :
    IsLeast {r : ℝ | ∃ z : ℂ, (Polynomial.dArcais ℂ 1).eval z = 0 ∧ z.re = r} 0 ∧
      IsLeast {r : ℝ | ∃ z : ℂ, (Polynomial.dArcais ℂ 2).eval z = 0 ∧ z.re = r} (-3) ∧
      IsLeast {r : ℝ | ∃ z : ℂ, (Polynomial.dArcais ℂ 3).eval z = 0 ∧ z.re = r} (-8) ∧
      IsLeast {r : ℝ | ∃ z : ℂ, (Polynomial.dArcais ℂ 4).eval z = 0 ∧ z.re = r} (-14) := by
  refine ⟨⟨⟨0, ?_, rfl⟩, ?_⟩, ⟨⟨-3, ?_, rfl⟩, ?_⟩, ⟨⟨-8, ?_, rfl⟩, ?_⟩, ⟨⟨-14, ?_, rfl⟩, ?_⟩⟩
  · rw [eval_dArcais_complex_1]
  · rintro r ⟨z, hz, rfl⟩
    rw [eval_dArcais_complex_1] at hz
    rw [hz, Complex.zero_re]
  · rw [eval_dArcais_complex_2]
    norm_num
  · rintro r ⟨z, hz, rfl⟩
    rw [eval_dArcais_complex_2] at hz
    have hfac : z * (z + 3) = 0 := by linear_combination 2 * hz
    rcases mul_eq_zero.mp hfac with rfl | h
    · norm_num
    · have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
      linarith
  · rw [eval_dArcais_complex_3]
    norm_num
  · rintro r ⟨z, hz, rfl⟩
    rw [eval_dArcais_complex_3] at hz
    have hfac : z * ((z + 1) * (z + 8)) = 0 := by linear_combination 6 * hz
    rcases mul_eq_zero.mp hfac with rfl | h
    · norm_num
    · rcases mul_eq_zero.mp h with h1 | h8
      · have hre := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
        linarith
      · have hre := congrArg Complex.re h8
        simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
        linarith
  · rw [eval_dArcais_complex_4]
    norm_num
  · rintro r ⟨z, hz, rfl⟩
    rw [eval_dArcais_complex_4] at hz
    have hfac : z * ((z + 1) * ((z + 3) * (z + 14))) = 0 := by linear_combination 24 * hz
    rcases mul_eq_zero.mp hfac with rfl | h
    · norm_num
    · rcases mul_eq_zero.mp h with h1 | hrest
      · have hre := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
        linarith
      · rcases mul_eq_zero.mp hrest with h3 | h14
        · have hre := congrArg Complex.re h3
          simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
          linarith
        · have hre := congrArg Complex.re h14
          simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
          linarith

end SmallDegreeAndIntroSignBounds

end Papers.arxiv_2101_04654
