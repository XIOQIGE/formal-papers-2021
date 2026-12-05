module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huy Chieu, Nguyen Thi Quynh Trang,
   Ha Anh Tuan, "Quadratic Growth and Strong Metric Subregularity of the Subdifferential for a
   Class of Non-prox-regular Functions", arXiv:2109.03399, https://arxiv.org/abs/2109.03399.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ExtendedTwiceDiff
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexamples Separating Extended Twice Differentiability, Twice Differentiability, and
Prox-Regularity

This module constructs two one-dimensional counterexamples on `ℝ` under standard Lean axioms:

1. `example1Fun`: an even Lipschitz function on `(-1, 1)` obtained by adding an oscillatory
   perturbation `|x|^(10/3) cos(1 / |x|)` to the piecewise linear interpolation of `x^4` at the
   reciprocal nodes `±1/n`. It is extended twice differentiable at `0` with zero gradient and zero
   extended Hessian, yet fails to be differentiable at every reciprocal `1/n` (hence is not
   classically twice differentiable at `0`) and is not prox-regular at `0` for `0`.
2. `example2Fun`: an antiderivative of `x ↦ x^2 sin(1 / x^2)` (extended by `0` at `0`), which is
   classically twice differentiable everywhere on `ℝ` with vanishing first and second derivatives at
   `0`, yet is not prox-regular at `0` for `0`.
-/

public section

namespace Papers.arxiv_2109_03399

open Filter MeasureTheory Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ### Shared Helpers -/

private lemma hasDerivAt_mem_innerLimitingSubdiff {f : ℝ → ℝ} {x v : ℝ}
    (hf : HasDerivAt f v x) :
    v ∈ innerLimitingSubdiff (fun z : ℝ ↦ (f z : EReal)) x := by
  apply innerFrechetSubdiff_subset_innerLimitingSubdiff
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  have hlo := hf.hasFDerivAt.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hlo hε)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hbound := hball (by simpa [dist_eq_norm] using hy)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs,
    EReal.toReal_coe, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial] at hbound ⊢
  have hle := (abs_le.mp hbound).1
  nlinarith

private lemma cos_two_mul_nat_mul_pi (n : ℕ) : Real.cos (2 * (n : ℝ) * Real.pi) = 1 := by
  have h : 2 * (n : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_nat_mul_two_pi]

private lemma sin_two_mul_nat_mul_pi (n : ℕ) : Real.sin (2 * (n : ℝ) * Real.pi) = 0 := by
  have h : 2 * (n : ℝ) * Real.pi = ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [h, Real.sin_nat_mul_pi]

private lemma cos_pi_div_two_add_two_mul_nat_mul_pi (n : ℕ) :
    Real.cos (Real.pi / 2 + 2 * (n : ℝ) * Real.pi) = 0 := by
  rw [Real.cos_add, Real.cos_pi_div_two, sin_two_mul_nat_mul_pi]
  ring

private lemma sin_pi_div_two_add_two_mul_nat_mul_pi (n : ℕ) :
    Real.sin (Real.pi / 2 + 2 * (n : ℝ) * Real.pi) = 1 := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, cos_two_mul_nat_mul_pi]
  ring

/-! ### Part 1: Extended Twice Differentiability Without Twice Differentiability or
Prox-Regularity -/

private noncomputable def example1Slope (n : ℕ) : ℝ :=
  ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1)) /
    ((n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 3)

private noncomputable def example1Intercept (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) ^ 3 - 1 / (n : ℝ) ^ 3

private noncomputable def example1OscPos (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x ^ ((10 : ℝ) / 3) * Real.cos (1 / x)

private noncomputable def example1Osc (x : ℝ) : ℝ :=
  example1OscPos |x|

private noncomputable def example1PwlPos (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then x ^ 4
  else
    let n : ℕ := ⌈1 / x⌉₊ - 1
    example1Slope n * x + example1Intercept n

private noncomputable def example1Pwl (x : ℝ) : ℝ :=
  example1PwlPos |x|

/-- The even one-dimensional function combining the oscillatory term `|x|^(10/3) cos(1 / |x|)` with
the piecewise linear interpolation of `x^4` at the reciprocal nodes `±1 / n`. -/
noncomputable def example1Fun (x : ℝ) : ℝ :=
  example1Osc x + example1Pwl x

/-! #### Algebraic Properties of the Secant Interpolation -/

private lemma example1Slope_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    example1Slope n =
      (1 / (n : ℝ)) ^ 3 + (1 / (n : ℝ)) ^ 2 * (1 / ((n : ℝ) + 1)) +
        (1 / (n : ℝ)) * (1 / ((n : ℝ) + 1)) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 3 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [example1Slope]; field_simp; ring

private lemma example1Slope_pos {n : ℕ} (hn : 1 ≤ n) : 0 < example1Slope n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  simp only [example1Slope]; positivity

private lemma example1Slope_le_four_div_cube {n : ℕ} (hn : 1 ≤ n) :
    example1Slope n ≤ 4 / (n : ℝ) ^ 3 := by
  rw [example1Slope_eq_sum hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set p : ℝ := 1 / (n : ℝ)
  set q : ℝ := 1 / ((n : ℝ) + 1)
  have hle : q ≤ p := one_div_le_one_div_of_le hn_pos (by linarith)
  have hq0 : 0 ≤ q := by positivity
  have hp0 : 0 ≤ p := by positivity
  have h1 : p ^ 2 * q ≤ p ^ 3 := by nlinarith [sq_nonneg p]
  have h2 : p * q ^ 2 ≤ p ^ 3 := by nlinarith [mul_nonneg hp0 hq0]
  have h3 : q ^ 3 ≤ p ^ 3 := by gcongr
  have h4 : 4 / (n : ℝ) ^ 3 = 4 * p ^ 3 := by simp only [p]; ring
  linarith

private lemma example1Slope_le_four {n : ℕ} (hn : 1 ≤ n) : example1Slope n ≤ 4 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  calc example1Slope n ≤ 4 / (n : ℝ) ^ 3 := example1Slope_le_four_div_cube hn
    _ ≤ 4 / 1 := by gcongr
    _ = 4 := by norm_num

private lemma example1Slope_strictAnti {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    example1Slope m < example1Slope n := by
  rw [example1Slope_eq_sum hn, example1Slope_eq_sum (by omega : 1 ≤ m)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm' : (n : ℝ) < m := Nat.cast_lt.mpr hnm
  have h1 : 1 / (m : ℝ) < 1 / (n : ℝ) := one_div_lt_one_div_of_lt hn_pos hnm'
  have h2 : 1 / ((m : ℝ) + 1) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have ht1 : (1 / (m : ℝ)) ^ 3 < (1 / (n : ℝ)) ^ 3 := by gcongr
  have ht2 : (1 / (m : ℝ)) ^ 2 * (1 / ((m : ℝ) + 1)) <
      (1 / (n : ℝ)) ^ 2 * (1 / ((n : ℝ) + 1)) := by gcongr
  have ht3 : (1 / (m : ℝ)) * (1 / ((m : ℝ) + 1)) ^ 2 <
      (1 / (n : ℝ)) * (1 / ((n : ℝ) + 1)) ^ 2 := by gcongr
  have ht4 : (1 / ((m : ℝ) + 1)) ^ 3 < (1 / ((n : ℝ) + 1)) ^ 3 := by gcongr
  linarith

private lemma example1Line_right {n : ℕ} (hn : 1 ≤ n) :
    example1Slope n * (1 / (n : ℝ)) + example1Intercept n = (1 / (n : ℝ)) ^ 4 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [example1Slope, example1Intercept]; field_simp; ring

private lemma example1Line_left {n : ℕ} (hn : 1 ≤ n) :
    example1Slope n * (1 / ((n : ℝ) + 1)) + example1Intercept n = (1 / ((n : ℝ) + 1)) ^ 4 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [example1Slope, example1Intercept]; field_simp; ring

private lemma example1Line_ge_pow_four {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx1 : 1 / ((n : ℝ) + 1) ≤ x) (hx2 : x ≤ 1 / (n : ℝ)) :
    x ^ 4 ≤ example1Slope n * x + example1Intercept n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  set p : ℝ := 1 / (n : ℝ)
  set q : ℝ := 1 / ((n : ℝ) + 1)
  have hfact : example1Slope n * x + example1Intercept n - x ^ 4 =
      (p - x) * (x - q) * (p ^ 2 + p * (x + q) + (x ^ 2 + x * q + q ^ 2)) := by
    simp only [p, q, example1Slope, example1Intercept]; field_simp; ring
  have hq_pos : 0 ≤ q := by positivity
  have hx_pos : 0 ≤ x := le_trans hq_pos hx1
  have hfac3 : 0 ≤ p ^ 2 + p * (x + q) + (x ^ 2 + x * q + q ^ 2) := by positivity
  have hdiff : 0 ≤ (p - x) * (x - q) * (p ^ 2 + p * (x + q) + (x ^ 2 + x * q + q ^ 2)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hx1)) hfac3
  linarith

private lemma inv_le_two_mul_of_le {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : 1 / ((n : ℝ) + 1) ≤ y) : 1 / (n : ℝ) ≤ 2 * y := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have h2 : 1 / (2 * (n : ℝ)) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) h1
  have h3 : 1 / (2 * (n : ℝ)) = (1 / (n : ℝ)) / 2 := by ring
  linarith

private lemma ceil_inv_sub_one_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) :
    ⌈1 / x⌉₊ - 1 = n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have hgt : (n : ℝ) < 1 / x := by
    rw [lt_div_iff₀ hx_pos]; linarith [(lt_div_iff₀ hn_pos).mp hx.2]
  have hle : 1 / x ≤ (n : ℝ) + 1 := by
    rw [div_le_iff₀ hx_pos]
    linarith [(div_le_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)).mp hx.1]
  have hceil : ⌈1 / x⌉₊ = n + 1 := le_antisymm
    (Nat.ceil_le.mpr (by exact_mod_cast hle)) (Nat.succ_le_of_lt (Nat.lt_ceil.mpr hgt))
  omega

private lemma mem_Ico_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 ≤ ⌈1 / x⌉₊ - 1 ∧
      x ∈ Set.Ico (1 / (((⌈1 / x⌉₊ - 1 : ℕ) : ℝ) + 1)) (1 / ((⌈1 / x⌉₊ - 1 : ℕ) : ℝ)) := by
  have hceil_gt : 1 < ⌈1 / x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast (one_lt_div hx0).mpr hx1)
  set n : ℕ := ⌈1 / x⌉₊ - 1
  have hn : 1 ≤ n := by omega
  have hle_ceil : 1 / x ≤ ((n + 1 : ℕ) : ℝ) := (show ⌈1 / x⌉₊ = n + 1 by omega) ▸ Nat.le_ceil _
  have hlt_ceil : (n : ℝ) < 1 / x := by
    by_contra h; push Not at h; have := Nat.ceil_le.mpr h; omega
  refine ⟨hn, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ hx0).mp hle_ceil; push_cast at h1; linarith
  · rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega))]
    linarith [(lt_div_iff₀ hx0).mp hlt_ceil]

private lemma example1Pwl_of_mem_Ico {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) :
    example1Pwl x = example1Slope n * x + example1Intercept n := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have h1n : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (by positivity)
  have hx_lt1 : x < 1 := lt_of_lt_of_le hx.2 h1n
  have hceil : ⌈1 / x⌉₊ - 1 = n := ceil_inv_sub_one_eq hn hx
  simp only [example1Pwl, example1PwlPos, abs_of_pos hx_pos, not_le.mpr hx_pos,
    not_le.mpr hx_lt1, ↓reduceIte, hceil]

/-! #### Basic Evaluations of `example1Fun` -/

/-- `example1Fun` vanishes at `0`. -/
@[simp]
theorem example1Fun_zero : example1Fun 0 = 0 := by
  simp [example1Fun, example1Osc, example1OscPos, example1Pwl, example1PwlPos]

/-- `example1Fun` is an even function. -/
@[simp]
theorem example1Fun_neg (x : ℝ) : example1Fun (-x) = example1Fun x := by
  simp [example1Fun, example1Osc, example1Pwl, abs_neg]

/-- On `[1, ∞)`, `example1Fun` equals `x^(10/3) cos(1/x) + x^4`. -/
theorem example1Fun_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    example1Fun x = x ^ ((10 : ℝ) / 3) * Real.cos (1 / x) + x ^ 4 := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  simp [example1Fun, example1Osc, example1OscPos, example1Pwl, example1PwlPos,
    abs_of_pos hx_pos, not_le.mpr hx_pos, hx]

/-- On each half-open interval `[1/(n+1), 1/n)` for `n ≥ 1`, `example1Fun` equals the oscillatory
term plus the secant line of `x^4` over `[1/(n+1), 1/n]`. -/
theorem example1Fun_of_mem_Ico {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) :
    example1Fun x =
      x ^ ((10 : ℝ) / 3) * Real.cos (1 / x) +
        ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) /
          ((n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 3)) * x +
        1 / ((n : ℝ) + 1) ^ 3 - 1 / (n : ℝ) ^ 3 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have hpwl := example1Pwl_of_mem_Ico hn hx
  simp only [example1Fun, hpwl, example1Osc, example1OscPos, abs_of_pos hx_pos,
    not_le.mpr hx_pos, ↓reduceIte, example1Slope, example1Intercept]
  ring

/-- On `[0, 1]`, `example1Fun` dominates `x^(10/3) cos(1/x) + x^4` because the piecewise linear
interpolation of the convex function `x^4` lies above `x^4`. -/
theorem example1Fun_ge_neg_rpow_add_pow_four {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ ((10 : ℝ) / 3) * Real.cos (1 / x) + x ^ 4 ≤ example1Fun x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [Real.zero_rpow (show ((10 : ℝ) / 3) ≠ 0 by norm_num)]
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · rw [example1Fun_of_one_le le_rfl]
  obtain ⟨hn, hmem⟩ := mem_Ico_of_pos_lt_one hx_pos hx_lt1
  have hval := example1Fun_of_mem_Ico hn hmem
  have hge := example1Line_ge_pow_four hn hmem.1 (le_of_lt hmem.2)
  simp only [example1Slope, example1Intercept] at hge
  linarith

/-! #### Differentiability, Non-Differentiability at Reciprocals, and Lipschitz Bound -/

private lemma example1Osc_hasDerivAt_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt example1Osc
      ((10 / 3 : ℝ) * x ^ ((7 : ℝ) / 3) * Real.cos (1 / x) +
        x ^ ((4 : ℝ) / 3) * Real.sin (1 / x)) x := by
  have heq : example1Osc =ᶠ[𝓝 x] fun t ↦ t ^ ((10 : ℝ) / 3) * Real.cos (1 / t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    simp [example1Osc, example1OscPos, abs_of_pos ht, not_le.mpr ht]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ ((10 : ℝ) / 3))
      (((10 : ℝ) / 3) * x ^ (((10 : ℝ) / 3) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0)
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / x ^ 2)) x := by
    simpa [one_div] using hasDerivAt_inv hx0
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (1 / t))
      (-Real.sin (1 / x) * -(1 / x ^ 2)) x :=
    (Real.hasDerivAt_cos (1 / x)).comp x hinv
  convert hpow.mul hcos using 1
  have h73 : ((10 : ℝ) / 3) - 1 = (7 : ℝ) / 3 := by norm_num
  have h43 : x ^ ((10 : ℝ) / 3) * (1 / x ^ 2) = x ^ ((4 : ℝ) / 3) := by
    rw [one_div, ← Real.rpow_natCast x 2, ← Real.rpow_neg (le_of_lt hx), ← Real.rpow_add hx]
    norm_num
  rw [h73]
  calc (10 / 3 : ℝ) * x ^ ((7 : ℝ) / 3) * Real.cos (1 / x) +
        x ^ ((4 : ℝ) / 3) * Real.sin (1 / x)
      = (10 / 3 : ℝ) * x ^ ((7 : ℝ) / 3) * Real.cos (1 / x) +
          x ^ ((10 : ℝ) / 3) * (1 / x ^ 2) * Real.sin (1 / x) := by rw [h43]
    _ = (10 / 3 : ℝ) * x ^ ((7 : ℝ) / 3) * Real.cos (1 / x) +
          x ^ ((10 : ℝ) / 3) * (-Real.sin (1 / x) * -(1 / x ^ 2)) := by ring

private lemma example1Osc_hasDerivAt_zero : HasDerivAt example1Osc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hbound : ∀ t : ℝ, ‖t⁻¹ • (example1Osc (0 + t) - example1Osc 0)‖ ≤ |t| ^ ((7 : ℝ) / 3) := by
    intro t
    by_cases ht : t = 0
    · simp [ht, Real.zero_rpow (show ((7 : ℝ) / 3) ≠ 0 by norm_num)]
    · have habs : 0 < |t| := abs_pos.mpr ht
      have h0 : example1Osc 0 = 0 := by simp [example1Osc, example1OscPos]
      have ht_val : example1Osc t = |t| ^ ((10 : ℝ) / 3) * Real.cos (1 / |t|) := by
        simp [example1Osc, example1OscPos, not_le.mpr habs]
      rw [zero_add, h0, sub_zero, ht_val, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt habs) _)]
      calc |t|⁻¹ * (|t| ^ ((10 : ℝ) / 3) * |Real.cos (1 / |t|)|)
          ≤ |t|⁻¹ * (|t| ^ ((10 : ℝ) / 3) * 1) := by gcongr; exact Real.abs_cos_le_one _
        _ = |t| ^ ((7 : ℝ) / 3) := by
            rw [mul_one, ← Real.rpow_neg_one |t|, ← Real.rpow_add habs]; norm_num
  refine squeeze_zero_norm hbound ?_
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ ((7 : ℝ) / 3)) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have h0 : |(0 : ℝ)| ^ ((7 : ℝ) / 3) = 0 := by
    simp [Real.zero_rpow (show ((7 : ℝ) / 3) ≠ 0 by norm_num)]
  exact ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by rw [h0])

private lemma example1Pwl_nonneg (x : ℝ) : 0 ≤ example1Pwl x := by
  simp only [example1Pwl, example1PwlPos]
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · obtain ⟨hn, hmem⟩ := mem_Ico_of_pos_lt_one (not_le.mp h1) (not_le.mp h2)
    exact le_trans (by positivity) (example1Line_ge_pow_four hn hmem.1 (le_of_lt hmem.2))

private lemma example1Pwl_le_sixteen_pow_four {x : ℝ} (hx : |x| < 1) :
    example1Pwl x ≤ 16 * |x| ^ 4 := by
  simp only [example1Pwl, example1PwlPos]
  split_ifs with h1 h2
  · positivity
  · linarith
  · obtain ⟨hn, hmem⟩ := mem_Ico_of_pos_lt_one (not_le.mp h1) hx
    set n : ℕ := ⌈1 / |x|⌉₊ - 1
    have hle_right : example1Slope n * |x| + example1Intercept n ≤ (1 / (n : ℝ)) ^ 4 := by
      rw [← example1Line_right hn]
      linarith [mul_le_mul_of_nonneg_left (le_of_lt hmem.2) (le_of_lt (example1Slope_pos hn))]
    have hinv_le : 1 / (n : ℝ) ≤ 2 * |x| := inv_le_two_mul_of_le hn hmem.1
    calc example1Slope n * |x| + example1Intercept n
        ≤ (1 / (n : ℝ)) ^ 4 := hle_right
      _ ≤ (2 * |x|) ^ 4 := by gcongr
      _ = 16 * |x| ^ 4 := by ring

private lemma example1Pwl_hasDerivAt_zero : HasDerivAt example1Pwl 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ‖t⁻¹ • (example1Pwl (0 + t) - example1Pwl 0)‖ ≤ 16 * |t| ^ 3 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht
    have hlt1 : |t| < 1 := by simpa [Real.dist_eq] using ht
    have h0 : example1Pwl 0 = 0 := by simp [example1Pwl, example1PwlPos]
    rw [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (example1Pwl_nonneg t)]
    by_cases ht0 : t = 0
    · simp [ht0]
    · calc |t|⁻¹ * example1Pwl t ≤ |t|⁻¹ * (16 * |t| ^ 4) := by
            gcongr; exact example1Pwl_le_sixteen_pow_four hlt1
        _ = 16 * |t| ^ 3 := by field_simp [abs_ne_zero.mpr ht0]
  refine squeeze_zero_norm' hbound ?_
  have hcont : Continuous (fun t : ℝ ↦ 16 * |t| ^ 3) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- `example1Fun` is differentiable at `0` with derivative `0`. -/
theorem example1Fun_hasDerivAt_zero : HasDerivAt example1Fun 0 0 := by
  have h := example1Osc_hasDerivAt_zero.add example1Pwl_hasDerivAt_zero
  rw [zero_add] at h
  exact h

private lemma example1Pwl_hasDerivAt_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) :
    HasDerivAt example1Pwl (example1Slope n) x := by
  have heq : example1Pwl =ᶠ[𝓝 x] fun t ↦ example1Slope n * t + example1Intercept n := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact example1Pwl_of_mem_Ico hn ⟨le_of_lt ht.1, ht.2⟩
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  simpa using ((hasDerivAt_id x).const_mul (example1Slope n)).add_const (example1Intercept n)

/-- On each open interval `(1/(n+1), 1/n)` for `n ≥ 1`, `example1Fun` is differentiable with
derivative `(10/3) x^(7/3) cos(1/x) + x^(4/3) sin(1/x) + (2n+1)(2n^2+2n+1) / (n^3(n+1)^3)`. -/
theorem example1Fun_hasDerivAt_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) :
    HasDerivAt example1Fun
      ((10 / 3 : ℝ) * x ^ ((7 : ℝ) / 3) * Real.cos (1 / x) +
        x ^ ((4 : ℝ) / 3) * Real.sin (1 / x) +
        ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1)) /
          ((n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 3)) x := by
  have hx_pos : 0 < x := lt_trans (by positivity) hx.1
  change HasDerivAt (fun t ↦ example1Osc t + example1Pwl t) _ x
  exact (example1Osc_hasDerivAt_of_pos hx_pos).add (example1Pwl_hasDerivAt_of_mem_Ioo hn hx)

private lemma example1Pwl_inv {n : ℕ} (hn : 1 ≤ n) :
    example1Pwl (1 / (n : ℝ)) = (1 / (n : ℝ)) ^ 4 := by
  by_cases hn1 : n = 1
  · subst hn1; simp [example1Pwl, example1PwlPos]
  · have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    have hmem : (1 / (n : ℝ)) ∈ Set.Ico (1 / (((n - 1 : ℕ) : ℝ) + 1)) (1 / ((n - 1 : ℕ) : ℝ)) :=
      ⟨by rw [hcast], one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast (show n - 1 < n by omega))⟩
    rw [example1Pwl_of_mem_Ico (by omega) hmem]
    simpa [hcast] using example1Line_left (n := n - 1) (by omega)

/-- `example1Fun` is not differentiable at any positive reciprocal `1 / n` (`n ≥ 1`), because the
piecewise linear interpolation of `x^4` has a strict corner at every node `1 / n`. -/
theorem example1Fun_not_differentiableAt_inv {n : ℕ} (hn : 1 ≤ n) :
    ¬ DifferentiableAt ℝ example1Fun (1 / (n : ℝ)) := by
  intro hdiff
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hpwl : DifferentiableAt ℝ example1Pwl (1 / (n : ℝ)) := by
    have heq : example1Pwl = fun t ↦ example1Fun t - example1Osc t := by
      ext t; simp [example1Fun]
    rw [heq]
    exact hdiff.sub (example1Osc_hasDerivAt_of_pos hpos).differentiableAt
  have hleft : HasDerivWithinAt example1Pwl (example1Slope n)
      (Set.Iio (1 / (n : ℝ))) (1 / (n : ℝ)) := by
    have hline : HasDerivWithinAt (fun t ↦ example1Slope n * t + example1Intercept n)
        (example1Slope n) (Set.Iio (1 / (n : ℝ))) (1 / (n : ℝ)) := by
      simpa using (((hasDerivAt_id (1 / (n : ℝ))).const_mul (example1Slope n)).add_const
        (example1Intercept n)).hasDerivWithinAt
    refine hline.congr_of_eventuallyEq ?_ (by rw [example1Pwl_inv hn, example1Line_right hn])
    have hlt : 1 / ((n : ℝ) + 1) < 1 / (n : ℝ) :=
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega)) (by linarith)
    filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
    exact example1Pwl_of_mem_Ico hn ⟨le_of_lt ht.1, ht.2⟩
  have hdl : deriv example1Pwl (1 / (n : ℝ)) = example1Slope n :=
    (hpwl.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _)).symm.trans
      (hleft.derivWithin (uniqueDiffWithinAt_Iio _))
  by_cases hn1 : n = 1
  · subst hn1
    have hright : HasDerivWithinAt example1Pwl 4 (Set.Ioi (1 : ℝ)) 1 := by
      have hpow : HasDerivWithinAt (fun t : ℝ ↦ t ^ 4) 4 (Set.Ioi (1 : ℝ)) 1 := by
        simpa using (hasDerivAt_pow 4 (1 : ℝ)).hasDerivWithinAt
      refine hpow.congr_of_eventuallyEq ?_ (by simp [example1Pwl, example1PwlPos])
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht1 : 1 ≤ t := le_of_lt ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      simp [example1Pwl, example1PwlPos, abs_of_pos ht0, not_le.mpr ht0, ht1]
    have hpwl1 : DifferentiableAt ℝ example1Pwl 1 := by simpa using hpwl
    have hdr : deriv example1Pwl 1 = 4 :=
      (hpwl1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ioi _))
    have heq : example1Slope 1 = 4 := by
      have hdl1 : deriv example1Pwl 1 = example1Slope 1 := by simpa using hdl
      exact hdl1.symm.trans hdr
    norm_num [example1Slope] at heq
  · have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    have hright : HasDerivWithinAt example1Pwl (example1Slope (n - 1))
        (Set.Ioi (1 / (n : ℝ))) (1 / (n : ℝ)) := by
      have hline : HasDerivWithinAt
          (fun t ↦ example1Slope (n - 1) * t + example1Intercept (n - 1))
          (example1Slope (n - 1)) (Set.Ioi (1 / (n : ℝ))) (1 / (n : ℝ)) := by
        simpa using (((hasDerivAt_id (1 / (n : ℝ))).const_mul (example1Slope (n - 1))).add_const
          (example1Intercept (n - 1))).hasDerivWithinAt
      refine hline.congr_of_eventuallyEq ?_ ?_
      · have hlt : 1 / (n : ℝ) < 1 / ((n - 1 : ℕ) : ℝ) :=
          one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega))
            (by exact_mod_cast (show n - 1 < n by omega))
        filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
        exact example1Pwl_of_mem_Ico (by omega) ⟨by rw [hcast]; exact le_of_lt ht.1, ht.2⟩
      · rw [example1Pwl_inv hn]
        simpa [hcast] using (example1Line_left (n := n - 1) (by omega)).symm
    have hdr : deriv example1Pwl (1 / (n : ℝ)) = example1Slope (n - 1) :=
      (hpwl.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ioi _))
    have hlt := example1Slope_strictAnti (n := n - 1) (m := n) (by omega) (by omega)
    linarith

/-! #### Lipschitz Continuity of `example1Fun` on `(-1, 1)` -/

private lemma lipschitzOnWith_example1Osc :
    LipschitzOnWith 5 example1Osc (Set.Ioo (-1) 1) := by
  refine (convex_Ioo (-1 : ℝ) 1).lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ ?_) (fun x hx ↦ ?_)
  · rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hcomp := (example1Osc_hasDerivAt_of_pos (neg_pos.mpr hx_neg)).comp x (hasDerivAt_neg x)
      have heq : example1Osc ∘ Neg.neg = example1Osc := by ext t; simp [example1Osc, abs_neg]
      rw [heq] at hcomp; exact hcomp.differentiableAt
    · exact example1Osc_hasDerivAt_zero.differentiableAt
    · exact (example1Osc_hasDerivAt_of_pos hx_pos).differentiableAt
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs]
    have hbound_pos : ∀ y : ℝ, 0 < y → y < 1 →
        |(10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) * Real.cos (1 / y) +
          y ^ ((4 : ℝ) / 3) * Real.sin (1 / y)| ≤ 5 := by
      intro y hy0 hy1
      have h7 : y ^ ((7 : ℝ) / 3) ≤ 1 :=
        Real.rpow_le_one (le_of_lt hy0) (le_of_lt hy1) (by norm_num)
      have h4 : y ^ ((4 : ℝ) / 3) ≤ 1 :=
        Real.rpow_le_one (le_of_lt hy0) (le_of_lt hy1) (by norm_num)
      have h7_nn : 0 ≤ y ^ ((7 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt hy0) _
      have h4_nn : 0 ≤ y ^ ((4 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt hy0) _
      calc |(10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) * Real.cos (1 / y) +
              y ^ ((4 : ℝ) / 3) * Real.sin (1 / y)|
          ≤ |(10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) * Real.cos (1 / y)| +
              |y ^ ((4 : ℝ) / 3) * Real.sin (1 / y)| := abs_add_le _ _
        _ = (10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) * |Real.cos (1 / y)| +
              y ^ ((4 : ℝ) / 3) * |Real.sin (1 / y)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
              abs_of_nonneg h7_nn, abs_of_nonneg h4_nn]
        _ ≤ (10 / 3 : ℝ) * 1 * 1 + 1 * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ ≤ 5 := by norm_num
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hpos : 0 < -x := neg_pos.mpr hx_neg
      have hcomp := (example1Osc_hasDerivAt_of_pos hpos).comp x (hasDerivAt_neg x)
      have heq : example1Osc ∘ Neg.neg = example1Osc := by ext t; simp [example1Osc, abs_neg]
      rw [heq] at hcomp
      rw [hcomp.deriv, mul_neg_one, abs_neg]
      exact hbound_pos (-x) hpos (by linarith [hx.1])
    · rw [example1Osc_hasDerivAt_zero.deriv]; norm_num
    · rw [(example1Osc_hasDerivAt_of_pos hx_pos).deriv]
      exact hbound_pos x hx_pos hx.2

private lemma example1Pwl_mono_and_lip_nonneg {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    0 ≤ example1Pwl y - example1Pwl x ∧ example1Pwl y - example1Pwl x ≤ 4 * (y - x) := by
  have hval_inv_le : ∀ {m k : ℕ}, 1 ≤ k → k ≤ m →
      (1 / (m : ℝ)) ^ 4 ≤ (1 / (k : ℝ)) ^ 4 ∧
        (1 / (k : ℝ)) ^ 4 - (1 / (m : ℝ)) ^ 4 ≤ 4 * (1 / (k : ℝ) - 1 / (m : ℝ)) := by
    intro m k hk hkm
    set p : ℝ := 1 / (k : ℝ)
    set q : ℝ := 1 / (m : ℝ)
    have hle : q ≤ p := one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hkm)
    have hp1 : p ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) (by positivity)
    have hq1 : q ≤ 1 := le_trans hle hp1
    have hp0 : 0 ≤ p := by positivity
    have hq0 : 0 ≤ q := by positivity
    refine ⟨by gcongr, ?_⟩
    have hfact : p ^ 4 - q ^ 4 = (p - q) * (p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3) := by ring
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ (n := 2) hp0 hp1
    have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ (n := 2) hq0 hq1
    have hsum : p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3 ≤ 4 := by
      nlinarith [pow_le_one₀ (n := 3) hp0 hp1, pow_le_one₀ (n := 3) hq0 hq1]
    rw [hfact]; nlinarith [sub_nonneg.mpr hle]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · have h0 : example1Pwl 0 = 0 := by simp [example1Pwl, example1PwlPos]
    rw [h0, sub_zero, sub_zero]
    refine ⟨example1Pwl_nonneg y, ?_⟩
    rcases eq_or_lt_of_le hxy with rfl | hy_pos
    · simp [h0]
    · obtain ⟨hk, hmemy⟩ := mem_Ico_of_pos_lt_one hy_pos hy1
      set k : ℕ := ⌈1 / y⌉₊ - 1
      rw [example1Pwl_of_mem_Ico hk hmemy]
      have hleft := example1Line_left hk
      have hsl := example1Slope_le_four hk
      have hq0 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
      have hq1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hq4 : (1 / ((k : ℝ) + 1)) ^ 4 ≤ 4 * (1 / ((k : ℝ) + 1)) := by
        have hq3 : (1 / ((k : ℝ) + 1)) ^ 3 ≤ 1 := pow_le_one₀ (n := 3) hq0 hq1
        calc (1 / ((k : ℝ) + 1)) ^ 4 = (1 / ((k : ℝ) + 1)) ^ 3 * (1 / ((k : ℝ) + 1)) := by ring
          _ ≤ 1 * (1 / ((k : ℝ) + 1)) := by gcongr
          _ ≤ 4 * (1 / ((k : ℝ) + 1)) := by linarith
      nlinarith [hmemy.1]
  · have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hx1 : x < 1 := lt_of_le_of_lt hxy hy1
    obtain ⟨hm, hmemx⟩ := mem_Ico_of_pos_lt_one hx_pos hx1
    obtain ⟨hk, hmemy⟩ := mem_Ico_of_pos_lt_one hy_pos hy1
    set m : ℕ := ⌈1 / x⌉₊ - 1
    set k : ℕ := ⌈1 / y⌉₊ - 1
    rw [example1Pwl_of_mem_Ico hm hmemx, example1Pwl_of_mem_Ico hk hmemy]
    have hkm : k ≤ m := by
      have := Nat.ceil_mono (one_div_le_one_div_of_le hx_pos hxy); omega
    rcases eq_or_lt_of_le hkm with heq | hkm_lt
    · rw [heq]; constructor <;> nlinarith [example1Slope_pos hm, example1Slope_le_four hm]
    · obtain ⟨hmid1, hmid2⟩ := hval_inv_le (k := k + 1) (m := m) (by omega) hkm_lt
      have hx_right := example1Line_right hm
      have hy_left := example1Line_left hk
      push_cast at hmid1 hmid2
      constructor <;>
        nlinarith [example1Slope_pos hm, example1Slope_le_four hm,
          example1Slope_pos hk, example1Slope_le_four hk, hmemx.2, hmemy.1]

private lemma lipschitzOnWith_example1Pwl :
    LipschitzOnWith 4 example1Pwl (Set.Ioo (-1) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  have hx1 : |x| < 1 := abs_lt.mpr hx
  have hy1 : |y| < 1 := abs_lt.mpr hy
  have heven : ∀ z, example1Pwl z = example1Pwl |z| := fun z ↦ by simp [example1Pwl, abs_abs]
  rw [heven x, heven y]
  have habs_le : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  rcases le_total |x| |y| with hle | hle
  · obtain ⟨h1, h2⟩ := example1Pwl_mono_and_lip_nonneg (abs_nonneg x) hle hy1
    rw [abs_sub_comm (example1Pwl |x|), abs_of_nonneg h1]
    have h3 : |y| - |x| ≤ |x - y| := le_trans (le_abs_self _) (abs_sub_comm |x| |y| ▸ habs_le)
    norm_num; linarith
  · obtain ⟨h1, h2⟩ := example1Pwl_mono_and_lip_nonneg (abs_nonneg y) hle hx1
    rw [abs_of_nonneg h1]
    have h3 : |x| - |y| ≤ |x - y| := le_trans (le_abs_self _) habs_le
    norm_num; linarith

private lemma lipschitzOnWith_example1Fun :
    LipschitzOnWith 9 example1Fun (Set.Ioo (-1) 1) := by
  have h := lipschitzOnWith_example1Osc.add lipschitzOnWith_example1Pwl
  have h9 : (5 : ℝ≥0) + 4 = 9 := by norm_num
  rw [h9] at h
  exact h

/-! #### Claim 1 and Claim 2 for `example1Fun` -/

/-- `example1Fun` is extended twice differentiable at `0` with gradient `0` and extended Hessian
`0`, yet is not differentiable on any neighborhood of `0`. -/
theorem example_3_1_claim1 :
    VariationalAnalysis.IsExtendedTwiceDiffAt (fun x : ℝ ↦ (example1Fun x : EReal)) 0 0 0 ∧
      ¬ (∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ example1Fun x) := by
  constructor
  · rw [isExtendedTwiceDiffAt_iff]
    let U : Set ℝ := Set.Ioo (-1) 1
    let S : Set ℝ := {x : ℝ | ∃ n : ℤ, n ≠ 0 ∧ x = 1 / (n : ℝ)}
    let D : Set ℝ := U \ S
    have hneg_notS : ∀ {x : ℝ}, x ∉ S → -x ∉ S := by
      rintro x hxS ⟨n, hn0, heq⟩
      apply hxS
      refine ⟨-n, neg_ne_zero.mpr hn0, ?_⟩
      have : x = -(1 / (n : ℝ)) := by linarith
      rw [this, Int.cast_neg]; ring
    refine ⟨U, D, 9, Ioo_mem_nhds (by norm_num) (by norm_num), sdiff_subset, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · have hsub : U \ D ⊆ Set.range (fun n : ℤ ↦ 1 / (n : ℝ)) := by
        intro x hx
        have hxS : x ∈ S := by by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩
        rcases hxS with ⟨n, _, rfl⟩; exact ⟨n, rfl⟩
      exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
    · exact fun x _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
    · simpa [EReal.toReal_coe] using lipschitzOnWith_example1Fun
    · rw [hasGradientAt_iff_hasFDerivAt]
      have h0 : HasDerivAt (fun x : ℝ ↦ ((example1Fun x : EReal)).toReal) 0 0 := by
        simpa [EReal.toReal_coe] using example1Fun_hasDerivAt_zero
      simpa [map_zero] using h0.hasFDerivAt
    · intro x hx
      simp only [EReal.toReal_coe]
      have hpos_diff : ∀ y : ℝ, 0 < y → y < 1 → y ∉ S → DifferentiableAt ℝ example1Fun y := by
        intro y hy0 hy1 hyS
        obtain ⟨hn, hmem⟩ := mem_Ico_of_pos_lt_one hy0 hy1
        set n : ℕ := ⌈1 / y⌉₊ - 1
        have hne : y ≠ 1 / ((n : ℝ) + 1) := fun heq ↦
          hyS ⟨(n : ℤ) + 1, by omega, by simpa using heq⟩
        exact (example1Fun_hasDerivAt_of_mem_Ioo hn
          ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩).differentiableAt
      rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
      · have hd := hpos_diff (-x) (neg_pos.mpr hx_neg) (by linarith [hx.1.1]) (hneg_notS hx.2)
        have hcomp := hd.comp x differentiableAt_id.neg
        have heq : example1Fun ∘ Neg.neg = example1Fun := by ext t; simp [example1Fun_neg]
        rwa [heq] at hcomp
      · exact example1Fun_hasDerivAt_zero.differentiableAt
      · exact hpos_diff x hx_pos hx.1.2 hx.2
    · have hbound : ∀ x ∈ D \ {0},
          ‖‖x - 0‖⁻¹ * ‖gradient (fun y ↦ ((example1Fun y : EReal)).toReal) x - 0 -
            (0 : ℝ →L[ℝ] ℝ) (x - 0)‖‖ ≤
            (10 / 3 : ℝ) * |x| ^ ((4 : ℝ) / 3) + |x| ^ ((1 : ℝ) / 3) + 32 * |x| ^ 2 := by
        intro x hx
        have hgrad_eq : gradient (fun z : ℝ ↦ ((example1Fun z : EReal)).toReal) x =
            deriv example1Fun x := by simp [EReal.toReal_coe, gradient_eq_deriv]
        rw [hgrad_eq, sub_zero, zero_apply, sub_zero, sub_zero]
        simp only [Real.norm_eq_abs]
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg x)) (abs_nonneg _))]
        have hpos_est : ∀ y : ℝ, 0 < y → y < 1 → y ∉ S →
            y⁻¹ * |deriv example1Fun y| ≤
              (10 / 3 : ℝ) * y ^ ((4 : ℝ) / 3) + y ^ ((1 : ℝ) / 3) + 32 * y ^ 2 := by
          intro y hy0 hy1 hyS
          obtain ⟨hn, hmem⟩ := mem_Ico_of_pos_lt_one hy0 hy1
          set n : ℕ := ⌈1 / y⌉₊ - 1
          have hne : y ≠ 1 / ((n : ℝ) + 1) := fun heq ↦
            hyS ⟨(n : ℤ) + 1, by omega, by simpa using heq⟩
          rw [(example1Fun_hasDerivAt_of_mem_Ioo hn
            ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩).deriv]
          have h7_nn : 0 ≤ y ^ ((7 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt hy0) _
          have h4_nn : 0 ≤ y ^ ((4 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt hy0) _
          have htri : |(10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) * Real.cos (1 / y) +
              y ^ ((4 : ℝ) / 3) * Real.sin (1 / y) + example1Slope n| ≤
              (10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) + y ^ ((4 : ℝ) / 3) + example1Slope n := by
            calc |(10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) * Real.cos (1 / y) +
                    y ^ ((4 : ℝ) / 3) * Real.sin (1 / y) + example1Slope n|
                ≤ |(10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) * Real.cos (1 / y) +
                    y ^ ((4 : ℝ) / 3) * Real.sin (1 / y)| + |example1Slope n| := abs_add_le _ _
              _ ≤ |(10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) * Real.cos (1 / y)| +
                    |y ^ ((4 : ℝ) / 3) * Real.sin (1 / y)| + |example1Slope n| := by
                  gcongr
                  exact abs_add_le _ _
              _ = (10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) * |Real.cos (1 / y)| +
                    y ^ ((4 : ℝ) / 3) * |Real.sin (1 / y)| + example1Slope n := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
                    abs_of_nonneg h7_nn, abs_of_nonneg h4_nn, abs_of_pos (example1Slope_pos hn)]
              _ ≤ (10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) * 1 + y ^ ((4 : ℝ) / 3) * 1 +
                    example1Slope n := by
                  gcongr
                  · exact Real.abs_cos_le_one _
                  · exact Real.abs_sin_le_one _
              _ = (10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) + y ^ ((4 : ℝ) / 3) + example1Slope n := by ring
          have hsl_bound : y⁻¹ * example1Slope n ≤ 32 * y ^ 2 := by
            have hinv_le : 1 / (n : ℝ) ≤ 2 * y := inv_le_two_mul_of_le hn hmem.1
            have hcube : 4 / (n : ℝ) ^ 3 ≤ 32 * y ^ 3 := by
              have : (1 / (n : ℝ)) ^ 3 ≤ (2 * y) ^ 3 := by gcongr
              have : 4 / (n : ℝ) ^ 3 = 4 * (1 / (n : ℝ)) ^ 3 := by ring
              nlinarith
            calc y⁻¹ * example1Slope n ≤ y⁻¹ * (32 * y ^ 3) := by
                  gcongr; exact le_trans (example1Slope_le_four_div_cube hn) hcube
              _ = 32 * y ^ 2 := by field_simp [ne_of_gt hy0]
          have hr1 : y⁻¹ * ((10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3)) =
              (10 / 3 : ℝ) * y ^ ((4 : ℝ) / 3) := by
            rw [← mul_assoc, mul_comm y⁻¹, mul_assoc, ← Real.rpow_neg_one y,
              ← Real.rpow_add hy0]; norm_num
          have hr2 : y⁻¹ * y ^ ((4 : ℝ) / 3) = y ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_neg_one y, ← Real.rpow_add hy0]; norm_num
          calc y⁻¹ * |(10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) * Real.cos (1 / y) +
                  y ^ ((4 : ℝ) / 3) * Real.sin (1 / y) +
                  ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1)) /
                    ((n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 3)|
              ≤ y⁻¹ * ((10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3) + y ^ ((4 : ℝ) / 3) +
                  example1Slope n) := by
                gcongr
                simpa [example1Slope] using htri
            _ = y⁻¹ * ((10 / 3 : ℝ) * y ^ ((7 : ℝ) / 3)) + y⁻¹ * y ^ ((4 : ℝ) / 3) +
                  y⁻¹ * example1Slope n := by ring
            _ ≤ (10 / 3 : ℝ) * y ^ ((4 : ℝ) / 3) + y ^ ((1 : ℝ) / 3) + 32 * y ^ 2 := by
                rw [hr1, hr2]; linarith
        rcases lt_or_gt_of_ne hx.2 with hx_neg | hx_pos
        · have hderiv_neg : deriv example1Fun x = -deriv example1Fun (-x) := by
            have heq : example1Fun = fun t ↦ example1Fun (-t) := by ext t; simp [example1Fun_neg]
            conv_lhs => rw [heq]
            rw [deriv_comp_neg]
          rw [abs_of_neg hx_neg, hderiv_neg, abs_neg]
          exact hpos_est (-x) (neg_pos.mpr hx_neg) (by linarith [hx.1.1.1]) (hneg_notS hx.1.2)
        · rw [abs_of_pos hx_pos]
          exact hpos_est x hx_pos hx.1.1.2 hx.1.2
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) ?_
      have hcont : Continuous (fun x : ℝ ↦
          (10 / 3 : ℝ) * |x| ^ ((4 : ℝ) / 3) + |x| ^ ((1 : ℝ) / 3) + 32 * |x| ^ 2) :=
        ((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))).add
          (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))).add (by fun_prop)
      have h0 : (10 / 3 : ℝ) * |(0 : ℝ)| ^ ((4 : ℝ) / 3) + |(0 : ℝ)| ^ ((1 : ℝ) / 3) +
          32 * |(0 : ℝ)| ^ 2 = 0 := by
        rw [abs_zero, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; norm_num
      exact ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by rw [h0])
  · intro hev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hmem : dist (1 / ((n + 1 : ℕ) : ℝ)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; simpa using hn
    exact example1Fun_not_differentiableAt_inv (n := n + 1) (by omega) (hball hmem)

/-- Consequently, `example1Fun` is not classically twice differentiable at `0`. -/
theorem example_3_1_not_twiceDiffAt_zero :
    ¬ ∃ H : ℝ →L[ℝ] ℝ,
      (∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ example1Fun x) ∧
        HasFDerivAt (gradient example1Fun) H 0 := by
  rintro ⟨_, hdiff, _⟩
  exact example_3_1_claim1.2 hdiff

private lemma pi_mul_nat_not_inv_nat {k m : ℕ} (hk : 1 ≤ k) :
    1 / (2 * (k : ℝ) * Real.pi) ≠ 1 / ((m : ℝ) + 1) := by
  intro h
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have heq : 2 * (k : ℝ) * Real.pi = (m : ℝ) + 1 := inv_injective (by simpa [one_div] using h)
  exact irrational_pi ⟨((m + 1 : ℕ) : ℚ) / (2 * k : ℚ), by
    push_cast; field_simp [ne_of_gt hk_pos]; linarith⟩

private lemma pi_half_add_not_inv_nat {k m : ℕ} :
    1 / (Real.pi / 2 + 2 * (k : ℝ) * Real.pi) ≠ 1 / ((m : ℝ) + 1) := by
  intro h
  have heq : Real.pi / 2 + 2 * (k : ℝ) * Real.pi = (m : ℝ) + 1 :=
    inv_injective (by simpa [one_div] using h)
  have hden : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
  exact irrational_pi ⟨(2 * (m + 1) : ℚ) / (4 * k + 1 : ℚ), by
    push_cast; field_simp [hden]; linarith⟩

/-- `example1Fun` is not prox-regular at `0` for `0`. -/
theorem example_3_1_claim2 :
    ¬ VariationalAnalysis.IsProxRegularAtFor (fun x : ℝ ↦ (example1Fun x : EReal)) 0 0 := by
  intro hprox
  have hcont_real : ContinuousAt example1Fun 0 :=
    lipschitzOnWith_example1Fun.continuousOn.continuousAt
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hcont : IsSubdifferentiallyContinuousAtFor (fun x : ℝ ↦ (example1Fun x : EReal)) 0 0 :=
    isSubdifferentiallyContinuousAtFor_of_continuousAt (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (continuous_coe_real_ereal.continuousAt.comp hcont_real)
  obtain ⟨r, hr, ε, hε, hhypo⟩ := hypomonotone_of_isProxRegularAtFor hprox hcont
  let u : ℕ → ℝ := fun k ↦ 1 / (2 * ((k + 1 : ℕ) : ℝ) * Real.pi)
  let x : ℕ → ℝ := fun k ↦ 1 / (Real.pi / 2 + 2 * ((k + 1 : ℕ) : ℝ) * Real.pi)
  have hu_pos : ∀ k, 0 < u k := fun k ↦ by dsimp [u]; have := Real.pi_pos; positivity
  have hx_pos : ∀ k, 0 < x k := fun k ↦ by dsimp [x]; have := Real.pi_pos; positivity
  have hx_lt_u : ∀ k, x k < u k := fun k ↦ by
    dsimp [u, x]; have := Real.pi_pos
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hu_lt1 : ∀ k, u k < 1 := fun k ↦ by
    dsimp [u]
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    rw [div_lt_one (by positivity)]; nlinarith
  have hx_lt1 : ∀ k, x k < 1 := fun k ↦ lt_trans (hx_lt_u k) (hu_lt1 k)
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ) * Real.pi) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)).atTop_mul_const Real.pi_pos
    have hcomp : Tendsto (fun k : ℕ ↦ (2 * ((k + 1 : ℕ) : ℝ) * Real.pi)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa [u, one_div] using hcomp
  have hx_tend : Tendsto x atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ le_of_lt (hx_pos k)) (fun k ↦ le_of_lt (hx_lt_u k)) hu_tend
  let mu : ℕ → ℕ := fun k ↦ ⌈1 / u k⌉₊ - 1
  let nx : ℕ → ℕ := fun k ↦ ⌈1 / x k⌉₊ - 1
  let vu : ℕ → ℝ := fun k ↦ (10 / 3 : ℝ) * (u k) ^ ((7 : ℝ) / 3) + example1Slope (mu k)
  let vx : ℕ → ℝ := fun k ↦ (x k) ^ ((4 : ℝ) / 3) + example1Slope (nx k)
  have hvu_deriv : ∀ k, HasDerivAt example1Fun (vu k) (u k) := by
    intro k
    obtain ⟨hm, hmem⟩ := mem_Ico_of_pos_lt_one (hu_pos k) (hu_lt1 k)
    have hne : u k ≠ 1 / ((mu k : ℝ) + 1) := pi_mul_nat_not_inv_nat (k := k + 1) (by omega)
    have hd := example1Fun_hasDerivAt_of_mem_Ioo hm ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩
    have hinv : 1 / u k = 2 * ((k + 1 : ℕ) : ℝ) * Real.pi := by simp [u]
    have hcos : Real.cos (1 / u k) = 1 := by rw [hinv]; exact cos_two_mul_nat_mul_pi (k + 1)
    have hsin : Real.sin (1 / u k) = 0 := by rw [hinv]; exact sin_two_mul_nat_mul_pi (k + 1)
    rw [hcos, hsin] at hd
    convert hd using 1; dsimp [vu, mu, example1Slope]; ring
  have hvx_deriv : ∀ k, HasDerivAt example1Fun (vx k) (x k) := by
    intro k
    obtain ⟨hn, hmem⟩ := mem_Ico_of_pos_lt_one (hx_pos k) (hx_lt1 k)
    have hne : x k ≠ 1 / ((nx k : ℝ) + 1) := pi_half_add_not_inv_nat (k := k + 1)
    have hd := example1Fun_hasDerivAt_of_mem_Ioo hn ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩
    have hinv : 1 / x k = Real.pi / 2 + 2 * ((k + 1 : ℕ) : ℝ) * Real.pi := by simp [x]
    have hcos : Real.cos (1 / x k) = 0 := by
      rw [hinv]; exact cos_pi_div_two_add_two_mul_nat_mul_pi (k + 1)
    have hsin : Real.sin (1 / x k) = 1 := by
      rw [hinv]; exact sin_pi_div_two_add_two_mul_nat_mul_pi (k + 1)
    rw [hcos, hsin] at hd
    convert hd using 1; dsimp [vx, nx, example1Slope]; ring
  have hslope_le : ∀ {y : ℝ}, 0 < y → y < 1 → example1Slope (⌈1 / y⌉₊ - 1) ≤ 32 * y ^ 3 := by
    intro y hy0 hy1
    obtain ⟨hn, hmem⟩ := mem_Ico_of_pos_lt_one hy0 hy1
    set n : ℕ := ⌈1 / y⌉₊ - 1
    have hinv_le : 1 / (n : ℝ) ≤ 2 * y := inv_le_two_mul_of_le hn hmem.1
    have hcube : (1 / (n : ℝ)) ^ 3 ≤ (2 * y) ^ 3 := by gcongr
    have h1 := example1Slope_le_four_div_cube hn
    have h2 : 4 / (n : ℝ) ^ 3 = 4 * (1 / (n : ℝ)) ^ 3 := by ring
    linarith
  have hvu_tend : Tendsto vu atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) (?_ : Tendsto
        (fun k ↦ (10 / 3 : ℝ) * (u k) ^ ((7 : ℝ) / 3) + 32 * (u k) ^ 3) atTop (𝓝 0))
    · obtain ⟨hm, _⟩ := mem_Ico_of_pos_lt_one (hu_pos k) (hu_lt1 k)
      dsimp [vu]
      have h1 : 0 ≤ (u k) ^ ((7 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt (hu_pos k)) _
      linarith [example1Slope_pos hm]
    · dsimp [vu, mu]; gcongr; exact hslope_le (hu_pos k) (hu_lt1 k)
    · have hcont : Continuous (fun t : ℝ ↦ (10 / 3 : ℝ) * t ^ ((7 : ℝ) / 3) + 32 * t ^ 3) :=
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).add
          (by fun_prop)
      have h0 : (10 / 3 : ℝ) * (0 : ℝ) ^ ((7 : ℝ) / 3) + 32 * (0 : ℝ) ^ 3 = 0 := by
        rw [Real.zero_rpow (by norm_num)]; norm_num
      exact ((hcont.tendsto 0).comp hu_tend).trans (by rw [h0])
  have hvx_tend : Tendsto vx atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) (?_ : Tendsto
        (fun k ↦ (x k) ^ ((4 : ℝ) / 3) + 32 * (x k) ^ 3) atTop (𝓝 0))
    · obtain ⟨hn, _⟩ := mem_Ico_of_pos_lt_one (hx_pos k) (hx_lt1 k)
      dsimp [vx]
      have h1 : 0 ≤ (x k) ^ ((4 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt (hx_pos k)) _
      linarith [example1Slope_pos hn]
    · dsimp [vx, nx]; gcongr; exact hslope_le (hx_pos k) (hx_lt1 k)
    · have hcont : Continuous (fun t : ℝ ↦ t ^ ((4 : ℝ) / 3) + 32 * t ^ 3) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).add (by fun_prop)
      have h0 : (0 : ℝ) ^ ((4 : ℝ) / 3) + 32 * (0 : ℝ) ^ 3 = 0 := by
        rw [Real.zero_rpow (by norm_num)]; norm_num
      exact ((hcont.tendsto 0).comp hx_tend).trans (by rw [h0])
  have hball_mem : Metric.closedBall (0 : ℝ) ε ∈ 𝓝 0 := Metric.closedBall_mem_nhds 0 hε
  have hfactor_tend : Tendsto (fun k ↦
      (10 / 3 : ℝ) * u k + 32 * (u k) ^ ((5 : ℝ) / 3) +
        r * (Real.pi / 2) * (u k) ^ ((2 : ℝ) / 3) - 1 / 4) atTop (𝓝 (-1 / 4)) := by
    have hcont : Continuous (fun t : ℝ ↦
        (10 / 3 : ℝ) * t + 32 * t ^ ((5 : ℝ) / 3) +
          r * (Real.pi / 2) * t ^ ((2 : ℝ) / 3) - 1 / 4) :=
      (((continuous_const.mul continuous_id).add
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)))).add
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)))).sub
        continuous_const
    have h0 : (10 / 3 : ℝ) * (0 : ℝ) + 32 * (0 : ℝ) ^ ((5 : ℝ) / 3) +
        r * (Real.pi / 2) * (0 : ℝ) ^ ((2 : ℝ) / 3) - 1 / 4 = -1 / 4 := by
      rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; norm_num
    exact ((hcont.tendsto 0).comp hu_tend).trans (by rw [h0])
  obtain ⟨k, hku, hkx, hkvu, hkvx, hkneg⟩ :=
    ((hu_tend.eventually hball_mem).and ((hx_tend.eventually hball_mem).and
      ((hvu_tend.eventually hball_mem).and ((hvx_tend.eventually hball_mem).and
        (hfactor_tend.eventually (Iio_mem_nhds (show (-1 / 4 : ℝ) < 0 by norm_num))))))).exists
  have hineq := hhypo (x k) hkx (u k) hku
    (vx k) ⟨hasDerivAt_mem_innerLimitingSubdiff (hvx_deriv k), hkvx⟩
    (vu k) ⟨hasDerivAt_mem_innerLimitingSubdiff (hvu_deriv k), hkvu⟩
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hineq
  have hx_ge_half : u k / 2 ≤ x k := by
    dsimp [u, x]
    have hpi := Real.pi_pos
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    have hden : Real.pi / 2 + 2 * ((k + 1 : ℕ) : ℝ) * Real.pi ≤
        2 * (2 * ((k + 1 : ℕ) : ℝ) * Real.pi) := by nlinarith
    have h1 := one_div_le_one_div_of_le (show 0 < Real.pi / 2 + 2 * ((k + 1 : ℕ) : ℝ) * Real.pi
      by positivity) hden
    have h2 : 1 / (2 * ((k + 1 : ℕ) : ℝ) * Real.pi) / 2 =
        1 / (2 * (2 * ((k + 1 : ℕ) : ℝ) * Real.pi)) := by ring
    linarith
  have hx43_ge : (1 / 4 : ℝ) * (u k) ^ ((4 : ℝ) / 3) ≤ (x k) ^ ((4 : ℝ) / 3) := by
    have h1 : (u k / 2) ^ ((4 : ℝ) / 3) ≤ (x k) ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hx_ge_half (by norm_num)
    have h2 : (u k / 2) ^ ((4 : ℝ) / 3) = (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) * (u k) ^ ((4 : ℝ) / 3) := by
      rw [div_eq_mul_inv, mul_comm (u k), Real.mul_rpow (by positivity) (le_of_lt (hu_pos k)),
        one_div]
    have h3 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) := by
      have hsq : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      norm_num at hsq; exact hsq
    calc (1 / 4 : ℝ) * (u k) ^ ((4 : ℝ) / 3)
        ≤ (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) * (u k) ^ ((4 : ℝ) / 3) := by gcongr
      _ = (u k / 2) ^ ((4 : ℝ) / 3) := h2.symm
      _ ≤ (x k) ^ ((4 : ℝ) / 3) := h1
  have hdiff_le : u k - x k ≤ (Real.pi / 2) * (u k) ^ 2 := by
    have hident : u k - x k = (Real.pi / 2) * u k * x k := by
      dsimp [u, x]
      have hpi := Real.pi_pos
      have h1 : 2 * ((k + 1 : ℕ) : ℝ) * Real.pi ≠ 0 := by positivity
      have h2 : Real.pi / 2 + 2 * ((k + 1 : ℕ) : ℝ) * Real.pi ≠ 0 := by positivity
      field_simp; ring
    rw [hident]
    have hpi := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (hx_lt_u k))
      (mul_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2) (le_of_lt (hu_pos k)))]
  have hnx_pos : 0 < example1Slope (nx k) :=
    example1Slope_pos (mem_Ico_of_pos_lt_one (hx_pos k) (hx_lt1 k)).1
  have hmu_le : example1Slope (mu k) ≤ 32 * (u k) ^ 3 := hslope_le (hu_pos k) (hu_lt1 k)
  have hu_pos_k := hu_pos k
  have hrew : (10 / 3 : ℝ) * (u k) ^ ((7 : ℝ) / 3) + 32 * (u k) ^ 3 +
      r * ((Real.pi / 2) * (u k) ^ 2) - (1 / 4 : ℝ) * (u k) ^ ((4 : ℝ) / 3) =
      (u k) ^ ((4 : ℝ) / 3) *
        ((10 / 3 : ℝ) * u k + 32 * (u k) ^ ((5 : ℝ) / 3) +
          r * (Real.pi / 2) * (u k) ^ ((2 : ℝ) / 3) - 1 / 4) := by
    have hp7 : (u k) ^ ((7 : ℝ) / 3) = (u k) ^ ((4 : ℝ) / 3) * u k := by
      calc (u k) ^ ((7 : ℝ) / 3) = (u k) ^ ((4 : ℝ) / 3 + 1) := by norm_num
        _ = (u k) ^ ((4 : ℝ) / 3) * (u k) ^ (1 : ℝ) := Real.rpow_add hu_pos_k _ _
        _ = (u k) ^ ((4 : ℝ) / 3) * u k := by rw [Real.rpow_one]
    have hp3 : (u k) ^ 3 = (u k) ^ ((4 : ℝ) / 3) * (u k) ^ ((5 : ℝ) / 3) := by
      rw [← Real.rpow_add hu_pos_k, ← Real.rpow_natCast (u k) 3]; norm_num
    have hp2 : (u k) ^ 2 = (u k) ^ ((4 : ℝ) / 3) * (u k) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hu_pos_k, ← Real.rpow_natCast (u k) 2]; norm_num
    rw [hp7, hp3, hp2]; ring
  have hstrict : vu k - vx k + r * (u k - x k) < 0 := by
    have hupper : vu k - vx k + r * (u k - x k) ≤
        (10 / 3 : ℝ) * (u k) ^ ((7 : ℝ) / 3) + 32 * (u k) ^ 3 +
          r * ((Real.pi / 2) * (u k) ^ 2) - (1 / 4 : ℝ) * (u k) ^ ((4 : ℝ) / 3) := by
      dsimp [vu, vx]; nlinarith
    rw [hrew] at hupper
    exact lt_of_le_of_lt hupper (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hu_pos_k _) hkneg)
  have hprod_neg : (u k - x k) * (vu k - vx k) + r * (u k - x k) ^ 2 < 0 := by
    have : (u k - x k) * (vu k - vx k) + r * (u k - x k) ^ 2 =
        (u k - x k) * (vu k - vx k + r * (u k - x k)) := by ring
    rw [this]; exact mul_neg_of_pos_of_neg (sub_pos.mpr (hx_lt_u k)) hstrict
  linarith

/-! ### Part 2: Classical Twice Differentiability Without Prox-Regularity -/

/-- The oscillatory derivative `x ↦ x^2 sin(1 / x^2)` extended by `0` at `0`. -/
noncomputable def example2Grad (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / x ^ 2)

/-- Definitional unfolding of `example2Grad`. -/
theorem example2Grad_def :
    example2Grad = fun x : ℝ ↦ if x = 0 then 0 else x ^ 2 * Real.sin (1 / x ^ 2) := by rfl

/-- Pointwise evaluation of `example2Grad`. -/
@[simp]
theorem example2Grad_apply (x : ℝ) :
    example2Grad x = if x = 0 then 0 else x ^ 2 * Real.sin (1 / x ^ 2) := by rfl

/-- The antiderivative `x ↦ ∫ t in 0..x, example2Grad t`. -/
noncomputable def example2Fun (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, example2Grad t

/-- Definitional unfolding of `example2Fun`. -/
theorem example2Fun_def :
    example2Fun = fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, example2Grad t := by rfl

/-- Pointwise evaluation of `example2Fun`. -/
@[simp]
theorem example2Fun_apply (x : ℝ) :
    example2Fun x = ∫ t in (0 : ℝ)..x, example2Grad t := by rfl

/-- `example2Grad` is continuous everywhere on `ℝ`. -/
theorem continuous_example2Grad : Continuous example2Grad := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, example2Grad_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hbound : ∀ t : ℝ, ‖example2Grad t‖ ≤ t ^ 2 := by
      intro t
      rw [example2Grad_apply]
      split_ifs with ht
      · simp [ht]
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t)]
        calc t ^ 2 * |Real.sin (1 / t ^ 2)| ≤ t ^ 2 * 1 := by
              gcongr; exact Real.abs_sin_le_one _
          _ = t ^ 2 := mul_one _
    refine squeeze_zero_norm hbound ?_
    simpa using (continuous_pow 2 : Continuous fun t : ℝ ↦ t ^ 2).tendsto 0
  · have heq : example2Grad =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ 2 * Real.sin (1 / t ^ 2) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      simp [example2Grad_apply, ht]
    refine ContinuousAt.congr ?_ heq.symm
    exact ((continuous_pow 2).continuousAt.mul
      (Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div (continuous_pow 2).continuousAt (pow_ne_zero 2 hx))))

/-- `example2Fun` is differentiable at every `x : ℝ` with derivative `example2Grad x`. -/
theorem example2Fun_hasDerivAt (x : ℝ) : HasDerivAt example2Fun (example2Grad x) x := by
  have hint : IntervalIntegrable example2Grad volume 0 x :=
    continuous_example2Grad.intervalIntegrable 0 x
  have hmeas : StronglyMeasurableAtFilter example2Grad (𝓝 x) volume :=
    continuous_example2Grad.stronglyMeasurableAtFilter volume (𝓝 x)
  simpa [example2Fun_def] using
    intervalIntegral.integral_hasDerivAt_right hint hmeas continuous_example2Grad.continuousAt

/-- `example2Grad` is differentiable at `0` with derivative `0`. -/
theorem example2Grad_hasDerivAt_zero : HasDerivAt example2Grad 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hbound : ∀ t : ℝ, ‖t⁻¹ • (example2Grad (0 + t) - example2Grad 0)‖ ≤ |t| := by
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · simp only [zero_add, example2Grad_apply, ↓reduceIte, ht, sub_zero, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg t)]
      calc |t|⁻¹ * (t ^ 2 * |Real.sin (1 / t ^ 2)|)
          ≤ |t|⁻¹ * (t ^ 2 * 1) := by gcongr; exact Real.abs_sin_le_one _
        _ = |t| := by rw [mul_one, ← sq_abs]; field_simp [abs_ne_zero.mpr ht]
  refine squeeze_zero_norm hbound ?_
  simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

/-- For `x ≠ 0`, `example2Grad` has derivative `2 x sin(1/x^2) - (2/x) cos(1/x^2)`. -/
theorem example2Grad_hasDerivAt_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt example2Grad
      (2 * x * Real.sin (1 / x ^ 2) - (2 / x) * Real.cos (1 / x ^ 2)) x := by
  have heq : example2Grad =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ 2 * Real.sin (1 / t ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    simp [example2Grad_apply, ht]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t ^ 2) ((0 * x ^ 2 - 1 * (2 * x)) / (x ^ 2) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div hsq (pow_ne_zero 2 hx)
  convert hsq.mul hinv.sin using 1
  field_simp [hx]; ring

/-- `example2Fun` is twice differentiable everywhere on `ℝ` with `deriv example2Fun 0 = 0` and
`deriv (deriv example2Fun) 0 = 0`, yet is not prox-regular at `0` for `0`. -/
theorem example_3_2 :
    (∀ x : ℝ, DifferentiableAt ℝ example2Fun x) ∧
      (∀ x : ℝ, DifferentiableAt ℝ (deriv example2Fun) x) ∧
      deriv example2Fun 0 = 0 ∧
      deriv (deriv example2Fun) 0 = 0 ∧
      ¬ VariationalAnalysis.IsProxRegularAtFor (fun x : ℝ ↦ (example2Fun x : EReal)) 0 0 := by
  have hderiv_eq : deriv example2Fun = example2Grad := by
    ext x; exact (example2Fun_hasDerivAt x).deriv
  refine ⟨fun x ↦ (example2Fun_hasDerivAt x).differentiableAt, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hderiv_eq]
    by_cases hx : x = 0
    · subst hx; exact example2Grad_hasDerivAt_zero.differentiableAt
    · exact (example2Grad_hasDerivAt_of_ne_zero hx).differentiableAt
  · simp [hderiv_eq]
  · rw [hderiv_eq, example2Grad_hasDerivAt_zero.deriv]
  · intro hprox
    have hcont : IsSubdifferentiallyContinuousAtFor (fun x : ℝ ↦ (example2Fun x : EReal)) 0 0 :=
      isSubdifferentiallyContinuousAtFor_of_continuousAt (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (continuous_coe_real_ereal.continuousAt.comp (example2Fun_hasDerivAt 0).continuousAt)
    obtain ⟨r, hr, ε, hε, hhypo⟩ := hypomonotone_of_isProxRegularAtFor hprox hcont
    let a : ℕ → ℝ := fun k ↦ 2 * ((k + 1 : ℕ) : ℝ) * Real.pi
    let b : ℕ → ℝ := fun k ↦ Real.pi / 2 + 2 * ((k + 1 : ℕ) : ℝ) * Real.pi
    let u : ℕ → ℝ := fun k ↦ 1 / Real.sqrt (a k)
    let x : ℕ → ℝ := fun k ↦ 1 / Real.sqrt (b k)
    have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp [a]; have := Real.pi_pos; positivity
    have hb_pos : ∀ k, 0 < b k := fun k ↦ by dsimp [b]; have := Real.pi_pos; positivity
    have ha_lt_b : ∀ k, a k < b k := fun k ↦ by dsimp [a, b]; linarith [Real.pi_pos]
    have hu_pos : ∀ k, 0 < u k := fun k ↦ one_div_pos.mpr (Real.sqrt_pos.mpr (ha_pos k))
    have hx_pos : ∀ k, 0 < x k := fun k ↦ one_div_pos.mpr (Real.sqrt_pos.mpr (hb_pos k))
    have hx_lt_u : ∀ k, x k < u k := fun k ↦
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (ha_pos k))
        (Real.sqrt_lt_sqrt (le_of_lt (ha_pos k)) (ha_lt_b k))
    have ha_tend : Tendsto a atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)).atTop_mul_const Real.pi_pos
    have hu_tend : Tendsto u atTop (𝓝 0) := by
      have hcomp : Tendsto (fun k : ℕ ↦ (Real.sqrt (a k))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ha_tend)
      simpa [u, one_div] using hcomp
    have hx_tend : Tendsto x atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ le_of_lt (hx_pos k)) (fun k ↦ le_of_lt (hx_lt_u k)) hu_tend
    have hgu : ∀ k, example2Grad (u k) = 0 := by
      intro k
      rw [example2Grad_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_gt (hu_pos k))]
      have hinv : 1 / (u k) ^ 2 = a k := by
        dsimp [u]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (ha_pos k)), one_div_one_div]
      rw [hinv, show Real.sin (a k) = 0 from sin_two_mul_nat_mul_pi (k + 1), mul_zero]
    have hgx : ∀ k, example2Grad (x k) = 1 / b k := by
      intro k
      rw [example2Grad_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_gt (hx_pos k))]
      have hsq : (x k) ^ 2 = 1 / b k := by
        dsimp [x]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (hb_pos k))]
      rw [hsq, one_div_one_div,
        show Real.sin (b k) = 1 from sin_pi_div_two_add_two_mul_nat_mul_pi (k + 1), mul_one]
    have hgx_tend : Tendsto (fun k ↦ example2Grad (x k)) atTop (𝓝 0) := by
      have hbt : Tendsto b atTop atTop :=
        tendsto_atTop_mono (fun k ↦ le_of_lt (ha_lt_b k)) ha_tend
      have h1 : Tendsto (fun k ↦ (b k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hbt
      have hfun : (fun k ↦ example2Grad (x k)) = fun k ↦ (b k)⁻¹ := by
        ext k; rw [hgx k, one_div]
      rw [hfun]; exact h1
    have hball_mem : Metric.closedBall (0 : ℝ) ε ∈ 𝓝 0 := Metric.closedBall_mem_nhds 0 hε
    have hev_small : ∀ᶠ k in atTop, r * (Real.pi / 2) * u k < 1 := by
      have ht : Tendsto (fun k ↦ r * (Real.pi / 2) * u k) atTop (𝓝 0) := by
        simpa using hu_tend.const_mul (r * (Real.pi / 2))
      exact ht.eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨k, hku, hkx, hkgx, hksmall⟩ :=
      ((hu_tend.eventually hball_mem).and ((hx_tend.eventually hball_mem).and
        ((hgx_tend.eventually hball_mem).and hev_small))).exists
    have hgu_ball : example2Grad (u k) ∈ Metric.closedBall 0 ε := by
      rw [hgu k]; exact Metric.mem_closedBall_self (le_of_lt hε)
    have hineq := hhypo (x k) hkx (u k) hku
      (example2Grad (x k)) ⟨hasDerivAt_mem_innerLimitingSubdiff (example2Fun_hasDerivAt (x k)),
        hkgx⟩
      (example2Grad (u k)) ⟨hasDerivAt_mem_innerLimitingSubdiff (example2Fun_hasDerivAt (u k)),
        hgu_ball⟩
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hineq
    have hdiff_le : u k - x k ≤ (Real.pi / 2) * u k / b k := by
      have hsa : 0 < Real.sqrt (a k) := Real.sqrt_pos.mpr (ha_pos k)
      have hsb : 0 < Real.sqrt (b k) := Real.sqrt_pos.mpr (hb_pos k)
      have hident : u k - x k =
          (Real.pi / 2) / (Real.sqrt (a k) * Real.sqrt (b k) *
            (Real.sqrt (b k) + Real.sqrt (a k))) := by
        dsimp [u, x]
        have hsum_ne : Real.sqrt (b k) + Real.sqrt (a k) ≠ 0 := by positivity
        have hsqdiff : (Real.sqrt (b k) - Real.sqrt (a k)) *
            (Real.sqrt (b k) + Real.sqrt (a k)) = Real.pi / 2 := by
          calc (Real.sqrt (b k) - Real.sqrt (a k)) * (Real.sqrt (b k) + Real.sqrt (a k))
              = (Real.sqrt (b k)) ^ 2 - (Real.sqrt (a k)) ^ 2 := by ring
            _ = b k - a k := by
                rw [Real.sq_sqrt (le_of_lt (hb_pos k)), Real.sq_sqrt (le_of_lt (ha_pos k))]
            _ = Real.pi / 2 := by dsimp [a, b]; ring
        field_simp [ne_of_gt hsa, ne_of_gt hsb, hsum_ne]; linarith
      rw [hident]
      have hden_ge : Real.sqrt (a k) * b k ≤
          Real.sqrt (a k) * Real.sqrt (b k) * (Real.sqrt (b k) + Real.sqrt (a k)) := by
        have h1 : b k ≤ Real.sqrt (b k) * (Real.sqrt (b k) + Real.sqrt (a k)) := by
          have := Real.mul_self_sqrt (le_of_lt (hb_pos k)); nlinarith
        nlinarith
      have hrew : (Real.pi / 2) * u k / b k = (Real.pi / 2) / (Real.sqrt (a k) * b k) := by
        dsimp [u]; field_simp [ne_of_gt hsa, ne_of_gt (hb_pos k)]
      rw [hrew]
      exact div_le_div_of_nonneg_left (by linarith [Real.pi_pos]) (by positivity) hden_ge
    have hfactor_neg : example2Grad (u k) - example2Grad (x k) + r * (u k - x k) < 0 := by
      rw [hgu k, hgx k, zero_sub]
      have h1 : -(1 / b k) + r * (u k - x k) ≤ (1 / b k) * (r * (Real.pi / 2) * u k - 1) := by
        have hmul := mul_le_mul_of_nonneg_left hdiff_le (le_of_lt hr)
        have : r * ((Real.pi / 2) * u k / b k) = (1 / b k) * (r * (Real.pi / 2) * u k) := by ring
        linarith
      exact lt_of_le_of_lt h1
        (mul_neg_of_pos_of_neg (one_div_pos.mpr (hb_pos k)) (sub_neg.mpr hksmall))
    have hprod_neg :
        (u k - x k) * (example2Grad (u k) - example2Grad (x k)) + r * (u k - x k) ^ 2 < 0 := by
      have : (u k - x k) * (example2Grad (u k) - example2Grad (x k)) + r * (u k - x k) ^ 2 =
          (u k - x k) * (example2Grad (u k) - example2Grad (x k) + r * (u k - x k)) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg (sub_pos.mpr (hx_lt_u k)) hfactor_neg
    linarith

end Papers.arxiv_2109_03399
