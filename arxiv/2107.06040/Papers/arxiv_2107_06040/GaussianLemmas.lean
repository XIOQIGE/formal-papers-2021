module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Standard Gaussian Quantile Bounds and Tail Asymptotics

Formalization of Lemma 2 (`TSA-MAIN-With-Details-With_supp.tex:888–928`) from `arXiv:2107.06040v4`
(*The Cauchy Combination Test under Arbitrary Dependence Structures* by Mingya Long,
Zhengbang Li, Wei Zhang, and Qizhai Li), proved under standard Lean axioms on top of
`ProbabilityTheory.gaussianQ`, `ProbabilityTheory.millsRatio`, and
`MeasureTheory.Measure.quantile`:

1. Two-sided non-asymptotic Mills' ratio quantile bounds (`lemma2_i_left`, `lemma2_i_right`,
   `lemma2_i`) for every $x > 0$:
   $$\Phi^{-1}\!\left(1 - \frac{\phi(x)}{x}\right) \le x
     \le \Phi^{-1}\!\left(1 - \frac{\phi(x)}{x} \cdot \frac{x^2}{1 + x^2}\right).$$
2. Upper-tail logarithmic quantile sandwich as $y \to 0^+$ (`lemma2_ii_upper`, `lemma2_ii_lower`,
   `lemma2_ii`, together with explicit threshold versions `lemma2_ii_upper_exists`,
   `lemma2_ii_lower_exists`, `lemma2_ii_exists`):
   $$\sqrt{\log(1 / y^2) + 1} - 1 \le \Phi^{-1}(1 - y) \le \sqrt{\log(1 / y^2)}.$$
3. Cramér's extreme-value quantile expansion (`cramerQuantileApprox`,
   `cramerQuantileApprox_real_isBigO`, `cramerQuantileApprox_nat_isBigO`) for fixed $a > 0$:
   $$\Phi^{-1}\!\left(1 - \frac{a}{m}\right)
     = \sqrt{2 \log m} - \frac{\log(\log m) + \log(4\pi)}{\sqrt{8 \log m}}
       - \frac{\log a}{\sqrt{2 \log m}} + O\!\left(\frac{1}{\log m}\right).$$
4. Local expansion around the median as $y \to 0^+$ (`hasStrictDerivAt_gaussianReal_quantile_half`,
   `lemma2_iv_isLittleO`, `lemma2_iv_eventually_le`, `lemma2_iv`):
   $$\Phi^{-1}\!\left(\frac{1}{2} + y\right) = \sqrt{2\pi}\,y + o(y) \le \pi y.$$
5. Combined bundle `lemma2_gaussian_quantile_asymptotics` packaging all four parts.

## Main declarations

- `Papers.«arxiv-2107.06040».cramerQuantileApprox`,
  `Papers.«arxiv-2107.06040».cramerQuantileApprox_def`,
  `Papers.«arxiv-2107.06040».cramerQuantileApprox_apply`
- `Papers.«arxiv-2107.06040».lemma2_i_left`,
  `Papers.«arxiv-2107.06040».lemma2_i_right`,
  `Papers.«arxiv-2107.06040».lemma2_i`
- `Papers.«arxiv-2107.06040».lemma2_ii_upper_exists`,
  `Papers.«arxiv-2107.06040».lemma2_ii_lower_exists`,
  `Papers.«arxiv-2107.06040».lemma2_ii_exists`,
  `Papers.«arxiv-2107.06040».lemma2_ii_upper`,
  `Papers.«arxiv-2107.06040».lemma2_ii_lower`,
  `Papers.«arxiv-2107.06040».lemma2_ii`
- `Papers.«arxiv-2107.06040».cramerQuantileApprox_real_isBigO`,
  `Papers.«arxiv-2107.06040».cramerQuantileApprox_nat_isBigO`
- `Papers.«arxiv-2107.06040».hasStrictDerivAt_gaussianReal_quantile_half`,
  `Papers.«arxiv-2107.06040».lemma2_iv_isLittleO`,
  `Papers.«arxiv-2107.06040».lemma2_iv_eventually_le`,
  `Papers.«arxiv-2107.06040».lemma2_iv`
- `Papers.«arxiv-2107.06040».lemma2_gaussian_quantile_asymptotics`

## Source correspondence

- `TSA-MAIN-With-Details-With_supp.tex` (`arXiv:2107.06040v4`), Supplementary Materials, Lemma 2
  (lines 888–928):
  - Part (i): `lemma2_i_left`, `lemma2_i_right`, `lemma2_i`.
  - Part (ii): `lemma2_ii_upper_exists`, `lemma2_ii_lower_exists`, `lemma2_ii_exists`,
    `lemma2_ii_upper`, `lemma2_ii_lower`, `lemma2_ii`.
  - Part (iii) (citing Cramér 1951): `cramerQuantileApprox`, `cramerQuantileApprox_real_isBigO`,
    `cramerQuantileApprox_nat_isBigO`.
  - Part (iv): `hasStrictDerivAt_gaussianReal_quantile_half`, `lemma2_iv_isLittleO`,
    `lemma2_iv_eventually_le`, `lemma2_iv`.
  - Combined statement: `lemma2_gaussian_quantile_asymptotics`.

## Formalization notes

- In `TSA-MAIN-With-Details-With_supp.tex:928`, the displayed intermediate line in the proof of
  Part (iv) prints `(1 / √(2π)) y`, whereas the lemma statement states the exact slope
  `√(2π) y` arising from `(Φ⁻¹)'(1/2) = 1 / φ(0) = √(2π) < π`. We prove the exact statement.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped Topology NNReal

namespace Papers.arxiv_2107_06040

/-! ### 1. Basic Standard Gaussian CDF and Quantile Identities -/

private lemma continuous_cdf_stdGaussian :
    Continuous (cdf (gaussianReal 0 1)) :=
  (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous

private lemma strictMono_cdf_stdGaussian :
    StrictMono (cdf (gaussianReal 0 1)) :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

private lemma strictMonoOn_cdf_stdGaussian :
    StrictMonoOn (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1) ⁻¹' Ioo 0 1) :=
  strictMono_cdf_stdGaussian.strictMonoOn _

private lemma cdf_stdGaussian_mem_Ioo (x : ℝ) :
    cdf (gaussianReal 0 1) x ∈ Ioo 0 1 :=
  ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x⟩

private lemma quantile_stdGaussian_cdf (x : ℝ) :
    (gaussianReal 0 1).quantile (cdf (gaussianReal 0 1) x) = x :=
  Measure.quantile_cdf (gaussianReal 0 1) strictMonoOn_cdf_stdGaussian (cdf_stdGaussian_mem_Ioo x)

private lemma cdf_stdGaussian_quantile {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile u) = u :=
  Measure.cdf_quantile (gaussianReal 0 1) continuous_cdf_stdGaussian hu0 hu1

private lemma gaussianQ_stdGaussian_quantile {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    gaussianQ ((gaussianReal 0 1).quantile u) = 1 - u := by
  rw [gaussianQ_eq_one_sub_cdf, cdf_stdGaussian_quantile hu0 hu1]

private lemma gaussianPDFReal_std_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]

private lemma sqrt_two_pi_gt_one : 1 < Real.sqrt (2 * Real.pi) := by
  rw [Real.lt_sqrt zero_le_one]
  linarith [Real.pi_gt_three]

private lemma sqrt_two_pi_lt_three : Real.sqrt (2 * Real.pi) < 3 := by
  rw [Real.sqrt_lt' (by norm_num)]
  linarith [Real.pi_lt_four]

private lemma sqrt_two_pi_lt_pi : Real.sqrt (2 * Real.pi) < Real.pi := by
  rw [Real.sqrt_lt' Real.pi_pos]
  nlinarith [Real.pi_gt_three, Real.pi_pos]

/-! ### 2. Lemma 2(i): Two-Sided Mills' Ratio Quantile Bounds -/

/-- **Lemma 2(i), lower quantile bound** (`ArkivCCT.tex:304`): for every $x > 0$,
$\Phi^{-1}(1 - \phi(x) / x) \le x$. -/
theorem lemma2_i_left {x : ℝ} (hx : 0 < x) :
    (gaussianReal 0 1).quantile (1 - gaussianPDFReal 0 1 x / x) ≤ x := by
  set u := 1 - gaussianPDFReal 0 1 x / x
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [Measure.quantile_of_nonpos (gaussianReal 0 1) hu0]
    exact hx.le
  · have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
    have hu1 : u < 1 := sub_lt_self 1 (div_pos hφ_pos hx)
    rw [Measure.quantile_le_iff (gaussianReal 0 1) hu0 hu1]
    have hq : gaussianQ x < gaussianPDFReal 0 1 x / x :=
      (lt_div_iff₀ hx).mpr (by simpa [mul_comm] using mul_gaussianQ_lt_gaussianPDFReal x)
    rw [gaussianQ_eq_one_sub_cdf] at hq
    dsimp only [u]
    linarith

/-- **Lemma 2(i), upper quantile bound** (`ArkivCCT.tex:304`): for every $x > 0$,
$x \le \Phi^{-1}(1 - (\phi(x) / x) \cdot (x^2 / (1 + x^2)))$. -/
theorem lemma2_i_right {x : ℝ} (hx : 0 < x) :
    x ≤ (gaussianReal 0 1).quantile (1 - gaussianPDFReal 0 1 x / x * (x ^ 2 / (1 + x ^ 2))) := by
  have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hmills : x / (x ^ 2 + 1) < millsRatio x := div_add_one_lt_millsRatio x
  rw [millsRatio_def, div_lt_div_iff₀ (by positivity) hφ_pos] at hmills
  have hterm : gaussianPDFReal 0 1 x / x * (x ^ 2 / (1 + x ^ 2)) =
      x * gaussianPDFReal 0 1 x / (x ^ 2 + 1) := by
    have hx_ne : x ≠ 0 := hx.ne'
    have hden : 1 + x ^ 2 ≠ 0 := by positivity
    have hden' : x ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hx_ne, hden, hden']
    ring
  have hlt_q : gaussianPDFReal 0 1 x / x * (x ^ 2 / (1 + x ^ 2)) < gaussianQ x := by
    rw [hterm, div_lt_iff₀ (by positivity)]
    exact hmills
  rw [gaussianQ_eq_one_sub_cdf] at hlt_q
  set u := 1 - gaussianPDFReal 0 1 x / x * (x ^ 2 / (1 + x ^ 2))
  have hcdf_lt_u : cdf (gaussianReal 0 1) x < u := by
    dsimp only [u]
    linarith
  have hu0 : 0 < u := (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x).trans hcdf_lt_u
  have hu1 : u < 1 := by
    dsimp only [u]
    have hpos : 0 < gaussianPDFReal 0 1 x / x * (x ^ 2 / (1 + x ^ 2)) := by positivity
    linarith
  rw [← quantile_stdGaussian_cdf x]
  exact Measure.monotoneOn_quantile (gaussianReal 0 1) (cdf_stdGaussian_mem_Ioo x) ⟨hu0, hu1⟩
    hcdf_lt_u.le

/-- **Lemma 2(i)** (`ArkivCCT.tex:302–305`): two-sided Mills' ratio quantile bounds for every
$x > 0$:
$$\Phi^{-1}\!\left(1 - \frac{\phi(x)}{x}\right) \le x
  \le \Phi^{-1}\!\left(1 - \frac{\phi(x)}{x} \cdot \frac{x^2}{1 + x^2}\right).$$ -/
theorem lemma2_i {x : ℝ} (hx : 0 < x) :
    (gaussianReal 0 1).quantile (1 - gaussianPDFReal 0 1 x / x) ≤ x ∧
      x ≤ (gaussianReal 0 1).quantile (1 - gaussianPDFReal 0 1 x / x * (x ^ 2 / (1 + x ^ 2))) :=
  ⟨lemma2_i_left hx, lemma2_i_right hx⟩

/-! ### 3. Lemma 2(ii): Upper-Tail Logarithmic Quantile Sandwich -/

private lemma log_one_div_sq (y : ℝ) :
    Real.log (1 / y ^ 2) = -2 * Real.log y := by
  rw [one_div, Real.log_inv, Real.log_pow]
  norm_num

private lemma exp_neg_half_log_one_div_sq {y : ℝ} (hy : 0 < y) :
    Real.exp (-Real.log (1 / y ^ 2) / 2) = y := by
  rw [log_one_div_sq y, show -(-2 * Real.log y) / 2 = Real.log y by ring, Real.exp_log hy]

private lemma exp_gt_six_mul_of_five_le {x : ℝ} (hx : 5 ≤ x) :
    6 * x < Real.exp x := by
  have hx0 : 0 ≤ x := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hx0 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  have hx2 : 5 * x ≤ x ^ 2 := by nlinarith
  have hx3 : 25 * x ≤ x ^ 3 := by nlinarith
  linarith

/-- **Lemma 2(ii), explicit-threshold upper bound** (`ArkivCCT.tex:309, 332–334`): for all
$y \in (0, e^{-2})$, $\Phi^{-1}(1 - y) \le \sqrt{\log(1 / y^2)}$. -/
theorem lemma2_ii_upper_exists :
    ∃ y₀ > 0, ∀ y ∈ Ioo (0 : ℝ) y₀,
      (gaussianReal 0 1).quantile (1 - y) ≤ Real.sqrt (Real.log (1 / y ^ 2)) := by
  refine ⟨Real.exp (-2), Real.exp_pos (-2), fun y hy ↦ ?_⟩
  have hy0 : 0 < y := hy.1
  have hlogy : Real.log y < -2 := (Real.log_lt_iff_lt_exp hy0).mpr hy.2
  have hlog_gt1 : 1 < Real.log (1 / y ^ 2) := by
    rw [log_one_div_sq y]
    linarith
  set x₁ := Real.sqrt (Real.log (1 / y ^ 2))
  have hx₁_gt1 : 1 < x₁ := by
    dsimp only [x₁]
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hx₁_pos : 0 < x₁ := zero_lt_one.trans hx₁_gt1
  have hx₁_sq : x₁ ^ 2 = Real.log (1 / y ^ 2) := Real.sq_sqrt (zero_le_one.trans hlog_gt1.le)
  have hφ_eq : gaussianPDFReal 0 1 x₁ / x₁ = y / (Real.sqrt (2 * Real.pi) * x₁) := by
    rw [gaussianPDFReal_std_eq, hx₁_sq, exp_neg_half_log_one_div_sq hy0, inv_mul_eq_div, div_div]
  have hden_gt1 : 1 < Real.sqrt (2 * Real.pi) * x₁ := by
    nlinarith [sqrt_two_pi_gt_one, hx₁_gt1]
  have hratio_pos : 0 < gaussianPDFReal 0 1 x₁ / x₁ :=
    div_pos (gaussianPDFReal_pos 0 1 x₁ one_ne_zero) hx₁_pos
  have hratio_le_y : gaussianPDFReal 0 1 x₁ / x₁ ≤ y := by
    rw [hφ_eq]
    exact div_le_self hy0.le hden_gt1.le
  have hy_lt1 : y < 1 := hy.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1y_mem : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1r_mem : 1 - gaussianPDFReal 0 1 x₁ / x₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  calc
    (gaussianReal 0 1).quantile (1 - y)
        ≤ (gaussianReal 0 1).quantile (1 - gaussianPDFReal 0 1 x₁ / x₁) :=
          Measure.monotoneOn_quantile (gaussianReal 0 1) h1y_mem h1r_mem (by linarith)
    _ ≤ x₁ := lemma2_i_left hx₁_pos

/-- **Lemma 2(ii), explicit-threshold lower bound** (`ArkivCCT.tex:309, 329–331`): there exists
$y_0 > 0$ such that for all $y \in (0, y_0)$,
$\sqrt{\log(1 / y^2) + 1} - 1 \le \Phi^{-1}(1 - y)$. -/
theorem lemma2_ii_lower_exists :
    ∃ y₀ > 0, ∀ y ∈ Ioo (0 : ℝ) y₀,
      Real.sqrt (Real.log (1 / y ^ 2) + 1) - 1 ≤ (gaussianReal 0 1).quantile (1 - y) := by
  refine ⟨Real.exp (-18), Real.exp_pos (-18), fun y hy ↦ ?_⟩
  have hy0 : 0 < y := hy.1
  have hlogy : Real.log y < -18 := (Real.log_lt_iff_lt_exp hy0).mpr hy.2
  have hL : 36 < Real.log (1 / y ^ 2) := by
    rw [log_one_div_sq y]
    linarith
  set x₂ := Real.sqrt (Real.log (1 / y ^ 2) + 1) - 1
  have hx₂_ge5 : 5 ≤ x₂ := by
    have hsqrt6 : (6 : ℝ) ≤ Real.sqrt (Real.log (1 / y ^ 2) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    dsimp only [x₂]
    linarith
  have hx₂_pos : 0 < x₂ := by linarith
  have hx₂_sq : x₂ ^ 2 + 2 * x₂ = Real.log (1 / y ^ 2) := by
    have hsq : (x₂ + 1) ^ 2 = Real.log (1 / y ^ 2) + 1 := by
      dsimp only [x₂]
      rw [sub_add_cancel, Real.sq_sqrt (by linarith)]
    linarith
  have hexp_x₂ : Real.exp (-x₂ ^ 2 / 2) = y * Real.exp x₂ := by
    have harg : -x₂ ^ 2 / 2 = Real.log y + x₂ := by
      rw [log_one_div_sq y] at hx₂_sq
      linarith
    rw [harg, Real.exp_add, Real.exp_log hy0]
  set r := gaussianPDFReal 0 1 x₂ / x₂ * (x₂ ^ 2 / (1 + x₂ ^ 2))
  have hr_eq : r = y * (x₂ * Real.exp x₂ / (Real.sqrt (2 * Real.pi) * (1 + x₂ ^ 2))) := by
    dsimp only [r]
    rw [gaussianPDFReal_std_eq, hexp_x₂]
    have hx₂_ne : x₂ ≠ 0 := hx₂_pos.ne'
    have hden1 : 1 + x₂ ^ 2 ≠ 0 := by positivity
    have hden2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hx₂_ne, hden1, hden2]
  have hden_bound : Real.sqrt (2 * Real.pi) * (1 + x₂ ^ 2) ≤ 6 * x₂ ^ 2 := by
    have h1x : 1 + x₂ ^ 2 ≤ 2 * x₂ ^ 2 := by nlinarith
    nlinarith [sqrt_two_pi_lt_three]
  have hnum_gt : 6 * x₂ ^ 2 ≤ x₂ * Real.exp x₂ := by
    nlinarith [exp_gt_six_mul_of_five_le hx₂_ge5]
  have hfrac_ge1 : 1 ≤ x₂ * Real.exp x₂ / (Real.sqrt (2 * Real.pi) * (1 + x₂ ^ 2)) := by
    rw [one_le_div (by positivity)]
    exact hden_bound.trans hnum_gt
  have hy_le_r : y ≤ r := by
    rw [hr_eq]
    nlinarith
  have hy_lt1 : y < 1 := hy.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1y_mem : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1r_mem : 1 - r ∈ Ioo (0 : ℝ) 1 := by
    have hmills : x₂ / (x₂ ^ 2 + 1) < millsRatio x₂ := div_add_one_lt_millsRatio x₂
    have hφ_pos : 0 < gaussianPDFReal 0 1 x₂ := gaussianPDFReal_pos 0 1 x₂ one_ne_zero
    rw [millsRatio_def, div_lt_div_iff₀ (by positivity) hφ_pos] at hmills
    have hr_lt_q : r < gaussianQ x₂ := by
      dsimp only [r]
      have hx₂_ne : x₂ ≠ 0 := hx₂_pos.ne'
      have hden1 : 1 + x₂ ^ 2 ≠ 0 := by positivity
      have hden2 : x₂ ^ 2 + 1 ≠ 0 := by positivity
      have hrew : gaussianPDFReal 0 1 x₂ / x₂ * (x₂ ^ 2 / (1 + x₂ ^ 2)) =
          x₂ * gaussianPDFReal 0 1 x₂ / (x₂ ^ 2 + 1) := by
        field_simp [hx₂_ne, hden1, hden2]
        ring
      rw [hrew, div_lt_iff₀ (by positivity)]
      exact hmills
    rw [gaussianQ_eq_one_sub_cdf] at hr_lt_q
    refine ⟨?_, ?_⟩
    · linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x₂]
    · have hr_pos : 0 < r := hy0.trans_le hy_le_r
      linarith
  calc
    x₂ ≤ (gaussianReal 0 1).quantile (1 - r) := lemma2_i_right hx₂_pos
    _ ≤ (gaussianReal 0 1).quantile (1 - y) :=
          Measure.monotoneOn_quantile (gaussianReal 0 1) h1r_mem h1y_mem (by linarith)

/-- **Lemma 2(ii), explicit-threshold two-sided sandwich** (`ArkivCCT.tex:307–310`): there exists
$y_0 > 0$ such that for all $y \in (0, y_0)$,
$\sqrt{\log(1 / y^2) + 1} - 1 \le \Phi^{-1}(1 - y) \le \sqrt{\log(1 / y^2)}$. -/
theorem lemma2_ii_exists :
    ∃ y₀ > 0, ∀ y ∈ Ioo (0 : ℝ) y₀,
      Real.sqrt (Real.log (1 / y ^ 2) + 1) - 1 ≤ (gaussianReal 0 1).quantile (1 - y) ∧
        (gaussianReal 0 1).quantile (1 - y) ≤ Real.sqrt (Real.log (1 / y ^ 2)) := by
  obtain ⟨y₁, hy₁, h1⟩ := lemma2_ii_upper_exists
  obtain ⟨y₂, hy₂, h2⟩ := lemma2_ii_lower_exists
  refine ⟨min y₁ y₂, lt_min hy₁ hy₂, fun y hy ↦ ?_⟩
  exact ⟨h2 y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩,
    h1 y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩⟩

/-- **Lemma 2(ii), upper bound** (`ArkivCCT.tex:309`): as $y \to 0^+$,
$\Phi^{-1}(1 - y) \le \sqrt{\log(1 / y^2)}$. -/
theorem lemma2_ii_upper :
    ∀ᶠ y in 𝓝[>] (0 : ℝ),
      (gaussianReal 0 1).quantile (1 - y) ≤ Real.sqrt (Real.log (1 / y ^ 2)) := by
  obtain ⟨y₀, hy₀, h⟩ := lemma2_ii_upper_exists
  filter_upwards [Ioo_mem_nhdsGT hy₀] with y hy
  exact h y hy

/-- **Lemma 2(ii), lower bound** (`ArkivCCT.tex:309`): as $y \to 0^+$,
$\sqrt{\log(1 / y^2) + 1} - 1 \le \Phi^{-1}(1 - y)$. -/
theorem lemma2_ii_lower :
    ∀ᶠ y in 𝓝[>] (0 : ℝ),
      Real.sqrt (Real.log (1 / y ^ 2) + 1) - 1 ≤ (gaussianReal 0 1).quantile (1 - y) := by
  obtain ⟨y₀, hy₀, h⟩ := lemma2_ii_lower_exists
  filter_upwards [Ioo_mem_nhdsGT hy₀] with y hy
  exact h y hy

/-- **Lemma 2(ii)** (`ArkivCCT.tex:307–310`): as $y \to 0^+$,
$$\sqrt{\log(1 / y^2) + 1} - 1 \le \Phi^{-1}(1 - y) \le \sqrt{\log(1 / y^2)}.$$ -/
theorem lemma2_ii :
    ∀ᶠ y in 𝓝[>] (0 : ℝ),
      Real.sqrt (Real.log (1 / y ^ 2) + 1) - 1 ≤ (gaussianReal 0 1).quantile (1 - y) ∧
        (gaussianReal 0 1).quantile (1 - y) ≤ Real.sqrt (Real.log (1 / y ^ 2)) :=
  lemma2_ii_lower.and lemma2_ii_upper

/-! ### 4. Lemma 2(iii): Cramér's Extreme-Value Quantile Asymptotic -/

/-- Cramér's three-term extreme-value quantile approximation (`ArkivCCT.tex:315`):
$$\sqrt{2\log m} - \frac{\log(\log m) + \log(4\pi)}{\sqrt{8\log m}}
  - \frac{\log a}{\sqrt{2\log m}}.$$ -/
@[expose] def cramerQuantileApprox (a m : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log m) -
    (Real.log (Real.log m) + Real.log (4 * Real.pi)) / Real.sqrt (8 * Real.log m) -
    Real.log a / Real.sqrt (2 * Real.log m)

/-- Definitional unfolding of `cramerQuantileApprox`. -/
theorem cramerQuantileApprox_def (a m : ℝ) :
    cramerQuantileApprox a m =
      Real.sqrt (2 * Real.log m) -
        (Real.log (Real.log m) + Real.log (4 * Real.pi)) / Real.sqrt (8 * Real.log m) -
        Real.log a / Real.sqrt (2 * Real.log m) := rfl

/-- Pointwise evaluation of `cramerQuantileApprox`. -/
@[simp, grind =]
theorem cramerQuantileApprox_apply (a m : ℝ) :
    cramerQuantileApprox a m =
      Real.sqrt (2 * Real.log m) -
        (Real.log (Real.log m) + Real.log (4 * Real.pi)) / Real.sqrt (8 * Real.log m) -
        Real.log a / Real.sqrt (2 * Real.log m) := rfl

private lemma abs_log_le_two_abs_sub_one {z : ℝ} (hz_lo : 1 / 2 ≤ z) :
    |Real.log z| ≤ 2 * |z - 1| := by
  have hz_pos : 0 < z := by linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hinv : Real.log z⁻¹ ≤ z⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hz_pos)
    rw [Real.log_inv] at hinv
    have h1 : z⁻¹ - 1 = (1 - z) / z := by
      have hz_ne : z ≠ 0 := hz_pos.ne'
      field_simp [hz_ne]
    rw [h1] at hinv
    rcases le_or_gt 1 z with h1z | hz1
    · have hlog_nonneg : 0 ≤ Real.log z := Real.log_nonneg h1z
      linarith [abs_nonneg (z - 1)]
    · have habs : |z - 1| = 1 - z := by rw [abs_of_neg (by linarith)]; ring
      have hdiv : (1 - z) / z ≤ 2 * (1 - z) := by
        rw [div_le_iff₀ hz_pos]
        nlinarith
      linarith
  · have hlog : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz_pos
    have h1 : z - 1 ≤ |z - 1| := le_abs_self _
    have h2 : 0 ≤ |z - 1| := abs_nonneg _
    linarith

private lemma abs_log_le_four_fourth_root {u : ℝ} (hu : 1 ≤ u) :
    |Real.log u| ≤ 4 * Real.sqrt (Real.sqrt u) := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  set v := Real.sqrt (Real.sqrt u)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu_pos)
  have hv4 : v ^ 4 = u := by
    calc
      v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ = (Real.sqrt u) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg u)]
      _ = u := Real.sq_sqrt hu_pos.le
  rw [abs_of_nonneg (Real.log_nonneg hu), ← hv4, Real.log_pow]
  norm_num
  linarith [Real.log_le_sub_one_of_pos hv_pos]

private lemma cramerQuantileApprox_sq {a t : ℝ} (ht : 1 < t) :
    (cramerQuantileApprox a t) ^ 2 =
      2 * Real.log t - (Real.log (Real.log t) + Real.log (4 * Real.pi) + 2 * Real.log a) +
        (Real.log (Real.log t) + Real.log (4 * Real.pi) + 2 * Real.log a) ^ 2 /
          (8 * Real.log t) := by
  have hlogt : 0 < Real.log t := Real.log_pos ht
  set S := Real.sqrt (2 * Real.log t)
  set B := Real.log (Real.log t) + Real.log (4 * Real.pi) + 2 * Real.log a
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hS_sq : S ^ 2 = 2 * Real.log t := Real.sq_sqrt (by positivity)
  have h8 : Real.sqrt (8 * Real.log t) = 2 * S := by
    have h4 : (8 : ℝ) * Real.log t = 2 ^ 2 * (2 * Real.log t) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hC : cramerQuantileApprox a t = S - B / (2 * S) := by
    rw [cramerQuantileApprox_def, h8]
    dsimp only [S, B]
    field_simp [hS_ne]
    ring
  rw [hC]
  calc
    (S - B / (2 * S)) ^ 2 = S ^ 2 - B * (S / S) + B ^ 2 / (4 * S ^ 2) := by ring
    _ = 2 * Real.log t - B + B ^ 2 / (8 * Real.log t) := by
          rw [div_self hS_ne, mul_one, hS_sq]
          ring

private lemma cramer_sandwich_ratio_log_bound {L W x : ℝ}
    (hL16 : 16 ≤ L) (hW_bound : |W| ≤ Real.sqrt L)
    (hx_lo : Real.sqrt (2 * L + W + 1) - 1 ≤ x)
    (hx_hi : x ≤ Real.sqrt (2 * L + W)) :
    Real.sqrt L ≤ x ∧ |Real.log (x ^ 2 / (2 * L))| ≤ 6 / Real.sqrt L := by
  have hL_pos : 0 < L := by linarith
  have hsqrtL_ge4 : 4 ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hL_pos.le]
    linarith
  have hsqrtL_pos : 0 < Real.sqrt L := by linarith
  have hsqrtL_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
  have hsqrtL_le_halfL : Real.sqrt L ≤ L / 2 := by nlinarith
  have hW_lo : -(L / 2) ≤ W := by linarith [neg_le_of_abs_le hW_bound]
  have hW_hi : W ≤ L / 2 := by linarith [le_of_abs_le hW_bound]
  have hx_ge : Real.sqrt L ≤ x := by
    have h1 : Real.sqrt L + 1 ≤ Real.sqrt (2 * L + W + 1) := by
      rw [Real.le_sqrt (by positivity) (by linarith)]
      nlinarith
    linarith
  have hx_pos : 0 < x := hsqrtL_pos.trans_le hx_ge
  have hx_sq_lo : L ≤ x ^ 2 := by
    calc
      L = Real.sqrt L ^ 2 := hsqrtL_sq.symm
      _ ≤ x ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hsqrtL_pos.le, abs_of_pos hx_pos]
          exact hx_ge)
  have hx_sq_hi : x ^ 2 ≤ 2 * L + W := by
    calc
      x ^ 2 ≤ (Real.sqrt (2 * L + W)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hx_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hx_hi)
      _ = 2 * L + W := Real.sq_sqrt (by linarith)
  have hratio_lo : 1 / 2 ≤ x ^ 2 / (2 * L) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hratio_le54 : x ^ 2 / (2 * L) ≤ 5 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsub_hi : x ^ 2 / (2 * L) - 1 ≤ 3 / Real.sqrt L := by
    rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hsqrtL_pos]
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hW_le : W ≤ Real.sqrt L := le_of_abs_le hW_bound
    nlinarith
  have hsub_lo : -(3 / Real.sqrt L) ≤ x ^ 2 / (2 * L) - 1 := by
    set s := Real.sqrt (2 * L + W + 1)
    have hs_ge1 : 1 ≤ s := by
      dsimp only [s]
      rw [Real.le_sqrt zero_le_one (by linarith)]
      linarith
    have hs_sq : s ^ 2 = 2 * L + W + 1 := Real.sq_sqrt (by linarith)
    have hs_le : s ≤ 2 * Real.sqrt L := by
      dsimp only [s]
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hx2_ge : (s - 1) ^ 2 ≤ x ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (by linarith), abs_of_pos hx_pos]
        exact hx_lo)
    have hW_lo' : -Real.sqrt L ≤ W := neg_le_of_abs_le hW_bound
    have hnum : -6 * Real.sqrt L ≤ (s - 1) ^ 2 - 2 * L := by
      nlinarith
    rw [div_sub_one (by positivity), le_div_iff₀ (by positivity)]
    have hmul_id : -(3 / Real.sqrt L) * (2 * L) = -6 * Real.sqrt L := by
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      have hs_ne : Real.sqrt L ≠ 0 := hsqrtL_pos.ne'
      calc
        -(3 / Real.sqrt L) * (2 * L)
            = -(3 / Real.sqrt L) * (2 * (Real.sqrt L * Real.sqrt L)) := by rw [hsq]
        _ = -6 * Real.sqrt L := by field_simp [hs_ne]; ring
    linarith
  have hsub_abs : |x ^ 2 / (2 * L) - 1| ≤ 3 / Real.sqrt L := abs_le.mpr ⟨hsub_lo, hsub_hi⟩
  refine ⟨hx_ge, ?_⟩
  calc
    |Real.log (x ^ 2 / (2 * L))| ≤ 2 * |x ^ 2 / (2 * L) - 1| :=
      abs_log_le_two_abs_sub_one hratio_lo
    _ ≤ 2 * (3 / Real.sqrt L) := mul_le_mul_of_nonneg_left hsub_abs zero_le_two
    _ = 6 / Real.sqrt L := by ring

private lemma cramer_mills_log_bound {L x : ℝ} (hL16 : 16 ≤ L) (hx_ge : Real.sqrt L ≤ x) :
    |Real.log (x * millsRatio x)| ≤ 2 / Real.sqrt L := by
  have hL_pos : 0 < L := by linarith
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hx_pos : 0 < x := hsqrtL_pos.trans_le hx_ge
  have hx_sq : L ≤ x ^ 2 := by
    calc
      L = Real.sqrt L ^ 2 := (Real.sq_sqrt hL_pos.le).symm
      _ ≤ x ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hsqrtL_pos.le, abs_of_pos hx_pos]
          exact hx_ge)
  have hmills_lt1 : x * millsRatio x < 1 := mul_millsRatio_lt_one x
  have hmills_gt : x ^ 2 / (x ^ 2 + 1) < x * millsRatio x := by
    have h := mul_lt_mul_of_pos_left (div_add_one_lt_millsRatio x) hx_pos
    rwa [← mul_div_assoc, ← sq] at h
  have hhalf : 1 / 2 ≤ x * millsRatio x := by
    have hfrac : 1 / 2 ≤ x ^ 2 / (x ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith
  have hsub : |x * millsRatio x - 1| ≤ 1 / (x ^ 2 + 1) := by
    rw [abs_of_neg (by linarith)]
    have hid : 1 - x ^ 2 / (x ^ 2 + 1) = 1 / (x ^ 2 + 1) := by
      have hx1 : x ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hx1]
      ring
    linarith
  have hden : 1 / (x ^ 2 + 1) ≤ 1 / Real.sqrt L := by
    apply one_div_le_one_div_of_le hsqrtL_pos
    nlinarith
  calc
    |Real.log (x * millsRatio x)| ≤ 2 * |x * millsRatio x - 1| :=
      abs_log_le_two_abs_sub_one hhalf
    _ ≤ 2 * (1 / (x ^ 2 + 1)) := mul_le_mul_of_nonneg_left hsub zero_le_two
    _ ≤ 2 * (1 / Real.sqrt L) := mul_le_mul_of_nonneg_left hden zero_le_two
    _ = 2 / Real.sqrt L := by ring

private lemma cramer_sq_identity {a t x : ℝ} (ha : 0 < a) (ht : 1 < t) (hx : 0 < x)
    (hq : gaussianQ x = a / t) :
    x ^ 2 =
      (2 * Real.log t - (Real.log (Real.log t) + Real.log (4 * Real.pi) + 2 * Real.log a)) +
        (2 * Real.log (x * millsRatio x) - Real.log (x ^ 2 / (2 * Real.log t))) := by
  have hL_pos : 0 < Real.log t := Real.log_pos ht
  have hmills_pos : 0 < x * millsRatio x := mul_pos hx (millsRatio_pos x)
  have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hq_prod : a / t = (x * millsRatio x) * (gaussianPDFReal 0 1 x / x) := by
    rw [← hq, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp [hx_ne]
  have hlog_q :
      Real.log (a / t) =
        Real.log (x * millsRatio x) - Real.log (2 * Real.pi) / 2 - x ^ 2 / 2 - Real.log x := by
    rw [hq_prod, Real.log_mul hmills_pos.ne' (div_pos hφ_pos hx).ne',
      Real.log_div hφ_pos.ne' hx.ne', gaussianPDFReal_std_eq,
      Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    ring
  have hlogy : Real.log (a / t) = Real.log a - Real.log t :=
    Real.log_div ha.ne' (zero_lt_one.trans ht).ne'
  have hlog_x2 :
      Real.log (x ^ 2 / (2 * Real.log t)) =
        2 * Real.log x - Real.log 2 - Real.log (Real.log t) := by
    rw [Real.log_div (pow_ne_zero 2 hx.ne') (by positivity),
      Real.log_pow, Real.log_mul two_ne_zero hL_pos.ne']
    norm_num
    ring
  have hlog_4pi : Real.log (4 * Real.pi) = Real.log 2 + Real.log (2 * Real.pi) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    congr 1
    ring
  linarith

/-- **Lemma 2(iii), continuous-argument form** (`ArkivCCT.tex:312–316`, Cramér 1951): for any
fixed $a > 0$, as $t \to \infty$,
$$\Phi^{-1}\!\left(1 - \frac{a}{t}\right) = \mathrm{cramerQuantileApprox}(a, t)
  + O\!\left(\frac{1}{\log t}\right).$$ -/
theorem cramerQuantileApprox_real_isBigO {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ (gaussianReal 0 1).quantile (1 - a / t) - cramerQuantileApprox a t)
      =O[atTop] (fun t : ℝ ↦ 1 / Real.log t) := by
  obtain ⟨y₀, hy₀, hsand⟩ := lemma2_ii_exists
  set K := |Real.log (4 * Real.pi) + 2 * Real.log a|
  set M := max (max 16 (4 * (|Real.log a| + 1) ^ 2)) (4 * (K + 4) ^ 2)
  have hM_ge16 : (16 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hdiv_tendsto : Tendsto (fun t : ℝ ↦ a / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hev_t : ∀ᶠ t : ℝ in atTop,
      1 < t ∧ M ≤ Real.log t ∧ a / t ∈ Ioo (0 : ℝ) y₀ ∧ a / t < 1 / 2 := by
    refine (eventually_gt_atTop 1).and
      ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop M)).and ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hdiv_tendsto.eventually (Iio_mem_nhds hy₀),
      hdiv_tendsto.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      t ht hy_lt hy_half
    exact ⟨⟨div_pos ha ht, hy_lt⟩, hy_half⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (14 + (K + 4) ^ 2), ?_⟩
  filter_upwards [hev_t] with t ⟨ht1, hlogt_geM, hy_mem, hy_half⟩
  set L := Real.log t
  have hL16 : 16 ≤ L := hM_ge16.trans hlogt_geM
  have hL_pos : 0 < L := by linarith
  have hsqrtL_ge4 : 4 ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hL_pos.le]
    linarith
  have hsqrtL_pos : 0 < Real.sqrt L := by linarith
  have h4th_ge1 : 1 ≤ Real.sqrt (Real.sqrt L) := by
    rw [Real.le_sqrt zero_le_one hsqrtL_pos.le]
    linarith
  have h4th_le_sqrt : Real.sqrt (Real.sqrt L) ≤ Real.sqrt L := by
    rw [Real.sqrt_le_left hsqrtL_pos.le]
    nlinarith
  have hW_bound : |-2 * Real.log a| ≤ Real.sqrt L := by
    have h1 : 4 * (|Real.log a| + 1) ^ 2 ≤ L :=
      ((le_max_right 16 _).trans (le_max_left _ _)).trans hlogt_geM
    rw [abs_mul, abs_neg, abs_of_pos zero_lt_two, Real.le_sqrt (by positivity) hL_pos.le]
    nlinarith [abs_nonneg (Real.log a)]
  have hsqrtL_ge2K : 2 * (K + 4) ≤ Real.sqrt L := by
    have h1 : 4 * (K + 4) ^ 2 ≤ L := (le_max_right _ _).trans hlogt_geM
    rw [Real.le_sqrt (by positivity) hL_pos.le]
    linarith
  set B := Real.log L + Real.log (4 * Real.pi) + 2 * Real.log a
  have hB_abs : |B| ≤ (K + 4) * Real.sqrt (Real.sqrt L) := by
    have hlogL : |Real.log L| ≤ 4 * Real.sqrt (Real.sqrt L) :=
      abs_log_le_four_fourth_root (by linarith)
    have htri : |B| ≤ |Real.log L| + K := by
      have heq : B = Real.log L + (Real.log (4 * Real.pi) + 2 * Real.log a) := by
        dsimp only [B]
        ring
      rw [heq]
      exact abs_add_le _ _
    have hK0 : 0 ≤ K := abs_nonneg _
    nlinarith
  have hB_sq : B ^ 2 ≤ (K + 4) ^ 2 * Real.sqrt L := by
    have h1 : B ^ 2 ≤ ((K + 4) * Real.sqrt (Real.sqrt L)) ^ 2 := by
      rw [← sq_abs B]
      have hpos_rhs : 0 ≤ (K + 4) * Real.sqrt (Real.sqrt L) := by positivity
      exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hpos_rhs]; exact hB_abs)
    have h2 : (Real.sqrt (Real.sqrt L)) ^ 2 = Real.sqrt L := Real.sq_sqrt hsqrtL_pos.le
    calc
      B ^ 2 ≤ ((K + 4) * Real.sqrt (Real.sqrt L)) ^ 2 := h1
      _ = (K + 4) ^ 2 * (Real.sqrt (Real.sqrt L)) ^ 2 := by ring
      _ = (K + 4) ^ 2 * Real.sqrt L := by rw [h2]
  have hB_halfL : |B| ≤ L / 2 := by
    have h1 : |B| ≤ (K + 4) * Real.sqrt L :=
      hB_abs.trans (mul_le_mul_of_nonneg_left h4th_le_sqrt (by positivity))
    have h2 : 2 * (K + 4) * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L :=
      mul_le_mul_of_nonneg_right hsqrtL_ge2K hsqrtL_pos.le
    rw [Real.mul_self_sqrt hL_pos.le] at h2
    linarith
  set y := a / t
  set x := (gaussianReal 0 1).quantile (1 - y)
  have hlog1y2 : Real.log (1 / y ^ 2) = 2 * L + -2 * Real.log a := by
    have hdiv : 1 / y ^ 2 = t ^ 2 / a ^ 2 := by
      dsimp only [y]
      have ha_ne : a ≠ 0 := ha.ne'
      have ht_pos : 0 < t := zero_lt_one.trans ht1
      field_simp [ha_ne, ht_pos.ne']
    rw [hdiv, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
    dsimp only [L]
    ring
  have hsand_y := hsand y hy_mem
  have hx_lo : Real.sqrt (2 * L + -2 * Real.log a + 1) - 1 ≤ x := by
    rw [← hlog1y2]
    exact hsand_y.1
  have hx_hi : x ≤ Real.sqrt (2 * L + -2 * Real.log a) := by
    rw [← hlog1y2]
    exact hsand_y.2
  obtain ⟨hx_ge, hlog_ratio⟩ := cramer_sandwich_ratio_log_bound hL16 hW_bound hx_lo hx_hi
  have hx_pos : 0 < x := hsqrtL_pos.trans_le hx_ge
  have hlog_mills : |Real.log (x * millsRatio x)| ≤ 2 / Real.sqrt L :=
    cramer_mills_log_bound hL16 hx_ge
  have hq_eq : gaussianQ x = a / t := by
    have hy0 : 0 < y := hy_mem.1
    dsimp only [x]
    rw [gaussianQ_stdGaussian_quantile (by linarith) (by linarith)]
    dsimp only [y]
    ring
  have hx_sq_id :
      x ^ 2 = (2 * L - B) + (2 * Real.log (x * millsRatio x) - Real.log (x ^ 2 / (2 * L))) :=
    cramer_sq_identity ha ht1 hx_pos hq_eq
  set C := cramerQuantileApprox a t
  have hC_sq : C ^ 2 = (2 * L - B) + B ^ 2 / (8 * L) := cramerQuantileApprox_sq ht1
  have hC_ge_half : Real.sqrt L / 2 ≤ C := by
    set S := Real.sqrt (2 * L)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hS_sq : S ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
    have h8 : Real.sqrt (8 * L) = 2 * S := by
      have h4 : (8 : ℝ) * L = 2 ^ 2 * (2 * L) := by ring
      rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have hC_eq : C = S - B / (2 * S) := by
      dsimp only [C]
      rw [cramerQuantileApprox_def]
      change Real.sqrt (2 * L) - (Real.log L + Real.log (4 * Real.pi)) / Real.sqrt (8 * L) -
        Real.log a / Real.sqrt (2 * L) = S - B / (2 * S)
      rw [h8]
      dsimp only [S, B]
      field_simp [hS_ne]
      ring
    have hB_div : B / (2 * S) ≤ S / 4 := by
      have h1 : B ≤ L / 2 := (le_abs_self B).trans hB_halfL
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hS_sq]
    have hS_ge : Real.sqrt L ≤ S := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hxC_pos : 0 < x + C := by linarith
  have hB_term : |B ^ 2 / (8 * L)| ≤ (K + 4) ^ 2 / Real.sqrt L := by
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hsqrtL_pos]
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    calc
      B ^ 2 * Real.sqrt L ≤ ((K + 4) ^ 2 * Real.sqrt L) * Real.sqrt L :=
        mul_le_mul_of_nonneg_right hB_sq hsqrtL_pos.le
      _ = (K + 4) ^ 2 * (Real.sqrt L * Real.sqrt L) := by ring
      _ = (K + 4) ^ 2 * L := by rw [hsq]
      _ ≤ (K + 4) ^ 2 * (8 * L) := by nlinarith [sq_nonneg (K + 4)]
  have hsq_diff : |x ^ 2 - C ^ 2| ≤ (14 + (K + 4) ^ 2) / Real.sqrt L := by
    have hdiff_eq :
        x ^ 2 - C ^ 2 =
          2 * Real.log (x * millsRatio x) - Real.log (x ^ 2 / (2 * L)) - B ^ 2 / (8 * L) := by
      linarith
    calc
      |x ^ 2 - C ^ 2|
          = |(2 * Real.log (x * millsRatio x) - Real.log (x ^ 2 / (2 * L))) - B ^ 2 / (8 * L)| := by
              rw [hdiff_eq]
      _ ≤ |2 * Real.log (x * millsRatio x) - Real.log (x ^ 2 / (2 * L))| + |B ^ 2 / (8 * L)| :=
            abs_sub _ _
      _ ≤ (|2 * Real.log (x * millsRatio x)| + |Real.log (x ^ 2 / (2 * L))|) +
            |B ^ 2 / (8 * L)| := by
            gcongr
            exact abs_sub _ _
      _ = (2 * |Real.log (x * millsRatio x)| + |Real.log (x ^ 2 / (2 * L))|) +
            |B ^ 2 / (8 * L)| := by
            rw [abs_mul, abs_of_pos zero_lt_two]
      _ ≤ (2 * (2 / Real.sqrt L) + 6 / Real.sqrt L) + (K + 4) ^ 2 / Real.sqrt L := by
            gcongr
      _ ≤ (14 + (K + 4) ^ 2) / Real.sqrt L := by
            rw [← mul_div_assoc, ← add_div, ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) hsqrtL_pos.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL_pos)]
  have hprod : |x - C| * (x + C) = |x ^ 2 - C ^ 2| := by
    rw [show x ^ 2 - C ^ 2 = (x - C) * (x + C) by ring, abs_mul, abs_of_pos hxC_pos]
  have hdiv_bound : |x - C| ≤ |x ^ 2 - C ^ 2| / (Real.sqrt L / 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      |x - C| * (Real.sqrt L / 2) ≤ |x - C| * (x + C) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |x ^ 2 - C ^ 2| := hprod
  calc
    |x - C| ≤ |x ^ 2 - C ^ 2| / (Real.sqrt L / 2) := hdiv_bound
    _ ≤ ((14 + (K + 4) ^ 2) / Real.sqrt L) / (Real.sqrt L / 2) :=
          div_le_div_of_nonneg_right hsq_diff (by positivity)
    _ = 2 * (14 + (K + 4) ^ 2) * (1 / L) := by
          have hs_ne : Real.sqrt L ≠ 0 := hsqrtL_pos.ne'
          have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
          calc
            ((14 + (K + 4) ^ 2) / Real.sqrt L) / (Real.sqrt L / 2)
                = 2 * (14 + (K + 4) ^ 2) / (Real.sqrt L * Real.sqrt L) := by
                    field_simp [hs_ne]
            _ = 2 * (14 + (K + 4) ^ 2) * (1 / L) := by rw [hsq, mul_one_div]

/-- **Lemma 2(iii), natural-number sequence form** (`ArkivCCT.tex:312–316`, Cramér 1951):
for any fixed $a > 0$, as $m \to \infty$ over $m \in \mathbb{N}$,
$$\Phi^{-1}\!\left(1 - \frac{a}{m}\right) = \mathrm{cramerQuantileApprox}(a, m)
  + O\!\left(\frac{1}{\log m}\right).$$ -/
theorem cramerQuantileApprox_nat_isBigO {a : ℝ} (ha : 0 < a) :
    (fun m : ℕ ↦ (gaussianReal 0 1).quantile (1 - a / (m : ℝ)) - cramerQuantileApprox a m)
      =O[atTop] (fun m : ℕ ↦ 1 / Real.log (m : ℝ)) :=
  (cramerQuantileApprox_real_isBigO ha).comp_tendsto tendsto_natCast_atTop_atTop

/-! ### 5. Lemma 2(iv): Local Expansion of the Quantile Function Around the Median -/

private lemma hasStrictDerivAt_cdf_stdGaussian (x : ℝ) :
    HasStrictDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x := by
  have hq : cdf (gaussianReal 0 1) = fun u : ℝ ↦ 1 - gaussianQ u := by
    ext u
    linarith [gaussianQ_eq_one_sub_cdf u]
  rw [hq]
  exact ((hasStrictDerivAt_const x (1 : ℝ)).sub (hasStrictDerivAt_gaussianQ x)).congr_deriv
    (by ring)

private lemma gaussianReal_quantile_half :
    (gaussianReal 0 1).quantile (1 / 2) = 0 := by
  have hhalf : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  rw [← hhalf]
  exact quantile_stdGaussian_cdf 0

/-- **Strict differentiability of $\Phi^{-1}$ at the median $1 / 2$**:
$(\Phi^{-1})'(1 / 2) = 1 / \phi(0) = \sqrt{2\pi}$. -/
theorem hasStrictDerivAt_gaussianReal_quantile_half :
    HasStrictDerivAt (gaussianReal 0 1).quantile (Real.sqrt (2 * Real.pi)) (1 / 2) := by
  have hcont : ContinuousAt (gaussianReal 0 1).quantile (1 / 2) :=
    (Measure.continuousOn_quantile (gaussianReal 0 1) strictMonoOn_cdf_stdGaussian).continuousAt
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hderiv0 : HasStrictDerivAt (cdf (gaussianReal 0 1)) (Real.sqrt (2 * Real.pi))⁻¹
      ((gaussianReal 0 1).quantile (1 / 2)) := by
    rw [gaussianReal_quantile_half, ← gaussianPDFReal_zero_one_zero]
    exact hasStrictDerivAt_cdf_stdGaussian 0
  have hne : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have hleft_inv : ∀ᶠ u in 𝓝 (1 / 2 : ℝ),
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile u) = u := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with u hu
    exact cdf_stdGaussian_quantile hu.1 hu.2
  simpa only [inv_inv] using
    HasStrictDerivAt.of_local_left_inverse hcont hderiv0 hne hleft_inv

/-- **Lemma 2(iv), first-order Taylor expansion at the median** (`ArkivCCT.tex:320`):
as $y \to 0^+$, $\Phi^{-1}(1 / 2 + y) - \sqrt{2\pi}\,y = o(y)$. -/
theorem lemma2_iv_isLittleO :
    (fun y : ℝ ↦ (gaussianReal 0 1).quantile (1 / 2 + y) - Real.sqrt (2 * Real.pi) * y)
      =o[𝓝[>] (0 : ℝ)] (fun y : ℝ ↦ y) := by
  have hd : HasDerivAt (gaussianReal 0 1).quantile (Real.sqrt (2 * Real.pi)) (1 / 2) :=
    hasStrictDerivAt_gaussianReal_quantile_half.hasDerivAt
  have ht : Tendsto (fun y : ℝ ↦ (1 / 2 : ℝ) + y) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun y : ℝ ↦ (1 / 2 : ℝ) + y) (𝓝 (0 : ℝ)) (𝓝 (1 / 2 + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h0
    exact h0.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have ho := hd.isLittleO.comp_tendsto ht
  refine ho.congr' ?_ ?_
  · filter_upwards with y
    simp only [Function.comp_apply, gaussianReal_quantile_half, sub_zero, add_sub_cancel_left,
      smul_eq_mul, mul_comm]
  · filter_upwards with y
    simp only [Function.comp_apply, add_sub_cancel_left]

/-- **Lemma 2(iv), linear upper bound near the median** (`ArkivCCT.tex:320, 337`):
since $\sqrt{2\pi} < \pi$, eventually as $y \to 0^+$, $\Phi^{-1}(1 / 2 + y) \le \pi y$. -/
theorem lemma2_iv_eventually_le :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), (gaussianReal 0 1).quantile (1 / 2 + y) ≤ Real.pi * y := by
  have hc : 0 < Real.pi - Real.sqrt (2 * Real.pi) := sub_pos.mpr sqrt_two_pi_lt_pi
  filter_upwards [self_mem_nhdsWithin, lemma2_iv_isLittleO.bound hc] with y hy0 hyb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy0] at hyb
  have h1 : (gaussianReal 0 1).quantile (1 / 2 + y) - Real.sqrt (2 * Real.pi) * y ≤
      (Real.pi - Real.sqrt (2 * Real.pi)) * y :=
    (le_abs_self _).trans hyb
  linarith

/-- **Lemma 2(iv)** (`ArkivCCT.tex:318–322`): as $y \to 0^+$,
$$\Phi^{-1}\!\left(\frac{1}{2} + y\right) = \sqrt{2\pi}\,y + o(y) \le \pi y.$$ -/
theorem lemma2_iv :
    ((fun y : ℝ ↦ (gaussianReal 0 1).quantile (1 / 2 + y) - Real.sqrt (2 * Real.pi) * y)
      =o[𝓝[>] (0 : ℝ)] (fun y : ℝ ↦ y)) ∧
      (∀ᶠ y in 𝓝[>] (0 : ℝ), (gaussianReal 0 1).quantile (1 / 2 + y) ≤ Real.pi * y) :=
  ⟨lemma2_iv_isLittleO, lemma2_iv_eventually_le⟩

/-! ### 6. Combined Statement of Lemma 2 -/

/-- **Lemma 2 (`TSA-MAIN-With-Details-With_supp.tex:888–912`)**: combined statement of all four
standard Gaussian quantile bounds and tail/median asymptotics. -/
theorem lemma2_gaussian_quantile_asymptotics :
    (∀ {x : ℝ}, 0 < x →
      (gaussianReal 0 1).quantile (1 - gaussianPDFReal 0 1 x / x) ≤ x ∧
        x ≤ (gaussianReal 0 1).quantile (1 - gaussianPDFReal 0 1 x / x * (x ^ 2 / (1 + x ^ 2)))) ∧
      (∀ᶠ y in 𝓝[>] (0 : ℝ),
        Real.sqrt (Real.log (1 / y ^ 2) + 1) - 1 ≤ (gaussianReal 0 1).quantile (1 - y) ∧
          (gaussianReal 0 1).quantile (1 - y) ≤ Real.sqrt (Real.log (1 / y ^ 2))) ∧
      (∀ {a : ℝ}, 0 < a →
        (fun m : ℕ ↦ (gaussianReal 0 1).quantile (1 - a / (m : ℝ)) - cramerQuantileApprox a m)
          =O[atTop] (fun m : ℕ ↦ 1 / Real.log (m : ℝ))) ∧
      (((fun y : ℝ ↦ (gaussianReal 0 1).quantile (1 / 2 + y) - Real.sqrt (2 * Real.pi) * y)
        =o[𝓝[>] (0 : ℝ)] (fun y : ℝ ↦ y)) ∧
        (∀ᶠ y in 𝓝[>] (0 : ℝ), (gaussianReal 0 1).quantile (1 / 2 + y) ≤ Real.pi * y)) :=
  ⟨fun hx ↦ lemma2_i hx, lemma2_ii, fun ha ↦ cramerQuantileApprox_nat_isBigO ha, lemma2_iv⟩

end Papers.arxiv_2107_06040
