module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Kumar Pathak, Mohd. Arshad, Qazi J.
   Azhad, Mukti Khetan, Arvind Pandey, "A Novel Bivariate Generalized Weibull Distribution with
   Properties and Applications", arXiv:2107.11998 (v1), https://arxiv.org/abs/2107.11998, DOI:
   https://doi.org/10.1080/01966324.2023.2239963. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Distributions.ExponentiatedWeibull
public import PaperLib.Probability.Kernel.BivariateDensity
public import PaperLib.Statistics.Dependence.Copula.Sklar

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Bivariate Generalized Weibull Distribution: Analytical Family, Series, and Measure

Formalizes the analytical distribution family, binomial series expansions, mixed partial
derivatives, planar probability measure, marginals, and joint distribution/survival identities from
Section 2 of Pathak, Arshad, Azhad, Khetan, and Pandey, *"A Novel Bivariate Generalized Weibull
Distribution with Properties and Applications"* (`arXiv:2107.11998v1`) under standard Lean axioms:

* **BGW analytical family and measure**:
  combined Weibull exponent `bgwZ`, joint cumulative distribution function `bgwCDF`, joint survival
  function `bgwSurvival`, planar Lebesgue joint density `bgwPDFReal` and `bgwPDF`, and planar
  measure `bgwMeasure`.
* **Binomial series expansions**:
  convergent Sibuya-weighted exponential and Weibull-mixture series `hasSum_bgwSurvival`,
  `bgwSurvival_eq_tsum`, `hasSum_bgwPDFReal`, `bgwPDFReal_eq_tsum`, and
  `hasSum_bgwPDFReal_ewPDFReal`.
* **Mixed partial derivatives, normalization, marginals, and joint CDF/survival**:
  mixed partial derivative recovery `deriv_deriv_bgwCDF_eq_bgwPDFReal` and
  `deriv_deriv_bgwCDF_swap_eq_bgwPDFReal`, normalization `isProbabilityMeasure_bgwMeasure`,
  `ProbabilityTheory.HasBivariatePDF`, univariate `ProbabilityTheory.ewMeasure` marginals
  `fst_bgwMeasure_eq_ewMeasure` and `snd_bgwMeasure_eq_ewMeasure`, atomless marginal instances,
  `jointSurvival_bgwMeasure_eq`, `jointCdf_bgwMeasure_eq`, Bochner integral transfer lemmas, and
  coordinate swap symmetry `bgwMeasure_swap`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11998

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Exponent function, joint CDF, joint survival, joint PDF, and measure -/

/-- Combined Weibull exponent $Z(x, y; a, b_1, b_2) = b_1 x^a + b_2 y^a$. -/
def bgwZ (a b₁ b₂ x y : ℝ) : ℝ := b₁ * x ^ a + b₂ * y ^ a

/-- Unapplied definitional equality for `bgwZ`. -/
theorem bgwZ_def : bgwZ = fun a b₁ b₂ x y ↦ b₁ * x ^ a + b₂ * y ^ a := by rfl

/-- Pointwise evaluation of `bgwZ`. -/
@[simp, grind =]
theorem bgwZ_apply (a b₁ b₂ x y : ℝ) : bgwZ a b₁ b₂ x y = b₁ * x ^ a + b₂ * y ^ a := by rfl

/-- Nonnegativity of `bgwZ` on the nonnegative quadrant for nonnegative rates. -/
theorem bgwZ_nonneg {a b₁ b₂ x y : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bgwZ a b₁ b₂ x y := by
  rw [bgwZ_apply]
  exact add_nonneg (mul_nonneg hb₁ (Real.rpow_nonneg hx a)) (mul_nonneg hb₂ (Real.rpow_nonneg hy a))

/-- Strict positivity of `bgwZ` on $[0, \infty)^2 \setminus \{(0, 0)\}$ for $b_1, b_2 > 0$. -/
theorem bgwZ_pos {a b₁ b₂ x y : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x ∨ 0 < y) :
    0 < bgwZ a b₁ b₂ x y := by
  rw [bgwZ_apply]
  rcases hxy with hx_pos | hy_pos
  · exact add_pos_of_pos_of_nonneg (mul_pos hb₁ (Real.rpow_pos_of_pos hx_pos a))
      (mul_nonneg hb₂.le (Real.rpow_nonneg hy a))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hb₁.le (Real.rpow_nonneg hx a))
      (mul_pos hb₂ (Real.rpow_pos_of_pos hy_pos a))

/-- Symmetry of `bgwZ` under coordinate and rate swap. -/
theorem bgwZ_swap (a b₁ b₂ x y : ℝ) : bgwZ a b₂ b₁ y x = bgwZ a b₁ b₂ x y := by
  rw [bgwZ_apply, bgwZ_apply, add_comm]

/-- Closed-form cumulative distribution function of $\mathrm{BGW}(a, b_1, b_2, \theta)$:
$(1 - e^{-b_1 x^a})^\theta + (1 - e^{-b_2 y^a})^\theta - (1 - e^{-(b_1 x^a + b_2 y^a)})^\theta$
on $[0, \infty)^2$, and $0$ outside $[0, \infty)^2$. -/
def bgwCDF (a b₁ b₂ θ x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ 0 ≤ y then
    (1 - Real.exp (-b₁ * x ^ a)) ^ θ + (1 - Real.exp (-b₂ * y ^ a)) ^ θ -
      (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ
  else 0

/-- Definitional expansion of `bgwCDF`. -/
theorem bgwCDF_def (a b₁ b₂ θ x y : ℝ) :
    bgwCDF a b₁ b₂ θ x y =
      if 0 ≤ x ∧ 0 ≤ y then
        (1 - Real.exp (-b₁ * x ^ a)) ^ θ + (1 - Real.exp (-b₂ * y ^ a)) ^ θ -
          (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ
      else 0 := by rfl

/-- Evaluation of `bgwCDF` on the nonnegative quadrant $[0, \infty)^2$. -/
@[simp, grind =]
theorem bgwCDF_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b₁ b₂ θ : ℝ) :
    bgwCDF a b₁ b₂ θ x y =
      (1 - Real.exp (-b₁ * x ^ a)) ^ θ + (1 - Real.exp (-b₂ * y ^ a)) ^ θ -
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ := by
  simp [bgwCDF_def, hx, hy]

/-- `bgwCDF` vanishes when $x < 0$. -/
@[simp, grind =]
theorem bgwCDF_of_neg_left {x : ℝ} (hx : x < 0) (a b₁ b₂ θ y : ℝ) :
    bgwCDF a b₁ b₂ θ x y = 0 := by simp [bgwCDF_def, not_le.mpr hx]

/-- `bgwCDF` vanishes when $y < 0$. -/
@[simp, grind =]
theorem bgwCDF_of_neg_right {y : ℝ} (hy : y < 0) (a b₁ b₂ θ x : ℝ) :
    bgwCDF a b₁ b₂ θ x y = 0 := by simp [bgwCDF_def, not_le.mpr hy]

/-- `bgwCDF` vanishes whenever $x \le 0$ for $a > 0$ and $\theta > 0$. -/
theorem bgwCDF_of_nonpos_left {a θ x : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hx : x ≤ 0)
    (b₁ b₂ y : ℝ) : bgwCDF a b₁ b₂ θ x y = 0 := by
  rcases hx.eq_or_lt with rfl | hlt
  · by_cases hy : 0 ≤ y
    · simp [hy, Real.zero_rpow ha.ne', Real.zero_rpow hθ.ne']
    · exact bgwCDF_of_neg_right (not_le.mp hy) a b₁ b₂ θ 0
  · exact bgwCDF_of_neg_left hlt a b₁ b₂ θ y

/-- `bgwCDF` vanishes whenever $y \le 0$ for $a > 0$ and $\theta > 0$. -/
theorem bgwCDF_of_nonpos_right {a θ y : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hy : y ≤ 0)
    (b₁ b₂ x : ℝ) : bgwCDF a b₁ b₂ θ x y = 0 := by
  rcases hy.eq_or_lt with rfl | hlt
  · by_cases hx : 0 ≤ x
    · simp [hx, Real.zero_rpow ha.ne', Real.zero_rpow hθ.ne']
    · exact bgwCDF_of_neg_left (not_le.mp hx) a b₁ b₂ θ 0
  · exact bgwCDF_of_neg_right hlt a b₁ b₂ θ x

/-- Symmetry of `bgwCDF` under coordinate and rate swap. -/
theorem bgwCDF_swap (a b₁ b₂ θ x y : ℝ) :
    bgwCDF a b₂ b₁ θ y x = bgwCDF a b₁ b₂ θ x y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [bgwCDF_of_nonneg hy hx, bgwCDF_of_nonneg hx hy, bgwZ_swap]; ring
  all_goals simp [bgwCDF_def, hx, hy]

/-- Joint survival function of $\mathrm{BGW}(a, b_1, b_2, \theta)$ across $\mathbb{R}^2$, defined
by inclusion--exclusion from `ProbabilityTheory.ewCDF` and `bgwCDF`. -/
def bgwSurvival (a b₁ b₂ θ x y : ℝ) : ℝ :=
  1 - ewCDF a b₁ θ x - ewCDF a b₂ θ y + bgwCDF a b₁ b₂ θ x y

/-- Definitional expansion of `bgwSurvival`. -/
theorem bgwSurvival_def (a b₁ b₂ θ x y : ℝ) :
    bgwSurvival a b₁ b₂ θ x y =
      1 - ewCDF a b₁ θ x - ewCDF a b₂ θ y + bgwCDF a b₁ b₂ θ x y := by rfl

/-- Closed-form survival expression on $[0, \infty)^2$:
$S(x, y) = 1 - (1 - e^{-Z(x, y)})^\theta$. -/
@[simp, grind =]
theorem bgwSurvival_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b₁ b₂ θ : ℝ) :
    bgwSurvival a b₁ b₂ θ x y = 1 - (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ θ := by
  rw [bgwSurvival_def, ewCDF_of_nonneg hx, ewCDF_of_nonneg hy, bgwCDF_of_nonneg hx hy]; ring

/-- For $x < 0$, `bgwSurvival` reduces to the second marginal survival `ewSurvival a b₂ θ y`. -/
@[simp, grind =]
theorem bgwSurvival_of_neg_left {x : ℝ} (hx : x < 0) (a b₁ b₂ θ y : ℝ) :
    bgwSurvival a b₁ b₂ θ x y = ewSurvival a b₂ θ y := by
  rw [bgwSurvival_def, ewCDF_of_neg hx, bgwCDF_of_neg_left hx, ewSurvival_eq_one_sub_ewCDF]; ring

/-- For $y < 0$, `bgwSurvival` reduces to the first marginal survival `ewSurvival a b₁ θ x`. -/
@[simp, grind =]
theorem bgwSurvival_of_neg_right {y : ℝ} (hy : y < 0) (a b₁ b₂ θ x : ℝ) :
    bgwSurvival a b₁ b₂ θ x y = ewSurvival a b₁ θ x := by
  rw [bgwSurvival_def, ewCDF_of_neg hy, bgwCDF_of_neg_right hy, ewSurvival_eq_one_sub_ewCDF]; ring

/-- On $(-\infty, 0)^2$, `bgwSurvival` equals $1$. -/
theorem bgwSurvival_of_neg_neg {x y : ℝ} (hx : x < 0) (hy : y < 0) (a b₁ b₂ θ : ℝ) :
    bgwSurvival a b₁ b₂ θ x y = 1 := by
  rw [bgwSurvival_of_neg_left hx, ewSurvival_of_neg hy]

/-- For $x \le 0$ with $a, \theta > 0$, `bgwSurvival` reduces to `ewSurvival a b₂ θ y`. -/
theorem bgwSurvival_of_nonpos_left {a θ x : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hx : x ≤ 0)
    (b₁ b₂ y : ℝ) : bgwSurvival a b₁ b₂ θ x y = ewSurvival a b₂ θ y := by
  rw [bgwSurvival_def, ewCDF_of_nonpos ha hθ hx, bgwCDF_of_nonpos_left ha hθ hx,
    ewSurvival_eq_one_sub_ewCDF]; ring

/-- For $y \le 0$ with $a, \theta > 0$, `bgwSurvival` reduces to `ewSurvival a b₁ θ x`. -/
theorem bgwSurvival_of_nonpos_right {a θ y : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hy : y ≤ 0)
    (b₁ b₂ x : ℝ) : bgwSurvival a b₁ b₂ θ x y = ewSurvival a b₁ θ x := by
  rw [bgwSurvival_def, ewCDF_of_nonpos ha hθ hy, bgwCDF_of_nonpos_right ha hθ hy,
    ewSurvival_eq_one_sub_ewCDF]; ring

private lemma one_sub_exp_neg_rpow_pos {z θ : ℝ} (hz : 0 ≤ z) (hθ : 0 < θ) :
    0 < 1 - (1 - Real.exp (-z)) ^ θ := by
  have hexp_pos : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hexp_le : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hu_lt : 1 - Real.exp (-z) < 1 := by linarith
  rcases (sub_nonneg.mpr hexp_le).eq_or_lt with h0 | hu_pos
  · rw [← h0, Real.zero_rpow hθ.ne']; norm_num
  · exact sub_pos.mpr (Real.rpow_lt_one hu_pos.le hu_lt hθ)

/-- Strict positivity of `bgwSurvival` across all $(x, y) \in \mathbb{R}^2$ for
$b_1, b_2, \theta > 0$. -/
theorem bgwSurvival_pos {a b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ : 0 < θ) (x y : ℝ) : 0 < bgwSurvival a b₁ b₂ θ x y := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [bgwSurvival_of_nonneg hx hy]
      exact one_sub_exp_neg_rpow_pos (bgwZ_nonneg hb₁.le hb₂.le hx hy) hθ
    · rw [bgwSurvival_of_neg_right (not_le.mp hy), ewSurvival_of_nonneg hx,
        show -b₁ * x ^ a = -(b₁ * x ^ a) by ring]
      exact one_sub_exp_neg_rpow_pos (mul_nonneg hb₁.le (Real.rpow_nonneg hx a)) hθ
  · by_cases hy : 0 ≤ y
    · rw [bgwSurvival_of_neg_left (not_le.mp hx), ewSurvival_of_nonneg hy,
        show -b₂ * y ^ a = -(b₂ * y ^ a) by ring]
      exact one_sub_exp_neg_rpow_pos (mul_nonneg hb₂.le (Real.rpow_nonneg hy a)) hθ
    · rw [bgwSurvival_of_neg_neg (not_le.mp hx) (not_le.mp hy)]
      exact zero_lt_one

/-- Symmetry of `bgwSurvival` under coordinate and rate swap. -/
theorem bgwSurvival_swap (a b₁ b₂ θ x y : ℝ) :
    bgwSurvival a b₂ b₁ θ y x = bgwSurvival a b₁ b₂ θ x y := by
  rw [bgwSurvival_def, bgwSurvival_def, bgwCDF_swap]; ring

/-- Real-valued planar Lebesgue density of $\mathrm{BGW}(a, b_1, b_2, \theta)$:
$\theta a^2 b_1 b_2 x^{a-1} y^{a-1} e^{-Z} (1 - e^{-Z})^{\theta - 2} (1 - \theta e^{-Z})$
for $a, b_1, b_2 > 0$, $0 < \theta \le 1$, and $x, y > 0$, and $0$ otherwise. -/
def bgwPDFReal (a b₁ b₂ θ x y : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x ∧ 0 < y then
    θ * a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
      (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) *
      (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y))
  else 0

/-- Definitional expansion of `bgwPDFReal`. -/
theorem bgwPDFReal_def (a b₁ b₂ θ x y : ℝ) :
    bgwPDFReal a b₁ b₂ θ x y =
      if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x ∧ 0 < y then
        θ * a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
          (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y))
      else 0 := by rfl

/-- Evaluation of `bgwPDFReal` on the open positive quadrant at valid parameters. -/
@[simp, grind =]
theorem bgwPDFReal_of_pos {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    bgwPDFReal a b₁ b₂ θ x y =
      θ * a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) *
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y)) := by
  simp [bgwPDFReal_def, ha, hb₁, hb₂, hθ0, hθ1, hx, hy]

/-- `bgwPDFReal` vanishes when $x \le 0$. -/
@[simp, grind =]
theorem bgwPDFReal_of_nonpos_left {x : ℝ} (hx : x ≤ 0) (a b₁ b₂ θ y : ℝ) :
    bgwPDFReal a b₁ b₂ θ x y = 0 := by simp [bgwPDFReal_def, not_lt.mpr hx]

/-- `bgwPDFReal` vanishes when $y \le 0$. -/
@[simp, grind =]
theorem bgwPDFReal_of_nonpos_right {y : ℝ} (hy : y ≤ 0) (a b₁ b₂ θ x : ℝ) :
    bgwPDFReal a b₁ b₂ θ x y = 0 := by simp [bgwPDFReal_def, not_lt.mpr hy]

/-- `bgwPDFReal` vanishes outside the admissible parameter domain. -/
theorem bgwPDFReal_of_not_valid {a b₁ b₂ θ : ℝ}
    (h : ¬ (0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1)) (x y : ℝ) :
    bgwPDFReal a b₁ b₂ θ x y = 0 := by
  rw [bgwPDFReal_def, ite_eq_right_iff.mpr]
  exact fun hv ↦ False.elim (h ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1⟩)

/-- Pointwise nonnegativity of `bgwPDFReal` for all real parameters and coordinates. -/
theorem bgwPDFReal_nonneg (a b₁ b₂ θ x y : ℝ) : 0 ≤ bgwPDFReal a b₁ b₂ θ x y := by
  rw [bgwPDFReal_def]
  split_ifs with h
  · rcases h with ⟨_, hb₁, hb₂, hθ0, hθ1, hx, hy⟩
    have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
    have h1e : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x y) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
    have h1θe : 0 < 1 - θ * Real.exp (-bgwZ a b₁ b₂ x y) := by
      nlinarith [Real.exp_pos (-bgwZ a b₁ b₂ x y)]
    positivity
  · exact le_rfl

/-- Strict positivity characterization of `bgwPDFReal` at valid parameters. -/
theorem bgwPDFReal_pos_iff {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    0 < bgwPDFReal a b₁ b₂ θ x y ↔ 0 < x ∧ 0 < y := by
  constructor
  · intro hpos
    by_contra hxy
    rcases not_and_or.mp hxy with hx | hy
    · exact hpos.ne' (bgwPDFReal_of_nonpos_left (not_lt.mp hx) a b₁ b₂ θ y)
    · exact hpos.ne' (bgwPDFReal_of_nonpos_right (not_lt.mp hy) a b₁ b₂ θ x)
  · rintro ⟨hx, hy⟩
    rw [bgwPDFReal_of_pos ha hb₁ hb₂ hθ0 hθ1 hx hy]
    have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
    have h1e : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x y) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
    have h1θe : 0 < 1 - θ * Real.exp (-bgwZ a b₁ b₂ x y) := by
      nlinarith [Real.exp_pos (-bgwZ a b₁ b₂ x y)]
    positivity

/-- Planar Borel measurability of `Function.uncurry (bgwPDFReal a b₁ b₂ θ)`. -/
@[fun_prop]
theorem measurable_bgwPDFReal (a b₁ b₂ θ : ℝ) :
    Measurable (Function.uncurry (bgwPDFReal a b₁ b₂ θ)) := by
  have heq : Function.uncurry (bgwPDFReal a b₁ b₂ θ) = fun p : ℝ × ℝ ↦
      if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < p.1 ∧ 0 < p.2 then
        θ * a ^ 2 * b₁ * b₂ * p.1 ^ (a - 1) * p.2 ^ (a - 1) *
          Real.exp (-(b₁ * p.1 ^ a + b₂ * p.2 ^ a)) *
          (1 - Real.exp (-(b₁ * p.1 ^ a + b₂ * p.2 ^ a))) ^ (θ - 2) *
          (1 - θ * Real.exp (-(b₁ * p.1 ^ a + b₂ * p.2 ^ a)))
      else 0 := by ext ⟨x, y⟩; rfl
  rw [heq]
  have hset : MeasurableSet {p : ℝ × ℝ |
      0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < p.1 ∧ 0 < p.2} := by
    by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
    · have hs : {p : ℝ × ℝ |
          0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < p.1 ∧ 0 < p.2} =
          Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
        ext p; simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
      rw [hs]; exact measurableSet_Ioi.prod measurableSet_Ioi
    · have hs : {p : ℝ × ℝ |
          0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < p.1 ∧ 0 < p.2} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hv ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      rw [hs]; exact MeasurableSet.empty
  exact Measurable.ite hset (by fun_prop) measurable_const

/-- Symmetry of `bgwPDFReal` under coordinate and rate swap. -/
theorem bgwPDFReal_swap (a b₁ b₂ θ x y : ℝ) :
    bgwPDFReal a b₂ b₁ θ y x = bgwPDFReal a b₁ b₂ θ x y := by
  rw [bgwPDFReal_def, bgwPDFReal_def, bgwZ_swap]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd ⟨h1.1, h1.2.2.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2,
      h1.2.2.2.2.2.1⟩ h2
  · exact absurd ⟨h2.1, h2.2.2.1, h2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.2,
      h2.2.2.2.2.2.1⟩ h1
  · rfl

/-- Extended nonnegative planar Lebesgue density of $\mathrm{BGW}(a, b_1, b_2, \theta)$. -/
def bgwPDF (a b₁ b₂ θ : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (bgwPDFReal a b₁ b₂ θ p.1 p.2)

/-- Definitional expansion of `bgwPDF`. -/
theorem bgwPDF_def (a b₁ b₂ θ : ℝ) (p : ℝ × ℝ) :
    bgwPDF a b₁ b₂ θ p = ENNReal.ofReal (bgwPDFReal a b₁ b₂ θ p.1 p.2) := by rfl

/-- Converting `bgwPDF` back to $\mathbb{R}$ recovers `bgwPDFReal`. -/
@[simp, grind =]
theorem toReal_bgwPDF (a b₁ b₂ θ : ℝ) (p : ℝ × ℝ) :
    (bgwPDF a b₁ b₂ θ p).toReal = bgwPDFReal a b₁ b₂ θ p.1 p.2 := by
  rw [bgwPDF_def]
  exact ENNReal.toReal_ofReal (bgwPDFReal_nonneg a b₁ b₂ θ p.1 p.2)

/-- Planar Borel measurability of `bgwPDF`. -/
@[fun_prop]
theorem measurable_bgwPDF (a b₁ b₂ θ : ℝ) : Measurable (bgwPDF a b₁ b₂ θ) := by
  change Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Function.uncurry (bgwPDFReal a b₁ b₂ θ) p)
  exact (measurable_bgwPDFReal a b₁ b₂ θ).ennreal_ofReal

/-- The bivariate generalized Weibull measure $\mathrm{BGW}(a, b_1, b_2, \theta)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def bgwMeasure (a b₁ b₂ θ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (bgwPDF a b₁ b₂ θ)

/-- Definitional expansion of `bgwMeasure`. -/
theorem bgwMeasure_def (a b₁ b₂ θ : ℝ) :
    bgwMeasure a b₁ b₂ θ = (volume.prod volume).withDensity (bgwPDF a b₁ b₂ θ) := by rfl

/-- Product-Lebesgue `withDensity` form of `bgwMeasure` directly in terms of `bgwPDFReal`. -/
theorem bgwMeasure_eq_prod_withDensity (a b₁ b₂ θ : ℝ) :
    bgwMeasure a b₁ b₂ θ =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (bgwPDFReal a b₁ b₂ θ p.1 p.2)) := by
  rfl

/-- Planar `volume.withDensity` form of `bgwMeasure`. -/
theorem bgwMeasure_eq_volume_withDensity (a b₁ b₂ θ : ℝ) :
    bgwMeasure a b₁ b₂ θ =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun p ↦ ENNReal.ofReal (bgwPDFReal a b₁ b₂ θ p.1 p.2)) := by
  rw [Measure.volume_eq_prod]; rfl

/-- Outside the admissible parameter region, `bgwMeasure` is the zero measure. -/
theorem bgwMeasure_of_not_valid {a b₁ b₂ θ : ℝ}
    (h : ¬ (0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1)) :
    bgwMeasure a b₁ b₂ θ = 0 := by
  have hpdf : bgwPDF a b₁ b₂ θ = 0 := by
    funext p; rw [bgwPDF_def, bgwPDFReal_of_not_valid h, ENNReal.ofReal_zero]; rfl
  rw [bgwMeasure_def, hpdf, withDensity_zero]

/-! ### 2. Binomial series expansions of survival and density -/

/-- Binomial series expansion of `bgwSurvival` on $[0, \infty)^2$:
for $a, b_1, b_2, \theta > 0$ and $x, y \ge 0$,
$\sum_{j=0}^\infty (-1)^j \binom{\theta}{j + 1} e^{-(j + 1) Z(x, y)} = S(x, y)$. -/
theorem hasSum_bgwSurvival {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ : 0 < θ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1) *
        Real.exp (-((j + 1 : ℝ) * bgwZ a b₁ b₂ x y)))
      (bgwSurvival a b₁ b₂ θ x y) := by
  by_cases hxy : x = 0 ∧ y = 0
  · rcases hxy with ⟨rfl, rfl⟩
    rw [bgwSurvival_of_nonneg le_rfl le_rfl]
    have hz0 : bgwZ a b₁ b₂ 0 0 = 0 := by simp [Real.zero_rpow ha.ne']
    rw [hz0, neg_zero, Real.exp_zero, sub_self, Real.zero_rpow hθ.ne', sub_zero]
    refine (hasSum_sibuyaTerm_one hθ).congr_fun fun j ↦ ?_
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
  · have hor : 0 < x ∨ 0 < y := by
      rcases hx.eq_or_lt with rfl | hx_pos
      · exact Or.inr (hy.eq_or_lt.resolve_left fun hy0 ↦ hxy ⟨rfl, hy0.symm⟩)
      · exact Or.inl hx_pos
    have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx hy hor
    set u : ℝ := Real.exp (-bgwZ a b₁ b₂ x y)
    have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
    have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [Real.exp_pos (-bgwZ a b₁ b₂ x y)], hu_lt⟩
    have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_choose_mul_neg_pow θ hu_abs)
    simp only [Finset.range_one, Finset.sum_singleton, Ring.choose_zero_right, pow_zero,
      mul_one] at hshift
    have htarget : bgwSurvival a b₁ b₂ θ x y = -((1 - u) ^ θ - 1) := by
      rw [bgwSurvival_of_nonneg hx hy]; dsimp only [u]; ring
    rw [htarget]
    refine hshift.neg.congr_fun fun j ↦ ?_
    have hexp : u ^ (j + 1) = Real.exp (-((j + 1 : ℝ) * bgwZ a b₁ b₂ x y)) := by
      simp only [u, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp, pow_succ (-1 : ℝ)]; ring

/-- Infinite-sum form of the binomial series expansion of `bgwSurvival`. -/
theorem bgwSurvival_eq_tsum {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ : 0 < θ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bgwSurvival a b₁ b₂ θ x y =
      ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) *
        Real.exp (-((j + 1 : ℝ) * bgwZ a b₁ b₂ x y)) :=
  (hasSum_bgwSurvival ha hb₁ hb₂ hθ hx hy).tsum_eq.symm

/-- Binomial series expansion of `bgwPDFReal` on $(0, \infty)^2$ at valid parameters. -/
theorem hasSum_bgwPDFReal {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    HasSum
      (fun j : ℕ ↦ a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) *
        ((-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ 2) *
          Real.exp (-((j + 1 : ℝ) * bgwZ a b₁ b₂ x y))))
      (bgwPDFReal a b₁ b₂ θ x y) := by
  have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
  have hs := (hasSum_sibuyaTerm_mul_sq θ hz).mul_left
    (a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1))
  have htarget : bgwPDFReal a b₁ b₂ θ x y =
      a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) *
        (θ * Real.exp (-bgwZ a b₁ b₂ x y) * (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y))) := by
    rw [bgwPDFReal_of_pos ha hb₁ hb₂ hθ0 hθ1 hx hy]; ring
  rwa [htarget]

/-- Infinite-sum form of the binomial series expansion of `bgwPDFReal`. -/
theorem bgwPDFReal_eq_tsum {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    bgwPDFReal a b₁ b₂ θ x y =
      ∑' j : ℕ, a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) *
        ((-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ 2) *
          Real.exp (-((j + 1 : ℝ) * bgwZ a b₁ b₂ x y))) :=
  (hasSum_bgwPDFReal ha hb₁ hb₂ hθ0 hθ1 hx hy).tsum_eq.symm

/-- Global nonnegative Sibuya-weighted Weibull product-density mixture for `bgwPDFReal` across all
$(x, y) \in \mathbb{R}^2$. -/
theorem hasSum_bgwPDFReal_ewPDFReal {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x y : ℝ) :
    HasSum
      (fun j : ℕ ↦ ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
        ewPDFReal a ((j + 1 : ℝ) * b₁) 1 x * ewPDFReal a ((j + 1 : ℝ) * b₂) 1 y)
      (bgwPDFReal a b₁ b₂ θ x y) := by
  by_cases hxy : 0 < x ∧ 0 < y
  · rcases hxy with ⟨hx, hy⟩
    refine (hasSum_bgwPDFReal ha hb₁ hb₂ hθ0 hθ1 hx hy).congr_fun fun j ↦ ?_
    have hjb₁ : 0 < (j + 1 : ℝ) * b₁ := mul_pos (Nat.cast_add_one_pos j) hb₁
    have hjb₂ : 0 < (j + 1 : ℝ) * b₂ := mul_pos (Nat.cast_add_one_pos j) hb₂
    rw [ewPDFReal_of_pos ha hjb₁ one_pos hx, ewPDFReal_of_pos ha hjb₂ one_pos hy]
    simp only [sub_self, Real.rpow_zero, mul_one, bgwZ_apply]
    have hexp : Real.exp (-((j + 1 : ℝ) * b₁) * x ^ a) *
        Real.exp (-((j + 1 : ℝ) * b₂) * y ^ a) =
        Real.exp (-((j + 1 : ℝ) * (b₁ * x ^ a + b₂ * y ^ a))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
          (1 * a * ((j + 1 : ℝ) * b₁) * x ^ (a - 1) * Real.exp (-((j + 1 : ℝ) * b₁) * x ^ a)) *
          (1 * a * ((j + 1 : ℝ) * b₂) * y ^ (a - 1) * Real.exp (-((j + 1 : ℝ) * b₂) * y ^ a))
          = a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) *
              ((-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ 2) *
                (Real.exp (-((j + 1 : ℝ) * b₁) * x ^ a) *
                  Real.exp (-((j + 1 : ℝ) * b₂) * y ^ a))) := by ring
      _ = a ^ 2 * b₁ * b₂ * x ^ (a - 1) * y ^ (a - 1) *
            ((-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ 2) *
              Real.exp (-((j + 1 : ℝ) * (b₁ * x ^ a + b₂ * y ^ a)))) := by rw [hexp]
  · rcases not_and_or.mp hxy with hx | hy
    · rw [bgwPDFReal_of_nonpos_left (not_lt.mp hx)]
      refine hasSum_zero.congr_fun fun j ↦ ?_
      rw [ewPDFReal_of_nonpos (not_lt.mp hx), mul_zero, zero_mul]
    · rw [bgwPDFReal_of_nonpos_right (not_lt.mp hy)]
      refine hasSum_zero.congr_fun fun j ↦ ?_
      rw [ewPDFReal_of_nonpos (not_lt.mp hy), mul_zero]

/-! ### 3. Mixed partial derivatives, normalization, bivariate PDF, marginals, and joint CDF -/

private lemma hasDerivAt_one_sub_exp_bgwZ_rpow {a b₁ b₂ θ x y : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-bgwZ a b₁ b₂ t y)) ^ θ)
      (θ * a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1)) x := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ a) (a * x ^ (a - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  have hd_z : HasDerivAt (fun t : ℝ ↦ -bgwZ a b₁ b₂ t y) (-(b₁ * (a * x ^ (a - 1)))) x := by
    have h := ((hd_pow.const_mul b₁).add_const (b₂ * y ^ a)).fun_neg
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp only [bgwZ_apply])
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-bgwZ a b₁ b₂ t y))
      (-(Real.exp (-bgwZ a b₁ b₂ x y) * -(b₁ * (a * x ^ (a - 1))))) x :=
    hd_z.exp.const_sub 1
  have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
  have h1e_ne : 1 - Real.exp (-bgwZ a b₁ b₂ x y) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))).ne'
  exact (hd_inner.rpow_const (p := θ) (Or.inl h1e_ne)).congr_deriv (by ring)

/-- First partial derivative $\partial_x F(x, y)$ of `bgwCDF` on $(0, \infty)^2$. -/
theorem hasDerivAt_bgwCDF_left {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t ↦ bgwCDF a b₁ b₂ θ t y)
      (ewPDFReal a b₁ θ x - θ * a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1)) x := by
  have hd1 := hasDerivAt_ewCDF ha hb₁ hθ hx
  have hd2 := hasDerivAt_one_sub_exp_bgwZ_rpow (a := a) (θ := θ) hb₁ hb₂ hx hy
  have hd := (hd1.add_const ((1 - Real.exp (-b₂ * y ^ a)) ^ θ)).fun_sub hd2
  have heq : (fun t : ℝ ↦ bgwCDF a b₁ b₂ θ t y) =ᶠ[𝓝 x]
      fun t : ℝ ↦ ewCDF a b₁ θ t + (1 - Real.exp (-b₂ * y ^ a)) ^ θ -
        (1 - Real.exp (-bgwZ a b₁ b₂ t y)) ^ θ := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [bgwCDF_of_nonneg ht.le hy.le, ewCDF_of_nonneg ht.le]
  exact (hd.congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- First partial derivative $\partial_y F(x, y)$ of `bgwCDF` on $(0, \infty)^2$. -/
theorem hasDerivAt_bgwCDF_right {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun v ↦ bgwCDF a b₁ b₂ θ x v)
      (ewPDFReal a b₂ θ y - θ * a * b₂ * y ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1)) y := by
  have hd := hasDerivAt_bgwCDF_left (b₁ := b₂) (b₂ := b₁) (θ := θ) ha hb₂ hb₁ hθ hy hx
  refine (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ (bgwCDF_swap a b₁ b₂ θ x v).symm)).congr_deriv ?_
  rw [bgwZ_swap]

/-- Mixed partial derivative `HasDerivAt` showing $\partial_y (\partial_x F(x, y)) = f(x, y)$ on
$(0, \infty)^2$ at valid parameters. -/
theorem hasDerivAt_deriv_bgwCDF {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun v ↦ deriv (fun u ↦ bgwCDF a b₁ b₂ θ u v) x)
      (bgwPDFReal a b₁ b₂ θ x y) y := by
  have hd_pow : HasDerivAt (fun v : ℝ ↦ v ^ a) (a * y ^ (a - 1)) y := by
    simpa using (hasDerivAt_id y).rpow_const (Or.inl hy.ne')
  have hd_z : HasDerivAt (fun v : ℝ ↦ -bgwZ a b₁ b₂ x v) (-(b₂ * (a * y ^ (a - 1)))) y := by
    have h := ((hd_pow.const_mul b₂).add_const (b₁ * x ^ a)).fun_neg
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by simp only [bgwZ_apply]; ring)
  have hd_exp : HasDerivAt (fun v : ℝ ↦ Real.exp (-bgwZ a b₁ b₂ x v))
      (Real.exp (-bgwZ a b₁ b₂ x y) * -(b₂ * (a * y ^ (a - 1)))) y := hd_z.exp
  have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
  have h1e_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x y) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have hd_one_sub := (hd_exp.const_sub (1 : ℝ)).rpow_const (p := θ - 1) (Or.inl h1e_pos.ne')
  have hd_prod := (hd_exp.fun_mul hd_one_sub).const_mul (θ * a * b₁ * x ^ (a - 1))
  have hd_main := hd_prod.const_sub (ewPDFReal a b₁ θ x)
  have heq : (fun v : ℝ ↦ deriv (fun u ↦ bgwCDF a b₁ b₂ θ u v) x) =ᶠ[𝓝 y]
      fun v : ℝ ↦ ewPDFReal a b₁ θ x - (θ * a * b₁ * x ^ (a - 1)) *
        (Real.exp (-bgwZ a b₁ b₂ x v) * (1 - Real.exp (-bgwZ a b₁ b₂ x v)) ^ (θ - 1)) := by
    filter_upwards [eventually_gt_nhds hy] with v hv
    rw [(hasDerivAt_bgwCDF_left ha hb₁ hb₂ hθ0 hx hv).deriv]; ring
  refine (hd_main.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [bgwPDFReal_of_pos ha hb₁ hb₂ hθ0 hθ1 hx hy, show θ - 1 - 1 = θ - 2 by ring]
  have hrpow : (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) =
      (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) * (1 - Real.exp (-bgwZ a b₁ b₂ x y)) := by
    rw [show θ - 1 = (θ - 2) + 1 by ring, Real.rpow_add h1e_pos, Real.rpow_one]
  rw [hrpow]; ring

/-- Mixed partial derivative identity $\partial_y (\partial_x F(x, y)) = f(x, y)$ on
$(0, \infty)^2$. -/
theorem deriv_deriv_bgwCDF_eq_bgwPDFReal {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    deriv (fun v ↦ deriv (fun u ↦ bgwCDF a b₁ b₂ θ u v) x) y = bgwPDFReal a b₁ b₂ θ x y :=
  (hasDerivAt_deriv_bgwCDF ha hb₁ hb₂ hθ0 hθ1 hx hy).deriv

/-- Symmetric mixed partial derivative identity $\partial_x (\partial_y F(x, y)) = f(x, y)$ on
$(0, \infty)^2$. -/
theorem deriv_deriv_bgwCDF_swap_eq_bgwPDFReal {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    deriv (fun u ↦ deriv (fun v ↦ bgwCDF a b₁ b₂ θ u v) y) x = bgwPDFReal a b₁ b₂ θ x y := by
  have hswap : (fun u ↦ deriv (fun v ↦ bgwCDF a b₁ b₂ θ u v) y) =
      fun u ↦ deriv (fun v ↦ bgwCDF a b₂ b₁ θ v u) y := by
    ext u; congr 1; ext v; exact (bgwCDF_swap a b₁ b₂ θ u v).symm
  rw [hswap, deriv_deriv_bgwCDF_eq_bgwPDFReal ha hb₂ hb₁ hθ0 hθ1 hy hx, bgwPDFReal_swap]

private lemma hasSum_sibuya_ewPDFReal {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ)
    (x : ℝ) :
    HasSum (fun j : ℕ ↦ ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
      ewPDFReal a ((j + 1 : ℝ) * b) 1 x) (ewPDFReal a b θ x) := by
  by_cases hx : 0 < x
  · set u : ℝ := Real.exp (-b * x ^ a)
    have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.rpow_pos_of_pos hx a])
    have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [Real.exp_pos (-b * x ^ a)], hu_lt⟩
    have hs := (hasSum_choose_mul_neg_pow (θ - 1) hu_abs).mul_left
      (θ * a * b * x ^ (a - 1) * u)
    rw [ewPDFReal_of_pos ha hb hθ hx]
    refine hs.congr_fun fun j ↦ ?_
    have hjb : 0 < (j + 1 : ℝ) * b := mul_pos (Nat.cast_add_one_pos j) hb
    rw [ewPDFReal_of_pos ha hjb one_pos hx, sub_self, Real.rpow_zero, mul_one]
    have hmc : θ * Ring.choose (θ - 1) j = (j + 1 : ℝ) * Ring.choose θ (j + 1) := by
      have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
        descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
        Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one,
        npow_one, npow_zero, one_smul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp [hfac, hj1]
    have hexp : u * u ^ j = Real.exp (-((j + 1 : ℝ) * b) * x ^ a) := by
      simp only [u, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    symm
    calc
      (θ * a * b * x ^ (a - 1) * u) * (Ring.choose (θ - 1) j * (-1 : ℝ) ^ j * u ^ j)
          = (-1 : ℝ) ^ j * (θ * Ring.choose (θ - 1) j) * a * b * x ^ (a - 1) * (u * u ^ j) := by
            ring
      _ = ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
            (1 * a * ((j + 1 : ℝ) * b) * x ^ (a - 1) *
              Real.exp (-((j + 1 : ℝ) * b) * x ^ a)) := by
            rw [hmc, hexp]; ring
  · rw [ewPDFReal_of_nonpos (not_lt.mp hx)]
    refine hasSum_zero.congr_fun fun j ↦ ?_
    rw [ewPDFReal_of_nonpos (not_lt.mp hx), mul_zero]

private lemma lintegral_bgwPDFReal_right_eq {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (bgwPDFReal a b₁ b₂ θ x y)) =
      ENNReal.ofReal (ewPDFReal a b₁ θ x) := by
  let g : ℕ → ℝ → ℝ := fun j y ↦
    ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
      ewPDFReal a ((j + 1 : ℝ) * b₁) 1 x * ewPDFReal a ((j + 1 : ℝ) * b₂) 1 y
  have hg_nn : ∀ j y, 0 ≤ g j y := fun j y ↦
    mul_nonneg (mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (ewPDFReal_nonneg _ _ _ _))
      (ewPDFReal_nonneg _ _ _ _)
  have hofReal : ∀ y, ENNReal.ofReal (bgwPDFReal a b₁ b₂ θ x y) =
      ∑' j, ENNReal.ofReal (g j y) := fun y ↦ by
    rw [← (hasSum_bgwPDFReal_ewPDFReal ha hb₁ hb₂ hθ0 hθ1 x y).tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg_nn j y)
      (hasSum_bgwPDFReal_ewPDFReal ha hb₁ hb₂ hθ0 hθ1 x y).summable
  simp_rw [hofReal]
  rw [lintegral_tsum fun j ↦ (by fun_prop : Measurable fun y ↦ ENNReal.ofReal (g j y)).aemeasurable]
  have hterm : ∀ j : ℕ, (∫⁻ y, ENNReal.ofReal (g j y)) =
      ENNReal.ofReal (((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
        ewPDFReal a ((j + 1 : ℝ) * b₁) 1 x) := by
    intro j
    have hc_nn : 0 ≤ ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
        ewPDFReal a ((j + 1 : ℝ) * b₁) 1 x :=
      mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (ewPDFReal_nonneg _ _ _ _)
    have hmul : ∀ y, ENNReal.ofReal (g j y) =
        ENNReal.ofReal (((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
          ewPDFReal a ((j + 1 : ℝ) * b₁) 1 x) *
          ENNReal.ofReal (ewPDFReal a ((j + 1 : ℝ) * b₂) 1 y) :=
      fun y ↦ ENNReal.ofReal_mul hc_nn
    simp_rw [hmul]
    rw [lintegral_const_mul _ (measurable_ewPDFReal _ _ _).ennreal_ofReal]
    have hjb₂ : 0 < (j + 1 : ℝ) * b₂ := mul_pos (Nat.cast_add_one_pos j) hb₂
    have hlin := lintegral_ewPDF_eq_one ha hjb₂ one_pos
    simp_rw [ewPDF_eq_ofReal] at hlin
    rw [hlin, mul_one]
  simp_rw [hterm]
  have hs := hasSum_sibuya_ewPDFReal ha hb₁ hθ0 x
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (ewPDFReal_nonneg _ _ _ _))
    hs.summable, hs.tsum_eq]

/-- Integrating `bgwPDFReal` over $y \in \mathbb{R}$ yields the first marginal density
`ewPDFReal a b₁ θ x`. -/
theorem integral_bgwPDFReal_right {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x : ℝ) :
    ∫ y, bgwPDFReal a b₁ b₂ θ x y = ewPDFReal a b₁ θ x := by
  have hlin := lintegral_bgwPDFReal_right_eq ha hb₁ hb₂ hθ0 hθ1 x
  have hmeas : AEStronglyMeasurable (fun y ↦ bgwPDFReal a b₁ b₂ θ x y) volume :=
    ((measurable_bgwPDFReal a b₁ b₂ θ).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ bgwPDFReal_nonneg a b₁ b₂ θ x y)
    hmeas, hlin, ENNReal.toReal_ofReal (ewPDFReal_nonneg a b₁ θ x)]

/-- Integrating `bgwPDFReal` over $x \in \mathbb{R}$ yields the second marginal density
`ewPDFReal a b₂ θ y`. -/
theorem integral_bgwPDFReal_left {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (y : ℝ) :
    ∫ x, bgwPDFReal a b₁ b₂ θ x y = ewPDFReal a b₂ θ y := by
  simp_rw [bgwPDFReal_swap a b₂ b₁ θ y]
  exact integral_bgwPDFReal_right ha hb₂ hb₁ hθ0 hθ1 y

/-- Unit total Lebesgue integral of `bgwPDF` over $\mathbb{R} \times \mathbb{R}$ at valid
parameters. -/
theorem lintegral_bgwPDF_eq_one {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∫⁻ p, bgwPDF a b₁ b₂ θ p ∂(volume.prod volume)) = 1 := by
  rw [lintegral_prod _ (measurable_bgwPDF a b₁ b₂ θ).aemeasurable]
  simp_rw [bgwPDF_def, lintegral_bgwPDFReal_right_eq ha hb₁ hb₂ hθ0 hθ1, ← ewPDF_eq_ofReal]
  exact lintegral_ewPDF_eq_one ha hb₁ hθ0

/-- Planar Bochner integrability of `bgwPDFReal` for all real parameters. -/
theorem integrable_bgwPDFReal (a b₁ b₂ θ : ℝ) :
    Integrable (Function.uncurry (bgwPDFReal a b₁ b₂ θ)) (volume.prod volume) := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
  · rcases hv with ⟨ha, hb₁, hb₂, hθ0, hθ1⟩
    refine ⟨(measurable_bgwPDFReal a b₁ b₂ θ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := Function.uncurry (bgwPDFReal a b₁ b₂ θ))
      (Filter.Eventually.of_forall fun p : ℝ × ℝ ↦ bgwPDFReal_nonneg a b₁ b₂ θ p.1 p.2)]
    change (∫⁻ p, bgwPDF a b₁ b₂ θ p ∂(volume.prod volume)) < ⊤
    rw [lintegral_bgwPDF_eq_one ha hb₁ hb₂ hθ0 hθ1]
    exact ENNReal.one_lt_top
  · have hzero : Function.uncurry (bgwPDFReal a b₁ b₂ θ) = 0 := by
      ext ⟨x, y⟩; exact bgwPDFReal_of_not_valid hv x y
    rw [hzero]; exact integrable_zero _ _ _

/-- Total planar integral of `bgwPDFReal` equals $1$ at valid parameters. -/
theorem integral_bgwPDFReal_eq_one {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∫ p, bgwPDFReal a b₁ b₂ θ p.1 p.2 ∂(volume.prod volume)) = 1 := by
  have hnn : ∀ᵐ p ∂(volume.prod volume), 0 ≤ Function.uncurry (bgwPDFReal a b₁ b₂ θ) p :=
    Filter.Eventually.of_forall fun p ↦ bgwPDFReal_nonneg a b₁ b₂ θ p.1 p.2
  change (∫ p, Function.uncurry (bgwPDFReal a b₁ b₂ θ) p ∂(volume.prod volume)) = 1
  rw [integral_eq_lintegral_of_nonneg_ae hnn (measurable_bgwPDFReal a b₁ b₂ θ).aestronglyMeasurable]
  change (∫⁻ p, bgwPDF a b₁ b₂ θ p ∂(volume.prod volume)).toReal = 1
  rw [lintegral_bgwPDF_eq_one ha hb₁ hb₂ hθ0 hθ1, ENNReal.toReal_one]

/-- `bgwMeasure a b₁ b₂ θ` is a probability measure whenever $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$. -/
theorem isProbabilityMeasure_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsProbabilityMeasure (bgwMeasure a b₁ b₂ θ) := by
  refine ⟨?_⟩
  rw [bgwMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_bgwPDF_eq_one ha hb₁ hb₂ hθ0 hθ1]

/-- `bgwMeasure` is finite for all parameter values. -/
instance instIsFiniteMeasureBgwMeasure (a b₁ b₂ θ : ℝ) :
    IsFiniteMeasure (bgwMeasure a b₁ b₂ θ) := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
  · rcases hv with ⟨ha, hb₁, hb₂, hθ0, hθ1⟩
    have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
    infer_instance
  · rw [bgwMeasure_of_not_valid hv]; infer_instance

/-- Coordinate projections on `bgwMeasure` satisfy `ProbabilityTheory.HasBivariatePDF` with joint
density `bgwPDFReal`. -/
theorem hasBivariatePDF_bgwMeasure (a b₁ b₂ θ : ℝ) :
    HasBivariatePDF Prod.fst Prod.snd (bgwMeasure a b₁ b₂ θ) (bgwPDFReal a b₁ b₂ θ) := by
  refine ⟨measurable_fst, measurable_snd, measurable_bgwPDFReal a b₁ b₂ θ,
    bgwPDFReal_nonneg a b₁ b₂ θ, ?_⟩
  rw [Measure.map_id', bgwMeasure_eq_volume_withDensity]

/-- First marginal measure of `bgwMeasure` at valid parameters is `ewMeasure a b₁ θ`. -/
theorem fst_bgwMeasure_eq_ewMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwMeasure a b₁ b₂ θ).fst = ewMeasure a b₁ θ := by
  rw [Measure.fst, (hasBivariatePDF_bgwMeasure a b₁ b₂ θ).map_fst_eq_withDensity, ewMeasure_def]
  congr 1; ext x; rw [integral_bgwPDFReal_right ha hb₁ hb₂ hθ0 hθ1 x, ewPDF_eq_ofReal]

/-- Second marginal measure of `bgwMeasure` at valid parameters is `ewMeasure a b₂ θ`. -/
theorem snd_bgwMeasure_eq_ewMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwMeasure a b₁ b₂ θ).snd = ewMeasure a b₂ θ := by
  rw [Measure.snd, (hasBivariatePDF_bgwMeasure a b₁ b₂ θ).map_snd_eq_withDensity, ewMeasure_def]
  congr 1; ext y; rw [integral_bgwPDFReal_left ha hb₁ hb₂ hθ0 hθ1 y, ewPDF_eq_ofReal]

/-- Atomless first marginal `NullSingletonClass` instance for `bgwMeasure`. -/
instance instNullSingletonClassFstBgwMeasure (a b₁ b₂ θ : ℝ) :
    NullSingletonClass (bgwMeasure a b₁ b₂ θ).fst := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
  · rcases hv with ⟨ha, hb₁, hb₂, hθ0, hθ1⟩
    rw [fst_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1]; infer_instance
  · rw [bgwMeasure_of_not_valid hv, Measure.fst, Measure.map_zero]
    exact ⟨fun _x ↦ rfl⟩

/-- Atomless second marginal `NullSingletonClass` instance for `bgwMeasure`. -/
instance instNullSingletonClassSndBgwMeasure (a b₁ b₂ θ : ℝ) :
    NullSingletonClass (bgwMeasure a b₁ b₂ θ).snd := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
  · rcases hv with ⟨ha, hb₁, hb₂, hθ0, hθ1⟩
    rw [snd_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1]; infer_instance
  · rw [bgwMeasure_of_not_valid hv, Measure.snd, Measure.map_zero]
    exact ⟨fun _y ↦ rfl⟩

private lemma ewMeasure_theta_one_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    ewMeasure a b 1 (Set.Ioi x) = ENNReal.ofReal (ewSurvival a b 1 x) := by
  have := isProbabilityMeasure_ewMeasure ha hb one_pos
  rw [← ofReal_measureReal, Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_def,
    survivalFun_ewMeasure_eq ha hb one_pos x]

/-- Exact identification of `ProbabilityTheory.jointSurvival (bgwMeasure a b₁ b₂ θ)` with
`bgwSurvival a b₁ b₂ θ` across all $(x, y) \in \mathbb{R}^2$. -/
theorem jointSurvival_bgwMeasure_eq {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x y : ℝ) :
    jointSurvival (bgwMeasure a b₁ b₂ θ) x y = bgwSurvival a b₁ b₂ θ x y := by
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  suffices hlin : bgwMeasure a b₁ b₂ θ (Set.Ioi x ×ˢ Set.Ioi y) =
      ENNReal.ofReal (bgwSurvival a b₁ b₂ θ x y) by
    rw [jointSurvival_def, measureReal_def, hlin,
      ENNReal.toReal_ofReal (bgwSurvival_pos hb₁ hb₂ hθ0 x y).le]
  rw [bgwMeasure_def, withDensity_apply _ (measurableSet_Ioi.prod measurableSet_Ioi)]
  let g : ℕ → ℝ × ℝ → ℝ := fun j p ↦
    ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
      ewPDFReal a ((j + 1 : ℝ) * b₁) 1 p.1 * ewPDFReal a ((j + 1 : ℝ) * b₂) 1 p.2
  have hg_nn : ∀ j p, 0 ≤ g j p := fun j p ↦
    mul_nonneg (mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (ewPDFReal_nonneg _ _ _ _))
      (ewPDFReal_nonneg _ _ _ _)
  have hofReal : ∀ p, bgwPDF a b₁ b₂ θ p = ∑' j, ENNReal.ofReal (g j p) := fun p ↦ by
    rw [bgwPDF_def, ← (hasSum_bgwPDFReal_ewPDFReal ha hb₁ hb₂ hθ0 hθ1 p.1 p.2).tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg_nn j p)
      (hasSum_bgwPDFReal_ewPDFReal ha hb₁ hb₂ hθ0 hθ1 p.1 p.2).summable
  simp_rw [hofReal]
  rw [lintegral_tsum fun j ↦ (by fun_prop : Measurable fun p ↦ ENNReal.ofReal (g j p)).aemeasurable]
  have hterm : ∀ j : ℕ,
      (∫⁻ p in Set.Ioi x ×ˢ Set.Ioi y, ENNReal.ofReal (g j p) ∂(volume.prod volume)) =
        ENNReal.ofReal (((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
          ewSurvival a ((j + 1 : ℝ) * b₁) 1 x * ewSurvival a ((j + 1 : ℝ) * b₂) 1 y) := by
    intro j
    have hjb₁ : 0 < (j + 1 : ℝ) * b₁ := mul_pos (Nat.cast_add_one_pos j) hb₁
    have hjb₂ : 0 < (j + 1 : ℝ) * b₂ := mul_pos (Nat.cast_add_one_pos j) hb₂
    have hsplit : ∀ p : ℝ × ℝ, ENNReal.ofReal (g j p) =
        ENNReal.ofReal ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
          (ewPDF a ((j + 1 : ℝ) * b₁) 1 p.1 * ewPDF a ((j + 1 : ℝ) * b₂) 1 p.2) := fun p ↦ by
      rw [ewPDF_eq_ofReal, ewPDF_eq_ofReal, ← ENNReal.ofReal_mul (ewPDFReal_nonneg _ _ _ _),
        ← ENNReal.ofReal_mul (sibuyaTermNonneg hθ0.le hθ1 j)]
      congr 1; ring
    simp_rw [hsplit]
    rw [← Measure.prod_restrict,
      lintegral_const_mul _ (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        ewPDF a ((j + 1 : ℝ) * b₁) 1 p.1 * ewPDF a ((j + 1 : ℝ) * b₂) 1 p.2),
      lintegral_prod_mul (measurable_ewPDF _ _ _).aemeasurable
        (measurable_ewPDF _ _ _).aemeasurable,
      ← withDensity_apply _ measurableSet_Ioi, ← ewMeasure_def,
      ← withDensity_apply _ measurableSet_Ioi, ← ewMeasure_def,
      ewMeasure_theta_one_Ioi ha hjb₁ x, ewMeasure_theta_one_Ioi ha hjb₂ y,
      ← ENNReal.ofReal_mul
        (by rw [← survivalFun_ewMeasure_eq ha hjb₁ one_pos x]; exact survivalFun_nonneg _ _),
      ← ENNReal.ofReal_mul (sibuyaTermNonneg hθ0.le hθ1 j)]
    congr 1; ring
  simp_rw [hterm]
  have hsum_surv : HasSum (fun j : ℕ ↦ ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
      ewSurvival a ((j + 1 : ℝ) * b₁) 1 x * ewSurvival a ((j + 1 : ℝ) * b₂) 1 y)
      (bgwSurvival a b₁ b₂ θ x y) := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · refine (hasSum_bgwSurvival ha hb₁ hb₂ hθ0 hx hy).congr_fun fun j ↦ ?_
        rw [ewSurvival_of_nonneg hx, ewSurvival_of_nonneg hy, Real.rpow_one, Real.rpow_one,
          sub_sub_cancel, sub_sub_cancel, mul_assoc, ← Real.exp_add, bgwZ_apply]
        congr 2; ring
      · rw [bgwSurvival_of_neg_right (not_le.mp hy),
          ← bgwSurvival_of_nonpos_right ha hθ0 le_rfl b₁ b₂ x]
        refine (hasSum_bgwSurvival ha hb₁ hb₂ hθ0 hx le_rfl).congr_fun fun j ↦ ?_
        rw [ewSurvival_of_nonneg hx, ewSurvival_of_neg (not_le.mp hy), Real.rpow_one,
          sub_sub_cancel, mul_one, bgwZ_apply, Real.zero_rpow ha.ne', mul_zero, add_zero]
        congr 2; ring
    · by_cases hy : 0 ≤ y
      · rw [bgwSurvival_of_neg_left (not_le.mp hx),
          ← bgwSurvival_of_nonpos_left ha hθ0 le_rfl b₁ b₂ y]
        refine (hasSum_bgwSurvival ha hb₁ hb₂ hθ0 le_rfl hy).congr_fun fun j ↦ ?_
        rw [ewSurvival_of_neg (not_le.mp hx), ewSurvival_of_nonneg hy, Real.rpow_one,
          sub_sub_cancel, mul_one, bgwZ_apply, Real.zero_rpow ha.ne', mul_zero, zero_add]
        congr 2; ring
      · rw [bgwSurvival_of_neg_neg (not_le.mp hx) (not_le.mp hy)]
        refine (hasSum_sibuyaTerm_one hθ0).congr_fun fun j ↦ ?_
        rw [ewSurvival_of_neg (not_le.mp hx), ewSurvival_of_neg (not_le.mp hy), mul_one, mul_one]
  have hnn_surv : ∀ j : ℕ, 0 ≤ ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
      ewSurvival a ((j + 1 : ℝ) * b₁) 1 x * ewSurvival a ((j + 1 : ℝ) * b₂) 1 y := by
    intro j
    have hjb₁ : 0 < (j + 1 : ℝ) * b₁ := mul_pos (Nat.cast_add_one_pos j) hb₁
    have hjb₂ : 0 < (j + 1 : ℝ) * b₂ := mul_pos (Nat.cast_add_one_pos j) hb₂
    exact mul_nonneg (mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j)
      (by rw [← survivalFun_ewMeasure_eq ha hjb₁ one_pos x]; exact survivalFun_nonneg _ _))
      (by rw [← survivalFun_ewMeasure_eq ha hjb₂ one_pos y]; exact survivalFun_nonneg _ _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn_surv hsum_surv.summable, hsum_surv.tsum_eq]

/-- Exact identification of `ProbabilityTheory.jointCdf (bgwMeasure a b₁ b₂ θ)` with
`bgwCDF a b₁ b₂ θ` across all $(x, y) \in \mathbb{R}^2$. -/
theorem jointCdf_bgwMeasure_eq {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x y : ℝ) :
    jointCdf (bgwMeasure a b₁ b₂ θ) x y = bgwCDF a b₁ b₂ θ x y := by
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  have hs := jointSurvival_eq (bgwMeasure a b₁ b₂ θ) x y
  rw [jointSurvival_bgwMeasure_eq ha hb₁ hb₂ hθ0 hθ1 x y,
    fst_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1,
    snd_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1,
    cdf_ewMeasure_eq ha hb₁ hθ0 x, cdf_ewMeasure_eq ha hb₂ hθ0 y, bgwSurvival_def] at hs
  linarith

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability transfer for `bgwMeasure` to product Lebesgue measure. -/
theorem integrable_bgwMeasure_iff (a b₁ b₂ θ : ℝ) {g : ℝ × ℝ → E} :
    Integrable g (bgwMeasure a b₁ b₂ θ) ↔
      Integrable (fun p ↦ bgwPDFReal a b₁ b₂ θ p.1 p.2 • g p) (volume.prod volume) := by
  rw [bgwMeasure_eq_prod_withDensity]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_bgwPDFReal a b₁ b₂ θ).aemeasurable
    (Filter.Eventually.of_forall fun p ↦ bgwPDFReal_nonneg a b₁ b₂ θ p.1 p.2)

/-- Bochner integral transfer for `bgwMeasure` to product Lebesgue measure. -/
theorem integral_bgwMeasure_eq (a b₁ b₂ θ : ℝ) (g : ℝ × ℝ → E) :
    ∫ p, g p ∂bgwMeasure a b₁ b₂ θ =
      ∫ p, bgwPDFReal a b₁ b₂ θ p.1 p.2 • g p ∂(volume.prod volume) := by
  rw [bgwMeasure_eq_prod_withDensity]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_bgwPDFReal a b₁ b₂ θ).aemeasurable
    (Filter.Eventually.of_forall fun p ↦ bgwPDFReal_nonneg a b₁ b₂ θ p.1 p.2) g

end Transfer

/-- Coordinate swap pushforward of `bgwMeasure` swaps rate parameters $b_1$ and $b_2$. -/
theorem bgwMeasure_swap (a b₁ b₂ θ : ℝ) :
    (bgwMeasure a b₁ b₂ θ).map Prod.swap = bgwMeasure a b₂ b₁ θ := by
  have h := (hasBivariatePDF_bgwMeasure a b₁ b₂ θ).swap
  have hmap : Measure.map (fun p : ℝ × ℝ ↦ (p.2, p.1)) (bgwMeasure a b₁ b₂ θ) =
      (bgwMeasure a b₁ b₂ θ).map Prod.swap := rfl
  rw [← hmap, h.map_eq_withDensity, bgwMeasure_eq_volume_withDensity]
  congr 1; ext ⟨x, y⟩; rw [bgwPDFReal_swap]

end Papers.arxiv_2107_11998

end
