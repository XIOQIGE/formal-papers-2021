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

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2107_11998.Defs

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Bivariate Generalized Weibull Distribution: Conditional Distribution and Regression

Formalizes the conditional density, conditional cumulative distribution and survival functions,
regular conditional distribution kernel, disintegration, and conditional expectation (regression
function) from Section 3 and the Appendix of Pathak, Arshad, Azhad, Khetan, and Pandey, *"A Novel
Bivariate Generalized Weibull Distribution with Properties and Applications"*
(`arXiv:2107.11998v1`) under standard Lean axioms:

* **Conditional density, CDF, survival, and regular conditional kernel**:
  `bgwCondPDFReal`, quotient and factorization identities `bgwCondPDFReal_eq_div` and
  `bgwPDFReal_eq_ewPDFReal_mul_bgwCondPDFReal`, Sibuya--Weibull mixture expansion, unit integral,
  `bgwCondSurvival`, `bgwCondCDF`, conditional tail/cumulative integral identities, boundary and
  integrated survival identities, Markov kernel `bgwCondKernel`, disintegration
  `compProd_fst_bgwCondKernel`, and `ProbabilityTheory.condDistrib` identification
  `condDistrib_bgwMeasure`.
* **Regression function and BGE specialization**:
  conditional first-moment integrability and Sibuya series formula `integral_id_bgwCondKernel`,
  almost-everywhere `MeasureTheory.condExp` identifications
  `condExp_snd_bgwMeasure_ae_eq_integral_bgwCondKernel` and `condExp_snd_bgwMeasure_ae_eq_tsum`,
  closed-form $a = 1$ bivariate generalized exponential specialization
  `integral_id_bgwCondKernel_one`, and an intended-domain witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11998

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### 1. Conditional density and Sibuya--Weibull mixture expansion -/

/-- Conditional Lebesgue density $f(y \mid x)$ of $Y$ given $X = x$ for
$\mathrm{BGW}(a, b_1, b_2, \theta)$: equals
$$\frac{a b_2 y^{a-1} e^{-b_2 y^a} (1 - e^{-Z(x, y)})^{\theta - 2} (1 - \theta e^{-Z(x, y)})}
  {(1 - e^{-b_1 x^a})^{\theta - 1}}$$
for $a, b_1, b_2 > 0$, $0 < \theta \le 1$, and $x, y > 0$, and $0$ otherwise. -/
def bgwCondPDFReal (a b₁ b₂ θ x y : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x ∧ 0 < y then
    (a * b₂ * y ^ (a - 1) * Real.exp (-b₂ * y ^ a) *
      (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) *
      (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y))) /
      (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1)
  else 0

/-- Definitional expansion of `bgwCondPDFReal`. -/
theorem bgwCondPDFReal_def (a b₁ b₂ θ x y : ℝ) :
    bgwCondPDFReal a b₁ b₂ θ x y =
      if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x ∧ 0 < y then
        (a * b₂ * y ^ (a - 1) * Real.exp (-b₂ * y ^ a) *
          (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) *
          (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y))) /
          (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1)
      else 0 := by rfl

/-- Evaluation of `bgwCondPDFReal` on $(0, \infty)^2$ at valid parameters. -/
@[simp, grind =]
theorem bgwCondPDFReal_of_pos {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    bgwCondPDFReal a b₁ b₂ θ x y =
      (a * b₂ * y ^ (a - 1) * Real.exp (-b₂ * y ^ a) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 2) *
        (1 - θ * Real.exp (-bgwZ a b₁ b₂ x y))) /
        (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1) := by
  simp [bgwCondPDFReal_def, ha, hb₁, hb₂, hθ0, hθ1, hx, hy]

/-- `bgwCondPDFReal` vanishes when $x \le 0$. -/
@[simp, grind =]
theorem bgwCondPDFReal_of_nonpos_left {x : ℝ} (hx : x ≤ 0) (a b₁ b₂ θ y : ℝ) :
    bgwCondPDFReal a b₁ b₂ θ x y = 0 := by simp [bgwCondPDFReal_def, not_lt.mpr hx]

/-- `bgwCondPDFReal` vanishes when $y \le 0$. -/
@[simp, grind =]
theorem bgwCondPDFReal_of_nonpos_right {y : ℝ} (hy : y ≤ 0) (a b₁ b₂ θ x : ℝ) :
    bgwCondPDFReal a b₁ b₂ θ x y = 0 := by simp [bgwCondPDFReal_def, not_lt.mpr hy]

/-- `bgwCondPDFReal` vanishes outside the admissible parameter domain. -/
theorem bgwCondPDFReal_of_not_valid {a b₁ b₂ θ : ℝ}
    (h : ¬ (0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1)) (x y : ℝ) :
    bgwCondPDFReal a b₁ b₂ θ x y = 0 := by
  rw [bgwCondPDFReal_def, ite_eq_right_iff.mpr]
  exact fun hv ↦ False.elim (h ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1⟩)

/-- Product factorization of the joint density into marginal density times conditional density
across all real parameters and coordinates. -/
theorem bgwPDFReal_eq_ewPDFReal_mul_bgwCondPDFReal (a b₁ b₂ θ x y : ℝ) :
    bgwPDFReal a b₁ b₂ θ x y = ewPDFReal a b₁ θ x * bgwCondPDFReal a b₁ b₂ θ x y := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
  · rcases hv with ⟨ha, hb₁, hb₂, hθ0, hθ1⟩
    by_cases hx : 0 < x
    · by_cases hy : 0 < y
      · rw [bgwPDFReal_of_pos ha hb₁ hb₂ hθ0 hθ1 hx hy, ewPDFReal_of_pos ha hb₁ hθ0 hx,
          bgwCondPDFReal_of_pos ha hb₁ hb₂ hθ0 hθ1 hx hy]
        have hbx : 0 < b₁ * x ^ a := mul_pos hb₁ (Real.rpow_pos_of_pos hx a)
        have h1e_pos : 0 < 1 - Real.exp (-b₁ * x ^ a) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
        have hden_ne : (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1) ≠ 0 :=
          (Real.rpow_pos_of_pos h1e_pos (θ - 1)).ne'
        have hexp : Real.exp (-b₁ * x ^ a) * Real.exp (-b₂ * y ^ a) =
            Real.exp (-bgwZ a b₁ b₂ x y) := by
          rw [← Real.exp_add, bgwZ_apply]; congr 1; ring
        rw [mul_assoc (θ * a * b₁ * x ^ (a - 1) * Real.exp (-b₁ * x ^ a)),
          mul_div_cancel₀ _ hden_ne, ← hexp]
        ring
      · rw [bgwPDFReal_of_nonpos_right (not_lt.mp hy),
          bgwCondPDFReal_of_nonpos_right (not_lt.mp hy), mul_zero]
    · rw [bgwPDFReal_of_nonpos_left (not_lt.mp hx),
        bgwCondPDFReal_of_nonpos_left (not_lt.mp hx), mul_zero]
  · rw [bgwPDFReal_of_not_valid hv, bgwCondPDFReal_of_not_valid hv, mul_zero]

/-- Conditional density identity $f(y \mid x) = f(x, y) / f_X(x)$ for $x > 0$ at positive shape,
first rate, and dependence parameters. -/
theorem bgwCondPDFReal_eq_div {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hθ0 : 0 < θ)
    (hx : 0 < x) (y : ℝ) :
    bgwCondPDFReal a b₁ b₂ θ x y = bgwPDFReal a b₁ b₂ θ x y / ewPDFReal a b₁ θ x := by
  have hfx : 0 < ewPDFReal a b₁ θ x := (ewPDFReal_pos_iff ha hb₁ hθ0).mpr hx
  rw [bgwPDFReal_eq_ewPDFReal_mul_bgwCondPDFReal, mul_div_cancel_left₀ _ hfx.ne']

/-- Pointwise nonnegativity of `bgwCondPDFReal` for all real parameters and coordinates. -/
theorem bgwCondPDFReal_nonneg (a b₁ b₂ θ x y : ℝ) : 0 ≤ bgwCondPDFReal a b₁ b₂ θ x y := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
  · rcases hv with ⟨ha, hb₁, _hb₂, hθ0, _hθ1⟩
    by_cases hx : 0 < x
    · rw [bgwCondPDFReal_eq_div ha hb₁ hθ0 hx y]
      exact div_nonneg (bgwPDFReal_nonneg a b₁ b₂ θ x y) (ewPDFReal_nonneg a b₁ θ x)
    · rw [bgwCondPDFReal_of_nonpos_left (not_lt.mp hx)]
  · rw [bgwCondPDFReal_of_not_valid hv]

/-- Strict positivity characterization of `bgwCondPDFReal` for $x > 0$ at valid parameters. -/
theorem bgwCondPDFReal_pos_iff {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) :
    0 < bgwCondPDFReal a b₁ b₂ θ x y ↔ 0 < y := by
  rw [bgwCondPDFReal_eq_div ha hb₁ hθ0 hx y,
    div_pos_iff_of_pos_right ((ewPDFReal_pos_iff ha hb₁ hθ0).mpr hx),
    bgwPDFReal_pos_iff ha hb₁ hb₂ hθ0 hθ1, and_iff_right hx]

/-- Joint Borel measurability of `Function.uncurry (bgwCondPDFReal a b₁ b₂ θ)`. -/
@[fun_prop]
theorem measurable_bgwCondPDFReal (a b₁ b₂ θ : ℝ) :
    Measurable (Function.uncurry (bgwCondPDFReal a b₁ b₂ θ)) := by
  have heq : Function.uncurry (bgwCondPDFReal a b₁ b₂ θ) = fun p : ℝ × ℝ ↦
      if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < p.1 ∧ 0 < p.2 then
        (a * b₂ * p.2 ^ (a - 1) * Real.exp (-b₂ * p.2 ^ a) *
          (1 - Real.exp (-(b₁ * p.1 ^ a + b₂ * p.2 ^ a))) ^ (θ - 2) *
          (1 - θ * Real.exp (-(b₁ * p.1 ^ a + b₂ * p.2 ^ a)))) /
          (1 - Real.exp (-b₁ * p.1 ^ a)) ^ (θ - 1)
      else 0 := by
    ext ⟨x, y⟩; simp only [Function.uncurry_apply_pair, bgwCondPDFReal_def, bgwZ_apply]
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

/-- Fiberwise Borel measurability of `y ↦ bgwCondPDFReal a b₁ b₂ θ x y`. -/
@[fun_prop]
theorem measurable_bgwCondPDFReal_right (a b₁ b₂ θ x : ℝ) :
    Measurable (bgwCondPDFReal a b₁ b₂ θ x) :=
  (measurable_bgwCondPDFReal a b₁ b₂ θ).comp (measurable_const.prodMk measurable_id)

/-- Nonnegative Sibuya-weighted Weibull mixture series expansion of `bgwCondPDFReal` for $x > 0$
across all $y \in \mathbb{R}$. -/
theorem hasSum_bgwCondPDFReal_ewPDFReal {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (y : ℝ) :
    HasSum
      (fun j : ℕ ↦
        (((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) * ewPDFReal a ((j + 1 : ℝ) * b₁) 1 x /
          ewPDFReal a b₁ θ x) * ewPDFReal a ((j + 1 : ℝ) * b₂) 1 y)
      (bgwCondPDFReal a b₁ b₂ θ x y) := by
  rw [bgwCondPDFReal_eq_div ha hb₁ hθ0 hx y]
  refine ((hasSum_bgwPDFReal_ewPDFReal ha hb₁ hb₂ hθ0 hθ1 x y).div_const
    (ewPDFReal a b₁ θ x)).congr_fun fun j ↦ ?_
  ring

private lemma integrable_bgwPDFReal_right_all (a b₁ b₂ θ x : ℝ) :
    Integrable (bgwPDFReal a b₁ b₂ θ x) volume := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
  · rcases hv with ⟨ha, hb₁, hb₂, hθ0, hθ1⟩
    by_cases hx : 0 < x
    · by_contra hni
      have h0 : ∫ y, bgwPDFReal a b₁ b₂ θ x y = 0 := integral_undef hni
      rw [integral_bgwPDFReal_right ha hb₁ hb₂ hθ0 hθ1 x] at h0
      exact ((ewPDFReal_pos_iff ha hb₁ hθ0).mpr hx).ne' h0
    · have hzero : bgwPDFReal a b₁ b₂ θ x = 0 := by
        ext y; exact bgwPDFReal_of_nonpos_left (not_lt.mp hx) a b₁ b₂ θ y
      rw [hzero]; exact integrable_zero _ _ _
  · have hzero : bgwPDFReal a b₁ b₂ θ x = 0 := by
      ext y; exact bgwPDFReal_of_not_valid hv x y
    rw [hzero]; exact integrable_zero _ _ _

/-- Fiberwise Lebesgue integrability of `bgwCondPDFReal a b₁ b₂ θ x` for all real parameters and
coordinates $x$. -/
theorem integrable_bgwCondPDFReal (a b₁ b₂ θ x : ℝ) :
    Integrable (bgwCondPDFReal a b₁ b₂ θ x) volume := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
  · rcases hv with ⟨ha, hb₁, _hb₂, hθ0, _hθ1⟩
    by_cases hx : 0 < x
    · have heq : bgwCondPDFReal a b₁ b₂ θ x =
          fun y ↦ bgwPDFReal a b₁ b₂ θ x y / ewPDFReal a b₁ θ x := by
        ext y; exact bgwCondPDFReal_eq_div ha hb₁ hθ0 hx y
      rw [heq]
      exact (integrable_bgwPDFReal_right_all a b₁ b₂ θ x).div_const (ewPDFReal a b₁ θ x)
    · have hzero : bgwCondPDFReal a b₁ b₂ θ x = 0 := by
        ext y; exact bgwCondPDFReal_of_nonpos_left (not_lt.mp hx) a b₁ b₂ θ y
      rw [hzero]; exact integrable_zero _ _ _
  · have hzero : bgwCondPDFReal a b₁ b₂ θ x = 0 := by
      ext y; exact bgwCondPDFReal_of_not_valid hv x y
    rw [hzero]; exact integrable_zero _ _ _

/-- Unit normalization $\int_{\mathbb{R}} f(y \mid x)\,\mathrm{d}y = 1$ of `bgwCondPDFReal` for
$x > 0$ at valid parameters. -/
theorem integral_bgwCondPDFReal_eq_one {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) :
    ∫ y, bgwCondPDFReal a b₁ b₂ θ x y = 1 := by
  simp_rw [bgwCondPDFReal_eq_div ha hb₁ hθ0 hx]
  rw [integral_div, integral_bgwPDFReal_right ha hb₁ hb₂ hθ0 hθ1 x,
    div_self ((ewPDFReal_pos_iff ha hb₁ hθ0).mpr hx).ne']

/-- Unit extended-nonnegative Lebesgue integral of `bgwCondPDFReal` for $x > 0$ at valid
parameters. -/
theorem lintegral_bgwCondPDFReal_eq_one {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) :
    ∫⁻ y, ENNReal.ofReal (bgwCondPDFReal a b₁ b₂ θ x y) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bgwCondPDFReal a b₁ b₂ θ x)
    (Filter.Eventually.of_forall (bgwCondPDFReal_nonneg a b₁ b₂ θ x)),
    integral_bgwCondPDFReal_eq_one ha hb₁ hb₂ hθ0 hθ1 hx, ENNReal.ofReal_one]

/-! ### 2. Conditional survival, conditional CDF, and regular conditional kernel -/

/-- Conditional survival function $S(y \mid x) = \mathbb{P}(Y > y \mid X = x)$ of
$\mathrm{BGW}(a, b_1, b_2, \theta)$: equals $1$ for $y < 0$, equals
$$\frac{e^{-b_2 y^a} (1 - e^{-Z(x, y)})^{\theta - 1}}{(1 - e^{-b_1 x^a})^{\theta - 1}}$$
for $x > 0$ and $y \ge 0$, and $0$ for $x \le 0$ and $y \ge 0$. -/
def bgwCondSurvival (a b₁ b₂ θ x y : ℝ) : ℝ :=
  if y < 0 then 1
  else if 0 < x then
    Real.exp (-b₂ * y ^ a) * (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) /
      (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1)
  else 0

/-- Definitional expansion of `bgwCondSurvival`. -/
theorem bgwCondSurvival_def (a b₁ b₂ θ x y : ℝ) :
    bgwCondSurvival a b₁ b₂ θ x y =
      if y < 0 then 1
      else if 0 < x then
        Real.exp (-b₂ * y ^ a) * (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) /
          (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1)
      else 0 := by rfl

/-- Evaluation of `bgwCondSurvival` for $x > 0$ and $y \ge 0$. -/
@[simp, grind =]
theorem bgwCondSurvival_of_pos_of_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (a b₁ b₂ θ : ℝ) :
    bgwCondSurvival a b₁ b₂ θ x y =
      Real.exp (-b₂ * y ^ a) * (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) /
        (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1) := by
  simp [bgwCondSurvival_def, not_lt.mpr hy, hx]

/-- `bgwCondSurvival` equals $1$ when $y < 0$. -/
@[simp, grind =]
theorem bgwCondSurvival_of_neg {y : ℝ} (hy : y < 0) (a b₁ b₂ θ x : ℝ) :
    bgwCondSurvival a b₁ b₂ θ x y = 1 := by simp [bgwCondSurvival_def, hy]

/-- `bgwCondSurvival` vanishes when $x \le 0$ and $y \ge 0$. -/
@[simp, grind =]
theorem bgwCondSurvival_of_nonpos_of_nonneg {x y : ℝ} (hx : x ≤ 0) (hy : 0 ≤ y) (a b₁ b₂ θ : ℝ) :
    bgwCondSurvival a b₁ b₂ θ x y = 0 := by
  simp [bgwCondSurvival_def, not_lt.mpr hy, not_lt.mpr hx]

/-- Conditional cumulative distribution function $F(y \mid x) = \mathbb{P}(Y \le y \mid X = x)$ of
$\mathrm{BGW}(a, b_1, b_2, \theta)$. -/
def bgwCondCDF (a b₁ b₂ θ x y : ℝ) : ℝ :=
  1 - bgwCondSurvival a b₁ b₂ θ x y

/-- Definitional expansion of `bgwCondCDF`. -/
theorem bgwCondCDF_def (a b₁ b₂ θ x y : ℝ) :
    bgwCondCDF a b₁ b₂ θ x y = 1 - bgwCondSurvival a b₁ b₂ θ x y := by rfl

/-- Evaluation of `bgwCondCDF` for $x > 0$ and $y \ge 0$. -/
@[simp, grind =]
theorem bgwCondCDF_of_pos_of_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (a b₁ b₂ θ : ℝ) :
    bgwCondCDF a b₁ b₂ θ x y =
      1 - Real.exp (-b₂ * y ^ a) * (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) /
        (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1) := by
  rw [bgwCondCDF_def, bgwCondSurvival_of_pos_of_nonneg hx hy]

/-- `bgwCondCDF` vanishes when $y < 0$. -/
@[simp, grind =]
theorem bgwCondCDF_of_neg {y : ℝ} (hy : y < 0) (a b₁ b₂ θ x : ℝ) :
    bgwCondCDF a b₁ b₂ θ x y = 0 := by rw [bgwCondCDF_def, bgwCondSurvival_of_neg hy, sub_self]

/-- Boundary identity multiplying marginal density `ewPDFReal` by `bgwCondSurvival` for $x > 0$
and $y \ge 0$. -/
theorem ewPDFReal_mul_bgwCondSurvival {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hθ : 0 < θ) (hx : 0 < x) (hy : 0 ≤ y) :
    ewPDFReal a b₁ θ x * bgwCondSurvival a b₁ b₂ θ x y =
      θ * a * b₁ * x ^ (a - 1) * Real.exp (-bgwZ a b₁ b₂ x y) *
        (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) := by
  rw [ewPDFReal_of_pos ha hb₁ hθ hx, bgwCondSurvival_of_pos_of_nonneg hx hy]
  have hbx : 0 < b₁ * x ^ a := mul_pos hb₁ (Real.rpow_pos_of_pos hx a)
  have h1e_pos : 0 < 1 - Real.exp (-b₁ * x ^ a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden_ne : (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos h1e_pos (θ - 1)).ne'
  have hexp : Real.exp (-b₁ * x ^ a) * Real.exp (-b₂ * y ^ a) =
      Real.exp (-bgwZ a b₁ b₂ x y) := by
    rw [← Real.exp_add, bgwZ_apply]; congr 1; ring
  rw [mul_assoc (θ * a * b₁ * x ^ (a - 1) * Real.exp (-b₁ * x ^ a)),
    mul_div_cancel₀ _ hden_ne, ← hexp]
  ring

/-- Bounds $0 \le S(y \mid x) \le 1$ on `bgwCondSurvival` at valid parameters. -/
theorem bgwCondSurvival_mem_Icc {a b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ1 : θ ≤ 1)
    (x y : ℝ) :
    bgwCondSurvival a b₁ b₂ θ x y ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hy : y < 0
  · rw [bgwCondSurvival_of_neg hy]; exact ⟨zero_le_one, le_rfl⟩
  · have hy_nn : 0 ≤ y := not_lt.mp hy
    by_cases hx : 0 < x
    · rw [bgwCondSurvival_of_pos_of_nonneg hx hy_nn]
      have hbx : 0 < b₁ * x ^ a := mul_pos hb₁ (Real.rpow_pos_of_pos hx a)
      have hby : 0 ≤ b₂ * y ^ a := mul_nonneg hb₂.le (Real.rpow_nonneg hy_nn a)
      have hz_ge : b₁ * x ^ a ≤ bgwZ a b₁ b₂ x y := by rw [bgwZ_apply]; linarith
      have hu_pos : 0 < 1 - Real.exp (-b₁ * x ^ a) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hu_le : 1 - Real.exp (-b₁ * x ^ a) ≤ 1 - Real.exp (-bgwZ a b₁ b₂ x y) := by
        linarith [Real.exp_le_exp.mpr (show -bgwZ a b₁ b₂ x y ≤ -b₁ * x ^ a by linarith)]
      have hv_pos : 0 < 1 - Real.exp (-bgwZ a b₁ b₂ x y) := hu_pos.trans_le hu_le
      refine ⟨by positivity, ?_⟩
      have hrpow_le : (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) ≤
          (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1) := by
        rw [show θ - 1 = -(1 - θ) by ring, Real.rpow_neg hv_pos.le, Real.rpow_neg hu_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos (1 - θ))
          (Real.rpow_le_rpow hu_pos.le hu_le (sub_nonneg.mpr hθ1))
      have hdiv_le : (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) /
          (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1) ≤ 1 :=
        (div_le_one (Real.rpow_pos_of_pos hu_pos (θ - 1))).mpr hrpow_le
      have hexp_le : Real.exp (-b₂ * y ^ a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [mul_div_assoc]
      exact (mul_le_mul hexp_le hdiv_le (by positivity) zero_le_one).trans_eq (one_mul 1)
    · rw [bgwCondSurvival_of_nonpos_of_nonneg (not_lt.mp hx) hy_nn]
      exact ⟨le_rfl, zero_le_one⟩

private lemma hasDerivAt_bgwCondCDF {a b₁ b₂ θ x y : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (bgwCondCDF a b₁ b₂ θ x) (bgwCondPDFReal a b₁ b₂ θ x y) y := by
  have hfx_pos : 0 < ewPDFReal a b₁ θ x := (ewPDFReal_pos_iff ha hb₁ hθ0).mpr hx
  have hd := (hasDerivAt_deriv_bgwCDF ha hb₁ hb₂ hθ0 hθ1 hx hy).div_const (ewPDFReal a b₁ θ x)
  have heq : bgwCondCDF a b₁ b₂ θ x =ᶠ[𝓝 y]
      fun v : ℝ ↦ deriv (fun u ↦ bgwCDF a b₁ b₂ θ u v) x / ewPDFReal a b₁ θ x := by
    filter_upwards [eventually_gt_nhds hy] with v hv
    rw [(hasDerivAt_bgwCDF_left ha hb₁ hb₂ hθ0 hx hv).deriv,
      ← ewPDFReal_mul_bgwCondSurvival ha hb₁ hθ0 hx hv.le, bgwCondCDF_def]
    field_simp [hfx_pos.ne']
  exact (hd.congr_of_eventuallyEq heq).congr_deriv
    (bgwCondPDFReal_eq_div ha hb₁ hθ0 hx y).symm

private lemma tendsto_bgwCondCDF_atTop {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₂ : 0 < b₂)
    (hx : 0 < x) :
    Tendsto (bgwCondCDF a b₁ b₂ θ x) atTop (𝓝 1) := by
  have hpow : Tendsto (fun y : ℝ ↦ b₂ * y ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).const_mul_atTop hb₂
  have hneg_pow : Tendsto (fun y : ℝ ↦ -b₂ * y ^ a) atTop atBot := by
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hpow
  have hexp_y : Tendsto (fun y : ℝ ↦ Real.exp (-b₂ * y ^ a)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg_pow
  have hexp_z : Tendsto (fun y : ℝ ↦ Real.exp (-bgwZ a b₁ b₂ x y)) atTop (𝓝 0) := by
    have hz : Tendsto (fun y : ℝ ↦ bgwZ a b₁ b₂ x y) atTop atTop := by
      simp_rw [bgwZ_apply]; exact tendsto_const_nhds.add_atTop hpow
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hz)
  have h1z : Tendsto (fun y : ℝ ↦ (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1)) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun u : ℝ ↦ u ^ (θ - 1)) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    have hsub : Tendsto (fun y : ℝ ↦ 1 - Real.exp (-bgwZ a b₁ b₂ x y)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_z
    simpa [Function.comp_def] using hc.tendsto.comp hsub
  have hsurv : Tendsto (fun y : ℝ ↦
      Real.exp (-b₂ * y ^ a) * (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) /
        (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1)) atTop (𝓝 0) := by
    simpa using (hexp_y.mul h1z).div_const ((1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1))
  have hcdf : Tendsto (fun y : ℝ ↦
      1 - Real.exp (-b₂ * y ^ a) * (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ (θ - 1) /
        (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hsurv
  refine hcdf.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  exact (bgwCondCDF_of_pos_of_nonneg hx hy a b₁ b₂ θ).symm

/-- Conditional survival integral identity $\int_y^\infty f(t \mid x)\,\mathrm{d}t = S(y \mid x)$
for $x > 0$ at valid parameters across all $y \in \mathbb{R}$. -/
theorem integral_Ioi_bgwCondPDFReal {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (y : ℝ) :
    ∫ t in Set.Ioi y, bgwCondPDFReal a b₁ b₂ θ x t = bgwCondSurvival a b₁ b₂ θ x y := by
  by_cases hy : 0 ≤ y
  · have hcont : ContinuousWithinAt (bgwCondCDF a b₁ b₂ θ x) (Set.Ici y) y := by
      let g : ℝ → ℝ := fun t ↦
        1 - Real.exp (-b₂ * t ^ a) * (1 - Real.exp (-(b₁ * x ^ a + b₂ * t ^ a))) ^ (θ - 1) /
          (1 - Real.exp (-b₁ * x ^ a)) ^ (θ - 1)
      have hz_pos : 0 < 1 - Real.exp (-(b₁ * x ^ a + b₂ * y ^ a)) := by
        have hpos : 0 < b₁ * x ^ a + b₂ * y ^ a :=
          add_pos_of_pos_of_nonneg (mul_pos hb₁ (Real.rpow_pos_of_pos hx a))
            (mul_nonneg hb₂.le (Real.rpow_nonneg hy a))
        exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))
      have hg_cont : ContinuousAt g y := by
        have hrpow : ContinuousAt (fun t : ℝ ↦ t ^ a) y :=
          (Real.continuous_rpow_const ha.le).continuousAt
        have hexp1 : ContinuousAt (fun t : ℝ ↦ Real.exp (-b₂ * t ^ a)) y :=
          Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hrpow)
        have hbase : ContinuousAt (fun t : ℝ ↦ 1 - Real.exp (-(b₁ * x ^ a + b₂ * t ^ a))) y :=
          continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
            (continuousAt_const.add (continuousAt_const.mul hrpow)).neg)
        have hrpow2 : ContinuousAt
            (fun t : ℝ ↦ (1 - Real.exp (-(b₁ * x ^ a + b₂ * t ^ a))) ^ (θ - 1)) y :=
          hbase.rpow_const (Or.inl hz_pos.ne')
        exact continuousAt_const.sub ((hexp1.mul hrpow2).div_const _)
      refine hg_cont.continuousWithinAt.congr (fun t ht ↦ ?_) ?_
      · rw [bgwCondCDF_of_pos_of_nonneg hx (hy.trans ht), bgwZ_apply]
      · rw [bgwCondCDF_of_pos_of_nonneg hx hy, bgwZ_apply]
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont
      (fun t ht ↦ hasDerivAt_bgwCondCDF ha hb₁ hb₂ hθ0 hθ1 hx (hy.trans_lt ht))
      (fun t _ht ↦ bgwCondPDFReal_nonneg a b₁ b₂ θ x t)
      (tendsto_bgwCondCDF_atTop ha hb₂ hx)
    rw [hint, bgwCondCDF_def]; ring
  · have hy_lt : y < 0 := not_le.mp hy
    have hIic : ∫ t in Set.Iic y, bgwCondPDFReal a b₁ b₂ θ x t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        bgwCondPDFReal_of_nonpos_right (ht.trans hy_lt.le) a b₁ b₂ θ x
    have hcompl := integral_add_compl (s := Set.Iic y) measurableSet_Iic
      (integrable_bgwCondPDFReal a b₁ b₂ θ x)
    rw [compl_Iic, hIic, zero_add, integral_bgwCondPDFReal_eq_one ha hb₁ hb₂ hθ0 hθ1 hx] at hcompl
    rw [hcompl, bgwCondSurvival_of_neg hy_lt]

/-- Conditional cumulative distribution integral identity
$\int_{-\infty}^y f(t \mid x)\,\mathrm{d}t = F(y \mid x)$ for $x > 0$ at valid parameters across
all $y \in \mathbb{R}$. -/
theorem integral_Iic_bgwCondPDFReal {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (y : ℝ) :
    ∫ t in Set.Iic y, bgwCondPDFReal a b₁ b₂ θ x t = bgwCondCDF a b₁ b₂ θ x y := by
  have hcompl := integral_add_compl (s := Set.Iic y) measurableSet_Iic
    (integrable_bgwCondPDFReal a b₁ b₂ θ x)
  rw [compl_Iic, integral_Ioi_bgwCondPDFReal ha hb₁ hb₂ hθ0 hθ1 hx y,
    integral_bgwCondPDFReal_eq_one ha hb₁ hb₂ hθ0 hθ1 hx] at hcompl
  rw [bgwCondCDF_def]; linarith

/-- Joint measurability of `Function.uncurry (bgwCondSurvival a b₁ b₂ θ)`. -/
@[fun_prop]
theorem measurable_bgwCondSurvival (a b₁ b₂ θ : ℝ) :
    Measurable (Function.uncurry (bgwCondSurvival a b₁ b₂ θ)) := by
  have heq : Function.uncurry (bgwCondSurvival a b₁ b₂ θ) = fun p : ℝ × ℝ ↦
      if p.2 < 0 then 1
      else if 0 < p.1 then
        Real.exp (-b₂ * p.2 ^ a) *
          (1 - Real.exp (-(b₁ * p.1 ^ a + b₂ * p.2 ^ a))) ^ (θ - 1) /
          (1 - Real.exp (-b₁ * p.1 ^ a)) ^ (θ - 1)
      else 0 := by
    ext ⟨x, y⟩; simp only [Function.uncurry_apply_pair, bgwCondSurvival_def, bgwZ_apply]
  rw [heq]
  have hs1 : MeasurableSet {p : ℝ × ℝ | p.2 < 0} :=
    measurableSet_lt measurable_snd measurable_const
  have hs2 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  exact Measurable.ite hs1 measurable_const (Measurable.ite hs2 (by fun_prop) measurable_const)

/-- Lebesgue integrability of `x ↦ ewPDFReal a b₁ θ x * bgwCondSurvival a b₁ b₂ θ x y` at valid
parameters for all $y \in \mathbb{R}$. -/
theorem integrable_ewPDFReal_mul_bgwCondSurvival {a b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ1 : θ ≤ 1) (y : ℝ) :
    Integrable (fun x ↦ ewPDFReal a b₁ θ x * bgwCondSurvival a b₁ b₂ θ x y) volume := by
  have hm : Measurable (fun x ↦ ewPDFReal a b₁ θ x * bgwCondSurvival a b₁ b₂ θ x y) :=
    (measurable_ewPDFReal a b₁ θ).mul
      ((measurable_bgwCondSurvival a b₁ b₂ θ).comp (measurable_id.prodMk measurable_const))
  refine (integrable_ewPDFReal a b₁ θ).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hb := bgwCondSurvival_mem_Icc (a := a) hb₁ hb₂ hθ1 x y
  have hf := ewPDFReal_nonneg a b₁ θ x
  rw [Real.norm_of_nonneg (mul_nonneg hf hb.1)]
  exact mul_le_of_le_one_right hf hb.2

/-- Integrated conditional survival identity
$F_X(x) - F(x, y) = \int_0^x f_X(t) S(y \mid t)\,\mathrm{d}t$ for $x > 0$ at valid parameters
across all $y \in \mathbb{R}$. -/
theorem ewCDF_sub_bgwCDF_eq_integral_Ioc {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (y : ℝ) :
    ewCDF a b₁ θ x - bgwCDF a b₁ b₂ θ x y =
      ∫ t in Set.Ioc 0 x, ewPDFReal a b₁ θ t * bgwCondSurvival a b₁ b₂ θ t y := by
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  have hprod := (hasBivariatePDF_bgwMeasure a b₁ b₂ θ).toReal_measure_prod_mem
    (s := Set.Iic x) (t := Set.Ioi y) measurableSet_Iic measurableSet_Ioi
  have hunion : Set.Iic x ×ˢ (Set.univ : Set ℝ) =
      (Set.Iic x ×ˢ Set.Iic y) ∪ (Set.Iic x ×ˢ Set.Ioi y) := by
    rw [← prod_union, Iic_union_Ioi]
  have hdisj : Disjoint (Set.Iic x ×ˢ Set.Iic y) (Set.Iic x ×ˢ Set.Ioi y) :=
    disjoint_left.mpr fun p h1 h2 ↦ not_le.mpr h2.2 h1.2
  have hadd := measureReal_union hdisj (measurableSet_Iic.prod measurableSet_Ioi)
    (μ := bgwMeasure a b₁ b₂ θ)
  rw [← hunion] at hadd
  have huniv : (bgwMeasure a b₁ b₂ θ).real (Set.Iic x ×ˢ Set.univ) = ewCDF a b₁ θ x := by
    rw [← cdf_ewMeasure_eq ha hb₁ hθ0 x, ← fst_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1,
      cdf_eq_real, measureReal_def, measureReal_def, Measure.fst_apply measurableSet_Iic]
    congr 2; ext p; simp
  have hjoint : (bgwMeasure a b₁ b₂ θ).real (Set.Iic x ×ˢ Set.Iic y) = bgwCDF a b₁ b₂ θ x y := by
    rw [← jointCdf_bgwMeasure_eq ha hb₁ hb₂ hθ0 hθ1 x y, jointCdf_def]
  have hlhs : (bgwMeasure a b₁ b₂ θ {ω : ℝ × ℝ | ω.1 ∈ Set.Iic x ∧ ω.2 ∈ Set.Ioi y}).toReal =
      ewCDF a b₁ θ x - bgwCDF a b₁ b₂ θ x y := by
    have hset : {ω : ℝ × ℝ | ω.1 ∈ Set.Iic x ∧ ω.2 ∈ Set.Ioi y} = Set.Iic x ×ˢ Set.Ioi y := rfl
    rw [hset, ← measureReal_def]; linarith
  rw [← hlhs, hprod]
  have hsplit : Set.Iic x = Set.Iic 0 ∪ Set.Ioc 0 x := (Iic_union_Ioc_eq_Iic hx.le).symm
  have hd0 : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 x) :=
    disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1 ht2.1
  have hfg_eq : ∀ t : ℝ, (∫ v in Set.Ioi y, bgwPDFReal a b₁ b₂ θ t v) =
      ewPDFReal a b₁ θ t * bgwCondSurvival a b₁ b₂ θ t y := by
    intro t
    by_cases ht : 0 < t
    · simp_rw [bgwPDFReal_eq_ewPDFReal_mul_bgwCondPDFReal a b₁ b₂ θ t]
      rw [integral_const_mul, integral_Ioi_bgwCondPDFReal ha hb₁ hb₂ hθ0 hθ1 ht y]
    · rw [ewPDFReal_of_nonpos (not_lt.mp ht), zero_mul]
      exact setIntegral_eq_zero_of_forall_eq_zero fun v _hv ↦
        bgwPDFReal_of_nonpos_left (not_lt.mp ht) a b₁ b₂ θ v
  simp_rw [hfg_eq]
  have hint := integrable_ewPDFReal_mul_bgwCondSurvival (a := a) hb₁ hb₂ hθ1 y
  rw [hsplit, setIntegral_union hd0 measurableSet_Ioc hint.integrableOn hint.integrableOn]
  have hzero : (∫ t in Set.Iic 0, ewPDFReal a b₁ θ t * bgwCondSurvival a b₁ b₂ θ t y) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by rw [ewPDFReal_of_nonpos ht, zero_mul]
  rw [hzero, zero_add]

/-- Regular conditional distribution kernel `bgwCondKernel a b₁ b₂ θ` of $Y$ given $X = x$ for
$\mathrm{BGW}(a, b_1, b_2, \theta)$: equals Lebesgue measure weighted by `bgwCondPDFReal` when
$a, b_1, b_2 > 0$, $0 < \theta \le 1$, and $x > 0$, and $\delta_0$ otherwise. -/
def bgwCondKernel (a b₁ b₂ θ : ℝ) : Kernel ℝ ℝ where
  toFun x :=
    if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x then
      volume.withDensity (fun y ↦ ENNReal.ofReal (bgwCondPDFReal a b₁ b₂ θ x y))
    else
      Measure.dirac 0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun x : ℝ ↦
        (if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x then
          volume.withDensity (fun y ↦ ENNReal.ofReal (bgwCondPDFReal a b₁ b₂ θ x y))
        else Measure.dirac 0) s) =
        fun x : ℝ ↦
          if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x then
            ∫⁻ y in s, ENNReal.ofReal (bgwCondPDFReal a b₁ b₂ θ x y)
          else (Measure.dirac (0 : ℝ)) s := by
      ext x
      split_ifs
      · exact withDensity_apply _ hs
      · rfl
    rw [heq]
    have hset : MeasurableSet {x : ℝ | 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x} := by
      by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
      · have h1 : {x : ℝ | 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x} = Set.Ioi 0 := by
          ext x; simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
        rw [h1]; exact measurableSet_Ioi
      · have h1 : {x : ℝ | 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ hv ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
        rw [h1]; exact MeasurableSet.empty
    have hmeas_int : Measurable (fun x : ℝ ↦
        ∫⁻ y in s, ENNReal.ofReal (bgwCondPDFReal a b₁ b₂ θ x y)) := by
      have hf : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bgwCondPDFReal a b₁ b₂ θ p.1 p.2)) :=
        (measurable_bgwCondPDFReal a b₁ b₂ θ).ennreal_ofReal
      exact hf.lintegral_prod_right' (ν := volume.restrict s)
    exact Measurable.ite hset hmeas_int measurable_const

/-- Pointwise definitional expansion of `bgwCondKernel`. -/
theorem bgwCondKernel_apply (a b₁ b₂ θ x : ℝ) :
    bgwCondKernel a b₁ b₂ θ x =
      if 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < x then
        volume.withDensity (fun y ↦ ENNReal.ofReal (bgwCondPDFReal a b₁ b₂ θ x y))
      else
        Measure.dirac 0 := by rfl

/-- Evaluation of `bgwCondKernel` for $x > 0$ at valid parameters. -/
@[simp, grind =]
theorem bgwCondKernel_of_pos {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) :
    bgwCondKernel a b₁ b₂ θ x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (bgwCondPDFReal a b₁ b₂ θ x y)) := by
  simp [bgwCondKernel_apply, ha, hb₁, hb₂, hθ0, hθ1, hx]

/-- `bgwCondKernel` evaluates to $\delta_0$ when $x \le 0$. -/
@[simp, grind =]
theorem bgwCondKernel_of_nonpos {x : ℝ} (hx : x ≤ 0) (a b₁ b₂ θ : ℝ) :
    bgwCondKernel a b₁ b₂ θ x = Measure.dirac 0 := by
  simp [bgwCondKernel_apply, not_lt.mpr hx]

/-- `bgwCondKernel` evaluates to $\delta_0$ outside the admissible parameter domain. -/
theorem bgwCondKernel_of_not_valid {a b₁ b₂ θ : ℝ}
    (h : ¬ (0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1)) (x : ℝ) :
    bgwCondKernel a b₁ b₂ θ x = Measure.dirac 0 := by
  rw [bgwCondKernel_apply, ite_eq_right_iff.mpr]
  exact fun hv ↦ False.elim (h ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1⟩)

/-- `bgwCondKernel a b₁ b₂ θ` is a Markov kernel for all parameter values. -/
instance instIsMarkovKernelBgwCondKernel (a b₁ b₂ θ : ℝ) :
    IsMarkovKernel (bgwCondKernel a b₁ b₂ θ) := by
  refine ⟨fun x ↦ ?_⟩
  rw [bgwCondKernel_apply]
  split_ifs with h
  · rcases h with ⟨ha, hb₁, hb₂, hθ0, hθ1, hx⟩
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_bgwCondPDFReal_eq_one ha hb₁ hb₂ hθ0 hθ1 hx]
  · infer_instance

/-- Disintegration of `bgwMeasure` into its first marginal composed with `bgwCondKernel`. -/
theorem compProd_fst_bgwCondKernel (a b₁ b₂ θ : ℝ) :
    (bgwMeasure a b₁ b₂ θ).fst ⊗ₘ bgwCondKernel a b₁ b₂ θ = bgwMeasure a b₁ b₂ θ := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
  · rcases hv with ⟨ha, hb₁, hb₂, hθ0, hθ1⟩
    ext s hs
    rw [Measure.compProd_apply hs, fst_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1, ewMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_ewPDF a b₁ θ).aemeasurable
        (Kernel.measurable_kernel_prodMk_left hs).aemeasurable,
      bgwMeasure_def, withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ ((measurable_bgwPDF a b₁ b₂ θ).indicator hs).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hs_slice : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
    have hrhs : (∫⁻ y, s.indicator (bgwPDF a b₁ b₂ θ) (x, y)) =
        ∫⁻ y in Prod.mk x ⁻¹' s, bgwPDF a b₁ b₂ θ (x, y) := by
      rw [← lintegral_indicator hs_slice]
      refine lintegral_congr fun y ↦ ?_
      by_cases hxy : (x, y) ∈ s <;> simp [hxy]
    rw [Pi.mul_apply, hrhs]
    by_cases hx : 0 < x
    · rw [bgwCondKernel_of_pos ha hb₁ hb₂ hθ0 hθ1 hx, withDensity_apply _ hs_slice,
        ewPDF_eq_ofReal,
        ← lintegral_const_mul _ (measurable_bgwCondPDFReal_right a b₁ b₂ θ x).ennreal_ofReal]
      refine lintegral_congr fun y ↦ ?_
      rw [bgwPDF_def, ← ENNReal.ofReal_mul (ewPDFReal_nonneg a b₁ θ x),
        ← bgwPDFReal_eq_ewPDFReal_mul_bgwCondPDFReal]
    · rw [ewPDF_of_nonpos (not_lt.mp hx), zero_mul]
      symm
      exact (lintegral_eq_zero_iff (by fun_prop)).mpr (Filter.Eventually.of_forall fun y ↦ by
        dsimp only
        rw [bgwPDF_def, bgwPDFReal_of_nonpos_left (not_lt.mp hx), ENNReal.ofReal_zero,
          Pi.zero_apply])
  · rw [bgwMeasure_of_not_valid hv, Measure.fst_zero, Measure.compProd_zero_left]

/-- Identification of `ProbabilityTheory.condDistrib` on `bgwMeasure` with `bgwCondKernel`. -/
theorem condDistrib_bgwMeasure (a b₁ b₂ θ : ℝ) :
    condDistrib Prod.snd Prod.fst (bgwMeasure a b₁ b₂ θ) =ᵐ[(bgwMeasure a b₁ b₂ θ).fst]
      bgwCondKernel a b₁ b₂ θ := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd ?_
  have hid : (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id := rfl
  rw [hid, Measure.map_id]
  exact (compProd_fst_bgwCondKernel a b₁ b₂ θ).symm

/-- Conditional cumulative probability `(bgwCondKernel a b₁ b₂ θ x).real (Set.Iic y)` equals
`bgwCondCDF a b₁ b₂ θ x y` for $x > 0$ at valid parameters. -/
theorem measureReal_bgwCondKernel_Iic {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (y : ℝ) :
    (bgwCondKernel a b₁ b₂ θ x).real (Set.Iic y) = bgwCondCDF a b₁ b₂ θ x y := by
  rw [measureReal_def, bgwCondKernel_of_pos ha hb₁ hb₂ hθ0 hθ1 hx,
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_bgwCondPDFReal a b₁ b₂ θ x).integrableOn
      (Filter.Eventually.of_forall (bgwCondPDFReal_nonneg a b₁ b₂ θ x)),
    integral_Iic_bgwCondPDFReal ha hb₁ hb₂ hθ0 hθ1 hx y,
    ENNReal.toReal_ofReal (by
      rw [bgwCondCDF_def]
      exact sub_nonneg.mpr (bgwCondSurvival_mem_Icc hb₁ hb₂ hθ1 x y).2)]

/-- Conditional survival probability `(bgwCondKernel a b₁ b₂ θ x).real (Set.Ioi y)` equals
`bgwCondSurvival a b₁ b₂ θ x y` for $x > 0$ at valid parameters. -/
theorem measureReal_bgwCondKernel_Ioi {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (y : ℝ) :
    (bgwCondKernel a b₁ b₂ θ x).real (Set.Ioi y) = bgwCondSurvival a b₁ b₂ θ x y := by
  rw [measureReal_def, bgwCondKernel_of_pos ha hb₁ hb₂ hθ0 hθ1 hx,
    withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_bgwCondPDFReal a b₁ b₂ θ x).integrableOn
      (Filter.Eventually.of_forall (bgwCondPDFReal_nonneg a b₁ b₂ θ x)),
    integral_Ioi_bgwCondPDFReal ha hb₁ hb₂ hθ0 hθ1 hx y,
    ENNReal.toReal_ofReal (bgwCondSurvival_mem_Icc hb₁ hb₂ hθ1 x y).1]

/-! ### 3. Regression function, conditional expectation, and BGE specialization -/

private lemma integrable_and_integral_ewPDFReal_theta_one_mul_id {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ ewPDFReal a c 1 y * y) volume ∧
      ∫ y : ℝ, ewPDFReal a c 1 y * y = Real.Gamma (1 + 1 / a) / c ^ (1 / a) := by
  have hint_ew := integrable_pow_ewMeasure ha hc one_pos le_rfl 1
  rw [integrable_ewMeasure_iff] at hint_ew
  have hint : Integrable (fun y : ℝ ↦ ewPDFReal a c 1 y * y) volume := by
    simpa only [smul_eq_mul, pow_one] using hint_ew
  refine ⟨hint, ?_⟩
  have hsplit : (∫ y : ℝ, ewPDFReal a c 1 y * y) =
      ∫ y in Set.Ioi (0 : ℝ), ewPDFReal a c 1 y * y := by
    have hcompl := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint
    have hzero : (∫ y in Set.Iic (0 : ℝ), ewPDFReal a c 1 y * y) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [ewPDFReal_of_nonpos hy, zero_mul]
    rw [compl_Iic, hzero, zero_add] at hcompl
    exact hcompl.symm
  rw [hsplit]
  have hcongr : EqOn (fun y : ℝ ↦ ewPDFReal a c 1 y * y)
      (fun y : ℝ ↦ a * c * y ^ (1 + a - 1) * Real.exp (-c * y ^ a)) (Set.Ioi 0) := by
    intro y hy
    dsimp only
    rw [ewPDFReal_of_pos ha hc one_pos hy, sub_self, Real.rpow_zero, mul_one, one_mul]
    have hy_pow : y ^ (a - 1) * y = y ^ (1 + a - 1) := by
      rw [← Real.rpow_add_one hy.ne' (a - 1)]; congr 1; ring
    calc
      a * c * y ^ (a - 1) * Real.exp (-c * y ^ a) * y
          = a * c * (y ^ (a - 1) * y) * Real.exp (-c * y ^ a) := by ring
      _ = a * c * y ^ (1 + a - 1) * Real.exp (-c * y ^ a) := by rw [hy_pow]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact integral_Ioi_scaled_weibull_rpow ha hc (by linarith)

private lemma summable_bgwRegressionSeries {a b₁ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) :
    Summable (fun j : ℕ ↦
      (-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ (1 - 1 / a)) *
        Real.exp (-((j + 1 : ℝ) * b₁ * x ^ a))) := by
  have hc : 0 < b₁ * x ^ a := mul_pos hb₁ (Real.rpow_pos_of_pos hx a)
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
    (hasSum_sibuyaTerm_mul_sq θ hc).summable
  · exact mul_nonneg (mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (by positivity))
      (Real.exp_pos _).le
  · have hj1 : (1 : ℝ) ≤ (j + 1 : ℝ) := by linarith
    have hexp_le : 1 - 1 / a ≤ (2 : ℝ) := by linarith [div_pos one_pos ha]
    have hrpow : (j + 1 : ℝ) ^ (1 - 1 / a) ≤ (j + 1 : ℝ) ^ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hj1 hexp_le
    have hnn := sibuyaTermNonneg hθ0.le hθ1 j
    have hexp_eq : -((j + 1 : ℝ) * b₁ * x ^ a) = -((j + 1 : ℝ) * (b₁ * x ^ a)) := by ring
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hnn) (Real.exp_pos _).le

private lemma integrable_and_integral_bgwPDFReal_mul_id {a b₁ b₂ θ x : ℝ} (ha : 0 < a)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) :
    Integrable (fun y : ℝ ↦ bgwPDFReal a b₁ b₂ θ x y * y) volume ∧
      ∫ y : ℝ, bgwPDFReal a b₁ b₂ θ x y * y =
        (a * b₁ * Real.Gamma (1 + 1 / a) * x ^ (a - 1) / b₂ ^ (1 / a)) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ (1 - 1 / a)) *
            Real.exp (-((j + 1 : ℝ) * b₁ * x ^ a)) := by
  let h : ℕ → ℝ → ℝ := fun j y ↦
    (((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) * ewPDFReal a ((j + 1 : ℝ) * b₁) 1 x) *
      (ewPDFReal a ((j + 1 : ℝ) * b₂) 1 y * y)
  let I : ℕ → ℝ := fun j ↦
    (a * b₁ * Real.Gamma (1 + 1 / a) * x ^ (a - 1) / b₂ ^ (1 / a)) *
      ((-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ (1 - 1 / a)) *
        Real.exp (-((j + 1 : ℝ) * b₁ * x ^ a)))
  have hew_y_nn : ∀ (c y : ℝ), 0 ≤ ewPDFReal a c 1 y * y := fun c y ↦ by
    by_cases hy : 0 < y
    · exact mul_nonneg (ewPDFReal_nonneg a c 1 y) hy.le
    · rw [ewPDFReal_of_nonpos (not_lt.mp hy), zero_mul]
  have hh_nn : ∀ j y, 0 ≤ h j y := fun j y ↦
    mul_nonneg (mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (ewPDFReal_nonneg _ _ _ _))
      (hew_y_nn _ y)
  have hprod_nn : ∀ y : ℝ, 0 ≤ bgwPDFReal a b₁ b₂ θ x y * y := fun y ↦ by
    by_cases hy : 0 < y
    · exact mul_nonneg (bgwPDFReal_nonneg a b₁ b₂ θ x y) hy.le
    · rw [bgwPDFReal_of_nonpos_right (not_lt.mp hy), zero_mul]
  have hsum_y : ∀ y : ℝ, HasSum (fun j ↦ h j y) (bgwPDFReal a b₁ b₂ θ x y * y) := fun y ↦
    ((hasSum_bgwPDFReal_ewPDFReal ha hb₁ hb₂ hθ0 hθ1 x y).mul_right y).congr_fun fun j ↦ by
      dsimp only [h]; ring
  have hI_nn : ∀ j : ℕ, 0 ≤ I j := fun j ↦
    mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (by positivity))
        (Real.exp_pos _).le)
  have hI_sum : Summable I :=
    (summable_bgwRegressionSeries ha hb₁ hθ0 hθ1 hx).mul_left _
  have hlint : ∫⁻ y : ℝ, ENNReal.ofReal (bgwPDFReal a b₁ b₂ θ x y * y) =
      ENNReal.ofReal (∑' j : ℕ, I j) := by
    have hpt : ∀ y : ℝ, ENNReal.ofReal (bgwPDFReal a b₁ b₂ θ x y * y) =
        ∑' j : ℕ, ENNReal.ofReal (h j y) := fun y ↦ by
      rw [← (hsum_y y).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hh_nn j y) (hsum_y y).summable
    simp_rw [hpt]
    rw [lintegral_tsum fun j ↦
      (by fun_prop : Measurable fun y ↦ ENNReal.ofReal (h j y)).aemeasurable]
    have hterm : ∀ j : ℕ, ∫⁻ y : ℝ, ENNReal.ofReal (h j y) = ENNReal.ofReal (I j) := by
      intro j
      have hjb₁ : 0 < (j + 1 : ℝ) * b₁ := mul_pos (Nat.cast_add_one_pos j) hb₁
      have hjb₂ : 0 < (j + 1 : ℝ) * b₂ := mul_pos (Nat.cast_add_one_pos j) hb₂
      obtain ⟨hint_j, hval_j⟩ := integrable_and_integral_ewPDFReal_theta_one_mul_id ha hjb₂
      have hj_int : Integrable (h j) volume := hint_j.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hj_int (Filter.Eventually.of_forall (hh_nn j))]
      congr 1
      dsimp only [h, I]
      rw [integral_const_mul, hval_j, ewPDFReal_of_pos ha hjb₁ one_pos hx, sub_self,
        Real.rpow_zero, mul_one, one_mul, Real.mul_rpow (Nat.cast_add_one_pos j).le hb₂.le]
      have hj_pos : 0 < (j + 1 : ℝ) := Nat.cast_add_one_pos j
      have hj_rpow : (j + 1 : ℝ) / (j + 1 : ℝ) ^ (1 / a) = (j + 1 : ℝ) ^ (1 - 1 / a) := by
        rw [Real.rpow_sub hj_pos, Real.rpow_one]
      have hb₂_ne : b₂ ^ (1 / a) ≠ 0 := (Real.rpow_pos_of_pos hb₂ (1 / a)).ne'
      have hj_rpow_ne : (j + 1 : ℝ) ^ (1 / a) ≠ 0 := (Real.rpow_pos_of_pos hj_pos (1 / a)).ne'
      have hexp : Real.exp (-((j + 1 : ℝ) * b₁) * x ^ a) =
          Real.exp (-((j + 1 : ℝ) * b₁ * x ^ a)) := by congr 1; ring
      rw [hexp, ← hj_rpow]
      field_simp [hb₂_ne, hj_rpow_ne]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg hI_nn hI_sum).symm
  have hmeas : Measurable (fun y : ℝ ↦ bgwPDFReal a b₁ b₂ θ x y * y) :=
    ((measurable_bgwPDFReal a b₁ b₂ θ).comp (measurable_const.prodMk measurable_id)).mul
      measurable_id
  have hint : Integrable (fun y : ℝ ↦ bgwPDFReal a b₁ b₂ θ x y * y) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hprod_nn), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hprod_nn)
  rw [hlint] at hofReal
  have htoReal := congr_arg ENNReal.toReal hofReal
  rw [ENNReal.toReal_ofReal (integral_nonneg hprod_nn),
    ENNReal.toReal_ofReal (tsum_nonneg hI_nn)] at htoReal
  rw [htoReal, tsum_mul_left]

/-- Conditional first-moment integrability of `id` against `bgwCondKernel a b₁ b₂ θ x` for all
parameters and $x \in \mathbb{R}$. -/
theorem integrable_id_bgwCondKernel (a b₁ b₂ θ x : ℝ) :
    Integrable id (bgwCondKernel a b₁ b₂ θ x) := by
  rw [bgwCondKernel_apply]
  split_ifs with h
  · rcases h with ⟨ha, hb₁, hb₂, hθ0, hθ1, hx⟩
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_bgwCondPDFReal_right a b₁ b₂ θ x).aemeasurable
      (Filter.Eventually.of_forall (bgwCondPDFReal_nonneg a b₁ b₂ θ x))]
    have heq : (fun y : ℝ ↦ bgwCondPDFReal a b₁ b₂ θ x y • id y) =
        fun y : ℝ ↦ (bgwPDFReal a b₁ b₂ θ x y * y) / ewPDFReal a b₁ θ x := by
      ext y
      rw [id_eq, smul_eq_mul, bgwCondPDFReal_eq_div ha hb₁ hθ0 hx y, div_mul_eq_mul_div]
    rw [heq]
    exact (integrable_and_integral_bgwPDFReal_mul_id ha hb₁ hb₂ hθ0 hθ1 hx).1.div_const _
  · exact integrable_dirac (by simp)

/-- Regression function $\mathbb{E}[Y \mid X = x]$ of $\mathrm{BGW}(a, b_1, b_2, \theta)$ for
$x > 0$ at valid parameters in convergent Sibuya series form. -/
theorem integral_id_bgwCondKernel {a b₁ b₂ θ x : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) :
    ∫ y, y ∂(bgwCondKernel a b₁ b₂ θ x) =
      (a * b₁ * Real.Gamma (1 + 1 / a) * x ^ (a - 1) /
        (b₂ ^ (1 / a) * ewPDFReal a b₁ θ x)) *
        ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ (1 - 1 / a)) *
          Real.exp (-((j + 1 : ℝ) * b₁ * x ^ a)) := by
  rw [bgwCondKernel_of_pos ha hb₁ hb₂ hθ0 hθ1 hx,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_bgwCondPDFReal_right a b₁ b₂ θ x).aemeasurable
      (Filter.Eventually.of_forall (bgwCondPDFReal_nonneg a b₁ b₂ θ x))]
  have heq : (fun y : ℝ ↦ bgwCondPDFReal a b₁ b₂ θ x y • y) =
      fun y : ℝ ↦ (bgwPDFReal a b₁ b₂ θ x y * y) / ewPDFReal a b₁ θ x := by
    ext y; rw [smul_eq_mul, bgwCondPDFReal_eq_div ha hb₁ hθ0 hx y, div_mul_eq_mul_div]
  rw [heq, integral_div, (integrable_and_integral_bgwPDFReal_mul_id ha hb₁ hb₂ hθ0 hθ1 hx).2]
  ring

/-- Integrability of the second coordinate projection `Prod.snd` under `bgwMeasure` for all
parameter values. -/
theorem integrable_snd_bgwMeasure (a b₁ b₂ θ : ℝ) :
    Integrable Prod.snd (bgwMeasure a b₁ b₂ θ) := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < θ ∧ θ ≤ 1
  · rcases hv with ⟨ha, hb₁, hb₂, hθ0, hθ1⟩
    have hid : Integrable (fun x : ℝ ↦ x) ((bgwMeasure a b₁ b₂ θ).map Prod.snd) := by
      change Integrable (fun x : ℝ ↦ x) (bgwMeasure a b₁ b₂ θ).snd
      rw [snd_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1]
      simpa only [pow_one] using integrable_pow_ewMeasure ha hb₂ hθ0 hθ1 1
    exact (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp hid
  · rw [bgwMeasure_of_not_valid hv]; exact integrable_zero_measure

/-- Measure-theoretic conditional expectation $\mathbb{E}[Y \mid \sigma(X)]$ on `bgwMeasure`
agrees almost everywhere with fiberwise expectation against `bgwCondKernel`. -/
theorem condExp_snd_bgwMeasure_ae_eq_integral_bgwCondKernel (a b₁ b₂ θ : ℝ) :
    (bgwMeasure a b₁ b₂ θ)[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[
      bgwMeasure a b₁ b₂ θ]
      fun p ↦ ∫ y, y ∂(bgwCondKernel a b₁ b₂ θ p.1) := by
  have h1 := condExp_ae_eq_integral_condDistrib' (μ := bgwMeasure a b₁ b₂ θ)
    measurable_fst (integrable_snd_bgwMeasure a b₁ b₂ θ)
  have h2 : ∀ᵐ p ∂bgwMeasure a b₁ b₂ θ,
      condDistrib Prod.snd Prod.fst (bgwMeasure a b₁ b₂ θ) p.1 =
        bgwCondKernel a b₁ b₂ θ p.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (condDistrib_bgwMeasure a b₁ b₂ θ)
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2]

/-- Measure-theoretic conditional expectation $\mathbb{E}[Y \mid \sigma(X)]$ on `bgwMeasure` at
valid parameters agrees almost everywhere with the Sibuya regression series. -/
theorem condExp_snd_bgwMeasure_ae_eq_tsum {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwMeasure a b₁ b₂ θ)[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[
      bgwMeasure a b₁ b₂ θ]
      fun p ↦
        (a * b₁ * Real.Gamma (1 + 1 / a) * p.1 ^ (a - 1) /
          (b₂ ^ (1 / a) * ewPDFReal a b₁ θ p.1)) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ (1 - 1 / a)) *
            Real.exp (-((j + 1 : ℝ) * b₁ * p.1 ^ a)) := by
  have hpos : ∀ᵐ p ∂bgwMeasure a b₁ b₂ θ, 0 < p.1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    change ∀ᵐ x ∂(bgwMeasure a b₁ b₂ θ).fst, 0 < x
    rw [fst_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1]
    exact ae_pos_ewMeasure a b₁ θ
  filter_upwards [condExp_snd_bgwMeasure_ae_eq_integral_bgwCondKernel a b₁ b₂ θ,
    hpos] with p hp hx
  rw [hp, integral_id_bgwCondKernel ha hb₁ hb₂ hθ0 hθ1 hx]

/-- Closed-form regression function specialization at $a = 1$ (bivariate generalized exponential
submodel): $\mathbb{E}[Y \mid X = x] = \frac{b_1}{b_2 f_X(x)} (1 - (1 - e^{-b_1 x})^\theta)$ for
$x > 0$ and $0 < \theta \le 1$. -/
theorem integral_id_bgwCondKernel_one {b₁ b₂ θ x : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) :
    ∫ y, y ∂(bgwCondKernel 1 b₁ b₂ θ x) =
      (b₁ / (b₂ * ewPDFReal 1 b₁ θ x)) * (1 - (1 - Real.exp (-b₁ * x)) ^ θ) := by
  rw [integral_id_bgwCondKernel one_pos hb₁ hb₂ hθ0 hθ1 hx]
  have hgamma : Real.Gamma (1 + 1 / (1 : ℝ)) = 1 := by
    rw [div_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have htsum : (∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) *
      ((j + 1 : ℝ) ^ (1 - 1 / (1 : ℝ))) * Real.exp (-((j + 1 : ℝ) * b₁ * x ^ (1 : ℝ)))) =
      1 - (1 - Real.exp (-b₁ * x)) ^ θ := by
    have hsurv := bgwSurvival_eq_tsum one_pos hb₁ hb₂ hθ0 hx.le (le_rfl : (0 : ℝ) ≤ 0)
    rw [bgwSurvival_of_nonneg hx.le le_rfl, bgwZ_apply, Real.rpow_one, Real.zero_rpow one_ne_zero,
      mul_zero, add_zero, show -(b₁ * x) = -b₁ * x by ring] at hsurv
    rw [hsurv]
    refine tsum_congr fun j ↦ ?_
    rw [div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
    congr 2; ring
  rw [hgamma, htsum, sub_self, Real.rpow_zero, div_one, Real.rpow_one]
  ring

/-- Concrete non-degenerate intended-domain witness for $\mathrm{BGW}(2, 1, 3 / 2, 1 / 2)$
verifying the Markov conditional kernel, disintegration, strict interior conditional survival, and
positive finite conditional expectation at $x = 1$. -/
theorem bgwCondKernel_witness :
    IsMarkovKernel (bgwCondKernel 2 1 (3 / 2) (1 / 2)) ∧
      (bgwMeasure 2 1 (3 / 2) (1 / 2)).fst ⊗ₘ bgwCondKernel 2 1 (3 / 2) (1 / 2) =
        bgwMeasure 2 1 (3 / 2) (1 / 2) ∧
      0 < bgwCondPDFReal 2 1 (3 / 2) (1 / 2) 1 1 ∧
      0 < bgwCondSurvival 2 1 (3 / 2) (1 / 2) 1 1 ∧
      bgwCondSurvival 2 1 (3 / 2) (1 / 2) 1 1 < 1 ∧
      Integrable id (bgwCondKernel 2 1 (3 / 2) (1 / 2) 1) ∧
      0 < ∫ y, y ∂(bgwCondKernel 2 1 (3 / 2) (1 / 2) 1) := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hb₁ : (0 : ℝ) < 1 := by norm_num
  have hb₂ : (0 : ℝ) < 3 / 2 := by norm_num
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine ⟨inferInstance, compProd_fst_bgwCondKernel 2 1 (3 / 2) (1 / 2),
    (bgwCondPDFReal_pos_iff ha hb₁ hb₂ hθ0 hθ1 one_pos).mpr one_pos, ?_, ?_,
    integrable_id_bgwCondKernel 2 1 (3 / 2) (1 / 2) 1, ?_⟩
  · rw [bgwCondSurvival_of_pos_of_nonneg one_pos zero_le_one]
    have h1e : 0 < 1 - Real.exp (-1 * (1 : ℝ) ^ (2 : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have h1z : 0 < 1 - Real.exp (-bgwZ 2 1 (3 / 2) 1 1) := by
      rw [bgwZ_apply]; exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    positivity
  · rw [bgwCondSurvival_of_pos_of_nonneg one_pos zero_le_one, mul_div_assoc]
    have hu_pos : 0 < 1 - Real.exp (-1 * (1 : ℝ) ^ (2 : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hu_le : 1 - Real.exp (-1 * (1 : ℝ) ^ (2 : ℝ)) ≤
        1 - Real.exp (-bgwZ 2 1 (3 / 2) 1 1) := by
      rw [bgwZ_apply]
      linarith [Real.exp_le_exp.mpr (by norm_num : -(1 * (1 : ℝ) ^ (2 : ℝ) + 3 / 2 * 1 ^ 2) ≤
        -1 * (1 : ℝ) ^ (2 : ℝ))]
    have hv_pos : 0 < 1 - Real.exp (-bgwZ 2 1 (3 / 2) 1 1) := hu_pos.trans_le hu_le
    have hrpow_le : (1 - Real.exp (-bgwZ 2 1 (3 / 2) 1 1)) ^ ((1 / 2 : ℝ) - 1) ≤
        (1 - Real.exp (-1 * (1 : ℝ) ^ (2 : ℝ))) ^ ((1 / 2 : ℝ) - 1) := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hv_pos.le,
        Real.rpow_neg hu_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos (1 / 2))
        (Real.rpow_le_rpow hu_pos.le hu_le (by norm_num))
    have hdiv_le : (1 - Real.exp (-bgwZ 2 1 (3 / 2) 1 1)) ^ ((1 / 2 : ℝ) - 1) /
        (1 - Real.exp (-1 * (1 : ℝ) ^ (2 : ℝ))) ^ ((1 / 2 : ℝ) - 1) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hu_pos _)).mpr hrpow_le
    have hexp_lt : Real.exp (-(3 / 2) * (1 : ℝ) ^ (2 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right (Real.exp_pos _).le hdiv_le) hexp_lt
  · rw [integral_id_bgwCondKernel ha hb₁ hb₂ hθ0 hθ1 one_pos]
    have hfx : 0 < ewPDFReal 2 1 (1 / 2) 1 := (ewPDFReal_pos_iff ha hb₁ hθ0).mpr one_pos
    have hgam : 0 < Real.Gamma (1 + 1 / (2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
    have hsum := summable_bgwRegressionSeries ha hb₁ hθ0 hθ1 (x := 1) one_pos
    have h0_pos : 0 < (-1 : ℝ) ^ (0 : ℕ) * Ring.choose (1 / 2 : ℝ) (0 + 1) *
        ((((0 : ℕ) : ℝ) + 1) ^ (1 - 1 / (2 : ℝ))) *
        Real.exp (-((((0 : ℕ) : ℝ) + 1) * 1 * (1 : ℝ) ^ (2 : ℝ))) := by
      have hsib := sibuyaTermPos hθ0 (by norm_num : (1 / 2 : ℝ) < 1) 0
      positivity
    have htsum_pos : 0 < ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose (1 / 2 : ℝ) (j + 1) *
        ((j + 1 : ℝ) ^ (1 - 1 / (2 : ℝ))) * Real.exp (-((j + 1 : ℝ) * 1 * (1 : ℝ) ^ (2 : ℝ))) :=
      lt_of_lt_of_le h0_pos (hsum.le_tsum 0 fun j _ ↦
        mul_nonneg (mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (by positivity))
          (Real.exp_pos _).le)
    positivity

end Papers.arxiv_2107_11998

end
