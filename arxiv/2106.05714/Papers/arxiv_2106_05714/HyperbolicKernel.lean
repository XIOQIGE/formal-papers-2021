module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Heidari, Maryam Mohammadi, Stefano
   De Marchi, "A shape preserving quasi-interpolation operator based on a new transcendental
   RBF", arXiv:2106.05714 (v1), https://arxiv.org/abs/2106.05714. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Limits
import TauCeti.Analysis.CompletelyMonotone.Closure
import TauCeti.Analysis.CompletelyMonotone.Reciprocal

/-!
# The Hyperbolic Tangent Radial Basis Function and Smooth Modulus Approximation

This module formalizes the radial basis function (RBF) definitions, smooth absolute-value
approximation bounds, small-shape-parameter asymptotics, conditional negative definiteness,
collocation matrix spectral signature, and derivative shape intervals from Sections 1, 2.0, and
2.1 of Heidari, Mohammadi, and De Marchi (`arXiv:2106.05714v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_05714.mqApprox`, `Papers.arxiv_2106_05714.mqBasis`,
  `Papers.arxiv_2106_05714.mqRadialKernel`, `Papers.arxiv_2106_05714.rthApprox`,
  `Papers.arxiv_2106_05714.rthBasis`, `Papers.arxiv_2106_05714.rthRadialKernel`.
* `Papers.arxiv_2106_05714.rthSlopeCritRoot`,
  `Papers.arxiv_2106_05714.abs_abs_sub_rthApprox_le`,
  `Papers.arxiv_2106_05714.abs_sub_rthApprox_le_cube_div_sq`,
  `Papers.arxiv_2106_05714.abs_abs_sub_rthApprox_lt_mqApprox`,
  `Papers.arxiv_2106_05714.rthApprox_sub_abs_isLittleO_mqApprox_sub_abs`.
* `Papers.arxiv_2106_05714.hasSum_rthApprox_mittagLeffler`,
  `Papers.arxiv_2106_05714.rthNegSqrtProfile`, `Papers.arxiv_2106_05714.rthSqrtDerivProfile`,
  `Papers.arxiv_2106_05714.isCompletelyMonotoneOnIoi_rthSqrtDerivProfile`,
  `Papers.arxiv_2106_05714.isBernsteinFunction_neg_rthNegSqrtProfile`,
  `Papers.arxiv_2106_05714.isConditionallyNegDef_rthRadialKernel`,
  `Papers.arxiv_2106_05714.isStrictlyCPD_neg_rthRadialKernel`.
* `Papers.arxiv_2106_05714.rthCollocationMatrix`,
  `Papers.arxiv_2106_05714.card_pos_eigenvalues_rthCollocationMatrix`,
  `Papers.arxiv_2106_05714.card_neg_eigenvalues_rthCollocationMatrix`,
  `Papers.arxiv_2106_05714.isUnit_rthCollocationMatrix`.
* `Papers.arxiv_2106_05714.rthInflectionRoot`,
  `Papers.arxiv_2106_05714.deriv_deriv_rthBasis_nonneg_iff`,
  `Papers.arxiv_2106_05714.strictMonoOn_deriv_rthBasis`,
  `Papers.arxiv_2106_05714.abs_deriv_rthBasis_le_one_iff`.

## Source correspondence

Corresponds to `TANH10.tex` (Sections 1, 2.0, and 2.1):
* Equations `\label{meq0}`, `\label{htphi}`: `mqApprox`, `mqBasis`,
  `mqRadialKernel`, `rthApprox`, `rthBasis`, `rthRadialKernel`.
* Lemma 2.1, Lemma 2.2, Theorem 2.1, Theorem 2.2:
  `abs_le_mqApprox`, `abs_abs_sub_mqApprox_le`, `tanh_zero_div`, `tendsto_rthApprox_nhdsGT_zero`,
  `rthSlopeCritRoot`, `rthSlopeCritRoot_bounds`, `abs_abs_sub_rthApprox_le_crit`,
  `rthApprox_le_abs`, `abs_abs_sub_rthApprox_le`, `abs_abs_sub_rthApprox_lt_self`,
  `abs_sub_rthApprox_le_cube_div_sq`, `sq_sub_rthApprox_sq_lt`,
  `abs_abs_sub_rthApprox_lt_mqApprox`, `tendsto_rthApprox_sub_div_mqApprox_sub`,
  `rthApprox_sub_abs_isLittleO_mqApprox_sub_abs`.
* Theorem 2.3 and Remark 2.1: `rthNegSqrtProfile`, `rthSqrtDerivProfile`,
  `isCompletelyMonotoneOnIoi_rthSqrtDerivProfile`, `isBernsteinFunction_neg_rthNegSqrtProfile`,
  `isConditionallyNegDef_rthRadialKernel`, `isStrictlyCPD_neg_rthRadialKernel`,
  `rthCollocationMatrix`, `card_pos_eigenvalues_rthCollocationMatrix`,
  `card_neg_eigenvalues_rthCollocationMatrix`, `isUnit_rthCollocationMatrix`.
* Section 2.1 derivatives and Tables 2–3: `deriv_rthBasis`,
  `deriv_deriv_rthBasis`, `rthInflectionRoot`, `rthInflectionRoot_bounds`,
  `deriv_deriv_rthBasis_nonneg_iff`, `strictMonoOn_deriv_rthBasis`,
  `abs_deriv_rthBasis_le_one_iff`, `deriv_rthBasis_at_add_gt_one`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Asymptotics ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2106_05714

/-! ### Elementary Calculus and Order Helpers for `Real.tanh` -/

private lemma tanh_neg_eq (t : ℝ) : Real.tanh (-t) = -Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div]

private lemma tanh_eq_exp_div_exp (t : ℝ) :
    Real.tanh t = (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
  have hpos2 : Real.exp (2 * t) + 1 ≠ 0 := by positivity
  have hmul : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff hpos hpos2]
  calc
    (Real.exp t - Real.exp (-t)) * (Real.exp (2 * t) + 1)
      = (Real.exp t - Real.exp (-t)) * Real.exp t * (Real.exp t + Real.exp (-t)) := by
        rw [hmul]; linear_combination -(Real.exp t - Real.exp (-t)) * hinv
    _ = (Real.exp (2 * t) - 1) * (Real.exp t + Real.exp (-t)) := by
        congr 1; rw [hmul, sub_mul, hinv]

private lemma one_sub_tanh_eq (t : ℝ) : 1 - Real.tanh t = 2 / (Real.exp (2 * t) + 1) := by
  rw [tanh_eq_exp_div_exp]
  have hpos : Real.exp (2 * t) + 1 ≠ 0 := by positivity
  field_simp [hpos]; ring

private lemma one_add_tanh_eq (t : ℝ) :
    1 + Real.tanh t = 2 * Real.exp (2 * t) / (Real.exp (2 * t) + 1) := by
  rw [tanh_eq_exp_div_exp]
  have hpos : Real.exp (2 * t) + 1 ≠ 0 := by positivity
  field_simp [hpos]; ring

private lemma tanh_lt_one (t : ℝ) : Real.tanh t < 1 := by
  have h : 0 < 1 - Real.tanh t := by rw [one_sub_tanh_eq]; positivity
  linarith

private lemma neg_one_lt_tanh (t : ℝ) : -1 < Real.tanh t := by
  have h : 0 < 1 + Real.tanh t := by rw [one_add_tanh_eq]; positivity
  linarith

private lemma abs_tanh_lt_one (t : ℝ) : |Real.tanh t| < 1 :=
  abs_lt.mpr ⟨neg_one_lt_tanh t, tanh_lt_one t⟩

private lemma one_sub_tanh_sq_eq (t : ℝ) : 1 - (Real.tanh t) ^ 2 = 1 / (Real.cosh t) ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hc : (Real.cosh t) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos t).ne'
  field_simp [hc]; exact Real.cosh_sq_sub_sinh_sq t

private lemma one_sub_tanh_sq_pos (t : ℝ) : 0 < 1 - (Real.tanh t) ^ 2 := by
  rw [one_sub_tanh_sq_eq]; positivity

private lemma hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - (Real.tanh t) ^ 2) t := by
  have h := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have hfun : (fun x ↦ Real.sinh x / Real.cosh x) = Real.tanh :=
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
  rw [hfun] at h
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp [hc]

private lemma comp_hasDerivAt_tanh {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ Real.tanh (f t)) ((1 - (Real.tanh (f x)) ^ 2) * f') x :=
  (hasDerivAt_tanh (f x)).comp x hf

private lemma contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma continuous_tanh : Continuous Real.tanh :=
  (contDiff_tanh (n := 0)).continuous

private lemma strictMono_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun t ↦ by rw [(hasDerivAt_tanh t).deriv]; exact one_sub_tanh_sq_pos t

private lemma tanh_nonneg_iff {t : ℝ} : 0 ≤ Real.tanh t ↔ 0 ≤ t := by
  simpa only [Real.tanh_zero] using strictMono_tanh.le_iff_le (a := 0) (b := t)

private lemma tanh_pos_iff {t : ℝ} : 0 < Real.tanh t ↔ 0 < t := by
  simpa only [Real.tanh_zero] using strictMono_tanh.lt_iff_lt (a := 0) (b := t)

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (2 * t) + 1) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)).atTop_add tendsto_const_nhds
  have h0 : Tendsto (fun t : ℝ ↦ 2 / (Real.exp (2 * t) + 1)) atTop (𝓝 0) := by
    have hm := tendsto_const_nhds (x := (2 : ℝ)).mul hexp.inv_tendsto_atTop
    rw [mul_zero] at hm
    exact hm.congr fun t ↦ (div_eq_mul_inv 2 _).symm
  have h1 : Tendsto (fun t : ℝ ↦ 1 - (1 - Real.tanh t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (h0.congr fun t ↦ (one_sub_tanh_eq t).symm)
  simpa using h1

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) :=
  ((tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg).congr fun t ↦ by
    rw [Function.comp_apply, tanh_neg_eq, neg_neg]

/-! ### 1. Multiquadric (MQ) and Hyperbolic Tangent (RTH) RBF Definitions -/

/-- Smooth multiquadric modulus approximant $\sqrt{x^2 + c^2}$ with shape parameter $c$. -/
noncomputable def mqApprox (c x : ℝ) : ℝ := Real.sqrt (x ^ 2 + c ^ 2)

/-- Definitional formula for `mqApprox`. -/
theorem mqApprox_def (c x : ℝ) : mqApprox c x = Real.sqrt (x ^ 2 + c ^ 2) := by rfl

/-- Evaluation of `mqApprox` at $x = 0$: $\sqrt{0^2 + c^2} = |c|$. -/
@[simp, grind =]
theorem mqApprox_zero_right (c : ℝ) : mqApprox c 0 = |c| := by
  simp [mqApprox_def, Real.sqrt_sq_eq_abs]

/-- Evenness of the multiquadric approximant: $\sqrt{(-x)^2 + c^2} = \sqrt{x^2 + c^2}$. -/
theorem mqApprox_even (c x : ℝ) : mqApprox c (-x) = mqApprox c x := by simp [mqApprox_def]

/-- Nonnegativity of the multiquadric approximant $\sqrt{x^2 + c^2}$. -/
theorem mqApprox_nonneg (c x : ℝ) : 0 ≤ mqApprox c x := Real.sqrt_nonneg _

/-- Strict positivity of the multiquadric approximant for $c > 0$. -/
theorem mqApprox_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 < mqApprox c x :=
  Real.sqrt_pos.mpr (by positivity)

/-- Global $C^n$ smoothness of `mqApprox c` for any nonzero shape parameter $c \ne 0$. -/
theorem contDiff_mqApprox {c : ℝ} (hc : c ≠ 0) {n : WithTop ℕ∞} : ContDiff ℝ n (mqApprox c) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt fun x ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hc)).ne'

/-- Univariate multiquadric radial basis function $\sqrt{(x - x_0)^2 + c^2}$ centered at $x_0$. -/
noncomputable def mqBasis (c x₀ x : ℝ) : ℝ := Real.sqrt ((x - x₀) ^ 2 + c ^ 2)

/-- Definitional formula for `mqBasis`. -/
theorem mqBasis_def (c x₀ x : ℝ) : mqBasis c x₀ x = Real.sqrt ((x - x₀) ^ 2 + c ^ 2) := by rfl

/-- Representation of `mqBasis` as a translate of `mqApprox`. -/
theorem mqBasis_eq_mqApprox (c x₀ x : ℝ) : mqBasis c x₀ x = mqApprox c (x - x₀) := by rfl

/-- Center value of `mqBasis` for nonnegative shape parameter $c \ge 0$. -/
@[simp, grind =]
theorem mqBasis_self {c : ℝ} (hc : 0 ≤ c) (x₀ : ℝ) : mqBasis c x₀ x₀ = c := by
  simp [mqBasis_def, Real.sqrt_sq hc]

/-- Multivariate multiquadric radial kernel $\sqrt{\|x - y\|^2 + c^2}$ on $\mathbb{R}^d$. -/
noncomputable def mqRadialKernel (d : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (‖x - y‖ ^ 2 + c ^ 2)

/-- Definitional formula for `mqRadialKernel`. -/
theorem mqRadialKernel_def (d : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    mqRadialKernel d c x y = Real.sqrt (‖x - y‖ ^ 2 + c ^ 2) := by rfl

/-- Symmetry of the multivariate multiquadric radial kernel. -/
theorem mqRadialKernel_symm (d : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    mqRadialKernel d c x y = mqRadialKernel d c y x := by
  rw [mqRadialKernel_def, mqRadialKernel_def, norm_sub_rev]

/-- Diagonal value of `mqRadialKernel` for nonnegative shape parameter $c \ge 0$. -/
@[simp, grind =]
theorem mqRadialKernel_self (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    mqRadialKernel d c x x = c := by
  simp [mqRadialKernel_def, Real.sqrt_sq hc]

/-- Smooth hyperbolic tangent modulus approximant $x \tanh(x / c)$ with shape parameter $c$. -/
noncomputable def rthApprox (c x : ℝ) : ℝ := x * Real.tanh (x / c)

/-- Definitional formula for `rthApprox`. -/
theorem rthApprox_def (c x : ℝ) : rthApprox c x = x * Real.tanh (x / c) := by rfl

/-- Vanishing of `rthApprox` at $x = 0$ for every parameter $c$. -/
@[simp, grind =]
theorem rthApprox_zero_right (c : ℝ) : rthApprox c 0 = 0 := by simp [rthApprox_def]

/-- Evenness of `rthApprox`: $(-x) \tanh((-x)/c) = x \tanh(x/c)$. -/
theorem rthApprox_even (c x : ℝ) : rthApprox c (-x) = rthApprox c x := by
  rw [rthApprox_def, rthApprox_def, neg_div, tanh_neg_eq, neg_mul_neg]

/-- Invariance of `rthApprox` under replacing $x$ by $|x|$. -/
theorem rthApprox_abs (c x : ℝ) : rthApprox c |x| = rthApprox c x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, rthApprox_even]

/-- Global nonnegativity of $x \tanh(x / c)$ for positive shape parameter $c > 0$. -/
theorem rthApprox_nonneg {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ rthApprox c x := by
  rw [← rthApprox_abs, rthApprox_def]
  exact mul_nonneg (abs_nonneg x) (tanh_nonneg_iff.mpr (div_nonneg (abs_nonneg x) hc.le))

/-- Global $C^n$ smoothness of `rthApprox c` for any nonzero shape parameter $c \ne 0$. -/
theorem contDiff_rthApprox {c : ℝ} (hc : c ≠ 0) {n : WithTop ℕ∞} : ContDiff ℝ n (rthApprox c) :=
  contDiff_id.mul (contDiff_tanh.comp (contDiff_id.div contDiff_const fun _ ↦ hc))

/-- Univariate hyperbolic tangent radial basis function $(x - x_0) \tanh((x - x_0) / c)$ centered
at $x_0$. -/
noncomputable def rthBasis (c x₀ x : ℝ) : ℝ := (x - x₀) * Real.tanh ((x - x₀) / c)

/-- Definitional formula for `rthBasis`. -/
theorem rthBasis_def (c x₀ x : ℝ) : rthBasis c x₀ x = (x - x₀) * Real.tanh ((x - x₀) / c) := by rfl

/-- Representation of `rthBasis` as a translate of `rthApprox`. -/
theorem rthBasis_eq_rthApprox (c x₀ x : ℝ) : rthBasis c x₀ x = rthApprox c (x - x₀) := by rfl

/-- Center vanishing of `rthBasis` independent of the shape parameter $c$. -/
@[simp, grind =]
theorem rthBasis_self (c x₀ : ℝ) : rthBasis c x₀ x₀ = 0 := by simp [rthBasis_def]

/-- Global $C^n$ smoothness of `rthBasis c x₀` for any nonzero shape parameter $c \ne 0$. -/
theorem contDiff_rthBasis {c : ℝ} (hc : c ≠ 0) (x₀ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (rthBasis c x₀) :=
  (contDiff_rthApprox hc).comp (contDiff_id.sub contDiff_const)

/-- Multivariate hyperbolic tangent (RTH) radial kernel $\|x - y\| \tanh(\|x - y\| / c)$ on
$\mathbb{R}^d$. -/
noncomputable def rthRadialKernel (d : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - y‖ * Real.tanh (‖x - y‖ / c)

/-- Definitional formula for `rthRadialKernel`. -/
theorem rthRadialKernel_def (d : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rthRadialKernel d c x y = ‖x - y‖ * Real.tanh (‖x - y‖ / c) := by rfl

/-- Representation of `rthRadialKernel` via `rthApprox` evaluated at the Euclidean distance. -/
theorem rthRadialKernel_eq_rthApprox (d : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rthRadialKernel d c x y = rthApprox c ‖x - y‖ := by rfl

/-- Symmetry of the multivariate RTH radial kernel. -/
theorem rthRadialKernel_symm (d : ℕ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rthRadialKernel d c x y = rthRadialKernel d c y x := by
  rw [rthRadialKernel_def, rthRadialKernel_def, norm_sub_rev]

/-- Diagonal vanishing of `rthRadialKernel` independent of the shape parameter $c$. -/
@[simp, grind =]
theorem rthRadialKernel_self (d : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rthRadialKernel d c x x = 0 := by simp [rthRadialKernel_def]

/-- Global nonnegativity of `rthRadialKernel` for positive shape parameter $c > 0$. -/
theorem rthRadialKernel_nonneg (d : ℕ) {c : ℝ} (hc : 0 < c)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ rthRadialKernel d c x y :=
  rthApprox_nonneg hc ‖x - y‖

/-! ### 2. Smooth Modulus Approximation Bounds, Critical Root, and Asymptotics -/

/-- The multiquadric approximant dominates $|x|$ everywhere: $|x| \le \sqrt{x^2 + c^2}$. -/
theorem abs_le_mqApprox (c x : ℝ) : |x| ≤ mqApprox c x := by
  rw [mqApprox_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg c))

/-- Uniform multiquadric modulus approximation bound $||x| - \sqrt{x^2 + c^2}| \le c$ for
$c > 0$. -/
theorem abs_abs_sub_mqApprox_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |(|x| - mqApprox c x)| ≤ c := by
  have hle : |x| ≤ mqApprox c x := abs_le_mqApprox c x
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), sub_le_iff_le_add, mqApprox_def]
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [abs_nonneg x]

/-- Right-hand limit $\lim_{c \to 0^+} \tanh(x / c) = 1$ for $x > 0$. -/
theorem tendsto_tanh_div_nhdsGT_zero_of_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun c : ℝ ↦ Real.tanh (x / c)) (𝓝[>] 0) (𝓝 1) := by
  have hdiv : Tendsto (fun c : ℝ ↦ x * c⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hx tendsto_inv_nhdsGT_zero
  exact tendsto_tanh_atTop.comp (hdiv.congr fun c ↦ (div_eq_mul_inv x c).symm)

/-- Value $\tanh(0 / c) = 0$ at $x = 0$ for every parameter $c$. -/
theorem tanh_zero_div (c : ℝ) : Real.tanh (0 / c) = 0 := by simp

/-- Right-hand limit $\lim_{c \to 0^+} \tanh(x / c) = -1$ for $x < 0$. -/
theorem tendsto_tanh_div_nhdsGT_zero_of_neg {x : ℝ} (hx : x < 0) :
    Tendsto (fun c : ℝ ↦ Real.tanh (x / c)) (𝓝[>] 0) (𝓝 (-1)) :=
  ((tendsto_tanh_div_nhdsGT_zero_of_pos (neg_pos.mpr hx)).neg).congr fun c ↦ by
    rw [neg_div, tanh_neg_eq, neg_neg]

/-- Pointwise convergence $\lim_{c \to 0^+} x \tanh(x / c) = |x|$ for every $x \in \mathbb{R}$. -/
theorem tendsto_rthApprox_nhdsGT_zero (x : ℝ) :
    Tendsto (fun c : ℝ ↦ rthApprox c x) (𝓝[>] 0) (𝓝 |x|) := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [abs_of_pos hx]
    simpa only [rthApprox_def, mul_one] using
      tendsto_const_nhds.mul (tendsto_tanh_div_nhdsGT_zero_of_pos hx)
  · simp [rthApprox_zero_right]
  · rw [abs_of_neg hx]
    simpa only [rthApprox_def, mul_neg, mul_one] using
      (tendsto_const_nhds (x := x)).mul (tendsto_tanh_div_nhdsGT_zero_of_neg hx)

private lemma strictMonoOn_mul_tanh_add_one :
    StrictMonoOn (fun t : ℝ ↦ t * (Real.tanh t + 1)) (Ici 0) := by
  intro t₁ ht₁ t₂ _ hlt
  have hpos₂ : 0 < Real.tanh t₂ + 1 := by linarith [neg_one_lt_tanh t₂]
  have htanh : Real.tanh t₁ + 1 < Real.tanh t₂ + 1 := by linarith [strictMono_tanh hlt]
  calc
    t₁ * (Real.tanh t₁ + 1) ≤ t₁ * (Real.tanh t₂ + 1) := mul_le_mul_of_nonneg_left htanh.le ht₁
    _ < t₂ * (Real.tanh t₂ + 1) := mul_lt_mul_of_pos_right hlt hpos₂

private lemma slope_aux_lt_one_at_639 :
    (639 / 1000 : ℝ) * (Real.tanh (639 / 1000) + 1) < 1 := by
  have hexp_half := (Real.exp_bound' (x := 639 / 1000) (by norm_num) (by norm_num)
    (n := 6) (by decide)).trans_lt (show _ < (1896 / 1000 : ℝ) by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hexp_sq : Real.exp (2 * (639 / 1000 : ℝ)) = Real.exp (639 / 1000) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hexp_lt : Real.exp (2 * (639 / 1000 : ℝ)) < 500 / 139 := by
    rw [hexp_sq]; nlinarith [(Real.exp_pos (639 / 1000)).le]
  have hd : 0 < Real.exp (2 * (639 / 1000 : ℝ)) + 1 := by positivity
  rw [tanh_eq_exp_div_exp, show (639 / 1000 : ℝ) *
      ((Real.exp (2 * (639 / 1000)) - 1) / (Real.exp (2 * (639 / 1000)) + 1) + 1) =
    (639 / 500) * Real.exp (2 * (639 / 1000)) / (Real.exp (2 * (639 / 1000)) + 1) by
      field_simp [hd.ne']; ring, div_lt_one hd]
  linarith

private lemma one_lt_slope_aux_at_640 :
    1 < (640 / 1000 : ℝ) * (Real.tanh (640 / 1000) + 1) := by
  have hexp_gt : (25 / 7 : ℝ) < Real.exp (2 * (640 / 1000 : ℝ)) := by
    rw [show (2 : ℝ) * (640 / 1000) = 32 / 25 by norm_num]
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (by norm_num) 6)
  have hd : 0 < Real.exp (2 * (640 / 1000 : ℝ)) + 1 := by positivity
  rw [tanh_eq_exp_div_exp, show (640 / 1000 : ℝ) *
      ((Real.exp (2 * (640 / 1000)) - 1) / (Real.exp (2 * (640 / 1000)) + 1) + 1) =
    (32 / 25) * Real.exp (2 * (640 / 1000)) / (Real.exp (2 * (640 / 1000)) + 1) by
      field_simp [hd.ne']; ring, one_lt_div hd]
  linarith

/-- Existence and uniqueness of the positive root $t^* > 0$ of $t (\tanh t + 1) = 1$. -/
theorem existsUnique_rthSlopeCritRoot : ∃! t : ℝ, 0 < t ∧ t * (Real.tanh t + 1) = 1 := by
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (by norm_num)
    (continuous_id.mul (continuous_tanh.add continuous_const)).continuousOn
    ⟨slope_aux_lt_one_at_639.le, one_lt_slope_aux_at_640.le⟩
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by norm_num) ht₀_mem.1
  exact ⟨t₀, ⟨ht₀_pos, ht₀_eq⟩, fun t ⟨ht_pos, ht_eq⟩ ↦
    strictMonoOn_mul_tanh_add_one.injOn ht_pos.le ht₀_pos.le (ht_eq.trans ht₀_eq.symm)⟩

/-- The unique positive critical root $t^* \approx 0.6392322714$ satisfying
$t^* (\tanh t^* + 1) = 1$, where $t \mapsto t - t \tanh t$ attains its global maximum on
$[0, \infty)$. -/
noncomputable def rthSlopeCritRoot : ℝ := Classical.choose existsUnique_rthSlopeCritRoot.exists

/-- Definitional unfolding of `rthSlopeCritRoot`. -/
theorem rthSlopeCritRoot_def :
    rthSlopeCritRoot = Classical.choose existsUnique_rthSlopeCritRoot.exists := by rfl

/-- Positivity of the critical root `rthSlopeCritRoot`. -/
theorem rthSlopeCritRoot_pos : 0 < rthSlopeCritRoot :=
  (Classical.choose_spec existsUnique_rthSlopeCritRoot.exists).1

/-- Defining equation $t^* (\tanh t^* + 1) = 1$ for `rthSlopeCritRoot`. -/
@[simp, grind =]
theorem rthSlopeCritRoot_spec : rthSlopeCritRoot * (Real.tanh rthSlopeCritRoot + 1) = 1 :=
  (Classical.choose_spec existsUnique_rthSlopeCritRoot.exists).2

/-- Uniqueness characterization of `rthSlopeCritRoot` among positive solutions of
$t (\tanh t + 1) = 1$. -/
theorem rthSlopeCritRoot_eq {t : ℝ} (ht_pos : 0 < t)
    (ht_eq : t * (Real.tanh t + 1) = 1) : t = rthSlopeCritRoot :=
  existsUnique_rthSlopeCritRoot.unique ⟨ht_pos, ht_eq⟩
    ⟨rthSlopeCritRoot_pos, rthSlopeCritRoot_spec⟩

/-- Tight rational enclosure $0.639 < t^* < 0.640$ for `rthSlopeCritRoot`. -/
theorem rthSlopeCritRoot_bounds :
    639 / 1000 < rthSlopeCritRoot ∧ rthSlopeCritRoot < 640 / 1000 := by
  refine ⟨by by_contra! h; linarith [rthSlopeCritRoot_spec, slope_aux_lt_one_at_639,
    strictMonoOn_mul_tanh_add_one.monotoneOn rthSlopeCritRoot_pos.le (by norm_num) h],
    by by_contra! h; linarith [rthSlopeCritRoot_spec, one_lt_slope_aux_at_640,
    strictMonoOn_mul_tanh_add_one.monotoneOn (by norm_num) rthSlopeCritRoot_pos.le h]⟩

/-- The RTH approximant never exceeds $|x|$ for $c > 0$: $x \tanh(x / c) \le |x|$. -/
theorem rthApprox_le_abs {c : ℝ} (hc : 0 < c) (x : ℝ) : rthApprox c x ≤ |x| := by
  calc
    rthApprox c x = |rthApprox c x| := (abs_of_nonneg (rthApprox_nonneg hc x)).symm
    _ = |x| * |Real.tanh (x / c)| := by rw [rthApprox_def, abs_mul]
    _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (abs_tanh_lt_one _).le (abs_nonneg x)
    _ = |x| := mul_one _

/-- Nonnegativity of the RTH modulus approximation residual $|x| - x \tanh(x / c)$ for $c > 0$. -/
theorem sub_rthApprox_nonneg {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ |x| - rthApprox c x :=
  sub_nonneg.mpr (rthApprox_le_abs hc x)

private lemma unit_rth_error_le_crit {t : ℝ} (ht : 0 ≤ t) :
    t - t * Real.tanh t ≤ 2 * rthSlopeCritRoot - 1 := by
  let E : ℝ → ℝ := fun u ↦ u - u * Real.tanh u
  have hderiv : ∀ u : ℝ,
      HasDerivAt E ((1 - Real.tanh u) * (1 - u * (Real.tanh u + 1))) u := fun u ↦ by
    dsimp [E]
    convert (hasDerivAt_id' u).fun_sub ((hasDerivAt_id' u).fun_mul (hasDerivAt_tanh u)) using 1
    ring
  have hcrit_val : E rthSlopeCritRoot = 2 * rthSlopeCritRoot - 1 := by
    dsimp [E]; linarith [rthSlopeCritRoot_spec]
  rw [← hcrit_val]
  rcases le_total t rthSlopeCritRoot with hle | hge
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 rthSlopeCritRoot)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) (fun u hu ↦ ?_)
      ⟨ht, hle⟩ ⟨rthSlopeCritRoot_pos.le, le_rfl⟩ hle
    rw [interior_Icc] at hu; rw [(hderiv u).deriv]
    exact mul_nonneg (sub_pos.mpr (tanh_lt_one u)).le (sub_nonneg.mpr
      ((strictMonoOn_mul_tanh_add_one hu.1.le rthSlopeCritRoot_pos.le hu.2).trans_eq
        rthSlopeCritRoot_spec).le)
  · refine antitoneOn_of_deriv_nonpos (convex_Ici rthSlopeCritRoot)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) (fun u hu ↦ ?_)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hge) hge
    rw [interior_Ici] at hu; rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (tanh_lt_one u)).le (sub_nonpos.mpr
      (rthSlopeCritRoot_spec.symm.trans_lt (strictMonoOn_mul_tanh_add_one rthSlopeCritRoot_pos.le
        (rthSlopeCritRoot_pos.trans hu).le hu)).le)

/-- Exact uniform error bound $||x| - x \tanh(x / c)| \le (2 t^* - 1) c$ for $c > 0$. -/
theorem abs_abs_sub_rthApprox_le_crit {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |(|x| - rthApprox c x)| ≤ (2 * rthSlopeCritRoot - 1) * c := by
  rw [abs_of_nonneg (sub_rthApprox_nonneg hc x), ← rthApprox_abs, rthApprox_def]
  have hscale : |x| - |x| * Real.tanh (|x| / c) =
      (|x| / c - (|x| / c) * Real.tanh (|x| / c)) * c := by field_simp [hc.ne']
  rw [hscale]
  exact mul_le_mul_of_nonneg_right (unit_rth_error_le_crit (div_nonneg (abs_nonneg x) hc.le)) hc.le

/-- Attainment of the exact maximum error $(2 t^* - 1) c$ at $x = t^* c$ for $c > 0$. -/
theorem abs_abs_sub_rthApprox_crit_mul {c : ℝ} (hc : 0 < c) :
    |(|rthSlopeCritRoot * c| - rthApprox c (rthSlopeCritRoot * c))| =
      (2 * rthSlopeCritRoot - 1) * c := by
  have hx : 0 ≤ rthSlopeCritRoot * c := mul_nonneg rthSlopeCritRoot_pos.le hc.le
  rw [abs_of_nonneg (sub_rthApprox_nonneg hc _), abs_of_nonneg hx, rthApprox_def,
    mul_div_cancel_right₀ _ hc.ne']
  linear_combination -c * rthSlopeCritRoot_spec

/-- Uniform RTH modulus approximation bound $||x| - x \tanh(x / c)| \le 0.28 c$ for $c > 0$. -/
theorem abs_abs_sub_rthApprox_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |(|x| - rthApprox c x)| ≤ (28 / 100 : ℝ) * c := by
  refine (abs_abs_sub_rthApprox_le_crit hc x).trans ?_
  have hlt : 2 * rthSlopeCritRoot - 1 < 28 / 100 := by linarith [rthSlopeCritRoot_bounds.2]
  exact mul_le_mul_of_nonneg_right hlt.le hc.le

/-- Strict uniform bound $||x| - x \tanh(x / c)| < c$ for $c > 0$. -/
theorem abs_abs_sub_rthApprox_lt_self {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |(|x| - rthApprox c x)| < c := by
  refine (abs_abs_sub_rthApprox_le hc x).trans_lt ?_
  linarith

/-- Cubic-over-quadratic tail bound $|x| - x \tanh(x / c) \le 4 c^3 / (c + |x|)^2$ for $c > 0$
and all $x \in \mathbb{R}$. -/
theorem abs_sub_rthApprox_le_cube_div_sq {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |x| - rthApprox c x ≤ 4 * c ^ 3 / (c + |x|) ^ 2 := by
  set t : ℝ := |x| / c
  have ht : 0 ≤ t := div_nonneg (abs_nonneg x) hc.le
  have hexp : ∑ i ∈ Finset.range 4, (2 * t) ^ i / i.factorial ≤ Real.exp (2 * t) :=
    Real.sum_le_exp_of_nonneg (by positivity) 4
  have hpoly : 2 * t * (1 + t) ^ 2 ≤ 4 * (Real.exp (2 * t) + 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
    nlinarith [sq_nonneg t, pow_nonneg ht 3]
  have hd1 : 0 < Real.exp (2 * t) + 1 := by positivity
  have hd2 : 0 < (1 + t) ^ 2 := by positivity
  have hunit : 2 * t / (Real.exp (2 * t) + 1) ≤ 4 / (1 + t) ^ 2 :=
    (div_le_div_iff₀ hd1 hd2).mpr hpoly
  have hx_eq : |x| = c * t := by dsimp [t]; field_simp [hc.ne']
  have hlhs : |x| - rthApprox c x = c * (2 * t / (Real.exp (2 * t) + 1)) := by
    rw [← rthApprox_abs, rthApprox_def,
      show |x| - |x| * Real.tanh t = |x| * (1 - Real.tanh t) by ring, hx_eq, one_sub_tanh_eq]
    ring
  have hrhs : 4 * c ^ 3 / (c + |x|) ^ 2 = c * (4 / (1 + t) ^ 2) := by
    rw [hx_eq, show c + c * t = c * (1 + t) by ring, mul_pow]
    field_simp [hc.ne', hd2.ne']
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left hunit hc.le

/-- Absolute-value form of the cubic-over-quadratic tail bound:
$||x| - x \tanh(x / c)| \le 4 c^3 / (c + |x|)^2$ for $c > 0$. -/
theorem abs_abs_sub_rthApprox_le_cube_div_sq {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |(|x| - rthApprox c x)| ≤ 4 * c ^ 3 / (c + |x|) ^ 2 := by
  rw [abs_of_nonneg (sub_rthApprox_nonneg hc x)]
  exact abs_sub_rthApprox_le_cube_div_sq hc x

/-- Squared residual comparison $x^2 - (x \tanh(x / c))^2 < (x^2 + c^2) - x^2$ for $c > 0$. -/
theorem sq_sub_rthApprox_sq_lt {c : ℝ} (hc : 0 < c) (x : ℝ) :
    x ^ 2 - (rthApprox c x) ^ 2 < (x ^ 2 + c ^ 2) - x ^ 2 := by
  set u : ℝ := x / c
  have hu_le : |u| ≤ Real.sinh |u| := Real.self_le_sinh_iff.mpr (abs_nonneg u)
  have hsinh_sq : u ^ 2 ≤ (Real.sinh u) ^ 2 := by
    calc
      u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ (Real.sinh |u|) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu_le 2
      _ = |Real.sinh u| ^ 2 := by rw [Real.abs_sinh]
      _ = (Real.sinh u) ^ 2 := sq_abs _
  have hcosh_gt : u ^ 2 < (Real.cosh u) ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq u]
  have hc_pos : 0 < (Real.cosh u) ^ 2 := pow_pos (Real.cosh_pos u) 2
  have hx_eq : x ^ 2 = c ^ 2 * u ^ 2 := by dsimp [u]; field_simp [hc.ne']
  have hsech : x ^ 2 * (1 / (Real.cosh u) ^ 2) < c ^ 2 := by
    rw [hx_eq, mul_one_div, div_lt_iff₀ hc_pos]
    exact mul_lt_mul_of_pos_left hcosh_gt (sq_pos_of_pos hc)
  calc
    x ^ 2 - (rthApprox c x) ^ 2 = x ^ 2 * (1 - (Real.tanh u) ^ 2) := by dsimp [rthApprox, u]; ring
    _ = x ^ 2 * (1 / (Real.cosh u) ^ 2) := by rw [one_sub_tanh_sq_eq]
    _ < c ^ 2 := hsech
    _ = (x ^ 2 + c ^ 2) - x ^ 2 := by ring

/-- Pointwise strict accuracy improvement of `rthApprox` over `mqApprox` for all $x \in \mathbb{R}$
and $c > 0$: $||x| - x \tanh(x / c)| < ||x| - \sqrt{x^2 + c^2}|$. -/
theorem abs_abs_sub_rthApprox_lt_mqApprox {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |(|x| - rthApprox c x)| < |(|x| - mqApprox c x)| := by
  rw [abs_of_nonneg (sub_rthApprox_nonneg hc x), abs_sub_comm (|x|) (mqApprox c x),
    abs_of_nonneg (sub_nonneg.mpr (abs_le_mqApprox c x))]
  set t : ℝ := |x| / c
  have ht : 0 ≤ t := div_nonneg (abs_nonneg x) hc.le
  have hsqrt_le : Real.sqrt (t ^ 2 + 1) ≤ 1 + t ^ 2 / 2 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [sq_nonneg (t ^ 2)]⟩
  have hexp : ∑ i ∈ Finset.range 4, (2 * t) ^ i / i.factorial ≤ Real.exp (2 * t) :=
    Real.sum_le_exp_of_nonneg (by positivity) 4
  have hstrict : 2 * t * (Real.sqrt (t ^ 2 + 1) + t) < Real.exp (2 * t) + 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add_left hsqrt_le t) (by positivity : 0 ≤ 2 * t),
      pow_nonneg ht 3]
  have hd1 : 0 < Real.exp (2 * t) + 1 := by positivity
  have hd2 : 0 < Real.sqrt (t ^ 2 + 1) + t := by
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < t ^ 2 + 1)]
  have hunit : 2 * t / (Real.exp (2 * t) + 1) < 1 / (Real.sqrt (t ^ 2 + 1) + t) := by
    rwa [div_lt_div_iff₀ hd1 hd2, one_mul]
  have hx_eq : |x| = c * t := by dsimp [t]; field_simp [hc.ne']
  have ht_def : |x| / c = t := rfl
  have hlhs : |x| - rthApprox c x = c * (2 * t / (Real.exp (2 * t) + 1)) := by
    rw [← rthApprox_abs, rthApprox_def, ht_def, hx_eq,
      show c * t - c * t * Real.tanh t = (c * t) * (1 - Real.tanh t) by ring, one_sub_tanh_eq]
    ring
  have hrhs : mqApprox c x - |x| = c * (1 / (Real.sqrt (t ^ 2 + 1) + t)) := by
    have hmq_eq : mqApprox c x = c * Real.sqrt (t ^ 2 + 1) := by
      rw [mqApprox_def, ← sq_abs x, hx_eq, mul_pow,
        show c ^ 2 * t ^ 2 + c ^ 2 = c ^ 2 * (t ^ 2 + 1) by ring,
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    rw [hmq_eq, hx_eq, ← mul_sub]; congr 1; rw [eq_div_iff hd2.ne']
    nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ t ^ 2 + 1)]
  rw [hlhs, hrhs]; exact mul_lt_mul_of_pos_left hunit hc

/-- Small-shape-parameter limit
$\lim_{c \to 0^+} \frac{x \tanh(x / c) - |x|}{\sqrt{x^2 + c^2} - |x|} = 0$ for every
$x \in \mathbb{R}$. -/
theorem tendsto_rthApprox_sub_div_mqApprox_sub (x : ℝ) :
    Tendsto (fun c : ℝ ↦ (rthApprox c x - |x|) / (mqApprox c x - |x|)) (𝓝[>] 0) (𝓝 0) := by
  by_cases hx : x = 0
  · subst hx; simp [rthApprox_zero_right]
  · have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    let B : ℝ → ℝ := fun c ↦ 4 * c * (mqApprox c x + |x|) / x ^ 2
    have hB_lim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
      have hmq_cont : Continuous (fun c : ℝ ↦ mqApprox c x) := by unfold mqApprox; fun_prop
      have hlim_c : Tendsto (fun c : ℝ ↦ c) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hlim_mq : Tendsto (fun c : ℝ ↦ mqApprox c x + |x|) (𝓝[>] 0) (𝓝 (mqApprox 0 x + |x|)) :=
        ((hmq_cont.tendsto 0).mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
      have hnum := ((tendsto_const_nhds (x := (4 : ℝ)).mul hlim_c).mul hlim_mq).div_const (x ^ 2)
      simpa only [B, mul_zero, zero_mul, zero_div] using hnum
    have hB_neg : Tendsto (fun c ↦ -B c) (𝓝[>] 0) (𝓝 0) := by
      simpa only [neg_zero] using hB_lim.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hB_neg hB_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with c hc
      have hc_pos : 0 < c := hc
      have hd : 0 < mqApprox c x + |x| := by linarith [mqApprox_pos hc_pos x, hx_pos]
      have hsq : (mqApprox c x) ^ 2 = x ^ 2 + c ^ 2 := by
        rw [mqApprox_def, Real.sq_sqrt (by positivity)]
      have hmq_diff : mqApprox c x - |x| = c ^ 2 / (mqApprox c x + |x|) := by
        rw [eq_div_iff hd.ne']; nlinarith [sq_abs x]
      have hmq_pos : 0 < mqApprox c x - |x| := by
        rw [hmq_diff]; exact div_pos (sq_pos_of_pos hc_pos) hd
      have hrth_le : |x| - rthApprox c x ≤ 4 * c ^ 3 / x ^ 2 := by
        rw [← sq_abs x]
        exact (abs_sub_rthApprox_le_cube_div_sq hc_pos x).trans (by gcongr; linarith)
      have hquot : (|x| - rthApprox c x) / (mqApprox c x - |x|) ≤ B c := by
        calc (|x| - rthApprox c x) / (mqApprox c x - |x|)
            ≤ (4 * c ^ 3 / x ^ 2) / (c ^ 2 / (mqApprox c x + |x|)) := by
              rw [← hmq_diff]; exact div_le_div_of_nonneg_right hrth_le hmq_pos.le
          _ = B c := by dsimp [B]; field_simp [hc_pos.ne', hx2, hd.ne']
      linarith [show (rthApprox c x - |x|) / (mqApprox c x - |x|) =
        -((|x| - rthApprox c x) / (mqApprox c x - |x|)) by ring]
    · filter_upwards [self_mem_nhdsWithin] with c hc
      have hc_pos : 0 < c := hc
      have hdiv_nonpos : (rthApprox c x - |x|) / (mqApprox c x - |x|) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (rthApprox_le_abs hc_pos x))
          (sub_nonneg.mpr (abs_le_mqApprox c x))
      have hB_nn : 0 ≤ B c := by dsimp [B]; have := mqApprox_nonneg c x; positivity
      exact hdiv_nonpos.trans hB_nn

/-- Asymptotic superiority $x \tanh(x / c) - |x| = o(\sqrt{x^2 + c^2} - |x|)$ as $c \to 0^+$ for
every $x \in \mathbb{R}$. -/
theorem rthApprox_sub_abs_isLittleO_mqApprox_sub_abs (x : ℝ) :
    (fun c : ℝ ↦ rthApprox c x - |x|) =o[𝓝[>] 0] (fun c : ℝ ↦ mqApprox c x - |x|) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr (tendsto_rthApprox_sub_div_mqApprox_sub x)
  filter_upwards [self_mem_nhdsWithin] with c hc hzero
  have hc_pos : 0 < c := hc
  have heq : mqApprox c x = |x| := sub_eq_zero.mp hzero
  have hsq : x ^ 2 + c ^ 2 = x ^ 2 := by
    calc x ^ 2 + c ^ 2 = (mqApprox c x) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ = |x| ^ 2 := by rw [heq]
      _ = x ^ 2 := sq_abs x
  nlinarith [sq_pos_of_pos hc_pos]

/-! ### 3. Mittag-Leffler Expansion, Complete Monotonicity, Bernstein Property, and Theorem 2.3 -/

private lemma complex_inv_im_ofReal_add_mul_I (a b : ℝ) :
    (((a : ℂ) + (b : ℂ) * Complex.I)⁻¹).im = -b / (a ^ 2 + b ^ 2) := by
  rw [Complex.inv_im]
  have hns : Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = a ^ 2 + b ^ 2 := by
    simp [Complex.normSq_apply, sq]
  simp [hns]

/-- Mittag-Leffler partial-fraction series expansion of $r \tanh(r / c)$ for $c > 0$ and all
$r \in \mathbb{R}$:
$\sum_{k=0}^\infty \frac{8 c r^2}{(2k + 1)^2 \pi^2 c^2 + 4 r^2} = r \tanh(r / c)$. -/
theorem hasSum_rthApprox_mittagLeffler {c : ℝ} (hc : 0 < c) (r : ℝ) :
    HasSum (fun k : ℕ ↦ 8 * c * r ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 * c ^ 2 + 4 * r ^ 2))
      (rthApprox c r) := by
  let y : ℝ := (r / c) / Real.pi
  let z : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  have hz : z ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hre : ((n : ℂ)).re = z.re := congrArg Complex.re hn
    simp only [Complex.intCast_re, z, Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero] at hre
    have h2z : (2 * n : ℤ) = 1 := by exact_mod_cast (show (2 * n : ℝ) = 1 by linarith)
    omega
  have hcot_sub : Tendsto (fun N : ℕ ↦ (1 / z : ℂ) + ∑ j ∈ Finset.range N, cotTerm z j)
      atTop (𝓝 ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z))) := by
    simpa only [add_sub_cancel] using
      (tendsto_const_nhds (x := (1 / z : ℂ))).add (tendsto_logDeriv_euler_cot_sub hz)
  have htele : ∀ N : ℕ, (1 / z : ℂ) + ∑ j ∈ Finset.range N, cotTerm z j =
      (∑ k ∈ Finset.range N, (1 / (z + (k : ℂ)) + 1 / (z - ((k : ℂ) + 1)))) +
        1 / (z + (N : ℂ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]
      simp only [cotTerm, Nat.cast_add, Nat.cast_one]; ring
  have hrem : Tendsto (fun N : ℕ ↦ (1 / (z + (N : ℂ)) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ show ‖(1 / (z + (N : ℂ)) : ℂ)‖ ≤ ((N : ℝ) + 1 / 2)⁻¹ from ?_) ?_
    · rw [one_div, norm_inv]
      have hre_eq : (z + (N : ℂ)).re = (N : ℝ) + 1 / 2 := by simp [z]; ring
      exact inv_anti₀ (by positivity)
        ((le_of_eq hre_eq.symm).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    · exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have hpair_lim : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 / (z + (k : ℂ)) + 1 / (z - ((k : ℂ) + 1))))
      atTop (𝓝 ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z))) := by
    have h := hcot_sub.sub hrem; rw [sub_zero] at h
    exact h.congr fun N ↦ by rw [htele N, add_sub_cancel_right]
  have him_lim := (Complex.continuous_im.tendsto _).comp hpair_lim
  have hcot_val : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)).im =
      -Real.pi * Real.tanh (r / c) := by
    have hpz : (Real.pi : ℂ) * z = ((r / c : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 := by
      dsimp [z, y]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]; ring
    have hcot : Complex.cot ((Real.pi : ℂ) * z) = -((Real.tanh (r / c) : ℂ) * Complex.I) := by
      rw [hpz, Complex.cot, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two,
        Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
        Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]; ring
    rw [hcot]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im]; ring
  have hterm_im : ∀ k : ℕ, (1 / (z + (k : ℂ)) + 1 / (z - ((k : ℂ) + 1))).im =
      -8 * y / ((2 * (k : ℝ) + 1) ^ 2 + 4 * y ^ 2) := fun k ↦ by
    have hz1 : z + (k : ℂ) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      dsimp [z]; push_cast; ring
    have hz2 : z - ((k : ℂ) + 1) = ((-((k : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      dsimp [z]; push_cast; ring
    rw [Complex.add_im, one_div, one_div, hz1, hz2,
      complex_inv_im_ofReal_add_mul_I, complex_inv_im_ofReal_add_mul_I, neg_sq]
    have hd1 : ((k : ℝ) + 1 / 2) ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hd2 : (2 * (k : ℝ) + 1) ^ 2 + 4 * y ^ 2 ≠ 0 := by positivity
    field_simp [hd1, hd2]; ring
  have hreal_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      8 * c * r ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 * c ^ 2 + 4 * r ^ 2))
      atTop (𝓝 (rthApprox c r)) := by
    have hmul := him_lim.const_mul (-(r / Real.pi))
    rw [hcot_val, show -(r / Real.pi) * (-Real.pi * Real.tanh (r / c)) = rthApprox c r by
      rw [rthApprox_def]; field_simp [Real.pi_ne_zero]] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [Function.comp_apply, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hterm_im k]; dsimp [y]
    have hd1 : (2 * (k : ℝ) + 1) ^ 2 + 4 * (r / c / Real.pi) ^ 2 ≠ 0 := by positivity
    have hd2 : (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 * c ^ 2 + 4 * r ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hc.ne', hd1, hd2]
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity) _).mpr hreal_lim

/-- Radial square-root profile $f(s) = -\sqrt{s} \tanh(\sqrt{s} / c)$ associated with the negated
RTH kernel via $\psi(r) = -r \tanh(r / c) = f(r^2)$. -/
noncomputable def rthNegSqrtProfile (c s : ℝ) : ℝ := -Real.sqrt s * Real.tanh (Real.sqrt s / c)

/-- Definitional formula for `rthNegSqrtProfile`. -/
theorem rthNegSqrtProfile_def (c s : ℝ) :
    rthNegSqrtProfile c s = -Real.sqrt s * Real.tanh (Real.sqrt s / c) := by rfl

/-- Evaluation of `rthNegSqrtProfile` at $s = 0$. -/
@[simp, grind =]
theorem rthNegSqrtProfile_zero_right (c : ℝ) : rthNegSqrtProfile c 0 = 0 := by
  simp [rthNegSqrtProfile_def]

/-- Derivative profile $g(s) = -f'(s) = \frac{1}{2} s^{-1/2} \tanh(\sqrt{s}/c) +
\frac{1}{2c}(1 - \tanh^2(\sqrt{s}/c))$ on $(0, \infty)$. -/
noncomputable def rthSqrtDerivProfile (c s : ℝ) : ℝ :=
  (1 / 2) * s ^ (-(1 / 2 : ℝ)) * Real.tanh (Real.sqrt s / c) +
    (1 / (2 * c)) * (1 - (Real.tanh (Real.sqrt s / c)) ^ 2)

/-- Definitional formula for `rthSqrtDerivProfile`. -/
theorem rthSqrtDerivProfile_def (c s : ℝ) :
    rthSqrtDerivProfile c s = (1 / 2) * s ^ (-(1 / 2 : ℝ)) * Real.tanh (Real.sqrt s / c) +
      (1 / (2 * c)) * (1 - (Real.tanh (Real.sqrt s / c)) ^ 2) := by rfl

/-- Value of `rthSqrtDerivProfile` at $s = 0$: $1 / (2 c)$. -/
@[simp, grind =]
theorem rthSqrtDerivProfile_zero_right (c : ℝ) : rthSqrtDerivProfile c 0 = 1 / (2 * c) := by
  simp [rthSqrtDerivProfile_def]

/-- Exact derivative of $t \mapsto -f(t) = \sqrt{t} \tanh(\sqrt{t} / c)$ on $(0, \infty)$ for
$c > 0$. -/
theorem hasDerivAt_neg_rthNegSqrtProfile {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    HasDerivAt (fun t ↦ -rthNegSqrtProfile c t) (rthSqrtDerivProfile c s) s := by
  rw [show (fun t ↦ -rthNegSqrtProfile c t) = fun t ↦ Real.sqrt t * Real.tanh (Real.sqrt t / c) by
    ext t; simp [rthNegSqrtProfile_def]]
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt hs.ne'
  convert hsqrt.fun_mul (comp_hasDerivAt_tanh (hsqrt.div_const c)) using 1
  rw [rthSqrtDerivProfile_def, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr hs).ne', hc.ne']

private lemma isBernsteinFunction_mittagLefflerTerm {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    TauCeti.IsBernsteinFunction (fun s : ℝ ↦ 8 * c * s / (a + 4 * s)) := by
  have hden_pos : ∀ s : ℝ, 0 ≤ s → 0 < a + 4 * s := fun s hs ↦ by linarith
  have hderiv : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun t ↦ 8 * c * t / (a + 4 * t)) ((c * a / 2) * ((a / 4 + s)⁻¹) ^ 2) s :=
    fun s hs ↦ by
      have hd : a + 4 * s ≠ 0 := (hden_pos s hs.le).ne'
      have hd4 : a / 4 + s ≠ 0 := by linarith
      have hnum : HasDerivAt (fun t : ℝ ↦ 8 * c * t) (8 * c) s := by
        simpa using (hasDerivAt_id s).const_mul (8 * c)
      have hden : HasDerivAt (fun t : ℝ ↦ a + 4 * t) 4 s := by
        simpa using ((hasDerivAt_id s).const_mul 4).const_add a
      convert hnum.fun_div hden hd using 1
      rw [inv_eq_one_div]; field_simp [hd, hd4]; ring
  refine TauCeti.isBernsteinFunction_iff.mpr ⟨?_, ?_, fun s hs ↦ ?_, ?_⟩
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ (hden_pos s hs).ne'
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) fun s hs ↦ (hden_pos s hs.le).ne'
  · exact div_nonneg (by positivity) (hden_pos s hs).le
  · refine (((TauCeti.isCompletelyMonotone_inv_const_add (by positivity : 0 < a / 4)).pow 2).smul
      (by positivity : 0 ≤ c * a / 2)).isCompletelyMonotoneOnIoi.congr fun s hs ↦ ?_
    rw [(hderiv s hs).deriv]; simp [Pi.smul_apply, Pi.pow_apply, smul_eq_mul]

/-- The truncated non-negative profile $s \mapsto \mathbf{1}_{[0, \infty)}(s)\,(-f(s)) =
\mathbf{1}_{[0, \infty)}(s)\,\sqrt{s} \tanh(\sqrt{s} / c)$ is a Bernstein function for every
$c > 0$. -/
theorem isBernsteinFunction_neg_rthNegSqrtProfile {c : ℝ} (hc : 0 < c) :
    TauCeti.IsBernsteinFunction (fun s : ℝ ↦ if 0 ≤ s then -rthNegSqrtProfile c s else 0) := by
  let a : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 * c ^ 2
  let F : ℕ → ℝ → ℝ := fun k s ↦ 8 * c * s / (a k + 4 * s)
  have hF_bern : ∀ k : ℕ, TauCeti.IsBernsteinFunction (F k) :=
    fun k ↦ isBernsteinFunction_mittagLefflerTerm hc (by dsimp [a]; positivity)
  have hsum_one : Summable (fun k : ℕ ↦ F k 1) := by
    simpa [F, a] using (hasSum_rthApprox_mittagLeffler hc 1).summable
  refine (TauCeti.IsBernsteinFunction.tsum hF_bern one_pos hsum_one).congr fun s hs ↦ ?_
  have hs_nn : 0 ≤ s := hs
  simp only [hs_nn, ↓reduceIte, rthNegSqrtProfile_def, neg_mul, neg_neg]
  have hml := hasSum_rthApprox_mittagLeffler hc (Real.sqrt s)
  rw [Real.sq_sqrt hs_nn, rthApprox_def] at hml; exact hml.tsum_eq.symm

/-- Complete monotonicity on $(0, \infty)$ of the radial derivative profile
$g(s) = -f'(s)$ (`rthSqrtDerivProfile c`) for every $c > 0$. -/
theorem isCompletelyMonotoneOnIoi_rthSqrtDerivProfile {c : ℝ} (hc : 0 < c) :
    TauCeti.IsCompletelyMonotoneOnIoi (rthSqrtDerivProfile c) := by
  let B : ℝ → ℝ := fun s ↦ if 0 ≤ s then -rthNegSqrtProfile c s else 0
  refine (isBernsteinFunction_neg_rthNegSqrtProfile hc).deriv_isCompletelyMonotoneOnIoi.congr
    fun s hs ↦ ?_
  have hs_pos : 0 < s := hs
  have hev : B =ᶠ[𝓝 s] fun t ↦ -rthNegSqrtProfile c t := by
    filter_upwards [Ioi_mem_nhds hs_pos] with t ht
    exact ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt ht) h
  rw [hev.deriv_eq, (hasDerivAt_neg_rthNegSqrtProfile hc hs_pos).deriv]

/-- Explicit alternating-sign property $(-1)^l g^{(l)}(s) \ge 0$ for all $l \in \mathbb{N}$ and
$s > 0$ when $c > 0$. -/
theorem neg_one_pow_mul_iteratedDeriv_rthSqrtDerivProfile_nonneg {c : ℝ} (hc : 0 < c)
    (l : ℕ) {s : ℝ} (hs : 0 < s) :
    0 ≤ (-1) ^ l * iteratedDeriv l (rthSqrtDerivProfile c) s :=
  (isCompletelyMonotoneOnIoi_rthSqrtDerivProfile hc).neg_one_pow_mul_iteratedDeriv_nonneg l hs

/-- Conditional negative definiteness of the multivariate RTH radial kernel on $\mathbb{R}^d$ for
every dimension $d \in \mathbb{N}$ and shape parameter $c > 0$. -/
theorem isConditionallyNegDef_rthRadialKernel (d : ℕ) {c : ℝ} (hc : 0 < c) :
    TauCeti.IsConditionallyNegDef (rthRadialKernel d c) := by
  refine ((isBernsteinFunction_neg_rthNegSqrtProfile hc).isConditionallyNegDef_comp
    (TauCeti.isConditionallyNegDef_norm_sub_sq (V := EuclideanSpace ℝ (Fin d)))
    (fun x y ↦ sq_nonneg ‖x - y‖)).congr fun x y ↦ ?_
  simp [sq_nonneg ‖x - y‖, rthNegSqrtProfile_def, rthRadialKernel_def, Real.sqrt_sq (norm_nonneg _)]

private lemma integral_exp_neg_mul_Ioi {p : ℝ} (hp : 0 < p) :
    ∫ u : ℝ in Ioi 0, Real.exp (-p * u) = p⁻¹ := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-p * u) / p) (Real.exp (-p * x)) x := fun x _ ↦ by
    simpa [hp.ne'] using (((hasDerivAt_id x).const_mul p).neg.exp.neg.div_const p)
  have hlim : Tendsto (fun u : ℝ ↦ -Real.exp (-p * u) / p) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))).neg.div_const p
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) hlim]
  simp only [mul_zero, Real.exp_zero, zero_sub]; ring

private lemma resolvent_quadraticForm_pos {d N : ℕ} {b : ℝ} (hb : 0 < b)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    {lam : Fin (N + 1) → ℝ} (hlam : lam ≠ 0) :
    0 < ∑ i, ∑ j, lam i * lam j * (b + 4 * ‖x i - x j‖ ^ 2)⁻¹ := by
  let G : ℝ → ℝ := fun u ↦ Real.exp (-b * u) *
    ∑ i, ∑ j, lam i * lam j * RadialBasis.gaussianKernel (4 * u) (x i) (x j)
  have hterm_int : ∀ i j : Fin (N + 1),
      IntegrableOn (fun u : ℝ ↦ lam i * lam j *
        Real.exp (-(b + 4 * ‖x i - x j‖ ^ 2) * u)) (Ioi 0) := fun i j ↦
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < b + 4 * ‖x i - x j‖ ^ 2)).const_mul _
  have hpoint : ∀ u : ℝ, (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      lam i * lam j * Real.exp (-(b + 4 * ‖x i - x j‖ ^ 2) * u)) = G u := fun u ↦ by
    dsimp [G]; simp only [RadialBasis.gaussianKernel_def]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Real.exp (-(b + 4 * ‖x i - x j‖ ^ 2) * u) =
      Real.exp (-b * u) * Real.exp (-(4 * u) * ‖x i - x j‖ ^ 2) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  have hsum_int : IntegrableOn
      (fun u : ℝ ↦ ∑ i, ∑ j, lam i * lam j * Real.exp (-(b + 4 * ‖x i - x j‖ ^ 2) * u))
      (Ioi 0) := integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j
  have hG_int : IntegrableOn G (Ioi 0) := hsum_int.congr_fun (fun u _ ↦ hpoint u) measurableSet_Ioi
  have hident : (∑ i, ∑ j, lam i * lam j * (b + 4 * ‖x i - x j‖ ^ 2)⁻¹) =
      ∫ u : ℝ in Ioi 0, G u := by
    calc ∑ i, ∑ j, lam i * lam j * (b + 4 * ‖x i - x j‖ ^ 2)⁻¹
        = ∑ i, ∑ j, ∫ u : ℝ in Ioi 0,
            lam i * lam j * Real.exp (-(b + 4 * ‖x i - x j‖ ^ 2) * u) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [integral_const_mul,
              integral_exp_neg_mul_Ioi (by positivity : 0 < b + 4 * ‖x i - x j‖ ^ 2)]
      _ = ∫ u : ℝ in Ioi 0,
            ∑ i, ∑ j, lam i * lam j * Real.exp (-(b + 4 * ‖x i - x j‖ ^ 2) * u) := by
          symm; rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
          exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hterm_int i j
      _ = ∫ u : ℝ in Ioi 0, G u := setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hpoint u
  have hG_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < G u := fun u hu ↦
    mul_pos (Real.exp_pos _) ((Matrix.isStrictlyCPD_iff.mp
      (RadialBasis.isStrictlyCPD_bot_gaussianKernel
        (V := EuclideanSpace ℝ (Fin d)) (by linarith [mem_Ioi.mp hu] : 0 < 4 * u))).2
      N x hx lam hlam (by simp))
  rw [hident]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] G :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ (hG_pos u hu).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hG_int,
    Set.inter_eq_right.mpr fun u hu ↦ (hG_pos u hu).ne', Real.volume_Ioi]; simp

/-- Strict conditional positive definiteness of order $1$ (with respect to
$\Pi_0(\mathbb{R}^d) = \mathrm{span}\{1\}$) of the negated RTH radial kernel on $\mathbb{R}^d$
for every dimension $d \in \mathbb{N}$ and shape parameter $c > 0$. -/
theorem isStrictlyCPD_neg_rthRadialKernel (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Matrix.IsStrictlyCPD (RadialBasis.euclideanPolySubspace d 0)
      (fun x y ↦ -rthRadialKernel d c x y) := by
  rw [Matrix.isStrictlyCPD_iff]
  refine ⟨fun x y ↦ by rw [rthRadialKernel_symm], fun N x hx lam hlam hann ↦ ?_⟩
  have hsum0 : ∑ j, lam j = 0 := by
    simpa using hann (fun _ ↦ 1) (RadialBasis.const_mem_euclideanPolySubspace d 0 1)
  have hpair0 : ∑ i, ∑ j, lam i * lam j = 0 := by
    rw [show (∑ i, ∑ j, lam i * lam j) = (∑ i, lam i) * (∑ j, lam j) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm,
      hsum0, zero_mul]
  let a : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 * c ^ 2
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by dsimp [a]; positivity
  let Q : ℕ → ℝ := fun k ↦ (2 * c * a k) *
    ∑ i, ∑ j, lam i * lam j * (a k + 4 * ‖x i - x j‖ ^ 2)⁻¹
  have hQ_eq : ∀ k : ℕ, Q k = ∑ i, ∑ j,
      (-lam i * lam j) * (8 * c * ‖x i - x j‖ ^ 2 / (a k + 4 * ‖x i - x j‖ ^ 2)) := fun k ↦ by
    have hterm : ∀ i j : Fin (N + 1),
        (-lam i * lam j) * (8 * c * ‖x i - x j‖ ^ 2 / (a k + 4 * ‖x i - x j‖ ^ 2)) =
          lam i * lam j * (-2 * c) +
            (2 * c * a k) * (lam i * lam j * (a k + 4 * ‖x i - x j‖ ^ 2)⁻¹) := fun i j ↦ by
      set D : ℝ := a k + 4 * ‖x i - x j‖ ^ 2
      have hd : D ≠ 0 := by dsimp [D]; linarith [ha_pos k, sq_nonneg ‖x i - x j‖]
      apply mul_right_cancel₀ hd
      calc
        (-lam i * lam j) * (8 * c * ‖x i - x j‖ ^ 2 / D) * D
          = (-lam i * lam j) * (8 * c * ‖x i - x j‖ ^ 2) := by rw [mul_assoc, div_mul_cancel₀ _ hd]
        _ = lam i * lam j * (-2 * c) * (a k + 4 * ‖x i - x j‖ ^ 2) +
              (2 * c * a k) * lam i * lam j * 1 := by ring
        _ = (lam i * lam j * (-2 * c) + (2 * c * a k) * (lam i * lam j * D⁻¹)) * D := by
              rw [← inv_mul_cancel₀ hd]; dsimp [D]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hpair0, zero_mul,
      zero_add]
    rfl
  have hHasSum : HasSum Q (∑ i, ∑ j, lam i * lam j * -rthRadialKernel d c (x i) (x j)) := by
    rw [show Q = _ from funext hQ_eq]
    refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
    simpa [a, rthRadialKernel_eq_rthApprox, mul_neg, neg_mul] using
      (hasSum_rthApprox_mittagLeffler hc ‖x i - x j‖).mul_left (-lam i * lam j)
  have hQ_pos : ∀ k : ℕ, 0 < Q k := fun k ↦
    mul_pos (by positivity) (resolvent_quadraticForm_pos (ha_pos k) hx hlam)
  exact (hQ_pos 0).trans_le (le_hasSum hHasSum 0 fun k _ ↦ (hQ_pos k).le)

/-! ### 4. Collocation Matrix Spectral Signature and Invertibility -/

/-- The symmetric RTH RBF collocation matrix $A = [\|x_i - x_j\| \tanh(\|x_i - x_j\| / c)]$ for
scattered nodes $x : \mathrm{Fin}\,n \to \mathbb{R}^d$. -/
noncomputable def rthCollocationMatrix (d n : ℕ) (c : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ rthRadialKernel d c (x i) (x j)

/-- Definitional formula for `rthCollocationMatrix`. -/
theorem rthCollocationMatrix_def (d n : ℕ) (c : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    rthCollocationMatrix d n c x = Matrix.of fun i j ↦ rthRadialKernel d c (x i) (x j) := by rfl

/-- Matrix entry evaluation for `rthCollocationMatrix`. -/
@[simp, grind =]
theorem rthCollocationMatrix_apply (d n : ℕ) (c : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    rthCollocationMatrix d n c x i j = rthRadialKernel d c (x i) (x j) := by rfl

/-- Symmetry (`Matrix.IsHermitian`) of `rthCollocationMatrix`. -/
theorem isHermitian_rthCollocationMatrix (d n : ℕ) (c : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (rthCollocationMatrix d n c x).IsHermitian := by
  ext i j; simp [rthCollocationMatrix_apply, rthRadialKernel_symm]

private lemma quadraticForm_eq_sum_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i, ∑ j, v i * v j * A i j) =
      ∑ k, hA.eigenvalues k * ⟪hA.eigenvectorBasis k, v⟫_ℝ ^ 2 := by
  let b := hA.eigenvectorBasis
  have hb := orthonormal_iff_ite.mp b.orthonormal
  have hv : v = ∑ k, ⟪b k, v⟫_ℝ • b k := (b.sum_repr' v).symm
  have hAv : Matrix.toEuclideanLin A v = ∑ k, (hA.eigenvalues k * ⟪b k, v⟫_ℝ) • b k := by
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis k, WithLp.toLp_smul,
      smul_smul, mul_comm]
  have hinner : ⟪v, Matrix.toEuclideanLin A v⟫_ℝ = ∑ k, hA.eigenvalues k * ⟪b k, v⟫_ℝ ^ 2 := by
    conv_lhs => rw [hAv]; conv in v => rw [hv]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [real_inner_smul_left, real_inner_smul_right, hb]; simp; ring
    · intro l _ hlk; rw [real_inner_smul_left, real_inner_smul_right, hb]; simp [hlk.symm]
    · exact fun hk ↦ (hk (Finset.mem_univ k)).elim
  rw [← hinner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    dotProduct_comm]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rthCollocation_spectral_counts (d : ℕ) {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    Fintype.card {i : Fin n // 0 < (isHermitian_rthCollocationMatrix d n c x).eigenvalues i} = 1 ∧
      Fintype.card
        {i : Fin n // 0 ≤ (isHermitian_rthCollocationMatrix d n c x).eigenvalues i} = 1 := by
  let A := rthCollocationMatrix d n c x
  let hA := isHermitian_rthCollocationMatrix d n c x
  let b := hA.eigenvectorBasis
  have hb := orthonormal_iff_ite.mp b.orthonormal
  let μ := hA.eigenvalues
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hex_pos : ∃ k : Fin n, 0 < μ k := by
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hQv_pos : 0 < ∑ i, ∑ j, v i * v j * A i j := by
      have hterm_nn : ∀ i j : Fin n, 0 ≤ v i * v j * A i j := fun i j ↦ by
        simp [v, A, rthRadialKernel_nonneg d hc]
      have h01_pos : 0 < v i₀ * v i₁ * A i₀ i₁ := by
        simp only [v, one_mul, A, rthCollocationMatrix_apply, rthRadialKernel_def]
        have hnorm : 0 < ‖x i₀ - x i₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hi₀₁))
        exact mul_pos hnorm (tanh_pos_iff.mpr (div_pos hnorm hc))
      exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)
        ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ hterm_nn i₀ j)
          ⟨i₁, Finset.mem_univ i₁, h01_pos⟩⟩
    rw [quadraticForm_eq_sum_eigenvalues hA v] at hQv_pos
    by_contra! hall
    linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦
      mul_nonpos_of_nonpos_of_nonneg (hall k) (sq_nonneg ⟪b k, v⟫_ℝ)]
  let Spos : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 0 < μ k
  let Snn : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 0 ≤ μ k
  have hSnn_le_one : Snn.card ≤ 1 := by
    by_contra! hgt
    obtain ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩ := Finset.one_lt_card.mp hgt
    let s₁ : ℝ := ∑ i, (b k₁) i
    let s₂ : ℝ := ∑ i, (b k₂) i
    let v : EuclideanSpace ℝ (Fin n) := if s₁ = 0 then b k₁ else s₂ • b k₁ - s₁ • b k₂
    have hv_ne : v ≠ 0 := by
      dsimp [v]; split_ifs with hs₁
      · exact b.orthonormal.ne_zero k₁
      · intro hv0
        have hin : ⟪b k₂, s₂ • b k₁ - s₁ • b k₂⟫_ℝ = 0 := by rw [hv0, inner_zero_right]
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hb, hb] at hin
        exact hs₁ (by simpa [hk₁₂.symm] using hin)
    have hv_sum0 : ∑ i, v i = 0 := by
      dsimp [v]; split_ifs with hs₁
      · exact hs₁
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]; dsimp [s₁, s₂]; ring
    have hQv_nn : 0 ≤ ∑ k, μ k * ⟪b k, v⟫_ℝ ^ 2 := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      by_cases hk : k = k₁ ∨ k = k₂
      · rcases hk with rfl | rfl
        · exact mul_nonneg (Finset.mem_filter.mp hk₁).2 (sq_nonneg _)
        · exact mul_nonneg (Finset.mem_filter.mp hk₂).2 (sq_nonneg _)
      · push Not at hk
        have horth : ⟪b k, v⟫_ℝ = 0 := by
          dsimp [v]; split_ifs
          · exact b.orthonormal.2 hk.1
          · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
              b.orthonormal.2 hk.1, b.orthonormal.2 hk.2]; ring
        simp [horth]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hv_fun_ne : (fun i : Fin (m + 1) ↦ v i) ≠ 0 := fun h0 ↦
      hv_ne (PiLp.ext fun i ↦ congrFun h0 i)
    have hann : ∀ p ∈ RadialBasis.euclideanPolySubspace d 0, ∑ j, v j * p (x j) = 0 := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨⟨α, hα⟩, rfl⟩ := hu
        have hα0 : α = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hα)
        simp [hα0, hv_sum0]
      | zero => simp
      | add p₁ p₂ _ _ h₁ h₂ => simp [mul_add, Finset.sum_add_distrib, h₁, h₂]
      | smul r p₁ _ h₁ =>
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show (∑ j, v j * (r * p₁ (x j))) = r * ∑ j, v j * p₁ (x j) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, h₁, mul_zero]
    have hcpd := (Matrix.isStrictlyCPD_iff.mp (isStrictlyCPD_neg_rthRadialKernel d hc)).2
      m x hx (fun i ↦ v i) hv_fun_ne hann
    have hneg_eq : (∑ i, ∑ j, v i * v j * -rthRadialKernel d c (x i) (x j)) =
        -∑ i, ∑ j, v i * v j * A i j := by simp [A, mul_neg, Finset.sum_neg_distrib]
    rw [hneg_eq, quadraticForm_eq_sum_eigenvalues hA v] at hcpd; linarith
  obtain ⟨k₀, hk₀⟩ := hex_pos
  have hk₀_pos : k₀ ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩
  have hsub : Spos ⊆ Snn := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.le⟩
  have h1_le : 1 ≤ Spos.card := Finset.one_le_card.mpr ⟨k₀, hk₀_pos⟩
  have hsub_le : Spos.card ≤ Snn.card := Finset.card_le_card hsub
  exact ⟨(Fintype.card_subtype _).trans (le_antisymm (hsub_le.trans hSnn_le_one) h1_le),
    (Fintype.card_subtype _).trans (le_antisymm hSnn_le_one (h1_le.trans hsub_le))⟩

/-- For $n \ge 2$ distinct nodes in $\mathbb{R}^d$ and $c > 0$, the RTH collocation matrix has
exactly $1$ positive eigenvalue. -/
theorem card_pos_eigenvalues_rthCollocationMatrix (d : ℕ) {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : 0 < c) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    Fintype.card
      {i : Fin n // 0 < (isHermitian_rthCollocationMatrix d n c x).eigenvalues i} = 1 :=
  (rthCollocation_spectral_counts d hn hc hx).1

/-- For $n \ge 2$ distinct nodes in $\mathbb{R}^d$ and $c > 0$, the RTH collocation matrix has
exactly $n - 1$ negative eigenvalues. -/
theorem card_neg_eigenvalues_rthCollocationMatrix (d : ℕ) {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : 0 < c) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    Fintype.card
      {i : Fin n // (isHermitian_rthCollocationMatrix d n c x).eigenvalues i < 0} = n - 1 := by
  have hcompl := Fintype.card_subtype_compl
    (fun i : Fin n ↦ 0 ≤ (isHermitian_rthCollocationMatrix d n c x).eigenvalues i)
  simpa only [not_le, Fintype.card_fin, (rthCollocation_spectral_counts d hn hc hx).2] using hcompl

/-- Invertibility (`IsUnit`) of the RTH collocation matrix on $n \ge 2$ distinct nodes in
$\mathbb{R}^d$ for every $c > 0$. -/
theorem isUnit_rthCollocationMatrix (d : ℕ) {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    IsUnit (rthCollocationMatrix d n c x) := by
  let hA := isHermitian_rthCollocationMatrix d n c x
  obtain ⟨hpos, hnn⟩ := rthCollocation_spectral_counts d hn hc hx
  rw [Fintype.card_subtype] at hpos hnn
  let Spos : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < hA.eigenvalues i
  let Snn : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 ≤ hA.eigenvalues i
  have hsub : Spos ⊆ Snn := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.le⟩
  have hset_eq : Spos = Snn := Finset.eq_of_subset_of_card_le hsub (hpos.trans hnn.symm).ge
  have hne_zero : ∀ i : Fin n, hA.eigenvalues i ≠ 0 := fun i h0 ↦ by
    have hi_nn : i ∈ Snn := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0.ge⟩
    rw [← hset_eq] at hi_nn; exact (Finset.mem_filter.mp hi_nn).2.ne' h0
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hA.det_eq_prod_eigenvalues]
  simpa using Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne_zero i

/-! ### 5. First & Second Derivatives, Asymptotic Tables, and Shape Intervals -/

/-- Exact first derivative of `mqBasis c x₀` for $c \ne 0$. -/
theorem hasDerivAt_mqBasis {c : ℝ} (hc : c ≠ 0) (x₀ x : ℝ) :
    HasDerivAt (mqBasis c x₀) ((x - x₀) / mqBasis c x₀ x) x := by
  have hpos : 0 < (x - x₀) ^ 2 + c ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  have hd : HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ 2 + c ^ 2) (2 * (x - x₀)) x := by
    convert (((hasDerivAt_id' x).sub_const x₀).fun_pow 2).add_const (c ^ 2) using 1; ring
  change HasDerivAt (fun t : ℝ ↦ Real.sqrt ((t - x₀) ^ 2 + c ^ 2)) _ x
  convert hd.sqrt hpos.ne' using 1
  rw [mqBasis_def]; field_simp [(Real.sqrt_pos.mpr hpos).ne']

/-- Closed-form first derivative `deriv (mqBasis c x₀) x` for $c \ne 0$. -/
theorem deriv_mqBasis {c : ℝ} (hc : c ≠ 0) (x₀ x : ℝ) :
    deriv (mqBasis c x₀) x = (x - x₀) / mqBasis c x₀ x :=
  (hasDerivAt_mqBasis hc x₀ x).deriv

/-- Closed-form second derivative `deriv (deriv (mqBasis c x₀)) x` for $c \ne 0$. -/
theorem deriv_deriv_mqBasis {c : ℝ} (hc : c ≠ 0) (x₀ x : ℝ) :
    deriv (deriv (mqBasis c x₀)) x = c ^ 2 / (mqBasis c x₀ x) ^ 3 := by
  have hpos : 0 < (x - x₀) ^ 2 + c ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  have hmq_ne : mqBasis c x₀ x ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [funext (deriv_mqBasis hc x₀)]
  have hd : HasDerivAt (fun t ↦ (t - x₀) / mqBasis c x₀ t) (c ^ 2 / (mqBasis c x₀ x) ^ 3) x := by
    convert ((hasDerivAt_id' x).sub_const x₀).fun_div (hasDerivAt_mqBasis hc x₀ x) hmq_ne using 1
    have hsq : (mqBasis c x₀ x) ^ 2 = (x - x₀) ^ 2 + c ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hmq_ne]; nlinarith
  exact hd.deriv

/-- Global $C^n$ smoothness of `mqBasis c x₀` for $c \ne 0$. -/
theorem contDiff_mqBasis {c : ℝ} (hc : c ≠ 0) (x₀ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (mqBasis c x₀) :=
  (contDiff_mqApprox hc).comp (contDiff_id.sub contDiff_const)

/-- Exact first derivative of `rthBasis c x₀` for $c \ne 0$. -/
theorem hasDerivAt_rthBasis {c : ℝ} (hc : c ≠ 0) (x₀ x : ℝ) :
    HasDerivAt (rthBasis c x₀)
      (Real.tanh ((x - x₀) / c) + ((x - x₀) / c) * (1 - (Real.tanh ((x - x₀) / c)) ^ 2)) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
  change HasDerivAt (fun t ↦ (t - x₀) * Real.tanh ((t - x₀) / c)) _ x
  convert hsub.fun_mul (comp_hasDerivAt_tanh (hsub.div_const c)) using 1; field_simp [hc]

/-- Closed-form first derivative `deriv (rthBasis c x₀) x` for $c \ne 0$. -/
theorem deriv_rthBasis {c : ℝ} (hc : c ≠ 0) (x₀ x : ℝ) :
    deriv (rthBasis c x₀) x =
      Real.tanh ((x - x₀) / c) + ((x - x₀) / c) * (1 - (Real.tanh ((x - x₀) / c)) ^ 2) :=
  (hasDerivAt_rthBasis hc x₀ x).deriv

/-- Closed-form second derivative `deriv (deriv (rthBasis c x₀)) x` for $c \ne 0$. -/
theorem deriv_deriv_rthBasis {c : ℝ} (hc : c ≠ 0) (x₀ x : ℝ) :
    deriv (deriv (rthBasis c x₀)) x =
      2 * (1 / c) * (1 - (Real.tanh ((x - x₀) / c)) ^ 2) -
        2 * ((x - x₀) / c ^ 2) * Real.tanh ((x - x₀) / c) *
          (1 - (Real.tanh ((x - x₀) / c)) ^ 2) := by
  rw [funext (deriv_rthBasis hc x₀)]
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - x₀) / c) (1 / c) x := by
    simpa using ((hasDerivAt_id x).sub_const x₀).div_const c
  have htanh := comp_hasDerivAt_tanh hlin
  have h1sub : HasDerivAt (fun t ↦ 1 - (Real.tanh ((t - x₀) / c)) ^ 2)
      (-(2 * Real.tanh ((x - x₀) / c) * ((1 - (Real.tanh ((x - x₀) / c)) ^ 2) * (1 / c)))) x := by
    convert (htanh.pow 2).const_sub 1 using 1; ring
  convert (htanh.fun_add (hlin.fun_mul h1sub)).deriv using 1; field_simp [hc]; ring

/-- Limit $\lim_{x \to x_0} \sqrt{(x - x_0)^2 + c^2} = c$ for $c \ge 0$. -/
theorem tendsto_mqBasis_nhds_center {c : ℝ} (hc : 0 ≤ c) (x₀ : ℝ) :
    Tendsto (mqBasis c x₀) (𝓝 x₀) (𝓝 c) := by
  have hcont : Continuous (mqBasis c x₀) := by unfold mqBasis; fun_prop
  simpa [mqBasis_self hc x₀] using hcont.tendsto x₀

/-- Limit $\lim_{x \to x_0} (x - x_0) \tanh((x - x_0) / c) = 0$. -/
theorem tendsto_rthBasis_nhds_center (c x₀ : ℝ) : Tendsto (rthBasis c x₀) (𝓝 x₀) (𝓝 0) := by
  have hcont : Continuous (rthBasis c x₀) := (continuous_id.sub continuous_const).mul
    (continuous_tanh.comp ((continuous_id.sub continuous_const).div_const c))
  simpa [rthBasis_self c x₀] using hcont.tendsto x₀

/-- Limit $\lim_{c \to 0} \sqrt{(x - x_0)^2 + c^2} = |x - x_0|$. -/
theorem tendsto_mqBasis_nhds_zero (x₀ x : ℝ) :
    Tendsto (fun c : ℝ ↦ mqBasis c x₀ x) (𝓝 0) (𝓝 |x - x₀|) := by
  have hcont : Continuous (fun c : ℝ ↦ mqBasis c x₀ x) := by unfold mqBasis; fun_prop
  simpa [mqBasis_def, Real.sqrt_sq_eq_abs] using hcont.tendsto 0

/-- Right-hand limit $\lim_{c \to 0^+} \sqrt{(x - x_0)^2 + c^2} = |x - x_0|$. -/
theorem tendsto_mqBasis_nhdsGT_zero (x₀ x : ℝ) :
    Tendsto (fun c : ℝ ↦ mqBasis c x₀ x) (𝓝[>] 0) (𝓝 |x - x₀|) :=
  (tendsto_mqBasis_nhds_zero x₀ x).mono_left nhdsWithin_le_nhds

/-- Right-hand limit $\lim_{c \to 0^+} (x - x_0) \tanh((x - x_0) / c) = |x - x_0|$. -/
theorem tendsto_rthBasis_nhdsGT_zero (x₀ x : ℝ) :
    Tendsto (fun c : ℝ ↦ rthBasis c x₀ x) (𝓝[>] 0) (𝓝 |x - x₀|) :=
  tendsto_rthApprox_nhdsGT_zero (x - x₀)

/-- Asymptotic slope $\lim_{x \to +\infty} \phi'_{MQ}(x) = 1$ for $c > 0$. -/
theorem tendsto_deriv_mqBasis_atTop {c : ℝ} (hc : 0 < c) (x₀ : ℝ) :
    Tendsto (deriv (mqBasis c x₀)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun u : ℝ ↦ u / Real.sqrt (u ^ 2 + c ^ 2)) atTop (𝓝 1) := by
    have hsq : Tendsto (fun u : ℝ ↦ 1 + (c / u) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop tendsto_id).pow 2)
    have hinv : Tendsto (fun u : ℝ ↦ (Real.sqrt (1 + (c / u) ^ 2))⁻¹) atTop (𝓝 1) := by
      simpa using ((Real.continuous_sqrt.tendsto _).comp hsq).inv₀ (by simp)
    refine hinv.congr' ?_
    filter_upwards [Ioi_mem_atTop 0] with u hu
    have hu_pos : 0 < u := hu
    rw [show u ^ 2 + c ^ 2 = u ^ 2 * (1 + (c / u) ^ 2) by field_simp [hu_pos.ne'],
      Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu_pos.le]; field_simp [hu_pos.ne']
  exact (h1.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr fun x ↦
    (deriv_mqBasis hc.ne' x₀ x).symm

/-- Asymptotic slope $\lim_{x \to -\infty} \phi'_{MQ}(x) = -1$ for $c > 0$. -/
theorem tendsto_deriv_mqBasis_atBot {c : ℝ} (hc : 0 < c) (x₀ : ℝ) :
    Tendsto (deriv (mqBasis c x₀)) atBot (𝓝 (-1)) := by
  refine (((tendsto_deriv_mqBasis_atTop hc (-x₀)).comp tendsto_neg_atBot_atTop).neg).congr
    fun x ↦ ?_
  simp only [Function.comp_apply, deriv_mqBasis hc.ne', mqBasis_def]
  rw [show (-x - -x₀) ^ 2 = (x - x₀) ^ 2 by ring]; ring

private lemma tendsto_mul_one_sub_tanh_sq_atTop :
    Tendsto (fun t : ℝ ↦ t * (1 - (Real.tanh t) ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun t : ℝ ↦ 8 / (1 + t) ^ 2) atTop (𝓝 0) from ?_)
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact mul_nonneg ht (one_sub_tanh_sq_pos t).le
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    have h1 : t * (1 - Real.tanh t) ≤ 4 / (1 + t) ^ 2 := by
      have h := abs_sub_rthApprox_le_cube_div_sq one_pos t
      rw [abs_of_nonneg ht, rthApprox_def, div_one] at h; linarith
    rw [show t * (1 - (Real.tanh t) ^ 2) = (t * (1 - Real.tanh t)) * (1 + Real.tanh t) by ring]
    calc (t * (1 - Real.tanh t)) * (1 + Real.tanh t) ≤ (4 / (1 + t) ^ 2) * 2 :=
        mul_le_mul h1 (by linarith [tanh_lt_one t]) (by linarith [neg_one_lt_tanh t])
          (by positivity)
      _ = 8 / (1 + t) ^ 2 := by ring
  · have hlin : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
    have htop : Tendsto (fun t : ℝ ↦ (1 + t) ^ 2) atTop atTop :=
      (hlin.atTop_mul_atTop₀ hlin).congr fun t ↦ (sq (1 + t)).symm
    have hm := tendsto_const_nhds (x := (8 : ℝ)).mul htop.inv_tendsto_atTop
    rw [mul_zero] at hm; exact hm.congr fun t ↦ (div_eq_mul_inv 8 _).symm

/-- Asymptotic slope $\lim_{x \to +\infty} \phi'_{RTH}(x) = 1$ for $c > 0$. -/
theorem tendsto_deriv_rthBasis_atTop {c : ℝ} (hc : 0 < c) (x₀ : ℝ) :
    Tendsto (deriv (rthBasis c x₀)) atTop (𝓝 1) := by
  have hlin : Tendsto (fun x : ℝ ↦ (x - x₀) / c) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hc
  have hsum : Tendsto (fun t : ℝ ↦ Real.tanh t + t * (1 - (Real.tanh t) ^ 2)) atTop (𝓝 (1 + 0)) :=
    tendsto_tanh_atTop.add tendsto_mul_one_sub_tanh_sq_atTop
  rw [add_zero] at hsum; exact (hsum.comp hlin).congr fun x ↦ (deriv_rthBasis hc.ne' x₀ x).symm

/-- Asymptotic slope $\lim_{x \to -\infty} \phi'_{RTH}(x) = -1$ for $c > 0$. -/
theorem tendsto_deriv_rthBasis_atBot {c : ℝ} (hc : 0 < c) (x₀ : ℝ) :
    Tendsto (deriv (rthBasis c x₀)) atBot (𝓝 (-1)) := by
  refine (((tendsto_deriv_rthBasis_atTop hc (-x₀)).comp tendsto_neg_atBot_atTop).neg).congr
    fun x ↦ ?_
  simp only [Function.comp_apply, deriv_rthBasis hc.ne']
  rw [show (-x - -x₀) / c = -((x - x₀) / c) by ring, tanh_neg_eq, neg_sq]; ring

private lemma strictMonoOn_mul_tanh : StrictMonoOn (fun t : ℝ ↦ t * Real.tanh t) (Ici 0) := by
  intro t₁ ht₁ t₂ _ hlt
  calc t₁ * Real.tanh t₁ ≤ t₁ * Real.tanh t₂ :=
      mul_le_mul_of_nonneg_left (strictMono_tanh hlt).le ht₁
    _ < t₂ * Real.tanh t₂ :=
      mul_lt_mul_of_pos_right hlt (tanh_pos_iff.mpr (lt_of_le_of_lt ht₁ hlt))

private lemma inflection_aux_lt_one_at_1199 :
    (1199 / 1000 : ℝ) * Real.tanh (1199 / 1000) < 1 := by
  have hexp_third := (Real.exp_bound' (x := 1199 / 1500) (by norm_num) (by norm_num)
    (n := 6) (by decide)).trans_lt (show _ < (2225 / 1000 : ℝ) by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hexp_cube : Real.exp (2 * (1199 / 1000 : ℝ)) = Real.exp (1199 / 1500) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hexp_lt : Real.exp (2 * (1199 / 1000 : ℝ)) < 2199 / 199 := by
    rw [hexp_cube]; nlinarith [(Real.exp_pos (1199 / 1500)).le, sq_nonneg (Real.exp (1199 / 1500))]
  rw [tanh_eq_exp_div_exp, mul_div_assoc', div_lt_one (by positivity)]; linarith

private lemma one_lt_inflection_aux_at_1200 :
    1 < (1200 / 1000 : ℝ) * Real.tanh (1200 / 1000) := by
  have hexp_gt : 11 < Real.exp (2 * (1200 / 1000 : ℝ)) := by
    rw [show (2 : ℝ) * (1200 / 1000) = 12 / 5 by norm_num]
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  rw [tanh_eq_exp_div_exp, mul_div_assoc', one_lt_div (by positivity)]; linarith

/-- Existence and uniqueness of the positive inflection root $\xi > 0$ satisfying
$\xi \tanh \xi = 1$. -/
theorem existsUnique_rthInflectionRoot : ∃! ξ : ℝ, 0 < ξ ∧ ξ * Real.tanh ξ = 1 := by
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩ := intermediate_value_Icc (by norm_num)
    (continuous_id.mul continuous_tanh).continuousOn
    ⟨inflection_aux_lt_one_at_1199.le, one_lt_inflection_aux_at_1200.le⟩
  have hξ₀_pos : 0 < ξ₀ := lt_of_lt_of_le (by norm_num) hξ₀_mem.1
  exact ⟨ξ₀, ⟨hξ₀_pos, hξ₀_eq⟩, fun ξ ⟨hξ_pos, hξ_eq⟩ ↦
    strictMonoOn_mul_tanh.injOn hξ_pos.le hξ₀_pos.le (hξ_eq.trans hξ₀_eq.symm)⟩

/-- The unique positive inflection root $\xi \approx 1.199678640$ satisfying $\xi \tanh \xi = 1$. -/
noncomputable def rthInflectionRoot : ℝ := Classical.choose existsUnique_rthInflectionRoot.exists

/-- Definitional unfolding of `rthInflectionRoot`. -/
theorem rthInflectionRoot_def :
    rthInflectionRoot = Classical.choose existsUnique_rthInflectionRoot.exists := by rfl

/-- Positivity of `rthInflectionRoot`. -/
theorem rthInflectionRoot_pos : 0 < rthInflectionRoot :=
  (Classical.choose_spec existsUnique_rthInflectionRoot.exists).1

/-- Defining equation $\xi \tanh \xi = 1$ for `rthInflectionRoot`. -/
@[simp, grind =]
theorem rthInflectionRoot_spec : rthInflectionRoot * Real.tanh rthInflectionRoot = 1 :=
  (Classical.choose_spec existsUnique_rthInflectionRoot.exists).2

/-- Uniqueness characterization of `rthInflectionRoot` among positive solutions of
$\xi \tanh \xi = 1$. -/
theorem rthInflectionRoot_eq {ξ : ℝ} (hξ_pos : 0 < ξ)
    (hξ_eq : ξ * Real.tanh ξ = 1) : ξ = rthInflectionRoot :=
  existsUnique_rthInflectionRoot.unique ⟨hξ_pos, hξ_eq⟩
    ⟨rthInflectionRoot_pos, rthInflectionRoot_spec⟩

/-- Tight rational enclosure $1.199 < \xi < 1.200$ for `rthInflectionRoot`. -/
theorem rthInflectionRoot_bounds :
    1199 / 1000 < rthInflectionRoot ∧ rthInflectionRoot < 1200 / 1000 := by
  refine ⟨by by_contra! h; linarith [rthInflectionRoot_spec, inflection_aux_lt_one_at_1199,
    strictMonoOn_mul_tanh.monotoneOn rthInflectionRoot_pos.le (by norm_num) h],
    by by_contra! h; linarith [rthInflectionRoot_spec, one_lt_inflection_aux_at_1200,
    strictMonoOn_mul_tanh.monotoneOn (by norm_num) rthInflectionRoot_pos.le h]⟩

/-- Strict ordering $t^* < \xi$ between `rthSlopeCritRoot` and `rthInflectionRoot`. -/
theorem rthSlopeCritRoot_lt_rthInflectionRoot : rthSlopeCritRoot < rthInflectionRoot := by
  linarith [rthSlopeCritRoot_bounds.2, rthInflectionRoot_bounds.1]

/-- Strict positivity of the second derivative of `mqBasis` on all of $\mathbb{R}$ for $c > 0$. -/
theorem deriv_deriv_mqBasis_pos {c : ℝ} (hc : 0 < c) (x₀ x : ℝ) :
    0 < deriv (deriv (mqBasis c x₀)) x := by
  rw [deriv_deriv_mqBasis hc.ne' x₀ x]
  have hpos : 0 < mqBasis c x₀ x := mqApprox_pos hc (x - x₀); positivity

/-- Strict monotonicity of the first derivative of `mqBasis` on all of $\mathbb{R}$ for $c > 0$. -/
theorem strictMono_deriv_mqBasis {c : ℝ} (hc : 0 < c) (x₀ : ℝ) :
    StrictMono (deriv (mqBasis c x₀)) :=
  strictMono_of_deriv_pos (deriv_deriv_mqBasis_pos hc x₀)

private lemma deriv_deriv_rthBasis_factored {c : ℝ} (hc : c ≠ 0) (x₀ x : ℝ) :
    deriv (deriv (rthBasis c x₀)) x =
      (2 / c) * (1 - (Real.tanh ((x - x₀) / c)) ^ 2) *
        (1 - ((x - x₀) / c) * Real.tanh ((x - x₀) / c)) := by
  rw [deriv_deriv_rthBasis hc x₀ x]; field_simp [hc]

private lemma mul_tanh_abs (t : ℝ) : t * Real.tanh t = |t| * Real.tanh |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, tanh_neg_eq, neg_mul_neg]

/-- Exact characterization of the convexity locus of `rthBasis c x₀` for $c > 0$:
$\phi''_j(x) \ge 0$ if and only if $x - x_0 \in [-c \xi, c \xi]$. -/
theorem deriv_deriv_rthBasis_nonneg_iff {c : ℝ} (hc : 0 < c) (x₀ x : ℝ) :
    0 ≤ deriv (deriv (rthBasis c x₀)) x ↔
      x - x₀ ∈ Icc (-c * rthInflectionRoot) (c * rthInflectionRoot) := by
  rw [deriv_deriv_rthBasis_factored hc.ne' x₀ x]
  set t : ℝ := (x - x₀) / c
  have hpos : 0 < (2 / c) * (1 - (Real.tanh t) ^ 2) :=
    mul_pos (by positivity) (one_sub_tanh_sq_pos t)
  rw [mul_nonneg_iff_of_pos_left hpos, sub_nonneg, mul_tanh_abs, ← rthInflectionRoot_spec,
    strictMonoOn_mul_tanh.le_iff_le (abs_nonneg t) rthInflectionRoot_pos.le]
  dsimp [t]; rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, mul_comm, abs_le, neg_mul, ← mem_Icc]

/-- Strict negativity of the second derivative of `rthBasis c x₀` outside $[-c \xi, c \xi]$ for
$c > 0$. -/
theorem deriv_deriv_rthBasis_neg_of_lt {c : ℝ} (hc : 0 < c) {x₀ x : ℝ}
    (hx : c * rthInflectionRoot < |x - x₀|) :
    deriv (deriv (rthBasis c x₀)) x < 0 := by
  rw [← not_le, deriv_deriv_rthBasis_nonneg_iff hc x₀ x, mem_Icc]
  rcases lt_abs.mp hx with h1 | h2 <;> intro h <;> linarith [h.1, h.2]

/-- Strict monotonicity of `deriv (rthBasis c x₀)` on $[x_0 - c \xi, x_0 + c \xi]$ for $c > 0$. -/
theorem strictMonoOn_deriv_rthBasis {c : ℝ} (hc : 0 < c) (x₀ : ℝ) :
    StrictMonoOn (deriv (rthBasis c x₀))
      (Icc (x₀ - c * rthInflectionRoot) (x₀ + c * rthInflectionRoot)) := by
  have hcd : ContDiff ℝ 2 (rthBasis c x₀) := contDiff_rthBasis hc.ne' x₀
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hcd.continuous_deriv (by decide)).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [deriv_deriv_rthBasis_factored hc.ne' x₀ x]
  set t : ℝ := (x - x₀) / c
  refine mul_pos (mul_pos (by positivity) (one_sub_tanh_sq_pos t)) (sub_pos.mpr ?_)
  have habs_lt : |t| < rthInflectionRoot := by
    dsimp [t]; rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc]
    exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [mul_tanh_abs, ← rthInflectionRoot_spec]
  exact strictMonoOn_mul_tanh (abs_nonneg t) rthInflectionRoot_pos.le habs_lt

/-- Global characterization of the unit-slope locus $|\phi'_j(x)| \le 1$ of `rthBasis c x₀` for
$c > 0$: $|\phi'_j(x)| \le 1$ if and only if $x - x_0 \in [-c t^*, c t^*]$. -/
theorem abs_deriv_rthBasis_le_one_iff {c : ℝ} (hc : 0 < c) (x₀ x : ℝ) :
    |deriv (rthBasis c x₀) x| ≤ 1 ↔
      x - x₀ ∈ Icc (-c * rthSlopeCritRoot) (c * rthSlopeCritRoot) := by
  rw [deriv_rthBasis hc.ne' x₀ x]
  set t : ℝ := (x - x₀) / c
  let ψ : ℝ → ℝ := fun u ↦ Real.tanh u + u * (1 - (Real.tanh u) ^ 2)
  have hψ_odd : ψ (-t) = -ψ t := by dsimp [ψ]; rw [tanh_neg_eq, neg_sq]; ring
  have hψ_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ ψ u := fun u hu ↦
    add_nonneg (tanh_nonneg_iff.mpr hu) (mul_nonneg hu (one_sub_tanh_sq_pos u).le)
  have habs_ψ : |ψ t| = ψ |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (hψ_nn t ht)]
    · rw [abs_of_nonpos ht, ← neg_neg (ψ t), ← hψ_odd, abs_neg,
        abs_of_nonneg (hψ_nn (-t) (neg_nonneg.mpr ht))]
  change |ψ t| ≤ 1 ↔ _; rw [habs_ψ]
  have hfac : ψ |t| - 1 = (1 - Real.tanh |t|) * (|t| * (Real.tanh |t| + 1) - 1) := by
    dsimp [ψ]; ring
  have h1pos : 0 < 1 - Real.tanh |t| := sub_pos.mpr (tanh_lt_one |t|)
  have hiff : ψ |t| ≤ 1 ↔ |t| ≤ rthSlopeCritRoot := by
    have hsign : ψ |t| - 1 ≤ 0 ↔ |t| * (Real.tanh |t| + 1) ≤ 1 := by
      rw [hfac]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos h1pos.le (by linarith)⟩
    rw [← sub_nonpos, hsign]
    exact ⟨fun h ↦ (strictMonoOn_mul_tanh_add_one.le_iff_le (abs_nonneg t)
      rthSlopeCritRoot_pos.le).mp (h.trans rthSlopeCritRoot_spec.symm.le),
      fun h ↦ (strictMonoOn_mul_tanh_add_one.monotoneOn (abs_nonneg t)
        rthSlopeCritRoot_pos.le h).trans_eq rthSlopeCritRoot_spec⟩
  rw [hiff]; dsimp [t]
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, mul_comm, abs_le, neg_mul, ← mem_Icc]

/-- At $x = x_0 + c$ ($c > 0$), the first derivative of `rthBasis c x₀` strictly exceeds $1$. -/
theorem deriv_rthBasis_at_add_gt_one {c : ℝ} (hc : 0 < c) (x₀ : ℝ) :
    1 < deriv (rthBasis c x₀) (x₀ + c) := by
  rw [deriv_rthBasis hc.ne' x₀ (x₀ + c), add_sub_cancel_left, div_self hc.ne']
  nlinarith [mul_pos (sub_pos.mpr (tanh_lt_one 1)) (tanh_pos_iff.mpr one_pos)]

end Papers.arxiv_2106_05714
