module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Affouf, "A Remark on Mathieu's Series",
   arXiv:2109.13919 (v1), https://arxiv.org/abs/2109.13919. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2109_13919.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.LeftRight

/-!
# Integral Representations and Two-Sided Bounds for Mathieu's Series

This module formalizes Zmorovitch's Laplace-integral derivation of Mathieu's series, the
Fermi–Dirac integral representation of the alternating Mathieu series, the higher derivatives and
Taylor negativity of the Bernoulli quotient $x / (e^x - 1)$, the three-fold integration-by-parts
identity, and Affouf's sharp two-sided bounds for Mathieu's series in M. Affouf,
*A Remark on Mathieu's Series* (`arXiv:2109.13919v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_13919.integral_exp_neg_mul_cos`,
  `Papers.arxiv_2109_13919.integral_mul_exp_neg_mul_sin`: Laplace-cosine and differentiated
  Laplace-sine improper integrals on $(0, \infty)$.
- `Papers.arxiv_2109_13919.integral_div_exp_sub_one_mul_sin_sqrt`,
  `Papers.arxiv_2109_13919.integral_div_exp_add_one_mul_sin_sqrt`: Bose–Einstein (Zmorovitch)
  and Fermi–Dirac integral representations of `mathieuSeries` and `alternatingMathieuSeries`.
- `Papers.arxiv_2109_13919.bernoulliQuotientDeriv_eq`,
  `Papers.arxiv_2109_13919.deriv_bernoulliQuotientDeriv_eq`,
  `Papers.arxiv_2109_13919.deriv_deriv_bernoulliQuotientDeriv_eq_three_terms`,
  `Papers.arxiv_2109_13919.deriv_deriv_bernoulliQuotientDeriv_eq`: exact rational-exponential
  formulas for $f(x)$, $f'(x)$, and $f''(x)$ where $f(x) = (x / (e^x - 1))'$.
- `Papers.arxiv_2109_13919.hasSum_bernoulliNumerator_taylor`,
  `Papers.arxiv_2109_13919.bernoulliNumerator_neg`,
  `Papers.arxiv_2109_13919.deriv_deriv_bernoulliQuotientDeriv_neg`: power-series expansion and
  strict negativity of $f''(x)$ on $(0, \infty)$.
- `Papers.arxiv_2109_13919.tendsto_deriv_bernoulliQuotientDeriv_nhdsNE_zero`,
  `Papers.arxiv_2109_13919.integral_deriv_deriv_bernoulliQuotientDeriv`: punctured limit
  $\lim_{x \to 0} f'(x) = \frac{1}{6}$ and integral $\int_0^\infty f''(x)\,dx = -\frac{1}{6}$.
- `Papers.arxiv_2109_13919.mathieuSeries_eq_one_div_two_mul_add_integral`: three-fold
  integration-by-parts identity
  $F(h) = \frac{1}{2h} + \frac{1}{2h^2} \int_0^\infty f''(x)(1 - \cos(\sqrt{h}\,x))\,dx$.
- `Papers.arxiv_2109_13919.mathieuSeries_lt_one_div_two_mul`,
  `Papers.arxiv_2109_13919.one_div_two_mul_sub_one_div_six_mul_sq_lt_mathieuSeries`,
  `Papers.arxiv_2109_13919.mathieuSeries_bounds`: the sharp two-sided inequality
  $\frac{1}{2h} - \frac{1}{6h^2} < F(h) < \frac{1}{2h}$ for all $h > 0$.

## Source correspondence

- `arXiv:2109.13919v1`, `` (line 42): `tsum_two_mul_lt_one_div`,
  `not_tsum_two_mul_lt_one_div_two_mul_one`, `not_forall_pos_tsum_two_mul_lt_one_div_two_mul`.
- `arXiv:2109.13919v1`, `` (line 49) and line 115: `mathieuSeries_lt_one_div_two_mul`.
- `arXiv:2109.13919v1`, `` (line 62): `integrableOn_exp_neg_mul_cos`,
  `integral_exp_neg_mul_cos`.
- `arXiv:2109.13919v1`, `` (lines 67–70): `integral_exp_neg_nat_mul_cos_sqrt`,
  `hasDerivAt_integral_exp_neg_nat_mul_cos_sqrt`.
- `arXiv:2109.13919v1`, `` (line 73): `integrableOn_mul_exp_neg_mul_sin`,
  `integral_mul_exp_neg_mul_sin`, `integral_mul_exp_neg_nat_mul_sin_sqrt`.
- `arXiv:2109.13919v1`, `` (line 80): `integral_mul_tsum_exp_neg_mul_sin_sqrt`.
- `arXiv:2109.13919v1`, `` (line 84) and line 189:
  `integrableOn_div_exp_sub_one_mul_sin_sqrt`, `integral_div_exp_sub_one_mul_sin_sqrt`,
  `integral_div_exp_add_one_mul_sin_sqrt`.
- `arXiv:2109.13919v1`, `` (lines 90–92) and line 104: `bernoulliQuotientDeriv_eq`,
  `deriv_bernoulliQuotientDeriv_eq`, `deriv_deriv_bernoulliQuotientDeriv_eq_three_terms`,
  `deriv_deriv_bernoulliQuotientDeriv_eq`.
- `arXiv:2109.13919v1`, `` (line 98): `mathieuSeries_eq_one_div_two_mul_add_integral`.
- `arXiv:2109.13919v1`, lines 110–112: `hasSum_bernoulliNumerator_taylor`,
  `bernoulliNumerator_neg`, `deriv_deriv_bernoulliQuotientDeriv_neg`.
- `arXiv:2109.13919v1`, lines 120–128: `tendsto_deriv_bernoulliQuotientDeriv_nhdsNE_zero`,
  `one_div_two_mul_sub_one_div_six_mul_sq_lt_mathieuSeries`, `mathieuSeries_bounds`,
  `one_third_lt_mathieuSeries_one_and_lt_one_half`.
- `arXiv:2109.13919v1`, lines 189–193: `tendsto_alternatingMathieuSeries_atTop_nhds_zero`.

## Formalization Notes

- `arXiv:2109.13919v1`, `` (line 42): Mathieu's historical inequality is stated with RHS
  $\frac{1}{2h}$ on $\sum_{n=1}^{\infty} \frac{2n}{(n^2 + h)^2}$ rather than $\frac{1}{h}$. At
  $h = 1$, twice `mathieuSeries 1` exceeds $\frac{2}{3}$, refuting $< \frac{1}{2}$
  (`not_tsum_two_mul_lt_one_div_two_mul_one`); the corrected bound `< 1 / h` is
  `tsum_two_mul_lt_one_div`.
- `arXiv:2109.13919v1`, `` (lines 91–92) and line 104: in the intermediate formulas for
  $f'(x)$ and $f''(x)$, line 91 prints $2 x e^x / (e^x - 1)^3$ in place of
  $2 x e^{2x} / (e^x - 1)^3$, line 92 prints a minus sign instead of a plus sign before
  $(6 x e^{2x} + 6 e^{2x}) / (e^x - 1)^3$, and line 104 omits the overall factor $e^x$ in the
  numerator of $f''(x)$. Counterexamples at $x = \log 2 > 0$ (and for all $x > 0$ on line 104) are
  `deriv_bernoulliQuotientDeriv_log_two_ne_printed`,
  `deriv_deriv_bernoulliQuotientDeriv_log_two_ne_printed_three_terms`, and
  `deriv_deriv_bernoulliQuotientDeriv_ne_printed_single_frac`.
- `arXiv:2109.13919v1`, line 110: the leading Taylor expansion of $(3 - x) e^{2x} - 4 x e^x - x - 3$
  is printed as $-x^5 / 10 [1 + x + \frac{23}{126} x^2 + \frac{1}{14} x^3 + \cdots]$ instead of
  $-x^5 / 30 [1 + x + \frac{23}{42} x^2 + \frac{3}{14} x^3 + \cdots]$; the all-orders Maclaurin
  series (`hasSum_bernoulliNumerator_taylor`) has strictly negative coefficients in every degree
  $k + 5 \ge 5$, confirming strict negativity on $(0, \infty)$ while establishing the leading ratio
  $-1 / 30$ (`tendsto_bernoulliNumerator_div_pow_five`,
  `not_tendsto_bernoulliNumerator_div_pow_five_neg_one_tenth`).
-/

public section

namespace Papers.arxiv_2109_13919

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### Section 1: Laplace-cosine and differentiated Laplace-sine integrals -/

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.exp (-a * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

private lemma tendsto_mul_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-a * x)) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_one]

private lemma hasDerivAt_exp_neg_mul (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a * Real.exp (-a * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-a)).exp

private lemma hasDerivAt_antideriv_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(a * t + 1) * Real.exp (-a * t) / a ^ 2)
      (x * Real.exp (-a * x)) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ -(a * t + 1)) (-a) x := by
    refine (((hasDerivAt_id' x).const_mul a).add_const 1).neg.congr_deriv ?_
    ring
  refine ((hd1.mul (hasDerivAt_exp_neg_mul a x)).div_const (a ^ 2)).congr_deriv ?_
  field_simp [ha.ne']
  ring

private lemma tendsto_antideriv_mul_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ -(a * x + 1) * Real.exp (-a * x) / a ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun x : ℝ ↦ (-a * (x * Real.exp (-a * x)) - Real.exp (-a * x)) / a ^ 2) atTop (𝓝 0) := by
    simpa using (((tendsto_mul_exp_neg_mul_atTop ha).const_mul (-a)).sub
      (tendsto_exp_neg_mul_atTop ha)).div_const (a ^ 2)
  exact hlim.congr fun x ↦ by ring

private lemma integrableOn_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-a * x)) (Set.Ioi (0 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_antideriv_mul_exp_neg_mul ha x)
    (fun _ hx ↦ mul_nonneg (mem_Ioi.mp hx).le (Real.exp_pos _).le)
    (tendsto_antideriv_mul_exp_neg_mul_atTop ha)

private lemma integral_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-a * x) = 1 / a ^ 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_antideriv_mul_exp_neg_mul ha x)
    (integrableOn_mul_exp_neg_mul ha) (tendsto_antideriv_mul_exp_neg_mul_atTop ha)]
  simp only [mul_zero, zero_add, Real.exp_zero, mul_one, zero_sub]
  ring

/-- For every decay rate `a > 0` and frequency `b`, `x ↦ exp (-a * x) * cos (b * x)` is integrable
on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_cos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x) * Real.cos (b * x)) (Set.Ioi (0 : ℝ)) := by
  refine (exp_neg_integrableOn_Ioi 0 ha).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- Laplace-cosine integral on `(0, ∞)`: for `a > 0` and real `b`,
$\int_0^\infty e^{-a x} \cos(b x)\,dx = \frac{a}{a^2 + b^2}$. -/
theorem integral_exp_neg_mul_cos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) * Real.cos (b * x) = a / (a ^ 2 + b ^ 2) := by
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  let G : ℝ → ℝ := fun x ↦
    Real.exp (-a * x) * (b * Real.sin (b * x) - a * Real.cos (b * x)) / (a ^ 2 + b ^ 2)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt G (Real.exp (-a * x) * Real.cos (b * x)) x := by
    intro x _
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (b * t)) (b * Real.cos (b * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul b).sin
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (b * t)) (-b * Real.sin (b * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul b).cos
    have htrig : HasDerivAt (fun t : ℝ ↦ b * Real.sin (b * t) - a * Real.cos (b * t))
        (b * (b * Real.cos (b * x)) - a * (-b * Real.sin (b * x))) x :=
      (hsin.const_mul b).sub (hcos.const_mul a)
    refine (((hasDerivAt_exp_neg_mul a x).mul htrig).div_const (a ^ 2 + b ^ 2)).congr_deriv ?_
    field_simp [hden.ne']
    ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hbd : Tendsto (fun x : ℝ ↦ (|b| + a) / (a ^ 2 + b ^ 2) * Real.exp (-a * x))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop ha).const_mul ((|b| + a) / (a ^ 2 + b ^ 2))
    refine squeeze_zero_norm (fun x ↦ ?_) hbd
    have htrig_le : |b * Real.sin (b * x) - a * Real.cos (b * x)| ≤ |b| + a := by
      calc
        |b * Real.sin (b * x) - a * Real.cos (b * x)|
          ≤ |b * Real.sin (b * x)| + |a * Real.cos (b * x)| := abs_sub _ _
        _ = |b| * |Real.sin (b * x)| + a * |Real.cos (b * x)| := by
          rw [abs_mul, abs_mul, abs_of_pos ha]
        _ ≤ |b| * 1 + a * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
        _ = |b| + a := by ring
    rw [Real.norm_eq_abs]
    dsimp [G]
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
    calc
      Real.exp (-a * x) * |b * Real.sin (b * x) - a * Real.cos (b * x)| / (a ^ 2 + b ^ 2)
        ≤ Real.exp (-a * x) * (|b| + a) / (a ^ 2 + b ^ 2) := by gcongr
      _ = (|b| + a) / (a ^ 2 + b ^ 2) * Real.exp (-a * x) := by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul_cos ha b) hlim]
  simp only [G, mul_zero, Real.sin_zero, Real.cos_zero, mul_one, Real.exp_zero, zero_sub]
  ring

/-- Specialization of the Laplace-cosine integral to positive integer decay rate `n ≥ 1` and
frequency `√h` with `h > 0`:
$\int_0^\infty e^{-n x} \cos(\sqrt{h}\,x)\,dx = \frac{n}{n^2 + h}$. -/
theorem integral_exp_neg_nat_mul_cos_sqrt {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * x) * Real.cos (Real.sqrt h * x) =
      (n : ℝ) / ((n : ℝ) ^ 2 + h) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [integral_exp_neg_mul_cos hn_pos (Real.sqrt h), Real.sq_sqrt hh.le]

/-- Differentiation with respect to `h > 0` of the Laplace-cosine integral with integer decay rate
`n ≥ 1`, yielding derivative $-n / (n^2 + h)^2$. -/
theorem hasDerivAt_integral_exp_neg_nat_mul_cos_sqrt {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * x) * Real.cos (Real.sqrt t * x))
      (-(n : ℝ) / ((n : ℝ) ^ 2 + h) ^ 2) h := by
  have hden : (n : ℝ) ^ 2 + h ≠ 0 := by positivity
  have hrat : HasDerivAt (fun t : ℝ ↦ (n : ℝ) / ((n : ℝ) ^ 2 + t))
      (-(n : ℝ) / ((n : ℝ) ^ 2 + h) ^ 2) h := by
    have hd := (hasDerivAt_const h (n : ℝ)).div ((hasDerivAt_id' h).const_add ((n : ℝ) ^ 2)) hden
    exact hd.congr_deriv (by ring)
  refine hrat.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hh] with t ht
  exact integral_exp_neg_nat_mul_cos_sqrt hn ht

/-- For every decay rate `a > 0` and frequency `b`, `x ↦ x * exp (-a * x) * sin (b * x)` is
integrable on `(0, ∞)`. -/
theorem integrableOn_mul_exp_neg_mul_sin {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-a * x) * Real.sin (b * x)) (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_mul_exp_neg_mul ha).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- Differentiated Laplace-sine integral on `(0, ∞)`: for `a > 0` and real `b`,
$\int_0^\infty x e^{-a x} \sin(b x)\,dx = \frac{2 a b}{(a^2 + b^2)^2}$. -/
theorem integral_mul_exp_neg_mul_sin {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-a * x) * Real.sin (b * x) =
      2 * a * b / (a ^ 2 + b ^ 2) ^ 2 := by
  set D : ℝ := a ^ 2 + b ^ 2
  have hD : 0 < D := by positivity
  let P : ℝ → ℝ := fun x ↦
    D * x * (a * Real.sin (b * x) + b * Real.cos (b * x)) +
      (a ^ 2 - b ^ 2) * Real.sin (b * x) + 2 * a * b * Real.cos (b * x)
  let F : ℝ → ℝ := fun x ↦ -Real.exp (-a * x) * P x / D ^ 2
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (x * Real.exp (-a * x) * Real.sin (b * x)) x := by
    intro x _
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (b * t)) (b * Real.cos (b * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul b).sin
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (b * t)) (-b * Real.sin (b * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul b).cos
    have hlin : HasDerivAt (fun t : ℝ ↦ D * t) D x := by
      simpa using (hasDerivAt_id x).const_mul D
    have hP : HasDerivAt P
        (D * (a * Real.sin (b * x) + b * Real.cos (b * x)) +
          D * x * (a * (b * Real.cos (b * x)) + b * (-b * Real.sin (b * x))) +
          (a ^ 2 - b ^ 2) * (b * Real.cos (b * x)) +
          2 * a * b * (-b * Real.sin (b * x))) x :=
      ((hlin.mul ((hsin.const_mul a).add (hcos.const_mul b))).add
        (hsin.const_mul (a ^ 2 - b ^ 2))).add (hcos.const_mul (2 * a * b))
    have hexp_neg : HasDerivAt (fun t : ℝ ↦ -Real.exp (-a * t)) (a * Real.exp (-a * x)) x :=
      (hasDerivAt_exp_neg_mul a x).neg.congr_deriv (by ring)
    refine ((hexp_neg.mul hP).div_const (D ^ 2)).congr_deriv ?_
    dsimp [P, D]
    field_simp [hD.ne']
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    set C₁ : ℝ := D * (a + |b|) / D ^ 2
    set C₂ : ℝ := (|a ^ 2 - b ^ 2| + 2 * a * |b|) / D ^ 2
    have hbound_lim : Tendsto
        (fun x : ℝ ↦ C₁ * (x * Real.exp (-a * x)) + C₂ * Real.exp (-a * x)) atTop (𝓝 0) := by
      simpa using ((tendsto_mul_exp_neg_mul_atTop ha).const_mul C₁).add
        ((tendsto_exp_neg_mul_atTop ha).const_mul C₂)
    refine squeeze_zero_norm' ?_ hbound_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hP_le : |P x| ≤ D * (a + |b|) * x + (|a ^ 2 - b ^ 2| + 2 * a * |b|) := by
      have h1 : |a * Real.sin (b * x) + b * Real.cos (b * x)| ≤ a + |b| := by
        calc
          |a * Real.sin (b * x) + b * Real.cos (b * x)|
            ≤ |a * Real.sin (b * x)| + |b * Real.cos (b * x)| := abs_add_le _ _
          _ = a * |Real.sin (b * x)| + |b| * |Real.cos (b * x)| := by
            rw [abs_mul, abs_mul, abs_of_pos ha]
          _ ≤ a * 1 + |b| * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_cos_le_one _
          _ = a + |b| := by ring
      have h2 : |(a ^ 2 - b ^ 2) * Real.sin (b * x) + 2 * a * b * Real.cos (b * x)| ≤
          |a ^ 2 - b ^ 2| + 2 * a * |b| := by
        have h2a : |(a ^ 2 - b ^ 2) * Real.sin (b * x)| ≤ |a ^ 2 - b ^ 2| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        have h2b : |2 * a * b * Real.cos (b * x)| ≤ 2 * a * |b| := by
          have h2a_pos : 0 < 2 * a := by positivity
          rw [show 2 * a * b * Real.cos (b * x) = (2 * a) * (b * Real.cos (b * x)) by ring,
            abs_mul, abs_of_pos h2a_pos, abs_mul, ← mul_assoc]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        exact (abs_add_le _ _).trans (add_le_add h2a h2b)
      dsimp [P]
      calc
        |D * x * (a * Real.sin (b * x) + b * Real.cos (b * x)) +
            (a ^ 2 - b ^ 2) * Real.sin (b * x) + 2 * a * b * Real.cos (b * x)|
          = |D * x * (a * Real.sin (b * x) + b * Real.cos (b * x)) +
              ((a ^ 2 - b ^ 2) * Real.sin (b * x) + 2 * a * b * Real.cos (b * x))| := by ring_nf
        _ ≤ |D * x * (a * Real.sin (b * x) + b * Real.cos (b * x))| +
              |(a ^ 2 - b ^ 2) * Real.sin (b * x) + 2 * a * b * Real.cos (b * x)| :=
            abs_add_le _ _
        _ = D * x * |a * Real.sin (b * x) + b * Real.cos (b * x)| +
              |(a ^ 2 - b ^ 2) * Real.sin (b * x) + 2 * a * b * Real.cos (b * x)| := by
            rw [abs_mul, abs_mul, abs_of_pos hD, abs_of_nonneg hx]
        _ ≤ D * x * (a + |b|) + (|a ^ 2 - b ^ 2| + 2 * a * |b|) := by gcongr
        _ = D * (a + |b|) * x + (|a ^ 2 - b ^ 2| + 2 * a * |b|) := by ring
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos hD 2)]
    calc
      Real.exp (-a * x) * |P x| / D ^ 2
        ≤ Real.exp (-a * x) * (D * (a + |b|) * x + (|a ^ 2 - b ^ 2| + 2 * a * |b|)) / D ^ 2 := by
          gcongr
      _ = C₁ * (x * Real.exp (-a * x)) + C₂ * Real.exp (-a * x) := by
          dsimp [C₁, C₂]
          ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_exp_neg_mul_sin ha b) hlim]
  simp only [F, P, mul_zero, Real.sin_zero, Real.cos_zero, mul_one, Real.exp_zero, zero_sub]
  ring

/-- Specialization of the differentiated Laplace-sine integral to integer decay rate `n ≥ 1` and
frequency `√h` with `h > 0`:
$\int_0^\infty x e^{-n x} \sin(\sqrt{h}\,x)\,dx = 2 \sqrt{h} \frac{n}{(n^2 + h)^2}$. -/
theorem integral_mul_exp_neg_nat_mul_sin_sqrt {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(n : ℝ) * x) * Real.sin (Real.sqrt h * x) =
      2 * Real.sqrt h * ((n : ℝ) / ((n : ℝ) ^ 2 + h) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [integral_mul_exp_neg_mul_sin hn_pos (Real.sqrt h), Real.sq_sqrt hh.le]
  ring

/-! ### Section 2: Geometric-series interchange and Zmorovitch's integral representation -/

private lemma summable_one_div_nat_add_one_sq :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
  have hbase : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase

private lemma summable_integral_norm_mul_exp_neg_mul_sin (b : ℝ) :
    Summable (fun n : ℕ ↦
      ∫ x in Set.Ioi (0 : ℝ), ‖x * Real.exp (-((n : ℝ) + 1) * x) * Real.sin (b * x)‖) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) summable_one_div_nat_add_one_sq
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← integral_mul_exp_neg_mul ha]
  refine setIntegral_mono_on
    (integrableOn_mul_exp_neg_mul_sin ha b).norm
    (integrableOn_mul_exp_neg_mul ha) measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private lemma tsum_exp_neg_nat_add_one_mul {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * x)) = 1 / (Real.exp x - 1) := by
  have hterm : ∀ n : ℕ,
      Real.exp (-((n : ℝ) + 1) * x) = Real.exp (-x) * (Real.exp (-x)) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  simp_rw [hterm, tsum_mul_left]
  have hr_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt, Real.exp_neg]
  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hsub_ne : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx).ne'
  have hinv_sub : 1 - (Real.exp x)⁻¹ ≠ 0 := by
    intro h
    apply hsub_ne
    field_simp [hexp_ne] at h
    linarith
  field_simp [hexp_ne, hsub_ne, hinv_sub]

private lemma tsum_alt_exp_neg_nat_add_one_mul {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1) * x)) = 1 / (Real.exp x + 1) := by
  have hterm : ∀ n : ℕ,
      (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1) * x) =
        Real.exp (-x) * (-Real.exp (-x)) ^ n := by
    intro n
    rw [neg_eq_neg_one_mul (Real.exp (-x)), mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp (-x) * Real.exp ((n : ℝ) * -x) = Real.exp (-((n : ℝ) + 1) * x) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1) * x)
        = (-1 : ℝ) ^ n * (Real.exp (-x) * Real.exp ((n : ℝ) * -x)) := by rw [hexp]
      _ = Real.exp (-x) * ((-1 : ℝ) ^ n * Real.exp ((n : ℝ) * -x)) := by ring
  simp_rw [hterm, tsum_mul_left]
  have habs_lt : |-Real.exp (-x)| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  rw [tsum_geometric_of_abs_lt_one habs_lt, sub_neg_eq_add, Real.exp_neg]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hadd_pos : 0 < 1 + (Real.exp x)⁻¹ := by positivity
  field_simp [hexp_pos.ne', hadd_pos.ne']

/-- Termwise interchange of summation and improper integration for the Laplace-sine geometric
series: for `h > 0`,
$\int_0^\infty x \left(\sum_{n=0}^{\infty} e^{-(n + 1) x}\right) \sin(\sqrt{h}\,x)\,dx
= 2 \sqrt{h} \sum_{n=0}^{\infty} \frac{n + 1}{((n + 1)^2 + h)^2}$. -/
theorem integral_mul_tsum_exp_neg_mul_sin_sqrt {h : ℝ} (hh : 0 < h) :
    ∫ x in Set.Ioi (0 : ℝ),
      x * (∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * x)) * Real.sin (Real.sqrt h * x) =
        2 * Real.sqrt h * ∑' n : ℕ, ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2 := by
  let F : ℕ → ℝ → ℝ := fun n x ↦
    x * Real.exp (-((n : ℝ) + 1) * x) * Real.sin (Real.sqrt h * x)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi (0 : ℝ)) := fun n ↦
    integrableOn_mul_exp_neg_mul_sin (by positivity) (Real.sqrt h)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
    (summable_integral_norm_mul_exp_neg_mul_sin (Real.sqrt h))
  have hrhs : (∫ x in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n x) =
      ∫ x in Set.Ioi (0 : ℝ),
        x * (∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * x)) * Real.sin (Real.sqrt h * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp_rw [F, mul_assoc x, tsum_mul_left, tsum_mul_right]
  have hlhs : (∑' n : ℕ, ∫ x in Set.Ioi (0 : ℝ), F n x) =
      2 * Real.sqrt h * ∑' n : ℕ, ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2 := by
    have hterm : ∀ n : ℕ, ∫ x in Set.Ioi (0 : ℝ), F n x =
        2 * Real.sqrt h * (((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2) := by
      intro n
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      simpa only [F, hcast] using
        integral_mul_exp_neg_nat_mul_sin_sqrt (Nat.le_add_left 1 n) hh
    simp_rw [hterm, tsum_mul_left]
  rw [← hrhs, ← hswap, hlhs]

/-- Zmorovitch's Bose–Einstein integral representation of Mathieu's series: for `h > 0`,
$\int_0^\infty \frac{x}{e^x - 1} \sin(\sqrt{h}\,x)\,dx = 2 \sqrt{h}\,F(h)$. -/
theorem integral_div_exp_sub_one_mul_sin_sqrt {h : ℝ} (hh : 0 < h) :
    ∫ x in Set.Ioi (0 : ℝ), x / (Real.exp x - 1) * Real.sin (Real.sqrt h * x) =
      2 * Real.sqrt h * mathieuSeries h := by
  rw [mathieuSeries_def, ← integral_mul_tsum_exp_neg_mul_sin_sqrt hh]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [tsum_exp_neg_nat_add_one_mul (mem_Ioi.mp hx), mul_one_div]

/-- For every `h > 0`, Zmorovitch's integrand `x ↦ x / (exp x - 1) * sin (√h * x)` is integrable
on `(0, ∞)`. -/
theorem integrableOn_div_exp_sub_one_mul_sin_sqrt {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun x : ℝ ↦ x / (Real.exp x - 1) * Real.sin (Real.sqrt h * x))
      (Set.Ioi (0 : ℝ)) := by
  by_contra hnot
  have hzero : ∫ x in Set.Ioi (0 : ℝ), x / (Real.exp x - 1) * Real.sin (Real.sqrt h * x) = 0 :=
    MeasureTheory.integral_undef hnot
  rw [integral_div_exp_sub_one_mul_sin_sqrt hh] at hzero
  have hpos : 0 < 2 * Real.sqrt h * mathieuSeries h :=
    mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hh)) (mathieuSeries_pos (by linarith))
  exact hpos.ne' hzero

/-- Fermi–Dirac integral representation of the alternating Mathieu series: for `h > 0`,
$\int_0^\infty \frac{x}{e^x + 1} \sin(\sqrt{h}\,x)\,dx = 2 \sqrt{h}\,S(h)$. -/
theorem integral_div_exp_add_one_mul_sin_sqrt {h : ℝ} (hh : 0 < h) :
    ∫ x in Set.Ioi (0 : ℝ), x / (Real.exp x + 1) * Real.sin (Real.sqrt h * x) =
      2 * Real.sqrt h * alternatingMathieuSeries h := by
  let F : ℕ → ℝ → ℝ := fun n x ↦
    (-1 : ℝ) ^ n * (x * Real.exp (-((n : ℝ) + 1) * x) * Real.sin (Real.sqrt h * x))
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi (0 : ℝ)) := fun n ↦
    (integrableOn_mul_exp_neg_mul_sin (by positivity) (Real.sqrt h)).const_mul ((-1 : ℝ) ^ n)
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖) := by
    refine (summable_integral_norm_mul_exp_neg_mul_sin (Real.sqrt h)).congr fun n ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [F]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hlhs : (∑' n : ℕ, ∫ x in Set.Ioi (0 : ℝ), F n x) =
      2 * Real.sqrt h * alternatingMathieuSeries h := by
    have hterm : ∀ n : ℕ, ∫ x in Set.Ioi (0 : ℝ), F n x =
        2 * Real.sqrt h * ((-1 : ℝ) ^ n * (((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2)) := by
      intro n
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      have hint : ∫ x in Set.Ioi (0 : ℝ),
          x * Real.exp (-((n : ℝ) + 1) * x) * Real.sin (Real.sqrt h * x) =
            2 * Real.sqrt h * (((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2) := by
        simpa only [hcast] using
          integral_mul_exp_neg_nat_mul_sin_sqrt (Nat.le_add_left 1 n) hh
      dsimp [F]
      rw [integral_const_mul, hint]
      ring
    simp_rw [hterm, tsum_mul_left, ← alternatingMathieuSeries_def]
  rw [← hlhs, hswap]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hpoint : (∑' n : ℕ, F n x) =
      x * (∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1) * x)) *
        Real.sin (Real.sqrt h * x) := by
    have hrewrite : ∀ n : ℕ,
        F n x = x * (((-1 : ℝ) ^ n * Real.exp (-((n : ℝ) + 1) * x)) *
          Real.sin (Real.sqrt h * x)) := fun n ↦ by
      dsimp [F]
      ring
    simp_rw [hrewrite, tsum_mul_left, tsum_mul_right, mul_assoc]
  rw [hpoint, tsum_alt_exp_neg_nat_add_one_mul (mem_Ioi.mp hx), mul_one_div]

/-! ### Section 3: Derivatives, Taylor expansion, negativity, and limits of `bernoulliQuotient` -/

private lemma exp_sub_one_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.exp x - 1 ≠ 0 :=
  sub_ne_zero.mpr (by simpa [Real.exp_eq_one_iff] using hx)

private lemma hasDerivAt_bernoulliQuotient_explicit {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt bernoulliQuotient
      (1 / (Real.exp x - 1) - x * Real.exp x / (Real.exp x - 1) ^ 2) x := by
  have hden : Real.exp x - 1 ≠ 0 := exp_sub_one_ne_zero hx
  have hfun : bernoulliQuotient = fun y : ℝ ↦ y / (Real.exp y - 1) :=
    funext bernoulliQuotient_def
  rw [hfun]
  have hd := (hasDerivAt_id' x).div ((Real.hasDerivAt_exp x).sub_const 1) hden
  refine hd.congr_deriv ?_
  field_simp [hden]

private lemma hasDerivAt_bernoulliQuotient {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt bernoulliQuotient (bernoulliQuotientDeriv x) x := by
  rw [bernoulliQuotientDeriv_def]
  exact (hasDerivAt_bernoulliQuotient_explicit hx).differentiableAt.hasDerivAt

/-- Explicit quotient formula for the first derivative `bernoulliQuotientDeriv` at `x ≠ 0`:
$f(x) = \frac{1}{e^x - 1} - \frac{x e^x}{(e^x - 1)^2}$. -/
theorem bernoulliQuotientDeriv_eq {x : ℝ} (hx : x ≠ 0) :
    bernoulliQuotientDeriv x =
      1 / (Real.exp x - 1) - x * Real.exp x / (Real.exp x - 1) ^ 2 := by
  rw [bernoulliQuotientDeriv_def, (hasDerivAt_bernoulliQuotient_explicit hx).deriv]

private lemma hasDerivAt_bernoulliQuotientDeriv_explicit {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt bernoulliQuotientDeriv
      (2 * x * Real.exp (2 * x) / (Real.exp x - 1) ^ 3 -
        (x * Real.exp x + 2 * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
  have hden : Real.exp x - 1 ≠ 0 := exp_sub_one_ne_zero hx
  let g₁ : ℝ → ℝ := fun y ↦ (Real.exp y - 1 - y * Real.exp y) / (Real.exp y - 1) ^ 2
  have hnum : HasDerivAt (fun y : ℝ ↦ Real.exp y - 1 - y * Real.exp y) (-x * Real.exp x) x := by
    have hd := ((Real.hasDerivAt_exp x).sub_const 1).sub
      ((hasDerivAt_id' x).mul (Real.hasDerivAt_exp x))
    exact hd.congr_deriv (by ring)
  have hden_deriv : HasDerivAt (fun y : ℝ ↦ (Real.exp y - 1) ^ 2)
      (2 * (Real.exp x - 1) * Real.exp x) x := by
    have hd := ((Real.hasDerivAt_exp x).sub_const 1).pow 2
    exact hd.congr_deriv (by ring)
  have hg₁ : HasDerivAt g₁
      (2 * x * Real.exp (2 * x) / (Real.exp x - 1) ^ 3 -
        (x * Real.exp x + 2 * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
    refine (hnum.div hden_deriv (pow_ne_zero 2 hden)).congr_deriv ?_
    have hexp2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [hexp2]
    field_simp [hden]
    ring
  refine hg₁.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  have hdeny : Real.exp y - 1 ≠ 0 := exp_sub_one_ne_zero hy
  rw [bernoulliQuotientDeriv_eq hy]
  dsimp [g₁]
  field_simp [hdeny]

private lemma hasDerivAt_bernoulliQuotientDeriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt bernoulliQuotientDeriv (deriv bernoulliQuotientDeriv x) x :=
  (hasDerivAt_bernoulliQuotientDeriv_explicit hx).differentiableAt.hasDerivAt

/-- Explicit two-term formula for the second derivative `deriv bernoulliQuotientDeriv` at `x ≠ 0`:
$f'(x) = \frac{2 x e^{2x}}{(e^x - 1)^3} - \frac{x e^x + 2 e^x}{(e^x - 1)^2}$. -/
theorem deriv_bernoulliQuotientDeriv_eq {x : ℝ} (hx : x ≠ 0) :
    deriv bernoulliQuotientDeriv x =
      2 * x * Real.exp (2 * x) / (Real.exp x - 1) ^ 3 -
        (x * Real.exp x + 2 * Real.exp x) / (Real.exp x - 1) ^ 2 :=
  (hasDerivAt_bernoulliQuotientDeriv_explicit hx).deriv

/-- Counterexample at `x = log 2 > 0` showing that `deriv bernoulliQuotientDeriv (log 2)` differs
from the expression with `exp x` in place of `exp (2 * x)` in the cubic-denominator term. -/
theorem deriv_bernoulliQuotientDeriv_log_two_ne_printed :
    deriv bernoulliQuotientDeriv (Real.log 2) ≠
      2 * Real.log 2 * Real.exp (Real.log 2) / (Real.exp (Real.log 2) - 1) ^ 3 -
        (Real.log 2 * Real.exp (Real.log 2) + 2 * Real.exp (Real.log 2)) /
          (Real.exp (Real.log 2) - 1) ^ 2 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [deriv_bernoulliQuotientDeriv_eq hlog_pos.ne']
  have hexp1 : Real.exp (Real.log 2) = 2 := Real.exp_log zero_lt_two
  have hexp2 : Real.exp (2 * Real.log 2) = 4 := by rw [two_mul, Real.exp_add, hexp1]; norm_num
  rw [hexp1, hexp2]
  intro h
  linarith

private lemma hasDerivAt_deriv_bernoulliQuotientDeriv_explicit {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv bernoulliQuotientDeriv)
      (Real.exp x * ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) /
        (Real.exp x - 1) ^ 4) x := by
  have hden : Real.exp x - 1 ≠ 0 := exp_sub_one_ne_zero hx
  let g₂ : ℝ → ℝ := fun y ↦
    ((y - 2) * Real.exp y ^ 2 + (y + 2) * Real.exp y) / (Real.exp y - 1) ^ 3
  have hexp_sq : HasDerivAt (fun y : ℝ ↦ Real.exp y ^ 2) (2 * Real.exp x ^ 2) x := by
    exact ((Real.hasDerivAt_exp x).pow 2).congr_deriv (by ring)
  have hnum : HasDerivAt
      (fun y : ℝ ↦ (y - 2) * Real.exp y ^ 2 + (y + 2) * Real.exp y)
      ((2 * x - 3) * Real.exp x ^ 2 + (x + 3) * Real.exp x) x := by
    have hd := (((hasDerivAt_id' x).sub_const 2).mul hexp_sq).add
      (((hasDerivAt_id' x).add_const 2).mul (Real.hasDerivAt_exp x))
    exact hd.congr_deriv (by ring)
  have hden_deriv : HasDerivAt (fun y : ℝ ↦ (Real.exp y - 1) ^ 3)
      (3 * (Real.exp x - 1) ^ 2 * Real.exp x) x := by
    exact (((Real.hasDerivAt_exp x).sub_const 1).pow 3).congr_deriv (by ring)
  have hg₂ : HasDerivAt g₂
      (Real.exp x * ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) /
        (Real.exp x - 1) ^ 4) x := by
    refine (hnum.div hden_deriv (pow_ne_zero 3 hden)).congr_deriv ?_
    have hexp2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [hexp2]
    field_simp [hden]
    ring
  refine hg₂.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  have hdeny : Real.exp y - 1 ≠ 0 := exp_sub_one_ne_zero hy
  have hexp2y : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [deriv_bernoulliQuotientDeriv_eq hy, hexp2y]
  dsimp [g₂]
  field_simp [hdeny]
  ring

private lemma hasDerivAt_deriv_bernoulliQuotientDeriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv bernoulliQuotientDeriv) (deriv (deriv bernoulliQuotientDeriv) x) x :=
  (hasDerivAt_deriv_bernoulliQuotientDeriv_explicit hx).differentiableAt.hasDerivAt

/-- Single-fraction representation of the third derivative `deriv (deriv bernoulliQuotientDeriv)`
at `x ≠ 0`:
$f''(x) = \frac{e^x ((3 - x) e^{2x} - 4 x e^x - x - 3)}{(e^x - 1)^4}$. -/
theorem deriv_deriv_bernoulliQuotientDeriv_eq {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv bernoulliQuotientDeriv) x =
      Real.exp x * ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) /
        (Real.exp x - 1) ^ 4 :=
  (hasDerivAt_deriv_bernoulliQuotientDeriv_explicit hx).deriv

/-- Three-term partial-fraction form of `deriv (deriv bernoulliQuotientDeriv)` at `x ≠ 0`:
$f''(x) = \frac{-6 x e^{3x}}{(e^x - 1)^4} + \frac{6 x e^{2x} + 6 e^{2x}}{(e^x - 1)^3}
- \frac{x e^x + 3 e^x}{(e^x - 1)^2}$. -/
theorem deriv_deriv_bernoulliQuotientDeriv_eq_three_terms {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv bernoulliQuotientDeriv) x =
      -6 * x * Real.exp (3 * x) / (Real.exp x - 1) ^ 4 +
        (6 * x * Real.exp (2 * x) + 6 * Real.exp (2 * x)) / (Real.exp x - 1) ^ 3 -
        (x * Real.exp x + 3 * Real.exp x) / (Real.exp x - 1) ^ 2 := by
  have hden : Real.exp x - 1 ≠ 0 := exp_sub_one_ne_zero hx
  have hexp2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hexp3 : Real.exp (3 * x) = Real.exp x ^ 3 := by
    rw [show (3 : ℝ) * x = 2 * x + x by ring, Real.exp_add, hexp2]; ring
  rw [deriv_deriv_bernoulliQuotientDeriv_eq hx, hexp2, hexp3]
  field_simp [hden]
  ring

/-- Counterexample at `x = log 2 > 0` showing that `deriv (deriv bernoulliQuotientDeriv) (log 2)`
differs from the three-term expression when a minus sign replaces the plus sign before the
cubic-denominator term. -/
theorem deriv_deriv_bernoulliQuotientDeriv_log_two_ne_printed_three_terms :
    deriv (deriv bernoulliQuotientDeriv) (Real.log 2) ≠
      -6 * Real.log 2 * Real.exp (3 * Real.log 2) / (Real.exp (Real.log 2) - 1) ^ 4 -
        (6 * Real.log 2 * Real.exp (2 * Real.log 2) + 6 * Real.exp (2 * Real.log 2)) /
          (Real.exp (Real.log 2) - 1) ^ 3 -
        (Real.log 2 * Real.exp (Real.log 2) + 3 * Real.exp (Real.log 2)) /
          (Real.exp (Real.log 2) - 1) ^ 2 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [deriv_deriv_bernoulliQuotientDeriv_eq_three_terms hlog_pos.ne']
  have hexp1 : Real.exp (Real.log 2) = 2 := Real.exp_log zero_lt_two
  have hexp2 : Real.exp (2 * Real.log 2) = 4 := by rw [two_mul, Real.exp_add, hexp1]; norm_num
  have hexp3 : Real.exp (3 * Real.log 2) = 8 := by
    rw [show 3 * Real.log 2 = 2 * Real.log 2 + Real.log 2 by ring, Real.exp_add, hexp2, hexp1]
    norm_num
  rw [hexp1, hexp2, hexp3]
  intro h
  linarith

private lemma hasSum_real_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_nat_mul_pow_div_factorial (a : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * a ^ n / (n.factorial : ℝ)) (a * Real.exp a) := by
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) * a ^ n / (n.factorial : ℝ)
  have hshift : ∀ m : ℕ, g (m + 1) = a * (a ^ m / (m.factorial : ℝ)) := by
    intro m
    dsimp [g]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmfact : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hmfact]
  have htail : HasSum (fun m : ℕ ↦ g (m + 1)) (a * Real.exp a - ∑ i ∈ range 1, g i) := by
    have hg0 : ∑ i ∈ range 1, g i = 0 := by simp [g]
    rw [hg0, sub_zero]
    simp_rw [hshift]
    exact (hasSum_real_exp a).mul_left a
  exact (hasSum_nat_add_iff' 1).mp htail

/-- Exact all-orders Maclaurin series of $(3 - x) e^{2x} - 4 x e^x - x - 3$, starting at degree
$5$:
$\sum_{k=0}^{\infty} \frac{2^{k + 4}(1 - k) - 4(k + 5)}{(k + 5)!} x^{k + 5}
= (3 - x) e^{2x} - 4 x e^x - x - 3$. -/
theorem hasSum_bernoulliNumerator_taylor (x : ℝ) :
    HasSum (fun k : ℕ ↦
      ((2 : ℝ) ^ (k + 4) * (1 - (k : ℝ)) - 4 * ((k : ℝ) + 5)) /
        ((k + 5).factorial : ℝ) * x ^ (k + 5))
      ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) := by
  let e2 : ℕ → ℝ := fun n ↦ 3 * ((2 * x) ^ n / (n.factorial : ℝ))
  let xe2 : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * ((n : ℝ) * (2 * x) ^ n / (n.factorial : ℝ))
  let xe1 : ℕ → ℝ := fun n ↦ 4 * ((n : ℝ) * x ^ n / (n.factorial : ℝ))
  have he2 : HasSum e2 (3 * Real.exp (2 * x)) := (hasSum_real_exp (2 * x)).mul_left 3
  have hxe2 : HasSum xe2 (x * Real.exp (2 * x)) := by
    simpa [xe2, ← mul_assoc] using (hasSum_nat_mul_pow_div_factorial (2 * x)).mul_left (1 / 2 : ℝ)
  have hxe1 : HasSum xe1 (4 * (x * Real.exp x)) :=
    (hasSum_nat_mul_pow_div_factorial x).mul_left 4
  let c : ℕ → ℝ := fun n ↦ e2 n - xe2 n - xe1 n
  have hc : HasSum c ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x) := by
    convert (he2.sub hxe2).sub hxe1 using 1
    ring
  have hhead : ∑ i ∈ range 5, c i = x + 3 := by
    simp only [sum_range_succ, sum_range_zero, c, e2, xe2, xe1, Nat.factorial]
    norm_num
    ring
  have htail := (hasSum_nat_add_iff' 5).mpr hc
  rw [hhead, show (3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - (x + 3) =
      (3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3 by ring] at htail
  refine htail.congr_fun fun k ↦ ?_
  dsimp [c, e2, xe2, xe1]
  have hpow5 : (2 : ℝ) ^ (k + 5) = 2 * (2 : ℝ) ^ (k + 4) := by
    rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; ring
  rw [mul_pow, hpow5]
  push_cast
  have hfact : ((k + 5).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 5))
  field_simp [hfact]
  ring

private lemma bernoulliNumerator_taylor_coeff_neg (k : ℕ) :
    (2 : ℝ) ^ (k + 4) * (1 - (k : ℝ)) - 4 * ((k : ℝ) + 5) < 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num
  · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)
    have hnonpos : (2 : ℝ) ^ (k + 4) * (1 - (k : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith

/-- Strict negativity of the numerator factor $(3 - x) e^{2x} - 4 x e^x - x - 3 < 0$ for all
`x > 0`. -/
theorem bernoulliNumerator_neg {x : ℝ} (hx : 0 < x) :
    (3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3 < 0 := by
  have hneg_sum := (hasSum_bernoulliNumerator_taylor x).neg
  have hterm_pos : ∀ k : ℕ, 0 <
      -(((2 : ℝ) ^ (k + 4) * (1 - (k : ℝ)) - 4 * ((k : ℝ) + 5)) /
        ((k + 5).factorial : ℝ) * x ^ (k + 5)) := fun k ↦
    neg_pos.mpr (mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (bernoulliNumerator_taylor_coeff_neg k)
        (Nat.cast_pos.mpr (Nat.factorial_pos (k + 5))))
      (pow_pos hx (k + 5)))
  have hpos : 0 < -((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) := by
    rw [← hneg_sum.tsum_eq]
    exact hneg_sum.summable.tsum_pos (fun k ↦ (hterm_pos k).le) 0 (hterm_pos 0)
  linarith

/-- Strict negativity of the third derivative `deriv (deriv bernoulliQuotientDeriv) x < 0` for all
`x > 0`. -/
theorem deriv_deriv_bernoulliQuotientDeriv_neg {x : ℝ} (hx : 0 < x) :
    deriv (deriv bernoulliQuotientDeriv) x < 0 := by
  rw [deriv_deriv_bernoulliQuotientDeriv_eq hx.ne']
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.exp_pos x) (bernoulliNumerator_neg hx))
    (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)) 4)

/-- For every `x > 0`, `deriv (deriv bernoulliQuotientDeriv) x` differs from the expression
omitting the overall `exp x` factor in the numerator. -/
theorem deriv_deriv_bernoulliQuotientDeriv_ne_printed_single_frac {x : ℝ} (hx : 0 < x) :
    deriv (deriv bernoulliQuotientDeriv) x ≠
      ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) / (Real.exp x - 1) ^ 4 := by
  rw [deriv_deriv_bernoulliQuotientDeriv_eq hx.ne']
  have hq_neg :
      ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) / (Real.exp x - 1) ^ 4 < 0 :=
    div_neg_of_neg_of_pos (bernoulliNumerator_neg hx)
      (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)) 4)
  have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  intro h
  have hmul : (Real.exp x - 1) *
      (((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) / (Real.exp x - 1) ^ 4) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hq_neg
  have hzero : (Real.exp x - 1) *
      (((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) / (Real.exp x - 1) ^ 4) = 0 := by
    calc
      (Real.exp x - 1) *
          (((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) / (Real.exp x - 1) ^ 4)
        = Real.exp x * ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) /
            (Real.exp x - 1) ^ 4 -
          ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) / (Real.exp x - 1) ^ 4 := by
            ring
      _ = 0 := sub_eq_zero.mpr h
  exact hmul.ne hzero

private lemma tendsto_exp_sub_sum_div_pow (n : ℕ) :
    Tendsto
      (fun x : ℝ ↦ (Real.exp x - ∑ m ∈ range (n + 1), x ^ m / (m.factorial : ℝ)) / x ^ n)
      (𝓝 0) (𝓝 0) := by
  set C : ℝ := ((n + 1).succ : ℝ) / (((n + 1).factorial : ℝ) * (n + 1 : ℝ))
  have hlim_abs : Tendsto (fun x : ℝ ↦ |x| * C) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto 0).mul_const C
  refine squeeze_zero_norm' ?_ hlim_abs
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
  rcases eq_or_ne x 0 with rfl | hx0
  · have hsum0 : (∑ m ∈ range (n + 1), (0 : ℝ) ^ m / (m.factorial : ℝ)) = 1 := by
      rw [sum_range_succ']; simp
    simp [hsum0]
  · have hbound : |Real.exp x - ∑ m ∈ range (n + 1), x ^ m / (m.factorial : ℝ)| ≤
        |x| ^ (n + 1) * C := by
      simpa [C] using Real.exp_bound hx.le (Nat.succ_pos n)
    rw [Real.norm_eq_abs, abs_div, abs_pow]
    have hxpow_pos : 0 < |x| ^ n := pow_pos (abs_pos.mpr hx0) n
    calc
      |Real.exp x - ∑ m ∈ range (n + 1), x ^ m / (m.factorial : ℝ)| / |x| ^ n
        ≤ (|x| ^ (n + 1) * C) / |x| ^ n := by gcongr
      _ = |x| * C := by
        rw [pow_succ']
        field_simp [hxpow_pos.ne']

private lemma exp_eq_sum_add_rem (n : ℕ) (x : ℝ) :
    Real.exp x = (∑ m ∈ range (n + 1), x ^ m / (m.factorial : ℝ)) +
      x ^ n * ((Real.exp x - ∑ m ∈ range (n + 1), x ^ m / (m.factorial : ℝ)) / x ^ n) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [sum_range_succ']; simp
  · have hxpow : x ^ n ≠ 0 := pow_ne_zero n hx0
    field_simp [hxpow]; ring

private lemma tendsto_exp_sub_one_div_id_nhdsNE_zero :
    Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
  have hrem : Tendsto
      (fun x : ℝ ↦ (Real.exp x - ∑ m ∈ range 2, x ^ m / (m.factorial : ℝ)) / x ^ 1)
      (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_exp_sub_sum_div_pow 1).mono_left nhdsWithin_le_nhds
  have hadd : Tendsto
      (fun x : ℝ ↦ 1 + (Real.exp x - ∑ m ∈ range 2, x ^ m / (m.factorial : ℝ)) / x ^ 1)
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add hrem
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Set.mem_compl_singleton_iff] at hx
  simp only [sum_range_succ, sum_range_zero, Nat.factorial]
  field_simp [hx]
  ring

/-- Punctured limit of the leading Taylor quotient of $(3 - x) e^{2x} - 4 x e^x - x - 3$:
$\lim_{x \to 0, x \ne 0} \frac{(3 - x) e^{2x} - 4 x e^x - x - 3}{x^5} = -\frac{1}{30}$. -/
theorem tendsto_bernoulliNumerator_div_pow_five :
    Tendsto (fun x : ℝ ↦ ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) / x ^ 5)
      (𝓝[≠] 0) (𝓝 (-1 / 30)) := by
  let R6 : ℝ → ℝ := fun y ↦
    (Real.exp y - ∑ m ∈ range 7, y ^ m / (m.factorial : ℝ)) / y ^ 6
  have hR6 : Tendsto R6 (𝓝 0) (𝓝 0) := tendsto_exp_sub_sum_div_pow 6
  have hR6_1 : Tendsto R6 (𝓝[≠] 0) (𝓝 0) := hR6.mono_left nhdsWithin_le_nhds
  have hR6_2 : Tendsto (fun x : ℝ ↦ R6 (2 * x)) (𝓝[≠] 0) (𝓝 0) := by
    have h2x : Tendsto (fun x : ℝ ↦ 2 * x) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_id.const_mul (2 : ℝ)).tendsto 0
    exact (hR6.comp h2x).mono_left nhdsWithin_le_nhds
  have hx_lim : Tendsto (fun x : ℝ ↦ x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto
      (fun x : ℝ ↦ -1 / 30 - 1 / 30 * x - 17 / 180 * x ^ 2 +
        64 * x * (3 - x) * R6 (2 * x) - 4 * x ^ 2 * R6 x)
      (𝓝[≠] 0) (𝓝 (-1 / 30)) := by
    have hp1 : Tendsto (fun x : ℝ ↦ -1 / 30 - 1 / 30 * x - 17 / 180 * x ^ 2)
        (𝓝[≠] 0) (𝓝 (-1 / 30)) := by
      have ha : Tendsto (fun x : ℝ ↦ -1 / 30 - 1 / 30 * x) (𝓝[≠] 0) (𝓝 (-1 / 30)) := by
        simpa using tendsto_const_nhds.sub (hx_lim.const_mul (1 / 30 : ℝ))
      have hb : Tendsto (fun x : ℝ ↦ 17 / 180 * x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (hx_lim.pow 2).const_mul (17 / 180 : ℝ)
      simpa using ha.sub hb
    have hp2 : Tendsto (fun x : ℝ ↦ 64 * x * (3 - x) * R6 (2 * x)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((hx_lim.const_mul (64 : ℝ)).mul (tendsto_const_nhds.sub hx_lim)).mul hR6_2
    have hp3 : Tendsto (fun x : ℝ ↦ 4 * x ^ 2 * R6 x) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((hx_lim.pow 2).const_mul (4 : ℝ)).mul hR6_1
    simpa using (hp1.add hp2).sub hp3
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Set.mem_compl_singleton_iff] at hx
  have he1 := exp_eq_sum_add_rem 6 x
  have he2 := exp_eq_sum_add_rem 6 (2 * x)
  change -1 / 30 - 1 / 30 * x - 17 / 180 * x ^ 2 +
      64 * x * (3 - x) * R6 (2 * x) - 4 * x ^ 2 * R6 x =
    ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) / x ^ 5
  have hR1 : (Real.exp x - ∑ m ∈ range 7, x ^ m / (m.factorial : ℝ)) / x ^ 6 = R6 x := rfl
  have hR2 : (Real.exp (2 * x) - ∑ m ∈ range 7, (2 * x) ^ m / (m.factorial : ℝ)) /
      (2 * x) ^ 6 = R6 (2 * x) := rfl
  rw [hR1] at he1
  rw [hR2] at he2
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at he1 he2
  norm_num at he1 he2
  have h2x : (2 : ℝ) * x = x * 2 := by ring
  rw [h2x] at he2 ⊢
  rw [he1, he2]
  have hx5 : x ^ 5 ≠ 0 := pow_ne_zero 5 hx
  field_simp [hx5]
  ring

/-- Refutation of the printed leading Taylor coefficient `-1 / 10`: as $x \to 0^+$, the ratio
`((3 - x) * exp (2 * x) - 4 * x * exp x - x - 3) / x ^ 5` does not converge to `-1 / 10`. -/
theorem not_tendsto_bernoulliNumerator_div_pow_five_neg_one_tenth :
    ¬ Tendsto (fun x : ℝ ↦ ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) / x ^ 5)
        (𝓝[>] 0) (𝓝 (-1 / 10)) := by
  intro h10
  have h30 : Tendsto
      (fun x : ℝ ↦ ((3 - x) * Real.exp (2 * x) - 4 * x * Real.exp x - x - 3) / x ^ 5)
      (𝓝[>] 0) (𝓝 (-1 / 30)) :=
    tendsto_bernoulliNumerator_div_pow_five.mono_left (nhdsWithin_mono 0 fun _ hx ↦ hx.ne')
  have heq : (-1 / 30 : ℝ) = -1 / 10 := tendsto_nhds_unique h30 h10
  norm_num at heq

/-- Punctured limit $\lim_{x \to 0, x \ne 0} \frac{x}{e^x - 1} = 1$ of `bernoulliQuotient`. -/
theorem tendsto_bernoulliQuotient_nhdsNE_zero :
    Tendsto bernoulliQuotient (𝓝[≠] 0) (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ ((Real.exp x - 1) / x)⁻¹) (𝓝[≠] 0) (𝓝 1⁻¹) :=
    tendsto_exp_sub_one_div_id_nhdsNE_zero.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [bernoulliQuotient_def, inv_div]

/-- Punctured limit $\lim_{x \to 0, x \ne 0} f(x) = -\frac{1}{2}$ of `bernoulliQuotientDeriv`. -/
theorem tendsto_bernoulliQuotientDeriv_nhdsNE_zero :
    Tendsto bernoulliQuotientDeriv (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
  let R2 : ℝ → ℝ := fun x ↦ (Real.exp x - ∑ m ∈ range 3, x ^ m / (m.factorial : ℝ)) / x ^ 2
  have hR2 : Tendsto R2 (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_exp_sub_sum_div_pow 2).mono_left nhdsWithin_le_nhds
  have hx_lim : Tendsto (fun x : ℝ ↦ x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun x : ℝ ↦ -1 / 2 + R2 x - x / 2 - x * R2 x) (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    have h1 : Tendsto (fun x : ℝ ↦ -1 / 2 + R2 x) (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
      simpa using tendsto_const_nhds.add hR2
    have h2 : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using hx_lim.div_const (2 : ℝ)
    have h3 : Tendsto (fun x : ℝ ↦ x * R2 x) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hx_lim.mul hR2
    simpa using (h1.sub h2).sub h3
  have hden : Tendsto (fun x : ℝ ↦ ((Real.exp x - 1) / x) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_exp_sub_one_div_id_nhdsNE_zero.pow 2
  have hquot : Tendsto
      (fun x : ℝ ↦ (-1 / 2 + R2 x - x / 2 - x * R2 x) / ((Real.exp x - 1) / x) ^ 2)
      (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    simpa only [Pi.div_def, div_one] using Filter.Tendsto.div hnum hden one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Set.mem_compl_singleton_iff] at hx
  have hdenx : Real.exp x - 1 ≠ 0 := exp_sub_one_ne_zero hx
  have he := exp_eq_sum_add_rem 2 x
  have hR : (Real.exp x - ∑ m ∈ range 3, x ^ m / (m.factorial : ℝ)) / x ^ 2 = R2 x := rfl
  rw [hR] at he
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at he
  norm_num at he
  rw [bernoulliQuotientDeriv_eq hx]
  have hnum_id : Real.exp x - 1 - x * Real.exp x =
      x ^ 2 * (-1 / 2 + R2 x - x / 2 - x * R2 x) := by
    conv_lhs => rw [he]
    ring
  calc
    (-1 / 2 + R2 x - x / 2 - x * R2 x) / ((Real.exp x - 1) / x) ^ 2
      = (x ^ 2 * (-1 / 2 + R2 x - x / 2 - x * R2 x)) / (Real.exp x - 1) ^ 2 := by
          field_simp [hx, hdenx]
    _ = (Real.exp x - 1 - x * Real.exp x) / (Real.exp x - 1) ^ 2 := by rw [hnum_id]
    _ = 1 / (Real.exp x - 1) - x * Real.exp x / (Real.exp x - 1) ^ 2 := by
          field_simp [hdenx]

/-- Punctured limit $\lim_{x \to 0, x \ne 0} f'(x) = \frac{1}{6}$ of the second derivative
`deriv bernoulliQuotientDeriv`. -/
theorem tendsto_deriv_bernoulliQuotientDeriv_nhdsNE_zero :
    Tendsto (deriv bernoulliQuotientDeriv) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
  let R3 : ℝ → ℝ := fun x ↦ (Real.exp x - ∑ m ∈ range 4, x ^ m / (m.factorial : ℝ)) / x ^ 3
  have hR3 : Tendsto R3 (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_exp_sub_sum_div_pow 3).mono_left nhdsWithin_le_nhds
  have hx_lim : Tendsto (fun x : ℝ ↦ x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hexp_lim : Tendsto Real.exp (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto
      (fun x : ℝ ↦ Real.exp x * (1 / 6 + x / 6 + (x - 2) * R3 x)) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
    have hinner : Tendsto (fun x : ℝ ↦ 1 / 6 + x / 6 + (x - 2) * R3 x) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 / 6 + x / 6) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 6)) := by
        simpa using tendsto_const_nhds.add (hx_lim.div_const (6 : ℝ))
      have h2 : Tendsto (fun x : ℝ ↦ (x - 2) * R3 x) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (hx_lim.sub tendsto_const_nhds).mul hR3
      simpa using h1.add h2
    simpa using hexp_lim.mul hinner
  have hden : Tendsto (fun x : ℝ ↦ ((Real.exp x - 1) / x) ^ 3) (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_exp_sub_one_div_id_nhdsNE_zero.pow 3
  have hquot : Tendsto
      (fun x : ℝ ↦ Real.exp x * (1 / 6 + x / 6 + (x - 2) * R3 x) / ((Real.exp x - 1) / x) ^ 3)
      (𝓝[≠] 0) (𝓝 (1 / 6)) := by
    simpa only [Pi.div_def, div_one] using Filter.Tendsto.div hnum hden one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Set.mem_compl_singleton_iff] at hx
  have hdenx : Real.exp x - 1 ≠ 0 := exp_sub_one_ne_zero hx
  have he := exp_eq_sum_add_rem 3 x
  have hR : (Real.exp x - ∑ m ∈ range 4, x ^ m / (m.factorial : ℝ)) / x ^ 3 = R3 x := rfl
  rw [hR] at he
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at he
  norm_num at he
  have hnum_id : (x - 2) * Real.exp x + x + 2 = x ^ 3 * (1 / 6 + x / 6 + (x - 2) * R3 x) := by
    conv_lhs => rw [he]
    ring
  have hexp2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [deriv_bernoulliQuotientDeriv_eq hx, hexp2]
  calc
    Real.exp x * (1 / 6 + x / 6 + (x - 2) * R3 x) / ((Real.exp x - 1) / x) ^ 3
      = Real.exp x * (x ^ 3 * (1 / 6 + x / 6 + (x - 2) * R3 x)) / (Real.exp x - 1) ^ 3 := by
          field_simp [hx, hdenx]
    _ = Real.exp x * ((x - 2) * Real.exp x + x + 2) / (Real.exp x - 1) ^ 3 := by rw [hnum_id]
    _ = 2 * x * Real.exp x ^ 2 / (Real.exp x - 1) ^ 3 -
          (x * Real.exp x + 2 * Real.exp x) / (Real.exp x - 1) ^ 2 := by
          field_simp [hdenx]
          ring

/-- Right-hand limit $\lim_{x \to 0^+} f'(x) = \frac{1}{6}$ of `deriv bernoulliQuotientDeriv`. -/
theorem tendsto_deriv_bernoulliQuotientDeriv_nhdsGT_zero :
    Tendsto (deriv bernoulliQuotientDeriv) (𝓝[>] 0) (𝓝 (1 / 6)) :=
  tendsto_deriv_bernoulliQuotientDeriv_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ hx.ne')

/-! ### Section 4: Three-fold integration by parts and two-sided bounds -/

private lemma tendsto_one_sub_exp_neg_atTop :
    Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x)) atTop (𝓝 1) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_mul_atTop zero_lt_one
  simpa using tendsto_const_nhds.sub hexp

private lemma exp_sub_one_eq_exp_mul_one_sub_exp_neg (x : ℝ) :
    Real.exp x - 1 = Real.exp x * (1 - Real.exp (-x)) := by
  rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma one_sub_exp_neg_ne_zero {x : ℝ} (hx : x ≠ 0) : 1 - Real.exp (-x) ≠ 0 := by
  intro h
  exact exp_sub_one_ne_zero hx (by rw [exp_sub_one_eq_exp_mul_one_sub_exp_neg, h, mul_zero])

private lemma tendsto_bernoulliQuotient_atTop :
    Tendsto bernoulliQuotient atTop (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_mul_exp_neg_mul_atTop zero_lt_one
  have hquot : Tendsto (fun x : ℝ ↦ x * Real.exp (-x) / (1 - Real.exp (-x))) atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using
      Filter.Tendsto.div hmul tendsto_one_sub_exp_neg_atTop one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [bernoulliQuotient_def, exp_sub_one_eq_exp_mul_one_sub_exp_neg, Real.exp_neg]
  field_simp [(Real.exp_pos x).ne', one_sub_exp_neg_ne_zero hx.ne']

private lemma tendsto_bernoulliQuotientDeriv_atTop :
    Tendsto bernoulliQuotientDeriv atTop (𝓝 0) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_mul_atTop zero_lt_one
  have hmul : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_mul_exp_neg_mul_atTop zero_lt_one
  have hden2 : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_one_sub_exp_neg_atTop.pow 2
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-x) / (1 - Real.exp (-x))) atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using
      Filter.Tendsto.div hexp tendsto_one_sub_exp_neg_atTop one_ne_zero
  have h2 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x) / (1 - Real.exp (-x)) ^ 2) atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using Filter.Tendsto.div hmul hden2 one_ne_zero
  have hdiff : Tendsto
      (fun x : ℝ ↦ Real.exp (-x) / (1 - Real.exp (-x)) -
        x * Real.exp (-x) / (1 - Real.exp (-x)) ^ 2) atTop (𝓝 0) := by
    simpa using h1.sub h2
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [bernoulliQuotientDeriv_eq hx.ne', exp_sub_one_eq_exp_mul_one_sub_exp_neg]
  have hsub := one_sub_exp_neg_ne_zero hx.ne'
  rw [Real.exp_neg] at hsub ⊢
  field_simp [(Real.exp_pos x).ne', hsub]

private lemma tendsto_deriv_bernoulliQuotientDeriv_atTop :
    Tendsto (deriv bernoulliQuotientDeriv) atTop (𝓝 0) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_mul_atTop zero_lt_one
  have hmul : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_mul_exp_neg_mul_atTop zero_lt_one
  have hden2 : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_one_sub_exp_neg_atTop.pow 2
  have hden3 : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ 3) atTop (𝓝 1) := by
    simpa using tendsto_one_sub_exp_neg_atTop.pow 3
  have hnum1 : Tendsto (fun x : ℝ ↦ 2 * (x * Real.exp (-x))) atTop (𝓝 0) := by
    simpa using hmul.const_mul (2 : ℝ)
  have hnum2 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x) + 2 * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using hmul.add (hexp.const_mul (2 : ℝ))
  have h1 : Tendsto
      (fun x : ℝ ↦ 2 * (x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 3) atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using Filter.Tendsto.div hnum1 hden3 one_ne_zero
  have h2 : Tendsto
      (fun x : ℝ ↦ (x * Real.exp (-x) + 2 * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2)
      atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using Filter.Tendsto.div hnum2 hden2 one_ne_zero
  have hdiff : Tendsto
      (fun x : ℝ ↦ 2 * (x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 3 -
        (x * Real.exp (-x) + 2 * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2)
      atTop (𝓝 0) := by
    simpa using h1.sub h2
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hexp2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [deriv_bernoulliQuotientDeriv_eq hx.ne', hexp2, exp_sub_one_eq_exp_mul_one_sub_exp_neg]
  have hsub := one_sub_exp_neg_ne_zero hx.ne'
  rw [Real.exp_neg] at hsub ⊢
  field_simp [(Real.exp_pos x).ne', hsub]

/-- The third derivative `deriv (deriv bernoulliQuotientDeriv)` is integrable on `(0, ∞)`. -/
theorem integrableOn_deriv_deriv_bernoulliQuotientDeriv :
    IntegrableOn (deriv (deriv bernoulliQuotientDeriv)) (Set.Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ if x = 0 then -1 / 6 else -deriv bernoulliQuotientDeriv x
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto g (𝓝[>] 0) (𝓝 (g 0))
    have hg0 : g 0 = -1 / 6 := by simp [g]
    rw [hg0]
    have hlim : Tendsto (fun x ↦ -deriv bernoulliQuotientDeriv x) (𝓝[>] 0) (𝓝 (-1 / 6)) := by
      simpa [neg_div] using tendsto_deriv_bernoulliQuotientDeriv_nhdsGT_zero.neg
    exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; simp [g, hx.out.ne'])
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (-deriv (deriv bernoulliQuotientDeriv) x) x := by
    intro x hx
    refine (hasDerivAt_deriv_bernoulliQuotientDeriv hx.out.ne').neg.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx.out] with y hy
    simp [g, hy.out.ne']
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ -deriv (deriv bernoulliQuotientDeriv) x :=
    fun _ hx ↦ neg_nonneg.mpr (deriv_deriv_bernoulliQuotientDeriv_neg hx.out).le
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hneg : Tendsto (fun x ↦ -deriv bernoulliQuotientDeriv x) atTop (𝓝 0) := by
      simpa using tendsto_deriv_bernoulliQuotientDeriv_atTop.neg
    exact hneg.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; simp [g, hx.ne'])
  simpa using (integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg hlim).neg

/-- Exact improper integral $\int_0^\infty f''(x)\,dx = -\frac{1}{6}$ of
`deriv (deriv bernoulliQuotientDeriv)`. -/
theorem integral_deriv_deriv_bernoulliQuotientDeriv :
    ∫ x in Set.Ioi (0 : ℝ), deriv (deriv bernoulliQuotientDeriv) x = -1 / 6 := by
  let g : ℝ → ℝ := fun x ↦ if x = 0 then 1 / 6 else deriv bernoulliQuotientDeriv x
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto g (𝓝[>] 0) (𝓝 (g 0))
    have hg0 : g 0 = 1 / 6 := by simp [g]
    rw [hg0]
    exact tendsto_deriv_bernoulliQuotientDeriv_nhdsGT_zero.congr'
      (by filter_upwards [self_mem_nhdsWithin] with x hx; simp [g, hx.out.ne'])
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (deriv (deriv bernoulliQuotientDeriv) x) x := by
    intro x hx
    refine (hasDerivAt_deriv_bernoulliQuotientDeriv hx.out.ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx.out] with y hy
    simp [g, hy.out.ne']
  have hlim : Tendsto g atTop (𝓝 0) :=
    tendsto_deriv_bernoulliQuotientDeriv_atTop.congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; simp [g, hx.ne'])
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    integrableOn_deriv_deriv_bernoulliQuotientDeriv hlim]
  have hg0 : g 0 = 1 / 6 := by simp [g]
  rw [hg0]
  ring

private lemma integrableOn_f''_mul_bounded {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hbdd : ∀ x, |φ x| ≤ 2) :
    IntegrableOn (fun x : ℝ ↦ deriv (deriv bernoulliQuotientDeriv) x * φ x)
      (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_deriv_deriv_bernoulliQuotientDeriv.norm.const_mul 2).mono'
    (integrableOn_deriv_deriv_bernoulliQuotientDeriv.aestronglyMeasurable.mul
      hφ.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (φ x), mul_comm 2]
  exact mul_le_mul_of_nonneg_left (hbdd x) (norm_nonneg _)

private lemma integrableOn_f''_mul_one_sub_cos_aux (b : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (b * x)))
      (Set.Ioi (0 : ℝ)) :=
  integrableOn_f''_mul_bounded (by fun_prop) fun x ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (b * x)]

private lemma integral_f''_mul_one_sub_cos_neg {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ),
      deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (b * x)) < 0 := by
  let g : ℝ → ℝ := fun x ↦ -deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (b * x))
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    simpa [g, neg_mul] using (integrableOn_f''_mul_one_sub_cos_aux b).neg
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (neg_nonneg.mpr (deriv_deriv_bernoulliQuotientDeriv_neg hx.out).le)
      (sub_nonneg.mpr (Real.cos_le_one _))
  have hg_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int]
    let I : Set ℝ := Set.Ioo (Real.pi / (2 * b)) (Real.pi / b)
    have hsub : I ⊆ Function.support g ∩ Set.Ioi (0 : ℝ) := by
      intro x hx
      have hx_pos : 0 < x := lt_trans (div_pos Real.pi_pos (by positivity)) hx.1
      have hbx1 : Real.pi / 2 < b * x := by
        have := (div_lt_iff₀ (mul_pos zero_lt_two hb)).mp hx.1; linarith
      have hbx2 : b * x < Real.pi := by have := (lt_div_iff₀ hb).mp hx.2; linarith
      have hcos_neg : Real.cos (b * x) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hbx1 (by linarith [Real.pi_pos])
      exact ⟨Function.mem_support.mpr (mul_ne_zero
        (neg_pos.mpr (deriv_deriv_bernoulliQuotientDeriv_neg hx_pos)).ne' (by linarith)), hx_pos⟩
    have hvol_pos : 0 < volume I := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos,
        show Real.pi / b - Real.pi / (2 * b) = Real.pi / (2 * b) by field_simp [hb.ne']; ring]
      exact div_pos Real.pi_pos (by positivity)
    exact lt_of_lt_of_le hvol_pos (measure_mono hsub)
  have heq : ∫ x in Set.Ioi (0 : ℝ), g x =
      -(∫ x in Set.Ioi (0 : ℝ),
        deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (b * x))) := by
    simp_rw [g, neg_mul, integral_neg]
  linarith

/-- For every `h > 0`, `x ↦ deriv (deriv bernoulliQuotientDeriv) x * (1 - cos (√h * x))` is
integrable on `(0, ∞)`. -/
theorem integrableOn_deriv_deriv_bernoulliQuotientDeriv_mul_one_sub_cos {h : ℝ} (hh : 0 < h) :
    IntegrableOn
      (fun x : ℝ ↦ deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (Real.sqrt h * x)))
      (Set.Ioi (0 : ℝ)) := by
  by_contra hnot
  exact (integral_f''_mul_one_sub_cos_neg (Real.sqrt_pos.mpr hh)).ne
    (MeasureTheory.integral_undef hnot)

private lemma tendsto_mul_bounded_div_atTop {f φ : ℝ → ℝ} {c : ℝ} (M : ℝ)
    (hf : Tendsto f atTop (𝓝 0)) (hc : 0 < c) (hφ : ∀ x, |φ x| ≤ M) :
    Tendsto (fun x : ℝ ↦ f x * φ x / c) atTop (𝓝 0) := by
  have hb : Tendsto (fun x : ℝ ↦ M * ‖f x‖ / c) atTop (𝓝 0) := by
    simpa using (hf.norm.const_mul M).div_const c
  refine squeeze_zero_norm (fun x ↦ ?_) hb
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hc, ← Real.norm_eq_abs, mul_comm M]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hφ x) (norm_nonneg _)) hc.le

/-- Three-fold integration-by-parts representation of Mathieu's series for `h > 0`:
$F(h) = \frac{1}{2h} + \frac{1}{2h^2} \int_0^\infty f''(x)(1 - \cos(\sqrt{h}\,x))\,dx$. -/
theorem mathieuSeries_eq_one_div_two_mul_add_integral {h : ℝ} (hh : 0 < h) :
    mathieuSeries h = 1 / (2 * h) + 1 / (2 * h ^ 2) *
      ∫ x in Set.Ioi (0 : ℝ),
        deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (Real.sqrt h * x)) := by
  set b : ℝ := Real.sqrt h
  have hb : 0 < b := Real.sqrt_pos.mpr hh
  have hb_sq : b ^ 2 = h := Real.sq_sqrt hh.le
  let W_raw : ℝ → ℝ := fun x ↦
    -bernoulliQuotient x * Real.cos (b * x) / b +
      bernoulliQuotientDeriv x * Real.sin (b * x) / b ^ 2 -
      deriv bernoulliQuotientDeriv x * (1 - Real.cos (b * x)) / b ^ 3
  let W : ℝ → ℝ := fun x ↦ if x = 0 then -1 / b else W_raw x
  let W' : ℝ → ℝ := fun x ↦
    bernoulliQuotient x * Real.sin (b * x) -
      deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (b * x)) / b ^ 3
  have hcont : ContinuousWithinAt W (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto W (𝓝[>] 0) (𝓝 (W 0))
    have hW0 : W 0 = -1 / b := by simp [W]
    rw [hW0]
    have hq : Tendsto bernoulliQuotient (𝓝[>] 0) (𝓝 1) :=
      tendsto_bernoulliQuotient_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ hx.ne')
    have hf : Tendsto bernoulliQuotientDeriv (𝓝[>] 0) (𝓝 (-1 / 2)) :=
      tendsto_bernoulliQuotientDeriv_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ hx.ne')
    have hf' := tendsto_deriv_bernoulliQuotientDeriv_nhdsGT_zero
    have hcos0 : Tendsto (fun x : ℝ ↦ Real.cos (b * x)) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((show Continuous fun x : ℝ ↦ Real.cos (b * x) by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hsin0 : Tendsto (fun x : ℝ ↦ Real.sin (b * x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Continuous fun x : ℝ ↦ Real.sin (b * x) by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have h1 : Tendsto (fun x : ℝ ↦ -bernoulliQuotient x * Real.cos (b * x) / b)
        (𝓝[>] 0) (𝓝 (-1 / b)) := by simpa [neg_div] using (hq.neg.mul hcos0).div_const b
    have h2 : Tendsto (fun x : ℝ ↦ bernoulliQuotientDeriv x * Real.sin (b * x) / b ^ 2)
        (𝓝[>] 0) (𝓝 0) := by simpa using (hf.mul hsin0).div_const (b ^ 2)
    have hone_sub : Tendsto (fun x : ℝ ↦ 1 - Real.cos (b * x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcos0
    have h3 : Tendsto
        (fun x : ℝ ↦ deriv bernoulliQuotientDeriv x * (1 - Real.cos (b * x)) / b ^ 3)
        (𝓝[>] 0) (𝓝 0) := by simpa using (hf'.mul hone_sub).div_const (b ^ 3)
    have hraw : Tendsto W_raw (𝓝[>] 0) (𝓝 (-1 / b)) := by simpa [W_raw] using (h1.add h2).sub h3
    exact hraw.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; simp [W, hx.out.ne'])
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt W (W' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.out.ne'
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (b * t)) (b * Real.cos (b * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul b).sin
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (b * t)) (-b * Real.sin (b * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul b).cos
    have hd1 := (((hasDerivAt_bernoulliQuotient hx0).neg).mul hcos).div_const b
    have hd2 := ((hasDerivAt_bernoulliQuotientDeriv hx0).mul hsin).div_const (b ^ 2)
    have hd3 := ((hasDerivAt_deriv_bernoulliQuotientDeriv hx0).mul
      ((hasDerivAt_const x (1 : ℝ)).sub hcos)).div_const (b ^ 3)
    have hraw : HasDerivAt W_raw (W' x) x :=
      ((hd1.add hd2).sub hd3).congr_deriv (by dsimp [W']; field_simp [hb.ne']; ring)
    refine hraw.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx.out] with y hy
    simp [W, hy.out.ne']
  have hlim : Tendsto W atTop (𝓝 0) := by
    have hq_neg : Tendsto (fun x : ℝ ↦ -bernoulliQuotient x) atTop (𝓝 0) := by
      simpa using tendsto_bernoulliQuotient_atTop.neg
    have h1 := tendsto_mul_bounded_div_atTop 1 hq_neg hb fun x ↦ Real.abs_cos_le_one (b * x)
    have h2 := tendsto_mul_bounded_div_atTop 1 tendsto_bernoulliQuotientDeriv_atTop (pow_pos hb 2)
      fun x ↦ Real.abs_sin_le_one (b * x)
    have h3 := tendsto_mul_bounded_div_atTop 2 tendsto_deriv_bernoulliQuotientDeriv_atTop
      (pow_pos hb 3) fun x ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
        linarith [Real.neg_one_le_cos (b * x)]
    have hraw : Tendsto W_raw atTop (𝓝 0) := by simpa [W_raw] using (h1.add h2).sub h3
    exact hraw.congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; simp [W, hx.ne'])
  have hfun : (fun x : ℝ ↦ bernoulliQuotient x * Real.sin (b * x)) =
      fun x : ℝ ↦ x / (Real.exp x - 1) * Real.sin (Real.sqrt h * x) :=
    funext fun x ↦ by rw [bernoulliQuotient_def]
  have hint1 : IntegrableOn (fun x : ℝ ↦ bernoulliQuotient x * Real.sin (b * x))
      (Set.Ioi (0 : ℝ)) := hfun ▸ integrableOn_div_exp_sub_one_mul_sin_sqrt hh
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (b * x)) / b ^ 3)
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_deriv_deriv_bernoulliQuotientDeriv_mul_one_sub_cos hh).div_const (b ^ 3)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hint1.sub hint2) hlim
  have hW0 : W 0 = -1 / b := by simp [W]
  have hsplit : ∫ x in Set.Ioi (0 : ℝ), W' x =
      2 * b * mathieuSeries h -
        (∫ x in Set.Ioi (0 : ℝ),
          deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (b * x))) / b ^ 3 := by
    dsimp [W']
    rw [integral_sub hint1 hint2, integral_div, hfun, integral_div_exp_sub_one_mul_sin_sqrt hh]
  rw [hW0, hsplit] at hftc
  set I : ℝ := ∫ x in Set.Ioi (0 : ℝ),
    deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (b * x))
  have hb4 : b ^ 4 = h ^ 2 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb_sq]
  have hsolve : mathieuSeries h = 1 / (2 * b ^ 2) + 1 / (2 * b ^ 4) * I := by
    field_simp [hb.ne'] at hftc ⊢; linarith
  rw [hsolve, hb_sq, hb4]

/-- Schröder's strict upper bound on Mathieu's series: for every `h > 0`,
$F(h) < \frac{1}{2h}$. -/
theorem mathieuSeries_lt_one_div_two_mul {h : ℝ} (hh : 0 < h) :
    mathieuSeries h < 1 / (2 * h) := by
  rw [mathieuSeries_eq_one_div_two_mul_add_integral hh]
  have hneg := integral_f''_mul_one_sub_cos_neg (Real.sqrt_pos.mpr hh)
  have hcoef : 0 < 1 / (2 * h ^ 2) := by positivity
  linarith [mul_neg_of_pos_of_neg hcoef hneg]

private lemma integrableOn_neg_f''_mul_one_add_cos (b : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ -deriv (deriv bernoulliQuotientDeriv) x * (1 + Real.cos (b * x)))
      (Set.Ioi (0 : ℝ)) := by
  simpa [neg_mul] using (integrableOn_f''_mul_bounded (by fun_prop) fun x ↦ by
    rw [abs_of_nonneg (by linarith [Real.neg_one_le_cos (b * x)])]
    linarith [Real.cos_le_one (b * x)]).neg

private lemma integral_neg_f''_mul_one_add_cos_pos {b : ℝ} (hb : 0 < b) :
    0 < ∫ x in Set.Ioi (0 : ℝ),
      -deriv (deriv bernoulliQuotientDeriv) x * (1 + Real.cos (b * x)) := by
  let g : ℝ → ℝ := fun x ↦ -deriv (deriv bernoulliQuotientDeriv) x * (1 + Real.cos (b * x))
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := integrableOn_neg_f''_mul_one_add_cos b
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (neg_nonneg.mpr (deriv_deriv_bernoulliQuotientDeriv_neg hx.out).le)
      (by linarith [Real.neg_one_le_cos (b * x)])
  rw [setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int]
  let J : Set ℝ := Set.Ioo 0 (Real.pi / (2 * b))
  have hsub : J ⊆ Function.support g ∩ Set.Ioi (0 : ℝ) := by
    intro x hx
    have hbx_hi : b * x < Real.pi / 2 := by
      have := (lt_div_iff₀ (mul_pos zero_lt_two hb)).mp hx.2; linarith
    have hcos_pos : 0 < Real.cos (b * x) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hb hx.1, Real.pi_pos], hbx_hi⟩
    exact ⟨Function.mem_support.mpr (mul_ne_zero
      (neg_pos.mpr (deriv_deriv_bernoulliQuotientDeriv_neg hx.1)).ne' (by linarith)), hx.1⟩
  have hvol_pos : 0 < volume J := by
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
    exact div_pos Real.pi_pos (by positivity)
  exact lt_of_lt_of_le hvol_pos (measure_mono hsub)

/-- Affouf's strict lower bound on Mathieu's series: for every `h > 0`,
$\frac{1}{2h} - \frac{1}{6h^2} < F(h)$. -/
theorem one_div_two_mul_sub_one_div_six_mul_sq_lt_mathieuSeries {h : ℝ} (hh : 0 < h) :
    1 / (2 * h) - 1 / (6 * h ^ 2) < mathieuSeries h := by
  set b : ℝ := Real.sqrt h
  have hb : 0 < b := Real.sqrt_pos.mpr hh
  have hdecomp : (fun x : ℝ ↦ deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (b * x))) =
      fun x : ℝ ↦ 2 * deriv (deriv bernoulliQuotientDeriv) x +
        (-deriv (deriv bernoulliQuotientDeriv) x * (1 + Real.cos (b * x))) :=
    funext fun _ ↦ by ring
  have hint_split : ∫ x in Set.Ioi (0 : ℝ),
      deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (b * x)) =
        -1 / 3 + ∫ x in Set.Ioi (0 : ℝ),
          -deriv (deriv bernoulliQuotientDeriv) x * (1 + Real.cos (b * x)) := by
    rw [hdecomp, integral_add (integrableOn_deriv_deriv_bernoulliQuotientDeriv.const_mul 2)
      (integrableOn_neg_f''_mul_one_add_cos b), integral_const_mul,
      integral_deriv_deriv_bernoulliQuotientDeriv]
    ring
  have hpos := integral_neg_f''_mul_one_add_cos_pos hb
  have hcoef : 0 < 1 / (2 * h ^ 2) := by positivity
  have halg : 1 / (2 * h ^ 2) * (-1 / 3) = -(1 / (6 * h ^ 2)) := by
    field_simp [hh.ne']; ring
  rw [mathieuSeries_eq_one_div_two_mul_add_integral hh]
  change 1 / (2 * h) - 1 / (6 * h ^ 2) <
    1 / (2 * h) + 1 / (2 * h ^ 2) *
      ∫ x in Set.Ioi (0 : ℝ), deriv (deriv bernoulliQuotientDeriv) x * (1 - Real.cos (b * x))
  rw [hint_split, mul_add, halg]
  linarith [mul_pos hcoef hpos]

/-- Combined two-sided bounds for Mathieu's series: for every `h > 0`,
$\frac{1}{2h} - \frac{1}{6h^2} < F(h) < \frac{1}{2h}$. -/
theorem mathieuSeries_bounds {h : ℝ} (hh : 0 < h) :
    1 / (2 * h) - 1 / (6 * h ^ 2) < mathieuSeries h ∧ mathieuSeries h < 1 / (2 * h) :=
  ⟨one_div_two_mul_sub_one_div_six_mul_sq_lt_mathieuSeries hh, mathieuSeries_lt_one_div_two_mul hh⟩

/-- Concrete evaluation of the two-sided bounds at `h = 1`:
$\frac{1}{3} < F(1) < \frac{1}{2}$. -/
theorem one_third_lt_mathieuSeries_one_and_lt_one_half :
    1 / 3 < mathieuSeries 1 ∧ mathieuSeries 1 < 1 / 2 := by
  have hb := mathieuSeries_bounds zero_lt_one
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Doubled form of Mathieu's strict upper bound: for every `h > 0`,
$\sum_{n=0}^{\infty} \frac{2(n + 1)}{((n + 1)^2 + h)^2} < \frac{1}{h}$. -/
theorem tsum_two_mul_lt_one_div {h : ℝ} (hh : 0 < h) :
    (∑' n : ℕ, 2 * ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2) < 1 / h := by
  have hrewrite : (∑' n : ℕ, 2 * ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2) =
      2 * mathieuSeries h := by
    simp_rw [mul_div_assoc, tsum_mul_left, ← mathieuSeries_def]
  rw [hrewrite]
  have hlt := mathieuSeries_lt_one_div_two_mul hh
  have htwo : 2 * (1 / (2 * h)) = 1 / h := by field_simp [hh.ne']
  linarith

/-- Concrete counterexample at `h = 1 > 0` showing that the doubled Mathieu series exceeds
`1 / (2 * 1) = 1 / 2`. -/
theorem not_tsum_two_mul_lt_one_div_two_mul_one :
    ¬ (∑' n : ℕ, 2 * ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + (1 : ℝ)) ^ 2) <
        1 / (2 * (1 : ℝ)) := by
  have hrewrite : (∑' n : ℕ, 2 * ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + (1 : ℝ)) ^ 2) =
      2 * mathieuSeries 1 := by
    simp_rw [mul_div_assoc, tsum_mul_left, ← mathieuSeries_def]
  rw [hrewrite]
  linarith [one_third_lt_mathieuSeries_one_and_lt_one_half.1]

/-- Refutation of the universal inequality claiming `< 1 / (2 * h)` for the doubled Mathieu series
for all `h > 0`. -/
theorem not_forall_pos_tsum_two_mul_lt_one_div_two_mul :
    ¬ ∀ h : ℝ, 0 < h →
        (∑' n : ℕ, 2 * ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + h) ^ 2) < 1 / (2 * h) :=
  fun H ↦ not_tsum_two_mul_lt_one_div_two_mul_one (H 1 zero_lt_one)

/-- Asymptotic vanishing of the alternating Mathieu series at infinity:
$\lim_{h \to \infty} S(h) = 0$. -/
theorem tendsto_alternatingMathieuSeries_atTop_nhds_zero :
    Tendsto alternatingMathieuSeries atTop (𝓝 0) := by
  have hinv : Tendsto (fun h : ℝ ↦ 1 / (2 * h)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ ↦ h⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun h : ℝ ↦ (2 : ℝ)⁻¹ * h⁻¹) atTop (𝓝 0) := by
      simpa using h1.const_mul (2 : ℝ)⁻¹
    exact h2.congr fun _ ↦ by ring
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  rw [Real.norm_eq_abs]
  exact (abs_alternatingMathieuSeries_le_mathieuSeries (by linarith)).trans
    (mathieuSeries_lt_one_div_two_mul hh).le

end Papers.arxiv_2109_13919
