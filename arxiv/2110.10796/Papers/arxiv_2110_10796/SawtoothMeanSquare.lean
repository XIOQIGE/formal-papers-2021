module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_10796.CircleDefs

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2110_10796.ArithmeticBounds
import Papers.arxiv_2110_10796.CircleArithmeticTails
import Papers.arxiv_2110_10796.HilbertVaaler

/-!
# Almost-Periodic Components and Mean-Square Sawtooth Circle Bound

Defines the almost-periodic component functions $\upphi_{1,m}(t)$ from Section 3 of
`arXiv:2110.10796v1`, proves their continuity, $1$-periodicity, evenness, zero mean
(``), uniform upper bound (``), and Parseval $L^2$ identity and lower
bound (``), and proves Lemma 4 (``–``): the dyadic
mean-square bound for the sawtooth circle sum $T(x^2)$ via Vaaler's trigonometric approximation,
change of variables $u = x^4$, first-derivative Van der Corput oscillatory bounds, and
Cauchy–Schwarz (``).

## Main declarations

* `Papers.arxiv_2110_10796.almostPeriodicComponent`,
  `Papers.arxiv_2110_10796.almostPeriodicComponent_def`,
  `Papers.arxiv_2110_10796.almostPeriodicComponent_zero`,
  `Papers.arxiv_2110_10796.almostPeriodicComponent_of_not_squarefree`,
  `Papers.arxiv_2110_10796.continuous_almostPeriodicComponent`,
  `Papers.arxiv_2110_10796.periodic_almostPeriodicComponent`,
  `Papers.arxiv_2110_10796.almostPeriodicComponent_neg`:
  the almost-periodic components $\upphi_{1,m}(t)$ and their basic analytic properties.
* `Papers.arxiv_2110_10796.integral_almostPeriodicComponent_unit`,
  `Papers.arxiv_2110_10796.exists_abs_almostPeriodicComponent_le`,
  `Papers.arxiv_2110_10796.integral_sq_almostPeriodicComponent_eq_tsum`,
  `Papers.arxiv_2110_10796.integral_sq_almostPeriodicComponent_ge`:
  mean-zero (``), sup-norm (``), and $L^2$ Parseval identity and lower
  bound (``) for $\upphi_{1,m}$.
* `Papers.arxiv_2110_10796.exists_dyadicAvg_sawtoothCircleSum_sq_le`:
  Lemma 4 (``), $\frac{1}{X} \int_X^{2X} T(x^2)^2\,dx \ll X^2 (\log X)^4$.
* `Papers.arxiv_2110_10796.exists_dyadicAvg_inv_sq_abs_sawtoothCircleSum_le`:
  Cauchy–Schwarz $L^1$ consequence (``),
  $\frac{1}{X} \int_X^{2X} x^{-2} |T(x^2)|\,dx \ll X^{-1} (\log X)^2$.

## Source correspondence

Formalizes the definition of $\upphi_{1,m}$ (Proposition 2, `main.tex`), Lemma 4
(``–``), the $L^1$ consequence used in ``, and the
Fourier/$L^2$ properties ``, ``, `` from
`main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2110_10796

/-! ### 1. Almost-Periodic Components $\upphi_{1,m}$ (``–``) -/

/-- The $m$-th almost-periodic component function
$$\upphi_{1,m}(t) = -\frac{\sqrt{2}}{\pi}\frac{\mu^2(m)}{m}
  \sum_{k=1}^{\infty} \frac{r_2(mk^2)}{k^2}\cos(2\pi k t)$$
from Proposition 2 of `arXiv:2110.10796v1`. -/
noncomputable def almostPeriodicComponent (m : ℕ) (t : ℝ) : ℝ :=
  -(Real.sqrt 2 / Real.pi) * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ)) *
    ∑' k : ℕ, (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)

/-- Definitional unfolding of `almostPeriodicComponent`. -/
theorem almostPeriodicComponent_def (m : ℕ) (t : ℝ) :
    almostPeriodicComponent m t =
      -(Real.sqrt 2 / Real.pi) * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ)) *
        ∑' k : ℕ, (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 *
          Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) := by rfl

/-- Vanishing of `almostPeriodicComponent` at $m = 0$. -/
@[simp]
theorem almostPeriodicComponent_zero (t : ℝ) : almostPeriodicComponent 0 t = 0 := by
  rw [almostPeriodicComponent_def]; simp

/-- Vanishing of `almostPeriodicComponent m` whenever $m$ is not square-free. -/
theorem almostPeriodicComponent_of_not_squarefree {m : ℕ} (hm : ¬ Squarefree m) (t : ℝ) :
    almostPeriodicComponent m t = 0 := by
  rw [almostPeriodicComponent_def, ArithmeticFunction.moebiusSq_apply_of_not_squarefree hm]; simp

private noncomputable def apCoeff (m k : ℕ) : ℝ :=
  (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2

private noncomputable def apCosSeries (m : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, apCoeff m k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)

private noncomputable def apCosPartial (m N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, apCoeff m k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)

private lemma apCoeff_nonneg (m k : ℕ) : 0 ≤ apCoeff m k :=
  div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private lemma abs_apCosTerm_le (m k : ℕ) (t : ℝ) :
    |apCoeff m k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)| ≤ apCoeff m k := by
  rw [abs_mul, abs_of_nonneg (apCoeff_nonneg m k)]
  exact mul_le_of_le_one_right (apCoeff_nonneg m k) (Real.abs_cos_le_one _)

private lemma continuous_apCosPartial (m N : ℕ) : Continuous (apCosPartial m N) :=
  continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

private lemma abs_apCosPartial_le {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (t : ℝ) :
    |apCosPartial m N t| ≤ ∑' k : ℕ, apCoeff m k := by
  calc |apCosPartial m N t|
      ≤ ∑ k ∈ Finset.range N, |apCoeff m k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, apCoeff m k := Finset.sum_le_sum fun k _ ↦ abs_apCosTerm_le m k t
    _ ≤ ∑' k : ℕ, apCoeff m k :=
        (summable_sumTwoSquares_mul_sq_div_sq hm).sum_le_tsum _ fun k _ ↦ apCoeff_nonneg m k

private lemma tendsto_apCosPartial {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    Tendsto (fun N ↦ apCosPartial m N t) atTop (𝓝 (apCosSeries m t)) :=
  ((summable_sumTwoSquares_mul_sq_div_sq hm).of_norm_bounded fun k ↦ by
    rw [Real.norm_eq_abs]; exact abs_apCosTerm_le m k t).hasSum.tendsto_sum_nat

/-- Continuity of `almostPeriodicComponent m` on $\mathbb{R}$, proved by the Weierstrass $M$-test
via `summable_sumTwoSquares_mul_sq_div_sq`. -/
theorem continuous_almostPeriodicComponent (m : ℕ) : Continuous (almostPeriodicComponent m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [show almostPeriodicComponent 0 = fun _ ↦ 0 from funext almostPeriodicComponent_zero]
    exact continuous_const
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hcont : Continuous (apCosSeries m) :=
      continuous_tsum
        (fun _ ↦ continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
        (summable_sumTwoSquares_mul_sq_div_sq hm)
        (fun k t ↦ by rw [Real.norm_eq_abs]; exact abs_apCosTerm_le m k t)
    exact continuous_const.mul hcont

/-- $1$-periodicity of `almostPeriodicComponent m`. -/
theorem periodic_almostPeriodicComponent (m : ℕ) :
    Function.Periodic (almostPeriodicComponent m) 1 := fun t ↦ by
  simp only [almostPeriodicComponent_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  congr 1
  have harg : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (t + 1) =
      2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
  rw [harg]
  exact (Real.cos_periodic.nat_mul (k + 1)) (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)

/-- Evenness of `almostPeriodicComponent m`: $\upphi_{1,m}(-t) = \upphi_{1,m}(t)$. -/
theorem almostPeriodicComponent_neg (m : ℕ) (t : ℝ) :
    almostPeriodicComponent m (-t) = almostPeriodicComponent m t := by
  simp only [almostPeriodicComponent_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  congr 1
  rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (-t) =
      -(2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) by ring, Real.cos_neg]

private lemma integral_cos_two_pi_mul_int {n : ℤ} (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * t) = 0 := by
  let c : ℝ := 2 * Real.pi * (n : ℝ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.sin (c * x) / c) (Real.cos (c * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
    have h2 := ((Real.hasDerivAt_sin (c * t)).comp t h1).div_const c
    rwa [mul_div_cancel_right₀ _ hc] at h2
  have hcont : Continuous (fun t : ℝ ↦ Real.cos (c * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  have hsin1 : Real.sin c = 0 := by
    rw [show c = ((2 * n : ℤ) : ℝ) * Real.pi by dsimp [c]; push_cast; ring]
    exact Real.sin_int_mul_pi (2 * n)
  simp [hsin1]

private lemma integral_cos_two_pi_mul_cos_two_pi (j k : ℕ) :
    ∫ t in (0 : ℝ)..1,
      Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) =
      if j = k then (1 / 2 : ℝ) else 0 := by
  have hrewrite : ∀ t : ℝ,
      Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) =
      (1 / 2 : ℝ) *
        (Real.cos (2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) +
          Real.cos (2 * Real.pi * (((j + k + 2 : ℤ) : ℝ)) * t)) := fun t ↦ by
    have h2 := Real.two_mul_cos_mul_cos
      (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)
    have hsub : 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t - 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t =
        2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t := by push_cast; ring
    have hadd : 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t =
        2 * Real.pi * (((j + k + 2 : ℤ) : ℝ)) * t := by push_cast; ring
    rw [hsub, hadd] at h2; linarith
  simp_rw [hrewrite]
  have hc1 : Continuous fun t : ℝ ↦ Real.cos (2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hc2 : Continuous fun t : ℝ ↦ Real.cos (2 * Real.pi * (((j + k + 2 : ℤ) : ℝ)) * t) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
    integral_cos_two_pi_mul_int (by omega : ((j : ℤ) + (k : ℤ) + 2) ≠ 0), add_zero]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [integral_cos_two_pi_mul_int (by omega : ((j : ℤ) - (k : ℤ)) ≠ 0), mul_zero]
    simp [hjk]

/-- Zero-mean identity (``):
$\int_0^1 \upphi_{1,m}(t)\,dt = 0$ for every $m \in \mathbb{N}$. -/
theorem integral_almostPeriodicComponent_unit (m : ℕ) :
    ∫ t in (0 : ℝ)..1, almostPeriodicComponent m t = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [almostPeriodicComponent_zero]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have htend : Tendsto (fun N ↦ ∫ t in (0 : ℝ)..1, apCosPartial m N t) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, apCosSeries m t)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ ∑' k, apCoeff m k)
        (Eventually.of_forall fun N ↦ (continuous_apCosPartial m N).aestronglyMeasurable)
        (Eventually.of_forall fun N ↦ Eventually.of_forall fun t _ ↦ by
          simpa [Real.norm_eq_abs] using abs_apCosPartial_le hm N t)
        intervalIntegrable_const
        (Eventually.of_forall fun t _ ↦ tendsto_apCosPartial hm t)
    have hzero : ∀ N, ∫ t in (0 : ℝ)..1, apCosPartial m N t = 0 := fun N ↦ by
      dsimp only [apCosPartial]
      have hterm_int : ∀ k ∈ Finset.range N, IntervalIntegrable
          (fun t : ℝ ↦ apCoeff m k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)) volume 0 1 :=
        fun k _ ↦ (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_finsetSum hterm_int]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      have h0 : ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using
          integral_cos_two_pi_mul_int (by omega : (k + 1 : ℤ) ≠ 0)
      rw [h0, mul_zero]
    have hF : ∫ t in (0 : ℝ)..1, apCosSeries m t = 0 :=
      tendsto_nhds_unique htend (by simp [hzero])
    have hpt : almostPeriodicComponent m = fun t : ℝ ↦
        (-(Real.sqrt 2 / Real.pi) * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ))) *
          apCosSeries m t := rfl
    rw [hpt, intervalIntegral.integral_const_mul, hF, mul_zero]

/-- Uniform sup-norm bound (``): there exists an absolute constant $\mathfrak{a} > 0$
such that $|\upphi_{1,m}(t)| \le \mathfrak{a}\, \mu^2(m)\, r_2(m) / m$ for all $m \ge 1$ and
$t \in \mathbb{R}$. -/
theorem exists_abs_almostPeriodicComponent_le :
    ∃ a > 0, ∀ m : ℕ, ∀ t : ℝ, 1 ≤ m →
      |almostPeriodicComponent m t| ≤
        a * (ArithmeticFunction.moebiusSq m : ℝ) * (sumTwoSquares m : ℝ) / (m : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_tsum_sumTwoSquares_mul_sq_div_sq
  refine ⟨(Real.sqrt 2 / Real.pi) * C, by positivity, fun m t hm ↦ ?_⟩
  rw [almostPeriodicComponent_def, abs_mul, abs_mul, abs_neg,
    abs_of_pos (div_pos (Real.sqrt_pos.mpr zero_lt_two) Real.pi_pos),
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have ha_sum := summable_sumTwoSquares_mul_sq_div_sq hm
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖apCoeff m k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)‖ :=
    ha_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [Real.norm_eq_abs]; exact abs_apCosTerm_le m k t
  have htsum_le : |apCosSeries m t| ≤ C * (sumTwoSquares m : ℝ) := by
    calc |apCosSeries m t| = ‖apCosSeries m t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖apCoeff m k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, apCoeff m k :=
          hnorm_sum.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using abs_apCosTerm_le m k t)
            ha_sum
      _ ≤ C * (sumTwoSquares m : ℝ) := hbd m hm
  calc Real.sqrt 2 / Real.pi * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ)) * |apCosSeries m t|
      ≤ Real.sqrt 2 / Real.pi * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ)) *
          (C * (sumTwoSquares m : ℝ)) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = (Real.sqrt 2 / Real.pi) * C * (ArithmeticFunction.moebiusSq m : ℝ) *
          (sumTwoSquares m : ℝ) / (m : ℝ) := by ring

private lemma summable_apCoeff_sq {m : ℕ} (hm : 1 ≤ m) : Summable fun k : ℕ ↦ apCoeff m k ^ 2 := by
  have ha_sum := summable_sumTwoSquares_mul_sq_div_sq hm
  exact (ha_sum.mul_left (∑' j, apCoeff m j)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (ha_sum.le_tsum k fun j _ ↦ apCoeff_nonneg m j)
      (apCoeff_nonneg m k)

/-- Parseval $L^2$ identity (``): for every $m \ge 1$,
$$\int_0^1 \upphi_{1,m}(t)^2\,dt = \pi^{-2} \frac{\mu^2(m)}{m^2}
  \sum_{k=1}^{\infty} \frac{r_2(mk^2)^2}{k^4}.$$ -/
theorem integral_sq_almostPeriodicComponent_eq_tsum {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..1, almostPeriodicComponent m t ^ 2 =
      Real.pi ^ (-2 : ℝ) * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ) ^ 2) *
        ∑' k : ℕ, (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 4 := by
  have htend_int : Tendsto (fun N ↦ ∫ t in (0 : ℝ)..1, apCosPartial m N t ^ 2) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, apCosSeries m t ^ 2)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (∑' k, apCoeff m k) ^ 2)
      (Eventually.of_forall fun N ↦ ((continuous_apCosPartial m N).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_apCosPartial_le hm N t) 2)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ ↦ (tendsto_apCosPartial hm t).pow 2)
  have hSN_sq : ∀ N, ∫ t in (0 : ℝ)..1, apCosPartial m N t ^ 2 =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, apCoeff m k ^ 2 := fun N ↦ by
    have hexpand : ∀ t : ℝ, apCosPartial m N t ^ 2 =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (apCoeff m j * apCoeff m k) * (Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) *
            Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)) := fun t ↦ by
      rw [sq, apCosPartial, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexpand]
    have hcont_jk : ∀ j k : ℕ, Continuous fun t : ℝ ↦ (apCoeff m j * apCoeff m k) *
        (Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) *
          Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)) := fun _ _ ↦
      continuous_const.mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (continuous_finsetSum _ fun k _ ↦ hcont_jk j k).intervalIntegrable 0 1]
    have hinner : ∀ j ∈ Finset.range N,
        (∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range N, (apCoeff m j * apCoeff m k) *
          (Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) *
            Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t))) =
        (1 / 2 : ℝ) * apCoeff m j ^ 2 := fun j hj ↦ by
      rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hcont_jk j k).intervalIntegrable 0 1]
      have hterm : ∀ k ∈ Finset.range N,
          (∫ t in (0 : ℝ)..1, (apCoeff m j * apCoeff m k) *
            (Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) *
              Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t))) =
          if k = j then (1 / 2 : ℝ) * apCoeff m j ^ 2 else 0 := fun k _ ↦ by
        rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_mul_cos_two_pi]
        by_cases hkj : k = j
        · subst hkj; simp [sq]; ring
        · simp [hkj, Ne.symm hkj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) j]
      simp [hj]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hF_sq : ∫ t in (0 : ℝ)..1, apCosSeries m t ^ 2 = (1 / 2 : ℝ) * ∑' k, apCoeff m k ^ 2 :=
    tendsto_nhds_unique htend_int (by
      simpa [hSN_sq] using (summable_apCoeff_sq hm).hasSum.tendsto_sum_nat.const_mul (1 / 2 : ℝ))
  have hmoeb_sq :
      (ArithmeticFunction.moebiusSq m : ℝ) ^ 2 = (ArithmeticFunction.moebiusSq m : ℝ) := by
    rw [ArithmeticFunction.moebiusSq_apply]; split_ifs <;> norm_num
  have hpi_pow : Real.pi ^ (-2 : ℝ) = (Real.pi ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg Real.pi_pos.le, Real.rpow_natCast]
  have htsum_eq : (∑' k, apCoeff m k ^ 2) =
      ∑' k : ℕ, (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 4 :=
    tsum_congr fun k ↦ by dsimp only [apCoeff]; rw [div_pow, ← pow_mul]
  have hpref : (-(Real.sqrt 2 / Real.pi) * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ))) ^ 2 *
      (1 / 2 : ℝ) = (Real.pi ^ 2)⁻¹ * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ) ^ 2) := by
    rw [mul_pow, neg_sq, div_pow, div_pow, Real.sq_sqrt zero_le_two, hmoeb_sq]
    field_simp [Real.pi_ne_zero]
  have hpt : ∀ t : ℝ, almostPeriodicComponent m t ^ 2 =
      ((-(Real.sqrt 2 / Real.pi) * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ))) ^ 2) *
        apCosSeries m t ^ 2 := fun t ↦ by rw [almostPeriodicComponent_def, mul_pow]; rfl
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, hF_sq, htsum_eq, hpi_pow, ← mul_assoc, hpref]

/-- Lower bound from the $k = 1$ term of Parseval's identity (``):
for every $m \ge 1$,
$$\pi^{-2} \mu^2(m) \frac{r_2(m)^2}{m^2} \le \int_0^1 \upphi_{1,m}(t)^2\,dt.$$ -/
theorem integral_sq_almostPeriodicComponent_ge {m : ℕ} (hm : 1 ≤ m) :
    Real.pi ^ (-2 : ℝ) * (ArithmeticFunction.moebiusSq m : ℝ) * (sumTwoSquares m : ℝ) ^ 2 /
        (m : ℝ) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, almostPeriodicComponent m t ^ 2 := by
  rw [integral_sq_almostPeriodicComponent_eq_tsum hm]
  have hsum4 : Summable fun k : ℕ ↦
      (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 4 :=
    (summable_apCoeff_sq hm).congr fun k ↦ by dsimp only [apCoeff]; rw [div_pow, ← pow_mul]
  have h0 : (sumTwoSquares m : ℝ) ^ 2 ≤
      ∑' k : ℕ, (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 4 := by
    simpa using hsum4.le_tsum 0 fun _ _ ↦ by positivity
  calc Real.pi ^ (-2 : ℝ) * (ArithmeticFunction.moebiusSq m : ℝ) * (sumTwoSquares m : ℝ) ^ 2 /
          (m : ℝ) ^ 2
      = Real.pi ^ (-2 : ℝ) * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ) ^ 2) *
          (sumTwoSquares m : ℝ) ^ 2 := by ring
    _ ≤ Real.pi ^ (-2 : ℝ) * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ) ^ 2) *
          ∑' k : ℕ, (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left h0 (by positivity)

/-! ### 2. Lemma 4: Mean-Square Bound on $T(x^2)$ (``–``) -/

private noncomputable def sawtoothExpSum (h : ℕ) (Y : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * (h : ℝ) * Real.sqrt (Y ^ 2 - (m : ℝ) ^ 2) : ℝ) : ℂ))

private noncomputable def oscLower (X : ℝ) (m n : ℕ) : ℝ :=
  max ((m : ℝ) ^ 2) (max ((n : ℝ) ^ 2) (X ^ 4))

private noncomputable def oscPhase (h m n : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (Complex.I *
    ((2 * Real.pi * (h : ℝ) * (Real.sqrt (u - (m : ℝ) ^ 2) - Real.sqrt (u - (n : ℝ) ^ 2)) : ℝ) : ℂ))

private lemma sawtoothExpSum_re (h : ℕ) (Y : ℝ) :
    (sawtoothExpSum h Y).re =
      ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊,
        (sumTwoSquares m : ℝ) *
          Real.cos (2 * Real.pi * (h : ℝ) * Real.sqrt (Y ^ 2 - (m : ℝ) ^ 2)) := by
  simp only [sawtoothExpSum, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

private lemma sawtoothExpSum_im (h : ℕ) (Y : ℝ) :
    (sawtoothExpSum h Y).im =
      ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊,
        (sumTwoSquares m : ℝ) *
          Real.sin (2 * Real.pi * (h : ℝ) * Real.sqrt (Y ^ 2 - (m : ℝ) ^ 2)) := by
  simp only [sawtoothExpSum, Complex.im_sum, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

private lemma sum_Icc_floor_eq_sum_ite {α : Type*} [AddCommMonoid α] {Y M : ℝ}
    (hY : 0 ≤ Y) (hYM : Y ≤ M) (f : ℕ → α) :
    ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, f m =
      ∑ m ∈ Finset.Icc 0 ⌊M⌋₊, if (m : ℝ) ≤ Y then f m else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
  exact ⟨fun hm ↦ ⟨hm.trans (Nat.floor_mono hYM), (Nat.le_floor_iff hY).mp hm⟩,
    fun ⟨_, hmY⟩ ↦ (Nat.le_floor_iff hY).mpr hmY⟩

private lemma intervalIntegrable_of_aestronglyMeasurable_of_norm_le {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hbd : ∀ x ∈ Set.Ioc a b, ‖f x‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono' hmeas
    (ae_restrict_of_forall_mem measurableSet_Ioc hbd)

private lemma aestronglyMeasurable_sawtoothCircleSum_sq {X : ℝ} (hX : 2 ≤ X) :
    AEStronglyMeasurable (fun x : ℝ ↦ sawtoothCircleSum (x ^ 2))
      (volume.restrict (Set.Ioc X (2 * X))) := by
  let g : ℝ → ℝ := fun x ↦
    ∑ m ∈ Finset.Icc 0 ⌊4 * X ^ 2⌋₊,
      if (m : ℝ) ≤ x ^ 2 then
        (sumTwoSquares m : ℝ) * sawtoothPsi (Real.sqrt ((x ^ 2) ^ 2 - (m : ℝ) ^ 2))
      else 0
  have hmeas_psi : Measurable sawtoothPsi := by
    rw [show sawtoothPsi = fun t : ℝ ↦ t - (⌊t⌋ : ℝ) - 1 / 2 from funext sawtoothPsi_def]
    exact (measurable_id.sub (measurable_from_top.comp (Int.measurable_floor (R := ℝ)))).sub
      measurable_const
  have hmeas_g : Measurable g :=
    Finset.measurable_sum _ fun _ _ ↦ Measurable.ite
      (measurableSet_le measurable_const (measurable_id.pow_const 2))
      (measurable_const.mul (hmeas_psi.comp (Real.continuous_sqrt.measurable.comp
        (((measurable_id.pow_const 2).pow_const 2).sub measurable_const))))
      measurable_const
  refine hmeas_g.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [sawtoothCircleSum_def]
  exact (sum_Icc_floor_eq_sum_ite (sq_nonneg x) (by nlinarith [hx.1, hx.2]) _).symm

private lemma abs_sawtoothCircleSum_sq_le {X x : ℝ} (hX : 2 ≤ X) (hx : x ∈ Set.Icc X (2 * X)) :
    |sawtoothCircleSum (x ^ 2)| ≤ 18 * X ^ 2 := by
  have hx1 : 1 ≤ x ^ 2 := by nlinarith [hx.1]
  have hx2 : x ^ 2 ≤ 4 * X ^ 2 := by nlinarith [hx.1, hx.2]
  rw [sawtoothCircleSum_def]
  calc |∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊,
          (sumTwoSquares m : ℝ) * sawtoothPsi (Real.sqrt ((x ^ 2) ^ 2 - (m : ℝ) ^ 2))|
      ≤ ∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ) * (1 / 2 : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_sawtoothPsi_le_half _) (Nat.cast_nonneg _)
    _ = (∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ)) * (1 / 2 : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (9 * (4 * X ^ 2)) * (1 / 2 : ℝ) := by
        gcongr; exact (sum_sumTwoSquares_le hx1).trans (by linarith)
    _ = 18 * X ^ 2 := by ring

private lemma intervalIntegrable_sawtoothCircleSum_sq_sq {X : ℝ} (hX : 2 ≤ X) :
    IntervalIntegrable (fun x : ℝ ↦ (sawtoothCircleSum (x ^ 2)) ^ 2) volume X (2 * X) := by
  refine intervalIntegrable_of_aestronglyMeasurable_of_norm_le (C := (18 * X ^ 2) ^ 2)
    (by linarith) ((aestronglyMeasurable_sawtoothCircleSum_sq hX).pow 2) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_sawtoothCircleSum_sq_le hX (Set.Ioc_subset_Icc_self hx)) 2

private lemma aestronglyMeasurable_sawtoothExpSum_sq {X : ℝ} (hX : 2 ≤ X) (h : ℕ) :
    AEStronglyMeasurable (fun x : ℝ ↦ sawtoothExpSum h (x ^ 2))
      (volume.restrict (Set.Ioc X (2 * X))) := by
  let g : ℝ → ℂ := fun x ↦
    ∑ m ∈ Finset.Icc 0 ⌊4 * X ^ 2⌋₊,
      if (m : ℝ) ≤ x ^ 2 then
        (sumTwoSquares m : ℂ) * Complex.exp (Complex.I *
          ((2 * Real.pi * (h : ℝ) * Real.sqrt ((x ^ 2) ^ 2 - (m : ℝ) ^ 2) : ℝ) : ℂ))
      else 0
  have hmeas_g : Measurable g :=
    Finset.measurable_sum _ fun _ _ ↦ Measurable.ite
      (measurableSet_le measurable_const (measurable_id.pow_const 2))
      (measurable_const.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp
            (((measurable_id.pow_const 2).pow_const 2).sub measurable_const)))))))
      measurable_const
  refine hmeas_g.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (sum_Icc_floor_eq_sum_ite (sq_nonneg x) (by nlinarith [hx.1, hx.2]) _).symm

private lemma norm_sawtoothExpSum_sq_le {X x : ℝ} (hX : 2 ≤ X) (hx : x ∈ Set.Icc X (2 * X))
    (h : ℕ) : ‖sawtoothExpSum h (x ^ 2)‖ ≤ 36 * X ^ 2 := by
  have hx1 : 1 ≤ x ^ 2 := by nlinarith [hx.1]
  have hx2 : x ^ 2 ≤ 4 * X ^ 2 := by nlinarith [hx.1, hx.2]
  calc ‖sawtoothExpSum h (x ^ 2)‖
      ≤ ∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ) := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ ?_)
        rw [norm_mul, Complex.norm_natCast, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
          mul_one]
    _ ≤ 9 * x ^ 2 := sum_sumTwoSquares_le hx1
    _ ≤ 36 * X ^ 2 := by linarith

private lemma intervalIntegrable_norm_sawtoothExpSum_sq_sq {X : ℝ} (hX : 2 ≤ X) (h : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ ‖sawtoothExpSum h (x ^ 2)‖ ^ 2) volume X (2 * X) := by
  refine intervalIntegrable_of_aestronglyMeasurable_of_norm_le (C := (36 * X ^ 2) ^ 2)
    (by linarith) (((aestronglyMeasurable_sawtoothExpSum_sq hX h).norm).pow 2) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (norm_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_sawtoothExpSum_sq_le hX (Set.Ioc_subset_Icc_self hx) h) 2

private lemma harmonic_sum_le_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
    have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hk1_pos.ne']; ring
    linarith

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hIoc1 : Finset.Ioc 1 N = Finset.Icc 2 N := by ext n; simp; omega
    have htele : ∀ k : ℕ, 1 ≤ k →
        ∑ n ∈ Finset.Icc 2 k, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
          1 - 1 / (k : ℝ) := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ r hr ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hN, hIoc1]
    simp only [Nat.cast_one, one_pow, div_one]
    have hle : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * (n : ℝ) := by rw [hcast]; nlinarith
      have h1 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ (1 : ℝ) / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) :=
        one_div_le_one_div_of_le hpos (by rw [sq, hcast]; nlinarith)
      have h2 : (1 : ℝ) / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) =
          (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
        have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        rw [hcast]; field_simp [hnm1, hn0]; ring
      linarith
    linarith [htele N hN, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private lemma integral_comp_mul_deriv_complex {f f' : ℝ → ℝ} {g : ℝ → ℂ} {a b : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) (h' : ContinuousOn f' (Set.uIcc a b))
    (hg : Continuous g) :
    (∫ x in a..b, (f' x : ℂ) * g (f x)) = ∫ u in f a..f b, g u := by
  have hf_cont : ContinuousOn f (Set.uIcc a b) :=
    fun x hx ↦ (h x hx).continuousAt.continuousWithinAt
  have hprod_int : IntervalIntegrable (fun x ↦ (f' x : ℂ) * g (f x)) volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn h').mul
      (hg.comp_continuousOn hf_cont)).intervalIntegrable
  have hg_int : IntervalIntegrable g volume (f a) (f b) := hg.intervalIntegrable (f a) (f b)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hprod_int,
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hg_int]
    have hre : ∀ x, Complex.reCLM ((f' x : ℂ) * g (f x)) =
        ((fun u ↦ (g u).re) ∘ f) x * f' x := fun x ↦ by simp [Complex.reCLM_apply, mul_comm]
    simp_rw [hre, Complex.reCLM_apply]
    exact intervalIntegral.integral_comp_mul_deriv h h' (Complex.continuous_re.comp hg)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hprod_int,
      ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hg_int]
    have him : ∀ x, Complex.imCLM ((f' x : ℂ) * g (f x)) =
        ((fun u ↦ (g u).im) ∘ f) x * f' x := fun x ↦ by simp [Complex.imCLM_apply, mul_comm]
    simp_rw [him, Complex.imCLM_apply]
    exact intervalIntegral.integral_comp_mul_deriv h h' (Complex.continuous_im.comp hg)

private lemma continuous_oscPhase (h m n : ℕ) : Continuous (oscPhase h m n) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul
      ((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).sub
        (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))))))

private lemma norm_integral_oscPhase_le_of_lt {X : ℝ} (hX : 2 ≤ X) {h m n : ℕ}
    (hh : 1 ≤ h) (hm : m ≤ ⌊4 * X ^ 2⌋₊) (hn : n ≤ ⌊4 * X ^ 2⌋₊) (hlt : n < m) :
    ‖∫ u in (oscLower X m n)..(16 * X ^ 4), oscPhase h m n u‖ ≤
      (256 / Real.pi) * X ^ 6 / ((h : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) := by
  set a₀ : ℝ := oscLower X m n
  set b₀ : ℝ := 16 * X ^ 4
  have hm_le : (m : ℝ) ≤ 4 * X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hm
  have hn_le : (n : ℝ) ≤ 4 * X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hn
  have hab : a₀ ≤ b₀ := max_le (by nlinarith)
    (max_le (by nlinarith) (by nlinarith [pow_nonneg (by linarith : 0 ≤ X) 4]))
  have hdiff_pos : 0 < (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
    have : (n : ℝ) < m := Nat.cast_lt.mpr hlt
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  rcases hab.eq_or_lt with heq | hab_lt
  · rw [heq, intervalIntegral.integral_same, norm_zero]; positivity
  · let g : ℝ → ℝ := fun u ↦
      2 * Real.pi * (h : ℝ) * (Real.sqrt (u - (m : ℝ) ^ 2) - Real.sqrt (u - (n : ℝ) ^ 2))
    let g' : ℝ → ℝ := fun u ↦
      Real.pi * (h : ℝ) * ((Real.sqrt (u - (m : ℝ) ^ 2))⁻¹ - (Real.sqrt (u - (n : ℝ) ^ 2))⁻¹)
    have hexp_cont : Continuous (oscPhase h m n) := continuous_oscPhase h m n
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min ((b₀ - a₀) / 2) ε
    have hδ_pos : 0 < δ := lt_min (by linarith) hε
    have haδ_le : a₀ + δ ≤ b₀ := by linarith [min_le_left ((b₀ - a₀) / 2) ε]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hexp_cont.intervalIntegrable (μ := volume) a₀ (a₀ + δ))
      (hexp_cont.intervalIntegrable (μ := volume) (a₀ + δ) b₀)).symm
    have hhead : ‖∫ u in a₀..(a₀ + δ), oscPhase h m n u‖ ≤ ε := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := a₀) (b := a₀ + δ) (f := oscPhase h m n)
        fun u _ ↦ by dsimp only [oscPhase]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [one_mul, show a₀ + δ - a₀ = δ by ring, abs_of_pos hδ_pos] at hbd
      exact hbd.trans (min_le_right _ _)
    have hum_pos : ∀ u ∈ Set.Icc (a₀ + δ) b₀, 0 < u - (m : ℝ) ^ 2 := fun u hu ↦ by
      have : (m : ℝ) ^ 2 ≤ a₀ := le_max_left _ _; linarith [hu.1]
    have hun_pos : ∀ u ∈ Set.Icc (a₀ + δ) b₀, 0 < u - (n : ℝ) ^ 2 := fun u hu ↦ by
      have : (n : ℝ) ^ 2 ≤ a₀ := (le_max_left _ _).trans (le_max_right _ _); linarith [hu.1]
    have hg_deriv : ∀ u ∈ Set.Icc (a₀ + δ) b₀, HasDerivAt g (g' u) u := fun u hu ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.sqrt (x - (m : ℝ) ^ 2))
          (1 / (2 * Real.sqrt (u - (m : ℝ) ^ 2))) u :=
        ((hasDerivAt_id u).sub_const _).sqrt (hum_pos u hu).ne'
      have h2 : HasDerivAt (fun x ↦ Real.sqrt (x - (n : ℝ) ^ 2))
          (1 / (2 * Real.sqrt (u - (n : ℝ) ^ 2))) u :=
        ((hasDerivAt_id u).sub_const _).sqrt (hun_pos u hu).ne'
      have h3 := (h1.sub h2).const_mul (2 * Real.pi * (h : ℝ))
      convert h3 using 1
      dsimp only [g']; ring
    have hg'_cont : ContinuousOn g' (Set.Icc (a₀ + δ) b₀) :=
      continuousOn_const.mul (ContinuousOn.sub
        ((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.inv₀
          fun u hu ↦ (Real.sqrt_pos.mpr (hum_pos u hu)).ne')
        ((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.inv₀
          fun u hu ↦ (Real.sqrt_pos.mpr (hun_pos u hu)).ne'))
    have hg'_rat : ∀ u ∈ Set.Icc (a₀ + δ) b₀,
        g' u = Real.pi * (h : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) /
          (Real.sqrt (u - (m : ℝ) ^ 2) * Real.sqrt (u - (n : ℝ) ^ 2) *
            (Real.sqrt (u - (m : ℝ) ^ 2) + Real.sqrt (u - (n : ℝ) ^ 2))) := fun u hu ↦ by
      dsimp only [g']
      set A := Real.sqrt (u - (m : ℝ) ^ 2)
      set B := Real.sqrt (u - (n : ℝ) ^ 2)
      have hA : 0 < A := Real.sqrt_pos.mpr (hum_pos u hu)
      have hB : 0 < B := Real.sqrt_pos.mpr (hun_pos u hu)
      have hAB : 0 < A + B := by positivity
      have hAsq : A ^ 2 = u - (m : ℝ) ^ 2 := Real.sq_sqrt (hum_pos u hu).le
      have hBsq : B ^ 2 = u - (n : ℝ) ^ 2 := Real.sq_sqrt (hun_pos u hu).le
      field_simp [hA.ne', hB.ne', hAB.ne']
      nlinarith [hAsq, hBsq]
    have hg'_pos : ∀ u ∈ Set.Icc (a₀ + δ) b₀, 0 < g' u := fun u hu ↦ by
      rw [hg'_rat u hu]
      have hA : 0 < Real.sqrt (u - (m : ℝ) ^ 2) := Real.sqrt_pos.mpr (hum_pos u hu)
      have hB : 0 < Real.sqrt (u - (n : ℝ) ^ 2) := Real.sqrt_pos.mpr (hun_pos u hu)
      positivity
    have hg'_anti : AntitoneOn g' (Set.Icc (a₀ + δ) b₀) := fun u hu v hv huv ↦ by
      rw [hg'_rat u hu, hg'_rat v hv]
      have hAu : 0 < Real.sqrt (u - (m : ℝ) ^ 2) := Real.sqrt_pos.mpr (hum_pos u hu)
      have hBu : 0 < Real.sqrt (u - (n : ℝ) ^ 2) := Real.sqrt_pos.mpr (hun_pos u hu)
      have hA_le : Real.sqrt (u - (m : ℝ) ^ 2) ≤ Real.sqrt (v - (m : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have hB_le : Real.sqrt (u - (n : ℝ) ^ 2) ≤ Real.sqrt (v - (n : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      gcongr
    have hvdc := MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_sharp
      haδ_le hg_deriv hg'_cont (Or.inr hg'_anti) (fun u hu ↦ (hg'_pos u hu).ne')
    have hb₀_mem : b₀ ∈ Set.Icc (a₀ + δ) b₀ := ⟨haδ_le, le_rfl⟩
    have haδ_mem : a₀ + δ ∈ Set.Icc (a₀ + δ) b₀ := ⟨le_rfl, haδ_le⟩
    have hgb₀_ge : Real.pi * (h : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) / (128 * X ^ 6) ≤ g' b₀ := by
      rw [hg'_rat b₀ hb₀_mem]
      have hA_pos : 0 < Real.sqrt (b₀ - (m : ℝ) ^ 2) := Real.sqrt_pos.mpr (hum_pos b₀ hb₀_mem)
      have hB_pos : 0 < Real.sqrt (b₀ - (n : ℝ) ^ 2) := Real.sqrt_pos.mpr (hun_pos b₀ hb₀_mem)
      have h4X2 : Real.sqrt b₀ = 4 * X ^ 2 := by
        rw [show b₀ = (4 * X ^ 2) ^ 2 by dsimp [b₀]; ring, Real.sqrt_sq (by positivity)]
      have hA_le : Real.sqrt (b₀ - (m : ℝ) ^ 2) ≤ 4 * X ^ 2 :=
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (m : ℝ)])).trans_eq h4X2
      have hB_le : Real.sqrt (b₀ - (n : ℝ) ^ 2) ≤ 4 * X ^ 2 :=
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (n : ℝ)])).trans_eq h4X2
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc Real.sqrt (b₀ - (m : ℝ) ^ 2) * Real.sqrt (b₀ - (n : ℝ) ^ 2) *
            (Real.sqrt (b₀ - (m : ℝ) ^ 2) + Real.sqrt (b₀ - (n : ℝ) ^ 2))
          ≤ (4 * X ^ 2) * (4 * X ^ 2) * (4 * X ^ 2 + 4 * X ^ 2) := by gcongr
        _ = 128 * X ^ 6 := by ring
    have hmax_le : max |g' (a₀ + δ)|⁻¹ |g' b₀|⁻¹ ≤
        (128 * X ^ 6) / (Real.pi * (h : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) := by
      have hinv_le : |g' (a₀ + δ)|⁻¹ ≤ |g' b₀|⁻¹ := by
        rw [abs_of_pos (hg'_pos _ haδ_mem), abs_of_pos (hg'_pos _ hb₀_mem)]
        exact inv_anti₀ (hg'_pos _ hb₀_mem) (hg'_anti haδ_mem hb₀_mem haδ_le)
      rw [max_eq_right hinv_le, abs_of_pos (hg'_pos _ hb₀_mem)]
      exact (inv_anti₀ (by positivity) hgb₀_ge).trans_eq (inv_div _ _)
    have htail : ‖∫ u in (a₀ + δ)..b₀, oscPhase h m n u‖ ≤
        (256 / Real.pi) * X ^ 6 / ((h : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) := by
      calc ‖∫ u in (a₀ + δ)..b₀, oscPhase h m n u‖
          ≤ 2 * max |g' (a₀ + δ)|⁻¹ |g' b₀|⁻¹ := hvdc
        _ ≤ 2 * ((128 * X ^ 6) / (Real.pi * (h : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left hmax_le zero_le_two
        _ = (256 / Real.pi) * X ^ 6 / ((h : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) := by
            field_simp [Real.pi_ne_zero, hh_pos.ne', hdiff_pos.ne']
            ring
    calc ‖∫ u in a₀..b₀, oscPhase h m n u‖
        ≤ ‖∫ u in a₀..(a₀ + δ), oscPhase h m n u‖ +
            ‖∫ u in (a₀ + δ)..b₀, oscPhase h m n u‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ε + (256 / Real.pi) * X ^ 6 / ((h : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) :=
          add_le_add hhead htail
      _ = (256 / Real.pi) * X ^ 6 / ((h : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) + ε := add_comm _ _

/-- Oscillatory integral bound (``) for all $m \neq n$. -/
private lemma norm_integral_oscPhase_le {X : ℝ} (hX : 2 ≤ X) {h m n : ℕ}
    (hh : 1 ≤ h) (hm : m ≤ ⌊4 * X ^ 2⌋₊) (hn : n ≤ ⌊4 * X ^ 2⌋₊) (hmn : m ≠ n) :
    ‖∫ u in (oscLower X m n)..(16 * X ^ 4), oscPhase h m n u‖ ≤
      (256 / Real.pi) * X ^ 6 / ((h : ℝ) * |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|) := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have habs : |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| = (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
      have : (m : ℝ) < n := Nat.cast_lt.mpr hlt
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [abs_sub_comm, abs_of_pos (by nlinarith)]
    have hlow : oscLower X m n = oscLower X n m := max_left_comm _ _ _
    have hab_le : oscLower X n m ≤ 16 * X ^ 4 := by
      have hm_le : (m : ℝ) ≤ 4 * X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hm
      have hn_le : (n : ℝ) ≤ 4 * X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hn
      exact max_le (by nlinarith)
        (max_le (by nlinarith) (by nlinarith [pow_nonneg (by linarith : 0 ≤ X) 4]))
    have hconj : ‖∫ u in (oscLower X m n)..(16 * X ^ 4), oscPhase h m n u‖ =
        ‖∫ u in (oscLower X n m)..(16 * X ^ 4), oscPhase h n m u‖ := by
      rw [hlow, intervalIntegral.integral_of_le hab_le, intervalIntegral.integral_of_le hab_le]
      have heq : (∫ u in Set.Ioc (oscLower X n m) (16 * X ^ 4), oscPhase h m n u) =
          starRingEnd ℂ (∫ u in Set.Ioc (oscLower X n m) (16 * X ^ 4), oscPhase h n m u) := by
        rw [← integral_conj]
        congr 1; ext u
        dsimp only [oscPhase]
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        congr 1; push_cast; ring
      rw [heq, Complex.norm_conj]
    rw [hconj, habs]
    exact norm_integral_oscPhase_le_of_lt hX hh hn hm hlt
  · have habs : |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| = (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
      have : (n : ℝ) < m := Nat.cast_lt.mpr hgt
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [abs_of_pos (by nlinarith)]
    rw [habs]
    exact norm_integral_oscPhase_le_of_lt hX hh hm hn hgt

/-- Fourth-power substitution and oscillatory bound (``–``). -/
private lemma dyadicAvg_norm_sawtoothExpSum_sq_le_sum {X : ℝ} (hX : 2 ≤ X) {h : ℕ} (hh : 1 ≤ h) :
    (1 / X) * ∫ x in X..(2 * X), ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 ≤
      ∑ m ∈ Finset.Icc 0 ⌊4 * X ^ 2⌋₊, ∑ n ∈ Finset.Icc 0 ⌊4 * X ^ 2⌋₊,
        (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) *
          (if m = n then (16 : ℝ)
           else (256 / Real.pi) * X ^ 2 / ((h : ℝ) * |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|)) := by
  let s : Finset ℕ := Finset.Icc 0 ⌊4 * X ^ 2⌋₊
  have hX_pos : 0 < X := by linarith
  have hX4_pos : 0 < X ^ 4 := by positivity
  have hint_wt : IntervalIntegrable (fun x : ℝ ↦ 4 * x ^ 3 * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2)
      volume X (2 * X) := by
    refine intervalIntegrable_of_aestronglyMeasurable_of_norm_le
      (C := 4 * (2 * X) ^ 3 * (36 * X ^ 2) ^ 2) (by linarith)
      ((continuous_const.mul (continuous_id.pow 3)).aestronglyMeasurable.mul
        (((aestronglyMeasurable_sawtoothExpSum_sq hX h).norm).pow 2)) fun x hx ↦ ?_
    have hx_nn : 0 ≤ x := by linarith [hx.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : x ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ hx_nn hx.2 3
    have hsq : ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 ≤ (36 * X ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_sawtoothExpSum_sq_le hX (Set.Ioc_subset_Icc_self hx) h) 2
    nlinarith [pow_nonneg hx_nn 3]
  have hweight_step : (1 / X) * ∫ x in X..(2 * X), ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 ≤
      (1 / X ^ 4) * ∫ x in X..(2 * X), 4 * x ^ 3 * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((intervalIntegrable_norm_sawtoothExpSum_sq_sq hX h).const_mul _)
      (hint_wt.const_mul _) fun x hx ↦ ?_
    have hle : 1 / X ≤ (1 / X ^ 4) * (4 * x ^ 3) := by
      have hx3 : X ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hX_pos.le hx.1 3
      rw [show (1 / X ^ 4) * (4 * x ^ 3) = (4 * x ^ 3) / X ^ 4 by ring,
        div_le_div_iff₀ hX_pos hX4_pos]
      nlinarith [pow_pos hX_pos 3]
    calc (1 / X) * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2
        ≤ ((1 / X ^ 4) * (4 * x ^ 3)) * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = (1 / X ^ 4) * (4 * x ^ 3 * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2) := by ring
  let term : ℕ → ℕ → ℝ → ℂ := fun m n x ↦
    if (m : ℝ) ≤ x ^ 2 ∧ (n : ℝ) ≤ x ^ 2 then ((4 * x ^ 3 : ℝ) : ℂ) * oscPhase h m n (x ^ 4) else 0
  have hterm_int : ∀ m n, IntervalIntegrable (term m n) volume X (2 * X) := fun m n ↦ by
    refine intervalIntegrable_of_aestronglyMeasurable_of_norm_le
      (C := 4 * (2 * X) ^ 3) (by linarith) ?_ fun x hx ↦ ?_
    · have hm : Measurable (term m n) :=
        Measurable.ite
          ((measurableSet_le measurable_const (measurable_id.pow_const 2)).inter
            (measurableSet_le measurable_const (measurable_id.pow_const 2)))
          ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.pow 3))).measurable.mul
            ((continuous_oscPhase h m n).comp (continuous_id.pow 4)).measurable)
          measurable_const
      exact hm.aestronglyMeasurable
    · dsimp only [term]
      split_ifs
      · have hx_nn : 0 ≤ x := by linarith [hx.1]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        dsimp only [oscPhase]
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        have : x ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ hx_nn hx.2 3
        linarith
      · rw [norm_zero]; positivity
  have hexpand_pt : ∀ x ∈ Set.Icc X (2 * X),
      ((4 * x ^ 3 * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s, (sumTwoSquares m : ℂ) * (sumTwoSquares n : ℂ) * term m n x := by
    intro x hx
    have hS_eq : sawtoothExpSum h (x ^ 2) =
        ∑ m ∈ s, if (m : ℝ) ≤ x ^ 2 then
          (sumTwoSquares m : ℂ) * Complex.exp (Complex.I *
            ((2 * Real.pi * (h : ℝ) * Real.sqrt (x ^ 4 - (m : ℝ) ^ 2) : ℝ) : ℂ))
        else 0 := by
      dsimp only [sawtoothExpSum, s]
      rw [sum_Icc_floor_eq_sum_ite (M := 4 * X ^ 2) (sq_nonneg x) (by nlinarith [hx.1, hx.2])]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> [ring_nf; rfl]
    have hnorm_sq : ((‖sawtoothExpSum h (x ^ 2)‖ ^ 2 : ℝ) : ℂ) =
        sawtoothExpSum h (x ^ 2) * starRingEnd ℂ (sawtoothExpSum h (x ^ 2)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    rw [Complex.ofReal_mul, hnorm_sq, hS_eq, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [term, oscPhase]
    by_cases hm : (m : ℝ) ≤ x ^ 2 <;> by_cases hn : (n : ℝ) ≤ x ^ 2
    · simp only [hm, hn, and_self, ↓reduceIte, map_mul, Complex.conj_natCast,
        ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
      have hexp :
          Complex.exp (Complex.I * ((2 * Real.pi * (h : ℝ) *
            Real.sqrt (x ^ 4 - (m : ℝ) ^ 2) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (h : ℝ) *
            Real.sqrt (x ^ 4 - (n : ℝ) ^ 2) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((2 * Real.pi * (h : ℝ) *
            (Real.sqrt (x ^ 4 - (m : ℝ) ^ 2) - Real.sqrt (x ^ 4 - (n : ℝ) ^ 2)) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
    · simp [hm, hn]
    · simp [hm, hn]
    · simp [hm, hn]
  have hterm_subst : ∀ m ∈ s, ∀ n ∈ s,
      (∫ x in X..(2 * X), term m n x) =
        ∫ u in (oscLower X m n)..(16 * X ^ 4), oscPhase h m n u := by
    intro m hm n hn
    set a₀ : ℝ := oscLower X m n
    set x₀ : ℝ := a₀ ^ (1 / 4 : ℝ)
    have hm_le : (m : ℝ) ≤ 4 * X ^ 2 :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm).2
    have hn_le : (n : ℝ) ≤ 4 * X ^ 2 :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hn).2
    have ha₀_ge : X ^ 4 ≤ a₀ := (le_max_right _ _).trans (le_max_right _ _)
    have ha₀_le : a₀ ≤ (2 * X) ^ 4 := by
      rw [show (2 * X) ^ 4 = 16 * X ^ 4 by ring]
      exact max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith [pow_nonneg hX_pos.le 4]))
    have ha₀_pos : 0 < a₀ := lt_of_lt_of_le hX4_pos ha₀_ge
    have hx₀_pow : x₀ ^ 4 = a₀ := by
      dsimp only [x₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha₀_pos.le]; norm_num
    have hx₀_ge : X ≤ x₀ := (pow_le_pow_iff_left₀ hX_pos.le
      (Real.rpow_nonneg ha₀_pos.le _) (by norm_num)).mp (hx₀_pow ▸ ha₀_ge)
    have hx₀_le : x₀ ≤ 2 * X := (pow_le_pow_iff_left₀
      (Real.rpow_nonneg ha₀_pos.le _) (by linarith) (by norm_num)).mp (hx₀_pow ▸ ha₀_le)
    have hcut : (∫ x in X..(2 * X), term m n x) =
        ∫ x in x₀..(2 * X), ((4 * x ^ 3 : ℝ) : ℂ) * oscPhase h m n (x ^ 4) := by
      rw [intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X),
        intervalIntegral.integral_of_le hx₀_le]
      have hae : ∀ᵐ x ∂volume, x ∈ Set.Ioc X (2 * X) →
          term m n x = (Set.Ioi x₀).indicator
            (fun y ↦ ((4 * y ^ 3 : ℝ) : ℂ) * oscPhase h m n (y ^ 4)) x := by
        have hne : ∀ᵐ x ∂volume, x ≠ x₀ := by
          rw [ae_iff]; simp
        filter_upwards [hne] with x hne hx
        have hx_pos : 0 < x := lt_trans hX_pos hx.1
        have h1 : (m : ℝ) ≤ x ^ 2 ↔ (m : ℝ) ^ 2 ≤ x ^ 4 := by
          rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
          exact (sq_le_sq₀ (Nat.cast_nonneg m) (sq_nonneg x)).symm
        have h2 : (n : ℝ) ≤ x ^ 2 ↔ (n : ℝ) ^ 2 ≤ x ^ 4 := by
          rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
          exact (sq_le_sq₀ (Nat.cast_nonneg n) (sq_nonneg x)).symm
        have h3 : a₀ ≤ x ^ 4 ↔ x₀ ≤ x := by
          rw [← hx₀_pow]
          exact pow_le_pow_iff_left₀ (Real.rpow_nonneg ha₀_pos.le _) hx_pos.le (by norm_num)
        have hiff : ((m : ℝ) ≤ x ^ 2 ∧ (n : ℝ) ≤ x ^ 2) ↔ x₀ < x := by
          rw [h1, h2]
          refine ⟨fun ⟨hm', hn'⟩ ↦ lt_of_le_of_ne
            (h3.mp (max_le hm' (max_le hn' (pow_le_pow_left₀ hX_pos.le hx.1.le 4)))) hne.symm,
            fun hlt ↦ ⟨(le_max_left _ _).trans (h3.mpr hlt.le),
              ((le_max_left _ _).trans (le_max_right _ _)).trans (h3.mpr hlt.le)⟩⟩
        dsimp only [term, Set.indicator, Set.mem_Ioi]; simp [hiff]
      rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioc hae,
        MeasureTheory.setIntegral_indicator measurableSet_Ioi]
      have hinter : Set.Ioc X (2 * X) ∩ Set.Ioi x₀ = Set.Ioc x₀ (2 * X) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩
      rw [hinter]
    rw [hcut]
    have hsub := integral_comp_mul_deriv_complex (f := fun x : ℝ ↦ x ^ 4)
      (f' := fun x : ℝ ↦ 4 * x ^ 3) (g := oscPhase h m n) (a := x₀) (b := 2 * X)
      (fun x _ ↦ by simpa [Nat.cast_ofNat] using hasDerivAt_pow 4 x)
      (continuous_const.mul (continuous_id.pow 3)).continuousOn (continuous_oscPhase h m n)
    rw [hsub, hx₀_pow, show (2 * X) ^ 4 = 16 * X ^ 4 by ring]
  have hint_nonneg : 0 ≤ ∫ x in X..(2 * X), 4 * x ^ 3 * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx ↦ by
      have : 0 ≤ x := by linarith [hx.1]
      positivity
  have hcomplex_eq :
      ((∫ x in X..(2 * X), 4 * x ^ 3 * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s, (sumTwoSquares m : ℂ) * (sumTwoSquares n : ℂ) *
          ∫ u in (oscLower X m n)..(16 * X ^ 4), oscPhase h m n u := by
    rw [← Complex.ofRealLI_apply, ← Complex.ofRealLI.intervalIntegral_comp_comm]
    simp_rw [Complex.ofRealLI_apply]
    rw [intervalIntegral.integral_congr fun x hx ↦
      hexpand_pt x (by rwa [Set.uIcc_of_le (by linarith : X ≤ 2 * X)] at hx)]
    have hinner_int : ∀ m ∈ s, IntervalIntegrable
        (fun x ↦ ∑ n ∈ s, (sumTwoSquares m : ℂ) * (sumTwoSquares n : ℂ) * term m n x)
        volume X (2 * X) := fun m _ ↦ by
      convert IntervalIntegrable.sum s fun n _ ↦
        (hterm_int m n).const_mul ((sumTwoSquares m : ℂ) * (sumTwoSquares n : ℂ)) using 1
      ext x; simp
    rw [intervalIntegral.integral_finsetSum hinner_int]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun n _ ↦ (hterm_int m n).const_mul _]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [intervalIntegral.integral_const_mul, hterm_subst m hm n hn]
  have hwt_bound :
      (∫ x in X..(2 * X), 4 * x ^ 3 * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2) ≤
        ∑ m ∈ s, ∑ n ∈ s, (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) *
          ‖∫ u in (oscLower X m n)..(16 * X ^ 4), oscPhase h m n u‖ := by
    have hnorm_eq : ∫ x in X..(2 * X), 4 * x ^ 3 * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 =
        ‖((∫ x in X..(2 * X), 4 * x ^ 3 * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hint_nonneg]
    rw [hnorm_eq, hcomplex_eq]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  refine hweight_step.trans ?_
  calc (1 / X ^ 4) * ∫ x in X..(2 * X), 4 * x ^ 3 * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2
      ≤ ∑ m ∈ s, ∑ n ∈ s, (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) *
          ((1 / X ^ 4) * ‖∫ u in (oscLower X m n)..(16 * X ^ 4), oscPhase h m n u‖) := by
        refine (mul_le_mul_of_nonneg_left hwt_bound (by positivity)).trans_eq ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ m ∈ s, ∑ n ∈ s, (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) *
          (if m = n then (16 : ℝ)
           else (256 / Real.pi) * X ^ 2 / ((h : ℝ) * |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|)) := by
        refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦
          mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hm' : m ≤ ⌊4 * X ^ 2⌋₊ := (Finset.mem_Icc.mp hm).2
        have hn' : n ≤ ⌊4 * X ^ 2⌋₊ := (Finset.mem_Icc.mp hn).2
        by_cases hmn : m = n
        · simp only [hmn, ↓reduceIte]
          have hn_le : (n : ℝ) ≤ 4 * X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hn'
          have ha₀_le : oscLower X n n ≤ 16 * X ^ 4 :=
            max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith [pow_nonneg hX_pos.le 4]))
          have ha₀_nn : 0 ≤ oscLower X n n := le_trans (by positivity) (le_max_left _ _)
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
            (a := oscLower X n n) (b := 16 * X ^ 4) (f := oscPhase h n n)
            fun u _ ↦ by
              dsimp only [oscPhase]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
          rw [one_mul, abs_of_nonneg (sub_nonneg.mpr ha₀_le)] at hbd
          calc (1 / X ^ 4) * ‖∫ u in (oscLower X n n)..(16 * X ^ 4), oscPhase h n n u‖
              ≤ (1 / X ^ 4) * (16 * X ^ 4) :=
                mul_le_mul_of_nonneg_left (hbd.trans (by linarith)) (by positivity)
            _ = 16 := by field_simp [hX4_pos.ne']
        · simp only [hmn, ↓reduceIte]
          calc (1 / X ^ 4) * ‖∫ u in (oscLower X m n)..(16 * X ^ 4), oscPhase h m n u‖
              ≤ (1 / X ^ 4) * ((256 / Real.pi) * X ^ 6 /
                  ((h : ℝ) * |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|)) :=
                mul_le_mul_of_nonneg_left
                  (norm_integral_oscPhase_le hX hh hm' hn' hmn) (by positivity)
            _ = (256 / Real.pi) * X ^ 2 / ((h : ℝ) * |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|) := by
                field_simp [hX_pos.ne']

/-- Pointwise Vaaler + Cauchy–Schwarz bound (``–``). -/
private lemma pointwise_vaaler_sawtoothCircleSum_sq_le {C_V X x : ℝ} (hC_V : 0 < C_V)
    (hX : 2 ≤ X) (hx : x ∈ Set.Icc X (2 * X)) {ν νStar : ℕ → ℝ}
    (hcoeff : ∀ h ∈ Finset.Icc 1 ⌊X⌋₊, |ν h| ≤ C_V / (h : ℝ) ∧ |νStar h| ≤ C_V / (h : ℝ))
    (happrox : ∀ ω : ℝ,
      |Asymptotics.periodicBernoulli 1 ω -
        ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, ν h * Real.sin (2 * Real.pi * (h : ℝ) * ω)| ≤
      (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, νStar h * Real.cos (2 * Real.pi * (h : ℝ) * ω)) +
        1 / (2 * (⌊X⌋ : ℝ) + 2))
    (hharmX : ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / (h : ℝ) ≤ 3 * Real.log X) :
    (sawtoothCircleSum (x ^ 2)) ^ 2 ≤
      24 * C_V ^ 2 * Real.log X *
        (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2) +
        648 * X ^ 2 := by
  have hX_pos : 0 < X := by linarith
  have hx1 : 1 ≤ x ^ 2 := by nlinarith [hx.1]
  have hx2 : x ^ 2 ≤ 4 * X ^ 2 := by nlinarith [hx.1, hx.2]
  let ω : ℕ → ℝ := fun m ↦ Real.sqrt ((x ^ 2) ^ 2 - (m : ℝ) ^ 2)
  have hT_split : sawtoothCircleSum (x ^ 2) =
      (∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ) *
        (sawtoothPsi (ω m) -
          ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, ν h * Real.sin (2 * Real.pi * (h : ℝ) * ω m))) +
      (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, ν h * (sawtoothExpSum h (x ^ 2)).im) := by
    rw [sawtoothCircleSum_def]
    have hswap : ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, ν h * (sawtoothExpSum h (x ^ 2)).im =
        ∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ) *
          ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, ν h * Real.sin (2 * Real.pi * (h : ℝ) * ω m) := by
      simp_rw [sawtoothExpSum_im, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcos_swap : ∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ) *
        (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, νStar h * Real.cos (2 * Real.pi * (h : ℝ) * ω m)) =
      ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, νStar h * (sawtoothExpSum h (x ^ 2)).re := by
    simp_rw [sawtoothExpSum_re, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcos_bd : ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, νStar h * (sawtoothExpSum h (x ^ 2)).re ≤
      C_V * ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖ := by
    rw [Finset.mul_sum]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun h hh ↦ ?_))
    rw [abs_mul]
    calc |νStar h| * |(sawtoothExpSum h (x ^ 2)).re|
        ≤ (C_V / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖ :=
          mul_le_mul (hcoeff h hh).2 (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)
      _ = C_V * ((1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖) := by ring
  have hsin_bd : |∑ h ∈ Finset.Icc 1 ⌊X⌋₊, ν h * (sawtoothExpSum h (x ^ 2)).im| ≤
      C_V * ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖ := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh ↦ ?_)
    rw [abs_mul]
    calc |ν h| * |(sawtoothExpSum h (x ^ 2)).im|
        ≤ (C_V / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖ :=
          mul_le_mul (hcoeff h hh).1 (Complex.abs_im_le_norm _) (abs_nonneg _) (by positivity)
      _ = C_V * ((1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖) := by ring
  have hconst_bd : (∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ)) *
        (1 / (2 * (⌊X⌋ : ℝ) + 2)) ≤ 18 * X := by
    have hfl_gt : 2 * X ≤ 2 * (⌊X⌋ : ℝ) + 2 := by linarith [Int.lt_floor_add_one X]
    calc (∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ)) * (1 / (2 * (⌊X⌋ : ℝ) + 2))
        ≤ (9 * (4 * X ^ 2)) * (1 / (2 * X)) :=
          mul_le_mul ((sum_sumTwoSquares_le hx1).trans (by linarith))
            (one_div_le_one_div_of_le (by positivity) hfl_gt) (by positivity) (by positivity)
      _ = 18 * X := by field_simp [hX_pos.ne']; ring
  have hrem : |∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ) *
        (sawtoothPsi (ω m) -
          ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, ν h * Real.sin (2 * Real.pi * (h : ℝ) * ω m))| ≤
      C_V * (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖) + 18 * X := by
    calc _ ≤ ∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ) *
            ((∑ h ∈ Finset.Icc 1 ⌊X⌋₊, νStar h * Real.cos (2 * Real.pi * (h : ℝ) * ω m)) +
              1 / (2 * (⌊X⌋ : ℝ) + 2)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), sawtoothPsi_eq_periodicBernoulli]
          exact mul_le_mul_of_nonneg_left (happrox (ω m)) (Nat.cast_nonneg _)
      _ = (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, νStar h * (sawtoothExpSum h (x ^ 2)).re) +
            (∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ)) *
              (1 / (2 * (⌊X⌋ : ℝ) + 2)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hcos_swap]
      _ ≤ _ := add_le_add hcos_bd hconst_bd
  have hT_abs : |sawtoothCircleSum (x ^ 2)| ≤
      2 * C_V * (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖) + 18 * X := by
    rw [hT_split]; linarith [abs_add_le
      (∑ m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊, (sumTwoSquares m : ℝ) *
        (sawtoothPsi (ω m) -
          ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, ν h * Real.sin (2 * Real.pi * (h : ℝ) * ω m)))
      (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, ν h * (sawtoothExpSum h (x ^ 2)).im)]
  have hcs : (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖) ^ 2 ≤
      (3 * Real.log X) *
        ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 := by
    have hfactor : ∀ h ∈ Finset.Icc 1 ⌊X⌋₊,
        (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖ =
          (1 / Real.sqrt (h : ℝ)) * (‖sawtoothExpSum h (x ^ 2)‖ / Real.sqrt (h : ℝ)) := by
      intro h hh
      have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (Finset.mem_Icc.mp hh).1
      field_simp [(Real.sqrt_pos.mpr hh_pos).ne', hh_pos.ne']
      rw [Real.sq_sqrt hh_pos.le]; ring
    rw [Finset.sum_congr rfl hfactor]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 ⌊X⌋₊)
      (fun h : ℕ ↦ 1 / Real.sqrt (h : ℝ))
      (fun h : ℕ ↦ ‖sawtoothExpSum h (x ^ 2)‖ / Real.sqrt (h : ℝ))
    have hsq1 : ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / Real.sqrt (h : ℝ)) ^ 2 =
        ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / (h : ℝ) :=
      Finset.sum_congr rfl fun h _ ↦ by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg h)]
    have hsq2 : ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (‖sawtoothExpSum h (x ^ 2)‖ / Real.sqrt (h : ℝ)) ^ 2 =
        ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 :=
      Finset.sum_congr rfl fun h _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg h)]; ring
    rw [hsq1, hsq2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hharmX (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have h2 : (sawtoothCircleSum (x ^ 2)) ^ 2 ≤
      (2 * C_V * (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖) +
        18 * X) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT_abs 2
  have hsq_step : (sawtoothCircleSum (x ^ 2)) ^ 2 ≤
      8 * C_V ^ 2 * (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖) ^ 2 +
        648 * X ^ 2 := by
    nlinarith [sq_nonneg
      (2 * C_V * (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖) - 18 * X)]
  have hcs_mul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 8 * C_V ^ 2)
  linarith

/-- **Lemma 4** (``–``): mean-square bound on the sawtooth circle sum
$T(x^2)$ over dyadic intervals $[X, 2X]$,
$$\frac{1}{X} \int_X^{2X} T(x^2)^2\,dx \ll X^2 (\log X)^4 \qquad (X \ge 2).$$ -/
theorem exists_dyadicAvg_sawtoothCircleSum_sq_le :
    ∃ C > 0, ∀ X : ℝ, 2 ≤ X →
      (1 / X) * ∫ x in X..(2 * X), (sawtoothCircleSum (x ^ 2)) ^ 2 ≤
        C * X ^ 2 * (Real.log X) ^ 4 := by
  obtain ⟨C_V, hC_V, hvaaler⟩ := exists_vaaler_trig_approx
  obtain ⟨C₂, hC₂, hsq⟩ := exists_sum_sumTwoSquares_sq_le
  obtain ⟨C₃, hC₃, hoff⟩ := exists_sum_offDiag_sumTwoSquares_div_abs_sq_sub_sq_le
  let K_diag : ℝ := 16 + 384 * C₂
  let K_off : ℝ := 216 * (256 / Real.pi) * C₃
  let C : ℝ := 24 * C_V ^ 2 * (6 * K_diag + 2 * K_off) + 10368
  refine ⟨C, by positivity, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (by linarith) hlogX_ge
  have h1_le_2log : 1 ≤ 2 * Real.log X := by linarith
  obtain ⟨ν, νStar, hcoeff, happrox⟩ := hvaaler X (by linarith)
  have hharmX : ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / (h : ℝ) ≤ 3 * Real.log X := by
    have hfl1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
    calc ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / (h : ℝ)
        ≤ 1 + Real.log (⌊X⌋₊ : ℝ) := harmonic_sum_le_log hfl1
      _ ≤ 1 + Real.log X := by gcongr; exact Nat.floor_le hX_pos.le
      _ ≤ 3 * Real.log X := by linarith
  let N : ℕ := ⌊4 * X ^ 2⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; nlinarith)
  have hN_le : (N : ℝ) ≤ 4 * X ^ 2 := Nat.floor_le (by positivity)
  have hlogN_le : 1 + Real.log (N : ℝ) ≤ 6 * Real.log X := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hN1) hN_le
    have h2 : Real.log (4 * X ^ 2) = 2 * Real.log 2 + 2 * Real.log X := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    linarith
  have hSh_ms : ∀ h ∈ Finset.Icc 1 ⌊X⌋₊,
      (1 / X) * ∫ x in X..(2 * X), ‖sawtoothExpSum h (x ^ 2)‖ ^ 2 ≤
        K_diag * X ^ 2 * Real.log X + K_off * X ^ 2 * (1 / (h : ℝ)) * (Real.log X) ^ 3 := by
    intro h hh
    have hbd := dyadicAvg_norm_sawtoothExpSum_sq_le_sum hX (Finset.mem_Icc.mp hh).1
    have hsplit_sum :
        (∑ m ∈ Finset.Icc 0 N, ∑ n ∈ Finset.Icc 0 N,
          (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) *
            (if m = n then (16 : ℝ)
             else (256 / Real.pi) * X ^ 2 / ((h : ℝ) * |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|))) =
        16 * (∑ m ∈ Finset.Icc 0 N, (sumTwoSquares m : ℝ) ^ 2) +
          (256 / Real.pi) * X ^ 2 * (1 / (h : ℝ)) *
            ∑ m ∈ Finset.Icc 0 N, ∑ n ∈ (Finset.Icc 0 N).erase m,
              (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| := by
      have hinner : ∀ m ∈ Finset.Icc 0 N,
          (∑ n ∈ Finset.Icc 0 N, (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) *
            (if m = n then (16 : ℝ)
             else (256 / Real.pi) * X ^ 2 / ((h : ℝ) * |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|))) =
          16 * (sumTwoSquares m : ℝ) ^ 2 +
            (256 / Real.pi) * X ^ 2 * (1 / (h : ℝ)) *
              ∑ n ∈ (Finset.Icc 0 N).erase m,
                (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| := by
        intro m hm
        rw [← Finset.add_sum_erase _ _ hm]; simp only [↓reduceIte]
        congr 1
        · ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [(Finset.ne_of_mem_erase hn).symm, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hdiag : 16 * (∑ m ∈ Finset.Icc 0 N, (sumTwoSquares m : ℝ) ^ 2) ≤
        K_diag * X ^ 2 * Real.log X := by
      have hIoc0 : Finset.Ioc 0 N = Finset.Icc 1 N := by ext m; simp; omega
      rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), hIoc0, sumTwoSquares_zero]
      simp only [Nat.cast_one, one_pow]
      have hsqN : ∑ m ∈ Finset.Icc 1 N, (sumTwoSquares m : ℝ) ^ 2 ≤
          24 * C₂ * X ^ 2 * Real.log X := by
        calc _ ≤ C₂ * (N : ℝ) * (1 + Real.log (N : ℝ)) := hsq N hN1
          _ ≤ C₂ * (4 * X ^ 2) * (6 * Real.log X) := by gcongr
          _ = 24 * C₂ * X ^ 2 * Real.log X := by ring
      dsimp only [K_diag]; nlinarith
    have hoff_bd : (256 / Real.pi) * X ^ 2 * (1 / (h : ℝ)) *
          (∑ m ∈ Finset.Icc 0 N, ∑ n ∈ (Finset.Icc 0 N).erase m,
            (sumTwoSquares m : ℝ) * (sumTwoSquares n : ℝ) / |(m : ℝ) ^ 2 - (n : ℝ) ^ 2|) ≤
        K_off * X ^ 2 * (1 / (h : ℝ)) * (Real.log X) ^ 3 := by
      have hlogN_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN1); linarith
      have hcub : (1 + Real.log (N : ℝ)) ^ 3 ≤ 216 * (Real.log X) ^ 3 :=
        (pow_le_pow_left₀ hlogN_nn hlogN_le 3).trans_eq (by ring)
      calc _ ≤ (256 / Real.pi) * X ^ 2 * (1 / (h : ℝ)) * (C₃ * (1 + Real.log (N : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left (hoff N hN1) (by positivity)
        _ ≤ (256 / Real.pi) * X ^ 2 * (1 / (h : ℝ)) * (C₃ * (216 * (Real.log X) ^ 3)) := by gcongr
        _ = K_off * X ^ 2 * (1 / (h : ℝ)) * (Real.log X) ^ 3 := by dsimp only [K_off]; ring
    exact hbd.trans (hsplit_sum ▸ add_le_add hdiag hoff_bd)
  have hint_sum : IntervalIntegrable
      (fun x : ℝ ↦ ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2)
      volume X (2 * X) := by
    convert IntervalIntegrable.sum (Finset.Icc 1 ⌊X⌋₊) fun h _ ↦
      (intervalIntegrable_norm_sawtoothExpSum_sq_sq hX h).const_mul (1 / (h : ℝ)) using 1
    ext x; simp
  have hint_mono := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X)
    (intervalIntegrable_sawtoothCircleSum_sq_sq hX)
    ((hint_sum.const_mul _).add intervalIntegrable_const)
    fun x hx ↦ pointwise_vaaler_sawtoothCircleSum_sq_le hC_V hX hx hcoeff happrox hharmX
  have hint_rhs_eq :
      (1 / X) * ∫ x in X..(2 * X),
        (24 * C_V ^ 2 * Real.log X *
          (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) * ‖sawtoothExpSum h (x ^ 2)‖ ^ 2) +
          648 * X ^ 2) =
      24 * C_V ^ 2 * Real.log X *
        (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) *
          ((1 / X) * ∫ x in X..(2 * X), ‖sawtoothExpSum h (x ^ 2)‖ ^ 2)) + 648 * X ^ 2 := by
    rw [intervalIntegral.integral_add (hint_sum.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun h _ ↦
        (intervalIntegrable_norm_sawtoothExpSum_sq_sq hX h).const_mul _,
      intervalIntegral.integral_const]
    simp_rw [intervalIntegral.integral_const_mul, smul_eq_mul]
    rw [mul_add]
    congr 1
    · rw [show (1 / X) * (24 * C_V ^ 2 * Real.log X * ∑ h ∈ Finset.Icc 1 ⌊X⌋₊,
          (1 / (h : ℝ)) * ∫ x in X..(2 * X), ‖sawtoothExpSum h (x ^ 2)‖ ^ 2) =
          24 * C_V ^ 2 * Real.log X * ((1 / X) * ∑ h ∈ Finset.Icc 1 ⌊X⌋₊,
            (1 / (h : ℝ)) * ∫ x in X..(2 * X), ‖sawtoothExpSum h (x ^ 2)‖ ^ 2) by ring,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · field_simp [hX_pos.ne']; ring
  have hsum_h :
      ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) *
        ((1 / X) * ∫ x in X..(2 * X), ‖sawtoothExpSum h (x ^ 2)‖ ^ 2) ≤
      (6 * K_diag + 2 * K_off) * X ^ 2 * (Real.log X) ^ 3 := by
    calc _ ≤ ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) *
            (K_diag * X ^ 2 * Real.log X + K_off * X ^ 2 * (1 / (h : ℝ)) * (Real.log X) ^ 3) :=
          Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hSh_ms h hh) (by positivity)
      _ = (K_diag * X ^ 2 * Real.log X) * (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / (h : ℝ)) +
            (K_off * X ^ 2 * (Real.log X) ^ 3) *
              (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / (h : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (K_diag * X ^ 2 * Real.log X) * (3 * Real.log X) +
            (K_off * X ^ 2 * (Real.log X) ^ 3) * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hharmX (by positivity))
            (mul_le_mul_of_nonneg_left (sum_inv_sq_le_two ⌊X⌋₊) (by positivity))
      _ ≤ (6 * K_diag + 2 * K_off) * X ^ 2 * (Real.log X) ^ 3 := by
          have hlog2_le : (Real.log X) ^ 2 ≤ 2 * (Real.log X) ^ 3 := by
            have := mul_le_mul_of_nonneg_right h1_le_2log (sq_nonneg (Real.log X)); linarith
          have := mul_le_mul_of_nonneg_left hlog2_le (by positivity : 0 ≤ 3 * K_diag * X ^ 2)
          linarith
  have h648 : 648 * X ^ 2 ≤ 10368 * X ^ 2 * (Real.log X) ^ 4 := by
    have : (1 : ℝ) ^ 4 ≤ (2 * Real.log X) ^ 4 := pow_le_pow_left₀ zero_le_one h1_le_2log 4
    nlinarith [sq_nonneg X]
  calc (1 / X) * ∫ x in X..(2 * X), (sawtoothCircleSum (x ^ 2)) ^ 2
      ≤ 24 * C_V ^ 2 * Real.log X *
          (∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (h : ℝ)) *
            ((1 / X) * ∫ x in X..(2 * X), ‖sawtoothExpSum h (x ^ 2)‖ ^ 2)) + 648 * X ^ 2 :=
        (mul_le_mul_of_nonneg_left hint_mono (by positivity)).trans_eq hint_rhs_eq
    _ ≤ 24 * C_V ^ 2 * Real.log X * ((6 * K_diag + 2 * K_off) * X ^ 2 * (Real.log X) ^ 3) +
          10368 * X ^ 2 * (Real.log X) ^ 4 :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_h (by positivity)) h648
    _ = C * X ^ 2 * (Real.log X) ^ 4 := by dsimp only [C]; ring

/-- Cauchy–Schwarz $L^1$ consequence (``) of Lemma 4:
$$\frac{1}{X} \int_X^{2X} x^{-2} |T(x^2)|\,dx \ll X^{-1} (\log X)^2 \qquad (X \ge 2).$$ -/
theorem exists_dyadicAvg_inv_sq_abs_sawtoothCircleSum_le :
    ∃ C > 0, ∀ X : ℝ, 2 ≤ X →
      (1 / X) * ∫ x in X..(2 * X), x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)| ≤
        C * X ^ (-1 : ℝ) * (Real.log X) ^ 2 := by
  obtain ⟨C₀, hC₀, hms⟩ := exists_dyadicAvg_sawtoothCircleSum_sq_le
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hX)
  let t : ℝ := Real.sqrt C₀ * X * (Real.log X) ^ 2
  have ht_pos : 0 < t := by positivity
  have hrpow_cont : ContinuousOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioc X (2 * X)) :=
    fun y hy ↦ (continuousAt_id.rpow_const (Or.inl (lt_trans hX_pos hy.1).ne')).continuousWithinAt
  have hint_lhs : IntervalIntegrable (fun x : ℝ ↦ x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|)
      volume X (2 * X) := by
    refine intervalIntegrable_of_aestronglyMeasurable_of_norm_le
      (C := X ^ (-2 : ℝ) * (18 * X ^ 2)) (by linarith)
      ((hrpow_cont.aestronglyMeasurable measurableSet_Ioc).mul
        (aestronglyMeasurable_sawtoothCircleSum_sq hX).norm) fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_trans hX_pos hx.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _), abs_abs]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hX_pos hx.1.le (by norm_num))
      (abs_sawtoothCircleSum_sq_le hX (Set.Ioc_subset_Icc_self hx)) (abs_nonneg _) (by positivity)
  have hint_abs : IntervalIntegrable (fun x : ℝ ↦ |sawtoothCircleSum (x ^ 2)|) volume X (2 * X) :=
    intervalIntegrable_of_aestronglyMeasurable_of_norm_le (C := 18 * X ^ 2) (by linarith)
      (aestronglyMeasurable_sawtoothCircleSum_sq hX).norm fun x hx ↦ by
        simpa [Real.norm_eq_abs] using abs_sawtoothCircleSum_sq_le hX (Set.Ioc_subset_Icc_self hx)
  have hpull : ∫ x in X..(2 * X), x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)| ≤
      X ^ (-2 : ℝ) * ∫ x in X..(2 * X), |sawtoothCircleSum (x ^ 2)| := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) hint_lhs (hint_abs.const_mul _)
      fun x hx ↦ mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hX_pos hx.1 (by norm_num)) (abs_nonneg _)
  have hamgm : ∀ x ∈ Set.Icc X (2 * X),
      |sawtoothCircleSum (x ^ 2)| ≤ t / 2 + (2 * t)⁻¹ * (sawtoothCircleSum (x ^ 2)) ^ 2 := by
    intro x _
    have h1 : 2 * t * |sawtoothCircleSum (x ^ 2)| ≤ t ^ 2 + (sawtoothCircleSum (x ^ 2)) ^ 2 := by
      nlinarith [sq_nonneg (t - |sawtoothCircleSum (x ^ 2)|), sq_abs (sawtoothCircleSum (x ^ 2))]
    refine ((le_div_iff₀' (by positivity : 0 < 2 * t)).mpr h1).trans_eq ?_
    field_simp [ht_pos.ne']
  have hl1 : (1 / X) * ∫ x in X..(2 * X), |sawtoothCircleSum (x ^ 2)| ≤ t := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X) hint_abs
      (intervalIntegrable_const.add ((intervalIntegrable_sawtoothCircleSum_sq_sq hX).const_mul _))
      hamgm
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegrable_sawtoothCircleSum_sq_sq hX).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hmono
    have hstep : (1 / X) * ∫ x in X..(2 * X), |sawtoothCircleSum (x ^ 2)| ≤
        t / 2 + (2 * t)⁻¹ * ((1 / X) * ∫ x in X..(2 * X), (sawtoothCircleSum (x ^ 2)) ^ 2) := by
      refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq ?_
      field_simp [hX_pos.ne']; ring
    calc (1 / X) * ∫ x in X..(2 * X), |sawtoothCircleSum (x ^ 2)|
        ≤ t / 2 + (2 * t)⁻¹ * (C₀ * X ^ 2 * (Real.log X) ^ 4) := by
          have := mul_le_mul_of_nonneg_left (hms X hX) (by positivity : 0 ≤ (2 * t)⁻¹)
          linarith
      _ = t := by
          have hsq : (Real.sqrt C₀) ^ 2 = C₀ := Real.sq_sqrt hC₀.le
          dsimp only [t]
          field_simp [ht_pos.ne', (Real.sqrt_pos.mpr hC₀).ne', hX_pos.ne', hlogX_pos.ne']
          nlinarith [hsq]
  have hXpow : X ^ (-2 : ℝ) * X = X ^ (-1 : ℝ) := by
    rw [show X ^ (-2 : ℝ) * X = X ^ (-2 : ℝ) * X ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hX_pos]
    norm_num
  calc (1 / X) * ∫ x in X..(2 * X), x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|
      ≤ (1 / X) * (X ^ (-2 : ℝ) * ∫ x in X..(2 * X), |sawtoothCircleSum (x ^ 2)|) :=
        mul_le_mul_of_nonneg_left hpull (by positivity)
    _ = X ^ (-2 : ℝ) * ((1 / X) * ∫ x in X..(2 * X), |sawtoothCircleSum (x ^ 2)|) := by ring
    _ ≤ X ^ (-2 : ℝ) * t := mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = Real.sqrt C₀ * (X ^ (-2 : ℝ) * X) * (Real.log X) ^ 2 := by dsimp only [t]; ring
    _ = Real.sqrt C₀ * X ^ (-1 : ℝ) * (Real.log X) ^ 2 := by rw [hXpow]

end Papers.arxiv_2110_10796
