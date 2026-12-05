module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result", arXiv:2106.02002, https://arxiv.org/abs/2106.02002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Basic Functions Related to $e \sqrt[n]{n!}$ Estimates

This module formalizes the basic analytic functions, derivatives, convexity estimates, and rational
approximations used to analyze $e \sqrt[n]{n!}$ and $n \sqrt[n]{n}$, under standard Lean axioms.

Starting from Robbins's double-sided improvement of Stirling's formula, we reformulate the bounds
on $e \sqrt[n]{n!}$ in terms of the four auxiliary functions
$L(x) = \pi^{1/(2x)} e^{1/((12x+1)x)}$, $R(x) = \pi^{1/(2x)} e^{1/(12x^2)}$, $P(x) = x^{1/x}$, and
$T(x) = x P(x)$, establish monotonicity, limits, and first and second derivatives for these
functions and their logarithmic rates $\ell(x)$, $r(x)$, and $p(x)$, and prove rational lower and
upper bounds for $a^{1/c}$ and $x^{1/x}$ together with sharp threshold witnesses.

## Main declarations

* `Papers.arxiv_2106_02002.robbinsLowerFactor`, `Papers.arxiv_2106_02002.robbinsUpperFactor`,
  `Papers.arxiv_2106_02002.selfRoot`, `Papers.arxiv_2106_02002.scaledSelfRoot`:
  the functions $L(x)$, $R(x)$, $P(x)$, and $T(x)$.
* `Papers.arxiv_2106_02002.robbinsLowerRate`, `Papers.arxiv_2106_02002.robbinsUpperRate`,
  `Papers.arxiv_2106_02002.selfRootRate`:
  the derivative rate functions $\ell(x)$, $r(x)$, and $p(x)$.
* `Papers.arxiv_2106_02002.robbins_lower_lt_factorial`,
  `Papers.arxiv_2106_02002.factorial_lt_robbins_upper`,
  `Papers.arxiv_2106_02002.half_robbinsLowerFactor_mul_lt_exp_mul_factorial_rpow`,
  `Papers.arxiv_2106_02002.exp_mul_factorial_rpow_lt_half_robbinsUpperFactor_mul`:
  Robbins's factorial bounds and their $e \sqrt[n]{n!}$ reformulation.
* `Papers.arxiv_2106_02002.robbinsUpperFactor_lt_robbinsLowerFactor`,
  `Papers.arxiv_2106_02002.robbinsUpperRate_lt_robbinsLowerRate`,
  `Papers.arxiv_2106_02002.robbinsLowerRate_one_lt_robbinsUpperRate_one_add_hundredth`,
  `Papers.arxiv_2106_02002.exists_gt_robbinsLowerRate_lt_robbinsUpperRate`:
  shifted cross-comparisons between $R, L$ and $r, \ell$, plus counterexamples for $y > x$.
* `Papers.arxiv_2106_02002.deriv_scaledSelfRoot_eq_selfRoot_mul`,
  `Papers.arxiv_2106_02002.deriv_deriv_scaledSelfRoot`,
  `Papers.arxiv_2106_02002.strictAntiOn_deriv_scaledSelfRoot_Ici`,
  `Papers.arxiv_2106_02002.one_lt_deriv_scaledSelfRoot`:
  derivatives, concavity, and asymptotic slope bounds for $T(x) = x^{1 + 1/x}$.
* `Papers.arxiv_2106_02002.rpow_inv_bounds_of_log_lt`,
  `Papers.arxiv_2106_02002.rpow_inv_one_add_bounds_of_log_lt`,
  `Papers.arxiv_2106_02002.rpow_neg_inv_bounds_of_log_lt`,
  `Papers.arxiv_2106_02002.selfRoot_bounds`:
  rational bounds on $a^{1/c}$, $a^{-1/c}$, and $x^{1/x}$.
* `Papers.arxiv_2106_02002.one_add_log_div_sub_one_lt_selfRoot`,
  `Papers.arxiv_2106_02002.selfRoot_lt_add_one_div_add_one_sub_log`:
  improved rational bounds on $x^{1/x}$ for $x \ge 8.0845$ and $x \ge 6.7537$, accompanied by
  sharpness witnesses at $8.0844$ and $6.7536$ and stationary-point enclosures.

## Source correspondence

* Section 1 (``):
  - ``: `robbins_lower_lt_factorial`, `factorial_lt_robbins_upper`.
  - ``: `half_robbinsLowerFactor_mul_lt_exp_mul_factorial_rpow`,
    `exp_mul_factorial_rpow_lt_half_robbinsUpperFactor_mul`.
  - ``: `robbinsUpperFactor_lt_robbinsLowerFactor`.
  - ``: `hasDerivAt_robbinsLowerFactor`, `deriv_robbinsLowerFactor`,
    `hasDerivAt_robbinsUpperFactor`, `deriv_robbinsUpperFactor`.
  - ``: `robbinsUpperRate_lt_robbinsLowerRate` (repaired shifted form),
    `robbinsLowerRate_one_lt_robbinsUpperRate_one_add_hundredth`,
    `exists_gt_robbinsLowerRate_lt_robbinsUpperRate`.
  - ``: `hasDerivAt_scaledSelfRoot`, `deriv_scaledSelfRoot_eq_selfRoot_mul`,
    `deriv_scaledSelfRoot_eq_scaledSelfRoot_mul`.
  - ``: `deriv_deriv_scaledSelfRoot`.
  - ``: `rpow_inv_bounds_of_log_lt`,
    `rpow_inv_one_add_bounds_of_log_lt`, `rpow_neg_inv_bounds_of_log_lt`, `selfRoot_bounds`.
  - `` (``, ``):
    `one_add_log_div_sub_one_lt_selfRoot`, `selfRoot_lt_add_one_div_add_one_sub_log`,
    `selfRoot_80844_lt_one_add_log_div_sub_one`,
    `add_one_div_add_one_sub_log_lt_selfRoot_67536`,
    `stationaryAux_log_125690_lt_neg_one`, `neg_one_lt_stationaryAux_log_125691`,
    `stationaryAux_log_149063_lt_one`, `one_lt_stationaryAux_log_149064`.

## Formalization Notes

* Display `` (`main.tex`, line 127) states
  $r(y) < \ell(x)$ for all $y > x$ ($x > 0$). Because $\ell(x) < r(x)$ and $r$ is continuous on
  $(0, \infty)$, the reverse strict inequality $\ell(x) < r(y)$ holds for $y > x$ sufficiently
  close to $x$ (`exists_gt_robbinsLowerRate_lt_robbinsUpperRate`), and concretely at $x = 1$,
  $y = 101 / 100$ (`robbinsLowerRate_one_lt_robbinsUpperRate_one_add_hundredth`). Under the shift
  condition $y \ge x + 1 / 24$ matching ``, the inequality $r(y) < \ell(x)$ holds for
  all $x > 0$ (`robbinsUpperRate_lt_robbinsLowerRate`). Display `` is not
  used elsewhere in the paper.
-/

public section

open Filter Set Topology
open scoped Nat

namespace Papers.arxiv_2106_02002

/-! ### Core definitions -/

/-- The lower Robbins factor $L(x) = \pi^{1 / (2x)} \exp(1 / ((12x + 1)x))$. -/
noncomputable def robbinsLowerFactor (x : ℝ) : ℝ :=
  Real.pi ^ (1 / (2 * x)) * Real.exp (1 / ((12 * x + 1) * x))

/-- Definitional unfolding of `robbinsLowerFactor`. -/
theorem robbinsLowerFactor_def (x : ℝ) :
    robbinsLowerFactor x = Real.pi ^ (1 / (2 * x)) * Real.exp (1 / ((12 * x + 1) * x)) := by
  rfl

/-- The upper Robbins factor $R(x) = \pi^{1 / (2x)} \exp(1 / (12x^2))$. -/
noncomputable def robbinsUpperFactor (x : ℝ) : ℝ :=
  Real.pi ^ (1 / (2 * x)) * Real.exp (1 / (12 * x ^ 2))

/-- Definitional unfolding of `robbinsUpperFactor`. -/
theorem robbinsUpperFactor_def (x : ℝ) :
    robbinsUpperFactor x = Real.pi ^ (1 / (2 * x)) * Real.exp (1 / (12 * x ^ 2)) := by
  rfl

/-- The self-root function $P(x) = x^{1 / x}$. -/
noncomputable def selfRoot (x : ℝ) : ℝ :=
  x ^ (1 / x)

/-- Definitional unfolding of `selfRoot`. -/
theorem selfRoot_def (x : ℝ) : selfRoot x = x ^ (1 / x) := by
  rfl

@[simp, grind =]
theorem selfRoot_one : selfRoot 1 = 1 := by
  simp [selfRoot_def]

/-- The scaled self-root function $T(x) = x P(x) = x \cdot x^{1 / x}$. -/
noncomputable def scaledSelfRoot (x : ℝ) : ℝ :=
  x * selfRoot x

/-- Definitional unfolding of `scaledSelfRoot`. -/
theorem scaledSelfRoot_def (x : ℝ) : scaledSelfRoot x = x * selfRoot x := by
  rfl

@[simp, grind =]
theorem scaledSelfRoot_one : scaledSelfRoot 1 = 1 := by
  simp [scaledSelfRoot_def]

/-- The logarithmic derivative rate
$\ell(x) = \frac{\ln \pi}{2x^2} + \frac{24x + 1}{(12x + 1)^2 x^2}$ such that
$L'(x) = -\ell(x) L(x)$ for $x > 0$. -/
noncomputable def robbinsLowerRate (x : ℝ) : ℝ :=
  Real.log Real.pi / (2 * x ^ 2) + (24 * x + 1) / ((12 * x + 1) ^ 2 * x ^ 2)

/-- Definitional unfolding of `robbinsLowerRate`. -/
theorem robbinsLowerRate_def (x : ℝ) :
    robbinsLowerRate x =
      Real.log Real.pi / (2 * x ^ 2) + (24 * x + 1) / ((12 * x + 1) ^ 2 * x ^ 2) := by
  rfl

/-- The logarithmic derivative rate $r(x) = \frac{\ln \pi}{2x^2} + \frac{1}{6x^3}$ such that
$R'(x) = -r(x) R(x)$ for $x > 0$. -/
noncomputable def robbinsUpperRate (x : ℝ) : ℝ :=
  Real.log Real.pi / (2 * x ^ 2) + 1 / (6 * x ^ 3)

/-- Definitional unfolding of `robbinsUpperRate`. -/
theorem robbinsUpperRate_def (x : ℝ) :
    robbinsUpperRate x = Real.log Real.pi / (2 * x ^ 2) + 1 / (6 * x ^ 3) := by
  rfl

/-- The logarithmic derivative rate $p(x) = \frac{1 - \ln x}{x^2}$ such that
$P'(x) = p(x) P(x)$ for $x > 0$. -/
noncomputable def selfRootRate (x : ℝ) : ℝ :=
  (1 - Real.log x) / x ^ 2

/-- Definitional unfolding of `selfRootRate`. -/
theorem selfRootRate_def (x : ℝ) : selfRootRate x = (1 - Real.log x) / x ^ 2 := by
  rfl

/-! ### Robbins's factorial bounds and the $e \sqrt[n]{n!}$ reformulation -/

private theorem stirling_main_factor_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) =
      Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (2 * Real.pi * n) = Real.sqrt (2 * Real.pi) * Real.sqrt n :=
    Real.sqrt_mul (by positivity) (n : ℝ)
  have hrpow : (n : ℝ) ^ ((n : ℝ) + 1 / 2) = (n : ℝ) ^ n * Real.sqrt n := by
    rw [Real.rpow_add hn_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hexp : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
    rw [div_eq_mul_inv, mul_pow, ← Real.exp_neg, ← Real.exp_nat_mul]
    ring_nf
  rw [hsqrt, hrpow, hexp]
  ring

/-- Robbins's lower bound $\sqrt{2\pi}\, n^{n + 1/2} e^{-n} e^{1/(12n + 1)} < n!$ for $n \ge 1$. -/
theorem robbins_lower_lt_factorial {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) *
        Real.exp (1 / (12 * (n : ℝ) + 1)) < (n.factorial : ℝ) := by
  rw [stirling_main_factor_eq hn]
  exact Real.stirling_robbins_lt_factorial hn

/-- Robbins's upper bound $n! < \sqrt{2\pi}\, n^{n + 1/2} e^{-n} e^{1/(12n)}$ for $n \ge 1$. -/
theorem factorial_lt_robbins_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) <
      Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) *
        Real.exp (1 / (12 * (n : ℝ))) := by
  rw [stirling_main_factor_eq hn]
  exact Real.factorial_lt_stirling_robbins hn

private theorem half_scaledSelfRoot_two_mul_rpow_eq {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    (1 / 2 : ℝ) * (Real.pi ^ (1 / (2 * (n : ℝ))) * Real.exp (c / (n : ℝ))) *
        scaledSelfRoot (2 * (n : ℝ)) =
      Real.exp 1 *
        (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) *
          Real.exp c) ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi * n := by positivity
  rw [scaledSelfRoot_def, selfRoot_def]
  have h_lhs : (1 / 2 : ℝ) * (Real.pi ^ (1 / (2 * (n : ℝ))) * Real.exp (c / (n : ℝ))) *
      (2 * (n : ℝ) * (2 * (n : ℝ)) ^ (1 / (2 * (n : ℝ)))) =
      (n : ℝ) * (2 * Real.pi * (n : ℝ)) ^ (1 / (2 * (n : ℝ))) * Real.exp (c / (n : ℝ)) := by
    have hmul_rpow : (2 * Real.pi * (n : ℝ)) ^ (1 / (2 * (n : ℝ))) =
        Real.pi ^ (1 / (2 * (n : ℝ))) * (2 * (n : ℝ)) ^ (1 / (2 * (n : ℝ))) := by
      rw [show 2 * Real.pi * (n : ℝ) = Real.pi * (2 * (n : ℝ)) by ring,
        Real.mul_rpow hpi_pos.le h2n_pos.le]
    rw [hmul_rpow]
    ring
  rw [h_lhs]
  have h1 : Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) *
      Real.exp c =
      (n : ℝ) ^ (n : ℝ) * ((2 * Real.pi * (n : ℝ)) ^ (1 / 2 : ℝ) *
        (Real.exp (-(n : ℝ)) * Real.exp c)) := by
    rw [Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
    have hmul : (2 * Real.pi) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) =
        (2 * Real.pi * (n : ℝ)) ^ (1 / 2 : ℝ) :=
      (Real.mul_rpow (by positivity) hn_pos.le).symm
    linear_combination (n : ℝ) ^ (n : ℝ) * Real.exp (-(n : ℝ)) * Real.exp c * hmul
  rw [h1]
  have hp1 : ((n : ℝ) ^ (n : ℝ) * ((2 * Real.pi * (n : ℝ)) ^ (1 / 2 : ℝ) *
      (Real.exp (-(n : ℝ)) * Real.exp c))) ^ (1 / (n : ℝ)) =
      ((n : ℝ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) *
        (((2 * Real.pi * (n : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / (n : ℝ)) *
          ((Real.exp (-(n : ℝ))) ^ (1 / (n : ℝ)) * (Real.exp c) ^ (1 / (n : ℝ)))) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le]
  rw [hp1]
  have hr1 : ((n : ℝ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) = n := by
    rw [← Real.rpow_mul hn_pos.le, mul_one_div_cancel hn_ne, Real.rpow_one]
  have hr2 : ((2 * Real.pi * (n : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / (n : ℝ)) =
      (2 * Real.pi * (n : ℝ)) ^ (1 / (2 * (n : ℝ))) := by
    rw [← Real.rpow_mul h2pi_pos.le]
    congr 1
    ring
  have hr3 : (Real.exp (-(n : ℝ))) ^ (1 / (n : ℝ)) = Real.exp (-1) := by
    rw [← Real.exp_mul, neg_mul, mul_one_div_cancel hn_ne]
  have hr4 : (Real.exp c) ^ (1 / (n : ℝ)) = Real.exp (c / (n : ℝ)) := by
    rw [← Real.exp_mul, mul_one_div]
  rw [hr1, hr2, hr3, hr4]
  have hexp_one : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (n : ℝ) * (2 * Real.pi * (n : ℝ)) ^ (1 / (2 * (n : ℝ))) *
    Real.exp (c / (n : ℝ)) * hexp_one.symm

/-- Lower bound $\frac{1}{2} L(n) T(2n) < e \sqrt[n]{n!}$ for $n \ge 1$. -/
theorem half_robbinsLowerFactor_mul_lt_exp_mul_factorial_rpow {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * robbinsLowerFactor n * scaledSelfRoot (2 * (n : ℝ)) <
      Real.exp 1 * (n.factorial : ℝ) ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow := robbins_lower_lt_factorial hn
  have hlow_pos : 0 < Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) *
      Real.exp (-(n : ℝ)) * Real.exp (1 / (12 * (n : ℝ) + 1)) := by positivity
  have hrpow := Real.rpow_lt_rpow hlow_pos.le hlow (one_div_pos.mpr hn_pos)
  have hrew := half_scaledSelfRoot_two_mul_rpow_eq hn (1 / (12 * (n : ℝ) + 1))
  have hdiv : 1 / ((12 * (n : ℝ) + 1) * (n : ℝ)) = (1 / (12 * (n : ℝ) + 1)) / (n : ℝ) := by
    rw [div_div, one_div]
  rw [robbinsLowerFactor_def, hdiv, hrew]
  exact mul_lt_mul_of_pos_left hrpow (Real.exp_pos 1)

/-- Upper bound $e \sqrt[n]{n!} < \frac{1}{2} R(n) T(2n)$ for $n \ge 1$. -/
theorem exp_mul_factorial_rpow_lt_half_robbinsUpperFactor_mul {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 * (n.factorial : ℝ) ^ (1 / (n : ℝ)) <
      (1 / 2 : ℝ) * robbinsUpperFactor n * scaledSelfRoot (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hupp := factorial_lt_robbins_upper hn
  have hrpow := Real.rpow_lt_rpow hfac_pos.le hupp (one_div_pos.mpr hn_pos)
  have hrew := half_scaledSelfRoot_two_mul_rpow_eq hn (1 / (12 * (n : ℝ)))
  have hdiv : 1 / (12 * (n : ℝ) ^ 2) = (1 / (12 * (n : ℝ))) / (n : ℝ) := by
    rw [div_div, sq, mul_assoc]
  rw [robbinsUpperFactor_def, hdiv, hrew]
  exact mul_lt_mul_of_pos_left hrpow (Real.exp_pos 1)

/-! ### Properties of $L$, $R$, $\ell$, and $r$ -/

private theorem log_pi_pos : 0 < Real.log Real.pi :=
  Real.log_pos (by linarith [Real.pi_gt_three])

private theorem log_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x < x :=
  (Real.log_le_sub_one_of_pos hx).trans_lt (by linarith)

private theorem robbinsLowerFactor_eq_exp {x : ℝ} :
    robbinsLowerFactor x =
      Real.exp (Real.log Real.pi / (2 * x) + 1 / ((12 * x + 1) * x)) := by
  rw [robbinsLowerFactor_def, Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_add, mul_one_div]

private theorem robbinsUpperFactor_eq_exp {x : ℝ} :
    robbinsUpperFactor x =
      Real.exp (Real.log Real.pi / (2 * x) + 1 / (12 * x ^ 2)) := by
  rw [robbinsUpperFactor_def, Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_add, mul_one_div]

/-- Positivity of $L(x) = \pi^{1/(2x)} \exp(1/((12x+1)x))$. -/
theorem robbinsLowerFactor_pos (x : ℝ) : 0 < robbinsLowerFactor x := by
  rw [robbinsLowerFactor_eq_exp]; exact Real.exp_pos _

/-- Positivity of $R(x) = \pi^{1/(2x)} \exp(1/(12x^2))$. -/
theorem robbinsUpperFactor_pos (x : ℝ) : 0 < robbinsUpperFactor x := by
  rw [robbinsUpperFactor_eq_exp]; exact Real.exp_pos _

/-- Positivity of $\ell(x)$ for $x > 0$. -/
theorem robbinsLowerRate_pos {x : ℝ} (hx : 0 < x) : 0 < robbinsLowerRate x := by
  rw [robbinsLowerRate_def]; have := log_pi_pos; positivity

/-- Positivity of $r(x)$ for $x > 0$. -/
theorem robbinsUpperRate_pos {x : ℝ} (hx : 0 < x) : 0 < robbinsUpperRate x := by
  rw [robbinsUpperRate_def]; have := log_pi_pos; positivity

/-- The limit $\lim_{x \to \infty} L(x) = 1$. -/
theorem tendsto_robbinsLowerFactor_atTop :
    Tendsto robbinsLowerFactor atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log Real.pi / (2 * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h2 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / ((12 * x + 1) * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <| Filter.Tendsto.atTop_mul_atTop₀
      ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 12)).atTop_add tendsto_const_nhds)
      tendsto_id
  have hsum : Tendsto (fun x : ℝ ↦ Real.log Real.pi / (2 * x) + 1 / ((12 * x + 1) * x))
      atTop (𝓝 0) := by simpa only [add_zero] using h1.add h2
  have hexp := (Real.continuous_exp.tendsto 0).comp hsum
  rw [Real.exp_zero] at hexp
  exact hexp.congr fun _ ↦ robbinsLowerFactor_eq_exp.symm

/-- The limit $\lim_{x \to \infty} R(x) = 1$. -/
theorem tendsto_robbinsUpperFactor_atTop :
    Tendsto robbinsUpperFactor atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log Real.pi / (2 * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h2 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (12 * x ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <|
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 12)
  have hsum : Tendsto (fun x : ℝ ↦ Real.log Real.pi / (2 * x) + 1 / (12 * x ^ 2))
      atTop (𝓝 0) := by simpa only [add_zero] using h1.add h2
  have hexp := (Real.continuous_exp.tendsto 0).comp hsum
  rw [Real.exp_zero] at hexp
  exact hexp.congr fun _ ↦ robbinsUpperFactor_eq_exp.symm

/-- For $x > 0$, $1 < L(x)$. -/
theorem one_lt_robbinsLowerFactor {x : ℝ} (hx : 0 < x) : 1 < robbinsLowerFactor x := by
  rw [robbinsLowerFactor_eq_exp, Real.one_lt_exp_iff]
  have := log_pi_pos; positivity

/-- For $x > 0$, $L(x) < R(x)$. -/
theorem robbinsLowerFactor_lt_robbinsUpperFactor {x : ℝ} (hx : 0 < x) :
    robbinsLowerFactor x < robbinsUpperFactor x := by
  rw [robbinsLowerFactor_eq_exp, robbinsUpperFactor_eq_exp, Real.exp_lt_exp]
  have hdiv : 1 / ((12 * x + 1) * x) < 1 / (12 * x ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

/-- For $x > 0$ and $y \ge x + 1/24$, $R(y) < L(x)$. -/
theorem robbinsUpperFactor_lt_robbinsLowerFactor {x y : ℝ} (hx : 0 < x) (hy : x + 1 / 24 ≤ y) :
    robbinsUpperFactor y < robbinsLowerFactor x := by
  rw [robbinsUpperFactor_eq_exp, robbinsLowerFactor_eq_exp, Real.exp_lt_exp]
  have h1 : Real.log Real.pi / (2 * y) < Real.log Real.pi / (2 * x) :=
    div_lt_div_of_pos_left log_pi_pos (by positivity) (by linarith)
  have h2 : 1 / (12 * y ^ 2) < 1 / ((12 * x + 1) * x) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

/-- Derivative of $L(x)$ on $(0, \infty)$: $L'(x) = -\ell(x) L(x)$. -/
theorem hasDerivAt_robbinsLowerFactor {x : ℝ} (hx : 0 < x) :
    HasDerivAt robbinsLowerFactor (-robbinsLowerRate x * robbinsLowerFactor x) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have h12_ne : 12 * x + 1 ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log Real.pi / (2 * t))
      ((0 * (2 * x) - Real.log Real.pi * (2 * 1)) / (2 * x) ^ 2) x :=
    (hasDerivAt_const x (Real.log Real.pi)).div ((hasDerivAt_id' x).const_mul 2) (by positivity)
  have hpoly : HasDerivAt (fun t : ℝ ↦ (12 * t + 1) * t)
      ((12 * 1 + 0) * x + (12 * x + 1) * 1) x :=
    (((hasDerivAt_id' x).const_mul 12).add (hasDerivAt_const x 1)).mul (hasDerivAt_id' x)
  have hd2 := (hasDerivAt_const x (1 : ℝ)).div hpoly (by positivity)
  have hexp := (hd1.add hd2).exp
  refine (hexp.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ robbinsLowerFactor_eq_exp)).congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.div_apply]
  rw [robbinsLowerRate_def, robbinsLowerFactor_eq_exp]
  field_simp [hx_ne, h12_ne]
  ring

/-- Formula for `deriv robbinsLowerFactor x` for $x > 0$. -/
theorem deriv_robbinsLowerFactor {x : ℝ} (hx : 0 < x) :
    deriv robbinsLowerFactor x = -robbinsLowerRate x * robbinsLowerFactor x :=
  (hasDerivAt_robbinsLowerFactor hx).deriv

/-- Derivative of $R(x)$ on $(0, \infty)$: $R'(x) = -r(x) R(x)$. -/
theorem hasDerivAt_robbinsUpperFactor {x : ℝ} (hx : 0 < x) :
    HasDerivAt robbinsUpperFactor (-robbinsUpperRate x * robbinsUpperFactor x) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log Real.pi / (2 * t))
      ((0 * (2 * x) - Real.log Real.pi * (2 * 1)) / (2 * x) ^ 2) x :=
    (hasDerivAt_const x (Real.log Real.pi)).div ((hasDerivAt_id' x).const_mul 2) (by positivity)
  have hpoly := (hasDerivAt_pow 2 x).const_mul (12 : ℝ)
  have hd2 := (hasDerivAt_const x (1 : ℝ)).div hpoly (by positivity)
  have hexp := (hd1.add hd2).exp
  refine (hexp.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ robbinsUpperFactor_eq_exp)).congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.div_apply]
  rw [robbinsUpperRate_def, robbinsUpperFactor_eq_exp]
  field_simp [hx_ne]
  ring

/-- Formula for `deriv robbinsUpperFactor x` for $x > 0$. -/
theorem deriv_robbinsUpperFactor {x : ℝ} (hx : 0 < x) :
    deriv robbinsUpperFactor x = -robbinsUpperRate x * robbinsUpperFactor x :=
  (hasDerivAt_robbinsUpperFactor hx).deriv

/-- $L(x)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_robbinsLowerFactor_Ioi : StrictAntiOn robbinsLowerFactor (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_robbinsLowerFactor hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_robbinsLowerFactor hx]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (robbinsLowerRate_pos hx))
    (robbinsLowerFactor_pos x)

/-- $R(x)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_robbinsUpperFactor_Ioi : StrictAntiOn robbinsUpperFactor (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_robbinsUpperFactor hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_robbinsUpperFactor hx]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (robbinsUpperRate_pos hx))
    (robbinsUpperFactor_pos x)

/-- $\ell(x)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_robbinsLowerRate_Ioi : StrictAntiOn robbinsLowerRate (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  rw [robbinsLowerRate_def, robbinsLowerRate_def]
  have hx2_lt_y2 : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith) hxy
  have h1 : Real.log Real.pi / (2 * y ^ 2) < Real.log Real.pi / (2 * x ^ 2) :=
    div_lt_div_of_pos_left log_pi_pos (by positivity) (by linarith)
  have h2_rew (t : ℝ) (ht : 0 < t) :
      (24 * t + 1) / ((12 * t + 1) ^ 2 * t ^ 2) =
        1 / ((12 * t + 1) * t ^ 2) + 12 / ((12 * t + 1) ^ 2 * t) := by
    field_simp [ht.ne', (by positivity : 12 * t + 1 ≠ 0)]; ring
  rw [h2_rew x hx, h2_rew y hy]
  have h2a : 1 / ((12 * y + 1) * y ^ 2) < 1 / ((12 * x + 1) * x ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul (by linarith) hx2_lt_y2.le (by positivity) (by positivity))
  have h2b : 12 / ((12 * y + 1) ^ 2 * y) < 12 / ((12 * x + 1) ^ 2 * x) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (mul_lt_mul (sq_lt_sq' (by linarith) (by linarith)) hxy.le hx (by positivity))
  linarith

/-- $r(x)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_robbinsUpperRate_Ioi : StrictAntiOn robbinsUpperRate (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  rw [robbinsUpperRate_def, robbinsUpperRate_def]
  have hx3 : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy hx.le (by norm_num : 3 ≠ 0)
  have h1 : Real.log Real.pi / (2 * y ^ 2) < Real.log Real.pi / (2 * x ^ 2) :=
    div_lt_div_of_pos_left log_pi_pos (by positivity) (by linarith [sq_lt_sq' (by linarith) hxy])
  have h2 : 1 / (6 * y ^ 3) < 1 / (6 * x ^ 3) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- For $x > 0$, $\ell(x) < r(x)$. -/
theorem robbinsLowerRate_lt_robbinsUpperRate {x : ℝ} (hx : 0 < x) :
    robbinsLowerRate x < robbinsUpperRate x := by
  rw [robbinsLowerRate_def, robbinsUpperRate_def]
  have hdiff : 1 / (6 * x ^ 3) - (24 * x + 1) / ((12 * x + 1) ^ 2 * x ^ 2) =
      (18 * x + 1) / (6 * x ^ 3 * (12 * x + 1) ^ 2) := by
    field_simp [hx.ne', (by positivity : 12 * x + 1 ≠ 0)]; ring
  have hpos : 0 < (18 * x + 1) / (6 * x ^ 3 * (12 * x + 1) ^ 2) := by positivity
  linarith

/-- Concrete counterexample to the unshifted inequality $r(y) < \ell(x)$ for $y > x$:
at $x = 1$ and $y = 101 / 100 > 1$, $\ell(1) < r(101 / 100)$. -/
theorem robbinsLowerRate_one_lt_robbinsUpperRate_one_add_hundredth :
    robbinsLowerRate 1 < robbinsUpperRate (101 / 100) := by
  rw [robbinsLowerRate_def, robbinsUpperRate_def]
  have hlog_pi : Real.log Real.pi < 2 * 0.6932 := by
    have h1 : Real.log Real.pi < Real.log 4 := Real.log_lt_log Real.pi_pos Real.pi_lt_four
    rw [Real.log_four_eq] at h1
    linarith [Real.log_two_lt_d9]
  have hdiff : (Real.log Real.pi / (2 * (101 / 100) ^ 2) + 1 / (6 * (101 / 100) ^ 3)) -
      (Real.log Real.pi / (2 * 1 ^ 2) + (24 * 1 + 1) / ((12 * 1 + 1) ^ 2 * 1 ^ 2)) =
      (1 / (6 * (101 / 100) ^ 3) - 25 / 169) - Real.log Real.pi * (201 / 20402) := by ring
  nlinarith

/-- For every $x > 0$, there exists $y > x$ such that $\ell(x) < r(y)$, refuting the unshifted
statement $r(y) < \ell(x)$ for all $y > x$. -/
theorem exists_gt_robbinsLowerRate_lt_robbinsUpperRate {x : ℝ} (hx : 0 < x) :
    ∃ y > x, robbinsLowerRate x < robbinsUpperRate y := by
  have hcont : ContinuousAt robbinsUpperRate x := by
    rw [show robbinsUpperRate = fun t : ℝ ↦ Real.log Real.pi / (2 * t ^ 2) + 1 / (6 * t ^ 3) from
      funext robbinsUpperRate_def]
    exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
      (show 2 * x ^ 2 ≠ 0 by positivity)).add
      (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
        (show 6 * x ^ 3 ≠ 0 by positivity))
  have hev := hcont.eventually (isOpen_Ioi.mem_nhds (robbinsLowerRate_lt_robbinsUpperRate hx))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨x + ε / 2, by linarith, hball ?_⟩
  rw [Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (by positivity)]
  linarith

/-- Repaired cross-comparison for the logarithmic rates: for $x > 0$ and $y \ge x + 1 / 24$,
$r(y) < \ell(x)$. -/
theorem robbinsUpperRate_lt_robbinsLowerRate {x y : ℝ} (hx : 0 < x) (hy : x + 1 / 24 ≤ y) :
    robbinsUpperRate y < robbinsLowerRate x := by
  have hy_pos : 0 < y := by linarith
  have hr_le : robbinsUpperRate y ≤ robbinsUpperRate (x + 1 / 24) := by
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_robbinsUpperRate_Ioi (show 0 < x + 1 / 24 by positivity) hy_pos hlt).le
  refine lt_of_le_of_lt hr_le ?_
  rw [robbinsUpperRate_def, robbinsLowerRate_def]
  have h1 : Real.log Real.pi / (2 * (x + 1 / 24) ^ 2) < Real.log Real.pi / (2 * x ^ 2) :=
    div_lt_div_of_pos_left log_pi_pos (by positivity)
      (by linarith [sq_lt_sq' (by linarith) (show x < x + 1 / 24 by linarith)])
  have hdiff : (24 * x + 1) / ((12 * x + 1) ^ 2 * x ^ 2) - 1 / (6 * (x + 1 / 24) ^ 3) =
      (x ^ 2 / 2 + x / 24 + 1 / 2304) / (6 * (x + 1 / 24) ^ 3 * (12 * x + 1) ^ 2 * x ^ 2) := by
    field_simp [hx.ne', (by positivity : 12 * x + 1 ≠ 0), (by positivity : x + 1 / 24 ≠ 0)]; ring
  have hpos : 0 <
      (x ^ 2 / 2 + x / 24 + 1 / 2304) / (6 * (x + 1 / 24) ^ 3 * (12 * x + 1) ^ 2 * x ^ 2) := by
    positivity
  linarith

/-! ### Properties of $P(x)$ and $T(x)$ -/

private theorem selfRoot_eq_exp_of_pos {x : ℝ} (hx : 0 < x) :
    selfRoot x = Real.exp (Real.log x / x) := by
  rw [selfRoot_def, Real.rpow_def_of_pos hx, mul_one_div]

/-- For $x > 0$, $P(x) > 0$. -/
theorem selfRoot_pos {x : ℝ} (hx : 0 < x) : 0 < selfRoot x :=
  Real.rpow_pos_of_pos hx (1 / x)

/-- For $x > 1$, $1 < P(x)$. -/
theorem one_lt_selfRoot {x : ℝ} (hx : 1 < x) : 1 < selfRoot x := by
  have hx_pos : 0 < x := by linarith
  rw [selfRoot_eq_exp_of_pos hx_pos, Real.one_lt_exp_iff]
  exact div_pos (Real.log_pos hx) hx_pos

/-- For $a > 0$, $\lim_{x \to \infty} \frac{\ln x}{x^a} = 0$. -/
theorem tendsto_log_div_rpow_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ a) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero

private theorem tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  refine (tendsto_log_div_rpow_atTop zero_lt_one).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [Real.rpow_one]

/-- The limit $\lim_{x \to \infty} P(x) = 1$. -/
theorem tendsto_selfRoot_atTop : Tendsto selfRoot atTop (𝓝 1) := by
  have hexp := (Real.continuous_exp.tendsto 0).comp tendsto_log_div_self_atTop
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (selfRoot_eq_exp_of_pos hx).symm

/-- Derivative of $P(x)$ on $(0, \infty)$: $P'(x) = p(x) P(x)$. -/
theorem hasDerivAt_selfRoot {x : ℝ} (hx : 0 < x) :
    HasDerivAt selfRoot (selfRootRate x * selfRoot x) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.log t / t) ((x⁻¹ * x - Real.log x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_log hx_ne).div (hasDerivAt_id' x) hx_ne
  have hexp := hdiv.exp
  have hev : (fun t : ℝ ↦ Real.exp (Real.log t / t)) =ᶠ[𝓝 x] selfRoot := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact (selfRoot_eq_exp_of_pos ht).symm
  refine (hexp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [selfRootRate_def, selfRoot_eq_exp_of_pos hx]
  field_simp [hx_ne]

/-- Formula for `deriv selfRoot x` for $x > 0$. -/
theorem deriv_selfRoot {x : ℝ} (hx : 0 < x) :
    deriv selfRoot x = selfRootRate x * selfRoot x :=
  (hasDerivAt_selfRoot hx).deriv

/-- $P(x)$ is strictly increasing on $(0, e]$. -/
theorem strictMonoOn_selfRoot_Ioc : StrictMonoOn selfRoot (Ioc 0 (Real.exp 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.exp 1))
    (fun _ hx ↦ (hasDerivAt_selfRoot hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [deriv_selfRoot hx.1, selfRootRate_def]
  have hlog : Real.log x < 1 := by rw [← Real.log_exp 1]; exact Real.log_lt_log hx.1 hx.2
  exact mul_pos (div_pos (by linarith) (sq_pos_of_pos hx.1)) (selfRoot_pos hx.1)

/-- $P(x)$ is strictly decreasing on $[e, \infty)$. -/
theorem strictAntiOn_selfRoot_Ici : StrictAntiOn selfRoot (Ici (Real.exp 1)) := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  refine strictAntiOn_of_deriv_neg (convex_Ici (Real.exp 1))
    (fun _ hx ↦ (hasDerivAt_selfRoot (he_pos.trans_le hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := he_pos.trans hx
  rw [deriv_selfRoot hx_pos, selfRootRate_def]
  have hlog : 1 < Real.log x := by rw [← Real.log_exp 1]; exact Real.log_lt_log he_pos hx
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by positivity))
    (selfRoot_pos hx_pos)

/-- For $x > 0$, $T(x) > 0$. -/
theorem scaledSelfRoot_pos {x : ℝ} (hx : 0 < x) : 0 < scaledSelfRoot x :=
  mul_pos hx (selfRoot_pos hx)

/-- For $x > 1$, $x < T(x)$. -/
theorem lt_scaledSelfRoot {x : ℝ} (hx : 1 < x) : x < scaledSelfRoot x := by
  rw [scaledSelfRoot_def]
  exact lt_mul_of_one_lt_right (by linarith) (one_lt_selfRoot hx)

/-- Derivative of $T(x)$ on $(0, \infty)$: $T'(x) = P(x) \frac{x + 1 - \ln x}{x}$. -/
theorem hasDerivAt_scaledSelfRoot {x : ℝ} (hx : 0 < x) :
    HasDerivAt scaledSelfRoot (selfRoot x * ((x + 1 - Real.log x) / x)) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hd : HasDerivAt scaledSelfRoot (1 * selfRoot x + x * (selfRootRate x * selfRoot x)) x :=
    (hasDerivAt_id' x).mul (hasDerivAt_selfRoot hx)
  refine hd.congr_deriv ?_
  rw [selfRootRate_def]
  field_simp [hx_ne]
  ring

/-- Formula $T'(x) = P(x) \frac{x + 1 - \ln x}{x}$ for $x > 0$. -/
theorem deriv_scaledSelfRoot_eq_selfRoot_mul {x : ℝ} (hx : 0 < x) :
    deriv scaledSelfRoot x = selfRoot x * ((x + 1 - Real.log x) / x) :=
  (hasDerivAt_scaledSelfRoot hx).deriv

/-- Formula $T'(x) = T(x) \frac{x + 1 - \ln x}{x^2}$ for $x > 0$. -/
theorem deriv_scaledSelfRoot_eq_scaledSelfRoot_mul {x : ℝ} (hx : 0 < x) :
    deriv scaledSelfRoot x = scaledSelfRoot x * ((x + 1 - Real.log x) / x ^ 2) := by
  rw [deriv_scaledSelfRoot_eq_selfRoot_mul hx, scaledSelfRoot_def]
  field_simp [hx.ne']

/-- $T(x)$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_scaledSelfRoot_Ioi : StrictMonoOn scaledSelfRoot (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_scaledSelfRoot hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv_scaledSelfRoot_eq_selfRoot_mul hx]
  exact mul_pos (selfRoot_pos hx) (div_pos (by linarith [log_lt_self_of_pos hx]) hx)

/-- Second derivative of $T(x)$ on $(0, \infty)$:
$T''(x) = T(x) \frac{(\ln x - 1)^2 - x}{x^4}$. -/
theorem deriv_deriv_scaledSelfRoot {x : ℝ} (hx : 0 < x) :
    deriv (deriv scaledSelfRoot) x =
      scaledSelfRoot x * (((Real.log x - 1) ^ 2 - x) / x ^ 4) := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hd_num : HasDerivAt (fun t : ℝ ↦ t + 1 - Real.log t) (1 + 0 - x⁻¹) x :=
    ((hasDerivAt_id' x).add (hasDerivAt_const x 1)).sub (Real.hasDerivAt_log hx_ne)
  have hd_frac : HasDerivAt (fun t : ℝ ↦ (t + 1 - Real.log t) / t)
      (((1 + 0 - x⁻¹) * x - (x + 1 - Real.log x) * 1) / x ^ 2) x :=
    hd_num.div (hasDerivAt_id' x) hx_ne
  have hd_prod : HasDerivAt (fun t : ℝ ↦ selfRoot t * ((t + 1 - Real.log t) / t))
      (selfRootRate x * selfRoot x * ((x + 1 - Real.log x) / x) +
        selfRoot x * (((1 + 0 - x⁻¹) * x - (x + 1 - Real.log x) * 1) / x ^ 2)) x :=
    (hasDerivAt_selfRoot hx).mul hd_frac
  have hev : (fun t : ℝ ↦ selfRoot t * ((t + 1 - Real.log t) / t)) =ᶠ[𝓝 x]
      deriv scaledSelfRoot := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact (deriv_scaledSelfRoot_eq_selfRoot_mul ht).symm
  rw [(hd_prod.congr_of_eventuallyEq hev.symm).deriv, scaledSelfRoot_def, selfRootRate_def]
  field_simp [hx_ne]
  ring

/-- For $a > 0$, $\ln x < 1 + a \sqrt{x}$ holds for all $x > 0$ if and only if
$2 / e^{3/2} < a$. -/
theorem forall_log_lt_one_add_mul_sqrt_iff {a : ℝ} (ha : 0 < a) :
    (∀ x > 0, Real.log x < 1 + a * Real.sqrt x) ↔ 2 / Real.exp (3 / 2) < a := by
  have ha_ne : a ≠ 0 := ha.ne'
  have h4a_pos : 0 < 4 / a ^ 2 := by positivity
  have h3 : Real.exp 3 = Real.exp (3 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  constructor
  · intro h
    have hval := h (4 / a ^ 2) h4a_pos
    have hsqrt_4a : Real.sqrt (4 / a ^ 2) = 2 / a := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq ha.le,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_4a, mul_div_cancel₀ _ ha_ne] at hval
    have hexp := Real.exp_lt_exp.mpr (show Real.log (4 / a ^ 2) < 3 by linarith)
    rw [Real.exp_log h4a_pos, h3, div_lt_iff₀ (by positivity)] at hexp
    have habs := sq_lt_sq.mp (show 2 ^ 2 < (Real.exp (3 / 2) * a) ^ 2 by nlinarith)
    rw [abs_of_pos (by norm_num), abs_of_pos (by positivity)] at habs
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by linarith)
  · intro ha_gt x hx
    have h2e : 2 < a * Real.exp (3 / 2) := (div_lt_iff₀ (Real.exp_pos _)).mp ha_gt
    have hsq_lt : 4 / a ^ 2 < Real.exp 3 := by
      rw [div_lt_iff₀ (by positivity), h3]
      nlinarith [mul_lt_mul_of_pos_right h2e (by positivity : 0 < a * Real.exp (3 / 2))]
    have hlog_4a : Real.log (4 / a ^ 2) < 3 := by
      rw [← Real.log_exp 3]; exact Real.log_lt_log h4a_pos hsq_lt
    have hlog_u := Real.log_le_sub_one_of_pos (by positivity : 0 < a * Real.sqrt x / 2)
    have hlog_rew : Real.log (a * Real.sqrt x / 2) = Real.log (a / 2) + Real.log x / 2 := by
      rw [show a * Real.sqrt x / 2 = (a / 2) * Real.sqrt x by ring,
        Real.log_mul (by positivity) (Real.sqrt_pos.mpr hx).ne', Real.log_sqrt hx.le]
    have hlog_a2 : -Real.log (a / 2) = Real.log (4 / a ^ 2) / 2 := by
      rw [show (4 / a ^ 2) = (a / 2)⁻¹ ^ 2 by field_simp [ha_ne]; ring, Real.log_pow, Real.log_inv]
      ring
    linarith

/-- For all $x > 0$, $\ln x < 1 + 0.447 \sqrt{x}$. -/
theorem log_lt_one_add_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x < 1 + (447 / 1000) * Real.sqrt x := by
  have ha : 2 / Real.exp (3 / 2) < 447 / 1000 := by
    rw [div_lt_iff₀ (Real.exp_pos _)]
    have he3 : (2.718 : ℝ) ^ 3 < Real.exp 3 := by
      have hp : (2.718 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
      rwa [← Real.exp_nat_mul, show (3 : ℕ) * (1 : ℝ) = 3 by norm_num] at hp
    have hsq : (2 : ℝ) ^ 2 < (447 / 1000 * Real.exp (3 / 2)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (3 / 2 : ℝ) = 3 by norm_num]
      linarith [show (2 : ℝ) ^ 2 < (447 / 1000) ^ 2 * 2.718 ^ 3 by norm_num,
        mul_lt_mul_of_pos_left he3 (by norm_num : (0 : ℝ) < (447 / 1000) ^ 2)]
    have habs := sq_lt_sq.mp hsq
    rw [abs_of_pos (by norm_num), abs_of_pos (by positivity)] at habs
    linarith
  exact (forall_log_lt_one_add_mul_sqrt_iff (by norm_num)).mpr ha x hx

/-- For $x \ge e$, $(\ln x - 1)^2 < \frac{1}{5} x$. -/
theorem sq_log_sub_one_lt_mul {x : ℝ} (hx : Real.exp 1 ≤ x) :
    (Real.log x - 1) ^ 2 < (1 / 5) * x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog_ge : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hsub : Real.log x - 1 < (447 / 1000) * Real.sqrt x := by
    linarith [log_lt_one_add_mul_sqrt hx_pos]
  have hsq : (Real.log x - 1) ^ 2 < ((447 / 1000) * Real.sqrt x) ^ 2 :=
    pow_lt_pow_left₀ hsub (by linarith) (by decide)
  rw [mul_pow, Real.sq_sqrt hx_pos.le] at hsq
  exact hsq.trans (mul_lt_mul_of_pos_right (by norm_num) hx_pos)

/-- For $x > 1$, $T''(x) < 0$. -/
theorem deriv_deriv_scaledSelfRoot_neg {x : ℝ} (hx : 1 < x) :
    deriv (deriv scaledSelfRoot) x < 0 := by
  have hx_pos : 0 < x := by linarith
  rw [deriv_deriv_scaledSelfRoot hx_pos]
  have hnum : (Real.log x - 1) ^ 2 < x := by
    by_cases hxe : x ≤ Real.exp 1
    · have hlog_pos : 0 < Real.log x := Real.log_pos hx
      have hlog_le : Real.log x ≤ 1 := by rw [← Real.log_exp 1]; exact Real.log_le_log hx_pos hxe
      nlinarith
    · push Not at hxe
      linarith [sq_log_sub_one_lt_mul hxe.le]
  exact mul_neg_of_pos_of_neg (scaledSelfRoot_pos hx_pos)
    (div_neg_of_neg_of_pos (by linarith) (by positivity))

/-- $T'(x)$ is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_deriv_scaledSelfRoot_Ici :
    StrictAntiOn (deriv scaledSelfRoot) (Ici 1) := by
  have hcont : ContinuousOn (deriv scaledSelfRoot) (Ici 1) := by
    refine ContinuousOn.congr (f := fun t : ℝ ↦ selfRoot t * ((t + 1 - Real.log t) / t)) ?_
      fun t ht ↦ deriv_scaledSelfRoot_eq_selfRoot_mul (by linarith [mem_Ici.mp ht])
    intro t ht
    have ht_pos : 0 < t := by linarith [mem_Ici.mp ht]
    exact ((hasDerivAt_selfRoot ht_pos).continuousAt.mul
      (((continuousAt_id.add continuousAt_const).sub
        (Real.continuousAt_log ht_pos.ne')).div continuousAt_id ht_pos.ne')).continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) hcont fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_deriv_scaledSelfRoot_neg hx

/-- The limit $\lim_{x \to \infty} T'(x) = 1$. -/
theorem tendsto_deriv_scaledSelfRoot_atTop :
    Tendsto (deriv scaledSelfRoot) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hfrac : Tendsto (fun x : ℝ ↦ (x + 1 - Real.log x) / x) atTop (𝓝 1) := by
    have hsum : Tendsto (fun x : ℝ ↦ 1 + 1 / x - Real.log x / x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add h1).sub tendsto_log_div_self_atTop
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have hprod : Tendsto (fun x : ℝ ↦ selfRoot x * ((x + 1 - Real.log x) / x)) atTop (𝓝 1) := by
    simpa using tendsto_selfRoot_atTop.mul hfrac
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (deriv_scaledSelfRoot_eq_selfRoot_mul hx).symm

/-- For $x \ge 1$, $1 < T'(x)$. -/
theorem one_lt_deriv_scaledSelfRoot {x : ℝ} (hx : 1 ≤ x) :
    1 < deriv scaledSelfRoot x := by
  have hlt : deriv scaledSelfRoot (x + 1) < deriv scaledSelfRoot x :=
    strictAntiOn_deriv_scaledSelfRoot_Ici hx (show 1 ≤ x + 1 by linarith) (by linarith)
  have hle : 1 ≤ deriv scaledSelfRoot (x + 1) := by
    refine le_of_tendsto tendsto_deriv_scaledSelfRoot_atTop ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    rcases eq_or_lt_of_le hy with rfl | hy_gt
    · exact le_rfl
    · exact (strictAntiOn_deriv_scaledSelfRoot_Ici (show 1 ≤ x + 1 by linarith)
        (show 1 ≤ y by linarith) hy_gt).le
  exact hle.trans_lt hlt

/-! ### Elementary rational bounds on $a^{1/c}$, $a^{-1/c}$, and $x^{1/x}$ -/

/-- For $a > 1$ and $c > \ln a$, $\frac{c + \ln a}{c} < a^{1 / c} < \frac{c}{c - \ln a}$. -/
theorem rpow_inv_bounds_of_log_lt {a c : ℝ} (ha : 1 < a) (hc : Real.log a < c) :
    (c + Real.log a) / c < a ^ (1 / c) ∧ a ^ (1 / c) < c / (c - Real.log a) := by
  have ha_pos : 0 < a := by linarith
  have hla_pos : 0 < Real.log a := Real.log_pos ha
  have hc_pos : 0 < c := hla_pos.trans hc
  have hsub_pos : 0 < c - Real.log a := sub_pos.mpr hc
  rw [Real.rpow_def_of_pos ha_pos, mul_one_div]
  constructor
  · rw [show (c + Real.log a) / c = 1 + Real.log a / c by field_simp [hc_pos.ne']]
    linarith [Real.add_one_lt_exp (div_pos hla_pos hc_pos).ne']
  · have h1 : (c - Real.log a) / c < (Real.exp (Real.log a / c))⁻¹ := by
      rw [← Real.exp_neg, show (c - Real.log a) / c = 1 - Real.log a / c by field_simp [hc_pos.ne']]
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (div_pos hla_pos hc_pos).ne')]
    have hinv := (inv_lt_inv₀ (inv_pos.mpr (Real.exp_pos _)) (div_pos hsub_pos hc_pos)).mpr h1
    rwa [inv_inv, inv_div] at hinv

/-- Equivalent `1 + ...` form of the bounds on $a^{1/c}$ for $a > 1$ and $c > \ln a$:
$1 + \frac{\ln a}{c} < a^{1 / c} < 1 + \frac{\ln a}{c - \ln a}$. -/
theorem rpow_inv_one_add_bounds_of_log_lt {a c : ℝ} (ha : 1 < a) (hc : Real.log a < c) :
    1 + Real.log a / c < a ^ (1 / c) ∧ a ^ (1 / c) < 1 + Real.log a / (c - Real.log a) := by
  have hc_pos : 0 < c := (Real.log_pos ha).trans hc
  have hsub_pos : 0 < c - Real.log a := sub_pos.mpr hc
  obtain ⟨hl, hr⟩ := rpow_inv_bounds_of_log_lt ha hc
  exact ⟨by rwa [show 1 + Real.log a / c = (c + Real.log a) / c by field_simp [hc_pos.ne']],
    by rwa [show 1 + Real.log a / (c - Real.log a) = c / (c - Real.log a) by
      field_simp [hsub_pos.ne']; ring]⟩

/-- Bounds on $a^{-1/c}$ for $a > 1$ and $c > \ln a$:
$1 - \frac{\ln a}{c} < a^{-1 / c} < 1 - \frac{\ln a}{c + \ln a}$. -/
theorem rpow_neg_inv_bounds_of_log_lt {a c : ℝ} (ha : 1 < a) (hc : Real.log a < c) :
    1 - Real.log a / c < a ^ (-1 / c) ∧ a ^ (-1 / c) < 1 - Real.log a / (c + Real.log a) := by
  have ha_pos : 0 < a := by linarith
  have hla_pos : 0 < Real.log a := Real.log_pos ha
  have hc_pos : 0 < c := hla_pos.trans hc
  have hsum_pos : 0 < c + Real.log a := by positivity
  obtain ⟨hl, hr⟩ := rpow_inv_bounds_of_log_lt ha hc
  rw [neg_div, Real.rpow_neg ha_pos.le]
  have hrpow_pos : 0 < a ^ (1 / c) := Real.rpow_pos_of_pos ha_pos _
  constructor
  · have hinv := (inv_lt_inv₀ (div_pos hc_pos (sub_pos.mpr hc)) hrpow_pos).mpr hr
    rwa [inv_div, show (c - Real.log a) / c = 1 - Real.log a / c by field_simp [hc_pos.ne']] at hinv
  · have hinv := (inv_lt_inv₀ hrpow_pos (div_pos hsum_pos hc_pos)).mpr hl
    rwa [inv_div, show c / (c + Real.log a) = 1 - Real.log a / (c + Real.log a) by
      field_simp [hsum_pos.ne']; ring] at hinv

/-- Specialization to $P(x) = x^{1/x}$ for $x > 1$:
$1 + \frac{\ln x}{x} < P(x) < \frac{x}{x - \ln x}$. -/
theorem selfRoot_bounds {x : ℝ} (hx : 1 < x) :
    1 + Real.log x / x < selfRoot x ∧ selfRoot x < x / (x - Real.log x) := by
  have hlog : Real.log x < x := log_lt_self_of_pos (by linarith)
  rw [selfRoot_def]
  exact ⟨(rpow_inv_one_add_bounds_of_log_lt hx hlog).1, (rpow_inv_bounds_of_log_lt hx hlog).2⟩

/-! ### Sharpened bounds on $x^{1/x}$, stationary-point enclosures, and sharpness witnesses -/

/-- The auxiliary function $K(y) = e^y (1 - y / (y - 1)^2)$ governing the stationary points of
$\frac{\ln x}{x} - \ln \frac{x + 1}{x + 1 - \ln x}$ (at $K(y) = -1$) and
$\frac{\ln x}{x} - \ln(1 + \frac{\ln x}{x - 1})$ (at $K(y) = 1$) on $(1, \infty)$. -/
noncomputable def stationaryAux (y : ℝ) : ℝ :=
  Real.exp y * (1 - y / (y - 1) ^ 2)

/-- Definitional unfolding of `stationaryAux`. -/
theorem stationaryAux_def (y : ℝ) :
    stationaryAux y = Real.exp y * (1 - y / (y - 1) ^ 2) := by
  rfl

/-- $K(y) = e^y (1 - y / (y - 1)^2)$ is strictly increasing on $(1, \infty)$. -/
theorem strictMonoOn_stationaryAux_Ioi : StrictMonoOn stationaryAux (Ioi 1) := by
  have hderiv : ∀ y > 1, HasDerivAt stationaryAux
      (Real.exp y * ((y * ((y - 2) ^ 2 + 1)) / (y - 1) ^ 3)) y := by
    intro y hy
    have hy1_ne : y - 1 ≠ 0 := (sub_pos.mpr hy).ne'
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (↑2 * (y - 1) ^ (2 - 1) * (1 - 0)) y :=
      ((hasDerivAt_id' y).sub (hasDerivAt_const y 1)).pow 2
    have hquot : HasDerivAt (fun t : ℝ ↦ t / (t - 1) ^ 2)
        ((1 * (y - 1) ^ 2 - y * (↑2 * (y - 1) ^ (2 - 1) * (1 - 0))) / ((y - 1) ^ 2) ^ 2) y :=
      (hasDerivAt_id' y).div hsq (pow_ne_zero 2 hy1_ne)
    have h1m : HasDerivAt (fun t : ℝ ↦ 1 - t / (t - 1) ^ 2)
        (0 - (1 * (y - 1) ^ 2 - y * (↑2 * (y - 1) ^ (2 - 1) * (1 - 0))) / ((y - 1) ^ 2) ^ 2) y :=
      (hasDerivAt_const y (1 : ℝ)).sub hquot
    have hprod : HasDerivAt (fun t : ℝ ↦ Real.exp t * (1 - t / (t - 1) ^ 2))
        (Real.exp y * (1 - y / (y - 1) ^ 2) + Real.exp y *
          (0 - (1 * (y - 1) ^ 2 - y * (↑2 * (y - 1) ^ (2 - 1) * (1 - 0))) /
            ((y - 1) ^ 2) ^ 2)) y :=
      (Real.hasDerivAt_exp y).mul h1m
    refine (hprod.congr_of_eventuallyEq
      (Eventually.of_forall stationaryAux_def)).congr_deriv ?_
    field_simp [hy1_ne]
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hy
  rw [(hderiv y hy).deriv]
  have hy_pos : 0 < y := by linarith
  have hy1_pos : 0 < y - 1 := sub_pos.mpr hy
  exact mul_pos (Real.exp_pos y) (div_pos (by positivity) (pow_pos hy1_pos 3))

/-- Third-order Taylor upper and lower bounds for $\ln(1 - t)$ when $|t| < 1$. -/
private theorem log_one_sub_cubic_bounds {t : ℝ} (ht : |t| < 1) :
    -(t + t ^ 2 / 2 + t ^ 3 / 3) - |t| ^ 4 / (1 - |t|) ≤ Real.log (1 - t) ∧
      Real.log (1 - t) ≤ -(t + t ^ 2 / 2 + t ^ 3 / 3) + |t| ^ 4 / (1 - |t|) := by
  have h := Real.abs_log_sub_add_sum_range_le ht 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

private theorem div_sub_one_sq_strictAnti {u v : ℝ} (hu : 1 < u) (huv : u < v) :
    v / (v - 1) ^ 2 < u / (u - 1) ^ 2 := by
  have hu1 : 0 < u - 1 := sub_pos.mpr hu
  have hv1 : 0 < v - 1 := by linarith
  rw [div_lt_div_iff₀ (sq_pos_of_pos hv1) (sq_pos_of_pos hu1)]
  have hdiff : u * (v - 1) ^ 2 - v * (u - 1) ^ 2 = (v - u) * (u * v - 1) := by ring
  have hpos : 0 < (v - u) * (u * v - 1) := mul_pos (by linarith) (by nlinarith)
  linarith

private theorem log_27_div_4 : Real.log (27 / 4 : ℝ) = 3 * Real.log 3 - 2 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num,
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]; norm_num

private theorem log_3_div_4 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
    Real.log_pow]; norm_num

private theorem log_81_div_10 :
    Real.log (81 / 10 : ℝ) = 4 * Real.log 3 - Real.log 2 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (81 : ℝ) = 3 ^ (4 : ℕ) by norm_num,
    Real.log_pow, Real.log_ten_eq]; ring

private theorem log_32_div_25 : Real.log (32 / 25 : ℝ) = 5 * Real.log 2 - 2 * Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num,
    show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]; norm_num

private theorem log_25_div_2 : Real.log (25 / 2 : ℝ) = 2 * Real.log 5 - Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num,
    Real.log_pow]; norm_num

private theorem log_15_eq : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
  rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private theorem log_67537_bounds :
    (191009049 / 100000000 : ℝ) < Real.log (67537 / 10000) ∧
      Real.log (67537 / 10000) < 47752263 / 25000000 := by
  obtain ⟨ht_lo, ht_hi⟩ := log_one_sub_cubic_bounds (t := -37 / 67500) (by norm_num)
  norm_num at ht_lo ht_hi
  rw [show (67537 / 10000 : ℝ) = (27 / 4) * (1 - (-37 / 67500)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_27_div_4]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

private theorem log_67536_bounds :
    (11937973 / 6250000 : ℝ) < Real.log (67536 / 10000) ∧
      Real.log (67536 / 10000) < 191007571 / 100000000 := by
  obtain ⟨ht_lo, ht_hi⟩ := log_one_sub_cubic_bounds (t := -1 / 1875) (by norm_num)
  norm_num at ht_lo ht_hi
  rw [show (67536 / 10000 : ℝ) = (27 / 4) * (1 - (-1 / 1875)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_27_div_4]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

private theorem log_80845_bounds :
    (1044974323 / 500000000 : ℝ) < Real.log (80845 / 10000) ∧
      Real.log (80845 / 10000) < 2089948651 / 1000000000 := by
  obtain ⟨ht_lo, ht_hi⟩ := log_one_sub_cubic_bounds (t := 31 / 16200) (by norm_num)
  norm_num at ht_lo ht_hi
  rw [show (80845 / 10000 : ℝ) = (81 / 10) * (1 - (31 / 16200)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_81_div_10]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private theorem log_80844_bounds :
    (104496813 / 50000000 : ℝ) < Real.log (80844 / 10000) ∧
      Real.log (80844 / 10000) < 208993629 / 100000000 := by
  obtain ⟨ht_lo, ht_hi⟩ := log_one_sub_cubic_bounds (t := 13 / 6750) (by norm_num)
  norm_num at ht_lo ht_hi
  rw [show (80844 / 10000 : ℝ) = (81 / 10) * (1 - (13 / 6750)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_81_div_10]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

/-- Stationary-point enclosure $K(\ln 12.5690) < -1$. -/
theorem stationaryAux_log_125690_lt_neg_one :
    stationaryAux (Real.log 12.5690) < -1 := by
  obtain ⟨ht_lo, ht_hi⟩ := log_one_sub_cubic_bounds (t := -69 / 12500) (by norm_num)
  norm_num at ht_lo ht_hi
  have hlog_eq : Real.log (12.5690 : ℝ) =
      2 * Real.log 5 - Real.log 2 + Real.log (1 - (-69 / 12500)) := by
    rw [show (12.5690 : ℝ) = (25 / 2) * (1 - (-69 / 12500)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), log_25_div_2]
  have hy_gt : (2 : ℝ) < Real.log 12.5690 := by
    rw [hlog_eq]; linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
  have hy_lt : Real.log (12.5690 : ℝ) < 1582021 / 625000 := by
    rw [hlog_eq]; linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]
  rw [stationaryAux_def, Real.exp_log (by norm_num : (0 : ℝ) < 12.5690)]
  have hanti := div_sub_one_sq_strictAnti (by linarith : (1 : ℝ) < Real.log 12.5690) hy_lt
  have hb_val : (12.5690 : ℝ) * (1 - (1582021 / 625000) / (1582021 / 625000 - 1) ^ 2) < -1 := by
    norm_num
  linarith

/-- Stationary-point enclosure $-1 < K(\ln 12.5691)$. -/
theorem neg_one_lt_stationaryAux_log_125691 :
    -1 < stationaryAux (Real.log 12.5691) := by
  obtain ⟨ht_lo, _⟩ := log_one_sub_cubic_bounds (t := -691 / 125000) (by norm_num)
  norm_num at ht_lo
  have hlog_eq : Real.log (12.5691 : ℝ) =
      2 * Real.log 5 - Real.log 2 + Real.log (1 - (-691 / 125000)) := by
    rw [show (12.5691 : ℝ) = (25 / 2) * (1 - (-691 / 125000)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), log_25_div_2]
  have hy_gt : (25312413 / 10000000 : ℝ) < Real.log 12.5691 := by
    rw [hlog_eq]; linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
  rw [stationaryAux_def, Real.exp_log (by norm_num : (0 : ℝ) < 12.5691)]
  have hanti := div_sub_one_sq_strictAnti (by norm_num) hy_gt
  have ha_val : (-1 : ℝ) <
      12.5691 * (1 - (25312413 / 10000000) / (25312413 / 10000000 - 1) ^ 2) := by norm_num
  linarith

/-- Stationary-point enclosure $K(\ln 14.9063) < 1$. -/
theorem stationaryAux_log_149063_lt_one :
    stationaryAux (Real.log 14.9063) < 1 := by
  obtain ⟨ht_lo, ht_hi⟩ := log_one_sub_cubic_bounds (t := 937 / 150000) (by norm_num)
  norm_num at ht_lo ht_hi
  have hlog_eq : Real.log (14.9063 : ℝ) =
      Real.log 3 + Real.log 5 + Real.log (1 - (937 / 150000)) := by
    rw [show (14.9063 : ℝ) = 15 * (1 - (937 / 150000)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), log_15_eq]
  have hy_gt : (2 : ℝ) < Real.log 14.9063 := by
    rw [hlog_eq]; linarith [Real.log_three_gt_d9, Real.log_five_gt_d9]
  have hy_lt : Real.log (14.9063 : ℝ) < 67544599 / 25000000 := by
    rw [hlog_eq]; linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]
  rw [stationaryAux_def, Real.exp_log (by norm_num : (0 : ℝ) < 14.9063)]
  have hanti := div_sub_one_sq_strictAnti (by linarith : (1 : ℝ) < Real.log 14.9063) hy_lt
  have hb_val : (14.9063 : ℝ) * (1 - (67544599 / 25000000) / (67544599 / 25000000 - 1) ^ 2) <
      1 := by norm_num
  linarith

/-- Stationary-point enclosure $1 < K(\ln 14.9064)$. -/
theorem one_lt_stationaryAux_log_149064 :
    1 < stationaryAux (Real.log 14.9064) := by
  obtain ⟨ht_lo, _⟩ := log_one_sub_cubic_bounds (t := 39 / 6250) (by norm_num)
  norm_num at ht_lo
  have hlog_eq : Real.log (14.9064 : ℝ) =
      Real.log 3 + Real.log 5 + Real.log (1 - (39 / 6250)) := by
    rw [show (14.9064 : ℝ) = 15 * (1 - (39 / 6250)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), log_15_eq]
  have hy_gt : (5403581 / 2000000 : ℝ) < Real.log 14.9064 := by
    rw [hlog_eq]; linarith [Real.log_three_gt_d9, Real.log_five_gt_d9]
  rw [stationaryAux_def, Real.exp_log (by norm_num : (0 : ℝ) < 14.9064)]
  have hanti := div_sub_one_sq_strictAnti (by norm_num) hy_gt
  have ha_val : (1 : ℝ) < 14.9064 * (1 - (5403581 / 2000000) / (5403581 / 2000000 - 1) ^ 2) := by
    norm_num
  linarith

private noncomputable def upperGap (x : ℝ) : ℝ :=
  Real.log x / x - Real.log ((x + 1) / (x + 1 - Real.log x))

private theorem hasDerivAt_upperGap {x : ℝ} (hx : Real.exp 1 < x) :
    HasDerivAt upperGap
      ((stationaryAux (Real.log x) + 1) * (Real.log x - 1) ^ 2 /
        ((x + 1) * x ^ 2 * (x + 1 - Real.log x))) x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx1_pos : 0 < x + 1 := by linarith
  have hden_pos : 0 < x + 1 - Real.log x := by linarith [log_lt_self_of_pos hx_pos]
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log t / t) ((x⁻¹ * x - Real.log x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_log hx_ne).div (hasDerivAt_id' x) hx_ne
  have hd_sub : HasDerivAt (fun t : ℝ ↦ t + 1 - Real.log t) (1 + 0 - x⁻¹) x :=
    ((hasDerivAt_id' x).add (hasDerivAt_const x 1)).sub (Real.hasDerivAt_log hx_ne)
  have hd_quot : HasDerivAt (fun t : ℝ ↦ (t + 1) / (t + 1 - Real.log t))
      (((1 + 0) * (x + 1 - Real.log x) - (x + 1) * (1 + 0 - x⁻¹)) /
        (x + 1 - Real.log x) ^ 2) x :=
    ((hasDerivAt_id' x).add (hasDerivAt_const x 1)).div hd_sub hden_pos.ne'
  have hd : HasDerivAt upperGap
      ((x⁻¹ * x - Real.log x * 1) / x ^ 2 -
        (((1 + 0) * (x + 1 - Real.log x) - (x + 1) * (1 + 0 - x⁻¹)) /
          (x + 1 - Real.log x) ^ 2) / ((x + 1) / (x + 1 - Real.log x))) x :=
    hd1.sub (hd_quot.log (div_pos hx1_pos hden_pos).ne')
  refine hd.congr_deriv ?_
  rw [stationaryAux_def, Real.exp_log hx_pos]
  have hlog_sub_ne : Real.log x - 1 ≠ 0 := by
    have hgt : 1 < Real.log x := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
    linarith
  field_simp [hx_ne, hx1_pos.ne', hden_pos.ne', hlog_sub_ne]
  ring

private theorem tendsto_upperGap_atTop : Tendsto upperGap atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / (x + 1)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_log_div_self_atTop
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_nonneg (Real.log_pos hx).le (by linarith)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_le_div_of_nonneg_left (Real.log_pos hx).le (by linarith) (by linarith)
  have hquot : Tendsto (fun x : ℝ ↦ (x + 1) / (x + 1 - Real.log x)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - Real.log x / (x + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h2
    have hinv := hsub.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hden_pos : 0 < x + 1 - Real.log x := by linarith [log_lt_self_of_pos hx_pos]
    field_simp [hden_pos.ne', (by linarith : x + 1 ≠ 0)]
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
  rw [Real.log_one] at hlog
  have hdiff := tendsto_log_div_self_atTop.sub hlog
  rw [sub_zero] at hdiff
  exact hdiff.congr fun _ ↦ rfl

private theorem upperGap_67537_neg : upperGap 6.7537 < 0 := by
  obtain ⟨hlo, hhi⟩ := log_67537_bounds
  have hx_eq : (6.7537 : ℝ) = 67537 / 10000 := by norm_num
  rw [upperGap, hx_eq]
  set lx := Real.log (67537 / 10000 : ℝ)
  have hlog_inv : -Real.log (((67537 / 10000 : ℝ) + 1) / ((67537 / 10000 : ℝ) + 1 - lx)) =
      Real.log (1 - lx / ((67537 / 10000 : ℝ) + 1)) := by
    rw [← Real.log_inv, inv_div]; congr 1; field_simp
  rw [sub_eq_add_neg, hlog_inv]
  have hpos_arg : 0 < 1 - lx / ((67537 / 10000 : ℝ) + 1) := by
    have : lx / ((67537 / 10000 : ℝ) + 1) < (47752263 / 25000000) / ((67537 / 10000) + 1) :=
      div_lt_div_of_pos_right hhi (by norm_num)
    linarith
  have hmon : Real.log (1 - lx / ((67537 / 10000 : ℝ) + 1)) <
      Real.log (1 - (191009049 / 100000000 : ℝ) / ((67537 / 10000 : ℝ) + 1)) := by
    refine Real.log_lt_log hpos_arg ?_
    have : (191009049 / 100000000 : ℝ) / ((67537 / 10000 : ℝ) + 1) <
        lx / ((67537 / 10000 : ℝ) + 1) := div_lt_div_of_pos_right hlo (by norm_num)
    linarith
  obtain ⟨_, ht_hi⟩ := log_one_sub_cubic_bounds (t := -2833451 / 581527500) (by norm_num)
  norm_num at ht_hi
  rw [show 1 - (191009049 / 100000000 : ℝ) / ((67537 / 10000 : ℝ) + 1) =
      (3 / 4) * (1 - (-2833451 / 581527500)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_3_div_4] at hmon
  have hdiv_hi : lx / (67537 / 10000 : ℝ) < (47752263 / 25000000 : ℝ) / (67537 / 10000) :=
    div_lt_div_of_pos_right hhi (by norm_num)
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

private theorem continuousOn_stationaryAux_Icc {a b : ℝ} (ha : 1 < a) :
    ContinuousOn stationaryAux (Icc a b) := by
  intro y hy
  have hy_gt : 1 < y := ha.trans_le hy.1
  have hy1_ne : y - 1 ≠ 0 := (sub_pos.mpr hy_gt).ne'
  rw [show stationaryAux = fun t : ℝ ↦ Real.exp t * (1 - t / (t - 1) ^ 2) from
    funext stationaryAux_def]
  exact (Real.continuous_exp.continuousAt.mul (continuousAt_const.sub
    (continuousAt_id.div ((continuousAt_id.sub continuousAt_const).pow 2)
      (pow_ne_zero 2 hy1_ne)))).continuousWithinAt

/-- For $x \ge 6.7537$, $x^{1 / x} < \frac{x + 1}{x + 1 - \ln x}$. -/
theorem selfRoot_lt_add_one_div_add_one_sub_log {x : ℝ} (hx : 6.7537 ≤ x) :
    selfRoot x < (x + 1) / (x + 1 - Real.log x) := by
  have he_lt_67 : Real.exp 1 < 6.7537 := by linarith [Real.exp_one_lt_three]
  have hx_gt_e : Real.exp 1 < x := he_lt_67.trans_le hx
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt_e
  have hden_pos : 0 < x + 1 - Real.log x := by linarith [log_lt_self_of_pos hx_pos]
  obtain ⟨y₀, hy₀_gt, hy₀_eq⟩ : ∃ y₀ > (1 : ℝ), stationaryAux y₀ = -1 := by
    have hl1 : 1 < Real.log 12.5690 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
    have hlt_log : Real.log 12.5690 < Real.log 12.5691 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc hlt_log.le
      (continuousOn_stationaryAux_Icc hl1)
      ⟨stationaryAux_log_125690_lt_neg_one.le, neg_one_lt_stationaryAux_log_125691.le⟩
    exact ⟨y₀, hl1.trans_le hy₀_mem.1, hy₀_eq⟩
  set x₀ := Real.exp y₀
  have hx₀_gt_e : Real.exp 1 < x₀ := Real.exp_lt_exp.mpr hy₀_gt
  have hlog_x₀ : Real.log x₀ = y₀ := Real.log_exp y₀
  have hgap_neg : upperGap x < 0 := by
    have hmono_right : StrictMonoOn upperGap (Ici x₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici x₀)
        (fun t ht ↦ (hasDerivAt_upperGap (hx₀_gt_e.trans_le ht)).continuousAt.continuousWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have ht_gt_e : Real.exp 1 < t := hx₀_gt_e.trans ht
      have ht_pos : 0 < t := (Real.exp_pos 1).trans ht_gt_e
      rw [(hasDerivAt_upperGap ht_gt_e).deriv]
      have hlog_lt : y₀ < Real.log t := by
        rw [← hlog_x₀]; exact Real.log_lt_log (Real.exp_pos y₀) ht
      have hK_gt : -1 < stationaryAux (Real.log t) := by
        rw [← hy₀_eq]
        exact strictMonoOn_stationaryAux_Ioi hy₀_gt (hy₀_gt.trans hlog_lt) hlog_lt
      have hden_t : 0 < t + 1 - Real.log t := by linarith [log_lt_self_of_pos ht_pos]
      exact div_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) (by positivity)
    by_cases hx_ge : x₀ ≤ x
    · have hlt : upperGap x < upperGap (x + 1) :=
        hmono_right hx_ge (show x₀ ≤ x + 1 by linarith) (by linarith)
      have hle : upperGap (x + 1) ≤ 0 := by
        refine ge_of_tendsto tendsto_upperGap_atTop ?_
        filter_upwards [eventually_ge_atTop (x + 1)] with w hw
        rcases eq_or_lt_of_le hw with rfl | hw_gt
        · exact le_rfl
        · exact (hmono_right (show x₀ ≤ x + 1 by linarith) (show x₀ ≤ w by linarith) hw_gt).le
      exact hlt.trans_le hle
    · push Not at hx_ge
      have hanti_left : StrictAntiOn upperGap (Icc 6.7537 x₀) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun _ ht ↦
            (hasDerivAt_upperGap (he_lt_67.trans_le ht.1)).continuousAt.continuousWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have ht_gt_e : Real.exp 1 < t := he_lt_67.trans ht.1
        have ht_pos : 0 < t := (Real.exp_pos 1).trans ht_gt_e
        rw [(hasDerivAt_upperGap ht_gt_e).deriv]
        have hlog_t_gt : 1 < Real.log t := by
          rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) ht_gt_e
        have hlog_lt : Real.log t < y₀ := by rw [← hlog_x₀]; exact Real.log_lt_log ht_pos ht.2
        have hK_lt : stationaryAux (Real.log t) < -1 := by
          rw [← hy₀_eq]; exact strictMonoOn_stationaryAux_Ioi hlog_t_gt hy₀_gt hlog_lt
        have hden_t : 0 < t + 1 - Real.log t := by linarith [log_lt_self_of_pos ht_pos]
        exact div_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith))) (by positivity)
      rcases eq_or_lt_of_le hx with rfl | hx_gt
      · exact upperGap_67537_neg
      · exact (hanti_left ⟨le_rfl, hx.trans hx_ge.le⟩ ⟨hx, hx_ge.le⟩ hx_gt).trans upperGap_67537_neg
  rw [selfRoot_eq_exp_of_pos hx_pos, ← Real.exp_log (div_pos (by linarith) hden_pos),
    Real.exp_lt_exp]
  exact sub_neg.mp hgap_neg

/-- Sharpness witness for the upper bound on $x^{1/x}$: at $x = 6.7536$,
$\frac{6.7536 + 1}{6.7536 + 1 - \ln 6.7536} < 6.7536^{1 / 6.7536}$. -/
theorem add_one_div_add_one_sub_log_lt_selfRoot_67536 :
    (6.7536 + 1) / (6.7536 + 1 - Real.log 6.7536) < selfRoot 6.7536 := by
  obtain ⟨hlo, hhi⟩ := log_67536_bounds
  have hx_eq : (6.7536 : ℝ) = 67536 / 10000 := by norm_num
  have hx_pos : (0 : ℝ) < 6.7536 := by norm_num
  have hden_pos : 0 < (6.7536 : ℝ) + 1 - Real.log 6.7536 := by rw [hx_eq]; linarith
  rw [selfRoot_eq_exp_of_pos hx_pos, ← Real.exp_log (div_pos (by norm_num) hden_pos),
    Real.exp_lt_exp]
  suffices 0 < Real.log (67536 / 10000 : ℝ) / (67536 / 10000) +
      Real.log (1 - Real.log (67536 / 10000 : ℝ) / ((67536 / 10000) + 1)) by
    rw [hx_eq]
    have hlog_inv : -Real.log (((67536 / 10000 : ℝ) + 1) /
        ((67536 / 10000 : ℝ) + 1 - Real.log (67536 / 10000 : ℝ))) =
        Real.log (1 - Real.log (67536 / 10000 : ℝ) / ((67536 / 10000) + 1)) := by
      rw [← Real.log_inv, inv_div]; congr 1; field_simp
    linarith
  set lx := Real.log (67536 / 10000 : ℝ)
  have hmon : Real.log (1 - (191007571 / 100000000 : ℝ) / ((67536 / 10000 : ℝ) + 1)) <
      Real.log (1 - lx / ((67536 / 10000 : ℝ) + 1)) := by
    refine Real.log_lt_log (by norm_num) ?_
    have : lx / ((67536 / 10000 : ℝ) + 1) <
        (191007571 / 100000000 : ℝ) / ((67536 / 10000 : ℝ) + 1) :=
      div_lt_div_of_pos_right hhi (by norm_num)
    linarith
  obtain ⟨ht_lo, _⟩ := log_one_sub_cubic_bounds (t := -944143 / 193840000) (by norm_num)
  norm_num at ht_lo
  rw [show 1 - (191007571 / 100000000 : ℝ) / ((67536 / 10000 : ℝ) + 1) =
      (3 / 4) * (1 - (-944143 / 193840000)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_3_div_4] at hmon
  have hdiv_lo : (11937973 / 6250000 : ℝ) / (67536 / 10000) < lx / (67536 / 10000 : ℝ) :=
    div_lt_div_of_pos_right hlo (by norm_num)
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

private noncomputable def lowerGap (x : ℝ) : ℝ :=
  Real.log x / x - Real.log (1 + Real.log x / (x - 1))

private theorem hasDerivAt_lowerGap {x : ℝ} (hx : Real.exp 1 < x) :
    HasDerivAt lowerGap
      (-(stationaryAux (Real.log x) - 1) * (Real.log x - 1) ^ 2 /
        ((x - 1) * x ^ 2 * (x - 1 + Real.log x))) x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx1_pos : 0 < x - 1 := by linarith [Real.exp_one_gt_two]
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith [Real.exp_one_gt_two])
  have hden_pos : 0 < x - 1 + Real.log x := by positivity
  have h1pq_pos : 0 < 1 + Real.log x / (x - 1) := by positivity
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log t / t) ((x⁻¹ * x - Real.log x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_log hx_ne).div (hasDerivAt_id' x) hx_ne
  have hd_quot : HasDerivAt (fun t : ℝ ↦ Real.log t / (t - 1))
      ((x⁻¹ * (x - 1) - Real.log x * (1 - 0)) / (x - 1) ^ 2) x :=
    (Real.hasDerivAt_log hx_ne).div ((hasDerivAt_id' x).sub (hasDerivAt_const x 1)) hx1_pos.ne'
  have hd_log := ((hasDerivAt_const x (1 : ℝ)).add hd_quot).log h1pq_pos.ne'
  have hd : HasDerivAt lowerGap
      ((x⁻¹ * x - Real.log x * 1) / x ^ 2 -
        (0 + (x⁻¹ * (x - 1) - Real.log x * (1 - 0)) / (x - 1) ^ 2) /
          (1 + Real.log x / (x - 1))) x :=
    hd1.sub hd_log
  refine hd.congr_deriv ?_
  rw [stationaryAux_def, Real.exp_log hx_pos]
  have hlog_sub_ne : Real.log x - 1 ≠ 0 := by
    have hgt : 1 < Real.log x := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
    linarith
  field_simp [hx_ne, hx1_pos.ne', hden_pos.ne', h1pq_pos.ne', hlog_sub_ne]
  ring

private theorem tendsto_lowerGap_atTop : Tendsto lowerGap atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / (x - 1)) atTop (𝓝 0) := by
    have hrat : Tendsto (fun x : ℝ ↦ x / (x - 1)) atTop (𝓝 1) := by
      have hz : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsub : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hz
      have hinv := hsub.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      field_simp [(by linarith : x ≠ 0), (by linarith : x - 1 ≠ 0)]
    have hmul : Tendsto (fun x : ℝ ↦ (Real.log x / x) * (x / (x - 1))) atTop (𝓝 0) := by
      simpa using tendsto_log_div_self_atTop.mul hrat
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    field_simp [(by linarith : x ≠ 0), (by linarith : x - 1 ≠ 0)]
  have h1p : Tendsto (fun x : ℝ ↦ 1 + Real.log x / (x - 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add h2
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h1p
  rw [Real.log_one] at hlog
  have hdiff := tendsto_log_div_self_atTop.sub hlog
  rw [sub_zero] at hdiff
  exact hdiff.congr fun _ ↦ rfl

private theorem lowerGap_80845_pos : 0 < lowerGap 8.0845 := by
  obtain ⟨hlo, hhi⟩ := log_80845_bounds
  have hx_eq : (8.0845 : ℝ) = 80845 / 10000 := by norm_num
  rw [lowerGap, hx_eq]
  set lx := Real.log (80845 / 10000 : ℝ)
  have hpos_arg : 0 < 1 + lx / ((80845 / 10000 : ℝ) - 1) := by
    have : 0 < lx / ((80845 / 10000 : ℝ) - 1) := div_pos (by linarith) (by norm_num)
    linarith
  have hmon : Real.log (1 + lx / ((80845 / 10000 : ℝ) - 1)) <
      Real.log (1 + (2089948651 / 1000000000 : ℝ) / ((80845 / 10000 : ℝ) - 1)) := by
    refine Real.log_lt_log hpos_arg ?_
    have : lx / ((80845 / 10000 : ℝ) - 1) <
        (2089948651 / 1000000000 : ℝ) / ((80845 / 10000 : ℝ) - 1) :=
      div_lt_div_of_pos_right hhi (by norm_num)
    linarith
  obtain ⟨_, ht_hi⟩ := log_one_sub_cubic_bounds (t := -106288651 / 9068160000) (by norm_num)
  norm_num at ht_hi
  rw [show 1 + (2089948651 / 1000000000 : ℝ) / ((80845 / 10000 : ℝ) - 1) =
      (32 / 25) * (1 - (-106288651 / 9068160000)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_32_div_25] at hmon
  have hdiv_lo : (1044974323 / 500000000 : ℝ) / (80845 / 10000) < lx / (80845 / 10000 : ℝ) :=
    div_lt_div_of_pos_right hlo (by norm_num)
  linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]

/-- For $x \ge 8.0845$, $1 + \frac{\ln x}{x - 1} < x^{1 / x}$. -/
theorem one_add_log_div_sub_one_lt_selfRoot {x : ℝ} (hx : 8.0845 ≤ x) :
    1 + Real.log x / (x - 1) < selfRoot x := by
  have he_lt_80 : Real.exp 1 < 8.0845 := by linarith [Real.exp_one_lt_three]
  have hx_gt_e : Real.exp 1 < x := he_lt_80.trans_le hx
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt_e
  have hx1_pos : 0 < x - 1 := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h1p_pos : 0 < 1 + Real.log x / (x - 1) := by positivity
  obtain ⟨y₀, hy₀_gt, hy₀_eq⟩ : ∃ y₀ > (1 : ℝ), stationaryAux y₀ = 1 := by
    have hl1 : 1 < Real.log 14.9063 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
    have hlt_log : Real.log 14.9063 < Real.log 14.9064 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc hlt_log.le
      (continuousOn_stationaryAux_Icc hl1)
      ⟨stationaryAux_log_149063_lt_one.le, one_lt_stationaryAux_log_149064.le⟩
    exact ⟨y₀, hl1.trans_le hy₀_mem.1, hy₀_eq⟩
  set x₀ := Real.exp y₀
  have hx₀_gt_e : Real.exp 1 < x₀ := Real.exp_lt_exp.mpr hy₀_gt
  have hlog_x₀ : Real.log x₀ = y₀ := Real.log_exp y₀
  have hgap_pos : 0 < lowerGap x := by
    have hanti_right : StrictAntiOn lowerGap (Ici x₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici x₀)
        (fun t ht ↦ (hasDerivAt_lowerGap (hx₀_gt_e.trans_le ht)).continuousAt.continuousWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have ht_gt_e : Real.exp 1 < t := hx₀_gt_e.trans ht
      have ht_pos : 0 < t := (Real.exp_pos 1).trans ht_gt_e
      rw [(hasDerivAt_lowerGap ht_gt_e).deriv]
      have hlog_lt : y₀ < Real.log t := by
        rw [← hlog_x₀]; exact Real.log_lt_log (Real.exp_pos y₀) ht
      have hK_gt : 1 < stationaryAux (Real.log t) := by
        rw [← hy₀_eq]
        exact strictMonoOn_stationaryAux_Ioi hy₀_gt (hy₀_gt.trans hlog_lt) hlog_lt
      have ht1 : 0 < t - 1 := by linarith [Real.exp_one_gt_two]
      have hl : 0 < Real.log t := by linarith
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith))) (by positivity)
    by_cases hx_ge : x₀ ≤ x
    · have hgt : lowerGap (x + 1) < lowerGap x :=
        hanti_right hx_ge (show x₀ ≤ x + 1 by linarith) (by linarith)
      have hge : 0 ≤ lowerGap (x + 1) := by
        refine le_of_tendsto tendsto_lowerGap_atTop ?_
        filter_upwards [eventually_ge_atTop (x + 1)] with w hw
        rcases eq_or_lt_of_le hw with rfl | hw_gt
        · exact le_rfl
        · exact (hanti_right (show x₀ ≤ x + 1 by linarith) (show x₀ ≤ w by linarith) hw_gt).le
      exact hge.trans_lt hgt
    · push Not at hx_ge
      have hmono_left : StrictMonoOn lowerGap (Icc 8.0845 x₀) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun _ ht ↦
            (hasDerivAt_lowerGap (he_lt_80.trans_le ht.1)).continuousAt.continuousWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have ht_gt_e : Real.exp 1 < t := he_lt_80.trans ht.1
        have ht_pos : 0 < t := (Real.exp_pos 1).trans ht_gt_e
        rw [(hasDerivAt_lowerGap ht_gt_e).deriv]
        have hlog_t_gt : 1 < Real.log t := by
          rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) ht_gt_e
        have hlog_lt : Real.log t < y₀ := by rw [← hlog_x₀]; exact Real.log_lt_log ht_pos ht.2
        have hK_lt : stationaryAux (Real.log t) < 1 := by
          rw [← hy₀_eq]; exact strictMonoOn_stationaryAux_Ioi hlog_t_gt hy₀_gt hlog_lt
        have ht1 : 0 < t - 1 := by linarith [Real.exp_one_gt_two]
        have hl : 0 < Real.log t := by linarith
        exact div_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) (by positivity)
      rcases eq_or_lt_of_le hx with rfl | hx_gt
      · exact lowerGap_80845_pos
      · exact lowerGap_80845_pos.trans
          (hmono_left ⟨le_rfl, hx.trans hx_ge.le⟩ ⟨hx, hx_ge.le⟩ hx_gt)
  rw [selfRoot_eq_exp_of_pos hx_pos, ← Real.exp_log h1p_pos, Real.exp_lt_exp]
  exact sub_pos.mp hgap_pos

/-- Sharpness witness for the lower bound on $x^{1/x}$: at $x = 8.0844$,
$8.0844^{1 / 8.0844} < 1 + \frac{\ln 8.0844}{8.0844 - 1}$. -/
theorem selfRoot_80844_lt_one_add_log_div_sub_one :
    selfRoot 8.0844 < 1 + Real.log 8.0844 / (8.0844 - 1) := by
  obtain ⟨hlo, hhi⟩ := log_80844_bounds
  have hx_eq : (8.0844 : ℝ) = 80844 / 10000 := by norm_num
  have hx_pos : (0 : ℝ) < 8.0844 := by norm_num
  have h1p_pos : (0 : ℝ) < 1 + Real.log 8.0844 / (8.0844 - 1) := by
    rw [hx_eq]
    have : 0 < Real.log (80844 / 10000 : ℝ) / ((80844 / 10000) - 1) :=
      div_pos (by linarith) (by norm_num)
    linarith
  rw [selfRoot_eq_exp_of_pos hx_pos, ← Real.exp_log h1p_pos, Real.exp_lt_exp]
  suffices Real.log (80844 / 10000 : ℝ) / (80844 / 10000) <
      Real.log (1 + Real.log (80844 / 10000 : ℝ) / ((80844 / 10000) - 1)) by rwa [hx_eq]
  set lx := Real.log (80844 / 10000 : ℝ)
  have hmon : Real.log (1 + (104496813 / 50000000 : ℝ) / ((80844 / 10000 : ℝ) - 1)) <
      Real.log (1 + lx / ((80844 / 10000 : ℝ) - 1)) := by
    refine Real.log_lt_log (by norm_num) ?_
    have : (104496813 / 50000000 : ℝ) / ((80844 / 10000 : ℝ) - 1) <
        lx / ((80844 / 10000 : ℝ) - 1) := div_lt_div_of_pos_right hlo (by norm_num)
    linarith
  obtain ⟨ht_lo, _⟩ := log_one_sub_cubic_bounds (t := -5315213 / 453401600) (by norm_num)
  norm_num at ht_lo
  rw [show 1 + (104496813 / 50000000 : ℝ) / ((80844 / 10000 : ℝ) - 1) =
      (32 / 25) * (1 - (-5315213 / 453401600)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_32_div_25] at hmon
  have hdiv_hi : lx / (80844 / 10000 : ℝ) < (208993629 / 100000000 : ℝ) / (80844 / 10000) :=
    div_lt_div_of_pos_right hhi (by norm_num)
  linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]

end Papers.arxiv_2106_02002
