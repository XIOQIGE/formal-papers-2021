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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2106_02002.RobbinsFunctions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymptotic Coefficient Functions Revisited

This module formalizes the asymptotic coefficient transform $a_F(x) = (F(x) - 1) x$ satisfying
$F(x) = 1 + a_F(x) / x$ and applies it to the Robbins factors $L(x)$ and $R(x)$ and the self-root
function $P(x) = x^{1/x}$, under standard Lean axioms.

We establish monotonicity, rational bounds, and limits at infinity for the exponential rational
family $F(x) = \exp(A / (B x^2 + C x))$, deduce strict monotonicity and asymptotic limits for
$a_L(x)$ and $a_R(x)$ on $((\ln \pi) / 2, \infty)$, prove numerical enclosures for $(\ln \pi) / 2$
and $R(1), R(10), R(100)$ together with explicit $1 + c / x$ upper and lower estimates for $R(x)$,
and prove strict monotonicity, bounds, and divergence of $a_P(x)$ on $[1, \infty)$.

## Main declarations

* `Papers.arxiv_2106_02002.asympCoeff`:
  the asymptotic coefficient $a_F(x) = (F(x) - 1) x$.
* `Papers.arxiv_2106_02002.hasDerivAt_asympCoeff_exp`,
  `Papers.arxiv_2106_02002.deriv_asympCoeff_exp`,
  `Papers.arxiv_2106_02002.hasDerivAt_log_mul_deriv_add_one_add`,
  `Papers.arxiv_2106_02002.deriv_log_mul_deriv_add_one_add`:
  derivative formulas for $a_{\exp \circ f}$ and $\ln(x f'(x) + 1) + f(x)$.
* `Papers.arxiv_2106_02002.strictAntiOn_asympCoeff_exp_rat`,
  `Papers.arxiv_2106_02002.asympCoeff_exp_rat_pos`,
  `Papers.arxiv_2106_02002.asympCoeff_exp_rat_bounds`,
  `Papers.arxiv_2106_02002.tendsto_asympCoeff_exp_rat_atTop`,
  `Papers.arxiv_2106_02002.one_div_sqrt_six_lt_log_pi_div_two`,
  `Papers.arxiv_2106_02002.one_add_div_mul_one_add_div`,
  `Papers.arxiv_2106_02002.pos_add_add_mul_div`,
  `Papers.arxiv_2106_02002.strictAntiOn_add_add_mul_div`:
  general analysis of $F(x) = \exp(A / (B x^2 + C x))$ and products $(1 + a(x)/x)(1 + b(x)/x)$.
* `Papers.arxiv_2106_02002.strictAntiOn_asympCoeff_robbinsLowerFactor`,
  `Papers.arxiv_2106_02002.tendsto_asympCoeff_robbinsLowerFactor_atTop`,
  `Papers.arxiv_2106_02002.strictAntiOn_asympCoeff_robbinsUpperFactor`,
  `Papers.arxiv_2106_02002.tendsto_asympCoeff_robbinsUpperFactor_atTop`:
  strict decrease on $((\ln \pi) / 2, \infty)$ and limit $(\ln \pi) / 2$ for $a_L(x)$ and $a_R(x)$.
* `Papers.arxiv_2106_02002.log_pi_div_two_bounds`,
  `Papers.arxiv_2106_02002.robbinsUpperFactor_one_bounds`,
  `Papers.arxiv_2106_02002.robbinsUpperFactor_ten_bounds`,
  `Papers.arxiv_2106_02002.robbinsUpperFactor_hundred_bounds`,
  `Papers.arxiv_2106_02002.one_add_log_pi_div_two_mul_lt_robbinsUpperFactor`,
  `Papers.arxiv_2106_02002.robbinsUpperFactor_lt_of_one_le`,
  `Papers.arxiv_2106_02002.robbinsUpperFactor_lt_of_ten_le`,
  `Papers.arxiv_2106_02002.robbinsUpperFactor_lt_of_hundred_le`:
  numerical enclosures and explicit $1 + c / x$ bounds on $R(x)$.
* `Papers.arxiv_2106_02002.div_add_one_sub_log_lt_selfRoot`,
  `Papers.arxiv_2106_02002.strictMonoOn_asympCoeff_selfRoot_Ici`,
  `Papers.arxiv_2106_02002.asympCoeff_selfRoot_bounds`,
  `Papers.arxiv_2106_02002.tendsto_asympCoeff_selfRoot_atTop`:
  monotonicity, bounds, and divergence of $a_P(x)$ on $[1, \infty)$.

## Source correspondence

* `main.tex` (`arXiv:2106.02002`), Section 2
  (``, lines 209–279):
  - Opening definitions (lines 210–211): `asympCoeff`, `eq_one_add_asympCoeff_div`,
    `differentiableOn_asympCoeff`.
  - ``: `hasDerivAt_asympCoeff_exp`, `deriv_asympCoeff_exp`.
  - ``, ``: `hasDerivAt_log_mul_deriv_add_one_add`,
    `deriv_log_mul_deriv_add_one_add`.
  - ``, ``, ``:
    `strictAntiOn_asympCoeff_exp_rat`, `asympCoeff_exp_rat_pos`, `asympCoeff_exp_rat_bounds`,
    `tendsto_asympCoeff_exp_rat_atTop`.
  - Concrete rational-exponent cases & product combination (lines 255–261):
    `strictAntiOn_asympCoeff_pi_rpow`, `tendsto_asympCoeff_pi_rpow_atTop`,
    `strictAntiOn_asympCoeff_exp_inv_twelve_mul_add_one`,
    `tendsto_asympCoeff_exp_inv_twelve_mul_add_one_atTop`,
    `strictAntiOn_asympCoeff_exp_inv_twelve_sq`, `tendsto_asympCoeff_exp_inv_twelve_sq_atTop`,
    `one_div_sqrt_six_lt_log_pi_div_two`, `one_add_div_mul_one_add_div`,
    `pos_add_add_mul_div`, `strictAntiOn_add_add_mul_div`.
  - ``: `strictAntiOn_asympCoeff_robbinsLowerFactor`,
    `tendsto_asympCoeff_robbinsLowerFactor_atTop`, `strictAntiOn_asympCoeff_robbinsUpperFactor`,
    `tendsto_asympCoeff_robbinsUpperFactor_atTop`.
  - Numerical enclosures & `` (lines 271–275):
    `log_pi_div_two_bounds`, `robbinsUpperFactor_one_bounds`, `robbinsUpperFactor_ten_bounds`,
    `robbinsUpperFactor_hundred_bounds`, `one_add_log_pi_div_two_mul_lt_robbinsUpperFactor`,
    `robbinsUpperFactor_lt_of_one_le`, `robbinsUpperFactor_lt_of_ten_le`,
    `robbinsUpperFactor_lt_of_hundred_le`.
  - Analysis of $a_P(x)$ (lines 278–279): `div_add_one_sub_log_lt_selfRoot`,
    `strictMonoOn_asympCoeff_selfRoot_Ici`, `asympCoeff_selfRoot_bounds`,
    `tendsto_asympCoeff_selfRoot_atTop`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Nat

namespace Papers.arxiv_2106_02002

/-! ### Core definitions -/

/-- The asymptotic coefficient function $a_F(x) = (F(x) - 1) x$ associated with
$F : \mathbb{R} \to \mathbb{R}$, satisfying $F(x) = 1 + a_F(x) / x$ for $x \ne 0$. -/
noncomputable def asympCoeff (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (F x - 1) * x

/-- Definitional unfolding of `asympCoeff`. -/
theorem asympCoeff_def (F : ℝ → ℝ) (x : ℝ) : asympCoeff F x = (F x - 1) * x := by
  rfl

@[simp, grind =]
theorem asympCoeff_zero (F : ℝ → ℝ) : asympCoeff F 0 = 0 := by simp [asympCoeff_def]

/-- Reconstruction identity $F(x) = 1 + a_F(x) / x$ for $x \ne 0$. -/
theorem eq_one_add_asympCoeff_div {F : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0) :
    F x = 1 + asympCoeff F x / x := by
  rw [asympCoeff_def]; field_simp [hx]; ring

/-- If $F$ is differentiable on $(a, \infty)$, then $a_F(x) = (F(x) - 1) x$ is differentiable on
$(a, \infty)$. -/
theorem differentiableOn_asympCoeff {F : ℝ → ℝ} {a : ℝ} (hF : DifferentiableOn ℝ F (Ioi a)) :
    DifferentiableOn ℝ (asympCoeff F) (Ioi a) := by
  rw [show asympCoeff F = fun x ↦ (F x - 1) * x from funext (asympCoeff_def F)]
  exact (hF.sub (differentiableOn_const 1)).mul differentiableOn_id

/-- Pointwise derivative of $a_F(x) = (F(x) - 1) x$: if $F$ has derivative $F'$ at $x$, then $a_F$
has derivative $F' x + F(x) - 1$ at $x$. -/
theorem hasDerivAt_asympCoeff {F : ℝ → ℝ} {F' x : ℝ} (hF : HasDerivAt F F' x) :
    HasDerivAt (asympCoeff F) (F' * x + F x - 1) x := by
  rw [show asympCoeff F = fun t ↦ (F t - 1) * t from funext (asympCoeff_def F)]
  refine ((hF.sub (hasDerivAt_const x 1)).mul (hasDerivAt_id' x)).congr_deriv ?_
  dsimp only [Pi.sub_apply]
  ring

private theorem lt_of_strictMonoOn_Ioi_tendsto {f : ℝ → ℝ} {a L x : ℝ}
    (hmono : StrictMonoOn f (Ioi a)) (htend : Tendsto f atTop (𝓝 L)) (hx : a < x) : f x < L := by
  have hx1 : a < x + 1 := by linarith
  refine (hmono hx hx1 (by linarith)).trans_le (ge_of_tendsto htend ?_)
  filter_upwards [eventually_ge_atTop (x + 1)] with w hw
  rcases eq_or_lt_of_le hw with rfl | hw_gt
  · exact le_rfl
  · exact (hmono hx1 (hx1.trans hw_gt) hw_gt).le

private theorem gt_of_strictAntiOn_Ioi_tendsto {f : ℝ → ℝ} {a L x : ℝ}
    (hanti : StrictAntiOn f (Ioi a)) (htend : Tendsto f atTop (𝓝 L)) (hx : a < x) : L < f x := by
  have hx1 : a < x + 1 := by linarith
  refine (le_of_tendsto htend ?_).trans_lt (hanti hx hx1 (by linarith))
  filter_upwards [eventually_ge_atTop (x + 1)] with w hw
  rcases eq_or_lt_of_le hw with rfl | hw_gt
  · exact le_rfl
  · exact (hanti hx1 (hx1.trans hw_gt) hw_gt).le

/-! ### Exponential and rational-exponent family -/

/-- Derivative of $a_F(x)$ when $F(x) = e^{f(x)}$: if $f$ has derivative $f'$ at $x$, then $a_F$
has derivative $(x f' + 1) e^{f(x)} - 1$ at $x$. -/
theorem hasDerivAt_asympCoeff_exp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (asympCoeff (fun t ↦ Real.exp (f t))) ((x * f' + 1) * Real.exp (f x) - 1) x := by
  refine (hasDerivAt_asympCoeff hf.exp).congr_deriv ?_; ring

/-- Formula for `deriv (asympCoeff (fun t ↦ Real.exp (f t))) x` when $f$ is differentiable at $x$:
$a_F'(x) = (x f'(x) + 1) e^{f(x)} - 1$. -/
theorem deriv_asympCoeff_exp {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (asympCoeff (fun t ↦ Real.exp (f t))) x =
      (x * deriv f x + 1) * Real.exp (f x) - 1 :=
  (hasDerivAt_asympCoeff_exp hf.hasDerivAt).deriv

/-- Derivative of $G(x) = \ln(x f'(x) + 1) + f(x)$ when $f$ and $f'$ are differentiable at $x$ and
$0 < x f'(x) + 1$: $G'(x) = \frac{x f''(x) + f'(x)(x f'(x) + 2)}{x f'(x) + 1}$. -/
theorem hasDerivAt_log_mul_deriv_add_one_add {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ (deriv f) x)
    (hpos : 0 < x * deriv f x + 1) :
    HasDerivAt (fun t ↦ Real.log (t * deriv f t + 1) + f t)
      ((x * deriv (deriv f) x + deriv f x * (x * deriv f x + 2)) / (x * deriv f x + 1)) x := by
  have hinner : HasDerivAt (fun t ↦ t * deriv f t + 1)
      (1 * deriv f x + x * deriv (deriv f) x + 0) x :=
    ((hasDerivAt_id' x).mul hf'.hasDerivAt).add (hasDerivAt_const x 1)
  refine ((hinner.log hpos.ne').add hf.hasDerivAt).congr_deriv ?_
  rw [div_add' _ _ _ hpos.ne']
  congr 1
  ring

/-- Formula for `deriv (fun t ↦ Real.log (t * deriv f t + 1) + f t) x` when $f$ and $f'$ are
differentiable at $x$ and $0 < x f'(x) + 1$. -/
theorem deriv_log_mul_deriv_add_one_add {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ (deriv f) x)
    (hpos : 0 < x * deriv f x + 1) :
    deriv (fun t ↦ Real.log (t * deriv f t + 1) + f t) x =
      (x * deriv (deriv f) x + deriv f x * (x * deriv f x + 2)) / (x * deriv f x + 1) :=
  (hasDerivAt_log_mul_deriv_add_one_add hf hf' hpos).deriv

private theorem quad_denom_pos {B C x : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C)
    (hx : 0 < x) : 0 < B * x ^ 2 + C * x := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · simp only [zero_mul, zero_add] at hBC ⊢; exact mul_pos hBC hx
  · exact add_pos_of_pos_of_nonneg (mul_pos hB_pos (sq_pos_of_pos hx)) (mul_nonneg hC hx.le)

private theorem linear_denom_pos {B C x : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C)
    (hx : 0 < x) : 0 < B * x + C := by
  have hq := quad_denom_pos hB hC hBC hx
  rw [show B * x ^ 2 + C * x = x * (B * x + C) by ring] at hq
  exact (mul_pos_iff_of_pos_left hx).mp hq

private theorem two_mul_linear_pos {B C x : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C)
    (hx : 0 < x) : 0 < 2 * B * x + C := by
  linarith [linear_denom_pos hB hC hBC hx, mul_nonneg hB hx.le]

private theorem hasDerivAt_rat_exp_arg {A B C x : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : 0 < B + C) (hx : 0 < x) :
    HasDerivAt (fun t ↦ A / (B * t ^ 2 + C * t))
      (-A * (2 * B * x + C) / (B * x ^ 2 + C * x) ^ 2) x := by
  have hq_pos := quad_denom_pos hB hC hBC hx
  have hpoly : HasDerivAt (fun t ↦ B * t ^ 2 + C * t) (B * (↑2 * x ^ (2 - 1)) + C * 1) x :=
    ((hasDerivAt_pow 2 x).const_mul B).add ((hasDerivAt_id' x).const_mul C)
  exact ((hasDerivAt_const x A).div hpoly hq_pos.ne').congr_deriv (by ring)

private theorem tendsto_rat_exp_arg_atTop {A B C : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hBC : 0 < B + C) :
    Tendsto (fun x : ℝ ↦ A / (B * x ^ 2 + C * x)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    ((tendsto_const_nhds (x := A)).div_atTop (tendsto_id.const_mul_atTop hBC))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg hA.le (quad_denom_pos hB hC hBC hx).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    refine div_le_div_of_nonneg_left hA.le (mul_pos hBC hx_pos) ?_
    simp only [id_eq]
    nlinarith [mul_le_mul_of_nonneg_left hx (mul_nonneg hB hx_pos.le)]

private theorem tendsto_rat_coeff_atTop {A B C : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hBC : 0 < B + C) :
    Tendsto (fun x : ℝ ↦ A * ((2 * B * x ^ 2 + C * x) / (B * x ^ 2 + C * x) ^ 2))
      atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ ↦ 2 * (A / (B * x ^ 2 + C * x))) atTop (𝓝 0) := by
    simpa using (tendsto_rat_exp_arg_atTop hA hB hC hBC).const_mul 2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hq := quad_denom_pos hB hC hBC hx
    have hnum : 0 ≤ 2 * B * x ^ 2 + C * x := by nlinarith [mul_nonneg hC hx.le]
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hq := quad_denom_pos hB hC hBC hx
    have hle : 2 * B * x ^ 2 + C * x ≤ 2 * (B * x ^ 2 + C * x) := by
      nlinarith [mul_nonneg hC hx.le]
    calc A * ((2 * B * x ^ 2 + C * x) / (B * x ^ 2 + C * x) ^ 2)
        ≤ A * ((2 * (B * x ^ 2 + C * x)) / (B * x ^ 2 + C * x) ^ 2) := by gcongr
      _ = 2 * (A / (B * x ^ 2 + C * x)) := by field_simp [hq.ne']

/-- For $f(x) = \frac{A}{B x^2 + C x}$ and $F(x) = e^{f(x)}$ with $A > 0$, $B \ge 0$, $C \ge 0$,
$B + C > 0$, and $a > 0$ such that $A \frac{2 B x^2 + C x}{(B x^2 + C x)^2} < 1$ for all $x > a$,
the asymptotic coefficient $a_F(x)$ is strictly decreasing on $(a, \infty)$. -/
theorem strictAntiOn_asympCoeff_exp_rat {A B C a : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hBC : 0 < B + C) (ha : 0 < a)
    (hcond : ∀ x > a, A * ((2 * B * x ^ 2 + C * x) / (B * x ^ 2 + C * x) ^ 2) < 1) :
    StrictAntiOn (asympCoeff (fun x ↦ Real.exp (A / (B * x ^ 2 + C * x)))) (Ioi a) := by
  let f : ℝ → ℝ := fun x ↦ A / (B * x ^ 2 + C * x)
  let G : ℝ → ℝ := fun x ↦ Real.log (x * deriv f x + 1) + f x
  have hf_deriv : ∀ x > 0, deriv f x = -A * (2 * B * x + C) / (B * x ^ 2 + C * x) ^ 2 :=
    fun x hx ↦ (hasDerivAt_rat_exp_arg hB hC hBC hx).deriv
  have hxf_eq : ∀ x > 0,
      x * deriv f x + 1 = 1 - A * ((2 * B * x ^ 2 + C * x) / (B * x ^ 2 + C * x) ^ 2) := by
    intro x hx; rw [hf_deriv x hx]; ring
  have hxf_pos : ∀ x > a, 0 < x * deriv f x + 1 := by
    intro x hx; rw [hxf_eq x (ha.trans hx)]; linarith [hcond x hx]
  have hG_deriv : ∀ x > a, HasDerivAt G
      ((A * (2 * B ^ 2 * x ^ 3 * (B * x ^ 2 + C * x) + x * A * (2 * B * x + C) ^ 2) /
        (B * x ^ 2 + C * x) ^ 4) / (x * deriv f x + 1)) x := by
    intro x hx
    have hx_pos : 0 < x := ha.trans hx
    have hq_pos := quad_denom_pos hB hC hBC hx_pos
    have hnum_d : HasDerivAt (fun t ↦ -A * (2 * B * t + C)) (-A * (2 * B * 1 + 0)) x :=
      (((hasDerivAt_id' x).const_mul (2 * B)).add (hasDerivAt_const x C)).const_mul (-A)
    have hden_d : HasDerivAt (fun t ↦ (B * t ^ 2 + C * t) ^ 2)
        (↑2 * (B * x ^ 2 + C * x) ^ (2 - 1) * (B * (↑2 * x ^ (2 - 1)) + C * 1)) x :=
      (((hasDerivAt_pow 2 x).const_mul B).add ((hasDerivAt_id' x).const_mul C)).pow 2
    have hdf'_exp := hnum_d.div hden_d (pow_ne_zero 2 hq_pos.ne')
    have hev : (fun t ↦ -A * (2 * B * t + C) / (B * t ^ 2 + C * t) ^ 2) =ᶠ[𝓝 x] deriv f := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with t ht; exact (hf_deriv t ht).symm
    have hdf' := hdf'_exp.congr_of_eventuallyEq hev.symm
    refine (hasDerivAt_log_mul_deriv_add_one_add
      (hasDerivAt_rat_exp_arg hB hC hBC hx_pos).differentiableAt hdf'.differentiableAt
      (hxf_pos x hx)).congr_deriv ?_
    congr 1
    rw [hdf'.deriv, hf_deriv x hx_pos]
    set q := B * x ^ 2 + C * x
    have hq_ne : q ≠ 0 := hq_pos.ne'
    simp only [Nat.reduceSub, pow_one]
    field_simp [hq_ne]
    dsimp only [q]
    ring
  have hG_mono : StrictMonoOn G (Ioi a) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi a)
      (fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    have ht_pos : 0 < t := ha.trans ht
    rw [(hG_deriv t ht).deriv]
    have hq_t := quad_denom_pos hB hC hBC ht_pos
    have hlin_t := two_mul_linear_pos hB hC hBC ht_pos
    have hden_t := hxf_pos t ht
    positivity
  have hG_tendsto : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ 1 - A * ((2 * B * x ^ 2 + C * x) / (B * x ^ 2 + C * x) ^ 2))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_rat_coeff_atTop hA hB hC hBC)
    have h1' : Tendsto (fun x ↦ x * deriv f x + 1) atTop (𝓝 1) :=
      h1.congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact (hxf_eq x hx).symm)
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h1'
    rw [Real.log_one] at hlog
    simpa using hlog.add (tendsto_rat_exp_arg_atTop hA hB hC hBC)
  have hF_deriv : ∀ x > a, HasDerivAt (asympCoeff (fun t ↦ Real.exp (f t)))
      ((x * deriv f x + 1) * Real.exp (f x) - 1) x := fun x hx ↦
    hasDerivAt_asympCoeff_exp
      (hasDerivAt_rat_exp_arg hB hC hBC (ha.trans hx)).differentiableAt.hasDerivAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi a)
    (fun x hx ↦ (hF_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hF_deriv x hx).deriv]
  have hexp_eq : (x * deriv f x + 1) * Real.exp (f x) = Real.exp (G x) := by
    rw [show G x = Real.log (x * deriv f x + 1) + f x from rfl, Real.exp_add,
      Real.exp_log (hxf_pos x hx)]
  rw [hexp_eq]
  linarith [Real.exp_lt_one_iff.mpr (lt_of_strictMonoOn_Ioi_tendsto hG_mono hG_tendsto hx)]

/-- For $A > 0$, $B \ge 0$, $C \ge 0$, $B + C > 0$, and $x > 0$, the asymptotic coefficient of
$F(x) = \exp(A / (B x^2 + C x))$ is strictly positive. -/
theorem asympCoeff_exp_rat_pos {A B C x : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : 0 < B + C) (hx : 0 < x) :
    0 < asympCoeff (fun t ↦ Real.exp (A / (B * t ^ 2 + C * t))) x := by
  rw [asympCoeff_def]
  exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hA (quad_denom_pos hB hC hBC hx))))
    hx

/-- Rational lower and upper bounds on $a_F(x)$ for $F(x) = \exp(A / (B x^2 + C x))$ when
$x > a > 0$ satisfies $A \frac{2 B x^2 + C x}{(B x^2 + C x)^2} < 1$:
$\frac{A}{B x + C} < a_F(x) < \frac{A}{B x + C - A / x}$. -/
theorem asympCoeff_exp_rat_bounds {A B C a x : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : 0 < B + C) (ha : 0 < a)
    (hcond : ∀ t > a, A * ((2 * B * t ^ 2 + C * t) / (B * t ^ 2 + C * t) ^ 2) < 1)
    (hx : a < x) :
    A / (B * x + C) < asympCoeff (fun t ↦ Real.exp (A / (B * t ^ 2 + C * t))) x ∧
      asympCoeff (fun t ↦ Real.exp (A / (B * t ^ 2 + C * t))) x <
        A / (B * x + C - A / x) := by
  have hx_pos : 0 < x := ha.trans hx
  have hq_pos := quad_denom_pos hB hC hBC hx_pos
  have hlin_pos := linear_denom_pos hB hC hBC hx_pos
  have hle_num : B * x ^ 2 + C * x ≤ 2 * B * x ^ 2 + C * x := by
    nlinarith [mul_nonneg hB (sq_nonneg x)]
  have hfrac_lt_one : A / (B * x ^ 2 + C * x) < 1 := by
    have h1 : A / (B * x ^ 2 + C * x) ≤
        A * ((2 * B * x ^ 2 + C * x) / (B * x ^ 2 + C * x) ^ 2) := by
      rw [show A / (B * x ^ 2 + C * x) =
        A * ((B * x ^ 2 + C * x) / (B * x ^ 2 + C * x) ^ 2) by field_simp [hq_pos.ne']]
      gcongr
    exact h1.trans_lt (hcond x hx)
  set c := (B * x ^ 2 + C * x) / A
  have hA_lt_q : A < B * x ^ 2 + C * x := (div_lt_one hq_pos).mp hfrac_lt_one
  have hc_gt_one : 1 < c := (lt_div_iff₀ hA).mpr (by linarith)
  have hlog_lt_c : Real.log (Real.exp 1) < c := by rwa [Real.log_exp]
  obtain ⟨hlo, hhi⟩ := rpow_inv_one_add_bounds_of_log_lt (by linarith [Real.exp_one_gt_two])
    hlog_lt_c
  rw [Real.log_exp, ← Real.exp_mul, one_mul, show 1 / c = A / (B * x ^ 2 + C * x) by
    dsimp only [c]; field_simp [hA.ne', hq_pos.ne']] at hlo hhi
  have hden2_pos : 0 < B * x + C - A / x := by
    rw [show B * x + C - A / x = (B * x ^ 2 + C * x - A) / x by field_simp [hx_pos.ne']]
    exact div_pos (by linarith) hx_pos
  rw [asympCoeff_def]
  constructor
  · refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right (sub_lt_sub_right hlo 1) hx_pos)
    field_simp [hx_pos.ne', hA.ne', hlin_pos.ne', hq_pos.ne']; ring
  · refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right (sub_lt_sub_right hhi 1) hx_pos) ?_
    dsimp only [c]
    have hc1_ne : (B * x ^ 2 + C * x) / A - 1 ≠ 0 := (sub_pos.mpr hc_gt_one).ne'
    field_simp [hx_pos.ne', hA.ne', hden2_pos.ne', hc1_ne]; ring

/-- Asymptotic limit of $a_F(x)$ for $F(x) = \exp(A / (B x^2 + C x))$ with $A > 0$, $B \ge 0$,
$C \ge 0$, and $B + C > 0$: $\lim_{x \to \infty} a_F(x)$ equals $A / C$ if $B = 0$, and $0$
otherwise. -/
theorem tendsto_asympCoeff_exp_rat_atTop {A B C : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hBC : 0 < B + C) :
    Tendsto (asympCoeff (fun x ↦ Real.exp (A / (B * x ^ 2 + C * x))))
      atTop (𝓝 (if B = 0 then A / C else 0)) := by
  have hev_cond : ∀ᶠ x in atTop,
      A * ((2 * B * x ^ 2 + C * x) / (B * x ^ 2 + C * x) ^ 2) < 1 :=
    (tendsto_rat_coeff_atTop hA hB hC hBC).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev_cond
  set a := max 1 M
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hcond : ∀ x > a, A * ((2 * B * x ^ 2 + C * x) / (B * x ^ 2 + C * x) ^ 2) < 1 :=
    fun x hx ↦ hM x ((le_max_right 1 M).trans hx.le)
  have hinv : Tendsto (fun x : ℝ ↦ A / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  by_cases hB0 : B = 0
  · subst hB0
    simp only [↓reduceIte, zero_mul, zero_add] at hBC ⊢
    have hhi : Tendsto (fun x : ℝ ↦ A / (C - A / x)) atTop (𝓝 (A / C)) :=
      tendsto_const_nhds.div (by simpa using tendsto_const_nhds.sub hinv) hBC.ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop a] with x hx
      simpa using (asympCoeff_exp_rat_bounds hA le_rfl hC (by linarith) ha_pos hcond hx).1.le
    · filter_upwards [eventually_gt_atTop a] with x hx
      simpa using (asympCoeff_exp_rat_bounds hA le_rfl hC (by linarith) ha_pos hcond hx).2.le
  · simp only [hB0, ↓reduceIte]
    have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hlin_top : Tendsto (fun x : ℝ ↦ B * x + C) atTop atTop :=
      (tendsto_id.const_mul_atTop hB_pos).atTop_add tendsto_const_nhds
    have hden : Tendsto (fun x : ℝ ↦ B * x + C - A / x) atTop atTop := by
      rw [show (fun x : ℝ ↦ B * x + C - A / x) = fun x ↦ (B * x + C) + -(A / x) by ext; ring]
      exact hlin_top.atTop_add hinv.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_const_nhds (x := A)).div_atTop hlin_top)
      ((tendsto_const_nhds (x := A)).div_atTop hden) ?_ ?_
    · filter_upwards [eventually_gt_atTop a] with x hx
      exact (asympCoeff_exp_rat_bounds hA hB hC hBC ha_pos hcond hx).1.le
    · filter_upwards [eventually_gt_atTop a] with x hx
      exact (asympCoeff_exp_rat_bounds hA hB hC hBC ha_pos hcond hx).2.le

/-! ### Three concrete rational-exponent cases and product combination -/

private theorem log_pi_pos : 0 < Real.log Real.pi :=
  Real.log_pos (by linarith [Real.pi_gt_three])

private theorem pi_rpow_eq_exp_rat (x : ℝ) :
    Real.pi ^ (1 / (2 * x)) = Real.exp (Real.log Real.pi / (0 * x ^ 2 + 2 * x)) := by
  rw [Real.rpow_def_of_pos Real.pi_pos, zero_mul, zero_add, mul_one_div]

/-- For $F(x) = \pi^{1 / (2x)}$, the asymptotic coefficient $a_F(x)$ is strictly decreasing on
$((\ln \pi) / 2, \infty)$. -/
theorem strictAntiOn_asympCoeff_pi_rpow :
    StrictAntiOn (asympCoeff (fun x ↦ Real.pi ^ (1 / (2 * x))))
      (Ioi (Real.log Real.pi / 2)) := by
  rw [show (fun x ↦ Real.pi ^ (1 / (2 * x))) =
    fun x ↦ Real.exp (Real.log Real.pi / (0 * x ^ 2 + 2 * x)) from funext pi_rpow_eq_exp_rat]
  refine strictAntiOn_asympCoeff_exp_rat log_pi_pos le_rfl (by norm_num) (by norm_num)
    (div_pos log_pi_pos zero_lt_two) fun x hx ↦ ?_
  have hx_pos : 0 < x := (div_pos log_pi_pos zero_lt_two).trans hx
  rw [show Real.log Real.pi * ((2 * 0 * x ^ 2 + 2 * x) / (0 * x ^ 2 + 2 * x) ^ 2) =
    (Real.log Real.pi / 2) / x by field_simp [hx_pos.ne']; ring]
  exact (div_lt_one hx_pos).mpr hx

/-- For $F(x) = \pi^{1 / (2x)}$, $\lim_{x \to \infty} a_F(x) = (\ln \pi) / 2$. -/
theorem tendsto_asympCoeff_pi_rpow_atTop :
    Tendsto (asympCoeff (fun x ↦ Real.pi ^ (1 / (2 * x))))
      atTop (𝓝 (Real.log Real.pi / 2)) := by
  rw [show (fun x ↦ Real.pi ^ (1 / (2 * x))) =
    fun x ↦ Real.exp (Real.log Real.pi / (0 * x ^ 2 + 2 * x)) from funext pi_rpow_eq_exp_rat]
  simpa using tendsto_asympCoeff_exp_rat_atTop (A := Real.log Real.pi) (B := 0) (C := 2)
    log_pi_pos le_rfl (by norm_num) (by norm_num)

private theorem one_lt_six_sq_of_inv_sqrt_six_lt {x : ℝ} (hx : 1 / Real.sqrt 6 < x) :
    1 < 6 * x ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : 1 ^ 2 < (x * Real.sqrt 6) ^ 2 :=
    pow_lt_pow_left₀ ((div_lt_iff₀ hsqrt_pos).mp hx) zero_le_one (by decide)
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  linarith

/-- For $F(x) = e^{1 / ((12x + 1)x)}$, the asymptotic coefficient $a_F(x)$ is strictly decreasing
on $(1 / \sqrt{6}, \infty)$. -/
theorem strictAntiOn_asympCoeff_exp_inv_twelve_mul_add_one :
    StrictAntiOn (asympCoeff (fun x ↦ Real.exp (1 / ((12 * x + 1) * x))))
      (Ioi (1 / Real.sqrt 6)) := by
  rw [show (fun x : ℝ ↦ Real.exp (1 / ((12 * x + 1) * x))) =
    fun x ↦ Real.exp (1 / (12 * x ^ 2 + 1 * x)) by ext x; congr 2; ring]
  have ha_pos : 0 < 1 / Real.sqrt 6 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  refine strictAntiOn_asympCoeff_exp_rat zero_lt_one (by norm_num) zero_le_one (by norm_num)
    ha_pos fun x hx ↦ ?_
  have hx_pos : 0 < x := ha_pos.trans hx
  have hsub_pos : 0 < 6 * x ^ 2 - 1 := sub_pos.mpr (one_lt_six_sq_of_inv_sqrt_six_lt hx)
  rw [one_mul, div_lt_one (by positivity)]
  have hdiff : (12 * x ^ 2 + 1 * x) ^ 2 - (2 * 12 * x ^ 2 + 1 * x) =
      24 * x ^ 2 * (6 * x ^ 2 - 1) + 4 * x * (6 * x ^ 2 - 1) + x ^ 2 + 3 * x := by ring
  have hpos : 0 < 24 * x ^ 2 * (6 * x ^ 2 - 1) + 4 * x * (6 * x ^ 2 - 1) + x ^ 2 + 3 * x := by
    positivity
  linarith

/-- For $F(x) = e^{1 / ((12x + 1)x)}$, $\lim_{x \to \infty} a_F(x) = 0$. -/
theorem tendsto_asympCoeff_exp_inv_twelve_mul_add_one_atTop :
    Tendsto (asympCoeff (fun x ↦ Real.exp (1 / ((12 * x + 1) * x)))) atTop (𝓝 0) := by
  rw [show (fun x : ℝ ↦ Real.exp (1 / ((12 * x + 1) * x))) =
    fun x ↦ Real.exp (1 / (12 * x ^ 2 + 1 * x)) by ext x; congr 2; ring]
  simpa using tendsto_asympCoeff_exp_rat_atTop (A := 1) (B := 12) (C := 1)
    zero_lt_one (by norm_num) zero_le_one (by norm_num)

/-- For $F(x) = e^{1 / (12 x^2)}$, the asymptotic coefficient $a_F(x)$ is strictly decreasing on
$(1 / \sqrt{6}, \infty)$. -/
theorem strictAntiOn_asympCoeff_exp_inv_twelve_sq :
    StrictAntiOn (asympCoeff (fun x ↦ Real.exp (1 / (12 * x ^ 2))))
      (Ioi (1 / Real.sqrt 6)) := by
  rw [show (fun x : ℝ ↦ Real.exp (1 / (12 * x ^ 2))) =
    fun x ↦ Real.exp (1 / (12 * x ^ 2 + 0 * x)) by ext x; simp]
  have ha_pos : 0 < 1 / Real.sqrt 6 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  refine strictAntiOn_asympCoeff_exp_rat zero_lt_one (by norm_num) le_rfl (by norm_num)
    ha_pos fun x hx ↦ ?_
  have hx_pos : 0 < x := ha_pos.trans hx
  have h6 : 1 < 6 * x ^ 2 := one_lt_six_sq_of_inv_sqrt_six_lt hx
  rw [one_mul, zero_mul, add_zero, div_lt_one (by positivity)]
  nlinarith

/-- For $F(x) = e^{1 / (12 x^2)}$, $\lim_{x \to \infty} a_F(x) = 0$. -/
theorem tendsto_asympCoeff_exp_inv_twelve_sq_atTop :
    Tendsto (asympCoeff (fun x ↦ Real.exp (1 / (12 * x ^ 2)))) atTop (𝓝 0) := by
  rw [show (fun x : ℝ ↦ Real.exp (1 / (12 * x ^ 2))) =
    fun x ↦ Real.exp (1 / (12 * x ^ 2 + 0 * x)) by ext x; simp]
  simpa using tendsto_asympCoeff_exp_rat_atTop (A := 1) (B := 12) (C := 0)
    zero_lt_one (by norm_num) le_rfl (by norm_num)

/-- Comparison of thresholds $1 / \sqrt{6} < (\ln \pi) / 2$. -/
theorem one_div_sqrt_six_lt_log_pi_div_two :
    1 / Real.sqrt 6 < Real.log Real.pi / 2 := by
  have hsqrt_gt_two : 2 < Real.sqrt 6 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hleft : 1 / Real.sqrt 6 < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hsqrt_gt_two
  have hlog_gt_one : 1 < Real.log Real.pi := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three, Real.pi_gt_three])
  linarith

/-- Product expansion $(1 + a(x) / x)(1 + b(x) / x) = 1 + c(x) / x$ for $x > a \ge 0$, where
$c(x) = a(x) + b(x) + a(x) b(x) / x$. -/
theorem one_add_div_mul_one_add_div {a_fn b_fn : ℝ → ℝ} {a x : ℝ} (ha : 0 ≤ a) (hx : a < x) :
    (1 + a_fn x / x) * (1 + b_fn x / x) =
      1 + (a_fn x + b_fn x + a_fn x * b_fn x / x) / x := by
  have hx_ne : x ≠ 0 := (ha.trans_lt hx).ne'
  field_simp [hx_ne]; ring

/-- If $a(x)$ and $b(x)$ are positive on $(a, \infty)$ with $a \ge 0$, then
$c(x) = a(x) + b(x) + a(x) b(x) / x$ is positive on $(a, \infty)$. -/
theorem pos_add_add_mul_div {a_fn b_fn : ℝ → ℝ} {a x : ℝ} (ha : 0 ≤ a)
    (ha_pos : ∀ t > a, 0 < a_fn t) (hb_pos : ∀ t > a, 0 < b_fn t) (hx : a < x) :
    0 < a_fn x + b_fn x + a_fn x * b_fn x / x := by
  have hx_pos : 0 < x := ha.trans_lt hx
  have hax := ha_pos x hx
  have hbx := hb_pos x hx
  positivity

/-- If $a(x)$ and $b(x)$ are positive and strictly decreasing on $(a, \infty)$ with $a \ge 0$,
then $c(x) = a(x) + b(x) + a(x) b(x) / x$ is strictly decreasing on $(a, \infty)$. -/
theorem strictAntiOn_add_add_mul_div {a_fn b_fn : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (ha_pos : ∀ t > a, 0 < a_fn t) (hb_pos : ∀ t > a, 0 < b_fn t)
    (ha_anti : StrictAntiOn a_fn (Ioi a)) (hb_anti : StrictAntiOn b_fn (Ioi a)) :
    StrictAntiOn (fun x ↦ a_fn x + b_fn x + a_fn x * b_fn x / x) (Ioi a) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  have hx_pos : 0 < x := ha.trans_lt hx
  have hy_pos : 0 < y := ha.trans_lt hy
  have ha_lt := ha_anti hx hy hxy
  have hb_lt := hb_anti hx hy hxy
  have hprod_lt := mul_lt_mul'' ha_lt hb_lt (ha_pos y hy).le (hb_pos y hy).le
  have hdiv_lt : a_fn y * b_fn y / y < a_fn x * b_fn x / x :=
    (div_lt_div_of_pos_right hprod_lt hy_pos).trans
      (div_lt_div_of_pos_left (mul_pos (ha_pos x hx) (hb_pos x hx)) hx_pos hxy)
  linarith

private theorem asympCoeff_mul_eq {F G : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0) :
    asympCoeff (fun t ↦ F t * G t) x =
      asympCoeff F x + asympCoeff G x + asympCoeff F x * asympCoeff G x / x := by
  rw [asympCoeff_def, asympCoeff_def, asympCoeff_def]; field_simp [hx]; ring

private theorem strictAntiOn_asympCoeff_mul {F G : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hF_pos : ∀ t > a, 0 < asympCoeff F t) (hG_pos : ∀ t > a, 0 < asympCoeff G t)
    (hF_anti : StrictAntiOn (asympCoeff F) (Ioi a))
    (hG_anti : StrictAntiOn (asympCoeff G) (Ioi a)) :
    StrictAntiOn (asympCoeff (fun t ↦ F t * G t)) (Ioi a) :=
  (strictAntiOn_add_add_mul_div ha hF_pos hG_pos hF_anti hG_anti).congr fun _ hx ↦
    (asympCoeff_mul_eq (ha.trans_lt hx).ne').symm

private theorem tendsto_asympCoeff_mul_atTop {F G : ℝ → ℝ} {L₁ L₂ : ℝ}
    (hF : Tendsto (asympCoeff F) atTop (𝓝 L₁))
    (hG : Tendsto (asympCoeff G) atTop (𝓝 L₂)) :
    Tendsto (asympCoeff (fun t ↦ F t * G t)) atTop (𝓝 (L₁ + L₂)) := by
  have hinv : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hprod : Tendsto (fun x ↦ asympCoeff F x * asympCoeff G x * (1 / x)) atTop (𝓝 0) := by
    simpa using (hF.mul hG).mul hinv
  have hsum : Tendsto
      (fun x ↦ asympCoeff F x + asympCoeff G x + asympCoeff F x * asympCoeff G x / x)
      atTop (𝓝 (L₁ + L₂)) := by
    rw [show L₁ + L₂ = (L₁ + L₂) + 0 by ring]
    exact (hF.add hG).add (hprod.congr fun _ ↦ by ring)
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (asympCoeff_mul_eq hx.ne').symm

/-! ### Asymptotic coefficients of $L(x)$ and $R(x)$, numerical bounds, and estimates on $R(x)$ -/

/-- Positivity of $a_L(x) = (L(x) - 1) x$ for $x > 0$. -/
theorem asympCoeff_robbinsLowerFactor_pos {x : ℝ} (hx : 0 < x) :
    0 < asympCoeff robbinsLowerFactor x := by
  rw [asympCoeff_def]; exact mul_pos (sub_pos.mpr (one_lt_robbinsLowerFactor hx)) hx

/-- Positivity of $a_R(x) = (R(x) - 1) x$ for $x > 0$. -/
theorem asympCoeff_robbinsUpperFactor_pos {x : ℝ} (hx : 0 < x) :
    0 < asympCoeff robbinsUpperFactor x := by
  rw [asympCoeff_def]
  exact mul_pos (sub_pos.mpr
    ((one_lt_robbinsLowerFactor hx).trans (robbinsLowerFactor_lt_robbinsUpperFactor hx))) hx

private theorem asympCoeff_pi_rpow_pos {x : ℝ} (hx : 0 < x) :
    0 < asympCoeff (fun t ↦ Real.pi ^ (1 / (2 * t))) x := by
  rw [show (fun t ↦ Real.pi ^ (1 / (2 * t))) =
    fun t ↦ Real.exp (Real.log Real.pi / (0 * t ^ 2 + 2 * t)) from funext pi_rpow_eq_exp_rat]
  exact asympCoeff_exp_rat_pos log_pi_pos le_rfl (by norm_num) (by norm_num) hx

/-- The asymptotic coefficient $a_L(x)$ of $L(x)$ is strictly decreasing on
$((\ln \pi) / 2, \infty)$. -/
theorem strictAntiOn_asympCoeff_robbinsLowerFactor :
    StrictAntiOn (asympCoeff robbinsLowerFactor) (Ioi (Real.log Real.pi / 2)) := by
  have ha_pos : 0 < Real.log Real.pi / 2 := div_pos log_pi_pos zero_lt_two
  rw [show robbinsLowerFactor =
    fun t ↦ Real.pi ^ (1 / (2 * t)) * Real.exp (1 / ((12 * t + 1) * t)) from
      funext robbinsLowerFactor_def]
  refine strictAntiOn_asympCoeff_mul ha_pos.le
    (fun _ ht ↦ asympCoeff_pi_rpow_pos (ha_pos.trans ht)) (fun t ht ↦ ?_)
    strictAntiOn_asympCoeff_pi_rpow
    (strictAntiOn_asympCoeff_exp_inv_twelve_mul_add_one.mono
      (Ioi_subset_Ioi one_div_sqrt_six_lt_log_pi_div_two.le))
  rw [show (fun s : ℝ ↦ Real.exp (1 / ((12 * s + 1) * s))) =
    fun s ↦ Real.exp (1 / (12 * s ^ 2 + 1 * s)) by ext s; congr 2; ring]
  exact asympCoeff_exp_rat_pos zero_lt_one (by norm_num) zero_le_one (by norm_num)
    (ha_pos.trans ht)

/-- Asymptotic limit $\lim_{x \to \infty} a_L(x) = (\ln \pi) / 2$. -/
theorem tendsto_asympCoeff_robbinsLowerFactor_atTop :
    Tendsto (asympCoeff robbinsLowerFactor) atTop (𝓝 (Real.log Real.pi / 2)) := by
  rw [show robbinsLowerFactor =
    fun x ↦ Real.pi ^ (1 / (2 * x)) * Real.exp (1 / ((12 * x + 1) * x)) from
      funext robbinsLowerFactor_def,
    show Real.log Real.pi / 2 = Real.log Real.pi / 2 + 0 by ring]
  exact tendsto_asympCoeff_mul_atTop tendsto_asympCoeff_pi_rpow_atTop
    tendsto_asympCoeff_exp_inv_twelve_mul_add_one_atTop

/-- The asymptotic coefficient $a_R(x)$ of $R(x)$ is strictly decreasing on
$((\ln \pi) / 2, \infty)$. -/
theorem strictAntiOn_asympCoeff_robbinsUpperFactor :
    StrictAntiOn (asympCoeff robbinsUpperFactor) (Ioi (Real.log Real.pi / 2)) := by
  have ha_pos : 0 < Real.log Real.pi / 2 := div_pos log_pi_pos zero_lt_two
  rw [show robbinsUpperFactor =
    fun t ↦ Real.pi ^ (1 / (2 * t)) * Real.exp (1 / (12 * t ^ 2)) from
      funext robbinsUpperFactor_def]
  refine strictAntiOn_asympCoeff_mul ha_pos.le
    (fun _ ht ↦ asympCoeff_pi_rpow_pos (ha_pos.trans ht)) (fun t ht ↦ ?_)
    strictAntiOn_asympCoeff_pi_rpow
    (strictAntiOn_asympCoeff_exp_inv_twelve_sq.mono
      (Ioi_subset_Ioi one_div_sqrt_six_lt_log_pi_div_two.le))
  rw [show (fun s : ℝ ↦ Real.exp (1 / (12 * s ^ 2))) =
    fun s ↦ Real.exp (1 / (12 * s ^ 2 + 0 * s)) by ext s; simp]
  exact asympCoeff_exp_rat_pos zero_lt_one (by norm_num) le_rfl (by norm_num) (ha_pos.trans ht)

/-- Asymptotic limit $\lim_{x \to \infty} a_R(x) = (\ln \pi) / 2$. -/
theorem tendsto_asympCoeff_robbinsUpperFactor_atTop :
    Tendsto (asympCoeff robbinsUpperFactor) atTop (𝓝 (Real.log Real.pi / 2)) := by
  rw [show robbinsUpperFactor =
    fun x ↦ Real.pi ^ (1 / (2 * x)) * Real.exp (1 / (12 * x ^ 2)) from
      funext robbinsUpperFactor_def,
    show Real.log Real.pi / 2 = Real.log Real.pi / 2 + 0 by ring]
  exact tendsto_asympCoeff_mul_atTop tendsto_asympCoeff_pi_rpow_atTop
    tendsto_asympCoeff_exp_inv_twelve_sq_atTop

private theorem log_two_bounds_10 :
    (287209 / 414355 - 1 / 10000000000 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ 287209 / 414355 + 1 / 10000000000 := by
  have h := abs_le.mp Real.log_two_near_10; norm_num at h; exact ⟨by linarith, by linarith⟩

private theorem log_five_bounds_10 :
    (160943791233 / 100000000000 : ℝ) ≤ Real.log 5 ∧
      Real.log 5 ≤ 160943791253 / 100000000000 := by
  have h := abs_le.mp Real.log_five_near_10; norm_num at h; exact ⟨by linarith, by linarith⟩

private theorem log_one_sub_quartic_bounds {t : ℝ} (ht : |t| < 1) :
    -(t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4) - |t| ^ 5 / (1 - |t|) ≤ Real.log (1 - t) ∧
      Real.log (1 - t) ≤ -(t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4) + |t| ^ 5 / (1 - |t|) := by
  have h := Real.abs_log_sub_add_sum_range_le ht 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h; norm_num at h1 h2; exact ⟨by linarith, by linarith⟩

private theorem exp_quintic_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 100 ≤ Real.exp x ∧
      Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have habs : |x| = x := abs_of_nonneg hx0
  have h := Real.exp_bound (by rwa [habs]) (n := 5) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, habs] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h; norm_num at h1 h2; exact ⟨by linarith, by linarith⟩

private theorem exp_nonic_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
        x ^ 7 / 5040 + x ^ 8 / 40320 - x ^ 9 * (5 / 1632960) ≤ Real.exp x ∧
      Real.exp x ≤
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
          x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 * (5 / 1632960) := by
  have habs : |x| = x := abs_of_nonneg hx0
  have h := Real.exp_bound (by rwa [habs]) (n := 9) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, habs] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h; norm_num at h1 h2; exact ⟨by linarith, by linarith⟩

private theorem log_25_div_8 : Real.log (25 / 8 : ℝ) = 2 * Real.log 5 - 3 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num,
    show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
  norm_num

private theorem log_pi_tight_bounds :
    (114472967 / 100000000 : ℝ) < Real.log Real.pi ∧
      Real.log Real.pi < 114473 / 100000 := by
  obtain ⟨hl2_lo, hl2_hi⟩ := log_two_bounds_10
  obtain ⟨hl5_lo, hl5_hi⟩ := log_five_bounds_10
  have hpi_lo : Real.log (3141592 / 1000000 : ℝ) < Real.log Real.pi :=
    Real.log_lt_log (by norm_num) (by linarith [Real.pi_gt_d6])
  have hpi_hi : Real.log Real.pi < Real.log (3141593 / 1000000 : ℝ) :=
    Real.log_lt_log Real.pi_pos (by linarith [Real.pi_lt_d6])
  obtain ⟨ht_lo, _⟩ := log_one_sub_quartic_bounds (t := -2074 / 390625) (by norm_num)
  obtain ⟨_, ht_hi⟩ := log_one_sub_quartic_bounds (t := -16593 / 3125000) (by norm_num)
  norm_num at ht_lo ht_hi
  rw [show (3141592 / 1000000 : ℝ) = (25 / 8) * (1 - (-2074 / 390625)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_25_div_8] at hpi_lo
  rw [show (3141593 / 1000000 : ℝ) = (25 / 8) * (1 - (-16593 / 3125000)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), log_25_div_8] at hpi_hi
  exact ⟨by linarith, by linarith⟩

/-- Numerical enclosure $0.5723 < (\ln \pi) / 2 < 0.5724$. -/
theorem log_pi_div_two_bounds :
    0.5723 < Real.log Real.pi / 2 ∧ Real.log Real.pi / 2 < 0.5724 := by
  obtain ⟨hlo, hhi⟩ := log_pi_tight_bounds; exact ⟨by linarith, by linarith⟩

private theorem robbinsUpperFactor_eq_exp (x : ℝ) :
    robbinsUpperFactor x = Real.exp (Real.log Real.pi / (2 * x) + 1 / (12 * x ^ 2)) := by
  rw [robbinsUpperFactor_def, Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_add, mul_one_div]

/-- Numerical enclosure $1.92648 < R(1) < 1.92649$. -/
theorem robbinsUpperFactor_one_bounds :
    1.92648 < robbinsUpperFactor 1 ∧ robbinsUpperFactor 1 < 1.92649 := by
  obtain ⟨hlo, hhi⟩ := log_pi_tight_bounds
  rw [robbinsUpperFactor_eq_exp]
  have he_lo : (81962271 / 125000000 : ℝ) < Real.log Real.pi / (2 * 1) + 1 / (12 * 1 ^ 2) := by
    linarith
  have he_hi : Real.log Real.pi / (2 * 1) + 1 / (12 * 1 ^ 2) < 327849167 / 500000000 := by
    linarith
  obtain ⟨hexp_lo, _⟩ := exp_nonic_bounds (x := 81962271 / 125000000) (by norm_num) (by norm_num)
  obtain ⟨_, hexp_hi⟩ := exp_nonic_bounds (x := 327849167 / 500000000) (by norm_num) (by norm_num)
  norm_num at hexp_lo hexp_hi
  exact ⟨lt_of_lt_of_le (by norm_num) (hexp_lo.trans (Real.exp_le_exp.mpr he_lo.le)),
    lt_of_le_of_lt ((Real.exp_le_exp.mpr he_hi.le).trans hexp_hi) (by norm_num)⟩

/-- Numerical enclosure $1.05978 < R(10) < 1.05979$. -/
theorem robbinsUpperFactor_ten_bounds :
    1.05978 < robbinsUpperFactor 10 ∧ robbinsUpperFactor 10 < 1.05979 := by
  obtain ⟨hlo, hhi⟩ := log_pi_tight_bounds
  rw [robbinsUpperFactor_eq_exp]
  have he_lo : (7258727 / 125000000 : ℝ) < Real.log Real.pi / (2 * 10) + 1 / (12 * 10 ^ 2) := by
    linarith
  have he_hi : Real.log Real.pi / (2 * 10) + 1 / (12 * 10 ^ 2) < 29034917 / 500000000 := by
    linarith
  obtain ⟨hexp_lo, _⟩ := exp_quintic_bounds (x := 7258727 / 125000000) (by norm_num) (by norm_num)
  obtain ⟨_, hexp_hi⟩ := exp_quintic_bounds (x := 29034917 / 500000000) (by norm_num) (by norm_num)
  norm_num at hexp_lo hexp_hi
  exact ⟨lt_of_lt_of_le (by norm_num) (hexp_lo.trans (Real.exp_le_exp.mpr he_lo.le)),
    lt_of_le_of_lt ((Real.exp_le_exp.mpr he_hi.le).trans hexp_hi) (by norm_num)⟩

/-- Numerical enclosure $1.005748 < R(100) < 1.005749$. -/
theorem robbinsUpperFactor_hundred_bounds :
    1.005748 < robbinsUpperFactor 100 ∧ robbinsUpperFactor 100 < 1.005749 := by
  obtain ⟨hlo, hhi⟩ := log_pi_tight_bounds
  rw [robbinsUpperFactor_eq_exp]
  have he_lo :
      (5731981 / 1000000000 : ℝ) < Real.log Real.pi / (2 * 100) + 1 / (12 * 100 ^ 2) := by
    linarith
  have he_hi : Real.log Real.pi / (2 * 100) + 1 / (12 * 100 ^ 2) < 358249 / 62500000 := by
    linarith
  obtain ⟨hexp_lo, _⟩ := exp_quintic_bounds (x := 5731981 / 1000000000) (by norm_num) (by norm_num)
  obtain ⟨_, hexp_hi⟩ := exp_quintic_bounds (x := 358249 / 62500000) (by norm_num) (by norm_num)
  norm_num at hexp_lo hexp_hi
  exact ⟨lt_of_lt_of_le (by norm_num) (hexp_lo.trans (Real.exp_le_exp.mpr he_lo.le)),
    lt_of_le_of_lt ((Real.exp_le_exp.mpr he_hi.le).trans hexp_hi) (by norm_num)⟩

/-- Lower bound $1 + \frac{\ln \pi}{2x} < R(x)$ for $x \ge (\ln \pi) / 2$. -/
theorem one_add_log_pi_div_two_mul_lt_robbinsUpperFactor {x : ℝ}
    (hx : Real.log Real.pi / 2 ≤ x) :
    1 + Real.log Real.pi / (2 * x) < robbinsUpperFactor x := by
  have hx_pos : 0 < x := (div_pos log_pi_pos zero_lt_two).trans_le hx
  have hcont : ContinuousAt (asympCoeff robbinsUpperFactor) x := by
    rw [show asympCoeff robbinsUpperFactor = fun t ↦ (robbinsUpperFactor t - 1) * t from
      funext (asympCoeff_def _)]
    exact ((hasDerivAt_robbinsUpperFactor hx_pos).continuousAt.sub
      continuousAt_const).mul continuousAt_id
  have hu : Tendsto (fun n : ℕ ↦ x + (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hle_right : asympCoeff robbinsUpperFactor (x + 1) ≤ asympCoeff robbinsUpperFactor x := by
    refine ge_of_tendsto (hcont.tendsto.comp hu) (Eventually.of_forall fun n ↦ ?_)
    have hpos_inv : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    have hlt_one : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact (strictAntiOn_asympCoeff_robbinsUpperFactor
      (show Real.log Real.pi / 2 < x + 1 / ((n : ℝ) + 2) by linarith)
      (show Real.log Real.pi / 2 < x + 1 by linarith) (by linarith)).le
  have ha_gt : Real.log Real.pi / 2 < asympCoeff robbinsUpperFactor x :=
    (gt_of_strictAntiOn_Ioi_tendsto strictAntiOn_asympCoeff_robbinsUpperFactor
      tendsto_asympCoeff_robbinsUpperFactor_atTop (by linarith)).trans_le hle_right
  rw [eq_one_add_asympCoeff_div (F := robbinsUpperFactor) hx_pos.ne',
    show Real.log Real.pi / (2 * x) = (Real.log Real.pi / 2) / x by ring]
  linarith [div_lt_div_of_pos_right ha_gt hx_pos]

private theorem robbinsUpperFactor_lt_of_le_of_bound {b c x : ℝ}
    (hb : Real.log Real.pi / 2 < b) (hbc : asympCoeff robbinsUpperFactor b < c) (hx : b ≤ x) :
    robbinsUpperFactor x < 1 + c / x := by
  have hx_gt : Real.log Real.pi / 2 < x := hb.trans_le hx
  have hx_pos : 0 < x := (div_pos log_pi_pos zero_lt_two).trans hx_gt
  have ha_le : asympCoeff robbinsUpperFactor x ≤ asympCoeff robbinsUpperFactor b := by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_asympCoeff_robbinsUpperFactor hb hx_gt hlt).le
  rw [eq_one_add_asympCoeff_div (F := robbinsUpperFactor) hx_pos.ne']
  linarith [div_lt_div_of_pos_right (ha_le.trans_lt hbc) hx_pos]

/-- Upper bound $R(x) < 1 + 0.9265 / x$ for $x \ge 1$. -/
theorem robbinsUpperFactor_lt_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    robbinsUpperFactor x < 1 + 0.9265 / x := by
  refine robbinsUpperFactor_lt_of_le_of_bound (by linarith [log_pi_div_two_bounds.2]) ?_ hx
  rw [asympCoeff_def]; linarith [robbinsUpperFactor_one_bounds.2]

/-- Upper bound $R(x) < 1 + 0.5979 / x$ for $x \ge 10$. -/
theorem robbinsUpperFactor_lt_of_ten_le {x : ℝ} (hx : 10 ≤ x) :
    robbinsUpperFactor x < 1 + 0.5979 / x := by
  refine robbinsUpperFactor_lt_of_le_of_bound (by linarith [log_pi_div_two_bounds.2]) ?_ hx
  rw [asympCoeff_def]; linarith [robbinsUpperFactor_ten_bounds.2]

/-- Upper bound $R(x) < 1 + 0.5749 / x$ for $x \ge 100$. -/
theorem robbinsUpperFactor_lt_of_hundred_le {x : ℝ} (hx : 100 ≤ x) :
    robbinsUpperFactor x < 1 + 0.5749 / x := by
  refine robbinsUpperFactor_lt_of_le_of_bound (by linarith [log_pi_div_two_bounds.2]) ?_ hx
  rw [asympCoeff_def]; linarith [robbinsUpperFactor_hundred_bounds.2]

/-! ### Analysis of $a_P(x)$ -/

/-- For $x > 1$, $\frac{x}{x + 1 - \ln x} < P(x)$. -/
theorem div_add_one_sub_log_lt_selfRoot {x : ℝ} (hx : 1 < x) :
    x / (x + 1 - Real.log x) < selfRoot x := by
  have hx_pos : 0 < x := by linarith
  have hden_pos : 0 < x + 1 - Real.log x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hderiv := one_lt_deriv_scaledSelfRoot hx.le
  rw [deriv_scaledSelfRoot_eq_selfRoot_mul hx_pos] at hderiv
  rw [div_lt_iff₀ hden_pos]
  have hmul := mul_lt_mul_of_pos_right hderiv hx_pos
  have hsimp : selfRoot x * ((x + 1 - Real.log x) / x) * x =
      selfRoot x * (x + 1 - Real.log x) := by field_simp [hx_pos.ne']
  linarith

/-- The asymptotic coefficient $a_P(x) = (P(x) - 1) x$ is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_asympCoeff_selfRoot_Ici :
    StrictMonoOn (asympCoeff selfRoot) (Ici 1) := by
  have hderiv : ∀ x > 0, HasDerivAt (asympCoeff selfRoot)
      (selfRoot x * ((x + 1 - Real.log x) / x) - 1) x := by
    intro x hx
    refine (hasDerivAt_asympCoeff (hasDerivAt_selfRoot hx)).congr_deriv ?_
    rw [selfRootRate_def]; field_simp [hx.ne']; ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun x hx ↦ (hderiv x (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  have hx_pos : 0 < x := by linarith
  rw [(hderiv x hx_pos).deriv]
  have hden_pos : 0 < x + 1 - Real.log x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hgt := (div_lt_iff₀ hden_pos).mp (div_add_one_sub_log_lt_selfRoot hx)
  have hquot : 1 < selfRoot x * ((x + 1 - Real.log x) / x) := by
    rw [show selfRoot x * ((x + 1 - Real.log x) / x) =
      (selfRoot x * (x + 1 - Real.log x)) / x by ring]
    exact (one_lt_div hx_pos).mpr hgt
  linarith

/-- Bounds on $a_P(x)$ for $x > 1$: $\ln x < a_P(x) < \frac{x \ln x}{x - \ln x}$. -/
theorem asympCoeff_selfRoot_bounds {x : ℝ} (hx : 1 < x) :
    Real.log x < asympCoeff selfRoot x ∧
      asympCoeff selfRoot x < x * Real.log x / (x - Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hsub_pos : 0 < x - Real.log x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
  obtain ⟨hlo, hhi⟩ := selfRoot_bounds hx
  rw [asympCoeff_def]
  exact ⟨lt_of_eq_of_lt (by field_simp [hx_pos.ne']; ring)
      (mul_lt_mul_of_pos_right (sub_lt_sub_right hlo 1) hx_pos),
    lt_of_lt_of_eq (mul_lt_mul_of_pos_right (sub_lt_sub_right hhi 1) hx_pos)
      (by field_simp [hsub_pos.ne']; ring)⟩

/-- Divergence $\lim_{x \to \infty} a_P(x) = \infty$. -/
theorem tendsto_asympCoeff_selfRoot_atTop :
    Tendsto (asympCoeff selfRoot) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (asympCoeff_selfRoot_bounds hx).1.le

end Papers.arxiv_2106_02002
