module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vyacheslav Kungurtsev and Vladimir Shikhman, "Regularized quasi-monotone method for stochastic
optimization", arXiv:2107.03779 (v1), https://arxiv.org/abs/2107.03779. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Huber Loss, $\ell_1$-Regularized Proximal Subproblem, and SRSG Closed Forms

This module develops the analytical theory of the scaled Huber loss, $\ell_1$-regularized linear
regression with explicit intercept parameterization, and closed-form proximal subproblem updates
for the regularized quasi-monotone (RQM) and stochastic regularized subgradient (SRSG) methods:

1. **Huber loss $L_\delta$ and its derivative and subgradient**: for $\delta > 0$,
   $$L_\delta(z) = \begin{cases} \frac{1}{2} z^2 & \text{if } |z| \le \delta, \\
   \delta \left(|z| - \frac{1}{2}\delta\right) & \text{otherwise}, \end{cases}$$
   satisfies $L_\delta(z) = \delta \cdot \mathrm{huberLoss}\,\delta\,z$ (connecting directly to
   `VariationalAnalysis.huberLoss`), is $C^1$ everywhere with derivative
   $L_\delta'(z) = z$ for $|z| \le \delta$ and $\delta \,\mathrm{sgn}(z)$ otherwise, is
   convex on $\mathbb{R}$, and has globally bounded derivative $|L_\delta'(z)| \le \delta$.
   Appending a unit coordinate $\tilde{x} = (x, 1)$ identifies the affine predictor
   $\langle a, x \rangle + b$ with $\langle (a, b), \tilde{x} \rangle$, and summing sample
   subgradients yields a global subgradient of the empirical Huber regression objective.
2. **Closed-form RQM subproblem for $\ell_1$-regularized regression**: on `EuclideanSpace ℝ ι`
   with prox-function $\Psi(x) = \frac{1}{2} \|x\|_2^2$ and regularizer $g(x) = \lambda \|x\|_1$,
   the unique global minimizer of
   $$\langle s, x \rangle + A \lambda \|x\|_1 + \frac{\gamma}{2} \|x\|_2^2$$
   for $A \ge 0$, $\lambda \ge 0$, $\gamma > 0$ is given coordinatewise by soft thresholding:
   $$x^+_i = \mathrm{sgn}\!\left(-\frac{s_i}{\gamma}\right)
     \max\!\left\{\left|-\frac{s_i}{\gamma}\right| - \frac{A \lambda}{\gamma}, 0\right\}
     = \mathrm{softThreshold}\!\left(\frac{A \lambda}{\gamma}, -\frac{s_i}{\gamma}\right).$$
   In particular, for $s = 0$, the initial iterate $x_0 = \arg\min_x \{A_0 \lambda \|x\|_1 +
   \frac{\gamma_0}{2} \|x\|_2^2\}$ is the zero vector $x_0 = 0$.
3. **SRSG schedules, Nesterov extrapolation, and closed-form proximal step**: with control
   schedules $\theta_k = \frac{2}{k + 1}$ and $\gamma_k = (k + 1)^{3/2}$ and Nesterov
   extrapolation $y_k = \hat{x}_k + \theta_k (\theta_{k-1}^{-1} - 1)(\hat{x}_k - \hat{x}_{k-1})$,
   the centered $\ell_1$-regularized proximal subproblem
   $$\hat{x} = \arg\min_x \left\{\langle w, x \rangle + \lambda \|x\|_1 +
     \frac{\gamma}{2} \|x - y\|_2^2\right\}$$
   is uniquely attained at
   $$\hat{x}_i = \mathrm{sgn}\!\left(y_i - \frac{w_i}{\gamma}\right)
     \max\!\left\{\left|y_i - \frac{w_i}{\gamma}\right| - \frac{\lambda}{\gamma}, 0\right\}
     = \mathrm{softThreshold}\!\left(\frac{\lambda}{\gamma}, y_i - \frac{w_i}{\gamma}\right).$$

## Main declarations

* `Papers.arxiv_2107_03779.huberLossScaled`, `Papers.arxiv_2107_03779.huberLossScaledDeriv`:
  scaled Huber loss $L_\delta$ and its derivative and subgradient.
* `Papers.arxiv_2107_03779.hasDerivAt_huberLossScaled`,
  `Papers.arxiv_2107_03779.convexOn_huberLossScaled`,
  `Papers.arxiv_2107_03779.huberLossScaled_subgrad_le`: exact differentiability, convexity, and
  subgradient inequality for $L_\delta$.
* `Papers.arxiv_2107_03779.appendOneFeature`, `Papers.arxiv_2107_03779.inner_appendOneFeature`:
  feature augmentation $x \mapsto (x, 1)$ and inner-product identity
  $\langle (a, b), (x, 1) \rangle = \langle a, x \rangle + b$.
* `Papers.arxiv_2107_03779.huberRegressionLoss`,
  `Papers.arxiv_2107_03779.huberRegressionSubgrad`,
  `Papers.arxiv_2107_03779.convexOn_huberRegressionLoss`,
  `Papers.arxiv_2107_03779.huberRegressionLoss_subgrad_le`:
  empirical Huber regression objective, its explicit subgradient sum, convexity, and global
  subgradient inequality.
* `Papers.arxiv_2107_03779.l1Norm`, `Papers.arxiv_2107_03779.l1Norm_snoc`,
  `Papers.arxiv_2107_03779.softThresholdSignForm`,
  `Papers.arxiv_2107_03779.softThresholdSignForm_eq_softThreshold`: $\ell_1$-norm on
  `EuclideanSpace ℝ ι`, intercept splitting $\|(a, b)\|_1 = \|a\|_1 + |b|$, and equivalence of
  $\mathrm{sgn}(u) \max(|u| - \tau, 0)$ with `Real.softThreshold τ u`.
* `Papers.arxiv_2107_03779.rqmL1Subproblem_argmin_iff`,
  `Papers.arxiv_2107_03779.rqmL1Subproblem_init_zero`,
  `Papers.arxiv_2107_03779.srsgL1Subproblem_argmin_iff`: exact unique global minimizer
  characterizations
  for the RQM and SRSG $\ell_1$-regularized proximal subproblems.
* `Papers.arxiv_2107_03779.srsgTheta`, `Papers.arxiv_2107_03779.srsgGamma`,
  `Papers.arxiv_2107_03779.srsgExtrap`,
  `Papers.arxiv_2107_03779.srsgL1Step`, `Papers.arxiv_2107_03779.srsgL1Step_isMinOn`: SRSG
  control-parameter
  schedules $\theta_k = \frac{2}{k + 1}$ and $\gamma_k = (k + 1)^{3/2}$, Nesterov extrapolation
  operator, and closed-form $\ell_1$ proximal step with global optimality proof.

## Source correspondence

Corresponds to `rqm1.tex` (arXiv:2107.03779v1, Section 4):
* `\label{eq:huber}` and subgradient display: `huberLossScaled`, `huberLossScaledDeriv`,
  `hasDerivAt_huberLossScaled`, `convexOn_huberLossScaled`, `huberLossScaled_subgrad_le`.
* `\label{eq:expobj}`, intercept parameterization $x = (\mathbf{a}, b)$, and empirical Huber
  objective: `appendOneFeature`, `inner_appendOneFeature`, `l1Norm_snoc`, `huberRegressionLoss`,
  `huberRegressionSubgrad`, `convexOn_huberRegressionLoss`, `huberRegressionLoss_subgrad_le`.
* RQM $\ell_1$ subproblem explicit formula and $x_0 = 0$: `rqmL1Subproblem_argmin_iff`,
  `rqmL1Subproblem_init_zero`.
* SRSG control parameters, Nesterov extrapolation, and $\ell_1$ subproblem explicit formula:
  `srsgTheta`, `srsgTheta_pos`, `srsgGamma`, `srsgGamma_pos`, `srsgExtrap`,
  `srsgL1Subproblem_argmin_iff`, `srsgL1Step`, `srsgL1Step_isMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2107_03779

/-! ### 1. Huber loss $L_\delta$ and its exact derivative / subgradient -/

section HuberLoss

/-- Real sign function $\mathrm{sign}(z) \in \{-1, 0, 1\}$. -/
def realSign (z : ℝ) : ℝ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

/-- Definitional unfolding of `Papers.arxiv_2107_03779.realSign`. -/
theorem realSign_def (z : ℝ) :
    realSign z = if 0 < z then 1 else if z < 0 then -1 else 0 := rfl

@[simp, grind =]
theorem realSign_zero : realSign 0 = 0 := by simp [realSign_def]

/-- Positive inputs evaluate `Papers.arxiv_2107_03779.realSign` to $1$. -/
theorem realSign_of_pos {z : ℝ} (hz : 0 < z) : realSign z = 1 := by
  simp [realSign_def, hz]

/-- Negative inputs evaluate `Papers.arxiv_2107_03779.realSign` to $-1$. -/
theorem realSign_of_neg {z : ℝ} (hz : z < 0) : realSign z = -1 := by
  simp [realSign_def, not_lt.mpr hz.le, hz]

/-- Scaled Huber loss $L_\delta : \mathbb{R} \to \mathbb{R}$, equal to $\frac{1}{2} z^2$ for
$|z| \le \delta$ and $\delta (|z| - \frac{1}{2} \delta)$ otherwise. -/
def huberLossScaled (δ z : ℝ) : ℝ :=
  if |z| ≤ δ then (1 / 2 : ℝ) * z ^ 2 else δ * (|z| - (1 / 2 : ℝ) * δ)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.huberLossScaled`. -/
theorem huberLossScaled_def (δ z : ℝ) :
    huberLossScaled δ z =
      if |z| ≤ δ then (1 / 2 : ℝ) * z ^ 2 else δ * (|z| - (1 / 2 : ℝ) * δ) := rfl

@[simp, grind =]
theorem huberLossScaled_of_abs_le {δ z : ℝ} (h : |z| ≤ δ) :
    huberLossScaled δ z = (1 / 2 : ℝ) * z ^ 2 := by
  simp [huberLossScaled_def, h]

/-- Linear branch of `Papers.arxiv_2107_03779.huberLossScaled` when $\delta < |z|$. -/
theorem huberLossScaled_of_lt_abs {δ z : ℝ} (h : δ < |z|) :
    huberLossScaled δ z = δ * (|z| - (1 / 2 : ℝ) * δ) := by
  simp [huberLossScaled_def, not_le.mpr h]

/-- Connection to `VariationalAnalysis.huberLoss`: for $\delta > 0$,
$L_\delta(z) = \delta \cdot h_\delta(z)$. -/
theorem huberLossScaled_eq_mul_huberLoss {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    huberLossScaled δ z = δ * VariationalAnalysis.huberLoss δ z := by
  by_cases h : |z| ≤ δ
  · rw [huberLossScaled_of_abs_le h, VariationalAnalysis.huberLoss_of_abs_le h]
    field_simp [hδ.ne']
  · have hlt : δ < |z| := lt_of_not_ge h
    rw [huberLossScaled_of_lt_abs hlt, VariationalAnalysis.huberLoss_of_lt_abs hlt]
    ring

/-- Derivative and subgradient of $L_\delta$: equal to $z$ for $|z| \le \delta$ and
$\delta \cdot \mathrm{sign}(z)$ otherwise. -/
def huberLossScaledDeriv (δ z : ℝ) : ℝ :=
  if |z| ≤ δ then z else δ * realSign z

/-- Definitional unfolding of `Papers.arxiv_2107_03779.huberLossScaledDeriv`. -/
theorem huberLossScaledDeriv_def (δ z : ℝ) :
    huberLossScaledDeriv δ z = if |z| ≤ δ then z else δ * realSign z := rfl

@[simp, grind =]
theorem huberLossScaledDeriv_of_abs_le {δ z : ℝ} (h : |z| ≤ δ) :
    huberLossScaledDeriv δ z = z := by
  simp [huberLossScaledDeriv_def, h]

/-- Constant-magnitude branch of `Papers.arxiv_2107_03779.huberLossScaledDeriv` when $\delta <
|z|$. -/
theorem huberLossScaledDeriv_of_lt_abs {δ z : ℝ} (h : δ < |z|) :
    huberLossScaledDeriv δ z = δ * realSign z := by
  simp [huberLossScaledDeriv_def, not_le.mpr h]

/-- Uniform bound $|L_\delta'(z)| \le \delta$ for $\delta \ge 0$ and all $z \in \mathbb{R}$. -/
theorem abs_huberLossScaledDeriv_le {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) :
    |huberLossScaledDeriv δ z| ≤ δ := by
  by_cases h : |z| ≤ δ
  · rwa [huberLossScaledDeriv_of_abs_le h]
  · rw [huberLossScaledDeriv_of_lt_abs (lt_of_not_ge h), abs_mul, abs_of_nonneg hδ]
    have hsign : |realSign z| ≤ 1 := by
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · rw [realSign_of_neg hz]; norm_num
      · rw [realSign_zero]; norm_num
      · rw [realSign_of_pos hz]; norm_num
    nlinarith

/-- Nonnegativity of $L_\delta(z)$ for $\delta \ge 0$. -/
theorem huberLossScaled_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) : 0 ≤ huberLossScaled δ z := by
  by_cases h : |z| ≤ δ
  · rw [huberLossScaled_of_abs_le h]; positivity
  · have hlt : δ < |z| := lt_of_not_ge h
    rw [huberLossScaled_of_lt_abs hlt]
    nlinarith

/-- Global subgradient inequality for $L_\delta$ ($\delta \ge 0$):
$L_\delta(y) \ge L_\delta(z) + L_\delta'(z) (y - z)$ for all $z, y \in \mathbb{R}$. -/
theorem huberLossScaled_subgrad_le {δ : ℝ} (hδ : 0 ≤ δ) (z y : ℝ) :
    huberLossScaled δ z + huberLossScaledDeriv δ z * (y - z) ≤ huberLossScaled δ y := by
  by_cases hz : |z| ≤ δ <;> by_cases hy : |y| ≤ δ
  · rw [huberLossScaled_of_abs_le hz, huberLossScaled_of_abs_le hy,
      huberLossScaledDeriv_of_abs_le hz]
    nlinarith [sq_nonneg (y - z)]
  · have hylt : δ < |y| := lt_of_not_ge hy
    rw [huberLossScaled_of_abs_le hz, huberLossScaled_of_lt_abs hylt,
      huberLossScaledDeriv_of_abs_le hz]
    have hz1 : -δ ≤ z := (abs_le.mp hz).1
    have hz2 : z ≤ δ := (abs_le.mp hz).2
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hylt ⊢
      nlinarith [sq_nonneg (z - δ)]
    · rw [abs_of_neg hy0] at hylt ⊢
      nlinarith [sq_nonneg (z + δ)]
  · have hzlt : δ < |z| := lt_of_not_ge hz
    rw [huberLossScaled_of_lt_abs hzlt, huberLossScaled_of_abs_le hy,
      huberLossScaledDeriv_of_lt_abs hzlt]
    rcases le_or_gt 0 z with hz0 | hz0
    · have hzpos : 0 < z := by
        rw [abs_of_nonneg hz0] at hzlt; linarith
      rw [abs_of_nonneg hz0, realSign_of_pos hzpos]
      nlinarith [sq_nonneg (y - δ)]
    · rw [abs_of_neg hz0, realSign_of_neg hz0]
      nlinarith [sq_nonneg (y + δ)]
  · have hzlt : δ < |z| := lt_of_not_ge hz
    have hylt : δ < |y| := lt_of_not_ge hy
    rw [huberLossScaled_of_lt_abs hzlt, huberLossScaled_of_lt_abs hylt,
      huberLossScaledDeriv_of_lt_abs hzlt]
    rcases le_or_gt 0 z with hz0 | hz0
    · have hzpos : 0 < z := by
        rw [abs_of_nonneg hz0] at hzlt; linarith
      rw [abs_of_nonneg hz0, realSign_of_pos hzpos]
      nlinarith [le_abs_self y]
    · rw [abs_of_neg hz0, realSign_of_neg hz0]
      nlinarith [neg_le_abs y]

/-- Exact derivative of $L_\delta$ everywhere on $\mathbb{R}$ for $\delta > 0$. -/
theorem hasDerivAt_huberLossScaled {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    HasDerivAt (huberLossScaled δ) (huberLossScaledDeriv δ z) z := by
  have hup : ∀ y : ℝ,
      huberLossScaled δ y - huberLossScaled δ z - huberLossScaledDeriv δ z * (y - z) ≤
        (1 / 2 : ℝ) * (y - z) ^ 2 := fun y ↦ by
    by_cases hz : |z| ≤ δ <;> by_cases hy : |y| ≤ δ
    · rw [huberLossScaled_of_abs_le hz, huberLossScaled_of_abs_le hy,
        huberLossScaledDeriv_of_abs_le hz]
      nlinarith
    · have hylt : δ < |y| := lt_of_not_ge hy
      rw [huberLossScaled_of_abs_le hz, huberLossScaled_of_lt_abs hylt,
        huberLossScaledDeriv_of_abs_le hz]
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hylt ⊢; nlinarith [sq_nonneg (y - δ)]
      · rw [abs_of_neg hy0] at hylt ⊢; nlinarith [sq_nonneg (y + δ)]
    · have hzlt : δ < |z| := lt_of_not_ge hz
      rw [huberLossScaled_of_lt_abs hzlt, huberLossScaled_of_abs_le hy,
        huberLossScaledDeriv_of_lt_abs hzlt]
      rcases le_or_gt 0 z with hz0 | hz0
      · have hzpos : 0 < z := by rw [abs_of_nonneg hz0] at hzlt; linarith
        rw [abs_of_nonneg hz0, realSign_of_pos hzpos]
        have hy2 : y ≤ δ := (abs_le.mp hy).2
        nlinarith [abs_of_nonneg hz0]
      · rw [abs_of_neg hz0, realSign_of_neg hz0]
        have hy1 : -δ ≤ y := (abs_le.mp hy).1
        nlinarith [abs_of_neg hz0]
    · have hzlt : δ < |z| := lt_of_not_ge hz
      have hylt : δ < |y| := lt_of_not_ge hy
      rw [huberLossScaled_of_lt_abs hzlt, huberLossScaled_of_lt_abs hylt,
        huberLossScaledDeriv_of_lt_abs hzlt]
      rcases le_or_gt 0 z with hz0 | hz0 <;> rcases le_or_gt 0 y with hy0 | hy0
      · have hzpos : 0 < z := by rw [abs_of_nonneg hz0] at hzlt; linarith
        rw [abs_of_nonneg hz0, abs_of_nonneg hy0, realSign_of_pos hzpos]
        nlinarith [sq_nonneg (y - z)]
      · have hzpos : 0 < z := by rw [abs_of_nonneg hz0] at hzlt; linarith
        rw [abs_of_nonneg hz0, abs_of_neg hy0, realSign_of_pos hzpos]
        rw [abs_of_nonneg hz0] at hzlt; rw [abs_of_neg hy0] at hylt
        nlinarith [sq_nonneg (y - z + 2 * δ)]
      · rw [abs_of_neg hz0, abs_of_nonneg hy0, realSign_of_neg hz0]
        rw [abs_of_neg hz0] at hzlt; rw [abs_of_nonneg hy0] at hylt
        nlinarith [sq_nonneg (y - z - 2 * δ)]
      · rw [abs_of_neg hz0, abs_of_neg hy0, realSign_of_neg hz0]
        nlinarith [sq_nonneg (y - z)]
  rw [hasDerivAt_iff_isLittleO]
  have hbound : ∀ y : ℝ,
      ‖huberLossScaled δ y - huberLossScaled δ z - (y - z) * huberLossScaledDeriv δ z‖ ≤
        (1 / 2 : ℝ) * ‖y - z‖ ^ 2 := fun y ↦ by
    have hlow := huberLossScaled_subgrad_le hδ.le z y
    have hhi := hup y
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs, sq_abs]
    linarith
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds z (show 0 < 2 * c by positivity)] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have h1 := hbound y
  simp only [smul_eq_mul, Real.norm_eq_abs] at h1 ⊢
  nlinarith [abs_nonneg (y - z)]

/-- Global convexity of the Huber loss $L_\delta$ on $\mathbb{R}$ for $\delta \ge 0$. -/
theorem convexOn_huberLossScaled {δ : ℝ} (hδ : 0 ≤ δ) :
    ConvexOn ℝ Set.univ (huberLossScaled δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z := a * x + b * y
  have h1 := huberLossScaled_subgrad_le hδ z x
  have h2 := huberLossScaled_subgrad_le hδ z y
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have halg : a * (huberLossScaled δ z + huberLossScaledDeriv δ z * (x - z)) +
      b * (huberLossScaled δ z + huberLossScaledDeriv δ z * (y - z)) =
      (a + b) * huberLossScaled δ z + huberLossScaledDeriv δ z * (a * x + b * y - (a + b) * z) := by
    ring
  rw [halg, hab, one_mul, one_mul, sub_self, mul_zero, add_zero] at hcomb
  simpa only [smul_eq_mul, z] using hcomb

/-- Appends a trailing $1$ coordinate to
$x \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ to form
$(x, 1) \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,(d + 1))$ for affine intercept
models. -/
def appendOneFeature {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp 1)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.appendOneFeature`. -/
theorem appendOneFeature_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    appendOneFeature x = WithLp.toLp 2 (Fin.snoc x.ofLp 1) := rfl

@[simp, grind =]
theorem appendOneFeature_ofLp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    (appendOneFeature x).ofLp i = Fin.snoc (α := fun _ ↦ ℝ) x.ofLp 1 i := rfl

/-- Inner-product identity for `Papers.arxiv_2107_03779.appendOneFeature`: pairing an augmented
parameter $(a, b) \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,(d + 1))$ with $(x, 1)$
yields the affine predictor $\langle a, x \rangle + b$. -/
@[simp, grind =]
theorem inner_appendOneFeature {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 (Fin.snoc a.ofLp b), appendOneFeature x⟫_ℝ = ⟪a, x⟫_ℝ + b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct, Fin.sum_univ_castSucc]
  simp only [appendOneFeature_ofLp, Fin.snoc_castSucc, Fin.snoc_last, one_mul]

/-- Empirical Huber regression loss
$\sum_{i \in \mathrm{Fin}\,N} L_\delta(\langle \theta, X_i \rangle - y_i)$ on
`EuclideanSpace ℝ (Fin d)` for design vectors $X_i$ and scalar responses $y_i$. -/
def huberRegressionLoss {N d : ℕ} (δ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, huberLossScaled δ (⟪θ, X i⟫_ℝ - y i)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.huberRegressionLoss`. -/
theorem huberRegressionLoss_def {N d : ℕ} (δ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    huberRegressionLoss δ X y θ = ∑ i : Fin N, huberLossScaled δ (⟪θ, X i⟫_ℝ - y i) := rfl

/-- Convexity of `Papers.arxiv_2107_03779.huberRegressionLoss` on `Set.univ` for
$\delta \ge 0$. -/
theorem convexOn_huberRegressionLoss {N d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (huberRegressionLoss δ X y) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [huberRegressionLoss_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : ⟪a • u + b • v, X i⟫_ℝ - y i =
      a * (⟪u, X i⟫_ℝ - y i) + b * (⟪v, X i⟫_ℝ - y i) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    linear_combination (y i) * hab
  rw [hlin]
  simpa only [smul_eq_mul] using
    (convexOn_huberLossScaled hδ).2 (mem_univ _) (mem_univ _) ha hb hab

/-- Empirical Huber regression subgradient
$\sum_{i \in \mathrm{Fin}\,N} L_\delta'(\langle \theta, X_i \rangle - y_i) X_i$ on
`EuclideanSpace ℝ (Fin d)`. -/
def huberRegressionSubgrad {N d : ℕ} (δ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin N, huberLossScaledDeriv δ (⟪θ, X i⟫_ℝ - y i) • X i

/-- Definitional unfolding of `Papers.arxiv_2107_03779.huberRegressionSubgrad`. -/
theorem huberRegressionSubgrad_def {N d : ℕ} (δ : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    huberRegressionSubgrad δ X y θ =
      ∑ i : Fin N, huberLossScaledDeriv δ (⟪θ, X i⟫_ℝ - y i) • X i := rfl

/-- Global subgradient inequality for `Papers.arxiv_2107_03779.huberRegressionLoss`: for
$\delta \ge 0$ and all $\theta, \eta \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$,
$\mathrm{huberRegressionLoss}\,\delta\,X\,y\,\theta +
\langle \mathrm{huberRegressionSubgrad}\,\delta\,X\,y\,\theta, \eta - \theta \rangle \le
\mathrm{huberRegressionLoss}\,\delta\,X\,y\,\eta$. -/
theorem huberRegressionLoss_subgrad_le {N d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (θ η : EuclideanSpace ℝ (Fin d)) :
    huberRegressionLoss δ X y θ + ⟪huberRegressionSubgrad δ X y θ, η - θ⟫_ℝ ≤
      huberRegressionLoss δ X y η := by
  rw [huberRegressionLoss_def, huberRegressionLoss_def, huberRegressionSubgrad_def, sum_inner,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinner : ⟪huberLossScaledDeriv δ (⟪θ, X i⟫_ℝ - y i) • X i, η - θ⟫_ℝ =
      huberLossScaledDeriv δ (⟪θ, X i⟫_ℝ - y i) *
        ((⟪η, X i⟫_ℝ - y i) - (⟪θ, X i⟫_ℝ - y i)) := by
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, real_inner_comm (X i) η,
      real_inner_comm (X i) θ]
    ring
  rw [hinner]
  exact huberLossScaled_subgrad_le hδ (⟪θ, X i⟫_ℝ - y i) (⟪η, X i⟫_ℝ - y i)

end HuberLoss

/-! ### 2. Closed-form $\ell_1$-regularized proximal subproblems for RQM and SRSG -/

section L1ProxClosedForm

/-- Coordinatewise $\ell_1$ norm $\|x\|_1 = \sum_i |x_i|$ on `EuclideanSpace ℝ ι`. -/
def l1Norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, |x.ofLp i|

/-- Definitional unfolding of `Papers.arxiv_2107_03779.l1Norm`. -/
theorem l1Norm_def {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    l1Norm x = ∑ i : ι, |x.ofLp i| := rfl

/-- Convexity of `l1Norm` on `EuclideanSpace ℝ ι`. -/
theorem convexOn_l1Norm {ι : Type*} [Fintype ι] :
    ConvexOn ℝ Set.univ (l1Norm (ι := ι)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l1Norm_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc |(a • x + b • y).ofLp i|
      = |a * x.ofLp i + b * y.ofLp i| := rfl
    _ ≤ |a * x.ofLp i| + |b * y.ofLp i| := abs_add_le _ _
    _ = a * |x.ofLp i| + b * |y.ofLp i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Intercept splitting for `Papers.arxiv_2107_03779.l1Norm`: for
$a \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ and $b \in \mathbb{R}$,
$\|(a, b)\|_1 = \|a\|_1 + |b|$. -/
@[simp, grind =]
theorem l1Norm_snoc {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    l1Norm (WithLp.toLp 2 (Fin.snoc a.ofLp b)) = l1Norm a + |b| := by
  simp [l1Norm_def, Fin.sum_univ_castSucc]

/-- Sign-magnitude form $\mathrm{sgn}(u) \max\{|u| - \tau, 0\}$ of scalar soft thresholding. -/
def softThresholdSignForm (τ u : ℝ) : ℝ :=
  realSign u * max (|u| - τ) 0

/-- Definitional unfolding of `Papers.arxiv_2107_03779.softThresholdSignForm`. -/
theorem softThresholdSignForm_def (τ u : ℝ) :
    softThresholdSignForm τ u = realSign u * max (|u| - τ) 0 := rfl

/-- Equality between the sign-magnitude formula $\mathrm{sgn}(u) \max\{|u| - \tau, 0\}$ and
`Real.softThreshold τ u` for $\tau \ge 0$. -/
theorem softThresholdSignForm_eq_softThreshold {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) :
    softThresholdSignForm τ u = Real.softThreshold τ u := by
  rw [softThresholdSignForm_def, Real.softThreshold_def]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [realSign_of_neg hu, abs_of_neg hu]
    have h0 : max (u - τ) 0 = 0 := max_eq_right (by linarith)
    rw [h0]
    ring
  · rw [realSign_zero, zero_mul]
    have h0 : max (0 - τ) 0 = 0 := max_eq_right (by linarith)
    have h1 : max (-0 - τ) 0 = 0 := max_eq_right (by linarith)
    rw [h0, h1, sub_self]
  · rw [realSign_of_pos hu, one_mul, abs_of_pos hu]
    have h0 : max (-u - τ) 0 = 0 := max_eq_right (by linarith)
    rw [h0, sub_zero]

/-- Closed-form global minimizer characterization for the $\ell_1$-regularized quadratic proximal
objective on `EuclideanSpace ℝ ι`: for $A \ge 0$, $\lambda \ge 0$, $\gamma > 0$, and
$s, x^+ \in \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$, $x^+$ minimizes
$x \mapsto \langle s, x \rangle + A \lambda \|x\|_1 + \frac{\gamma}{2} \|x\|_2^2$ on `Set.univ`
if and only if for every coordinate $i : \iota$,
$$x^+_i = \mathrm{sgn}\!\left(-\frac{s_i}{\gamma}\right)
  \max\!\left\{\left|-\frac{s_i}{\gamma}\right| - \frac{A \lambda}{\gamma}, 0\right\}.$$ -/
theorem rqmL1Subproblem_argmin_iff {ι : Type*} [Fintype ι] {A lam γ : ℝ}
    (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hγ : 0 < γ) (s xPlus : EuclideanSpace ℝ ι) :
    IsMinOn (fun x : EuclideanSpace ℝ ι ↦
        ⟪s, x⟫_ℝ + A * lam * l1Norm x + (γ / 2) * ‖x‖ ^ 2) Set.univ xPlus ↔
      ∀ i : ι, xPlus.ofLp i =
        softThresholdSignForm (A * lam / γ) (-s.ofLp i / γ) := by
  set u : EuclideanSpace ℝ ι := (-(1 / γ)) • s
  set τ : ℝ := A * lam / γ
  have hτ : 0 ≤ τ := div_nonneg (mul_nonneg hA hlam) hγ.le
  have hrewrite : ∀ x : EuclideanSpace ℝ ι,
      ⟪s, x⟫_ℝ + A * lam * l1Norm x + (γ / 2) * ‖x‖ ^ 2 =
        γ * ((1 / 2 : ℝ) * ‖x - u‖ ^ 2 + τ * l1Norm x) - (γ / 2) * ‖u‖ ^ 2 := fun x ↦ by
    have hnorm_sub : ‖x - u‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real x u
    have hinner : γ * ⟪x, u⟫_ℝ = -⟪s, x⟫_ℝ := by
      simp only [u, inner_smul_right, real_inner_comm x s]
      field_simp [hγ.ne']
    have hmulτ : γ * τ = A * lam := mul_div_cancel₀ _ hγ.ne'
    rw [hnorm_sub]
    linear_combination hinner - (l1Norm x) * hmulτ
  have hmin_iff :
      IsMinOn (fun x : EuclideanSpace ℝ ι ↦
          ⟪s, x⟫_ℝ + A * lam * l1Norm x + (γ / 2) * ‖x‖ ^ 2) Set.univ xPlus ↔
        ∀ x : EuclideanSpace ℝ ι,
          (1 / 2 : ℝ) * ‖u - xPlus‖ ^ 2 + τ * ∑ i : ι, |xPlus.ofLp i| ≤
            (1 / 2 : ℝ) * ‖u - x‖ ^ 2 + τ * ∑ i : ι, |x.ofLp i| := by
    rw [isMinOn_univ_iff]
    refine forall_congr' fun x ↦ ?_
    rw [hrewrite xPlus, hrewrite x, norm_sub_rev xPlus u, norm_sub_rev x u, l1Norm_def, l1Norm_def]
    constructor <;> intro h <;> nlinarith
  rw [hmin_iff, EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hτ u xPlus]
  constructor
  · intro heq i
    rw [heq, softThresholdSignForm_eq_softThreshold hτ]
    have hui : u.ofLp i = -s.ofLp i / γ := by
      simp only [u, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [EuclideanSpace.softThreshold_apply, hui]
  · intro hcoord
    ext i
    rw [hcoord i, softThresholdSignForm_eq_softThreshold hτ]
    have hui : u.ofLp i = -s.ofLp i / γ := by
      simp only [u, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [EuclideanSpace.softThreshold_apply, hui]

/-- For $A_0 \ge 0$, $\lambda \ge 0$, and $\gamma_0 > 0$, the zero vector in
`EuclideanSpace ℝ ι` globally minimizes
$x \mapsto \langle 0, x \rangle + A_0 \lambda \|x\|_1 + \frac{\gamma_0}{2} \|x\|_2^2$ on
`Set.univ`. -/
theorem rqmL1Subproblem_init_zero {ι : Type*} [Fintype ι] {A₀ lam γ₀ : ℝ}
    (hA₀ : 0 ≤ A₀) (hlam : 0 ≤ lam) (hγ₀ : 0 < γ₀) :
    IsMinOn (fun x : EuclideanSpace ℝ ι ↦
        ⟪(0 : EuclideanSpace ℝ ι), x⟫_ℝ + A₀ * lam * l1Norm x + (γ₀ / 2) * ‖x‖ ^ 2)
      Set.univ (0 : EuclideanSpace ℝ ι) := by
  rw [rqmL1Subproblem_argmin_iff hA₀ hlam hγ₀]
  intro i
  simp [softThresholdSignForm_def, realSign_zero]

/-- Closed-form global minimizer characterization for the centered $\ell_1$-regularized proximal
objective on `EuclideanSpace ℝ ι`: for $\lambda \ge 0$, $\gamma > 0$, and
$w, y, \hat{x} \in \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$, $\hat{x}$ minimizes
$x \mapsto \langle w, x \rangle + \lambda \|x\|_1 + \frac{\gamma}{2} \|x - y\|_2^2$ on `Set.univ`
if and only if for every coordinate $i : \iota$,
$$\hat{x}_i = \mathrm{sgn}\!\left(y_i - \frac{w_i}{\gamma}\right)
  \max\!\left\{\left|y_i - \frac{w_i}{\gamma}\right| - \frac{\lambda}{\gamma}, 0\right\}.$$ -/
theorem srsgL1Subproblem_argmin_iff {ι : Type*} [Fintype ι] {lam γ : ℝ}
    (hlam : 0 ≤ lam) (hγ : 0 < γ) (w y xHat : EuclideanSpace ℝ ι) :
    IsMinOn (fun x : EuclideanSpace ℝ ι ↦
        ⟪w, x⟫_ℝ + lam * l1Norm x + (γ / 2) * ‖x - y‖ ^ 2) Set.univ xHat ↔
      ∀ i : ι, xHat.ofLp i =
        softThresholdSignForm (lam / γ) (y.ofLp i - w.ofLp i / γ) := by
  set u : EuclideanSpace ℝ ι := y - (1 / γ) • w
  set τ : ℝ := lam / γ
  have hτ : 0 ≤ τ := div_nonneg hlam hγ.le
  have hrewrite : ∀ x : EuclideanSpace ℝ ι,
      ⟪w, x⟫_ℝ + lam * l1Norm x + (γ / 2) * ‖x - y‖ ^ 2 =
        γ * ((1 / 2 : ℝ) * ‖x - u‖ ^ 2 + τ * l1Norm x) +
          (⟪w, y⟫_ℝ - (1 / (2 * γ)) * ‖w‖ ^ 2) := fun x ↦ by
    have hdiff : x - u = (x - y) + (1 / γ) • w := by simp only [u]; abel
    have hsq : ‖x - u‖ ^ 2 =
        ‖x - y‖ ^ 2 + 2 * (1 / γ) * ⟪x - y, w⟫_ℝ + (1 / γ) ^ 2 * ‖w‖ ^ 2 := by
      rw [hdiff, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 / γ), mul_pow]
      ring
    have hinner : ⟪x - y, w⟫_ℝ = ⟪w, x⟫_ℝ - ⟪w, y⟫_ℝ := by
      rw [inner_sub_left, real_inner_comm x w, real_inner_comm y w]
    have hmulτ : γ * τ = lam := mul_div_cancel₀ _ hγ.ne'
    rw [hsq, hinner, mul_add, ← mul_assoc γ τ, hmulτ]
    field_simp [hγ.ne']
    ring
  have hmin_iff :
      IsMinOn (fun x : EuclideanSpace ℝ ι ↦
          ⟪w, x⟫_ℝ + lam * l1Norm x + (γ / 2) * ‖x - y‖ ^ 2) Set.univ xHat ↔
        ∀ x : EuclideanSpace ℝ ι,
          (1 / 2 : ℝ) * ‖u - xHat‖ ^ 2 + τ * ∑ i : ι, |xHat.ofLp i| ≤
            (1 / 2 : ℝ) * ‖u - x‖ ^ 2 + τ * ∑ i : ι, |x.ofLp i| := by
    rw [isMinOn_univ_iff]
    refine forall_congr' fun x ↦ ?_
    rw [hrewrite xHat, hrewrite x, norm_sub_rev xHat u, norm_sub_rev x u, l1Norm_def, l1Norm_def]
    constructor <;> intro h <;> nlinarith
  rw [hmin_iff, EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hτ u xHat]
  constructor
  · intro heq i
    rw [heq, softThresholdSignForm_eq_softThreshold hτ]
    have hui : u.ofLp i = y.ofLp i - w.ofLp i / γ := by
      simp only [u, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [EuclideanSpace.softThreshold_apply, hui]
  · intro hcoord
    ext i
    rw [hcoord i, softThresholdSignForm_eq_softThreshold hτ]
    have hui : u.ofLp i = y.ofLp i - w.ofLp i / γ := by
      simp only [u, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [EuclideanSpace.softThreshold_apply, hui]

end L1ProxClosedForm

/-! ### 3. SRSG control-parameter schedules, Nesterov extrapolation, and $\ell_1$ proximal step -/

section SRSGIteration

/-- Extrapolation weight schedule $\theta_k = \frac{2}{k + 1}$ for $k \in \mathbb{N}$. -/
def srsgTheta (k : ℕ) : ℝ :=
  2 / ((k : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.srsgTheta`. -/
theorem srsgTheta_def (k : ℕ) : srsgTheta k = 2 / ((k : ℝ) + 1) := rfl

/-- Strict positivity $0 < \theta_k$ of `Papers.arxiv_2107_03779.srsgTheta` for all $k \in
\mathbb{N}$. -/
theorem srsgTheta_pos (k : ℕ) : 0 < srsgTheta k := by
  rw [srsgTheta_def]
  positivity

/-- Proximal weight schedule $\gamma_k = (k + 1)^{3 / 2}$ for $k \in \mathbb{N}$. -/
def srsgGamma (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.srsgGamma`. -/
theorem srsgGamma_def (k : ℕ) : srsgGamma k = ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := rfl

/-- Strict positivity $0 < \gamma_k$ of `Papers.arxiv_2107_03779.srsgGamma` for all $k \in
\mathbb{N}$. -/
theorem srsgGamma_pos (k : ℕ) : 0 < srsgGamma k := by
  rw [srsgGamma_def]
  positivity

/-- Nesterov momentum extrapolation step
$y = \hat{x} + \theta_k (\theta_{\mathrm{prev}}^{-1} - 1)(\hat{x} - \hat{x}_{\mathrm{prev}})$
in a real module $E$. -/
def srsgExtrap {E : Type*} [AddCommGroup E] [Module ℝ E] (θk θPrev : ℝ) (xHat xHatPrev : E) : E :=
  xHat + (θk * (θPrev⁻¹ - 1)) • (xHat - xHatPrev)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.srsgExtrap`. -/
theorem srsgExtrap_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θk θPrev : ℝ) (xHat xHatPrev : E) :
    srsgExtrap θk θPrev xHat xHatPrev =
      xHat + (θk * (θPrev⁻¹ - 1)) • (xHat - xHatPrev) := rfl

/-- Closed-form $\ell_1$-regularized proximal step on `EuclideanSpace ℝ ι`, mapping $(w, y)$ to
the vector with coordinates
$\mathrm{sgn}(y_i - w_i / \gamma) \max\{|y_i - w_i / \gamma| - \lambda / \gamma, 0\}$. -/
def srsgL1Step {ι : Type*} (lam γ : ℝ) (w y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ softThresholdSignForm (lam / γ) (y.ofLp i - w.ofLp i / γ)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.srsgL1Step`. -/
theorem srsgL1Step_def {ι : Type*} (lam γ : ℝ) (w y : EuclideanSpace ℝ ι) :
    srsgL1Step lam γ w y =
      WithLp.toLp 2 fun i ↦ softThresholdSignForm (lam / γ) (y.ofLp i - w.ofLp i / γ) := rfl

@[simp, grind =]
theorem srsgL1Step_ofLp {ι : Type*} (lam γ : ℝ) (w y : EuclideanSpace ℝ ι) (i : ι) :
    (srsgL1Step lam γ w y).ofLp i =
      softThresholdSignForm (lam / γ) (y.ofLp i - w.ofLp i / γ) := rfl

/-- Global optimality of `Papers.arxiv_2107_03779.srsgL1Step`: for $\lambda \ge 0$,
$\gamma > 0$, and $w, y \in \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$, `srsgL1Step lam γ w y`
minimizes $x \mapsto \langle w, x \rangle + \lambda \|x\|_1 + \frac{\gamma}{2} \|x - y\|_2^2$ on
`Set.univ`. -/
theorem srsgL1Step_isMinOn {ι : Type*} [Fintype ι] {lam γ : ℝ}
    (hlam : 0 ≤ lam) (hγ : 0 < γ) (w y : EuclideanSpace ℝ ι) :
    IsMinOn (fun x : EuclideanSpace ℝ ι ↦
        ⟪w, x⟫_ℝ + lam * l1Norm x + (γ / 2) * ‖x - y‖ ^ 2) Set.univ (srsgL1Step lam γ w y) :=
  (srsgL1Subproblem_argmin_iff hlam hγ w y (srsgL1Step lam γ w y)).mpr fun i ↦
    srsgL1Step_ofLp lam γ w y i

end SRSGIteration

end Papers.arxiv_2107_03779
