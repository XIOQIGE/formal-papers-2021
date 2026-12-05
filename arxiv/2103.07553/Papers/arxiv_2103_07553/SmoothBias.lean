/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darinka Dentcheva, Yang Lin, "Bias
   Reduction in Sample-Based Optimization", arXiv:2103.07553 (v1),
   https://arxiv.org/abs/2103.07553, DOI: https://doi.org/10.1137/20m1326428. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2103_07553.Moduli

import Mathlib.Analysis.Calculus.TaylorIntegral
import Papers.arxiv_2103_07553.Consistency
import Papers.arxiv_2103_07553.ConvexBias

/-!
# Smooth Non-Convex Kernel Bias, Dispersion, RMSE, and Uniform-Ball Bias Reduction

Formalization of smooth non-convex kernel-smoothing error bounds under multi-term Hölder Fréchet
derivatives / Hilbert gradients, unit-ball Hessian isotropy and second-order Taylor convolution
expansions, sharp repaired bias-reduction theorems under `uniformBallKernel m`, and an active
`[Nontrivial]` non-convex 2D bias-reduction witness from Section 3 of Dentcheva and Lin, *"Bias
Reduction in Sample-Based Optimization"* (`arXiv:2103.07553v1`).

## Main declarations

* `integrable_shift_mul_of_fderiv_sum_holder`,
  `integral_clm_mul_eq_zero`,
  `abs_integral_shift_mul_sub_le_of_fderiv_sum_holder`: shifted integrability,
  linear-functional kernel vanishing, and first-order convolution discrepancy under a multi-term
  Hölder Fréchet derivative modulus.
* `abs_kernelSampleObjective_sub_saaObjective_le_of_fderiv_sum_holder`,
  `abs_kernelOptVal_sub_saaOptVal_le_of_fderiv_sum_holder`,
  `abs_kernelOptVal_sub_saaOptVal_le_rpow_of_fderiv_sum_holder`: samplewise
  objective and optimal-value discrepancy bounds without minimizer attainment.
* `smooth_fderiv_kernel_bias_deviation_rmse_bounds`,
  `exists_pos_smooth_fderiv_kernel_bounds`,
  `exists_pos_smooth_gradient_kernel_bounds`,
  `smooth_fderiv_kernel_bounds_of_isCompact`: almost-sure error, bias-magnitude,
  standard-deviation, and RMSE comparison bounds, Hilbert `gradient` bridge, and turnkey compact-$U$
  specialization.
* `integral_iteratedFDeriv_two_uniformBallKernel_eq_laplacian`,
  `abs_integral_shift_uniformBallKernel_sub_laplacian_le`,
  `abs_kernelSampleObjective_uniformBallKernel_sub_saaObjective_laplacian_le`:
  unit-ball isotropy identity and second-order Taylor convolution / sample-objective expansions.
* `exists_bandwidth_uniformBallKernel_bias_lt_of_sample_laplacian_lb`,
  `exists_bandwidth_uniformBallKernel_bias_lt_of_pos_exp_sample_lb`,
  `exists_bandwidth_uniformBallKernel_bias_lt_of_spatial_laplacian_lb`,
  `exists_bandwidth_uniformBallKernel_bias_lt_of_laplacian_ge`,
  `exists_nontrivial_nonconvex_uniformBallKernel_bias_reduction_witness`:
  sharp repaired uniform-ball bias-reduction theorems and active `[Nontrivial]` non-convex 2D
  witness.

## Source correspondence

* `main.tex`: ``, `\eqref{dispersion1}`,
  `\eqref{deviation1}`, `\eqref{MSE-upper1}`, `\eqref{gradient-intermed}`, `\eqref{mainbounds}`
  (lines 549–624); ``, `\eqref{bias-uniformK-lowerbound}`,
  `\eqref{bias-uniformK-upperbound}`, `\eqref{bias-interval-final}` (lines 628–723).

## Formalization notes

* Lines 628–640 & 669–672 (``): deterministic expected Hessian trace
  positivity $\mathrm{tr}\,\mathbb{E}[\nabla_x^2 F(u, X)] \ge \bar{\lambda} > 0$ does not control
  the sample-dependent minimizer $\hat{u}_K$ when $\hat{u}_K$ correlates with $X_i$
  (witnessed by `counterexample_theorem9_sample_dependent_minimizer`).
  Here we establish the sharp sufficient form via a $u$-uniform empirical Laplacian lower envelope
  $\Lambda(\omega)$ with $\mathbb{E}[\Lambda] > 0$, specialized both to a $u$-uniform spatial
  envelope $\psi(x) \le \Delta_x F(u, x)$ ($\mathbb{E}[\psi(X)] \ge \bar{\lambda} > 0$) and to a
  pointwise positive Laplacian lower bound $\Delta_x F(u, x) \ge \bar{\lambda} > 0$.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2103_07553

/-! ### 1. Differentiable Objectives with Multi-Term Hölder Fréchet Derivative / Gradient -/
section FDerivHelpers
private lemma abs_sub_fderiv_le_of_fderiv_sum_holder {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {g : E → ℝ} (hg : Differentiable ℝ g) {L α : ι → ℝ}
    (hα : ∀ j, 0 ≤ α j)
    (hfderiv : ∀ x y, ‖fderiv ℝ g (x + y) - fderiv ℝ g x‖ ≤ ∑ j : ι, L j * ‖y‖ ^ α j) (x y : E) :
    |g (x + y) - g x - fderiv ℝ g x y| ≤ (∑ j : ι, |L j| * ‖y‖ ^ α j) * ‖y‖ := by
  let ψ : ℝ → ℝ := fun t ↦ g (x + t • y) - t * fderiv ℝ g x y
  let ψ' : ℝ → ℝ := fun t ↦ (fderiv ℝ g (x + t • y) - fderiv ℝ g x) y
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ g (x + s • y)) (fderiv ℝ g (x + t • y) y) t :=
      (hg (x + t • y)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const y).const_add x)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ g x y) (fderiv ℝ g x y) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ g x y)
    exact (h1.sub h2).congr_deriv (sub_apply _ _ y).symm
  have hψ_cont : Continuous ψ :=
    (hg.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      (continuous_id.mul continuous_const)
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one hψ_cont.continuousOn (fun t _ ↦ hψ_deriv t)
  have hval : g (x + y) - g x - fderiv ℝ g x y = ψ' c := by
    have hsub : ψ 1 - ψ 0 = g (x + y) - g x - fderiv ℝ g x y := by simp [ψ]; ring
    linarith [show (ψ 1 - ψ 0) / (1 - 0) = ψ 1 - ψ 0 by ring]
  rw [hval, ← Real.norm_eq_abs]
  refine ((fderiv ℝ g (x + c • y) - fderiv ℝ g x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right ((hfderiv x (c • y)).trans ?_) (norm_nonneg y))
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg hc.1.le, Real.mul_rpow hc.1.le (norm_nonneg y), ← mul_assoc]
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self (L j)) (Real.rpow_nonneg hc.1.le (α j))
  have h2 := (mul_le_mul_of_nonneg_left (Real.rpow_le_one hc.1.le hc.2.le (hα j))
    (abs_nonneg (L j))).trans_eq (mul_one _)
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg (norm_nonneg y) (α j))

private lemma abs_half_add_sub_le_of_fderiv_sum_holder {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {g : E → ℝ} (hg : Differentiable ℝ g) {L α : ι → ℝ}
    (hfderiv : ∀ x y, ‖fderiv ℝ g (x + y) - fderiv ℝ g x‖ ≤ ∑ j : ι, L j * ‖y‖ ^ α j) (x y : E) :
    |(1 / 2 : ℝ) * (g (x + y) + g (x - y)) - g x| ≤ (∑ j : ι, L j * ‖y‖ ^ α j) * ‖y‖ := by
  let Φ : ℝ → ℝ := fun t ↦ g (x + t • y) - g (x + (t - 1) • y)
  let Φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ g (x + t • y) - fderiv ℝ g (x + (t - 1) • y)) y
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ g (x + s • y)) (fderiv ℝ g (x + t • y) y) t :=
      (hg (x + t • y)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const y).const_add x)
    have h2 : HasDerivAt (fun s : ℝ ↦ g (x + (s - 1) • y)) (fderiv ℝ g (x + (t - 1) • y) y) t :=
      (hg (x + (t - 1) • y)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (((hasDerivAt_id t).sub_const 1).smul_const y).const_add x)
    exact (h1.sub h2).congr_deriv (sub_apply _ _ y).symm
  have hΦ_cont : Continuous Φ :=
    (hg.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      (hg.continuous.comp
        (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)))
  obtain ⟨c, _, hslope⟩ :=
    exists_hasDerivAt_eq_slope Φ Φ' zero_lt_one hΦ_cont.continuousOn (fun t _ ↦ hΦ_deriv t)
  have hdiff_eq : g (x + y) + g (x - y) - 2 * g x = Φ' c := by
    have h01 : Φ 1 - Φ 0 = g (x + y) + g (x - y) - 2 * g x := by simp [Φ, sub_eq_add_neg]; ring
    linarith [show (Φ 1 - Φ 0) / (1 - 0) = Φ 1 - Φ 0 by ring]
  have hnorm_le : |Φ' c| ≤ (∑ j : ι, L j * ‖y‖ ^ α j) * ‖y‖ := by
    dsimp only [Φ']; rw [← Real.norm_eq_abs, show x + c • y = (x + (c - 1) • y) + y by module]
    exact ((fderiv ℝ g ((x + (c - 1) • y) + y) - fderiv ℝ g (x + (c - 1) • y)).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hfderiv (x + (c - 1) • y) y) (norm_nonneg y))
  have hsum_nonneg : 0 ≤ (∑ j : ι, L j * ‖y‖ ^ α j) * ‖y‖ :=
    mul_nonneg ((norm_nonneg _).trans (hfderiv x y)) (norm_nonneg y)
  rw [show (1 / 2 : ℝ) * (g (x + y) + g (x - y)) - g x =
    (1 / 2 : ℝ) * (g (x + y) + g (x - y) - 2 * g x) by ring, hdiff_eq, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

private lemma rpow_mul_norm_eq {a r : ℝ} (hr : 0 ≤ r) (ha : 0 < 1 + a) :
    r ^ a * r = r ^ (1 + a) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · rw [mul_zero, Real.zero_rpow ha.ne']
  · rw [← Real.rpow_add_one hpos.ne', add_comm]

private lemma integrable_coord_mul_of_hasPosFiniteSecondMoment {m : ℕ}
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (j : Fin m) :
    Integrable (fun z ↦ z.ofLp j * K z) volume := by
  refine (integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2
    ⟨zero_le_one, one_le_two⟩).mono'
    (((PiLp.continuous_apply 2 _ j).measurable).aestronglyMeasurable.mul
      hK.integrable.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg z), Real.rpow_one]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j) (hK.nonneg z)

private lemma integrable_and_integral_sub_smul_eq_self {m : ℕ} {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK : IsSymmetricDensityKernel K) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (x : EuclideanSpace ℝ (Fin m)) (h : ℝ)
    (hint : Integrable (fun z ↦ g (x + h • z) * K z) volume) :
    Integrable (fun z ↦ g (x - h • z) * K z) volume ∧
      ∫ z, g (x - h • z) * K z ∂volume = ∫ z, g (x + h • z) * K z ∂volume := by
  have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ g (x - h • z) * K z) =
      fun z ↦ g (x + h • (-z)) * K (-z) := by ext z; rw [smul_neg, ← sub_eq_add_neg, hK.symm z]
  rw [heq]
  exact ⟨(Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin m))))
      |>.integrable_comp_emb (Homeomorph.neg (EuclideanSpace ℝ (Fin m))).measurableEmbedding
      |>.mpr hint, integral_neg_eq_self (fun z ↦ g (x + h • z) * K z) volume⟩

private lemma integral_shift_mul_sub_eq_half_symm {m : ℕ} {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK : IsSymmetricDensityKernel K) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (x : EuclideanSpace ℝ (Fin m)) (h : ℝ)
    (hint_pos : Integrable (fun z ↦ g (x + h • z) * K z) volume) :
    Integrable (fun z ↦ ((1 / 2 : ℝ) * (g (x + h • z) + g (x - h • z)) - g x) * K z) volume ∧
      ∫ z, g (x + h • z) * K z ∂volume - g x =
        ∫ z, ((1 / 2 : ℝ) * (g (x + h • z) + g (x - h • z)) - g x) * K z ∂volume := by
  obtain ⟨hint_neg, hint_eq⟩ := integrable_and_integral_sub_smul_eq_self hK x h hint_pos
  have hint_c := hK.integrable.const_mul (g x)
  have hint_pn : Integrable (fun z ↦
      (1 / 2 : ℝ) * (g (x + h • z) * K z) + (1 / 2 : ℝ) * (g (x - h • z) * K z)) volume :=
    (hint_pos.const_mul (1 / 2)).add (hint_neg.const_mul (1 / 2))
  have heq : (fun z ↦ ((1 / 2 : ℝ) * (g (x + h • z) + g (x - h • z)) - g x) * K z) = fun z ↦
      ((1 / 2 : ℝ) * (g (x + h • z) * K z) + (1 / 2 : ℝ) * (g (x - h • z) * K z)) -
        g x * K z := by ext z; ring
  refine ⟨(hint_pn.sub hint_c).congr (ae_of_all _ fun z ↦ (congrFun heq z).symm), ?_⟩
  rw [heq, integral_sub hint_pn hint_c,
    integral_add (hint_pos.const_mul (1 / 2)) (hint_neg.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul, integral_const_mul, hint_eq, hK.integral_eq_one]
  ring

private lemma abs_half_symm_mul_kernel_le {m : ℕ} {ι : Type*} [Fintype ι]
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK : IsSymmetricDensityKernel K)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Differentiable ℝ g) {L α : ι → ℝ}
    (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 1)
    (hfderiv : ∀ x y, ‖fderiv ℝ g (x + y) - fderiv ℝ g x‖ ≤ ∑ j : ι, L j * ‖y‖ ^ α j)
    (x z : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : 0 ≤ h) :
    |((1 / 2 : ℝ) * (g (x + h • z) + g (x - h • z)) - g x) * K z| ≤
      ∑ j : ι, (L j * h ^ (1 + α j)) * (‖z‖ ^ (1 + α j) * K z) := by
  rw [abs_mul, abs_of_nonneg (hK.nonneg z)]
  have hsum_eq : ∑ j : ι, (L j * h ^ (1 + α j)) * (‖z‖ ^ (1 + α j) * K z) =
      ((∑ j : ι, L j * ‖h • z‖ ^ α j) * ‖h • z‖) * K z := by
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrp : h ^ (1 + α j) * ‖z‖ ^ (1 + α j) = ‖h • z‖ ^ α j * ‖h • z‖ := by
      rw [rpow_mul_norm_eq (norm_nonneg (h • z)) (by linarith [(hα j).1]), norm_smul,
        Real.norm_of_nonneg hh, Real.mul_rpow hh (norm_nonneg z)]
    calc (L j * h ^ (1 + α j)) * (‖z‖ ^ (1 + α j) * K z)
        = L j * K z * (h ^ (1 + α j) * ‖z‖ ^ (1 + α j)) := by ring
      _ = L j * K z * (‖h • z‖ ^ α j * ‖h • z‖) := by rw [hrp]
      _ = L j * ‖h • z‖ ^ α j * ‖h • z‖ * K z := by ring
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_right
    (abs_half_add_sub_le_of_fderiv_sum_holder hg hfderiv x (h • z)) (hK.nonneg z)
end FDerivHelpers

section FDerivConvolution
variable {Θ : Type*} {m : ℕ} {ι : Type*} [Fintype ι] {K : EuclideanSpace ℝ (Fin m) → ℝ}

/-- Under `IsSymmetricDensityKernel K`, `HasPosFiniteSecondMoment K`, `Differentiable ℝ g`, and
$\|D g(x + y) - D g(x)\| \le \sum_{j \in \iota} L_j \|y\|^{\alpha_j}$ with $\alpha_j \in (0, 1]$,
$z \mapsto g(x + h z) K(z)$ is Lebesgue integrable for all $x \in \mathbb{R}^m$ and $h \in
\mathbb{R}$. -/
theorem integrable_shift_mul_of_fderiv_sum_holder (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : Differentiable ℝ g) {L α : ι → ℝ} (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 1)
    (hfderiv : ∀ x y, ‖fderiv ℝ g (x + y) - fderiv ℝ g x‖ ≤ ∑ j : ι, L j * ‖y‖ ^ α j)
    (x : EuclideanSpace ℝ (Fin m)) (h : ℝ) :
    Integrable (fun z ↦ g (x + h • z) * K z) volume := by
  have hm_shift : Measurable fun z : EuclideanSpace ℝ (Fin m) ↦ g (x + h • z) :=
    hg.continuous.measurable.comp
      ((measurable_const_add x).comp (continuous_const_smul h).measurable)
  have hint_lin := (integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2
    ⟨zero_le_one, one_le_two⟩).const_mul (‖fderiv ℝ g x‖ * |h|)
  have hint_sum : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      ∑ j : ι, (|L j| * |h| ^ (1 + α j)) * (‖z‖ ^ (1 + α j) * K z)) volume :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2
        ⟨by linarith [(hα j).1], by linarith [(hα j).2]⟩).const_mul (|L j| * |h| ^ (1 + α j))
  refine (((hK.integrable.const_mul |g x|).add hint_lin).add hint_sum).mono'
    (hm_shift.aestronglyMeasurable.mul hK.integrable.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg z)]; dsimp only [Pi.add_apply]
  have hsum_eq : ∑ j : ι, (|L j| * |h| ^ (1 + α j)) * (‖z‖ ^ (1 + α j) * K z) =
      ((∑ j : ι, |L j| * ‖h • z‖ ^ α j) * ‖h • z‖) * K z := by
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrp : |h| ^ (1 + α j) * ‖z‖ ^ (1 + α j) = ‖h • z‖ ^ α j * ‖h • z‖ := by
      rw [rpow_mul_norm_eq (norm_nonneg (h • z)) (by linarith [(hα j).1]), norm_smul,
        Real.norm_eq_abs, Real.mul_rpow (abs_nonneg h) (norm_nonneg z)]
    calc (|L j| * |h| ^ (1 + α j)) * (‖z‖ ^ (1 + α j) * K z)
        = |L j| * K z * (|h| ^ (1 + α j) * ‖z‖ ^ (1 + α j)) := by ring
      _ = |L j| * K z * (‖h • z‖ ^ α j * ‖h • z‖) := by rw [hrp]
      _ = |L j| * ‖h • z‖ ^ α j * ‖h • z‖ * K z := by ring
  have hlin_eq : (‖fderiv ℝ g x‖ * |h|) * (‖z‖ ^ (1 : ℝ) * K z) =
      (‖fderiv ℝ g x‖ * ‖h • z‖) * K z := by
    rw [Real.rpow_one, norm_smul, Real.norm_eq_abs]; ring
  rw [hlin_eq, hsum_eq, ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hK.nonneg z)
  have hrem := abs_sub_fderiv_le_of_fderiv_sum_holder hg (fun j ↦ (hα j).1.le) hfderiv x (h • z)
  have hclm : |fderiv ℝ g x (h • z)| ≤ ‖fderiv ℝ g x‖ * ‖h • z‖ := by
    simpa [Real.norm_eq_abs] using (fderiv ℝ g x).le_opNorm (h • z)
  have h1 := abs_add_le (g x + fderiv ℝ g x (h • z)) (g (x + h • z) - g x - fderiv ℝ g x (h • z))
  rw [show (g x + fderiv ℝ g x (h • z)) + (g (x + h • z) - g x - fderiv ℝ g x (h • z)) =
    g (x + h • z) by ring] at h1
  linarith [abs_add_le (g x) (fderiv ℝ g x (h • z))]

/-- For any symmetric probability density kernel $K$ on $\mathbb{R}^m$ with finite positive second
coordinate moments and any continuous linear functional $\ell : \mathbb{R}^m \to \mathbb{R}$,
$\int_{\mathbb{R}^m} \ell(z) K(z)\,dz = 0$. -/
theorem integral_clm_mul_eq_zero (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ∫ z, ℓ z * K z ∂volume = 0 := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have hexp : ∀ z : EuclideanSpace ℝ (Fin m),
      ℓ z * K z = ∑ j : Fin m, ℓ (b j) * (z.ofLp j * K z) := fun z ↦ by
    have hz : z = ∑ j : Fin m, z.ofLp j • b j := (b.sum_repr z).symm
    have hℓ : ℓ z = ∑ j : Fin m, z.ofLp j * ℓ (b j) := by
      rw [congrArg ℓ hz, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hℓ, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show (fun z ↦ ℓ z * K z) = _ from funext hexp, integral_finsetSum Finset.univ fun j _ ↦
    (integrable_coord_mul_of_hasPosFiniteSecondMoment hK hK2 j).const_mul _]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [integral_const_mul, hK.integral_coord_mul_eq_zero j, mul_zero]

/-- Under `IsSymmetricDensityKernel K`, `HasPosFiniteSecondMoment K`, `Differentiable ℝ g`, $h \ge
0$, and $\|D g(x + y) - D g(x)\| \le \sum_{j \in \iota} L_j \|y\|^{\alpha_j}$ with $\alpha_j \in
(0, 1]$, $|\int_{\mathbb{R}^m} g(x + h z) K(z)\,dz - g(x)| \le \sum_{j \in \iota} L_j
h^{1 + \alpha_j} \bar{m}_{1 + \alpha_j}(K)$. -/
theorem abs_integral_shift_mul_sub_le_of_fderiv_sum_holder (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : Differentiable ℝ g) {L α : ι → ℝ} (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 1)
    (hfderiv : ∀ x y, ‖fderiv ℝ g (x + y) - fderiv ℝ g x‖ ≤ ∑ j : ι, L j * ‖y‖ ^ α j)
    (x : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : 0 ≤ h) :
    |∫ z, g (x + h • z) * K z ∂volume - g x| ≤
      ∑ j : ι, L j * h ^ (1 + α j) * kernelAbsMoment K (1 + α j) := by
  have hint_pos := integrable_shift_mul_of_fderiv_sum_holder hK hK2 hg hα hfderiv x h
  obtain ⟨hint_half, hlhs_eq⟩ := integral_shift_mul_sub_eq_half_symm hK x h hint_pos
  have hint_term : ∀ j : ι,
      Integrable (fun z ↦ (L j * h ^ (1 + α j)) * (‖z‖ ^ (1 + α j) * K z)) volume := fun j ↦
    (integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2
      ⟨by linarith [(hα j).1], by linarith [(hα j).2]⟩).const_mul _
  have hrhs_eq : ∫ z, (∑ j : ι, (L j * h ^ (1 + α j)) * (‖z‖ ^ (1 + α j) * K z)) ∂volume =
      ∑ j : ι, L j * h ^ (1 + α j) * kernelAbsMoment K (1 + α j) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_term j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, ← kernelAbsMoment_apply]
  rw [hlhs_eq, ← Real.norm_eq_abs, ← hrhs_eq]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hint_half.norm
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_term j) fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_half_symm_mul_kernel_le hK hg hα hfderiv x z hh

/-- Sample-objective discrepancy bound under a multi-term Hölder Fréchet derivative modulus at
$u \in \Theta$: for $N > 0$ and $h \ge 0$, $|\hat{F}_{K, h}^{(N)}(u) -
\hat{F}_{\mathrm{SAA}}^{(N)}(u)| \le \sum_{j \in \iota} L_j h^{1 + \alpha_j}
\bar{m}_{1 + \alpha_j}(K)$. -/
theorem abs_kernelSampleObjective_sub_saaObjective_le_of_fderiv_sum_holder {N : ℕ} (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {u : Θ}
    (hdiff : Differentiable ℝ (F u)) {L α : ι → ℝ} (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 1)
    (hfderiv : ∀ x y, ‖fderiv ℝ (F u) (x + y) - fderiv ℝ (F u) x‖ ≤ ∑ j : ι, L j * ‖y‖ ^ α j)
    {h : ℝ} (hh : 0 ≤ h) :
    |kernelSampleObjective K h ξ F u - saaObjective ξ F u| ≤
      ∑ j : ι, L j * h ^ (1 + α j) * kernelAbsMoment K (1 + α j) := by
  rw [kernelSampleObjective_apply, saaObjective_apply, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i _ ↦ abs_integral_shift_mul_sub_le_of_fderiv_sum_holder hK hK2 hdiff hα hfderiv (ξ i) hh))
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

private lemma abs_kernelOptVal_sub_saaOptVal_le_of_uniform_bound {N : ℕ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin m)} {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    {h C : ℝ} (hC : 0 ≤ C) (hbdd : U.Nonempty → BddBelow (saaObjective ξ F '' U))
    (hbound : ∀ u ∈ U, |kernelSampleObjective K h ξ F u - saaObjective ξ F u| ≤ C) :
    |kernelOptVal K h ξ U F - saaOptVal ξ U F| ≤ C := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simpa [kernelOptVal_def, saaOptVal_def] using hC
  · rcases hbdd hU with ⟨b, hb⟩
    have hbdd_kern : BddBelow (kernelSampleObjective K h ξ F '' U) :=
      ⟨b - C, forall_mem_image.mpr fun u hu ↦ by
        linarith [hb ⟨u, hu, rfl⟩, (abs_le.mp (hbound u hu)).1]⟩
    have hlo : saaOptVal ξ U F - C ≤ kernelOptVal K h ξ U F := le_kernelOptVal hU fun u hu ↦ by
      linarith [saaOptVal_le_saaObjective (hbdd hU) hu, (abs_le.mp (hbound u hu)).1]
    have hhi : kernelOptVal K h ξ U F - C ≤ saaOptVal ξ U F := le_saaOptVal hU fun u hu ↦ by
      linarith [kernelOptVal_le_kernelSampleObjective hbdd_kern hu, (abs_le.mp (hbound u hu)).2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Samplewise optimal-value discrepancy bound** (valid for all $h \ge 0$, without requiring SAA
or kernel minimizer attainment): if $N > 0$, $F(u, \cdot)$ is differentiable on $\mathbb{R}^m$ for
all $u \in U$ with $\|D_x F(u, x + y) - D_x F(u, x)\| \le \sum_{j \in \iota} L_j \|y\|^{\alpha_j}$
($L_j \ge 0$, $\alpha_j \in (0, 1]$), and $\hat{F}_{\mathrm{SAA}}^{(N)}$ is bounded below on
nonempty $U$, then $|\theta_K^{(N)} - \theta_{\mathrm{SAA}}^{(N)}| \le \sum_{j \in \iota} L_j
h^{1 + \alpha_j} \bar{m}_{1 + \alpha_j}(K)$. -/
theorem abs_kernelOptVal_sub_saaOptVal_le_of_fderiv_sum_holder {N : ℕ} (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hdiff : ∀ u ∈ U, Differentiable ℝ (F u)) {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j)
    (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 1)
    (hfderiv : ∀ u ∈ U, ∀ x y, ‖fderiv ℝ (F u) (x + y) - fderiv ℝ (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j) {h : ℝ} (hh : 0 ≤ h)
    (hbdd : U.Nonempty → BddBelow (saaObjective ξ F '' U)) :
    |kernelOptVal K h ξ U F - saaOptVal ξ U F| ≤
      ∑ j : ι, L j * h ^ (1 + α j) * kernelAbsMoment K (1 + α j) :=
  abs_kernelOptVal_sub_saaOptVal_le_of_uniform_bound
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (hL j) (Real.rpow_nonneg hh _)) (kernelAbsMoment_nonneg hK.nonneg _)) hbdd
    fun u hu ↦ abs_kernelSampleObjective_sub_saaObjective_le_of_fderiv_sum_holder hN hK hK2 ξ
      (hdiff u hu) hα (hfderiv u hu) hh

/-- **Single-power samplewise optimal-value discrepancy bound on $h \in (0, 1]$**: with
$\alpha_{\min} = \min_{j \in \iota} \alpha_j \in (0, 1]$, $|\theta_K^{(N)} -
\theta_{\mathrm{SAA}}^{(N)}| \le (\sum_{j \in \iota} L_j \bar{m}_{1 + \alpha_j}(K))
h^{1 + \alpha_{\min}}$ on $(0, 1]$ without requiring minimizer attainment. -/
theorem abs_kernelOptVal_sub_saaOptVal_le_rpow_of_fderiv_sum_holder [Nonempty ι] {N : ℕ}
    (hN : 0 < N) (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hdiff : ∀ u ∈ U, Differentiable ℝ (F u)) {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j)
    (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 1)
    (hfderiv : ∀ u ∈ U, ∀ x y, ‖fderiv ℝ (F u) (x + y) - fderiv ℝ (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j) {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1)
    (hbdd : U.Nonempty → BddBelow (saaObjective ξ F '' U)) :
    (Finset.univ.inf' Finset.univ_nonempty α) ∈ Ioc (0 : ℝ) 1 ∧
      |kernelOptVal K h ξ U F - saaOptVal ξ U F| ≤
        (∑ j : ι, L j * kernelAbsMoment K (1 + α j)) *
          h ^ (1 + Finset.univ.inf' Finset.univ_nonempty α) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  refine ⟨⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ (hα j).1,
    (Finset.inf'_le α (Finset.mem_univ j₀)).trans (hα j₀).2⟩, ?_⟩
  refine (abs_kernelOptVal_sub_saaOptVal_le_of_fderiv_sum_holder hN hK hK2 ξ hdiff hL hα hfderiv
    hh.1.le hbdd).trans ?_
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show L j * h ^ (1 + α j) * kernelAbsMoment K (1 + α j) =
    (L j * kernelAbsMoment K (1 + α j)) * h ^ (1 + α j) by ring]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
      (by linarith [Finset.inf'_le α (Finset.mem_univ j)]))
    (mul_nonneg (hL j) (kernelAbsMoment_nonneg hK.nonneg _))
end FDerivConvolution

section SmoothStochasticBounds
variable {Θ Ω : Type*} {m N : ℕ} {ι : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (EuclideanSpace ℝ (Fin m))}
  {K : EuclideanSpace ℝ (Fin m) → ℝ}

private lemma sqrt_integral_sq_le_add_of_ae_abs_le_const {f g : Ω → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ ω ∂μ, |f ω| ≤ |g ω| + C) :
    (∫ ω, (f ω) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤ (∫ ω, (g ω) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + C := by
  simp_rw [← Real.sqrt_eq_rpow]
  have hg_abs : Integrable (fun ω ↦ |g ω|) μ :=
    (hg.norm.integrable one_le_two).congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  let m_g : ℝ := ∫ ω, |g ω| ∂μ
  let s_g : ℝ := √(∫ ω, (g ω) ^ 2 ∂μ)
  have hs_g_sq : s_g ^ 2 = ∫ ω, (g ω) ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hm_le_s : m_g ≤ s_g := by
    have hvar : 0 ≤ ∫ ω, (|g ω| - m_g) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (|g ω| - m_g) ^ 2) = fun ω ↦ (g ω) ^ 2 - (2 * m_g) * |g ω| + m_g ^ 2 := by
      ext ω; have hsq : |g ω| ^ 2 = (g ω) ^ 2 := sq_abs (g ω); linear_combination hsq
    have hint_diff : Integrable (fun ω ↦ (g ω) ^ 2 - (2 * m_g) * |g ω|) μ :=
      hg.integrable_sq.sub (hg_abs.const_mul (2 * m_g))
    rw [hexp, integral_add hint_diff (integrable_const (m_g ^ 2)),
      integral_sub hg.integrable_sq (hg_abs.const_mul (2 * m_g)), integral_const_mul,
      integral_const, probReal_univ, one_smul, ← hs_g_sq] at hvar
    change 0 ≤ s_g ^ 2 - 2 * m_g * m_g + m_g ^ 2 at hvar
    nlinarith [Real.sqrt_nonneg (∫ ω, (g ω) ^ 2 ∂μ)]
  have hae_sq : (fun ω ↦ (f ω) ^ 2) ≤ᵐ[μ] fun ω ↦ (g ω) ^ 2 + (2 * C) * |g ω| + C ^ 2 := by
    filter_upwards [hbound] with ω hω
    have h1 : |f ω| ^ 2 ≤ (|g ω| + C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hω 2
    rw [sq_abs] at h1; linarith [sq_abs (g ω)]
  have hint_mid : Integrable (fun ω ↦ (g ω) ^ 2 + (2 * C) * |g ω|) μ :=
    hg.integrable_sq.add (hg_abs.const_mul (2 * C))
  have hint_le := integral_mono_ae hf.integrable_sq (hint_mid.add (integrable_const (C ^ 2))) hae_sq
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_add hint_mid (integrable_const (C ^ 2)),
    integral_add hg.integrable_sq (hg_abs.const_mul (2 * C)), integral_const_mul, integral_const,
    probReal_univ, one_smul, ← hs_g_sq] at hint_le
  change ∫ ω, (f ω) ^ 2 ∂μ ≤ s_g ^ 2 + 2 * C * m_g + C ^ 2 at hint_le
  exact (Real.sqrt_le_sqrt (by nlinarith : ∫ ω, (f ω) ^ 2 ∂μ ≤ (s_g + C) ^ 2)).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) hC))

private lemma four_part_bounds_of_ae_abs_sub_le {θ_K θ_S : Ω → ℝ} {θ C : ℝ} (hC : 0 ≤ C)
    (hmem_S : MemLp θ_S 2 μ) (hmem_K : MemLp θ_K 2 μ) (hae : ∀ᵐ ω ∂μ, |θ_K ω - θ_S ω| ≤ C) :
    (∀ᵐ ω ∂μ, |θ_K ω - θ| ≤ |θ_S ω - θ| + C) ∧
      (|∫ ω, θ_K ω ∂μ - θ| ≤ |∫ ω, θ_S ω ∂μ - θ| + C) ∧
      ((∫ ω, (θ_K ω - ∫ ω', θ_K ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + 2 * C) ∧
      ((∫ ω, (θ_K ω - θ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - θ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + C) := by
  have hint_K : Integrable θ_K μ := hmem_K.integrable one_le_two
  have hint_S : Integrable θ_S μ := hmem_S.integrable one_le_two
  have hae_err : ∀ᵐ ω ∂μ, |θ_K ω - θ| ≤ |θ_S ω - θ| + C := by
    filter_upwards [hae] with ω hω
    have htri := abs_add_le (θ_K ω - θ_S ω) (θ_S ω - θ); rw [sub_add_sub_cancel] at htri; linarith
  have hmean_diff : |∫ ω, θ_K ω ∂μ - ∫ ω, θ_S ω ∂μ| ≤ C := by
    rw [← integral_sub hint_K hint_S, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle := integral_mono_ae (hint_K.sub hint_S).norm (integrable_const C)
      (hae.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)
    rwa [integral_const, probReal_univ, one_smul] at hle
  have hbias : |∫ ω, θ_K ω ∂μ - θ| ≤ |∫ ω, θ_S ω ∂μ - θ| + C := by
    have htri := abs_add_le (∫ ω, θ_K ω ∂μ - ∫ ω, θ_S ω ∂μ) (∫ ω, θ_S ω ∂μ - θ)
    rw [sub_add_sub_cancel] at htri; linarith
  have hae_cent : ∀ᵐ ω ∂μ, |θ_K ω - ∫ ω', θ_K ω' ∂μ| ≤ |θ_S ω - ∫ ω', θ_S ω' ∂μ| + 2 * C := by
    filter_upwards [hae] with ω hω
    have hd : |(θ_K ω - ∫ ω', θ_K ω' ∂μ) - (θ_S ω - ∫ ω', θ_S ω' ∂μ)| ≤ 2 * C := by
      rw [show (θ_K ω - ∫ ω', θ_K ω' ∂μ) - (θ_S ω - ∫ ω', θ_S ω' ∂μ) =
        (θ_K ω - θ_S ω) - (∫ ω', θ_K ω' ∂μ - ∫ ω', θ_S ω' ∂μ) by ring]
      exact (abs_sub _ _).trans (by linarith)
    linarith [abs_sub_abs_le_abs_sub (θ_K ω - ∫ ω', θ_K ω' ∂μ) (θ_S ω - ∫ ω', θ_S ω' ∂μ)]
  exact ⟨hae_err, hbias,
    sqrt_integral_sq_le_add_of_ae_abs_le_const (hmem_K.sub (memLp_const _))
      (hmem_S.sub (memLp_const _)) (by linarith) hae_cent,
    sqrt_integral_sq_le_add_of_ae_abs_le_const (hmem_K.sub (memLp_const _))
      (hmem_S.sub (memLp_const _)) hC hae_err⟩

/-- **Explicit smooth non-convex kernel bias, standard deviation, and RMSE comparison bounds** on
$h \in (0, 1]$ under a uniform multi-term Hölder Fréchet derivative modulus across $u \in U$ when
$\theta_{\mathrm{SAA}}^{(N)}, \theta_K^{(N)} \in L^2(\mu)$. -/
theorem smooth_fderiv_kernel_bias_deviation_rmse_bounds [Nonempty ι] (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} (hdiff : ∀ u ∈ U, Differentiable ℝ (F u))
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 1)
    (hfderiv : ∀ u ∈ U, ∀ x y, ‖fderiv ℝ (F u) (x + y) - fderiv ℝ (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j) {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1)
    (hbdd_saa : ∀ᵐ ω ∂μ, U.Nonempty → BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hmem_saa : MemLp (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) 2 μ)
    (hmem_kern : MemLp (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) 2 μ) :
    (let L_tot := ∑ j : ι, L j * kernelAbsMoment K (1 + α j)
    let α_min := Finset.univ.inf' Finset.univ_nonempty α
    let θ_K : Ω → ℝ := fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F
    let θ_S : Ω → ℝ := fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F
    (∀ᵐ ω ∂μ, |θ_K ω - stochOptVal P U F| ≤
      |θ_S ω - stochOptVal P U F| + L_tot * h ^ (1 + α_min)) ∧
    (|∫ ω, θ_K ω ∂μ - stochOptVal P U F| ≤
      |∫ ω, θ_S ω ∂μ - stochOptVal P U F| + L_tot * h ^ (1 + α_min)) ∧
    ((∫ ω, (θ_K ω - ∫ ω', θ_K ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
      (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + 2 * L_tot * h ^ (1 + α_min)) ∧
    ((∫ ω, (θ_K ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
      (∫ ω, (θ_S ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_tot * h ^ (1 + α_min))) := by
  intro L_tot α_min θ_K θ_S
  have hC : 0 ≤ L_tot * h ^ (1 + α_min) := mul_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hL j) (kernelAbsMoment_nonneg hK.nonneg _))
    (Real.rpow_nonneg hh.1.le _)
  have hae : ∀ᵐ ω ∂μ, |θ_K ω - θ_S ω| ≤ L_tot * h ^ (1 + α_min) := hbdd_saa.mono fun ω hω ↦
    (abs_kernelOptVal_sub_saaOptVal_le_rpow_of_fderiv_sum_holder hN hK hK2 (fun i ↦ X_seq i ω)
      hdiff hL hα hfderiv hh hω).2
  simpa only [mul_assoc] using
    four_part_bounds_of_ae_abs_sub_le (θ := stochOptVal P U F) hC hmem_saa hmem_kern hae

/-- **Existential smooth non-convex kernel comparison bounds on $h \in (0, 1)$**: under a uniform
multi-term Hölder Fréchet derivative modulus on $U$ ($L_j \ge 0$, $\alpha_j \in (0, 1]$), there
exist $\alpha_{\min} \in (0, 1]$ and $L_{\mathrm{bound}} > 0$ such that the almost-sure error,
bias-magnitude, standard-deviation, and RMSE bounds hold for all $h \in (0, 1)$. -/
theorem exists_pos_smooth_fderiv_kernel_bounds (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} (hdiff : ∀ u ∈ U, Differentiable ℝ (F u))
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 1)
    (hfderiv : ∀ u ∈ U, ∀ x y, ‖fderiv ℝ (F u) (x + y) - fderiv ℝ (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j)
    (hbdd_saa : ∀ᵐ ω ∂μ, U.Nonempty → BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hmem_saa : MemLp (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) 2 μ)
    (hmem_kern : ∀ h ∈ Ioo (0 : ℝ) 1,
      MemLp (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) 2 μ) :
    let θ_S : Ω → ℝ := fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F
    let θ_K : ℝ → Ω → ℝ := fun h ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F
    ∃ α_min ∈ Ioc (0 : ℝ) 1, ∃ L_bound > 0, ∀ h ∈ Ioo (0 : ℝ) 1,
      (∀ᵐ ω ∂μ, |θ_K h ω - stochOptVal P U F| ≤
        |θ_S ω - stochOptVal P U F| + L_bound * h ^ (1 + α_min)) ∧
      (|∫ ω, θ_K h ω ∂μ - stochOptVal P U F| ≤
        |∫ ω, θ_S ω ∂μ - stochOptVal P U F| + L_bound * h ^ (1 + α_min)) ∧
      ((∫ ω, (θ_K h ω - ∫ ω', θ_K h ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + 2 * L_bound * h ^ (1 + α_min)) ∧
      ((∫ ω, (θ_K h ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_bound * h ^ (1 + α_min)) := by
  intro θ_S θ_K
  by_cases hι : Nonempty ι
  · have ⟨j₀⟩ := hι
    let L_tot : ℝ := ∑ j : ι, L j * kernelAbsMoment K (1 + α j)
    let L_b : ℝ := max 1 L_tot
    let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty α
    refine ⟨α_min, ⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ (hα j).1,
      (Finset.inf'_le α (Finset.mem_univ j₀)).trans (hα j₀).2⟩, L_b,
      lt_of_lt_of_le zero_lt_one (le_max_left 1 L_tot), fun h hh ↦ ?_⟩
    have hae : ∀ᵐ ω ∂μ, |θ_K h ω - θ_S ω| ≤ L_b * h ^ (1 + α_min) := hbdd_saa.mono fun ω hω ↦
      ((abs_kernelOptVal_sub_saaOptVal_le_rpow_of_fderiv_sum_holder hN hK hK2 (fun i ↦ X_seq i ω)
        hdiff hL hα hfderiv ⟨hh.1, hh.2.le⟩ hω).2).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 L_tot) (Real.rpow_nonneg hh.1.le _))
    simpa only [mul_assoc] using four_part_bounds_of_ae_abs_sub_le (θ := stochOptVal P U F)
      (mul_nonneg (zero_le_one.trans (le_max_left 1 L_tot)) (Real.rpow_nonneg hh.1.le _))
      hmem_saa (hmem_kern h hh) hae
  · have hemp : (Finset.univ : Finset ι) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hι)
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩, 1, zero_lt_one, fun h hh ↦ ?_⟩
    have hae : ∀ᵐ ω ∂μ, |θ_K h ω - θ_S ω| ≤ 1 * h ^ (1 + (1 : ℝ)) := hbdd_saa.mono fun ω hω ↦ by
      have h0 := abs_kernelOptVal_sub_saaOptVal_le_of_fderiv_sum_holder hN hK hK2
        (fun i ↦ X_seq i ω) hdiff hL hα hfderiv hh.1.le hω
      rw [hemp, Finset.sum_empty] at h0
      exact h0.trans (mul_nonneg zero_le_one (Real.rpow_nonneg hh.1.le _))
    simpa only [mul_assoc] using four_part_bounds_of_ae_abs_sub_le (θ := stochOptVal P U F)
      (mul_nonneg zero_le_one (Real.rpow_nonneg hh.1.le _)) hmem_saa (hmem_kern h hh) hae

private lemma norm_gradient_sub_eq_norm_fderiv_sub (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖gradient g x - gradient g y‖ = ‖fderiv ℝ g x - fderiv ℝ g y‖ := by
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
  calc ‖gradient g x - gradient g y‖ = ‖D (gradient g x - gradient g y)‖ := (D.norm_map _).symm
    _ = ‖D (gradient g x) - D (gradient g y)‖ := by rw [map_sub]
    _ = ‖fderiv ℝ g x - fderiv ℝ g y‖ := by simp [D]

/-- **Hilbert `gradient` bridge for smooth non-convex kernel comparison bounds**: under a uniform
multi-term Hölder modulus on the Euclidean gradient $\|\nabla_x F(u, x + y) - \nabla_x F(u, x)\|
\le \sum_{j \in \iota} L_j \|y\|^{\alpha_j}$ ($L_j \ge 0$, $\alpha_j \in (0, 1]$), there exist
$\alpha_{\min} \in (0, 1]$ and $L_{\mathrm{bound}} > 0$ satisfying all four comparison bounds on
$h \in (0, 1)$. -/
theorem exists_pos_smooth_gradient_kernel_bounds (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} (hdiff : ∀ u ∈ U, Differentiable ℝ (F u))
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 1)
    (hgrad : ∀ u ∈ U, ∀ x y, ‖gradient (F u) (x + y) - gradient (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j)
    (hbdd_saa : ∀ᵐ ω ∂μ, U.Nonempty → BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hmem_saa : MemLp (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) 2 μ)
    (hmem_kern : ∀ h ∈ Ioo (0 : ℝ) 1,
      MemLp (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) 2 μ) :
    let θ_S : Ω → ℝ := fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F
    let θ_K : ℝ → Ω → ℝ := fun h ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F
    ∃ α_min ∈ Ioc (0 : ℝ) 1, ∃ L_bound > 0, ∀ h ∈ Ioo (0 : ℝ) 1,
      (∀ᵐ ω ∂μ, |θ_K h ω - stochOptVal P U F| ≤
        |θ_S ω - stochOptVal P U F| + L_bound * h ^ (1 + α_min)) ∧
      (|∫ ω, θ_K h ω ∂μ - stochOptVal P U F| ≤
        |∫ ω, θ_S ω ∂μ - stochOptVal P U F| + L_bound * h ^ (1 + α_min)) ∧
      ((∫ ω, (θ_K h ω - ∫ ω', θ_K h ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + 2 * L_bound * h ^ (1 + α_min)) ∧
      ((∫ ω, (θ_K h ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_bound * h ^ (1 + α_min)) :=
  exists_pos_smooth_fderiv_kernel_bounds hN hK hK2 hdiff hL hα
    (fun u hu x y ↦ (norm_gradient_sub_eq_norm_fderiv_sub (F u) (x + y) x).symm.trans_le
      (hgrad u hu x y)) hbdd_saa hmem_saa hmem_kern

private lemma measurable_sInf_on_isCompact [PseudoMetricSpace Θ] {U : Set Θ} (hU : IsCompact U)
    {Φ : Ω → Θ → ℝ} (hcont : ∀ ω, ContinuousOn (Φ ω) U)
    (hmeas : ∀ u ∈ U, Measurable fun ω ↦ Φ ω u) : Measurable fun ω ↦ sInf (Φ ω '' U) := by
  have := hU.totallyBounded.isSeparable.separableSpace
  obtain ⟨D₀, hD₀_c, hD₀_d⟩ := TopologicalSpace.exists_countable_dense ↥U
  let D : Set Θ := Subtype.val '' D₀
  have hD_sub : D ⊆ U := Subtype.coe_image_subset U D₀
  have hsInf : ∀ ω, sInf (Φ ω '' U) = sInf ((fun u ↦ Φ ω u) '' D) := fun ω ↦ by
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · rw [subset_empty_iff.mp hD_sub]
    · have : Nonempty ↥U := hUne.to_subtype
      have hbddU := (hU.image_of_continuousOn (hcont ω)).bddBelow
      have hsub := closure_minimal (fun y hy ↦ csInf_le (hbddU.mono (image_mono hD_sub))
          ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩)
        (isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp (hcont ω)))
      exact le_antisymm
        (csInf_le_csInf hbddU ((hD₀_d.nonempty.image Subtype.val).image (Φ ω)) (image_mono hD_sub))
        (le_csInf (hUne.image (Φ ω)) (forall_mem_image.mpr fun u hu ↦
          hsub (by simp [hD₀_d.closure_eq] : (⟨u, hu⟩ : ↥U) ∈ closure D₀)))
  exact (funext hsInf) ▸
    Measurable.sInf (hD₀_c.image Subtype.val) fun u hu ↦ hmeas u (hD_sub hu)

private lemma measurable_integral_kernel_shift (hK_meas : AEStronglyMeasurable K volume)
    {F_u : EuclideanSpace ℝ (Fin m) → ℝ} (hFu : Measurable F_u) (h : ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin m) ↦ ∫ z, F_u (x + h • z) * K z ∂volume := by
  let K₀ := hK_meas.mk K
  have hp : Measurable fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      F_u (p.1 + h • p.2) * K₀ p.2 :=
    (hFu.comp (continuous_fst.add ((continuous_const_smul h).comp continuous_snd)).measurable).mul
      (hK_meas.measurable_mk.comp measurable_snd)
  exact (funext fun x ↦ integral_congr_ae
    (hK_meas.ae_eq_mk.mono fun z hz ↦ congrArg (F_u (x + h • z) * ·) hz)) ▸
    hp.stronglyMeasurable.integral_prod_right'.measurable

private lemma continuousOn_kernelSampleObjective_of_fderiv_sum_holder [TopologicalSpace Θ]
    [FirstCountableTopology Θ] (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} (hdiff : ∀ u ∈ U, Differentiable ℝ (F u))
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) {L α : ι → ℝ} (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 1)
    (hfderiv : ∀ u ∈ U, ∀ x y, ‖fderiv ℝ (F u) (x + y) - fderiv ℝ (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j) {h : ℝ} (hh : 0 ≤ h) (ξ : Fin N → EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (kernelSampleObjective K h ξ F) U := by
  have hdom_int : Integrable (fun z ↦
      ∑ j : ι, (L j * h ^ (1 + α j)) * (‖z‖ ^ (1 + α j) * K z)) volume :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2
        ⟨by linarith [(hα j).1], by linarith [(hα j).2]⟩).const_mul _
  have hterm : ∀ i : Fin N, ContinuousOn (fun u ↦ ∫ z, F u (ξ i + h • z) * K z ∂volume) U :=
    fun i ↦ by
      let G : Θ → EuclideanSpace ℝ (Fin m) → ℝ := fun u z ↦
        ((1 / 2 : ℝ) * (F u (ξ i + h • z) + F u (ξ i - h • z)) - F u (ξ i)) * K z
      have hG_car : IsCaratheodoryFamilyOn volume U G := isCaratheodoryFamilyOn_iff.mpr
        ⟨fun u hu ↦ ((continuous_const.mul (((hdiff u hu).continuous.comp
            (continuous_const.add (continuous_const_smul h))).add ((hdiff u hu).continuous.comp
              (continuous_const.sub (continuous_const_smul h))))).sub
            continuous_const).measurable.aemeasurable.mul hK.integrable.aemeasurable,
         fun z ↦ ((continuousOn_const.mul ((hcont (ξ i + h • z)).add
            (hcont (ξ i - h • z)))).sub (hcont (ξ i))).mul continuousOn_const⟩
      refine ((hG_car.continuousOn_integral hdom_int fun u hu ↦ ae_of_all _ fun z ↦
          abs_half_symm_mul_kernel_le hK (hdiff u hu) hα (hfderiv u hu) (ξ i) z hh).add
          (hcont (ξ i))).congr fun u hu ↦ ?_
      have heq := (integral_shift_mul_sub_eq_half_symm hK (ξ i) h
        (integrable_shift_mul_of_fderiv_sum_holder hK hK2 (hdiff u hu) hα (hfderiv u hu)
          (ξ i) h)).2
      dsimp only [Pi.add_apply, G]; linarith
  exact funext (kernelSampleObjective_apply K h ξ F) ▸
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦ hterm i)

/-- **Turnkey smooth non-convex kernel comparison theorem on compact $U$**: under compact
$U \subseteq \Theta$, $|F(u, x)| \le g(x)$ with $g \in L^2(P)$, parameter continuity, and a uniform
multi-term Hölder Fréchet derivative modulus on $U$, boundedness below and $L^2(\mu)$ regularity of
$\theta_{\mathrm{SAA}}^{(N)}$ and $\theta_K^{(N)}$ hold automatically and all four explicit
$(L_{\mathrm{tot}}, \alpha_{\min})$ bounds hold on $h \in (0, 1]$. -/
theorem smooth_fderiv_kernel_bounds_of_isCompact [PseudoMetricSpace Θ] [Nonempty ι] (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hX : ∀ i, Measurable (X_seq i))
    (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ} (hU : IsCompact U)
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hdiff : ∀ u ∈ U, Differentiable ℝ (F u)) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    (hg : MemLp g 2 P) (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x)
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 1)
    (hfderiv : ∀ u ∈ U, ∀ x y, ‖fderiv ℝ (F u) (x + y) - fderiv ℝ (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j) {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) :
    (let L_tot := ∑ j : ι, L j * kernelAbsMoment K (1 + α j)
    let α_min := Finset.univ.inf' Finset.univ_nonempty α
    let θ_K : Ω → ℝ := fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F
    let θ_S : Ω → ℝ := fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F
    (∀ᵐ ω ∂μ, |θ_K ω - stochOptVal P U F| ≤
      |θ_S ω - stochOptVal P U F| + L_tot * h ^ (1 + α_min)) ∧
    (|∫ ω, θ_K ω ∂μ - stochOptVal P U F| ≤
      |∫ ω, θ_S ω ∂μ - stochOptVal P U F| + L_tot * h ^ (1 + α_min)) ∧
    ((∫ ω, (θ_K ω - ∫ ω', θ_K ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
      (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + 2 * L_tot * h ^ (1 + α_min)) ∧
    ((∫ ω, (θ_K ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
      (∫ ω, (θ_S ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_tot * h ^ (1 + α_min))) := by
  have hF_meas : ∀ u ∈ U, Measurable (F u) := fun u hu ↦ (hdiff u hu).continuous.measurable
  have hbdd_det : ∀ ω, BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U) :=
    fun ω ↦ (hU.image_of_continuousOn (continuousOn_saaObjective hcont _)).bddBelow
  have hmem_saa : MemLp (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) 2 μ :=
    memLp_saaOptVal hU hF_meas hcont hg hdom hX hident
  have hm_kern : Measurable fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F := by
    simp_rw [kernelOptVal_def]
    refine measurable_sInf_on_isCompact hU (fun ω ↦
      continuousOn_kernelSampleObjective_of_fderiv_sum_holder hK hK2 hdiff hcont hα hfderiv hh.1.le
        (fun i ↦ X_seq i ω)) fun u hu ↦ ?_
    exact (funext fun _ ↦ kernelSampleObjective_apply K h _ F u) ▸ measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_integral_kernel_shift hK.integrable.aestronglyMeasurable
          (hF_meas u hu) h).comp (hX i))
  let C_h : ℝ := ∑ j : ι, L j * h ^ (1 + α j) * kernelAbsMoment K (1 + α j)
  have hmem_kern : MemLp (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) 2 μ := by
    refine (hmem_saa.norm.add (memLp_const C_h)).mono' hm_kern.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hd := abs_kernelOptVal_sub_saaOptVal_le_of_fderiv_sum_holder hN hK hK2
      (fun i ↦ X_seq i ω) hdiff hL hα hfderiv hh.1.le fun _ ↦ hbdd_det ω
    have htri := abs_add_le (saaOptVal (fun i ↦ X_seq i ω) U F)
      (kernelOptVal K h (fun i ↦ X_seq i ω) U F - saaOptVal (fun i ↦ X_seq i ω) U F)
    rw [add_sub_cancel] at htri; dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  exact smooth_fderiv_kernel_bias_deviation_rmse_bounds hN hK hK2 hdiff hL hα hfderiv hh
    (ae_of_all _ fun ω _ ↦ hbdd_det ω) hmem_saa hmem_kern
end SmoothStochasticBounds

/-! ### 2. Twice Differentiable Non-Convex Objectives under `uniformBallKernel m` -/
section UniformBallIsotropyAndTaylor
private lemma uniformBallKernel_comp_linearIsometryEquiv {m : ℕ}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) : uniformBallKernel m (e z) = uniformBallKernel m z := by
  have hmem : e z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ↔
      z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, e.norm_map]
  by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
  · simp [uniformBallKernel_apply, hz, hmem.mpr hz]
  · simp [uniformBallKernel_apply, hz, hmem.not.mpr hz]

private lemma integrable_mul_uniformBallKernel_of_continuous {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Continuous φ) :
    Integrable (fun z ↦ φ z * uniformBallKernel m z) volume := by
  let B : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 1
  have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ φ z * uniformBallKernel m z) =
      B.indicator (fun z ↦ φ z * (volume.real B)⁻¹) := by
    ext z; by_cases hz : z ∈ B <;> simp [uniformBallKernel_apply, B, hz, mul_comm]
  exact heq ▸ (((hφ.mul continuous_const).continuousOn.integrableOn_compact
    (ProperSpace.isCompact_closedBall 0 1)).integrable_indicator measurableSet_closedBall)

private lemma integral_coord_mul_coord_uniformBallKernel_of_ne {m : ℕ} {j l : Fin m}
    (hjl : j ≠ l) : ∫ z, z.ofLp j * z.ofLp l * uniformBallKernel m z ∂volume = 0 := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin m ↦
      if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let φ : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ z.ofLp j * z.ofLp l * uniformBallKernel m z
  have hcomp : ∫ z, φ (e.toMeasurableEquiv z) ∂volume = ∫ z, φ z ∂volume :=
    (e.measurePreserving : MeasurePreserving e.toMeasurableEquiv volume volume).integral_comp' φ
  have he_eval : ∀ z : EuclideanSpace ℝ (Fin m), φ (e.toMeasurableEquiv z) = -φ z := fun z ↦ by
    have hj : (e z).ofLp j = -z.ofLp j := by simp [e, LinearIsometryEquiv.piLpCongrRight_apply]
    have hl : (e z).ofLp l = z.ofLp l := by
      simp [e, LinearIsometryEquiv.piLpCongrRight_apply, hjl.symm]
    change (e z).ofLp j * (e z).ofLp l * uniformBallKernel m (e z) = -φ z
    rw [hj, hl, uniformBallKernel_comp_linearIsometryEquiv e z]; dsimp only [φ]; ring
  simp_rw [he_eval, integral_neg] at hcomp; linarith

private lemma integral_sq_coord_uniformBallKernel {m : ℕ} (hm : 0 < m) (j : Fin m) :
    ∫ z, (z.ofLp j) ^ 2 * uniformBallKernel m z ∂volume =
      kernelAbsMoment (uniformBallKernel m) 2 / m := by
  have hswap_eq : ∀ l : Fin m, ∫ z, (z.ofLp l) ^ 2 * uniformBallKernel m z ∂volume =
      ∫ z, (z.ofLp j) ^ 2 * uniformBallKernel m z ∂volume := fun l ↦ by
    let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j l)
    let φ : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ (z.ofLp l) ^ 2 * uniformBallKernel m z
    have hcomp : ∫ z, φ (e.toMeasurableEquiv z) ∂volume = ∫ z, φ z ∂volume :=
      (e.measurePreserving : MeasurePreserving e.toMeasurableEquiv volume volume).integral_comp' φ
    have he_eval : ∀ z : EuclideanSpace ℝ (Fin m),
        φ (e.toMeasurableEquiv z) = (z.ofLp j) ^ 2 * uniformBallKernel m z := fun z ↦ by
      have hl : (e z).ofLp l = z.ofLp j := by
        change (Equiv.piCongrLeft' (fun _ : Fin m ↦ ℝ) (Equiv.swap j l) z.ofLp) l = z.ofLp j
        simp [Equiv.piCongrLeft'_apply]
      change ((e z).ofLp l) ^ 2 * uniformBallKernel m (e z) = _
      rw [hl, uniformBallKernel_comp_linearIsometryEquiv e z]
    simp_rw [he_eval] at hcomp; exact hcomp.symm
  have hK2 := hasPosFiniteSecondMoment_iff.mp (hasPosFiniteSecondMoment_uniformBallKernel m)
  have hsum : ∑ l : Fin m, ∫ z, (z.ofLp l) ^ 2 * uniformBallKernel m z ∂volume =
      kernelAbsMoment (uniformBallKernel m) 2 := by
    rw [← integral_finsetSum Finset.univ fun l _ ↦ (hK2 l).1, kernelAbsMoment_apply]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    rw [← Finset.sum_mul, EuclideanSpace.norm_eq, Real.rpow_two,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hswap_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hm.ne') (by linarith)

/-- **Unit-ball Hessian isotropy identity**: in positive dimension $m > 0$, for any
$g : \mathbb{R}^m \to \mathbb{R}$ and $x \in \mathbb{R}^m$,
$\int_{\mathbb{R}^m} D^2 g(x)[z, z] K_{\mathrm{ball}}(z)\,dz =
\frac{\bar{m}_2(K_{\mathrm{ball}})}{m} \Delta g(x)$. -/
theorem integral_iteratedFDeriv_two_uniformBallKernel_eq_laplacian {m : ℕ} (hm : 0 < m)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ∫ z, iteratedFDeriv ℝ 2 g x (![z, z]) * uniformBallKernel m z ∂volume =
      (kernelAbsMoment (uniformBallKernel m) 2 / m) * Laplacian.laplacian g x := by
  let B := iteratedFDeriv ℝ 2 g x
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have hexp : ∀ z : EuclideanSpace ℝ (Fin m), B ![z, z] * uniformBallKernel m z =
      ∑ j : Fin m, ∑ l : Fin m,
        B ![b j, b l] * (z.ofLp j * z.ofLp l * uniformBallKernel m z) := fun z ↦ by
    have hz : z = ∑ j : Fin m, z.ofLp j • b j := (b.sum_repr z).symm
    have h1 : B ![z, z] = ∑ j : Fin m, z.ofLp j * B ![b j, z] := by
      have hu0 : (![z, z] : Fin 2 → _) =
          Function.update ![z, z] 0 (∑ j : Fin m, z.ofLp j • b j) := by
        funext i; fin_cases i <;> [exact hz; rfl]
      change B.toMultilinearMap ![z, z] = _
      rw [hu0, MultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MultilinearMap.map_update_smul, smul_eq_mul]
      exact congrArg (z.ofLp j * B ·) (by funext i; fin_cases i <;> rfl)
    have h2 : ∀ j : Fin m, B ![b j, z] = ∑ l : Fin m, z.ofLp l * B ![b j, b l] := fun j ↦ by
      have hu1 : (![b j, z] : Fin 2 → _) =
          Function.update ![b j, z] 1 (∑ l : Fin m, z.ofLp l • b l) := by
        funext i; fin_cases i <;> [rfl; exact hz]
      change B.toMultilinearMap ![b j, z] = _
      rw [hu1, MultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [MultilinearMap.map_update_smul, smul_eq_mul]
      exact congrArg (z.ofLp l * B ·) (by funext i; fin_cases i <;> rfl)
    rw [h1, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h2 j, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hint_jl : ∀ j l : Fin m,
      Integrable (fun z ↦ B ![b j, b l] * (z.ofLp j * z.ofLp l * uniformBallKernel m z)) volume :=
    fun j l ↦ (integrable_mul_uniformBallKernel_of_continuous
      ((PiLp.continuous_apply 2 _ j).mul (PiLp.continuous_apply 2 _ l))).const_mul _
  rw [show (fun z ↦ B ![z, z] * uniformBallKernel m z) = _ from funext hexp,
    integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hint_jl j l]
  have hinner : ∀ j : Fin m,
      ∫ z, (∑ l : Fin m, B ![b j, b l] * (z.ofLp j * z.ofLp l * uniformBallKernel m z)) ∂volume =
        (kernelAbsMoment (uniformBallKernel m) 2 / m) * B ![b j, b j] := fun j ↦ by
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_jl j l, Finset.sum_eq_single j]
    · rw [integral_const_mul, show (fun z : EuclideanSpace ℝ (Fin m) ↦
          z.ofLp j * z.ofLp j * uniformBallKernel m z) =
          fun z ↦ (z.ofLp j) ^ 2 * uniformBallKernel m z by ext z; ring,
        integral_sq_coord_uniformBallKernel hm j, mul_comm]
    · intro l _ hlj
      rw [integral_const_mul, integral_coord_mul_coord_uniformBallKernel_of_ne hlj.symm, mul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  simp_rw [hinner, ← Finset.mul_sum]
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b) x]

private lemma abs_sub_second_order_taylor_le {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {g : E → ℝ} (hg : ContDiff ℝ 2 g) {L α : ι → ℝ}
    (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, 0 ≤ α j)
    (hhess : ∀ x y, ‖iteratedFDeriv ℝ 2 g (x + y) - iteratedFDeriv ℝ 2 g x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j) (x y : E) :
    |g (x + y) - g x - fderiv ℝ g x y - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g x ![y, y]| ≤
      (1 / 2 : ℝ) * ((∑ j : ι, L j * ‖y‖ ^ α j) * ‖y‖ ^ 2) := by
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := g) (x := x) (y := y)
    fun t _ ↦ hg.contDiffAt
  have hvec : (fun _ : Fin 2 ↦ y) = ![y, y] := by funext i; fin_cases i <;> rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, pow_one, smul_eq_mul] at htaylor
  simp_rw [hvec] at htaylor
  let φ : ℝ → ℝ := fun t ↦ (1 - t) * iteratedFDeriv ℝ 2 g (x + t • y) ![y, y]
  let φ₀ : ℝ → ℝ := fun t ↦ (1 - t) * iteratedFDeriv ℝ 2 g x ![y, y]
  have hφ_cont : Continuous φ :=
    (continuous_const.sub continuous_id').mul (((hg.continuous_iteratedFDeriv le_rfl).comp
      (continuous_const.add (continuous_id'.smul continuous_const))).eval_const ![y, y])
  have hφ₀_cont : Continuous φ₀ := (continuous_const.sub continuous_id').mul continuous_const
  have hint_1mt : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      (continuous_id'.intervalIntegrable 0 1), intervalIntegral.integral_const, integral_id]
    norm_num
  have hrem_eq : g (x + y) - g x - fderiv ℝ g x y -
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g x ![y, y] = ∫ t in (0 : ℝ)..1, (φ t - φ₀ t) := by
    rw [intervalIntegral.integral_sub (hφ_cont.intervalIntegrable 0 1)
      (hφ₀_cont.intervalIntegrable 0 1)]
    simp only [φ₀, intervalIntegral.integral_mul_const, hint_1mt, φ]; linarith [htaylor]
  let M : ℝ := (∑ j : ι, L j * ‖y‖ ^ α j) * ‖y‖ ^ 2
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, ‖φ t - φ₀ t‖ ≤ (1 - t) * M := fun t ht ↦ by
    have hsub : φ t - φ₀ t =
        (1 - t) * ((iteratedFDeriv ℝ 2 g (x + t • y) - iteratedFDeriv ℝ 2 g x) ![y, y]) := by
      dsimp only [φ, φ₀]; rw [sub_apply]; ring
    rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    have hop := (iteratedFDeriv ℝ 2 g (x + t • y) - iteratedFDeriv ℝ 2 g x).le_opNorm ![y, y]
    have hprod : (∏ i : Fin 2, ‖![y, y] i‖) = ‖y‖ ^ 2 := by simp [Fin.prod_univ_two, sq]
    rw [Real.norm_eq_abs, hprod] at hop
    refine hop.trans (mul_le_mul_of_nonneg_right ((hhess x (t • y)).trans ?_) (sq_nonneg ‖y‖))
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg ht.1.le, Real.mul_rpow ht.1.le (norm_nonneg y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_one ht.1.le ht.2 (hα j)) (hL j)).trans_eq
        (mul_one _)) (Real.rpow_nonneg (norm_nonneg y) (α j))
  have hint_M : ∫ t in (0 : ℝ)..1, (1 - t) * M = (1 / 2 : ℝ) * M := by
    rw [intervalIntegral.integral_mul_const, hint_1mt]
  rw [hrem_eq, ← Real.norm_eq_abs, ← hint_M]
  exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t ht ↦ hpt t ht)
    (((continuous_const.sub continuous_id').mul continuous_const).intervalIntegrable 0 1)

/-- **Second-order Taylor convolution expansion for `uniformBallKernel m`**: in positive dimension
$m > 0$, if $g : \mathbb{R}^m \to \mathbb{R}$ is $C^2$ and $\|D^2 g(x + y) - D^2 g(x)\| \le
\sum_{j \in \iota} L_j \|y\|^{\alpha_j}$ ($L_j \ge 0$, $\alpha_j \ge 0$), then for all $x \in
\mathbb{R}^m$ and $h \ge 0$,
$\left|\int_{\mathbb{R}^m} g(x + h z) K_{\mathrm{ball}}(z)\,dz - g(x) -
\frac{h^2 \bar{m}_2(K_{\mathrm{ball}})}{2 m} \Delta g(x)\right| \le
\frac{h^2}{2} \sum_{j \in \iota} L_j h^{\alpha_j} \bar{m}_{2 + \alpha_j}(K_{\mathrm{ball}})$. -/
theorem abs_integral_shift_uniformBallKernel_sub_laplacian_le {m : ℕ} {ι : Type*} [Fintype ι]
    (hm : 0 < m) {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 2 g) {L α : ι → ℝ}
    (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, 0 ≤ α j)
    (hhess : ∀ x y, ‖iteratedFDeriv ℝ 2 g (x + y) - iteratedFDeriv ℝ 2 g x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j) (x : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : 0 ≤ h) :
    |∫ z, g (x + h • z) * uniformBallKernel m z ∂volume - g x -
        (h ^ 2 * kernelAbsMoment (uniformBallKernel m) 2 / (2 * m)) *
          Laplacian.laplacian g x| ≤
      (h ^ 2 / 2) * ∑ j : ι, L j * h ^ α j *
        kernelAbsMoment (uniformBallKernel m) (2 + α j) := by
  let K := uniformBallKernel m
  have hK : IsSymmetricDensityKernel K := isSymmetricDensityKernel_uniformBallKernel m
  have hK2 : HasPosFiniteSecondMoment K := hasPosFiniteSecondMoment_uniformBallKernel m
  have hint_shift : Integrable (fun z ↦ g (x + h • z) * K z) volume :=
    integrable_mul_uniformBallKernel_of_continuous
      (hg.continuous.comp (continuous_const.add (continuous_const_smul h)))
  have hint_c : Integrable (fun z ↦ g x * K z) volume := hK.integrable.const_mul (g x)
  have hint_l : Integrable (fun z ↦ fderiv ℝ g x (h • z) * K z) volume :=
    integrable_mul_uniformBallKernel_of_continuous
      ((fderiv ℝ g x).continuous.comp (continuous_const_smul h))
  have hc_z : Continuous fun z : EuclideanSpace ℝ (Fin m) ↦ iteratedFDeriv ℝ 2 g x ![z, z] :=
    (iteratedFDeriv ℝ 2 g x).cont.comp
      (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_id)
  have hint_q0 : Integrable (fun z ↦ iteratedFDeriv ℝ 2 g x ![z, z] * K z) volume :=
    integrable_mul_uniformBallKernel_of_continuous hc_z
  have hq_smul : ∀ z : EuclideanSpace ℝ (Fin m),
      iteratedFDeriv ℝ 2 g x ![h • z, h • z] = h ^ 2 * iteratedFDeriv ℝ 2 g x ![z, z] := fun z ↦ by
    have hv : (![h • z, h • z] : Fin 2 → EuclideanSpace ℝ (Fin m)) =
        fun i : Fin 2 ↦ h • (![z, z] i) := by funext i; fin_cases i <;> rfl
    rw [hv, (iteratedFDeriv ℝ 2 g x).map_smul_univ]; simp [sq]
  let R : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦
    g (x + h • z) - g x - fderiv ℝ g x (h • z) -
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g x ![h • z, h • z]
  have hint_12 := (hint_shift.sub hint_c).sub hint_l
  have heq : (fun z ↦ R z * K z) = fun z ↦
      ((g (x + h • z) * K z - g x * K z) - fderiv ℝ g x (h • z) * K z) -
        (h ^ 2 / 2) * (iteratedFDeriv ℝ 2 g x ![z, z] * K z) := by
    ext z; dsimp only [R]; rw [hq_smul z]; ring
  have hint_R : Integrable (fun z ↦ R z * K z) volume :=
    heq ▸ (hint_12.sub (hint_q0.const_mul (h ^ 2 / 2)))
  have hlhs : ∫ z, g (x + h • z) * K z ∂volume - g x -
      (h ^ 2 * kernelAbsMoment K 2 / (2 * m)) * Laplacian.laplacian g x =
        ∫ z, R z * K z ∂volume := by
    have hlin0 : ∫ z, fderiv ℝ g x (h • z) * K z ∂volume = 0 := by
      rw [show (fun z ↦ fderiv ℝ g x (h • z) * K z) = fun z ↦ h * (fderiv ℝ g x z * K z) by
        ext z; rw [map_smul, smul_eq_mul]; ring, integral_const_mul,
        integral_clm_mul_eq_zero hK hK2 (fderiv ℝ g x), mul_zero]
    have hs1 := integral_sub hint_12 (hint_q0.const_mul (h ^ 2 / 2))
    have hs2 := integral_sub (hint_shift.sub hint_c) hint_l
    have hs3 := integral_sub hint_shift hint_c
    dsimp only [Pi.sub_apply] at hs1 hs2 hs3
    rw [heq, hs1, hs2, hs3, integral_const_mul, integral_const_mul, hK.integral_eq_one, mul_one,
      hlin0, sub_zero, integral_iteratedFDeriv_two_uniformBallKernel_eq_laplacian hm g x]; ring
  have hint_term : ∀ j : ι,
      Integrable (fun z ↦ ((h ^ 2 / 2) * (L j * h ^ α j)) * (‖z‖ ^ (2 + α j) * K z)) volume :=
    fun j ↦ (integrable_rpow_norm_mul_uniformBallKernel m (by linarith [hα j])).const_mul _
  have hrhs : ∫ z, (∑ j : ι, ((h ^ 2 / 2) * (L j * h ^ α j)) * (‖z‖ ^ (2 + α j) * K z)) ∂volume =
      (h ^ 2 / 2) * ∑ j : ι, L j * h ^ α j * kernelAbsMoment K (2 + α j) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_term j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, ← kernelAbsMoment_apply]; ring
  rw [hlhs, ← Real.norm_eq_abs, ← hrhs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono hint_R.norm (integrable_finsetSum Finset.univ fun j _ ↦ hint_term j) fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg z)]
  have hsum_eq : ∑ j : ι, ((h ^ 2 / 2) * (L j * h ^ α j)) * (‖z‖ ^ (2 + α j) * K z) =
      ((1 / 2 : ℝ) * ((∑ j : ι, L j * ‖h • z‖ ^ α j) * ‖h • z‖ ^ 2)) * K z := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrp : h ^ 2 * h ^ α j * ‖z‖ ^ (2 + α j) = ‖h • z‖ ^ α j * ‖h • z‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hh, Real.mul_rpow hh (norm_nonneg z)]
      have hz2 : ‖z‖ ^ (2 + α j) = ‖z‖ ^ α j * ‖z‖ ^ 2 := by
        rcases eq_or_ne z 0 with rfl | hz
        · rw [norm_zero, sq, mul_zero, mul_zero, Real.zero_rpow (by linarith [hα j])]
        · rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hz), add_comm]
      rw [hz2]; ring
    calc ((h ^ 2 / 2) * (L j * h ^ α j)) * (‖z‖ ^ (2 + α j) * K z)
        = (1 / 2 : ℝ) * L j * K z * (h ^ 2 * h ^ α j * ‖z‖ ^ (2 + α j)) := by ring
      _ = (1 / 2 : ℝ) * L j * K z * (‖h • z‖ ^ α j * ‖h • z‖ ^ 2) := by rw [hrp]
      _ = (1 / 2 : ℝ) * (L j * ‖h • z‖ ^ α j * ‖h • z‖ ^ 2) * K z := by ring
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_right
    (abs_sub_second_order_taylor_le hg hL hα hhess x (h • z)) (hK.nonneg z)

/-- Sample-objective second-order Taylor expansion for `uniformBallKernel m` ($m > 0$, $N > 0$,
$h \ge 0$). -/
theorem abs_kernelSampleObjective_uniformBallKernel_sub_saaObjective_laplacian_le {Θ : Type*}
    {m N : ℕ} {ι : Type*} [Fintype ι] (hm : 0 < m) (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {u : Θ}
    (hcd : ContDiff ℝ 2 (F u)) {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, 0 ≤ α j)
    (hhess : ∀ x y, ‖iteratedFDeriv ℝ 2 (F u) (x + y) - iteratedFDeriv ℝ 2 (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j) {h : ℝ} (hh : 0 ≤ h) :
    |kernelSampleObjective (uniformBallKernel m) h ξ F u - saaObjective ξ F u -
        (h ^ 2 * kernelAbsMoment (uniformBallKernel m) 2 / (2 * m)) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, Laplacian.laplacian (F u) (ξ i))| ≤
      (h ^ 2 / 2) * ∑ j : ι, L j * h ^ α j *
        kernelAbsMoment (uniformBallKernel m) (2 + α j) := by
  let c : ℝ := h ^ 2 * kernelAbsMoment (uniformBallKernel m) 2 / (2 * m)
  have hlhs : kernelSampleObjective (uniformBallKernel m) h ξ F u - saaObjective ξ F u -
      c * ((N : ℝ)⁻¹ * ∑ i : Fin N, Laplacian.laplacian (F u) (ξ i)) =
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (∫ z, F u (ξ i + h • z) * uniformBallKernel m z ∂volume - F u (ξ i) -
            c * Laplacian.laplacian (F u) (ξ i)) := by
    rw [kernelSampleObjective_apply, saaObjective_apply]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hlhs, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i _ ↦ abs_integral_shift_uniformBallKernel_sub_laplacian_le hm hcd hL hα hhess (ξ i) hh))
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
end UniformBallIsotropyAndTaylor

section UniformBallBiasReduction
variable {Θ Ω : Type*} {m N : ℕ} {ι : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (EuclideanSpace ℝ (Fin m))}

private lemma kernelAbsMoment_uniformBallKernel_le_one (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    kernelAbsMoment (uniformBallKernel m) β ≤ 1 := by
  have hK := isSymmetricDensityKernel_uniformBallKernel m
  rw [kernelAbsMoment_apply, ← hK.integral_eq_one]
  refine integral_mono (integrable_rpow_norm_mul_uniformBallKernel m hβ) hK.integrable fun z ↦ ?_
  by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one (norm_nonneg z) hz hβ)
      (hK.nonneg z)).trans_eq (one_mul _)
  · simp [uniformBallKernel_apply, hz]

private lemma tendsto_sum_pos_holder_nhdsGT_zero {L α : ι → ℝ} (hα : ∀ j, 0 < α j) :
    Tendsto (fun t : ℝ ↦ ∑ j : ι, L j * t ^ α j) (𝓝[>] 0) (𝓝 0) := by
  suffices ∀ s : Finset ι, Tendsto (fun t : ℝ ↦ ∑ j ∈ s, L j * (max 0 t) ^ α j) (𝓝 0) (𝓝 0) by
    exact (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (this Finset.univ)).congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [max_eq_right ht.le])
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hc : Continuous fun t : ℝ ↦ L j * (max 0 t) ^ α j := continuous_const.mul
      ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (hα j).le)
    have hj0 : Tendsto (fun t : ℝ ↦ L j * (max 0 t) ^ α j) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (hα j).ne'] using hc.tendsto 0
    simpa [Finset.sum_insert hj] using hj0.add ih

/-- **Sharp repaired uniform-ball bias-reduction theorem under a sample-uniform Laplacian lower
envelope**: if $m, N > 0$, $F(u, \cdot)$ is $C^2$ for all $u \in U$ with a right-vanishing
multi-term Hessian modulus ($\alpha_j \ge 0$, $L_j \ge 0$, $\lim_{t \to 0^+} \sum_j L_j
t^{\alpha_j} = 0$), $\hat{u} \in S$ has $P$-integrable objective and Laplacian,
$\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] < \theta$, and an integrable random variable $\Lambda$ with
$\mathbb{E}[\Lambda] > 0$ lower-bounds $\frac{1}{N} \sum_{i=1}^N \Delta_x F(u, X_i)$ uniformly over
$u \in U$ a.s., then there exists $h^* > 0$ such that for all $h \in (0, h^*)$,
$\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] < \mathbb{E}[\theta_K^{(N)}]$ and
$|\mathbb{E}[\theta_K^{(N)}] - \theta| < |\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] - \theta|$. -/
theorem exists_bandwidth_uniformBallKernel_bias_lt_of_sample_laplacian_lb (hm : 0 < m)
    (hN : 0 < N) {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)}
    (hmeas : ∀ i, AEMeasurable (X_seq i) μ) (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} (hcd : ∀ u ∈ U, ContDiff ℝ 2 (F u))
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, 0 ≤ α j)
    (hmod_lim : Tendsto (fun t : ℝ ↦ ∑ j : ι, L j * t ^ α j) (𝓝[>] 0) (𝓝 0))
    (hhess : ∀ u ∈ U, ∀ x y, ‖iteratedFDeriv ℝ 2 (F u) (x + y) - iteratedFDeriv ℝ 2 (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j)
    {u_hat : Θ} (hu_hat : u_hat ∈ stochOptSet P U F) (hint_uhat : Integrable (F u_hat) P)
    (hint_lap_uhat : Integrable (Laplacian.laplacian (F u_hat)) P)
    (hbdd_saa : ∀ᵐ ω ∂μ, BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hint_saa : Integrable (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) μ)
    (hint_kern : ∀ h ∈ Ioc (0 : ℝ) 1,
      Integrable (fun ω ↦ kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F) μ)
    (hsaa_lt : ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ < stochOptVal P U F)
    {Λ : Ω → ℝ} (hint_Λ : Integrable Λ μ) (hΛ_pos : 0 < ∫ ω, Λ ω ∂μ)
    (hΛ_lb : ∀ᵐ ω ∂μ, ∀ u ∈ U,
      Λ ω ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, Laplacian.laplacian (F u) (X_seq i ω)) :
    ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ <
        ∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ ∧
      |∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ -
          stochOptVal P U F| <
        |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| ∧
      |∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ -
          stochOptVal P U F| ≤
        |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| := by
  let K := uniformBallKernel m
  have hK := isSymmetricDensityKernel_uniformBallKernel m
  have hm₂_pos : 0 < kernelAbsMoment K 2 := kernelAbsMoment_pos_of_hasPosFiniteSecondMoment hm hK
    (hasPosFiniteSecondMoment_uniformBallKernel m) ⟨by norm_num, le_rfl⟩
  let κ : ℝ := kernelAbsMoment K 2 / (2 * m)
  have hκ_pos : 0 < κ := div_pos hm₂_pos (by positivity)
  let R : ℝ → ℝ := fun h ↦ ∑ j : ι, L j * h ^ α j * kernelAbsMoment K (2 + α j)
  have hR_lim : Tendsto R (𝓝[>] 0) (𝓝 0) := squeeze_zero'
    (eventually_nhdsWithin_of_forall fun h hh ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hL j) (Real.rpow_nonneg hh.le _))
        (kernelAbsMoment_nonneg hK.nonneg _))
    (eventually_nhdsWithin_of_forall fun h hh ↦ Finset.sum_le_sum fun j _ ↦
      (mul_le_mul_of_nonneg_left (kernelAbsMoment_uniformBallKernel_le_one m (by linarith [hα j]))
        (mul_nonneg (hL j) (Real.rpow_nonneg hh.le _))).trans_eq (mul_one _)) hmod_lim
  have hu_hat_mem : u_hat ∈ U := stochOptSet_subset P U F hu_hat
  have hbounds_h : ∀ h ∈ Ioc (0 : ℝ) 1,
      h ^ 2 * (κ * ∫ ω, Λ ω ∂μ - (1 / 2 : ℝ) * R h) ≤
        ∫ ω, kernelOptVal K h (fun i ↦ X_seq i ω) U F ∂μ -
          ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ ∧
      ∫ ω, kernelOptVal K h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F ≤
        h ^ 2 * (κ * ∫ x, Laplacian.laplacian (F u_hat) x ∂P + (1 / 2 : ℝ) * R h) := by
    intro h hh
    have hc_eq : h ^ 2 * kernelAbsMoment K 2 / (2 * m) = h ^ 2 * κ := by dsimp [κ]; ring
    have hae_both : ∀ᵐ ω ∂μ,
        saaOptVal (fun i ↦ X_seq i ω) U F + (h ^ 2 * κ) * Λ ω - (h ^ 2 / 2) * R h ≤
          kernelOptVal K h (fun i ↦ X_seq i ω) U F ∧
        kernelOptVal K h (fun i ↦ X_seq i ω) U F ≤
          saaObjective (fun i ↦ X_seq i ω) F u_hat +
            (h ^ 2 * κ) * saaObjective (fun i ↦ X_seq i ω)
              (fun u ↦ Laplacian.laplacian (F u)) u_hat + (h ^ 2 / 2) * R h := by
      filter_upwards [hbdd_saa, hΛ_lb] with ω ⟨b, hb⟩ hω_Λ
      have hpt_lo : ∀ u ∈ U,
          saaObjective (fun i ↦ X_seq i ω) F u + (h ^ 2 * κ) * Λ ω - (h ^ 2 / 2) * R h ≤
            kernelSampleObjective K h (fun i ↦ X_seq i ω) F u := fun u hu ↦ by
        have ht := (abs_le.mp
          (abs_kernelSampleObjective_uniformBallKernel_sub_saaObjective_laplacian_le hm hN
            (fun i ↦ X_seq i ω) (hcd u hu) hL hα (hhess u hu) hh.1.le)).1
        rw [hc_eq] at ht
        linarith [mul_le_mul_of_nonneg_left (hω_Λ u hu) (mul_nonneg (sq_nonneg h) hκ_pos.le)]
      have hbdd_kern : BddBelow (kernelSampleObjective K h (fun i ↦ X_seq i ω) F '' U) :=
        ⟨b + (h ^ 2 * κ) * Λ ω - (h ^ 2 / 2) * R h, forall_mem_image.mpr fun u hu ↦
          (by linarith [hb ⟨u, hu, rfl⟩] : b + (h ^ 2 * κ) * Λ ω - (h ^ 2 / 2) * R h ≤
            saaObjective (fun i ↦ X_seq i ω) F u + (h ^ 2 * κ) * Λ ω - (h ^ 2 / 2) * R h).trans
            (hpt_lo u hu)⟩
      refine ⟨le_kernelOptVal ⟨u_hat, hu_hat_mem⟩ fun u hu ↦
        (by linarith [saaOptVal_le_saaObjective ⟨b, hb⟩ hu] :
          saaOptVal (fun i ↦ X_seq i ω) U F + (h ^ 2 * κ) * Λ ω - (h ^ 2 / 2) * R h ≤
            saaObjective (fun i ↦ X_seq i ω) F u + (h ^ 2 * κ) * Λ ω - (h ^ 2 / 2) * R h).trans
          (hpt_lo u hu), ?_⟩
      have hk_le := kernelOptVal_le_kernelSampleObjective hbdd_kern hu_hat_mem
      have ht_hi := (abs_le.mp
        (abs_kernelSampleObjective_uniformBallKernel_sub_saaObjective_laplacian_le hm hN
          (fun i ↦ X_seq i ω) (hcd u_hat hu_hat_mem) hL hα (hhess u_hat hu_hat_mem) hh.1.le)).2
      rw [hc_eq, ← saaObjective_apply _ (fun u ↦ Laplacian.laplacian (F u)) u_hat] at ht_hi
      linarith
    have hint_lo1 := hint_saa.add (hint_Λ.const_mul (h ^ 2 * κ))
    have hlo_int := integral_mono_ae (hint_lo1.sub (integrable_const ((h ^ 2 / 2) * R h)))
      (hint_kern h hh) (hae_both.mono fun _ hω ↦ hω.1)
    have hlo_s1 := integral_sub hint_lo1 (integrable_const ((h ^ 2 / 2) * R h))
    have hlo_s2 := integral_add hint_saa (hint_Λ.const_mul (h ^ 2 * κ))
    dsimp only [Pi.sub_apply, Pi.add_apply] at hlo_int hlo_s1 hlo_s2
    rw [hlo_s1, hlo_s2, integral_const_mul, integral_const, probReal_univ, one_smul] at hlo_int
    have hint_saa_uhat : Integrable (fun ω ↦ saaObjective (fun i ↦ X_seq i ω) F u_hat) μ :=
      Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
        ((hident i).symm ▸ hint_uhat).comp_aemeasurable (hmeas i)) _
    have hint_lap_saa : Integrable (fun ω ↦
        saaObjective (fun i ↦ X_seq i ω) (fun u ↦ Laplacian.laplacian (F u)) u_hat) μ :=
      Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
        ((hident i).symm ▸ hint_lap_uhat).comp_aemeasurable (hmeas i)) _
    have hint_hi1 := hint_saa_uhat.add (hint_lap_saa.const_mul (h ^ 2 * κ))
    have hhi_int := integral_mono_ae (hint_kern h hh)
      (hint_hi1.add (integrable_const ((h ^ 2 / 2) * R h))) (hae_both.mono fun _ hω ↦ hω.2)
    have hhi_s1 := integral_add hint_hi1 (integrable_const ((h ^ 2 / 2) * R h))
    have hhi_s2 := integral_add hint_saa_uhat (hint_lap_saa.const_mul (h ^ 2 * κ))
    dsimp only [Pi.add_apply] at hhi_int hhi_s1 hhi_s2
    rw [hhi_s1, hhi_s2, integral_const_mul,
      integral_saaObjective_eq_expectedObjective hN hmeas hident hint_uhat,
      expectedObjective_eq_stochOptVal_of_mem_stochOptSet hu_hat,
      integral_saaObjective_eq_expectedObjective (F := fun u ↦ Laplacian.laplacian (F u)) hN hmeas
        hident hint_lap_uhat,
      expectedObjective_apply, integral_const, probReal_univ, one_smul] at hhi_int
    exact ⟨by linarith, by linarith⟩
  let Δ_bias : ℝ := stochOptVal P U F - ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ
  have hΔ_pos : 0 < Δ_bias := sub_pos.mpr hsaa_lt
  have hev_lo : ∀ᶠ h in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) * R h < κ * ∫ ω, Λ ω ∂μ :=
    (show Tendsto (fun h : ℝ ↦ (1 / 2 : ℝ) * R h) (𝓝[>] 0) (𝓝 0) by
      simpa using hR_lim.const_mul (1 / 2 : ℝ)).eventually (Iio_mem_nhds (mul_pos hκ_pos hΛ_pos))
  have hev_hi : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h ^ 2 * (κ * ∫ x, Laplacian.laplacian (F u_hat) x ∂P + (1 / 2 : ℝ) * R h) < Δ_bias := by
    have ht_sq : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
    exact (show Tendsto (fun h : ℝ ↦
        h ^ 2 * (κ * ∫ x, Laplacian.laplacian (F u_hat) x ∂P + (1 / 2 : ℝ) * R h))
        (𝓝[>] 0) (𝓝 0) by
      simpa using ht_sq.mul (tendsto_const_nhds.add (hR_lim.const_mul (1 / 2 : ℝ)))).eventually
      (Iio_mem_nhds hΔ_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hev_lo.and hev_hi)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun h hh ↦ ?_⟩
  obtain ⟨hlo_R, hhi_Δ⟩ := hδ
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1]
        exact hh.2.trans_le (min_le_right 1 δ), hh.1⟩
  obtain ⟨hlo_val, hhi_val⟩ := hbounds_h h ⟨hh.1, hh.2.le.trans (min_le_left 1 δ)⟩
  have hstrict_lo : ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ <
      ∫ ω, kernelOptVal K h (fun i ↦ X_seq i ω) U F ∂μ := by
    linarith [mul_pos (sq_pos_of_pos hh.1) (sub_pos.mpr hlo_R)]
  have habs_saa : |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| = Δ_bias := by
    rw [abs_of_neg (sub_neg.mpr hsaa_lt)]; dsimp [Δ_bias]; ring
  have hstrict_abs : |∫ ω, kernelOptVal K h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| <
      |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| := by
    rw [habs_saa]; exact abs_lt.mpr ⟨by dsimp [Δ_bias]; linarith, hhi_val.trans_lt hhi_Δ⟩
  exact ⟨hstrict_lo, hstrict_abs, hstrict_abs.le⟩

/-- Positive-exponent specialization of
`exists_bandwidth_uniformBallKernel_bias_lt_of_sample_laplacian_lb` ($\alpha_j > 0$, discharging
right-vanishing of the Hessian modulus automatically). -/
theorem exists_bandwidth_uniformBallKernel_bias_lt_of_pos_exp_sample_lb (hm : 0 < m) (hN : 0 < N)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hmeas : ∀ i, AEMeasurable (X_seq i) μ)
    (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcd : ∀ u ∈ U, ContDiff ℝ 2 (F u)) {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, 0 < α j)
    (hhess : ∀ u ∈ U, ∀ x y, ‖iteratedFDeriv ℝ 2 (F u) (x + y) - iteratedFDeriv ℝ 2 (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j)
    {u_hat : Θ} (hu_hat : u_hat ∈ stochOptSet P U F) (hint_uhat : Integrable (F u_hat) P)
    (hint_lap_uhat : Integrable (Laplacian.laplacian (F u_hat)) P)
    (hbdd_saa : ∀ᵐ ω ∂μ, BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hint_saa : Integrable (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) μ)
    (hint_kern : ∀ h ∈ Ioc (0 : ℝ) 1,
      Integrable (fun ω ↦ kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F) μ)
    (hsaa_lt : ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ < stochOptVal P U F)
    {Λ : Ω → ℝ} (hint_Λ : Integrable Λ μ) (hΛ_pos : 0 < ∫ ω, Λ ω ∂μ)
    (hΛ_lb : ∀ᵐ ω ∂μ, ∀ u ∈ U,
      Λ ω ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, Laplacian.laplacian (F u) (X_seq i ω)) :
    ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ <
        ∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ ∧
      |∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| <
        |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| ∧
      |∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| ≤
        |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| :=
  exists_bandwidth_uniformBallKernel_bias_lt_of_sample_laplacian_lb hm hN hmeas hident hcd hL
    (fun j ↦ (hα j).le) (tendsto_sum_pos_holder_nhdsGT_zero hα) hhess hu_hat hint_uhat
    hint_lap_uhat hbdd_saa hint_saa hint_kern hsaa_lt hint_Λ hΛ_pos hΛ_lb

/-- **Uniform-ball bias reduction under a $u$-uniform spatial Laplacian lower envelope**: if
$\psi \in L^1(P)$ satisfies $\mathbb{E}[\psi(X)] \ge \bar{\lambda} > 0$ and $\psi(x) \le
\Delta_x F(u, x)$ for all $u \in U$ and $x \in \mathbb{R}^m$ (with $\alpha_j > 0$), then
$\Lambda(\omega) = \frac{1}{N} \sum_{i=1}^N \psi(X_i(\omega))$ yields strict uniform-ball bias
reduction on $(0, h^*)$. -/
theorem exists_bandwidth_uniformBallKernel_bias_lt_of_spatial_laplacian_lb (hm : 0 < m)
    (hN : 0 < N) {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)}
    (hmeas : ∀ i, AEMeasurable (X_seq i) μ) (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} (hcd : ∀ u ∈ U, ContDiff ℝ 2 (F u))
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, 0 < α j)
    (hhess : ∀ u ∈ U, ∀ x y, ‖iteratedFDeriv ℝ 2 (F u) (x + y) - iteratedFDeriv ℝ 2 (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j)
    {u_hat : Θ} (hu_hat : u_hat ∈ stochOptSet P U F) (hint_uhat : Integrable (F u_hat) P)
    (hint_lap_uhat : Integrable (Laplacian.laplacian (F u_hat)) P)
    (hbdd_saa : ∀ᵐ ω ∂μ, BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hint_saa : Integrable (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) μ)
    (hint_kern : ∀ h ∈ Ioc (0 : ℝ) 1,
      Integrable (fun ω ↦ kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F) μ)
    (hsaa_lt : ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ < stochOptVal P U F)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hint_ψ : Integrable ψ P) {lam : ℝ} (hlam : 0 < lam)
    (hlam_int : lam ≤ ∫ x, ψ x ∂P) (hψ_le : ∀ u ∈ U, ∀ x, ψ x ≤ Laplacian.laplacian (F u) x) :
    ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ <
        ∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ ∧
      |∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| <
        |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| ∧
      |∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| ≤
        |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| := by
  let Λ : Ω → ℝ := fun ω ↦ saaObjective (fun i ↦ X_seq i ω) (fun _ : Θ ↦ ψ) u_hat
  have hint_Λ : Integrable Λ μ := Integrable.const_mul
    (integrable_finsetSum Finset.univ fun i _ ↦ ((hident i).symm ▸ hint_ψ).comp_aemeasurable
      (hmeas i)) _
  have hΛ_mean : ∫ ω, Λ ω ∂μ = ∫ x, ψ x ∂P := by
    simpa [Λ, expectedObjective_apply] using
      integral_saaObjective_eq_expectedObjective (F := fun _ : Θ ↦ ψ) (u := u_hat) hN hmeas
        hident hint_ψ
  refine exists_bandwidth_uniformBallKernel_bias_lt_of_pos_exp_sample_lb hm hN hmeas hident hcd hL
    hα hhess hu_hat hint_uhat hint_lap_uhat hbdd_saa hint_saa hint_kern hsaa_lt hint_Λ
    (hlam.trans_le (hlam_int.trans_eq hΛ_mean.symm)) (ae_of_all _ fun ω u hu ↦ ?_)
  dsimp only [Λ]; rw [saaObjective_apply]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hψ_le u hu (X_seq i ω))
    (by positivity)

/-- **Uniform-ball bias reduction under a pointwise positive Laplacian lower bound**: if
$\Delta_x F(u, x) \ge \bar{\lambda} > 0$ for all $u \in U$ and $x \in \mathbb{R}^m$ (with
$\alpha_j > 0$), then there exists $h^* > 0$ yielding strict uniform-ball bias reduction on
$(0, h^*)$. -/
theorem exists_bandwidth_uniformBallKernel_bias_lt_of_laplacian_ge (hm : 0 < m) (hN : 0 < N)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hmeas : ∀ i, AEMeasurable (X_seq i) μ)
    (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcd : ∀ u ∈ U, ContDiff ℝ 2 (F u)) {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, 0 < α j)
    (hhess : ∀ u ∈ U, ∀ x y, ‖iteratedFDeriv ℝ 2 (F u) (x + y) - iteratedFDeriv ℝ 2 (F u) x‖ ≤
      ∑ j : ι, L j * ‖y‖ ^ α j)
    {u_hat : Θ} (hu_hat : u_hat ∈ stochOptSet P U F) (hint_uhat : Integrable (F u_hat) P)
    (hint_lap_uhat : Integrable (Laplacian.laplacian (F u_hat)) P)
    (hbdd_saa : ∀ᵐ ω ∂μ, BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hint_saa : Integrable (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) μ)
    (hint_kern : ∀ h ∈ Ioc (0 : ℝ) 1,
      Integrable (fun ω ↦ kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F) μ)
    (hsaa_lt : ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ < stochOptVal P U F)
    {lam : ℝ} (hlam : 0 < lam) (hlap_ge : ∀ u ∈ U, ∀ x, lam ≤ Laplacian.laplacian (F u) x) :
    ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ <
        ∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ ∧
      |∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| <
        |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| ∧
      |∫ ω, kernelOptVal (uniformBallKernel m) h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| ≤
        |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| := by
  have hP_prob : IsProbabilityMeasure P := (hident ⟨0, hN⟩) ▸
    (Measure.isProbabilityMeasure_map_iff (hmeas ⟨0, hN⟩)).mpr inferInstance
  exact exists_bandwidth_uniformBallKernel_bias_lt_of_spatial_laplacian_lb hm hN hmeas hident hcd
    hL hα hhess hu_hat hint_uhat hint_lap_uhat hbdd_saa hint_saa hint_kern hsaa_lt
    (integrable_const lam) hlam (by simp) hlap_ge
end UniformBallBiasReduction

/-! ### 3. Active `[Nontrivial]` Non-Convex 2D Uniform-Ball Witness -/
section NonconvexWitness
private lemma integrable_bool_unif (f : Bool → ℝ) :
    Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
  (Integrable.smul_measure (μ := Measure.dirac false) (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)).add_measure
    (Integrable.smul_measure (μ := Measure.dirac true) (c := (1 / 2 : ℝ≥0∞))
      (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num))

private lemma integral_bool_unif_eq (f : Bool → ℝ) :
    ∫ ω, f ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) =
      (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  have hf := Integrable.smul_measure (μ := Measure.dirac false) (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  have ht := Integrable.smul_measure (μ := Measure.dirac true) (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  rw [integral_add_measure hf ht, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]; simp [ENNReal.toReal_inv]

private lemma iteratedDeriv_two_shift_sq (u s : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ (t - u) ^ 2) s = 2 := by
  have hd1 : deriv (fun t : ℝ ↦ (t - u) ^ 2) = fun r : ℝ ↦ 2 * (r - u) :=
    funext fun r ↦ (((hasDerivAt_id' r).sub_const u).pow 2 |>.congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact (((hasDerivAt_id' s).sub_const u).const_mul 2 |>.congr_deriv (by ring)).deriv

private lemma iteratedDeriv_two_quarter_sq (s : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 2) s = 1 / 2 := by
  have hd1 : deriv (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 2) = fun r : ℝ ↦ (1 / 2 : ℝ) * r :=
    funext fun r ↦ ((hasDerivAt_pow 2 r).const_mul (1 / 4 : ℝ) |>.congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact ((hasDerivAt_id' s).const_mul (1 / 2 : ℝ) |>.congr_deriv (by ring)).deriv

/-- Active `[Nontrivial]` non-convex 2D witness of strict bias reduction under
`uniformBallKernel 2`: on `EuclideanSpace ℝ (Fin 2)` over $U = [-1, 1]$ with symmetric Rademacher
$X_0 \in \{!_2[-1, 0], !_2[1, 0]\}$ and indefinite quadratic loss
$F(u, x) = (x_0 - u)^2 - \frac{1}{4} x_1^2$, every $F(u, \cdot)$ is non-convex on $\mathbb{R}^2$,
$\Delta_x F(u, x) = 3 / 2 > 0$, $\theta = 1$, $\mathbb{E}[\theta_{\mathrm{SAA}}^{(1)}] = 0 < 1$, and
there exists $h^* > 0$ such that $|\mathbb{E}[\theta_K^{(1)}] - \theta| <
|\mathbb{E}[\theta_{\mathrm{SAA}}^{(1)}] - \theta|$ on $(0, h^*)$. -/
theorem exists_nontrivial_nonconvex_uniformBallKernel_bias_reduction_witness :
    let K : EuclideanSpace ℝ (Fin 2) → ℝ := uniformBallKernel 2
    let U : Set ℝ := Icc (-1 : ℝ) 1
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let X_0 : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then !₂[1, 0] else !₂[-1, 0]
    let ξ : Bool → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun b _ ↦ X_0 b
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := μ.map X_0
    let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun u x ↦ (x.ofLp 0 - u) ^ 2 - (1 / 4 : ℝ) * (x.ofLp 1) ^ 2
    Nontrivial ℝ ∧ Nontrivial Bool ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      IsSymmetricDensityKernel K ∧ HasPosFiniteSecondMoment K ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ IsCompact U ∧ U.Nontrivial ∧
      (∀ u ∈ U, ContDiff ℝ 2 (F u)) ∧ (∀ u ∈ U, ¬ ConvexOn ℝ univ (F u)) ∧
      (∀ u ∈ U, ∀ x, Laplacian.laplacian (F u) x = 3 / 2) ∧
      stochOptVal P U F = 1 ∧ (0 : ℝ) ∈ stochOptSet P U F ∧
      ∫ ω, saaOptVal (ξ ω) U F ∂μ = 0 ∧ ∫ ω, saaOptVal (ξ ω) U F ∂μ < stochOptVal P U F ∧
      (∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
        ∫ ω, saaOptVal (ξ ω) U F ∂μ < ∫ ω, kernelOptVal K h (ξ ω) U F ∂μ ∧
        |∫ ω, kernelOptVal K h (ξ ω) U F ∂μ - stochOptVal P U F| <
          |∫ ω, saaOptVal (ξ ω) U F ∂μ - stochOptVal P U F| ∧
        |∫ ω, kernelOptVal K h (ξ ω) U F ∂μ - stochOptVal P U F| ≤
          |∫ ω, saaOptVal (ξ ω) U F ∂μ - stochOptVal P U F|) := by
  intro K U μ X_0 ξ P F
  have hK : IsSymmetricDensityKernel K := isSymmetricDensityKernel_uniformBallKernel 2
  have hK2 : HasPosFiniteSecondMoment K := hasPosFiniteSecondMoment_uniformBallKernel 2
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hX_meas : Measurable X_0 := measurable_of_countable X_0
  have hP_prob := (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr hμ_prob
  have hnt_E : Nontrivial (EuclideanSpace ℝ (Fin 2)) := ⟨0, !₂[1, 0], fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq; norm_num at h0⟩
  have hU_nt : U.Nontrivial := ⟨-1, (show (-1 : ℝ) ∈ U from ⟨by norm_num, by norm_num⟩),
    1, (show (1 : ℝ) ∈ U from ⟨by norm_num, by norm_num⟩), by norm_num⟩
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let q₀ : ℝ → ℝ → ℝ := fun u t ↦ (t - u) ^ 2
  let q₁ : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * t ^ 2
  have hq₀_cd : ∀ u : ℝ, ContDiff ℝ 2 (q₀ u) := fun u ↦ by dsimp [q₀]; fun_prop
  have hq₁_cd : ContDiff ℝ 2 q₁ := by dsimp [q₁]; fun_prop
  have hF_split : ∀ u : ℝ, F u = (q₀ u ∘ π₀) - (q₁ ∘ π₁) := fun _ ↦ rfl
  have hcd : ∀ u : ℝ, ContDiff ℝ 2 (F u) := fun u ↦
    (hF_split u) ▸ ((hq₀_cd u).comp π₀.contDiff).sub (hq₁_cd.comp π₁.contDiff)
  have hit2_eval : ∀ (u : ℝ) (x v w : EuclideanSpace ℝ (Fin 2)),
      iteratedFDeriv ℝ 2 (F u) x ![v, w] =
        2 * (v.ofLp 0 * w.ofLp 0) - (1 / 2 : ℝ) * (v.ofLp 1 * w.ofLp 1) := fun u x v w ↦ by
    rw [hF_split u, iteratedFDeriv_sub_apply ((hq₀_cd u).comp π₀.contDiff).contDiffAt
      (hq₁_cd.comp π₁.contDiff).contDiffAt, sub_apply,
      π₀.iteratedFDeriv_comp_right (hq₀_cd u) x le_rfl,
      π₁.iteratedFDeriv_comp_right hq₁_cd x le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_eq_equiv_comp, iteratedFDeriv_eq_equiv_comp, Function.comp_apply,
      Function.comp_apply, iteratedDeriv_two_shift_sq u (π₀ x), iteratedDeriv_two_quarter_sq (π₁ x)]
    change (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (2 : ℝ)) (fun i ↦ π₀ (![v, w] i)) -
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 / 2 : ℝ)) (fun i ↦ π₁ (![v, w] i)) = _
    simp [π₀, π₁, Fin.prod_univ_two]; ring
  have hit2_const : ∀ (u : ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      iteratedFDeriv ℝ 2 (F u) (x + y) = iteratedFDeriv ℝ 2 (F u) x := fun u x y ↦ by
    ext m_vec
    have hm_eq : m_vec = ![m_vec 0, m_vec 1] := by funext i; fin_cases i <;> rfl
    rw [hm_eq, hit2_eval, hit2_eval]
  have hhess : ∀ u ∈ U, ∀ x y,
      ‖iteratedFDeriv ℝ 2 (F u) (x + y) - iteratedFDeriv ℝ 2 (F u) x‖ ≤
        ∑ _j : Unit, (0 : ℝ) * ‖y‖ ^ (1 : ℝ) := fun u _ x y ↦ by
    rw [hit2_const u x y, sub_self, norm_zero]; simp
  have hnonconv : ∀ u ∈ U, ¬ ConvexOn ℝ univ (F u) := fun u _ hcvx ↦ by
    let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[u, -2]
    let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[u, 2]
    have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = !₂[u, 0] := by
      ext i; fin_cases i <;> simp [x₁, x₂]; ring
    have hineq := hcvx.2 (mem_univ x₁) (mem_univ x₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid] at hineq
    have hv0 : F u !₂[u, 0] = 0 := by simp [F]
    have hv1 : F u x₁ = -1 := by simp [F, x₁]; norm_num
    have hv2 : F u x₂ = -1 := by simp [F, x₂]; norm_num
    rw [hv0, hv1, hv2] at hineq; norm_num at hineq
  have hlap : ∀ (u : ℝ) (x : EuclideanSpace ℝ (Fin 2)), Laplacian.laplacian (F u) x = 3 / 2 :=
    fun u x ↦ by
      rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (F u)
        (EuclideanSpace.basisFun (Fin 2) ℝ)) x, Fin.sum_univ_two, hit2_eval, hit2_eval]
      simp [EuclideanSpace.basisFun_apply]; norm_num
  have hexp : ∀ u : ℝ, expectedObjective P F u = 1 + u ^ 2 := fun u ↦ by
    rw [expectedObjective_apply,
      integral_map hX_meas.aemeasurable (hcd u).continuous.measurable.aestronglyMeasurable,
      integral_bool_unif_eq]
    simp [F, X_0]; ring
  have h0_mem : (0 : ℝ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hstoch_val : stochOptVal P U F = 1 := le_antisymm
    ((stochOptVal_le_expectedObjective ⟨1, forall_mem_image.mpr fun u _ ↦ by
      rw [hexp u]; nlinarith [sq_nonneg u]⟩ h0_mem).trans_eq (by rw [hexp 0]; norm_num))
    (le_stochOptVal ⟨0, h0_mem⟩ fun u _ ↦ by rw [hexp u]; nlinarith [sq_nonneg u])
  have h0_opt : (0 : ℝ) ∈ stochOptSet P U F := mem_stochOptSet_iff.mpr
    ⟨h0_mem, isMinOn_iff.mpr fun u _ ↦ by rw [hexp 0, hexp u]; nlinarith [sq_nonneg u]⟩
  have hsaa_val : ∀ b : Bool, saaOptVal (ξ b) U F = 0 := fun b ↦ by
    let u_b : ℝ := (X_0 b).ofLp 0
    have hub_mem : u_b ∈ U := by cases b <;> simp [u_b, X_0, U]
    have h1 : ∀ u : ℝ, saaObjective (ξ b) F u = ((X_0 b).ofLp 0 - u) ^ 2 := fun u ↦ by
      rw [saaObjective_apply]; cases b <;> simp [F, ξ, X_0]
    exact le_antisymm
      ((saaOptVal_le_saaObjective ⟨0, forall_mem_image.mpr fun u _ ↦ by
        rw [h1 u]; exact sq_nonneg _⟩ hub_mem).trans_eq (by rw [h1 u_b]; dsimp [u_b]; ring))
      (le_saaOptVal ⟨u_b, hub_mem⟩ fun u _ ↦ by rw [h1 u]; exact sq_nonneg _)
  have hsaa_mean : ∫ ω, saaOptVal (ξ ω) U F ∂μ = 0 := by
    rw [integral_bool_unif_eq, hsaa_val false, hsaa_val true]; norm_num
  have hsaa_lt : ∫ ω, saaOptVal (ξ ω) U F ∂μ < stochOptVal P U F := by
    rw [hsaa_mean, hstoch_val]; exact zero_lt_one
  have hint_P_of_meas : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, Measurable φ → Integrable φ P :=
    fun φ hφ ↦ (integrable_map_measure hφ.aestronglyMeasurable hX_meas.aemeasurable).mpr
      (integrable_bool_unif (φ ∘ X_0))
  have hbdd_saa : ∀ᵐ ω ∂μ, BddBelow (saaObjective (ξ ω) F '' U) :=
    ae_of_all _ fun b ↦ ⟨0, forall_mem_image.mpr fun u _ ↦ by
      rw [saaObjective_apply]; cases b <;> simp [F, ξ, X_0, sq_nonneg]⟩
  have hbias_red := exists_bandwidth_uniformBallKernel_bias_lt_of_laplacian_ge (P := P) (ι := Unit)
    (X_seq := fun i ω ↦ ξ ω i) (by norm_num : 0 < 2) zero_lt_one
    (fun _ ↦ hX_meas.aemeasurable) (fun _ ↦ rfl) (fun u _ ↦ hcd u) (L := fun _ ↦ 0)
    (α := fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one) hhess h0_opt
    (hint_P_of_meas (F 0) (hcd 0).continuous.measurable)
    (hint_P_of_meas (Laplacian.laplacian (F 0)) (by rw [funext (hlap 0)]; exact measurable_const))
    hbdd_saa (integrable_bool_unif _) (fun _ _ ↦ integrable_bool_unif _) hsaa_lt
    (lam := 3 / 2) (by norm_num) (fun u _ x ↦ (hlap u x).ge)
  exact ⟨inferInstance, inferInstance, hnt_E, hK, hK2, hμ_prob, hP_prob, isCompact_Icc, hU_nt,
    fun u _ ↦ hcd u, hnonconv, fun u _ x ↦ hlap u x, hstoch_val, h0_opt, hsaa_mean, hsaa_lt,
    hbias_red⟩
end NonconvexWitness
end Papers.arxiv_2103_07553
end
