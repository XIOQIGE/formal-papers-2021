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

public import Papers.arxiv_2103_07553.Moduli

import Papers.arxiv_2103_07553.Consistency

/-!
# Kernel Moment Positivity, Hölder Bias Upper Bounds, and Convex Smoothing Bounds

Formalization of kernel moment finiteness and positivity, multi-term Hölder upper bias bounds,
bias-reduction bandwidth intervals, convex kernel-smoothing samplewise and $L^1$/$L^2$
dispersion/deviation/RMSE bounds, practical SAA statistical bounds, and an active `[Nontrivial]`
convex bias-reduction witness from Section 3 of Dentcheva and Lin, *"Bias Reduction in Sample-Based
Optimization"* (`arXiv:2103.07553v1`).

## Main declarations

* `integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment`,
  `kernelAbsMoment_pos_of_hasPosFiniteSecondMoment`: integrability and positivity
  of $\bar{m}_\alpha(K)$ for $\alpha \in [0, 2]$.
* `continuous_of_sum_holder`,
  `integrable_shift_mul_of_sum_holder`,
  `abs_integral_shift_mul_sub_le_sum_holder`,
  `abs_kernelSampleObjective_sub_saaObjective_le_sum_holder`: multi-term Hölder
  continuity, shifted integrability, and convolution / sample-objective discrepancy bounds.
* `integral_kernelOptVal_sub_stochOptVal_le_sum`,
  `sum_mul_kernelAbsMoment_pos`,
  `integral_kernelOptVal_sub_stochOptVal_le_rpow`,
  `exists_pos_kernelOptVal_bias_le_rpow`,
  `exists_bandwidth_kernelOptVal_bias_le_abs_saa_bias`: upper bias bounds and
  bandwidth threshold below SAA bias magnitude.
* `le_integral_shift_mul_of_convexOn`,
  `saaObjective_le_kernelSampleObjective_of_convexOn`,
  `saaOptVal_le_kernelOptVal_of_convexOn`,
  `exists_bandwidth_abs_kernelOptVal_bias_le_abs_saa_bias_of_convexOn`:
  convex kernel domination and bias reduction with Hölder modulus solely at $\hat{u} \in S$.
* `saaOptVal_le_and_kernelOptVal_le_add_of_convexOn`,
  `convex_kernel_dispersion_and_rmse_bounds`,
  `exists_bandwidth_convex_kernel_bias_and_dispersion_bounds`,
  `exists_bandwidth_convex_kernel_bounds_of_isCompact`: samplewise sandwich,
  MAD, SD, and RMSE bounds under uniform Hölder modulus on $U$, plus turnkey compact-$U$ form.
* `saaOptVal_sub_stochOptVal_le_saaObjective_sub_expectedObjective`,
  `integral_saaOptVal_le_stochOptVal_le_expectedObjective`,
  `exists_nontrivial_convex_kernel_bias_reduction_witness`: practical SAA bounds
  and active `[Nontrivial]` strict convex bias-reduction witness.

## Source correspondence

* `main.tex`: `(k1)`–`(k2)` (lines 294, 407–408);
  ``, `\eqref{upperbound-intermed}`, `\eqref{bound-lip}`
  (lines 382–414); `\eqref{bias-interval-upper}` (lines 417–426);
  ``, `\eqref{bias-interval-final}`, `\eqref{dispertion}`,
  `\eqref{deviation}`, `\eqref{MSE-upper}`, `\eqref{in:convex}`, `\eqref{bias-bound}`,
  `\eqref{basic_pointwise}` (lines 427–538); practical SAA bounds (lines 729–741).

## Formalization Notes

* Lines 382–387 (``): line 402 restricts to $h_N \le 1$ to bound
  $\sum_{j=1}^\ell L_j \bar{m}_{\alpha_j}(K) h_N^{\alpha_j}$ by $L h_N^\alpha$, which fails on
  $(0, \infty)$ (`counterexample_theorem5_unbounded_bandwidth` in `Errata.lean`).
  Both the unrestricted sum bound and the $h \in (0, 1]$ power bound are proved here.
* Lines 431–439 & 486 (``): bias-magnitude reduction holds with a
  Hölder modulus only at $\hat{u} \in S$, whereas the MAD, SD, and RMSE bounds fail under a
  non-uniform modulus (`counterexample_theorem7_nonuniform_modulus` in
  `Errata.lean`) and are proved here under a uniform multi-term Hölder modulus across $u \in U$.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2103_07553

/-! ### 1. Kernel Absolute Moment Finiteness and Strict Positivity -/
section KernelMoments
variable {m : ℕ} {K : EuclideanSpace ℝ (Fin m) → ℝ}
/-- For a symmetric probability density kernel $K$ on $\mathbb{R}^m$ with finite positive coordinate
second moments, $z \mapsto \|z\|^\alpha K(z)$ is Lebesgue integrable for all $\alpha \in [0, 2]$. -/
theorem integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 2) :
    Integrable (fun z ↦ ‖z‖ ^ α * K z) volume := by
  have hK2_iff := hasPosFiniteSecondMoment_iff.mp hK2
  have hint_sq : Integrable (fun z ↦ ‖z‖ ^ 2 * K z) volume := by
    have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2 * K z) =
        fun z ↦ ∑ j : Fin m, (z.ofLp j) ^ 2 * K z := by
      ext z; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    exact heq ▸ integrable_finsetSum Finset.univ fun j _ ↦ (hK2_iff j).1
  refine (hK.integrable.add hint_sq).mono' ((continuous_norm.measurable.pow_const α)
    |>.aestronglyMeasurable.mul hK.integrable.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) α),
    abs_of_nonneg (hK.nonneg z)]; dsimp only [Pi.add_apply]
  rw [show K z + ‖z‖ ^ 2 * K z = (1 + ‖z‖ ^ 2) * K z by ring]
  refine mul_le_mul_of_nonneg_right ?_ (hK.nonneg z)
  by_cases hz : ‖z‖ ≤ 1
  · exact (Real.rpow_le_one (norm_nonneg z) hz hα.1).trans (le_add_of_nonneg_right (sq_nonneg ‖z‖))
  · push Not at hz
    exact ((Real.rpow_le_rpow_of_exponent_le hz.le hα.2).trans_eq (Real.rpow_two ‖z‖)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- In positive ambient dimension $m > 0$, every symmetric probability density kernel $K$ on
$\mathbb{R}^m$ with finite positive coordinate second moments has strictly positive absolute moment
$\bar{m}_\alpha(K) = \int_{\mathbb{R}^m} \|z\|^\alpha K(z)\,dz > 0$ for all $\alpha \in [0, 2]$. -/
theorem kernelAbsMoment_pos_of_hasPosFiniteSecondMoment (hm : 0 < m)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 2) : 0 < kernelAbsMoment K α := by
  have hint := integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2 hα
  refine lt_of_le_of_ne (kernelAbsMoment_nonneg hK.nonneg α) fun hzero ↦ ?_
  have hint_zero : ∫ z, ‖z‖ ^ α * K z ∂volume = 0 := by rw [← kernelAbsMoment_apply, hzero]
  have hae_prod := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun z ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg z) α) (hK.nonneg z))
    hint).mp hint_zero
  let j₀ : Fin m := ⟨0, hm⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin m)) := ⟨0, EuclideanSpace.single j₀ 1, fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp j₀) heq; simp at h0⟩
  have hae_ne_zero : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), z ≠ 0 := by
    rw [ae_iff]; simp
  have hae_K_zero : K =ᵐ[volume] 0 := by
    filter_upwards [hae_prod, hae_ne_zero] with z hz hzne
    exact (mul_eq_zero.mp hz).resolve_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hzne) α).ne'
  have hK_one := hK.integral_eq_one
  rw [integral_congr_ae hae_K_zero, Pi.zero_def, integral_zero] at hK_one
  exact one_ne_zero hK_one.symm
end KernelMoments

/-! ### 2. Multi-Term Hölder Moduli, Upper Bias Bounds, and Bandwidth Thresholds -/
private lemma tendsto_sum_holder_zero {ι : Type*} [Fintype ι] {L α : ι → ℝ} (hα : ∀ j, 0 < α j) :
    Tendsto (fun t : ℝ ↦ ∑ j : ι, L j * (max 0 t) ^ α j) (𝓝 0) (𝓝 0) := by
  suffices ∀ s : Finset ι, Tendsto (fun t : ℝ ↦ ∑ j ∈ s, L j * (max 0 t) ^ α j) (𝓝 0) (𝓝 0) from
    this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hc : Continuous fun t : ℝ ↦ L j * (max 0 t) ^ α j := continuous_const.mul
      ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (hα j).le)
    have hj0 : Tendsto (fun t : ℝ ↦ L j * (max 0 t) ^ α j) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (hα j).ne'] using hc.tendsto 0
    simpa [Finset.sum_insert hj] using hj0.add ih
section HolderContinuity
/-- Any real-valued function $g$ on a normed additive commutative group $E$ satisfying
$|g(x + z) - g(x)| \le \sum_{j \in \iota} L_j \|z\|^{\alpha_j}$ ($\alpha_j > 0$) is continuous. -/
theorem continuous_of_sum_holder {E ι : Type*} [NormedAddCommGroup E] [Fintype ι] {g : E → ℝ}
    {L α : ι → ℝ} (hα : ∀ j, 0 < α j)
    (hholder : ∀ x z, |g (x + z) - g x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j) : Continuous g := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_sum_holder_zero (L := L) hα) ε hε
  refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
  have hlt := hδ (by simpa [Real.dist_eq, dist_eq_norm] using hy : dist ‖y - x‖ 0 < δ)
  rw [Real.dist_eq, sub_zero] at hlt
  have hstep := hholder x (y - x); rw [add_sub_cancel] at hstep
  have hle_w : ∑ j : ι, L j * ‖y - x‖ ^ α j = ∑ j : ι, L j * (max 0 ‖y - x‖) ^ α j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [max_eq_right (norm_nonneg _)]
  rw [Real.dist_eq]; exact (hstep.trans_eq hle_w).trans_lt ((le_abs_self _).trans_lt hlt)
end HolderContinuity
section HolderKernelDiscrepancy
variable {Θ : Type*} {m : ℕ} {ι : Type*} [Fintype ι] {K : EuclideanSpace ℝ (Fin m) → ℝ}
/-- Under `IsSymmetricDensityKernel K`, `HasPosFiniteSecondMoment K`, and $|g(x + z) - g(x)| \le
\sum_{j \in \iota} L_j \|z\|^{\alpha_j}$ with $\alpha_j \in (0, 2]$, $z \mapsto g(x + h z) K(z)$ is
Lebesgue integrable for all $x \in \mathbb{R}^m$ and $h \in \mathbb{R}$. -/
theorem integrable_shift_mul_of_sum_holder (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {g : EuclideanSpace ℝ (Fin m) → ℝ} {L α : ι → ℝ}
    (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2) (hholder : ∀ x z, |g (x + z) - g x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j)
    (x : EuclideanSpace ℝ (Fin m)) (h : ℝ) : Integrable (fun z ↦ g (x + h • z) * K z) volume := by
  have hm_shift : Measurable fun z : EuclideanSpace ℝ (Fin m) ↦ g (x + h • z) :=
    (continuous_of_sum_holder (fun j ↦ (hα j).1) hholder).measurable.comp
      ((measurable_const_add x).comp (continuous_const_smul h).measurable)
  have hint_sum : Integrable
      (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ j : ι, (L j * |h| ^ α j) * (‖z‖ ^ α j * K z)) volume :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2
        ⟨(hα j).1.le, (hα j).2⟩).const_mul (L j * |h| ^ α j)
  refine ((hK.integrable.const_mul |g x|).add hint_sum).mono'
    (hm_shift.aestronglyMeasurable.mul hK.integrable.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg z)]; dsimp only [Pi.add_apply]
  have hsum_eq : ∑ j : ι, (L j * |h| ^ α j) * (‖z‖ ^ α j * K z) =
      (∑ j : ι, L j * ‖h • z‖ ^ α j) * K z := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg h) (norm_nonneg z)]; ring
  rw [hsum_eq, ← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (hK.nonneg z)
  linarith [hholder x (h • z), abs_sub_abs_le_abs_sub (g (x + h • z)) (g x)]

/-- Under `IsSymmetricDensityKernel K`, `HasPosFiniteSecondMoment K`, $h \ge 0$, and
$|g(x + z) - g(x)| \le \sum_{j \in \iota} L_j \|z\|^{\alpha_j}$ with $\alpha_j \in (0, 2]$,
$|\int_{\mathbb{R}^m} g(x + h z) K(z)\,dz - g(x)| \le
\sum_{j \in \iota} L_j h^{\alpha_j} \bar{m}_{\alpha_j}(K)$. -/
theorem abs_integral_shift_mul_sub_le_sum_holder (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {g : EuclideanSpace ℝ (Fin m) → ℝ} {L α : ι → ℝ}
    (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2) (hholder : ∀ x z, |g (x + z) - g x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j)
    (x : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : 0 ≤ h) :
    |∫ z, g (x + h • z) * K z ∂volume - g x| ≤
      ∑ j : ι, L j * h ^ α j * kernelAbsMoment K (α j) := by
  have hint_shift := integrable_shift_mul_of_sum_holder hK hK2 hα hholder x h
  have hint_const : Integrable (fun z ↦ g x * K z) volume := hK.integrable.const_mul (g x)
  have hgx : g x = ∫ z, g x * K z ∂volume := by rw [integral_const_mul, hK.integral_eq_one, mul_one]
  have hint_term : ∀ j : ι, Integrable (fun z ↦ (L j * h ^ α j) * (‖z‖ ^ α j * K z)) volume :=
    fun j ↦ (integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2
      ⟨(hα j).1.le, (hα j).2⟩).const_mul (L j * h ^ α j)
  have hrhs : ∫ z, (∑ j : ι, (L j * h ^ α j) * (‖z‖ ^ α j * K z)) ∂volume =
      ∑ j : ι, L j * h ^ α j * kernelAbsMoment K (α j) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_term j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, ← kernelAbsMoment_apply]
  rw [hgx, ← integral_sub hint_shift hint_const, ← Real.norm_eq_abs, ← hrhs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hint_shift.sub hint_const).norm
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_term j) fun z ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [Real.norm_eq_abs, show g (x + h • z) * K z - g x * K z = (g (x + h • z) - g x) * K z by ring,
    abs_mul, abs_of_nonneg (hK.nonneg z)]
  have hsum_eq : ∑ j : ι, (L j * h ^ α j) * (‖z‖ ^ α j * K z) =
      (∑ j : ι, L j * ‖h • z‖ ^ α j) * K z := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg hh, Real.mul_rpow hh (norm_nonneg z)]; ring
  rw [hsum_eq]; exact mul_le_mul_of_nonneg_right (hholder x (h • z)) (hK.nonneg z)

/-- Sample-objective discrepancy bound under a multi-term Hölder modulus at $u \in \Theta$: for
$N > 0$ and $h \ge 0$, $|\hat{F}_{K, h}^{(N)}(u) - \hat{F}_{\mathrm{SAA}}^{(N)}(u)| \le
\sum_{j \in \iota} L_j h^{\alpha_j} \bar{m}_{\alpha_j}(K)$. -/
theorem abs_kernelSampleObjective_sub_saaObjective_le_sum_holder {N : ℕ} (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {u : Θ}
    {L α : ι → ℝ} (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2)
    (hholder : ∀ x z, |F u (x + z) - F u x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j) {h : ℝ} (hh : 0 ≤ h) :
    |kernelSampleObjective K h ξ F u - saaObjective ξ F u| ≤
      ∑ j : ι, L j * h ^ α j * kernelAbsMoment K (α j) := by
  rw [kernelSampleObjective_apply, saaObjective_apply, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i _ ↦ abs_integral_shift_mul_sub_le_sum_holder hK hK2 hα hholder (ξ i) hh))
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
end HolderKernelDiscrepancy
section UpperBiasBounds
variable {Θ Ω : Type*} {m N : ℕ} {ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {P : Measure (EuclideanSpace ℝ (Fin m))}
  {K : EuclideanSpace ℝ (Fin m) → ℝ}

/-- **Multi-term Hölder upper bias bound** (valid for all $h \ge 0$): if $N > 0$, $X_1, \dots, X_N$
have marginal $P$, and $\hat{u} \in S$ has $P$-integrable objective $F(\hat{u}, \cdot)$ satisfying
$|F(\hat{u}, x + z) - F(\hat{u}, x)| \le \sum_{j \in \iota} L_j \|z\|^{\alpha_j}$ with
$\alpha_j \in (0, 2]$, then $\mathbb{E}[\theta_K^{(N)}] - \theta \le
\sum_{j \in \iota} L_j h^{\alpha_j} \bar{m}_{\alpha_j}(K)$. -/
theorem integral_kernelOptVal_sub_stochOptVal_le_sum (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hmeas : ∀ i, AEMeasurable (X_seq i) μ)
    (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    {u_hat : Θ} (hu_hat : u_hat ∈ stochOptSet P U F) (hint_uhat : Integrable (F u_hat) P)
    {L α : ι → ℝ} (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2)
    (hholder : ∀ x z, |F u_hat (x + z) - F u_hat x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j) {h : ℝ}
    (hh : 0 ≤ h) (hbdd : ∀ᵐ ω ∂μ, BddBelow (kernelSampleObjective K h (fun i ↦ X_seq i ω) F '' U))
    (hint_kern : Integrable (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) μ) :
    ∫ ω, kernelOptVal K h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F ≤
      ∑ j : ι, L j * h ^ α j * kernelAbsMoment K (α j) := by
  let C : ℝ := ∑ j : ι, L j * h ^ α j * kernelAbsMoment K (α j)
  have hint_saa : Integrable (fun ω ↦ saaObjective (fun i ↦ X_seq i ω) F u_hat) μ :=
    Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
      ((hident i).symm ▸ hint_uhat).comp_aemeasurable (hmeas i)) _
  have hae_le : (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) ≤ᵐ[μ]
      fun ω ↦ saaObjective (fun i ↦ X_seq i ω) F u_hat + C := by
    filter_upwards [hbdd] with ω hω
    have h1 := kernelOptVal_le_kernelSampleObjective hω (stochOptSet_subset P U F hu_hat)
    linarith [le_of_abs_le (abs_kernelSampleObjective_sub_saaObjective_le_sum_holder hN hK hK2
      (fun i ↦ X_seq i ω) hα hholder hh)]
  have hint_le := integral_mono_ae hint_kern (hint_saa.add (integrable_const C)) hae_le
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_add hint_saa (integrable_const C),
    integral_saaObjective_eq_expectedObjective hN hmeas hident hint_uhat,
    expectedObjective_eq_stochOptVal_of_mem_stochOptSet hu_hat, integral_const, probReal_univ,
    one_smul] at hint_le; linarith

/-- In positive ambient dimension $m > 0$, if $L_j \ge 0$ for all $j \in \iota$, some $L_{j_0} > 0$,
and $\alpha_j \in [0, 2]$, then $\sum_{j \in \iota} L_j \bar{m}_{\alpha_j}(K) > 0$. -/
theorem sum_mul_kernelAbsMoment_pos (hm : 0 < m) (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j)
    (hL_pos : ∃ j, 0 < L j) (hα : ∀ j, α j ∈ Icc (0 : ℝ) 2) :
    0 < ∑ j : ι, L j * kernelAbsMoment K (α j) := by
  obtain ⟨j₀, hj₀⟩ := hL_pos
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hL j) (kernelAbsMoment_nonneg hK.nonneg (α j)))
    ⟨j₀, Finset.mem_univ j₀,
      mul_pos hj₀ (kernelAbsMoment_pos_of_hasPosFiniteSecondMoment hm hK hK2 (hα j₀))⟩

private lemma sum_holder_le_sum_mul_rpow_inf [Nonempty ι] (hK_nonneg : ∀ z, 0 ≤ K z) {L α : ι → ℝ}
    (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2) {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) :
    (Finset.univ.inf' Finset.univ_nonempty α) ∈ Ioc (0 : ℝ) 2 ∧
      ∑ j : ι, L j * h ^ α j * kernelAbsMoment K (α j) ≤
        (∑ j : ι, L j * kernelAbsMoment K (α j)) *
          h ^ (Finset.univ.inf' Finset.univ_nonempty α) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  refine ⟨⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ (hα j).1,
    (Finset.inf'_le α (Finset.mem_univ j₀)).trans (hα j₀).2⟩, ?_⟩
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show L j * h ^ α j * kernelAbsMoment K (α j) =
    (L j * kernelAbsMoment K (α j)) * h ^ α j by ring]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (Finset.inf'_le α (Finset.mem_univ j)))
    (mul_nonneg (hL j) (kernelAbsMoment_nonneg hK_nonneg (α j)))

/-- **Explicit single-power upper bias bound on $h \in (0, 1]$**: with $\alpha_{\min} =
\min_{j \in \iota} \alpha_j \in (0, 2]$ and $L_{\mathrm{tot}} = \sum_{j \in \iota} L_j
\bar{m}_{\alpha_j}(K)$, $\mathbb{E}[\theta_K^{(N)}] - \theta \le L_{\mathrm{tot}} h^{\alpha_{\min}}$
on $(0, 1]$. -/
theorem integral_kernelOptVal_sub_stochOptVal_le_rpow [Nonempty ι] (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hmeas : ∀ i, AEMeasurable (X_seq i) μ)
    (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    {u_hat : Θ} (hu_hat : u_hat ∈ stochOptSet P U F) (hint_uhat : Integrable (F u_hat) P)
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2)
    (hholder : ∀ x z, |F u_hat (x + z) - F u_hat x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j) {h : ℝ}
    (hh : h ∈ Ioc (0 : ℝ) 1)
    (hbdd : ∀ᵐ ω ∂μ, BddBelow (kernelSampleObjective K h (fun i ↦ X_seq i ω) F '' U))
    (hint_kern : Integrable (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) μ) :
    (Finset.univ.inf' Finset.univ_nonempty α) ∈ Ioc (0 : ℝ) 2 ∧
      ∫ ω, kernelOptVal K h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F ≤
        (∑ j : ι, L j * kernelAbsMoment K (α j)) *
          h ^ (Finset.univ.inf' Finset.univ_nonempty α) := by
  obtain ⟨hα_mem, hsum_le⟩ := sum_holder_le_sum_mul_rpow_inf hK.nonneg hL hα hh
  exact ⟨hα_mem, (integral_kernelOptVal_sub_stochOptVal_le_sum hN hK hK2 hmeas hident hu_hat
    hint_uhat hα hholder hh.1.le hbdd hint_kern).trans hsum_le⟩

/-- **Existential single-power upper bias bound on $h \in (0, 1]$**: under a multi-term Hölder
modulus of $F(\hat{u}, \cdot)$ at $\hat{u} \in S$ ($L_j \ge 0$, $\alpha_j \in (0, 2]$), there exist
$L_{\mathrm{bound}} > 0$ and $\alpha_{\min} \in (0, 2]$ such that $\mathbb{E}[\theta_K^{(N)}] -
\theta \le L_{\mathrm{bound}} h^{\alpha_{\min}}$ on $(0, 1]$. -/
theorem exists_pos_kernelOptVal_bias_le_rpow (hN : 0 < N) (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)}
    (hmeas : ∀ i, AEMeasurable (X_seq i) μ) (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {u_hat : Θ} (hu_hat : u_hat ∈ stochOptSet P U F)
    (hint_uhat : Integrable (F u_hat) P) {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j)
    (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2)
    (hholder : ∀ x z, |F u_hat (x + z) - F u_hat x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j)
    (hbdd : ∀ h ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ ω ∂μ, BddBelow (kernelSampleObjective K h (fun i ↦ X_seq i ω) F '' U))
    (hint_kern : ∀ h ∈ Ioc (0 : ℝ) 1,
      Integrable (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) μ) :
    ∃ L_bound > 0, ∃ α_min ∈ Ioc (0 : ℝ) 2, ∀ h ∈ Ioc (0 : ℝ) 1,
      ∫ ω, kernelOptVal K h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F ≤
        L_bound * h ^ α_min := by
  by_cases hι : Nonempty ι
  · have ⟨j₀⟩ := hι
    let L_tot : ℝ := ∑ j : ι, L j * kernelAbsMoment K (α j)
    let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty α
    refine ⟨max 1 L_tot, lt_of_lt_of_le zero_lt_one (le_max_left 1 L_tot), α_min,
      ⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ (hα j).1,
        (Finset.inf'_le α (Finset.mem_univ j₀)).trans (hα j₀).2⟩, fun h hh ↦ ?_⟩
    exact (integral_kernelOptVal_sub_stochOptVal_le_rpow hN hK hK2 hmeas hident hu_hat hint_uhat hL
      hα hholder hh (hbdd h hh) (hint_kern h hh)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 L_tot) (Real.rpow_nonneg hh.1.le α_min))
  · have hemp : (Finset.univ : Finset ι) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hι)
    refine ⟨1, zero_lt_one, 1, ⟨zero_lt_one, by norm_num⟩, fun h hh ↦ ?_⟩
    have h0 := integral_kernelOptVal_sub_stochOptVal_le_sum hN hK hK2 hmeas hident hu_hat hint_uhat
      hα hholder hh.1.le (hbdd h hh) (hint_kern h hh)
    rw [hemp, Finset.sum_empty] at h0
    exact h0.trans (mul_nonneg zero_le_one (Real.rpow_nonneg hh.1.le 1))

/-- **Upper bias-interval threshold**: if $\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] < \theta$ and
$F(\hat{u}, \cdot)$ admits a multi-term Hölder modulus at $\hat{u} \in S$, there exists $h^* > 0$
such that $\mathbb{E}[\theta_K^{(N)}] - \theta \le |\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] -
\theta|$ on $(0, h^*)$. -/
theorem exists_bandwidth_kernelOptVal_bias_le_abs_saa_bias (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hmeas : ∀ i, AEMeasurable (X_seq i) μ)
    (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    {u_hat : Θ} (hu_hat : u_hat ∈ stochOptSet P U F) (hint_uhat : Integrable (F u_hat) P)
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2)
    (hholder : ∀ x z, |F u_hat (x + z) - F u_hat x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j)
    (hbdd : ∀ h ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ ω ∂μ, BddBelow (kernelSampleObjective K h (fun i ↦ X_seq i ω) F '' U))
    (hint_kern : ∀ h ∈ Ioc (0 : ℝ) 1,
      Integrable (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) μ)
    (hsaa_lt : ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ < stochOptVal P U F) :
    ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      ∫ ω, kernelOptVal K h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F ≤
        |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| := by
  obtain ⟨L_b, hL_b, α_m, hα_m, hbound⟩ := exists_pos_kernelOptVal_bias_le_rpow hN hK hK2 hmeas
    hident hu_hat hint_uhat hL hα hholder hbdd hint_kern
  let Δ : ℝ := |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F|
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hsaa_lt.ne)
  refine ⟨min 1 ((Δ / L_b) ^ (1 / α_m)),
    lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hΔ_pos hL_b) _), fun h hh ↦ ?_⟩
  have hrpow_le : h ^ α_m ≤ Δ / L_b := by
    calc h ^ α_m ≤ ((Δ / L_b) ^ (1 / α_m)) ^ α_m :=
          Real.rpow_le_rpow hh.1.le (hh.2.le.trans (min_le_right _ _)) hα_m.1.le
      _ = (Δ / L_b) ^ ((1 / α_m) * α_m) := (Real.rpow_mul (div_nonneg hΔ_pos.le hL_b.le) _ _).symm
      _ = Δ / L_b := by rw [one_div_mul_cancel hα_m.1.ne', Real.rpow_one]
  exact (hbound h ⟨hh.1, hh.2.le.trans (min_le_left _ _)⟩).trans
    ((mul_le_mul_of_nonneg_left hrpow_le hL_b.le).trans_eq (mul_div_cancel₀ Δ hL_b.ne'))
end UpperBiasBounds

/-! ### 3. Convex Kernel Smoothing: Samplewise Domination, Bias Reduction, Dispersion, and RMSE -/
private lemma integrable_and_integral_sub_smul_eq {m : ℕ} {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK : IsSymmetricDensityKernel K) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (x : EuclideanSpace ℝ (Fin m)) (h : ℝ)
    (hint : Integrable (fun z ↦ g (x + h • z) * K z) volume) :
    Integrable (fun z ↦ g (x - h • z) * K z) volume ∧
      ∫ z, g (x - h • z) * K z ∂volume = ∫ z, g (x + h • z) * K z ∂volume := by
  have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ g (x - h • z) * K z) =
      fun z ↦ g (x + h • (-z)) * K (-z) := by ext z; rw [smul_neg, ← sub_eq_add_neg, hK.symm z]
  rw [heq]; exact ⟨(Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin m))))
      |>.integrable_comp_emb (Homeomorph.neg (EuclideanSpace ℝ (Fin m))).measurableEmbedding
      |>.mpr hint, integral_neg_eq_self (fun z ↦ g (x + h • z) * K z) volume⟩
section ConvexSamplewise
variable {Θ : Type*} {m N : ℕ} {K : EuclideanSpace ℝ (Fin m) → ℝ}
/-- Midpoint-convexity kernel domination: for any symmetric probability density kernel $K$ on
$\mathbb{R}^m$, convex $g : \mathbb{R}^m \to \mathbb{R}$, $x \in \mathbb{R}^m$, and $h \in
\mathbb{R}$ with $z \mapsto g(x + h z) K(z)$ integrable,
$g(x) \le \int_{\mathbb{R}^m} g(x + h z) K(z)\,dz$. -/
theorem le_integral_shift_mul_of_convexOn (hK : IsSymmetricDensityKernel K)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hconv : ConvexOn ℝ univ g) (x : EuclideanSpace ℝ (Fin m))
    (h : ℝ) (hint : Integrable (fun z ↦ g (x + h • z) * K z) volume) :
    g x ≤ ∫ z, g (x + h • z) * K z ∂volume := by
  obtain ⟨hint_neg, hint_eq⟩ := integrable_and_integral_sub_smul_eq hK x h hint
  have hmid : ∀ z : EuclideanSpace ℝ (Fin m),
      g x * K z ≤ (1 / 2 : ℝ) * (g (x + h • z) * K z) + (1 / 2 : ℝ) * (g (x - h • z) * K z) :=
    fun z ↦ by
      have hpt : (1 / 2 : ℝ) • (x + h • z) + (1 / 2 : ℝ) • (x - h • z) = x := by
        rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]; norm_num
      have hcvx := hconv.2 (mem_univ (x + h • z)) (mem_univ (x - h • z))
        (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [hpt, smul_eq_mul, smul_eq_mul] at hcvx
      linarith [mul_le_mul_of_nonneg_right hcvx (hK.nonneg z)]
  have hle := integral_mono (hK.integrable.const_mul (g x))
    ((hint.const_mul (1 / 2)).add (hint_neg.const_mul (1 / 2))) hmid
  dsimp only [Pi.add_apply] at hle
  rw [integral_const_mul, hK.integral_eq_one, mul_one, integral_add (hint.const_mul _)
    (hint_neg.const_mul _), integral_const_mul, integral_const_mul, hint_eq] at hle; linarith

/-- Sample-objective domination under spatial convexity: if $F(u, \cdot)$ is convex on
$\mathbb{R}^m$ with integrable shifted kernel integrands at $\xi_1, \dots, \xi_N$, then
$\hat{F}_{\mathrm{SAA}}^{(N)}(u) \le \hat{F}_{K, h}^{(N)}(u)$ for all $h \in \mathbb{R}$ and $N$. -/
theorem saaObjective_le_kernelSampleObjective_of_convexOn (hK : IsSymmetricDensityKernel K) (h : ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {u : Θ}
    (hconv : ConvexOn ℝ univ (F u))
    (hint : ∀ i : Fin N, Integrable (fun z ↦ F u (ξ i + h • z) * K z) volume) :
    saaObjective ξ F u ≤ kernelSampleObjective K h ξ F u := by
  rw [saaObjective_apply, kernelSampleObjective_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ le_integral_shift_mul_of_convexOn hK hconv (ξ i) h (hint i))
    (by positivity)

/-- Samplewise optimal-value domination under spatial convexity: if $F(u, \cdot)$ is convex on
$\mathbb{R}^m$ for every $u \in U$ with integrable shifted kernel integrands and
$\hat{F}_{\mathrm{SAA}}^{(N)}$ is bounded below on nonempty $U$, then $\theta_{\mathrm{SAA}}^{(N)}
\le \theta_K^{(N)}$ for every sample $\xi$, $h \in \mathbb{R}$, and $N \in \mathbb{N}$. -/
theorem saaOptVal_le_kernelOptVal_of_convexOn (hK : IsSymmetricDensityKernel K) (h : ℝ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hconv : ∀ u ∈ U, ConvexOn ℝ univ (F u))
    (hint : ∀ u ∈ U, ∀ i : Fin N, Integrable (fun z ↦ F u (ξ i + h • z) * K z) volume)
    (hbdd : U.Nonempty → BddBelow (saaObjective ξ F '' U)) :
    saaOptVal ξ U F ≤ kernelOptVal K h ξ U F := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp [saaOptVal_def, kernelOptVal_def]
  · exact le_kernelOptVal hU fun u hu ↦ (saaOptVal_le_saaObjective (hbdd hU) hu).trans
      (saaObjective_le_kernelSampleObjective_of_convexOn hK h ξ (hconv u hu) (hint u hu))
end ConvexSamplewise
section ConvexPointwiseBias
variable {Θ Ω : Type*} {m N : ℕ} {ι : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (EuclideanSpace ℝ (Fin m))}
  {K : EuclideanSpace ℝ (Fin m) → ℝ}

/-- **Convex kernel bias-magnitude reduction** (requiring a multi-term Hölder modulus only at
$\hat{u} \in S$): if $F(u, \cdot)$ is convex on $\mathbb{R}^m$ for all $u \in U$,
$\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] < \theta$, and $F(\hat{u}, \cdot)$ admits a multi-term
Hölder modulus with exponents in $(0, 2]$ at $\hat{u} \in S$, there exists $h^* > 0$ such that
$|\mathbb{E}[\theta_K^{(N)}] - \theta| \le |\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] - \theta|$ on
$(0, h^*)$. -/
theorem exists_bandwidth_abs_kernelOptVal_bias_le_abs_saa_bias_of_convexOn (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hmeas : ∀ i, AEMeasurable (X_seq i) μ)
    (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hconv : ∀ u ∈ U, ConvexOn ℝ univ (F u))
    (hint_shift : ∀ h ∈ Ioc (0 : ℝ) 1, ∀ᵐ ω ∂μ, ∀ u ∈ U, ∀ i : Fin N,
      Integrable (fun z ↦ F u (X_seq i ω + h • z) * K z) volume)
    {u_hat : Θ} (hu_hat : u_hat ∈ stochOptSet P U F) (hint_uhat : Integrable (F u_hat) P)
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2)
    (hholder : ∀ x z, |F u_hat (x + z) - F u_hat x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j)
    (hbdd_saa : ∀ᵐ ω ∂μ, BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hint_saa : Integrable (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) μ)
    (hint_kern : ∀ h ∈ Ioc (0 : ℝ) 1,
      Integrable (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) μ)
    (hsaa_lt : ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ < stochOptVal P U F) :
    ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      |∫ ω, kernelOptVal K h (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| ≤
        |∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ - stochOptVal P U F| := by
  have hbdd_kern : ∀ h ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ ω ∂μ, BddBelow (kernelSampleObjective K h (fun i ↦ X_seq i ω) F '' U) := fun h hh ↦ by
    filter_upwards [hbdd_saa, hint_shift h hh] with ω ⟨c, hc⟩ hshift
    exact ⟨c, forall_mem_image.mpr fun u hu ↦ (hc ⟨u, hu, rfl⟩).trans
      (saaObjective_le_kernelSampleObjective_of_convexOn hK h (fun i ↦ X_seq i ω)
        (hconv u hu) (hshift u hu))⟩
  obtain ⟨h_s, hh_s, hupper⟩ := exists_bandwidth_kernelOptVal_bias_le_abs_saa_bias hN hK hK2 hmeas
    hident hu_hat hint_uhat hL hα hholder hbdd_kern hint_kern hsaa_lt
  refine ⟨min h_s 1, lt_min hh_s zero_lt_one, fun h hh ↦ ?_⟩
  have hh_Ioc : h ∈ Ioc (0 : ℝ) 1 := ⟨hh.1, hh.2.le.trans (min_le_right _ _)⟩
  have hae_le : (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) ≤ᵐ[μ]
      fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F := by
    filter_upwards [hbdd_saa, hint_shift h hh_Ioc] with ω hω_bdd hω_shift
    exact saaOptVal_le_kernelOptVal_of_convexOn hK h (fun i ↦ X_seq i ω) hconv hω_shift
      fun _ ↦ hω_bdd
  have hlower := integral_mono_ae hint_saa (hint_kern h hh_Ioc) hae_le
  have hup := hupper h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  rw [abs_of_neg (sub_neg.mpr hsaa_lt), neg_sub] at hup ⊢
  exact abs_le.mpr ⟨by linarith, hup⟩
end ConvexPointwiseBias
section ConvexUniformDispersion
variable {Θ Ω : Type*} {m N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (EuclideanSpace ℝ (Fin m))}
  {K : EuclideanSpace ℝ (Fin m) → ℝ}

/-- **Samplewise convex optimal-value sandwich** on $h \in (0, 1]$ under a uniform multi-term
Hölder modulus across $u \in U$: for every sample $\xi$ ($N > 0$), $\theta_{\mathrm{SAA}}^{(N)} \le
\theta_K^{(N)} \le \theta_{\mathrm{SAA}}^{(N)} + (\sum_{j \in \iota} L_j \bar{m}_{\alpha_j}(K))
h^{\alpha_{\min}}$ without requiring SAA minimizer attainment. -/
theorem saaOptVal_le_and_kernelOptVal_le_add_of_convexOn (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hconv : ∀ u ∈ U, ConvexOn ℝ univ (F u)) {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j)
    (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2)
    (hholder : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j) {h : ℝ}
    (hh : h ∈ Ioc (0 : ℝ) 1) (hbdd : U.Nonempty → BddBelow (saaObjective ξ F '' U)) :
    saaOptVal ξ U F ≤ kernelOptVal K h ξ U F ∧
      kernelOptVal K h ξ U F ≤ saaOptVal ξ U F +
        (∑ j : ι, L j * kernelAbsMoment K (α j)) *
          h ^ (Finset.univ.inf' Finset.univ_nonempty α) := by
  have hint_shift : ∀ u ∈ U, ∀ i : Fin N, Integrable (fun z ↦ F u (ξ i + h • z) * K z) volume :=
    fun u hu i ↦ integrable_shift_mul_of_sum_holder hK hK2 hα (hholder u hu) (ξ i) h
  refine ⟨saaOptVal_le_kernelOptVal_of_convexOn hK h ξ hconv hint_shift hbdd, ?_⟩
  have hC_nonneg : 0 ≤
      (∑ j : ι, L j * kernelAbsMoment K (α j)) * h ^ (Finset.univ.inf' Finset.univ_nonempty α) :=
    mul_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hL j) (kernelAbsMoment_nonneg hK.nonneg (α j)))
      (Real.rpow_nonneg hh.1.le _)
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp only [saaOptVal_def, kernelOptVal_def, image_empty, Real.sInf_empty, zero_add]
    exact hC_nonneg
  · rcases hbdd hU with ⟨b, hb⟩
    have hbdd_kern : BddBelow (kernelSampleObjective K h ξ F '' U) :=
      ⟨b, forall_mem_image.mpr fun u hu ↦ (hb ⟨u, hu, rfl⟩).trans
        (saaObjective_le_kernelSampleObjective_of_convexOn hK h ξ (hconv u hu) (hint_shift u hu))⟩
    obtain ⟨_, hsum_le⟩ := sum_holder_le_sum_mul_rpow_inf hK.nonneg hL hα hh
    rw [← sub_le_iff_le_add]; refine le_saaOptVal hU fun u hu ↦ ?_
    have h1 := kernelOptVal_le_kernelSampleObjective hbdd_kern hu
    have h2 := (abs_kernelSampleObjective_sub_saaObjective_le_sum_holder hN hK hK2 ξ hα
      (hholder u hu) hh.1.le).trans hsum_le
    linarith [le_of_abs_le h2]

private lemma sqrt_integral_sq_le_add_of_ae_abs_le {f g : Ω → ℝ} (hf : MemLp f 2 μ)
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
      integral_sub hg.integrable_sq (hg_abs.const_mul (2 * m_g)),
      integral_const_mul, integral_const, probReal_univ, one_smul, ← hs_g_sq] at hvar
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

/-- **Dispersion, standard deviation, and RMSE bounds for convex kernel smoothing** on $h \in
(0, 1]$ under a uniform multi-term Hölder modulus on $U$ when $\theta_{\mathrm{SAA}}^{(N)},
\theta_K^{(N)} \in L^2(\mu)$. -/
theorem convex_kernel_dispersion_and_rmse_bounds (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} (hconv : ∀ u ∈ U, ConvexOn ℝ univ (F u))
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2)
    (hholder : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j) {h : ℝ}
    (hh : h ∈ Ioc (0 : ℝ) 1)
    (hbdd_saa : ∀ᵐ ω ∂μ, U.Nonempty → BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hmem_saa : MemLp (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) 2 μ)
    (hmem_kern : MemLp (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) 2 μ) :
    (let L_tot := ∑ j : ι, L j * kernelAbsMoment K (α j)
    let α_min := Finset.univ.inf' Finset.univ_nonempty α
    let θ_K : Ω → ℝ := fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F
    let θ_S : Ω → ℝ := fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F
    (∫ ω, |θ_K ω - ∫ ω', θ_K ω' ∂μ| ∂μ ≤ ∫ ω, |θ_S ω - ∫ ω', θ_S ω' ∂μ| ∂μ + L_tot * h ^ α_min) ∧
    ((∫ ω, (θ_K ω - ∫ ω', θ_K ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
      (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_tot * h ^ α_min) ∧
    ((∫ ω, (θ_K ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
      (∫ ω, (θ_S ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_tot * h ^ α_min)) := by
  intro L_tot α_min θ_K θ_S
  let C : ℝ := L_tot * h ^ α_min
  have hC_nonneg : 0 ≤ C := mul_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hL j) (kernelAbsMoment_nonneg hK.nonneg (α j)))
    (Real.rpow_nonneg hh.1.le _)
  have hint_K : Integrable θ_K μ := hmem_kern.integrable one_le_two
  have hint_S : Integrable θ_S μ := hmem_saa.integrable one_le_two
  have hae_sand : ∀ᵐ ω ∂μ, θ_S ω ≤ θ_K ω ∧ θ_K ω ≤ θ_S ω + C := by
    filter_upwards [hbdd_saa] with ω hω using saaOptVal_le_and_kernelOptVal_le_add_of_convexOn hN hK
      hK2 (fun i ↦ X_seq i ω) hconv hL hα hholder hh hω
  have hmean_lo := integral_mono_ae hint_S hint_K (hae_sand.mono fun _ hω ↦ hω.1)
  have hmean_hi : ∫ ω, θ_K ω ∂μ ≤ ∫ ω, θ_S ω ∂μ + C := by
    have hle := integral_mono_ae hint_K (hint_S.add (integrable_const C))
      (hae_sand.mono fun _ hω ↦ hω.2)
    dsimp only [Pi.add_apply] at hle
    rwa [integral_add hint_S (integrable_const C), integral_const, probReal_univ, one_smul] at hle
  have hae_cent : ∀ᵐ ω ∂μ, |θ_K ω - ∫ ω', θ_K ω' ∂μ| ≤ |θ_S ω - ∫ ω', θ_S ω' ∂μ| + C := by
    filter_upwards [hae_sand] with ω ⟨hlo, hhi⟩
    have hd : |(θ_K ω - ∫ ω', θ_K ω' ∂μ) - (θ_S ω - ∫ ω', θ_S ω' ∂μ)| ≤ C :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [abs_sub_abs_le_abs_sub (θ_K ω - ∫ ω', θ_K ω' ∂μ) (θ_S ω - ∫ ω', θ_S ω' ∂μ)]
  have hmad : ∫ ω, |θ_K ω - ∫ ω', θ_K ω' ∂μ| ∂μ ≤ ∫ ω, |θ_S ω - ∫ ω', θ_S ω' ∂μ| ∂μ + C := by
    have hK_abs : Integrable (fun ω ↦ |θ_K ω - ∫ ω', θ_K ω' ∂μ|) μ :=
      (hint_K.sub (integrable_const _)).abs
    have hS_abs : Integrable (fun ω ↦ |θ_S ω - ∫ ω', θ_S ω' ∂μ|) μ :=
      (hint_S.sub (integrable_const _)).abs
    have hle := integral_mono_ae hK_abs (hS_abs.add (integrable_const C)) hae_cent
    dsimp only [Pi.add_apply] at hle
    rwa [integral_add hS_abs (integrable_const C), integral_const, probReal_univ, one_smul] at hle
  have hae_rmse : ∀ᵐ ω ∂μ, |θ_K ω - stochOptVal P U F| ≤ |θ_S ω - stochOptVal P U F| + C := by
    filter_upwards [hae_sand] with ω ⟨hlo, hhi⟩
    have hd : |(θ_K ω - stochOptVal P U F) - (θ_S ω - stochOptVal P U F)| ≤ C :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [abs_sub_abs_le_abs_sub (θ_K ω - stochOptVal P U F) (θ_S ω - stochOptVal P U F)]
  exact ⟨hmad, sqrt_integral_sq_le_add_of_ae_abs_le (hmem_kern.sub (memLp_const _))
      (hmem_saa.sub (memLp_const _)) hC_nonneg hae_cent,
    sqrt_integral_sq_le_add_of_ae_abs_le (hmem_kern.sub (memLp_const _))
      (hmem_saa.sub (memLp_const _)) hC_nonneg hae_rmse⟩

/-- **Simultaneous convex bias-magnitude reduction, dispersion, standard deviation, and RMSE
bounds** on $(0, h^*)$ under spatial convexity, $\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] < \theta$,
$\hat{u} \in S$, and a uniform multi-term Hölder modulus across $u \in U$. -/
theorem exists_bandwidth_convex_kernel_bias_and_dispersion_bounds (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hmeas : ∀ i, AEMeasurable (X_seq i) μ)
    (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hconv : ∀ u ∈ U, ConvexOn ℝ univ (F u))
    {u_hat : Θ} (hu_hat : u_hat ∈ stochOptSet P U F) (hint_uhat : Integrable (F u_hat) P)
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2)
    (hholder : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j)
    (hbdd_saa : ∀ᵐ ω ∂μ, BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hmem_saa : MemLp (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) 2 μ)
    (hmem_kern : ∀ h ∈ Ioc (0 : ℝ) 1,
      MemLp (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) 2 μ)
    (hsaa_lt : ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ < stochOptVal P U F) :
    (let L_tot := ∑ j : ι, L j * kernelAbsMoment K (α j)
    let α_min := Finset.univ.inf' Finset.univ_nonempty α
    let θ_S : Ω → ℝ := fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F
    let θ_K : ℝ → Ω → ℝ := fun h ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F
    ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      (|∫ ω, θ_K h ω ∂μ - stochOptVal P U F| ≤ |∫ ω, θ_S ω ∂μ - stochOptVal P U F|) ∧
      (∫ ω, |θ_K h ω - ∫ ω', θ_K h ω' ∂μ| ∂μ ≤
        ∫ ω, |θ_S ω - ∫ ω', θ_S ω' ∂μ| ∂μ + L_tot * h ^ α_min) ∧
      ((∫ ω, (θ_K h ω - ∫ ω', θ_K h ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_tot * h ^ α_min) ∧
      ((∫ ω, (θ_K h ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_tot * h ^ α_min)) := by
  intro L_tot α_min θ_S θ_K
  have hint_shift : ∀ h ∈ Ioc (0 : ℝ) 1, ∀ᵐ ω ∂μ, ∀ u ∈ U, ∀ i : Fin N,
      Integrable (fun z ↦ F u (X_seq i ω + h • z) * K z) volume := fun h _ ↦
    ae_of_all _ fun ω u hu i ↦
      integrable_shift_mul_of_sum_holder hK hK2 hα (hholder u hu) (X_seq i ω) h
  obtain ⟨h_s, hh_s, hbias⟩ :=
    exists_bandwidth_abs_kernelOptVal_bias_le_abs_saa_bias_of_convexOn hN hK hK2 hmeas hident hconv
      hint_shift hu_hat hint_uhat hL hα (hholder u_hat (stochOptSet_subset P U F hu_hat)) hbdd_saa
      (hmem_saa.integrable one_le_two) (fun h hh ↦ (hmem_kern h hh).integrable one_le_two) hsaa_lt
  refine ⟨min h_s 1, lt_min hh_s zero_lt_one, fun h hh ↦ ?_⟩
  have hh_Ioc : h ∈ Ioc (0 : ℝ) 1 := ⟨hh.1, hh.2.le.trans (min_le_right _ _)⟩
  obtain ⟨hmad, hsd, hrmse⟩ :=
    convex_kernel_dispersion_and_rmse_bounds (P := P) hN hK hK2 hconv hL hα hholder hh_Ioc
      (hbdd_saa.mono fun _ hω _ ↦ hω) hmem_saa (hmem_kern h hh_Ioc)
  exact ⟨hbias h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩, hmad, hsd, hrmse⟩

/-- **Turnkey convex kernel bias, dispersion, standard deviation, and RMSE theorem on compact $U$**:
under nonempty compact $U \subseteq \Theta$, $|F(u, x)| \le g(x)$ with $g \in L^2(P)$, parameter
continuity, spatial convexity, a uniform multi-term Hölder modulus on $U$, and
$\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] < \theta$, optimal-solution attainment, boundedness, and
$L^2(\mu)$ regularity hold automatically and all four bounds hold on $(0, h^*)$ ($h^* > 0$). -/
theorem exists_bandwidth_convex_kernel_bounds_of_isCompact [PseudoMetricSpace Θ] (hN : 0 < N)
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hX : ∀ i, Measurable (X_seq i))
    (hident : ∀ i, μ.map (X_seq i) = P) {U : Set Θ} (hU : IsCompact U) (hUne : U.Nonempty)
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hconv : ∀ u ∈ U, ConvexOn ℝ univ (F u)) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    (hg : MemLp g 2 P) (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x)
    {L α : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (hα : ∀ j, α j ∈ Ioc (0 : ℝ) 2)
    (hholder : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ∑ j : ι, L j * ‖z‖ ^ α j)
    (hsaa_lt : ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ < stochOptVal P U F) :
    (let L_tot := ∑ j : ι, L j * kernelAbsMoment K (α j)
    let α_min := Finset.univ.inf' Finset.univ_nonempty α
    let θ_S : Ω → ℝ := fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F
    let θ_K : ℝ → Ω → ℝ := fun h ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F
    ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      (|∫ ω, θ_K h ω ∂μ - stochOptVal P U F| ≤ |∫ ω, θ_S ω ∂μ - stochOptVal P U F|) ∧
      (∫ ω, |θ_K h ω - ∫ ω', θ_K h ω' ∂μ| ∂μ ≤
        ∫ ω, |θ_S ω - ∫ ω', θ_S ω' ∂μ| ∂μ + L_tot * h ^ α_min) ∧
      ((∫ ω, (θ_K h ω - ∫ ω', θ_K h ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_tot * h ^ α_min) ∧
      ((∫ ω, (θ_K h ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_tot * h ^ α_min)) := by
  have hP_prob : IsProbabilityMeasure P := (hident ⟨0, hN⟩) ▸
    (Measure.isProbabilityMeasure_map_iff (hX ⟨0, hN⟩).aemeasurable).mpr inferInstance
  have hg_int : Integrable g P := hg.integrable one_le_two
  have hF_meas : ∀ u ∈ U, Measurable (F u) := fun u hu ↦
    (continuous_of_sum_holder (fun j ↦ (hα j).1) (hholder u hu)).measurable
  let w : ℝ → ℝ := fun t ↦ ∑ j : ι, L j * (max 0 t) ^ α j
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_sum_holder_zero (L := L) fun j ↦ (hα j).1)
  have hw_bound : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ w ‖z‖ := fun u hu x z ↦
    (hholder u hu x z).trans_eq
      (Finset.sum_congr rfl fun j _ ↦ by rw [max_eq_right (norm_nonneg z)])
  obtain ⟨u_hat, hu_hat⟩ := stochOptSet_nonempty_of_isCompact hU hUne
    (continuousOn_expectedObjective (isCaratheodoryFamilyOn_of_uniformModulus P hw_lim hw_bound
      hcont) hg_int fun u hu ↦ ae_of_all _ (hdom u hu))
  have hu_hat_mem : u_hat ∈ U := stochOptSet_subset P U F hu_hat
  have hint_uhat : Integrable (F u_hat) P := hg_int.mono'
    (hF_meas u_hat hu_hat_mem).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hdom u_hat hu_hat_mem x)
  have hbdd_saa : ∀ᵐ ω ∂μ, BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U) := ae_of_all _
    fun ω ↦ (hU.image_of_continuousOn (continuousOn_saaObjective hcont _)).bddBelow
  have hmem_kern : ∀ h ∈ Ioc (0 : ℝ) 1,
      MemLp (fun ω ↦ kernelOptVal K h (fun i ↦ X_seq i ω) U F) 2 μ := fun h _ ↦ by
    have hω_vol : Integrable (fun z ↦ w (|h| * ‖z‖) * K z) volume := by
      have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ w (|h| * ‖z‖) * K z) =
          fun z ↦ ∑ j : ι, (L j * |h| ^ α j) * (‖z‖ ^ α j * K z) := by
        ext z; dsimp only [w]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [max_eq_right (mul_nonneg (abs_nonneg h) (norm_nonneg z)),
          Real.mul_rpow (abs_nonneg h) (norm_nonneg z)]; ring
      exact heq ▸ integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2
          ⟨(hα j).1.le, (hα j).2⟩).const_mul (L j * |h| ^ α j)
    exact memLp_kernelOptVal (ω := fun _ t ↦ w t) hK.nonneg hK.integrable hU hF_meas hcont hg hdom
      hw_bound (fun _ ↦ hω_vol) (memLp_const _) hX hident
  exact exists_bandwidth_convex_kernel_bias_and_dispersion_bounds hN hK hK2
    (fun i ↦ (hX i).aemeasurable) hident hconv hu_hat hint_uhat hL hα hholder hbdd_saa
    (memLp_saaOptVal hU hF_meas hcont hg hdom hX hident) hmem_kern hsaa_lt
end ConvexUniformDispersion

/-! ### 4. Practical SAA Statistical Bounds and Active `[Nontrivial]` Convex Witness -/
section PracticalSAABounds
variable {Θ X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
/-- Samplewise upper bound on the SAA optimal-value error: for any optimal solution $\hat{u} \in S$
and any sample $\xi$ on which $\hat{F}_{\mathrm{SAA}}^{(N)}$ is bounded below over $U$,
$\theta_{\mathrm{SAA}}^{(N)} - \theta \le
\frac{1}{N} \sum_{i=1}^N F(\hat{u}, \xi_i) - \mathbb{E}[F(\hat{u}, X)]$. -/
theorem saaOptVal_sub_stochOptVal_le_saaObjective_sub_expectedObjective {P : Measure X} {N : ℕ}
    (ξ : Fin N → X) {U : Set Θ} {F : Θ → X → ℝ} {u_hat : Θ}
    (hu_hat : u_hat ∈ stochOptSet P U F) (hbdd : BddBelow (saaObjective ξ F '' U)) :
    saaOptVal ξ U F - stochOptVal P U F ≤
      saaObjective ξ F u_hat - expectedObjective P F u_hat := by
  linarith [saaOptVal_le_saaObjective hbdd (stochOptSet_subset P U F hu_hat),
    expectedObjective_eq_stochOptVal_of_mem_stochOptSet hu_hat]

/-- Two-sided statistical sandwich for the true optimal value $\theta$: for identically distributed
observations $X_1, \dots, X_N$ ($N > 0$) with marginal $P$ and any feasible candidate $\bar{u} \in
U$, $\mathbb{E}[\theta_{\mathrm{SAA}}^{(N)}] \le \theta \le \mathbb{E}[F(\bar{u}, X)]$. -/
theorem integral_saaOptVal_le_stochOptVal_le_expectedObjective {N : ℕ} (hN : 0 < N)
    {μ : Measure Ω} {P : Measure X} {X_seq : Fin N → Ω → X}
    (hmeas : ∀ i, AEMeasurable (X_seq i) μ) (hident : ∀ i, μ.map (X_seq i) = P)
    {U : Set Θ} {u_bar : Θ} (hu_bar : u_bar ∈ U) {F : Θ → X → ℝ}
    (hintF : ∀ u ∈ U, Integrable (F u) P)
    (hbdd : ∀ᵐ ω ∂μ, BddBelow (saaObjective (fun i ↦ X_seq i ω) F '' U))
    (hintVal : Integrable (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) μ) :
    ∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ ≤ stochOptVal P U F ∧
      stochOptVal P U F ≤ expectedObjective P F u_bar := by
  have hbdd_exp : BddBelow (expectedObjective P F '' U) := by
    refine ⟨∫ ω, saaOptVal (fun i ↦ X_seq i ω) U F ∂μ, forall_mem_image.mpr fun u hu ↦ ?_⟩
    have hint_saa : Integrable (fun ω ↦ saaObjective (fun i ↦ X_seq i ω) F u) μ :=
      Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
        ((hident i).symm ▸ hintF u hu).comp_aemeasurable (hmeas i)) _
    have hae : (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) ≤ᵐ[μ]
        fun ω ↦ saaObjective (fun i ↦ X_seq i ω) F u := by
      filter_upwards [hbdd] with _ hω using saaOptVal_le_saaObjective hω hu
    exact (integral_mono_ae hintVal hint_saa hae).trans_eq
      (integral_saaObjective_eq_expectedObjective hN hmeas hident (hintF u hu))
  exact ⟨integral_saaOptVal_le_stochOptVal hN hmeas hident ⟨u_bar, hu_bar⟩ hintF hbdd hintVal,
    stochOptVal_le_expectedObjective hbdd_exp hu_bar⟩
end PracticalSAABounds
section ConvexWitness
private lemma norm_fin_one_eq_abs (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
private lemma integral_fin_one_eq_real (φ : ℝ → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 1), φ (z.ofLp 0) ∂volume = ∫ t : ℝ, φ t ∂volume := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  simpa [e] using ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)).integral_comp' φ
private lemma kernelAbsMoment_uniformBallKernel_one_one :
    kernelAbsMoment (uniformBallKernel 1) 1 = 1 / 2 := by
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hm : ∀ z : EuclideanSpace ℝ (Fin 1), z ∈ B ↔ z.ofLp 0 ∈ Icc (-1 : ℝ) 1 := fun z ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one_eq_abs, mem_Icc, abs_le]
  have h1 := (isSymmetricDensityKernel_uniformBallKernel 1).integral_eq_one
  have heq1 : (fun z : EuclideanSpace ℝ (Fin 1) ↦ uniformBallKernel 1 z) =
      fun z ↦ (volume.real B)⁻¹ * (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (z.ofLp 0) := by
    ext z; rw [uniformBallKernel_apply]; by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, indicator_of_mem ((hm z).mp hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (fun h ↦ hz ((hm z).mpr h))]
  rw [heq1, integral_fin_one_eq_real
      (fun t ↦ (volume.real B)⁻¹ * (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t),
    integral_const_mul, integral_indicator_const 1 measurableSet_Icc,
    Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul] at h1
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ (1 : ℝ) * uniformBallKernel 1 z) =
      fun z ↦ (1 / 2 : ℝ) * (Icc (-1 : ℝ) 1).indicator (fun t : ℝ ↦ |t|) (z.ofLp 0) := by
    ext z; rw [uniformBallKernel_apply, (by linarith : (volume.real B)⁻¹ = 1 / 2),
      norm_fin_one_eq_abs, Real.rpow_one]; by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, indicator_of_mem ((hm z).mp hz)]; ring
    · rw [indicator_of_notMem hz, indicator_of_notMem (fun h ↦ hz ((hm z).mpr h))]; ring
  rw [kernelAbsMoment_apply, heq,
    integral_fin_one_eq_real (fun t ↦ (1 / 2 : ℝ) * (Icc (-1 : ℝ) 1).indicator (fun s : ℝ ↦ |s|) t),
    integral_const_mul, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (continuous_abs.intervalIntegrable (-1) 0) (continuous_abs.intervalIntegrable 0 1)]
  have hneg : ∫ t in (-1 : ℝ)..0, |t| = ∫ t in (0 : ℝ)..1, |t| := by
    simpa using intervalIntegral.integral_comp_neg (fun t : ℝ ↦ |t|) (a := (-1 : ℝ)) (b := 0)
  have hpos : ∫ t in (0 : ℝ)..1, |t| = ∫ t in (0 : ℝ)..1, t ^ 1 :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; rw [abs_of_nonneg ht.1, pow_one]
  rw [hneg, hpos, integral_pow]; norm_num
private lemma integral_bool_half (f : Bool → ℝ) :
    ∫ ω, f ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) =
      (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  have hf := Integrable.smul_measure (μ := Measure.dirac false) (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  have ht := Integrable.smul_measure (μ := Measure.dirac true) (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  rw [integral_add_measure hf ht, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]; simp [ENNReal.toReal_inv]

/-- Active `[Nontrivial]` witness of strict convex kernel-smoothing bias reduction on
`EuclideanSpace ℝ (Fin 1)` over $U = [-1, 1]$ with symmetric Rademacher $X_0 \in \{\pm 1\}$,
$K = K_{\mathrm{ball}}$, and convex $1$-Lipschitz loss $F(u, x) = |x_0 - u|$: $\theta = 1$,
$\mathbb{E}[\theta_{\mathrm{SAA}}] = 0 < 1$, and for all $h \in (0, 1)$, $\mathbb{E}[\theta_K] =
h / 2$ strictly reduces bias magnitude ($1 - h / 2 < 1$) while satisfying all MAD, SD, and RMSE
bounds with $L_{\mathrm{tot}} = \bar{m}_1(K) = 1 / 2$ and $\alpha_{\min} = 1$. -/
theorem exists_nontrivial_convex_kernel_bias_reduction_witness :
    (let K : EuclideanSpace ℝ (Fin 1) → ℝ := uniformBallKernel 1; let U : Set ℝ := Icc (-1 : ℝ) 1
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let X_0 : Bool → EuclideanSpace ℝ (Fin 1) :=
      fun b ↦ if b then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1
    let ξ : Bool → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun b _ ↦ X_0 b
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := μ.map X_0; let L_tot : ℝ := kernelAbsMoment K 1
    let F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun u x ↦ |x.ofLp 0 - u|
    let θ_S : Bool → ℝ := fun ω ↦ saaOptVal (ξ ω) U F
    let θ_K : ℝ → Bool → ℝ := fun h ω ↦ kernelOptVal K h (ξ ω) U F
    Nontrivial ℝ ∧ Nontrivial Bool ∧ Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      IsSymmetricDensityKernel K ∧ HasPosFiniteSecondMoment K ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧
      IsCompact U ∧ U.Nontrivial ∧ (∀ u ∈ U, ConvexOn ℝ univ (F u)) ∧
      (∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ 1 * ‖z‖ ^ (1 : ℝ)) ∧
      stochOptVal P U F = 1 ∧ (0 : ℝ) ∈ stochOptSet P U F ∧
      ∫ ω, θ_S ω ∂μ = 0 ∧ ∫ ω, θ_S ω ∂μ < stochOptVal P U F ∧ L_tot = 1 / 2 ∧
      ∀ h ∈ Ioo (0 : ℝ) 1,
        ∫ ω, θ_K h ω ∂μ = h / 2 ∧
        |∫ ω, θ_K h ω ∂μ - stochOptVal P U F| < |∫ ω, θ_S ω ∂μ - stochOptVal P U F| ∧
        |∫ ω, θ_K h ω ∂μ - stochOptVal P U F| ≤ |∫ ω, θ_S ω ∂μ - stochOptVal P U F| ∧
        (∫ ω, |θ_K h ω - ∫ ω', θ_K h ω' ∂μ| ∂μ ≤
          ∫ ω, |θ_S ω - ∫ ω', θ_S ω' ∂μ| ∂μ + L_tot * h ^ (1 : ℝ)) ∧
        ((∫ ω, (θ_K h ω - ∫ ω', θ_K h ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
          (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_tot * h ^ (1 : ℝ)) ∧
        ((∫ ω, (θ_K h ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
          (∫ ω, (θ_S ω - stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L_tot * h ^ (1 : ℝ))) := by
  intro K U μ X_0 ξ P L_tot F θ_S θ_K
  have hK : IsSymmetricDensityKernel K := isSymmetricDensityKernel_uniformBallKernel 1
  have hK2 : HasPosFiniteSecondMoment K := hasPosFiniteSecondMoment_uniformBallKernel 1
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hX_meas : Measurable X_0 := measurable_of_countable X_0
  have hP_prob := (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr hμ_prob
  have hnt_E : Nontrivial (EuclideanSpace ℝ (Fin 1)) := ⟨0, EuclideanSpace.single 0 1, fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq; norm_num at h0⟩
  have hU_nt : U.Nontrivial := ⟨-1, (show (-1 : ℝ) ∈ U from ⟨by norm_num, by norm_num⟩),
    1, (show (1 : ℝ) ∈ U from ⟨by norm_num, by norm_num⟩), by norm_num⟩
  have hX_f : (X_0 false).ofLp 0 = -1 := by simp [X_0]
  have hX_t : (X_0 true).ofLp 0 = 1 := by simp [X_0]
  have hconv : ∀ u ∈ U, ConvexOn ℝ univ (F u) := fun u _ ↦
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      dsimp only [F]
      have hlin : (a • x + b • y).ofLp 0 - u = a * (x.ofLp 0 - u) + b * (y.ofLp 0 - u) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linear_combination u * hab
      rw [smul_eq_mul, smul_eq_mul, hlin]
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩
  have hholder_all : ∀ (u : ℝ) (x z : EuclideanSpace ℝ (Fin 1)),
      |F u (x + z) - F u x| ≤ 1 * ‖z‖ ^ (1 : ℝ) := fun u x z ↦ by
    dsimp only [F]; rw [PiLp.add_apply, norm_fin_one_eq_abs, Real.rpow_one, one_mul]
    simpa [sub_sub_sub_cancel_right] using
      abs_abs_sub_abs_le_abs_sub (x.ofLp 0 + z.ofLp 0 - u) (x.ofLp 0 - u)
  have hexp_eq : ∀ u ∈ U, expectedObjective P F u = 1 := fun u hu ↦ by
    have hFu_meas : Measurable (F u) := by dsimp [F]; fun_prop
    rw [expectedObjective_apply, integral_map hX_meas.aemeasurable hFu_meas.aestronglyMeasurable,
      integral_bool_half]; dsimp only [F]; rw [hX_f, hX_t]
    have h1 : |-1 - u| = 1 + u := by
      rw [show -1 - u = -(1 + u) by ring, abs_neg, abs_of_nonneg (by linarith [hu.1])]
    linarith [abs_of_nonneg (by linarith [hu.2] : 0 ≤ 1 - u)]
  have h0_mem : (0 : ℝ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hstoch_val : stochOptVal P U F = 1 := le_antisymm
    ((stochOptVal_le_expectedObjective ⟨1, forall_mem_image.mpr fun u hu ↦ (hexp_eq u hu).ge⟩
      h0_mem).trans_eq (hexp_eq 0 h0_mem)) (le_stochOptVal ⟨0, h0_mem⟩ fun u hu ↦ (hexp_eq u hu).ge)
  have h0_opt : (0 : ℝ) ∈ stochOptSet P U F := mem_stochOptSet_iff.mpr
    ⟨h0_mem, isMinOn_iff.mpr fun u hu ↦ by rw [hexp_eq 0 h0_mem, hexp_eq u hu]⟩
  have hsaa_val : ∀ b : Bool, θ_S b = 0 := fun b ↦ by
    have hxb_mem : (X_0 b).ofLp 0 ∈ U := by cases b <;> simp [U, hX_f, hX_t]
    exact le_antisymm
      ((saaOptVal_le_saaObjective ⟨0, forall_mem_image.mpr fun u _ ↦ by
        rw [saaObjective_apply]; simp [F, ξ]⟩ hxb_mem).trans_eq
        (by rw [saaObjective_apply]; simp [F, ξ]))
      (le_saaOptVal ⟨(X_0 b).ofLp 0, hxb_mem⟩ fun u _ ↦ by rw [saaObjective_apply]; simp [F, ξ])
  have hsaa_mean : ∫ ω, θ_S ω ∂μ = 0 := by
    rw [integral_bool_half, hsaa_val false, hsaa_val true]; norm_num
  have hkern_val : ∀ h : ℝ, 0 ≤ h → ∀ b : Bool, θ_K h b = h / 2 := fun h hh0 b ↦ by
    let x₀ : ℝ := (X_0 b).ofLp 0
    have hx₀_mem : x₀ ∈ U := by cases b <;> simp [x₀, U, hX_f, hX_t]
    have hint_u : ∀ u : ℝ, Integrable (fun z ↦ F u (X_0 b + h • z) * K z) volume := fun u ↦
      integrable_shift_mul_of_sum_holder (ι := Unit) hK hK2 (L := fun _ ↦ 1) (α := fun _ ↦ 1)
        (fun _ ↦ ⟨zero_lt_one, by norm_num⟩)
        (fun x z ↦ by simpa [Fintype.sum_unique] using hholder_all u x z) (X_0 b) h
    have hat_int : ∫ z, F x₀ (X_0 b + h • z) * K z ∂volume = h / 2 := by
      have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ F x₀ (X_0 b + h • z) * K z) =
          fun z ↦ h * (‖z‖ ^ (1 : ℝ) * K z) := by
        ext z; dsimp only [F, x₀]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          add_sub_cancel_left, abs_mul, abs_of_nonneg hh0, norm_fin_one_eq_abs, Real.rpow_one]
        ring
      rw [heq, integral_const_mul, ← kernelAbsMoment_apply,
        kernelAbsMoment_uniformBallKernel_one_one]; ring
    have hge : ∀ u ∈ U, h / 2 ≤ kernelSampleObjective K h (ξ b) F u := fun u _ ↦ by
      rw [kernelSampleObjective_apply]
      simp only [ξ, Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      obtain ⟨hint_neg, hint_eq⟩ := integrable_and_integral_sub_smul_eq hK (X_0 b) h (hint_u u)
      have hpt : ∀ z : EuclideanSpace ℝ (Fin 1), F x₀ (X_0 b + h • z) * K z ≤
          (1 / 2 : ℝ) * (F u (X_0 b + h • z) * K z) +
            (1 / 2 : ℝ) * (F u (X_0 b - h • z) * K z) := fun z ↦ by
        dsimp only [F, x₀]; rw [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          add_sub_cancel_left]
        have hs := abs_add_le ((X_0 b).ofLp 0 + h * z.ofLp 0 - u)
          (-((X_0 b).ofLp 0 - h * z.ofLp 0 - u))
        rw [abs_neg, show (X_0 b).ofLp 0 + h * z.ofLp 0 - u +
          -((X_0 b).ofLp 0 - h * z.ofLp 0 - u) = 2 * (h * z.ofLp 0) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
        linarith [mul_le_mul_of_nonneg_right hs (hK.nonneg z)]
      have hle := integral_mono (hint_u x₀)
        (((hint_u u).const_mul (1 / 2)).add (hint_neg.const_mul (1 / 2))) hpt
      dsimp only [Pi.add_apply] at hle
      rw [hat_int, integral_add ((hint_u u).const_mul _) (hint_neg.const_mul _), integral_const_mul,
        integral_const_mul, hint_eq] at hle; linarith
    have hat_x₀ : kernelSampleObjective K h (ξ b) F x₀ = h / 2 := by
      rw [kernelSampleObjective_apply]
      simpa only [ξ, Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] using hat_int
    exact le_antisymm ((kernelOptVal_le_kernelSampleObjective
      ⟨h / 2, forall_mem_image.mpr hge⟩ hx₀_mem).trans_eq hat_x₀)
      (le_kernelOptVal ⟨x₀, hx₀_mem⟩ hge)
  refine ⟨inferInstance, inferInstance, hnt_E, hK, hK2, hμ_prob, hP_prob, isCompact_Icc, hU_nt,
    hconv, fun u _ ↦ hholder_all u, hstoch_val, h0_opt, hsaa_mean,
    by rw [hsaa_mean, hstoch_val]; norm_num, kernelAbsMoment_uniformBallKernel_one_one,
    fun h hh ↦ ?_⟩
  have hk_mean : ∫ ω, θ_K h ω ∂μ = h / 2 := by
    rw [integral_bool_half, hkern_val h hh.1.le false, hkern_val h hh.1.le true]; ring
  have hstrict : |∫ ω, θ_K h ω ∂μ - stochOptVal P U F| < |∫ ω, θ_S ω ∂μ - stochOptVal P U F| := by
    rw [hk_mean, hsaa_mean, hstoch_val, abs_of_neg (by linarith [hh.2] : h / 2 - 1 < 0)]
    norm_num; linarith [hh.1]
  have hbdd_saa : ∀ᵐ ω ∂μ, U.Nonempty → BddBelow (saaObjective (ξ ω) F '' U) :=
    ae_of_all _ fun ω _ ↦ ⟨0, forall_mem_image.mpr fun u _ ↦ by rw [saaObjective_apply]; simp [F]⟩
  obtain ⟨hmad, hsd, hrmse⟩ := convex_kernel_dispersion_and_rmse_bounds (P := P) (ι := Unit)
    (X_seq := fun i ω ↦ ξ ω i) zero_lt_one hK hK2 hconv (L := fun _ ↦ 1) (α := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ ⟨zero_lt_one, by norm_num⟩)
    (fun u _ x z ↦ by simpa [Fintype.sum_unique] using hholder_all u x z) ⟨hh.1, hh.2.le⟩ hbdd_saa
    (by rw [show (fun ω ↦ saaOptVal (fun i ↦ ξ ω i) U F) = _ from funext hsaa_val]
        exact memLp_const 0)
    (by rw [show (fun ω ↦ kernelOptVal K h (fun i ↦ ξ ω i) U F) = _ from
          funext (hkern_val h hh.1.le)]
        exact memLp_const (h / 2))
  have hL_unit : (∑ _j : Unit, (1 : ℝ) * kernelAbsMoment K 1) = L_tot := by simp [L_tot]
  have hα_unit : (Finset.univ.inf' Finset.univ_nonempty (fun _ : Unit ↦ (1 : ℝ))) = 1 := by simp
  rw [hL_unit, hα_unit] at hmad hsd hrmse
  exact ⟨hk_mean, hstrict, hstrict.le, hmad, hsd, hrmse⟩
end ConvexWitness
end Papers.arxiv_2103_07553
end
