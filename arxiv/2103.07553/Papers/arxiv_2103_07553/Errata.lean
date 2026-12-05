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

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2103_07553.Moduli
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Statement-Discrepancy Counterexamples for Sample-Based Kernel Optimization

Five counterexamples under standard Lean axioms establishing the sharpness of the hypothesis and
formula refinements for Dentcheva and Lin, *"Bias Reduction in Sample-Based Optimization"*
(`arXiv:2103.07553v1`):

1. **Missing dimensional exponent $h_N^{-m}$**: for $m = 2$, $F \equiv 1$, $K = K_{\mathrm{ball}}$,
   $h_N = (N + 1)^{-1}$, scaling by $h_N^{-1}$ gives discrepancy $|1 - h_N| \to 1 \ne 0$.
2. **Missing bounded bandwidth ($h_N \le 1$)**: for $m = 2$, $U = \{-1, 1\}$,
   $K = K_{\mathrm{ball}}$, i.i.d. $X_i = (0, \varepsilon_i)$ with symmetric Rademacher
   $\varepsilon_i \in \{\pm 1\}$, and $F(u, x) = |x_0|^{1/2} + |x_0| + u x_1$, the SAA bias is
   strictly negative for every $N \ge 1$ and no sample-size-independent $(L > 0, \alpha \in (0, 2])$
   upper-bounds $\mathbb{E}[\theta_K^{(N)}] - \theta$ across all $N \ge 1$ and $h > 0$.
3. **Non-uniform modulus at $\tilde{u} \notin S$**: for $m = N = 1$, $U = \{0, 1\}$, Rademacher
   $X_0$, convex $F$ ($S = \{0\}$), all three bounds `(11)`–`(13)` with $(L, \alpha) = (1, 1)$ fail.
4. **Sample-dependent minimizer**: for $m = N = 1$, $U = \{-1, 1\}$, Rademacher $X_0$, cubic $F$
   with $\mathbb{E}[\Delta_x F(u, X)] = 1$, $\mathbb{E}[\theta_K^{(1)}] = -10 - h^2 / 3$ worsens the
   SAA bias $-10 < 1/2 = \theta$ for all $h > 0$.
5. **Unnormalized LASSO penalty**: for $m = 1$, $N = 2$, $A = I_2$, Gaussian $K$, $h_N = 1$, the
   smoothed sum has minimizer $\{1/2\}$ (value $3$), whereas $\kappa = h_N^2 = 1$ gives $\{2/3\}$
   (value $5/3$).

## Main declarations

* `counterexample_corollary3_missing_dim_exponent`
* `counterexample_theorem5_unbounded_bandwidth`
* `counterexample_theorem7_nonuniform_modulus`
* `counterexample_theorem9_sample_dependent_minimizer`
* `counterexample_corollary10_unnormalized_lasso_penalty`

## Source correspondence

* `main.tex`: `` (line 305),
  `` (lines 382–415), `` (lines
  427–538), `` (lines 628–723), Section 4.1 LASSO (lines 765–821).

## Formalization notes

* Line 305: $1 / h_N$ typo for $1 / h_N^m$ on $\mathbb{R}^m$.
* Lines 380–387, 402, 415: missing $h_N \le 1$ restriction for sample-size-independent
  $(L, \alpha)$.
* Lines 431–439 & 486: modulus solely at $\hat{u} \in S$ fails `(11)`–`(13)` at random $\tilde{u}$.
* Lines 628–640 & 669–672: $\mathrm{tr}\,\mathbb{E}[\nabla_x^2 F(u, X)] \ge \bar{\lambda} > 0$ fails
  for random $\hat{u}_K$.
* Lines 814–821: $\kappa = h_N^2$ omits factor $N$ in unnormalized `\eqref{regression-smoothed}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2103_07553

/-! ### Internal Helpers for 1D Euclidean Geometry, Uniform Ball Moments, and Two-Point Laws -/

section Helpers

private lemma norm_fin_one (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private def finOneMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_finOneMeasEquiv :
    MeasurePreserving finOneMeasEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma integral_euclideanSpace_fin_one_eq (φ : ℝ → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 1), φ (z.ofLp 0) ∂volume = ∫ t : ℝ, φ t ∂volume := by
  simpa [finOneMeasEquiv] using measurePreserving_finOneMeasEquiv.integral_comp' φ

private lemma integrable_euclideanSpace_fin_one_iff_real (φ : ℝ → ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) volume ↔ Integrable φ volume :=
  measurePreserving_finOneMeasEquiv.integrable_comp_emb finOneMeasEquiv.measurableEmbedding

private lemma mem_closedBall_fin_one_iff (z : EuclideanSpace ℝ (Fin 1)) :
    z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔ z.ofLp 0 ∈ Icc (-1 : ℝ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one, mem_Icc, abs_le]

private lemma volume_real_closedBall_fin_one :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have h1 := (isSymmetricDensityKernel_uniformBallKernel 1).integral_eq_one
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ uniformBallKernel 1 z) = fun z ↦
      ((volume.real B)⁻¹ * (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (z.ofLp 0)) := by
    ext z; rw [uniformBallKernel_apply]
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, indicator_of_mem ((mem_closedBall_fin_one_iff z).mp hz)]
    · rw [indicator_of_notMem hz,
        indicator_of_notMem (fun h ↦ hz ((mem_closedBall_fin_one_iff z).mpr h))]
  rw [heq, integral_euclideanSpace_fin_one_eq
      (fun t ↦ (volume.real B)⁻¹ * (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t),
    integral_const_mul, integral_indicator_const 1 measurableSet_Icc,
    Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul] at h1
  have hne : volume.real B ≠ 0 := fun h0 ↦ by rw [h0] at h1; norm_num at h1
  field_simp at h1; linarith

private lemma uniformBallKernel_one_eq_indicator (z : EuclideanSpace ℝ (Fin 1)) :
    uniformBallKernel 1 z =
      (2 : ℝ)⁻¹ * (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (z.ofLp 0) := by
  rw [uniformBallKernel_apply, volume_real_closedBall_fin_one]
  by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  · rw [indicator_of_mem hz, indicator_of_mem ((mem_closedBall_fin_one_iff z).mp hz)]
  · rw [indicator_of_notMem hz,
      indicator_of_notMem (fun h ↦ hz ((mem_closedBall_fin_one_iff z).mpr h))]

private lemma integrable_mul_uniformBallKernel_one {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0) * uniformBallKernel 1 z) volume := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0) * uniformBallKernel 1 z) =
      fun z ↦ (Icc (-1 : ℝ) 1).indicator (fun t ↦ (2 : ℝ)⁻¹ * φ t) (z.ofLp 0) := by
    ext z; rw [uniformBallKernel_one_eq_indicator]
    by_cases hz : z.ofLp 0 ∈ Icc (-1 : ℝ) 1 <;> simp [hz, mul_comm]
  rw [heq, integrable_euclideanSpace_fin_one_iff_real]
  exact ((continuous_const.mul hφ).continuousOn.integrableOn_compact
    isCompact_Icc).integrable_indicator measurableSet_Icc

private lemma integral_mul_uniformBallKernel_one (φ : ℝ → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 1), φ (z.ofLp 0) * uniformBallKernel 1 z ∂volume =
      (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, φ t := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0) * uniformBallKernel 1 z) =
      fun z ↦ (2 : ℝ)⁻¹ * (Icc (-1 : ℝ) 1).indicator φ (z.ofLp 0) := by
    ext z; rw [uniformBallKernel_one_eq_indicator]
    by_cases hz : z.ofLp 0 ∈ Icc (-1 : ℝ) 1 <;> simp [hz, mul_comm]
  rw [heq, integral_euclideanSpace_fin_one_eq (fun t ↦ (2 : ℝ)⁻¹ * (Icc (-1 : ℝ) 1).indicator φ t),
    integral_const_mul, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma kernelAbsMoment_uniformBallKernel_one {α : ℝ} (hα : 0 ≤ α) :
    kernelAbsMoment (uniformBallKernel 1) α = (α + 1)⁻¹ := by
  have hcont : Continuous fun t : ℝ ↦ |t| ^ α := continuous_abs.rpow_const fun _ ↦ Or.inr hα
  rw [kernelAbsMoment_apply]
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ α * uniformBallKernel 1 z) =
      fun z ↦ |z.ofLp 0| ^ α * uniformBallKernel 1 z := funext fun z ↦ by rw [norm_fin_one]
  rw [heq, integral_mul_uniformBallKernel_one (fun t : ℝ ↦ |t| ^ α)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)
  rw [← hsplit]
  have hneg : ∫ t in (-1 : ℝ)..0, |t| ^ α = ∫ t in (0 : ℝ)..1, |t| ^ α := by
    simpa using intervalIntegral.integral_comp_neg (fun t : ℝ ↦ |t| ^ α) (a := (-1 : ℝ)) (b := 0)
  have hpos : ∫ t in (0 : ℝ)..1, |t| ^ α = ∫ t in (0 : ℝ)..1, t ^ α :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; rw [abs_of_nonneg ht.1]
  rw [hneg, hpos, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), Real.one_rpow]
  field_simp; ring

private lemma saaObjective_fin_one {Θ X : Type*} (x : X) (F : Θ → X → ℝ) (u : Θ) :
    saaObjective (fun _ : Fin 1 ↦ x) F u = F u x := by
  simp [saaObjective_apply]

private lemma kernelSampleObjective_fin_one {Θ : Type*} {m : ℕ}
    (K : EuclideanSpace ℝ (Fin m) → ℝ) (h : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) (u : Θ) :
    kernelSampleObjective K h (fun _ : Fin 1 ↦ x) F u = ∫ z, F u (x + h • z) * K z ∂volume := by
  simp [kernelSampleObjective_apply]

private lemma sInf_pair_image (a b : ℝ) (f : ℝ → ℝ) :
    sInf (f '' ({a, b} : Set ℝ)) = min (f a) (f b) := by rw [image_pair, csInf_pair]

private lemma isProbabilityMeasure_bool_unif :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

private lemma integral_bool_unif (f : Bool → ℝ) :
    ∫ ω, f ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) =
      (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  have hint_f := Integrable.smul_measure (μ := Measure.dirac false) (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  have hint_t := Integrable.smul_measure (μ := Measure.dirac true) (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  rw [integral_add_measure hint_f hint_t, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]; simp [ENNReal.toReal_inv]

end Helpers

/-! ### 1. Missing Dimensional Exponent $h_N^{-m}$ in Uniform Kernel Consistency -/

section Discrepancy1

/-- Counterexample to the $1 / h_N$-scaled density formula on $\mathbb{R}^2$: with $m = 2$,
$U = \{0\}$, $F(u, x) = 1$, $K = K_{\mathrm{ball}}$, $h_N = (N + 1)^{-1}$, and deterministic
i.i.d. observations $X_n = 0$ on `Measure.dirac ()`, all symmetric-kernel, second-moment,
compactness, uniform $0$-Lipschitz modulus, integrable-envelope, continuity, bandwidth, and
independence hypotheses hold, yet scaling the convolution integral by $h_N^{-1}$ instead of
$h_N^{-2}$ produces discrepancy $|1 - h_N| \to 1 \ne 0$. -/
theorem counterexample_corollary3_missing_dim_exponent :
    let K : EuclideanSpace ℝ (Fin 2) → ℝ := uniformBallKernel 2
    let U : Set ℝ := {0}
    let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let h : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1)⁻¹
    let μ : Measure Unit := Measure.dirac ()
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let X_seq : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    IsSymmetricDensityKernel K ∧ HasPosFiniteSecondMoment K ∧
      IsCompact U ∧ U.Nonempty ∧
      (∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ 0 * ‖z‖) ∧
      HasUniformKernelModulus P K 1 U F (fun _ _ ↦ 0) ∧
      Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) P ∧
      (∀ u ∈ U, ∀ x, |F u x| ≤ 1) ∧ (∀ x, ContinuousOn (fun u ↦ F u x) U) ∧
      (∀ N, 0 < h N) ∧ Tendsto h atTop (𝓝 0) ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧
      (∀ n, Measurable (X_seq n)) ∧ (∀ n, μ.map (X_seq n) = P) ∧
      iIndepFun X_seq μ ∧ Pairwise (fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) ∧
      (∀ N : ℕ, 1 ≤ N →
        sSup ((fun u ↦ |expectedObjective P F u -
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            (h N)⁻¹ * ∫ z, F u z * K ((h N)⁻¹ • (z - X_seq i ())) ∂volume|) '' U) =
          |1 - h N|) ∧
      Tendsto (fun N : ℕ ↦
        sSup ((fun u ↦ |expectedObjective P F u -
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            (h N)⁻¹ * ∫ z, F u z * K ((h N)⁻¹ • (z - X_seq i ())) ∂volume|) '' U))
        atTop (𝓝 1) ∧
      ¬ ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦
        sSup ((fun u ↦ |expectedObjective P F u -
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            (h N)⁻¹ * ∫ z, F u z * K ((h N)⁻¹ • (z - X_seq i ω)) ∂volume|) '' U))
        atTop (𝓝 0) := by
  intro K U F h μ P X_seq
  have hK : IsSymmetricDensityKernel K := isSymmetricDensityKernel_uniformBallKernel 2
  have hh_pos : ∀ N, 0 < h N := fun _ ↦ inv_pos.mpr (by positivity)
  have hh_tend : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hmod : HasUniformKernelModulus P K 1 U F (fun _ _ ↦ 0) :=
    hasUniformKernelModulus_iff.mpr ⟨zero_lt_one, fun _ _ _ ↦ le_rfl, fun _ ↦ tendsto_const_nhds,
      fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ by simp [F], fun _ ↦ by simp, by simp⟩
  have hiindep : iIndepFun X_seq μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s _
    by_cases hmem : ∀ i ∈ S, () ∈ X_seq i ⁻¹' s i
    · have hall : () ∈ ⋂ i ∈ S, X_seq i ⁻¹' s i := mem_iInter₂.mpr hmem
      rw [Finset.prod_eq_one fun i hi ↦ by simp [μ, hmem i hi]]; simp [μ, hall]
    · push Not at hmem; obtain ⟨i₀, hi₀S, hi₀⟩ := hmem
      have hnall : () ∉ ⋂ i ∈ S, X_seq i ⁻¹' s i := fun ha ↦ hi₀ (mem_iInter₂.mp ha i₀ hi₀S)
      rw [Finset.prod_eq_zero hi₀S (by simp [μ, hi₀])]; simp [μ, hnall]
  have hval : ∀ N : ℕ, 1 ≤ N →
      sSup ((fun u ↦ |expectedObjective P F u -
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (h N)⁻¹ * ∫ z, F u z * K ((h N)⁻¹ • (z - X_seq i ())) ∂volume|) '' U) =
        |1 - h N| := fun N hN ↦ by
    have hcov := integral_add_smul_mul_eq_inv_pow_mul_integral (F 0) K 0 (hh_pos N)
    rw [show ∫ z, F 0 (0 + h N • z) * K z ∂volume = 1 by simpa [F] using hK.integral_eq_one] at hcov
    have hint_z : ∫ y, F 0 y * K ((h N)⁻¹ • (y - 0)) ∂volume = h N ^ 2 :=
      ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 (hh_pos N).ne')).mp hcov).symm.trans (mul_one _)
    have hterm : ∀ i : Fin N,
        (h N)⁻¹ * ∫ z, F 0 z * K ((h N)⁻¹ • (z - X_seq i ())) ∂volume = h N := fun _ ↦ by
      dsimp only [X_seq]; rw [hint_z]; have := (hh_pos N).ne'; field_simp
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : expectedObjective P F 0 = 1 := by simp [expectedObjective_apply, P, F]
    simp only [U, image_singleton, csSup_singleton, hexp, hterm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  have htend_one : Tendsto (fun N : ℕ ↦
      sSup ((fun u ↦ |expectedObjective P F u -
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (h N)⁻¹ * ∫ z, F u z * K ((h N)⁻¹ • (z - X_seq i ())) ∂volume|) '' U))
      atTop (𝓝 1) :=
    (show Tendsto (fun N : ℕ ↦ |1 - h N|) atTop (𝓝 1) by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hh_tend).abs).congr'
      (eventually_ge_atTop 1 |>.mono fun N hN ↦ (hval N hN).symm)
  have hnot_ae : ¬ ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦
      sSup ((fun u ↦ |expectedObjective P F u -
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (h N)⁻¹ * ∫ z, F u z * K ((h N)⁻¹ • (z - X_seq i ω)) ∂volume|) '' U))
      atTop (𝓝 0) := fun hae ↦ by
    have ht0 := (ae_dirac_iff Subsingleton.measurableSet).mp hae
    linarith [tendsto_nhds_unique htend_one ht0]
  exact ⟨hK, hasPosFiniteSecondMoment_uniformBallKernel 2, isCompact_singleton,
    singleton_nonempty 0, fun _ _ _ _ ↦ by simp [F], hmod, integrable_const 1,
    fun _ _ _ ↦ by simp [F], fun _ ↦ continuousOn_const, hh_pos, hh_tend, inferInstance,
    inferInstance, fun _ ↦ measurable_const, fun _ ↦ (Measure.map_const _ 0).trans (by simp [μ, P]),
    hiindep, fun _ _ hij ↦ hiindep.indepFun hij, hval, htend_one, hnot_ae⟩

end Discrepancy1

/-! ### 2. Unbounded Bandwidth Refutes Sample-Size-Independent $(L, \alpha)$ -/

section Discrepancy2

private lemma abs_rpow_half_sub_le (a b : ℝ) :
    |(|a + b| ^ ((1 : ℝ) / 2) - |a| ^ ((1 : ℝ) / 2))| ≤ |b| ^ ((1 : ℝ) / 2) := by
  simp_rw [← Real.sqrt_eq_rpow]
  have h_sub : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → √(u + v) ≤ √u + √v := fun u v hu hv ↦ by
    have hsq : (√(u + v)) ^ 2 ≤ (√u + √v) ^ 2 := by
      calc
        (√(u + v)) ^ 2 = u + v := Real.sq_sqrt (add_nonneg hu hv)
        _ = (√u) ^ 2 + (√v) ^ 2 := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
        _ ≤ (√u + √v) ^ 2 := by nlinarith [mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
    nlinarith [Real.sqrt_nonneg (u + v), Real.sqrt_nonneg u, Real.sqrt_nonneg v]
  have h1 : √|a + b| ≤ √|a| + √|b| :=
    (Real.sqrt_le_sqrt (abs_add_le a b)).trans (h_sub |a| |b| (abs_nonneg a) (abs_nonneg b))
  have ha : |a| ≤ |a + b| + |b| := by
    calc
      |a| = |(a + b) + (-b)| := by ring_nf
      _ ≤ |a + b| + |-b| := abs_add_le _ _
      _ = |a + b| + |b| := by rw [abs_neg]
  have h2 : √|a| ≤ √|a + b| + √|b| :=
    (Real.sqrt_le_sqrt ha).trans (h_sub |a + b| |b| (abs_nonneg _) (abs_nonneg _))
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma integrable_mul_uniformBallKernel_two {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : Continuous φ) : Integrable (fun z ↦ φ z * uniformBallKernel 2 z) volume := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ z * uniformBallKernel 2 z) =
      B.indicator (fun z ↦ φ z * (volume.real B)⁻¹) := by
    ext z; by_cases hz : z ∈ B <;> simp [uniformBallKernel_apply, B, hz, mul_comm]
  exact heq ▸ ((hφ.mul continuous_const).continuousOn.integrableOn_compact
    (ProperSpace.isCompact_closedBall 0 1)).integrable_indicator measurableSet_closedBall

private lemma integral_rademacher2D (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac !₂[(0 : ℝ), -1] +
        (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[(0 : ℝ), 1]) =
      (1 / 2 : ℝ) * f !₂[0, -1] + (1 / 2 : ℝ) * f !₂[0, 1] := by
  have hf1 := Integrable.smul_measure (μ := Measure.dirac !₂[(0 : ℝ), -1])
    (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  have hf2 := Integrable.smul_measure (μ := Measure.dirac !₂[(0 : ℝ), 1])
    (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]; simp [ENNReal.toReal_inv]

private lemma two_term_rpow_not_le_single_rpow {c₁ c₂ L α : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hL : 0 < L) (hbound : ∀ h > 0, c₁ * h ^ ((1 : ℝ) / 2) + c₂ * h ≤ L * h ^ α) : False := by
  rcases lt_or_ge (1 / 2 : ℝ) α with hα_gt | hα_le
  · let δ : ℝ := α - 1 / 2; have hδ : 0 < δ := sub_pos.mpr hα_gt
    let M : ℝ := 2 * L / c₁ + 1; have hM_pos : 0 < M := by positivity
    let h₀ : ℝ := M ^ (-(1 / δ)); have hh₀_pos : 0 < h₀ := Real.rpow_pos_of_pos hM_pos _
    have hb := hbound h₀ hh₀_pos
    have hh₀_δ : h₀ ^ δ = M⁻¹ := by
      dsimp only [h₀]
      rw [← Real.rpow_mul hM_pos.le, show -(1 / δ) * δ = (-1 : ℝ) by field_simp,
        Real.rpow_neg_one]
    have hh₀_α : h₀ ^ α = h₀ ^ ((1 : ℝ) / 2) * M⁻¹ := by
      rw [show α = (1 : ℝ) / 2 + δ by dsimp [δ]; ring, Real.rpow_add hh₀_pos, hh₀_δ]
    have hLM : L * M⁻¹ ≤ c₁ / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hM_pos (by norm_num)]
      have hM_mul : c₁ * M = 2 * L + c₁ := by dsimp [M]; field_simp
      linarith
    have hrhs : L * h₀ ^ α ≤ (c₁ / 2) * h₀ ^ ((1 : ℝ) / 2) := by
      rw [hh₀_α, show L * (h₀ ^ ((1 : ℝ) / 2) * M⁻¹) = (L * M⁻¹) * h₀ ^ ((1 : ℝ) / 2) by ring]
      exact mul_le_mul_of_nonneg_right hLM (Real.rpow_nonneg hh₀_pos.le _)
    have hpos_half : 0 < c₁ * h₀ ^ ((1 : ℝ) / 2) := mul_pos hc₁ (Real.rpow_pos_of_pos hh₀_pos _)
    have hpos_lin : 0 < c₂ * h₀ := mul_pos hc₂ hh₀_pos
    linarith
  · let s : ℝ := (L + 1) / c₂ + 1
    have hs_gt_one : 1 < s := by dsimp [s]; linarith [div_pos (by linarith : 0 < L + 1) hc₂]
    let h₁ : ℝ := s ^ 2
    have hh₁_gt_one : 1 < h₁ := by dsimp [h₁]; nlinarith
    have hh₁_pos : 0 < h₁ := by positivity
    have hb := hbound h₁ hh₁_pos
    have hh₁_half : h₁ ^ ((1 : ℝ) / 2) = s := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
    have hh₁_α : h₁ ^ α ≤ s :=
      (Real.rpow_le_rpow_of_exponent_le hh₁_gt_one.le hα_le).trans_eq hh₁_half
    have hrhs : L * h₁ ^ α ≤ L * s := mul_le_mul_of_nonneg_left hh₁_α hL.le
    have hc₂s : c₂ * s = L + 1 + c₂ := by dsimp [s]; field_simp
    have hquad : c₂ * h₁ = (L + 1 + c₂) * s := by dsimp [h₁]; linear_combination s * hc₂s
    rw [hh₁_half] at hb
    nlinarith [mul_pos hc₁ (by linarith : 0 < s)]

/-- Counterexample to a sample-size-independent power upper bound $L h^\alpha$ across all $N \ge 1$
and $h > 0$: for $m = 2$, $U = \{-1, 1\}$, $K = K_{\mathrm{ball}}$, i.i.d. observations
$X_i = (0, \varepsilon_i)$ with symmetric Rademacher $\varepsilon_i \in \{\pm 1\}$ on the product
space $\mathbb{N} \to \mathbb{R}^2$, and $F(u, x) = |x_0|^{1/2} + |x_0| + u x_1$, the uniform
two-term Hölder modulus $t^{1/2} + 2 t$ has exponents $1/2, 1 \in (0, 2]$, the SAA bias is strictly
negative for every $N \ge 1$, and no sample-size-independent constants $L > 0$, $\alpha \in (0, 2]$
satisfy $\mathbb{E}[\theta_K^{(N)}] - \theta \le L h^\alpha$ for all $N \ge 1$ and $h > 0$. -/
theorem counterexample_theorem5_unbounded_bandwidth :
    let K : EuclideanSpace ℝ (Fin 2) → ℝ := uniformBallKernel 2
    let U : Set ℝ := {-1, 1}
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[(0 : ℝ), -1] +
        (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[(0 : ℝ), 1]
    let μ : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) := Measure.infinitePi (fun _ : ℕ ↦ P)
    let X_seq : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun n ω ↦ ω n
    let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun u x ↦ |x.ofLp 0| ^ ((1 : ℝ) / 2) + |x.ofLp 0| + u * x.ofLp 1
    IsSymmetricDensityKernel K ∧ HasPosFiniteSecondMoment K ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧
      IsCompact U ∧ U.Nonempty ∧ U.Nontrivial ∧
      (∀ n, Measurable (X_seq n)) ∧ (∀ n, μ.map (X_seq n) = P) ∧
      iIndepFun X_seq μ ∧ Pairwise (fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) ∧
      (∀ x, ContinuousOn (fun u ↦ F u x) U) ∧
      (1 : ℝ) ∈ stochOptSet P U F ∧ stochOptVal P U F = 0 ∧
      ((1 : ℝ) / 2 ∈ Ioc (0 : ℝ) 2 ∧ (1 : ℝ) ∈ Ioc (0 : ℝ) 2 ∧
        ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ 1 * ‖z‖ ^ ((1 : ℝ) / 2) + 2 * ‖z‖ ^ (1 : ℝ)) ∧
      (∀ N : ℕ, 0 < N →
        ∫ ω, saaOptVal (fun i : Fin N ↦ X_seq i ω) U F ∂μ < stochOptVal P U F) ∧
      ¬ ∃ L > 0, ∃ α ∈ Ioc (0 : ℝ) 2, ∀ N : ℕ, 0 < N → ∀ h > 0,
        ∫ ω, kernelOptVal K h (fun i : Fin N ↦ X_seq i ω) U F ∂μ - stochOptVal P U F ≤
          L * h ^ α := by
  intro K U P μ X_seq F
  have hK : IsSymmetricDensityKernel K := isSymmetricDensityKernel_uniformBallKernel 2
  have hK2 : HasPosFiniteSecondMoment K := hasPosFiniteSecondMoment_uniformBallKernel 2
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hX_meas : ∀ n, Measurable (X_seq n) := fun n ↦ measurable_pi_apply n
  have hmap : ∀ n, μ.map (X_seq n) = P :=
    fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) n).map_eq
  have hiindep : iIndepFun X_seq μ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P)
  have hpw : Pairwise (fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) := fun _ _ hij ↦ hiindep.indepFun hij
  have hexp : ∀ u : ℝ, expectedObjective P F u = 0 := fun u ↦ by
    rw [expectedObjective_apply, integral_rademacher2D]; dsimp [F]; simp
  have hmem_opt : (1 : ℝ) ∈ stochOptSet P U F :=
    mem_stochOptSet_iff.mpr ⟨Or.inr rfl, isMinOn_iff.mpr fun v _ ↦ by rw [hexp 1, hexp v]⟩
  have hval_opt : stochOptVal P U F = 0 := by
    rw [← expectedObjective_eq_stochOptVal_of_mem_stochOptSet hmem_opt, hexp 1]
  have hmod : ∀ u ∈ U, ∀ x z : EuclideanSpace ℝ (Fin 2),
      |F u (x + z) - F u x| ≤ 1 * ‖z‖ ^ ((1 : ℝ) / 2) + 2 * ‖z‖ ^ (1 : ℝ) := by
    intro u hu x z
    have hsplit : F u (x + z) - F u x =
        (|x.ofLp 0 + z.ofLp 0| ^ ((1 : ℝ) / 2) - |x.ofLp 0| ^ ((1 : ℝ) / 2)) +
          ((|x.ofLp 0 + z.ofLp 0| - |x.ofLp 0|) + u * z.ofLp 1) := by dsimp [F]; simp; ring
    have hz0 : |z.ofLp 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    have hz1 : |z.ofLp 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 1
    have h1 : |(|x.ofLp 0 + z.ofLp 0| ^ ((1 : ℝ) / 2) - |x.ofLp 0| ^ ((1 : ℝ) / 2))| ≤
        ‖z‖ ^ ((1 : ℝ) / 2) :=
      (abs_rpow_half_sub_le (x.ofLp 0) (z.ofLp 0)).trans
        (Real.rpow_le_rpow (abs_nonneg _) hz0 (by norm_num))
    have h2 : |(|x.ofLp 0 + z.ofLp 0| - |x.ofLp 0|)| ≤ ‖z‖ :=
      (by simpa using abs_abs_sub_abs_le_abs_sub (x.ofLp 0 + z.ofLp 0) (x.ofLp 0) :
        |(|x.ofLp 0 + z.ofLp 0| - |x.ofLp 0|)| ≤ |z.ofLp 0|).trans hz0
    have hu_abs : |u| = 1 := by
      rcases mem_insert_iff.mp hu with rfl | hu1
      · norm_num
      · rw [mem_singleton_iff.mp hu1]; norm_num
    have h3 : |u * z.ofLp 1| ≤ ‖z‖ := by rw [abs_mul, hu_abs, one_mul]; exact hz1
    rw [hsplit, Real.rpow_one, one_mul]
    exact ((abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3))))
      |>.trans_eq (by ring)
  let c_half : ℝ := ∫ z : EuclideanSpace ℝ (Fin 2), |z.ofLp 0| ^ ((1 : ℝ) / 2) * K z ∂volume
  let c_one : ℝ := ∫ z : EuclideanSpace ℝ (Fin 2), |z.ofLp 0| * K z ∂volume
  have hint_half : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      |z.ofLp 0| ^ ((1 : ℝ) / 2) * K z) volume :=
    integrable_mul_uniformBallKernel_two
      ((continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).rpow_const fun _ ↦ Or.inr (by norm_num))
  have hint_one : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z.ofLp 0| * K z) volume :=
    integrable_mul_uniformBallKernel_two (continuous_abs.comp (PiLp.continuous_apply 2 _ 0))
  have hint_z1 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1 * K z) volume :=
    integrable_mul_uniformBallKernel_two (PiLp.continuous_apply 2 _ 1)
  have hc_one_pos : 0 < c_one := by
    refine (hK2 0).2.trans_le (integral_mono (hK2 0).1 hint_one fun z ↦ ?_)
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    · have hz0 : |z.ofLp 0| ≤ 1 := by
        calc
          |z.ofLp 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
          _ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hsq : (z.ofLp 0) ^ 2 ≤ |z.ofLp 0| := by
        rw [← sq_abs]; nlinarith [abs_nonneg (z.ofLp 0)]
      exact mul_le_mul_of_nonneg_right hsq (hK.nonneg z)
    · simp [K, uniformBallKernel_apply, hz]
  have hc_half_pos : 0 < c_half := by
    refine hc_one_pos.trans_le (integral_mono hint_one hint_half fun z ↦ ?_)
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    · have hz0 : |z.ofLp 0| ≤ 1 := by
        calc
          |z.ofLp 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
          _ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hle : |z.ofLp 0| ≤ |z.ofLp 0| ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        have hsq := Real.sq_sqrt (abs_nonneg (z.ofLp 0))
        have hs_le : √|z.ofLp 0| ≤ 1 := by nlinarith [Real.sqrt_nonneg |z.ofLp 0|, hsq]
        nlinarith [Real.sqrt_nonneg |z.ofLp 0|, hsq]
      exact mul_le_mul_of_nonneg_right hle (hK.nonneg z)
    · simp [K, uniformBallKernel_apply, hz]
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(0 : ℝ), -1], !₂[(0 : ℝ), 1]}
  have hA_meas : MeasurableSet A := (Set.Finite.insert _ (finite_singleton _)).measurableSet
  have hP_A : ∀ᵐ x ∂P, x ∈ A := by
    rw [ae_iff]
    have h1 : !₂[(0 : ℝ), -1] ∉ {x | x ∉ A} := by simp [A]
    have h2 : !₂[(0 : ℝ), 1] ∉ {x | x ∉ A} := by simp [A]
    simp [P, h1, h2]
  have hω_ae : ∀ᵐ ω ∂μ, ∀ n : ℕ, ω n ∈ A := ae_all_iff.mpr fun n ↦
    (ae_map_iff (hX_meas n).aemeasurable hA_meas).mp (hmap n ▸ hP_A)
  have hA_coord : ∀ x ∈ A, x.ofLp 0 = 0 ∧ (x.ofLp 1 = -1 ∨ x.ofLp 1 = 1) := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx1
    · simp
    · rw [mem_singleton_iff.mp hx1]; simp
  let Y : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ := fun n ω ↦ (ω n).ofLp 1
  have hY_meas : ∀ n, Measurable (Y n) :=
    fun n ↦ (PiLp.continuous_apply 2 _ 1).measurable.comp (hX_meas n)
  have hY_mean : ∀ n, ∫ ω, Y n ω ∂μ = 0 := fun n ↦ by
    change ∫ ω, (X_seq n ω).ofLp 1 ∂μ = 0
    rw [← integral_map (hX_meas n).aemeasurable
      (PiLp.continuous_apply 2 _ 1).measurable.aestronglyMeasurable, hmap n, integral_rademacher2D]
    norm_num
  have hY_sq : ∀ n, ∫ ω, Y n ω * Y n ω ∂μ = 1 := fun n ↦ by
    have hae : (fun ω ↦ Y n ω * Y n ω) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      hω_ae.mono fun ω hω ↦ by rcases (hA_coord (ω n) (hω n)).2 with h | h <;> simp [Y, h]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hY_prod : ∀ i j : ℕ, i ≠ j → ∫ ω, Y i ω * Y j ω ∂μ = 0 := fun i j hij ↦ by
    have hind : Y i ⟂ᵢ[μ] Y j :=
      (hpw hij).comp (PiLp.continuous_apply 2 _ 1).measurable
        (PiLp.continuous_apply 2 _ 1).measurable
    have hmul := hind.integral_mul_eq_mul_integral
      (hY_meas i).aestronglyMeasurable (hY_meas j).aestronglyMeasurable
    simpa [Pi.mul_apply, hY_mean i, hY_mean j] using hmul
  have hmoments : ∀ N : ℕ, 0 < N →
      ∫ ω, saaOptVal (fun i : Fin N ↦ X_seq i ω) U F ∂μ ≤ -(N : ℝ)⁻¹ ∧
      ∀ h > 0, c_half * h ^ ((1 : ℝ) / 2) + c_one * h - Real.sqrt (N : ℝ)⁻¹ ≤
        ∫ ω, kernelOptVal K h (fun i : Fin N ↦ X_seq i ω) U F ∂μ := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    let S : (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, Y i ω
    have hS_meas : Measurable S :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hY_meas i)
    have hS_abs_le : ∀ᵐ ω ∂μ, |S ω| ≤ 1 := by
      filter_upwards [hω_ae] with ω hω
      dsimp [S]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      calc
        (N : ℝ)⁻¹ * |∑ i : Fin N, Y i ω| ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |Y i ω| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
        _ = (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases (hA_coord (ω i) (hω i)).2 with h | h <;> simp [Y, h]
        _ = 1 := by simp [inv_mul_cancel₀ hN_ne]
    have hS_abs_int : Integrable (fun ω ↦ |S ω|) μ :=
      Integrable.of_bound (continuous_abs.measurable.comp hS_meas).aestronglyMeasurable 1
        (hS_abs_le.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)
    have hS_sq_int : Integrable (fun ω ↦ (S ω) ^ 2) μ :=
      Integrable.of_bound (hS_meas.pow_const 2).aestronglyMeasurable 1
        (hS_abs_le.mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          nlinarith [abs_nonneg (S ω)])
    have hY_prod_int : ∀ i j : Fin N, Integrable (fun ω ↦ Y i ω * Y j ω) μ := fun i j ↦
      Integrable.of_bound ((hY_meas i).mul (hY_meas j)).aestronglyMeasurable 1
        (hω_ae.mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          rcases (hA_coord (ω i) (hω i)).2 with hi | hi <;>
            rcases (hA_coord (ω j) (hω j)).2 with hj | hj <;> simp [Y, hi, hj])
    have hS_sq_eq : ∫ ω, (S ω) ^ 2 ∂μ = (N : ℝ)⁻¹ := by
      have hexp_sq : (fun ω ↦ (S ω) ^ 2) = fun ω ↦
          (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, Y i ω * Y j ω := by
        ext ω; dsimp [S]; rw [mul_pow, sq (∑ i : Fin N, Y i ω), Finset.sum_mul_sum]
      rw [hexp_sq, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hY_prod_int i j]
      have hinner : ∀ i : Fin N, ∫ ω, (∑ j : Fin N, Y i ω * Y j ω) ∂μ = 1 := fun i ↦ by
        rw [integral_finsetSum Finset.univ fun j _ ↦ hY_prod_int i j,
          Finset.sum_eq_single i
            (fun j _ hji ↦ hY_prod i j (Fin.val_ne_of_ne hji.symm))
            (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
        exact hY_sq i
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      field_simp
    let m : ℝ := ∫ ω, |S ω| ∂μ
    have hm_lb : (N : ℝ)⁻¹ ≤ m := by
      rw [← hS_sq_eq]
      refine integral_mono_ae hS_sq_int hS_abs_int (hS_abs_le.mono fun ω hω ↦ ?_)
      dsimp only; rw [← sq_abs]; nlinarith [abs_nonneg (S ω)]
    have hm_ub : m ≤ Real.sqrt (N : ℝ)⁻¹ := by
      have hvar_nn : 0 ≤ ∫ ω, (|S ω| - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp_v : (fun ω ↦ (|S ω| - m) ^ 2) = fun ω ↦
          ((S ω) ^ 2 - (2 * m) * |S ω|) + m ^ 2 := by ext ω; rw [← sq_abs (S ω)]; ring
      have hsub_int : Integrable (fun ω ↦ (S ω) ^ 2 - (2 * m) * |S ω|) μ :=
        hS_sq_int.sub (hS_abs_int.const_mul (2 * m))
      rw [hexp_v, integral_add hsub_int (integrable_const _),
        integral_sub hS_sq_int (hS_abs_int.const_mul _), integral_const_mul, integral_const,
        probReal_univ, one_smul, hS_sq_eq] at hvar_nn
      have hm_sq : m ^ 2 ≤ (N : ℝ)⁻¹ := by dsimp [m] at hvar_nn ⊢; linarith
      have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
      calc
        m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_nn).symm
        _ ≤ Real.sqrt (N : ℝ)⁻¹ := Real.sqrt_le_sqrt hm_sq
    have hsaa_ae : (fun ω ↦ saaOptVal (fun i : Fin N ↦ X_seq i ω) U F) =ᵐ[μ] fun ω ↦ -|S ω| :=
      hω_ae.mono fun ω hω ↦ by
        have hobj : ∀ u : ℝ, saaObjective (fun i : Fin N ↦ X_seq i ω) F u = u * S ω := fun u ↦ by
          simp only [saaObjective_apply, X_seq, S]
          have hsum : ∑ i : Fin N, F u (ω i) = u * ∑ i : Fin N, Y i ω := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [F, Y]; rw [(hA_coord (ω i) (hω i)).1]; simp
          rw [hsum]; ring
        dsimp only; rw [saaOptVal_def, sInf_pair_image, hobj (-1), hobj 1]
        rcases le_total 0 (S ω) with hs | hs
        · rw [abs_of_nonneg hs, min_eq_left (by linarith)]; ring
        · rw [abs_of_nonpos hs, min_eq_right (by linarith)]; ring
    refine ⟨by rw [integral_congr_ae hsaa_ae, integral_neg]; linarith, fun h hh ↦ ?_⟩
    have hkern_ae : (fun ω ↦ kernelOptVal K h (fun i : Fin N ↦ X_seq i ω) U F) =ᵐ[μ]
        fun ω ↦ c_half * h ^ ((1 : ℝ) / 2) + c_one * h - |S ω| :=
      hω_ae.mono fun ω hω ↦ by
        have hobj : ∀ u : ℝ, kernelSampleObjective K h (fun i : Fin N ↦ X_seq i ω) F u =
            c_half * h ^ ((1 : ℝ) / 2) + c_one * h + u * S ω := fun u ↦ by
          simp only [kernelSampleObjective_apply, X_seq, S]
          have hterm : ∀ i : Fin N, ∫ z, F u (ω i + h • z) * K z ∂volume =
              (c_half * h ^ ((1 : ℝ) / 2) + c_one * h) + u * Y i ω := fun i ↦ by
            have h0 := (hA_coord (ω i) (hω i)).1
            have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ F u (ω i + h • z) * K z) =
                fun z ↦ (h ^ ((1 : ℝ) / 2) * (|z.ofLp 0| ^ ((1 : ℝ) / 2) * K z) +
                  h * (|z.ofLp 0| * K z)) +
                  ((u * Y i ω) * K z + (u * h) * (z.ofLp 1 * K z)) := by
              ext z; dsimp [F, Y]
              simp only [h0, zero_add, abs_mul, abs_of_pos hh, Real.mul_rpow hh.le (abs_nonneg _)]
              ring
            have hint_12 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
                h ^ ((1 : ℝ) / 2) * (|z.ofLp 0| ^ ((1 : ℝ) / 2) * K z) +
                  h * (|z.ofLp 0| * K z)) volume :=
              (hint_half.const_mul _).add (hint_one.const_mul _)
            have hint_34 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
                (u * Y i ω) * K z + (u * h) * (z.ofLp 1 * K z)) volume :=
              (hK.integrable.const_mul _).add (hint_z1.const_mul _)
            rw [heq, integral_add hint_12 hint_34,
              integral_add (hint_half.const_mul _) (hint_one.const_mul _),
              integral_add (hK.integrable.const_mul _) (hint_z1.const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
              hK.integral_eq_one, hK.integral_coord_mul_eq_zero 1]
            dsimp [c_half, c_one]; ring
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          field_simp
        dsimp only; rw [kernelOptVal_def, sInf_pair_image, hobj (-1), hobj 1]
        rcases le_total 0 (S ω) with hs | hs
        · rw [abs_of_nonneg hs, min_eq_left (by linarith)]; ring
        · rw [abs_of_nonpos hs, min_eq_right (by linarith)]; ring
    rw [integral_congr_ae hkern_ae, integral_sub (integrable_const _) hS_abs_int,
      integral_const, probReal_univ, one_smul]
    linarith
  have hsaa_neg : ∀ N : ℕ, 0 < N →
      ∫ ω, saaOptVal (fun i : Fin N ↦ X_seq i ω) U F ∂μ < stochOptVal P U F := fun N hN ↦ by
    rw [hval_opt]
    have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
    linarith [(hmoments N hN).1]
  have hno_bound : ¬ ∃ L > 0, ∃ α ∈ Ioc (0 : ℝ) 2, ∀ N : ℕ, 0 < N → ∀ h > 0,
      ∫ ω, kernelOptVal K h (fun i : Fin N ↦ X_seq i ω) U F ∂μ - stochOptVal P U F ≤
        L * h ^ α := by
    rintro ⟨L, hL, α, _, hbound⟩
    refine two_term_rpow_not_le_single_rpow (α := α) hc_half_pos hc_one_pos hL fun h hh ↦ ?_
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (c_half * h ^ ((1 : ℝ) / 2) + c_one * h) - L * h ^ α
    have hε : 0 < ε := sub_pos.mpr hlt
    let N : ℕ := Nat.floor (ε⁻¹ ^ 2) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_gt : ε⁻¹ ^ 2 < (N : ℝ) := by
      dsimp only [N]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (ε⁻¹ ^ 2)
    have hinv_lt : (N : ℝ)⁻¹ < ε ^ 2 := by
      have hε_sq_pos : 0 < ε⁻¹ ^ 2 := by positivity
      calc
        (N : ℝ)⁻¹ < (ε⁻¹ ^ 2)⁻¹ := inv_strictAnti₀ hε_sq_pos hN_gt
        _ = ε ^ 2 := by field_simp
    have hsqrt_lt : Real.sqrt (N : ℝ)⁻¹ < ε := by
      calc
        Real.sqrt (N : ℝ)⁻¹ < Real.sqrt (ε ^ 2) :=
          Real.sqrt_lt_sqrt (inv_nonneg.mpr (Nat.cast_nonneg N)) hinv_lt
        _ = ε := Real.sqrt_sq hε.le
    have hb := hbound N hN_pos h hh
    rw [hval_opt, sub_zero] at hb
    have hlb := (hmoments N hN_pos).2 h hh
    dsimp [ε] at hsqrt_lt
    linarith
  exact ⟨hK, hK2, hμ_prob, hP_prob, (Set.Finite.insert (-1) (finite_singleton 1)).isCompact,
    ⟨-1, Or.inl rfl⟩, ⟨-1, Or.inl rfl, 1, Or.inr rfl, by norm_num⟩, hX_meas, hmap, hiindep, hpw,
    fun x ↦ (by dsimp [F]; fun_prop : Continuous fun u ↦ F u x).continuousOn,
    hmem_opt, hval_opt, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hmod⟩,
    hsaa_neg, hno_bound⟩

end Discrepancy2

/-! ### 3. Non-Uniform Modulus Refutes Convex Dispersion Bounds -/

section Discrepancy3

/-- Counterexample showing that a modulus of continuity assumed solely at $\hat{u} \in S = \{0\}$
fails to control the dispersion, standard deviation, and RMSE of $\theta_K^{(1)}$ with
$(L, \alpha) = (2 \bar{m}_1(K), 1) = (1, 1)$: on $U = \{0, 1\}$ with symmetric Rademacher $X_0 \in
\{\pm 1\}$ and convex $F(u, x) = (1 - u)(2 x_0 + 10) + u(1000 |x_0 - 1| + 11)$,
$\theta_K^{(1)}(\mathrm{false}) = 8$ and $\theta_K^{(1)}(\mathrm{true}) = 11 + 500 h$ for
$h \in (0, 1 / 500)$, violating all three bounds on every $(0, h^*)$. -/
theorem counterexample_theorem7_nonuniform_modulus :
    let K : EuclideanSpace ℝ (Fin 1) → ℝ := uniformBallKernel 1
    let U : Set ℝ := {0, 1}
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let X_0 : Bool → EuclideanSpace ℝ (Fin 1) :=
      fun b ↦ if b then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := μ.map X_0
    let F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun u x ↦ (1 - u) * (2 * x.ofLp 0 + 10) + u * (1000 * |x.ofLp 0 - 1| + 11)
    let L : ℝ := 2 * kernelAbsMoment K 1
    let α : ℝ := 1
    IsSymmetricDensityKernel K ∧ HasPosFiniteSecondMoment K ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ u ∈ U, ConvexOn ℝ univ (F u)) ∧
      stochOptVal P U F = 10 ∧ stochOptSet P U F = {0} ∧
      (∀ x z, |F 0 (x + z) - F 0 x| ≤ 2 * ‖z‖ ^ (1 : ℝ)) ∧ L = 1 ∧ α ∈ Ioc (0 : ℝ) 2 ∧
      ∫ ω, saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ = 19 / 2 ∧
      ∫ ω, saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ < stochOptVal P U F ∧
      (∀ h ∈ Ioo (0 : ℝ) (1 / 500),
        kernelOptVal K h (fun _ : Fin 1 ↦ X_0 false) U F = 8 ∧
        kernelOptVal K h (fun _ : Fin 1 ↦ X_0 true) U F = 11 + 500 * h) ∧
      (¬ ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
        ∫ ω, |kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F -
            ∫ ω', kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω') U F ∂μ| ∂μ ≤
          ∫ ω, |saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F -
            ∫ ω', saaOptVal (fun _ : Fin 1 ↦ X_0 ω') U F ∂μ| ∂μ + L * h ^ α) ∧
      (¬ ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
        (∫ ω, (kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F -
            ∫ ω', kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω') U F ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
          (∫ ω, (saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F -
            ∫ ω', saaOptVal (fun _ : Fin 1 ↦ X_0 ω') U F ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) +
            L * h ^ α) ∧
      (¬ ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
        (∫ ω, (kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F -
            stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
          (∫ ω, (saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F -
            stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L * h ^ α) := by
  intro K U μ X_0 P F L α
  have hK : IsSymmetricDensityKernel K := isSymmetricDensityKernel_uniformBallKernel 1
  have hK2 : HasPosFiniteSecondMoment K := hasPosFiniteSecondMoment_uniformBallKernel 1
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_bool_unif
  have hX_meas : Measurable X_0 := measurable_of_countable X_0
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr hμ_prob
  have hX_false : (X_0 false).ofLp 0 = -1 := by simp [X_0]
  have hX_true : (X_0 true).ofLp 0 = 1 := by simp [X_0]
  have hconv : ∀ u ∈ U, ConvexOn ℝ univ (F u) := by
    intro u hu; rcases mem_insert_iff.mp hu with rfl | hu1
    · refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
      dsimp [F]; simp; linarith
    · obtain rfl : u = 1 := mem_singleton_iff.mp hu1
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp [F]; simp only [sub_self, zero_mul, zero_add, one_mul]
      have hsplit : a * x.ofLp 0 + b * y.ofLp 0 - 1 = a * (x.ofLp 0 - 1) + b * (y.ofLp 0 - 1) := by
        linear_combination hab
      have habs : |a * x.ofLp 0 + b * y.ofLp 0 - 1| ≤ a * |x.ofLp 0 - 1| + b * |y.ofLp 0 - 1| := by
        rw [hsplit]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha,
          abs_of_nonneg hb])
      linarith
  have hF_meas : ∀ u, Measurable (F u) := fun u ↦ by dsimp [F]; fun_prop
  have hexp0 : expectedObjective P F 0 = 10 := by
    rw [expectedObjective_apply, integral_map hX_meas.aemeasurable (hF_meas 0).aestronglyMeasurable,
      integral_bool_unif]
    dsimp [F]; rw [hX_false, hX_true]; norm_num
  have hexp1 : expectedObjective P F 1 = 1011 := by
    rw [expectedObjective_apply, integral_map hX_meas.aemeasurable (hF_meas 1).aestronglyMeasurable,
      integral_bool_unif]
    dsimp [F]; rw [hX_false, hX_true]; norm_num
  have hstoch_val : stochOptVal P U F = 10 := by
    rw [stochOptVal_def, sInf_pair_image, hexp0, hexp1]; norm_num
  have hstoch_set : stochOptSet P U F = {0} := by
    ext u; rw [mem_stochOptSet_iff, mem_singleton_iff]; constructor
    · rintro ⟨hu, hmin⟩; have hle := isMinOn_iff.mp hmin 0 (Or.inl rfl)
      rcases mem_insert_iff.mp hu with rfl | hu1
      · rfl
      · rw [mem_singleton_iff.mp hu1, hexp1, hexp0] at hle; norm_num at hle
    · rintro rfl; refine ⟨Or.inl rfl, isMinOn_iff.mpr fun v hv ↦ ?_⟩
      rcases mem_insert_iff.mp hv with rfl | hv1
      · exact le_rfl
      · rw [mem_singleton_iff.mp hv1, hexp0, hexp1]; norm_num
  have hmod0 : ∀ x z : EuclideanSpace ℝ (Fin 1), |F 0 (x + z) - F 0 x| ≤ 2 * ‖z‖ ^ (1 : ℝ) :=
    fun x z ↦ by
      rw [show F 0 (x + z) - F 0 x = 2 * z.ofLp 0 by dsimp [F]; simp; ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_fin_one, Real.rpow_one]
  have hL_eq : L = 1 := by
    change 2 * kernelAbsMoment (uniformBallKernel 1) 1 = 1
    rw [kernelAbsMoment_uniformBallKernel_one zero_le_one]; norm_num
  have hsaa_f : saaOptVal (fun _ : Fin 1 ↦ X_0 false) U F = 8 := by
    rw [saaOptVal_def, sInf_pair_image, saaObjective_fin_one, saaObjective_fin_one]
    dsimp [F]; rw [hX_false]; norm_num
  have hsaa_t : saaOptVal (fun _ : Fin 1 ↦ X_0 true) U F = 11 := by
    rw [saaOptVal_def, sInf_pair_image, saaObjective_fin_one, saaObjective_fin_one]
    dsimp [F]; rw [hX_true]; norm_num
  have hsaa_mean : ∫ ω, saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ = 19 / 2 := by
    rw [integral_bool_unif, hsaa_f, hsaa_t]; norm_num
  have hint_lin_K := integrable_mul_uniformBallKernel_one continuous_id'
  have hkern_0 : ∀ (h : ℝ) (b : Bool),
      kernelSampleObjective K h (fun _ : Fin 1 ↦ X_0 b) F 0 = 2 * (X_0 b).ofLp 0 + 10 :=
    fun h b ↦ by
      rw [kernelSampleObjective_fin_one]
      have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ F 0 (X_0 b + h • z) * K z) =
          fun z ↦ (2 * (X_0 b).ofLp 0 + 10) * K z + (2 * h) * (z.ofLp 0 * K z) := by
        ext z; dsimp [F]; simp; ring
      rw [heq, integral_add (hK.integrable.const_mul _) (hint_lin_K.const_mul _),
        integral_const_mul, integral_const_mul, hK.integral_eq_one,
        hK.integral_coord_mul_eq_zero 0]; ring
  have hkern_vals : ∀ h ∈ Ioo (0 : ℝ) (1 / 500),
      kernelOptVal K h (fun _ : Fin 1 ↦ X_0 false) U F = 8 ∧
      kernelOptVal K h (fun _ : Fin 1 ↦ X_0 true) U F = 11 + 500 * h := by
    rintro h ⟨hh0, hh_ub⟩; constructor
    · rw [kernelOptVal_def, sInf_pair_image, hkern_0 h false, hX_false]
      have hge11 : 11 ≤ kernelSampleObjective K h (fun _ : Fin 1 ↦ X_0 false) F 1 := by
        rw [kernelSampleObjective_fin_one]
        have hc : Continuous fun t : ℝ ↦ 1000 * |(-1 + h * t) - 1| + 11 := by fun_prop
        have heq_f : (fun z : EuclideanSpace ℝ (Fin 1) ↦ F 1 (X_0 false + h • z) * K z) =
            fun z ↦ (1000 * |(-1 + h * z.ofLp 0) - 1| + 11) * K z := by
          ext z; dsimp [F]; simp [hX_false]
        rw [show (11 : ℝ) = ∫ z, 11 * K z ∂volume by
          rw [integral_const_mul, hK.integral_eq_one, mul_one]]
        refine integral_mono (hK.integrable.const_mul 11)
          (heq_f ▸ integrable_mul_uniformBallKernel_one hc) fun z ↦
          mul_le_mul_of_nonneg_right ?_ (hK.nonneg z)
        have habs := abs_nonneg ((X_0 false).ofLp 0 + h * z.ofLp 0 - 1)
        dsimp [F]; linarith
      exact (min_eq_left (by linarith)).trans (by norm_num)
    · rw [kernelOptVal_def, sInf_pair_image, hkern_0 h true, hX_true]
      have hval1 : kernelSampleObjective K h (fun _ : Fin 1 ↦ X_0 true) F 1 = 11 + 500 * h := by
        rw [kernelSampleObjective_fin_one]
        have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ F 1 (X_0 true + h • z) * K z) =
            fun z ↦ (1000 * h) * (‖z‖ ^ (1 : ℝ) * K z) + 11 * K z := by
          ext z; dsimp [F]
          rw [hX_true, add_sub_cancel_left, abs_mul, abs_of_pos hh0, norm_fin_one, Real.rpow_one]
          ring
        rw [heq, integral_add
          ((integrable_rpow_norm_mul_uniformBallKernel 1 zero_le_one).const_mul _)
          (hK.integrable.const_mul 11), integral_const_mul, integral_const_mul,
          ← kernelAbsMoment_apply, kernelAbsMoment_uniformBallKernel_one zero_le_one,
          hK.integral_eq_one]
        norm_num; ring
      rw [hval1]; exact min_eq_right (by linarith)
  have hsaa_mad : ∫ ω, |saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F -
      ∫ ω', saaOptVal (fun _ : Fin 1 ↦ X_0 ω') U F ∂μ| ∂μ = 3 / 2 := by
    rw [hsaa_mean, integral_bool_unif, hsaa_f, hsaa_t]; norm_num
  have hsaa_sd : (∫ ω, (saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F -
      ∫ ω', saaOptVal (fun _ : Fin 1 ↦ X_0 ω') U F ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) = 3 / 2 := by
    rw [hsaa_mean, integral_bool_unif, hsaa_f, hsaa_t, ← Real.sqrt_eq_rpow,
      show (1 / 2 : ℝ) * (8 - 19 / 2) ^ 2 + (1 / 2 : ℝ) * (11 - 19 / 2) ^ 2 = (3 / 2) ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
  have hsaa_mse : ∫ ω, (saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F - stochOptVal P U F) ^ 2 ∂μ =
      5 / 2 := by rw [hstoch_val, integral_bool_unif, hsaa_f, hsaa_t]; norm_num
  have hex_bad : ∀ h_star > 0, ∃ h ∈ Ioo 0 h_star,
      kernelOptVal K h (fun _ : Fin 1 ↦ X_0 false) U F = 8 ∧
      kernelOptVal K h (fun _ : Fin 1 ↦ X_0 true) U F = 11 + 500 * h ∧
      ∫ ω', kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω') U F ∂μ = 19 / 2 + 250 * h :=
    fun h_star hh_star ↦ by
      let h := min (h_star / 2) (1 / 1000)
      have hh_pos : 0 < h := lt_min (half_pos hh_star) (by norm_num)
      obtain ⟨hkf, hkt⟩ := hkern_vals h ⟨hh_pos, (min_le_right _ _).trans_lt (by norm_num)⟩
      exact ⟨h, ⟨hh_pos, (min_le_left _ _).trans_lt (half_lt_self hh_star)⟩, hkf, hkt,
        by rw [integral_bool_unif, hkf, hkt]; ring⟩
  have hno_mad : ¬ ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      ∫ ω, |kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F -
          ∫ ω', kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω') U F ∂μ| ∂μ ≤
        ∫ ω, |saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F -
          ∫ ω', saaOptVal (fun _ : Fin 1 ↦ X_0 ω') U F ∂μ| ∂μ + L * h ^ α := by
    rintro ⟨h_star, hh_star, hbound⟩
    obtain ⟨h, hh_mem, hkf, hkt, hk_mean⟩ := hex_bad h_star hh_star
    have hb := hbound h hh_mem; have hh_pos : 0 < h := hh_mem.1
    rw [hk_mean, integral_bool_unif, hkf, hkt, hsaa_mad, hL_eq,
      show (8 : ℝ) - (19 / 2 + 250 * h) = -(3 / 2 + 250 * h) by ring,
      show 11 + 500 * h - (19 / 2 + 250 * h) = 3 / 2 + 250 * h by ring,
      abs_neg, abs_of_pos (by positivity)] at hb
    dsimp [α] at hb; rw [Real.rpow_one] at hb; linarith
  have hno_sd : ¬ ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      (∫ ω, (kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F -
          ∫ ω', kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω') U F ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F -
          ∫ ω', saaOptVal (fun _ : Fin 1 ↦ X_0 ω') U F ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) +
          L * h ^ α := by
    rintro ⟨h_star, hh_star, hbound⟩
    obtain ⟨h, hh_mem, hkf, hkt, hk_mean⟩ := hex_bad h_star hh_star
    have hb := hbound h hh_mem; have hh_pos : 0 < h := hh_mem.1
    rw [hk_mean, integral_bool_unif, hkf, hkt, hsaa_sd, hL_eq, ← Real.sqrt_eq_rpow,
      show (1 / 2 : ℝ) * (8 - (19 / 2 + 250 * h)) ^ 2 +
        (1 / 2 : ℝ) * (11 + 500 * h - (19 / 2 + 250 * h)) ^ 2 = (3 / 2 + 250 * h) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at hb
    dsimp [α] at hb; rw [Real.rpow_one] at hb; linarith
  have hno_rmse : ¬ ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      (∫ ω, (kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F -
          stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F -
          stochOptVal P U F) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + L * h ^ α := by
    rintro ⟨h_star, hh_star, hbound⟩
    obtain ⟨h, hh_mem, hkf, hkt, _⟩ := hex_bad h_star hh_star
    have hb := hbound h hh_mem; have hh_pos : 0 < h := hh_mem.1
    have hk_mse : ∫ ω, (kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F -
        stochOptVal P U F) ^ 2 ∂μ = 5 / 2 + 500 * h + 125000 * h ^ 2 := by
      rw [hstoch_val, integral_bool_unif, hkf, hkt]; ring
    rw [hk_mse, hsaa_mse, hL_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hb
    dsimp [α] at hb; rw [Real.rpow_one] at hb
    have hs_sq : (√(5 / 2 : ℝ)) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
    have hs_lt_two : √(5 / 2 : ℝ) < 2 := by nlinarith [Real.sqrt_nonneg (5 / 2 : ℝ), hs_sq]
    have hlhs_sq := Real.sq_sqrt (by positivity : 0 ≤ 5 / 2 + 500 * h + 125000 * h ^ 2)
    have hle_sq : 5 / 2 + 500 * h + 125000 * h ^ 2 ≤ (√(5 / 2 : ℝ) + h) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (5 / 2 + 500 * h + 125000 * h ^ 2),
        Real.sqrt_nonneg (5 / 2 : ℝ), hlhs_sq]
    nlinarith [hs_sq, hs_lt_two, sq_nonneg h]
  exact ⟨hK, hK2, hμ_prob, hP_prob, (Set.Finite.insert 0 (finite_singleton 1)).isCompact,
    ⟨0, Or.inl rfl⟩, hconv, hstoch_val, hstoch_set, hmod0, hL_eq, ⟨by norm_num, by norm_num⟩,
    hsaa_mean, by rw [hsaa_mean, hstoch_val]; norm_num, hkern_vals, hno_mad, hno_sd, hno_rmse⟩

end Discrepancy3

/-! ### 4. Sample-Dependent Minimizer Refutes Expected Hessian Trace Reduction -/

section Discrepancy4

private def cubicCounterexampleScalar (u t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * u ^ 3 * t ^ 3 + (1 / 2 : ℝ) * u ^ 2 * t ^ 2 - 10 * u * t

private lemma contDiff_cubicCounterexampleScalar (u : ℝ) :
    ContDiff ℝ 3 (cubicCounterexampleScalar u) := by
  unfold cubicCounterexampleScalar; fun_prop

private lemma iteratedDeriv_two_cubicCounterexampleScalar (u t : ℝ) :
    iteratedDeriv 2 (cubicCounterexampleScalar u) t = -3 * u ^ 3 * t + u ^ 2 := by
  have hd1 : deriv (cubicCounterexampleScalar u) =
      fun s : ℝ ↦ -(3 / 2 : ℝ) * u ^ 3 * s ^ 2 + u ^ 2 * s - 10 * u := by
    ext s; unfold cubicCounterexampleScalar
    have hp3 : HasDerivAt (fun r : ℝ ↦ -(1 / 2 : ℝ) * u ^ 3 * r ^ 3)
        (-(3 / 2 : ℝ) * u ^ 3 * s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).const_mul (-(1 / 2 : ℝ) * u ^ 3) using 1; ring
    have hp2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 * r ^ 2) (u ^ 2 * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * u ^ 2) using 1; ring
    exact ((hp3.add hp2).sub (by simpa using (hasDerivAt_id s).const_mul (10 * u))).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hq2 : HasDerivAt (fun s : ℝ ↦ -(3 / 2 : ℝ) * u ^ 3 * s ^ 2) (-3 * u ^ 3 * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (-(3 / 2 : ℝ) * u ^ 3) using 1; ring
  exact (show HasDerivAt (fun s : ℝ ↦ -(3 / 2 : ℝ) * u ^ 3 * s ^ 2 + u ^ 2 * s - 10 * u)
      (-3 * u ^ 3 * t + u ^ 2) t by
    convert (hq2.add (by simpa using (hasDerivAt_id t).const_mul (u ^ 2))).sub
      (hasDerivAt_const t (10 * u)) using 1; ring).deriv

private def finOneLinearIsometryEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv :=
    { toFun := fun x ↦ x.ofLp 0
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      invFun := fun t ↦ EuclideanSpace.single 0 t
      left_inv := fun x ↦ by ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
      right_inv := fun _ ↦ by simp }
  norm_map' := fun x ↦ by change |x.ofLp 0| = ‖x‖; rw [norm_fin_one]

@[simp] private lemma finOneLinearIsometryEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    finOneLinearIsometryEquiv x = x.ofLp 0 := rfl

/-- Counterexample showing that deterministic expected Hessian trace positivity
$\mathbb{E}[\Delta_x F(u, X)] = 1 > 0$ fails to yield bias reduction under `uniformBallKernel 1`
when the sample minimizer correlates with $X_0$: on $U = \{-1, 1\}$ with symmetric Rademacher
$X_0 \in \{\pm 1\}$ and $F(u, x) = -\frac{1}{2} u^3 x_0^3 + \frac{1}{2} u^2 x_0^2 - 10 u x_0$,
$\theta = 1 / 2$ and $\mathbb{E}[\theta_{\mathrm{SAA}}^{(1)}] = -10$, yet
$\mathbb{E}[\theta_K^{(1)}] = -10 - h^2 / 3$ strictly worsens the bias for all $h > 0$. -/
theorem counterexample_theorem9_sample_dependent_minimizer :
    let K : EuclideanSpace ℝ (Fin 1) → ℝ := uniformBallKernel 1
    let U : Set ℝ := {-1, 1}
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let X_0 : Bool → EuclideanSpace ℝ (Fin 1) :=
      fun b ↦ if b then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := μ.map X_0
    let F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun u x ↦ -(1 / 2 : ℝ) * u ^ 3 * (x.ofLp 0) ^ 3 +
        (1 / 2 : ℝ) * u ^ 2 * (x.ofLp 0) ^ 2 - 10 * u * (x.ofLp 0)
    IsSymmetricDensityKernel K ∧ HasPosFiniteSecondMoment K ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧
      (∀ u ∈ U, ContDiff ℝ 2 (F u)) ∧
      (∀ u ∈ U, ∫ x, Laplacian.laplacian (F u) x ∂P = 1) ∧
      (∀ u ∈ U, ∀ x y,
        ‖iteratedFDeriv ℝ 2 (F u) (x + y) - iteratedFDeriv ℝ 2 (F u) x‖ ≤ 3 * ‖y‖ ^ (1 : ℝ)) ∧
      stochOptVal P U F = 1 / 2 ∧
      ∫ ω, saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ = -10 ∧
      ∫ ω, saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ < stochOptVal P U F ∧
      (∀ h > 0, ∫ ω, kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ = -10 - h ^ 2 / 3) ∧
      (∀ h > 0, |∫ ω, saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ - stochOptVal P U F| <
        |∫ ω, kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ - stochOptVal P U F|) ∧
      ¬ ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
        |∫ ω, kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ - stochOptVal P U F| ≤
          |∫ ω, saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ - stochOptVal P U F| := by
  intro K U μ X_0 P F
  have hK : IsSymmetricDensityKernel K := isSymmetricDensityKernel_uniformBallKernel 1
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_bool_unif
  have hX_meas : Measurable X_0 := measurable_of_countable X_0
  have hP_prob := (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr hμ_prob
  have hX_false : (X_0 false).ofLp 0 = -1 := by simp [X_0]
  have hX_true : (X_0 true).ofLp 0 = 1 := by simp [X_0]
  let e := finOneLinearIsometryEquiv
  have hF_comp : ∀ u, F u = cubicCounterexampleScalar u ∘ e := fun _ ↦ rfl
  have hcd2 : ∀ u ∈ U, ContDiff ℝ 2 (F u) := fun u _ ↦
    hF_comp u ▸ ((contDiff_cubicCounterexampleScalar u).of_le (by norm_num)).comp e.contDiff
  have hit2 : ∀ u x, iteratedFDeriv ℝ 2 (F u) x =
      (iteratedFDeriv ℝ 2 (cubicCounterexampleScalar u) (e x)).compContinuousLinearMap
        fun _ ↦ (e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := fun u x ↦
    hF_comp u ▸ (e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).iteratedFDeriv_comp_right
      ((contDiff_cubicCounterexampleScalar u).of_le (by norm_num)) x le_rfl
  have hlap_eq : ∀ u x, Laplacian.laplacian (F u) x = -3 * u ^ 3 * x.ofLp 0 + u ^ 2 := fun u x ↦ by
    have hb := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (F u)
      (EuclideanSpace.basisFun (Fin 1) ℝ)) x
    rw [hb, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hit2 u x]
    have hv1 : e (EuclideanSpace.basisFun (Fin 1) ℝ 0) = 1 := by simp [e]
    have hvec : (fun i : Fin 2 ↦ (e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (![EuclideanSpace.basisFun (Fin 1) ℝ 0, EuclideanSpace.basisFun (Fin 1) ℝ 0] i)) =
        fun _ : Fin 2 ↦ (1 : ℝ) := by ext i; fin_cases i <;> exact hv1
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hvec,
      ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_two_cubicCounterexampleScalar]; rfl
  have hlap_int : ∀ u ∈ U, ∫ x, Laplacian.laplacian (F u) x ∂P = 1 := fun u hu ↦ by
    have hm : Measurable (Laplacian.laplacian (F u)) := by rw [funext (hlap_eq u)]; fun_prop
    rw [integral_map hX_meas.aemeasurable hm.aestronglyMeasurable, integral_bool_unif,
      hlap_eq, hlap_eq, hX_false, hX_true]
    rcases mem_insert_iff.mp hu with rfl | hu1
    · norm_num
    · rw [mem_singleton_iff.mp hu1]; norm_num
  have hhess_lip : ∀ u ∈ U, ∀ x y,
      ‖iteratedFDeriv ℝ 2 (F u) (x + y) - iteratedFDeriv ℝ 2 (F u) x‖ ≤ 3 * ‖y‖ ^ (1 : ℝ) :=
    fun u hu x y ↦ by
      rw [hit2 u (x + y), hit2 u x]
      have hsub_clm :
          (iteratedFDeriv ℝ 2 (cubicCounterexampleScalar u) (e (x + y))).compContinuousLinearMap
            (fun _ ↦ (e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) -
          (iteratedFDeriv ℝ 2 (cubicCounterexampleScalar u) (e x)).compContinuousLinearMap
            (fun _ ↦ (e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) =
          (iteratedFDeriv ℝ 2 (cubicCounterexampleScalar u) (e (x + y)) -
            iteratedFDeriv ℝ 2 (cubicCounterexampleScalar u) (e x)).compContinuousLinearMap
            (fun _ ↦ (e : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by ext m; simp
      rw [hsub_clm, ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv,
        iteratedFDeriv_eq_equiv_comp, Function.comp_apply, Function.comp_apply, ← map_sub,
        LinearIsometryEquiv.norm_map, iteratedDeriv_two_cubicCounterexampleScalar,
        iteratedDeriv_two_cubicCounterexampleScalar,
        show e (x + y) = x.ofLp 0 + y.ofLp 0 from rfl,
        show e x = x.ofLp 0 from rfl,
        show (-3 * u ^ 3 * (x.ofLp 0 + y.ofLp 0) + u ^ 2) - (-3 * u ^ 3 * x.ofLp 0 + u ^ 2) =
          (-3 * u ^ 3) * y.ofLp 0 by ring,
        Real.norm_eq_abs, abs_mul, norm_fin_one, Real.rpow_one]
      rcases mem_insert_iff.mp hu with rfl | hu1
      · norm_num
      · rw [mem_singleton_iff.mp hu1]; norm_num
  have hF_meas : ∀ u, Measurable (F u) := fun u ↦ by dsimp [F]; fun_prop
  have hexp_u : ∀ u ∈ U, expectedObjective P F u = 1 / 2 := fun u hu ↦ by
    rw [expectedObjective_apply, integral_map hX_meas.aemeasurable (hF_meas u).aestronglyMeasurable,
      integral_bool_unif]
    dsimp [F]; rw [hX_false, hX_true]
    rcases mem_insert_iff.mp hu with rfl | hu1
    · norm_num
    · rw [mem_singleton_iff.mp hu1]; norm_num
  have hstoch_val : stochOptVal P U F = 1 / 2 := by
    rw [stochOptVal_def, sInf_pair_image, hexp_u (-1) (Or.inl rfl), hexp_u 1 (Or.inr rfl), min_self]
  have hsaa_f : saaOptVal (fun _ : Fin 1 ↦ X_0 false) U F = -10 := by
    rw [saaOptVal_def, sInf_pair_image, saaObjective_fin_one, saaObjective_fin_one]
    dsimp [F]; rw [hX_false]; norm_num
  have hsaa_t : saaOptVal (fun _ : Fin 1 ↦ X_0 true) U F = -10 := by
    rw [saaOptVal_def, sInf_pair_image, saaObjective_fin_one, saaObjective_fin_one]
    dsimp [F]; rw [hX_true]; norm_num
  have hsaa_mean : ∫ ω, saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ = -10 := by
    rw [integral_bool_unif, hsaa_f, hsaa_t]; norm_num
  have hkern_eval : ∀ (h u : ℝ) (b : Bool),
      kernelSampleObjective K h (fun _ : Fin 1 ↦ X_0 b) F u =
        F u (X_0 b) + ((1 / 2 : ℝ) * u ^ 2 - (3 / 2 : ℝ) * u ^ 3 * (X_0 b).ofLp 0) *
          (h ^ 2 / 3) := fun h u b ↦ by
    rw [kernelSampleObjective_fin_one]; let x₀ := (X_0 b).ofLp 0
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ F u (X_0 b + h • z) * K z) = fun z ↦
        F u (X_0 b) * K z +
          ((-(3 / 2 : ℝ) * u ^ 3 * x₀ ^ 2 * h + u ^ 2 * x₀ * h - 10 * u * h) * (z.ofLp 0 * K z) +
            ((((1 / 2 : ℝ) * u ^ 2 - (3 / 2 : ℝ) * u ^ 3 * x₀) * h ^ 2) * (‖z‖ ^ (2 : ℝ) * K z) +
              (-(1 / 2 : ℝ) * u ^ 3 * h ^ 3) * ((z.ofLp 0) ^ 3 * K z))) := by
      ext z; rw [show ‖z‖ ^ (2 : ℝ) = (z.ofLp 0) ^ 2 by rw [Real.rpow_two, norm_fin_one, sq_abs]]
      dsimp [F, x₀]; ring
    have hint1 := integrable_mul_uniformBallKernel_one continuous_id'
    have hint2 := integrable_rpow_norm_mul_uniformBallKernel 1 (by norm_num : (0 : ℝ) ≤ 2)
    have hint3 := integrable_mul_uniformBallKernel_one (continuous_pow 3)
    have hodd3 : ∫ z : EuclideanSpace ℝ (Fin 1), (z.ofLp 0) ^ 3 * K z ∂volume = 0 := by
      change ∫ z : EuclideanSpace ℝ (Fin 1), (z.ofLp 0) ^ 3 * uniformBallKernel 1 z ∂volume = 0
      rw [integral_mul_uniformBallKernel_one (fun t : ℝ ↦ t ^ 3), integral_pow]; norm_num
    let c₁ : ℝ := -(3 / 2 : ℝ) * u ^ 3 * x₀ ^ 2 * h + u ^ 2 * x₀ * h - 10 * u * h
    let c₂ : ℝ := ((1 / 2 : ℝ) * u ^ 2 - (3 / 2 : ℝ) * u ^ 3 * x₀) * h ^ 2
    let c₃ : ℝ := -(1 / 2 : ℝ) * u ^ 3 * h ^ 3
    have hint23 : Integrable (fun z ↦ c₂ * (‖z‖ ^ (2 : ℝ) * K z) +
        c₃ * ((z.ofLp 0) ^ 3 * K z)) volume := (hint2.const_mul c₂).add (hint3.const_mul c₃)
    have hint123 : Integrable (fun z ↦ c₁ * (z.ofLp 0 * K z) + (c₂ * (‖z‖ ^ (2 : ℝ) * K z) +
        c₃ * ((z.ofLp 0) ^ 3 * K z))) volume := (hint1.const_mul c₁).add hint23
    rw [heq, integral_add (hK.integrable.const_mul _) hint123,
      integral_add (hint1.const_mul c₁) hint23,
      integral_add (hint2.const_mul c₂) (hint3.const_mul c₃),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hK.integral_eq_one, hK.integral_coord_mul_eq_zero 0, ← kernelAbsMoment_apply,
      kernelAbsMoment_uniformBallKernel_one (by norm_num), hodd3]
    dsimp [c₁, c₂, c₃]; norm_num [x₀]; ring
  have hkern_mean : ∀ h > 0, ∫ ω, kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ =
      -10 - h ^ 2 / 3 := fun h _ ↦ by
    have hkf : kernelOptVal K h (fun _ : Fin 1 ↦ X_0 false) U F = -10 - h ^ 2 / 3 := by
      rw [kernelOptVal_def, sInf_pair_image, hkern_eval h (-1) false, hkern_eval h 1 false]
      dsimp [F]; rw [hX_false]; norm_num; exact min_eq_left (by nlinarith [sq_nonneg h])
    have hkt : kernelOptVal K h (fun _ : Fin 1 ↦ X_0 true) U F = -10 - h ^ 2 / 3 := by
      rw [kernelOptVal_def, sInf_pair_image, hkern_eval h (-1) true, hkern_eval h 1 true]
      dsimp [F]; rw [hX_true]; norm_num; exact min_eq_right (by nlinarith [sq_nonneg h])
    rw [integral_bool_unif, hkf, hkt]; ring
  have hstrict_worse : ∀ h > 0,
      |∫ ω, saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ - stochOptVal P U F| <
        |∫ ω, kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ - stochOptVal P U F| :=
    fun h hh ↦ by
      rw [hsaa_mean, hkern_mean h hh, hstoch_val,
        show (-10 : ℝ) - 1 / 2 = -(21 / 2) by ring,
        show -10 - h ^ 2 / 3 - 1 / 2 = -(21 / 2 + h ^ 2 / 3) by ring,
        abs_neg, abs_neg, abs_of_pos (by norm_num), abs_of_pos (by positivity)]
      linarith [sq_pos_of_pos hh]
  have hno_hstar : ¬ ∃ h_star > 0, ∀ h ∈ Ioo 0 h_star,
      |∫ ω, kernelOptVal K h (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ - stochOptVal P U F| ≤
        |∫ ω, saaOptVal (fun _ : Fin 1 ↦ X_0 ω) U F ∂μ - stochOptVal P U F| := by
    rintro ⟨h_star, hh_star, hle⟩
    exact (hstrict_worse (h_star / 2) (half_pos hh_star)).not_ge
      (hle (h_star / 2) ⟨half_pos hh_star, half_lt_self hh_star⟩)
  exact ⟨hK, hasPosFiniteSecondMoment_uniformBallKernel 1, hμ_prob, hP_prob, hcd2, hlap_int,
    hhess_lip, hstoch_val, hsaa_mean, by rw [hsaa_mean, hstoch_val]; norm_num, hkern_mean,
    hstrict_worse, hno_hstar⟩

end Discrepancy4

/-! ### 5. Missing Factor $N$ in Unnormalized Gaussian-Smoothed LASSO Penalty -/

section Discrepancy5

private lemma sInf_and_argmin_of_quadratic {g : ℝ → ℝ} {U : Set ℝ} {β₀ c : ℝ} (hβ₀ : β₀ ∈ U)
    (hg0 : g β₀ = c) (hmin : ∀ β : ℝ, c ≤ g β ∧ (g β ≤ c → β = β₀)) :
    sInf (g '' U) = c ∧ {β ∈ U | IsMinOn g U β} = {β₀} := by
  refine ⟨le_antisymm ((csInf_le ⟨c, forall_mem_image.mpr fun β _ ↦ (hmin β).1⟩
    ⟨β₀, hβ₀, rfl⟩).trans_eq hg0)
    (le_csInf ⟨_, β₀, hβ₀, rfl⟩ (forall_mem_image.mpr fun β _ ↦ (hmin β).1)), ?_⟩
  ext β; simp only [Set.mem_ofPred_eq, mem_singleton_iff]; constructor
  · exact fun ⟨_, hm⟩ ↦ (hmin β).2 ((isMinOn_iff.mp hm β₀ hβ₀).trans_eq hg0)
  · rintro rfl; exact ⟨hβ₀, isMinOn_iff.mpr fun γ₀ _ ↦ hg0.symm ▸ (hmin γ₀).1⟩

/-- Counterexample to the unnormalized Gaussian-smoothed LASSO penalty with $\kappa = h_N^2$ instead
of $N h_N^2$: for $m = 1$ ($\tilde{x} \in \mathbb{R}^2$), $N = 2$, $A = I_2$,
$K = \mathcal{N}(0, I_2)$ density, $h_N = 1$, feasible set $U = \{\beta \in \mathbb{R} \mid
|\beta| \le 10\}$, identical observations $\tilde{X}^0 = \tilde{X}^1 = (1, 1)$, and
$\tilde{\beta}(\beta) = (-1, \beta)$, the unnormalized smoothed sum equals
$2(\beta - 1)^2 + 2(1 + \beta^2)$ (unique minimizer $\{1 / 2\}$, minimum $3$), whereas the
regularized objective with $\kappa = h_N^2 = 1$ equals $2(\beta - 1)^2 + (1 + \beta^2)$ (unique
minimizer $\{2 / 3\} \ne \{1 / 2\}$, minimum $5 / 3 \ne 3$). -/
theorem counterexample_corollary10_unnormalized_lasso_penalty :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 A
    let h_N : ℝ := 1
    let U : Set ℝ := {β : ℝ | |β| ≤ 10}
    let X_tilde : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
    let beta_tilde : ℝ → EuclideanSpace ℝ (Fin 2) := fun β ↦ !₂[-1, β]
    let smoothedObj : ℝ → ℝ := fun β ↦
      ∑ i : Fin 2, ∫ x_tilde,
        (⟪beta_tilde β, x_tilde⟫) ^ 2 * K (h_N⁻¹ • (X_tilde i - x_tilde)) * (h_N ^ 2)⁻¹ ∂volume
    let regObj : ℝ → ℝ := fun β ↦
      (∑ _i : Fin 2, (1 - β * 1) ^ 2) +
        h_N ^ 2 * ⟪beta_tilde β, A.toEuclideanLin (beta_tilde β)⟫
    A.PosDef ∧ IsSymmetricDensityKernel K ∧
      (∀ β ∈ U, smoothedObj β = 2 * (β - 1) ^ 2 + 2 * (1 + β ^ 2)) ∧
      sInf (smoothedObj '' U) = 3 ∧ {β ∈ U | IsMinOn smoothedObj U β} = {1 / 2} ∧
      kernelOptSet K h_N X_tilde U (fun β x_tilde ↦ (⟪beta_tilde β, x_tilde⟫) ^ 2) = {1 / 2} ∧
      (∀ β ∈ U, regObj β = 2 * (β - 1) ^ 2 + (1 + β ^ 2)) ∧
      sInf (regObj '' U) = 5 / 3 ∧ {β ∈ U | IsMinOn regObj U β} = {2 / 3} ∧
      {β ∈ U | IsMinOn regObj U β} ≠ {β ∈ U | IsMinOn smoothedObj U β} ∧
      sInf (regObj '' U) ≠ sInf (smoothedObj '' U) := by
  intro A K h_N U X_tilde beta_tilde smoothedObj regObj
  have hA : A.PosDef := Matrix.PosDef.one
  let γ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 A
  have hγ_wd := TauCeti.Probability.multivariateGaussian_eq_withDensity hA 0
  have hpdf_meas := TauCeti.Probability.measurable_multivariateGaussianPDF 0 A
  have hpdf_lt := ae_of_all volume (TauCeti.Probability.multivariateGaussianPDF_lt_top 0 A)
  have hint_γ_eq : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ∫ z, φ z ∂γ = ∫ z, φ z * K z ∂volume := fun φ ↦ by
    rw [show γ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 A) from hγ_wd,
      integral_withDensity_eq_integral_toReal_smul hpdf_meas hpdf_lt]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]
  have hK_one : ∫ z, K z ∂volume = 1 := by
    have h1 : ∫ _z, (1 : ℝ) ∂γ = 1 := by simp [γ]
    rw [hint_γ_eq] at h1; simpa using h1
  have hK_symm : ∀ z, K (-z) = K z := fun z ↦ by
    dsimp only [K]; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; simp
  have hK := isSymmetricDensityKernel_iff.mpr ⟨integrable_of_integral_eq_one hK_one,
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 A, hK_one, hK_symm⟩
  have hinner_X : ∀ β : ℝ, ⟪beta_tilde β, !₂[1, 1]⟫ = β - 1 := fun β ↦ by
    simp [beta_tilde, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hinner_A : ∀ β : ℝ, ⟪beta_tilde β, A.toEuclideanLin (beta_tilde β)⟫ = 1 + β ^ 2 := fun β ↦ by
    suffices ‖!₂[-1, β]‖ ^ 2 = 1 + β ^ 2 by simpa [A, beta_tilde]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]; simp
  have hquad_γ : ∀ β : ℝ, ∫ z, (⟪beta_tilde β, !₂[1, 1] + z⟫) ^ 2 ∂γ =
      (β - 1) ^ 2 + (1 + β ^ 2) := fun β ↦ by
    let v := beta_tilde β
    have hv_mem2 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, z⟫) 2 γ :=
      (innerSL ℝ v).comp_memLp' IsGaussian.memLp_two_id
    have hv_int1 := hv_mem2.integrable one_le_two
    have hv_int2 := hv_mem2.integrable_sq
    have hv_mean : ∫ z, ⟪v, z⟫ ∂γ = 0 := by
      have hc := (innerSL ℝ v).integral_comp_comm (IsGaussian.integrable_id (μ := γ))
      dsimp [γ] at hc ⊢; rw [integral_id_multivariateGaussian, inner_zero_right] at hc; exact hc
    have hv_sq : ∫ z, ⟪v, z⟫ ^ 2 ∂γ = 1 + β ^ 2 := by
      have hcov := covarianceBilin_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
        hA.posSemidef v v
      rw [covarianceBilin_apply IsGaussian.memLp_two_id, integral_id_multivariateGaussian',
        show (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, z - 0⟫ * ⟪v, z - 0⟫) = fun z ↦ ⟪v, z⟫ ^ 2 by
          ext z; simp [sq]] at hcov
      exact hcov.trans (by simp [A, v, beta_tilde, dotProduct, Fin.sum_univ_two]; ring)
    have hexpand : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (⟪v, !₂[1, 1] + z⟫) ^ 2) = fun z ↦
        (β - 1) ^ 2 + (2 * (β - 1) * ⟪v, z⟫ + ⟪v, z⟫ ^ 2) := by
      ext z; rw [inner_add_right, hinner_X β]; ring
    have hint12 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
        2 * (β - 1) * ⟪v, z⟫ + ⟪v, z⟫ ^ 2) γ := (hv_int1.const_mul _).add hv_int2
    rw [hexpand, integral_add (integrable_const _) hint12,
      integral_add (hv_int1.const_mul _) hv_int2, integral_const, integral_const_mul,
      hv_mean, hv_sq]; simp [γ]
  have hsmoothed_all : ∀ β : ℝ, smoothedObj β = 2 * (β - 1) ^ 2 + 2 * (1 + β ^ 2) := fun β ↦ by
    have hterm : ∀ i : Fin 2, ∫ x_tilde,
        (⟪beta_tilde β, x_tilde⟫) ^ 2 * K (h_N⁻¹ • (X_tilde i - x_tilde)) * (h_N ^ 2)⁻¹ ∂volume =
        (β - 1) ^ 2 + (1 + β ^ 2) := fun i ↦ by
      have hcov := integral_add_smul_mul_eq_inv_pow_mul_integral
        (fun x_tilde : EuclideanSpace ℝ (Fin 2) ↦ (⟪beta_tilde β, x_tilde⟫) ^ 2) K (X_tilde i)
        (by norm_num : (0 : ℝ) < h_N)
      have hrhs : ∫ x_tilde,
          (⟪beta_tilde β, x_tilde⟫) ^ 2 * K (h_N⁻¹ • (X_tilde i - x_tilde)) * (h_N ^ 2)⁻¹ ∂volume =
          (h_N ^ 2)⁻¹ * ∫ y, (⟪beta_tilde β, y⟫) ^ 2 * K (h_N⁻¹ • (y - X_tilde i)) ∂volume := by
        dsimp [h_N]; simp only [inv_one, one_pow, mul_one, one_mul, one_smul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [← neg_sub y (X_tilde i), hK_symm]
      rw [hrhs, ← hcov]; dsimp [h_N, X_tilde]; simp only [one_smul]
      rw [← hint_γ_eq]; exact hquad_γ β
    dsimp only [smoothedObj]
    have hconst : (fun i : Fin 2 ↦ ∫ x_tilde,
        (⟪beta_tilde β, x_tilde⟫) ^ 2 * K (h_N⁻¹ • (X_tilde i - x_tilde)) * (h_N ^ 2)⁻¹ ∂volume) =
        fun _ ↦ (β - 1) ^ 2 + (1 + β ^ 2) := funext hterm
    rw [hconst, Fin.sum_univ_two]; ring
  have hreg_all : ∀ β : ℝ, regObj β = 2 * (β - 1) ^ 2 + (1 + β ^ 2) := fun β ↦ by
    dsimp [regObj, h_N]; rw [Fin.sum_univ_two, hinner_A β]; ring
  have hhalf_U : (1 / 2 : ℝ) ∈ U := by simp [U, abs_le]; norm_num
  have htwothirds_U : (2 / 3 : ℝ) ∈ U := by simp [U, abs_le]; norm_num
  obtain ⟨hsInf_smoothed, hargmin_smoothed⟩ :=
    sInf_and_argmin_of_quadratic (g := smoothedObj) (c := 3) hhalf_U
      (by rw [hsmoothed_all]; norm_num) fun β ↦ by
        rw [hsmoothed_all β,
          show 2 * (β - 1) ^ 2 + 2 * (1 + β ^ 2) = 4 * (β - 1 / 2) ^ 2 + 3 by ring]
        exact ⟨by nlinarith [sq_nonneg (β - 1 / 2)], fun _ ↦ by nlinarith [sq_nonneg (β - 1 / 2)]⟩
  obtain ⟨hsInf_reg, hargmin_reg⟩ :=
    sInf_and_argmin_of_quadratic (g := regObj) (c := 5 / 3) htwothirds_U
      (by rw [hreg_all]; norm_num) fun β ↦ by
        rw [hreg_all β, show 2 * (β - 1) ^ 2 + (1 + β ^ 2) = 3 * (β - 2 / 3) ^ 2 + 5 / 3 by ring]
        exact ⟨by nlinarith [sq_nonneg (β - 2 / 3)], fun _ ↦ by nlinarith [sq_nonneg (β - 2 / 3)]⟩
  have hkernelOptSet :
      kernelOptSet K h_N X_tilde U (fun β x_tilde ↦ (⟪beta_tilde β, x_tilde⟫) ^ 2) = {1 / 2} := by
    have hk_eq : kernelSampleObjective K h_N X_tilde
        (fun β x_tilde ↦ (⟪beta_tilde β, x_tilde⟫) ^ 2) = fun β ↦ (2 : ℝ)⁻¹ * smoothedObj β := by
      ext β; rw [kernelSampleObjective_eq_inv_pow_sum_integral K (by norm_num : (0 : ℝ) < h_N)]
      dsimp [smoothedObj, h_N]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [one_pow, inv_one, one_mul, mul_one, one_smul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [← neg_sub (X_tilde i) y, hK_symm]
    ext β; rw [mem_kernelOptSet_iff, hk_eq, ← hargmin_smoothed]; simp only [Set.mem_ofPred_eq,
      isMinOn_iff]
    exact ⟨fun ⟨hβ, hm⟩ ↦ ⟨hβ, fun v hv ↦ by linarith [hm v hv]⟩,
      fun ⟨hβ, hm⟩ ↦ ⟨hβ, fun v hv ↦ by linarith [hm v hv]⟩⟩
  refine ⟨hA, hK, fun β _ ↦ hsmoothed_all β, hsInf_smoothed, hargmin_smoothed, hkernelOptSet,
    fun β _ ↦ hreg_all β, hsInf_reg, hargmin_reg, ?_, ?_⟩
  · rw [hargmin_reg, hargmin_smoothed]; intro heq
    have hmem : (2 / 3 : ℝ) ∈ ({1 / 2} : Set ℝ) := heq ▸ mem_singleton (2 / 3 : ℝ)
    rw [mem_singleton_iff] at hmem; norm_num at hmem
  · rw [hsInf_reg, hsInf_smoothed]; norm_num

end Discrepancy5

end Papers.arxiv_2103_07553

end
