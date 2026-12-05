module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tareq Y. Al-Naffouri, Muhammad Moinuddin,
   Anum Ali, "Mean-square Analysis of the NLMS Algorithm", arXiv:2108.03721 (v1),
   https://arxiv.org/abs/2108.03721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Papers.arxiv_2108_03721.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Layercake
import Papers.arxiv_2108_03721.ExponentialIntegrals
import TauCeti.Probability.Cdf

/-!
# CDFs and Moments of Isotropic Quadratic-Form Ratios

This module formalizes Sections IV-A, IV-B, IV-C, and Appendix A of the source paper in Lean with
standard axioms. Using the exponential-tail characterization of linear combinations of independent
unit-rate exponential random variables, it derives the cumulative distribution functions of
diagonal quadratic-form ratios and specializes them to $s_{k\bar{k}}$ and $s_k$, evaluates the
first and second moments of $s_k$ and the second moment of $s_{k\bar{k}}$ via layer-cake
integration and partial fractions, deduces closed-form entries of the moment matrices
$\bar{A}$, $A$, $\bar{B}$, and $B$, and constructs explicit counterexamples to the unsimplified and
expanded closed-form formulas for $\mathbb{E}[s_{k\bar{k}}^2]$ stated in the source paper.

## Main declarations

* `prob_rvSkkbar_le_eq_isotropic`, `cdf_diagQuadRatio`: isotropic event equivalence and general
  diagonal quadratic-form ratio CDF under $\mathcal{CN}(0, I_M)$.
* `cdf_rvSkkbar`, `cdf_rvSkkbar_of_noncollision`, `cdf_rvSkkbar_of_mem_Ioo`,
  `cdf_rvSkkbar_of_nonpos`, `cdf_rvSkkbar_eq_one_of_le`: CDF of $s_{k\bar{k}}$.
* `cdf_rvSk`, `cdf_rvSk_of_noncollision`, `cdf_rvSk_of_mem_Ioo`, `cdf_rvSk_of_nonpos`,
  `cdf_rvSk_eq_one_of_le`, `one_sub_eigDiff_mul_pos`: CDF of $s_k$ and denominator positivity.
* `expect_rvSk_eq_integral_Ioi`, `expect_rvSk_eq_intervalIntegral`,
  `expect_rvSk_sq_eq_intervalIntegral`, `cdf_rvSk_eq_lagrange_of_mem_Ioo`,
  `expect_rvSk_unsimplified`, `expect_rvSk`, `expect_rvSk_sq_unsimplified`, `expect_rvSk_sq`:
  first and second moments of $s_k$.
* `expect_rvSkkbar_sq_eq_intervalIntegral`, `sigmaBarPair`, `cCoeffSkkbar`,
  `cdf_rvSkkbar_eq_lagrange_of_mem_Ioo`, `expect_rvSkkbar_sq`: second moment of $s_{k\bar{k}}$.
* `whitenedA_diag_closed`, `momentA_diag_closed`, `whitenedB_diag_closed`, `momentB_diag_closed`,
  `whitenedB_offDiag_closed`, `momentB_offDiag_closed`: closed-form entries of $\bar{A}$, $A$,
  $\bar{B}$, and $B$.
* `paperCkiRaw`, `paperSkkbarMom2Raw`, `paperSkkbarMom2Expanded`, `counterexample_finalsmom2`,
  `counterexample_finalsmom22`: literal source formulas and $M = 4$ counterexamples.

## Source correspondence

* `Report_v2.tex` (`arXiv:2108.03721v1`, Section IV & Appendix A):
  - Eq. (20), Eq. (22), Eq. (24):
    `prob_rvSkkbar_le_eq_isotropic`, `cdf_diagQuadRatio`, `cdf_rvSkkbar`, `cdf_rvSk`.
  - Eq. (25)–(26), Eq. (28)–(31): `expect_rvSk_eq_integral_Ioi`,
    `expect_rvSk_eq_intervalIntegral`, `expect_rvSk_unsimplified`, `expect_rvSk`,
    `expect_rvSk_sq_eq_intervalIntegral`, `expect_rvSk_sq_unsimplified`, `expect_rvSk_sq`.
  - Eq. (32), Eq. (35): `expect_rvSkkbar_sq_eq_intervalIntegral`,
    `sigmaBarPair`, `cCoeffSkkbar`, `expect_rvSkkbar_sq`, `paperCkiRaw`, `paperSkkbarMom2Raw`,
    `paperSkkbarMom2Expanded`, `counterexample_finalsmom2`, `counterexample_finalsmom22`.

## Formalization notes

* In Eq. (32)–(35) (`Report_v2.tex`, lines 435–455), the paper's closed-form expressions for
  $\mathbb{E}[s_{k\bar{k}}^2]$ omit $p_{\bar{k}}$ from
  $1 - \sum_{i \neq k,\bar{k}} p_i = p_k + p_{\bar{k}}$, retain exponent $M - 1$ instead of $2$ in
  $c_{ki}$ and $c_{\bar{k}i}$ after canceling $x^{M-3}$, and misformat the logarithmic terms. On
  $M = 4$, $\lambda = (1, 2, 3, 4)$, $k = 0$, $\bar{k} = 1$, both `paperSkkbarMom2Raw` and
  `paperSkkbarMom2Expanded` disagree with $\mathbb{E}[s_{01}^2]$ (`counterexample_finalsmom2`,
  `counterexample_finalsmom22`), while `expect_rvSkkbar_sq` proves the repaired formula.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2108_03721

/-! ### 1. Layer-cake tail identities and integration helpers -/

private lemma measurable_rvSk {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) :
    Measurable (rvSk lam k) := by
  rw [show rvSk lam k = fun ubar ↦ ‖ubar k‖ ^ 2 / diagQuadForm lam ubar from
    funext (rvSk_def lam k)]
  exact ((measurable_pi_apply k).norm.pow_const 2).div (measurable_diagQuadForm lam)

private lemma measurable_rvSkkbar {M : ℕ} (lam : Fin M → ℝ) (k kbar : Fin M) :
    Measurable (rvSkkbar lam k kbar) := by
  rw [show rvSkkbar lam k kbar = fun ubar ↦
    (Real.sqrt (lam k / lam kbar) * ‖ubar k‖ ^ 2 +
      Real.sqrt (lam kbar / lam k) * ‖ubar kbar‖ ^ 2) / diagQuadForm lam ubar from
    funext (rvSkkbar_def lam k kbar)]
  exact (((measurable_const.mul ((measurable_pi_apply k).norm.pow_const 2)).add
    (measurable_const.mul ((measurable_pi_apply kbar).norm.pow_const 2))).div
    (measurable_diagQuadForm lam))

private lemma one_sub_cdf_map_eq_measureReal_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (x : ℝ) :
    1 - ProbabilityTheory.cdf (μ.map f) x = μ.real {ω | x < f ω} := by
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, map_measureReal_apply hf measurableSet_Ioi]
  rfl

private lemma intervalIntegral_congr_Ioo {a b : ℝ} {f₁ f₂ : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f₁ x = f₂ x) :
    ∫ x in a..b, f₁ x = ∫ x in a..b, f₂ x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegrable_sum_apply {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  convert IntervalIntegrable.sum s h using 1; ext x; exact (Finset.sum_apply x s f).symm

private lemma integral_comp_eq_intervalIntegral_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ ω, 0 ≤ f ω) {B : ℝ} (hB : 0 ≤ B) (hf_le : ∀ ω, f ω ≤ B) (g G : ℝ → ℝ)
    (hg_cont : Continuous g) (hG0 : G 0 = 0) (hG_deriv : ∀ x, HasDerivAt G (g x) x) :
    ∫ ω, G (f ω) ∂μ = ∫ x in (0 : ℝ)..B, g x * (1 - ProbabilityTheory.cdf (μ.map f) x) := by
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 B)
  have _ : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_Ioc_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg_cont.norm.continuousOn
  let S : Set (Ω × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ B ∧ p.2 < f p.1}
  have hS_meas : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_lt measurable_snd (hf_meas.comp measurable_fst)))
  let F : Ω × ℝ → ℝ := S.indicator (fun p ↦ g p.2)
  have hF_int : Integrable F (μ.prod ν) := by
    refine Integrable.of_bound
      ((hg_cont.measurable.comp measurable_snd).indicator hS_meas).aestronglyMeasurable
      (max C 0) (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp only [F, indicator_of_mem hp]
      exact (hC ⟨p.2, ⟨hp.1.le, hp.2.1⟩, rfl⟩).trans (le_max_left C 0)
    · simp only [F, indicator_of_notMem hp, norm_zero]; exact le_max_right C 0
  have hlhs : ∫ p, F p ∂(μ.prod ν) = ∫ ω, G (f ω) ∂μ := by
    rw [integral_prod F hF_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hind : (fun x : ℝ ↦ F (ω, x)) = (Ioo 0 (f ω)).indicator g := by
      ext x; by_cases hx : x ∈ Ioo 0 (f ω)
      · simp [F, S, hx.1, hx.2.le.trans (hf_le ω), hx.2]
      · by_cases h1 : 0 < x ∧ x ≤ B ∧ x < f ω
        · exact absurd ⟨h1.1, h1.2.2⟩ hx
        · simp [F, S, h1, hx]
    dsimp only; rw [hind, integral_indicator measurableSet_Ioo]
    dsimp only [ν]
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo 0 (f ω) ⊆ Ioc 0 B from
        fun x hx ↦ ⟨hx.1, hx.2.le.trans (hf_le ω)⟩),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hf_nn ω),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG_deriv x)
        (hg_cont.intervalIntegrable 0 (f ω)), hG0, sub_zero]
  have hrhs : ∫ p, F p ∂(μ.prod ν) =
      ∫ x in (0 : ℝ)..B, g x * (1 - ProbabilityTheory.cdf (μ.map f) x) := by
    rw [integral_prod_symm F hF_int, intervalIntegral.integral_of_le hB]
    refine setIntegral_congr_fun measurableSet_Ioc fun x (hx : x ∈ Ioc 0 B) ↦ ?_
    have hind : (fun ω : Ω ↦ F (ω, x)) = {ω | x < f ω}.indicator (fun _ ↦ g x) := by
      ext ω; by_cases hω : x < f ω <;> simp [F, S, hx.1, hx.2, hω]
    rw [hind, integral_indicator (measurableSet_lt measurable_const hf_meas),
      setIntegral_const, smul_eq_mul, mul_comm _ (g x), one_sub_cdf_map_eq_measureReal_gt hf_meas]
  exact hlhs.symm.trans hrhs

private lemma integral_Ioi_eq_integral_interval_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hf_le : ∀ ω, f ω ≤ B) :
    ∫ x in Ioi (0 : ℝ), (1 - ProbabilityTheory.cdf (μ.map f) x) =
      ∫ x in (0 : ℝ)..B, (1 - ProbabilityTheory.cdf (μ.map f) x) := by
  have h0 : ∀ x ∈ Ioi B, 1 - ProbabilityTheory.cdf (μ.map f) x = 0 := fun x hx ↦ by
    have hempty : {ω | x < f ω} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦
      not_lt.mpr ((hf_le ω).trans (mem_Ioi.mp hx).le) hω
    rw [one_sub_cdf_map_eq_measureReal_gt hf_meas, hempty, measureReal_empty]
  have hint1 : IntegrableOn (fun x ↦ 1 - ProbabilityTheory.cdf (μ.map f) x) (Ioc 0 B) :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      (measurable_const.sub (monotone_cdf (μ.map f)).measurable).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _))]
        exact sub_le_self 1 (cdf_nonneg _ _))
  rw [← Ioc_union_Ioi_eq_Ioi hB, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint1
      (integrableOn_zero.congr_fun (fun x hx ↦ (h0 x hx).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioi h0, integral_zero, add_zero,
    intervalIntegral.integral_of_le hB]

/-! ### 2. Section IV-A & Appendix A: CDFs of `s_{k\bar{k}}` and `s_k` -/

private lemma diagQuadForm_x_mul_sub {M : ℕ} (lam σ : Fin M → ℝ) (x : ℝ) (z : Fin M → ℂ) :
    diagQuadForm (fun i ↦ x * lam i - σ i) z = x * diagQuadForm lam z - diagQuadForm σ z := by
  simp only [diagQuadForm_def, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Isotropic quadratic-form representation of the lower tail event for `s_{k\bar{k}}`. -/
theorem prob_rvSkkbar_le_eq_isotropic {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ i, 0 < lam i) {k kbar : Fin M} (hne : k ≠ kbar) (x : ℝ) :
    (stdComplexGaussian M).real {ubar | rvSkkbar lam k kbar ubar ≤ x} =
      (stdComplexGaussian M).real
        {ubar | 0 ≤ diagQuadForm (fun i ↦ x * lam i - sigmaPair lam k kbar i)
          (isotropicVec ubar)} := by
  refine measureReal_congr ?_
  filter_upwards [ae_ne_zero_stdComplexGaussian hM,
    ae_diagQuadForm_pos_stdComplexGaussian hM hlam] with ubar hubar hpos
  have hiso_pos : 0 < diagQuadForm lam (isotropicVec ubar) := by
    rw [isotropicVec_def, diagQuadForm_real_smul_right]
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr
      (vecNormSq_pos_of_ne_zero hubar)))) hpos
  rw [rvSkkbar_eq_isotropic_ratio lam hne hubar, div_le_iff₀ hiso_pos,
    diagQuadForm_x_mul_sub, sub_nonneg]

/-- Closed-form CDF of a general diagonal quadratic-form ratio under $\mathcal{CN}(0, I_M)$ at any
non-collision point. -/
theorem cdf_diagQuadRatio {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i)
    (σ : Fin M → ℝ) {x : ℝ}
    (hdist : ∀ i j, i ≠ j → (σ j - σ i) - (lam j - lam i) * x ≠ 0)
    (hne0 : ∀ i, lam i * x - σ i ≠ 0) :
    ProbabilityTheory.cdf
        ((stdComplexGaussian M).map (fun ubar ↦ diagQuadForm σ ubar / diagQuadForm lam ubar))
        x =
      ∑ i : Fin M, ((lam i * x - σ i) ^ (M - 1) * unitStep (lam i * x - σ i)) /
        ∏ j ∈ Finset.univ.erase i, ((σ j - σ i) - (lam j - lam i) * x) := by
  let f : (Fin M → ℂ) → ℝ := fun ubar ↦ diagQuadForm σ ubar / diagQuadForm lam ubar
  let c : Fin M → ℝ := fun i ↦ lam i * x - σ i
  have hc_inj : Function.Injective c := fun i j hij ↦ by
    by_contra hne
    exact hdist i j hne (by
      have : c i - c j = 0 := sub_eq_zero.mpr hij; dsimp only [c] at this; linarith)
  have hae : f ⁻¹' Iic x =ᵐ[stdComplexGaussian M]
      {ubar : Fin M → ℂ | 0 ≤ ∑ i : Fin M, c i * ‖ubar i‖ ^ 2} := by
    filter_upwards [ae_diagQuadForm_pos_stdComplexGaussian hM hlam] with ubar hpos
    have hsum :
        ∑ i : Fin M, c i * ‖ubar i‖ ^ 2 = x * diagQuadForm lam ubar - diagQuadForm σ ubar := by
      simp only [c, diagQuadForm_def, sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
      exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ by ring) rfl
    exact (div_le_iff₀ hpos).trans (by rw [hsum]; exact sub_nonneg.symm)
  rw [Measure.cdf_map (stdComplexGaussian M) f
      ((measurable_diagQuadForm σ).div (measurable_diagQuadForm lam)).aemeasurable x,
    measureReal_congr hae]
  have hpre : (fun (ubar : Fin M → ℂ) i ↦ ‖ubar i‖ ^ 2) ⁻¹' {w : Fin M → ℝ | 0 ≤ ∑ i, c i * w i} =
      {ubar : Fin M → ℂ | 0 ≤ ∑ i : Fin M, c i * ‖ubar i‖ ^ 2} := rfl
  have hmap : ((stdComplexGaussian M).map (fun (ubar : Fin M → ℂ) i ↦ ‖ubar i‖ ^ 2)).real
      {w : Fin M → ℝ | 0 ≤ ∑ i, c i * w i} =
      (stdComplexGaussian M).real
        ((fun (ubar : Fin M → ℂ) i ↦ ‖ubar i‖ ^ 2) ⁻¹' {w : Fin M → ℝ | 0 ≤ ∑ i, c i * w i}) :=
    map_measureReal_apply (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).norm.pow_const 2)
      (measurableSet_le measurable_const
        (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)))
  rw [← hpre, ← hmap, map_normSq_stdComplexGaussian M, expLinearTail_zero hM hc_inj hne0]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unitStep_def]
  exact congrArg (_ / ·) (Finset.prod_congr rfl fun j _ ↦ by dsimp only [c]; ring)

private lemma rvSkkbar_eq_diagQuadRatio {M : ℕ} (lam : Fin M → ℝ) {k kbar : Fin M}
    (hne : k ≠ kbar) :
    rvSkkbar lam k kbar =
      fun ubar ↦ diagQuadForm (sigmaPair lam k kbar) ubar / diagQuadForm lam ubar := by
  ext ubar; rw [rvSkkbar_def, diagQuadForm_sigmaPair_of_ne lam hne]

/-- Closed-form CDF of $s_{k\bar{k}}$ at any non-collision point. -/
theorem cdf_rvSkkbar_of_noncollision {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i)
    {k kbar : Fin M} (hne : k ≠ kbar) {x : ℝ}
    (hdist : ∀ i j, i ≠ j →
      (sigmaPair lam k kbar j - sigmaPair lam k kbar i) - (lam j - lam i) * x ≠ 0)
    (hne0 : ∀ i, lam i * x - sigmaPair lam k kbar i ≠ 0) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSkkbar lam k kbar)) x =
      ∑ i : Fin M,
        ((lam i * x - sigmaPair lam k kbar i) ^ (M - 1) *
            unitStep (lam i * x - sigmaPair lam k kbar i)) /
          ∏ j ∈ Finset.univ.erase i,
            ((sigmaPair lam k kbar j - sigmaPair lam k kbar i) - (lam j - lam i) * x) := by
  rw [rvSkkbar_eq_diagQuadRatio lam hne]
  exact cdf_diagQuadRatio (Fin.pos k) hlam (sigmaPair lam k kbar) hdist hne0

private lemma ae_pos_rvSkkbar {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i)
    (k kbar : Fin M) :
    ∀ᵐ ubar ∂stdComplexGaussian M, 0 < rvSkkbar lam k kbar ubar := by
  filter_upwards [ae_normSq_pos_stdComplexGaussian k,
    ae_diagQuadForm_pos_stdComplexGaussian (Fin.pos k) hlam] with ubar hk hD
  rw [rvSkkbar_def]
  exact div_pos (add_pos_of_pos_of_nonneg
    (mul_pos (Real.sqrt_pos.mpr (div_pos (hlam k) (hlam kbar))) hk)
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))) hD

/-- For every nonpositive $x \le 0$, both the CDF of $s_{k\bar{k}}$ and its closed-form formula
vanish unconditionally. -/
theorem cdf_rvSkkbar_of_nonpos {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i)
    (k kbar : Fin M) {x : ℝ} (hx : x ≤ 0) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSkkbar lam k kbar)) x = 0 ∧
      (∑ i : Fin M,
        ((lam i * x - sigmaPair lam k kbar i) ^ (M - 1) *
            unitStep (lam i * x - sigmaPair lam k kbar i)) /
          ∏ j ∈ Finset.univ.erase i,
            ((sigmaPair lam k kbar j - sigmaPair lam k kbar i) - (lam j - lam i) * x)) = 0 := by
  have hae : ∀ᵐ y ∂((stdComplexGaussian M).map (rvSkkbar lam k kbar)), x < y := by
    rw [ae_map_iff (measurable_rvSkkbar lam k kbar).aemeasurable measurableSet_Ioi]
    filter_upwards [ae_pos_rvSkkbar hlam k kbar] with ubar hpos
    exact hx.trans_lt hpos
  refine ⟨Measure.cdf_eq_zero_of_ae_lt _ hae, Finset.sum_eq_zero fun i _ ↦ ?_⟩
  have hsig : 0 ≤ sigmaPair lam k kbar i := by rw [sigmaPair_def]; split_ifs <;> positivity
  have hle : lam i * x - sigmaPair lam k kbar i ≤ 0 :=
    sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (hlam i).le hx).trans hsig)
  rw [unitStep_of_nonpos hle, mul_zero, zero_div]

private lemma mul_inv_sqrt_lt_sqrt_div {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x < 1 / Real.sqrt (a * b)) : a * x < Real.sqrt (a / b) := by
  have hsq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  refine (mul_lt_mul_of_pos_left hx ha).trans_eq ?_
  rw [mul_one_div, div_eq_iff hsq.ne', ← Real.sqrt_mul (div_pos ha hb).le,
    show (a / b) * (a * b) = a ^ 2 by field_simp [hb.ne'], Real.sqrt_sq ha.le]

private lemma eq_inv_sqrt_of_pair_diff {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h : a * x - Real.sqrt (a / b) = b * x - Real.sqrt (b / a)) :
    x = 1 / Real.sqrt (a * b) := by
  have hsq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have h1 : Real.sqrt (a / b) * Real.sqrt (a * b) = a := by
    rw [← Real.sqrt_mul (div_pos ha hb).le,
      show (a / b) * (a * b) = a ^ 2 by field_simp [hb.ne'], Real.sqrt_sq ha.le]
  have h2 : Real.sqrt (b / a) * Real.sqrt (a * b) = b := by
    rw [← Real.sqrt_mul (div_pos hb ha).le,
      show (b / a) * (a * b) = b ^ 2 by field_simp [ha.ne'], Real.sqrt_sq hb.le]
  have hdiff : Real.sqrt (a / b) - Real.sqrt (b / a) = (a - b) / Real.sqrt (a * b) := by
    rw [eq_div_iff hsq.ne', sub_mul, h1, h2]
  have hsub : (a - b) * x = (a - b) * (1 / Real.sqrt (a * b)) := by rw [mul_one_div]; linarith
  exact mul_left_cancel₀ (sub_ne_zero.mpr hab) hsub

private lemma rvSkkbar_noncollision_on_Ioo {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) {k kbar : Fin M}
    (hne : k ≠ kbar) {x : ℝ} (hx : x ∈ Ioo 0 (1 / Real.sqrt (lam k * lam kbar))) :
    (∀ i j, i ≠ j →
      (sigmaPair lam k kbar j - sigmaPair lam k kbar i) - (lam j - lam i) * x ≠ 0) ∧
    (∀ i, lam i * x - sigmaPair lam k kbar i ≠ 0) := by
  have hk := hlam k; have hkbar := hlam kbar
  have hx' : x < 1 / Real.sqrt (lam kbar * lam k) := by rw [mul_comm]; exact hx.2
  have hck : lam k * x - sigmaPair lam k kbar k < 0 := by
    rw [sigmaPair_apply_left, sub_neg]; exact mul_inv_sqrt_lt_sqrt_div hk hkbar hx.2
  have hckbar : lam kbar * x - sigmaPair lam k kbar kbar < 0 := by
    rw [sigmaPair_apply_right_of_ne lam hne, sub_neg]; exact mul_inv_sqrt_lt_sqrt_div hkbar hk hx'
  have hci : ∀ i, i ≠ k → i ≠ kbar → 0 < lam i * x - sigmaPair lam k kbar i := fun i h1 h2 ↦ by
    rw [sigmaPair_apply_of_ne lam h1 h2, sub_zero]; exact mul_pos (hlam i) hx.1
  refine ⟨fun i j hij heq ↦ ?_, fun i ↦ ?_⟩
  · have hdiff : lam i * x - sigmaPair lam k kbar i = lam j * x - sigmaPair lam k kbar j := by
      linarith
    by_cases hik : i = k <;> by_cases hjkbar : j = kbar
    · subst i j; rw [sigmaPair_apply_left, sigmaPair_apply_right_of_ne lam hne] at hdiff
      exact hx.2.ne (eq_inv_sqrt_of_pair_diff hk hkbar (hlam_inj.ne hne) hdiff)
    · subst i; have := hci j hij.symm hjkbar; linarith
    · subst j; have := hci i hik hij; linarith
    · by_cases hikbar : i = kbar <;> by_cases hjk : j = k
      · subst i j; rw [sigmaPair_apply_left, sigmaPair_apply_right_of_ne lam hne] at hdiff
        exact hx.2.ne (eq_inv_sqrt_of_pair_diff hk hkbar (hlam_inj.ne hne) hdiff.symm)
      · subst i; have := hci j hjk hij.symm; linarith
      · subst j; have := hci i hik hikbar; linarith
      · rw [sigmaPair_apply_of_ne lam hik hikbar, sigmaPair_apply_of_ne lam hjk hjkbar,
          sub_zero, sub_zero] at hdiff
        exact hij (hlam_inj (mul_right_cancel₀ hx.1.ne' hdiff))
  · by_cases hik : i = k
    · subst i; exact hck.ne
    · by_cases hikbar : i = kbar
      · subst i; exact hckbar.ne
      · exact (hci i hik hikbar).ne'

/-- Closed-form CDF of $s_{k\bar{k}}$ on the open support interval
$(0, (\sqrt{\lambda_k \lambda_{\bar{k}}})^{-1})$ with no extra non-collision assumptions. -/
theorem cdf_rvSkkbar_of_mem_Ioo {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) {k kbar : Fin M} (hne : k ≠ kbar) {x : ℝ}
    (hx : x ∈ Ioo 0 (1 / Real.sqrt (lam k * lam kbar))) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSkkbar lam k kbar)) x =
      ∑ i : Fin M,
        ((lam i * x - sigmaPair lam k kbar i) ^ (M - 1) *
            unitStep (lam i * x - sigmaPair lam k kbar i)) /
          ∏ j ∈ Finset.univ.erase i,
            ((sigmaPair lam k kbar j - sigmaPair lam k kbar i) - (lam j - lam i) * x) := by
  obtain ⟨hdist, hne0⟩ := rvSkkbar_noncollision_on_Ioo hlam_inj hlam hne hx
  exact cdf_rvSkkbar_of_noncollision hlam hne hdist hne0

/-- Unconditional closed-form CDF of $s_{k\bar{k}}$ for all
$x < (\sqrt{\lambda_k \lambda_{\bar{k}}})^{-1}$. -/
theorem cdf_rvSkkbar {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) {k kbar : Fin M} (hne : k ≠ kbar) {x : ℝ}
    (hx : x < 1 / Real.sqrt (lam k * lam kbar)) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSkkbar lam k kbar)) x =
      ∑ i : Fin M,
        ((lam i * x - sigmaPair lam k kbar i) ^ (M - 1) *
            unitStep (lam i * x - sigmaPair lam k kbar i)) /
          ∏ j ∈ Finset.univ.erase i,
            ((sigmaPair lam k kbar j - sigmaPair lam k kbar i) - (lam j - lam i) * x) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · obtain ⟨h1, h2⟩ := cdf_rvSkkbar_of_nonpos hlam k kbar hx0; exact h1.trans h2.symm
  · exact cdf_rvSkkbar_of_mem_Ioo hlam_inj hlam hne ⟨hx0, hx⟩

/-- For $x \ge (\sqrt{\lambda_k \lambda_{\bar{k}}})^{-1}$, the CDF of $s_{k\bar{k}}$ equals $1$. -/
theorem cdf_rvSkkbar_eq_one_of_le {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i)
    {k kbar : Fin M} (hne : k ≠ kbar) {x : ℝ}
    (hx : 1 / Real.sqrt (lam k * lam kbar) ≤ x) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSkkbar lam k kbar)) x = 1 := by
  refine Measure.cdf_eq_one_of_ae_le _ ?_
  rw [ae_map_iff (measurable_rvSkkbar lam k kbar).aemeasurable measurableSet_Iic]
  exact ae_of_all _ fun ubar ↦ (rvSkkbar_le_inv_sqrt hlam hne ubar).trans hx

private lemma rvSk_eq_diagQuadRatio {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) :
    rvSk lam k = fun ubar ↦
      diagQuadForm (fun i ↦ if i = k then (1 : ℝ) else 0) ubar / diagQuadForm lam ubar := by
  ext ubar; rw [rvSk_def, diagQuadForm_def (fun i ↦ if i = k then (1 : ℝ) else 0)]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma rvSk_formula_eq_diagQuadRatio {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) (x : ℝ) :
    (∑ i : Fin M,
      ((lam i * x - (if i = k then (1 : ℝ) else 0)) ^ (M - 1) *
          unitStep (lam i * x - (if i = k then (1 : ℝ) else 0))) /
        ∏ j ∈ Finset.univ.erase i,
          (((if j = k then (1 : ℝ) else 0) - (if i = k then 1 else 0)) - (lam j - lam i) * x)) =
      ((lam k * x - 1) ^ (M - 1) * unitStep (lam k * x - 1)) /
          (∏ j ∈ Finset.univ.erase k, (-1 - (lam j - lam k) * x)) +
        ∑ i ∈ Finset.univ.erase k,
          (lam i ^ (M - 1) * x ^ (M - 1) * unitStep (lam i * x)) /
            ((1 - (lam k - lam i) * x) *
              ∏ j ∈ (Finset.univ.erase k).erase i, ((lam i - lam j) * x)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i hi ↦ ?_)
  · simp only [↓reduceIte]
    congr 1; exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  · have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    simp only [hik, ↓reduceIte, sub_zero, mul_pow]
    congr 1
    rw [← Finset.mul_prod_erase _ _ hk_mem, Finset.erase_right_comm]
    refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun j hj ↦ ?_)
    have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp only [hjk, ↓reduceIte, zero_sub]; ring

/-- Closed-form CDF of $s_k$ at any non-collision point. -/
theorem cdf_rvSk_of_noncollision {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i) (k : Fin M)
    {x : ℝ}
    (hdist : ∀ i j, i ≠ j →
      ((if j = k then (1 : ℝ) else 0) - (if i = k then 1 else 0)) - (lam j - lam i) * x ≠ 0)
    (hne0 : ∀ i, lam i * x - (if i = k then (1 : ℝ) else 0) ≠ 0) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSk lam k)) x =
      ((lam k * x - 1) ^ (M - 1) * unitStep (lam k * x - 1)) /
          (∏ j ∈ Finset.univ.erase k, (-1 - (lam j - lam k) * x)) +
        ∑ i ∈ Finset.univ.erase k,
          (lam i ^ (M - 1) * x ^ (M - 1) * unitStep (lam i * x)) /
            ((1 - (lam k - lam i) * x) *
              ∏ j ∈ (Finset.univ.erase k).erase i, ((lam i - lam j) * x)) := by
  rw [rvSk_eq_diagQuadRatio lam k,
    cdf_diagQuadRatio (Fin.pos k) hlam (fun i ↦ if i = k then 1 else 0) hdist hne0,
    rvSk_formula_eq_diagQuadRatio]

private lemma ae_pos_rvSk {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i) (k : Fin M) :
    ∀ᵐ ubar ∂stdComplexGaussian M, 0 < rvSk lam k ubar := by
  filter_upwards [ae_normSq_pos_stdComplexGaussian k,
    ae_diagQuadForm_pos_stdComplexGaussian (Fin.pos k) hlam] with ubar hk hD
  rw [rvSk_def]; exact div_pos hk hD

/-- For every nonpositive $x \le 0$, both the CDF of $s_k$ and its closed-form formula vanish
unconditionally. -/
theorem cdf_rvSk_of_nonpos {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i) (k : Fin M)
    {x : ℝ} (hx : x ≤ 0) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSk lam k)) x = 0 ∧
      ((lam k * x - 1) ^ (M - 1) * unitStep (lam k * x - 1)) /
          (∏ j ∈ Finset.univ.erase k, (-1 - (lam j - lam k) * x)) +
        ∑ i ∈ Finset.univ.erase k,
          (lam i ^ (M - 1) * x ^ (M - 1) * unitStep (lam i * x)) /
            ((1 - (lam k - lam i) * x) *
              ∏ j ∈ (Finset.univ.erase k).erase i, ((lam i - lam j) * x)) = 0 := by
  have hae : ∀ᵐ y ∂((stdComplexGaussian M).map (rvSk lam k)), x < y := by
    rw [ae_map_iff (measurable_rvSk lam k).aemeasurable measurableSet_Ioi]
    filter_upwards [ae_pos_rvSk hlam k] with ubar hpos; exact hx.trans_lt hpos
  refine ⟨Measure.cdf_eq_zero_of_ae_lt _ hae, ?_⟩
  have hk0 : lam k * x - 1 ≤ 0 := by
    have : lam k * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hlam k).le hx; linarith
  rw [unitStep_of_nonpos hk0, mul_zero, zero_div, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [unitStep_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hlam i).le hx), mul_zero, zero_div]

/-- Strict positivity of $1 - (\lambda_k - \lambda_i) x$ for $x \in [0, \lambda_k^{-1}]$ when all
$\lambda_j > 0$. -/
theorem one_sub_eigDiff_mul_pos {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i) (k i : Fin M)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / lam k) :
    0 < 1 - (lam k - lam i) * x := by
  have hsub : 0 ≤ 1 - lam k * x := sub_nonneg.mpr ((le_div_iff₀' (hlam k)).mp hx1)
  rw [show 1 - (lam k - lam i) * x = (1 - lam k * x) + lam i * x by ring]
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · exact add_pos_of_nonneg_of_pos hsub (mul_pos (hlam i) hpos)

private lemma rvSk_noncollision_on_Ioo {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) (k : Fin M) {x : ℝ}
    (hx : x ∈ Ioo 0 (1 / lam k)) :
    (∀ i j, i ≠ j →
      ((if j = k then (1 : ℝ) else 0) - (if i = k then 1 else 0)) - (lam j - lam i) * x ≠ 0) ∧
    (∀ i, lam i * x - (if i = k then (1 : ℝ) else 0) ≠ 0) := by
  have hck : lam k * x - 1 < 0 := sub_neg.mpr ((lt_div_iff₀' (hlam k)).mp hx.2)
  refine ⟨fun i j hij heq ↦ ?_, fun i ↦ ?_⟩
  · by_cases hik : i = k
    · subst hik; have := one_sub_eigDiff_mul_pos hlam i j hx.1.le hx.2.le
      simp only [↓reduceIte, hij.symm] at heq; linarith
    · by_cases hjk : j = k
      · subst hjk; have := one_sub_eigDiff_mul_pos hlam j i hx.1.le hx.2.le
        simp only [↓reduceIte, hik] at heq; linarith
      · simp only [hik, hjk, ↓reduceIte, sub_self, zero_sub, neg_eq_zero] at heq
        rcases mul_eq_zero.mp heq with h0 | hx0
        · exact hij (hlam_inj (sub_eq_zero.mp h0).symm)
        · exact hx.1.ne' hx0
  · by_cases hik : i = k
    · subst hik; simp [hck.ne]
    · simp [hik, (mul_pos (hlam i) hx.1).ne']

/-- Closed-form CDF of $s_k$ on the open support interval $(0, \lambda_k^{-1})$ with no extra
non-collision assumptions. -/
theorem cdf_rvSk_of_mem_Ioo {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) (k : Fin M) {x : ℝ} (hx : x ∈ Ioo 0 (1 / lam k)) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSk lam k)) x =
      ((lam k * x - 1) ^ (M - 1) * unitStep (lam k * x - 1)) /
          (∏ j ∈ Finset.univ.erase k, (-1 - (lam j - lam k) * x)) +
        ∑ i ∈ Finset.univ.erase k,
          (lam i ^ (M - 1) * x ^ (M - 1) * unitStep (lam i * x)) /
            ((1 - (lam k - lam i) * x) *
              ∏ j ∈ (Finset.univ.erase k).erase i, ((lam i - lam j) * x)) := by
  obtain ⟨hdist, hne0⟩ := rvSk_noncollision_on_Ioo hlam_inj hlam k hx
  exact cdf_rvSk_of_noncollision hlam k hdist hne0

/-- Unconditional closed-form CDF of $s_k$ for all $x < \lambda_k^{-1}$. -/
theorem cdf_rvSk {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) (k : Fin M) {x : ℝ} (hx : x < 1 / lam k) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSk lam k)) x =
      ((lam k * x - 1) ^ (M - 1) * unitStep (lam k * x - 1)) /
          (∏ j ∈ Finset.univ.erase k, (-1 - (lam j - lam k) * x)) +
        ∑ i ∈ Finset.univ.erase k,
          (lam i ^ (M - 1) * x ^ (M - 1) * unitStep (lam i * x)) /
            ((1 - (lam k - lam i) * x) *
              ∏ j ∈ (Finset.univ.erase k).erase i, ((lam i - lam j) * x)) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · obtain ⟨h1, h2⟩ := cdf_rvSk_of_nonpos hlam k hx0; exact h1.trans h2.symm
  · exact cdf_rvSk_of_mem_Ioo hlam_inj hlam k ⟨hx0, hx⟩

/-- For $x \ge \lambda_k^{-1}$, the CDF of $s_k$ equals $1$. -/
theorem cdf_rvSk_eq_one_of_le {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i) (k : Fin M)
    {x : ℝ} (hx : 1 / lam k ≤ x) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSk lam k)) x = 1 := by
  refine Measure.cdf_eq_one_of_ae_le _ ?_
  rw [ae_map_iff (measurable_rvSk lam k).aemeasurable measurableSet_Iic]
  exact ae_of_all _ fun ubar ↦ (rvSk_le_inv hlam k ubar).trans (by simpa [one_div] using hx)

/-! ### 3. Section IV-B: First and Second Moments of `s_k` -/

/-- Layer-cake tail representation of $\mathbb{E}[s_k]$ on $(0, \infty)$. -/
theorem expect_rvSk_eq_integral_Ioi {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i)
    (k : Fin M) :
    ∫ ubar, rvSk lam k ubar ∂stdComplexGaussian M =
      ∫ x in Ioi (0 : ℝ),
        (1 - ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSk lam k)) x) := by
  rw [(integrable_rvSk hlam k).integral_eq_integral_meas_lt
    (ae_of_all _ (rvSk_nonneg (fun i ↦ (hlam i).le) k))]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
    (one_sub_cdf_map_eq_measureReal_gt (measurable_rvSk lam k) x).symm

/-- Layer-cake interval representation of $\mathbb{E}[s_k]$ on $[0, \lambda_k^{-1}]$. -/
theorem expect_rvSk_eq_intervalIntegral {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i)
    (k : Fin M) :
    ∫ ubar, rvSk lam k ubar ∂stdComplexGaussian M =
      ∫ x in (0 : ℝ)..(1 / lam k),
        (1 - ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSk lam k)) x) := by
  rw [expect_rvSk_eq_integral_Ioi hlam k]
  exact integral_Ioi_eq_integral_interval_of_le (measurable_rvSk lam k)
    (div_nonneg zero_le_one (hlam k).le) fun ubar ↦ by
      simpa [one_div] using rvSk_le_inv hlam k ubar

/-- Layer-cake interval representation of $\mathbb{E}[s_k^2]$ on $[0, \lambda_k^{-1}]$. -/
theorem expect_rvSk_sq_eq_intervalIntegral {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i)
    (k : Fin M) :
    ∫ ubar, rvSk lam k ubar ^ 2 ∂stdComplexGaussian M =
      ∫ x in (0 : ℝ)..(1 / lam k),
        2 * x * (1 - ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSk lam k)) x) :=
  integral_comp_eq_intervalIntegral_one_sub_cdf (measurable_rvSk lam k)
    (rvSk_nonneg (fun i ↦ (hlam i).le) k) (div_nonneg zero_le_one (hlam k).le)
    (fun ubar ↦ by simpa [one_div] using rvSk_le_inv hlam k ubar)
    (fun x ↦ 2 * x) (fun x ↦ x ^ 2) (continuous_const.mul continuous_id) (by norm_num)
    fun x ↦ by simpa using hasDerivAt_pow 2 x

/-- Simplified Lagrange partial-fraction form of the CDF of $s_k$ on $(0, \lambda_k^{-1})$. -/
theorem cdf_rvSk_eq_lagrange_of_mem_Ioo {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) (k : Fin M) {x : ℝ}
    (hx : x ∈ Ioo 0 (1 / lam k)) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSk lam k)) x =
      ∑ i ∈ Finset.univ.erase k,
        lagrangeWeight lam i * ((lam i - lam k) * x) / (1 + (lam i - lam k) * x) := by
  rw [cdf_rvSk_of_mem_Ioo hlam_inj hlam k hx,
    unitStep_of_nonpos (sub_neg.mpr ((lt_div_iff₀' (hlam k)).mp hx.2)).le,
    mul_zero, zero_div, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≠ k := (Finset.mem_erase.mp hi).1
  have hM2 : 2 ≤ M :=
    Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, k, hik⟩)
  have hcard : ((Finset.univ.erase k).erase i).card = M - 2 := by
    rw [Finset.card_erase_of_mem hi, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    omega
  have hprod_x : (∏ j ∈ (Finset.univ.erase k).erase i, ((lam i - lam j) * x)) =
      x ^ (M - 2) * ∏ j ∈ (Finset.univ.erase k).erase i, (lam i - lam j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, mul_comm]
  have hprod_lam : (∏ j ∈ Finset.univ.erase i, (lam i - lam j)) =
      (lam i - lam k) * ∏ j ∈ (Finset.univ.erase k).erase i, (lam i - lam j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩),
      Finset.erase_right_comm]
  have hprod_ne : (∏ j ∈ (Finset.univ.erase k).erase i, (lam i - lam j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hlam_inj.ne (Finset.mem_erase.mp hj).1.symm)
  have hden : 1 + (lam i - lam k) * x ≠ 0 := by
    have := one_sub_eigDiff_mul_pos hlam k i hx.1.le hx.2.le; linarith
  rw [unitStep_of_pos (mul_pos (hlam i) hx.1), mul_one, hprod_x,
    show x ^ (M - 1) = x ^ (M - 2) * x by rw [← pow_succ, show M - 2 + 1 = M - 1 by omega],
    lagrangeWeight_def, hprod_lam, show 1 - (lam k - lam i) * x = 1 + (lam i - lam k) * x by ring]
  field_simp [pow_ne_zero (M - 2) hx.1.ne', hprod_ne, sub_ne_zero.mpr (hlam_inj.ne hik), hden]

private lemma one_sub_cdf_rvSk_of_mem_Ioo {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) (k : Fin M) {x : ℝ}
    (hx : x ∈ Ioo 0 (1 / lam k)) :
    1 - ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSk lam k)) x =
      lagrangeWeight lam k +
        ∑ i ∈ Finset.univ.erase k, lagrangeWeight lam i / (1 + (lam i - lam k) * x) := by
  rw [cdf_rvSk_eq_lagrange_of_mem_Ioo hlam_inj hlam k hx]
  have hsum1 : lagrangeWeight lam k + ∑ i ∈ Finset.univ.erase k, lagrangeWeight lam i = 1 :=
    (Finset.add_sum_erase Finset.univ (lagrangeWeight lam) (Finset.mem_univ k)).trans
      (sum_lagrangeWeight_eq_one (Fin.pos k) hlam_inj)
  have hterm : ∑ i ∈ Finset.univ.erase k,
        lagrangeWeight lam i * ((lam i - lam k) * x) / (1 + (lam i - lam k) * x) =
      ∑ i ∈ Finset.univ.erase k,
        (lagrangeWeight lam i - lagrangeWeight lam i / (1 + (lam i - lam k) * x)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hden : 1 + (lam i - lam k) * x ≠ 0 := by
      have := one_sub_eigDiff_mul_pos hlam k i hx.1.le hx.2.le; linarith
    field_simp [hden]; ring
  rw [hterm, Finset.sum_sub_distrib]; linarith

private lemma integral_inv_one_add_mul {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) {k i : Fin M} (hik : i ≠ k) :
    IntervalIntegrable (fun x ↦ 1 / (1 + (lam i - lam k) * x)) volume 0 (1 / lam k) ∧
      ∫ x in (0 : ℝ)..(1 / lam k), 1 / (1 + (lam i - lam k) * x) =
        Real.log (eigRatio lam i k) / (lam i - lam k) := by
  let a : ℝ := lam i - lam k; let B : ℝ := 1 / lam k
  have ha : a ≠ 0 := sub_ne_zero.mpr (hlam_inj.ne hik)
  have hpos : ∀ x ∈ uIcc 0 B, 0 < 1 + a * x := fun x hx ↦ by
    rw [uIcc_of_le (div_nonneg zero_le_one (hlam k).le)] at hx
    have := one_sub_eigDiff_mul_pos hlam k i hx.1 hx.2; dsimp only [a]; linarith
  have hint : IntervalIntegrable (fun x ↦ 1 / (1 + a * x)) volume 0 B :=
    (continuousOn_const.div (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun x hx ↦ (hpos x hx).ne').intervalIntegrable
  refine ⟨hint, ?_⟩
  have hderiv : ∀ x ∈ uIcc 0 B,
      HasDerivAt (fun t ↦ Real.log (1 + a * t) / a) (1 / (1 + a * x)) x := fun x hx ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).const_add 1
    convert (hd1.log (hpos x hx).ne').div_const a using 1; field_simp [ha]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show 1 + a * B = eigRatio lam i k by
      dsimp only [a, B]; rw [eigRatio_def]; field_simp [(hlam k).ne']; ring,
    mul_zero, add_zero, Real.log_one, zero_div, sub_zero]

/-- Simplified closed-form first moment $\mathbb{E}[s_k]$. -/
theorem expect_rvSk {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) (k : Fin M) :
    ∫ ubar, rvSk lam k ubar ∂stdComplexGaussian M =
      lagrangeWeight lam k / lam k +
        ∑ i ∈ Finset.univ.erase k,
          lagrangeWeight lam i * (Real.log (eigRatio lam i k) / (lam i - lam k)) := by
  rw [expect_rvSk_eq_intervalIntegral hlam k,
    intervalIntegral_congr_Ioo (div_nonneg zero_le_one (hlam k).le)
      fun _ hx ↦ one_sub_cdf_rvSk_of_mem_Ioo hlam_inj hlam k hx]
  have hint_s : ∀ i ∈ Finset.univ.erase k,
      IntervalIntegrable (fun x : ℝ ↦ lagrangeWeight lam i / (1 + (lam i - lam k) * x))
        volume 0 (1 / lam k) := fun i hi ↦ by
    simpa [div_eq_mul_inv] using
      (integral_inv_one_add_mul hlam_inj hlam (Finset.mem_erase.mp hi).1).1.const_mul
        (lagrangeWeight lam i)
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegrable_sum_apply (Finset.univ.erase k) hint_s),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, mul_one_div,
    intervalIntegral.integral_finsetSum hint_s]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul]
  simp_rw [← one_div]
  rw [one_mul, (integral_inv_one_add_mul hlam_inj hlam (Finset.mem_erase.mp hi).1).2, mul_one_div]

/-- Unsimplified closed-form first moment $\mathbb{E}[s_k]$. -/
theorem expect_rvSk_unsimplified {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) (k : Fin M) :
    ∫ ubar, rvSk lam k ubar ∂stdComplexGaussian M =
      1 / lam k -
        ∑ i ∈ Finset.univ.erase k,
          lagrangeWeight lam i * (1 / lam k - Real.log (eigRatio lam i k) / (lam i - lam k)) := by
  rw [expect_rvSk hlam_inj hlam k]
  have hsum1 : lagrangeWeight lam k = 1 - ∑ i ∈ Finset.univ.erase k, lagrangeWeight lam i := by
    have := (Finset.add_sum_erase Finset.univ (lagrangeWeight lam) (Finset.mem_univ k)).trans
      (sum_lagrangeWeight_eq_one (Fin.pos k) hlam_inj); linarith
  rw [hsum1, sub_div, Finset.sum_div]
  simp_rw [mul_sub, Finset.sum_sub_distrib, div_eq_mul_inv, one_mul]; ring

/-- Simplified closed-form second moment $\mathbb{E}[s_k^2]$. -/
theorem expect_rvSk_sq {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) (k : Fin M) :
    ∫ ubar, rvSk lam k ubar ^ 2 ∂stdComplexGaussian M =
      lagrangeWeight lam k / lam k ^ 2 +
        (∑ i ∈ Finset.univ.erase k, 2 * lagrangeWeight lam i / (lam k * (lam i - lam k))) -
        ∑ i ∈ Finset.univ.erase k,
          2 * lagrangeWeight lam i * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2 := by
  let B : ℝ := 1 / lam k
  have hB : 0 ≤ B := div_nonneg zero_le_one (hlam k).le
  let G : Fin M → ℝ → ℝ := fun i x ↦ 2 * lagrangeWeight lam i / (lam i - lam k) -
    (2 * lagrangeWeight lam i / (lam i - lam k)) * (1 / (1 + (lam i - lam k) * x))
  rw [expect_rvSk_sq_eq_intervalIntegral hlam k]
  have hcongr : ∀ x ∈ Ioo 0 B,
      2 * x * (1 - ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSk lam k)) x) =
        2 * lagrangeWeight lam k * x + ∑ i ∈ Finset.univ.erase k, G i x := by
    intro x hx
    rw [one_sub_cdf_rvSk_of_mem_Ioo hlam_inj hlam k hx, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have ha : lam i - lam k ≠ 0 := sub_ne_zero.mpr (hlam_inj.ne (Finset.mem_erase.mp hi).1)
    have hden : 1 + (lam i - lam k) * x ≠ 0 := by
      have := one_sub_eigDiff_mul_pos hlam k i hx.1.le hx.2.le; linarith
    dsimp only [G]
    rw [show 2 * lagrangeWeight lam i / (lam i - lam k) -
        2 * lagrangeWeight lam i / (lam i - lam k) * (1 / (1 + (lam i - lam k) * x)) =
      (2 * lagrangeWeight lam i / (lam i - lam k)) *
        (1 - 1 / (1 + (lam i - lam k) * x)) by ring, one_sub_div hden,
      show 1 + (lam i - lam k) * x - 1 = (lam i - lam k) * x by ring]
    field_simp [ha, hden]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ 2 * lagrangeWeight lam k * x) volume 0 B :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 B
  have hint_i : ∀ i ∈ Finset.univ.erase k, IntervalIntegrable (G i) volume 0 B := fun i hi ↦
    intervalIntegrable_const.sub
      ((integral_inv_one_add_mul hlam_inj hlam (Finset.mem_erase.mp hi).1).1.const_mul _)
  rw [intervalIntegral_congr_Ioo hB hcongr,
    intervalIntegral.integral_add hint1 (intervalIntegrable_sum_apply (Finset.univ.erase k) hint_i),
    intervalIntegral.integral_finsetSum hint_i]
  have hterm1 : ∫ x in (0 : ℝ)..B, 2 * lagrangeWeight lam k * x =
      lagrangeWeight lam k / lam k ^ 2 := by
    have hd : ∀ x ∈ uIcc 0 B,
        HasDerivAt (fun t : ℝ ↦ lagrangeWeight lam k * t ^ 2) (2 * lagrangeWeight lam k * x) x :=
      fun x _ ↦ by convert (hasDerivAt_pow 2 x).const_mul (lagrangeWeight lam k) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1]; dsimp only [B]; ring
  have hterm2 : ∑ i ∈ Finset.univ.erase k, ∫ x in (0 : ℝ)..B, G i x =
      (∑ i ∈ Finset.univ.erase k, 2 * lagrangeWeight lam i / (lam k * (lam i - lam k))) -
        ∑ i ∈ Finset.univ.erase k,
          2 * lagrangeWeight lam i * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have ha : lam i - lam k ≠ 0 := sub_ne_zero.mpr (hlam_inj.ne hik)
    have hinv := integral_inv_one_add_mul hlam_inj hlam hik
    dsimp only [G]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hinv.1.const_mul _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, hinv.2]
    field_simp [ha, (hlam k).ne']
  rw [hterm1, hterm2]; ring

/-- Unsimplified closed-form second moment $\mathbb{E}[s_k^2]$. -/
theorem expect_rvSk_sq_unsimplified {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) (k : Fin M) :
    ∫ ubar, rvSk lam k ubar ^ 2 ∂stdComplexGaussian M =
      1 / lam k ^ 2 -
        ∑ i ∈ Finset.univ.erase k,
          lagrangeWeight lam i *
            (1 / lam k ^ 2 - 2 / (lam k * (lam i - lam k)) +
              2 * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2) := by
  rw [expect_rvSk_sq hlam_inj hlam k]
  have hsum1 : lagrangeWeight lam k = 1 - ∑ i ∈ Finset.univ.erase k, lagrangeWeight lam i := by
    have := (Finset.add_sum_erase Finset.univ (lagrangeWeight lam) (Finset.mem_univ k)).trans
      (sum_lagrangeWeight_eq_one (Fin.pos k) hlam_inj); linarith
  rw [hsum1, sub_div, Finset.sum_div]
  rw [Finset.sum_congr rfl fun i _ ↦ show lagrangeWeight lam i *
      (1 / lam k ^ 2 - 2 / (lam k * (lam i - lam k)) +
        2 * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2) =
      lagrangeWeight lam i / lam k ^ 2 - 2 * lagrangeWeight lam i / (lam k * (lam i - lam k)) +
        2 * lagrangeWeight lam i * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2 by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

/-! ### 4. Section IV-C: Second Moment of `s_{k\bar{k}}` and Closed-Form Moment Matrices -/

/-- Layer-cake interval representation of $\mathbb{E}[s_{k\bar{k}}^2]$ on
$[0, (\sqrt{\lambda_k \lambda_{\bar{k}}})^{-1}]$. -/
theorem expect_rvSkkbar_sq_eq_intervalIntegral {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 < lam i)
    {k kbar : Fin M} (hne : k ≠ kbar) :
    ∫ ubar, rvSkkbar lam k kbar ubar ^ 2 ∂stdComplexGaussian M =
      ∫ x in (0 : ℝ)..(1 / Real.sqrt (lam k * lam kbar)),
        2 * x * (1 - ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSkkbar lam k kbar)) x) :=
  integral_comp_eq_intervalIntegral_one_sub_cdf (measurable_rvSkkbar lam k kbar)
    (rvSkkbar_nonneg (fun i ↦ (hlam i).le) k kbar) (div_nonneg zero_le_one (Real.sqrt_nonneg _))
    (rvSkkbar_le_inv_sqrt hlam hne) (fun x ↦ 2 * x) (fun x ↦ x ^ 2)
    (continuous_const.mul continuous_id) (by norm_num) fun x ↦ by simpa using hasDerivAt_pow 2 x

/-- Shifted pole parameter $\bar{\sigma}_{ji} = \sigma_j^{k\bar{k}} / (\lambda_i - \lambda_j)$. -/
def sigmaBarPair {M : ℕ} (lam : Fin M → ℝ) (k kbar j i : Fin M) : ℝ :=
  sigmaPair lam k kbar j / (lam i - lam j)

theorem sigmaBarPair_def {M : ℕ} (lam : Fin M → ℝ) (k kbar j i : Fin M) :
    sigmaBarPair lam k kbar j i = sigmaPair lam k kbar j / (lam i - lam j) := by rfl

/-- Repaired partial-fraction residue coefficient
$c_{ki} = (-\bar{\sigma}_{ki})^2 / (\bar{\sigma}_{\bar{k}i} - \bar{\sigma}_{ki})$. -/
def cCoeffSkkbar {M : ℕ} (lam : Fin M → ℝ) (k kbar i : Fin M) : ℝ :=
  (-sigmaBarPair lam k kbar k i) ^ 2 /
    (sigmaBarPair lam k kbar kbar i - sigmaBarPair lam k kbar k i)

theorem cCoeffSkkbar_def {M : ℕ} (lam : Fin M → ℝ) (k kbar i : Fin M) :
    cCoeffSkkbar lam k kbar i = (-sigmaBarPair lam k kbar k i) ^ 2 /
      (sigmaBarPair lam k kbar kbar i - sigmaBarPair lam k kbar k i) := by rfl

private lemma sigmaPair_symm {M : ℕ} (lam : Fin M → ℝ) (k kbar j : Fin M) :
    sigmaPair lam k kbar j = sigmaPair lam kbar k j := by
  simp only [sigmaPair_def]
  by_cases hjk : j = k
  · subst j; by_cases hkk : k = kbar <;> simp [hkk]
  · by_cases hjkbar : j = kbar
    · subst j; simp [hjk]
    · simp [hjk, hjkbar]

private lemma sigmaBarPair_symm {M : ℕ} (lam : Fin M → ℝ) (k kbar j i : Fin M) :
    sigmaBarPair lam k kbar j i = sigmaBarPair lam kbar k j i := by
  rw [sigmaBarPair_def, sigmaBarPair_def, sigmaPair_symm]

private lemma sigmaBarPair_ne_zero {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) {k kbar i : Fin M}
    (hik : i ≠ k) : sigmaBarPair lam k kbar k i ≠ 0 := by
  rw [sigmaBarPair_def, sigmaPair_apply_left]
  exact div_ne_zero (Real.sqrt_pos.mpr (div_pos (hlam k) (hlam kbar))).ne'
    (sub_ne_zero.mpr (hlam_inj.ne hik))

private lemma sqrt_div_eq_div_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) = a / Real.sqrt (a * b) := by
  rw [eq_div_iff (Real.sqrt_pos.mpr (mul_pos ha hb)).ne', ← Real.sqrt_mul (div_pos ha hb).le,
    show (a / b) * (a * b) = a ^ 2 by field_simp [hb.ne'], Real.sqrt_sq ha.le]

private lemma sigmaBarPair_diff_ne_zero {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) {k kbar i : Fin M}
    (hne : k ≠ kbar) (hik : i ≠ k) (hikbar : i ≠ kbar) :
    sigmaBarPair lam k kbar kbar i - sigmaBarPair lam k kbar k i ≠ 0 := by
  rw [sigmaBarPair_def, sigmaBarPair_def, sigmaPair_apply_left,
    sigmaPair_apply_right_of_ne lam hne, sqrt_div_eq_div_sqrt (hlam k) (hlam kbar),
    sqrt_div_eq_div_sqrt (hlam kbar) (hlam k), mul_comm (lam kbar) (lam k)]
  have hsk : Real.sqrt (lam k * lam kbar) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (hlam k) (hlam kbar))).ne'
  have h1 : lam i - lam k ≠ 0 := sub_ne_zero.mpr (hlam_inj.ne hik)
  have h2 : lam i - lam kbar ≠ 0 := sub_ne_zero.mpr (hlam_inj.ne hikbar)
  rw [show (lam kbar / Real.sqrt (lam k * lam kbar)) / (lam i - lam kbar) -
      (lam k / Real.sqrt (lam k * lam kbar)) / (lam i - lam k) =
    ((lam kbar - lam k) * lam i) /
      (Real.sqrt (lam k * lam kbar) * (lam i - lam k) * (lam i - lam kbar)) by
    field_simp [hsk, h1, h2]; ring]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hlam_inj.ne hne.symm)) (hlam i).ne')
    (mul_ne_zero (mul_ne_zero hsk h1) h2)

private lemma one_div_sqrt_div_sigmaBarPair {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) {k kbar i : Fin M}
    (hik : i ≠ k) :
    (1 / Real.sqrt (lam k * lam kbar) + sigmaBarPair lam k kbar k i) /
        sigmaBarPair lam k kbar k i = eigRatio lam i k := by
  have hk := hlam k; have hkbar := hlam kbar
  have hsk : Real.sqrt (lam k * lam kbar) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hk hkbar)).ne'
  have h1 : lam i - lam k ≠ 0 := sub_ne_zero.mpr (hlam_inj.ne hik)
  rw [sigmaBarPair_def, sigmaPair_apply_left, eigRatio_def, sqrt_div_eq_div_sqrt hk hkbar]
  field_simp [hsk, h1, hk.ne']; ring

private lemma add_sigmaBarPair_ne_zero_on_Icc {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) {k kbar i : Fin M}
    (hik : i ≠ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / Real.sqrt (lam k * lam kbar)) :
    0 < (x + sigmaBarPair lam k kbar k i) / sigmaBarPair lam k kbar k i ∧
      x + sigmaBarPair lam k kbar k i ≠ 0 := by
  let B : ℝ := 1 / Real.sqrt (lam k * lam kbar)
  let a : ℝ := sigmaBarPair lam k kbar k i
  have hB_pos : 0 < B := div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos (hlam k) (hlam kbar)))
  have ha_ne : a ≠ 0 := sigmaBarPair_ne_zero hlam_inj hlam hik
  have hconv : (x + a) / a = (1 - x / B) * 1 + (x / B) * eigRatio lam i k := by
    rw [← one_div_sqrt_div_sigmaBarPair hlam_inj hlam (kbar := kbar) hik]
    have ha_ne' : sigmaBarPair lam k kbar k i ≠ 0 := ha_ne
    dsimp only [B, a]
    field_simp [(Real.sqrt_pos.mpr (mul_pos (hlam k) (hlam kbar))).ne', ha_ne']; ring
  have hpos : 0 < (x + a) / a := by
    rw [hconv]
    rcases eq_or_lt_of_le (div_nonneg hx0 hB_pos.le) with h0 | hgt
    · rw [← h0]; norm_num
    · rw [eigRatio_def]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ((div_le_one hB_pos).mpr hx1)) zero_le_one)
        (mul_pos hgt (div_pos (hlam i) (hlam k)))
  refine ⟨hpos, fun h0 ↦ ?_⟩
  rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos

/-- Simplified Lagrange partial-fraction form of the CDF of $s_{k\bar{k}}$ on
$(0, (\sqrt{\lambda_k \lambda_{\bar{k}}})^{-1})$. -/
theorem cdf_rvSkkbar_eq_lagrange_of_mem_Ioo {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) {k kbar : Fin M}
    (hne : k ≠ kbar) {x : ℝ} (hx : x ∈ Ioo 0 (1 / Real.sqrt (lam k * lam kbar))) :
    ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSkkbar lam k kbar)) x =
      ∑ i ∈ (Finset.univ.erase k).erase kbar,
        lagrangeWeight lam i *
          (x ^ 2 / ((x + sigmaBarPair lam k kbar k i) * (x + sigmaBarPair lam k kbar kbar i))) := by
  rw [cdf_rvSkkbar_of_mem_Ioo hlam_inj hlam hne hx]
  have hx' : x ≤ 1 / Real.sqrt (lam kbar * lam k) := by rw [mul_comm]; exact hx.2.le
  have hk_le : lam k * x - sigmaPair lam k kbar k ≤ 0 := by
    rw [sigmaPair_apply_left, sub_nonpos]
    exact (mul_inv_sqrt_lt_sqrt_div (hlam k) (hlam kbar) hx.2).le
  have hkbar_le : lam kbar * x - sigmaPair lam k kbar kbar ≤ 0 := by
    rw [sigmaPair_apply_right_of_ne lam hne, sub_nonpos]
    exact (mul_inv_sqrt_lt_sqrt_div (hlam kbar) (hlam k) (by rw [mul_comm]; exact hx.2)).le
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ kbar⟩),
    unitStep_of_nonpos hk_le, unitStep_of_nonpos hkbar_le, mul_zero, zero_div, mul_zero, zero_div,
    zero_add, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hikbar : i ≠ kbar := (Finset.mem_erase.mp hi).1
  have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  have hM3 : 3 ≤ M := by
    have hle := Finset.card_le_univ ({i, k, kbar} : Finset (Fin M))
    rw [Finset.card_insert_of_notMem (by simp [hik, hikbar]),
      Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton,
      Fintype.card_fin] at hle
    exact hle
  have hk_in : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
  have hkbar_in : kbar ∈ (Finset.univ.erase i).erase k :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr ⟨hikbar.symm, Finset.mem_univ kbar⟩⟩
  have hcard_rest : (((Finset.univ.erase i).erase k).erase kbar).card = M - 3 := by
    rw [Finset.card_erase_of_mem hkbar_in, Finset.card_erase_of_mem hk_in,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
  have hden_split :
      (∏ j ∈ Finset.univ.erase i,
          ((sigmaPair lam k kbar j - sigmaPair lam k kbar i) - (lam j - lam i) * x)) =
        (sigmaPair lam k kbar k - (lam k - lam i) * x) *
          (sigmaPair lam k kbar kbar - (lam kbar - lam i) * x) *
          (x ^ (M - 3) * ∏ j ∈ ((Finset.univ.erase i).erase k).erase kbar, (lam i - lam j)) := by
    rw [← Finset.mul_prod_erase _ _ hk_in, ← Finset.mul_prod_erase _ _ hkbar_in,
      sigmaPair_apply_of_ne lam hik hikbar, sub_zero, sub_zero, mul_assoc]
    congr 2
    have hcongr : (∏ j ∈ ((Finset.univ.erase i).erase k).erase kbar,
          (sigmaPair lam k kbar j - 0 - (lam j - lam i) * x)) =
        ∏ j ∈ ((Finset.univ.erase i).erase k).erase kbar, ((lam i - lam j) * x) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [sigmaPair_apply_of_ne lam (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          (Finset.mem_erase.mp hj).1]; ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, hcard_rest, mul_comm]
  have hlam_prod : (∏ j ∈ Finset.univ.erase i, (lam i - lam j)) =
      (lam i - lam k) * (lam i - lam kbar) *
        ∏ j ∈ ((Finset.univ.erase i).erase k).erase kbar, (lam i - lam j) := by
    rw [← Finset.mul_prod_erase _ _ hk_in, ← Finset.mul_prod_erase _ _ hkbar_in, mul_assoc]
  have hprod_ne : (∏ j ∈ ((Finset.univ.erase i).erase k).erase kbar, (lam i - lam j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hlam_inj.ne
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1.symm)
  have h1_ne : lam i - lam k ≠ 0 := sub_ne_zero.mpr (hlam_inj.ne hik)
  have h2_ne : lam i - lam kbar ≠ 0 := sub_ne_zero.mpr (hlam_inj.ne hikbar)
  have hx1_ne : x + sigmaBarPair lam k kbar k i ≠ 0 :=
    (add_sigmaBarPair_ne_zero_on_Icc hlam_inj hlam hik hx.1.le hx.2.le).2
  have hx2_ne : x + sigmaBarPair lam k kbar kbar i ≠ 0 := by
    rw [sigmaBarPair_symm lam k kbar kbar i]
    exact (add_sigmaBarPair_ne_zero_on_Icc hlam_inj hlam hikbar hx.1.le hx').2
  have hf1 : sigmaPair lam k kbar k - (lam k - lam i) * x =
      (lam i - lam k) * (x + sigmaBarPair lam k kbar k i) := by
    rw [sigmaBarPair_def]; field_simp [h1_ne]; ring
  have hf2 : sigmaPair lam k kbar kbar - (lam kbar - lam i) * x =
      (lam i - lam kbar) * (x + sigmaBarPair lam k kbar kbar i) := by
    rw [sigmaBarPair_def]; field_simp [h2_ne]; ring
  rw [hden_split, hf1, hf2, lagrangeWeight_def, hlam_prod, sigmaPair_apply_of_ne lam hik hikbar,
    sub_zero, unitStep_of_pos (mul_pos (hlam i) hx.1), mul_one, mul_pow,
    show x ^ (M - 1) = x ^ (M - 3) * x ^ 2 by rw [← pow_add, show M - 3 + 2 = M - 1 by omega] ]
  field_simp [pow_ne_zero (M - 3) hx.1.ne', hprod_ne, h1_ne, h2_ne, hx1_ne, hx2_ne]

private lemma one_sub_cdf_rvSkkbar_of_mem_Ioo {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) {k kbar : Fin M}
    (hne : k ≠ kbar) {x : ℝ} (hx : x ∈ Ioo 0 (1 / Real.sqrt (lam k * lam kbar))) :
    1 - ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSkkbar lam k kbar)) x =
      (lagrangeWeight lam k + lagrangeWeight lam kbar) +
        ∑ i ∈ (Finset.univ.erase k).erase kbar,
          lagrangeWeight lam i * (1 - x ^ 2 /
            ((x + sigmaBarPair lam k kbar k i) * (x + sigmaBarPair lam k kbar kbar i))) := by
  rw [cdf_rvSkkbar_eq_lagrange_of_mem_Ioo hlam_inj hlam hne hx]
  have hsum1 : lagrangeWeight lam k + lagrangeWeight lam kbar +
      ∑ i ∈ (Finset.univ.erase k).erase kbar, lagrangeWeight lam i = 1 := by
    have h := sum_lagrangeWeight_eq_one (Fin.pos k) hlam_inj
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ kbar⟩)] at h
    linarith
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; linarith

private lemma integral_inv_add_sigmaBarPair {M : ℕ} {lam : Fin M → ℝ}
    (hlam_inj : Function.Injective lam) (hlam : ∀ i, 0 < lam i) {k kbar i : Fin M}
    (hik : i ≠ k) :
    IntervalIntegrable (fun x : ℝ ↦ 1 / (x + sigmaBarPair lam k kbar k i))
        volume 0 (1 / Real.sqrt (lam k * lam kbar)) ∧
      ∫ x in (0 : ℝ)..(1 / Real.sqrt (lam k * lam kbar)),
          1 / (x + sigmaBarPair lam k kbar k i) =
        -Real.log (eigRatio lam k i) := by
  let B : ℝ := 1 / Real.sqrt (lam k * lam kbar)
  let a : ℝ := sigmaBarPair lam k kbar k i
  have hB : 0 ≤ B := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have ha_ne : a ≠ 0 := sigmaBarPair_ne_zero hlam_inj hlam hik
  have hpos : ∀ x ∈ uIcc 0 B, 0 < (x + a) / a ∧ x + a ≠ 0 := fun x hx ↦ by
    rw [uIcc_of_le hB] at hx; exact add_sigmaBarPair_ne_zero_on_Icc hlam_inj hlam hik hx.1 hx.2
  have hint : IntervalIntegrable (fun x ↦ 1 / (x + a)) volume 0 B :=
    (continuousOn_const.div (continuous_id.add continuous_const).continuousOn
      fun x hx ↦ (hpos x hx).2).intervalIntegrable
  refine ⟨hint, ?_⟩
  have hderiv : ∀ x ∈ uIcc 0 B,
      HasDerivAt (fun t ↦ Real.log ((t + a) / a)) (1 / (x + a)) x := fun x hx ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t + a) / a) (1 / a) x := by
      simpa using ((hasDerivAt_id x).add_const a).div_const a
    convert hd1.log (hpos x hx).1.ne' using 1; field_simp [ha_ne, (hpos x hx).2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    one_div_sqrt_div_sigmaBarPair hlam_inj hlam hik, zero_add, div_self ha_ne, Real.log_one,
    sub_zero, show eigRatio lam i k = (eigRatio lam k i)⁻¹ by simp [eigRatio_def, inv_div],
    Real.log_inv]

/-- Repaired closed-form second moment $\mathbb{E}[s_{k\bar{k}}^2]$. -/
theorem expect_rvSkkbar_sq {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) {k kbar : Fin M} (hne : k ≠ kbar) :
    ∫ ubar, rvSkkbar lam k kbar ubar ^ 2 ∂stdComplexGaussian M =
      (lagrangeWeight lam k + lagrangeWeight lam kbar) / (lam k * lam kbar) -
        ∑ i ∈ (Finset.univ.erase k).erase kbar,
          lagrangeWeight lam i *
            ((2 * cCoeffSkkbar lam k kbar i + 2 * cCoeffSkkbar lam kbar k i) /
                Real.sqrt (lam k * lam kbar) +
              2 * cCoeffSkkbar lam k kbar i * sigmaBarPair lam k kbar k i *
                Real.log (eigRatio lam k i) +
              2 * cCoeffSkkbar lam kbar k i * sigmaBarPair lam k kbar kbar i *
                Real.log (eigRatio lam kbar i)) := by
  let B : ℝ := 1 / Real.sqrt (lam k * lam kbar)
  have hB : 0 ≤ B := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hk_comm : Real.sqrt (lam kbar * lam k) = Real.sqrt (lam k * lam kbar) := by rw [mul_comm]
  let G : Fin M → ℝ → ℝ := fun i x ↦ lagrangeWeight lam i *
    (-(2 * cCoeffSkkbar lam k kbar i + 2 * cCoeffSkkbar lam kbar k i) +
      (2 * cCoeffSkkbar lam k kbar i * sigmaBarPair lam k kbar k i) *
        (1 / (x + sigmaBarPair lam k kbar k i)) +
      (2 * cCoeffSkkbar lam kbar k i * sigmaBarPair lam k kbar kbar i) *
        (1 / (x + sigmaBarPair lam k kbar kbar i)))
  rw [expect_rvSkkbar_sq_eq_intervalIntegral hlam hne]
  have hcongr : ∀ x ∈ Ioo 0 B,
      2 * x * (1 - ProbabilityTheory.cdf ((stdComplexGaussian M).map (rvSkkbar lam k kbar)) x) =
        2 * (lagrangeWeight lam k + lagrangeWeight lam kbar) * x +
          ∑ i ∈ (Finset.univ.erase k).erase kbar, G i x := by
    intro x hx
    rw [one_sub_cdf_rvSkkbar_of_mem_Ioo hlam_inj hlam hne hx, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hikbar : i ≠ kbar := (Finset.mem_erase.mp hi).1
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have ha_ne : x + sigmaBarPair lam k kbar k i ≠ 0 :=
      (add_sigmaBarPair_ne_zero_on_Icc hlam_inj hlam hik hx.1.le hx.2.le).2
    have hb_ne : x + sigmaBarPair lam k kbar kbar i ≠ 0 := by
      rw [sigmaBarPair_symm lam k kbar kbar i]
      exact (add_sigmaBarPair_ne_zero_on_Icc hlam_inj hlam hikbar
        hx.1.le (by rw [hk_comm]; exact hx.2.le)).2
    have hba_ne : sigmaBarPair lam k kbar kbar i - sigmaBarPair lam k kbar k i ≠ 0 :=
      sigmaBarPair_diff_ne_zero hlam_inj hlam hne hik hikbar
    have hab_ne : sigmaBarPair lam k kbar k i - sigmaBarPair lam k kbar kbar i ≠ 0 :=
      sub_ne_zero.mpr (sub_ne_zero.mp hba_ne).symm
    dsimp only [G]
    rw [cCoeffSkkbar_def, cCoeffSkkbar_def, sigmaBarPair_symm lam kbar k kbar i,
      sigmaBarPair_symm lam kbar k k i]
    field_simp [ha_ne, hb_ne, hba_ne, hab_ne]; ring
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ 2 * (lagrangeWeight lam k + lagrangeWeight lam kbar) * x) volume 0 B :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 B
  have hint_i : ∀ i ∈ (Finset.univ.erase k).erase kbar, IntervalIntegrable (G i) volume 0 B := by
    intro i hi
    have hikbar : i ≠ kbar := (Finset.mem_erase.mp hi).1
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have ha_int := (integral_inv_add_sigmaBarPair hlam_inj hlam (kbar := kbar) hik).1
    have hb_int : IntervalIntegrable
        (fun x ↦ 1 / (x + sigmaBarPair lam k kbar kbar i)) volume 0 B := by
      simpa [B, hk_comm, sigmaBarPair_symm] using
        (integral_inv_add_sigmaBarPair hlam_inj hlam (kbar := k) hikbar).1
    exact ((intervalIntegrable_const.add (ha_int.const_mul _)).add (hb_int.const_mul _)).const_mul _
  rw [intervalIntegral_congr_Ioo hB hcongr,
    intervalIntegral.integral_add hint1 (intervalIntegrable_sum_apply _ hint_i),
    intervalIntegral.integral_finsetSum hint_i]
  have hterm1 : ∫ x in (0 : ℝ)..B, 2 * (lagrangeWeight lam k + lagrangeWeight lam kbar) * x =
      (lagrangeWeight lam k + lagrangeWeight lam kbar) / (lam k * lam kbar) := by
    have hd : ∀ x ∈ uIcc 0 B,
        HasDerivAt (fun t : ℝ ↦ (lagrangeWeight lam k + lagrangeWeight lam kbar) * t ^ 2)
          (2 * (lagrangeWeight lam k + lagrangeWeight lam kbar) * x) x := fun x _ ↦ by
      convert (hasDerivAt_pow 2 x).const_mul (lagrangeWeight lam k + lagrangeWeight lam kbar)
        using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1]
    dsimp only [B]; rw [one_div_pow, Real.sq_sqrt (mul_pos (hlam k) (hlam kbar)).le]; ring
  have hterm2 : ∑ i ∈ (Finset.univ.erase k).erase kbar, ∫ x in (0 : ℝ)..B, G i x =
      - ∑ i ∈ (Finset.univ.erase k).erase kbar, lagrangeWeight lam i *
          ((2 * cCoeffSkkbar lam k kbar i + 2 * cCoeffSkkbar lam kbar k i) /
              Real.sqrt (lam k * lam kbar) +
            2 * cCoeffSkkbar lam k kbar i * sigmaBarPair lam k kbar k i *
              Real.log (eigRatio lam k i) +
            2 * cCoeffSkkbar lam kbar k i * sigmaBarPair lam k kbar kbar i *
              Real.log (eigRatio lam kbar i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hikbar : i ≠ kbar := (Finset.mem_erase.mp hi).1
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have ha_int := integral_inv_add_sigmaBarPair hlam_inj hlam (kbar := kbar) hik
    have hb_int : IntervalIntegrable (fun x : ℝ ↦ 1 / (x + sigmaBarPair lam k kbar kbar i))
        volume 0 B ∧ ∫ x in (0 : ℝ)..B, 1 / (x + sigmaBarPair lam k kbar kbar i) =
          -Real.log (eigRatio lam kbar i) := by
      simpa [B, hk_comm, sigmaBarPair_symm] using
        integral_inv_add_sigmaBarPair hlam_inj hlam (kbar := k) hikbar
    dsimp only [G]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_const.add (ha_int.1.const_mul _))
        (hb_int.1.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (ha_int.1.const_mul _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ha_int.2, hb_int.2]
    ring
  rw [hterm1, hterm2, sub_eq_add_neg]

/-- Closed-form diagonal entry $\bar{A}(k, k)$ of the whitened first-order moment matrix. -/
theorem whitenedA_diag_closed {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) (k : Fin M) :
    whitenedA lam k k =
      2 * (lagrangeWeight lam k / lam k +
        ∑ i ∈ Finset.univ.erase k,
          lagrangeWeight lam i * (Real.log (eigRatio lam i k) / (lam i - lam k))) := by
  rw [whitenedA_diag_eq, expect_rvSk hlam_inj hlam k]

/-- Closed-form diagonal entry $A(k, k)$ of the input first-order moment matrix. -/
theorem momentA_diag_closed {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) (k : Fin M) :
    momentA lam k k =
      2 * lagrangeWeight lam k +
        2 * lam k * ∑ i ∈ Finset.univ.erase k,
          lagrangeWeight lam i * (Real.log (eigRatio lam i k) / (lam i - lam k)) := by
  rw [momentA_eq_diagonal_mul_whitenedA (fun i ↦ (hlam i).le), Matrix.diagonal_mul,
    whitenedA_diag_closed hlam_inj hlam k]
  field_simp [(hlam k).ne']

/-- Closed-form diagonal entry $\bar{B}(k, k)$ of the whitened fourth-order moment matrix. -/
theorem whitenedB_diag_closed {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) (k : Fin M) :
    whitenedB lam k k =
      lagrangeWeight lam k / lam k ^ 2 +
        (∑ i ∈ Finset.univ.erase k, 2 * lagrangeWeight lam i / (lam k * (lam i - lam k))) -
        ∑ i ∈ Finset.univ.erase k,
          2 * lagrangeWeight lam i * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2 := by
  rw [whitenedB_diag_eq, expect_rvSk_sq hlam_inj hlam k]

/-- Closed-form diagonal entry $B(k, k)$ of the input fourth-order moment matrix. -/
theorem momentB_diag_closed {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) (k : Fin M) :
    momentB lam k k =
      lagrangeWeight lam k +
        (∑ i ∈ Finset.univ.erase k, 2 * lam k * lagrangeWeight lam i / (lam i - lam k)) -
        ∑ i ∈ Finset.univ.erase k,
          2 * lam k ^ 2 * lagrangeWeight lam i * Real.log (eigRatio lam i k) /
            (lam i - lam k) ^ 2 := by
  rw [momentB_eq_diagonal_mul_whitenedB_mul_diagonal (fun i ↦ (hlam i).le), Matrix.mul_diagonal,
    Matrix.diagonal_mul, whitenedB_diag_closed hlam_inj hlam k, mul_sub, mul_add, sub_mul, add_mul,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  have hk_ne : lam k ≠ 0 := (hlam k).ne'
  rw [show lam k * (lagrangeWeight lam k / lam k ^ 2) * lam k = lagrangeWeight lam k by
      field_simp [hk_ne],
    Finset.sum_congr rfl fun i _ ↦ show lam k *
      (2 * lagrangeWeight lam i / (lam k * (lam i - lam k))) * lam k =
      2 * lam k * lagrangeWeight lam i / (lam i - lam k) by field_simp [hk_ne],
    Finset.sum_congr rfl fun i _ ↦ show lam k *
      (2 * lagrangeWeight lam i * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2) * lam k =
      2 * lam k ^ 2 * lagrangeWeight lam i * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2 by
      ring]

private lemma half_cancel_sum_two {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := by rw [Finset.mul_sum]

private lemma half_ratio_cancel_sum {M : ℕ} (lam : Fin M → ℝ) (k₀ : Fin M) (a b : ℝ)
    (s : Finset (Fin M)) :
    (1 / 2) * a * ((∑ i ∈ s, 2 * lagrangeWeight lam i / (b * (lam i - lam k₀))) -
        ∑ i ∈ s, 2 * lagrangeWeight lam i * Real.log (eigRatio lam i k₀) / (lam i - lam k₀) ^ 2) =
      a * ((∑ i ∈ s, lagrangeWeight lam i / (b * (lam i - lam k₀))) -
        ∑ i ∈ s, lagrangeWeight lam i * Real.log (eigRatio lam i k₀) / (lam i - lam k₀) ^ 2) := by
  simp_rw [mul_assoc (2 : ℝ), mul_div_assoc, half_cancel_sum_two]; ring

/-- Closed-form off-diagonal entry $\bar{B}(k, \bar{k})$ ($k \neq \bar{k}$) of the whitened
fourth-order moment matrix. -/
theorem whitenedB_offDiag_closed {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) {k kbar : Fin M} (hne : k ≠ kbar) :
    whitenedB lam k kbar =
      -(1 / 2) * ∑ i ∈ (Finset.univ.erase k).erase kbar, lagrangeWeight lam i *
          ((2 * cCoeffSkkbar lam k kbar i + 2 * cCoeffSkkbar lam kbar k i) /
              Real.sqrt (lam k * lam kbar) +
            2 * cCoeffSkkbar lam k kbar i * sigmaBarPair lam k kbar k i *
              Real.log (eigRatio lam k i) +
            2 * cCoeffSkkbar lam kbar k i * sigmaBarPair lam k kbar kbar i *
              Real.log (eigRatio lam kbar i)) -
        (lam k / lam kbar) *
          ((∑ i ∈ Finset.univ.erase k, lagrangeWeight lam i / (lam k * (lam i - lam k))) -
            ∑ i ∈ Finset.univ.erase k,
              lagrangeWeight lam i * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2) -
        (lam kbar / lam k) *
          ((∑ i ∈ Finset.univ.erase kbar, lagrangeWeight lam i / (lam kbar * (lam i - lam kbar))) -
            ∑ i ∈ Finset.univ.erase kbar,
              lagrangeWeight lam i * Real.log (eigRatio lam i kbar) / (lam i - lam kbar) ^ 2) := by
  rw [whitenedB_offDiag_eq hlam k kbar, expect_rvSkkbar_sq hlam_inj hlam hne,
    expect_rvSk_sq hlam_inj hlam k, expect_rvSk_sq hlam_inj hlam kbar]
  have hcancel : (1 / 2) * ((lagrangeWeight lam k + lagrangeWeight lam kbar) / (lam k * lam kbar)) -
      (1 / 2) * (lam k / lam kbar) * (lagrangeWeight lam k / lam k ^ 2) -
      (1 / 2) * (lam kbar / lam k) * (lagrangeWeight lam kbar / lam kbar ^ 2) = 0 := by
    field_simp [(hlam k).ne', (hlam kbar).ne']; ring
  linarith [hcancel, half_ratio_cancel_sum lam k (lam k / lam kbar) (lam k) (Finset.univ.erase k),
    half_ratio_cancel_sum lam kbar (lam kbar / lam k) (lam kbar) (Finset.univ.erase kbar)]

/-- Closed-form off-diagonal entry $B(k, \bar{k})$ ($k \neq \bar{k}$) of the input fourth-order
moment matrix. -/
theorem momentB_offDiag_closed {M : ℕ} {lam : Fin M → ℝ} (hlam_inj : Function.Injective lam)
    (hlam : ∀ i, 0 < lam i) {k kbar : Fin M} (hne : k ≠ kbar) :
    momentB lam k kbar =
      -((1 / 2) * (lam k * lam kbar) *
          ∑ i ∈ (Finset.univ.erase k).erase kbar, lagrangeWeight lam i *
            ((2 * cCoeffSkkbar lam k kbar i + 2 * cCoeffSkkbar lam kbar k i) /
                Real.sqrt (lam k * lam kbar) +
              2 * cCoeffSkkbar lam k kbar i * sigmaBarPair lam k kbar k i *
                Real.log (eigRatio lam k i) +
              2 * cCoeffSkkbar lam kbar k i * sigmaBarPair lam k kbar kbar i *
                Real.log (eigRatio lam kbar i))) -
        lam k ^ 2 *
          ((∑ i ∈ Finset.univ.erase k, lagrangeWeight lam i / (lam k * (lam i - lam k))) -
            ∑ i ∈ Finset.univ.erase k,
              lagrangeWeight lam i * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2) -
        lam kbar ^ 2 *
          ((∑ i ∈ Finset.univ.erase kbar, lagrangeWeight lam i / (lam kbar * (lam i - lam kbar))) -
            ∑ i ∈ Finset.univ.erase kbar,
              lagrangeWeight lam i * Real.log (eigRatio lam i kbar) / (lam i - lam kbar) ^ 2) := by
  rw [momentB_eq_diagonal_mul_whitenedB_mul_diagonal (fun i ↦ (hlam i).le), Matrix.mul_diagonal,
    Matrix.diagonal_mul, whitenedB_offDiag_closed hlam_inj hlam hne]
  field_simp [(hlam k).ne', (hlam kbar).ne']

/-! ### 5. Erratum #1: Literal Source Formulas and $M = 4$ Counterexamples -/

/-- Literal partial-fraction residue coefficient $c_{ki}$ as written in the source paper with
exponent $M - 1$. -/
def paperCkiRaw {M : ℕ} (lam : Fin M → ℝ) (k kbar i : Fin M) : ℝ :=
  (-sigmaBarPair lam k kbar k i) ^ (M - 1) /
    (sigmaBarPair lam k kbar kbar i - sigmaBarPair lam k kbar k i)

theorem paperCkiRaw_def {M : ℕ} (lam : Fin M → ℝ) (k kbar i : Fin M) :
    paperCkiRaw lam k kbar i =
      (-sigmaBarPair lam k kbar k i) ^ (M - 1) /
        (sigmaBarPair lam k kbar kbar i - sigmaBarPair lam k kbar k i) := by rfl

/-- Literal unexpanded source formula for $\mathbb{E}[s_{k\bar{k}}^2]$. -/
def paperSkkbarMom2Raw {M : ℕ} (lam : Fin M → ℝ) (k kbar : Fin M) : ℝ :=
  lagrangeWeight lam k / (lam k * lam kbar) -
    ∑ i ∈ (Finset.univ.erase k).erase kbar,
      lagrangeWeight lam i *
        ((2 * paperCkiRaw lam k kbar i + 2 * paperCkiRaw lam kbar k i) /
            Real.sqrt (lam k * lam kbar) +
          Real.log (eigRatio lam k i) ^
            (2 * paperCkiRaw lam k kbar i * sigmaBarPair lam k kbar k i) +
          Real.log (eigRatio lam kbar i) ^
            (2 * paperCkiRaw lam kbar k i * sigmaBarPair lam k kbar kbar i))

theorem paperSkkbarMom2Raw_def {M : ℕ} (lam : Fin M → ℝ) (k kbar : Fin M) :
    paperSkkbarMom2Raw lam k kbar = lagrangeWeight lam k / (lam k * lam kbar) -
      ∑ i ∈ (Finset.univ.erase k).erase kbar, lagrangeWeight lam i *
        ((2 * paperCkiRaw lam k kbar i + 2 * paperCkiRaw lam kbar k i) /
            Real.sqrt (lam k * lam kbar) +
          Real.log (eigRatio lam k i) ^
            (2 * paperCkiRaw lam k kbar i * sigmaBarPair lam k kbar k i) +
          Real.log (eigRatio lam kbar i) ^
            (2 * paperCkiRaw lam kbar k i * sigmaBarPair lam k kbar kbar i)) := by rfl

/-- Literal expanded source formula for $\mathbb{E}[s_{k\bar{k}}^2]$. -/
def paperSkkbarMom2Expanded {M : ℕ} (lam : Fin M → ℝ) (k kbar : Fin M) : ℝ :=
  lagrangeWeight lam k / (lam k * lam kbar) -
    (2 * (-1 : ℝ) ^ (M - 1) * (eigRatio lam k kbar) ^ (((M : ℝ) - 2) / 2) /
        Real.sqrt (lam k * lam kbar)) *
      ((∑ i ∈ (Finset.univ.erase k).erase kbar, lagrangeWeight lam i *
          (1 + Real.log (eigRatio lam k i)) / ((lam i - lam k) ^ (M - 2) *
            (1 - eigRatio lam kbar k ^ 2 * (lam i - lam k) / (lam i - lam kbar)))) +
        (∑ i ∈ (Finset.univ.erase k).erase kbar, lagrangeWeight lam i *
          (1 + Real.log (eigRatio lam kbar i)) / ((lam i - lam kbar) ^ (M - 2) *
            (1 - eigRatio lam k kbar ^ 2 * (lam i - lam kbar) / (lam i - lam k)))))

theorem paperSkkbarMom2Expanded_def {M : ℕ} (lam : Fin M → ℝ) (k kbar : Fin M) :
    paperSkkbarMom2Expanded lam k kbar = lagrangeWeight lam k / (lam k * lam kbar) -
      (2 * (-1 : ℝ) ^ (M - 1) * (eigRatio lam k kbar) ^ (((M : ℝ) - 2) / 2) /
          Real.sqrt (lam k * lam kbar)) *
        ((∑ i ∈ (Finset.univ.erase k).erase kbar, lagrangeWeight lam i *
            (1 + Real.log (eigRatio lam k i)) / ((lam i - lam k) ^ (M - 2) *
              (1 - eigRatio lam kbar k ^ 2 * (lam i - lam k) / (lam i - lam kbar)))) +
          (∑ i ∈ (Finset.univ.erase k).erase kbar, lagrangeWeight lam i *
            (1 + Real.log (eigRatio lam kbar i)) / ((lam i - lam kbar) ^ (M - 2) *
              (1 - eigRatio lam k kbar ^ 2 * (lam i - lam kbar) / (lam i - lam k))))) := by rfl

private lemma counterexampleLam_injective : Function.Injective (![1, 2, 3, 4] : Fin 4 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma counterexampleLam_pos : ∀ i : Fin 4, 0 < (![1, 2, 3, 4] : Fin 4 → ℝ) i := by
  intro i; fin_cases i <;> norm_num

private lemma expect_rvSkkbar_sq_counterexample_le_half :
    ∫ ubar, rvSkkbar (![1, 2, 3, 4] : Fin 4 → ℝ) 0 1 ubar ^ 2 ∂stdComplexGaussian 4 ≤ 1 / 2 := by
  have hle : ∀ ubar, rvSkkbar (![1, 2, 3, 4] : Fin 4 → ℝ) 0 1 ubar ^ 2 ≤ 1 / 2 := fun ubar ↦ by
    simpa [one_div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 * 2)] using
      (pow_le_pow_left₀ (rvSkkbar_nonneg (fun i ↦ (counterexampleLam_pos i).le) 0 1 ubar)
        (rvSkkbar_le_inv_sqrt counterexampleLam_pos (by decide : (0 : Fin 4) ≠ 1) ubar)
        2).trans_eq (by norm_num)
  exact (integral_mono (integrable_rvSkkbar_sq counterexampleLam_pos 0 1) (integrable_const _)
    hle).trans_eq (by simp)

private lemma counterexample_lagrangeWeights :
    lagrangeWeight (![1, 2, 3, 4] : Fin 4 → ℝ) 0 = -1 / 6 ∧
      lagrangeWeight (![1, 2, 3, 4] : Fin 4 → ℝ) 2 = -27 / 2 ∧
      lagrangeWeight (![1, 2, 3, 4] : Fin 4 → ℝ) 3 = 32 / 3 := by
  set lam : Fin 4 → ℝ := ![1, 2, 3, 4]
  have hl0 : lam 0 = 1 := rfl; have hl1 : lam 1 = 2 := rfl
  have hl2 : lam 2 = 3 := rfl; have hl3 : lam 3 = 4 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [lagrangeWeight_def, show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
      hl0, hl1, hl2, hl3]; norm_num
  · simp [lagrangeWeight_def, show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
      hl0, hl1, hl2, hl3]; norm_num
  · simp [lagrangeWeight_def, show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide,
      hl0, hl1, hl2, hl3]; norm_num

private lemma erase01_fin4 : ((Finset.univ : Finset (Fin 4)).erase 0).erase 1 = {2, 3} := by decide

private lemma abs_rpow_le_neg_rpow {x y : ℝ} (hx : x < 0) : |x ^ y| ≤ (-x) ^ y := by
  rw [Real.rpow_def_of_neg hx, abs_mul, Real.abs_exp, Real.rpow_def_of_pos (neg_pos.mpr hx),
    Real.log_neg_eq_log]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma log_three_div_two_lt_half : Real.log (3 / 2) < 1 / 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le
    (by rw [← Real.exp_nat_mul]; norm_num; exact lt_trans (by norm_num) Real.exp_one_gt_d9)

/-- Explicit $M = 4$ counterexample showing that `paperSkkbarMom2Raw` differs from the true
second moment $\mathbb{E}[s_{01}^2]$. -/
theorem counterexample_finalsmom2 :
    ∫ ubar, rvSkkbar (![1, 2, 3, 4] : Fin 4 → ℝ) 0 1 ubar ^ 2 ∂stdComplexGaussian 4 ≠
      paperSkkbarMom2Raw (![1, 2, 3, 4] : Fin 4 → ℝ) 0 1 := by
  set lam : Fin 4 → ℝ := ![1, 2, 3, 4]
  have _ := counterexampleLam_injective
  have h_le : ∫ ubar, rvSkkbar lam 0 1 ubar ^ 2 ∂stdComplexGaussian 4 ≤ 1 / 2 :=
    expect_rvSkkbar_sq_counterexample_le_half
  suffices h_gt : 1 < paperSkkbarMom2Raw lam 0 1 by linarith
  have hl0 : lam 0 = 1 := rfl; have hl1 : lam 1 = 2 := rfl
  have hl2 : lam 2 = 3 := rfl; have hl3 : lam 3 = 4 := rfl
  obtain ⟨hp0, hp2, hp3⟩ := counterexample_lagrangeWeights
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_gt : 1.4 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha2 : sigmaBarPair lam 0 1 0 2 = 1 / (2 * Real.sqrt 2) := by
    rw [sigmaBarPair_def, sigmaPair_apply_left, hl0, hl1, hl2, Real.sqrt_div zero_le_one,
      Real.sqrt_one]; norm_num; ring
  have hb2 : sigmaBarPair lam 0 1 1 2 = Real.sqrt 2 := by
    rw [sigmaBarPair_def, sigmaPair_apply_right_of_ne lam (by decide : (0 : Fin 4) ≠ 1),
      hl0, hl1, hl2]; norm_num
  have ha3 : sigmaBarPair lam 0 1 0 3 = 1 / (3 * Real.sqrt 2) := by
    rw [sigmaBarPair_def, sigmaPair_apply_left, hl0, hl1, hl3, Real.sqrt_div zero_le_one,
      Real.sqrt_one]; norm_num; ring
  have hb3 : sigmaBarPair lam 0 1 1 3 = 1 / Real.sqrt 2 := by
    rw [sigmaBarPair_def, sigmaPair_apply_right_of_ne lam (by decide : (0 : Fin 4) ≠ 1),
      hl0, hl1, hl3]; field_simp [hsqrt_pos.ne']; linarith [h2]
  have hd2 : Real.sqrt 2 - 1 / (2 * Real.sqrt 2) = 3 / (2 * Real.sqrt 2) := by
    field_simp [hsqrt_pos.ne']; linarith [h2]
  have hd3 : 1 / Real.sqrt 2 - 1 / (3 * Real.sqrt 2) = 2 / (3 * Real.sqrt 2) := by
    field_simp [hsqrt_pos.ne']; ring
  have hc02 : paperCkiRaw lam 0 1 2 = -1 / 24 := by
    rw [paperCkiRaw_def, ha2, hb2, hd2, show (4 - 1 : ℕ) = 3 by rfl,
      show (-(1 / (2 * Real.sqrt 2))) ^ 3 / (3 / (2 * Real.sqrt 2)) =
        -(1 / (2 * Real.sqrt 2)) ^ 2 / 3 by field_simp [hsqrt_pos.ne'],
      div_pow, one_pow, mul_pow, h2]; norm_num
  have hc12 : paperCkiRaw lam 1 0 2 = 8 / 3 := by
    rw [paperCkiRaw_def, sigmaBarPair_symm lam 1 0 1 2, sigmaBarPair_symm lam 1 0 0 2, ha2, hb2,
      show 1 / (2 * Real.sqrt 2) - Real.sqrt 2 = -(3 / (2 * Real.sqrt 2)) by linarith [hd2],
      show (4 - 1 : ℕ) = 3 by rfl, show (-Real.sqrt 2) ^ 3 / (-(3 / (2 * Real.sqrt 2))) =
        2 * (Real.sqrt 2 ^ 2) ^ 2 / 3 by field_simp [hsqrt_pos.ne'], h2]; norm_num
  have hc03 : paperCkiRaw lam 0 1 3 = -1 / 36 := by
    rw [paperCkiRaw_def, ha3, hb3, hd3, show (4 - 1 : ℕ) = 3 by rfl,
      show (-(1 / (3 * Real.sqrt 2))) ^ 3 / (2 / (3 * Real.sqrt 2)) =
        -(1 / (3 * Real.sqrt 2)) ^ 2 / 2 by field_simp [hsqrt_pos.ne'],
      div_pow, one_pow, mul_pow, h2]; norm_num
  have hc13 : paperCkiRaw lam 1 0 3 = 3 / 4 := by
    rw [paperCkiRaw_def, sigmaBarPair_symm lam 1 0 1 3, sigmaBarPair_symm lam 1 0 0 3, ha3, hb3,
      show 1 / (3 * Real.sqrt 2) - 1 / Real.sqrt 2 = -(2 / (3 * Real.sqrt 2)) by linarith [hd3],
      show (4 - 1 : ℕ) = 3 by rfl, show (-(1 / Real.sqrt 2)) ^ 3 / (-(2 / (3 * Real.sqrt 2))) =
        3 / (2 * Real.sqrt 2 ^ 2) by field_simp [hsqrt_pos.ne'], h2]; norm_num
  have hr21 : |Real.log (eigRatio lam 0 2) ^ (-1 / 12 * (1 / (2 * Real.sqrt 2)))| ≤ 1 := by
    have hlog : Real.log (eigRatio lam 0 2) = -Real.log 3 := by
      rw [eigRatio_def, hl0, hl2, show (1 : ℝ) / 3 = 3⁻¹ by norm_num, Real.log_inv]
    refine (abs_rpow_le_neg_rpow (by rw [hlog]; linarith [Real.log_three_gt_d9])).trans ?_
    rw [hlog, neg_neg]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.log_three_gt_d9])
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hr22 : |Real.log (eigRatio lam 1 2) ^ (16 / 3 * Real.sqrt 2)| ≤ 1 / 128 := by
    have hlog : Real.log (eigRatio lam 1 2) = -Real.log (3 / 2) := by
      rw [eigRatio_def, hl1, hl2, ← Real.log_inv, inv_div]
    have hpos32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    refine (abs_rpow_le_neg_rpow (by rw [hlog]; linarith)).trans ?_
    rw [hlog, neg_neg]
    exact (Real.rpow_le_rpow_of_exponent_ge hpos32 (by linarith [log_three_div_two_lt_half])
      (by linarith : (7 : ℝ) ≤ 16 / 3 * Real.sqrt 2)).trans
      ((Real.rpow_le_rpow (y := (1 / 2 : ℝ)) hpos32.le (by linarith [log_three_div_two_lt_half])
        (by norm_num : (0 : ℝ) ≤ 7)).trans_eq (by norm_num))
  have hr31 : |Real.log (eigRatio lam 0 3) ^ (-1 / 18 * (1 / (3 * Real.sqrt 2)))| ≤ 1 := by
    have hlog : Real.log (eigRatio lam 0 3) = -(2 * Real.log 2) := by
      rw [eigRatio_def, hl0, hl3, show (1 : ℝ) / 4 = 4⁻¹ by norm_num,
        Real.log_inv, Real.log_four_eq]
    refine (abs_rpow_le_neg_rpow (by rw [hlog]; linarith [Real.log_two_gt_d9])).trans ?_
    rw [hlog, neg_neg]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.log_two_gt_d9])
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hr32 : |Real.log (eigRatio lam 1 3) ^ (3 / 2 * (1 / Real.sqrt 2))| ≤ 1 := by
    have hlog : Real.log (eigRatio lam 1 3) = -Real.log 2 := by
      rw [eigRatio_def, hl1, hl3, show (2 : ℝ) / 4 = 2⁻¹ by norm_num, Real.log_inv]
    refine (abs_rpow_le_neg_rpow (by rw [hlog]; linarith [Real.log_two_gt_d9])).trans ?_
    rw [hlog, neg_neg]
    exact Real.rpow_le_one (Real.log_pos (by norm_num)).le (by linarith [Real.log_two_lt_d9])
      (by positivity)
  rw [paperSkkbarMom2Raw_def, erase01_fin4, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    hp0, hp2, hp3, hc02, hc12, hc03, hc13, ha2, hb2, ha3, hb3, hl0, hl1]
  have hmain : (39 : ℝ) < 11981 / (216 * Real.sqrt 2) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [hsqrt_lt]
  set S : ℝ := 11981 / (216 * Real.sqrt 2)
  have hrew : ∀ (x₁ x₂ x₃ x₄ : ℝ), (-1 / 6 : ℝ) / (1 * 2) -
        ((-27 / 2) * ((2 * (-1 / 24) + 2 * (8 / 3)) / Real.sqrt (1 * 2) + x₁ + x₂) +
          (32 / 3) * ((2 * (-1 / 36) + 2 * (3 / 4)) / Real.sqrt (1 * 2) + x₃ + x₄)) =
      (S - 1 / 12) + (27 / 2) * x₁ + (27 / 2) * x₂ - (32 / 3) * x₃ - (32 / 3) * x₄ := by
    intro x₁ x₂ x₃ x₄; dsimp only [S]; norm_num; ring
  rw [show (2 : ℝ) * (-1 / 24) * (1 / (2 * Real.sqrt 2)) =
        -1 / 12 * (1 / (2 * Real.sqrt 2)) by ring,
    show (2 : ℝ) * (8 / 3) * Real.sqrt 2 = 16 / 3 * Real.sqrt 2 by ring,
    show (2 : ℝ) * (-1 / 36) * (1 / (3 * Real.sqrt 2)) =
        -1 / 18 * (1 / (3 * Real.sqrt 2)) by ring,
    show (2 : ℝ) * (3 / 4) * (1 / Real.sqrt 2) = 3 / 2 * (1 / Real.sqrt 2) by ring, hrew]
  linarith [(abs_le.mp hr21).1, (abs_le.mp hr22).1, (abs_le.mp hr31).2, (abs_le.mp hr32).2]

/-- Explicit $M = 4$ counterexample showing that `paperSkkbarMom2Expanded` differs from the true
second moment $\mathbb{E}[s_{01}^2]$. -/
theorem counterexample_finalsmom22 :
    ∫ ubar, rvSkkbar (![1, 2, 3, 4] : Fin 4 → ℝ) 0 1 ubar ^ 2 ∂stdComplexGaussian 4 ≠
      paperSkkbarMom2Expanded (![1, 2, 3, 4] : Fin 4 → ℝ) 0 1 := by
  set lam : Fin 4 → ℝ := ![1, 2, 3, 4]
  have h_nn : 0 ≤ ∫ ubar, rvSkkbar lam 0 1 ubar ^ 2 ∂stdComplexGaussian 4 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  suffices h_neg : paperSkkbarMom2Expanded lam 0 1 < 0 by linarith
  have hl0 : lam 0 = 1 := rfl; have hl1 : lam 1 = 2 := rfl
  have hl2 : lam 2 = 3 := rfl; have hl3 : lam 3 = 4 := rfl
  obtain ⟨hp0, hp2, hp3⟩ := counterexample_lagrangeWeights
  rw [paperSkkbarMom2Expanded_def, erase01_fin4, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), hp0, hp2, hp3,
    show eigRatio lam 0 1 = 1 / 2 by rw [eigRatio_def, hl0, hl1],
    show eigRatio lam 1 0 = 2 by rw [eigRatio_def, hl1, hl0, div_one],
    show eigRatio lam 0 2 = 1 / 3 by rw [eigRatio_def, hl0, hl2],
    show eigRatio lam 0 3 = 1 / 4 by rw [eigRatio_def, hl0, hl3],
    show eigRatio lam 1 2 = 2 / 3 by rw [eigRatio_def, hl1, hl2],
    show eigRatio lam 1 3 = 1 / 2 by rw [eigRatio_def, hl1, hl3]; norm_num, hl0, hl1, hl2, hl3]
  have hl02 : 1 + Real.log (1 / 3) < 0 := by
    rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv]; linarith [Real.log_three_gt_d9]
  have hl03 : 1 + Real.log (1 / 4) > -1 := by
    rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv, Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  have hl12 : 1 + Real.log (2 / 3) > 1 / 2 := by
    rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
    linarith [log_three_div_two_lt_half]
  have hl13 : 1 + Real.log (1 / 2) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]; linarith [Real.log_two_gt_d9]
  set inner : ℝ := (-27 / 2 : ℝ) * (1 + Real.log (1 / 3)) /
      ((3 - 1) ^ (4 - 2) * (1 - 2 ^ 2 * (3 - 1) / (3 - 2))) + (32 / 3) * (1 + Real.log (1 / 4)) /
      ((4 - 1) ^ (4 - 2) * (1 - 2 ^ 2 * (4 - 1) / (4 - 2))) +
    ((-27 / 2) * (1 + Real.log (2 / 3)) /
        ((3 - 2) ^ (4 - 2) * (1 - (1 / 2) ^ 2 * (3 - 2) / (3 - 1))) +
      (32 / 3) * (1 + Real.log (1 / 2)) /
        ((4 - 2) ^ (4 - 2) * (1 - (1 / 2) ^ 2 * (4 - 2) / (4 - 1))))
  have hinner : inner < -5 := by dsimp only [inner]; norm_num; linarith
  have hpref : (2 * (-1 : ℝ) ^ (4 - 1) * (1 / 2 : ℝ) ^ (((↑(4 : ℕ) : ℝ) - 2) / 2) /
      Real.sqrt (1 * 2)) = -(1 / Real.sqrt 2) := by
    rw [show (((↑(4 : ℕ) : ℝ) - 2) / 2) = 1 by norm_num, Real.rpow_one]; norm_num; ring
  have hdiv_neg : 0 < -(1 / Real.sqrt 2) * inner :=
    mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))))
      (hinner.trans (by norm_num))
  rw [hpref]; change (-1 / 6 : ℝ) / (1 * 2) - -(1 / Real.sqrt 2) * inner < 0; linarith

end Papers.arxiv_2108_03721

end
