module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián G. Hernández, Inés Samengo,
   "Inferring a property of a large system from a small number of samples", arXiv:2112.00671
   (v1), https://arxiv.org/abs/2112.00671, DOI: https://doi.org/10.3390/e24010125. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00671.MutualInformation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Coincidence Sharpness for Mutual Information Marginal Likelihood

This module formalizes the sharpness of the coincidence-only evidence condition in Section 3.2
(`sec:mi`, `template.tex:488–493`) of Damián G. Hernández and Inés Samengo, *Inferring a property
of a large system from a small number of samples* (`arXiv:2112.00671v1`).

## Main declarations

- `oneDimFactorPartition_binarySymmetricMI_ratio_ne_const_of_two_le_sum`: Whenever `a + b ≥ 2`,
  the single-state partition ratio `Z_I(a, b, γ) / Z_I(0, 0, γ)` is non-constant in `γ`.
- `not_const_marginalLikelihood_bivariateMutualInfo_iff_exists_coincidence`: Necessary and
  sufficient characterization — the marginal likelihood `p(n | β)` is non-constant in `β` if and
  only if at least one state `x` has a coincidence (`n_{1x} + n_{0x} ≥ 2`).

## Source correspondence

- Section 3.2 (`eq20:marglikZx`, `template.tex:491–492`):
  `oneDimFactorPartition_binarySymmetricMI_ratio_ne_const_of_two_le_sum`,
  `not_const_marginalLikelihood_bivariateMutualInfo_iff_exists_coincidence`.

## Formalization Notes

None for Section 3.2.
-/

public section

namespace Papers.arxiv_2112_00671

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

section CoincidenceSharpness

private lemma oneDimFactorPartition_eq_intervalIntegral (φ : ℝ → ℝ) (a b : ℕ) (γ : ℝ) :
    oneDimFactorPartition φ a b γ =
      ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b * Real.exp (γ * φ t) := by
  rw [oneDimFactorPartition_def, unitIntervalMeasure_def,
    MeasureTheory.integral_Icc_eq_integral_Ioc (μ := volume) (x := (0 : ℝ)) (y := 1),
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma strictAntiOn_binarySymmetricMI :
    StrictAntiOn binarySymmetricMI (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2))
    continuous_binarySymmetricMI.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have hsub : HasDerivAt (fun p : ℝ ↦ (1 : ℝ) - p) (-1) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
    · ext p; simp
    · norm_num
  have hd1 : HasDerivAt (fun p : ℝ ↦ p * Real.log p) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
  have hd2 : HasDerivAt (fun p : ℝ ↦ (1 - p) * Real.log (1 - p))
      ((-1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (-1))) t :=
    hsub.mul ((Real.hasDerivAt_log ht1.ne').comp t hsub)
  have hd : HasDerivAt binarySymmetricMI (Real.log (t / (1 - t))) t := by
    have hsum : HasDerivAt
        (fun p : ℝ ↦ Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p))
        (Real.log (t / (1 - t))) t := by
      convert ((hasDerivAt_const t (Real.log 2)).add hd1).add hd2 using 1
      rw [Real.log_div ht0.ne' ht1.ne']
      have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
      have h2 : (1 - t) * ((1 - t)⁻¹ * (-1)) = -1 := by
        rw [← mul_assoc, mul_inv_cancel₀ ht1.ne', one_mul]
      linarith
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall binarySymmetricMI_eq_log)
  rw [hd.deriv]
  exact Real.log_neg (div_pos ht0 ht1) ((div_lt_one ht1).mpr (by linarith [ht.2]))

private lemma intervalIntegrable_sub {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 2))) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((hf.mono (Set.Icc_subset_Icc ha hb)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

private lemma tendsto_laplace_ratio_half {h φ : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) (1 / 2))) (hh0 : h 0 = 0)
    (hh_pos : ∀ u ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 < h u)
    (hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) (1 / 2))) :
    Tendsto (fun M : ℝ ↦
      (∫ u in (0 : ℝ)..(1 / 2), φ u * Real.exp (-M * h u)) /
        (∫ u in (0 : ℝ)..(1 / 2), Real.exp (-M * h u)))
      atTop (𝓝 (φ 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ_cont.sub continuousOn_const)
  have hB' : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), |φ u - φ 0| ≤ B := fun u hu ↦ by
    simpa [Real.norm_eq_abs] using hB u hu
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hB' 0 ⟨le_rfl, by norm_num⟩)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousWithinAt_iff.mp (hφ_cont 0 ⟨le_rfl, by norm_num⟩) (ε / 2) (half_pos hε)
  set δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hφ_close : ∀ u ∈ Set.Icc (0 : ℝ) δ, |φ u - φ 0| ≤ ε / 2 := fun u hu ↦ by
    have hlt := hδ₀ ⟨hu.1, hu.2.trans hδ_le⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact lt_of_le_of_lt hu.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)))
    exact le_of_lt (by simpa [Real.dist_eq] using hlt)
  obtain ⟨u₀, hu₀, hu₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hδ_le) (hh_cont.mono (Set.Icc_subset_Icc hδ_pos.le le_rfl))
  set m : ℝ := h u₀
  have hm_pos : 0 < m := hh_pos u₀ ⟨lt_of_lt_of_le hδ_pos hu₀.1, hu₀.2⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hh_cont 0 ⟨le_rfl, by norm_num⟩) (m / 2) (half_pos hm_pos)
  set δ' : ℝ := min (δ₁ / 2) δ
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ₁_pos) hδ_pos
  have hδ'_le : δ' ≤ δ := min_le_right _ _
  have hh_small : ∀ u ∈ Set.Icc (0 : ℝ) δ', h u ≤ m / 2 := fun u hu ↦ by
    have hlt := hδ₁ ⟨hu.1, (hu.2.trans hδ'_le).trans hδ_le⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact lt_of_le_of_lt hu.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)))
    rw [Real.dist_eq, hh0, sub_zero] at hlt
    exact (le_abs_self (h u)).trans hlt.le
  refine ⟨max 0 (Real.log ((B + 1) / (δ' * ε)) / (m / 2)), fun M hM ↦ ?_⟩
  have hM_nn : 0 ≤ M := le_trans (le_max_left _ _) hM
  have hM_log : Real.log ((B + 1) / (δ' * ε)) / (m / 2) ≤ M := le_trans (le_max_right _ _) hM
  set w : ℝ → ℝ := fun u ↦ Real.exp (-M * h u)
  have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) (1 / 2)) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hh_cont)
  set D : ℝ := ∫ u in (0 : ℝ)..(1 / 2), w u
  have hD_split : D = (∫ u in (0 : ℝ)..δ', w u) + ∫ u in δ'..(1 / 2), w u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub le_rfl hδ'_pos.le (hδ'_le.trans hδ_le) hw_cont)
      (intervalIntegrable_sub hδ'_pos.le (hδ'_le.trans hδ_le) le_rfl hw_cont)).symm
  have hD_tail_nn : 0 ≤ ∫ u in δ'..(1 / 2), w u :=
    intervalIntegral.integral_nonneg (hδ'_le.trans hδ_le) fun u _ ↦ (Real.exp_pos _).le
  have hD_head_lb : δ' * Real.exp (-M * (m / 2)) ≤ ∫ u in (0 : ℝ)..δ', w u := by
    have hconst : ∫ _u in (0 : ℝ)..δ', Real.exp (-M * (m / 2)) =
        δ' * Real.exp (-M * (m / 2)) := by simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hδ'_pos.le intervalIntegrable_const
      (intervalIntegrable_sub le_rfl hδ'_pos.le (hδ'_le.trans hδ_le) hw_cont)
      fun u hu ↦ Real.exp_le_exp.mpr (by nlinarith [hh_small u hu])
  have hD_lb : δ' * Real.exp (-M * (m / 2)) ≤ D := by linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos hδ'_pos (Real.exp_pos _)) hD_lb
  have hdiff_eq : (∫ u in (0 : ℝ)..(1 / 2), φ u * w u) / D - φ 0 =
      (∫ u in (0 : ℝ)..(1 / 2), (φ u - φ 0) * w u) / D := by
    have hint1 : IntervalIntegrable (fun u ↦ φ u * w u) volume 0 (1 / 2) :=
      intervalIntegrable_sub le_rfl (by norm_num) le_rfl (hφ_cont.mul hw_cont)
    have hint2 : IntervalIntegrable (fun u ↦ φ 0 * w u) volume 0 (1 / 2) :=
      intervalIntegrable_sub le_rfl (by norm_num) le_rfl
        ((continuousOn_const (c := φ 0)).mul hw_cont)
    have hsub : ∫ u in (0 : ℝ)..(1 / 2), (φ u - φ 0) * w u =
        (∫ u in (0 : ℝ)..(1 / 2), φ u * w u) - φ 0 * D := by
      have heq : (fun u ↦ (φ u - φ 0) * w u) = fun u ↦ φ u * w u - φ 0 * w u := by ext u; ring
      rw [heq, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
    rw [hsub, sub_div, mul_div_cancel_right₀ _ hD_pos.ne']
  have habs_cont : ContinuousOn (fun u ↦ |φ u - φ 0| * w u) (Set.Icc (0 : ℝ) (1 / 2)) :=
    (continuous_abs.comp_continuousOn (hφ_cont.sub continuousOn_const)).mul hw_cont
  have habs_num : |∫ u in (0 : ℝ)..(1 / 2), (φ u - φ 0) * w u| ≤
      ∫ u in (0 : ℝ)..(1 / 2), |φ u - φ 0| * w u := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans_eq
      (intervalIntegral.integral_congr fun u _ ↦ ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hnum_split : ∫ u in (0 : ℝ)..(1 / 2), |φ u - φ 0| * w u =
      (∫ u in (0 : ℝ)..δ, |φ u - φ 0| * w u) + ∫ u in δ..(1 / 2), |φ u - φ 0| * w u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub le_rfl hδ_pos.le hδ_le habs_cont)
      (intervalIntegrable_sub hδ_pos.le hδ_le le_rfl habs_cont)).symm
  have hhead_ub : ∫ u in (0 : ℝ)..δ, |φ u - φ 0| * w u ≤ (ε / 2) * D := by
    have hle1 : ∫ u in (0 : ℝ)..δ, |φ u - φ 0| * w u ≤ ∫ u in (0 : ℝ)..δ, (ε / 2) * w u :=
      intervalIntegral.integral_mono_on hδ_pos.le
        (intervalIntegrable_sub le_rfl hδ_pos.le hδ_le habs_cont)
        ((intervalIntegrable_sub le_rfl hδ_pos.le hδ_le hw_cont).const_mul _)
        fun u hu ↦ mul_le_mul_of_nonneg_right (hφ_close u hu) (Real.exp_pos _).le
    have hle2 : ∫ u in (0 : ℝ)..δ, w u ≤ D := by
      have hsp := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub le_rfl hδ_pos.le hδ_le hw_cont)
        (intervalIntegrable_sub hδ_pos.le hδ_le le_rfl hw_cont)).symm
      have hnn : 0 ≤ ∫ u in δ..(1 / 2), w u :=
        intervalIntegral.integral_nonneg hδ_le fun u _ ↦ (Real.exp_pos _).le
      linarith
    rw [intervalIntegral.integral_const_mul] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (half_pos hε).le)
  have htail_ub : ∫ u in δ..(1 / 2), |φ u - φ 0| * w u ≤ (1 / 2) * B * Real.exp (-M * m) := by
    have hle1 : ∫ u in δ..(1 / 2), |φ u - φ 0| * w u ≤
        ∫ _u in δ..(1 / 2), B * Real.exp (-M * m) := by
      refine intervalIntegral.integral_mono_on hδ_le
        (intervalIntegrable_sub hδ_pos.le hδ_le le_rfl habs_cont) intervalIntegrable_const
        fun u hu ↦ ?_
      have hm_le : m ≤ h u := hu₀_min hu
      exact mul_le_mul (hB' u ⟨hδ_pos.le.trans hu.1, hu.2⟩)
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hB_nn
    have hconst : ∫ _u in δ..(1 / 2), B * Real.exp (-M * m) =
        (1 / 2 - δ) * (B * Real.exp (-M * m)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst] at hle1
    have hnn : 0 ≤ B * Real.exp (-M * m) := mul_nonneg hB_nn (Real.exp_pos _).le
    nlinarith
  have hexp_small : Real.exp (-M * (m / 2)) ≤ (δ' * ε) / (B + 1) := by
    have harg : Real.log ((B + 1) / (δ' * ε)) ≤ M * (m / 2) := by
      rwa [div_le_iff₀ (half_pos hm_pos)] at hM_log
    have hpos_arg : 0 < (B + 1) / (δ' * ε) := div_pos (by linarith) (mul_pos hδ'_pos hε)
    have hexp1 : (B + 1) / (δ' * ε) ≤ Real.exp (M * (m / 2)) :=
      (Real.exp_log hpos_arg).symm.trans_le (Real.exp_le_exp.mpr harg)
    rw [show -M * (m / 2) = -(M * (m / 2)) by ring, Real.exp_neg]
    simpa [inv_div] using inv_anti₀ hpos_arg hexp1
  have htail_div : ((1 / 2) * B * Real.exp (-M * m)) / D < ε / 2 := by
    have hnum_nn : 0 ≤ (1 / 2) * B * Real.exp (-M * m) := by positivity
    have h1 : ((1 / 2) * B * Real.exp (-M * m)) / D ≤
        ((1 / 2) * B * Real.exp (-M * m)) / (δ' * Real.exp (-M * (m / 2))) :=
      div_le_div_of_nonneg_left hnum_nn (mul_pos hδ'_pos (Real.exp_pos _)) hD_lb
    have h2 : ((1 / 2) * B * Real.exp (-M * m)) / (δ' * Real.exp (-M * (m / 2))) =
        (B / (2 * δ')) * Real.exp (-M * (m / 2)) := by
      rw [show Real.exp (-M * m) = Real.exp (-M * (m / 2)) * Real.exp (-M * (m / 2)) by
        rw [← Real.exp_add]; congr 1; ring]
      field_simp [hδ'_pos.ne', (Real.exp_pos (-M * (m / 2))).ne']
    have h3 : (B / (2 * δ')) * Real.exp (-M * (m / 2)) ≤ (B / (B + 1)) * (ε / 2) := by
      calc (B / (2 * δ')) * Real.exp (-M * (m / 2))
          ≤ (B / (2 * δ')) * ((δ' * ε) / (B + 1)) :=
            mul_le_mul_of_nonneg_left hexp_small (by positivity)
        _ = (B / (B + 1)) * (ε / 2) := by field_simp [hδ'_pos.ne']
    have h4 : (B / (B + 1)) * (ε / 2) < 1 * (ε / 2) :=
      mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) (half_pos hε)
    linarith
  rw [Real.dist_eq, hdiff_eq, abs_div, abs_of_pos hD_pos]
  have hdiv_ub : |∫ u in (0 : ℝ)..(1 / 2), (φ u - φ 0) * w u| / D ≤
      ((ε / 2) * D + (1 / 2) * B * Real.exp (-M * m)) / D :=
    div_le_div_of_nonneg_right (by linarith) hD_pos.le
  rw [add_div, mul_div_cancel_right₀ _ hD_pos.ne'] at hdiv_ub
  linarith

private lemma oneDimFactorPartition_ratio_eq_half_ratio (f : ℝ → ℝ) (hf : Continuous f) (γ : ℝ) :
    (∫ t in (0 : ℝ)..1, f t * Real.exp (γ * binarySymmetricMI t)) /
        oneDimFactorPartition binarySymmetricMI 0 0 γ =
      (∫ u in (0 : ℝ)..(1 / 2), ((f u + f (1 - u)) / 2) *
          Real.exp (γ * binarySymmetricMI u)) /
        (∫ u in (0 : ℝ)..(1 / 2), Real.exp (γ * binarySymmetricMI u)) := by
  have hg_cont : Continuous (fun t : ℝ ↦ f t * Real.exp (γ * binarySymmetricMI t)) :=
    hf.mul (Real.continuous_exp.comp (continuous_const.mul continuous_binarySymmetricMI))
  have hsplit : ∀ (g : ℝ → ℝ), Continuous g →
      ∫ t in (0 : ℝ)..1, g t = ∫ u in (0 : ℝ)..(1 / 2), (g u + g (1 - u)) := fun g hg ↦ by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hg.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
    have h2 : (∫ u in (0 : ℝ)..(1 / 2), g (1 - u)) =
        ∫ t in (1 - 1 / 2 : ℝ)..(1 - 0), g t := intervalIntegral.integral_comp_sub_left g 1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num] at h2
    have hadd := intervalIntegral.integral_add
      (hg.intervalIntegrable (μ := volume) 0 (1 / 2))
      ((hg.comp ((continuous_const (y := (1 : ℝ))).sub continuous_id)).intervalIntegrable
        (μ := volume) 0 (1 / 2))
    rw [h1, ← h2]
    exact hadd.symm
  have hnum := hsplit (fun t ↦ f t * Real.exp (γ * binarySymmetricMI t)) hg_cont
  have hden : ∫ t in (0 : ℝ)..1, Real.exp (γ * binarySymmetricMI t) =
      ∫ u in (0 : ℝ)..(1 / 2),
        (Real.exp (γ * binarySymmetricMI u) + Real.exp (γ * binarySymmetricMI (1 - u))) :=
    hsplit _ (Real.continuous_exp.comp (continuous_const.mul continuous_binarySymmetricMI))
  rw [oneDimFactorPartition_eq_intervalIntegral]
  simp only [pow_zero, mul_one, one_mul]
  rw [hnum, hden]
  have hnum_eq : (∫ u in (0 : ℝ)..(1 / 2), (f u * Real.exp (γ * binarySymmetricMI u) +
      f (1 - u) * Real.exp (γ * binarySymmetricMI (1 - u)))) =
      2 * ∫ u in (0 : ℝ)..(1 / 2),
        ((f u + f (1 - u)) / 2) * Real.exp (γ * binarySymmetricMI u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [binarySymmetricMI_symm]; ring
  have hden_eq : (∫ u in (0 : ℝ)..(1 / 2),
      (Real.exp (γ * binarySymmetricMI u) + Real.exp (γ * binarySymmetricMI (1 - u)))) =
      2 * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (γ * binarySymmetricMI u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [binarySymmetricMI_symm]; ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ two_ne_zero]

private lemma tendsto_ratio_atTop (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun γ : ℝ ↦
      (∫ t in (0 : ℝ)..1, f t * Real.exp (γ * binarySymmetricMI t)) /
        oneDimFactorPartition binarySymmetricMI 0 0 γ)
      atTop (𝓝 ((f 0 + f 1) / 2)) := by
  have hlim := tendsto_laplace_ratio_half
    (h := fun u ↦ Real.log 2 - binarySymmetricMI u)
    (φ := fun u ↦ (f u + f (1 - u)) / 2)
    (continuous_const.sub continuous_binarySymmetricMI).continuousOn
    (by simp [binarySymmetricMI_zero])
    (fun u hu ↦ by
      have hlt := strictAntiOn_binarySymmetricMI ⟨le_rfl, by norm_num⟩ ⟨hu.1.le, hu.2⟩ hu.1
      rw [binarySymmetricMI_zero] at hlt; linarith)
    ((hf.add (hf.comp (continuous_const.sub continuous_id))).div_const 2).continuousOn
  rw [show (f 0 + f (1 - 0)) / 2 = (f 0 + f 1) / 2 by simp] at hlim
  refine hlim.congr fun γ ↦ ?_
  rw [oneDimFactorPartition_ratio_eq_half_ratio f hf γ]
  have hnum_eq : ∫ u in (0 : ℝ)..(1 / 2),
      ((f u + f (1 - u)) / 2) * Real.exp (-γ * (Real.log 2 - binarySymmetricMI u)) =
      Real.exp (-γ * Real.log 2) * ∫ u in (0 : ℝ)..(1 / 2),
        ((f u + f (1 - u)) / 2) * Real.exp (γ * binarySymmetricMI u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hden_eq : ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-γ * (Real.log 2 - binarySymmetricMI u)) =
      Real.exp (-γ * Real.log 2) *
        ∫ u in (0 : ℝ)..(1 / 2), Real.exp (γ * binarySymmetricMI u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (Real.exp_pos _).ne']

private lemma tendsto_ratio_atBot (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun γ : ℝ ↦
      (∫ t in (0 : ℝ)..1, f t * Real.exp (γ * binarySymmetricMI t)) /
        oneDimFactorPartition binarySymmetricMI 0 0 γ)
      atBot (𝓝 (f (1 / 2))) := by
  have hlim := tendsto_laplace_ratio_half
    (h := fun v ↦ binarySymmetricMI (1 / 2 - v))
    (φ := fun v ↦ (f (1 / 2 - v) + f (1 / 2 + v)) / 2)
    (continuous_binarySymmetricMI.comp (continuous_const.sub continuous_id)).continuousOn
    (by rw [sub_zero, binarySymmetricMI_half])
    (fun v hv ↦ by
      have hlt : binarySymmetricMI (1 / 2) < binarySymmetricMI (1 / 2 - v) :=
        strictAntiOn_binarySymmetricMI
          ⟨by linarith [hv.2], by linarith [hv.1]⟩ ⟨by norm_num, le_rfl⟩ (by linarith [hv.1])
      rwa [binarySymmetricMI_half] at hlt)
    (((hf.comp (continuous_const.sub continuous_id)).add
      (hf.comp (continuous_const.add continuous_id))).div_const 2).continuousOn
  rw [show (f (1 / 2 - 0) + f (1 / 2 + 0)) / 2 = f (1 / 2) by
    simp only [sub_zero, add_zero]; ring] at hlim
  refine (hlim.comp tendsto_neg_atBot_atTop).congr fun γ ↦ ?_
  dsimp only [Function.comp_def]
  rw [oneDimFactorPartition_ratio_eq_half_ratio f hf γ]
  have hsub_num : (∫ v in (0 : ℝ)..(1 / 2),
      ((f (1 / 2 - v) + f (1 - (1 / 2 - v))) / 2) * Real.exp (γ * binarySymmetricMI (1 / 2 - v))) =
      ∫ u in (1 / 2 - 1 / 2 : ℝ)..(1 / 2 - 0),
        ((f u + f (1 - u)) / 2) * Real.exp (γ * binarySymmetricMI u) :=
    intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ ((f u + f (1 - u)) / 2) * Real.exp (γ * binarySymmetricMI u)) (1 / 2)
  have hsub_den : (∫ v in (0 : ℝ)..(1 / 2), Real.exp (γ * binarySymmetricMI (1 / 2 - v))) =
      ∫ u in (1 / 2 - 1 / 2 : ℝ)..(1 / 2 - 0), Real.exp (γ * binarySymmetricMI u) :=
    intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ Real.exp (γ * binarySymmetricMI u)) (1 / 2)
  rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num]
    at hsub_num hsub_den
  rw [← hsub_num, ← hsub_den]
  congr 1
  · exact intervalIntegral.integral_congr fun v _ ↦ by
      rw [show (1 : ℝ) - (1 / 2 - v) = 1 / 2 + v by ring]; ring_nf
  · exact intervalIntegral.integral_congr fun v _ ↦ by ring_nf

private lemma tendsto_oneDimFactorPartition_ratio_atBot (a b : ℕ) :
    Tendsto (fun γ : ℝ ↦
      oneDimFactorPartition binarySymmetricMI a b γ /
        oneDimFactorPartition binarySymmetricMI 0 0 γ)
      atBot (𝓝 ((1 / 2 : ℝ) ^ (a + b))) := by
  have hlim := tendsto_ratio_atBot (fun t : ℝ ↦ t ^ a * (1 - t) ^ b)
    ((continuous_id.pow a).mul ((continuous_const.sub continuous_id).pow b))
  rw [show (1 / 2 : ℝ) ^ a * (1 - 1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ (a + b) by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_add]] at hlim
  exact hlim.congr fun γ ↦ by
    rw [← oneDimFactorPartition_eq_intervalIntegral binarySymmetricMI a b γ]

private noncomputable def ratioAtTopLimit (a b : ℕ) : ℝ :=
  if a + b = 0 then 1 else if a = 0 ∨ b = 0 then 1 / 2 else 0

private lemma tendsto_oneDimFactorPartition_ratio_atTop (a b : ℕ) :
    Tendsto (fun γ : ℝ ↦
      oneDimFactorPartition binarySymmetricMI a b γ /
        oneDimFactorPartition binarySymmetricMI 0 0 γ)
      atTop (𝓝 (ratioAtTopLimit a b)) := by
  have hlim := tendsto_ratio_atTop (fun t : ℝ ↦ t ^ a * (1 - t) ^ b)
    ((continuous_id.pow a).mul ((continuous_const.sub continuous_id).pow b))
  have hval : ((0 : ℝ) ^ a * (1 - 0 : ℝ) ^ b + (1 : ℝ) ^ a * (1 - 1 : ℝ) ^ b) / 2 =
      ratioAtTopLimit a b := by
    rw [ratioAtTopLimit]
    by_cases h0 : a + b = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩; simp
    · simp only [h0, ↓reduceIte]
      by_cases hz : a = 0 ∨ b = 0
      · rcases hz with rfl | rfl
        · have hb : b ≠ 0 := by omega
          simp [hb]
        · have ha : a ≠ 0 := by omega
          simp [ha]
      · push Not at hz; simp [hz.1, hz.2]
  rw [hval] at hlim
  exact hlim.congr fun γ ↦ by
    rw [← oneDimFactorPartition_eq_intervalIntegral binarySymmetricMI a b γ]

/-- Sharpness of the coincidence-only condition: whenever `a + b ≥ 2`, the partition ratio
`Z_I(a, b, γ) / Z_I(0, 0, γ)` is non-constant in `γ`. -/
theorem oneDimFactorPartition_binarySymmetricMI_ratio_ne_const_of_two_le_sum
    {a b : ℕ} (hab : 2 ≤ a + b) :
    ∃ γ₁ γ₂ : ℝ,
      oneDimFactorPartition binarySymmetricMI a b γ₁ /
        oneDimFactorPartition binarySymmetricMI 0 0 γ₁ ≠
      oneDimFactorPartition binarySymmetricMI a b γ₂ /
        oneDimFactorPartition binarySymmetricMI 0 0 γ₂ := by
  by_contra h
  push Not at h
  set R : ℝ → ℝ := fun γ ↦
    oneDimFactorPartition binarySymmetricMI a b γ /
      oneDimFactorPartition binarySymmetricMI 0 0 γ
  have hR0_bot : R 0 = (1 / 2 : ℝ) ^ (a + b) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun γ ↦ (h γ 0).symm)
      (tendsto_oneDimFactorPartition_ratio_atBot a b)
  have hR0_top : R 0 = ratioAtTopLimit a b :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun γ ↦ (h γ 0).symm)
      (tendsto_oneDimFactorPartition_ratio_atTop a b)
  have hpow_lt : (1 / 2 : ℝ) ^ (a + b) < 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab).trans_lt (by norm_num)
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (a + b) := pow_pos (by norm_num) _
  rw [ratioAtTopLimit] at hR0_top
  have hne0 : a + b ≠ 0 := by omega
  simp only [hne0, ↓reduceIte] at hR0_top
  split_ifs at hR0_top <;> linarith

private lemma tendsto_finset_prod' {ι : Type*} {l : Filter ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (L : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Necessary and sufficient condition for the marginal likelihood to depend non-trivially on `β`:
`p(n | β)` is non-constant in `β` if and only if at least one state `x` has a coincidence
(`n_{1x} + n_{0x} ≥ 2`). -/
theorem not_const_marginalLikelihood_bivariateMutualInfo_iff_exists_coincidence
    {k : ℕ} (n₁ n₀ : Fin k → ℕ) :
    (∃ β₁ β₂ : ℝ,
      marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (bivariateMutualInfo k) β₁ ≠
      marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀)
        (bivariateMutualInfo k) β₂) ↔
      ∃ x : Fin k, 2 ≤ n₁ x + n₀ x := by
  constructor
  · rintro ⟨β₁, β₂, hne⟩
    by_contra hno
    push Not at hno
    have hno' : ∀ x : Fin k, n₁ x + n₀ x ≤ 1 := fun x ↦ by have := hno x; omega
    rw [marginalLikelihood_bivariateMutualInfo_const_of_no_coincidences hno' β₁,
      marginalLikelihood_bivariateMutualInfo_const_of_no_coincidences hno' β₂] at hne
    exact hne rfl
  · rintro ⟨x₀, hx₀⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Fin.pos x₀)
    by_contra hconst
    push Not at hconst
    set M : ℝ → ℝ :=
      marginalLikelihood (unitCubeMeasure k) (bivariateLikelihood n₁ n₀) (bivariateMutualInfo k)
    have hdiv_bot : Tendsto (fun β : ℝ ↦ β / (k : ℝ)) atBot atBot := by
      simp_rw [div_eq_mul_inv]; exact tendsto_id.atBot_mul_const (inv_pos.mpr hk_pos)
    have hdiv_top : Tendsto (fun β : ℝ ↦ β / (k : ℝ)) atTop atTop := by
      simp_rw [div_eq_mul_inv]; exact tendsto_id.atTop_mul_const (inv_pos.mpr hk_pos)
    have hbiv : bivariateMutualInfo k = additiveProperty binarySymmetricMI :=
      funext (bivariateMutualInfo_def k)
    have hM_prod : ∀ β, M β =
        ∏ x : Fin k, oneDimFactorPartition binarySymmetricMI (n₁ x) (n₀ x) (β / k) /
          oneDimFactorPartition binarySymmetricMI 0 0 (β / k) := fun β ↦ by
      dsimp only [M]; rw [hbiv, marginalLikelihood_additiveProperty_eq_prod]
    have hM_bot : Tendsto M atBot (𝓝 ((1 / 2 : ℝ) ^ (∑ x : Fin k, (n₁ x + n₀ x)))) := by
      have hprod := tendsto_finset_prod' Finset.univ
        (fun x β ↦ oneDimFactorPartition binarySymmetricMI (n₁ x) (n₀ x) (β / k) /
          oneDimFactorPartition binarySymmetricMI 0 0 (β / k))
        (fun x ↦ (1 / 2 : ℝ) ^ (n₁ x + n₀ x))
        fun x _ ↦ (tendsto_oneDimFactorPartition_ratio_atBot (n₁ x) (n₀ x)).comp hdiv_bot
      rw [Finset.prod_pow_eq_pow_sum] at hprod
      exact hprod.congr fun β ↦ (hM_prod β).symm
    have hM_top : Tendsto M atTop (𝓝 (∏ x : Fin k, ratioAtTopLimit (n₁ x) (n₀ x))) :=
      (tendsto_finset_prod' Finset.univ
        (fun x β ↦ oneDimFactorPartition binarySymmetricMI (n₁ x) (n₀ x) (β / k) /
          oneDimFactorPartition binarySymmetricMI 0 0 (β / k))
        (fun x ↦ ratioAtTopLimit (n₁ x) (n₀ x))
        fun x _ ↦ (tendsto_oneDimFactorPartition_ratio_atTop (n₁ x) (n₀ x)).comp hdiv_top).congr
        fun β ↦ (hM_prod β).symm
    have hM0_bot : M 0 = (1 / 2 : ℝ) ^ (∑ x : Fin k, (n₁ x + n₀ x)) :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun β ↦ (hconst β 0).symm) hM_bot
    have hM0_top : M 0 = ∏ x : Fin k, ratioAtTopLimit (n₁ x) (n₀ x) :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun β ↦ (hconst β 0).symm) hM_top
    have hM0_pos : 0 < M 0 := hM0_bot ▸ pow_pos (by norm_num) _
    by_cases hzero : ∃ x₁ : Fin k, ratioAtTopLimit (n₁ x₁) (n₀ x₁) = 0
    · rcases hzero with ⟨x₁, hx₁⟩
      have hprod0 : (∏ x : Fin k, ratioAtTopLimit (n₁ x) (n₀ x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x₁) hx₁
      linarith
    · push Not at hzero
      have hrat_eq : ∀ x : Fin k,
          ratioAtTopLimit (n₁ x) (n₀ x) = (1 / 2 : ℝ) ^ (min (n₁ x + n₀ x) 1) := fun x ↦ by
        have hx := hzero x
        rw [ratioAtTopLimit] at hx ⊢
        by_cases hsum0 : n₁ x + n₀ x = 0
        · simp [hsum0]
        · have hmin1 : min (n₁ x + n₀ x) 1 = 1 := by omega
          simp only [hsum0, ↓reduceIte] at hx ⊢
          split_ifs with hor
          · simp [hmin1]
          · simp [hor] at hx
      simp_rw [hrat_eq, Finset.prod_pow_eq_pow_sum] at hM0_top
      have hsum_lt : ∑ x : Fin k, min (n₁ x + n₀ x) 1 < ∑ x : Fin k, (n₁ x + n₀ x) :=
        Finset.sum_lt_sum (fun x _ ↦ min_le_left _ _) ⟨x₀, Finset.mem_univ x₀, by omega⟩
      have hpow_lt : (1 / 2 : ℝ) ^ (∑ x : Fin k, (n₁ x + n₀ x)) <
          (1 / 2 : ℝ) ^ (∑ x : Fin k, min (n₁ x + n₀ x) 1) :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hsum_lt
      linarith

end CoincidenceSharpness

end Papers.arxiv_2112_00671
