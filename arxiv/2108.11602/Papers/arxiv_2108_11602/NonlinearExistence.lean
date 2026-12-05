module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.NonlinearPicard

import Papers.arxiv_2108_11602.TotalDuhamelBridge
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Nonlinear Poiseuille Solutions, Uniqueness, and Transition Threshold Theorems

Global-in-time existence, uniqueness, and enhanced dissipation for the nonlinear Poiseuille
perturbation vorticity system `\eqref{IVP Poiseuille}` on $\mathbb{T} \times \mathbb{R}$,
together with Theorem 4.1, Theorem 1.2, and a genuinely non-shear nontrivial global witness under
standard Lean axioms (`arXiv:2108.11602`).
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

/-! ### 1. Local IVT Reynolds-Stress Bootstrap on `[0, T]` -/

private lemma local_functionalA_integrands {ν : ℝ} (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    {ω₀ u_s₀ : StripL2} {ω u_s : ℝ → StripL2}
    (hsol : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s) :
    IntervalIntegrable (fun τ ↦ ‖stripPartialX (projNonzeroL2 (ω (τ + 0)))‖) volume 0 T ∧
      IntervalIntegrable (fun τ ↦
        (stripPairLinfty (stripVelNonzeroX (ω (τ + 0)))
          (stripVelNonzeroY (ω (τ + 0)))).toReal ^ 2) volume 0 T := by
  have hsol' := (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp hsol
  have hF : IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ))
      (Set.Ioc 0 T) volume := hsol'.2.2.2.2.2.1
  have hdx := (duhamelMild_dx_L1_le ν hν hT ω₀ hF).2.1
  have hlinf := (duhamelMild_streamGrad_L2_Linfty_le ν hν hT ω₀ hF).2.1
  refine ⟨?_, ?_⟩
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hdx).congr_fun ?_
      measurableSet_Ioc
    intro τ hτ
    dsimp only
    rw [add_zero, stripPartialX_projNonzeroL2,
      hsol'.2.2.2.2.2.2.2.1 τ ⟨hτ.1.le, hτ.2⟩]
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hlinf).congr_fun ?_
      measurableSet_Ioc
    intro τ hτ
    dsimp only
    rw [add_zero, ← stripPairLinfty_stripVelNonzero,
      hsol'.2.2.2.2.2.2.2.1 τ ⟨hτ.1.le, hτ.2⟩]

private lemma continuousOn_functionalA_of_local {ν : ℝ} (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    {ω₀ u_s₀ : StripL2} {ω u_s : ℝ → StripL2}
    (hsol : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s) :
    ContinuousOn (functionalA ν ω) (Set.Icc 0 T) := by
  obtain ⟨hint1, hint2⟩ := local_functionalA_integrands hν hT hsol
  have hc1 : ContinuousOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t,
      ‖stripPartialX (projNonzeroL2 (ω (τ + 0)))‖) (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hint1 (Set.left_mem_uIcc)
  have hc2 : ContinuousOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t,
      (stripPairLinfty (stripVelNonzeroX (ω (τ + 0)))
        (stripVelNonzeroY (ω (τ + 0)))).toReal ^ 2) (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hint2 (Set.left_mem_uIcc)
  have heq : functionalA ν ω = fun t ↦
      (ν ^ ((2 : ℝ) / 3) * ∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + 0)))‖) +
        ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..t,
            (stripPairLinfty (stripVelNonzeroX (ω (τ + 0)))
              (stripVelNonzeroY (ω (τ + 0)))).toReal ^ 2) :=
    funext fun t ↦ by rw [functionalA_def, functionalB_def]
  rw [heq]
  exact (continuousOn_const.mul hc1).add
    (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hc2))

private lemma local_functionalA_le_stima_A {ν : ℝ} (hν : 0 < ν) {T : ℝ}
    {ω₀ u_s₀ : StripL2} {ω u_s : ℝ → StripL2}
    (hsol : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    functionalA ν ω t ≤ duhamelConstK *
      (‖projNonzeroL2 ω₀‖ + ∫ τ in (0 : ℝ)..t, ‖stripNonlinearForcing (u_s τ) (ω τ)‖) := by
  have hsol' := (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp hsol
  let F : ℝ → StripL2 := fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)
  have hFt : IntegrableOn F (Set.Ioc 0 t) volume :=
    hsol'.2.2.2.2.2.1.mono_set (Set.Ioc_subset_Ioc_right ht.2)
  have hineq := duhamelMild_ineq_nonlinear ν hν ht.1 ω₀ hFt
  have hdx_eq : ∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + 0)))‖ =
      ∫ τ in (0 : ℝ)..t, ‖stripPartialX (duhamelMild ν hν ω₀ F τ)‖ := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
      rw [add_zero, stripPartialX_projNonzeroL2,
        hsol'.2.2.2.2.2.2.2.1 τ ⟨hτ.1.le, hτ.2.trans ht.2⟩]
  have hlinf_eq : ∫ τ in (0 : ℝ)..t,
        (stripPairLinfty (stripVelNonzeroX (ω (τ + 0)))
          (stripVelNonzeroY (ω (τ + 0)))).toReal ^ 2 =
      ∫ τ in (0 : ℝ)..t,
        (stripPairLinfty (stripStreamDx (duhamelMild ν hν ω₀ F τ))
          (stripStreamDy (duhamelMild ν hν ω₀ F τ))).toReal ^ 2 := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
      rw [add_zero, ← stripPairLinfty_stripVelNonzero,
        hsol'.2.2.2.2.2.2.2.1 τ ⟨hτ.1.le, hτ.2.trans ht.2⟩]
  have hforce_eq : ∫ τ in (0 : ℝ)..t, ‖projNonzeroL2 (F τ)‖ =
      ∫ τ in (0 : ℝ)..t, ‖stripNonlinearForcing (u_s τ) (ω τ)‖ := by
    congr 1; ext τ; rw [projNonzeroL2_stripTotalNonlinearForcing]
  rw [functionalA_def, functionalB_def, hdx_eq, hlinf_eq]
  rw [hforce_eq] at hineq
  have hcomm : ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) =
      (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) * ν ^ ((1 : ℝ) / 6) := mul_comm _ _
  rw [hcomm]
  exact hineq

private lemma local_integral_sqrt_mul_sqrt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu_nn : ∀ a, 0 ≤ u a) (hv_nn : ∀ a, 0 ≤ v a)
    (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun a ↦ Real.sqrt (u a) * Real.sqrt (v a)) μ ∧
      ∫ a, Real.sqrt (u a) * Real.sqrt (v a) ∂μ ≤
        Real.sqrt (∫ a, u a ∂μ) * Real.sqrt (∫ a, v a ∂μ) := by
  have hus : MemLp (fun a ↦ Real.sqrt (u a)) 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hu.1)).mpr
      (hu.congr (.of_forall fun a ↦ by simp only [Real.sq_sqrt (hu_nn a)]))
  have hvs : MemLp (fun a ↦ Real.sqrt (v a)) 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hv.1)).mpr
      (hv.congr (.of_forall fun a ↦ by simp only [Real.sq_sqrt (hv_nn a)]))
  refine ⟨hus.integrable_mul hvs, ?_⟩
  have hinner : ∫ a, Real.sqrt (u a) * Real.sqrt (v a) ∂μ = ⟪hus.toLp _, hvs.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hus.coeFn_toLp, hvs.coeFn_toLp] with a ha hb
    rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm_eq : ∀ {w : α → ℝ} (hw_nn : ∀ a, 0 ≤ w a) (hw : Integrable w μ)
      (hwm : MemLp (fun a ↦ Real.sqrt (w a)) 2 μ),
      ‖hwm.toLp _‖ = Real.sqrt (∫ a, w a ∂μ) := fun {w} hw_nn hw hwm ↦ by
    have hsq : ‖hwm.toLp _‖ ^ 2 = ∫ a, w a ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hwm.coeFn_toLp] with a ha
      rw [ha, RCLike.inner_apply, conj_trivial, Real.mul_self_sqrt (hw_nn a)]
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsq.trans (Real.sq_sqrt (integral_nonneg hw_nn)).symm)
  rw [hinner, ← hnorm_eq hu_nn hu hus, ← hnorm_eq hv_nn hv hvs]
  exact real_inner_le_norm _ _

private lemma local_abs_log_add_one_le_sq (ν : ℝ) :
    |Real.log ν| + 1 ≤ (1 + Real.sqrt |Real.log ν|) ^ 2 := by
  have hsq : Real.sqrt |Real.log ν| ^ 2 = |Real.log ν| := Real.sq_sqrt (abs_nonneg _)
  have hnn : 0 ≤ Real.sqrt |Real.log ν| := Real.sqrt_nonneg _
  nlinarith

private lemma local_inv_one_add_sqrt_abs_log_le (ν : ℝ) :
    (1 + Real.sqrt |Real.log ν|)⁻¹ ≤ (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) := by
  have hpos1 : 0 < |Real.log ν| + 1 := by positivity
  have hsqrt : Real.sqrt (|Real.log ν| + 1) ≤ 1 + Real.sqrt |Real.log ν| :=
    Real.sqrt_le_iff.mpr ⟨by positivity, local_abs_log_add_one_le_sq ν⟩
  have hinv : (1 + Real.sqrt |Real.log ν|)⁻¹ ≤ (Real.sqrt (|Real.log ν| + 1))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hpos1) hsqrt
  refine hinv.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos1.le]
  congr 1; ring

private lemma transitionEps0_le_inv_eight_sqrt_two_K :
    transitionEps0 ≤ 1 / (8 * Real.sqrt 2 * duhamelConstK) := by
  rw [transitionEps0_def]; exact min_le_right _ _

private lemma transitionEps0_le_inv_eight_K :
    transitionEps0 ≤ 1 / (8 * duhamelConstK) := by
  have hK := duhamelConstK_pos
  have hsq : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
  exact transitionEps0_le_inv_eight_sqrt_two_K.trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith))

private lemma shear_bounds_of_functionalA_le_local {ν : ℝ} (hν : 0 < ν) {T T' : ℝ}
    {ω₀ u_s₀ : StripL2} {ω u_s : ℝ → StripL2}
    (hinit : ‖u_s₀‖ + ‖ω₀‖ ≤ transitionThreshold transitionEps0 ν)
    (hsol : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s) (hT' : T' ∈ Set.Icc 0 T)
    (hAT : functionalA ν ω T' ≤ 2 * duhamelConstK * transitionThreshold transitionEps0 ν) :
    ∀ t ∈ Set.Icc 0 T',
      ‖u_s t‖ ≤ 2 * transitionThreshold transitionEps0 ν ∧
      (eLpNorm (u_s t) ⊤ volume).toReal ≤ transitionThreshold transitionEps0 ν := by
  set E₀ : ℝ := transitionThreshold transitionEps0 ν
  have hE₀_pos : 0 < E₀ := transitionThreshold_pos transitionEps0_pos hν
  have hK := duhamelConstK_pos
  have hu0 : ‖u_s₀‖ ≤ E₀ := by linarith [norm_nonneg ω₀]
  have hω0 : ‖ω₀‖ ≤ E₀ := by linarith [norm_nonneg u_s₀]
  have hsolT' := hsol.mono hT'.2
  have hsolT'_unfold := (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp hsolT'
  let uInf : ℝ → ℝ := fun τ ↦
    (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal
  have huInf_int : IntervalIntegrable (fun τ ↦ uInf τ ^ 2) volume 0 T' := by
    simpa only [add_zero] using (local_functionalA_integrands hν hT'.1 hsolT').2
  have hlog_pos : 0 < |Real.log ν| + 1 := by positivity
  have huInf_int_le : ∫ τ in (0 : ℝ)..T', uInf τ ^ 2 ≤
      4 * duhamelConstK ^ 2 * E₀ ^ 2 * ν ^ (-(1 : ℝ) / 3) * (|Real.log ν| + 1) := by
    have hA_term : ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) *
        Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2) ≤ 2 * duhamelConstK * E₀ := by
      have h1 : 0 ≤ ν ^ ((2 : ℝ) / 3) *
          ∫ τ in (0 : ℝ)..T', ‖stripPartialX (projNonzeroL2 (ω (τ + 0)))‖ :=
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT'.1 fun _ _ ↦ norm_nonneg _)
      rw [functionalA_def, functionalB_def] at hAT
      have heq : (∫ τ in (0 : ℝ)..T',
          (stripPairLinfty (stripVelNonzeroX (ω (τ + 0)))
            (stripVelNonzeroY (ω (τ + 0)))).toReal ^ 2) = ∫ τ in (0 : ℝ)..T', uInf τ ^ 2 := by
        simp only [add_zero, uInf]
      rw [heq] at hAT
      linarith
    have hsqrt_le : Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2) ≤
        2 * duhamelConstK * E₀ * ν ^ (-(1 : ℝ) / 6) * (|Real.log ν| + 1) ^ ((1 : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hA_term
        (show 0 ≤ ν ^ (-(1 : ℝ) / 6) * (|Real.log ν| + 1) ^ ((1 : ℝ) / 2) by positivity)
      have hνc : ν ^ (-(1 : ℝ) / 6) * ν ^ ((1 : ℝ) / 6) = 1 := by
        rw [← Real.rpow_add hν]; norm_num
      have hlc : (|Real.log ν| + 1) ^ ((1 : ℝ) / 2) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hlog_pos]; norm_num
      have hlhs : (ν ^ (-(1 : ℝ) / 6) * (|Real.log ν| + 1) ^ ((1 : ℝ) / 2)) *
            (ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) *
              Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2)) =
          Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2) := by
        calc _ = (ν ^ (-(1 : ℝ) / 6) * ν ^ ((1 : ℝ) / 6)) *
              ((|Real.log ν| + 1) ^ ((1 : ℝ) / 2) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2)) *
              Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2) := by ring
          _ = _ := by rw [hνc, hlc, one_mul, one_mul]
      rw [hlhs] at hmul
      exact hmul.trans_eq (by ring)
    have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (intervalIntegral.integral_nonneg hT'.1 fun _ _ ↦ sq_nonneg _)] at hsq_le
    refine hsq_le.trans_eq ?_
    have hν2 : (ν ^ (-(1 : ℝ) / 6)) ^ 2 = ν ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
    have hl2 : ((|Real.log ν| + 1) ^ ((1 : ℝ) / 2)) ^ 2 = |Real.log ν| + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
    calc (2 * duhamelConstK * E₀ * ν ^ (-(1 : ℝ) / 6) * (|Real.log ν| + 1) ^ ((1 : ℝ) / 2)) ^ 2
        = 4 * duhamelConstK ^ 2 * E₀ ^ 2 * (ν ^ (-(1 : ℝ) / 6)) ^ 2 *
            ((|Real.log ν| + 1) ^ ((1 : ℝ) / 2)) ^ 2 := by ring
      _ = _ := by rw [hν2, hl2]
  have hmeas_pnz : AEStronglyMeasurable (fun τ ↦ ‖projNonzeroL2 (ω τ)‖ ^ 2)
      (volume.restrict (Set.Ioc 0 T')) :=
    ((projNonzeroL2.continuous.comp_aestronglyMeasurable
      (aemeas_of_cont hsolT'_unfold.2.2.1)).norm.pow 2)
  have hdom_int : IntegrableOn (fun τ ↦ uInf τ ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2)
      (Set.Ioc 0 T') volume := by
    have hu_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT'.1).mp huInf_int
    refine (hu_on.mul_const (E₀ ^ 2)).mono' (hu_on.1.mul hmeas_pnz)
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hbd : ‖projNonzeroL2 (ω τ)‖ ≤ E₀ :=
      (norm_projNonzeroL2_apply_le _).trans
        ((hsolT'.norm_le ⟨hτ.1.le, hτ.2⟩).1.trans hω0)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (sq_nonneg _)
  intro t ht
  have hmem_u : t ∈ Set.uIcc 0 T' := Set.mem_uIcc.mpr (Or.inl ht)
  have hrey_int : ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2 ≤
      E₀ ^ 2 * ∫ τ in (0 : ℝ)..T', uInf τ ^ 2 := by
    have h1 : ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2 ≤
        ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 * E₀ ^ 2 := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      have hsub : Set.Ioc 0 t ⊆ Set.Ioc 0 T' := Set.Ioc_subset_Ioc_right ht.2
      exact setIntegral_mono_on (hdom_int.mono_set hsub)
        ((((intervalIntegrable_iff_integrableOn_Ioc_of_le hT'.1).mp huInf_int).mono_set
          hsub).mul_const _) measurableSet_Ioc fun τ hτ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_projNonzeroL2_apply_le _).trans
            ((hsolT'.norm_le ⟨hτ.1.le, hτ.2.trans ht.2⟩).1.trans hω0)) 2) (sq_nonneg _)
    have h2 : ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 ≤ ∫ τ in (0 : ℝ)..T', uInf τ ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (huInf_int.mono_set (Set.uIcc_subset_uIcc_left hmem_u))
        (huInf_int.mono_set (Set.uIcc_subset_uIcc_right hmem_u))]
      have hnn : 0 ≤ ∫ τ in t..T', uInf τ ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 fun τ _ ↦ sq_nonneg (uInf τ)
      linarith
    rw [intervalIntegral.integral_mul_const] at h1
    nlinarith [sq_nonneg E₀]
  have hfactor :
      2 * duhamelConstK ^ 2 * E₀ ^ 2 * ν ^ (-(4 : ℝ) / 3) * (|Real.log ν| + 1) ≤ 1 := by
    have hEsq : E₀ ^ 2 = transitionEps0 ^ 2 * ((1 + Real.sqrt |Real.log ν|) ^ 2)⁻¹ *
        ν ^ ((4 : ℝ) / 3) := by
      dsimp only [E₀]; rw [transitionThreshold_def]
      have hν4 : (ν ^ ((2 : ℝ) / 3)) ^ 2 = ν ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
      rw [mul_pow, mul_pow, inv_pow, hν4]
    have hν_cancel : ν ^ ((4 : ℝ) / 3) * ν ^ (-(4 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hν]; norm_num
    have hlog_ratio : (|Real.log ν| + 1) * ((1 + Real.sqrt |Real.log ν|) ^ 2)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      exact local_abs_log_add_one_le_sq ν
    have hKeps : 2 * (duhamelConstK * transitionEps0) ^ 2 ≤ 1 := by
      have h1 : duhamelConstK * transitionEps0 ≤ 1 / (8 * Real.sqrt 2) := by
        have h := mul_le_mul_of_nonneg_left transitionEps0_le_inv_eight_sqrt_two_K hK.le
        refine h.trans_eq ?_
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hK.ne', hsq2]
      have hnn : 0 ≤ duhamelConstK * transitionEps0 := by
        have := transitionEps0_pos; positivity
      have hsq1 : (duhamelConstK * transitionEps0) ^ 2 ≤ (1 / (8 * Real.sqrt 2)) ^ 2 :=
        pow_le_pow_left₀ hnn h1 2
      have hsq2 : (1 / (8 * Real.sqrt 2)) ^ 2 = 1 / 128 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      linarith
    calc 2 * duhamelConstK ^ 2 * E₀ ^ 2 * ν ^ (-(4 : ℝ) / 3) * (|Real.log ν| + 1)
        = (2 * (duhamelConstK * transitionEps0) ^ 2) *
            ((|Real.log ν| + 1) * ((1 + Real.sqrt |Real.log ν|) ^ 2)⁻¹) *
            (ν ^ ((4 : ℝ) / 3) * ν ^ (-(4 : ℝ) / 3)) := by rw [hEsq]; ring
      _ = (2 * (duhamelConstK * transitionEps0) ^ 2) *
            ((|Real.log ν| + 1) * ((1 + Real.sqrt |Real.log ν|) ^ 2)⁻¹) := by
          rw [hν_cancel, mul_one]
      _ ≤ 1 * 1 := mul_le_mul hKeps hlog_ratio (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hu_sq : ‖u_s t‖ ^ 2 ≤ 2 * E₀ ^ 2 := by
    have hν_pow : ν⁻¹ * ν ^ (-(1 : ℝ) / 3) = ν ^ (-(4 : ℝ) / 3) := by
      rw [← Real.rpow_neg_one ν, ← Real.rpow_add hν]; norm_num
    have hrey_t := hsolT'_unfold.2.2.2.2.2.2.2.2.2.2 t ht
    have hcomb : (2 * ν)⁻¹ * ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2 ≤
        E₀ ^ 2 := by
      calc (2 * ν)⁻¹ * ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2
          ≤ (2 * ν)⁻¹ * (E₀ ^ 2 * (4 * duhamelConstK ^ 2 * E₀ ^ 2 * ν ^ (-(1 : ℝ) / 3) *
              (|Real.log ν| + 1))) :=
            mul_le_mul_of_nonneg_left
              (hrey_int.trans (mul_le_mul_of_nonneg_left huInf_int_le (sq_nonneg _)))
              (by positivity)
        _ = E₀ ^ 2 * (2 * duhamelConstK ^ 2 * E₀ ^ 2 * (ν⁻¹ * ν ^ (-(1 : ℝ) / 3)) *
              (|Real.log ν| + 1)) := by field_simp [hν.ne']; ring
        _ = E₀ ^ 2 * (2 * duhamelConstK ^ 2 * E₀ ^ 2 * ν ^ (-(4 : ℝ) / 3) *
              (|Real.log ν| + 1)) := by rw [hν_pow]
        _ ≤ E₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hfactor (sq_nonneg _)
        _ = E₀ ^ 2 := mul_one _
    have hu0_sq : ‖u_s₀‖ ^ 2 ≤ E₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu0 2
    linarith
  have hu_norm : ‖u_s t‖ ≤ 2 * E₀ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith)
  have hu_inf : (eLpNorm (u_s t) ⊤ volume).toReal ≤ E₀ := by
    have hreg := hsolT'_unfold.2.2.2.2.1 t ht
    have hag := eLpNorm_top_sq_le_of_projNonzeroL2_eq_zero hreg.1 hreg.2.1
    have hdy : ‖stripPartialY (u_s t)‖ ≤ E₀ := by
      rw [hreg.2.2, norm_neg]
      exact (norm_projZeroL2_apply_le _).trans ((hsolT'.norm_le ht).1.trans hω0)
    have hpi : (2 * Real.pi)⁻¹ * (2 * E₀) * E₀ ≤ E₀ ^ 2 := by
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      have hinv : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi1
      calc (2 * Real.pi)⁻¹ * (2 * E₀) * E₀
          = Real.pi⁻¹ * E₀ ^ 2 := by field_simp [Real.pi_ne_zero]
        _ ≤ 1 * E₀ ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
        _ = E₀ ^ 2 := one_mul _
    have hsq : (eLpNorm (u_s t) ⊤ volume).toReal ^ 2 ≤ E₀ ^ 2 :=
      hag.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hu_norm (by positivity)) hdy
        (norm_nonneg _) (by positivity)).trans hpi)
    exact (sq_le_sq₀ ENNReal.toReal_nonneg hE₀_pos.le).mp hsq
  exact ⟨hu_norm, hu_inf⟩

private lemma local_integral_nonlinearForcing_le {ν : ℝ} (hν : 0 < ν) {T T' : ℝ}
    {ω₀ u_s₀ : StripL2} {ω u_s : ℝ → StripL2}
    (hω0 : ‖ω₀‖ ≤ transitionThreshold transitionEps0 ν)
    (hsol : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s) (hT' : T' ∈ Set.Icc 0 T)
    (hu_s : ∀ τ ∈ Set.Icc 0 T',
      (eLpNorm (u_s τ) ⊤ volume).toReal ≤ transitionEps0 * ν ^ ((2 : ℝ) / 3)) :
    ∫ τ in (0 : ℝ)..T', ‖stripNonlinearForcing (u_s τ) (ω τ)‖ ≤
      (1 / (4 * duhamelConstK)) * functionalA ν ω T' := by
  have hsolT' := hsol.mono hT'.2
  have hsolT'_unfold := (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp hsolT'
  let Fs : ℝ → StripL2 := fun τ ↦ stripNonlinearForcing (u_s τ) (ω τ)
  let uInf : ℝ → ℝ := fun τ ↦
    (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal
  have hFs : IntegrableOn Fs (Set.Ioc 0 T') volume :=
    IntegrableOn.congr_fun (projNonzeroL2.integrable_comp hsolT'_unfold.2.2.2.2.2.1)
      (fun τ _ ↦ projNonzeroL2_stripTotalNonlinearForcing (u_s τ) (ω τ)) measurableSet_Ioc
  obtain ⟨hdx_int, huInf_int⟩ := local_functionalA_integrands hν hT'.1 hsolT'
  have hdx_ii : IntervalIntegrable (fun τ ↦ ‖stripPartialX (projNonzeroL2 (ω τ))‖) volume 0 T' := by
    simpa only [add_zero] using hdx_int
  have huInf_ii : IntervalIntegrable (fun τ ↦ uInf τ ^ 2) volume 0 T' := by
    simpa only [add_zero] using huInf_int
  have hgrad_int : IntegrableOn (fun τ ↦ stripGradNormSq (ω τ)) (Set.Ioc 0 T') volume :=
    (hsolT'_unfold.2.2.2.2.2.2.2.2.2.1 0 T' le_rfl hT'.1 le_rfl).1
  have hcs := local_integral_sqrt_mul_sqrt_le (u := fun τ ↦ uInf τ ^ 2)
    (v := fun τ ↦ stripGradNormSq (ω τ)) (fun _ ↦ sq_nonneg _)
    (fun _ ↦ stripGradNormSq_nonneg _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT'.1).mp huInf_ii)
    hgrad_int
  have hcs_simp : (fun τ ↦ Real.sqrt (uInf τ ^ 2) * Real.sqrt (stripGradNormSq (ω τ))) =
      fun τ ↦ uInf τ * Real.sqrt (stripGradNormSq (ω τ)) := funext fun τ ↦ by
    rw [Real.sqrt_sq ENNReal.toReal_nonneg]
  rw [hcs_simp] at hcs
  have hfin_ae : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T'),
      stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ)) ≠ ⊤ :=
    (hsolT'.ae_memStripH1 hT'.1).mono fun _ h ↦ vel_ne_top h
  have hpt_ae : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T'),
      ‖Fs τ‖ ≤ (transitionEps0 * ν ^ ((2 : ℝ) / 3)) * ‖stripPartialX (projNonzeroL2 (ω τ))‖ +
        uInf τ * Real.sqrt (stripGradNormSq (ω τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hfin_ae] with τ hτ hfin
    have hreg := hsolT'_unfold.2.2.2.2.1 τ ⟨hτ.1.le, hτ.2⟩
    have hu_inf := eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero hreg.1 hreg.2.1
    have hbd := norm_stripNonlinearForcing_le hu_inf hfin
    exact hbd.trans (add_le_add (mul_le_mul_of_nonneg_right (hu_s τ ⟨hτ.1.le, hτ.2⟩)
      (norm_nonneg _)) le_rfl)
  have hg1_int : IntegrableOn (fun τ ↦ (transitionEps0 * ν ^ ((2 : ℝ) / 3)) *
      ‖stripPartialX (projNonzeroL2 (ω τ))‖) (Set.Ioc 0 T') volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT'.1).mp hdx_ii).const_mul _
  have hsum_bd : ∫ τ in (0 : ℝ)..T', ‖Fs τ‖ ≤
      (transitionEps0 * ν ^ ((2 : ℝ) / 3)) *
          (∫ τ in (0 : ℝ)..T', ‖stripPartialX (projNonzeroL2 (ω τ))‖) +
        Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..T', stripGradNormSq (ω τ)) := by
    simp_rw [intervalIntegral.integral_of_le hT'.1]
    have h1 := integral_mono_ae hFs.norm (hg1_int.add hcs.1) hpt_ae
    dsimp only [Pi.add_apply] at h1
    rw [integral_add hg1_int hcs.1, integral_const_mul] at h1
    exact h1.trans (add_le_add le_rfl hcs.2)
  have hgrad_bd : Real.sqrt (∫ τ in (0 : ℝ)..T', stripGradNormSq (ω τ)) ≤
      Real.sqrt 2 * ν ^ (-(1 : ℝ) / 2) * ‖ω₀‖ := by
    have hmul : ∫ τ in (0 : ℝ)..T', stripGradNormSq (ω τ) ≤ 2 * ν⁻¹ * ‖ω₀‖ ^ 2 := by
      refine (hsolT'.norm_le ⟨hT'.1, le_rfl⟩).2.trans ?_
      have h12 : (2 * ν)⁻¹ ≤ 2 * ν⁻¹ := by
        calc (2 * ν)⁻¹ = (2 : ℝ)⁻¹ * ν⁻¹ := mul_inv 2 ν
          _ ≤ 2 * ν⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
    refine (Real.sqrt_le_sqrt hmul).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_eq_rpow (ν⁻¹), ← Real.rpow_neg_one ν, ← Real.rpow_mul hν.le]
    congr 2; norm_num
  have hK := duhamelConstK_pos
  have hterm1 : (transitionEps0 * ν ^ ((2 : ℝ) / 3)) *
        (∫ τ in (0 : ℝ)..T', ‖stripPartialX (projNonzeroL2 (ω τ))‖) ≤
      (1 / (8 * duhamelConstK)) *
        (ν ^ ((2 : ℝ) / 3) * ∫ τ in (0 : ℝ)..T', ‖stripPartialX (projNonzeroL2 (ω τ))‖) := by
    have hnn : 0 ≤ ν ^ ((2 : ℝ) / 3) *
        ∫ τ in (0 : ℝ)..T', ‖stripPartialX (projNonzeroL2 (ω τ))‖ :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT'.1 fun _ _ ↦ norm_nonneg _)
    calc (transitionEps0 * ν ^ ((2 : ℝ) / 3)) *
          (∫ τ in (0 : ℝ)..T', ‖stripPartialX (projNonzeroL2 (ω τ))‖)
        = transitionEps0 * (ν ^ ((2 : ℝ) / 3) *
            ∫ τ in (0 : ℝ)..T', ‖stripPartialX (projNonzeroL2 (ω τ))‖) := by ring
      _ ≤ (1 / (8 * duhamelConstK)) * (ν ^ ((2 : ℝ) / 3) *
            ∫ τ in (0 : ℝ)..T', ‖stripPartialX (projNonzeroL2 (ω τ))‖) :=
          mul_le_mul_of_nonneg_right transitionEps0_le_inv_eight_K hnn
  have hterm2 : Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2) *
        Real.sqrt (∫ τ in (0 : ℝ)..T', stripGradNormSq (ω τ)) ≤
      (1 / (8 * duhamelConstK)) *
        (ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2)) := by
    have hcoef : Real.sqrt 2 * ν ^ (-(1 : ℝ) / 2) * ‖ω₀‖ ≤
        (1 / (8 * duhamelConstK)) * (ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2)) := by
      have hν_exp : ν ^ (-(1 : ℝ) / 2) * ν ^ ((2 : ℝ) / 3) = ν ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_add hν]; norm_num
      have heps_bd : Real.sqrt 2 * transitionEps0 ≤ 1 / (8 * duhamelConstK) := by
        have h := mul_le_mul_of_nonneg_left transitionEps0_le_inv_eight_sqrt_two_K
          (Real.sqrt_nonneg 2)
        refine h.trans_eq ?_
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hsq2, hK.ne']
      calc Real.sqrt 2 * ν ^ (-(1 : ℝ) / 2) * ‖ω₀‖
          ≤ Real.sqrt 2 * ν ^ (-(1 : ℝ) / 2) * transitionThreshold transitionEps0 ν :=
            mul_le_mul_of_nonneg_left hω0 (by positivity)
        _ = (Real.sqrt 2 * transitionEps0) * (ν ^ (-(1 : ℝ) / 2) * ν ^ ((2 : ℝ) / 3)) *
              (1 + Real.sqrt |Real.log ν|)⁻¹ := by rw [transitionThreshold_def]; ring
        _ = (Real.sqrt 2 * transitionEps0) * ν ^ ((1 : ℝ) / 6) *
              (1 + Real.sqrt |Real.log ν|)⁻¹ := by rw [hν_exp]
        _ ≤ (1 / (8 * duhamelConstK)) * ν ^ ((1 : ℝ) / 6) *
              (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) := by
            have h1 : (Real.sqrt 2 * transitionEps0) * ν ^ ((1 : ℝ) / 6) ≤
                (1 / (8 * duhamelConstK)) * ν ^ ((1 : ℝ) / 6) :=
              mul_le_mul_of_nonneg_right heps_bd (by positivity)
            exact mul_le_mul h1 (local_inv_one_add_sqrt_abs_log_le ν)
              (by positivity) (by positivity)
        _ = _ := by ring
    calc Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..T', stripGradNormSq (ω τ))
        ≤ Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2) *
            (Real.sqrt 2 * ν ^ (-(1 : ℝ) / 2) * ‖ω₀‖) :=
          mul_le_mul_of_nonneg_left hgrad_bd (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2) *
            ((1 / (8 * duhamelConstK)) *
              (ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hcoef (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hAnn : 0 ≤ functionalA ν ω T' := by
    rw [functionalA_def]; exact functionalB_nonneg hν ω hT'.1 0
  have hAsimp : functionalA ν ω T' =
      (ν ^ ((2 : ℝ) / 3) * ∫ τ in (0 : ℝ)..T', ‖stripPartialX (projNonzeroL2 (ω τ))‖) +
        ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..T', uInf τ ^ 2) := by
    rw [functionalA_def, functionalB_def]; simp only [add_zero, uInf]
  calc ∫ τ in (0 : ℝ)..T', ‖Fs τ‖
      ≤ (1 / (8 * duhamelConstK)) * functionalA ν ω T' := by rw [hAsimp]; linarith
    _ ≤ (1 / (4 * duhamelConstK)) * functionalA ν ω T' :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith)) hAnn

/-- Local IVT Reynolds-stress bootstrap on $[0, T]$: initial velocity-plus-vorticity smallness
$\|u_{s,0}\|_{L^2} + \|\omega_0\|_{L^2} \le \mathrm{transitionThreshold}\;\varepsilon_0\;\nu$
propagates to uniform bounds on `functionalA`, $\|u_s(t)\|_{L^2}$, and $\|u_s(t)\|_{L^\infty}$
for all $t \in [0, T]$ along any `IsLocalPoiseuilleSolution`. -/
theorem shear_bounds_of_local_init {ν : ℝ} (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    {ω₀ u_s₀ : StripL2} {ω u_s : ℝ → StripL2}
    (hinit : ‖u_s₀‖ + ‖ω₀‖ ≤ transitionThreshold transitionEps0 ν)
    (hsol : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s) :
    ∀ t ∈ Set.Icc 0 T,
      functionalA ν ω t ≤ 2 * duhamelConstK * transitionThreshold transitionEps0 ν ∧
      ‖u_s t‖ ≤ 2 * transitionThreshold transitionEps0 ν ∧
      (eLpNorm (u_s t) ⊤ volume).toReal ≤ transitionThreshold transitionEps0 ν := by
  set E₀ : ℝ := transitionThreshold transitionEps0 ν
  have hE₀_pos : 0 < E₀ := transitionThreshold_pos transitionEps0_pos hν
  have hK := duhamelConstK_pos
  have hω0 : ‖ω₀‖ ≤ E₀ := by linarith [norm_nonneg u_s₀]
  have hA : ∀ t ∈ Set.Icc 0 T, functionalA ν ω t ≤ 2 * duhamelConstK * E₀ := by
    intro t₁ ht₁
    by_contra hgt
    push Not at hgt
    have hmem : 2 * duhamelConstK * E₀ ∈ Set.Icc (functionalA ν ω 0) (functionalA ν ω t₁) := by
      rw [functionalA_zero]
      exact ⟨by positivity, hgt.le⟩
    obtain ⟨T', hT'_mem, hT'_eq⟩ :=
      intermediate_value_Icc ht₁.1
        ((continuousOn_functionalA_of_local hν hT hsol).mono (Set.Icc_subset_Icc_right ht₁.2))
        hmem
    have hT'_in : T' ∈ Set.Icc 0 T := ⟨hT'_mem.1, hT'_mem.2.trans ht₁.2⟩
    have hshears := shear_bounds_of_functionalA_le_local hν hinit hsol hT'_in hT'_eq.le
    have hu_bd : ∀ τ ∈ Set.Icc 0 T',
        (eLpNorm (u_s τ) ⊤ volume).toReal ≤ transitionEps0 * ν ^ ((2 : ℝ) / 3) := fun τ hτ ↦
      (hshears τ hτ).2.trans (transitionThreshold_le transitionEps0_pos.le hν)
    have hf_bd := local_integral_nonlinearForcing_le hν hω0 hsol hT'_in hu_bd
    have hA_st := local_functionalA_le_stima_A hν hsol hT'_in
    have h3 : duhamelConstK * ((1 / (4 * duhamelConstK)) * functionalA ν ω T') =
        (1 / 4) * functionalA ν ω T' := by
      field_simp [hK.ne']
    have h4 : functionalA ν ω T' ≤ duhamelConstK * ‖projNonzeroL2 ω₀‖ +
        (1 / 4) * functionalA ν ω T' := by
      have := mul_le_mul_of_nonneg_left hf_bd hK.le
      linarith
    have h5 : functionalA ν ω T' ≤ (4 / 3) * duhamelConstK * E₀ := by
      have hpnz : ‖projNonzeroL2 ω₀‖ ≤ E₀ := (norm_projNonzeroL2_apply_le _).trans hω0
      have := mul_le_mul_of_nonneg_left hpnz hK.le
      linarith
    have hpos : 0 < duhamelConstK * E₀ := by positivity
    linarith
  intro t ht
  have hshears := shear_bounds_of_functionalA_le_local hν hinit hsol ht (hA t ht) t ⟨ht.1, le_rfl⟩
  exact ⟨hA t ht, hshears.1, hshears.2⟩

/-! ### 2. Gluing and Global Mild-Energy Solutions -/

private lemma duhamelMild_congr_Ioc {ν : ℝ} (hν : 0 < ν) (ω₀ : StripL2) {f₁ f₂ : ℝ → StripL2}
    {t : ℝ} (h : ∀ τ ∈ Set.Ioc 0 t, f₁ τ = f₂ τ) :
    duhamelMild ν hν ω₀ f₁ t = duhamelMild ν hν ω₀ f₂ t := by
  rw [duhamelMild_def, duhamelMild_def]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by rw [h τ hτ]

private lemma shearVelDuhamel_congr_Ioc {ν : ℝ} (hν : 0 < ν) (u_s₀ : StripL2)
    {R₁ R₂ : ℝ → StripL2} {t : ℝ}
    (hR₁ : MemLp (fun s ↦ stripModeCLM 0 (R₁ s)) 2 (volume.restrict (Set.Ioc 0 t)))
    (h : ∀ τ ∈ Set.Ioc 0 t, R₁ τ = R₂ τ) :
    shearVelDuhamel ν hν u_s₀ R₁ t = shearVelDuhamel ν hν u_s₀ R₂ t := by
  have hae : (fun s ↦ stripModeCLM 0 (R₁ s)) =ᵐ[volume.restrict (Set.Ioc 0 t)]
      fun s ↦ stripModeCLM 0 (R₂ s) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ congrArg (stripModeCLM 0) (h s hs)
  have hR₂ : MemLp (fun s ↦ stripModeCLM 0 (R₂ s)) 2 (volume.restrict (Set.Ioc 0 t)) :=
    hR₁.ae_eq hae
  rw [shearVelDuhamel_eq_embedModeZeroCLM ν hν u_s₀ hR₁,
    shearVelDuhamel_eq_embedModeZeroCLM ν hν u_s₀ hR₂]
  have hlp : hR₁.toLp (fun s ↦ stripModeCLM 0 (R₁ s)) =
      hR₂.toLp (fun s ↦ stripModeCLM 0 (R₂ s)) := by
    refine Lp.ext ?_
    filter_upwards [hR₁.coeFn_toLp, hR₂.coeFn_toLp, hae] with s hs1 hs2 hs
    rw [hs1, hs2, hs]
  rw [hlp]

/-- Gluing two local Poiseuille solutions `[0, T₁]` and `[0, T₂]` into a local solution on
`[0, T₁ + T₂]`. -/
theorem isLocalPoiseuilleSolution_glue {ν : ℝ} (hν : 0 < ν) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁)
    (hT₂ : 0 ≤ T₂) {ω₀ u_s₀ : StripL2} {ω₁ u₁ ω₂ u₂ : ℝ → StripL2}
    (hsol₁ : IsLocalPoiseuilleSolution ν hν T₁ ω₀ u_s₀ ω₁ u₁)
    (hsol₂ : IsLocalPoiseuilleSolution ν hν T₂ (ω₁ T₁) (u₁ T₁) ω₂ u₂) :
    IsLocalPoiseuilleSolution ν hν (T₁ + T₂) ω₀ u_s₀
      (fun t ↦ if t ≤ T₁ then ω₁ t else ω₂ (t - T₁))
      (fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)) := by
  obtain ⟨h1_ω0, h1_u0, h1_ωc, h1_uc, h1_reg, h1_F, h1_R, h1_ωd, h1_ud, h1_en, h1_rey⟩ :=
    (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp hsol₁
  obtain ⟨h2_ω0, h2_u0, h2_ωc, h2_uc, h2_reg, h2_F, h2_R, h2_ωd, h2_ud, h2_en, h2_rey⟩ :=
    (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp hsol₂
  let Ω : ℝ → StripL2 := fun t ↦ if t ≤ T₁ then ω₁ t else ω₂ (t - T₁)
  let U : ℝ → StripL2 := fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)
  have hΩ_le : ∀ t, t ≤ T₁ → Ω t = ω₁ t := fun t ht ↦ by
    dsimp only [Ω]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  have hU_le : ∀ t, t ≤ T₁ → U t = u₁ t := fun t ht ↦ by
    dsimp only [U]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  have hΩ_ge : ∀ t, T₁ ≤ t → Ω t = ω₂ (t - T₁) := fun t ht ↦ by
    dsimp only [Ω]; split_ifs with hlt
    · have : t = T₁ := le_antisymm hlt ht
      subst this; rw [sub_self, h2_ω0]
    · rfl
  have hU_ge : ∀ t, T₁ ≤ t → U t = u₂ (t - T₁) := fun t ht ↦ by
    dsimp only [U]; split_ifs with hlt
    · have : t = T₁ := le_antisymm hlt ht
      subst this; rw [sub_self, h2_u0]
    · rfl
  have hIcc_union : Set.Icc 0 (T₁ + T₂) = Set.Icc 0 T₁ ∪ Set.Icc T₁ (T₁ + T₂) := by
    ext t; simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · intro ⟨h0, h12⟩
      rcases le_total t T₁ with hle | hge
      · exact Or.inl ⟨h0, hle⟩
      · exact Or.inr ⟨hge, h12⟩
    · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  have hΩ_cont : ContinuousOn Ω (Set.Icc 0 (T₁ + T₂)) := by
    rw [hIcc_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact h1_ωc.congr fun t ht ↦ hΩ_le t ht.2
    · exact (h2_ωc.comp (continuous_id.sub continuous_const).continuousOn
        fun t (ht : t ∈ Set.Icc T₁ (T₁ + T₂)) ↦
          ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩).congr
        fun t ht ↦ hΩ_ge t ht.1
  have hU_cont : ContinuousOn U (Set.Icc 0 (T₁ + T₂)) := by
    rw [hIcc_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact h1_uc.congr fun t ht ↦ hU_le t ht.2
    · exact (h2_uc.comp (continuous_id.sub continuous_const).continuousOn
        fun t (ht : t ∈ Set.Icc T₁ (T₁ + T₂)) ↦
          ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩).congr
        fun t ht ↦ hU_ge t ht.1
  have hreg : ∀ t ∈ Set.Icc 0 (T₁ + T₂),
      projNonzeroL2 (U t) = 0 ∧ MemStripH1 (U t) ∧ stripPartialY (U t) = -projZeroL2 (Ω t) := by
    intro t ht
    by_cases hle : t ≤ T₁
    · rw [hU_le t hle, hΩ_le t hle]; exact h1_reg t ⟨ht.1, hle⟩
    · have hge : T₁ ≤ t := le_of_not_ge hle
      rw [hU_ge t hge, hΩ_ge t hge]
      exact h2_reg (t - T₁) ⟨sub_nonneg.mpr hge, sub_le_iff_le_add'.mpr ht.2⟩
  let F : ℝ → StripL2 := fun τ ↦ stripTotalNonlinearForcing (U τ) (Ω τ)
  let F₁ : ℝ → StripL2 := fun τ ↦ stripTotalNonlinearForcing (u₁ τ) (ω₁ τ)
  let F₂ : ℝ → StripL2 := fun τ ↦ stripTotalNonlinearForcing (u₂ τ) (ω₂ τ)
  have hF_int : IntegrableOn F (Set.Ioc 0 (T₁ + T₂)) volume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hT₁ (by linarith)]
    refine IntegrableOn.union ?_ ?_
    · exact h1_F.congr_fun
        (fun τ hτ ↦ by dsimp only [F, F₁]; rw [hU_le τ hτ.2, hΩ_le τ hτ.2]) measurableSet_Ioc
    · have h2ii : IntervalIntegrable F₂ volume 0 T₂ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT₂).mpr h2_F
      have hshift := h2ii.comp_sub_right T₁
      rw [zero_add, add_comm T₂ T₁] at hshift
      have hsh_on : IntegrableOn (fun τ ↦ F₂ (τ - T₁)) (Set.Ioc T₁ (T₁ + T₂)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : T₁ ≤ T₁ + T₂)).mp hshift
      exact hsh_on.congr_fun
        (fun τ hτ ↦ by dsimp only [F, F₂]; rw [hU_ge τ hτ.1.le, hΩ_ge τ hτ.1.le]) measurableSet_Ioc
  have hΩ_duh : ∀ t ∈ Set.Icc 0 (T₁ + T₂), Ω t = duhamelMild ν hν ω₀ F t := by
    intro t ht
    by_cases hle : t ≤ T₁
    · rw [hΩ_le t hle, h1_ωd t ⟨ht.1, hle⟩]
      exact duhamelMild_congr_Ioc hν ω₀ fun τ hτ ↦ by
        dsimp only [F₁, F]; rw [hU_le τ (hτ.2.trans hle), hΩ_le τ (hτ.2.trans hle)]
    · have hge : T₁ ≤ t := le_of_not_ge hle
      let s : ℝ := t - T₁
      have hs : 0 ≤ s := sub_nonneg.mpr hge
      have hst : s ≤ T₂ := sub_le_iff_le_add'.mpr ht.2
      have hts : T₁ + s = t := by dsimp only [s]; ring
      rw [hΩ_ge t hge, h2_ωd s ⟨hs, hst⟩]
      have hT1_eq : ω₁ T₁ = duhamelMild ν hν ω₀ F T₁ := by
        rw [h1_ωd T₁ ⟨hT₁, le_rfl⟩]
        exact duhamelMild_congr_Ioc hν ω₀ fun τ hτ ↦ by
          dsimp only [F₁, F]; rw [hU_le τ hτ.2, hΩ_le τ hτ.2]
      have hf_shift : duhamelMild ν hν (ω₁ T₁) F₂ s =
          duhamelMild ν hν (duhamelMild ν hν ω₀ F T₁) (fun τ ↦ F (τ + T₁)) s := by
        rw [hT1_eq]
        exact duhamelMild_congr_Ioc hν _ fun τ hτ ↦ by
          dsimp only [F₂, F]
          have hgeτ : T₁ ≤ τ + T₁ := by linarith [hτ.1]
          rw [hU_ge (τ + T₁) hgeτ, hΩ_ge (τ + T₁) hgeτ, add_sub_cancel_right]
      rw [hf_shift, ← duhamelMild_add ν hν ω₀ hT₁ hs
        (by rw [hts]; exact hF_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)), hts]
  have hR_lp : MemLp (fun τ ↦ stripReynoldsStress (Ω τ)) 2
      (volume.restrict (Set.Ioc 0 (T₁ + T₂))) := by
    refine (memLp_stripReynoldsStress_of_eq_duhamelMild_on_Icc ν hν (ω₀ := ω₀)
      (add_nonneg hT₁ hT₂) hF_int).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact congrArg stripReynoldsStress (hΩ_duh τ ⟨hτ.1.le, hτ.2⟩).symm
  have hΩ0 : Ω 0 = ω₀ := by rw [hΩ_le 0 hT₁, h1_ω0]
  have hU0 : U 0 = u_s₀ := by rw [hU_le 0 hT₁, h1_u0]
  have hU_duh : ∀ t ∈ Set.Icc 0 (T₁ + T₂),
      U t = shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (Ω τ)) t := fun t ht ↦ by
    have h := shearVelDuhamel_eq_of_totalDuhamel_on_Icc ν hν ht.1
      (hF_int.mono_set (Set.Ioc_subset_Ioc_right ht.2))
      (fun τ hτ ↦ by rw [hΩ0]; exact hΩ_duh τ ⟨hτ.1, hτ.2.trans ht.2⟩)
      (fun τ hτ ↦ hreg τ ⟨hτ.1, hτ.2.trans ht.2⟩)
    rwa [hU0] at h
  have hen : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T₁ + T₂ →
      IntegrableOn (fun τ ↦ stripGradNormSq (Ω τ)) (Set.Ioc s t) volume ∧
        ‖Ω t‖ ^ 2 + 2 * ν * ∫ τ in s..t, stripGradNormSq (Ω τ) ≤ ‖Ω s‖ ^ 2 := by
    intro s t hs hst htT
    have ht0 : 0 ≤ t := hs.trans hst
    have hFt := hF_int.mono_set (Set.Ioc_subset_Ioc_right htT)
    have hst_sub : Set.Ioc s t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_left hs
    have hg_t := integrableOn_stripGradNormSq_duhamelMild ν hν ht0 ω₀ hFt
    have hae_h1 := ae_restrict_of_ae_restrict_of_subset hst_sub
      (ae_memStripH1_duhamelMild ν hν ht0 ω₀ hFt)
    have hae_inf := ae_restrict_of_ae_restrict_of_subset hst_sub
      (duhamelMild_streamGrad_L2_Linfty_le ν hν ht0 ω₀ hFt).1
    have hinner : ∀ᵐ τ ∂volume.restrict (Set.Ioc s t),
        ⟪F τ, duhamelMild ν hν ω₀ F τ⟫_ℝ ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_h1, hae_inf] with τ hτ hmem hinf
      have hτT : τ ∈ Set.Icc 0 (T₁ + T₂) := ⟨hs.trans hτ.1.le, hτ.2.trans htT⟩
      rw [← hΩ_duh τ hτT] at hmem hinf ⊢
      have hus_inf : eLpNorm (U τ) ⊤ volume ≠ ⊤ :=
        eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero (hreg τ hτT).1 (hreg τ hτT).2.1
      rw [← stripPairLinfty_stripVelNonzero] at hinf
      exact (inner_stripTotalNonlinearForcing_self (hreg τ hτT).1 hus_inf hmem hinf).le
    have hle := duhamelMild_energy_le_of_inner_nonpos ν hν ω₀ hs hst hFt hinner
    have heq_int : ∫ τ in s..t, stripGradNormSq (duhamelMild ν hν ω₀ F τ) =
        ∫ τ in s..t, stripGradNormSq (Ω τ) := intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hst] at hτ
      rw [← hΩ_duh τ ⟨hs.trans hτ.1, hτ.2.trans htT⟩]
    rw [heq_int, ← hΩ_duh t ⟨ht0, htT⟩, ← hΩ_duh s ⟨hs, hst.trans htT⟩] at hle
    exact ⟨(hg_t.mono_set hst_sub).congr_fun (fun τ hτ ↦ by
      dsimp only; rw [← hΩ_duh τ ⟨hs.trans hτ.1.le, hτ.2.trans htT⟩]) measurableSet_Ioc, hle⟩
  have hrey : ∀ t ∈ Set.Icc 0 (T₁ + T₂), ‖U t‖ ^ 2 ≤ ‖u_s₀‖ ^ 2 + (2 * ν)⁻¹ * ∫ τ in (0 : ℝ)..t,
      (stripPairLinfty (stripVelNonzeroX (Ω τ)) (stripVelNonzeroY (Ω τ))).toReal ^ 2 *
        ‖projNonzeroL2 (Ω τ)‖ ^ 2 := by
    let r : ℝ → ℝ := fun τ ↦
      (stripPairLinfty (stripVelNonzeroX (Ω τ)) (stripVelNonzeroY (Ω τ))).toReal ^ 2 *
        ‖projNonzeroL2 (Ω τ)‖ ^ 2
    let r₁ : ℝ → ℝ := fun τ ↦
      (stripPairLinfty (stripVelNonzeroX (ω₁ τ)) (stripVelNonzeroY (ω₁ τ))).toReal ^ 2 *
        ‖projNonzeroL2 (ω₁ τ)‖ ^ 2
    let r₂ : ℝ → ℝ := fun τ ↦
      (stripPairLinfty (stripVelNonzeroX (ω₂ τ)) (stripVelNonzeroY (ω₂ τ))).toReal ^ 2 *
        ‖projNonzeroL2 (ω₂ τ)‖ ^ 2
    intro t ht
    by_cases hle : t ≤ T₁
    · have heq_int : ∫ τ in (0 : ℝ)..t, r τ = ∫ τ in (0 : ℝ)..t, r₁ τ :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [Set.uIcc_of_le ht.1] at hτ
          dsimp only [r, r₁]; rw [hΩ_le τ (hτ.2.trans hle)]
      rw [hU_le t hle, show (∫ τ in (0 : ℝ)..t, r τ) = ∫ τ in (0 : ℝ)..t, r₁ τ from heq_int]
      exact h1_rey t ⟨ht.1, hle⟩
    · have hge : T₁ ≤ t := le_of_not_ge hle
      let s : ℝ := t - T₁
      have hs : 0 ≤ s := sub_nonneg.mpr hge
      have hst : s ≤ T₂ := sub_le_iff_le_add'.mpr ht.2
      have h1T : ‖ω₁ T₁‖ ≤ ‖ω₀‖ := by
        have hen₁ := (h1_en 0 T₁ le_rfl hT₁ le_rfl).2
        rw [h1_ω0] at hen₁
        have hnn : 0 ≤ ∫ τ in (0 : ℝ)..T₁, stripGradNormSq (ω₁ τ) :=
          intervalIntegral.integral_nonneg hT₁ fun _ _ ↦ stripGradNormSq_nonneg _
        exact le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
      have hint_r : IntervalIntegrable r volume 0 t := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr ?_
        have hFt := hF_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)
        have hlinf := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          (duhamelMild_streamGrad_L2_Linfty_le ν hν ht.1 ω₀ hFt).2.1
        have huinf_on : IntegrableOn (fun τ ↦
            (stripPairLinfty (stripVelNonzeroX (Ω τ)) (stripVelNonzeroY (Ω τ))).toReal ^ 2)
            (Set.Ioc 0 t) volume := hlinf.congr_fun (fun τ hτ ↦ by
          dsimp only; rw [← stripPairLinfty_stripVelNonzero,
            hΩ_duh τ ⟨hτ.1.le, hτ.2.trans ht.2⟩]) measurableSet_Ioc
        have hm_pnz : AEStronglyMeasurable (fun τ ↦ ‖projNonzeroL2 (Ω τ)‖ ^ 2)
            (volume.restrict (Set.Ioc 0 t)) :=
          ((projNonzeroL2.continuous.comp_aestronglyMeasurable
            (aemeas_of_cont (hΩ_cont.mono (Set.Icc_subset_Icc_right ht.2)))).norm.pow 2)
        refine (huinf_on.mul_const (‖ω₀‖ ^ 2)).mono' (huinf_on.1.mul hm_pnz)
          ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hτT : τ ∈ Set.Icc 0 (T₁ + T₂) := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        have hen0 := (hen 0 τ le_rfl hτ.1.le hτT.2).2
        rw [hΩ0] at hen0
        have hnn : 0 ≤ ∫ x in (0 : ℝ)..τ, stripGradNormSq (Ω x) :=
          intervalIntegral.integral_nonneg hτ.1.le fun _ _ ↦ stripGradNormSq_nonneg _
        have hωτ_le : ‖projNonzeroL2 (Ω τ)‖ ≤ ‖ω₀‖ :=
          (norm_projNonzeroL2_apply_le _).trans
            (le_of_sq_le_sq (by nlinarith) (norm_nonneg _))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hωτ_le 2) (sq_nonneg _)
      have hsplit : ∫ τ in (0 : ℝ)..t, r τ =
          (∫ τ in (0 : ℝ)..T₁, r τ) + ∫ τ in T₁..t, r τ := by
        have hmem : T₁ ∈ Set.uIcc 0 t := Set.mem_uIcc.mpr (Or.inl ⟨hT₁, hge⟩)
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint_r.mono_set (Set.uIcc_subset_uIcc_left hmem))
          (hint_r.mono_set (Set.uIcc_subset_uIcc_right hmem))).symm
      have heq1 : ∫ τ in (0 : ℝ)..T₁, r τ = ∫ τ in (0 : ℝ)..T₁, r₁ τ :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [Set.uIcc_of_le hT₁] at hτ; dsimp only [r, r₁]; rw [hΩ_le τ hτ.2]
      have heq2 : ∫ τ in T₁..t, r τ = ∫ τ in (0 : ℝ)..s, r₂ τ := by
        have heq_sub : ∫ τ in T₁..t, r τ = ∫ τ in T₁..t, r₂ (τ - T₁) :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [Set.uIcc_of_le hge] at hτ; dsimp only [r, r₂]; rw [hΩ_ge τ hτ.1]
        rw [heq_sub]
        have hcomp := intervalIntegral.integral_comp_sub_right r₂ T₁ (a := T₁) (b := t)
        simpa only [sub_self] using hcomp
      have hrey1 := h1_rey T₁ ⟨hT₁, le_rfl⟩
      have hrey2 := h2_rey s ⟨hs, hst⟩
      rw [hU_ge t hge]
      change ‖u₂ s‖ ^ 2 ≤ ‖u_s₀‖ ^ 2 + (2 * ν)⁻¹ * ∫ τ in (0 : ℝ)..t, r τ
      rw [hsplit, heq1, heq2]
      linarith
  exact (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mpr
    ⟨hΩ0, hU0, hΩ_cont, hU_cont, hreg, hF_int, hR_lp, hΩ_duh, hU_duh, hen, hrey⟩

private lemma isLocalPoiseuilleSolution_zero {ν : ℝ} (hν : 0 < ν) {ω₀ u_s₀ : StripL2}
    (hu₀_nz : projNonzeroL2 u_s₀ = 0) (hu₀_h1 : MemStripH1 u_s₀)
    (hdy₀ : stripPartialY u_s₀ = -projZeroL2 ω₀) :
    IsLocalPoiseuilleSolution ν hν 0 ω₀ u_s₀ (fun _ ↦ ω₀) (fun _ ↦ u_s₀) := by
  have hu0_proj : projZeroL2 u_s₀ = u_s₀ := by
    have h := projZeroL2_add_projNonzeroL2 u_s₀; rwa [hu₀_nz, add_zero] at h
  refine (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mpr
    ⟨rfl, rfl, continuousOn_const, continuousOn_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1; subst this
    exact ⟨hu₀_nz, hu₀_h1, hdy₀⟩
  · rw [Set.Ioc_self]; exact integrableOn_empty
  · rw [Set.Ioc_self, Measure.restrict_empty]; exact memLp_measure_zero
  · intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1; subst this
    rw [duhamelMild_zero]
  · intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1; subst this
    rw [shearVelDuhamel_zero, hu0_proj]
  · intro s t hs hst ht0
    have hs0 : s = 0 := le_antisymm (hst.trans ht0) hs
    have ht' : t = 0 := le_antisymm ht0 (hs.trans hst)
    subst hs0; subst ht'
    rw [Set.Ioc_self, intervalIntegral.integral_same, mul_zero, add_zero]
    exact ⟨integrableOn_empty, le_rfl⟩
  · intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1; subst this
    simp

private lemma isLocalPoiseuilleSolution_congr {ν : ℝ} {hν : 0 < ν} {T : ℝ} (hT : 0 ≤ T)
    {ω₀ u_s₀ : StripL2} {ω₁ u₁ ω₂ u₂ : ℝ → StripL2}
    (hsol : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω₁ u₁)
    (hω : Set.EqOn ω₁ ω₂ (Set.Icc 0 T)) (hu : Set.EqOn u₁ u₂ (Set.Icc 0 T)) :
    IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω₂ u₂ := by
  obtain ⟨h1_ω0, h1_u0, h1_ωc, h1_uc, h1_reg, h1_F, h1_R, h1_ωd, h1_ud, h1_en, h1_rey⟩ :=
    (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp hsol
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  refine (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mpr
    ⟨(hω h0_mem).symm.trans h1_ω0, (hu h0_mem).symm.trans h1_u0,
      h1_ωc.congr fun t ht ↦ (hω ht).symm, h1_uc.congr fun t ht ↦ (hu ht).symm,
      fun t ht ↦ by rw [← hω ht, ← hu ht]; exact h1_reg t ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h1_F.congr_fun (fun τ hτ ↦ by
      dsimp only; rw [← hu ⟨hτ.1.le, hτ.2⟩, ← hω ⟨hτ.1.le, hτ.2⟩]) measurableSet_Ioc
  · refine h1_R.ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_)
    rw [hω ⟨hτ.1.le, hτ.2⟩]
  · intro t ht
    rw [← hω ht, h1_ωd t ht]
    exact duhamelMild_congr_Ioc hν ω₀ fun τ hτ ↦ by
      rw [hω ⟨hτ.1.le, hτ.2.trans ht.2⟩, hu ⟨hτ.1.le, hτ.2.trans ht.2⟩]
  · intro t ht
    rw [← hu ht, h1_ud t ht]
    refine shearVelDuhamel_congr_Ioc hν u_s₀
      ((stripModeCLM 0).comp_memLp' (h1_R.mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)))
      fun τ hτ ↦ by rw [hω ⟨hτ.1.le, hτ.2.trans ht.2⟩]
  · intro s t hs hst htT
    have hen := h1_en s t hs hst htT
    have heq_int : ∫ τ in s..t, stripGradNormSq (ω₂ τ) = ∫ τ in s..t, stripGradNormSq (ω₁ τ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le hst] at hτ; rw [hω ⟨hs.trans hτ.1, hτ.2.trans htT⟩]
    refine ⟨hen.1.congr_fun (fun τ hτ ↦ by
      dsimp only; rw [hω ⟨hs.trans hτ.1.le, hτ.2.trans htT⟩]) measurableSet_Ioc, ?_⟩
    rw [heq_int, ← hω ⟨hs.trans hst, htT⟩, ← hω ⟨hs, hst.trans htT⟩]
    exact hen.2
  · intro t ht
    have heq_int : ∫ τ in (0 : ℝ)..t,
        (stripPairLinfty (stripVelNonzeroX (ω₂ τ)) (stripVelNonzeroY (ω₂ τ))).toReal ^ 2 *
          ‖projNonzeroL2 (ω₂ τ)‖ ^ 2 =
        ∫ τ in (0 : ℝ)..t,
          (stripPairLinfty (stripVelNonzeroX (ω₁ τ)) (stripVelNonzeroY (ω₁ τ))).toReal ^ 2 *
            ‖projNonzeroL2 (ω₁ τ)‖ ^ 2 :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le ht.1] at hτ; rw [hω ⟨hτ.1, hτ.2.trans ht.2⟩]
    rw [← hu ht, heq_int]
    exact h1_rey t ht

/-- Global existence of a mild-energy Poiseuille solution `(ω, u_s)` on $[0, \infty)$ for initial
data satisfying the threshold condition
$\|u_{s,0}\|_{L^2} + \|\omega_0\|_{L^2} \le \mathrm{transitionThreshold}\;\varepsilon_0\;\nu$. -/
theorem exists_global_poiseuille_solution {ν : ℝ} (hν : 0 < ν) {ω₀ u_s₀ : StripL2}
    (hu₀_nz : projNonzeroL2 u_s₀ = 0) (hu₀_h1 : MemStripH1 u_s₀)
    (hdy₀ : stripPartialY u_s₀ = -projZeroL2 ω₀)
    (hinit : ‖u_s₀‖ + ‖ω₀‖ ≤ transitionThreshold transitionEps0 ν) :
    ∃ ω u_s : ℝ → StripL2,
      ω 0 = ω₀ ∧ u_s 0 = u_s₀ ∧
      ContinuousOn ω (Set.Ici 0) ∧ ContinuousOn u_s (Set.Ici 0) ∧
      (∀ T : ℝ, 0 ≤ T → IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s) ∧
      IsPoiseuilleMildEnergySolution ν hν ω u_s ∧
      SatisfiesShearReynoldsEnergy ν ω u_s ∧
      (∀ t : ℝ, 0 ≤ t →
        ω t = duhamelMild ν hν ω₀ (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) t) ∧
      (∀ t : ℝ, 0 ≤ t →
        u_s t = shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (ω τ)) t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖u_s t‖ ≤ 2 * transitionThreshold transitionEps0 ν ∧
        (eLpNorm (u_s t) ⊤ volume).toReal ≤ transitionThreshold transitionEps0 ν) := by
  set E₀ : ℝ := transitionThreshold transitionEps0 ν
  have hE₀_pos : 0 < E₀ := transitionThreshold_pos transitionEps0_pos hν
  set M_ω : ℝ := ‖ω₀‖
  set M_u : ℝ := 2 * E₀
  have hMω : 0 ≤ M_ω := norm_nonneg ω₀
  have hMu : 0 ≤ M_u := by positivity
  set δ : ℝ := localStepBound ν M_ω M_u
  have hδ : 0 < δ := localStepBound_pos hν hMω hMu
  let Sol : (n : ℕ) →
      { p : (ℝ → StripL2) × (ℝ → StripL2) //
        IsLocalPoiseuilleSolution ν hν ((n : ℝ) * δ) ω₀ u_s₀ p.1 p.2 } := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨(fun _ ↦ ω₀, fun _ ↦ u_s₀), ?_⟩
      simpa only [Nat.cast_zero, zero_mul] using
        isLocalPoiseuilleSolution_zero hν hu₀_nz hu₀_h1 hdy₀
    | succ k ih =>
      let ω_k := ih.1.1
      let u_k := ih.1.2
      have hkT : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
      have hk_mem : (k : ℝ) * δ ∈ Set.Icc 0 ((k : ℝ) * δ) := ⟨hkT, le_rfl⟩
      have hω_e : ‖ω_k ((k : ℝ) * δ)‖ ≤ M_ω := (ih.2.norm_le hk_mem).1
      have hu_e : ‖u_k ((k : ℝ) * δ)‖ ≤ M_u :=
        (shear_bounds_of_local_init hν hkT hinit ih.2 ((k : ℝ) * δ) hk_mem).2.1
      have hreg_e := ((isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp ih.2).2.2.2.2.1
        ((k : ℝ) * δ) hk_mem
      have hex := exists_local_poiseuille_solution hν hMω hMu hω_e hu_e hreg_e.1 hreg_e.2.1
        hreg_e.2.2 hδ le_rfl
      let ω' := Classical.choose hex
      let u' := Classical.choose (Classical.choose_spec hex)
      have hsol' : IsLocalPoiseuilleSolution ν hν δ (ω_k ((k : ℝ) * δ)) (u_k ((k : ℝ) * δ))
          ω' u' := Classical.choose_spec (Classical.choose_spec hex)
      have hglue := isLocalPoiseuilleSolution_glue hν hkT hδ.le ih.2 hsol'
      rw [show (k : ℝ) * δ + δ = ((k + 1 : ℕ) : ℝ) * δ by push_cast; ring] at hglue
      exact ⟨(fun t ↦ if t ≤ (k : ℝ) * δ then ω_k t else ω' (t - (k : ℝ) * δ),
        fun t ↦ if t ≤ (k : ℝ) * δ then u_k t else u' (t - (k : ℝ) * δ)), hglue⟩
  let idx : ℝ → ℕ := fun t ↦ Nat.ceil (max t 0 / δ) + 1
  have hle_idx : ∀ t : ℝ, t ≤ (idx t : ℝ) * δ := fun t ↦ by
    have h1 : t / δ ≤ max t 0 / δ := div_le_div_of_nonneg_right (le_max_left t 0) hδ.le
    have h2 : max t 0 / δ ≤ (Nat.ceil (max t 0 / δ) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max t 0 / δ) : ℝ) ≤ (idx t : ℝ) := by
      dsimp only [idx]; push_cast; linarith
    calc t = (t / δ) * δ := (div_mul_cancel₀ t hδ.ne').symm
      _ ≤ (idx t : ℝ) * δ := mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3)) hδ.le
  let ω : ℝ → StripL2 := fun t ↦ (Sol (idx t)).1.1 t
  let u_s : ℝ → StripL2 := fun t ↦ (Sol (idx t)).1.2 t
  have heq_step : ∀ m : ℕ,
      Set.EqOn ω (Sol m).1.1 (Set.Icc 0 ((m : ℝ) * δ)) ∧
        Set.EqOn u_s (Sol m).1.2 (Set.Icc 0 ((m : ℝ) * δ)) := by
    intro m
    have hpair : ∀ t ∈ Set.Icc 0 ((m : ℝ) * δ), ω t = (Sol m).1.1 t ∧ u_s t = (Sol m).1.2 t := by
      intro t ht
      let k := idx t
      let M := max m k
      have hmM : (m : ℝ) * δ ≤ (M : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left m k) hδ.le
      have hkM : (k : ℝ) * δ ≤ (M : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right m k) hδ.le
      have heq_m := eqOn_of_isLocalPoiseuilleSolution (Sol m).2 ((Sol M).2.mono hmM)
      have heq_k := eqOn_of_isLocalPoiseuilleSolution (Sol k).2 ((Sol M).2.mono hkM)
      have htk : t ∈ Set.Icc 0 ((k : ℝ) * δ) := ⟨ht.1, hle_idx t⟩
      exact ⟨(heq_k.1 htk).trans (heq_m.1 ht).symm, (heq_k.2 htk).trans (heq_m.2 ht).symm⟩
    exact ⟨fun t ht ↦ (hpair t ht).1, fun t ht ↦ (hpair t ht).2⟩
  have hloc : ∀ T : ℝ, 0 ≤ T → IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s := by
    intro T hT
    let m := idx T
    have hTm : T ≤ (m : ℝ) * δ := hle_idx T
    have hsub : Set.Icc 0 T ⊆ Set.Icc 0 ((m : ℝ) * δ) := Set.Icc_subset_Icc_right hTm
    exact isLocalPoiseuilleSolution_congr hT ((Sol m).2.mono hTm)
      ((heq_step m).1.symm.mono hsub) ((heq_step m).2.symm.mono hsub)
  have hω_cont : ContinuousOn ω (Set.Ici 0) := fun t ht ↦ by
    have hT : 0 ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
    have hc := ((isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp (hloc (t + 1) hT)).2.2.1
    exact (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t,
        fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩)
  have hu_cont : ContinuousOn u_s (Set.Ici 0) := fun t ht ↦ by
    have hT : 0 ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
    have hc := ((isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp (hloc (t + 1) hT)).2.2.2.1
    exact (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t,
        fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩)
  have hω0 : ω 0 = ω₀ := ((isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp (hloc 0 le_rfl)).1
  have hu0 : u_s 0 = u_s₀ := ((isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp (hloc 0 le_rfl)).2.1
  have hf_all : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) (Set.Ioc 0 T) volume :=
    fun T hT ↦ ((isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp (hloc T hT)).2.2.2.2.2.1
  have hω_duh : ∀ t : ℝ, 0 ≤ t →
      ω t = duhamelMild ν hν ω₀ (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) t :=
    fun t ht ↦ ((isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp (hloc t ht)).2.2.2.2.2.2.2.1
      t ⟨ht, le_rfl⟩
  have hu_duh : ∀ t : ℝ, 0 ≤ t →
      u_s t = shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (ω τ)) t :=
    fun t ht ↦ ((isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp (hloc t ht)).2.2.2.2.2.2.2.2.1
      t ⟨ht, le_rfl⟩
  have hreg_all : ∀ t : ℝ, 0 ≤ t →
      projNonzeroL2 (u_s t) = 0 ∧ MemStripH1 (u_s t) ∧ stripPartialY (u_s t) = -projZeroL2 (ω t) :=
    fun t ht ↦ ((isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mp (hloc t ht)).2.2.2.2.1
      t ⟨ht, le_rfl⟩
  obtain ⟨hmild, hrey⟩ := isPoiseuilleMildEnergySolution_and_reynolds_of_totalDuhamel ν hν
    hf_all (fun t ht ↦ by rw [hω0]; exact hω_duh t ht) hreg_all
  refine ⟨ω, u_s, hω0, hu0, hω_cont, hu_cont, hloc, hmild, hrey, hω_duh, hu_duh, fun t ht ↦ ?_⟩
  exact (shear_bounds_of_local_init hν ht hinit (hloc t ht) t ⟨ht, le_rfl⟩).2

/-! ### 3. Global Uniqueness and Full-Duhamel Equivalence -/

/-- Any global solution of the full `StripL2` Duhamel formulation with the shear velocity identity
is an `IsLocalPoiseuilleSolution` on every bounded interval $[0, T]$. -/
theorem isLocalPoiseuilleSolution_of_totalDuhamel (ν : ℝ) (hν : 0 < ν) {ω u_s : ℝ → StripL2}
    (hf : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) (Set.Ioc 0 T) volume)
    (hω : ∀ t : ℝ, 0 ≤ t →
      ω t = duhamelMild ν hν (ω 0) (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) t)
    (hu_s : ∀ t : ℝ, 0 ≤ t →
      projNonzeroL2 (u_s t) = 0 ∧ MemStripH1 (u_s t) ∧ stripPartialY (u_s t) = -projZeroL2 (ω t))
    {T : ℝ} (hT : 0 ≤ T) :
    IsLocalPoiseuilleSolution ν hν T (ω 0) (u_s 0) ω u_s := by
  let F : ℝ → StripL2 := fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)
  have hR_lp : MemLp (fun τ ↦ stripReynoldsStress (ω τ)) 2 (volume.restrict (Set.Ioc 0 T)) := by
    refine (memLp_stripReynoldsStress_of_eq_duhamelMild ν hν (ω₀ := ω 0) hf hT).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact congrArg stripReynoldsStress (hω τ hτ.1.le).symm
  have hω_cont : ContinuousOn ω (Set.Icc 0 T) :=
    (continuousOn_duhamelMild_Icc ν hν (ω 0) hT (hf T hT)).congr
      fun t ht ↦ hω t ht.1
  have hu_cont : ContinuousOn u_s (Set.Icc 0 T) :=
    (continuousOn_shearVelDuhamel_Icc ν hν (u_s 0) hT ((stripModeCLM 0).comp_memLp' hR_lp)).congr
      fun t ht ↦ shearVelDuhamel_eq_of_totalDuhamel ν hν hf hω hu_s ht.1
  have hen : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      IntegrableOn (fun τ ↦ stripGradNormSq (ω τ)) (Set.Ioc s t) volume ∧
        ‖ω t‖ ^ 2 + 2 * ν * ∫ τ in s..t, stripGradNormSq (ω τ) ≤ ‖ω s‖ ^ 2 := by
    intro s t hs hst _
    have ht0 : 0 ≤ t := hs.trans hst
    have hFt := hf t ht0
    have hst_sub : Set.Ioc s t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_left hs
    have hg_t := integrableOn_stripGradNormSq_duhamelMild ν hν ht0 (ω 0) hFt
    have hae_h1 := ae_restrict_of_ae_restrict_of_subset hst_sub
      (ae_memStripH1_duhamelMild ν hν ht0 (ω 0) hFt)
    have hae_inf := ae_restrict_of_ae_restrict_of_subset hst_sub
      (duhamelMild_streamGrad_L2_Linfty_le ν hν ht0 (ω 0) hFt).1
    have hinner : ∀ᵐ τ ∂volume.restrict (Set.Ioc s t),
        ⟪F τ, duhamelMild ν hν (ω 0) F τ⟫_ℝ ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_h1, hae_inf] with τ hτ hmem hinf
      have hτ0 : 0 ≤ τ := hs.trans hτ.1.le
      rw [← hω τ hτ0] at hmem hinf ⊢
      have hus_inf : eLpNorm (u_s τ) ⊤ volume ≠ ⊤ :=
        eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero (hu_s τ hτ0).1 (hu_s τ hτ0).2.1
      rw [← stripPairLinfty_stripVelNonzero] at hinf
      exact (inner_stripTotalNonlinearForcing_self (hu_s τ hτ0).1 hus_inf hmem hinf).le
    have hle := duhamelMild_energy_le_of_inner_nonpos ν hν (ω 0) hs hst hFt hinner
    have heq_int : ∫ τ in s..t, stripGradNormSq (duhamelMild ν hν (ω 0) F τ) =
        ∫ τ in s..t, stripGradNormSq (ω τ) := intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hst] at hτ; rw [← hω τ (hs.trans hτ.1)]
    rw [heq_int, ← hω t ht0, ← hω s hs] at hle
    exact ⟨(hg_t.mono_set hst_sub).congr_fun (fun τ hτ ↦ by
      dsimp only; rw [← hω τ (hs.trans hτ.1.le)]) measurableSet_Ioc, hle⟩
  have hrey := (satisfiesShearReynoldsEnergy_iff _ _ _).mp
    (isPoiseuilleMildEnergySolution_and_reynolds_of_totalDuhamel ν hν hf hω hu_s).2
  exact (isLocalPoiseuilleSolution_iff _ _ _ _ _ _ _).mpr
    ⟨rfl, rfl, hω_cont, hu_cont, fun t ht ↦ hu_s t ht.1, hf T hT, hR_lp,
      fun t ht ↦ hω t ht.1,
      fun t ht ↦ shearVelDuhamel_eq_of_totalDuhamel ν hν hf hω hu_s ht.1,
      hen, fun t ht ↦ hrey t ht.1⟩

/-- Global uniqueness on $[0, \infty)$ for families of local Poiseuille solutions sharing the same
initial data. -/
theorem unique_global_poiseuille_solution {ν : ℝ} {hν : 0 < ν} {ω₀ u_s₀ : StripL2}
    {ω₁ u₁ ω₂ u₂ : ℝ → StripL2}
    (h₁ : ∀ T : ℝ, 0 ≤ T → IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω₁ u₁)
    (h₂ : ∀ T : ℝ, 0 ≤ T → IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω₂ u₂) :
    Set.EqOn ω₁ ω₂ (Set.Ici 0) ∧ Set.EqOn u₁ u₂ (Set.Ici 0) :=
  ⟨fun t ht ↦ (eqOn_of_isLocalPoiseuilleSolution (h₁ t ht) (h₂ t ht)).1 ⟨ht, le_rfl⟩,
    fun t ht ↦ (eqOn_of_isLocalPoiseuilleSolution (h₁ t ht) (h₂ t ht)).2 ⟨ht, le_rfl⟩⟩

/-- Global uniqueness on $[0, \infty)$ for full `StripL2` Duhamel solutions with equal initial
data $(\omega_1(0), u_1(0)) = (\omega_2(0), u_2(0))$. -/
theorem eqOn_Ici_of_totalDuhamel (ν : ℝ) (hν : 0 < ν) {ω₁ u₁ ω₂ u₂ : ℝ → StripL2}
    (hω₀ : ω₁ 0 = ω₂ 0) (hu₀ : u₁ 0 = u₂ 0)
    (hf₁ : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u₁ τ) (ω₁ τ)) (Set.Ioc 0 T) volume)
    (hf₂ : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u₂ τ) (ω₂ τ)) (Set.Ioc 0 T) volume)
    (hω₁ : ∀ t : ℝ, 0 ≤ t →
      ω₁ t = duhamelMild ν hν (ω₁ 0) (fun τ ↦ stripTotalNonlinearForcing (u₁ τ) (ω₁ τ)) t)
    (hω₂ : ∀ t : ℝ, 0 ≤ t →
      ω₂ t = duhamelMild ν hν (ω₂ 0) (fun τ ↦ stripTotalNonlinearForcing (u₂ τ) (ω₂ τ)) t)
    (hu₁ : ∀ t : ℝ, 0 ≤ t →
      projNonzeroL2 (u₁ t) = 0 ∧ MemStripH1 (u₁ t) ∧ stripPartialY (u₁ t) = -projZeroL2 (ω₁ t))
    (hu₂ : ∀ t : ℝ, 0 ≤ t →
      projNonzeroL2 (u₂ t) = 0 ∧ MemStripH1 (u₂ t) ∧ stripPartialY (u₂ t) = -projZeroL2 (ω₂ t)) :
    Set.EqOn ω₁ ω₂ (Set.Ici 0) ∧ Set.EqOn u₁ u₂ (Set.Ici 0) :=
  unique_global_poiseuille_solution
    (fun _ hT ↦ isLocalPoiseuilleSolution_of_totalDuhamel ν hν hf₁ hω₁ hu₁ hT)
    (fun _ hT ↦ hω₀ ▸ hu₀ ▸ isLocalPoiseuilleSolution_of_totalDuhamel ν hν hf₂ hω₂ hu₂ hT)

/-! ### 4. Theorem 4.1, Theorem 1.2, Mean-Zero Specialization, and Non-Shear Witness -/

/-- Sharp Theorem 4.1 on `StripL2`: global-in-time existence and enhanced dissipation
$\|\mathbb{P}_{\neq} \omega(t)\|_{L^2} \le C_1 e^{-c_1 \sqrt{\nu} t}
\|\mathbb{P}_{\neq} \omega_0\|_{L^2}$ from initial data satisfying
$\|u_{s,0}\|_{L^2} + \|\omega_0\|_{L^2} \le \varepsilon_0 (1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$.
-/
theorem theorem_4_1 :
    ∃ ε₀ C₁ c₁ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < C₁ ∧ 0 < c₁ ∧
      ∀ (ν : ℝ) (hν0 : 0 < ν), ν < 1 →
        ∀ (ω₀ u_s₀ : StripL2),
          projNonzeroL2 u_s₀ = 0 →
          MemStripH1 u_s₀ →
          stripPartialY u_s₀ = -projZeroL2 ω₀ →
          ‖u_s₀‖ + ‖ω₀‖ ≤ ε₀ * (1 + Real.sqrt |Real.log ν|)⁻¹ * ν ^ ((2 : ℝ) / 3) →
          ∃ ω u_s : ℝ → StripL2,
            ω 0 = ω₀ ∧ u_s 0 = u_s₀ ∧
            (∀ T : ℝ, 0 ≤ T → IsLocalPoiseuilleSolution ν hν0 T ω₀ u_s₀ ω u_s) ∧
            IsPoiseuilleMildEnergySolution ν hν0 ω u_s ∧
            SatisfiesShearReynoldsEnergy ν ω u_s ∧
            (∀ t : ℝ, 0 ≤ t →
              ‖projNonzeroL2 (ω t)‖ ≤ C₁ * Real.exp (-c₁ * Real.sqrt ν * t) *
                ‖projNonzeroL2 ω₀‖) := by
  refine ⟨transitionEps0, transitionConstC1, transitionConstc1, transitionEps0_pos,
    transitionEps0_lt_one, transitionConstC1_pos, transitionConstc1_pos,
    fun ν hν0 _hν1 ω₀ u_s₀ hu₀_nz hu₀_h1 hdy₀ hinit ↦ ?_⟩
  have hinit' : ‖u_s₀‖ + ‖ω₀‖ ≤ transitionThreshold transitionEps0 ν := by
    simpa only [transitionThreshold_def] using hinit
  obtain ⟨ω, u_s, hω0, hu0, _, _, hloc, hmild, hrey, _, _, hbd⟩ :=
    exists_global_poiseuille_solution hν0 hu₀_nz hu₀_h1 hdy₀ hinit'
  refine ⟨ω, u_s, hω0, hu0, hloc, hmild, hrey, fun t ht ↦ ?_⟩
  have hω0_le : ‖ω 0‖ ≤ transitionThreshold transitionEps0 ν := by
    rw [hω0]; linarith [norm_nonneg u_s₀]
  have hest := norm_projNonzeroL2_le_exp_of_uniform_shear hmild hω0_le
    (fun τ hτ ↦ (hbd τ hτ).2.trans (transitionThreshold_le transitionEps0_pos.le hν0)) ht
  rwa [hω0] at hest

/-- Sharp Theorem 1.2 on `StripL2`: global-in-time existence and enhanced dissipation under the
velocity-plus-vorticity initial smallness threshold. -/
theorem theorem_1_2 :
    ∃ ε₀ C₁ c₁ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < C₁ ∧ 0 < c₁ ∧
      ∀ (ν : ℝ) (hν0 : 0 < ν), ν < 1 →
        ∀ (ω₀ u_s₀ : StripL2),
          projNonzeroL2 u_s₀ = 0 →
          MemStripH1 u_s₀ →
          stripPartialY u_s₀ = -projZeroL2 ω₀ →
          ‖u_s₀‖ + ‖ω₀‖ ≤ ε₀ * (1 + Real.sqrt |Real.log ν|)⁻¹ * ν ^ ((2 : ℝ) / 3) →
          ∃ ω u_s : ℝ → StripL2,
            ω 0 = ω₀ ∧ u_s 0 = u_s₀ ∧
            (∀ T : ℝ, 0 ≤ T → IsLocalPoiseuilleSolution ν hν0 T ω₀ u_s₀ ω u_s) ∧
            IsPoiseuilleMildEnergySolution ν hν0 ω u_s ∧
            SatisfiesShearReynoldsEnergy ν ω u_s ∧
            (∀ t : ℝ, 0 ≤ t →
              ‖projNonzeroL2 (ω t)‖ ≤ C₁ * Real.exp (-c₁ * Real.sqrt ν * t) *
                ‖projNonzeroL2 ω₀‖) :=
  theorem_4_1

/-- Mean-zero specialization of Theorem 4.1: when $\mathbb{P}_0 \omega_0 = 0$ and $u_{s,0} = 0$,
vorticity smallness $\|\omega_0\|_{L^2} \le \varepsilon_0 (1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$
suffices for global-in-time existence and enhanced dissipation of $\omega$. -/
theorem theorem_4_1_meanZero :
    ∃ ε₀ C₁ c₁ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < C₁ ∧ 0 < c₁ ∧
      ∀ (ν : ℝ) (hν0 : 0 < ν), ν < 1 →
        ∀ (ω₀ : StripL2),
          projZeroL2 ω₀ = 0 →
          ‖ω₀‖ ≤ ε₀ * (1 + Real.sqrt |Real.log ν|)⁻¹ * ν ^ ((2 : ℝ) / 3) →
          ∃ ω u_s : ℝ → StripL2,
            ω 0 = ω₀ ∧ u_s 0 = 0 ∧
            (∀ T : ℝ, 0 ≤ T → IsLocalPoiseuilleSolution ν hν0 T ω₀ 0 ω u_s) ∧
            IsPoiseuilleMildEnergySolution ν hν0 ω u_s ∧
            SatisfiesShearReynoldsEnergy ν ω u_s ∧
            (∀ t : ℝ, 0 ≤ t →
              ‖projNonzeroL2 (ω t)‖ ≤ C₁ * Real.exp (-c₁ * Real.sqrt ν * t) * ‖ω₀‖) := by
  obtain ⟨ε₀, C₁, c₁, hε0, hε1, hC1, hc1, hmain⟩ := theorem_4_1
  refine ⟨ε₀, C₁, c₁, hε0, hε1, hC1, hc1, fun ν hν0 hν1 ω₀ hω₀_zero hinit ↦ ?_⟩
  have hnz_eq : projNonzeroL2 ω₀ = ω₀ := by
    have h := projZeroL2_add_projNonzeroL2 ω₀
    rwa [hω₀_zero, zero_add] at h
  have hinit0 : ‖(0 : StripL2)‖ + ‖ω₀‖ ≤
      ε₀ * (1 + Real.sqrt |Real.log ν|)⁻¹ * ν ^ ((2 : ℝ) / 3) := by
    rwa [norm_zero, zero_add]
  obtain ⟨ω, u_s, hω0, hu0, hloc, hmild, hrey, hdec⟩ :=
    hmain ν hν0 hν1 ω₀ 0 (map_zero _) memStripH1_zero
      (by rw [stripPartialY_zero, hω₀_zero, neg_zero]) hinit0
  refine ⟨ω, u_s, hω0, hu0, hloc, hmild, hrey, fun t ht ↦ ?_⟩
  simpa only [hnz_eq] using hdec t ht

/-- Genuinely non-shear, nonzero-shear global witness: for every $\nu \in (0, 1)$, there exist
explicit initial data $(\omega_0, u_{s,0})$ with non-vanishing shear and non-shear parts
satisfying the transition threshold condition and admitting a global solution with enhanced
dissipation. -/
theorem exists_nontrivial_nonShear_transitionThreshold_solution {ν : ℝ} (hν0 : 0 < ν)
    (_hν1 : ν < 1) :
    ∃ (ω₀ u_s₀ : StripL2) (ω u_s : ℝ → StripL2),
      projNonzeroL2 u_s₀ = 0 ∧ MemStripH1 u_s₀ ∧ stripPartialY u_s₀ = -projZeroL2 ω₀ ∧
      projNonzeroL2 ω₀ ≠ 0 ∧ projZeroL2 ω₀ ≠ 0 ∧ u_s₀ ≠ 0 ∧
      ‖u_s₀‖ + ‖ω₀‖ ≤ transitionThreshold transitionEps0 ν ∧
      ω 0 = ω₀ ∧ u_s 0 = u_s₀ ∧
      (∀ T : ℝ, 0 ≤ T → IsLocalPoiseuilleSolution ν hν0 T ω₀ u_s₀ ω u_s) ∧
      IsPoiseuilleMildEnergySolution ν hν0 ω u_s ∧
      SatisfiesShearReynoldsEnergy ν ω u_s ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖projNonzeroL2 (ω t)‖ ≤
          transitionConstC1 * Real.exp (-transitionConstc1 * Real.sqrt ν * t) *
            ‖projNonzeroL2 ω₀‖ := by
  let g₁ : StripL2 := embedModePosCLM 1 modeGaussian
  have hg₁_mode : projModeL2 1 g₁ = g₁ := by
    dsimp only [g₁]
    rw [projModeL2_def, ContinuousLinearMap.comp_apply,
      stripModeCLM_embedModePosCLM_pos one_ne_zero]
  have hg₁_zero : projZeroL2 g₁ = 0 := by
    rw [← hg₁_mode]; exact projZeroL2_projModeL2_of_ne_zero one_ne_zero g₁
  have hg₁_nz : projNonzeroL2 g₁ = g₁ := by
    have h := projZeroL2_add_projNonzeroL2 g₁; rwa [hg₁_zero, zero_add] at h
  have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ modeGaussian_ne_zero <| by
    have h := congrArg (stripModeCLM (1 : ℤ)) h0
    rwa [map_zero, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      stripModeCLM_embedModePosCLM_pos one_ne_zero] at h
  set c : ℝ := Real.sqrt (2 * Real.pi * Real.sqrt (Real.pi / 2))
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h1 : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    exact Real.sqrt_pos.mpr (by positivity)
  set E₀ : ℝ := transitionThreshold transitionEps0 ν
  have hE₀_pos : 0 < E₀ := transitionThreshold_pos transitionEps0_pos hν0
  set δ : ℝ := E₀ / (2 * c + ‖g₁‖ + 1)
  have hδ_pos : 0 < δ := by positivity
  let ω₀ : StripL2 := shearHeatVortL2 hν0 δ 0 + δ • g₁
  let u_s₀ : StripL2 := shearHeatVel1L2 hν0 δ 0
  have hu₀_nz : projNonzeroL2 u_s₀ = 0 := projNonzeroL2_shearHeatVel1L2 hν0 δ 0
  have hu₀_h1 : MemStripH1 u_s₀ := memStripH1_shearHeatVel1L2 hν0 δ 0
  have hωs_zero : projZeroL2 (shearHeatVortL2 hν0 δ 0) = shearHeatVortL2 hν0 δ 0 := by
    have h := projZeroL2_add_projNonzeroL2 (shearHeatVortL2 hν0 δ 0)
    rwa [projNonzeroL2_shearHeatVortL2, add_zero] at h
  have hω₀_zero : projZeroL2 ω₀ = shearHeatVortL2 hν0 δ 0 := by
    dsimp only [ω₀]; rw [map_add, map_smul, hg₁_zero, smul_zero, add_zero, hωs_zero]
  have hdy₀ : stripPartialY u_s₀ = -projZeroL2 ω₀ := by
    dsimp only [u_s₀]; rw [stripPartialY_shearHeatVel1L2_eq_neg_vort, hω₀_zero]
  have hω₀_nz : projNonzeroL2 ω₀ = δ • g₁ := by
    dsimp only [ω₀]; rw [map_add, projNonzeroL2_shearHeatVortL2, zero_add, map_smul, hg₁_nz]
  have hω₀_nz_ne : projNonzeroL2 ω₀ ≠ 0 := by
    rw [hω₀_nz]; exact smul_ne_zero hδ_pos.ne' hg₁_ne
  have hω₀_zero_ne : projZeroL2 ω₀ ≠ 0 := by
    rw [hω₀_zero]; exact norm_pos_iff.mp (norm_shearHeatVortL2_zero_pos hν0 hδ_pos.ne')
  have hu₀_ne : u_s₀ ≠ 0 := norm_pos_iff.mp (norm_shearHeatVel1L2_zero_pos hν0 hδ_pos.ne')
  have hc2 : c ^ 2 = 2 * Real.pi * Real.sqrt (Real.pi / 2) := Real.sq_sqrt (by positivity)
  have hu₀_norm : ‖u_s₀‖ = δ * c := by
    have hsq : ‖u_s₀‖ ^ 2 = (δ * c) ^ 2 := by
      dsimp only [u_s₀]; rw [norm_shearHeatVel1L2_sq, heatScale_of_nonneg ν le_rfl]
      simp only [mul_zero, add_zero, Real.one_rpow, mul_one]
      rw [mul_pow, hc2]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hωs_norm : ‖shearHeatVortL2 hν0 δ 0‖ = δ * c := by
    have hsq : ‖shearHeatVortL2 hν0 δ 0‖ ^ 2 = (δ * c) ^ 2 := by
      rw [norm_shearHeatVortL2_sq, heatScale_of_nonneg ν le_rfl]
      simp only [mul_zero, add_zero, Real.one_rpow, mul_one]
      rw [mul_pow, hc2]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hinit : ‖u_s₀‖ + ‖ω₀‖ ≤ E₀ := by
    have hω_le : ‖ω₀‖ ≤ δ * c + δ * ‖g₁‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [hωs_norm, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hden_ne : 2 * c + ‖g₁‖ + 1 ≠ 0 := by positivity
    calc ‖u_s₀‖ + ‖ω₀‖ ≤ δ * c + (δ * c + δ * ‖g₁‖) := add_le_add hu₀_norm.le hω_le
      _ = δ * (2 * c + ‖g₁‖) := by ring
      _ ≤ δ * (2 * c + ‖g₁‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ = E₀ := by dsimp only [δ]; field_simp [hden_ne]
  obtain ⟨ω, u_s, hω0, hu0, _, _, hloc, hmild, hrey, _, _, hbd⟩ :=
    exists_global_poiseuille_solution hν0 hu₀_nz hu₀_h1 hdy₀ hinit
  refine ⟨ω₀, u_s₀, ω, u_s, hu₀_nz, hu₀_h1, hdy₀, hω₀_nz_ne, hω₀_zero_ne, hu₀_ne, hinit,
    hω0, hu0, hloc, hmild, hrey, fun t ht ↦ ?_⟩
  have hω_init : ‖ω 0‖ ≤ E₀ := by rw [hω0]; linarith [norm_nonneg u_s₀]
  have hest := norm_projNonzeroL2_le_exp_of_uniform_shear hmild hω_init
    (fun τ hτ ↦ (hbd τ hτ).2.trans (transitionThreshold_le transitionEps0_pos.le hν0)) ht
  rwa [hω0] at hest

end Papers.arxiv_2108_11602
