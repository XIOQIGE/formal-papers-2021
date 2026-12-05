module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06040.PowerAux
public import Papers.arxiv_2107_06040.PowerCounterexamples
public import Papers.arxiv_2107_06040.PowerTailBounds

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Sparse Small-Signal-Weight Counterexample for v4 Theorem 5 at `α = 0.05`
(`TSA-MAIN-With-Details-With_supp.tex:332–335`)

Formal counterexample proving that under normalized simplex weights `IsCctWeights (ω n)`,
Condition (D3), `R = 1`, `min_i ω_{n, i} = c₀ / m_n` (`c₀ = 10^{-8}`), sparse nonzero signals
`|Ω_n| = m_n^{1/4}`, and standard significance level `α = 0.05`, choosing
`μ_j = a_{m_n} + b_{m_n} G_{0.05} - a_{|Ω_n|} + 2 b_{|Ω_n|}` on `Ω_n` yields
`β_CCT(n) < 1 / 4 < 1 / 2 < β_MAX(n)` eventually, refuting unconditional `β_CCT ≥ β_MAX + o(1)`
without signal-weight, threshold-slack, or detectable-signal strength hypotheses.

## Main declarations

- `Papers.arxiv_2107_06040.theorem3_small_signal_weight_sparse_counterexample`
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped Topology Matrix NNReal

private lemma sparse_max_power_gt_half {s m : ℕ} [NeZero m]
    {Ω : Finset (Fin m)} (hΩ_card : Ω.card = s)
    {u_max u_sig μ₀ α : ℝ} {μ : EuclideanSpace ℝ (Fin m)}
    (hμ_sig : ∀ j ∈ Ω, μ j = μ₀) (hu_sig_diff : u_max - μ₀ = u_sig)
    (hu_max_def : u_max = maxAbsLocation m + maxAbsScale m * gumbelUpperQuantile α)
    (hb_pos : 0 < maxAbsScale m) (hq_ge2 : 2 ≤ (s : ℝ) * gaussianQ u_sig) :
    (1 / 2 : ℝ) < (multivariateGaussian μ 1).real
      {z : EuclideanSpace ℝ (Fin m) |
        gumbelUpperQuantile α <
          (Real.sqrt (maxStatistic z) - maxAbsLocation m) / maxAbsScale m} := by
  let E_max : Set (EuclideanSpace ℝ (Fin m)) :=
    {z | gumbelUpperQuantile α <
      (Real.sqrt (maxStatistic z) - maxAbsLocation m) / maxAbsScale m}
  let E_all_le : Set (EuclideanSpace ℝ (Fin m)) := {z | ∀ j ∈ Ω, z j ≤ u_max}
  have h_sub_compl : E_all_leᶜ ⊆ E_max := by
    intro z hz
    simp only [E_all_le, mem_compl_iff, mem_ofPred_eq] at hz
    push Not at hz
    obtain ⟨j, _, hj_gt⟩ := hz
    have hj_abs : u_max < maxAbsStatistic z :=
      hj_gt.trans_le
        ((le_abs_self _).trans (Finset.le_sup' (fun k ↦ |z k|) (Finset.mem_univ j)))
    simp only [E_max, mem_ofPred_eq, sqrt_maxStatistic_eq_maxAbsStatistic, lt_div_iff₀ hb_pos,
      lt_sub_iff_add_lt']
    rw [hu_max_def] at hj_abs
    linarith [mul_comm (gumbelUpperQuantile α) (maxAbsScale m)]
  have h_meas_all : MeasurableSet E_all_le := by
    have heq : E_all_le = ⋂ j ∈ Ω, {z : EuclideanSpace ℝ (Fin m) | z j ≤ u_max} := by
      ext z; simp [E_all_le]
    rw [heq]
    exact MeasurableSet.biInter Ω.countable_toSet fun j _ ↦
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) j).continuous continuous_const).measurableSet
  let S_pi : Set (Fin m → ℝ) := Set.univ.pi fun j ↦ if j ∈ Ω then Iic u_max else Set.univ
  have h_pre_pi :
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ⁻¹' E_all_le = S_pi := by
    ext x; simp [E_all_le, S_pi]
  have h_pi_eq : (multivariateGaussian μ 1).real E_all_le = (1 - gaussianQ u_sig) ^ s := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi μ,
      measureReal_def, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable h_meas_all,
      h_pre_pi, Measure.pi_pi, ENNReal.toReal_prod]
    have h_term : ∀ j : Fin m,
        ((gaussianReal (μ j) 1) (if j ∈ Ω then Iic u_max else Set.univ)).toReal =
          if j ∈ Ω then 1 - gaussianQ u_sig else 1 := fun j ↦ by
      by_cases hj : j ∈ Ω
      · simp only [hj, ↓reduceIte]
        rw [hμ_sig j hj, ← measureReal_def, ← cdf_eq_real,
          TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ one_ne_zero,
          NNReal.coe_one, Real.sqrt_one, div_one, hu_sig_diff, gaussianQ_eq_one_sub_cdf]
        ring
      · simp only [hj, ↓reduceIte, measure_univ, ENNReal.toReal_one]
    simp_rw [h_term, Finset.prod_ite, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, one_pow, mul_one, hΩ_card]
  have hq_nn : 0 ≤ gaussianQ u_sig := gaussianQ_nonneg _
  have h1q_nn : 0 ≤ 1 - gaussianQ u_sig := by
    rw [gaussianQ_eq_one_sub_cdf]
    linarith [cdf_nonneg (gaussianReal 0 1) u_sig]
  have h_all_le_ub : (multivariateGaussian μ 1).real E_all_le < 1 / 4 := by
    rw [h_pi_eq]
    have h_pow : (1 - gaussianQ u_sig) ^ s ≤ Real.exp (-((s : ℝ) * gaussianQ u_sig)) := by
      have h1 : 1 - gaussianQ u_sig ≤ Real.exp (-gaussianQ u_sig) := by
        linarith [Real.add_one_le_exp (-gaussianQ u_sig)]
      calc (1 - gaussianQ u_sig) ^ s
          ≤ (Real.exp (-gaussianQ u_sig)) ^ s := pow_le_pow_left₀ h1q_nn h1 _
        _ = Real.exp ((-gaussianQ u_sig) * (s : ℝ)) := by rw [Real.exp_mul, Real.rpow_natCast]
        _ = Real.exp (-((s : ℝ) * gaussianQ u_sig)) := by ring_nf
    have hexp_le : Real.exp (-((s : ℝ) * gaussianQ u_sig)) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by linarith [hq_ge2])
    have hexp2_lt : Real.exp (-2 : ℝ) < 1 / 4 := by
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have h4 : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg,
        inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
      linarith
    exact (h_pow.trans hexp_le).trans_lt hexp2_lt
  have h_compl_eq : 1 - (multivariateGaussian μ 1).real E_all_le =
      (multivariateGaussian μ 1).real (E_all_leᶜ) := by
    rw [measureReal_compl h_meas_all, probReal_univ]
  have h_mono := measureReal_mono h_sub_compl (measure_ne_top (multivariateGaussian μ 1) _)
  linarith [h_all_le_ub, h_compl_eq, h_mono]

private lemma sparse_cct_power_lt_quarter {s m : ℕ} [NeZero m]
    (hs_lt_m : s < m) {Ω Ωc : Finset (Fin m)} (h_compl : Ωc = Finset.univ \ Ω)
    (hΩ_card : Ω.card = s) (hΩc_card : Ωc.card = m - s)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le1 : c₀ ≤ 1)
    {ω : Fin m → ℝ} (hω_cct : IsCctWeights ω)
    (hω_sig : ∀ j ∈ Ω, ω j = c₀ / (m : ℝ))
    (hω_null : ∀ j ∈ Ωc, ω j = (1 - c₀ * (s : ℝ) / (m : ℝ)) / ((m - s : ℕ) : ℝ))
    {α : ℝ} (hC_gt6 : 6 < cauchyUpperQuantile α)
    {u_hi u_sig_hi μ₀ : ℝ} (hu1 : 1 ≤ u_hi) (hμ₀_pos : 0 < μ₀)
    (hu_hi_diff : u_hi - μ₀ = u_sig_hi)
    {μ : EuclideanSpace ℝ (Fin m)}
    (hμ_sig : ∀ j ∈ Ω, μ j = μ₀) (hμ_null : ∀ j ∈ Ωc, μ j = 0)
    (hq_hi : (s : ℝ) * gaussianQ u_sig_hi < 1 / 50)
    (hq_lo : (s : ℝ) * (gaussianReal μ₀ 1).real (Iio (-u_hi)) < 1 / 50)
    (h_markov : (s : ℝ) * (c₀ / (m : ℝ)) *
      ((u_hi / μ₀) * Real.exp (μ₀ * u_hi - μ₀ ^ 2 / 2)) < 1 / 100)
    (h_det : (s : ℝ) * (c₀ / (m : ℝ)) * cauchyTransform (twoSidedNormalPValue 1) < 1 / 2) :
    (multivariateGaussian μ 1).real
      {z : EuclideanSpace ℝ (Fin m) |
        cauchyUpperQuantile α < cctStatistic ω (fun j ↦ twoSidedNormalPValue (z j))} < 1 / 4 := by
  have hR : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := Matrix.PosDef.one
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let h_win : ℝ → ℝ := Set.indicator {x : ℝ | 1 < |x| ∧ |x| ≤ u_hi}
    (fun x ↦ cauchyTransform (twoSidedNormalPValue x))
  obtain ⟨hint_h, h_int_ub⟩ := integral_cauchyTransform_window_le hμ₀_pos hu1
  let E_cct : Set (EuclideanSpace ℝ (Fin m)) :=
    {z | cauchyUpperQuantile α < cctStatistic ω (fun j ↦ twoSidedNormalPValue (z j))}
  let E_hi : Set (EuclideanSpace ℝ (Fin m)) := {z | ∃ j ∈ Ω, u_hi < z j}
  let E_lo : Set (EuclideanSpace ℝ (Fin m)) := {z | ∃ j ∈ Ω, z j < -u_hi}
  let E_mk : Set (EuclideanSpace ℝ (Fin m)) :=
    {z | (1 / 2 : ℝ) ≤ ∑ j ∈ Ω, (c₀ / (m : ℝ)) * h_win (z j)}
  let E_nc : Set (EuclideanSpace ℝ (Fin m)) :=
    {z | (5 : ℝ) < ∑ j ∈ Ωc, ω j * cauchyTransform (twoSidedNormalPValue (z j))}
  have h_sub_cct : E_cct ⊆ E_hi ∪ E_lo ∪ E_mk ∪ E_nc := by
    intro z hz
    by_cases hzhi : z ∈ E_hi
    · left; left; left; exact hzhi
    · by_cases hzlo : z ∈ E_lo
      · left; left; right; exact hzlo
      · by_cases hzmk : z ∈ E_mk
        · left; right; exact hzmk
        · right
          dsimp only [E_hi, E_lo, E_mk, mem_ofPred_eq] at hzhi hzlo hzmk
          push Not at hzhi hzlo hzmk
          have hz_bd : ∀ j ∈ Ω, |z j| ≤ u_hi := fun j hj ↦ abs_le.mpr ⟨hzlo j hj, hzhi j hj⟩
          have h_sig_sum_le :
              ∑ j ∈ Ω, ω j * cauchyTransform (twoSidedNormalPValue (z j)) ≤
                (s : ℝ) * (c₀ / (m : ℝ)) * cauchyTransform (twoSidedNormalPValue 1) +
                  ∑ j ∈ Ω, (c₀ / (m : ℝ)) * h_win (z j) := by
            have h_le_each : ∀ j ∈ Ω,
                ω j * cauchyTransform (twoSidedNormalPValue (z j)) ≤
                  (c₀ / (m : ℝ)) * cauchyTransform (twoSidedNormalPValue 1) +
                    (c₀ / (m : ℝ)) * h_win (z j) := fun j hj ↦ by
              rw [hω_sig j hj]
              by_cases h1 : |z j| ≤ 1
              · have hT1 := cauchyTransform_twoSidedNormalPValue_le_one_of_abs_le_one h1
                have hwin0 : h_win (z j) = 0 := by
                  dsimp only [h_win]
                  rw [Set.indicator_of_notMem
                    (by simp only [mem_ofPred_eq, not_and]; intro hlt; linarith)]
                rw [hwin0, mul_zero, add_zero]
                exact mul_le_mul_of_nonneg_left hT1 (by positivity)
              · push Not at h1
                have hmem : z j ∈ {x : ℝ | 1 < |x| ∧ |x| ≤ u_hi} := ⟨h1, hz_bd j hj⟩
                have hwin_eq : h_win (z j) = cauchyTransform (twoSidedNormalPValue (z j)) := by
                  dsimp only [h_win]; rw [Set.indicator_of_mem hmem]
                have hT1_nn : 0 ≤ cauchyTransform (twoSidedNormalPValue 1) := by
                  rw [← abs_one]
                  exact cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le (by simp)
                rw [hwin_eq]
                linarith [mul_nonneg (by positivity : 0 ≤ c₀ / (m : ℝ)) hT1_nn]
            calc ∑ j ∈ Ω, ω j * cauchyTransform (twoSidedNormalPValue (z j))
                ≤ ∑ j ∈ Ω, ((c₀ / (m : ℝ)) * cauchyTransform (twoSidedNormalPValue 1) +
                    (c₀ / (m : ℝ)) * h_win (z j)) := Finset.sum_le_sum h_le_each
              _ = ∑ _j ∈ Ω, (c₀ / (m : ℝ)) * cauchyTransform (twoSidedNormalPValue 1) +
                    ∑ j ∈ Ω, (c₀ / (m : ℝ)) * h_win (z j) := Finset.sum_add_distrib
              _ = (s : ℝ) * (c₀ / (m : ℝ)) * cauchyTransform (twoSidedNormalPValue 1) +
                    ∑ j ∈ Ω, (c₀ / (m : ℝ)) * h_win (z j) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hΩ_card]; ring
          have h_sig_lt1 :
              ∑ j ∈ Ω, ω j * cauchyTransform (twoSidedNormalPValue (z j)) < 1 := by
            linarith [h_sig_sum_le, h_det, hzmk]
          have hcct_split : cctStatistic ω (fun j ↦ twoSidedNormalPValue (z j)) =
              ∑ j ∈ Ω, ω j * cauchyTransform (twoSidedNormalPValue (z j)) +
                ∑ j ∈ Ωc, ω j * cauchyTransform (twoSidedNormalPValue (z j)) := by
            rw [cctStatistic_def]
            have hdisj : Disjoint Ω Ωc := by rw [h_compl]; exact disjoint_sdiff_self_right
            have hunion : Ω ∪ Ωc = Finset.univ := by
              rw [h_compl]; exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
            rw [← hunion, Finset.sum_union hdisj]
          dsimp only [E_cct, mem_ofPred_eq] at hz
          rw [hcct_split] at hz
          dsimp only [E_nc, mem_ofPred_eq]; linarith [hz, h_sig_lt1, hC_gt6]
  have h_union_le_gen : ∀ (S : Finset (Fin m))
      (E : Fin m → Set (EuclideanSpace ℝ (Fin m))),
      (multivariateGaussian μ 1).real (⋃ j ∈ S, E j) ≤
        ∑ j ∈ S, (multivariateGaussian μ 1).real (E j) := by
    intro S E
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s' has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      exact (measureReal_union_le (μ := multivariateGaussian μ 1) _ _).trans
        (add_le_add le_rfl ih)
  have h_union_le_Ω := h_union_le_gen Ω
  have hP_hi : (multivariateGaussian μ 1).real E_hi < 1 / 50 := by
    have heq : E_hi = ⋃ j ∈ Ω, {z : EuclideanSpace ℝ (Fin m) | u_hi < z j} := by
      ext z; simp [E_hi]
    rw [heq]
    refine (h_union_le_Ω _).trans_lt ?_
    have h_each : ∀ j ∈ Ω, (multivariateGaussian μ 1).real
        {z : EuclideanSpace ℝ (Fin m) | u_hi < z j} = gaussianQ u_sig_hi := by
      intro j hj
      have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := μ) hR.posSemidef (i := j)
      have hv : ((1 : Matrix (Fin m) (Fin m) ℝ) j j).toNNReal = 1 := by
        simp only [Matrix.one_apply_eq, Real.toNNReal_one]
      have hpre : {z : EuclideanSpace ℝ (Fin m) | u_hi < z j} =
          (fun z : EuclideanSpace ℝ (Fin m) ↦ z j) ⁻¹' Ioi u_hi := rfl
      rw [hpre, measureReal_def, hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet,
        ← measureReal_def, hμ_sig j hj, hv, ← compl_Iic, measureReal_compl measurableSet_Iic,
        probReal_univ, ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ one_ne_zero, NNReal.coe_one,
        Real.sqrt_one, div_one, hu_hi_diff, gaussianQ_eq_one_sub_cdf]
    rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul, hΩ_card]
    exact hq_hi
  have hP_lo : (multivariateGaussian μ 1).real E_lo < 1 / 50 := by
    have heq : E_lo = ⋃ j ∈ Ω, {z : EuclideanSpace ℝ (Fin m) | z j < -u_hi} := by
      ext z; simp [E_lo]
    rw [heq]
    refine (h_union_le_Ω _).trans_lt ?_
    have h_each : ∀ j ∈ Ω, (multivariateGaussian μ 1).real
        {z : EuclideanSpace ℝ (Fin m) | z j < -u_hi} =
          (gaussianReal μ₀ 1).real (Iio (-u_hi)) := by
      intro j hj
      have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := μ) hR.posSemidef (i := j)
      have hv : ((1 : Matrix (Fin m) (Fin m) ℝ) j j).toNNReal = 1 := by
        simp only [Matrix.one_apply_eq, Real.toNNReal_one]
      have hpre : {z : EuclideanSpace ℝ (Fin m) | z j < -u_hi} =
          (fun z : EuclideanSpace ℝ (Fin m) ↦ z j) ⁻¹' Iio (-u_hi) := rfl
      rw [hpre, measureReal_def, hmp.measure_preimage measurableSet_Iio.nullMeasurableSet,
        ← measureReal_def, hμ_sig j hj, hv]
    rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul, hΩ_card]
    exact hq_lo
  have h_cdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
  have hm_p : Measurable twoSidedNormalPValue := by
    have hfun : twoSidedNormalPValue = fun x : ℝ ↦ 2 * (1 - cdf (gaussianReal 0 1) |x|) :=
      funext twoSidedNormalPValue_apply
    rw [hfun]
    exact measurable_const.mul (measurable_const.sub (h_cdf_cont.comp continuous_abs).measurable)
  have hP_mk : (multivariateGaussian μ 1).real E_mk < 1 / 50 := by
    let F_sum : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun z ↦ ∑ j ∈ Ω, (c₀ / (m : ℝ)) * h_win (z j)
    have hm_h : Measurable h_win :=
      (measurable_cauchyTransform.comp hm_p).indicator
        ((measurableSet_Ioi.preimage continuous_abs.measurable).inter
          (measurableSet_Iic.preimage continuous_abs.measurable))
    have h_int_j : ∀ j ∈ Ω,
        Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ (c₀ / (m : ℝ)) * h_win (z j))
          (multivariateGaussian μ 1) ∧
        ∫ z, (c₀ / (m : ℝ)) * h_win (z j) ∂(multivariateGaussian μ 1) =
          (c₀ / (m : ℝ)) * ∫ x, h_win x ∂(gaussianReal μ₀ 1) := by
      intro j hj
      have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := μ) hR.posSemidef (i := j)
      have hv : ((1 : Matrix (Fin m) (Fin m) ℝ) j j).toNNReal = 1 := by
        simp only [Matrix.one_apply_eq, Real.toNNReal_one]
      have hmp' : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin m) ↦ z j)
          (multivariateGaussian μ 1) (gaussianReal μ₀ 1) := by
        simpa [hμ_sig j hj, hv] using hmp
      have hint_comp : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ h_win (z j))
          (multivariateGaussian μ 1) :=
        hmp'.integrable_comp_of_integrable hint_h
      refine ⟨hint_comp.const_mul _, ?_⟩
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [← hmp'.map_eq,
        MeasureTheory.integral_map hmp'.measurable.aemeasurable hm_h.aestronglyMeasurable]
    have hint_sum_aux : ∀ T : Finset (Fin m), T ⊆ Ω →
        Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ j ∈ T, (c₀ / (m : ℝ)) * h_win (z j))
          (multivariateGaussian μ 1) ∧
        ∫ z : EuclideanSpace ℝ (Fin m), (∑ j ∈ T, (c₀ / (m : ℝ)) * h_win (z j))
            ∂(multivariateGaussian μ 1) =
          ∑ j ∈ T, ∫ z : EuclideanSpace ℝ (Fin m), (c₀ / (m : ℝ)) * h_win (z j)
            ∂(multivariateGaussian μ 1) := by
      intro T hT
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        have hT' : S ⊆ Ω := (Finset.subset_insert a S).trans hT
        have ha_int := (h_int_j a (hT (Finset.mem_insert_self a S))).1
        have hS_int := (ih hT').1
        have hS_eq := (ih hT').2
        have hint' : Integrable
            (fun z : EuclideanSpace ℝ (Fin m) ↦
              (c₀ / (m : ℝ)) * h_win (z a) + ∑ j ∈ S, (c₀ / (m : ℝ)) * h_win (z j))
            (multivariateGaussian μ 1) := ha_int.add hS_int
        have heq_fn :
            (fun z : EuclideanSpace ℝ (Fin m) ↦
              ∑ j ∈ insert a S, (c₀ / (m : ℝ)) * h_win (z j)) =
            (fun z : EuclideanSpace ℝ (Fin m) ↦
              (c₀ / (m : ℝ)) * h_win (z a) + ∑ j ∈ S, (c₀ / (m : ℝ)) * h_win (z j)) := by
          ext z; exact Finset.sum_insert ha
        refine ⟨heq_fn ▸ hint', ?_⟩
        rw [heq_fn]
        have hadd := integral_add ha_int hS_int
        simpa only [Finset.sum_insert ha, hS_eq] using hadd
    have hint_F : Integrable F_sum (multivariateGaussian μ 1) :=
      (hint_sum_aux Ω Subset.rfl).1
    have hF_nn : 0 ≤ᵐ[multivariateGaussian μ 1] F_sum := ae_of_all _ fun z ↦ by
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) ?_
      by_cases hx : z j ∈ {x : ℝ | 1 < |x| ∧ |x| ≤ u_hi}
      · dsimp only [h_win]; rw [Set.indicator_of_mem hx]
        exact cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le hx.1.le
      · dsimp only [h_win]; rw [Set.indicator_of_notMem hx]
    have h_markov_ineq :=
      MeasureTheory.mul_meas_ge_le_integral_of_nonneg hF_nn hint_F (1 / 2 : ℝ)
    have h_int_F : ∫ z, F_sum z ∂(multivariateGaussian μ 1) =
        (s : ℝ) * (c₀ / (m : ℝ)) * ∫ x, h_win x ∂(gaussianReal μ₀ 1) := by
      dsimp only [F_sum]
      rw [(hint_sum_aux Ω Subset.rfl).2,
        Finset.sum_congr rfl fun j hj ↦ (h_int_j j hj).2,
        Finset.sum_const, nsmul_eq_mul, hΩ_card, mul_assoc]
    have h_rhs_lt : ∫ z, F_sum z ∂(multivariateGaussian μ 1) < 1 / 100 := by
      rw [h_int_F]
      have hmul_le : (s : ℝ) * (c₀ / (m : ℝ)) * ∫ x, h_win x ∂(gaussianReal μ₀ 1) ≤
          (s : ℝ) * (c₀ / (m : ℝ)) *
            ((u_hi / μ₀) * Real.exp (μ₀ * u_hi - μ₀ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left h_int_ub (by positivity)
      exact hmul_le.trans_lt h_markov
    change (1 / 2 : ℝ) * (multivariateGaussian μ 1).real E_mk ≤
      ∫ z, F_sum z ∂(multivariateGaussian μ 1) at h_markov_ineq
    linarith [h_markov_ineq, h_rhs_lt]
  have hP_nc : (multivariateGaussian μ 1).real E_nc < 1 / 15 := by
    let W : ℝ := ∑ j ∈ Ωc, ω j
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ hω_cct.1 j
    have hW_le1 : W ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hω_cct.1 j).trans_eq hω_cct.2
    have hW_eq : W = 1 - c₀ * (s : ℝ) / (m : ℝ) := by
      have hms_pos : (0 : ℝ) < ((m - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - s)
      dsimp only [W]
      rw [Finset.sum_congr rfl fun j hj ↦ hω_null j hj, Finset.sum_const, nsmul_eq_mul,
        hΩc_card, mul_div_cancel₀ _ hms_pos.ne']
    have hW_pos : 0 < W := by
      rw [hW_eq]
      have h1 : c₀ * (s : ℝ) / (m : ℝ) < 1 := by
        rw [div_lt_one hm_pos]
        have hlt_real : (s : ℝ) < m := by exact_mod_cast hs_lt_m
        nlinarith [Nat.cast_nonneg (α := ℝ) s]
      linarith
    let σ : ℝ≥0 := ⟨W, hW_nn⟩
    have hσ_le1 : (σ : ℝ) ≤ 1 := by change W ≤ 1; exact hW_le1
    have hσ_pos : 0 < (σ : ℝ) := by change 0 < W; exact hW_pos
    have hlaw : HasLaw (fun z : EuclideanSpace ℝ (Fin m) ↦
        ∑ j ∈ Ωc, ω j * cauchyTransform (twoSidedNormalPValue (z j)))
        (cauchyMeasure 0 σ) (multivariateGaussian μ 1) :=
      hasLaw_sum_cauchyTransform_null_indep (μ := μ) (S := Ωc) hμ_null
        (fun j _ ↦ hω_cct.1 j)
    have hm_sum : Measurable (fun z : EuclideanSpace ℝ (Fin m) ↦
        ∑ j ∈ Ωc, ω j * cauchyTransform (twoSidedNormalPValue (z j))) :=
      Finset.measurable_sum Ωc fun j _ ↦ measurable_const.mul
        ((measurable_cauchyTransform.comp hm_p).comp (PiLp.continuous_apply 2 _ j).measurable)
    have hpre : E_nc = (fun z : EuclideanSpace ℝ (Fin m) ↦
        ∑ j ∈ Ωc, ω j * cauchyTransform (twoSidedNormalPValue (z j))) ⁻¹' Ioi 5 := rfl
    have : IsProbabilityMeasure (cauchyMeasure 0 σ) :=
      ProbabilityTheory.instIsProbabilityMeasure_cauchyMeasure _ _
    have hW_ne0 : σ ≠ 0 := fun h ↦ hσ_pos.ne' (congrArg Subtype.val h)
    have hcdf_eq := TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero (0 : ℝ) hW_ne0 5
    simp only [sub_zero] at hcdf_eq
    have h_tail_lt : stdCauchyTail (5 / (σ : ℝ)) < 1 / 15 := by
      have h1 := stdCauchyTail_lt_inv_pi_mul (div_pos (by norm_num : (0 : ℝ) < 5) hσ_pos)
      have h2 : 1 / (π * (5 / (σ : ℝ))) = (σ : ℝ) / (5 * π) := by
        field_simp [pi_ne_zero, hσ_pos.ne']
      have h3 : (σ : ℝ) / (5 * π) ≤ 1 / (5 * π) :=
        div_le_div_of_nonneg_right hσ_le1 (by positivity)
      have h4 : 1 / (5 * π) < 1 / 15 :=
        div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith [Real.pi_gt_three])
      linarith [h1, h2, h3, h4]
    have h_prob_eq : (multivariateGaussian μ 1).real E_nc = stdCauchyTail (5 / (σ : ℝ)) := by
      rw [hpre, ← map_measureReal_apply hm_sum measurableSet_Ioi,
        hlaw.map_eq, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
        ← cdf_eq_real, hcdf_eq, stdCauchyTail_def]
      ring
    rw [h_prob_eq]
    exact h_tail_lt
  have h_p_cct_le : (multivariateGaussian μ 1).real E_cct ≤
      (multivariateGaussian μ 1).real E_hi + (multivariateGaussian μ 1).real E_lo +
      (multivariateGaussian μ 1).real E_mk + (multivariateGaussian μ 1).real E_nc := by
    have h1 := (measureReal_mono h_sub_cct
      (measure_ne_top (multivariateGaussian μ 1) _)).trans
      (measureReal_union_le (μ := multivariateGaussian μ 1) _ E_nc)
    have h2 := measureReal_union_le (E_hi ∪ E_lo) E_mk (μ := multivariateGaussian μ 1)
    have h3 := measureReal_union_le E_hi E_lo (μ := multivariateGaussian μ 1)
    exact h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
  change (multivariateGaussian μ 1).real E_cct < 1 / 4
  have hsum_lt : (multivariateGaussian μ 1).real E_hi + (multivariateGaussian μ 1).real E_lo +
      (multivariateGaussian μ 1).real E_mk + (multivariateGaussian μ 1).real E_nc < 1 / 4 :=
    calc (multivariateGaussian μ 1).real E_hi + (multivariateGaussian μ 1).real E_lo +
        (multivariateGaussian μ 1).real E_mk + (multivariateGaussian μ 1).real E_nc
      < 1 / 50 + 1 / 50 + 1 / 50 + 1 / 15 :=
        add_lt_add (add_lt_add (add_lt_add hP_hi hP_lo) hP_mk) hP_nc
    _ < 1 / 4 := by norm_num
  exact h_p_cct_le.trans_lt hsum_lt

/-- **Sparse small-signal-weight counterexample to v4 Theorem 5 at `α = 0.05`
(`TSA-MAIN-With-Details-With_supp.tex:332–335`)**: with `s_n = n + 100`, `m_n = s_n^4`, `R_n =
I`, `(D3)`, normalized
weights `IsCctWeights (ω n)` satisfying `min_i ω_{n, i} = c₀ / m_n` (`c₀ = 10^{-8}`), sparse
nonzero signals `Ω_n` of exact size `|Ω_n| = s_n = m_n^{1/4}`
(`μ_j = a_{m_n} + b_{m_n} G_{0.05} - a_{s_n} + 2 b_{s_n}` on `Ω_n`), we have eventually
`β_CCT(n) < 1 / 4` and `1 / 2 < β_MAX(n)`, so `β_CCT ≥ β_MAX + o(1)` fails. -/
theorem theorem3_small_signal_weight_sparse_counterexample :
    let s : ℕ → ℕ := fun n ↦ n + 100
    let m : ℕ → ℕ := fun n ↦ (s n) ^ 4
    let R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun _ ↦ 1
    let Ω : ∀ n, Finset (Fin (m n)) :=
      fun n ↦ Finset.univ.filter fun j ↦ (j : ℕ) < s n
    let Ωc : ∀ n, Finset (Fin (m n)) := fun n ↦ Finset.univ \ Ω n
    let c₀ : ℝ := (1 : ℝ) / 100000000
    let ω : ∀ n, Fin (m n) → ℝ := fun n j ↦
      if j ∈ Ω n then c₀ / (m n : ℝ)
      else (1 - c₀ * (s n : ℝ) / (m n : ℝ)) / ((m n - s n : ℕ) : ℝ)
    let α : ℝ := 1 / 20
    let u_max : ℕ → ℝ := fun n ↦ maxAbsLocation (m n) + maxAbsScale (m n) * gumbelUpperQuantile α
    let μ₀ : ℕ → ℝ := fun n ↦ u_max n - maxAbsLocation (s n) + 2 * maxAbsScale (s n)
    let μ : ∀ n, EuclideanSpace ℝ (Fin (m n)) :=
      fun n ↦ WithLp.toLp 2 fun j ↦ if j ∈ Ω n then μ₀ n else 0
    (0 < c₀) ∧
      (∀ n, (R n).PosDef) ∧
      (∀ n i, R n i i = 1) ∧
      SatisfiesCondD3 m R ∧
      (∀ n, IsCctWeights (ω n)) ∧
      (∀ n i, c₀ / (m n : ℝ) ≤ ω n i) ∧
      (∀ n, ∃ i, ω n i = c₀ / (m n : ℝ)) ∧
      (∀ n, ((Ω n).card : ℝ) = (m n : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∀ n, ∀ j ∈ Ωc n, μ n j = 0) ∧
      (∀ᶠ n in atTop,
        (multivariateGaussian (μ n) (R n)).real
            {z : EuclideanSpace ℝ (Fin (m n)) |
              cauchyUpperQuantile α <
                cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))} < 1 / 4 ∧
          (1 / 2 : ℝ) < (multivariateGaussian (μ n) (R n)).real
            {z : EuclideanSpace ℝ (Fin (m n)) |
              gumbelUpperQuantile α <
                (Real.sqrt (maxStatistic z) - maxAbsLocation (m n)) / maxAbsScale (m n)}) ∧
      ¬ (∀ ε > 0, ∀ᶠ n in atTop,
        (multivariateGaussian (μ n) (R n)).real
            {z : EuclideanSpace ℝ (Fin (m n)) |
              gumbelUpperQuantile α <
                (Real.sqrt (maxStatistic z) - maxAbsLocation (m n)) / maxAbsScale (m n)} ≤
          (multivariateGaussian (μ n) (R n)).real
            {z : EuclideanSpace ℝ (Fin (m n)) |
              cauchyUpperQuantile α <
                cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))} + ε) := by
  intro s m R Ω Ωc c₀ ω α u_max μ₀ μ
  have : ∀ n, NeZero (m n) := fun n ↦ ⟨by dsimp only [m, s]; positivity⟩
  have : ∀ n, NeZero (s n) := fun n ↦ ⟨by dsimp only [s]; omega⟩
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; norm_num
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp only [α]; norm_num, by dsimp only [α]; norm_num⟩
  have hs_lt_m : ∀ n, s n < m n := fun n ↦ by
    have h1 : 100 ≤ s n := by dsimp only [s]; omega
    have hsq : s n < s n * s n := by nlinarith
    have h4 : s n * s n ≤ (s n * s n) * (s n * s n) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    dsimp only [m]
    rw [show s n ^ 4 = (s n * s n) * (s n * s n) by ring]
    omega
  have hΩ_card : ∀ n, (Ω n).card = s n := fun n ↦ by
    let e : Fin (s n) ↪ Fin (m n) :=
      ⟨fun k ↦ ⟨k.1, k.2.trans (hs_lt_m n)⟩, fun a b h ↦ by ext; simpa using Fin.ext_iff.mp h⟩
    have hset : Ω n = Finset.univ.map e := by
      ext j
      simp only [Ω, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hΩc_card : ∀ n, (Ωc n).card = m n - s n := fun n ↦ by
    simp only [Ωc, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      hΩ_card n]
  have hω_lo : ∀ n i, c₀ / (m n : ℝ) ≤ ω n i := fun n i ↦ by
    dsimp only [ω]
    by_cases hi : i ∈ Ω n
    · simp only [hi, ↓reduceIte, le_rfl]
    · simp only [hi, ↓reduceIte]
      have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr (NeZero.pos (m n))
      have hms_pos : (0 : ℝ) < ((m n - s n : ℕ) : ℝ) := by
        have hlt := hs_lt_m n; exact_mod_cast (by omega : 0 < m n - s n)
      have hms_eq : ((m n - s n : ℕ) : ℝ) = (m n : ℝ) - (s n : ℝ) := by
        have hlt := hs_lt_m n; exact Nat.cast_sub hlt.le
      rw [le_div_iff₀ hms_pos, hms_eq, div_mul_eq_mul_div, div_le_iff₀ hm_pos, sub_mul,
        div_mul_cancel₀ _ hm_pos.ne']
      have hs_nn : (0 : ℝ) ≤ s n := Nat.cast_nonneg _
      have hc₀_le1 : c₀ ≤ 1 := by dsimp only [c₀]; norm_num
      nlinarith
  have hω_cct : ∀ n, IsCctWeights (ω n) := fun n ↦ by
    refine ⟨fun i ↦ (by positivity : 0 ≤ c₀ / (m n : ℝ)).trans (hω_lo n i), ?_⟩
    have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr (NeZero.pos (m n))
    have hms_pos : (0 : ℝ) < ((m n - s n : ℕ) : ℝ) := by
      have hlt := hs_lt_m n; exact_mod_cast (by omega : 0 < m n - s n)
    have hdisj : Disjoint (Ω n) (Ωc n) := disjoint_sdiff_self_right
    have hunion : Ω n ∪ Ωc n = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ Ω n, ω n j = c₀ * (s n : ℝ) / (m n : ℝ) := by
      have heq : ∑ j ∈ Ω n, ω n j = ∑ _j ∈ Ω n, c₀ / (m n : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          change (if j ∈ Ω n then c₀ / (m n : ℝ) else _) = _
          simp only [hj, ↓reduceIte]
      rw [heq, Finset.sum_const, nsmul_eq_mul, hΩ_card n]; ring
    have h2 : ∑ j ∈ Ωc n, ω n j = 1 - c₀ * (s n : ℝ) / (m n : ℝ) := by
      have heq : ∑ j ∈ Ωc n, ω n j =
          ∑ _j ∈ Ωc n, (1 - c₀ * (s n : ℝ) / (m n : ℝ)) / ((m n - s n : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hmem : j ∉ Ω n := (Finset.mem_sdiff.mp hj).2
          change (if j ∈ Ω n then _ else _) = _
          simp only [hmem, ↓reduceIte]
      rw [heq, Finset.sum_const, nsmul_eq_mul, hΩc_card n, mul_div_cancel₀ _ hms_pos.ne']
    rw [h1, h2]; ring
  have hω_att : ∀ n, ∃ i, ω n i = c₀ / (m n : ℝ) := fun n ↦ by
    have h0 : ⟨0, NeZero.pos (m n)⟩ ∈ Ω n := by
      simp only [Ω, Finset.mem_filter, Finset.mem_univ, true_and, s]; omega
    exact ⟨⟨0, NeZero.pos (m n)⟩, by dsimp only [ω]; simp only [h0, ↓reduceIte]⟩
  have hD3 : SatisfiesCondD3 m R := by
    have h0 := satisfiesCondD3_ar1CorrelationMatrix (ρ := 0) (by norm_num) m
    have har1 : ∀ (n : ℕ) (i j : Fin (m n)),
        ar1CorrelationMatrix (m n) 0 i j = (0 : ℝ) ^ ((i : ℤ) - (j : ℤ)).natAbs :=
      fun _ _ _ ↦ rfl
    have h_eq : (fun n ↦ ar1CorrelationMatrix (m n) 0) = R := by
      ext n i j
      rw [har1]
      by_cases hij : i = j
      · subst hij; simp [R]
      · have hpos : 0 < ((i : ℤ) - (j : ℤ)).natAbs :=
          Int.natAbs_pos.mpr (by intro h; apply hij; ext; omega)
        simp [R, hij, zero_pow hpos.ne']
    rwa [h_eq] at h0
  have hΩ_rpow : ∀ n, ((Ω n).card : ℝ) = (m n : ℝ) ^ (1 / 4 : ℝ) := fun n ↦ by
    rw [hΩ_card n]
    have hpow : (m n : ℝ) = (s n : ℝ) ^ (4 : ℕ) := by dsimp only [m]; push_cast; rfl
    rw [hpow, ← Real.rpow_natCast (s n : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hs_top : Tendsto s atTop atTop := Filter.tendsto_add_atTop_nat 100
  have hm_top : Tendsto m atTop atTop := (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hs_top
  have hs_real : Tendsto (fun n ↦ (s n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs_top
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm_top
  have hLs_top : Tendsto (fun n ↦ Real.log (s n)) atTop atTop := Real.tendsto_log_atTop.comp hs_real
  have hLm_top : Tendsto (fun n ↦ Real.log (m n)) atTop atTop := Real.tendsto_log_atTop.comp hm_real
  have hs_ge3 : ∀ᶠ n in atTop, 3 ≤ s n := hs_top.eventually (eventually_ge_atTop 3)
  have h_log_m_eq : ∀ n, Real.log (m n) = 4 * Real.log (s n) := fun n ↦ by
    dsimp only [m]; rw [Nat.cast_pow, Real.log_pow]; norm_num
  have h_scale_eq : ∀ n, maxAbsScale (m n) = maxAbsScale (s n) / 2 := fun n ↦ by
    rw [maxAbsScale_def, maxAbsScale_def, h_log_m_eq n,
      show 2 * (4 * Real.log (s n)) = 4 * (2 * Real.log (s n)) by ring,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  let u_sig : ℕ → ℝ := fun n ↦ maxAbsLocation (s n) - 2 * maxAbsScale (s n)
  let u_sig_hi : ℕ → ℝ := fun n ↦ maxAbsLocation (s n) + 4 * maxAbsScale (s n)
  let u_hi : ℕ → ℝ := fun n ↦ u_max n + 12 * maxAbsScale (m n)
  have hu_sig_diff : ∀ n, u_max n - μ₀ n = u_sig n := fun n ↦ by
    dsimp only [μ₀, u_sig]; ring
  have hu_hi_diff : ∀ n, u_hi n - μ₀ n = u_sig_hi n := fun n ↦ by
    dsimp only [u_hi, μ₀, u_sig_hi]; rw [h_scale_eq n]; ring
  have h_sig_q_ge2 : ∀ᶠ n in atTop, 2 ≤ (s n : ℝ) * gaussianQ (u_sig n) := by
    obtain ⟨h_rat, h_pdf⟩ := tendsto_shifted_location_ratio_and_pdf hs_top 4
    have h_u_eq : (fun n ↦ maxAbsLocation (s n) - (4 / 2 : ℝ) * maxAbsScale (s n)) = u_sig := by
      ext n; dsimp only [u_sig]; ring
    rw [h_u_eq] at h_rat h_pdf
    have h_u_top : Tendsto u_sig atTop atTop := by
      have h1 := Filter.Tendsto.pos_mul_atTop zero_lt_one h_rat
        (Real.tendsto_sqrt_atTop.comp (hLs_top.const_mul_atTop zero_lt_two))
      refine h1.congr' ?_
      filter_upwards [hs_ge3] with n hn3
      have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
      have hLs : 0 < Real.log (s n) := Real.log_pos hs1
      have hs2L : Real.sqrt (2 * Real.log (s n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      exact div_mul_cancel₀ _ hs2L
    have h_fac : Tendsto (fun n ↦ (u_sig n * Real.sqrt (2 * Real.log (s n))) / ((u_sig n) ^ 2 + 1))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun n ↦ (u_sig n / Real.sqrt (2 * Real.log (s n))) /
          ((u_sig n / Real.sqrt (2 * Real.log (s n))) ^ 2 + 1 / (2 * Real.log (s n))))
          atTop (𝓝 (1 / (1 ^ 2 + 0))) :=
        h_rat.div ((h_rat.pow 2).add (tendsto_const_nhds.div_atTop
          (hLs_top.const_mul_atTop zero_lt_two))) (by norm_num)
      rw [one_pow, add_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [hs_ge3] with n hn3
      have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
      have hLs : 0 < Real.log (s n) := Real.log_pos hs1
      have hsq : Real.sqrt (2 * Real.log (s n)) ^ 2 = 2 * Real.log (s n) :=
        Real.sq_sqrt (by positivity)
      have hs2L : Real.sqrt (2 * Real.log (s n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs2L, hLs.ne']; rw [hsq]; ring
    have h_prod_lim : Tendsto (fun n ↦
        (u_sig n * Real.sqrt (2 * Real.log (s n)) / ((u_sig n) ^ 2 + 1)) *
        ((s n : ℝ) * gaussianPDFReal 0 1 (u_sig n) / Real.sqrt (2 * Real.log (s n))))
        atTop (𝓝 (1 * (Real.exp (4 / 2) / 2))) := h_fac.mul h_pdf
    have h_lim_gt2 : 2 < 1 * (Real.exp (4 / 2) / 2) := by
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hexp2 : Real.exp (4 / 2 : ℝ) = Real.exp 1 ^ 2 := by
        rw [show (4 / 2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
      rw [one_mul, hexp2]; nlinarith
    filter_upwards [hs_ge3, h_u_top.eventually (eventually_gt_atTop (0 : ℝ)),
      h_prod_lim.eventually (Ioi_mem_nhds h_lim_gt2)] with n hn3 hu_pos hgt2
    have h_mills := div_add_one_lt_millsRatio (u_sig n)
    have hq_lb : (u_sig n / ((u_sig n) ^ 2 + 1)) * gaussianPDFReal 0 1 (u_sig n) <
        gaussianQ (u_sig n) := by
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
      exact mul_lt_mul_of_pos_right h_mills (gaussianPDFReal_pos 0 1 _ one_ne_zero)
    have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
    have hLs : 0 < Real.log (s n) := Real.log_pos hs1
    have hs2L : Real.sqrt (2 * Real.log (s n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h_eq : (u_sig n * Real.sqrt (2 * Real.log (s n)) / ((u_sig n) ^ 2 + 1)) *
        ((s n : ℝ) * gaussianPDFReal 0 1 (u_sig n) / Real.sqrt (2 * Real.log (s n))) =
        (s n : ℝ) * ((u_sig n / ((u_sig n) ^ 2 + 1)) * gaussianPDFReal 0 1 (u_sig n)) := by
      field_simp [hs2L]
    rw [h_eq] at hgt2
    exact (hgt2.trans (mul_lt_mul_of_pos_left hq_lb (by positivity))).le
  have h_sig_hi_q_lt : ∀ᶠ n in atTop, (s n : ℝ) * gaussianQ (u_sig_hi n) < 1 / 50 := by
    obtain ⟨h_rat, h_pdf⟩ := tendsto_shifted_location_ratio_and_pdf hs_top (-8)
    have h_u_eq :
        (fun n ↦ maxAbsLocation (s n) - (-8 / 2 : ℝ) * maxAbsScale (s n)) = u_sig_hi := by
      ext n; dsimp only [u_sig_hi]; ring
    rw [h_u_eq] at h_rat h_pdf
    have h_inv_rat :
        Tendsto (fun n ↦ Real.sqrt (2 * Real.log (s n)) / u_sig_hi n) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div h_rat one_ne_zero
      rw [div_one] at h1
      refine h1.congr' ?_
      filter_upwards [hs_ge3, h_rat.eventually (Ioi_mem_nhds zero_lt_one)] with n hn3 hr
      have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
      have hLs : 0 < Real.log (s n) := Real.log_pos hs1
      have hs2L : Real.sqrt (2 * Real.log (s n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp only [Pi.div_apply]; exact one_div_div _ _
    have h_prod_lim : Tendsto (fun n ↦
        (Real.sqrt (2 * Real.log (s n)) / u_sig_hi n) *
        ((s n : ℝ) * gaussianPDFReal 0 1 (u_sig_hi n) / Real.sqrt (2 * Real.log (s n))))
        atTop (𝓝 (1 * (Real.exp (-8 / 2) / 2))) := h_inv_rat.mul h_pdf
    have h_lim_lt : 1 * (Real.exp (-8 / 2 : ℝ) / 2) < 1 / 50 := by
      have he_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hexp4 : (50 : ℝ) < Real.exp 4 := by
        rw [show (4 : ℝ) = 1 * ((4 : ℕ) : ℝ) by norm_num, Real.exp_mul, Real.rpow_natCast]
        have h4 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by gcongr
        nlinarith [show (50 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
      have h_e_neg4 : Real.exp (-8 / 2 : ℝ) < 1 / 50 := by
        rw [show (-8 / 2 : ℝ) = -4 by norm_num, Real.exp_neg,
          inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
        linarith
      linarith
    filter_upwards [hs_ge3, h_rat.eventually (Ioi_mem_nhds zero_lt_one),
      h_prod_lim.eventually (Iio_mem_nhds h_lim_lt)] with n hn3 hrat_pos hlt
    have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
    have hLs : 0 < Real.log (s n) := Real.log_pos hs1
    have hs2L_pos : 0 < Real.sqrt (2 * Real.log (s n)) := Real.sqrt_pos.mpr (by positivity)
    have hu_pos : 0 < u_sig_hi n := by
      have := mul_pos hrat_pos hs2L_pos
      rwa [div_mul_cancel₀ _ hs2L_pos.ne'] at this
    have hq_ub : gaussianQ (u_sig_hi n) < (u_sig_hi n)⁻¹ * gaussianPDFReal 0 1 (u_sig_hi n) := by
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
      exact mul_lt_mul_of_pos_right (millsRatio_lt_inv hu_pos)
        (gaussianPDFReal_pos 0 1 _ one_ne_zero)
    have h_eq : (Real.sqrt (2 * Real.log (s n)) / u_sig_hi n) *
        ((s n : ℝ) * gaussianPDFReal 0 1 (u_sig_hi n) / Real.sqrt (2 * Real.log (s n))) =
        (s n : ℝ) * ((u_sig_hi n)⁻¹ * gaussianPDFReal 0 1 (u_sig_hi n)) := by
      field_simp [hs2L_pos.ne', hu_pos.ne']
    rw [h_eq] at hlt
    exact (mul_lt_mul_of_pos_left hq_ub (by positivity)).trans hlt
  have h1920_lb : (1 / 20 : ℝ) ≤ -Real.log (19 / 20) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 19 / 20)]
  have hG_pos : 0 < gumbelUpperQuantile α := by
    rw [gumbelUpperQuantile_eq_neg_log_neg_log hα]
    have h19 : (1 - α : ℝ) = 19 / 20 := by dsimp only [α]; norm_num
    rw [h19]
    have h_bnd := Real.abs_log_sub_add_sum_range_le (x := (1 / 20 : ℝ)) (by norm_num) 1
    have hsum : (∑ i ∈ Finset.range 1, (1 / 20 : ℝ) ^ (i + 1) / (i + 1)) = 1 / 20 := by simp
    rw [show 1 - (1 / 20 : ℝ) = 19 / 20 by norm_num, hsum] at h_bnd
    have herr : |(1 / 20 : ℝ)| ^ (1 + 1) / (1 - |(1 / 20 : ℝ)|) = 1 / 380 := by norm_num
    rw [herr] at h_bnd
    have h_le : -Real.log (19 / 20) ≤ 1 / 20 + 1 / 380 := by
      linarith [(abs_le.mp h_bnd).1]
    have h_pos : 0 < -Real.log (19 / 20) := by linarith
    have h_lt1 : -Real.log (19 / 20) < 1 := by linarith
    exact neg_pos.mpr (Real.log_neg h_pos h_lt1)
  have hu_hi_ge1 : ∀ᶠ n in atTop, 1 ≤ u_hi n := by
    obtain ⟨h_rat_m, _⟩ :=
      tendsto_shifted_location_ratio_and_pdf hm_top (-2 * (gumbelUpperQuantile α + 12))
    have h_u_eq : (fun n ↦ maxAbsLocation (m n) -
        (-2 * (gumbelUpperQuantile α + 12) / 2) * maxAbsScale (m n)) = u_hi := by
      ext n; dsimp only [u_hi, u_max]; ring
    rw [h_u_eq] at h_rat_m
    have h_top : Tendsto u_hi atTop atTop := by
      have h1 := Filter.Tendsto.pos_mul_atTop zero_lt_one h_rat_m
        (Real.tendsto_sqrt_atTop.comp (hLm_top.const_mul_atTop zero_lt_two))
      refine h1.congr' ?_
      filter_upwards [hm_top.eventually (eventually_ge_atTop 3)] with n hn3
      have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
      have hLm : 0 < Real.log (m n) := Real.log_pos hm1
      have hm2L : Real.sqrt (2 * Real.log (m n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      exact div_mul_cancel₀ _ hm2L
    exact h_top.eventually (eventually_ge_atTop 1)
  have hμ₀_ratio : Tendsto (fun n ↦ μ₀ n / Real.sqrt (2 * Real.log (m n))) atTop (𝓝 (1 / 2)) := by
    obtain ⟨h_rm, _⟩ := tendsto_shifted_location_ratio_and_pdf hm_top (-2 * gumbelUpperQuantile α)
    obtain ⟨h_rs, _⟩ := tendsto_shifted_location_ratio_and_pdf hs_top 4
    have hm_eq : (fun n ↦ maxAbsLocation (m n) -
        (-2 * gumbelUpperQuantile α / 2) * maxAbsScale (m n)) = u_max := by
      ext n; dsimp only [u_max]; ring
    have hs_eq : (fun n ↦ maxAbsLocation (s n) - (4 / 2 : ℝ) * maxAbsScale (s n)) =
        fun n ↦ maxAbsLocation (s n) - 2 * maxAbsScale (s n) := by
      ext n; ring
    rw [hm_eq] at h_rm; rw [hs_eq] at h_rs
    have h1 := h_rm.sub (h_rs.div_const 2)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [hs_ge3] with n hn3
    have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
    have hLs : 0 < Real.log (s n) := Real.log_pos hs1
    have h_rt_eq : Real.sqrt (2 * Real.log (m n)) = 2 * Real.sqrt (2 * Real.log (s n)) := by
      rw [h_log_m_eq n, show 2 * (4 * Real.log (s n)) = 4 * (2 * Real.log (s n)) by ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [μ₀]; rw [h_rt_eq]; ring
  have hμ₀_pos : ∀ᶠ n in atTop, 0 < μ₀ n := by
    filter_upwards [hs_ge3,
      hμ₀_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))] with n hn3 hr
    have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
    have hLs : 0 < Real.log (s n) := Real.log_pos hs1
    have hm2L_pos : 0 < Real.sqrt (2 * Real.log (m n)) := by
      rw [h_log_m_eq n]; positivity
    have := mul_pos ((by norm_num : (0 : ℝ) < 1 / 4).trans hr) hm2L_pos
    rwa [div_mul_cancel₀ _ hm2L_pos.ne'] at this
  have h_lo_q_lt : ∀ᶠ n in atTop,
      (s n : ℝ) * (gaussianReal (μ₀ n) 1).real (Iio (-u_hi n)) < 1 / 50 := by
    have hu_hi_ratio : Tendsto (fun n ↦ u_hi n / Real.sqrt (2 * Real.log (m n))) atTop (𝓝 1) := by
      obtain ⟨h_rm, _⟩ := tendsto_shifted_location_ratio_and_pdf hm_top
        (-2 * (gumbelUpperQuantile α + 12))
      have hm_eq : (fun n ↦ maxAbsLocation (m n) -
          (-2 * (gumbelUpperQuantile α + 12) / 2) * maxAbsScale (m n)) = u_hi := by
        ext n; dsimp only [u_hi, u_max]; ring
      rwa [hm_eq] at h_rm
    have h_sum_ratio : Tendsto (fun n ↦ (μ₀ n + u_hi n) / Real.sqrt (2 * Real.log (m n)))
        atTop (𝓝 (3 / 2)) := by
      have h1 := hμ₀_ratio.add hu_hi_ratio
      rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h1
      refine h1.congr fun n ↦ by ring
    have h_s_div_m : Tendsto (fun n ↦ (s n : ℝ) / (m n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ((s n : ℝ) ^ 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hs_real)
      refine h1.congr' ?_
      filter_upwards [hs_ge3] with n hn3
      have hs_pos : (0 : ℝ) < s n := by positivity
      dsimp only [m]; push_cast; field_simp [hs_pos.ne']
    filter_upwards [hs_ge3, h_sum_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)),
      h_s_div_m.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 50))] with n hn3 hgt1 hsdiv
    have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
    have hLs : 0 < Real.log (s n) := Real.log_pos hs1
    have hLm : 0 < Real.log (m n) := by rw [h_log_m_eq n]; positivity
    have hm2L_pos : 0 < Real.sqrt (2 * Real.log (m n)) := Real.sqrt_pos.mpr (by positivity)
    have hm_pos : (0 : ℝ) < m n := by dsimp only [m]; positivity
    have h_arg_ge : Real.sqrt (2 * Real.log (m n)) ≤ μ₀ n + u_hi n := by
      have := mul_le_mul_of_nonneg_right hgt1.le hm2L_pos.le
      rwa [div_mul_cancel₀ _ hm2L_pos.ne', one_mul] at this
    have h_real_eq : (gaussianReal (μ₀ n) 1).real (Iio (-u_hi n)) =
        gaussianQ (μ₀ n + u_hi n) := by
      have hns : NullSingletonClass (gaussianReal (μ₀ n) 1) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
      rw [measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal (μ₀ n) 1)), ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ one_ne_zero, NNReal.coe_one,
        Real.sqrt_one, div_one, gaussianQ_eq_cdf_neg]
      congr 1; ring
    have hq_le : gaussianQ (μ₀ n + u_hi n) ≤ gaussianQ (Real.sqrt (2 * Real.log (m n))) := by
      rw [gaussianQ_eq_one_sub_cdf, gaussianQ_eq_one_sub_cdf]
      linarith [(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone h_arg_ge]
    have hq_ub : gaussianQ (Real.sqrt (2 * Real.log (m n))) < 1 / (2 * (m n : ℝ)) := by
      have h1 := gaussianQ_lt_half_mul_exp_neg_sq_div_two hm2L_pos
      have hsq : Real.sqrt (2 * Real.log (m n)) ^ 2 = 2 * Real.log (m n) :=
        Real.sq_sqrt (by positivity)
      rw [hsq, show -(2 * Real.log (m n)) / 2 = -Real.log (m n) by ring, Real.exp_neg,
        Real.exp_log hm_pos] at h1
      linarith [show (1 / 2 : ℝ) * (m n : ℝ)⁻¹ = 1 / (2 * (m n : ℝ)) by ring]
    rw [h_real_eq]
    calc (s n : ℝ) * gaussianQ (μ₀ n + u_hi n)
        ≤ (s n : ℝ) * gaussianQ (Real.sqrt (2 * Real.log (m n))) :=
          mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg _)
      _ < (s n : ℝ) * (1 / (2 * (m n : ℝ))) :=
          mul_lt_mul_of_pos_left hq_ub (by positivity)
      _ ≤ (s n : ℝ) / (m n : ℝ) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (by linarith)
      _ < 1 / 50 := hsdiv
  have h_markov_lt : ∀ᶠ n in atTop,
      (s n : ℝ) * (c₀ / (m n : ℝ)) *
        ((u_hi n / μ₀ n) * Real.exp (μ₀ n * u_hi n - μ₀ n ^ 2 / 2)) < 1 / 100 := by
    have h_u_over_μ : Tendsto (fun n ↦ u_hi n / μ₀ n) atTop (𝓝 2) := by
      obtain ⟨h_rm, _⟩ := tendsto_shifted_location_ratio_and_pdf hm_top
        (-2 * (gumbelUpperQuantile α + 12))
      have hm_eq : (fun n ↦ maxAbsLocation (m n) -
          (-2 * (gumbelUpperQuantile α + 12) / 2) * maxAbsScale (m n)) = u_hi := by
        ext n; dsimp only [u_hi, u_max]; ring
      rw [hm_eq] at h_rm
      have h1 := h_rm.div hμ₀_ratio (by norm_num)
      rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] at h1
      refine h1.congr' ?_
      filter_upwards [hs_ge3] with n hn3
      have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
      have hLs : 0 < Real.log (s n) := Real.log_pos hs1
      have hLm : 0 < Real.log (m n) := by rw [h_log_m_eq n]; positivity
      have hm2L_ne : Real.sqrt (2 * Real.log (m n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp only [Pi.div_apply]
      exact div_div_div_cancel_right₀ hm2L_ne (u_hi n) (μ₀ n)
    have h_err_m :=
      (abs_sq_half_sub_log_error (Real.log π - 2 * (gumbelUpperQuantile α + 12))).comp hm_top
    have h_err_s := (abs_sq_half_sub_log_error (Real.log π - 8)).comp hs_top
    have h_exp_ratio : Tendsto (fun n ↦
        (s n : ℝ) / (m n : ℝ) * Real.exp (μ₀ n * u_hi n - μ₀ n ^ 2 / 2))
        atTop (𝓝 ((1 / 2) * Real.exp (gumbelUpperQuantile α + 8))) := by
      have h_log_diff : Tendsto (fun n ↦
          ((u_hi n ^ 2 / 2 - (u_sig_hi n) ^ 2 / 2) -
            (Real.log (m n) - Real.log (s n) - Real.log 4 / 2 + gumbelUpperQuantile α + 8)))
          atTop (𝓝 0) := by
        have h_sub := h_err_m.sub h_err_s
        rw [sub_zero] at h_sub
        refine h_sub.congr' ?_
        filter_upwards [hs_ge3] with n hn3
        have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
        have hLs : 0 < Real.log (s n) := Real.log_pos hs1
        have hLm : 0 < Real.log (m n) := by rw [h_log_m_eq n]; positivity
        have h8s : Real.sqrt (8 * Real.log (s n)) = 2 * Real.sqrt (2 * Real.log (s n)) := by
          rw [show 8 * Real.log (s n) = 4 * (2 * Real.log (s n)) by ring,
            Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        have h8m : Real.sqrt (8 * Real.log (m n)) = 2 * Real.sqrt (2 * Real.log (m n)) := by
          rw [show 8 * Real.log (m n) = 4 * (2 * Real.log (m n)) by ring,
            Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        have h_ll_m : Real.log (Real.log (m n)) = Real.log 4 + Real.log (Real.log (s n)) := by
          rw [h_log_m_eq n, Real.log_mul (by norm_num) hLs.ne']
        have h_u_hi_rw : u_hi n = Real.sqrt (2 * Real.log (m n)) -
            (Real.log (Real.log (m n)) + (Real.log π - 2 * (gumbelUpperQuantile α + 12))) /
              (2 * Real.sqrt (2 * Real.log (m n))) := by
          dsimp only [u_hi, u_max]
          rw [maxAbsLocation_def, maxAbsScale_def, h8m,
            show Real.log (Real.log (m n)) + Real.log (4 * π) - Real.log 4 =
              Real.log (Real.log (m n)) + Real.log π by
              rw [Real.log_mul (by norm_num) pi_ne_zero]; ring]
          ring
        have h_u_sig_hi_rw : u_sig_hi n = Real.sqrt (2 * Real.log (s n)) -
            (Real.log (Real.log (s n)) + (Real.log π - 8)) /
              (2 * Real.sqrt (2 * Real.log (s n))) := by
          dsimp only [u_sig_hi]
          rw [maxAbsLocation_def, maxAbsScale_def, h8s,
            show Real.log (Real.log (s n)) + Real.log (4 * π) - Real.log 4 =
              Real.log (Real.log (s n)) + Real.log π by
              rw [Real.log_mul (by norm_num) pi_ne_zero]; ring]
          ring
        dsimp only [Function.comp_apply]
        rw [← h_u_hi_rw, ← h_u_sig_hi_rw, h_ll_m]
        ring
      have h_lim_exp := ((Real.continuous_exp.tendsto 0).comp h_log_diff).const_mul
        ((1 / 2) * Real.exp (gumbelUpperQuantile α + 8))
      rw [Real.exp_zero, mul_one] at h_lim_exp
      refine h_lim_exp.congr' ?_
      filter_upwards [hs_ge3] with n hn3
      have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
      have hs_pos : (0 : ℝ) < s n := zero_lt_one.trans hs1
      have hm_pos : (0 : ℝ) < m n := by dsimp only [m]; positivity
      have h_exp4 : Real.exp (-Real.log 4 / 2) = 1 / 2 := by
        rw [show (-Real.log 4 / 2 : ℝ) = Real.log 4 * (-1 / 2 : ℝ) by ring,
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
          show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul zero_le_two]
        norm_num
      have h_exp_ms : Real.exp (-(Real.log (m n) - Real.log (s n))) = (s n : ℝ) / (m n : ℝ) := by
        rw [neg_sub, Real.exp_sub, Real.exp_log hs_pos, Real.exp_log hm_pos]
      have h_id_arg : μ₀ n * u_hi n - μ₀ n ^ 2 / 2 = u_hi n ^ 2 / 2 - (u_sig_hi n) ^ 2 / 2 := by
        rw [← hu_hi_diff n]; ring
      rw [h_id_arg]
      calc (1 / 2) * Real.exp (gumbelUpperQuantile α + 8) *
            Real.exp ((u_hi n ^ 2 / 2 - u_sig_hi n ^ 2 / 2) -
              (Real.log (m n) - Real.log (s n) - Real.log 4 / 2 + gumbelUpperQuantile α + 8))
          = Real.exp (-Real.log 4 / 2) * Real.exp (gumbelUpperQuantile α + 8) *
            Real.exp ((u_hi n ^ 2 / 2 - u_sig_hi n ^ 2 / 2) -
              (Real.log (m n) - Real.log (s n) - Real.log 4 / 2 + gumbelUpperQuantile α + 8)) :=
            by rw [h_exp4]
        _ = Real.exp (-(Real.log (m n) - Real.log (s n))) *
            Real.exp (u_hi n ^ 2 / 2 - u_sig_hi n ^ 2 / 2) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ = (s n : ℝ) / (m n : ℝ) * Real.exp (u_hi n ^ 2 / 2 - u_sig_hi n ^ 2 / 2) := by
            rw [h_exp_ms]
    have h_all_lim : Tendsto (fun n ↦ c₀ * (u_hi n / μ₀ n) *
        ((s n : ℝ) / (m n : ℝ) * Real.exp (μ₀ n * u_hi n - μ₀ n ^ 2 / 2)))
        atTop (𝓝 (c₀ * 2 * ((1 / 2) * Real.exp (gumbelUpperQuantile α + 8)))) :=
      ((h_u_over_μ.const_mul c₀).mul h_exp_ratio)
    have h_lim_lt : c₀ * 2 * ((1 / 2) * Real.exp (gumbelUpperQuantile α + 8)) < 1 / 100 := by
      have h_expG_le : Real.exp (gumbelUpperQuantile α) ≤ 20 := by
        rw [gumbelUpperQuantile_eq_neg_log_neg_log hα, show (1 - α : ℝ) = 19 / 20 by
          dsimp only [α]; norm_num, Real.exp_neg, Real.exp_log (by linarith)]
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        linarith
      have h_exp8_lt : Real.exp 8 < 6561 := by
        have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        rw [show (8 : ℝ) = 1 * ((8 : ℕ) : ℝ) by norm_num, Real.exp_mul, Real.rpow_natCast]
        have h8 : Real.exp 1 ^ 8 < (3 : ℝ) ^ 8 := by gcongr
        nlinarith [show (3 : ℝ) ^ 8 = 6561 by norm_num]
      rw [Real.exp_add]
      have : c₀ * 2 * ((1 / 2) * (Real.exp (gumbelUpperQuantile α) * Real.exp 8)) <
          c₀ * (20 * 6561) := by
        have : Real.exp (gumbelUpperQuantile α) * Real.exp 8 < 20 * 6561 :=
          mul_lt_mul' h_expG_le h_exp8_lt (Real.exp_pos _).le (by norm_num)
        dsimp only [c₀]; linarith
      dsimp only [c₀] at this ⊢; linarith
    refine (h_all_lim.eventually (Iio_mem_nhds h_lim_lt)).mono fun n hn ↦ ?_
    calc (s n : ℝ) * (c₀ / (m n : ℝ)) *
          ((u_hi n / μ₀ n) * Real.exp (μ₀ n * u_hi n - μ₀ n ^ 2 / 2))
        = c₀ * (u_hi n / μ₀ n) *
            ((s n : ℝ) / (m n : ℝ) * Real.exp (μ₀ n * u_hi n - μ₀ n ^ 2 / 2)) := by ring
      _ < 1 / 100 := hn
  have h_det_small : ∀ᶠ n in atTop,
      (s n : ℝ) * (c₀ / (m n : ℝ)) * cauchyTransform (twoSidedNormalPValue 1) < 1 / 2 := by
    have h_s_div_m : Tendsto (fun n ↦ (s n : ℝ) * (c₀ / (m n : ℝ)) *
        cauchyTransform (twoSidedNormalPValue 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ((s n : ℝ) ^ 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hs_real)
      have h2 := (h1.const_mul c₀).mul_const (cauchyTransform (twoSidedNormalPValue 1))
      rw [mul_zero, zero_mul] at h2
      refine h2.congr' ?_
      filter_upwards [hs_ge3] with n hn3
      have hs_pos : (0 : ℝ) < s n := by positivity
      dsimp only [m]; push_cast; field_simp [hs_pos.ne']
    exact h_s_div_m.eventually (Iio_mem_nhds (by norm_num))
  have h_ev_main : ∀ᶠ n in atTop,
      (multivariateGaussian (μ n) (R n)).real
          {z : EuclideanSpace ℝ (Fin (m n)) |
            cauchyUpperQuantile α <
              cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))} < 1 / 4 ∧
        (1 / 2 : ℝ) < (multivariateGaussian (μ n) (R n)).real
          {z : EuclideanSpace ℝ (Fin (m n)) |
            gumbelUpperQuantile α <
              (Real.sqrt (maxStatistic z) - maxAbsLocation (m n)) / maxAbsScale (m n)} := by
    have hC_gt6 : 6 < cauchyUpperQuantile α := by
      rw [cauchyUpperQuantile_eq_cot hα]
      have hpi_d4 : π < 3.1416 := Real.pi_lt_d4
      have hpi_sq_lt : π ^ 2 < 10 := by nlinarith [pi_pos]
      have hcos_ge : (79 / 80 : ℝ) ≤ Real.cos (π / 20) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := π / 20)
        have h2 : (π / 20) ^ 2 / 2 = π ^ 2 / 800 := by ring
        linarith
      have hsin_pos : 0 < Real.sin (π / 20) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
      have hsin_le : Real.sin (π / 20) ≤ π / 20 := Real.sin_le (by positivity)
      have h1 : (79 / 4 : ℝ) ≤ π * Real.cot (π * (1 / 20)) := by
        rw [show π * (1 / 20 : ℝ) = π / 20 by ring, Real.cot_eq_cos_div_sin,
          mul_div_assoc', le_div_iff₀ hsin_pos]
        calc (79 / 4 : ℝ) * Real.sin (π / 20) ≤ (79 / 4 : ℝ) * (π / 20) :=
              mul_le_mul_of_nonneg_left hsin_le (by norm_num)
          _ = π * (79 / 80) := by ring
          _ ≤ π * Real.cos (π / 20) := mul_le_mul_of_nonneg_left hcos_ge pi_pos.le
      dsimp only [α]; nlinarith [pi_pos]
    filter_upwards [hs_ge3, h_sig_q_ge2, h_sig_hi_q_lt, hu_hi_ge1, hμ₀_pos, h_lo_q_lt,
      h_markov_lt, h_det_small] with
      n hn3 hq_ge2 hq_hi hu1 hμ₀_pos_n hq_lo h_markov h_det
    have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
    have hLs : 0 < Real.log (s n) := Real.log_pos hs1
    have hb_pos : 0 < maxAbsScale (m n) := by
      have hLm : 0 < Real.log (m n) := by rw [h_log_m_eq n]; positivity
      rw [maxAbsScale_def]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hμ_sig : ∀ j ∈ Ω n, μ n j = μ₀ n := fun j hj ↦ by
      rw [show μ n = WithLp.toLp 2 (fun k ↦ if k ∈ Ω n then μ₀ n else 0) from rfl,
        PiLp.toLp_apply]
      simp only [hj, ↓reduceIte]
    have hμ_null : ∀ j ∈ Ωc n, μ n j = 0 := fun j hj ↦ by
      rw [show μ n = WithLp.toLp 2 (fun k ↦ if k ∈ Ω n then μ₀ n else 0) from rfl,
        PiLp.toLp_apply]
      simp only [(Finset.mem_sdiff.mp hj).2, ↓reduceIte]
    have hω_sig : ∀ j ∈ Ω n, ω n j = c₀ / (m n : ℝ) := fun j hj ↦ by
      dsimp only [ω]; simp only [hj, ↓reduceIte]
    have hω_null : ∀ j ∈ Ωc n, ω n j =
        (1 - c₀ * (s n : ℝ) / (m n : ℝ)) / ((m n - s n : ℕ) : ℝ) := fun j hj ↦ by
      dsimp only [ω]; simp only [(Finset.mem_sdiff.mp hj).2, ↓reduceIte]
    have h_max_gt : (1 / 2 : ℝ) < (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          gumbelUpperQuantile α <
            (Real.sqrt (maxStatistic z) - maxAbsLocation (m n)) / maxAbsScale (m n)} := by
      change (1 / 2 : ℝ) < (multivariateGaussian (μ n) 1).real _
      exact sparse_max_power_gt_half (hΩ_card n) hμ_sig (hu_sig_diff n) rfl hb_pos hq_ge2
    have h_cct_lt : (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          cauchyUpperQuantile α <
            cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))} < 1 / 4 := by
      change (multivariateGaussian (μ n) 1).real _ < 1 / 4
      exact sparse_cct_power_lt_quarter (hs_lt_m n) rfl (hΩ_card n) (hΩc_card n) hc₀_pos
        (by dsimp only [c₀]; norm_num) (hω_cct n) hω_sig hω_null hC_gt6 hu1 hμ₀_pos_n
        (hu_hi_diff n) hμ_sig hμ_null hq_hi hq_lo h_markov h_det
    exact ⟨h_cct_lt, h_max_gt⟩
  refine ⟨hc₀_pos, fun _ ↦ Matrix.PosDef.one, fun _ i ↦ Matrix.one_apply_eq i,
    hD3, hω_cct, hω_lo, hω_att,
    hΩ_rpow, fun n j hj ↦ by
      rw [show μ n = WithLp.toLp 2 (fun k ↦ if k ∈ Ω n then μ₀ n else 0) from rfl,
        PiLp.toLp_apply]
      simp only [(Finset.mem_sdiff.mp hj).2, ↓reduceIte],
    h_ev_main, ?_⟩
  intro h_all
  have h_ev_14 := h_all (1 / 4) (by norm_num)
  obtain ⟨n, h14, h_cct, h_max⟩ := (h_ev_14.and h_ev_main).exists
  linarith [h14, h_cct, h_max]

end Papers.arxiv_2107_06040
