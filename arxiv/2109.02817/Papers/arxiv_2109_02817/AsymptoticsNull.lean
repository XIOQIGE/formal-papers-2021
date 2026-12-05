module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, "Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data", arXiv:2109.02817, https://arxiv.org/abs/2109.02817. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2109_02817.AsymptoticRates
public import Papers.arxiv_2109_02817.Power

import PaperLib.Probability.Distributions.CountConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Papers.arxiv_2109_02817.AsymptoticBounds
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Large-Sample Null Distribution of `Q_n` — Theorem 5.1 Case 1

Formalization of Theorem 5.1 (`\label{thQ2}`) Case 1 (`\label{FGQ}`, `\label{q00}`) and Remark (i)
(l. 1539) of Ross Maller, Sidney Resnick, and Soudabeh Shemehsavar, *Exact and Asymptotic Tests
for Sufficient Followup in Censored Survival Data* (`arXiv:2109.02817`).

Under insufficient follow-up ($\tau_G < \tau_F \le \infty$) with $\overline{G}(\tau_G - z)/z \to
a_G > 0$ and continuous positive susceptible density $f(\tau_G) > 0$ near $\tau_G$, this module
proves `continuous_jFun`, `one_sub_jFun_asymptotic`, `tendsto_denomFn_one_case1`,
`tendsto_measureReal_followupCount_case1`, `tendsto_cond_followupCount_case1`,
`tendsto_cond_followupStat_case1`, `tendstoInDistribution_followupCount_case1`, Remark (i)
(`infiniteSampleMeasure`, `prefixSample`, `tendsto_measureReal_followupStat_ge_zero_case1`,
`tendstoInMeasure_followupStat_zero_case1`), and `case1_exp_uniform_witness`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2109_02817

/-! ### 1. Continuity and Quadratic Endpoint Asymptotics of `jFun` -/

section JFunAsymptotics

/-- Under `IsNonnegContinuousProb μF`, `jFun μF μG p` is continuous on `ℝ`. -/
theorem continuous_jFun (μF μG : Measure ℝ) [IsNonnegContinuousProb μF] (p : ℝ) :
    Continuous (jFun μF μG p) := by
  have hlip : ∀ a b : ℝ, |jFun μF μG p b - jFun μF μG p a| ≤ |p| * |cdf μF b - cdf μF a| := by
    intro a b; wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm (jFun μF μG p b), abs_sub_comm (cdf μF b)]
      exact this b a (le_of_not_ge hab)
    have hint_nn : 0 ≤ ∫ y in Set.Ioc a b, survivalFun μG y ∂μF :=
      setIntegral_nonneg measurableSet_Ioc fun y _ ↦ survivalFun_nonneg μG y
    have hint_le : ∫ y in Set.Ioc a b, survivalFun μG y ∂μF ≤ cdf μF b - cdf μF a := by
      calc ∫ y in Set.Ioc a b, survivalFun μG y ∂μF
          ≤ ∫ _ in Set.Ioc a b, (1 : ℝ) ∂μF :=
            setIntegral_mono_on (integrable_survivalFun_measure μF μG).integrableOn
              (integrableOn_const (hs := measure_ne_top μF _)) measurableSet_Ioc
              fun y _ ↦ survivalFun_le_one μG y
        _ = cdf μF b - cdf μF a := by
            rw [setIntegral_const, smul_eq_mul, mul_one, μF.measureReal_Ioc_eq_cdf_sub hab]
    rw [jFun_sub_jFun_eq μF μG hab, uncensoredIncrement_def, abs_mul,
      abs_of_nonneg hint_nn, abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μF hab))]
    exact mul_le_mul_of_nonneg_left hint_le (abs_nonneg p)
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hden_pos : 0 < |p| + 1 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((Measure.continuous_cdf_of_noAtoms μF).continuousAt (x := x)) (ε / (|p| + 1)) (by positivity)
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have hcdf_lt : |cdf μF y - cdf μF x| < ε / (|p| + 1) := by simpa [Real.dist_eq] using hδ hy
  calc |jFun μF μG p y - jFun μF μG p x| ≤ |p| * |cdf μF y - cdf μF x| := hlip x y
    _ ≤ |p| * (ε / (|p| + 1)) := mul_le_mul_of_nonneg_left hcdf_lt.le (abs_nonneg p)
    _ < (|p| + 1) * (ε / (|p| + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one |p|) (div_pos hε hden_pos)
    _ = ε := mul_div_cancel₀ ε hden_pos.ne'

private lemma setIntegral_Ioo_sub_eq_half_sq (τG : ℝ) {z : ℝ} (hz : 0 < z) :
    ∫ y in Set.Ioo (τG - z) τG, (τG - y) = z ^ 2 / 2 := by
  have hderiv : ∀ y ∈ Set.uIcc (τG - z) τG,
      HasDerivAt (fun u : ℝ ↦ -((τG - u) ^ 2 / 2)) (τG - y) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ τG - u) (-1) y := (hasDerivAt_id y).const_sub τG
    convert ((h1.pow 2).div_const 2).neg using 1; ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
  ring

/-- Quadratic endpoint asymptotics of `1 - jFun μF μG p (τG - z)` as `z → 0⁺` under the Case 1
regularity assumptions (`\label{FGQ}`):
`(1 - jFun μF μG p (τG - z)) / z^2 → p * aG * f τG / 2`. -/
theorem one_sub_jFun_asymptotic (μF μG : Measure ℝ) [IsNonnegContinuousProb μF] {p τG aG δ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hG : rightEndpoint μG = (τG : EReal))
    (hG_lin : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG))
    (hδ : 0 < δ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_cont : ContinuousAt f τG)
    (hf_pos : 0 < f τG) (hf_dens : μF.restrict (Set.Ioo (τG - δ) (τG + δ)) =
      (volume.restrict (Set.Ioo (τG - δ) (τG + δ))).withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    Tendsto (fun z : ℝ ↦ (1 - jFun μF μG p (τG - z)) / z ^ 2)
      (𝓝[>] 0) (𝓝 (p * aG * f τG / 2)) := by
  obtain ⟨δ_pos_f, hδ_pos_f, hf_local_pos⟩ :=
    Metric.eventually_nhds_iff.mp (hf_cont.eventually (lt_mem_nhds hf_pos))
  obtain ⟨δ_bdd_f, hδ_bdd_f, hf_local_bdd⟩ :=
    Metric.eventually_nhds_iff.mp (hf_cont.eventually (gt_mem_nhds (lt_add_one (f τG))))
  let δ₁ : ℝ := min δ (min δ_pos_f δ_bdd_f)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (lt_min hδ_pos_f hδ_bdd_f)
  have hj_rep : ∀ z ∈ Set.Ioo (0 : ℝ) δ₁,
      1 - jFun μF μG p (τG - z) = p * ∫ y in Set.Ioo (τG - z) τG, f y * survivalFun μG y := by
    intro z hz
    have hsub_δ : Set.Ioo (τG - z) τG ⊆ Set.Ioo (τG - δ) (τG + δ) := fun y hy ↦
      ⟨by linarith [hy.1, hz.2, min_le_left δ (min δ_pos_f δ_bdd_f)], by linarith [hy.2, hδ]⟩
    have hf_y_pos : ∀ y ∈ Set.Ioo (τG - z) τG, 0 < f y := fun y hy ↦ hf_local_pos (by
      rw [Real.dist_eq, abs_lt]
      have hle_pos : δ₁ ≤ δ_pos_f := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hδ₁_pos, hle_pos]⟩)
    have h1 : 1 - jFun μF μG p (τG - z) =
        p * ∫ y in Set.Ioo (τG - z) τG, survivalFun μG y ∂μF := by
      rw [← jFun_eq_one_of_rightEndpoint_le μF μG p hG le_rfl,
        jFun_sub_jFun_eq μF μG (by linarith [hz.1]), uncensoredIncrement_def,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have hm_ofReal : Measurable fun y ↦ ENNReal.ofReal (f y) :=
      ENNReal.measurable_ofReal.comp hf_meas
    rw [h1]; congr 1
    rw [← Measure.restrict_restrict_of_subset hsub_δ, hf_dens,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hm_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub_δ]
    exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
      rw [ENNReal.toReal_ofReal (hf_y_pos y hy).le, smul_eq_mul]
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let C_scale : ℝ := f τG + 1 + |aG|
  have hC_pos : 0 < C_scale := by dsimp only [C_scale]; linarith [hf_pos, abs_nonneg aG]
  let η : ℝ := ε / C_scale; have hη_pos : 0 < η := div_pos hε hC_pos
  obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := Metric.continuousAt_iff.mp hf_cont η hη_pos
  obtain ⟨δ_G, hδ_G_pos, hδ_G⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG_lin η hη_pos
  refine ⟨min δ₁ (min δ_f δ_G), lt_min hδ₁_pos (lt_min hδ_f_pos hδ_G_pos),
    fun z hz_pos hz_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hz_pos; rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos] at hz_dist
  have hz_δ₁ : z < δ₁ := hz_dist.trans_le (min_le_left _ _)
  have hz_δf : z < δ_f := hz_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz_δG : z < δ_G := hz_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let S : Set ℝ := Set.Ioo (τG - z) τG
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hf_on_S : ∀ y ∈ S, 0 < f y ∧ f y < f τG + 1 ∧ |f y - f τG| < η := fun y hy ↦ by
    have hdist_y : dist y τG < z := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2, hz_pos]⟩
    refine ⟨hf_local_pos (hdist_y.trans (hz_δ₁.trans_le ((min_le_right _ _).trans
        (min_le_left _ _)))),
      hf_local_bdd (hdist_y.trans (hz_δ₁.trans_le ((min_le_right _ _).trans (min_le_right _ _)))),
      by simpa [Real.dist_eq] using hδ_f (hdist_y.trans hz_δf)⟩
  have hint_prod : IntegrableOn (fun y ↦ p * (f y * survivalFun μG y)) S volume := by
    refine Integrable.of_bound
      (measurable_const.mul (hf_meas.mul (measurable_survivalFun μG))).aestronglyMeasurable
      (f τG + 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    obtain ⟨hfy0, hfy1, _⟩ := hf_on_S y hy
    have hprod_nn : 0 ≤ f y * survivalFun μG y := mul_nonneg hfy0.le (survivalFun_nonneg μG y)
    rw [Real.norm_of_nonneg (mul_nonneg hp0.le hprod_nn)]
    exact (mul_le_of_le_one_left hprod_nn hp1).trans
      ((mul_le_of_le_one_right hfy0.le (survivalFun_le_one μG y)).trans hfy1.le)
  have hint_lin (c : ℝ) : IntegrableOn (fun y ↦ c * (τG - y)) S volume :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc)
      |>.mono_set Set.Ioo_subset_Icc_self
  have hpoint : ∀ y ∈ S,
      ‖p * (f y * survivalFun μG y) - p * aG * f τG * (τG - y)‖ ≤ C_scale * η * (τG - y) := by
    intro y hy
    let s : ℝ := τG - y; have hs_pos : 0 < s := sub_pos.mpr hy.2
    obtain ⟨hfy0, hfy1, hfy_err⟩ := hf_on_S y hy
    have hG_err : |survivalFun μG (τG - s) / s - aG| < η := by
      have hs_dist : dist s 0 < δ_G := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        exact (by linarith [hy.1] : s < z).trans hz_δG
      simpa [Real.dist_eq] using hδ_G hs_pos hs_dist
    have hdecomp : p * (f y * survivalFun μG y) - p * aG * f τG * s =
        p * (f y * (survivalFun μG (τG - s) / s - aG) + (f y - f τG) * aG) * s := by
      rw [show y = τG - s by dsimp only [s]; ring]; field_simp [hs_pos.ne']; ring
    rw [Real.norm_eq_abs, show τG - y = s from rfl, hdecomp, abs_mul, abs_mul,
      abs_of_pos hp0, abs_of_pos hs_pos]
    refine mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) hp1).trans ?_) hs_pos.le
    calc |f y * (survivalFun μG (τG - s) / s - aG) + (f y - f τG) * aG|
        ≤ |f y| * |survivalFun μG (τG - s) / s - aG| + |f y - f τG| * |aG| := by
          linarith [abs_add_le (f y * (survivalFun μG (τG - s) / s - aG)) ((f y - f τG) * aG),
            abs_mul (f y) (survivalFun μG (τG - s) / s - aG), abs_mul (f y - f τG) aG]
      _ ≤ (f τG + 1) * η + η * |aG| := by
          rw [abs_of_pos hfy0]
          exact add_le_add (mul_le_mul hfy1.le hG_err.le (abs_nonneg _) (by linarith [hf_pos]))
            (mul_le_mul_of_nonneg_right hfy_err.le (abs_nonneg aG))
      _ = C_scale * η := by dsimp only [C_scale]; ring
  have hint_diff_le :
      |(p * ∫ y in S, f y * survivalFun μG y) - p * aG * f τG * (z ^ 2 / 2)| ≤
        C_scale * η * (z ^ 2 / 2) := by
    have hq : ∫ y in S, p * aG * f τG * (τG - y) = p * aG * f τG * (z ^ 2 / 2) := by
      rw [integral_const_mul, setIntegral_Ioo_sub_eq_half_sq τG hz_pos]
    rw [← integral_const_mul, ← hq, ← integral_sub hint_prod (hint_lin _), ← Real.norm_eq_abs]
    calc ‖∫ y in S, (p * (f y * survivalFun μG y) - p * aG * f τG * (τG - y))‖
        ≤ ∫ y in S, ‖p * (f y * survivalFun μG y) - p * aG * f τG * (τG - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in S, C_scale * η * (τG - y) :=
          setIntegral_mono_on (hint_prod.sub (hint_lin _)).norm (hint_lin _)
            measurableSet_Ioo hpoint
      _ = C_scale * η * (z ^ 2 / 2) := by
          rw [integral_const_mul, setIntegral_Ioo_sub_eq_half_sq τG hz_pos]
  have hz2_pos : 0 < z ^ 2 := sq_pos_of_pos hz_pos
  have halg : (p * ∫ y in S, f y * survivalFun μG y) / z ^ 2 - p * aG * f τG / 2 =
      ((p * ∫ y in S, f y * survivalFun μG y) - p * aG * f τG * (z ^ 2 / 2)) / z ^ 2 := by
    field_simp [hz2_pos.ne']
  rw [Real.dist_eq, hj_rep z ⟨hz_pos, hz_δ₁⟩, halg, abs_div, abs_of_pos hz2_pos]
  calc |(p * ∫ y in S, f y * survivalFun μG y) - p * aG * f τG * (z ^ 2 / 2)| / z ^ 2
      ≤ (C_scale * η * (z ^ 2 / 2)) / z ^ 2 := div_le_div_of_nonneg_right hint_diff_le hz2_pos.le
    _ = ε / 2 := by dsimp only [η]; field_simp [hz2_pos.ne', hC_pos.ne']
    _ < ε := half_lt_self hε

end JFunAsymptotics

/-! ### 2. Good-Rectangle Concentration and Uniform Kernel Approximation in Case 1 -/

section Case1GoodRectangle

private lemma setIntegral_rect_jointMaxLawMeasure_fst (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG] {p τG : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hG : rightEndpoint μG = (τG : EReal)) {n : ℕ} (hn : 2 ≤ n) {a b c : ℝ} (ha0 : 0 ≤ a)
    (_hab : a ≤ b) (hbc : b ≤ c) (hcτ : c ≤ τG) {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_nn : ∀ t, 0 ≤ Φ t) (hΦ_le : ∀ t, Φ t ≤ 1) :
    ∫ z in Set.Ioc a b ×ˢ Set.Ioc c τG, Φ z.1 ∂(jointMaxLawMeasure μF μG p n) =
      ∫ t in Set.Ioc a b, Φ t * ((n : ℝ) * (p * survivalFun μG t)) * (jFun μF μG p t ^ (n - 1) -
        (censoredIncrement μF μG p t c + obsCdf μF μG p t) ^ (n - 1)) ∂μF := by
  let R : Set (ℝ × ℝ) := Set.Ioc a b ×ˢ Set.Ioc c τG
  have hR_meas : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hn_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) :=
    mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n)))
  have hw_nn (z : ℝ × ℝ) : 0 ≤ jointMaxDensityWeight μF μG p n z.1 z.2 := by
    rw [jointMaxDensityWeight_def]; split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn_nn hp0)
        (pow_nonneg (add_nonneg (censoredIncrement_nonneg μF μG hp1 z.1 z.2)
          (obsCdf_nonneg μF μG hp0 z.1)) _)) (survivalFun_nonneg μG z.1))
        (improperSurvival_nonneg hp1 z.2)
    · exact le_rfl
  have hdm : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (jointMaxDensityWeight μF μG p n z.1 z.2) :=
    ENNReal.measurable_ofReal.comp (measurable_jointMaxDensityWeight μF μG hp0 hp1 n)
  have hwd : ∫ z in R, Φ z.1 ∂(jointMaxLawMeasure μF μG p n) =
      ∫ z in R, jointMaxDensityWeight μF μG p n z.1 z.2 * Φ z.1 ∂(μF.prod μG) := by
    rw [jointMaxLawMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul hdm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hR_meas]
    exact setIntegral_congr_fun hR_meas fun z _ ↦ by
      rw [ENNReal.toReal_ofReal (hw_nn z), smul_eq_mul]
  have hint_on : IntegrableOn
      (fun z : ℝ × ℝ ↦ jointMaxDensityWeight μF μG p n z.1 z.2 * Φ z.1) R (μF.prod μG) := by
    refine Integrable.of_bound
      ((measurable_jointMaxDensityWeight μF μG hp0 hp1 n).mul
        (hΦ_meas.comp measurable_fst)).aestronglyMeasurable ((n : ℝ) * ((n : ℝ) - 1) * p) ?_
    filter_upwards [ae_restrict_mem hR_meas] with z hz
    have hdom : 0 < z.1 ∧ z.1 < z.2 := ⟨ha0.trans_lt hz.1.1, (hz.1.2.trans hbc).trans_lt hz.2.1⟩
    have hsum_nn : 0 ≤ censoredIncrement μF μG p z.1 z.2 + obsCdf μF μG p z.1 :=
      add_nonneg (censoredIncrement_nonneg μF μG hp1 z.1 z.2) (obsCdf_nonneg μF μG hp0 z.1)
    have hpow_le1 : (censoredIncrement μF μG p z.1 z.2 + obsCdf μF μG p z.1) ^ (n - 2) ≤ 1 :=
      pow_le_one₀ hsum_nn (censoredIncrement_add_obsCdf_le_one μF μG hp0 hp1 hdom.2.le)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn z) (hΦ_nn z.1)),
      jointMaxDensityWeight_def, ite_eq_left hdom]
    have hnp_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * p := mul_nonneg hn_nn hp0
    calc _ ≤ (n : ℝ) * ((n : ℝ) - 1) * p * 1 * 1 * 1 * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le1 hnp_nn)
            (survivalFun_le_one μG z.1) (survivalFun_nonneg μG z.1) (by positivity))
            (improperSurvival_le_one hp0 z.2) (improperSurvival_nonneg hp1 z.2) (by positivity))
            (hΦ_le z.1) (hΦ_nn z.1) (by positivity)
      _ = (n : ℝ) * ((n : ℝ) - 1) * p := by ring
  rw [hwd, setIntegral_prod _ hint_on]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have htc : t ≤ c := ht.2.trans hbc
  have hcongr : Set.EqOn
      (fun x ↦ jointMaxDensityWeight μF μG p n t x * Φ t)
      (fun x ↦ (Φ t * ((n : ℝ) * (p * survivalFun μG t)) * ((n : ℝ) - 1)) *
        ((censoredIncrement μF μG p t x + obsCdf μF μG p t) ^ (n - 2) *
          improperSurvival μF p x)) (Set.Ioc c τG) := fun x hx ↦ by
    dsimp only; rw [jointMaxDensityWeight_def, ite_eq_left ⟨ha0.trans_lt ht.1, htc.trans_lt hx.1⟩]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul, mul_assoc,
    integral_Ioc_censoredIncrement_pow_mul μF μG hp0 hp1 hn htc hcτ,
    censoredIncrement_add_obsCdf_eq_jFun μF μG hp0 hp1 hG (htc.trans hcτ)]

private lemma censoredIncrement_tail_bounds (μF μG : Measure ℝ) [IsNonnegContinuousProb μG]
    {p τG aG : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hG : rightEndpoint μG = (τG : EReal)) (hFG : (τG : EReal) < rightEndpoint μF) (haG : 0 < aG)
    (hG_lin : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG)) :
    ∃ c₀ > 0, ∃ z_G > 0, ∀ z ∈ Set.Ioo (0 : ℝ) z_G,
      c₀ * z ≤ censoredIncrement μF μG p (τG - z) τG ∧
        censoredIncrement μF μG p (τG - z) τG ≤ 2 * aG * z := by
  have hF_surv_pos : 0 < survivalFun μF τG := by
    rw [survivalFun_def, sub_pos]; exact (coe_lt_rightEndpoint_iff μF).mp hFG
  have hcdfG : cdf μG τG = 1 := (rightEndpoint_le_coe_iff μG).mp hG.le
  obtain ⟨z_G, hz_G_pos, hz_G⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hG_lin (aG / 2) (half_pos haG)
  refine ⟨p * survivalFun μF τG * (aG / 2), by positivity, z_G, hz_G_pos, fun z hz ↦ ?_⟩
  have hG_close : |survivalFun μG (τG - z) / z - aG| < aG / 2 := by
    have hd : dist z 0 < z_G := by rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact hz.2
    simpa [Real.dist_eq] using hz_G hz.1 hd
  have hG_lo : (aG / 2) * z ≤ survivalFun μG (τG - z) :=
    (le_div_iff₀ hz.1).mp (by linarith [(abs_lt.mp hG_close).1])
  have hG_hi : survivalFun μG (τG - z) ≤ 2 * aG * z :=
    (div_le_iff₀ hz.1).mp (by linarith [(abs_lt.mp hG_close).2, haG])
  have hmeas_eq : μG.real (Set.Ioc (τG - z) τG) = survivalFun μG (τG - z) := by
    rw [μG.measureReal_Ioc_eq_cdf_sub (by linarith [hz.1]), hcdfG, survivalFun_def]
  rw [censoredIncrement_def]
  constructor
  · calc p * survivalFun μF τG * (aG / 2) * z
        = (p * survivalFun μF τG) * ((aG / 2) * z) := by ring
      _ ≤ (p * survivalFun μF τG) * μG.real (Set.Ioc (τG - z) τG) :=
          mul_le_mul_of_nonneg_left (hmeas_eq ▸ hG_lo) (by positivity)
      _ = ∫ _ in Set.Ioc (τG - z) τG, (p * survivalFun μF τG) ∂μG := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in Set.Ioc (τG - z) τG, improperSurvival μF p u ∂μG := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μG _))
            (integrable_improperSurvival_measure μF μG hp0.le hp1).integrableOn
            measurableSet_Ioc fun u hu ↦ ?_
          calc p * survivalFun μF τG
              ≤ 1 - p + p * survivalFun μF τG := by linarith [hp1]
            _ = improperSurvival μF p τG := (improperSurvival_eq_add p τG).symm
            _ ≤ improperSurvival μF p u := antitone_improperSurvival μF hp0.le hu.2
  · calc ∫ u in Set.Ioc (τG - z) τG, improperSurvival μF p u ∂μG
        ≤ ∫ _ in Set.Ioc (τG - z) τG, (1 : ℝ) ∂μG :=
          setIntegral_mono_on (integrable_improperSurvival_measure μF μG hp0.le hp1).integrableOn
            (integrableOn_const (hs := measure_ne_top μG _))
            measurableSet_Ioc fun u _ ↦ improperSurvival_le_one hp0.le u
      _ = survivalFun μG (τG - z) := by rw [setIntegral_const, smul_eq_mul, mul_one, hmeas_eq]
      _ ≤ 2 * aG * z := hG_hi

private lemma exists_good_thresholds_case1 (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p τG aG δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hG : rightEndpoint μG = (τG : EReal)) (haG : 0 < aG)
    (hG_lin : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG))
    (hδ : 0 < δ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_cont : ContinuousAt f τG)
    (hf_pos : 0 < f τG)
    (hf_dens : μF.restrict (Set.Ioo (τG - δ) (τG + δ)) =
      (volume.restrict (Set.Ioo (τG - δ) (τG + δ))).withDensity
        (fun y ↦ ENNReal.ofReal (f y)))
    {w₀ W : ℝ} (hw₀ : 0 < w₀) (hwW : w₀ < W) :
    let κ := p * aG * f τG / 2
    ∃ t₁ t₂ : ℕ → ℝ, ∀ᶠ n : ℕ in atTop,
      τG / 2 < t₁ n ∧ t₁ n < t₂ n ∧ t₂ n < τG ∧
        1 - jFun μF μG p (t₁ n) = W / (n : ℝ) ∧ 1 - jFun μF μG p (t₂ n) = w₀ / (n : ℝ) ∧
        (∀ t ∈ Set.Icc (t₁ n) (t₂ n),
          (w₀ / (2 * κ)) / (n : ℝ) ≤ (τG - t) ^ 2 ∧ (τG - t) ^ 2 ≤ (2 * W / κ) / (n : ℝ)) := by
  intro κ
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hτG_pos : 0 < τG := by
    have h0 := zero_lt_rightEndpoint μG; rw [hG] at h0; exact EReal.coe_lt_coe_iff.mp h0
  obtain ⟨r_q, hr_q_pos, hr_q⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (one_sub_jFun_asymptotic μF μG hp0 hp1 hG hG_lin hδ hf_meas hf_cont hf_pos hf_dens)
    (κ / 2) (half_pos hκ_pos)
  let z₀ : ℝ := min (τG / 3) (r_q / 2)
  have hz₀_pos : 0 < z₀ := lt_min (by positivity) (by positivity)
  have hz₀_quad : ∀ z ∈ Set.Ioc (0 : ℝ) z₀,
      (κ / 2) * z ^ 2 ≤ 1 - jFun μF μG p (τG - z) ∧
        1 - jFun μF μG p (τG - z) ≤ 2 * κ * z ^ 2 := by
    intro z hz
    have hclose : |(1 - jFun μF μG p (τG - z)) / z ^ 2 - κ| < κ / 2 := by
      have hz_dist : dist z 0 < r_q := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]
        linarith [hz.2, min_le_right (τG / 3) (r_q / 2)]
      simpa [Real.dist_eq] using hr_q hz.1 hz_dist
    have hz2 : 0 < z ^ 2 := sq_pos_of_pos hz.1
    exact ⟨(le_div_iff₀ hz2).mp (by linarith [(abs_lt.mp hclose).1]),
      (div_le_iff₀ hz2).mp (by linarith [(abs_lt.mp hclose).2, hκ_pos])⟩
  let u₀ : ℝ := 1 - jFun μF μG p (τG - z₀)
  have hu₀_pos : 0 < u₀ := by
    linarith [(hz₀_quad z₀ ⟨hz₀_pos, le_rfl⟩).1, mul_pos (half_pos hκ_pos) (sq_pos_of_pos hz₀_pos)]
  have hg_cont : Continuous (fun t : ℝ ↦ 1 - jFun μF μG p t) :=
    continuous_const.sub (continuous_jFun μF μG p)
  have hg_tau : 1 - jFun μF μG p τG = 0 := by
    rw [jFun_eq_one_of_rightEndpoint_le μF μG p hG le_rfl, sub_self]
  have hg_anti : Antitone (fun t : ℝ ↦ 1 - jFun μF μG p t) := fun a b hab ↦ by
    linarith [jFun_sub_jFun_eq μF μG (p := p) hab, uncensoredIncrement_nonneg μF μG hp0.le a b]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (W / u₀)
  have hex_all : ∀ n : ℕ, ∃ ab : ℝ × ℝ, max N₀ 1 ≤ n →
      τG - z₀ ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 < τG ∧
        1 - jFun μF μG p ab.1 = W / (n : ℝ) ∧ 1 - jFun μF μG p ab.2 = w₀ / (n : ℝ) := by
    intro n
    by_cases hn : max N₀ 1 ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) :=
        Nat.cast_pos.mpr (by have := (le_max_right N₀ 1).trans hn; omega)
      have hWn_le : W / (n : ℝ) ≤ u₀ := by
        have hgt : W / u₀ < (n : ℝ) := hN₀.trans_le (mod_cast ((le_max_left N₀ 1).trans hn))
        rw [div_le_iff₀ hn_pos]; linarith [(div_lt_iff₀ hu₀_pos).mp hgt]
      obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' (by linarith : τG - z₀ ≤ τG)
        hg_cont.continuousOn
        (by rw [hg_tau]; exact ⟨div_nonneg (hw₀.trans hwW).le hn_pos.le, hWn_le⟩)
      dsimp only at ha_eq
      obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc' ha_mem.2 hg_cont.continuousOn
        (by rw [hg_tau, ha_eq]
            exact ⟨div_nonneg hw₀.le hn_pos.le, div_le_div_of_nonneg_right hwW.le hn_pos.le⟩)
      dsimp only at hb_eq
      have hab_ne : a ≠ b := fun h ↦ by
        rw [h, hb_eq] at ha_eq; linarith [(div_left_inj₀ hn_pos.ne').mp ha_eq]
      have hb_ne_tau : b ≠ τG := fun h ↦ by rw [h, hg_tau] at hb_eq; linarith [div_pos hw₀ hn_pos]
      exact ⟨(a, b), fun _ ↦ ⟨ha_mem.1, lt_of_le_of_ne hb_mem.1 hab_ne,
        lt_of_le_of_ne hb_mem.2 hb_ne_tau, ha_eq, hb_eq⟩⟩
    · exact ⟨(0, 0), fun h ↦ (hn h).elim⟩
  let t₁ : ℕ → ℝ := fun n ↦ (Classical.choose (hex_all n)).1
  let t₂ : ℕ → ℝ := fun n ↦ (Classical.choose (hex_all n)).2
  refine ⟨t₁, t₂, eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩⟩
  obtain ⟨ha_lo, hab_lt, hb_lt, ha_val, hb_val⟩ := Classical.choose_spec (hex_all n) hn
  change τG - z₀ ≤ t₁ n at ha_lo; change t₁ n < t₂ n at hab_lt; change t₂ n < τG at hb_lt
  change 1 - jFun μF μG p (t₁ n) = W / (n : ℝ) at ha_val
  change 1 - jFun μF μG p (t₂ n) = w₀ / (n : ℝ) at hb_val
  have hz₀_lt_half : z₀ < τG / 2 := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨by linarith, hab_lt, hb_lt, ha_val, hb_val, fun t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (by have := (le_max_right N₀ 1).trans hn; omega)
  obtain ⟨hq_lo, hq_hi⟩ := hz₀_quad (τG - t) ⟨by linarith [ht.2, hb_lt], by linarith [ht.1, ha_lo]⟩
  have hgt_lo : w₀ / (n : ℝ) ≤ 1 - jFun μF μG p t := by rw [← hb_val]; exact hg_anti ht.2
  have hgt_hi : 1 - jFun μF μG p t ≤ W / (n : ℝ) := by rw [← ha_val]; exact hg_anti ht.1
  rw [show τG - (τG - t) = t by ring] at hq_lo hq_hi
  exact ⟨by rw [div_le_iff₀ hn_pos, div_le_iff₀ (mul_pos two_pos hκ_pos)]
            linarith [(div_le_iff₀ hn_pos).mp (hgt_lo.trans hq_hi)],
    by rw [le_div_iff₀ hn_pos, le_div_iff₀ hκ_pos]
       linarith [(le_div_iff₀ hn_pos).mp (hq_lo.trans hgt_hi)]⟩

private lemma rect_integral_poissProb_approx (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p τG : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hG : rightEndpoint μG = (τG : EReal))
    {c₀ B w₀ W : ℝ} (hc₀ : 0 < c₀) (hB : 0 < B) (hw₀ : 0 < w₀) (hwW : w₀ < W)
    {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hbx : b ≤ τG - B / (n : ℝ))
    (ha_val : 1 - jFun μF μG p a = W / (n : ℝ))
    (hb_val : 1 - jFun μF μG p b = w₀ / (n : ℝ))
    (htail : c₀ * (B / (n : ℝ)) ≤ censoredIncrement μF μG p (τG - B / (n : ℝ)) τG)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ u, 0 ≤ Φ u) (hΦ_le : ∀ u, Φ u ≤ 1) :
    (∫ w in w₀..W, Φ (w / (n : ℝ)) * (1 - w / (n : ℝ)) ^ (n - 1)) -
        W * Real.exp (-(c₀ * B / 2)) ≤
      ∫ z in Set.Ioc a b ×ˢ Set.Ioc (τG - B / (n : ℝ)) τG,
        Φ (1 - jFun μF μG p z.1) ∂(jointMaxLawMeasure μF μG p n) ∧
      ∫ z in Set.Ioc a b ×ˢ Set.Ioc (τG - B / (n : ℝ)) τG,
          Φ (1 - jFun μF μG p z.1) ∂(jointMaxLawMeasure μF μG p n) ≤
        ∫ w in w₀..W, Φ (w / (n : ℝ)) * (1 - w / (n : ℝ)) ^ (n - 1) := by
  let x_n : ℝ := τG - B / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxn_le : x_n ≤ τG := by dsimp only [x_n]; linarith [div_pos hB hn_pos]
  have hΦ_comp_meas : Measurable (fun t ↦ Φ (1 - jFun μF μG p t)) :=
    hΦ_cont.measurable.comp (measurable_const.sub (continuous_jFun μF μG p).measurable)
  have hiter := setIntegral_rect_jointMaxLawMeasure_fst μF μG hp0.le hp1 hG hn ha0 hab hbx hxn_le
    hΦ_comp_meas (fun t ↦ hΦ_nn _) (fun t ↦ hΦ_le _)
  let mainFn : ℝ → ℝ := fun t ↦
    (Φ (1 - jFun μF μG p t) * ((n : ℝ) * jFun μF μG p t ^ (n - 1))) * (p * survivalFun μG t)
  let errFn : ℝ → ℝ := fun t ↦
    Φ (1 - jFun μF μG p t) * ((n : ℝ) * (p * survivalFun μG t)) *
      (censoredIncrement μF μG p t x_n + obsCdf μF μG p t) ^ (n - 1)
  have hint_main : IntegrableOn mainFn (Set.Ioc a b) μF := by
    refine Integrable.integrableOn (Integrable.of_bound
      ((hΦ_comp_meas.mul (measurable_const.mul
        ((continuous_jFun μF μG p).measurable.pow_const (n - 1)))).mul
        (measurable_const.mul (measurable_survivalFun μG))).aestronglyMeasurable (n : ℝ)
      (ae_of_all _ fun t ↦ ?_))
    have hj := jFun_mem_Icc μF μG hp0.le hp1 t
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hΦ_nn _)
      (mul_nonneg hn_pos.le (pow_nonneg hj.1 _))) (mul_nonneg hp0.le (survivalFun_nonneg μG t)))]
    calc _ ≤ (1 * ((n : ℝ) * 1)) * 1 := mul_le_mul (mul_le_mul (hΦ_le _)
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hj.1 hj.2) hn_pos.le)
          (mul_nonneg hn_pos.le (pow_nonneg hj.1 _)) zero_le_one)
          ((mul_le_of_le_one_right hp0.le (survivalFun_le_one μG t)).trans hp1)
          (mul_nonneg hp0.le (survivalFun_nonneg μG t)) (by positivity)
      _ = (n : ℝ) := by ring
  have hint_err : IntegrableOn errFn (Set.Ioc a b) μF := by
    refine Integrable.of_bound
      ((hΦ_comp_meas.mul (measurable_const.mul (measurable_const.mul
        (measurable_survivalFun μG)))).mul
        (((measurable_censoredIncrement μF μG hp0.le hp1).comp
          (measurable_id.prodMk measurable_const)).add
          (measurable_obsCdf μF μG hp0.le hp1) |>.pow_const (n - 1))).aestronglyMeasurable
      (n : ℝ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hsum_nn : 0 ≤ censoredIncrement μF μG p t x_n + obsCdf μF μG p t :=
      add_nonneg (censoredIncrement_nonneg μF μG hp1 t x_n) (obsCdf_nonneg μF μG hp0.le t)
    have hsum_le1 : censoredIncrement μF μG p t x_n + obsCdf μF μG p t ≤ 1 :=
      censoredIncrement_add_obsCdf_le_one μF μG hp0.le hp1 (ht.2.trans hbx)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hΦ_nn _)
      (mul_nonneg hn_pos.le (mul_nonneg hp0.le (survivalFun_nonneg μG t)))) (pow_nonneg hsum_nn _))]
    calc _ ≤ 1 * ((n : ℝ) * 1) * 1 := mul_le_mul (mul_le_mul (hΦ_le _)
          (mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_right hp0.le (survivalFun_le_one μG t)).trans hp1) hn_pos.le)
          (mul_nonneg hn_pos.le (mul_nonneg hp0.le (survivalFun_nonneg μG t))) zero_le_one)
          (pow_le_one₀ hsum_nn hsum_le1) (pow_nonneg hsum_nn _) (by positivity)
      _ = (n : ℝ) := by ring
  have hsplit : ∫ z in Set.Ioc a b ×ˢ Set.Ioc x_n τG,
        Φ (1 - jFun μF μG p z.1) ∂(jointMaxLawMeasure μF μG p n) =
      (∫ t in Set.Ioc a b, mainFn t ∂μF) - (∫ t in Set.Ioc a b, errFn t ∂μF) := by
    rw [hiter, ← integral_sub hint_main hint_err]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by dsimp only [mainFn, errFn]; ring
  have hmain_eq : ∫ t in Set.Ioc a b, mainFn t ∂μF =
      ∫ w in w₀..W, Φ (w / (n : ℝ)) * (1 - w / (n : ℝ)) ^ (n - 1) := by
    have h1 := integral_Ioc_jFun_comp μF μG hp0.le hp1 hG hab (hbx.trans hxn_le)
      (g := fun u ↦ Φ u * ((n : ℝ) * (1 - u) ^ (n - 1)))
      ((hΦ_cont.mul (continuous_const.mul
        ((continuous_const.sub continuous_id).pow _))).continuousOn)
    have hcongr_m : Set.EqOn mainFn (fun t ↦ (Φ (1 - jFun μF μG p t) *
        ((n : ℝ) * (1 - (1 - jFun μF μG p t)) ^ (n - 1))) * (p * survivalFun μG t)) (Set.Ioc a b) :=
      fun t _ ↦ by dsimp only [mainFn]; rw [sub_sub_cancel]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr_m, h1, ha_val, hb_val]
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun u ↦ Φ u * ((n : ℝ) * (1 - u) ^ (n - 1))) (a := w₀) (b := W) (inv_ne_zero hn_pos.ne')
    simp only [inv_inv, smul_eq_mul] at hsub; simp_rw [inv_mul_eq_div] at hsub
    rw [(eq_inv_mul_iff_mul_eq₀ hn_pos.ne').mpr hsub.symm, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun w _ ↦ by field_simp [hn_pos.ne']
  have herr_nn : 0 ≤ ∫ t in Set.Ioc a b, errFn t ∂μF :=
    setIntegral_nonneg measurableSet_Ioc fun t _ ↦ mul_nonneg (mul_nonneg (hΦ_nn _)
      (mul_nonneg hn_pos.le (mul_nonneg hp0.le (survivalFun_nonneg μG t))))
      (pow_nonneg (add_nonneg (censoredIncrement_nonneg μF μG hp1 t x_n)
        (obsCdf_nonneg μF μG hp0.le t)) _)
  have herr_le : ∫ t in Set.Ioc a b, errFn t ∂μF ≤ W * Real.exp (-(c₀ * B / 2)) := by
    have hpt : ∀ t ∈ Set.Ioc a b,
        errFn t ≤ Real.exp (-(c₀ * B / 2)) * ((n : ℝ) * (p * survivalFun μG t)) := by
      intro t ht
      have htx : t ≤ x_n := ht.2.trans hbx
      have hpart_c : censoredIncrement μF μG p t τG =
          censoredIncrement μF μG p t x_n + censoredIncrement μF μG p x_n τG := by
        rw [censoredIncrement_def, censoredIncrement_def, censoredIncrement_def,
          ← Set.Ioc_union_Ioc_eq_Ioc htx hxn_le,
          setIntegral_union
            (Set.disjoint_left.mpr fun _ h1 h2 ↦
              (Set.mem_Ioc.mp h1).2.not_gt (Set.mem_Ioc.mp h2).1)
            measurableSet_Ioc
            (integrable_improperSurvival_measure μF μG hp0.le hp1).integrableOn
            (integrable_improperSurvival_measure μF μG hp0.le hp1).integrableOn]
      have hj_eq := censoredIncrement_add_obsCdf_eq_jFun μF μG hp0.le hp1 hG (htx.trans hxn_le)
      have hj_le1 := (jFun_mem_Icc μF μG hp0.le hp1 t).2
      have hsum_nn : 0 ≤ censoredIncrement μF μG p t x_n + obsCdf μF μG p t :=
        add_nonneg (censoredIncrement_nonneg μF μG hp1 t x_n) (obsCdf_nonneg μF μG hp0.le t)
      have hsum_le : censoredIncrement μF μG p t x_n + obsCdf μF μG p t ≤
          1 - c₀ * (B / (n : ℝ)) := by linarith
      have hcB_nn : 0 ≤ c₀ * (B / (n : ℝ)) := mul_nonneg hc₀.le (div_nonneg hB.le hn_pos.le)
      have hpow_exp : (censoredIncrement μF μG p t x_n + obsCdf μF μG p t) ^ (n - 1) ≤
          Real.exp (-(c₀ * B / 2)) := by
        calc _ ≤ (1 - c₀ * (B / (n : ℝ))) ^ (n - 1) := pow_le_pow_left₀ hsum_nn hsum_le (n - 1)
          _ ≤ Real.exp (-((n - 1 : ℕ) : ℝ) * (c₀ * (B / (n : ℝ)))) :=
              pow_one_sub_le_exp_neg hcB_nn (by linarith)
          _ ≤ Real.exp (-(c₀ * B / 2)) := by
              refine Real.exp_le_exp.mpr ?_
              have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              have hprod : c₀ * B / 2 ≤ ((n - 1 : ℕ) : ℝ) * (c₀ * (B / (n : ℝ))) := by
                calc c₀ * B / 2 = ((n : ℝ) / 2) * (c₀ * (B / (n : ℝ))) := by field_simp [hn_pos.ne']
                  _ ≤ ((n - 1 : ℕ) : ℝ) * (c₀ * (B / (n : ℝ))) :=
                      mul_le_mul_of_nonneg_right (by rw [hcast]; linarith) hcB_nn
              linarith
      calc errFn t ≤ 1 * ((n : ℝ) * (p * survivalFun μG t)) * Real.exp (-(c₀ * B / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hΦ_le _)
              (mul_nonneg hn_pos.le (mul_nonneg hp0.le (survivalFun_nonneg μG t))))
              hpow_exp (pow_nonneg hsum_nn _)
              (mul_nonneg zero_le_one (mul_nonneg hn_pos.le
                (mul_nonneg hp0.le (survivalFun_nonneg μG t))))
        _ = Real.exp (-(c₀ * B / 2)) * ((n : ℝ) * (p * survivalFun μG t)) := by ring
    have hmass_t : ∫ t in Set.Ioc a b, (n : ℝ) * (p * survivalFun μG t) ∂μF = W - w₀ := by
      have hdiff : jFun μF μG p b - jFun μF μG p a = W / (n : ℝ) - w₀ / (n : ℝ) := by
        linarith [ha_val, hb_val]
      rw [integral_const_mul, integral_const_mul, ← uncensoredIncrement_def,
        ← jFun_sub_jFun_eq μF μG hab, hdiff]
      field_simp [hn_pos.ne']
    calc ∫ t in Set.Ioc a b, errFn t ∂μF
        ≤ ∫ t in Set.Ioc a b, Real.exp (-(c₀ * B / 2)) * ((n : ℝ) * (p * survivalFun μG t)) ∂μF :=
          setIntegral_mono_on hint_err
            ((((integrable_survivalFun_measure μF μG).const_mul p).const_mul (n : ℝ)).const_mul _
              |>.integrableOn) measurableSet_Ioc hpt
      _ = Real.exp (-(c₀ * B / 2)) * (W - w₀) := by rw [integral_const_mul, hmass_t]
      _ ≤ W * Real.exp (-(c₀ * B / 2)) := by
          have : W - w₀ ≤ W := by linarith
          nlinarith [Real.exp_pos (-(c₀ * B / 2))]
  rw [hsplit, hmain_eq]
  exact ⟨by linarith, by linarith⟩

private lemma intervalIntegral_one_sub_div_pow (w₀ W : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ w in w₀..W, (1 - w / (n : ℝ)) ^ (n - 1) =
      (1 - w₀ / (n : ℝ)) ^ n - (1 - W / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hderiv : ∀ w ∈ Set.uIcc w₀ W,
      HasDerivAt (fun u : ℝ ↦ -(1 - u / (n : ℝ)) ^ n) ((1 - w / (n : ℝ)) ^ (n - 1)) w := by
    intro w _
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u / (n : ℝ)) (-(1 / (n : ℝ))) w := by
      simpa using ((hasDerivAt_id w).div_const (n : ℝ)).const_sub 1
    convert (h1.pow n).neg using 1; field_simp [hn_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub (continuous_id.div_const (n : ℝ))).pow (n - 1)).intervalIntegrable
      w₀ W)]
  ring

private lemma tendsto_one_sub_div_pow_exp (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-c))) := by
  simpa only [neg_div, sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-c)

end Case1GoodRectangle

/-! ### 3. Theorem 5.1 Case 1: Denominator Convergence, `Geometric(1/4)` Limit, and `Q_n →ᵖ 0` -/

section Case1Model

variable (μF μG : Measure ℝ) [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
  {p τG aG δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
  (hG : rightEndpoint μG = (τG : EReal)) (hFG : (τG : EReal) < rightEndpoint μF)
  (haG : 0 < aG)
  (hG_lin : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG))
  (hδ : 0 < δ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_cont : ContinuousAt f τG)
  (hf_pos : 0 < f τG)
  (hf_dens : μF.restrict (Set.Ioo (τG - δ) (τG + δ)) =
    (volume.restrict (Set.Ioo (τG - δ) (τG + δ))).withDensity
      (fun y ↦ ENNReal.ofReal (f y)))

include hp0 hp1 hG hFG haG hG_lin hδ hf_meas hf_cont hf_pos hf_dens in
private lemma uniform_rhoB_approx_case1
    {w₀ W B η : ℝ} (hw₀ : 0 < w₀) (hwW : w₀ < W) (hB : 0 < B) (hη : 0 < η)
    {t₁ t₂ : ℕ → ℝ}
    (ht_spec : ∀ᶠ n : ℕ in atTop,
      τG / 2 < t₁ n ∧ t₁ n < t₂ n ∧ t₂ n < τG ∧
        1 - jFun μF μG p (t₁ n) = W / (n : ℝ) ∧ 1 - jFun μF μG p (t₂ n) = w₀ / (n : ℝ) ∧
        (∀ t ∈ Set.Icc (t₁ n) (t₂ n),
          (w₀ / (2 * (p * aG * f τG / 2))) / (n : ℝ) ≤ (τG - t) ^ 2 ∧
            (τG - t) ^ 2 ≤ (2 * W / (p * aG * f τG / 2)) / (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Set.Ioc (t₁ n) (t₂ n) ×ˢ Set.Ioc (τG - B / (n : ℝ)) τG,
      z.2 < 2 * z.1 ∧ 3 * (n : ℝ) * (1 - jFun μF μG p z.1) ∈ Set.Icc (0 : ℝ) (3 * W) ∧
        |((n - 2 : ℕ) : ℝ) * rhoB μF μG p z.1 z.2 -
          3 * (n : ℝ) * (1 - jFun μF μG p z.1)| ≤ η := by
  let κ : ℝ := p * aG * f τG / 2
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hW_pos : 0 < W := hw₀.trans hwW
  have hτG_pos : 0 < τG := by
    have h0 := zero_lt_rightEndpoint μG; rw [hG] at h0; exact EReal.coe_lt_coe_iff.mp h0
  let η_q : ℝ := η * κ / (64 * W)
  obtain ⟨r_q, hr_q_pos, hr_q⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (one_sub_jFun_asymptotic μF μG hp0 hp1 hG hG_lin hδ hf_meas hf_cont hf_pos hf_dens)
    η_q (by dsimp only [η_q]; positivity)
  obtain ⟨_, _, z_G, hz_G_pos, htail_G⟩ :=
    censoredIncrement_tail_bounds μF μG hp0 hp1 hG hFG haG hG_lin
  have hg_anti : Antitone (fun t : ℝ ↦ 1 - jFun μF μG p t) := fun a b hab ↦ by
    linarith only [jFun_sub_jFun_eq μF μG (p := p) hab,
      uncensoredIncrement_nonneg μF μG hp0.le a b]
  let C_hi : ℝ := 2 * W / κ; let C_lo : ℝ := w₀ / (2 * κ)
  have hChi_pos : 0 < C_hi := by dsimp only [C_hi]; positivity
  have hClo_pos : 0 < C_lo := by dsimp only [C_lo]; positivity
  let M_num : ℝ := 3 * W + η; let K_den : ℝ := W + 2 * aG * B
  obtain ⟨N_big, hN_big⟩ := exists_nat_gt
    (max (max (B / z_G) (B ^ 2 / C_lo))
      (max (max (4 * C_hi / r_q ^ 2) ((16 * κ * B) ^ 2 * C_hi / η ^ 2))
        (max (2 * K_den) (max (8 * M_num * K_den / η) (16 * M_num / η)))))
  filter_upwards [ht_spec, eventually_ge_atTop (max N_big 3)] with n hts hn_max
  obtain ⟨ht1_half, ht12, ht2_tau, ht1_val, ht2_val, hquad_t⟩ := hts
  have hn3 : 3 ≤ n := (le_max_right N_big 3).trans hn_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt_big : max (max (B / z_G) (B ^ 2 / C_lo))
      (max (max (4 * C_hi / r_q ^ 2) ((16 * κ * B) ^ 2 * C_hi / η ^ 2))
        (max (2 * K_den) (max (8 * M_num * K_den / η) (16 * M_num / η)))) < (n : ℝ) :=
    hN_big.trans_le (mod_cast (le_max_left N_big 3).trans hn_max)
  have hgt1 : B / z_G < (n : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hgt_big
  have hgt2 : B ^ 2 / C_lo < (n : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hgt_big
  have hgt3 : 4 * C_hi / r_q ^ 2 < (n : ℝ) :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt hgt_big
  have hgt4 : (16 * κ * B) ^ 2 * C_hi / η ^ 2 < (n : ℝ) :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt hgt_big
  have hgt5 : 2 * K_den < (n : ℝ) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt hgt_big
  have hgt6 : 8 * M_num * K_den / η < (n : ℝ) :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans_lt hgt_big
  have hgt7 : 16 * M_num / η < (n : ℝ) :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans_lt hgt_big
  rintro ⟨t, x⟩ ⟨ht_mem, hx_mem⟩
  dsimp only
  have hlam_mem : 3 * (n : ℝ) * (1 - jFun μF μG p t) ∈ Set.Icc (0 : ℝ) (3 * W) := by
    have hg_nn : 0 ≤ 1 - jFun μF μG p t := sub_nonneg.mpr (jFun_mem_Icc μF μG hp0.le hp1 t).2
    have hg_le : 1 - jFun μF μG p t ≤ W / (n : ℝ) := by rw [← ht1_val]; exact hg_anti ht_mem.1.le
    refine ⟨by positivity, ?_⟩
    calc _ ≤ 3 * (n : ℝ) * (W / (n : ℝ)) := mul_le_mul_of_nonneg_left hg_le (by positivity)
      _ = 3 * W := by field_simp [hn_pos.ne']
  refine ⟨by linarith only [ht1_half, ht_mem.1, hx_mem.2], hlam_mem, ?_⟩
  let z_t : ℝ := τG - t; let z' : ℝ := τG - (2 * t - x)
  have hzt_pos : 0 < z_t := by dsimp only [z_t]; linarith only [ht_mem.2, ht2_tau]
  obtain ⟨hzt_sq_lo, hzt_sq_hi⟩ := hquad_t t ⟨ht_mem.1.le, ht_mem.2⟩
  change C_lo / (n : ℝ) ≤ z_t ^ 2 at hzt_sq_lo; change z_t ^ 2 ≤ C_hi / (n : ℝ) at hzt_sq_hi
  have hBn_lt_of_sq : ∀ u : ℝ, 0 < u → C_lo / (n : ℝ) ≤ u ^ 2 → B / (n : ℝ) < u := fun u hu hsq ↦ by
    have hsq_lt : (B / (n : ℝ)) ^ 2 < u ^ 2 := lt_of_lt_of_le (by
      rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
      have hmul := (div_lt_iff₀ hClo_pos).mp hgt2
      calc B ^ 2 * (n : ℝ) < ((n : ℝ) * C_lo) * (n : ℝ) := mul_lt_mul_of_pos_right hmul hn_pos
        _ = C_lo * (n : ℝ) ^ 2 := by ring) hsq
    by_contra hle; push Not at hle; exact hsq_lt.not_ge (pow_le_pow_left₀ hu.le hle 2)
  have hBn_lt_zt : B / (n : ℝ) < z_t := hBn_lt_of_sq z_t hzt_pos hzt_sq_lo
  have ht2_lt_xn : t₂ n < τG - B / (n : ℝ) := by
    linarith only [hBn_lt_of_sq (τG - t₂ n) (sub_pos.mpr ht2_tau)
      (hquad_t (t₂ n) ⟨ht12.le, le_rfl⟩).1]
  have ht_lt_x : t < x := (ht_mem.2.trans_lt ht2_lt_xn).trans hx_mem.1
  have hz'_eq : z' = 2 * z_t - (τG - x) := by dsimp only [z', z_t]; ring
  have htau_x_mem : 0 ≤ τG - x ∧ τG - x < B / (n : ℝ) :=
    ⟨sub_nonneg.mpr hx_mem.2, by linarith only [hx_mem.1]⟩
  have hz'_pos : 0 < z' := by linarith only [hz'_eq, htau_x_mem.2, hBn_lt_zt, hzt_pos]
  have hz'_le_2zt : z' ≤ 2 * z_t := by linarith only [hz'_eq, htau_x_mem.1]
  have h2zt_lt_rq : 2 * z_t < r_q := by
    have hsq : (2 * z_t) ^ 2 < r_q ^ 2 := by
      calc (2 * z_t) ^ 2 = 4 * z_t ^ 2 := by ring
        _ ≤ 4 * (C_hi / (n : ℝ)) := mul_le_mul_of_nonneg_left hzt_sq_hi (by norm_num)
        _ = 4 * C_hi / (n : ℝ) := (mul_div_assoc _ _ _).symm
        _ < r_q ^ 2 := by
            rw [div_lt_iff₀ hn_pos]; linarith only [(div_lt_iff₀ (sq_pos_of_pos hr_q_pos)).mp hgt3]
    by_contra hle; push Not at hle; exact hsq.not_ge (pow_le_pow_left₀ hr_q_pos.le hle 2)
  have hq_zt : |(1 - jFun μF μG p t) / z_t ^ 2 - κ| ≤ η_q := by
    have h1 := hr_q hzt_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hzt_pos]; linarith only [h2zt_lt_rq, hzt_pos])
    rw [Real.dist_eq, show τG - z_t = t by dsimp only [z_t]; ring] at h1; exact h1.le
  have hq_z' : |(1 - jFun μF μG p (2 * t - x)) / z' ^ 2 - κ| ≤ η_q := by
    have h1 := hr_q hz'_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hz'_pos]; exact hz'_le_2zt.trans_lt h2zt_lt_rq)
    rw [Real.dist_eq, show τG - z' = 2 * t - x by dsimp only [z']; ring] at h1; exact h1.le
  let A₁ : ℝ := (n : ℝ) * (1 - jFun μF μG p t)
  let A₂ : ℝ := (n : ℝ) * (1 - jFun μF μG p (2 * t - x))
  have hn_zt2 : (n : ℝ) * z_t ^ 2 ≤ C_hi := by
    rw [mul_comm]; exact (le_div_iff₀ hn_pos).mp hzt_sq_hi
  have hn_z'2 : (n : ℝ) * z' ^ 2 ≤ 4 * C_hi := by
    have hsq : z' ^ 2 ≤ 4 * z_t ^ 2 :=
      (pow_le_pow_left₀ hz'_pos.le hz'_le_2zt 2).trans_eq (by ring)
    calc (n : ℝ) * z' ^ 2 ≤ (n : ℝ) * (4 * z_t ^ 2) := mul_le_mul_of_nonneg_left hsq hn_pos.le
      _ = 4 * ((n : ℝ) * z_t ^ 2) := by ring
      _ ≤ 4 * C_hi := mul_le_mul_of_nonneg_left hn_zt2 (by norm_num)
  have herr_A1 : |A₁ - κ * ((n : ℝ) * z_t ^ 2)| ≤ η_q * C_hi := by
    rw [show A₁ - κ * ((n : ℝ) * z_t ^ 2) =
        ((1 - jFun μF μG p t) / z_t ^ 2 - κ) * ((n : ℝ) * z_t ^ 2) by
      dsimp only [A₁]; field_simp [(sq_pos_of_pos hzt_pos).ne'],
      abs_mul, abs_of_nonneg (mul_nonneg hn_pos.le (sq_nonneg z_t))]
    exact mul_le_mul hq_zt hn_zt2 (mul_nonneg hn_pos.le (sq_nonneg z_t)) (by positivity)
  have herr_A2 : |A₂ - κ * ((n : ℝ) * z' ^ 2)| ≤ η_q * (4 * C_hi) := by
    rw [show A₂ - κ * ((n : ℝ) * z' ^ 2) =
        ((1 - jFun μF μG p (2 * t - x)) / z' ^ 2 - κ) * ((n : ℝ) * z' ^ 2) by
      dsimp only [A₂]; field_simp [(sq_pos_of_pos hz'_pos).ne'],
      abs_mul, abs_of_nonneg (mul_nonneg hn_pos.le (sq_nonneg z'))]
    exact mul_le_mul hq_z' hn_z'2 (mul_nonneg hn_pos.le (sq_nonneg z')) (by positivity)
  have herr_mid : |κ * ((n : ℝ) * z' ^ 2) - 4 * (κ * ((n : ℝ) * z_t ^ 2))| ≤ η / 4 := by
    have heq : κ * ((n : ℝ) * z' ^ 2) - 4 * (κ * ((n : ℝ) * z_t ^ 2)) =
        -(κ * ((n : ℝ) * (τG - x)) * (z' + 2 * z_t)) := by
      have : z' ^ 2 - 4 * z_t ^ 2 = -(τG - x) * (z' + 2 * z_t) := by rw [hz'_eq]; ring
      calc _ = κ * (n : ℝ) * (z' ^ 2 - 4 * z_t ^ 2) := by ring
        _ = _ := by rw [this]; ring
    have hnx_le : (n : ℝ) * (τG - x) ≤ B := by
      rw [mul_comm]; exact ((lt_div_iff₀ hn_pos).mp htau_x_mem.2).le
    have hzt_small : 4 * κ * B * z_t ≤ η / 4 := by
      have hsq : (4 * κ * B * z_t) ^ 2 ≤ (η / 4) ^ 2 := by
        calc (4 * κ * B * z_t) ^ 2 = (16 * κ * B) ^ 2 * z_t ^ 2 / 16 := by ring
          _ ≤ (16 * κ * B) ^ 2 * (C_hi / (n : ℝ)) / 16 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hzt_sq_hi (sq_nonneg _)) (by norm_num)
          _ = ((16 * κ * B) ^ 2 * C_hi / (n : ℝ)) / 16 := by ring
          _ ≤ η ^ 2 / 16 := div_le_div_of_nonneg_right (by
              rw [div_le_iff₀ hn_pos]
              linarith only [((div_lt_iff₀ (sq_pos_of_pos hη)).mp hgt4).le]) (by norm_num)
          _ = (η / 4) ^ 2 := by ring
      by_contra hlt; push Not at hlt
      exact hsq.not_gt (pow_lt_pow_left₀ hlt (by positivity) (by norm_num))
    rw [heq, abs_neg, abs_of_nonneg
      (mul_nonneg (mul_nonneg hκ_pos.le (mul_nonneg hn_pos.le htau_x_mem.1))
        (by linarith only [hz'_pos, hzt_pos]))]
    calc κ * ((n : ℝ) * (τG - x)) * (z' + 2 * z_t) ≤ κ * B * (4 * z_t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnx_le hκ_pos.le) (by linarith only [hz'_le_2zt])
            (by linarith only [hz'_pos, hzt_pos]) (by positivity)
      _ = 4 * κ * B * z_t := by ring
      _ ≤ η / 4 := hzt_small
  have hnum_approx : |(A₂ - A₁) - 3 * A₁| ≤ η / 2 := by
    have hcomb : η_q * (4 * C_hi) + 4 * (η_q * C_hi) = η / 4 := by
      dsimp only [η_q, C_hi]; field_simp [hκ_pos.ne', hW_pos.ne']; ring
    rw [show (A₂ - A₁) - 3 * A₁ = (A₂ - κ * ((n : ℝ) * z' ^ 2)) +
        (κ * ((n : ℝ) * z' ^ 2) - 4 * (κ * ((n : ℝ) * z_t ^ 2))) +
        4 * (κ * ((n : ℝ) * z_t ^ 2) - A₁) by ring]
    have h4 : |4 * (κ * ((n : ℝ) * z_t ^ 2) - A₁)| = 4 * |A₁ - κ * ((n : ℝ) * z_t ^ 2)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sub_comm]
    linarith only [abs_add_le
      ((A₂ - κ * ((n : ℝ) * z' ^ 2)) + (κ * ((n : ℝ) * z' ^ 2) - 4 * (κ * ((n : ℝ) * z_t ^ 2))))
      (4 * (κ * ((n : ℝ) * z_t ^ 2) - A₁)),
      abs_add_le (A₂ - κ * ((n : ℝ) * z' ^ 2))
        (κ * ((n : ℝ) * z' ^ 2) - 4 * (κ * ((n : ℝ) * z_t ^ 2))),
      herr_A1, herr_A2, herr_mid, h4, hcomb]
  have hA2_sub_A1_eq : A₂ - A₁ = (n : ℝ) * uncensoredIncrement μF μG p (2 * t - x) t := by
    dsimp only [A₁, A₂]
    rw [← jFun_sub_jFun_eq μF μG (by linarith only [ht_lt_x] : 2 * t - x ≤ t)]; ring
  have hnum_le_M : |A₂ - A₁| ≤ M_num := by
    have h3A1_le : |3 * A₁| ≤ 3 * W := by
      dsimp only [A₁]; rw [← mul_assoc, abs_of_nonneg hlam_mem.1]; exact hlam_mem.2
    have htri : |A₂ - A₁| ≤ |(A₂ - A₁) - 3 * A₁| + |3 * A₁| := by
      simpa using abs_add_le ((A₂ - A₁) - 3 * A₁) (3 * A₁)
    change |A₂ - A₁| ≤ 3 * W + η; linarith only [htri, hnum_approx, h3A1_le, hη]
  let D : ℝ := censoredIncrement μF μG p t x + obsCdf μF μG p t
  have hD_le1 : D ≤ 1 := censoredIncrement_add_obsCdf_le_one μF μG hp0.le hp1 ht_lt_x.le
  have h1_sub_D : 1 - D ≤ K_den / (n : ℝ) := by
    have hpart_c : censoredIncrement μF μG p t τG =
        censoredIncrement μF μG p t x + censoredIncrement μF μG p x τG := by
      rw [censoredIncrement_def, censoredIncrement_def, censoredIncrement_def,
        ← Set.Ioc_union_Ioc_eq_Ioc ht_lt_x.le hx_mem.2,
        setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
            (Set.mem_Ioc.mp h1).2.not_gt (Set.mem_Ioc.mp h2).1) measurableSet_Ioc
          (integrable_improperSurvival_measure μF μG hp0.le hp1).integrableOn
          (integrable_improperSurvival_measure μF μG hp0.le hp1).integrableOn]
    have hj_eq := censoredIncrement_add_obsCdf_eq_jFun μF μG hp0.le hp1 hG
      (ht_mem.2.trans ht2_tau.le)
    have h1j : 1 - jFun μF μG p t ≤ W / (n : ℝ) := by rw [← ht1_val]; exact hg_anti ht_mem.1.le
    have hBn_mem : B / (n : ℝ) ∈ Set.Ioo (0 : ℝ) z_G := ⟨div_pos hB hn_pos, by
      rw [div_lt_iff₀ hn_pos]; linarith only [(div_lt_iff₀ hz_G_pos).mp hgt1]⟩
    have hc_x : censoredIncrement μF μG p x τG ≤ 2 * aG * (B / (n : ℝ)) := by
      refine (show censoredIncrement μF μG p x τG ≤ censoredIncrement μF μG p (τG - B / (n : ℝ)) τG
        by rw [censoredIncrement_def, censoredIncrement_def]
           exact setIntegral_mono_set
             (integrable_improperSurvival_measure μF μG hp0.le hp1).integrableOn
             (ae_of_all _ fun u ↦ improperSurvival_nonneg hp1 u)
             (Eventually.of_forall (Set.Ioc_subset_Ioc_left hx_mem.1.le))).trans
        (htail_G (B / (n : ℝ)) hBn_mem).2
    have h1D_eq : 1 - D = (1 - jFun μF μG p t) + censoredIncrement μF μG p x τG := by
      dsimp only [D]; linarith only [hpart_c, hj_eq]
    have h2aG : 2 * aG * (B / (n : ℝ)) = 2 * aG * B / (n : ℝ) := by ring
    dsimp only [K_den]; rw [h1D_eq, add_div]; linarith only [h1j, hc_x, h2aG]
  have hD_half : 1 / 2 ≤ D := by
    have hK_half : K_den / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos two_pos]; linarith only [hgt5]
    linarith only [h1_sub_D, hK_half]
  have hD_pos : 0 < D := by linarith only [hD_half]
  have ht_pos : 0 ≤ t := by have ht1 := ht_mem.1; linarith only [ht1_half, ht1, hτG_pos]
  have hrho_eq : (n : ℝ) * rhoB μF μG p t x = (A₂ - A₁) / D := by
    rw [rhoB_eq_div μF μG hp0.le hp1 ht_pos, ← uncensoredIncrement_def, mul_div_assoc',
      hA2_sub_A1_eq]
  have hrho_nn : 0 ≤ rhoB μF μG p t x := (rhoB_mem_unitInterval μF μG hp0.le hp1 t x).1
  have hM_nn : 0 ≤ M_num := by dsimp only [M_num]; positivity
  have hrho_le : rhoB μF μG p t x ≤ 2 * M_num / (n : ℝ) := by
    have h1 : (n : ℝ) * rhoB μF μG p t x ≤ 2 * M_num := by
      rw [hrho_eq]
      calc (A₂ - A₁) / D ≤ |A₂ - A₁| / D := div_le_div_of_nonneg_right (le_abs_self _) hD_pos.le
        _ ≤ M_num / (1 / 2) := div_le_div₀ hM_nn hnum_le_M (by norm_num) hD_half
        _ = 2 * M_num := by ring
    rwa [le_div_iff₀ hn_pos, mul_comm]
  have herr_n2 : |((n - 2 : ℕ) : ℝ) * rhoB μF μG p t x - (n : ℝ) * rhoB μF μG p t x| ≤ η / 4 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_two,
      show ((n : ℝ) - 2) * rhoB μF μG p t x - (n : ℝ) * rhoB μF μG p t x =
        -(2 * rhoB μF μG p t x) by ring, abs_neg, abs_of_nonneg (by positivity)]
    calc 2 * rhoB μF μG p t x ≤ 2 * (2 * M_num / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hrho_le two_pos.le
      _ = 4 * M_num / (n : ℝ) := by ring
      _ ≤ η / 4 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith only [((div_lt_iff₀ hη).mp hgt7).le]
  have herr_den : |(n : ℝ) * rhoB μF μG p t x - (A₂ - A₁)| ≤ η / 4 := by
    have hsub_eq : (A₂ - A₁) / D - (A₂ - A₁) = (A₂ - A₁) * (1 - D) / D := by
      field_simp [hD_pos.ne']
    rw [hrho_eq, hsub_eq, abs_div, abs_mul, abs_of_pos hD_pos,
      abs_of_nonneg (sub_nonneg.mpr hD_le1)]
    calc |A₂ - A₁| * (1 - D) / D ≤ M_num * (K_den / (n : ℝ)) / (1 / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hnum_le_M h1_sub_D (sub_nonneg.mpr hD_le1) hM_nn) (by norm_num) hD_half
      _ = 2 * M_num * K_den / (n : ℝ) := by ring
      _ ≤ η / 4 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith only [((div_lt_iff₀ hη).mp hgt6).le]
  rw [show ((n - 2 : ℕ) : ℝ) * rhoB μF μG p t x - 3 * (n : ℝ) * (1 - jFun μF μG p t) =
      (((n - 2 : ℕ) : ℝ) * rhoB μF μG p t x - (n : ℝ) * rhoB μF μG p t x) +
        ((n : ℝ) * rhoB μF μG p t x - (A₂ - A₁)) + ((A₂ - A₁) - 3 * A₁) by
    dsimp only [A₁]; ring]
  linarith only [abs_add_le
    ((((n - 2 : ℕ) : ℝ) * rhoB μF μG p t x - (n : ℝ) * rhoB μF μG p t x) +
      ((n : ℝ) * rhoB μF μG p t x - (A₂ - A₁))) ((A₂ - A₁) - 3 * A₁),
    abs_add_le (((n - 2 : ℕ) : ℝ) * rhoB μF μG p t x - (n : ℝ) * rhoB μF μG p t x)
      ((n : ℝ) * rhoB μF μG p t x - (A₂ - A₁)), herr_n2, herr_den, hnum_approx]

include hp0 hp1 hG haG hf_pos in
private lemma eventually_good_rect_mass_ge {w₀ W B ε : ℝ} (hw₀ : 0 < w₀) (hwW : w₀ < W)
    (hB : 0 < B) (hε : 0 < ε) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {z_G : ℝ} (hz_G_pos : 0 < z_G)
    (htail_G : ∀ z ∈ Set.Ioo (0 : ℝ) z_G,
      c₀ * z ≤ censoredIncrement μF μG p (τG - z) τG ∧
        censoredIncrement μF μG p (τG - z) τG ≤ 2 * aG * z)
    {t₁ t₂ : ℕ → ℝ}
    (ht_spec : ∀ᶠ n : ℕ in atTop,
      τG / 2 < t₁ n ∧ t₁ n < t₂ n ∧ t₂ n < τG ∧
        1 - jFun μF μG p (t₁ n) = W / (n : ℝ) ∧ 1 - jFun μF μG p (t₂ n) = w₀ / (n : ℝ) ∧
        (∀ t ∈ Set.Icc (t₁ n) (t₂ n),
          (w₀ / (2 * (p * aG * f τG / 2))) / (n : ℝ) ≤ (τG - t) ^ 2 ∧
            (τG - t) ^ 2 ≤ (2 * W / (p * aG * f τG / 2)) / (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 0 ≤ t₁ n ∧ t₁ n ≤ t₂ n ∧ t₂ n ≤ τG - B / (n : ℝ) ∧
      1 - jFun μF μG p (t₁ n) = W / (n : ℝ) ∧ 1 - jFun μF μG p (t₂ n) = w₀ / (n : ℝ) ∧
      c₀ * (B / (n : ℝ)) ≤ censoredIncrement μF μG p (τG - B / (n : ℝ)) τG ∧
      Real.exp (-w₀) - Real.exp (-W) - W * Real.exp (-(c₀ * B / 2)) - ε <
        (jointMaxLawMeasure μF μG p n).real
          (Set.Ioc (t₁ n) (t₂ n) ×ˢ Set.Ioc (τG - B / (n : ℝ)) τG) := by
  let κ : ℝ := p * aG * f τG / 2
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hτG_pos : 0 < τG := by
    have h0 := zero_lt_rightEndpoint μG; rw [hG] at h0; exact EReal.coe_lt_coe_iff.mp h0
  obtain ⟨N_geom, hN_geom⟩ := exists_nat_gt (max (B / z_G) (B ^ 2 / (w₀ / (2 * κ))))
  have hpow := (tendsto_iff_norm_sub_tendsto_zero.mp
    ((tendsto_one_sub_div_pow_exp w₀).sub (tendsto_one_sub_div_pow_exp W))).eventually
    (gt_mem_nhds hε)
  filter_upwards [ht_spec, hpow, eventually_ge_atTop (max N_geom 2)] with n hts hpow_n hn_max
  obtain ⟨ht1_half, ht12, ht2_tau, ht1_val, ht2_val, hquad_t⟩ := hts
  have hn2 : 2 ≤ n := (le_max_right N_geom 2).trans hn_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt_big : max (B / z_G) (B ^ 2 / (w₀ / (2 * κ))) < (n : ℝ) :=
    hN_geom.trans_le (mod_cast (le_max_left N_geom 2).trans hn_max)
  have hBn_zG : B / (n : ℝ) ∈ Set.Ioo (0 : ℝ) z_G := ⟨div_pos hB hn_pos, by
    rw [div_lt_iff₀ hn_pos]
    linarith [(div_lt_iff₀ hz_G_pos).mp ((le_max_left _ _).trans_lt hgt_big)]⟩
  have ht2_le_xn : t₂ n ≤ τG - B / (n : ℝ) := by
    obtain ⟨hsq2, _⟩ := hquad_t (t₂ n) ⟨ht12.le, le_rfl⟩
    have hClo_pos : 0 < w₀ / (2 * κ) := by positivity
    have hsq_lt : (B / (n : ℝ)) ^ 2 < (τG - t₂ n) ^ 2 := lt_of_lt_of_le (by
      rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
      have hmul := (div_lt_iff₀ hClo_pos).mp ((le_max_right _ _).trans_lt hgt_big)
      nlinarith) hsq2
    have hpos2 : 0 < τG - t₂ n := sub_pos.mpr ht2_tau
    have hlt_sub : B / (n : ℝ) < τG - t₂ n := by nlinarith [div_pos hB hn_pos]
    linarith
  have hrect := rect_integral_poissProb_approx μF μG hp0 hp1 hG hc₀ hB hw₀ hwW hn2
    (by linarith : 0 ≤ t₁ n) ht12.le ht2_le_xn ht1_val ht2_val (htail_G (B / (n : ℝ)) hBn_zG).1
    (Φ := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  simp only [one_mul, intervalIntegral_one_sub_div_pow w₀ W (by omega : 1 ≤ n),
    setIntegral_const, smul_eq_mul, mul_one] at hrect
  rw [Real.norm_eq_abs, abs_lt] at hpow_n
  exact ⟨hn2, by linarith, ht12.le, ht2_le_xn, ht1_val, ht2_val, (htail_G _ hBn_zG).1,
    by linarith [hrect.1, hpow_n.1]⟩

include hp0 hp1 hG hFG haG hG_lin hδ hf_meas hf_cont hf_pos hf_dens in
/-- Denominator convergence in Theorem 5.1 Case 1 (`\label{FGQ}`, `\label{thQ2}`):
when $\tau_G < \tau_F$, $\overline{G}(\tau_G - z)/z \to a_G > 0$, and $F$ has continuous positive
density $f(\tau_G) > 0$ near $\tau_G$, $D_n = P(0 < M_u(n) < M(n)) \to 1$. -/
theorem tendsto_denomFn_one_case1 :
    Tendsto (fun n : ℕ ↦ denomFn μF μG p n) atTop (𝓝 1) := by
  obtain ⟨c₀, hc₀, z_G, hz_G_pos, htail_G⟩ :=
    censoredIncrement_tail_bounds μF μG hp0 hp1 hG hFG haG hG_lin
  rw [Metric.tendsto_atTop]
  intro ε hε
  let w₀ : ℝ := min (1 / 2) (ε / 8)
  have hw₀_pos : 0 < w₀ := lt_min (by norm_num) (by positivity)
  have hw₀_err : 1 - Real.exp (-w₀) < ε / 4 := by
    linarith [Real.add_one_le_exp (-w₀), min_le_right (1 / 2 : ℝ) (ε / 8)]
  obtain ⟨W₂, hW₂⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
      (gt_mem_nhds (by positivity : 0 < ε / 4)))
  let W : ℝ := max 2 W₂
  have hW_gt1 : 1 < W := by linarith [le_max_left (2 : ℝ) W₂]
  have hW_exp : Real.exp (-W) < ε / 4 := hW₂ W (le_max_right 2 W₂)
  have hwW : w₀ < W := ((min_le_left _ _).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)).trans hW_gt1
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_id.const_mul_atTop hc₀).atTop_div_const two_pos))).eventually
      (gt_mem_nhds (by positivity : 0 < ε / (4 * W))))
  let B : ℝ := max 1 B₁
  have hB_pos : 0 < B := by linarith [le_max_left (1 : ℝ) B₁]
  have hB_err : W * Real.exp (-(c₀ * B / 2)) < ε / 4 := by
    have hW_pos : 0 < W := zero_lt_one.trans hW_gt1
    calc W * Real.exp (-(c₀ * B / 2)) < W * (ε / (4 * W)) :=
          mul_lt_mul_of_pos_left (hB₁ B (le_max_right 1 B₁)) hW_pos
      _ = ε / 4 := by field_simp [hW_pos.ne']
  obtain ⟨t₁, t₂, ht_spec⟩ := exists_good_thresholds_case1 μF μG hp0 hp1 hG haG hG_lin
    hδ hf_meas hf_cont hf_pos hf_dens hw₀_pos hwW
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_good_rect_mass_ge μF μG hp0 hp1 hG haG hf_pos
      hw₀_pos hwW hB_pos (by positivity : 0 < ε / 4) hc₀ hz_G_pos htail_G ht_spec)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn2, _, _, _, _, _, _, hmass⟩ := hN n hn
  let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0.le hp1
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0.le hp1 n
  have hG_le_D : (jointMaxLawMeasure μF μG p n).real
      (Set.Ioc (t₁ n) (t₂ n) ×ˢ Set.Ioc (τG - B / (n : ℝ)) τG) ≤ denomFn μF μG p n := by
    rw [← denomFn_eq_measureReal_event μF μG hp0.le hp1 n,
      ← jointMaxLawMeasure_eq_map_restrict μF μG hp0.le hp1 hn2,
      map_measureReal_apply (measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime)
        (measurableSet_Ioc.prod measurableSet_Ioc),
      measureReal_restrict_apply
        ((measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime)
          (measurableSet_Ioc.prod measurableSet_Ioc))]
    exact measureReal_mono fun _ h ↦ h.2
  have hD_le1 : denomFn μF μG p n ≤ 1 := by
    rw [← denomFn_eq_measureReal_event μF μG hp0.le hp1 n]; exact measureReal_le_one
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hD_le1)]
  linarith [hmass, hG_le_D, hw₀_err, hW_exp, hB_err]

include hp0 hp1 hG hFG haG hG_lin hδ hf_meas hf_cont hf_pos hf_dens in
private lemma tendsto_prob_event_followupCount_case1 (k : ℕ) :
    Tendsto (fun n : ℕ ↦
        (sampleMeasure n μF μG p).real
          {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
            followupCount ω = k})
      atTop (𝓝 ((1 / 4 : ℝ) * (3 / 4) ^ k)) := by
  obtain ⟨c₀, hc₀, z_G, hz_G_pos, htail_G⟩ :=
    censoredIncrement_tail_bounds μF μG hp0 hp1 hG hFG haG hG_lin
  rw [Metric.tendsto_atTop]
  intro ε hε
  let w₀ : ℝ := min (1 / 2) (ε / 24)
  have hw₀_pos : 0 < w₀ := lt_min (by norm_num) (by positivity)
  have hw₀_err : 1 - Real.exp (-w₀) < ε / 12 := by
    linarith [Real.add_one_le_exp (-w₀), min_le_right (1 / 2 : ℝ) (ε / 24)]
  have hcont_pe : Continuous (fun w : ℝ ↦ poissProb (3 * w) k * Real.exp (-w)) := by
    change Continuous fun w : ℝ ↦
      (Real.exp (-(3 * w)) * (3 * w) ^ k / (k.factorial : ℝ)) * Real.exp (-w)
    fun_prop
  have hw₀_int : ∫ w in (0 : ℝ)..w₀, poissProb (3 * w) k * Real.exp (-w) < ε / 12 := by
    calc ∫ w in (0 : ℝ)..w₀, poissProb (3 * w) k * Real.exp (-w)
        ≤ ∫ _ in (0 : ℝ)..w₀, (1 : ℝ) := intervalIntegral.integral_mono_on hw₀_pos.le
          (hcont_pe.intervalIntegrable 0 w₀) (continuous_const.intervalIntegrable 0 w₀)
          fun w hw ↦ by
            have h1 := poissProb_le_one (by linarith [hw.1] : 0 ≤ 3 * w) k
            have h2 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw.1])
            nlinarith [poissProb_nonneg (by linarith [hw.1] : 0 ≤ 3 * w) k, Real.exp_pos (-w)]
      _ = w₀ := by simp
      _ < ε / 12 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨W₂, hW₂⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
      (gt_mem_nhds (by positivity : 0 < ε / 12)))
  obtain ⟨W₃, hW₃⟩ := eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_integral_poissProb_exp_top k)).eventually
      (gt_mem_nhds (by positivity : 0 < ε / 12)))
  let W : ℝ := max 2 (max W₂ W₃)
  have hW_gt1 : 1 < W := by linarith [le_max_left (2 : ℝ) (max W₂ W₃)]
  have hW_exp : Real.exp (-W) < ε / 12 := hW₂ W ((le_max_left W₂ W₃).trans (le_max_right 2 _))
  have hW_top : |(∫ w in (0 : ℝ)..W, poissProb (3 * w) k * Real.exp (-w)) -
      (1 / 4 : ℝ) * (3 / 4) ^ k| < ε / 12 := by
    simpa [Real.norm_eq_abs] using hW₃ W ((le_max_right W₂ W₃).trans (le_max_right 2 _))
  have hwW : w₀ < W := ((min_le_left _ _).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)).trans hW_gt1
  have hW_pos : 0 < W := zero_lt_one.trans hW_gt1
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_id.const_mul_atTop hc₀).atTop_div_const two_pos))).eventually
      (gt_mem_nhds (by positivity : 0 < ε / (12 * W))))
  let B : ℝ := max 1 B₁
  have hB_pos : 0 < B := by linarith [le_max_left (1 : ℝ) B₁]
  have hB_err : W * Real.exp (-(c₀ * B / 2)) < ε / 12 := by
    calc W * Real.exp (-(c₀ * B / 2)) < W * (ε / (12 * W)) :=
          mul_lt_mul_of_pos_left (hB₁ B (le_max_right 1 B₁)) hW_pos
      _ = ε / 12 := by field_simp [hW_pos.ne']
  obtain ⟨N_bin, η_bin, hη_bin_pos, hbin_unif⟩ :=
    uniform_binomial_sub_poissProb_le k (M := 3 * W) (η := ε / 12) (by positivity) (by positivity)
  obtain ⟨t₁, t₂, ht_spec⟩ := exists_good_thresholds_case1 μF μG hp0 hp1 hG haG hG_lin
    hδ hf_meas hf_cont hf_pos hf_dens hw₀_pos hwW
  have hrect_ev := eventually_good_rect_mass_ge μF μG hp0 hp1 hG haG hf_pos
    hw₀_pos hwW hB_pos (by positivity : 0 < ε / 12) hc₀ hz_G_pos htail_G ht_spec
  have hrho_ev := uniform_rhoB_approx_case1 μF μG hp0 hp1 hG hFG haG hG_lin hδ hf_meas hf_cont
    hf_pos hf_dens hw₀_pos hwW hB_pos hη_bin_pos ht_spec
  have hint_ev := (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_integral_poissProb_exp k (a := w₀) (b := W) hw₀_pos.le hwW.le
      (Eventually.of_forall fun _ ↦ hw₀_pos.le) (Eventually.of_forall fun _ ↦ hwW.le)
      tendsto_const_nhds tendsto_const_nhds)).eventually (gt_mem_nhds (by positivity : 0 < ε / 12))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hrect_ev.and (hrho_ev.and (hint_ev.and (eventually_ge_atTop (max (N_bin + 2) 3)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨hn2, ht1_nn, ht12, ht2_le_xn, ht1_val, ht2_val, htail_n, hG_mass⟩,
    hrho_n, hint_close, hn_max⟩ := hN n hn
  have hn3 : 3 ≤ n := (le_max_right _ 3).trans hn_max
  have hn_bin_sub : N_bin ≤ n - 2 := by have := (le_max_left (N_bin + 2) 3).trans hn_max; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0.le hp1
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0.le hp1 n
  let G_n : Set (ℝ × ℝ) := Set.Ioc (t₁ n) (t₂ n) ×ˢ Set.Ioc (τG - B / (n : ℝ)) τG
  have hG_meas : MeasurableSet G_n := measurableSet_Ioc.prod measurableSet_Ioc
  have htot_eq : (sampleMeasure n μF μG p).real
      {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
        followupCount ω = k} =
      ∫ z, (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k}
        ∂(jointMaxLawMeasure μF μG p n) := by
    have hset : {ω : Fin n → (ℝ × Bool) × ℝ |
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
          followupCount ω = k} =
        {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ (Set.univ : Set (ℝ × ℝ)) ∧
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
          followupCount ω = k} := by ext ω; simp
    rw [hset, measureReal_followupCount_eq_of_mem μF μG hp0.le hp1 (by omega : 2 < n)
      MeasurableSet.univ, setIntegral_univ]
  have hint_bin : Integrable
      (fun z : ℝ × ℝ ↦ (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k})
      (jointMaxLawMeasure μF μG p n) :=
    Integrable.of_bound ((measurable_binomial_real_singleton (n - 2) k).comp
      (measurable_rhoUnit μF μG hp0.le hp1)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hsplit_G := (MeasureTheory.integral_add_compl hG_meas hint_bin).symm
  have hcompl_nn : 0 ≤ ∫ z in G_nᶜ, (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k}
      ∂(jointMaxLawMeasure μF μG p n) :=
    setIntegral_nonneg hG_meas.compl fun _ _ ↦ measureReal_nonneg
  have hcompl_le : (∫ z in G_nᶜ, (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k}
      ∂(jointMaxLawMeasure μF μG p n)) ≤ (jointMaxLawMeasure μF μG p n).real G_nᶜ :=
    (setIntegral_mono_on hint_bin.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
      hG_meas.compl fun _ _ ↦ measureReal_le_one).trans_eq (by simp)
  have huniv_le1 : (jointMaxLawMeasure μF μG p n).real Set.univ ≤ 1 := by
    rw [← jointMaxLawMeasure_eq_map_restrict μF μG hp0.le hp1 hn2,
      map_measureReal_apply (measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime)
        MeasurableSet.univ,
      measureReal_restrict_apply
        ((measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime) MeasurableSet.univ)]
    exact measureReal_le_one
  have hcompl_small : (jointMaxLawMeasure μF μG p n).real G_nᶜ < 4 * (ε / 12) := by
    linarith [measureReal_compl (μ := jointMaxLawMeasure μF μG p n) hG_meas,
      huniv_le1, hG_mass, hw₀_err, hW_exp, hB_err]
  let Φ_k : ℝ → ℝ := fun u ↦ poissProb (3 * (n : ℝ) * max u 0) k
  have hΦ_k_cont : Continuous Φ_k := by
    change Continuous fun u : ℝ ↦
      Real.exp (-(3 * (n : ℝ) * max u 0)) * (3 * (n : ℝ) * max u 0) ^ k / (k.factorial : ℝ)
    fun_prop
  have hΦ_k_nn (u : ℝ) : 0 ≤ Φ_k u :=
    poissProb_nonneg (mul_nonneg (by positivity) (le_max_right u 0)) k
  have hΦ_k_le1 (u : ℝ) : Φ_k u ≤ 1 :=
    poissProb_le_one (mul_nonneg (by positivity) (le_max_right u 0)) k
  have hG_poiss_diff :
      |(∫ z in G_n, (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k}
          ∂(jointMaxLawMeasure μF μG p n)) -
        (∫ z in G_n, Φ_k (1 - jFun μF μG p z.1) ∂(jointMaxLawMeasure μF μG p n))| ≤ ε / 12 := by
    have hint_Φ : IntegrableOn (fun z : ℝ × ℝ ↦ Φ_k (1 - jFun μF μG p z.1)) G_n
        (jointMaxLawMeasure μF μG p n) :=
      Integrable.integrableOn (Integrable.of_bound ((hΦ_k_cont.measurable.comp
        (measurable_const.sub (continuous_jFun μF μG p).measurable)).comp
        measurable_fst).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (hΦ_k_nn _)]; exact hΦ_k_le1 _))
    rw [← MeasureTheory.integral_sub hint_bin.integrableOn hint_Φ, ← Real.norm_eq_abs]
    calc ‖∫ z in G_n, ((binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k} -
            Φ_k (1 - jFun μF μG p z.1)) ∂(jointMaxLawMeasure μF μG p n)‖
        ≤ ∫ z in G_n, ‖(binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k} -
            Φ_k (1 - jFun μF μG p z.1)‖ ∂(jointMaxLawMeasure μF μG p n) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in G_n, (ε / 12) ∂(jointMaxLawMeasure μF μG p n) := by
          refine setIntegral_mono_on (hint_bin.integrableOn.sub hint_Φ).norm
            (integrableOn_const (hs := measure_ne_top _ _)) hG_meas fun z hz ↦ ?_
          obtain ⟨hx_2t, hlam_mem, hdiff_rho⟩ := hrho_n z hz
          have hj_nn : 0 ≤ 1 - jFun μF μG p z.1 :=
            sub_nonneg.mpr (jFun_mem_Icc μF μG hp0.le hp1 z.1).2
          rw [Real.norm_eq_abs, rhoUnit_of_lt μF μG p hx_2t,
            show Φ_k (1 - jFun μF μG p z.1) = poissProb (3 * (n : ℝ) * (1 - jFun μF μG p z.1)) k
              by dsimp only [Φ_k]; rw [max_eq_left hj_nn]]
          refine hbin_unif (n - 2) hn_bin_sub (rhoBUnit μF μG p z.1 z.2)
            (3 * (n : ℝ) * (1 - jFun μF μG p z.1)) hlam_mem ?_
          rwa [coe_rhoBUnit μF μG hp0.le hp1]
      _ = (ε / 12) * (jointMaxLawMeasure μF μG p n).real G_n := by simp [mul_comm]
      _ ≤ (ε / 12) * 1 := mul_le_mul_of_nonneg_left
          ((measureReal_mono (Set.subset_univ G_n)).trans huniv_le1) (by positivity)
      _ = ε / 12 := mul_one _
  have hG_rect_Φ := rect_integral_poissProb_approx μF μG hp0 hp1 hG hc₀ hB_pos hw₀_pos hwW hn2
    ht1_nn ht12 ht2_le_xn ht1_val ht2_val htail_n (Φ := Φ_k) hΦ_k_cont hΦ_k_nn hΦ_k_le1
  have hΦ_k_simp : (∫ w in w₀..W, Φ_k (w / (n : ℝ)) * (1 - w / (n : ℝ)) ^ (n - 1)) =
      ∫ w in w₀..W, poissProb (3 * w) k * (1 - w / (n : ℝ)) ^ (n - 1) := by
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [Set.uIcc_of_le hwW.le] at hw; dsimp only [Φ_k]
    rw [max_eq_left (div_nonneg (hw₀_pos.le.trans hw.1) hn_pos.le)]; congr 2
    field_simp [hn_pos.ne']
  rw [hΦ_k_simp] at hG_rect_Φ; rw [Real.norm_eq_abs] at hint_close
  have hsplit_0W := (intervalIntegral.integral_add_adjacent_intervals
    (hcont_pe.intervalIntegrable (μ := volume) 0 w₀)
    (hcont_pe.intervalIntegrable (μ := volume) w₀ W)).symm
  have hw₀_int_nn : 0 ≤ ∫ w in (0 : ℝ)..w₀, poissProb (3 * w) k * Real.exp (-w) :=
    intervalIntegral.integral_nonneg hw₀_pos.le fun w hw ↦
      mul_nonneg (poissProb_nonneg (by linarith [hw.1]) k) (Real.exp_pos _).le
  rw [Real.dist_eq, htot_eq, hsplit_G, abs_lt]
  constructor <;>
    linarith [hcompl_nn, hcompl_le, hcompl_small, (abs_le.mp hG_poiss_diff).1,
      (abs_le.mp hG_poiss_diff).2, hG_rect_Φ.1, hG_rect_Φ.2, hB_err,
      (abs_lt.mp hint_close).1, (abs_lt.mp hint_close).2, hsplit_0W,
      hw₀_int_nn, hw₀_int, (abs_lt.mp hW_top).1, (abs_lt.mp hW_top).2]

include hp0 hp1 hG hFG haG hG_lin hδ hf_meas hf_cont hf_pos hf_dens in
/-- Theorem 5.1 Case 1 (`\label{thQ2}`, `\label{q00}`): unconditional convergence of the follow-up
count point mass $P(n Q_n = k) \to \frac{1}{4}(3/4)^k$ for every $k \in \mathbb{N}$. -/
theorem tendsto_measureReal_followupCount_case1 (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (sampleMeasure n μF μG p).real {ω | followupCount ω = k})
      atTop (𝓝 ((1 / 4 : ℝ) * (3 / 4) ^ k)) := by
  have hmain := tendsto_prob_event_followupCount_case1 μF μG hp0 hp1 hG hFG haG hG_lin hδ
    hf_meas hf_cont hf_pos hf_dens k
  have hD := tendsto_denomFn_one_case1 μF μG hp0 hp1 hG hFG haG hG_lin hδ
    hf_meas hf_cont hf_pos hf_dens
  have hdiff_zero :
      Tendsto (fun n : ℕ ↦
          (sampleMeasure n μF μG p).real {ω | followupCount ω = k} -
            (sampleMeasure n μF μG p).real
              {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
                followupCount ω = k})
        atTop (𝓝 0) := by
    have h1D : Tendsto (fun n : ℕ ↦ (1 : ℝ) - denomFn μF μG p n) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hD
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1D
      (fun n ↦ ?_) (fun n ↦ ?_)
    · have _ := isProbabilityMeasure_sampleMeasure n μF μG hp0.le hp1
      rw [sub_nonneg]; exact measureReal_mono fun _ h ↦ h.2.2
    · have _ := isProbabilityMeasure_sampleMeasure n μF μG hp0.le hp1
      let E : Set (Fin n → (ℝ × Bool) × ℝ) :=
        {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}
      have hE_meas : MeasurableSet E :=
        (measurableSet_lt measurable_const measurable_sampleMaxUncensored).inter
          (measurableSet_lt measurable_sampleMaxUncensored measurable_sampleMaxTime)
      have hle : (sampleMeasure n μF μG p).real {ω | followupCount ω = k} ≤
          (sampleMeasure n μF μG p).real
              {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
                followupCount ω = k} + (sampleMeasure n μF μG p).real Eᶜ :=
        (measureReal_mono fun ω hω ↦
          if hE : ω ∈ E then Or.inl ⟨hE.1, hE.2, hω⟩ else Or.inr hE).trans
          (measureReal_union_le _ _)
      rw [measureReal_compl hE_meas, probReal_univ,
        denomFn_eq_measureReal_event μF μG hp0.le hp1 n] at hle
      linarith
  simpa using hmain.add hdiff_zero

include hp0 hp1 hG hFG haG hG_lin hδ hf_meas hf_cont hf_pos hf_dens in
/-- Theorem 5.1 Case 1 (`\label{thQ2}`, `\label{q00}`): conditional convergence of $n Q_n$ given
$\{0 < M_u(n) < M(n)\}$ to $\mathrm{Geometric}(1/4)$. -/
theorem tendsto_cond_followupCount_case1 (k : ℕ) :
    Tendsto (fun n : ℕ ↦
        (cond (sampleMeasure n μF μG p)
            {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}).real
          {ω | followupCount ω = k})
      atTop (𝓝 ((1 / 4 : ℝ) * (3 / 4) ^ k)) := by
  have hnum := tendsto_prob_event_followupCount_case1 μF μG hp0 hp1 hG hFG haG hG_lin hδ
    hf_meas hf_cont hf_pos hf_dens k
  have hD := tendsto_denomFn_one_case1 μF μG hp0 hp1 hG hFG haG hG_lin hδ
    hf_meas hf_cont hf_pos hf_dens
  have hquot : Tendsto (fun n : ℕ ↦
      ((sampleMeasure n μF μG p).real
          {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
            followupCount ω = k}) / denomFn μF μG p n)
      atTop (𝓝 ((1 / 4 : ℝ) * (3 / 4) ^ k)) := by
    have hdiv := hnum.div hD one_ne_zero; rwa [div_one] at hdiv
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 3,
    hD.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn3 hD_pos
  rw [cond_followupCount_eq μF μG hp0.le hp1 (by omega : 2 < n) (by linarith),
    finiteSampleA_add_finiteSampleB μF μG hp0.le hp1 n k]
  have hset : {ω : Fin n → (ℝ × Bool) × ℝ |
        0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
        followupCount ω = k} =
      {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ (Set.univ : Set (ℝ × ℝ)) ∧
        0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
        followupCount ω = k} := by ext ω; simp
  rw [hset, measureReal_followupCount_eq_of_mem μF μG hp0.le hp1 (by omega : 2 < n)
    MeasurableSet.univ, setIntegral_univ]

include hp0 hp1 hG hFG haG hG_lin hδ hf_meas hf_cont hf_pos hf_dens in
/-- Theorem 5.1 Case 1 (`\label{q00}`): conditional convergence $P(n Q_n = k \mid 0 < M_u(n) < M(n))
\to \frac{1}{4}(3/4)^k$ stated directly in terms of `(n : ℝ) * followupStat ω = (k : ℝ)`. -/
theorem tendsto_cond_followupStat_case1 (k : ℕ) :
    Tendsto (fun n : ℕ ↦
        (cond (sampleMeasure n μF μG p)
            {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}).real
          {ω | (n : ℝ) * followupStat ω = (k : ℝ)})
      atTop (𝓝 ((1 / 4 : ℝ) * (3 / 4) ^ k)) := by
  refine (tendsto_cond_followupCount_case1 μF μG hp0 hp1 hG hFG haG hG_lin hδ
    hf_meas hf_cont hf_pos hf_dens k).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1; ext ω
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [Set.mem_ofPred_eq, followupStat_def]; rw [mul_div_cancel₀ _ hn0, Nat.cast_inj]

/-! ### 4. Remark (i): Infinite-Sample Coupling, Weak Convergence, and `Q_n →ᵖ 0` -/

/-- Canonical infinite-sample i.i.d. product measure on `ℕ → (ℝ × Bool) × ℝ` realizing an infinite
sequence of cure-model observations `(S_i, B_i, U_i)_{i ≥ 1}`. -/
def infiniteSampleMeasure (μF μG : Measure ℝ) (p : ℝ) : Measure (ℕ → (ℝ × Bool) × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ indivMeasure μF μG p

/-- Definitional unfolding of `infiniteSampleMeasure`. -/
theorem infiniteSampleMeasure_def (μF μG : Measure ℝ) (p : ℝ) :
    infiniteSampleMeasure μF μG p = Measure.infinitePi fun _ : ℕ ↦ indivMeasure μF μG p := rfl

theorem isProbabilityMeasure_infiniteSampleMeasure (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (infiniteSampleMeasure μF μG p) := by
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  rw [infiniteSampleMeasure_def]; infer_instance

/-- Prefix projection from the infinite sequence space `ℕ → (ℝ × Bool) × ℝ` onto the first `n`
observations `Fin n → (ℝ × Bool) × ℝ`. -/
def prefixSample (n : ℕ) (ω : ℕ → (ℝ × Bool) × ℝ) : Fin n → (ℝ × Bool) × ℝ := fun i ↦ ω i.1

/-- Definitional unfolding of `prefixSample`. -/
theorem prefixSample_def (n : ℕ) (ω : ℕ → (ℝ × Bool) × ℝ) :
    prefixSample n ω = fun i : Fin n ↦ ω i.1 := rfl

@[fun_prop]
theorem measurable_prefixSample (n : ℕ) : Measurable (prefixSample n) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-- Pushing forward `infiniteSampleMeasure` by `prefixSample n` recovers `sampleMeasure n`. -/
theorem map_prefixSample_infiniteSampleMeasure (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (infiniteSampleMeasure μF μG p).map (prefixSample n) = sampleMeasure n μF μG p := by
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  rw [infiniteSampleMeasure_def, sampleMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_prefixSample n) (MeasurableSet.univ_pi hs)]
  have hpre : prefixSample n ⁻¹' (Set.univ.pi s) =
      ((Finset.univ.image (Fin.val : Fin n → ℕ) : Finset ℕ) : Set ℕ).pi
        (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      prefixSample_def]
    exact ⟨fun h i ↦ by rw [dite_eq_left i.2]; exact h i,
      fun h i ↦ by have hi := h i; rwa [dite_eq_left i.2] at hi⟩
  rw [hpre, Measure.infinitePi_pi _ (fun k _ ↦
      if hk : k < n then by rw [dite_eq_left hk]; exact hs ⟨k, hk⟩
      else by rw [dite_eq_right hk]; exact MeasurableSet.univ),
    Finset.prod_image (fun a _ b _ h ↦ Fin.ext h)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [dite_eq_left i.2]

include hp0 hp1 hG hFG haG hG_lin hδ hf_meas hf_cont hf_pos hf_dens in
/-- Remark (i) after Theorem 5.1 (l. 1539): tail probabilities $P(|Q_n| \ge \varepsilon) \to 0$
for every $\varepsilon > 0$ under Case 1 ($\tau_G < \tau_F$). -/
theorem tendsto_measureReal_followupStat_ge_zero_case1 {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (sampleMeasure n μF μG p).real {ω | ε ≤ |followupStat ω|})
      atTop (𝓝 0) := by
  have hsum : HasSum (fun j : ℕ ↦ (1 / 4 : ℝ) * (3 / 4) ^ j) 1 := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num)).mul_left (1 / 4 : ℝ) using 1; norm_num
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp hsum.tendsto_sum_nat).eventually
      (gt_mem_nhds (half_pos hη)))
  have hM_sum : 1 - (∑ k ∈ Finset.range M, (1 / 4 : ℝ) * (3 / 4) ^ k) < η / 2 := by
    have h1 := hM M le_rfl; rw [Real.norm_eq_abs, abs_sub_comm] at h1
    exact (le_abs_self _).trans_lt h1
  have hlim_fin := tendsto_finsetSum (Finset.range M) fun k _ ↦
    tendsto_measureReal_followupCount_case1 μF μG hp0 hp1 hG hFG haG hG_lin hδ
      hf_meas hf_cont hf_pos hf_dens k
  obtain ⟨N_fin, hN_fin⟩ := eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp hlim_fin).eventually (gt_mem_nhds (half_pos hη)))
  obtain ⟨N_eps, hN_eps⟩ := exists_nat_gt ((M : ℝ) / ε)
  refine ⟨max (max N_fin N_eps) 1, fun n hn ↦ ?_⟩
  have hn_fin : N_fin ≤ n := ((le_max_left N_fin N_eps).trans (le_max_left _ _)).trans hn
  have hn_eps : N_eps ≤ n := ((le_max_right N_fin N_eps).trans (le_max_left _ _)).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0.le hp1
  have hsub : {ω : Fin n → (ℝ × Bool) × ℝ | ε ≤ |followupStat ω|} ⊆
      (⋃ k ∈ Finset.range M, {ω | followupCount ω = k})ᶜ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range,
      not_exists] at hω ⊢
    intro k hk hcnt
    rw [abs_of_nonneg (by rw [followupStat_def]; positivity), followupStat_def, hcnt,
      le_div_iff₀ hn_pos] at hω
    have hM_lt : (M : ℝ) < (n : ℝ) * ε := by
      linarith [(div_lt_iff₀ hε).mp (hN_eps.trans_le (mod_cast hn_eps : (N_eps : ℝ) ≤ (n : ℝ)))]
    linarith [Nat.cast_lt (α := ℝ).mpr hk]
  have hunion_eq :
      (sampleMeasure n μF μG p).real (⋃ k ∈ Finset.range M, {ω | followupCount ω = k}) =
        ∑ k ∈ Finset.range M, (sampleMeasure n μF μG p).real {ω | followupCount ω = k} :=
    measureReal_biUnion_finset (fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
      fun k _ ↦ measurable_followupCount (measurableSet_singleton k)
  have hunion_meas : MeasurableSet (⋃ k ∈ Finset.range M,
      {ω : Fin n → (ℝ × Bool) × ℝ | followupCount ω = k}) :=
    MeasurableSet.biUnion (Finset.range M).countable_toSet fun k _ ↦
      measurable_followupCount (measurableSet_singleton k)
  have hfin_close : (∑ k ∈ Finset.range M, (1 / 4 : ℝ) * (3 / 4) ^ k) -
      (∑ k ∈ Finset.range M, (sampleMeasure n μF μG p).real {ω | followupCount ω = k}) < η / 2 := by
    have h1 := hN_fin n hn_fin; rw [Real.norm_eq_abs, abs_sub_comm] at h1
    exact (le_abs_self _).trans_lt h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc (sampleMeasure n μF μG p).real {ω | ε ≤ |followupStat ω|}
      ≤ (sampleMeasure n μF μG p).real
          (⋃ k ∈ Finset.range M, {ω | followupCount ω = k})ᶜ := measureReal_mono hsub
    _ = 1 - ∑ k ∈ Finset.range M, (sampleMeasure n μF μG p).real {ω | followupCount ω = k} := by
        rw [measureReal_compl hunion_meas, probReal_univ, hunion_eq]
    _ < η := by linarith

include hp0 hp1 hG hFG haG hG_lin hδ hf_meas hf_cont hf_pos hf_dens in
/-- Remark (i) after Theorem 5.1 (l. 1539): convergence in probability $Q_n \xrightarrow{P} 0$
on the canonical infinite-sample space `infiniteSampleMeasure μF μG p` under Case 1. -/
theorem tendstoInMeasure_followupStat_zero_case1 :
    TendstoInMeasure (infiniteSampleMeasure μF μG p)
      (fun n ω ↦ followupStat (prefixSample n ω)) atTop (fun _ ↦ (0 : ℝ)) := by
  have _ := isProbabilityMeasure_infiniteSampleMeasure μF μG hp0.le hp1
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hcongr :
      (fun n : ℕ ↦ (infiniteSampleMeasure μF μG p).real
          {ω | ε ≤ ‖followupStat (prefixSample n ω) - 0‖}) =
        fun n : ℕ ↦ (sampleMeasure n μF μG p).real {ω | ε ≤ |followupStat ω|} := by
    ext n
    have hm_set : MeasurableSet {ω : Fin n → (ℝ × Bool) × ℝ | ε ≤ |followupStat ω|} :=
      measurableSet_le measurable_const (measurable_followupStat.norm)
    have hpre : {ω : ℕ → (ℝ × Bool) × ℝ | ε ≤ ‖followupStat (prefixSample n ω) - 0‖} =
        prefixSample n ⁻¹' {ω : Fin n → (ℝ × Bool) × ℝ | ε ≤ |followupStat ω|} := by
      ext ω; simp [Real.norm_eq_abs]
    rw [hpre, ← map_prefixSample_infiniteSampleMeasure μF μG hp0.le hp1 n,
      map_measureReal_apply (measurable_prefixSample n) hm_set]
  rw [hcongr]
  exact tendsto_measureReal_followupStat_ge_zero_case1 μF μG hp0 hp1 hG hFG haG hG_lin hδ
    hf_meas hf_cont hf_pos hf_dens hε

end Case1Model

local instance instIsProbabilityMeasureSampleMeasureUnitNull (n : ℕ) (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] (p : unitInterval) :
    IsProbabilityMeasure (sampleMeasure n μF μG p) :=
  isProbabilityMeasure_sampleMeasure n μF μG p.2.1 p.2.2

/-- Theorem 5.1 Case 1 (`\label{thQ2}`, `\label{q00}`): convergence in distribution of the
follow-up count $n Q_n$ under `sampleMeasure n μF μG p` to `geometricMeasure ⟨1 / 4, _⟩`. -/
theorem tendstoInDistribution_followupCount_case1 (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : unitInterval} {τG aG δ : ℝ} (hp0 : 0 < (p : ℝ))
    (hG : rightEndpoint μG = (τG : EReal)) (hFG : (τG : EReal) < rightEndpoint μF)
    (haG : 0 < aG) (hG_lin : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG))
    (hδ : 0 < δ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_cont : ContinuousAt f τG)
    (hf_pos : 0 < f τG)
    (hf_dens : μF.restrict (Set.Ioo (τG - δ) (τG + δ)) =
      (volume.restrict (Set.Ioo (τG - δ) (τG + δ))).withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    TendstoInDistribution (fun n : ℕ ↦ (@followupCount n)) atTop id
      (fun n ↦ sampleMeasure n μF μG p)
      (geometricMeasure ⟨1 / 4, by constructor <;> norm_num⟩) := by
  let q₄ : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  have hq₄_ne : q₄ ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; norm_num [q₄] at this
  refine (tendstoInDistribution_nat_iff_forall_tendsto_probReal_singleton
    (fun _ ↦ measurable_followupCount.aemeasurable) aemeasurable_id).mpr fun k ↦ ?_
  rw [Set.preimage_id, geometricMeasure_real_singleton hq₄_ne k,
    show (1 - (q₄ : ℝ)) ^ k * (q₄ : ℝ) = (1 / 4 : ℝ) * (3 / 4) ^ k by dsimp [q₄]; norm_num; ring]
  exact tendsto_measureReal_followupCount_case1 μF μG hp0 p.2.2 hG hFG haG hG_lin hδ
    hf_meas hf_cont hf_pos hf_dens k

/-! ### 5. Intended-Domain Non-Vacuity Witness (`F = Exp(1)`, `G = Uniform[0, τG]`) -/

section NonVacuityWitness

/-- Intended-domain non-vacuity witness for Theorem 5.1 Case 1 (`\label{FGQ}`, `\label{q00}`,
Remark (i)): for $F = \mathrm{Exp}(1)$ ($\tau_F = \infty$), $G = \mathrm{Uniform}[0, \tau_G]$
($\tau_G > 0$, $a_G = 1/\tau_G > 0$, $f(\tau_G) = e^{-\tau_G} > 0$), and any $p \in (0, 1]$, all
hypotheses of Case 1 are jointly satisfied. -/
theorem case1_exp_uniform_witness {p : unitInterval} {τG : ℝ} (hp0 : 0 < (p : ℝ)) (hτG : 0 < τG) :
    IsNonnegContinuousProb (expMeasure 1) ∧
    IsNonnegContinuousProb (TauCeti.Probability.uniformMeasure 0 τG) ∧
    Tendsto (fun n : ℕ ↦ denomFn (expMeasure 1) (TauCeti.Probability.uniformMeasure 0 τG) p n)
      atTop (𝓝 1) ∧
    (∀ k : ℕ, Tendsto (fun n : ℕ ↦
        (sampleMeasure n (expMeasure 1) (TauCeti.Probability.uniformMeasure 0 τG) p).real
          {ω | followupCount ω = k})
      atTop (𝓝 ((1 / 4 : ℝ) * (3 / 4) ^ k))) ∧
    TendstoInMeasure (infiniteSampleMeasure (expMeasure 1)
        (TauCeti.Probability.uniformMeasure 0 τG) p)
      (fun n ω ↦ followupStat (prefixSample n ω)) atTop (fun _ ↦ (0 : ℝ)) := by
  let _ := isNonnegContinuousProb_expMeasure one_pos
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl hτG
  let _ : ∀ n : ℕ, IsProbabilityMeasure
      (sampleMeasure n (expMeasure 1) (TauCeti.Probability.uniformMeasure 0 τG) p) :=
    fun n ↦ isProbabilityMeasure_sampleMeasure n _ _ p.2.1 p.2.2
  have hG := rightEndpoint_uniformMeasure hτG
  have hFG : (τG : EReal) < rightEndpoint (expMeasure 1) :=
    (coe_lt_rightEndpoint_iff _).mpr (TauCeti.Probability.cdf_expMeasure_lt_one one_pos τG)
  have hG_lin : Tendsto
      (fun z : ℝ ↦ survivalFun (TauCeti.Probability.uniformMeasure 0 τG) (τG - z) / z)
      (𝓝[>] 0) (𝓝 (1 / τG)) := by
    refine (tendsto_const_nhds (x := 1 / τG)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hτG] with z hz
    rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure hτG (τG - z),
      ite_eq_right (by linarith [hz.2]), ite_eq_right (by linarith [hz.1]), sub_zero]
    field_simp [hτG.ne', hz.1.ne']; ring
  have hf_dens : (expMeasure 1).restrict (Set.Ioo (τG - τG / 2) (τG + τG / 2)) =
      (volume.restrict (Set.Ioo (τG - τG / 2) (τG + τG / 2))).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (-y))) := by
    ext s hs
    rw [Measure.restrict_apply hs, TauCeti.Probability.expMeasure_eq_withDensity,
      withDensity_apply _ (hs.inter measurableSet_Ioo), withDensity_apply _ hs,
      Measure.restrict_restrict hs]
    exact setLIntegral_congr_fun (hs.inter measurableSet_Ioo) fun y hy ↦ by
      rw [exponentialPDF_of_nonneg (by linarith [hy.2.1] : 0 ≤ y), one_mul, one_mul]
  have hf_cont : ContinuousAt (fun y : ℝ ↦ Real.exp (-y)) τG := by fun_prop
  have _ := tendstoInDistribution_followupCount_case1 (expMeasure 1)
    (TauCeti.Probability.uniformMeasure 0 τG) (p := p) hp0 hG hFG (div_pos one_pos hτG) hG_lin
    (half_pos hτG) (by fun_prop) hf_cont (Real.exp_pos _) hf_dens
  exact ⟨inferInstance, inferInstance,
    tendsto_denomFn_one_case1 _ _ hp0 p.2.2 hG hFG (div_pos one_pos hτG) hG_lin
      (half_pos hτG) (by fun_prop) hf_cont (Real.exp_pos _) hf_dens,
    fun k ↦ tendsto_measureReal_followupCount_case1 _ _ hp0 p.2.2 hG hFG (div_pos one_pos hτG)
      hG_lin (half_pos hτG) (by fun_prop) hf_cont (Real.exp_pos _) hf_dens k,
    tendstoInMeasure_followupStat_zero_case1 _ _ hp0 p.2.2 hG hFG (div_pos one_pos hτG) hG_lin
      (half_pos hτG) (by fun_prop) hf_cont (Real.exp_pos _) hf_dens⟩

end NonVacuityWitness

end Papers.arxiv_2109_02817
