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
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2109_02817.AsymptoticRates
public import Papers.arxiv_2109_02817.Power

import Papers.arxiv_2109_02817.AsymptoticBounds
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asymptotic Normality Under Sufficient Follow-Up — Theorem 5.1 Cases 2 and 3

Large-sample Gaussian limit theory under $\tau_F < \tau_G < 2\tau_F$ (Case 2, Eq. `\label{q01}`)
and $2\tau_F < \tau_G < \infty$ (Case 3, Eq. `\label{q02}`) of Theorem 5.1 (`\label{thQ2}`) in
Ross Maller, Sidney Resnick, and Soudabeh Shemehsavar (`arXiv:2109.02817`, June 2022 `.tex`
revision). In Theorem 5.1 (`\label{thQ2}`, ll. 1519–1534), the true limiting parameters are
`nuBTrue` and `nuATrue` (`Power.lean`), and Case 2 requires $F(y_0 + h) - F(y_0) = o(|h|^{1/2})$ at
$y_0 = 2\tau_F - \tau_G$.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2109_02817

/-! ### 1. Standardized Follow-Up Statistic (`\label{q01}`, `\label{q02}`) -/

/-- Standardized follow-up statistic `√n * (Q_n - ν) / √(ν * (1 - ν))` from Eqs. `\label{q01}`
and `\label{q02}`. -/
def standardizedFollowupStat (ν : ℝ) {n : ℕ} (ω : Fin n → (ℝ × Bool) × ℝ) : ℝ :=
  √(n : ℝ) * (followupStat ω - ν) / √(ν * (1 - ν))

/-- Definitional unfolding of `standardizedFollowupStat`. -/
theorem standardizedFollowupStat_def (ν : ℝ) {n : ℕ} (ω : Fin n → (ℝ × Bool) × ℝ) :
    standardizedFollowupStat ν ω = √(n : ℝ) * (followupStat ω - ν) / √(ν * (1 - ν)) := rfl

/-- Measurability of `standardizedFollowupStat ν`. -/
@[fun_prop] theorem measurable_standardizedFollowupStat (ν : ℝ) {n : ℕ} :
    Measurable (@standardizedFollowupStat ν n) :=
  (measurable_const.mul (measurable_followupStat.sub measurable_const)).div_const _

/-- Probability-measure instance on `sampleMeasure n μF μG p` for `p : unitInterval`. -/
local instance instIsProbabilityMeasureSampleMeasureUnit (n : ℕ) (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] (p : unitInterval) :
    IsProbabilityMeasure (sampleMeasure n μF μG p) :=
  isProbabilityMeasure_sampleMeasure n μF μG p.2.1 p.2.2

private lemma rightEndpoint_pos_of_eq_coe {μ : Measure ℝ} [IsNonnegContinuousProb μ] {τ : ℝ}
    (h : rightEndpoint μ = (τ : EReal)) : 0 < τ := by
  have hpos : ((0 : ℝ) : EReal) < rightEndpoint μ := zero_lt_rightEndpoint μ
  rwa [h, EReal.coe_lt_coe_iff] at hpos

private lemma measure_Ioi_eq_zero_of_rightEndpoint_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ : ℝ} (h : rightEndpoint μ = (τ : EReal)) : μ (Set.Ioi τ) = 0 := by
  rw [← measureReal_eq_zero_iff, ← survivalFun_eq_measureReal_Ioi, survivalFun_def,
    (rightEndpoint_le_coe_iff μ).mp h.le, sub_self]

private lemma tendsto_const_div_atTop_nhdsGT {A : ℝ} (hA : 0 < A) :
    Tendsto (fun n : ℕ ↦ A / (n : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
    (eventually_ge_atTop 1).mono fun _ hn ↦ div_pos hA (Nat.cast_pos.mpr hn)⟩

private lemma followupCount_le_card {n : ℕ} (ω : Fin n → (ℝ × Bool) × ℝ) :
    followupCount ω ≤ n := (Finset.card_filter_le _ _).trans (by simp)

private lemma measurableSet_maxOrderEvent (n : ℕ) :
    MeasurableSet {ω : Fin n → (ℝ × Bool) × ℝ |
      0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω} :=
  (measurableSet_lt measurable_const measurable_sampleMaxUncensored).inter
    (measurableSet_lt measurable_sampleMaxUncensored measurable_sampleMaxTime)

private lemma standardizedFollowupStat_le_iff {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {n : ℕ}
    (hn : 1 ≤ n) (ω : Fin n → (ℝ × Bool) × ℝ) (z : ℝ) : standardizedFollowupStat ν ω ≤ z ↔
      (followupCount ω : ℝ) ≤ (n : ℝ) * ν + z * √((n : ℝ) * ν * (1 - ν)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hσ_pos : 0 < √(ν * (1 - ν)) := Real.sqrt_pos.mpr (mul_pos hν0 (sub_pos.mpr hν1))
  rw [standardizedFollowupStat_def, followupStat_def, div_le_iff₀ hσ_pos,
    ← mul_le_mul_iff_right₀ hsn_pos]
  have lhs_eq : √(n : ℝ) * (√(n : ℝ) * ((followupCount ω : ℝ) / (n : ℝ) - ν)) =
      (followupCount ω : ℝ) - (n : ℝ) * ν := by
    rw [← mul_assoc, Real.mul_self_sqrt hn_pos.le, mul_sub, mul_div_cancel₀ _ hn_pos.ne']
  have rhs_eq : √(n : ℝ) * (z * √(ν * (1 - ν))) = z * √((n : ℝ) * ν * (1 - ν)) := by
    rw [mul_left_comm, ← Real.sqrt_mul hn_pos.le, ← mul_assoc]
  rw [lhs_eq, rhs_eq, sub_le_iff_le_add, add_comm]

/-! ### 2. Denominator Convergence `denomFn → 1` Under `0 < p < 1` and `τF < τG` -/

private lemma tendsto_nat_mul_pow_sub_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ (n - 1)) atTop (𝓝 0) := by
  let c : ℝ := 1 - r; have hc0 : 0 < c := sub_pos.mpr hr1
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)).const_mul (Real.exp c / c)
  rw [mul_zero] at hlim; refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp := pow_one_sub_le_exp_neg (n := n - 1) hc0.le (sub_le_self 1 hr0)
  rw [show 1 - c = r by dsimp [c]; ring, Nat.cast_sub hn, Nat.cast_one] at hp
  have hpow : r ^ (n - 1) ≤ Real.exp c * Real.exp (-(c * (n : ℝ))) :=
    hp.trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 _))]
  refine (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)).trans_eq ?_
  dsimp only [Function.comp_def]; rw [pow_one]; field_simp [hc0.ne']

/-- Under `0 < p < 1` and `τF < τG`, `denomFn μF μG p n = P(0 < M_u(n) < M(n)) → 1` as `n → ∞`. -/
theorem tendsto_denomFn_one_alt (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG] {p τF τG : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hF : rightEndpoint μF = (τF : EReal)) (hG : rightEndpoint μG = (τG : EReal))
    (hFG : τF < τG) : Tendsto (denomFn μF μG p) atTop (𝓝 1) := by
  have hτF_pos : 0 < τF := rightEndpoint_pos_of_eq_coe hF
  let c₁ : ℝ := ∫ z in Set.Ioi (0 : ℝ), improperSurvival μF p z ∂μG
  have hc₁_nn : 0 ≤ c₁ :=
    setIntegral_nonneg measurableSet_Ioi fun z _ ↦ improperSurvival_nonneg hp1.le z
  have hc₁_lt : c₁ < 1 := by
    have hpart := uncensoredIncrement_Ioi_add_censoredIncrement_Ioi μF μG hp0.le hp1.le
    have hnu_pos := nuATrue_pos μF μG hp0 hF (hG ▸ EReal.coe_lt_coe_iff.mpr hFG)
    have hint_ge : ∫ y in Set.Ioc (0 : ℝ) τF, survivalFun μG y ∂μF ≤
        ∫ y in Set.Ioi (0 : ℝ), survivalFun μG y ∂μF :=
      setIntegral_mono_set (integrable_survivalFun_measure μF μG).integrableOn
        (ae_of_all _ fun y ↦ survivalFun_nonneg μG y) (Eventually.of_forall fun _ hy ↦ hy.1)
    rw [nuATrue_def] at hnu_pos
    linarith [hnu_pos.trans_le (mul_le_mul_of_nonneg_left hint_ge hp0.le)]
  have hcdfF : cdf μF τF = 1 := (rightEndpoint_le_coe_iff μF).mp hF.le
  let r : ℝ := obsCdf μF μG p τF; have hr0 : 0 ≤ r := obsCdf_nonneg μF μG hp0.le τF
  have hr1 : r < 1 := by
    have hG_pos : 0 < survivalFun μG τF := survivalFun_pos_iff_cdf_lt_one.mpr
      ((coe_lt_rightEndpoint_iff μG).mp (hG ▸ EReal.coe_lt_coe_iff.mpr hFG))
    rw [show r = 1 - (1 - p) * survivalFun μG τF by
      dsimp only [r]; rw [obsCdf_def, obsSurvival_def, improperSurvival_def, improperCdf_def,
        hcdfF, mul_one]]
    linarith [mul_pos (sub_pos.mpr hp1) hG_pos]
  have hterm2 : Tendsto (fun n : ℕ ↦
      (n : ℝ) * p * ∫ t in Set.Ioi (0 : ℝ), obsCdf μF μG p t ^ (n - 1) * survivalFun μG t ∂μF)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hp0.le)
        (setIntegral_nonneg measurableSet_Ioi fun t _ ↦
          mul_nonneg (pow_nonneg (obsCdf_nonneg μF μG hp0.le t) _) (survivalFun_nonneg μG t)))
      (fun n ↦ ?_) (tendsto_nat_mul_pow_sub_one hr0 hr1)
    have hint_prod : Integrable (fun t ↦ obsCdf μF μG p t ^ (n - 1) * survivalFun μG t) μF :=
      Integrable.of_bound (((measurable_obsCdf μF μG hp0.le hp1.le).pow_const (n - 1)).mul
        (measurable_survivalFun μG)).aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (obsCdf_nonneg μF μG hp0.le t) _)
            (survivalFun_nonneg μG t))]
          exact (mul_le_of_le_one_left (survivalFun_nonneg μG t) (pow_le_one₀
            (obsCdf_nonneg μF μG hp0.le t) (obsCdf_le_one μF μG hp1.le t))).trans
            (survivalFun_le_one μG t))
    rw [← Set.Ioc_union_Ioi_eq_Ioi hτF_pos.le, setIntegral_union
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Ioc.mp h1).2.not_gt (Set.mem_Ioi.mp h2))
        measurableSet_Ioi hint_prod.integrableOn hint_prod.integrableOn,
      Measure.restrict_eq_zero.mpr (measure_Ioi_eq_zero_of_rightEndpoint_eq hF),
      integral_zero_measure, add_zero]
    have hint_le : ∫ t in Set.Ioc (0 : ℝ) τF, obsCdf μF μG p t ^ (n - 1) * survivalFun μG t ∂μF ≤
        r ^ (n - 1) := by
      refine (setIntegral_mono_on hint_prod.integrableOn
        (integrableOn_const (hs := measure_ne_top μF _)) measurableSet_Ioc fun t ht ↦
          (mul_le_of_le_one_right (pow_nonneg (obsCdf_nonneg μF μG hp0.le t) _)
            (survivalFun_le_one μG t)).trans (pow_le_pow_left₀ (obsCdf_nonneg μF μG hp0.le t)
              (monotone_obsCdf μF μG hp0.le hp1.le ht.2) (n - 1))).trans ?_
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (pow_nonneg hr0 _) measureReal_le_one
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hp1.le (Nat.cast_nonneg n)) hint_le
      (setIntegral_nonneg measurableSet_Ioc fun t _ ↦ mul_nonneg
        (pow_nonneg (obsCdf_nonneg μF μG hp0.le t) _) (survivalFun_nonneg μG t))
      (by positivity)).trans_eq (by ring)
  have hlim : Tendsto (fun n : ℕ ↦ denomFn μF μG p n) atTop (𝓝 (1 - 0 - 0)) := by
    simp_rw [denomFn_def]
    exact (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hc₁_nn hc₁_lt)).sub hterm2
  simpa only [sub_zero] using hlim

/-! ### 3. Case 2 Parameter Bounds and Local CDF Regularity Helpers -/

/-- Strict `(0, 1)` membership of `nuBTrue` when `0 < p < 1`, `rightEndpoint μF = τF`,
and `τF < τG`. -/
theorem nuBTrue_mem_Ioo_of_lt_one (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] {p τF τG : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hF : rightEndpoint μF = (τF : EReal)) (hG : rightEndpoint μG = (τG : EReal))
    (hFG : τF < τG) : nuBTrue μF μG p τF τG ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlt : 2 * τF - τG < τF := by linarith
  have hmass_pos : 0 < μF.real (Set.Ioc (2 * τF - τG) τF) := by
    rw [μF.measureReal_Ioc_eq_cdf_sub hlt.le, (rightEndpoint_le_coe_iff μF).mp hF.le]
    exact sub_pos.mpr ((coe_lt_rightEndpoint_iff μF).mp (hF ▸ EReal.coe_lt_coe_iff.mpr hlt))
  have hGpos : 0 < survivalFun μG τF := survivalFun_pos_iff_cdf_lt_one.mpr
    ((coe_lt_rightEndpoint_iff μG).mp (hG ▸ EReal.coe_lt_coe_iff.mpr hFG))
  have hint_pos : 0 < ∫ y in Set.Ioc (2 * τF - τG) τF, survivalFun μG y ∂μF := by
    refine (mul_pos hGpos hmass_pos).trans_le ?_
    rw [show survivalFun μG τF * μF.real (Set.Ioc (2 * τF - τG) τF) =
        ∫ _ in Set.Ioc (2 * τF - τG) τF, survivalFun μG τF ∂μF by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μF _))
      (integrable_survivalFun_measure μF μG).integrableOn measurableSet_Ioc
      fun y hy ↦ antitone_survivalFun μG hy.2
  exact ⟨by rw [nuBTrue_def]; exact mul_pos hp0 hint_pos,
    (nuBTrue_le_nuATrue μF μG hp0.le τF τG).trans_lt (nuATrue_lt_one_of_lt_one μF μG hp0.le hp1 τF)⟩

/-- Any locally Lipschitz CDF at `y₀` satisfies `(cdf μF (y₀ + h) - cdf μF y₀) / √|h| → 0`. -/
theorem tendsto_cdf_sub_div_sqrt_of_lipschitzOnWith (μF : Measure ℝ) {y₀ : ℝ} {K : ℝ≥0}
    {s : Set ℝ} (hs : s ∈ 𝓝 y₀) (hL : LipschitzOnWith K (cdf μF) s) :
    Tendsto (fun h : ℝ ↦ (cdf μF (y₀ + h) - cdf μF y₀) / √|h|) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hy₀ : y₀ ∈ s := hball (Metric.mem_ball_self hr)
  have hc : Continuous (fun h : ℝ ↦ (K : ℝ) * √|h|) :=
    continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
  refine squeeze_zero_norm' ?_ (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr)] with h hne h0
  have hpos : 0 < |h| := abs_pos.mpr hne; have hsq_pos : 0 < √|h| := Real.sqrt_pos.mpr hpos
  have hhs : y₀ + h ∈ s := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    simpa [Metric.mem_ball, Real.dist_eq] using h0)
  have hlip := hL.dist_le_mul (y₀ + h) hhs y₀ hy₀
  rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at hlip
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos, mul_assoc,
    Real.mul_self_sqrt hpos.le]; exact hlip

/-- Any CDF differentiable at `y₀` satisfies `(cdf μF (y₀ + h) - cdf μF y₀) / √|h| → 0`. -/
theorem tendsto_cdf_sub_div_sqrt_of_hasDerivAt (μF : Measure ℝ) {y₀ d : ℝ}
    (hd : HasDerivAt (cdf μF) d y₀) :
    Tendsto (fun h : ℝ ↦ (cdf μF (y₀ + h) - cdf μF y₀) / √|h|) (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous (fun h : ℝ ↦ √|h|) := Real.continuous_sqrt.comp continuous_abs
  have hfactor : Tendsto (fun h : ℝ ↦ h / √|h|) (𝓝[≠] 0) (𝓝 0) :=
    squeeze_zero_norm' (a := fun h : ℝ ↦ √|h|) (by
      filter_upwards [self_mem_nhdsWithin] with h hne
      have hpos : 0 < |h| := abs_pos.mpr hne; have hsq : 0 < √|h| := Real.sqrt_pos.mpr hpos
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hsq, div_le_iff₀ hsq, Real.mul_self_sqrt hpos.le])
      (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hmul := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mul hfactor
  rw [mul_zero] at hmul; refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hne
  have hne' : h ≠ 0 := hne; dsimp only [smul_eq_mul]
  rw [inv_mul_eq_div, div_mul_div_comm, mul_comm h, mul_div_mul_right _ _ hne']

/-! ### 4. Shared Gaussian Limit Engine and Theorem 5.1 Cases 2 and 3 -/

private lemma measureReal_sub_inter_le_compl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (A B : Set Ω) : P.real A - P.real (B ∩ A) ≤ P.real (Bᶜ) := by
  classical
  have hcov : A ⊆ (B ∩ A) ∪ Bᶜ := fun ω hA ↦ if hB : ω ∈ B then Or.inl ⟨hB, hA⟩ else Or.inr hB
  linarith [(measureReal_mono (μ := P) hcov).trans (measureReal_union_le _ _)]

private lemma integrableOn_and_setIntegral_finset_sum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (K : Finset ℕ) {f : ℕ → α → ℝ} (hf : ∀ k, IntegrableOn (f k) S μ) :
    IntegrableOn (fun w ↦ ∑ k ∈ K, f k w) S μ ∧
      ∫ w in S, (∑ k ∈ K, f k w) ∂μ = ∑ k ∈ K, ∫ w in S, f k w ∂μ := by
  induction K using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    exact ⟨(hf a).add ih.1, (integral_add (hf a) ih.1).trans (congrArg _ ih.2)⟩

private lemma ae_le_endpoints_jointMaxLawMeasure (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] (p : ℝ) {τF τG : ℝ} (hF : rightEndpoint μF = (τF : EReal))
    (hG : rightEndpoint μG = (τG : EReal)) (n : ℕ) :
    ∀ᵐ z ∂(jointMaxLawMeasure μF μG p n), z.1 ≤ τF ∧ z.2 ≤ τG := by
  refine ae_iff.mpr (withDensity_absolutelyContinuous (μF.prod μG) _ ?_)
  have hsub : {z : ℝ × ℝ | ¬ (z.1 ≤ τF ∧ z.2 ≤ τG)} ⊆
      (Set.Ioi τF ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Ioi τG) := fun ⟨t, x⟩ h ↦
    if ht : t ≤ τF then Or.inr ⟨trivial, lt_of_not_ge fun hx ↦ h ⟨ht, hx⟩⟩
    else Or.inl ⟨lt_of_not_ge ht, trivial⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, measure_Ioi_eq_zero_of_rightEndpoint_eq hF, zero_mul]
  · rw [Measure.prod_prod, measure_Ioi_eq_zero_of_rightEndpoint_eq hG, mul_zero]

private lemma binomial_real_sublevel_eq_sum (n : ℕ) (q : unitInterval) (b : ℝ) :
    (binomial (n - 2) q).real {k : ℕ | (k : ℝ) ≤ b} =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ b),
        (binomial (n - 2) q).real {k} := by
  let K : Finset ℕ := (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ b)
  let T : Set ℕ := {k : ℕ | (k : ℝ) ≤ b}
  have hpart : (K : Set ℕ) ∪ (T \ (K : Set ℕ)) = T :=
    Set.union_sdiff_cancel fun k hk ↦ by simpa [K, T] using (Finset.mem_filter.mp hk).2
  have hrest_null : (binomial (n - 2) q) (T \ (K : Set ℕ)) = 0 := by
    refine measure_mono_null (t := ⋃ k : ℕ, if n - 2 < k then ({k} : Set ℕ) else ∅)
      (fun k hk ↦ ?_) (measure_iUnion_null fun k : ℕ ↦ ?_)
    · simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
        not_and, T, K] at hk
      have hnk : ¬ k < n + 1 := fun hlt ↦ hk.2 hlt hk.1
      exact Set.mem_iUnion.mpr ⟨k, by rw [ite_eq_left (by omega : n - 2 < k)]; rfl⟩
    · split_ifs with hk
      · rw [binomial_singleton, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul, zero_mul,
          ENNReal.ofReal_zero]
      · exact measure_empty
  have hK_union : (K : Set ℕ) = ⋃ k ∈ K, ({k} : Set ℕ) := by ext m; simp
  change (binomial (n - 2) q).real T = ∑ k ∈ K, (binomial (n - 2) q).real {k}
  rw [← hpart, measureReal_union disjoint_sdiff_self_right MeasurableSet.of_discrete,
    measureReal_def (s := T \ (K : Set ℕ)), hrest_null, ENNReal.toReal_zero, add_zero, hK_union,
    measureReal_biUnion_finset (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ _ ↦ MeasurableSet.of_discrete)]

private lemma abs_ratio_Ioc_sub_target_le (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    {p a t τF D : ℝ} (hp0 : 0 ≤ p) (hat : a ≤ t) (htF : t ≤ τF) (hD_pos : 0 < D) (hD_le1 : D ≤ 1)
    (hq_mem : (p * ∫ y in Set.Ioc a t, survivalFun μG y ∂μF) / D ∈ Set.Icc (0 : ℝ) 1) :
    |(p * ∫ y in Set.Ioc a t, survivalFun μG y ∂μF) / D -
        (p * ∫ y in Set.Ioc a τF, survivalFun μG y ∂μF)| ≤
      (1 - D) + uncensoredIncrement μF μG p t τF := by
  let num : ℝ := p * ∫ y in Set.Ioc a t, survivalFun μG y ∂μF
  have h1 : |num / D - num| ≤ 1 - D := by
    rw [show num / D - num = (num / D) * (1 - D) by
        rw [mul_sub, mul_one, div_mul_cancel₀ _ hD_pos.ne'],
      abs_of_nonneg (mul_nonneg hq_mem.1 (sub_nonneg.mpr hD_le1))]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hD_le1) hq_mem.2
  have hdiff : (p * ∫ y in Set.Ioc a τF, survivalFun μG y ∂μF) - num =
      uncensoredIncrement μF μG p t τF := by
    dsimp only [num]; rw [uncensoredIncrement_def, ← Set.Ioc_union_Ioc_eq_Ioc hat htF,
      setIntegral_union
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Ioc.mp h1).2.not_gt (Set.mem_Ioc.mp h2).1)
        measurableSet_Ioc (integrable_survivalFun_measure μF μG).integrableOn
        (integrable_survivalFun_measure μF μG).integrableOn]; ring
  have h2 : |num - (p * ∫ y in Set.Ioc a τF, survivalFun μG y ∂μF)| =
      uncensoredIncrement μF μG p t τF := by
    rw [abs_sub_comm, hdiff, abs_of_nonneg (uncensoredIncrement_nonneg μF μG hp0 t τF)]
  linarith [abs_sub_le (num / D) num (p * ∫ y in Set.Ioc a τF, survivalFun μG y ∂μF)]

private lemma abs_setIntegral_Ioc_sub_le (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    {a b τF : ℝ} (ha : a ≤ τF) (hb : b ≤ τF) :
    |(∫ y in Set.Ioc a τF, survivalFun μG y ∂μF) - (∫ y in Set.Ioc b τF, survivalFun μG y ∂μF)| ≤
      |cdf μF a - cdf μF b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm (cdf μF a)]; exact this hb ha (le_of_not_ge hab)
  have hpart : (∫ y in Set.Ioc a τF, survivalFun μG y ∂μF) -
      (∫ y in Set.Ioc b τF, survivalFun μG y ∂μF) = ∫ y in Set.Ioc a b, survivalFun μG y ∂μF := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hab hb, setIntegral_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Ioc.mp h1).2.not_gt (Set.mem_Ioc.mp h2).1)
      measurableSet_Ioc (integrable_survivalFun_measure μF μG).integrableOn
      (integrable_survivalFun_measure μF μG).integrableOn]; ring
  rw [hpart, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ survivalFun_nonneg μG y),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μF hab))]
  refine (setIntegral_mono_on (integrable_survivalFun_measure μF μG).integrableOn
    (integrableOn_const (hs := measure_ne_top μF _)) measurableSet_Ioc
    fun y _ ↦ survivalFun_le_one μG y).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, μF.measureReal_Ioc_eq_cdf_sub hab]

section Theorem51Alt
variable (μF μG : Measure ℝ) [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]

private lemma measureReal_jointMaxLawMeasure_compl_box_eventually_le {p τF τG aF aG : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hF : rightEndpoint μF = (τF : EReal))
    (hG : rightEndpoint μG = (τG : EReal)) (hFG : τF < τG) (haF : 0 < aF)
    (hF_tail : Tendsto (fun z : ℝ ↦ survivalFun μF (τF - z) / z) (𝓝[>] 0) (𝓝 aF)) (haG : 0 < aG)
    (hG_tail : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG)) {η : ℝ}
    (hη : 0 < η) : ∃ A > 0, ∀ᶠ n : ℕ in atTop, (jointMaxLawMeasure μF μG p n).real
      ({z : ℝ × ℝ | τF - A / (n : ℝ) < z.1 ∧ z.1 ≤ τF ∧
        τG - A / (n : ℝ) < z.2 ∧ z.2 ≤ τG}ᶜ) ≤ η := by
  classical
  have hτF_pos : 0 < τF := rightEndpoint_pos_of_eq_coe hF
  have hcdfF : cdf μF τF = 1 := (rightEndpoint_le_coe_iff μF).mp hF.le
  have hGτ_pos : 0 < survivalFun μG τF := survivalFun_pos_iff_cdf_lt_one.mpr
    ((coe_lt_rightEndpoint_iff μG).mp (hG ▸ EReal.coe_lt_coe_iff.mpr hFG))
  let cF : ℝ := p * survivalFun μG τF * (aF / 2); let cG : ℝ := (1 - p) * (aG / 2)
  have hcF_pos : 0 < cF := mul_pos (mul_pos hp0 hGτ_pos) (half_pos haF)
  have hcG_pos : 0 < cG := mul_pos (sub_pos.mpr hp1) (half_pos haG)
  let θ : ℝ := min (η / 2) (1 / 2); have hθ_pos : 0 < θ := lt_min (half_pos hη) (by norm_num)
  let A : ℝ := max 1 (max (-Real.log θ / cF) (-Real.log θ / cG))
  have hA_pos : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hexp_bd {c : ℝ} (hc : 0 < c) (hle : -Real.log θ / c ≤ A) : Real.exp (-c * A) ≤ η / 2 :=
    (Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ hc).mp hle])).trans
      ((Real.exp_log hθ_pos).le.trans (min_le_left _ _))
  have hexpF := hexp_bd hcF_pos ((le_max_left _ _).trans (le_max_right _ _))
  have hexpG := hexp_bd hcG_pos ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨A, hA_pos, ?_⟩; have hAnGT := tendsto_const_div_atTop_nhdsGT hA_pos
  filter_upwards [eventually_ge_atTop 2,
    (hF_tail.comp hAnGT).eventually (lt_mem_nhds (half_lt_self haF)),
    (hG_tail.comp hAnGT).eventually (lt_mem_nhds (half_lt_self haG)),
    ((tendsto_const_nhds (x := A)).div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hτF_pos)] with n hn2 hF_ev hG_ev hAnτ
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0.le hp1.le n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let z_n : ℝ := A / (n : ℝ); have hzn_pos : 0 < z_n := div_pos hA_pos hn_pos
  have hpow_exp {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : c * z_n ≤ 1 - q) :
      q ^ n ≤ Real.exp (-c * A) := by
    have hpow := pow_one_sub_le_exp_neg (n := n) (sub_nonneg.mpr hq1) (sub_le_self 1 hq0)
    rw [sub_sub_cancel] at hpow
    have heq : (n : ℝ) * (c * z_n) = c * A := by dsimp only [z_n]; field_simp [hn_pos.ne']
    exact hpow.trans <| Real.exp_le_exp.mpr <| by linarith [mul_le_mul_of_nonneg_left hc hn_pos.le]
  have hcov : ({z : ℝ × ℝ | τF - z_n < z.1 ∧ z.1 ≤ τF ∧ τG - z_n < z.2 ∧ z.2 ≤ τG}ᶜ) ⊆
      ({z : ℝ × ℝ | τF - z_n < z.1 ∧ τG - z_n < z.2}ᶜ) ∪
        {z : ℝ × ℝ | ¬ (z.1 ≤ τF ∧ z.2 ≤ τG)} := fun ⟨t, x⟩ h ↦
    if hle : t ≤ τF ∧ x ≤ τG then Or.inl fun hg ↦ h ⟨hg.1, hle.1, hg.2, hle.2⟩ else Or.inr hle
  have hnull_end : (jointMaxLawMeasure μF μG p n).real
      {z : ℝ × ℝ | ¬ (z.1 ≤ τF ∧ z.2 ≤ τG)} = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_le_endpoints_jointMaxLawMeasure μF μG p hF hG n),
      ENNReal.toReal_zero]
  have hj_mem := jFun_mem_Icc μF μG hp0.le hp1.le (τF - z_n)
  have hj_le : jFun μF μG p (τF - z_n) ^ n ≤ Real.exp (-cF * A) := by
    refine hpow_exp hj_mem.1 hj_mem.2 ?_
    have hmass : μF.real (Set.Ioc (τF - z_n) τF) = survivalFun μF (τF - z_n) := by
      rw [μF.measureReal_Ioc_eq_cdf_sub (by linarith), hcdfF, survivalFun_def]
    have hint_ge : survivalFun μG τF * survivalFun μF (τF - z_n) ≤
        ∫ y in Set.Ioi (τF - z_n), survivalFun μG y ∂μF := by
      rw [show survivalFun μG τF * survivalFun μF (τF - z_n) =
          ∫ _ in Set.Ioc (τF - z_n) τF, survivalFun μG τF ∂μF by
        rw [setIntegral_const, smul_eq_mul, hmass, mul_comm]]
      exact (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μF _))
          (integrable_survivalFun_measure μF μG).integrableOn measurableSet_Ioc
          fun y hy ↦ antitone_survivalFun μG hy.2).trans
        (setIntegral_mono_set (integrable_survivalFun_measure μF μG).integrableOn
          (ae_of_all _ fun y ↦ survivalFun_nonneg μG y) (Eventually.of_forall fun _ hy ↦ hy.1))
    rw [jFun_def, sub_sub_cancel]
    exact (show cF * z_n = p * (survivalFun μG τF * ((aF / 2) * z_n)) by dsimp [cF]; ring).symm ▸
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((lt_div_iff₀ hzn_pos).mp hF_ev).le
        hGτ_pos.le) hp0.le).trans (mul_le_mul_of_nonneg_left hint_ge hp0.le)
  have hH_le : obsCdf μF μG p (τG - z_n) ^ n ≤ Real.exp (-cG * A) := by
    refine hpow_exp (obsCdf_nonneg μF μG hp0.le _) (obsCdf_le_one μF μG hp1.le _) ?_
    rw [obsCdf_def, sub_sub_cancel, obsSurvival_def, improperSurvival_eq_add]
    exact (show cG * z_n = (1 - p) * ((aG / 2) * z_n) by dsimp [cG]; ring).symm ▸
      (mul_le_mul_of_nonneg_left ((lt_div_iff₀ hzn_pos).mp hG_ev).le (sub_nonneg.mpr hp1.le)).trans
        (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hp0.le (survivalFun_nonneg μF _)))
          (survivalFun_nonneg μG _))
  have hcov_le := (measureReal_mono (μ := jointMaxLawMeasure μF μG p n) hcov).trans
    (measureReal_union_le _ _)
  have hrect := measureReal_jointMaxLawMeasure_compl_rect_le μF μG hp0.le hp1.le hn2
    (x₀ := τG - z_n) (by linarith : 0 ≤ τF - z_n)
  linarith

private lemma tendsto_standardizedFollowupStat_of_rho_rate {p τF τG aF aG ν : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hF : rightEndpoint μF = (τF : EReal)) (hG : rightEndpoint μG = (τG : EReal))
    (hFG : τF < τG) (haF : 0 < aF)
    (hF_tail : Tendsto (fun z : ℝ ↦ survivalFun μF (τF - z) / z) (𝓝[>] 0) (𝓝 aF)) (haG : 0 < aG)
    (hG_tail : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG))
    (hν0 : 0 < ν) (hν1 : ν < 1)
    (hrho : ∀ A > 0, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℝ × ℝ,
      τF - A / (n : ℝ) < w.1 → w.1 ≤ τF → τG - A / (n : ℝ) < w.2 → w.2 ≤ τG →
        √(n : ℝ) * |(rhoUnit μF μG p w.1 w.2 : ℝ) - ν| ≤ δ) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ (sampleMeasure n μF μG p).real {ω | standardizedFollowupStat ν ω ≤ z})
      atTop (𝓝 (cdf (gaussianReal 0 1) z)) := by
  classical
  let Φz : ℝ := cdf (gaussianReal 0 1) z
  have hdenom := tendsto_denomFn_one_alt μF μG hp0 hp1 hF hG hFG
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := ε / 6; have hη : 0 < η := by positivity
  obtain ⟨N_BE, δ, hδ_pos, hBE⟩ := uniform_binomial_sub_cdf_gaussianReal hν0 hν1 z hη
  obtain ⟨A, hA_pos, hbox_ev⟩ := measureReal_jointMaxLawMeasure_compl_box_eventually_le
    μF μG hp0 hp1 hF hG hFG haF hF_tail haG hG_tail hη
  have hden_ev : ∀ᶠ n : ℕ in atTop, 1 - denomFn μF μG p n ≤ η := by
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hdenom).eventually
      (gt_mem_nhds hη)] with n hn
    rw [Real.norm_eq_abs] at hn; linarith [(abs_sub_le_iff.mp hn.le).2]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max 3 N_BE)).and (hbox_ev.and (hden_ev.and (hrho A hA_pos δ hδ_pos))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_max, hbox, hden_le, hrho_n⟩ := hN n hn
  have hn3 : 2 < n := by have := (le_max_left 3 N_BE).trans hn_max; omega
  have hn_BE : N_BE ≤ n := (le_max_right 3 N_BE).trans hn_max
  let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0.le hp1.le
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0.le hp1.le n
  let P_n := sampleMeasure n μF μG p; let J_n := jointMaxLawMeasure μF μG p n
  let S : Set (ℝ × ℝ) :=
    {w | τF - A / (n : ℝ) < w.1 ∧ w.1 ≤ τF ∧ τG - A / (n : ℝ) < w.2 ∧ w.2 ≤ τG}
  have hS_meas : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)))
  let E_n : Set (Fin n → (ℝ × Bool) × ℝ) :=
    {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}
  have hEn_meas : MeasurableSet E_n := measurableSet_maxOrderEvent n
  let F_S : Set _ := {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S} ∩ E_n
  have hFS_meas : MeasurableSet F_S :=
    ((measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime) hS_meas).inter hEn_meas
  let L_z : Set (Fin n → (ℝ × Bool) × ℝ) := {ω | standardizedFollowupStat ν ω ≤ z}
  have hPE : P_n.real E_n = denomFn μF μG p n := denomFn_eq_measureReal_event μF μG hp0.le hp1.le n
  have hJ_apply {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) :
      P_n.real ((fun ω ↦ (sampleMaxUncensored ω, sampleMaxTime ω)) ⁻¹' T ∩ E_n) = J_n.real T := by
    dsimp only [J_n]
    rw [← jointMaxLawMeasure_eq_map_restrict μF μG hp0.le hp1.le hn3.le,
      map_measureReal_apply (measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime) hT,
      measureReal_restrict_apply
        ((measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime) hT)]
  have hJ_univ : J_n.real Set.univ = denomFn μF μG p n := by
    rw [← hJ_apply MeasurableSet.univ, Set.preimage_univ, Set.univ_inter, hPE]
  have hJ_S_le1 : J_n.real S ≤ 1 :=
    (measureReal_mono (Set.subset_univ S)).trans (hJ_univ ▸ hPE ▸ measureReal_le_one)
  have hstep1 : |P_n.real L_z - P_n.real (F_S ∩ L_z)| ≤
      (1 - denomFn μF μG p n) + J_n.real (Sᶜ) := by
    have hcov : F_Sᶜ ⊆ E_nᶜ ∪
        ((fun ω ↦ (sampleMaxUncensored ω, sampleMaxTime ω)) ⁻¹' Sᶜ ∩ E_n) := fun ω hω ↦
      if hE : ω ∈ E_n then Or.inr ⟨fun hS' ↦ hω ⟨hS', hE⟩, hE⟩ else Or.inl hE
    rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono Set.inter_subset_right))]
    refine (measureReal_sub_inter_le_compl P_n L_z F_S).trans
      ((measureReal_mono hcov).trans ((measureReal_union_le _ _).trans ?_))
    rw [measureReal_compl hEn_meas, probReal_univ, hPE, hJ_apply hS_meas.compl]
  let b : ℝ := (n : ℝ) * ν + z * √((n : ℝ) * ν * (1 - ν))
  let K : Finset ℕ := (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ b)
  have hint_k (k : ℕ) : IntegrableOn
      (fun w : ℝ × ℝ ↦ (binomial (n - 2) (rhoUnit μF μG p w.1 w.2)).real {k}) S J_n :=
    Integrable.integrableOn (Integrable.of_bound
      ((measurable_binomial_real_singleton (n - 2) k).comp
        (measurable_rhoUnit μF μG hp0.le hp1.le)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
  obtain ⟨hsum_int, hsum_eq⟩ := integrableOn_and_setIntegral_finset_sum J_n S K hint_k
  have hfun_eq : (fun w : ℝ × ℝ ↦ (binomial (n - 2) (rhoUnit μF μG p w.1 w.2)).real
      {k : ℕ | (k : ℝ) ≤ b}) =
      fun w ↦ ∑ k ∈ K, (binomial (n - 2) (rhoUnit μF μG p w.1 w.2)).real {k} :=
    funext fun w ↦ binomial_real_sublevel_eq_sum n (rhoUnit μF μG p w.1 w.2) b
  have hg_int : IntegrableOn (fun w : ℝ × ℝ ↦ (binomial (n - 2) (rhoUnit μF μG p w.1 w.2)).real
      {k : ℕ | (k : ℝ) ≤ b}) S J_n := hfun_eq ▸ hsum_int
  have hFS_eq : P_n.real (F_S ∩ L_z) =
      ∫ w in S, (binomial (n - 2) (rhoUnit μF μG p w.1 w.2)).real {k : ℕ | (k : ℝ) ≤ b} ∂J_n := by
    have hset : F_S ∩ L_z = ⋃ k ∈ K, (F_S ∩ {ω | followupCount ω = k}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, L_z, K,
        Finset.mem_filter, Finset.mem_range]
      rw [standardizedFollowupStat_le_iff hν0 hν1 (by omega : 1 ≤ n)]
      exact ⟨fun ⟨hF', h4⟩ ↦
          ⟨followupCount ω, ⟨Nat.lt_succ_of_le (followupCount_le_card ω), h4⟩, hF', rfl⟩,
        fun ⟨_, ⟨_, hkb⟩, hF', rfl⟩ ↦ ⟨hF', hkb⟩⟩
    have hdisj : (K : Set ℕ).PairwiseDisjoint (fun k ↦ F_S ∩ {ω | followupCount ω = k}) :=
      fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.2.symm.trans h2.2)
    have hterm (k : ℕ) : P_n.real (F_S ∩ {ω | followupCount ω = k}) =
        ∫ w in S, (binomial (n - 2) (rhoUnit μF μG p w.1 w.2)).real {k} ∂J_n := by
      rw [show F_S ∩ {ω | followupCount ω = k} =
          {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧ 0 < sampleMaxUncensored ω ∧
            sampleMaxUncensored ω < sampleMaxTime ω ∧ followupCount ω = k} by
          ext ω; simp [F_S, E_n, and_assoc],
        measureReal_followupCount_eq_of_mem μF μG hp0.le hp1.le hn3 hS_meas]
    rw [hset, measureReal_biUnion_finset hdisj
      (fun k _ ↦ hFS_meas.inter (measurable_followupCount (measurableSet_singleton k)))]
    simp_rw [hterm, ← hsum_eq, hfun_eq]
  have hstep2 : |P_n.real (F_S ∩ L_z) - Φz * J_n.real S| ≤ η := by
    rw [hFS_eq,
      show Φz * J_n.real S = ∫ _ in S, Φz ∂J_n by rw [setIntegral_const, smul_eq_mul, mul_comm],
      ← integral_sub hg_int (integrableOn_const (hs := measure_ne_top J_n _))]
    have hnorm := norm_integral_le_integral_norm
      (f := fun w : ℝ × ℝ ↦ (binomial (n - 2) (rhoUnit μF μG p w.1 w.2)).real
        {k : ℕ | (k : ℝ) ≤ b} - Φz) (μ := J_n.restrict S)
    simp only [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ((setIntegral_mono_on
      (hg_int.sub (integrableOn_const (hs := measure_ne_top J_n _))).abs
      (integrableOn_const (hs := measure_ne_top J_n _)) hS_meas fun w hw ↦
        hBE n hn_BE (rhoUnit μF μG p w.1 w.2) (hrho_n w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2)).trans ?_)
    rw [setIntegral_const, smul_eq_mul]; exact mul_le_of_le_one_left hη.le hJ_S_le1
  have hstep3 : |Φz * J_n.real S - Φz| ≤ (1 - denomFn μF μG p n) + J_n.real (Sᶜ) := by
    have hpart_J : J_n.real S + J_n.real (Sᶜ) = denomFn μF μG p n := by
      rw [← measureReal_union disjoint_compl_right hS_meas.compl, Set.union_compl_self, hJ_univ]
    have h1m_nn : 0 ≤ 1 - J_n.real S := sub_nonneg.mpr hJ_S_le1
    rw [show Φz * J_n.real S - Φz = -(Φz * (1 - J_n.real S)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (cdf_nonneg _ z) h1m_nn)]
    exact (mul_le_of_le_one_left h1m_nn (cdf_le_one _ z)).trans_eq (by linarith)
  rw [Real.dist_eq]
  have htri : |P_n.real L_z - Φz| ≤ 5 * η := by
    linarith [abs_sub_le (P_n.real L_z) (P_n.real (F_S ∩ L_z)) Φz,
      abs_sub_le (P_n.real (F_S ∩ L_z)) (Φz * J_n.real S) Φz,
      hstep1, hstep2, hstep3, hden_le, hbox]
  exact lt_of_le_of_lt htri (by dsimp [η]; linarith)

private lemma tendsto_cond_of_tendsto_uncond {p τF τG ν : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : rightEndpoint μF = (τF : EReal)) (hG : rightEndpoint μG = (τG : EReal)) (hFG : τF < τG)
    {z L : ℝ} (huncond : Tendsto (fun n : ℕ ↦
      (sampleMeasure n μF μG p).real {ω | standardizedFollowupStat ν ω ≤ z}) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (cond (sampleMeasure n μF μG p)
      {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}).real
      {ω | standardizedFollowupStat ν ω ≤ z}) atTop (𝓝 L) := by
  have hdenom := tendsto_denomFn_one_alt μF μG hp0 hp1 hF hG hFG
  let E (n : ℕ) := {ω : Fin n → (ℝ × Bool) × ℝ |
    0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      (sampleMeasure n μF μG p).real {ω | standardizedFollowupStat ν ω ≤ z} -
        (sampleMeasure n μF μG p).real (E n ∩ {ω | standardizedFollowupStat ν ω ≤ z}))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
      (by simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdenom)
    · let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0.le hp1.le
      exact sub_nonneg.mpr (measureReal_mono Set.inter_subset_right)
    · let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0.le hp1.le
      refine (measureReal_sub_inter_le_compl (sampleMeasure n μF μG p) _ (E n)).trans_eq ?_
      rw [measureReal_compl (measurableSet_maxOrderEvent n), probReal_univ,
        denomFn_eq_measureReal_event μF μG hp0.le hp1.le n]
  have hnum : Tendsto (fun n : ℕ ↦
      (sampleMeasure n μF μG p).real (E n ∩ {ω | standardizedFollowupStat ν ω ≤ z}))
      atTop (𝓝 L) := by simpa only [sub_sub_cancel, sub_zero] using huncond.sub hdiff_zero
  have hdiv : Tendsto (fun n : ℕ ↦
      (sampleMeasure n μF μG p).real (E n ∩ {ω | standardizedFollowupStat ν ω ≤ z}) /
        denomFn μF μG p n) atTop (𝓝 L) :=
    (by simpa only [div_one] using hnum.div hdenom one_ne_zero : Tendsto (_ / _) _ _)
  refine hdiv.congr' ?_; filter_upwards [hdenom.eventually (lt_mem_nhds zero_lt_one)] with n _
  let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0.le hp1.le
  change (sampleMeasure n μF μG p).real (E n ∩ {ω | standardizedFollowupStat ν ω ≤ z}) /
      denomFn μF μG p n = _
  rw [measureReal_def (μ := cond _ _), cond_apply (measurableSet_maxOrderEvent n),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    denomFn_eq_measureReal_event μF μG hp0.le hp1.le n, div_eq_inv_mul]

private lemma rho_deficit_eventually_le {p τF τG aF aG : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : rightEndpoint μF = (τF : EReal)) (_haF : 0 < aF)
    (hF_tail : Tendsto (fun z : ℝ ↦ survivalFun μF (τF - z) / z) (𝓝[>] 0) (𝓝 aF)) (_haG : 0 < aG)
    (hG_tail : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG))
    (hFG : τF < τG) {A η : ℝ} (hA : 0 < A) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ t x : ℝ,
      τF - A / (n : ℝ) < t → t ≤ τF → τG - A / (n : ℝ) < x → x ≤ τG →
        0 < t ∧ τF < x ∧ √(n : ℝ) * uncensoredIncrement μF μG p t τF ≤ η ∧
        √(n : ℝ) * (1 - (censoredIncrement μF μG p t x + obsCdf μF μG p t)) ≤ η := by
  have hτF_pos : 0 < τF := rightEndpoint_pos_of_eq_coe hF
  have hcdfF : cdf μF τF = 1 := (rightEndpoint_le_coe_iff μF).mp hF.le
  have hAn : Tendsto (fun n : ℕ ↦ A / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hAnGT := tendsto_const_div_atTop_nhdsGT hA
  have hsq_zero : Tendsto (fun n : ℕ ↦ (aF + aG + 2) * A / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1,
    (hF_tail.comp hAnGT).eventually (gt_mem_nhds (lt_add_one aF)),
    (hG_tail.comp hAnGT).eventually (gt_mem_nhds (lt_add_one aG)),
    hAn.eventually (gt_mem_nhds hτF_pos), hAn.eventually (gt_mem_nhds (sub_pos.mpr hFG)),
    hsq_zero.eventually (gt_mem_nhds hη)] with n hn1 hF_ev hG_ev hAnτ hAnFG hsq_lt t x ht1 ht2 hx1 _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let z_n : ℝ := A / (n : ℝ); have hzn_pos : 0 < z_n := div_pos hA hn_pos
  have ht_pos : 0 < t := by linarith
  have hFx : τF < x := by linarith
  have hSF_le : survivalFun μF (τF - z_n) ≤ (aF + 1) * z_n := ((div_lt_iff₀ hzn_pos).mp hF_ev).le
  have hSG_le : survivalFun μG (τG - z_n) ≤ (aG + 1) * z_n := ((div_lt_iff₀ hzn_pos).mp hG_ev).le
  have hunc_le : uncensoredIncrement μF μG p t τF ≤ survivalFun μF (τF - z_n) := by
    rw [uncensoredIncrement_def]
    have hint_le := setIntegral_mono_on (s := Set.Ioc t τF)
      (integrable_survivalFun_measure μF μG).integrableOn
      (integrableOn_const (hs := measure_ne_top μF _)) measurableSet_Ioc
      fun y _ ↦ survivalFun_le_one μG y
    refine (mul_le_mul hp1.le hint_le
      (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ survivalFun_nonneg μG y) zero_le_one).trans ?_
    rw [one_mul, setIntegral_const, smul_eq_mul, mul_one]
    exact (measureReal_mono (Set.Ioc_subset_Ioc_left ht1.le)).trans_eq
      (by rw [μF.measureReal_Ioc_eq_cdf_sub (by linarith), hcdfF, survivalFun_def])
  have hdef_le : 1 - (censoredIncrement μF μG p t x + obsCdf μF μG p t) ≤ (aF + aG + 2) * z_n := by
    rw [one_sub_censoredIncrement_add_obsCdf_eq μF μG hp0.le hp1.le hF ht2 hFx.le]
    have h1 : (1 - p) * survivalFun μG x ≤ survivalFun μG (τG - z_n) :=
      (mul_le_of_le_one_left (survivalFun_nonneg μG x) (sub_le_self 1 hp0.le)).trans
        (antitone_survivalFun μG hx1.le)
    linarith [hunc_le, hSF_le, hSG_le]
  have hmul_eq : √(n : ℝ) * ((aF + aG + 2) * z_n) = (aF + aG + 2) * A / √(n : ℝ) := by
    dsimp only [z_n]; rw [eq_div_iff (Real.sqrt_pos.mpr hn_pos).ne', mul_right_comm,
      Real.mul_self_sqrt hn_pos.le, mul_left_comm, mul_div_cancel₀ _ hn_pos.ne']
  exact ⟨ht_pos, hFx,
    (mul_le_mul_of_nonneg_left ((hunc_le.trans hSF_le).trans (by nlinarith))
      (Real.sqrt_nonneg _)).trans (hmul_eq ▸ hsq_lt.le),
    (mul_le_mul_of_nonneg_left hdef_le (Real.sqrt_nonneg _)).trans (hmul_eq ▸ hsq_lt.le)⟩

private lemma rho_rate_case3 {p τF τG aF aG : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : rightEndpoint μF = (τF : EReal)) (h2FG : 2 * τF < τG) (haF : 0 < aF)
    (hF_tail : Tendsto (fun z : ℝ ↦ survivalFun μF (τF - z) / z) (𝓝[>] 0) (𝓝 aF)) (haG : 0 < aG)
    (hG_tail : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG))
    {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℝ × ℝ,
      τF - A / (n : ℝ) < w.1 → w.1 ≤ τF → τG - A / (n : ℝ) < w.2 → w.2 ≤ τG →
        √(n : ℝ) * |(rhoUnit μF μG p w.1 w.2 : ℝ) - nuATrue μF μG p τF| ≤ δ := by
  have hFG : τF < τG := by linarith [rightEndpoint_pos_of_eq_coe hF]
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_const_nhds (x := A)).div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (sub_pos.mpr h2FG)),
    rho_deficit_eventually_le μF μG hp0 hp1 hF haF hF_tail haG hG_tail hFG hA
      (lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2))] with n hn1 hAn2 hdef w hw1 hw2 hw3 hw4
  obtain ⟨ht_pos, hFx, hunc_bd, hdef_bd⟩ := hdef w.1 w.2 hw1 hw2 hw3 hw4
  have hsn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn1)
  have hD_le1 := censoredIncrement_add_obsCdf_le_one μF μG hp0.le hp1.le (hw2.trans hFx.le)
  have hD_pos : 0 < censoredIncrement μF μG p w.1 w.2 + obsCdf μF μG p w.1 := by
    nlinarith [hdef_bd.trans (min_le_right _ _), sub_nonneg.mpr hD_le1]
  have hq_mem := rhoA_mem_unitInterval μF μG hp0.le hp1.le w.1 w.2
  rw [rhoA_eq_div μF μG hp0.le hp1.le ht_pos.le] at hq_mem
  rw [rhoUnit_of_le μF μG p (by linarith : 2 * w.1 ≤ w.2), coe_rhoAUnit μF μG hp0.le hp1.le,
    rhoA_eq_div μF μG hp0.le hp1.le ht_pos.le, nuATrue_def]
  have htri := abs_ratio_Ioc_sub_target_le μF μG hp0.le ht_pos.le hw2 hD_pos hD_le1 hq_mem
  exact ((mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)).trans_eq (mul_add _ _ _)).trans
    ((add_le_add (hdef_bd.trans (min_le_left _ _)) (hunc_bd.trans (min_le_left _ _))).trans_eq
      (add_halves δ))

private lemma rho_rate_case2 {p τF τG aF aG : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : rightEndpoint μF = (τF : EReal)) (hFG : τF < τG) (hG2F : τG < 2 * τF)
    (haF : 0 < aF) (hF_tail : Tendsto (fun z : ℝ ↦ survivalFun μF (τF - z) / z) (𝓝[>] 0) (𝓝 aF))
    (haG : 0 < aG) (hG_tail : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG))
    (hcdf_reg : Tendsto
      (fun h : ℝ ↦ (cdf μF (2 * τF - τG + h) - cdf μF (2 * τF - τG)) / √|h|) (𝓝[≠] 0) (𝓝 0))
    {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℝ × ℝ,
      τF - A / (n : ℝ) < w.1 → w.1 ≤ τF → τG - A / (n : ℝ) < w.2 → w.2 ≤ τG →
        √(n : ℝ) * |(rhoUnit μF μG p w.1 w.2 : ℝ) - nuBTrue μF μG p τF τG| ≤ δ := by
  let y₀ : ℝ := 2 * τF - τG; have hy₀_pos : 0 < y₀ := sub_pos.mpr hG2F
  have h3A_pos : 0 < √(3 * A) := Real.sqrt_pos.mpr (by positivity)
  let η_reg : ℝ := δ / (3 * √(3 * A))
  obtain ⟨r_reg, hr_reg_pos, hreg⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp hcdf_reg).eventually
      (gt_mem_nhds (by positivity : 0 < η_reg)))
  have hAn : Tendsto (fun n : ℕ ↦ A / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hAn.eventually (gt_mem_nhds (half_pos hy₀_pos)),
    (hAn.const_mul 3).eventually (by simpa only [mul_zero] using gt_mem_nhds hr_reg_pos),
    rho_deficit_eventually_le μF μG hp0 hp1 hF haF hF_tail haG hG_tail hFG hA
      (lt_min (by positivity : 0 < δ / 3) (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hn1 hAn_half h3An hdef w hw1 hw2 hw3 hw4
  obtain ⟨ht_pos, hFx, hunc_bd, hdef_bd⟩ := hdef w.1 w.2 hw1 hw2 hw3 hw4
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn1)
  have hD_le1 := censoredIncrement_add_obsCdf_le_one μF μG hp0.le hp1.le (hw2.trans hFx.le)
  have hD_pos : 0 < censoredIncrement μF μG p w.1 w.2 + obsCdf μF μG p w.1 := by
    nlinarith [hdef_bd.trans (min_le_right _ _), sub_nonneg.mpr hD_le1]
  have hu_le_t : 2 * w.1 - w.2 ≤ w.1 := by linarith [hw2, hFx]
  have hq_mem := rhoB_mem_unitInterval μF μG hp0.le hp1.le w.1 w.2
  rw [rhoB_eq_div μF μG hp0.le hp1.le ht_pos.le] at hq_mem
  have h12 := abs_ratio_Ioc_sub_target_le μF μG hp0.le hu_le_t hw2 hD_pos hD_le1 hq_mem
  let h : ℝ := (2 * w.1 - w.2) - y₀
  have hh_abs : |h| ≤ 3 * (A / (n : ℝ)) := by
    rw [show h = 2 * (w.1 - τF) - (w.2 - τG) by dsimp [h, y₀]; ring, abs_le]
    constructor <;> linarith
  have h3_cdf : √(n : ℝ) * |cdf μF (2 * w.1 - w.2) - cdf μF y₀| ≤ δ / 3 := by
    rw [show 2 * w.1 - w.2 = y₀ + h by dsimp [h]; ring]
    by_cases hh0 : h = 0
    · rw [hh0, add_zero, sub_self, abs_zero, mul_zero]; positivity
    · have hsqh_pos : 0 < √|h| := Real.sqrt_pos.mpr (abs_pos.mpr hh0)
      have hquo_raw := hreg ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hh_abs.trans_lt h3An, hh0⟩
      change ‖(cdf μF (y₀ + h) - cdf μF y₀) / √|h| - 0‖ < η_reg at hquo_raw
      rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hsqh_pos] at hquo_raw
      have hsq_le : √|h| ≤ √(3 * A) / √(n : ℝ) := by
        rw [← Real.sqrt_div (by positivity : 0 ≤ 3 * A), mul_div_assoc]
        exact Real.sqrt_le_sqrt hh_abs
      have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      refine (mul_le_mul_of_nonneg_left (((div_lt_iff₀ hsqh_pos).mp hquo_raw).le.trans
        (mul_le_mul_of_nonneg_left hsq_le (by positivity))) (Real.sqrt_nonneg _)).trans_eq ?_
      dsimp only [η_reg]; field_simp [hsn, h3A_pos.ne']
  have h3_mid : |(p * ∫ y in Set.Ioc (2 * w.1 - w.2) τF, survivalFun μG y ∂μF) -
      nuBTrue μF μG p τF τG| ≤ |cdf μF (2 * w.1 - w.2) - cdf μF y₀| := by
    rw [nuBTrue_def, show 2 * τF - τG = y₀ from rfl, ← mul_sub, abs_mul, abs_of_pos hp0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp1.le).trans
      (abs_setIntegral_Ioc_sub_le μF μG (hu_le_t.trans hw2) (by dsimp [y₀]; linarith))
  rw [rhoUnit_of_lt μF μG p (by dsimp only [y₀] at hAn_half; linarith),
    coe_rhoBUnit μF μG hp0.le hp1.le, rhoB_eq_div μF μG hp0.le hp1.le ht_pos.le]
  have htri : |(p * ∫ y in Set.Ioc (2 * w.1 - w.2) w.1, survivalFun μG y ∂μF) /
        (censoredIncrement μF μG p w.1 w.2 + obsCdf μF μG p w.1) - nuBTrue μF μG p τF τG| ≤
      (1 - (censoredIncrement μF μG p w.1 w.2 + obsCdf μF μG p w.1)) +
        uncensoredIncrement μF μG p w.1 τF + |cdf μF (2 * w.1 - w.2) - cdf μF y₀| := by
    linarith [abs_sub_le ((p * ∫ y in Set.Ioc (2 * w.1 - w.2) w.1, survivalFun μG y ∂μF) /
      (censoredIncrement μF μG p w.1 w.2 + obsCdf μF μG p w.1))
      (p * ∫ y in Set.Ioc (2 * w.1 - w.2) τF, survivalFun μG y ∂μF)
      (nuBTrue μF μG p τF τG), h12, h3_mid]
  refine ((mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)).trans_eq
    (by ring)).trans ((add_le_add (add_le_add (hdef_bd.trans (min_le_left _ _))
      (hunc_bd.trans (min_le_left _ _))) h3_cdf).trans_eq (by ring))

/-- Theorem 5.1 Case 2 (`\label{thQ2}`, Eq. `\label{q01}`), unconditional CDF convergence under
`0 < p < 1`, `τF < τG < 2 * τF`, `\label{FGDspec}`, `\label{FGQ}`, and local CDF regularity. -/
theorem tendsto_standardizedFollowupStat_case2 {p τF τG aF aG : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : rightEndpoint μF = (τF : EReal)) (hG : rightEndpoint μG = (τG : EReal))
    (hFG : τF < τG) (hG2F : τG < 2 * τF) (haF : 0 < aF)
    (hF_tail : Tendsto (fun z : ℝ ↦ survivalFun μF (τF - z) / z) (𝓝[>] 0) (𝓝 aF)) (haG : 0 < aG)
    (hG_tail : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG))
    (hcdf_reg : Tendsto
      (fun h : ℝ ↦ (cdf μF (2 * τF - τG + h) - cdf μF (2 * τF - τG)) / √|h|) (𝓝[≠] 0) (𝓝 0))
    (z : ℝ) : Tendsto (fun n : ℕ ↦ (sampleMeasure n μF μG p).real
      {ω | standardizedFollowupStat (nuBTrue μF μG p τF τG) ω ≤ z})
      atTop (𝓝 (cdf (gaussianReal 0 1) z)) := by
  have hν := nuBTrue_mem_Ioo_of_lt_one μF μG hp0 hp1 hF hG hFG
  exact tendsto_standardizedFollowupStat_of_rho_rate μF μG hp0 hp1 hF hG hFG haF hF_tail haG
    hG_tail hν.1 hν.2 (fun _ hA _ hδ ↦
      rho_rate_case2 μF μG hp0 hp1 hF hFG hG2F haF hF_tail haG hG_tail hcdf_reg hA hδ) z

/-- Theorem 5.1 Case 2 (`\label{thQ2}`, Eq. `\label{q01}`), conditional CDF convergence given
`{0 < M_u(n) < M(n)}`. -/
theorem tendsto_cond_standardizedFollowupStat_case2 {p τF τG aF aG : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : rightEndpoint μF = (τF : EReal)) (hG : rightEndpoint μG = (τG : EReal))
    (hFG : τF < τG) (hG2F : τG < 2 * τF) (haF : 0 < aF)
    (hF_tail : Tendsto (fun z : ℝ ↦ survivalFun μF (τF - z) / z) (𝓝[>] 0) (𝓝 aF)) (haG : 0 < aG)
    (hG_tail : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG))
    (hcdf_reg : Tendsto
      (fun h : ℝ ↦ (cdf μF (2 * τF - τG + h) - cdf μF (2 * τF - τG)) / √|h|) (𝓝[≠] 0) (𝓝 0))
    (z : ℝ) : Tendsto (fun n : ℕ ↦ (cond (sampleMeasure n μF μG p)
      {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}).real
      {ω | standardizedFollowupStat (nuBTrue μF μG p τF τG) ω ≤ z})
      atTop (𝓝 (cdf (gaussianReal 0 1) z)) :=
  tendsto_cond_of_tendsto_uncond μF μG hp0 hp1 hF hG hFG
    (tendsto_standardizedFollowupStat_case2 μF μG hp0 hp1 hF hG hFG hG2F haF hF_tail haG hG_tail
      hcdf_reg z)

/-- Theorem 5.1 Case 2 (`\label{thQ2}`, Eq. `\label{q01}`), `TendstoInDistribution` form. -/
theorem tendstoInDistribution_standardizedFollowupStat_case2 {p : unitInterval} {τF τG aF aG : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hF : rightEndpoint μF = (τF : EReal))
    (hG : rightEndpoint μG = (τG : EReal)) (hFG : τF < τG) (hG2F : τG < 2 * τF) (haF : 0 < aF)
    (hF_tail : Tendsto (fun z : ℝ ↦ survivalFun μF (τF - z) / z) (𝓝[>] 0) (𝓝 aF)) (haG : 0 < aG)
    (hG_tail : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG))
    (hcdf_reg : Tendsto
      (fun h : ℝ ↦ (cdf μF (2 * τF - τG + h) - cdf μF (2 * τF - τG)) / √|h|) (𝓝[≠] 0) (𝓝 0)) :
    TendstoInDistribution (fun n : ℕ ↦ @standardizedFollowupStat (nuBTrue μF μG p τF τG) n)
      atTop id (fun n ↦ sampleMeasure n μF μG p) (gaussianReal 0 1) := by
  refine TendstoInDistribution.of_tendsto_cdf
    (fun _ ↦ (measurable_standardizedFollowupStat _).aemeasurable) measurable_id.aemeasurable
    fun z ↦ ?_
  rw [Measure.map_id]; simp_rw [Measure.cdf_map (sampleMeasure _ μF μG p) _
    (measurable_standardizedFollowupStat _).aemeasurable z]
  exact tendsto_standardizedFollowupStat_case2 μF μG hp0 hp1 hF hG hFG hG2F haF hF_tail haG hG_tail
    hcdf_reg z

/-- Theorem 5.1 Case 3 (`\label{thQ2}`, Eq. `\label{q02}`), unconditional CDF convergence under
`0 < p < 1`, `2 * τF < τG`, `\label{FGDspec}`, and `\label{FGQ}`. -/
theorem tendsto_standardizedFollowupStat_case3 {p τF τG aF aG : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : rightEndpoint μF = (τF : EReal)) (hG : rightEndpoint μG = (τG : EReal))
    (h2FG : 2 * τF < τG) (haF : 0 < aF)
    (hF_tail : Tendsto (fun z : ℝ ↦ survivalFun μF (τF - z) / z) (𝓝[>] 0) (𝓝 aF)) (haG : 0 < aG)
    (hG_tail : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG)) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ (sampleMeasure n μF μG p).real
        {ω | standardizedFollowupStat (nuATrue μF μG p τF) ω ≤ z})
      atTop (𝓝 (cdf (gaussianReal 0 1) z)) := by
  have hFG : τF < τG := by linarith [rightEndpoint_pos_of_eq_coe hF]
  exact tendsto_standardizedFollowupStat_of_rho_rate μF μG hp0 hp1 hF hG hFG haF hF_tail haG
    hG_tail (nuATrue_pos μF μG hp0 hF (hG ▸ EReal.coe_lt_coe_iff.mpr hFG))
    (nuATrue_lt_one_of_lt_one μF μG hp0.le hp1 τF)
    (fun _ hA _ hδ ↦ rho_rate_case3 μF μG hp0 hp1 hF h2FG haF hF_tail haG hG_tail hA hδ) z

/-- Theorem 5.1 Case 3 (`\label{thQ2}`, Eq. `\label{q02}`), conditional CDF convergence given
`{0 < M_u(n) < M(n)}`. -/
theorem tendsto_cond_standardizedFollowupStat_case3 {p τF τG aF aG : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : rightEndpoint μF = (τF : EReal)) (hG : rightEndpoint μG = (τG : EReal))
    (h2FG : 2 * τF < τG) (haF : 0 < aF)
    (hF_tail : Tendsto (fun z : ℝ ↦ survivalFun μF (τF - z) / z) (𝓝[>] 0) (𝓝 aF)) (haG : 0 < aG)
    (hG_tail : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG)) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ (cond (sampleMeasure n μF μG p)
        {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}).real
        {ω | standardizedFollowupStat (nuATrue μF μG p τF) ω ≤ z})
      atTop (𝓝 (cdf (gaussianReal 0 1) z)) :=
  tendsto_cond_of_tendsto_uncond μF μG hp0 hp1 hF hG (by linarith [rightEndpoint_pos_of_eq_coe hF])
    (tendsto_standardizedFollowupStat_case3 μF μG hp0 hp1 hF hG h2FG haF hF_tail haG hG_tail z)

/-- Theorem 5.1 Case 3 (`\label{thQ2}`, Eq. `\label{q02}`), `TendstoInDistribution` form. -/
theorem tendstoInDistribution_standardizedFollowupStat_case3 {p : unitInterval} {τF τG aF aG : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hF : rightEndpoint μF = (τF : EReal))
    (hG : rightEndpoint μG = (τG : EReal)) (h2FG : 2 * τF < τG) (haF : 0 < aF)
    (hF_tail : Tendsto (fun z : ℝ ↦ survivalFun μF (τF - z) / z) (𝓝[>] 0) (𝓝 aF)) (haG : 0 < aG)
    (hG_tail : Tendsto (fun z : ℝ ↦ survivalFun μG (τG - z) / z) (𝓝[>] 0) (𝓝 aG)) :
    TendstoInDistribution (fun n : ℕ ↦ @standardizedFollowupStat (nuATrue μF μG p τF) n)
      atTop id (fun n ↦ sampleMeasure n μF μG p) (gaussianReal 0 1) := by
  refine TendstoInDistribution.of_tendsto_cdf
    (fun _ ↦ (measurable_standardizedFollowupStat _).aemeasurable) measurable_id.aemeasurable
    fun z ↦ ?_
  rw [Measure.map_id]; simp_rw [Measure.cdf_map (sampleMeasure _ μF μG p) _
    (measurable_standardizedFollowupStat _).aemeasurable z]
  exact tendsto_standardizedFollowupStat_case3 μF μG hp0 hp1 hF hG h2FG haF hF_tail haG hG_tail z

end Theorem51Alt

/-! ### 5. Intended-Domain Non-Vacuity Witnesses (`truncExpMeasure` & `uniformMeasure`) -/

private lemma tendsto_survivalFun_truncExpMeasure_div {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    Tendsto (fun z : ℝ ↦ survivalFun (truncExpMeasure r b) (b - z) / z) (𝓝[>] 0)
      (𝓝 (r * Real.exp (-(r * b)) / (1 - Real.exp (-(r * b))))) := by
  have hd : HasDerivAt (fun z : ℝ ↦ Real.exp (r * z)) r 0 := by
    simpa [mul_one, mul_zero, Real.exp_zero] using ((hasDerivAt_id (0 : ℝ)).const_mul r).exp
  have hslope : Tendsto (fun z : ℝ ↦ (Real.exp (r * z) - 1) / z) (𝓝[>] 0) (𝓝 r) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 (fun _ (hz : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hz))).congr
      fun z ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  have hden_ne : 1 - Real.exp (-(r * b)) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  have hlim := hslope.const_mul (Real.exp (-(r * b)) / (1 - Real.exp (-(r * b))))
  rw [show Real.exp (-(r * b)) / (1 - Real.exp (-(r * b))) * r =
      r * Real.exp (-(r * b)) / (1 - Real.exp (-(r * b))) by ring] at hlim
  refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hb] with z hz
  rw [survivalFun_def, cdf_truncExpMeasure hr hb (b - z), ite_eq_right (by linarith [hz.2]),
    ite_eq_right (by linarith [hz.1]),
    show Real.exp (-(r * (b - z))) = Real.exp (-(r * b)) * Real.exp (r * z) by
      rw [← Real.exp_add]; congr 1; ring]
  field_simp [hden_ne, hz.1.ne']; ring

private lemma hasDerivAt_cdf_truncExpMeasure {r b y₀ : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hy₀ : y₀ ∈ Set.Ioo 0 b) : HasDerivAt (cdf (truncExpMeasure r b))
      (r * Real.exp (-(r * y₀)) / (1 - Real.exp (-(r * b)))) y₀ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -r * x) (-r) y₀ := by
    simpa only [mul_one] using (hasDerivAt_id' y₀).const_mul (-r)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-r * x)) (r * Real.exp (-(r * y₀))) y₀ := by
    simpa [neg_mul, mul_comm] using h1.exp.const_sub 1
  refine (by simpa only [neg_mul] using h2.div_const (1 - Real.exp (-(r * b))) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-(r * x))) / (1 - Real.exp (-(r * b)))) _ y₀
      ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hy₀.1 hy₀.2] with x hx
  rw [cdf_truncExpMeasure hr hb x, ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.2)]

private lemma tendsto_survivalFun_uniformMeasure_div {τG : ℝ} (hτG : 0 < τG) :
    Tendsto (fun z : ℝ ↦ survivalFun (uniformMeasure 0 τG) (τG - z) / z) (𝓝[>] 0) (𝓝 (1 / τG)) := by
  refine tendsto_const_nhds.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hτG] with z hz
  rw [survivalFun_def, cdf_uniformMeasure hτG (τG - z), ite_eq_right (by linarith [hz.2]),
    ite_eq_right (by linarith [hz.1]), sub_zero, sub_zero]; field_simp [hτG.ne', hz.1.ne']; ring

/-- Intended-domain non-vacuity witness for Theorem 5.1 Case 2 (`\label{q01}`). -/
theorem case2_truncExp_uniform_witness :
    IsNonnegContinuousProb (truncExpMeasure 1 5) ∧ IsNonnegContinuousProb (uniformMeasure 0 8) ∧
      nuBTrue (truncExpMeasure 1 5) (uniformMeasure 0 8) (4 / 5) 5 8 ∈ Set.Ioo (0 : ℝ) 1 ∧
      Tendsto (fun h : ℝ ↦
        (cdf (truncExpMeasure 1 5) (2 + h) - cdf (truncExpMeasure 1 5) 2) / √|h|) (𝓝[≠] 0) (𝓝 0) ∧
      ∀ z : ℝ, Tendsto (fun n : ℕ ↦ (cond (sampleMeasure n (truncExpMeasure 1 5)
          (uniformMeasure 0 8) (4 / 5))
          {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}).real
          {ω | standardizedFollowupStat
            (nuBTrue (truncExpMeasure 1 5) (uniformMeasure 0 8) (4 / 5) 5 8) ω ≤ z})
          atTop (𝓝 (cdf (gaussianReal 0 1) z)) := by
  let _ := isNonnegContinuousProb_truncExpMeasure one_pos (by norm_num : (0 : ℝ) < 5)
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl (by norm_num : (0 : ℝ) < 8)
  have hF := rightEndpoint_truncExpMeasure one_pos (by norm_num : (0 : ℝ) < 5)
  have hG := rightEndpoint_uniformMeasure (by norm_num : (0 : ℝ) < 8)
  have haF : 0 < 1 * Real.exp (-(1 * (5 : ℝ))) / (1 - Real.exp (-(1 * (5 : ℝ)))) :=
    div_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  have hF_tail := tendsto_survivalFun_truncExpMeasure_div one_pos (by norm_num : (0 : ℝ) < 5)
  have hG_tail := tendsto_survivalFun_uniformMeasure_div (by norm_num : (0 : ℝ) < 8)
  have hreg2 := tendsto_cdf_sub_div_sqrt_of_hasDerivAt (truncExpMeasure 1 5)
    (hasDerivAt_cdf_truncExpMeasure (y₀ := 2) one_pos (by norm_num) ⟨by norm_num, by norm_num⟩)
  have hreg : Tendsto (fun h : ℝ ↦ (cdf (truncExpMeasure 1 5) (2 * 5 - 8 + h) -
      cdf (truncExpMeasure 1 5) (2 * 5 - 8)) / √|h|) (𝓝[≠] 0) (𝓝 0) := by norm_num; exact hreg2
  have _ := tendstoInDistribution_standardizedFollowupStat_case2 (truncExpMeasure 1 5)
    (uniformMeasure 0 8) (p := ⟨4 / 5, by norm_num⟩) (by norm_num) (by norm_num) hF hG
    (by norm_num) (by norm_num) haF hF_tail (by norm_num) hG_tail hreg
  exact ⟨inferInstance, inferInstance,
    nuBTrue_mem_Ioo_of_lt_one _ _ (by norm_num) (by norm_num) hF hG (by norm_num), hreg2,
    tendsto_cond_standardizedFollowupStat_case2 _ _ (by norm_num) (by norm_num) hF hG
      (by norm_num) (by norm_num) haF hF_tail (by norm_num) hG_tail hreg⟩

/-- Intended-domain non-vacuity witness for Theorem 5.1 Case 3 (`\label{q02}`). -/
theorem case3_truncExp_uniform_witness :
    IsNonnegContinuousProb (truncExpMeasure 1 5) ∧ IsNonnegContinuousProb (uniformMeasure 0 12) ∧
      nuATrue (truncExpMeasure 1 5) (uniformMeasure 0 12) (4 / 5) 5 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ z : ℝ, Tendsto (fun n : ℕ ↦ (cond (sampleMeasure n (truncExpMeasure 1 5)
          (uniformMeasure 0 12) (4 / 5))
          {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}).real
          {ω | standardizedFollowupStat
            (nuATrue (truncExpMeasure 1 5) (uniformMeasure 0 12) (4 / 5) 5) ω ≤ z})
          atTop (𝓝 (cdf (gaussianReal 0 1) z)) := by
  let _ := isNonnegContinuousProb_truncExpMeasure one_pos (by norm_num : (0 : ℝ) < 5)
  let _ := isNonnegContinuousProb_uniformMeasure le_rfl (by norm_num : (0 : ℝ) < 12)
  have hF := rightEndpoint_truncExpMeasure one_pos (by norm_num : (0 : ℝ) < 5)
  have hG := rightEndpoint_uniformMeasure (by norm_num : (0 : ℝ) < 12)
  have haF : 0 < 1 * Real.exp (-(1 * (5 : ℝ))) / (1 - Real.exp (-(1 * (5 : ℝ)))) :=
    div_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  have hF_tail := tendsto_survivalFun_truncExpMeasure_div one_pos (by norm_num : (0 : ℝ) < 5)
  have hG_tail := tendsto_survivalFun_uniformMeasure_div (by norm_num : (0 : ℝ) < 12)
  have _ := tendstoInDistribution_standardizedFollowupStat_case3 (truncExpMeasure 1 5)
    (uniformMeasure 0 12) (p := ⟨4 / 5, by norm_num⟩) (by norm_num) (by norm_num) hF hG
    (by norm_num) haF hF_tail (by norm_num) hG_tail
  exact ⟨inferInstance, inferInstance,
    ⟨nuATrue_pos _ _ (by norm_num) hF (hG ▸ EReal.coe_lt_coe_iff.mpr (by norm_num)),
      nuATrue_lt_one_of_lt_one _ _ (by norm_num) (by norm_num) 5⟩,
    tendsto_cond_standardizedFollowupStat_case3 _ _ (by norm_num) (by norm_num) hF hG
      (by norm_num) haF hF_tail (by norm_num) hG_tail⟩

end Papers.arxiv_2109_02817
