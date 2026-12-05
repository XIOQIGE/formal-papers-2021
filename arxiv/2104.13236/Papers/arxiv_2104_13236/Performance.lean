module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Hamzeh Beyranvand, Mohammad
   Javad Emadi, "UAV-Assisted Underwater Sensor Networks using RF and Optical Wireless Links",
   arXiv:2104.13236 (v1), https://arxiv.org/abs/2104.13236, DOI:
   https://doi.org/10.1109/JLT.2021.3114163. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.GammaLaplaceTransform
public import Papers.arxiv_2104_13236.FsoDts
public import Papers.arxiv_2104_13236.FsoRrs
public import Papers.arxiv_2104_13236.Tracking

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# End-to-End Outage Probability, DBF Average BER, and Qualitative Monotonicity

This module formalizes under standard Lean axioms Section 3-B (`\label{Sec:Sec3}`, outage
probability, Eqs. (34)–(36)), Section 3-C (demodulate-buffer-forward average BER, Eq. (37) and
exact Gamma–Laplace transforms), and Section 4 qualitative monotonicity properties (clear < snowy
< foggy weather regimes, path-loss / distance / pointing-jitter degradation, and RRS vs DTS
downlink dominance). Closed-form BER counterexamples (Eqs. (38)–(41)) and the joint non-vacuity
witness are formalized in `Papers.arxiv_2104_13236.BerCounterexamples`.

## Main declarations

* `Papers.arxiv_2104_13236.TripleHopLink.endToEndSnrMeasure`,
  `Papers.arxiv_2104_13236.TripleHopLink.outageProbability`,
  `Papers.arxiv_2104_13236.TripleHopLink.outageProbability_eq`,
  `Papers.arxiv_2104_13236.TripleHopLink.outageProbability_inclusion_exclusion`: end-to-end
  minimum-SNR probability measure across independent UWOC, FSO, and RF hops, closed-form product
  complement Eq. (36), and 7-term inclusion–exclusion expansion Eq. (34).
* `Papers.arxiv_2104_13236.ookBerP`, `Papers.arxiv_2104_13236.ookBerQ`,
  `Papers.arxiv_2104_13236.TripleHopLink.hop1Ber`,
  `Papers.arxiv_2104_13236.TripleHopLink.hop2Ber`,
  `Papers.arxiv_2104_13236.TripleHopLink.hop3Ber`,
  `Papers.arxiv_2104_13236.TripleHopLink.dbfEndToEndBer`,
  `Papers.arxiv_2104_13236.RfLink.ber_eq_integral`,
  `Papers.arxiv_2104_13236.RfLink.ber_one_left`: single-hop Gamma–Laplace BERs, end-to-end DBF
  BER Eq. (37), and exact RF BER integral / rational-power specializations.
* `Papers.arxiv_2104_13236.FsoLink.cdf_rrsSnrMeasure_lt_dtsSnrMeasure_downlink`,
  `Papers.arxiv_2104_13236.TripleHopLink.outageProbability_rrs_lt_dts_downlink`,
  `Papers.arxiv_2104_13236.TripleHopLink.dbfEndToEndBer_rrs_lt_dts_downlink`,
  `Papers.arxiv_2104_13236.table3TripleHopLink_outageProbability_clear_lt_snowy`,
  `Papers.arxiv_2104_13236.table3TripleHopLink_outageProbability_snowy_lt_foggy`,
  `Papers.arxiv_2104_13236.table3TripleHopLink_dbfEndToEndBer_clear_lt_snowy`,
  `Papers.arxiv_2104_13236.table3TripleHopLink_dbfEndToEndBer_snowy_lt_foggy`,
  `Papers.arxiv_2104_13236.FsoLink.cdf_dtsSnrMeasure_lt_of_pointingJitterStd_lt`,
  `Papers.arxiv_2104_13236.FsoLink.cdf_dtsSnrMeasure_lt_of_distance_lt`,
  `Papers.arxiv_2104_13236.FsoLink.cdf_rrsSnrMeasure_lt_of_distance_lt`,
  `Papers.arxiv_2104_13236.UwocLink.cdf_snrMeasure_lt_of_scale_lt`,
  `Papers.arxiv_2104_13236.UwocLink.cdf_snrMeasure_lt_of_distance_lt`,
  `Papers.arxiv_2104_13236.RfLink.cdf_snrMeasure_lt_of_snrRate_lt`: strict weather ordering,
  RRS vs DTS downlink dominance, and path-loss / distance / power / pointing-jitter monotonicity.

## Source correspondence

* `Manuscript.tex` (`arXiv:2104.13236v1`):
  - Section 3-B (`\label{Eq:Eq34}`–`\label{Eq:Eq36}`): `TripleHopLink.endToEndSnrMeasure`,
    `TripleHopLink.outageProbability`, `TripleHopLink.outageProbability_eq`,
    `TripleHopLink.outageProbability_inclusion_exclusion`.
  - Section 3-C: `ookBerP`, `ookBerQ`,
    `TripleHopLink.hop1Ber`, `TripleHopLink.hop2Ber`, `TripleHopLink.hop3Ber`,
    `TripleHopLink.dbfEndToEndBer`, `RfLink.ber_eq_integral`, `RfLink.ber_one_left`.
  - Section 4:
    `FsoLink.cdf_rrsSnrMeasure_lt_dtsSnrMeasure_downlink`,
    `TripleHopLink.outageProbability_rrs_lt_dts_downlink`,
    `TripleHopLink.dbfEndToEndBer_rrs_lt_dts_downlink`,
    `table3TripleHopLink_outageProbability_clear_lt_snowy`,
    `table3TripleHopLink_outageProbability_snowy_lt_foggy`,
    `table3TripleHopLink_dbfEndToEndBer_clear_lt_snowy`,
    `table3TripleHopLink_dbfEndToEndBer_snowy_lt_foggy`,
    `FsoLink.cdf_dtsSnrMeasure_lt_of_distance_lt`,
    `FsoLink.cdf_rrsSnrMeasure_lt_of_distance_lt`, `UwocLink.cdf_snrMeasure_lt_of_distance_lt`.

## Formalization Notes

None directly formalized in this module; see `Papers.arxiv_2104_13236.BerCounterexamples` for
counterexamples to the printed closed-form BER approximations Eqs. (38)–(41).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability TauCeti.Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2104_13236

/-! ### 1. End-to-End Outage Probability (Section 3-B, Eqs. (34)–(36)) -/

section OutageProbability

private lemma prod_measureReal_gt_three {μ₁ μ₂ μ₃ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] (t : ℝ) :
    (μ₁.prod (μ₂.prod μ₃)).real {p : ℝ × ℝ × ℝ | t < min p.1 (min p.2.1 p.2.2)} =
      (1 - cdf μ₁ t) * (1 - cdf μ₂ t) * (1 - cdf μ₃ t) := by
  have hset : {p : ℝ × ℝ × ℝ | t < min p.1 (min p.2.1 p.2.2)} =
      (Set.Ioi t) ×ˢ ((Set.Ioi t) ×ˢ (Set.Ioi t)) := by
    ext ⟨x₁, x₂, x₃⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi, lt_min_iff]
  rw [hset, measureReal_prod_prod, measureReal_prod_prod,
    Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf,
    Measure.measureReal_Ioi_eq_one_sub_cdf, mul_assoc]

private lemma cdf_min_three_prod (μ₁ μ₂ μ₃ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] (t : ℝ) :
    cdf ((μ₁.prod (μ₂.prod μ₃)).map (fun p : ℝ × ℝ × ℝ ↦ min p.1 (min p.2.1 p.2.2))) t =
      1 - (1 - cdf μ₁ t) * (1 - cdf μ₂ t) * (1 - cdf μ₃ t) := by
  have hmeas : Measurable (fun p : ℝ × ℝ × ℝ ↦ min p.1 (min p.2.1 p.2.2)) := by fun_prop
  have _ : IsProbabilityMeasure
      ((μ₁.prod (μ₂.prod μ₃)).map (fun p : ℝ × ℝ × ℝ ↦ min p.1 (min p.2.1 p.2.2))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have htail := Measure.measureReal_Ioi_eq_one_sub_cdf
    ((μ₁.prod (μ₂.prod μ₃)).map (fun p : ℝ × ℝ × ℝ ↦ min p.1 (min p.2.1 p.2.2))) t
  have hmap : ((μ₁.prod (μ₂.prod μ₃)).map (fun p : ℝ × ℝ × ℝ ↦ min p.1 (min p.2.1 p.2.2))).real
      (Set.Ioi t) =
      (μ₁.prod (μ₂.prod μ₃)).real {p : ℝ × ℝ × ℝ | t < min p.1 (min p.2.1 p.2.2)} := by
    rw [map_measureReal_apply hmeas measurableSet_Ioi]
    rfl
  rw [hmap, prod_measureReal_gt_three] at htail
  linarith

private lemma ae_pos_prod_min {μ₁ μ₂ μ₃ : Measure ℝ}
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    (h₁ : ∀ᵐ x ∂μ₁, 0 < x) (h₂ : ∀ᵐ x ∂μ₂, 0 < x) (h₃ : ∀ᵐ x ∂μ₃, 0 < x) :
    ∀ᵐ γ ∂((μ₁.prod (μ₂.prod μ₃)).map (fun p : ℝ × ℝ × ℝ ↦ min p.1 (min p.2.1 p.2.2))),
      0 < γ := by
  refine (ae_map_iff (by fun_prop) measurableSet_Ioi).mpr ?_
  have h23 : ∀ᵐ q : ℝ × ℝ ∂(μ₂.prod μ₃), q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
      (h₂.mono fun _ hx ↦ h₃.mono fun _ hy ↦ ⟨hx, hy⟩)
  have h12 : ∀ᵐ p : ℝ × ℝ × ℝ ∂(μ₁.prod (μ₂.prod μ₃)),
      p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi))).mpr
      (h₁.mono fun _ hx ↦ h23.mono fun _ hq ↦ ⟨hx, hq⟩)
  filter_upwards [h12] with p hp
  exact lt_min hp.1 (lt_min hp.2.1 hp.2.2)

private lemma measure_Ioi_zero_pos_of_ae {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ᵐ γ ∂μ, 0 < γ) : 0 < μ (Set.Ioi 0) := by
  have hcompl : μ (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    rw [ae_iff] at h
    convert h using 2
    ext x
    simp
  have huniv : μ Set.univ = 1 := measure_univ
  rw [← Set.union_compl_self (Set.Ioi (0 : ℝ)),
    measure_union disjoint_compl_right measurableSet_Ioi.compl, hcompl, add_zero] at huniv
  rw [huniv]
  exact zero_lt_one

private lemma cdf_eq_zero_of_ae_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, 0 < x) {γ : ℝ} (hγ : γ ≤ 0) : cdf μ γ = 0 :=
  Measure.cdf_eq_zero_of_ae_lt μ (h.mono fun _ hx ↦ hγ.trans_lt hx)

private lemma cdf_pos_and_lt_one_of_pos_on_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) {γ : ℝ} (hγ : 0 < γ) :
    0 < cdf μ γ ∧ cdf μ γ < 1 := by
  constructor
  · have hpos_meas : 0 < μ (Set.Ioc 0 γ) := by
      rw [hμ, withDensity_apply _ measurableSet_Ioc, setLIntegral_pos_iff hf_meas.ennreal_ofReal]
      have hsub : Set.Ioc 0 γ ⊆ Function.support (fun x ↦ ENNReal.ofReal (f x)) ∩ Set.Ioc 0 γ :=
        fun x hx ↦ ⟨Function.mem_support.mpr (ENNReal.ofReal_pos.mpr (hf_pos x hx.1)).ne', hx⟩
      exact lt_of_lt_of_le (by simp [hγ]) (measure_mono hsub)
    have hlt := (Measure.measure_Ioc_pos_iff_cdf_lt μ).mp hpos_meas
    exact (cdf_nonneg μ 0).trans_lt hlt
  · rw [← sub_pos, ← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_def]
    have hpos_meas : 0 < μ (Set.Ioi γ) := by
      rw [hμ, withDensity_apply _ measurableSet_Ioi, setLIntegral_pos_iff hf_meas.ennreal_ofReal]
      have hsub : Set.Ioi γ ⊆ Function.support (fun x ↦ ENNReal.ofReal (f x)) ∩ Set.Ioi γ :=
        fun x hx ↦ ⟨Function.mem_support.mpr
          (ENNReal.ofReal_pos.mpr (hf_pos x (hγ.trans hx))).ne', hx⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    exact ENNReal.toReal_pos hpos_meas.ne' (measure_ne_top _ _)

namespace FsoLink

/-- `f.snrMeasure scheme dir` is a probability measure for every scheme and link direction. -/
instance isProbabilityMeasure_snrMeasure (f : FsoLink) (scheme : FsoScheme) (dir : LinkDirection) :
    IsProbabilityMeasure (f.snrMeasure scheme dir) := by
  cases scheme <;> simp only [snrMeasure_dts, snrMeasure_rrs] <;> infer_instance

/-- `f.snrMeasure scheme dir` has null singletons for every scheme and link direction. -/
instance nullSingletonClass_snrMeasure (f : FsoLink) (scheme : FsoScheme) (dir : LinkDirection) :
    NullSingletonClass (f.snrMeasure scheme dir) := by
  cases scheme <;> simp only [snrMeasure_dts, snrMeasure_rrs] <;> infer_instance

/-- `f.snrMeasure scheme dir` is concentrated almost everywhere on `(0, ∞)`. -/
theorem ae_pos_snrMeasure (f : FsoLink) (scheme : FsoScheme) (dir : LinkDirection) :
    ∀ᵐ γ ∂f.snrMeasure scheme dir, 0 < γ := by
  cases scheme
  · rw [snrMeasure_dts]; exact f.ae_pos_dtsSnrMeasure dir
  · rw [snrMeasure_rrs]; exact f.ae_pos_rrsSnrMeasure dir

/-- `f.snrMeasure scheme dir` assigns unit (strictly positive) mass to `(0, ∞)`. -/
theorem snrMeasure_Ioi_zero_pos (f : FsoLink) (scheme : FsoScheme) (dir : LinkDirection) :
    0 < f.snrMeasure scheme dir (Set.Ioi 0) := by
  cases scheme
  · rw [snrMeasure_dts]; exact f.dtsSnrMeasure_Ioi_zero_pos dir
  · rw [snrMeasure_rrs]; exact f.rrsSnrMeasure_Ioi_zero_pos dir

end FsoLink

private lemma uwoc_cdf_pos_and_lt_one (u : UwocLink) {γ : ℝ} (hγ : 0 < γ) :
    0 < cdf u.snrMeasure γ ∧ cdf u.snrMeasure γ < 1 := by
  have hpdf : ∀ x > 0, 0 < logNormalPowerPDFReal (2 * (-2 * u.logAmpVariance))
      (4 * u.turbulenceVarNNReal) (u.pointingJitterRatio ^ 2 / 2)
      (u.avgSnr * (u.pointingGain * u.pathLoss) ^ 2) x := fun x hx ↦
    logNormalPowerPDFReal_pos _ (mul_ne_zero (by norm_num) u.turbulenceVarNNReal_ne_zero)
      (half_pos (sq_pos_of_pos u.pointingJitterRatio_pos))
      (mul_pos u.avgSnr_pos (sq_pos_of_pos (mul_pos u.pointingGain_pos u.pathLoss_pos))) hx
  refine cdf_pos_and_lt_one_of_pos_on_Ioi ?_ ?_ hpdf hγ
  · rw [u.snrMeasure_eq_logNormalPowerMeasure, logNormalPowerMeasure_def]
    rfl
  · exact measurable_logNormalPowerPDFReal _ _ _ _

private lemma dtsChannelPDFExact_pos (f : FsoLink) (dir : LinkDirection) {x : ℝ} (hx : 0 < x) :
    0 < f.dtsChannelPDFExact dir x := by
  set c := f.pointingFraction * f.pathLoss dir
  set a := f.pointingRatio ^ 2
  have hc : 0 < c := mul_pos f.pointingFraction_pos (f.pathLoss_pos dir)
  have ha : 0 < a := sq_pos_of_pos f.pointingRatio_pos
  rw [FsoLink.dtsChannelPDFExact_def, ite_eq_left hx]
  refine mul_pos (div_pos (mul_pos ha (Real.rpow_pos_of_pos hx _))
    (Real.rpow_pos_of_pos hc _)) ?_
  have hy : 0 < x / c := div_pos hx hc
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-a) * birnbaumSaundersPDFReal f.alpha f.beta t)
      (Set.Ioi (x / c)) := by
    have hbd : IntegrableOn (fun t : ℝ ↦ (x / c) ^ (-a) * birnbaumSaundersPDFReal f.alpha f.beta t)
        (Set.Ioi (x / c)) :=
      ((integrable_birnbaumSaundersPDFReal f.alpha f.beta).const_mul _).integrableOn
    refine hbd.mono' ?_ ?_
    · exact ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (hy.trans ht).ne').aestronglyMeasurable
        measurableSet_Ioi).mul
        (measurable_birnbaumSaundersPDFReal f.alpha f.beta).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnn := birnbaumSaundersPDFReal_nonneg f.alpha f.beta t
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hy.trans ht).le _) hnn)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hy ht.le (neg_nonpos.mpr ha.le)) hnn
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (hy.trans ht).le _) (birnbaumSaundersPDFReal_nonneg _ _ _)
  · have hsub : Set.Ioi (x / c) ⊆
        Function.support (fun t : ℝ ↦ t ^ (-a) * birnbaumSaundersPDFReal f.alpha f.beta t) ∩
          Set.Ioi (x / c) := fun t ht ↦
      ⟨Function.mem_support.mpr (mul_pos (Real.rpow_pos_of_pos (hy.trans ht) _)
        ((birnbaumSaundersPDFReal_pos_iff f.alpha_pos f.beta_pos).mpr (hy.trans ht))).ne', ht⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma fso_cdf_pos_and_lt_one (f : FsoLink) (scheme : FsoScheme) (dir : LinkDirection)
    {γ : ℝ} (hγ : 0 < γ) :
    0 < cdf (f.snrMeasure scheme dir) γ ∧ cdf (f.snrMeasure scheme dir) γ < 1 := by
  cases scheme
  · rw [FsoLink.snrMeasure_dts]
    have hpdf : ∀ x > 0, 0 < f.dtsSnrPDFExact dir x := fun x hx ↦ by
      rw [FsoLink.dtsSnrPDFExact_def, ite_eq_left hx]
      exact mul_pos (dtsChannelPDFExact_pos f dir
        (Real.sqrt_pos.mpr (div_pos hx (f.dtsAvgSnr_pos dir))))
        (div_pos (Real.sqrt_pos.mpr (div_pos hx (f.dtsAvgSnr_pos dir))) (mul_pos two_pos hx))
    exact cdf_pos_and_lt_one_of_pos_on_Ioi (f.dtsSnrMeasure_eq_withDensity dir)
      (f.measurable_dtsSnrPDFExact dir) hpdf hγ
  · rw [FsoLink.snrMeasure_rrs, f.cdf_rrsSnrMeasure_of_pos dir hγ]
    exact ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

private lemma rf_cdf_pos_and_lt_one (r : RfLink) {γ : ℝ} (hγ : 0 < γ) :
    0 < cdf r.snrMeasure γ ∧ cdf r.snrMeasure γ < 1 := by
  rw [r.cdf_snrMeasure_eq_regularizedGamma]
  exact ⟨TauCeti.regularizedGamma_pos r.fadingM_pos (mul_pos r.snrRate_pos hγ),
    TauCeti.regularizedGamma_lt_one _ _⟩

namespace TripleHopLink

/-- Instantaneous end-to-end SNR measure `γ_{j,k} = min {γ_k, γ̂_{j,k}, γ̂̂_k}` across independent
UWOC, FSO, and RF hops. -/
def endToEndSnrMeasure (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection) :
    Measure ℝ :=
  (t.uwoc.snrMeasure.prod ((t.fso.snrMeasure scheme dir).prod t.rf.snrMeasure)).map
    (fun p : ℝ × ℝ × ℝ ↦ min p.1 (min p.2.1 p.2.2))

/-- Unfolding formula for `TripleHopLink.endToEndSnrMeasure`. -/
theorem endToEndSnrMeasure_def (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection) :
    t.endToEndSnrMeasure scheme dir =
      (t.uwoc.snrMeasure.prod ((t.fso.snrMeasure scheme dir).prod t.rf.snrMeasure)).map
        (fun p : ℝ × ℝ × ℝ ↦ min p.1 (min p.2.1 p.2.2)) := by rfl

instance isProbabilityMeasure_endToEndSnrMeasure (t : TripleHopLink) (scheme : FsoScheme)
    (dir : LinkDirection) : IsProbabilityMeasure (t.endToEndSnrMeasure scheme dir) := by
  rw [endToEndSnrMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
    (fun p : ℝ × ℝ × ℝ ↦ min p.1 (min p.2.1 p.2.2))).aemeasurable).mpr inferInstance

/-- `t.endToEndSnrMeasure scheme dir` is concentrated almost everywhere on `(0, ∞)`. -/
theorem ae_pos_endToEndSnrMeasure (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection) :
    ∀ᵐ γ ∂t.endToEndSnrMeasure scheme dir, 0 < γ := by
  rw [endToEndSnrMeasure_def]
  exact ae_pos_prod_min t.uwoc.ae_pos_snrMeasure (t.fso.ae_pos_snrMeasure scheme dir)
    t.rf.ae_pos_snrMeasure

/-- `t.endToEndSnrMeasure scheme dir` assigns unit (strictly positive) mass to `(0, ∞)`. -/
theorem endToEndSnrMeasure_Ioi_zero_pos (t : TripleHopLink) (scheme : FsoScheme)
    (dir : LinkDirection) : 0 < t.endToEndSnrMeasure scheme dir (Set.Ioi 0) :=
  measure_Ioi_zero_pos_of_ae (t.ae_pos_endToEndSnrMeasure scheme dir)

/-- End-to-end triple-hop outage probability `P_{out,j,k}(γ_th) = Pr { γ_{j,k} ≤ γ_th }`
(Eq. (35)). -/
def outageProbability (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection)
    (γth : ℝ) : ℝ :=
  cdf (t.endToEndSnrMeasure scheme dir) γth

/-- Unfolding formula for `TripleHopLink.outageProbability`. -/
theorem outageProbability_def (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection)
    (γth : ℝ) :
    t.outageProbability scheme dir γth = cdf (t.endToEndSnrMeasure scheme dir) γth := by rfl

/-- Closed-form product-complement formula for the end-to-end outage probability (Eq. (36)):
`1 - (1 - F_1(γ_th)) * (1 - F_2(γ_th)) * (1 - F_3(γ_th))`. -/
theorem outageProbability_eq (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection)
    (γth : ℝ) :
    t.outageProbability scheme dir γth =
      1 - (1 - cdf t.uwoc.snrMeasure γth) * (1 - cdf (t.fso.snrMeasure scheme dir) γth) *
        (1 - cdf t.rf.snrMeasure γth) := by
  rw [outageProbability_def, endToEndSnrMeasure_def]
  exact cdf_min_three_prod t.uwoc.snrMeasure (t.fso.snrMeasure scheme dir) t.rf.snrMeasure γth

/-- Seven-term inclusion–exclusion expansion of the end-to-end outage CDF (Eq. (34)). -/
theorem outageProbability_inclusion_exclusion (t : TripleHopLink) (scheme : FsoScheme)
    (dir : LinkDirection) (γth : ℝ) :
    t.outageProbability scheme dir γth =
      cdf t.uwoc.snrMeasure γth + cdf (t.fso.snrMeasure scheme dir) γth + cdf t.rf.snrMeasure γth -
        cdf t.uwoc.snrMeasure γth * cdf (t.fso.snrMeasure scheme dir) γth -
        cdf (t.fso.snrMeasure scheme dir) γth * cdf t.rf.snrMeasure γth -
        cdf t.uwoc.snrMeasure γth * cdf t.rf.snrMeasure γth +
        cdf t.uwoc.snrMeasure γth * cdf (t.fso.snrMeasure scheme dir) γth *
          cdf t.rf.snrMeasure γth := by
  rw [t.outageProbability_eq scheme dir γth]
  ring

/-- `t.outageProbability` lies in `[0, 1]` for all thresholds `γth`. -/
theorem outageProbability_mem_Icc (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection)
    (γth : ℝ) : t.outageProbability scheme dir γth ∈ Set.Icc 0 1 :=
  ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

/-- For nonpositive SNR thresholds `γth ≤ 0`, the end-to-end outage probability vanishes. -/
theorem outageProbability_of_nonpos (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection)
    {γth : ℝ} (hγ : γth ≤ 0) : t.outageProbability scheme dir γth = 0 :=
  cdf_eq_zero_of_ae_pos (t.ae_pos_endToEndSnrMeasure scheme dir) hγ

/-- For positive SNR thresholds `0 < γth`, the end-to-end outage probability lies strictly inside
`(0, 1)`. -/
theorem outageProbability_mem_Ioo_of_pos (t : TripleHopLink) (scheme : FsoScheme)
    (dir : LinkDirection) {γth : ℝ} (hγ : 0 < γth) :
    t.outageProbability scheme dir γth ∈ Set.Ioo 0 1 := by
  rw [t.outageProbability_eq scheme dir γth]
  obtain ⟨_, h1_lt⟩ := uwoc_cdf_pos_and_lt_one t.uwoc hγ
  obtain ⟨_, h2_lt⟩ := fso_cdf_pos_and_lt_one t.fso scheme dir hγ
  obtain ⟨_, h3_lt⟩ := rf_cdf_pos_and_lt_one t.rf hγ
  have hs1 : 0 < 1 - cdf t.uwoc.snrMeasure γth := sub_pos.mpr h1_lt
  have hs2 : 0 < 1 - cdf (t.fso.snrMeasure scheme dir) γth := sub_pos.mpr h2_lt
  have hs3 : 0 < 1 - cdf t.rf.snrMeasure γth := sub_pos.mpr h3_lt
  have hs1_lt : 1 - cdf t.uwoc.snrMeasure γth < 1 := by
    have := (uwoc_cdf_pos_and_lt_one t.uwoc hγ).1; linarith
  have hs2_le : 1 - cdf (t.fso.snrMeasure scheme dir) γth ≤ 1 := by
    have := cdf_nonneg (t.fso.snrMeasure scheme dir) γth; linarith
  have hs3_le : 1 - cdf t.rf.snrMeasure γth ≤ 1 := by
    have := cdf_nonneg t.rf.snrMeasure γth; linarith
  have hprod_pos : 0 < (1 - cdf t.uwoc.snrMeasure γth) *
      (1 - cdf (t.fso.snrMeasure scheme dir) γth) * (1 - cdf t.rf.snrMeasure γth) :=
    mul_pos (mul_pos hs1 hs2) hs3
  have hprod_lt : (1 - cdf t.uwoc.snrMeasure γth) *
      (1 - cdf (t.fso.snrMeasure scheme dir) γth) * (1 - cdf t.rf.snrMeasure γth) < 1 := by
    have h12 : (1 - cdf t.uwoc.snrMeasure γth) *
        (1 - cdf (t.fso.snrMeasure scheme dir) γth) < 1 :=
      (mul_le_of_le_one_right hs1.le hs2_le).trans_lt hs1_lt
    exact (mul_le_of_le_one_right (mul_pos hs1 hs2).le hs3_le).trans_lt h12
  exact ⟨sub_pos.mpr hprod_lt, sub_lt_self 1 hprod_pos⟩

end TripleHopLink

end OutageProbability

/-! ### 2. Demodulate-Buffer-Forward Average BER (Section 3-C, Eq. (37) and Exact Transforms) -/

section AverageBer

/-- OOK average BER Gamma-Laplace shape parameter `p = 0.5`. -/
def ookBerP : ℝ := 1 / 2

/-- Unfolding formula for `ookBerP`. -/
theorem ookBerP_def : ookBerP = 1 / 2 := by rfl

/-- OOK average BER Gamma-Laplace rate parameter `q = 0.25`. -/
def ookBerQ : ℝ := 1 / 4

/-- Unfolding formula for `ookBerQ`. -/
theorem ookBerQ_def : ookBerQ = 1 / 4 := by rfl

/-- Positivity of `ookBerP`. -/
theorem ookBerP_pos : 0 < ookBerP := by rw [ookBerP_def]; norm_num

/-- Positivity of `ookBerQ`. -/
theorem ookBerQ_pos : 0 < ookBerQ := by rw [ookBerQ_def]; norm_num

namespace RfLink

/-- Exact Gamma–Laplace integral representation of the RF hop average BER (Eq. (41), lines 1–2):
`P_{e_3,k} = (1 / (2 Γ(p) Γ(m))) ∫_{0}^∞ u^(m - 1) exp(-u) Γ(p, q γ̃ G_l u / m) du`. -/
theorem ber_eq_integral (r : RfLink) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (1 / 2 : ℝ) * ProbabilityTheory.gammaLaplaceCdfTransform p q (cdf r.snrMeasure) =
      (1 / (2 * Real.Gamma p * Real.Gamma r.fadingM)) *
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ (r.fadingM - 1) * Real.exp (-u) *
            Real.upperIncompleteGamma p ((q / r.snrRate) * u) := by
  rw [r.snrMeasure_eq_gammaMeasure,
    ProbabilityTheory.gammaLaplaceCdfTransform_gammaMeasure r.fadingM_pos r.snrRate_pos hp hq]
  ring

/-- Closed-form unit-shape (`p = 1`) specialization of the RF hop average BER:
`(1 / 2) * (r.snrRate / (r.snrRate + q)) ^ r.fadingM`. -/
theorem ber_one_left (r : RfLink) {q : ℝ} (hq : 0 < q) :
    (1 / 2 : ℝ) * ProbabilityTheory.gammaLaplaceCdfTransform 1 q (cdf r.snrMeasure) =
      (1 / 2 : ℝ) * (r.snrRate / (r.snrRate + q)) ^ r.fadingM := by
  rw [r.snrMeasure_eq_gammaMeasure,
    ProbabilityTheory.gammaLaplaceCdfTransform_gammaMeasure_one_left r.fadingM_pos r.snrRate_pos hq]

end RfLink

namespace TripleHopLink

/-- Single-hop average BER `P_{e_1,k}` of the SN–AUV UWOC link at modulation parameters `(p, q)`. -/
def hop1Ber (t : TripleHopLink) (p q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ProbabilityTheory.gammaLaplaceCdfTransform p q (cdf t.uwoc.snrMeasure)

/-- Unfolding formula for `TripleHopLink.hop1Ber`. -/
theorem hop1Ber_def (t : TripleHopLink) (p q : ℝ) :
    t.hop1Ber p q =
      (1 / 2 : ℝ) * ProbabilityTheory.gammaLaplaceCdfTransform p q (cdf t.uwoc.snrMeasure) := by rfl

/-- Single-hop average BER `P_{e_2,j,k}` of the AUV–UAV FSO link at scheme, direction, and
modulation parameters `(p, q)`. -/
def hop2Ber (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection) (p q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ProbabilityTheory.gammaLaplaceCdfTransform p q (cdf (t.fso.snrMeasure scheme dir))

/-- Unfolding formula for `TripleHopLink.hop2Ber`. -/
theorem hop2Ber_def (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection) (p q : ℝ) :
    t.hop2Ber scheme dir p q =
      (1 / 2 : ℝ) *
        ProbabilityTheory.gammaLaplaceCdfTransform p q (cdf (t.fso.snrMeasure scheme dir)) := by rfl

/-- Single-hop average BER `P_{e_3,k}` of the UAV–AP RF link at modulation parameters `(p, q)`. -/
def hop3Ber (t : TripleHopLink) (p q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ProbabilityTheory.gammaLaplaceCdfTransform p q (cdf t.rf.snrMeasure)

/-- Unfolding formula for `TripleHopLink.hop3Ber`. -/
theorem hop3Ber_def (t : TripleHopLink) (p q : ℝ) :
    t.hop3Ber p q =
      (1 / 2 : ℝ) * ProbabilityTheory.gammaLaplaceCdfTransform p q (cdf t.rf.snrMeasure) := by rfl

/-- End-to-end demodulate-buffer-forward (DBF) triple-hop average BER (Eq. (37)):
`P_{e,j,k} = 1 - (1 - P_{e_1,k}) * (1 - P_{e_2,j,k}) * (1 - P_{e_3,k})`. -/
def dbfEndToEndBer (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection)
    (p q : ℝ) : ℝ :=
  1 - (1 - t.hop1Ber p q) * (1 - t.hop2Ber scheme dir p q) * (1 - t.hop3Ber p q)

/-- Unfolding formula for `TripleHopLink.dbfEndToEndBer`. -/
theorem dbfEndToEndBer_def (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection)
    (p q : ℝ) :
    t.dbfEndToEndBer scheme dir p q =
      1 - (1 - t.hop1Ber p q) * (1 - t.hop2Ber scheme dir p q) * (1 - t.hop3Ber p q) := by rfl

private lemma singleHopBer_mem_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Ioi 0) ≠ 0) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (1 / 2 : ℝ) * ProbabilityTheory.gammaLaplaceCdfTransform p q (cdf μ) ∈ Set.Ioo 0 (1 / 2) := by
  rw [ProbabilityTheory.gammaLaplaceCdfTransform_cdf_eq hp hq]
  have hint1 : Integrable (fun y : ℝ ↦ Real.regularizedUpperGamma p (q * max y 0)) μ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y ↦ ?_)
    · exact ((Real.continuous_regularizedUpperGamma p).comp
        (continuous_const.mul (continuous_id.max continuous_const))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.regularizedUpperGamma_nonneg p _)]
      exact Real.regularizedUpperGamma_le_one p _
  have hlt1 : ∫ y, Real.regularizedUpperGamma p (q * max y 0) ∂μ < 1 := by
    have hlt_sub : 0 < ∫ y, (1 - Real.regularizedUpperGamma p (q * max y 0)) ∂μ := by
      refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦
        sub_nonneg.mpr (Real.regularizedUpperGamma_le_one p _))
        ((integrable_const 1).sub hint1)).mpr ?_
      have hsub : Set.Ioi (0 : ℝ) ⊆
          Function.support (fun y ↦ 1 - Real.regularizedUpperGamma p (q * max y 0)) := by
        intro y (hy : 0 < y)
        rw [Function.mem_support, sub_ne_zero]
        have hqpos : 0 < q * max y 0 := mul_pos hq (lt_max_of_lt_left hy)
        exact ((Real.strictAntiOn_regularizedUpperGamma hp le_rfl hqpos.le hqpos).ne.trans_eq
          (Real.regularizedUpperGamma_zero_right hp)).symm
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono hsub)
    rw [integral_sub (integrable_const 1) hint1, integral_const, probReal_univ, smul_eq_mul,
      mul_one] at hlt_sub
    linarith
  have hpos_int : 0 < ∫ y, Real.regularizedUpperGamma p (q * max y 0) ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦
      Real.regularizedUpperGamma_nonneg p _) hint1).mpr ?_
    have hsupp : Function.support (fun y ↦ Real.regularizedUpperGamma p (q * max y 0)) =
        Set.univ := by
      ext y
      simp [(Real.regularizedUpperGamma_pos hp (q * max y 0)).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  exact ⟨by linarith, by linarith⟩

/-- For `0 < p` and `0 < q`, `t.hop1Ber p q` lies strictly in `(0, 1 / 2)`. -/
theorem hop1Ber_mem_Ioo (t : TripleHopLink) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    t.hop1Ber p q ∈ Set.Ioo 0 (1 / 2) :=
  singleHopBer_mem_Ioo t.uwoc.snrMeasure_Ioi_zero_pos.ne' hp hq

/-- For `0 < p` and `0 < q`, `t.hop2Ber scheme dir p q` lies strictly in `(0, 1 / 2)`. -/
theorem hop2Ber_mem_Ioo (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : t.hop2Ber scheme dir p q ∈ Set.Ioo 0 (1 / 2) :=
  singleHopBer_mem_Ioo (t.fso.snrMeasure_Ioi_zero_pos scheme dir).ne' hp hq

/-- For `0 < p` and `0 < q`, `t.hop3Ber p q` lies strictly in `(0, 1 / 2)`. -/
theorem hop3Ber_mem_Ioo (t : TripleHopLink) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    t.hop3Ber p q ∈ Set.Ioo 0 (1 / 2) :=
  singleHopBer_mem_Ioo t.rf.snrMeasure_Ioi_zero_pos.ne' hp hq

/-- For `0 < p` and `0 < q`, `t.dbfEndToEndBer scheme dir p q` lies strictly inside `(0, 1)`. -/
theorem dbfEndToEndBer_mem_Ioo (t : TripleHopLink) (scheme : FsoScheme) (dir : LinkDirection)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    t.dbfEndToEndBer scheme dir p q ∈ Set.Ioo 0 1 := by
  rw [dbfEndToEndBer_def]
  obtain ⟨h1_pos, h1_lt⟩ := t.hop1Ber_mem_Ioo hp hq
  obtain ⟨h2_pos, h2_lt⟩ := t.hop2Ber_mem_Ioo scheme dir hp hq
  obtain ⟨h3_pos, h3_lt⟩ := t.hop3Ber_mem_Ioo hp hq
  have hs1 : 0 < 1 - t.hop1Ber p q := by linarith
  have hs2 : 0 < 1 - t.hop2Ber scheme dir p q := by linarith
  have hs3 : 0 < 1 - t.hop3Ber p q := by linarith
  have hprod_pos : 0 < (1 - t.hop1Ber p q) * (1 - t.hop2Ber scheme dir p q) *
      (1 - t.hop3Ber p q) := mul_pos (mul_pos hs1 hs2) hs3
  have hprod_lt : (1 - t.hop1Ber p q) * (1 - t.hop2Ber scheme dir p q) *
      (1 - t.hop3Ber p q) < 1 := by
    have h12 : (1 - t.hop1Ber p q) * (1 - t.hop2Ber scheme dir p q) < 1 :=
      (mul_le_of_le_one_right hs1.le (by linarith)).trans_lt (by linarith)
    exact (mul_le_of_le_one_right (mul_pos hs1 hs2).le (by linarith)).trans_lt h12
  exact ⟨sub_pos.mpr hprod_lt, sub_lt_self 1 hprod_pos⟩

/-- Strict rate antitonicity of the end-to-end DBF BER: increasing modulation rate `q` strictly
decreases `t.dbfEndToEndBer scheme dir p q`. -/
theorem dbfEndToEndBer_strictAnti_rate (t : TripleHopLink) (scheme : FsoScheme)
    (dir : LinkDirection) {p q₁ q₂ : ℝ} (hp : 0 < p) (hq₁ : 0 < q₁) (hq : q₁ < q₂) :
    t.dbfEndToEndBer scheme dir p q₂ < t.dbfEndToEndBer scheme dir p q₁ := by
  have hq₂ : 0 < q₂ := hq₁.trans hq
  have hb1 : t.hop1Ber p q₂ < t.hop1Ber p q₁ := by
    rw [hop1Ber_def, hop1Ber_def]
    exact mul_lt_mul_of_pos_left (ProbabilityTheory.gammaLaplaceCdfTransform_cdf_strictAnti_rate
      t.uwoc.snrMeasure_Ioi_zero_pos hp hq₁ hq) (by norm_num)
  have hb2 : t.hop2Ber scheme dir p q₂ < t.hop2Ber scheme dir p q₁ := by
    rw [hop2Ber_def, hop2Ber_def]
    exact mul_lt_mul_of_pos_left (ProbabilityTheory.gammaLaplaceCdfTransform_cdf_strictAnti_rate
      (t.fso.snrMeasure_Ioi_zero_pos scheme dir) hp hq₁ hq) (by norm_num)
  have hb3 : t.hop3Ber p q₂ < t.hop3Ber p q₁ := by
    rw [hop3Ber_def, hop3Ber_def]
    exact mul_lt_mul_of_pos_left (ProbabilityTheory.gammaLaplaceCdfTransform_cdf_strictAnti_rate
      t.rf.snrMeasure_Ioi_zero_pos hp hq₁ hq) (by norm_num)
  obtain ⟨_, h1_lt⟩ := t.hop1Ber_mem_Ioo hp hq₁
  obtain ⟨_, h2_lt⟩ := t.hop2Ber_mem_Ioo scheme dir hp hq₁
  obtain ⟨_, h3_lt⟩ := t.hop3Ber_mem_Ioo hp hq₁
  obtain ⟨_, h1_lt2⟩ := t.hop1Ber_mem_Ioo hp hq₂
  obtain ⟨_, h2_lt2⟩ := t.hop2Ber_mem_Ioo scheme dir hp hq₂
  obtain ⟨_, h3_lt2⟩ := t.hop3Ber_mem_Ioo hp hq₂
  rw [dbfEndToEndBer_def, dbfEndToEndBer_def]
  have ha : 1 - t.hop1Ber p q₁ < 1 - t.hop1Ber p q₂ := by linarith
  have hb : 1 - t.hop2Ber scheme dir p q₁ < 1 - t.hop2Ber scheme dir p q₂ := by linarith
  have hc : 1 - t.hop3Ber p q₁ < 1 - t.hop3Ber p q₂ := by linarith
  have h12 : (1 - t.hop1Ber p q₁) * (1 - t.hop2Ber scheme dir p q₁) <
      (1 - t.hop1Ber p q₂) * (1 - t.hop2Ber scheme dir p q₂) :=
    mul_lt_mul'' ha hb (by linarith) (by linarith)
  have h123 : (1 - t.hop1Ber p q₁) * (1 - t.hop2Ber scheme dir p q₁) * (1 - t.hop3Ber p q₁) <
      (1 - t.hop1Ber p q₂) * (1 - t.hop2Ber scheme dir p q₂) * (1 - t.hop3Ber p q₂) :=
    mul_lt_mul'' h12 hc (mul_pos (by linarith) (by linarith)).le (by linarith)
  linarith

end TripleHopLink

end AverageBer

/-! ### 3. Qualitative Comparisons: Weather, Distance, Power, Jitter, and RRS vs DTS -/

section QualitativeComparisons

private lemma gammaLaplaceCdfTransform_lt_of_cdf_lt {μ₁ μ₂ : Measure ℝ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hlt : ∀ γ > 0, cdf μ₁ γ < cdf μ₂ γ) :
    ProbabilityTheory.gammaLaplaceCdfTransform p q (cdf μ₁) <
      ProbabilityTheory.gammaLaplaceCdfTransform p q (cdf μ₂) := by
  rw [ProbabilityTheory.gammaLaplaceCdfTransform_def,
    ProbabilityTheory.gammaLaplaceCdfTransform_def, ← sub_pos, ← mul_sub]
  have hc : 0 < q ^ p / Real.Gamma p :=
    div_pos (Real.rpow_pos_of_pos hq _) (Real.Gamma_pos_of_pos hp)
  refine mul_pos hc ?_
  have hint1 : IntegrableOn (fun γ ↦ Real.exp (-q * γ) * γ ^ (p - 1) * cdf μ₁ γ) (Set.Ioi 0) :=
    ProbabilityTheory.integrableOn_exp_neg_mul_rpow_mul_cdf μ₁ hp hq
  have hint2 : IntegrableOn (fun γ ↦ Real.exp (-q * γ) * γ ^ (p - 1) * cdf μ₂ γ) (Set.Ioi 0) :=
    ProbabilityTheory.integrableOn_exp_neg_mul_rpow_mul_cdf μ₂ hp hq
  rw [← integral_sub hint2 hint1]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint2.sub hint1)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hlt γ hγ).le
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hγ.le _)))
  · have hsub : Set.Ioi (0 : ℝ) ⊆
        Function.support (fun γ ↦ Real.exp (-q * γ) * γ ^ (p - 1) * cdf μ₂ γ -
          Real.exp (-q * γ) * γ ^ (p - 1) * cdf μ₁ γ) ∩ Set.Ioi 0 := by
      intro γ (hγ : 0 < γ)
      refine ⟨Function.mem_support.mpr ?_, hγ⟩
      have hker : 0 < Real.exp (-q * γ) * γ ^ (p - 1) :=
        mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hγ _)
      exact (sub_pos.mpr (mul_lt_mul_of_pos_left (hlt γ hγ) hker)).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma cdf_prod_mul_sq_eq_integral_snd {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_pos : ∀ᵐ x ∂μ, 0 < x) (hν_pos : ∀ᵐ y ∂ν, 0 < y) {s : ℝ} (hs : 0 < s) {γ : ℝ}
    (hγ : 0 < γ) :
    cdf ((μ.prod ν).map (fun p : ℝ × ℝ ↦ s * (p.1 * p.2) ^ 2)) γ =
      ∫ y, cdf μ (√(γ / s) / y) ∂ν := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ s * (p.1 * p.2) ^ 2) := by fun_prop
  rw [Measure.cdf_map (μ.prod ν) _ hmeas.aemeasurable γ]
  let S := (fun p : ℝ × ℝ ↦ s * (p.1 * p.2) ^ 2) ⁻¹' Set.Iic γ
  have hS : MeasurableSet S := hmeas measurableSet_Iic
  have hprod_apply : (μ.prod ν).real S =
      ∫ y, μ.real ((fun x : ℝ ↦ (x, y)) ⁻¹' S) ∂ν := by
    rw [measureReal_def, Measure.prod_apply_symm hS]
    have hm : Measurable fun y ↦ μ.real ((fun x : ℝ ↦ (x, y)) ⁻¹' S) :=
      (measurable_measure_prodMk_right hS).ennreal_toReal
    have hint : Integrable (fun y ↦ μ.real ((fun x : ℝ ↦ (x, y)) ⁻¹' S)) ν :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hof : (∫⁻ y, μ ((fun x : ℝ ↦ (x, y)) ⁻¹' S) ∂ν) =
        ∫⁻ y, ENNReal.ofReal (μ.real ((fun x : ℝ ↦ (x, y)) ⁻¹' S)) ∂ν :=
      lintegral_congr fun y ↦ (ofReal_measureReal (measure_ne_top μ _)).symm
    rw [hof, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  rw [hprod_apply]
  refine integral_congr_ae ?_
  filter_upwards [hν_pos] with y hy
  have hae_set : ((fun x : ℝ ↦ (x, y)) ⁻¹' S) =ᵐ[μ] Set.Iic (√(γ / s) / y) := by
    have h0 : ∀ᵐ x ∂μ, (x ∈ ((fun x : ℝ ↦ (x, y)) ⁻¹' S)) ↔ x ∈ Set.Iic (√(γ / s) / y) := by
      filter_upwards [hμ_pos] with x hx
      simp only [S, Set.mem_preimage, Set.mem_Iic]
      constructor
      · intro h
        have hsq : (x * y) ^ 2 ≤ γ / s := (le_div_iff₀' hs).mpr h
        have hle : x * y ≤ √(γ / s) := by
          rw [← Real.sqrt_sq (mul_pos hx hy).le]; exact Real.sqrt_le_sqrt hsq
        exact (le_div_iff₀ hy).mpr hle
      · intro h
        have hle : x * y ≤ √(γ / s) := (le_div_iff₀ hy).mp h
        have hsq : (x * y) ^ 2 ≤ (√(γ / s)) ^ 2 := pow_le_pow_left₀ (mul_pos hx hy).le hle 2
        rw [Real.sq_sqrt (div_nonneg hγ.le hs.le), le_div_iff₀' hs] at hsq
        exact hsq
    exact h0
  rw [measureReal_congr hae_set, ← cdf_eq_real]

private lemma cdf_prod_mul_sq_eq_integral_fst {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_pos : ∀ᵐ x ∂μ, 0 < x) (hν_pos : ∀ᵐ y ∂ν, 0 < y) {s : ℝ} (hs : 0 < s) {γ : ℝ}
    (hγ : 0 < γ) :
    cdf ((μ.prod ν).map (fun p : ℝ × ℝ ↦ s * (p.1 * p.2) ^ 2)) γ =
      ∫ x, cdf ν (√(γ / s) / x) ∂μ := by
  have hswap : ((μ.prod ν).map (fun p : ℝ × ℝ ↦ s * (p.1 * p.2) ^ 2)) =
      (ν.prod μ).map (fun p : ℝ × ℝ ↦ s * (p.1 * p.2) ^ 2) := by
    rw [← Measure.prod_swap, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext ⟨y, x⟩; simp [mul_comm x y]
  rw [hswap]
  exact cdf_prod_mul_sq_eq_integral_snd hν_pos hμ_pos hs hγ

private lemma dtsSnrMeasure_eq_prod_map (f : FsoLink) (dir : LinkDirection) :
    f.dtsSnrMeasure dir = (f.turbulenceMeasure.prod f.pointingMeasure).map
      (fun p : ℝ × ℝ ↦ (f.dtsAvgSnr dir * f.pathLoss dir ^ 2) * (p.1 * p.2) ^ 2) := by
  rw [FsoLink.dtsSnrMeasure_def, FsoLink.dtsChannelMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext p; simp only [Function.comp_apply]; ring

private lemma integrable_cdf_div_fst {μ ν : Measure ℝ}
    [IsProbabilityMeasure ν] (c : ℝ) : Integrable (fun y : ℝ ↦ cdf μ (c / y)) ν := by
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y ↦ ?_)
  · exact ((monotone_cdf μ).measurable.comp
      (measurable_const.div measurable_id)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _

namespace FsoLink

/-- Strict RRS dominance over DTS on the downlink: for **every** `FsoLink` and positive threshold
`γ > 0`, `cdf (f.rrsSnrMeasure .downlink) γ < cdf (f.dtsSnrMeasure .downlink) γ`. -/
theorem cdf_rrsSnrMeasure_lt_dtsSnrMeasure_downlink (f : FsoLink) {γ : ℝ} (hγ : 0 < γ) :
    cdf (f.rrsSnrMeasure .downlink) γ < cdf (f.dtsSnrMeasure .downlink) γ := by
  have havg : f.rrsAvgSnr .downlink = f.dtsAvgSnr .downlink := by simp
  have hdts_eq : cdf (f.dtsSnrMeasure .downlink) γ =
      ∫ y, cdf f.turbulenceMeasure
        (√(γ / (f.dtsAvgSnr .downlink * f.pathLoss .downlink ^ 2)) / y) ∂f.pointingMeasure := by
    rw [dtsSnrMeasure_eq_prod_map]
    exact cdf_prod_mul_sq_eq_integral_snd
      (by rw [turbulenceMeasure_def]; exact ProbabilityTheory.ae_pos_birnbaumSaundersMeasure _ _)
      (by rw [pointingMeasure_def]; exact ProbabilityTheory.ae_pos_boundedPowerMeasure _ _)
      (mul_pos (f.dtsAvgSnr_pos .downlink) (sq_pos_of_pos (f.pathLoss_pos .downlink))) hγ
  have hrrs_eq : cdf (f.rrsSnrMeasure .downlink) γ =
      ∫ _y, cdf f.turbulenceMeasure
        (√(γ / (f.dtsAvgSnr .downlink * f.pathLoss .downlink ^ 2))) ∂f.pointingMeasure := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, rrsSnrMeasure_def,
      rrsSinglePathMeasure_def, LinkDirection.rrsSnrPower_downlink, havg,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp_eq : ((fun x : ℝ ↦ f.dtsAvgSnr .downlink * x ^ 2) ∘
        fun t : ℝ ↦ f.pathLoss .downlink * t) =
        (fun x : ℝ ↦ (f.dtsAvgSnr .downlink * f.pathLoss .downlink ^ 2) * x ^ 2) := by
      ext x; simp only [Function.comp_apply]; ring
    rw [hcomp_eq]
    have hs : 0 < f.dtsAvgSnr .downlink * f.pathLoss .downlink ^ 2 :=
      mul_pos (f.dtsAvgSnr_pos .downlink) (sq_pos_of_pos (f.pathLoss_pos .downlink))
    have hae : ∀ᵐ x ∂f.turbulenceMeasure, 0 < x := by
      rw [turbulenceMeasure_def]; exact ProbabilityTheory.ae_pos_birnbaumSaundersMeasure _ _
    rw [Measure.cdf_map f.turbulenceMeasure
      (fun x : ℝ ↦ (f.dtsAvgSnr .downlink * f.pathLoss .downlink ^ 2) * x ^ 2)
      (by fun_prop) γ]
    have hae_set : ((fun x : ℝ ↦ (f.dtsAvgSnr .downlink * f.pathLoss .downlink ^ 2) * x ^ 2) ⁻¹'
        Set.Iic γ) =ᵐ[f.turbulenceMeasure]
        Set.Iic (√(γ / (f.dtsAvgSnr .downlink * f.pathLoss .downlink ^ 2))) := by
      filter_upwards [hae] with x hx
      simp only [Set.mem_preimage, Set.mem_Iic]
      constructor
      · intro h
        have hsq : x ^ 2 ≤ γ / (f.dtsAvgSnr .downlink * f.pathLoss .downlink ^ 2) :=
          (le_div_iff₀' hs).mpr h
        rw [← Real.sqrt_sq hx.le]
        exact Real.sqrt_le_sqrt hsq
      · intro h
        have hsq : x ^ 2 ≤ (√(γ / (f.dtsAvgSnr .downlink * f.pathLoss .downlink ^ 2))) ^ 2 :=
          pow_le_pow_left₀ hx.le h 2
        rw [Real.sq_sqrt (div_nonneg hγ.le hs.le), le_div_iff₀' hs] at hsq
        exact hsq
    rw [measureReal_congr hae_set, ← cdf_eq_real]
  rw [hdts_eq, hrrs_eq, ← sub_pos]
  set r := √(γ / (f.dtsAvgSnr .downlink * f.pathLoss .downlink ^ 2))
  have hr : 0 < r := Real.sqrt_pos.mpr
    (div_pos hγ (mul_pos (f.dtsAvgSnr_pos .downlink) (sq_pos_of_pos (f.pathLoss_pos .downlink))))
  have hint1 : Integrable (fun _ : ℝ ↦ cdf f.turbulenceMeasure r) f.pointingMeasure :=
    integrable_const _
  have hint2 : Integrable (fun y : ℝ ↦ cdf f.turbulenceMeasure (r / y)) f.pointingMeasure :=
    integrable_cdf_div_fst r
  rw [← integral_sub hint2 hint1]
  have hp_ioo : ∀ᵐ y ∂f.pointingMeasure, y ∈ Set.Ioo 0 f.pointingFraction := by
    rw [pointingMeasure_def]
    exact ProbabilityTheory.ae_mem_Ioo_boundedPowerMeasure _ _
  have hstrict := ProbabilityTheory.strictMonoOn_cdf_birnbaumSaundersMeasure f.alpha_pos f.beta_pos
  have hp_lt1 : f.pointingFraction < 1 := f.pointingFraction_lt_one
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (hint2.sub hint1)).mpr ?_
  · filter_upwards [hp_ioo] with y hy
    have hlt_arg : r < r / y :=
      (lt_div_iff₀ hy.1).mpr (mul_lt_of_lt_one_right hr (hy.2.trans hp_lt1))
    exact sub_nonneg.mpr (monotone_cdf _ hlt_arg.le)
  · have hsub : Set.Ioo 0 f.pointingFraction ⊆
        Function.support
          (fun y ↦ cdf f.turbulenceMeasure (r / y) - cdf f.turbulenceMeasure r) := by
      intro y hy
      rw [Function.mem_support, sub_ne_zero]
      have hlt_arg : r < r / y :=
        (lt_div_iff₀ hy.1).mpr (mul_lt_of_lt_one_right hr (hy.2.trans hp_lt1))
      rw [turbulenceMeasure_def]
      exact (hstrict hr.le (div_pos hr hy.1).le hlt_arg).ne'
    have hmeas_ioo : 0 < f.pointingMeasure (Set.Ioo 0 f.pointingFraction) := by
      have hcompl : f.pointingMeasure (Set.Ioo 0 f.pointingFraction)ᶜ = 0 := by
        rw [ae_iff] at hp_ioo; exact hp_ioo
      have huniv : f.pointingMeasure Set.univ = 1 := measure_univ
      rw [← Set.union_compl_self (Set.Ioo 0 f.pointingFraction),
        measure_union disjoint_compl_right measurableSet_Ioo.compl, hcompl, add_zero] at huniv
      rw [huniv]; exact zero_lt_one
    exact lt_of_lt_of_le hmeas_ioo (measure_mono hsub)

/-- Strict atmospheric path-loss antitonicity of the DTS SNR CDF: smaller `pathLoss dir`
(harsher weather or longer link) strictly increases outage probability `cdf (dtsSnrMeasure dir)`
at every positive SNR threshold `γ > 0`. -/
theorem cdf_dtsSnrMeasure_lt_of_pathLoss_lt (f₁ f₂ : FsoLink) (dir : LinkDirection)
    (hα : f₁.alpha = f₂.alpha) (hβ : f₁.beta = f₂.beta)
    (hζ : f₁.pointingRatio = f₂.pointingRatio) (hI0 : f₁.pointingFraction = f₂.pointingFraction)
    (hsnr : f₁.dtsAvgSnr dir = f₂.dtsAvgSnr dir)
    (hpl : f₂.pathLoss dir < f₁.pathLoss dir) {γ : ℝ} (hγ : 0 < γ) :
    cdf (f₁.dtsSnrMeasure dir) γ < cdf (f₂.dtsSnrMeasure dir) γ := by
  have hturb : f₁.turbulenceMeasure = f₂.turbulenceMeasure := by
    simp [turbulenceMeasure_def, hα, hβ]
  have hpoint : f₁.pointingMeasure = f₂.pointingMeasure := by
    simp [pointingMeasure_def, hζ, hI0]
  rw [dtsSnrMeasure_eq_prod_map, dtsSnrMeasure_eq_prod_map, ← hturb, ← hpoint]
  have hs₁ : 0 < f₁.dtsAvgSnr dir * f₁.pathLoss dir ^ 2 :=
    mul_pos (f₁.dtsAvgSnr_pos dir) (sq_pos_of_pos (f₁.pathLoss_pos dir))
  have hs₂ : 0 < f₂.dtsAvgSnr dir * f₂.pathLoss dir ^ 2 :=
    mul_pos (f₂.dtsAvgSnr_pos dir) (sq_pos_of_pos (f₂.pathLoss_pos dir))
  have hpos_t : ∀ᵐ x ∂f₁.turbulenceMeasure, 0 < x := by
    rw [turbulenceMeasure_def]; exact ProbabilityTheory.ae_pos_birnbaumSaundersMeasure _ _
  have hpos_p : ∀ᵐ y ∂f₁.pointingMeasure, 0 < y := by
    rw [pointingMeasure_def]; exact ProbabilityTheory.ae_pos_boundedPowerMeasure _ _
  rw [cdf_prod_mul_sq_eq_integral_snd hpos_t hpos_p hs₁ hγ,
    cdf_prod_mul_sq_eq_integral_snd hpos_t hpos_p hs₂ hγ, ← sub_pos]
  set r₁ := √(γ / (f₁.dtsAvgSnr dir * f₁.pathLoss dir ^ 2))
  set r₂ := √(γ / (f₂.dtsAvgSnr dir * f₂.pathLoss dir ^ 2))
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (div_pos hγ hs₁)
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr (div_pos hγ hs₂)
  have hr₁₂ : r₁ < r₂ := by
    refine Real.sqrt_lt_sqrt (div_nonneg hγ.le hs₁.le) (div_lt_div_of_pos_left hγ hs₂ ?_)
    rw [← hsnr]
    exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith [f₂.pathLoss_pos dir]) hpl)
      (f₁.dtsAvgSnr_pos dir)
  have hint1 : Integrable (fun y : ℝ ↦ cdf f₁.turbulenceMeasure (r₁ / y)) f₁.pointingMeasure :=
    integrable_cdf_div_fst r₁
  have hint2 : Integrable (fun y : ℝ ↦ cdf f₁.turbulenceMeasure (r₂ / y)) f₁.pointingMeasure :=
    integrable_cdf_div_fst r₂
  rw [← integral_sub hint2 hint1]
  have hstrict :=
    ProbabilityTheory.strictMonoOn_cdf_birnbaumSaundersMeasure f₁.alpha_pos f₁.beta_pos
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (hint2.sub hint1)).mpr ?_
  · filter_upwards [hpos_p] with y hy
    exact sub_nonneg.mpr (monotone_cdf _ (div_lt_div_of_pos_right hr₁₂ hy).le)
  · have hsub : Set.Ioi (0 : ℝ) ⊆
        Function.support (fun y ↦ cdf f₁.turbulenceMeasure (r₂ / y) -
          cdf f₁.turbulenceMeasure (r₁ / y)) := by
      intro y (hy : 0 < y)
      rw [Function.mem_support, sub_ne_zero, turbulenceMeasure_def]
      exact (hstrict (div_pos hr₁ hy).le (div_pos hr₂ hy).le
        (div_lt_div_of_pos_right hr₁₂ hy)).ne'
    have hmeas_pos : 0 < f₁.pointingMeasure (Set.Ioi 0) := measure_Ioi_zero_pos_of_ae hpos_p
    exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)

/-- Strict distance monotonicity for DTS at fixed atmospheric attenuation, turbulence, pointing,
and link-budget parameters: longer FSO link distance strictly increases outage CDF for all
`γ > 0`. -/
theorem cdf_dtsSnrMeasure_lt_of_distance_lt (f₁ f₂ : FsoLink) (dir : LinkDirection)
    (hatt : f₁.attenuation dir = f₂.attenuation dir)
    (hα : f₁.alpha = f₂.alpha) (hβ : f₁.beta = f₂.beta)
    (hζ : f₁.pointingRatio = f₂.pointingRatio) (hI0 : f₁.pointingFraction = f₂.pointingFraction)
    (hsnr : f₁.dtsAvgSnr dir = f₂.dtsAvgSnr dir)
    (hdist : f₁.distance < f₂.distance) {γ : ℝ} (hγ : 0 < γ) :
    cdf (f₁.dtsSnrMeasure dir) γ < cdf (f₂.dtsSnrMeasure dir) γ := by
  refine f₁.cdf_dtsSnrMeasure_lt_of_pathLoss_lt f₂ dir hα hβ hζ hI0 hsnr ?_ hγ
  rw [pathLoss_def, pathLoss_def, ← hatt]
  exact Real.exp_lt_exp.mpr (by nlinarith [f₁.attenuation_pos dir])

/-- Strict distance monotonicity for RRS at fixed atmospheric attenuation, turbulence, and
link-budget parameters: longer FSO link distance strictly increases outage CDF for all `γ > 0`. -/
theorem cdf_rrsSnrMeasure_lt_of_distance_lt (f₁ f₂ : FsoLink) (dir : LinkDirection)
    (hatt : f₁.attenuation dir = f₂.attenuation dir)
    (hα : f₁.alpha = f₂.alpha) (hβ : f₁.beta = f₂.beta)
    (hsnr : f₁.rrsAvgSnr dir = f₂.rrsAvgSnr dir)
    (hdist : f₁.distance < f₂.distance) {γ : ℝ} (hγ : 0 < γ) :
    cdf (f₁.rrsSnrMeasure dir) γ < cdf (f₂.rrsSnrMeasure dir) γ := by
  refine f₁.cdf_rrsSnrMeasure_lt_of_pathLoss_lt f₂ dir hα hβ hsnr ?_ hγ
  rw [pathLoss_def, pathLoss_def, ← hatt]
  exact Real.exp_lt_exp.mpr (by nlinarith [f₁.attenuation_pos dir])

/-- Strict pointing-jitter degradation for DTS: larger jitter standard deviation `σ_s` lowers
`pointingRatio^2`, strictly increasing `cdf (dtsSnrMeasure dir) γ` for every `γ > 0`. -/
theorem cdf_dtsSnrMeasure_lt_of_pointingJitterStd_lt (f₁ f₂ : FsoLink) (dir : LinkDirection)
    (hα : f₁.alpha = f₂.alpha) (hβ : f₁.beta = f₂.beta) (hbw : f₁.beamWaist = f₂.beamWaist)
    (hrd : f₁.radialDistance = f₂.radialDistance) (hpl : f₁.pathLoss dir = f₂.pathLoss dir)
    (hsnr : f₁.dtsAvgSnr dir = f₂.dtsAvgSnr dir)
    (hj : f₁.pointingJitterStd < f₂.pointingJitterStd) {γ : ℝ} (hγ : 0 < γ) :
    cdf (f₁.dtsSnrMeasure dir) γ < cdf (f₂.dtsSnrMeasure dir) γ := by
  have hturb : f₁.turbulenceMeasure = f₂.turbulenceMeasure := by
    simp [turbulenceMeasure_def, hα, hβ]
  have hν : f₁.detectorParam = f₂.detectorParam := by simp [detectorParam_def, hbw, hrd]
  have hI0 : f₁.pointingFraction = f₂.pointingFraction := by simp [pointingFraction_def, hν]
  have heq_bw : f₁.eqBeamWaistSq = f₂.eqBeamWaistSq := by simp [eqBeamWaistSq_def, hbw, hν]
  have hζ_lt : f₂.pointingRatio ^ 2 < f₁.pointingRatio ^ 2 := by
    rw [pointingRatio_sq, pointingRatio_sq, heq_bw]
    refine div_lt_div_of_pos_left f₂.eqBeamWaistSq_pos
      (mul_pos (by norm_num) (sq_pos_of_pos f₁.pointingJitterStd_pos)) ?_
    exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith [f₁.pointingJitterStd_pos]) hj)
      (by norm_num)
  have hs_eq : f₁.dtsAvgSnr dir * f₁.pathLoss dir ^ 2 = f₂.dtsAvgSnr dir * f₂.pathLoss dir ^ 2 := by
    rw [hsnr, hpl]
  have hs : 0 < f₁.dtsAvgSnr dir * f₁.pathLoss dir ^ 2 :=
    mul_pos (f₁.dtsAvgSnr_pos dir) (sq_pos_of_pos (f₁.pathLoss_pos dir))
  have hpos_t : ∀ᵐ x ∂f₁.turbulenceMeasure, 0 < x := by
    rw [turbulenceMeasure_def]; exact ProbabilityTheory.ae_pos_birnbaumSaundersMeasure _ _
  have hpos_p1 : ∀ᵐ y ∂f₁.pointingMeasure, 0 < y := by
    rw [pointingMeasure_def]; exact ProbabilityTheory.ae_pos_boundedPowerMeasure _ _
  have hpos_p2 : ∀ᵐ y ∂f₂.pointingMeasure, 0 < y := by
    rw [pointingMeasure_def]; exact ProbabilityTheory.ae_pos_boundedPowerMeasure _ _
  rw [dtsSnrMeasure_eq_prod_map, dtsSnrMeasure_eq_prod_map, ← hturb, ← hs_eq,
    cdf_prod_mul_sq_eq_integral_fst hpos_t hpos_p1 hs hγ,
    cdf_prod_mul_sq_eq_integral_fst hpos_t hpos_p2 hs hγ, ← sub_pos]
  set r := √(γ / (f₁.dtsAvgSnr dir * f₁.pathLoss dir ^ 2))
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hγ hs)
  have hint1 : Integrable (fun x : ℝ ↦ cdf f₁.pointingMeasure (r / x)) f₁.turbulenceMeasure :=
    integrable_cdf_div_fst r
  have hint2 : Integrable (fun x : ℝ ↦ cdf f₂.pointingMeasure (r / x)) f₁.turbulenceMeasure :=
    integrable_cdf_div_fst r
  rw [← integral_sub hint2 hint1]
  have ha1 : 0 < f₁.pointingRatio ^ 2 := sq_pos_of_pos f₁.pointingRatio_pos
  have ha2 : 0 < f₂.pointingRatio ^ 2 := sq_pos_of_pos f₂.pointingRatio_pos
  have hcdf_le : ∀ x > 0, cdf f₁.pointingMeasure (r / x) ≤ cdf f₂.pointingMeasure (r / x) := by
    intro x hx
    rw [pointingMeasure_def, pointingMeasure_def, ← hI0,
      ProbabilityTheory.cdf_boundedPowerMeasure_eq ha1 f₁.pointingFraction_pos,
      ProbabilityTheory.cdf_boundedPowerMeasure_eq ha2 f₁.pointingFraction_pos]
    have hrx : 0 < r / x := div_pos hr hx
    rw [ite_eq_right hrx.not_ge, ite_eq_right hrx.not_ge]
    split_ifs with hlt
    · exact le_rfl
    · push Not at hlt
      have h01 : (r / x) / f₁.pointingFraction < 1 := (div_lt_one f₁.pointingFraction_pos).mpr hlt
      exact (Real.rpow_le_rpow_of_exponent_ge (div_pos hrx f₁.pointingFraction_pos)
        h01.le hζ_lt.le)
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (hint2.sub hint1)).mpr ?_
  · filter_upwards [hpos_t] with x hx; exact sub_nonneg.mpr (hcdf_le x hx)
  · have hsub : Set.Ioi (r / f₁.pointingFraction) ⊆
        Function.support (fun x ↦ cdf f₂.pointingMeasure (r / x) -
          cdf f₁.pointingMeasure (r / x)) := by
      intro x (hx : r / f₁.pointingFraction < x)
      rw [Function.mem_support, sub_ne_zero]
      have hx_pos : 0 < x := (div_pos hr f₁.pointingFraction_pos).trans hx
      have hrx : 0 < r / x := div_pos hr hx_pos
      have hlt : r / x < f₁.pointingFraction :=
        (div_lt_iff₀ hx_pos).mpr
          (by rw [mul_comm]; exact (div_lt_iff₀ f₁.pointingFraction_pos).mp hx)
      rw [pointingMeasure_def, pointingMeasure_def, ← hI0,
        ProbabilityTheory.cdf_boundedPowerMeasure_eq ha1 f₁.pointingFraction_pos,
        ProbabilityTheory.cdf_boundedPowerMeasure_eq ha2 f₁.pointingFraction_pos,
        ite_eq_right hrx.not_ge, ite_eq_right hrx.not_ge,
        ite_eq_right hlt.not_ge, ite_eq_right hlt.not_ge]
      exact (Real.rpow_lt_rpow_of_exponent_gt (div_pos hrx f₁.pointingFraction_pos)
        ((div_lt_one f₁.pointingFraction_pos).mpr hlt) hζ_lt).ne'
    have hsupp : f₁.turbulenceMeasure.support = Set.Ici 0 := by
      rw [turbulenceMeasure_def]
      exact ProbabilityTheory.support_birnbaumSaundersMeasure f₁.alpha_pos f₁.beta_pos
    have hmem : r / f₁.pointingFraction + 1 ∈ f₁.turbulenceMeasure.support := by
      rw [hsupp]
      exact Set.mem_Ici.mpr (add_nonneg (div_nonneg hr.le f₁.pointingFraction_pos.le) zero_le_one)
    have hlt1 := Measure.cdf_lt_one_of_mem_support_of_lt f₁.turbulenceMeasure hmem (lt_add_one _)
    have htail_pos : 0 < f₁.turbulenceMeasure.real (Set.Ioi (r / f₁.pointingFraction)) := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
      linarith
    have hmeas_tail : 0 < f₁.turbulenceMeasure (Set.Ioi (r / f₁.pointingFraction)) := by
      rw [measureReal_def] at htail_pos
      exact ENNReal.toReal_pos_iff.mp htail_pos |>.1
    exact lt_of_lt_of_le hmeas_tail (measure_mono hsub)

end FsoLink

namespace UwocLink

/-- Strict scale monotonicity of the UWOC SNR CDF: increasing the effective scale
`u.avgSnr * (u.pointingGain * u.pathLoss)^2` (via higher transmit power or lower oceanic path
loss / shorter UWOC distance) strictly lowers the outage probability `cdf u.snrMeasure γ` at
every positive threshold `γ > 0`. -/
theorem cdf_snrMeasure_lt_of_scale_lt (u₁ u₂ : UwocLink)
    (hvar : u₁.logAmpVariance = u₂.logAmpVariance)
    (hξ : u₁.pointingJitterRatio = u₂.pointingJitterRatio)
    (hscale : u₁.avgSnr * (u₁.pointingGain * u₁.pathLoss) ^ 2 <
      u₂.avgSnr * (u₂.pointingGain * u₂.pathLoss) ^ 2) {γ : ℝ} (hγ : 0 < γ) :
    cdf u₂.snrMeasure γ < cdf u₁.snrMeasure γ := by
  set a := u₁.pointingJitterRatio ^ 2 / 2
  set v : ℝ≥0 := 4 * u₁.turbulenceVarNNReal
  set m := 2 * (-2 * u₁.logAmpVariance)
  have ha : 0 < a := half_pos (sq_pos_of_pos u₁.pointingJitterRatio_pos)
  have hv : v ≠ 0 := mul_ne_zero (by norm_num) u₁.turbulenceVarNNReal_ne_zero
  have hv_eq : u₁.turbulenceVarNNReal = u₂.turbulenceVarNNReal := by
    ext; simp [UwocLink.coe_turbulenceVarNNReal, hvar]
  have hs₁ : 0 < u₁.avgSnr * (u₁.pointingGain * u₁.pathLoss) ^ 2 :=
    mul_pos u₁.avgSnr_pos (sq_pos_of_pos (mul_pos u₁.pointingGain_pos u₁.pathLoss_pos))
  have hs₂ : 0 < u₂.avgSnr * (u₂.pointingGain * u₂.pathLoss) ^ 2 :=
    mul_pos u₂.avgSnr_pos (sq_pos_of_pos (mul_pos u₂.pointingGain_pos u₂.pathLoss_pos))
  have hlaw₁ : u₁.snrMeasure = logNormalPowerMeasure m v a
      (u₁.avgSnr * (u₁.pointingGain * u₁.pathLoss) ^ 2) :=
    u₁.snrMeasure_eq_logNormalPowerMeasure
  have hlaw₂ : u₂.snrMeasure = logNormalPowerMeasure m v a
      (u₂.avgSnr * (u₂.pointingGain * u₂.pathLoss) ^ 2) := by
    rw [u₂.snrMeasure_eq_logNormalPowerMeasure, ← hvar, ← hξ, ← hv_eq]
  have hprod₁ : u₁.snrMeasure = ((logNormalMeasure m v).prod
      (boundedPowerMeasure a (u₁.avgSnr * (u₁.pointingGain * u₁.pathLoss) ^ 2))).map
      (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [hlaw₁]; exact (map_prod_logNormalPowerMeasure m hv ha hs₁).symm
  have hprod₂ : u₂.snrMeasure = ((logNormalMeasure m v).prod
      (boundedPowerMeasure a (u₂.avgSnr * (u₂.pointingGain * u₂.pathLoss) ^ 2))).map
      (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [hlaw₂]; exact (map_prod_logNormalPowerMeasure m hv ha hs₂).symm
  let μ := logNormalMeasure m v
  have hprob_ln : IsProbabilityMeasure μ := isProbabilityMeasure_logNormalMeasure m v
  have hprob_bp : IsProbabilityMeasure (boundedPowerMeasure a 1) :=
    isProbabilityMeasure_boundedPowerMeasure ha one_pos
  have hscale_bp : ∀ c > 0, (μ.prod (boundedPowerMeasure a c)).map
      (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      (μ.prod (boundedPowerMeasure a 1)).map (fun p : ℝ × ℝ ↦ c * (p.1 * p.2)) := by
    intro c hc
    have hmap_bp : boundedPowerMeasure a c = (boundedPowerMeasure a 1).map (c * ·) := by
      rw [boundedPowerMeasure_eq_map_kumaraswamyMeasure ha hc,
        boundedPowerMeasure_eq_map_kumaraswamyMeasure ha one_pos,
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1; ext t; simp
    rw [hmap_bp]
    conv_lhs => rw [← Measure.map_id (μ := μ)]
    rw [Measure.map_prod_map _ _ measurable_id (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext p; simp [mul_left_comm]
  have hcdf_eq : ∀ c > 0, cdf ((μ.prod (boundedPowerMeasure a c)).map
      (fun p : ℝ × ℝ ↦ p.1 * p.2)) γ = ∫ y, cdf μ (γ / (c * y)) ∂boundedPowerMeasure a 1 := by
    intro c hc
    rw [hscale_bp c hc, Measure.cdf_map _ _ (by fun_prop) γ]
    have hS : MeasurableSet ((fun p : ℝ × ℝ ↦ c * (p.1 * p.2)) ⁻¹' Set.Iic γ) :=
      (by fun_prop : Measurable (fun p : ℝ × ℝ ↦ c * (p.1 * p.2))) measurableSet_Iic
    have hprod_apply : (μ.prod (boundedPowerMeasure a 1)).real
        ((fun p : ℝ × ℝ ↦ c * (p.1 * p.2)) ⁻¹' Set.Iic γ) =
        ∫ y, μ.real ((fun x : ℝ ↦ (x, y)) ⁻¹'
          ((fun p : ℝ × ℝ ↦ c * (p.1 * p.2)) ⁻¹' Set.Iic γ)) ∂boundedPowerMeasure a 1 := by
      rw [measureReal_def, Measure.prod_apply_symm hS]
      have hm : Measurable fun y ↦ μ.real ((fun x : ℝ ↦ (x, y)) ⁻¹'
          ((fun p : ℝ × ℝ ↦ c * (p.1 * p.2)) ⁻¹' Set.Iic γ)) :=
        (measurable_measure_prodMk_right hS).ennreal_toReal
      have hint : Integrable (fun y ↦ μ.real ((fun x : ℝ ↦ (x, y)) ⁻¹'
          ((fun p : ℝ × ℝ ↦ c * (p.1 * p.2)) ⁻¹' Set.Iic γ))) (boundedPowerMeasure a 1) :=
        Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      have hof : (∫⁻ y, μ ((fun x : ℝ ↦ (x, y)) ⁻¹'
          ((fun p : ℝ × ℝ ↦ c * (p.1 * p.2)) ⁻¹' Set.Iic γ)) ∂boundedPowerMeasure a 1) =
          ∫⁻ y, ENNReal.ofReal (μ.real ((fun x : ℝ ↦ (x, y)) ⁻¹'
            ((fun p : ℝ × ℝ ↦ c * (p.1 * p.2)) ⁻¹' Set.Iic γ))) ∂boundedPowerMeasure a 1 :=
        lintegral_congr fun y ↦ (ofReal_measureReal (measure_ne_top μ _)).symm
      rw [hof, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
    rw [hprod_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_boundedPowerMeasure a 1] with y hy
    have hpre : ((fun x : ℝ ↦ (x, y)) ⁻¹'
        ((fun p : ℝ × ℝ ↦ c * (p.1 * p.2)) ⁻¹' Set.Iic γ)) = Set.Iic (γ / (c * y)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic]
      rw [le_div_iff₀ (mul_pos hc hy)]
      constructor <;> intro h <;> linarith
    rw [hpre, ← cdf_eq_real]
  rw [hprod₁, hprod₂, hcdf_eq _ hs₁, hcdf_eq _ hs₂, ← sub_pos]
  have hint1 : Integrable
      (fun y : ℝ ↦ cdf μ (γ / (u₁.avgSnr * (u₁.pointingGain * u₁.pathLoss) ^ 2 * y)))
      (boundedPowerMeasure a 1) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y ↦ ?_)
    · exact ((monotone_cdf μ).measurable.comp
        (measurable_const.div (measurable_const.mul measurable_id))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
  have hint2 : Integrable
      (fun y : ℝ ↦ cdf μ (γ / (u₂.avgSnr * (u₂.pointingGain * u₂.pathLoss) ^ 2 * y)))
      (boundedPowerMeasure a 1) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y ↦ ?_)
    · exact ((monotone_cdf μ).measurable.comp
        (measurable_const.div (measurable_const.mul measurable_id))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
  rw [← integral_sub hint1 hint2]
  have hcdf_mono : StrictMonoOn (cdf μ) (Set.Ici 0) :=
    Measure.strictMonoOn_cdf_of_subset_support μ ordConnected_Ici
      (by rw [support_logNormalMeasure m hv])
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (hint1.sub hint2)).mpr ?_
  · filter_upwards [ae_pos_boundedPowerMeasure a 1] with y hy
    have hlt : γ / (u₂.avgSnr * (u₂.pointingGain * u₂.pathLoss) ^ 2 * y) <
        γ / (u₁.avgSnr * (u₁.pointingGain * u₁.pathLoss) ^ 2 * y) :=
      div_lt_div_of_pos_left hγ (mul_pos hs₁ hy) (mul_lt_mul_of_pos_right hscale hy)
    exact sub_nonneg.mpr (monotone_cdf μ hlt.le)
  · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun y ↦
        cdf μ (γ / (u₁.avgSnr * (u₁.pointingGain * u₁.pathLoss) ^ 2 * y)) -
          cdf μ (γ / (u₂.avgSnr * (u₂.pointingGain * u₂.pathLoss) ^ 2 * y))) := by
      intro y (hy : 0 < y)
      rw [Function.mem_support, sub_ne_zero]
      have hlt : γ / (u₂.avgSnr * (u₂.pointingGain * u₂.pathLoss) ^ 2 * y) <
          γ / (u₁.avgSnr * (u₁.pointingGain * u₁.pathLoss) ^ 2 * y) :=
        div_lt_div_of_pos_left hγ (mul_pos hs₁ hy) (mul_lt_mul_of_pos_right hscale hy)
      exact (hcdf_mono (div_pos hγ (mul_pos hs₂ hy)).le (div_pos hγ (mul_pos hs₁ hy)).le hlt).ne'
    have hmeas_pos : 0 < boundedPowerMeasure a 1 (Set.Ioi 0) :=
      measure_Ioi_zero_pos_of_ae (ae_pos_boundedPowerMeasure a 1)
    exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)

/-- Strict transmit-power monotonicity of the UWOC SNR CDF at fixed channel and pointing
parameters. -/
theorem cdf_snrMeasure_lt_of_txPower_lt (u₁ u₂ : UwocLink)
    (hext : u₁.extinction = u₂.extinction) (hdist : u₁.distance = u₂.distance)
    (hvar : u₁.logAmpVariance = u₂.logAmpVariance) (hgain : u₁.pointingGain = u₂.pointingGain)
    (hξ : u₁.pointingJitterRatio = u₂.pointingJitterRatio)
    (hoe : u₁.oeConversion = u₂.oeConversion) (hnoise : u₁.noiseVariance = u₂.noiseVariance)
    (hP : u₁.txPower < u₂.txPower) {γ : ℝ} (hγ : 0 < γ) :
    cdf u₂.snrMeasure γ < cdf u₁.snrMeasure γ := by
  refine u₁.cdf_snrMeasure_lt_of_scale_lt u₂ hvar hξ ?_ hγ
  have hpl : u₁.pathLoss = u₂.pathLoss := by simp [UwocLink.pathLoss_def, hext, hdist]
  have havg : u₁.avgSnr < u₂.avgSnr := by
    rw [UwocLink.avgSnr_def, UwocLink.avgSnr_def, hoe, hnoise]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hP (sq_pos_of_pos u₂.oeConversion_pos))
      u₂.noiseVariance_pos
  rw [hpl, hgain]
  exact mul_lt_mul_of_pos_right havg
    (sq_pos_of_pos (mul_pos u₂.pointingGain_pos u₂.pathLoss_pos))

/-- Strict distance monotonicity of the UWOC SNR CDF at fixed turbulence variance, extinction,
pointing, and link-budget parameters (increasing `distance` shrinks Beer–Lambert `pathLoss` and
strictly raises outage probability). -/
theorem cdf_snrMeasure_lt_of_distance_lt (u₁ u₂ : UwocLink)
    (hext : u₁.extinction = u₂.extinction) (hvar : u₁.logAmpVariance = u₂.logAmpVariance)
    (hgain : u₁.pointingGain = u₂.pointingGain)
    (hξ : u₁.pointingJitterRatio = u₂.pointingJitterRatio)
    (havg : u₁.avgSnr = u₂.avgSnr) (hdist : u₁.distance < u₂.distance) {γ : ℝ} (hγ : 0 < γ) :
    cdf u₁.snrMeasure γ < cdf u₂.snrMeasure γ := by
  refine u₂.cdf_snrMeasure_lt_of_scale_lt u₁ hvar.symm hξ.symm ?_ hγ
  have hpl : u₂.pathLoss < u₁.pathLoss := by
    rw [UwocLink.pathLoss_def, UwocLink.pathLoss_def, hext]
    exact Real.exp_lt_exp.mpr (by nlinarith [u₂.extinction_pos])
  rw [havg, hgain]
  have hpos1 : 0 < u₂.pointingGain * u₂.pathLoss := mul_pos u₂.pointingGain_pos u₂.pathLoss_pos
  have hpos2 : 0 < u₂.pointingGain * u₁.pathLoss := mul_pos u₂.pointingGain_pos u₁.pathLoss_pos
  exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith)
    (mul_lt_mul_of_pos_left hpl u₂.pointingGain_pos)) u₂.avgSnr_pos

end UwocLink

namespace RfLink

/-- Strict rate monotonicity of the RF SNR CDF: smaller `snrRate` (higher transmit power or larger
channel gain) strictly lowers the outage probability `cdf r.snrMeasure γ` at every `γ > 0`. -/
theorem cdf_snrMeasure_lt_of_snrRate_lt (r₁ r₂ : RfLink) (hm : r₁.fadingM = r₂.fadingM)
    (hr : r₂.snrRate < r₁.snrRate) {γ : ℝ} (hγ : 0 < γ) :
    cdf r₂.snrMeasure γ < cdf r₁.snrMeasure γ := by
  rw [r₁.cdf_snrMeasure_eq_regularizedGamma, r₂.cdf_snrMeasure_eq_regularizedGamma, ← hm]
  exact TauCeti.strictMonoOn_regularizedGamma r₁.fadingM_pos
    (mul_pos r₂.snrRate_pos hγ).le (mul_pos r₁.snrRate_pos hγ).le
    (mul_lt_mul_of_pos_right hr hγ)

end RfLink

private lemma prod_compl_lt_of_mid_lt {a b₁ b₂ c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : b₁ < b₂) : 1 - a * b₂ * c < 1 - a * b₁ * c := by
  have h1 : a * b₁ < a * b₂ := mul_lt_mul_of_pos_left hb ha
  have h2 : a * b₁ * c < a * b₂ * c := mul_lt_mul_of_pos_right h1 hc
  linarith

namespace TripleHopLink

/-- On the downlink, replacing DTS with RRS strictly reduces the end-to-end outage probability
for every `TripleHopLink` and positive threshold `γth > 0`. -/
theorem outageProbability_rrs_lt_dts_downlink (t : TripleHopLink) {γth : ℝ} (hγ : 0 < γth) :
    t.outageProbability .rrs .downlink γth < t.outageProbability .dts .downlink γth := by
  rw [t.outageProbability_eq .rrs .downlink γth, t.outageProbability_eq .dts .downlink γth]
  have hlt := t.fso.cdf_rrsSnrMeasure_lt_dtsSnrMeasure_downlink hγ
  obtain ⟨_, h1_lt⟩ := uwoc_cdf_pos_and_lt_one t.uwoc hγ
  obtain ⟨_, h3_lt⟩ := rf_cdf_pos_and_lt_one t.rf hγ
  have hs1 : 0 < 1 - cdf t.uwoc.snrMeasure γth := sub_pos.mpr h1_lt
  have hs3 : 0 < 1 - cdf t.rf.snrMeasure γth := sub_pos.mpr h3_lt
  have hs2 : 1 - cdf (t.fso.snrMeasure .dts .downlink) γth <
      1 - cdf (t.fso.snrMeasure .rrs .downlink) γth := by
    rw [FsoLink.snrMeasure_dts, FsoLink.snrMeasure_rrs]
    exact sub_lt_sub_left hlt 1
  exact prod_compl_lt_of_mid_lt hs1 hs3 hs2

/-- On the downlink, replacing DTS with RRS strictly reduces the end-to-end DBF average BER for
every `TripleHopLink` and positive modulation parameters `(p, q)`. -/
theorem dbfEndToEndBer_rrs_lt_dts_downlink (t : TripleHopLink) {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) :
    t.dbfEndToEndBer .rrs .downlink p q < t.dbfEndToEndBer .dts .downlink p q := by
  rw [dbfEndToEndBer_def, dbfEndToEndBer_def]
  have hhop2 : t.hop2Ber .rrs .downlink p q < t.hop2Ber .dts .downlink p q := by
    rw [hop2Ber_def, hop2Ber_def]
    exact mul_lt_mul_of_pos_left (gammaLaplaceCdfTransform_lt_of_cdf_lt hp hq
      fun γ hγ ↦ by
        rw [FsoLink.snrMeasure_rrs, FsoLink.snrMeasure_dts]
        exact t.fso.cdf_rrsSnrMeasure_lt_dtsSnrMeasure_downlink hγ) (by norm_num)
  obtain ⟨_, h1_lt⟩ := t.hop1Ber_mem_Ioo hp hq
  obtain ⟨_, h3_lt⟩ := t.hop3Ber_mem_Ioo hp hq
  have hs1 : 0 < 1 - t.hop1Ber p q := by linarith
  have hs3 : 0 < 1 - t.hop3Ber p q := by linarith
  exact prod_compl_lt_of_mid_lt hs1 hs3 (sub_lt_sub_left hhop2 1)

end TripleHopLink

private lemma cdf_table3FsoLink_lt_of_pathLoss_lt {w₁ w₂ : WeatherRegime}
    (hw : w₁.attenuationDbPerKm < w₂.attenuationDbPerKm)
    (P : ℝ) (hP : 0 < P) (scheme : FsoScheme) (dir : LinkDirection) {γ : ℝ} (hγ : 0 < γ) :
    cdf ((table3FsoLink w₁ P hP).snrMeasure scheme dir) γ <
      cdf ((table3FsoLink w₂ P hP).snrMeasure scheme dir) γ := by
  have hpl : (table3FsoLink w₂ P hP).pathLoss dir < (table3FsoLink w₁ P hP).pathLoss dir := by
    have hlt := dbPerKmToNpPerKm_strictMono hw
    rw [FsoLink.pathLoss_def, FsoLink.pathLoss_def]
    cases dir <;>
      · simp only [table3FsoLink_def, FsoLink.attenuation_downlink, FsoLink.attenuation_uplink]
        exact Real.exp_lt_exp.mpr (by linarith)
  cases scheme
  · rw [FsoLink.snrMeasure_dts, FsoLink.snrMeasure_dts]
    refine FsoLink.cdf_dtsSnrMeasure_lt_of_pathLoss_lt _ _ dir ?_ ?_ ?_ ?_ ?_ hpl hγ
    · simp [table3FsoLink_def]
    · simp [table3FsoLink_def]
    · simp [FsoLink.pointingRatio_def, FsoLink.eqBeamWaistSq_def, FsoLink.detectorParam_def,
        table3FsoLink_def]
    · simp [FsoLink.pointingFraction_def, FsoLink.detectorParam_def, table3FsoLink_def]
    · cases dir <;> simp [FsoLink.dtsAvgSnr_downlink, FsoLink.dtsAvgSnr_uplink, table3FsoLink_def]
  · rw [FsoLink.snrMeasure_rrs, FsoLink.snrMeasure_rrs]
    refine FsoLink.cdf_rrsSnrMeasure_lt_of_pathLoss_lt _ _ dir ?_ ?_ ?_ hpl hγ
    · simp [table3FsoLink_def]
    · simp [table3FsoLink_def]
    · cases dir <;> simp [FsoLink.rrsAvgSnr_downlink, FsoLink.rrsAvgSnr_uplink, table3FsoLink_def]

/-- Under clear air, end-to-end outage probability is strictly smaller than under snowy air on
`table3TripleHopLink` for every scheme, direction, transmit power `P > 0`, and `γth > 0`. -/
theorem table3TripleHopLink_outageProbability_clear_lt_snowy {P : ℝ} (hP : 0 < P)
    (scheme : FsoScheme) (dir : LinkDirection) {γth : ℝ} (hγ : 0 < γth) :
    (table3TripleHopLink .clear P hP).outageProbability scheme dir γth <
      (table3TripleHopLink .snowy P hP).outageProbability scheme dir γth := by
  rw [TripleHopLink.outageProbability_eq, TripleHopLink.outageProbability_eq]
  have hfso := cdf_table3FsoLink_lt_of_pathLoss_lt
    WeatherRegime.attenuationDbPerKm_clear_lt_snowy P hP scheme dir hγ
  obtain ⟨_, h1_lt⟩ := uwoc_cdf_pos_and_lt_one (table3UwocLink P hP) hγ
  obtain ⟨_, h3_lt⟩ := rf_cdf_pos_and_lt_one (table3RfLink P hP) hγ
  rw [table3TripleHopLink_def, table3TripleHopLink_def]
  dsimp only
  have hs1 : 0 < 1 - cdf (table3UwocLink P hP).snrMeasure γth := sub_pos.mpr h1_lt
  have hs3 : 0 < 1 - cdf (table3RfLink P hP).snrMeasure γth := sub_pos.mpr h3_lt
  exact prod_compl_lt_of_mid_lt hs1 hs3 (sub_lt_sub_left hfso 1)

/-- Under snowy air, end-to-end outage probability is strictly smaller than under foggy air on
`table3TripleHopLink` for every scheme, direction, transmit power `P > 0`, and `γth > 0`. -/
theorem table3TripleHopLink_outageProbability_snowy_lt_foggy {P : ℝ} (hP : 0 < P)
    (scheme : FsoScheme) (dir : LinkDirection) {γth : ℝ} (hγ : 0 < γth) :
    (table3TripleHopLink .snowy P hP).outageProbability scheme dir γth <
      (table3TripleHopLink .foggy P hP).outageProbability scheme dir γth := by
  rw [TripleHopLink.outageProbability_eq, TripleHopLink.outageProbability_eq]
  have hfso := cdf_table3FsoLink_lt_of_pathLoss_lt
    WeatherRegime.attenuationDbPerKm_snowy_lt_foggy P hP scheme dir hγ
  obtain ⟨_, h1_lt⟩ := uwoc_cdf_pos_and_lt_one (table3UwocLink P hP) hγ
  obtain ⟨_, h3_lt⟩ := rf_cdf_pos_and_lt_one (table3RfLink P hP) hγ
  rw [table3TripleHopLink_def, table3TripleHopLink_def]
  dsimp only
  have hs1 : 0 < 1 - cdf (table3UwocLink P hP).snrMeasure γth := sub_pos.mpr h1_lt
  have hs3 : 0 < 1 - cdf (table3RfLink P hP).snrMeasure γth := sub_pos.mpr h3_lt
  exact prod_compl_lt_of_mid_lt hs1 hs3 (sub_lt_sub_left hfso 1)

/-- Under clear air, end-to-end DBF average BER is strictly smaller than under snowy air on
`table3TripleHopLink` for every scheme, direction, transmit power `P > 0`, and `0 < p, 0 < q`. -/
theorem table3TripleHopLink_dbfEndToEndBer_clear_lt_snowy {P : ℝ} (hP : 0 < P)
    (scheme : FsoScheme) (dir : LinkDirection) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (table3TripleHopLink .clear P hP).dbfEndToEndBer scheme dir p q <
      (table3TripleHopLink .snowy P hP).dbfEndToEndBer scheme dir p q := by
  rw [TripleHopLink.dbfEndToEndBer_def, TripleHopLink.dbfEndToEndBer_def]
  have hhop2 : (table3TripleHopLink .clear P hP).hop2Ber scheme dir p q <
      (table3TripleHopLink .snowy P hP).hop2Ber scheme dir p q := by
    rw [TripleHopLink.hop2Ber_def, TripleHopLink.hop2Ber_def, table3TripleHopLink_def,
      table3TripleHopLink_def]
    dsimp only
    exact mul_lt_mul_of_pos_left (gammaLaplaceCdfTransform_lt_of_cdf_lt hp hq
      fun γ hγ ↦ cdf_table3FsoLink_lt_of_pathLoss_lt
        WeatherRegime.attenuationDbPerKm_clear_lt_snowy P hP scheme dir hγ)
      (by norm_num)
  obtain ⟨_, h1_lt⟩ := (table3TripleHopLink .clear P hP).hop1Ber_mem_Ioo hp hq
  obtain ⟨_, h3_lt⟩ := (table3TripleHopLink .clear P hP).hop3Ber_mem_Ioo hp hq
  have hs1 : 0 < 1 - (table3TripleHopLink .clear P hP).hop1Ber p q := by linarith
  have hs3 : 0 < 1 - (table3TripleHopLink .clear P hP).hop3Ber p q := by linarith
  have h1eq : (table3TripleHopLink .clear P hP).hop1Ber p q =
      (table3TripleHopLink .snowy P hP).hop1Ber p q := by
    simp [TripleHopLink.hop1Ber_def, table3TripleHopLink_def]
  have h3eq : (table3TripleHopLink .clear P hP).hop3Ber p q =
      (table3TripleHopLink .snowy P hP).hop3Ber p q := by
    simp [TripleHopLink.hop3Ber_def, table3TripleHopLink_def]
  rw [← h1eq, ← h3eq]
  exact prod_compl_lt_of_mid_lt hs1 hs3 (sub_lt_sub_left hhop2 1)

/-- Under snowy air, end-to-end DBF average BER is strictly smaller than under foggy air on
`table3TripleHopLink` for every scheme, direction, transmit power `P > 0`, and `0 < p, 0 < q`. -/
theorem table3TripleHopLink_dbfEndToEndBer_snowy_lt_foggy {P : ℝ} (hP : 0 < P)
    (scheme : FsoScheme) (dir : LinkDirection) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (table3TripleHopLink .snowy P hP).dbfEndToEndBer scheme dir p q <
      (table3TripleHopLink .foggy P hP).dbfEndToEndBer scheme dir p q := by
  rw [TripleHopLink.dbfEndToEndBer_def, TripleHopLink.dbfEndToEndBer_def]
  have hhop2 : (table3TripleHopLink .snowy P hP).hop2Ber scheme dir p q <
      (table3TripleHopLink .foggy P hP).hop2Ber scheme dir p q := by
    rw [TripleHopLink.hop2Ber_def, TripleHopLink.hop2Ber_def, table3TripleHopLink_def,
      table3TripleHopLink_def]
    dsimp only
    exact mul_lt_mul_of_pos_left (gammaLaplaceCdfTransform_lt_of_cdf_lt hp hq
      fun γ hγ ↦ cdf_table3FsoLink_lt_of_pathLoss_lt
        WeatherRegime.attenuationDbPerKm_snowy_lt_foggy P hP scheme dir hγ)
      (by norm_num)
  obtain ⟨_, h1_lt⟩ := (table3TripleHopLink .snowy P hP).hop1Ber_mem_Ioo hp hq
  obtain ⟨_, h3_lt⟩ := (table3TripleHopLink .snowy P hP).hop3Ber_mem_Ioo hp hq
  have hs1 : 0 < 1 - (table3TripleHopLink .snowy P hP).hop1Ber p q := by linarith
  have hs3 : 0 < 1 - (table3TripleHopLink .snowy P hP).hop3Ber p q := by linarith
  have h1eq : (table3TripleHopLink .snowy P hP).hop1Ber p q =
      (table3TripleHopLink .foggy P hP).hop1Ber p q := by
    simp [TripleHopLink.hop1Ber_def, table3TripleHopLink_def]
  have h3eq : (table3TripleHopLink .snowy P hP).hop3Ber p q =
      (table3TripleHopLink .foggy P hP).hop3Ber p q := by
    simp [TripleHopLink.hop3Ber_def, table3TripleHopLink_def]
  rw [← h1eq, ← h3eq]
  exact prod_compl_lt_of_mid_lt hs1 hs3 (sub_lt_sub_left hhop2 1)

end QualitativeComparisons

end Papers.arxiv_2104_13236

end
