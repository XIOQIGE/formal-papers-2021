module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco De Angelis, Ander Gray, "Why the
   1-Wasserstein distance is the area between the two marginal CDFs", arXiv:2111.03570,
   https://arxiv.org/abs/2111.03570. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

/-!
# Copula Transport Representation of the 1-Wasserstein Distance

This module formalizes Section 1 and Equations (2)–(3) of Marco De Angelis and Ander Gray,
*"Why the 1-Wasserstein distance is the area between the two marginal CDFs"* (`arXiv:2111.03570`).
It establishes the Kantorovich–Wasserstein metric on Polish/pseudometric spaces and on the real
line, the parameterization of all couplings of two real probability laws by bivariate copulas via
quantile pushforwards (including full surjectivity for arbitrary laws via Rüschendorf's
randomized distributional transform), and Vallender's CDF-difference expectation formulas.

## Main declarations

* `Papers.arxiv_2111_03570.wassersteinDistGeneral`,
  `Papers.arxiv_2111_03570.wassersteinDistGeneral_eq_iInf_coupling`,
  `Papers.arxiv_2111_03570.wassersteinDistGeneral_eq_iInf_rv`: `p`-Wasserstein distance on
  pseudometric spaces via couplings and random variables.
* `Papers.arxiv_2111_03570.wassersteinOne`,
  `Papers.arxiv_2111_03570.wassersteinOne_eq_iInf_coupling`,
  `Papers.arxiv_2111_03570.wassersteinOne_eq_iInf_rv`: 1-Wasserstein distance on `ℝ`.
* `Papers.arxiv_2111_03570.copulaCoupling`,
  `Papers.arxiv_2111_03570.isCoupling_copulaCoupling`,
  `Papers.arxiv_2111_03570.jointCdf_copulaCoupling`,
  `Papers.arxiv_2111_03570.copulaCoupling_frechetUpper_eq_quantileCoupling`,
  `Papers.arxiv_2111_03570.copulaCoupling_sklarCopula`,
  `Papers.arxiv_2111_03570.exists_copulaCoupling_eq`: copula-induced couplings, Sklar
  representation, and unconditional surjectivity onto all couplings of real probability laws.
* `Papers.arxiv_2111_03570.wassersteinOne_eq_iInf_copulaCoupling`,
  `Papers.arxiv_2111_03570.wassersteinOne_eq_iInf_copula_quantile`,
  `Papers.arxiv_2111_03570.wassersteinOne_toReal_eq_iInf_copulaCoupling`,
  `Papers.arxiv_2111_03570.wassersteinOne_toReal_eq_iInf_copula_quantile`: 1-Wasserstein
  distance as an infimum over bivariate copulas.
* `Papers.arxiv_2111_03570.lintegral_enorm_sub_copulaCoupling_eq_quantile`,
  `Papers.arxiv_2111_03570.integral_abs_sub_copulaCoupling_eq_quantile`,
  `Papers.arxiv_2111_03570.copulaCoupling_symmDiff_Iic_eq`,
  `Papers.arxiv_2111_03570.lintegral_enorm_sub_copulaCoupling_eq_vallender`,
  `Papers.arxiv_2111_03570.lintegral_enorm_sub_eq_lintegral_strict_sublevel`,
  `Papers.arxiv_2111_03570.lintegral_enorm_sub_eq_lintegral_strict_sublevel_sub`,
  `Papers.arxiv_2111_03570.integrable_vallenderIntegrand`,
  `Papers.arxiv_2111_03570.integral_abs_sub_copulaCoupling_eq_vallender`,
  `Papers.arxiv_2111_03570.integral_abs_sub_copulaCoupling_eq_vallender_strict`: Vallender
  and quantile expectation identities for copula-coupled real random variables.

## Source correspondence

* `\label{def:kw_metric_general}`: `wassersteinDistGeneral`,
  `wassersteinDistGeneral_eq_iInf_coupling`, `wassersteinDistGeneral_eq_iInf_rv`.
* `\label{def:kw_metric_realline}`: `wassersteinOne`, `wassersteinOne_eq_iInf_coupling`,
  `wassersteinOne_eq_iInf_rv`.
* `\label{def:w_metric_copulas}` and `\label{eq:wasser_pseudoinv_copula}`: `copulaCoupling`,
  `isCoupling_copulaCoupling`, `jointCdf_copulaCoupling`, `exists_copulaCoupling_eq`,
  `wassersteinOne_eq_iInf_copulaCoupling`, `wassersteinOne_eq_iInf_copula_quantile`,
  `wassersteinOne_toReal_eq_iInf_copulaCoupling`, `wassersteinOne_toReal_eq_iInf_copula_quantile`.
* `\label{eq:expectation}`, `\label{eq:expectation_1}`, `\label{eq:expectation_with_C}`, and
  Section 2 Remark: `lintegral_enorm_sub_copulaCoupling_eq_quantile`,
  `integral_abs_sub_copulaCoupling_eq_quantile`, `copulaCoupling_symmDiff_Iic_eq`,
  `lintegral_enorm_sub_copulaCoupling_eq_vallender`,
  `lintegral_enorm_sub_eq_lintegral_strict_sublevel`,
  `lintegral_enorm_sub_eq_lintegral_strict_sublevel_sub`, `integrable_vallenderIntegrand`,
  `integral_abs_sub_copulaCoupling_eq_vallender`,
  `integral_abs_sub_copulaCoupling_eq_vallender_strict`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal symmDiff

namespace Papers.arxiv_2111_03570

universe u

/-! ### 1. Kantorovich–Wasserstein Metrics on Metric Spaces and the Real Line -/

/-- The Kantorovich–Wasserstein distance of order `p` between two measures `μ` and `ν` on a
pseudometric measurable space `X`. -/
def wassersteinDistGeneral {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (p : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν

/-- Definitional unfolding of `wassersteinDistGeneral`. -/
theorem wassersteinDistGeneral_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (p : ℝ) (μ ν : Measure X) :
    wassersteinDistGeneral p μ ν = TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν := (rfl)

/-- Coupling-infimum representation of the Kantorovich–Wasserstein distance of order `1 ≤ p`
for a jointly measurable ground extended distance. -/
theorem wassersteinDistGeneral_eq_iInf_coupling {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (p : ℝ) (μ ν : Measure X) (hp : 1 ≤ p)
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) :
    wassersteinDistGeneral p μ ν =
      (⨅ (π : Measure (X × X)) (_ : TauCeti.IsCoupling π μ ν),
        ∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / p) := by
  have hq0 : ENNReal.ofReal p ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne'
  have hqp : (ENNReal.ofReal p).toReal = p :=
    ENNReal.toReal_ofReal (zero_le_one.trans hp)
  rw [wassersteinDistGeneral_def,
    TauCeti.wassersteinEDist_eq_transportCost_rpow hd hq0 ENNReal.ofReal_ne_top μ ν,
    hqp, TauCeti.transportCost_def]

/-- Random-variable expectation representation of the Kantorovich–Wasserstein distance of
order `1 ≤ p` over probability spaces `(Ω, P)` admitting random variables with laws `μ` and `ν`. -/
theorem wassersteinDistGeneral_eq_iInf_rv {X : Type u} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (p : ℝ) (μ ν : Measure X) [IsProbabilityMeasure μ] (hp : 1 ≤ p) :
    wassersteinDistGeneral p μ ν =
      (⨅ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X_rv : Ω → X) (Y_rv : Ω → X) (_ : HasLaw X_rv μ P) (_ : HasLaw Y_rv ν P),
        ∫⁻ ω, edist (X_rv ω) (Y_rv ω) ^ p ∂P) ^ (1 / p) := by
  rw [wassersteinDistGeneral_eq_iInf_coupling p μ ν hp measurable_edist]
  congr 1
  refine le_antisymm ?_ ?_
  · simp only [le_iInf_iff]
    intro Ω mΩ P hP X_rv Y_rv hX hY
    have hπ : TauCeti.IsCoupling (P.map fun ω ↦ (X_rv ω, Y_rv ω)) μ ν :=
      TauCeti.isCoupling_map_prodMk_of_aemeasurable
        hX.aemeasurable hY.aemeasurable hX.map_eq hY.map_eq
    refine (iInf₂_le (P.map fun ω ↦ (X_rv ω, Y_rv ω)) hπ).trans_eq ?_
    exact lintegral_map' (measurable_edist.pow_const p).aemeasurable
      (hX.aemeasurable.prodMk hY.aemeasurable)
  · refine le_iInf₂ fun π hπ ↦ ?_
    have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hfst : HasLaw (Prod.fst : X × X → X) μ π :=
      ⟨measurable_fst.aemeasurable, hπ.fst_eq⟩
    have hsnd : HasLaw (Prod.snd : X × X → X) ν π :=
      ⟨measurable_snd.aemeasurable, hπ.snd_eq⟩
    exact iInf_le_of_le (X × X) <| iInf_le_of_le inferInstance <|
      iInf_le_of_le π <| iInf_le_of_le hπ_prob <|
      iInf_le_of_le Prod.fst <| iInf_le_of_le Prod.snd <|
      iInf_le_of_le hfst <| iInf_le _ hsnd

/-- The 1-Wasserstein distance between two probability laws `μ` and `ν` on `ℝ`. -/
def wassersteinOne (μ ν : Measure ℝ) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 1 μ ν

/-- Definitional unfolding of `wassersteinOne`. -/
theorem wassersteinOne_def (μ ν : Measure ℝ) :
    wassersteinOne μ ν = TauCeti.wassersteinEDist 1 μ ν := (rfl)

/-- Specialization of `wassersteinDistGeneral` at `p = 1` on `ℝ` to `wassersteinOne`. -/
theorem wassersteinDistGeneral_one (μ ν : Measure ℝ) :
    wassersteinDistGeneral 1 μ ν = wassersteinOne μ ν := by
  rw [wassersteinDistGeneral_def, wassersteinOne_def, ENNReal.ofReal_one]

/-- Coupling-infimum representation of the 1-Wasserstein distance on `ℝ`. -/
theorem wassersteinOne_eq_iInf_coupling (μ ν : Measure ℝ) :
    wassersteinOne μ ν =
      ⨅ (π : Measure (ℝ × ℝ)) (_ : TauCeti.IsCoupling π μ ν),
        ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ∂π := by
  rw [wassersteinOne_def, TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist μ ν,
    TauCeti.transportCost_def]
  simp_rw [eDist_eq_eNorm_sub]

/-- Random-variable expectation representation of the 1-Wasserstein distance on `ℝ`. -/
theorem wassersteinOne_eq_iInf_rv (μ ν : Measure ℝ) [IsProbabilityMeasure μ] :
    wassersteinOne μ ν =
      ⨅ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X_rv : Ω → ℝ) (Y_rv : Ω → ℝ) (_ : HasLaw X_rv μ P) (_ : HasLaw Y_rv ν P),
        ∫⁻ ω, ‖X_rv ω - Y_rv ω‖ₑ ∂P := by
  rw [← wassersteinDistGeneral_one, wassersteinDistGeneral_eq_iInf_rv 1 μ ν le_rfl]
  simp [eDist_eq_eNorm_sub]

/-! ### 2. Copula-Induced Couplings and Sklar Coupling Surjectivity -/

/-- The bivariate measure on `ℝ × ℝ` induced by marginal laws `μ, ν` and a bivariate copula `C`,
obtained by pushing `C.measure` forward along `(u, v) ↦ (μ.quantile u, ν.quantile v)`. -/
def copulaCoupling (μ ν : Measure ℝ) (C : ProbabilityTheory.Copula) : Measure (ℝ × ℝ) :=
  C.measure.map fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)

/-- Definitional unfolding of `copulaCoupling`. -/
theorem copulaCoupling_def (μ ν : Measure ℝ) (C : ProbabilityTheory.Copula) :
    copulaCoupling μ ν C = C.measure.map fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) :=
  (rfl)

/-- The copula-induced measure `copulaCoupling μ ν C` is a probability measure. -/
instance instIsProbabilityMeasureCopulaCoupling (μ ν : Measure ℝ)
    (C : ProbabilityTheory.Copula) : IsProbabilityMeasure (copulaCoupling μ ν C) := by
  rw [copulaCoupling_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((μ.measurable_quantile.comp measurable_fst).prodMk
      (ν.measurable_quantile.comp measurable_snd)).aemeasurable).mpr inferInstance

/-- The first marginal of `copulaCoupling μ ν C` is `μ` for any probability measure `μ`. -/
theorem fst_copulaCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    (C : ProbabilityTheory.Copula) : (copulaCoupling μ ν C).fst = μ := by
  have hq : Measurable fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) :=
    (μ.measurable_quantile.comp measurable_fst).prodMk
      (ν.measurable_quantile.comp measurable_snd)
  rw [Measure.fst, copulaCoupling_def, Measure.map_map measurable_fst hq]
  change C.measure.map (μ.quantile ∘ Prod.fst) = μ
  rw [← Measure.map_map μ.measurable_quantile measurable_fst, ← Measure.fst, C.fst_measure,
    unitUniformMeasure_eq_Ioo, μ.map_quantile_volume_Ioo]

/-- The second marginal of `copulaCoupling μ ν C` is `ν` for any probability measure `ν`. -/
theorem snd_copulaCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    (C : ProbabilityTheory.Copula) : (copulaCoupling μ ν C).snd = ν := by
  have hq : Measurable fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) :=
    (μ.measurable_quantile.comp measurable_fst).prodMk
      (ν.measurable_quantile.comp measurable_snd)
  rw [Measure.snd, copulaCoupling_def, Measure.map_map measurable_snd hq]
  change C.measure.map (ν.quantile ∘ Prod.snd) = ν
  rw [← Measure.map_map ν.measurable_quantile measurable_snd, ← Measure.snd, C.snd_measure,
    unitUniformMeasure_eq_Ioo, ν.map_quantile_volume_Ioo]

/-- For any real probability laws `μ` and `ν` and any bivariate copula `C`, `copulaCoupling μ ν C`
is a coupling of `μ` and `ν`. -/
theorem isCoupling_copulaCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C : ProbabilityTheory.Copula) :
    TauCeti.IsCoupling (copulaCoupling μ ν C) μ ν :=
  ⟨fst_copulaCoupling μ ν C, snd_copulaCoupling μ ν C⟩

private lemma ae_mem_Ioo_measure (C : ProbabilityTheory.Copula) :
    ∀ᵐ p ∂C.measure, p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ p ∂C.measure, p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ x ∂C.measure.fst, x ∈ Set.Ioo (0 : ℝ) 1
    rw [C.fst_measure]
    exact ae_mem_Ioo_unitUniformMeasure
  have h2 : ∀ᵐ p ∂C.measure, p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ x ∂C.measure.snd, x ∈ Set.Ioo (0 : ℝ) 1
    rw [C.snd_measure]
    exact ae_mem_Ioo_unitUniformMeasure
  exact h1.and h2

/-- The bivariate cumulative distribution function of `copulaCoupling μ ν C` at `(x, y)` equals
`C (cdfUnit μ x) (cdfUnit ν y)` for all real probability measures `μ` and `ν`. -/
theorem jointCdf_copulaCoupling (μ ν : Measure ℝ)
    (C : ProbabilityTheory.Copula) (x y : ℝ) :
    jointCdf (copulaCoupling μ ν C) x y = C (cdfUnit μ x) (cdfUnit ν y) := by
  have hq : Measurable fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) :=
    (μ.measurable_quantile.comp measurable_fst).prodMk
      (ν.measurable_quantile.comp measurable_snd)
  rw [jointCdf_def, copulaCoupling_def,
    map_measureReal_apply hq (measurableSet_Iic.prod measurableSet_Iic)]
  have hae :
      ((fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) ⁻¹'
        (Set.Iic x ×ˢ Set.Iic y) : Set (ℝ × ℝ)) =ᵐ[C.measure]
      Set.Iic (cdf μ x) ×ˢ Set.Iic (cdf ν y) := by
    filter_upwards [ae_mem_Ioo_measure C] with p hp
    simp only [mem_preimage, mem_prod, mem_Iic]
    rw [μ.quantile_le_iff hp.1.1 hp.1.2, ν.quantile_le_iff hp.2.1 hp.2.2]
  rw [measureReal_congr hae, ← jointCdf_def, C.jointCdf_measure, C.cdf_def,
    projIcc_cdf, projIcc_cdf]

/-- The coupling induced by the Fréchet–Hoeffding upper-bound copula `Copula.frechetUpper` equals
the monotone quantile coupling `μ.quantileCoupling ν`. -/
theorem copulaCoupling_frechetUpper_eq_quantileCoupling (μ ν : Measure ℝ) :
    copulaCoupling μ ν Copula.frechetUpper = μ.quantileCoupling ν := by
  have hq : Measurable fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) :=
    (μ.measurable_quantile.comp measurable_fst).prodMk
      (ν.measurable_quantile.comp measurable_snd)
  have hd : Measurable fun u : ℝ ↦ (u, u) := measurable_id.prodMk measurable_id
  rw [copulaCoupling_def, Copula.measure_frechetUpper, unitUniformMeasure_eq_Ioo,
    Measure.map_map hq hd, μ.quantileCoupling_def ν]
  rfl

/-- Rüschendorf's randomized distributional transform for an arbitrary real law `μ`:
`realDistTransform μ x θ = μ((-∞, x)) + θ * (F_μ(x) - μ((-∞, x)))`. -/
def realDistTransform (μ : Measure ℝ) (x θ : ℝ) : ℝ :=
  μ.real (Set.Iio x) + θ * (cdf μ x - μ.real (Set.Iio x))

/-- Definitional unfolding of `realDistTransform`. -/
theorem realDistTransform_def (μ : Measure ℝ) (x θ : ℝ) :
    realDistTransform μ x θ = μ.real (Set.Iio x) + θ * (cdf μ x - μ.real (Set.Iio x)) := (rfl)

/-- For a coupling `π` with atomless marginals, `copulaCoupling μ ν (sklarCopula π)` recovers
`π`. -/
theorem copulaCoupling_sklarCopula {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (hπ : TauCeti.IsCoupling π μ ν) :
    copulaCoupling μ ν (sklarCopula π) = π := by
  refine @eq_of_jointCdf_eq _ _ (instIsProbabilityMeasureCopulaCoupling μ ν (sklarCopula π))
    ‹IsProbabilityMeasure π› fun x y ↦ ?_
  rw [jointCdf_copulaCoupling μ ν (sklarCopula π) x y,
    ← hπ.fst_eq, ← hπ.snd_eq, ← jointCdf_eq_sklarCopula π x y]

private def logisticMap (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

private lemma strictMono_logisticMap : StrictMono logisticMap := by
  intro a b hab
  have hlt : Real.exp (-b) < Real.exp (-a) := Real.exp_strictMono (neg_lt_neg hab)
  have hpos : 0 < 1 + Real.exp (-b) := by positivity
  exact inv_strictAnti₀ hpos (add_lt_add_right hlt 1)

private lemma measurable_logisticMap : Measurable logisticMap :=
  strictMono_logisticMap.monotone.measurable

private lemma logisticMap_mem_Ioo (z : ℝ) : logisticMap z ∈ Set.Ioo (0 : ℝ) 1 := by
  have hexp : 0 < Real.exp (-z) := Real.exp_pos (-z)
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  rw [logisticMap, inv_lt_one_iff₀]
  right
  linarith

private lemma exists_logisticMap_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ z : ℝ, logisticMap z = u := by
  refine ⟨Real.log (u / (1 - u)), ?_⟩
  have hpos : 0 < u / (1 - u) := div_pos hu.1 (sub_pos.mpr hu.2)
  have hu0 : u ≠ 0 := hu.1.ne'
  have hu1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  simp only [logisticMap, Real.exp_neg, Real.exp_log hpos]
  field_simp
  ring

private lemma isUnitCdf_cdf_map_logistic (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsUnitCdf (cdf (μ.map logisticMap)) := by
  rw [isUnitCdf_iff]
  refine ⟨monotone_cdf _, fun x ↦ (cdf (μ.map logisticMap)).right_continuous x,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [cdf_eq_real, map_measureReal_apply measurable_logisticMap measurableSet_Iic]
    have hemp : logisticMap ⁻¹' Set.Iic x = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦
        (hx.trans_le (logisticMap_mem_Ioo z).1.le).not_ge hz
    rw [hemp, measureReal_empty]
  · rw [cdf_eq_real, map_measureReal_apply measurable_logisticMap measurableSet_Iic]
    have huniv : logisticMap ⁻¹' Set.Iic x = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ (logisticMap_mem_Ioo z).2.le.trans hx
    rw [huniv, probReal_univ]

private lemma cdf_map_logistic (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf (μ.map logisticMap) (logisticMap x) = cdf μ x := by
  rw [cdf_eq_real, map_measureReal_apply measurable_logisticMap measurableSet_Iic, cdf_eq_real]
  congr 1
  ext z
  simp [strictMono_logisticMap.le_iff_le]

private lemma sSup_cdf_Iio_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    sSup (cdf μ '' Set.Iio x) = μ.real (Set.Iio x) := by
  have hbdd : BddAbove (cdf μ '' Set.Iio x) :=
    ⟨1, fun _ ⟨z, _, hz⟩ ↦ hz ▸ cdf_le_one μ z⟩
  have hne : (cdf μ '' Set.Iio x).Nonempty := ⟨cdf μ (x - 1), x - 1, sub_one_lt x, rfl⟩
  refine le_antisymm ?_ ?_
  · exact csSup_le hne fun z ⟨y, hy, hz⟩ ↦
      hz ▸ (μ.measureReal_Iio_le_iff_forall_cdf_le).mp le_rfl y hy
  · exact (μ.measureReal_Iio_le_iff_forall_cdf_le).mpr fun y hy ↦
      le_csSup hbdd (Set.mem_image_of_mem _ hy)

private lemma unitCdfLeft_cdf_map_logistic (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    unitCdfLeft (cdf (μ.map logisticMap)) (logisticMap x) = μ.real (Set.Iio x) := by
  have hunit := isUnitCdf_cdf_map_logistic μ
  rw [unitCdfLeft_eq_sSup_Iio hunit, ← sSup_cdf_Iio_eq μ x]
  have hbdd1 : BddAbove (cdf (μ.map logisticMap) '' Set.Iio (logisticMap x)) :=
    ⟨1, fun _ ⟨y, _, hy⟩ ↦ hy ▸ cdf_le_one _ y⟩
  have hbdd2 : BddAbove (cdf μ '' Set.Iio x) :=
    ⟨1, fun _ ⟨z, _, hz⟩ ↦ hz ▸ cdf_le_one μ z⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨cdf (μ.map logisticMap) (logisticMap (x - 1)), logisticMap (x - 1),
      strictMono_logisticMap (sub_one_lt x), rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rcases le_or_gt y 0 with hy0 | hy0
    · have hy0' : cdf (μ.map logisticMap) y = 0 := by
        rw [cdf_eq_real, map_measureReal_apply measurable_logisticMap measurableSet_Iic]
        have hemp : logisticMap ⁻¹' Set.Iic y = ∅ :=
          Set.eq_empty_of_forall_notMem fun z hz ↦
            (hz.trans hy0).not_gt (logisticMap_mem_Ioo z).1
        rw [hemp, measureReal_empty]
      rw [hy0']
      exact (cdf_nonneg μ (x - 1)).trans (le_csSup hbdd2 ⟨x - 1, sub_one_lt x, rfl⟩)
    · obtain ⟨z, rfl⟩ := exists_logisticMap_eq ⟨hy0, hy.trans (logisticMap_mem_Ioo x).2⟩
      rw [cdf_map_logistic]
      exact le_csSup hbdd2 ⟨z, strictMono_logisticMap.lt_iff_lt.mp hy, rfl⟩
  · refine csSup_le ⟨cdf μ (x - 1), x - 1, sub_one_lt x, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [← cdf_map_logistic]
    exact le_csSup hbdd1 ⟨logisticMap z, strictMono_logisticMap hz, rfl⟩

private lemma realDistTransform_eq_distributionalTransform (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (x θ : ℝ) :
    realDistTransform μ x θ =
      distributionalTransform (cdf (μ.map logisticMap)) (logisticMap x) θ := by
  rw [realDistTransform_def, distributionalTransform_def, cdf_map_logistic,
    unitCdfLeft_cdf_map_logistic]

private lemma unitQuantile_cdf_map_logistic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    unitQuantile (cdf (μ.map logisticMap)) t = logisticMap (μ.quantile t) := by
  have hunit := isUnitCdf_cdf_map_logistic μ
  have hmem : logisticMap (μ.quantile t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(logisticMap_mem_Ioo _).1.le, (logisticMap_mem_Ioo _).2.le⟩
  refine le_antisymm ?_ ?_
  · rw [unitQuantile_le_iff hunit ht1.le hmem, cdf_map_logistic]
    exact μ.le_cdf_quantile ht1
  · set q₀ : ℝ := unitQuantile (cdf (μ.map logisticMap)) t
    have hq₀_mem : q₀ ∈ Set.Icc (0 : ℝ) 1 := unitQuantile_mem_Icc hunit t
    have hle_q₀ : t ≤ cdf (μ.map logisticMap) q₀ := le_apply_unitQuantile hunit ht1.le
    rcases eq_or_lt_of_le hq₀_mem.1 with h0 | h0
    · have hc0 : cdf (μ.map logisticMap) 0 = 0 := by
        rw [cdf_eq_real, map_measureReal_apply measurable_logisticMap measurableSet_Iic]
        have hemp : logisticMap ⁻¹' Set.Iic 0 = ∅ :=
          Set.eq_empty_of_forall_notMem fun z hz ↦ hz.not_gt (logisticMap_mem_Ioo z).1
        rw [hemp, measureReal_empty]
      rw [← h0, hc0] at hle_q₀
      exact absurd (ht0.trans_le hle_q₀) (lt_irrefl 0)
    · rcases eq_or_lt_of_le hq₀_mem.2 with h1 | h1
      · exact h1 ▸ hmem.2
      · obtain ⟨x, hx⟩ := exists_logisticMap_eq ⟨h0, h1⟩
        rw [← hx, cdf_map_logistic] at hle_q₀
        rw [← hx]
        exact strictMono_logisticMap.monotone ((μ.quantile_le_iff ht0 ht1).mpr hle_q₀)

private lemma indepFun_prod_fst_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : Ω₁ → ℝ} {g : Ω₂ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ f ω.1) (fun ω : Ω₁ × Ω₂ ↦ g ω.2) (P₁.prod P₂) := by
  have hf1 : Measurable fun ω : Ω₁ × Ω₂ ↦ f ω.1 := hf.comp measurable_fst
  have hg2 : Measurable fun ω : Ω₁ × Ω₂ ↦ g ω.2 := hg.comp measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map hf1.aemeasurable hg2.aemeasurable]
  have h1 : (P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ ↦ f ω.1) = P₁.map f := by
    change (P₁.prod P₂).map (f ∘ Prod.fst) = P₁.map f
    rw [← Measure.map_map hf measurable_fst, ← Measure.fst, Measure.fst_prod]
  have h2 : (P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ ↦ g ω.2) = P₂.map g := by
    change (P₁.prod P₂).map (g ∘ Prod.snd) = P₂.map g
    rw [← Measure.map_map hg measurable_snd, ← Measure.snd, Measure.snd_prod]
  rw [h1, h2]
  exact (Measure.map_prod_map P₁ P₂ hf hg).symm

private lemma measurable_realDistTransform (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (fun p : ℝ × ℝ ↦ realDistTransform μ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ realDistTransform μ p.1 p.2) =
      fun p ↦ distributionalTransform (cdf (μ.map logisticMap)) (logisticMap p.1) p.2 := by
    ext ⟨x, θ⟩
    exact realDistTransform_eq_distributionalTransform μ x θ
  rw [heq]
  exact (measurable_distributionalTransform (isUnitCdf_cdf_map_logistic μ)).comp
    ((measurable_logisticMap.comp measurable_fst).prodMk measurable_snd)

private lemma ae_quantile_realDistTransform_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {X Θ : Ω → ℝ} (hX : Measurable X) (hΘ : Measurable Θ) (hXP : P.map X = μ)
    (hΘP : P.map Θ = unitUniformMeasure) (hind : IndepFun X Θ P) :
    P.map (fun ω ↦ realDistTransform μ (X ω) (Θ ω)) = unitUniformMeasure ∧
      ∀ᵐ ω ∂P, μ.quantile (realDistTransform μ (X ω) (Θ ω)) = X ω := by
  have hunit := isUnitCdf_cdf_map_logistic μ
  let X₀ : Ω → ℝ := fun ω ↦ logisticMap (X ω)
  have hX₀ : Measurable X₀ := measurable_logisticMap.comp hX
  have hX₀_law : P.map X₀ = μ.map logisticMap := by
    change P.map (logisticMap ∘ X) = μ.map logisticMap
    rw [← Measure.map_map measurable_logisticMap hX, hXP]
  have hX₀_cdf : ∀ y : ℝ, P.real {ω | X₀ ω ≤ y} = cdf (μ.map logisticMap) y := by
    intro y
    rw [← hX₀_law, cdf_eq_real, map_measureReal_apply hX₀ measurableSet_Iic]
    rfl
  have hind₀ : IndepFun X₀ Θ P := hind.comp measurable_logisticMap measurable_id
  have hT_pt : ∀ ω, realDistTransform μ (X ω) (Θ ω) =
      distributionalTransform (cdf (μ.map logisticMap)) (X₀ ω) (Θ ω) :=
    fun ω ↦ realDistTransform_eq_distributionalTransform μ (X ω) (Θ ω)
  have hlaw : P.map (fun ω ↦ realDistTransform μ (X ω) (Θ ω)) = unitUniformMeasure := by
    simp_rw [hT_pt]
    exact map_distributionalTransform_eq_unitUniformMeasure hunit hX₀ hΘ hX₀_cdf hΘP hind₀
  refine ⟨hlaw, ?_⟩
  have hT_meas : Measurable (fun ω ↦ realDistTransform μ (X ω) (Θ ω)) :=
    (measurable_realDistTransform μ).comp (hX.prodMk hΘ)
  have hae_Ioo : ∀ᵐ ω ∂P, realDistTransform μ (X ω) (Θ ω) ∈ Set.Ioo (0 : ℝ) 1 :=
    (ae_map_iff hT_meas.aemeasurable measurableSet_Ioo).mp
      (hlaw ▸ ae_mem_Ioo_unitUniformMeasure)
  have hae_rec : ∀ᵐ ω ∂P,
      unitQuantile (cdf (μ.map logisticMap)) (realDistTransform μ (X ω) (Θ ω)) = X₀ ω := by
    simp_rw [hT_pt]
    exact ae_unitQuantile_distributionalTransform_eq hunit hX₀ hΘ hX₀_cdf hΘP
  filter_upwards [hae_Ioo, hae_rec] with ω hIoo hrec
  rw [unitQuantile_cdf_map_logistic μ hIoo.1 hIoo.2] at hrec
  exact strictMono_logisticMap.injective hrec

/-- **Unconditional Sklar coupling surjectivity**: for *any* two real probability laws `μ` and `ν`
(with or without atoms) and *any* coupling `π` of `μ` and `ν`, there exists a bivariate copula `C`
such that `copulaCoupling μ ν C = π`. -/
theorem exists_copulaCoupling_eq {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hπ : TauCeti.IsCoupling π μ ν) :
    ∃ C : ProbabilityTheory.Copula, copulaCoupling μ ν C = π := by
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let P : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
    π.prod (unitUniformMeasure.prod unitUniformMeasure)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let X : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ ω.1.1
  let Y : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ ω.1.2
  let Θ₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.1
  let Θ₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.2
  have hX_meas : Measurable X := measurable_fst.comp measurable_fst
  have hY_meas : Measurable Y := measurable_snd.comp measurable_fst
  have hΘ₁_meas : Measurable Θ₁ := measurable_fst.comp measurable_snd
  have hΘ₂_meas : Measurable Θ₂ := measurable_snd.comp measurable_snd
  have hX_law : P.map X = μ := by
    change P.map (Prod.fst ∘ Prod.fst) = μ
    rw [← Measure.map_map measurable_fst measurable_fst]
    change P.fst.fst = μ
    rw [Measure.fst_prod, hπ.fst_eq]
  have hY_law : P.map Y = ν := by
    change P.map (Prod.snd ∘ Prod.fst) = ν
    rw [← Measure.map_map measurable_snd measurable_fst]
    change P.fst.snd = ν
    rw [Measure.fst_prod, hπ.snd_eq]
  have hΘ₁_law : P.map Θ₁ = unitUniformMeasure := by
    change P.map (Prod.fst ∘ Prod.snd) = unitUniformMeasure
    rw [← Measure.map_map measurable_fst measurable_snd]
    change P.snd.fst = unitUniformMeasure
    rw [Measure.snd_prod, Measure.fst_prod]
  have hΘ₂_law : P.map Θ₂ = unitUniformMeasure := by
    change P.map (Prod.snd ∘ Prod.snd) = unitUniformMeasure
    rw [← Measure.map_map measurable_snd measurable_snd]
    change P.snd.snd = unitUniformMeasure
    rw [Measure.snd_prod, Measure.snd_prod]
  have hind₁ : IndepFun X Θ₁ P :=
    indepFun_prod_fst_snd π (unitUniformMeasure.prod unitUniformMeasure)
      measurable_fst measurable_fst
  have hind₂ : IndepFun Y Θ₂ P :=
    indepFun_prod_fst_snd π (unitUniformMeasure.prod unitUniformMeasure)
      measurable_snd measurable_snd
  obtain ⟨hU_law, hU_rec⟩ :=
    ae_quantile_realDistTransform_eq μ hX_meas hΘ₁_meas hX_law hΘ₁_law hind₁
  obtain ⟨hV_law, hV_rec⟩ :=
    ae_quantile_realDistTransform_eq ν hY_meas hΘ₂_meas hY_law hΘ₂_law hind₂
  let U : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ realDistTransform μ (X ω) (Θ₁ ω)
  let V : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω ↦ realDistTransform ν (Y ω) (Θ₂ ω)
  have hU_meas : Measurable U := (measurable_realDistTransform μ).comp (hX_meas.prodMk hΘ₁_meas)
  have hV_meas : Measurable V := (measurable_realDistTransform ν).comp (hY_meas.prodMk hΘ₂_meas)
  let γ : Measure (ℝ × ℝ) := P.map fun ω ↦ (U ω, V ω)
  have hγ_prob : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (hU_meas.prodMk hV_meas).aemeasurable).mpr hP_prob
  have hγ_fst : γ.fst = unitUniformMeasure := by
    rw [Measure.fst, Measure.map_map measurable_fst (hU_meas.prodMk hV_meas)]
    exact hU_law
  have hγ_snd : γ.snd = unitUniformMeasure := by
    rw [Measure.snd, Measure.map_map measurable_snd (hU_meas.prodMk hV_meas)]
    exact hV_law
  have hγ_null1 : NullSingletonClass γ.fst := hγ_fst ▸ inferInstance
  have hγ_null2 : NullSingletonClass γ.snd := hγ_snd ▸ inferInstance
  let C : ProbabilityTheory.Copula := @sklarCopula γ hγ_prob hγ_null1 hγ_null2
  have hC_meas : C.measure = γ := by
    refine ((@Copula.eq_measure_iff_jointCdf γ hγ_prob C).mpr fun u v ↦ ?_).symm
    rw [@jointCdf_eq_sklarCopula γ hγ_prob hγ_null1 hγ_null2 u v, hγ_fst, hγ_snd,
      cdfUnit_unitUniformMeasure, cdfUnit_unitUniformMeasure, Copula.cdf_def]
  refine ⟨C, ?_⟩
  have hq : Measurable fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) :=
    (μ.measurable_quantile.comp measurable_fst).prodMk
      (ν.measurable_quantile.comp measurable_snd)
  have hae_pair : (fun ω ↦ (μ.quantile (U ω), ν.quantile (V ω))) =ᵐ[P] Prod.fst := by
    filter_upwards [hU_rec, hV_rec] with ω hu hv
    ext
    · exact hu
    · exact hv
  rw [copulaCoupling_def, hC_meas, Measure.map_map hq (hU_meas.prodMk hV_meas)]
  change P.map (fun ω ↦ (μ.quantile (U ω), ν.quantile (V ω))) = π
  rw [Measure.map_congr hae_pair, ← Measure.fst, Measure.fst_prod]

/-- **Copula representation of `W₁`**: the 1-Wasserstein distance between two real probability
laws `μ` and `ν` equals the infimum of the transport cost over all bivariate copulas `C`. -/
theorem wassersteinOne_eq_iInf_copulaCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinOne μ ν =
      ⨅ C : ProbabilityTheory.Copula, ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν C) := by
  rw [wassersteinOne_eq_iInf_coupling]
  refine le_antisymm ?_ ?_
  · exact le_iInf fun C ↦ iInf₂_le (copulaCoupling μ ν C) (isCoupling_copulaCoupling μ ν C)
  · refine le_iInf₂ fun π hπ ↦ ?_
    obtain ⟨C, rfl⟩ := exists_copulaCoupling_eq hπ
    exact iInf_le (fun D : ProbabilityTheory.Copula ↦
      ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν D)) C

/-! ### 3. Quantile, Vallender, and Bochner Integral Identities -/

/-- The expected `ℓ¹` displacement under `copulaCoupling μ ν C` equals the integral of
`‖μ.quantile u - ν.quantile v‖ₑ` against `C.measure` on `[0, 1]²`. -/
theorem lintegral_enorm_sub_copulaCoupling_eq_quantile (μ ν : Measure ℝ)
    (C : ProbabilityTheory.Copula) :
    ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν C) =
      ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ‖μ.quantile p.1 - ν.quantile p.2‖ₑ ∂C.measure := by
  have hq : Measurable fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) :=
    (μ.measurable_quantile.comp measurable_fst).prodMk
      (ν.measurable_quantile.comp measurable_snd)
  have hf : Measurable fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ₑ :=
    (measurable_fst.sub measurable_snd).eNorm
  rw [copulaCoupling_def, lintegral_map hf hq,
    Measure.restrict_eq_self_of_ae_mem C.ae_mem_Icc_measure]

/-- Quantile-copula infimum representation of `W₁` on `[0, 1]²`. -/
theorem wassersteinOne_eq_iInf_copula_quantile (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinOne μ ν =
      ⨅ C : ProbabilityTheory.Copula,
        ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          ‖μ.quantile p.1 - ν.quantile p.2‖ₑ ∂C.measure := by
  rw [wassersteinOne_eq_iInf_copulaCoupling]
  simp_rw [lintegral_enorm_sub_copulaCoupling_eq_quantile]

/-- For any coupling `π` of two integrable real laws `μ` and `ν`, the Euclidean distance
`(x, y) ↦ |x - y|` is `π`-integrable. -/
theorem integrable_abs_sub_of_isCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hμ : Integrable id μ) (hν : Integrable id ν) (hπ : TauCeti.IsCoupling π μ ν) :
    Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) π := by
  have hsum : Integrable (fun z : ℝ × ℝ ↦ |z.1| + |z.2|) π :=
    hπ.integrable_add_split hμ.abs hν.abs
  refine hsum.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_sub z.1 z.2

private lemma lintegral_enorm_sub_eq_ofReal_integral {π : Measure (ℝ × ℝ)}
    (hπ : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) π) :
    ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ∂π = ENNReal.ofReal (∫ z : ℝ × ℝ, |z.1 - z.2| ∂π) := by
  rw [ofReal_integral_eq_lintegral_ofReal hπ (.of_forall fun _ ↦ abs_nonneg _)]
  refine lintegral_congr fun z ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs]

/-- Real-valued Bochner integral infimum representation of `W₁` over copula couplings. -/
theorem wassersteinOne_toReal_eq_iInf_copulaCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (wassersteinOne μ ν).toReal =
      ⨅ C : ProbabilityTheory.Copula, ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν C) := by
  rw [wassersteinOne_eq_iInf_copulaCoupling]
  have hfin : ∀ C : ProbabilityTheory.Copula,
      (∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν C)) ≠ ⊤ := fun C ↦ by
    rw [lintegral_enorm_sub_eq_ofReal_integral
      (integrable_abs_sub_of_isCoupling hμ hν (isCoupling_copulaCoupling μ ν C))]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_iInf hfin]
  refine iInf_congr fun C ↦ ?_
  rw [lintegral_enorm_sub_eq_ofReal_integral
    (integrable_abs_sub_of_isCoupling hμ hν (isCoupling_copulaCoupling μ ν C)),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- Quantile-copula Bochner integral identity for `copulaCoupling μ ν C` on `[0, 1]²`. -/
theorem integral_abs_sub_copulaCoupling_eq_quantile (μ ν : Measure ℝ)
    (C : ProbabilityTheory.Copula) :
    ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν C) =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        |μ.quantile p.1 - ν.quantile p.2| ∂C.measure := by
  have hq : Measurable fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) :=
    (μ.measurable_quantile.comp measurable_fst).prodMk
      (ν.measurable_quantile.comp measurable_snd)
  rw [copulaCoupling_def, integral_map hq.aemeasurable (by fun_prop),
    Measure.restrict_eq_self_of_ae_mem C.ae_mem_Icc_measure]

/-- Real-valued Bochner integral infimum representation of `W₁` over copula quantiles on
`[0, 1]²`. -/
theorem wassersteinOne_toReal_eq_iInf_copula_quantile (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (wassersteinOne μ ν).toReal =
      ⨅ C : ProbabilityTheory.Copula,
        ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          |μ.quantile p.1 - ν.quantile p.2| ∂C.measure := by
  rw [wassersteinOne_toReal_eq_iInf_copulaCoupling μ ν hμ hν]
  simp_rw [integral_abs_sub_copulaCoupling_eq_quantile]

private lemma measureReal_symmDiff_eq {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    [IsFiniteMeasure π] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    π.real (A ∆ B) = π.real A + π.real B - 2 * π.real (A ∩ B) := by
  have hAB : MeasurableSet (A ∩ B) := hA.inter hB
  have hsdiff : A ∆ B = (A \ (A ∩ B)) ∪ (B \ (A ∩ B)) := by
    ext x
    simp only [Set.mem_symmDiff, mem_union, Set.mem_sdiff, mem_inter_iff]
    tauto
  have hdisj : Disjoint (A \ (A ∩ B)) (B \ (A ∩ B)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h1.2 ⟨h1.1, h2.1⟩
  rw [hsdiff, measureReal_union hdisj (hB.diff hAB),
    measureReal_sdiff inter_subset_left hAB, measureReal_sdiff inter_subset_right hAB]
  ring

/-- Symmetric-difference mass identity at threshold `t` for `copulaCoupling μ ν C`. -/
theorem copulaCoupling_symmDiff_Iic_eq (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : ProbabilityTheory.Copula) (t : ℝ) :
    (copulaCoupling μ ν C).real ({z : ℝ × ℝ | z.1 ≤ t} ∆ {z : ℝ × ℝ | z.2 ≤ t}) =
      cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t) := by
  let π := copulaCoupling μ ν C
  have hπ : TauCeti.IsCoupling π μ ν := isCoupling_copulaCoupling μ ν C
  have hA_eq : {z : ℝ × ℝ | z.1 ≤ t} = Set.Iic t ×ˢ Set.univ := by ext z; simp
  have hB_eq : {z : ℝ × ℝ | z.2 ≤ t} = Set.univ ×ˢ Set.Iic t := by ext z; simp
  have hAB_eq : {z : ℝ × ℝ | z.1 ≤ t} ∩ {z : ℝ × ℝ | z.2 ≤ t} = Set.Iic t ×ˢ Set.Iic t := by
    ext z
    simp [Prod.le_def]
  have hA : MeasurableSet {z : ℝ × ℝ | z.1 ≤ t} :=
    hA_eq ▸ measurableSet_Iic.prod MeasurableSet.univ
  have hB : MeasurableSet {z : ℝ × ℝ | z.2 ≤ t} :=
    hB_eq ▸ MeasurableSet.univ.prod measurableSet_Iic
  rw [measureReal_symmDiff_eq π hA hB, hAB_eq, ← jointCdf_def, jointCdf_copulaCoupling]
  have h1 : π.real {z : ℝ × ℝ | z.1 ≤ t} = cdf μ t := by
    rw [measureReal_def, hA_eq, hπ.measure_prod_univ measurableSet_Iic, ← measureReal_def,
      ← cdf_eq_real]
  have h2 : π.real {z : ℝ × ℝ | z.2 ≤ t} = cdf ν t := by
    rw [measureReal_def, hB_eq, hπ.measure_univ_prod measurableSet_Iic, ← measureReal_def,
      ← cdf_eq_real]
  rw [h1, h2]

/-- Nonnegativity of the Vallender integrand `F_μ(t) + F_ν(t) - 2 C(F_μ(t), F_ν(t))`. -/
theorem vallenderIntegrand_nonneg (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : ProbabilityTheory.Copula) (t : ℝ) :
    0 ≤ cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t) := by
  rw [← copulaCoupling_symmDiff_Iic_eq μ ν C t]
  exact measureReal_nonneg

/-- Extended Vallender expectation identity for `copulaCoupling μ ν C` in terms of marginal CDFs
and the copula `C`. -/
theorem lintegral_enorm_sub_copulaCoupling_eq_vallender (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C : ProbabilityTheory.Copula) :
    ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν C) =
      ∫⁻ t : ℝ, ENNReal.ofReal (cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t)) := by
  rw [TauCeti.lintegral_enorm_sub_eq_lintegral_measure_symmDiff (copulaCoupling μ ν C)
    measurable_fst.aemeasurable measurable_snd.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  rw [← ofReal_measureReal, copulaCoupling_symmDiff_Iic_eq]

private lemma lintegral_ofReal_snd_sub_fst_eq (π : Measure (ℝ × ℝ)) [SFinite π] :
    ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.2 - z.1) ∂π =
      ∫⁻ t : ℝ, π {z : ℝ × ℝ | z.1 < t ∧ t ≤ z.2} := by
  have heq : (fun z : ℝ × ℝ ↦ ENNReal.ofReal (z.2 - z.1)) =
      fun z ↦ ENNReal.ofReal ((-z.1) - (-z.2)) := by
    ext z; ring_nf
  rw [heq, TauCeti.lintegral_ofReal_sub_eq_lintegral_measure π
    (f := fun z : ℝ × ℝ ↦ -z.2) (g := fun z : ℝ × ℝ ↦ -z.1)
    measurable_snd.neg.aemeasurable measurable_fst.neg.aemeasurable, ← lintegral_neg_eq_self]
  refine lintegral_congr fun t ↦ congrArg π ?_
  ext z
  simp only [Set.mem_ofPred_eq, neg_le_neg_iff, neg_lt_neg_iff, and_comm]

/-- Strict-sublevel Vallender identity (partition form) for any coupling `π` of real laws. -/
theorem lintegral_enorm_sub_eq_lintegral_strict_sublevel {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) :
    ∫⁻ z, ‖z.1 - z.2‖ₑ ∂π =
      ∫⁻ t : ℝ, ENNReal.ofReal
        (π.real {z : ℝ × ℝ | z.1 < t ∧ t ≤ z.2} +
          π.real {z : ℝ × ℝ | z.2 < t ∧ t ≤ z.1}) := by
  have hπ_fin : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hsplit : ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ∂π =
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.2 - z.1) ∂π) +
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.1 - z.2) ∂π) := by
    rw [← lintegral_add_left (by fun_prop)]
    refine lintegral_congr fun z ↦ ?_
    have hz := TauCeti.ofReal_sub_sub_add_ofReal_sub_sub le_rfl z.1 z.2
    simp only [sub_zero] at hz
    rw [Real.eNorm_eq_ofReal_abs, ← hz]
  have hswap : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.1 - z.2) ∂π =
      ∫⁻ t : ℝ, π {z : ℝ × ℝ | z.2 < t ∧ t ≤ z.1} := by
    have hmap := lintegral_map (μ := π)
      (f := fun z : ℝ × ℝ ↦ ENNReal.ofReal (z.2 - z.1)) (by fun_prop) measurable_swap
    simp only [Prod.fst_swap, Prod.snd_swap] at hmap
    rw [← hmap, lintegral_ofReal_snd_sub_fst_eq (π.map Prod.swap)]
    refine lintegral_congr fun t ↦ ?_
    have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 < t ∧ t ≤ z.2} :=
      (measurableSet_lt measurable_fst measurable_const).inter
        (measurableSet_le measurable_const measurable_snd)
    rw [Measure.map_apply measurable_swap hmeas]
    rfl
  have hm1 : Measurable fun t : ℝ ↦ π {z : ℝ × ℝ | z.1 < t ∧ t ≤ z.2} := by
    let E : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 < q.2 ∧ q.2 ≤ q.1.2}
    have hE : MeasurableSet E :=
      (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    exact measurable_measure_prodMk_right hE
  rw [hsplit, lintegral_ofReal_snd_sub_fst_eq π, hswap, ← lintegral_add_left hm1]
  refine lintegral_congr fun t ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal,
    ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]

private lemma strict_sublevel_add_eq_sub {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π] (t : ℝ) :
    π.real {z : ℝ × ℝ | z.1 < t ∧ t ≤ z.2} + π.real {z : ℝ × ℝ | z.2 < t ∧ t ≤ z.1} =
      π.real {z : ℝ × ℝ | z.1 < t} + π.real {z : ℝ × ℝ | z.2 < t} -
        2 * π.real {z : ℝ × ℝ | z.1 < t ∧ z.2 < t} := by
  let A : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 < t}
  let B : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 < t}
  have hA : MeasurableSet A := measurableSet_lt measurable_fst measurable_const
  have hB : MeasurableSet B := measurableSet_lt measurable_snd measurable_const
  have h1 : {z : ℝ × ℝ | z.1 < t ∧ t ≤ z.2} = A \ B := by
    ext z; simp [A, B, not_lt]
  have h2 : {z : ℝ × ℝ | z.2 < t ∧ t ≤ z.1} = B \ A := by
    ext z; simp [A, B, not_lt]
  have hAB : {z : ℝ × ℝ | z.1 < t ∧ z.2 < t} = A ∩ B := by
    ext z; simp [A, B]
  rw [h1, h2, hAB, ← measureReal_symmDiff_eq π hA hB]
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  rw [← measureReal_union hdisj (hB.diff hA), ← Set.symmDiff_def]

/-- Strict-sublevel Vallender identity (inclusion–exclusion form) for any coupling `π` of real
laws. -/
theorem lintegral_enorm_sub_eq_lintegral_strict_sublevel_sub {π : Measure (ℝ × ℝ)}
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) :
    ∫⁻ z, ‖z.1 - z.2‖ₑ ∂π =
      ∫⁻ t : ℝ, ENNReal.ofReal
        (π.real {z : ℝ × ℝ | z.1 < t} + π.real {z : ℝ × ℝ | z.2 < t} -
          2 * π.real {z : ℝ × ℝ | z.1 < t ∧ z.2 < t}) := by
  have hπ_fin : IsFiniteMeasure π := hπ.isFiniteMeasure
  rw [lintegral_enorm_sub_eq_lintegral_strict_sublevel hπ]
  refine lintegral_congr fun t ↦ ?_
  rw [strict_sublevel_add_eq_sub]

private lemma measurable_cdfUnit (μ : Measure ℝ) : Measurable (cdfUnit μ) := by
  have heq : cdfUnit μ = fun x ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (cdf μ x) := by
    ext x
    simp
  rw [heq]
  exact continuous_projIcc.measurable.comp (monotone_cdf μ).measurable

private lemma measurable_vallenderIntegrand (μ ν : Measure ℝ) (C : ProbabilityTheory.Copula) :
    Measurable fun t : ℝ ↦ cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t) := by
  have hC : Measurable fun t : ℝ ↦ C (cdfUnit μ t) (cdfUnit ν t) :=
    C.continuous_uncurry.measurable.comp ((measurable_cdfUnit μ).prodMk (measurable_cdfUnit ν))
  exact ((monotone_cdf μ).measurable.add (monotone_cdf ν).measurable).sub (hC.const_mul 2)

/-- Integrability of the Vallender integrand `F_μ(t) + F_ν(t) - 2 C(F_μ(t), F_ν(t))` over `ℝ`
whenever `μ` and `ν` have finite first moments. -/
theorem integrable_vallenderIntegrand (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (C : ProbabilityTheory.Copula) :
    Integrable (fun t : ℝ ↦ cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t)) := by
  rw [← lintegral_ofReal_ne_top_iff_integrable
    (measurable_vallenderIntegrand μ ν C).aestronglyMeasurable
    (.of_forall (vallenderIntegrand_nonneg μ ν C)),
    ← lintegral_enorm_sub_copulaCoupling_eq_vallender μ ν C,
    lintegral_enorm_sub_eq_ofReal_integral
      (integrable_abs_sub_of_isCoupling hμ hν (isCoupling_copulaCoupling μ ν C))]
  exact ENNReal.ofReal_ne_top

/-- **Vallender's copula expectation identity**: for integrable real laws `μ` and `ν` and any
bivariate copula `C`,
`∫ |x - y| dπ_C = ∫ (F_μ(t) + F_ν(t) - 2 C(F_μ(t), F_ν(t))) dt`. -/
theorem integral_abs_sub_copulaCoupling_eq_vallender (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (C : ProbabilityTheory.Copula) :
    ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν C) =
      ∫ t : ℝ, cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t) := by
  have hint1 := integrable_abs_sub_of_isCoupling hμ hν (isCoupling_copulaCoupling μ ν C)
  have hint2 := integrable_vallenderIntegrand μ ν hμ hν C
  have hof : ENNReal.ofReal (∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν C)) =
      ENNReal.ofReal (∫ t : ℝ, cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint2
        (.of_forall (vallenderIntegrand_nonneg μ ν C)),
      ← lintegral_enorm_sub_copulaCoupling_eq_vallender μ ν C,
      lintegral_enorm_sub_eq_ofReal_integral hint1]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ abs_nonneg _)
    (integral_nonneg (vallenderIntegrand_nonneg μ ν C))).mp hof

private lemma measurable_measureReal_setOf (π : Measure (ℝ × ℝ)) {P : ℝ → (ℝ × ℝ) → Prop}
    (hmono : ∀ ⦃a b : ℝ⦄, a ≤ b → {z : ℝ × ℝ | P a z} ⊆ {z : ℝ × ℝ | P b z}) :
    Measurable fun t : ℝ ↦ π.real {z : ℝ × ℝ | P t z} :=
  (Monotone.measurable (f := fun t : ℝ ↦ π {z : ℝ × ℝ | P t z})
    fun _ _ hab ↦ measure_mono (hmono hab)).ennreal_toReal

/-- Strict-sublevel Bochner integral Vallender identity for `copulaCoupling μ ν C`. -/
theorem integral_abs_sub_copulaCoupling_eq_vallender_strict (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (C : ProbabilityTheory.Copula) :
    ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν C) =
      ∫ t : ℝ, (copulaCoupling μ ν C).real {z | z.1 < t} +
        (copulaCoupling μ ν C).real {z | z.2 < t} -
        2 * (copulaCoupling μ ν C).real {z | z.1 < t ∧ z.2 < t} := by
  let π := copulaCoupling μ ν C
  let h : ℝ → ℝ := fun t ↦
    π.real {z | z.1 < t} + π.real {z | z.2 < t} - 2 * π.real {z | z.1 < t ∧ z.2 < t}
  have hnonneg : ∀ t : ℝ, 0 ≤ h t := fun t ↦ by
    dsimp [h]
    rw [← strict_sublevel_add_eq_sub (π := π) t]
    exact add_nonneg measureReal_nonneg measureReal_nonneg
  have hm1 := measurable_measureReal_setOf π (P := fun t z ↦ z.1 < t)
    fun _ _ hab _ hz ↦ lt_of_lt_of_le hz hab
  have hm2 := measurable_measureReal_setOf π (P := fun t z ↦ z.2 < t)
    fun _ _ hab _ hz ↦ lt_of_lt_of_le hz hab
  have hm12 := measurable_measureReal_setOf π (P := fun t z ↦ z.1 < t ∧ z.2 < t)
    fun _ _ hab _ hz ↦ ⟨lt_of_lt_of_le hz.1 hab, lt_of_lt_of_le hz.2 hab⟩
  have hm : Measurable h := (hm1.add hm2).sub (hm12.const_mul 2)
  have hint1 := integrable_abs_sub_of_isCoupling hμ hν (isCoupling_copulaCoupling μ ν C)
  have hint2 : Integrable h := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (.of_forall hnonneg),
      ← lintegral_enorm_sub_eq_lintegral_strict_sublevel_sub (isCoupling_copulaCoupling μ ν C),
      lintegral_enorm_sub_eq_ofReal_integral hint1]
    exact ENNReal.ofReal_ne_top
  have hof : ENNReal.ofReal (∫ z, |z.1 - z.2| ∂π) = ENNReal.ofReal (∫ t : ℝ, h t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint2 (.of_forall hnonneg),
      ← lintegral_enorm_sub_eq_lintegral_strict_sublevel_sub (isCoupling_copulaCoupling μ ν C),
      lintegral_enorm_sub_eq_ofReal_integral hint1]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ abs_nonneg _)
    (integral_nonneg hnonneg)).mp hof

/-- Direct equality between the extended Vallender CDF integral and the quantile-copula
integral on `[0, 1]²`. -/
theorem lintegral_vallender_eq_lintegral_quantile (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C : ProbabilityTheory.Copula) :
    (∫⁻ t : ℝ, ENNReal.ofReal (cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t))) =
      ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        ‖μ.quantile p.1 - ν.quantile p.2‖ₑ ∂C.measure :=
  (lintegral_enorm_sub_copulaCoupling_eq_vallender μ ν C).symm.trans
    (lintegral_enorm_sub_copulaCoupling_eq_quantile μ ν C)

/-- Direct equality between the Bochner Vallender CDF integral and the quantile-copula Bochner
integral on `[0, 1]²`. -/
theorem integral_vallender_eq_integral_quantile (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (C : ProbabilityTheory.Copula) :
    (∫ t : ℝ, cdf μ t + cdf ν t - 2 * C (cdfUnit μ t) (cdfUnit ν t)) =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        |μ.quantile p.1 - ν.quantile p.2| ∂C.measure :=
  (integral_abs_sub_copulaCoupling_eq_vallender μ ν hμ hν C).symm.trans
    (integral_abs_sub_copulaCoupling_eq_quantile μ ν C)

/-! ### 4. Non-Vacuity Witnesses on Continuous and Atomic Marginal Laws -/

private lemma quantile_unitUniformMeasure {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    unitUniformMeasure.quantile u = u := by
  refine le_antisymm ?_ ?_
  · rw [unitUniformMeasure.quantile_le_iff hu0 hu1, cdf_unitUniformMeasure]
    exact (le_min le_rfl hu1.le).trans (le_max_right 0 _)
  · refine le_of_not_gt fun hlt ↦ ?_
    have hle := unitUniformMeasure.le_cdf_quantile hu1
    rw [cdf_unitUniformMeasure] at hle
    rcases le_max_iff.mp hle with hu | hu
    · exact hu0.not_ge hu
    · linarith [min_le_left (unitUniformMeasure.quantile u) 1]

private lemma quantile_dirac_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (Measure.dirac (0 : ℝ)).quantile u = 0 := by
  refine le_antisymm ?_ ?_
  · rw [(Measure.dirac (0 : ℝ)).quantile_le_iff hu0 hu1, cdf_eq_real, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Iic]
    simp [hu1.le]
  · refine le_of_not_gt fun hlt ↦ ?_
    have hle := (Measure.dirac (0 : ℝ)).le_cdf_quantile hu1
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic] at hle
    simp only [mem_Iic, indicator_apply, Pi.one_apply] at hle
    split_ifs at hle with h
    · exact hlt.not_ge h
    · simp only [ENNReal.toReal_zero] at hle
      exact hu0.not_ge hle

/-- Non-vacuity witness: on standard uniform marginals `unitUniformMeasure`, `copulaCoupling`
recovers the canonical copula measure `C.measure` for every bivariate copula `C`. -/
theorem copulaCoupling_unitUniformMeasure (C : ProbabilityTheory.Copula) :
    copulaCoupling unitUniformMeasure unitUniformMeasure C = C.measure := by
  have hae : (fun p : ℝ × ℝ ↦
      (unitUniformMeasure.quantile p.1, unitUniformMeasure.quantile p.2)) =ᵐ[C.measure] id := by
    filter_upwards [ae_mem_Ioo_measure C] with p hp
    ext
    · exact quantile_unitUniformMeasure hp.1.1 hp.1.2
    · exact quantile_unitUniformMeasure hp.2.1 hp.2.2
  rw [copulaCoupling_def, Measure.map_congr hae, Measure.map_id]

/-- Non-vacuity witness: for the independence copula on `unitUniformMeasure`, the Vallender
integrand integrates to `1 / 3` (matching `∫ |u - v| du dv = 1 / 3`). -/
theorem integral_vallenderIntegrand_unitUniform_indep :
    (∫ t : ℝ, cdf unitUniformMeasure t + cdf unitUniformMeasure t -
      2 * Copula.indep (cdfUnit unitUniformMeasure t) (cdfUnit unitUniformMeasure t)) = 1 / 3 := by
  have hint_id : Integrable id unitUniformMeasure :=
    Integrable.of_bound aestronglyMeasurable_id 1
      (ae_mem_Icc_unitUniformMeasure.mono fun x hx ↦ by
        rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  rw [← integral_abs_sub_copulaCoupling_eq_vallender unitUniformMeasure unitUniformMeasure
      hint_id hint_id Copula.indep,
    copulaCoupling_unitUniformMeasure, Copula.measure_indep]
  have hprod : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|)
      (unitUniformMeasure.prod unitUniformMeasure) :=
    integrable_abs_sub_of_isCoupling hint_id hint_id
      (TauCeti.isCoupling_prod unitUniformMeasure unitUniformMeasure)
  rw [integral_prod _ hprod]
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∫ y : ℝ, |x - y| ∂unitUniformMeasure) = x ^ 2 - x + 1 / 2 := by
    intro x hx
    rw [integral_unitUniformMeasure]
    have hsplit : (∫ y in (0 : ℝ)..1, |x - y|) =
        (∫ y in (0 : ℝ)..x, (x - y)) + ∫ y in x..1, (y - x) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) 0 x)
        (Continuous.intervalIntegrable (by fun_prop) x 1)]
      congr 1
      · refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hx.1] at hy
        exact abs_of_nonneg (sub_nonneg.mpr hy.2)
      · refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hx.2] at hy
        rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.mpr hy.1)
    rw [hsplit,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 x)
        (Continuous.intervalIntegrable (by fun_prop) 0 x),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) x 1)
        (Continuous.intervalIntegrable (by fun_prop) x 1)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  rw [integral_congr_ae (ae_mem_Icc_unitUniformMeasure.mono fun x hx ↦ hinner x hx),
    integral_unitUniformMeasure,
    intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) 0 1).sub
        (Continuous.intervalIntegrable (by fun_prop) 0 1))
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Non-vacuity witness on an atomic law paired with a continuous law: for a point mass at `0`
and `unitUniformMeasure`, the Vallender integrand integrates to `1 / 2` for every copula `C`. -/
theorem integral_vallenderIntegrand_dirac_unitUniform (C : ProbabilityTheory.Copula) :
    (∫ t : ℝ, cdf (Measure.dirac (0 : ℝ)) t + cdf unitUniformMeasure t -
      2 * C (cdfUnit (Measure.dirac (0 : ℝ)) t) (cdfUnit unitUniformMeasure t)) = 1 / 2 := by
  have hint0 : Integrable id (Measure.dirac (0 : ℝ)) :=
    integrable_dirac (by simp : ‖id (0 : ℝ)‖ₑ < ∞)
  have hintU : Integrable id unitUniformMeasure :=
    Integrable.of_bound aestronglyMeasurable_id 1
      (ae_mem_Icc_unitUniformMeasure.mono fun x hx ↦ by
        rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  rw [← integral_abs_sub_copulaCoupling_eq_vallender (Measure.dirac 0) unitUniformMeasure
    hint0 hintU C]
  have hae : (fun p : ℝ × ℝ ↦
      ((Measure.dirac (0 : ℝ)).quantile p.1, unitUniformMeasure.quantile p.2)) =ᵐ[C.measure]
      fun p : ℝ × ℝ ↦ (0, p.2) := by
    filter_upwards [ae_mem_Ioo_measure C] with p hp
    ext
    · exact quantile_dirac_zero hp.1.1 hp.1.2
    · exact quantile_unitUniformMeasure hp.2.1 hp.2.2
  have hmap : copulaCoupling (Measure.dirac 0) unitUniformMeasure C =
      unitUniformMeasure.map (Prod.mk (0 : ℝ)) := by
    rw [copulaCoupling_def, Measure.map_congr hae]
    change C.measure.map (Prod.mk (0 : ℝ) ∘ Prod.snd) =
      unitUniformMeasure.map (Prod.mk (0 : ℝ))
    rw [← Measure.map_map measurable_prodMk_left measurable_snd, ← Measure.snd, C.snd_measure]
  rw [hmap, integral_map measurable_prodMk_left.aemeasurable (by fun_prop)]
  have hae_abs : (fun y : ℝ ↦ |(0 : ℝ) - y|) =ᵐ[unitUniformMeasure] id := by
    filter_upwards [ae_mem_Icc_unitUniformMeasure] with y hy
    simp [abs_of_nonneg hy.1]
  rw [integral_congr_ae hae_abs, integral_unitUniformMeasure]
  simp only [id_eq, integral_id]
  norm_num

end Papers.arxiv_2111_03570
