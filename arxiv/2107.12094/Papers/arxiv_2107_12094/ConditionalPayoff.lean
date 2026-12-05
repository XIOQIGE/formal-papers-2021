module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Density.LogConcaveConvolution
public import Papers.arxiv_2107_12094.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Effective Type Density, Conditional Mean, and Assumption Bridges (`arXiv:2107.12094`)

Formalizes effective type density properties (`July26.tex:195-198`), Proposition 2.9
(`\label{prop:g:mon}`, `July26.tex:291-297, 709-711`), conditional expectation
`\label{eq:condexp}`, dealer payoff identity `\label{eq:mon}` (`July26.tex:283-286`), and the
bridge `AssType ∧ AssGOli → AssG ∧ AssMon` (`July26.tex:739-741`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2107_12094

section EffectiveTypeBridge

private lemma aemeasurable_of_map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {f : ℝ → ℝ}
    (hmap : Measure.map X μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    AEMeasurable X μ := by
  by_contra h
  rw [Measure.map_of_not_aemeasurable_of_ne_zero h (IsProbabilityMeasure.ne_zero μ)] at hmap
  have h1 := congrArg (· ({Classical.ofNonempty} : Set ℝ)) hmap
  simp [Measure.dirac_apply' _ (measurableSet_singleton _),
    withDensity_apply _ (measurableSet_singleton _)] at h1

private lemma aemeasurable_S_of_assType {Ω : Type*} [MeasurableSpace Ω] {fM fS : ℝ → ℝ}
    {ε S M : Ω → ℝ} {μ : Measure Ω} (hAss : AssType fM fS ε S M μ) : AEMeasurable S μ :=
  let ⟨_, _, _, _, _, _, hS, _⟩ := assType_iff.mp hAss; aemeasurable_of_map_eq_withDensity hS

private lemma aemeasurable_M_of_assType {Ω : Type*} [MeasurableSpace Ω] {fM fS : ℝ → ℝ}
    {ε S M : Ω → ℝ} {μ : Measure Ω} (hAss : AssType fM fS ε S M μ) : AEMeasurable M μ :=
  let ⟨_, _, _, _, _, hM, _⟩ := assType_iff.mp hAss; aemeasurable_of_map_eq_withDensity hM

private lemma integrable_of_map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} (hW : AEMeasurable W μ) {d φ : ℝ → ℝ} (hd_meas : Measurable d)
    (hd_nn : ∀ x, 0 ≤ d x) (hPW : μ.map W = volume.withDensity fun x ↦ ENNReal.ofReal (d x))
    (hφ : Measurable φ) :
    Integrable (fun x ↦ φ (W x)) μ ↔ Integrable (fun y ↦ φ y * d y) volume := by
  have h1 := integrable_map_measure (μ := μ) hφ.aestronglyMeasurable hW
  rw [hPW, integrable_withDensity_iff_integrable_smul₀' hd_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  refine h1.symm.trans (integrable_congr (ae_of_all _ fun y ↦ ?_))
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hd_nn y), mul_comm]

private lemma integral_of_map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} (hW : AEMeasurable W μ) {d φ : ℝ → ℝ} (hd_meas : Measurable d)
    (hd_nn : ∀ x, 0 ≤ d x) (hPW : μ.map W = volume.withDensity fun x ↦ ENNReal.ofReal (d x))
    (hφ : Measurable φ) : ∫ x, φ (W x) ∂μ = ∫ y, φ y * d y := by
  have h1 := (integral_map hW hφ.aestronglyMeasurable).symm
  rw [hPW, integral_withDensity_eq_integral_toReal_smul₀ hd_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  refine h1.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hd_nn y), mul_comm]

private lemma integral_conv_scaledPDF (φ fM : ℝ → ℝ) {γc : ℝ} (hγc : 0 < γc) (y : ℝ) :
    ∫ v : ℝ, φ (y - v) * scaledPDF (-γc) fM v = ∫ m : ℝ, φ (y + γc * m) * fM m := by
  have hsub : (fun v ↦ φ (y - v) * scaledPDF (-γc) fM v) =
      fun v ↦ |-γc|⁻¹ * (φ (y + γc * (v / (-γc))) * fM (v / (-γc))) := funext fun v ↦ by
    rw [scaledPDF_apply, show y + γc * (v / (-γc)) = y - v by field_simp; ring]; ring
  rw [hsub, integral_const_mul,
    Measure.integral_comp_div (fun m ↦ φ (y + γc * m) * fM m) (-γc), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (abs_pos.mpr (neg_ne_zero.mpr hγc.ne')).ne', one_mul]

private lemma effCDF_fun (f : ℝ → ℝ) : effCDF f = fun t ↦ ∫ y in Set.Iic t, f y :=
  funext (effCDF_def f)

private lemma effSurvival_fun (f : ℝ → ℝ) : effSurvival f = fun t ↦ ∫ y in Set.Ioi t, f y :=
  funext (effSurvival_def f)

/-- Effective density `effDensity fM fS γc` equals `pdfConv fS (scaledPDF (-γc) fM)`. -/
theorem effDensity_eq_pdfConv {fM fS : ℝ → ℝ} {γc : ℝ} (hγc : 0 < γc) :
    effDensity fM fS γc = pdfConv fS (scaledPDF (-γc) fM) :=
  funext fun y ↦ by rw [effDensity_def, pdfConv_apply, integral_conv_scaledPDF fS fM hγc y]

/-- Conditional mean `condMean fM fS γc` equals `condMeanConvPDF fS (scaledPDF (-γc) fM)`. -/
theorem condMean_eq_condMeanConvPDF {fM fS : ℝ → ℝ} {γc : ℝ} (hγc : 0 < γc) :
    condMean fM fS γc = condMeanConvPDF fS (scaledPDF (-γc) fM) :=
  funext fun y ↦ by
    rw [condMean_def, condMeanConvPDF_apply,
      integral_conv_scaledPDF (fun z ↦ z * fS z) fM hγc y,
      integral_conv_scaledPDF fS fM hγc y]

variable {Ω : Type*} [MeasurableSpace Ω] {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {γc : ℝ}

private lemma scaledPDF_neg_lc (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    IsLogConcavePDF (scaledPDF (-γc) fM) :=
  isLogConcavePDF_scaledPDF (assType_iff.mp hAss).2.1 (neg_ne_zero.mpr hγc.ne')

private lemma scaledPDF_neg_pos (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (y : ℝ) :
    0 < scaledPDF (-γc) fM y :=
  scaledPDF_pos (neg_ne_zero.mpr hγc.ne') (assType_iff.mp hAss).2.2.1 y

/-- Under `AssType` and `0 < γc`, `effDensity fM fS γc` is a log-concave probability density. -/
theorem isLogConcavePDF_effDensity (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    IsLogConcavePDF (effDensity fM fS γc) :=
  effDensity_eq_pdfConv hγc ▸
    isLogConcavePDF_pdfConv (assType_iff.mp hAss).2.2.2.1 (scaledPDF_neg_lc hAss hγc)

/-- Under `AssType` and `0 < γc`, `effDensity fM fS γc` is everywhere strictly positive. -/
theorem effDensity_pos (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (y : ℝ) :
    0 < effDensity fM fS γc y :=
  effDensity_eq_pdfConv hγc ▸ pdfConv_pos (assType_iff.mp hAss).2.2.2.1
    (scaledPDF_neg_lc hAss hγc) (assType_iff.mp hAss).2.2.2.2.1 (scaledPDF_neg_pos hAss hγc) y

/-- Under `AssType` and `0 < γc`, `effDensity fM fS γc` is `C¹` (`July26.tex:195`). -/
theorem contDiff_effDensity (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    ContDiff ℝ 1 (effDensity fM fS γc) :=
  effDensity_eq_pdfConv hγc ▸ contDiff_pdfConv (assType_iff.mp hAss).2.2.2.1
    (scaledPDF_neg_lc hAss hγc) (assType_iff.mp hAss).2.2.2.2.1 (scaledPDF_neg_pos hAss hγc)

/-- Under `AssType` and `0 < γc`, `|deriv (effDensity fM fS γc)|` is bounded above. -/
theorem bddAbove_abs_deriv_effDensity (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    BddAbove (Set.range fun y ↦ |deriv (effDensity fM fS γc) y|) :=
  effDensity_eq_pdfConv hγc ▸ bddAbove_abs_deriv_pdfConv (assType_iff.mp hAss).2.2.2.1
    (scaledPDF_neg_lc hAss hγc) (assType_iff.mp hAss).2.2.2.2.1 (scaledPDF_neg_pos hAss hγc)

theorem effCDF_pos (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (x : ℝ) :
    0 < effCDF (effDensity fM fS γc) x :=
  effCDF_def _ _ ▸ (isLogConcavePDF_effDensity hAss hγc).cdf_pos (effDensity_pos hAss hγc) x

theorem effCDF_lt_one (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (x : ℝ) :
    effCDF (effDensity fM fS γc) x < 1 :=
  effCDF_def _ _ ▸ (isLogConcavePDF_effDensity hAss hγc).cdf_lt_one (effDensity_pos hAss hγc) x

theorem effSurvival_pos (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (x : ℝ) :
    0 < effSurvival (effDensity fM fS γc) x :=
  effSurvival_def _ _ ▸
    (isLogConcavePDF_effDensity hAss hγc).survival_pos (effDensity_pos hAss hγc) x

theorem effSurvival_lt_one (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (x : ℝ) :
    effSurvival (effDensity fM fS γc) x < 1 :=
  effSurvival_def _ _ ▸
    (isLogConcavePDF_effDensity hAss hγc).survival_lt_one (effDensity_pos hAss hγc) x

theorem effCDF_add_effSurvival_eq_one (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (x : ℝ) :
    effCDF (effDensity fM fS γc) x + effSurvival (effDensity fM fS γc) x = 1 := by
  rw [effCDF_def, effSurvival_def]
  exact (isLogConcavePDF_effDensity hAss hγc).cdf_add_survival_eq_one x

theorem hasDerivAt_effCDF (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (x : ℝ) :
    HasDerivAt (effCDF (effDensity fM fS γc)) (effDensity fM fS γc x) x :=
  effCDF_fun _ ▸
    (isLogConcavePDF_effDensity hAss hγc).hasDerivAt_cdf (effDensity_pos hAss hγc) x

theorem hasDerivAt_effSurvival (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (x : ℝ) :
    HasDerivAt (effSurvival (effDensity fM fS γc)) (-effDensity fM fS γc x) x :=
  effSurvival_fun _ ▸
    (isLogConcavePDF_effDensity hAss hγc).hasDerivAt_survival (effDensity_pos hAss hγc) x

theorem monotone_effCDF_div (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    Monotone (fun x ↦ effCDF (effDensity fM fS γc) x / effDensity fM fS γc x) :=
  effCDF_fun _ ▸ (isLogConcavePDF_effDensity hAss hγc).monotone_cdf_div (effDensity_pos hAss hγc)

theorem monotone_neg_effSurvival_div (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    Monotone (fun x ↦ -(effSurvival (effDensity fM fS γc) x / effDensity fM fS γc x)) := by
  simpa only [effSurvival_def] using
    (isLogConcavePDF_effDensity hAss hγc).monotone_neg_survival_div (effDensity_pos hAss hγc)

theorem integrable_pow_mul_effDensity (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p * effDensity fM fS γc x) volume :=
  (isLogConcavePDF_effDensity hAss hγc).integrable_pow_mul p

theorem effCDF_le_exp_decay (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    ∃ C > 0, ∃ r > 0, ∀ x : ℝ, effCDF (effDensity fM fS γc) x ≤ C * Real.exp (r * x) :=
  effCDF_fun _ ▸ (isLogConcavePDF_effDensity hAss hγc).cdf_le_exp_decay

theorem effSurvival_le_exp_decay (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    ∃ C > 0, ∃ r > 0, ∀ x : ℝ, effSurvival (effDensity fM fS γc) x ≤ C * Real.exp (-r * x) :=
  effSurvival_fun _ ▸ (isLogConcavePDF_effDensity hAss hγc).survival_le_exp_decay

theorem tendsto_effCDF_atBot (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    Tendsto (effCDF (effDensity fM fS γc)) atBot (𝓝 0) :=
  effCDF_fun _ ▸ (isLogConcavePDF_effDensity hAss hγc).tendsto_cdf_atBot

theorem tendsto_effCDF_atTop (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    Tendsto (effCDF (effDensity fM fS γc)) atTop (𝓝 1) :=
  effCDF_fun _ ▸ (isLogConcavePDF_effDensity hAss hγc).tendsto_cdf_atTop

theorem tendsto_effSurvival_atBot (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    Tendsto (effSurvival (effDensity fM fS γc)) atBot (𝓝 1) :=
  effSurvival_fun _ ▸ (isLogConcavePDF_effDensity hAss hγc).tendsto_survival_atBot

theorem tendsto_effSurvival_atTop (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    Tendsto (effSurvival (effDensity fM fS γc)) atTop (𝓝 0) :=
  effSurvival_fun _ ▸ (isLogConcavePDF_effDensity hAss hγc).tendsto_survival_atTop

/-- Law of `Y = S - γc * M`: pushforward has density `effDensity fM fS γc`. -/
theorem map_effType_eq_withDensity (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    Measure.map (fun x ↦ S x - γc * M x) μ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (effDensity fM fS γc y)) := by
  rcases assType_iff.mp hAss with ⟨_, hfM, _, hfS, _, hmapM, hmapS, _, _, hindep⟩
  have hSnegM : S ⟂ᵢ[μ] (fun x ↦ -γc * M x) :=
    (hindep.indepFun (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)).comp
      measurable_id (measurable_const_mul (-γc))
  have hmap_add := hSnegM.map_add_eq_withDensity_pdfConv (aemeasurable_S_of_assType hAss)
    ((aemeasurable_M_of_assType hAss).const_mul (-γc)) hfS
    (isLogConcavePDF_scaledPDF hfM (neg_ne_zero.mpr hγc.ne')) hmapS
    (map_smul_eq_withDensity_scaledPDF (aemeasurable_M_of_assType hAss)
      (neg_ne_zero.mpr hγc.ne') hmapM)
  rw [show (fun x ↦ S x - γc * M x) = fun x ↦ S x + (-γc * M x) by ext x; ring, hmap_add,
    effDensity_eq_pdfConv hγc]

end EffectiveTypeBridge

section Proposition29

variable {Ω : Type*} [MeasurableSpace Ω] {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {γc : ℝ}

/-- **Proposition 2.9 (`\label{prop:g:mon}`, regularity)**: `condMean fM fS γc` is `C¹`. -/
theorem contDiff_condMean (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    ContDiff ℝ 1 (condMean fM fS γc) :=
  condMean_eq_condMeanConvPDF hγc ▸ contDiff_condMeanConvPDF (assType_iff.mp hAss).2.2.2.1
    (scaledPDF_neg_lc hAss hγc) (assType_iff.mp hAss).2.2.2.2.1 (scaledPDF_neg_pos hAss hγc)

/-- **Proposition 2.9 (`\label{prop:g:mon}`, lower bound)**: `0 < deriv (condMean fM fS γc) y`. -/
theorem deriv_pos_condMean (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (y : ℝ) :
    0 < deriv (condMean fM fS γc) y :=
  condMean_eq_condMeanConvPDF hγc ▸ deriv_pos_condMeanConvPDF (assType_iff.mp hAss).2.2.2.1
    (scaledPDF_neg_lc hAss hγc) (assType_iff.mp hAss).2.2.2.2.1 (scaledPDF_neg_pos hAss hγc) y

/-- **Proposition 2.9 (`\label{prop:g:mon}`, upper bound)**: `deriv (condMean fM fS γc) y < 1`. -/
theorem deriv_lt_one_condMean (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (y : ℝ) :
    deriv (condMean fM fS γc) y < 1 :=
  condMean_eq_condMeanConvPDF hγc ▸ deriv_lt_one_condMeanConvPDF (assType_iff.mp hAss).2.2.2.1
    (scaledPDF_neg_lc hAss hγc) (assType_iff.mp hAss).2.2.2.2.1 (scaledPDF_neg_pos hAss hγc) y

private theorem integrable_S_of_assType (hAss : AssType fM fS ε S M μ) : Integrable S μ := by
  rcases assType_iff.mp hAss with ⟨_, _, _, hfS, _, _, hmapS, _⟩
  refine (integrable_of_map_eq_withDensity (aemeasurable_S_of_assType hAss)
    hfS.measurable hfS.nonneg hmapS measurable_id).mpr ?_
  simpa only [pow_one, id_eq] using hfS.integrable_pow_mul 1

private theorem indepFun_eps_effType (hAss : AssType fM fS ε S M μ) (γc : ℝ) :
    ε ⟂ᵢ[μ] (fun x ↦ S x - γc * M x) := by
  rcases assType_iff.mp hAss with ⟨_, _, _, _, _, _, _, hε_int, _, hindep⟩
  have hae : ∀ i : Fin 3, AEMeasurable (![ε, S, M] i) μ := fun i ↦ by
    fin_cases i <;> [exact hε_int.aemeasurable; exact aemeasurable_S_of_assType hAss;
      exact aemeasurable_M_of_assType hAss]
  exact (hindep.indepFun_prodMk₀ hae 1 2 0 (by decide) (by decide)).symm.comp
    measurable_id (measurable_fst.sub (measurable_snd.const_mul γc))

private theorem condExp_eps_effType_eq_zero (γc : ℝ)
    (hAss : AssType fM fS ε S M μ) (hS : Measurable S) (hM : Measurable M) :
    μ[ε | MeasurableSpace.comap (fun x ↦ S x - γc * M x) inferInstance] =ᵐ[μ] 0 := by
  rcases assType_iff.mp hAss with ⟨_, _, _, _, _, _, _, hε_int, hε_zero, _⟩
  let Y : Ω → ℝ := fun x ↦ S x - γc * M x
  let ε' : Ω → ℝ := hε_int.aestronglyMeasurable.mk ε
  have hε_ae : ε =ᵐ[μ] ε' := hε_int.aestronglyMeasurable.ae_eq_mk
  have hε'_meas : Measurable ε' := hε_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hce := condExp_indep_eq hε'_meas.comap_le (hS.sub (hM.const_mul γc)).comap_le
    (comap_measurable ε').stronglyMeasurable ((IndepFun_iff_Indep ε' Y μ).mp
      ((indepFun_eps_effType hAss γc).congr hε_ae EventuallyEq.rfl))
  have hmean : ∫ x, ε' x ∂μ = 0 := (integral_congr_ae hε_ae).symm.trans hε_zero
  refine (condExp_congr_ae hε_ae).trans (hce.trans ?_)
  simp [hmean]; rfl

/-- **Equation (`\label{eq:condexp}`), `July26.tex:294, 709-711`**: `E[S + ε | Y] = condMean (Y)`
a.s. for `Y = S - γc * M`. -/
theorem condExp_add_eq_condMean (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc)
    (hS : Measurable S) (hM : Measurable M) :
    μ[fun x ↦ S x + ε x | MeasurableSpace.comap (fun x ↦ S x - γc * M x) inferInstance] =ᵐ[μ]
      fun x ↦ condMean fM fS γc (S x - γc * M x) := by
  rcases assType_iff.mp hAss with ⟨_, hfM, hfM_pos, hfS, hfS_pos, hmapM, hmapS, hε_int, _,
    hindep⟩
  let Y : Ω → ℝ := fun x ↦ S x - γc * M x
  have h_add := condExp_add (integrable_S_of_assType hAss) hε_int
    (MeasurableSpace.comap Y inferInstance)
  have h_eps := condExp_eps_effType_eq_zero γc hAss hS hM
  have hSnegM : S ⟂ᵢ[μ] (fun x ↦ -γc * M x) :=
    (hindep.indepFun (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)).comp
      measurable_id (measurable_const_mul (-γc))
  have h_ce_S := condExp_add_ae_eq_condMeanConvPDF hS (hM.const_mul (-γc)) hSnegM
    hfS (isLogConcavePDF_scaledPDF hfM (neg_ne_zero.mpr hγc.ne')) hfS_pos
    (scaledPDF_pos (neg_ne_zero.mpr hγc.ne') hfM_pos) hmapS
    (map_smul_eq_withDensity_scaledPDF hM.aemeasurable (neg_ne_zero.mpr hγc.ne') hmapM)
  rw [show (fun x ↦ S x + (-γc * M x)) = Y by ext x; ring, ← condMean_eq_condMeanConvPDF hγc]
    at h_ce_S
  filter_upwards [h_add, h_ce_S, h_eps] with x h1 h2 h3
  change μ[fun z ↦ S z + ε z | MeasurableSpace.comap (fun z ↦ S z - γc * M z) inferInstance] x =
    μ[S | MeasurableSpace.comap (fun z ↦ S z - γc * M z) inferInstance] x +
      μ[ε | MeasurableSpace.comap (fun z ↦ S z - γc * M z) inferInstance] x at h1
  change μ[S | MeasurableSpace.comap (fun z ↦ S z - γc * M z) inferInstance] x =
    condMean fM fS γc (S x + -γc * M x) at h2
  simp only [Pi.zero_apply] at h3
  rw [show S x + -γc * M x = S x - γc * M x by ring] at h2; linarith

/-- **Proposition 2.9 (`\label{prop:g:mon}`, `July26.tex:291-297`)**: bundled conditional
expectation formula (`\label{eq:condexp}`) with `C¹` regularity and `0 < g'(y) < 1`. -/
theorem prop_g_mon (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc)
    (hS : Measurable S) (hM : Measurable M) :
    (μ[fun x ↦ S x + ε x | MeasurableSpace.comap (fun x ↦ S x - γc * M x) inferInstance] =ᵐ[μ]
        fun x ↦ condMean fM fS γc (S x - γc * M x)) ∧
      ContDiff ℝ 1 (condMean fM fS γc) ∧
      (∀ y : ℝ, 0 < deriv (condMean fM fS γc) y) ∧
      (∀ y : ℝ, deriv (condMean fM fS γc) y < 1) :=
  ⟨condExp_add_eq_condMean hAss hγc hS hM, contDiff_condMean hAss hγc,
    deriv_pos_condMean hAss hγc, deriv_lt_one_condMean hAss hγc⟩

end Proposition29

section DealerPayoffEquivalence

variable {Ω : Type*} [MeasurableSpace Ω] {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {γc : ℝ}

/-- If `nFn (S - γc * M)` is `μ`-integrable, then `ε * nFn (S - γc * M)` is `μ`-integrable
with integral zero. -/
theorem integrable_eps_mul_of_integrable {nFn : ℝ → ℝ}
    (hAss : AssType fM fS ε S M μ) (hn : Measurable nFn)
    (h_int_n : Integrable (fun x ↦ nFn (S x - γc * M x)) μ) :
    Integrable (fun x ↦ ε x * nFn (S x - γc * M x)) μ ∧
      ∫ x, ε x * nFn (S x - γc * M x) ∂μ = 0 := by
  rcases assType_iff.mp hAss with ⟨_, _, _, _, _, _, _, hε_int, hε_zero, _⟩
  have hY_ae : AEMeasurable (fun x ↦ S x - γc * M x) μ :=
    (aemeasurable_S_of_assType hAss).sub ((aemeasurable_M_of_assType hAss).const_mul γc)
  have hind : ε ⟂ᵢ[μ] (fun x ↦ nFn (S x - γc * M x)) :=
    (indepFun_eps_effType hAss γc).comp₀ hε_int.aemeasurable hY_ae aemeasurable_id
      hn.aemeasurable
  refine ⟨hind.integrable_mul hε_int h_int_n, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral hε_int.aestronglyMeasurable
    h_int_n.aestronglyMeasurable, hε_zero, zero_mul]

/-- **Equation (`\label{eq:mon}`, `July26.tex:283-286`)**: reduces the expected dealer payoff
under `μ` to the Lebesgue integral against `effDensity` and `condMean`. -/
theorem integral_dealerPayoff_eq {γd : ℝ} {P nFn : ℝ → ℝ}
    (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (hP : Measurable P) (hn : Measurable nFn)
    (h_int_obj : Integrable (fun x ↦ P (nFn (S x - γc * M x)) -
      (S x + ε x) * nFn (S x - γc * M x) - (γd / 2) * nFn (S x - γc * M x) ^ 2) μ)
    (h_int_Sn : Integrable (fun x ↦ S x * nFn (S x - γc * M x)) μ)
    (h_int_en : Integrable (fun x ↦ ε x * nFn (S x - γc * M x)) μ) :
    Integrable (fun y ↦ (P (nFn y) - condMean fM fS γc y * nFn y - (γd / 2) * nFn y ^ 2) *
        effDensity fM fS γc y) volume ∧
      ∫ x, (P (nFn (S x - γc * M x)) - (S x + ε x) * nFn (S x - γc * M x) -
        (γd / 2) * nFn (S x - γc * M x) ^ 2) ∂μ =
      ∫ y, (P (nFn y) - condMean fM fS γc y * nFn y - (γd / 2) * nFn y ^ 2) *
        effDensity fM fS γc y := by
  rcases assType_iff.mp hAss with ⟨hμ, hfM, hfM_pos, hfS, hfS_pos, hmapM, hmapS, hε_int,
    hε_zero, hindep⟩
  let Y : Ω → ℝ := fun x ↦ S x - γc * M x
  have hS_ae := aemeasurable_S_of_assType hAss
  have hY_ae : AEMeasurable Y μ := hS_ae.sub ((aemeasurable_M_of_assType hAss).const_mul γc)
  have hf_lc := isLogConcavePDF_effDensity hAss hγc
  have hmapY := map_effType_eq_withDensity hAss hγc
  let A : Ω → ℝ := fun x ↦ P (nFn (Y x)) - (γd / 2) * nFn (Y x) ^ 2
  have hA_int : Integrable A μ :=
    (show A = (fun x ↦ P (nFn (Y x)) - (S x + ε x) * nFn (Y x) -
        (γd / 2) * nFn (Y x) ^ 2) + (fun x ↦ S x * nFn (Y x)) +
        (fun x ↦ ε x * nFn (Y x)) by ext x; simp only [A, Pi.add_apply]; ring) ▸
      (h_int_obj.add h_int_Sn).add h_int_en
  have hφA_meas : Measurable (fun y ↦ P (nFn y) - (γd / 2) * nFn y ^ 2) :=
    (hP.comp hn).sub (measurable_const.mul (hn.pow_const 2))
  have hA_int_y := (integrable_of_map_eq_withDensity hY_ae hf_lc.measurable hf_lc.nonneg
    hmapY hφA_meas).mp hA_int
  have hA_eq_y :=
    integral_of_map_eq_withDensity hY_ae hf_lc.measurable hf_lc.nonneg hmapY hφA_meas
  let S' := hS_ae.mk S; let M' := (aemeasurable_M_of_assType hAss).mk M
  let Y' : Ω → ℝ := fun x ↦ S' x - γc * M' x
  have hS_eq : S =ᵐ[μ] S' := hS_ae.ae_eq_mk
  have hM_eq : M =ᵐ[μ] M' := (aemeasurable_M_of_assType hAss).ae_eq_mk
  have hY_eq : Y =ᵐ[μ] Y' := by
    filter_upwards [hS_eq, hM_eq] with x hx1 hx2; simp only [Y, Y', hx1, hx2]
  have hS'_meas := hS_ae.measurable_mk
  have hM'_meas := (aemeasurable_M_of_assType hAss).measurable_mk
  have hY'_meas : Measurable Y' := by fun_prop
  have hAss' : AssType fM fS ε S' M' μ := assType_iff.mpr
    ⟨hμ, hfM, hfM_pos, hfS, hfS_pos, (Measure.map_congr hM_eq).symm.trans hmapM,
      (Measure.map_congr hS_eq).symm.trans hmapS, hε_int, hε_zero,
      (iIndepFun_congr fun i ↦ by
        fin_cases i <;> [exact EventuallyEq.rfl; exact hS_eq; exact hM_eq]).mp hindep⟩
  have hSn_ae : (fun x ↦ S x * nFn (Y x)) =ᵐ[μ] fun x ↦ S' x * nFn (Y' x) :=
    hS_eq.mul (hY_eq.fun_comp nFn)
  have hS'_int : Integrable S' μ := integrable_S_of_assType hAss'
  have h_pull := condExp_mul_of_stronglyMeasurable_right
    (hn.comp (comap_measurable Y')).stronglyMeasurable (h_int_Sn.congr hSn_ae) hS'_int
  have h_ce_prod : μ[fun x ↦ S' x * nFn (Y' x) | MeasurableSpace.comap Y' inferInstance] =ᵐ[μ]
      fun x ↦ condMean fM fS γc (Y' x) * nFn (Y' x) := by
    have h_add := condExp_add hS'_int hε_int (MeasurableSpace.comap Y' inferInstance)
    filter_upwards [h_pull, h_add, condExp_add_eq_condMean hAss' hγc hS'_meas hM'_meas,
      condExp_eps_effType_eq_zero γc hAss' hS'_meas hM'_meas] with x h1 h2 h3 h4
    change μ[fun z ↦ S' z * nFn (Y' z) | MeasurableSpace.comap Y' inferInstance] x =
      μ[S' | MeasurableSpace.comap Y' inferInstance] x * nFn (Y' x) at h1
    change μ[fun z ↦ S' z + ε z | MeasurableSpace.comap Y' inferInstance] x =
      μ[S' | MeasurableSpace.comap Y' inferInstance] x +
        μ[ε | MeasurableSpace.comap Y' inferInstance] x at h2
    simp only [Pi.zero_apply] at h4; rw [h1]; congr 1; linarith
  have h_gn_meas : Measurable (fun y ↦ condMean fM fS γc y * nFn y) :=
    (contDiff_condMean hAss hγc).continuous.measurable.mul hn
  have hmapY' := map_effType_eq_withDensity hAss' hγc
  have h_gn_int_y := (integrable_of_map_eq_withDensity hY'_meas.aemeasurable hf_lc.measurable
    hf_lc.nonneg hmapY' h_gn_meas).mp (integrable_condExp.congr h_ce_prod)
  have h_Sn_eq_y : ∫ x, S x * nFn (Y x) ∂μ =
      ∫ y, (condMean fM fS γc y * nFn y) * effDensity fM fS γc y := by
    rw [integral_congr_ae hSn_ae, ← integral_condExp hY'_meas.comap_le,
      integral_congr_ae h_ce_prod]
    exact integral_of_map_eq_withDensity hY'_meas.aemeasurable hf_lc.measurable hf_lc.nonneg
      hmapY' h_gn_meas
  have h_en_zero : ∫ x, ε x * nFn (Y x) ∂μ = 0 := by
    have hind : ε ⟂ᵢ[μ] (fun x ↦ nFn (Y x)) :=
      (indepFun_eps_effType hAss γc).comp₀ hε_int.aemeasurable hY_ae aemeasurable_id
        hn.aemeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hε_int.aestronglyMeasurable
      (hn.comp_aemeasurable hY_ae).aestronglyMeasurable, hε_zero, zero_mul]
  have h_rhs_eq : (fun y ↦ (P (nFn y) - condMean fM fS γc y * nFn y - (γd / 2) * nFn y ^ 2) *
      effDensity fM fS γc y) = fun y ↦
      (P (nFn y) - (γd / 2) * nFn y ^ 2) * effDensity fM fS γc y -
        (condMean fM fS γc y * nFn y) * effDensity fM fS γc y := by ext y; ring
  refine ⟨h_rhs_eq ▸ hA_int_y.sub h_gn_int_y, ?_⟩
  have hsub1 : ∫ x, (A x - S x * nFn (Y x)) - ε x * nFn (Y x) ∂μ =
      ∫ x, A x - S x * nFn (Y x) ∂μ - ∫ x, ε x * nFn (Y x) ∂μ :=
    integral_sub (hA_int.sub h_int_Sn) h_int_en
  have hsub2 : ∫ x, A x - S x * nFn (Y x) ∂μ = ∫ x, A x ∂μ - ∫ x, S x * nFn (Y x) ∂μ :=
    integral_sub hA_int h_int_Sn
  rw [show (fun x ↦ P (nFn (Y x)) - (S x + ε x) * nFn (Y x) - (γd / 2) * nFn (Y x) ^ 2) =
      fun x ↦ (A x - S x * nFn (Y x)) - ε x * nFn (Y x) from funext fun x ↦ by
        dsimp only [A]; ring,
    hsub1, hsub2, h_en_zero, sub_zero, hA_eq_y, h_Sn_eq_y, h_rhs_eq,
    integral_sub hA_int_y h_gn_int_y]

/-- Variant of `\label{eq:mon}` deriving `S * nFn (Y)` and `ε * nFn (Y)` integrability from
square integrability of `nFn (Y)`. -/
theorem integral_dealerPayoff_eq_of_integrable_sq {γd : ℝ} {P nFn : ℝ → ℝ}
    (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) (hP : Measurable P) (hn : Measurable nFn)
    (h_int_obj : Integrable (fun x ↦ P (nFn (S x - γc * M x)) -
      (S x + ε x) * nFn (S x - γc * M x) - (γd / 2) * nFn (S x - γc * M x) ^ 2) μ)
    (h_int_sq : Integrable (fun x ↦ nFn (S x - γc * M x) ^ 2) μ) :
    Integrable (fun y ↦ (P (nFn y) - condMean fM fS γc y * nFn y - (γd / 2) * nFn y ^ 2) *
        effDensity fM fS γc y) volume ∧
      ∫ x, (P (nFn (S x - γc * M x)) - (S x + ε x) * nFn (S x - γc * M x) -
        (γd / 2) * nFn (S x - γc * M x) ^ 2) ∂μ =
      ∫ y, (P (nFn y) - condMean fM fS γc y * nFn y - (γd / 2) * nFn y ^ 2) *
        effDensity fM fS γc y := by
  rcases assType_iff.mp hAss with ⟨_, _, _, hfS, _, _, hmapS, _⟩
  let Y : Ω → ℝ := fun x ↦ S x - γc * M x
  have hS_ae := aemeasurable_S_of_assType hAss
  have hY_ae : AEMeasurable Y μ := hS_ae.sub ((aemeasurable_M_of_assType hAss).const_mul γc)
  have hS2 : Integrable (fun x ↦ S x ^ 2) μ :=
    (integrable_of_map_eq_withDensity hS_ae hfS.measurable hfS.nonneg hmapS
      (measurable_id.pow_const 2)).mpr (hfS.integrable_pow_mul 2)
  have hSn : Integrable (fun x ↦ S x * nFn (Y x)) μ := ((hS2.add h_int_sq).div_const 2).mono'
    (hS_ae.aestronglyMeasurable.mul (hn.comp_aemeasurable hY_ae).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|S x| - |nFn (Y x)|), sq_abs (S x), sq_abs (nFn (Y x))])
  have hn1 : Integrable (fun x ↦ nFn (Y x)) μ :=
    (((integrable_const (1 : ℝ)).add h_int_sq).div_const 2).mono'
      (hn.comp_aemeasurable hY_ae).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|nFn (Y x)| - 1), sq_abs (nFn (Y x))])
  exact integral_dealerPayoff_eq hAss hγc hP hn h_int_obj hSn
    (integrable_eps_mul_of_integrable hAss hn hn1).1

/-- Relates `dealerPayoffMon` (`\label{eq:mon}`, `July26.tex:283-286`) to the expected dealer
payoff under `μ` via `payoffEReal_of_integrable`. -/
theorem dealerPayoffMon_eq_integral {γd : ℝ} {P : ℝ → ℝ}
    (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc)
    (hP : Measurable P) (hn : Measurable (optTradeSym 1 γc P))
    (h_int_obj : Integrable (fun x ↦ P (optTradeSym 1 γc P (S x - γc * M x)) -
      (S x + ε x) * optTradeSym 1 γc P (S x - γc * M x) -
      (γd / 2) * optTradeSym 1 γc P (S x - γc * M x) ^ 2) μ)
    (h_int_Sn : Integrable (fun x ↦ S x * optTradeSym 1 γc P (S x - γc * M x)) μ)
    (h_int_en : Integrable (fun x ↦ ε x * optTradeSym 1 γc P (S x - γc * M x)) μ) :
    dealerPayoffMon γc γd (effDensity fM fS γc) (condMean fM fS γc) P =
      ((∫ x, (P (optTradeSym 1 γc P (S x - γc * M x)) -
        (S x + ε x) * optTradeSym 1 γc P (S x - γc * M x) -
        (γd / 2) * optTradeSym 1 γc P (S x - γc * M x) ^ 2) ∂μ : ℝ) : EReal) := by
  obtain ⟨h_int_y, h_eq⟩ := integral_dealerPayoff_eq hAss hγc hP hn h_int_obj h_int_Sn h_int_en
  rw [dealerPayoffMon_def, payoffEReal_of_integrable h_int_y, h_eq]

end DealerPayoffEquivalence

section AssumptionBridges

private lemma tendsto_const_add_mul_atTop {c δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun y : ℝ ↦ c + δ * y) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop ((b - c) / δ)).mono fun _ hy ↦
    by linarith [(div_le_iff₀ hδ).mp hy]

private lemma tendsto_const_add_mul_atBot {c δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun y : ℝ ↦ c + δ * y) atBot atBot :=
  tendsto_atBot.mpr fun b ↦ (eventually_le_atBot ((b - c) / δ)).mono fun _ hy ↦
    by linarith [(le_div_iff₀ hδ).mp hy]

private lemma unique_root_of_strictMono {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hsm : StrictMono φ) (hbot : Tendsto φ atBot atBot) (htop : Tendsto φ atTop atTop) :
    ∃ y₀ : ℝ, φ y₀ = 0 ∧ sInf {y : ℝ | φ y = 0} = y₀ ∧ sSup {y : ℝ | φ y = 0} = y₀ := by
  obtain ⟨a, ha⟩ := (hbot.eventually (eventually_le_atBot (0 : ℝ))).exists
  obtain ⟨b, hb⟩ := ((htop.eventually (eventually_ge_atTop (0 : ℝ))).and
    (eventually_ge_atTop a)).exists
  obtain ⟨y₀, _, hy₀⟩ := intermediate_value_Icc hb.2 hcont.continuousOn ⟨ha, hb.1⟩
  have hset : {y : ℝ | φ y = 0} = {y₀} := Set.ext fun _ ↦
    ⟨fun hy ↦ hsm.injective (hy.trans hy₀.symm), fun hy ↦ hy ▸ hy₀⟩
  exact ⟨y₀, hy₀, by rw [hset, csInf_singleton], by rw [hset, csSup_singleton]⟩

section WithAssType

variable {Ω : Type*} [MeasurableSpace Ω] {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {γc : ℝ}

/-- `AssType` implies `AssG` (`\label{ass:g}`, `July26.tex:739-741`). -/
theorem assG_of_assType (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc) :
    AssG (condMean fM fS γc) := by
  let g := condMean fM fS γc
  have hg := contDiff_condMean hAss hγc; have hg_diff := hg.differentiable one_ne_zero
  refine assG_iff.mpr ⟨hg, 1 + |g 0|, by positivity, fun y ↦ ?_⟩
  have hbnd : ∀ c : ℝ, |deriv g c| ≤ 1 := fun c ↦ abs_le.mpr
    ⟨by linarith [deriv_pos_condMean hAss hγc c], by linarith [deriv_lt_one_condMean hAss hγc c]⟩
  have hslope : ∀ a b : ℝ, a < b → |g b - g a| ≤ b - a := fun a b hab ↦ by
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g hab hg_diff.continuous.continuousOn
      hg_diff.differentiableOn
    rw [(div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hc.symm, abs_mul,
      abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_of_le_one_left (sub_pos.mpr hab).le (hbnd c)
  have hlip : |g y - g 0| ≤ |y| := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [← abs_neg (g y - g 0), neg_sub]
      simpa [abs_neg, abs_of_neg hy] using hslope y 0 hy
    · simp
    · simpa [abs_of_pos hy] using hslope 0 y hy
  have htri : |g y| ≤ |g y - g 0| + |g 0| :=
    by simpa only [sub_add_cancel] using abs_add_le (g y - g 0) (g 0)
  nlinarith [abs_nonneg y, abs_nonneg (g 0)]

/-- Under `AssType` and `AssGOli`, `1 - g'(y)` is uniformly bounded below by some `δ > 0`. -/
theorem exists_pos_one_sub_deriv_of_assType_assGOli (hAss : AssType fM fS ε S M μ)
    (hγc : 0 < γc) (hGOli : AssGOli (condMean fM fS γc)) :
    ∃ δ > 0, ∀ y : ℝ, δ ≤ 1 - deriv (condMean fM fS γc) y := by
  let g := condMean fM fS γc
  obtain ⟨hg, c, hc1, htop, hbot⟩ := assGOli_iff.mp hGOli
  obtain ⟨R₁, hR₁⟩ := htop.exists_forall_of_atTop; obtain ⟨R₂, hR₂⟩ := hbot.exists_forall_of_atBot
  have hab : min R₂ 0 ≤ max R₁ 1 :=
    (min_le_right R₂ 0).trans (zero_le_one.trans (le_max_right R₁ 1))
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    (contDiff_one_iff_deriv.mp hg).2.continuousOn
  refine ⟨1 - max c (deriv g x₀), sub_pos.mpr (max_lt hc1 (deriv_lt_one_condMean hAss hγc x₀)),
    fun y ↦ ?_⟩
  suffices h : deriv g y ≤ max c (deriv g x₀) by linarith
  rcases le_or_gt y R₂ with hy₂ | hy₂
  · exact (hR₂ y hy₂).trans (le_max_left _ _)
  · rcases le_or_gt R₁ y with hy₁ | hy₁
    · exact (hR₁ y hy₁).trans (le_max_left _ _)
    · exact (hx₀ ⟨(min_le_left R₂ 0).trans hy₂.le,
        hy₁.le.trans (le_max_left R₁ 1)⟩).trans (le_max_right _ _)

/-- `AssType ∧ AssGOli` implies `AssMon` (`\label{ass:mon}`, `July26.tex:739-741`). -/
theorem assMon_of_assType_assGOli (hAss : AssType fM fS ε S M μ) (hγc : 0 < γc)
    (hGOli : AssGOli (condMean fM fS γc)) :
    AssMon (effDensity fM fS γc) (condMean fM fS γc) := by
  let f := effDensity fM fS γc; let g := condMean fM fS γc
  have hf_lc := isLogConcavePDF_effDensity hAss hγc; have hf_pos := effDensity_pos hAss hγc
  have hf_cd := contDiff_effDensity hAss hγc; have hg_cd := contDiff_condMean hAss hγc
  have hg_diff := hg_cd.differentiable one_ne_zero
  have hf_diff := hf_cd.differentiable one_ne_zero
  have hF_cd : ContDiff ℝ 1 (effCDF f) := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_effCDF hAss hγc x).differentiableAt,
      (funext fun x ↦ (hasDerivAt_effCDF hAss hγc x).deriv).symm ▸ hf_cd.continuous⟩
  have hFb_cd : ContDiff ℝ 1 (effSurvival f) := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_effSurvival hAss hγc x).differentiableAt,
      (funext fun x ↦ (hasDerivAt_effSurvival hAss hγc x).deriv).symm ▸
        continuous_neg.comp hf_cd.continuous⟩
  let φM : ℝ → ℝ := fun y ↦ effCDF f y / f y + y - g y
  let φP : ℝ → ℝ := fun y ↦ -(effSurvival f y / f y) + y - g y
  have hφM_cd : ContDiff ℝ 1 φM :=
    ((hF_cd.div hf_cd (fun y ↦ (hf_pos y).ne')).add contDiff_id).sub hg_cd
  have hφP_cd : ContDiff ℝ 1 φP :=
    (((hFb_cd.div hf_cd (fun y ↦ (hf_pos y).ne')).neg).add contDiff_id).sub hg_cd
  have hφM_dpos : ∀ y, 0 < deriv φM y := fun y ↦ by
    have hd1 := ((hasDerivAt_effCDF hAss hγc y).fun_div (hf_diff y).hasDerivAt
      (hf_pos y).ne').differentiableAt
    have hd2 : HasDerivAt φM (deriv (fun u ↦ effCDF f u / f u) y + 1 - deriv g y) y :=
      (hd1.hasDerivAt.fun_add (hasDerivAt_id y)).fun_sub (hg_diff y).hasDerivAt
    have hnn := hf_lc.deriv_cdf_div_nonneg hf_pos hf_cd y; simp only [← effCDF_def] at hnn
    rw [hd2.deriv]; linarith [deriv_lt_one_condMean hAss hγc y]
  have hφP_dpos : ∀ y, 0 < deriv φP y := fun y ↦ by
    have hd1 := (((hasDerivAt_effSurvival hAss hγc y).fun_div (hf_diff y).hasDerivAt
      (hf_pos y).ne').fun_neg).differentiableAt
    have hd2 : HasDerivAt φP
        (deriv (fun u ↦ -(effSurvival f u / f u)) y + 1 - deriv g y) y :=
      (hd1.hasDerivAt.fun_add (hasDerivAt_id y)).fun_sub (hg_diff y).hasDerivAt
    have hnn := hf_lc.deriv_neg_survival_div_nonneg hf_pos hf_cd y
    simp only [← effSurvival_def] at hnn
    rw [hd2.deriv]; linarith [deriv_lt_one_condMean hAss hγc y]
  have hφM_sm := strictMono_of_deriv_pos hφM_dpos
  have hφP_sm := strictMono_of_deriv_pos hφP_dpos
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_one_sub_deriv_of_assType_assGOli hAss hγc hGOli
  have hlin_mono : Monotone (fun t ↦ t - g t - δ * t) := by
    refine monotone_of_deriv_nonneg ((differentiable_id.sub hg_diff).sub
      (differentiable_id.const_mul δ)) fun t ↦ ?_
    have hd : HasDerivAt (fun x ↦ x - g x - δ * x) (1 - deriv g t - δ * 1) t :=
      ((hasDerivAt_id t).fun_sub (hg_diff t).hasDerivAt).fun_sub
        ((hasDerivAt_id t).const_mul δ)
    rw [hd.deriv]; linarith [hδ_le t]
  have hbot_M : Tendsto φM atBot atBot := tendsto_atBot_mono' atBot
    ((eventually_le_atBot (0 : ℝ)).mono fun _ hy ↦ by
      linarith [monotone_effCDF_div hAss hγc hy, hlin_mono hy])
    (tendsto_const_add_mul_atBot (c := effCDF f 0 / f 0 - g 0) hδ)
  have htop_M : Tendsto φM atTop atTop := tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (0 : ℝ)).mono fun y hy ↦ by
      linarith [div_nonneg (effCDF_pos hAss hγc y).le (hf_pos y).le, hlin_mono hy])
    (tendsto_const_add_mul_atTop (c := -g 0) hδ)
  have htop_P : Tendsto φP atTop atTop := tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hy ↦ by
      linarith [monotone_neg_effSurvival_div hAss hγc hy, hlin_mono hy])
    (tendsto_const_add_mul_atTop (c := -(effSurvival f 0 / f 0) - g 0) hδ)
  have hbot_P : Tendsto φP atBot atBot := tendsto_atBot_mono' atBot
    ((eventually_le_atBot (0 : ℝ)).mono fun y hy ↦ by
      linarith [div_nonneg (effSurvival_pos hAss hγc y).le (hf_pos y).le, hlin_mono hy])
    (tendsto_const_add_mul_atBot (c := -g 0) hδ)
  obtain ⟨y₀, hy₀, hyMinus, -⟩ := unique_root_of_strictMono hφM_cd.continuous hφM_sm hbot_M htop_M
  obtain ⟨y₁, hy₁, -, hyPlus⟩ := unique_root_of_strictMono hφP_cd.continuous hφP_sm hbot_P htop_P
  rw [assMon_def, assMonLiteral_def]
  exact ⟨⟨hf_pos, hf_cd.continuous, hf_lc.integrable, hf_lc.integral_eq_one,
    integrable_pow_mul_effDensity hAss hγc 2, ⟨hφM_cd.contDiffOn, fun y _ ↦ hφM_dpos y,
      fun y hy ↦ hy₀ ▸ hφM_sm.monotone (hyMinus ▸ hy)⟩,
    ⟨hφP_cd.contDiffOn, fun y _ ↦ hφP_dpos y,
      fun y hy ↦ hy₁ ▸ hφP_sm.monotone (hyPlus ▸ hy)⟩⟩,
    ⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩, hbot_M, htop_P⟩

end WithAssType

private lemma bddBelow_roots_of_assMon {f g : ℝ → ℝ} (hMon : AssMon f g) :
    BddBelow {y : ℝ | effCDF f y / f y + y - g y = 0} := by
  rw [assMon_def] at hMon
  obtain ⟨R, hR⟩ := (hMon.2.2.2.1.eventually (eventually_lt_atBot (0 : ℝ))).exists_forall_of_atBot
  refine ⟨R, fun y hy ↦ ?_⟩; by_contra! hlt
  rw [mem_ofPred_eq] at hy; linarith [hR y hlt.le]

private lemma bddAbove_roots_of_assMon {f g : ℝ → ℝ} (hMon : AssMon f g) :
    BddAbove {y : ℝ | -(effSurvival f y / f y) + y - g y = 0} := by
  rw [assMon_def] at hMon
  obtain ⟨R, hR⟩ := (hMon.2.2.2.2.eventually (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
  refine ⟨R, fun y hy ↦ ?_⟩; by_contra! hgt
  rw [mem_ofPred_eq] at hy; linarith [hR y hgt.le]

private lemma effCDF_add_effSurvival_eq_one_of_integrable {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_one : ∫ y, f y = 1) (x : ℝ) :
    effCDF f x + effSurvival f x = 1 := by
  rw [effCDF_def, effSurvival_def, ← Set.compl_Iic,
    integral_add_compl (measurableSet_Iic (a := x)) hf_int, hf_one]

/-- Under `AssMon f g`, `effCDF f y / f y + y - g y < 0` strictly to the left of `y_-`. -/
theorem assMon_lt_zero_of_lt_yMinus {f g : ℝ → ℝ} (hMon : AssMon f g) {y : ℝ}
    (hy : y < sInf {u : ℝ | effCDF f u / f u + u - g u = 0}) :
    effCDF f y / f y + y - g y < 0 := by
  have hBdd := bddBelow_roots_of_assMon hMon; rw [assMon_def, assMonLiteral_def] at hMon
  by_contra! hge; rcases eq_or_lt_of_le hge with h0 | hpos
  · exact hy.not_ge (csInf_le hBdd h0.symm)
  · obtain ⟨L, hL_neg, hL_lt⟩ := ((hMon.2.2.2.1.eventually
      (eventually_lt_atBot (0 : ℝ))).and (eventually_lt_atBot y)).exists
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hL_lt.le
      (hMon.1.2.2.2.2.2.1.1.continuousOn.mono fun _ hu ↦ hu.2.trans_lt hy) ⟨hL_neg.le, hpos.le⟩
    exact absurd (csInf_le hBdd hr0) (not_le.mpr (hr_mem.2.trans_lt hy))

/-- Under `AssMon f g`, `0 < -(effSurvival f y / f y) + y - g y` strictly right of `y_+`. -/
theorem assMon_pos_of_yPlus_lt {f g : ℝ → ℝ} (hMon : AssMon f g) {y : ℝ}
    (hy : sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0} < y) :
    0 < -(effSurvival f y / f y) + y - g y := by
  have hBdd := bddAbove_roots_of_assMon hMon; rw [assMon_def, assMonLiteral_def] at hMon
  by_contra! hle; rcases eq_or_lt_of_le hle with h0 | hneg
  · exact hy.not_ge (le_csSup hBdd h0)
  · obtain ⟨R, hR_pos, hR_gt⟩ := ((hMon.2.2.2.2.eventually
      (eventually_gt_atTop (0 : ℝ))).and (eventually_gt_atTop y)).exists
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hR_gt.le
      (hMon.1.2.2.2.2.2.2.1.continuousOn.mono fun _ hu ↦ hy.trans_le hu.1) ⟨hneg.le, hR_pos.le⟩
    exact absurd (le_csSup hBdd hr0) (not_le.mpr (hy.trans_le hr_mem.1))

/-- Under `AssMon f g`, `effCDF f · / f · + id - g` is strictly increasing on `(-∞, y_-]`. -/
theorem assMon_strictMonoOn_left {f g : ℝ → ℝ} (hMon : AssMon f g) :
    StrictMonoOn (fun y ↦ effCDF f y / f y + y - g y)
      (Set.Iic (sInf {u : ℝ | effCDF f u / f u + u - g u = 0})) := by
  have hMon0 := hMon; rw [assMon_def, assMonLiteral_def] at hMon0
  let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
  have hsm := strictMonoOn_of_deriv_pos (convex_Iio yMinus)
    hMon0.1.2.2.2.2.2.1.1.continuousOn (by rw [interior_Iio]; exact hMon0.1.2.2.2.2.2.1.2.1)
  intro a _ b hb hab
  rcases eq_or_lt_of_le hb with rfl | hb_lt
  · exact (assMon_lt_zero_of_lt_yMinus hMon hab).trans_le (hMon0.1.2.2.2.2.2.1.2.2 yMinus le_rfl)
  · exact hsm (hab.trans hb_lt) hb_lt hab

/-- Under `AssMon f g`, `-(effSurvival f · / f ·) + id - g` is strictly increasing on
`[y_+, ∞)`. -/
theorem assMon_strictMonoOn_right {f g : ℝ → ℝ} (hMon : AssMon f g) :
    StrictMonoOn (fun y ↦ -(effSurvival f y / f y) + y - g y)
      (Set.Ici (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0})) := by
  have hMon0 := hMon; rw [assMon_def, assMonLiteral_def] at hMon0
  let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
  have hsm := strictMonoOn_of_deriv_pos (convex_Ioi yPlus)
    hMon0.1.2.2.2.2.2.2.1.continuousOn (by rw [interior_Ioi]; exact hMon0.1.2.2.2.2.2.2.2.1)
  intro a ha b _ hab
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · exact (hMon0.1.2.2.2.2.2.2.2.2 yPlus le_rfl).trans_lt (assMon_pos_of_yPlus_lt hMon hab)
  · exact hsm ha_gt (ha_gt.trans hab) hab

private lemma continuous_effCDF_of_assMon {f g : ℝ → ℝ} (hMon : AssMon f g) :
    Continuous (effCDF f) := by
  rw [assMon_def, assMonLiteral_def] at hMon; rcases hMon.1 with ⟨_, hf_cont, hf_int, _⟩
  rw [show effCDF f = fun x ↦ effCDF f 0 + ∫ t in (0 : ℝ)..x, f t from funext fun x ↦ by
    rw [effCDF_def, effCDF_def]
    rcases le_total 0 x with hx | hx
    · rw [← Set.Iic_union_Ioc_eq_Iic hx, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
        intervalIntegral.integral_of_le hx]
    · have h0 := setIntegral_union (Set.Iic_disjoint_Ioc (a := x) (b := x) (c := 0) le_rfl)
        measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
      rw [Set.Iic_union_Ioc_eq_Iic hx] at h0
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]; linarith]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0)

/-- Under `AssMon` and continuity of `g`, `y_-` is a root of `effCDF f · / f · + id - g`. -/
theorem assMon_yMinus_eq_zero {f g : ℝ → ℝ} (hMon : AssMon f g) (hg : Continuous g) :
    let yMinus := sInf {y : ℝ | effCDF f y / f y + y - g y = 0};
    effCDF f yMinus / f yMinus + yMinus - g yMinus = 0 := by
  have hBdd := bddBelow_roots_of_assMon hMon; have hF_cont := continuous_effCDF_of_assMon hMon
  rw [assMon_def, assMonLiteral_def] at hMon
  exact (isClosed_eq (((hF_cont.div hMon.1.2.1 fun y ↦ (hMon.1.1 y).ne').add
    continuous_id).sub hg) continuous_const).csInf_mem hMon.2.1 hBdd

/-- Under `AssMon` and continuity of `g`, `y_+` is a root of
`-(effSurvival f · / f ·) + id - g`. -/
theorem assMon_yPlus_eq_zero {f g : ℝ → ℝ} (hMon : AssMon f g) (hg : Continuous g) :
    let yPlus := sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0};
    -(effSurvival f yPlus / f yPlus) + yPlus - g yPlus = 0 := by
  have hBdd := bddAbove_roots_of_assMon hMon; have hF_cont := continuous_effCDF_of_assMon hMon
  rw [assMon_def, assMonLiteral_def] at hMon
  have hsurv : Continuous (effSurvival f) :=
    (show effSurvival f = fun x ↦ 1 - effCDF f x from funext fun x ↦ by
      linarith [effCDF_add_effSurvival_eq_one_of_integrable hMon.1.2.2.1 hMon.1.2.2.2.1 x]) ▸
      continuous_const.sub hF_cont
  exact (isClosed_eq ((((hsurv.div hMon.1.2.1 fun y ↦ (hMon.1.1 y).ne').neg).add
    continuous_id).sub hg) continuous_const).csSup_mem hMon.2.2.1 hBdd

/-- Root separation `y_- < y_+` under `AssMon` (`July26.tex:740`). -/
theorem assMon_yMinus_lt_yPlus {f g : ℝ → ℝ} (hMon : AssMon f g) :
    sInf {y : ℝ | effCDF f y / f y + y - g y = 0} <
      sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0} := by
  have hBdd_M := bddBelow_roots_of_assMon hMon; have hBdd_P := bddAbove_roots_of_assMon hMon
  have hMon0 := hMon; rw [assMon_def, assMonLiteral_def] at hMon0
  rcases hMon0 with ⟨⟨hf_pos, _, hf_int, hf_one, _⟩, hM_ne, hP_ne, _⟩
  let φM : ℝ → ℝ := fun y ↦ effCDF f y / f y + y - g y
  let φP : ℝ → ℝ := fun y ↦ -(effSurvival f y / f y) + y - g y
  let yMinus := sInf {y : ℝ | φM y = 0}; let yPlus := sSup {y : ℝ | φP y = 0}
  have hdiff (y : ℝ) : φP y < φM y := by
    dsimp only [φM, φP]
    linarith [one_div_pos.mpr (hf_pos y),
      show effCDF f y / f y + y - g y - (-(effSurvival f y / f y) + y - g y) = 1 / f y by
        rw [show effCDF f y / f y + y - g y - (-(effSurvival f y / f y) + y - g y) =
          (effCDF f y + effSurvival f y) / f y by ring,
          effCDF_add_effSurvival_eq_one_of_integrable hf_int hf_one y]]
  by_contra! hle; change yPlus ≤ yMinus at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · let z := (yPlus + yMinus) / 2
    linarith [hdiff z, (assMon_pos_of_yPlus_lt hMon (by dsimp only [z]; linarith) : 0 < φP z),
      (assMon_lt_zero_of_lt_yMinus hMon (by dsimp only [z]; linarith) : φM z < 0)]
  · obtain ⟨r, hr⟩ := hM_ne; obtain ⟨s, hs⟩ := hP_ne
    have hr_le : r ≤ yPlus := by
      by_contra! hr_gt; change φM r = 0 at hr
      linarith [hdiff r, (assMon_pos_of_yPlus_lt hMon hr_gt : 0 < φP r)]
    have hs_ge : yMinus ≤ s := by
      by_contra! hs_lt; change φP s = 0 at hs
      linarith [hdiff s, (assMon_lt_zero_of_lt_yMinus hMon hs_lt : φM s < 0)]
    change φM r = 0 at hr; change φP s = 0 at hs
    rw [le_antisymm (hr_le.trans heq.le) (csInf_le hBdd_M hr)] at hr
    rw [le_antisymm ((le_csSup hBdd_P hs).trans heq.le) hs_ge] at hs
    linarith [hdiff yMinus]

end AssumptionBridges

end Papers.arxiv_2107_12094
