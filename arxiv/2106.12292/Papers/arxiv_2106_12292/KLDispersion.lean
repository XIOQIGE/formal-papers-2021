module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Buono, Camilla Calì, and Maria
   Longobardi, "Dispersion indices based on Kerridge inaccuracy and Kullback-Leibler divergence",
   arXiv:2106.12292 (v2), https://arxiv.org/abs/2106.12292. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Varentropy
public import Papers.arxiv_2106_12292.Defs
public import TauCeti.Probability.Distributions.BetaBinomial.Basic

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Kullback–Leibler Dispersion Index and Mean-Variance Model Selection

Properties, characterizations, counterexamples, and statistical model-selection applications of
the Kullback–Leibler dispersion index `klDispersion` (`VarK(f : g)`) and its discrete counterpart
`relVarentropy` (`VarK(P : Q)`), formalizing Sections 3 and 4 of Francesco Buono, Camilla Calì,
and Maria Longobardi, *Dispersion indices based on Kerridge inaccuracy and Kullback-Leibler
divergence* (`arXiv:2106.12292v2`).

## Main declarations

- **Covariance decomposition and positive-definiteness of `klDispersion`**:
  `klDispersion_eq_diffVarentropy_add_varInaccuracy_sub_two_cov_densityMeasure`,
  `Papers.arxiv_2106_12292.klDispersion_eq_diffVarentropy_add_varInaccuracy_sub_two_cov`,
  `Papers.arxiv_2106_12292.klDispersion_eq_zero_iff_ae_eq`,
  `Papers.arxiv_2106_12292.klDispersion_eq_zero_iff_densityMeasure_eq`,
  `Papers.arxiv_2106_12292.klDispersion_eq_zero_iff_map_eq`,
  `Papers.arxiv_2106_12292.klDispersion_decomposition_exponentialPDFReal_one_two`,
  `Papers.arxiv_2106_12292.expMeasure_one_ne_two`.
- **Power-distribution closed form and non-metric counterexamples**:
  `Papers.arxiv_2106_12292.map_exp_neg_expMeasure`,
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal`,
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal_half_three`,
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal_half_two`,
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal_two_three`,
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal_not_symm`,
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal_triangle_counterexample`.
- **Mean-variance standardized threshold selection criterion and discrete `VarK`**:
  `Papers.arxiv_2106_12292.klStandardizedScore`, `Papers.arxiv_2106_12292.klPreferByThreshold`,
  `Papers.arxiv_2106_12292.discreteKLPreferByThreshold`,
  `Papers.arxiv_2106_12292.klPreferByThreshold_iff_of_klDensity_eq`,
  `Papers.arxiv_2106_12292.klPreferByThreshold_iff_of_klDispersion_eq`,
  `Papers.arxiv_2106_12292.not_klPreferByThreshold_of_klDispersion_eq_of_le`,
  `Papers.arxiv_2106_12292.not_klPreferByThreshold_of_le`,
  `Papers.arxiv_2106_12292.klPreferByThreshold_of_le_of_lt`,
  `Papers.arxiv_2106_12292.klPreferByThreshold_two_mul_iff_div_lt`,
  `Papers.arxiv_2106_12292.klPreferByThreshold_two_mul_iff`,
  `Papers.arxiv_2106_12292.toReal_klDiv_eq_sum_log_div`,
  `Papers.arxiv_2106_12292.relVarentropy_eq_sum_log_sq_sub_klDiv_sq`,
  `Papers.arxiv_2106_12292.relVarentropy_eq_variance_llr`.
- **Logarithmic Taylor bounds and model-selection applications**:
  `Papers.arxiv_2106_12292.two_mul_sum_le_log_one_add_div_one_sub`,
  `Papers.arxiv_2106_12292.log_one_add_div_one_sub_le_two_mul_sum_add`,
  `Papers.arxiv_2106_12292.coinDataPMF`, `Papers.arxiv_2106_12292.coinBinomialPMF`,
  `Papers.arxiv_2106_12292.coinBetaBinomialPMF`,
  `Papers.arxiv_2106_12292.coinBinomialPMF_measureReal_singleton_eq_binomial`,
  `Papers.arxiv_2106_12292.coinBetaBinomialPMF_measureReal_singleton_eq_betaBinomialMeasure`,
  the six 4-decimal rounding bounds `abs_klDiv_coinDataPMF_*_sub_lt` and
  `abs_relVarentropy_coinDataPMF_*_sub_lt`,
  `Papers.arxiv_2106_12292.klDiv_coinDataPMF_strictMono`,
  `Papers.arxiv_2106_12292.relVarentropy_coinDataPMF_strictMono`,
  `Papers.arxiv_2106_12292.discreteKLPreferByThreshold_coinDataPMF`,
  `Papers.arxiv_2106_12292.coinData_binomial_mle_le`,
  `Papers.arxiv_2106_12292.coinData_binomial_mle_eq_iff`, and the Weibull and log-normal
  candidate density and selection-inequality verifications.

## Source correspondence

In `Variance210915.tex` (`arXiv:2106.12292v2`):
- Section 3, Proposition 3.1 (`\label{rel2}`, lines 431–450):
  `klDispersion_eq_diffVarentropy_add_varInaccuracy_sub_two_cov_densityMeasure`,
  `Papers.arxiv_2106_12292.klDispersion_eq_diffVarentropy_add_varInaccuracy_sub_two_cov`,
  `Papers.arxiv_2106_12292.klDispersion_decomposition_exponentialPDFReal_one_two`.
- Section 3, Proposition 3.2 (`\label{propdiv}`, lines 452–464):
  `Papers.arxiv_2106_12292.klDispersion_eq_zero_iff_ae_eq`,
  `Papers.arxiv_2106_12292.klDispersion_eq_zero_iff_densityMeasure_eq`,
  `Papers.arxiv_2106_12292.klDispersion_eq_zero_iff_map_eq`,
  `Papers.arxiv_2106_12292.expMeasure_one_ne_two`.
- Section 3, Remark 3 (lines 466–478):
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal`,
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal_half_three`,
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal_half_two`,
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal_two_three`,
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal_not_symm`,
  `Papers.arxiv_2106_12292.klDispersion_powerPDFReal_triangle_counterexample`.
- Section 4, Equation `(4.1)` (`\label{crit0}`, line 488), Remark 4 (lines 507–509), and adaptive
  threshold Equation `(4.2)` (`\label{crit}`, lines 511–520):
  `Papers.arxiv_2106_12292.klStandardizedScore`, `Papers.arxiv_2106_12292.klPreferByThreshold`,
  `Papers.arxiv_2106_12292.discreteKLPreferByThreshold`,
  `Papers.arxiv_2106_12292.klStandardizedScore_lt_iff_of_left_eq`,
  `Papers.arxiv_2106_12292.klStandardizedScore_lt_iff_of_right_eq`,
  `Papers.arxiv_2106_12292.klStandardizedScore_le_of_le`,
  `Papers.arxiv_2106_12292.klStandardizedScore_lt_of_le_of_lt`,
  `Papers.arxiv_2106_12292.klStandardizedScore_two_mul_lt_iff`,
  `Papers.arxiv_2106_12292.klPreferByThreshold_iff_of_klDensity_eq`,
  `Papers.arxiv_2106_12292.klPreferByThreshold_iff_of_klDispersion_eq`,
  `Papers.arxiv_2106_12292.not_klPreferByThreshold_of_klDispersion_eq_of_le`,
  `Papers.arxiv_2106_12292.not_klPreferByThreshold_of_le`,
  `Papers.arxiv_2106_12292.klPreferByThreshold_of_le_of_lt`,
  `Papers.arxiv_2106_12292.klPreferByThreshold_two_mul_iff_div_lt`,
  `Papers.arxiv_2106_12292.klPreferByThreshold_two_mul_iff`.
- Section 4, Remark 5 (`\label{discreteKL}`, lines 522–534):
  `Papers.arxiv_2106_12292.toReal_klDiv_eq_sum_log_div`,
  `Papers.arxiv_2106_12292.relVarentropy_eq_sum_log_sq_sub_klDiv_sq`,
  `Papers.arxiv_2106_12292.relVarentropy_eq_variance_llr`.
- Section 4, Example 4.1 (`\label{exmon}`, Tables `\label{tab1}` and `\label{tab2}`,
  lines 539–578): `Papers.arxiv_2106_12292.coinDataPMF`,
  `Papers.arxiv_2106_12292.coinBinomialPMF`,
  `Papers.arxiv_2106_12292.coinBetaBinomialPMF`,
  `Papers.arxiv_2106_12292.coinBinomialPMF_measureReal_singleton_eq_binomial`,
  `Papers.arxiv_2106_12292.coinBetaBinomialPMF_measureReal_singleton_eq_betaBinomialMeasure`,
  `Papers.arxiv_2106_12292.abs_klDiv_coinDataPMF_coinBinomialPMF_sub_lt`,
  `Papers.arxiv_2106_12292.abs_relVarentropy_coinDataPMF_coinBinomialPMF_sub_lt`,
  `Papers.arxiv_2106_12292.abs_klDiv_coinDataPMF_coinBetaBinomialPMF_sub_lt`,
  `Papers.arxiv_2106_12292.abs_relVarentropy_coinDataPMF_coinBetaBinomialPMF_sub_lt`,
  `Papers.arxiv_2106_12292.abs_klDiv_coinDataPMF_uniformFintype_sub_lt`,
  `Papers.arxiv_2106_12292.abs_relVarentropy_coinDataPMF_uniformFintype_sub_lt`,
  `Papers.arxiv_2106_12292.klDiv_coinDataPMF_strictMono`,
  `Papers.arxiv_2106_12292.relVarentropy_coinDataPMF_strictMono`,
  `Papers.arxiv_2106_12292.discreteKLPreferByThreshold_coinDataPMF`,
  `Papers.arxiv_2106_12292.coinData_binomial_mle_le`,
  `Papers.arxiv_2106_12292.coinData_binomial_mle_eq_iff`.
- Section 4, Example 4.2 (`\label{ess}`, lines 580–603):
  `Papers.arxiv_2106_12292.isSupportedPDF_weibull2PDFReal_failure_mle`,
  `Papers.arxiv_2106_12292.isSupportedPDF_weibull2PDFReal_failure_alt`,
  `Papers.arxiv_2106_12292.klStandardizedScore_failure_weibull_lt`.
- Section 4, Example 4.3 (`\label{exfin}`, lines 605–630):
  `Papers.arxiv_2106_12292.isSupportedPDF_weibull2PDFReal_crab`,
  `Papers.arxiv_2106_12292.isSupportedPDF_logNormalPDFReal_crab`,
  `Papers.arxiv_2106_12292.crab_logNormal_kl_lt_adaptive_bound`,
  `Papers.arxiv_2106_12292.klStandardizedScore_crab_weibull_lt_logNormal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_12292

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

open InformationTheory

/-! ### 1. Decomposition of `klDispersion` into varentropy, varinaccuracy, and covariance -/

/-- Density-measure decomposition of `klDispersion`: for supported probability densities `f` and
`g` on a common support `S` with square-integrable `log f` and `log g` under `densityMeasure f`,
`VarK(f : g) = VarH(f) + VarI(f; g) - 2 cov_f(log f, log g)`. -/
theorem klDispersion_eq_diffVarentropy_add_varInaccuracy_sub_two_cov_densityMeasure
    {f g : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hLp_f : MemLp (fun x ↦ Real.log (f x)) 2 (densityMeasure f))
    (hLp_g : MemLp (fun x ↦ Real.log (g x)) 2 (densityMeasure f)) :
    klDispersion f g = diffVarentropy f + varInaccuracy f g -
      2 * cov[fun x ↦ Real.log (f x), fun x ↦ Real.log (g x); densityMeasure f] := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  rw [klDispersion_def, variance_congr (log_div_ae_eq_sub_densityMeasure hf hg),
    variance_fun_sub hLp_f hLp_g, diffVarentropy_eq_variance_log, varInaccuracy_eq_variance_log]
  ring

/-- Random-variable decomposition of `klDispersion`: if `X` has law `densityMeasure f` on `(Ω, P)`
for supported probability densities `f` and `g` on a common support `S`, and `log f(X)` and
`log g(X)` belong to `L²(P)`, then
`VarK(f : g) = VarH(f) + VarI(f; g) - 2 cov_P(log f(X), log g(X))`. -/
theorem klDispersion_eq_diffVarentropy_add_varInaccuracy_sub_two_cov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {f g : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P)
    (hLp_f : MemLp (fun ω ↦ Real.log (f (X ω))) 2 P)
    (hLp_g : MemLp (fun ω ↦ Real.log (g (X ω))) 2 P) :
    klDispersion f g = diffVarentropy f + varInaccuracy f g -
      2 * cov[fun ω ↦ Real.log (f (X ω)), fun ω ↦ Real.log (g (X ω)); P] := by
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ hf.isProbabilityDensity.nonneg
  have hLp_f_dm : MemLp (fun x ↦ Real.log (f x)) 2 (densityMeasure f) :=
    (memLp_two_densityMeasure_iff hf.aemeasurable hf_nn hf.aemeasurable.log).mpr
      ((memLp_two_comp_of_hasLaw_densityMeasure hf.aemeasurable hf_nn
        hf.aemeasurable.log hX).mp hLp_f)
  have hLp_g_dm : MemLp (fun x ↦ Real.log (g x)) 2 (densityMeasure f) :=
    (memLp_two_densityMeasure_iff hf.aemeasurable hf_nn hg.aemeasurable.log).mpr
      ((memLp_two_comp_of_hasLaw_densityMeasure hf.aemeasurable hf_nn
        hg.aemeasurable.log hX).mp hLp_g)
  rw [covariance_comp_eq_covariance_densityMeasure hf.aemeasurable.log hg.aemeasurable.log hX]
  exact klDispersion_eq_diffVarentropy_add_varInaccuracy_sub_two_cov_densityMeasure
    hf hg hLp_f_dm hLp_g_dm

/-! ### 2. Positive-definiteness of `klDispersion` -/

/-- Almost-everywhere characterization of vanishing `klDispersion`: for supported probability
densities `f` and `g` on a common support `S` with `log (f / g) ∈ L²(densityMeasure f)`,
`klDispersion f g = 0` if and only if `f =ᵐ[volume] g`. -/
theorem klDispersion_eq_zero_iff_ae_eq {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hLp : MemLp (fun x ↦ Real.log (f x / g x)) 2 (densityMeasure f)) :
    klDispersion f g = 0 ↔ f =ᵐ[volume] g := by
  refine ⟨fun hzero ↦ ?_, fun heq ↦ ?_⟩
  · let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
    rw [klDispersion_def] at hzero
    set c : ℝ := ∫ x, Real.log (f x / g x) ∂densityMeasure f
    have hae_S : ∀ᵐ x ∂volume.restrict S, Real.log (f x / g x) = c :=
      hf.ae_densityMeasure_iff.mp (ae_eq_integral_of_variance_eq_zero hLp hzero)
    have hae_imp : ∀ᵐ x ∂volume, x ∈ S → Real.log (f x / g x) = c :=
      (ae_restrict_iff' hf.measurableSet).mp hae_S
    have hscale : f =ᵐ[volume] fun x ↦ Real.exp c * g x := by
      filter_upwards [hae_imp, hf.ae_mem_iff_pos, hg.ae_mem_iff_pos,
        hf.ae_eq_zero_of_notMem, hg.ae_eq_zero_of_notMem]
        with x hlog hfx_pos hgx_pos hfx0 hgx0
      by_cases hxS : x ∈ S
      · have hpos_f : 0 < f x := hfx_pos.mp hxS
        have hpos_g : 0 < g x := hgx_pos.mp hxS
        have hexp : f x / g x = Real.exp c := by
          rw [← hlog hxS, Real.exp_log (div_pos hpos_f hpos_g)]
        exact (div_eq_iff hpos_g.ne').mp hexp
      · simp [hfx0 hxS, hgx0 hxS]
    have hint_eq : ∫ x, f x = ∫ x, Real.exp c * g x := integral_congr_ae hscale
    rw [hf.isProbabilityDensity.integral_eq_one, integral_const_mul,
      hg.isProbabilityDensity.integral_eq_one, mul_one] at hint_eq
    filter_upwards [hscale] with x hx
    rw [hx, ← hint_eq, one_mul]
  · rw [klDispersion_congr_ae hf Filter.EventuallyEq.rfl (ae_restrict_of_ae heq.symm),
      klDispersion_self]

/-- Measure-level characterization of vanishing `klDispersion`: for supported probability densities
`f` and `g` on a common support `S` with `log (f / g) ∈ L²(densityMeasure f)`,
`klDispersion f g = 0` if and only if `densityMeasure f = densityMeasure g`. -/
theorem klDispersion_eq_zero_iff_densityMeasure_eq {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hLp : MemLp (fun x ↦ Real.log (f x / g x)) 2 (densityMeasure f)) :
    klDispersion f g = 0 ↔ densityMeasure f = densityMeasure g := by
  rw [klDispersion_eq_zero_iff_ae_eq hf hg hLp,
    densityMeasure_eq_iff_ae_eq hf.aemeasurable hg.aemeasurable
      (ae_of_all _ hf.isProbabilityDensity.nonneg) (ae_of_all _ hg.isProbabilityDensity.nonneg)]

/-- Random-variable characterization of vanishing `klDispersion`: if `X` has law `densityMeasure f`
on `(Ω₁, P₁)` and `Y` has law `densityMeasure g` on `(Ω₂, P₂)` for supported probability densities
`f` and `g` on a common support `S` with `log (f(X) / g(X)) ∈ L²(P₁)`, then `klDispersion f g = 0`
if and only if `X` and `Y` are identically distributed (`P₁.map X = P₂.map Y`). -/
theorem klDispersion_eq_zero_iff_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P₁) (hY : HasLaw Y (densityMeasure g) P₂)
    (hLp : MemLp (fun ω ↦ Real.log (f (X ω) / g (X ω))) 2 P₁) :
    klDispersion f g = 0 ↔ P₁.map X = P₂.map Y := by
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ hf.isProbabilityDensity.nonneg
  have hLp_dm : MemLp (fun x ↦ Real.log (f x / g x)) 2 (densityMeasure f) :=
    (memLp_two_densityMeasure_iff hf.aemeasurable hf_nn (hf.aemeasurable.div hg.aemeasurable).log
      ).mpr ((memLp_two_comp_of_hasLaw_densityMeasure hf.aemeasurable hf_nn
        (hf.aemeasurable.div hg.aemeasurable).log hX).mp hLp)
  rw [klDispersion_eq_zero_iff_densityMeasure_eq hf hg hLp_dm, hX.map_eq, hY.map_eq]

private lemma exponentialPDFReal_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  have h : ENNReal.ofReal (exponentialPDFReal r x) =
      ENNReal.ofReal (r * Real.exp (-(r * x))) :=
    exponentialPDF_of_nonneg hx
  simpa [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr x),
    ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_nonneg _))] using
    congrArg ENNReal.toReal h

private lemma log_div_exponentialPDFReal_one_two_ae_eq :
    (fun x ↦ Real.log (exponentialPDFReal 1 x / exponentialPDFReal 2 x)) =ᵐ[expMeasure 1]
      fun x ↦ -Real.log 2 + x := by
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
  rw [exponentialPDFReal_of_nonneg one_pos hx.le,
    exponentialPDFReal_of_nonneg two_pos hx.le,
    Real.log_div (mul_pos one_pos (Real.exp_pos _)).ne'
      (mul_pos two_pos (Real.exp_pos _)).ne',
    Real.log_mul one_pos.ne' (Real.exp_ne_zero _),
    Real.log_mul two_ne_zero (Real.exp_ne_zero _),
    Real.log_one, Real.log_exp, Real.log_exp]
  ring

private lemma hasLaw_id_exponentialPDFReal (r : ℝ) :
    HasLaw id (densityMeasure (exponentialPDFReal r)) (expMeasure r) := by
  simp [densityMeasure_exponentialPDFReal]

private lemma memLp_log_div_exponentialPDFReal_one_two :
    MemLp (fun x ↦ Real.log (exponentialPDFReal 1 x / exponentialPDFReal 2 x)) 2
      (expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hid : MemLp id 2 (expMeasure 1) := TauCeti.Probability.memLp_id_expMeasure one_pos
  exact ((memLp_const (-Real.log 2)).add hid).ae_eq
    log_div_exponentialPDFReal_one_two_ae_eq.symm

/-- Non-vacuity witness for Proposition 3.1 on `Exp(1)` and `Exp(2)`: instantiates
`klDispersion_eq_diffVarentropy_add_varInaccuracy_sub_two_cov` and evaluates
`klDispersion (exponentialPDFReal 1) (exponentialPDFReal 2) = 1`. -/
theorem klDispersion_decomposition_exponentialPDFReal_one_two :
    klDispersion (exponentialPDFReal 1) (exponentialPDFReal 2) =
      diffVarentropy (exponentialPDFReal 1) +
        varInaccuracy (exponentialPDFReal 1) (exponentialPDFReal 2) -
        2 * cov[fun x ↦ Real.log (exponentialPDFReal 1 x),
          fun x ↦ Real.log (exponentialPDFReal 2 x); expMeasure 1] ∧
      klDispersion (exponentialPDFReal 1) (exponentialPDFReal 2) = 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hf : IsSupportedPDF (exponentialPDFReal 1) (Set.Ioi 0) :=
    isSupportedPDF_exponentialPDFReal one_pos
  have hg : IsSupportedPDF (exponentialPDFReal 2) (Set.Ioi 0) :=
    isSupportedPDF_exponentialPDFReal two_pos
  have hae1 : (fun x ↦ Real.log (exponentialPDFReal 1 x)) =ᵐ[expMeasure 1] fun x ↦ -x := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    rw [exponentialPDFReal_of_nonneg one_pos hx.le, one_mul, one_mul, Real.log_exp]
  have hae2 : (fun x ↦ Real.log (exponentialPDFReal 2 x)) =ᵐ[expMeasure 1]
      fun x ↦ Real.log 2 - 2 * x := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    rw [exponentialPDFReal_of_nonneg two_pos hx.le,
      Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp, sub_eq_add_neg]
  have hid : MemLp id 2 (expMeasure 1) := TauCeti.Probability.memLp_id_expMeasure one_pos
  have hLp1 : MemLp (fun x ↦ Real.log (exponentialPDFReal 1 x)) 2 (expMeasure 1) :=
    hid.neg.ae_eq hae1.symm
  have hLp2 : MemLp (fun x ↦ Real.log (exponentialPDFReal 2 x)) 2 (expMeasure 1) :=
    ((memLp_const (Real.log 2)).sub (hid.const_mul 2)).ae_eq hae2.symm
  have hdecomp :
      klDispersion (exponentialPDFReal 1) (exponentialPDFReal 2) =
        diffVarentropy (exponentialPDFReal 1) +
          varInaccuracy (exponentialPDFReal 1) (exponentialPDFReal 2) -
          2 * cov[fun x ↦ Real.log (exponentialPDFReal 1 x),
            fun x ↦ Real.log (exponentialPDFReal 2 x); expMeasure 1] :=
    klDispersion_eq_diffVarentropy_add_varInaccuracy_sub_two_cov
      hf hg (hasLaw_id_exponentialPDFReal 1) hLp1 hLp2
  have hval : klDispersion (exponentialPDFReal 1) (exponentialPDFReal 2) = 1 := by
    rw [klDispersion_def, densityMeasure_exponentialPDFReal,
      variance_congr log_div_exponentialPDFReal_one_two_ae_eq,
      variance_const_add (by fun_prop) (-Real.log 2),
      show (fun x : ℝ ↦ x) = id from rfl,
      TauCeti.Probability.variance_id_expMeasure one_pos]
    norm_num
  exact ⟨hdecomp, hval⟩

/-- Non-vacuity witness for Proposition 3.2 (`klDispersion_eq_zero_iff_map_eq`): since
`klDispersion (exponentialPDFReal 1) (exponentialPDFReal 2) = 1 ≠ 0`, `expMeasure 1` and
`expMeasure 2` are distinct probability measures. -/
theorem expMeasure_one_ne_two : expMeasure 1 ≠ expMeasure 2 := by
  intro hmap
  have hzero : klDispersion (exponentialPDFReal 1) (exponentialPDFReal 2) = 0 :=
    (klDispersion_eq_zero_iff_map_eq (isSupportedPDF_exponentialPDFReal one_pos)
      (isSupportedPDF_exponentialPDFReal two_pos) (hasLaw_id_exponentialPDFReal 1)
      (hasLaw_id_exponentialPDFReal 2) memLp_log_div_exponentialPDFReal_one_two).mpr
      (by simpa using hmap)
  linarith [klDispersion_decomposition_exponentialPDFReal_one_two.2]

/-! ### 3. Power-distribution closed form, non-symmetry, and failure of triangle inequality -/

/-- Pushing `expMeasure α` forward along `t ↦ exp (-t)` for `α > 0` yields the power-distribution
measure `densityMeasure (powerPDFReal α)` on `(0, 1)`. -/
theorem map_exp_neg_expMeasure {α : ℝ} (hα : 0 < α) :
    (expMeasure α).map (fun t ↦ Real.exp (-t)) = densityMeasure (powerPDFReal α) := by
  have himage : (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    · intro hy
      refine ⟨-Real.log y, neg_pos.mpr (Real.log_neg hy.1 hy.2), ?_⟩
      dsimp only
      rw [neg_neg, Real.exp_log hy.1]
  have hinj : InjOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
    fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) (Set.Ioi 0) t := fun t _ ↦ by
    simpa using ((hasDerivAt_id t).neg.exp).hasDerivWithinAt
  have hweight : exponentialPDF α =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t ↦ ENNReal.ofReal |-Real.exp (-t)| *
        ENNReal.ofReal (powerPDFReal α (Real.exp (-t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hmem : Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    rw [exponentialPDF_of_nonneg (le_of_lt ht), abs_neg, abs_of_pos (Real.exp_pos (-t)),
      powerPDFReal_of_mem hmem,
      ← ENNReal.ofReal_mul (Real.exp_pos (-t)).le,
      ← Real.exp_mul (-t) (α - 1)]
    congr 1
    calc α * Real.exp (-(α * t))
        = α * (Real.exp (-t) * Real.exp (-t * (α - 1))) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (-t) * (α * Real.exp (-t * (α - 1))) := by ring
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
    withDensity_congr_ae hweight,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
      (f := fun y ↦ ENNReal.ofReal (powerPDFReal α y)) measurableSet_Ioi hderiv hinj,
    himage, (isSupportedPDF_powerPDFReal hα).densityMeasure_eq_restrict_withDensity]

private lemma variance_log_powerPDFReal {α : ℝ} (hα : 0 < α) :
    Var[Real.log; densityMeasure (powerPDFReal α)] = (α ^ 2)⁻¹ := by
  have hmap : (densityMeasure (powerPDFReal α)).map (fun x ↦ -Real.log x) = expMeasure α := by
    rw [← map_exp_neg_expMeasure hα, Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun x : ℝ ↦ -Real.log x) ∘ fun t : ℝ ↦ Real.exp (-t)) = id := by
      ext t; simp [Real.log_exp]
    rw [hid, Measure.map_id]
  have hvar : Var[fun x ↦ -Real.log x; densityMeasure (powerPDFReal α)] = (α ^ 2)⁻¹ := by
    calc Var[fun x ↦ -Real.log x; densityMeasure (powerPDFReal α)]
        = Var[id ∘ fun x ↦ -Real.log x; densityMeasure (powerPDFReal α)] := rfl
      _ = Var[id; (densityMeasure (powerPDFReal α)).map (fun x ↦ -Real.log x)] :=
          (variance_map aemeasurable_id (by fun_prop)).symm
      _ = Var[id; expMeasure α] := by rw [hmap]
      _ = (α ^ 2)⁻¹ := TauCeti.Probability.variance_id_expMeasure hα
  simpa [variance_fun_neg] using hvar

/-- Exact closed-form Kullback–Leibler dispersion index between two power distributions on `(0, 1)`
with positive shape parameters `α > 0` and `β > 0`:
`klDispersion (powerPDFReal α) (powerPDFReal β) = ((α - β) / α) ^ 2`. -/
theorem klDispersion_powerPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    klDispersion (powerPDFReal α) (powerPDFReal β) = ((α - β) / α) ^ 2 := by
  let _ : IsProbabilityMeasure (densityMeasure (powerPDFReal α)) :=
    (isSupportedPDF_powerPDFReal hα).isProbabilityMeasure_densityMeasure
  have hae : (fun x ↦ Real.log (powerPDFReal α x / powerPDFReal β x)) =ᵐ[
      densityMeasure (powerPDFReal α)]
      fun x ↦ Real.log (α / β) + (α - β) * Real.log x := by
    filter_upwards [(isSupportedPDF_powerPDFReal hα).ae_mem_densityMeasure] with x hx
    have hpowα : 0 < x ^ (α - 1) := Real.rpow_pos_of_pos hx.1 (α - 1)
    have hpowβ : 0 < x ^ (β - 1) := Real.rpow_pos_of_pos hx.1 (β - 1)
    rw [powerPDFReal_of_mem hx, powerPDFReal_of_mem hx,
      Real.log_div (mul_pos hα hpowα).ne' (mul_pos hβ hpowβ).ne',
      Real.log_mul hα.ne' hpowα.ne', Real.log_mul hβ.ne' hpowβ.ne',
      Real.log_rpow hx.1, Real.log_rpow hx.1, Real.log_div hα.ne' hβ.ne']
    ring
  rw [klDispersion_def, variance_congr hae,
    variance_const_add (by fun_prop) (Real.log (α / β)),
    variance_const_mul (α - β) Real.log _, variance_log_powerPDFReal hα, div_pow, div_eq_mul_inv]

/-- Evaluation `klDispersion (powerPDFReal (1 / 2)) (powerPDFReal 3) = 25`. -/
theorem klDispersion_powerPDFReal_half_three :
    klDispersion (powerPDFReal (1 / 2)) (powerPDFReal 3) = 25 := by
  rw [klDispersion_powerPDFReal (by norm_num) (by norm_num)]
  norm_num

/-- Evaluation `klDispersion (powerPDFReal (1 / 2)) (powerPDFReal 2) = 9`. -/
theorem klDispersion_powerPDFReal_half_two :
    klDispersion (powerPDFReal (1 / 2)) (powerPDFReal 2) = 9 := by
  rw [klDispersion_powerPDFReal (by norm_num) (by norm_num)]
  norm_num

/-- Evaluation `klDispersion (powerPDFReal 2) (powerPDFReal 3) = 1 / 4`. -/
theorem klDispersion_powerPDFReal_two_three :
    klDispersion (powerPDFReal 2) (powerPDFReal 3) = 1 / 4 := by
  rw [klDispersion_powerPDFReal (by norm_num) (by norm_num)]
  norm_num

/-- Asymmetry of `klDispersion` on power distributions:
`klDispersion (powerPDFReal (1 / 2)) (powerPDFReal 3) ≠
  klDispersion (powerPDFReal 3) (powerPDFReal (1 / 2))`. -/
theorem klDispersion_powerPDFReal_not_symm :
    klDispersion (powerPDFReal (1 / 2)) (powerPDFReal 3) ≠
      klDispersion (powerPDFReal 3) (powerPDFReal (1 / 2)) := by
  rw [klDispersion_powerPDFReal_half_three,
    klDispersion_powerPDFReal (by norm_num) (by norm_num)]
  norm_num

/-- Counterexample to the triangle inequality for `klDispersion` on power distributions with
parameters `1 / 2`, `2`, and `3`:
`VarK(f : h) + VarK(h : g) = 9 + 1 / 4 < 25 = VarK(f : g)`. -/
theorem klDispersion_powerPDFReal_triangle_counterexample :
    klDispersion (powerPDFReal (1 / 2)) (powerPDFReal 2) +
      klDispersion (powerPDFReal 2) (powerPDFReal 3) <
      klDispersion (powerPDFReal (1 / 2)) (powerPDFReal 3) := by
  rw [klDispersion_powerPDFReal_half_two, klDispersion_powerPDFReal_two_three,
    klDispersion_powerPDFReal_half_three]
  norm_num

/-! ### 4. Mean-variance standardized threshold selection criterion and discrete `VarK` -/

/-- Standardized mean-variance threshold score `(r - K) / √V` associated with an upper divergence
threshold `r`, Kullback–Leibler divergence `K`, and dispersion index `V`. -/
def klStandardizedScore (r K V : ℝ) : ℝ :=
  (r - K) / Real.sqrt V

/-- Definitional unfolding of `klStandardizedScore` as a three-argument function. -/
theorem klStandardizedScore_def :
    klStandardizedScore = fun r K V ↦ (r - K) / Real.sqrt V := by rfl

/-- Pointwise evaluation of `klStandardizedScore`. -/
@[simp, grind =]
theorem klStandardizedScore_apply (r K V : ℝ) :
    klStandardizedScore r K V = (r - K) / Real.sqrt V := by rfl

/-- Continuous threshold preference relation: given reference density `f` and threshold `r`,
candidate density `g₂` is preferred over `g₁` when `g₂` achieves a strictly larger standardized
score `(r - K(f : g)) / √VarK(f : g)` than `g₁`. -/
def klPreferByThreshold (r : ℝ) (f g₁ g₂ : ℝ → ℝ) : Prop :=
  klStandardizedScore r (klDensity f g₁) (klDispersion f g₁) <
    klStandardizedScore r (klDensity f g₂) (klDispersion f g₂)

/-- Definitional unfolding of `klPreferByThreshold`. -/
theorem klPreferByThreshold_def (r : ℝ) (f g₁ g₂ : ℝ → ℝ) :
    klPreferByThreshold r f g₁ g₂ ↔
      klStandardizedScore r (klDensity f g₁) (klDispersion f g₁) <
        klStandardizedScore r (klDensity f g₂) (klDispersion f g₂) := by rfl

/-- Characterization of `klPreferByThreshold`. -/
@[simp, grind =]
theorem klPreferByThreshold_iff {r : ℝ} {f g₁ g₂ : ℝ → ℝ} :
    klPreferByThreshold r f g₁ g₂ ↔
      klStandardizedScore r (klDensity f g₁) (klDispersion f g₁) <
        klStandardizedScore r (klDensity f g₂) (klDispersion f g₂) := by rfl

/-- Discrete measure-level threshold preference relation: given data law `P` and threshold `r`,
candidate law `Q₂` is preferred over `Q₁` when `(r - K(P : Q₁)) / √VarK(P : Q₁) <
(r - K(P : Q₂)) / √VarK(P : Q₂)`. -/
def discreteKLPreferByThreshold {α : Type*} [MeasurableSpace α] (r : ℝ)
    (P Q₁ Q₂ : Measure α) : Prop :=
  klStandardizedScore r (klDiv P Q₁).toReal (relVarentropy P Q₁) <
    klStandardizedScore r (klDiv P Q₂).toReal (relVarentropy P Q₂)

/-- Definitional unfolding of `discreteKLPreferByThreshold`. -/
theorem discreteKLPreferByThreshold_def {α : Type*} [MeasurableSpace α] (r : ℝ)
    (P Q₁ Q₂ : Measure α) :
    discreteKLPreferByThreshold r P Q₁ Q₂ ↔
      klStandardizedScore r (klDiv P Q₁).toReal (relVarentropy P Q₁) <
        klStandardizedScore r (klDiv P Q₂).toReal (relVarentropy P Q₂) := by rfl

/-- Characterization of `discreteKLPreferByThreshold`. -/
@[simp, grind =]
theorem discreteKLPreferByThreshold_iff {α : Type*} [MeasurableSpace α] {r : ℝ}
    {P Q₁ Q₂ : Measure α} :
    discreteKLPreferByThreshold r P Q₁ Q₂ ↔
      klStandardizedScore r (klDiv P Q₁).toReal (relVarentropy P Q₁) <
        klStandardizedScore r (klDiv P Q₂).toReal (relVarentropy P Q₂) := by rfl

/-- At equal divergence `K₁ = K₂ < r` and positive dispersions `V₁, V₂ > 0`, the standardized
score strictly increases if and only if the dispersion strictly decreases (`V₂ < V₁`). -/
theorem klStandardizedScore_lt_iff_of_left_eq {r K₁ K₂ V₁ V₂ : ℝ}
    (hK : K₁ = K₂) (hr : K₂ < r) (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) :
    klStandardizedScore r K₁ V₁ < klStandardizedScore r K₂ V₂ ↔ V₂ < V₁ := by
  rw [klStandardizedScore_apply, klStandardizedScore_apply, hK,
    div_lt_div_iff_of_pos_left (sub_pos.mpr hr) (Real.sqrt_pos.mpr hV₁) (Real.sqrt_pos.mpr hV₂),
    Real.sqrt_lt_sqrt_iff hV₂.le]

/-- At equal positive dispersion `V₁ = V₂ > 0`, the standardized score strictly increases if and
only if the divergence strictly decreases (`K₂ < K₁`). -/
theorem klStandardizedScore_lt_iff_of_right_eq {r K₁ K₂ V₁ V₂ : ℝ}
    (hV : V₁ = V₂) (hV₁ : 0 < V₁) :
    klStandardizedScore r K₁ V₁ < klStandardizedScore r K₂ V₂ ↔ K₂ < K₁ := by
  rw [klStandardizedScore_apply, klStandardizedScore_apply, hV,
    div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr (hV ▸ hV₁)), sub_lt_sub_iff_left]

/-- Joint dominance of standardized scores: if `K₁ ≤ K₂ < r` and `0 < V₁ ≤ V₂`, then candidate `2`
has standardized score at most that of candidate `1`. -/
theorem klStandardizedScore_le_of_le {r K₁ K₂ V₁ V₂ : ℝ}
    (hK : K₁ ≤ K₂) (hr : K₂ < r) (hV₁ : 0 < V₁) (hV : V₁ ≤ V₂) :
    klStandardizedScore r K₂ V₂ ≤ klStandardizedScore r K₁ V₁ := by
  rw [klStandardizedScore_apply, klStandardizedScore_apply]
  have hr₂ : 0 < r - K₂ := sub_pos.mpr hr
  have hs₁ : 0 < Real.sqrt V₁ := Real.sqrt_pos.mpr hV₁
  calc (r - K₂) / Real.sqrt V₂
      ≤ (r - K₂) / Real.sqrt V₁ :=
        div_le_div_of_nonneg_left hr₂.le hs₁ (Real.sqrt_le_sqrt hV)
    _ ≤ (r - K₁) / Real.sqrt V₁ :=
        div_le_div_of_nonneg_right (sub_le_sub_left hK r) hs₁.le

/-- Strict dominance of standardized scores: if `K₁ ≤ K₂ < r`, `0 < V₁ ≤ V₂`, and either `K₁ < K₂`
or `V₁ < V₂`, then candidate `1` achieves a strictly higher standardized score than candidate `2`.
-/
theorem klStandardizedScore_lt_of_le_of_lt {r K₁ K₂ V₁ V₂ : ℝ}
    (hK : K₁ ≤ K₂) (hr : K₂ < r) (hV₁ : 0 < V₁) (hV : V₁ ≤ V₂)
    (hstrict : K₁ < K₂ ∨ V₁ < V₂) :
    klStandardizedScore r K₂ V₂ < klStandardizedScore r K₁ V₁ := by
  rw [klStandardizedScore_apply, klStandardizedScore_apply]
  have hr₂ : 0 < r - K₂ := sub_pos.mpr hr
  have hs₁ : 0 < Real.sqrt V₁ := Real.sqrt_pos.mpr hV₁
  rcases hstrict with hK_lt | hV_lt
  · exact lt_of_le_of_lt
      (div_le_div_of_nonneg_left hr₂.le hs₁ (Real.sqrt_le_sqrt hV))
      (div_lt_div_of_pos_right (sub_lt_sub_left hK_lt r) hs₁)
  · exact lt_of_lt_of_le
      (div_lt_div_of_pos_left hr₂ hs₁ ((Real.sqrt_lt_sqrt_iff hV₁.le).mpr hV_lt))
      (div_le_div_of_nonneg_right (sub_le_sub_left hK r) hs₁.le)

/-- Adaptive threshold score reformulation at `r = 2 K₁`: for `V₁ > 0` and `V₂ > 0`,
`klStandardizedScore (2 * K₁) K₁ V₁ < klStandardizedScore (2 * K₁) K₂ V₂` holds if and only if
`K₂ < (2 - √(V₂ / V₁)) * K₁`. -/
theorem klStandardizedScore_two_mul_lt_iff {K₁ K₂ V₁ V₂ : ℝ}
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) :
    klStandardizedScore (2 * K₁) K₁ V₁ < klStandardizedScore (2 * K₁) K₂ V₂ ↔
      K₂ < (2 - Real.sqrt (V₂ / V₁)) * K₁ := by
  have hs₁ : 0 < Real.sqrt V₁ := Real.sqrt_pos.mpr hV₁
  have hs₂ : 0 < Real.sqrt V₂ := Real.sqrt_pos.mpr hV₂
  rw [klStandardizedScore_apply, klStandardizedScore_apply,
    show 2 * K₁ - K₁ = K₁ by ring, div_lt_div_iff₀ hs₁ hs₂, Real.sqrt_div hV₂.le V₁]
  have hrhs : ((2 - Real.sqrt V₂ / Real.sqrt V₁) * K₁) * Real.sqrt V₁ =
      (2 * Real.sqrt V₁ - Real.sqrt V₂) * K₁ := by
    field_simp [hs₁.ne']
  exact ⟨fun h ↦ lt_of_mul_lt_mul_right (by linarith) hs₁.le,
    fun h ↦ by have hm := mul_lt_mul_of_pos_right h hs₁; linarith⟩

/-- Equal-divergence consistency of `klPreferByThreshold`: when `klDensity f g₁ = klDensity f g₂ <
r` and both `klDispersion` indices are strictly positive, `g₂` is preferred to `g₁` if and only if
`klDispersion f g₂ < klDispersion f g₁`. -/
theorem klPreferByThreshold_iff_of_klDensity_eq {r : ℝ} {f g₁ g₂ : ℝ → ℝ}
    (hK : klDensity f g₁ = klDensity f g₂) (hr : klDensity f g₂ < r)
    (hV₁ : 0 < klDispersion f g₁) (hV₂ : 0 < klDispersion f g₂) :
    klPreferByThreshold r f g₁ g₂ ↔ klDispersion f g₂ < klDispersion f g₁ := by
  rw [klPreferByThreshold_iff]
  exact klStandardizedScore_lt_iff_of_left_eq hK hr hV₁ hV₂

/-- Equal-dispersion consistency of `klPreferByThreshold`: when `klDispersion f g₁ =
klDispersion f g₂ > 0`, `g₂` is preferred to `g₁` if and only if
`klDensity f g₂ < klDensity f g₁`. -/
theorem klPreferByThreshold_iff_of_klDispersion_eq {r : ℝ} {f g₁ g₂ : ℝ → ℝ}
    (hV : klDispersion f g₁ = klDispersion f g₂) (hV₁ : 0 < klDispersion f g₁) :
    klPreferByThreshold r f g₁ g₂ ↔ klDensity f g₂ < klDensity f g₁ := by
  rw [klPreferByThreshold_iff]
  exact klStandardizedScore_lt_iff_of_right_eq hV hV₁

/-- Equal-dispersion non-preference: when `klDispersion f g₁ = klDispersion f g₂ > 0` and
`klDensity f g₁ ≤ klDensity f g₂`, `g₂` is not preferred to `g₁`. -/
theorem not_klPreferByThreshold_of_klDispersion_eq_of_le {r : ℝ} {f g₁ g₂ : ℝ → ℝ}
    (hV : klDispersion f g₁ = klDispersion f g₂) (hV₁ : 0 < klDispersion f g₁)
    (hK : klDensity f g₁ ≤ klDensity f g₂) :
    ¬ klPreferByThreshold r f g₁ g₂ := by
  rw [klPreferByThreshold_iff_of_klDispersion_eq hV hV₁]
  exact not_lt.mpr hK

/-- Dominance non-preference: if `g₁` has both `klDensity f g₁ ≤ klDensity f g₂ < r` and
`0 < klDispersion f g₁ ≤ klDispersion f g₂`, then `g₂` is never preferred to `g₁`. -/
theorem not_klPreferByThreshold_of_le {r : ℝ} {f g₁ g₂ : ℝ → ℝ}
    (hK : klDensity f g₁ ≤ klDensity f g₂) (hr : klDensity f g₂ < r)
    (hV₁ : 0 < klDispersion f g₁) (hV : klDispersion f g₁ ≤ klDispersion f g₂) :
    ¬ klPreferByThreshold r f g₁ g₂ := by
  rw [klPreferByThreshold_iff]
  exact not_lt.mpr (klStandardizedScore_le_of_le hK hr hV₁ hV)

/-- Strict dominance preference: if `klDensity f g₁ ≤ klDensity f g₂ < r`,
`0 < klDispersion f g₁ ≤ klDispersion f g₂`, and at least one inequality is strict, then `g₁` is
strictly preferred to `g₂` (`klPreferByThreshold r f g₂ g₁`). -/
theorem klPreferByThreshold_of_le_of_lt {r : ℝ} {f g₁ g₂ : ℝ → ℝ}
    (hK : klDensity f g₁ ≤ klDensity f g₂) (hr : klDensity f g₂ < r)
    (hV₁ : 0 < klDispersion f g₁) (hV : klDispersion f g₁ ≤ klDispersion f g₂)
    (hstrict : klDensity f g₁ < klDensity f g₂ ∨ klDispersion f g₁ < klDispersion f g₂) :
    klPreferByThreshold r f g₂ g₁ := by
  rw [klPreferByThreshold_iff]
  exact klStandardizedScore_lt_of_le_of_lt hK hr hV₁ hV hstrict

/-- Intermediate ratio form of `klPreferByThreshold` at the adaptive threshold
`r = 2 * klDensity f g₁`. -/
theorem klPreferByThreshold_two_mul_iff_div_lt {f g₁ g₂ : ℝ → ℝ} :
    klPreferByThreshold (2 * klDensity f g₁) f g₁ g₂ ↔
      klDensity f g₁ / Real.sqrt (klDispersion f g₁) <
        (2 * klDensity f g₁ - klDensity f g₂) / Real.sqrt (klDispersion f g₂) := by
  rw [klPreferByThreshold_iff, klStandardizedScore_apply, klStandardizedScore_apply,
    show 2 * klDensity f g₁ - klDensity f g₁ = klDensity f g₁ by ring]

/-- Adaptive threshold criterion (`r = 2 * klDensity f g₁`): when both `klDispersion` indices are
strictly positive, `g₂` is preferred to `g₁` if and only if
`klDensity f g₂ < (2 - √(klDispersion f g₂ / klDispersion f g₁)) * klDensity f g₁`. -/
theorem klPreferByThreshold_two_mul_iff {f g₁ g₂ : ℝ → ℝ}
    (hV₁ : 0 < klDispersion f g₁) (hV₂ : 0 < klDispersion f g₂) :
    klPreferByThreshold (2 * klDensity f g₁) f g₁ g₂ ↔
      klDensity f g₂ <
        (2 - Real.sqrt (klDispersion f g₂ / klDispersion f g₁)) * klDensity f g₁ := by
  rw [klPreferByThreshold_iff]
  exact klStandardizedScore_two_mul_lt_iff hV₁ hV₂

private lemma llr_eq_log_div_of_forall_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQ : ∀ x : α, Q {x} ≠ 0) :
    llr P Q = fun x ↦ Real.log (P.real {x} / Q.real {x}) := by
  ext x
  exact Measure.llr_eq_log_real_div_real_singleton P Q x (hQ x) (measure_ne_top Q {x})

/-- Finite-space formula for real-valued Kullback–Leibler divergence of probability measures when
`Q` has full support: `(klDiv P Q).toReal = ∑ x, P(x) log (P(x) / Q(x))`. -/
theorem toReal_klDiv_eq_sum_log_div {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQ : ∀ x : α, Q {x} ≠ 0) :
    (klDiv P Q).toReal = ∑ x : α, P.real {x} * Real.log (P.real {x} / Q.real {x}) := by
  have hac : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    llr_eq_log_div_of_forall_singleton_ne_zero P Q hQ,
    integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _

/-- Finite-space second-moment formula for discrete KL dispersion (`relVarentropy`) when `Q` has
full support:
`relVarentropy P Q = (∑ x, P(x) (log (P(x) / Q(x))) ^ 2) - (klDiv P Q).toReal ^ 2`. -/
theorem relVarentropy_eq_sum_log_sq_sub_klDiv_sq {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQ : ∀ x : α, Q {x} ≠ 0) :
    relVarentropy P Q =
      (∑ x : α, P.real {x} * Real.log (P.real {x} / Q.real {x}) ^ 2) -
        (klDiv P Q).toReal ^ 2 := by
  rw [relVarentropy_def, variance_eq_sub MemLp.of_discrete, toReal_klDiv_eq_sum_log_div P Q hQ,
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp [Pi.pow_apply, smul_eq_mul]

/-- Unification of discrete `relVarentropy` with continuous `klDispersion` as the variance of the
measure-theoretic log-likelihood ratio `llr P Q` under `P` when `Q` charges every singleton. -/
theorem relVarentropy_eq_variance_llr {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQ : ∀ x : α, Q {x} ≠ 0) :
    relVarentropy P Q = Var[llr P Q; P] := by
  rw [relVarentropy_def, llr_eq_log_div_of_forall_singleton_ne_zero P Q hQ]

/-! ### 5. Logarithmic `artanh` Taylor bounds and model-selection applications -/

private lemma hasDerivAt_artanh_rem (m : ℕ) {u : ℝ} (hu : u ^ 2 < 1) :
    HasDerivAt
      (fun x ↦ Real.log ((1 + x) / (1 - x)) -
        2 * ∑ j ∈ Finset.range m, x ^ (2 * j + 1) / (2 * j + 1 : ℝ))
      (2 * u ^ (2 * m) / (1 - u ^ 2)) u := by
  have h1p : 0 < 1 + u := by nlinarith
  have h1m : 0 < 1 - u := by nlinarith
  have h1u2 : 1 - u ^ 2 ≠ 0 := by linarith
  have hlog1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 + u)⁻¹ u := by
    simpa using ((hasDerivAt_id u).const_add 1).log h1p.ne'
  have hlog2 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-(1 - u)⁻¹) u := by
    simpa [neg_div, one_div] using ((hasDerivAt_id u).const_sub 1).log h1m.ne'
  have hlog_div : HasDerivAt (fun x ↦ Real.log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
    have hcongr : (fun x ↦ Real.log (1 + x) - Real.log (1 - x)) =ᶠ[𝓝 u]
        fun x ↦ Real.log ((1 + x) / (1 - x)) := by
      have hnhds : {x : ℝ | 0 < 1 + x ∧ 0 < 1 - x} ∈ 𝓝 u :=
        IsOpen.mem_nhds
          ((isOpen_lt continuous_const (by fun_prop : Continuous fun x : ℝ ↦ 1 + x)).inter
            (isOpen_lt continuous_const (by fun_prop : Continuous fun x : ℝ ↦ 1 - x)))
          ⟨h1p, h1m⟩
      filter_upwards [hnhds] with x hx
      exact (Real.log_div hx.1.ne' hx.2.ne').symm
    refine (HasDerivAt.congr_of_eventuallyEq (hlog1.sub hlog2) hcongr.symm).congr_deriv ?_
    have hprod : (1 + u) * (1 - u) = 1 - u ^ 2 := by ring
    rw [sub_neg_eq_add, inv_add_inv h1p.ne' h1m.ne', hprod]
    ring
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ Finset.range m, x ^ (2 * j + 1) / (2 * j + 1 : ℝ))
      (∑ j ∈ Finset.range m, u ^ (2 * j)) u := by
    have hterm : ∀ j ∈ Finset.range m,
        HasDerivAt (fun x : ℝ ↦ x ^ (2 * j + 1) / (2 * j + 1 : ℝ)) (u ^ (2 * j)) u := by
      intro j _
      have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      convert (hasDerivAt_pow (2 * j + 1) u).div_const (2 * (j : ℝ) + 1) using 1
      push_cast
      field_simp [hne]
    simpa [ Finset.sum_fn ] using HasDerivAt.sum hterm
  have hgeom : ∑ j ∈ Finset.range m, u ^ (2 * j) = (1 - u ^ (2 * m)) / (1 - u ^ 2) := by
    have hpow : ∀ j : ℕ, u ^ (2 * j) = (u ^ 2) ^ j := fun j ↦ by rw [pow_mul]
    simp_rw [hpow]
    have hu2_ne : u ^ 2 - 1 ≠ 0 := by linarith
    rw [geom_sum_eq (by intro h; apply hu2_ne; linarith), ← pow_mul]
    field_simp [hu2_ne, h1u2]
    ring
  refine (hlog_div.sub (hsum.const_mul 2)).congr_deriv ?_
  rw [hgeom]
  field_simp [h1u2]
  ring

/-- Lower rational `artanh` Taylor bound for `Real.log ((1 + t) / (1 - t))` on `[0, 1)`:
for every `m : ℕ` and `0 ≤ t < 1`,
`2 * ∑_{j < m} t ^ (2j + 1) / (2j + 1) ≤ log ((1 + t) / (1 - t))`. -/
theorem two_mul_sum_le_log_one_add_div_one_sub (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (∑ j ∈ Finset.range m, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤
      Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun x ↦
    Real.log ((1 + x) / (1 - x)) -
      2 * ∑ j ∈ Finset.range m, x ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  have hderiv : ∀ u ∈ Set.Icc 0 t,
      HasDerivAt g (2 * u ^ (2 * m) / (1 - u ^ 2)) u := fun u hu ↦ by
    have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    exact hasDerivAt_artanh_rem m hu2
  have hcont : ContinuousOn g (Set.Icc 0 t) :=
    fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont
      (fun u hu ↦ (hderiv u ( interior_subset hu )).hasDerivWithinAt) fun u hu ↦ by
        have hu_mem : u ∈ Set.Icc 0 t := interior_subset hu
        have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu_mem.1, hu_mem.2]
        exact div_nonneg (mul_nonneg zero_le_two (pow_nonneg hu_mem.1 _)) h1u2.le
  have hle := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-- Upper rational `artanh` Taylor bound for `Real.log ((1 + t) / (1 - t))` on `[0, 1)` with
geometric remainder: for every `m : ℕ` and `0 ≤ t < 1`,
`log ((1 + t) / (1 - t)) ≤ 2 * (∑_{j < m} t ^ (2j + 1) / (2j + 1) +
  t ^ (2m + 1) / ((2m + 1) * (1 - t ^ 2)))`. -/
theorem log_one_add_div_one_sub_le_two_mul_sum_add (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * ((∑ j ∈ Finset.range m, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) +
        t ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - t ^ 2))) := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  let h : ℝ → ℝ := fun x ↦
    2 * (x ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - t ^ 2))) -
      (Real.log ((1 + x) / (1 - x)) -
        2 * ∑ j ∈ Finset.range m, x ^ (2 * j + 1) / (2 * j + 1 : ℝ))
  have hderiv : ∀ u ∈ Set.Icc 0 t,
      HasDerivAt h (2 * u ^ (2 * m) / (1 - t ^ 2) - 2 * u ^ (2 * m) / (1 - u ^ 2)) u := by
    intro u hu
    have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    have hm_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hlead : HasDerivAt
        (fun x : ℝ ↦ 2 * (x ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - t ^ 2))))
        (2 * u ^ (2 * m) / (1 - t ^ 2)) u := by
      convert ((hasDerivAt_pow (2 * m + 1) u).div_const
        ((2 * (m : ℝ) + 1) * (1 - t ^ 2))).const_mul 2 using 1
      push_cast
      field_simp [hm_ne, h1t2.ne']
    exact hlead.sub (hasDerivAt_artanh_rem m hu2)
  have hcont : ContinuousOn h (Set.Icc 0 t) :=
    fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt
  have hmono : MonotoneOn h (Set.Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont
      (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt) fun u hu ↦ by
        have hu_mem : u ∈ Set.Icc 0 t := interior_subset hu
        have hu2_le : 1 - t ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu_mem.1, hu_mem.2]
        have hnum_nn : 0 ≤ 2 * u ^ (2 * m) := mul_nonneg zero_le_two (pow_nonneg hu_mem.1 _)
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left hnum_nn h1t2 hu2_le)
  have hle := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at hle
  dsimp only [h] at hle
  linarith

private lemma log_bounds_of_ge_one (m : ℕ) {r lo hi : ℝ} (hr : 1 ≤ r)
    (hlo : lo ≤ 2 * ∑ j ∈ Finset.range m,
      ((r - 1) / (r + 1)) ^ (2 * j + 1) / (2 * j + 1 : ℝ))
    (hhi : 2 * ((∑ j ∈ Finset.range m,
        ((r - 1) / (r + 1)) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) +
      ((r - 1) / (r + 1)) ^ (2 * m + 1) /
        ((2 * m + 1 : ℝ) * (1 - ((r - 1) / (r + 1)) ^ 2))) ≤ hi) :
    lo ≤ Real.log r ∧ Real.log r ≤ hi := by
  set t : ℝ := (r - 1) / (r + 1)
  have hr1 : 0 < r + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hr1.le
  have ht1 : t < 1 := (div_lt_one hr1).mpr (by linarith)
  have h1mt : 0 < 1 - t := by linarith
  have hrat : (1 + t) / (1 - t) = r := by
    dsimp only [t]
    field_simp [hr1.ne', h1mt.ne']
    ring
  rw [← hrat]
  exact ⟨hlo.trans (two_mul_sum_le_log_one_add_div_one_sub m ht0 ht1),
    (log_one_add_div_one_sub_le_two_mul_sum_add m ht0 ht1).trans hhi⟩

private lemma log_bounds_of_le_one (m : ℕ) {r lo hi : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hlo : lo ≤ -2 * ((∑ j ∈ Finset.range m,
        ((1 - r) / (1 + r)) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) +
      ((1 - r) / (1 + r)) ^ (2 * m + 1) /
        ((2 * m + 1 : ℝ) * (1 - ((1 - r) / (1 + r)) ^ 2))))
    (hhi : -2 * (∑ j ∈ Finset.range m,
      ((1 - r) / (1 + r)) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤ hi) :
    lo ≤ Real.log r ∧ Real.log r ≤ hi := by
  have hinv_ge : 1 ≤ r⁻¹ := one_le_inv₀ hr0 |>.mpr hr1
  have ht_eq : (r⁻¹ - 1) / (r⁻¹ + 1) = (1 - r) / (1 + r) := by
    have h1r : 1 + r ≠ 0 := by linarith
    have hinv1 : r⁻¹ + 1 ≠ 0 := by positivity
    field_simp [hr0.ne', h1r, hinv1]
  obtain ⟨hb_lo, hb_hi⟩ := log_bounds_of_ge_one m hinv_ge
    (lo := -hi) (hi := -lo)
    (by rw [ht_eq]; linarith)
    (by rw [ht_eq]; linarith)
  rw [Real.log_inv] at hb_lo hb_hi
  exact ⟨by linarith, by linarith⟩

/-! #### Coin-toss empirical dataset and candidate discrete laws on `Fin 4` -/

/-- Empirical probability mass function `P = (0.1, 0.315, 0.42, 0.165)` on `Fin 4` from 200
three-coin-toss observations `(20, 63, 84, 33)`. -/
def coinDataPMF : PMF (Fin 4) :=
  PMF.ofFintype ![20 / 200, 63 / 200, 84 / 200, 33 / 200] (by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h : ∀ a : ℝ≥0, (a : ℝ≥0∞) / 200 = ((a / 200 : ℝ≥0) : ℝ≥0∞) :=
      fun a ↦ (ENNReal.coe_div (by norm_num : (200 : ℝ≥0) ≠ 0)).symm
    rw [show (20 : ℝ≥0∞) = ((20 : ℝ≥0) : ℝ≥0∞) by rfl,
      show (63 : ℝ≥0∞) = ((63 : ℝ≥0) : ℝ≥0∞) by rfl,
      show (84 : ℝ≥0∞) = ((84 : ℝ≥0) : ℝ≥0∞) by rfl,
      show (33 : ℝ≥0∞) = ((33 : ℝ≥0) : ℝ≥0∞) by rfl, h, h, h, h]
    norm_cast
    norm_num)

/-- Definitional unfolding of `coinDataPMF`. -/
theorem coinDataPMF_def :
    (coinDataPMF : Fin 4 → ℝ≥0∞) = ![20 / 200, 63 / 200, 84 / 200, 33 / 200] := by rfl

/-- Pointwise evaluation of `coinDataPMF`. -/
@[simp, grind =]
theorem coinDataPMF_apply (k : Fin 4) :
    coinDataPMF k = (![20 / 200, 63 / 200, 84 / 200, 33 / 200] : Fin 4 → ℝ≥0∞) k := by rfl

/-- Candidate binomial probability mass function `B(3, 11 / 20)` on `Fin 4` with masses
`choose 3 k * (11 / 20) ^ k * (9 / 20) ^ (3 - k)`. -/
def coinBinomialPMF : PMF (Fin 4) :=
  PMF.ofFintype
    (fun k : Fin 4 ↦
      ((3 : ℕ).choose k.val : ℝ≥0∞) * (11 / 20 : ℝ≥0∞) ^ k.val *
        (9 / 20 : ℝ≥0∞) ^ (3 - k.val))
    (by
      have hterm : ∀ k : Fin 4,
          ((3 : ℕ).choose k.val : ℝ≥0∞) * (11 / 20 : ℝ≥0∞) ^ k.val *
            (9 / 20 : ℝ≥0∞) ^ (3 - k.val) =
          ((((3 : ℕ).choose k.val : ℝ≥0) * (11 / 20 : ℝ≥0) ^ k.val *
            (9 / 20 : ℝ≥0) ^ (3 - k.val) : ℝ≥0) : ℝ≥0∞) := fun k ↦ by
        have h11 : (11 / 20 : ℝ≥0∞) = ((11 / 20 : ℝ≥0) : ℝ≥0∞) :=
          (ENNReal.coe_div (by norm_num : (20 : ℝ≥0) ≠ 0)).symm
        have h9 : (9 / 20 : ℝ≥0∞) = ((9 / 20 : ℝ≥0) : ℝ≥0∞) :=
          (ENNReal.coe_div (by norm_num : (20 : ℝ≥0) ≠ 0)).symm
        rw [h11, h9]
        norm_cast
      simp_rw [hterm]
      rw [Fin.sum_univ_four]
      norm_cast
      norm_num)

/-- Definitional unfolding of `coinBinomialPMF`. -/
theorem coinBinomialPMF_def :
    (coinBinomialPMF : Fin 4 → ℝ≥0∞) = fun k ↦
      ((3 : ℕ).choose k.val : ℝ≥0∞) * (11 / 20 : ℝ≥0∞) ^ k.val *
        (9 / 20 : ℝ≥0∞) ^ (3 - k.val) := by rfl

/-- Pointwise evaluation of `coinBinomialPMF`. -/
@[simp, grind =]
theorem coinBinomialPMF_apply (k : Fin 4) :
    coinBinomialPMF k =
      ((3 : ℕ).choose k.val : ℝ≥0∞) * (11 / 20 : ℝ≥0∞) ^ k.val *
        (9 / 20 : ℝ≥0∞) ^ (3 - k.val) := by rfl

/-- Exact identification of the singleton masses of `coinBinomialPMF.toMeasure` with the canonical
`ProbabilityTheory.binomial` distribution `Bin(3, 11 / 20)`. -/
theorem coinBinomialPMF_measureReal_singleton_eq_binomial (k : Fin 4) :
    coinBinomialPMF.toMeasure.real {k} =
      (ProbabilityTheory.binomial 3 ⟨11 / 20, by norm_num, by norm_num⟩).real {k.val} := by
  rw [Measure.real, coinBinomialPMF.toMeasure_apply_singleton k (measurableSet_singleton k),
    coinBinomialPMF_apply, ProbabilityTheory.binomial_real_singleton,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_div]
  norm_num

/-- Candidate beta-binomial probability mass function on `Fin 4` with parameters `n = 3`,
`α = 12`, `β = 10` and exact rational masses `(55 / 506, 165 / 506, 195 / 506, 91 / 506)`. -/
def coinBetaBinomialPMF : PMF (Fin 4) :=
  PMF.ofFintype ![55 / 506, 165 / 506, 195 / 506, 91 / 506] (by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h : ∀ a : ℝ≥0, (a : ℝ≥0∞) / 506 = ((a / 506 : ℝ≥0) : ℝ≥0∞) :=
      fun a ↦ (ENNReal.coe_div (by norm_num : (506 : ℝ≥0) ≠ 0)).symm
    rw [show (55 : ℝ≥0∞) = ((55 : ℝ≥0) : ℝ≥0∞) by rfl,
      show (165 : ℝ≥0∞) = ((165 : ℝ≥0) : ℝ≥0∞) by rfl,
      show (195 : ℝ≥0∞) = ((195 : ℝ≥0) : ℝ≥0∞) by rfl,
      show (91 : ℝ≥0∞) = ((91 : ℝ≥0) : ℝ≥0∞) by rfl, h, h, h, h]
    norm_cast
    norm_num)

/-- Definitional unfolding of `coinBetaBinomialPMF`. -/
theorem coinBetaBinomialPMF_def :
    (coinBetaBinomialPMF : Fin 4 → ℝ≥0∞) =
      ![55 / 506, 165 / 506, 195 / 506, 91 / 506] := by rfl

/-- Pointwise evaluation of `coinBetaBinomialPMF`. -/
@[simp, grind =]
theorem coinBetaBinomialPMF_apply (k : Fin 4) :
    coinBetaBinomialPMF k =
      (![55 / 506, 165 / 506, 195 / 506, 91 / 506] : Fin 4 → ℝ≥0∞) k := by rfl

/-- Exact identification of the singleton masses of `coinBetaBinomialPMF.toMeasure` with
`TauCeti.Probability.betaBinomialMeasure 3 12 10`. -/
theorem coinBetaBinomialPMF_measureReal_singleton_eq_betaBinomialMeasure (k : Fin 4) :
    coinBetaBinomialPMF.toMeasure.real {k} =
      (TauCeti.Probability.betaBinomialMeasure 3 12 10).real {k.val} := by
  set B : ℝ := ProbabilityTheory.beta 12 10
  have hB : B ≠ 0 := (ProbabilityTheory.beta_pos (by norm_num) (by norm_num)).ne'
  have stepR : ∀ a b : ℝ, b ≠ 0 → a + b ≠ 0 →
      ProbabilityTheory.beta a (b + 1) = b / (a + b) * ProbabilityTheory.beta a b :=
    fun a b hb hab ↦ by
      rw [ProbabilityTheory.beta_comm a (b + 1),
        ProbabilityTheory.beta_add_one_left hb (by rwa [add_comm]),
        ProbabilityTheory.beta_comm b a, add_comm b a]
  have hb12_11 : ProbabilityTheory.beta 12 11 = 5 / 11 * B := by
    calc ProbabilityTheory.beta 12 11
        = ProbabilityTheory.beta 12 (10 + 1) := by norm_num
      _ = 10 / (12 + 10) * B := stepR 12 10 (by norm_num) (by norm_num)
      _ = 5 / 11 * B := by ring
  have hb12_12 : ProbabilityTheory.beta 12 12 = 5 / 23 * B := by
    calc ProbabilityTheory.beta 12 12
        = ProbabilityTheory.beta 12 (11 + 1) := by norm_num
      _ = 11 / (12 + 11) * ProbabilityTheory.beta 12 11 := stepR 12 11 (by norm_num) (by norm_num)
      _ = 5 / 23 * B := by rw [hb12_11]; ring
  have hb12_13 : ProbabilityTheory.beta 12 13 = 5 / 46 * B := by
    calc ProbabilityTheory.beta 12 13
        = ProbabilityTheory.beta 12 (12 + 1) := by norm_num
      _ = 12 / (12 + 12) * ProbabilityTheory.beta 12 12 := stepR 12 12 (by norm_num) (by norm_num)
      _ = 5 / 46 * B := by rw [hb12_12]; ring
  have hb13_12 : ProbabilityTheory.beta 13 12 = 5 / 46 * B := by
    calc ProbabilityTheory.beta 13 12
        = ProbabilityTheory.beta (12 + 1) 12 := by norm_num
      _ = 12 / (12 + 12) * ProbabilityTheory.beta 12 12 :=
          ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num)
      _ = 5 / 46 * B := by rw [hb12_12]; ring
  have hb13_11 : ProbabilityTheory.beta 13 11 = 60 / 253 * B := by
    calc ProbabilityTheory.beta 13 11
        = ProbabilityTheory.beta (12 + 1) 11 := by norm_num
      _ = 12 / (12 + 11) * ProbabilityTheory.beta 12 11 :=
          ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num)
      _ = 60 / 253 * B := by rw [hb12_11]; ring
  have hb14_11 : ProbabilityTheory.beta 14 11 = 65 / 506 * B := by
    calc ProbabilityTheory.beta 14 11
        = ProbabilityTheory.beta (13 + 1) 11 := by norm_num
      _ = 13 / (13 + 11) * ProbabilityTheory.beta 13 11 :=
          ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num)
      _ = 65 / 506 * B := by rw [hb13_11]; ring
  have hb13_10 : ProbabilityTheory.beta 13 10 = 6 / 11 * B := by
    calc ProbabilityTheory.beta 13 10
        = ProbabilityTheory.beta (12 + 1) 10 := by norm_num
      _ = 12 / (12 + 10) * B := ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num)
      _ = 6 / 11 * B := by ring
  have hb14_10 : ProbabilityTheory.beta 14 10 = 78 / 253 * B := by
    calc ProbabilityTheory.beta 14 10
        = ProbabilityTheory.beta (13 + 1) 10 := by norm_num
      _ = 13 / (13 + 10) * ProbabilityTheory.beta 13 10 :=
          ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num)
      _ = 78 / 253 * B := by rw [hb13_10]; ring
  have hb15_10 : ProbabilityTheory.beta 15 10 = 91 / 506 * B := by
    calc ProbabilityTheory.beta 15 10
        = ProbabilityTheory.beta (14 + 1) 10 := by norm_num
      _ = 14 / (14 + 10) * ProbabilityTheory.beta 14 10 :=
          ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num)
      _ = 91 / 506 * B := by rw [hb14_10]; ring
  rw [Measure.real, coinBetaBinomialPMF.toMeasure_apply_singleton k (measurableSet_singleton k),
    coinBetaBinomialPMF_apply,
    TauCeti.Probability.betaBinomialMeasure_real_singleton (by norm_num) (by norm_num) 3 k.val]
  change _ = (3 : ℕ).choose k.val * ProbabilityTheory.beta (12 + k.val) (10 + (3 - k.val)) / B
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ENNReal.toReal_div,
      Nat.cast_zero, add_zero]
    norm_num [hb12_13]
    field_simp [hB]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      ENNReal.toReal_div, Nat.cast_one]
    norm_num [hb13_12]
    field_simp [hB]
    norm_num
  · simp only [Fin.reduceFinMk, Matrix.cons_val, ENNReal.toReal_div]
    norm_num [hb14_11]
    field_simp [hB]
    norm_num
  · simp only [Fin.reduceFinMk, Matrix.cons_val, ENNReal.toReal_div]
    change (91 : ℝ) / 506 =
      (3 : ℕ).choose 3 * ProbabilityTheory.beta (12 + (3 : ℕ)) (10 + ((3 : ℝ) - (3 : ℕ))) / B
    norm_num [hb15_10]
    field_simp [hB]

/-! #### Reusable finite-distribution interval enclosure for `klDiv` and `relVarentropy` -/

private lemma coinDataPMF_real_singleton :
    (fun k : Fin 4 ↦ coinDataPMF.toMeasure.real {k}) =
      ![20 / 200, 63 / 200, 84 / 200, 33 / 200] := by
  ext k
  rw [Measure.real, coinDataPMF.toMeasure_apply_singleton k (measurableSet_singleton k),
    coinDataPMF_apply]
  fin_cases k <;> simp [ENNReal.toReal_div]

private lemma coinBinomialPMF_real_singleton :
    (fun k : Fin 4 ↦ coinBinomialPMF.toMeasure.real {k}) =
      ![729 / 8000, 2673 / 8000, 3267 / 8000, 1331 / 8000] := by
  ext k
  rw [Measure.real, coinBinomialPMF.toMeasure_apply_singleton k (measurableSet_singleton k),
    coinBinomialPMF_apply]
  fin_cases k <;>
    simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div] <;> norm_num

private lemma coinBetaBinomialPMF_real_singleton :
    (fun k : Fin 4 ↦ coinBetaBinomialPMF.toMeasure.real {k}) =
      ![55 / 506, 165 / 506, 195 / 506, 91 / 506] := by
  ext k
  rw [Measure.real, coinBetaBinomialPMF.toMeasure_apply_singleton k (measurableSet_singleton k),
    coinBetaBinomialPMF_apply]
  fin_cases k <;> simp [ENNReal.toReal_div]

private lemma uniformFintype_fin4_real_singleton :
    (fun k : Fin 4 ↦ (PMF.uniformFintype (Fin 4)).toMeasure.real {k}) =
      ![1 / 4, 1 / 4, 1 / 4, 1 / 4] := by
  ext k
  rw [Measure.real,
    (PMF.uniformFintype (Fin 4)).toMeasure_apply_singleton k (measurableSet_singleton k),
    PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  fin_cases k <;> norm_num

private lemma ite_sq_bounds_of_mul_nonneg {x lo hi : ℝ}
    (hx_lo : lo ≤ x) (hx_hi : x ≤ hi) (hmul : 0 ≤ lo * hi) :
    (if 0 ≤ lo then lo else hi) ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ (if 0 ≤ lo then hi else lo) ^ 2 := by
  split_ifs with h0
  · exact ⟨by nlinarith, by nlinarith⟩
  · have hhi0 : hi ≤ 0 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩

private lemma fin4_klDiv_relVarentropy_enclosure (Q : PMF (Fin 4))
    (q lo hi : Fin 4 → ℝ)
    (hq_eq : (fun k : Fin 4 ↦ Q.toMeasure.real {k}) = q)
    (hlog : ∀ k : Fin 4,
      lo k ≤ Real.log ((![20 / 200, 63 / 200, 84 / 200, 33 / 200] : Fin 4 → ℝ) k / q k) ∧
      Real.log ((![20 / 200, 63 / 200, 84 / 200, 33 / 200] : Fin 4 → ℝ) k / q k) ≤ hi k)
    {K₀ V₀ ε : ℝ}
    (hq_pos : ∀ k : Fin 4, 0 < q k := by intro k; fin_cases k <;> norm_num)
    (hsign : ∀ k : Fin 4, 0 ≤ lo k * hi k := by intro k; fin_cases k <;> norm_num)
    (hK_pos : 0 ≤ ∑ k : Fin 4,
      (![20 / 200, 63 / 200, 84 / 200, 33 / 200] : Fin 4 → ℝ) k * lo k := by
        rw [Fin.sum_univ_four]; norm_num)
    (hK_lo : K₀ - ε < ∑ k : Fin 4,
      (![20 / 200, 63 / 200, 84 / 200, 33 / 200] : Fin 4 → ℝ) k * lo k := by
        rw [Fin.sum_univ_four]; norm_num)
    (hK_hi : (∑ k : Fin 4,
      (![20 / 200, 63 / 200, 84 / 200, 33 / 200] : Fin 4 → ℝ) k * hi k) < K₀ + ε := by
        rw [Fin.sum_univ_four]; norm_num)
    (hV_lo : V₀ - ε < (∑ k : Fin 4,
        (![20 / 200, 63 / 200, 84 / 200, 33 / 200] : Fin 4 → ℝ) k *
          (if 0 ≤ lo k then lo k else hi k) ^ 2) -
      (∑ k : Fin 4,
        (![20 / 200, 63 / 200, 84 / 200, 33 / 200] : Fin 4 → ℝ) k * hi k) ^ 2 := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]; norm_num)
    (hV_hi : (∑ k : Fin 4,
        (![20 / 200, 63 / 200, 84 / 200, 33 / 200] : Fin 4 → ℝ) k *
          (if 0 ≤ lo k then hi k else lo k) ^ 2) -
      (∑ k : Fin 4,
        (![20 / 200, 63 / 200, 84 / 200, 33 / 200] : Fin 4 → ℝ) k * lo k) ^ 2 < V₀ + ε := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]; norm_num) :
    |(klDiv coinDataPMF.toMeasure Q.toMeasure).toReal - K₀| < ε ∧
      |relVarentropy coinDataPMF.toMeasure Q.toMeasure - V₀| < ε := by
  set p : Fin 4 → ℝ := ![20 / 200, 63 / 200, 84 / 200, 33 / 200]
  have hp_nn : ∀ k : Fin 4, 0 ≤ p k := fun k ↦ by fin_cases k <;> norm_num [p]
  have hQ_ne : ∀ k : Fin 4, Q.toMeasure {k} ≠ 0 := fun k h0 ↦ by
    have hreal : Q.toMeasure.real {k} = 0 := by simp [Measure.real, h0]
    have hqk : q k = 0 := by rw [← hq_eq]; exact hreal
    exact (hq_pos k).ne' hqk
  have hK_eq : (klDiv coinDataPMF.toMeasure Q.toMeasure).toReal =
      ∑ k : Fin 4, p k * Real.log (p k / q k) := by
    rw [toReal_klDiv_eq_sum_log_div coinDataPMF.toMeasure Q.toMeasure hQ_ne]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [congr_fun coinDataPMF_real_singleton k, congr_fun hq_eq k]
  have hV_eq : relVarentropy coinDataPMF.toMeasure Q.toMeasure =
      (∑ k : Fin 4, p k * Real.log (p k / q k) ^ 2) -
        (klDiv coinDataPMF.toMeasure Q.toMeasure).toReal ^ 2 := by
    rw [relVarentropy_eq_sum_log_sq_sub_klDiv_sq coinDataPMF.toMeasure Q.toMeasure hQ_ne]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [congr_fun coinDataPMF_real_singleton k, congr_fun hq_eq k]
  have hsum_K_lo : (∑ k : Fin 4, p k * lo k) ≤ ∑ k : Fin 4, p k * Real.log (p k / q k) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlog k).1 (hp_nn k)
  have hsum_K_hi : (∑ k : Fin 4, p k * Real.log (p k / q k)) ≤ ∑ k : Fin 4, p k * hi k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlog k).2 (hp_nn k)
  have hsq_bds : ∀ k : Fin 4,
      (if 0 ≤ lo k then lo k else hi k) ^ 2 ≤ Real.log (p k / q k) ^ 2 ∧
        Real.log (p k / q k) ^ 2 ≤ (if 0 ≤ lo k then hi k else lo k) ^ 2 :=
    fun k ↦ ite_sq_bounds_of_mul_nonneg (hlog k).1 (hlog k).2 (hsign k)
  have hsum_M_lo : (∑ k : Fin 4, p k * (if 0 ≤ lo k then lo k else hi k) ^ 2) ≤
      ∑ k : Fin 4, p k * Real.log (p k / q k) ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hsq_bds k).1 (hp_nn k)
  have hsum_M_hi : (∑ k : Fin 4, p k * Real.log (p k / q k) ^ 2) ≤
      ∑ k : Fin 4, p k * (if 0 ≤ lo k then hi k else lo k) ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hsq_bds k).2 (hp_nn k)
  rw [hK_eq] at hV_eq ⊢
  have hK2_lo : (∑ k : Fin 4, p k * lo k) ^ 2 ≤ (∑ k : Fin 4, p k * Real.log (p k / q k)) ^ 2 :=
    by nlinarith
  have hK2_hi : (∑ k : Fin 4, p k * Real.log (p k / q k)) ^ 2 ≤ (∑ k : Fin 4, p k * hi k) ^ 2 :=
    by nlinarith
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
    by rw [hV_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma coinBinomialPMF_klDiv_relVarentropy_bounds :
    |(klDiv coinDataPMF.toMeasure coinBinomialPMF.toMeasure).toReal - 0.0011| < 5e-5 ∧
      |relVarentropy coinDataPMF.toMeasure coinBinomialPMF.toMeasure - 0.0023| < 5e-5 := by
  refine fin4_klDiv_relVarentropy_enclosure coinBinomialPMF
    ![729 / 8000, 2673 / 8000, 3267 / 8000, 1331 / 8000]
    ![929379 / 10000000, -589426 / 10000000, 280688 / 10000000, -82989 / 10000000]
    ![929380 / 10000000, -589425 / 10000000, 280689 / 10000000, -82988 / 10000000]
    coinBinomialPMF_real_singleton fun k ↦ ?_
  fin_cases k
  · simpa using log_bounds_of_ge_one 2 (r := (20 / 200 : ℝ) / (729 / 8000))
      (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · simpa using log_bounds_of_le_one 2 (r := (63 / 200 : ℝ) / (2673 / 8000))
      (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · simpa using log_bounds_of_ge_one 2 (r := (84 / 200 : ℝ) / (3267 / 8000))
      (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · simpa using log_bounds_of_le_one 2 (r := (33 / 200 : ℝ) / (1331 / 8000))
      (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private lemma coinBetaBinomialPMF_klDiv_relVarentropy_bounds :
    |(klDiv coinDataPMF.toMeasure coinBetaBinomialPMF.toMeasure).toReal - 0.0027| < 5e-5 ∧
      |relVarentropy coinDataPMF.toMeasure coinBetaBinomialPMF.toMeasure - 0.0054| < 5e-5 := by
  refine fin4_klDiv_relVarentropy_enclosure coinBetaBinomialPMF
    ![55 / 506, 165 / 506, 195 / 506, 91 / 506]
    ![-833817 / 10000000, -345915 / 10000000, 860364 / 10000000, -861327 / 10000000]
    ![-833815 / 10000000, -345914 / 10000000, 860366 / 10000000, -861325 / 10000000]
    coinBetaBinomialPMF_real_singleton fun k ↦ ?_
  fin_cases k
  · simpa using log_bounds_of_le_one 2 (r := (20 / 200 : ℝ) / (55 / 506))
      (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · simpa using log_bounds_of_le_one 2 (r := (63 / 200 : ℝ) / (165 / 506))
      (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · simpa using log_bounds_of_ge_one 2 (r := (84 / 200 : ℝ) / (195 / 506))
      (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · simpa using log_bounds_of_le_one 2 (r := (33 / 200 : ℝ) / (91 / 506))
      (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private lemma uniformFintype_fin4_klDiv_relVarentropy_bounds :
    |(klDiv coinDataPMF.toMeasure (PMF.uniformFintype (Fin 4)).toMeasure).toReal - 0.1305| <
        5e-5 ∧
      |relVarentropy coinDataPMF.toMeasure (PMF.uniformFintype (Fin 4)).toMeasure - 0.2253| <
        5e-5 := by
  refine fin4_klDiv_relVarentropy_enclosure (PMF.uniformFintype (Fin 4))
    ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    ![-9162909 / 10000000, 2311116 / 10000000, 5187927 / 10000000, -4155155 / 10000000]
    ![-9162877 / 10000000, 2311118 / 10000000, 5187939 / 10000000, -4155109 / 10000000]
    uniformFintype_fin4_real_singleton fun k ↦ ?_
  fin_cases k
  · simpa using log_bounds_of_le_one 6 (r := (20 / 200 : ℝ) / (1 / 4))
      (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · simpa using log_bounds_of_ge_one 3 (r := (63 / 200 : ℝ) / (1 / 4))
      (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · simpa using log_bounds_of_ge_one 4 (r := (84 / 200 : ℝ) / (1 / 4))
      (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  · simpa using log_bounds_of_le_one 3 (r := (33 / 200 : ℝ) / (1 / 4))
      (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

/-- Four-decimal rounding verification `|K(P : Q₁) - 0.0011| < 5 × 10⁻⁵` between `coinDataPMF`
and `coinBinomialPMF`. -/
theorem abs_klDiv_coinDataPMF_coinBinomialPMF_sub_lt :
    |(klDiv coinDataPMF.toMeasure coinBinomialPMF.toMeasure).toReal - 0.0011| < 5e-5 :=
  coinBinomialPMF_klDiv_relVarentropy_bounds.1

/-- Four-decimal rounding verification `|VarK(P : Q₁) - 0.0023| < 5 × 10⁻⁵` between `coinDataPMF`
and `coinBinomialPMF`. -/
theorem abs_relVarentropy_coinDataPMF_coinBinomialPMF_sub_lt :
    |relVarentropy coinDataPMF.toMeasure coinBinomialPMF.toMeasure - 0.0023| < 5e-5 :=
  coinBinomialPMF_klDiv_relVarentropy_bounds.2

/-- Four-decimal rounding verification `|K(P : Q₂) - 0.0027| < 5 × 10⁻⁵` between `coinDataPMF`
and `coinBetaBinomialPMF`. -/
theorem abs_klDiv_coinDataPMF_coinBetaBinomialPMF_sub_lt :
    |(klDiv coinDataPMF.toMeasure coinBetaBinomialPMF.toMeasure).toReal - 0.0027| < 5e-5 :=
  coinBetaBinomialPMF_klDiv_relVarentropy_bounds.1

/-- Four-decimal rounding verification `|VarK(P : Q₂) - 0.0054| < 5 × 10⁻⁵` between `coinDataPMF`
and `coinBetaBinomialPMF`. -/
theorem abs_relVarentropy_coinDataPMF_coinBetaBinomialPMF_sub_lt :
    |relVarentropy coinDataPMF.toMeasure coinBetaBinomialPMF.toMeasure - 0.0054| < 5e-5 :=
  coinBetaBinomialPMF_klDiv_relVarentropy_bounds.2

/-- Four-decimal rounding verification `|K(P : Q₃) - 0.1305| < 5 × 10⁻⁵` between `coinDataPMF`
and `PMF.uniformFintype (Fin 4)`. -/
theorem abs_klDiv_coinDataPMF_uniformFintype_sub_lt :
    |(klDiv coinDataPMF.toMeasure (PMF.uniformFintype (Fin 4)).toMeasure).toReal - 0.1305| <
      5e-5 :=
  uniformFintype_fin4_klDiv_relVarentropy_bounds.1

/-- Four-decimal rounding verification `|VarK(P : Q₃) - 0.2253| < 5 × 10⁻⁵` between `coinDataPMF`
and `PMF.uniformFintype (Fin 4)`. -/
theorem abs_relVarentropy_coinDataPMF_uniformFintype_sub_lt :
    |relVarentropy coinDataPMF.toMeasure (PMF.uniformFintype (Fin 4)).toMeasure - 0.2253| <
      5e-5 :=
  uniformFintype_fin4_klDiv_relVarentropy_bounds.2

/-- Strict ordering of Kullback–Leibler divergences on the coin-toss dataset:
`K(P : Binomial) < K(P : BetaBinomial) < K(P : Uniform)`. -/
theorem klDiv_coinDataPMF_strictMono :
    (klDiv coinDataPMF.toMeasure coinBinomialPMF.toMeasure).toReal <
        (klDiv coinDataPMF.toMeasure coinBetaBinomialPMF.toMeasure).toReal ∧
      (klDiv coinDataPMF.toMeasure coinBetaBinomialPMF.toMeasure).toReal <
        (klDiv coinDataPMF.toMeasure (PMF.uniformFintype (Fin 4)).toMeasure).toReal := by
  have h1 := abs_lt.mp abs_klDiv_coinDataPMF_coinBinomialPMF_sub_lt
  have h2 := abs_lt.mp abs_klDiv_coinDataPMF_coinBetaBinomialPMF_sub_lt
  have h3 := abs_lt.mp abs_klDiv_coinDataPMF_uniformFintype_sub_lt
  exact ⟨by linarith, by linarith⟩

/-- Strict ordering of discrete KL dispersion (`relVarentropy`) on the coin-toss dataset:
`VarK(P : Binomial) < VarK(P : BetaBinomial) < VarK(P : Uniform)`. -/
theorem relVarentropy_coinDataPMF_strictMono :
    relVarentropy coinDataPMF.toMeasure coinBinomialPMF.toMeasure <
        relVarentropy coinDataPMF.toMeasure coinBetaBinomialPMF.toMeasure ∧
      relVarentropy coinDataPMF.toMeasure coinBetaBinomialPMF.toMeasure <
        relVarentropy coinDataPMF.toMeasure (PMF.uniformFintype (Fin 4)).toMeasure := by
  have h1 := abs_lt.mp abs_relVarentropy_coinDataPMF_coinBinomialPMF_sub_lt
  have h2 := abs_lt.mp abs_relVarentropy_coinDataPMF_coinBetaBinomialPMF_sub_lt
  have h3 := abs_lt.mp abs_relVarentropy_coinDataPMF_uniformFintype_sub_lt
  exact ⟨by linarith, by linarith⟩

/-- Strict dominance preference across the three discrete candidate distributions for any
admissible threshold `r > K(P : Uniform)`: `coinBinomialPMF` is preferred over
`coinBetaBinomialPMF`, which in turn is preferred over `PMF.uniformFintype (Fin 4)`. -/
theorem discreteKLPreferByThreshold_coinDataPMF {r : ℝ}
    (hr : (klDiv coinDataPMF.toMeasure (PMF.uniformFintype (Fin 4)).toMeasure).toReal < r) :
    discreteKLPreferByThreshold r coinDataPMF.toMeasure
        coinBetaBinomialPMF.toMeasure coinBinomialPMF.toMeasure ∧
      discreteKLPreferByThreshold r coinDataPMF.toMeasure
        (PMF.uniformFintype (Fin 4)).toMeasure coinBetaBinomialPMF.toMeasure := by
  obtain ⟨hK12, hK23⟩ := klDiv_coinDataPMF_strictMono
  obtain ⟨hV12, hV23⟩ := relVarentropy_coinDataPMF_strictMono
  have hV1_pos : 0 < relVarentropy coinDataPMF.toMeasure coinBinomialPMF.toMeasure := by
    have h := (abs_lt.mp abs_relVarentropy_coinDataPMF_coinBinomialPMF_sub_lt).1
    linarith
  rw [discreteKLPreferByThreshold_iff, discreteKLPreferByThreshold_iff]
  exact ⟨klStandardizedScore_lt_of_le_of_lt hK12.le (hK23.trans hr) hV1_pos hV12.le
      (Or.inl hK12),
    klStandardizedScore_lt_of_le_of_lt hK23.le hr (hV1_pos.trans hV12) hV23.le
      (Or.inl hK23)⟩

private lemma coinData_binomial_logLik_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑ k : Fin 4, (![20, 63, 84, 33] : Fin 4 → ℝ) k *
      Real.log (((3 : ℕ).choose k.val : ℝ) * q ^ k.val * (1 - q) ^ (3 - k.val))) =
      147 * Real.log 3 + 330 * Real.log q + 270 * Real.log (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [Fin.sum_univ_four]
  have hv : (0 : Fin 4).val = 0 ∧ (1 : Fin 4).val = 1 ∧
      (2 : Fin 4).val = 2 ∧ (3 : Fin 4).val = 3 := ⟨rfl, rfl, rfl, rfl⟩
  have hc : ((3 : ℕ).choose 0 : ℝ) = 1 ∧ ((3 : ℕ).choose 1 : ℝ) = 3 ∧
      ((3 : ℕ).choose 2 : ℝ) = 3 ∧ ((3 : ℕ).choose 3 : ℝ) = 1 := by norm_num
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    pow_zero, pow_one, Nat.sub_zero, Nat.reduceSub, one_mul, mul_one]
  rw [Real.log_pow,
    Real.log_mul (mul_pos (by norm_num) hq0).ne' (pow_pos h1q 2).ne',
    Real.log_mul (by norm_num) hq0.ne', Real.log_pow,
    Real.log_mul (mul_pos (by norm_num) (pow_pos hq0 2)).ne' h1q.ne',
    Real.log_mul (by norm_num) (pow_pos hq0 2).ne', Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma coinData_binomial_logLik_sub {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ k : Fin 4, (![20, 63, 84, 33] : Fin 4 → ℝ) k *
      Real.log (((3 : ℕ).choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (3 - k.val))) -
      (∑ k : Fin 4, (![20, 63, 84, 33] : Fin 4 → ℝ) k *
        Real.log (((3 : ℕ).choose k.val : ℝ) * (11 / 20 : ℝ) ^ k.val *
          (1 - 11 / 20 : ℝ) ^ (3 - k.val))) =
      330 * Real.log (p / (11 / 20)) + 270 * Real.log ((1 - p) / (9 / 20)) := by
  rw [coinData_binomial_logLik_eq hp.1 hp.2,
    coinData_binomial_logLik_eq (by norm_num) (by norm_num),
    show (1 - 11 / 20 : ℝ) = 9 / 20 by norm_num,
    Real.log_div hp.1.ne' (by norm_num),
    Real.log_div (sub_pos.mpr hp.2).ne' (by norm_num)]
  ring

/-- Maximum likelihood inequality for the Example 4.1 coin-toss dataset (`![20, 63, 84, 33]`):
among all binomial success probabilities `p ∈ (0, 1)`, the empirical proportion `p = 11 / 20 = 0.55`
maximizes the binomial log-likelihood. -/
theorem coinData_binomial_mle_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ k : Fin 4, (![20, 63, 84, 33] : Fin 4 → ℝ) k *
      Real.log (((3 : ℕ).choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (3 - k.val))) ≤
      (∑ k : Fin 4, (![20, 63, 84, 33] : Fin 4 → ℝ) k *
        Real.log (((3 : ℕ).choose k.val : ℝ) * (11 / 20 : ℝ) ^ k.val *
          (1 - 11 / 20 : ℝ) ^ (3 - k.val))) := by
  have h1 : Real.log (p / (11 / 20)) ≤ p / (11 / 20) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp.1 (by norm_num))
  have h2 : Real.log ((1 - p) / (9 / 20)) ≤ (1 - p) / (9 / 20) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp.2) (by norm_num))
  linarith [coinData_binomial_logLik_sub hp]

/-- Uniqueness of the binomial maximum likelihood estimate `p = 11 / 20 = 0.55` for the Example 4.1
coin-toss dataset (`![20, 63, 84, 33]`) on `(0, 1)`. -/
theorem coinData_binomial_mle_eq_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ k : Fin 4, (![20, 63, 84, 33] : Fin 4 → ℝ) k *
      Real.log (((3 : ℕ).choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (3 - k.val))) =
      (∑ k : Fin 4, (![20, 63, 84, 33] : Fin 4 → ℝ) k *
        Real.log (((3 : ℕ).choose k.val : ℝ) * (11 / 20 : ℝ) ^ k.val *
          (1 - 11 / 20 : ℝ) ^ (3 - k.val))) ↔
      p = 11 / 20 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  have hdiv_ne : p / (11 / 20) ≠ 1 := fun hdiv ↦ hne ((div_eq_one_iff_eq (by norm_num)).mp hdiv)
  have h1 : Real.log (p / (11 / 20)) < p / (11 / 20) - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hp.1 (by norm_num)) hdiv_ne
  have h2 : Real.log ((1 - p) / (9 / 20)) ≤ (1 - p) / (9 / 20) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp.2) (by norm_num))
  linarith [coinData_binomial_logLik_sub hp]

/-! #### Failure-time Weibull candidates and crab-width Weibull vs. log-normal candidates -/

/-- The maximum-likelihood Weibull density `weibull2PDFReal 1.5487 0.0166` for the failure-time
dataset is a supported probability density on `(0, +∞)`. -/
theorem isSupportedPDF_weibull2PDFReal_failure_mle :
    IsSupportedPDF (weibull2PDFReal 1.5487 0.0166) (Set.Ioi 0) :=
  isSupportedPDF_weibull2PDFReal (by norm_num) (by norm_num)

/-- The alternative Weibull density `weibull2PDFReal 1.6 0.0127` for the failure-time dataset is a
supported probability density on `(0, +∞)`. -/
theorem isSupportedPDF_weibull2PDFReal_failure_alt :
    IsSupportedPDF (weibull2PDFReal 1.6 0.0127) (Set.Ioi 0) :=
  isSupportedPDF_weibull2PDFReal (by norm_num) (by norm_num)

/-- Equal-KL dispersion tie-breaker on the failure-time Weibull candidates (`K₁ = K₂ = 0.0990`,
`VarK₁ = 0.3350 > VarK₂ = 0.2936`): for every threshold `r > 0.0990`, the lower-dispersion
candidate achieves a strictly larger standardized score. -/
theorem klStandardizedScore_failure_weibull_lt {r : ℝ} (hr : 0.0990 < r) :
    klStandardizedScore r 0.0990 0.3350 < klStandardizedScore r 0.0990 0.2936 :=
  (klStandardizedScore_lt_iff_of_left_eq rfl hr (by norm_num) (by norm_num)).mpr (by norm_num)

/-- The maximum-likelihood Weibull density `weibull2PDFReal 5.6162 1.1953e-9` for the female crab
width dataset is a supported probability density on `(0, +∞)`. -/
theorem isSupportedPDF_weibull2PDFReal_crab :
    IsSupportedPDF (weibull2PDFReal 5.6162 1.1953e-9) (Set.Ioi 0) :=
  isSupportedPDF_weibull2PDFReal (by norm_num) (by norm_num)

/-- The maximum-likelihood log-normal density `logNormalPDFReal 3.5559 (0.2192 ^ 2)` for the female
crab width dataset is a supported probability density on `(0, +∞)`. -/
theorem isSupportedPDF_logNormalPDFReal_crab :
    IsSupportedPDF (TauCeti.Probability.logNormalPDFReal 3.5559 ((0.2192 : ℝ≥0) ^ 2))
      (Set.Ioi 0) :=
  isSupportedPDF_logNormalPDFReal 3.5559 (by norm_num)

/-- Adaptive mean-variance selection inequality on the crab-width Weibull (`K₁ = 0.0381`,
`VarK₁ = 0.1148`) and log-normal (`K₂ = 0.0420`, `VarK₂ = 0.0924`) candidates:
`0.0420 < (2 - √(0.0924 / 0.1148)) * 0.0381`, selecting the log-normal model. -/
theorem crab_logNormal_kl_lt_adaptive_bound :
    (0.0420 : ℝ) < (2 - Real.sqrt (0.0924 / 0.1148)) * 0.0381 := by
  have hsqrt : Real.sqrt (0.0924 / 0.1148) < 114 / 127 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Standardized-score form of the crab-width model selection at the adaptive threshold
`r = 2 * 0.0381`: the log-normal candidate achieves a strictly larger standardized score than the
Weibull candidate. -/
theorem klStandardizedScore_crab_weibull_lt_logNormal :
    klStandardizedScore (2 * 0.0381) 0.0381 0.1148 <
      klStandardizedScore (2 * 0.0381) 0.0420 0.0924 :=
  (klStandardizedScore_two_mul_lt_iff (by norm_num) (by norm_num)).mpr
    crab_logNormal_kl_lt_adaptive_bound

end Papers.arxiv_2106_12292

end
