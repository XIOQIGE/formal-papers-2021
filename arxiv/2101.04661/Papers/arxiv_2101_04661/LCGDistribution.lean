module

public import PaperLib.Statistics.Survival.MonotoneHazard
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Beta.PDF
public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density

/-!
# The Lindley--Gamma Conditional Convolution (LCG) Distribution

Formalization of the one-parameter Lindley--Gamma conditional convolution distribution
$\mathrm{LCG}(\beta)$ on $(0, 1)$ introduced in Section 3.2 (Distribution 8) and studied in
Section 4 of Aniket Biswas and Subrata Chakraborty, *A new method for constructing continuous
distributions on the unit interval* (`arXiv:2101.04661v1`).

## Main declarations

- `lcgPDFReal`, `lcgPDF`, `lcgMeasure`: real-valued density, `ℝ≥0∞`-valued density, and probability
  measure of $\mathrm{LCG}(\beta)$.
- `lcgPDFReal_eq_beta_mixture`, `lcgMixtureWeights`, `lcgMeasure_eq_finiteMixtureMeasure`:
  two-component finite mixture representation via $\mathrm{Beta}(1, \beta)$ and
  $\mathrm{Beta}(2, \beta)$.
- `cdf_lcgMeasure_of_mem_Ioo`, `lcgHazardRate`, `isIFR_lcgMeasure`, `isNBU_lcgMeasure`:
  cumulative distribution, survival, hazard rate, and `IsIFR` / `IsNBU` aging properties.
- `integral_id_lcgMeasure`, `variance_id_lcgMeasure`: closed-form mean and variance of
  $\mathrm{LCG}(\beta)$.
- `lcgInvCDF`, `hasLaw_lcgInvCDF_of_uniform`: inverse cumulative distribution function and
  inverse-transform sampling from the standard uniform law.
- `lcgSampleMean`, `lcgMME`, `existsUnique_pos_lcg_mme`: method-of-moments estimator and unique
  positive root of the quadratic moment equation.
- `lcgLogLikelihood`, `lcgNegLogMean`, `deriv_lcgLogLikelihood_eq_zero_iff`,
  `strictConcaveOn_lcgLogLikelihood`, `lcgMLE`, `isMaxOn_lcgLogLikelihood_lcgMLE`:
  log-likelihood, score derivative, cubic score equation, strict concavity, and unique global
  maximum likelihood estimator on $(0, \infty)$.
- `deriv_lcgLogLikelihood_ne_zero_of_paper_quadratic`,
  `exists_sample_no_pos_root_paper_quadratic`: formalization notes witnessing the algebraic
  discrepancy between the quadratic display in `\label{eq:mle2}` and the exact cubic score
  equation obtained by differentiating `\label{mle1}`.

## Source correspondence

Cited from `Version_1.tex` (`arXiv:2101.04661v1`):
- `\label{eq:flg}` (Section 3.2, Distribution 8): `lcgPDFReal`, `lcgPDF`, `lcgMeasure`,
  `lcgPDFReal_eq_beta_mixture`, `lcgMixtureWeights`, `lcgMeasure_eq_finiteMixtureMeasure`,
  `isProbabilityMeasure_lcgMeasure`, `support_lcgMeasure`.
- `\label{eq:Flg}` (Section 4): `cdf_lcgMeasure_of_nonpos`, `cdf_lcgMeasure_of_one_le`,
  `cdf_lcgMeasure_of_mem_Ioo`, `cdf_lcgMeasure_of_mem_Icc`, `continuous_cdf_lcgMeasure`,
  `strictMonoOn_cdf_lcgMeasure`, `hasDerivAt_cdf_lcgMeasure`.
- `\label{eq:hlg}` (Section 4): `lcgHazardRate`, `lcgPDFReal_div_survivalFun_eq_lcgHazardRate`,
  `hasDerivAt_cumHazardFun_lcgMeasure`, `strictMonoOn_lcgHazardRate`, `isIFR_lcgMeasure`,
  `isNBU_lcgMeasure`.
- Section 4, mean and variance display (line 280): `integral_id_lcgMeasure`,
  `variance_id_lcgMeasure`.
- `\label{eq:Flgv}` (Section 4.1): `cdf_lcgMeasure_eq_iff`, `existsUnique_lcg_inv_cdf`,
  `lcgInvCDF`, `lcgInvCDF_spec`, `cdf_lcgMeasure_lcgInvCDF`, `lcgInvCDF_cdf_lcgMeasure`,
  `hasLaw_lcgInvCDF_of_uniform`.
- `\label{eq:mme1}`, `\label{eq:mme2}` (Section 4.2): `lcgSampleMean`, `lcg_mme_eq_quadratic_iff`,
  `lcgMME`, `lcgMME_pos`, `lcgMME_mean_eq`, `lcgMME_quadratic_eq_zero`,
  `existsUnique_pos_lcg_mme`.
- `\label{mle1}`, `\label{eq:mle2}` (Section 4.2): `lcgLogLikelihood`, `lcgLogLikelihood_eq`,
  `lcgNegLogMean`, `hasDerivAt_lcgLogLikelihood`, `deriv_lcgLogLikelihood_eq_zero_iff`,
  `strictConcaveOn_lcgLogLikelihood`, `existsUnique_pos_lcg_mle_cubic`, `lcgMLE`,
  `isMaxOn_lcgLogLikelihood_lcgMLE`, `deriv_lcgLogLikelihood_ne_zero_of_paper_quadratic`,
  `exists_sample_no_pos_root_paper_quadratic`.

## Formalization notes

In Section 4.2, differentiating $l(\beta \mid \bm{u})$ in `\label{mle1}` with respect to
$\beta > 0$ gives
$\frac{1}{n} l'(\beta \mid \bm{u}) = \frac{1}{\beta} + \frac{1}{1 + \beta} -
\frac{1}{2 + \beta} - T(\bm{u})$,
where $T(\bm{u}) = -\frac{1}{n} \sum_{i=1}^n \log(1 - u_i) > 0$. Clearing the common denominator
$\beta(1 + \beta)(2 + \beta)$ yields the cubic score equation
$T(\bm{u}) \beta^3 + (3 T(\bm{u}) - 1) \beta^2 + (2 T(\bm{u}) - 4) \beta - 2 = 0$,
whereas `\label{eq:mle2}` displays the quadratic equation
$T(\bm{u}) \beta^2 + (3 T(\bm{u}) - 1) \beta + (2 T(\bm{u}) - 4) = 0$ (dividing the polynomial
part by $\beta$ and omitting $-2$). We formalize the exact cubic score equation and unique global
MLE in `deriv_lcgLogLikelihood_eq_zero_iff` and `lcgMLE`, together with two statement-discrepancy
witnesses (`deriv_lcgLogLikelihood_ne_zero_of_paper_quadratic` and
`exists_sample_no_pos_root_paper_quadratic`).
-/

public section

open Convexity Filter Function MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2101_04661

/-! ### Section 3.2 (Distribution 8): LCG density, measure, and two-Beta mixture -/

section DensityAndMixture

/-- Real-valued density of $\mathrm{LCG}(\beta)$ on $(0, 1)$, equal to
$\frac{\beta(1 + \beta)}{2 + \beta} (1 + u) (1 - u)^{\beta - 1}$ for $u \in (0, 1)$ and $0$ else. -/
noncomputable def lcgPDFReal (β u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then (β * (1 + β) / (2 + β)) * (1 + u) * (1 - u) ^ (β - 1) else 0

/-- Definitional expansion of `lcgPDFReal`. -/
theorem lcgPDFReal_def (β u : ℝ) : lcgPDFReal β u =
    if u ∈ Set.Ioo (0 : ℝ) 1 then (β * (1 + β) / (2 + β)) * (1 + u) * (1 - u) ^ (β - 1) else 0 :=
  by rfl

/-- Outside `(0, 1)`, `lcgPDFReal β u` vanishes. -/
@[simp, grind =]
theorem lcgPDFReal_of_notMem_Ioo {β u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) : lcgPDFReal β u = 0 := by
  rw [lcgPDFReal_def, ite_eq_right hu]

/-- Evaluation of `lcgPDFReal β u` on `(0, 1)`. -/
theorem lcgPDFReal_of_mem_Ioo {β u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    lcgPDFReal β u = (β * (1 + β) / (2 + β)) * (1 + u) * (1 - u) ^ (β - 1) := by
  rw [lcgPDFReal_def, ite_eq_left hu]

/-- For $\beta > 0$, `lcgPDFReal β` is nonnegative everywhere on `ℝ`. -/
theorem lcgPDFReal_nonneg {β : ℝ} (hβ : 0 < β) (u : ℝ) : 0 ≤ lcgPDFReal β u := by
  rw [lcgPDFReal_def]; split_ifs with hu
  · have : 0 < 1 + u := by linarith [hu.1]
    have : 0 ≤ 1 - u := by linarith [hu.2]
    positivity
  · exact le_rfl

/-- For $\beta > 0$ and $u \in (0, 1)$, `lcgPDFReal β u` is strictly positive. -/
theorem lcgPDFReal_pos {β u : ℝ} (hβ : 0 < β) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < lcgPDFReal β u := by
  rw [lcgPDFReal_of_mem_Ioo hu]
  have : 0 < 1 + u := by linarith [hu.1]
  have : 0 < 1 - u := by linarith [hu.2]
  positivity

/-- `lcgPDFReal β` is continuous on `(0, 1)`. -/
theorem continuousOn_lcgPDFReal (β : ℝ) : ContinuousOn (lcgPDFReal β) (Set.Ioo (0 : ℝ) 1) := by
  refine ContinuousOn.congr ?_ (fun u hu ↦ lcgPDFReal_of_mem_Ioo hu)
  exact ((continuousOn_const.mul (continuousOn_const.add continuousOn_id)).mul
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ hu ↦ Or.inl (sub_pos.mpr hu.2).ne'))

/-- `lcgPDFReal β` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_lcgPDFReal (β : ℝ) : Measurable (lcgPDFReal β) := by
  rw [funext (lcgPDFReal_def β)]; exact Measurable.ite measurableSet_Ioo (by fun_prop) (by fun_prop)

/-- `ℝ≥0∞`-valued probability density function of $\mathrm{LCG}(\beta)$. -/
noncomputable def lcgPDF (β u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (lcgPDFReal β u)

/-- Definitional expansion of `lcgPDF`. -/
theorem lcgPDF_def (β u : ℝ) : lcgPDF β u = ENNReal.ofReal (lcgPDFReal β u) := by rfl

/-- `lcgPDF β` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_lcgPDF (β : ℝ) : Measurable (lcgPDF β) :=
  (measurable_lcgPDFReal β).ennreal_ofReal

/-- Probability measure on `ℝ` with density `lcgPDF β` with respect to Lebesgue measure. -/
noncomputable def lcgMeasure (β : ℝ) : Measure ℝ := volume.withDensity (lcgPDF β)

/-- Definitional expansion of `lcgMeasure`. -/
theorem lcgMeasure_def (β : ℝ) : lcgMeasure β = volume.withDensity (lcgPDF β) := by rfl

/-- Two-Beta mixture decomposition of `lcgPDFReal`: for $\beta > 0$ and $u \in \mathbb{R}$,
$f_U(u) = \frac{1 + \beta}{2 + \beta} f_{\mathrm{Beta}(1, \beta)}(u) +
\frac{1}{2 + \beta} f_{\mathrm{Beta}(2, \beta)}(u)$. -/
theorem lcgPDFReal_eq_beta_mixture {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    lcgPDFReal β u =
      ((1 + β) / (2 + β)) * betaPDFReal 1 β u + (1 / (2 + β)) * betaPDFReal 2 β u := by
  have hb1 : beta 1 β = 1 / β := beta_one_left hβ
  have hb2 : beta 2 β = 1 / (β * (1 + β)) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, beta_add_one_left one_ne_zero (by positivity), hb1]
    field_simp
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [lcgPDFReal_of_mem_Ioo hu, betaPDFReal, betaPDFReal,
      ite_eq_left ⟨hu.1, hu.2⟩, ite_eq_left ⟨hu.1, hu.2⟩, hb1, hb2,
      show u ^ ((1 : ℝ) - 1) = 1 by norm_num,
      show u ^ ((2 : ℝ) - 1) = u by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]]
    field_simp
  · have hnot : ¬ (0 < u ∧ u < 1) := hu
    rw [lcgPDFReal_of_notMem_Ioo hu, betaPDFReal, betaPDFReal, ite_eq_right hnot, ite_eq_right hnot]
    ring

/-- Mixing weights $\left(\frac{1 + \beta}{2 + \beta}, \frac{1}{2 + \beta}\right)$ in
`StdSimplex ℝ≥0 (Fin 2)` representing $\mathrm{LCG}(\beta)$ as a two-Beta mixture. -/
noncomputable def lcgMixtureWeights (β : ℝ) (hβ : 0 < β) : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm
    ![Real.toNNReal ((1 + β) / (2 + β)), Real.toNNReal (1 / (2 + β))]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    apply NNReal.coe_injective; push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]; field_simp; ring

/-- First mixing weight $\frac{1 + \beta}{2 + \beta}$ of `lcgMixtureWeights`. -/
@[simp, grind =]
theorem lcgMixtureWeights_zero (β : ℝ) (hβ : 0 < β) :
    (lcgMixtureWeights β hβ).weights 0 = ⟨(1 + β) / (2 + β), by positivity⟩ := by
  apply Subtype.ext; change ((lcgMixtureWeights β hβ).weights 0 : ℝ) = (1 + β) / (2 + β)
  simp only [lcgMixtureWeights, Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero]
  exact Real.coe_toNNReal _ (by positivity)

/-- Second mixing weight $\frac{1}{2 + \beta}$ of `lcgMixtureWeights`. -/
@[simp, grind =]
theorem lcgMixtureWeights_one (β : ℝ) (hβ : 0 < β) :
    (lcgMixtureWeights β hβ).weights 1 = ⟨1 / (2 + β), by positivity⟩ := by
  apply Subtype.ext; change ((lcgMixtureWeights β hβ).weights 1 : ℝ) = 1 / (2 + β)
  simp only [lcgMixtureWeights, Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact Real.coe_toNNReal _ (by positivity)

/-- Representation of `lcgMeasure β` ($\beta > 0$) as the two-component finite mixture of
`betaMeasure 1 β` and `betaMeasure 2 β` with weights `lcgMixtureWeights β hβ`. -/
theorem lcgMeasure_eq_finiteMixtureMeasure {β : ℝ} (hβ : 0 < β) :
    lcgMeasure β = TauCeti.Probability.finiteMixtureMeasure (lcgMixtureWeights β hβ)
      ![betaMeasure 1 β, betaMeasure 2 β] := by
  rw [lcgMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal 1 β,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal 2 β,
    ← withDensity_smul _ (measurable_betaPDFReal 1 β).ennreal_ofReal,
    ← withDensity_smul _ (measurable_betaPDFReal 2 β).ennreal_ofReal,
    ← withDensity_add_left ((measurable_betaPDFReal 1 β).ennreal_ofReal.const_smul _)]
  congr 1 with u
  rw [lcgPDF_def, lcgPDFReal_eq_beta_mixture hβ u, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hw0 : ((lcgMixtureWeights β hβ).weights 0 : ℝ≥0∞) = ENNReal.ofReal ((1 + β) / (2 + β)) := by
    rw [← ENNReal.ofReal_coe_nnreal, lcgMixtureWeights_zero β hβ]; rfl
  have hw1 : ((lcgMixtureWeights β hβ).weights 1 : ℝ≥0∞) = ENNReal.ofReal (1 / (2 + β)) := by
    rw [← ENNReal.ofReal_coe_nnreal, lcgMixtureWeights_one β hβ]; rfl
  have hnn1 : 0 ≤ ((1 + β) / (2 + β)) * betaPDFReal 1 β u :=
    mul_nonneg (by positivity) (TauCeti.Probability.betaPDFReal_nonneg zero_lt_one hβ u)
  rw [hw0, hw1, ENNReal.ofReal_add hnn1 (mul_nonneg (by positivity)
      (TauCeti.Probability.betaPDFReal_nonneg zero_lt_two hβ u)),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]

/-- For $\beta > 0$, `lcgMeasure β` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_lcgMeasure {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (lcgMeasure β) := by
  rw [lcgMeasure_eq_finiteMixtureMeasure hβ]
  let hK : ∀ i : Fin 2, IsProbabilityMeasure (![betaMeasure 1 β, betaMeasure 2 β] i) :=
    Fin.forall_fin_two.mpr ⟨isProbabilityMeasureBeta zero_lt_one hβ,
      isProbabilityMeasureBeta zero_lt_two hβ⟩
  exact @TauCeti.Probability.isProbabilityMeasure_finiteMixtureMeasure _ _ _ _ _ _ hK

/-- `lcgMeasure β` assigns zero mass to the complement of `(0, 1)`. -/
theorem lcgMeasure_compl_Ioo (β : ℝ) : lcgMeasure β (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [lcgMeasure_def, withDensity_apply _ measurableSet_Ioo.compl,
    lintegral_eq_zero_iff (measurable_lcgPDF β), Filter.EventuallyEq,
    ae_restrict_iff' measurableSet_Ioo.compl]
  exact Eventually.of_forall fun u hu ↦ by
    rw [Pi.zero_apply, lcgPDF_def, lcgPDFReal_of_notMem_Ioo hu, ENNReal.ofReal_zero]

/-- Almost every point under `lcgMeasure β` lies in `(0, 1)`. -/
theorem ae_mem_Ioo_lcgMeasure (β : ℝ) : ∀ᵐ u ∂lcgMeasure β, u ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_iff.mpr (lcgMeasure_compl_Ioo β)

/-- `lcgMeasure β` has no atoms (`NullSingletonClass`). -/
instance instNullSingletonClassLcgMeasure (β : ℝ) : NullSingletonClass (lcgMeasure β) := by
  rw [lcgMeasure_def]; infer_instance

/-- For $\beta > 0$, the topological support of `lcgMeasure β` is `[0, 1]`. -/
theorem support_lcgMeasure {β : ℝ} (hβ : 0 < β) : (lcgMeasure β).support = Set.Icc 0 1 := by
  have hsupp : Function.support (lcgPDF β) = Set.Ioo 0 1 := by
    ext u; rw [Function.mem_support, lcgPDF_def, ENNReal.ofReal_ne_zero_iff]
    refine ⟨fun h ↦ ?_, fun hu ↦ lcgPDFReal_pos hβ hu⟩
    by_contra hu; exact lt_irrefl 0 (lcgPDFReal_of_notMem_Ioo hu ▸ h)
  rw [lcgMeasure_def, Measure.support_withDensity_eq_closure (measurable_lcgPDF β) isOpen_Ioo hsupp,
    closure_Ioo zero_ne_one]

/-- Any random variable with law `lcgMeasure β` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_lcgMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {β : ℝ} (hX : HasLaw X (lcgMeasure β) P) : HasPDF X P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_lcgPDF β).aemeasurable
    (by rwa [lcgMeasure_def] at hX)

/-- The Lebesgue density of a variable with law `lcgMeasure β` agrees a.e. with `lcgPDF β`. -/
theorem pdf_eq_lcgPDF_of_hasLaw_lcgMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {β : ℝ} (hX : HasLaw X (lcgMeasure β) P) : pdf X P =ᵐ[volume] lcgPDF β :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_lcgPDF β).aemeasurable
    (by rwa [lcgMeasure_def] at hX)

end DensityAndMixture

/-! ### Section 4: CDF, survival function, hazard rate, and IFR aging -/

section CDFAndHazard

/-- Below `0`, `cdf (lcgMeasure β)` ($\beta > 0$) vanishes. -/
theorem cdf_lcgMeasure_of_nonpos {β u : ℝ} (hβ : 0 < β) (hu : u ≤ 0) :
    cdf (lcgMeasure β) u = 0 := by
  let _ : IsProbabilityMeasure (lcgMeasure β) := isProbabilityMeasure_lcgMeasure hβ
  exact Measure.cdf_eq_zero_of_ae_lt (lcgMeasure β)
    ((ae_mem_Ioo_lcgMeasure β).mono fun _ hx ↦ hu.trans_lt hx.1)

/-- From `1` onward, `cdf (lcgMeasure β)` ($\beta > 0$) equals `1`. -/
theorem cdf_lcgMeasure_of_one_le {β u : ℝ} (hβ : 0 < β) (hu : 1 ≤ u) :
    cdf (lcgMeasure β) u = 1 := by
  let _ : IsProbabilityMeasure (lcgMeasure β) := isProbabilityMeasure_lcgMeasure hβ
  exact Measure.cdf_eq_one_of_ae_le (lcgMeasure β)
    ((ae_mem_Ioo_lcgMeasure β).mono fun _ hx ↦ hx.2.le.trans hu)

/-- `cdf (lcgMeasure β)` ($\beta > 0$) is continuous on `ℝ`. -/
theorem continuous_cdf_lcgMeasure {β : ℝ} (hβ : 0 < β) : Continuous (cdf (lcgMeasure β)) := by
  let _ : IsProbabilityMeasure (lcgMeasure β) := isProbabilityMeasure_lcgMeasure hβ
  exact Measure.continuous_cdf_of_noAtoms (lcgMeasure β)

/-- `cdf (lcgMeasure β)` ($\beta > 0$) is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_cdf_lcgMeasure {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (cdf (lcgMeasure β)) (Set.Icc 0 1) := by
  let _ : IsProbabilityMeasure (lcgMeasure β) := isProbabilityMeasure_lcgMeasure hβ
  exact Measure.strictMonoOn_cdf_of_subset_support (lcgMeasure β) ordConnected_Icc
    (by rw [support_lcgMeasure hβ])

/-- On `(0, 1)`, `cdf (lcgMeasure β)` ($\beta > 0$) has derivative `lcgPDFReal β u`. -/
theorem hasDerivAt_cdf_lcgMeasure {β u : ℝ} (hβ : 0 < β) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (cdf (lcgMeasure β)) (lcgPDFReal β u) u := by
  let _ : IsProbabilityMeasure (lcgMeasure β) := isProbabilityMeasure_lcgMeasure hβ
  have hμ : lcgMeasure β = volume.withDensity fun t ↦ ENNReal.ofReal (lcgPDFReal β t) := by
    rw [lcgMeasure_def]; rfl
  exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ
    (measurable_lcgPDFReal β).aemeasurable (ae_of_all _ (lcgPDFReal_nonneg hβ))
    ((continuousOn_lcgPDFReal β).continuousAt (Ioo_mem_nhds hu.1 hu.2))

private lemma hasDerivAt_lcgAntideriv (β : ℝ) {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun x ↦ 1 - (1 - x) ^ β * (2 + β + x * β) / (2 + β))
      ((β * (1 + β) / (2 + β)) * (1 + u) * (1 - u) ^ (β - 1)) u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  have hd1 : HasDerivAt (fun x ↦ (1 - x) ^ β) (-β * (1 - u) ^ (β - 1)) u := by
    convert ((hasDerivAt_id' u).const_sub (1 : ℝ)).rpow_const (p := β) (Or.inl h1u.ne') using 1
    ring
  have hd2 : HasDerivAt (fun x ↦ 2 + β + x * β) β u := by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const β).const_add (2 + β)
  convert ((hd1.mul hd2).div_const (2 + β)).const_sub (1 : ℝ) using 1
  have hpow : (1 - u) ^ β = (1 - u) ^ (β - 1) * (1 - u) := by
    conv_lhs => rw [show β = (β - 1) + 1 by ring]
    rw [Real.rpow_add_one h1u.ne']
  rw [hpow]; ring

/-- Cumulative distribution function of $\mathrm{LCG}(\beta)$ ($\beta > 0$) on $[0, 1]$:
$F_U(u) = 1 - \frac{(1 - u)^\beta (2 + \beta + u\beta)}{2 + \beta}$. -/
theorem cdf_lcgMeasure_of_mem_Icc {β u : ℝ} (hβ : 0 < β) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    cdf (lcgMeasure β) u = 1 - (1 - u) ^ β * (2 + β + u * β) / (2 + β) := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [cdf_lcgMeasure_of_nonpos hβ le_rfl]
    simp only [sub_zero, Real.one_rpow, one_mul, zero_mul, add_zero]; field_simp; ring
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [cdf_lcgMeasure_of_one_le hβ le_rfl, sub_self, Real.zero_rpow hβ.ne']; ring
  set g : ℝ → ℝ := fun x ↦ 1 - (1 - x) ^ β * (2 + β + x * β) / (2 + β)
  set h : ℝ → ℝ := fun x ↦ cdf (lcgMeasure β) x - g x
  have hcont_g : ContinuousOn g (Set.Icc 0 u) := by
    refine continuousOn_const.sub (((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) |>.div_const (2 + β))
    exact fun x hx ↦ Or.inl (by linarith [hx.2, hu1] : 1 - x ≠ 0)
  have hderiv0 : ∀ x ∈ Set.Ioo 0 u, HasDerivAt h 0 x := fun x hx ↦ by
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hu1⟩
    have hd := (hasDerivAt_cdf_lcgMeasure hβ hxIoo).sub (hasDerivAt_lcgAntideriv β hxIoo.2)
    rwa [lcgPDFReal_of_mem_Ioo hxIoo, sub_self] at hd
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) hu0
    ((continuous_cdf_lcgMeasure hβ).continuousOn.sub hcont_g) hderiv0
  have hg0 : g 0 = 0 := by
    simp only [g, sub_zero, Real.one_rpow, one_mul, zero_mul, add_zero]; field_simp; ring
  have hh0 : h 0 = 0 := by simp [h, cdf_lcgMeasure_of_nonpos hβ le_rfl, hg0]
  rw [hh0, sub_zero, eq_comm, div_eq_zero_iff] at hc
  exact sub_eq_zero.mp (hc.resolve_right (sub_ne_zero.mpr hu0.ne'))

/-- Cumulative distribution function of $\mathrm{LCG}(\beta)$ ($\beta > 0$) on $(0, 1)$:
$F_U(u) = 1 - \frac{(1 - u)^\beta (2 + \beta + u\beta)}{2 + \beta}$. -/
theorem cdf_lcgMeasure_of_mem_Ioo {β u : ℝ} (hβ : 0 < β) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (lcgMeasure β) u = 1 - (1 - u) ^ β * (2 + β + u * β) / (2 + β) :=
  cdf_lcgMeasure_of_mem_Icc hβ ⟨hu.1.le, hu.2.le⟩

/-- Below `0`, `survivalFun (lcgMeasure β)` ($\beta > 0$) equals `1`. -/
theorem survivalFun_lcgMeasure_of_nonpos {β u : ℝ} (hβ : 0 < β) (hu : u ≤ 0) :
    survivalFun (lcgMeasure β) u = 1 := by
  rw [survivalFun_def, cdf_lcgMeasure_of_nonpos hβ hu, sub_zero]

/-- From `1` onward, `survivalFun (lcgMeasure β)` ($\beta > 0$) vanishes. -/
theorem survivalFun_lcgMeasure_of_one_le {β u : ℝ} (hβ : 0 < β) (hu : 1 ≤ u) :
    survivalFun (lcgMeasure β) u = 0 := by
  rw [survivalFun_def, cdf_lcgMeasure_of_one_le hβ hu, sub_self]

/-- On `(0, 1)`, `survivalFun (lcgMeasure β)` ($\beta > 0$) equals
$\frac{(1 - u)^\beta (2 + \beta + u\beta)}{2 + \beta}$. -/
theorem survivalFun_lcgMeasure_of_mem_Ioo {β u : ℝ} (hβ : 0 < β) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    survivalFun (lcgMeasure β) u = (1 - u) ^ β * (2 + β + u * β) / (2 + β) := by
  rw [survivalFun_def, cdf_lcgMeasure_of_mem_Ioo hβ hu, sub_sub_cancel]

/-- For $\beta > 0$, `survivalFun (lcgMeasure β) u` is strictly positive if and only if $u < 1$. -/
theorem survivalFun_lcgMeasure_pos_iff {β u : ℝ} (hβ : 0 < β) :
    0 < survivalFun (lcgMeasure β) u ↔ u < 1 := by
  let _ : IsProbabilityMeasure (lcgMeasure β) := isProbabilityMeasure_lcgMeasure hβ
  rw [survivalFun_pos_iff_cdf_lt_one,
    Measure.cdf_lt_one_iff_of_support_eq_Icc (lcgMeasure β) (support_lcgMeasure hβ)]

/-- Closed-form hazard rate of $\mathrm{LCG}(\beta)$ on $(0, 1)$:
$h(u) = \frac{\beta(1 + \beta)}{2 + \beta + u\beta} \cdot \frac{1 + u}{1 - u}$. -/
noncomputable def lcgHazardRate (β u : ℝ) : ℝ :=
  (β * (1 + β) / (2 + β + u * β)) * ((1 + u) / (1 - u))

/-- Definitional expansion of `lcgHazardRate`. -/
theorem lcgHazardRate_def (β u : ℝ) :
    lcgHazardRate β u = (β * (1 + β) / (2 + β + u * β)) * ((1 + u) / (1 - u)) := by rfl

/-- On `(0, 1)`, `lcgPDFReal β u / survivalFun (lcgMeasure β) u` equals `lcgHazardRate β u`. -/
theorem lcgPDFReal_div_survivalFun_eq_lcgHazardRate {β u : ℝ} (hβ : 0 < β)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    lcgPDFReal β u / survivalFun (lcgMeasure β) u = lcgHazardRate β u := by
  rw [lcgPDFReal_of_mem_Ioo hu, survivalFun_lcgMeasure_of_mem_Ioo hβ hu, lcgHazardRate_def]
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h2b : 0 < 2 + β := by positivity
  have hden : 0 < 2 + β + u * β := by nlinarith [hu.1]
  have hpow : (1 - u) ^ β = (1 - u) ^ (β - 1) * (1 - u) := by
    conv_lhs => rw [show β = (β - 1) + 1 by ring]
    rw [Real.rpow_add_one h1u.ne']
  have hrpos : 0 < (1 - u) ^ (β - 1) := Real.rpow_pos_of_pos h1u _
  rw [hpow]; field_simp [h1u.ne', h2b.ne', hden.ne', hrpos.ne']

/-- On `(0, 1)`, `cumHazardFun (lcgMeasure β)` ($\beta > 0$) has derivative `lcgHazardRate β u`. -/
theorem hasDerivAt_cumHazardFun_lcgMeasure {β u : ℝ} (hβ : 0 < β) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (cumHazardFun (lcgMeasure β)) (lcgHazardRate β u) u := by
  rw [← lcgPDFReal_div_survivalFun_eq_lcgHazardRate hβ hu]
  exact hasDerivAt_cumHazardFun (hasDerivAt_cdf_lcgMeasure hβ hu)
    ((survivalFun_lcgMeasure_pos_iff hβ).mpr hu.2)

/-- For $\beta > 0$, `lcgHazardRate β` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_lcgHazardRate {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (lcgHazardRate β) (Set.Ico (0 : ℝ) 1) := by
  intro u hu v hv huv
  rw [lcgHazardRate_def, lcgHazardRate_def]
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
  have hdu : 0 < 2 + β + u * β := by nlinarith [hu.1]
  have hdv : 0 < 2 + β + v * β := by nlinarith [hv.1]
  rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ (mul_pos hdu hu1) (mul_pos hdv hv1)]
  have hdiff :
      β * (1 + β) * (1 + v) * ((2 + β + u * β) * (1 - u)) -
        β * (1 + β) * (1 + u) * ((2 + β + v * β) * (1 - v)) =
      β * (1 + β) * (v - u) * (4 + β * (1 + (u + v + u * v))) := by ring
  have huv_pos : 0 < v - u := sub_pos.mpr huv
  have hfac : 0 < 4 + β * (1 + (u + v + u * v)) := by nlinarith [hu.1, hv.1]
  linarith [show 0 < β * (1 + β) * (v - u) * (4 + β * (1 + (u + v + u * v))) by positivity]

/-- For $\beta > 0$, `lcgMeasure β` has increasing failure rate (`IsIFR`). -/
theorem isIFR_lcgMeasure {β : ℝ} (hβ : 0 < β) : IsIFR (lcgMeasure β) := by
  let _ : IsProbabilityMeasure (lcgMeasure β) := isProbabilityMeasure_lcgMeasure hβ
  rw [isIFR_iff_convexOn_cumHazardFun]
  have hdom : {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (lcgMeasure β) t} = Set.Ico 0 1 := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ico, survivalFun_lcgMeasure_pos_iff hβ]
  rw [hdom]
  have hcontS : ContinuousOn (survivalFun (lcgMeasure β)) (Set.Ico 0 1) :=
    (continuous_survivalFun_of_noAtoms (lcgMeasure β)).continuousOn
  have hcontΛ : ContinuousOn (cumHazardFun (lcgMeasure β)) (Set.Ico 0 1) := by
    rw [funext (cumHazardFun_def (lcgMeasure β))]
    exact (hcontS.log fun _ ht ↦ ((survivalFun_lcgMeasure_pos_iff hβ).mpr ht.2).ne').neg
  have hdiffΛ : DifferentiableOn ℝ (cumHazardFun (lcgMeasure β)) (interior (Set.Ico 0 1)) := by
    rw [interior_Ico]
    exact fun t ht ↦
      (hasDerivAt_cumHazardFun_lcgMeasure hβ ht).differentiableAt.differentiableWithinAt
  have hmono_deriv : MonotoneOn (deriv (cumHazardFun (lcgMeasure β))) (interior (Set.Ico 0 1)) := by
    rw [interior_Ico]; intro x hx y hy hxy
    rw [(hasDerivAt_cumHazardFun_lcgMeasure hβ hx).deriv,
      (hasDerivAt_cumHazardFun_lcgMeasure hβ hy).deriv]
    exact (strictMonoOn_lcgHazardRate hβ).monotoneOn ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  exact hmono_deriv.convexOn_of_deriv (convex_Ico 0 1) hcontΛ hdiffΛ

/-- For $\beta > 0$, `lcgMeasure β` is new-better-than-used (`IsNBU`). -/
theorem isNBU_lcgMeasure {β : ℝ} (hβ : 0 < β) : IsNBU (lcgMeasure β) := by
  let _ : IsIFR (lcgMeasure β) := isIFR_lcgMeasure hβ
  exact isNBU_of_isIFR (survivalFun_lcgMeasure_of_nonpos hβ le_rfl)

end CDFAndHazard

/-! ### Section 4: Mean and variance of the LCG distribution -/

section Moments

private lemma integral_pow_two_betaMeasure_one {β : ℝ} (hβ : 0 < β) :
    ∫ u, u ^ 2 ∂betaMeasure 1 β = 2 / ((1 + β) * (2 + β)) := by
  rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod zero_lt_one hβ 2,
    Finset.prod_range_succ, Finset.prod_range_one]
  push_cast; field_simp; ring

private lemma integral_pow_two_betaMeasure_two {β : ℝ} (hβ : 0 < β) :
    ∫ u, u ^ 2 ∂betaMeasure 2 β = 6 / ((2 + β) * (3 + β)) := by
  rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod zero_lt_two hβ 2,
    Finset.prod_range_succ, Finset.prod_range_one]
  push_cast; rw [show (2 : ℝ) + β + 1 = 3 + β by ring]; field_simp; ring

/-- Mean of $\mathrm{LCG}(\beta)$ ($\beta > 0$): $\mathbb{E}[U] = \frac{4 + \beta}{(2 + \beta)^2}$.
-/
theorem integral_id_lcgMeasure {β : ℝ} (hβ : 0 < β) :
    ∫ u, u ∂lcgMeasure β = (4 + β) / (2 + β) ^ 2 := by
  have hint : Integrable (fun u : ℝ ↦ u)
      (TauCeti.Probability.finiteMixtureMeasure (lcgMixtureWeights β hβ)
        ![betaMeasure 1 β, betaMeasure 2 β]) := by
    rw [TauCeti.Probability.integrable_finiteMixtureMeasure_iff]
    exact Fin.forall_fin_two.mpr
      ⟨fun _ ↦ by simpa using TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hβ 1,
       fun _ ↦ by simpa using TauCeti.Probability.integrable_pow_betaMeasure zero_lt_two hβ 1⟩
  rw [lcgMeasure_eq_finiteMixtureMeasure hβ, TauCeti.Probability.integral_finiteMixtureMeasure hint,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    lcgMixtureWeights_zero, lcgMixtureWeights_one, smul_eq_mul,
    TauCeti.Probability.integral_id_betaMeasure zero_lt_one hβ,
    TauCeti.Probability.integral_id_betaMeasure zero_lt_two hβ]
  change ((1 + β) / (2 + β)) * (1 / (1 + β)) + (1 / (2 + β)) * (2 / (2 + β)) =
    (4 + β) / (2 + β) ^ 2
  field_simp; ring

/-- Second raw moment of $\mathrm{LCG}(\beta)$ ($\beta > 0$):
$\mathbb{E}[U^2] = \frac{2(6 + \beta)}{(2 + \beta)^2 (3 + \beta)}$. -/
theorem integral_sq_lcgMeasure {β : ℝ} (hβ : 0 < β) :
    ∫ u, u ^ 2 ∂lcgMeasure β = 2 * (6 + β) / ((2 + β) ^ 2 * (3 + β)) := by
  have hint : Integrable (fun u : ℝ ↦ u ^ 2)
      (TauCeti.Probability.finiteMixtureMeasure (lcgMixtureWeights β hβ)
        ![betaMeasure 1 β, betaMeasure 2 β]) := by
    rw [TauCeti.Probability.integrable_finiteMixtureMeasure_iff]
    exact Fin.forall_fin_two.mpr
      ⟨fun _ ↦ TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hβ 2,
       fun _ ↦ TauCeti.Probability.integrable_pow_betaMeasure zero_lt_two hβ 2⟩
  rw [lcgMeasure_eq_finiteMixtureMeasure hβ, TauCeti.Probability.integral_finiteMixtureMeasure hint,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    lcgMixtureWeights_zero, lcgMixtureWeights_one, smul_eq_mul,
    integral_pow_two_betaMeasure_one hβ, integral_pow_two_betaMeasure_two hβ]
  change ((1 + β) / (2 + β)) * (2 / ((1 + β) * (2 + β))) +
      (1 / (2 + β)) * (6 / ((2 + β) * (3 + β))) =
    2 * (6 + β) / ((2 + β) ^ 2 * (3 + β))
  field_simp; ring

/-- Variance of $\mathrm{LCG}(\beta)$ ($\beta > 0$):
$\mathrm{Var}(U) = \frac{\beta(16 + 9\beta + \beta^2)}{(2 + \beta)^4 (3 + \beta)}$. -/
theorem variance_id_lcgMeasure {β : ℝ} (hβ : 0 < β) :
    variance id (lcgMeasure β) = β * (16 + 9 * β + β ^ 2) / ((2 + β) ^ 4 * (3 + β)) := by
  let _ : IsProbabilityMeasure (lcgMeasure β) := isProbabilityMeasure_lcgMeasure hβ
  have hmem : MemLp id 2 (lcgMeasure β) :=
    memLp_of_bounded ((ae_mem_Ioo_lcgMeasure β).mono fun _ hu ↦ ⟨hu.1.le, hu.2.le⟩)
      measurable_id.aestronglyMeasurable 2
  rw [variance_eq_sub hmem]
  have hsq : ∫ u, (id u) ^ 2 ∂lcgMeasure β = 2 * (6 + β) / ((2 + β) ^ 2 * (3 + β)) :=
    integral_sq_lcgMeasure hβ
  change (∫ u, (id u) ^ 2 ∂lcgMeasure β) - (∫ u, u ∂lcgMeasure β) ^ 2 = _
  rw [hsq, integral_id_lcgMeasure hβ]; field_simp; ring

end Moments

/-! ### Section 4.1: Generating random observations via CDF inversion -/

section InverseCDF

/-- For $\beta > 0$ and $u \in (0, 1)$, $F_U(u) = v$ is equivalent to
$(1 - u)^\beta (2 + \beta + u\beta) - (1 - v)(2 + \beta) = 0$. -/
theorem cdf_lcgMeasure_eq_iff {β : ℝ} (hβ : 0 < β) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (v : ℝ) :
    cdf (lcgMeasure β) u = v ↔
      (1 - u) ^ β * (2 + β + u * β) - (1 - v) * (2 + β) = 0 := by
  rw [cdf_lcgMeasure_of_mem_Ioo hβ hu]
  have h2b : 2 + β ≠ 0 := by positivity
  constructor <;> intro h
  · have h1 : (1 - u) ^ β * (2 + β + u * β) / (2 + β) = 1 - v := by linarith
    linarith [(div_eq_iff h2b).mp h1]
  · have h1 : (1 - u) ^ β * (2 + β + u * β) = (1 - v) * (2 + β) := by linarith
    linarith [(div_eq_iff h2b).mpr h1]

/-- For $\beta > 0$ and $v \in (0, 1)$, the CDF inversion equation admits a unique root
$u \in (0, 1)$. -/
theorem existsUnique_lcg_inv_cdf {β : ℝ} (hβ : 0 < β) {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! u, u ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - u) ^ β * (2 + β + u * β) - (1 - v) * (2 + β) = 0 := by
  have h0 : cdf (lcgMeasure β) 0 = 0 := cdf_lcgMeasure_of_nonpos hβ le_rfl
  have h1 : cdf (lcgMeasure β) 1 = 1 := cdf_lcgMeasure_of_one_le hβ le_rfl
  have hv_mem : v ∈ Set.Icc (cdf (lcgMeasure β) 0) (cdf (lcgMeasure β) 1) := by
    rw [h0, h1]; exact ⟨hv.1.le, hv.2.le⟩
  obtain ⟨u, huIcc, huv⟩ :=
    intermediate_value_Icc zero_le_one (continuous_cdf_lcgMeasure hβ).continuousOn hv_mem
  have hu0 : u ≠ 0 := by rintro rfl; exact hv.1.ne (h0 ▸ huv)
  have hu1 : u ≠ 1 := by rintro rfl; exact hv.2.ne' (h1 ▸ huv)
  have huIoo : u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne huIcc.1 hu0.symm, lt_of_le_of_ne huIcc.2 hu1⟩
  refine ⟨u, ⟨huIoo, (cdf_lcgMeasure_eq_iff hβ huIoo v).mp huv⟩, fun u' ⟨hu'Ioo, hu'eq⟩ ↦ ?_⟩
  exact (strictMonoOn_cdf_lcgMeasure hβ).injOn ⟨hu'Ioo.1.le, hu'Ioo.2.le⟩ huIcc
    (((cdf_lcgMeasure_eq_iff hβ hu'Ioo v).mpr hu'eq).trans huv.symm)

/-- Inverse CDF of $\mathrm{LCG}(\beta)$, mapping $v \in (0, 1)$ to the unique root $u \in (0, 1)$
when $\beta > 0$, extended by $0$ on $(-\infty, 0]$ and $1$ on $[1, \infty)$. -/
noncomputable def lcgInvCDF (β v : ℝ) : ℝ := by
  classical
  exact if h : 0 < β ∧ v ∈ Set.Ioo (0 : ℝ) 1 then
    Classical.choose (existsUnique_lcg_inv_cdf h.1 h.2).exists
  else if v ≤ 0 then 0 else 1

/-- Definitional expansion of `lcgInvCDF`. -/
theorem lcgInvCDF_def (β v : ℝ) : lcgInvCDF β v = by
    classical
    exact if h : 0 < β ∧ v ∈ Set.Ioo (0 : ℝ) 1 then
      Classical.choose (existsUnique_lcg_inv_cdf h.1 h.2).exists
    else if v ≤ 0 then 0 else 1 := by rfl

/-- Below `0`, `lcgInvCDF β` evaluates to `0`. -/
@[simp, grind =]
theorem lcgInvCDF_of_nonpos {β v : ℝ} (hv : v ≤ 0) : lcgInvCDF β v = 0 := by
  classical
  rw [lcgInvCDF_def, dite_eq_right_iff.mpr (fun h ↦ (hv.not_gt h.2.1).elim), ite_eq_left hv]

/-- From `1` onward, `lcgInvCDF β` evaluates to `1`. -/
@[simp, grind =]
theorem lcgInvCDF_of_one_le {β v : ℝ} (hv : 1 ≤ v) : lcgInvCDF β v = 1 := by
  classical
  rw [lcgInvCDF_def, dite_eq_right_iff.mpr (fun h ↦ (hv.not_gt h.2.2).elim),
    ite_eq_right (by linarith)]

/-- For $\beta > 0$ and $v \in (0, 1)$, `lcgInvCDF β v` lies strictly inside $(0, 1)$. -/
theorem lcgInvCDF_mem_Ioo {β v : ℝ} (hβ : 0 < β) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    lcgInvCDF β v ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  rw [lcgInvCDF_def]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_lcg_inv_cdf h.1 h.2).exists).1
  · exact (h ⟨hβ, hv⟩).elim
  · exact (h ⟨hβ, hv⟩).elim

/-- For $\beta > 0$ and $v \in (0, 1)$, `lcgInvCDF β v` satisfies
$(1 - u)^\beta (2 + \beta + u\beta) - (1 - v)(2 + \beta) = 0$. -/
theorem lcgInvCDF_spec {β v : ℝ} (hβ : 0 < β) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - lcgInvCDF β v) ^ β * (2 + β + lcgInvCDF β v * β) - (1 - v) * (2 + β) = 0 := by
  classical
  have heq : lcgInvCDF β v = Classical.choose (existsUnique_lcg_inv_cdf hβ hv).exists := by
    rw [lcgInvCDF_def]; split_ifs with h
    · rfl
    · exact (h ⟨hβ, hv⟩).elim
    · exact (h ⟨hβ, hv⟩).elim
  rw [heq]; exact (Classical.choose_spec (existsUnique_lcg_inv_cdf hβ hv).exists).2

private lemma lcgInvCDF_mem_Icc {β : ℝ} (hβ : 0 < β) (v : ℝ) :
    lcgInvCDF β v ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hv0 : v ≤ 0
  · rw [lcgInvCDF_of_nonpos hv0]; exact ⟨le_rfl, zero_le_one⟩
  by_cases hv1 : 1 ≤ v
  · rw [lcgInvCDF_of_one_le hv1]; exact ⟨zero_le_one, le_rfl⟩
  have hIoo := lcgInvCDF_mem_Ioo hβ ⟨not_le.mp hv0, not_le.mp hv1⟩
  exact ⟨hIoo.1.le, hIoo.2.le⟩

/-- Right-inverse identity $F_U(F_U^{-1}(v)) = v$ on $[0, 1]$ for $\beta > 0$. -/
theorem cdf_lcgMeasure_lcgInvCDF {β v : ℝ} (hβ : 0 < β) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    cdf (lcgMeasure β) (lcgInvCDF β v) = v := by
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · rw [lcgInvCDF_of_nonpos le_rfl, cdf_lcgMeasure_of_nonpos hβ le_rfl]
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · rw [lcgInvCDF_of_one_le le_rfl, cdf_lcgMeasure_of_one_le hβ le_rfl]
  exact (cdf_lcgMeasure_eq_iff hβ (lcgInvCDF_mem_Ioo hβ ⟨hv0, hv1⟩) v).mpr
    (lcgInvCDF_spec hβ ⟨hv0, hv1⟩)

/-- Left-inverse identity $F_U^{-1}(F_U(u)) = u$ on $[0, 1]$ for $\beta > 0$. -/
theorem lcgInvCDF_cdf_lcgMeasure {β u : ℝ} (hβ : 0 < β) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    lcgInvCDF β (cdf (lcgMeasure β) u) = u :=
  (strictMonoOn_cdf_lcgMeasure hβ).injOn (lcgInvCDF_mem_Icc hβ _) hu
    (cdf_lcgMeasure_lcgInvCDF hβ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)

/-- For $\beta > 0$, `lcgInvCDF β` is monotone on all of `ℝ`. -/
theorem monotone_lcgInvCDF {β : ℝ} (hβ : 0 < β) : Monotone (lcgInvCDF β) := by
  intro x y hxy
  by_cases hx0 : x ≤ 0
  · rw [lcgInvCDF_of_nonpos hx0]; exact (lcgInvCDF_mem_Icc hβ y).1
  by_cases hy1 : 1 ≤ y
  · rw [lcgInvCDF_of_one_le hy1]; exact (lcgInvCDF_mem_Icc hβ x).2
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨(not_le.mp hx0).le, hxy.trans (not_le.mp hy1).le⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨(not_le.mp hx0).le.trans hxy, (not_le.mp hy1).le⟩
  by_contra hlt; push Not at hlt
  have hstrict :=
    strictMonoOn_cdf_lcgMeasure hβ (lcgInvCDF_mem_Icc hβ y) (lcgInvCDF_mem_Icc hβ x) hlt
  rw [cdf_lcgMeasure_lcgInvCDF hβ hyIcc, cdf_lcgMeasure_lcgInvCDF hβ hxIcc] at hstrict
  exact hstrict.not_ge hxy

/-- `lcgInvCDF β` is Borel measurable on `ℝ` for every $\beta \in \mathbb{R}$. -/
@[fun_prop]
theorem measurable_lcgInvCDF (β : ℝ) : Measurable (lcgInvCDF β) := by
  rcases lt_or_ge 0 β with hβ | hβ
  · exact (monotone_lcgInvCDF hβ).measurable
  · have heq : lcgInvCDF β = fun v ↦ if v ≤ 0 then (0 : ℝ) else 1 := by
      ext v; classical
      rw [lcgInvCDF_def, dite_eq_right_iff.mpr (fun h ↦ (hβ.not_gt h.1).elim)]
    rw [heq]; exact measurable_const.ite measurableSet_Iic measurable_const

/-- Galois connection between `lcgInvCDF β` and `cdf (lcgMeasure β)` on `(0, 1]` for $\beta > 0$. -/
theorem lcgInvCDF_le_iff_le_cdf {β v x : ℝ} (hβ : 0 < β) (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    lcgInvCDF β v ≤ x ↔ v ≤ cdf (lcgMeasure β) x := by
  constructor
  · intro hle
    have hmon := monotone_cdf (lcgMeasure β) hle
    rwa [cdf_lcgMeasure_lcgInvCDF hβ ⟨hv.1.le, hv.2⟩] at hmon
  · intro hle
    by_cases hx1 : 1 ≤ x
    · exact (lcgInvCDF_mem_Icc hβ v).2.trans hx1
    have hx0 : 0 < x := by
      by_contra hx0; exact hv.1.not_ge (cdf_lcgMeasure_of_nonpos hβ (not_lt.mp hx0) ▸ hle)
    have hmon := monotone_lcgInvCDF hβ hle
    rwa [lcgInvCDF_cdf_lcgMeasure hβ ⟨hx0.le, (not_le.mp hx1).le⟩] at hmon

/-- **Inverse-transform sampling for $\mathrm{LCG}(\beta)$**: if $V$ has the standard uniform law
`TauCeti.Probability.uniformMeasure 0 1` under $P$ and $\beta > 0$, then
`fun ω ↦ lcgInvCDF β (V ω)` has law `lcgMeasure β` under $P$. -/
theorem hasLaw_lcgInvCDF_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V : Ω → ℝ}
    {β : ℝ} (hβ : 0 < β) (hV : HasLaw V (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ lcgInvCDF β (V ω)) (lcgMeasure β) P := by
  let _ : IsProbabilityMeasure (lcgMeasure β) := isProbabilityMeasure_lcgMeasure hβ
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map (lcgInvCDF β) = lcgMeasure β := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [Measure.map_apply (measurable_lcgInvCDF β) measurableSet_Iic,
      TauCeti.Probability.uniformMeasure_apply, ← ofReal_cdf (lcgMeasure β) x]
    have hset : lcgInvCDF β ⁻¹' Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 =
        Set.Ioc 0 (cdf (lcgMeasure β) x) := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc]
      refine ⟨fun ⟨hle, hv0, hv1⟩ ↦ ⟨hv0, (lcgInvCDF_le_iff_le_cdf hβ ⟨hv0, hv1⟩).mp hle⟩,
        fun ⟨hv0, hvcdf⟩ ↦ ?_⟩
      have hv1 : v ≤ 1 := hvcdf.trans (cdf_le_one _ _)
      exact ⟨(lcgInvCDF_le_iff_le_cdf hβ ⟨hv0, hv1⟩).mpr hvcdf, hv0, hv1⟩
    rw [hset, Real.volume_Ioc]; simp
  exact (HasLaw.mk (measurable_lcgInvCDF β).aemeasurable hmap).fun_comp hV

end InverseCDF

/-! ### Section 4.2: Method of moments estimation -/

section MethodOfMoments

/-- Sample mean $\bar{u} = \frac{1}{n} \sum_{i=1}^n u_i$ of a finite sample `u : Fin n → ℝ`. -/
noncomputable def lcgSampleMean {n : ℕ} (u : Fin n → ℝ) : ℝ := (∑ i, u i) / (n : ℝ)

/-- Definitional expansion of `lcgSampleMean`. -/
theorem lcgSampleMean_def {n : ℕ} (u : Fin n → ℝ) : lcgSampleMean u = (∑ i, u i) / (n : ℝ) := by rfl

/-- For a nonempty sample `u : Fin n → ℝ` in $(0, 1)^n$, the sample mean lies in $(0, 1)$. -/
theorem lcgSampleMean_mem_Ioo {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) : lcgSampleMean u ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, NeZero.pos n⟩⟩
  rw [lcgSampleMean_def, Set.mem_Ioo, div_pos_iff_of_pos_right hn_pos, div_lt_one hn_pos]
  refine ⟨Finset.sum_pos (fun i _ ↦ (hu i).1) hne, ?_⟩
  calc
    ∑ i : Fin n, u i < ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_lt_sum (fun i _ ↦ (hu i).2.le) ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _, (hu _).2⟩
    _ = (n : ℝ) := by simp

/-- Equivalence between $\frac{4 + \beta}{(2 + \beta)^2} = \bar{u}$ and
$\bar{u}\beta^2 + (4\bar{u} - 1)\beta + 4(\bar{u} - 1) = 0$ for $\beta > 0$. -/
theorem lcg_mme_eq_quadratic_iff {β : ℝ} (hβ : 0 < β) (ubar : ℝ) :
    (4 + β) / (2 + β) ^ 2 = ubar ↔
      ubar * β ^ 2 + (4 * ubar - 1) * β + 4 * (ubar - 1) = 0 := by
  rw [div_eq_iff (by positivity : (2 + β) ^ 2 ≠ 0)]
  constructor <;> intro h <;> linarith [show ubar * (2 + β) ^ 2 - (4 + β) =
    ubar * β ^ 2 + (4 * ubar - 1) * β + 4 * (ubar - 1) by ring]

/-- Closed-form method-of-moments estimator
$\hat{\beta}_{\mathrm{MM}} = \frac{1 - 4\bar{u} + \sqrt{1 + 8\bar{u}}}{2\bar{u}}$. -/
noncomputable def lcgMME {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  (1 - 4 * lcgSampleMean u + Real.sqrt (1 + 8 * lcgSampleMean u)) / (2 * lcgSampleMean u)

/-- Definitional expansion of `lcgMME`. -/
theorem lcgMME_def {n : ℕ} (u : Fin n → ℝ) : lcgMME u =
    (1 - 4 * lcgSampleMean u + Real.sqrt (1 + 8 * lcgSampleMean u)) / (2 * lcgSampleMean u) :=
  by rfl

/-- For any nonempty sample in $(0, 1)^n$, `lcgMME u` is strictly positive. -/
theorem lcgMME_pos {n : ℕ} [NeZero n] {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    0 < lcgMME u := by
  have hubar := lcgSampleMean_mem_Ioo hu; set s := lcgSampleMean u; rw [lcgMME_def]
  refine div_pos ?_ (by linarith [hubar.1])
  by_cases hle : 4 * s - 1 ≤ 0
  · linarith [Real.sqrt_pos.mpr (by linarith [hubar.1] : 0 < 1 + 8 * s)]
  · push Not at hle
    linarith [Real.lt_sqrt_of_sq_lt (by nlinarith [hubar.1, hubar.2] : (4 * s - 1) ^ 2 < 1 + 8 * s)]

/-- `lcgMME u` satisfies $\bar{u}\hat{\beta}^2 + (4\bar{u} - 1)\hat{\beta} + 4(\bar{u} - 1) = 0$. -/
theorem lcgMME_quadratic_eq_zero {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    lcgSampleMean u * (lcgMME u) ^ 2 + (4 * lcgSampleMean u - 1) * lcgMME u +
      4 * (lcgSampleMean u - 1) = 0 := by
  have hubar := lcgSampleMean_mem_Ioo hu; rw [lcgMME_def]; set s := lcgSampleMean u
  have hsq : Real.sqrt (1 + 8 * s) ^ 2 = 1 + 8 * s := Real.sq_sqrt (by linarith [hubar.1])
  field_simp [hubar.1.ne']; rw [show s * 8 = 8 * s by ring]; linear_combination hsq

/-- `lcgMME u` satisfies $\frac{4 + \hat{\beta}}{(2 + \hat{\beta})^2} = \bar{u}$. -/
theorem lcgMME_mean_eq {n : ℕ} [NeZero n] {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    (4 + lcgMME u) / (2 + lcgMME u) ^ 2 = lcgSampleMean u :=
  (lcg_mme_eq_quadratic_iff (lcgMME_pos hu) (lcgSampleMean u)).mpr (lcgMME_quadratic_eq_zero hu)

/-- For any nonempty sample in $(0, 1)^n$, the quadratic moment equation has a unique strictly
positive root, namely `lcgMME u` (while its conjugate root is strictly negative). -/
theorem existsUnique_pos_lcg_mme {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! β, 0 < β ∧ lcgSampleMean u * β ^ 2 + (4 * lcgSampleMean u - 1) * β +
      4 * (lcgSampleMean u - 1) = 0 := by
  refine ⟨lcgMME u, ⟨lcgMME_pos hu, lcgMME_quadratic_eq_zero hu⟩, fun β ⟨hβ_pos, hβ_eq⟩ ↦ ?_⟩
  have hubar := lcgSampleMean_mem_Ioo hu; set s := lcgSampleMean u
  have hsq : Real.sqrt (1 + 8 * s) ^ 2 = 1 + 8 * s := Real.sq_sqrt (by linarith [hubar.1])
  have hprod : (2 * s * β - (1 - 4 * s + Real.sqrt (1 + 8 * s))) *
      (2 * s * β - (1 - 4 * s - Real.sqrt (1 + 8 * s))) = 0 := by
    calc
      (2 * s * β - (1 - 4 * s + Real.sqrt (1 + 8 * s))) *
          (2 * s * β - (1 - 4 * s - Real.sqrt (1 + 8 * s))) =
        (2 * s * β - (1 - 4 * s)) ^ 2 - Real.sqrt (1 + 8 * s) ^ 2 := by ring
      _ = 4 * s * (s * β ^ 2 + (4 * s - 1) * β + 4 * (s - 1)) := by rw [hsq]; ring
      _ = 0 := by rw [hβ_eq, mul_zero]
  rcases mul_eq_zero.mp hprod with hroot1 | hroot2
  · rw [lcgMME_def]; exact eq_div_of_mul_eq (by linarith [hubar.1] : 2 * s ≠ 0) (by linarith)
  · exfalso
    have hgt : 1 < Real.sqrt (1 + 8 * s) := (Real.lt_sqrt zero_le_one).mpr (by linarith [hubar.1])
    have h2sβ : 0 < 2 * s * β := mul_pos (by linarith [hubar.1]) hβ_pos
    linarith [hubar.1]

end MethodOfMoments

/-! ### Section 4.2: Maximum likelihood estimation and score-equation analysis -/

section MaximumLikelihood

/-- Log-likelihood function $l(\beta \mid \bm{u}) = \sum_{i=1}^n \log f_U(u_i \mid \beta)$ of
$\mathrm{LCG}(\beta)$ at `u : Fin n → ℝ`. -/
noncomputable def lcgLogLikelihood {n : ℕ} (u : Fin n → ℝ) (β : ℝ) : ℝ :=
  ∑ i, Real.log (lcgPDFReal β (u i))

/-- Definitional expansion of `lcgLogLikelihood`. -/
theorem lcgLogLikelihood_def {n : ℕ} (u : Fin n → ℝ) (β : ℝ) :
    lcgLogLikelihood u β = ∑ i, Real.log (lcgPDFReal β (u i)) := by rfl

/-- Explicit expansion of `lcgLogLikelihood` on $(0, 1)^n$ for $\beta > 0$:
$l(\beta \mid \bm{u}) = n \log\frac{\beta(1 + \beta)}{2 + \beta} + \sum_{i=1}^n \log(1 + u_i) +
(\beta - 1) \sum_{i=1}^n \log(1 - u_i)$. -/
theorem lcgLogLikelihood_eq {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) :
    lcgLogLikelihood u β = (n : ℝ) * Real.log (β * (1 + β) / (2 + β)) +
      (∑ i, Real.log (1 + u i)) + (β - 1) * ∑ i, Real.log (1 - u i) := by
  rw [lcgLogLikelihood_def]
  have hterm : ∀ i : Fin n, Real.log (lcgPDFReal β (u i)) =
      Real.log (β * (1 + β) / (2 + β)) + Real.log (1 + u i) + (β - 1) * Real.log (1 - u i) := by
    intro i; have hi := hu i
    have hc : 0 < β * (1 + β) / (2 + β) := by positivity
    have h1 : 0 < 1 + u i := by linarith [hi.1]
    have h2 : 0 < 1 - u i := by linarith [hi.2]
    rw [lcgPDFReal_of_mem_Ioo hi, Real.log_mul (mul_pos hc h1).ne' (Real.rpow_pos_of_pos h2 _).ne',
      Real.log_mul hc.ne' h1.ne', Real.log_rpow h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]

/-- Sufficient statistic $T(\bm{u}) = -\frac{1}{n} \sum_{i=1}^n \log(1 - u_i)$. -/
noncomputable def lcgNegLogMean {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  -(∑ i, Real.log (1 - u i)) / (n : ℝ)

/-- Definitional expansion of `lcgNegLogMean`. -/
theorem lcgNegLogMean_def {n : ℕ} (u : Fin n → ℝ) :
    lcgNegLogMean u = -(∑ i, Real.log (1 - u i)) / (n : ℝ) := by rfl

/-- For any nonempty sample in $(0, 1)^n$, `lcgNegLogMean u` is strictly positive. -/
theorem lcgNegLogMean_pos {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) : 0 < lcgNegLogMean u := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [lcgNegLogMean_def, div_pos_iff_of_pos_right hn_pos, neg_pos]
  exact Finset.sum_neg
    (fun i _ ↦ Real.log_neg (by linarith [(hu i).2]) (by linarith [(hu i).1]))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, NeZero.pos n⟩⟩)

private lemma hasDerivAt_log_lcgNorm {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun x ↦ Real.log (x * (1 + x) / (2 + x)))
      (1 / β + 1 / (1 + β) - 1 / (2 + β)) β := by
  have h1 : 0 < 1 + β := by positivity
  have h2 : 0 < 2 + β := by positivity
  have hd1 : HasDerivAt Real.log (1 / β) β := by
    simpa only [one_div] using Real.hasDerivAt_log hβ.ne'
  have hd2 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + β)) β := by
    simpa only [one_div] using ((hasDerivAt_id' β).const_add (1 : ℝ)).log h1.ne'
  have hd3 : HasDerivAt (fun x ↦ Real.log (2 + x)) (1 / (2 + β)) β := by
    simpa only [one_div] using ((hasDerivAt_id' β).const_add (2 : ℝ)).log h2.ne'
  refine ((hd1.add hd2).sub hd3).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hβ] with x hx
  have hx0 : 0 < x := hx
  have hx1 : 0 < 1 + x := by positivity
  have hx2 : 0 < 2 + x := by positivity
  change Real.log (x * (1 + x) / (2 + x)) = Real.log x + Real.log (1 + x) - Real.log (2 + x)
  rw [Real.log_div (mul_pos hx0 hx1).ne' hx2.ne', Real.log_mul hx0.ne' hx1.ne']

/-- Score derivative of `lcgLogLikelihood u` on $(0, \infty)$ for a sample in $(0, 1)^n$. -/
theorem hasDerivAt_lcgLogLikelihood {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (lcgLogLikelihood u)
      ((n : ℝ) * (1 / β + 1 / (1 + β) - 1 / (2 + β) - lcgNegLogMean u)) β := by
  by_cases hn0 : n = 0
  · subst hn0
    have heq : lcgLogLikelihood u = fun _ ↦ 0 := by ext x; simp [lcgLogLikelihood_def]
    rw [heq, Nat.cast_zero, zero_mul]; exact hasDerivAt_const β 0
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    let S : ℝ := ∑ i, Real.log (1 - u i)
    have hS : S = -(n : ℝ) * lcgNegLogMean u := by
      rw [lcgNegLogMean_def]; field_simp [hn_ne]; ring
    have hd_main := ((hasDerivAt_log_lcgNorm hβ).const_mul (n : ℝ)).add_const
      (∑ i, Real.log (1 + u i))
    have hd_lin : HasDerivAt (fun x ↦ (x - 1) * S) S β := by
      simpa only [one_mul] using ((hasDerivAt_id' β).sub_const (1 : ℝ)).mul_const S
    have hval : (n : ℝ) * (1 / β + 1 / (1 + β) - 1 / (2 + β)) + S =
        (n : ℝ) * (1 / β + 1 / (1 + β) - 1 / (2 + β) - lcgNegLogMean u) := by rw [hS]; ring
    rw [← hval]
    refine (hd_main.add hd_lin).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hβ] with x hx using lcgLogLikelihood_eq hu hx

/-- Closed form for `deriv (lcgLogLikelihood u) β` for $\beta > 0$ and `u` in $(0, 1)^n$. -/
theorem deriv_lcgLogLikelihood {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β) :
    deriv (lcgLogLikelihood u) β =
      (n : ℝ) * (1 / β + 1 / (1 + β) - 1 / (2 + β) - lcgNegLogMean u) :=
  (hasDerivAt_lcgLogLikelihood hu hβ).deriv

/-- **Cubic score equation for $\mathrm{LCG}(\beta)$**: for any nonempty sample in $(0, 1)^n$ and
$\beta > 0$, $l'(\beta \mid \bm{u}) = 0$ if and only if
$T(\bm{u})\beta^3 + (3 T(\bm{u}) - 1)\beta^2 + (2 T(\bm{u}) - 4)\beta - 2 = 0$. -/
theorem deriv_lcgLogLikelihood_eq_zero_iff {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β) :
    deriv (lcgLogLikelihood u) β = 0 ↔
      lcgNegLogMean u * β ^ 3 + (3 * lcgNegLogMean u - 1) * β ^ 2 +
        (2 * lcgNegLogMean u - 4) * β - 2 = 0 := by
  rw [deriv_lcgLogLikelihood hu hβ]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 : 1 + β ≠ 0 := by positivity
  have h2 : 2 + β ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hn_ne]
  have hident : 1 / β + 1 / (1 + β) - 1 / (2 + β) - lcgNegLogMean u =
      -(lcgNegLogMean u * β ^ 3 + (3 * lcgNegLogMean u - 1) * β ^ 2 +
          (2 * lcgNegLogMean u - 4) * β - 2) / (β * (1 + β) * (2 + β)) := by
    field_simp [hβ.ne', h1, h2]; ring
  rw [hident, div_eq_zero_iff, neg_eq_zero]
  exact or_iff_left (mul_ne_zero (mul_ne_zero hβ.ne' h1) h2)

private lemma strictAntiOn_lcgScoreKernel :
    StrictAntiOn (fun β : ℝ ↦ 1 / β + 1 / (1 + β) - 1 / (2 + β)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  have hx2 : 0 < 2 + x := by positivity
  have hy2 : 0 < 2 + y := by positivity
  have hterm1 : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx0 hxy
  have hsubx : 1 / (1 + x) - 1 / (2 + x) = 1 / ((1 + x) * (2 + x)) := by field_simp; ring
  have hsuby : 1 / (1 + y) - 1 / (2 + y) = 1 / ((1 + y) * (2 + y)) := by field_simp; ring
  have hterm2 : 1 / (1 + y) - 1 / (2 + y) < 1 / (1 + x) - 1 / (2 + x) := by
    rw [hsubx, hsuby]
    exact one_div_lt_one_div_of_lt (mul_pos hx1 hx2)
      (mul_lt_mul (by linarith) (by linarith) hx2 hy1.le)
  linarith

/-- For any nonempty sample in $(0, 1)^n$, `lcgLogLikelihood u` is strictly concave on
$(0, \infty)$. -/
theorem strictConcaveOn_lcgLogLikelihood {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (lcgLogLikelihood u) := by
  have hdiff : DifferentiableOn ℝ (lcgLogLikelihood u) (Set.Ioi 0) := fun β hβ ↦
    (hasDerivAt_lcgLogLikelihood hu hβ).differentiableAt.differentiableWithinAt
  have hanti : StrictAntiOn (deriv (lcgLogLikelihood u)) (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]; intro x hx y hy hxy
    rw [deriv_lcgLogLikelihood hu hx, deriv_lcgLogLikelihood hu hy]
    refine mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.mpr (NeZero.pos n))
    linarith [strictAntiOn_lcgScoreKernel hx hy hxy]
  exact hanti.strictConcaveOn_of_deriv (convex_Ioi 0) hdiff.continuousOn

/-- For any nonempty sample in $(0, 1)^n$, the cubic score equation has a unique strictly positive
root. -/
theorem existsUnique_pos_lcg_mle_cubic {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! β, 0 < β ∧ lcgNegLogMean u * β ^ 3 + (3 * lcgNegLogMean u - 1) * β ^ 2 +
      (2 * lcgNegLogMean u - 4) * β - 2 = 0 := by
  set T := lcgNegLogMean u
  have hT_pos : 0 < T := lcgNegLogMean_pos hu
  set P : ℝ → ℝ := fun β ↦ T * β ^ 3 + (3 * T - 1) * β ^ 2 + (2 * T - 4) * β - 2
  have hP0 : P 0 = -2 := by simp [P]
  set B : ℝ := 1 + 4 / T
  have hB_pos : 0 < B := by positivity
  have hPB_pos : 0 < P B := by
    have hTB : T * B = T + 4 := by dsimp [B]; field_simp [hT_pos.ne']
    have hcalc : P B = B ^ 2 * (T * B - 1) + 3 * T * B ^ 2 + 2 * B * (T - 2) - 2 := by
      dsimp [P]; ring
    have hB1 : 1 < B := by dsimp [B]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hT_pos]
    rw [hcalc, hTB, show B ^ 2 * (T + 4 - 1) + 3 * T * B ^ 2 + 2 * B * (T - 2) - 2 =
      3 * B ^ 2 + 4 * T * B ^ 2 + 2 * T * B - 4 * B - 2 by ring]
    nlinarith [mul_pos hT_pos hB_pos, mul_pos hT_pos (sq_pos_of_pos hB_pos)]
  obtain ⟨β₀, hβ₀_mem, hPβ₀⟩ :=
    intermediate_value_Icc hB_pos.le (by fun_prop : ContinuousOn P (Set.Icc 0 B))
      ⟨by linarith, hPB_pos.le⟩
  have hβ₀_pos : 0 < β₀ := by
    rcases eq_or_lt_of_le hβ₀_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  refine ⟨β₀, ⟨hβ₀_pos, hPβ₀⟩, fun β₁ ⟨hβ₁_pos, hPβ₁⟩ ↦ ?_⟩
  have hd0 := (deriv_lcgLogLikelihood_eq_zero_iff hu hβ₀_pos).mpr hPβ₀
  have hd1 := (deriv_lcgLogLikelihood_eq_zero_iff hu hβ₁_pos).mpr hPβ₁
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [deriv_lcgLogLikelihood hu hβ₀_pos, mul_eq_zero, or_iff_right hn_ne] at hd0
  rw [deriv_lcgLogLikelihood hu hβ₁_pos, mul_eq_zero, or_iff_right hn_ne] at hd1
  exact strictAntiOn_lcgScoreKernel.injOn hβ₁_pos hβ₀_pos (by linarith)

/-- Maximum likelihood estimator $\hat{\beta}_{\mathrm{ML}}$ of $\mathrm{LCG}(\beta)$, defined for a
nonempty sample in $(0, 1)^n$ as the unique positive root of the cubic score equation (and $0$
outside that domain). -/
noncomputable def lcgMLE {n : ℕ} (u : Fin n → ℝ) : ℝ := by
  classical
  exact if h : 0 < n ∧ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1 then
    have _ : NeZero n := ⟨h.1.ne'⟩
    Classical.choose (existsUnique_pos_lcg_mle_cubic h.2).exists
  else 0

/-- Definitional expansion of `lcgMLE`. -/
theorem lcgMLE_def {n : ℕ} (u : Fin n → ℝ) : lcgMLE u = by
    classical
    exact if h : 0 < n ∧ ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1 then
      have _ : NeZero n := ⟨h.1.ne'⟩
      Classical.choose (existsUnique_pos_lcg_mle_cubic h.2).exists
    else 0 := by rfl

private lemma lcgMLE_eq_choose {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    lcgMLE u = Classical.choose (existsUnique_pos_lcg_mle_cubic hu).exists := by
  classical
  rw [lcgMLE_def]; split_ifs with h
  · rfl
  · exact (h ⟨NeZero.pos n, hu⟩).elim

/-- For any nonempty sample in $(0, 1)^n$, `lcgMLE u` is strictly positive. -/
theorem lcgMLE_pos {n : ℕ} [NeZero n] {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    0 < lcgMLE u := by
  rw [lcgMLE_eq_choose hu]
  exact (Classical.choose_spec (existsUnique_pos_lcg_mle_cubic hu).exists).1

/-- `lcgMLE u` satisfies the cubic score equation on $(0, \infty)$. -/
theorem lcgMLE_cubic_eq_zero {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    lcgNegLogMean u * (lcgMLE u) ^ 3 + (3 * lcgNegLogMean u - 1) * (lcgMLE u) ^ 2 +
      (2 * lcgNegLogMean u - 4) * lcgMLE u - 2 = 0 := by
  rw [lcgMLE_eq_choose hu]
  exact (Classical.choose_spec (existsUnique_pos_lcg_mle_cubic hu).exists).2

/-- The log-likelihood score vanishes at `lcgMLE u`. -/
theorem deriv_lcgLogLikelihood_lcgMLE {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) : deriv (lcgLogLikelihood u) (lcgMLE u) = 0 :=
  (deriv_lcgLogLikelihood_eq_zero_iff hu (lcgMLE_pos hu)).mpr (lcgMLE_cubic_eq_zero hu)

/-- For any $\beta > 0$ distinct from `lcgMLE u`, `lcgLogLikelihood u β` is strictly smaller than
`lcgLogLikelihood u (lcgMLE u)`. -/
theorem lcgLogLikelihood_lt_lcgMLE_of_ne {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β) (hne : β ≠ lcgMLE u) :
    lcgLogLikelihood u β < lcgLogLikelihood u (lcgMLE u) := by
  set βstar := lcgMLE u
  have hβstar : 0 < βstar := lcgMLE_pos hu
  have hdiff : DifferentiableOn ℝ (lcgLogLikelihood u) (Set.Ioi 0) := fun x hx ↦
    (hasDerivAt_lcgLogLikelihood hu hx).differentiableAt.differentiableWithinAt
  have hd_star : deriv (lcgLogLikelihood u) βstar = 0 := deriv_lcgLogLikelihood_lcgMLE hu
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (lcgLogLikelihood u) hlt
      (hdiff.continuousOn.mono (fun x hx ↦ hβ.trans_le hx.1))
      (hdiff.mono (fun x hx ↦ hβ.trans hx.1))
    have hc_pos : 0 < c := hβ.trans hc.1
    have hdc_pos : 0 < deriv (lcgLogLikelihood u) c := by
      rw [← hd_star, deriv_lcgLogLikelihood hu hc_pos, deriv_lcgLogLikelihood hu hβstar]
      exact mul_lt_mul_of_pos_left (by linarith [strictAntiOn_lcgScoreKernel hc_pos hβstar hc.2])
        hn_pos
    linarith [(lt_div_iff₀ (sub_pos.mpr hlt)).mp (hdc_pos.trans_eq hslope)]
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (lcgLogLikelihood u) hgt
      (hdiff.continuousOn.mono (fun x hx ↦ hβstar.trans_le hx.1))
      (hdiff.mono (fun x hx ↦ hβstar.trans hx.1))
    have hc_pos : 0 < c := hβstar.trans hc.1
    have hdc_neg : deriv (lcgLogLikelihood u) c < 0 := by
      rw [← hd_star, deriv_lcgLogLikelihood hu hc_pos, deriv_lcgLogLikelihood hu hβstar]
      exact mul_lt_mul_of_pos_left (by linarith [strictAntiOn_lcgScoreKernel hβstar hc_pos hc.1])
        hn_pos
    linarith [(div_lt_iff₀ (sub_pos.mpr hgt)).mp (hslope.symm.trans_lt hdc_neg)]

/-- `lcgMLE u` globally maximizes `lcgLogLikelihood u` over $(0, \infty)$. -/
theorem isMaxOn_lcgLogLikelihood_lcgMLE {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    IsMaxOn (lcgLogLikelihood u) (Set.Ioi (0 : ℝ)) (lcgMLE u) := by
  intro β hβ; change lcgLogLikelihood u β ≤ lcgLogLikelihood u (lcgMLE u)
  rcases eq_or_ne β (lcgMLE u) with rfl | hne
  · exact le_rfl
  · exact (lcgLogLikelihood_lt_lcgMLE_of_ne hu hβ hne).le

/-- `lcgMLE u` is the unique global maximizer of `lcgLogLikelihood u` on $(0, \infty)$. -/
theorem existsUnique_isMaxOn_lcgLogLikelihood {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! β, 0 < β ∧ IsMaxOn (lcgLogLikelihood u) (Set.Ioi (0 : ℝ)) β := by
  refine ⟨lcgMLE u, ⟨lcgMLE_pos hu, isMaxOn_lcgLogLikelihood_lcgMLE hu⟩, fun β ⟨hβ, hmax⟩ ↦ ?_⟩
  by_contra hne
  have hge : lcgLogLikelihood u (lcgMLE u) ≤ lcgLogLikelihood u β := hmax (lcgMLE_pos hu)
  linarith [lcgLogLikelihood_lt_lcgMLE_of_ne hu hβ hne]

/-- **Statement-discrepancy witness for `\label{eq:mle2}`**: for any nonempty sample `u` in
$(0, 1)^n$ and any $\beta > 0$ satisfying the quadratic display
$T(\bm{u})\beta^2 + (3 T(\bm{u}) - 1)\beta + (2 T(\bm{u}) - 4) = 0$ in Section 4.2, the score
derivative $l'(\beta \mid \bm{u})$ is nonzero and $\beta$ does not maximize `lcgLogLikelihood u` on
$(0, \infty)$. -/
theorem deriv_lcgLogLikelihood_ne_zero_of_paper_quadratic {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β)
    (hquad : lcgNegLogMean u * β ^ 2 + (3 * lcgNegLogMean u - 1) * β +
      (2 * lcgNegLogMean u - 4) = 0) :
    deriv (lcgLogLikelihood u) β ≠ 0 ∧ ¬ IsMaxOn (lcgLogLikelihood u) (Set.Ioi (0 : ℝ)) β := by
  have hnot0 : deriv (lcgLogLikelihood u) β ≠ 0 := fun h0 ↦ by
    have hcub := (deriv_lcgLogLikelihood_eq_zero_iff hu hβ).mp h0
    have hrel : lcgNegLogMean u * β ^ 3 + (3 * lcgNegLogMean u - 1) * β ^ 2 +
          (2 * lcgNegLogMean u - 4) * β - 2 =
        β * (lcgNegLogMean u * β ^ 2 + (3 * lcgNegLogMean u - 1) * β +
          (2 * lcgNegLogMean u - 4)) - 2 := by ring
    rw [hrel, hquad, mul_zero, zero_sub] at hcub; norm_num at hcub
  exact ⟨hnot0, fun hmax ↦ hnot0 (hmax.isLocalMax (Ioi_mem_nhds hβ)).deriv_eq_zero⟩

/-- **Root-nonexistence witness for `\label{eq:mle2}`**: there exists a sample `u : Fin 1 → ℝ` in
$(0, 1)$ (namely $u_1 = 1 - e^{-3}$, giving $T(\bm{u}) = 3$) for which the quadratic display in
Section 4.2 has no positive root at all, whereas `lcgMLE u` is strictly positive and maximizes
`lcgLogLikelihood u` over $(0, \infty)$. -/
theorem exists_sample_no_pos_root_paper_quadratic :
    ∃ u : Fin 1 → ℝ, (∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ β > 0, lcgNegLogMean u * β ^ 2 + (3 * lcgNegLogMean u - 1) * β +
        (2 * lcgNegLogMean u - 4) ≠ 0) ∧
      0 < lcgMLE u ∧ IsMaxOn (lcgLogLikelihood u) (Set.Ioi (0 : ℝ)) (lcgMLE u) := by
  let u : Fin 1 → ℝ := fun _ ↦ 1 - Real.exp (-3)
  have hexp_pos : 0 < Real.exp (-3) := Real.exp_pos (-3)
  have hexp_lt : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hT : lcgNegLogMean u = 3 := by
    rw [lcgNegLogMean_def]
    simp only [u, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_sub_cancel,
      Real.log_exp, Nat.cast_one, div_one, neg_neg]
  refine ⟨u, hu, fun β hβ ↦ ?_, lcgMLE_pos hu, isMaxOn_lcgLogLikelihood_lcgMLE hu⟩
  rw [hT]; exact (by positivity : 0 < 3 * β ^ 2 + (3 * 3 - 1) * β + (2 * 3 - 4)).ne'

end MaximumLikelihood

end Papers.arxiv_2101_04661
