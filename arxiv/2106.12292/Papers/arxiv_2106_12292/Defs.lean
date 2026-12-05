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

public import PaperLib.InformationTheory.Entropy.Euclidean
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import TauCeti.Probability.Distributions.Beta.Uniform

/-!
# Foundations for Kerridge Inaccuracy, KL Divergence, Varinaccuracy, and KL Dispersion

Core measure-theoretic density infrastructure, canonical univariate probability distribution
bridges, and dispersion-index functionals for continuous probability densities on `ℝ`, formalizing
Section 1, Definition 2.1, and Definition 3.1 of Francesco Buono, Camilla Calì, and Maria
Longobardi, *Dispersion indices based on Kerridge inaccuracy and Kullback-Leibler divergence*
(`arXiv:2106.12292v2`).

## Main declarations

- **Density measures and supported probability densities**:
  `Papers.arxiv_2106_12292.densityMeasure`,
  `Papers.arxiv_2106_12292.instNullSingletonClassDensityMeasure`,
  `Papers.arxiv_2106_12292.IsSupportedPDF`,
  `Papers.arxiv_2106_12292.memLp_two_densityMeasure_iff`,
  `Papers.arxiv_2106_12292.memLp_two_comp_of_hasLaw_densityMeasure`,
  `Papers.arxiv_2106_12292.covariance_comp_eq_covariance_densityMeasure`, and mutual absolute
  continuity,
  integration, Radon–Nikodym, and `HasLaw` bridges.
- **Canonical distribution bridges**:
  `Papers.arxiv_2106_12292.powerPDFReal`, `Papers.arxiv_2106_12292.weibull2PDFReal`, and
  `densityMeasure` /
  `IsSupportedPDF` bridges for exponential, uniform, power, Beta, Weibull, and log-normal laws.
- **Information and dispersion functionals**:
  `Papers.arxiv_2106_12292.inaccuracy`, `Papers.arxiv_2106_12292.klDensity`,
  `Papers.arxiv_2106_12292.diffVarentropy`, `Papers.arxiv_2106_12292.varInaccuracy`, and
  `Papers.arxiv_2106_12292.klDispersion`, together with measure-level `klDiv` / `llr` / `variance`
  bridges, Gibbs non-negativity and equality characterization, and decomposition identities.

## Source correspondence

In `Variance210915.tex` (`arXiv:2106.12292v2`):
- Section 1, Shannon differential entropy and translation invariance (lines 80–85):
  `InformationTheory.shannonDiffEntropy` (reused),
  `Papers.arxiv_2106_12292.shannonDiffEntropy_comp_sub`,
  `Papers.arxiv_2106_12292.diffEntropy_map_fun_add_const`,
  `Papers.arxiv_2106_12292.densityMeasure_comp_sub`.
- Section 1, Equation `(1.1)` (`\label{eqki}`, line 100):
  `Papers.arxiv_2106_12292.inaccuracy`, `Papers.arxiv_2106_12292.inaccuracy_self`,
  `Papers.arxiv_2106_12292.inaccuracy_eq_integral_densityMeasure`,
  `Papers.arxiv_2106_12292.inaccuracy_eq_setIntegral`,
  `Papers.arxiv_2106_12292.inaccuracy_eq_integral_Ioi`,
  `Papers.arxiv_2106_12292.integral_neg_log_comp_eq_inaccuracy`.
- Section 1, Equation `(1.2)` (`\label{eqkl}`, lines 108–111) and Equation `(1.3)` (`\label{rel}`,
  line 114): `Papers.arxiv_2106_12292.klDensity`,
  `Papers.arxiv_2106_12292.llr_densityMeasure_ae_eq`,
  `Papers.arxiv_2106_12292.klDiv_densityMeasure_eq_ofReal_klDensity`,
  `Papers.arxiv_2106_12292.toReal_klDiv_densityMeasure_eq_klDensity`,
  `Papers.arxiv_2106_12292.klDensity_nonneg`, `Papers.arxiv_2106_12292.klDensity_eq_zero_iff`,
  `Papers.arxiv_2106_12292.klDensity_eq_zero_iff_ae_eq`,
  `Papers.arxiv_2106_12292.klDensity_eq_zero_iff_map_eq`,
  `Papers.arxiv_2106_12292.klDensity_eq_inaccuracy_sub_shannonDiffEntropy`.
- Section 1, Equation `(1.4)` (`\label{varentropy}`, line 120):
  `Papers.arxiv_2106_12292.diffVarentropy`,
  `Papers.arxiv_2106_12292.diffVarentropy_eq_integral_sub_sq`,
  `Papers.arxiv_2106_12292.diffVarentropy_eq_integral_Ioi_sub_sq`.
- Section 2, Definition 2.1 and Remark 1 (`\label{def1}`, lines 133–152) and
  Power distribution (`\label{ex3}`, line 212):
  `Papers.arxiv_2106_12292.varInaccuracy`, `Papers.arxiv_2106_12292.varInaccuracy_self`,
  `Papers.arxiv_2106_12292.inaccuracy_eq_shannonDiffEntropy_of_map_eq`,
  `Papers.arxiv_2106_12292.varInaccuracy_eq_diffVarentropy_of_map_eq`,
  `Papers.arxiv_2106_12292.varInaccuracy_eq_integral_sub_sq`,
  `Papers.arxiv_2106_12292.varInaccuracy_eq_setIntegral_sub_sq`,
  `Papers.arxiv_2106_12292.varInaccuracy_eq_integral_Ioi_sub_sq`,
  `Papers.arxiv_2106_12292.powerPDFReal`,
  `Papers.arxiv_2106_12292.isSupportedPDF_powerPDFReal`.
- Section 3, Definition 3.1 and Remark 2 (`\label{def2}`, lines 411–427):
  `Papers.arxiv_2106_12292.klDispersion`,
  `Papers.arxiv_2106_12292.klDispersion_eq_variance_llr`,
  `Papers.arxiv_2106_12292.klDispersion_eq_integral_sub_sq`,
  `Papers.arxiv_2106_12292.klDispersion_eq_setIntegral_sub_sq`,
  `Papers.arxiv_2106_12292.klDispersion_eq_integral_Ioi_sub_sq`.
- Section 4, Weibull `W2(α, λ)` (`\label{ess}`, line 584) and Log-normal (`\label{exfin}`,
  line 610): `Papers.arxiv_2106_12292.weibull2PDFReal`,
  `Papers.arxiv_2106_12292.weibull2PDFReal_eq_weibullPDFReal`,
  `Papers.arxiv_2106_12292.isSupportedPDF_weibull2PDFReal`,
  `Papers.arxiv_2106_12292.isSupportedPDF_logNormalPDFReal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_12292

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

open InformationTheory

/-! ### 1. Density measures and supported probability densities -/

/-- The Borel measure on `ℝ` with density `f` with respect to Lebesgue measure `volume`, defined as
`volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
def densityMeasure (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
/-- Definitional unfolding of `densityMeasure`. -/
theorem densityMeasure_def (f : ℝ → ℝ) :
    densityMeasure f = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by rfl
/-- The density measure of the zero function is the zero measure. -/
@[simp, grind =] theorem densityMeasure_zero : densityMeasure 0 = 0 := by simp [densityMeasure_def]
/-- `densityMeasure f` is absolutely continuous with respect to Lebesgue measure `volume`. -/
theorem densityMeasure_absolutelyContinuous (f : ℝ → ℝ) : densityMeasure f ≪ volume :=
  withDensity_absolutelyContinuous volume _
/-- Every `densityMeasure f` assigns measure zero to singletons, since Lebesgue measure on `ℝ`
assigns measure zero to singletons. -/
scoped instance instNullSingletonClassDensityMeasure (f : ℝ → ℝ) :
    NullSingletonClass (densityMeasure f) :=
  ⟨fun x ↦ densityMeasure_absolutelyContinuous f (measure_singleton x)⟩
/-- Almost-everywhere equal functions on `ℝ` induce identical density measures. -/
theorem densityMeasure_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    densityMeasure f = densityMeasure g :=
  withDensity_congr_ae (h.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)
/-- Functions whose `ENNReal.ofReal` lifts agree `volume`-almost everywhere induce identical
density measures. -/
theorem densityMeasure_congr_ofReal_ae {f g : ℝ → ℝ}
    (h : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] fun x ↦ ENNReal.ofReal (g x)) :
    densityMeasure f = densityMeasure g := withDensity_congr_ae h
/-- For a Lebesgue probability density `f` on `ℝ`, `densityMeasure f` is a probability measure. -/
theorem IsProbabilityDensity.isProbabilityMeasure_densityMeasure {f : ℝ → ℝ}
    (hf : IsProbabilityDensity f) : IsProbabilityMeasure (densityMeasure f) :=
  hf.isProbabilityMeasure_withDensity

/-- Integrability against `densityMeasure f` reduces to `f`-weighted Lebesgue integrability when
`f` is almost everywhere measurable and almost everywhere nonnegative. -/
theorem integrable_densityMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) {g : ℝ → E} :
    Integrable g (densityMeasure f) ↔ Integrable (fun x ↦ f x • g x) volume :=
  TauCeti.Probability.integrable_withDensity_ofReal_iff hf hnn

/-- Integration against `densityMeasure f` equals Lebesgue integration of the `f`-weighted
integrand when `f` is almost everywhere measurable and almost everywhere nonnegative. -/
theorem integral_densityMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) (g : ℝ → E) :
    ∫ x, g x ∂densityMeasure f = ∫ x, f x • g x :=
  TauCeti.Probability.integral_withDensity_ofReal hf hnn g

/-- Real mass of a measurable set `s` under `densityMeasure f` as the set integral of `f` over `s`
when `f` is nonnegative almost everywhere on `s` and integrable on `s`. -/
theorem measureReal_densityMeasure {f : ℝ → ℝ} {s : Set ℝ}
    (hnn : 0 ≤ᵐ[volume.restrict s] f) (hs : MeasurableSet s) (hint : IntegrableOn f s volume) :
    (densityMeasure f).real s = ∫ x in s, f x :=
  TauCeti.Probability.measureReal_withDensity_ofReal hnn hs hint.aemeasurable

/-- A random variable with law `densityMeasure f` for an a.e. measurable `f` admits a Lebesgue
probability density (`HasPDF`). -/
theorem hasPDF_of_hasLaw_densityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hX : HasLaw X (densityMeasure f) P) :
    HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity hf.ennreal_ofReal hX

/-- The `ℝ≥0∞`-valued Lebesgue `pdf` of a random variable with law `densityMeasure f` agrees
`volume`-almost everywhere with `ENNReal.ofReal ∘ f`. -/
theorem pdf_ae_eq_of_hasLaw_densityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hX : HasLaw X (densityMeasure f) P) :
    pdf X P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hf.ennreal_ofReal hX

/-- The Radon–Nikodym derivative of `densityMeasure f` with respect to `volume` agrees
`volume`-almost everywhere with `ENNReal.ofReal ∘ f` when `f` is a.e. measurable. -/
theorem rnDeriv_densityMeasure_ae_eq {f : ℝ → ℝ} (hf : AEMeasurable f volume) :
    (densityMeasure f).rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) := by
  have hmk : densityMeasure f = densityMeasure (hf.mk f) :=
    densityMeasure_congr_ae hf.ae_eq_mk
  rw [hmk, densityMeasure_def]
  exact (Measure.rnDeriv_withDensity volume hf.measurable_mk.ennreal_ofReal).trans
    (hf.ae_eq_mk.symm.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)

/-- Two a.e. measurable, a.e. nonnegative functions induce the same `densityMeasure` if and only
if they agree `volume`-almost everywhere. -/
theorem densityMeasure_eq_iff_ae_eq {f g : ℝ → ℝ}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hf_nn : 0 ≤ᵐ[volume] f) (hg_nn : 0 ≤ᵐ[volume] g) :
    densityMeasure f = densityMeasure g ↔ f =ᵐ[volume] g := by
  refine ⟨fun heq ↦ ?_, densityMeasure_congr_ae⟩
  have hrn : (densityMeasure f).rnDeriv volume = (densityMeasure g).rnDeriv volume := by rw [heq]
  filter_upwards [rnDeriv_densityMeasure_ae_eq hf, rnDeriv_densityMeasure_ae_eq hg,
    hf_nn, hg_nn] with x hfx hgx hx_f hx_g
  have hof : ENNReal.ofReal (f x) = ENNReal.ofReal (g x) := hfx.symm.trans (hrn ▸ hgx)
  simpa [ENNReal.toReal_ofReal hx_f, ENNReal.toReal_ofReal hx_g] using
    congrArg ENNReal.toReal hof

/-- A nonnegative a.e. measurable function `f` whose `densityMeasure f` is a probability measure
satisfies `IsProbabilityDensity f`. -/
theorem isProbabilityDensity_of_isProbabilityMeasure_densityMeasure {f : ℝ → ℝ}
    [IsProbabilityMeasure (densityMeasure f)] (hf : AEMeasurable f volume) (hnn : ∀ x, 0 ≤ f x) :
    IsProbabilityDensity f := by
  have hint : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity (densityMeasure_def f) hf (ae_of_all _ hnn)
  refine isProbabilityDensity_iff.mpr ⟨hnn, hint, ?_⟩
  have hmass := measureReal_densityMeasure (s := Set.univ) (ae_of_all _ hnn) MeasurableSet.univ
    hint.integrableOn
  simpa [probReal_univ] using hmass.symm

/-- `f : ℝ → ℝ` is a Lebesgue probability density supported on `S`: `S` is measurable, `f` is a
probability density, and `x ∈ S ↔ 0 < f x` holds `volume`-almost everywhere. -/
def IsSupportedPDF (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  MeasurableSet S ∧ IsProbabilityDensity f ∧ (∀ᵐ x ∂volume, x ∈ S ↔ 0 < f x)
/-- Definitional unfolding of `IsSupportedPDF`. -/
theorem isSupportedPDF_def (f : ℝ → ℝ) (S : Set ℝ) : IsSupportedPDF f S ↔
    MeasurableSet S ∧ IsProbabilityDensity f ∧ (∀ᵐ x ∂volume, x ∈ S ↔ 0 < f x) := Iff.rfl
/-- Characterization of `IsSupportedPDF`. -/
@[simp, grind =] theorem isSupportedPDF_iff {f : ℝ → ℝ} {S : Set ℝ} : IsSupportedPDF f S ↔
    MeasurableSet S ∧ IsProbabilityDensity f ∧ (∀ᵐ x ∂volume, x ∈ S ↔ 0 < f x) := Iff.rfl
/-- The support set `S` of `IsSupportedPDF f S` is measurable. -/
theorem IsSupportedPDF.measurableSet {f : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S) :
    MeasurableSet S := hf.1
/-- A supported PDF is a Lebesgue probability density. -/
theorem IsSupportedPDF.isProbabilityDensity {f : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S) :
    IsProbabilityDensity f := hf.2.1
/-- A supported PDF is `volume`-almost everywhere measurable. -/
theorem IsSupportedPDF.aemeasurable {f : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S) :
    AEMeasurable f volume := hf.isProbabilityDensity.integrable.aestronglyMeasurable.aemeasurable
/-- For `IsSupportedPDF f S`, `densityMeasure f` is a probability measure. -/
theorem IsSupportedPDF.isProbabilityMeasure_densityMeasure {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) : IsProbabilityMeasure (densityMeasure f) :=
  IsProbabilityDensity.isProbabilityMeasure_densityMeasure hf.isProbabilityDensity
/-- Almost-everywhere characterization of membership in the support `S` by strict positivity of
`f`. -/
theorem IsSupportedPDF.ae_mem_iff_pos {f : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S) :
    ∀ᵐ x ∂volume, x ∈ S ↔ 0 < f x := hf.2.2
/-- Transfer of `IsSupportedPDF` along `volume`-almost everywhere equal measurable support sets. -/
theorem IsSupportedPDF.congr_set {f : ℝ → ℝ} {S₁ S₂ : Set ℝ} (hf : IsSupportedPDF f S₁)
    (hS₂ : MeasurableSet S₂) (hEq : (S₁ : Set ℝ) =ᵐ[volume] S₂) : IsSupportedPDF f S₂ := by
  refine ⟨hS₂, hf.isProbabilityDensity, ?_⟩
  filter_upwards [hf.ae_mem_iff_pos, hEq] with x hx hmem
  exact hmem.symm.trans hx
/-- Non-tautology benchmark: the zero function is not a supported PDF on any set `S`. -/
theorem not_isSupportedPDF_zero (S : Set ℝ) : ¬ IsSupportedPDF 0 S :=
  fun h ↦ not_isProbabilityDensity_zero h.isProbabilityDensity

/-- A supported PDF vanishes `volume`-almost everywhere outside its support `S`. -/
theorem IsSupportedPDF.ae_eq_zero_of_notMem {f : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S) :
    ∀ᵐ x ∂volume, x ∉ S → f x = 0 := by
  filter_upwards [hf.ae_mem_iff_pos] with x hx hnot
  exact le_antisymm (not_lt.mp (hx.mpr.mt hnot)) (hf.isProbabilityDensity.nonneg x)

/-- A supported PDF is strictly positive almost everywhere on `volume.restrict S`. -/
theorem IsSupportedPDF.ae_pos_restrict {f : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S) :
    ∀ᵐ x ∂volume.restrict S, 0 < f x := by
  rw [ae_restrict_iff' hf.measurableSet]
  filter_upwards [hf.ae_mem_iff_pos] with x hx hmem
  exact hx.mp hmem

/-- `densityMeasure f` assigns zero mass to the complement of `S` for `IsSupportedPDF f S`. -/
theorem IsSupportedPDF.densityMeasure_compl_eq_zero {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) : densityMeasure f Sᶜ = 0 := by
  rw [densityMeasure_def, withDensity_apply _ hf.measurableSet.compl]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  rw [EventuallyEq, ae_restrict_iff' hf.measurableSet.compl]
  filter_upwards [hf.ae_eq_zero_of_notMem] with x hx hnot
  simp [hx hnot]

/-- `densityMeasure f` is concentrated almost everywhere on `S`. -/
theorem IsSupportedPDF.ae_mem_densityMeasure {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) : ∀ᵐ x ∂densityMeasure f, x ∈ S :=
  ae_iff.mpr hf.densityMeasure_compl_eq_zero

/-- For `IsSupportedPDF f S`, `densityMeasure f` equals `(volume.restrict S).withDensity` of
`ENNReal.ofReal ∘ f`. -/
theorem IsSupportedPDF.densityMeasure_eq_restrict_withDensity {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) :
    densityMeasure f = (volume.restrict S).withDensity fun x ↦ ENNReal.ofReal (f x) := by
  rw [← restrict_withDensity hf.measurableSet, ← densityMeasure_def,
    Measure.restrict_eq_self_of_ae_mem hf.ae_mem_densityMeasure]

/-- For `IsSupportedPDF f S`, `densityMeasure f` is absolutely continuous with respect to
`volume.restrict S`. -/
theorem IsSupportedPDF.densityMeasure_absolutelyContinuous_restrict {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) : densityMeasure f ≪ volume.restrict S := by
  rw [hf.densityMeasure_eq_restrict_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- For `IsSupportedPDF f S`, `volume.restrict S` is absolutely continuous with respect to
`densityMeasure f`. -/
theorem IsSupportedPDF.restrict_absolutelyContinuous_densityMeasure {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) : volume.restrict S ≪ densityMeasure f := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
  rw [hf.densityMeasure_eq_restrict_withDensity, withDensity_apply _ hA,
    lintegral_eq_zero_iff' hf.aemeasurable.restrict.restrict.ennreal_ofReal] at h0
  have hfalse : ∀ᵐ x ∂(volume.restrict S).restrict A, False := by
    filter_upwards [h0, ae_restrict_of_ae hf.ae_pos_restrict] with x hx0 hpos
    exact (ENNReal.ofReal_pos.mpr hpos).ne' hx0
  rw [ae_iff] at hfalse
  simpa [Measure.restrict_apply hA] using hfalse

/-- Mutual absolute continuity characterization of `densityMeasure f`-a.e. properties as
`volume.restrict S`-a.e. properties. -/
theorem IsSupportedPDF.ae_densityMeasure_iff {f : ℝ → ℝ} {S : Set ℝ} {P : ℝ → Prop}
    (hf : IsSupportedPDF f S) :
    (∀ᵐ x ∂densityMeasure f, P x) ↔ (∀ᵐ x ∂volume.restrict S, P x) :=
  ⟨fun h ↦ hf.restrict_absolutelyContinuous_densityMeasure.ae_le h,
   fun h ↦ hf.densityMeasure_absolutelyContinuous_restrict.ae_le h⟩

/-- Two PDFs `f` and `g` with common support `S` have mutually absolutely continuous density
measures. -/
theorem IsSupportedPDF.densityMeasure_absolutelyContinuous {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S) :
    densityMeasure f ≪ densityMeasure g :=
  hf.densityMeasure_absolutelyContinuous_restrict.trans
    hg.restrict_absolutelyContinuous_densityMeasure

/-- If `f` and `g` have common support `S`, then `0 < g x` holds `densityMeasure f`-almost
everywhere. -/
theorem IsSupportedPDF.ae_pos_of_common_support {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S) :
    ∀ᵐ x ∂densityMeasure f, 0 < g x :=
  hf.ae_densityMeasure_iff.mpr hg.ae_pos_restrict

/-- Pullback of a `densityMeasure f`-a.e. property along `HasLaw X (densityMeasure f) P` without
requiring Borel measurability of `Q`, via measurable null supersets. -/
private lemma ae_comp_of_hasLaw_densityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} {Q : ℝ → Prop} (hX : HasLaw X (densityMeasure f) P)
    (hQ : ∀ᵐ x ∂densityMeasure f, Q x) : ∀ᵐ ω ∂P, Q (X ω) := by
  let M : Set ℝ := toMeasurable (densityMeasure f) {x | ¬ Q x}
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_null : densityMeasure f M = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hQ
  have hPM : P (X ⁻¹' M) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hM_meas, hX.map_eq, hM_null]
  filter_upwards [compl_mem_ae_iff.mpr hPM] with ω hω
  by_contra hnot
  exact hω (subset_toMeasurable (densityMeasure f) {x | ¬ Q x} hnot)

/-- If `X` has law `densityMeasure f` for `IsSupportedPDF f S`, then `X ω ∈ S` almost surely. -/
theorem IsSupportedPDF.ae_mem_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S)
    (hX : HasLaw X (densityMeasure f) P) : ∀ᵐ ω ∂P, X ω ∈ S :=
  ae_comp_of_hasLaw_densityMeasure (Q := fun x ↦ x ∈ S) hX hf.ae_mem_densityMeasure

/-- If `f` and `g` share support `S` and `X` has law `densityMeasure f`, then `0 < g (X ω)` holds
almost surely. -/
theorem IsSupportedPDF.ae_pos_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f g : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P) : ∀ᵐ ω ∂P, 0 < g (X ω) :=
  ae_comp_of_hasLaw_densityMeasure (Q := fun x ↦ 0 < g x) hX (hf.ae_pos_of_common_support hg)

/-! ### 2. Canonical probability distribution bridges -/

/-- `densityMeasure (exponentialPDFReal lam)` coincides with `expMeasure lam`. -/
@[simp, grind =]
theorem densityMeasure_exponentialPDFReal (lam : ℝ) :
    densityMeasure (exponentialPDFReal lam) = expMeasure lam := by rfl

/-- For `lam > 0`, `exponentialPDFReal lam` is a supported PDF on `(0, +∞)`. -/
theorem isSupportedPDF_exponentialPDFReal {lam : ℝ} (hlam : 0 < lam) :
    IsSupportedPDF (exponentialPDFReal lam) (Set.Ioi 0) := by
  let _ : IsProbabilityMeasure (densityMeasure (exponentialPDFReal lam)) := by
    rw [densityMeasure_exponentialPDFReal]
    exact isProbabilityMeasure_expMeasure hlam
  have hprob : IsProbabilityDensity (exponentialPDFReal lam) :=
    isProbabilityDensity_of_isProbabilityMeasure_densityMeasure
      (measurable_exponentialPDFReal lam).aemeasurable (exponentialPDFReal_nonneg hlam)
  refine ⟨measurableSet_Ioi, hprob, ?_⟩
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
  refine ⟨fun hx ↦ exponentialPDFReal_pos hlam hx, fun hpos ↦ ?_⟩
  by_contra hx_nlt
  have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hx_nlt) hx0
  have hzero : ENNReal.ofReal (exponentialPDFReal lam x) = 0 := exponentialPDF_of_neg hx_neg
  exact (ENNReal.ofReal_pos.mpr hpos).ne' hzero

/-- `densityMeasure (uniformPDFReal a b)` coincides with `uniformMeasure a b`. -/
@[simp, grind =]
theorem densityMeasure_uniformPDFReal (a b : ℝ) :
    densityMeasure (TauCeti.Probability.uniformPDFReal a b) =
      TauCeti.Probability.uniformMeasure a b := by
  rw [densityMeasure_def, TauCeti.Probability.uniformMeasure_eq_withDensity]
  congr 1
  funext x
  exact (TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x).symm

private lemma uniformPDFReal_nonneg {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    0 ≤ TauCeti.Probability.uniformPDFReal a b x := by
  by_cases hx : x ∈ Set.Ioc a b
  · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
    exact inv_nonneg.mpr (sub_nonneg.mpr hab)
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]

/-- For `a < b`, `uniformPDFReal a b` is a supported PDF on `(a, b)`. -/
theorem isSupportedPDF_uniformPDFReal {a b : ℝ} (hab : a < b) :
    IsSupportedPDF (TauCeti.Probability.uniformPDFReal a b) (Set.Ioo a b) := by
  let _ : IsProbabilityMeasure (densityMeasure (TauCeti.Probability.uniformPDFReal a b)) := by
    rw [densityMeasure_uniformPDFReal]
    exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hprob : IsProbabilityDensity (TauCeti.Probability.uniformPDFReal a b) :=
    isProbabilityDensity_of_isProbabilityMeasure_densityMeasure
      TauCeti.Probability.measurable_uniformPDFReal.aemeasurable (uniformPDFReal_nonneg hab.le)
  refine ⟨measurableSet_Ioo, hprob, ?_⟩
  filter_upwards [(volume : Measure ℝ).ae_ne b] with x hxb
  constructor
  · intro hx
    rw [TauCeti.Probability.uniformPDFReal_of_mem ⟨hx.1, hx.2.le⟩]
    exact inv_pos.mpr (sub_pos.mpr hab)
  · intro hpos
    by_cases hx : x ∈ Set.Ioc a b
    · exact ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx] at hpos
      exact absurd hpos (lt_irrefl 0)

/-- Real-valued probability density of the power distribution on `(0, 1)` with parameter `α`,
given by `α * x ^ (α - 1)` on `(0, 1)` and `0` otherwise. -/
def powerPDFReal (α x : ℝ) : ℝ := if x ∈ Set.Ioo 0 1 then α * x ^ (α - 1) else 0
/-- Definitional unfolding of `powerPDFReal`. -/
theorem powerPDFReal_def (α x : ℝ) :
    powerPDFReal α x = if x ∈ Set.Ioo 0 1 then α * x ^ (α - 1) else 0 := by rfl
/-- Evaluation of `powerPDFReal α` inside `(0, 1)`. -/
@[simp, grind =] theorem powerPDFReal_of_mem {α x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    powerPDFReal α x = α * x ^ (α - 1) := ite_eq_left_iff.mpr fun h ↦ absurd hx h
/-- Evaluation of `powerPDFReal α` outside `(0, 1)`. -/
@[simp, grind =] theorem powerPDFReal_of_notMem {α x : ℝ} (hx : x ∉ Set.Ioo 0 1) :
    powerPDFReal α x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hx
/-- Nonnegativity of `powerPDFReal α` for `0 ≤ α`. -/
theorem powerPDFReal_nonneg {α : ℝ} (hα : 0 ≤ α) (x : ℝ) : 0 ≤ powerPDFReal α x := by
  by_cases hx : x ∈ Set.Ioo 0 1
  · rw [powerPDFReal_of_mem hx]; exact mul_nonneg hα (Real.rpow_nonneg hx.1.le _)
  · rw [powerPDFReal_of_notMem hx]
/-- Measurability of `powerPDFReal α`. -/
@[fun_prop] theorem measurable_powerPDFReal (α : ℝ) : Measurable (powerPDFReal α) :=
  Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

/-- For `α > 0`, `powerPDFReal α` equals `betaPDFReal α 1` pointwise on `ℝ`. -/
theorem powerPDFReal_eq_betaPDFReal {α : ℝ} (hα : 0 < α) :
    powerPDFReal α = betaPDFReal α 1 := by
  have hbeta : ProbabilityTheory.beta α 1 = 1 / α := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, mul_one, Real.Gamma_add_one hα.ne']
    field_simp [(Real.Gamma_pos_of_pos hα).ne', hα.ne']
  funext x
  by_cases hx : x ∈ Set.Ioo 0 1
  · rw [powerPDFReal_of_mem hx, betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩, hbeta, one_div_one_div,
      sub_self, Real.rpow_zero, mul_one]
  · rw [powerPDFReal_of_notMem hx, betaPDFReal,
      ite_eq_right (show ¬ (0 < x ∧ x < 1) from hx)]

/-- For `α > 0`, `powerPDFReal α` agrees `volume`-almost everywhere with `betaPDFReal α 1`. -/
theorem powerPDFReal_ae_eq_betaPDFReal {α : ℝ} (hα : 0 < α) :
    powerPDFReal α =ᵐ[volume] betaPDFReal α 1 :=
  EventuallyEq.of_eq (powerPDFReal_eq_betaPDFReal hα)

/-- For `α > 0`, `densityMeasure (powerPDFReal α)` coincides with `betaMeasure α 1`. -/
theorem densityMeasure_powerPDFReal {α : ℝ} (hα : 0 < α) :
    densityMeasure (powerPDFReal α) = betaMeasure α 1 := by
  rw [powerPDFReal_eq_betaPDFReal hα, densityMeasure_def,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]

/-- For `α > 0`, `powerPDFReal α` is a supported PDF on `(0, 1)`. -/
theorem isSupportedPDF_powerPDFReal {α : ℝ} (hα : 0 < α) :
    IsSupportedPDF (powerPDFReal α) (Set.Ioo 0 1) := by
  let _ : IsProbabilityMeasure (densityMeasure (powerPDFReal α)) := by
    rw [densityMeasure_powerPDFReal hα]
    exact isProbabilityMeasureBeta hα one_pos
  have hprob : IsProbabilityDensity (powerPDFReal α) :=
    isProbabilityDensity_of_isProbabilityMeasure_densityMeasure
      (measurable_powerPDFReal α).aemeasurable (powerPDFReal_nonneg hα.le)
  refine ⟨measurableSet_Ioo, hprob, ae_of_all _ fun x ↦ ?_⟩
  constructor
  · intro hx
    rw [powerPDFReal_of_mem hx]
    exact mul_pos hα (Real.rpow_pos_of_pos hx.1 _)
  · intro hpos
    by_contra hx
    rw [powerPDFReal_of_notMem hx] at hpos
    exact lt_irrefl 0 hpos

/-- At `α = 1`, `powerPDFReal 1` agrees `volume`-almost everywhere with `uniformPDFReal 0 1`. -/
theorem powerPDFReal_one_ae_eq_uniformPDFReal :
    powerPDFReal 1 =ᵐ[volume] TauCeti.Probability.uniformPDFReal 0 1 := by
  filter_upwards [(volume : Measure ℝ).ae_ne 1] with x hx1
  by_cases hx : x ∈ Set.Ioo 0 1
  · rw [powerPDFReal_of_mem hx, TauCeti.Probability.uniformPDFReal_of_mem ⟨hx.1, hx.2.le⟩]
    simp
  · have hx_not_ioc : x ∉ Set.Ioc 0 1 := fun hmem ↦ hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
    rw [powerPDFReal_of_notMem hx, TauCeti.Probability.uniformPDFReal_of_notMem hx_not_ioc]

/-- At `α = 1`, `densityMeasure (powerPDFReal 1)` coincides with `uniformMeasure 0 1`. -/
@[simp, grind =]
theorem densityMeasure_powerPDFReal_one :
    densityMeasure (powerPDFReal 1) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [densityMeasure_powerPDFReal one_pos, TauCeti.Probability.betaMeasure_one_one]

/-- `densityMeasure (weibullPDFReal k lam)` coincides with `weibullMeasure k lam`. -/
@[simp, grind =]
theorem densityMeasure_weibullPDFReal (k lam : ℝ) :
    densityMeasure (TauCeti.Probability.weibullPDFReal k lam) =
      TauCeti.Probability.weibullMeasure k lam := by
  rw [densityMeasure_def, TauCeti.Probability.weibullMeasure_def]
  congr 1
  funext x
  exact (TauCeti.Probability.weibullPDF_eq_ofReal k lam x).symm

/-- For `k > 0` and `lam > 0`, `weibullPDFReal k lam` is a supported PDF on `(0, +∞)`. -/
theorem isSupportedPDF_weibullPDFReal {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    IsSupportedPDF (TauCeti.Probability.weibullPDFReal k lam) (Set.Ioi 0) := by
  let _ : IsProbabilityMeasure (densityMeasure (TauCeti.Probability.weibullPDFReal k lam)) := by
    rw [densityMeasure_weibullPDFReal]
    exact TauCeti.Probability.isProbabilityMeasure_weibullMeasure hk hlam
  have hprob : IsProbabilityDensity (TauCeti.Probability.weibullPDFReal k lam) :=
    isProbabilityDensity_of_isProbabilityMeasure_densityMeasure
      (TauCeti.Probability.measurable_weibullPDFReal k lam).aemeasurable
      (TauCeti.Probability.weibullPDFReal_nonneg k lam)
  refine ⟨measurableSet_Ioi, hprob, ae_of_all _ fun x ↦ ?_⟩
  exact (TauCeti.Probability.weibullPDFReal_pos_iff hk hlam).symm

/-- Real-valued Weibull density in the rate-scale parametrization `W2(α, lam)`:
`lam * α * x ^ (α - 1) * exp (-lam * x ^ α)` for `α > 0`, `lam > 0`, `x > 0`, and `0` otherwise. -/
def weibull2PDFReal (α lam x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < lam ∧ 0 < x then lam * α * x ^ (α - 1) * Real.exp (-lam * x ^ α) else 0
/-- Definitional unfolding of `weibull2PDFReal`. -/
theorem weibull2PDFReal_def (α lam x : ℝ) :
    weibull2PDFReal α lam x =
      if 0 < α ∧ 0 < lam ∧ 0 < x then
        lam * α * x ^ (α - 1) * Real.exp (-lam * x ^ α)
      else 0 := by rfl
/-- Evaluation of `weibull2PDFReal α lam x` for `α > 0`, `lam > 0`, and `x > 0`. -/
@[simp, grind =]
theorem weibull2PDFReal_of_pos {α lam x : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hx : 0 < x) :
    weibull2PDFReal α lam x = lam * α * x ^ (α - 1) * Real.exp (-lam * x ^ α) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα, hlam, hx⟩ h
/-- `weibull2PDFReal α lam x` vanishes for `x ≤ 0`. -/
@[simp, grind =] theorem weibull2PDFReal_of_nonpos {x : ℝ} (hx : x ≤ 0) (α lam : ℝ) :
    weibull2PDFReal α lam x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 (not_lt.mpr hx)
/-- `weibull2PDFReal α lam x` vanishes when `α ≤ 0`. -/
@[simp] theorem weibull2PDFReal_of_shape_nonpos {α : ℝ} (hα : α ≤ 0) (lam x : ℝ) :
    weibull2PDFReal α lam x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hα)
/-- `weibull2PDFReal α lam x` vanishes when `lam ≤ 0`. -/
@[simp] theorem weibull2PDFReal_of_rate_nonpos {lam : ℝ} (hlam : lam ≤ 0) (α x : ℝ) :
    weibull2PDFReal α lam x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (not_lt.mpr hlam)
/-- Nonnegativity of `weibull2PDFReal α lam x` for all parameters and points. -/
theorem weibull2PDFReal_nonneg (α lam x : ℝ) : 0 ≤ weibull2PDFReal α lam x := by
  rw [weibull2PDFReal_def]; split_ifs with h
  · exact mul_nonneg (mul_nonneg (mul_nonneg h.2.1.le h.1.le) (Real.rpow_nonneg h.2.2.le _))
      (Real.exp_pos _).le
  · exact le_rfl
/-- Measurability of `weibull2PDFReal α lam`. -/
@[fun_prop] theorem measurable_weibull2PDFReal (α lam : ℝ) : Measurable (weibull2PDFReal α lam) :=
  Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Exact parametrization identity `weibull2PDFReal α lam = weibullPDFReal α (lam ^ (-1 / α))` for
`α > 0` and `lam > 0`. -/
theorem weibull2PDFReal_eq_weibullPDFReal {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    weibull2PDFReal α lam = TauCeti.Probability.weibullPDFReal α (lam ^ (-1 / α)) := by
  set s : ℝ := lam ^ (-1 / α)
  have hs : 0 < s := Real.rpow_pos_of_pos hlam (-1 / α)
  have hs_pow : s ^ α = lam⁻¹ := by
    dsimp only [s]
    rw [← Real.rpow_mul hlam.le, div_mul_cancel₀ (-1) hα.ne', Real.rpow_neg_one]
  funext x
  rcases le_or_gt x 0 with hx | hx
  · rw [weibull2PDFReal_of_nonpos hx, TauCeti.Probability.weibullPDFReal_of_nonpos hx]
  · rw [weibull2PDFReal_of_pos hα hlam hx, TauCeti.Probability.weibullPDFReal_of_pos hα hs hx]
    have hexp : -(x / s) ^ α = -lam * x ^ α := by
      rw [Real.div_rpow hx.le hs.le, hs_pow, div_inv_eq_mul, mul_comm, neg_mul]
    have hmul_s : s * s ^ (α - 1) = lam⁻¹ := by
      calc s * s ^ (α - 1) = s ^ (1 : ℝ) * s ^ (α - 1) := by rw [Real.rpow_one]
        _ = s ^ (1 + (α - 1)) := (Real.rpow_add hs 1 (α - 1)).symm
        _ = s ^ α := by ring_nf
        _ = lam⁻¹ := hs_pow
    rw [hexp, Real.div_rpow hx.le hs.le]
    congr 1
    calc lam * α * x ^ (α - 1)
        = α * x ^ (α - 1) / lam⁻¹ := by field_simp [hlam.ne']
      _ = α * x ^ (α - 1) / (s * s ^ (α - 1)) := by rw [hmul_s]
      _ = (α / s) * (x ^ (α - 1) / s ^ (α - 1)) := by field_simp [hs.ne']

/-- For `α > 0` and `lam > 0`, `densityMeasure (weibull2PDFReal α lam)` coincides with
`weibullMeasure α (lam ^ (-1 / α))`. -/
theorem densityMeasure_weibull2PDFReal {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    densityMeasure (weibull2PDFReal α lam) =
      TauCeti.Probability.weibullMeasure α (lam ^ (-1 / α)) := by
  rw [weibull2PDFReal_eq_weibullPDFReal hα hlam, densityMeasure_weibullPDFReal]

/-- For `α > 0` and `lam > 0`, `weibull2PDFReal α lam` is a supported PDF on `(0, +∞)`. -/
theorem isSupportedPDF_weibull2PDFReal {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IsSupportedPDF (weibull2PDFReal α lam) (Set.Ioi 0) := by
  rw [weibull2PDFReal_eq_weibullPDFReal hα hlam]
  exact isSupportedPDF_weibullPDFReal hα (Real.rpow_pos_of_pos hlam _)

/-- For `v ≠ 0`, `densityMeasure (logNormalPDFReal m v)` coincides with `logNormalMeasure m v`. -/
theorem densityMeasure_logNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    densityMeasure (TauCeti.Probability.logNormalPDFReal m v) =
      TauCeti.Probability.logNormalMeasure m v := by
  rw [densityMeasure_def, TauCeti.Probability.logNormalMeasure_eq_withDensity m hv]
  congr 1
  funext x
  exact (TauCeti.Probability.logNormalPDF_eq_ofReal m v x).symm

/-- For `v ≠ 0`, `logNormalPDFReal m v` is a supported PDF on `(0, +∞)`. -/
theorem isSupportedPDF_logNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsSupportedPDF (TauCeti.Probability.logNormalPDFReal m v) (Set.Ioi 0) := by
  let _ : IsProbabilityMeasure (densityMeasure (TauCeti.Probability.logNormalPDFReal m v)) := by
    rw [densityMeasure_logNormalPDFReal m hv]
    infer_instance
  have hprob : IsProbabilityDensity (TauCeti.Probability.logNormalPDFReal m v) :=
    isProbabilityDensity_of_isProbabilityMeasure_densityMeasure
      (TauCeti.Probability.measurable_logNormalPDFReal m v).aemeasurable
      (TauCeti.Probability.logNormalPDFReal_nonneg m v)
  refine ⟨measurableSet_Ioi, hprob, ae_of_all _ fun x ↦ ?_⟩
  constructor
  · exact TauCeti.Probability.logNormalPDFReal_pos m hv
  · intro hpos
    by_contra hx
    rw [TauCeti.Probability.logNormalPDFReal_of_nonpos (not_lt.mp hx)] at hpos
    exact lt_irrefl 0 hpos

/-! ### 3. Information and dispersion functionals and measure-level bridges -/

/-- Position-freeness (translation invariance) of Euclidean Shannon differential entropy on `ℝ`:
shifting a density by `b` preserves `shannonDiffEntropy`. -/
theorem shannonDiffEntropy_comp_sub (f : ℝ → ℝ) (b : ℝ) :
    shannonDiffEntropy (fun x ↦ f (x - b)) = shannonDiffEntropy f := by
  rw [shannonDiffEntropy_def, shannonDiffEntropy_def,
    integral_sub_right_eq_self (fun x : ℝ ↦ f x * Real.log (f x)) b]

/-- Translation of an a.e. measurable density by `b` corresponds to pushing forward
`densityMeasure f` along `(· + b)`. -/
theorem densityMeasure_comp_sub {f : ℝ → ℝ} (b : ℝ) (hf : AEMeasurable f volume) :
    densityMeasure (fun x ↦ f (x - b)) = (densityMeasure f).map (fun x ↦ x + b) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight b
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_right volume b
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hf_sub : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (f (x - b))) volume :=
    (hf.comp_quasiMeasurePreserving (measurePreserving_sub_right volume b).quasiMeasurePreserving
      ).ennreal_ofReal
  rw [show (fun x : ℝ ↦ x + b) = e from rfl, lintegral_map hφ e.measurable, densityMeasure_def,
    densityMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hf_sub hφ.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun x ↦ φ (e x)) hf.ennreal_ofReal
      (hφ.comp e.measurable).aemeasurable,
    ← hmp.lintegral_comp_emb e.measurableEmbedding]
  congr 1
  funext x
  simp [e]

/-- Random-variable translation invariance of Lebesgue differential entropy `diffEntropy`:
`X` and `X + b` have identical differential entropy. -/
theorem diffEntropy_map_fun_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (b : ℝ) (hX : AEMeasurable X P) :
    diffEntropy (P.map fun ω ↦ X ω + b) = diffEntropy (P.map X) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [show (fun ω : Ω ↦ X ω + b) = (fun x : ℝ ↦ x + b) ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_add_const b).aemeasurable hX,
    diffEntropy_map_add_const]

private lemma setIntegral_mul_of_isSupportedPDF {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (h : ℝ → ℝ) :
    ∫ x in S, f x * h x = ∫ x, f x * h x := by
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [hf.ae_eq_zero_of_notMem] with x hx hnot
  rw [hx hnot, zero_mul]

private lemma integral_mul_congr_of_isSupportedPDF {f₁ f₂ h₁ h₂ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f₁ S) (hf_eq : f₁ =ᵐ[volume] f₂)
    (hh_eq : h₁ =ᵐ[volume.restrict S] h₂) :
    ∫ x, f₁ x * h₁ x = ∫ x, f₂ x * h₂ x := by
  have hh_ae : ∀ᵐ x ∂volume, x ∈ S → h₁ x = h₂ x :=
    (ae_restrict_iff' hf.measurableSet).mp hh_eq
  refine integral_congr_ae ?_
  filter_upwards [hf_eq, hf.ae_eq_zero_of_notMem, hh_ae] with x hfx hx0 hhx
  by_cases hxS : x ∈ S
  · rw [hfx, hhx hxS]
  · have hf₁0 : f₁ x = 0 := hx0 hxS
    have hf₂0 : f₂ x = 0 := hfx.symm.trans hf₁0
    rw [hf₁0, hf₂0, zero_mul, zero_mul]

/-- `MemLp ψ 2 (densityMeasure f)` is equivalent to Lebesgue integrability of `f * ψ ^ 2` when `f`
is a.e. measurable and a.e. nonnegative and `ψ` is a.e. measurable. -/
theorem memLp_two_densityMeasure_iff {f ψ : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hnn : 0 ≤ᵐ[volume] f) (hψ : AEMeasurable ψ volume) :
    MemLp ψ 2 (densityMeasure f) ↔ Integrable (fun x ↦ f x * ψ x ^ 2) volume := by
  have hψ_dm : AEStronglyMeasurable ψ (densityMeasure f) :=
    (hψ.mono_ac (densityMeasure_absolutelyContinuous f)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hψ_dm, integrable_densityMeasure_iff hf hnn]
  simp only [smul_eq_mul]

/-- If `X` has law `densityMeasure f` for an a.e. measurable, a.e. nonnegative `f` and `ψ` is a.e.
measurable, then `MemLp (ψ ∘ X) 2 P` is equivalent to Lebesgue integrability of `f * ψ ^ 2`. -/
theorem memLp_two_comp_of_hasLaw_densityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f ψ : ℝ → ℝ} (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hψ : AEMeasurable ψ volume) (hX : HasLaw X (densityMeasure f) P) :
    MemLp (fun ω ↦ ψ (X ω)) 2 P ↔ Integrable (fun x ↦ f x * ψ x ^ 2) volume := by
  have hψ_map : AEStronglyMeasurable ψ (P.map X) :=
    hX.map_eq ▸ (hψ.mono_ac (densityMeasure_absolutelyContinuous f)).aestronglyMeasurable
  rw [show (fun ω ↦ ψ (X ω)) = ψ ∘ X from rfl,
    ← memLp_map_measure_iff hψ_map hX.aemeasurable, hX.map_eq,
    memLp_two_densityMeasure_iff hf hnn hψ]

/-- If `X` has law `densityMeasure f` and `ψ₁, ψ₂` are `volume`-a.e. measurable, then
`cov[ψ₁ ∘ X, ψ₂ ∘ X; P] = cov[ψ₁, ψ₂; densityMeasure f]`. -/
theorem covariance_comp_eq_covariance_densityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : AEMeasurable ψ₁ volume)
    (hψ₂ : AEMeasurable ψ₂ volume) (hX : HasLaw X (densityMeasure f) P) :
    cov[fun ω ↦ ψ₁ (X ω), fun ω ↦ ψ₂ (X ω); P] = cov[ψ₁, ψ₂; densityMeasure f] := by
  have h₁ : AEStronglyMeasurable ψ₁ (P.map X) :=
    hX.map_eq ▸ (hψ₁.mono_ac (densityMeasure_absolutelyContinuous f)).aestronglyMeasurable
  have h₂ : AEStronglyMeasurable ψ₂ (P.map X) :=
    hX.map_eq ▸ (hψ₂.mono_ac (densityMeasure_absolutelyContinuous f)).aestronglyMeasurable
  rw [← covariance_map_fun h₁ h₂ hX.aemeasurable, hX.map_eq]

private lemma integral_comp_eq_integral_densityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f ψ : ℝ → ℝ} (hψ : AEMeasurable ψ volume)
    (hX : HasLaw X (densityMeasure f) P) :
    ∫ ω, ψ (X ω) ∂P = ∫ x, ψ x ∂densityMeasure f := by
  have hψ_map : AEStronglyMeasurable ψ (P.map X) :=
    hX.map_eq ▸ (hψ.mono_ac (densityMeasure_absolutelyContinuous f)).aestronglyMeasurable
  rw [← integral_map hX.aemeasurable hψ_map, hX.map_eq]

private lemma variance_comp_eq_variance_densityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f ψ : ℝ → ℝ} (hψ : AEMeasurable ψ volume)
    (hX : HasLaw X (densityMeasure f) P) :
    Var[fun ω ↦ ψ (X ω); P] = Var[ψ; densityMeasure f] := by
  have hψ_map : AEMeasurable ψ (P.map X) :=
    hX.map_eq ▸ hψ.mono_ac (densityMeasure_absolutelyContinuous f)
  rw [show (fun ω ↦ ψ (X ω)) = ψ ∘ X from rfl, ← variance_map hψ_map hX.aemeasurable, hX.map_eq]

private lemma variance_densityMeasure_eq_integral_sub_sq {f ψ : ℝ → ℝ}
    (hf : IsProbabilityDensity f) (hψ : AEMeasurable ψ volume)
    (hsq : Integrable (fun x ↦ f x * ψ x ^ 2) volume) :
    Var[ψ; densityMeasure f] = (∫ x, f x * ψ x ^ 2) - (∫ x, f x * ψ x) ^ 2 := by
  let _ : IsProbabilityMeasure (densityMeasure f) :=
    IsProbabilityDensity.isProbabilityMeasure_densityMeasure hf
  have hf_am : AEMeasurable f volume := hf.integrable.aestronglyMeasurable.aemeasurable
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ hf.nonneg
  have hLp : MemLp ψ 2 (densityMeasure f) :=
    (memLp_two_densityMeasure_iff hf_am hf_nn hψ).mpr hsq
  rw [variance_eq_sub hLp, integral_densityMeasure hf_am hf_nn,
    integral_densityMeasure hf_am hf_nn]
  simp [Pi.pow_apply, smul_eq_mul]

/-- Kerridge inaccuracy `I(f; g) = -∫ x, f x * log (g x)` of probability densities `f` and `g`
on `ℝ`. -/
def inaccuracy (f g : ℝ → ℝ) : ℝ :=
  -∫ x, f x * Real.log (g x)

/-- Definitional unfolding of `inaccuracy`. -/
theorem inaccuracy_def (f g : ℝ → ℝ) :
    inaccuracy f g = -∫ x, f x * Real.log (g x) := by rfl

/-- Kerridge inaccuracy of a density with itself reduces to Euclidean Shannon differential
entropy. -/
@[simp, grind =]
theorem inaccuracy_self (f : ℝ → ℝ) : inaccuracy f f = shannonDiffEntropy f := by
  rw [inaccuracy_def, shannonDiffEntropy_def]

/-- Congruence of `inaccuracy` under `volume`-a.e. equality of `f` and `volume.restrict S`-a.e.
equality of `g` when `IsSupportedPDF f₁ S`. -/
theorem inaccuracy_congr_ae {f₁ f₂ g₁ g₂ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f₁ S) (hf_eq : f₁ =ᵐ[volume] f₂)
    (hg_eq : g₁ =ᵐ[volume.restrict S] g₂) :
    inaccuracy f₁ g₁ = inaccuracy f₂ g₂ := by
  rw [inaccuracy_def, inaccuracy_def]
  exact congrArg Neg.neg (integral_mul_congr_of_isSupportedPDF hf hf_eq
    (hg_eq.mono fun _ hx ↦ congrArg Real.log hx))

/-- Representation of `inaccuracy f g` as the expectation `∫ x, -log (g x) ∂densityMeasure f`. -/
theorem inaccuracy_eq_integral_densityMeasure {f : ℝ → ℝ} (g : ℝ → ℝ)
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    inaccuracy f g = ∫ x, -Real.log (g x) ∂densityMeasure f := by
  rw [integral_densityMeasure hf hnn, inaccuracy_def, ← integral_neg]
  congr 1
  funext x
  simp [smul_eq_mul]

/-- Set-integral representation of `inaccuracy f g` over the support `S` of `f`. -/
theorem inaccuracy_eq_setIntegral {f : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S)
    (g : ℝ → ℝ) : inaccuracy f g = -∫ x in S, f x * Real.log (g x) := by
  rw [inaccuracy_def, setIntegral_mul_of_isSupportedPDF hf]

/-- Half-line integral representation of `inaccuracy f g` when `f` is supported on `(0, +∞)`. -/
theorem inaccuracy_eq_integral_Ioi {f : ℝ → ℝ} (hf : IsSupportedPDF f (Set.Ioi 0))
    (g : ℝ → ℝ) : inaccuracy f g = -∫ x in Set.Ioi 0, f x * Real.log (g x) :=
  inaccuracy_eq_setIntegral hf g

/-- Random-variable expectation bridge: if `X` has law `densityMeasure f` for a probability density
`f` and a.e. measurable `g`, then `𝔼[-log g(X)] = inaccuracy f g`. -/
theorem integral_neg_log_comp_eq_inaccuracy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f g : ℝ → ℝ} (hf : IsProbabilityDensity f) (hg : AEMeasurable g volume)
    (hX : HasLaw X (densityMeasure f) P) :
    ∫ ω, -Real.log (g (X ω)) ∂P = inaccuracy f g := by
  have hf_am : AEMeasurable f volume := hf.integrable.aestronglyMeasurable.aemeasurable
  rw [integral_comp_eq_integral_densityMeasure (ψ := fun x ↦ -Real.log (g x)) hg.log.neg hX,
    ← inaccuracy_eq_integral_densityMeasure g hf_am (ae_of_all _ hf.nonneg)]

/-- If `X` and `Y` have laws `densityMeasure f` and `densityMeasure g` for supported PDFs `f, g`
on `S` and are identically distributed (`P₁.map X = P₂.map Y`), then Kerridge inaccuracy reduces
to Euclidean Shannon differential entropy. -/
theorem inaccuracy_eq_shannonDiffEntropy_of_map_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P₁) (hY : HasLaw Y (densityMeasure g) P₂)
    (hmap : P₁.map X = P₂.map Y) :
    inaccuracy f g = shannonDiffEntropy f := by
  have hdm : densityMeasure f = densityMeasure g := hX.map_eq.symm.trans (hmap.trans hY.map_eq)
  have hfg : f =ᵐ[volume] g :=
    (densityMeasure_eq_iff_ae_eq hf.aemeasurable hg.aemeasurable
      (ae_of_all _ hf.isProbabilityDensity.nonneg)
      (ae_of_all _ hg.isProbabilityDensity.nonneg)).mp hdm
  rw [inaccuracy_congr_ae hf EventuallyEq.rfl (ae_restrict_of_ae hfg.symm), inaccuracy_self]

/-- Density Kullback–Leibler divergence `K(f : g) = ∫ x, f x * log (f x / g x)` on `ℝ`. -/
def klDensity (f g : ℝ → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x / g x)

/-- Definitional unfolding of `klDensity`. -/
theorem klDensity_def (f g : ℝ → ℝ) :
    klDensity f g = ∫ x, f x * Real.log (f x / g x) := by rfl

/-- Density Kullback–Leibler divergence of any function with itself vanishes. -/
@[simp, grind =]
theorem klDensity_self (f : ℝ → ℝ) : klDensity f f = 0 := by
  rw [klDensity_def]
  have hzero : (fun x : ℝ ↦ f x * Real.log (f x / f x)) = fun _ ↦ 0 := by
    funext x
    by_cases hx : f x = 0
    · simp [hx]
    · simp [div_self hx]
  rw [hzero, integral_zero]

/-- Congruence of `klDensity` under `volume`-a.e. equality of `f` and `volume.restrict S`-a.e.
equality of `g` when `IsSupportedPDF f₁ S`. -/
theorem klDensity_congr_ae {f₁ f₂ g₁ g₂ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f₁ S) (hf_eq : f₁ =ᵐ[volume] f₂)
    (hg_eq : g₁ =ᵐ[volume.restrict S] g₂) :
    klDensity f₁ g₁ = klDensity f₂ g₂ := by
  rw [klDensity_def, klDensity_def]
  refine integral_mul_congr_of_isSupportedPDF hf hf_eq ?_
  filter_upwards [ae_restrict_of_ae hf_eq, hg_eq] with x hfx hgx
  rw [hfx, hgx]

/-- Representation of `klDensity f g` as `∫ x, log (f x / g x) ∂densityMeasure f`. -/
theorem klDensity_eq_integral_densityMeasure {f : ℝ → ℝ} (g : ℝ → ℝ)
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    klDensity f g = ∫ x, Real.log (f x / g x) ∂densityMeasure f := by
  rw [integral_densityMeasure hf hnn, klDensity_def]
  congr 1

/-- Set-integral representation of `klDensity f g` over the support `S` of `f`. -/
theorem klDensity_eq_setIntegral {f : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S)
    (g : ℝ → ℝ) : klDensity f g = ∫ x in S, f x * Real.log (f x / g x) := by
  rw [klDensity_def, setIntegral_mul_of_isSupportedPDF hf]

/-- Half-line integral representation of `klDensity f g` when `f` is supported on `(0, +∞)`. -/
theorem klDensity_eq_integral_Ioi {f : ℝ → ℝ} (hf : IsSupportedPDF f (Set.Ioi 0))
    (g : ℝ → ℝ) : klDensity f g = ∫ x in Set.Ioi 0, f x * Real.log (f x / g x) :=
  klDensity_eq_setIntegral hf g

/-- Random-variable expectation bridge: if `X` has law `densityMeasure f` for a probability density
`f` and a.e. measurable `g`, then `𝔼[log (f(X) / g(X))] = klDensity f g`. -/
theorem integral_log_div_comp_eq_klDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f g : ℝ → ℝ} (hf : IsProbabilityDensity f) (hg : AEMeasurable g volume)
    (hX : HasLaw X (densityMeasure f) P) :
    ∫ ω, Real.log (f (X ω) / g (X ω)) ∂P = klDensity f g := by
  have hf_am : AEMeasurable f volume := hf.integrable.aestronglyMeasurable.aemeasurable
  rw [integral_comp_eq_integral_densityMeasure (ψ := fun x ↦ Real.log (f x / g x))
      (hf_am.div hg).log hX,
    ← klDensity_eq_integral_densityMeasure g hf_am (ae_of_all _ hf.nonneg)]

/-- Log-likelihood ratio bridge: for `f` and `g` with common support `S`, the measure-theoretic
log-likelihood ratio `llr (densityMeasure f) (densityMeasure g)` agrees `densityMeasure f`-almost
everywhere with `fun x ↦ Real.log (f x / g x)`. -/
theorem llr_densityMeasure_ae_eq {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S) :
    llr (densityMeasure f) (densityMeasure g) =ᵐ[densityMeasure f]
      fun x ↦ Real.log (f x / g x) := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  let _ : IsProbabilityMeasure (densityMeasure g) := hg.isProbabilityMeasure_densityMeasure
  have hac_fg : densityMeasure f ≪ densityMeasure g := hf.densityMeasure_absolutelyContinuous hg
  have hchain :
      (densityMeasure f).rnDeriv (densityMeasure g) * (densityMeasure g).rnDeriv volume =ᵐ[volume]
        (densityMeasure f).rnDeriv volume :=
    Measure.rnDeriv_mul_rnDeriv hac_fg
  have hprod_vol : ∀ᵐ x ∂volume,
      (densityMeasure f).rnDeriv (densityMeasure g) x * ENNReal.ofReal (g x) =
        ENNReal.ofReal (f x) := by
    filter_upwards [hchain, rnDeriv_densityMeasure_ae_eq hf.aemeasurable,
      rnDeriv_densityMeasure_ae_eq hg.aemeasurable] with x hch hrf hrg
    calc (densityMeasure f).rnDeriv (densityMeasure g) x * ENNReal.ofReal (g x)
        = (densityMeasure f).rnDeriv (densityMeasure g) x *
            (densityMeasure g).rnDeriv volume x := by rw [hrg]
      _ = (densityMeasure f).rnDeriv volume x := hch
      _ = ENNReal.ofReal (f x) := hrf
  have hlt_top : ∀ᵐ x ∂densityMeasure f,
      (densityMeasure f).rnDeriv (densityMeasure g) x < ⊤ :=
    hac_fg.ae_le (Measure.rnDeriv_lt_top (densityMeasure f) (densityMeasure g))
  filter_upwards [(densityMeasure_absolutelyContinuous f).ae_le hprod_vol, hlt_top,
    hf.ae_pos_of_common_support hf, hf.ae_pos_of_common_support hg]
    with x hprod hx_top hfx_pos hgx_pos
  have hreal : ((densityMeasure f).rnDeriv (densityMeasure g) x).toReal * g x = f x := by
    have htr := congrArg ENNReal.toReal hprod
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hgx_pos.le,
      ENNReal.toReal_ofReal hfx_pos.le] at htr
  have hdiv : ((densityMeasure f).rnDeriv (densityMeasure g) x).toReal = f x / g x :=
    (eq_div_iff hgx_pos.ne').mpr hreal
  rw [llr_def]
  dsimp only
  rw [hdiv]

/-- Under `IsSupportedPDF f S`, `IsSupportedPDF g S`, and Lebesgue integrability of
`f * log (f / g)`, Mathlib's `klDiv (densityMeasure f) (densityMeasure g)` equals
`ENNReal.ofReal (klDensity f g)`. -/
theorem klDiv_densityMeasure_eq_ofReal_klDensity {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hint : Integrable (fun x ↦ f x * Real.log (f x / g x)) volume) :
    klDiv (densityMeasure f) (densityMeasure g) = ENNReal.ofReal (klDensity f g) := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  let _ : IsProbabilityMeasure (densityMeasure g) := hg.isProbabilityMeasure_densityMeasure
  have hac : densityMeasure f ≪ densityMeasure g := hf.densityMeasure_absolutelyContinuous hg
  have hllr_eq := llr_densityMeasure_ae_eq hf hg
  have hint_dm : Integrable (fun x ↦ Real.log (f x / g x)) (densityMeasure f) := by
    rw [integrable_densityMeasure_iff hf.aemeasurable (ae_of_all _ hf.isProbabilityDensity.nonneg)]
    simpa [smul_eq_mul] using hint
  have hint_llr : Integrable (llr (densityMeasure f) (densityMeasure g)) (densityMeasure f) :=
    hint_dm.congr hllr_eq.symm
  rw [klDiv_of_ac_of_integrable hac hint_llr, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr_eq,
    ← klDensity_eq_integral_densityMeasure g hf.aemeasurable
      (ae_of_all _ hf.isProbabilityDensity.nonneg)]

/-- For supported PDFs `f` and `g` on `S`, `(klDiv (densityMeasure f) (densityMeasure g)).toReal`
equals `klDensity f g`. -/
theorem toReal_klDiv_densityMeasure_eq_klDensity {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S) :
    (klDiv (densityMeasure f) (densityMeasure g)).toReal = klDensity f g := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  let _ : IsProbabilityMeasure (densityMeasure g) := hg.isProbabilityMeasure_densityMeasure
  have hac : densityMeasure f ≪ densityMeasure g := hf.densityMeasure_absolutelyContinuous hg
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae (llr_densityMeasure_ae_eq hf hg),
    ← klDensity_eq_integral_densityMeasure g hf.aemeasurable
      (ae_of_all _ hf.isProbabilityDensity.nonneg)]

/-- Gibbs' inequality for density Kullback–Leibler divergence: for supported PDFs `f` and `g` on
common support `S`, `0 ≤ klDensity f g`. -/
theorem klDensity_nonneg {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S) :
    0 ≤ klDensity f g := by
  rw [← toReal_klDiv_densityMeasure_eq_klDensity hf hg]
  exact ENNReal.toReal_nonneg

/-- Converse Gibbs' inequality at the measure level: under integrability of `f * log (f / g)`,
`klDensity f g = 0` if and only if `densityMeasure f = densityMeasure g`. -/
theorem klDensity_eq_zero_iff {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hint : Integrable (fun x ↦ f x * Real.log (f x / g x)) volume) :
    klDensity f g = 0 ↔ densityMeasure f = densityMeasure g := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  let _ : IsProbabilityMeasure (densityMeasure g) := hg.isProbabilityMeasure_densityMeasure
  rw [← klDiv_eq_zero_iff, klDiv_densityMeasure_eq_ofReal_klDensity hf hg hint,
    ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (klDensity_nonneg hf hg)⟩

/-- Converse Gibbs' inequality in `volume`-a.e. density form: under integrability of
`f * log (f / g)`, `klDensity f g = 0` if and only if `f =ᵐ[volume] g`. -/
theorem klDensity_eq_zero_iff_ae_eq {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hint : Integrable (fun x ↦ f x * Real.log (f x / g x)) volume) :
    klDensity f g = 0 ↔ f =ᵐ[volume] g := by
  rw [klDensity_eq_zero_iff hf hg hint,
    densityMeasure_eq_iff_ae_eq hf.aemeasurable hg.aemeasurable
      (ae_of_all _ hf.isProbabilityDensity.nonneg) (ae_of_all _ hg.isProbabilityDensity.nonneg)]

/-- Converse Gibbs' inequality for random variables: if `X` has law `densityMeasure f` and `Y` has
law `densityMeasure g` for supported PDFs `f, g` on `S` with integrable `f * log (f / g)`, then
`klDensity f g = 0` if and only if `X` and `Y` are identically distributed (`P₁.map X = P₂.map Y`).
-/
theorem klDensity_eq_zero_iff_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hint : Integrable (fun x ↦ f x * Real.log (f x / g x)) volume)
    (hX : HasLaw X (densityMeasure f) P₁) (hY : HasLaw Y (densityMeasure g) P₂) :
    klDensity f g = 0 ↔ P₁.map X = P₂.map Y := by
  rw [klDensity_eq_zero_iff hf hg hint, hX.map_eq, hY.map_eq]

private lemma mul_log_div_ae_eq_sub {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S) :
    (fun x ↦ f x * Real.log (f x / g x)) =ᵐ[volume]
      fun x ↦ f x * Real.log (f x) - f x * Real.log (g x) := by
  filter_upwards [hf.ae_mem_iff_pos, hg.ae_mem_iff_pos] with x hfx hgx
  by_cases hxS : x ∈ S
  · rw [Real.log_div (hfx.mp hxS).ne' (hgx.mp hxS).ne', mul_sub]
  · have hf0 : f x = 0 :=
      le_antisymm (not_lt.mp (hfx.mpr.mt hxS)) (hf.isProbabilityDensity.nonneg x)
    simp [hf0]

/-- Integrability of `f * log (f / g)` from integrability of `f * log f` and `f * log g` for
supported PDFs `f, g` on common support `S`. -/
theorem integrable_mul_log_div_of_integrable {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hf_int : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hg_int : Integrable (fun x ↦ f x * Real.log (g x)) volume) :
    Integrable (fun x ↦ f x * Real.log (f x / g x)) volume :=
  (hf_int.sub hg_int).congr (mul_log_div_ae_eq_sub hf hg).symm

/-- Decomposition of density Kullback–Leibler divergence into Kerridge inaccuracy minus Euclidean
Shannon differential entropy: `klDensity f g = inaccuracy f g - shannonDiffEntropy f`. -/
theorem klDensity_eq_inaccuracy_sub_shannonDiffEntropy {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hf_int : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hg_int : Integrable (fun x ↦ f x * Real.log (g x)) volume) :
    klDensity f g = inaccuracy f g - shannonDiffEntropy f := by
  rw [klDensity_def, integral_congr_ae (mul_log_div_ae_eq_sub hf hg), integral_sub hf_int hg_int,
    inaccuracy_def, shannonDiffEntropy_def]
  ring

/-- Differential varentropy `VarH(f) = Var[-log f; densityMeasure f]` of a density `f` on `ℝ`. -/
def diffVarentropy (f : ℝ → ℝ) : ℝ := Var[fun x ↦ -Real.log (f x); densityMeasure f]
/-- Definitional unfolding of `diffVarentropy`. -/
theorem diffVarentropy_def (f : ℝ → ℝ) :
    diffVarentropy f = Var[fun x ↦ -Real.log (f x); densityMeasure f] := by rfl
/-- Nonnegativity of `diffVarentropy`. -/
@[simp] theorem diffVarentropy_nonneg (f : ℝ → ℝ) : 0 ≤ diffVarentropy f := variance_nonneg _ _
/-- Sign-invariance identity `diffVarentropy f = Var[log f; densityMeasure f]`. -/
theorem diffVarentropy_eq_variance_log (f : ℝ → ℝ) :
    diffVarentropy f = Var[fun x ↦ Real.log (f x); densityMeasure f] := variance_fun_neg
/-- Congruence of `diffVarentropy` under `volume`-almost everywhere equality of densities. -/
theorem diffVarentropy_congr_ae {f₁ f₂ : ℝ → ℝ} (h : f₁ =ᵐ[volume] f₂) :
    diffVarentropy f₁ = diffVarentropy f₂ := by
  rw [diffVarentropy_def, diffVarentropy_def, densityMeasure_congr_ae h]
  refine variance_congr ?_
  filter_upwards [(densityMeasure_absolutelyContinuous f₂).ae_le h] with x hx; rw [hx]
/-- Random-variable bridge: if `X` has law `densityMeasure f` for an a.e. measurable `f`, then
`Var[-log f(X); P] = diffVarentropy f`. -/
theorem variance_neg_log_comp_eq_diffVarentropy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hX : HasLaw X (densityMeasure f) P) :
    Var[fun ω ↦ -Real.log (f (X ω)); P] = diffVarentropy f :=
  variance_comp_eq_variance_densityMeasure (ψ := fun x ↦ -Real.log (f x)) hf.log.neg hX
/-- Integral second-moment formula `diffVarentropy f = ∫ f * (log f)^2 - shannonDiffEntropy f ^ 2`
for a Lebesgue probability density `f` with integrable `f * (log f)^2`. -/
theorem diffVarentropy_eq_integral_sub_sq {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hlog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) volume) :
    diffVarentropy f = (∫ x, f x * Real.log (f x) ^ 2) - shannonDiffEntropy f ^ 2 := by
  have hf_am : AEMeasurable f volume := hf.integrable.aestronglyMeasurable.aemeasurable
  rw [diffVarentropy_def,
    variance_densityMeasure_eq_integral_sub_sq (ψ := fun x ↦ -Real.log (f x)) hf hf_am.log.neg
      (by simpa using hlog2),
    shannonDiffEntropy_def]
  simp [mul_neg, integral_neg]
/-- Set-integral second-moment formula for `diffVarentropy f` on support `S`. -/
theorem diffVarentropy_eq_setIntegral_sub_sq {f : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S)
    (hlog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) volume) :
    diffVarentropy f = (∫ x in S, f x * Real.log (f x) ^ 2) - shannonDiffEntropy f ^ 2 := by
  rw [diffVarentropy_eq_integral_sub_sq hf.isProbabilityDensity hlog2,
    setIntegral_mul_of_isSupportedPDF hf]
/-- Half-line integral second-moment formula for `diffVarentropy f` when supported on `(0, +∞)`. -/
theorem diffVarentropy_eq_integral_Ioi_sub_sq {f : ℝ → ℝ} (hf : IsSupportedPDF f (Set.Ioi 0))
    (hlog2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) volume) :
    diffVarentropy f =
      (∫ x in Set.Ioi 0, f x * Real.log (f x) ^ 2) - shannonDiffEntropy f ^ 2 :=
  diffVarentropy_eq_setIntegral_sub_sq hf hlog2

/-- Varinaccuracy `VarI(f; g) = Var[-log g; densityMeasure f]`, the dispersion index of Kerridge
inaccuracy of `f` and `g`. -/
def varInaccuracy (f g : ℝ → ℝ) : ℝ := Var[fun x ↦ -Real.log (g x); densityMeasure f]
/-- Definitional unfolding of `varInaccuracy`. -/
theorem varInaccuracy_def (f g : ℝ → ℝ) :
    varInaccuracy f g = Var[fun x ↦ -Real.log (g x); densityMeasure f] := by rfl
/-- Nonnegativity of `varInaccuracy`. -/
@[simp] theorem varInaccuracy_nonneg (f g : ℝ → ℝ) : 0 ≤ varInaccuracy f g := variance_nonneg _ _
/-- Sign-invariance identity `varInaccuracy f g = Var[log g; densityMeasure f]`. -/
theorem varInaccuracy_eq_variance_log (f g : ℝ → ℝ) :
    varInaccuracy f g = Var[fun x ↦ Real.log (g x); densityMeasure f] := variance_fun_neg
/-- Varinaccuracy of a density with itself reduces to differential varentropy `diffVarentropy`. -/
@[simp, grind =] theorem varInaccuracy_self (f : ℝ → ℝ) : varInaccuracy f f = diffVarentropy f := by
  rfl
/-- Congruence of `varInaccuracy` under `volume`-a.e. equality of `f` and `volume.restrict S`-a.e.
equality of `g` when `IsSupportedPDF f₁ S`. -/
theorem varInaccuracy_congr_ae {f₁ f₂ g₁ g₂ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f₁ S) (hf_eq : f₁ =ᵐ[volume] f₂)
    (hg_eq : g₁ =ᵐ[volume.restrict S] g₂) :
    varInaccuracy f₁ g₁ = varInaccuracy f₂ g₂ := by
  rw [varInaccuracy_def, varInaccuracy_def, ← densityMeasure_congr_ae hf_eq]
  refine variance_congr ?_
  filter_upwards [hf.densityMeasure_absolutelyContinuous_restrict.ae_le hg_eq] with x hx; rw [hx]
/-- Random-variable bridge: if `X` has law `densityMeasure f` and `g` is a.e. measurable, then
`Var[-log g(X); P] = varInaccuracy f g`. -/
theorem variance_neg_log_comp_eq_varInaccuracy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f g : ℝ → ℝ} (hg : AEMeasurable g volume)
    (hX : HasLaw X (densityMeasure f) P) :
    Var[fun ω ↦ -Real.log (g (X ω)); P] = varInaccuracy f g :=
  variance_comp_eq_variance_densityMeasure (ψ := fun x ↦ -Real.log (g x)) hg.log.neg hX
/-- If `X` and `Y` have laws `densityMeasure f` and `densityMeasure g` for supported PDFs `f, g`
on `S` and are identically distributed (`P₁.map X = P₂.map Y`), then varinaccuracy reduces to
differential varentropy. -/
theorem varInaccuracy_eq_diffVarentropy_of_map_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P₁) (hY : HasLaw Y (densityMeasure g) P₂)
    (hmap : P₁.map X = P₂.map Y) :
    varInaccuracy f g = diffVarentropy f := by
  have hdm : densityMeasure f = densityMeasure g := hX.map_eq.symm.trans (hmap.trans hY.map_eq)
  have hfg : f =ᵐ[volume] g :=
    (densityMeasure_eq_iff_ae_eq hf.aemeasurable hg.aemeasurable
      (ae_of_all _ hf.isProbabilityDensity.nonneg)
      (ae_of_all _ hg.isProbabilityDensity.nonneg)).mp hdm
  rw [varInaccuracy_congr_ae hf EventuallyEq.rfl (ae_restrict_of_ae hfg.symm), varInaccuracy_self]
/-- Integral second-moment formula `varInaccuracy f g = ∫ f * (log g)^2 - inaccuracy f g ^ 2` for
a probability density `f` and a.e. measurable `g` with integrable `f * (log g)^2`. -/
theorem varInaccuracy_eq_integral_sub_sq {f g : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hg : AEMeasurable g volume) (hlog2 : Integrable (fun x ↦ f x * Real.log (g x) ^ 2) volume) :
    varInaccuracy f g = (∫ x, f x * Real.log (g x) ^ 2) - inaccuracy f g ^ 2 := by
  rw [varInaccuracy_def,
    variance_densityMeasure_eq_integral_sub_sq (ψ := fun x ↦ -Real.log (g x)) hf hg.log.neg
      (by simpa using hlog2),
    inaccuracy_def]
  simp [mul_neg, integral_neg]
/-- Set-integral second-moment formula for `varInaccuracy f g` over common support `S`. -/
theorem varInaccuracy_eq_setIntegral_sub_sq {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hlog2 : Integrable (fun x ↦ f x * Real.log (g x) ^ 2) volume) :
    varInaccuracy f g = (∫ x in S, f x * Real.log (g x) ^ 2) - inaccuracy f g ^ 2 := by
  rw [varInaccuracy_eq_integral_sub_sq hf.isProbabilityDensity hg.aemeasurable hlog2,
    setIntegral_mul_of_isSupportedPDF hf]
/-- Half-line integral second-moment formula for `varInaccuracy f g` when supported on `(0, +∞)`. -/
theorem varInaccuracy_eq_integral_Ioi_sub_sq {f g : ℝ → ℝ}
    (hf : IsSupportedPDF f (Set.Ioi 0)) (hg : IsSupportedPDF g (Set.Ioi 0))
    (hlog2 : Integrable (fun x ↦ f x * Real.log (g x) ^ 2) volume) :
    varInaccuracy f g = (∫ x in Set.Ioi 0, f x * Real.log (g x) ^ 2) - inaccuracy f g ^ 2 :=
  varInaccuracy_eq_setIntegral_sub_sq hf hg hlog2

/-- Kullback–Leibler dispersion index `VarK(f : g) = Var[log (f / g); densityMeasure f]` of
probability densities `f` and `g` on `ℝ`. -/
def klDispersion (f g : ℝ → ℝ) : ℝ := Var[fun x ↦ Real.log (f x / g x); densityMeasure f]
/-- Definitional unfolding of `klDispersion`. -/
theorem klDispersion_def (f g : ℝ → ℝ) :
    klDispersion f g = Var[fun x ↦ Real.log (f x / g x); densityMeasure f] := by rfl
/-- Nonnegativity of `klDispersion`. -/
@[simp] theorem klDispersion_nonneg (f g : ℝ → ℝ) : 0 ≤ klDispersion f g := variance_nonneg _ _
/-- The Kullback–Leibler dispersion index of any density with itself vanishes. -/
@[simp, grind =] theorem klDispersion_self (f : ℝ → ℝ) : klDispersion f f = 0 := by
  rw [klDispersion_def]
  have hzero : (fun x : ℝ ↦ Real.log (f x / f x)) = 0 := funext fun x ↦ by
    by_cases hx : f x = 0 <;> simp [hx]
  rw [hzero, variance_zero]
/-- Congruence of `klDispersion` under `volume`-a.e. equality of `f` and `volume.restrict S`-a.e.
equality of `g` when `IsSupportedPDF f₁ S`. -/
theorem klDispersion_congr_ae {f₁ f₂ g₁ g₂ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f₁ S) (hf_eq : f₁ =ᵐ[volume] f₂)
    (hg_eq : g₁ =ᵐ[volume.restrict S] g₂) :
    klDispersion f₁ g₁ = klDispersion f₂ g₂ := by
  rw [klDispersion_def, klDispersion_def, ← densityMeasure_congr_ae hf_eq]
  refine variance_congr ?_
  filter_upwards [(densityMeasure_absolutelyContinuous f₁).ae_le hf_eq,
    hf.densityMeasure_absolutelyContinuous_restrict.ae_le hg_eq] with x hfx hgx
  rw [hfx, hgx]
/-- Random-variable bridge: if `X` has law `densityMeasure f` for a.e. measurable `f` and `g`, then
`Var[log (f(X) / g(X)); P] = klDispersion f g`. -/
theorem variance_log_div_comp_eq_klDispersion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f g : ℝ → ℝ} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hX : HasLaw X (densityMeasure f) P) :
    Var[fun ω ↦ Real.log (f (X ω) / g (X ω)); P] = klDispersion f g :=
  variance_comp_eq_variance_densityMeasure (ψ := fun x ↦ Real.log (f x / g x))
    (hf.div hg).log hX
/-- Log-likelihood ratio bridge: for supported PDFs `f, g` on `S`, `klDispersion f g` equals
`Var[llr (densityMeasure f) (densityMeasure g); densityMeasure f]`. -/
theorem klDispersion_eq_variance_llr {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S) :
    klDispersion f g = Var[llr (densityMeasure f) (densityMeasure g); densityMeasure f] := by
  rw [klDispersion_def]; exact variance_congr (llr_densityMeasure_ae_eq hf hg).symm
/-- Almost-everywhere log-quotient splitting `log (f x / g x) = log (f x) - log (g x)` under
`densityMeasure f` for supported PDFs `f` and `g` on common support `S`. -/
theorem log_div_ae_eq_sub_densityMeasure {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S) :
    (fun x ↦ Real.log (f x / g x)) =ᵐ[densityMeasure f]
      fun x ↦ Real.log (f x) - Real.log (g x) := by
  filter_upwards [hf.ae_pos_of_common_support hf, hf.ae_pos_of_common_support hg] with x hfx hgx
  exact Real.log_div hfx.ne' hgx.ne'
/-- Integral second-moment formula `klDispersion f g = ∫ f * (log (f / g))^2 - klDensity f g ^ 2`
for a probability density `f` and a.e. measurable `g` with integrable `f * (log (f / g))^2`. -/
theorem klDispersion_eq_integral_sub_sq {f g : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hg : AEMeasurable g volume)
    (hlog2 : Integrable (fun x ↦ f x * Real.log (f x / g x) ^ 2) volume) :
    klDispersion f g = (∫ x, f x * Real.log (f x / g x) ^ 2) - klDensity f g ^ 2 := by
  have hf_am : AEMeasurable f volume := hf.integrable.aestronglyMeasurable.aemeasurable
  rw [klDispersion_def,
    variance_densityMeasure_eq_integral_sub_sq (ψ := fun x ↦ Real.log (f x / g x)) hf
      (hf_am.div hg).log hlog2,
    klDensity_def]
/-- Set-integral second-moment formula for `klDispersion f g` over common support `S`. -/
theorem klDispersion_eq_setIntegral_sub_sq {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hlog2 : Integrable (fun x ↦ f x * Real.log (f x / g x) ^ 2) volume) :
    klDispersion f g = (∫ x in S, f x * Real.log (f x / g x) ^ 2) - klDensity f g ^ 2 := by
  rw [klDispersion_eq_integral_sub_sq hf.isProbabilityDensity hg.aemeasurable hlog2,
    setIntegral_mul_of_isSupportedPDF hf]
/-- Half-line integral second-moment formula for `klDispersion f g` when supported on `(0, +∞)`. -/
theorem klDispersion_eq_integral_Ioi_sub_sq {f g : ℝ → ℝ}
    (hf : IsSupportedPDF f (Set.Ioi 0)) (hg : IsSupportedPDF g (Set.Ioi 0))
    (hlog2 : Integrable (fun x ↦ f x * Real.log (f x / g x) ^ 2) volume) :
    klDispersion f g =
      (∫ x in Set.Ioi 0, f x * Real.log (f x / g x) ^ 2) - klDensity f g ^ 2 :=
  klDispersion_eq_setIntegral_sub_sq hf hg hlog2

end Papers.arxiv_2106_12292
