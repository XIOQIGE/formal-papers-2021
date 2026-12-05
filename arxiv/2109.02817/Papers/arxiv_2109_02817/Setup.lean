module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, "Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data", arXiv:2109.02817, https://arxiv.org/abs/2109.02817. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.ExtremeValue.MaxStability
public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Cure-Model Setup, Sample Observables, and Finite-Sample Building Blocks

This module formalizes the i.i.d. right-censoring cure model, sample observables around the
largest uncensored survival time, sample properties (Cases (a)–(d)), and exact finite-sample
building blocks for Ross Maller, Sidney Resnick, and Soudabeh Shemehsavar, *Exact and Asymptotic
Tests for Sufficient Followup in Censored Survival Data* (`arXiv:2109.02817`).

## Main declarations

- `Papers.«arxiv-2109.02817».IsNonnegContinuousProb`: atomless probability measure
  supported on `[0, ∞)` (instantiated on `expMeasure` and `uniformMeasure`).
- `Papers.«arxiv-2109.02817».improperCdf`, `improperSurvival`, `obsCdf`, `obsSurvival`:
  improper susceptible distribution $F^* = pF$, survival tail $\overline{F}^*$, and observed
  lifetime distribution $H$ with $\overline{H} = \overline{F}^* \overline{G}$.
- `Papers.«arxiv-2109.02817».bernoulliBool`, `indivMeasure`, `sampleMeasure`,
  `obsMeasure`, `obsPairMeasure`, `latentLifetime`, `obsTime`, `obsUncensored`: canonical i.i.d.
  cure-model sample space using `WithTop ℝ` lifetimes (with `⊤` for cured/immune individuals).
- `Papers.«arxiv-2109.02817».sampleMaxTime`, `sampleMaxUncensored`, `sampleDelta`,
  `numUncensored`, `numCensoredLt`, `numCensoredGt`, `numCensored`, `followupCount`,
  `followupStat`: $M(n), M_u(n), \Delta_n, N_u(n), N_c^<(n), N_c^>(n), N_c(n)$, and $Q_n$, plus
  Section 3 sample identities.
- `Papers.«arxiv-2109.02817».piA`, `piB`, `pcGt`, `rhoA`, `rhoB`, `jFun`,
  `jointMaxDensityWeight`, `jointMaxLawMeasure`, `denomFn`: kernel functions and bivariate joint
  law measure $P_n(\mathrm{d}t, \mathrm{d}x)$ for the finite-sample distribution.

## Source correspondence

- `\label{ssD}`, `\label{FandF0}`: cure model and right endpoints $\tau_F, \tau_G, \tau_H$.
- `\label{ssF}`, `\label{qn2}`, `\label{dQ}`, `\label{koc}`: sample observables and Cases (a)–(d).
- `\label{piA}`, `\label{piB}`, `\label{pctx}`, `\label{rhodef}`, `\label{dtdx}`: conditioning
  probabilities and $P_n(\mathrm{d}t, \mathrm{d}x)$.

## Formalization notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_02817

/-! ### 1. Nonnegative Atomless Probability Laws and Cure-Model Distributions -/

/-- Atomless Borel probability measure on `ℝ` supported on `[0, ∞)` (`μ (-∞, 0) = 0`). -/
class IsNonnegContinuousProb (μ : Measure ℝ) : Prop
    extends IsProbabilityMeasure μ, NullSingletonClass μ where
  /-- Zero probability mass below `0`. -/
  measure_Iio_zero : μ (Set.Iio 0) = 0

/-- Characterization of `IsNonnegContinuousProb μ`. -/
@[simp, grind =]
theorem isNonnegContinuousProb_iff {μ : Measure ℝ} :
    IsNonnegContinuousProb μ ↔
      IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ (Set.Iio 0) = 0 :=
  ⟨fun h ↦ ⟨h.toIsProbabilityMeasure, h.toNullSingletonClass, h.measure_Iio_zero⟩,
    fun ⟨hp, hn, h0⟩ ↦ @IsNonnegContinuousProb.mk μ hp hn h0⟩

section NonnegContinuousProps

/-- Under `IsNonnegContinuousProb μ`, `μ {0} = 0` and hence `μ (Set.Iic 0) = 0`. -/
theorem measure_Iic_zero (μ : Measure ℝ) [IsNonnegContinuousProb μ] : μ (Set.Iic 0) = 0 := by
  have hunion : Set.Iio (0 : ℝ) ∪ {0} = Set.Iic 0 := Set.Iio_union_right
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) {0} :=
    Set.disjoint_singleton_right.mpr (lt_irrefl 0)
  rw [← hunion, measure_union hdisj (measurableSet_singleton 0),
    IsNonnegContinuousProb.measure_Iio_zero, measure_singleton, add_zero]

/-- Under `IsNonnegContinuousProb μ`, `cdf μ t = 0` for all `t ≤ 0`. -/
theorem cdf_eq_zero_of_nonpos (μ : Measure ℝ) [IsNonnegContinuousProb μ] {t : ℝ} (ht : t ≤ 0) :
    cdf μ t = 0 := by
  rw [cdf_eq_real, measureReal_def,
    measure_mono_null (Set.Iic_subset_Iic.mpr ht) (measure_Iic_zero μ), ENNReal.toReal_zero]

/-- Under `IsNonnegContinuousProb μ`, `cdf μ 0 = 0`. -/
theorem cdf_zero_eq (μ : Measure ℝ) [IsNonnegContinuousProb μ] : cdf μ 0 = 0 :=
  cdf_eq_zero_of_nonpos μ le_rfl

/-- Under `IsNonnegContinuousProb μ`, `survivalFun μ t = 1` for all `t ≤ 0`. -/
theorem survivalFun_eq_one_of_nonpos (μ : Measure ℝ) [IsNonnegContinuousProb μ]
    {t : ℝ} (ht : t ≤ 0) : survivalFun μ t = 1 := by
  rw [survivalFun_def, cdf_eq_zero_of_nonpos μ ht, sub_zero]

/-- Under `IsNonnegContinuousProb μ`, `survivalFun μ 0 = 1`. -/
theorem survivalFun_zero_eq (μ : Measure ℝ) [IsNonnegContinuousProb μ] :
    survivalFun μ 0 = 1 :=
  survivalFun_eq_one_of_nonpos μ le_rfl

/-- Under `IsNonnegContinuousProb μ`, `μ.real (Set.Ici t) = survivalFun μ t` for all `t`. -/
theorem measureReal_Ici_eq_survivalFun (μ : Measure ℝ) [IsNonnegContinuousProb μ] (t : ℝ) :
    μ.real (Set.Ici t) = survivalFun μ t := by
  have hsing := measureReal_singleton_eq_sub_survivalFun μ t
  rw [measureReal_def, measure_singleton, ENNReal.toReal_zero] at hsing
  linarith

/-- Under `IsNonnegContinuousProb μ`, `0 < rightEndpoint μ`. -/
theorem zero_lt_rightEndpoint (μ : Measure ℝ) [IsNonnegContinuousProb μ] :
    (0 : EReal) < rightEndpoint μ := by
  change ((0 : ℝ) : EReal) < rightEndpoint μ
  rw [coe_lt_rightEndpoint_iff, cdf_zero_eq]
  exact zero_lt_one

/-- For any `r > 0`, `expMeasure r` satisfies `IsNonnegContinuousProb`. -/
theorem isNonnegContinuousProb_expMeasure {r : ℝ} (hr : 0 < r) :
    IsNonnegContinuousProb (ProbabilityTheory.expMeasure r) where
  toIsProbabilityMeasure := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  toNullSingletonClass := TauCeti.Probability.nullSingletonClass_expMeasure r
  measure_Iio_zero := by
    have hle : Set.Iio (0 : ℝ) ⊆ {x : ℝ | ¬ (0 < x)} := fun x hx ↦ not_lt.mpr (le_of_lt hx)
    exact measure_mono_null hle (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure r))

/-- For `0 ≤ a < b`, `uniformMeasure a b` satisfies `IsNonnegContinuousProb`. -/
theorem isNonnegContinuousProb_uniformMeasure {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsNonnegContinuousProb (TauCeti.Probability.uniformMeasure a b) :=
  { toIsProbabilityMeasure := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
    toNullSingletonClass := by
      rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
      infer_instance
    measure_Iio_zero := by
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hemp : Set.Iio (0 : ℝ) ∩ Set.Ioc a b = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hx hax _
        linarith
      rw [hemp, measure_empty, mul_zero] }

end NonnegContinuousProps

section CureModelCdfs

/-- Improper subdistribution function $F^*(t) = p F(t)$ for susceptible proportion $p \in (0, 1]$.
-/
def improperCdf (μF : Measure ℝ) (p t : ℝ) : ℝ := p * cdf μF t

/-- Definitional unfolding of `improperCdf`. -/
theorem improperCdf_def (μF : Measure ℝ) (p t : ℝ) :
    improperCdf μF p t = p * cdf μF t := rfl

/-- Improper survival function $\overline{F}^*(t) = 1 - p F(t)$. -/
def improperSurvival (μF : Measure ℝ) (p t : ℝ) : ℝ := 1 - improperCdf μF p t

/-- Definitional unfolding of `improperSurvival`. -/
theorem improperSurvival_def (μF : Measure ℝ) (p t : ℝ) :
    improperSurvival μF p t = 1 - improperCdf μF p t := rfl

/-- Observed survival tail $\overline{H}(t) = \overline{F}^*(t) \overline{G}(t)$. -/
def obsSurvival (μF μG : Measure ℝ) (p t : ℝ) : ℝ :=
  improperSurvival μF p t * survivalFun μG t

/-- Definitional unfolding of `obsSurvival`. -/
theorem obsSurvival_def (μF μG : Measure ℝ) (p t : ℝ) :
    obsSurvival μF μG p t = improperSurvival μF p t * survivalFun μG t := rfl

/-- Observed lifetime distribution function $H(t) = 1 - \overline{F}^*(t) \overline{G}(t)$. -/
def obsCdf (μF μG : Measure ℝ) (p t : ℝ) : ℝ := 1 - obsSurvival μF μG p t

/-- Definitional unfolding of `obsCdf`. -/
theorem obsCdf_def (μF μG : Measure ℝ) (p t : ℝ) :
    obsCdf μF μG p t = 1 - obsSurvival μF μG p t := rfl

@[simp]
theorem improperCdf_one (μF : Measure ℝ) (t : ℝ) : improperCdf μF 1 t = cdf μF t := by
  simp [improperCdf_def]

@[simp]
theorem improperSurvival_one (μF : Measure ℝ) (t : ℝ) :
    improperSurvival μF 1 t = survivalFun μF t := by
  simp [improperSurvival_def, survivalFun_def]

theorem improperCdf_nonneg {μF : Measure ℝ} {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    0 ≤ improperCdf μF p t :=
  mul_nonneg hp (cdf_nonneg μF t)

theorem improperCdf_le {μF : Measure ℝ} {p : ℝ} (hp : p ≤ 1) (t : ℝ) :
    improperCdf μF p t ≤ 1 := by
  rw [improperCdf_def]
  rcases le_or_gt p 0 with hp0 | hp0
  · exact (mul_nonpos_of_nonpos_of_nonneg hp0 (cdf_nonneg μF t)).trans zero_le_one
  · exact (mul_le_of_le_one_right hp0.le (cdf_le_one μF t)).trans hp

theorem improperSurvival_nonneg {μF : Measure ℝ} {p : ℝ} (hp : p ≤ 1) (t : ℝ) :
    0 ≤ improperSurvival μF p t :=
  sub_nonneg.mpr (improperCdf_le hp t)

theorem improperSurvival_le_one {μF : Measure ℝ} {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    improperSurvival μF p t ≤ 1 :=
  sub_le_self 1 (improperCdf_nonneg hp t)

theorem improperSurvival_eq_add {μF : Measure ℝ} (p t : ℝ) :
    improperSurvival μF p t = 1 - p + p * survivalFun μF t := by
  rw [improperSurvival_def, improperCdf_def, survivalFun_def]
  ring

theorem monotone_improperCdf (μF : Measure ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Monotone (improperCdf μF p) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left (monotone_cdf μF h) hp

theorem antitone_improperSurvival (μF : Measure ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Antitone (improperSurvival μF p) :=
  fun _ _ h ↦ sub_le_sub_left (monotone_improperCdf μF hp h) 1

theorem antitone_obsSurvival (μF μG : Measure ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Antitone (obsSurvival μF μG p) :=
  fun _ _ h ↦ mul_le_mul (antitone_improperSurvival μF hp0 h) (antitone_survivalFun μG h)
    (survivalFun_nonneg μG _) (improperSurvival_nonneg hp1 _)

theorem monotone_obsCdf (μF μG : Measure ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Monotone (obsCdf μF μG p) :=
  fun _ _ h ↦ sub_le_sub_left (antitone_obsSurvival μF μG hp0 hp1 h) 1

theorem obsSurvival_nonneg (μF μG : Measure ℝ) {p : ℝ} (hp1 : p ≤ 1) (t : ℝ) :
    0 ≤ obsSurvival μF μG p t :=
  mul_nonneg (improperSurvival_nonneg hp1 t) (survivalFun_nonneg μG t)

theorem obsSurvival_le_one (μF μG : Measure ℝ) {p : ℝ} (hp0 : 0 ≤ p) (t : ℝ) :
    obsSurvival μF μG p t ≤ 1 :=
  (mul_le_of_le_one_left (survivalFun_nonneg μG t) (improperSurvival_le_one hp0 t)).trans
    (survivalFun_le_one μG t)

theorem obsCdf_nonneg (μF μG : Measure ℝ) {p : ℝ} (hp0 : 0 ≤ p) (t : ℝ) :
    0 ≤ obsCdf μF μG p t :=
  sub_nonneg.mpr (obsSurvival_le_one μF μG hp0 t)

theorem obsCdf_le_one (μF μG : Measure ℝ) {p : ℝ} (hp1 : p ≤ 1) (t : ℝ) :
    obsCdf μF μG p t ≤ 1 :=
  sub_le_self 1 (obsSurvival_nonneg μF μG hp1 t)

theorem obsCdf_eq_zero_of_nonpos (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG] (p : ℝ) {t : ℝ} (ht : t ≤ 0) :
    obsCdf μF μG p t = 0 := by
  simp [obsCdf_def, obsSurvival_def, improperSurvival_def, improperCdf_def,
    cdf_eq_zero_of_nonpos μF ht, survivalFun_eq_one_of_nonpos μG ht]

@[simp]
theorem obsCdf_zero (μF μG : Measure ℝ) [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    (p : ℝ) : obsCdf μF μG p 0 = 0 :=
  obsCdf_eq_zero_of_nonpos μF μG p le_rfl

theorem continuous_improperSurvival (μF : Measure ℝ) [IsProbabilityMeasure μF]
    [NullSingletonClass μF] (p : ℝ) : Continuous (improperSurvival μF p) :=
  continuous_const.sub (continuous_const.mul (Measure.continuous_cdf_of_noAtoms μF))

theorem continuous_obsCdf (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [NullSingletonClass μF]
    [IsProbabilityMeasure μG] [NullSingletonClass μG] (p : ℝ) :
    Continuous (obsCdf μF μG p) :=
  continuous_const.sub
    ((continuous_improperSurvival μF p).mul (continuous_survivalFun_of_noAtoms μG))

end CureModelCdfs

/-! ### 2. Canonical Cure-Model Probability Space (`WithTop ℝ` Lifetimes) -/

section CanonicalSampleSpace

/-- Bernoulli probability measure on `Bool` assigning probability `p` to `true` and `1 - p` to
`false` (for `p ∈ [0, 1]`). -/
def bernoulliBool (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- Definitional unfolding of `bernoulliBool`. -/
theorem bernoulliBool_def (p : ℝ) :
    bernoulliBool p = ENNReal.ofReal p • Measure.dirac true +
      ENNReal.ofReal (1 - p) • Measure.dirac false := rfl

@[simp]
theorem bernoulliBool_singleton_true (p : ℝ) :
    bernoulliBool p {true} = ENNReal.ofReal p := by
  simp [bernoulliBool_def]

@[simp]
theorem bernoulliBool_singleton_false (p : ℝ) :
    bernoulliBool p {false} = ENNReal.ofReal (1 - p) := by
  simp [bernoulliBool_def]

theorem isProbabilityMeasure_bernoulliBool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBool p) := by
  refine ⟨?_⟩
  rw [bernoulliBool_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

@[simp]
theorem bernoulliBool_one : bernoulliBool 1 = Measure.dirac true := by
  simp [bernoulliBool_def]

/-- Latent survival time $T_i^* \in \mathrm{WithTop}\,\mathbb{R}$: finite $S_i$ for susceptibles
(`b = true`) and $\infty$ (`⊤`) for immune/cured individuals (`b = false`). -/
def latentLifetime (s : ℝ) (b : Bool) : WithTop ℝ :=
  if b then (s : WithTop ℝ) else ⊤

/-- Definitional unfolding of `latentLifetime`. -/
theorem latentLifetime_def (s : ℝ) (b : Bool) :
    latentLifetime s b = if b then (s : WithTop ℝ) else ⊤ := rfl

/-- Observed survival time $T_i = T_i^* \wedge U_i$ in `ℝ`. -/
def obsTime (tstar : WithTop ℝ) (u : ℝ) : ℝ :=
  match tstar with
  | ⊤ => u
  | (s : ℝ) => min s u

/-- Definitional unfolding of `obsTime`. -/
theorem obsTime_def (tstar : WithTop ℝ) (u : ℝ) :
    obsTime tstar u = match tstar with | ⊤ => u | (s : ℝ) => min s u := rfl

@[simp]
theorem obsTime_coe (s u : ℝ) : obsTime (s : WithTop ℝ) u = min s u := rfl

@[simp]
theorem obsTime_top (u : ℝ) : obsTime ⊤ u = u := rfl

@[simp]
theorem obsTime_latentLifetime (s : ℝ) (b : Bool) (u : ℝ) :
    obsTime (latentLifetime s b) u = if b then min s u else u := by
  cases b <;> rfl

/-- Uncensored event indicator $C_i = \mathbf{1}(T_i^* \le U_i)$ (`false` when $T_i^* = \infty$).
-/
def obsUncensored (tstar : WithTop ℝ) (u : ℝ) : Bool :=
  decide (tstar ≤ (u : WithTop ℝ))

/-- Definitional unfolding of `obsUncensored`. -/
theorem obsUncensored_def (tstar : WithTop ℝ) (u : ℝ) :
    obsUncensored tstar u = decide (tstar ≤ (u : WithTop ℝ)) := rfl

@[simp]
theorem obsUncensored_coe (s u : ℝ) : obsUncensored (s : WithTop ℝ) u = decide (s ≤ u) := by
  simp [obsUncensored_def]

@[simp]
theorem obsUncensored_top (u : ℝ) : obsUncensored ⊤ u = false := by
  simp [obsUncensored_def]

@[simp]
theorem obsUncensored_latentLifetime (s : ℝ) (b : Bool) (u : ℝ) :
    obsUncensored (latentLifetime s b) u = (b && decide (s ≤ u)) := by
  cases b <;> simp [latentLifetime_def]

/-- Observed `(T_i, C_i)` pair produced from a single latent coordinate `((s, b), u)`. -/
def obsPair (ω : (ℝ × Bool) × ℝ) : ℝ × Bool :=
  (obsTime (latentLifetime ω.1.1 ω.1.2) ω.2, obsUncensored (latentLifetime ω.1.1 ω.1.2) ω.2)

/-- Definitional unfolding of `obsPair`. -/
theorem obsPair_def (ω : (ℝ × Bool) × ℝ) :
    obsPair ω =
      (obsTime (latentLifetime ω.1.1 ω.1.2) ω.2, obsUncensored (latentLifetime ω.1.1 ω.1.2) ω.2) :=
  rfl

@[fun_prop]
theorem measurable_obsPair : Measurable obsPair := by
  have h1 : Measurable fun ω : (ℝ × Bool) × ℝ ↦ (obsPair ω).1 := by
    have heq : (fun ω : (ℝ × Bool) × ℝ ↦ (obsPair ω).1) =
        fun ω ↦ if ω.1.2 = true then min ω.1.1 ω.2 else ω.2 := by
      ext ω; simp [obsPair_def]
    rw [heq]
    exact Measurable.ite ((measurable_snd.comp measurable_fst) (measurableSet_singleton true))
      ((measurable_fst.comp measurable_fst).min measurable_snd) measurable_snd
  have h2 : Measurable fun ω : (ℝ × Bool) × ℝ ↦ (obsPair ω).2 := by
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · have hpre : (fun ω : (ℝ × Bool) × ℝ ↦ (obsPair ω).2) ⁻¹' {false} =
          {ω : (ℝ × Bool) × ℝ | ω.1.2 = false} ∪
            ({ω : (ℝ × Bool) × ℝ | ω.1.2 = true} ∩ {ω | ω.2 < ω.1.1}) := by
        ext ω; cases hb : ω.1.2 <;> simp [obsPair_def, hb, not_le]
      rw [hpre]
      exact ((measurable_snd.comp measurable_fst) (measurableSet_singleton false)).union
        (((measurable_snd.comp measurable_fst) (measurableSet_singleton true)).inter
          (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)))
    · have hpre : (fun ω : (ℝ × Bool) × ℝ ↦ (obsPair ω).2) ⁻¹' {true} =
          {ω : (ℝ × Bool) × ℝ | ω.1.2 = true} ∩ {ω | ω.1.1 ≤ ω.2} := by
        ext ω; cases hb : ω.1.2 <;> simp [obsPair_def, hb]
      rw [hpre]
      exact ((measurable_snd.comp measurable_fst) (measurableSet_singleton true)).inter
        (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd)
  exact h1.prodMk h2

/-- Single-individual canonical measure `(μF × Bernoulli(p)) × μG` on `(ℝ × Bool) × ℝ`. -/
def indivMeasure (μF μG : Measure ℝ) (p : ℝ) : Measure ((ℝ × Bool) × ℝ) :=
  (μF.prod (bernoulliBool p)).prod μG

/-- Definitional unfolding of `indivMeasure`. -/
theorem indivMeasure_def (μF μG : Measure ℝ) (p : ℝ) :
    indivMeasure μF μG p = (μF.prod (bernoulliBool p)).prod μG := rfl

theorem isProbabilityMeasure_indivMeasure (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (indivMeasure μF μG p) := by
  let _ := isProbabilityMeasure_bernoulliBool hp0 hp1
  rw [indivMeasure_def]
  infer_instance

/-- Canonical `n`-fold i.i.d. product measure for the cure-model censoring sample. -/
def sampleMeasure (n : ℕ) (μF μG : Measure ℝ) (p : ℝ) : Measure (Fin n → (ℝ × Bool) × ℝ) :=
  Measure.pi fun _ : Fin n ↦ indivMeasure μF μG p

/-- Definitional unfolding of `sampleMeasure`. -/
theorem sampleMeasure_def (n : ℕ) (μF μG : Measure ℝ) (p : ℝ) :
    sampleMeasure n μF μG p = Measure.pi fun _ : Fin n ↦ indivMeasure μF μG p := rfl

theorem isProbabilityMeasure_sampleMeasure (n : ℕ) (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (sampleMeasure n μF μG p) := by
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  rw [sampleMeasure_def]
  infer_instance

/-- Law $H$ of the observed lifetime $T_1 = T_1^* \wedge U_1$ on `ℝ`. -/
def obsMeasure (μF μG : Measure ℝ) (p : ℝ) : Measure ℝ :=
  (indivMeasure μF μG p).map (fun ω ↦ (obsPair ω).1)

/-- Definitional unfolding of `obsMeasure`. -/
theorem obsMeasure_def (μF μG : Measure ℝ) (p : ℝ) :
    obsMeasure μF μG p = (indivMeasure μF μG p).map (fun ω ↦ (obsPair ω).1) := rfl

/-- Observable pushforward law of `(T_1, C_1)` on `ℝ × Bool`. -/
def obsPairMeasure (μF μG : Measure ℝ) (p : ℝ) : Measure (ℝ × Bool) :=
  (indivMeasure μF μG p).map obsPair

/-- Definitional unfolding of `obsPairMeasure`. -/
theorem obsPairMeasure_def (μF μG : Measure ℝ) (p : ℝ) :
    obsPairMeasure μF μG p = (indivMeasure μF μG p).map obsPair := rfl

theorem isProbabilityMeasure_obsMeasure (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (obsMeasure μF μG p) := by
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  rw [obsMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.comp measurable_obsPair).aemeasurable).mpr inferInstance

theorem isProbabilityMeasure_obsPairMeasure (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (obsPairMeasure μF μG p) := by
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  rw [obsPairMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_obsPair.aemeasurable).mpr inferInstance

/-- Survival function of `obsMeasure μF μG p` equals `obsSurvival μF μG p = F̄^* Ḡ`. -/
theorem survivalFun_obsMeasure (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    survivalFun (obsMeasure μF μG p) t = obsSurvival μF μG p t := by
  let _ := isProbabilityMeasure_bernoulliBool hp0 hp1
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  let _ := isProbabilityMeasure_obsMeasure μF μG hp0 hp1
  have hfst : Measurable (fun ω : (ℝ × Bool) × ℝ ↦ (obsPair ω).1) :=
    measurable_fst.comp measurable_obsPair
  rw [survivalFun_eq_measureReal_Ioi, obsMeasure_def,
    map_measureReal_apply hfst measurableSet_Ioi, measureReal_def, indivMeasure_def]
  have hpre : (fun ω : (ℝ × Bool) × ℝ ↦ (obsPair ω).1) ⁻¹' Set.Ioi t =
      (Set.univ ×ˢ {false} ∪ Set.Ioi t ×ˢ {true}) ×ˢ Set.Ioi t := by
    ext ⟨⟨s, b⟩, u⟩
    cases b <;> simp [obsPair_def, lt_min_iff]
  have hdisj : Disjoint (Set.univ ×ˢ ({false} : Set Bool)) (Set.Ioi t ×ˢ {true}) :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ by
      simp only [Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      have := h1.2.symm.trans h2.2
      contradiction
  have htop1 : μF Set.univ * bernoulliBool p {false} ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have htop2 : μF (Set.Ioi t) * bernoulliBool p {true} ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [hpre, Measure.prod_prod,
    measure_union hdisj (measurableSet_Ioi.prod (measurableSet_singleton true)),
    Measure.prod_prod, Measure.prod_prod,
    ENNReal.toReal_mul, ENNReal.toReal_add htop1 htop2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, measure_univ,
    bernoulliBool_singleton_false p, bernoulliBool_singleton_true p, ENNReal.toReal_one, one_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0,
    ← measureReal_def, ← measureReal_def, ← survivalFun_eq_measureReal_Ioi,
    ← survivalFun_eq_measureReal_Ioi, obsSurvival_def, improperSurvival_eq_add]
  ring

/-- Cumulative distribution function of `obsMeasure μF μG p` equals `obsCdf μF μG p = H`. -/
theorem cdf_obsMeasure (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    cdf (obsMeasure μF μG p) t = obsCdf μF μG p t := by
  rw [obsCdf_def, ← survivalFun_obsMeasure μF μG hp0 hp1 t, survivalFun_def, sub_sub_cancel]

/-- `obsMeasure μF μG p` satisfies `IsNonnegContinuousProb` when `μF, μG` do. -/
theorem isNonnegContinuousProb_obsMeasure (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsNonnegContinuousProb (obsMeasure μF μG p) := by
  let _ := isProbabilityMeasure_obsMeasure μF μG hp0 hp1
  have hcdf_cont : Continuous (cdf (obsMeasure μF μG p)) := by
    have heq : (cdf (obsMeasure μF μG p) : ℝ → ℝ) = obsCdf μF μG p :=
      funext (cdf_obsMeasure μF μG hp0 hp1)
    rw [heq]
    exact continuous_obsCdf μF μG p
  have hnull : NullSingletonClass (obsMeasure μF μG p) :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff _ x).mp hcdf_cont.continuousAt⟩
  have hIic : (obsMeasure μF μG p) (Set.Iic 0) = 0 := by
    rw [← measureReal_eq_zero_iff, ← cdf_eq_real, cdf_obsMeasure μF μG hp0 hp1, obsCdf_zero]
  exact
    { toIsProbabilityMeasure := inferInstance
      toNullSingletonClass := hnull
      measure_Iio_zero := measure_mono_null Set.Iio_subset_Iic_self hIic }

/-- Right endpoint $\tau_H = \tau_G$ whenever $0 \le p < 1$. -/
theorem rightEndpoint_obsMeasure_of_lt_one (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    rightEndpoint (obsMeasure μF μG p) = rightEndpoint μG := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt fun z hz ↦ ?_
    rcases eq_or_ne z ⊥ with rfl | hbot
    · exact bot_lt_rightEndpoint μG
    · lift z to ℝ using ⟨(hz.trans_le le_top).ne, hbot⟩ with x
      rw [coe_lt_rightEndpoint_iff] at hz ⊢
      rw [cdf_obsMeasure μF μG hp0 hp1.le, obsCdf_def, obsSurvival_def, sub_lt_self_iff] at hz
      have hG : 0 < survivalFun μG x :=
        pos_of_mul_pos_right hz (improperSurvival_nonneg hp1.le x)
      exact survivalFun_pos_iff_cdf_lt_one.mp hG
  · refine le_of_forall_lt fun z hz ↦ ?_
    rcases eq_or_ne z ⊥ with rfl | hbot
    · exact bot_lt_rightEndpoint (obsMeasure μF μG p)
    · lift z to ℝ using ⟨(hz.trans_le le_top).ne, hbot⟩ with x
      rw [coe_lt_rightEndpoint_iff] at hz ⊢
      rw [cdf_obsMeasure μF μG hp0 hp1.le, obsCdf_def, obsSurvival_def, sub_lt_self_iff]
      exact mul_pos (sub_pos.mpr (by
        rw [improperCdf_def]
        exact lt_of_le_of_lt (mul_le_of_le_one_right hp0 (cdf_le_one μF x)) hp1))
        (survivalFun_pos_iff_cdf_lt_one.mpr hz)

/-- Right endpoint $\tau_H = \min(\tau_F, \tau_G)$ when $p = 1$. -/
theorem rightEndpoint_obsMeasure_one (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] :
    rightEndpoint (obsMeasure μF μG 1) = min (rightEndpoint μF) (rightEndpoint μG) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · refine le_of_forall_lt fun z hz ↦ ?_
      rcases eq_or_ne z ⊥ with rfl | hbot
      · exact bot_lt_rightEndpoint μF
      · lift z to ℝ using ⟨(hz.trans_le le_top).ne, hbot⟩ with x
        rw [coe_lt_rightEndpoint_iff] at hz ⊢
        rw [cdf_obsMeasure μF μG zero_le_one le_rfl, obsCdf_def, obsSurvival_def,
          improperSurvival_one, sub_lt_self_iff] at hz
        exact survivalFun_pos_iff_cdf_lt_one.mp
          (pos_of_mul_pos_left hz (survivalFun_nonneg μG x))
    · refine le_of_forall_lt fun z hz ↦ ?_
      rcases eq_or_ne z ⊥ with rfl | hbot
      · exact bot_lt_rightEndpoint μG
      · lift z to ℝ using ⟨(hz.trans_le le_top).ne, hbot⟩ with x
        rw [coe_lt_rightEndpoint_iff] at hz ⊢
        rw [cdf_obsMeasure μF μG zero_le_one le_rfl, obsCdf_def, obsSurvival_def,
          improperSurvival_one, sub_lt_self_iff] at hz
        exact survivalFun_pos_iff_cdf_lt_one.mp
          (pos_of_mul_pos_right hz (survivalFun_nonneg μF x))
  · refine le_of_forall_lt fun z hz ↦ ?_
    rcases eq_or_ne z ⊥ with rfl | hbot
    · exact bot_lt_rightEndpoint (obsMeasure μF μG 1)
    · lift z to ℝ using ⟨(hz.trans_le le_top).ne, hbot⟩ with x
      have hzF := (coe_lt_rightEndpoint_iff μF).mp (lt_of_lt_of_le hz (min_le_left _ _))
      have hzG := (coe_lt_rightEndpoint_iff μG).mp (lt_of_lt_of_le hz (min_le_right _ _))
      rw [coe_lt_rightEndpoint_iff, cdf_obsMeasure μF μG zero_le_one le_rfl, obsCdf_def,
        obsSurvival_def, improperSurvival_one, sub_lt_self_iff]
      exact mul_pos (survivalFun_pos_iff_cdf_lt_one.mpr hzF)
        (survivalFun_pos_iff_cdf_lt_one.mpr hzG)

/-- Right endpoint $\tau_H = \tau_G$ whenever $\tau_G < \tau_F$ (even when $p = 1$). -/
theorem rightEndpoint_obsMeasure_of_lt {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hGF : rightEndpoint μG < rightEndpoint μF) :
    rightEndpoint (obsMeasure μF μG p) = rightEndpoint μG := by
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · rw [rightEndpoint_obsMeasure_one, min_eq_right hGF.le]
  · exact rightEndpoint_obsMeasure_of_lt_one μF μG hp0 hlt

/-- Finite real right endpoint $\tau_H^{\mathbb{R}}$: equals `0` when $\tau_H = \infty$ and
`r` when $\tau_H = (r : \mathrm{EReal})$. -/
def realRightEndpoint (μ : Measure ℝ) : ℝ := (rightEndpoint μ).toReal

/-- Definitional unfolding of `realRightEndpoint`. -/
theorem realRightEndpoint_def (μ : Measure ℝ) :
    realRightEndpoint μ = (rightEndpoint μ).toReal := rfl

theorem realRightEndpoint_eq_of_eq_coe {μ : Measure ℝ} {r : ℝ}
    (hr : rightEndpoint μ = (r : EReal)) : realRightEndpoint μ = r := by
  simp [realRightEndpoint_def, hr]

theorem cdf_realRightEndpoint {μ : Measure ℝ} (hfin : rightEndpoint μ ≠ ⊤) :
    cdf μ (realRightEndpoint μ) = 1 := by
  lift rightEndpoint μ to ℝ using ⟨hfin, (bot_lt_rightEndpoint μ).ne'⟩ with r hr
  rw [realRightEndpoint_def, ← hr, EReal.toReal_coe]
  exact (rightEndpoint_le_coe_iff μ).mp hr.symm.le

theorem realRightEndpoint_pos (μ : Measure ℝ) [IsNonnegContinuousProb μ]
    (hfin : rightEndpoint μ ≠ ⊤) : 0 < realRightEndpoint μ := by
  have hpos := zero_lt_rightEndpoint μ
  lift rightEndpoint μ to ℝ using ⟨hfin, (bot_lt_rightEndpoint μ).ne'⟩ with r hr
  have hrpos : ((0 : ℝ) : EReal) < (r : EReal) := hr ▸ hpos
  rw [EReal.coe_lt_coe_iff] at hrpos
  simpa [realRightEndpoint_def, ← hr] using hrpos

theorem obsCdf_realRightEndpoint {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hfin : rightEndpoint (obsMeasure μF μG p) ≠ ⊤) :
    obsCdf μF μG p (realRightEndpoint (obsMeasure μF μG p)) = 1 := by
  rw [← cdf_obsMeasure μF μG hp0 hp1]
  exact cdf_realRightEndpoint hfin

end CanonicalSampleSpace

/-! ### 3. Sample Observables and Section 3 Properties (Cases (a)–(d)) -/

section SampleObservables

variable {n : ℕ}

/-- Observed survival time $T_i$ on the `n`-sample space `Fin n → (ℝ × Bool) × ℝ`. -/
def sampleTime (ω : Fin n → (ℝ × Bool) × ℝ) (i : Fin n) : ℝ :=
  (obsPair (ω i)).1

/-- Uncensored indicator $C_i \in \mathrm{Bool}$ (`true` iff $T_i^* \le U_i$). -/
def sampleUncensored (ω : Fin n → (ℝ × Bool) × ℝ) (i : Fin n) : Bool :=
  (obsPair (ω i)).2

/-- Definitional unfolding of `sampleTime`. -/
theorem sampleTime_def (ω : Fin n → (ℝ × Bool) × ℝ) (i : Fin n) :
    sampleTime ω i = (obsPair (ω i)).1 := rfl

/-- Definitional unfolding of `sampleUncensored`. -/
theorem sampleUncensored_def (ω : Fin n → (ℝ × Bool) × ℝ) (i : Fin n) :
    sampleUncensored ω i = (obsPair (ω i)).2 := rfl

@[fun_prop]
theorem measurable_sampleTime (i : Fin n) : Measurable (fun ω ↦ sampleTime ω i) :=
  measurable_fst.comp (measurable_obsPair.comp (measurable_pi_apply i))

@[fun_prop]
theorem measurable_sampleUncensored (i : Fin n) : Measurable (fun ω ↦ sampleUncensored ω i) :=
  measurable_snd.comp (measurable_obsPair.comp (measurable_pi_apply i))

/-- Largest observed survival time $M(n) = \max_{1 \le i \le n} T_i$ (and `0` when `n = 0`). -/
def sampleMaxTime (ω : Fin n → (ℝ × Bool) × ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (sampleTime ω)
  else 0

/-- Definitional unfolding of `sampleMaxTime`. -/
theorem sampleMaxTime_def (ω : Fin n → (ℝ × Bool) × ℝ) :
    sampleMaxTime ω =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h (sampleTime ω)
      else 0 := rfl

theorem sampleMaxTime_eq_sup' [NeZero n] (ω : Fin n → (ℝ × Bool) × ℝ) :
    sampleMaxTime ω = Finset.univ.sup' Finset.univ_nonempty (sampleTime ω) := by
  simp [sampleMaxTime_def, Finset.univ_nonempty]

/-- Set of uncensored sample indices $\{i : C_i = 1\}$. -/
def uncensoredFinset (ω : Fin n → (ℝ × Bool) × ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ sampleUncensored ω i = true

/-- Total number $N_u(n)$ of uncensored observations in the sample. -/
def numUncensored (ω : Fin n → (ℝ × Bool) × ℝ) : ℕ :=
  (uncensoredFinset ω).card

/-- Largest observed uncensored survival time $M_u(n)$, set to `0` when $N_u(n) = 0$. -/
def sampleMaxUncensored (ω : Fin n → (ℝ × Bool) × ℝ) : ℝ :=
  if h : (uncensoredFinset ω).Nonempty then
    (uncensoredFinset ω).sup' h (sampleTime ω)
  else 0

/-- Threshold $\Delta_n = 2 M_u(n) - M(n)$ appearing in the definition of $Q_n$. -/
def sampleDelta (ω : Fin n → (ℝ × Bool) × ℝ) : ℝ :=
  2 * sampleMaxUncensored ω - sampleMaxTime ω

/-- Number $N_c^<(n)$ of censored observations strictly below $M_u(n)$. -/
def numCensoredLt (ω : Fin n → (ℝ × Bool) × ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦
    sampleUncensored ω i = false ∧ sampleTime ω i < sampleMaxUncensored ω).card

/-- Number $N_c^>(n)$ of censored observations strictly exceeding $M_u(n)$ (note that when
$N_u(n) = 0$ and all $T_i > 0$, $N_c^>(n) = n$). -/
def numCensoredGt (ω : Fin n → (ℝ × Bool) × ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦
    sampleUncensored ω i = false ∧ sampleMaxUncensored ω < sampleTime ω i).card

/-- Total number $N_c(n)$ of censored observations in the sample. -/
def numCensored (ω : Fin n → (ℝ × Bool) × ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ sampleUncensored ω i = false).card

/-- Followup count $n Q_n = \#\{\text{uncensored } i : T_i \in [\Delta_n, M_u(n))\}$. -/
def followupCount (ω : Fin n → (ℝ × Bool) × ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦
    sampleUncensored ω i = true ∧
      sampleDelta ω ≤ sampleTime ω i ∧ sampleTime ω i < sampleMaxUncensored ω).card

/-- Sufficient follow-up test statistic $Q_n = n^{-1} \cdot \mathrm{followupCount}$. -/
def followupStat (ω : Fin n → (ℝ × Bool) × ℝ) : ℝ :=
  (followupCount ω : ℝ) / n

theorem uncensoredFinset_def (ω : Fin n → (ℝ × Bool) × ℝ) :
    uncensoredFinset ω = Finset.univ.filter fun i ↦ sampleUncensored ω i = true := rfl

theorem numUncensored_def (ω : Fin n → (ℝ × Bool) × ℝ) :
    numUncensored ω = (uncensoredFinset ω).card := rfl

theorem sampleMaxUncensored_def (ω : Fin n → (ℝ × Bool) × ℝ) :
    sampleMaxUncensored ω =
      if h : (uncensoredFinset ω).Nonempty then
        (uncensoredFinset ω).sup' h (sampleTime ω)
      else 0 := rfl

theorem sampleDelta_def (ω : Fin n → (ℝ × Bool) × ℝ) :
    sampleDelta ω = 2 * sampleMaxUncensored ω - sampleMaxTime ω := rfl

theorem numCensoredLt_def (ω : Fin n → (ℝ × Bool) × ℝ) :
    numCensoredLt ω = (Finset.univ.filter fun i ↦
      sampleUncensored ω i = false ∧ sampleTime ω i < sampleMaxUncensored ω).card := rfl

theorem numCensoredGt_def (ω : Fin n → (ℝ × Bool) × ℝ) :
    numCensoredGt ω = (Finset.univ.filter fun i ↦
      sampleUncensored ω i = false ∧ sampleMaxUncensored ω < sampleTime ω i).card := rfl

theorem numCensored_def (ω : Fin n → (ℝ × Bool) × ℝ) :
    numCensored ω = (Finset.univ.filter fun i ↦ sampleUncensored ω i = false).card := rfl

theorem followupCount_def (ω : Fin n → (ℝ × Bool) × ℝ) :
    followupCount ω = (Finset.univ.filter fun i ↦
      sampleUncensored ω i = true ∧
        sampleDelta ω ≤ sampleTime ω i ∧ sampleTime ω i < sampleMaxUncensored ω).card := rfl

theorem followupStat_def (ω : Fin n → (ℝ × Bool) × ℝ) :
    followupStat ω = (followupCount ω : ℝ) / n := rfl

private lemma measurable_finset_card_filter {α : Type*} [Fintype α]
    (p : α → (Fin n → (ℝ × Bool) × ℝ) → Prop) [∀ a ω, Decidable (p a ω)]
    (hp : ∀ a, MeasurableSet {ω | p a ω}) :
    Measurable fun ω ↦ (Finset.univ.filter fun a ↦ p a ω).card := by
  have hsum : (fun ω ↦ (Finset.univ.filter fun a ↦ p a ω).card) =
      fun ω ↦ ∑ a : α, if p a ω then (1 : ℕ) else 0 := by
    ext ω
    rw [Finset.card_filter]
  rw [hsum]
  exact Finset.measurable_sum _ fun a _ ↦ Measurable.ite (hp a) measurable_const measurable_const

@[fun_prop]
theorem measurable_sampleMaxTime : Measurable (@sampleMaxTime n) := by
  by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
  · have hfun : (@sampleMaxTime n) = Finset.univ.sup' hn (fun i ω ↦ sampleTime ω i) := by
      ext ω
      rw [sampleMaxTime_def, dite_eq_left hn, Finset.sup'_apply]
    rw [hfun]
    exact Finset.measurable_sup' hn fun i _ ↦ measurable_sampleTime i
  · have hfun : (@sampleMaxTime n) = fun _ ↦ 0 := by
      ext ω
      rw [sampleMaxTime_def, dite_eq_right hn]
    rw [hfun]
    exact measurable_const

@[fun_prop]
theorem measurable_sampleMaxUncensored : Measurable (@sampleMaxUncensored n) := by
  classical
  have hset (S : Finset (Fin n)) :
      MeasurableSet {ω : Fin n → (ℝ × Bool) × ℝ | S = uncensoredFinset ω} := by
    have heq : {ω : Fin n → (ℝ × Bool) × ℝ | S = uncensoredFinset ω} =
        ⋂ i : Fin n,
          if i ∈ S then {ω | sampleUncensored ω i = true}
          else {ω | sampleUncensored ω i = false} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, uncensoredFinset_def,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
      · by_cases hi : i ∈ S
        · simp [hi, (h i).mp hi]
        · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq]
          exact Bool.eq_false_iff.mpr (mt (h i).mpr hi)
      · have hti := h i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at hti
          exact ⟨fun _ ↦ hti, fun _ ↦ hi⟩
        · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at hti
          exact ⟨fun hmem ↦ (hi hmem).elim, fun htrue ↦ by simp [hti] at htrue⟩
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    split_ifs
    · exact (measurable_sampleUncensored i) (measurableSet_singleton true)
    · exact (measurable_sampleUncensored i) (measurableSet_singleton false)
  have hsum : (@sampleMaxUncensored n) =
      fun ω ↦ ∑ S : Finset (Fin n),
        if S = uncensoredFinset ω then
          if hS : S.Nonempty then S.sup' hS (sampleTime ω) else 0
        else 0 := by
    ext ω
    rw [Finset.sum_eq_single (uncensoredFinset ω)
      (fun S _ hne ↦ ite_eq_right hne)
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim), ite_eq_left rfl]
    rfl
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun S _ ↦ ?_
  refine Measurable.ite (hset S) ?_ measurable_const
  by_cases hS : S.Nonempty
  · rw [show (fun ω ↦ if h : S.Nonempty then S.sup' h (sampleTime ω) else 0) =
        S.sup' hS (fun i ω ↦ sampleTime ω i) from funext fun ω ↦ by
          rw [dite_eq_left hS, Finset.sup'_apply]]
    exact Finset.measurable_sup' hS fun i _ ↦ measurable_sampleTime i
  · rw [show (fun ω ↦ if h : S.Nonempty then S.sup' h (sampleTime ω) else 0) =
        fun _ ↦ 0 from funext fun ω ↦ dite_eq_right hS]
    exact measurable_const

@[fun_prop]
theorem measurable_sampleDelta : Measurable (@sampleDelta n) :=
  (measurable_const.mul measurable_sampleMaxUncensored).sub measurable_sampleMaxTime

@[fun_prop]
theorem measurable_numUncensored : Measurable (@numUncensored n) := by
  classical
  have heq : (@numUncensored n) =
      fun ω ↦ (Finset.univ.filter fun i ↦ sampleUncensored ω i = true).card := rfl
  rw [heq]
  exact measurable_finset_card_filter (fun i ω ↦ sampleUncensored ω i = true) fun i ↦
    (measurable_sampleUncensored i) (measurableSet_singleton true)

@[fun_prop]
theorem measurable_numCensoredLt : Measurable (@numCensoredLt n) := by
  classical
  have heq : (@numCensoredLt n) =
      fun ω ↦ (Finset.univ.filter fun i ↦
        sampleUncensored ω i = false ∧ sampleTime ω i < sampleMaxUncensored ω).card := rfl
  rw [heq]
  exact measurable_finset_card_filter
    (fun i ω ↦ sampleUncensored ω i = false ∧ sampleTime ω i < sampleMaxUncensored ω) fun i ↦
      ((measurable_sampleUncensored i) (measurableSet_singleton false)).inter
        (measurableSet_lt (measurable_sampleTime i) measurable_sampleMaxUncensored)

@[fun_prop]
theorem measurable_numCensoredGt : Measurable (@numCensoredGt n) := by
  classical
  have heq : (@numCensoredGt n) =
      fun ω ↦ (Finset.univ.filter fun i ↦
        sampleUncensored ω i = false ∧ sampleMaxUncensored ω < sampleTime ω i).card := rfl
  rw [heq]
  exact measurable_finset_card_filter
    (fun i ω ↦ sampleUncensored ω i = false ∧ sampleMaxUncensored ω < sampleTime ω i) fun i ↦
      ((measurable_sampleUncensored i) (measurableSet_singleton false)).inter
        (measurableSet_lt measurable_sampleMaxUncensored (measurable_sampleTime i))

@[fun_prop]
theorem measurable_numCensored : Measurable (@numCensored n) := by
  classical
  have heq : (@numCensored n) =
      fun ω ↦ (Finset.univ.filter fun i ↦ sampleUncensored ω i = false).card := rfl
  rw [heq]
  exact measurable_finset_card_filter (fun i ω ↦ sampleUncensored ω i = false) fun i ↦
    (measurable_sampleUncensored i) (measurableSet_singleton false)

@[fun_prop]
theorem measurable_followupCount : Measurable (@followupCount n) := by
  classical
  have heq : (@followupCount n) =
      fun ω ↦ (Finset.univ.filter fun i ↦ sampleUncensored ω i = true ∧
        sampleDelta ω ≤ sampleTime ω i ∧ sampleTime ω i < sampleMaxUncensored ω).card := rfl
  rw [heq]
  exact measurable_finset_card_filter
    (fun i ω ↦ sampleUncensored ω i = true ∧
      sampleDelta ω ≤ sampleTime ω i ∧ sampleTime ω i < sampleMaxUncensored ω)
    fun i ↦ ((measurable_sampleUncensored i) (measurableSet_singleton true)).inter
      ((measurableSet_le measurable_sampleDelta (measurable_sampleTime i)).inter
        (measurableSet_lt (measurable_sampleTime i) measurable_sampleMaxUncensored))

@[fun_prop]
theorem measurable_followupStat : Measurable (@followupStat n) :=
  ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp measurable_followupCount).div_const
    (n : ℝ)

/-- Every individual survival time `T_i` is nonnegative when all coordinates satisfy `0 ≤ s_i, u_i`.
-/
theorem sampleTime_nonneg_of_nonneg (ω : Fin n → (ℝ × Bool) × ℝ)
    (hω : ∀ i, 0 ≤ (ω i).1.1 ∧ 0 ≤ (ω i).2) (i : Fin n) : 0 ≤ sampleTime ω i := by
  rw [sampleTime_def, obsPair_def]
  dsimp only
  rw [obsTime_latentLifetime]
  split_ifs
  · exact le_min (hω i).1 (hω i).2
  · exact (hω i).2

/-- Largest uncensored survival time never exceeds largest survival time when observations are
nonnegative. -/
theorem sampleMaxUncensored_le_sampleMaxTime [NeZero n] (ω : Fin n → (ℝ × Bool) × ℝ)
    (hnn : ∀ i, 0 ≤ sampleTime ω i) : sampleMaxUncensored ω ≤ sampleMaxTime ω := by
  rw [sampleMaxUncensored_def, sampleMaxTime_eq_sup']
  split_ifs with hne
  · exact Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' (sampleTime ω) (Finset.mem_univ i)
  · obtain ⟨i₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty)
    exact (hnn i₀).trans (Finset.le_sup' (sampleTime ω) (Finset.mem_univ i₀))

/-- Always $\Delta_n \le M_u(n)$ for nonnegative observations. -/
theorem sampleDelta_le_sampleMaxUncensored [NeZero n] (ω : Fin n → (ℝ × Bool) × ℝ)
    (hnn : ∀ i, 0 ≤ sampleTime ω i) : sampleDelta ω ≤ sampleMaxUncensored ω := by
  rw [sampleDelta_def]
  linarith [sampleMaxUncensored_le_sampleMaxTime ω hnn]

/-- $N_u(n) + N_c(n) = n$. -/
theorem numUncensored_add_numCensored (ω : Fin n → (ℝ × Bool) × ℝ) :
    numUncensored ω + numCensored ω = n := by
  rw [numUncensored_def, uncensoredFinset_def, numCensored_def]
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ sampleUncensored ω i = true)
      (Finset.univ.filter fun i ↦ sampleUncensored ω i = false) :=
    Finset.disjoint_filter.mpr fun _ _ ht hf ↦ by simp [ht] at hf
  have hunion : (Finset.univ.filter fun i ↦ sampleUncensored ω i = true) ∪
      (Finset.univ.filter fun i ↦ sampleUncensored ω i = false) = Finset.univ := by
    ext i
    cases hb : sampleUncensored ω i <;> simp [hb]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Section 3 Case (d): when $N_u(n) = 0$ (all observations censored), $M_u(n) = 0$ and $Q_n = 0$.
-/
theorem sampleMaxUncensored_eq_zero_of_numUncensored_eq_zero {ω : Fin n → (ℝ × Bool) × ℝ}
    (h0 : numUncensored ω = 0) : sampleMaxUncensored ω = 0 := by
  rw [numUncensored_def, Finset.card_eq_zero] at h0
  rw [sampleMaxUncensored_def, h0]
  exact dite_eq_right Finset.not_nonempty_empty

/-- Section 3 Case (d): when $N_u(n) = 0$, $n Q_n = 0$ and $Q_n = 0$. -/
theorem followupCount_eq_zero_of_numUncensored_eq_zero {ω : Fin n → (ℝ × Bool) × ℝ}
    (h0 : numUncensored ω = 0) : followupCount ω = 0 := by
  rw [numUncensored_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
  rw [followupCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [Finset.mem_filter] at hi
  exact h0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2.1⟩)

theorem followupStat_eq_zero_of_numUncensored_eq_zero {ω : Fin n → (ℝ × Bool) × ℝ}
    (h0 : numUncensored ω = 0) : followupStat ω = 0 := by
  rw [followupStat_def, followupCount_eq_zero_of_numUncensored_eq_zero h0, Nat.cast_zero, zero_div]

/-- Section 3 Case (c): when $N_c^>(n) = 0$ and $N_u(n) > 0$, $M_u(n) = M(n)$. -/
theorem sampleMaxUncensored_eq_sampleMaxTime_of_numCensoredGt_eq_zero [NeZero n]
    {ω : Fin n → (ℝ × Bool) × ℝ} (hu : 0 < numUncensored ω) (hgt : numCensoredGt ω = 0) :
    sampleMaxUncensored ω = sampleMaxTime ω := by
  rw [numUncensored_def, Finset.card_pos] at hu
  rw [numCensoredGt_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hgt
  refine le_antisymm ?_ ?_
  · rw [sampleMaxUncensored_def, dite_eq_left hu, sampleMaxTime_eq_sup']
    exact Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' (sampleTime ω) (Finset.mem_univ i)
  · rw [sampleMaxTime_eq_sup']
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    cases hc : sampleUncensored ω i
    · by_contra! hlt
      exact hgt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc, hlt⟩)
    · rw [sampleMaxUncensored_def, dite_eq_left hu]
      exact Finset.le_sup' (sampleTime ω) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)

/-- Section 3 Case (c): whenever $M_u(n) = M(n)$ (e.g. $N_c^>(n) = 0$ and $N_u(n) > 0$),
$\Delta_n = M_u(n)$ and $Q_n = 0$. -/
theorem followupCount_eq_zero_of_sampleMaxUncensored_eq {ω : Fin n → (ℝ × Bool) × ℝ}
    (heq : sampleMaxUncensored ω = sampleMaxTime ω) : followupCount ω = 0 := by
  rw [followupCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [Finset.mem_filter] at hi
  have hdelta : sampleDelta ω = sampleMaxUncensored ω := by
    rw [sampleDelta_def, heq]; ring
  linarith [hi.2.2.1, hi.2.2.2]

theorem followupStat_eq_zero_of_sampleMaxUncensored_eq {ω : Fin n → (ℝ × Bool) × ℝ}
    (heq : sampleMaxUncensored ω = sampleMaxTime ω) : followupStat ω = 0 := by
  rw [followupStat_def, followupCount_eq_zero_of_sampleMaxUncensored_eq heq, Nat.cast_zero,
    zero_div]

/-- Section 3 Case (a): when $0 < M_u(n) \le \tfrac{1}{2} M(n)$ (equivalently $\Delta_n \le 0$ and
$N_u(n) > 0$), provided uncensored times are nonnegative and distinct below $M_u(n)$,
`followupCount ω = numUncensored ω - 1` (when distinctness holds, in particular almost surely under
continuous distributions). -/
theorem followupCount_eq_numUncensored_sub_one_of_delta_nonpos {ω : Fin n → (ℝ × Bool) × ℝ}
    (hnn : ∀ i ∈ uncensoredFinset ω, 0 ≤ sampleTime ω i)
    (hinj : ∀ i ∈ uncensoredFinset ω, ∀ j ∈ uncensoredFinset ω,
      sampleTime ω i = sampleTime ω j → i = j)
    (hne : (uncensoredFinset ω).Nonempty)
    (hdelta : sampleDelta ω ≤ 0) :
    followupCount ω = numUncensored ω - 1 := by
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ :=
    Finset.exists_mem_eq_sup' hne (sampleTime ω)
  have hMu : sampleMaxUncensored ω = sampleTime ω i₀ := by
    rw [sampleMaxUncensored_def, dite_eq_left hne, hi₀_eq]
  have hsub : (Finset.univ.filter fun i ↦
      sampleUncensored ω i = true ∧
        sampleDelta ω ≤ sampleTime ω i ∧ sampleTime ω i < sampleMaxUncensored ω) =
      (uncensoredFinset ω).erase i₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      uncensoredFinset_def]
    refine ⟨fun ⟨hci, _, hlt⟩ ↦ ⟨fun heq ↦ by subst heq; exact hlt.ne hMu.symm, hci⟩, ?_⟩
    rintro ⟨hne_i, hci⟩
    have hi_mem : i ∈ uncensoredFinset ω := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
    have hle : sampleTime ω i ≤ sampleMaxUncensored ω := by
      rw [sampleMaxUncensored_def, dite_eq_left hne]
      exact Finset.le_sup' (sampleTime ω) hi_mem
    have hlt : sampleTime ω i < sampleMaxUncensored ω :=
      lt_of_le_of_ne hle fun heq ↦ hne_i (hinj i hi_mem i₀ hi₀_mem (heq.trans hMu))
    exact ⟨hci, hdelta.trans (hnn i hi_mem), hlt⟩
  rw [followupCount_def, hsub, Finset.card_erase_of_mem hi₀_mem, numUncensored_def]

/-- Characterization of the Case (a)/(b) boundary: `2 * sampleMaxUncensored ω ≤ sampleMaxTime ω` iff
`sampleDelta ω ≤ 0`. -/
theorem sampleDelta_nonpos_iff (ω : Fin n → (ℝ × Bool) × ℝ) :
    sampleDelta ω ≤ 0 ↔ 2 * sampleMaxUncensored ω ≤ sampleMaxTime ω := by
  rw [sampleDelta_def, sub_nonpos]

/-- `0 < sampleDelta ω` iff `(1 / 2) * sampleMaxTime ω < sampleMaxUncensored ω`. -/
theorem sampleDelta_pos_iff (ω : Fin n → (ℝ × Bool) × ℝ) :
    0 < sampleDelta ω ↔ (1 / 2 : ℝ) * sampleMaxTime ω < sampleMaxUncensored ω := by
  rw [sampleDelta_def, sub_pos]
  constructor <;> intro h <;> linarith

/-- Always $N_c^<(n) + N_c^>(n) = N_c(n)$ when no censored time ties with $M_u(n)$. -/
theorem numCensoredLt_add_numCensoredGt {ω : Fin n → (ℝ × Bool) × ℝ}
    (hnotie : ∀ i, sampleUncensored ω i = false → sampleTime ω i ≠ sampleMaxUncensored ω) :
    numCensoredLt ω + numCensoredGt ω = numCensored ω := by
  rw [numCensoredLt_def, numCensoredGt_def, numCensored_def]
  have hdisj : Disjoint
      (Finset.univ.filter fun i ↦
        sampleUncensored ω i = false ∧ sampleTime ω i < sampleMaxUncensored ω)
      (Finset.univ.filter fun i ↦
        sampleUncensored ω i = false ∧ sampleMaxUncensored ω < sampleTime ω i) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2.asymm h2.2
  have hunion :
      (Finset.univ.filter fun i ↦
        sampleUncensored ω i = false ∧ sampleTime ω i < sampleMaxUncensored ω) ∪
      (Finset.univ.filter fun i ↦
        sampleUncensored ω i = false ∧ sampleMaxUncensored ω < sampleTime ω i) =
      Finset.univ.filter fun i ↦ sampleUncensored ω i = false := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hc ↦ ?_⟩
    rcases lt_trichotomy (sampleTime ω i) (sampleMaxUncensored ω) with hlt | heq | hgt
    · exact Or.inl ⟨hc, hlt⟩
    · exact (hnotie i hc heq).elim
    · exact Or.inr ⟨hc, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Uncensored subdistribution measure of `A ×ˢ {true}` under independent censoring:
`obsPairMeasure μF μG p (A ×ˢ {true}) = p * ∫⁻ s in A, μG (Set.Ici s) ∂μF`. -/
theorem obsPairMeasure_prod_true (μF μG : Measure ℝ)
    [IsProbabilityMeasure μG] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A : Set ℝ} (hA : MeasurableSet A) :
    obsPairMeasure μF μG p (A ×ˢ {true}) =
      ENNReal.ofReal p * ∫⁻ s in A, μG (Set.Ici s) ∂μF := by
  classical
  let _ := isProbabilityMeasure_bernoulliBool hp0 hp1
  rw [obsPairMeasure_def,
    Measure.map_apply measurable_obsPair (hA.prod (measurableSet_singleton true)), indivMeasure_def]
  have hpre : obsPair ⁻¹' (A ×ˢ {true}) =
      (A ×ˢ ({true} : Set Bool)) ×ˢ Set.univ ∩
        {ω : (ℝ × Bool) × ℝ | ω.1.1 ≤ ω.2} := by
    ext ⟨⟨s, b⟩, u⟩
    cases b
    · simp [obsPair_def]
    · simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, obsPair_def,
        obsTime_latentLifetime, obsUncensored_latentLifetime, ↓reduceIte, Bool.true_and,
        decide_eq_true_eq, Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hmin, hsu⟩ ↦ ⟨by rwa [min_eq_left hsu] at hmin, hsu⟩,
        fun ⟨hsA, hsu⟩ ↦ ⟨by rwa [min_eq_left hsu], hsu⟩⟩
  have hmeas_set : MeasurableSet ((A ×ˢ ({true} : Set Bool)) ×ˢ Set.univ ∩
      {ω : (ℝ × Bool) × ℝ | ω.1.1 ≤ ω.2}) :=
    ((hA.prod (measurableSet_singleton true)).prod MeasurableSet.univ).inter
      (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd)
  rw [hpre, Measure.prod_apply hmeas_set]
  have hsec : ∀ sb : ℝ × Bool,
      μG (Prod.mk sb ⁻¹' ((A ×ˢ ({true} : Set Bool)) ×ˢ Set.univ ∩
        {ω : (ℝ × Bool) × ℝ | ω.1.1 ≤ ω.2})) =
      if sb ∈ A ×ˢ ({true} : Set Bool) then μG (Set.Ici sb.1) else 0 := by
    intro ⟨s, b⟩
    by_cases hmem : (s, b) ∈ A ×ˢ ({true} : Set Bool)
    · rw [ite_eq_left hmem]
      congr 1; ext u
      simp [hmem]
    · rw [ite_eq_right hmem]
      have hemp : Prod.mk (s, b) ⁻¹' ((A ×ˢ ({true} : Set Bool)) ×ˢ Set.univ ∩
          {ω : (ℝ × Bool) × ℝ | ω.1.1 ≤ ω.2}) = ∅ := by
        ext u; simp [hmem]
      rw [hemp, measure_empty]
  simp_rw [hsec]
  have hsplit : (fun sb : ℝ × Bool ↦
      if sb ∈ A ×ˢ ({true} : Set Bool) then μG (Set.Ici sb.1) else 0) =
      fun sb ↦ (A.indicator (fun s ↦ μG (Set.Ici s)) sb.1) *
        (({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ≥0∞)) sb.2) := by
    ext ⟨s, b⟩
    by_cases hs : s ∈ A <;> by_cases hb : b = true <;> simp [hs, hb]
  have hmeas_F : Measurable fun s : ℝ ↦ μG (Set.Ici s) :=
    (show Antitone (fun s : ℝ ↦ μG (Set.Ici s)) from fun _ _ h ↦
      measure_mono (Set.Ici_subset_Ici.mpr h)).measurable
  have hmeas_prod : Measurable fun sb : ℝ × Bool ↦
      A.indicator (fun s ↦ μG (Set.Ici s)) sb.1 *
        ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ≥0∞)) sb.2 :=
    (hmeas_F.indicator hA |>.comp measurable_fst).mul
      ((measurable_const.indicator (measurableSet_singleton true)).comp measurable_snd)
  rw [hsplit, lintegral_prod _ hmeas_prod.aemeasurable]
  have hinner (s : ℝ) :
      ∫⁻ b : Bool, A.indicator (fun x ↦ μG (Set.Ici x)) s *
          ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ≥0∞)) b ∂bernoulliBool p =
        ENNReal.ofReal p * A.indicator (fun x ↦ μG (Set.Ici x)) s := by
    rw [lintegral_const_mul _ (measurable_const.indicator (measurableSet_singleton true)),
      lintegral_indicator (measurableSet_singleton true), setLIntegral_const,
      bernoulliBool_singleton_true p, one_mul, mul_comm]
  simp_rw [hinner, lintegral_const_mul _ (hmeas_F.indicator hA), lintegral_indicator hA]

/-- Exact censored-event subdistribution under independent censoring:
`obsPairMeasure μF μG p (A ×ˢ {false}) = ∫⁻ u in A, ENNReal.ofReal (improperSurvival μF p u) ∂μG`
for atomless `μF` (and in general using `μF (Set.Ioi u)`). -/
theorem obsPairMeasure_prod_false (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A : Set ℝ} (hA : MeasurableSet A) :
    obsPairMeasure μF μG p (A ×ˢ {false}) =
      ∫⁻ u in A, ENNReal.ofReal (1 - p) + ENNReal.ofReal p * μF (Set.Ioi u) ∂μG := by
  classical
  let _ := isProbabilityMeasure_bernoulliBool hp0 hp1
  rw [obsPairMeasure_def, Measure.map_apply measurable_obsPair
      (hA.prod (measurableSet_singleton false)), indivMeasure_def]
  have hpre : obsPair ⁻¹' (A ×ˢ {false}) =
      ((Set.univ ×ˢ ({false} : Set Bool)) ×ˢ A) ∪
        {ω : (ℝ × Bool) × ℝ | ω.1.2 = true ∧ ω.2 ∈ A ∧ ω.2 < ω.1.1} := by
    ext ⟨⟨s, b⟩, u⟩
    cases b
    · simp [obsPair_def]
    · simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, obsPair_def,
        obsTime_latentLifetime, obsUncensored_latentLifetime, ↓reduceIte, Bool.true_and,
        decide_eq_false_iff_not, not_le, Set.mem_union, Set.mem_univ, Bool.true_eq_false,
        false_and, Set.mem_ofPred_eq, true_and, false_or]
      exact ⟨fun ⟨hu, hlt⟩ ↦ ⟨by rwa [min_eq_right hlt.le] at hu, hlt⟩,
        fun ⟨hu, hlt⟩ ↦ ⟨by rwa [min_eq_right hlt.le], hlt⟩⟩
  have hmeas2 :
      MeasurableSet {ω : (ℝ × Bool) × ℝ | ω.1.2 = true ∧ ω.2 ∈ A ∧ ω.2 < ω.1.1} := by
    have heq : {ω : (ℝ × Bool) × ℝ | ω.1.2 = true ∧ ω.2 ∈ A ∧ ω.2 < ω.1.1} =
        {ω : (ℝ × Bool) × ℝ | ω.1.2 = true} ∩
          ({ω : (ℝ × Bool) × ℝ | ω.2 ∈ A} ∩ {ω : (ℝ × Bool) × ℝ | ω.2 < ω.1.1}) := rfl
    rw [heq]
    have h1 : Measurable (fun ω : (ℝ × Bool) × ℝ ↦ ω.1.2) :=
      measurable_snd.comp measurable_fst
    have h2 : Measurable (fun ω : (ℝ × Bool) × ℝ ↦ ω.1.1) :=
      measurable_fst.comp measurable_fst
    exact (h1 (measurableSet_singleton true)).inter
      ((measurable_snd hA).inter (measurableSet_lt measurable_snd h2))
  have hdisj : Disjoint ((Set.univ ×ˢ ({false} : Set Bool)) ×ˢ A)
      {ω : (ℝ × Bool) × ℝ | ω.1.2 = true ∧ ω.2 ∈ A ∧ ω.2 < ω.1.1} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and,
        Set.mem_ofPred_eq] at h1 h2
      have := h1.1.symm.trans h2.1
      contradiction
  rw [hpre, measure_union hdisj hmeas2, Measure.prod_prod, Measure.prod_prod, measure_univ,
    bernoulliBool_singleton_false p, one_mul, Measure.prod_apply_symm hmeas2]
  have hsec2 (u : ℝ) :
      (μF.prod (bernoulliBool p))
          ((fun x ↦ (x, u)) ⁻¹' {ω : (ℝ × Bool) × ℝ | ω.1.2 = true ∧ ω.2 ∈ A ∧ ω.2 < ω.1.1}) =
        if u ∈ A then ENNReal.ofReal p * μF (Set.Ioi u) else 0 := by
    by_cases hu : u ∈ A
    · rw [ite_eq_left hu]
      have hset :
          (fun x ↦ (x, u)) ⁻¹' {ω : (ℝ × Bool) × ℝ | ω.1.2 = true ∧ ω.2 ∈ A ∧ ω.2 < ω.1.1} =
            Set.Ioi u ×ˢ {true} := by
        ext ⟨s, b⟩; simp [hu, and_comm]
      rw [hset, Measure.prod_prod, bernoulliBool_singleton_true p, mul_comm]
    · rw [ite_eq_right hu]
      have hemp :
          (fun x ↦ (x, u)) ⁻¹' {ω : (ℝ × Bool) × ℝ | ω.1.2 = true ∧ ω.2 ∈ A ∧ ω.2 < ω.1.1} =
            ∅ := by
        ext ⟨s, b⟩; simp [hu]
      rw [hemp, measure_empty]
  have hind : (fun u ↦ if u ∈ A then ENNReal.ofReal p * μF (Set.Ioi u) else 0) =
      A.indicator (fun u ↦ ENNReal.ofReal p * μF (Set.Ioi u)) := by
    funext u
    rw [Set.indicator_apply]
  rw [lintegral_congr hsec2, hind, lintegral_indicator hA,
    ← setLIntegral_const (μ := μG) A (ENNReal.ofReal (1 - p)),
    ← lintegral_add_left measurable_const]

/-- For `p ∈ [0, 1]`,
`ENNReal.ofReal (1 - p) + ENNReal.ofReal p * ENNReal.ofReal (survivalFun μF u)` equals
`ENNReal.ofReal (improperSurvival μF p u)`. -/
theorem ofReal_improperSurvival_eq (μF : Measure ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    ENNReal.ofReal (1 - p) + ENNReal.ofReal p * ENNReal.ofReal (survivalFun μF u) =
      ENNReal.ofReal (improperSurvival μF p u) := by
  rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1)
    (mul_nonneg hp0 (survivalFun_nonneg μF u)), improperSurvival_eq_add]

private lemma measureReal_Ici_eq_survivalFun_of_nullSingleton (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (s : ℝ) :
    μ.real (Set.Ici s) = survivalFun μ s := by
  have hsing := measureReal_singleton_eq_sub_survivalFun μ s
  rw [measureReal_def, measure_singleton, ENNReal.toReal_zero] at hsing
  linarith

/-- For any measurable set `A : Set ℝ`, the observed-pair marginal on `A × Bool` decomposes
into uncensored and censored `obsPairMeasure` integrals when `μF` is a probability measure and `μG`
is an atomless probability measure. -/
theorem obsMeasure_apply_eq_add_lintegral (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] [NullSingletonClass μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A : Set ℝ} (hA : MeasurableSet A) :
    obsMeasure μF μG p A =
      ENNReal.ofReal p * (∫⁻ y in A, ENNReal.ofReal (survivalFun μG y) ∂μF) +
        ∫⁻ z in A, ENNReal.ofReal (improperSurvival μF p z) ∂μG := by
  have hmap_fst : (obsPairMeasure μF μG p).map Prod.fst = obsMeasure μF μG p := by
    rw [obsPairMeasure_def, obsMeasure_def, Measure.map_map measurable_fst measurable_obsPair]
    rfl
  rw [← hmap_fst, Measure.map_apply measurable_fst hA]
  have hsplit : Prod.fst ⁻¹' A =
      (A ×ˢ ({true} : Set Bool)) ∪ (A ×ˢ ({false} : Set Bool)) := by
    ext ⟨t, c⟩; cases c <;> simp
  have hdisj : Disjoint (A ×ˢ ({true} : Set Bool)) (A ×ˢ ({false} : Set Bool)) :=
    Set.disjoint_left.mpr fun ⟨_, c⟩ h1 h2 ↦ absurd h1.2 (by simp at h2; simp [h2.2])
  rw [hsplit, measure_union hdisj (hA.prod (measurableSet_singleton false)),
    obsPairMeasure_prod_true μF μG hp0 hp1 hA,
    obsPairMeasure_prod_false μF μG hp0 hp1 hA]
  congr 1
  · congr 1
    refine setLIntegral_congr_fun hA fun s _ ↦ ?_
    rw [← measureReal_Ici_eq_survivalFun_of_nullSingleton μG s, ofReal_measureReal]
  · refine setLIntegral_congr_fun hA fun u _ ↦ ?_
    rw [← ofReal_improperSurvival_eq μF hp0 hp1 u,
      survivalFun_eq_measureReal_Ioi μF u, ofReal_measureReal]

/-- When `μG` is atomless and `μF` is a probability measure, the observed distribution increment
`obsCdf b - obsCdf a` for `a ≤ b` decomposes as the sum of uncensored and censored
`obsPairMeasure` masses on `(a, b]`. -/
theorem obsCdf_sub_eq_add_lintegral (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] [NullSingletonClass μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (obsCdf μF μG p b - obsCdf μF μG p a) =
      ENNReal.ofReal p * (∫⁻ y in Set.Ioc a b, ENNReal.ofReal (survivalFun μG y) ∂μF) +
        ∫⁻ z in Set.Ioc a b, ENNReal.ofReal (improperSurvival μF p z) ∂μG := by
  let _ := isProbabilityMeasure_obsMeasure μF μG hp0 hp1
  have hcdf_eq : obsCdf μF μG p b - obsCdf μF μG p a =
      (obsMeasure μF μG p).real (Set.Ioc a b) := by
    rw [← cdf_obsMeasure μF μG hp0 hp1 b, ← cdf_obsMeasure μF μG hp0 hp1 a,
      (obsMeasure μF μG p).measureReal_Ioc_eq_cdf_sub hab]
  rw [hcdf_eq, ofReal_measureReal,
    obsMeasure_apply_eq_add_lintegral μF μG hp0 hp1 measurableSet_Ioc]

end SampleObservables

/-! ### 4. Section 4 Kernel Functions and Finite-Sample Building Blocks -/

section Section4BuildingBlocks

/-- Uncensored subdistribution density integral $\int_a^b \overline{G}(y) \,\mathrm{d}F^*(y) =
p \int_{(a, b]} \overline{G}(y) \,\mathrm{d}F(y)$. -/
def uncensoredIncrement (μF μG : Measure ℝ) (p a b : ℝ) : ℝ :=
  p * ∫ y in Set.Ioc a b, survivalFun μG y ∂μF

/-- Censored subdistribution density integral $\int_a^b \overline{F}^*(z) \,\mathrm{d}G(z) =
\int_{(a, b]} \overline{F}^*(z) \,\mathrm{d}G(z)$. -/
def censoredIncrement (μF μG : Measure ℝ) (p a b : ℝ) : ℝ :=
  ∫ z in Set.Ioc a b, improperSurvival μF p z ∂μG

/-- Survival-truncated $J(t) = \int_t^{\tau_H} \overline{F}^*(z)\,\mathrm{d}G(z) + H(t)$
(equivalently $1 - \int_{(t, \tau_H]} \overline{G}(y)\,\mathrm{d}F^*(y)$ when `t ≤ τ_H`). -/
def jFun (μF μG : Measure ℝ) (p t : ℝ) : ℝ :=
  1 - p * ∫ y in Set.Ioi t, survivalFun μG y ∂μF

/-- Conditioning probability $\pi^A(t)$ of an uncensored observation in $(0, t]$ given $T_1 \le t$
(Section 4 Case A, $2t \le x$). -/
def piA (μF μG : Measure ℝ) (p t : ℝ) : ℝ :=
  (p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF) / obsCdf μF μG p t

/-- Conditioning probability $\pi^B(t, x)$ of an uncensored observation in $(2t - x, t]$ given
$T_1 \le t$ (Section 4 Case B, $0 < 2t - x$). -/
def piB (μF μG : Measure ℝ) (p t x : ℝ) : ℝ :=
  (p * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF) / obsCdf μF μG p t

/-- Conditioning probability $p_c^>(t, x)$ that an observation lies in $(t, x]$ rather than $[0, t]$
(Eq. `\label{pctx}`). -/
def pcGt (μF μG : Measure ℝ) (p t x : ℝ) : ℝ :=
  censoredIncrement μF μG p t x / (censoredIncrement μF μG p t x + obsCdf μF μG p t)

/-- Combined binomial success probability $\rho^A(t, x) = (1 - p_c^>(t, x)) \pi^A(t)$. -/
def rhoA (μF μG : Measure ℝ) (p t x : ℝ) : ℝ :=
  (1 - pcGt μF μG p t x) * piA μF μG p t

/-- Combined binomial success probability $\rho^B(t, x) = (1 - p_c^>(t, x)) \pi^B(t, x)$. -/
def rhoB (μF μG : Measure ℝ) (p t x : ℝ) : ℝ :=
  (1 - pcGt μF μG p t x) * piB μF μG p t x

/-- Bivariate joint density weight for $(M_u(n), M(n))$ relative to
`μF × μG` on $\{0 < t < x \le \tau_H\}$:
$n(n - 1) p (\int_t^x \overline{F}^*(y)\,\mathrm{d}G(y) + H(t))^{n - 2}
\overline{G}(t) \overline{F}^*(x)$. -/
def jointMaxDensityWeight (μF μG : Measure ℝ) (p : ℝ) (n : ℕ) (t x : ℝ) : ℝ :=
  if 0 < t ∧ t < x then
    (n : ℝ) * ((n : ℝ) - 1) * p *
      (censoredIncrement μF μG p t x + obsCdf μF μG p t) ^ (n - 2) *
      survivalFun μG t * improperSurvival μF p x
  else 0

/-- Bivariate measure $P_n(\mathrm{d}t, \mathrm{d}x)$ on `ℝ × ℝ` given by Eq. `\label{dtdx}`
with respect to `(p • μF).prod μG` (equivalently `μF.prod μG` weighted by
`jointMaxDensityWeight`). -/
def jointMaxLawMeasure (μF μG : Measure ℝ) (p : ℝ) (n : ℕ) : Measure (ℝ × ℝ) :=
  (μF.prod μG).withDensity fun z ↦ ENNReal.ofReal (jointMaxDensityWeight μF μG p n z.1 z.2)

/-- Denominator $D_n = P(0 < M_u(n) < M(n))$ from Eq. `\label{Qdis4}`. -/
def denomFn (μF μG : Measure ℝ) (p : ℝ) (n : ℕ) : ℝ :=
  1 - (∫ z in Set.Ioi (0 : ℝ), improperSurvival μF p z ∂μG) ^ n -
    (n : ℝ) * p * ∫ t in Set.Ioi (0 : ℝ), obsCdf μF μG p t ^ (n - 1) * survivalFun μG t ∂μF

theorem uncensoredIncrement_def (μF μG : Measure ℝ) (p a b : ℝ) :
    uncensoredIncrement μF μG p a b = p * ∫ y in Set.Ioc a b, survivalFun μG y ∂μF := rfl

theorem censoredIncrement_def (μF μG : Measure ℝ) (p a b : ℝ) :
    censoredIncrement μF μG p a b = ∫ z in Set.Ioc a b, improperSurvival μF p z ∂μG := rfl

theorem jFun_def (μF μG : Measure ℝ) (p t : ℝ) :
    jFun μF μG p t = 1 - p * ∫ y in Set.Ioi t, survivalFun μG y ∂μF := rfl

theorem piA_def (μF μG : Measure ℝ) (p t : ℝ) :
    piA μF μG p t = (p * ∫ y in Set.Ioc 0 t, survivalFun μG y ∂μF) / obsCdf μF μG p t := rfl

theorem piB_def (μF μG : Measure ℝ) (p t x : ℝ) :
    piB μF μG p t x =
      (p * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF) / obsCdf μF μG p t := rfl

theorem pcGt_def (μF μG : Measure ℝ) (p t x : ℝ) :
    pcGt μF μG p t x =
      censoredIncrement μF μG p t x / (censoredIncrement μF μG p t x + obsCdf μF μG p t) := rfl

theorem rhoA_def (μF μG : Measure ℝ) (p t x : ℝ) :
    rhoA μF μG p t x = (1 - pcGt μF μG p t x) * piA μF μG p t := rfl

theorem rhoB_def (μF μG : Measure ℝ) (p t x : ℝ) :
    rhoB μF μG p t x = (1 - pcGt μF μG p t x) * piB μF μG p t x := rfl

theorem jointMaxDensityWeight_def (μF μG : Measure ℝ) (p : ℝ) (n : ℕ) (t x : ℝ) :
    jointMaxDensityWeight μF μG p n t x =
      if 0 < t ∧ t < x then
        (n : ℝ) * ((n : ℝ) - 1) * p *
          (censoredIncrement μF μG p t x + obsCdf μF μG p t) ^ (n - 2) *
          survivalFun μG t * improperSurvival μF p x
      else 0 := rfl

theorem jointMaxLawMeasure_def (μF μG : Measure ℝ) (p : ℝ) (n : ℕ) :
    jointMaxLawMeasure μF μG p n =
      (μF.prod μG).withDensity fun z ↦
        ENNReal.ofReal (jointMaxDensityWeight μF μG p n z.1 z.2) := rfl

theorem denomFn_def (μF μG : Measure ℝ) (p : ℝ) (n : ℕ) :
    denomFn μF μG p n =
      1 - (∫ z in Set.Ioi (0 : ℝ), improperSurvival μF p z ∂μG) ^ n -
        (n : ℝ) * p *
          ∫ t in Set.Ioi (0 : ℝ), obsCdf μF μG p t ^ (n - 1) * survivalFun μG t ∂μF := rfl

/-- Exact Stieltjes decomposition of the observed CDF increment on `[a, b]` (`a ≤ b`):
`obsCdf μF μG p b - obsCdf μF μG p a =
  uncensoredIncrement μF μG p a b + censoredIncrement μF μG p a b`. -/
theorem obsCdf_sub_eq_uncensored_add_censored (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [NullSingletonClass μF]
    [IsProbabilityMeasure μG] [NullSingletonClass μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    obsCdf μF μG p b - obsCdf μF μG p a =
      uncensoredIncrement μF μG p a b + censoredIncrement μF μG p a b := by
  have hlint := obsCdf_sub_eq_add_lintegral μF μG hp0 hp1 hab
  have hintF : IntegrableOn (survivalFun μG) (Set.Ioc a b) μF :=
    Integrable.integrableOn
      (Integrable.of_bound (measurable_survivalFun μG).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (survivalFun_nonneg μG y)]
          exact survivalFun_le_one μG y))
  have hintG : IntegrableOn (improperSurvival μF p) (Set.Ioc a b) μG :=
    Integrable.integrableOn
      (Integrable.of_bound ((continuous_improperSurvival μF p).measurable.aestronglyMeasurable) 1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (improperSurvival_nonneg hp1 z)]
          exact improperSurvival_le_one hp0 z))
  have hlF : ∫⁻ y in Set.Ioc a b, ENNReal.ofReal (survivalFun μG y) ∂μF =
      ENNReal.ofReal (∫ y in Set.Ioc a b, survivalFun μG y ∂μF) :=
    (ofReal_integral_eq_lintegral_ofReal hintF
      (ae_of_all _ fun y ↦ survivalFun_nonneg μG y)).symm
  have hlG : ∫⁻ z in Set.Ioc a b, ENNReal.ofReal (improperSurvival μF p z) ∂μG =
      ENNReal.ofReal (∫ z in Set.Ioc a b, improperSurvival μF p z ∂μG) :=
    (ofReal_integral_eq_lintegral_ofReal hintG
      (ae_of_all _ fun z ↦ improperSurvival_nonneg hp1 z)).symm
  rw [hlF, hlG, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_add
    (mul_nonneg hp0 (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ survivalFun_nonneg μG y))
    (setIntegral_nonneg measurableSet_Ioc fun z _ ↦ improperSurvival_nonneg hp1 z)] at hlint
  have h1 : 0 ≤ obsCdf μF μG p b - obsCdf μF μG p a :=
    sub_nonneg.mpr (monotone_obsCdf μF μG hp0 hp1 hab)
  have h2 : 0 ≤ p * ∫ y in Set.Ioc a b, survivalFun μG y ∂μF +
      ∫ z in Set.Ioc a b, improperSurvival μF p z ∂μG :=
    add_nonneg
      (mul_nonneg hp0 (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ survivalFun_nonneg μG y))
      (setIntegral_nonneg measurableSet_Ioc fun z _ ↦ improperSurvival_nonneg hp1 z)
  exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hlint

/-- Under `IsNonnegContinuousProb μF, μG` and `0 ≤ a`,
`obsCdf μF μG p a = uncensoredIncrement μF μG p 0 a + censoredIncrement μF μG p 0 a`. -/
theorem obsCdf_eq_uncensored_add_censored (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    obsCdf μF μG p a = uncensoredIncrement μF μG p 0 a + censoredIncrement μF μG p 0 a := by
  simpa [obsCdf_zero] using obsCdf_sub_eq_uncensored_add_censored μF μG hp0 hp1 ha

/-- Total-probability partition on `(0, ∞)`:
`p * ∫ y in Ioi 0, survivalFun μG y ∂μF + ∫ z in Ioi 0, improperSurvival μF p z ∂μG = 1`. -/
theorem uncensoredIncrement_Ioi_add_censoredIncrement_Ioi (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (∫ y in Set.Ioi (0 : ℝ), survivalFun μG y ∂μF) +
      ∫ z in Set.Ioi (0 : ℝ), improperSurvival μF p z ∂μG = 1 := by
  let _ := isProbabilityMeasure_obsMeasure μF μG hp0 hp1
  let _ := isNonnegContinuousProb_obsMeasure μF μG hp0 hp1
  have hobs : obsMeasure μF μG p (Set.Ioi (0 : ℝ)) = 1 := by
    rw [← Set.compl_Iic (a := (0 : ℝ)), measure_compl measurableSet_Iic (measure_ne_top _ _),
      measure_Iic_zero, measure_univ, tsub_zero]
  have hl := obsMeasure_apply_eq_add_lintegral μF μG hp0 hp1 (A := Set.Ioi (0 : ℝ))
    measurableSet_Ioi
  rw [hobs] at hl
  have hintF : IntegrableOn (survivalFun μG) (Set.Ioi 0) μF :=
    Integrable.integrableOn
      (Integrable.of_bound (measurable_survivalFun μG).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (survivalFun_nonneg μG y)]
          exact survivalFun_le_one μG y))
  have hintG : IntegrableOn (improperSurvival μF p) (Set.Ioi 0) μG :=
    Integrable.integrableOn
      (Integrable.of_bound ((continuous_improperSurvival μF p).measurable.aestronglyMeasurable) 1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (improperSurvival_nonneg hp1 z)]
          exact improperSurvival_le_one hp0 z))
  have hlF : ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (survivalFun μG y) ∂μF =
      ENNReal.ofReal (∫ y in Set.Ioi 0, survivalFun μG y ∂μF) :=
    (ofReal_integral_eq_lintegral_ofReal hintF
      (ae_of_all _ fun y ↦ survivalFun_nonneg μG y)).symm
  have hlG : ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (improperSurvival μF p z) ∂μG =
      ENNReal.ofReal (∫ z in Set.Ioi 0, improperSurvival μF p z ∂μG) :=
    (ofReal_integral_eq_lintegral_ofReal hintG
      (ae_of_all _ fun z ↦ improperSurvival_nonneg hp1 z)).symm
  rw [hlF, hlG, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_add
    (mul_nonneg hp0 (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ survivalFun_nonneg μG y))
    (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ improperSurvival_nonneg hp1 z),
    ← ENNReal.ofReal_one] at hl
  exact ((ENNReal.ofReal_eq_ofReal_iff zero_le_one
    (add_nonneg
      (mul_nonneg hp0 (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ survivalFun_nonneg μG y))
      (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ improperSurvival_nonneg hp1 z))).mp hl).symm

end Section4BuildingBlocks

end Papers.arxiv_2109_02817
