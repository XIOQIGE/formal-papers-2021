module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2112_04992.ConfigObservables
public import Papers.arxiv_2112_04992.SurvivalShiftKernel

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
import Papers.arxiv_2112_04992.ConfigBpClosure
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Transition Kernel, Evolution of Measures, and Finite-Dimensional Marginals

Formalization of Section 4.1 (`\label{Q7}`–`\label{G1}`) of Jasińska–Kozitsky:

- **Shifted measure**: `shiftedMeasure` ($\mu^t$), identity at $t = 0$, Dirac
  specialization, and characteristic Laplace evaluation
  $\mu^t(\exp(-\sum g_s)) = \mu(\exp(-\sum g_{t+s}))$.
- **Immigrant intensity & Poisson measure**: `nnrealLebesgue`,
  `stationaryIntensity` ($\varrho$), `immigrantIntensity` ($\varrho_t$), finiteness on compact
  spatial strips, `immigrantPoisson` ($\pi_t$), and Poisson Laplace integration for both
  `evolvedPotential` and `configObs`.
- **Evolved measure & transition kernel**:
  `evolvedMeasure` ($\mu_t = \pi_t \star \mu^t$), `transitionKernel` ($p_t^{\hat{\gamma}} =
  \pi_t \star \delta_{\hat{\gamma}}^t$) as a Markov kernel on $\mathbb{R}_+ \times
  \widehat{\Gamma}$ with joint measurability proved via the $bp$-closure of $\mathcal{F}_\Theta$,
  and the Chapman–Kolmogorov identity `transitionKernel_comp`.
- **Finite-dimensional distributions**: `markovStepMeasure`, `markovFinLaw`,
  `markovFiniteDimLaw` on $\widehat{\Gamma}^J$, `isProjectiveMeasureFamily_markovFiniteDimLaw`,
  and the nested kernel integral cylinder formula (`markovFinLaw_cylinder`).

## Main declarations

- `Papers.arxiv_2112_04992.shiftedMeasure`,
  `Papers.arxiv_2112_04992.integral_evolvedPotential_shiftedMeasure`,
  `Papers.arxiv_2112_04992.integral_configObs_shiftedMeasure`.
- `Papers.arxiv_2112_04992.nnrealLebesgue`, `Papers.arxiv_2112_04992.stationaryIntensity`,
  `Papers.arxiv_2112_04992.immigrantIntensity`, `Papers.arxiv_2112_04992.immigrantPoisson`,
  `Papers.arxiv_2112_04992.integral_exp_neg_evolvedPotential_immigrantPoisson`,
  `Papers.arxiv_2112_04992.integral_configObs_immigrantPoisson`.
- `Papers.arxiv_2112_04992.evolvedMeasure`, `Papers.arxiv_2112_04992.transitionKernel`,
  `Papers.arxiv_2112_04992.evolvedMeasure_eq_bind_transitionKernel`,
  `Papers.arxiv_2112_04992.transitionKernel_comp`,
  `Papers.arxiv_2112_04992.evolvedMeasure_add`.
- `Papers.arxiv_2112_04992.markovStepMeasure`, `Papers.arxiv_2112_04992.markovFinLaw`,
  `Papers.arxiv_2112_04992.markovFiniteDimLaw`,
  `Papers.arxiv_2112_04992.isProjectiveMeasureFamily_markovFiniteDimLaw`,
  `Papers.arxiv_2112_04992.markovFinLaw_cylinder`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 4.1 lines 1742–1835):
- `\label{Q7}`: `shiftedMeasure`, `integral_configObs_shiftedMeasure`.
- `\label{Q9}`: `nnrealLebesgue`, `stationaryIntensity`, `immigrantIntensity`, `immigrantPoisson`,
  `integral_configObs_immigrantPoisson`.
- `\label{Q10}`: `evolvedMeasure`.
- `\label{Q11}`: `transitionKernel`, `evolvedMeasure_eq_bind_transitionKernel`.
- `\label{Q12}`: `transitionKernel_comp`, `evolvedMeasure_add`.
- `\label{G1}`: `markovFiniteDimLaw`, `isProjectiveMeasureFamily_markovFiniteDimLaw`,
  `markovFinLaw_cylinder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Evolved potential helpers -/

section EvolvedPotentialHelpers

variable {X : Type*} [TopologicalSpace X]

private lemma measurable_evolvedPotential_prod [MeasurableSpace X] [BorelSpace X]
    (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (θ : TestPotentialIdx) (s : ℝ≥0) :
    Measurable (Function.uncurry (evolvedPotential v σ m θ s)) := by
  have hcont_θ : Continuous fun p : X × ℝ≥0 ↦ evolvedTheta v σ m θ s p.1 p.2 :=
    (continuous_evolvedTheta v σ hm θ).comp (continuous_const.prodMk continuous_id)
  have hcont : Continuous (Function.uncurry (evolvedPotential v σ m θ s)) := by
    have hlog : Continuous fun p : X × ℝ≥0 ↦ -Real.log (1 + evolvedTheta v σ m θ s p.1 p.2) :=
      ((continuous_const.add hcont_θ).log fun p ↦
        (one_add_evolvedTheta_pos v σ hm θ s p.1 p.2).ne').neg
    exact hlog.congr fun p ↦ by simp [Function.uncurry_def, evolvedPotential_def]
  exact hcont.measurable

private lemma exists_isCompact_support_evolvedPotential (v : SpatialTestSeq X)
    (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ) (θ : TestPotentialIdx) :
    ∃ K : Set X, IsCompact K ∧ ∀ r : ℝ≥0, ∀ x ∉ K, ∀ α,
      evolvedPotential v σ m θ r x α = 0 := by
  obtain ⟨K, hK, hsuppθ⟩ := exists_isCompact_support_evolvedTheta v σ m θ
  exact ⟨K, hK, fun r x hx α ↦ by
    rw [evolvedPotential_def, hsuppθ x hx r α, add_zero, Real.log_one, neg_zero]⟩

private lemma integrable_exp_neg_markedSum_evolvedPotential [PolishSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (s : ℝ≥0)
    (μ : Measure (MarkedConfig V σ)) [IsFiniteMeasure μ] :
    Integrable (fun γ ↦
      Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ s))) μ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ
  have hg_meas : Measurable (Function.uncurry (evolvedPotential V.toSpatialTestSeq σ m θ s)) :=
    measurable_evolvedPotential_prod V.toSpatialTestSeq σ hm θ s
  have hmeas : Measurable fun γ : MarkedConfig V σ ↦
      Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ s)) :=
    Real.continuous_exp.measurable.comp (measurable_markedSum V σ hg_meas hK (hsupp s)).neg
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun γ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact markedSum_nonneg γ (evolvedPotential_nonneg V.toSpatialTestSeq σ hm θ s)

private lemma sigmaFinite_of_isFiniteMeasureOnCompacts [PolishSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] (χ : Measure X) [IsFiniteMeasureOnCompacts χ] : SigmaFinite χ :=
  ⟨⟨{ set := fun n ↦ CompactExhaustion.choice X n
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ ((CompactExhaustion.choice X).isCompact n).measure_lt_top
      spanning := (CompactExhaustion.choice X).iUnion_eq }⟩⟩

end EvolvedPotentialHelpers

/-! ### Shifted measure -/

section ShiftedMeasure

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- Shifted measure $\mu^t(d\hat{\gamma}') = \int \delta_{\hat{\gamma}}^t(d\hat{\gamma}')\,
\mu(d\hat{\gamma})$. -/
def shiftedMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0)
    (μ : Measure (MarkedConfig V σ)) : Measure (MarkedConfig V σ) :=
  μ.bind fun γ ↦ survivalShiftKernel V σ m hm (t, γ)

/-- Definitional unfolding of `shiftedMeasure`. -/
theorem shiftedMeasure_def (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0)
    (μ : Measure (MarkedConfig V σ)) :
    shiftedMeasure V σ hm t μ = μ.bind fun γ ↦ survivalShiftKernel V σ m hm (t, γ) := by rfl

private lemma measurable_survivalShiftKernel_apply (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0) :
    Measurable fun γ : MarkedConfig V σ ↦ survivalShiftKernel V σ m hm (t, γ) :=
  (survivalShiftKernel V σ m hm).measurable.comp (measurable_const.prodMk measurable_id)

/-- Shifting a probability measure produces a probability measure. -/
instance instIsProbabilityMeasureShiftedMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0) (μ : Measure (MarkedConfig V σ))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (shiftedMeasure V σ hm t μ) := by
  rw [shiftedMeasure_def]
  exact isProbabilityMeasure_bind (measurable_survivalShiftKernel_apply V σ hm t).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ inferInstance)

/-- Shifting a finite measure produces a finite measure. -/
instance instIsFiniteMeasureShiftedMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0) (μ : Measure (MarkedConfig V σ))
    [IsFiniteMeasure μ] : IsFiniteMeasure (shiftedMeasure V σ hm t μ) := by
  refine ⟨?_⟩
  rw [shiftedMeasure_def, Measure.bind_apply MeasurableSet.univ
    (measurable_survivalShiftKernel_apply V σ hm t).aemeasurable]
  simp only [measure_univ, lintegral_const, one_mul]
  exact measure_lt_top μ Set.univ

/-- At `t = 0`, `shiftedMeasure` is the identity. -/
@[simp, grind =] theorem shiftedMeasure_zero (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (μ : Measure (MarkedConfig V σ)) :
    shiftedMeasure V σ hm 0 μ = μ := by
  rw [shiftedMeasure_def]
  simp_rw [survivalShiftKernel_zero]
  exact Measure.bind_dirac

/-- Shifting a Dirac measure recovers `survivalShiftKernel`. -/
@[simp, grind =] theorem shiftedMeasure_dirac (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0) (γ : MarkedConfig V σ) :
    shiftedMeasure V σ hm t (Measure.dirac γ) = survivalShiftKernel V σ m hm (t, γ) := by
  rw [shiftedMeasure_def, Measure.dirac_bind (measurable_survivalShiftKernel_apply V σ hm t)]

/-- Characteristic Laplace evaluation for `shiftedMeasure`:
$\mu^t(\exp(-\sum g_s)) = \mu(\exp(-\sum g_{t+s}))$. -/
theorem integral_evolvedPotential_shiftedMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t s : ℝ≥0)
    (μ : Measure (MarkedConfig V σ)) [IsFiniteMeasure μ] :
    ∫ γ, Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ s))
        ∂(shiftedMeasure V σ hm t μ) =
      ∫ γ, Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ (t + s))) ∂μ := by
  have hint : Integrable (fun γ ↦
      Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ s)))
      (shiftedMeasure V σ hm t μ) :=
    integrable_exp_neg_markedSum_evolvedPotential V σ hm θ s (shiftedMeasure V σ hm t μ)
  rw [shiftedMeasure_def] at hint ⊢
  rw [Measure.integral_bind (measurable_survivalShiftKernel_apply V σ hm t).aemeasurable hint]
  simp_rw [integral_exp_neg_markedSum_evolvedPotential_survivalShiftKernel]

/-- Action of `shiftedMeasure` on test observables $\mu^t(F^\theta) = \mu(F^{\theta_t})$. -/
theorem integral_configObs_shiftedMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0)
    (μ : Measure (MarkedConfig V σ)) [IsFiniteMeasure μ] :
    ∫ γ, configObs V σ θ γ ∂(shiftedMeasure V σ hm t μ) =
      ∫ γ, Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t)) ∂μ := by
  have hev0 : evolvedPotential V.toSpatialTestSeq σ m θ 0 =
      testPotentialG V.toSpatialTestSeq σ θ :=
    funext fun x ↦ funext fun α ↦ evolvedPotential_zero V.toSpatialTestSeq σ m θ x α
  have h0 := integral_evolvedPotential_shiftedMeasure V σ hm θ t 0 μ
  simpa only [configObs_def, ← hev0, add_zero] using h0

end ShiftedMeasure

/-! ### Lebesgue measure on `ℝ≥0`, intensities, and `immigrantPoisson` -/

section ImmigrantPoisson

/-- Lebesgue measure on `ℝ≥0`, obtained by pushing forward `volume.restrict (Set.Ici 0)`
along `Real.toNNReal`. -/
def nnrealLebesgue : Measure ℝ≥0 :=
  (volume.restrict (Set.Ici (0 : ℝ))).map Real.toNNReal

/-- Definitional unfolding of `nnrealLebesgue`. -/
theorem nnrealLebesgue_def :
    nnrealLebesgue = (volume.restrict (Set.Ici (0 : ℝ))).map Real.toNNReal := by rfl

/-- Measure of `[0, t]` under `nnrealLebesgue`. -/
@[simp] theorem nnrealLebesgue_Iic (t : ℝ≥0) :
    nnrealLebesgue (Set.Iic t) = ENNReal.ofReal (t : ℝ) := by
  rw [nnrealLebesgue_def, Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
  have hinter : Real.toNNReal ⁻¹' Set.Iic t ∩ Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) (t : ℝ) := by
    ext r; simp [Real.toNNReal_le_iff_le_coe, and_comm]
  rw [hinter, Real.volume_Icc, sub_zero]

private lemma toNNReal_preimage_Iio_inter_Ici (t : ℝ≥0) :
    Real.toNNReal ⁻¹' Set.Iio t ∩ Set.Ici (0 : ℝ) = Set.Ico (0 : ℝ) (t : ℝ) := by
  ext r
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ici, Set.mem_Ico]
  constructor
  · rintro ⟨hr1, hr0⟩
    refine ⟨hr0, ?_⟩
    rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0] at hr1
  · rintro ⟨hr0, hr1⟩
    refine ⟨?_, hr0⟩
    rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]

/-- Measure of `[0, t)` under `nnrealLebesgue`. -/
@[simp] theorem nnrealLebesgue_Iio (t : ℝ≥0) :
    nnrealLebesgue (Set.Iio t) = ENNReal.ofReal (t : ℝ) := by
  rw [nnrealLebesgue_def, Measure.map_apply measurable_real_toNNReal measurableSet_Iio,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iio),
    toNNReal_preimage_Iio_inter_Ici t, Real.volume_Ico, sub_zero]

/-- `nnrealLebesgue` is $\sigma$-finite. -/
instance instSigmaFiniteNnrealLebesgue : SigmaFinite nnrealLebesgue :=
  ⟨⟨{ set := fun n : ℕ ↦ Set.Iic (n : ℝ≥0)
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ by rw [nnrealLebesgue_Iic]; exact ENNReal.ofReal_lt_top
      spanning := Set.eq_univ_iff_forall.mpr fun α ↦ Set.mem_iUnion.mpr (exists_nat_ge α) }⟩⟩

/-- Lebesgue integration formula for `nnrealLebesgue`. -/
theorem lintegral_nnrealLebesgue {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ α, f α ∂nnrealLebesgue = ∫⁻ r in Set.Ici (0 : ℝ), f (Real.toNNReal r) := by
  rw [nnrealLebesgue_def, lintegral_map hf measurable_real_toNNReal]

/-- Restriction of `nnrealLebesgue` to `[0, t)` as a pushforward of Lebesgue measure on
`[0, t)`. -/
theorem nnrealLebesgue_restrict_Iio (t : ℝ≥0) :
    nnrealLebesgue.restrict (Set.Iio t) =
      (volume.restrict (Set.Ico (0 : ℝ) (t : ℝ))).map Real.toNNReal := by
  rw [nnrealLebesgue_def, Measure.restrict_map measurable_real_toNNReal measurableSet_Iio,
    Measure.restrict_restrict (measurable_real_toNNReal measurableSet_Iio),
    toNNReal_preimage_Iio_inter_Ici t]

/-- Reduction of `∫ α in Set.Iio t, f α ∂nnrealLebesgue` to the real interval integral
`∫ r in (0 : ℝ)..(t : ℝ), f (Real.toNNReal r)`. -/
theorem setIntegral_Iio_nnrealLebesgue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ≥0) {f : ℝ≥0 → E}
    (hf : AEStronglyMeasurable f (nnrealLebesgue.restrict (Set.Iio t))) :
    ∫ α in Set.Iio t, f α ∂nnrealLebesgue = ∫ r in (0 : ℝ)..(t : ℝ), f (Real.toNNReal r) := by
  rw [nnrealLebesgue_restrict_Iio] at hf ⊢
  rw [integral_map measurable_real_toNNReal.aemeasurable hf,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.coe_nonneg]

/-- Stationary Poisson intensity measure $\varrho(dx\, d\alpha) = e^{-M(x,\alpha)} \chi(dx)\,
d\alpha$ on $X \times \mathbb{R}_+$. -/
def stationaryIntensity {X : Type*} [MeasurableSpace X] (m : X → ℝ≥0 → ℝ) (χ : Measure X) :
    Measure (X × ℝ≥0) :=
  (χ.prod nnrealLebesgue).withDensity fun p ↦ ENNReal.ofReal (Real.exp (-cumHazard m p.1 p.2))

/-- Definitional unfolding of `stationaryIntensity`. -/
theorem stationaryIntensity_def {X : Type*} [MeasurableSpace X] (m : X → ℝ≥0 → ℝ)
    (χ : Measure X) :
    stationaryIntensity m χ =
      (χ.prod nnrealLebesgue).withDensity
        fun p ↦ ENNReal.ofReal (Real.exp (-cumHazard m p.1 p.2)) := by rfl

/-- Time-$t$ immigrant intensity measure $\varrho_t(dx\, d\alpha) =
\mathbf{1}_{[0, t)}(\alpha) e^{-M(x, \alpha)} \chi(dx)\, d\alpha$. -/
def immigrantIntensity {X : Type*} [MeasurableSpace X] (m : X → ℝ≥0 → ℝ) (χ : Measure X)
    (t : ℝ≥0) : Measure (X × ℝ≥0) :=
  (stationaryIntensity m χ).restrict (Set.univ ×ˢ Set.Iio t)

/-- Definitional unfolding of `immigrantIntensity`. -/
theorem immigrantIntensity_def {X : Type*} [MeasurableSpace X] (m : X → ℝ≥0 → ℝ)
    (χ : Measure X) (t : ℝ≥0) :
    immigrantIntensity m χ t = (stationaryIntensity m χ).restrict (Set.univ ×ˢ Set.Iio t) := by
  rfl

/-- At `t = 0`, `immigrantIntensity` is the zero measure. -/
@[simp, grind =] theorem immigrantIntensity_zero {X : Type*} [MeasurableSpace X]
    (m : X → ℝ≥0 → ℝ) (χ : Measure X) : immigrantIntensity m χ 0 = 0 := by
  have hIio : Set.Iio (0 : ℝ≥0) = ∅ := by ext α; simp
  rw [immigrantIntensity_def, hIio, Set.prod_empty, Measure.restrict_empty]

section IntensityProperties

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
variable [MeasurableSpace X]

/-- Immigrant Poisson measure $\pi_t = \pi_{\varrho_t}$. -/
def immigrantPoisson (V : SpatialTestFamily X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (χ : Measure X) (t : ℝ≥0) : Measure (MarkedConfig V σ) :=
  poissonMarkedConfig V σ (immigrantIntensity m χ t)

/-- Definitional unfolding of `immigrantPoisson`. -/
theorem immigrantPoisson_def (V : SpatialTestFamily X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (χ : Measure X) (t : ℝ≥0) :
    immigrantPoisson V σ m χ t = poissonMarkedConfig V σ (immigrantIntensity m χ t) := by rfl

/-- At `t = 0`, `immigrantPoisson` reduces to `Measure.dirac ∅`. -/
@[simp, grind =] theorem immigrantPoisson_zero (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (χ : Measure X) :
    immigrantPoisson V σ m χ 0 = Measure.dirac ∅ := by
  rw [immigrantPoisson_def, immigrantIntensity_zero, poissonMarkedConfig_zero]

variable [OpensMeasurableSpace X]

/-- `immigrantIntensity m χ t` is finite on every compact spatial strip `K ×ˢ Set.univ`. -/
theorem immigrantIntensity_strip_lt_top {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (χ : Measure X) [IsFiniteMeasureOnCompacts χ] (t : ℝ≥0) {K : Set X} (hK : IsCompact K) :
    immigrantIntensity m χ t (K ×ˢ Set.univ) < ⊤ := by
  have : SigmaFinite χ := sigmaFinite_of_isFiniteMeasureOnCompacts χ
  have hset : (K ×ˢ (Set.univ : Set ℝ≥0)) ∩ (Set.univ ×ˢ Set.Iio t) = K ×ˢ Set.Iio t := by
    ext ⟨x, α⟩; simp
  have hmeas_strip : MeasurableSet (K ×ˢ Set.Iio t) :=
    hK.isClosed.measurableSet.prod measurableSet_Iio
  rw [immigrantIntensity_def, stationaryIntensity_def, Measure.restrict_apply
    (hK.isClosed.measurableSet.prod MeasurableSet.univ), hset,
    withDensity_apply _ hmeas_strip]
  have hle : ∫⁻ p in K ×ˢ Set.Iio t,
      ENNReal.ofReal (Real.exp (-cumHazard m p.1 p.2)) ∂(χ.prod nnrealLebesgue) ≤
      ∫⁻ _ in K ×ˢ Set.Iio t, (1 : ℝ≥0∞) ∂(χ.prod nnrealLebesgue) := by
    refine setLIntegral_mono' hmeas_strip fun p _ ↦ ?_
    refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    rw [cumHazard_def]
    exact intervalIntegral.integral_nonneg (NNReal.coe_nonneg p.2) fun β _ ↦ hm.nonneg p.1 _
  rw [setLIntegral_one] at hle
  refine hle.trans_lt ?_
  rw [Measure.prod_prod, nnrealLebesgue_Iio]
  exact ENNReal.mul_lt_top hK.measure_lt_top ENNReal.ofReal_lt_top

/-- `immigrantPoisson V σ m χ t` is a probability measure under `IsDepartureRate m` and
`IsFiniteMeasureOnCompacts χ`. -/
theorem isProbabilityMeasure_immigrantPoisson (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (t : ℝ≥0) : IsProbabilityMeasure (immigrantPoisson V σ m χ t) := by
  rw [immigrantPoisson_def]
  exact isProbabilityMeasure_poissonMarkedConfig V σ fun _ hK ↦
    immigrantIntensity_strip_lt_top hm χ t hK

private lemma integrable_evolvedTheta_prod (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (θ : TestPotentialIdx) (t s : ℝ≥0) :
    Integrable (fun p : X × ℝ≥0 ↦ evolvedTheta v σ m θ (p.2 + s) p.1 0)
      (χ.prod (nnrealLebesgue.restrict (Set.Iio t))) := by
  have : SigmaFinite χ := sigmaFinite_of_isFiniteMeasureOnCompacts χ
  have : IsFiniteMeasure (nnrealLebesgue.restrict (Set.Iio t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnrealLebesgue_Iio]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedTheta v σ m θ
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have : IsFiniteMeasure (χ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hcont : Continuous fun p : X × ℝ≥0 ↦ evolvedTheta v σ m θ (p.2 + s) p.1 0 :=
    (continuous_evolvedTheta v σ hm θ).comp
      ((continuous_snd.add continuous_const).prodMk (continuous_fst.prodMk continuous_const))
  have hind : (K ×ˢ (Set.univ : Set ℝ≥0)).indicator
      (fun p : X × ℝ≥0 ↦ evolvedTheta v σ m θ (p.2 + s) p.1 0) =
      fun p : X × ℝ≥0 ↦ evolvedTheta v σ m θ (p.2 + s) p.1 0 := by
    ext ⟨x, α⟩
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hsupp x hx]
  rw [← hind, integrable_indicator_iff (hK_meas.prod MeasurableSet.univ), IntegrableOn,
    ← Measure.restrict_prod_eq_prod_univ]
  refine Integrable.of_bound hcont.measurable.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ⟨x, α⟩ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonpos (evolvedTheta_nonpos v σ m θ (α + s) x 0)]
  have hlt : -1 < evolvedTheta v σ m θ (α + s) x 0 := by
    have h1 := one_add_evolvedTheta_pos v σ hm θ (α + s) x 0
    linarith
  linarith

variable [BorelSpace X]

/-- Laplace evaluation of `immigrantPoisson` on `evolvedPotential`:
$\pi_t(\exp(-\sum g_s)) = \exp(\int_0^t \int_X \theta_{\alpha+s}(x, 0)\, \chi(dx)\, d\alpha)$. -/
theorem integral_exp_neg_evolvedPotential_immigrantPoisson (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (θ : TestPotentialIdx) (t s : ℝ≥0) :
    ∫ γ, Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ s))
        ∂(immigrantPoisson V σ m χ t) =
      Real.exp (∫ α in (0 : ℝ)..(t : ℝ),
        ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α + s) x 0 ∂χ) := by
  have : SigmaFinite χ := sigmaFinite_of_isFiniteMeasureOnCompacts χ
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ
  have hmeas_g : Measurable (Function.uncurry (evolvedPotential V.toSpatialTestSeq σ m θ s)) :=
    measurable_evolvedPotential_prod V.toSpatialTestSeq σ hm θ s
  rw [immigrantPoisson_def, integral_exp_neg_markedSum_poissonMarkedConfig V σ hmeas_g
    (evolvedPotential_nonneg V.toSpatialTestSeq σ hm θ s) hK (hsupp s)
    (fun _ hK' ↦ immigrantIntensity_strip_lt_top hm χ t hK')]
  congr 1
  have hexp_eq : (fun p : X × ℝ≥0 ↦
      Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ s p.1 p.2) - 1) =
      fun p : X × ℝ≥0 ↦ evolvedTheta V.toSpatialTestSeq σ m θ s p.1 p.2 :=
    funext fun p ↦ by
      rw [exp_neg_evolvedPotential V.toSpatialTestSeq σ hm θ s p.1 p.2, add_sub_cancel_left]
  rw [hexp_eq, immigrantIntensity_def, stationaryIntensity_def]
  have hUI_meas : MeasurableSet ((Set.univ : Set X) ×ˢ Set.Iio t) :=
    MeasurableSet.univ.prod measurableSet_Iio
  have hw_meas : Measurable fun p : X × ℝ≥0 ↦
      ENNReal.ofReal (Real.exp (-cumHazard m p.1 p.2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (continuous_cumHazard hm).measurable.neg)
  have hlt_top : ∀ᵐ p ∂((χ.prod nnrealLebesgue).restrict (Set.univ ×ˢ Set.Iio t)),
      ENNReal.ofReal (Real.exp (-cumHazard m p.1 p.2)) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [restrict_withDensity hUI_meas,
    integral_withDensity_eq_integral_toReal_smul hw_meas hlt_top]
  have hprod_eq : (χ.prod nnrealLebesgue).restrict (Set.univ ×ˢ Set.Iio t) =
      χ.prod (nnrealLebesgue.restrict (Set.Iio t)) := by
    rw [← Measure.prod_restrict Set.univ (Set.Iio t), Measure.restrict_univ]
  have hint_eq : (fun p : X × ℝ≥0 ↦
      (ENNReal.ofReal (Real.exp (-cumHazard m p.1 p.2))).toReal •
        evolvedTheta V.toSpatialTestSeq σ m θ s p.1 p.2) =
      fun p : X × ℝ≥0 ↦ evolvedTheta V.toSpatialTestSeq σ m θ (p.2 + s) p.1 0 :=
    funext fun ⟨x, α⟩ ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm,
        evolvedTheta_mul_exp_neg_cumHazard]
  rw [hprod_eq, hint_eq]
  have hint := integrable_evolvedTheta_prod V.toSpatialTestSeq σ hm χ θ t s
  rw [integral_prod_symm _ hint]
  have hmeas_outer : AEStronglyMeasurable
      (fun α : ℝ≥0 ↦ ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (α + s) x 0 ∂χ)
      (nnrealLebesgue.restrict (Set.Iio t)) :=
    hint.integral_prod_right.aestronglyMeasurable
  exact setIntegral_Iio_nnrealLebesgue t hmeas_outer

/-- Poisson Laplace formula on test observables $\pi_t(F^\theta) =
\exp(\int_0^t \int_X \theta_\alpha(x, 0)\, \chi(dx)\, d\alpha)$. -/
theorem integral_configObs_immigrantPoisson (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (θ : TestPotentialIdx) (t : ℝ≥0) :
    ∫ γ, configObs V σ θ γ ∂(immigrantPoisson V σ m χ t) =
      Real.exp (∫ α in (0 : ℝ)..(t : ℝ),
        ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ) := by
  have hev0 : evolvedPotential V.toSpatialTestSeq σ m θ 0 =
      testPotentialG V.toSpatialTestSeq σ θ :=
    funext fun x ↦ funext fun α ↦ evolvedPotential_zero V.toSpatialTestSeq σ m θ x α
  have h0 := integral_exp_neg_evolvedPotential_immigrantPoisson V σ hm χ θ t 0
  simpa only [configObs_def, ← hev0, add_zero] using h0

end IntensityProperties

end ImmigrantPoisson

/-! ### Evolved measure and transition kernel -/

section TransitionKernel

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

/-- Evolved measure $\mu_t = \pi_t \star \mu^t$. -/
def evolvedMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) (t : ℝ≥0)
    (μ : Measure (MarkedConfig V σ)) : Measure (MarkedConfig V σ) :=
  configConv (immigrantPoisson V σ m χ t) (shiftedMeasure V σ hm t μ)

/-- Definitional unfolding of `evolvedMeasure`. -/
theorem evolvedMeasure_def (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) (t : ℝ≥0)
    (μ : Measure (MarkedConfig V σ)) :
    evolvedMeasure V σ hm χ t μ =
      configConv (immigrantPoisson V σ m χ t) (shiftedMeasure V σ hm t μ) := by rfl

/-- `evolvedMeasure` preserves probability measures. -/
instance instIsProbabilityMeasureEvolvedMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (t : ℝ≥0) (μ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (evolvedMeasure V σ hm χ t μ) := by
  have : IsProbabilityMeasure (immigrantPoisson V σ m χ t) :=
    isProbabilityMeasure_immigrantPoisson V σ hm χ t
  rw [evolvedMeasure_def]; infer_instance

/-- `evolvedMeasure` preserves finite measures. -/
instance instIsFiniteMeasureEvolvedMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (t : ℝ≥0) (μ : Measure (MarkedConfig V σ)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (evolvedMeasure V σ hm χ t μ) := by
  have : IsProbabilityMeasure (immigrantPoisson V σ m χ t) :=
    isProbabilityMeasure_immigrantPoisson V σ hm χ t
  rw [evolvedMeasure_def]; infer_instance

/-- At `t = 0`, `evolvedMeasure` reduces to `μ`. -/
@[simp, grind =] theorem evolvedMeasure_zero (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) (μ : Measure (MarkedConfig V σ))
    [SFinite μ] : evolvedMeasure V σ hm χ 0 μ = μ := by
  rw [evolvedMeasure_def, immigrantPoisson_zero, shiftedMeasure_zero, configConv_dirac_empty_left]

/-- Characteristic Laplace evaluation of `evolvedMeasure`:
$\mu_t(\exp(-\sum g_s)) = \exp(\int_0^t \int_X \theta_{\alpha+s}(x,0)\, \chi(dx)\, d\alpha)\,
\mu(\exp(-\sum g_{t+s}))$. -/
theorem integral_exp_neg_evolvedPotential_evolvedMeasure (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (θ : TestPotentialIdx) (t s : ℝ≥0)
    (μ : Measure (MarkedConfig V σ)) [IsFiniteMeasure μ] :
    ∫ γ, Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ s))
        ∂(evolvedMeasure V σ hm χ t μ) =
      Real.exp (∫ α in (0 : ℝ)..(t : ℝ),
        ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α + s) x 0 ∂χ) *
      ∫ γ, Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ (t + s))) ∂μ := by
  have : IsProbabilityMeasure (immigrantPoisson V σ m χ t) :=
    isProbabilityMeasure_immigrantPoisson V σ hm χ t
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ
  have hg_meas : Measurable (Function.uncurry (evolvedPotential V.toSpatialTestSeq σ m θ s)) :=
    measurable_evolvedPotential_prod V.toSpatialTestSeq σ hm θ s
  have hmeas : Measurable fun γ : MarkedConfig V σ ↦
      Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ s)) :=
    Real.continuous_exp.measurable.comp (measurable_markedSum V σ hg_meas hK (hsupp s)).neg
  rw [evolvedMeasure_def, integral_configConv hmeas.aestronglyMeasurable]
  have hsplit : (fun p : MarkedConfig V σ × MarkedConfig V σ ↦
      Real.exp (-markedSum (markedUnion p.1 p.2)
        (evolvedPotential V.toSpatialTestSeq σ m θ s))) =
      fun p ↦ Real.exp (-markedSum p.1 (evolvedPotential V.toSpatialTestSeq σ m θ s)) *
        Real.exp (-markedSum p.2 (evolvedPotential V.toSpatialTestSeq σ m θ s)) :=
    funext fun ⟨γ₁, γ₂⟩ ↦ by
      rw [markedSum_markedUnion_of_support_subset_compact γ₁ γ₂ hK (hsupp s), neg_add,
        Real.exp_add]
  rw [hsplit]
  have hprod := integral_prod_mul (μ := immigrantPoisson V σ m χ t)
    (ν := shiftedMeasure V σ hm t μ)
    (fun γ ↦ Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ s)))
    (fun γ ↦ Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ s)))
  rw [hprod, integral_exp_neg_evolvedPotential_immigrantPoisson V σ hm χ θ t s,
    integral_evolvedPotential_shiftedMeasure V σ hm θ t s μ]

/-- Evaluation of `evolvedMeasure` on test observables `configObs V σ θ`. -/
theorem integral_configObs_evolvedMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (θ : TestPotentialIdx) (t : ℝ≥0) (μ : Measure (MarkedConfig V σ)) [IsFiniteMeasure μ] :
    ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ t μ) =
      Real.exp (∫ α in (0 : ℝ)..(t : ℝ),
        ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ) *
      ∫ γ, Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t)) ∂μ := by
  have hev0 : evolvedPotential V.toSpatialTestSeq σ m θ 0 =
      testPotentialG V.toSpatialTestSeq σ θ :=
    funext fun x ↦ funext fun α ↦ evolvedPotential_zero V.toSpatialTestSeq σ m θ x α
  have h0 := integral_exp_neg_evolvedPotential_evolvedMeasure V σ hm χ θ t 0 μ
  simpa only [configObs_def, ← hev0, add_zero] using h0

/-- Underlying measure-valued map $p_t^{\hat{\gamma}} = \pi_t \star \delta_{\hat{\gamma}}^t$. -/
def transitionKernelFun (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) (t : ℝ≥0)
    (γ : MarkedConfig V σ) : Measure (MarkedConfig V σ) :=
  configConv (immigrantPoisson V σ m χ t) (survivalShiftKernel V σ m hm (t, γ))

/-- Definitional unfolding of `transitionKernelFun`. -/
theorem transitionKernelFun_def (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) (t : ℝ≥0)
    (γ : MarkedConfig V σ) :
    transitionKernelFun V σ hm χ t γ =
      configConv (immigrantPoisson V σ m χ t) (survivalShiftKernel V σ m hm (t, γ)) := by rfl

/-- `transitionKernelFun` agrees with `evolvedMeasure` on `Measure.dirac γ`. -/
theorem transitionKernelFun_eq_evolvedMeasure_dirac (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    (t : ℝ≥0) (γ : MarkedConfig V σ) :
    transitionKernelFun V σ hm χ t γ = evolvedMeasure V σ hm χ t (Measure.dirac γ) := by
  rw [transitionKernelFun_def, evolvedMeasure_def, shiftedMeasure_dirac]

omit [LocallyCompactSpace X] in
private lemma continuous_evolvedTheta_zero_integral (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (θ : TestPotentialIdx) :
    Continuous fun α : ℝ ↦ ∫ x, evolvedTheta v σ m θ (Real.toNNReal α) x 0 ∂χ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedTheta v σ m θ
  let bound : X → ℝ := K.indicator (fun _ ↦ 1)
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hbound_int : Integrable bound χ := by
    rw [integrable_indicator_iff hK_meas]
    exact integrableOn_const hK.measure_lt_top.ne
  refine continuous_of_dominated (μ := χ) (bound := bound) ?_ ?_ hbound_int ?_
  · intro α
    exact ((continuous_evolvedTheta v σ hm θ).comp (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))).measurable.aestronglyMeasurable
  · intro α
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [bound]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      rw [abs_of_nonpos (evolvedTheta_nonpos v σ m θ (Real.toNNReal α) x 0)]
      linarith [one_add_evolvedTheta_pos v σ hm θ (Real.toNNReal α) x 0]
    · rw [Set.indicator_of_notMem hx, hsupp x hx, abs_zero]
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact (continuous_evolvedTheta v σ hm θ).comp
      (continuous_real_toNNReal.prodMk (continuous_const.prodMk continuous_const))

omit [LocallyCompactSpace X] in
private lemma continuous_arrivalExponent (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (θ : TestPotentialIdx) :
    Continuous fun t : ℝ≥0 ↦
      Real.exp (∫ α in (0 : ℝ)..(t : ℝ),
        ∫ x, evolvedTheta v σ m θ (Real.toNNReal α) x 0 ∂χ) := by
  have hc : Continuous fun α : ℝ ↦ ∫ x, evolvedTheta v σ m θ (Real.toNNReal α) x 0 ∂χ :=
    continuous_evolvedTheta_zero_integral v σ hm χ θ
  have hint : Continuous fun r : ℝ ↦
      ∫ α in (0 : ℝ)..r, ∫ x, evolvedTheta v σ m θ (Real.toNNReal α) x 0 ∂χ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b) 0
  exact Real.continuous_exp.comp (hint.comp NNReal.continuous_coe)

private lemma measurable_transitionKernelFun (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ] :
    Measurable fun p : ℝ≥0 × MarkedConfig V σ ↦ transitionKernelFun V σ hm χ p.1 p.2 := by
  have hprob : ∀ p : ℝ≥0 × MarkedConfig V σ,
      IsProbabilityMeasure (transitionKernelFun V σ hm χ p.1 p.2) := fun p ↦ by
    have : IsProbabilityMeasure (immigrantPoisson V σ m χ p.1) :=
      isProbabilityMeasure_immigrantPoisson V σ hm χ p.1
    rw [transitionKernelFun_def]; infer_instance
  let T : Set (BoundedBorelMap (MarkedConfig V σ) ℝ) :=
    {f | Measurable fun p : ℝ≥0 × MarkedConfig V σ ↦
      ∫ γ', f γ' ∂transitionKernelFun V σ hm χ p.1 p.2}
  have hT_bp : IsBpClosed T := by
    rw [isBpClosed_iff]
    intro f g hf ⟨C, hC⟩ hpt
    dsimp only [T, Set.mem_ofPred_eq]
    refine measurable_of_tendsto_metrizable (fun n ↦ hf n) (tendsto_pi_nhds.mpr fun p ↦ ?_)
    have := hprob p
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (f n).measurable.aestronglyMeasurable) (integrable_const C)
      (fun n ↦ Filter.Eventually.of_forall fun γ' ↦
        ((f n).norm_coe_le_norm γ').trans (hC n))
      (Filter.Eventually.of_forall hpt)
  have hT_span : (Submodule.span ℝ (BoundedBorelMap.ofBoundedContinuousFunction ''
      configObsFamily V σ) : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) ⊆ T := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨g, hg, rfl⟩
      rcases (mem_configObsFamily_iff V σ).mp hg with ⟨θ, rfl⟩
      dsimp only [T, Set.mem_ofPred_eq]
      have hfactor : (fun p : ℝ≥0 × MarkedConfig V σ ↦
          ∫ γ', BoundedBorelMap.ofBoundedContinuousFunction (configObsBCF V σ θ) γ'
            ∂transitionKernelFun V σ hm χ p.1 p.2) =
          fun p ↦ (Real.exp (∫ α in (0 : ℝ)..(p.1 : ℝ),
            ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ)) *
            ∫ γ', configObs V σ θ γ' ∂survivalShiftKernel V σ m hm p := by
        ext p
        have : IsProbabilityMeasure (immigrantPoisson V σ m χ p.1) :=
          isProbabilityMeasure_immigrantPoisson V σ hm χ p.1
        simp_rw [BoundedBorelMap.ofBoundedContinuousFunction_apply, configObsBCF_apply]
        rw [transitionKernelFun_def, integral_configObs_configConv,
          integral_configObs_immigrantPoisson V σ hm χ θ p.1]
      rw [hfactor]
      have h1 : Measurable fun p : ℝ≥0 × MarkedConfig V σ ↦
          Real.exp (∫ α in (0 : ℝ)..(p.1 : ℝ),
            ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ) :=
        ((continuous_arrivalExponent V.toSpatialTestSeq σ hm χ θ).comp continuous_fst).measurable
      have h2 : Measurable fun p : ℝ≥0 × MarkedConfig V σ ↦
          ∫ γ', configObs V σ θ γ' ∂survivalShiftKernel V σ m hm p :=
        ((continuous_configObs V σ θ).measurable.stronglyMeasurable.integral_kernel).measurable
      exact h1.mul h2
    | zero =>
      dsimp only [T, Set.mem_ofPred_eq]
      simp [measurable_const]
    | add a b _ _ iha ihb =>
      dsimp only [T, Set.mem_ofPred_eq]
      have heq : (fun p : ℝ≥0 × MarkedConfig V σ ↦
          ∫ γ', (a + b) γ' ∂transitionKernelFun V σ hm χ p.1 p.2) =
          fun p ↦ (∫ γ', a γ' ∂transitionKernelFun V σ hm χ p.1 p.2) +
            ∫ γ', b γ' ∂transitionKernelFun V σ hm χ p.1 p.2 := by
        ext p; have := hprob p
        exact integral_add (a.integrable _) (b.integrable _)
      rw [heq]; exact iha.add ihb
    | smul c a _ iha =>
      dsimp only [T, Set.mem_ofPred_eq]
      have heq : (fun p : ℝ≥0 × MarkedConfig V σ ↦
          ∫ γ', (c • a) γ' ∂transitionKernelFun V σ hm χ p.1 p.2) =
          fun p ↦ c * ∫ γ', a γ' ∂transitionKernelFun V σ hm χ p.1 p.2 := by
        ext p; have := hprob p
        simpa using integral_smul c (a : MarkedConfig V σ → ℝ)
      rw [heq]; exact measurable_const.mul iha
  have hT_univ : T = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun f ↦ by
      have hf : f ∈ bpClosure (Submodule.span ℝ (BoundedBorelMap.ofBoundedContinuousFunction ''
          configObsFamily V σ) : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := by
        rw [bpClosure_span_configObsFamily_eq_univ]; trivial
      exact bpClosure_minimal hT_span hT_bp hf
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  let indB : BoundedBorelMap (MarkedConfig V σ) ℝ :=
    BoundedBorelMap.ofFunction (B.indicator 1) (measurable_const.indicator hB)
      ⟨1, zero_le_one, fun γ ↦ by by_cases hγ : γ ∈ B <;> simp [hγ]⟩
  have hindT : indB ∈ T := hT_univ ▸ Set.mem_univ indB
  have heq : (fun p : ℝ≥0 × MarkedConfig V σ ↦ transitionKernelFun V σ hm χ p.1 p.2 B) =
      fun p ↦ ENNReal.ofReal (∫ γ', indB γ' ∂transitionKernelFun V σ hm χ p.1 p.2) := by
    ext p; have := hprob p
    have hind_coe : (indB : MarkedConfig V σ → ℝ) = B.indicator 1 :=
      funext fun _ ↦ BoundedBorelMap.ofFunction_apply _ _ _ _
    have hintB : ∫ γ', indB γ' ∂transitionKernelFun V σ hm χ p.1 p.2 =
        (transitionKernelFun V σ hm χ p.1 p.2).real B := by
      rw [hind_coe, integral_indicator_one hB]
    rw [hintB, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ B)]
  rw [heq]
  exact ENNReal.continuous_ofReal.measurable.comp hindT

/-- Transition Markov kernel $p_t^{\hat{\gamma}} = \pi_t \star \delta_{\hat{\gamma}}^t$ on
`ℝ≥0 × MarkedConfig V σ`. -/
def transitionKernel (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ] :
    Kernel (ℝ≥0 × MarkedConfig V σ) (MarkedConfig V σ) where
  toFun p := transitionKernelFun V σ hm χ p.1 p.2
  measurable' := measurable_transitionKernelFun V σ hm χ

/-- Application formula for `transitionKernel`. -/
theorem transitionKernel_apply (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (p : ℝ≥0 × MarkedConfig V σ) :
    transitionKernel V σ hm χ p = transitionKernelFun V σ hm χ p.1 p.2 := by rfl

/-- `transitionKernel` equals `evolvedMeasure` starting from `Measure.dirac γ`. -/
theorem transitionKernel_apply_eq_evolvedMeasure_dirac (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (t : ℝ≥0) (γ : MarkedConfig V σ) :
    transitionKernel V σ hm χ (t, γ) = evolvedMeasure V σ hm χ t (Measure.dirac γ) :=
  transitionKernelFun_eq_evolvedMeasure_dirac V σ hm χ t γ

/-- `transitionKernel` is a Markov kernel. -/
instance instIsMarkovKernelTransitionKernel (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ] :
    IsMarkovKernel (transitionKernel V σ hm χ) where
  isProbabilityMeasure p := by
    rw [transitionKernel_apply, transitionKernelFun_eq_evolvedMeasure_dirac]
    infer_instance

/-- At `t = 0`, `transitionKernel` reduces to `Measure.dirac γ`. -/
@[simp, grind =] theorem transitionKernel_zero (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (γ : MarkedConfig V σ) :
    transitionKernel V σ hm χ (0, γ) = Measure.dirac γ := by
  rw [transitionKernel_apply_eq_evolvedMeasure_dirac, evolvedMeasure_zero]

/-- Characteristic Laplace evaluation of `transitionKernel`. -/
theorem integral_exp_neg_evolvedPotential_transitionKernel (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (θ : TestPotentialIdx) (t s : ℝ≥0) (γ : MarkedConfig V σ) :
    ∫ γ', Real.exp (-markedSum γ' (evolvedPotential V.toSpatialTestSeq σ m θ s))
        ∂(transitionKernel V σ hm χ (t, γ)) =
      Real.exp (∫ α in (0 : ℝ)..(t : ℝ),
        ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α + s) x 0 ∂χ) *
      Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ (t + s))) := by
  rw [transitionKernel_apply_eq_evolvedMeasure_dirac,
    integral_exp_neg_evolvedPotential_evolvedMeasure]
  simp [integral_dirac]

/-- Evaluation of `transitionKernel` on `configObs V σ θ`. -/
theorem integral_configObs_transitionKernel (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (θ : TestPotentialIdx) (t : ℝ≥0) (γ : MarkedConfig V σ) :
    ∫ γ', configObs V σ θ γ' ∂(transitionKernel V σ hm χ (t, γ)) =
      Real.exp (∫ α in (0 : ℝ)..(t : ℝ),
        ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ) *
      Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t)) := by
  have hev0 : evolvedPotential V.toSpatialTestSeq σ m θ 0 =
      testPotentialG V.toSpatialTestSeq σ θ :=
    funext fun x ↦ funext fun α ↦ evolvedPotential_zero V.toSpatialTestSeq σ m θ x α
  have h0 := integral_exp_neg_evolvedPotential_transitionKernel V σ hm χ θ t 0 γ
  simpa only [configObs_def, ← hev0, add_zero] using h0

/-- Representation of `evolvedMeasure` as a kernel integral against `transitionKernel`. -/
theorem evolvedMeasure_eq_bind_transitionKernel (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (t : ℝ≥0) (μ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ] :
    evolvedMeasure V σ hm χ t μ = μ.bind fun γ ↦ transitionKernel V σ hm χ (t, γ) := by
  have hmeas_k : Measurable fun γ ↦ transitionKernel V σ hm χ (t, γ) :=
    (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure (μ.bind fun γ ↦ transitionKernel V σ hm χ (t, γ)) :=
    isProbabilityMeasure_bind hmeas_k.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  let P₁ : ProbabilityMeasure (MarkedConfig V σ) := ⟨evolvedMeasure V σ hm χ t μ, inferInstance⟩
  let P₂ : ProbabilityMeasure (MarkedConfig V σ) :=
    ⟨μ.bind fun γ ↦ transitionKernel V σ hm χ (t, γ), inferInstance⟩
  suffices hP : P₁ = P₂ from congrArg ProbabilityMeasure.toMeasure hP
  refine ProbabilityMeasure.isSeparating_iff.mp (isSeparating_configObsFamily V σ) fun f hf ↦ ?_
  rcases (mem_configObsFamily_iff V σ).mp hf with ⟨θ, rfl⟩
  simp only [configObsBCF_apply, P₁, P₂, ProbabilityMeasure.coe_mk]
  rw [integral_configObs_evolvedMeasure V σ hm χ θ t μ,
    Measure.integral_bind hmeas_k.aemeasurable (integrable_configObs V σ θ _)]
  simp_rw [integral_configObs_transitionKernel V σ hm χ θ t]
  exact (integral_const_mul _ _).symm

/-- Chapman–Kolmogorov identity for `transitionKernel`. -/
theorem transitionKernel_comp (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (t s : ℝ≥0) (γ : MarkedConfig V σ) :
    (transitionKernel V σ hm χ (s, γ)).bind (fun γ' ↦ transitionKernel V σ hm χ (t, γ')) =
      transitionKernel V σ hm χ (t + s, γ) := by
  have hmeas_k : Measurable fun γ' ↦ transitionKernel V σ hm χ (t, γ') :=
    (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure
      ((transitionKernel V σ hm χ (s, γ)).bind fun γ' ↦ transitionKernel V σ hm χ (t, γ')) :=
    isProbabilityMeasure_bind hmeas_k.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  let P₁ : ProbabilityMeasure (MarkedConfig V σ) :=
    ⟨(transitionKernel V σ hm χ (s, γ)).bind fun γ' ↦ transitionKernel V σ hm χ (t, γ'),
      inferInstance⟩
  let P₂ : ProbabilityMeasure (MarkedConfig V σ) :=
    ⟨transitionKernel V σ hm χ (t + s, γ), inferInstance⟩
  suffices hP : P₁ = P₂ from congrArg ProbabilityMeasure.toMeasure hP
  refine ProbabilityMeasure.isSeparating_iff.mp (isSeparating_configObsFamily V σ) fun f hf ↦ ?_
  rcases (mem_configObsFamily_iff V σ).mp hf with ⟨θ, rfl⟩
  simp only [configObsBCF_apply, P₁, P₂, ProbabilityMeasure.coe_mk]
  rw [Measure.integral_bind hmeas_k.aemeasurable (integrable_configObs V σ θ _)]
  simp_rw [integral_configObs_transitionKernel V σ hm χ θ t]
  rw [integral_const_mul, integral_exp_neg_evolvedPotential_transitionKernel V σ hm χ θ s t γ,
    integral_configObs_transitionKernel V σ hm χ θ (t + s) γ, ← mul_assoc, ← Real.exp_add,
    add_comm s t]
  congr 2
  let φ : ℝ → ℝ := fun α ↦
    ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ
  have hφ_cont : Continuous φ :=
    continuous_evolvedTheta_zero_integral V.toSpatialTestSeq σ hm χ θ
  have hshift_eq : ∫ α in (0 : ℝ)..(s : ℝ),
      ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α + t) x 0 ∂χ =
      ∫ α in (0 : ℝ)..(s : ℝ), φ (α + (t : ℝ)) := by
    refine intervalIntegral.integral_congr fun α hα ↦ ?_
    rw [Set.uIcc_of_le s.coe_nonneg] at hα
    have hnn : Real.toNNReal α + t = Real.toNNReal (α + (t : ℝ)) := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal α hα.1,
        Real.coe_toNNReal _ (add_nonneg hα.1 t.coe_nonneg)]
    dsimp only [φ]
    rw [hnn]
  rw [hshift_eq, intervalIntegral.integral_comp_add_right φ (t : ℝ), zero_add, add_comm (s : ℝ),
    ← NNReal.coe_add]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hφ_cont.intervalIntegrable 0 (t : ℝ))
    (hφ_cont.intervalIntegrable (t : ℝ) ((t + s : ℝ≥0) : ℝ))

/-- Semigroup property of `evolvedMeasure` on probability measures:
$\mu_{t+s} = (\mu_s)_t$. -/
theorem evolvedMeasure_add (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (t s : ℝ≥0) (μ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ] :
    evolvedMeasure V σ hm χ (t + s) μ =
      evolvedMeasure V σ hm χ t (evolvedMeasure V σ hm χ s μ) := by
  have hmeas_s : Measurable fun γ ↦ transitionKernel V σ hm χ (s, γ) :=
    (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
  have hmeas_t : Measurable fun γ' ↦ transitionKernel V σ hm χ (t, γ') :=
    (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
  rw [evolvedMeasure_eq_bind_transitionKernel V σ hm χ (t + s) μ,
    evolvedMeasure_eq_bind_transitionKernel V σ hm χ t (evolvedMeasure V σ hm χ s μ),
    evolvedMeasure_eq_bind_transitionKernel V σ hm χ s μ,
    Measure.bind_bind hmeas_s.aemeasurable hmeas_t.aemeasurable]
  congr 1
  funext γ
  exact (transitionKernel_comp V σ hm χ t s γ).symm

end TransitionKernel

/-! ### Finite-dimensional distributions and projective consistency -/

section FiniteDimensionalLaws

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

private def finCons {E : Type*} {n : ℕ} (a : E) (f : Fin n → E) : Fin (n + 1) → E :=
  Fin.cons a f

private lemma measurable_finCons {E : Type*} [MeasurableSpace E] (n : ℕ) :
    Measurable (Function.uncurry (finCons (E := E) (n := n))) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  refine Fin.cases ?_ ?_ i
  · exact measurable_fst
  · intro j; exact (measurable_pi_apply j).comp measurable_snd

private lemma measurable_finCons_apply {E : Type*} [MeasurableSpace E] {n : ℕ} (a : E) :
    Measurable (finCons (E := E) (n := n) a) :=
  (measurable_finCons n).comp (measurable_const.prodMk measurable_id)

private lemma measurable_map_finCons {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {n : ℕ} {κ : F → Measure (Fin n → E)} (hκ : Measurable κ)
    (hκ_prob : ∀ x, IsProbabilityMeasure (κ x)) {g : F → E} (hg : Measurable g) :
    Measurable fun x : F ↦ (κ x).map (finCons (g x)) := by
  let K : Kernel F (Fin n → E) := ⟨κ, hκ⟩
  have : IsMarkovKernel K := ⟨hκ_prob⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hsec : ∀ x : F, ((κ x).map (finCons (E := E) (n := n) (g x))) s =
      ∫⁻ y, s.indicator (1 : (Fin (n + 1) → E) → ℝ≥0∞)
        (finCons (E := E) (n := n) (g x) y) ∂(K x) := fun x ↦ by
    have hcons : Measurable (finCons (E := E) (n := n) (g x)) :=
      measurable_finCons_apply (g x)
    rw [Measure.map_apply hcons hs, ← lintegral_indicator_one (hcons hs)]
    rfl
  have hind : Measurable fun p : F × (Fin n → E) ↦
      s.indicator (1 : (Fin (n + 1) → E) → ℝ≥0∞) (finCons (E := E) (n := n) (g p.1) p.2) :=
    (measurable_one.indicator hs).comp
      ((measurable_finCons n).comp ((hg.comp measurable_fst).prodMk measurable_snd))
  have hmeas_int : Measurable fun x : F ↦
      ∫⁻ y, s.indicator (1 : (Fin (n + 1) → E) → ℝ≥0∞)
        (finCons (E := E) (n := n) (g x) y) ∂(K x) :=
    hind.lintegral_kernel_prod_right' (κ := K)
  simpa only [hsec] using hmeas_int

private lemma measurableSet_pi_forall {ι E : Type*} [Countable ι] [MeasurableSpace E]
    {B : ι → Set E} (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet ({x : ι → E | ∀ i, x i ∈ B i}) := by
  have heq : ({x : ι → E | ∀ i, x i ∈ B i}) = Set.univ.pi B := by ext x; simp
  rw [heq]
  exact MeasurableSet.univ_pi hB

/-- Conditional finite-dimensional Markov transition measure on `Fin n → MarkedConfig V σ`
starting at `(t₀, γ₀)` across future times `t : Fin n → ℝ≥0`. -/
def markovStepMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ] :
    ∀ (n : ℕ), ℝ≥0 → (Fin n → ℝ≥0) → MarkedConfig V σ → Measure (Fin n → MarkedConfig V σ)
  | 0, _, _, _ => Measure.dirac Fin.elim0
  | n + 1, t₀, t, γ₀ =>
    (transitionKernel V σ hm χ (t 0 - t₀, γ₀)).bind fun γ₁ ↦
      (markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ) γ₁).map (finCons γ₁)

@[simp] theorem markovStepMeasure_zero (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (t₀ : ℝ≥0) (t : Fin 0 → ℝ≥0) (γ₀ : MarkedConfig V σ) :
    markovStepMeasure V σ hm χ 0 t₀ t γ₀ = Measure.dirac Fin.elim0 := by rfl

theorem markovStepMeasure_succ (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (n : ℕ) (t₀ : ℝ≥0) (t : Fin (n + 1) → ℝ≥0) (γ₀ : MarkedConfig V σ) :
    markovStepMeasure V σ hm χ (n + 1) t₀ t γ₀ =
      (transitionKernel V σ hm χ (t 0 - t₀, γ₀)).bind fun γ₁ ↦
        (markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ) γ₁).map
          (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁) := by rfl

private lemma markovStepMeasure_measurable_and_prob (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ] :
    ∀ (n : ℕ) (t₀ : ℝ≥0) (t : Fin n → ℝ≥0),
      Measurable (markovStepMeasure V σ hm χ n t₀ t) ∧
        ∀ γ₀, IsProbabilityMeasure (markovStepMeasure V σ hm χ n t₀ t γ₀)
  | 0, _, _ => ⟨measurable_const, fun _ ↦ by rw [markovStepMeasure_zero]; infer_instance⟩
  | n + 1, t₀, t => by
    obtain ⟨ih_meas, ih_prob⟩ :=
      markovStepMeasure_measurable_and_prob V σ hm χ n (t 0) (fun i ↦ t i.succ)
    have hmap_meas := measurable_map_finCons ih_meas ih_prob measurable_id
    have hker₀ : Measurable fun γ₀ : MarkedConfig V σ ↦
        transitionKernel V σ hm χ (t 0 - t₀, γ₀) :=
      (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
    have hmeas : Measurable (markovStepMeasure V σ hm χ (n + 1) t₀ t) := by
      have hrw : markovStepMeasure V σ hm χ (n + 1) t₀ t = fun γ₀ ↦
          (transitionKernel V σ hm χ (t 0 - t₀, γ₀)).bind fun γ₁ ↦
            (markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ) γ₁).map (finCons γ₁) :=
        funext fun γ₀ ↦ markovStepMeasure_succ V σ hm χ n t₀ t γ₀
      rw [hrw]
      exact (Measure.measurable_bind' hmap_meas).comp hker₀
    refine ⟨hmeas, fun γ₀ ↦ ?_⟩
    rw [markovStepMeasure_succ]
    refine isProbabilityMeasure_bind hmap_meas.aemeasurable
      (Filter.Eventually.of_forall fun γ₁ ↦ ?_)
    have hcons_meas : Measurable (finCons (E := MarkedConfig V σ) (n := n) γ₁) :=
      measurable_finCons_apply γ₁
    have := ih_prob γ₁
    exact (Measure.isProbabilityMeasure_map_iff hcons_meas.aemeasurable).mpr inferInstance

/-- Measurability of `γ₀ ↦ markovStepMeasure V σ hm χ n t₀ t γ₀`. -/
theorem measurable_markovStepMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (n : ℕ) (t₀ : ℝ≥0) (t : Fin n → ℝ≥0) :
    Measurable (markovStepMeasure V σ hm χ n t₀ t) :=
  (markovStepMeasure_measurable_and_prob V σ hm χ n t₀ t).1

/-- `markovStepMeasure` is a probability measure for every `(n, t₀, t, γ₀)`. -/
instance instIsProbabilityMeasureMarkovStepMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (n : ℕ) (t₀ : ℝ≥0) (t : Fin n → ℝ≥0) (γ₀ : MarkedConfig V σ) :
    IsProbabilityMeasure (markovStepMeasure V σ hm χ n t₀ t γ₀) :=
  (markovStepMeasure_measurable_and_prob V σ hm χ n t₀ t).2 γ₀

/-- Ordered finite-dimensional Markov law on `Fin n → MarkedConfig V σ` with initial law `μ₀`. -/
def markovFinLaw (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    {n : ℕ} (t : Fin n → ℝ≥0) (μ₀ : Measure (MarkedConfig V σ)) :
    Measure (Fin n → MarkedConfig V σ) :=
  μ₀.bind fun γ₀ ↦ markovStepMeasure V σ hm χ n 0 t γ₀

/-- Definitional unfolding of `markovFinLaw`. -/
theorem markovFinLaw_def (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    {n : ℕ} (t : Fin n → ℝ≥0) (μ₀ : Measure (MarkedConfig V σ)) :
    markovFinLaw V σ hm χ t μ₀ = μ₀.bind fun γ₀ ↦ markovStepMeasure V σ hm χ n 0 t γ₀ := by rfl

/-- `markovFinLaw` is a probability measure whenever `μ₀` is. -/
instance instIsProbabilityMeasureMarkovFinLaw (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    {n : ℕ} (t : Fin n → ℝ≥0) (μ₀ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (markovFinLaw V σ hm χ t μ₀) := by
  rw [markovFinLaw_def]
  exact isProbabilityMeasure_bind
    (measurable_markovStepMeasure V σ hm χ n 0 t).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ inferInstance)

private lemma measurable_map_fin {E : Type*} [MeasurableSpace E] {k n : ℕ} (φ : Fin k → Fin n) :
    Measurable (fun x : Fin n → E ↦ fun i : Fin k ↦ x (φ i)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (φ i)

private lemma markovStepMeasure_map_succAbove (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ] :
    ∀ (n : ℕ) (t₀ : ℝ≥0) (t : Fin (n + 1) → ℝ≥0),
      (∀ i, t₀ ≤ t i) → Monotone t → ∀ (p : Fin (n + 1)) (γ₀ : MarkedConfig V σ),
        (markovStepMeasure V σ hm χ (n + 1) t₀ t γ₀).map (fun x i ↦ x (p.succAbove i)) =
          markovStepMeasure V σ hm χ n t₀ (t ∘ p.succAbove) γ₀
  | n, t₀, t, ht₀, ht, p, γ₀ => by
    have hstep_meas : Measurable fun γ₁ : MarkedConfig V σ ↦
        (markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ) γ₁).map (finCons γ₁) :=
      measurable_map_finCons (measurable_markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ))
        (fun _ ↦ inferInstance) measurable_id
    rw [markovStepMeasure_succ]
    change ((transitionKernel V σ hm χ (t 0 - t₀, γ₀)).bind fun γ₁ ↦
        (markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ) γ₁).map (finCons γ₁)).map
          (fun x i ↦ x (p.succAbove i)) = _
    rw [Measure.map_bind hstep_meas.aemeasurable (measurable_map_fin p.succAbove).aemeasurable]
    refine Fin.cases ?_ ?_ p
    · have htail_eq : ∀ γ₁,
          ((markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ) γ₁).map (finCons γ₁)).map
            (fun x i ↦ x ((0 : Fin (n + 1)).succAbove i)) =
            markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ) γ₁ := fun γ₁ ↦ by
        rw [Measure.map_map (measurable_map_fin _) (measurable_finCons_apply γ₁),
          show ((fun (x : Fin (n + 1) → MarkedConfig V σ) i ↦
              x ((0 : Fin (n + 1)).succAbove i)) ∘ finCons γ₁) = id from
            funext fun _ ↦ funext fun _ ↦ by simp [finCons],
          Measure.map_id]
      simp_rw [htail_eq]
      cases n with
      | zero => simp only [markovStepMeasure_zero, Measure.bind_const, measure_univ, one_smul]
      | succ n' =>
        have hker₀ : Measurable fun γ₁ ↦ transitionKernel V σ hm χ (t 1 - t 0, γ₁) :=
          (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
        have hstep' : Measurable fun γ₂ : MarkedConfig V σ ↦
            (markovStepMeasure V σ hm χ n' (t 1) (fun i ↦ t i.succ.succ) γ₂).map
              (finCons γ₂) :=
          measurable_map_finCons
            (measurable_markovStepMeasure V σ hm χ n' (t 1) (fun i ↦ t i.succ.succ))
            (fun _ ↦ inferInstance) measurable_id
        have hrw : (fun γ₁ ↦ markovStepMeasure V σ hm χ (n' + 1) (t 0) (fun i ↦ t i.succ) γ₁) =
            fun γ₁ ↦ (transitionKernel V σ hm χ (t 1 - t 0, γ₁)).bind fun γ₂ ↦
              (markovStepMeasure V σ hm χ n' (t 1) (fun i ↦ t i.succ.succ) γ₂).map
                (finCons γ₂) :=
          funext fun γ₁ ↦ markovStepMeasure_succ V σ hm χ n' (t 0) (fun i ↦ t i.succ) γ₁
        rw [hrw, ← Measure.bind_bind hker₀.aemeasurable hstep'.aemeasurable,
          transitionKernel_comp V σ hm χ (t 1 - t 0) (t 0 - t₀) γ₀,
          tsub_add_tsub_cancel (ht (Fin.zero_le 1)) (ht₀ 0), markovStepMeasure_succ]
        have h0' : (t ∘ (0 : Fin (n' + 2)).succAbove) 0 = t 1 := by simp [Fin.succAbove_zero]
        have htail' : (fun i : Fin n' ↦ (t ∘ (0 : Fin (n' + 2)).succAbove) i.succ) =
            fun i ↦ t i.succ.succ := funext fun i ↦ by simp [Fin.succAbove_zero]
        simp only [h0', htail']; rfl
    · intro q
      cases n with
      | zero => exact Fin.elim0 q
      | succ n' =>
        have hq0 : q.succ.succAbove 0 = 0 :=
          Fin.succAbove_of_succ_le q.succ 0 (Fin.succ_le_succ_iff.mpr (Fin.zero_le q))
        have hcomp_eq : ∀ γ₁ : MarkedConfig V σ,
            (fun x : Fin (n' + 2) → MarkedConfig V σ ↦
              fun i : Fin (n' + 1) ↦ x (q.succ.succAbove i)) ∘ finCons γ₁ =
              finCons γ₁ ∘ (fun y : Fin (n' + 1) → MarkedConfig V σ ↦
                fun j : Fin n' ↦ y (q.succAbove j)) := fun γ₁ ↦ by
          ext y i; refine Fin.cases (by simp [finCons, hq0])
            (fun j ↦ by simp [finCons, Fin.succ_succAbove_succ]) i
        have hinner : ∀ γ₁ : MarkedConfig V σ,
            ((markovStepMeasure V σ hm χ (n' + 1) (t 0) (fun i ↦ t i.succ) γ₁).map
              (finCons γ₁)).map (fun x i ↦ x (q.succ.succAbove i)) =
              (markovStepMeasure V σ hm χ n' (t 0) (fun j ↦ (t ∘ q.succ.succAbove) j.succ)
                γ₁).map (finCons γ₁) := fun γ₁ ↦ by
          rw [Measure.map_map (measurable_map_fin _) (measurable_finCons_apply γ₁),
            hcomp_eq γ₁, ← Measure.map_map (measurable_finCons_apply γ₁) (measurable_map_fin _),
            markovStepMeasure_map_succAbove V σ hm χ n' (t 0) (fun i ↦ t i.succ)
              (fun i ↦ ht (Fin.zero_le i.succ))
              (fun i j hij ↦ ht (Fin.succ_le_succ_iff.mpr hij)) q γ₁,
            show ((fun i : Fin (n' + 1) ↦ t i.succ) ∘ q.succAbove) =
              fun j : Fin n' ↦ (t ∘ q.succ.succAbove) j.succ from
              funext fun j ↦ by simp [Fin.succ_succAbove_succ]]
        simp_rw [hinner]
        have h0_eq : (t ∘ q.succ.succAbove) 0 = t 0 := by simp [hq0]
        rw [markovStepMeasure_succ]; simp only [h0_eq]; rfl

private lemma strictMono_fin_self_eq_id {N : ℕ} {φ : Fin N → Fin N} (hφ : StrictMono φ) :
    φ = id := funext fun i ↦ by
  have hψ : StrictMono fun j : Fin N ↦ Fin.rev (φ (Fin.rev j)) := fun a b hab ↦
    Fin.rev_lt_rev.mpr (hφ (Fin.rev_lt_rev.mpr hab))
  exact le_antisymm (Fin.rev_le_rev.mp (by simpa using hψ.id_le (Fin.rev i))) (hφ.id_le i)

private lemma markovStepMeasure_map_strictMono (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ] :
    ∀ (n : ℕ) {k : ℕ} (t₀ : ℝ≥0) (t : Fin n → ℝ≥0),
      (∀ i, t₀ ≤ t i) → Monotone t → ∀ (φ : Fin k → Fin n), StrictMono φ →
        ∀ (γ₀ : MarkedConfig V σ),
          (markovStepMeasure V σ hm χ n t₀ t γ₀).map (fun x i ↦ x (φ i)) =
            markovStepMeasure V σ hm χ k t₀ (t ∘ φ) γ₀
  | 0, k, t₀, t, _, _, φ, _, γ₀ => by
    cases k with
    | zero => rw [markovStepMeasure_zero, markovStepMeasure_zero, Measure.map_dirac]; congr 1
    | succ k' => exact Fin.elim0 (φ 0)
  | n + 1, k, t₀, t, ht₀, ht, φ, hφ, γ₀ => by
    have hk_le : k ≤ n + 1 := by simpa using Fintype.card_le_of_injective φ hφ.injective
    rcases eq_or_lt_of_le hk_le with rfl | hk_lt
    · obtain rfl := strictMono_fin_self_eq_id hφ
      have hid : (fun (x : Fin (n + 1) → MarkedConfig V σ) i ↦ x (id i)) = id := rfl
      rw [hid, Measure.map_id]; rfl
    · have hnot_surj : ¬ Function.Surjective φ := fun hsurj ↦ by
        have hle := Fintype.card_le_of_surjective φ hsurj
        simp only [Fintype.card_fin] at hle; omega
      rw [Function.Surjective] at hnot_surj; push Not at hnot_surj
      obtain ⟨p, hp⟩ := hnot_surj
      choose ψ hψ using fun j : Fin k ↦ Fin.exists_succAbove_eq (hp j)
      have hψ_strict : StrictMono ψ := fun i j hij ↦ by
        rw [← Fin.succAbove_lt_succAbove_iff (p := p), hψ i, hψ j]; exact hφ hij
      have hcomp : (fun x : Fin (n + 1) → MarkedConfig V σ ↦ fun j : Fin k ↦ x (φ j)) =
          (fun y : Fin n → MarkedConfig V σ ↦ fun j : Fin k ↦ y (ψ j)) ∘
            (fun x : Fin (n + 1) → MarkedConfig V σ ↦ fun r : Fin n ↦ x (p.succAbove r)) := by
        ext x j; simp [hψ j]
      rw [hcomp, ← Measure.map_map (measurable_map_fin ψ) (measurable_map_fin p.succAbove),
        markovStepMeasure_map_succAbove V σ hm χ n t₀ t ht₀ ht p γ₀,
        markovStepMeasure_map_strictMono V σ hm χ n t₀ (t ∘ p.succAbove)
          (fun r ↦ ht₀ (p.succAbove r)) (ht.comp (Fin.strictMono_succAbove p).monotone) ψ
          hψ_strict γ₀,
        show (t ∘ p.succAbove) ∘ ψ = t ∘ φ from funext fun j ↦ by simp [hψ j]]

/-- Projective marginal consistency of `markovFinLaw` under strictly monotone time subsampling.
-/
theorem markovFinLaw_map_strictMono (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    {n k : ℕ} {t : Fin n → ℝ≥0} (ht : Monotone t) {φ : Fin k → Fin n} (hφ : StrictMono φ)
    (μ₀ : Measure (MarkedConfig V σ)) :
    (markovFinLaw V σ hm χ t μ₀).map (fun x j ↦ x (φ j)) =
      markovFinLaw V σ hm χ (t ∘ φ) μ₀ := by
  rw [markovFinLaw_def, markovFinLaw_def,
    Measure.map_bind (measurable_markovStepMeasure V σ hm χ n 0 t).aemeasurable
      (measurable_map_fin φ).aemeasurable]
  congr 1
  funext γ₀
  exact markovStepMeasure_map_strictMono V σ hm χ n 0 t (fun _ ↦ bot_le) ht φ hφ γ₀

/-- Finite-dimensional distribution of the Markov process on `J → MarkedConfig V σ` for any
`J : Finset ℝ≥0`. -/
def markovFiniteDimLaw (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (μ₀ : Measure (MarkedConfig V σ)) (J : Finset ℝ≥0) :
    Measure (J → MarkedConfig V σ) :=
  (markovFinLaw V σ hm χ (fun i : Fin J.card ↦ (J.orderIsoOfFin rfl i : ℝ≥0)) μ₀).map
    fun x j ↦ x ((J.orderIsoOfFin rfl).symm j)

/-- Definitional unfolding of `markovFiniteDimLaw`. -/
theorem markovFiniteDimLaw_def (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (μ₀ : Measure (MarkedConfig V σ)) (J : Finset ℝ≥0) :
    markovFiniteDimLaw V σ hm χ μ₀ J =
      (markovFinLaw V σ hm χ (fun i : Fin J.card ↦ (J.orderIsoOfFin rfl i : ℝ≥0)) μ₀).map
        fun x j ↦ x ((J.orderIsoOfFin rfl).symm j) := by rfl

/-- `markovFiniteDimLaw` is a probability measure whenever `μ₀` is. -/
instance instIsProbabilityMeasureMarkovFiniteDimLaw (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (μ₀ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₀]
    (J : Finset ℝ≥0) : IsProbabilityMeasure (markovFiniteDimLaw V σ hm χ μ₀ J) := by
  rw [markovFiniteDimLaw_def]
  have hmeas : Measurable (fun (x : Fin J.card → MarkedConfig V σ) (j : J) ↦
      x ((J.orderIsoOfFin rfl).symm j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply ((J.orderIsoOfFin rfl).symm j)
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Projective consistency of the finite-dimensional laws `markovFiniteDimLaw` over all finite
time sets `J : Finset ℝ≥0`. -/
theorem isProjectiveMeasureFamily_markovFiniteDimLaw (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (μ₀ : Measure (MarkedConfig V σ)) :
    IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 ↦ MarkedConfig V σ)
      (markovFiniteDimLaw V σ hm χ μ₀) := by
  intro I J hJI
  let eI : Fin I.card ≃o I := I.orderIsoOfFin rfl
  let eJ : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let tI : Fin I.card → ℝ≥0 := fun i ↦ (eI i : ℝ≥0)
  let tJ : Fin J.card → ℝ≥0 := fun j ↦ (eJ j : ℝ≥0)
  let φ : Fin J.card → Fin I.card := fun k ↦ eI.symm ⟨(eJ k).1, hJI (eJ k).2⟩
  have hφ : StrictMono φ := fun a b hab ↦
    eI.symm.strictMono (Subtype.coe_lt_coe.mp (Subtype.coe_lt_coe.mpr (eJ.strictMono hab)))
  have htI : Monotone tI := fun a b hab ↦ Subtype.coe_le_coe.mpr (eI.monotone hab)
  have ht_eq : tI ∘ φ = tJ := by
    ext k
    dsimp only [Function.comp_def, tI, tJ, φ]
    simp
  have hmeasI : Measurable (fun (x : Fin I.card → MarkedConfig V σ) (i : I) ↦ x (eI.symm i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (eI.symm i)
  have hmeasJ : Measurable (fun (x : Fin J.card → MarkedConfig V σ) (j : J) ↦ x (eJ.symm j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (eJ.symm j)
  have hcomp_L : (Finset.restrict₂ (π := fun _ ↦ MarkedConfig V σ) hJI) ∘
      (fun (x : Fin I.card → MarkedConfig V σ) (i : I) ↦ x (eI.symm i)) =
      (fun (y : Fin J.card → MarkedConfig V σ) (j : J) ↦ y (eJ.symm j)) ∘
        (fun x k ↦ x (φ k)) := by
    ext x j
    dsimp only [Function.comp_def, Finset.restrict₂, φ]
    congr 1
    simp
  rw [markovFiniteDimLaw_def, markovFiniteDimLaw_def]
  change (markovFinLaw V σ hm χ tJ μ₀).map (fun x j ↦ x (eJ.symm j)) =
    ((markovFinLaw V σ hm χ tI μ₀).map (fun x i ↦ x (eI.symm i))).map
      (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ MarkedConfig V σ) hJI)
  rw [Measure.map_map
      (Finset.measurable_restrict₂ (X := fun _ : ℝ≥0 ↦ MarkedConfig V σ) hJI) hmeasI,
    hcomp_L, ← Measure.map_map hmeasJ (measurable_map_fin φ),
    markovFinLaw_map_strictMono V σ hm χ htI hφ μ₀, ht_eq]

/-- Recursive nested kernel integral evaluating cylinder probabilities. -/
def markovStepCylinder (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ] :
    ∀ (n : ℕ), ℝ≥0 → (Fin n → ℝ≥0) → (Fin n → Set (MarkedConfig V σ)) →
      MarkedConfig V σ → ℝ≥0∞
  | 0, _, _, _, _ => 1
  | n + 1, t₀, t, B, γ₀ =>
    ∫⁻ γ₁ in B 0,
      markovStepCylinder V σ hm χ n (t 0) (fun i ↦ t i.succ) (fun i ↦ B i.succ) γ₁
        ∂(transitionKernel V σ hm χ (t 0 - t₀, γ₀))

@[simp] theorem markovStepCylinder_zero (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (t₀ : ℝ≥0) (t : Fin 0 → ℝ≥0) (B : Fin 0 → Set (MarkedConfig V σ)) (γ₀ : MarkedConfig V σ) :
    markovStepCylinder V σ hm χ 0 t₀ t B γ₀ = 1 := by rfl

@[simp] theorem markovStepCylinder_one (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (t₀ : ℝ≥0) (t : Fin 1 → ℝ≥0) (B : Fin 1 → Set (MarkedConfig V σ)) (γ₀ : MarkedConfig V σ) :
    markovStepCylinder V σ hm χ 1 t₀ t B γ₀ =
      transitionKernel V σ hm χ (t 0 - t₀, γ₀) (B 0) := by
  change (∫⁻ _ in B 0, 1 ∂transitionKernel V σ hm χ (t 0 - t₀, γ₀)) = _
  rw [setLIntegral_one]

theorem markovStepCylinder_succ (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (n : ℕ) (t₀ : ℝ≥0) (t : Fin (n + 1) → ℝ≥0) (B : Fin (n + 1) → Set (MarkedConfig V σ))
    (γ₀ : MarkedConfig V σ) :
    markovStepCylinder V σ hm χ (n + 1) t₀ t B γ₀ =
      ∫⁻ γ₁ in B 0,
        markovStepCylinder V σ hm χ n (t 0) (fun i ↦ t i.succ) (fun i ↦ B i.succ) γ₁
          ∂(transitionKernel V σ hm χ (t 0 - t₀, γ₀)) := by rfl

/-- Cylinder probability evaluation of `markovStepMeasure` as a nested kernel Lebesgue integral.
-/
theorem markovStepMeasure_cylinder (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ] :
    ∀ (n : ℕ) (t₀ : ℝ≥0) (t : Fin n → ℝ≥0) {B : Fin n → Set (MarkedConfig V σ)},
      (∀ i, MeasurableSet (B i)) → ∀ (γ₀ : MarkedConfig V σ),
        markovStepMeasure V σ hm χ n t₀ t γ₀ {x | ∀ i, x i ∈ B i} =
          markovStepCylinder V σ hm χ n t₀ t B γ₀
  | 0, _, _, B, _, γ₀ => by
    have huniv : ({x : Fin 0 → MarkedConfig V σ | ∀ i, x i ∈ B i} : Set _) = Set.univ := by
      ext x; simp
    rw [huniv, markovStepMeasure_zero, markovStepCylinder_zero, measure_univ]
  | n + 1, t₀, t, B, hB, γ₀ => by
    let S : Set (Fin (n + 1) → MarkedConfig V σ) := {x | ∀ i, x i ∈ B i}
    let S' : Set (Fin n → MarkedConfig V σ) := {y | ∀ j, y j ∈ B j.succ}
    have hS_meas : MeasurableSet S := measurableSet_pi_forall hB
    have hstep_meas : Measurable fun γ₁ : MarkedConfig V σ ↦
        (markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ) γ₁).map (finCons γ₁) :=
      measurable_map_finCons (measurable_markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ))
        (fun _ ↦ inferInstance) measurable_id
    rw [markovStepMeasure_succ]
    change ((transitionKernel V σ hm χ (t 0 - t₀, γ₀)).bind fun γ₁ ↦
        (markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ) γ₁).map (finCons γ₁)) S = _
    rw [Measure.bind_apply hS_meas hstep_meas.aemeasurable, markovStepCylinder_succ]
    have hterm : ∀ γ₁ : MarkedConfig V σ,
        ((markovStepMeasure V σ hm χ n (t 0) (fun i ↦ t i.succ) γ₁).map (finCons γ₁)) S =
          (B 0).indicator (fun γ₁ ↦
            markovStepCylinder V σ hm χ n (t 0) (fun i ↦ t i.succ) (fun i ↦ B i.succ) γ₁)
            γ₁ := fun γ₁ ↦ by
      rw [Measure.map_apply (measurable_finCons_apply γ₁) hS_meas]
      by_cases hγ₁ : γ₁ ∈ B 0
      · have hpre : (finCons (E := MarkedConfig V σ) (n := n) γ₁) ⁻¹' S = S' := by
          ext y
          simp only [Set.mem_preimage, S, S', Set.mem_ofPred_eq]
          exact ⟨fun h j ↦ h j.succ, fun h ↦ Fin.cases (by simpa [finCons] using hγ₁)
            (fun j ↦ by simpa [finCons] using h j)⟩
        rw [hpre, Set.indicator_of_mem hγ₁]
        exact markovStepMeasure_cylinder V σ hm χ n (t 0) (fun i ↦ t i.succ)
          (fun j ↦ hB j.succ) γ₁
      · have hpre : (finCons (E := MarkedConfig V σ) (n := n) γ₁) ⁻¹' S = ∅ := by
          ext y; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          exact fun h ↦ hγ₁ (by simpa [finCons] using h 0)
        rw [hpre, measure_empty, Set.indicator_of_notMem hγ₁]
    simp_rw [hterm]
    rw [lintegral_indicator (hB 0)]

/-- Nested kernel integral formula for finite-dimensional marginals of the Markov process. -/
theorem markovFinLaw_cylinder (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    {n : ℕ} (t : Fin n → ℝ≥0) (μ₀ : Measure (MarkedConfig V σ))
    {B : Fin n → Set (MarkedConfig V σ)} (hB : ∀ i, MeasurableSet (B i)) :
    markovFinLaw V σ hm χ t μ₀ {x | ∀ i, x i ∈ B i} =
      ∫⁻ γ₀, markovStepCylinder V σ hm χ n 0 t B γ₀ ∂μ₀ := by
  have hS_meas : MeasurableSet ({x : Fin n → MarkedConfig V σ | ∀ i, x i ∈ B i}) :=
    measurableSet_pi_forall hB
  rw [markovFinLaw_def,
    Measure.bind_apply hS_meas (measurable_markovStepMeasure V σ hm χ n 0 t).aemeasurable]
  refine lintegral_congr fun γ₀ ↦ ?_
  exact markovStepMeasure_cylinder V σ hm χ n 0 t hB γ₀

/-- Cylinder formula for `markovFiniteDimLaw` reduced to `markovFinLaw`. -/
theorem markovFiniteDimLaw_cylinder (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (μ₀ : Measure (MarkedConfig V σ)) (J : Finset ℝ≥0)
    {B : J → Set (MarkedConfig V σ)} (hB : ∀ j, MeasurableSet (B j)) :
    markovFiniteDimLaw V σ hm χ μ₀ J {x | ∀ j, x j ∈ B j} =
      markovFinLaw V σ hm χ (fun i : Fin J.card ↦ (J.orderIsoOfFin rfl i : ℝ≥0)) μ₀
        {y | ∀ i, y i ∈ B (J.orderIsoOfFin rfl i)} := by
  let eJ : Fin J.card ≃o J := J.orderIsoOfFin rfl
  have hmeas : Measurable (fun (x : Fin J.card → MarkedConfig V σ) (j : J) ↦ x (eJ.symm j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (eJ.symm j)
  have hS_meas : MeasurableSet ({x : J → MarkedConfig V σ | ∀ j, x j ∈ B j}) :=
    measurableSet_pi_forall hB
  rw [markovFiniteDimLaw_def, Measure.map_apply hmeas hS_meas]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro h i; simpa using h (eJ i)
  · intro h j; simpa [eJ] using h (eJ.symm j)

end FiniteDimensionalLaws

end

end Papers.arxiv_2112_04992
