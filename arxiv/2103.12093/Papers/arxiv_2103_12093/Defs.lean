module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Lassalle, "Contraction criteria for
   Brownian filtrations samplings", arXiv:2103.12093, https://arxiv.org/abs/2103.12093. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TimeScales.GuseinovMeasure
public import PaperLib.Probability.Gaussian.ZeroPath
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Process.Filtration.NullAugmentation
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.TietzeExtension
import TauCeti.Probability.Martingale.NullAugmentation

/-!
# Preliminaries for Contraction Criteria for Brownian Filtrations Samplings

This module formalizes the foundational definitions and structural results of Rémi Lassalle,
*Contraction criteria for Brownian filtrations samplings* (`arXiv:2103.12093`), Sections 2, 3.2,
and 5:

* Unit time scales `{0, 1} ⊆ 𝕋 ⊆ [0, 1]` and Hilger's point classification (Section 2.1,
  Definition 2.1).
* The canonical pointed path space `C_𝕋 = ZeroPathSpace 𝕋 h𝕋`, the continuous linear restriction
  `restrictMap : ZeroPathUnitInterval →L[ℝ] ZeroPathSpace 𝕋 h𝕋`, and the sampled Wiener measure
  `sampledWienerMeasure` with its Gaussian increments and finite-dimensional uniqueness
  (Section 2.2).
* The sampled Cameron–Martin Hilbert space `SampledCameronMartin 𝕋 h𝕋` (`H_𝕋`), its continuous
  injective embedding into `ZeroPathSpace 𝕋 h𝕋`, and evaluation of the delta derivative at
  right-scattered points (Section 2.3).
* The natural, null-augmented, and process filtrations, the adapted shift subspace
  `adaptedL2Submodule` (`L²_a(μ_𝕋, H_𝕋)`, Definition 2.2), its closedness
  (`isClosed_adaptedL2Submodule`, Proposition 2.3), and bounded adapted shifts `L∞_a(μ_𝕋, H_𝕋)`.
* Filtered sampled Brownian motions and generating sampled Brownian motions (Sections 3.2 and 5),
  together with the equivalence between the conditional characteristic-function characterization
  and having law `sampledWienerMeasure`.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Topology
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology unitInterval
open scoped RealInnerProductSpace

namespace Papers.arxiv_2103_12093

/-! ### 1. Unit Time Scales and Hilger Classification (Section 2.1) -/

/-- A unit time scale is a time scale `𝕋` satisfying `{0, 1} ⊆ 𝕋 ⊆ [0, 1]`. -/
def IsUnitTimeScale (𝕋 : TimeScale) : Prop :=
  (0 : ℝ) ∈ 𝕋 ∧ (1 : ℝ) ∈ 𝕋 ∧ (𝕋 : Set ℝ) ⊆ Set.Icc 0 1

/-- Definitional characterization of `IsUnitTimeScale`. -/
theorem isUnitTimeScale_iff (𝕋 : TimeScale) :
    IsUnitTimeScale 𝕋 ↔ (0 : ℝ) ∈ 𝕋 ∧ (1 : ℝ) ∈ 𝕋 ∧ (𝕋 : Set ℝ) ⊆ Set.Icc 0 1 := Iff.rfl

namespace IsUnitTimeScale

variable {𝕋 : TimeScale}

/-- Zero belongs to a unit time scale. -/
theorem zero_mem (h𝕋 : IsUnitTimeScale 𝕋) : (0 : ℝ) ∈ 𝕋 := h𝕋.1
/-- One belongs to a unit time scale. -/
theorem one_mem (h𝕋 : IsUnitTimeScale 𝕋) : (1 : ℝ) ∈ 𝕋 := h𝕋.2.1
/-- Every unit time scale is contained in `[0, 1]`. -/
theorem subset_Icc (h𝕋 : IsUnitTimeScale 𝕋) : (𝕋 : Set ℝ) ⊆ Set.Icc 0 1 := h𝕋.2.2
/-- The initial point `0 ∈ 𝕋`. -/
def t0 (h𝕋 : IsUnitTimeScale 𝕋) : 𝕋 := ⟨0, h𝕋.zero_mem⟩
/-- The terminal point `1 ∈ 𝕋`. -/
def t1 (h𝕋 : IsUnitTimeScale 𝕋) : 𝕋 := ⟨1, h𝕋.one_mem⟩
/-- The real value of `h𝕋.t0` is `0`. -/
@[simp, grind =] theorem t0_val (h𝕋 : IsUnitTimeScale 𝕋) : (h𝕋.t0 : ℝ) = 0 := by rfl
/-- The real value of `h𝕋.t1` is `1`. -/
@[simp, grind =] theorem t1_val (h𝕋 : IsUnitTimeScale 𝕋) : (h𝕋.t1 : ℝ) = 1 := by rfl
/-- Every point of a unit time scale lies in `[0, 1]`. -/
theorem mem_unitInterval (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) : t.1 ∈ Set.Icc (0 : ℝ) 1 :=
  h𝕋.subset_Icc t.2
/-- Every point `t : 𝕋` satisfies `t0 ≤ t`. -/
@[simp] theorem t0_le (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) : h𝕋.t0 ≤ t := (h𝕋.mem_unitInterval t).1
/-- Every point `t : 𝕋` satisfies `t ≤ t1`. -/
@[simp] theorem le_t1 (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) : t ≤ h𝕋.t1 := (h𝕋.mem_unitInterval t).2
/-- A unit time scale is compact in the subspace topology. -/
theorem compactSpace (h𝕋 : IsUnitTimeScale 𝕋) : CompactSpace 𝕋 :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset 𝕋.isClosed h𝕋.subset_Icc)
/-- The canonical continuous inclusion `𝕋 → unitInterval`. -/
def toUnitInterval (h𝕋 : IsUnitTimeScale 𝕋) : C(𝕋, unitInterval) :=
  ⟨fun t ↦ ⟨t.1, h𝕋.mem_unitInterval t⟩, continuous_subtype_val.subtype_mk _⟩
/-- Pointwise evaluation formula for `toUnitInterval`. -/
@[simp, grind =] theorem toUnitInterval_apply (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) :
    (h𝕋.toUnitInterval t : ℝ) = t.1 := by rfl
/-- `toUnitInterval` sends `t0` to `0 : unitInterval`. -/
@[simp, grind =] theorem toUnitInterval_t0 (h𝕋 : IsUnitTimeScale 𝕋) :
    h𝕋.toUnitInterval h𝕋.t0 = 0 := by
  ext; exact h𝕋.toUnitInterval_apply h𝕋.t0
/-- `toUnitInterval` is monotone. -/
theorem monotone_toUnitInterval (h𝕋 : IsUnitTimeScale 𝕋) : Monotone h𝕋.toUnitInterval :=
  fun _ _ h ↦ h
/-- The backward jump operator preserves membership in `𝕋`. -/
theorem rho_mem (_h𝕋 : IsUnitTimeScale 𝕋) {t : ℝ} (ht : t ∈ 𝕋) : 𝕋.rho t ∈ 𝕋 := 𝕋.rho_mem ht
/-- The forward jump operator preserves membership in `𝕋`. -/
theorem sigma_mem (_h𝕋 : IsUnitTimeScale 𝕋) {t : ℝ} (ht : t ∈ 𝕋) : 𝕋.sigma t ∈ 𝕋 := 𝕋.sigma_mem ht
/-- At `1`, the forward jump fixes `1`. -/
@[simp] theorem sigma_one (h𝕋 : IsUnitTimeScale 𝕋) : 𝕋.sigma 1 = 1 :=
  𝕋.sigma_eq_self_of_forall_le fun _ hs ↦ (h𝕋.subset_Icc hs).2
/-- At `0`, the backward jump fixes `0`. -/
@[simp] theorem rho_zero (h𝕋 : IsUnitTimeScale 𝕋) : 𝕋.rho 0 = 0 :=
  𝕋.rho_eq_self_of_forall_le fun _ hs ↦ (h𝕋.subset_Icc hs).1
/-- The graininess at `1` vanishes. -/
@[simp] theorem mu_one (h𝕋 : IsUnitTimeScale 𝕋) : 𝕋.mu 1 = 0 := by
  rw [TimeScale.mu_def, h𝕋.sigma_one, sub_self]

/-- The Guseinov delta measure on `ℝ` is a probability measure for a unit time scale. -/
theorem isProbabilityMeasure_deltaMeasure (h𝕋 : IsUnitTimeScale 𝕋) :
    IsProbabilityMeasure 𝕋.deltaMeasure :=
  TimeScale.isProbabilityMeasure_deltaMeasure_unit h𝕋.zero_mem h𝕋.one_mem h𝕋.subset_Icc

/-- The Guseinov delta measure on the subtype `𝕋` is a probability measure. -/
theorem isProbabilityMeasure_deltaSubMeasure (h𝕋 : IsUnitTimeScale 𝕋) :
    IsProbabilityMeasure 𝕋.deltaSubMeasure :=
  TimeScale.isProbabilityMeasure_deltaSubMeasure h𝕋.zero_mem h𝕋.one_mem h𝕋.subset_Icc

/-- Inverse image of `[0, t]_𝕋` under `ρ` on `[0, 1]` equals `[0, σ(t)]`. -/
theorem inv_rho_Icc (h𝕋 : IsUnitTimeScale 𝕋) {t : ℝ} (ht : t ∈ 𝕋) :
    Set.Icc (0 : ℝ) 1 ∩ 𝕋.rho ⁻¹' 𝕋.Icc 0 t = Set.Icc 0 (𝕋.sigma t) :=
  TimeScale.inter_preimage_rho_Icc h𝕋.zero_mem h𝕋.one_mem h𝕋.subset_Icc ht

/-- The Guseinov measure of a singleton `{t}` equals the graininess `μ(t)`. -/
theorem deltaMeasure_singleton_eq_mu (_h𝕋 : IsUnitTimeScale 𝕋) {t : ℝ} (ht : t ∈ 𝕋) :
    𝕋.deltaMeasure {t} = ENNReal.ofReal (𝕋.mu t) :=
  TimeScale.deltaMeasure_singleton_eq ht

/-- The Guseinov measure of `[s, t]_𝕋` equals `σ(t) - s`. -/
theorem deltaMeasure_Icc_eq_sigma_sub (_h𝕋 : IsUnitTimeScale 𝕋) {s t : ℝ}
    (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) (hst : s ≤ t) :
    𝕋.deltaMeasure (𝕋.Icc s t) = ENNReal.ofReal (𝕋.sigma t - s) :=
  TimeScale.deltaMeasure_Icc_eq hs ht hst

/-- Lebesgue decomposition of the Guseinov measure into Lebesgue part plus right-scattered atoms. -/
theorem lebesgue_decomp_lintegral (_h𝕋 : IsUnitTimeScale 𝕋) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂𝕋.deltaMeasure =
      (∫⁻ x in (𝕋 : Set ℝ), f x) +
        ∑' t : 𝕋.rightScatteredSet, ENNReal.ofReal (𝕋.mu t.1) * f t.1 :=
  TimeScale.lintegral_deltaMeasure_eq_add_tsum 𝕋 f

/-- Hilger classification: `t ∈ 𝕋` is right-scattered iff `μ(t) > 0` (and `t ≠ 1`). -/
theorem isRightScattered_iff_mu_pos (h𝕋 : IsUnitTimeScale 𝕋) {t : ℝ} (ht : t ∈ 𝕋) :
    𝕋.IsRightScattered t ↔ 0 < 𝕋.mu t ∧ t ≠ 1 := by
  rw [TimeScale.isRightScattered_iff, TimeScale.mu_def]
  exact ⟨fun ⟨_, hlt⟩ ↦ ⟨sub_pos.mpr hlt, fun h1 ↦ by subst h1; linarith [h𝕋.sigma_one]⟩,
    fun ⟨hpos, _⟩ ↦ ⟨ht, sub_pos.mp hpos⟩⟩

/-- Hilger classification: `t ∈ 𝕋` is right-dense iff `μ(t) = 0` and `t ≠ 1`. -/
theorem isRightDense_iff_mu_eq_zero (h𝕋 : IsUnitTimeScale 𝕋) {t : ℝ} (ht : t ∈ 𝕋) :
    𝕋.IsRightDense t ↔ 𝕋.mu t = 0 ∧ t ≠ 1 := by
  rw [TimeScale.isRightDense_iff, TimeScale.mu_def]
  exact ⟨fun ⟨_, ⟨s, hs, hts⟩, hsig⟩ ↦
      ⟨sub_eq_zero.mpr hsig, fun h1 ↦ by subst h1; linarith [(h𝕋.subset_Icc hs).2]⟩,
    fun ⟨hmu, hne⟩ ↦
      ⟨ht, ⟨1, h𝕋.one_mem, lt_of_le_of_ne (h𝕋.subset_Icc ht).2 hne⟩, sub_eq_zero.mp hmu⟩⟩

/-- Hilger classification: `t ∈ 𝕋` is left-scattered iff `ρ(t) < t` (and `t ≠ 0`). -/
theorem isLeftScattered_iff_rho_lt (h𝕋 : IsUnitTimeScale 𝕋) {t : ℝ} (ht : t ∈ 𝕋) :
    𝕋.IsLeftScattered t ↔ 𝕋.rho t < t ∧ t ≠ 0 := by
  rw [TimeScale.isLeftScattered_iff]
  exact ⟨fun ⟨_, hlt⟩ ↦ ⟨hlt, fun h0 ↦ by subst h0; linarith [h𝕋.rho_zero]⟩,
    fun ⟨hlt, _⟩ ↦ ⟨ht, hlt⟩⟩

/-- Hilger classification: `t ∈ 𝕋` is left-dense iff `ρ(t) = t` and `t ≠ 0`. -/
theorem isLeftDense_iff_rho_eq (h𝕋 : IsUnitTimeScale 𝕋) {t : ℝ} (ht : t ∈ 𝕋) :
    𝕋.IsLeftDense t ↔ 𝕋.rho t = t ∧ t ≠ 0 := by
  rw [TimeScale.isLeftDense_iff]
  exact ⟨fun ⟨_, ⟨s, hs, hst⟩, hrho⟩ ↦
      ⟨hrho, fun h0 ↦ by subst h0; linarith [(h𝕋.subset_Icc hs).1]⟩,
    fun ⟨hrho, hne⟩ ↦
      ⟨ht, ⟨0, h𝕋.zero_mem, lt_of_le_of_ne (h𝕋.subset_Icc ht).1 hne.symm⟩, hrho⟩⟩

end IsUnitTimeScale

/-! ### 2. Canonical Path Space `C_𝕋`, Restriction `J`, and Sampled Wiener Measure (Section 2.2) -/

/-- The canonical Banach space `C_𝕋` of continuous real-valued paths on `𝕋` vanishing at `0`. -/
abbrev ZeroPathSpace (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) : Type :=
  ZeroPath 𝕋 h𝕋.t0

/-- Continuous linear evaluation functional `ω ↦ ω(t)` on `ZeroPathSpace 𝕋 h𝕋`. -/
def evalMap (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) : ZeroPathSpace 𝕋 h𝕋 →L[ℝ] ℝ :=
  ZeroPath.evalCLM 𝕋 h𝕋.t0 t

/-- Evaluation formula for `evalMap`. -/
@[simp, grind =]
theorem evalMap_apply (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋)
    (ω : ZeroPathSpace 𝕋 h𝕋) : evalMap 𝕋 h𝕋 t ω = (ω : C(𝕋, ℝ)) t :=
  ZeroPath.evalCLM_apply 𝕋 h𝕋.t0 t ω

/-- Pointwise evaluation `ω ↦ ω(t)` is continuous on `ZeroPathSpace 𝕋 h𝕋`. -/
theorem continuous_eval_zeroPath (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) :
    Continuous (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t) := by
  simpa only [← evalMap_apply 𝕋 h𝕋 t] using (evalMap 𝕋 h𝕋 t).continuous

/-- The continuous linear restriction operator `J : C₀([0, 1]) →L[ℝ] C_𝕋`. -/
noncomputable def restrictMap (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    ZeroPathUnitInterval →L[ℝ] ZeroPathSpace 𝕋 h𝕋 :=
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  ZeroPath.precomp h𝕋.toUnitInterval h𝕋.toUnitInterval_t0

/-- Pointwise evaluation formula for `restrictMap`. -/
@[simp, grind =]
theorem restrictMap_apply (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (ω : ZeroPathUnitInterval) (t : 𝕋) :
    (restrictMap 𝕋 h𝕋 ω : C(𝕋, ℝ)) t = (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval t) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  exact ZeroPath.precomp_apply h𝕋.toUnitInterval h𝕋.toUnitInterval_t0 ω t

/-- The restriction operator `restrictMap` is a contraction. -/
theorem norm_restrictMap_le (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) [CompactSpace 𝕋]
    (ω : ZeroPathUnitInterval) : ‖restrictMap 𝕋 h𝕋 ω‖ ≤ ‖ω‖ := by
  rw [ZeroPath.norm_def, ZeroPath.norm_def]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
  rw [restrictMap_apply]
  exact ContinuousMap.norm_coe_le_norm (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval t)

/-- The restriction operator `restrictMap : C₀([0, 1]) → C_𝕋` is surjective by Tietze extension. -/
theorem restrictMap_surjective (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    Function.Surjective (restrictMap 𝕋 h𝕋) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  have hinj : Function.Injective h𝕋.toUnitInterval := fun s t h ↦
    Subtype.ext (show (s : ℝ) = (t : ℝ) from congrArg (fun x : unitInterval ↦ (x : ℝ)) h)
  have hclosed : IsClosedEmbedding h𝕋.toUnitInterval :=
    h𝕋.toUnitInterval.continuous.isClosedEmbedding hinj
  intro ω
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension hclosed (ω : C(𝕋, ℝ))
  have hg0 : g 0 = 0 := by
    have := congrArg (fun f : C(𝕋, ℝ) ↦ f h𝕋.t0) hg
    simpa [h𝕋.toUnitInterval_t0, ZeroPath.coe_apply_base] using this
  refine ⟨⟨g, (mem_zeroPathSubmodule_iff (T := unitInterval) (t₀ := 0)).2 hg0⟩, ?_⟩
  ext t
  have := congrArg (fun f : C(𝕋, ℝ) ↦ f t) hg
  simpa [restrictMap_apply] using this

/-- The sampled Wiener measure `μ_𝕋 := J_* μ_W` on `ZeroPathSpace 𝕋 h𝕋`. -/
noncomputable def sampledWienerMeasure (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    Measure (ZeroPathSpace 𝕋 h𝕋) :=
  stdWienerZeroMeasure.map (restrictMap 𝕋 h𝕋)

/-- Definitional formula for `sampledWienerMeasure`. -/
theorem sampledWienerMeasure_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    sampledWienerMeasure 𝕋 h𝕋 = stdWienerZeroMeasure.map (restrictMap 𝕋 h𝕋) := by rfl

scoped instance isProbabilityMeasure_sampledWienerMeasure
    (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    IsProbabilityMeasure (sampledWienerMeasure 𝕋 h𝕋) :=
  (Measure.isProbabilityMeasure_map_iff
    (restrictMap 𝕋 h𝕋).continuous.measurable.aemeasurable).2 inferInstance

/-- Under `sampledWienerMeasure`, evaluation at `t : 𝕋` is centered Gaussian with variance `t`. -/
theorem hasLaw_eval_sampledWienerMeasure (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) :
    HasLaw (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t)
      (gaussianReal 0 ⟨t.1, (h𝕋.mem_unitInterval t).1⟩) (sampledWienerMeasure 𝕋 h𝕋) where
  aemeasurable := (continuous_eval_zeroPath 𝕋 h𝕋 t).measurable.aemeasurable
  map_eq := by
    rw [sampledWienerMeasure_def, Measure.map_map (continuous_eval_zeroPath 𝕋 h𝕋 t).measurable
      (restrictMap 𝕋 h𝕋).continuous.measurable]
    have hcomp : ((fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t) ∘ restrictMap 𝕋 h𝕋) =
        fun ω : ZeroPathUnitInterval ↦ (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval t) := by
      funext ω; exact restrictMap_apply 𝕋 h𝕋 ω t
    rw [hcomp]
    exact (hasLaw_eval_stdWienerZeroMeasure (h𝕋.toUnitInterval t)).map_eq

/-- Under `sampledWienerMeasure`, increments `ω(t) - ω(s)` for `s ≤ t` are centered Gaussian
with variance `t - s`. -/
theorem hasLaw_sub_eval_sampledWienerMeasure (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {s t : 𝕋} (hst : s ≤ t) :
    HasLaw (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t - (ω : C(𝕋, ℝ)) s)
      (gaussianReal 0 ⟨t.1 - s.1, sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst)⟩)
      (sampledWienerMeasure 𝕋 h𝕋) where
  aemeasurable :=
    ((continuous_eval_zeroPath 𝕋 h𝕋 t).sub
      (continuous_eval_zeroPath 𝕋 h𝕋 s)).measurable.aemeasurable
  map_eq := by
    have hmeas : Measurable (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t - (ω : C(𝕋, ℝ)) s) :=
      ((continuous_eval_zeroPath 𝕋 h𝕋 t).sub (continuous_eval_zeroPath 𝕋 h𝕋 s)).measurable
    rw [sampledWienerMeasure_def, Measure.map_map hmeas (restrictMap 𝕋 h𝕋).continuous.measurable]
    have hcomp : ((fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t - (ω : C(𝕋, ℝ)) s) ∘
          restrictMap 𝕋 h𝕋) =
        fun ω : ZeroPathUnitInterval ↦
          (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval t) -
            (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval s) := by
      funext ω; simp [restrictMap_apply]
    rw [hcomp]
    exact (hasLaw_sub_eval_stdWienerZeroMeasure (h𝕋.monotone_toUnitInterval hst)).map_eq

/-- Under `sampledWienerMeasure`, for `s ≤ t` and a finite subset `J ⊆ [0, s]_𝕋`, the increment
`ω(t) - ω(s)` is independent of the path evaluations on `J`. -/
theorem indepFun_sub_eval_evalFinset_sampledWienerMeasure (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {s t : 𝕋} (hst : s ≤ t) (J : Finset 𝕋) (hJs : ∀ u ∈ J, u ≤ s) :
    IndepFun
      (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t - (ω : C(𝕋, ℝ)) s)
      (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ ContinuousMap.evalFinset J (ω : C(𝕋, ℝ)))
      (sampledWienerMeasure 𝕋 h𝕋) := by
  have h1 : Measurable (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t - (ω : C(𝕋, ℝ)) s) :=
    ((continuous_eval_zeroPath 𝕋 h𝕋 t).sub (continuous_eval_zeroPath 𝕋 h𝕋 s)).measurable
  have h2 : Measurable (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ ContinuousMap.evalFinset J (ω : C(𝕋, ℝ))) :=
    (ContinuousMap.measurable_evalFinset J).comp continuous_subtype_val.measurable
  classical
  let K : Finset unitInterval := J.image h𝕋.toUnitInterval
  have hKs : ∀ u ∈ K, u ≤ h𝕋.toUnitInterval s := fun u hu ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact h𝕋.monotone_toUnitInterval (hJs v hv)
  let proj : (K → ℝ) → (J → ℝ) := fun f u ↦
    f ⟨h𝕋.toUnitInterval u.1, Finset.mem_image_of_mem _ u.2⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hind' := (indepFun_sub_eval_evalFinset_stdWienerZeroMeasure
    (h𝕋.monotone_toUnitInterval hst) K hKs).comp measurable_id hproj
  have hmeasK : Measurable (fun ω : ZeroPathUnitInterval ↦
      ContinuousMap.evalFinset K (ω : C(unitInterval, ℝ))) :=
    (ContinuousMap.measurable_evalFinset K).comp continuous_subtype_val.measurable
  have hmeas1 : Measurable (fun ω : ZeroPathUnitInterval ↦
      (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval t) -
        (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval s)) := by
    have hsub : (fun ω : ZeroPathUnitInterval ↦
        (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval t) -
          (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval s)) =
        fun ω ↦ ZeroPath.evalCLM unitInterval 0 (h𝕋.toUnitInterval t) ω -
          ZeroPath.evalCLM unitInterval 0 (h𝕋.toUnitInterval s) ω :=
      funext fun ω ↦ by simp [ZeroPath.evalCLM_apply]
    exact hsub ▸ ((ZeroPath.evalCLM unitInterval 0 (h𝕋.toUnitInterval t)).continuous.sub
      (ZeroPath.evalCLM unitInterval 0 (h𝕋.toUnitInterval s)).continuous).measurable
  rw [indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable,
    sampledWienerMeasure_def,
    Measure.map_map (h1.prodMk h2) (restrictMap 𝕋 h𝕋).continuous.measurable,
    Measure.map_map h1 (restrictMap 𝕋 h𝕋).continuous.measurable,
    Measure.map_map h2 (restrictMap 𝕋 h𝕋).continuous.measurable]
  have hcomp1 : ((fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t - (ω : C(𝕋, ℝ)) s) ∘
        restrictMap 𝕋 h𝕋) = id ∘ fun ω : ZeroPathUnitInterval ↦
          (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval t) -
            (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval s) :=
    funext fun ω ↦ by simp [restrictMap_apply]
  have hcomp2 : ((fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ ContinuousMap.evalFinset J (ω : C(𝕋, ℝ))) ∘
        restrictMap 𝕋 h𝕋) =
      proj ∘ fun ω : ZeroPathUnitInterval ↦ ContinuousMap.evalFinset K (ω : C(unitInterval, ℝ)) :=
    funext fun ω ↦ funext fun u ↦ by simp [proj, ContinuousMap.evalFinset_apply, restrictMap_apply]
  have hcomp12 : ((fun a : ZeroPathSpace 𝕋 h𝕋 ↦
        ((a : C(𝕋, ℝ)) t - (a : C(𝕋, ℝ)) s, ContinuousMap.evalFinset J (a : C(𝕋, ℝ)))) ∘
        restrictMap 𝕋 h𝕋) =
      fun ω : ZeroPathUnitInterval ↦
        ((id ∘ fun ω : ZeroPathUnitInterval ↦ (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval t) -
            (ω : C(unitInterval, ℝ)) (h𝕋.toUnitInterval s)) ω,
          (proj ∘ fun ω : ZeroPathUnitInterval ↦
            ContinuousMap.evalFinset K (ω : C(unitInterval, ℝ))) ω) :=
    funext fun ω ↦ Prod.ext (congrFun hcomp1 ω) (congrFun hcomp2 ω)
  rw [hcomp12, hcomp1, hcomp2]
  exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_id.comp hmeas1).aemeasurable
    (hproj.comp hmeasK).aemeasurable).mp hind'

private lemma map_evalFinset_eq_of_fidi {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    {μ ν : Measure (ZeroPathSpace 𝕋 h𝕋)}
    (hfidi : ∀ (n : ℕ) (t : Fin (n + 1) → 𝕋), StrictMono t → t 0 = h𝕋.t0 →
      μ.map (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ fun i : Fin n ↦ (ω : C(𝕋, ℝ)) (t i.succ)) =
        ν.map (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ fun i : Fin n ↦ (ω : C(𝕋, ℝ)) (t i.succ)))
    (F : Finset 𝕋) :
    μ.map (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ ContinuousMap.evalFinset F (ω : C(𝕋, ℝ))) =
      ν.map (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ ContinuousMap.evalFinset F (ω : C(𝕋, ℝ))) := by
  classical
  let J : Finset 𝕋 := F.erase h𝕋.t0
  let n : ℕ := J.card
  let e : Fin n ≃o J := J.orderIsoOfFin rfl
  let t : Fin (n + 1) → 𝕋 := Fin.cases h𝕋.t0 (fun i ↦ (e i).1)
  have ht_strict : StrictMono t := by
    intro a b hab
    revert hab
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j _ ↦ ?_) b
      exact lt_of_le_of_ne (h𝕋.t0_le _) (Finset.mem_erase.mp (e j).2).1.symm
    · refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim)
        (fun j h ↦ e.strictMono (Fin.succ_lt_succ_iff.mp h)) b
  let g : (Fin n → ℝ) → (F → ℝ) := fun x u ↦
    if h : u.1 = h𝕋.t0 then 0 else x (e.symm ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩)
  have hg : Measurable g := measurable_pi_iff.mpr fun u ↦ by
    by_cases h : u.1 = h𝕋.t0
    · simp [g, h]
    · simpa [g, h] using measurable_pi_apply (e.symm ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩)
  have hf : Measurable (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ fun i : Fin n ↦ (ω : C(𝕋, ℝ)) (t i.succ)) :=
    measurable_pi_iff.mpr fun i ↦ (continuous_eval_zeroPath 𝕋 h𝕋 (t i.succ)).measurable
  have hcomp : (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ ContinuousMap.evalFinset F (ω : C(𝕋, ℝ))) =
      g ∘ (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ fun i : Fin n ↦ (ω : C(𝕋, ℝ)) (t i.succ)) := by
    funext ω u
    rw [ContinuousMap.evalFinset_apply, Function.comp_apply]
    dsimp only [g]
    split_ifs with h
    · rw [h, ZeroPath.coe_apply_base]
    · exact congrArg (ω : C(𝕋, ℝ)) (by simp [t])
  rw [hcomp, ← Measure.map_map hg hf, ← Measure.map_map hg hf, hfidi n t ht_strict rfl]

/-- Uniqueness of the sampled Wiener measure from its finite-dimensional distributions on
strictly increasing grids `0 = t₀ < t₁ < ⋯ < t_n` in `𝕋` (Section 2.2). -/
theorem sampledWienerMeasure_eq_of_fidi (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {μ : Measure (ZeroPathSpace 𝕋 h𝕋)} [IsProbabilityMeasure μ]
    (hfidi : ∀ (n : ℕ) (t : Fin (n + 1) → 𝕋), StrictMono t → t 0 = h𝕋.t0 →
      μ.map (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ fun i : Fin n ↦ (ω : C(𝕋, ℝ)) (t i.succ)) =
        (sampledWienerMeasure 𝕋 h𝕋).map
          (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ fun i : Fin n ↦ (ω : C(𝕋, ℝ)) (t i.succ))) :
    μ = sampledWienerMeasure 𝕋 h𝕋 := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  have hclosed : IsClosed (zeroPathSubmodule 𝕋 h𝕋.t0 : Set C(𝕋, ℝ)) := by
    rw [zeroPathSubmodule_def]
    exact isClosed_eq (ContinuousMap.evalCLM ℝ (M := ℝ) h𝕋.t0).continuous continuous_const
  apply (MeasurableEmbedding.subtype_coe hclosed.measurableSet).map_injective
  have : IsFiniteMeasure (μ.map (Subtype.val : ZeroPathSpace 𝕋 h𝕋 → C(𝕋, ℝ))) :=
    Measure.isFiniteMeasure_map _ _
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]
  intro F
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset F) continuous_subtype_val.measurable,
    Measure.map_map (ContinuousMap.measurable_evalFinset F) continuous_subtype_val.measurable]
  exact map_evalFinset_eq_of_fidi hfidi F

/-! ### 3. Sampled Cameron–Martin Space `H_𝕋` (Section 2.3) -/

/-- The sampled Cameron–Martin Hilbert space `H_𝕋`, represented by square-integrable delta
derivatives `deriv ∈ L²(𝕋, λ_Δ)`. -/
@[ext]
structure SampledCameronMartin (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) where
  /-- The square-integrable delta derivative on `(𝕋, λ_Δ)`. -/
  deriv : Lp ℝ 2 𝕋.deltaSubMeasure

section

variable {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}

/-- The derivative projection `SampledCameronMartin.deriv` is injective. -/
theorem SampledCameronMartin.deriv_injective :
    Function.Injective (SampledCameronMartin.deriv (𝕋 := 𝕋) (h𝕋 := h𝕋)) :=
  fun _ _ h ↦ SampledCameronMartin.ext h

/-- Zero element on `SampledCameronMartin`. -/
noncomputable scoped instance : Zero (SampledCameronMartin 𝕋 h𝕋) := ⟨⟨0⟩⟩
/-- Addition on `SampledCameronMartin`. -/
noncomputable scoped instance : Add (SampledCameronMartin 𝕋 h𝕋) := ⟨fun x y ↦ ⟨x.deriv + y.deriv⟩⟩
/-- Negation on `SampledCameronMartin`. -/
noncomputable scoped instance : Neg (SampledCameronMartin 𝕋 h𝕋) := ⟨fun x ↦ ⟨-x.deriv⟩⟩
/-- Subtraction on `SampledCameronMartin`. -/
noncomputable scoped instance : Sub (SampledCameronMartin 𝕋 h𝕋) := ⟨fun x y ↦ ⟨x.deriv - y.deriv⟩⟩
/-- Natural scalar multiplication on `SampledCameronMartin`. -/
noncomputable scoped instance : SMul ℕ (SampledCameronMartin 𝕋 h𝕋) := ⟨fun n x ↦ ⟨n • x.deriv⟩⟩
/-- Integer scalar multiplication on `SampledCameronMartin`. -/
noncomputable scoped instance : SMul ℤ (SampledCameronMartin 𝕋 h𝕋) := ⟨fun n x ↦ ⟨n • x.deriv⟩⟩
/-- Real scalar multiplication on `SampledCameronMartin`. -/
noncomputable scoped instance : SMul ℝ (SampledCameronMartin 𝕋 h𝕋) := ⟨fun c x ↦ ⟨c • x.deriv⟩⟩

/-- The derivative of `0` is `0`. -/
@[simp, grind =] theorem SampledCameronMartin.zero_deriv :
    (0 : SampledCameronMartin 𝕋 h𝕋).deriv = 0 := by rfl
/-- The derivative of a sum is the sum of derivatives. -/
@[simp, grind =] theorem SampledCameronMartin.add_deriv (h₁ h₂ : SampledCameronMartin 𝕋 h𝕋) :
    (h₁ + h₂).deriv = h₁.deriv + h₂.deriv := by rfl
/-- The derivative of a negation is the negation of the derivative. -/
@[simp, grind =] theorem SampledCameronMartin.neg_deriv (h : SampledCameronMartin 𝕋 h𝕋) :
    (-h).deriv = -h.deriv := by rfl
/-- The derivative of a difference is the difference of derivatives. -/
@[simp, grind =] theorem SampledCameronMartin.sub_deriv (h₁ h₂ : SampledCameronMartin 𝕋 h𝕋) :
    (h₁ - h₂).deriv = h₁.deriv - h₂.deriv := by rfl
/-- The derivative of a scalar multiple is the scalar multiple of the derivative. -/
@[simp, grind =] theorem SampledCameronMartin.smul_deriv (c : ℝ) (h : SampledCameronMartin 𝕋 h𝕋) :
    (c • h).deriv = c • h.deriv := by rfl

open SampledCameronMartin

/-- Additive commutative group on `SampledCameronMartin`. -/
noncomputable scoped instance : AddCommGroup (SampledCameronMartin 𝕋 h𝕋) :=
  deriv_injective.addCommGroup deriv zero_deriv add_deriv neg_deriv sub_deriv
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Normed additive commutative group on `SampledCameronMartin`. -/
noncomputable scoped instance : NormedAddCommGroup (SampledCameronMartin 𝕋 h𝕋) :=
  NormedAddCommGroup.induced (SampledCameronMartin 𝕋 h𝕋) (Lp ℝ 2 𝕋.deltaSubMeasure)
    (AddMonoidHom.mk' deriv add_deriv) deriv_injective

/-- The norm on `SampledCameronMartin 𝕋 h𝕋` is the `L²(λ_Δ)` norm of its derivative. -/
theorem SampledCameronMartin.norm_def (h : SampledCameronMartin 𝕋 h𝕋) : ‖h‖ = ‖h.deriv‖ := by rfl

/-- Real module structure on `SampledCameronMartin`. -/
noncomputable scoped instance : Module ℝ (SampledCameronMartin 𝕋 h𝕋) :=
  deriv_injective.module ℝ (AddMonoidHom.mk' deriv add_deriv) smul_deriv

/-- Real normed space structure on `SampledCameronMartin`. -/
noncomputable scoped instance : NormedSpace ℝ (SampledCameronMartin 𝕋 h𝕋) where
  norm_smul_le c h := by rw [norm_def, norm_def, smul_deriv]; exact norm_smul_le c h.deriv

/-- Real inner product on `SampledCameronMartin`. -/
noncomputable scoped instance : Inner ℝ (SampledCameronMartin 𝕋 h𝕋) :=
  ⟨fun x y ↦ ⟪x.deriv, y.deriv⟫⟩

/-- The inner product on `SampledCameronMartin 𝕋 h𝕋` is the `L²(λ_Δ)` inner product. -/
theorem SampledCameronMartin.inner_def (h₁ h₂ : SampledCameronMartin 𝕋 h𝕋) :
    ⟪h₁, h₂⟫ = ⟪h₁.deriv, h₂.deriv⟫ := by rfl

/-- Real inner product space structure on `SampledCameronMartin`. -/
noncomputable scoped instance : InnerProductSpace ℝ (SampledCameronMartin 𝕋 h𝕋) where
  norm_sq_eq_re_inner x := by
    rw [norm_def, inner_def]; exact InnerProductSpace.norm_sq_eq_re_inner x.deriv
  conj_inner_symm x y := by
    rw [inner_def, inner_def]; exact InnerProductSpace.conj_inner_symm x.deriv y.deriv
  add_left x y z := by
    rw [inner_def, inner_def, inner_def, add_deriv]
    exact InnerProductSpace.add_left x.deriv y.deriv z.deriv
  smul_left x y r := by
    rw [inner_def, inner_def, smul_deriv]; exact InnerProductSpace.smul_left x.deriv y.deriv r

/-- The canonical linear isometry `SampledCameronMartin 𝕋 h𝕋 ≃ₗᵢ[ℝ] L²(𝕋, λ_Δ)`. -/
noncomputable def SampledCameronMartin.derivEquiv (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    SampledCameronMartin 𝕋 h𝕋 ≃ₗᵢ[ℝ] Lp ℝ 2 𝕋.deltaSubMeasure where
  toFun := deriv
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := add_deriv
  map_smul' := smul_deriv
  norm_map' h := (norm_def h).symm

/-- Application formula for `derivEquiv`. -/
@[simp, grind =]
theorem SampledCameronMartin.derivEquiv_apply (h : SampledCameronMartin 𝕋 h𝕋) :
    derivEquiv 𝕋 h𝕋 h = h.deriv := by rfl

/-- Inverse application formula for `derivEquiv`. -/
@[simp, grind =]
theorem SampledCameronMartin.derivEquiv_symm_apply (g : Lp ℝ 2 𝕋.deltaSubMeasure) :
    (derivEquiv 𝕋 h𝕋).symm g = ⟨g⟩ := by rfl

scoped instance instCompleteSpaceSampledCameronMartin :
    CompleteSpace (SampledCameronMartin 𝕋 h𝕋) :=
  (derivEquiv 𝕋 h𝕋).toIsometryEquiv.completeSpace_iff.2 inferInstance

scoped instance instSecondCountableTopologySampledCameronMartin :
    SecondCountableTopology (SampledCameronMartin 𝕋 h𝕋) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  exact (derivEquiv 𝕋 h𝕋).toHomeomorph.isInducing.secondCountableTopology

namespace SampledCameronMartin

/-- The inner product equals the integral of the product of derivatives with respect to `λ_Δ`. -/
theorem inner_eq_integral (h₁ h₂ : SampledCameronMartin 𝕋 h𝕋) :
    ⟪h₁, h₂⟫ = ∫ s : 𝕋, h₁.deriv s * h₂.deriv s ∂𝕋.deltaSubMeasure := by
  rw [inner_def, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [mul_comm])

/-- The squared norm equals the integral of the squared derivative with respect to `λ_Δ`. -/
theorem norm_sq_eq_integral (h : SampledCameronMartin 𝕋 h𝕋) :
    ‖h‖ ^ 2 = ∫ s : 𝕋, (h.deriv s) ^ 2 ∂𝕋.deltaSubMeasure := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]; simp_rw [sq]

private noncomputable def indIcoLp (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (a b : 𝕋) :
    Lp ℝ 2 𝕋.deltaSubMeasure :=
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  indicatorConstLp 2 (s := Set.Ico a b) measurableSet_Ico (measure_ne_top _ _) (1 : ℝ)

private lemma inner_indIcoLp (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (a b : 𝕋)
    (g : Lp ℝ 2 𝕋.deltaSubMeasure) :
    ⟪indIcoLp 𝕋 h𝕋 a b, g⟫ = ∫ s in Set.Ico a b, g s ∂𝕋.deltaSubMeasure := by
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  rw [L2.inner_def]
  have h_ae : (fun s : 𝕋 ↦ ⟪(indIcoLp 𝕋 h𝕋 a b : 𝕋 → ℝ) s, g s⟫) =ᵐ[𝕋.deltaSubMeasure]
      Set.indicator (Set.Ico a b) (fun s ↦ g s) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := 𝕋.deltaSubMeasure)
      (s := Set.Ico a b) (hs := measurableSet_Ico) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
      with s hs
    change ⟪(indicatorConstLp 2 (s := Set.Ico a b) measurableSet_Ico (measure_ne_top _ _)
      (1 : ℝ) : 𝕋 → ℝ) s, g s⟫ = (Set.Ico a b).indicator (fun s ↦ g s) s
    rw [hs]; by_cases hmem : s ∈ Set.Ico a b <;> simp [hmem]
  rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ico]

private lemma norm_indIcoLp (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) {a b : 𝕋} (hab : a ≤ b) :
    ‖indIcoLp 𝕋 h𝕋 a b‖ = Real.sqrt (b.1 - a.1) := by
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  have hsq : ‖indIcoLp 𝕋 h𝕋 a b‖ ^ 2 = b.1 - a.1 := by
    rw [← real_inner_self_eq_norm_sq, inner_indIcoLp]
    have h_ae : (indIcoLp 𝕋 h𝕋 a b : 𝕋 → ℝ) =ᵐ[𝕋.deltaSubMeasure.restrict (Set.Ico a b)]
        fun _ ↦ (1 : ℝ) := by
      have h1 := indicatorConstLp_coeFn (p := 2) (μ := 𝕋.deltaSubMeasure)
        (s := Set.Ico a b) (hs := measurableSet_Ico) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ico] with s hs hmem
      change (indicatorConstLp 2 (s := Set.Ico a b) measurableSet_Ico (measure_ne_top _ _)
        (1 : ℝ) : 𝕋 → ℝ) s = 1
      simp [hs, hmem]
    rw [integral_congr_ae h_ae, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      TimeScale.deltaSubMeasure_Ico_eq,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma abs_setIntegral_Ico_deriv_le (h : SampledCameronMartin 𝕋 h𝕋) {a b : 𝕋}
    (hab : a ≤ b) :
    |∫ s in Set.Ico a b, h.deriv s ∂𝕋.deltaSubMeasure| ≤ Real.sqrt (b.1 - a.1) * ‖h‖ := by
  rw [← inner_indIcoLp 𝕋 h𝕋 a b h.deriv, ← norm_indIcoLp 𝕋 h𝕋 hab, norm_def]
  exact abs_real_inner_le_norm (indIcoLp 𝕋 h𝕋 a b) h.deriv

private lemma integrable_deriv (h : SampledCameronMartin 𝕋 h𝕋) :
    Integrable (h.deriv : 𝕋 → ℝ) 𝕋.deltaSubMeasure := by
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  exact ((Lp.memLp h.deriv).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable (by norm_num)

private lemma setIntegral_Ico_sub (h : SampledCameronMartin 𝕋 h𝕋) {s t : 𝕋} (hst : s ≤ t) :
    (∫ u in Set.Ico h𝕋.t0 t, h.deriv u ∂𝕋.deltaSubMeasure) -
      (∫ u in Set.Ico h𝕋.t0 s, h.deriv u ∂𝕋.deltaSubMeasure) =
        ∫ u in Set.Ico s t, h.deriv u ∂𝕋.deltaSubMeasure := by
  have hint := integrable_deriv h
  have hunion : Set.Ico h𝕋.t0 t = Set.Ico h𝕋.t0 s ∪ Set.Ico s t :=
    (Set.Ico_union_Ico_eq_Ico (h𝕋.t0_le s) hst).symm
  have hdisj : Disjoint (Set.Ico h𝕋.t0 s) (Set.Ico s t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
  rw [hunion, setIntegral_union hdisj measurableSet_Ico hint.integrableOn hint.integrableOn,
    add_sub_cancel_left]

private lemma abs_setIntegral_Ico_sub_le (h : SampledCameronMartin 𝕋 h𝕋) (s t : 𝕋) :
    |(∫ u in Set.Ico h𝕋.t0 t, h.deriv u ∂𝕋.deltaSubMeasure) -
      (∫ u in Set.Ico h𝕋.t0 s, h.deriv u ∂𝕋.deltaSubMeasure)| ≤
        Real.sqrt |t.1 - s.1| * ‖h‖ := by
  rcases le_total s t with hst | hts
  · rw [setIntegral_Ico_sub h hst, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst))]
    exact abs_setIntegral_Ico_deriv_le h hst
  · rw [abs_sub_comm, setIntegral_Ico_sub h hts, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hts))]
    exact abs_setIntegral_Ico_deriv_le h hts

private lemma continuous_setIntegral_Ico_deriv (h : SampledCameronMartin 𝕋 h𝕋) :
    Continuous (fun t : 𝕋 ↦ ∫ u in Set.Ico h𝕋.t0 t, h.deriv u ∂𝕋.deltaSubMeasure) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  refine ⟨(ε / (‖h‖ + 1)) ^ 2, by positivity, fun t hts ↦ ?_⟩
  rw [Real.dist_eq]
  have hdist : |t.1 - s.1| < (ε / (‖h‖ + 1)) ^ 2 := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hts
  calc
    |(∫ u in Set.Ico h𝕋.t0 t, h.deriv u ∂𝕋.deltaSubMeasure) -
        (∫ u in Set.Ico h𝕋.t0 s, h.deriv u ∂𝕋.deltaSubMeasure)|
      ≤ Real.sqrt |t.1 - s.1| * ‖h‖ := abs_setIntegral_Ico_sub_le h s t
    _ ≤ Real.sqrt ((ε / (‖h‖ + 1)) ^ 2) * ‖h‖ := by gcongr
    _ = (ε / (‖h‖ + 1)) * ‖h‖ := by rw [Real.sqrt_sq (by positivity)]
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg h]

/-- The canonical continuous linear embedding `H_𝕋 →L[ℝ] C_𝕋` sending `h` to
`t ↦ ∫_{[0, t)_𝕋} h^Δ(s) λ_Δ(ds)`. -/
noncomputable def toZeroPath (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    SampledCameronMartin 𝕋 h𝕋 →L[ℝ] ZeroPathSpace 𝕋 h𝕋 :=
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  LinearMap.mkContinuous
    ({ toFun := fun h ↦
        ⟨⟨fun t ↦ ∫ s in Set.Ico h𝕋.t0 t, h.deriv s ∂𝕋.deltaSubMeasure,
          continuous_setIntegral_Ico_deriv h⟩, by simp [mem_zeroPathSubmodule_iff]⟩
       map_add' := fun h₁ h₂ ↦ by
        ext t
        change (∫ s in Set.Ico h𝕋.t0 t, (h₁ + h₂).deriv s ∂𝕋.deltaSubMeasure) =
          (∫ s in Set.Ico h𝕋.t0 t, h₁.deriv s ∂𝕋.deltaSubMeasure) +
            (∫ s in Set.Ico h𝕋.t0 t, h₂.deriv s ∂𝕋.deltaSubMeasure)
        rw [← inner_indIcoLp 𝕋 h𝕋, ← inner_indIcoLp 𝕋 h𝕋, ← inner_indIcoLp 𝕋 h𝕋, add_deriv,
          inner_add_right]
       map_smul' := fun c h ↦ by
        ext t
        change (∫ s in Set.Ico h𝕋.t0 t, (c • h).deriv s ∂𝕋.deltaSubMeasure) =
          c * (∫ s in Set.Ico h𝕋.t0 t, h.deriv s ∂𝕋.deltaSubMeasure)
        rw [← inner_indIcoLp 𝕋 h𝕋, ← inner_indIcoLp 𝕋 h𝕋, smul_deriv, inner_smul_right] } :
      SampledCameronMartin 𝕋 h𝕋 →ₗ[ℝ] ZeroPathSpace 𝕋 h𝕋)
    1
    (fun h ↦ by
      rw [one_mul, ZeroPath.norm_def]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
      change |∫ s in Set.Ico h𝕋.t0 t, h.deriv s ∂𝕋.deltaSubMeasure| ≤ ‖h‖
      calc
        |∫ s in Set.Ico h𝕋.t0 t, h.deriv s ∂𝕋.deltaSubMeasure|
          ≤ Real.sqrt (t.1 - 0) * ‖h‖ := abs_setIntegral_Ico_deriv_le h (h𝕋.t0_le t)
        _ ≤ Real.sqrt 1 * ‖h‖ := by gcongr; linarith [(h𝕋.mem_unitInterval t).2]
        _ = ‖h‖ := by simp)

/-- Pointwise evaluation formula for `SampledCameronMartin.toZeroPath`. -/
@[simp, grind =]
theorem toZeroPath_apply (h : SampledCameronMartin 𝕋 h𝕋) (t : 𝕋) :
    (toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) t = ∫ s in Set.Ico h𝕋.t0 t, h.deriv s ∂𝕋.deltaSubMeasure := by
  rfl

/-- Increment integral formula for `SampledCameronMartin.toZeroPath`. -/
theorem toZeroPath_sub_apply (h : SampledCameronMartin 𝕋 h𝕋) {s t : 𝕋} (hst : s ≤ t) :
    (toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) t - (toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) s =
      ∫ u in Set.Ico s t, h.deriv u ∂𝕋.deltaSubMeasure :=
  setIntegral_Ico_sub h hst

/-- `1/2`-Hölder continuity bound for sampled Cameron–Martin paths. -/
theorem abs_toZeroPath_sub_le (h : SampledCameronMartin 𝕋 h𝕋) (s t : 𝕋) :
    |(toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) t - (toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) s| ≤
      Real.sqrt |t.1 - s.1| * ‖h‖ :=
  abs_setIntegral_Ico_sub_le h s t

/-- Uniform norm bound `‖toZeroPath h‖ ≤ ‖h‖`. -/
theorem norm_toZeroPath_le (h : SampledCameronMartin 𝕋 h𝕋) [CompactSpace 𝕋] :
    ‖toZeroPath 𝕋 h𝕋 h‖ ≤ ‖h‖ := by
  rw [ZeroPath.norm_def]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
  rw [Real.norm_eq_abs, toZeroPath_apply]
  have h1 := abs_setIntegral_Ico_deriv_le h (h𝕋.t0_le t)
  have h2 : Real.sqrt (t.1 - 0) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [(h𝕋.mem_unitInterval t).2])
  exact h1.trans (mul_le_of_le_one_left (norm_nonneg h) h2)

private lemma preimage_Iio_eq_Ico_or_univ (h𝕋 : IsUnitTimeScale 𝕋) (b : ℝ) :
    (Subtype.val ⁻¹' Set.Iio b : Set 𝕋) = ∅ ∨
      (Subtype.val ⁻¹' Set.Iio b : Set 𝕋) = Set.univ ∨
      ∃ t : 𝕋, (Subtype.val ⁻¹' Set.Iio b : Set 𝕋) = Set.Ico h𝕋.t0 t := by
  by_cases hb0 : b ≤ 0
  · left; ext s; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
    linarith [(h𝕋.mem_unitInterval s).1]
  · push Not at hb0
    by_cases hb1 : 1 < b
    · right; left; ext s; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
      linarith [(h𝕋.mem_unitInterval s).2]
    · push Not at hb1; right; right
      by_cases hmem : b ∈ 𝕋
      · exact ⟨⟨b, hmem⟩, by
          ext s; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ico]
          exact ⟨fun h ↦ ⟨h𝕋.t0_le s, h⟩, fun h ↦ h.2⟩⟩
      · have hsig_mem : 𝕋.sigma b ∈ 𝕋 :=
          𝕋.sigma_mem_of_exists ⟨1, h𝕋.one_mem, lt_of_le_of_ne hb1 fun h ↦ hmem (h ▸ h𝕋.one_mem)⟩
        have hlt_sig : b < 𝕋.sigma b :=
          lt_of_le_of_ne (𝕋.le_sigma b) fun h ↦ hmem (h ▸ hsig_mem)
        refine ⟨⟨𝕋.sigma b, hsig_mem⟩, ?_⟩
        ext s; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ico]
        refine ⟨fun hs ↦ ⟨h𝕋.t0_le s, Subtype.coe_lt_coe.mp (lt_trans hs hlt_sig)⟩,
          fun ⟨_, hs⟩ ↦ ?_⟩
        by_contra hge; push Not at hge
        exact not_le_of_gt (Subtype.coe_lt_coe.mpr hs)
          (𝕋.sigma_le_of_mem_of_lt s.2 (lt_of_le_of_ne hge fun h ↦ hmem (h ▸ s.2)))

/-- The canonical embedding `SampledCameronMartin.toZeroPath` is injective. -/
theorem toZeroPath_injective (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    Function.Injective (toZeroPath 𝕋 h𝕋) := by
  have : IsProbabilityMeasure 𝕋.deltaSubMeasure := h𝕋.isProbabilityMeasure_deltaSubMeasure
  refine (injective_iff_map_eq_zero (toZeroPath 𝕋 h𝕋)).2 fun h hh ↦ ?_
  have hzero : ∀ t : 𝕋, ∫ s in Set.Ico h𝕋.t0 t, h.deriv s ∂𝕋.deltaSubMeasure = 0 := fun t ↦ by
    simpa [toZeroPath_apply] using congrArg (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t) hh
  have hzero_univ : ∫ s : 𝕋, h.deriv s ∂𝕋.deltaSubMeasure = 0 := by
    have h_ae : (Set.Ico h𝕋.t0 h𝕋.t1 : Set 𝕋) =ᵐ[𝕋.deltaSubMeasure] Set.univ := by
      have hdiff : (Set.univ \ Set.Ico h𝕋.t0 h𝕋.t1 : Set 𝕋) = {h𝕋.t1} := by
        ext s; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_Ico, true_and, Set.mem_singleton_iff]
        exact ⟨fun hs ↦ le_antisymm (h𝕋.le_t1 s) (not_lt.mp fun hlt ↦ hs ⟨h𝕋.t0_le s, hlt⟩),
          fun h ↦ by subst h; intro ⟨_, hlt⟩; exact lt_irrefl _ hlt⟩
      rw [ae_eq_set]
      refine ⟨measure_mono_null (by simp) measure_empty, ?_⟩
      rw [hdiff, TimeScale.deltaSubMeasure_singleton, h𝕋.t1_val, h𝕋.mu_one, ENNReal.ofReal_zero]
    rw [← setIntegral_univ, ← setIntegral_congr_set h_ae, hzero h𝕋.t1]
  have hzero_Iio : ∀ b : ℝ, ∫ s in Subtype.val ⁻¹' Set.Iio b, h.deriv s ∂𝕋.deltaSubMeasure = 0 := by
    intro b
    rcases preimage_Iio_eq_Ico_or_univ h𝕋 b with h1 | h2 | ⟨t, h3⟩
    · rw [h1, setIntegral_empty]
    · rw [h2, setIntegral_univ, hzero_univ]
    · rw [h3, hzero t]
  have hint : Integrable (h.deriv : 𝕋 → ℝ) 𝕋.deltaSubMeasure := integrable_deriv h
  have hzero_Ico : ∀ a b : ℝ, a < b →
      ∫ s in Subtype.val ⁻¹' Set.Ico a b, h.deriv s ∂𝕋.deltaSubMeasure = 0 := by
    intro a b hab
    have hunion : (Subtype.val ⁻¹' Set.Iio b : Set 𝕋) =
        (Subtype.val ⁻¹' Set.Iio a) ∪ (Subtype.val ⁻¹' Set.Ico a b) := by
      ext s; simp only [Set.mem_preimage, Set.mem_union, Set.mem_Iio, Set.mem_Ico]
      exact ⟨fun hlt ↦ if ha : s.1 < a then Or.inl ha else Or.inr ⟨not_lt.mp ha, hlt⟩,
        fun h ↦ h.elim (fun ha ↦ lt_trans ha hab) (fun hb ↦ hb.2)⟩
    have hdisj : Disjoint (Subtype.val ⁻¹' Set.Iio a : Set 𝕋) (Subtype.val ⁻¹' Set.Ico a b) :=
      Set.disjoint_left.mpr fun _ hsa hsb ↦ not_le_of_gt hsa hsb.1
    have hsum := setIntegral_union hdisj
      (measurableSet_Ico.preimage continuous_subtype_val.measurable)
      hint.integrableOn hint.integrableOn
    rw [← hunion, hzero_Iio b, hzero_Iio a, zero_add] at hsum; exact hsum.symm
  let μ := 𝕋.deltaSubMeasure
  let gPos : 𝕋 → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (max (h.deriv s) 0)
  let gNeg : 𝕋 → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (max (-h.deriv s) 0)
  have hgPos_int : Integrable (fun s ↦ max (h.deriv s) 0) μ := hint.pos_part
  have hgNeg_int : Integrable (fun s ↦ max (-h.deriv s) 0) μ := hint.neg.pos_part
  have hgPos_fin : ∫⁻ s, gPos s ∂μ ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgPos_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top.ne
  have hgNeg_fin : ∫⁻ s, gNeg s ∂μ ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgNeg_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top.ne
  have : IsFiniteMeasure (μ.withDensity gPos) := isFiniteMeasure_withDensity hgPos_fin
  have : IsFiniteMeasure (μ.withDensity gNeg) := isFiniteMeasure_withDensity hgNeg_fin
  have hset_eq : ∀ S : Set 𝕋, MeasurableSet S → (∫ s in S, h.deriv s ∂μ = 0) →
      (μ.withDensity gPos) S = (μ.withDensity gNeg) S := fun S hS h0 ↦ by
    rw [withDensity_apply _ hS, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hgPos_int.integrableOn
        (ae_of_all _ fun _ ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hgNeg_int.integrableOn
        (ae_of_all _ fun _ ↦ le_max_right _ _)]
    congr 1; apply sub_eq_zero.mp
    rw [← integral_sub hgPos_int.integrableOn hgNeg_int.integrableOn]
    refine (integral_congr_ae (ae_of_all _ fun s ↦ ?_)).trans h0
    rcases le_total (h.deriv s) 0 with hs | hs
    · simp [max_eq_right hs, max_eq_left (neg_nonneg.2 hs)]
    · simp [max_eq_left hs, max_eq_right (neg_nonpos.2 hs)]
  have hμ_eq : μ.withDensity gPos = μ.withDensity gNeg := by
    apply (MeasurableEmbedding.subtype_coe 𝕋.isClosed.measurableSet).map_injective
    have : IsFiniteMeasure ((μ.withDensity gPos).map Subtype.val) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ((μ.withDensity gNeg).map Subtype.val) := Measure.isFiniteMeasure_map _ _
    refine Measure.ext_of_Ico_finite _ _ ?_ fun a b hab ↦ ?_
    · rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
        Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, Set.preimage_univ]
      exact hset_eq Set.univ MeasurableSet.univ (by rw [setIntegral_univ]; exact hzero_univ)
    · rw [Measure.map_apply continuous_subtype_val.measurable measurableSet_Ico,
        Measure.map_apply continuous_subtype_val.measurable measurableSet_Ico]
      exact hset_eq _ (measurableSet_Ico.preimage continuous_subtype_val.measurable)
        (hzero_Ico a b hab)
  have hae_g : gPos =ᵐ[μ] gNeg :=
    (withDensity_eq_iff hgPos_int.aemeasurable.ennreal_ofReal
      hgNeg_int.aemeasurable.ennreal_ofReal hgPos_fin).1 hμ_eq
  ext1; refine Lp.ext ?_
  filter_upwards [hae_g, Lp.coeFn_zero ℝ 2 μ] with s hs h0
  have hmax : max (h.deriv s) 0 = max (-h.deriv s) 0 :=
    (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).1 hs
  rw [zero_deriv, h0, Pi.zero_apply]
  rcases le_total (h.deriv s) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (neg_nonneg.2 hle)] at hmax; linarith
  · rw [max_eq_left hge, max_eq_right (neg_nonpos.2 hge)] at hmax; linarith

/-- The Hilger delta difference quotient `(h(σ(t)) - h(t)) / μ(t)` at `t : 𝕋`. -/
noncomputable def derivAtRS (h : SampledCameronMartin 𝕋 h𝕋) (t : 𝕋) : ℝ :=
  ((toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩ -
    (toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) t) / 𝕋.mu t.1

/-- Definitional formula for `SampledCameronMartin.derivAtRS`. -/
theorem derivAtRS_def (h : SampledCameronMartin 𝕋 h𝕋) (t : 𝕋) :
    h.derivAtRS t =
      ((toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩ -
        (toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) t) / 𝕋.mu t.1 := by rfl

/-- The delta derivative evaluation `h ↦ derivAtRS h t` as a continuous linear functional. -/
noncomputable def derivAtRSCLM (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) (t : 𝕋) :
    SampledCameronMartin 𝕋 h𝕋 →L[ℝ] ℝ :=
  (𝕋.mu t.1)⁻¹ •
    ((evalMap 𝕋 h𝕋 ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩ - evalMap 𝕋 h𝕋 t).comp (toZeroPath 𝕋 h𝕋))

/-- Evaluation formula for `derivAtRSCLM`. -/
@[simp, grind =]
theorem derivAtRSCLM_apply (h : SampledCameronMartin 𝕋 h𝕋) (t : 𝕋) :
    derivAtRSCLM 𝕋 h𝕋 t h = h.derivAtRS t := by
  simp [derivAtRSCLM, derivAtRS_def, div_eq_inv_mul]

/-- Norm bound `|h^Δ(t)| ≤ (√μ(t))⁻¹ * ‖h‖` at a right-scattered point `t : 𝕋`. -/
theorem abs_derivAtRS_le (h : SampledCameronMartin 𝕋 h𝕋) {t : 𝕋} (ht : 𝕋.IsRightScattered t.1) :
    |h.derivAtRS t| ≤ (Real.sqrt (𝕋.mu t.1))⁻¹ * ‖h‖ := by
  have hmu : 0 < 𝕋.mu t.1 := ht.mu_pos
  have hsqrt : 0 < Real.sqrt (𝕋.mu t.1) := Real.sqrt_pos.mpr hmu
  rw [derivAtRS_def, abs_div, abs_of_pos hmu]
  have hsub := abs_toZeroPath_sub_le h t ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩
  have hdiff : |(⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩ : 𝕋).1 - t.1| = 𝕋.mu t.1 := by
    rw [← TimeScale.mu_def, abs_of_pos hmu]
  rw [hdiff] at hsub
  calc
    |(toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩ -
        (toZeroPath 𝕋 h𝕋 h : C(𝕋, ℝ)) t| / 𝕋.mu t.1
      ≤ (Real.sqrt (𝕋.mu t.1) * ‖h‖) / 𝕋.mu t.1 := div_le_div_of_nonneg_right hsub hmu.le
    _ = (Real.sqrt (𝕋.mu t.1) / (Real.sqrt (𝕋.mu t.1) * Real.sqrt (𝕋.mu t.1))) * ‖h‖ := by
        rw [Real.mul_self_sqrt hmu.le, mul_div_right_comm]
    _ = (Real.sqrt (𝕋.mu t.1))⁻¹ * ‖h‖ := by rw [div_mul_cancel_left₀ hsqrt.ne']

/-- Every `λ_Δ`-a.e. representative `f` of `h.deriv` agrees pointwise with `h.derivAtRS t` at
every right-scattered point `t : 𝕋`. -/
theorem derivAtRS_eq_of_ae_eq (h : SampledCameronMartin 𝕋 h𝕋) {f : 𝕋 → ℝ}
    (hf : f =ᵐ[𝕋.deltaSubMeasure] h.deriv) {t : 𝕋} (ht : 𝕋.IsRightScattered t.1) :
    f t = h.derivAtRS t := by
  have hmu : 0 < 𝕋.mu t.1 := ht.mu_pos
  have hpos : 𝕋.deltaSubMeasure {t} ≠ 0 := by
    rw [TimeScale.deltaSubMeasure_singleton]; exact (ENNReal.ofReal_pos.mpr hmu).ne'
  have hft : f t = h.deriv t := by
    by_contra hne
    exact hpos (measure_mono_null (fun s hs ↦ by rw [Set.mem_singleton_iff.mp hs]; exact hne) hf)
  rw [hft, derivAtRS_def]
  have hIco : Set.Ico t ⟨𝕋.sigma t.1, h𝕋.sigma_mem t.2⟩ = {t} := by
    ext s
    simp only [Set.mem_Ico, Set.mem_singleton_iff]
    refine ⟨fun ⟨hle, hlt⟩ ↦ Subtype.ext (le_antisymm ?_ (Subtype.coe_le_coe.mpr hle)),
      fun h ↦ by subst h; exact ⟨le_rfl, ht.2⟩⟩
    by_contra hgt; push Not at hgt
    exact not_le_of_gt hlt (𝕋.sigma_le_of_mem_of_lt s.2 hgt)
  rw [toZeroPath_sub_apply h (𝕋.le_sigma t.1), hIco, Measure.restrict_singleton,
    integral_smul_measure, integral_dirac, TimeScale.deltaSubMeasure_singleton,
    ENNReal.toReal_ofReal hmu.le, smul_eq_mul, mul_div_cancel_left₀ _ hmu.ne']

end SampledCameronMartin

end

/-! ### 4. Filtrations, `L²_a(μ_𝕋, H_𝕋)` (Def. 2.2, Prop. 2.3), and `L∞_a(μ_𝕋, H_𝕋)` -/

/-- The natural filtration `ℱ_t := σ(W_s : s ∈ [0, t]_𝕋)` on the canonical path space `C_𝕋`. -/
noncomputable def naturalFiltration (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    Filtration 𝕋 (inferInstance : MeasurableSpace (ZeroPathSpace 𝕋 h𝕋)) :=
  Filtration.natural (fun t (ω : ZeroPathSpace 𝕋 h𝕋) ↦ (ω : C(𝕋, ℝ)) t)
    (fun t ↦ (continuous_eval_zeroPath 𝕋 h𝕋 t).stronglyMeasurable)

/-- Definitional formula for `naturalFiltration`. -/
theorem naturalFiltration_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    naturalFiltration 𝕋 h𝕋 =
      Filtration.natural (fun t (ω : ZeroPathSpace 𝕋 h𝕋) ↦ (ω : C(𝕋, ℝ)) t)
        (fun t ↦ (continuous_eval_zeroPath 𝕋 h𝕋 t).stronglyMeasurable) := by rfl

/-- The `ν`-completed natural filtration `ℱ_t^ν := (ℱ_t).nullAugment ν` on `C_𝕋`. -/
noncomputable def completedFiltration (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (ν : Measure (ZeroPathSpace 𝕋 h𝕋)) :
    Filtration 𝕋 (eventuallyMeasurableSpace inferInstance (ae ν)) :=
  (naturalFiltration 𝕋 h𝕋).nullAugment ν

/-- Definitional formula for `completedFiltration`. -/
theorem completedFiltration_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (ν : Measure (ZeroPathSpace 𝕋 h𝕋)) :
    completedFiltration 𝕋 h𝕋 ν = (naturalFiltration 𝕋 h𝕋).nullAugment ν := by rfl

/-- The `P`-completed filtration `𝒢_t^X := σ(X_s : s ∈ [0, t]_𝕋)^P` generated by a measurable
path-valued random variable `X : Ω → C_𝕋`. -/
noncomputable def processFiltration (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ZeroPathSpace 𝕋 h𝕋) (hX : Measurable X)
    (P : Measure Ω) :
    Filtration 𝕋 (eventuallyMeasurableSpace ‹MeasurableSpace Ω› (ae P)) :=
  (Filtration.natural (fun t ω ↦ (X ω : C(𝕋, ℝ)) t)
    (fun t ↦ ((continuous_eval_zeroPath 𝕋 h𝕋 t).measurable.comp
      hX).stronglyMeasurable)).nullAugment P

/-- Definitional formula for `processFiltration`. -/
theorem processFiltration_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ZeroPathSpace 𝕋 h𝕋) (hX : Measurable X)
    (P : Measure Ω) :
    processFiltration 𝕋 h𝕋 X hX P =
      (Filtration.natural (fun t ω ↦ (X ω : C(𝕋, ℝ)) t)
        (fun t ↦ ((continuous_eval_zeroPath 𝕋 h𝕋 t).measurable.comp
          hX).stronglyMeasurable)).nullAugment P := by rfl

private lemma measurable_completedFiltration_congr {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    {ν : Measure (ZeroPathSpace 𝕋 h𝕋)} {t : 𝕋} {f g : ZeroPathSpace 𝕋 h𝕋 → ℝ}
    (hf : Measurable[completedFiltration 𝕋 h𝕋 ν t] f) (hfg : f =ᵐ[ν] g) :
    Measurable[completedFiltration 𝕋 h𝕋 ν t] g := by
  rw [completedFiltration_def, Filtration.nullAugment_apply] at hf ⊢
  intro s hs
  obtain ⟨A, hA, hAs⟩ := hf hs
  refine ⟨A, hA, ?_⟩
  have hpre : g ⁻¹' s =ᵐ[ν] f ⁻¹' s := by
    filter_upwards [hfg] with ω hω; simp [Set.mem_preimage, hω]
  exact hpre.trans hAs

/-- The adapted shift subspace `L²_a(μ_𝕋, H_𝕋)` of `L²(μ_𝕋, H_𝕋)` (Definition 2.2): elements `u`
whose path evaluations `ω ↦ (u ω)(t)` and right-scattered delta derivatives `ω ↦ (u ω)^Δ(t)` are
`ℱ_t^{μ_𝕋}`-measurable. -/
noncomputable def adaptedL2Submodule (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    Submodule ℝ (Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) where
  carrier := {u |
    (∀ t : 𝕋, Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t]
      (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (u ω) : C(𝕋, ℝ)) t)) ∧
    (∀ t : 𝕋, 𝕋.IsRightScattered t.1 →
      Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t]
        (fun ω ↦ (u ω).derivAtRS t))}
  zero_mem' := by
    refine ⟨fun t ↦ ?_, fun t _ ↦ ?_⟩
    · refine measurable_completedFiltration_congr (f := fun _ ↦ (0 : ℝ)) measurable_const ?_
      filter_upwards [Lp.coeFn_zero (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)]
        with ω hω
      rw [← evalMap_apply, hω, Pi.zero_apply, map_zero, map_zero]
    · refine measurable_completedFiltration_congr (f := fun _ ↦ (0 : ℝ)) measurable_const ?_
      filter_upwards [Lp.coeFn_zero (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)]
        with ω hω
      rw [← SampledCameronMartin.derivAtRSCLM_apply, hω, Pi.zero_apply, map_zero]
  add_mem' := fun {u v} hu hv ↦ by
    refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
    · refine measurable_completedFiltration_congr ((hu.1 t).add (hv.1 t)) ?_
      filter_upwards [Lp.coeFn_add u v] with ω hω
      simp only [Pi.add_apply, ← evalMap_apply, hω, map_add]
    · refine measurable_completedFiltration_congr ((hu.2 t ht).add (hv.2 t ht)) ?_
      filter_upwards [Lp.coeFn_add u v] with ω hω
      simp only [Pi.add_apply, ← SampledCameronMartin.derivAtRSCLM_apply, hω, map_add]
  smul_mem' := fun c {u} hu ↦ by
    refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
    · refine measurable_completedFiltration_congr ((measurable_const (a := c)).mul (hu.1 t)) ?_
      filter_upwards [Lp.coeFn_smul c u] with ω hω
      simp only [Pi.mul_apply, Pi.smul_apply, ← evalMap_apply, hω, map_smul, smul_eq_mul]
    · refine measurable_completedFiltration_congr ((measurable_const (a := c)).mul (hu.2 t ht)) ?_
      filter_upwards [Lp.coeFn_smul c u] with ω hω
      simp only [Pi.mul_apply, Pi.smul_apply, ← SampledCameronMartin.derivAtRSCLM_apply, hω,
        map_smul, smul_eq_mul]

/-- Membership characterization for `adaptedL2Submodule`. -/
@[simp, grind =]
theorem mem_adaptedL2Submodule_iff (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :
    u ∈ adaptedL2Submodule 𝕋 h𝕋 ↔
      (∀ t : 𝕋, Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t]
        (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (u ω) : C(𝕋, ℝ)) t)) ∧
      (∀ t : 𝕋, 𝕋.IsRightScattered t.1 →
        Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t]
          (fun ω ↦ (u ω).derivAtRS t)) := Iff.rfl

private lemma isClosed_measurable_clm_comp (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (t : 𝕋) (L : SampledCameronMartin 𝕋 h𝕋 →L[ℝ] ℝ) :
    IsClosed {u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋) |
      Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t] (fun ω ↦ L (u ω))} := by
  let μ := sampledWienerMeasure 𝕋 h𝕋
  let m := completedFiltration 𝕋 h𝕋 μ t
  rw [← isSeqClosed_iff_isClosed]
  intro useq u hmem htend
  have hmeas_in : TendstoInMeasure μ (fun n ↦ (useq n : ZeroPathSpace 𝕋 h𝕋 → _)) atTop
      (u : ZeroPathSpace 𝕋 h𝕋 → _) := tendstoInMeasure_of_tendsto_Lp htend
  obtain ⟨φ, -, h_ae⟩ := hmeas_in.exists_seq_tendsto_ae
  let S : Set (ZeroPathSpace 𝕋 h𝕋) := {ω | Tendsto (fun k ↦ L (useq (φ k) ω)) atTop (𝓝 (L (u ω)))}
  have hS_ae : ∀ᵐ ω ∂μ, ω ∈ S := by
    filter_upwards [h_ae] with ω hω; exact L.continuous.continuousAt.tendsto.comp hω
  have hS_meas : MeasurableSet[m] S :=
    ((naturalFiltration 𝕋 h𝕋).measurableSet_nullAugment_of_null μ t (ae_iff.mp hS_ae)).of_compl
  have hlim_meas : Measurable[m] (S.indicator (fun ω ↦ L (u ω))) := by
    refine measurable_of_tendsto_metrizable (f := fun k ↦ S.indicator (fun ω ↦ L (useq (φ k) ω)))
      (fun k ↦ (hmem (φ k)).indicator hS_meas) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]; exact hω
    · simp [Set.indicator_of_notMem hω]
  refine measurable_completedFiltration_congr hlim_meas ?_
  filter_upwards [hS_ae] with ω hω; exact Set.indicator_of_mem hω _

/-- **Proposition 2.3**: The adapted shift subspace `L²_a(μ_𝕋, H_𝕋)` is a closed linear subspace
of `L²(μ_𝕋, H_𝕋)`. -/
theorem isClosed_adaptedL2Submodule (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    IsClosed (adaptedL2Submodule 𝕋 h𝕋 :
      Set (Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))) := by
  have heq : (adaptedL2Submodule 𝕋 h𝕋 :
      Set (Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))) =
      (⋂ t : 𝕋, {u | Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t]
        (fun ω ↦ ((evalMap 𝕋 h𝕋 t).comp (SampledCameronMartin.toZeroPath 𝕋 h𝕋)) (u ω))}) ∩
      (⋂ t : 𝕋, ⋂ _ : 𝕋.IsRightScattered t.1,
        {u | Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t]
          (fun ω ↦ SampledCameronMartin.derivAtRSCLM 𝕋 h𝕋 t (u ω))}) := by
    ext u; simp [mem_adaptedL2Submodule_iff]
  rw [heq]
  exact (isClosed_iInter fun t ↦ isClosed_measurable_clm_comp 𝕋 h𝕋 t _).inter
    (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ isClosed_measurable_clm_comp 𝕋 h𝕋 t _)

/-- The Hilbert space `L²_a(μ_𝕋, H_𝕋)` of adapted square-integrable Cameron–Martin shifts. -/
abbrev AdaptedL2Shift (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) : Type :=
  ↥(adaptedL2Submodule 𝕋 h𝕋)

scoped instance instCompleteSpaceAdaptedL2Shift (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    CompleteSpace (AdaptedL2Shift 𝕋 h𝕋) :=
  (isClosed_adaptedL2Submodule 𝕋 h𝕋).completeSpace_coe

/-- The bounded adapted shift predicate `L∞_a(μ_𝕋, H_𝕋)` (Section 2.3): there exists `c > 0`
such that `‖u(ω)‖_{H_𝕋} < c` for `μ_𝕋`-a.e. `ω`. -/
def IsBoundedAdaptedShift {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    (u : AdaptedL2Shift 𝕋 h𝕋) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂sampledWienerMeasure 𝕋 h𝕋,
    ‖((u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :
      ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) ω‖ < c

/-- Definitional characterization of `IsBoundedAdaptedShift`. -/
@[simp, grind =]
theorem isBoundedAdaptedShift_iff {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    IsBoundedAdaptedShift u ↔ ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂sampledWienerMeasure 𝕋 h𝕋,
      ‖((u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :
        ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) ω‖ < c := Iff.rfl

/-! ### 5. Sampled Brownian Motion and Generating Sampled Brownian Motion (Sections 3.2 & 5) -/

/-- An `𝒜`-sampled Brownian motion on `(Ω, mΩ, P)` (Section 3.2): a measurable `C_𝕋`-valued
process `B` adapted to `𝒜` whose increments `B_t - B_s` for `s < t` have conditional
characteristic function `exp(-(t - s) λ² / 2)` given `𝒜_s`. -/
def IsSampledBrownianMotion (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (𝒜 : Filtration 𝕋 mΩ)
    (B : Ω → ZeroPathSpace 𝕋 h𝕋) : Prop :=
  Measurable B ∧
  (∀ t : 𝕋, Measurable[𝒜 t] (fun ω ↦ (B ω : C(𝕋, ℝ)) t)) ∧
  (∀ s t : 𝕋, s < t → ∀ lam : ℝ,
    P[fun ω ↦ Complex.exp (Complex.I * lam * ((B ω : C(𝕋, ℝ)) t - (B ω : C(𝕋, ℝ)) s)) | 𝒜 s]
      =ᵐ[P] fun _ ↦ Complex.exp (-((t.1 - s.1 : ℝ) * lam ^ 2 / 2)))

/-- Definitional characterization of `IsSampledBrownianMotion`. -/
@[simp] theorem isSampledBrownianMotion_iff (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (𝒜 : Filtration 𝕋 mΩ)
    (B : Ω → ZeroPathSpace 𝕋 h𝕋) :
    IsSampledBrownianMotion 𝕋 h𝕋 P 𝒜 B ↔
      Measurable B ∧
      (∀ t : 𝕋, Measurable[𝒜 t] (fun ω ↦ (B ω : C(𝕋, ℝ)) t)) ∧
      (∀ s t : 𝕋, s < t → ∀ lam : ℝ,
        P[fun ω ↦ Complex.exp (Complex.I * lam * ((B ω : C(𝕋, ℝ)) t - (B ω : C(𝕋, ℝ)) s)) | 𝒜 s]
          =ᵐ[P] fun _ ↦ Complex.exp (-((t.1 - s.1 : ℝ) * lam ^ 2 / 2))) := by
  rfl

private lemma natural_eq_iSup_evalFinset {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ZeroPathSpace 𝕋 h𝕋) (hX : Measurable X) (s : 𝕋) :
    Filtration.natural (fun t ω ↦ (X ω : C(𝕋, ℝ)) t)
      (fun t ↦ ((continuous_eval_zeroPath 𝕋 h𝕋 t).measurable.comp hX).stronglyMeasurable) s =
    ⨆ J : Finset (Set.Iic s),
      MeasurableSpace.comap
        (fun ω ↦ ContinuousMap.evalFinset (J.map ⟨Subtype.val, Subtype.val_injective⟩)
          (X ω : C(𝕋, ℝ)))
        inferInstance := by
  apply le_antisymm
  · rw [Filtration.natural]
    refine iSup₂_le fun u hu ↦ ?_
    let J : Finset (Set.Iic s) := {⟨u, hu⟩}
    refine le_trans ?_ (le_iSup (fun J : Finset (Set.Iic s) ↦ MeasurableSpace.comap
      (fun ω ↦ ContinuousMap.evalFinset (J.map ⟨Subtype.val, Subtype.val_injective⟩)
        (X ω : C(𝕋, ℝ))) inferInstance) J)
    have hcomp : (fun ω ↦ (X ω : C(𝕋, ℝ)) u) =
        (fun f : (J.map ⟨Subtype.val, Subtype.val_injective⟩) → ℝ ↦ f ⟨u, by simp [J]⟩) ∘
        (fun ω ↦ ContinuousMap.evalFinset (J.map ⟨Subtype.val, Subtype.val_injective⟩)
          (X ω : C(𝕋, ℝ))) := by
      funext ω
      simp [ContinuousMap.evalFinset_apply]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · refine iSup_le fun J ↦ ?_
    let m := Filtration.natural (fun t ω ↦ (X ω : C(𝕋, ℝ)) t)
      (fun t ↦ ((continuous_eval_zeroPath 𝕋 h𝕋 t).measurable.comp hX).stronglyMeasurable) s
    have hmeas : Measurable[m]
        (fun ω ↦ ContinuousMap.evalFinset (J.map ⟨Subtype.val, Subtype.val_injective⟩)
          (X ω : C(𝕋, ℝ))) := by
      rw [measurable_pi_iff]
      intro u
      have hu : u.1 ≤ s := by
        obtain ⟨v, -, hv⟩ := Finset.mem_map.mp u.2; exact hv ▸ v.2
      have hfun : (fun ω ↦ ContinuousMap.evalFinset (J.map ⟨Subtype.val, Subtype.val_injective⟩)
          (X ω : C(𝕋, ℝ)) u) = fun ω ↦ (X ω : C(𝕋, ℝ)) u.1 := by
        funext ω; exact ContinuousMap.evalFinset_apply _ _ _
      rw [hfun]
      exact (Filtration.stronglyAdapted_natural
        (fun t ↦ ((continuous_eval_zeroPath 𝕋 h𝕋 t).measurable.comp hX).stronglyMeasurable)
        u.1).measurable.mono ((Filtration.natural _ _).mono hu) le_rfl
    exact hmeas.comap_le

/-- Any measurable `C_𝕋`-valued process `X` with law `sampledWienerMeasure` is a sampled Brownian
motion with respect to its completed natural filtration `processFiltration 𝕋 h𝕋 X hX P`. -/
theorem isSampledBrownianMotion_of_map_eq (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ZeroPathSpace 𝕋 h𝕋} (hX : Measurable X)
    (hmap : P.map X = sampledWienerMeasure 𝕋 h𝕋) :
    @IsSampledBrownianMotion 𝕋 h𝕋 (NullMeasurableSpace Ω P) inferInstance P.completion
      (processFiltration 𝕋 h𝕋 X hX P) (fun ω : NullMeasurableSpace Ω P ↦ X ω) := by
  let ℱ := Filtration.natural (fun t ω ↦ (X ω : C(𝕋, ℝ)) t)
    (fun t ↦ ((continuous_eval_zeroPath 𝕋 h𝕋 t).measurable.comp hX).stronglyMeasurable)
  refine ⟨hX.mono le_eventuallyMeasurableSpace le_rfl, fun t ↦ ?_, fun s t hst lam ↦ ?_⟩
  · exact (Filtration.stronglyAdapted_natural
      (fun u ↦ ((continuous_eval_zeroPath 𝕋 h𝕋 u).measurable.comp hX).stronglyMeasurable)
      t).measurable.mono (ℱ.le_nullAugment P t) le_rfl
  · let f : Ω → ℂ := fun ω ↦
      Complex.exp (Complex.I * lam * ((X ω : C(𝕋, ℝ)) t - (X ω : C(𝕋, ℝ)) s))
    have hinc_meas : Measurable (fun ω ↦ (X ω : C(𝕋, ℝ)) t - (X ω : C(𝕋, ℝ)) s) :=
      ((continuous_eval_zeroPath 𝕋 h𝕋 t).sub (continuous_eval_zeroPath 𝕋 h𝕋 s)).measurable.comp hX
    have hf_cont : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hf_eq : f = (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x)) ∘
        (fun ω ↦ (X ω : C(𝕋, ℝ)) t - (X ω : C(𝕋, ℝ)) s) := by
      funext ω; simp [f]
    have hf_meas : Measurable f := hf_eq ▸ hf_cont.measurable.comp hinc_meas
    refine (ℱ.condExp_nullAugment_completion s hf_meas.aestronglyMeasurable).trans ?_
    rw [P.ae_completion]
    have hcond : P[f | ℱ s] =ᵐ[P] fun _ ↦ ∫ ω, f ω ∂P := by
      have hind : Indep
          (MeasurableSpace.comap (fun ω ↦ (X ω : C(𝕋, ℝ)) t - (X ω : C(𝕋, ℝ)) s) inferInstance)
          (ℱ s) P := by
        let e : Set.Iic s ↪ 𝕋 := ⟨Subtype.val, Subtype.val_injective⟩
        refine Indep.symm ?_
        rw [show ℱ s = ⨆ J : Finset (Set.Iic s), MeasurableSpace.comap
            (fun ω ↦ ContinuousMap.evalFinset (J.map e) (X ω : C(𝕋, ℝ))) inferInstance from
          natural_eq_iSup_evalFinset X hX s]
        refine indep_iSup_of_directed_le (fun J ↦ ?_) (fun J ↦ ?_) hinc_meas.comap_le ?_
        · let J' : Finset 𝕋 := J.map e
          have hJ's : ∀ u ∈ J', u ≤ s := fun u hu ↦ by
            obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hu; exact v.2
          have h1W : Measurable (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦
              (ω : C(𝕋, ℝ)) t - (ω : C(𝕋, ℝ)) s) :=
            ((continuous_eval_zeroPath 𝕋 h𝕋 t).sub (continuous_eval_zeroPath 𝕋 h𝕋 s)).measurable
          have h2W : Measurable (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦
              ContinuousMap.evalFinset J' (ω : C(𝕋, ℝ))) :=
            (ContinuousMap.measurable_evalFinset J').comp continuous_subtype_val.measurable
          have hind_W := (indepFun_iff_map_prod_eq_prod_map_map h1W.aemeasurable
            h2W.aemeasurable).mp
            (indepFun_sub_eval_evalFinset_sampledWienerMeasure 𝕋 h𝕋 hst.le J' hJ's)
          have hind_P : IndepFun (fun ω ↦ (X ω : C(𝕋, ℝ)) t - (X ω : C(𝕋, ℝ)) s)
              (fun ω ↦ ContinuousMap.evalFinset J' (X ω : C(𝕋, ℝ))) P := by
            have h2X : Measurable (fun ω ↦ ContinuousMap.evalFinset J' (X ω : C(𝕋, ℝ))) :=
              h2W.comp hX
            rw [indepFun_iff_map_prod_eq_prod_map_map hinc_meas.aemeasurable h2X.aemeasurable]
            change Measure.map ((fun γ : ZeroPathSpace 𝕋 h𝕋 ↦
                ((γ : C(𝕋, ℝ)) t - (γ : C(𝕋, ℝ)) s,
                  ContinuousMap.evalFinset J' (γ : C(𝕋, ℝ)))) ∘ X) P =
              (Measure.map ((fun γ : ZeroPathSpace 𝕋 h𝕋 ↦
                  (γ : C(𝕋, ℝ)) t - (γ : C(𝕋, ℝ)) s) ∘ X) P).prod
                (Measure.map ((fun γ : ZeroPathSpace 𝕋 h𝕋 ↦
                  ContinuousMap.evalFinset J' (γ : C(𝕋, ℝ))) ∘ X) P)
            rw [← Measure.map_map (h1W.prodMk h2W) hX, ← Measure.map_map h1W hX,
              ← Measure.map_map h2W hX, hmap]
            exact hind_W
          exact hind_P.symm
        · exact ((ContinuousMap.measurable_evalFinset _).comp
            (continuous_subtype_val.measurable.comp hX)).comap_le
        · have hle : ∀ {A B : Finset (Set.Iic s)}, A ⊆ B →
              MeasurableSpace.comap (fun ω ↦ ContinuousMap.evalFinset (A.map e) (X ω : C(𝕋, ℝ)))
                inferInstance ≤
              MeasurableSpace.comap (fun ω ↦ ContinuousMap.evalFinset (B.map e) (X ω : C(𝕋, ℝ)))
                inferInstance := by
            intro A B hAB
            have hsub := Finset.map_subset_map (f := e).mpr hAB
            let proj : (B.map e → ℝ) → (A.map e → ℝ) := fun f u ↦ f ⟨u.1, hsub u.2⟩
            have hcomp : (fun ω ↦ ContinuousMap.evalFinset (A.map e) (X ω : C(𝕋, ℝ))) =
                proj ∘ (fun ω ↦ ContinuousMap.evalFinset (B.map e) (X ω : C(𝕋, ℝ))) := by
              funext ω u; simp [proj, ContinuousMap.evalFinset_apply]
            have hproj : Measurable proj :=
              measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (⟨u.1, hsub u.2⟩ : B.map e)
            rw [hcomp, ← MeasurableSpace.comap_comp]
            exact MeasurableSpace.comap_mono hproj.comap_le
          intro J₁ J₂; classical
          exact ⟨J₁ ∪ J₂, hle Finset.subset_union_left, hle Finset.subset_union_right⟩
      have hinc_m₁ : @Measurable Ω ℝ
          (MeasurableSpace.comap (fun ω ↦ (X ω : C(𝕋, ℝ)) t - (X ω : C(𝕋, ℝ)) s) inferInstance) _
          (fun ω ↦ (X ω : C(𝕋, ℝ)) t - (X ω : C(𝕋, ℝ)) s) :=
        fun _ hs ↦ ⟨_, hs, rfl⟩
      have hf_m₁ : StronglyMeasurable[
          MeasurableSpace.comap (fun ω ↦ (X ω : C(𝕋, ℝ)) t - (X ω : C(𝕋, ℝ)) s) inferInstance] f :=
        hf_eq ▸ (hf_cont.measurable.comp hinc_m₁).stronglyMeasurable
      exact condExp_indep_eq hinc_meas.comap_le (ℱ.le s) hf_m₁ hind
    refine hcond.trans (ae_of_all _ fun _ ↦ ?_)
    let v : ℝ≥0 := ⟨t.1 - s.1, sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst.le)⟩
    have hv : (v : ℝ) = t.1 - s.1 := rfl
    have hlaw : P.map (fun ω ↦ (X ω : C(𝕋, ℝ)) t - (X ω : C(𝕋, ℝ)) s) = gaussianReal 0 v := by
      have h1W : Measurable (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t - (ω : C(𝕋, ℝ)) s) :=
        ((continuous_eval_zeroPath 𝕋 h𝕋 t).sub (continuous_eval_zeroPath 𝕋 h𝕋 s)).measurable
      change P.map ((fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) t - (ω : C(𝕋, ℝ)) s) ∘ X) = _
      rw [← Measure.map_map h1W hX, hmap]
      exact (hasLaw_sub_eval_sampledWienerMeasure 𝕋 h𝕋 hst.le).map_eq
    have hint_eq : ∫ ω, f ω ∂P = charFun (gaussianReal 0 v) lam := by
      have hc : Continuous (fun x : ℝ ↦ Complex.exp ((lam : ℂ) * (x : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      rw [← hlaw, charFun_apply_real, integral_map hinc_meas.aemeasurable hc.aestronglyMeasurable]
      congr 1; funext ω; simp only [f]; congr 1; push_cast; ring
    dsimp only
    rw [hint_eq, charFun_gaussianReal, hv]
    congr 1; simp only [Complex.ofReal_zero, mul_zero]; push_cast; ring

private lemma integral_exp_sum_increments_of_isSampledBrownianMotion
    {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒜 : Filtration 𝕋 mΩ}
    {B : Ω → ZeroPathSpace 𝕋 h𝕋} (hB : IsSampledBrownianMotion 𝕋 h𝕋 P 𝒜 B) :
    ∀ (m : ℕ) (t : Fin (m + 1) → 𝕋), StrictMono t → t 0 = h𝕋.t0 → ∀ (η : Fin m → ℝ),
      ∫ ω, Complex.exp (Complex.I *
          ∑ k : Fin m, η k * ((B ω : C(𝕋, ℝ)) (t k.succ) - (B ω : C(𝕋, ℝ)) (t k.castSucc))) ∂P =
        ∏ k : Fin m, Complex.exp (-(((t k.succ).1 - (t k.castSucc).1 : ℝ) * (η k) ^ 2 / 2)) := by
  intro m
  induction m with
  | zero =>
    intro t _ _ η
    simp [measureReal_def]
  | succ m ih =>
    intro t ht ht0 η
    let t' : Fin (m + 1) → 𝕋 := fun i ↦ t i.castSucc
    let η' : Fin m → ℝ := fun k ↦ η k.castSucc
    have ht'_strict : StrictMono t' := fun i j hij ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hij)
    let s : 𝕋 := t (Fin.last m).castSucc
    let u : 𝕋 := t (Fin.last m).succ
    have hsu : s < u := ht Fin.castSucc_lt_succ
    let F : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I *
      ∑ k : Fin m, η' k * ((B ω : C(𝕋, ℝ)) (t' k.succ) - (B ω : C(𝕋, ℝ)) (t' k.castSucc)))
    let G : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * η (Fin.last m) *
      ((B ω : C(𝕋, ℝ)) u - (B ω : C(𝕋, ℝ)) s))
    have hprod_eq : ∀ ω, Complex.exp (Complex.I *
        ∑ k : Fin (m + 1), η k * ((B ω : C(𝕋, ℝ)) (t k.succ) - (B ω : C(𝕋, ℝ)) (t k.castSucc))) =
        F ω * G ω := fun ω ↦ by
      rw [← Complex.exp_add]; congr 1; rw [Fin.sum_univ_castSucc]; push_cast
      simp only [t', η', s, u, Fin.castSucc_succ]; ring
    have hF_meas : StronglyMeasurable[𝒜 s] F := by
      have hsum : Measurable[𝒜 s] (fun ω ↦
          ∑ k : Fin m, η' k * ((B ω : C(𝕋, ℝ)) (t' k.succ) - (B ω : C(𝕋, ℝ)) (t' k.castSucc))) := by
        refine Finset.measurable_sum _ fun k _ ↦ ?_
        have h1 : t' k.succ ≤ s := ht.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
        have h2 : t' k.castSucc ≤ s :=
          ht.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
        exact measurable_const.mul
          (((hB.2.1 (t' k.succ)).mono (𝒜.mono h1) le_rfl).sub
            ((hB.2.1 (t' k.castSucc)).mono (𝒜.mono h2) le_rfl))
      exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.comp hsum).stronglyMeasurable
    have hF_norm : ∀ ω, ‖F ω‖ = 1 := fun ω ↦ by
      simp only [F]
      rw [mul_comm Complex.I _]
      exact Complex.norm_exp_ofReal_mul_I _
    have hG_eq : G = (fun x : ℝ ↦ Complex.exp (Complex.I * η (Fin.last m) * x)) ∘
        (fun ω ↦ (B ω : C(𝕋, ℝ)) u - (B ω : C(𝕋, ℝ)) s) := by
      funext ω; simp [G]
    have hG_meas : Measurable G := hG_eq ▸
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.comp
        (((continuous_eval_zeroPath 𝕋 h𝕋 u).sub
          (continuous_eval_zeroPath 𝕋 h𝕋 s)).measurable.comp hB.1)
    have hG_norm : ∀ ω, ‖G ω‖ = 1 := fun ω ↦ by
      have hrew : Complex.I * (η (Fin.last m) : ℂ) *
          (((B ω : C(𝕋, ℝ)) u : ℂ) - ((B ω : C(𝕋, ℝ)) s : ℂ)) =
        ((η (Fin.last m) * ((B ω : C(𝕋, ℝ)) u - (B ω : C(𝕋, ℝ)) s) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      simp only [G, hrew]; exact Complex.norm_exp_ofReal_mul_I _
    have hG_int : Integrable G P :=
      Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ (hG_norm ω).le)
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (B := ContinuousLinearMap.mul ℝ ℂ)
      (𝒜.le s) hF_meas hG_int 1 (ae_of_all _ fun ω ↦ (hF_norm ω).le)
    calc
      ∫ ω, Complex.exp (Complex.I *
          ∑ k : Fin (m + 1), η k * ((B ω : C(𝕋, ℝ)) (t k.succ) - (B ω : C(𝕋, ℝ)) (t k.castSucc)))
          ∂P
        = ∫ ω, F ω * G ω ∂P := by congr 1; funext ω; exact hprod_eq ω
      _ = ∫ ω, P[fun ω ↦ F ω * G ω | 𝒜 s] ω ∂P := (integral_condExp (𝒜.le s)).symm
      _ = ∫ ω, F ω * P[G | 𝒜 s] ω ∂P := integral_congr_ae hpull
      _ = ∫ ω, F ω * Complex.exp (-((u.1 - s.1 : ℝ) * (η (Fin.last m)) ^ 2 / 2)) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hB.2.2 s u hsu (η (Fin.last m))] with ω hω
          simp only [G, hω]
      _ = (∫ ω, F ω ∂P) * Complex.exp (-((u.1 - s.1 : ℝ) * (η (Fin.last m)) ^ 2 / 2)) :=
          integral_mul_const _ _
      _ = (∏ k : Fin m,
            Complex.exp (-(((t' k.succ).1 - (t' k.castSucc).1 : ℝ) * (η' k) ^ 2 / 2))) *
            Complex.exp (-((u.1 - s.1 : ℝ) * (η (Fin.last m)) ^ 2 / 2)) := by
          rw [ih t' ht'_strict ht0 η']
      _ = ∏ k : Fin (m + 1),
            Complex.exp (-(((t k.succ).1 - (t k.castSucc).1 : ℝ) * (η k) ^ 2 / 2)) := by
          rw [Fin.prod_univ_castSucc]
          simp only [t', η', s, u, Fin.castSucc_succ]

private lemma fin_sum_sub_telescope :
    ∀ {n : ℕ} (x : Fin (n + 1) → ℝ),
      ∑ k : Fin n, (x k.succ - x k.castSucc) = x (Fin.last n) - x 0 := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin n, (x i.castSucc.succ - x i.castSucc.castSucc) =
        ∑ i : Fin n, (x i.succ.castSucc - x i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.castSucc_succ]
    rw [hsum, ih (fun j ↦ x j.castSucc)]
    change (x (Fin.last n).castSucc - x 0) + (x (Fin.last (n + 1)) - x (Fin.last n).castSucc) = _
    ring

private lemma sum_linear_eq_sum_increments :
    ∀ {n : ℕ} (x : Fin (n + 1) → ℝ), x 0 = 0 → ∀ (ξ : Fin n → ℝ),
      ∑ i : Fin n, ξ i * x i.succ =
        ∑ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i), ξ i) *
          (x k.succ - x k.castSucc) := by
  intro n
  induction n with
  | zero => intro x _ ξ; simp
  | succ n ih =>
    intro x hx0 ξ
    have hih := ih (fun j ↦ x j.castSucc) hx0 (fun i ↦ ξ i.castSucc)
    have hsum_eq : ∑ i : Fin n, ξ i.castSucc * x i.castSucc.succ =
        ∑ i : Fin n, ξ i.castSucc * x i.succ.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.castSucc_succ]
    rw [Fin.sum_univ_castSucc, hsum_eq, hih]
    have htel : x (Fin.last n).succ = ∑ k : Fin (n + 1), (x k.succ - x k.castSucc) := by
      simpa [hx0] using (fin_sum_sub_telescope x).symm
    have hlast_filt : ∀ k : Fin n,
        Finset.univ.filter (fun i : Fin (n + 1) ↦ k.castSucc ≤ i) =
          insert (Fin.last n)
            ((Finset.univ.filter (fun i : Fin n ↦ k ≤ i)).map Fin.castSuccEmb) := by
      intro k; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.le_last]
      · simp [Fin.castSucc_ne_last, Fin.castSucc_le_castSucc_iff]
    rw [Fin.sum_univ_castSucc]
    have hfilt_last :
        Finset.univ.filter (fun i : Fin (n + 1) ↦ Fin.last n ≤ i) = {Fin.last n} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ le_antisymm (Fin.le_last i) h, fun h ↦ h ▸ le_rfl⟩
    rw [hfilt_last, Finset.sum_singleton]
    have hsum_cast : ∑ k : Fin n,
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ k.castSucc ≤ i), ξ i) *
          (x k.castSucc.succ - x k.castSucc.castSucc) =
        (∑ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i), ξ i.castSucc) *
          (x k.succ.castSucc - x k.castSucc.castSucc)) +
        ξ (Fin.last n) * ∑ k : Fin n, (x k.castSucc.succ - x k.castSucc.castSucc) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hlast_filt k, Finset.sum_insert (by simp [Fin.castSucc_ne_last]), Finset.sum_map]
      simp only [Fin.castSuccEmb_apply, Fin.castSucc_succ]; ring
    rw [hsum_cast]
    conv_lhs => rw [htel, Fin.sum_univ_castSucc]
    ring

private lemma charFunDual_fidi_of_isSampledBrownianMotion
    {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒜 : Filtration 𝕋 mΩ}
    {B : Ω → ZeroPathSpace 𝕋 h𝕋} (hB : IsSampledBrownianMotion 𝕋 h𝕋 P 𝒜 B)
    {n : ℕ} (t : Fin (n + 1) → 𝕋) (ht : StrictMono t) (ht0 : t 0 = h𝕋.t0)
    (L : StrongDual ℝ (Fin n → ℝ)) :
    charFunDual ((P.map B).map
        (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ fun i : Fin n ↦ (ω : C(𝕋, ℝ)) (t i.succ))) L =
      ∏ k : Fin n, Complex.exp (-(((t k.succ).1 - (t k.castSucc).1 : ℝ) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i), L (Pi.single i 1)) ^ 2 / 2)) := by
  have hmeas_eval : Measurable (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦
      fun i : Fin n ↦ (ω : C(𝕋, ℝ)) (t i.succ)) :=
    measurable_pi_iff.mpr fun i ↦ (continuous_eval_zeroPath 𝕋 h𝕋 (t i.succ)).measurable
  have hcontL : Continuous (fun x : Fin n → ℝ ↦ Complex.exp ((L x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
  have hL : ∀ x : Fin n → ℝ, L x = ∑ i : Fin n, L (Pi.single i 1) * x i := fun x ↦ by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsingle : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
      ext j; by_cases h : j = i <;> simp [h]
    rw [hsingle, map_smul, smul_eq_mul, mul_comm]
  rw [Measure.map_map hmeas_eval hB.1, charFunDual_apply,
    integral_map (hmeas_eval.comp hB.1).aemeasurable hcontL.aestronglyMeasurable]
  have hrew : ∀ ω,
      Complex.exp ((L (fun i : Fin n ↦ (B ω : C(𝕋, ℝ)) (t i.succ)) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ∑ k : Fin n,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i), L (Pi.single i 1)) *
          ((B ω : C(𝕋, ℝ)) (t k.succ) - (B ω : C(𝕋, ℝ)) (t k.castSucc))) := fun ω ↦ by
    congr 1
    rw [hL, sum_linear_eq_sum_increments (fun j ↦ (B ω : C(𝕋, ℝ)) (t j))
      (by rw [ht0, ZeroPath.coe_apply_base])]
    push_cast; ring
  simp_rw [Function.comp_apply, hrew]
  exact integral_exp_sum_increments_of_isSampledBrownianMotion hB n t ht ht0 _

/-- Any `𝒜`-sampled Brownian motion `B` on a probability space `(Ω, P)` has law
`P.map B = sampledWienerMeasure 𝕋 h𝕋`. -/
theorem map_eq_sampledWienerMeasure_of_isSampledBrownianMotion
    (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒜 : Filtration 𝕋 mΩ}
    {B : Ω → ZeroPathSpace 𝕋 h𝕋} (hB : IsSampledBrownianMotion 𝕋 h𝕋 P 𝒜 B) :
    P.map B = sampledWienerMeasure 𝕋 h𝕋 := by
  have : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB.1.aemeasurable).2 inferInstance
  refine sampledWienerMeasure_eq_of_fidi 𝕋 h𝕋 fun n t ht ht0 ↦ ?_
  have : IsFiniteMeasure ((P.map B).map
      (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ fun i : Fin n ↦ (ω : C(𝕋, ℝ)) (t i.succ))) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ((sampledWienerMeasure 𝕋 h𝕋).map
      (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ fun i : Fin n ↦ (ω : C(𝕋, ℝ)) (t i.succ))) :=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFunDual
  funext L
  let ι : NullMeasurableSpace (ZeroPathSpace 𝕋 h𝕋) (sampledWienerMeasure 𝕋 h𝕋) →
      ZeroPathSpace 𝕋 h𝕋 := id
  have hW_bm : @IsSampledBrownianMotion 𝕋 h𝕋
      (NullMeasurableSpace (ZeroPathSpace 𝕋 h𝕋) (sampledWienerMeasure 𝕋 h𝕋)) inferInstance
      (sampledWienerMeasure 𝕋 h𝕋).completion
      (processFiltration 𝕋 h𝕋 id measurable_id (sampledWienerMeasure 𝕋 h𝕋)) ι :=
    isSampledBrownianMotion_of_map_eq 𝕋 h𝕋 measurable_id Measure.map_id
  have : IsProbabilityMeasure (sampledWienerMeasure 𝕋 h𝕋).completion :=
    ⟨(Measure.completion_apply (sampledWienerMeasure 𝕋 h𝕋) Set.univ).trans measure_univ⟩
  have hid_map : (sampledWienerMeasure 𝕋 h𝕋).completion.map ι = sampledWienerMeasure 𝕋 h𝕋 := by
    ext s hs
    rw [Measure.map_apply (f := ι) (fun _ ht ↦ ht.nullMeasurableSet) hs]
    exact Measure.completion_apply (sampledWienerMeasure 𝕋 h𝕋) s
  rw [charFunDual_fidi_of_isSampledBrownianMotion hB t ht ht0 L, ← hid_map,
    charFunDual_fidi_of_isSampledBrownianMotion hW_bm t ht ht0 L]

/-- A Borel measurable map `X : C_𝕋 → C_𝕋` is a generating sampled Brownian motion on
`(C_𝕋, ℬ(C_𝕋)^ν, ν)` (Section 5) if `X` is an `ℱ^ν`-sampled Brownian motion under `ν` and its
`ν`-completed filtration coincides with the `ν`-completed natural filtration at every `t ∈ 𝕋`. -/
def IsGeneratingSampledBrownianMotion (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (X : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋) (ν : Measure (ZeroPathSpace 𝕋 h𝕋)) : Prop :=
  ∃ hX : Measurable X,
    @IsSampledBrownianMotion 𝕋 h𝕋 (NullMeasurableSpace (ZeroPathSpace 𝕋 h𝕋) ν) inferInstance
      ν.completion (completedFiltration 𝕋 h𝕋 ν) (fun ω ↦ X ω) ∧
    ∀ t : 𝕋, processFiltration 𝕋 h𝕋 X hX ν t = completedFiltration 𝕋 h𝕋 ν t

/-- Definitional characterization of `IsGeneratingSampledBrownianMotion`. -/
@[simp] theorem isGeneratingSampledBrownianMotion_iff (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (X : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋) (ν : Measure (ZeroPathSpace 𝕋 h𝕋)) :
    IsGeneratingSampledBrownianMotion 𝕋 h𝕋 X ν ↔
      ∃ hX : Measurable X,
        @IsSampledBrownianMotion 𝕋 h𝕋 (NullMeasurableSpace (ZeroPathSpace 𝕋 h𝕋) ν) inferInstance
          ν.completion (completedFiltration 𝕋 h𝕋 ν) (fun ω ↦ X ω) ∧
        ∀ t : 𝕋, processFiltration 𝕋 h𝕋 X hX ν t = completedFiltration 𝕋 h𝕋 ν t := by
  rfl

end Papers.arxiv_2103_12093
