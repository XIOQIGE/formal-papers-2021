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

public import Papers.arxiv_2103_12093.AnalyticWiener
public import PaperLib.Probability.StochasticCalculus.KailathZakai

/-!
# Sampled Kailath–Zakai Absolute Continuity Lemma

This module formalizes Section 4.2 of Rémi Lassalle, *Contraction criteria for Brownian
filtrations samplings* (`arXiv:2103.12093`):

* Deterministic transport maps `transportMap` (`τ_u`, Equation `(tauhdef)`) and the canonical
  Borel-measurable path transport `shiftTransport` for `u : AdaptedL2Shift 𝕋 h𝕋`, together with
  almost-everywhere pushforward invariance.
* Filtration compatibility of the restriction operator `restrictMap 𝕋 h𝕋` between
  `zeroPathUnitCompletedFiltration` and `completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋)`,
  and the lifted Cameron–Martin shift `liftCameronMartinShift` via `restrictCMAdjoint 𝕋 h𝕋`
  together with the pushforward identity `(isomcomposeLM)`.
* **Lemma 4.2 (`Lemmabs`)**: for any `u ∈ L²_a(μ_𝕋, H_𝕋)`, the pushed-forward measure
  `(μ_𝕋).map (shiftTransport 𝕋 h𝕋 u)` is absolutely continuous with respect to `μ_𝕋`; if
  moreover `u ∈ L∞_a(μ_𝕋, H_𝕋)` (`IsBoundedAdaptedShift u`), the two measures are equivalent.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Topology
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2103_12093

open scoped Papers.arxiv_2103_12093

/-! ### 1. Transport Maps and Almost-Everywhere Invariance -/

/-- Deterministic transport map `τ_u(ω) = ω + u(ω)` on `ZeroPathSpace 𝕋 h𝕋`. -/
def transportMap {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    (u : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋)
    (ω : ZeroPathSpace 𝕋 h𝕋) : ZeroPathSpace 𝕋 h𝕋 :=
  ω + u ω

/-- Definitional formula for `transportMap`. -/
theorem transportMap_def {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    (u : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋) :
    transportMap u = fun ω ↦ ω + u ω := by rfl

/-- Pointwise evaluation formula for `transportMap`. -/
@[simp, grind =]
theorem transportMap_apply {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    (u : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋) (ω : ZeroPathSpace 𝕋 h𝕋) :
    transportMap u ω = ω + u ω := by rfl

/-- Canonical strongly measurable representative `C_𝕋 → H_𝕋` of an element
`u : AdaptedL2Shift 𝕋 h𝕋`. -/
noncomputable def shiftRep (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋 :=
  (Lp.aestronglyMeasurable
      (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))).mk
    (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))

/-- Definitional formula for `shiftRep`. -/
theorem shiftRep_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    shiftRep 𝕋 h𝕋 u =
      (Lp.aestronglyMeasurable
          (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))).mk
        (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) := by rfl

/-- The canonical representative `shiftRep 𝕋 h𝕋 u` is strongly measurable. -/
theorem stronglyMeasurable_shiftRep (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    StronglyMeasurable (shiftRep 𝕋 h𝕋 u) :=
  (Lp.aestronglyMeasurable
    (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))).stronglyMeasurable_mk

/-- The canonical representative `shiftRep 𝕋 h𝕋 u` agrees `μ_𝕋`-a.e. with `u`. -/
theorem shiftRep_ae_eq (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    shiftRep 𝕋 h𝕋 u =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋)) :=
  (Lp.aestronglyMeasurable
    (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))).ae_eq_mk.symm

/-- Canonical deterministic transport map `τ_u(ω) = ω + toZeroPath (shiftRep 𝕋 h𝕋 u ω)` for an
adapted `L²` shift `u : AdaptedL2Shift 𝕋 h𝕋`. -/
noncomputable def shiftTransport (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) (ω : ZeroPathSpace 𝕋 h𝕋) : ZeroPathSpace 𝕋 h𝕋 :=
  ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u ω)

/-- Definitional formula for `shiftTransport`. -/
theorem shiftTransport_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    shiftTransport 𝕋 h𝕋 u =
      fun ω ↦ ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u ω) := by rfl

/-- Pointwise evaluation formula for `shiftTransport`. -/
@[simp, grind =]
theorem shiftTransport_apply (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) (ω : ZeroPathSpace 𝕋 h𝕋) :
    shiftTransport 𝕋 h𝕋 u ω =
      ω + SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u ω) := by rfl

/-- Compatibility between `shiftTransport` and `transportMap`. -/
theorem shiftTransport_eq_transportMap (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    shiftTransport 𝕋 h𝕋 u =
      transportMap (fun ω ↦ SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u ω)) := by
  rfl

/-- The canonical transport map `shiftTransport 𝕋 h𝕋 u` is Borel measurable. -/
theorem measurable_shiftTransport (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    Measurable (shiftTransport 𝕋 h𝕋 u) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  have hsm : StronglyMeasurable
      (fun ω ↦ SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u ω)) :=
    (SampledCameronMartin.toZeroPath 𝕋 h𝕋).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_shiftRep 𝕋 h𝕋 u)
  rw [shiftTransport_def]
  exact measurable_id.add hsm.measurable

/-- Two `μ_𝕋`-a.e. equal shifts `C_𝕋 → C_𝕋` induce the same transported measure under
`transportMap`. -/
theorem map_transportMap_eq_of_ae_eq {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    {v₁ v₂ : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋}
    (hv : v₁ =ᵐ[sampledWienerMeasure 𝕋 h𝕋] v₂) :
    (sampledWienerMeasure 𝕋 h𝕋).map (transportMap v₁) =
      (sampledWienerMeasure 𝕋 h𝕋).map (transportMap v₂) := by
  refine Measure.map_congr ?_
  filter_upwards [hv] with ω hω
  simp only [transportMap_apply, hω]

/-- Two `μ_𝕋`-a.e. equal shifts `C_𝕋 → C_𝕋` yield identical transport pushforwards. -/
theorem map_shiftTransport_eq_of_ae_eq {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    {v₁ v₂ : ZeroPathSpace 𝕋 h𝕋 → ZeroPathSpace 𝕋 h𝕋}
    (hv : v₁ =ᵐ[sampledWienerMeasure 𝕋 h𝕋] v₂) :
    (sampledWienerMeasure 𝕋 h𝕋).map (fun ω ↦ ω + v₁ ω) =
      (sampledWienerMeasure 𝕋 h𝕋).map (fun ω ↦ ω + v₂ ω) :=
  map_transportMap_eq_of_ae_eq hv

/-- Any `SampledCameronMartin`-valued representative of `u : AdaptedL2Shift 𝕋 h𝕋` induces the same
transport pushforward as `shiftTransport 𝕋 h𝕋 u`. -/
theorem map_transportMap_eq_shiftTransport_of_ae_eq (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) {f : ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋}
    (hf : f =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))) :
    (sampledWienerMeasure 𝕋 h𝕋).map
        (transportMap (fun ω ↦ SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f ω))) =
      (sampledWienerMeasure 𝕋 h𝕋).map (shiftTransport 𝕋 h𝕋 u) := by
  rw [shiftTransport_eq_transportMap]
  refine map_transportMap_eq_of_ae_eq ?_
  filter_upwards [hf, shiftRep_ae_eq 𝕋 h𝕋 u] with ω h1 h2
  rw [h1, h2]

/-! ### 2. Filtration Compatibility and Lift along `restrictMap` -/

private lemma measurable_completedFiltration_congr {𝕋 : TimeScale} {h𝕋 : IsUnitTimeScale 𝕋}
    {ν : Measure (ZeroPathSpace 𝕋 h𝕋)} {t : 𝕋} {f g : ZeroPathSpace 𝕋 h𝕋 → ℝ}
    (hf : Measurable[completedFiltration 𝕋 h𝕋 ν t] f) (hfg : f =ᵐ[ν] g) :
    Measurable[completedFiltration 𝕋 h𝕋 ν t] g := by
  rw [completedFiltration_def, Filtration.nullAugment_apply] at hf ⊢
  intro s hs
  obtain ⟨A, hA, hAs⟩ := hf hs
  refine ⟨A, hA, ?_⟩
  have hpre : g ⁻¹' s =ᵐ[ν] f ⁻¹' s := by
    filter_upwards [hfg] with ω hω
    simp only [Set.mem_preimage, hω]
  exact hpre.trans hAs

/-- The restriction map `restrictMap 𝕋 h𝕋` preserves `stdWienerZeroMeasure` into
`sampledWienerMeasure 𝕋 h𝕋`. -/
theorem measurePreserving_restrictMap (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋) :
    MeasurePreserving (restrictMap 𝕋 h𝕋) stdWienerZeroMeasure (sampledWienerMeasure 𝕋 h𝕋) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  exact ⟨(restrictMap 𝕋 h𝕋).continuous.measurable, (sampledWienerMeasure_def 𝕋 h𝕋).symm⟩

/-- Whenever `s ≤ t` as real times, `restrictMap 𝕋 h𝕋` is measurable from
`zeroPathUnitFiltration t` to `naturalFiltration 𝕋 h𝕋 s`. -/
theorem measurable_restrictMap_naturalFiltration (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {s : 𝕋} {t : unitInterval} (hst : s.1 ≤ t.1) :
    @Measurable _ _ (zeroPathUnitFiltration t) (naturalFiltration 𝕋 h𝕋 s)
      (restrictMap 𝕋 h𝕋) := by
  rw [measurable_iff_comap_le, naturalFiltration_def, Filtration.natural]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun u hu ↦ ?_
  have hut : h𝕋.toUnitInterval u ≤ t := by
    change (h𝕋.toUnitInterval u : ℝ) ≤ t.1
    rw [h𝕋.toUnitInterval_apply]
    exact (Subtype.coe_le_coe.mpr hu).trans hst
  have hcomp :
      ((fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) u) ∘ restrictMap 𝕋 h𝕋) =
        fun η : ZeroPathUnitInterval ↦ (η : C(unitInterval, ℝ)) (h𝕋.toUnitInterval u) := by
    funext η
    exact restrictMap_apply 𝕋 h𝕋 η u
  rw [hcomp, ← measurable_iff_comap_le]
  have h_adapt := Filtration.stronglyAdapted_natural
    (fun (r : unitInterval) ↦
      show StronglyMeasurable (fun η : ZeroPathUnitInterval ↦ (η : C(unitInterval, ℝ)) r) from
        ((ContinuousMap.evalCLM ℝ (M := ℝ) r).continuous.comp
          continuous_subtype_val).measurable.stronglyMeasurable)
    (h𝕋.toUnitInterval u)
  rw [← zeroPathUnitFiltration_def] at h_adapt
  exact h_adapt.measurable.mono (zeroPathUnitFiltration.mono hut) le_rfl

/-- Whenever `s ≤ t` as real times, `restrictMap 𝕋 h𝕋` is measurable from
`zeroPathUnitCompletedFiltration t` to `completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) s`. -/
theorem measurable_restrictMap_completedFiltration (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    {s : 𝕋} {t : unitInterval} (hst : s.1 ≤ t.1) :
    @Measurable _ _ (zeroPathUnitCompletedFiltration t)
        (completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) s)
      (restrictMap 𝕋 h𝕋) := by
  intro A hA
  rw [completedFiltration_def, Filtration.measurableSet_nullAugment_iff] at hA
  obtain ⟨B, hB, hAB⟩ := hA
  rw [zeroPathUnitCompletedFiltration_apply, ← Filtration.nullAugment_apply,
    Filtration.measurableSet_nullAugment_iff]
  refine ⟨restrictMap 𝕋 h𝕋 ⁻¹' B, measurable_restrictMap_naturalFiltration 𝕋 h𝕋 hst hB, ?_⟩
  exact (measurePreserving_restrictMap 𝕋 h𝕋).quasiMeasurePreserving.preimage_ae_eq hAB

/-- Lift of a sampled Cameron–Martin shift `f : C_𝕋 → H_𝕋` to `ZeroPathUnitInterval → H¹` via
`restrictCMAdjoint 𝕋 h𝕋`. -/
noncomputable def liftCameronMartinShift (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (f : ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋)
    (η : ZeroPathUnitInterval) : CameronMartinSpace :=
  restrictCMAdjoint 𝕋 h𝕋 (f (restrictMap 𝕋 h𝕋 η))

/-- Definitional formula for `liftCameronMartinShift`. -/
theorem liftCameronMartinShift_def (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (f : ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) :
    liftCameronMartinShift 𝕋 h𝕋 f =
      fun η ↦ restrictCMAdjoint 𝕋 h𝕋 (f (restrictMap 𝕋 h𝕋 η)) := by rfl

/-- Pointwise evaluation formula for `liftCameronMartinShift`. -/
@[simp, grind =]
theorem liftCameronMartinShift_apply (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (f : ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋) (η : ZeroPathUnitInterval) :
    liftCameronMartinShift 𝕋 h𝕋 f η = restrictCMAdjoint 𝕋 h𝕋 (f (restrictMap 𝕋 h𝕋 η)) := by rfl

/-- The lifted shift `liftCameronMartinShift 𝕋 h𝕋 f` belongs to `L²(μ_W, H¹)` whenever `f`
represents an element of `L²_a(μ_𝕋, H_𝕋)`. -/
theorem memLp_liftCameronMartinShift (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) {f : ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋}
    (hf : f =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))) :
    MemLp (liftCameronMartinShift 𝕋 h𝕋 f) 2 stdWienerZeroMeasure := by
  have hf_mem : MemLp f 2 (sampledWienerMeasure 𝕋 h𝕋) :=
    (Lp.memLp _).ae_eq hf.symm
  have hf_comp : MemLp (f ∘ restrictMap 𝕋 h𝕋) 2 stdWienerZeroMeasure :=
    hf_mem.comp_measurePreserving (measurePreserving_restrictMap 𝕋 h𝕋)
  rw [liftCameronMartinShift_def]
  exact (restrictCMAdjoint 𝕋 h𝕋).comp_memLp' hf_comp

/-- For any representative `f` of `u : AdaptedL2Shift 𝕋 h𝕋`, the lifted shift
`liftCameronMartinShift 𝕋 h𝕋 f` is an adapted `L²` Cameron–Martin shift on
`ZeroPathUnitInterval`. -/
theorem isAdaptedCameronMartinShift_liftCameronMartinShift (𝕋 : TimeScale)
    (h𝕋 : IsUnitTimeScale 𝕋) (u : AdaptedL2Shift 𝕋 h𝕋)
    {f : ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋}
    (hf : f =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))) :
    IsAdaptedCameronMartinShift (liftCameronMartinShift 𝕋 h𝕋 f) := by
  rw [isAdaptedCameronMartinShift_iff]
  refine ⟨memLp_liftCameronMartinShift 𝕋 h𝕋 u hf, fun t ↦ ?_⟩
  obtain ⟨hu_eval, hu_deriv⟩ := (mem_adaptedL2Submodule_iff 𝕋 h𝕋 u.1).mp u.2
  have hf_eval : ∀ s : 𝕋,
      Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) s]
        (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f ω) : C(𝕋, ℝ)) s) := fun s ↦ by
    refine measurable_completedFiltration_congr (hu_eval s) ?_
    filter_upwards [hf] with ω hω
    rw [hω]
  have hf_deriv : ∀ s : 𝕋, 𝕋.IsRightScattered s.1 →
      Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) s]
        (fun ω ↦ (f ω).derivAtRS s) := fun s hs ↦ by
    refine measurable_completedFiltration_congr (hu_deriv s hs) ?_
    filter_upwards [hf] with ω hω
    rw [hω]
  by_cases ht : (t : ℝ) ∈ 𝕋
  · let s : 𝕋 := ⟨t.1, ht⟩
    have hst : h𝕋.toUnitInterval s = t := Subtype.ext (h𝕋.toUnitInterval_apply s)
    have hfun :
        (fun η : ZeroPathUnitInterval ↦
          (cameronMartinEmb (liftCameronMartinShift 𝕋 h𝕋 f η) : C(unitInterval, ℝ)) t) =
        (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f ω) : C(𝕋, ℝ)) s) ∘
          restrictMap 𝕋 h𝕋 := by
      funext η
      rw [liftCameronMartinShift_apply, Function.comp_apply, ← hst,
        cameronMartinEmb_restrictCMAdjoint_apply_mem]
    rw [hfun]
    exact (hf_eval s).comp (measurable_restrictMap_completedFiltration 𝕋 h𝕋 (le_rfl : s.1 ≤ t.1))
  · let a : 𝕋 := ⟨𝕋.rho t.1, rho_mem_unitInterval 𝕋 h𝕋 t.2⟩
    have ha_le : a.1 ≤ t.1 := 𝕋.rho_le t.1
    have ha_rs : 𝕋.IsRightScattered a.1 := isRightScattered_rho_of_notMem 𝕋 h𝕋 ht
    have hfun :
        (fun η : ZeroPathUnitInterval ↦
          (cameronMartinEmb (liftCameronMartinShift 𝕋 h𝕋 f η) : C(unitInterval, ℝ)) t) =
        fun η ↦
          (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f (restrictMap 𝕋 h𝕋 η)) : C(𝕋, ℝ)) a +
            ((t : ℝ) - a.1) * (f (restrictMap 𝕋 h𝕋 η)).derivAtRS a := by
      funext η
      rw [liftCameronMartinShift_apply]
      exact cameronMartinEmb_restrictCMAdjoint_apply_notMem 𝕋 h𝕋 (f (restrictMap 𝕋 h𝕋 η)) ht
    rw [hfun]
    have hm1 : Measurable[zeroPathUnitCompletedFiltration t]
        (fun η ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f (restrictMap 𝕋 h𝕋 η)) : C(𝕋, ℝ)) a) :=
      (hf_eval a).comp (measurable_restrictMap_completedFiltration 𝕋 h𝕋 ha_le)
    have hm2 : Measurable[zeroPathUnitCompletedFiltration t]
        (fun η ↦ ((t : ℝ) - a.1) * (f (restrictMap 𝕋 h𝕋 η)).derivAtRS a) :=
      measurable_const.mul
        ((hf_deriv a ha_rs).comp (measurable_restrictMap_completedFiltration 𝕋 h𝕋 ha_le))
    exact hm1.add hm2

/-- If `u : AdaptedL2Shift 𝕋 h𝕋` is almost surely bounded, then its lift
`liftCameronMartinShift 𝕋 h𝕋 f` is a bounded adapted Cameron–Martin shift on
`ZeroPathUnitInterval`. -/
theorem isBoundedAdaptedCameronMartinShift_liftCameronMartinShift (𝕋 : TimeScale)
    (h𝕋 : IsUnitTimeScale 𝕋) {u : AdaptedL2Shift 𝕋 h𝕋} (hu : IsBoundedAdaptedShift u)
    {f : ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋}
    (hf : f =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))) :
    IsBoundedAdaptedCameronMartinShift (liftCameronMartinShift 𝕋 h𝕋 f) := by
  rw [isBoundedAdaptedCameronMartinShift_iff]
  refine ⟨isAdaptedCameronMartinShift_liftCameronMartinShift 𝕋 h𝕋 u hf, ?_⟩
  obtain ⟨c, hc, hbdd⟩ := (isBoundedAdaptedShift_iff u).mp hu
  refine ⟨c, hc, ?_⟩
  have hf_bdd : ∀ᵐ ω ∂sampledWienerMeasure 𝕋 h𝕋, ‖f ω‖ < c := by
    filter_upwards [hbdd, hf] with ω hω heq
    rwa [heq]
  filter_upwards [(measurePreserving_restrictMap 𝕋 h𝕋).quasiMeasurePreserving.ae hf_bdd]
    with η hη
  rw [liftCameronMartinShift_apply, norm_restrictCMAdjoint]
  exact hη

/-- Pushforward factorization along `restrictMap 𝕋 h𝕋`: transporting `μ_𝕋` by
`shiftTransport 𝕋 h𝕋 u` equals restricting the lifted transport on `ZeroPathUnitInterval`. -/
theorem map_shiftTransport_eq_map_restrictMap (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    (sampledWienerMeasure 𝕋 h𝕋).map (shiftTransport 𝕋 h𝕋 u) =
      (stdWienerZeroMeasure.map
        (fun η ↦ η + cameronMartinEmb
          (liftCameronMartinShift 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u) η))).map (restrictMap 𝕋 h𝕋) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  have h_shift_meas : Measurable (shiftTransport 𝕋 h𝕋 u) :=
    measurable_shiftTransport 𝕋 h𝕋 u
  have hJ_meas : Measurable (restrictMap 𝕋 h𝕋) :=
    (restrictMap 𝕋 h𝕋).continuous.measurable
  have h_lift_sm : StronglyMeasurable
      (fun η ↦ cameronMartinEmb (liftCameronMartinShift 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u) η)) := by
    have h1 : StronglyMeasurable (liftCameronMartinShift 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u)) :=
      (restrictCMAdjoint 𝕋 h𝕋).continuous.comp_stronglyMeasurable
        ((stronglyMeasurable_shiftRep 𝕋 h𝕋 u).comp_measurable hJ_meas)
    exact cameronMartinEmb.continuous.comp_stronglyMeasurable h1
  have h_lift_meas : Measurable
      (fun η : ZeroPathUnitInterval ↦
        η + cameronMartinEmb (liftCameronMartinShift 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u) η)) :=
    measurable_id.add h_lift_sm.measurable
  have hcomp :
      shiftTransport 𝕋 h𝕋 u ∘ restrictMap 𝕋 h𝕋 =
        restrictMap 𝕋 h𝕋 ∘
          fun η ↦ η + cameronMartinEmb (liftCameronMartinShift 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u) η) := by
    funext η
    simp only [Function.comp_apply, shiftTransport_apply, liftCameronMartinShift_apply, map_add,
      restrictMap_cameronMartinEmb_restrictCMAdjoint]
  calc
    (sampledWienerMeasure 𝕋 h𝕋).map (shiftTransport 𝕋 h𝕋 u)
      = (stdWienerZeroMeasure.map (restrictMap 𝕋 h𝕋)).map (shiftTransport 𝕋 h𝕋 u) := by
        rw [sampledWienerMeasure_def]
    _ = stdWienerZeroMeasure.map (shiftTransport 𝕋 h𝕋 u ∘ restrictMap 𝕋 h𝕋) := by
        rw [Measure.map_map h_shift_meas hJ_meas]
    _ = stdWienerZeroMeasure.map
          (restrictMap 𝕋 h𝕋 ∘
            fun η ↦ η + cameronMartinEmb (liftCameronMartinShift 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u) η)) := by
        rw [hcomp]
    _ = (stdWienerZeroMeasure.map
          (fun η ↦ η + cameronMartinEmb (liftCameronMartinShift 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u) η))).map
          (restrictMap 𝕋 h𝕋) := by
        rw [← Measure.map_map hJ_meas h_lift_meas]

/-! ### 3. Sampled Kailath–Zakai Absolute Continuity and Equivalence -/

/-- For every adapted `L²` shift `u : AdaptedL2Shift 𝕋 h𝕋`, the pushed-forward measure
`(sampledWienerMeasure 𝕋 h𝕋).map (shiftTransport 𝕋 h𝕋 u)` is absolutely continuous with respect
to `sampledWienerMeasure 𝕋 h𝕋`. -/
theorem map_shiftTransport_absolutelyContinuous (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    (sampledWienerMeasure 𝕋 h𝕋).map (shiftTransport 𝕋 h𝕋 u) ≪ sampledWienerMeasure 𝕋 h𝕋 := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  have hJ_meas : Measurable (restrictMap 𝕋 h𝕋) := (restrictMap 𝕋 h𝕋).continuous.measurable
  have had : IsAdaptedCameronMartinShift (liftCameronMartinShift 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u)) :=
    isAdaptedCameronMartinShift_liftCameronMartinShift 𝕋 h𝕋 u (shiftRep_ae_eq 𝕋 h𝕋 u)
  have hac := (kailathZakai_map_add_absolutelyContinuous had).map hJ_meas
  rwa [← map_shiftTransport_eq_map_restrictMap 𝕋 h𝕋 u, ← sampledWienerMeasure_def] at hac

/-- For every bounded adapted shift `u : AdaptedL2Shift 𝕋 h𝕋`, the pushed-forward measure
`(sampledWienerMeasure 𝕋 h𝕋).map (shiftTransport 𝕋 h𝕋 u)` is mutually absolutely continuous
(equivalent) with `sampledWienerMeasure 𝕋 h𝕋`. -/
theorem map_shiftTransport_equivalent (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) (hu : IsBoundedAdaptedShift u) :
    (sampledWienerMeasure 𝕋 h𝕋).map (shiftTransport 𝕋 h𝕋 u) ≪ sampledWienerMeasure 𝕋 h𝕋 ∧
      sampledWienerMeasure 𝕋 h𝕋 ≪ (sampledWienerMeasure 𝕋 h𝕋).map (shiftTransport 𝕋 h𝕋 u) := by
  have : CompactSpace 𝕋 := h𝕋.compactSpace
  have hJ_meas : Measurable (restrictMap 𝕋 h𝕋) := (restrictMap 𝕋 h𝕋).continuous.measurable
  have hbdd :
      IsBoundedAdaptedCameronMartinShift (liftCameronMartinShift 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u)) :=
    isBoundedAdaptedCameronMartinShift_liftCameronMartinShift 𝕋 h𝕋 hu (shiftRep_ae_eq 𝕋 h𝕋 u)
  obtain ⟨h1, h2⟩ := kailathZakai_map_add_equivalent hbdd
  refine ⟨map_shiftTransport_absolutelyContinuous 𝕋 h𝕋 u, ?_⟩
  have h2m := h2.map hJ_meas
  rwa [← sampledWienerMeasure_def, ← map_shiftTransport_eq_map_restrictMap 𝕋 h𝕋 u] at h2m

/-- Absolute continuity of the transported measure for an arbitrary `μ_𝕋`-a.e. representative
`f : C_𝕋 → H_𝕋` of an adapted `L²` shift `u`. -/
theorem map_transportMap_absolutelyContinuous_of_ae_eq (𝕋 : TimeScale)
    (h𝕋 : IsUnitTimeScale 𝕋) (u : AdaptedL2Shift 𝕋 h𝕋)
    {f : ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋}
    (hf : f =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))) :
    (sampledWienerMeasure 𝕋 h𝕋).map
        (transportMap (fun ω ↦ SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f ω))) ≪
      sampledWienerMeasure 𝕋 h𝕋 := by
  rw [map_transportMap_eq_shiftTransport_of_ae_eq 𝕋 h𝕋 u hf]
  exact map_shiftTransport_absolutelyContinuous 𝕋 h𝕋 u

/-- Equivalence of the transported measure with `μ_𝕋` for an arbitrary `μ_𝕋`-a.e.
representative `f : C_𝕋 → H_𝕋` of a bounded adapted shift `u`. -/
theorem map_transportMap_equivalent_of_ae_eq (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) (hu : IsBoundedAdaptedShift u)
    {f : ZeroPathSpace 𝕋 h𝕋 → SampledCameronMartin 𝕋 h𝕋}
    (hf : f =ᵐ[sampledWienerMeasure 𝕋 h𝕋]
      (u : Lp (SampledCameronMartin 𝕋 h𝕋) 2 (sampledWienerMeasure 𝕋 h𝕋))) :
    (sampledWienerMeasure 𝕋 h𝕋).map
          (transportMap (fun ω ↦ SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f ω))) ≪
        sampledWienerMeasure 𝕋 h𝕋 ∧
      sampledWienerMeasure 𝕋 h𝕋 ≪
        (sampledWienerMeasure 𝕋 h𝕋).map
          (transportMap (fun ω ↦ SampledCameronMartin.toZeroPath 𝕋 h𝕋 (f ω))) := by
  rw [map_transportMap_eq_shiftTransport_of_ae_eq 𝕋 h𝕋 u hf]
  exact map_shiftTransport_equivalent 𝕋 h𝕋 u hu

/-- The canonical transport `shiftTransport 𝕋 h𝕋 u` is quasi-measure-preserving with respect to
`sampledWienerMeasure 𝕋 h𝕋`. -/
theorem quasiMeasurePreserving_shiftTransport (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) :
    QuasiMeasurePreserving (shiftTransport 𝕋 h𝕋 u)
      (sampledWienerMeasure 𝕋 h𝕋) (sampledWienerMeasure 𝕋 h𝕋) :=
  ⟨(measurable_shiftTransport 𝕋 h𝕋 u).aemeasurable,
    map_shiftTransport_absolutelyContinuous 𝕋 h𝕋 u⟩

/-- At every `t : 𝕋`, `shiftTransport 𝕋 h𝕋 u` is measurable from `completedFiltration 𝕋 h𝕋 μ_𝕋 t`
to `naturalFiltration 𝕋 h𝕋 t`. -/
theorem measurable_shiftTransport_completedFiltration (𝕋 : TimeScale) (h𝕋 : IsUnitTimeScale 𝕋)
    (u : AdaptedL2Shift 𝕋 h𝕋) (t : 𝕋) :
    @Measurable _ _
        (completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t) (naturalFiltration 𝕋 h𝕋 t)
      (shiftTransport 𝕋 h𝕋 u) := by
  rw [measurable_iff_comap_le, naturalFiltration_def, Filtration.natural]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun s hs ↦ ?_
  rw [← measurable_iff_comap_le]
  change Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t]
    (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (shiftTransport 𝕋 h𝕋 u ω : C(𝕋, ℝ)) s)
  have hev : (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (shiftTransport 𝕋 h𝕋 u ω : C(𝕋, ℝ)) s) =
      fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) s +
        (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u ω) : C(𝕋, ℝ)) s := by
    funext ω
    simp [shiftTransport_apply]
  have h_nat : Measurable[naturalFiltration 𝕋 h𝕋 s]
      (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) s) := by
    have h_adapt := Filtration.stronglyAdapted_natural
      (fun r ↦ (continuous_eval_zeroPath 𝕋 h𝕋 r).stronglyMeasurable) s
    rw [← naturalFiltration_def] at h_adapt
    exact h_adapt.measurable
  have hm1 : Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t]
      (fun ω : ZeroPathSpace 𝕋 h𝕋 ↦ (ω : C(𝕋, ℝ)) s) := by
    refine h_nat.mono ?_ le_rfl
    rw [completedFiltration_def]
    exact ((naturalFiltration 𝕋 h𝕋).mono hs).trans
      ((naturalFiltration 𝕋 h𝕋).le_nullAugment (sampledWienerMeasure 𝕋 h𝕋) t)
  have hm2s : Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) s]
      (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u ω) : C(𝕋, ℝ)) s) := by
    refine measurable_completedFiltration_congr
      (((mem_adaptedL2Submodule_iff 𝕋 h𝕋 u.1).mp u.2).1 s) ?_
    filter_upwards [shiftRep_ae_eq 𝕋 h𝕋 u] with ω hω
    rw [hω]
  have hm2 : Measurable[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t]
      (fun ω ↦ (SampledCameronMartin.toZeroPath 𝕋 h𝕋 (shiftRep 𝕋 h𝕋 u ω) : C(𝕋, ℝ)) s) :=
    hm2s.mono ((completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋)).mono hs) le_rfl
  rw [hev]
  exact hm1.add hm2

/-- Preimages under `shiftTransport 𝕋 h𝕋 u` preserve measurability in `completedFiltration` at
every time `t : 𝕋`. -/
theorem measurable_shiftTransport_completedFiltration_self (𝕋 : TimeScale)
    (h𝕋 : IsUnitTimeScale 𝕋) (u : AdaptedL2Shift 𝕋 h𝕋) (t : 𝕋) :
    @Measurable _ _
        (completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t)
        (completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t)
      (shiftTransport 𝕋 h𝕋 u) := by
  intro A hA
  rw [completedFiltration_def, Filtration.measurableSet_nullAugment_iff] at hA
  obtain ⟨B, hB, hAB⟩ := hA
  have hB' : MeasurableSet[completedFiltration 𝕋 h𝕋 (sampledWienerMeasure 𝕋 h𝕋) t]
      (shiftTransport 𝕋 h𝕋 u ⁻¹' B) :=
    measurable_shiftTransport_completedFiltration 𝕋 h𝕋 u t hB
  rw [completedFiltration_def, Filtration.measurableSet_nullAugment_iff] at hB' ⊢
  obtain ⟨C, hC, hBC⟩ := hB'
  exact ⟨C, hC,
    ((quasiMeasurePreserving_shiftTransport 𝕋 h𝕋 u).preimage_ae_eq hAB).trans hBC⟩

end Papers.arxiv_2103_12093
