/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Negro, "Sample distribution theory
   using Coarea Formula", arXiv:2110.01441v1, https://arxiv.org/abs/2110.01441v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.MeasureTheory.Constructions.EuclideanSpace
public import TauCeti.MeasureTheory.Measure.Hausdorff
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import TauCeti.Probability.Density

import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Preliminaries for Sample Distribution Theory

This module formalizes the measure-theoretic and probability-theoretic foundations of
Section 2 (`\label{preliminaries}`) and the Hausdorff measure normalization conventions of
Section 3 (`\label{Section AC}`) of Luigi Negro, *"Sample distribution theory using Coarea
Formula"* (`arXiv:2110.01441`):

1. **Measures with density and Radon–Nikodym uniqueness**: `HasMeasureDensity μ ν f` expresses
   `μ = ν.withDensity (fun x ↦ ENNReal.ofReal (f x))` with `AEMeasurable f ν` and `0 ≤ᵐ[ν] f`,
   implying `μ ≪ ν`, set-integral evaluation, and almost-everywhere uniqueness when `ν` is
   `SigmaFinite`.
2. **Vector random variables, statistics, and induced laws**: `IsAbsContRandomVec X P fX` (and
   its one-dimensional counterpart `IsAbsContRealRV X P fX`), `IsDiscreteRandomVec X P I fX`,
   and `IsStatistic X Y φ`.
3. **Independent and i.i.d. random samples**: product density `f_X(x) = ∏ i, f_i(x i)` for
   independent absolutely continuous coordinates (`isAbsContRandomVec_of_iIndepFun`) and i.i.d.
   random samples (`isAbsContRandomVec_of_iid`).
4. **Euclidean Hausdorff measure conventions**: normalization `μHE[k] = volume` on
   `EuclideanSpace ℝ (Fin k)`, counting-measure identification for `μHE[0]`, and `μHE[1] = μH[1]`.

## Main declarations

* `Papers.arxiv_2110_01441.HasMeasureDensity`
* `Papers.arxiv_2110_01441.IsAbsContRandomVec`
* `Papers.arxiv_2110_01441.IsAbsContRealRV`
* `Papers.arxiv_2110_01441.IsDiscreteRandomVec`
* `Papers.arxiv_2110_01441.IsStatistic`
* `Papers.arxiv_2110_01441.isAbsContRandomVec_of_iIndepFun`
* `Papers.arxiv_2110_01441.isAbsContRandomVec_of_iid`

## Source correspondence

* `SamplingDistrTheory.tex` (`\label{preliminaries}`, lines
  185–222, and Hausdorff measure normalization in `\label{Section AC}`, lines 168, 241–248).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_01441

/-! ### 1. Measures with Density and Radon–Nikodym Uniqueness -/

section MeasureDensity

variable {α : Type*} [MeasurableSpace α]

/-- A measure `μ` on `(α, Σ)` has nonnegative density `f : α → ℝ` with respect to `ν` if `f` is
a.e. measurable, nonnegative `ν`-a.e., and `μ = ν.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
@[expose] def HasMeasureDensity (μ ν : Measure α) (f : α → ℝ) : Prop :=
  AEMeasurable f ν ∧ (0 ≤ᵐ[ν] f) ∧ μ = ν.withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional unfolding of `HasMeasureDensity`. -/
theorem hasMeasureDensity_def (μ ν : Measure α) (f : α → ℝ) :
    HasMeasureDensity μ ν f =
      (AEMeasurable f ν ∧ (0 ≤ᵐ[ν] f) ∧ μ = ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
  rfl

/-- Equivalence unfolding of `HasMeasureDensity`. -/
@[simp, grind =]
theorem hasMeasureDensity_iff {μ ν : Measure α} {f : α → ℝ} :
    HasMeasureDensity μ ν f ↔
      AEMeasurable f ν ∧ (0 ≤ᵐ[ν] f) ∧ μ = ν.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
  Iff.rfl

/-- A measure possessing a density with respect to `ν` is absolutely continuous with respect to
`ν`. -/
theorem HasMeasureDensity.absolutelyContinuous {μ ν : Measure α} {f : α → ℝ}
    (h : HasMeasureDensity μ ν f) : μ ≪ ν := by
  rw [h.2.2]
  exact withDensity_absolutelyContinuous ν _

/-- Evaluation of `μ` on any measurable set `B` as a Bochner integral when `f` is integrable on `B`.
-/
theorem HasMeasureDensity.measureReal_eq_setIntegral {μ ν : Measure α} {f : α → ℝ}
    (h : HasMeasureDensity μ ν f) {B : Set α} (hB : MeasurableSet B)
    (hint : IntegrableOn f B ν) :
    μ.real B = ∫ x in B, f x ∂ν := by
  rw [h.2.2]
  exact TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_restrict_of_ae h.2.1) hB hint.aemeasurable

/-- If `μ` is finite and has density `f` with respect to `ν`, then `f` is integrable against `ν`
and `μ.real B = ∫ x in B, f x ∂ν` for every measurable set `B`. -/
theorem HasMeasureDensity.integrable {μ ν : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (h : HasMeasureDensity μ ν f) : Integrable f ν :=
  TauCeti.Probability.integrable_of_eq_withDensity h.2.2 h.1 h.2.1

/-- If `μ` is finite and has density `f` with respect to `ν`, then `μ.real B = ∫ x in B, f x ∂ν`
for every measurable set `B`. -/
theorem HasMeasureDensity.measureReal_eq_setIntegral_of_isFiniteMeasure {μ ν : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (h : HasMeasureDensity μ ν f) {B : Set α}
    (hB : MeasurableSet B) :
    μ.real B = ∫ x in B, f x ∂ν :=
  h.measureReal_eq_setIntegral hB h.integrable.integrableOn

/-- Uniqueness of densities up to `ν`-null sets when `ν` is `SigmaFinite`. -/
theorem HasMeasureDensity.ae_eq {μ ν : Measure α} [SigmaFinite ν] {f g : α → ℝ}
    (hf : HasMeasureDensity μ ν f) (hg : HasMeasureDensity μ ν g) :
    f =ᵐ[ν] g := by
  have heq : ν.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      ν.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    hf.2.2.symm.trans hg.2.2
  have hae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[ν] fun x ↦ ENNReal.ofReal (g x) :=
    (withDensity_eq_iff_of_sigmaFinite hf.1.ennreal_ofReal hg.1.ennreal_ofReal).1 heq
  filter_upwards [hae, hf.2.1, hg.2.1] with x hx hfx hgx
  have h1 := congrArg ENNReal.toReal hx
  simpa [ENNReal.toReal_ofReal hfx, ENNReal.toReal_ofReal hgx] using h1

/-- A `SigmaFinite` measure `ν` and a finite measure `μ ≪ ν` admit a nonnegative real Radon–Nikodym
density `f` satisfying `HasMeasureDensity μ ν f`. -/
theorem exists_hasMeasureDensity_of_absolutelyContinuous {μ ν : Measure α}
    [IsFiniteMeasure μ] [SigmaFinite ν] (hll : μ ≪ ν) :
    ∃ f : α → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ HasMeasureDensity μ ν f := by
  refine ⟨fun x ↦ (μ.rnDeriv ν x).toReal,
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal,
    fun _ ↦ ENNReal.toReal_nonneg,
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal.aemeasurable,
    Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hrn := Measure.withDensity_rnDeriv_eq μ ν hll
  conv_lhs => rw [← hrn]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

end MeasureDensity

/-! ### 2. Random Variables, Statistics, and Induced Laws -/

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An absolutely continuous `k`-dimensional vector random variable
`X : Ω → EuclideanSpace ℝ (Fin k)` with Lebesgue density `fX : EuclideanSpace ℝ (Fin k) → ℝ`. -/
@[expose] def IsAbsContRandomVec {k : ℕ} (X : Ω → EuclideanSpace ℝ (Fin k)) (P : Measure Ω)
    (fX : EuclideanSpace ℝ (Fin k) → ℝ) : Prop :=
  AEMeasurable X P ∧ HasMeasureDensity (P.map X) volume fX

/-- Definitional unfolding of `IsAbsContRandomVec`. -/
theorem isAbsContRandomVec_def {k : ℕ} (X : Ω → EuclideanSpace ℝ (Fin k)) (P : Measure Ω)
    (fX : EuclideanSpace ℝ (Fin k) → ℝ) :
    IsAbsContRandomVec X P fX = (AEMeasurable X P ∧ HasMeasureDensity (P.map X) volume fX) :=
  rfl

/-- Equivalence unfolding of `IsAbsContRandomVec`. -/
@[simp, grind =]
theorem isAbsContRandomVec_iff {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} {P : Measure Ω}
    {fX : EuclideanSpace ℝ (Fin k) → ℝ} :
    IsAbsContRandomVec X P fX ↔ AEMeasurable X P ∧ HasMeasureDensity (P.map X) volume fX :=
  Iff.rfl

/-- An absolutely continuous `k`-dimensional random variable has `HasPDF X P volume` with
`pdf X P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (fX x)`. -/
theorem IsAbsContRandomVec.hasPDF {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} {P : Measure Ω}
    {fX : EuclideanSpace ℝ (Fin k) → ℝ} (hX : IsAbsContRandomVec X P fX) :
    HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity hX.2.1.ennreal_ofReal ⟨hX.1, hX.2.2.2⟩

/-- Identification of Mathlib's `pdf X P volume` with `ENNReal.ofReal ∘ fX`. -/
theorem IsAbsContRandomVec.pdf_ae_eq {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} {P : Measure Ω}
    {fX : EuclideanSpace ℝ (Fin k) → ℝ} (hX : IsAbsContRandomVec X P fX) :
    pdf X P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (fX x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hX.2.1.ennreal_ofReal ⟨hX.1, hX.2.2.2⟩

/-- Evaluation of `P.real (X ⁻¹' A)` for any Borel set `A ⊆ EuclideanSpace ℝ (Fin k)`. -/
theorem IsAbsContRandomVec.prob_preimage_eq_setIntegral {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} {fX : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P fX) {A : Set (EuclideanSpace ℝ (Fin k))} (hA : MeasurableSet A) :
    P.real (X ⁻¹' A) = ∫ x in A, fX x := by
  have hfin : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  rw [← hX.2.measureReal_eq_setIntegral_of_isFiniteMeasure hA,
    Measure.real_def, Measure.real_def, Measure.map_apply₀ hX.1 hA.nullMeasurableSet]

/-- A one-dimensional real-valued absolutely continuous random variable `X : Ω → ℝ` with Lebesgue
density `fX : ℝ → ℝ`. -/
@[expose] def IsAbsContRealRV (X : Ω → ℝ) (P : Measure Ω) (fX : ℝ → ℝ) : Prop :=
  AEMeasurable X P ∧ HasMeasureDensity (P.map X) volume fX

/-- Definitional unfolding of `IsAbsContRealRV`. -/
theorem isAbsContRealRV_def (X : Ω → ℝ) (P : Measure Ω) (fX : ℝ → ℝ) :
    IsAbsContRealRV X P fX = (AEMeasurable X P ∧ HasMeasureDensity (P.map X) volume fX) :=
  rfl

/-- Equivalence unfolding of `IsAbsContRealRV`. -/
@[simp, grind =]
theorem isAbsContRealRV_iff {X : Ω → ℝ} {P : Measure Ω} {fX : ℝ → ℝ} :
    IsAbsContRealRV X P fX ↔ AEMeasurable X P ∧ HasMeasureDensity (P.map X) volume fX :=
  Iff.rfl

/-- Evaluation of `P.real (X ⁻¹' A)` for a one-dimensional absolutely continuous random variable. -/
theorem IsAbsContRealRV.prob_preimage_eq_setIntegral {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {fX : ℝ → ℝ} (hX : IsAbsContRealRV X P fX) {A : Set ℝ} (hA : MeasurableSet A) :
    P.real (X ⁻¹' A) = ∫ x in A, fX x := by
  have hfin : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  rw [← hX.2.measureReal_eq_setIntegral_of_isFiniteMeasure hA,
    Measure.real_def, Measure.real_def, Measure.map_apply₀ hX.1 hA.nullMeasurableSet]

/-- Bridge between a one-dimensional real random variable `X : Ω → ℝ` and a `1`-dimensional
Euclidean vector random variable `Ω → EuclideanSpace ℝ (Fin 1)`. -/
theorem isAbsContRandomVec_finOne_iff {X : Ω → ℝ} {P : Measure Ω} {fX : ℝ → ℝ} :
    IsAbsContRandomVec (fun ω ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ X ω)) P
        (fun x ↦ fX (x.ofLp 0)) ↔
      IsAbsContRealRV X P fX := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he_mp : MeasurePreserving e volume volume := by
    have h1 := (measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)).symm
      (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
        (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)) volume := by
      convert PiLp.volume_preserving_toLp (Fin 1)
      rfl
    exact h2.comp h1
  have hcomp : (fun ω ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ X ω)) = e ∘ X := rfl
  constructor
  · rintro ⟨hmeas, hf_m, hf_nn, hmap⟩
    have hXm : AEMeasurable X P := by
      have : X = e.symm ∘ (e ∘ X) := by ext ω; simp
      rw [this]; exact e.symm.measurable.comp_aemeasurable (hcomp ▸ hmeas)
    refine ⟨hXm, ?_, ?_, ?_⟩
    · have : fX = (fun x ↦ fX (x.ofLp 0)) ∘ e := rfl
      rw [this]; exact hf_m.comp_quasiMeasurePreserving he_mp.quasiMeasurePreserving
    · exact he_mp.quasiMeasurePreserving.ae hf_nn
    · have hmap_eq : (P.map X).map e = P.map (e ∘ X) :=
        e.measurable.aemeasurable.map_map_of_aemeasurable hXm
      rw [← hcomp] at hmap_eq
      rw [hmap] at hmap_eq
      have hwd : (volume.withDensity fun x ↦ ENNReal.ofReal (fX (x.ofLp 0))).map e.symm =
          volume.withDensity fun t ↦ ENNReal.ofReal (fX t) := by
        rw [e.symm.map_withDensity, he_mp.symm.map_eq]
        rfl
      calc P.map X = (P.map X).map (e.symm ∘ e) := by simp
        _ = ((P.map X).map e).map e.symm :=
            (Measure.map_map e.symm.measurable e.measurable).symm
        _ = volume.withDensity fun t ↦ ENNReal.ofReal (fX t) := by rw [hmap_eq, hwd]
  · rintro ⟨hXm, hf_m, hf_nn, hmap⟩
    refine ⟨hcomp ▸ e.measurable.comp_aemeasurable hXm, ?_, ?_, ?_⟩
    · have : (fun x : EuclideanSpace ℝ (Fin 1) ↦ fX (x.ofLp 0)) = fX ∘ e.symm := rfl
      rw [this]; exact hf_m.comp_quasiMeasurePreserving he_mp.symm.quasiMeasurePreserving
    · exact he_mp.symm.quasiMeasurePreserving.ae hf_nn
    · rw [hcomp, ← e.measurable.aemeasurable.map_map_of_aemeasurable hXm, hmap,
        e.map_withDensity, he_mp.map_eq]
      rfl

/-- A discrete random variable `X : Ω → EuclideanSpace ℝ (Fin k)` supported on a countable subset
`I` with probability mass function `fX` with respect to `μHE[0].restrict I`. -/
def IsDiscreteRandomVec {k : ℕ} (X : Ω → EuclideanSpace ℝ (Fin k)) (P : Measure Ω)
    (I : Set (EuclideanSpace ℝ (Fin k))) (fX : EuclideanSpace ℝ (Fin k) → ℝ) : Prop :=
  AEMeasurable X P ∧ I.Countable ∧ HasMeasureDensity (P.map X) (μHE[0].restrict I) fX

/-- Definitional unfolding of `IsDiscreteRandomVec`. -/
theorem isDiscreteRandomVec_def {k : ℕ} (X : Ω → EuclideanSpace ℝ (Fin k)) (P : Measure Ω)
    (I : Set (EuclideanSpace ℝ (Fin k))) (fX : EuclideanSpace ℝ (Fin k) → ℝ) :
    IsDiscreteRandomVec X P I fX =
      (AEMeasurable X P ∧ I.Countable ∧ HasMeasureDensity (P.map X) (μHE[0].restrict I) fX) :=
  by rfl

/-- Evaluation of `P.real (X ⁻¹' A)` for any subset `A ⊆ EuclideanSpace ℝ (Fin k)` via the
probability mass function `fX` of a discrete random vector (`SamplingDistrTheory.tex`,
line 207). -/
theorem IsDiscreteRandomVec.prob_preimage_eq_tsum {P : Measure Ω}
    {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} {I : Set (EuclideanSpace ℝ (Fin k))}
    {fX : EuclideanSpace ℝ (Fin k) → ℝ} (hX : IsDiscreteRandomVec X P I fX)
    (A : Set (EuclideanSpace ℝ (Fin k))) :
    P.real (X ⁻¹' A) = ∑' a : ↥(I ∩ A), fX a.1 := by
  have hIm : MeasurableSet I := hX.2.1.measurableSet
  have hIAm : MeasurableSet (I ∩ A) := (hX.2.1.mono inter_subset_left).measurableSet
  have hnull_c : (P.map X) Iᶜ = 0 := by
    rw [hX.2.2.2.2, withDensity_apply _ hIm.compl, Measure.restrict_restrict hIm.compl]
    simp
  have hnull_sdiff : P (X ⁻¹' (A \ I)) = 0 := by
    have hpre_c : P (X ⁻¹' Iᶜ) = 0 := by
      rwa [Measure.map_apply₀ hX.1 hIm.compl.nullMeasurableSet] at hnull_c
    exact measure_mono_null (preimage_mono (Set.sdiff_subset_compl A I)) hpre_c
  have hP_eq : P (X ⁻¹' A) = P (X ⁻¹' (I ∩ A)) := by
    have hunion : X ⁻¹' A = (X ⁻¹' (A \ I)) ∪ (X ⁻¹' (I ∩ A)) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    rw [hunion]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull_sdiff, zero_add]))
      (measure_mono Set.subset_union_right)
  have hmap_eq : P (X ⁻¹' (I ∩ A)) = (P.map X) (I ∩ A) :=
    (Measure.map_apply₀ hX.1 hIAm.nullMeasurableSet).symm
  have htsum : (P.map X) (I ∩ A) = ∑' a : ↥(I ∩ A), ENNReal.ofReal (fX a.1) := by
    rw [hX.2.2.2.2, withDensity_apply _ hIAm, Measure.restrict_restrict hIAm,
      Set.inter_eq_left.mpr Set.inter_subset_left, Measure.euclideanHausdorffMeasure_zero,
      TauCeti.hausdorffMeasure_zero_eq_count, ← lintegral_indicator hIAm, lintegral_count]
    exact (tsum_subtype (I ∩ A) fun x ↦ ENNReal.ofReal (fX x)).symm
  have hnn : ∀ a ∈ I, 0 ≤ fX a := by
    intro a ha
    by_contra hlt
    have hmem : a ∈ {x | ¬ 0 ≤ fX x} := hlt
    have hnull : (μHE[0].restrict I) {x | ¬ 0 ≤ fX x} = 0 := ae_iff.mp hX.2.2.2.1
    have hsing : (μHE[0].restrict I) {a} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr hmem) hnull
    rw [Measure.restrict_apply (measurableSet_singleton a), singleton_inter_of_mem ha,
      Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count,
      Measure.count_singleton] at hsing
    exact one_ne_zero hsing
  rw [Measure.real_def, hP_eq, hmap_eq, htsum,
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine tsum_congr fun a ↦ ENNReal.toReal_ofReal (hnn a.1 a.2.1)

/-- Singleton probability mass evaluation for a discrete random vector (`SamplingDistrTheory.tex`,
line 209). -/
theorem IsDiscreteRandomVec.prob_singleton {P : Measure Ω}
    {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} {I : Set (EuclideanSpace ℝ (Fin k))}
    {fX : EuclideanSpace ℝ (Fin k) → ℝ} (hX : IsDiscreteRandomVec X P I fX)
    {a : EuclideanSpace ℝ (Fin k)} (ha : a ∈ I) :
    P.real (X ⁻¹' {a}) = fX a := by
  rw [hX.prob_preimage_eq_tsum {a}]
  exact tsum_eq_single (⟨a, ha, rfl⟩ : ↥(I ∩ {a})) fun b hb ↦ False.elim (hb (Subtype.ext b.2.2))

/-- A statistic `Y : Ω → EuclideanSpace ℝ (Fin n)` of data `X : Ω → EuclideanSpace ℝ (Fin k)` via
a measurable map `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)`. -/
def IsStatistic {k n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin k)) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) : Prop :=
  Measurable φ ∧ Y = φ ∘ X

omit [MeasurableSpace Ω] in
/-- Definitional unfolding of `IsStatistic`. -/
theorem isStatistic_def {k n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin k))
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    IsStatistic X Y φ = (Measurable φ ∧ Y = φ ∘ X) :=
  by rfl

/-- The distribution induced by a statistic `Y = φ ∘ X` is the pushforward `(P.map X).map φ`. -/
theorem IsStatistic.map_eq {k n : ℕ} {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin k)}
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hY : IsStatistic X Y φ) (hX : AEMeasurable X P) :
    P.map Y = (P.map X).map φ := by
  rw [hY.2, ← hY.1.aemeasurable.map_map_of_aemeasurable hX]

end RandomVariables

/-! ### 3. Independent and i.i.d. Random Samples -/

section IndependenceProductDensity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- If `X_1, ..., X_k : Ω → ℝ` are independent absolutely continuous random variables with
densities `f_1, ..., f_k`, then the vector `X = (X_1, ..., X_k) : Ω → EuclideanSpace ℝ (Fin k)` is
an absolutely continuous random variable with product density `f_X(x) = ∏ i, f_i(x_i)`. -/
theorem isAbsContRandomVec_of_iIndepFun {k : ℕ} {X : Fin k → Ω → ℝ} {f : Fin k → ℝ → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, IsAbsContRealRV (X i) P (f i)) :
    IsAbsContRandomVec
      (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm (fun i ↦ X i ω)) P
      (fun x ↦ ∏ i : Fin k, f i (x.ofLp i)) := by
  let e : (Fin k → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin k) := MeasurableEquiv.toLp 2 (Fin k → ℝ)
  have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) volume := by
    convert PiLp.volume_preserving_toLp (Fin k)
    rfl
  have hpi_law : (P.map fun ω (i : Fin k) ↦ X i ω) = Measure.pi fun i ↦ P.map (X i) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX i).1).1 hindep
  have hXm_pi : AEMeasurable (fun ω (i : Fin k) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hX i).1
  have hvec_eq : (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm (fun i ↦ X i ω)) =
      e ∘ (fun ω (i : Fin k) ↦ X i ω) := rfl
  refine ⟨hvec_eq ▸ e.measurable.comp_aemeasurable hXm_pi, ?_, ?_, ?_⟩
  · have hprod_m : AEMeasurable (fun y : Fin k → ℝ ↦ ∏ i : Fin k, f i (y i))
        (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) := by
      refine Finset.aemeasurable_fun_prod univ fun i _ ↦ ?_
      exact (hX i).2.1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
    have hcomp_f : (fun x : EuclideanSpace ℝ (Fin k) ↦ ∏ i : Fin k, f i (x.ofLp i)) =
        (fun y : Fin k → ℝ ↦ ∏ i : Fin k, f i (y i)) ∘ e.symm := rfl
    rw [hcomp_f]
    exact hprod_m.comp_quasiMeasurePreserving he_mp.symm.quasiMeasurePreserving
  · have hnn_pi : ∀ᵐ y ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)),
        0 ≤ ∏ i : Fin k, f i (y i) := by
      have hall : ∀ᵐ y ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)),
          ∀ i : Fin k, 0 ≤ f i (y i) :=
        ae_all_iff.2 fun i ↦
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin k ↦ (volume : Measure ℝ)) i).ae
            (hX i).2.2.1
      filter_upwards [hall] with y hy
      exact Finset.prod_nonneg fun i _ ↦ hy i
    exact he_mp.symm.quasiMeasurePreserving.ae hnn_pi
  · have hsf_i : ∀ i : Fin k,
        SigmaFinite ((volume : Measure ℝ).withDensity fun t ↦ ENNReal.ofReal (f i t)) := fun i ↦ by
      have : IsFiniteMeasure (P.map (X i)) := Measure.isFiniteMeasure_map P (X i)
      rw [← (hX i).2.2.2]; infer_instance
    have hpi_wd : (Measure.pi fun i ↦ P.map (X i)) =
        (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).withDensity
          (fun y : Fin k → ℝ ↦ ∏ i : Fin k, ENNReal.ofReal (f i (y i))) := by
      have h1 : (Measure.pi fun i ↦ P.map (X i)) =
          Measure.pi fun i ↦ (volume : Measure ℝ).withDensity fun t ↦ ENNReal.ofReal (f i t) := by
        congr 1; funext i; exact (hX i).2.2.2
      rw [h1, TauCeti.pi_withDensity₀ (fun _ : Fin k ↦ (volume : Measure ℝ))
        fun i ↦ (hX i).2.1.ennreal_ofReal]
    rw [hvec_eq, ← e.measurable.aemeasurable.map_map_of_aemeasurable hXm_pi,
      hpi_law, hpi_wd, e.map_withDensity, he_mp.map_eq]
    refine withDensity_congr_ae ?_
    have hall : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
        ∀ i : Fin k, 0 ≤ f i (x.ofLp i) :=
      ae_all_iff.2 fun i ↦
        (Measure.quasiMeasurePreserving_eval _ i).comp he_mp.symm.quasiMeasurePreserving |>.ae
          (hX i).2.2.1
    filter_upwards [hall] with x hx
    change (∏ i : Fin k, ENNReal.ofReal (f i (x.ofLp i))) =
      ENNReal.ofReal (∏ i : Fin k, f i (x.ofLp i))
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hx i).symm

/-- For an i.i.d. random sample `X_1, ..., X_k : Ω → ℝ` with common density `f`, the vector
`X = (X_1, ..., X_k)` has joint density `f_X(x) = ∏ i, f(x_i)`. -/
theorem isAbsContRandomVec_of_iid {k : ℕ} {X : Fin k → Ω → ℝ} {f : ℝ → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, IsAbsContRealRV (X i) P f) :
    IsAbsContRandomVec
      (fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm (fun i ↦ X i ω)) P
      (fun x ↦ ∏ i : Fin k, f (x.ofLp i)) :=
  isAbsContRandomVec_of_iIndepFun hindep hX

/-- If `X_1, ..., X_n : Ω → EuclideanSpace ℝ (Fin k)` are independent absolutely continuous
random vectors with densities `f_1, ..., f_n`, then the concatenated vector
`X = (X_1, ..., X_n) : Ω → EuclideanSpace ℝ (Fin (n * k))` is an absolutely continuous random
vector with joint density `f_X(x_1, ..., x_n) = ∏ i, f_i(x_i)` (`SamplingDistrTheory.tex`,
line 219). -/
theorem isAbsContPiRandomVec_of_iIndepFun {n k : ℕ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin k)} {f : Fin n → EuclideanSpace ℝ (Fin k) → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, IsAbsContRandomVec (X i) P (f i)) :
    IsAbsContRandomVec
      (fun ω ↦ (EuclideanSpace.equiv (Fin (n * k)) ℝ).symm
        (fun p ↦ (X (finProdFinEquiv.symm p).1 ω).ofLp (finProdFinEquiv.symm p).2)) P
      (fun x ↦ ∏ i : Fin n,
        f i ((EuclideanSpace.equiv (Fin k) ℝ).symm (fun j ↦ x.ofLp (finProdFinEquiv (i, j))))) := by
  let eσ : ((_ : Fin n) × Fin k) ≃ Fin (n * k) :=
    (Equiv.sigmaEquivProd (Fin n) (Fin k)).trans finProdFinEquiv
  let e₁ : (Fin n → EuclideanSpace ℝ (Fin k)) ≃ᵐ (Fin n → Fin k → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm
  let e₂ : (Fin n → Fin k → ℝ) ≃ᵐ (((_ : Fin n) × Fin k) → ℝ) :=
    (MeasurableEquiv.piCurry fun (_ : Fin n) (_ : Fin k) ↦ ℝ).symm
  let e₃ : (((_ : Fin n) × Fin k) → ℝ) ≃ᵐ (Fin (n * k) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (n * k) ↦ ℝ) eσ
  let e₄ : (Fin (n * k) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n * k)) :=
    MeasurableEquiv.toLp 2 (Fin (n * k) → ℝ)
  let e : (Fin n → EuclideanSpace ℝ (Fin k)) ≃ᵐ EuclideanSpace ℝ (Fin (n * k)) :=
    e₁.trans (e₂.trans (e₃.trans e₄))
  have hk_mp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin k → ℝ))
      (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) volume := by
    convert PiLp.volume_preserving_toLp (Fin k)
    rfl
  have hnk_mp : MeasurePreserving e₄
      (Measure.pi fun _ : Fin (n * k) ↦ (volume : Measure ℝ)) volume := by
    convert PiLp.volume_preserving_toLp (Fin (n * k))
    rfl
  have he₁_mp : MeasurePreserving e₁
      (Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin k))))
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) :=
    measurePreserving_pi _ _ fun _ ↦ hk_mp.symm
  have he₂_mp : MeasurePreserving e₂
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : (_ : Fin n) × Fin k ↦ (volume : Measure ℝ)) :=
    (TauCeti.measurePreserving_piCurry fun (_ : Fin n) (_ : Fin k) ↦ (volume : Measure ℝ)).symm
  have he₃_mp : MeasurePreserving e₃
      (Measure.pi fun _ : (_ : Fin n) × Fin k ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : Fin (n * k) ↦ (volume : Measure ℝ)) :=
    measurePreserving_piCongrLeft (fun _ : Fin (n * k) ↦ (volume : Measure ℝ)) eσ
  have he_mp : MeasurePreserving e
      (Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin k)))) volume :=
    hnk_mp.comp (he₃_mp.comp (he₂_mp.comp he₁_mp))
  have hpi_law : (P.map fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun i ↦ P.map (X i) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX i).1).1 hindep
  have hXm_pi : AEMeasurable (fun ω (i : Fin n) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hX i).1
  have hsymm_eq : ∀ x : EuclideanSpace ℝ (Fin (n * k)), ∀ i : Fin n,
      (e.symm x i) =
        (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j ↦ x.ofLp (finProdFinEquiv (i, j))) := by
    intro x i
    ext j
    rfl
  have hvec_eq : (fun ω ↦ (EuclideanSpace.equiv (Fin (n * k)) ℝ).symm
      (fun p ↦ (X (finProdFinEquiv.symm p).1 ω).ofLp (finProdFinEquiv.symm p).2)) =
      e ∘ (fun ω (i : Fin n) ↦ X i ω) := by
    funext ω
    refine (e.apply_symm_apply _).symm.trans (congrArg e ?_)
    ext i j
    rw [hsymm_eq]
    have h1 := finProdFinEquiv.symm_apply_apply (i, j)
    change (X (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 ω).ofLp
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = (X i ω).ofLp j
    rw [h1]
  have hdens_eq : (fun x : EuclideanSpace ℝ (Fin (n * k)) ↦ ∏ i : Fin n,
        f i ((EuclideanSpace.equiv (Fin k) ℝ).symm (fun j ↦ x.ofLp (finProdFinEquiv (i, j))))) =
      (fun y : Fin n → EuclideanSpace ℝ (Fin k) ↦ ∏ i : Fin n, f i (y i)) ∘ e.symm := by
    ext x
    simp [hsymm_eq]
  refine ⟨hvec_eq ▸ e.measurable.comp_aemeasurable hXm_pi, ?_, ?_, ?_⟩
  · have hprod_m : AEMeasurable (fun y : Fin n → EuclideanSpace ℝ (Fin k) ↦ ∏ i : Fin n, f i (y i))
        (Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin k)))) := by
      refine Finset.aemeasurable_fun_prod univ fun i _ ↦ ?_
      exact (hX i).2.1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
    rw [hdens_eq]
    exact hprod_m.comp_quasiMeasurePreserving he_mp.symm.quasiMeasurePreserving
  · have hnn_pi : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin k)))),
        0 ≤ ∏ i : Fin n, f i (y i) := by
      have hall : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin k)))),
          ∀ i : Fin n, 0 ≤ f i (y i) :=
        ae_all_iff.2 fun i ↦
          (Measure.quasiMeasurePreserving_eval
            (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin k)))) i).ae (hX i).2.2.1
      filter_upwards [hall] with y hy
      exact Finset.prod_nonneg fun i _ ↦ hy i
    rw [hdens_eq]
    exact he_mp.symm.quasiMeasurePreserving.ae hnn_pi
  · have hsf_i : ∀ i : Fin n,
        SigmaFinite ((volume : Measure (EuclideanSpace ℝ (Fin k))).withDensity
          fun t ↦ ENNReal.ofReal (f i t)) := fun i ↦ by
      have : IsFiniteMeasure (P.map (X i)) := Measure.isFiniteMeasure_map P (X i)
      rw [← (hX i).2.2.2]; infer_instance
    have hpi_wd : (Measure.pi fun i ↦ P.map (X i)) =
        (Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin k)))).withDensity
          (fun y : Fin n → EuclideanSpace ℝ (Fin k) ↦ ∏ i : Fin n, ENNReal.ofReal (f i (y i))) := by
      have h1 : (Measure.pi fun i ↦ P.map (X i)) =
          Measure.pi fun i ↦
            (volume : Measure (EuclideanSpace ℝ (Fin k))).withDensity
              fun t ↦ ENNReal.ofReal (f i t) := by
        congr 1; funext i; exact (hX i).2.2.2
      rw [h1, TauCeti.pi_withDensity₀
        (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin k))))
        fun i ↦ (hX i).2.1.ennreal_ofReal]
    rw [hvec_eq, ← e.measurable.aemeasurable.map_map_of_aemeasurable hXm_pi,
      hpi_law, hpi_wd, e.map_withDensity, he_mp.map_eq]
    refine withDensity_congr_ae ?_
    have hall : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n * k)))),
        ∀ i : Fin n, 0 ≤ f i ((EuclideanSpace.equiv (Fin k) ℝ).symm
          (fun j ↦ x.ofLp (finProdFinEquiv (i, j)))) := by
      refine ae_all_iff.2 fun i ↦ ?_
      have hq := (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin k)))) i).comp
          he_mp.symm.quasiMeasurePreserving
      filter_upwards [hq.ae (hX i).2.2.1] with x hx
      simpa [hsymm_eq] using hx
    filter_upwards [hall] with x hx
    change (∏ i : Fin n, ENNReal.ofReal (f i (e.symm x i))) =
      ENNReal.ofReal (∏ i : Fin n,
        f i ((EuclideanSpace.equiv (Fin k) ℝ).symm (fun j ↦ x.ofLp (finProdFinEquiv (i, j)))))
    simp_rw [hsymm_eq]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hx i).symm

/-- For an i.i.d. random sample `X_1, ..., X_n : Ω → EuclideanSpace ℝ (Fin k)` with common
density `f`, the concatenated vector `X = (X_1, ..., X_n)` has joint density
`f_X(x_1, ..., x_n) = ∏ i, f(x_i)` (`SamplingDistrTheory.tex`, line 221). -/
theorem isAbsContPiRandomVec_of_iid {n k : ℕ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin k)} {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, IsAbsContRandomVec (X i) P f) :
    IsAbsContRandomVec
      (fun ω ↦ (EuclideanSpace.equiv (Fin (n * k)) ℝ).symm
        (fun p ↦ (X (finProdFinEquiv.symm p).1 ω).ofLp (finProdFinEquiv.symm p).2)) P
      (fun x ↦ ∏ i : Fin n,
        f ((EuclideanSpace.equiv (Fin k) ℝ).symm (fun j ↦ x.ofLp (finProdFinEquiv (i, j))))) :=
  isAbsContPiRandomVec_of_iIndepFun hindep hX

end IndependenceProductDensity

/-! ### 4. Euclidean Hausdorff Measure Conventions -/

section HausdorffNormalization

/-- On `EuclideanSpace ℝ (Fin k)`, the `k`-dimensional normalized Euclidean Hausdorff measure
`μHE[k]` coincides with Lebesgue `volume`. -/
@[scoped simp]
theorem euclideanHausdorffMeasure_fin_eq_volume (k : ℕ) :
    (μHE[k] : Measure (EuclideanSpace ℝ (Fin k))) = volume := by
  have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := EuclideanSpace ℝ (Fin k))
  rwa [finrank_euclideanSpace_fin] at h

/-- On any extended metric space, the `0`-dimensional normalized Euclidean Hausdorff measure
`μHE[0]` coincides with counting measure `Measure.count`. -/
theorem euclideanHausdorffMeasure_zero_eq_count (X : Type*) [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] :
    (μHE[0] : Measure X) = Measure.count := by
  rw [Measure.euclideanHausdorffMeasure_zero]
  exact TauCeti.hausdorffMeasure_zero_eq_count

/-- Bochner integral against the `0`-dimensional normalized Euclidean Hausdorff measure `μHE[0]` on
a measurable set `E` evaluates to the unconditional sum over `x ∈ E`
(`SamplingDistrTheory.tex`, line 247). -/
theorem setIntegral_euclideanHausdorffMeasure_zero {X F : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X → F} {E : Set X} (hE : MeasurableSet E) (hf : IntegrableOn f E μHE[0]) :
    ∫ x in E, f x ∂μHE[0] = ∑' x : ↥E, f x.1 := by
  let S : Set X := {x ∈ E | f x ≠ 0}
  have hf_cnt : IntegrableOn f E Measure.count := by
    simpa [euclideanHausdorffMeasure_zero_eq_count] using hf
  have hind_int : Integrable (E.indicator f) Measure.count :=
    (integrable_indicator_iff hE).2 hf_cnt
  have htsum_ne : (∑' x : X, ‖E.indicator f x‖ₑ) ≠ ⊤ :=
    (hasFiniteIntegral_count_iff_eNorm.1 hind_int.2).ne
  have hsupp : (fun x : X ↦ ‖E.indicator f x‖ₑ).support.Countable :=
    Summable.countable_support_ennreal htsum_ne
  have hS_eq : S = (fun x : X ↦ ‖E.indicator f x‖ₑ).support := by
    ext x
    by_cases hx : x ∈ E <;> simp [S, hx]
  have hS_count : S.Countable := hS_eq ▸ hsupp
  have hS_meas : MeasurableSet S := hS_count.measurableSet
  have hind : E.indicator f = S.indicator f := by
    ext x
    by_cases hx : x ∈ E <;> by_cases hfx : f x = 0 <;> simp [S, hx, hfx]
  rw [euclideanHausdorffMeasure_zero_eq_count, ← integral_indicator hE, hind,
    integral_indicator hS_meas, setIntegral_countable f hS_count (hf_cnt.mono_set fun _ hx ↦ hx.1)]
  have htsum_S :
      (∑' x : ↥S, (Measure.count).real {(x : X)} • f x.1) = ∑' x : ↥S, f x.1 := by
    refine tsum_congr fun x ↦ ?_
    rw [Measure.real_def, Measure.count_singleton]
    simp
  rw [htsum_S, tsum_subtype S f, ← hind, ← tsum_subtype E f]

/-- On `ℝ`, the `1`-dimensional normalized Euclidean Hausdorff measure `μHE[1]` coincides with
Lebesgue `volume`. -/
@[scoped simp]
theorem euclideanHausdorffMeasure_one_real :
    (μHE[1] : Measure ℝ) = volume := by
  have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ)
  rwa [Module.finrank_self] at h

end HausdorffNormalization

end Papers.arxiv_2110_01441
