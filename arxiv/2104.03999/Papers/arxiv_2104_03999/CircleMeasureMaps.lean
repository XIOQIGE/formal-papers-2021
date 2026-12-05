module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_03999.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measure-Preserving Circle and Interval Maps (`arXiv:2104.03999`, Sections 2.2 & 3.2)

Topological, measure-theoretic, and piecewise-affine characterizations of Lebesgue
measure-preserving circle maps `CircleLMP` and interval maps `IntervalLMP` for
`arXiv:2104.03999`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_03999.isClosed_circleLMP`,
  `Papers.arxiv_2104_03999.completeSpace_circleLMP`,
  `Papers.arxiv_2104_03999.baireSpace_circleLMP`,
  `Papers.arxiv_2104_03999.separableSpace_circleLMP`: Lemma 9 (completeness,
  Baireness, second countability, and separability of `CircleMap` and `CircleLMP`).
- `Papers.arxiv_2104_03999.measurePreserving_circleMap_iff_liftRep`,
  `Papers.arxiv_2104_03999.isCircleLMPLift_iff_liftRep`,
  `Papers.arxiv_2104_03999.intervalMapReal`,
  `Papers.arxiv_2104_03999.measurePreserving_intervalMap_iff`: Lemma 10 characterizing
  Lebesgue measure preservation via representatives on `[0, 1)` and `[0, 1]`.
- `Papers.arxiv_2104_03999.volume_preimage_affine_inter_Ioo`,
  `Papers.arxiv_2104_03999.measurePreserving_intervalMap_iff_slope_sum_eq_one`,
  `Papers.arxiv_2104_03999.measurePreserving_intervalMap_iff_deriv_sum_eq_one`,
  `Papers.arxiv_2104_03999.measurePreserving_liftRep_iff_slope_sum_eq_one`,
  `Papers.arxiv_2104_03999.isCircleLMPLift_of_piecewiseAffine_slope_sum_eq_one`,
  `Papers.arxiv_2104_03999.lambdaEquivOn_of_subdivision`,
  `Papers.arxiv_2104_03999.isCircleLMPLift_of_lambdaEquivOn_subdivision`: Lemma 11
  and $\lambda$-equivalence gluing criteria.
- `Papers.arxiv_2104_03999.lambdaEquivOn_orientAffineMap_comp`,
  `Papers.arxiv_2104_03999.lambdaEquivOn_Ico_orientAffineMap_comp`: Lemma 16 on
  $\lambda$-equivalence of affine interval conjugacies.

## Source correspondence

- `main.tex`:
  - Section 2.2 (Lemma 9, Lemma 10, Lemma 11).
  - Section 3.2 (Lemma 16).
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter MeasureTheory Set
open scoped unitInterval ENNReal Topology

section CircleSpaceProperties

private theorem isProbabilityMeasure_volume_unitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp⟩

private noncomputable def mapVolume (f : CircleMap) : ProbabilityMeasure UnitAddCircle :=
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    isProbabilityMeasure_volume_unitAddCircle
  ⟨volume.map f, inferInstance⟩

private theorem continuous_mapVolume : Continuous mapVolume := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    isProbabilityMeasure_volume_unitAddCircle
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro φ
  rw [Metric.continuous_iff]
  intro f ε hε
  obtain ⟨δ, hδpos, hδ⟩ := φ.uniform_continuity (ε / 2) (half_pos hε)
  refine ⟨δ, hδpos, fun g hg ↦ ?_⟩
  have hmap (h : CircleMap) :
      ∫ ω, φ ω ∂(mapVolume h) = ∫ x, φ (h x) ∂(volume : Measure UnitAddCircle) := by
    change ∫ ω, φ ω ∂(volume.map h) = _
    exact integral_map h.continuous.measurable.aemeasurable φ.continuous.aestronglyMeasurable
  rw [Real.dist_eq, hmap g, hmap f]
  have hint (h : CircleMap) :
      Integrable (fun x : UnitAddCircle ↦ φ (h x)) (volume : Measure UnitAddCircle) :=
    (φ.continuous.comp h.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (hint g) (hint f)]
  have hbound : ∀ x : UnitAddCircle, |φ (g x) - φ (f x)| ≤ ε / 2 := fun x ↦ by
    have hdx : dist (g x) (f x) < δ := (ContinuousMap.dist_apply_le_dist x).trans_lt hg
    exact (hδ hdx).le
  calc |∫ x : UnitAddCircle, (φ (g x) - φ (f x)) ∂volume|
      ≤ ∫ x : UnitAddCircle, |φ (g x) - φ (f x)| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ _x : UnitAddCircle, (ε / 2) ∂volume := by
        refine integral_mono ((hint g).sub (hint f)).abs (integrable_const (ε / 2)) ?_
        exact hbound
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

/-- Lemma 9 (closedness): the Lebesgue measure-preserving circle maps form a closed
subset of `CircleMap`. -/
theorem isClosed_circleLMP : IsClosed {f : CircleMap | MeasurePreserving f volume volume} := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    isProbabilityMeasure_volume_unitAddCircle
  let μ₀ : ProbabilityMeasure UnitAddCircle := ⟨volume, inferInstance⟩
  have heq : {f : CircleMap | MeasurePreserving f volume volume} = mapVolume ⁻¹' {μ₀} := by
    ext f
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    constructor
    · intro hf
      exact Subtype.ext hf.map_eq
    · intro hf
      refine ⟨f.continuous.measurable, ?_⟩
      exact congrArg ProbabilityMeasure.toMeasure hf
  rw [heq]
  exact isClosed_singleton.preimage continuous_mapVolume

/-- `CircleMap` is nonempty (witnessed by `ContinuousMap.id`). -/
theorem nonempty_circleMap : Nonempty CircleMap :=
  ⟨ContinuousMap.id UnitAddCircle⟩

/-- `CircleLMP` is nonempty (witnessed by `ContinuousMap.id`). -/
theorem nonempty_circleLMP : Nonempty CircleLMP :=
  ⟨⟨ContinuousMap.id UnitAddCircle, MeasurePreserving.id volume⟩⟩

/-- `CircleMap` is a complete metric space. -/
theorem completeSpace_circleMap : CompleteSpace CircleMap := by
  have hcomplete : IsComplete (univ : Set UnitAddCircle) := isCompact_univ.isComplete
  have _ : CompleteSpace UnitAddCircle := completeSpace_iff_isComplete_univ.mpr hcomplete
  exact (ContinuousMap.isometryEquivBoundedOfCompact UnitAddCircle UnitAddCircle).completeSpace

/-- Lemma 9: `CircleLMP` is a complete metric space. -/
theorem completeSpace_circleLMP : CompleteSpace CircleLMP := by
  have _ : CompleteSpace CircleMap := completeSpace_circleMap
  exact completeSpace_coe_iff_isComplete.mpr isClosed_circleLMP.isComplete

/-- `CircleMap` is a Baire space. -/
theorem baireSpace_circleMap : BaireSpace CircleMap := by
  have _ : CompleteSpace CircleMap := completeSpace_circleMap
  exact inferInstance

/-- `CircleLMP` is a Baire space. -/
theorem baireSpace_circleLMP : BaireSpace CircleLMP := by
  have _ : CompleteSpace CircleLMP := completeSpace_circleLMP
  exact inferInstance

/-- `CircleMap` is second countable. -/
theorem secondCountableTopology_circleMap : SecondCountableTopology CircleMap :=
  inferInstance

/-- `CircleMap` is separable. -/
theorem separableSpace_circleMap : TopologicalSpace.SeparableSpace CircleMap :=
  inferInstance

/-- `CircleLMP` is second countable. -/
theorem secondCountableTopology_circleLMP : SecondCountableTopology CircleLMP :=
  inferInstance

/-- `CircleLMP` is separable. -/
theorem separableSpace_circleLMP : TopologicalSpace.SeparableSpace CircleLMP :=
  inferInstance

end CircleSpaceProperties

section CircleAndIntervalRepresentatives

private theorem ae_not_mem_finite {S : Set ℝ} (hS : S.Finite) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ S := by
  rw [ae_iff]
  simp only [not_not, ofPred_mem_eq]
  exact hS.measure_zero volume

/-- Intersecting any set `S : Set ℝ` with `Ico a b` or `Icc a b` yields the same Lebesgue
measure. -/
theorem volume_inter_Ico_eq_inter_Icc (S : Set ℝ) (a b : ℝ) :
    volume (S ∩ Set.Ico a b) = volume (S ∩ Set.Icc a b) := by
  refine measure_congr ?_
  filter_upwards [ae_not_mem_finite (Set.toFinite {a, b})] with x hx
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  refine ⟨fun h ↦ ⟨h.1, Ico_subset_Icc_self h.2⟩, fun h ↦ ⟨h.1, h.2.1, ?_⟩⟩
  exact lt_of_le_of_ne h.2.2 hx.2

/-- Intersecting any set `S : Set ℝ` with `Ioo a b` or `Icc a b` yields the same Lebesgue
measure. -/
theorem volume_inter_Ioo_eq_inter_Icc (S : Set ℝ) (a b : ℝ) :
    volume (S ∩ Set.Ioo a b) = volume (S ∩ Set.Icc a b) := by
  refine measure_congr ?_
  filter_upwards [ae_not_mem_finite (Set.toFinite {a, b})] with x hx
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  refine ⟨fun h ↦ ⟨h.1, Ioo_subset_Icc_self h.2⟩, fun h ↦ ⟨h.1, ?_, ?_⟩⟩
  · exact lt_of_le_of_ne h.2.1 (Ne.symm hx.1)
  · exact lt_of_le_of_ne h.2.2 hx.2

/-- Intersecting any set `S : Set ℝ` with `Ioc a b` or `Icc a b` yields the same Lebesgue
measure. -/
theorem volume_inter_Ioc_eq_inter_Icc (S : Set ℝ) (a b : ℝ) :
    volume (S ∩ Set.Ioc a b) = volume (S ∩ Set.Icc a b) := by
  refine measure_congr ?_
  filter_upwards [ae_not_mem_finite (Set.toFinite {a, b})] with x hx
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  refine ⟨fun h ↦ ⟨h.1, Ioc_subset_Icc_self h.2⟩, fun h ↦ ⟨h.1, ?_, h.2.2⟩⟩
  exact lt_of_le_of_ne h.2.1 (Ne.symm hx.1)

/-- Intersecting any set `S : Set ℝ` with `[0, 1)` or `(0, 1]` gives the same Lebesgue measure. -/
theorem volume_inter_Ico_eq_inter_Ioc (S : Set ℝ) :
    volume (S ∩ Set.Ico 0 1) = volume (S ∩ Set.Ioc 0 1) :=
  (volume_inter_Ico_eq_inter_Icc S 0 1).trans (volume_inter_Ioc_eq_inter_Icc S 0 1).symm

/-- The image of a measurable subset of `[0, 1)` in `UnitAddCircle` is measurable. -/
theorem measurableSet_coe_image_Ico {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Ico (0 : ℝ) 1) :
    MeasurableSet (((↑) : ℝ → UnitAddCircle) '' A) := by
  let e : UnitAddCircle ≃ᵐ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := AddCircle.measurableEquivIco 1 0
  have heq : ((↑) : ℝ → UnitAddCircle) '' A = e ⁻¹' (Subtype.val ⁻¹' A) := by
    ext z
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := by simpa only [zero_add] using hsub hx
      have hev : (e (x : UnitAddCircle) : ℝ) = x :=
        congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) hx')
      simpa only [hev] using hx
    · intro hz
      refine ⟨(e z : ℝ), hz, ?_⟩
      exact AddCircle.coe_equivIco
  rw [heq]
  exact e.measurable (hA.preimage measurable_subtype_coe)

/-- The quotient map `ℝ → UnitAddCircle` preserves Lebesgue measure on measurable subsets of
`[0, 1)`. -/
theorem measure_coe_image_Ico {A : Set ℝ} (hA : MeasurableSet A) (hsub : A ⊆ Set.Ico (0 : ℝ) 1) :
    volume (((↑) : ℝ → UnitAddCircle) '' A) = volume A := by
  have hU : MeasurableSet (((↑) : ℝ → UnitAddCircle) '' A) :=
    measurableSet_coe_image_Ico hA hsub
  rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hU, zero_add,
    ← volume_inter_Ico_eq_inter_Ioc]
  have heq :
      ((↑) : ℝ → UnitAddCircle) ⁻¹' (((↑) : ℝ → UnitAddCircle) '' A) ∩ Set.Ico (0 : ℝ) 1 = A := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨⟨a, ha, haeq⟩, hx⟩
      have ha' : a ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := by simpa only [zero_add] using hsub ha
      have hx' : x ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := by simpa only [zero_add] using hx
      have hxa : a = x :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ)) ha' hx').mp haeq
      exact hxa ▸ ha
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, hsub hx⟩
  rw [heq]

/-- Lemma 10 (circle map version): a continuous circle map `f` lifted by `F` is Lebesgue
measure-preserving iff its representative `liftRep F` on `[0, 1)` preserves Lebesgue measure. -/
theorem measurePreserving_circleMap_iff_liftRep {F : ℝ → ℝ} {f : CircleMap}
    (hF : IsCircleMapLift F f) :
    MeasurePreserving f volume volume ↔
      ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ico (0 : ℝ) 1 →
        volume (liftRep F ⁻¹' A ∩ Set.Ico (0 : ℝ) 1) = volume A := by
  have hpre (A : Set ℝ) (hA : MeasurableSet A) (hsub : A ⊆ Set.Ico (0 : ℝ) 1) :
      volume (f ⁻¹' (((↑) : ℝ → UnitAddCircle) '' A)) =
        volume (liftRep F ⁻¹' A ∩ Set.Ico (0 : ℝ) 1) := by
    have hU : MeasurableSet (((↑) : ℝ → UnitAddCircle) '' A) :=
      measurableSet_coe_image_Ico hA hsub
    have hfU : MeasurableSet (f ⁻¹' (((↑) : ℝ → UnitAddCircle) '' A)) :=
      hU.preimage f.continuous.measurable
    rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hfU, zero_add,
      ← volume_inter_Ico_eq_inter_Ioc]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨⟨a, ha, haeq⟩, hx⟩
      refine ⟨?_, hx⟩
      have hcoe : ((liftRep F x : ℝ) : UnitAddCircle) = (a : UnitAddCircle) := by
        rw [liftRep_semiconj_of_isCircleMapLift hF x]
        exact haeq.symm
      have hr : liftRep F x ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := by
        simpa only [zero_add] using liftRep_mem_Ico F x
      have ha' : a ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := by
        simpa only [zero_add] using hsub ha
      have heq : liftRep F x = a :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ)) hr ha').mp hcoe
      exact heq ▸ ha
    · rintro ⟨hxA, hx⟩
      refine ⟨⟨liftRep F x, hxA, ?_⟩, hx⟩
      exact liftRep_semiconj_of_isCircleMapLift hF x
  constructor
  · intro hmp A hA hsub
    have hU : MeasurableSet (((↑) : ℝ → UnitAddCircle) '' A) :=
      measurableSet_coe_image_Ico hA hsub
    rw [← hpre A hA hsub, hmp.measure_preimage hU.nullMeasurableSet,
      measure_coe_image_Ico hA hsub]
  · intro hrep
    refine ⟨f.continuous.measurable, Measure.ext fun U hU ↦ ?_⟩
    rw [Measure.map_apply f.continuous.measurable hU]
    let A : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' U ∩ Set.Ico (0 : ℝ) 1
    have hA : MeasurableSet A :=
      (hU.preimage AddCircle.measurable_mk').inter measurableSet_Ico
    have hsub : A ⊆ Set.Ico (0 : ℝ) 1 := inter_subset_right
    have himg : ((↑) : ℝ → UnitAddCircle) '' A = U := by
      ext z
      simp only [A, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨x, ⟨hxU, _⟩, rfl⟩
        exact hxU
      · intro hzU
        let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
        have hxI : x ∈ Set.Ico (0 : ℝ) 1 := by
          simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 z).2
        have hxcoe : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
        exact ⟨x, ⟨hxcoe.symm ▸ hzU, hxI⟩, hxcoe⟩
    calc volume (f ⁻¹' U)
        = volume (f ⁻¹' (((↑) : ℝ → UnitAddCircle) '' A)) := by rw [himg]
      _ = volume (liftRep F ⁻¹' A ∩ Set.Ico (0 : ℝ) 1) := hpre A hA hsub
      _ = volume A := hrep A hA hsub
      _ = volume (((↑) : ℝ → UnitAddCircle) '' A) := (measure_coe_image_Ico hA hsub).symm
      _ = volume U := by rw [himg]

/-- Lemma 10 for `liftToCircleMap`: `liftToCircleMap F hF hdeg` preserves Lebesgue measure
iff `liftRep F` preserves Lebesgue measure on `[0, 1)`. -/
theorem measurePreserving_liftToCircleMap_iff {F : ℝ → ℝ} (hF : Continuous F) {d : ℤ}
    (hdeg : ∀ x : ℝ, F (x + 1) = F x + d) :
    MeasurePreserving (liftToCircleMap F hF hdeg) volume volume ↔
      ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ico (0 : ℝ) 1 →
        volume (liftRep F ⁻¹' A ∩ Set.Ico (0 : ℝ) 1) = volume A := by
  have hlift : IsCircleMapLift F (liftToCircleMap F hF hdeg) :=
    (funext (liftToCircleMap_apply F hF hdeg)).symm ▸ isCircleMapLift_liftToCircle hF hdeg
  exact measurePreserving_circleMap_iff_liftRep hlift

/-- Lemma 10 (lift characterization): `F` belongs to `IsCircleLMPLift` iff `F` is continuous,
integer-equivariant (`F (x + 1) = F x + d`), and `liftRep F` preserves Lebesgue measure on
`[0, 1)`. -/
theorem isCircleLMPLift_iff_liftRep {F : ℝ → ℝ} :
    IsCircleLMPLift F ↔
      Continuous F ∧ (∃ d : ℤ, ∀ x : ℝ, F (x + 1) = F x + d) ∧
        ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ico (0 : ℝ) 1 →
          volume (liftRep F ⁻¹' A ∩ Set.Ico (0 : ℝ) 1) = volume A := by
  rw [isCircleLMPLift_iff]
  constructor
  · rintro ⟨⟨f, hfmp⟩, hlift⟩
    refine ⟨hlift.continuous_lift, hlift.exists_int_add_one, ?_⟩
    exact (measurePreserving_circleMap_iff_liftRep hlift).mp hfmp
  · rintro ⟨hcont, ⟨d, hdeg⟩, hvol⟩
    have hfmp : MeasurePreserving (liftToCircleMap F hcont hdeg) volume volume :=
      (measurePreserving_liftToCircleMap_iff hcont hdeg).mpr hvol
    have hlift :
        IsCircleMapLift F (liftToCircleMap F hcont hdeg : UnitAddCircle → UnitAddCircle) :=
      (funext (liftToCircleMap_apply F hcont hdeg)).symm ▸ isCircleMapLift_liftToCircle hcont hdeg
    exact ⟨⟨liftToCircleMap F hcont hdeg, hfmp⟩, hlift⟩

/-- Canonical extension of an `IntervalMap` to `ℝ` via `Set.projIcc`. -/
noncomputable def intervalMapReal (F : IntervalMap) (x : ℝ) : ℝ :=
  (F (Set.projIcc 0 1 zero_le_one x) : ℝ)

lemma intervalMapReal_def (F : IntervalMap) (x : ℝ) :
    intervalMapReal F x = (F (Set.projIcc 0 1 zero_le_one x) : ℝ) := by
  rfl

@[simp]
theorem intervalMapReal_of_mem_Icc (F : IntervalMap) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalMapReal F x = (F ⟨x, hx⟩ : ℝ) := by
  rw [intervalMapReal_def, Set.projIcc_of_mem zero_le_one hx]

theorem intervalMapReal_mem_Icc (F : IntervalMap) (x : ℝ) :
    intervalMapReal F x ∈ Set.Icc (0 : ℝ) 1 :=
  (F (Set.projIcc 0 1 zero_le_one x)).2

theorem continuous_intervalMapReal (F : IntervalMap) : Continuous (intervalMapReal F) :=
  continuous_subtype_val.comp (F.continuous.comp continuous_projIcc)

theorem measurable_intervalMapReal (F : IntervalMap) : Measurable (intervalMapReal F) :=
  (continuous_intervalMapReal F).measurable

/-- Lebesgue measure preservation of `F : IntervalMap` is equivalent to Lebesgue measure
preservation of `intervalMapReal F` on `[0, 1]`. -/
theorem measurePreserving_intervalMap_iff (F : IntervalMap) :
    MeasurePreserving F volume volume ↔
      ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Icc (0 : ℝ) 1 →
        volume (intervalMapReal F ⁻¹' A ∩ Set.Icc (0 : ℝ) 1) = volume A := by
  have hpre (B : Set I) :
      Subtype.val '' (F ⁻¹' B) =
        intervalMapReal F ⁻¹' (Subtype.val '' B) ∩ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_image, mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, hBa, rfl⟩
      exact ⟨⟨F ⟨a, ha⟩, hBa, (intervalMapReal_of_mem_Icc F ha).symm⟩, ha⟩
    · rintro ⟨⟨y, hyB, hyeq⟩, hx⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      rw [intervalMapReal_of_mem_Icc F hx] at hyeq
      exact Subtype.ext hyeq.symm ▸ hyB
  constructor
  · intro hmp A hA hsub
    let B : Set I := Subtype.val ⁻¹' A
    have hB : MeasurableSet B := hA.preimage measurable_subtype_coe
    have himg : Subtype.val '' B = A := by
      ext x
      simp only [B, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hsub hx, hx⟩⟩
    calc volume (intervalMapReal F ⁻¹' A ∩ Set.Icc (0 : ℝ) 1)
        = volume (intervalMapReal F ⁻¹' (Subtype.val '' B) ∩ Set.Icc (0 : ℝ) 1) := by rw [himg]
      _ = volume (Subtype.val '' (F ⁻¹' B)) := by rw [hpre B]
      _ = volume (F ⁻¹' B) := (unitInterval.volume_apply).symm
      _ = volume B := hmp.measure_preimage hB.nullMeasurableSet
      _ = volume (Subtype.val '' B) := unitInterval.volume_apply
      _ = volume A := by rw [himg]
  · intro hreal
    refine ⟨F.continuous.measurable, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply F.continuous.measurable hB, unitInterval.volume_apply,
      unitInterval.volume_apply (s := B), hpre B]
    exact hreal (Subtype.val '' B) (measurableSet_Icc.subtype_image hB)
      (fun x ⟨y, _, hy⟩ ↦ hy ▸ y.2)

/-- Characterization of `MeasurePreserving` on `IntervalMap` via `LambdaEquivOn`. -/
theorem measurePreserving_intervalMap_iff_lambdaEquivOn (F : IntervalMap) :
    MeasurePreserving F volume volume ↔
      LambdaEquivOn (Set.Icc (0 : ℝ) 1) (intervalMapReal F) id := by
  rw [measurePreserving_intervalMap_iff, lambdaEquivOn_iff]
  constructor
  · intro h A hA
    have hAI : A ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := inter_subset_right
    have hpre :
        intervalMapReal F ⁻¹' (A ∩ Set.Icc (0 : ℝ) 1) ∩ Set.Icc (0 : ℝ) 1 =
          intervalMapReal F ⁻¹' A ∩ Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨⟨hxA, _⟩, hx⟩ ↦ ⟨hxA, hx⟩,
        fun ⟨hxA, hx⟩ ↦ ⟨⟨hxA, intervalMapReal_mem_Icc F x⟩, hx⟩⟩
    rw [← hpre, h (A ∩ Set.Icc (0 : ℝ) 1) (hA.inter measurableSet_Icc) hAI]
    rfl
  · intro h A hA hsub
    have hid : id ⁻¹' A ∩ Set.Icc (0 : ℝ) 1 = A := inter_eq_left.mpr hsub
    rw [h A hA, hid]

/-- Sufficiency of `LambdaEquivOn (Icc 0 1) (intervalMapReal F) id` for measure preservation of
`F : IntervalMap`. -/
theorem measurePreserving_intervalMap_of_lambdaEquivOn {F : IntervalMap}
    (h : LambdaEquivOn (Set.Icc (0 : ℝ) 1) (intervalMapReal F) id) :
    MeasurePreserving F volume volume :=
  (measurePreserving_intervalMap_iff_lambdaEquivOn F).mpr h

end CircleAndIntervalRepresentatives

section PiecewiseAffineAndLambdaEquiv

private theorem affine_image_Ioo {a b c m : ℝ} (hab : a < b) (hm : m ≠ 0) :
    (fun x ↦ c + m * (x - a)) '' Set.Ioo a b = Set.uIoo c (c + m * (b - a)) := by
  have himg (hm' : m ≠ 0) :
      (fun x ↦ c + m * (x - a)) '' Set.Ioo a b =
        if 0 < m then Set.Ioo c (c + m * (b - a)) else Set.Ioo (c + m * (b - a)) c := by
    split_ifs with hmpos
    · ext y
      simp only [mem_image, mem_Ioo]
      refine ⟨fun ⟨x, ⟨hax, hxb⟩, hy⟩ ↦ ?_, fun ⟨hcy, hyb⟩ ↦ ?_⟩
      · subst hy
        exact ⟨by nlinarith, by nlinarith⟩
      · refine ⟨a + (y - c) / m, ⟨by linarith [div_pos (sub_pos.mpr hcy) hmpos],
          by linarith [(div_lt_iff₀ hmpos).mpr (by linarith : y - c < (b - a) * m)]⟩, ?_⟩
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hm', add_sub_cancel]
    · have hmneg : m < 0 := lt_of_le_of_ne (not_lt.mp hmpos) hm'
      ext y
      simp only [mem_image, mem_Ioo]
      refine ⟨fun ⟨x, ⟨hax, hxb⟩, hy⟩ ↦ ?_, fun ⟨hby, hyc⟩ ↦ ?_⟩
      · subst hy
        exact ⟨by nlinarith, by nlinarith⟩
      · refine ⟨a + (y - c) / m, ⟨by linarith [div_pos_of_neg_of_neg (sub_neg.mpr hyc) hmneg],
          by linarith [(div_lt_iff_of_neg hmneg).mpr (by linarith : (b - a) * m < y - c)]⟩, ?_⟩
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hm', add_sub_cancel]
  rw [himg hm]
  rcases lt_or_gt_of_ne hm with hmneg | hmpos
  · simp only [hmneg.not_gt, ↓reduceIte, Set.uIoo_of_gt (by nlinarith : c + m * (b - a) < c)]
  · simp only [hmpos, ↓reduceIte, Set.uIoo_of_lt (by nlinarith : c < c + m * (b - a))]

/-- Fundamental affine scaling formula on an open interval `(a, b)`: if `F x = c + m * (x - a)`
on `(a, b)` with `m ≠ 0`, then `volume (F ⁻¹' A ∩ Ioo a b) = |m|⁻¹ * volume (A ∩ uIoo ...)`. -/
theorem volume_preimage_affine_inter_Ioo {F : ℝ → ℝ} {a b c m : ℝ} (hab : a < b) (hm : m ≠ 0)
    (hF : ∀ x ∈ Set.Ioo a b, F x = c + m * (x - a)) (A : Set ℝ) :
    volume (F ⁻¹' A ∩ Set.Ioo a b) =
      ENNReal.ofReal |m|⁻¹ * volume (A ∩ Set.uIoo c (c + m * (b - a))) := by
  let g : ℝ → ℝ := fun x ↦ c + m * (x - a)
  have hFeq : F ⁻¹' A ∩ Set.Ioo a b = g ⁻¹' A ∩ Set.Ioo a b := by
    ext x
    exact and_congr_left fun hx ↦ by simp only [mem_preimage, g, hF x hx]
  have hginj : Function.Injective g := fun x₁ x₂ h ↦ by
    have hm' : m * (x₁ - a) = m * (x₂ - a) := add_left_cancel h
    linarith [mul_left_cancel₀ hm hm']
  have hset : g ⁻¹' A ∩ Set.Ioo a b = g ⁻¹' (A ∩ Set.uIoo c (c + m * (b - a))) := by
    rw [← affine_image_Ioo hab hm]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image]
    exact ⟨fun ⟨hxA, hx⟩ ↦ ⟨hxA, x, hx, rfl⟩,
      fun ⟨hxA, y, hy, hyx⟩ ↦ ⟨hxA, hginj hyx ▸ hy⟩⟩
  rw [hFeq, hset]
  let B : Set ℝ := A ∩ Set.uIoo c (c + m * (b - a))
  have hcomp : g ⁻¹' B = (fun x ↦ x - a) ⁻¹' ((m * ·) ⁻¹' ((c + ·) ⁻¹' B)) := rfl
  have h1 : volume ((fun x : ℝ ↦ x - a) ⁻¹' ((m * ·) ⁻¹' ((c + ·) ⁻¹' B))) =
      volume ((m * ·) ⁻¹' ((c + ·) ⁻¹' B)) :=
    ((Homeomorph.subRight a).toMeasurableEquiv.map_apply _).symm.trans
      (congrArg (· ((m * ·) ⁻¹' ((c + ·) ⁻¹' B)))
        (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) a).map_eq)
  have h2 : volume ((c + ·) ⁻¹' B) = volume B :=
    ((Homeomorph.addLeft c).toMeasurableEquiv.map_apply B).symm.trans
      (congrArg (· B) (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) c).map_eq)
  rw [hcomp, h1, Real.volume_preimage_mul_left hm, h2, abs_inv]

/-- Lintegral decomposition for any piecewise affine function on a strict subdivision of `[0, 1]`
with nonzero slopes `m k` on `(s k.castSucc, s k.succ)`. -/
theorem volume_preimage_piecewiseAffine_Icc {F : ℝ → ℝ} {N : ℕ} {s : Fin (N + 2) → ℝ}
    {m c d : Fin (N + 1) → ℝ} (hs : Order.IsStrictIntervalSubdivision s 0 1)
    (hm : ∀ k : Fin (N + 1), m k ≠ 0)
    (hF : ∀ k : Fin (N + 1), ∀ x ∈ Set.Ioo (s k.castSucc) (s k.succ),
      F x = c k + m k * (x - s k.castSucc))
    (hd : ∀ k : Fin (N + 1), d k = c k + m k * (s k.succ - s k.castSucc))
    {A : Set ℝ} (hA : MeasurableSet A) :
    volume (F ⁻¹' A ∩ Set.Icc (0 : ℝ) 1) =
      ∫⁻ y in A, ENNReal.ofReal
        (∑ k : Fin (N + 1), (Set.uIoo (c k) (d k)).indicator (fun _ ↦ |m k|⁻¹) y) ∂volume := by
  classical
  have hae_union :
      (F ⁻¹' A ∩ Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        ⋃ k : Fin (N + 1), (F ⁻¹' A ∩ Set.Ioo (s k.castSucc) (s k.succ)) := by
    filter_upwards [ae_not_mem_finite (Set.finite_range s)] with x hx
    refine ⟨fun ⟨hxA, hxIcc⟩ ↦ ?_, fun hxU ↦ ?_⟩
    · have hx1 : x ≠ 1 := fun h1 ↦ hx ⟨Fin.last (N + 1), h1 ▸ hs.isIntervalSubdivision.apply_last⟩
      obtain ⟨k, hk, _⟩ :=
        hs.isIntervalSubdivision.existsUnique_mem_Ico ⟨hxIcc.1, lt_of_le_of_ne hxIcc.2 hx1⟩
      have hne : x ≠ s k.castSucc := fun h0 ↦ hx ⟨k.castSucc, h0.symm⟩
      exact mem_iUnion.mpr ⟨k, hxA, lt_of_le_of_ne hk.1 hne.symm, hk.2⟩
    · rcases mem_iUnion.mp hxU with ⟨k, hxA, hxIoo⟩
      exact ⟨hxA, le_trans (hs.isIntervalSubdivision.mem_Icc k.castSucc).1 hxIoo.1.le,
        le_trans hxIoo.2.le (hs.isIntervalSubdivision.mem_Icc k.succ).2⟩
  have hmeas (k : Fin (N + 1)) :
      MeasurableSet (F ⁻¹' A ∩ Set.Ioo (s k.castSucc) (s k.succ)) := by
    let g : ℝ → ℝ := fun x ↦ c k + m k * (x - s k.castSucc)
    have hgeq : F ⁻¹' A ∩ Set.Ioo (s k.castSucc) (s k.succ) =
        g ⁻¹' A ∩ Set.Ioo (s k.castSucc) (s k.succ) := by
      ext x
      exact and_congr_left fun hx ↦ by simp only [mem_preimage, g, hF k x hx]
    rw [hgeq]
    exact (hA.preimage (by fun_prop : Continuous g).measurable).inter measurableSet_Ioo
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin (N + 1) ↦
      F ⁻¹' A ∩ Set.Ioo (s k.castSucc) (s k.succ)) := by
    have hbase := Order.pairwiseDisjoint_Ioo_castSucc_succ hs.isIntervalSubdivision.monotone
    intro i j hij
    exact (hbase (mem_univ i) (mem_univ j) hij).mono inter_subset_right inter_subset_right
  rw [measure_congr hae_union, measure_iUnion hdisj hmeas, tsum_fintype]
  have hmeas_uIoo (k : Fin (N + 1)) : MeasurableSet (Set.uIoo (c k) (d k)) := by
    rw [Set.uIoo]
    exact measurableSet_Ioo
  have hterm (k : Fin (N + 1)) :
      volume (F ⁻¹' A ∩ Set.Ioo (s k.castSucc) (s k.succ)) =
        ∫⁻ y in A, (Set.uIoo (c k) (d k)).indicator
          (fun _ ↦ ENNReal.ofReal |m k|⁻¹) y ∂volume := by
    rw [volume_preimage_affine_inter_Ioo (hs.apply_castSucc_lt_succ k) (hm k) (hF k) A, ← hd k,
      lintegral_indicator (hmeas_uIoo k), setLIntegral_const,
      Measure.restrict_apply (hmeas_uIoo k), inter_comm]
  simp_rw [hterm]
  have hfunmeas (k : Fin (N + 1)) :
      Measurable ((Set.uIoo (c k) (d k)).indicator (fun _ ↦ ENNReal.ofReal |m k|⁻¹)) :=
    measurable_const.indicator (hmeas_uIoo k)
  rw [← lintegral_finsetSum Finset.univ (fun k _ ↦ hfunmeas k)]
  refine setLIntegral_congr_fun hA fun y _ ↦ ?_
  have hterm' (k : Fin (N + 1)) :
      (Set.uIoo (c k) (d k)).indicator (fun _ ↦ ENNReal.ofReal |m k|⁻¹) y =
        ENNReal.ofReal ((Set.uIoo (c k) (d k)).indicator (fun _ ↦ |m k|⁻¹) y) := by
    by_cases hy : y ∈ Set.uIoo (c k) (d k) <;> simp [hy]
  simp_rw [hterm']
  exact (ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    Set.indicator_nonneg (fun _ _ ↦ by positivity) y).symm

private theorem piecewiseAffine_measure_eq_iff_slope_sum_eq_one {F : ℝ → ℝ} {N : ℕ}
    {s : Fin (N + 2) → ℝ} {m c d : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 1) (hm : ∀ k : Fin (N + 1), m k ≠ 0)
    (hF : ∀ k : Fin (N + 1), ∀ x ∈ Set.Ioo (s k.castSucc) (s k.succ),
      F x = c k + m k * (x - s k.castSucc))
    (hd : ∀ k : Fin (N + 1), d k = c k + m k * (s k.succ - s k.castSucc))
    (E : Set ℝ) (hEfin : E.Finite)
    (hE_lo : ∀ k : Fin (N + 1), c k ∈ Set.Ioo (0 : ℝ) 1 → c k ∈ E)
    (hE_hi : ∀ k : Fin (N + 1), d k ∈ Set.Ioo (0 : ℝ) 1 → d k ∈ E) :
    (∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Icc (0 : ℝ) 1 →
        volume (F ⁻¹' A ∩ Set.Icc (0 : ℝ) 1) = volume A) ↔
      ∀ y ∈ Set.Ioo (0 : ℝ) 1 \ E,
        (∑ k : Fin (N + 1), (Set.uIoo (c k) (d k)).indicator (fun _ ↦ |m k|⁻¹) y) = 1 := by
  classical
  let w : ℝ → ℝ :=
    fun y ↦ ∑ k : Fin (N + 1), (Set.uIoo (c k) (d k)).indicator (fun _ ↦ |m k|⁻¹) y
  constructor
  · intro hvol y hy
    let P : Finset ℝ :=
      (hEfin.toFinset ∪ (Finset.univ.image c ∪ Finset.univ.image d)) ∪ {0, 1}
    let δ₀ : ℝ := min y (1 - y)
    have hδ₀ : 0 < δ₀ := lt_min hy.1.1 (sub_pos.mpr hy.1.2)
    let Q : Finset ℝ := P.filter (fun p ↦ p ≠ y)
    let δ : ℝ := if hQ : Q.Nonempty then min δ₀ (Q.inf' hQ fun p ↦ |p - y|) else δ₀
    have hδpos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hQ
      · exact lt_min hδ₀ ((Finset.lt_inf'_iff hQ).mpr fun p hp ↦
          abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2))
      · exact hδ₀
    let A : Set ℝ := Set.Ioo (y - δ) (y + δ)
    have hAsubIcc : A ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦ by
      have hδ1 : δ ≤ δ₀ := by dsimp only [δ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
      exact ⟨by linarith [hz.1, hδ1.trans (min_le_left _ _)],
        by linarith [hz.2, hδ1.trans (min_le_right _ _)]⟩
    have h_avoid (p : ℝ) (hpP : p ∈ P) (hpy : p ≠ y) : p ∉ A := fun hpA ↦ by
      have hpQ : p ∈ Q := Finset.mem_filter.mpr ⟨hpP, hpy⟩
      have hδle : δ ≤ |p - y| := by
        dsimp only [δ]
        split_ifs with hQ
        · exact (min_le_right _ _).trans (Finset.inf'_le (fun q ↦ |q - y|) hpQ)
        · exact absurd ⟨p, hpQ⟩ hQ
      have hpabs : |p - y| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hpA.2], by linarith [hpA.1]⟩
      linarith
    have hconst : ∀ z ∈ A, w z = w y := fun z hz ↦ Finset.sum_congr rfl fun k _ ↦ by
      have hmem_iff (p : ℝ) (hpP : p ∈ P) (hpy : p ≠ y) : (p < z ↔ p < y) ∧ (z < p ↔ y < p) := by
        rcases not_and_or.mp (h_avoid p hpP hpy) with hp1 | hp2
        · have hp1' : p ≤ y - δ := not_lt.mp hp1
          exact ⟨iff_of_true (lt_of_le_of_lt hp1' hz.1) (by linarith),
            iff_of_false (by linarith [hz.1]) (by linarith)⟩
        · have hp2' : y + δ ≤ p := not_lt.mp hp2
          exact ⟨iff_of_false (by linarith [hz.2]) (by linarith),
            iff_of_true (lt_of_lt_of_le hz.2 hp2') (by linarith)⟩
      have hu := hmem_iff (c k) (by simp [P]) (fun hcy ↦ hy.2 (hcy ▸ hE_lo k (hcy.symm ▸ hy.1)))
      have hv := hmem_iff (d k) (by simp [P]) (fun hdy ↦ hy.2 (hdy ▸ hE_hi k (hdy.symm ▸ hy.1)))
      have heq : z ∈ Set.uIoo (c k) (d k) ↔ y ∈ Set.uIoo (c k) (d k) := by
        rcases le_total (c k) (d k) with hcd | hdc
        · rw [Set.uIoo_of_le hcd, Set.mem_Ioo, Set.mem_Ioo, hu.1, hv.2]
        · rw [Set.uIoo_of_ge hdc, Set.mem_Ioo, Set.mem_Ioo, hv.1, hu.2]
      simp only [Set.indicator_apply, heq]
    have hvolA := hvol A measurableSet_Ioo hAsubIcc
    rw [volume_preimage_piecewiseAffine_Icc hs hm hF hd measurableSet_Ioo] at hvolA
    have hint : ∫⁻ z in A, ENNReal.ofReal (w z) ∂volume = ENNReal.ofReal (w y) * volume A := by
      have hcon := setLIntegral_congr_fun (μ := volume) measurableSet_Ioo
        (fun z hz ↦ congrArg ENNReal.ofReal (hconst z hz))
      rw [hcon, setLIntegral_const]
    rw [hint] at hvolA
    have hvolpos : volume A ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hvoltop : volume A ≠ ⊤ := by simp [A, Real.volume_Ioo]
    have henn : ENNReal.ofReal (w y) = 1 :=
      (ENNReal.mul_left_inj hvolpos hvoltop).mp (by simpa only [one_mul] using hvolA)
    have hw_nonneg : 0 ≤ w y :=
      Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) y
    simpa [ENNReal.ofReal_eq_one] using henn
  · intro hw A hA hAsub
    rw [volume_preimage_piecewiseAffine_Icc hs hm hF hd hA]
    have hae : ∀ᵐ y ∂(volume.restrict A), ENNReal.ofReal (w y) = 1 := by
      rw [ae_restrict_iff' hA]
      filter_upwards [ae_not_mem_finite (hEfin.union (Set.toFinite {0, 1}))] with y hy hyA
      have hy01 := hAsub hyA
      simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hy
      dsimp only [w]
      rw [hw y ⟨⟨lt_of_le_of_ne hy01.1 (Ne.symm hy.2.1),
        lt_of_le_of_ne hy01.2 hy.2.2⟩, hy.1⟩, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, setLIntegral_one]

private theorem hasDerivAt_affine (c m a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c + m * (t - a)) m x := by
  convert (((hasDerivAt_id' x).sub_const a).const_mul m).const_add c using 1
  simp

private theorem deriv_affineOn_Ioo {F : ℝ → ℝ} {a b c m x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hF : ∀ t ∈ Set.Ioo a b, F t = c + m * (t - a)) :
    DifferentiableAt ℝ F x ∧ deriv F x = m := by
  have hFderiv : HasDerivAt F m x :=
    (hasDerivAt_affine c m a x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hF)
  exact ⟨hFderiv.differentiableAt, hFderiv.deriv⟩

private theorem deriv_at_subdivision_node {F : ℝ → ℝ} {a x₀ b c₁ c₂ m₁ m₂ : ℝ}
    (hax : a < x₀) (hxb : x₀ < b)
    (hleft : ∀ x ∈ Set.Icc a x₀, F x = c₁ + m₁ * (x - a))
    (hright : ∀ x ∈ Set.Icc x₀ b, F x = c₂ + m₂ * (x - x₀))
    (hdiff : DifferentiableAt ℝ F x₀) :
    m₁ = deriv F x₀ ∧ m₂ = deriv F x₀ := by
  have hL : HasDerivWithinAt F m₁ (Set.Icc a x₀) x₀ :=
    (hasDerivAt_affine c₁ m₁ a x₀).hasDerivWithinAt.congr hleft (hleft x₀ ⟨hax.le, le_rfl⟩)
  have hR : HasDerivWithinAt F m₂ (Set.Icc x₀ b) x₀ :=
    (hasDerivAt_affine c₂ m₂ x₀ x₀).hasDerivWithinAt.congr hright (hright x₀ ⟨le_rfl, hxb.le⟩)
  have hDL : deriv F x₀ = m₁ :=
    (uniqueDiffOn_Icc hax x₀ ⟨hax.le, le_rfl⟩).eq_deriv (Set.Icc a x₀)
      hdiff.hasDerivAt.hasDerivWithinAt hL
  have hDR : deriv F x₀ = m₂ :=
    (uniqueDiffOn_Icc hxb x₀ ⟨le_rfl, hxb.le⟩).eq_deriv (Set.Icc x₀ b)
      hdiff.hasDerivAt.hasDerivWithinAt hR
  exact ⟨hDL.symm, hDR.symm⟩

/-- Lemma 11 (slope-sum form for `IntervalMap`): a piecewise affine `IntervalMap` with nonzero
slopes preserves Lebesgue measure iff the reciprocal slope sum equals `1` outside the finite set
of endpoint values in `(0, 1)`. -/
theorem measurePreserving_intervalMap_iff_slope_sum_eq_one (F : IntervalMap) {N : ℕ}
    {s : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 1)
    (haff : ∀ k : Fin (N + 1), m k ≠ 0 ∧
      ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ),
        intervalMapReal F x = intervalMapReal F (s k.castSucc) + m k * (x - s k.castSucc)) :
    MeasurePreserving F volume volume ↔
      ∀ y ∈ Set.Ioo (0 : ℝ) 1 \ Set.range (fun j ↦ intervalMapReal F (s j)),
        (∑ k : Fin (N + 1),
          (Set.uIoo (intervalMapReal F (s k.castSucc))
            (intervalMapReal F (s k.succ))).indicator (fun _ ↦ |m k|⁻¹) y) = 1 := by
  let c : Fin (N + 1) → ℝ := fun k ↦ intervalMapReal F (s k.castSucc)
  let d : Fin (N + 1) → ℝ := fun k ↦ intervalMapReal F (s k.succ)
  have hd : ∀ k : Fin (N + 1), d k = c k + m k * (s k.succ - s k.castSucc) := fun k ↦
    (haff k).2 (s k.succ) ⟨(hs.apply_castSucc_lt_succ k).le, le_rfl⟩
  rw [measurePreserving_intervalMap_iff]
  exact piecewiseAffine_measure_eq_iff_slope_sum_eq_one hs (fun k ↦ (haff k).1)
    (fun k x hx ↦ (haff k).2 x (Ioo_subset_Icc_self hx)) hd
    (Set.range (fun j ↦ intervalMapReal F (s j))) (Set.finite_range _)
    (fun k _ ↦ ⟨k.castSucc, rfl⟩) (fun k _ ↦ ⟨k.succ, rfl⟩)

/-- For a piecewise affine `IntervalMap` with nonzero slopes, the preimage of any singleton
`{y}` in `[0, 1]` is finite. -/
theorem finite_preimage_intervalMapReal_singleton {F : IntervalMap} {N : ℕ}
    {s : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 1)
    (haff : ∀ k : Fin (N + 1), m k ≠ 0 ∧
      ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ),
        intervalMapReal F x = intervalMapReal F (s k.castSucc) + m k * (x - s k.castSucc))
    (y : ℝ) :
    (intervalMapReal F ⁻¹' {y} ∩ Set.Icc (0 : ℝ) 1).Finite := by
  have hsub :
      intervalMapReal F ⁻¹' {y} ∩ Set.Icc (0 : ℝ) 1 ⊆
        ⋃ k : Fin (N + 1), (intervalMapReal F ⁻¹' {y} ∩ Set.Icc (s k.castSucc) (s k.succ)) := by
    intro x ⟨hxF, hx01⟩
    rw [← hs.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N)] at hx01
    rcases mem_iUnion.mp hx01 with ⟨k, hxk⟩
    exact mem_iUnion.mpr ⟨k, hxF, hxk⟩
  refine Set.Finite.subset
    (Set.finite_iUnion fun k ↦ Set.Subsingleton.finite fun x₁ hx₁ x₂ hx₂ ↦ ?_) hsub
  have h1 := (haff k).2 x₁ hx₁.2
  have h2 := (haff k).2 x₂ hx₂.2
  have heq : intervalMapReal F x₁ = intervalMapReal F x₂ := hx₁.1.trans hx₂.1.symm
  rw [h1, h2] at heq
  linarith [mul_left_cancel₀ (haff k).1 (add_left_cancel heq)]

private theorem piecewiseAffine_deriv_sum_eq_limit_slope_sum {f : ℝ → ℝ} {N : ℕ}
    {s : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 1)
    (haff : ∀ k : Fin (N + 1), m k ≠ 0 ∧
      ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ),
        f x = f (s k.castSucc) + m k * (x - s k.castSucc))
    {y : ℝ} (hy01 : y ∈ Set.Ioo (0 : ℝ) 1)
    (hyND : y ∉ f '' (nonDiffSet f ∩ Set.Icc (0 : ℝ) 1))
    (hyEnd : y ∉ ({f 0, f 1} : Set ℝ))
    (hfin : (f ⁻¹' {y} ∩ Set.Icc (0 : ℝ) 1).Finite) :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1 \ Set.range (fun j ↦ f (s j)),
      (∑ x ∈ hfin.toFinset, |deriv f x|⁻¹) =
        ∑ k : Fin (N + 1),
          (Set.uIoo (f (s k.castSucc)) (f (s k.succ))).indicator (fun _ ↦ |m k|⁻¹) z := by
  classical
  let P : Finset ℝ := (Finset.univ.image (fun j ↦ f (s j))) ∪ {0, 1}
  let Q : Finset ℝ := P.filter (fun p ↦ y < p)
  have h1Q : (1 : ℝ) ∈ Q := Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (by simp), hy01.2⟩
  let z : ℝ := (y + Q.min' ⟨1, h1Q⟩) / 2
  have hmin : y < Q.min' ⟨1, h1Q⟩ := (Finset.mem_filter.mp (Q.min'_mem ⟨1, h1Q⟩)).2
  have hz_gt : y < z := by dsimp only [z]; linarith
  have hz_lt_min : z < Q.min' ⟨1, h1Q⟩ := by dsimp only [z]; linarith
  have hz_lt_one : z < 1 := lt_of_lt_of_le hz_lt_min (Finset.min'_le _ _ h1Q)
  have hz_no_Ioc (u : ℝ) (hu : u ∈ Set.Ioc y z) : u ∉ Set.range (fun j ↦ f (s j)) := by
    rintro ⟨j, hj⟩
    have hj' : f (s j) = u := hj
    have hjQ : f (s j) ∈ Q := Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hj' ▸ hu.1⟩
    linarith [Finset.min'_le _ _ hjQ, hu.2, hj', hz_lt_min]
  refine ⟨z, ⟨⟨hy01.1.trans hz_gt, hz_lt_one⟩, hz_no_Ioc z ⟨hz_gt, le_rfl⟩⟩, ?_⟩
  have hstep (k : Fin (N + 1)) :
      f (s k.succ) = f (s k.castSucc) + m k * (s k.succ - s k.castSucc) :=
    (haff k).2 (s k.succ) ⟨(hs.apply_castSucc_lt_succ k).le, le_rfl⟩
  have himg (k : Fin (N + 1)) :
      (fun x ↦ f (s k.castSucc) + m k * (x - s k.castSucc)) ''
          Set.Ioo (s k.castSucc) (s k.succ) =
        Set.uIoo (f (s k.castSucc)) (f (s k.succ)) := by
    rw [hstep k]
    exact affine_image_Ioo (hs.apply_castSucc_lt_succ k) (haff k).1
  have hfin_inj (k : Fin (N + 1)) {x₁ x₂ : ℝ} (h1 : x₁ ∈ Set.Icc (s k.castSucc) (s k.succ))
      (h2 : x₂ ∈ Set.Icc (s k.castSucc) (s k.succ)) (heq : f x₁ = f x₂) : x₁ = x₂ := by
    rw [(haff k).2 x₁ h1, (haff k).2 x₂ h2] at heq
    linarith [mul_left_cancel₀ (haff k).1 (add_left_cancel heq)]
  have hz_uIoo_iff (k : Fin (N + 1)) :
      z ∈ Set.uIoo (f (s k.castSucc)) (f (s k.succ)) ↔
        y ∈ Set.uIoo (f (s k.castSucc)) (f (s k.succ)) ∨
          (f (s k.castSucc) = y ∧ 0 < m k) ∨ (f (s k.succ) = y ∧ m k < 0) := by
    have hne1 : ∀ h : y < f (s k.castSucc), z < f (s k.castSucc) := fun h ↦ by
      by_contra hle; exact hz_no_Ioc _ ⟨h, not_lt.mp hle⟩ ⟨k.castSucc, rfl⟩
    have hne2 : ∀ h : y < f (s k.succ), z < f (s k.succ) := fun h ↦ by
      by_contra hle; exact hz_no_Ioc _ ⟨h, not_lt.mp hle⟩ ⟨k.succ, rfl⟩
    have hlen : 0 < s k.succ - s k.castSucc := sub_pos.mpr (hs.apply_castSucc_lt_succ k)
    rcases lt_or_gt_of_ne (haff k).1 with hmneg | hmpos
    · have hfl : f (s k.succ) < f (s k.castSucc) := by
        have := mul_neg_of_neg_of_pos hmneg hlen; linarith [hstep k]
      simp only [Set.uIoo_of_gt hfl, Set.mem_Ioo]
      refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, ?_⟩
      · rcases lt_trichotomy (f (s k.succ)) y with hlt | heq | hgt
        · exact Or.inl ⟨hlt, hz_gt.trans hhi⟩
        · exact Or.inr (Or.inr ⟨heq, hmneg⟩)
        · linarith [hne2 hgt]
      · rintro (⟨hlo, hhi⟩ | ⟨_, hm'⟩ | ⟨heq, _⟩)
        · exact ⟨hlo.trans hz_gt, hne1 hhi⟩
        · linarith
        · exact ⟨heq ▸ hz_gt, hne1 (heq ▸ hfl)⟩
    · have hfl : f (s k.castSucc) < f (s k.succ) := by
        have := mul_pos hmpos hlen; linarith [hstep k]
      simp only [Set.uIoo_of_lt hfl, Set.mem_Ioo]
      refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, ?_⟩
      · rcases lt_trichotomy (f (s k.castSucc)) y with hlt | heq | hgt
        · exact Or.inl ⟨hlt, hz_gt.trans hhi⟩
        · exact Or.inr (Or.inl ⟨heq, hmpos⟩)
        · linarith [hne1 hgt]
      · rintro (⟨hlo, hhi⟩ | ⟨heq, _⟩ | ⟨_, hm'⟩)
        · exact ⟨hlo.trans hz_gt, hne2 hhi⟩
        · exact ⟨heq ▸ hz_gt, hne2 (heq ▸ hfl)⟩
        · linarith
  have hk_witness (k : Fin (N + 1)) (hk : z ∈ Set.uIoo (f (s k.castSucc)) (f (s k.succ))) :
      ∃ x ∈ Set.Icc (s k.castSucc) (s k.succ),
        f x = y ∧ deriv f x = m k ∧
          (x = s k.castSucc → 0 < m k) ∧ (x = s k.succ → m k < 0) := by
    rcases (hz_uIoo_iff k).mp hk with hyk | ⟨hyeq, hmpos⟩ | ⟨hyeq, hmneg⟩
    · rw [← himg k] at hyk
      rcases hyk with ⟨x, hxIoo, hfx⟩
      have hxIcc := Ioo_subset_Icc_self hxIoo
      have hfx' : f x = y := by rw [(haff k).2 x hxIcc]; exact hfx
      have hder := (deriv_affineOn_Ioo hxIoo
        (fun t ht ↦ (haff k).2 t (Ioo_subset_Icc_self ht))).2
      exact ⟨x, hxIcc, hfx', hder, fun h ↦ absurd h hxIoo.1.ne', fun h ↦ absurd h hxIoo.2.ne⟩
    · have hx0 : s k.castSucc ≠ 0 := fun h0 ↦ hyEnd (by simp [← hyeq, h0])
      have hkpos : 0 < k.val := Fin.pos_of_ne_zero fun h0 ↦
        hx0 (by rw [h0, Fin.castSucc_zero]; exact hs.isIntervalSubdivision.apply_zero)
      let p : Fin (N + 1) := ⟨k.val - 1, by omega⟩
      have hps : p.succ = k.castSucc := Fin.ext (by simp [p]; omega)
      have hx01 : s k.castSucc ∈ Set.Icc (0 : ℝ) 1 := hs.isIntervalSubdivision.mem_Icc k.castSucc
      have hdiff : DifferentiableAt ℝ f (s k.castSucc) := by
        by_contra hnd; exact hyND ⟨s k.castSucc, ⟨mem_nonDiffSet_iff.mpr hnd, hx01⟩, hyeq⟩
      have hd := deriv_at_subdivision_node (hps ▸ hs.apply_castSucc_lt_succ p)
        (hs.apply_castSucc_lt_succ k) (fun t ht ↦ (haff p).2 t (hps ▸ ht))
        (fun t ht ↦ (haff k).2 t ht) hdiff
      exact ⟨s k.castSucc, ⟨le_rfl, (hs.apply_castSucc_lt_succ k).le⟩, hyeq, hd.2.symm,
        fun _ ↦ hmpos, fun h ↦ absurd h (hs.apply_castSucc_lt_succ k).ne⟩
    · have hx1 : s k.succ ≠ 1 := fun h1 ↦ hyEnd (by simp [← hyeq, h1])
      have hklt : k.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun hN ↦
        hx1 (by rw [show k = Fin.last N from Fin.ext hN]
                exact hs.isIntervalSubdivision.apply_last)
      let q : Fin (N + 1) := ⟨k.val + 1, by omega⟩
      have hqs : q.castSucc = k.succ := Fin.ext (by simp [q])
      have hx01 : s k.succ ∈ Set.Icc (0 : ℝ) 1 := hs.isIntervalSubdivision.mem_Icc k.succ
      have hdiff : DifferentiableAt ℝ f (s k.succ) := by
        by_contra hnd; exact hyND ⟨s k.succ, ⟨mem_nonDiffSet_iff.mpr hnd, hx01⟩, hyeq⟩
      have hd := deriv_at_subdivision_node (hs.apply_castSucc_lt_succ k)
        (hqs ▸ hs.apply_castSucc_lt_succ q) (fun t ht ↦ (haff k).2 t ht)
        (fun t ht ↦ (haff q).2 t (hqs ▸ ht)) hdiff
      exact ⟨s k.succ, ⟨(hs.apply_castSucc_lt_succ k).le, le_rfl⟩, hyeq, hd.1.symm,
        fun h ↦ absurd h (hs.apply_castSucc_lt_succ k).ne', fun _ ↦ hmneg⟩
  choose! x_fn hxk_fn hfx_fn hder_fn hleft_fn hright_fn using hk_witness
  let T : Finset (Fin (N + 1)) :=
    Finset.univ.filter fun k ↦ z ∈ Set.uIoo (f (s k.castSucc)) (f (s k.succ))
  rw [show (∑ k : Fin (N + 1),
      (Set.uIoo (f (s k.castSucc)) (f (s k.succ))).indicator (fun _ ↦ |m k|⁻¹) z) =
    ∑ k ∈ T, |m k|⁻¹ by simp only [T, Set.indicator_apply, Finset.sum_filter]]
  refine (Finset.sum_bij (fun k _ ↦ x_fn k) ?_ ?_ ?_ ?_).symm
  · intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    exact hfin.mem_toFinset.mpr ⟨hfx_fn k hk',
      le_trans (hs.isIntervalSubdivision.mem_Icc k.castSucc).1 (hxk_fn k hk').1,
      le_trans (hxk_fn k hk').2 (hs.isIntervalSubdivision.mem_Icc k.succ).2⟩
  · have hord : ∀ {a b : Fin (N + 1)},
        z ∈ Set.uIoo (f (s a.castSucc)) (f (s a.succ)) →
        z ∈ Set.uIoo (f (s b.castSucc)) (f (s b.succ)) →
        a < b → x_fn a ≠ x_fn b := by
      intro a b ha hb hab heq
      have hsc : a.succ ≤ b.castSucc := by change a.val + 1 ≤ b.val; exact hab
      have hmono := hs.isIntervalSubdivision.monotone hsc
      have hxsa : x_fn a = s a.succ :=
        le_antisymm (hxk_fn a ha).2 (hmono.trans (heq ▸ (hxk_fn b hb).1))
      have hxsb : x_fn b = s b.castSucc :=
        le_antisymm ((heq ▸ (hxk_fn a ha).2).trans hmono) (hxk_fn b hb).1
      have hneg := hright_fn a ha hxsa
      have hpos := hleft_fn b hb hxsb
      have hm_eq : m a = m b := (hder_fn a ha).symm.trans (heq ▸ hder_fn b hb)
      linarith
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hord (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2 hlt heq
    · exact hord (Finset.mem_filter.mp hk₂).2 (Finset.mem_filter.mp hk₁).2 hgt heq.symm
  · intro x hx
    have hxS := hfin.mem_toFinset.mp hx
    have hfx : f x = y := hxS.1
    have hx0 : x ≠ 0 := fun h0 ↦ hyEnd (by simp [← hfx, h0])
    have hx1 : x ≠ 1 := fun h1 ↦ hyEnd (by simp [← hfx, h1])
    have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hxS.2.1 hx0.symm, lt_of_le_of_ne hxS.2.2 hx1⟩
    obtain ⟨k, hk, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ico ⟨hxS.2.1, hx01.2⟩
    rcases eq_or_lt_of_le hk.1 with hxk | hxk
    · have hkpos : 0 < k.val := Fin.pos_of_ne_zero fun h0 ↦
        hx0 (by rw [← hxk, h0, Fin.castSucc_zero]; exact hs.isIntervalSubdivision.apply_zero)
      let p : Fin (N + 1) := ⟨k.val - 1, by omega⟩
      have hps : p.succ = k.castSucc := Fin.ext (by simp [p]; omega)
      have hdiff : DifferentiableAt ℝ f x := by
        by_contra hnd; exact hyND ⟨x, ⟨mem_nonDiffSet_iff.mpr hnd, hxS.2⟩, hfx⟩
      have hxs : x = s k.castSucc := hxk.symm
      have hd := deriv_at_subdivision_node (hps ▸ hs.apply_castSucc_lt_succ p)
        (hs.apply_castSucc_lt_succ k) (fun t ht ↦ (haff p).2 t (hps ▸ ht))
        (fun t ht ↦ (haff k).2 t (hxs ▸ ht)) (hxs ▸ hdiff)
      have hm_eq : m p = m k := hd.1.trans hd.2.symm
      rcases lt_or_gt_of_ne (haff k).1 with hmneg | hmpos
      · have hpT : z ∈ Set.uIoo (f (s p.castSucc)) (f (s p.succ)) :=
          (hz_uIoo_iff p).mpr (Or.inr (Or.inr ⟨by rw [hps, ← hxs, hfx], hm_eq ▸ hmneg⟩))
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpT⟩,
          hfin_inj p (hxk_fn p hpT)
            ⟨(hs.apply_castSucc_lt_succ p).le.trans_eq ((congrArg s hps).trans hxs.symm),
              ((congrArg s hps).trans hxs.symm).ge⟩
            ((hfx_fn p hpT).trans hfx.symm)⟩
      · have hkT : z ∈ Set.uIoo (f (s k.castSucc)) (f (s k.succ)) :=
          (hz_uIoo_iff k).mpr (Or.inr (Or.inl ⟨hxs ▸ hfx, hmpos⟩))
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkT⟩,
          hfin_inj k (hxk_fn k hkT) ⟨hk.1, hk.2.le⟩ ((hfx_fn k hkT).trans hfx.symm)⟩
    · have hyk : y ∈ Set.uIoo (f (s k.castSucc)) (f (s k.succ)) := by
        rw [← himg k]
        refine ⟨x, ⟨hxk, hk.2⟩, ?_⟩
        dsimp only
        rw [← (haff k).2 x ⟨hk.1, hk.2.le⟩, hfx]
      have hkT := (hz_uIoo_iff k).mpr (Or.inl hyk)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkT⟩,
        hfin_inj k (hxk_fn k hkT) ⟨hk.1, hk.2.le⟩ ((hfx_fn k hkT).trans hfx.symm)⟩
  · exact fun k hk ↦ by rw [hder_fn k (Finset.mem_filter.mp hk).2]

/-- Equation `(e:3)` for `IntervalMap`: a piecewise affine `IntervalMap` with nonzero slopes
preserves Lebesgue measure iff `∑_{x ∈ F⁻¹(y)} |F'(x)|⁻¹ = 1` outside the image of `nonDiffSet`
and endpoint values `{F 0, F 1}`. -/
theorem measurePreserving_intervalMap_iff_deriv_sum_eq_one (F : IntervalMap) {N : ℕ}
    {s : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 1)
    (haff : ∀ k : Fin (N + 1), m k ≠ 0 ∧
      ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ),
        intervalMapReal F x = intervalMapReal F (s k.castSucc) + m k * (x - s k.castSucc)) :
    MeasurePreserving F volume volume ↔
      ∀ y ∈ Set.Ioo (0 : ℝ) 1 \
          (intervalMapReal F '' (nonDiffSet (intervalMapReal F) ∩ Set.Icc (0 : ℝ) 1) ∪
            {intervalMapReal F 0, intervalMapReal F 1}),
        (∑ x ∈ (finite_preimage_intervalMapReal_singleton hs haff y).toFinset,
          |deriv (intervalMapReal F) x|⁻¹) = 1 := by
  classical
  have hnd_sub : nonDiffSet (intervalMapReal F) ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.range s := by
    intro x ⟨hxnd, hx01⟩
    by_contra hxnot
    have hx1 : x ≠ 1 := fun h1 ↦
      hxnot ⟨Fin.last (N + 1), h1 ▸ hs.isIntervalSubdivision.apply_last⟩
    obtain ⟨k, hxk, _⟩ :=
      hs.isIntervalSubdivision.existsUnique_mem_Ico ⟨hx01.1, lt_of_le_of_ne hx01.2 hx1⟩
    have hxlt : s k.castSucc < x := lt_of_le_of_ne hxk.1 (fun h0 ↦ hxnot ⟨k.castSucc, h0⟩)
    exact (mem_nonDiffSet_iff.mp hxnd) (deriv_affineOn_Ioo ⟨hxlt, hxk.2⟩
      (fun t ht ↦ (haff k).2 t (Ioo_subset_Icc_self ht))).1
  rw [measurePreserving_intervalMap_iff_slope_sum_eq_one F hs haff]
  constructor
  · intro hslope y hy
    have hfin := finite_preimage_intervalMapReal_singleton hs haff y
    obtain ⟨z, hz, hsum⟩ := piecewiseAffine_deriv_sum_eq_limit_slope_sum hs haff hy.1
      (fun h ↦ hy.2 (Or.inl h)) (fun h ↦ hy.2 (Or.inr h)) hfin
    rw [hsum]
    exact hslope z hz
  · intro hderiv
    have hE' :
        ∀ y ∈ Set.Ioo (0 : ℝ) 1 \
            (Set.range (fun j ↦ intervalMapReal F (s j)) ∪
              intervalMapReal F '' (nonDiffSet (intervalMapReal F) ∩ Set.Icc (0 : ℝ) 1)),
          (∑ k : Fin (N + 1),
            (Set.uIoo (intervalMapReal F (s k.castSucc))
              (intervalMapReal F (s k.succ))).indicator (fun _ ↦ |m k|⁻¹) y) = 1 := by
      intro y hy
      have hy_not_range : y ∉ Set.range (fun j ↦ intervalMapReal F (s j)) :=
        fun h ↦ hy.2 (Or.inl h)
      have hy_not_end : y ∉ ({intervalMapReal F 0, intervalMapReal F 1} : Set ℝ) := by
        rintro (rfl | rfl)
        · exact hy_not_range ⟨0, congrArg (intervalMapReal F) hs.isIntervalSubdivision.apply_zero⟩
        · exact hy_not_range
            ⟨Fin.last (N + 1), congrArg (intervalMapReal F) hs.isIntervalSubdivision.apply_last⟩
      have hfin := finite_preimage_intervalMapReal_singleton hs haff y
      have hdy := hderiv y ⟨hy.1, fun hmem ↦ by
        rcases hmem with h1 | h2
        · exact hy.2 (Or.inr h1)
        · exact hy_not_end h2⟩
      let T : Finset (Fin (N + 1)) := Finset.univ.filter fun k ↦
        y ∈ Set.uIoo (intervalMapReal F (s k.castSucc)) (intervalMapReal F (s k.succ))
      rw [show (∑ k : Fin (N + 1),
          (Set.uIoo (intervalMapReal F (s k.castSucc))
            (intervalMapReal F (s k.succ))).indicator (fun _ ↦ |m k|⁻¹) y) =
        ∑ k ∈ T, |m k|⁻¹ by simp only [T, Set.indicator_apply, Finset.sum_filter], ← hdy]
      have himg (k : Fin (N + 1)) :
          (fun x ↦ intervalMapReal F (s k.castSucc) + m k * (x - s k.castSucc)) ''
              Set.Ioo (s k.castSucc) (s k.succ) =
            Set.uIoo (intervalMapReal F (s k.castSucc)) (intervalMapReal F (s k.succ)) := by
        have hstep := (haff k).2 (s k.succ) ⟨(hs.apply_castSucc_lt_succ k).le, le_rfl⟩
        rw [hstep]
        exact affine_image_Ioo (hs.apply_castSucc_lt_succ k) (haff k).1
      have hk_mem (k : Fin (N + 1))
          (hk : y ∈ Set.uIoo (intervalMapReal F (s k.castSucc)) (intervalMapReal F (s k.succ))) :
          ∃ x ∈ Set.Ioo (s k.castSucc) (s k.succ),
            intervalMapReal F x = y ∧ deriv (intervalMapReal F) x = m k := by
        rw [← himg k] at hk
        rcases hk with ⟨x, hxIoo, hfx⟩
        have hfx' : intervalMapReal F x = y := by
          rw [(haff k).2 x (Ioo_subset_Icc_self hxIoo)]; exact hfx
        have hder := (deriv_affineOn_Ioo hxIoo
          (fun t ht ↦ (haff k).2 t (Ioo_subset_Icc_self ht))).2
        exact ⟨x, hxIoo, hfx', hder⟩
      choose! x_fn hxIoo_fn hfx_fn hder_fn using hk_mem
      refine Finset.sum_bij (fun k _ ↦ x_fn k) ?_ ?_ ?_ ?_
      · intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        exact hfin.mem_toFinset.mpr ⟨hfx_fn k hk',
          le_trans (hs.isIntervalSubdivision.mem_Icc k.castSucc).1 (hxIoo_fn k hk').1.le,
          le_trans (hxIoo_fn k hk').2.le (hs.isIntervalSubdivision.mem_Icc k.succ).2⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have hdisj := Order.pairwiseDisjoint_Ioo_castSucc_succ hs.isIntervalSubdivision.monotone
        by_contra hne
        exact (hdisj (mem_univ k₁) (mem_univ k₂) hne).le_bot
          ⟨hxIoo_fn k₁ (Finset.mem_filter.mp hk₁).2,
            heq ▸ hxIoo_fn k₂ (Finset.mem_filter.mp hk₂).2⟩
      · intro x hx
        have hxS := hfin.mem_toFinset.mp hx
        have hx_not_s : ∀ j, x ≠ s j := fun j heq ↦
          hy_not_range ⟨j, show intervalMapReal F (s j) = y from heq ▸ hxS.1⟩
        have hx1 : x ≠ 1 := fun h1 ↦
          hx_not_s (Fin.last (N + 1)) (h1.trans hs.isIntervalSubdivision.apply_last.symm)
        obtain ⟨k, hxk, _⟩ :=
          hs.isIntervalSubdivision.existsUnique_mem_Ico ⟨hxS.2.1, lt_of_le_of_ne hxS.2.2 hx1⟩
        have hxIoo : x ∈ Set.Ioo (s k.castSucc) (s k.succ) :=
          ⟨lt_of_le_of_ne hxk.1 (hx_not_s k.castSucc).symm, hxk.2⟩
        have hkT :
            y ∈ Set.uIoo (intervalMapReal F (s k.castSucc)) (intervalMapReal F (s k.succ)) := by
          rw [← himg k]
          refine ⟨x, hxIoo, ?_⟩
          dsimp only
          rw [← (haff k).2 x (Ioo_subset_Icc_self hxIoo)]
          exact hxS.1
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkT⟩, ?_⟩
        have hf1 := (haff k).2 (x_fn k) (Ioo_subset_Icc_self (hxIoo_fn k hkT))
        have hf2 := (haff k).2 x (Ioo_subset_Icc_self hxIoo)
        rw [hfx_fn k hkT] at hf1
        rw [hxS.1] at hf2
        linarith [mul_left_cancel₀ (haff k).1 (by linarith :
          m k * (x_fn k - s k.castSucc) = m k * (x - s k.castSucc))]
      · exact fun k hk ↦ by rw [hder_fn k (Finset.mem_filter.mp hk).2]
    have hEfin_big :
        (Set.range (fun j ↦ intervalMapReal F (s j)) ∪
          intervalMapReal F '' (nonDiffSet (intervalMapReal F) ∩ Set.Icc (0 : ℝ) 1)).Finite :=
      (Set.finite_range _).union (((Set.finite_range s).subset hnd_sub).image _)
    let c : Fin (N + 1) → ℝ := fun k ↦ intervalMapReal F (s k.castSucc)
    let d : Fin (N + 1) → ℝ := fun k ↦ intervalMapReal F (s k.succ)
    have hd : ∀ k : Fin (N + 1), d k = c k + m k * (s k.succ - s k.castSucc) := fun k ↦
      (haff k).2 (s k.succ) ⟨(hs.apply_castSucc_lt_succ k).le, le_rfl⟩
    have hvol :=
      (piecewiseAffine_measure_eq_iff_slope_sum_eq_one hs (fun k ↦ (haff k).1)
        (fun k x hx ↦ (haff k).2 x (Ioo_subset_Icc_self hx)) hd
        (Set.range (fun j ↦ intervalMapReal F (s j)) ∪
          intervalMapReal F '' (nonDiffSet (intervalMapReal F) ∩ Set.Icc (0 : ℝ) 1))
        hEfin_big (fun k _ ↦ Or.inl ⟨k.castSucc, rfl⟩) (fun k _ ↦ Or.inl ⟨k.succ, rfl⟩)).mpr hE'
    exact ((measurePreserving_intervalMap_iff_slope_sum_eq_one F hs haff).mp
      ((measurePreserving_intervalMap_iff F).mpr hvol))

/-- Lemma 11 (slope-sum form for `liftRep`): for a piecewise affine lift `F` with nonzero
slopes and no integer crossings inside `(t k.castSucc, t k.succ)`, `liftRep F` preserves Lebesgue
measure on `[0, 1)` iff the slope sum equals `1` outside the finite endpoint values in `(0, 1)`.
-/
theorem measurePreserving_liftRep_iff_slope_sum_eq_one {F : ℝ → ℝ}
    {N : ℕ} {t : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ} {n : Fin (N + 1) → ℤ}
    (ht : Order.IsStrictIntervalSubdivision t 0 1)
    (haff : ∀ k : Fin (N + 1), m k ≠ 0 ∧
      ∀ x ∈ Set.Icc (t k.castSucc) (t k.succ), F x = F (t k.castSucc) + m k * (x - t k.castSucc))
    (hnoInt : ∀ k : Fin (N + 1),
      F '' Set.Ioo (t k.castSucc) (t k.succ) ⊆ Set.Ioo (n k : ℝ) ((n k : ℝ) + 1)) :
    (∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ico (0 : ℝ) 1 →
        volume (liftRep F ⁻¹' A ∩ Set.Ico (0 : ℝ) 1) = volume A) ↔
      ∀ y ∈ Set.Ioo (0 : ℝ) 1 \ Set.range (fun j ↦ liftRep F (t j)),
        (∑ k : Fin (N + 1),
          (Set.uIoo (F (t k.castSucc) - n k) (F (t k.succ) - n k)).indicator
            (fun _ ↦ |m k|⁻¹) y) = 1 := by
  let c : Fin (N + 1) → ℝ := fun k ↦ F (t k.castSucc) - n k
  let d : Fin (N + 1) → ℝ := fun k ↦ F (t k.succ) - n k
  have hrep : ∀ k : Fin (N + 1), ∀ x ∈ Set.Ioo (t k.castSucc) (t k.succ),
      liftRep F x = c k + m k * (x - t k.castSucc) := by
    intro k x hx
    have hmem : F x ∈ Set.Ioo (n k : ℝ) ((n k : ℝ) + 1) := hnoInt k ⟨x, hx, rfl⟩
    have hfl : ⌊F x⌋ = n k := Int.floor_eq_iff.mpr ⟨hmem.1.le, hmem.2⟩
    rw [liftRep_def, Int.fract, hfl, (haff k).2 x (Ioo_subset_Icc_self hx)]
    dsimp only [c]
    ring
  have hd : ∀ k : Fin (N + 1), d k = c k + m k * (t k.succ - t k.castSucc) := fun k ↦ by
    dsimp only [c, d]
    rw [(haff k).2 (t k.succ) ⟨(ht.apply_castSucc_lt_succ k).le, le_rfl⟩]
    ring
  have heq_vol :
      (∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ico (0 : ℝ) 1 →
          volume (liftRep F ⁻¹' A ∩ Set.Ico (0 : ℝ) 1) = volume A) ↔
        ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Icc (0 : ℝ) 1 →
          volume (liftRep F ⁻¹' A ∩ Set.Icc (0 : ℝ) 1) = volume A := by
    constructor
    · intro h A hA hAsub
      have hsubIco : A ∩ Set.Ico (0 : ℝ) 1 ⊆ Set.Ico (0 : ℝ) 1 := inter_subset_right
      have hpre : liftRep F ⁻¹' (A ∩ Set.Ico (0 : ℝ) 1) = liftRep F ⁻¹' A := by
        ext x
        exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, liftRep_mem_Ico F x⟩⟩
      have hvolA : volume (A ∩ Set.Ico (0 : ℝ) 1) = volume A := by
        rw [volume_inter_Ico_eq_inter_Icc, inter_eq_left.mpr hAsub]
      rw [← volume_inter_Ico_eq_inter_Icc, ← hpre, h _ (hA.inter measurableSet_Ico) hsubIco,
        hvolA]
    · intro h A hA hAsub
      rw [volume_inter_Ico_eq_inter_Icc]
      exact h A hA (hAsub.trans Ico_subset_Icc_self)
  rw [heq_vol]
  refine piecewiseAffine_measure_eq_iff_slope_sum_eq_one ht (fun k ↦ (haff k).1) hrep hd
    (Set.range (fun j ↦ liftRep F (t j))) (Set.finite_range _) ?_ ?_
  · intro k hck
    have hfl : ⌊F (t k.castSucc)⌋ = n k :=
      Int.floor_eq_iff.mpr ⟨by linarith [hck.1], by linarith [hck.2]⟩
    refine ⟨k.castSucc, ?_⟩
    change liftRep F (t k.castSucc) = c k
    rw [liftRep_def, Int.fract, hfl]
  · intro k hdk
    have hfl : ⌊F (t k.succ)⌋ = n k :=
      Int.floor_eq_iff.mpr ⟨by linarith [hdk.1], by linarith [hdk.2]⟩
    refine ⟨k.succ, ?_⟩
    change liftRep F (t k.succ) = d k
    rw [liftRep_def, Int.fract, hfl]

/-- Sufficiency of the piecewise affine slope-sum condition for `IsCircleLMPLift F`. -/
theorem isCircleLMPLift_of_piecewiseAffine_slope_sum_eq_one {F : ℝ → ℝ} (hF : Continuous F)
    {d : ℤ} (hdeg : ∀ x : ℝ, F (x + 1) = F x + d)
    {N : ℕ} {t : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ} {n : Fin (N + 1) → ℤ}
    (ht : Order.IsStrictIntervalSubdivision t 0 1)
    (haff : ∀ k : Fin (N + 1), m k ≠ 0 ∧
      ∀ x ∈ Set.Icc (t k.castSucc) (t k.succ), F x = F (t k.castSucc) + m k * (x - t k.castSucc))
    (hnoInt : ∀ k : Fin (N + 1),
      F '' Set.Ioo (t k.castSucc) (t k.succ) ⊆ Set.Ioo (n k : ℝ) ((n k : ℝ) + 1))
    (hsum : ∀ y ∈ Set.Ioo (0 : ℝ) 1 \ Set.range (fun j ↦ liftRep F (t j)),
      (∑ k : Fin (N + 1),
        (Set.uIoo (F (t k.castSucc) - n k) (F (t k.succ) - n k)).indicator
          (fun _ ↦ |m k|⁻¹) y) = 1) :
    IsCircleLMPLift F :=
  isCircleLMPLift_iff_liftRep.mpr ⟨hF, ⟨d, hdeg⟩,
    (measurePreserving_liftRep_iff_slope_sum_eq_one ht haff hnoInt).mpr hsum⟩

/-- Criterion for `IsCircleLMPLift F` via the piecewise affine slope-sum condition. -/
theorem isCircleLMPLift_iff_slope_sum_eq_one {F : ℝ → ℝ} (hF : Continuous F)
    {d : ℤ} (hdeg : ∀ x : ℝ, F (x + 1) = F x + d)
    {N : ℕ} {t : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ} {n : Fin (N + 1) → ℤ}
    (ht : Order.IsStrictIntervalSubdivision t 0 1)
    (haff : ∀ k : Fin (N + 1), m k ≠ 0 ∧
      ∀ x ∈ Set.Icc (t k.castSucc) (t k.succ), F x = F (t k.castSucc) + m k * (x - t k.castSucc))
    (hnoInt : ∀ k : Fin (N + 1),
      F '' Set.Ioo (t k.castSucc) (t k.succ) ⊆ Set.Ioo (n k : ℝ) ((n k : ℝ) + 1)) :
    IsCircleLMPLift F ↔
      ∀ y ∈ Set.Ioo (0 : ℝ) 1 \ Set.range (fun j ↦ liftRep F (t j)),
        (∑ k : Fin (N + 1),
          (Set.uIoo (F (t k.castSucc) - n k) (F (t k.succ) - n k)).indicator
            (fun _ ↦ |m k|⁻¹) y) = 1 := by
  rw [isCircleLMPLift_iff_liftRep, measurePreserving_liftRep_iff_slope_sum_eq_one ht haff hnoInt]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hF, ⟨d, hdeg⟩, h⟩⟩

/-- Unconditional equivalence between `LambdaEquivOn` on `Ico a b` and on `Icc a b`. -/
theorem lambdaEquivOn_Ico_iff_Icc {a b : ℝ} {F G : ℝ → ℝ} :
    LambdaEquivOn (Set.Ico a b) F G ↔ LambdaEquivOn (Set.Icc a b) F G := by
  simp only [lambdaEquivOn_iff, volume_inter_Ico_eq_inter_Icc]

/-- Unconditional equivalence between `LambdaEquivOn` on `Ioo a b` and on `Icc a b`. -/
theorem lambdaEquivOn_Ioo_iff_Icc {a b : ℝ} {F G : ℝ → ℝ} :
    LambdaEquivOn (Set.Ioo a b) F G ↔ LambdaEquivOn (Set.Icc a b) F G := by
  simp only [lambdaEquivOn_iff, volume_inter_Ioo_eq_inter_Icc]

/-- Unconditional equivalence between `LambdaEquivOn` on `Ioc a b` and on `Icc a b`. -/
theorem lambdaEquivOn_Ioc_iff_Icc {a b : ℝ} {F G : ℝ → ℝ} :
    LambdaEquivOn (Set.Ioc a b) F G ↔ LambdaEquivOn (Set.Icc a b) F G := by
  simp only [lambdaEquivOn_iff, volume_inter_Ioc_eq_inter_Icc]

/-- `LambdaEquivOn` glues over the half-open subintervals `[s k.castSucc, s k.succ)` of an
interval subdivision `s` of `[a, b]`. -/
theorem lambdaEquivOn_iUnion_Ico {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ} {F G : ℝ → ℝ}
    (hs : Order.IsIntervalSubdivision s a b)
    (h : ∀ k : Fin N, LambdaEquivOn (Set.Ico (s k.castSucc) (s k.succ)) F G) :
    LambdaEquivOn (Set.Ico a b) F G := by
  rw [lambdaEquivOn_iff]
  intro A hA
  have hIco : Set.Ico a b = ⋃ k : Fin N, Set.Ico (s k.castSucc) (s k.succ) :=
    hs.iUnion_Ico_castSucc_succ.symm
  have hdisj :
      Pairwise (Function.onFun Disjoint fun k : Fin N ↦ Set.Ico (s k.castSucc) (s k.succ)) :=
    fun i j hij ↦
      Order.pairwiseDisjoint_Ico_castSucc_succ hs.monotone (mem_univ i) (mem_univ j) hij
  have hrestrict :
      (volume : Measure ℝ).restrict (Set.Ico a b) =
        Measure.sum fun k : Fin N ↦
          (volume : Measure ℝ).restrict (Set.Ico (s k.castSucc) (s k.succ)) := by
    rw [hIco]
    exact Measure.restrict_iUnion hdisj fun _ ↦ measurableSet_Ico
  have happly (H : ℝ → ℝ) :
      volume (H ⁻¹' A ∩ Set.Ico a b) =
        ∑' k : Fin N, volume (H ⁻¹' A ∩ Set.Ico (s k.castSucc) (s k.succ)) := by
    calc volume (H ⁻¹' A ∩ Set.Ico a b)
        = (volume.restrict (Set.Ico a b)) (H ⁻¹' A) :=
          (Measure.restrict_apply' measurableSet_Ico).symm
      _ = (Measure.sum fun k : Fin N ↦
            volume.restrict (Set.Ico (s k.castSucc) (s k.succ))) (H ⁻¹' A) := by rw [hrestrict]
      _ = ∑' k : Fin N, (volume.restrict (Set.Ico (s k.castSucc) (s k.succ))) (H ⁻¹' A) :=
            Measure.sum_apply_of_countable _ _
      _ = ∑' k : Fin N, volume (H ⁻¹' A ∩ Set.Ico (s k.castSucc) (s k.succ)) := by
            refine tsum_congr fun k ↦ Measure.restrict_apply' measurableSet_Ico
  rw [happly F, happly G]
  exact tsum_congr fun k ↦ (lambdaEquivOn_iff.mp (h k)) A hA

/-- `LambdaEquivOn` glues over the closed subintervals `[s k.castSucc, s k.succ]` of an interval
subdivision `s` of `[a, b]`. -/
theorem lambdaEquivOn_of_subdivision {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ} {F G : ℝ → ℝ}
    (hs : Order.IsIntervalSubdivision s a b)
    (h : ∀ k : Fin N, LambdaEquivOn (Set.Icc (s k.castSucc) (s k.succ)) F G) :
    LambdaEquivOn (Set.Icc a b) F G :=
  lambdaEquivOn_Ico_iff_Icc.mp
    (lambdaEquivOn_iUnion_Ico hs fun k ↦ lambdaEquivOn_Ico_iff_Icc.mpr (h k))

/-- Left composition by a measurable function preserves `LambdaEquivOn`. -/
theorem lambdaEquivOn_comp_left {s : Set ℝ} {F G φ : ℝ → ℝ} (h : LambdaEquivOn s F G)
    (hφ : Measurable φ) : LambdaEquivOn s (φ ∘ F) (φ ∘ G) := by
  rw [lambdaEquivOn_iff]
  intro A hA
  simpa only [Set.preimage_comp] using (lambdaEquivOn_iff.mp h) (φ ⁻¹' A) (hφ hA)

/-- `LambdaEquivOn` descends from lifts `F, G` to their `[0, 1)` representatives `liftRep`. -/
theorem lambdaEquivOn_liftRep_of_lambdaEquivOn {s : Set ℝ} {F G : ℝ → ℝ}
    (h : LambdaEquivOn s F G) : LambdaEquivOn s (liftRep F) (liftRep G) := by
  have hcomp : ∀ H : ℝ → ℝ, liftRep H = Int.fract ∘ H := fun H ↦ by
    ext x; rw [liftRep_def, Function.comp_apply]
  rw [hcomp F, hcomp G]
  exact lambdaEquivOn_comp_left h measurable_fract

/-- For any `1`-periodic function `H : ℝ → ℝ`, the preimage measure on `[p₀, p₀ + 1)` equals the
preimage measure on `[0, 1)`. -/
theorem volume_preimage_Ico_add_one_eq {H : ℝ → ℝ} (hper : ∀ x : ℝ, H (x + 1) = H x)
    (p₀ : ℝ) (A : Set ℝ) :
    volume (H ⁻¹' A ∩ Set.Ico p₀ (p₀ + 1)) = volume (H ⁻¹' A ∩ Set.Ico (0 : ℝ) 1) := by
  have hper_int : ∀ k : ℤ, ∀ x : ℝ, H (x + k) = H x := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ n ih => intro x; rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
    | pred n ih =>
      intro x
      have := hper (x - ((n : ℤ) : ℝ) - 1)
      rw [show x + ((- (n : ℤ) - 1 : ℤ) : ℝ) = x - ((n : ℤ) : ℝ) - 1 by push_cast; ring,
        ← this, show x - ((n : ℤ) : ℝ) - 1 + 1 = x + ((- (n : ℤ) : ℤ) : ℝ) by push_cast; ring]
      exact ih x
  let k : ℤ := ⌊p₀⌋
  let r : ℝ := Int.fract p₀
  have hshift (m : ℤ) (u v : ℝ) :
      volume (H ⁻¹' A ∩ Set.Ico u v) = volume (H ⁻¹' A ∩ Set.Ico (u - m) (v - m)) := by
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (m : ℝ)
    have hpre : (fun x ↦ x + (m : ℝ)) ⁻¹' (H ⁻¹' A ∩ Set.Ico u v) =
        H ⁻¹' A ∩ Set.Ico (u - m) (v - m) := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_Ico, hper_int m x]
      exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩,
        fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩⟩
    calc volume (H ⁻¹' A ∩ Set.Ico u v)
        = (volume.map (fun x : ℝ ↦ x + (m : ℝ))) (H ⁻¹' A ∩ Set.Ico u v) := by rw [hmp.map_eq]
      _ = volume ((fun x : ℝ ↦ x + (m : ℝ)) ⁻¹' (H ⁻¹' A ∩ Set.Ico u v)) :=
          (Homeomorph.addRight (m : ℝ)).toMeasurableEquiv.map_apply _
      _ = volume (H ⁻¹' A ∩ Set.Ico (u - m) (v - m)) := by rw [hpre]
  have hsplit (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
      volume (H ⁻¹' A ∩ Set.Ico a c) =
        volume (H ⁻¹' A ∩ Set.Ico a b) + volume (H ⁻¹' A ∩ Set.Ico b c) := by
    rw [← Measure.restrict_apply' measurableSet_Ico, ← Set.Ico_union_Ico_eq_Ico hab hbc,
      Measure.restrict_union Set.Ico_disjoint_Ico_same measurableSet_Ico, add_apply,
      Measure.restrict_apply' measurableSet_Ico, Measure.restrict_apply' measurableSet_Ico]
  have hs1 := hshift k p₀ ((k : ℝ) + 1)
  have hs2 := hshift (k + 1) ((k : ℝ) + 1) (p₀ + 1)
  rw [show p₀ - (k : ℝ) = r from rfl, show (k : ℝ) + 1 - (k : ℝ) = 1 by ring] at hs1
  rw [show (k : ℝ) + 1 - ((k + 1 : ℤ) : ℝ) = 0 by push_cast; ring,
    show p₀ + 1 - ((k + 1 : ℤ) : ℝ) = r by dsimp [r]; rw [Int.fract]; push_cast; ring] at hs2
  rw [hsplit p₀ ((k : ℝ) + 1) (p₀ + 1) (Int.lt_floor_add_one p₀).le
      (by linarith [Int.floor_le p₀]),
    hsplit (0 : ℝ) r 1 (Int.fract_nonneg p₀) (Int.fract_lt_one p₀).le, hs1, hs2, add_comm]

/-- For `1`-periodic functions, `LambdaEquivOn` on `[p₀, p₀ + 1)` is equivalent to `LambdaEquivOn`
on `[0, 1)`. -/
theorem lambdaEquivOn_Ico_zero_one_of_periodic {H₁ H₂ : ℝ → ℝ}
    (h₁ : ∀ x : ℝ, H₁ (x + 1) = H₁ x) (h₂ : ∀ x : ℝ, H₂ (x + 1) = H₂ x) (p₀ : ℝ)
    (h : LambdaEquivOn (Set.Ico p₀ (p₀ + 1)) H₁ H₂) :
    LambdaEquivOn (Set.Ico (0 : ℝ) 1) H₁ H₂ := by
  rw [lambdaEquivOn_iff]
  intro A hA
  rw [← volume_preimage_Ico_add_one_eq h₁ p₀ A, ← volume_preimage_Ico_add_one_eq h₂ p₀ A]
  exact (lambdaEquivOn_iff.mp h) A hA

/-- If `G` lifts a `CircleLMP`, `F` is continuous and integer-equivariant, and `F` is
$\lambda$-equivalent to `G` on each subinterval `[p k.castSucc, p k.succ]` of a subdivision of
`[p₀, p₀ + 1]`, then `F` lifts a `CircleLMP`. -/
theorem isCircleLMPLift_of_lambdaEquivOn_subdivision {F G : ℝ → ℝ} (hG : IsCircleLMPLift G)
    (hF : Continuous F) {d : ℤ} (hdeg : ∀ x : ℝ, F (x + 1) = F x + d)
    {N : ℕ} {p : Fin (N + 1) → ℝ} {p₀ : ℝ} (hp : Order.IsIntervalSubdivision p p₀ (p₀ + 1))
    (h : ∀ k : Fin N, LambdaEquivOn (Set.Icc (p k.castSucc) (p k.succ)) F G) :
    IsCircleLMPLift F := by
  obtain ⟨_, ⟨dG, hdG⟩, hGvol⟩ := isCircleLMPLift_iff_liftRep.mp hG
  have hIco : LambdaEquivOn (Set.Ico p₀ (p₀ + 1)) (liftRep F) (liftRep G) :=
    lambdaEquivOn_liftRep_of_lambdaEquivOn
      (lambdaEquivOn_Ico_iff_Icc.mpr (lambdaEquivOn_of_subdivision hp h))
  have hper (H : ℝ → ℝ) (m : ℤ) (hm : ∀ x, H (x + 1) = H x + m) :
      ∀ x : ℝ, liftRep H (x + 1) = liftRep H x := fun x ↦ by
    rw [liftRep_def, liftRep_def, hm x, Int.fract_add_intCast]
  have h01 := lambdaEquivOn_Ico_zero_one_of_periodic (hper F d hdeg) (hper G dG hdG) p₀ hIco
  refine isCircleLMPLift_iff_liftRep.mpr ⟨hF, ⟨d, hdeg⟩, fun A hA hAsub ↦ ?_⟩
  rw [(lambdaEquivOn_iff.mp h01) A hA]
  exact hGvol A hA hAsub

end PiecewiseAffineAndLambdaEquiv

section AffineConjugacyLambdaEquiv

/-- Composition of `orientAffineMap pos 0 1 c d` with `posAffineMap a b 0 1` equals
`orientAffineMap pos a b c d`. -/
theorem orientAffineMap_zero_one_comp_posAffineMap (pos : Bool) (a b c d x : ℝ) :
    orientAffineMap pos 0 1 c d (posAffineMap a b 0 1 x) = orientAffineMap pos a b c d x := by
  cases pos
  · simp only [orientAffineMap_false, negAffineMap_def, posAffineMap_def]
    ring
  · simp only [orientAffineMap_true, posAffineMap_def]
    ring

/-- Scaling of Lebesgue measure under `posAffineMap a b 0 1` on `[a, b]`. -/
theorem volume_preimage_posAffineMap_Icc {a b : ℝ} (hab : a < b) (S : Set ℝ) :
    volume (posAffineMap a b 0 1 ⁻¹' S ∩ Set.Icc a b) =
      ENNReal.ofReal (b - a) * volume (S ∩ Set.Icc (0 : ℝ) 1) := by
  have hm : (1 - 0) / (b - a) ≠ 0 := div_ne_zero (by norm_num) (sub_ne_zero.mpr hab.ne')
  have hF : ∀ x ∈ Set.Ioo a b,
      posAffineMap a b 0 1 x = 0 + ((1 - 0) / (b - a)) * (x - a) := fun x _ ↦
    posAffineMap_def a b 0 1 x
  rw [← volume_inter_Ioo_eq_inter_Icc, volume_preimage_affine_inter_Ioo hab hm hF S,
    ← volume_inter_Ioo_eq_inter_Icc]
  have hend : 0 + (1 - 0) / (b - a) * (b - a) = 1 := by
    rw [zero_add, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  have habs : |(1 - 0) / (b - a)|⁻¹ = b - a := by
    rw [sub_zero, abs_of_pos (div_pos one_pos (sub_pos.mpr hab)), one_div, inv_inv]
  rw [hend, habs, Set.uIoo_of_lt zero_lt_one]

/-- Lemma 16 (closed interval version): for any `a < b`, `pos : Bool`, and `f : IntervalLMP`,
`orientAffineMap pos 0 1 c d ∘ f ∘ posAffineMap a b 0 1` is $\lambda$-equivalent to
`orientAffineMap pos a b c d` on `[a, b]`. -/
theorem lambdaEquivOn_orientAffineMap_comp {a b : ℝ} (hab : a < b) (c d : ℝ) (pos : Bool)
    (f : IntervalLMP) :
    LambdaEquivOn (Set.Icc a b)
      (fun x ↦ orientAffineMap pos 0 1 c d (intervalMapReal f.1 (posAffineMap a b 0 1 x)))
      (orientAffineMap pos a b c d) := by
  rw [lambdaEquivOn_iff]
  intro A hA
  let B : Set ℝ := orientAffineMap pos 0 1 c d ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (continuous_orientAffineMap pos 0 1 c d).measurable
  have hpreL :
      (fun x ↦ orientAffineMap pos 0 1 c d (intervalMapReal f.1 (posAffineMap a b 0 1 x))) ⁻¹' A =
        posAffineMap a b 0 1 ⁻¹' (intervalMapReal f.1 ⁻¹' B) := rfl
  have hpreR :
      orientAffineMap pos a b c d ⁻¹' A = posAffineMap a b 0 1 ⁻¹' B := by
    ext x
    simp only [B, mem_preimage, orientAffineMap_zero_one_comp_posAffineMap pos a b c d x]
  have hLMP : LambdaEquivOn (Set.Icc (0 : ℝ) 1) (intervalMapReal f.1) id :=
    (measurePreserving_intervalMap_iff_lambdaEquivOn f.1).mp f.2
  rw [hpreL, hpreR, volume_preimage_posAffineMap_Icc hab, volume_preimage_posAffineMap_Icc hab,
    (lambdaEquivOn_iff.mp hLMP) B hB]
  rfl

/-- Lemma 16 (half-open interval version): for `a < b`, `pos : Bool`, and `f : IntervalLMP`,
`orientAffineMap pos 0 1 c d ∘ f ∘ posAffineMap a b 0 1` is $\lambda$-equivalent to
`orientAffineMap pos a b c d` on `[a, b)`. -/
theorem lambdaEquivOn_Ico_orientAffineMap_comp {a b : ℝ} (hab : a < b) (c d : ℝ) (pos : Bool)
    (f : IntervalLMP) :
    LambdaEquivOn (Set.Ico a b)
      (fun x ↦ orientAffineMap pos 0 1 c d (intervalMapReal f.1 (posAffineMap a b 0 1 x)))
      (orientAffineMap pos a b c d) :=
  lambdaEquivOn_Ico_iff_Icc.mpr (lambdaEquivOn_orientAffineMap_comp hab c d pos f)

end AffineConjugacyLambdaEquiv

end Papers.arxiv_2104_03999
