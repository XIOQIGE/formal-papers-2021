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

public import Papers.arxiv_2110_01441.ManifoldGeneralization

import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Pushforward Distributions on Countably Rectifiable Submanifolds (Theorem 5.2)

This module formalizes the pushforward distribution theorems of Section 5
(`\label{Section Generalization}`, lines 664–693: Theorem 5.2(i)–(ii)) of Luigi Negro, *"Sample
distribution theory using Coarea Formula"* (`arXiv:2110.01441`), applying the tangential area and
coarea formulas from `ManifoldGeneralization.lean` to random vectors `X` with density `f_X`
against `μHE[m].restrict E` on a Borel countably `m`-rectifiable set `E ⊆ EuclideanSpace ℝ (Fin k)`:

1. **Injective/area dimension regime (`m ≤ n`, Theorem 5.2(i))**:
   * `manifoldImageDensityOfLe`:
     `f_Y(y) = ∑_{x ∈ E ∩ φ⁻¹(y)} f_X(x) / J_m^E φ(x)` for `y ∈ φ '' E` and `0` otherwise.
   * `manifold_distribution_hasMeasureDensity_of_le`: `P.map (φ ∘ X)` has density
     `manifoldImageDensityOfLe m E φ f_X` with respect to `μHE[m].restrict (φ '' E)`.
2. **Submersive/coarea dimension regime (`m ≥ n`, Theorem 5.2(ii))**:
   * `manifoldImageDensityOfGe`:
     `f_Y(y) = ∫_{E ∩ φ⁻¹(y)} (f_X(x) / J_n^E φ(x)) dμHE[m - n](x)` for `y ∈ φ '' E` and `0`
     otherwise.
   * `manifold_distribution_isAbsCont_of_ge`: `Y = φ ∘ X` is an absolutely continuous random
     vector with Lebesgue density `manifoldImageDensityOfGe m E φ f_X`.

## Main declarations

* `Papers.«arxiv-2110.01441».manifoldImageDensityOfLe`
* `Papers.«arxiv-2110.01441».manifold_distribution_hasMeasureDensity_of_le`
* `Papers.«arxiv-2110.01441».manifoldImageDensityOfGe`
* `Papers.«arxiv-2110.01441».manifold_distribution_isAbsCont_of_ge`
* `Papers.«arxiv-2110.01441».manifold_distribution_sphere_nonvacuity`

## Source correspondence

* `SamplingDistrTheory.tex` (Section 5
  `\label{Section Generalization}`, lines 664–693: Theorem 5.2(i)–(ii)).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_01441

/-! ### Theorem 5.2 (`\label{Section Generalization}`): Distributions on Submanifolds -/

section ManifoldDistributions

/-- Explicit pushforward density function `f_Y(y) = ∑_{x ∈ E ∩ φ⁻¹(y)} f_X(x) / J_m^E φ(x)` for
`y ∈ φ '' E` and `0` otherwise (`SamplingDistrTheory.tex`, Theorem 5.2(i)). -/
def manifoldImageDensityOfLe {k n : ℕ} (m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin k)))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if y ∈ φ '' E then
    ENNReal.toReal
      (∑' x : ↥(E ∩ φ ⁻¹' {y}), ENNReal.ofReal (f_X x / approxTangentialJacobian m φ E x))
  else 0

/-- Definitional unfolding of `manifoldImageDensityOfLe`. -/
theorem manifoldImageDensityOfLe_def {k n : ℕ} (m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin k)))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    manifoldImageDensityOfLe m E φ f_X y = by
      classical
      exact if y ∈ φ '' E then
        ENNReal.toReal
          (∑' x : ↥(E ∩ φ ⁻¹' {y}), ENNReal.ofReal (f_X x / approxTangentialJacobian m φ E x))
      else 0 := by
  rfl

/-- `manifoldImageDensityOfLe` is everywhere nonnegative. -/
theorem manifoldImageDensityOfLe_nonneg {k n : ℕ} (m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin k)))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ manifoldImageDensityOfLe m E φ f_X y := by
  dsimp only [manifoldImageDensityOfLe]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private lemma exists_isSigmaCompact_image_ae_eq {k m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ) :
    ∃ T : Set (EuclideanSpace ℝ (Fin n)),
      IsSigmaCompact T ∧ T ⊆ φ '' E ∧ μHE[m] (φ '' E \ T) = 0 := by
  obtain ⟨S, hS_sc, hS_sub, hdiff_null⟩ :=
    rectifiable_exists_isSigmaCompact_subset_ae_eq hEm hE
  refine ⟨φ '' S, hS_sc.image hφ.continuous, image_mono hS_sub, ?_⟩
  refine measure_mono_null (fun y hy ↦ by
      obtain ⟨⟨x, hxE, hxy⟩, hxS⟩ := hy
      exact ⟨x, ⟨hxE, fun h ↦ hxS ⟨x, h, hxy⟩⟩, hxy⟩)
    (locallyLipschitz_image_euclideanHausdorffMeasure_eq_zero hφ hdiff_null)

private lemma exists_measurable_nonneg_ae_eq_withDensity {k m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin k))} {E : Set (EuclideanSpace ℝ (Fin k))}
    {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : HasMeasureDensity μ (μHE[m].restrict E) f_X) :
    ∃ g_X : EuclideanSpace ℝ (Fin k) → ℝ,
      Measurable g_X ∧ (∀ x, 0 ≤ g_X x) ∧ g_X =ᵐ[μHE[m].restrict E] f_X ∧
        μ = (μHE[m].restrict E).withDensity (fun x ↦ ENNReal.ofReal (g_X x)) := by
  let g_X : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ max (hX.1.mk f_X x) 0
  have hg_meas : Measurable g_X := hX.1.measurable_mk.max measurable_const
  have hg_ae : g_X =ᵐ[μHE[m].restrict E] f_X := by
    filter_upwards [hX.1.ae_eq_mk, hX.2.1] with x hmk hnn
    dsimp [g_X]
    rw [← hmk]
    exact max_eq_left hnn
  have hμ_eq : μ = (μHE[m].restrict E).withDensity (fun x ↦ ENNReal.ofReal (g_X x)) := by
    rw [hX.2.2]
    exact withDensity_congr_ae (hg_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  exact ⟨g_X, hg_meas, fun _ ↦ le_max_right _ _, hg_ae, hμ_eq⟩

private lemma exists_measurable_null_subset_ae_eq_pair {k m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    {g₁ f₁ g₂ f₂ : EuclideanSpace ℝ (Fin k) → ℝ}
    (h1 : g₁ =ᵐ[μHE[m].restrict E] f₁) (h2 : g₂ =ᵐ[μHE[m].restrict E] f₂) :
    ∃ N₀ : Set (EuclideanSpace ℝ (Fin k)),
      MeasurableSet N₀ ∧ N₀ ⊆ E ∧ μHE[m] N₀ = 0 ∧
        ∀ x ∈ E \ N₀, g₁ x = f₁ x ∧ g₂ x = f₂ x := by
  let S₀ : Set (EuclideanSpace ℝ (Fin k)) := {x ∈ E | g₁ x ≠ f₁ x ∨ g₂ x ≠ f₂ x}
  have hS₀_null : μHE[m] S₀ = 0 := by
    have hsub : S₀ ⊆ {x ∈ E | g₁ x ≠ f₁ x} ∪ {x ∈ E | g₂ x ≠ f₂ x} := by
      rintro x ⟨hxE, h | h⟩
      · exact Or.inl ⟨hxE, h⟩
      · exact Or.inr ⟨hxE, h⟩
    have hae1 : μHE[m] {x ∈ E | g₁ x ≠ f₁ x} = 0 := by
      have hae := ae_iff.mp h1
      rwa [Measure.restrict_apply' hEm, inter_comm] at hae
    have hae2 : μHE[m] {x ∈ E | g₂ x ≠ f₂ x} = 0 := by
      have hae := ae_iff.mp h2
      rwa [Measure.restrict_apply' hEm, inter_comm] at hae
    exact measure_mono_null hsub (measure_union_null hae1 hae2)
  obtain ⟨N₀', hS₀_sub, hN₀'_meas, hN₀'_null⟩ := exists_measurable_superset_of_null hS₀_null
  refine ⟨E ∩ N₀', hEm.inter hN₀'_meas, inter_subset_left,
    measure_mono_null inter_subset_right hN₀'_null, fun x ⟨hxE, hxN₀⟩ ↦ ?_⟩
  have hxS₀ : x ∉ S₀ := fun h ↦ hxN₀ ⟨hxE, hS₀_sub h⟩
  by_contra hneg
  exact hxS₀ ⟨hxE, not_and_or.mp hneg⟩

/-- **Theorem 5.2(i) (`\label{Section Generalization}`)**: if `X : Ω → EuclideanSpace ℝ (Fin k)`
has density `f_X` with respect to `μHE[m].restrict E` on a Borel countably `m`-rectifiable set
`E` (`m ≤ n`), and `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` is locally Lipschitz
with `J_m^E φ(x) > 0` for `μHE[m]`-almost every `x ∈ E`, then `P.map (φ ∘ X)` has density
`manifoldImageDensityOfLe m E φ f_X` with respect to `μHE[m].restrict (φ '' E)`. -/
theorem manifold_distribution_hasMeasureDensity_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m n : ℕ} (hmn : m ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hXm : AEMeasurable X P) (hX : HasMeasureDensity (P.map X) (μHE[m].restrict E) f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂(μHE[m].restrict E), 0 < approxTangentialJacobian m φ E x) :
    HasMeasureDensity (P.map (φ ∘ X)) (μHE[m].restrict (φ '' E))
      (manifoldImageDensityOfLe m E φ f_X) := by
  let μ := P.map X
  have hfin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P X
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.continuous.aemeasurable hXm]
  obtain ⟨g_X, hg_meas, _, hg_ae, hμ_eq⟩ :=
    exists_measurable_nonneg_ae_eq_withDensity (μ := μ) hX
  have hae_J_aem := aemeasurable_approxTangentialJacobian_restrict hEm hE hφ
  let Jm : EuclideanSpace ℝ (Fin k) → ℝ := hae_J_aem.mk _
  have hJm_meas : Measurable Jm := hae_J_aem.measurable_mk
  have hJm_ae : Jm =ᵐ[μHE[m].restrict E] approxTangentialJacobian m φ E := hae_J_aem.ae_eq_mk.symm
  let u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g_X x / Jm x)
  have hu_meas : Measurable u := ENNReal.measurable_ofReal.comp (hg_meas.div hJm_meas)
  let H : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), u x
  have hH_aem : AEMeasurable H μHE[m] := aemeasurable_rectifiable_fiber_tsum hEm hE hφ hu_meas
  obtain ⟨T, hT_sc, hT_sub, hT_null⟩ := exists_isSigmaCompact_image_ae_eq hEm hE hφ
  have hTm : MeasurableSet T := by
    obtain ⟨K, hKc, rfl⟩ := hT_sc
    exact MeasurableSet.iUnion fun j ↦ (hKc j).measurableSet
  have hrestrict_eq : μHE[m].restrict (φ '' E) = μHE[m].restrict T :=
    Measure.restrict_congr_set (ae_eq_set.mpr
      ⟨hT_null, by rw [sdiff_eq_empty.mpr hT_sub, measure_empty]⟩)
  have hmap_eq : Measure.map φ μ = (μHE[m].restrict (φ '' E)).withDensity H := by
    rw [hrestrict_eq]
    ext A hA
    rw [Measure.map_apply hφ.continuous.measurable hA, withDensity_apply _ hA, hμ_eq,
      withDensity_apply _ (hA.preimage hφ.continuous.measurable),
      ← lintegral_indicator (hA.preimage hφ.continuous.measurable)]
    have hlhs_congr :
        (∫⁻ x in E, (φ ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (g_X x)) x ∂μHE[m]) =
          ∫⁻ x in E, ENNReal.ofReal (approxTangentialJacobian m φ E x) *
            ((φ ⁻¹' A).indicator u x) ∂μHE[m] := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrank, hJm_ae] with x hxJ hJeq
      by_cases hxA : x ∈ φ ⁻¹' A
      · rw [indicator_of_mem hxA, indicator_of_mem hxA]
        dsimp only [u]
        rw [hJeq, ← ENNReal.ofReal_mul (approxTangentialJacobian_nonneg m φ E x),
          mul_div_cancel₀ _ hxJ.ne']
      · simp [hxA]
    rw [hlhs_congr,
      rectifiable_areaFormula_lintegral hmn hEm hE hφ
        (hu_meas.indicator (hA.preimage hφ.continuous.measurable)),
      ← lintegral_indicator hA, ← lintegral_indicator hTm]
    refine lintegral_congr_ae ?_
    have hT_ae : ∀ᵐ y ∂μHE[m], y ∉ φ '' E \ T := by
      rw [ae_iff]; convert hT_null using 2; ext y; simp; tauto
    filter_upwards [hT_ae] with y hy_not_diff
    by_cases hyT : y ∈ T
    · rw [indicator_of_mem hyT]
      by_cases hyA : y ∈ A
      · rw [indicator_of_mem hyA]
        refine tsum_congr fun x ↦ indicator_of_mem ?_ u
        change φ x.1 ∈ A; rw [show φ x.1 = y from x.2.2]; exact hyA
      · rw [indicator_of_notMem hyA]
        have hall0 : ∀ x : ↥(E ∩ φ ⁻¹' {y}), (φ ⁻¹' A).indicator u x.1 = 0 := fun x ↦
          indicator_of_notMem
            (show (x : EuclideanSpace ℝ (Fin k)) ∉ φ ⁻¹' A from fun hxA ↦ by
              change φ x.1 ∈ A at hxA
              rw [show φ x.1 = y from x.2.2] at hxA
              exact hyA hxA)
            u
        simp [hall0]
    · rw [indicator_of_notMem hyT]
      have hyE : y ∉ φ '' E := fun hyE ↦ hy_not_diff ⟨hyE, hyT⟩
      have hemp : IsEmpty ↥(E ∩ φ ⁻¹' {y}) := ⟨fun x ↦ hyE ⟨x.1, x.2.1, x.2.2⟩⟩
      rw [tsum_empty]
  have hH_lt_top : ∀ᵐ y ∂(μHE[m].restrict (φ '' E)), H y < ⊤ := by
    refine ae_lt_top' hH_aem.restrict ?_
    have huniv := congrArg (· univ) hmap_eq
    rw [Measure.map_apply hφ.continuous.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    rw [← huniv]
    exact measure_ne_top μ univ
  obtain ⟨N₀, hN₀_meas, hN₀_sub, hN₀_null, hN₀_prop⟩ :=
    exists_measurable_null_subset_ae_eq_pair hEm hg_ae hJm_ae
  have hfib_N₀ : ∀ᵐ y ∂μHE[m], N₀ ∩ φ ⁻¹' {y} = ∅ := by
    have hlf_N₀ : IsLocallyFiniteMeasure (μHE[m].restrict N₀) := by
      rw [← inter_eq_right.mpr hN₀_sub, inter_comm, ← Measure.restrict_restrict hN₀_meas]
      infer_instance
    have harea0 := @rectifiable_areaFormula_measure k m n hmn N₀ hN₀_meas
      (hE.mono hN₀_sub) hlf_N₀ φ hφ
    have hlhs0 : (∫⁻ x in N₀, ENNReal.ofReal (approxTangentialJacobian m φ N₀ x) ∂μHE[m]) = 0 :=
      setLIntegral_measure_zero N₀ _ hN₀_null
    rw [hlhs0] at harea0
    let F₀ : Set (EuclideanSpace ℝ (Fin n)) := {y | 1 ≤ μHE[0] (N₀ ∩ φ ⁻¹' {y})}
    have hsub : {y | N₀ ∩ φ ⁻¹' {y} ≠ ∅} ⊆ F₀ := by
      intro y hy
      rw [mem_ofPred_eq] at hy
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hy
      rw [mem_ofPred_eq, euclideanHausdorffMeasure_zero_eq_count]
      calc (1 : ℝ≥0∞) = Measure.count ({x} : Set (EuclideanSpace ℝ (Fin k))) :=
            (Measure.count_singleton x).symm
        _ ≤ Measure.count (N₀ ∩ φ ⁻¹' {y}) := measure_mono (singleton_subset_iff.mpr hx)
    have hnull1 : μHE[m] F₀ = 0 := by
      have hae_fib0 : AEMeasurable (fun y ↦ μHE[0] (N₀ ∩ φ ⁻¹' {y})) μHE[m] := by
        refine (aemeasurable_rectifiable_fiber_tsum hN₀_meas
          (hE.mono hN₀_sub) hφ measurable_one).congr
          (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [euclideanHausdorffMeasure_zero_eq_count,
          Measure.count_apply
            (hN₀_meas.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)),
          ← ENat.card_coe_set_eq, ← Measure.count_univ, ← lintegral_one, lintegral_count]
        simp only [Pi.one_apply]
      have hmarkov := mul_meas_ge_le_lintegral₀ hae_fib0 1
      rw [one_mul, ← harea0] at hmarkov
      exact nonpos_iff_eq_zero.mp hmarkov
    rw [ae_iff]
    exact measure_mono_null hsub hnull1
  have hH_ae_eq :
      (fun y ↦ ENNReal.ofReal (manifoldImageDensityOfLe m E φ f_X y)) =ᵐ[μHE[m].restrict (φ '' E)]
        H := by
    filter_upwards [hH_lt_top, ae_restrict_of_ae hfib_N₀] with y hy_top hy_N₀
    by_cases hyE : y ∈ φ '' E
    · have htsum_eq :
          (∑' x : ↥(E ∩ φ ⁻¹' {y}),
            ENNReal.ofReal (f_X x / approxTangentialJacobian m φ E x)) = H y := by
        refine tsum_congr fun x ↦ ?_
        have hx_not_N₀ : x.1 ∉ N₀ := fun hxN₀ ↦ by
          have : x.1 ∈ N₀ ∩ φ ⁻¹' {y} := ⟨hxN₀, x.2.2⟩
          rw [hy_N₀] at this
          exact this
        have hprops := hN₀_prop x.1 ⟨x.2.1, hx_not_N₀⟩
        dsimp only [u]
        rw [hprops.1, hprops.2]
      dsimp only [manifoldImageDensityOfLe]; split_ifs
      rw [htsum_eq, ENNReal.ofReal_toReal hy_top.ne]
    · have hemp : IsEmpty ↥(E ∩ φ ⁻¹' {y}) := ⟨fun x ↦ hyE ⟨x.1, x.2.1, x.2.2⟩⟩
      dsimp only [manifoldImageDensityOfLe, H]; split_ifs
      rw [tsum_empty, ENNReal.ofReal_zero]
  refine ⟨?_, Filter.Eventually.of_forall (manifoldImageDensityOfLe_nonneg m E φ f_X), ?_⟩
  · exact (ENNReal.measurable_toReal.aemeasurable.comp_aemeasurable hH_aem.restrict).congr
      (hH_ae_eq.mono fun y hy ↦ by
        have h1 := congrArg ENNReal.toReal hy
        simpa [ENNReal.toReal_ofReal (manifoldImageDensityOfLe_nonneg m E φ f_X y)] using h1.symm)
  · rw [hmap_eq]
    exact withDensity_congr_ae hH_ae_eq.symm

/-- Explicit pushforward density function
`f_Y(y) = ∫_{E ∩ φ⁻¹(y)} (f_X(x) / J_n^E φ(x)) dμHE[m - n](x)` for `y ∈ φ '' E` and `0` otherwise
(`SamplingDistrTheory.tex`, Theorem 5.2(ii)). -/
def manifoldImageDensityOfGe {k n : ℕ} (m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin k)))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if y ∈ φ '' E then
    ∫ x in E ∩ φ ⁻¹' {y}, f_X x / approxTangentialCojacobian m φ E x ∂μHE[m - n]
  else 0

/-- Definitional unfolding of `manifoldImageDensityOfGe`. -/
theorem manifoldImageDensityOfGe_def {k n : ℕ} (m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin k)))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    manifoldImageDensityOfGe m E φ f_X y = by
      classical
      exact if y ∈ φ '' E then
        ∫ x in E ∩ φ ⁻¹' {y}, f_X x / approxTangentialCojacobian m φ E x ∂μHE[m - n]
      else 0 := by
  rfl

/-- `manifoldImageDensityOfGe` vanishes outside `φ '' E`. -/
theorem manifoldImageDensityOfGe_eq_zero_of_notMem_image {k n : ℕ} (m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin k)))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ φ '' E) :
    manifoldImageDensityOfGe m E φ f_X y = 0 := by
  dsimp only [manifoldImageDensityOfGe]
  split_ifs
  rfl

/-- **Theorem 5.2(ii) (`\label{Section Generalization}`)**: if `X : Ω → EuclideanSpace ℝ (Fin k)`
has density `f_X` with respect to `μHE[m].restrict E` on a Borel countably `m`-rectifiable set
`E` (`m ≥ n`), and `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` is locally Lipschitz
with `J_n^E φ(x) > 0` for `μHE[m]`-almost every `x ∈ E`, then `Y = φ ∘ X` is an absolutely
continuous random vector with Lebesgue density `manifoldImageDensityOfGe m E φ f_X`. -/
theorem manifold_distribution_isAbsCont_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m n : ℕ} (hnm : n ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hXm : AEMeasurable X P) (hX : HasMeasureDensity (P.map X) (μHE[m].restrict E) f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂(μHE[m].restrict E), 0 < approxTangentialCojacobian m φ E x) :
    IsAbsContRandomVec (φ ∘ X) P (manifoldImageDensityOfGe m E φ f_X) := by
  let μ := P.map X
  have hfin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P X
  refine ⟨hφ.continuous.aemeasurable.comp_aemeasurable hXm, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.continuous.aemeasurable hXm]
  obtain ⟨g_X, hg_meas, hg_nn, hg_ae, hμ_eq⟩ :=
    exists_measurable_nonneg_ae_eq_withDensity (μ := μ) hX
  have hae_Jc_aem := aemeasurable_approxTangentialCojacobian_restrict hEm hE hφ
  let Jcm : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ max (hae_Jc_aem.mk _ x) 0
  have hJcm_meas : Measurable Jcm := hae_Jc_aem.measurable_mk.max measurable_const
  have hJcm_ae : Jcm =ᵐ[μHE[m].restrict E] approxTangentialCojacobian m φ E := by
    filter_upwards [hae_Jc_aem.ae_eq_mk] with x hmk
    dsimp [Jcm]; rw [← hmk]
    exact max_eq_left (approxTangentialCojacobian_nonneg m φ E x)
  let u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g_X x / Jcm x)
  have hu_meas : Measurable u := ENNReal.measurable_ofReal.comp (hg_meas.div hJcm_meas)
  let H : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun y ↦ ∫⁻ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]
  have hH_aem : AEMeasurable H volume :=
    aemeasurable_rectifiable_fiber_setLIntegral hnm hEm hE hφ hu_meas
  have hmap_eq : Measure.map φ μ = volume.withDensity H := by
    ext A hA
    rw [Measure.map_apply hφ.continuous.measurable hA, withDensity_apply _ hA, hμ_eq,
      withDensity_apply _ (hA.preimage hφ.continuous.measurable),
      ← lintegral_indicator (hA.preimage hφ.continuous.measurable)]
    have hlhs_congr :
        (∫⁻ x in E, (φ ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (g_X x)) x ∂μHE[m]) =
          ∫⁻ x in E, ENNReal.ofReal (approxTangentialCojacobian m φ E x) *
            ((φ ⁻¹' A).indicator u x) ∂μHE[m] := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrank, hJcm_ae] with x hxJ hJeq
      by_cases hxA : x ∈ φ ⁻¹' A
      · rw [indicator_of_mem hxA, indicator_of_mem hxA]
        dsimp only [u]
        rw [hJeq, ← ENNReal.ofReal_mul (approxTangentialCojacobian_nonneg m φ E x),
          mul_div_cancel₀ _ hxJ.ne']
      · simp [hxA]
    rw [hlhs_congr,
      rectifiable_coareaFormula_lintegral hnm hEm hE hφ
        (hu_meas.indicator (hA.preimage hφ.continuous.measurable)),
      ← lintegral_indicator hA]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      refine setLIntegral_congr_fun
        (hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)) fun x hx ↦ ?_
      exact indicator_of_mem
        (show x ∈ φ ⁻¹' A from by change φ x ∈ A; rw [show φ x = y from hx.2]; exact hy) u
    · rw [indicator_of_notMem hy]
      refine setLIntegral_eq_zero
        (hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)) ?_
      intro x hx
      exact indicator_of_notMem
        (show x ∉ φ ⁻¹' A from fun hxA ↦ by
          change φ x ∈ A at hxA
          rw [show φ x = y from hx.2] at hxA
          exact hy hxA)
        u
  have hH_lt_top : ∀ᵐ y ∂volume, H y < ⊤ := by
    refine ae_lt_top' hH_aem ?_
    have huniv := congrArg (· univ) hmap_eq
    rw [Measure.map_apply hφ.continuous.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    rw [← huniv]
    exact measure_ne_top μ univ
  obtain ⟨N₀, hN₀_meas, hN₀_sub, hN₀_null, hN₀_prop⟩ :=
    exists_measurable_null_subset_ae_eq_pair hEm hg_ae hJcm_ae
  have hfib_N₀ : ∀ᵐ y ∂volume, μHE[m - n] (N₀ ∩ φ ⁻¹' {y}) = 0 := by
    have hlf_N₀ : IsLocallyFiniteMeasure (μHE[m].restrict N₀) := by
      rw [← inter_eq_right.mpr hN₀_sub, inter_comm, ← Measure.restrict_restrict hN₀_meas]
      infer_instance
    have hco0 := @rectifiable_coareaFormula_measure k m n hnm N₀ hN₀_meas
      (hE.mono hN₀_sub) hlf_N₀ φ hφ
    have hlhs0 :
        (∫⁻ x in N₀, ENNReal.ofReal (approxTangentialCojacobian m φ N₀ x) ∂μHE[m]) = 0 :=
      setLIntegral_measure_zero N₀ _ hN₀_null
    rw [hlhs0] at hco0
    have hae_fib0 : AEMeasurable (fun y ↦ μHE[m - n] (N₀ ∩ φ ⁻¹' {y})) volume := by
      refine (aemeasurable_rectifiable_fiber_setLIntegral hnm hN₀_meas
        (hE.mono hN₀_sub) hφ measurable_one).congr
        (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.one_apply, setLIntegral_one]
    exact (lintegral_eq_zero_iff' hae_fib0).mp hco0.symm
  have hdens_ae : manifoldImageDensityOfGe m E φ f_X =ᵐ[volume] fun y ↦ (H y).toReal := by
    filter_upwards [hH_lt_top, hfib_N₀] with y hy_top hy_N₀
    by_cases hyE : y ∈ φ '' E
    · have hae_fib : (fun x ↦ g_X x / Jcm x) =ᵐ[μHE[m - n].restrict (E ∩ φ ⁻¹' {y})]
          fun x ↦ f_X x / approxTangentialCojacobian m φ E x := by
        rw [Filter.EventuallyEq, ae_iff,
          Measure.restrict_apply'
            (hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable))]
        refine measure_mono_null (fun x hx ↦ ?_) hy_N₀
        refine ⟨?_, hx.2.2⟩
        by_contra hxN₀
        have hprops := hN₀_prop x ⟨hx.2.1, hxN₀⟩
        exact hx.1 (by simp [hprops.1, hprops.2])
      have hnn_fib : 0 ≤ᵐ[μHE[m - n].restrict (E ∩ φ ⁻¹' {y})]
          fun x ↦ f_X x / approxTangentialCojacobian m φ E x := by
        filter_upwards [hae_fib] with x hx
        rw [← hx]
        exact div_nonneg (hg_nn x) (le_max_right _ _)
      have haesm_fib : AEStronglyMeasurable
          (fun x ↦ f_X x / approxTangentialCojacobian m φ E x)
          (μHE[m - n].restrict (E ∩ φ ⁻¹' {y})) :=
        (hg_meas.div hJcm_meas).aestronglyMeasurable.congr hae_fib
      have hint_eq :
          (∫ x in E ∩ φ ⁻¹' {y}, f_X x / approxTangentialCojacobian m φ E x ∂μHE[m - n]) =
            (H y).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae hnn_fib haesm_fib]
        congr 1
        refine lintegral_congr_ae (hae_fib.symm.mono fun x hx ↦ ?_)
        have hx' : f_X x / approxTangentialCojacobian m φ E x = g_X x / Jcm x := hx
        dsimp only [u]; rw [hx']
      dsimp only [manifoldImageDensityOfGe]; split_ifs; exact hint_eq
    · have hemp : E ∩ φ ⁻¹' {y} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
          iff_false]
        rintro ⟨hxE, hxy⟩; exact hyE ⟨x, hxE, hxy⟩
      dsimp only [manifoldImageDensityOfGe, H]; split_ifs
      rw [hemp, setLIntegral_measure_zero _ _ (by simp), ENNReal.toReal_zero]
  have hH_ae_eq : (fun y ↦ ENNReal.ofReal (manifoldImageDensityOfGe m E φ f_X y)) =ᵐ[volume] H := by
    filter_upwards [hdens_ae, hH_lt_top] with y hy hy_top
    rw [hy, ENNReal.ofReal_toReal hy_top.ne]
  refine ⟨(ENNReal.measurable_toReal.aemeasurable.comp_aemeasurable hH_aem).congr hdens_ae.symm,
    ?_, hmap_eq.trans (withDensity_congr_ae hH_ae_eq.symm)⟩
  filter_upwards [hdens_ae] with y hy; rw [hy]; exact ENNReal.toReal_nonneg

/-- Curved-manifold non-vacuity of `manifold_distribution_hasMeasureDensity_of_le`: the uniform
probability measure `P = (1 / (2π)) • μHE[1].restrict S¹` on the unit circle
`S¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` pushed forward by `id` satisfies
`IsProbabilityMeasure P`, `IsFiniteMeasure (μHE[1].restrict S¹)`, the pushforward density
formula `HasMeasureDensity`, and `μHE[1].restrict S¹`-a.e. equality with `1 / (2π)`. -/
theorem manifold_distribution_sphere_nonvacuity :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (ENNReal.ofReal (1 / (2 * Real.pi))) • (μHE[1].restrict E)
    let f_X : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / (2 * Real.pi)
    IsProbabilityMeasure P ∧
      IsFiniteMeasure (μHE[1].restrict E) ∧
      HasMeasureDensity (P.map (id ∘ id)) (μHE[1].restrict (id '' E))
        (manifoldImageDensityOfLe 1 E id f_X) ∧
      (manifoldImageDensityOfLe 1 E id f_X =ᵐ[μHE[1].restrict E] f_X) := by
  dsimp only
  set E : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  set P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (ENNReal.ofReal (1 / (2 * Real.pi))) • (μHE[1].restrict E)
  set f_X : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / (2 * Real.pi)
  have hEm : MeasurableSet E := Metric.isClosed_sphere.measurableSet
  have hE_meas : μHE[1] E = ENNReal.ofReal (2 * Real.pi) := by
    have hs := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal
      (E := EuclideanSpace ℝ (Fin 2))
    simp only [finrank_euclideanSpace_fin] at hs
    norm_num [Real.Gamma_one] at hs
    rw [hs, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  have hE_fin : IsFiniteMeasure (μHE[1].restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ, hE_meas]; exact ENNReal.ofReal_lt_top⟩
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hE_meas,
      ← ENNReal.ofReal_mul (by positivity)]
    have hpi : 1 / (2 * Real.pi) * (2 * Real.pi) = 1 :=
      one_div_mul_cancel (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    rw [hpi, ENNReal.ofReal_one]
  let γ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![Real.cos (t.ofLp 0), Real.sin (t.ofLp 0)]
  have hγ_lip : LipschitzWith 2 γ := by
    refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hcos : |Real.cos (t.ofLp 0) - Real.cos (s.ofLp 0)| ≤ |t.ofLp 0 - s.ofLp 0| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (t.ofLp 0) (s.ofLp 0)
    have hsin : |Real.sin (t.ofLp 0) - Real.sin (s.ofLp 0)| ≤ |t.ofLp 0 - s.ofLp 0| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (t.ofLp 0) (s.ofLp 0)
    have ht : |t.ofLp 0 - s.ofLp 0| = ‖t - s‖ := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [γ, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have h1 : (Real.cos (t.ofLp 0) - Real.cos (s.ofLp 0)) ^ 2 ≤ ‖t - s‖ ^ 2 := by
      rw [← sq_abs (Real.cos _ - Real.cos _), ← ht]
      exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
    have h2 : (Real.sin (t.ofLp 0) - Real.sin (s.ofLp 0)) ^ 2 ≤ ‖t - s‖ ^ 2 := by
      rw [← sq_abs (Real.sin _ - Real.sin _), ← ht]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have hcoe : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
    rw [hcoe]
    nlinarith
  have hE_sub : E ⊆ γ '' univ := by
    intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    let z : ℂ := ⟨x.ofLp 0, x.ofLp 1⟩
    have hz_norm_sq : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      have hx2 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hx2
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hx2
      simpa [Complex.normSq_apply, sq, z] using hx2
    have hz_norm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
    refine ⟨WithLp.toLp 2 ![z.arg], mem_univ _, ?_⟩
    ext i
    fin_cases i
    · simpa [γ, z, hz_norm] using Complex.cos_arg hz_ne
    · simpa [γ, z, hz_norm] using Complex.sin_arg z
  have hE_rect : TauCeti.CountablyRectifiable 1 E :=
    (TauCeti.CountablyRectifiable.of_lipschitzOnWith
      (hγ_lip.lipschitzOnWith (s := univ))).mono hE_sub
  have hX : HasMeasureDensity (P.map id) (μHE[1].restrict E) f_X := by
    refine ⟨aemeasurable_const, Filter.Eventually.of_forall fun _ ↦ by positivity, ?_⟩
    dsimp only [P, f_X]
    rw [Measure.map_id, withDensity_const]
  have hrank_ae : ∀ᵐ x ∂μHE[1], x ∈ E → approxTangentialJacobian 1 id E x = 1 :=
    MeasureTheory.ae_approxTangentialJacobian_eq_one_of_dist_eq hEm hE_rect
      (f := id) fun _ _ _ _ ↦ rfl
  have hrank : ∀ᵐ x ∂(μHE[1].restrict E), 0 < approxTangentialJacobian 1 id E x := by
    filter_upwards [(ae_restrict_iff' hEm).mpr hrank_ae] with x hx
    rw [hx]
    exact zero_lt_one
  have hdens :
      HasMeasureDensity (P.map (id ∘ id)) (μHE[1].restrict (id '' E))
        (manifoldImageDensityOfLe 1 E id f_X) :=
    manifold_distribution_hasMeasureDensity_of_le (by norm_num : 1 ≤ 2) hEm hE_rect
      aemeasurable_id hX LipschitzWith.id.locallyLipschitz hrank
  have hae : manifoldImageDensityOfLe 1 E id f_X =ᵐ[μHE[1].restrict E] f_X := by
    have hdens' : HasMeasureDensity (P.map id) (μHE[1].restrict E)
        (manifoldImageDensityOfLe 1 E id f_X) := by
      simpa only [comp_id, image_id] using hdens
    exact hdens'.ae_eq hX
  exact ⟨hP_prob, hE_fin, hdens, hae⟩

end ManifoldDistributions

end Papers.arxiv_2110_01441
