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

public import PaperLib.Geometry.MeasureTheory.TangentialCalculus
public import Mathlib.Topology.Compactness.SigmaCompact
public import Papers.arxiv_2110_01441.SampleDistribution

import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Rademacher
import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Function.Coarea.Measurability
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Tangential Area and Coarea Formulas on Countably Rectifiable Submanifolds

This module formalizes Section 5 (`\label{Section Generalization}`, lines 638–662: Theorem 5.1) of
Luigi Negro, *"Sample distribution theory using Coarea Formula"* (`arXiv:2110.01441`), extending the
area and coarea formulas from ambient Euclidean spaces `EuclideanSpace ℝ (Fin k)` to
`m`-dimensional submanifolds and countably `m`-rectifiable subsets `E ⊆ EuclideanSpace ℝ (Fin k)`
(the pushforward distribution theorems of Theorem 5.2 follow in `ManifoldDistributions.lean`):

1. **Countably `m`-rectifiable submanifold carriers**:
   * `countablyRectifiable_of_locallyLipschitz_cover` shows that any subset `E` covered up to
     `μHE[m]`-measure zero by countably many locally Lipschitz parametrizations from
     `EuclideanSpace ℝ (Fin m)` satisfies `TauCeti.CountablyRectifiable m E`.
   * `sigmaFinite_euclideanHausdorffMeasure_restrict_rectifiable` establishes `σ`-finiteness of
     `μHE[m].restrict E` whenever `μHE[m].restrict E` is locally finite.
   * `aemeasurable_approxTangentialJacobian_restrict`,
     `aemeasurable_approxTangentialCojacobian_restrict`, `aemeasurable_rectifiable_fiber_tsum`, and
     `aemeasurable_rectifiable_fiber_setLIntegral` establish global measurability of the tangential
     Jacobians and fiber integrals under locally Lipschitz maps.
2. **Rectifiable / submanifold area and coarea formulas (`SamplingDistrTheory.tex`, Theorem 5.1)**:
   * `rectifiable_areaFormula_lintegral`, `rectifiable_areaFormula_measure`, and
     `rectifiable_areaFormula_integral` prove the weighted `ℝ≥0∞`, unweighted, and Bochner `L¹`
     tangential area formulas for `m ≤ n` using `approxTangentialJacobian m φ E`.
   * `rectifiable_coareaFormula_lintegral`, `rectifiable_coareaFormula_measure`, and
     `rectifiable_coareaFormula_integral` prove the weighted `ℝ≥0∞`, unweighted, and Bochner `L¹`
     tangential coarea formulas for `m ≥ n` using `approxTangentialCojacobian m φ E`.

## Main declarations

* `Papers.arxiv_2110_01441.countablyRectifiable_of_locallyLipschitz_cover`
* `Papers.arxiv_2110_01441.sigmaFinite_euclideanHausdorffMeasure_restrict_rectifiable`
* `Papers.arxiv_2110_01441.rectifiable_areaFormula_lintegral`
* `Papers.arxiv_2110_01441.rectifiable_areaFormula_measure`
* `Papers.arxiv_2110_01441.rectifiable_areaFormula_integral`
* `Papers.arxiv_2110_01441.rectifiable_coareaFormula_lintegral`
* `Papers.arxiv_2110_01441.rectifiable_coareaFormula_measure`
* `Papers.arxiv_2110_01441.rectifiable_coareaFormula_integral`

## Source correspondence

* `SamplingDistrTheory.tex` (Section 5
  `\label{Section Generalization}`, lines 638–662: Theorem 5.1).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_01441

/-! ### 1. Submanifold Chart Covers and `σ`-Finiteness -/

section RectifiableSubmanifolds

/-- Any subset `E ⊆ EuclideanSpace ℝ (Fin k)` covered up to `μHE[m]`-measure zero by countably many
locally Lipschitz parametrizations `ψ_i : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)` on
parameter domains `U_i` is countably `m`-rectifiable (`SamplingDistrTheory.tex`, line 644). -/
theorem countablyRectifiable_of_locallyLipschitz_cover {k m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {ι : Type*} [Countable ι]
    {U : ι → Set (EuclideanSpace ℝ (Fin m))}
    {ψ : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    (hψ : ∀ i, LocallyLipschitz (ψ i))
    (hcov : μHE[m] (E \ ⋃ i, ψ i '' U i) = 0) :
    TauCeti.CountablyRectifiable m E := by
  have hpiece (i : ι) : TauCeti.CountablyRectifiable m (ψ i '' U i) := by
    let B : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun N ↦ Metric.closedBall 0 (N + 1 : ℝ)
    have hsub : ψ i '' U i ⊆ ⋃ N : ℕ, ψ i '' (U i ∩ B N) := by
      rintro _ ⟨u, huU, rfl⟩
      obtain ⟨N, hN⟩ := exists_nat_gt ‖u‖
      refine mem_iUnion.mpr ⟨N, u, ⟨huU, ?_⟩, rfl⟩
      simp only [B, Metric.mem_closedBall, dist_zero_right]
      exact hN.le.trans (by linarith)
    refine (TauCeti.CountablyRectifiable.iUnion fun N : ℕ ↦ ?_).mono hsub
    obtain ⟨K, χ, hLip, hEqOn, -⟩ := exists_lipschitzWith_eqOn_closedBall (hψ i) (N + 1 : ℝ)
    have himg : ψ i '' (U i ∩ B N) = χ '' (U i ∩ B N) :=
      (hEqOn.mono inter_subset_right).symm.image_eq
    rw [himg]
    exact TauCeti.CountablyRectifiable.of_lipschitzOnWith hLip.lipschitzOnWith
  exact (TauCeti.CountablyRectifiable.iUnion hpiece).mono_ae (ae_subset.mpr hcov)

/-- Every Borel subset `E ⊆ EuclideanSpace ℝ (Fin k)` whose restricted `m`-dimensional Hausdorff
measure `μHE[m].restrict E` is locally finite has `σ`-finite `μHE[m].restrict E` measure
(`SamplingDistrTheory.tex`, line 664). -/
theorem sigmaFinite_euclideanHausdorffMeasure_restrict_rectifiable {k m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    [IsLocallyFiniteMeasure (μHE[m].restrict E)] :
    SigmaFinite (μHE[m].restrict E) := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun N ↦ Metric.ball 0 (N + 1 : ℝ)
  refine ⟨⟨S, fun _ ↦ mem_univ _, fun N ↦ measure_ball_lt_top, ?_⟩⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true, S, Metric.mem_ball]
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  exact ⟨N, by simpa [dist_zero_right] using hN.trans (lt_add_one _)⟩

/-- A locally Lipschitz map sends `μHE[m]`-null sets to `μHE[m]`-null sets. -/
theorem locallyLipschitz_image_euclideanHausdorffMeasure_eq_zero {k m n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : μHE[m] A = 0) :
    μHE[m] (φ '' A) = 0 := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun N ↦ Metric.closedBall 0 (N + 1 : ℝ)
  choose K ψ hLip hEqOn _ using fun N : ℕ ↦ exists_lipschitzWith_eqOn_closedBall hφ (N + 1 : ℝ)
  have hsub : φ '' A ⊆ ⋃ N : ℕ, ψ N '' (A ∩ B N) := by
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hxB : x ∈ B N := by
      simp only [B, Metric.mem_closedBall, dist_zero_right]
      exact hN.le.trans (by linarith)
    exact mem_iUnion.mpr ⟨N, x, ⟨hxA, hxB⟩, hEqOn N hxB⟩
  refine measure_mono_null hsub (measure_iUnion_null fun N ↦ nonpos_iff_eq_zero.mp ?_)
  have hle := ((hLip N).lipschitzOnWith (s := A ∩ B N)).euclideanHausdorffMeasure_image_le m
  have hnull_piece : μHE[m] (A ∩ B N) = 0 := measure_mono_null inter_subset_left hA
  rwa [hnull_piece, mul_zero] at hle

/-- Any Borel countably `m`-rectifiable set contains a `σ`-compact subset of full `μHE[m]`
measure. -/
theorem rectifiable_exists_isSigmaCompact_subset_ae_eq {k m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) :
    ∃ S : Set (EuclideanSpace ℝ (Fin k)), IsSigmaCompact S ∧ S ⊆ E ∧ μHE[m] (E \ S) = 0 := by
  obtain ⟨G, χ, hGm, hLip_ex, _, _, hGM, _, _, hcov⟩ :=
    hE.exists_disjoint_nearIsometric_cover hEm.nullMeasurableSet
      (ε := 1 / 2) (by norm_num) (by norm_num)
  choose Kχ hLipχ using hLip_ex
  choose U hUG hU_sc hU_ae using fun j : ℕ ↦
    ((hGm j).nullMeasurableSet : NullMeasurableSet (G j) volume).exists_isSigmaCompact_subset_ae_eq
  let S : Set (EuclideanSpace ℝ (Fin k)) := ⋃ j : ℕ, χ j '' U j
  have hS_sc : IsSigmaCompact S := isSigmaCompact_iUnion (fun j ↦ χ j '' U j) fun j ↦
    (hU_sc j).image (hLipχ j).continuous
  have hS_sub : S ⊆ E := iUnion_subset fun j ↦ (image_mono (hUG j)).trans (hGM j)
  have hdiff_null : μHE[m] (E \ S) = 0 := by
    have hsub1 : E \ S ⊆ (E \ ⋃ j, χ j '' G j) ∪ ⋃ j : ℕ, χ j '' (G j \ U j) := by
      intro x ⟨hxE, hxS⟩
      by_cases hxG : x ∈ ⋃ j, χ j '' G j
      · obtain ⟨j, u₀, hu₀G, rfl⟩ := mem_iUnion.mp hxG
        refine Or.inr (mem_iUnion.mpr ⟨j, u₀, ⟨hu₀G, fun hu₀U ↦ hxS ?_⟩, rfl⟩)
        exact mem_iUnion.mpr ⟨j, u₀, hu₀U, rfl⟩
      · exact Or.inl ⟨hxE, hxG⟩
    refine measure_mono_null hsub1 (measure_union_null hcov (measure_iUnion_null fun j ↦ ?_))
    refine nonpos_iff_eq_zero.mp ?_
    have hle := ((hLipχ j).lipschitzOnWith (s := G j \ U j)).euclideanHausdorffMeasure_image_le m
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, (ae_eq_set.mp (hU_ae j)).2,
      mul_zero] at hle
  exact ⟨S, hS_sc, hS_sub, hdiff_null⟩

end RectifiableSubmanifolds

/-! ### 2. Theorem 5.1 (`\label{Section Generalization}`): Tangential Area & Coarea Formulas -/

section TangentialAreaCoarea

private def ballNat (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball 0 (N + 1 : ℝ)

private lemma ballNat_measurableSet (d N : ℕ) : MeasurableSet (ballNat d N) :=
  Metric.isOpen_ball.measurableSet

private lemma ballNat_monotone (d : ℕ) : Monotone (ballNat d) := fun i j hij x hx ↦ by
  simp only [ballNat, Metric.mem_ball] at hx ⊢
  have : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
  exact hx.trans_le this

private lemma ballNat_iUnion_eq_univ (d : ℕ) : (⋃ N : ℕ, ballNat d N) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true, ballNat, Metric.mem_ball]
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  exact ⟨N, by simpa [dist_zero_right] using hN.trans (lt_add_one _)⟩

private lemma locallyLipschitzOn_inter_ballNat {k n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    (N : ℕ) :
    ∃ K : ℝ≥0, LipschitzOnWith K φ (E ∩ ballNat k N) := by
  obtain ⟨K, ψ, hLip, hEqOn, -⟩ := exists_lipschitzWith_eqOn_closedBall hφ (N + 1 : ℝ)
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  rw [← hEqOn (Metric.ball_subset_closedBall hx.2),
    ← hEqOn (Metric.ball_subset_closedBall hy.2)]
  exact hLip.lipschitzOnWith hx hy

private lemma isLocallyFiniteMeasure_inter_ballNat {k m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))} [IsLocallyFiniteMeasure (μHE[m].restrict E)] (N : ℕ) :
    IsLocallyFiniteMeasure (μHE[m].restrict (E ∩ ballNat k N)) := by
  rw [inter_comm, ← Measure.restrict_restrict (ballNat_measurableSet k N)]
  infer_instance

private lemma inter_ballNat_preimage_eq {d n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    {ψ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    (hEq : EqOn ψ φ (Metric.closedBall 0 (N + 1 : ℝ)))
    (y : EuclideanSpace ℝ (Fin n)) :
    (E ∩ ballNat d N) ∩ ψ ⁻¹' {y} = (E ∩ ballNat d N) ∩ φ ⁻¹' {y} := by
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact ⟨fun ⟨⟨htE, htB⟩, hψy⟩ ↦
      ⟨⟨htE, htB⟩, (hEq (Metric.ball_subset_closedBall htB)).symm.trans hψy⟩,
    fun ⟨⟨htE, htB⟩, hφy⟩ ↦
      ⟨⟨htE, htB⟩, (hEq (Metric.ball_subset_closedBall htB)).trans hφy⟩⟩

private lemma tsum_fiber_inter_ballNat {d n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (y : EuclideanSpace ℝ (Fin n)) :
    (∑' t : ↥((E ∩ ballNat d N) ∩ g ⁻¹' {y}), v t) =
      ∑' t : ↥(E ∩ g ⁻¹' {y}), (ballNat d N).indicator v t.1 := by
  let S : Set ↥(E ∩ g ⁻¹' {y}) := {t | t.1 ∈ ballNat d N}
  let e : ↥((E ∩ ballNat d N) ∩ g ⁻¹' {y}) ≃ ↥S :=
    { toFun := fun t ↦ ⟨⟨t.1, t.2.1.1, t.2.2⟩, t.2.1.2⟩
      invFun := fun t ↦ ⟨t.1.1, ⟨t.1.2.1, t.2⟩, t.1.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub := tsum_subtype S (fun t : ↥(E ∩ g ⁻¹' {y}) ↦ v t.1)
  change _ = ∑' t : ↥(E ∩ g ⁻¹' {y}), S.indicator (fun z : ↥(E ∩ g ⁻¹' {y}) ↦ v z.1) t
  rw [← hsub]
  exact e.tsum_eq (fun t : ↥S ↦ v t.1.1)

private lemma iSup_tsum_fiber_ballNat {d n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hv : Measurable v)
    (y : EuclideanSpace ℝ (Fin n)) :
    (⨆ N : ℕ, ∑' t : ↥(E ∩ g ⁻¹' {y}), (ballNat d N).indicator v t.1) =
      ∑' t : ↥(E ∩ g ⁻¹' {y}), v t.1 := by
  have heq_f : ∀ N : ℕ,
      (fun t : ↥(E ∩ g ⁻¹' {y}) ↦ (ballNat d N).indicator v t.1) =
        ((ballNat d N).indicator v) ∘ Subtype.val := fun _ ↦ rfl
  simp_rw [heq_f, ← lintegral_count]
  rw [← lintegral_iSup (fun N ↦ (hv.indicator (ballNat_measurableSet d N)).comp
      measurable_subtype_coe)
    (fun i j hij t ↦ indicator_le_indicator_of_subset (ballNat_monotone d hij)
      (fun _ ↦ zero_le) t.1)]
  refine lintegral_congr fun t ↦ ?_
  obtain ⟨N, hN⟩ := mem_iUnion.1 (ballNat_iUnion_eq_univ d ▸ mem_univ t.1)
  refine le_antisymm (iSup_le fun M ↦ indicator_le_self _ _ t.1) ?_
  calc v t.1 = (ballNat d N).indicator v t.1 := (indicator_of_mem hN v).symm
    _ ≤ ⨆ M, (ballNat d M).indicator v t.1 :=
        le_iSup (fun M ↦ (ballNat d M).indicator v t.1) N

private lemma iSup_setLIntegral_fiber_ballNat {k m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u)
    (y : EuclideanSpace ℝ (Fin n)) :
    (⨆ N : ℕ, ∫⁻ x in (E ∩ ballNat k N) ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]) =
      ∫⁻ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n] := by
  have hBm_fib (N : ℕ) : MeasurableSet ((E ∩ ballNat k N) ∩ φ ⁻¹' {y}) :=
    (hEm.inter (ballNat_measurableSet k N)).inter
      ((measurableSet_singleton y).preimage hφ.continuous.measurable)
  simp_rw [← lintegral_indicator (hBm_fib _)]
  rw [← lintegral_iSup (fun N ↦ hu.indicator (hBm_fib N))
    (fun i j hij x ↦ indicator_le_indicator_of_subset
      (inter_subset_inter_left _ (inter_subset_inter_right _ (ballNat_monotone k hij)))
      (fun _ ↦ zero_le) x),
    ← lintegral_indicator
      (hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable))]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ E ∩ φ ⁻¹' {y}
  · rw [indicator_of_mem hx]
    obtain ⟨N, hN⟩ := mem_iUnion.1 (ballNat_iUnion_eq_univ k ▸ mem_univ x)
    have hNx : x ∈ (E ∩ ballNat k N) ∩ φ ⁻¹' {y} := ⟨⟨hx.1, hN⟩, hx.2⟩
    refine le_antisymm (iSup_le fun M ↦ indicator_le_self _ _ x) ?_
    calc u x = ((E ∩ ballNat k N) ∩ φ ⁻¹' {y}).indicator u x := (indicator_of_mem hNx u).symm
      _ ≤ ⨆ M, ((E ∩ ballNat k M) ∩ φ ⁻¹' {y}).indicator u x :=
          le_iSup (fun M ↦ ((E ∩ ballNat k M) ∩ φ ⁻¹' {y}).indicator u x) N
  · rw [indicator_of_notMem hx]
    have hall0 : ∀ M : ℕ, ((E ∩ ballNat k M) ∩ φ ⁻¹' {y}).indicator u x = 0 := fun M ↦
      indicator_of_notMem (fun (hM : x ∈ (E ∩ ballNat k M) ∩ φ ⁻¹' {y}) ↦ hx ⟨hM.1.1, hM.2⟩) _
    simp [hall0]

private lemma isSigmaCompact_measurableSet {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α]
    {S : Set α} (hS : IsSigmaCompact S) : MeasurableSet S := by
  obtain ⟨K, hKc, rfl⟩ := hS
  exact MeasurableSet.iUnion fun j ↦ (hKc j).measurableSet

private lemma aemeasurable_euclidean_fiber_tsum {m n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin m))} (hGm : MeasurableSet G)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hg : LocallyLipschitz g)
    {v : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hv : Measurable v) :
    AEMeasurable (fun y ↦ ∑' t : ↥(G ∩ g ⁻¹' {y}), v t) μHE[m] := by
  choose K ψ hLip hEqOn _ using fun N : ℕ ↦
    exists_lipschitzWith_eqOn_closedBall hg (N + 1 : ℝ)
  have haem_piece (N : ℕ) :
      AEMeasurable (fun y ↦ ∑' t : ↥((G ∩ ballNat m N) ∩ g ⁻¹' {y}), v t) μHE[m] := by
    have haem := (hLip N).aemeasurable_tsum_fiber
      ((hGm.inter (ballNat_measurableSet m N)).nullMeasurableSet) hv
    rw [finrank_euclideanSpace_fin] at haem
    refine haem.congr (Filter.Eventually.of_forall fun y ↦ tsum_congr_set_coe v ?_)
    exact inter_ballNat_preimage_eq (hEqOn N) y
  have heq_fun : (fun y ↦ ∑' t : ↥(G ∩ g ⁻¹' {y}), v t) =
      fun y ↦ ⨆ N : ℕ, ∑' t : ↥((G ∩ ballNat m N) ∩ g ⁻¹' {y}), v t := by
    ext y
    simp_rw [tsum_fiber_inter_ballNat G g _ v y]
    exact (iSup_tsum_fiber_ballNat G g hv y).symm
  rw [heq_fun]
  exact AEMeasurable.iSup haem_piece

/-- Global `μHE[m]`-almost-everywhere measurability of the fiber sum
`y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), u x` on a Borel countably `m`-rectifiable set `E` under a locally
Lipschitz map `φ`. -/
theorem aemeasurable_rectifiable_fiber_tsum {k m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    AEMeasurable (fun y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), u x) μHE[m] := by
  obtain ⟨G, χ, hGm, hLip_ex, _, hAnti, hGM, hdisj, hSm, hcov⟩ :=
    hE.exists_disjoint_nearIsometric_cover hEm.nullMeasurableSet
      (ε := 1 / 2) (by norm_num) (by norm_num)
  choose Kχ hLipχ using hLip_ex
  let S_all : Set (EuclideanSpace ℝ (Fin k)) := ⋃ j : ℕ, χ j '' G j
  have hS_sub : S_all ⊆ E := iUnion_subset hGM
  have hpatch_aem (j : ℕ) :
      AEMeasurable (fun y ↦ ∑' x : ↥((χ j '' G j) ∩ φ ⁻¹' {y}), u x) μHE[m] := by
    refine (aemeasurable_euclidean_fiber_tsum (hGm j)
      (hφ.comp (hLipχ j).locallyLipschitz)
      (hu.comp (hLipχ j).continuous.measurable)).congr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    let e : ↥(G j ∩ (φ ∘ χ j) ⁻¹' {y}) ≃ ↥((χ j '' G j) ∩ φ ⁻¹' {y}) :=
      { toFun := fun t ↦ ⟨χ j t.1, ⟨⟨t.1, t.2.1, rfl⟩, t.2.2⟩⟩
        invFun := fun x ↦
          ⟨Classical.choose x.2.1,
            ⟨(Classical.choose_spec x.2.1).1,
              by
                change φ (χ j (Classical.choose x.2.1)) = y
                rw [(Classical.choose_spec x.2.1).2]
                exact x.2.2⟩⟩
        left_inv := fun t ↦ by
          dsimp only
          have hex : χ j t.1 ∈ χ j '' G j := ⟨t.1, t.2.1, rfl⟩
          have hsub_eq :
              (G j).domRestrict (χ j) ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ =
                (G j).domRestrict (χ j) ⟨t.1, t.2.1⟩ :=
            (Classical.choose_spec hex).2
          exact Subtype.ext (Subtype.mk.inj ((hAnti j).injective hsub_eq))
        right_inv := fun x ↦ Subtype.ext (Classical.choose_spec x.2.1).2 }
    exact e.tsum_eq (fun x : ↥((χ j '' G j) ∩ φ ⁻¹' {y}) ↦ u x.1)
  have hS_tsum_eq (y : EuclideanSpace ℝ (Fin n)) :
      (∑' x : ↥(S_all ∩ φ ⁻¹' {y}), u x) =
        ∑' j : ℕ, ∑' x : ↥((χ j '' G j) ∩ φ ⁻¹' {y}), u x := by
    let P (j : ℕ) : Set ↥(S_all ∩ φ ⁻¹' {y}) := {x | x.1 ∈ χ j '' G j}
    have hPm (j : ℕ) : MeasurableSet (P j) := (hSm j).preimage measurable_subtype_coe
    have hP_disj : Pairwise (Disjoint on P) := fun i j hij ↦
      Set.disjoint_left.mpr fun _ hxi hxj ↦ Set.disjoint_left.mp (hdisj hij) hxi hxj
    have hP_cov : (⋃ j : ℕ, P j) = univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true, P, mem_ofPred_eq]
      exact mem_iUnion.mp x.2.1
    rw [← lintegral_count, ← setLIntegral_univ, ← hP_cov, lintegral_iUnion hPm hP_disj]
    refine tsum_congr fun j ↦ ?_
    rw [← lintegral_indicator (hPm j), lintegral_count,
      ← tsum_subtype (P j) (fun x : ↥(S_all ∩ φ ⁻¹' {y}) ↦ u x.1)]
    let e : ↥(P j) ≃ ↥((χ j '' G j) ∩ φ ⁻¹' {y}) :=
      { toFun := fun x ↦ ⟨x.1.1, ⟨x.2, x.1.2.2⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, mem_iUnion.mpr ⟨j, x.2.1⟩, x.2.2⟩, x.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.tsum_eq (fun x : ↥((χ j '' G j) ∩ φ ⁻¹' {y}) ↦ u x.1)
  have hS_aem : AEMeasurable (fun y ↦ ∑' x : ↥(S_all ∩ φ ⁻¹' {y}), u x) μHE[m] := by
    simp_rw [hS_tsum_eq]
    exact AEMeasurable.tsum hpatch_aem
  have himg_null : μHE[m] (φ '' (E \ S_all)) = 0 :=
    locallyLipschitz_image_euclideanHausdorffMeasure_eq_zero hφ hcov
  refine hS_aem.congr ?_
  have hae_not : ∀ᵐ y ∂μHE[m], y ∉ φ '' (E \ S_all) := by
    rw [ae_iff]
    convert himg_null using 2
    ext y; simp; tauto
  filter_upwards [hae_not] with y hy
  have hfib_eq : S_all ∩ φ ⁻¹' {y} = E ∩ φ ⁻¹' {y} := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨hxS, hxy⟩ ↦ ⟨hS_sub hxS, hxy⟩, fun ⟨hxE, hxy⟩ ↦ ⟨?_, hxy⟩⟩
    by_contra hxS
    exact hy ⟨x, ⟨hxE, hxS⟩, hxy⟩
  exact tsum_congr_set_coe u hfib_eq

/-- Global Lebesgue almost-everywhere measurability of the fiber set integral
`y ↦ ∫⁻ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]` on a Borel countably `m`-rectifiable set `E` under
a locally Lipschitz map `φ` with `n ≤ m`. -/
theorem aemeasurable_rectifiable_fiber_setLIntegral {k m n : ℕ} (hnm : n ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    AEMeasurable (fun y ↦ ∫⁻ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]) volume := by
  choose K ψ hLip hEqOn _ using fun N : ℕ ↦
    exists_lipschitzWith_eqOn_closedBall hφ (N + 1 : ℝ)
  have haem_piece (N : ℕ) :
      AEMeasurable (fun y ↦ ∫⁻ x in (E ∩ ballNat k N) ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]) volume := by
    have hEBN_m : MeasurableSet (E ∩ ballNat k N) := hEm.inter (ballNat_measurableSet k N)
    obtain ⟨S, hS_sc, hS_sub, hdiff_null⟩ :=
      rectifiable_exists_isSigmaCompact_subset_ae_eq hEBN_m (hE.mono inter_subset_left)
    have hS_meas : MeasurableSet S := isSigmaCompact_measurableSet hS_sc
    have hlip_on : LipschitzOnWith (K N) (ψ N) (E ∩ ballNat k N) := (hLip N).lipschitzOnWith
    have hdim_eq : finrank ℝ (EuclideanSpace ℝ (Fin n)) + (m - n) = m := by
      simp only [finrank_euclideanSpace_fin]; omega
    have hfib_diff : ∀ᵐ y ∂volume, μHE[m - n] (((E ∩ ballNat k N) \ S) ∩ ψ N ⁻¹' {y}) = 0 := by
      refine (hlip_on.mono sdiff_subset).ae_euclideanHausdorffMeasure_inter_preimage_eq_zero
        volume ?_
      rwa [hdim_eq]
    have h_eq1 : (fun y ↦ ∫⁻ x in (E ∩ ballNat k N) ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]) =
        fun y ↦ ∫⁻ x in (E ∩ ballNat k N) ∩ ψ N ⁻¹' {y}, u x ∂μHE[m - n] := by
      ext y
      rw [inter_ballNat_preimage_eq (hEqOn N) y]
    have h_eq2 : (fun y ↦ ∫⁻ x in (E ∩ ballNat k N) ∩ ψ N ⁻¹' {y}, u x ∂μHE[m - n]) =ᵐ[volume]
        fun y ↦ ∫⁻ x in S ∩ ψ N ⁻¹' {y}, u x ∂μHE[m - n] := by
      filter_upwards [hfib_diff] with y hy
      have hpart : (E ∩ ballNat k N) ∩ ψ N ⁻¹' {y} =
          (S ∩ ψ N ⁻¹' {y}) ∪ (((E ∩ ballNat k N) \ S) ∩ ψ N ⁻¹' {y}) := by
        ext x; constructor
        · rintro ⟨hx, hψ⟩
          by_cases hx_mem : x ∈ S
          · exact Or.inl ⟨hx_mem, hψ⟩
          · exact Or.inr ⟨⟨hx, hx_mem⟩, hψ⟩
        · rintro (⟨hx_mem, hψ⟩ | ⟨⟨hx, _⟩, hψ⟩)
          · exact ⟨hS_sub hx_mem, hψ⟩
          · exact ⟨hx, hψ⟩
      have hdiff_meas : MeasurableSet (((E ∩ ballNat k N) \ S) ∩ ψ N ⁻¹' {y}) :=
        (hEBN_m.diff hS_meas).inter
          ((measurableSet_singleton y).preimage (hLip N).continuous.measurable)
      rw [hpart, lintegral_union hdiff_meas
        (Set.disjoint_left.mpr fun _ (hz1 : _ ∈ S ∩ _) (hz2 : _ ∈ ((E ∩ ballNat k N) \ S) ∩ _) ↦
          hz2.1.2 hz1.1),
        setLIntegral_measure_zero _ _ hy, add_zero]
    rw [h_eq1]
    refine AEMeasurable.congr ?_ h_eq2.symm
    have hEBN_lf := isLocallyFiniteMeasure_inter_ballNat (m := m) (E := E) N
    have hS_eq : μHE[m].restrict S = (μHE[m].restrict (E ∩ ballNat k N)).restrict S := by
      rw [Measure.restrict_restrict hS_meas, inter_eq_left.mpr hS_sub]
    have hS_sf : SigmaFinite (μHE[m].restrict S) := by
      rw [hS_eq]; infer_instance
    refine Measurable.ennreal_induction ?_ ?_ ?_ hu
    · intro c t ht
      simp_rw [lintegral_indicator ht, Measure.restrict_restrict ht, setLIntegral_const]
      have hset (y : EuclideanSpace ℝ (Fin n)) :
          t ∩ (S ∩ ψ N ⁻¹' {y}) = (S ∩ t) ∩ ψ N ⁻¹' {y} := by ac_rfl
      simp_rw [hset]
      obtain ⟨Kt, hKt_sub, hKt_sc, hKt_ae⟩ :=
        (MeasurableSet.nullMeasurableSet
          (μ := μHE[m].restrict S) (hS_meas.inter ht)).exists_isSigmaCompact_subset_ae_eq
      have hKt_null : μHE[m] ((S ∩ t) \ Kt) = 0 := by
        have h1 := (ae_eq_set.mp hKt_ae).2
        rw [Measure.restrict_apply' hS_meas] at h1
        have heq : ((S ∩ t) \ Kt) ∩ S = (S ∩ t) \ Kt := by
          ext x; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
        rwa [heq] at h1
      have hKt_fib : ∀ᵐ y ∂volume, μHE[m - n] (((S ∩ t) \ Kt) ∩ ψ N ⁻¹' {y}) = 0 := by
        refine (hlip_on.mono (sdiff_subset.trans
          (inter_subset_left.trans hS_sub))).ae_euclideanHausdorffMeasure_inter_preimage_eq_zero
          volume ?_
        rwa [hdim_eq]
      have hnull_H : μH[finrank ℝ (EuclideanSpace ℝ (Fin n)) + ((m - n : ℕ) : ℝ)]
          (Kt \ Kt) = 0 := by
        simp
      have hae_Kt :
          (fun y ↦ c * μHE[m - n] ((S ∩ t) ∩ ψ N ⁻¹' {y})) =ᵐ[volume]
            fun y ↦ c * μHE[m - n] (Kt ∩ ψ N ⁻¹' {y}) := by
        filter_upwards [hKt_fib] with y hy
        have hpart : (S ∩ t) ∩ ψ N ⁻¹' {y} =
            (Kt ∩ ψ N ⁻¹' {y}) ∪ (((S ∩ t) \ Kt) ∩ ψ N ⁻¹' {y}) := by
          ext x; constructor
          · rintro ⟨hx, hψ⟩
            by_cases hxK : x ∈ Kt
            · exact Or.inl ⟨hxK, hψ⟩
            · exact Or.inr ⟨⟨hx, hxK⟩, hψ⟩
          · rintro (⟨hxK, hψ⟩ | ⟨⟨hx, _⟩, hψ⟩)
            · exact ⟨hKt_sub hxK, hψ⟩
            · exact ⟨hx, hψ⟩
        have hmeas_eq : μHE[m - n] ((S ∩ t) ∩ ψ N ⁻¹' {y}) = μHE[m - n] (Kt ∩ ψ N ⁻¹' {y}) :=
          le_antisymm
            (hpart ▸ (measure_union_le _ _).trans (by rw [hy, add_zero]))
            (measure_mono (hpart ▸ subset_union_left))
        rw [hmeas_eq]
      refine AEMeasurable.congr ?_ hae_Kt.symm
      simp only [Measure.euclideanHausdorffMeasure_def, _root_.smul_apply]
      exact (((hlip_on.mono (hKt_sub.trans
        (inter_subset_left.trans hS_sub))).aemeasurable_hausdorffMeasure_inter_preimage
        volume Subset.rfl hKt_sc hnull_H).const_smul _).const_mul c
    · intro g h _ hg hh ihg ihh
      simp_rw [Pi.add_apply, lintegral_add_left hg]
      exact ihg.add ihh
    · intro g hg hmono ih
      have heq (y : EuclideanSpace ℝ (Fin n)) :
          (∫⁻ x in S ∩ ψ N ⁻¹' {y}, ⨆ j, g j x ∂μHE[m - n]) =
            ⨆ j, ∫⁻ x in S ∩ ψ N ⁻¹' {y}, g j x ∂μHE[m - n] :=
        lintegral_iSup hg hmono
      simp_rw [heq]
      exact AEMeasurable.iSup ih
  have heq_fun : (fun y ↦ ∫⁻ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]) =
      fun y ↦ ⨆ N : ℕ, ∫⁻ x in (E ∩ ballNat k N) ∩ φ ⁻¹' {y}, u x ∂μHE[m - n] :=
    funext fun y ↦ (iSup_setLIntegral_fiber_ballNat hEm hφ hu y).symm
  rw [heq_fun]
  exact AEMeasurable.iSup haem_piece

private lemma open_inter_closedBall_eventually_eq {k : ℕ}
    {M U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ U) :
    ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ, (M ∩ U) ∩ closedBall x r = M ∩ closedBall x r := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨δ, hδ, fun r hr ↦ ?_⟩
  ext z
  simp only [mem_inter_iff, mem_closedBall]
  exact ⟨fun ⟨⟨hzM, _⟩, hzr⟩ ↦ ⟨hzM, hzr⟩,
    fun ⟨hzM, hzr⟩ ↦ ⟨⟨hzM, hδU (hzr.trans_lt hr.2)⟩, hzr⟩⟩

private lemma isApproximateTangentPlaneAt_congr_of_open {k m : ℕ}
    {M U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ U) (P : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    IsApproximateTangentPlaneAt m (M ∩ U) x P ↔ IsApproximateTangentPlaneAt m M x P := by
  obtain ⟨δ, hδ, hcap⟩ := open_inter_closedBall_eventually_eq (M := M) hU hx
  have hmem : Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  simp only [isApproximateTangentPlaneAt_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · have hlim : limsup (fun r ↦ μHE[m] ((M ∩ U) ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) =
      limsup (fun r ↦ μHE[m] (M ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) :=
      limsup_congr (Filter.Eventually.mono hmem fun r hr ↦ by rw [hcap r hr])
    rw [hlim]
  · exact forall₂_congr fun ε _ ↦
      Filter.tendsto_congr' (Filter.Eventually.mono hmem fun r hr ↦ by dsimp only; rw [hcap r hr])

private lemma isApproxTangentialFDerivAt_congr_of_open {k m n : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {M U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ U)
    (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsApproxTangentialFDerivAt m f (M ∩ U) L x ↔ IsApproxTangentialFDerivAt m f M L x := by
  obtain ⟨δ, hδ, hcap⟩ := open_inter_closedBall_eventually_eq (M := M) hU hx
  have hmem : Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  simp only [isApproxTangentialFDerivAt_iff]
  refine exists_congr fun P ↦
    and_congr (isApproximateTangentPlaneAt_congr_of_open hU hx P)
      (and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦
        Filter.tendsto_congr'
          (Filter.Eventually.mono hmem fun r hr ↦ by dsimp only; rw [hcap r hr]))

private lemma approxTangentialFDeriv_congr_of_open {k m n : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {M U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ U) :
    approxTangentialFDeriv m f (M ∩ U) x = approxTangentialFDeriv m f M x := by
  classical
  simp only [approxTangentialFDeriv_def]
  have hP : (∃! P, IsApproximateTangentPlaneAt m (M ∩ U) x P) ↔
      ∃! P, IsApproximateTangentPlaneAt m M x P :=
    existsUnique_congr fun P ↦ isApproximateTangentPlaneAt_congr_of_open hU hx P
  have hL : (∃! L, IsApproxTangentialFDerivAt m f (M ∩ U) L x) ↔
      ∃! L, IsApproxTangentialFDerivAt m f M L x :=
    existsUnique_congr fun L ↦ isApproxTangentialFDerivAt_congr_of_open hU hx L
  by_cases h1 : (∃! P, IsApproximateTangentPlaneAt m (M ∩ U) x P) ∧
      (∃! L, IsApproxTangentialFDerivAt m f (M ∩ U) L x)
  · have h2 : (∃! P, IsApproximateTangentPlaneAt m M x P) ∧
        (∃! L, IsApproxTangentialFDerivAt m f M L x) := ⟨hP.mp h1.1, hL.mp h1.2⟩
    rw [dite_eq_left h1, dite_eq_left h2]
    exact h2.2.unique ((isApproxTangentialFDerivAt_congr_of_open hU hx _).mp h1.2.choose_spec.1)
      h2.2.choose_spec.1
  · have h2 : ¬ ((∃! P, IsApproximateTangentPlaneAt m M x P) ∧
        (∃! L, IsApproxTangentialFDerivAt m f M L x)) :=
      fun h ↦ h1 ⟨hP.mpr h.1, hL.mpr h.2⟩
    rw [dite_eq_right h1, dite_eq_right h2]

private lemma approxTangentialPlane_congr_of_open {k m : ℕ}
    {M U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ U) :
    approxTangentPlane m (M ∩ U) x = approxTangentPlane m M x := by
  classical
  simp only [approxTangentPlane_def]
  have hP : (∃! P, IsApproximateTangentPlaneAt m (M ∩ U) x P) ↔
      ∃! P, IsApproximateTangentPlaneAt m M x P :=
    existsUnique_congr fun P ↦ isApproximateTangentPlaneAt_congr_of_open hU hx P
  by_cases h1 : ∃! P, IsApproximateTangentPlaneAt m (M ∩ U) x P
  · have h2 : ∃! P, IsApproximateTangentPlaneAt m M x P := hP.mp h1
    rw [dite_eq_left h1, dite_eq_left h2]
    exact h2.unique ((isApproximateTangentPlaneAt_congr_of_open hU hx _).mp h1.choose_spec.1)
      h2.choose_spec.1
  · have h2 : ¬ ∃! P, IsApproximateTangentPlaneAt m M x P := fun h ↦ h1 (hP.mpr h)
    rw [dite_eq_right h1, dite_eq_right h2]

private lemma approxTangentialJacobian_congr_of_open {k m n : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {M U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ U) :
    approxTangentialJacobian m f (M ∩ U) x = approxTangentialJacobian m f M x := by
  rw [approxTangentialJacobian_def, approxTangentialJacobian_def,
    approxTangentialFDeriv_congr_of_open hU hx, approxTangentialPlane_congr_of_open hU hx]

private lemma approxTangentialCojacobian_congr_of_open {k m n : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {M U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ U) :
    approxTangentialCojacobian m f (M ∩ U) x = approxTangentialCojacobian m f M x := by
  rw [approxTangentialCojacobian_def, approxTangentialCojacobian_def,
    approxTangentialFDeriv_congr_of_open hU hx, approxTangentialPlane_congr_of_open hU hx]

private lemma aemeasurable_restrict_of_ballNat {k m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf : ∀ N : ℕ, AEMeasurable f (μHE[m].restrict (E ∩ ballNat k N))) :
    AEMeasurable f (μHE[m].restrict E) := by
  have hsum : μHE[m].restrict E =
      Measure.sum fun M ↦ (μHE[m].restrict E).restrict (disjointed (ballNat k) M) := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed (ballNat k))
        (fun M ↦ MeasurableSet.disjointed (ballNat_measurableSet k) M),
      iUnion_disjointed, ballNat_iUnion_eq_univ k, Measure.restrict_univ]
  rw [hsum]
  refine AEMeasurable.sum_measure fun M ↦ AEMeasurable.mono_measure ?_
    (Measure.restrict_mono (disjointed_subset (ballNat k) M) le_rfl)
  rw [Measure.restrict_restrict (ballNat_measurableSet k M), inter_comm (ballNat k M) E]
  exact hf M

/-- Measurability (up to `μHE[m].restrict E`-null sets) of the tangential Jacobian
`approxTangentialJacobian m φ E` for a locally Lipschitz map `φ`. -/
theorem aemeasurable_approxTangentialJacobian_restrict {k m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ) :
    AEMeasurable (approxTangentialJacobian m φ E) (μHE[m].restrict E) := by
  refine aemeasurable_restrict_of_ballNat fun M ↦ ?_
  obtain ⟨K, hlip⟩ := locallyLipschitzOn_inter_ballNat (E := E) hφ M
  have hlf := isLocallyFiniteMeasure_inter_ballNat (m := m) (E := E) M
  have h1 := aemeasurable_approxTangentialJacobian (hE.mono inter_subset_left)
    ((hEm.inter (ballNat_measurableSet k M)).nullMeasurableSet) hlip
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem (hEm.inter (ballNat_measurableSet k M))] with x hx
  exact approxTangentialJacobian_congr_of_open Metric.isOpen_ball hx.2

/-- Measurability (up to `μHE[m].restrict E`-null sets) of the tangential cojacobian
`approxTangentialCojacobian m φ E` for a locally Lipschitz map `φ`. -/
theorem aemeasurable_approxTangentialCojacobian_restrict {k m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ) :
    AEMeasurable (approxTangentialCojacobian m φ E) (μHE[m].restrict E) := by
  refine aemeasurable_restrict_of_ballNat fun M ↦ ?_
  obtain ⟨K, hlip⟩ := locallyLipschitzOn_inter_ballNat (E := E) hφ M
  have hlf := isLocallyFiniteMeasure_inter_ballNat (m := m) (E := E) M
  have h1 := aemeasurable_approxTangentialCojacobian (hE.mono inter_subset_left)
    ((hEm.inter (ballNat_measurableSet k M)).nullMeasurableSet) hlip
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem (hEm.inter (ballNat_measurableSet k M))] with x hx
  exact approxTangentialCojacobian_congr_of_open Metric.isOpen_ball hx.2

private lemma rectifiable_setLIntegral_piece_eq {k m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (J : Set (EuclideanSpace ℝ (Fin k)) → EuclideanSpace ℝ (Fin k) → ℝ)
    {N : ℕ} (u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞)
    (hJ_congr : ∀ x ∈ ballNat k N, J (E ∩ ballNat k N) x = J E x) :
    (∫⁻ x in E, ENNReal.ofReal (J E x) * ((ballNat k N).indicator u x) ∂μHE[m]) =
      ∫⁻ x in E ∩ ballNat k N, ENNReal.ofReal (J (E ∩ ballNat k N) x) * u x ∂μHE[m] := by
  rw [show (fun x ↦ ENNReal.ofReal (J E x) * (ballNat k N).indicator u x) =
      (ballNat k N).indicator (fun x ↦ ENNReal.ofReal (J E x) * u x)
    from funext fun x ↦ by by_cases hx : x ∈ ballNat k N <;> simp [hx],
    lintegral_indicator (ballNat_measurableSet k N),
    Measure.restrict_restrict (ballNat_measurableSet k N), inter_comm (ballNat k N) E]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (hEm.inter (ballNat_measurableSet k N))] with x hx
  rw [hJ_congr x hx.2]

private lemma rectifiable_setLIntegral_ballNat_sup {k m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {J : EuclideanSpace ℝ (Fin k) → ℝ} (hJ : AEMeasurable J (μHE[m].restrict E))
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    (⨆ N : ℕ, ∫⁻ x in E, ENNReal.ofReal (J x) * ((ballNat k N).indicator u x) ∂μHE[m]) =
      ∫⁻ x in E, ENNReal.ofReal (J x) * u x ∂μHE[m] := by
  have hmono : Monotone (fun N x ↦ ENNReal.ofReal (J x) * ((ballNat k N).indicator u x)) :=
    fun _ _ hij x ↦ mul_le_mul_of_nonneg_left
      (indicator_le_indicator_of_subset (ballNat_monotone k hij) (fun _ ↦ zero_le) x) zero_le
  have hae_J : AEMeasurable (fun x ↦ ENNReal.ofReal (J x)) (μHE[m].restrict E) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hJ
  have hmeas_lhs (N : ℕ) :
      AEMeasurable (fun x ↦ ENNReal.ofReal (J x) * ((ballNat k N).indicator u x))
        (μHE[m].restrict E) :=
    hae_J.mul (hu.indicator (ballNat_measurableSet k N)).aemeasurable
  rw [← lintegral_iSup' hmeas_lhs (Filter.Eventually.of_forall fun _ i j hij ↦ hmono hij _)]
  refine lintegral_congr fun x ↦ ?_
  obtain ⟨N, hN⟩ := mem_iUnion.1 (ballNat_iUnion_eq_univ k ▸ mem_univ x)
  refine le_antisymm (iSup_le fun M ↦
    mul_le_mul_of_nonneg_left (indicator_le_self _ _ x) zero_le) ?_
  calc ENNReal.ofReal (J x) * u x
      = ENNReal.ofReal (J x) * ((ballNat k N).indicator u x) := by rw [indicator_of_mem hN]
    _ ≤ ⨆ M, ENNReal.ofReal (J x) * ((ballNat k M).indicator u x) :=
        le_iSup (fun M ↦ ENNReal.ofReal (J x) * ((ballNat k M).indicator u x)) N

/-- **Theorem 5.1(i) (`\label{Section Generalization}`, weighted tangential area formula)**: for a
Borel countably `m`-rectifiable set `E ⊆ EuclideanSpace ℝ (Fin k)` with locally finite
`μHE[m].restrict E` measure (`m ≤ n`), a locally Lipschitz map
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)`, and a Borel measurable weight
`u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞`,
`∫⁻ x in E, ENNReal.ofReal (J_m^E φ(x)) * u x ∂μHE[m] =
  ∫⁻ y, ∑' x : ↥(E ∩ φ ⁻¹' {y}), u x ∂μHE[m]`. -/
theorem rectifiable_areaFormula_lintegral {k m n : ℕ} (hmn : m ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x in E, ENNReal.ofReal (approxTangentialJacobian m φ E x) * u x ∂μHE[m] =
      ∫⁻ y, ∑' x : ↥(E ∩ φ ⁻¹' {y}), u x ∂μHE[m] := by
  have _ := hmn
  have hpiece (N : ℕ) :
      (∫⁻ x in E, ENNReal.ofReal (approxTangentialJacobian m φ E x) *
        ((ballNat k N).indicator u x) ∂μHE[m]) =
        ∫⁻ y, ∑' x : ↥(E ∩ φ ⁻¹' {y}), (ballNat k N).indicator u x.1 ∂μHE[m] := by
    obtain ⟨K, hlip_on⟩ := locallyLipschitzOn_inter_ballNat (E := E) hφ N
    have hlf_piece := isLocallyFiniteMeasure_inter_ballNat (m := m) (E := E) N
    have harea := lintegral_approxTangentialJacobian_mul_eq_lintegral_tsum_fiber
      (hEm.inter (ballNat_measurableSet k N)) (hE.mono inter_subset_left) hlip_on hu
    have hlhs_eq := rectifiable_setLIntegral_piece_eq (m := m) hEm
      (approxTangentialJacobian m φ) u (N := N)
      fun _ hx ↦ approxTangentialJacobian_congr_of_open Metric.isOpen_ball hx
    have hrhs_eq :
        (∫⁻ y, ∑' x : ↥((E ∩ ballNat k N) ∩ φ ⁻¹' {y}), u x ∂μHE[m]) =
          ∫⁻ y, ∑' x : ↥(E ∩ φ ⁻¹' {y}), (ballNat k N).indicator u x.1 ∂μHE[m] :=
      lintegral_congr fun y ↦ tsum_fiber_inter_ballNat E φ N u y
    exact hlhs_eq.trans (harea.trans hrhs_eq)
  have hlhs_sup := rectifiable_setLIntegral_ballNat_sup
    (aemeasurable_approxTangentialJacobian_restrict hEm hE hφ) hu
  have hmono_rhs : Monotone (fun N y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), (ballNat k N).indicator u x.1) :=
    fun _ _ hij _ ↦ tsum_le_tsum fun x ↦
      indicator_le_indicator_of_subset (ballNat_monotone k hij) (fun _ ↦ zero_le) x.1
  have haem_rhs (N : ℕ) :
      AEMeasurable (fun y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), (ballNat k N).indicator u x.1) μHE[m] := by
    refine (aemeasurable_rectifiable_fiber_tsum (hEm.inter (ballNat_measurableSet k N))
      (hE.mono inter_subset_left) hφ hu).congr
      (Filter.Eventually.of_forall fun y ↦ tsum_fiber_inter_ballNat E φ N u y)
  have hrhs_sup :
      (⨆ N : ℕ, ∫⁻ y, ∑' x : ↥(E ∩ φ ⁻¹' {y}), (ballNat k N).indicator u x.1 ∂μHE[m]) =
        ∫⁻ y, ∑' x : ↥(E ∩ φ ⁻¹' {y}), u x ∂μHE[m] := by
    rw [← lintegral_iSup' haem_rhs (Filter.Eventually.of_forall fun _ i j hij ↦ hmono_rhs hij _)]
    simp_rw [iSup_tsum_fiber_ballNat E φ hu]
  calc (∫⁻ x in E, ENNReal.ofReal (approxTangentialJacobian m φ E x) * u x ∂μHE[m])
      = ⨆ N : ℕ, ∫⁻ x in E, ENNReal.ofReal (approxTangentialJacobian m φ E x) *
          ((ballNat k N).indicator u x) ∂μHE[m] := hlhs_sup.symm
    _ = ⨆ N : ℕ, ∫⁻ y, ∑' x : ↥(E ∩ φ ⁻¹' {y}), (ballNat k N).indicator u x.1 ∂μHE[m] := by
          simp_rw [hpiece]
    _ = ∫⁻ y, ∑' x : ↥(E ∩ φ ⁻¹' {y}), u x ∂μHE[m] := hrhs_sup

/-- **Theorem 5.1(i) (`\label{Section Generalization}`, unweighted tangential area formula)**:
`∫⁻ x in E, ENNReal.ofReal (J_m^E φ(x)) ∂μHE[m] = ∫⁻ y, μHE[0] (E ∩ φ ⁻¹' {y}) ∂μHE[m]`. -/
theorem rectifiable_areaFormula_measure {k m n : ℕ} (hmn : m ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ) :
    ∫⁻ x in E, ENNReal.ofReal (approxTangentialJacobian m φ E x) ∂μHE[m] =
      ∫⁻ y, μHE[0] (E ∩ φ ⁻¹' {y}) ∂μHE[m] := by
  have h1 := rectifiable_areaFormula_lintegral hmn hEm hE hφ (u := 1) measurable_one
  simp only [Pi.one_apply, mul_one] at h1
  rw [h1]
  refine lintegral_congr fun y ↦ ?_
  rw [euclideanHausdorffMeasure_zero_eq_count,
    Measure.count_apply (hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)),
    ← ENat.card_coe_set_eq, ← Measure.count_univ, ← lintegral_one, lintegral_count]

private lemma rectifiable_pos_neg_integrableOn {k m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))} {J u : EuclideanSpace ℝ (Fin k) → ℝ}
    (hJ_nn : ∀ x, 0 ≤ J x) (hint : IntegrableOn (fun x ↦ u x * J x) E μHE[m]) :
    IntegrableOn (fun x ↦ max (u x) 0 * J x) E μHE[m] ∧
      IntegrableOn (fun x ↦ max (-u x) 0 * J x) E μHE[m] := by
  constructor
  · have hmul : (fun x ↦ max (u x) 0 * J x) = fun x ↦ max (u x * J x) 0 := by
      ext x; rw [max_mul_of_nonneg _ _ (hJ_nn x), zero_mul]
    rw [hmul]; exact hint.pos_part
  · have hmul : (fun x ↦ max (-u x) 0 * J x) = fun x ↦ max (-(u x * J x)) 0 := by
      ext x; rw [max_mul_of_nonneg _ _ (hJ_nn x), zero_mul, neg_mul]
    rw [hmul]; exact hint.neg_part

private theorem rectifiable_areaFormula_integral_nonneg {k m n : ℕ} (hmn : m ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {v : EuclideanSpace ℝ (Fin k) → ℝ} (hv : Measurable v) (hv_nn : ∀ x, 0 ≤ v x)
    (hint : IntegrableOn (fun x ↦ v x * approxTangentialJacobian m φ E x) E μHE[m]) :
    (∀ᵐ y ∂μHE[m], IntegrableOn v (E ∩ φ ⁻¹' {y}) μHE[0]) ∧
      Integrable (fun y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), v x.1) μHE[m] ∧
      ∫ x in E, v x * approxTangentialJacobian m φ E x ∂μHE[m] =
        ∫ y, (∑' x : ↥(E ∩ φ ⁻¹' {y}), v x.1) ∂μHE[m] := by
  have hJ_nn := approxTangentialJacobian_nonneg m φ E
  have hl_eq : (fun x ↦ ENNReal.ofReal (v x * approxTangentialJacobian m φ E x)) =
      fun x ↦ ENNReal.ofReal (approxTangentialJacobian m φ E x) * ENNReal.ofReal (v x) := by
    ext x; rw [mul_comm, ENNReal.ofReal_mul (hJ_nn x)]
  have hl_ne_top :
      (∫⁻ y, ∑' x : ↥(E ∩ φ ⁻¹' {y}), ENNReal.ofReal (v x.1) ∂μHE[m]) ≠ ⊤ := by
    have hco := rectifiable_areaFormula_lintegral hmn hEm hE hφ (ENNReal.measurable_ofReal.comp hv)
    simp only [Function.comp_apply] at hco
    rw [← hco, ← hl_eq]
    have hnn : 0 ≤ᵐ[μHE[m].restrict E] fun x ↦ v x * approxTangentialJacobian m φ E x :=
      Filter.Eventually.of_forall fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)
    exact ((hasFiniteIntegral_iff_ofReal hnn).mp hint.2).ne
  have haem_tsum :=
    aemeasurable_rectifiable_fiber_tsum hEm hE hφ (ENNReal.measurable_ofReal.comp hv)
  have hae_fin : ∀ᵐ y ∂μHE[m], (∑' x : ↥(E ∩ φ ⁻¹' {y}), ENNReal.ofReal (v x.1)) < ⊤ :=
    ae_lt_top' haem_tsum hl_ne_top
  have hae_int : ∀ᵐ y ∂μHE[m], IntegrableOn v (E ∩ φ ⁻¹' {y}) μHE[0] := by
    filter_upwards [hae_fin] with y hy
    have hfib_m : MeasurableSet (E ∩ φ ⁻¹' {y}) :=
      hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)
    rw [IntegrableOn, euclideanHausdorffMeasure_zero_eq_count]
    change IntegrableOn v (E ∩ φ ⁻¹' {y}) Measure.count
    rw [← integrable_indicator_iff hfib_m]
    refine ⟨(hv.indicator hfib_m).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_count]
    have hsub := tsum_subtype (E ∩ φ ⁻¹' {y}) fun x ↦ ‖v x‖ₑ
    have h1 : (∑' x : EuclideanSpace ℝ (Fin k), ‖(E ∩ φ ⁻¹' {y}).indicator v x‖ₑ) =
        ∑' x : EuclideanSpace ℝ (Fin k), (E ∩ φ ⁻¹' {y}).indicator (fun z ↦ ‖v z‖ₑ) x :=
      tsum_congr fun x ↦ by by_cases hx : x ∈ E ∩ φ ⁻¹' {y} <;> simp [hx]
    rw [h1, ← hsub]
    simpa [Real.eNorm_eq_ofReal (hv_nn _)] using hy
  have hae_ofReal :
      ∀ᵐ y ∂μHE[m],
        ENNReal.ofReal (∑' x : ↥(E ∩ φ ⁻¹' {y}), v x.1) =
          ∑' x : ↥(E ∩ φ ⁻¹' {y}), ENNReal.ofReal (v x.1) := by
    filter_upwards [hae_int] with y hy
    have hfib_m : MeasurableSet (E ∩ φ ⁻¹' {y}) :=
      hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)
    rw [← setIntegral_euclideanHausdorffMeasure_zero hfib_m hy,
      ofReal_integral_eq_lintegral_ofReal hy (Filter.Eventually.of_forall fun _ ↦ hv_nn _),
      euclideanHausdorffMeasure_zero_eq_count, ← lintegral_indicator hfib_m, lintegral_count]
    exact (tsum_subtype (E ∩ φ ⁻¹' {y}) fun x ↦ ENNReal.ofReal (v x)).symm
  have hae_toReal :
      (fun y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), v x.1) =ᵐ[μHE[m]]
        fun y ↦ (∑' x : ↥(E ∩ φ ⁻¹' {y}), ENNReal.ofReal (v x.1)).toReal := by
    filter_upwards [hae_ofReal] with y hy
    rw [← hy, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ hv_nn _)]
  have haesm_rhs : AEStronglyMeasurable (fun y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), v x.1) μHE[m] :=
    haem_tsum.ennreal_toReal.aestronglyMeasurable.congr hae_toReal.symm
  have hrhs_int : Integrable (fun y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), v x.1) μHE[m] := by
    refine (lintegral_ofReal_ne_top_iff_integrable haesm_rhs
      (Filter.Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ hv_nn _)).mp ?_
    rwa [lintegral_congr_ae hae_ofReal]
  refine ⟨hae_int, hrhs_int, ?_⟩
  have hofReal_eq :
      ENNReal.ofReal (∫ x in E, v x * approxTangentialJacobian m φ E x ∂μHE[m]) =
        ENNReal.ofReal (∫ y, (∑' x : ↥(E ∩ φ ⁻¹' {y}), v x.1) ∂μHE[m]) := by
    have hco := rectifiable_areaFormula_lintegral hmn hEm hE hφ (ENNReal.measurable_ofReal.comp hv)
    simp only [Function.comp_apply] at hco
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)),
      ofReal_integral_eq_lintegral_ofReal hrhs_int
        (Filter.Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ hv_nn _),
      lintegral_congr_ae hae_ofReal, hl_eq, hco]
  have hl_nn : 0 ≤ ∫ x in E, v x * approxTangentialJacobian m φ E x ∂μHE[m] :=
    setIntegral_nonneg hEm fun x _ ↦ mul_nonneg (hv_nn x) (hJ_nn x)
  have hr_nn : 0 ≤ ∫ y, (∑' x : ↥(E ∩ φ ⁻¹' {y}), v x.1) ∂μHE[m] :=
    integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ hv_nn _
  rw [← ENNReal.toReal_ofReal hl_nn, ← ENNReal.toReal_ofReal hr_nn, hofReal_eq]

private theorem rectifiable_areaFormula_integral_all {k m n : ℕ} (hmn : m ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ u x * approxTangentialJacobian m φ E x) E μHE[m]) :
    (∀ᵐ y ∂μHE[m], IntegrableOn u (E ∩ φ ⁻¹' {y}) μHE[0]) ∧
      Integrable (fun y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), u x.1) μHE[m] ∧
      ∫ x in E, u x * approxTangentialJacobian m φ E x ∂μHE[m] =
        ∫ y, (∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[0]) ∂μHE[m] := by
  obtain ⟨hint_p, hint_n⟩ :=
    rectifiable_pos_neg_integrableOn (approxTangentialJacobian_nonneg m φ E) hint
  have hp := rectifiable_areaFormula_integral_nonneg hmn hEm hE hφ (hu.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_p
  have hn := rectifiable_areaFormula_integral_nonneg hmn hEm hE hφ
    (show Measurable fun x ↦ max (-u x) 0 from hu.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_n
  have hae_int : ∀ᵐ y ∂μHE[m], IntegrableOn u (E ∩ φ ⁻¹' {y}) μHE[0] := by
    filter_upwards [hp.1, hn.1] with y hyp hyn
    have hsub : u = (fun x ↦ max (u x) 0) - fun x ↦ max (-u x) 0 := by
      ext x; simp [max_zero_sub_max_neg_zero_eq_self]
    rw [hsub]
    exact hyp.sub hyn
  refine ⟨hae_int, (hp.2.1.sub hn.2.1).congr ?_, ?_⟩
  · filter_upwards [hp.1, hn.1, hae_int] with y hyp hyn hy
    have hfib_m : MeasurableSet (E ∩ φ ⁻¹' {y}) :=
      hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)
    rw [Pi.sub_apply, ← setIntegral_euclideanHausdorffMeasure_zero hfib_m hyp,
      ← setIntegral_euclideanHausdorffMeasure_zero hfib_m hyn,
      ← setIntegral_euclideanHausdorffMeasure_zero hfib_m hy, ← integral_sub hyp hyn]
    exact setIntegral_congr_fun hfib_m fun x _ ↦ by simp [max_zero_sub_max_neg_zero_eq_self]
  · have hsub : (fun x ↦ u x * approxTangentialJacobian m φ E x) =
        fun x ↦ max (u x) 0 * approxTangentialJacobian m φ E x -
          max (-u x) 0 * approxTangentialJacobian m φ E x := by
      ext x; rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    rw [hsub, integral_sub hint_p hint_n, hp.2.2, hn.2.2, ← integral_sub hp.2.1 hn.2.1]
    refine integral_congr_ae ?_
    filter_upwards [hp.1, hn.1] with y hyp hyn
    have hfib_m : MeasurableSet (E ∩ φ ⁻¹' {y}) :=
      hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)
    rw [← setIntegral_euclideanHausdorffMeasure_zero hfib_m hyp,
      ← setIntegral_euclideanHausdorffMeasure_zero hfib_m hyn, ← integral_sub hyp hyn]
    exact setIntegral_congr_fun hfib_m fun x _ ↦ by simp [max_zero_sub_max_neg_zero_eq_self]

/-- **Theorem 5.1(i) (`\label{Section Generalization}`, `L¹` a.e. fiber integrability)**: if
`m ≤ n` and `u * J_m^E φ ∈ L¹(E, μHE[m])`, then for `μHE[m]`-almost every `y`, `u` is integrable on
`E ∩ φ ⁻¹' {y}` under `μHE[0]`. -/
theorem rectifiable_ae_integrableOn_fiber {k m n : ℕ} (hmn : m ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ u x * approxTangentialJacobian m φ E x) E μHE[m]) :
    ∀ᵐ y ∂μHE[m], IntegrableOn u (E ∩ φ ⁻¹' {y}) μHE[0] :=
  (rectifiable_areaFormula_integral_all hmn hEm hE hφ hu hint).1

/-- **Theorem 5.1(i) (`\label{Section Generalization}`, `L¹` a.e. fiber summability)**: if
`m ≤ n` and `u * J_m^E φ ∈ L¹(E, μHE[m])`, then for `μHE[m]`-almost every `y`, the fiber sum
`∑' x : ↥(E ∩ φ ⁻¹' {y}), u x.1` is `Summable`. -/
theorem rectifiable_ae_summable_fiber {k m n : ℕ} (hmn : m ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ u x * approxTangentialJacobian m φ E x) E μHE[m]) :
    ∀ᵐ y ∂μHE[m], Summable (fun x : ↥(E ∩ φ ⁻¹' {y}) ↦ u x.1) := by
  filter_upwards [rectifiable_ae_integrableOn_fiber hmn hEm hE hφ hu hint] with y hy
  have hfib_m : MeasurableSet (E ∩ φ ⁻¹' {y}) :=
    hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)
  rw [IntegrableOn, euclideanHausdorffMeasure_zero_eq_count] at hy
  change IntegrableOn u (E ∩ φ ⁻¹' {y}) Measure.count at hy
  rw [← integrable_indicator_iff hfib_m] at hy
  have hsum := hasFiniteIntegral_count_iff.mp hy.2
  refine Summable.of_norm ?_
  have hsub := hsum.comp_injective (Subtype.coe_injective (p := fun x ↦ x ∈ E ∩ φ ⁻¹' {y}))
  exact hsub.congr fun x ↦ by simp

/-- **Theorem 5.1(i) (`\label{Section Generalization}`, `L¹` outer integrability of fiber sum)**:
if `m ≤ n` and `u * J_m^E φ ∈ L¹(E, μHE[m])`, then `y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), u x.1` is
`μHE[m]`-integrable. -/
theorem rectifiable_integrable_tsum_fiber {k m n : ℕ} (hmn : m ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ u x * approxTangentialJacobian m φ E x) E μHE[m]) :
    Integrable (fun y ↦ ∑' x : ↥(E ∩ φ ⁻¹' {y}), u x.1) μHE[m] :=
  (rectifiable_areaFormula_integral_all hmn hEm hE hφ hu hint).2.1

/-- **Theorem 5.1(i) (`\label{Section Generalization}`, Bochner `L¹` tangential area formula)**:
if `m ≤ n` and `u * J_m^E φ ∈ L¹(E, μHE[m])`, then
`∫ x in E, u x * J_m^E φ(x) ∂μHE[m] = ∫ y, (∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[0]) ∂μHE[m]`. -/
theorem rectifiable_areaFormula_integral {k m n : ℕ} (hmn : m ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ u x * approxTangentialJacobian m φ E x) E μHE[m]) :
    ∫ x in E, u x * approxTangentialJacobian m φ E x ∂μHE[m] =
      ∫ y, (∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[0]) ∂μHE[m] :=
  (rectifiable_areaFormula_integral_all hmn hEm hE hφ hu hint).2.2

/-- **Theorem 5.1(i) (`\label{Section Generalization}`, Bochner `L¹` area formula, `tsum` form)**:
if `m ≤ n` and `u * J_m^E φ ∈ L¹(E, μHE[m])`, then
`∫ x in E, u x * J_m^E φ(x) ∂μHE[m] = ∫ y, (∑' x : ↥(E ∩ φ ⁻¹' {y}), u x.1) ∂μHE[m]`. -/
theorem rectifiable_areaFormula_integral_eq_integral_tsum {k m n : ℕ} (hmn : m ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ u x * approxTangentialJacobian m φ E x) E μHE[m]) :
    ∫ x in E, u x * approxTangentialJacobian m φ E x ∂μHE[m] =
      ∫ y, (∑' x : ↥(E ∩ φ ⁻¹' {y}), u x.1) ∂μHE[m] := by
  rw [rectifiable_areaFormula_integral hmn hEm hE hφ hu hint]
  refine integral_congr_ae ?_
  filter_upwards [rectifiable_ae_integrableOn_fiber hmn hEm hE hφ hu hint] with y hy
  have hfib_m : MeasurableSet (E ∩ φ ⁻¹' {y}) :=
    hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)
  exact setIntegral_euclideanHausdorffMeasure_zero hfib_m hy

/-- **Theorem 5.1(ii) (`\label{Section Generalization}`, weighted tangential coarea formula)**: for
`m ≥ n`, a Borel countably `m`-rectifiable set `E ⊆ EuclideanSpace ℝ (Fin k)` with locally finite
`μHE[m].restrict E` measure, locally Lipschitz `φ`, and Borel measurable `u`,
`∫⁻ x in E, ENNReal.ofReal (J_n^E φ(x)) * u x ∂μHE[m] =
  ∫⁻ y, ∫⁻ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]`. -/
theorem rectifiable_coareaFormula_lintegral {k m n : ℕ} (hnm : n ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x in E, ENNReal.ofReal (approxTangentialCojacobian m φ E x) * u x ∂μHE[m] =
      ∫⁻ y, ∫⁻ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n] := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ m := by
    simpa only [finrank_euclideanSpace_fin] using hnm
  have hpiece (N : ℕ) :
      (∫⁻ x in E, ENNReal.ofReal (approxTangentialCojacobian m φ E x) *
        ((ballNat k N).indicator u x) ∂μHE[m]) =
        ∫⁻ y, ∫⁻ x in (E ∩ ballNat k N) ∩ φ ⁻¹' {y}, u x ∂μHE[m - n] := by
    obtain ⟨K, hlip_on⟩ := locallyLipschitzOn_inter_ballNat (E := E) hφ N
    have hlf_piece := isLocallyFiniteMeasure_inter_ballNat (m := m) (E := E) N
    have hco := lintegral_approxTangentialCojacobian_mul_eq_lintegral_setLIntegral_fiber
      hdim (hEm.inter (ballNat_measurableSet k N)) (hE.mono inter_subset_left) hlip_on hu
    simp only [finrank_euclideanSpace_fin] at hco
    have hlhs_eq := rectifiable_setLIntegral_piece_eq (m := m) hEm
      (approxTangentialCojacobian m φ) u (N := N)
      fun _ hx ↦ approxTangentialCojacobian_congr_of_open Metric.isOpen_ball hx
    exact hlhs_eq.trans hco
  have hlhs_sup := rectifiable_setLIntegral_ballNat_sup
    (aemeasurable_approxTangentialCojacobian_restrict hEm hE hφ) hu
  have hmono_rhs :
      Monotone (fun N y ↦ ∫⁻ x in (E ∩ ballNat k N) ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]) :=
    fun _ _ hij _ ↦ lintegral_mono_set
      (inter_subset_inter_left _ (inter_subset_inter_right _ (ballNat_monotone k hij)))
  have hrhs_sup :
      (⨆ N : ℕ, ∫⁻ y, ∫⁻ x in (E ∩ ballNat k N) ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]) =
        ∫⁻ y, ∫⁻ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n] := by
    have hlf_N (N : ℕ) := isLocallyFiniteMeasure_inter_ballNat (m := m) (E := E) N
    rw [← lintegral_iSup'
      (fun N ↦ @aemeasurable_rectifiable_fiber_setLIntegral k m n hnm (E ∩ ballNat k N)
        (hEm.inter (ballNat_measurableSet k N)) (hE.mono inter_subset_left) (hlf_N N) φ hφ u hu)
      (Filter.Eventually.of_forall fun _ i j hij ↦ hmono_rhs hij _)]
    simp_rw [iSup_setLIntegral_fiber_ballNat hEm hφ hu]
  calc (∫⁻ x in E, ENNReal.ofReal (approxTangentialCojacobian m φ E x) * u x ∂μHE[m])
      = ⨆ N : ℕ, ∫⁻ x in E, ENNReal.ofReal (approxTangentialCojacobian m φ E x) *
          ((ballNat k N).indicator u x) ∂μHE[m] := hlhs_sup.symm
    _ = ⨆ N : ℕ, ∫⁻ y, ∫⁻ x in (E ∩ ballNat k N) ∩ φ ⁻¹' {y}, u x ∂μHE[m - n] := by
          simp_rw [hpiece]
    _ = ∫⁻ y, ∫⁻ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n] := hrhs_sup

/-- **Theorem 5.1(ii) (`\label{Section Generalization}`, unweighted tangential coarea formula)**:
`∫⁻ x in E, ENNReal.ofReal (J_n^E φ(x)) ∂μHE[m] = ∫⁻ y, μHE[m - n] (E ∩ φ ⁻¹' {y})`. -/
theorem rectifiable_coareaFormula_measure {k m n : ℕ} (hnm : n ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ) :
    ∫⁻ x in E, ENNReal.ofReal (approxTangentialCojacobian m φ E x) ∂μHE[m] =
      ∫⁻ y, μHE[m - n] (E ∩ φ ⁻¹' {y}) := by
  have h1 := rectifiable_coareaFormula_lintegral hnm hEm hE hφ (u := 1) measurable_one
  simp only [Pi.one_apply, mul_one] at h1
  rw [h1]
  refine lintegral_congr fun y ↦ ?_
  rw [setLIntegral_one]

private theorem rectifiable_coareaFormula_integral_nonneg {k m n : ℕ} (hnm : n ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {v : EuclideanSpace ℝ (Fin k) → ℝ} (hv : Measurable v) (hv_nn : ∀ x, 0 ≤ v x)
    (hint : IntegrableOn (fun x ↦ v x * approxTangentialCojacobian m φ E x) E μHE[m]) :
    (∀ᵐ y, IntegrableOn v (E ∩ φ ⁻¹' {y}) μHE[m - n]) ∧
      Integrable (fun y ↦ ∫ x in E ∩ φ ⁻¹' {y}, v x ∂μHE[m - n]) ∧
      ∫ x in E, v x * approxTangentialCojacobian m φ E x ∂μHE[m] =
        ∫ y, (∫ x in E ∩ φ ⁻¹' {y}, v x ∂μHE[m - n]) := by
  have hJ_nn := approxTangentialCojacobian_nonneg m φ E
  have hl_eq : (fun x ↦ ENNReal.ofReal (v x * approxTangentialCojacobian m φ E x)) =
      fun x ↦ ENNReal.ofReal (approxTangentialCojacobian m φ E x) * ENNReal.ofReal (v x) := by
    ext x; rw [mul_comm, ENNReal.ofReal_mul (hJ_nn x)]
  have hl_ne_top :
      (∫⁻ y, ∫⁻ x in E ∩ φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[m - n]) ≠ ⊤ := by
    have hco :=
      rectifiable_coareaFormula_lintegral hnm hEm hE hφ (ENNReal.measurable_ofReal.comp hv)
    simp only [Function.comp_apply] at hco
    rw [← hco, ← hl_eq]
    have hnn : 0 ≤ᵐ[μHE[m].restrict E] fun x ↦ v x * approxTangentialCojacobian m φ E x :=
      Filter.Eventually.of_forall fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)
    exact ((hasFiniteIntegral_iff_ofReal hnn).mp hint.2).ne
  have haem_fib :=
    aemeasurable_rectifiable_fiber_setLIntegral hnm hEm hE hφ (ENNReal.measurable_ofReal.comp hv)
  have hae_fin : ∀ᵐ y, (∫⁻ x in E ∩ φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[m - n]) < ⊤ :=
    ae_lt_top' haem_fib hl_ne_top
  have hae_int : ∀ᵐ y, IntegrableOn v (E ∩ φ ⁻¹' {y}) μHE[m - n] := by
    filter_upwards [hae_fin] with y hy
    exact (lintegral_ofReal_ne_top_iff_integrable hv.aestronglyMeasurable
      (Filter.Eventually.of_forall hv_nn)).mp hy.ne
  have hae_ofReal :
      ∀ᵐ y, ENNReal.ofReal (∫ x in E ∩ φ ⁻¹' {y}, v x ∂μHE[m - n]) =
        ∫⁻ x in E ∩ φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[m - n] := by
    filter_upwards [hae_int] with y hy
    exact ofReal_integral_eq_lintegral_ofReal hy (Filter.Eventually.of_forall fun _ ↦ hv_nn _)
  have hae_toReal :
      (fun y ↦ ∫ x in E ∩ φ ⁻¹' {y}, v x ∂μHE[m - n]) =ᵐ[volume]
        fun y ↦ (∫⁻ x in E ∩ φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[m - n]).toReal := by
    filter_upwards [hae_ofReal] with y hy
    rw [← hy, ENNReal.toReal_ofReal (setIntegral_nonneg
      (hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable))
      fun x _ ↦ hv_nn x)]
  have haesm_rhs :
      AEStronglyMeasurable (fun y ↦ ∫ x in E ∩ φ ⁻¹' {y}, v x ∂μHE[m - n]) volume :=
    haem_fib.ennreal_toReal.aestronglyMeasurable.congr hae_toReal.symm
  have hrhs_int : Integrable (fun y ↦ ∫ x in E ∩ φ ⁻¹' {y}, v x ∂μHE[m - n]) := by
    refine (lintegral_ofReal_ne_top_iff_integrable haesm_rhs
      (Filter.Eventually.of_forall fun y ↦ setIntegral_nonneg
        (hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable))
        fun x _ ↦ hv_nn x)).mp ?_
    rwa [lintegral_congr_ae hae_ofReal]
  refine ⟨hae_int, hrhs_int, ?_⟩
  have hofReal_eq :
      ENNReal.ofReal (∫ x in E, v x * approxTangentialCojacobian m φ E x ∂μHE[m]) =
        ENNReal.ofReal (∫ y, (∫ x in E ∩ φ ⁻¹' {y}, v x ∂μHE[m - n])) := by
    have hco :=
      rectifiable_coareaFormula_lintegral hnm hEm hE hφ (ENNReal.measurable_ofReal.comp hv)
    simp only [Function.comp_apply] at hco
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)),
      ofReal_integral_eq_lintegral_ofReal hrhs_int (Filter.Eventually.of_forall fun y ↦
        setIntegral_nonneg
          (hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable))
          fun x _ ↦ hv_nn x),
      lintegral_congr_ae hae_ofReal, hl_eq, hco]
  have hl_nn : 0 ≤ ∫ x in E, v x * approxTangentialCojacobian m φ E x ∂μHE[m] :=
    setIntegral_nonneg hEm fun x _ ↦ mul_nonneg (hv_nn x) (hJ_nn x)
  have hr_nn : 0 ≤ ∫ y, (∫ x in E ∩ φ ⁻¹' {y}, v x ∂μHE[m - n]) :=
    integral_nonneg fun y ↦ setIntegral_nonneg
      (hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)) fun x _ ↦ hv_nn x
  rw [← ENNReal.toReal_ofReal hl_nn, ← ENNReal.toReal_ofReal hr_nn, hofReal_eq]

private theorem rectifiable_coareaFormula_integral_all {k m n : ℕ} (hnm : n ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ u x * approxTangentialCojacobian m φ E x) E μHE[m]) :
    (∀ᵐ y, IntegrableOn u (E ∩ φ ⁻¹' {y}) μHE[m - n]) ∧
      Integrable (fun y ↦ ∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]) ∧
      ∫ x in E, u x * approxTangentialCojacobian m φ E x ∂μHE[m] =
        ∫ y, ∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n] := by
  obtain ⟨hint_p, hint_n⟩ :=
    rectifiable_pos_neg_integrableOn (approxTangentialCojacobian_nonneg m φ E) hint
  have hp := rectifiable_coareaFormula_integral_nonneg hnm hEm hE hφ (hu.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_p
  have hn := rectifiable_coareaFormula_integral_nonneg hnm hEm hE hφ
    (show Measurable fun x ↦ max (-u x) 0 from hu.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_n
  refine ⟨?_, (hp.2.1.sub hn.2.1).congr ?_, ?_⟩
  · filter_upwards [hp.1, hn.1] with y hyp hyn
    have hsub : u = (fun x ↦ max (u x) 0) - fun x ↦ max (-u x) 0 := by
      ext x; simp [max_zero_sub_max_neg_zero_eq_self]
    rw [hsub]; exact hyp.sub hyn
  · filter_upwards [hp.1, hn.1] with y hyp hyn
    have hfib_m : MeasurableSet (E ∩ φ ⁻¹' {y}) :=
      hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)
    rw [Pi.sub_apply, ← integral_sub hyp hyn]
    exact setIntegral_congr_fun hfib_m fun x _ ↦ by simp [max_zero_sub_max_neg_zero_eq_self]
  · have hsub : (fun x ↦ u x * approxTangentialCojacobian m φ E x) =
        fun x ↦ max (u x) 0 * approxTangentialCojacobian m φ E x -
          max (-u x) 0 * approxTangentialCojacobian m φ E x := by
      ext x; rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    rw [hsub, integral_sub hint_p hint_n, hp.2.2, hn.2.2, ← integral_sub hp.2.1 hn.2.1]
    refine integral_congr_ae ?_
    filter_upwards [hp.1, hn.1] with y hyp hyn
    have hfib_m : MeasurableSet (E ∩ φ ⁻¹' {y}) :=
      hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)
    rw [← integral_sub hyp hyn]
    exact setIntegral_congr_fun hfib_m fun x _ ↦ by simp [max_zero_sub_max_neg_zero_eq_self]

/-- **Theorem 5.1(ii) (`\label{Section Generalization}`, `L¹` a.e. fiber integrability)**: if
`n ≤ m` and `u * J_n^E φ ∈ L¹(E, μHE[m])`, then for almost every `y`, `u` is integrable on
`E ∩ φ ⁻¹' {y}` under `μHE[m - n]`. -/
theorem rectifiable_ae_integrableOn_fiber_coarea {k m n : ℕ} (hnm : n ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ u x * approxTangentialCojacobian m φ E x) E μHE[m]) :
    ∀ᵐ y, IntegrableOn u (E ∩ φ ⁻¹' {y}) μHE[m - n] :=
  (rectifiable_coareaFormula_integral_all hnm hEm hE hφ hu hint).1

/-- **Theorem 5.1(ii) (`\label{Section Generalization}`, `L¹` outer integrability)**: if `n ≤ m`
and `u * J_n^E φ ∈ L¹(E, μHE[m])`, then `y ↦ ∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]` is
integrable. -/
theorem rectifiable_integrable_fiber_setIntegral_coarea {k m n : ℕ} (hnm : n ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ u x * approxTangentialCojacobian m φ E x) E μHE[m]) :
    Integrable (fun y ↦ ∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]) :=
  (rectifiable_coareaFormula_integral_all hnm hEm hE hφ hu hint).2.1

/-- **Theorem 5.1(ii) (`\label{Section Generalization}`, Bochner `L¹` tangential coarea formula)**:
if `n ≤ m` and `u * J_n^E φ ∈ L¹(E, μHE[m])`, then
`∫ x in E, u x * J_n^E φ(x) ∂μHE[m] = ∫ y, ∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n]`. -/
theorem rectifiable_coareaFormula_integral {k m n : ℕ} (hnm : n ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E)
    (hE : TauCeti.CountablyRectifiable m E) [IsLocallyFiniteMeasure (μHE[m].restrict E)]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ u x * approxTangentialCojacobian m φ E x) E μHE[m]) :
    ∫ x in E, u x * approxTangentialCojacobian m φ E x ∂μHE[m] =
      ∫ y, ∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[m - n] :=
  (rectifiable_coareaFormula_integral_all hnm hEm hE hφ hu hint).2.2

end TangentialAreaCoarea

end Papers.arxiv_2110_01441
