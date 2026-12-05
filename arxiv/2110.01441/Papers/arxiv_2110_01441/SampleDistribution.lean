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

public import Papers.arxiv_2110_01441.AreaCoarea
public import Papers.arxiv_2110_01441.Preliminaries

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Function.Coarea.Measurability
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Sample Distribution Theory via the Area and Coarea Formulas

This module formalizes Remark 3.5 (`\label{oss J>0}`) and Section 4 (`\label{Section Distribution}`)
of Luigi Negro, *"Sample distribution theory using Coarea Formula"* (`arXiv:2110.01441`), deriving
explicit probability density functions for pushforward statistics `Y = φ ∘ X` of an absolutely
continuous random vector `X : Ω → EuclideanSpace ℝ (Fin k)`:

1. **Fiber non-degeneracy (`\label{oss J>0}`, Remark 3.5(i)–(ii))**:
   * For `k ≤ n` and `φ` locally Lipschitz, `J_k φ(x) > 0` for all `x ∈ φ ⁻¹' {y}` for
     `μHE[k]`-almost every `y` (`ae_mJacobian_pos_on_fiber_of_le`).
   * For `k ≥ n` and `φ` locally Lipschitz, `J_n φ(x) > 0` for `μHE[k - n]`-almost every
     `x ∈ φ ⁻¹' {y}` for `volume`-almost every `y` (`ae_mJacobian_pos_on_fiber_of_ge`).
2. **Case `k ≤ n` (`\label{teo k<n}`, Theorem 4.1 & Remark 4.2)**:
   * `imageDensityOfLe φ f_X y` gives the fiber-sum density `∑_{φ(x) = y} f_X(x) / J_k φ(x)` for
     `y ∈ range φ` and `0` otherwise.
   * `map_hasMeasureDensity_of_le` (Remark 4.6(i)) and `distribution_hasMeasureDensity_of_le`
     (Theorem 4.1) prove `P.map (φ ∘ X) ≪ μHE[k]` with Radon–Nikodym derivative
     `imageDensityOfLe φ f_X`.
   * `imageDensityOfLe_ae_eq_tsum_partition` proves the countable piecewise-injective partition
     expansion `∑_i f_X(φ_i⁻¹(y)) / J_k φ(φ_i⁻¹(y))`.
   * `sigmaFinite_euclideanHausdorffMeasure_restrict_range` establishes Remark 4.2 (`σ`-finiteness
     of `μHE[k]` restricted to `range φ`).
3. **Square case `k = n` (`\label{teo k=n}`, Corollary 4.3)**:
   * `distribution_isAbsCont_of_eq` shows `Y = φ ∘ X` is an absolutely continuous random vector
     with density `∑_{φ(x) = y} f_X(x) / |det Dφ(x)|`.
4. **Submersive case `k ≥ n` (`\label{teo k>n}`, Theorem 4.4 & Remark 4.6(ii))**:
   * `imageDensityOfGe φ f_X y` gives the Hausdorff fiber-integral density
     `∫_{φ⁻¹(y)} (f_X(x) / J_n φ(x)) dμHE[k - n](x)` for `y ∈ range φ` and `0` otherwise.
   * `map_hasMeasureDensity_of_ge` and `distribution_isAbsCont_of_ge` prove `Y = φ ∘ X` is an
     absolutely continuous random vector with density `imageDensityOfGe φ f_X`.
5. **Scalar statistic case `n = 1` (`\label{teo k>1}`, Corollary 4.5)**:
   * `realImageDensityOfGe φ f_X y` and `distribution_isAbsContRealRV_of_ge` specialize Theorem 4.4
     to real-valued statistics `φ : EuclideanSpace ℝ (Fin k) → ℝ` with `‖fderiv ℝ φ x‖`.

## Main declarations

* `Papers.arxiv_2110_01441.ae_mJacobian_pos_on_fiber_of_le`
* `Papers.arxiv_2110_01441.ae_mJacobian_pos_on_fiber_of_ge`
* `Papers.arxiv_2110_01441.imageDensityOfLe`
* `Papers.arxiv_2110_01441.distribution_hasMeasureDensity_of_le`
* `Papers.arxiv_2110_01441.imageDensityOfLe_ae_eq_tsum_partition`
* `Papers.arxiv_2110_01441.distribution_isAbsCont_of_eq`
* `Papers.arxiv_2110_01441.imageDensityOfGe`
* `Papers.arxiv_2110_01441.distribution_isAbsCont_of_ge`
* `Papers.arxiv_2110_01441.realImageDensityOfGe`
* `Papers.arxiv_2110_01441.distribution_isAbsContRealRV_of_ge`

## Source correspondence

* `SamplingDistrTheory.tex` (Remark 3.5 `\label{oss J>0}`, lines
  413–440; Section 4 `\label{Section Distribution}`, lines 441–571: Theorem 4.1 `\label{teo k<n}`,
  Remark 4.2, Corollary 4.3 `\label{teo k=n}`, Theorem 4.4 `\label{teo k>n}`, Corollary 4.5
  `\label{teo k>1}`, Remark 4.6).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_01441

/-! ### 1. Measurability Helpers & Remark 3.5 (`\label{oss J>0}`): Fiberwise Jacobian Positivity -/

section FiberJacobianPositivity

private lemma measurable_mJacobian_fin_source {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    Measurable (mJacobian k φ) := by
  have heq : mJacobian k φ = fun x ↦ (fderiv ℝ φ x).normDet :=
    funext (mJacobian_fin_source_eq_normDet φ)
  rw [heq]
  exact ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ φ)

private lemma measurable_mJacobian_fin_target {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    Measurable (mJacobian n φ) := by
  have heq : mJacobian n φ = fun x ↦ (fderiv ℝ φ x).adjoint.normDet :=
    funext (mJacobian_fin_target_eq_adjoint_normDet φ)
  rw [heq]
  exact ContinuousLinearMap.continuous_normDet.measurable.comp
    (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ φ))

private lemma aemeasurable_fiber_measure_zero_dim {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E) :
    AEMeasurable (fun y ↦ μHE[0] (E ∩ φ ⁻¹' {y})) μHE[k] := by
  refine (aemeasurable_tsum_fiber_of_locallyLipschitz hφ (measurable_one.indicator hEm)).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [euclideanHausdorffMeasure_zero_eq_count,
    Measure.count_apply (hEm.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)),
    ← ENat.card_coe_set_eq, ← Measure.count_univ, ← lintegral_one, lintegral_count]
  let S : Set ↥(φ ⁻¹' {y}) := {x | x.1 ∈ E}
  let e : ↥(E ∩ φ ⁻¹' {y}) ≃ ↥S :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub := tsum_subtype S (fun _ : ↥(φ ⁻¹' {y}) ↦ (1 : ℝ≥0∞))
  change (∑' x : ↥(φ ⁻¹' {y}), S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) = _
  rw [← hsub]
  exact (e.tsum_eq (fun _ : ↥S ↦ (1 : ℝ≥0∞))).symm

private lemma aemeasurable_fiber_measure_sub {k n : ℕ} (hkn : n ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hEm : MeasurableSet E) :
    AEMeasurable (fun y ↦ μHE[k - n] (E ∩ φ ⁻¹' {y})) volume := by
  refine (aemeasurable_fiber_setLIntegral_of_locallyLipschitz hkn hφ
    (measurable_one.indicator hEm)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [lintegral_indicator hEm, Measure.restrict_restrict hEm]
  simp only [Pi.one_apply, setLIntegral_const, one_mul]

private lemma ae_disjoint_fiber_of_volume_null {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {N : Set (EuclideanSpace ℝ (Fin k))} (hN : volume N = 0) :
    ∃ N' : Set (EuclideanSpace ℝ (Fin k)), N ⊆ N' ∧ MeasurableSet N' ∧
      ∀ᵐ y ∂μHE[k], N' ∩ φ ⁻¹' {y} = ∅ := by
  obtain ⟨N', hN'_sub, hN'_meas, hN'_null⟩ := exists_measurable_superset_of_null hN
  refine ⟨N', hN'_sub, hN'_meas, ?_⟩
  have harea0 := areaFormula_measure_of_locallyLipschitz hφ hN'_meas
  have hlhs0 : (∫⁻ x in N', ENNReal.ofReal (mJacobian k φ x)) = 0 :=
    setLIntegral_measure_zero N' (fun x ↦ ENNReal.ofReal (mJacobian k φ x)) hN'_null
  rw [hlhs0] at harea0
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) := {y | 1 ≤ μHE[0] (N' ∩ φ ⁻¹' {y})}
  have hsub : {y | N' ∩ φ ⁻¹' {y} ≠ ∅} ⊆ S₀ := by
    intro y hy
    rw [mem_ofPred_eq] at hy
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hy
    rw [mem_ofPred_eq, euclideanHausdorffMeasure_zero_eq_count]
    calc (1 : ℝ≥0∞) = Measure.count ({x} : Set (EuclideanSpace ℝ (Fin k))) :=
          (Measure.count_singleton x).symm
      _ ≤ Measure.count (N' ∩ φ ⁻¹' {y}) := measure_mono (singleton_subset_iff.mpr hx)
  have hnull1 : μHE[k] S₀ = 0 := by
    have hmarkov := mul_meas_ge_le_lintegral₀ (aemeasurable_fiber_measure_zero_dim hφ hN'_meas) 1
    rw [one_mul, ← harea0] at hmarkov
    exact nonpos_iff_eq_zero.mp hmarkov
  rw [ae_iff]
  exact measure_mono_null hsub hnull1

/-- **Remark 3.5(i) (`\label{oss J>0}`)**: for any locally Lipschitz map
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)`, for `μHE[k]`-almost every `y`, every
point `x ∈ φ ⁻¹' {y}` has strictly positive `k`-Jacobian `0 < mJacobian k φ x`. -/
theorem ae_mJacobian_pos_on_fiber_of_le {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ) :
    ∀ᵐ y ∂μHE[k], ∀ x ∈ φ ⁻¹' {y}, 0 < mJacobian k φ x := by
  let Z : Set (EuclideanSpace ℝ (Fin k)) := {x | mJacobian k φ x = 0}
  have hZm : MeasurableSet Z := (measurable_mJacobian_fin_source φ) (measurableSet_singleton 0)
  have harea := areaFormula_measure_of_locallyLipschitz hφ hZm
  have hzero_lhs : (∫⁻ x in Z, ENNReal.ofReal (mJacobian k φ x)) = 0 := by
    refine setLIntegral_eq_zero hZm fun x hx ↦ ?_
    have hx0 : mJacobian k φ x = 0 := hx
    simp [hx0]
  rw [hzero_lhs] at harea
  let S : Set (EuclideanSpace ℝ (Fin n)) := {y | 1 ≤ μHE[0] (Z ∩ φ ⁻¹' {y})}
  have hsub : {y | ¬ ∀ x ∈ φ ⁻¹' {y}, 0 < mJacobian k φ x} ⊆ S := by
    intro y hy
    push Not at hy
    obtain ⟨x, hxy, hxle⟩ := hy
    have hx0 : mJacobian k φ x = 0 := le_antisymm hxle (mJacobian_nonneg k φ x)
    have hmem : x ∈ Z ∩ φ ⁻¹' {y} := ⟨hx0, hxy⟩
    rw [mem_ofPred_eq, euclideanHausdorffMeasure_zero_eq_count]
    calc (1 : ℝ≥0∞) = Measure.count ({x} : Set (EuclideanSpace ℝ (Fin k))) :=
          (Measure.count_singleton x).symm
      _ ≤ Measure.count (Z ∩ φ ⁻¹' {y}) := measure_mono (singleton_subset_iff.mpr hmem)
  have hnull1 : μHE[k] S = 0 := by
    have hmarkov := mul_meas_ge_le_lintegral₀ (aemeasurable_fiber_measure_zero_dim hφ hZm) 1
    rw [one_mul, ← harea] at hmarkov
    exact nonpos_iff_eq_zero.mp hmarkov
  rw [ae_iff]
  exact measure_mono_null hsub hnull1

/-- **Remark 3.5(ii) (`\label{oss J>0}`)**: for any locally Lipschitz map
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` with `k ≥ n`, for `volume`-almost every
`y`, we have `0 < mJacobian n φ x` for `μHE[k - n]`-almost every `x ∈ φ ⁻¹' {y}`. -/
theorem ae_mJacobian_pos_on_fiber_of_ge {k n : ℕ} (hkn : n ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ) :
    ∀ᵐ y ∂volume, ∀ᵐ x ∂(μHE[k - n].restrict (φ ⁻¹' {y})), 0 < mJacobian n φ x := by
  let Z : Set (EuclideanSpace ℝ (Fin k)) := {x | mJacobian n φ x = 0}
  have hZm : MeasurableSet Z := (measurable_mJacobian_fin_target φ) (measurableSet_singleton 0)
  have hco := coareaFormula_measure_of_locallyLipschitz hkn hφ hZm
  have hzero_lhs : (∫⁻ x in Z, ENNReal.ofReal (mJacobian n φ x)) = 0 := by
    refine setLIntegral_eq_zero hZm fun x hx ↦ ?_
    have hx0 : mJacobian n φ x = 0 := hx
    simp [hx0]
  rw [hzero_lhs] at hco
  have hnull_m (m : ℕ) :
      volume {y | (1 / ((m : ℝ≥0∞) + 1)) ≤ μHE[k - n] (Z ∩ φ ⁻¹' {y})} = 0 := by
    have hpos : (1 / ((m : ℝ≥0∞) + 1)) ≠ 0 := by simp
    have hmarkov := mul_meas_ge_le_lintegral₀ (aemeasurable_fiber_measure_sub hkn hφ hZm)
      (1 / ((m : ℝ≥0∞) + 1))
    rw [← hco] at hmarkov
    exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hmarkov)).resolve_left hpos
  have hnull_union : volume {y | μHE[k - n] (Z ∩ φ ⁻¹' {y}) ≠ 0} = 0 := by
    have hsub : {y | μHE[k - n] (Z ∩ φ ⁻¹' {y}) ≠ 0} ⊆
        ⋃ m : ℕ, {y | (1 / ((m : ℝ≥0∞) + 1)) ≤ μHE[k - n] (Z ∩ φ ⁻¹' {y})} := by
      intro y hy
      rw [mem_ofPred_eq] at hy
      obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hy
      refine mem_iUnion.mpr ⟨m, ?_⟩
      rw [mem_ofPred_eq]
      have hinv_le : (1 / ((m : ℝ≥0∞) + 1)) ≤ (m : ℝ≥0∞)⁻¹ := by
        rw [one_div]
        exact ENNReal.inv_le_inv.mpr le_self_add
      exact hinv_le.trans hm.le
    exact measure_mono_null hsub (measure_iUnion_null hnull_m)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull_union] with y hy
  simp only [not_not] at hy
  rw [ae_iff, Measure.restrict_apply'
    ((measurableSet_singleton y).preimage hφ.continuous.measurable)]
  have hset : {x | ¬ 0 < mJacobian n φ x} ∩ φ ⁻¹' {y} = Z ∩ φ ⁻¹' {y} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, not_lt, Z]
    exact ⟨fun ⟨hle, hxy⟩ ↦ ⟨le_antisymm hle (mJacobian_nonneg n φ x), hxy⟩,
      fun ⟨heq, hxy⟩ ↦ ⟨le_of_eq heq, hxy⟩⟩
  rwa [hset]

end FiberJacobianPositivity

/-! ### 2. Case `k ≤ n`: Theorem 4.1 (`\label{teo k<n}`), Remark 4.2, and Corollary 4.3 -/

section CaseLe

/-- Explicit pushforward density function `f_Y(y) = ∑_{φ(x) = y} f_X(x) / J_k φ(x)` for
`y ∈ range φ` and `0` otherwise (`SamplingDistrTheory.tex`, Theorem 4.1 `\label{teo k<n}`). -/
def imageDensityOfLe {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if y ∈ range φ then
    ENNReal.toReal (∑' x : ↥(φ ⁻¹' {y}), ENNReal.ofReal (f_X x / mJacobian k φ x))
  else 0

/-- Definitional unfolding of `imageDensityOfLe`. -/
theorem imageDensityOfLe_def {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    imageDensityOfLe φ f_X y = by
      classical
      exact if y ∈ range φ then
        ENNReal.toReal (∑' x : ↥(φ ⁻¹' {y}), ENNReal.ofReal (f_X x / mJacobian k φ x))
      else 0 :=
  by rfl

/-- `imageDensityOfLe` is everywhere nonnegative. -/
theorem imageDensityOfLe_nonneg {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ imageDensityOfLe φ f_X y := by
  dsimp only [imageDensityOfLe]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `imageDensityOfLe` vanishes outside `range φ`. -/
theorem imageDensityOfLe_eq_zero_of_notMem_range {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ range φ) :
    imageDensityOfLe φ f_X y = 0 := by
  dsimp only [imageDensityOfLe]
  split_ifs
  rfl

/-- **Remark 4.2 (`\label{Section Distribution}`, line 492)**: for any locally Lipschitz map
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)`, the restriction
`μHE[k].restrict (range φ)` is `σ`-finite. -/
theorem sigmaFinite_euclideanHausdorffMeasure_restrict_range {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ) :
    SigmaFinite (μHE[k].restrict (range φ)) := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun N ↦ Metric.closedBall 0 (N + 1 : ℝ)
  have hcov_eq : range φ = ⋃ N : ℕ, φ '' B N := by
    ext y
    simp only [mem_range, mem_iUnion]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine ⟨N, x, ?_, rfl⟩
      simp only [B, Metric.mem_closedBall, dist_zero_right]
      exact hN.le.trans (by linarith)
    · rintro ⟨N, x, -, rfl⟩
      exact ⟨x, rfl⟩
  have hrange_m : MeasurableSet (range φ) := by
    rw [hcov_eq]
    exact MeasurableSet.iUnion fun N ↦
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) (N + 1 : ℝ)).image
        hφ.continuous).isClosed.measurableSet
  have hfin (N : ℕ) : (μHE[k].restrict (range φ)) (φ '' B N) < ⊤ := by
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    obtain ⟨K, ψ, hLip, hEqOn, -⟩ := exists_lipschitzWith_eqOn_closedBall hφ (N + 1 : ℝ)
    have himg : φ '' B N = ψ '' B N := hEqOn.symm.image_eq
    rw [himg]
    have hle := hLip.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ k) (B N)
    have hvol : μHE[k] (B N) < ⊤ := by
      rw [euclideanHausdorffMeasure_fin_eq_volume]
      exact measure_closedBall_lt_top
    have hvol_pos : (0 : ℝ≥0∞) < μHE[k] (B N) := by
      rw [euclideanHausdorffMeasure_fin_eq_volume]
      exact (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin k))) 0
        (by positivity : (0 : ℝ) < N + 1)).trans_le (measure_mono Metric.ball_subset_closedBall)
    rw [Measure.euclideanHausdorffMeasure_def (X := EuclideanSpace ℝ (Fin k)) k] at hvol hvol_pos
    rw [Measure.euclideanHausdorffMeasure_def (X := EuclideanSpace ℝ (Fin n)) k]
    simp only [smul_apply, ENNReal.smul_def] at hvol hvol_pos ⊢
    have hH_fin : μH[k] (B N) < ⊤ :=
      ((ENNReal.mul_lt_top_iff.mp hvol).resolve_right (fun h ↦ by
        rcases h with h1 | h2
        · rw [h1, zero_smul] at hvol_pos
          exact lt_irrefl 0 hvol_pos
        · rw [h2, smul_zero] at hvol_pos
          exact lt_irrefl 0 hvol_pos)).2
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    refine lt_of_le_of_lt hle (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg k) ENNReal.coe_ne_top) hH_fin)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    Nat.rec (range φ)ᶜ (fun N _ ↦ φ '' B N)
  refine ⟨⟨S, fun _ ↦ mem_univ _, fun i ↦ ?_, ?_⟩⟩
  · cases i with
    | zero =>
      simp [S, Measure.restrict_apply hrange_m.compl]
    | succ N => exact hfin N
  · ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hy : y ∈ range φ
    · rw [hcov_eq] at hy
      obtain ⟨N, hN⟩ := mem_iUnion.mp hy
      exact ⟨N + 1, hN⟩
    · exact ⟨0, hy⟩

/-- **Remark 4.6(i) / Theorem 4.1 (`\label{teo k<n}`, finite-measure pushforward form)**: if `μ`
is a finite measure on `EuclideanSpace ℝ (Fin k)` with Lebesgue density `f_X` and `φ` is locally
Lipschitz with `0 < J_k φ(x)` Lebesgue-almost everywhere, then `Measure.map φ μ` has density
`imageDensityOfLe φ f_X` with respect to `μHE[k]`. -/
theorem map_hasMeasureDensity_of_le {k n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure μ]
    {f_X : EuclideanSpace ℝ (Fin k) → ℝ} (hμ : HasMeasureDensity μ volume f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂volume, 0 < mJacobian k φ x) :
    HasMeasureDensity (Measure.map φ μ) μHE[k] (imageDensityOfLe φ f_X) := by
  let g_X : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ max (hμ.1.mk f_X x) 0
  have hg_meas : Measurable g_X := hμ.1.measurable_mk.max measurable_const
  have hg_ae : g_X =ᵐ[volume] f_X := by
    filter_upwards [hμ.1.ae_eq_mk, hμ.2.1] with x hmk hnn
    dsimp [g_X]
    rw [← hmk]
    exact max_eq_left hnn
  have hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (g_X x)) := by
    rw [hμ.2.2]
    refine withDensity_congr_ae ?_
    filter_upwards [hg_ae] with x hx
    rw [hx]
  let u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (g_X x / mJacobian k φ x)
  have hu : Measurable u :=
    ENNReal.measurable_ofReal.comp (hg_meas.div (measurable_mJacobian_fin_source φ))
  let H : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun y ↦ ∑' x : ↥(φ ⁻¹' {y}), u x
  have hH_aem : AEMeasurable H μHE[k] := aemeasurable_tsum_fiber_of_locallyLipschitz hφ hu
  have hmap_eq : Measure.map φ μ = μHE[k].withDensity H := by
    ext A hA
    rw [Measure.map_apply hφ.continuous.measurable hA, withDensity_apply _ hA, hμ_eq,
      withDensity_apply _ (hA.preimage hφ.continuous.measurable),
      ← lintegral_indicator (hA.preimage hφ.continuous.measurable)]
    have hlhs_congr :
        (∫⁻ x, (φ ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (g_X x)) x) =
          ∫⁻ x, ENNReal.ofReal (mJacobian k φ x) * ((φ ⁻¹' A).indicator u x) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrank] with x hxJ
      by_cases hxA : x ∈ φ ⁻¹' A
      · rw [indicator_of_mem hxA, indicator_of_mem hxA]
        dsimp only [u]
        rw [← ENNReal.ofReal_mul (mJacobian_nonneg k φ x),
          mul_div_cancel₀ _ hxJ.ne']
      · simp [hxA]
    rw [hlhs_congr,
      areaFormula_lintegral_of_locallyLipschitz hφ
        (hu.indicator (hA.preimage hφ.continuous.measurable)),
      ← lintegral_indicator hA]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      refine tsum_congr fun x ↦ ?_
      have hxA : x.1 ∈ φ ⁻¹' A := by
        change φ x.1 ∈ A
        rw [show φ x.1 = y from x.2]
        exact hy
      exact indicator_of_mem hxA u
    · rw [indicator_of_notMem hy]
      have hall0 : ∀ x : ↥(φ ⁻¹' {y}), (φ ⁻¹' A).indicator u x.1 = 0 := by
        intro x
        refine indicator_of_notMem (fun hxA ↦ hy ?_) u
        have hxy : φ x.1 = y := x.2
        rwa [← hxy]
      simp [hall0]
  have hH_lt_top : ∀ᵐ y ∂μHE[k], H y < ⊤ := by
    refine ae_lt_top' hH_aem ?_
    have huniv := congrArg (· univ) hmap_eq
    rw [Measure.map_apply hφ.continuous.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    rw [← huniv]
    exact measure_ne_top μ univ
  have hH_ae_eq : (fun y ↦ ENNReal.ofReal (imageDensityOfLe φ f_X y)) =ᵐ[μHE[k]] H := by
    obtain ⟨N₀, hN₀_sub, -, hfib_N₀⟩ := ae_disjoint_fiber_of_volume_null hφ (ae_iff.mp hg_ae)
    filter_upwards [hH_lt_top, hfib_N₀] with y hy_top hy_N₀
    by_cases hyr : y ∈ range φ
    · have htsum_eq :
          (∑' x : ↥(φ ⁻¹' {y}), ENNReal.ofReal (f_X x / mJacobian k φ x)) = H y := by
        refine tsum_congr fun x ↦ ?_
        have hx_not_N₀ : x.1 ∉ N₀ := fun hxN₀ ↦ by
          have : x.1 ∈ N₀ ∩ φ ⁻¹' {y} := ⟨hxN₀, x.2⟩
          rw [hy_N₀] at this
          exact this
        have hxg : g_X x.1 = f_X x.1 := by
          by_contra hne
          exact hx_not_N₀ (hN₀_sub hne)
        simp [u, hxg]
      dsimp only [imageDensityOfLe]
      split_ifs
      rw [htsum_eq, ENNReal.ofReal_toReal hy_top.ne]
    · have hemp : IsEmpty ↥(φ ⁻¹' {y}) := ⟨fun x ↦ hyr ⟨x.1, x.2⟩⟩
      dsimp only [imageDensityOfLe, H]
      split_ifs
      rw [tsum_empty, ENNReal.ofReal_zero]
  refine ⟨?_, Filter.Eventually.of_forall (imageDensityOfLe_nonneg φ f_X), ?_⟩
  · exact (ENNReal.measurable_toReal.aemeasurable.comp_aemeasurable hH_aem).congr
      (hH_ae_eq.mono fun y hy ↦ by
        have h1 := congrArg ENNReal.toReal hy
        simpa [ENNReal.toReal_ofReal (imageDensityOfLe_nonneg φ f_X y)] using h1.symm)
  · rw [hmap_eq]
    exact withDensity_congr_ae hH_ae_eq.symm

/-- **Theorem 4.1 (`\label{teo k<n}`)**: let `X : Ω → EuclideanSpace ℝ (Fin k)` be an absolutely
continuous random vector with density `f_X` on a probability space `(Ω, Σ, P)`, and let
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` be locally Lipschitz with `rank(Jφ) = k`
Lebesgue-almost everywhere. Then the pushforward law `P.map (φ ∘ X)` has density
`imageDensityOfLe φ f_X` with respect to `μHE[k]`, and in particular `P.map (φ ∘ X) ≪ μHE[k]`. -/
theorem distribution_hasMeasureDensity_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂volume, 0 < mJacobian k φ x) :
    HasMeasureDensity (P.map (φ ∘ X)) μHE[k] (imageDensityOfLe φ f_X) := by
  have hfin : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.continuous.aemeasurable hX.1]
  exact map_hasMeasureDensity_of_le hX.2 hφ hrank

private lemma hasMeasureDensity_congr_ae {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {f g : α → ℝ} (hf : HasMeasureDensity μ ν f) (hfg : f =ᵐ[ν] g) :
    HasMeasureDensity μ ν g := by
  refine ⟨hf.1.congr hfg, ?_, ?_⟩
  · filter_upwards [hf.2.1, hfg] with y hy_nn hy_eq
    rwa [← hy_eq]
  · rw [hf.2.2]
    exact withDensity_congr_ae (hfg.mono fun y hy ↦ by dsimp only; rw [hy])

/-- **Theorem 4.1 (`\label{teo k<n}`, piecewise-injective partition expansion)**: if
`{E_i}_{i ∈ ι}` is a pairwise-disjoint collection covering `volume`-almost every point of
`EuclideanSpace ℝ (Fin k)` such that `φ` is injective on each `E_i`, then for
`μHE[k]`-almost every `y`,
`imageDensityOfLe φ f_X y = ∑' i, (φ '' E_i).indicator (fun z ↦ f_X (φ_i⁻¹ z) / J_k φ (φ_i⁻¹ z)) y`.
-/
theorem imageDensityOfLe_ae_eq_tsum_partition {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {f_X : EuclideanSpace ℝ (Fin k) → ℝ} (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f_X x)
    {ι : Type*} {E : ι → Set (EuclideanSpace ℝ (Fin k))}
    (hdisj : Pairwise (Disjoint on E))
    (hcov : ∀ᵐ x ∂volume, x ∈ ⋃ i, E i) (hinj : ∀ i, InjOn φ (E i)) :
    imageDensityOfLe φ f_X =ᵐ[μHE[k]] fun y ↦
      ∑' i : ι, (φ '' E i).indicator
        (fun z ↦ f_X (Function.invFunOn φ (E i) z) /
          mJacobian k φ (Function.invFunOn φ (E i) z)) y := by
  obtain ⟨N, hN_sub, -, hfib_N⟩ := ae_disjoint_fiber_of_volume_null hφ
    (measure_union_null (ae_iff.mp hcov) (ae_iff.mp hf_nn))
  filter_upwards [hfib_N] with y hyN
  by_cases hyr : y ∈ range φ
  · have hpart : ∀ x : ↥(φ ⁻¹' {y}), ∃! i : ι, x.1 ∈ E i := by
      intro x
      have hx_not_N : x.1 ∉ N := fun hxN ↦ by
        have : x.1 ∈ N ∩ φ ⁻¹' {y} := ⟨hxN, x.2⟩
        rw [hyN] at this
        exact this
      have hxu : x.1 ∈ ⋃ i, E i := by
        by_contra hnu
        exact hx_not_N (hN_sub (Or.inl hnu))
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxu
      exact ⟨i, hi, fun j hj ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) hj hi⟩
    let idx : ↥(φ ⁻¹' {y}) → ι := fun x ↦ (hpart x).choose
    have hidx_mem (x : ↥(φ ⁻¹' {y})) : x.1 ∈ E (idx x) := (hpart x).choose_spec.1
    have hidx_inj : Injective idx := by
      intro x₁ x₂ heq
      have h1 : x₁.1 ∈ E (idx x₁) := hidx_mem x₁
      have h2 : x₂.1 ∈ E (idx x₁) := heq ▸ hidx_mem x₂
      exact Subtype.ext (hinj (idx x₁) h1 h2 (x₁.2.trans x₂.2.symm))
    let term : ι → ℝ := fun i ↦
      (φ '' E i).indicator
        (fun z ↦ f_X (Function.invFunOn φ (E i) z) / mJacobian k φ (Function.invFunOn φ (E i) z)) y
    have hterm_zero : ∀ i : ι, i ∉ range idx → term i = 0 := by
      intro i hni
      refine indicator_of_notMem (fun hyi ↦ hni ?_) _
      obtain ⟨x₀, hx₀E, hfx₀⟩ := hyi
      let x : ↥(φ ⁻¹' {y}) := ⟨x₀, hfx₀⟩
      refine ⟨x, ?_⟩
      exact ((hpart x).choose_spec.2 i hx₀E).symm
    have hsupp : Function.support term ⊆ range idx := by
      intro i hi
      by_contra hni
      exact hi (hterm_zero i hni)
    have hterm_idx (x : ↥(φ ⁻¹' {y})) : term (idx x) = f_X x.1 / mJacobian k φ x.1 := by
      have hyi : y ∈ φ '' E (idx x) := ⟨x.1, hidx_mem x, x.2⟩
      dsimp only [term]
      rw [indicator_of_mem hyi]
      have hinv : Function.invFunOn φ (E (idx x)) y = x.1 :=
        (hinj (idx x)).leftInvOn_invFunOn (hidx_mem x) |> fun h ↦ by
          have hy_eq : φ x.1 = y := x.2
          rwa [hy_eq] at h
      rw [hinv]
    have htsum_real :
        (∑' i : ι, term i) = ∑' x : ↥(φ ⁻¹' {y}), (f_X x.1 / mJacobian k φ x.1) := by
      rw [← hidx_inj.tsum_eq hsupp]
      exact tsum_congr hterm_idx
    have hnonneg_x (x : ↥(φ ⁻¹' {y})) : 0 ≤ f_X x.1 / mJacobian k φ x.1 := by
      have hx_not_N : x.1 ∉ N := fun hxN ↦ by
        have : x.1 ∈ N ∩ φ ⁻¹' {y} := ⟨hxN, x.2⟩
        rw [hyN] at this
        exact this
      have hfx0 : 0 ≤ f_X x.1 := by
        by_contra hnf
        exact hx_not_N (hN_sub (Or.inr hnf))
      exact div_nonneg hfx0 (mJacobian_nonneg k φ x.1)
    have htoReal_eq :
        ENNReal.toReal (∑' x : ↥(φ ⁻¹' {y}), ENNReal.ofReal (f_X x.1 / mJacobian k φ x.1)) =
          ∑' x : ↥(φ ⁻¹' {y}), (f_X x.1 / mJacobian k φ x.1) := by
      by_cases htop : (∑' x : ↥(φ ⁻¹' {y}), ENNReal.ofReal (f_X x.1 / mJacobian k φ x.1)) = ⊤
      · have hnsumm : ¬ Summable fun x : ↥(φ ⁻¹' {y}) ↦ f_X x.1 / mJacobian k φ x.1 := fun hs ↦
          hs.tsum_ofReal_ne_top htop
        rw [htop, ENNReal.toReal_top, tsum_eq_zero_of_not_summable hnsumm]
      · rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
        exact tsum_congr fun x ↦ ENNReal.toReal_ofReal (hnonneg_x x)
    dsimp only [imageDensityOfLe]
    split_ifs
    rw [htoReal_eq, htsum_real]
  · dsimp only [imageDensityOfLe]
    split_ifs
    simp [indicator_of_notMem (fun hyi ↦ hyr (image_subset_range _ _ hyi)) _]

/-- **Theorem 4.1 (`\label{teo k<n}`, `a.e.`-injective partition expansion)**: if `{E_i}_{i ∈ ι}`
is a countable pairwise-disjoint collection covering `volume`-almost every point of
`EuclideanSpace ℝ (Fin k)` such that on each `E_i`, `φ` is injective outside a `volume`-null set
`N_i`, then for `μHE[k]`-almost every `y`,
`imageDensityOfLe φ f_X y = ∑' i, (φ '' E_i).indicator (fun z ↦ f_X (φ_i⁻¹ z) / J_k φ (φ_i⁻¹ z)) y`.
-/
theorem imageDensityOfLe_ae_eq_tsum_ae_partition {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {f_X : EuclideanSpace ℝ (Fin k) → ℝ} (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f_X x)
    {ι : Type*} [Countable ι] {E : ι → Set (EuclideanSpace ℝ (Fin k))}
    (hdisj : Pairwise (Disjoint on E))
    (hcov : ∀ᵐ x ∂volume, x ∈ ⋃ i, E i)
    (hinj_ae : ∀ i, ∃ N_i : Set (EuclideanSpace ℝ (Fin k)),
      volume N_i = 0 ∧ InjOn φ (E i \ N_i)) :
    imageDensityOfLe φ f_X =ᵐ[μHE[k]] fun y ↦
      ∑' i : ι, (φ '' E i).indicator
        (fun z ↦ f_X (Function.invFunOn φ (E i) z) /
          mJacobian k φ (Function.invFunOn φ (E i) z)) y := by
  classical
  choose N_i hN_null hN_inj using hinj_ae
  let N : Set (EuclideanSpace ℝ (Fin k)) := ⋃ i, N_i i
  have hN_vol : volume N = 0 := measure_iUnion_null hN_null
  let E' : ι → Set (EuclideanSpace ℝ (Fin k)) := fun i ↦ E i \ N
  have hdisj' : Pairwise (Disjoint on E') := fun i j hij ↦
    (hdisj hij).mono sdiff_subset sdiff_subset
  have hcov' : ∀ᵐ x ∂volume, x ∈ ⋃ i, E' i := by
    filter_upwards [hcov, measure_eq_zero_iff_ae_notMem.mp hN_vol] with x hxU hxN
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    exact mem_iUnion.mpr ⟨i, hi, hxN⟩
  have hinj' : ∀ i, InjOn φ (E' i) := fun i ↦
    (hN_inj i).mono (sdiff_subset_sdiff_right (subset_iUnion _ i))
  have hpart' := imageDensityOfLe_ae_eq_tsum_partition hφ hf_nn hdisj' hcov' hinj'
  obtain ⟨N', hN_sub, -, hfib_N'⟩ := ae_disjoint_fiber_of_volume_null hφ hN_vol
  refine hpart'.trans ?_
  filter_upwards [hfib_N'] with y hyN'
  refine tsum_congr fun i ↦ ?_
  by_cases hy : y ∈ φ '' E i
  · obtain ⟨x₀, hx₀E, hfx₀⟩ := hy
    have hmem : y ∈ φ '' E i := ⟨x₀, hx₀E, hfx₀⟩
    have hx₀_not_N' : x₀ ∉ N' := fun hxN' ↦ by
      have : x₀ ∈ N' ∩ φ ⁻¹' {y} := ⟨hxN', hfx₀⟩
      rw [hyN'] at this
      exact this
    have hy' : y ∈ φ '' E' i := ⟨x₀, ⟨hx₀E, fun hxN ↦ hx₀_not_N' (hN_sub hxN)⟩, hfx₀⟩
    rw [indicator_of_mem hmem, indicator_of_mem hy']
    have h1_mem : Function.invFunOn φ (E i) y ∈ E i :=
      Function.invFunOn_mem ⟨x₀, hx₀E, hfx₀⟩
    have h1_eq : φ (Function.invFunOn φ (E i) y) = y :=
      Function.invFunOn_eq ⟨x₀, hx₀E, hfx₀⟩
    have h1_not_N : Function.invFunOn φ (E i) y ∉ N := fun hmem ↦ by
      have : Function.invFunOn φ (E i) y ∈ N' ∩ φ ⁻¹' {y} := ⟨hN_sub hmem, h1_eq⟩
      rw [hyN'] at this
      exact this
    have h2_mem : Function.invFunOn φ (E' i) y ∈ E' i := Function.invFunOn_mem hy'
    have h2_eq : φ (Function.invFunOn φ (E' i) y) = y := Function.invFunOn_eq hy'
    have hinv_eq : Function.invFunOn φ (E i) y = Function.invFunOn φ (E' i) y :=
      hinj' i ⟨h1_mem, h1_not_N⟩ h2_mem (h1_eq.trans h2_eq.symm)
    rw [hinv_eq]
  · have hy' : y ∉ φ '' E' i := fun hmem ↦ hy (image_mono sdiff_subset hmem)
    rw [indicator_of_notMem hy', indicator_of_notMem hy]

/-- **Theorem 4.1 (`\label{teo k<n}`, piecewise-injective partition density)**: under a
pairwise-disjoint partition `{E_i}` covering `volume`-a.e. of `EuclideanSpace ℝ (Fin k)` on which
`φ` is injective, `P.map (φ ∘ X)` has `μHE[k]`-density
`∑' i, (φ '' E_i).indicator (fun z ↦ f_X (invFunOn φ (E_i) z) / J_k φ (invFunOn φ (E_i) z))`. -/
theorem distribution_hasMeasureDensity_of_le_partition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂volume, 0 < mJacobian k φ x)
    {ι : Type*} {E : ι → Set (EuclideanSpace ℝ (Fin k))}
    (hdisj : Pairwise (Disjoint on E))
    (hcov : ∀ᵐ x ∂volume, x ∈ ⋃ i, E i) (hinj : ∀ i, InjOn φ (E i)) :
    HasMeasureDensity (P.map (φ ∘ X)) μHE[k] fun y ↦
      ∑' i : ι, (φ '' E i).indicator
        (fun z ↦ f_X (Function.invFunOn φ (E i) z) /
          mJacobian k φ (Function.invFunOn φ (E i) z)) y :=
  hasMeasureDensity_congr_ae (distribution_hasMeasureDensity_of_le hX hφ hrank)
    (imageDensityOfLe_ae_eq_tsum_partition hφ hX.2.2.1 hdisj hcov hinj)

/-- **Theorem 4.1 (`\label{teo k<n}`, `a.e.`-injective partition density)**: under a countable
pairwise-disjoint partition `{E_i}` covering `volume`-a.e. of `EuclideanSpace ℝ (Fin k)` on which
`φ` is `volume`-a.e. injective, `P.map (φ ∘ X)` has `μHE[k]`-density
`∑' i, (φ '' E_i).indicator (fun z ↦ f_X (invFunOn φ (E_i) z) / J_k φ (invFunOn φ (E_i) z))`. -/
theorem distribution_hasMeasureDensity_of_le_ae_partition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂volume, 0 < mJacobian k φ x)
    {ι : Type*} [Countable ι] {E : ι → Set (EuclideanSpace ℝ (Fin k))}
    (hdisj : Pairwise (Disjoint on E))
    (hcov : ∀ᵐ x ∂volume, x ∈ ⋃ i, E i)
    (hinj_ae : ∀ i, ∃ N_i : Set (EuclideanSpace ℝ (Fin k)),
      volume N_i = 0 ∧ InjOn φ (E i \ N_i)) :
    HasMeasureDensity (P.map (φ ∘ X)) μHE[k] fun y ↦
      ∑' i : ι, (φ '' E i).indicator
        (fun z ↦ f_X (Function.invFunOn φ (E i) z) /
          mJacobian k φ (Function.invFunOn φ (E i) z)) y :=
  hasMeasureDensity_congr_ae (distribution_hasMeasureDensity_of_le hX hφ hrank)
    (imageDensityOfLe_ae_eq_tsum_ae_partition hφ hX.2.2.1 hdisj hcov hinj_ae)

/-- In the equidimensional case `k = n`, `imageDensityOfLe` is given by the determinant formula
`∑_{φ(x) = y} f_X(x) / |det Dφ(x)|` (`SamplingDistrTheory.tex`, Corollary 4.3 `\label{teo k=n}`). -/
theorem imageDensityOfLe_eq_abs_det {k : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    imageDensityOfLe φ f_X y = by
      classical
      exact if y ∈ range φ then
        ENNReal.toReal
          (∑' x : ↥(φ ⁻¹' {y}), ENNReal.ofReal (f_X x / |(fderiv ℝ φ x).det|))
      else 0 := by
  dsimp only [imageDensityOfLe]
  split_ifs
  · congr 1
    refine tsum_congr fun x ↦ ?_
    rw [mJacobian_eq_abs_det]
  · rfl

/-- **Corollary 4.3 (`\label{teo k=n}`)**: if `X : Ω → EuclideanSpace ℝ (Fin k)` is an absolutely
continuous random vector with density `f_X` and
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)` is locally Lipschitz with
`det Dφ(x) ≠ 0` Lebesgue-almost everywhere, then `Y = φ ∘ X` is an absolutely continuous random
vector with density `imageDensityOfLe φ f_X`. -/
theorem distribution_isAbsCont_of_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂volume, 0 < mJacobian k φ x) :
    IsAbsContRandomVec (φ ∘ X) P (imageDensityOfLe φ f_X) := by
  have hd := distribution_hasMeasureDensity_of_le hX hφ hrank
  rw [euclideanHausdorffMeasure_fin_eq_volume] at hd
  exact ⟨hφ.continuous.aemeasurable.comp_aemeasurable hX.1, hd⟩

/-- **Corollary 4.3 (`\label{teo k=n}`, piecewise-injective partition form)**: under a countable
piecewise-injective partition `{E_i}` covering `volume`-almost every point of
`EuclideanSpace ℝ (Fin k)`, `Y = φ ∘ X` has density
`∑' i, (φ '' E_i).indicator (fun z ↦ f_X (invFunOn φ (E_i) z) / |det Dφ(invFunOn φ (E_i) z)|)`. -/
theorem distribution_isAbsCont_of_eq_partition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂volume, 0 < mJacobian k φ x)
    {ι : Type*} {E : ι → Set (EuclideanSpace ℝ (Fin k))}
    (hdisj : Pairwise (Disjoint on E))
    (hcov : ∀ᵐ x ∂volume, x ∈ ⋃ i, E i) (hinj : ∀ i, InjOn φ (E i)) :
    IsAbsContRandomVec (φ ∘ X) P fun y ↦
      ∑' i : ι, (φ '' E i).indicator
        (fun z ↦ f_X (Function.invFunOn φ (E i) z) /
          |(fderiv ℝ φ (Function.invFunOn φ (E i) z)).det|) y := by
  have hbase := distribution_isAbsCont_of_eq hX hφ hrank
  have hpart := imageDensityOfLe_ae_eq_tsum_partition hφ hX.2.2.1 hdisj hcov hinj
  rw [euclideanHausdorffMeasure_fin_eq_volume] at hpart
  simp_rw [mJacobian_eq_abs_det] at hpart
  exact ⟨hbase.1, hasMeasureDensity_congr_ae hbase.2 hpart⟩

/-- **Corollary 4.3 (`\label{teo k=n}`, `a.e.`-injective partition form)**: under a countable
pairwise-disjoint covering `{E_i}` of `volume`-almost every point of `EuclideanSpace ℝ (Fin k)` such
that `φ` is `volume`-a.e. injective on each `E_i`, `Y = φ ∘ X` has density
`∑' i, (φ '' E_i).indicator (fun z ↦ f_X (invFunOn φ (E_i) z) / |det Dφ(invFunOn φ (E_i) z)|)`. -/
theorem distribution_isAbsCont_of_eq_ae_partition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂volume, 0 < mJacobian k φ x)
    {ι : Type*} [Countable ι] {E : ι → Set (EuclideanSpace ℝ (Fin k))}
    (hdisj : Pairwise (Disjoint on E))
    (hcov : ∀ᵐ x ∂volume, x ∈ ⋃ i, E i)
    (hinj_ae : ∀ i, ∃ N_i : Set (EuclideanSpace ℝ (Fin k)),
      volume N_i = 0 ∧ InjOn φ (E i \ N_i)) :
    IsAbsContRandomVec (φ ∘ X) P fun y ↦
      ∑' i : ι, (φ '' E i).indicator
        (fun z ↦ f_X (Function.invFunOn φ (E i) z) /
          |(fderiv ℝ φ (Function.invFunOn φ (E i) z)).det|) y := by
  have hbase := distribution_isAbsCont_of_eq hX hφ hrank
  have hpart := imageDensityOfLe_ae_eq_tsum_ae_partition hφ hX.2.2.1 hdisj hcov hinj_ae
  rw [euclideanHausdorffMeasure_fin_eq_volume] at hpart
  simp_rw [mJacobian_eq_abs_det] at hpart
  exact ⟨hbase.1, hasMeasureDensity_congr_ae hbase.2 hpart⟩

end CaseLe

/-! ### 3. Submersive Case `k ≥ n`: Theorem 4.4 (`\label{teo k>n}`), Corollary 4.5, Remark 4.6 -/

section CaseGe

/-- Explicit pushforward density function `f_Y(y) = ∫_{φ⁻¹(y)} (f_X(x) / J_n φ(x)) dμHE[k - n](x)`
for `y ∈ range φ` and `0` otherwise (`SamplingDistrTheory.tex`, Theorem 4.4 `\label{teo k>n}`). -/
def imageDensityOfGe {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if y ∈ range φ then
    ∫ x in φ ⁻¹' {y}, f_X x / mJacobian n φ x ∂μHE[k - n]
  else 0

/-- Definitional unfolding of `imageDensityOfGe`. -/
theorem imageDensityOfGe_def {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    imageDensityOfGe φ f_X y = by
      classical
      exact if y ∈ range φ then
        ∫ x in φ ⁻¹' {y}, f_X x / mJacobian n φ x ∂μHE[k - n]
      else 0 :=
  by rfl

/-- `imageDensityOfGe` vanishes outside `range φ`. -/
theorem imageDensityOfGe_eq_zero_of_notMem_range {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ range φ) :
    imageDensityOfGe φ f_X y = 0 := by
  dsimp only [imageDensityOfGe]
  split_ifs
  rfl

/-- **Remark 4.6(ii) / Theorem 4.4 (`\label{teo k>n}`, finite-measure pushforward form)**: if `μ`
is a finite measure on `EuclideanSpace ℝ (Fin k)` (`k ≥ n`) with Lebesgue density `f_X` and `φ` is
locally Lipschitz with `0 < J_n φ(x)` Lebesgue-almost everywhere, then `Measure.map φ μ` has
Lebesgue density `imageDensityOfGe φ f_X`. -/
theorem map_hasMeasureDensity_of_ge {k n : ℕ} (hkn : n ≤ k)
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure μ]
    {f_X : EuclideanSpace ℝ (Fin k) → ℝ} (hμ : HasMeasureDensity μ volume f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂volume, 0 < mJacobian n φ x) :
    HasMeasureDensity (Measure.map φ μ) volume (imageDensityOfGe φ f_X) := by
  let g_X : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ max (hμ.1.mk f_X x) 0
  have hg_meas : Measurable g_X := hμ.1.measurable_mk.max measurable_const
  have hg_ae : g_X =ᵐ[volume] f_X := by
    filter_upwards [hμ.1.ae_eq_mk, hμ.2.1] with x hmk hnn
    dsimp [g_X]
    rw [← hmk]
    exact max_eq_left hnn
  have hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (g_X x)) := by
    rw [hμ.2.2]
    refine withDensity_congr_ae ?_
    filter_upwards [hg_ae] with x hx
    rw [hx]
  let u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (g_X x / mJacobian n φ x)
  have hu : Measurable u :=
    ENNReal.measurable_ofReal.comp (hg_meas.div (measurable_mJacobian_fin_target φ))
  let H : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun y ↦ ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - n]
  have hH_aem : AEMeasurable H volume :=
    aemeasurable_fiber_setLIntegral_of_locallyLipschitz hkn hφ hu
  have hmap_eq : Measure.map φ μ = volume.withDensity H := by
    ext A hA
    rw [Measure.map_apply hφ.continuous.measurable hA, withDensity_apply _ hA, hμ_eq,
      withDensity_apply _ (hA.preimage hφ.continuous.measurable),
      ← lintegral_indicator (hA.preimage hφ.continuous.measurable)]
    have hlhs_congr :
        (∫⁻ x, (φ ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (g_X x)) x) =
          ∫⁻ x, ENNReal.ofReal (mJacobian n φ x) * ((φ ⁻¹' A).indicator u x) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrank] with x hxJ
      by_cases hxA : x ∈ φ ⁻¹' A
      · rw [indicator_of_mem hxA, indicator_of_mem hxA]
        dsimp only [u]
        rw [← ENNReal.ofReal_mul (mJacobian_nonneg n φ x), mul_div_cancel₀ _ hxJ.ne']
      · simp [hxA]
    rw [hlhs_congr,
      coareaFormula_lintegral_of_locallyLipschitz hkn hφ
        (hu.indicator (hA.preimage hφ.continuous.measurable)),
      ← lintegral_indicator hA]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      refine setLIntegral_congr_fun ((measurableSet_singleton y).preimage hφ.continuous.measurable)
        fun x hx ↦ ?_
      have hxA : x ∈ φ ⁻¹' A := by
        change φ x ∈ A
        rw [show φ x = y from hx]
        exact hy
      exact indicator_of_mem hxA u
    · rw [indicator_of_notMem hy]
      refine setLIntegral_eq_zero ((measurableSet_singleton y).preimage hφ.continuous.measurable) ?_
      intro x hx
      refine indicator_of_notMem (fun hxA ↦ hy ?_) u
      have hxy : φ x = y := hx
      rwa [← hxy]
  have hH_lt_top : ∀ᵐ y ∂volume, H y < ⊤ := by
    refine ae_lt_top' hH_aem ?_
    have huniv := congrArg (· univ) hmap_eq
    rw [Measure.map_apply hφ.continuous.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    rw [← huniv]
    exact measure_ne_top μ univ
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null
    (ae_iff.mp hg_ae)
  have hfib_N₀ : ∀ᵐ y ∂volume, μHE[k - n] (N₀ ∩ φ ⁻¹' {y}) = 0 := by
    have hco0 := coareaFormula_measure_of_locallyLipschitz hkn hφ hN₀_meas
    have hlhs0 : (∫⁻ x in N₀, ENNReal.ofReal (mJacobian n φ x)) = 0 :=
      setLIntegral_measure_zero N₀ (fun x ↦ ENNReal.ofReal (mJacobian n φ x)) hN₀_null
    rw [hlhs0] at hco0
    exact (lintegral_eq_zero_iff' (aemeasurable_fiber_measure_sub hkn hφ hN₀_meas)).mp hco0.symm
  have hdens_ae : imageDensityOfGe φ f_X =ᵐ[volume] fun y ↦ (H y).toReal := by
    filter_upwards [hH_lt_top, hfib_N₀] with y hy_top hy_N₀
    by_cases hyr : y ∈ range φ
    · have hae_fib : (fun x ↦ g_X x / mJacobian n φ x) =ᵐ[μHE[k - n].restrict (φ ⁻¹' {y})]
          fun x ↦ f_X x / mJacobian n φ x := by
        rw [Filter.EventuallyEq, ae_iff,
          Measure.restrict_apply' ((measurableSet_singleton y).preimage hφ.continuous.measurable)]
        refine measure_mono_null (fun x hx ↦ ?_) hy_N₀
        refine ⟨hN₀_sub fun hgf ↦ hx.1 (by simp [hgf]), hx.2⟩
      have hnn_fib : 0 ≤ᵐ[μHE[k - n].restrict (φ ⁻¹' {y})]
          fun x ↦ f_X x / mJacobian n φ x := by
        filter_upwards [hae_fib] with x hx
        rw [← hx]
        exact div_nonneg (le_max_right _ _) (mJacobian_nonneg n φ x)
      have haesm_fib : AEStronglyMeasurable (fun x ↦ f_X x / mJacobian n φ x)
          (μHE[k - n].restrict (φ ⁻¹' {y})) :=
        (hg_meas.div (measurable_mJacobian_fin_target φ)).aestronglyMeasurable.congr hae_fib
      have hint_eq : (∫ x in φ ⁻¹' {y}, f_X x / mJacobian n φ x ∂μHE[k - n]) = (H y).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae hnn_fib haesm_fib]
        congr 1
        refine lintegral_congr_ae (hae_fib.symm.mono fun x hx ↦ ?_)
        have hx' : f_X x / mJacobian n φ x = g_X x / mJacobian n φ x := hx
        dsimp only [u]
        rw [hx']
      dsimp only [imageDensityOfGe]
      split_ifs
      exact hint_eq
    · have hemp : φ ⁻¹' {y} = ∅ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro rfl
        exact hyr (mem_range_self x)
      dsimp only [imageDensityOfGe, H]
      split_ifs
      rw [hemp, setLIntegral_measure_zero _ _ (by simp), ENNReal.toReal_zero]
  have hH_ae_eq : (fun y ↦ ENNReal.ofReal (imageDensityOfGe φ f_X y)) =ᵐ[volume] H := by
    filter_upwards [hdens_ae, hH_lt_top] with y hy hy_top
    rw [hy, ENNReal.ofReal_toReal hy_top.ne]
  refine ⟨?_, ?_, ?_⟩
  · exact (ENNReal.measurable_toReal.aemeasurable.comp_aemeasurable hH_aem).congr
      hdens_ae.symm
  · filter_upwards [hdens_ae] with y hy
    rw [hy]
    exact ENNReal.toReal_nonneg
  · rw [hmap_eq]
    exact withDensity_congr_ae hH_ae_eq.symm

/-- **Theorem 4.4 (`\label{teo k>n}`)**: let `X : Ω → EuclideanSpace ℝ (Fin k)` be an absolutely
continuous random vector with density `f_X` (`k ≥ n`), and let
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` be locally Lipschitz with `rank(Jφ) = n`
Lebesgue-almost everywhere. Then `Y = φ ∘ X` is an absolutely continuous random vector with
Lebesgue density `imageDensityOfGe φ f_X`. -/
theorem distribution_isAbsCont_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k n : ℕ} (hkn : n ≤ k)
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂volume, 0 < mJacobian n φ x) :
    IsAbsContRandomVec (φ ∘ X) P (imageDensityOfGe φ f_X) := by
  have hfin : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  refine ⟨hφ.continuous.aemeasurable.comp_aemeasurable hX.1, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.continuous.aemeasurable hX.1]
  exact map_hasMeasureDensity_of_ge hkn hX.2 hφ hrank

/-- Explicit pushforward density function `f_Y(y) = ∫_{φ⁻¹(y)} (f_X(x) / ‖∇φ(x)‖) dμHE[k - 1](x)`
for real-valued statistics `φ : EuclideanSpace ℝ (Fin k) → ℝ`
(`SamplingDistrTheory.tex`, Corollary 4.5 `\label{teo k>1}`). -/
def realImageDensityOfGe {k : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → ℝ)
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : ℝ) : ℝ := by
  classical
  exact if y ∈ range φ then
    ∫ x in φ ⁻¹' {y}, f_X x / ‖fderiv ℝ φ x‖ ∂μHE[k - 1]
  else 0

/-- Definitional unfolding of `realImageDensityOfGe`. -/
theorem realImageDensityOfGe_def {k : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → ℝ)
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : ℝ) :
    realImageDensityOfGe φ f_X y = by
      classical
      exact if y ∈ range φ then
        ∫ x in φ ⁻¹' {y}, f_X x / ‖fderiv ℝ φ x‖ ∂μHE[k - 1]
      else 0 :=
  by rfl

/-- `realImageDensityOfGe` vanishes outside `range φ`. -/
theorem realImageDensityOfGe_eq_zero_of_notMem_range {k : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → ℝ)
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    {y : ℝ} (hy : y ∉ range φ) :
    realImageDensityOfGe φ f_X y = 0 := by
  dsimp only [realImageDensityOfGe]
  split_ifs
  rfl

/-- **Corollary 4.5 (`\label{teo k>1}`)**: let `X : Ω → EuclideanSpace ℝ (Fin k)` (`k ≥ 1`) be an
absolutely continuous random vector with density `f_X`, and let `φ : EuclideanSpace ℝ (Fin k) → ℝ`
be locally Lipschitz with `‖∇φ(x)‖ > 0` Lebesgue-almost everywhere. Then `Y = φ ∘ X` is an
absolutely continuous real-valued random variable with density `realImageDensityOfGe φ f_X`. -/
theorem distribution_isAbsContRealRV_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k)
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : LocallyLipschitz φ)
    (hrank : ∀ᵐ x ∂volume, 0 < ‖fderiv ℝ φ x‖) :
    IsAbsContRealRV (φ ∘ X) P (realImageDensityOfGe φ f_X) := by
  let toF : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)
      map_add' := fun a b ↦ by ext i; simp
      map_smul' := fun c a ↦ by ext i; simp }
  let invF : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap toF invF
        (by ext x i; simp [toF, invF, Subsingleton.elim (0 : Fin 1) i])
        (by ext; change (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)).ofLp 0 = 1; rfl)
      norm_map' := fun t ↦ by
        simp [toF, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] }
  have hφ' : LocallyLipschitz (e ∘ φ) := fun x ↦ by
    obtain ⟨K, t, ht, hK⟩ := hφ x
    exact ⟨1 * K, t, ht, e.lipschitzWith.comp_lipschitzOnWith hK⟩
  have hJ_eq : ∀ x, mJacobian 1 (e ∘ φ) x = ‖fderiv ℝ φ x‖ := by
    intro x
    rw [← mJacobian_one_eq_norm_fderiv φ x, mJacobian_def, mJacobian_def,
      mJacobianLinear_def, mJacobianLinear_def]
    by_cases hd : DifferentiableAt ℝ φ x
    · have hfd : (fderiv ℝ (e ∘ φ) x).toLinearMap =
          e.toLinearIsometry.toLinearMap ∘ₗ (fderiv ℝ φ x).toLinearMap := by
        have hfd' : fderiv ℝ (e ∘ φ) x =
            e.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ φ x) :=
          (e.toContinuousLinearEquiv.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
        rw [hfd']
        rfl
      rw [hfd]
      simp
    · have hnd : ¬ DifferentiableAt ℝ (e ∘ φ) x := fun hce ↦ by
        have hφ_eq : φ = e.symm ∘ (e ∘ φ) := funext fun z ↦ (e.symm_apply_apply (φ z)).symm
        rw [hφ_eq] at hd
        exact hd (e.symm.toContinuousLinearEquiv.differentiableAt.comp x hce)
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
      simp
  have hrank' : ∀ᵐ x ∂volume, 0 < mJacobian 1 (e ∘ φ) x := by
    filter_upwards [hrank] with x hx
    rwa [hJ_eq x]
  have hdist' := distribution_isAbsCont_of_ge hk hX hφ' hrank'
  have hdens_comp : ∀ y : ℝ, realImageDensityOfGe φ f_X y =
      imageDensityOfGe (e ∘ φ) f_X (e y) := by
    intro y
    dsimp only [realImageDensityOfGe, imageDensityOfGe]
    have hmem : y ∈ range φ ↔ e y ∈ range (e ∘ φ) := by
      simp [e.injective.eq_iff]
    have hpre : (e ∘ φ) ⁻¹' {e y} = φ ⁻¹' {y} := by
      ext x
      simp [e.injective.eq_iff]
    split_ifs with h1 h2 h2
    · simp_rw [hpre, hJ_eq]
    · exact absurd (hmem.mp h1) h2
    · exact absurd (hmem.mpr h2) h1
    · rfl
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  let e_meq : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := e.toHomeomorph.toMeasurableEquiv
  have hmap_eq : P.map (φ ∘ X) = (P.map ((e ∘ φ) ∘ X)).map e_meq.symm := by
    have hcomp : φ ∘ X = e_meq.symm ∘ ((e ∘ φ) ∘ X) := funext fun ω ↦ (e.symm_apply_apply _).symm
    rw [hcomp, AEMeasurable.map_map_of_aemeasurable e_meq.symm.measurable.aemeasurable hdist'.1]
  refine ⟨hφ.continuous.aemeasurable.comp_aemeasurable hX.1, ?_, ?_, ?_⟩
  · exact (hdist'.2.1.comp_quasiMeasurePreserving he_mp.quasiMeasurePreserving).congr
      (Filter.Eventually.of_forall fun y ↦ (hdens_comp y).symm)
  · filter_upwards [he_mp.quasiMeasurePreserving.ae hdist'.2.2.1] with y hy
    rw [hdens_comp y]
    exact hy
  · rw [hmap_eq, hdist'.2.2.2, e_meq.symm.map_withDensity, he_mp.symm.map_eq]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hdens_comp y]
    rfl

end CaseGe

end Papers.arxiv_2110_01441
