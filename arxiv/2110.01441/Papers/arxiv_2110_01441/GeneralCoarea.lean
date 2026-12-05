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

public import Papers.arxiv_2110_01441.ConstantRankCoarea

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2110_01441.RankDeficientNullity
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# General Coarea Formula and Pushforward Densities at Arbitrary Maximal Rank

This module formalizes the general-rank coarea formula, fiberwise Jacobian non-degeneracy, and
Hausdorff pushforward density theorem of Luigi Negro, *"Sample distribution theory using Coarea
Formula"* (`arXiv:2110.01441`) for `C^1` maps `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ
(Fin n)` of arbitrary maximum rank `m : ℕ`:

1. **General coarea formula (`\label{Coarea gen}`, Theorem 3.4)**:
   * For every `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` of class `C^1` with
     maximum rank `m := max_x rank(Jφ(x))` (`0 ≤ m ≤ min k n`), decomposing `ℝ^k` into the open
     constant-rank locus `U_m` and the rank-deficient locus `R_{<m}` (whose fibers `R_j ∩ φ⁻¹(y)`
     are `μHE[k - m]`-null for `μHE[m]`-a.e. `y` by `RankDeficientNullity` when `m < k` and by
     the area formula when `m = k`, while `m = 0` corresponds to constant maps) yields
     `generalCoareaFormula_measure` (Theorem 3.4(i)), `generalCoareaFormula_lintegral` (Theorem
     3.4(ii), nonnegative), and `generalCoareaFormula_integral` /
     `generalCoareaFormula_setIntegral` (Theorem 3.4(ii), Bochner `L^1`).
2. **Fiberwise Jacobian positivity at maximum rank (`\label{oss J>0}`, Remark 3.5(iii))**:
   * `ae_mJacobian_pos_on_fiber_of_general_rank` proves that `0 < J_m φ(x)` holds
     `μHE[k - m]`-almost everywhere on `φ ⁻¹' {y}` for `μHE[m]`-almost every `y`.
3. **Pushforward density at general maximal rank (`\label{teo Hausdorff}`, Theorem 4.7)**:
   * `generalImageDensityOfRank` defines `f_Y(y) = ∫_{φ⁻¹(y)} (f_X(x) / J_m φ(x)) dμHE[k - m](x)`
     on `range φ` and `0` otherwise, and `distribution_hasMeasureDensity_of_rank` establishes
     `HasMeasureDensity (P.map (φ ∘ X)) μHE[m] (generalImageDensityOfRank m φ f_X)`.

## Main declarations

* `Papers.«arxiv-2110.01441».generalCoareaFormula_measure`
* `Papers.«arxiv-2110.01441».generalCoareaFormula_lintegral`
* `Papers.«arxiv-2110.01441».aemeasurable_fiber_setLIntegral_of_general_rank`
* `Papers.«arxiv-2110.01441».ae_integrableOn_fiber_generalCoarea`
* `Papers.«arxiv-2110.01441».integrable_fiber_setIntegral_generalCoarea`
* `Papers.«arxiv-2110.01441».generalCoareaFormula_integral`
* `Papers.«arxiv-2110.01441».generalCoareaFormula_setIntegral`
* `Papers.«arxiv-2110.01441».ae_mJacobian_pos_on_fiber_of_general_rank`
* `Papers.«arxiv-2110.01441».generalImageDensityOfRank`
* `Papers.«arxiv-2110.01441».map_hasMeasureDensity_of_rank`
* `Papers.«arxiv-2110.01441».distribution_hasMeasureDensity_of_rank`
* `Papers.«arxiv-2110.01441».generalRank_erratum_counterexample`

## Source correspondence

* `SamplingDistrTheory.tex` (Theorem 3.4 `\label{Coarea gen}`,
  lines 389–403; Remark 3.5(iii) `\label{oss J>0}`, lines 427–433; Theorem 4.7
  `\label{teo Hausdorff}`, lines 573–621).

## Formalization notes

* Theorem 4.7 (`\label{teo Hausdorff}`, line 579) omits the standing almost-everywhere maximal-rank
  hypothesis `∀ᵐ x ∂volume, 0 < mJacobian m φ x` of Theorems 4.1 and 4.4
  (`generalRank_erratum_counterexample`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_01441

/-! ### 1. General Coarea Formula (`\label{Coarea gen}`, Theorem 3.4) and Remark 3.5(iii) -/

section GeneralCoarea

private lemma isOpen_finrank_range_ge {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ) (m : ℕ) :
    IsOpen {x | m ≤ finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap)} := by
  have hopen_clm : IsOpen
      {L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) |
        m ≤ finrank ℝ (LinearMap.range L.toLinearMap)} := by
    rw [isOpen_iff_mem_nhds]
    intro L₀ hL₀
    set r₀ : ℕ := finrank ℝ (LinearMap.range L₀.toLinearMap)
    let b : Module.Basis (Fin r₀) ℝ (LinearMap.range L₀.toLinearMap) :=
      Module.finBasisOfFinrankEq ℝ _ rfl
    choose v hv using fun i : Fin m ↦ (b ⟨i.1, lt_of_lt_of_le i.2 hL₀⟩).2
    let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      ∑ i : Fin m, (EuclideanSpace.proj i).smulRight (v i)
    have hLT_inj : Injective (L₀.comp T) := by
      intro c₁ c₂ hc
      rw [← sub_eq_zero] at hc ⊢
      rw [← map_sub] at hc
      set c := c₁ - c₂
      have hsum : (∑ i : Fin m, c.ofLp i •
          (b ⟨i.1, lt_of_lt_of_le i.2 hL₀⟩ : EuclideanSpace ℝ (Fin n))) = 0 := by
        have h1 : L₀ (∑ i : Fin m, c.ofLp i • v i) = 0 := by
          simpa [T, ContinuousLinearMap.comp_apply, sum_apply,
            ContinuousLinearMap.smulRight_apply] using hc
        rw [map_sum] at h1
        have hv' : ∀ i : Fin m, L₀ (v i) = b ⟨i.1, lt_of_lt_of_le i.2 hL₀⟩ := hv
        simp only [map_smul, hv'] at h1
        exact h1
      have hlin := Fintype.linearIndependent_iff.mp
        (b.linearIndependent.comp (fun i : Fin m ↦ (⟨i.1, lt_of_lt_of_le i.2 hL₀⟩ : Fin r₀))
          (fun i₁ i₂ h ↦ Fin.ext (Fin.mk.inj h)))
      have hsub_zero : (∑ i : Fin m, c.ofLp i • b ⟨i.1, lt_of_lt_of_le i.2 hL₀⟩) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simpa using hsum
      ext i
      exact hlin c.ofLp hsub_zero i
    have hpos : 0 < (L₀.comp T).normDet :=
      lt_of_le_of_ne (L₀.comp T).normDet_nonneg
        (Ne.symm fun h ↦
          (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hLT_inj))
    have hcont : Continuous fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        (L.comp T).normDet :=
      ContinuousLinearMap.continuous_normDet.comp
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
          (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin n))).flip T).continuous
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hpos] with L hL
    have hker : LinearMap.ker (L.comp T).toLinearMap = ⊥ := by
      by_contra hne; exact hL.ne' (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hne)
    have hrank_le : finrank ℝ (LinearMap.range (L.comp T).toLinearMap) ≤
        finrank ℝ (LinearMap.range L.toLinearMap) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range T.toLinearMap L.toLinearMap)
    have hrank_eq : finrank ℝ (LinearMap.range (L.comp T).toLinearMap) = m := by
      rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker),
        finrank_euclideanSpace_fin]
    exact hrank_eq ▸ hrank_le
  exact hopen_clm.preimage (hφ.continuous_fderiv one_ne_zero)

private lemma const_of_finrank_le_zero {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ 0)
    (x : EuclideanSpace ℝ (Fin k)) :
    φ x = φ 0 := by
  refine is_const_of_fderiv_eq_zero (hφ.differentiable one_ne_zero) (fun z ↦ ?_) x 0
  have hz0 : finrank ℝ (LinearMap.range (fderiv ℝ φ z).toLinearMap) = 0 :=
    Nat.eq_zero_of_le_zero (hrank_le z)
  have hbot : LinearMap.range (fderiv ℝ φ z).toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp hz0
  ext v i
  have hv : (fderiv ℝ φ z) v ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
    hbot ▸ LinearMap.mem_range_self (fderiv ℝ φ z).toLinearMap v
  rw [Submodule.mem_bot] at hv
  simp [hv]

private lemma mJacobian_zero {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) :
    mJacobian 0 φ x = 1 := by
  simp [mJacobian_def, mJacobianLinear_def]

private lemma generalCoareaFormula_lintegral_aux_zero {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ 0)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (_ : Measurable u) :
    (∫⁻ x, ENNReal.ofReal (mJacobian 0 φ x) * u x =
      ∫⁻ y, ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - 0] ∂μHE[0]) ∧
    AEMeasurable (fun y ↦ ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - 0]) μHE[0] := by
  have hconst : ∀ x, φ x = φ 0 := const_of_finrank_le_zero hφ hrank_le
  set y₀ : EuclideanSpace ℝ (Fin n) := φ 0
  have hfib_eq (y : EuclideanSpace ℝ (Fin n)) :
      (∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - 0]) =
        ({y₀} : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ ∫⁻ x, u x) y := by
    by_cases hy : y = y₀
    · subst hy
      have hpre : φ ⁻¹' {y₀} = univ := by ext x; simp [hconst x, y₀]
      rw [hpre, Measure.restrict_univ, indicator_of_mem (mem_singleton y₀), Nat.sub_zero,
        euclideanHausdorffMeasure_fin_eq_volume]
    · have hpre : φ ⁻¹' {y} = ∅ := by ext x; simp [hconst x, y₀, Ne.symm hy]
      rw [hpre, Measure.restrict_empty, lintegral_zero_measure, indicator_of_notMem hy]
  have hfun : (fun y ↦ ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - 0]) =
      ({y₀} : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ ∫⁻ x, u x) := funext hfib_eq
  refine ⟨?_, ?_⟩
  · have hlhs : (∫⁻ x, ENNReal.ofReal (mJacobian 0 φ x) * u x) = ∫⁻ x, u x := by
      refine lintegral_congr fun x ↦ ?_
      rw [mJacobian_zero, ENNReal.ofReal_one, one_mul]
    rw [hlhs, hfun, euclideanHausdorffMeasure_zero_eq_count,
      lintegral_indicator (measurableSet_singleton y₀), setLIntegral_const,
      Measure.count_singleton, mul_one]
  · rw [hfun]
    exact (measurable_const.indicator (measurableSet_singleton y₀)).aemeasurable

private lemma ae_rank_lt_fiber_null {k n m : ℕ} (hm : 1 ≤ m)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m) :
    ∀ᵐ y ∂μHE[m],
      μHE[k - m] ({x | finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m - 1} ∩
        φ ⁻¹' {y}) = 0 := by
  let R_lt : Set (EuclideanSpace ℝ (Fin k)) :=
    {x | finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m - 1}
  obtain ⟨x₀, hx₀⟩ := hrank_ex
  have hmk : m ≤ k := by
    have h1 := hx₀ ▸ LinearMap.finrank_range_le (fderiv ℝ φ x₀).toLinearMap
    simpa [finrank_euclideanSpace_fin] using h1
  have hmn : m ≤ n := by
    have h1 := hx₀ ▸ Submodule.finrank_le (LinearMap.range (fderiv ℝ φ x₀).toLinearMap)
    simpa [finrank_euclideanSpace_fin] using h1
  rcases lt_or_eq_of_le hmk with hlt_mk | rfl
  · have hae_all : ∀ᵐ y ∂μHE[m], ∀ j ∈ Finset.range m,
        μHE[k - m] ({x | finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = j} ∩
          φ ⁻¹' {y}) = 0 :=
      (ae_ball_iff (Finset.range m).countable_toSet).mpr fun j hj ↦
        ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_finrank_lt hm hlt_mk hmn
          (Finset.mem_range.mp hj) hφ
    filter_upwards [hae_all] with y hy
    refine measure_mono_null (fun x ⟨hxR, hxφ⟩ ↦ ?_)
      ((measure_biUnion_null_iff (Finset.range m).countable_toSet).mpr hy)
    have hlt : finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) < m := by
      have : finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m - 1 := hxR; omega
    exact mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr hlt, rfl, hxφ⟩
  · have hR_meas : MeasurableSet R_lt := by
      have hcomp : R_lt = {x | m ≤ finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap)}ᶜ := by
        ext x; simp only [R_lt, mem_compl_iff, mem_ofPred_eq]; omega
      exact hcomp ▸ (isOpen_finrank_range_ge hφ m).measurableSet.compl
    have harea := areaFormula_measure_of_locallyLipschitz hφ.locallyLipschitz hR_meas
    have hlhs0 : (∫⁻ x in R_lt, ENNReal.ofReal (mJacobian m φ x)) = 0 := by
      refine setLIntegral_eq_zero hR_meas fun x hx ↦ ?_
      have hlt : finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) < m := by
        have : finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m - 1 := hx; omega
      rw [mJacobian_def, (mJacobianLinear_eq_zero_iff _ m).mpr hlt, ENNReal.ofReal_zero]
      rfl
    rw [hlhs0] at harea
    have hfib_eq (y : EuclideanSpace ℝ (Fin n)) :
        μHE[0] (R_lt ∩ φ ⁻¹' {y}) =
          ∑' x : ↥(φ ⁻¹' {y}), (R_lt.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ≥0∞)) x.1 := by
      have hfib_m : MeasurableSet (R_lt ∩ φ ⁻¹' {y}) :=
        hR_meas.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)
      rw [euclideanHausdorffMeasure_zero_eq_count, Measure.count_apply hfib_m,
        ← ENNReal.tsum_set_one]
      let S : Set ↥(φ ⁻¹' {y}) := {x | x.1 ∈ R_lt}
      let e : ↥(R_lt ∩ φ ⁻¹' {y}) ≃ ↥S :=
        { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
          invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [e.tsum_eq (fun _ : ↥S ↦ (1 : ℝ≥0∞)), tsum_subtype S (fun _ ↦ (1 : ℝ≥0∞))]
      refine tsum_congr fun x ↦ ?_
      by_cases hx : x.1 ∈ R_lt <;> simp [S, hx]
    have haem : AEMeasurable (fun y ↦ μHE[0] (R_lt ∩ φ ⁻¹' {y})) μHE[m] :=
      (aemeasurable_tsum_fiber_of_locallyLipschitz hφ.locallyLipschitz
        (measurable_one.indicator hR_meas)).congr
        (Filter.Eventually.of_forall fun y ↦ (hfib_eq y).symm)
    filter_upwards [(lintegral_eq_zero_iff' haem).mp harea.symm] with y hy
    simpa only [Nat.sub_self, Pi.zero_apply] using hy

private lemma generalCoareaFormula_lintegral_aux {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ x, ENNReal.ofReal (mJacobian m φ x) * u x =
      ∫⁻ y, ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m]) ∧
    AEMeasurable (fun y ↦ ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - m]) μHE[m] := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact generalCoareaFormula_lintegral_aux_zero hφ hrank_le hu
  let U_m : Set (EuclideanSpace ℝ (Fin k)) :=
    {x | finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = m}
  let R_lt : Set (EuclideanSpace ℝ (Fin k)) :=
    {x | finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m - 1}
  have hUm_eq : U_m = {x | m ≤ finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap)} := by
    ext x; simp only [U_m, mem_ofPred_eq]
    exact ⟨fun h ↦ le_of_eq h.symm, fun h ↦ le_antisymm (hrank_le x) h⟩
  have hUm_open : IsOpen U_m := hUm_eq ▸ isOpen_finrank_range_ge hφ m
  have hR_eq : R_lt = U_mᶜ := by
    ext x; simp only [U_m, R_lt, mem_compl_iff, mem_ofPred_eq]; have hle := hrank_le x; omega
  have hR_meas : MeasurableSet R_lt := hR_eq ▸ hUm_open.measurableSet.compl
  have hdisj : Disjoint U_m R_lt := hR_eq ▸ disjoint_compl_right
  have hunion : U_m ∪ R_lt = univ := hR_eq ▸ union_compl_self U_m
  have hR_fib_null : ∀ᵐ y ∂μHE[m], μHE[k - m] (R_lt ∩ φ ⁻¹' {y}) = 0 :=
    ae_rank_lt_fiber_null hm hφ hrank_ex
  have hlhs_R : (∫⁻ x in R_lt, ENNReal.ofReal (mJacobian m φ x) * u x) = 0 := by
    refine setLIntegral_eq_zero hR_meas fun x hx ↦ ?_
    have hlt : finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) < m := by
      have : finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m - 1 := hx; omega
    have hJ0 : mJacobian m φ x = 0 := by
      rw [mJacobian_def]
      exact (mJacobianLinear_eq_zero_iff _ m).mpr hlt
    simp [hJ0]
  have hlhs_split : (∫⁻ x, ENNReal.ofReal (mJacobian m φ x) * u x) =
      ∫⁻ x in U_m, ENNReal.ofReal (mJacobian m φ x) * u x := by
    rw [← setLIntegral_univ, ← hunion, lintegral_union hR_meas hdisj, hlhs_R, add_zero]
  have hrhs_ae : (fun y ↦ ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - m]) =ᵐ[μHE[m]]
      fun y ↦ ∫⁻ x in U_m ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] := by
    filter_upwards [hR_fib_null] with y hy
    have hunion_y : φ ⁻¹' {y} = (U_m ∩ φ ⁻¹' {y}) ∪ (R_lt ∩ φ ⁻¹' {y}) := by
      rw [← union_inter_distrib_right, hunion, univ_inter]
    have hdisj_y : Disjoint (U_m ∩ φ ⁻¹' {y}) (R_lt ∩ φ ⁻¹' {y}) :=
      hdisj.mono inter_subset_left inter_subset_left
    have hR_y_meas : MeasurableSet (R_lt ∩ φ ⁻¹' {y}) :=
      hR_meas.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)
    conv_lhs => rw [hunion_y]
    rw [lintegral_union hR_y_meas hdisj_y, setLIntegral_measure_zero _ _ hy, add_zero]
  have hco_Um := coareaFormula_constantRank_lintegral hUm_open hφ.contDiffOn (fun _ hx ↦ hx) hu
  have haem_Um :=
    aemeasurable_fiber_setLIntegral_of_constantRank hUm_open hφ.contDiffOn (fun _ hx ↦ hx) hu
  refine ⟨?_, haem_Um.congr hrhs_ae.symm⟩
  rw [hlhs_split, hco_Um]
  exact lintegral_congr_ae hrhs_ae.symm

/-- **Theorem 3.4(ii) (`\label{Coarea gen}`, general weighted coarea formula)**: let
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` be of class `C^1` with maximum Jacobian
rank `m := max_x rank(Jφ(x))`. Then for every Borel measurable
`u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞`,
`∫⁻ x, ENNReal.ofReal (J_m φ(x)) * u x = ∫⁻ y, ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m]`. -/
theorem generalCoareaFormula_lintegral {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, ENNReal.ofReal (mJacobian m φ x) * u x =
      ∫⁻ y, ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m] :=
  (generalCoareaFormula_lintegral_aux hφ hrank_le hrank_ex hu).1

/-- Almost-everywhere `μHE[m]`-measurability of the `(k - m)`-dimensional fiber integral
`y ↦ ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - m]` (`SamplingDistrTheory.tex`, Theorem 3.4). -/
theorem aemeasurable_fiber_setLIntegral_of_general_rank {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    AEMeasurable (fun y ↦ ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - m]) μHE[m] :=
  (generalCoareaFormula_lintegral_aux hφ hrank_le hrank_ex hu).2

/-- **Theorem 3.4(i) (`\label{Coarea gen}`, general `(k - m)`-dimensional Hausdorff fiber-measure
coarea formula)**: for a `C^1` map `φ` of maximum rank `m` and any Borel set
`E ⊆ EuclideanSpace ℝ (Fin k)`, the fiber measure `y ↦ μHE[k - m] (E ∩ φ ⁻¹' {y})` is
`μHE[m]`-a.e. measurable and
`∫⁻ x in E, ENNReal.ofReal (J_m φ(x)) = ∫⁻ y, μHE[k - m] (E ∩ φ ⁻¹' {y}) ∂μHE[m]`. -/
theorem generalCoareaFormula_measure {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE : MeasurableSet E) :
    AEMeasurable (fun y ↦ μHE[k - m] (E ∩ φ ⁻¹' {y})) μHE[m] ∧
      ∫⁻ x in E, ENNReal.ofReal (mJacobian m φ x) =
        ∫⁻ y, μHE[k - m] (E ∩ φ ⁻¹' {y}) ∂μHE[m] := by
  obtain ⟨h1, haem1⟩ :=
    generalCoareaFormula_lintegral_aux hφ hrank_le hrank_ex (measurable_one.indicator hE)
  have hfib (y : EuclideanSpace ℝ (Fin n)) :
      (∫⁻ x in φ ⁻¹' {y}, E.indicator 1 x ∂μHE[k - m]) = μHE[k - m] (E ∩ φ ⁻¹' {y}) := by
    rw [lintegral_indicator hE, Measure.restrict_restrict hE]
    simp only [Pi.one_apply, setLIntegral_const, one_mul]
  rw [← lintegral_indicator hE]
  have hlhs : (∫⁻ x, E.indicator (fun x ↦ ENNReal.ofReal (mJacobian m φ x)) x) =
      ∫⁻ x, ENNReal.ofReal (mJacobian m φ x) * E.indicator 1 x := by
    refine lintegral_congr fun x ↦ ?_; by_cases hx : x ∈ E <;> simp [hx]
  refine ⟨haem1.congr (Filter.Eventually.of_forall hfib), ?_⟩
  rw [hlhs, h1]; exact lintegral_congr hfib

private lemma measurable_mJacobian_of_contDiff {k n : ℕ} (m : ℕ)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ) :
    Measurable (mJacobian m φ) := by
  have hcont : Continuous fun x ↦ ∏ i ∈ Finset.range m,
      (fderiv ℝ φ x).toLinearMap.singularValues i := by
    have hterm : ∀ i : ℕ, Continuous fun x ↦
        (fderiv ℝ φ x).toLinearMap.singularValues i := by
      intro i
      refine Continuous.comp
        (g := fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
          L.toLinearMap.singularValues i) ?_ (hφ.continuous_fderiv one_ne_zero)
      refine Metric.continuous_iff.mpr fun L ε hε ↦ ⟨ε, hε, fun L' hL' ↦ ?_⟩
      rw [dist_eq_norm] at hL'
      rw [Real.dist_eq]
      exact (LinearMap.abs_singularValues_sub_singularValues_le
        L'.toLinearMap L.toLinearMap i).trans_lt hL'
    have heq : (fun x ↦ ∏ i ∈ Finset.range m, (fderiv ℝ φ x).toLinearMap.singularValues i) =
        ∏ i ∈ Finset.range m, fun x ↦ (fderiv ℝ φ x).toLinearMap.singularValues i :=
      funext fun x ↦ (Finset.prod_apply x (Finset.range m)
        (fun i x ↦ (fderiv ℝ φ x).toLinearMap.singularValues i)).symm
    rw [heq]
    exact Finset.prod_induction (fun i x ↦ (fderiv ℝ φ x).toLinearMap.singularValues i)
      (fun f ↦ Continuous f) (fun _ _ ha hb ↦ ha.mul hb) continuous_const fun i _ ↦ hterm i
  have heq : mJacobian m φ =
      fun x ↦ ∏ i ∈ Finset.range m, (fderiv ℝ φ x).toLinearMap.singularValues i := by
    ext x
    rw [mJacobian_def, mJacobianLinear_def]
  rw [heq]
  exact hcont.measurable

private theorem generalCoareaFormula_pos_neg_integrable {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin k) → ℝ}
    (hint : Integrable (fun x ↦ u x * mJacobian m φ x)) :
    Integrable (fun x ↦ max (u x) 0 * mJacobian m φ x) ∧
      Integrable (fun x ↦ max (-u x) 0 * mJacobian m φ x) := by
  have hJ_nn : ∀ x, 0 ≤ mJacobian m φ x := mJacobian_nonneg m φ
  constructor
  · have hmul : (fun x ↦ max (u x) 0 * mJacobian m φ x) =
        fun x ↦ max (u x * mJacobian m φ x) 0 := by
      ext x; rw [max_mul_of_nonneg _ _ (hJ_nn x), zero_mul]
    rw [hmul]; exact hint.pos_part
  · have hmul : (fun x ↦ max (-u x) 0 * mJacobian m φ x) =
        fun x ↦ max (-(u x * mJacobian m φ x)) 0 := by
      ext x; rw [max_mul_of_nonneg _ _ (hJ_nn x), zero_mul, neg_mul]
    rw [hmul]; exact hint.neg_part

private theorem generalCoareaFormula_integral_nonneg {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    {v : EuclideanSpace ℝ (Fin k) → ℝ} (hv : Measurable v) (hv_nn : ∀ x, 0 ≤ v x)
    (hint : Integrable (fun x ↦ v x * mJacobian m φ x)) :
    (∀ᵐ y ∂μHE[m], IntegrableOn v (φ ⁻¹' {y}) μHE[k - m]) ∧
      Integrable (fun y ↦ ∫ x in φ ⁻¹' {y}, v x ∂μHE[k - m]) μHE[m] ∧
      ∫ x, v x * mJacobian m φ x = ∫ y, (∫ x in φ ⁻¹' {y}, v x ∂μHE[k - m]) ∂μHE[m] := by
  have hJ_nn : ∀ x, 0 ≤ mJacobian m φ x := mJacobian_nonneg m φ
  have hl_eq : (fun x ↦ ENNReal.ofReal (v x * mJacobian m φ x)) =
      fun x ↦ ENNReal.ofReal (mJacobian m φ x) * ENNReal.ofReal (v x) := by
    ext x; rw [mul_comm, ENNReal.ofReal_mul (hJ_nn x)]
  have hl_ne_top :
      (∫⁻ y, ∫⁻ x in φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[k - m] ∂μHE[m]) ≠ ⊤ := by
    have hco := generalCoareaFormula_lintegral hφ hrank_le hrank_ex
      (ENNReal.measurable_ofReal.comp hv)
    simp only [Function.comp_apply] at hco
    rw [← hco, ← hl_eq]
    have hnn : 0 ≤ᵐ[volume] fun x ↦ v x * mJacobian m φ x :=
      Filter.Eventually.of_forall fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)
    exact ((hasFiniteIntegral_iff_ofReal hnn).mp hint.2).ne
  have haem_fib :
      AEMeasurable (fun y ↦ ∫⁻ x in φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[k - m]) μHE[m] :=
    aemeasurable_fiber_setLIntegral_of_general_rank hφ hrank_le hrank_ex
      (ENNReal.measurable_ofReal.comp hv)
  have hae_fin :
      ∀ᵐ y ∂μHE[m], (∫⁻ x in φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[k - m]) < ⊤ :=
    ae_lt_top' haem_fib hl_ne_top
  have hae_int : ∀ᵐ y ∂μHE[m], IntegrableOn v (φ ⁻¹' {y}) μHE[k - m] := by
    filter_upwards [hae_fin] with y hy
    exact (lintegral_ofReal_ne_top_iff_integrable hv.aestronglyMeasurable
      (Filter.Eventually.of_forall hv_nn)).mp hy.ne
  have hae_ofReal :
      ∀ᵐ y ∂μHE[m], ENNReal.ofReal (∫ x in φ ⁻¹' {y}, v x ∂μHE[k - m]) =
        ∫⁻ x in φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[k - m] := by
    filter_upwards [hae_int] with y hy
    exact ofReal_integral_eq_lintegral_ofReal hy (Filter.Eventually.of_forall fun _ ↦ hv_nn _)
  have hae_toReal :
      (fun y ↦ ∫ x in φ ⁻¹' {y}, v x ∂μHE[k - m]) =ᵐ[μHE[m]]
        fun y ↦ (∫⁻ x in φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[k - m]).toReal := by
    filter_upwards [hae_ofReal] with y hy
    rw [← hy, ENNReal.toReal_ofReal (setIntegral_nonneg
      ((measurableSet_singleton y).preimage hφ.continuous.measurable) fun x _ ↦ hv_nn x)]
  have haesm_rhs :
      AEStronglyMeasurable (fun y ↦ ∫ x in φ ⁻¹' {y}, v x ∂μHE[k - m]) μHE[m] :=
    haem_fib.ennreal_toReal.aestronglyMeasurable.congr hae_toReal.symm
  have hrhs_int : Integrable (fun y ↦ ∫ x in φ ⁻¹' {y}, v x ∂μHE[k - m]) μHE[m] := by
    refine (lintegral_ofReal_ne_top_iff_integrable haesm_rhs
      (Filter.Eventually.of_forall fun y ↦ setIntegral_nonneg
        ((measurableSet_singleton y).preimage hφ.continuous.measurable)
        fun x _ ↦ hv_nn x)).mp ?_
    rwa [lintegral_congr_ae hae_ofReal]
  refine ⟨hae_int, hrhs_int, ?_⟩
  have hofReal_eq :
      ENNReal.ofReal (∫ x, v x * mJacobian m φ x) =
        ENNReal.ofReal (∫ y, (∫ x in φ ⁻¹' {y}, v x ∂μHE[k - m]) ∂μHE[m]) := by
    have hco := generalCoareaFormula_lintegral hφ hrank_le hrank_ex
      (ENNReal.measurable_ofReal.comp hv)
    simp only [Function.comp_apply] at hco
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)),
      ofReal_integral_eq_lintegral_ofReal hrhs_int (Filter.Eventually.of_forall fun y ↦
        setIntegral_nonneg ((measurableSet_singleton y).preimage hφ.continuous.measurable)
          fun x _ ↦ hv_nn x),
      lintegral_congr_ae hae_ofReal, hl_eq, hco]
  have hl_nn : 0 ≤ ∫ x, v x * mJacobian m φ x :=
    integral_nonneg fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)
  have hr_nn : 0 ≤ ∫ y, (∫ x in φ ⁻¹' {y}, v x ∂μHE[k - m]) ∂μHE[m] :=
    integral_nonneg fun y ↦ setIntegral_nonneg
      ((measurableSet_singleton y).preimage hφ.continuous.measurable) fun x _ ↦ hv_nn x
  rw [← ENNReal.toReal_ofReal hl_nn, ← ENNReal.toReal_ofReal hr_nn, hofReal_eq]

private theorem generalCoareaFormula_integral_all {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian m φ x)) :
    (∀ᵐ y ∂μHE[m], IntegrableOn u (φ ⁻¹' {y}) μHE[k - m]) ∧
      Integrable (fun y ↦ ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - m]) μHE[m] ∧
      ∫ x, u x * mJacobian m φ x = ∫ y, ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m] := by
  obtain ⟨hint_p, hint_n⟩ := generalCoareaFormula_pos_neg_integrable hint
  have hp := generalCoareaFormula_integral_nonneg hφ hrank_le hrank_ex
    (hu.max measurable_const) (fun _ ↦ le_max_right _ _) hint_p
  have hn := generalCoareaFormula_integral_nonneg hφ hrank_le hrank_ex
    (show Measurable fun x ↦ max (-u x) 0 from hu.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_n
  refine ⟨?_, (hp.2.1.sub hn.2.1).congr ?_, ?_⟩
  · filter_upwards [hp.1, hn.1] with y hyp hyn
    have hsub : u = (fun x ↦ max (u x) 0) - fun x ↦ max (-u x) 0 := by
      ext x; simp [max_zero_sub_max_neg_zero_eq_self]
    rw [hsub]; exact hyp.sub hyn
  · filter_upwards [hp.1, hn.1] with y hyp hyn
    have hfib_m : MeasurableSet (φ ⁻¹' {y}) :=
      (measurableSet_singleton y).preimage hφ.continuous.measurable
    rw [Pi.sub_apply, ← integral_sub hyp hyn]
    exact setIntegral_congr_fun hfib_m fun x _ ↦ by simp [max_zero_sub_max_neg_zero_eq_self]
  · have hsub : (fun x ↦ u x * mJacobian m φ x) =
        fun x ↦ max (u x) 0 * mJacobian m φ x - max (-u x) 0 * mJacobian m φ x := by
      ext x; rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    rw [hsub, integral_sub hint_p hint_n, hp.2.2, hn.2.2, ← integral_sub hp.2.1 hn.2.1]
    refine integral_congr_ae ?_
    filter_upwards [hp.1, hn.1] with y hyp hyn
    have hfib_m : MeasurableSet (φ ⁻¹' {y}) :=
      (measurableSet_singleton y).preimage hφ.continuous.measurable
    rw [← integral_sub hyp hyn]
    exact setIntegral_congr_fun hfib_m fun x _ ↦ by simp [max_zero_sub_max_neg_zero_eq_self]

/-- **Theorem 3.4(ii) (`\label{Coarea gen}`, `L¹` a.e. fiber integrability)**: if `φ` is `C^1` of
maximum rank `m` and `u * J_m φ ∈ L¹`, then for `μHE[m]`-almost every `y`, `u` is integrable on
`φ ⁻¹' {y}` under `μHE[k - m]`. -/
theorem ae_integrableOn_fiber_generalCoarea {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian m φ x)) :
    ∀ᵐ y ∂μHE[m], IntegrableOn u (φ ⁻¹' {y}) μHE[k - m] :=
  (generalCoareaFormula_integral_all hφ hrank_le hrank_ex hu hint).1

/-- **Theorem 3.4(ii) (`\label{Coarea gen}`, `L¹` outer integrability)**: if `φ` is `C^1` of
maximum rank `m` and `u * J_m φ ∈ L¹`, then `y ↦ ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - m]` is
`μHE[m]`-integrable. -/
theorem integrable_fiber_setIntegral_generalCoarea {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian m φ x)) :
    Integrable (fun y ↦ ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - m]) μHE[m] :=
  (generalCoareaFormula_integral_all hφ hrank_le hrank_ex hu hint).2.1

/-- **Theorem 3.4(ii) (`\label{Coarea gen}`, Bochner `L¹` general coarea formula)**: if `φ` is
`C^1` of maximum rank `m`, `u` is Borel measurable, and `u * J_m φ ∈ L¹`, then
`∫ x, u x * J_m φ(x) = ∫ y, ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m]`. -/
theorem generalCoareaFormula_integral {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian m φ x)) :
    ∫ x, u x * mJacobian m φ x = ∫ y, ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m] :=
  (generalCoareaFormula_integral_all hφ hrank_le hrank_ex hu hint).2.2

/-- **Theorem 3.4(ii) (`\label{Coarea gen}`, Bochner `L¹` general coarea formula on `E`)**: for a
`C^1` map `φ` of maximum rank `m`, a Borel set `E ⊆ EuclideanSpace ℝ (Fin k)`, and a Borel
measurable function `u` with `u * J_m φ ∈ L¹(E)`,
`∫ x in E, u x * J_m φ(x) = ∫ y, ∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m]`. -/
theorem generalCoareaFormula_setIntegral {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE : MeasurableSet E)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ u x * mJacobian m φ x) E) :
    ∫ x in E, u x * mJacobian m φ x =
      ∫ y, ∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m] := by
  have hint' : Integrable (fun x ↦ E.indicator u x * mJacobian m φ x) := by
    have heq : (fun x ↦ E.indicator u x * mJacobian m φ x) =
        E.indicator (fun x ↦ u x * mJacobian m φ x) := by
      ext x; by_cases hx : x ∈ E <;> simp [hx]
    rwa [heq, integrable_indicator_iff hE]
  have h1 := generalCoareaFormula_integral hφ hrank_le hrank_ex (hu.indicator hE) hint'
  have hlhs : (∫ x, E.indicator u x * mJacobian m φ x) = ∫ x in E, u x * mJacobian m φ x := by
    have heq : (fun x ↦ E.indicator u x * mJacobian m φ x) =
        E.indicator (fun x ↦ u x * mJacobian m φ x) := by
      ext x; by_cases hx : x ∈ E <;> simp [hx]
    rw [heq, integral_indicator hE]
  have hrhs (y : EuclideanSpace ℝ (Fin n)) :
      (∫ x in φ ⁻¹' {y}, E.indicator u x ∂μHE[k - m]) =
        ∫ x in E ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] := by
    rw [setIntegral_indicator hE, inter_comm]
  rw [← hlhs, h1]
  exact integral_congr_ae (Filter.Eventually.of_forall hrhs)

/-- **Remark 3.5(iii) (`\label{oss J>0}`)**: for `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ
(Fin n)` of class `C^1` with maximum rank `m : ℕ`, for `μHE[m]`-almost every `y`, we have
`0 < J_m φ(x)` for `μHE[k - m]`-almost every `x ∈ φ ⁻¹' {y}`. -/
theorem ae_mJacobian_pos_on_fiber_of_general_rank {k n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m) :
    ∀ᵐ y ∂μHE[m], ∀ᵐ x ∂(μHE[k - m].restrict (φ ⁻¹' {y})), 0 < mJacobian m φ x := by
  rcases eq_or_ne m 0 with rfl | _
  · exact Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [mJacobian_zero]; exact zero_lt_one
  let Z : Set (EuclideanSpace ℝ (Fin k)) := {x | mJacobian m φ x = 0}
  have hZ_eq : Z = {x | m ≤ finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap)}ᶜ := by
    ext x
    simp only [Z, mem_compl_iff, mem_ofPred_eq, mJacobian_def, mJacobianLinear_eq_zero_iff, not_le]
  have hZm : MeasurableSet Z := hZ_eq ▸ (isOpen_finrank_range_ge hφ m).measurableSet.compl
  obtain ⟨haem, hco⟩ := generalCoareaFormula_measure hφ hrank_le hrank_ex hZm
  have hzero_lhs : (∫⁻ x in Z, ENNReal.ofReal (mJacobian m φ x)) = 0 := by
    refine setLIntegral_eq_zero hZm fun x hx ↦ ?_
    have hx0 : mJacobian m φ x = 0 := hx
    simp [hx0]
  rw [hzero_lhs] at hco
  filter_upwards [(lintegral_eq_zero_iff' haem).mp hco.symm] with y hy
  rw [ae_iff, Measure.restrict_apply'
    ((measurableSet_singleton y).preimage hφ.continuous.measurable)]
  have hset : {x | ¬ 0 < mJacobian m φ x} ∩ φ ⁻¹' {y} = Z ∩ φ ⁻¹' {y} := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, not_lt, Z]
    exact ⟨fun ⟨hle, hxy⟩ ↦ ⟨le_antisymm hle (mJacobian_nonneg m φ x), hxy⟩,
      fun ⟨heq, hxy⟩ ↦ ⟨le_of_eq heq, hxy⟩⟩
  rwa [hset]

end GeneralCoarea

/-! ### 2. Pushforward Density at General Maximal Rank (`\label{teo Hausdorff}`, Theorem 4.7) -/

section GeneralRankDistribution

/-- Explicit pushforward density function
`f_Y(y) = ∫_{φ⁻¹(y)} (f_X(x) / J_m φ(x)) dμHE[k - m](x)` for `y ∈ range φ` and `0` otherwise
(`SamplingDistrTheory.tex`, Theorem 4.7 `\label{teo Hausdorff}`). -/
def generalImageDensityOfRank {k n : ℕ} (m : ℕ)
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if y ∈ range φ then
    ∫ x in φ ⁻¹' {y}, f_X x / mJacobian m φ x ∂μHE[k - m]
  else 0

/-- Definitional unfolding of `generalImageDensityOfRank`. -/
theorem generalImageDensityOfRank_def {k n : ℕ} (m : ℕ)
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    generalImageDensityOfRank m φ f_X y = by
      classical
      exact if y ∈ range φ then
        ∫ x in φ ⁻¹' {y}, f_X x / mJacobian m φ x ∂μHE[k - m]
      else 0 := by
  rfl

/-- `generalImageDensityOfRank` vanishes outside `range φ`. -/
theorem generalImageDensityOfRank_eq_zero_of_notMem_range {k n : ℕ} (m : ℕ)
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ range φ) :
    generalImageDensityOfRank m φ f_X y = 0 := by
  dsimp only [generalImageDensityOfRank]
  split_ifs
  rfl

private lemma map_hasMeasureDensity_of_rank_zero {k n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure μ]
    {f_X : EuclideanSpace ℝ (Fin k) → ℝ} (hμ : HasMeasureDensity μ volume f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ 0) :
    HasMeasureDensity (Measure.map φ μ) μHE[0] (generalImageDensityOfRank 0 φ f_X) := by
  have hconst : ∀ x, φ x = φ 0 := const_of_finrank_le_zero hφ hrank_le
  set y₀ : EuclideanSpace ℝ (Fin n) := φ 0
  have hrange : range φ = {y₀} := by
    ext y; simp [hconst, y₀, eq_comm]
  have hf_int : Integrable f_X volume := by
    refine (lintegral_ofReal_ne_top_iff_integrable hμ.1.aestronglyMeasurable hμ.2.1).mp ?_
    have huniv := congrArg (· univ) hμ.2.2
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    rw [← huniv]
    exact measure_ne_top μ univ
  have hdens_eq : generalImageDensityOfRank 0 φ f_X =
      ({y₀} : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ ∫ x, f_X x) := by
    ext y
    rw [generalImageDensityOfRank_def, hrange]
    by_cases hy : y = y₀
    · subst hy
      have hpre : φ ⁻¹' {y₀} = univ := by ext x; simp [hconst x, y₀]
      rw [ite_eq_left (mem_singleton y₀), indicator_of_mem (mem_singleton y₀), hpre,
        Measure.restrict_univ, Nat.sub_zero, euclideanHausdorffMeasure_fin_eq_volume]
      simp only [mJacobian_zero, div_one]
    · rw [ite_eq_right (show y ∉ ({y₀} : Set (EuclideanSpace ℝ (Fin n))) from hy),
        indicator_of_notMem hy]
  have hmeas_d : Measurable (generalImageDensityOfRank 0 φ f_X) := by
    rw [hdens_eq]; exact measurable_const.indicator (measurableSet_singleton y₀)
  have hnn_int : 0 ≤ ∫ x, f_X x := integral_nonneg_of_ae hμ.2.1
  have hnn_d : ∀ y, 0 ≤ generalImageDensityOfRank 0 φ f_X y := fun y ↦ by
    rw [hdens_eq]
    by_cases hy : y ∈ ({y₀} : Set (EuclideanSpace ℝ (Fin n)))
    · rw [indicator_of_mem hy]; exact hnn_int
    · rw [indicator_of_notMem hy]
  have hofReal_int : ENNReal.ofReal (∫ x, f_X x) = μ univ := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int hμ.2.1]
    have huniv := congrArg (· univ) hμ.2.2
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    exact huniv.symm
  refine ⟨hmeas_d.aemeasurable, Filter.Eventually.of_forall hnn_d, ?_⟩
  ext A hA
  rw [Measure.map_apply hφ.continuous.measurable hA, withDensity_apply _ hA,
    ← lintegral_indicator hA, euclideanHausdorffMeasure_zero_eq_count, lintegral_count]
  have htsum : (∑' y : EuclideanSpace ℝ (Fin n),
      A.indicator (fun y ↦ ENNReal.ofReal (generalImageDensityOfRank 0 φ f_X y)) y) =
      A.indicator (fun _ ↦ μ univ) y₀ := by
    rw [tsum_eq_single y₀]
    · by_cases hyA : y₀ ∈ A
      · rw [indicator_of_mem hyA, indicator_of_mem hyA, hdens_eq,
          indicator_of_mem (mem_singleton y₀), hofReal_int]
      · rw [indicator_of_notMem hyA, indicator_of_notMem hyA]
    · intro y hy
      by_cases hyA : y ∈ A
      · rw [indicator_of_mem hyA, hdens_eq, indicator_of_notMem hy, ENNReal.ofReal_zero]
      · rw [indicator_of_notMem hyA]
  rw [htsum]
  by_cases hyA : y₀ ∈ A
  · have hpre : φ ⁻¹' A = univ := by ext x; simp [hconst x, y₀, hyA]
    rw [hpre, indicator_of_mem hyA]
  · have hpre : φ ⁻¹' A = ∅ := by ext x; simp [hconst x, y₀, hyA]
    rw [hpre, indicator_of_notMem hyA, measure_empty]

/-- Finite-measure pushforward form of Theorem 4.7 (`\label{teo Hausdorff}`): if `μ` is a finite
measure on `EuclideanSpace ℝ (Fin k)` with Lebesgue density `f_X` and `φ` is of class `C^1` with
maximum rank `m : ℕ` attained `volume`-almost everywhere, then `Measure.map φ μ` has density
`generalImageDensityOfRank m φ f_X` with respect to `μHE[m]`. -/
theorem map_hasMeasureDensity_of_rank {k n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure μ]
    {f_X : EuclideanSpace ℝ (Fin k) → ℝ} (hμ : HasMeasureDensity μ volume f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    (hrank_ae : ∀ᵐ x ∂volume, 0 < mJacobian m φ x) :
    HasMeasureDensity (Measure.map φ μ) μHE[m] (generalImageDensityOfRank m φ f_X) := by
  rcases eq_or_ne m 0 with rfl | _
  · exact map_hasMeasureDensity_of_rank_zero hμ hφ hrank_le
  let g_X : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ max (hμ.1.mk f_X x) 0
  have hg_meas : Measurable g_X := hμ.1.measurable_mk.max measurable_const
  have hg_ae : g_X =ᵐ[volume] f_X := by
    filter_upwards [hμ.1.ae_eq_mk, hμ.2.1] with x hmk hnn
    dsimp [g_X]; rw [← hmk]; exact max_eq_left hnn
  have hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (g_X x)) := by
    rw [hμ.2.2]; refine withDensity_congr_ae ?_
    filter_upwards [hg_ae] with x hx; rw [hx]
  have hJm_meas : Measurable (mJacobian m φ) := measurable_mJacobian_of_contDiff m hφ
  let u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (g_X x / mJacobian m φ x)
  have hu : Measurable u := ENNReal.measurable_ofReal.comp (hg_meas.div hJm_meas)
  let H : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun y ↦ ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - m]
  have hH_aem : AEMeasurable H μHE[m] :=
    aemeasurable_fiber_setLIntegral_of_general_rank hφ hrank_le hrank_ex hu
  have hmap_eq : Measure.map φ μ = μHE[m].withDensity H := by
    ext A hA
    rw [Measure.map_apply hφ.continuous.measurable hA, withDensity_apply _ hA, hμ_eq,
      withDensity_apply _ (hA.preimage hφ.continuous.measurable),
      ← lintegral_indicator (hA.preimage hφ.continuous.measurable)]
    have hlhs_congr :
        (∫⁻ x, (φ ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (g_X x)) x) =
          ∫⁻ x, ENNReal.ofReal (mJacobian m φ x) * ((φ ⁻¹' A).indicator u x) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrank_ae] with x hxJ
      by_cases hxA : x ∈ φ ⁻¹' A
      · rw [indicator_of_mem hxA, indicator_of_mem hxA]; dsimp only [u]
        rw [← ENNReal.ofReal_mul (mJacobian_nonneg m φ x), mul_div_cancel₀ _ hxJ.ne']
      · simp [hxA]
    rw [hlhs_congr,
      generalCoareaFormula_lintegral hφ hrank_le hrank_ex
        (hu.indicator (hA.preimage hφ.continuous.measurable)),
      ← lintegral_indicator hA]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      refine setLIntegral_congr_fun ((measurableSet_singleton y).preimage hφ.continuous.measurable)
        fun x hx ↦ ?_
      have hxA : x ∈ φ ⁻¹' A := by change φ x ∈ A; rw [show φ x = y from hx]; exact hy
      exact indicator_of_mem hxA u
    · rw [indicator_of_notMem hy]
      refine setLIntegral_eq_zero
        ((measurableSet_singleton y).preimage hφ.continuous.measurable) fun x hx ↦ ?_
      refine indicator_of_notMem (fun hxA ↦ hy ?_) u
      have hxy : φ x = y := hx; rwa [← hxy]
  have hH_lt_top : ∀ᵐ y ∂μHE[m], H y < ⊤ := by
    refine ae_lt_top' hH_aem ?_
    have huniv := congrArg (· univ) hmap_eq
    rw [Measure.map_apply hφ.continuous.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    rw [← huniv]; exact measure_ne_top μ univ
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null
    (ae_iff.mp hg_ae)
  have hfib_N₀ : ∀ᵐ y ∂μHE[m], μHE[k - m] (N₀ ∩ φ ⁻¹' {y}) = 0 := by
    obtain ⟨haem0, hco0⟩ := generalCoareaFormula_measure hφ hrank_le hrank_ex hN₀_meas
    have hlhs0 : (∫⁻ x in N₀, ENNReal.ofReal (mJacobian m φ x)) = 0 :=
      setLIntegral_measure_zero N₀ (fun x ↦ ENNReal.ofReal (mJacobian m φ x)) hN₀_null
    rw [hlhs0] at hco0
    exact (lintegral_eq_zero_iff' haem0).mp hco0.symm
  have hdens_ae : generalImageDensityOfRank m φ f_X =ᵐ[μHE[m]] fun y ↦ (H y).toReal := by
    filter_upwards [hH_lt_top, hfib_N₀] with y hy_top hy_N₀
    by_cases hyr : y ∈ range φ
    · have hae_fib : (fun x ↦ g_X x / mJacobian m φ x) =ᵐ[μHE[k - m].restrict (φ ⁻¹' {y})]
          fun x ↦ f_X x / mJacobian m φ x := by
        rw [Filter.EventuallyEq, ae_iff,
          Measure.restrict_apply' ((measurableSet_singleton y).preimage hφ.continuous.measurable)]
        refine measure_mono_null (fun x hx ↦ ?_) hy_N₀
        exact ⟨hN₀_sub fun hgf ↦ hx.1 (by simp [hgf]), hx.2⟩
      have hnn_fib : 0 ≤ᵐ[μHE[k - m].restrict (φ ⁻¹' {y})]
          fun x ↦ f_X x / mJacobian m φ x := by
        filter_upwards [hae_fib] with x hx
        rw [← hx]; exact div_nonneg (le_max_right _ _) (mJacobian_nonneg m φ x)
      have haesm_fib : AEStronglyMeasurable (fun x ↦ f_X x / mJacobian m φ x)
          (μHE[k - m].restrict (φ ⁻¹' {y})) :=
        (hg_meas.div hJm_meas).aestronglyMeasurable.congr hae_fib
      have hint_eq : (∫ x in φ ⁻¹' {y}, f_X x / mJacobian m φ x ∂μHE[k - m]) = (H y).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae hnn_fib haesm_fib]
        congr 1
        refine lintegral_congr_ae (hae_fib.symm.mono fun x hx ↦ ?_)
        have hx' : f_X x / mJacobian m φ x = g_X x / mJacobian m φ x := hx
        dsimp only [u]; rw [hx']
      dsimp only [generalImageDensityOfRank]; split_ifs; exact hint_eq
    · have hemp : φ ⁻¹' {y} = ∅ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro rfl; exact hyr (mem_range_self x)
      dsimp only [generalImageDensityOfRank, H]; split_ifs
      rw [hemp, setLIntegral_measure_zero _ _ (by simp), ENNReal.toReal_zero]
  have hH_ae_eq : (fun y ↦ ENNReal.ofReal (generalImageDensityOfRank m φ f_X y)) =ᵐ[μHE[m]] H := by
    filter_upwards [hdens_ae, hH_lt_top] with y hy hy_top
    rw [hy, ENNReal.ofReal_toReal hy_top.ne]
  refine ⟨?_, ?_, ?_⟩
  · exact (ENNReal.measurable_toReal.aemeasurable.comp_aemeasurable hH_aem).congr
      hdens_ae.symm
  · filter_upwards [hdens_ae] with y hy; rw [hy]; exact ENNReal.toReal_nonneg
  · rw [hmap_eq]; exact withDensity_congr_ae hH_ae_eq.symm

/-- **Theorem 4.7 (`\label{teo Hausdorff}`)**: let `X : Ω → EuclideanSpace ℝ (Fin k)` be an
absolutely continuous random vector with density `f_X` on a probability space `(Ω, Σ, P)`, and let
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` be of class `C^1` with maximum Jacobian
rank `m : ℕ` attained Lebesgue-almost everywhere. Then `Y = φ ∘ X` has density
`generalImageDensityOfRank m φ f_X` with respect to `μHE[m]`. -/
theorem distribution_hasMeasureDensity_of_rank {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k n m : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (hrank_le : ∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ m)
    (hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = m)
    (hrank_ae : ∀ᵐ x ∂volume, 0 < mJacobian m φ x) :
    HasMeasureDensity (P.map (φ ∘ X)) μHE[m] (generalImageDensityOfRank m φ f_X) := by
  have hfin : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.continuous.aemeasurable hX.1]
  exact map_hasMeasureDensity_of_rank hX.2 hφ hrank_le hrank_ex hrank_ae

/-- **Source erratum counterexample for Theorem 4.7 (`\label{teo Hausdorff}`, line 579)**:
without the standing almost-everywhere maximal-rank hypothesis `∀ᵐ x ∂volume, 0 < mJacobian m φ x`,
Theorem 4.7 fails even for `k = n = m = 1`, `X ~ 𝒩(0, 1)`, and a `C^1` map
`φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)` of maximum rank `1` (attained on the
open half-line `(0, ∞)`): the `C^1` cutoff `φ(x) = max(x, 0)^2` maps `X ~ 𝒩(0, 1)` to a law with
an atom at `0` of mass `P(X ≤ 0) > 0`, which admits no density with respect to `μHE[1]`. -/
theorem generalRank_erratum_counterexample :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure P)
      (f_X : EuclideanSpace ℝ (Fin 1) → ℝ)
      (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsAbsContRandomVec id P f_X ∧
      ContDiff ℝ 1 φ ∧
      (∀ x, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ 1) ∧
      (∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = 1) ∧
      ¬ ∃ f_Y : EuclideanSpace ℝ (Fin 1) → ℝ,
        HasMeasureDensity (P.map (φ ∘ id)) μHE[1] f_Y := by
  let e1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (ProbabilityTheory.gaussianReal 0 1).map e1
  have hP_prob : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  let f_X : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 (x.ofLp 0)
  have hX : IsAbsContRandomVec id P f_X := by
    refine ⟨aemeasurable_id,
      ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).measurable).aemeasurable,
      ae_of_all _ fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _, ?_⟩
    have hmp : MeasurePreserving e1 volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.trans
        (PiLp.volume_preserving_toLp (Fin 1))
    rw [Measure.map_id]
    ext E hE
    dsimp only [P]
    rw [Measure.map_apply e1.measurable hE,
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (e1.measurable hE), withDensity_apply _ hE,
      ← lintegral_indicator (e1.measurable hE), ← lintegral_indicator hE,
      ← hmp.lintegral_comp_emb e1.measurableEmbedding _]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : e1 t ∈ E
    · have ht' : t ∈ e1 ⁻¹' E := ht
      rw [indicator_of_mem ht, indicator_of_mem ht']
      simp [f_X, e1, ProbabilityTheory.gaussianPDF_def]
    · have ht' : t ∉ e1 ⁻¹' E := ht
      rw [indicator_of_notMem ht, indicator_of_notMem ht']
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then t ^ 2 else 0
  let g' : ℝ → ℝ := fun t ↦ if 0 ≤ t then 2 * t else 0
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hev : g =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp [g, not_le.mpr hs]
      have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
      simpa [g', not_le.mpr hlt] using hd0.congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [zero_add]
      have hslope : (fun s : ℝ ↦ s⁻¹ • (g s - g 0)) = fun s ↦ if 0 ≤ s then s else 0 := by
        ext s
        by_cases hs : s = 0
        · subst hs; simp [g]
        · by_cases hpos : 0 ≤ s
          · simp [g, hpos, smul_eq_mul, sq]
            field_simp
          · simp [g, hpos]
      rw [hslope]
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hcont : Continuous (fun s : ℝ ↦ if 0 ≤ s then s else 0) := by
        have hmax : (fun s : ℝ ↦ if 0 ≤ s then s else 0) = fun s ↦ max s 0 := by
          ext s; by_cases hs : 0 ≤ s <;> simp [hs]; linarith
        rw [hmax]
        exact continuous_id.max continuous_zero
      simpa [g'] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    · have hev : g =ᶠ[𝓝 t] fun s : ℝ ↦ s * s := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [g, hs.le, sq]
      have hd2 : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      simpa [g', hgt.le, two_mul] using hd2.congr_of_eventuallyEq hev
  have hg_contDiff : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hg_deriv t).differentiableAt, ?_⟩
    have hderiv_eq : deriv g = g' := funext fun t ↦ (hg_deriv t).deriv
    rw [hderiv_eq]
    have hmax' : g' = fun s : ℝ ↦ max (2 * s) 0 := by
      ext s; by_cases hs : 0 ≤ s <;> simp [g', hs]; linarith
    rw [hmax']
    exact (continuous_const.mul continuous_id).max continuous_zero
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ g (x.ofLp 0))
  have hφ_cd : ContDiff ℝ 1 φ := by
    have hlin : ContDiff ℝ 1 (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap :=
      ContinuousLinearMap.contDiff _
    have hcomp : φ =
        (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap ∘
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦
            g ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x)) := rfl
    rw [hcomp]
    refine hlin.comp (contDiff_pi.mpr fun _ ↦ ?_)
    exact hg_contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hrank_le (x : EuclideanSpace ℝ (Fin 1)) :
      finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) ≤ 1 := by
    calc finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap)
        ≤ finrank ℝ (EuclideanSpace ℝ (Fin 1)) := Submodule.finrank_le _
      _ = 1 := by simp
  have hrank_ex : ∃ x₀, finrank ℝ (LinearMap.range (fderiv ℝ φ x₀).toLinearMap) = 1 := by
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    refine ⟨x₀, le_antisymm (hrank_le x₀) ?_⟩
    have hfd_apply : (fderiv ℝ φ x₀) x₀ = WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) := by
      have hg1 : HasDerivAt g 2 1 := by simpa [g'] using hg_deriv 1
      have hp0 : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
      have hsc : HasFDerivAt (g ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x₀ :=
        hg1.comp_hasFDerivAt x₀ hp0
      have hwrap : HasFDerivAt φ
          ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun _ : Fin 1 ↦
              (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x₀ :=
        (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x₀
          (hasFDerivAt_pi.mpr fun _ ↦ hsc)
      rw [hwrap.fderiv]
      ext i; fin_cases i; simp [x₀]
    have hne : (fderiv ℝ φ x₀) x₀ ≠ 0 := by
      rw [hfd_apply]
      intro h0
      have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h0
      simp at h0'
    exact finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨(fderiv ℝ φ x₀) x₀, LinearMap.mem_range.mpr ⟨x₀, rfl⟩⟩, by simp [hne]⟩
  refine ⟨P, hP_prob, f_X, φ, hX, hφ_cd, hrank_le, hrank_ex, ?_⟩
  rintro ⟨f_Y, hf_Y⟩
  have hatom_pos : 0 < (P.map (φ ∘ id)) ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [Measure.map_apply (hφ_cd.continuous.measurable.comp measurable_id)
      (measurableSet_singleton 0)]
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ≤ 0}
    have hsub : S ⊆ (φ ∘ id) ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
      intro x hx
      simp only [comp_apply, id_eq, mem_preimage, mem_singleton_iff]
      ext i; fin_cases i
      by_cases hx0 : x.ofLp 0 = 0
      · simp [φ, g, hx0]
      · have hlt : x.ofLp 0 < 0 := lt_of_le_of_ne hx hx0
        simp [φ, g, not_le.mpr hlt]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    change 0 < (Measure.map (⇑e1) (ProbabilityTheory.gaussianReal 0 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Iic 0)
    rw [Measure.map_apply e1.measurable (measurableSet_Iic.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).measurable),
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (e1.measurable (measurableSet_Iic.preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).measurable))]
    rw [setLIntegral_pos_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)]
    have hpre_eq :
        e1 ⁻¹' ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Iic 0) = Iic (0 : ℝ) := by
      ext t; simp [e1]
    have hsupp : Function.support (ProbabilityTheory.gaussianPDF 0 1) = univ := by
      ext t
      simp
    rw [hpre_eq, hsupp, univ_inter, Real.volume_Iic]
    simp
  have hnull_sing : μHE[1] ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by
    rw [euclideanHausdorffMeasure_fin_eq_volume]
    exact measure_singleton (0 : EuclideanSpace ℝ (Fin 1))
  have hzero_rhs : (P.map (φ ∘ id)) ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by
    rw [hf_Y.2.2, withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ hnull_sing]
  exact hatom_pos.ne' hzero_rhs

end GeneralRankDistribution

end Papers.arxiv_2110_01441
