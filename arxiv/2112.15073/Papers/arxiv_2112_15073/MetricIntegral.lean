module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15073.Defs
public import Papers.arxiv_2112_15073.GeneralProperties
public import Papers.arxiv_2112_15073.MetricTheta

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Integral Formula for the `μ`-Norm under Regularity Conditions

This module formalizes the regularity conditions **C1** and **C2** together with the exact
integral formula for the squared `μ`-norm on compact metric spaces:

* `Papers.«arxiv-2112.15073».ConditionC1`: continuity of the local concentration function
  `θ(x) = lim_{ε → 0⁺} ‖W π_{B_ε(x)}‖²`.
* `Papers.«arxiv-2112.15073».ConditionC2`: uniform two-sided `L²` localizability of `W` on open
  sets of small diameter with controlled multiplicative error `γ(ε) → 0`.
* `Papers.«arxiv-2112.15073».muNormSq_eq_integral_thetaFn` (`prop:dim=int`): equality
  `‖W‖_μ² = ∫ x, θ(x) ∂μ` whenever `X` is compact and `W` satisfies **C1** and **C2**.

All statements and proofs hold under standard Lean axioms.

## Source correspondence

* Section 5, Conditions **C1**–**C2** and Proposition `prop:dim=int`.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology

section Conditions

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsFiniteMeasure μ] (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)

/-- Condition **C1**: the local concentration function `thetaFn μ W` is continuous on `X`. -/
def ConditionC1 : Prop :=
  Continuous (thetaFn μ W)

theorem conditionC1_def : ConditionC1 μ W = Continuous (thetaFn μ W) := by
  rw [ConditionC1]

@[simp]
theorem conditionC1_iff : ConditionC1 μ W ↔ Continuous (thetaFn μ W) :=
  Iff.rfl

/-- Condition **C2**: there exist `c > 0` and `γ : ℝ → ℝ` tending to `0` from the right at `0`
such that every open set `O` of diameter `≤ ε` and every `x ∈ O` admit `f = π_O f` in `L²(X, μ)`
satisfying `c < ‖f y‖ < c⁻¹` almost everywhere on `O` and `|‖W f‖² - θ(x) ‖f‖²| ≤ γ(ε) ‖f‖²`. -/
def ConditionC2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ γ : ℝ → ℝ, Filter.Tendsto γ (𝓝[>] 0) (𝓝 0) ∧
    ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃O : Set X⦄, (hO : IsOpen O) → Metric.diam O ≤ ε →
      ∀ x ∈ O, ∃ f : Lp ℂ 2 μ,
        projSet μ hO.measurableSet f = f ∧
        (∀ᵐ y ∂μ, y ∈ O → c < ‖f y‖ ∧ ‖f y‖ < c⁻¹) ∧
        |‖W f‖ ^ 2 - thetaFn μ W x * ‖f‖ ^ 2| ≤ γ ε * ‖f‖ ^ 2

theorem conditionC2_def :
    ConditionC2 μ W =
      (∃ c : ℝ, 0 < c ∧ ∃ γ : ℝ → ℝ, Filter.Tendsto γ (𝓝[>] 0) (𝓝 0) ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃O : Set X⦄, (hO : IsOpen O) → Metric.diam O ≤ ε →
          ∀ x ∈ O, ∃ f : Lp ℂ 2 μ,
            projSet μ hO.measurableSet f = f ∧
            (∀ᵐ y ∂μ, y ∈ O → c < ‖f y‖ ∧ ‖f y‖ < c⁻¹) ∧
            |‖W f‖ ^ 2 - thetaFn μ W x * ‖f‖ ^ 2| ≤ γ ε * ‖f‖ ^ 2) := by
  rw [ConditionC2]

@[simp]
theorem conditionC2_iff :
    ConditionC2 μ W ↔
      ∃ c : ℝ, 0 < c ∧ ∃ γ : ℝ → ℝ, Filter.Tendsto γ (𝓝[>] 0) (𝓝 0) ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃O : Set X⦄, (hO : IsOpen O) → Metric.diam O ≤ ε →
          ∀ x ∈ O, ∃ f : Lp ℂ 2 μ,
            projSet μ hO.measurableSet f = f ∧
            (∀ᵐ y ∂μ, y ∈ O → c < ‖f y‖ ∧ ‖f y‖ < c⁻¹) ∧
            |‖W f‖ ^ 2 - thetaFn μ W x * ‖f‖ ^ 2| ≤ γ ε * ‖f‖ ^ 2 :=
  Iff.rfl

end Conditions

section IntegralFormula

private lemma sq_sub_two_mul_le_sq {a b d : ℝ} (hb : 0 ≤ b)
    (h : b ≤ a + d) : b ^ 2 - 2 * b * d ≤ a ^ 2 := by
  by_cases hbd : b ≤ d
  · have h1 : b ^ 2 - 2 * b * d = b * (b - 2 * d) := by ring
    have h2 : b - 2 * d ≤ 0 := by linarith
    exact h1.trans_le ((mul_nonpos_of_nonneg_of_nonpos hb h2).trans (sq_nonneg a))
  · have h1 : 0 ≤ b - d := by linarith
    have h2 : b - d ≤ a := by linarith
    have h3 : (b - d) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ h1 h2 2
    linarith [sq_nonneg d]

private lemma norm_projSet_sq_eq_setIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    ‖projSet μ hs f‖ ^ 2 = ∫ x in s, ‖f x‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [projSet_apply_ae μ hs f] with x hx
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

private lemma projSet_eq_add_sdiff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {Y A : Set X} (hY : MeasurableSet Y) (hA : MeasurableSet A)
    (hYA : Y ⊆ A) (f : Lp ℂ 2 μ) :
    projSet μ hA f = projSet μ hY f + projSet μ (hA.diff hY) f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (projSet μ hY f) (projSet μ (hA.diff hY) f),
    projSet_apply_ae μ hA f, projSet_apply_ae μ hY f,
    projSet_apply_ae μ (hA.diff hY) f] with z hadd hzA hzY hzD
  rw [hadd, Pi.add_apply, hzA, hzY, hzD]
  by_cases h1 : z ∈ A <;> by_cases h2 : z ∈ Y
  · simp [h1, h2]
  · simp [h1, h2]
  · exact False.elim (h1 (hYA h2))
  · simp [h1, h2]

private lemma norm_sq_pos_of_projSet_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A) (hμA : 0 < μ A)
    {f : Lp ℂ 2 μ} (hf : projSet μ hA f = f) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ᵐ y ∂μ, y ∈ A → c < ‖f y‖ ∧ ‖f y‖ < c⁻¹) :
    0 < ‖f‖ ^ 2 := by
  have hμA_pos : 0 < μ.real A := ENNReal.toReal_pos hμA.ne' (measure_ne_top μ A)
  have hf_sq : ‖f‖ ^ 2 = ∫ y in A, ‖f y‖ ^ 2 ∂μ := by
    conv_lhs => rw [← hf]
    exact norm_projSet_sq_eq_setIntegral μ hA f
  have hlow_ae : ∀ᵐ y ∂μ.restrict A, c ^ 2 ≤ ‖f y‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hbound] with y hyA hy
    exact pow_le_pow_left₀ hc.le (hy hyA).1.le 2
  have hint_f : Integrable (fun y ↦ ‖f y‖ ^ 2) μ :=
    (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hlow : c ^ 2 * μ.real A ≤ ‖f‖ ^ 2 := by
    calc
      c ^ 2 * μ.real A = ∫ _ in A, c ^ 2 ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in A, ‖f y‖ ^ 2 ∂μ :=
        integral_mono_ae (integrableOn_const (hs := measure_ne_top μ A))
          hint_f.integrableOn hlow_ae
      _ = ‖f‖ ^ 2 := hf_sq.symm
  exact lt_of_lt_of_le (mul_pos (pow_pos hc 2) hμA_pos) hlow

private lemma exists_ball_aePartition {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : AEPartition μ Set.univ, ∀ k, ∃ y : X, κ.part k ⊆ Metric.ball y (ε / 4) := by
  classical
  obtain ⟨t, _, htfin, htcov⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := X)) (by positivity : 0 < ε / 4)
  let fset : Finset X := htfin.toFinset
  let K : ℕ := fset.card
  let y : Fin K → X := fun k ↦ (fset.equivFin.symm k).1
  let P : Fin K → Set X := fun k ↦
    Metric.ball (y k) (ε / 4) \ ⋃ (i : Fin K) (_ : i < k), Metric.ball (y i) (ε / 4)
  have hP_meas : ∀ k : Fin K, MeasurableSet (P k) := fun k ↦
    measurableSet_ball.diff
      (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_ball)
  have hP_disj : ∀ i j : Fin K, i ≠ j → μ (P i ∩ P j) = 0 := by
    intro i j hij
    have hinter : P i ∩ P j = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxi hxj
      rcases hij.lt_or_gt with hlt | hlt
      · exact hxj.2 (mem_iUnion₂.2 ⟨i, hlt, hxi.1⟩)
      · exact hxi.2 (mem_iUnion₂.2 ⟨j, hlt, hxj.1⟩)
    rw [hinter, measure_empty]
  have hP_cov : (Set.univ : Set X) \ ⋃ k : Fin K, P k = ∅ := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion,
      Set.mem_empty_iff_false, iff_false, not_not]
    have hx := htcov (mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨z, hzt, hxz⟩ := hx
    have hzf : z ∈ fset := htfin.mem_toFinset.2 hzt
    let ks : Finset (Fin K) := Finset.univ.filter fun k ↦ x ∈ Metric.ball (y k) (ε / 4)
    have hks : ks.Nonempty := ⟨fset.equivFin ⟨z, hzf⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa [y] using hxz⟩⟩
    let k₀ := ks.min' hks
    have hk₀ := Finset.mem_filter.1 (Finset.min'_mem ks hks)
    refine ⟨k₀, hk₀.2, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro i hi hxi
    exact hi.not_ge (Finset.min'_le ks i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hxi⟩))
  refine ⟨⟨K, P, hP_meas, fun _ ↦ by simp, by simp [hP_cov], hP_disj⟩, fun k ↦
    ⟨y k, sdiff_subset⟩⟩

private lemma integral_aePartition_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (χ : AEPartition μ Set.univ) {g : X → ℝ} (hg : Integrable g μ) :
    ∑ i : Fin χ.size, ∫ x in χ.part i, g x ∂μ = ∫ x, g x ∂μ := by
  have hdisj : Pairwise (Function.onFun (AEDisjoint μ) χ.part) := fun i j hij ↦
    χ.ae_pairwiseDisjoint i j hij
  have hmeas : ∀ i, NullMeasurableSet (χ.part i) μ := fun i ↦
    (χ.measurableSet_part i).nullMeasurableSet
  have hunion : ∫ x in ⋃ i, χ.part i, g x ∂μ = ∑' i : Fin χ.size, ∫ x in χ.part i, g x ∂μ :=
    integral_iUnion_ae hmeas hdisj hg.integrableOn
  rw [tsum_fintype] at hunion
  have hae : (⋃ i, χ.part i) =ᵐ[μ] (Set.univ : Set X) := by
    refine ae_eq_set.mpr ⟨?_, χ.ae_cover⟩
    rw [iUnion_sdiff]
    exact measure_iUnion_null χ.ae_subset
  rw [← hunion, setIntegral_congr_set hae, setIntegral_univ]

private lemma integrable_thetaFn {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hC1 : ConditionC1 μ W) :
    Integrable (thetaFn μ W) μ := by
  refine Integrable.mono' (integrable_const (‖W‖ ^ 2)) hC1.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (thetaFn_nonneg μ W x)]
  exact thetaFn_le_opNorm_sq μ W x

private lemma local_theta_integral_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hint : Integrable (thetaFn μ W) μ) {Y : Set X} (hY : MeasurableSet Y)
    {ε σ γ₁ c γ_eps : ℝ} (hε : 0 < ε) (hc : 0 < c) (hγ₁ : 0 < γ₁)
    (hy_ball : ∃ y₀ : X, Y ⊆ Metric.ball y₀ (ε / 4))
    (huc : ∀ x ∈ Y, ∀ z ∈ Y, thetaFn μ W z ≤ thetaFn μ W x + σ)
    (hC2_loc : ∀ ⦃O : Set X⦄, (hO : IsOpen O) → Metric.diam O ≤ ε →
      ∀ x ∈ O, ∃ f : Lp ℂ 2 μ,
        projSet μ hO.measurableSet f = f ∧
        (∀ᵐ y ∂μ, y ∈ O → c < ‖f y‖ ∧ ‖f y‖ < c⁻¹) ∧
        |‖W f‖ ^ 2 - thetaFn μ W x * ‖f‖ ^ 2| ≤ γ_eps * ‖f‖ ^ 2) :
    ∫ z in Y, thetaFn μ W z ∂μ ≤
      μ.real Y * ‖W ∘L projSet μ hY‖ ^ 2 +
        (σ + γ_eps + 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * μ.real Y := by
  by_cases hμY0 : μ Y = 0
  · have hμr0 : μ.real Y = 0 := by simp [measureReal_def, hμY0]
    have hint0 : ∫ z in Y, thetaFn μ W z ∂μ = 0 := by
      simp [Measure.restrict_eq_zero.2 hμY0]
    rw [hint0, hμr0, zero_mul, mul_zero, add_zero]
  · have hμY_pos : 0 < μ Y := pos_iff_ne_zero.2 hμY0
    obtain ⟨x, hxY⟩ := MeasureTheory.nonempty_of_measure_ne_zero hμY0
    obtain ⟨y₀, hy₀⟩ := hy_ball
    have hY_ball : Y ⊆ Metric.ball x (ε / 2) := fun z hz ↦ by
      rw [Metric.mem_ball]
      have hz0 := Metric.mem_ball.1 (hy₀ hz)
      have hx0 := Metric.mem_ball.1 (hy₀ hxY)
      rw [dist_comm] at hx0
      linarith [dist_triangle z y₀ x]
    have hint_Y : ∫ z in Y, thetaFn μ W z ∂μ ≤ (thetaFn μ W x + σ) * μ.real Y := by
      calc
        ∫ z in Y, thetaFn μ W z ∂μ ≤ ∫ _ in Y, (thetaFn μ W x + σ) ∂μ :=
          setIntegral_mono_on hint.integrableOn
            (integrableOn_const (hs := measure_ne_top μ Y)) hY (fun z hz ↦ huc x hxY z hz)
        _ = (thetaFn μ W x + σ) * μ.real Y := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hr_ne_zero : ENNReal.ofReal γ₁ * μ Y ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.2 hγ₁).ne' hμY0
    obtain ⟨U, hYU, hU_open, _, hU_diff⟩ :=
      hY.exists_isOpen_sdiff_lt (measure_ne_top μ Y) hr_ne_zero
    let A : Set X := U ∩ Metric.ball x (ε / 2)
    have hA_open : IsOpen A := hU_open.inter Metric.isOpen_ball
    have hYA : Y ⊆ A := subset_inter hYU hY_ball
    have hxA : x ∈ A := hYA hxY
    have hA_diam : Metric.diam A ≤ ε := by
      have h1 : Metric.diam A ≤ Metric.diam (Metric.ball x (ε / 2)) :=
        Metric.diam_mono inter_subset_right Metric.isBounded_ball
      have h2 : Metric.diam (Metric.ball x (ε / 2)) ≤ 2 * (ε / 2) :=
        Metric.diam_ball (by positivity)
      linarith [h1, h2]
    let D : Set X := A \ Y
    have hD_meas : MeasurableSet D := hA_open.measurableSet.diff hY
    have hDA : D ⊆ A := sdiff_subset
    have hμA_pos : 0 < μ A := hμY_pos.trans_le (measure_mono hYA)
    have hμA_real_pos : 0 < μ.real A := ENNReal.toReal_pos hμA_pos.ne' (measure_ne_top μ A)
    have hD_le : μ.real D ≤ γ₁ * μ.real A := by
      have hD_sub : D ⊆ U \ Y := fun z hz ↦ ⟨hz.1.1, hz.2⟩
      have hD_enn : μ D ≤ ENNReal.ofReal γ₁ * μ A :=
        (measure_mono hD_sub).trans
          (hU_diff.le.trans (mul_le_mul_of_nonneg_left (measure_mono hYA) zero_le))
      have htop : ENNReal.ofReal γ₁ * μ A ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)
      have htoReal := ENNReal.toReal_mono htop hD_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ₁.le] at htoReal
    obtain ⟨f, hf_proj, hf_bounds, hf_est⟩ := hC2_loc hA_open hA_diam x hxA
    have hf_sq_pos : 0 < ‖f‖ ^ 2 :=
      norm_sq_pos_of_projSet_bounds μ hA_open.measurableSet hμA_pos hf_proj hc hf_bounds
    have hf_split : f = projSet μ hY f + projSet μ hD_meas f := by
      calc
        f = projSet μ hA_open.measurableSet f := hf_proj.symm
        _ = projSet μ hY f + projSet μ hD_meas f :=
          projSet_eq_add_sdiff μ hY hA_open.measurableSet hYA f
    have hW_tri : ‖W f‖ ≤ ‖W (projSet μ hY f)‖ + ‖W (projSet μ hD_meas f)‖ := by
      calc
        ‖W f‖ = ‖W (projSet μ hY f) + W (projSet μ hD_meas f)‖ := by
          conv_lhs => rw [hf_split, map_add]
        _ ≤ ‖W (projSet μ hY f)‖ + ‖W (projSet μ hD_meas f)‖ := norm_add_le _ _
    have hsq_tri :
        ‖W f‖ ^ 2 - 2 * ‖W f‖ * ‖W (projSet μ hD_meas f)‖ ≤ ‖W (projSet μ hY f)‖ ^ 2 :=
      sq_sub_two_mul_le_sq (norm_nonneg _) hW_tri
    have hWf_lb : (thetaFn μ W x - γ_eps) * ‖f‖ ^ 2 ≤ ‖W f‖ ^ 2 := by
      have habs := (abs_le.1 hf_est).1
      linarith
    have hprojD_le : ‖projSet μ hD_meas f‖ ≤ (Real.sqrt γ₁ / c ^ 2) * ‖f‖ := by
      have hpiDf := norm_projSet_le_of_bounds hD_meas hA_open.measurableSet hDA hf_proj hc
        (hf_bounds.mono fun z hz hmz ↦ ⟨(hz hmz).1.le, (hz hmz).2.le⟩)
      have hsqrt_le : Real.sqrt (μ.real D) ≤ Real.sqrt γ₁ * Real.sqrt (μ.real A) := by
        calc
          Real.sqrt (μ.real D) ≤ Real.sqrt (γ₁ * μ.real A) := Real.sqrt_le_sqrt hD_le
          _ = Real.sqrt γ₁ * Real.sqrt (μ.real A) := Real.sqrt_mul hγ₁.le _
      have hden_pos : 0 < c ^ 2 * Real.sqrt (μ.real A) :=
        mul_pos (pow_pos hc 2) (Real.sqrt_pos.2 hμA_real_pos)
      have hcoef : Real.sqrt (μ.real D) / (c ^ 2 * Real.sqrt (μ.real A)) ≤
          Real.sqrt γ₁ / c ^ 2 := by
        calc
          Real.sqrt (μ.real D) / (c ^ 2 * Real.sqrt (μ.real A))
              ≤ (Real.sqrt γ₁ * Real.sqrt (μ.real A)) / (c ^ 2 * Real.sqrt (μ.real A)) :=
            div_le_div_of_nonneg_right hsqrt_le hden_pos.le
          _ = Real.sqrt γ₁ / c ^ 2 := by
            have hne : Real.sqrt (μ.real A) ≠ 0 := (Real.sqrt_pos.2 hμA_real_pos).ne'
            field_simp [hne]
      exact hpiDf.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg f))
    have hWD_le : ‖W (projSet μ hD_meas f)‖ ≤ ‖W‖ * (Real.sqrt γ₁ / c ^ 2) * ‖f‖ := by
      calc
        ‖W (projSet μ hD_meas f)‖ ≤ ‖W‖ * ‖projSet μ hD_meas f‖ := W.le_opNorm _
        _ ≤ ‖W‖ * ((Real.sqrt γ₁ / c ^ 2) * ‖f‖) :=
          mul_le_mul_of_nonneg_left hprojD_le (norm_nonneg W)
        _ = ‖W‖ * (Real.sqrt γ₁ / c ^ 2) * ‖f‖ := by ring
    have hcross_le :
        2 * ‖W f‖ * ‖W (projSet μ hD_meas f)‖ ≤
          (2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * ‖f‖ ^ 2 := by
      calc
        2 * ‖W f‖ * ‖W (projSet μ hD_meas f)‖
            ≤ 2 * (‖W‖ * ‖f‖) * (‖W‖ * (Real.sqrt γ₁ / c ^ 2) * ‖f‖) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (W.le_opNorm f) (by norm_num)) hWD_le
            (norm_nonneg _) (by positivity)
        _ = (2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * ‖f‖ ^ 2 := by ring
    have hWY_ub : ‖W (projSet μ hY f)‖ ^ 2 ≤ ‖W ∘L projSet μ hY‖ ^ 2 * ‖f‖ ^ 2 := by
      have h1 : ‖W (projSet μ hY f)‖ ≤ ‖W ∘L projSet μ hY‖ * ‖f‖ :=
        (W ∘L projSet μ hY).le_opNorm f
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa only [mul_pow] using h2
    have hcomb_f :
        (thetaFn μ W x - γ_eps - 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * ‖f‖ ^ 2 ≤
          ‖W ∘L projSet μ hY‖ ^ 2 * ‖f‖ ^ 2 := by
      calc
        (thetaFn μ W x - γ_eps - 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * ‖f‖ ^ 2
            = (thetaFn μ W x - γ_eps) * ‖f‖ ^ 2 -
                (2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * ‖f‖ ^ 2 := by ring
        _ ≤ ‖W f‖ ^ 2 - 2 * ‖W f‖ * ‖W (projSet μ hD_meas f)‖ :=
          sub_le_sub hWf_lb hcross_le
        _ ≤ ‖W (projSet μ hY f)‖ ^ 2 := hsq_tri
        _ ≤ ‖W ∘L projSet μ hY‖ ^ 2 * ‖f‖ ^ 2 := hWY_ub
    have htheta_x :
        thetaFn μ W x - γ_eps - 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2 ≤
          ‖W ∘L projSet μ hY‖ ^ 2 :=
      le_of_mul_le_mul_right hcomb_f hf_sq_pos
    have htheta_x' :
        thetaFn μ W x + σ ≤
          ‖W ∘L projSet μ hY‖ ^ 2 + (σ + γ_eps + 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) := by
      linarith
    calc
      ∫ z in Y, thetaFn μ W z ∂μ ≤ (thetaFn μ W x + σ) * μ.real Y := hint_Y
      _ ≤ (‖W ∘L projSet μ hY‖ ^ 2 + (σ + γ_eps + 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2)) *
            μ.real Y := mul_le_mul_of_nonneg_right htheta_x' measureReal_nonneg
      _ = μ.real Y * ‖W ∘L projSet μ hY‖ ^ 2 +
            (σ + γ_eps + 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * μ.real Y := by ring

/-- **Proposition `prop:dim=int`**: on a compact metric space with finite Borel measure `μ`, if
`W` satisfies Conditions **C1** and **C2**, then `‖W‖_μ² = ∫ x, θ(x) ∂μ`. -/
theorem muNormSq_eq_integral_thetaFn {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hC1 : ConditionC1 μ W) (hC2 : ConditionC2 μ W) :
    muNormSq μ W = ∫ x, thetaFn μ W x ∂μ := by
  refine le_antisymm (muNormSq_le_integral_thetaFn μ W) ((le_muNormSq_iff μ).2 fun χ ↦ ?_)
  by_cases hμ0 : μ Set.univ = 0
  · have hint0 : ∫ x, thetaFn μ W x ∂μ = 0 := by
      rw [← setIntegral_univ, Measure.restrict_eq_zero.2 hμ0, integral_zero_measure]
    rw [hint0]
    exact partitionMeanSq_nonneg μ χ W
  · have hM_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ0 (measure_ne_top μ Set.univ)
    have hint : Integrable (thetaFn μ W) μ := integrable_thetaFn μ W hC1
    rcases (conditionC2_iff μ W).1 hC2 with ⟨c, hc, γ, hγ, hC2_prop⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let M : ℝ := μ.real Set.univ
    let σ : ℝ := δ / (4 * M)
    have hσ : 0 < σ := by positivity
    let K_W : ℝ := 2 * (‖W‖ ^ 2 + 1) / c ^ 2
    have hK_W : 0 < K_W := by positivity
    let s₁ : ℝ := δ / (4 * K_W * M)
    have hs₁ : 0 < s₁ := by positivity
    let γ₁ : ℝ := s₁ ^ 2
    have hγ₁ : 0 < γ₁ := sq_pos_of_pos hs₁
    have hsqrt_γ₁ : Real.sqrt γ₁ = s₁ := Real.sqrt_sq hs₁.le
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous ((conditionC1_iff μ W).1 hC1)) σ hσ
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.tendsto_nhdsWithin_nhds.1 hγ σ hσ
    let ε : ℝ := min ε₀ (ε₁ / 2)
    have hε_pos : 0 < ε := lt_min hε₀_pos (half_pos hε₁_pos)
    have hε_lt_ε₀ : ε / 2 < ε₀ := by linarith [min_le_left ε₀ (ε₁ / 2)]
    have hε_lt_ε₁ : ε < ε₁ := (min_le_right ε₀ (ε₁ / 2)).trans_lt (half_lt_self hε₁_pos)
    have hγ_eps : γ ε < σ := by
      have hdist : dist ε 0 < ε₁ := by
        rwa [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      have hdist_γ := hε₁ hε_pos hdist
      rw [Real.dist_eq, sub_zero] at hdist_γ
      exact (abs_lt.1 hdist_γ).2
    obtain ⟨κ, hκ⟩ := exists_ball_aePartition μ hε_pos
    let χ' := χ.refine κ
    have hpart_le : ∀ p : Fin χ'.size,
        ∫ z in χ'.part p, thetaFn μ W z ∂μ ≤
          μ.real (χ'.part p) * ‖W ∘L projSet μ (χ'.measurableSet_part p)‖ ^ 2 +
            (σ + γ ε + 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * μ.real (χ'.part p) := by
      intro p
      let k : Fin κ.size := (finProdFinEquiv.symm (p.cast (AEPartition.refine_size χ κ))).2
      obtain ⟨y₀, hy₀⟩ := hκ k
      have hy_ball : χ'.part p ⊆ Metric.ball y₀ (ε / 4) := fun z hz ↦ by
        rw [AEPartition.refine_part] at hz
        exact hy₀ hz.2
      have huc_part : ∀ x ∈ χ'.part p, ∀ z ∈ χ'.part p,
          thetaFn μ W z ≤ thetaFn μ W x + σ := by
        intro x hx z hz
        have hz0 := Metric.mem_ball.1 (hy_ball hz)
        have hx0 := Metric.mem_ball.1 (hy_ball hx)
        rw [dist_comm] at hx0
        have hzx : dist z x < ε₀ := (dist_triangle z y₀ x).trans_lt (by linarith)
        have hdiff := hε₀ hzx
        rw [Real.dist_eq, abs_lt] at hdiff
        linarith
      exact local_theta_integral_le μ W hint (χ'.measurableSet_part p) hε_pos hc hγ₁
        ⟨y₀, hy_ball⟩ huc_part (hC2_prop hε_pos)
    have hsum_int : ∑ p : Fin χ'.size, ∫ z in χ'.part p, thetaFn μ W z ∂μ =
        ∫ z, thetaFn μ W z ∂μ :=
      integral_aePartition_eq μ χ' hint
    have hsum_le : ∫ z, thetaFn μ W z ∂μ ≤
        partitionMeanSq μ χ' W +
          (σ + γ ε + 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * M := by
      calc
        ∫ z, thetaFn μ W z ∂μ = ∑ p : Fin χ'.size, ∫ z in χ'.part p, thetaFn μ W z ∂μ :=
          hsum_int.symm
        _ ≤ ∑ p : Fin χ'.size,
              (μ.real (χ'.part p) * ‖W ∘L projSet μ (χ'.measurableSet_part p)‖ ^ 2 +
                (σ + γ ε + 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * μ.real (χ'.part p)) :=
          Finset.sum_le_sum fun p _ ↦ hpart_le p
        _ = (∑ p : Fin χ'.size,
              μ.real (χ'.part p) * ‖W ∘L projSet μ (χ'.measurableSet_part p)‖ ^ 2) +
              (σ + γ ε + 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) *
                (∑ p : Fin χ'.size, μ.real (χ'.part p)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = partitionMeanSq μ χ' W +
              (σ + γ ε + 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * M := by
          rw [← partitionMeanSq_def, AEPartition.sum_measureReal_eq χ']
    have herr_lt : (σ + γ ε + 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * M < δ := by
      have h1 : σ * M = δ / 4 := by
        calc
          σ * M = (δ / 4) * (M / M) := by dsimp [σ]; ring
          _ = δ / 4 := by rw [div_self hM_pos.ne', mul_one]
      have h2 : γ ε * M < δ / 4 := by
        calc
          γ ε * M < σ * M := mul_lt_mul_of_pos_right hγ_eps hM_pos
          _ = δ / 4 := h1
      have h3 : (2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * M ≤ δ / 4 := by
        have hW : ‖W‖ ^ 2 ≤ ‖W‖ ^ 2 + 1 := le_add_of_nonneg_right zero_le_one
        calc
          (2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * M
              ≤ (2 * Real.sqrt γ₁ * (‖W‖ ^ 2 + 1) / c ^ 2) * M := by gcongr
          _ = (K_W * s₁) * M := by rw [hsqrt_γ₁]; dsimp [K_W]; ring
          _ = (K_W * M) * (δ / 4 / (K_W * M)) := by
            dsimp [s₁]
            rw [show 4 * K_W * M = 4 * (K_W * M) from by ring, ← div_div]
            ring
          _ = δ / 4 := mul_div_cancel₀ _ (mul_ne_zero hK_W.ne' hM_pos.ne')
      calc
        (σ + γ ε + 2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * M
            = σ * M + γ ε * M + (2 * Real.sqrt γ₁ * ‖W‖ ^ 2 / c ^ 2) * M := by ring
        _ < δ / 4 + δ / 4 + δ / 4 := by linarith
        _ < δ := by linarith
    have hrefine := partitionMeanSq_refine_le_left μ χ κ W
    linarith

end IntegralFormula

end Papers.arxiv_2112_15073
