module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, "Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data", arXiv:2109.02817, https://arxiv.org/abs/2109.02817. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2109_02817.Power

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2109_02817.AsymptoticBounds
import Papers.arxiv_2109_02817.AsymptoticsErrata
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Counterexamples and Necessity of Repaired Hypotheses in Theorem 5.1 (Part II)

Self-contained counterexample showing why the local regularity hypothesis on $F$ at
$2\tau_F - \tau_G$ in Case 2 of Theorem 5.1 (`\label{thQ2}`) is necessary (complementing
`AsymptoticsErrata.lean`):
a continuous piecewise density `cuspSurvivalMeasure` with a one-sided square-root cusp at
$1/2 = 2\tau_F - \tau_G$ satisfies both endpoint linear-tail conditions `\label{FGQ}` and
`\label{FGDspec}`, yet fails asymptotic standard normality under `nuBTrue`.

## Main declarations

- `Papers.arxiv_2109_02817.cuspSurvivalDensity`,
  `Papers.arxiv_2109_02817.cuspSurvivalMeasure`,
  `Papers.arxiv_2109_02817.isNonnegContinuousProb_cuspSurvivalMeasure`,
  `Papers.arxiv_2109_02817.cdf_cuspSurvivalMeasure`,
  `Papers.arxiv_2109_02817.rightEndpoint_cuspSurvivalMeasure`: cusp susceptible law.
- `Papers.arxiv_2109_02817.erratum_case2_cusp_not_normal`: Note 4 counterexample.

## Source correspondence

- Documents the local $F$-regularity hypothesis at $2\tau_F - \tau_G$ in Theorem 5.1 Case 2
  (ll. 1506–1523) of `Exact_and_Asymptotic_Tests_for_Sufficient_Followup.tex`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2109_02817

/-! ### Necessity of Local Regularity of $F$ at $2\tau_F - \tau_G$ in Case 2 (Erratum E4) -/

section ErratumCase2Cusp

/-- Piecewise survival density on $(0, 1)$ with a one-sided inverse-square-root integrable cusp
above $1/2$: equal to $1$ on $(0, 1/2)$ and $(3/4, 1)$, equal to $(4\sqrt{y - 1/2})^{-1}$ on
$(1/2, 3/4)$, and $0$ elsewhere. -/
def cuspSurvivalDensity (y : ℝ) : ℝ :=
  if y ∈ Set.Ioo (0 : ℝ) (1 / 2) then 1
  else if y ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) then (4 * √(y - 1 / 2))⁻¹
  else if y ∈ Set.Ioo (3 / 4 : ℝ) 1 then 1
  else 0

/-- Definitional unfolding of `cuspSurvivalDensity`. -/
theorem cuspSurvivalDensity_def (y : ℝ) :
    cuspSurvivalDensity y =
      if y ∈ Set.Ioo (0 : ℝ) (1 / 2) then 1
      else if y ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) then (4 * √(y - 1 / 2))⁻¹
      else if y ∈ Set.Ioo (3 / 4 : ℝ) 1 then 1
      else 0 := rfl

/-- Atomless survival probability measure on $[0, 1]$ with density `cuspSurvivalDensity`: uniform
on $(0, 1/2)$ and $(3/4, 1)$ (hence satisfying `\label{FGDspec}` at $\tau_F = 1$ with $a_F = 1$),
and carrying a one-sided square-root cusp $F(y) = 1/2 + \frac{1}{2}\sqrt{y - 1/2}$ on
$[1/2, 3/4]$. -/
def cuspSurvivalMeasure : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (cuspSurvivalDensity y)

/-- Definitional unfolding of `cuspSurvivalMeasure`. -/
theorem cuspSurvivalMeasure_def :
    cuspSurvivalMeasure = volume.withDensity fun y ↦ ENNReal.ofReal (cuspSurvivalDensity y) := rfl

private instance nullSingletonClass_cuspSurvivalMeasure : NullSingletonClass cuspSurvivalMeasure :=
  ⟨fun x ↦ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

private lemma cuspSurvivalMeasure_eq_zero {s : Set ℝ} (hs : MeasurableSet s)
    (h0 : ∀ y ∈ s, cuspSurvivalDensity y = 0) : cuspSurvivalMeasure s = 0 := by
  rw [cuspSurvivalMeasure_def, withDensity_apply _ hs,
    setLIntegral_congr_fun hs (g := fun _ ↦ 0) fun y hy ↦ by simp [h0 y hy], lintegral_zero]

private lemma cuspSurvivalMeasure_Ioc_zero {b : ℝ} (hb : b ≤ 1 / 2) :
    cuspSurvivalMeasure (Set.Ioc 0 b) = ENNReal.ofReal b := by
  rw [cuspSurvivalMeasure_def, withDensity_apply _ measurableSet_Ioc,
    setLIntegral_congr Ioo_ae_eq_Ioc.symm,
    setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 1) fun y hy ↦ by
      dsimp only
      rw [cuspSurvivalDensity_def, ite_eq_left ⟨hy.1, hy.2.trans_le hb⟩, ENNReal.ofReal_one],
    setLIntegral_one, Real.volume_Ioo, sub_zero]

private lemma cuspSurvivalMeasure_Ioc_three_quarters {b : ℝ} (hb1 : b ≤ 1) :
    cuspSurvivalMeasure (Set.Ioc (3 / 4) b) = ENNReal.ofReal (b - 3 / 4) := by
  rw [cuspSurvivalMeasure_def, withDensity_apply _ measurableSet_Ioc,
    setLIntegral_congr Ioo_ae_eq_Ioc.symm,
    setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 1) fun y hy ↦ by
      dsimp only
      rw [cuspSurvivalDensity_def, ite_eq_right (fun h ↦ by linarith [h.2, hy.1]),
        ite_eq_right (fun h ↦ by linarith [h.2, hy.1]), ite_eq_left ⟨hy.1, hy.2.trans_le hb1⟩,
        ENNReal.ofReal_one],
    setLIntegral_one, Real.volume_Ioo]

private lemma cuspSurvivalMeasure_Ioc_half {b : ℝ} (hb0 : 1 / 2 ≤ b) (hb1 : b ≤ 3 / 4) :
    cuspSurvivalMeasure (Set.Ioc (1 / 2) b) = ENNReal.ofReal ((1 / 2) * √(b - 1 / 2)) := by
  have hsmooth {a : ℝ} (ha : 1 / 2 < a) (hab : a ≤ b) :
      cuspSurvivalMeasure (Set.Ioc a b) =
        ENNReal.ofReal ((1 / 2) * √(b - 1 / 2) - (1 / 2) * √(a - 1 / 2)) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (4 * √(y - 1 / 2))⁻¹) (Set.Icc a b) :=
      ContinuousOn.inv₀ (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).sqrt))
        fun y hy ↦ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith [ha, hy.1]))).ne'
    have hderiv (y : ℝ) (hy : y ∈ Set.uIcc a b) :
        HasDerivAt (fun u : ℝ ↦ (1 / 2) * √(u - 1 / 2)) ((4 * √(y - 1 / 2))⁻¹) y := by
      rw [Set.uIcc_of_le hab] at hy
      have hsq := (((hasDerivAt_id y).sub_const (1 / 2)).sqrt (by linarith [ha, hy.1] :
        y - 1 / 2 ≠ 0)).const_mul (1 / 2)
      exact (show (1 / 2 : ℝ) * (1 / (2 * √(y - 1 / 2))) = (4 * √(y - 1 / 2))⁻¹ by
        rw [one_div, one_div, ← mul_inv]; ring_nf) ▸ hsq
    have hint_on : IntegrableOn (fun y : ℝ ↦ (4 * √(y - 1 / 2))⁻¹) (Set.Ioc a b) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [cuspSurvivalMeasure_def, withDensity_apply _ measurableSet_Ioc,
      setLIntegral_congr Ioo_ae_eq_Ioc.symm,
      setLIntegral_congr_fun measurableSet_Ioo (g := fun y ↦ ENNReal.ofReal (4 * √(y - 1 / 2))⁻¹)
        (fun y hy ↦ by dsimp only; rw [cuspSurvivalDensity_def,
          ite_eq_right (fun h ↦ by linarith [h.2, ha, hy.1]),
          ite_eq_left ⟨ha.trans hy.1, hy.2.trans_le hb1⟩]),
      setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun _ ↦ by positivity),
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint_on)]
  rcases hb0.eq_or_lt with rfl | hlt
  · simp [sub_self]
  · let A : ℕ → Set ℝ := fun k ↦ Set.Ioc (1 / 2 + 1 / ((k : ℝ) + 1)) b
    have hmono : Monotone A := fun j k hjk ↦ Set.Ioc_subset_Ioc_left (by
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (j : ℝ) + 1)
        (show (j : ℝ) + 1 ≤ (k : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hjk 1)])
    have hunion : (⋃ k : ℕ, A k) = Set.Ioc (1 / 2) b := by
      ext y; simp only [Set.mem_iUnion, A, Set.mem_Ioc]
      exact ⟨fun ⟨k, hk1, hk2⟩ ↦
          ⟨by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity], hk2⟩,
        fun ⟨hy1, hy2⟩ ↦ by
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy1); exact ⟨k, by linarith, hy2⟩⟩
    obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hreal_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * √(b - 1 / 2) -
        (1 / 2) * √(1 / ((k : ℝ) + 1))) atTop (𝓝 ((1 / 2) * √(b - 1 / 2))) := by
      have h2 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * √(1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [Real.sqrt_zero, mul_zero] using ((Real.continuous_sqrt.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
      simpa only [sub_zero] using tendsto_const_nhds.sub h2
    refine tendsto_nhds_unique (hunion ▸ tendsto_measure_iUnion_atTop hmono)
      (((ENNReal.continuous_ofReal.tendsto _).comp hreal_lim).congr' ?_)
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    dsimp only [Function.comp_apply, A]
    rw [hsmooth (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]) (by linarith)]
    congr 3; ring_nf

private lemma cuspSurvivalMeasure_Iic (y : ℝ) :
    cuspSurvivalMeasure (Set.Iic y) = ENNReal.ofReal (
      if y ≤ 0 then 0 else if y ≤ 1 / 2 then y
      else if y ≤ 3 / 4 then 1 / 2 + (1 / 2) * √(y - 1 / 2)
      else if y ≤ 1 then y else 1) := by
  have hun (a b : ℝ) (hab : a ≤ b) :
      cuspSurvivalMeasure (Set.Iic b) =
        cuspSurvivalMeasure (Set.Iic a) + cuspSurvivalMeasure (Set.Ioc a b) := by
    rw [← measure_union (Set.disjoint_left.mpr fun _ (h1 : _ ≤ a) (h2 : _ ∈ Set.Ioc a b) ↦
      h1.not_gt h2.1) measurableSet_Ioc, Set.Iic_union_Ioc_eq_Iic hab]
  have hm0 : cuspSurvivalMeasure (Set.Iic 0) = 0 := cuspSurvivalMeasure_eq_zero measurableSet_Iic
    fun z (hz : z ≤ 0) ↦ by
      dsimp [cuspSurvivalDensity]
      rw [ite_eq_right (fun h ↦ by linarith [h.1]), ite_eq_right (fun h ↦ by linarith [h.1]),
        ite_eq_right (fun h ↦ by linarith [h.1])]
  have hm1_oi : cuspSurvivalMeasure (Set.Ioi 1) = 0 := cuspSurvivalMeasure_eq_zero measurableSet_Ioi
    fun z (hz : 1 < z) ↦ by
      dsimp [cuspSurvivalDensity]
      rw [ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_right (fun h ↦ by linarith [h.2]),
        ite_eq_right (fun h ↦ by linarith [h.2])]
  have hm_half : cuspSurvivalMeasure (Set.Iic (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [hun 0 (1 / 2) (by norm_num), hm0, cuspSurvivalMeasure_Ioc_zero le_rfl, zero_add]
  have hm34 : cuspSurvivalMeasure (Set.Iic (3 / 4)) = ENNReal.ofReal (3 / 4) := by
    have hsq : √((3 / 4 : ℝ) - 1 / 2) = 1 / 2 := by
      rw [show (3 / 4 : ℝ) - 1 / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hun (1 / 2) (3 / 4) (by norm_num), hm_half,
      cuspSurvivalMeasure_Ioc_half (by norm_num) le_rfl, hsq,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hm1 : cuspSurvivalMeasure (Set.Iic 1) = ENNReal.ofReal 1 := by
    rw [hun (3 / 4) 1 (by norm_num), hm34, cuspSurvivalMeasure_Ioc_three_quarters le_rfl,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  split_ifs with hy0 hy_half hy34 hy1
  · exact (measure_mono_null (Set.Iic_subset_Iic.mpr hy0) hm0).trans ENNReal.ofReal_zero.symm
  · rw [hun 0 y (not_le.mp hy0).le, hm0, cuspSurvivalMeasure_Ioc_zero hy_half, zero_add]
  · rw [hun (1 / 2) y (not_le.mp hy_half).le, hm_half,
      cuspSurvivalMeasure_Ioc_half (not_le.mp hy_half).le hy34,
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  · rw [hun (3 / 4) y (not_le.mp hy34).le, hm34, cuspSurvivalMeasure_Ioc_three_quarters hy1,
      ← ENNReal.ofReal_add (by norm_num) (by linarith [not_le.mp hy34])]; ring_nf
  · rw [hun 1 y (not_le.mp hy1).le, hm1,
      measure_mono_null (fun _ (h : _ ∈ Set.Ioc 1 y) ↦ h.1) hm1_oi, add_zero]

/-- `cuspSurvivalMeasure` is an atomless Borel probability measure supported on $[0, \infty)$. -/
theorem isNonnegContinuousProb_cuspSurvivalMeasure :
    IsNonnegContinuousProb cuspSurvivalMeasure := by
  have hm0 : cuspSurvivalMeasure (Set.Iic 0) = 0 := by
    rw [cuspSurvivalMeasure_Iic 0, ite_eq_left le_rfl, ENNReal.ofReal_zero]
  have hm1_oi : cuspSurvivalMeasure (Set.Ioi 1) = 0 := cuspSurvivalMeasure_eq_zero measurableSet_Ioi
    fun z (hz : 1 < z) ↦ by
      dsimp [cuspSurvivalDensity]
      rw [ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_right (fun h ↦ by linarith [h.2]),
        ite_eq_right (fun h ↦ by linarith [h.2])]
  have huniv : cuspSurvivalMeasure Set.univ = 1 := by
    rw [← Set.Iic_union_Ioi (a := (1 : ℝ)),
      measure_union (Set.disjoint_left.mpr fun _ (ha : _ ≤ 1) (hb : 1 < _) ↦ ha.not_gt hb)
        measurableSet_Ioi, cuspSurvivalMeasure_Iic 1, hm1_oi, add_zero]
    norm_num
  exact isNonnegContinuousProb_iff.mpr
    ⟨⟨huniv⟩, inferInstance, measure_mono_null Set.Iio_subset_Iic_self hm0⟩

/-- Exact closed-form cumulative distribution function of `cuspSurvivalMeasure`. -/
theorem cdf_cuspSurvivalMeasure (y : ℝ) :
    cdf cuspSurvivalMeasure y =
      if y ≤ 0 then 0 else if y ≤ 1 / 2 then y
      else if y ≤ 3 / 4 then 1 / 2 + (1 / 2) * √(y - 1 / 2)
      else if y ≤ 1 then y else 1 := by
  let _ := isNonnegContinuousProb_cuspSurvivalMeasure
  rw [cdf_eq_real, measureReal_def, cuspSurvivalMeasure_Iic y, ENNReal.toReal_ofReal]
  split_ifs <;> first | positivity | linarith

/-- The right endpoint of `cuspSurvivalMeasure` is `(1 : EReal)`. -/
theorem rightEndpoint_cuspSurvivalMeasure :
    rightEndpoint cuspSurvivalMeasure = (1 : EReal) := by
  let _ := isNonnegContinuousProb_cuspSurvivalMeasure
  refine rightEndpoint_eq_coe_of_cdf (by rw [cdf_cuspSurvivalMeasure 1]; norm_num) fun x hx ↦ ?_
  rw [cdf_cuspSurvivalMeasure x]
  split_ifs with h1 h2 h3
  · exact zero_lt_one
  · linarith
  · have hsq : √(x - 1 / 2) ≤ 1 / 2 :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (show √((1 / 2 : ℝ) ^ 2) = 1 / 2 from
        Real.sqrt_sq (by norm_num))
    linarith
  · exact hx
  · exfalso; linarith

private lemma cusp_isNonnegContinuousProb_uniform32 :
    IsNonnegContinuousProb (TauCeti.Probability.uniformMeasure 0 (3 / 2)) :=
  isNonnegContinuousProb_uniformMeasure le_rfl (by norm_num : (0 : ℝ) < 3 / 2)

private lemma cusp_survivalFun_uniform32_one :
    survivalFun (TauCeti.Probability.uniformMeasure 0 (3 / 2)) 1 = 1 / 3 := by
  rw [survivalFun_uniform_zero_eq (by norm_num) zero_le_one (by norm_num)]; norm_num

private lemma cusp_nuBTrue_le_half :
    nuBTrue cuspSurvivalMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 2)) (1 / 2) 1 (3 / 2) ≤
      1 / 2 := by
  let _ := isNonnegContinuousProb_cuspSurvivalMeasure
  let _ := cusp_isNonnegContinuousProb_uniform32
  refine (nuBTrue_le_nuATrue cuspSurvivalMeasure
    (TauCeti.Probability.uniformMeasure 0 (3 / 2)) (by norm_num) 1 (3 / 2)).trans ?_
  rw [nuATrue_def]
  linarith [setIntegral_survivalFun_le_real (μF := cuspSurvivalMeasure)
    (μG := TauCeti.Probability.uniformMeasure 0 (3 / 2)) 0 1,
    measureReal_le_one (μ := cuspSurvivalMeasure) (s := Set.Ioc 0 1)]

private lemma cusp_cdf_eq_self_of_nonneg_le_half {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    cdf cuspSurvivalMeasure y = y := by rw [cdf_cuspSurvivalMeasure y]; split_ifs <;> linarith

private lemma cusp_cdf_eq_self_of_three_quarters {y : ℝ} (hy0 : 3 / 4 ≤ y) (hy1 : y ≤ 1) :
    cdf cuspSurvivalMeasure y = y := by
  rw [cdf_cuspSurvivalMeasure y]
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · obtain rfl : y = 3 / 4 := le_antisymm h3 hy0
    rw [show (3 / 4 : ℝ) - 1 / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rfl

private lemma cusp_measureReal_Ioc_ge_three_quarters {a b : ℝ}
    (ha : 3 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    cuspSurvivalMeasure.real (Set.Ioc a b) = b - a := by
  let _ := isNonnegContinuousProb_cuspSurvivalMeasure
  rw [cuspSurvivalMeasure.measureReal_Ioc_eq_cdf_sub hab,
    cusp_cdf_eq_self_of_three_quarters (ha.trans hab) hb,
    cusp_cdf_eq_self_of_three_quarters ha (hab.trans hb)]

private lemma cusp_denom_ge {a b t x : ℝ} (ha : a ≤ 1 / 4) (hb : b ≤ 1 / 4)
    (ht1 : 1 - a < t) (ht2 : t ≤ 1) (hx1 : 3 / 2 - b < x) (hx2 : x ≤ 3 / 2) :
    1 - (a / 2 + b / 3) ≤
      censoredIncrement cuspSurvivalMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 2))
          (1 / 2) t x +
        obsCdf cuspSurvivalMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 2)) (1 / 2) t := by
  let μF := cuspSurvivalMeasure
  let μG := TauCeti.Probability.uniformMeasure 0 (3 / 2)
  let _ := isNonnegContinuousProb_cuspSurvivalMeasure
  let _ := cusp_isNonnegContinuousProb_uniform32
  have hdef := one_sub_censoredIncrement_add_obsCdf_eq μF μG (p := 1 / 2)
    (by norm_num) (by norm_num) rightEndpoint_cuspSurvivalMeasure ht2 (by linarith : (1 : ℝ) ≤ x)
  have hx_le : survivalFun μG x ≤ (2 / 3) * b := by
    rw [survivalFun_uniform_zero_eq (by norm_num) (by linarith) hx2]; linarith
  have hu_le : uncensoredIncrement μF μG (1 / 2) t 1 ≤ (1 / 2) * a := by
    rw [uncensoredIncrement_def]
    linarith [(setIntegral_survivalFun_le_real (μF := μF) (μG := μG) t 1).trans_eq
      (cusp_measureReal_Ioc_ge_three_quarters (by linarith) ht2 le_rfl)]
  linarith

private lemma cusp_R1_denom_ge {n : ℕ} (hn : 32 ≤ n) {t x : ℝ}
    (ht : t ∈ Set.Ioc (1 - 1 / (n : ℝ)) 1)
    (hx : x ∈ Set.Ioc (3 / 2 - 4 / (n : ℝ)) (3 / 2 - 3 / (n : ℝ))) :
    1 - 2 / (n : ℝ) ≤
      censoredIncrement cuspSurvivalMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 2))
          (1 / 2) t x +
        obsCdf cuspSurvivalMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 2)) (1 / 2) t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n_le : (1 : ℝ) / n ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (mod_cast hn)
  have h4n_le : (4 : ℝ) / n ≤ 1 / 8 := by
    rw [show (4 : ℝ) / n = 4 * (1 / (n : ℝ)) by ring]; linarith
  have h := cusp_denom_ge (a := 1 / n) (b := 4 / n) (by linarith) (by linarith) ht.1 ht.2 hx.1
    (by linarith [hx.2, show (0 : ℝ) < 3 / (n : ℝ) by positivity])
  have h24 : (1 / (n : ℝ)) / 2 + (4 / (n : ℝ)) / 3 ≤ 2 / (n : ℝ) := by
    rw [show (2 : ℝ) / n = 2 * (1 / (n : ℝ)) by ring,
      show (4 : ℝ) / n = 4 * (1 / (n : ℝ)) by ring]
    linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  linarith

private lemma cusp_rho_bounds_S {n : ℕ} {A : ℝ} (hA0 : 0 ≤ A) (hAn : A / (n : ℝ) ≤ 1 / 8)
    {t x : ℝ} (ht : t ∈ Set.Ioc (1 - A / (n : ℝ)) 1)
    (hx : x ∈ Set.Ioc (3 / 2 - A / (n : ℝ)) (3 / 2)) :
    (1 / 48 : ℝ) ≤ (rhoUnit cuspSurvivalMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 2))
        (1 / 2) t x : ℝ) ∧
      (rhoUnit cuspSurvivalMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 2))
          (1 / 2) t x : ℝ) ≤
        nuBTrue cuspSurvivalMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 2)) (1 / 2) 1 (3 / 2)
          + 3 * A / (n : ℝ) := by
  let μF := cuspSurvivalMeasure
  let μG := TauCeti.Probability.uniformMeasure 0 (3 / 2)
  let ν := nuBTrue μF μG (1 / 2) 1 (3 / 2)
  let _ := isNonnegContinuousProb_cuspSurvivalMeasure
  let _ := cusp_isNonnegContinuousProb_uniform32
  have hG1 := cusp_survivalFun_uniform32_one
  have hν_le_half := cusp_nuBTrue_le_half
  rw [coe_rhoUnit μF μG (by norm_num) (by norm_num),
    ite_eq_right (by linarith [ht.1, hx.2] : ¬ 2 * t ≤ x),
    rhoB_eq_div μF μG (by norm_num) (by norm_num) (by linarith [ht.1])]
  have hden_ge : 1 - A / (n : ℝ) ≤
      censoredIncrement μF μG (1 / 2) t x + obsCdf μF μG (1 / 2) t := by
    have h := cusp_denom_ge (a := A / n) (b := A / n) (by linarith) (by linarith)
      ht.1 ht.2 hx.1 hx.2
    have hnn : 0 ≤ A / (n : ℝ) := by positivity
    linarith
  have hden_le1 := censoredIncrement_add_obsCdf_le_one μF μG (p := 1 / 2)
    (by norm_num) (by norm_num) (t := t) (x := x) (by linarith [ht.2, hx.1])
  have hhi_num : (1 / 2 : ℝ) * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF ≤ ν + A / n := by
    have hν_eq : ν = (1 / 2 : ℝ) * ∫ y in Set.Ioc (1 / 2) 1, survivalFun μG y ∂μF := by
      dsimp [ν]; rw [nuBTrue_def]; norm_num
    rcases le_or_gt (1 / 2 : ℝ) (2 * t - x) with hge | hlt
    · have hle : ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF ≤
          ∫ y in Set.Ioc (1 / 2) 1, survivalFun μG y ∂μF :=
        setIntegral_mono_set (integrable_survivalFun_measure μF μG).integrableOn
          (ae_of_all _ fun y ↦ survivalFun_nonneg μG y)
          (Eventually.of_forall fun _ hy ↦ ⟨hge.trans_lt hy.1, hy.2.trans ht.2⟩)
      linarith [show (0 : ℝ) ≤ A / n by positivity]
    · have hsplit := setIntegral_union (s := Set.Ioc (2 * t - x) (1 / 2)) (t := Set.Ioc (1 / 2) t)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1) measurableSet_Ioc
        (integrable_survivalFun_measure μF μG).integrableOn
        (integrable_survivalFun_measure μF μG).integrableOn
      rw [Set.Ioc_union_Ioc_eq_Ioc hlt.le (by linarith [ht.1])] at hsplit
      have hpart2 : ∫ y in Set.Ioc (1 / 2) t, survivalFun μG y ∂μF ≤
          ∫ y in Set.Ioc (1 / 2) 1, survivalFun μG y ∂μF :=
        setIntegral_mono_set (integrable_survivalFun_measure μF μG).integrableOn
          (ae_of_all _ fun y ↦ survivalFun_nonneg μG y)
          (Eventually.of_forall fun _ hy ↦ ⟨hy.1, hy.2.trans ht.2⟩)
      have hpart1 : ∫ y in Set.Ioc (2 * t - x) (1 / 2), survivalFun μG y ∂μF ≤ 2 * (A / n) := by
        have hm : μF.real (Set.Ioc (2 * t - x) (1 / 2)) = 1 / 2 - (2 * t - x) := by
          rw [μF.measureReal_Ioc_eq_cdf_sub hlt.le,
            cusp_cdf_eq_self_of_nonneg_le_half (by norm_num) le_rfl,
            cusp_cdf_eq_self_of_nonneg_le_half (by linarith [ht.1, hx.2]) hlt.le]
        linarith [setIntegral_survivalFun_le_real (μF := μF) (μG := μG) (2 * t - x) (1 / 2),
          ht.1, hx.2]
      linarith
  have hlo_num : (1 / 48 : ℝ) ≤
      (1 / 2 : ℝ) * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF := by
    have hge1 := setIntegral_survivalFun_ge_const (μF := μF) (μG := μG) (a := 3 / 4) (b := 7 / 8)
      (c := 1 / 3) fun y hy ↦ hG1 ▸ antitone_survivalFun μG (by linarith [hy.2])
    have hmass := cusp_measureReal_Ioc_ge_three_quarters (a := 3 / 4) (b := 7 / 8)
      le_rfl (by norm_num) (by norm_num)
    have hmono : ∫ y in Set.Ioc (3 / 4) (7 / 8), survivalFun μG y ∂μF ≤
        ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF :=
      setIntegral_mono_set (integrable_survivalFun_measure μF μG).integrableOn
        (ae_of_all _ fun y ↦ survivalFun_nonneg μG y)
        (Eventually.of_forall fun _ hy ↦ ⟨by linarith [hy.1, ht.2, hx.1],
          by linarith [hy.2, ht.1]⟩)
    linarith
  have hAn3 : 3 * A / (n : ℝ) = 3 * (A / (n : ℝ)) := by ring
  change _ ≤ _ / _ ∧ _ / _ ≤ ν + 3 * A / (n : ℝ)
  have hden_pos : 0 < censoredIncrement μF μG (1 / 2) t x + obsCdf μF μG (1 / 2) t := by linarith
  exact ⟨(le_div_iff₀ hden_pos).mpr (by linarith),
    (div_le_iff₀ hden_pos).mpr (by nlinarith [hν_le_half, hAn, hAn3])⟩

private lemma cusp_rho_upper_R1 {n : ℕ} (hn : 32 ≤ n) (hsqn : (96 : ℝ) ≤ √(n : ℝ))
    {t x : ℝ} (ht : t ∈ Set.Ioc (1 - 1 / (n : ℝ)) 1)
    (hx : x ∈ Set.Ioc (3 / 2 - 4 / (n : ℝ)) (3 / 2 - 3 / (n : ℝ))) :
    (rhoUnit cuspSurvivalMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 2)) (1 / 2) t x : ℝ) ≤
      nuBTrue cuspSurvivalMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 2)) (1 / 2) 1 (3 / 2) -
        1 / (24 * √(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1n_le : (1 : ℝ) / n ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (mod_cast hn)
  have h3n_pos : (0 : ℝ) < 3 / (n : ℝ) := by positivity
  let μF := cuspSurvivalMeasure
  let μG := TauCeti.Probability.uniformMeasure 0 (3 / 2)
  let ν := nuBTrue μF μG (1 / 2) 1 (3 / 2)
  have _ := isNonnegContinuousProb_cuspSurvivalMeasure
  have _ := cusp_isNonnegContinuousProb_uniform32
  have hG1 := cusp_survivalFun_uniform32_one
  rw [coe_rhoUnit μF μG (by norm_num) (by norm_num),
    ite_eq_right (by linarith [ht.1, hx.2, h1n_le, h3n_pos] : ¬ 2 * t ≤ x),
    rhoB_eq_div μF μG (by norm_num) (by norm_num) (by linarith [ht.1, h1n_le])]
  have hν_eq : ν = (1 / 2 : ℝ) * ∫ y in Set.Ioc (1 / 2) 1, survivalFun μG y ∂μF := by
    dsimp [ν]; rw [nuBTrue_def]; norm_num
  have hν_ge : (1 / 24 : ℝ) ≤ ν := by
    have hge1 := setIntegral_survivalFun_ge_const (μF := μF) (μG := μG) (a := 3 / 4) (b := 1)
      (c := 1 / 3) fun y hy ↦ hG1 ▸ antitone_survivalFun μG hy.2
    have hmass := cusp_measureReal_Ioc_ge_three_quarters (a := 3 / 4) (b := 1)
      le_rfl (by norm_num) le_rfl
    have hmono : ∫ y in Set.Ioc (3 / 4) 1, survivalFun μG y ∂μF ≤
        ∫ y in Set.Ioc (1 / 2) 1, survivalFun μG y ∂μF :=
      setIntegral_mono_set (integrable_survivalFun_measure μF μG).integrableOn
        (ae_of_all _ fun y ↦ survivalFun_nonneg μG y)
        (Eventually.of_forall fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩)
    linarith
  have hsplit := setIntegral_union (s := Set.Ioc (1 / 2) (1 / 2 + 1 / (n : ℝ)))
    (t := Set.Ioc (1 / 2 + 1 / (n : ℝ)) 1)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1) measurableSet_Ioc
    (integrable_survivalFun_measure μF μG).integrableOn
    (integrable_survivalFun_measure μF μG).integrableOn
  rw [Set.Ioc_union_Ioc_eq_Ioc (by linarith [show (0 : ℝ) < 1 / n by positivity])
    (by linarith [h1n_le])] at hsplit
  have htail_le : ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF ≤
      ∫ y in Set.Ioc (1 / 2 + 1 / (n : ℝ)) 1, survivalFun μG y ∂μF :=
    setIntegral_mono_set (integrable_survivalFun_measure μF μG).integrableOn
      (ae_of_all _ fun y ↦ survivalFun_nonneg μG y) (Eventually.of_forall fun _ hy ↦
        ⟨by linarith [hy.1, ht.1, hx.2, show (3 : ℝ) / n = 3 * (1 / (n : ℝ)) by ring],
          hy.2.trans ht.2⟩)
  have hcusp_ge : 1 / (6 * √(n : ℝ)) ≤
      ∫ y in Set.Ioc (1 / 2) (1 / 2 + 1 / (n : ℝ)), survivalFun μG y ∂μF := by
    have hge1 := setIntegral_survivalFun_ge_const (μF := μF) (μG := μG)
      (a := 1 / 2) (b := 1 / 2 + 1 / (n : ℝ)) (c := 1 / 3)
      fun y hy ↦ hG1 ▸ antitone_survivalFun μG (by linarith [hy.2, h1n_le])
    have hmass : μF.real (Set.Ioc (1 / 2) (1 / 2 + 1 / (n : ℝ))) = 1 / (2 * √(n : ℝ)) := by
      rw [μF.measureReal_Ioc_eq_cdf_sub (by linarith [show (0 : ℝ) < 1 / n by positivity]),
        cdf_cuspSurvivalMeasure (1 / 2 + 1 / (n : ℝ)), cdf_cuspSurvivalMeasure (1 / 2),
        ite_eq_right (by linarith [show (0 : ℝ) < 1 / n by positivity]),
        ite_eq_right (by linarith [show (0 : ℝ) < 1 / n by positivity]),
        ite_eq_left (by linarith [h1n_le]), ite_eq_right (by norm_num), ite_eq_left le_rfl,
        add_sub_cancel_left, show (1 / 2 + 1 / (n : ℝ)) - 1 / 2 = 1 / (n : ℝ) by ring,
        Real.sqrt_div' 1 hn_pos.le, Real.sqrt_one]
      field_simp [hsq_pos.ne']
    rw [hmass] at hge1
    linarith [show (1 / 3 : ℝ) * (1 / (2 * √(n : ℝ))) = 1 / (6 * √(n : ℝ)) by ring]
  have hnum_le : (1 / 2 : ℝ) * ∫ y in Set.Ioc (2 * t - x) t, survivalFun μG y ∂μF ≤
      ν - 1 / (12 * √(n : ℝ)) := by
    have h2 : 1 / (12 * √(n : ℝ)) = (1 / 2) * (1 / (6 * √(n : ℝ))) := by ring
    linarith
  have hden_ge := cusp_R1_denom_ge hn ht hx
  have h2n_le : 2 / (n : ℝ) ≤ 1 / (48 * √(n : ℝ)) := by
    have hn_sq : 96 * √(n : ℝ) ≤ (n : ℝ) := by nlinarith [hsqn, Real.mul_self_sqrt hn_pos.le]
    rw [div_le_div_iff₀ hn_pos (by positivity)]; linarith
  have hden_pos : 0 < censoredIncrement μF μG (1 / 2) t x + obsCdf μF μG (1 / 2) t := by
    rw [show (2 : ℝ) / n = 2 * (1 / (n : ℝ)) by ring] at hden_ge; linarith
  have hν_le_one : ν ≤ 1 := cusp_nuBTrue_le_half.trans (by norm_num)
  have hinv_le : 1 / (24 * √(n : ℝ)) ≤ 1 / 24 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hprod_le : (ν - 1 / (24 * √(n : ℝ))) * (1 - 2 / (n : ℝ)) ≤
      (ν - 1 / (24 * √(n : ℝ))) * (censoredIncrement μF μG (1 / 2) t x + obsCdf μF μG (1 / 2) t) :=
    mul_le_mul_of_nonneg_left hden_ge (by linarith)
  have hrem : (ν - 1 / (24 * √(n : ℝ))) * (2 / (n : ℝ)) ≤ 1 / (48 * √(n : ℝ)) :=
    (mul_le_mul_of_nonneg_right
      (by linarith [show (0 : ℝ) ≤ 1 / (24 * √(n : ℝ)) by positivity] :
        ν - 1 / (24 * √(n : ℝ)) ≤ 1)
      (by positivity)).trans (by rw [one_mul]; exact h2n_le)
  have hexp : (ν - 1 / (24 * √(n : ℝ))) * (1 - 2 / (n : ℝ)) =
      ν - 1 / (24 * √(n : ℝ)) - (ν - 1 / (24 * √(n : ℝ))) * (2 / (n : ℝ)) := by ring
  have h12 : 1 / (24 * √(n : ℝ)) + 1 / (48 * √(n : ℝ)) ≤ 1 / (12 * √(n : ℝ)) := by
    rw [show 1 / (24 * √(n : ℝ)) = (1 / 24) * (√(n : ℝ))⁻¹ by ring,
      show 1 / (48 * √(n : ℝ)) = (1 / 48) * (√(n : ℝ))⁻¹ by ring,
      show 1 / (12 * √(n : ℝ)) = (1 / 12) * (√(n : ℝ))⁻¹ by ring]
    linarith [inv_nonneg.mpr hsq_pos.le]
  change _ ≤ ν - 1 / (24 * √(n : ℝ))
  rw [div_le_iff₀ hden_pos]; linarith

private lemma cusp_R1_mass_ge {n : ℕ} (hn : 32 ≤ n) :
    Real.exp (-2) / 72 ≤ (jointMaxLawMeasure cuspSurvivalMeasure
      (TauCeti.Probability.uniformMeasure 0 (3 / 2)) (1 / 2) n).real
        (Set.Ioc (1 - 1 / (n : ℝ)) 1 ×ˢ Set.Ioc (3 / 2 - 4 / (n : ℝ)) (3 / 2 - 3 / (n : ℝ))) := by
  let μF := cuspSurvivalMeasure
  let μG := TauCeti.Probability.uniformMeasure 0 (3 / 2)
  let _ := isNonnegContinuousProb_cuspSurvivalMeasure
  let _ := cusp_isNonnegContinuousProb_uniform32
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG (p := 1 / 2) (by norm_num) (by norm_num) n
  let R₁ : Set (ℝ × ℝ) :=
    Set.Ioc (1 - 1 / (n : ℝ)) 1 ×ˢ Set.Ioc (3 / 2 - 4 / (n : ℝ)) (3 / 2 - 3 / (n : ℝ))
  have hR₁_meas : MeasurableSet R₁ := measurableSet_Ioc.prod measurableSet_Ioc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h32 : (32 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have h1n_le : (1 : ℝ) / n ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) h32
  have h4n_le : (4 : ℝ) / n ≤ 1 / 8 := by
    rw [show (4 : ℝ) / n = 4 * (1 / (n : ℝ)) by ring]; linarith
  have h3n_le : (3 : ℝ) / n ≤ 1 / 8 := by
    rw [show (3 : ℝ) / n = 3 * (1 / (n : ℝ)) by ring]; linarith
  have h3n_pos : (0 : ℝ) < 3 / (n : ℝ) := by positivity
  have hG1 := cusp_survivalFun_uniform32_one
  have hpt : ∀ z ∈ R₁, ENNReal.ofReal ((n : ℝ) ^ 2 * Real.exp (-2) / 48) ≤
      ENNReal.ofReal (jointMaxDensityWeight μF μG (1 / 2) n z.1 z.2) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩; dsimp only at ht hx ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    rw [jointMaxDensityWeight_def,
      ite_eq_left ⟨by linarith [ht.1, h1n_le], by linarith [ht.2, hx.1, h4n_le]⟩]
    have hden_ge := cusp_R1_denom_ge hn ht hx
    have h2n_le : 2 / (n : ℝ) ≤ 1 / 8 := by
      rw [show (2 : ℝ) / n = 2 * (1 / (n : ℝ)) by ring]; linarith
    have hpow_ge : Real.exp (-2) ≤
        (censoredIncrement μF μG (1 / 2) t x + obsCdf μF μG (1 / 2) t) ^ (n - 2) := by
      have hinv : (1 - 2 / (n : ℝ))⁻¹ ≤ Real.exp (2 / ((n : ℝ) - 2)) := by
        rw [show (1 - 2 / (n : ℝ))⁻¹ = 1 + 2 / ((n : ℝ) - 2) by
          field_simp [hn_pos.ne', show (n : ℝ) - 2 ≠ 0 by linarith]; ring]
        linarith [Real.add_one_le_exp (2 / ((n : ℝ) - 2))]
      have hpow_inv := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv (n - 2)
      rw [inv_pow, ← Real.exp_nat_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
        mul_div_cancel₀ _ (by linarith : (n : ℝ) - 2 ≠ 0)] at hpow_inv
      have hpow1 : Real.exp (-2) ≤ (1 - 2 / (n : ℝ)) ^ (n - 2) := by
        rw [Real.exp_neg]
        exact inv_le_of_inv_le₀ (pow_pos (by linarith : 0 < 1 - 2 / (n : ℝ)) _) hpow_inv
      exact hpow1.trans (pow_le_pow_left₀ (by linarith : 0 ≤ 1 - 2 / (n : ℝ)) hden_ge (n - 2))
    have hGt : (1 / 3 : ℝ) ≤ survivalFun μG t := hG1 ▸ antitone_survivalFun μG ht.2
    have hFx : improperSurvival μF (1 / 2) x = 1 / 2 := by
      rw [improperSurvival_def, improperCdf_def, cdf_cuspSurvivalMeasure x,
        ite_eq_right (by linarith [hx.1, h4n_le]), ite_eq_right (by linarith [hx.1, h4n_le]),
        ite_eq_right (by linarith [hx.1, h4n_le]), ite_eq_right (by linarith [hx.1, h4n_le])]
      norm_num
    rw [hFx]
    have h1 := mul_le_mul (by nlinarith : (n : ℝ) ^ 2 / 4 ≤ (n : ℝ) * ((n : ℝ) - 1) * (1 / 2))
      hpow_ge (Real.exp_pos (-2)).le (by nlinarith)
    have h2 := mul_le_mul h1 hGt (by norm_num)
      (mul_nonneg (by nlinarith) (pow_nonneg (by linarith) _))
    have h3 := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hnn : 0 ≤ (n : ℝ) ^ 2 * Real.exp (-2) := by positivity
    linarith
  have hprod_mass : (μF.prod μG) R₁ = ENNReal.ofReal (2 / (3 * (n : ℝ) ^ 2)) := by
    rw [Measure.prod_prod]
    have hmF : μF (Set.Ioc (1 - 1 / (n : ℝ)) 1) = ENNReal.ofReal (1 / (n : ℝ)) := by
      rw [← ofReal_measureReal, cusp_measureReal_Ioc_ge_three_quarters (by linarith [h1n_le])
        (by linarith [show (0 : ℝ) < 1 / n by positivity]) le_rfl]; congr 1; ring
    have hmG : μG (Set.Ioc (3 / 2 - 4 / (n : ℝ)) (3 / 2 - 3 / (n : ℝ))) =
        ENNReal.ofReal (2 / (3 * (n : ℝ))) := by
      rw [← ofReal_measureReal, μG.measureReal_Ioc_eq_cdf_sub (by
          rw [show (3 : ℝ) / n = 3 * (1 / (n : ℝ)) by ring,
            show (4 : ℝ) / n = 4 * (1 / (n : ℝ)) by ring]
          linarith [show (0 : ℝ) < 1 / n by positivity]),
        cdf_uniform_zero_eq (by norm_num) (by linarith [h3n_le]) (by linarith [h3n_pos]),
        cdf_uniform_zero_eq (by norm_num) (by linarith [h4n_le])
          (by linarith [show (0 : ℝ) < 4 / n by positivity])]
      congr 1; field_simp [hn_pos.ne']; ring
    rw [hmF, hmG, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hn_pos.ne']
  have hle_enn : ENNReal.ofReal (Real.exp (-2) / 72) ≤ jointMaxLawMeasure μF μG (1 / 2) n R₁ := by
    rw [jointMaxLawMeasure_def, withDensity_apply _ hR₁_meas]
    calc ENNReal.ofReal (Real.exp (-2) / 72)
        = ENNReal.ofReal ((n : ℝ) ^ 2 * Real.exp (-2) / 48) * (μF.prod μG) R₁ := by
          rw [hprod_mass, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hn_pos.ne']; ring
      _ = ∫⁻ _ in R₁, ENNReal.ofReal ((n : ℝ) ^ 2 * Real.exp (-2) / 48) ∂(μF.prod μG) := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' hR₁_meas hpt
  rw [measureReal_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-2) / 72)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle_enn

private lemma cusp_good_rect_mass {A η : ℝ} (hA : 4 ≤ A) (hexp : Real.exp (-A / 6) < η / 2) :
    ∀ᶠ n : ℕ in atTop, 1 - 2 * η ≤ (jointMaxLawMeasure cuspSurvivalMeasure
      (TauCeti.Probability.uniformMeasure 0 (3 / 2)) (1 / 2) n).real
        (Set.Ioc (1 - A / (n : ℝ)) 1 ×ˢ Set.Ioc (3 / 2 - A / (n : ℝ)) (3 / 2)) := by
  let μF := cuspSurvivalMeasure
  let μG := TauCeti.Probability.uniformMeasure 0 (3 / 2)
  let _ := isNonnegContinuousProb_cuspSurvivalMeasure
  let _ := cusp_isNonnegContinuousProb_uniform32
  have hF_ep : rightEndpoint μF = ((1 : ℝ) : EReal) := rightEndpoint_cuspSurvivalMeasure
  have hG_ep : rightEndpoint μG = ((3 / 2 : ℝ) : EReal) :=
    rightEndpoint_uniformMeasure (by norm_num : (0 : ℝ) < 3 / 2)
  have hG1 := cusp_survivalFun_uniform32_one
  have hden_ev := (tendsto_denomFn_one_of_lt_one μF μG (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hF_ep
    (hG_ep ▸ EReal.coe_lt_coe_iff.mpr (by norm_num))).eventually
    (lt_mem_nhds (by linarith [Real.exp_pos (-A / 6)] : 1 - η < 1))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (8 * A)
  filter_upwards [hden_ev, eventually_ge_atTop (max 2 N₁)] with n hden hn
  have hn2 : 2 ≤ n := (le_max_left 2 N₁).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAn : A / (n : ℝ) ≤ 1 / 8 := by
    have hN1 : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right 2 N₁).trans hn)
    rw [div_le_iff₀ hn_pos]; linarith
  have hj_le : jFun μF μG (1 / 2) (1 - A / n) ^ n ≤ Real.exp (-A / 6) := by
    have h1j : A / (6 * (n : ℝ)) ≤ 1 - jFun μF μG (1 / 2) (1 - A / n) := by
      rw [jFun_def, sub_sub_cancel]
      have hlo := setIntegral_survivalFun_ge_const (μF := μF) (μG := μG)
        (a := 1 - A / n) (b := 1) (c := 1 / 3) fun y hy ↦ hG1 ▸ antitone_survivalFun μG hy.2
      have hmass := cusp_measureReal_Ioc_ge_three_quarters (a := 1 - A / n) (b := 1)
        (by linarith) (by linarith [show (0 : ℝ) ≤ A / n by positivity]) le_rfl
      have hmono : ∫ y in Set.Ioc (1 - A / (n : ℝ)) 1, survivalFun μG y ∂μF ≤
          ∫ y in Set.Ioi (1 - A / (n : ℝ)), survivalFun μG y ∂μF :=
        setIntegral_mono_set (integrable_survivalFun_measure μF μG).integrableOn
          (ae_of_all _ fun y ↦ survivalFun_nonneg μG y) (Eventually.of_forall fun _ hy ↦ hy.1)
      have hmul : (1 / 2 : ℝ) * ((1 / 3) * (1 - (1 - A / n))) = A / (6 * n) := by ring
      linarith
    have hdiv6 : A / (6 * (n : ℝ)) ≤ A / n :=
      div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith)
    calc jFun μF μG (1 / 2) (1 - A / n) ^ n
        ≤ (1 - A / (6 * (n : ℝ))) ^ n := pow_le_pow_left₀
          (jFun_mem_Icc μF μG (by norm_num) (by norm_num) _).1 (by linarith) n
      _ ≤ Real.exp (-(n : ℝ) * (A / (6 * (n : ℝ)))) :=
          pow_one_sub_le_exp_neg (by positivity) (by linarith)
      _ = Real.exp (-A / 6) := by congr 1; field_simp [hn_pos.ne']
  have hobs_le : obsCdf μF μG (1 / 2) (3 / 2 - A / n) ^ n ≤ Real.exp (-A / 6) := by
    have h1o : obsCdf μF μG (1 / 2) (3 / 2 - A / n) = 1 - A / (3 * (n : ℝ)) := by
      rw [obsCdf_def, obsSurvival_def, improperSurvival_def, improperCdf_def,
        cdf_cuspSurvivalMeasure (3 / 2 - A / n), ite_eq_right (by linarith),
        ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        survivalFun_uniform_zero_eq (by norm_num) (by linarith)
          (by linarith [show (0 : ℝ) ≤ A / n by positivity])]
      field_simp [hn_pos.ne']; ring
    have hdiv3 : A / (3 * (n : ℝ)) ≤ A / n :=
      div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith)
    rw [h1o]
    calc (1 - A / (3 * (n : ℝ))) ^ n
        ≤ Real.exp (-(n : ℝ) * (A / (3 * (n : ℝ)))) :=
          pow_one_sub_le_exp_neg (by positivity) (by linarith)
      _ = Real.exp (-A / 3) := by congr 1; field_simp [hn_pos.ne']
      _ ≤ Real.exp (-A / 6) := Real.exp_le_exp.mpr (by linarith)
  have hge := measureReal_jointMaxLawMeasure_Ioc_prod_ge μF μG (p := 1 / 2) (by norm_num)
    (by norm_num) hF_ep hG_ep hn2 (b := 3 / 2 - A / n) (by linarith : (0 : ℝ) ≤ 1 - A / n)
  linarith only [hden, hexp, hj_le, hobs_le, hge]

/-- **Erratum E4 (necessity of local regularity of $F$ at $2\tau_F - \tau_G$ in Case 2)**:
For $\mu_F = \mathrm{cuspSurvivalMeasure}$ ($\tau_F = 1$, $a_F = 1 > 0$),
$\mu_G = \mathrm{Uniform}[0, 3/2]$ ($\tau_G = 3/2 \in (1, 2)$, $a_G = 2/3 > 0$), and $p = 1/2$,
both endpoint linear-tail conditions `\label{FGQ}` and `\label{FGDspec}` hold and
$\nu = \mathrm{nuBTrue} \in (0, 1)$, yet the one-sided square-root cusp of $F$ at
$2\tau_F - \tau_G = 1/2$ introduces an $O(n^{-1/2})$ negative drift on an $\Omega(1)$-probability
region of $(M_u(n), M(n))$, preventing $P(Z_n \le 0) \to \Phi(0) = 1/2$. -/
theorem erratum_case2_cusp_not_normal :
    let μF := cuspSurvivalMeasure
    let μG := TauCeti.Probability.uniformMeasure 0 (3 / 2)
    let ν := nuBTrue μF μG (1 / 2) 1 (3 / 2)
    Tendsto (fun z : ℝ ↦ survivalFun μF (1 - z) / z) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun z : ℝ ↦ survivalFun μG (3 / 2 - z) / z) (𝓝[>] 0) (𝓝 (2 / 3)) ∧
      ν ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ Tendsto (fun n : ℕ ↦ (sampleMeasure n μF μG (1 / 2)).real
          {ω | √(n : ℝ) * (followupStat ω - ν) / √(ν * (1 - ν)) ≤ 0})
        atTop (𝓝 (cdf (gaussianReal 0 1) 0)) := by
  dsimp only
  let μF := cuspSurvivalMeasure
  let μG := TauCeti.Probability.uniformMeasure 0 (3 / 2)
  let ν := nuBTrue μF μG (1 / 2) 1 (3 / 2)
  let _ := isNonnegContinuousProb_cuspSurvivalMeasure
  let _ := cusp_isNonnegContinuousProb_uniform32
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have htailF : Tendsto (fun z : ℝ ↦ survivalFun μF (1 - z) / z) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
    rw [survivalFun_def,
      cusp_cdf_eq_self_of_three_quarters (by linarith [hz.2]) (by linarith [hz.1])]
    field_simp [hz.1.ne']; ring
  have htailG : Tendsto (fun z : ℝ ↦ survivalFun μG (3 / 2 - z) / z) (𝓝[>] 0) (𝓝 (2 / 3)) := by
    simpa [one_div] using tendsto_survivalFun_uniform_zero_tail (by norm_num : (0 : ℝ) < 3 / 2)
  have hν_mem : ν ∈ Set.Ioo (0 : ℝ) 1 := nuBTrue_mem_Ioo_of_rightEndpoint μF μG (by norm_num) hp1
    rightEndpoint_cuspSurvivalMeasure (rightEndpoint_uniformMeasure (by norm_num)) (by norm_num)
    (by rw [cdf_uniform_zero_eq (by norm_num) zero_le_one (by norm_num)]; norm_num)
  refine ⟨htailF, htailG, hν_mem, fun hnorm ↦ ?_⟩
  let δ₀ : ℝ := (cdf (gaussianReal 0 1) (1 / 24) - 1 / 2) / 2
  have hδ₀_pos : 0 < δ₀ := by
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      (by norm_num : (0 : ℝ) < 1 / 24)
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hlt; dsimp [δ₀]; linarith
  let p₀ : ℝ := Real.exp (-2) / 72
  let η : ℝ := p₀ * δ₀ / 4
  have hp₀_pos : 0 < p₀ := by positivity
  have hη_pos : 0 < η := by positivity
  let A : ℝ := max 4 (13 / η)
  have hA4 : 4 ≤ A := le_max_left _ _
  have hexpA : Real.exp (-A / 6) < η / 2 := by
    have hexp_ge : A / 6 < Real.exp (A / 6) := by linarith [Real.add_one_le_exp (A / 6)]
    have hinv : Real.exp (-A / 6) < 6 / A := by
      rw [show -A / 6 = -(A / 6) by ring, Real.exp_neg, inv_eq_one_div,
        div_lt_div_iff₀ (Real.exp_pos _) (by linarith)]; linarith
    have h6A : 6 / A ≤ η / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have := (div_le_iff₀ hη_pos).mp (le_max_right 4 (13 / η) : 13 / η ≤ A); linarith
    exact hinv.trans_le h6A
  have hcdf_0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hm_top : Tendsto (fun n : ℕ ↦ √(((n - 2 : ℕ) : ℝ) * (1 / 192))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 2)).atTop_mul_const (by norm_num))
  have hcont_0 : Tendsto (fun n : ℕ ↦
      cdf (gaussianReal 0 1) (-(3 * A + 1) / √(((n - 2 : ℕ) : ℝ) * (1 / 192))) -
        27 / √(((n - 2 : ℕ) : ℝ) * (1 / 192))) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦
        cdf (gaussianReal 0 1) (-(3 * A + 1) / √(((n - 2 : ℕ) : ℝ) * (1 / 192))))
        atTop (𝓝 (cdf (gaussianReal 0 1) 0)) :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0).continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop hm_top)
    rw [hcdf_0] at h1
    simpa only [sub_zero] using h1.sub (tendsto_const_nhds.div_atTop hm_top)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (24 * A) (96 ^ 2 : ℝ))
  have hlim_ev : ∀ᶠ n : ℕ in atTop,
      (sampleMeasure n μF μG (1 / 2)).real
        {ω | √(n : ℝ) * (followupStat ω - ν) / √(ν * (1 - ν)) ≤ 0} ≥ 1 / 2 + η := by
    filter_upwards [cusp_good_rect_mass hA4 hexpA,
      hcont_0.eventually (lt_mem_nhds (by linarith : 1 / 2 - η < 1 / 2)),
      (tendsto_const_nhds.div_atTop hm_top).eventually (gt_mem_nhds hδ₀_pos),
      eventually_ge_atTop (max 32 N₂)] with n hSm hc0 herr hn
    have hn32 : 32 ≤ n := (le_max_left 32 N₂).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN2R : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right 32 N₂).trans hn)
    have hAn : A / (n : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hn_pos]; linarith [le_max_left (24 * A) (96 ^ 2 : ℝ)]
    have hsqn96 : (96 : ℝ) ≤ √(n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 96)]
      exact Real.sqrt_le_sqrt (by linarith [le_max_right (24 * A) (96 ^ 2 : ℝ)])
    have hiff : {ω : Fin n → (ℝ × Bool) × ℝ |
        √(n : ℝ) * (followupStat ω - ν) / √(ν * (1 - ν)) ≤ 0} =
        {ω | (followupCount ω : ℝ) ≤ (n : ℝ) * ν} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      exact standardized_le_zero_iff_followupCount_le (by omega) hν_mem.1 hν_mem.2 ω
    rw [hiff]
    let P_n := jointMaxLawMeasure μF μG (1 / 2) n
    let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0 hp1 n
    let S := Set.Ioc (1 - A / (n : ℝ)) 1 ×ˢ Set.Ioc (3 / 2 - A / (n : ℝ)) (3 / 2)
    let R₁ := Set.Ioc (1 - 1 / (n : ℝ)) 1 ×ˢ Set.Ioc (3 / 2 - 4 / (n : ℝ)) (3 / 2 - 3 / (n : ℝ))
    have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
    have hR₁_meas : MeasurableSet R₁ := measurableSet_Ioc.prod measurableSet_Ioc
    have hR₁_sub : R₁ ⊆ S := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
      ⟨⟨by linarith [ht.1, div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ A) hn_pos.le], ht.2⟩,
        ⟨by linarith [hx.1, div_le_div_of_nonneg_right hA4 hn_pos.le],
          by linarith [hx.2, show (0 : ℝ) < 3 / (n : ℝ) by positivity]⟩⟩
    let s₀ : ℝ := √(((n - 2 : ℕ) : ℝ) * (1 / 192))
    have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))
    have hν_le_half := cusp_nuBTrue_le_half
    have htwo := rect_two_piece_binomial_le μF μG hp0 hp1 (n := n) (by omega) (R := (n : ℝ) * ν)
      (c₁ := 1 / 2 + δ₀) (c₂ := 1 / 2 - η) (mul_nonneg hn_pos.le hν_mem.1.le) hR₁_meas
      (hS_meas.diff hR₁_meas) disjoint_sdiff_self_right
      (fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ by
        dsimp only at ht hx ⊢
        have h1n_le : (1 : ℝ) / n ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (mod_cast hn32)
        have h4n_le : (4 : ℝ) / n ≤ 1 / 8 := by
          rw [show (4 : ℝ) / n = 4 * (1 / (n : ℝ)) by ring]; linarith
        have h14n : (1 : ℝ) / n ≤ 4 / (n : ℝ) := by
          rw [show (4 : ℝ) / n = 4 * (1 / (n : ℝ)) by ring]
          linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
        obtain ⟨hq_lo, _⟩ := cusp_rho_bounds_S (n := n) (A := 4) (by norm_num) h4n_le
          ⟨by linarith [ht.1], ht.2⟩
          ⟨hx.1, by linarith [hx.2, show (0 : ℝ) < 3 / (n : ℝ) by positivity]⟩
        have hq_cusp := cusp_rho_upper_R1 hn32 hsqn96 ht hx
        have hq_le34 : (rhoUnit μF μG (1 / 2) t x : ℝ) ≤ 3 / 4 := by
          linarith [show (0 : ℝ) ≤ 1 / (24 * √(n : ℝ)) by positivity]
        have hlow := binomial_cdf_lower_bound (n := n) (R := (n : ℝ) * ν) (z₀ := 1 / 24) (by omega)
          (by norm_num : (0 : ℝ) < 1 / 48) hq_lo (by linarith) (by norm_num : (0 : ℝ) < 1 / 192)
          (by linarith) (fun _ ↦ by
            have hcast : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := mod_cast Nat.sub_le n 2
            have h_div : (n : ℝ) / (24 * √(n : ℝ)) = √(n : ℝ) / 24 := by
              rw [div_eq_iff (by positivity)]; nlinarith [Real.mul_self_sqrt hn_pos.le]
            have hmul : ((n - 2 : ℕ) : ℝ) * (rhoUnit μF μG (1 / 2) t x : ℝ) ≤
                (n : ℝ) * ν - √(n : ℝ) / 24 :=
              (mul_le_mul hcast hq_cusp (rhoUnit μF μG (1 / 2) t x).2.1 hn_pos.le).trans_eq (by
                change (n : ℝ) * (ν - 1 / (24 * √(n : ℝ))) = (n : ℝ) * ν - √(n : ℝ) / 24
                rw [mul_sub, mul_one_div, h_div])
            linarith) (fun hlt ↦ absurd hlt (by norm_num))
        dsimp [δ₀] at herr ⊢; linarith)
      (fun ⟨t, x⟩ ⟨⟨ht, hx⟩, _⟩ ↦ by
        dsimp only at ht hx ⊢
        obtain ⟨hq_lo, hq_hi⟩ := cusp_rho_bounds_S (by linarith) hAn ht hx
        have hq_le34 : (rhoUnit μF μG (1 / 2) t x : ℝ) ≤ 3 / 4 := by
          have hAn24 : 3 * A / (n : ℝ) ≤ 1 / 8 := by
            rw [div_le_iff₀ hn_pos]; linarith [le_max_left (24 * A) (96 ^ 2 : ℝ)]
          linarith
        have hz0_neg : -(3 * A + 1) / s₀ < 0 := div_neg_of_neg_of_pos (by linarith) hs₀_pos
        have hlow := binomial_cdf_lower_bound (n := n) (R := (n : ℝ) * ν)
          (z₀ := -(3 * A + 1) / s₀) (by omega) (by norm_num : (0 : ℝ) < 1 / 48) hq_lo
          (by linarith) (by norm_num : (0 : ℝ) < 1 / 192) (by linarith)
          (fun hnn ↦ absurd hnn (not_le.mpr hz0_neg)) (fun _ ↦ by
            have h1 : -(3 * A + 1) / s₀ * s₀ = -(3 * A + 1) := div_mul_cancel₀ _ hs₀_pos.ne'
            have hcast : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := mod_cast Nat.sub_le n 2
            have hmul : ((n - 2 : ℕ) : ℝ) * (rhoUnit μF μG (1 / 2) t x : ℝ) ≤
                (n : ℝ) * ν + 3 * A :=
              (mul_le_mul hcast hq_hi (rhoUnit μF μG (1 / 2) t x).2.1 hn_pos.le).trans_eq (by
                change (n : ℝ) * (ν + 3 * A / (n : ℝ)) = (n : ℝ) * ν + 3 * A
                field_simp [hn_pos.ne'])
            linarith)
        linarith)
    have hR₁_ge : p₀ ≤ P_n.real R₁ := cusp_R1_mass_ge hn32
    have hdiff_mass : P_n.real (S \ R₁) = P_n.real S - P_n.real R₁ := by
      have hm := measureReal_union (μ := P_n) (s₁ := R₁) (s₂ := S \ R₁)
        disjoint_sdiff_self_right (hS_meas.diff hR₁_meas)
      rw [Set.union_sdiff_cancel hR₁_sub] at hm; linarith
    have hη_le : η ≤ 1 / 2 := by
      have hδ1 : δ₀ ≤ 1 / 4 := by dsimp [δ₀]; linarith [cdf_le_one (gaussianReal 0 1) (1 / 24)]
      have hp1' : p₀ ≤ 1 := by
        dsimp [p₀]; linarith [Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)]
      dsimp [η]; nlinarith
    have halg : 1 / 2 + η ≤ (1 / 2 + δ₀) * P_n.real R₁ + (1 / 2 - η) * P_n.real (S \ R₁) := by
      rw [hdiff_mass]
      have hm1 : (1 / 2 - η) * (1 - 2 * η) ≤ (1 / 2 - η) * P_n.real S :=
        mul_le_mul_of_nonneg_left hSm (by linarith)
      have hm2 : (δ₀ + η) * p₀ ≤ (δ₀ + η) * P_n.real R₁ :=
        mul_le_mul_of_nonneg_left hR₁_ge (by positivity)
      have hη_eq : p₀ * δ₀ = 4 * η := by dsimp [η]; ring
      nlinarith [sq_nonneg η, mul_nonneg hη_pos.le hp₀_pos.le]
    exact halg.trans htwo
  have hnorm_ev := hnorm.eventually (gt_mem_nhds (by rw [hcdf_0]; linarith :
    cdf (gaussianReal 0 1) 0 < 1 / 2 + η))
  obtain ⟨n, h1, h2⟩ := (hlim_ev.and hnorm_ev).exists
  linarith

end ErratumCase2Cusp

end Papers.arxiv_2109_02817
