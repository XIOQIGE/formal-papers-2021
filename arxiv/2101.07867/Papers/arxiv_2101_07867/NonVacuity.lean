module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Aimar, Ivana Gómez, "Approximating the
   identity of convolution with random mean and random variance", arXiv:2101.07867v1 (2021),
   https://arxiv.org/abs/2101.07867 (published 2022, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125701). Original preprint copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07867.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity

import Papers.arxiv_2101_07867.JointDistributionBounds
import Papers.arxiv_2101_07867.NonincreasingProfileBounds
import Papers.arxiv_2101_07867.PointwiseConvergence
import Papers.arxiv_2101_07867.RandomMeanCounterexample
import Papers.arxiv_2101_07867.RandomVarianceBounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Explicit Continuous-Space Examples in `ℝ²` and `ℝ¹`

Concrete continuous probability-space examples realizing the hypotheses of Sections 2 and 3 of
`arXiv:2101.07867v1` simultaneously: random-variance and non-product 2D cone laws in `ℝ²`, and
an unbounded `L¹` density exhibiting divergence in `ℝ¹`.

## Main declarations

- `nonvacuity_randomVariance_twoDim`: Concrete realization of the random-variance and pointwise
  convergence theorems on `((0, 1), dx)` in `ℝ²` with `φ(ρ) = (2π)⁻¹ exp(-ρ) 𝟙_{(0, ∞)}(ρ)`.
- `nonvacuity_jointDistribution_twoDim`: Concrete realization of the joint-distribution weak type
  `(1, 1)`, scaled indicator, nonincreasing profile, and pointwise convergence theorems on the
  non-product 2D cone law `dℙ(s, y) = (3/π) 𝟙_{0 < s < 1, ‖y‖ < s} ds dy`.
- `nonvacuity_randomMean_oneDim`: Concrete realization of the 1D random-mean divergence theorem on
  `dμ₁(y) = (1/2)(1 - y)^(-1/2) 𝟙_{(0, 1)}(y) dy`.

## Source correspondence

- `main.tex`, Sections 2 and 3 (concrete continuous examples).
-/

public section

namespace Papers.arxiv_2101_07867

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section Helpers1D

private noncomputable def ofEuc1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x.ofLp 0

private lemma measurable_ofEuc1 : Measurable ofEuc1 :=
  (continuous_apply (0 : Fin 1)).measurable.comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable

private lemma measurePreserving_ofEuc1 :
    MeasurePreserving ofEuc1 (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (volume : Measure ℝ) :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

end Helpers1D

section RandomVarianceWitness

/-- Uniform continuous probability space `((0, 1), dx)` on `ℝ`. -/
noncomputable def rvProbSpace : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)

/-- `rvProbSpace` is a probability measure. -/
theorem isProbabilityMeasure_rvProbSpace : IsProbabilityMeasure rvProbSpace := by
  refine ⟨?_⟩
  rw [rvProbSpace, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- Self-similar positive random scale `ε_j(ω) = ω / max j 1` on `(0, 1)` extended by
`(max j 1)⁻¹` off `(0, 1)`. -/
noncomputable def rvScale (j : ℕ) (ω : ℝ) : ℝ :=
  ((max j 1 : ℕ) : ℝ)⁻¹ *
    ((Set.Ioo (0 : ℝ) 1).indicator id ω + (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)

/-- Measurability of `rvScale j`. -/
theorem measurable_rvScale (j : ℕ) : Measurable (rvScale j) :=
  measurable_const.mul ((measurable_id.indicator measurableSet_Ioo).add
    (measurable_const.indicator measurableSet_Ioo.compl))

/-- Smooth normalized 2D exponential radial profile `φ(ρ) = (2π)⁻¹ exp(-ρ) 𝟙_{(0, ∞)}(ρ)`. -/
noncomputable def rvExpProfile : ℝ → ℝ :=
  (Set.Ioi (0 : ℝ)).indicator (fun ρ ↦ (1 / (2 * Real.pi)) * Real.exp (-ρ))

private lemma integrableOn_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun ρ : ℝ ↦ ρ ^ k * Real.exp (-ρ)) (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul
    ((2 : ℝ) ^ k * (k.factorial : ℝ)) |>.mono'
    (AEStronglyMeasurable.restrict (((measurable_id (α := ℝ)).pow_const k).mul
      (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun ρ (hρ : 0 < ρ) ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hρ.le k) (Real.exp_pos _).le)]
  have hpow := Real.pow_div_factorial_le_exp (ρ / 2) (by positivity) k
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : ρ ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (ρ / 2) := by
    have h2 : (ρ / 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (ρ / 2) :=
      (div_le_iff₀ hk_pos).mp hpow |>.trans_eq (mul_comm _ _)
    rw [div_pow] at h2
    have h3 : ρ ^ k ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ) * Real.exp (ρ / 2)) :=
      (div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp h2
    linarith
  have hexp_eq : Real.exp (ρ / 2) * Real.exp (-ρ) = Real.exp (-(1 / 2 : ℝ) * ρ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    ρ ^ k * Real.exp (-ρ)
      ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (ρ / 2)) * Real.exp (-ρ) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (-(1 / 2 : ℝ) * ρ) := by
        rw [mul_assoc, hexp_eq]

private lemma unitSphereMeasure_two : unitSphereMeasure 2 = 2 * Real.pi := by
  rw [unitSphereMeasure_eq_nat_mul_unitBallVolume, unitBallVolume_def, Measure.real,
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  norm_num

private lemma isNormalizedRadialProfile_rvExpProfile :
    IsNormalizedRadialProfile 2 rvExpProfile := by
  have hmeas : Measurable rvExpProfile :=
    (measurable_const.mul (Real.continuous_exp.comp continuous_neg).measurable).indicator
      measurableSet_Ioi
  have hnonneg : ∀ ρ > 0, 0 ≤ rvExpProfile ρ := fun ρ hρ ↦ by
    rw [rvExpProfile, Set.indicator_of_mem hρ]
    exact mul_nonneg (div_nonneg zero_le_one (by positivity [Real.pi_pos])) (Real.exp_pos _).le
  have hzero : ∀ ρ ≤ 0, rvExpProfile ρ = 0 := fun ρ hρ ↦
    Set.indicator_of_notMem (not_lt.mpr hρ) _
  have hint_eq : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      ρ ^ (2 - 1) * rvExpProfile ρ = (1 / (2 * Real.pi)) * (ρ ^ 1 * Real.exp (-ρ)) := by
    intro ρ hρ
    rw [rvExpProfile, Set.indicator_of_mem hρ]
    norm_num
    ring
  have hint_on : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (2 - 1) * rvExpProfile ρ) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_pow_mul_exp_neg 1).const_mul (1 / (2 * Real.pi)))
      (fun ρ hρ ↦ (hint_eq ρ hρ).symm) measurableSet_Ioi
  have hint_val : ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (2 - 1) * rvExpProfile ρ = 1 / (2 * Real.pi) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hint_eq, integral_const_mul]
    have hg : ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ 1 * Real.exp (-ρ) = 1 := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := 1)
        (by norm_num) (by norm_num)
      have hgam : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
          mul_one]
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      simpa [hgam, h21] using h
    rw [hg, mul_one]
  refine isNormalizedRadialProfile_iff.mpr ⟨hmeas, hnonneg, hzero, hint_on, ?_⟩
  rw [unitSphereMeasure_two, hint_val]
  field_simp [Real.pi_pos.ne']

/-- Concrete continuous-space realization of the random-variance and pointwise-convergence theorems
in dimension `n = 2` on `((0, 1), dx)` with self-similar scales `ε_j(ω) = ω / max j 1`, `y_j ≡ 0`,
and the normalized smooth exponential profile `φ(ρ) = (2π)⁻¹ exp(-ρ) 𝟙_{(0, ∞)}(ρ)`. -/
theorem nonvacuity_randomVariance_twoDim :
    let ℙ : Measure ℝ := rvProbSpace
    let _ : IsProbabilityMeasure ℙ := isProbabilityMeasure_rvProbSpace
    let φ : ℝ → ℝ := rvExpProfile
    let φ' : ℝ → ℝ := fun ρ ↦ -(1 / (2 * Real.pi)) * Real.exp (-ρ)
    let ε : ℕ → ℝ → ℝ := rvScale
    let y : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    have hε : ∀ j, Measurable (ε j) := measurable_rvScale
    have hy : ∀ j, Measurable (y j) := fun _ ↦ measurable_const
    IsNormalizedRadialProfile 2 φ ∧
    (∀ ρ > 0, HasDerivAt φ (φ' ρ) ρ) ∧
    (∀ ρ > 0, |φ' ρ| ≤ (6 / (2 * Real.pi)) / ρ ^ (2 + 1)) ∧
    (∀ j : ℕ, 1 ≤ j →
      (scaleLaw ℙ (ε j) (hε j) : Measure ℝ) =
        (scaleLaw ℙ (ε 1) (hε 1) : Measure ℝ).map (fun s : ℝ ↦ (j : ℝ)⁻¹ * s)) ∧
    Tendsto (fun j ↦ jointLaw ℙ (ε j) (y j) (hε j) (hy j)) atTop
      (𝓝 (Measure.dirac ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))).toProbabilityMeasure) ∧
    IsWeakTypeOneOne (randomMaximalOperator φ ε y ℙ) ∧
    (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable f →
      ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun j ↦ meanOperator φ (ε j) (y j) ℙ f x) atTop (𝓝 (f x))) := by
  have : IsProbabilityMeasure rvProbSpace := isProbabilityMeasure_rvProbSpace
  have hε : ∀ j, Measurable (rvScale j) := measurable_rvScale
  have hy : ∀ _j : ℕ, Measurable (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) :=
    fun _ ↦ measurable_const
  have hε_pos : ∀ j ω, 0 < rvScale j ω := fun j ω ↦ by
    dsimp only [rvScale]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) ?_
    by_cases hω : ω ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω),
        id_eq, add_zero]
      exact hω.1
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω), zero_add]
      exact zero_lt_one
  have hφ_norm := isNormalizedRadialProfile_rvExpProfile
  have hφ_deriv : ∀ ρ > 0,
      HasDerivAt rvExpProfile (-(1 / (2 * Real.pi)) * Real.exp (-ρ)) ρ := fun ρ hρ ↦ by
    have hderiv_raw : HasDerivAt (fun t : ℝ ↦ (1 / (2 * Real.pi)) * Real.exp (-t))
        (-(1 / (2 * Real.pi)) * Real.exp (-ρ)) ρ := by
      have hexp := (Real.hasDerivAt_exp (-ρ)).comp ρ (hasDerivAt_neg ρ)
      simpa [mul_comm, mul_assoc, neg_mul] using hexp.const_mul (1 / (2 * Real.pi))
    refine hderiv_raw.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hρ] with t ht
    rw [rvExpProfile, Set.indicator_of_mem ht]
  have hφ'_bound : ∀ ρ > 0,
      |-(1 / (2 * Real.pi)) * Real.exp (-ρ)| ≤ (6 / (2 * Real.pi)) / ρ ^ (2 + 1) :=
    fun ρ hρ ↦ by
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg zero_le_one (by positivity [Real.pi_pos])))
        (Real.exp_pos _).le), neg_mul, neg_neg]
      have hpow := Real.pow_div_factorial_le_exp ρ hρ.le 3
      rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num,
        div_le_iff₀ (by norm_num : (0 : ℝ) < 6)] at hpow
      have hexp_le : (Real.exp ρ)⁻¹ ≤ 6 / ρ ^ 3 := by
        rw [le_div_iff₀ (pow_pos hρ 3)]
        calc (Real.exp ρ)⁻¹ * ρ ^ 3 ≤ (Real.exp ρ)⁻¹ * (Real.exp ρ * 6) :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Real.exp_pos _).le)
          _ = 6 := by rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
      calc
        1 / (2 * Real.pi) * Real.exp (-ρ) = 1 / (2 * Real.pi) * (Real.exp ρ)⁻¹ := by
            rw [Real.exp_neg]
        _ ≤ 1 / (2 * Real.pi) * (6 / ρ ^ 3) :=
            mul_le_mul_of_nonneg_left hexp_le
              (div_nonneg zero_le_one (by positivity [Real.pi_pos]))
        _ = 6 / (2 * Real.pi) / ρ ^ (2 + 1) := by ring
  have hself : ∀ j : ℕ, 1 ≤ j →
      (scaleLaw rvProbSpace (rvScale j) (hε j) : Measure ℝ) =
        (scaleLaw rvProbSpace (rvScale 1) (hε 1) : Measure ℝ).map
          (fun s : ℝ ↦ (j : ℝ)⁻¹ * s) := fun j hj ↦ by
    rw [scaleLaw_coe, scaleLaw_coe,
      Measure.map_map (measurable_const_mul (j : ℝ)⁻¹) (hε 1)]
    congr 1
    ext ω
    dsimp only [Function.comp_apply, rvScale]
    rw [max_eq_left hj, max_self, Nat.cast_one, inv_one, one_mul]
  let D : Set ℝ := {x : ℝ | x ≠ 0}
  have hD : Dense D := by
    rw [Metric.dense_iff]
    intro x r hr
    by_cases hx0 : x = 0
    · exact ⟨r / 2, by rw [Metric.mem_ball, hx0, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]; linarith, ne_of_gt (half_pos hr)⟩
    · exact ⟨x, Metric.mem_ball_self hr, hx0⟩
  have hIoc : ∀ a ∈ D, ∀ b ∈ D, a < b →
      Tendsto (fun j ↦ (scaleLaw rvProbSpace (rvScale j) (hε j) : Measure ℝ) (Set.Ioc a b))
        atTop (𝓝 (((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ) (Set.Ioc a b))) := by
    intro a ha b hb hab
    rw [Measure.coe_toProbabilityMeasure]
    by_cases hb0 : b < 0
    · have h0not : (0 : ℝ) ∉ Set.Ioc a b := fun hmem ↦ not_lt.mpr hmem.2 hb0
      have hdir : Measure.dirac (0 : ℝ) (Set.Ioc a b) = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_of_notMem h0not]
      rw [hdir]
      refine tendsto_const_nhds.congr fun j ↦ ?_
      rw [scaleLaw_coe, Measure.map_apply (hε j) measurableSet_Ioc]
      have hempty : rvScale j ⁻¹' Set.Ioc a b = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        intro hmem
        exact not_lt.mpr (hmem.2.trans hb0.le) (hε_pos j ω)
      rw [hempty, measure_empty]
    · push Not at hb0
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
      by_cases ha0 : a < 0
      · have h0mem : (0 : ℝ) ∈ Set.Ioc a b := ⟨ha0, hb_pos.le⟩
        have hdir : Measure.dirac (0 : ℝ) (Set.Ioc a b) = 1 :=
          Measure.dirac_apply_of_mem h0mem
        rw [hdir]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / b)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N 1, fun j hj ↦ ?_⟩)
        have hj1 : 1 ≤ j := (le_max_right N 1).trans hj
        have hjN : N ≤ j := (le_max_left N 1).trans hj
        have hjb : 1 / b < (j : ℝ) := hN.trans_le (Nat.cast_le.mpr hjN)
        have hinv_le : (j : ℝ)⁻¹ ≤ b := by
          rw [inv_le_comm₀ (Nat.cast_pos.mpr hj1) hb_pos, ← one_div]
          exact hjb.le
        dsimp only
        rw [scaleLaw_coe, Measure.map_apply (hε j) measurableSet_Ioc]
        have hfull : rvProbSpace (rvScale j ⁻¹' Set.Ioc a b) = 1 := by
          refine le_antisymm prob_le_one ?_
          calc (1 : ℝ≥0∞) = rvProbSpace Set.univ := measure_univ.symm
            _ = volume (Set.Ioo (0 : ℝ) 1) := by rw [rvProbSpace, Measure.restrict_apply_univ]
            _ ≤ rvProbSpace (rvScale j ⁻¹' Set.Ioc a b) := by
                rw [rvProbSpace, Measure.restrict_apply ((hε j) measurableSet_Ioc)]
                refine measure_mono fun ω hω ↦ ⟨?_, hω⟩
                refine ⟨lt_trans ha0 (hε_pos j ω), ?_⟩
                dsimp only [rvScale]
                rw [Set.indicator_of_mem hω,
                  Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), id_eq, add_zero,
                  max_eq_left hj1]
                calc (j : ℝ)⁻¹ * ω ≤ (j : ℝ)⁻¹ * 1 :=
                      mul_le_mul_of_nonneg_left hω.2.le (by positivity)
                  _ = (j : ℝ)⁻¹ := mul_one _
                  _ ≤ b := hinv_le
        exact hfull.symm
      · push Not at ha0
        have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
        have h0not : (0 : ℝ) ∉ Set.Ioc a b := fun hmem ↦ not_lt.mpr ha0 hmem.1
        have hdir : Measure.dirac (0 : ℝ) (Set.Ioc a b) = 0 := by
          rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_of_notMem h0not]
        rw [hdir]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / a)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N 1, fun j hj ↦ ?_⟩)
        have hj1 : 1 ≤ j := (le_max_right N 1).trans hj
        have hjN : N ≤ j := (le_max_left N 1).trans hj
        have hja : 1 / a < (j : ℝ) := hN.trans_le (Nat.cast_le.mpr hjN)
        have hinv_lt : (j : ℝ)⁻¹ < a := by
          rw [inv_lt_comm₀ (Nat.cast_pos.mpr hj1) ha_pos, ← one_div]
          exact hja
        dsimp only
        rw [scaleLaw_coe, Measure.map_apply (hε j) measurableSet_Ioc]
        have hnull : rvProbSpace (rvScale j ⁻¹' Set.Ioc a b) = 0 := by
          rw [rvProbSpace, Measure.restrict_apply ((hε j) measurableSet_Ioc)]
          have hinter : rvScale j ⁻¹' Set.Ioc a b ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro hmem hω
            have hlt : rvScale j ω < a := by
              dsimp only [rvScale]
              rw [Set.indicator_of_mem hω,
                Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), id_eq, add_zero,
                max_eq_left hj1]
              calc (j : ℝ)⁻¹ * ω < (j : ℝ)⁻¹ * 1 :=
                    mul_lt_mul_of_pos_left hω.2 (inv_pos.mpr (Nat.cast_pos.mpr hj1))
                _ = (j : ℝ)⁻¹ := mul_one _
                _ < a := hinv_lt
            exact not_lt.mpr hlt.le hmem.1
          rw [hinter, measure_empty]
        exact hnull.symm
  have hjoint : Tendsto (fun j ↦
      jointLaw rvProbSpace (rvScale j) (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (hε j) (hy j)) atTop
      (𝓝 (Measure.dirac ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))).toProbabilityMeasure) :=
    tendsto_jointLaw_dirac_of_dense_Ioc rvProbSpace rvScale _ hε hy hD hIoc
      ⟨1, zero_lt_one, fun j ↦ Filter.Eventually.of_forall fun ω ↦ by
        simp [(hε_pos j ω).le]⟩
  have hweak : IsWeakTypeOneOne
      (randomMaximalOperator rvExpProfile rvScale (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        rvProbSpace) :=
    weakTypeOneOne_randomMaximalOperator_selfSimilar hφ_norm.isIntegrableRadialProfile
      hφ_deriv (by positivity [Real.pi_pos]) hφ'_bound hε hε_pos (fun _ _ ↦ rfl) rvProbSpace hself
  have hae : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable f →
      ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun j ↦
          meanOperator rvExpProfile (rvScale j) (fun _ : ℝ ↦ 0) rvProbSpace f x)
          atTop (𝓝 (f x)) := fun f hf ↦
    ae_tendsto_meanOperator_of_weakTypeOneOne rvProbSpace hφ_norm rvScale _ hε hy hε_pos
      hjoint hweak hf
  exact ⟨hφ_norm, hφ_deriv, hφ'_bound, hself, hjoint, hweak, hae⟩

end RandomVarianceWitness

section ConeJointWitness

/-- Open 2D cone `{(s, y) ∈ (0, 1) × ℝ² : ‖y‖ < s}` supporting the non-product joint law. -/
def coneSet : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {p | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) p.1}

/-- Measurability of `coneSet`. -/
theorem measurableSet_coneSet : MeasurableSet coneSet := by
  have hrew : coneSet =
      (Prod.fst ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
        {p : ℝ × EuclideanSpace ℝ (Fin 2) | ‖p.2‖ < p.1} := by
    ext p
    simp [coneSet, Metric.mem_ball, dist_zero_right]
  rw [hrew]
  exact (measurableSet_Ioo.preimage measurable_fst).inter
    (measurableSet_lt measurable_snd.norm measurable_fst)

/-- Uniform density `(3/π) 𝟙_{coneSet}` on `ℝ × ℝ²`. -/
noncomputable def coneDensity : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
  coneSet.indicator (fun _ ↦ 3 / Real.pi)

/-- Measurability of `coneDensity`. -/
theorem measurable_coneDensity : Measurable coneDensity :=
  measurable_const.indicator measurableSet_coneSet

/-- Non-product 2D cone probability space `dℙ(s, y) = (3/π) 𝟙_{0 < s < 1, ‖y‖ < s} ds dy`. -/
noncomputable def coneProbSpace : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (coneDensity p))

/-- `coneProbSpace` is a probability measure. -/
theorem isProbabilityMeasure_coneProbSpace : IsProbabilityMeasure coneProbSpace := by
  refine ⟨?_⟩
  rw [coneProbSpace, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hmeas_prod : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (coneDensity p)) :=
    ENNReal.measurable_ofReal.comp measurable_coneDensity
  rw [lintegral_prod _ hmeas_prod.aemeasurable]
  have hinner : ∀ s : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (coneDensity (s, y)) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun s ↦ ENNReal.ofReal (3 * s ^ 2)) s := fun s ↦ by
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (coneDensity (s, y))) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) s).indicator
            (fun _ ↦ ENNReal.ofReal (3 / Real.pi)) := by
        ext y
        by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) s
        · rw [Set.indicator_of_mem hy, coneDensity,
            Set.indicator_of_mem (⟨hs, hy⟩ : (s, y) ∈ coneSet)]
        · rw [Set.indicator_of_notMem hy, coneDensity,
            Set.indicator_of_notMem (fun (h : (s, y) ∈ coneSet) ↦ by
              dsimp only [coneSet] at h; exact hy h.2),
            ENNReal.ofReal_zero]
      rw [heq, lintegral_indicator measurableSet_ball, setLIntegral_const,
        EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hs.1.le,
        ← ENNReal.ofReal_mul (pow_nonneg hs.1.le 2),
        ← ENNReal.ofReal_mul (div_nonneg (by norm_num) Real.pi_pos.le)]
      congr 1
      field_simp [Real.pi_pos.ne']
    · rw [Set.indicator_of_notMem hs]
      have h0 : ∀ y, ENNReal.ofReal (coneDensity (s, y)) = 0 := fun y ↦ by
        rw [coneDensity,
          Set.indicator_of_notMem (fun (h : (s, y) ∈ coneSet) ↦ by
            dsimp only [coneSet] at h; exact hs h.1),
          ENNReal.ofReal_zero]
      simp [h0]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo]
  have hnonneg : 0 ≤ᶠ[ae (volume.restrict (Set.Ioo (0 : ℝ) 1))] fun s : ℝ ↦ 3 * s ^ 2 :=
    Filter.Eventually.of_forall fun s ↦ by positivity
  have hint_on : IntegrableOn (fun s : ℝ ↦ 3 * s ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    ((continuous_const.mul (continuous_pow 2)).continuousOn).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg,
    integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Positive scale coordinate `ε_j(s, y) = s / max j 1` on `coneSet`, extended by `(max j 1)⁻¹`. -/
noncomputable def coneScale (j : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((max j 1 : ℕ) : ℝ)⁻¹ * (coneSet.indicator Prod.fst p + coneSetᶜ.indicator (fun _ ↦ (1 : ℝ)) p)

/-- Measurability of `coneScale j`. -/
theorem measurable_coneScale (j : ℕ) : Measurable (coneScale j) :=
  measurable_const.mul ((measurable_fst.indicator measurableSet_coneSet).add
    (measurable_const.indicator measurableSet_coneSet.compl))

/-- Random mean coordinate `y_j(s, y) = (max j 1)⁻¹ • y` on `coneSet`, extended by `0`. -/
noncomputable def coneMean (j : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ((max j 1 : ℕ) : ℝ)⁻¹ • coneSet.indicator Prod.snd p

/-- Measurability of `coneMean j`. -/
theorem measurable_coneMean (j : ℕ) : Measurable (coneMean j) :=
  (measurable_snd.indicator measurableSet_coneSet).const_smul (((max j 1 : ℕ) : ℝ)⁻¹)

/-- Exponential nonincreasing profile `exp(-ρ) 𝟙_{(0, ∞)}(ρ)`. -/
noncomputable def coneExpProfile : ℝ → ℝ :=
  (Set.Ioi (0 : ℝ)).indicator (fun ρ ↦ Real.exp (-ρ))

private lemma jointLaw_cone_selfSimilar (j : ℕ) (hj : 1 ≤ j) :
    let _ := isProbabilityMeasure_coneProbSpace
    (jointLaw coneProbSpace (coneScale j) (coneMean j) (measurable_coneScale j)
        (measurable_coneMean j) : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal
        ((j : ℝ) ^ (2 + 1) * coneDensity ((j : ℝ) * p.1, (j : ℝ) • p.2))) := by
  dsimp only
  have : IsProbabilityMeasure coneProbSpace := isProbabilityMeasure_coneProbSpace
  have hε : ∀ k, Measurable (coneScale k) := measurable_coneScale
  have hy : ∀ k, Measurable (coneMean k) := measurable_coneMean
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hsub : {p : ℝ × EuclideanSpace ℝ (Fin 2) | ¬(coneScale 1 p, coneMean 1 p) = p} ⊆
      coneSetᶜ := by
    intro p hp hmem
    apply hp
    dsimp only [coneScale, coneMean]
    rw [max_self, Nat.cast_one, inv_one, one_mul, one_smul, Set.indicator_of_mem hmem,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), Set.indicator_of_mem hmem, add_zero]
  have hae_id : (fun p ↦ (coneScale 1 p, coneMean 1 p)) =ᵐ[coneProbSpace] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null hsub ?_
    rw [coneProbSpace, withDensity_apply _ measurableSet_coneSet.compl]
    have hzero : ∀ p ∈ coneSetᶜ, ENNReal.ofReal (coneDensity p) = 0 := fun p hp ↦ by
      rw [coneDensity, Set.indicator_of_notMem hp, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_coneSet.compl hzero]
    simp
  have hT_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ((j : ℝ)⁻¹ * p.1, (j : ℝ)⁻¹ • p.2)) :=
    (measurable_const.mul measurable_fst).prodMk (measurable_snd.const_smul ((j : ℝ)⁻¹))
  have hcomp : (fun p ↦ (coneScale j p, coneMean j p)) =ᵐ[coneProbSpace]
      (fun p ↦ ((j : ℝ)⁻¹ * p.1, (j : ℝ)⁻¹ • p.2)) := by
    filter_upwards [hae_id] with p hp
    dsimp only [coneScale, coneMean] at hp ⊢
    rw [max_eq_left hj]
    have hp1 : coneScale 1 p = p.1 := congrArg Prod.fst hp
    have hp2 : coneMean 1 p = p.2 := congrArg Prod.snd hp
    dsimp only [coneScale, coneMean] at hp1 hp2
    rw [max_self, Nat.cast_one, inv_one, one_mul] at hp1
    rw [max_self, Nat.cast_one, inv_one, one_smul] at hp2
    exact Prod.ext (by rw [hp1]) (by rw [hp2])
  rw [jointLaw_coe, Measure.map_congr hcomp]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hT_meas hs, coneProbSpace, withDensity_apply _ (hT_meas hs),
    withDensity_apply _ hs]
  have hmeas_L : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ)⁻¹ * p.1, (j : ℝ)⁻¹ • p.2) *
        ENNReal.ofReal (coneDensity p)) :=
    ((measurable_const.indicator hs).comp hT_meas).mul
      (ENNReal.measurable_ofReal.comp measurable_coneDensity)
  have hmeas_R : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) q *
        ENNReal.ofReal ((j : ℝ) ^ (2 + 1) * coneDensity ((j : ℝ) * q.1, (j : ℝ) • q.2))) :=
    (measurable_const.indicator hs).mul (ENNReal.measurable_ofReal.comp (measurable_const.mul
      (measurable_coneDensity.comp
        ((measurable_const.mul measurable_fst).prodMk (measurable_snd.const_smul (j : ℝ))))))
  calc
    ∫⁻ p in ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          ((j : ℝ)⁻¹ * p.1, (j : ℝ)⁻¹ • p.2)) ⁻¹' s),
        ENNReal.ofReal (coneDensity p)
      = ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin 2),
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ)⁻¹ * p.1, (j : ℝ)⁻¹ • p.2) *
            ENNReal.ofReal (coneDensity p) := by
          rw [← lintegral_indicator (hT_meas hs)]
          congr 1 with p
          by_cases hp : ((j : ℝ)⁻¹ * p.1, (j : ℝ)⁻¹ • p.2) ∈ s <;> simp [hp]
    _ = ∫⁻ a : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin 2),
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ)⁻¹ * a, (j : ℝ)⁻¹ • y) *
            ENNReal.ofReal (coneDensity (a, y)) := lintegral_prod _ hmeas_L.aemeasurable
    _ = ∫⁻ a : ℝ, ENNReal.ofReal ((j : ℝ) ^ 2) * ∫⁻ w : EuclideanSpace ℝ (Fin 2),
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ)⁻¹ * a, w) *
            ENNReal.ofReal (coneDensity (a, (j : ℝ) • w)) := by
          refine lintegral_congr fun a ↦ ?_
          have hdil := Measure.lintegral_comp_smul
            (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
            (fun y ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ)⁻¹ * a, (j : ℝ)⁻¹ • y) *
              ENNReal.ofReal (coneDensity (a, y))) hj_pos.ne'
          rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hj_pos 2))] at hdil
          have hrew : (fun w : EuclideanSpace ℝ (Fin 2) ↦
              s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ)⁻¹ * a, (j : ℝ)⁻¹ • ((j : ℝ) • w)) *
                ENNReal.ofReal (coneDensity (a, (j : ℝ) • w))) =
              fun w ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ)⁻¹ * a, w) *
                ENNReal.ofReal (coneDensity (a, (j : ℝ) • w)) := by
            ext w
            rw [smul_smul, inv_mul_cancel₀ hj_pos.ne', one_smul]
          rw [hrew] at hdil
          have hmul := congrArg (ENNReal.ofReal ((j : ℝ) ^ 2) * ·) hdil
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hj_pos.le 2),
            mul_inv_cancel₀ (pow_ne_zero 2 hj_pos.ne'), ENNReal.ofReal_one, one_mul] at hmul
          exact hmul.symm
    _ = ENNReal.ofReal ((j : ℝ) ^ 2) * ∫⁻ a : ℝ, ∫⁻ w : EuclideanSpace ℝ (Fin 2),
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ)⁻¹ * a, w) *
            ENNReal.ofReal (coneDensity (a, (j : ℝ) • w)) := by
          have hmeas_a : Measurable (fun a : ℝ ↦ ∫⁻ w : EuclideanSpace ℝ (Fin 2),
              s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ)⁻¹ * a, w) *
                ENNReal.ofReal (coneDensity (a, (j : ℝ) • w)) ∂volume) :=
            Measurable.lintegral_prod_right
              (((measurable_const.indicator hs).comp
                ((measurable_fst.const_mul ((j : ℝ)⁻¹)).prodMk measurable_snd)).mul
                (ENNReal.measurable_ofReal.comp (measurable_coneDensity.comp
                  (measurable_fst.prodMk (measurable_snd.const_smul (j : ℝ))))))
          exact lintegral_const_mul (ENNReal.ofReal ((j : ℝ) ^ 2)) hmeas_a
    _ = ENNReal.ofReal ((j : ℝ) ^ 2) * (ENNReal.ofReal (j : ℝ) * ∫⁻ b : ℝ,
          ∫⁻ w : EuclideanSpace ℝ (Fin 2),
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, w) *
              ENNReal.ofReal (coneDensity ((j : ℝ) * b, (j : ℝ) • w))) := by
          congr 1
          have hdil := Measure.lintegral_comp_smul (μ := (volume : Measure ℝ))
            (fun a : ℝ ↦ ∫⁻ w : EuclideanSpace ℝ (Fin 2),
              s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ)⁻¹ * a, w) *
                ENNReal.ofReal (coneDensity (a, (j : ℝ) • w))) hj_pos.ne'
          rw [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hj_pos)] at hdil
          have hrew : (fun b : ℝ ↦ ∫⁻ w : EuclideanSpace ℝ (Fin 2),
              s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ)⁻¹ * ((j : ℝ) • b), w) *
                ENNReal.ofReal (coneDensity ((j : ℝ) • b, (j : ℝ) • w))) =
              fun b ↦ ∫⁻ w : EuclideanSpace ℝ (Fin 2),
                s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, w) *
                  ENNReal.ofReal (coneDensity ((j : ℝ) * b, (j : ℝ) • w)) := by
            ext b
            simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hj_pos.ne']
          rw [hrew] at hdil
          have hmul := congrArg (ENNReal.ofReal (j : ℝ) * ·) hdil
          rw [← mul_assoc, ← ENNReal.ofReal_mul hj_pos.le,
            mul_inv_cancel₀ hj_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
          exact hmul.symm
    _ = ∫⁻ b : ℝ, ∫⁻ w : EuclideanSpace ℝ (Fin 2),
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, w) *
            ENNReal.ofReal ((j : ℝ) ^ (2 + 1) * coneDensity ((j : ℝ) * b, (j : ℝ) • w)) := by
          have hmeas_b : Measurable (fun b : ℝ ↦ ∫⁻ w : EuclideanSpace ℝ (Fin 2),
              s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, w) *
                ENNReal.ofReal (coneDensity ((j : ℝ) * b, (j : ℝ) • w))) :=
            Measurable.lintegral_prod_right
              ((measurable_const.indicator hs).mul (ENNReal.measurable_ofReal.comp
                (measurable_coneDensity.comp
                  ((measurable_fst.const_mul (j : ℝ)).prodMk
                    (measurable_snd.const_smul (j : ℝ))))))
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hj_pos.le 2), ← pow_succ,
            ← lintegral_const_mul (ENNReal.ofReal ((j : ℝ) ^ (2 + 1))) hmeas_b]
          refine lintegral_congr fun b ↦ ?_
          have hmeas_w : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦
              s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, w) *
                ENNReal.ofReal (coneDensity ((j : ℝ) * b, (j : ℝ) • w))) :=
            ((measurable_const.indicator hs).comp (measurable_const.prodMk measurable_id)).mul
              (ENNReal.measurable_ofReal.comp (measurable_coneDensity.comp
                (measurable_const.prodMk
                  ((measurable_id (α := EuclideanSpace ℝ (Fin 2))).const_smul (j : ℝ)))))
          rw [← lintegral_const_mul (ENNReal.ofReal ((j : ℝ) ^ (2 + 1))) hmeas_w]
          refine lintegral_congr fun w ↦ ?_
          rw [mul_left_comm, ← ENNReal.ofReal_mul (pow_nonneg hj_pos.le 3)]
    _ = ∫⁻ q : ℝ × EuclideanSpace ℝ (Fin 2),
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) q *
            ENNReal.ofReal ((j : ℝ) ^ (2 + 1) * coneDensity ((j : ℝ) * q.1, (j : ℝ) • q.2)) :=
          (lintegral_prod _ hmeas_R.aemeasurable).symm
    _ = ∫⁻ q in s,
          ENNReal.ofReal ((j : ℝ) ^ (2 + 1) * coneDensity ((j : ℝ) * q.1, (j : ℝ) • q.2)) := by
          rw [← lintegral_indicator hs]
          congr 1 with q
          by_cases hq : q ∈ s <;> simp [hq]

/-- Concrete continuous-space realization of the nontrivial joint-distribution theorems (`n = 2`) on
the non-product 2D cone probability space `dℙ(s, y) = (3/π) 𝟙_{0 < s < 1, ‖y‖ < s} ds dy`,
simultaneously verifying weak type `(1, 1)` for `𝟙_{(0, 1)}`, the scaled indicator bound
(`α = 2, β = 3`), the bounded nonincreasing exponential profile `exp(-ρ)`, and a.e. pointwise
convergence of normalized mollification on `L¹(ℝ²)`. -/
theorem nonvacuity_jointDistribution_twoDim :
    let ℙ : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) := coneProbSpace
    let _ : IsProbabilityMeasure ℙ := isProbabilityMeasure_coneProbSpace
    let ε := coneScale
    let y := coneMean
    let φ₁ : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    let φ₂ : ℝ → ℝ := coneExpProfile
    let φn : ℝ → ℝ := rvExpProfile
    IsWeakTypeOneOne (randomMaximalOperator φ₁ ε y ℙ) ∧
    (∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ}, Measurable f → ∀ x,
      randomMaximalOperator (Set.indicator (Set.Ioo (0 : ℝ) 3) (fun _ ↦ (2 : ℝ))) ε y ℙ f x ≤
        ENNReal.ofReal (2 * (3 : ℝ) ^ 2 * (3 + 1) ^ 2 * (3 / Real.pi) * unitBallVolume 2 ^ 2) *
          TauCeti.maximalFunction volume f x) ∧
    IsWeakTypeOneOne (randomMaximalOperator φ₂ ε y ℙ) ∧
    (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable f →
      ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun j ↦ meanOperator φn (ε j) (y j) ℙ f x) atTop (𝓝 (f x))) := by
  have : IsProbabilityMeasure coneProbSpace := isProbabilityMeasure_coneProbSpace
  have hε : ∀ k, Measurable (coneScale k) := measurable_coneScale
  have hy : ∀ k, Measurable (coneMean k) := measurable_coneMean
  have hε_pos : ∀ j p, 0 < coneScale j p := fun j p ↦ by
    dsimp only [coneScale]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) ?_
    by_cases hp : p ∈ coneSet
    · rw [Set.indicator_of_mem hp, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp),
        add_zero]
      exact hp.1.1
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_mem (Set.mem_compl hp), zero_add]
      exact zero_lt_one
  let r : ℕ → ℝ := fun j ↦ ((max j 1 : ℕ) : ℝ)⁻¹
  have hr : ∀ j, 0 < r j := fun j ↦ inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  let A : ℝ := 3 / Real.pi
  have hA : 0 < A := by positivity [Real.pi_pos]
  let γ : ℕ → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun j q ↦
    ((max j 1 : ℕ) : ℝ) ^ (2 + 1) *
      coneDensity (((max j 1 : ℕ) : ℝ) * q.1, ((max j 1 : ℕ) : ℝ) • q.2)
  have hγ_meas : ∀ j, Measurable (γ j) := fun j ↦
    measurable_const.mul (measurable_coneDensity.comp
      ((measurable_const.mul measurable_fst).prodMk
        (measurable_snd.const_smul ((max j 1 : ℕ) : ℝ))))
  have hjoint_all : ∀ j,
      (jointLaw coneProbSpace (coneScale j) (coneMean j) (hε j) (hy j) :
          Measure (ℝ × EuclideanSpace ℝ (Fin 2))) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ j p)) := by
    intro j
    by_cases hj : 1 ≤ j
    · rw [jointLaw_cone_selfSimilar j hj]
      dsimp only [γ]
      simp_rw [max_eq_left hj]
    · have hj0 : j = 0 := Nat.eq_zero_of_not_pos (by omega)
      subst hj0
      have hscale0 : coneScale 0 = coneScale 1 := rfl
      have hmean0 : coneMean 0 = coneMean 1 := rfl
      have hlaw0 : (jointLaw coneProbSpace (coneScale 0) (coneMean 0) (hε 0) (hy 0) :
          Measure (ℝ × EuclideanSpace ℝ (Fin 2))) =
          (jointLaw coneProbSpace (coneScale 1) (coneMean 1) (hε 1) (hy 1) : Measure _) := by
        simp only [jointLaw_coe, hscale0, hmean0]
      have hmax01 : (max 0 1 : ℕ) = 1 := rfl
      rw [hlaw0, jointLaw_cone_selfSimilar 1 le_rfl]
      dsimp only [γ]
      rw [hmax01]
  have hγ_supp_ball : ∀ j q,
      q ∉ Set.Icc (0 : ℝ) (r j) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r j) →
        γ j q = 0 := by
    intro j q hnot
    dsimp only [γ, coneDensity]
    by_cases hc : (((max j 1 : ℕ) : ℝ) * q.1, ((max j 1 : ℕ) : ℝ) • q.2) ∈ coneSet
    · exfalso
      apply hnot
      have hm_pos : (0 : ℝ) < ((max j 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨⟨by nlinarith [hc.1.1], ?_⟩, ?_⟩
      · change q.1 ≤ r j
        dsimp only [r]
        have h1 : ((max j 1 : ℕ) : ℝ) * q.1 ≤ 1 := hc.1.2.le
        calc q.1 = ((max j 1 : ℕ) : ℝ)⁻¹ * (((max j 1 : ℕ) : ℝ) * q.1) := by
              field_simp [hm_pos.ne']
          _ ≤ ((max j 1 : ℕ) : ℝ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)
          _ = ((max j 1 : ℕ) : ℝ)⁻¹ := mul_one _
      · rw [mem_ball_zero_iff]
        have hnorm : ((max j 1 : ℕ) : ℝ) * ‖q.2‖ < ((max j 1 : ℕ) : ℝ) * q.1 := by
          have h2 := mem_ball_zero_iff.mp hc.2
          rwa [norm_smul, Real.norm_of_nonneg hm_pos.le] at h2
        have hlt1 : ((max j 1 : ℕ) : ℝ) * ‖q.2‖ < 1 := hnorm.trans hc.1.2
        calc ‖q.2‖ = ((max j 1 : ℕ) : ℝ)⁻¹ * (((max j 1 : ℕ) : ℝ) * ‖q.2‖) := by
              field_simp [hm_pos.ne']
          _ < ((max j 1 : ℕ) : ℝ)⁻¹ * 1 :=
              mul_lt_mul_of_pos_left hlt1 (inv_pos.mpr hm_pos)
          _ = r j := mul_one _
    · rw [Set.indicator_of_notMem hc, mul_zero]
  have hγ_bound : ∀ j q, 0 ≤ γ j q ∧ γ j q ≤ A / (r j) ^ (2 + 1) := by
    intro j q
    dsimp only [γ, coneDensity, A, r]
    by_cases hc : (((max j 1 : ℕ) : ℝ) * q.1, ((max j 1 : ℕ) : ℝ) • q.2) ∈ coneSet
    · rw [Set.indicator_of_mem hc]
      constructor
      · positivity [Real.pi_pos]
      · rw [inv_pow, div_inv_eq_mul, mul_comm]
    · rw [Set.indicator_of_notMem hc, mul_zero]
      exact ⟨le_rfl, by positivity [Real.pi_pos]⟩
  have hself : ∀ j : ℕ, 1 ≤ j →
      (jointLaw coneProbSpace (coneScale j) (coneMean j) (hε j) (hy j) : Measure _) =
        (jointLaw coneProbSpace (coneScale 1) (coneMean 1) (hε 1) (hy 1) : Measure _).map
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (((j : ℝ))⁻¹ * p.1, ((j : ℝ))⁻¹ • p.2)) := by
    intro j hj
    have hmap_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (((j : ℝ))⁻¹ * p.1, ((j : ℝ))⁻¹ • p.2)) :=
      (measurable_fst.const_mul _).prodMk (measurable_snd.const_smul ((j : ℝ)⁻¹))
    rw [jointLaw_coe, jointLaw_coe, Measure.map_map hmap_meas ((hε 1).prodMk (hy 1))]
    congr 1
    funext p
    dsimp only [Function.comp_apply, coneScale, coneMean]
    refine Prod.ext ?_ ?_
    · rw [max_eq_left hj, max_self, Nat.cast_one, inv_one, one_mul]
    · rw [max_eq_left hj, max_self, Nat.cast_one, inv_one, one_smul]
  let g₁ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 3 / Real.pi)
  have hg₁_int : IntegrableOn g₁ (Set.Ioi (0 : ℝ)) := by
    have heq : Set.EqOn g₁ (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ 3 / Real.pi))
        (Set.Ioi (0 : ℝ)) := fun s hs ↦ by
      by_cases hs1 : s ≤ 1
      · simp [g₁, Set.mem_Icc.mpr ⟨hs.le, hs1⟩, Set.mem_Ioc.mpr ⟨hs, hs1⟩]
      · simp [g₁, show s ∉ Set.Icc (0 : ℝ) 1 from fun h ↦ hs1 h.2,
          show s ∉ Set.Ioc (0 : ℝ) 1 from fun h ↦ hs1 h.2]
    have hvol_fin : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    exact IntegrableOn.congr_fun
      ((integrableOn_const hvol_fin).integrable_indicator measurableSet_Ioc |>.integrableOn)
      (fun s hs ↦ (heq hs).symm) measurableSet_Ioi
  have hweak_ind : IsWeakTypeOneOne
      (randomMaximalOperator (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
        coneScale coneMean coneProbSpace) := by
    refine weakTypeOneOne_randomMaximalOperator_selfSimilar_indicator rfl hε hy coneProbSpace
      hself zero_lt_one zero_lt_one measurable_coneDensity ?_ ?_
      (by simpa [γ] using hjoint_all 1) hg₁_int ?_
    · intro p
      rw [coneDensity]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity [Real.pi_pos]) p
    · intro p hp
      rw [coneDensity]
      refine Set.indicator_of_notMem (fun (h : p ∈ coneSet) ↦ hp ?_) _
      dsimp only [coneSet] at h
      exact ⟨⟨h.1.1.le, h.1.2.le⟩,
        Metric.ball_subset_closedBall (Metric.ball_subset_ball h.1.2.le h.2)⟩
    · intro s _ y
      dsimp only [coneDensity, g₁]
      by_cases h1 : (s, y) ∈ coneSet
      · rw [Set.indicator_of_mem h1]
        dsimp only [coneSet] at h1
        have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨h1.1.1.le, h1.1.2.le⟩
        rw [Set.indicator_of_mem hs_icc]
      · rw [Set.indicator_of_notMem h1]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity [Real.pi_pos]) s
  have hcor : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ}, Measurable f → ∀ x,
      randomMaximalOperator (Set.indicator (Set.Ioo (0 : ℝ) 3) (fun _ ↦ (2 : ℝ)))
          coneScale coneMean coneProbSpace f x ≤
        ENNReal.ofReal (2 * (3 : ℝ) ^ 2 * (3 + 1) ^ 2 * (3 / Real.pi) * unitBallVolume 2 ^ 2) *
          TauCeti.maximalFunction volume f x := fun {f} hf x ↦
    randomMaximalOperator_le_maximalFunction_scaledIndicator (by norm_num) (by norm_num) rfl
      hε hy coneProbSpace hr hA hγ_meas hjoint_all hγ_supp_ball hγ_bound hf x
  have hφ₂_meas : Measurable coneExpProfile :=
    (Real.continuous_exp.comp continuous_neg).measurable.indicator measurableSet_Ioi
  have hφ₂_nonneg : ∀ ρ > 0, 0 ≤ coneExpProfile ρ := fun ρ hρ ↦ by
    rw [coneExpProfile, Set.indicator_of_mem hρ]
    exact (Real.exp_pos _).le
  have hφ₂_bdd : ∃ M : ℝ, ∀ ρ > 0, coneExpProfile ρ ≤ M := ⟨1, fun ρ hρ ↦ by
    rw [coneExpProfile, Set.indicator_of_mem hρ]
    exact Real.exp_le_one_iff.mpr (by linarith)⟩
  have hφ₂_mono : AntitoneOn coneExpProfile (Set.Ioi 0) := by
    intro a ha b hb hab
    rw [coneExpProfile, Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    exact Real.exp_le_exp.mpr (by linarith)
  have hφ₂_mom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * coneExpProfile ‖x‖) := by
    refine (integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (f := fun ρ : ℝ ↦ ρ ^ 2 * coneExpProfile ρ)).mpr ?_
    rw [finrank_euclideanSpace_fin]
    have heq : ∀ ρ ∈ Set.Ioi (0 : ℝ),
        ρ ^ (2 - 1) • (ρ ^ 2 * coneExpProfile ρ) = ρ ^ 3 * Real.exp (-ρ) := fun ρ hρ ↦ by
      rw [coneExpProfile, Set.indicator_of_mem hρ, smul_eq_mul]
      ring
    exact IntegrableOn.congr_fun (integrableOn_pow_mul_exp_neg 3)
      (fun ρ hρ ↦ (heq ρ hρ).symm) measurableSet_Ioi
  have hγ_supp_cb : ∀ j q,
      q ∉ Set.Icc (0 : ℝ) (r j) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r j) →
        γ j q = 0 := fun j q hq ↦
    hγ_supp_ball j q fun hm ↦ hq ⟨hm.1, Metric.ball_subset_closedBall hm.2⟩
  have hweak_exp : IsWeakTypeOneOne
      (randomMaximalOperator coneExpProfile coneScale coneMean coneProbSpace) :=
    weakTypeOneOne_randomMaximalOperator_nonincreasing hφ₂_meas hφ₂_nonneg hφ₂_bdd hφ₂_mono
      hφ₂_mom hε hy coneProbSpace hr hA hγ_meas hjoint_all hγ_supp_cb hγ_bound
  have hφn := isNormalizedRadialProfile_rvExpProfile
  have hφn_bdd : ∃ M : ℝ, ∀ ρ > 0, rvExpProfile ρ ≤ M := ⟨1 / (2 * Real.pi), fun ρ hρ ↦ by
    rw [rvExpProfile, Set.indicator_of_mem hρ]
    exact mul_le_of_le_one_right (div_nonneg zero_le_one (by positivity [Real.pi_pos]))
      (Real.exp_le_one_iff.mpr (by linarith))⟩
  have hφn_mono : AntitoneOn rvExpProfile (Set.Ioi 0) := by
    intro a ha b hb hab
    rw [rvExpProfile, Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (div_nonneg zero_le_one (by positivity [Real.pi_pos]))
  have hφn_mom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * rvExpProfile ‖x‖) := by
    refine (integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (f := fun ρ : ℝ ↦ ρ ^ 2 * rvExpProfile ρ)).mpr ?_
    rw [finrank_euclideanSpace_fin]
    have heq : ∀ ρ ∈ Set.Ioi (0 : ℝ),
        ρ ^ (2 - 1) • (ρ ^ 2 * rvExpProfile ρ) =
          (1 / (2 * Real.pi)) * (ρ ^ 3 * Real.exp (-ρ)) := fun ρ hρ ↦ by
      rw [rvExpProfile, Set.indicator_of_mem hρ, smul_eq_mul]
      ring
    exact IntegrableOn.congr_fun ((integrableOn_pow_mul_exp_neg 3).const_mul _)
      (fun ρ hρ ↦ (heq ρ hρ).symm) measurableSet_Ioi
  have hweak_norm : IsWeakTypeOneOne
      (randomMaximalOperator rvExpProfile coneScale coneMean coneProbSpace) :=
    weakTypeOneOne_randomMaximalOperator_nonincreasing hφn.measurable hφn.nonneg hφn_bdd
      hφn_mono hφn_mom hε hy coneProbSpace hr hA hγ_meas hjoint_all hγ_supp_cb hγ_bound
  let D : Set ℝ := {x : ℝ | x ≠ 0}
  have hD : Dense D := by
    rw [Metric.dense_iff]
    intro x rx hrx
    by_cases hx0 : x = 0
    · exact ⟨rx / 2, by rw [Metric.mem_ball, hx0, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (half_pos hrx)]; linarith, ne_of_gt (half_pos hrx)⟩
    · exact ⟨x, Metric.mem_ball_self hrx, hx0⟩
  have hscale_tendsto : Tendsto (fun j ↦ scaleLaw coneProbSpace (coneScale j) (hε j)) atTop
      (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
    refine tendsto_scaleLaw_dirac_of_dense_Ioc coneProbSpace coneScale hε hD
      fun a ha b hb hab ↦ ?_
    rw [Measure.coe_toProbabilityMeasure]
    by_cases hb0 : b < 0
    · have h0not : (0 : ℝ) ∉ Set.Ioc a b := fun hmem ↦ not_lt.mpr hmem.2 hb0
      rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_of_notMem h0not]
      refine tendsto_const_nhds.congr fun j ↦ ?_
      rw [scaleLaw_coe, Measure.map_apply (hε j) measurableSet_Ioc]
      have hempty : coneScale j ⁻¹' Set.Ioc a b = ∅ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        intro hm
        exact not_lt.mpr (hm.2.trans hb0.le) (hε_pos j p)
      rw [hempty, measure_empty]
    · push Not at hb0
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
      by_cases ha0 : a < 0
      · have h0mem : (0 : ℝ) ∈ Set.Ioc a b := ⟨ha0, hb_pos.le⟩
        rw [Measure.dirac_apply_of_mem h0mem]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / b)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N 1, fun j hj ↦ ?_⟩)
        have hj1 : 1 ≤ j := (le_max_right N 1).trans hj
        have hjN : N ≤ j := (le_max_left N 1).trans hj
        have hinv_le : (j : ℝ)⁻¹ ≤ b := by
          rw [inv_le_comm₀ (Nat.cast_pos.mpr hj1) hb_pos, ← one_div]
          exact (hN.trans_le (Nat.cast_le.mpr hjN)).le
        have hle1 : coneScale j ⁻¹' Set.Ioc a b = Set.univ := by
          ext p
          simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_univ, iff_true]
          refine ⟨lt_trans ha0 (hε_pos j p), ?_⟩
          dsimp only [coneScale]
          rw [max_eq_left hj1]
          by_cases hp : p ∈ coneSet
          · rw [Set.indicator_of_mem hp, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp),
              add_zero]
            calc (j : ℝ)⁻¹ * p.1 ≤ (j : ℝ)⁻¹ * 1 :=
                  mul_le_mul_of_nonneg_left hp.1.2.le (by positivity)
              _ = (j : ℝ)⁻¹ := mul_one _
              _ ≤ b := hinv_le
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_mem (Set.mem_compl hp), zero_add,
              mul_one]
            exact hinv_le
        dsimp only
        rw [scaleLaw_coe, Measure.map_apply (hε j) measurableSet_Ioc, hle1, measure_univ]
      · push Not at ha0
        have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
        have h0not : (0 : ℝ) ∉ Set.Ioc a b := fun hmem ↦ not_lt.mpr ha0 hmem.1
        rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_of_notMem h0not]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / a)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N 1, fun j hj ↦ ?_⟩)
        have hj1 : 1 ≤ j := (le_max_right N 1).trans hj
        have hjN : N ≤ j := (le_max_left N 1).trans hj
        have hinv_lt : (j : ℝ)⁻¹ < a := by
          rw [inv_lt_comm₀ (Nat.cast_pos.mpr hj1) ha_pos, ← one_div]
          exact hN.trans_le (Nat.cast_le.mpr hjN)
        have hempty : coneScale j ⁻¹' Set.Ioc a b = ∅ := by
          ext p
          simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
          intro hm
          have hlt : coneScale j p < a := by
            dsimp only [coneScale]
            rw [max_eq_left hj1]
            by_cases hp : p ∈ coneSet
            · rw [Set.indicator_of_mem hp,
                Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp), add_zero]
              calc (j : ℝ)⁻¹ * p.1 < (j : ℝ)⁻¹ * 1 :=
                    mul_lt_mul_of_pos_left hp.1.2 (inv_pos.mpr (Nat.cast_pos.mpr hj1))
                _ = (j : ℝ)⁻¹ := mul_one _
                _ < a := hinv_lt
            · rw [Set.indicator_of_notMem hp, Set.indicator_of_mem (Set.mem_compl hp), zero_add,
                mul_one]
              exact hinv_lt
          exact not_lt.mpr hlt.le hm.1
        dsimp only
        rw [scaleLaw_coe, Measure.map_apply (hε j) measurableSet_Ioc, hempty, measure_empty]
  have hjoint_tendsto : Tendsto (fun j ↦
      jointLaw coneProbSpace (coneScale j) (coneMean j) (hε j) (hy j)) atTop
      (𝓝 (Measure.dirac ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))).toProbabilityMeasure) :=
    tendsto_jointLaw_dirac_of_tendsto_scaleLaw coneProbSpace coneScale coneMean hε hy
      hscale_tendsto ⟨1, zero_lt_one, fun j ↦ Filter.Eventually.of_forall fun p ↦ by
        dsimp only [coneScale, coneMean]
        rw [one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        by_cases hp : p ∈ coneSet
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp,
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp), add_zero]
          exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hp.2).le (by positivity)
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp,
            Set.indicator_of_mem (Set.mem_compl hp), norm_zero, mul_zero, zero_add, mul_one]
          exact inv_nonneg.mpr (Nat.cast_nonneg _)⟩
  have hae : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable f →
      ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun j ↦ meanOperator rvExpProfile (coneScale j) (coneMean j) coneProbSpace f x)
          atTop (𝓝 (f x)) := fun f hf ↦
    ae_tendsto_meanOperator_of_weakTypeOneOne coneProbSpace hφn coneScale coneMean hε hy hε_pos
      hjoint_tendsto hweak_norm hf
  exact ⟨hweak_ind, hcor, hweak_exp, hae⟩

end ConeJointWitness

section RandomMeanWitness

/-- Unbounded `L¹` probability density `γ(y) = (1/2) (1 - y)^(-1/2) 𝟙_{(0, 1)}(y)` on `ℝ`. -/
noncomputable def blowupDensity : ℝ → ℝ :=
  (Set.Ioo (0 : ℝ) 1).indicator (fun y ↦ (1 / 2 : ℝ) * (1 - y) ^ (-(1 / 2 : ℝ)))

/-- Measurability of `blowupDensity`. -/
theorem measurable_blowupDensity : Measurable blowupDensity :=
  (measurable_const.mul
    ((measurable_const.sub (measurable_id (α := ℝ))).pow_const _)).indicator measurableSet_Ioo

private lemma blowupDensity_nonneg (t : ℝ) : 0 ≤ blowupDensity t :=
  Set.indicator_nonneg (fun _ ht ↦
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [ht.2]) _)) t

private lemma blowupDensity_integrable : Integrable blowupDensity volume := by
  have hinter_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hsub_int : IntervalIntegrable (fun y : ℝ ↦ (1 / 2 : ℝ) * (1 - y) ^ (-(1 / 2 : ℝ)))
      volume 0 1 := by
    have hcomp := (hinter_int.const_mul (1 / 2 : ℝ)).comp_sub_left 1
    simpa [sub_self, sub_zero] using hcomp.symm
  exact (hsub_int.1.mono_set Set.Ioo_subset_Ioc_self).integrable_indicator measurableSet_Ioo

private lemma blowupDensity_integral_eq_one : ∫ t : ℝ, blowupDensity t = 1 := by
  rw [blowupDensity, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))) 1,
    sub_self, sub_zero, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- 1D probability measure `dℙ(y) = (1/2) (1 - y)^(-1/2) 𝟙_{(0, 1)}(y) dy` on `ℝ¹`. -/
noncomputable def blowupProbSpace : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity (fun u ↦ ENNReal.ofReal (blowupDensity (u.ofLp 0)))

/-- `blowupProbSpace` is a probability measure. -/
theorem isProbabilityMeasure_blowupProbSpace : IsProbabilityMeasure blowupProbSpace := by
  refine ⟨?_⟩
  rw [blowupProbSpace, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hcomp := measurePreserving_ofEuc1.lintegral_comp
    (ENNReal.measurable_ofReal.comp measurable_blowupDensity)
  change ∫⁻ u : EuclideanSpace ℝ (Fin 1),
    (ENNReal.ofReal ∘ blowupDensity) (ofEuc1 u) = 1
  rw [hcomp]
  simp only [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal blowupDensity_integrable
    (Filter.Eventually.of_forall blowupDensity_nonneg),
    blowupDensity_integral_eq_one, ENNReal.ofReal_one]

/-- Concrete continuous-space realization of the 1D random-mean divergence theorem on the
probability measure `dμ₁(y) = (1/2)(1 - y)^(-1/2) 𝟙_{(0, 1)}(y) dy` and self-similar random means
`y_j(ω) = (max j 1)⁻¹ • ω`. -/
theorem nonvacuity_randomMean_oneDim :
    let ℙ : Measure (EuclideanSpace ℝ (Fin 1)) := blowupProbSpace
    let _ : IsProbabilityMeasure ℙ := isProbabilityMeasure_blowupProbSpace
    let y : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun j ω ↦ ((max j 1 : ℕ) : ℝ)⁻¹ • ω
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      Integrable f ∧ (∀ x, 0 ≤ f x) ∧
      ∀ᵐ x : EuclideanSpace ℝ (Fin 1),
        (∀ j : ℕ, 1 ≤ j → Integrable (fun ω ↦ f (x - y j ω)) ℙ) ∧
        ∀ (M : ℝ) (N : ℕ), ∃ j ≥ N, M < ∫ ω, f (x - y j ω) ∂ℙ := by
  have : IsProbabilityMeasure blowupProbSpace := isProbabilityMeasure_blowupProbSpace
  let y : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun j ω ↦ ((max j 1 : ℕ) : ℝ)⁻¹ • ω
  have hy : ∀ j, Measurable (y j) := fun j ↦
    (measurable_id (α := EuclideanSpace ℝ (Fin 1))).const_smul (((max j 1 : ℕ) : ℝ)⁻¹)
  have hself : ∀ j : ℕ, 1 ≤ j →
      (meanLaw blowupProbSpace (y j) (hy j) : Measure (EuclideanSpace ℝ (Fin 1))) =
        (meanLaw blowupProbSpace (y 1) (hy 1) : Measure (EuclideanSpace ℝ (Fin 1))).map
          (fun u ↦ ((j : ℝ))⁻¹ • u) := fun j hj ↦ by
    have hmap_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ ((j : ℝ))⁻¹ • u) :=
      (measurable_id (α := EuclideanSpace ℝ (Fin 1))).const_smul ((j : ℝ)⁻¹)
    rw [meanLaw_coe, meanLaw_coe, Measure.map_map hmap_meas (hy 1)]
    congr 1 with ω
    dsimp only [Function.comp_apply, y]
    rw [max_eq_left hj, max_self, Nat.cast_one, inv_one, one_smul]
  have hμ1 : (meanLaw blowupProbSpace (y 1) (hy 1) : Measure (EuclideanSpace ℝ (Fin 1))) =
      volume.withDensity
        (fun u : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (blowupDensity (u.ofLp 0))) := by
    rw [meanLaw_coe]
    have hy1_id : y 1 = id := by ext ω; simp [y]
    rw [hy1_id, Measure.map_id]
    rfl
  have hγ_mono : MonotoneOn blowupDensity (Set.Ioo 0 1) := fun a ha b hb hab ↦ by
    rw [blowupDensity, Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hb.2]) (by linarith) (by norm_num)
  have hγ_unbdd : ¬ BddAbove (blowupDensity '' Set.Ioo 0 1) := by
    rw [not_bddAbove_iff]
    intro M
    let C : ℝ := max M 1 + 1
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := min (1 / 2) (1 / (4 * C ^ 2))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_C : δ ≤ 1 / (4 * C ^ 2) := min_le_right _ _
    let t : ℝ := 1 - δ
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨blowupDensity t, ⟨t, ht_mem, rfl⟩, ?_⟩
    rw [blowupDensity, Set.indicator_of_mem ht_mem, show 1 - t = δ by ring,
      Real.rpow_neg hδ_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt δ ≤ 1 / (2 * C) := by
      have hsq : δ ≤ (1 / (2 * C)) ^ 2 := by
        calc δ ≤ 1 / (4 * C ^ 2) := hδ_C
          _ = (1 / (2 * C)) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have hgt : C ≤ (1 / 2 : ℝ) * (Real.sqrt δ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hδ_pos)]
      calc C * Real.sqrt δ ≤ C * (1 / (2 * C)) :=
            mul_le_mul_of_nonneg_left hsqrt_le hC_pos.le
        _ = 1 / 2 := by field_simp [hC_pos.ne']
    have hMC : M < C := lt_of_le_of_lt (le_max_left M 1) (lt_add_one _)
    calc M < C := hMC
      _ ≤ (1 / 2 : ℝ) * (Real.sqrt δ)⁻¹ := hgt
  exact exists_integrable_meanLaw_limsup_eq_top blowupProbSpace hy hself measurable_blowupDensity
    blowupDensity_nonneg blowupDensity_integrable hμ1 hγ_mono hγ_unbdd

end RandomMeanWitness

end Papers.arxiv_2101_07867
