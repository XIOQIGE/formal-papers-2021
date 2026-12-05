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

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pointwise Convergence of Randomized Approximate Identities

Formalization of Section 2 of Aimar–Gómez (`arXiv:2101.07867v1`), establishing:

1. Pointwise convergence `m_j(g)(x) → g(x)` for bounded continuous functions `g` when the joint
   laws `Π_j` of `(ε_j, y_j)` converge weakly to `δ_{(0, 0)}` (Proposition 2.1).
2. Weak convergence of `Π_j` to `δ_{(0, 0)}` from weak convergence of the scale laws `ν_j` to
   `δ_0` (characterized via half-open intervals `(a, b]` with endpoints in a dense subset of `ℝ`)
   together with the linear cone bound `‖y_j‖ ≤ C ε_j` a.s. (Lemma 2.2).
3. Almost everywhere pointwise convergence `m_j(f)(x) → f(x)` for all `f ∈ L¹(ℝⁿ)` under weak type
   `(1, 1)` boundedness of the randomized maximal operator `𝓜` (Theorem 2.3).

## Main declarations

- `meanOperator_tendsto_of_continuous_bounded`: Proposition 2.1, pointwise convergence on bounded
  continuous functions.
- `tendsto_scaleLaw_dirac_of_dense_Ioc`: Dense-set interval characterization of weak convergence of
  `ν_j` to `δ_0` on `ℝ`.
- `tendsto_jointLaw_dirac_of_tendsto_scaleLaw`, `tendsto_jointLaw_dirac_of_dense_Ioc`: Lemma 2.2,
  weak convergence of the joint law `Π_j` to `δ_{(0, 0)}` under `‖y_j‖ ≤ C ε_j` a.s.
- `enorm_meanOperator_le_meanOperatorENNReal`, `enorm_meanOperator_le_randomMaximalOperator`,
  `randomMaximalOperator_lt_top_of_bdd`, `meanOperator_sub_of_randomMaximalOperator_lt_top`,
  `ae_randomMaximalOperator_lt_top`: Pointwise domination and Fubini linearity of `m_j` on
  `{x | 𝓜 f(x) < ∞}`.
- `ae_tendsto_meanOperator_of_weakTypeOneOne`: Theorem 2.3, almost everywhere convergence on
  `L¹(ℝⁿ)`.

## Source correspondence

- `main.tex`, Section 2 (lines 164–270).
-/

public section

namespace Papers.arxiv_2101_07867

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

section Proposition21

private theorem abs_bcf_sub_le_two_mul_norm {α : Type*} [TopologicalSpace α]
    (g : α →ᵇ ℝ) (u v : α) :
    |g u - g v| ≤ 2 * ‖g‖ := by
  calc
    |g u - g v| ≤ |g u| + |g v| := abs_sub _ _
    _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm u) (g.norm_coe_le_norm v)
    _ = 2 * ‖g‖ := by ring

private noncomputable def continuousErrorProfile {n : ℕ} (φ : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin n))
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin n), radialKernel φ w * |g (x - p.2 - p.1 • w) - g x|

private theorem integrable_radialKernel_mul_abs_sub {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsNormalizedRadialProfile n φ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      radialKernel φ w * |g (x - p.2 - p.1 • w) - g x|) := by
  refine (hφ.isIntegrableRadialProfile.integrable_radialKernel.mul_const (2 * ‖g‖)).mono' ?_ ?_
  · simp only [radialKernel_apply]
    refine ((hφ.measurable.comp measurable_norm).mul
      (Continuous.abs ?_).measurable).aestronglyMeasurable
    exact (g.continuous.comp ((continuous_const.sub continuous_const).sub
      (continuous_const_smul p.1))).sub continuous_const
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    have hK : 0 ≤ radialKernel φ w := radialKernel_nonneg hφ.nonneg hφ.zero_nonpos w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK, abs_abs]
    exact mul_le_mul_of_nonneg_left (abs_bcf_sub_le_two_mul_norm g _ _) hK

private theorem continuous_continuousErrorProfile {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsNormalizedRadialProfile n φ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (continuousErrorProfile φ g x) := by
  refine MeasureTheory.continuous_of_dominated
    (bound := fun w ↦ radialKernel φ w * (2 * ‖g‖)) ?_ ?_ ?_ ?_
  · exact fun p ↦ (integrable_radialKernel_mul_abs_sub hφ g x p).aestronglyMeasurable
  · refine fun p ↦ Filter.Eventually.of_forall fun w ↦ ?_
    have hK : 0 ≤ radialKernel φ w := radialKernel_nonneg hφ.nonneg hφ.zero_nonpos w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK, abs_abs]
    exact mul_le_mul_of_nonneg_left (abs_bcf_sub_le_two_mul_norm g _ _) hK
  · exact hφ.isIntegrableRadialProfile.integrable_radialKernel.mul_const _
  · refine Filter.Eventually.of_forall fun w ↦ continuous_const.mul (Continuous.abs ?_)
    exact (g.continuous.comp ((continuous_const.sub continuous_snd).sub
      (continuous_fst.smul continuous_const))).sub continuous_const

private theorem continuousErrorProfile_nonneg {n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsNormalizedRadialProfile n φ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    0 ≤ continuousErrorProfile φ g x p :=
  integral_nonneg fun w ↦ mul_nonneg (radialKernel_nonneg hφ.nonneg hφ.zero_nonpos w) (abs_nonneg _)

private theorem continuousErrorProfile_le {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsNormalizedRadialProfile n φ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    continuousErrorProfile φ g x p ≤ 2 * ‖g‖ := by
  calc
    continuousErrorProfile φ g x p ≤
        ∫ w : EuclideanSpace ℝ (Fin n), radialKernel φ w * (2 * ‖g‖) := by
      refine integral_mono (integrable_radialKernel_mul_abs_sub hφ g x p)
        (hφ.isIntegrableRadialProfile.integrable_radialKernel.mul_const _) fun w ↦ ?_
      exact mul_le_mul_of_nonneg_left (abs_bcf_sub_le_two_mul_norm g _ _)
        (radialKernel_nonneg hφ.nonneg hφ.zero_nonpos w)
    _ = (∫ w : EuclideanSpace ℝ (Fin n), radialKernel φ w) * (2 * ‖g‖) :=
      integral_mul_const _ _
    _ = 2 * ‖g‖ := by rw [hφ.integral_radialKernel_eq_one, one_mul]

private noncomputable def continuousErrorBCF {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsNormalizedRadialProfile n φ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨continuousErrorProfile φ g x, continuous_continuousErrorProfile hφ g x⟩
    (2 * ‖g‖) fun p q ↦ by
      dsimp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      have hp0 := continuousErrorProfile_nonneg hφ g x p
      have hq0 := continuousErrorProfile_nonneg hφ g x q
      have hp1 := continuousErrorProfile_le hφ g x p
      have hq1 := continuousErrorProfile_le hφ g x q
      constructor <;> linarith

private theorem continuousErrorBCF_apply {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsNormalizedRadialProfile n φ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    continuousErrorBCF hφ g x p = continuousErrorProfile φ g x p := rfl

private theorem continuous_mollifiedEval {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsNormalizedRadialProfile n φ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ∫ w : EuclideanSpace ℝ (Fin n), radialKernel φ w * g (x - p.2 - p.1 • w)) := by
  refine MeasureTheory.continuous_of_dominated
    (bound := fun w ↦ radialKernel φ w * ‖g‖) ?_ ?_ ?_ ?_
  · intro p
    simp only [radialKernel_apply]
    refine ((hφ.measurable.comp measurable_norm).mul ?_).aestronglyMeasurable
    exact (g.continuous.comp ((continuous_const.sub continuous_const).sub
      (continuous_const_smul p.1))).measurable
  · refine fun p ↦ Filter.Eventually.of_forall fun w ↦ ?_
    have hK : 0 ≤ radialKernel φ w := radialKernel_nonneg hφ.nonneg hφ.zero_nonpos w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) hK
  · exact hφ.isIntegrableRadialProfile.integrable_radialKernel.mul_const _
  · refine Filter.Eventually.of_forall fun w ↦ continuous_const.mul (g.continuous.comp ?_)
    exact (continuous_const.sub continuous_snd).sub (continuous_fst.smul continuous_const)

private theorem abs_singleMollified_sub_le {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsNormalizedRadialProfile n φ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) (y' : EuclideanSpace ℝ (Fin n)) :
    |(∫ z : EuclideanSpace ℝ (Fin n), dilateRadialKernel n φ s (x - y' - z) * g z) - g x| ≤
      continuousErrorProfile φ g x (s, y') := by
  rw [integral_dilateRadialKernel_mul φ hs x y' g]
  have h1 : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      radialKernel φ w * g (x - y' - s • w)) := by
    refine (hφ.isIntegrableRadialProfile.integrable_radialKernel.mul_const ‖g‖).mono' ?_ ?_
    · simp only [radialKernel_apply]
      refine ((hφ.measurable.comp measurable_norm).mul ?_).aestronglyMeasurable
      exact (g.continuous.comp ((continuous_const.sub continuous_const).sub
        (continuous_const_smul s))).measurable
    · refine Filter.Eventually.of_forall fun w ↦ ?_
      have hK : 0 ≤ radialKernel φ w := radialKernel_nonneg hφ.nonneg hφ.zero_nonpos w
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) hK
  have hgx : ∫ w : EuclideanSpace ℝ (Fin n), radialKernel φ w * g x = g x := by
    rw [integral_mul_const, hφ.integral_radialKernel_eq_one, one_mul]
  calc
    |(∫ w, radialKernel φ w * g (x - y' - s • w)) - g x|
      = |(∫ w, radialKernel φ w * g (x - y' - s • w)) -
          ∫ w, radialKernel φ w * g x| := by rw [hgx]
    _ = |∫ w, (radialKernel φ w * g (x - y' - s • w) - radialKernel φ w * g x)| := by
          rw [← integral_sub h1
            (hφ.isIntegrableRadialProfile.integrable_radialKernel.mul_const _)]
    _ ≤ ∫ w, |radialKernel φ w * g (x - y' - s • w) - radialKernel φ w * g x| :=
          abs_integral_le_integral_abs
    _ = continuousErrorProfile φ g x (s, y') := by
          dsimp only [continuousErrorProfile]
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only
          rw [← mul_sub, abs_mul, abs_of_nonneg (radialKernel_nonneg hφ.nonneg hφ.zero_nonpos w)]

private theorem integrable_singleMollified_sub {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ] {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsNormalizedRadialProfile n φ)
    (ε : Ω → ℝ) (y' : Ω → EuclideanSpace ℝ (Fin n))
    (hε : Measurable ε) (hy' : Measurable y') (hε_pos : ∀ ω, 0 < ε ω)
    (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦
      (∫ z : EuclideanSpace ℝ (Fin n),
        dilateRadialKernel n φ (ε ω) (x - y' ω - z) * g z) - g x) ℙ := by
  have hinner_eq : (fun ω ↦ ∫ z : EuclideanSpace ℝ (Fin n),
      dilateRadialKernel n φ (ε ω) (x - y' ω - z) * g z) =
      (fun ω ↦ ∫ w : EuclideanSpace ℝ (Fin n),
        radialKernel φ w * g (x - y' ω - ε ω • w)) := by
    ext ω
    exact integral_dilateRadialKernel_mul φ (hε_pos ω) x (y' ω) g
  have hmeas_inner : Measurable (fun ω ↦ ∫ z : EuclideanSpace ℝ (Fin n),
      dilateRadialKernel n φ (ε ω) (x - y' ω - z) * g z) := by
    rw [hinner_eq]
    exact Measurable.comp
      (g := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ∫ w : EuclideanSpace ℝ (Fin n), radialKernel φ w * g (x - p.2 - p.1 • w))
      (f := fun ω ↦ (ε ω, y' ω))
      (continuous_mollifiedEval hφ g x).measurable (hε.prodMk hy')
  refine Integrable.of_bound (hmeas_inner.sub measurable_const).aestronglyMeasurable
    (2 * ‖g‖) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_singleMollified_sub_le hφ g x (hε_pos ω) (y' ω)).trans
    (continuousErrorProfile_le hφ g x _)

/-- If the joint distributions `Π_j` of `(ε_j, y_j)` converge weakly to `δ_{(0, 0)}`, `ε_j > 0`,
and `φ` is a normalized radial profile on `ℝⁿ` (`n ≥ 1`), then `m_j(g)(x) → g(x)` for every
bounded continuous function `g` and every `x ∈ ℝⁿ`. -/
theorem meanOperator_tendsto_of_continuous_bounded {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ : IsNormalizedRadialProfile n φ)
    (ε : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hε : ∀ j, Measurable (ε j)) (hy : ∀ j, Measurable (y j))
    (hε_pos : ∀ j ω, 0 < ε j ω)
    (hjoint : Tendsto (fun j ↦ jointLaw ℙ (ε j) (y j) (hε j) (hy j)) atTop
      (𝓝 (Measure.dirac ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).toProbabilityMeasure))
    (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun j ↦ meanOperator φ (ε j) (y j) ℙ g x) atTop (𝓝 (g x)) := by
  have hG_lim : Tendsto (fun j ↦
      ∫ p : ℝ × EuclideanSpace ℝ (Fin n), continuousErrorBCF hφ g x p
        ∂(jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure (ℝ × EuclideanSpace ℝ (Fin n))))
      atTop (𝓝 0) := by
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hjoint)
      (continuousErrorBCF hφ g x)
    have hdir : (∫ p : ℝ × EuclideanSpace ℝ (Fin n), continuousErrorBCF hφ g x p
        ∂((Measure.dirac ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).toProbabilityMeasure :
          Measure (ℝ × EuclideanSpace ℝ (Fin n)))) = 0 := by
      rw [Measure.coe_toProbabilityMeasure, integral_dirac, continuousErrorBCF_apply]
      simp [continuousErrorProfile]
    rwa [hdir] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hG_lim
  rw [Real.norm_eq_abs, meanOperator_def]
  have hint_diff := integrable_singleMollified_sub ℙ hφ (ε j) (y j) (hε j) (hy j) (hε_pos j) g x
  have hint_inner : Integrable (fun ω ↦ ∫ z : EuclideanSpace ℝ (Fin n),
      dilateRadialKernel n φ (ε j ω) (x - y j ω - z) * g z) ℙ :=
    (hint_diff.add (integrable_const (g x))).congr
      (Filter.Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  have hint_G : Integrable (fun ω ↦ continuousErrorBCF hφ g x (ε j ω, y j ω)) ℙ := by
    refine Integrable.of_bound
      ((continuousErrorBCF hφ g x).continuous.measurable.comp
        ((hε j).prodMk (hy j))).aestronglyMeasurable
      (2 * ‖g‖) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, continuousErrorBCF_apply,
      abs_of_nonneg (continuousErrorProfile_nonneg hφ g x _)]
    exact continuousErrorProfile_le hφ g x _
  have hsub : (∫ ω, ∫ z : EuclideanSpace ℝ (Fin n),
      dilateRadialKernel n φ (ε j ω) (x - y j ω - z) * g z ∂volume ∂ℙ) - g x =
      ∫ ω, ((∫ z : EuclideanSpace ℝ (Fin n),
        dilateRadialKernel n φ (ε j ω) (x - y j ω - z) * g z) - g x) ∂ℙ := by
    rw [integral_sub hint_inner (integrable_const (g x)), integral_const, probReal_univ, one_smul]
  calc
    |(∫ ω, ∫ z : EuclideanSpace ℝ (Fin n),
        dilateRadialKernel n φ (ε j ω) (x - y j ω - z) * g z ∂volume ∂ℙ) - g x|
      = |∫ ω, ((∫ z : EuclideanSpace ℝ (Fin n),
          dilateRadialKernel n φ (ε j ω) (x - y j ω - z) * g z) - g x) ∂ℙ| := by rw [hsub]
    _ ≤ ∫ ω, |(∫ z : EuclideanSpace ℝ (Fin n),
          dilateRadialKernel n φ (ε j ω) (x - y j ω - z) * g z) - g x| ∂ℙ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, continuousErrorBCF hφ g x (ε j ω, y j ω) ∂ℙ := by
        refine integral_mono hint_diff.abs hint_G fun ω ↦ ?_
        rw [continuousErrorBCF_apply]
        exact abs_singleMollified_sub_le hφ g x (hε_pos j ω) (y j ω)
    _ = ∫ p : ℝ × EuclideanSpace ℝ (Fin n), continuousErrorBCF hφ g x p
          ∂(jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure (ℝ × EuclideanSpace ℝ (Fin n))) := by
        rw [jointLaw_coe, integral_map ((hε j).prodMk (hy j)).aemeasurable
          (continuousErrorBCF hφ g x).continuous.aestronglyMeasurable]

end Proposition21

section Lemma22

private theorem measureReal_compl_eq_one_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [Measure.real, Measure.real, measure_compl hs (measure_ne_top μ s), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

private theorem dist_integral_bcf_le_of_set_bound {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : α →ᵇ ℝ) (a₀ : α)
    {S : Set α} (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r)
    (hS_bound : ∀ a ∈ S, dist (g a) (g a₀) < r) :
    dist (∫ a, g a ∂μ) (g a₀) ≤ r + (2 * ‖g‖) * μ.real Sᶜ := by
  have hint_abs : Integrable (fun a : α ↦ |g a - g a₀|) μ := by
    refine Integrable.of_bound ((g.continuous.sub continuous_const).abs.aestronglyMeasurable)
      (2 * ‖g‖) (Filter.Eventually.of_forall fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_bcf_sub_le_two_mul_norm g a a₀
  have hsub_int : (∫ a, g a ∂μ) - g a₀ = ∫ a, (g a - g a₀) ∂μ := by
    rw [integral_sub (g.integrable μ) (integrable_const (g a₀)),
      integral_const, probReal_univ, one_smul]
  have h_in : ∫ a in S, |g a - g a₀| ∂μ ≤ r := by
    calc
      ∫ a in S, |g a - g a₀| ∂μ ≤ ∫ _ in S, r ∂μ :=
        setIntegral_mono_on hint_abs.integrableOn (integrableOn_const (by simp))
          hS fun a ha ↦ (Real.dist_eq _ _ ▸ (hS_bound a ha).le)
      _ = r * μ.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ r * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hr.le
        rw [Measure.real, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      _ = r := mul_one _
  have h_out : ∫ a in Sᶜ, |g a - g a₀| ∂μ ≤ (2 * ‖g‖) * μ.real Sᶜ := by
    calc
      ∫ a in Sᶜ, |g a - g a₀| ∂μ ≤ ∫ _ in Sᶜ, (2 * ‖g‖) ∂μ :=
        setIntegral_mono_on hint_abs.integrableOn (integrableOn_const (by simp))
          hS.compl fun a _ ↦ abs_bcf_sub_le_two_mul_norm g a a₀
      _ = (2 * ‖g‖) * μ.real Sᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [Real.dist_eq, hsub_int]
  calc
    |∫ a, (g a - g a₀) ∂μ| ≤ ∫ a, |g a - g a₀| ∂μ := abs_integral_le_integral_abs
    _ = (∫ a in S, |g a - g a₀| ∂μ) + ∫ a in Sᶜ, |g a - g a₀| ∂μ :=
        (integral_add_compl hS hint_abs).symm
    _ ≤ r + (2 * ‖g‖) * μ.real Sᶜ := add_le_add h_in h_out

/-- Dense-set interval characterization of weak convergence to `δ_0` on `ℝ`: if `D` is dense in
`ℝ` and `ν_j((a, b]) → δ_0((a, b])` for all `a, b ∈ D` with `a < b`, then `ν_j → δ_0` weakly. -/
theorem tendsto_scaleLaw_dirac_of_dense_Ioc {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ε : ℕ → Ω → ℝ) (hε : ∀ j, Measurable (ε j))
    {D : Set ℝ} (hD : Dense D)
    (hIoc : ∀ a ∈ D, ∀ b ∈ D, a < b →
      Tendsto (fun j ↦ (scaleLaw ℙ (ε j) (hε j) : Measure ℝ) (Set.Ioc a b)) atTop
        (𝓝 (((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ) (Set.Ioc a b)))) :
    Tendsto (fun j ↦ scaleLaw ℙ (ε j) (hε j)) atTop
      (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hdir : (∫ s : ℝ, g s ∂((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)) = g 0 := by
    rw [Measure.coe_toProbabilityMeasure, integral_dirac]
  rw [hdir, Metric.tendsto_atTop]
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := 0)) (η / 2) hη2
  obtain ⟨a, haD, haIoo⟩ :=
    hD.exists_mem_open (U := Set.Ioo (-δ) 0) isOpen_Ioo ⟨-δ / 2, by linarith, by linarith⟩
  obtain ⟨b, hbD, hbIoo⟩ :=
    hD.exists_mem_open (U := Set.Ioo 0 δ) isOpen_Ioo ⟨δ / 2, by linarith, by linarith⟩
  have hdir_Ioc : ((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ) (Set.Ioc a b) = 1 := by
    rw [Measure.coe_toProbabilityMeasure]
    exact Measure.dirac_apply_of_mem ⟨haIoo.2, hbIoo.1.le⟩
  have hlim_Ioc : Tendsto (fun j ↦ (scaleLaw ℙ (ε j) (hε j) : Measure ℝ) (Set.Ioc a b))
      atTop (𝓝 1) := by
    rw [← hdir_Ioc]
    exact hIoc a haD b hbD (lt_trans haIoo.2 hbIoo.1)
  have hlim_compl : Tendsto (fun j ↦
      (scaleLaw ℙ (ε j) (hε j) : Measure ℝ).real (Set.Ioc a b)ᶜ) atTop (𝓝 0) := by
    have hreal : Tendsto (fun j ↦
        ((scaleLaw ℙ (ε j) (hε j) : Measure ℝ) (Set.Ioc a b)).toReal) atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim_Ioc
    simp only [ENNReal.toReal_one] at hreal
    have hsub : Tendsto (fun j ↦
        1 - (scaleLaw ℙ (ε j) (hε j) : Measure ℝ).real (Set.Ioc a b)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hreal
    rw [sub_self] at hsub
    exact hsub.congr fun j ↦
      (measureReal_compl_eq_one_sub (scaleLaw ℙ (ε j) (hε j) : Measure ℝ)
        measurableSet_Ioc).symm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa using tendsto_const_nhds.mul hlim_compl :
      Tendsto (fun j ↦ (2 * ‖g‖) * (scaleLaw ℙ (ε j) (hε j) : Measure ℝ).real (Set.Ioc a b)ᶜ)
        atTop (𝓝 0))
    (η / 2) hη2
  refine ⟨N, fun j hj ↦ ?_⟩
  have hbound := dist_integral_bcf_le_of_set_bound
    (scaleLaw ℙ (ε j) (hε j) : Measure ℝ) g 0 measurableSet_Ioc hη2 fun s hs ↦ by
      apply hgδ
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_trans haIoo.1 hs.1, lt_of_le_of_lt hs.2 hbIoo.2⟩
  have hNj := hN j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
    at hNj
  linarith

private noncomputable def tentBCF {h : ℝ} (hh : 0 < h) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun s : ℝ ↦ max 0 (1 - |s| / h),
      continuous_const.max (continuous_const.sub (continuous_abs.div_const h))⟩
    1 fun s t ↦ by
      dsimp only [ContinuousMap.coe_mk]
      have hs0 : 0 ≤ max (0 : ℝ) (1 - |s| / h) := le_max_left _ _
      have ht0 : 0 ≤ max (0 : ℝ) (1 - |t| / h) := le_max_left _ _
      have hs1 : max (0 : ℝ) (1 - |s| / h) ≤ 1 :=
        max_le zero_le_one (by have := div_nonneg (abs_nonneg s) hh.le; linarith)
      have ht1 : max (0 : ℝ) (1 - |t| / h) ≤ 1 :=
        max_le zero_le_one (by have := div_nonneg (abs_nonneg t) hh.le; linarith)
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith

/-- If the scale laws `ν_j` of `ε_j` converge weakly to `δ_0` and there exists `C > 0` such that
`‖y_j‖ ≤ C ε_j` almost surely for all `j`, then the joint laws `Π_j` of `(ε_j, y_j)` converge
weakly to `δ_{(0, 0)}`. -/
theorem tendsto_jointLaw_dirac_of_tendsto_scaleLaw {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {n : ℕ}
    (ε : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hε : ∀ j, Measurable (ε j)) (hy : ∀ j, Measurable (y j))
    (hν : Tendsto (fun j ↦ scaleLaw ℙ (ε j) (hε j)) atTop
      (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure))
    (hbound : ∃ C > 0, ∀ j, ∀ᵐ ω ∂ℙ, ‖y j ω‖ ≤ C * ε j ω) :
    Tendsto (fun j ↦ jointLaw ℙ (ε j) (y j) (hε j) (hy j)) atTop
      (𝓝 (Measure.dirac ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).toProbabilityMeasure) := by
  obtain ⟨C, hC, hC_ae⟩ := hbound
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hdir : (∫ p : ℝ × EuclideanSpace ℝ (Fin n), g p
      ∂((Measure.dirac ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).toProbabilityMeasure :
        Measure (ℝ × EuclideanSpace ℝ (Fin n)))) = g (0, 0) := by
    rw [Measure.coe_toProbabilityMeasure, integral_dirac]
  rw [hdir, Metric.tendsto_atTop]
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨δ, hδ, hgδ⟩ :=
    Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := (0, 0))) (η / 2) hη2
  let h : ℝ := δ / (2 * (1 + C))
  have hh : 0 < h := div_pos hδ (by positivity)
  have hh_lt : h < δ := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hCh_lt : C * h < δ := by
    calc
      C * h = (C * δ) / (2 * (1 + C)) := by simp [h, mul_div_assoc]
      _ < δ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Set.Ioc (-h) h ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (C * h)
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_closedBall
  let χ := tentBCF hh
  have hχ_tendsto : Tendsto (fun j ↦
      ∫ s : ℝ, χ s ∂(scaleLaw ℙ (ε j) (hε j) : Measure ℝ)) atTop (𝓝 1) := by
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) χ
    have hχ0 : (∫ s : ℝ, χ s
        ∂((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)) = 1 := by
      rw [Measure.coe_toProbabilityMeasure, integral_dirac]; simp [χ, tentBCF]
    rwa [hχ0] at h
  have hcompl_tendsto : Tendsto (fun j ↦
      (2 * ‖g‖) * (jointLaw ℙ (ε j) (y j) (hε j) (hy j) :
        Measure (ℝ × EuclideanSpace ℝ (Fin n))).real Sᶜ) atTop (𝓝 0) := by
    have h1_sub : Tendsto (fun j ↦
        1 - ∫ s : ℝ, χ s ∂(scaleLaw ℙ (ε j) (hε j) : Measure ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hχ_tendsto
    refine squeeze_zero (fun _ ↦ mul_nonneg (by positivity) measureReal_nonneg) (fun j ↦ ?_)
      (by simpa using tendsto_const_nhds.mul h1_sub :
        Tendsto (fun j ↦ (2 * ‖g‖) * (1 - ∫ s : ℝ, χ s ∂(scaleLaw ℙ (ε j) (hε j) : Measure ℝ)))
          atTop (𝓝 0))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let ν : Measure ℝ := (scaleLaw ℙ (ε j) (hε j) : Measure ℝ)
    let π : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
      (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    have hχ_le_ind : ∫ s, χ s ∂ν ≤ ν.real (Set.Ioc (-h) h) := by
      calc
        ∫ s, χ s ∂ν ≤ ∫ s, (Set.Ioc (-h) h).indicator (fun _ ↦ (1 : ℝ)) s ∂ν := by
          refine integral_mono (χ.integrable ν)
            ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc) fun s ↦ ?_
          by_cases hs : s ∈ Set.Ioc (-h) h
          · rw [Set.indicator_of_mem hs]
            exact max_le zero_le_one (by have := div_nonneg (abs_nonneg s) hh.le; linarith)
          · rw [Set.indicator_of_notMem hs]
            refine max_le le_rfl ?_
            rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
            have habs : h ≤ |s| := by
              rcases hs with h1 | h2
              · linarith [neg_abs_le s]
              · exact le_trans h2.le (le_abs_self s)
            have : 1 ≤ |s| / h := (one_le_div hh).mpr habs
            linarith
        _ = ν.real (Set.Ioc (-h) h) := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
    have hπ_le_ν : π.real Sᶜ ≤ ν.real (Set.Ioc (-h) h)ᶜ := by
      simp only [Measure.real]
      refine ENNReal.toReal_mono (measure_ne_top ν _) ?_
      dsimp only [π, ν]
      rw [jointLaw_coe, scaleLaw_coe, Measure.map_apply ((hε j).prodMk (hy j)) hS.compl,
        Measure.map_apply (hε j) measurableSet_Ioc.compl]
      refine measure_mono_ae ?_
      filter_upwards [hC_ae j] with ω hω hnotS
      simp only [Set.mem_preimage, Set.mem_compl_iff] at hnotS ⊢
      intro hε_mem
      apply hnotS
      refine ⟨hε_mem, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hω.trans (mul_le_mul_of_nonneg_left hε_mem.2 hC.le)
    calc
      π.real Sᶜ ≤ ν.real (Set.Ioc (-h) h)ᶜ := hπ_le_ν
      _ = 1 - ν.real (Set.Ioc (-h) h) := measureReal_compl_eq_one_sub ν measurableSet_Ioc
      _ ≤ 1 - ∫ s, χ s ∂ν := sub_le_sub_left hχ_le_ind 1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcompl_tendsto (η / 2) hη2
  refine ⟨N, fun j hj ↦ ?_⟩
  have hbound := dist_integral_bcf_le_of_set_bound
    (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    g (0, 0) hS hη2 fun p hp ↦ by
      apply hgδ
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      refine max_lt ?_ ?_
      · rw [Real.norm_eq_abs]
        exact (abs_le.mpr ⟨hp.1.1.le, hp.1.2⟩).trans_lt hh_lt
      · exact (by simpa [Metric.mem_closedBall] using hp.2 : ‖p.2‖ ≤ C * h).trans_lt hCh_lt
  have hNj := hN j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
    at hNj
  linarith

/-- If `ν_j((a, b]) → δ_0((a, b])` for `a < b` in a dense subset `D ⊆ ℝ` and there exists `C > 0`
such that `‖y_j‖ ≤ C ε_j` almost surely for all `j`, then the joint laws `Π_j` converge weakly to
`δ_{(0, 0)}`. -/
theorem tendsto_jointLaw_dirac_of_dense_Ioc {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {n : ℕ}
    (ε : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hε : ∀ j, Measurable (ε j)) (hy : ∀ j, Measurable (y j))
    {D : Set ℝ} (hD : Dense D)
    (hIoc : ∀ a ∈ D, ∀ b ∈ D, a < b →
      Tendsto (fun j ↦ (scaleLaw ℙ (ε j) (hε j) : Measure ℝ) (Set.Ioc a b)) atTop
        (𝓝 (((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ) (Set.Ioc a b))))
    (hbound : ∃ C > 0, ∀ j, ∀ᵐ ω ∂ℙ, ‖y j ω‖ ≤ C * ε j ω) :
    Tendsto (fun j ↦ jointLaw ℙ (ε j) (y j) (hε j) (hy j)) atTop
      (𝓝 (Measure.dirac ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).toProbabilityMeasure) :=
  tendsto_jointLaw_dirac_of_tendsto_scaleLaw ℙ ε y hε hy
    (tendsto_scaleLaw_dirac_of_dense_Ioc ℙ ε hε hD hIoc) hbound

end Lemma22

section Theorem23

/-- Pointwise domination `‖m_j(h)(x)‖ₑ ≤ m_j(|h|)(x)` for nonnegative radial kernels. -/
theorem enorm_meanOperator_le_meanOperatorENNReal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {φ : ℝ → ℝ} (hφ : IsNormalizedRadialProfile n φ)
    (ε : Ω → ℝ) (y : Ω → EuclideanSpace ℝ (Fin n)) (ℙ : Measure Ω)
    (hε_pos : ∀ ω, 0 < ε ω)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖meanOperator φ ε y ℙ h x‖ₑ ≤
      meanOperatorENNReal φ ε y ℙ (fun z ↦ ‖h z‖ₑ) x := by
  rw [meanOperator_def, meanOperatorENNReal_def]
  calc
    ‖∫ ω, ∫ z : EuclideanSpace ℝ (Fin n),
        dilateRadialKernel n φ (ε ω) (x - y ω - z) * h z ∂volume ∂ℙ‖ₑ
      ≤ ∫⁻ ω, ‖∫ z : EuclideanSpace ℝ (Fin n),
          dilateRadialKernel n φ (ε ω) (x - y ω - z) * h z ∂volume‖ₑ ∂ℙ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ ω, ∫⁻ z : EuclideanSpace ℝ (Fin n),
          ‖dilateRadialKernel n φ (ε ω) (x - y ω - z) * h z‖ₑ ∂volume ∂ℙ :=
        lintegral_mono fun _ ↦ eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ω, ∫⁻ z : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (dilateRadialKernel n φ (ε ω) (x - y ω - z)) * ‖h z‖ₑ ∂volume ∂ℙ := by
        refine lintegral_congr fun ω ↦ lintegral_congr fun z ↦ ?_
        rw [eNorm_mul, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (dilateRadialKernel_nonneg hφ.nonneg hφ.zero_nonpos (hε_pos ω) _)]

/-- Pointwise domination `‖m_j(h)(x)‖ₑ ≤ 𝓜 h(x)` for `1 ≤ j`. -/
theorem enorm_meanOperator_le_randomMaximalOperator {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {φ : ℝ → ℝ} (hφ : IsNormalizedRadialProfile n φ)
    (ε : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ℙ : Measure Ω)
    (hε_pos : ∀ j ω, 0 < ε j ω)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) {j : ℕ} (hj : 1 ≤ j)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖meanOperator φ (ε j) (y j) ℙ h x‖ₑ ≤ randomMaximalOperator φ ε y ℙ h x :=
  (enorm_meanOperator_le_meanOperatorENNReal hφ (ε j) (y j) ℙ (hε_pos j) h x).trans
    (meanOperatorENNReal_le_randomMaximalOperator φ ε y ℙ h hj x)

/-- On a probability space, a bounded continuous function satisfies `𝓜 g(x) ≤ ‖g‖ < ∞`
everywhere. -/
theorem randomMaximalOperator_lt_top_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ : IsNormalizedRadialProfile n φ)
    (ε : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hε_pos : ∀ j ω, 0 < ε j ω)
    (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    randomMaximalOperator φ ε y ℙ g x < ∞ := by
  rw [randomMaximalOperator_def]
  refine lt_of_le_of_lt (b := ENNReal.ofReal ‖g‖) (iSup₂_le fun j _ ↦ ?_) ENNReal.ofReal_lt_top
  rw [meanOperatorENNReal_def]
  have hbound : ∀ ω, ∫⁻ z : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (dilateRadialKernel n φ (ε j ω) (x - y j ω - z)) * ‖g z‖ₑ ∂volume ≤
      ENNReal.ofReal ‖g‖ := by
    intro ω
    calc
      ∫⁻ z : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (dilateRadialKernel n φ (ε j ω) (x - y j ω - z)) * ‖g z‖ₑ ∂volume
        ≤ ∫⁻ z : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (dilateRadialKernel n φ (ε j ω) (x - y j ω - z)) *
              ENNReal.ofReal ‖g‖ ∂volume := by
          refine lintegral_mono fun z ↦ ?_
          gcongr
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (g.norm_coe_le_norm z)
      _ = (∫⁻ z : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (dilateRadialKernel n φ (ε j ω) (x - y j ω - z)) ∂volume) *
          ENNReal.ofReal ‖g‖ := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = (∫⁻ w : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (radialKernel φ w) ∂volume) * ENNReal.ofReal ‖g‖ := by
          have h := lintegral_dilateRadialKernel_mul hφ.measurable (hε_pos j ω) x (y j ω)
            (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
          simp only [mul_one] at h
          rw [h]
      _ = ENNReal.ofReal (∫ w : EuclideanSpace ℝ (Fin n), radialKernel φ w) *
            ENNReal.ofReal ‖g‖ := by
          rw [ofReal_integral_eq_lintegral_ofReal
            hφ.isIntegrableRadialProfile.integrable_radialKernel
            (Filter.Eventually.of_forall (radialKernel_nonneg hφ.nonneg hφ.zero_nonpos))]
      _ = ENNReal.ofReal ‖g‖ := by
          rw [hφ.integral_radialKernel_eq_one, ENNReal.ofReal_one, one_mul]
  calc
    ∫⁻ ω, ∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (dilateRadialKernel n φ (ε j ω) (x - y j ω - z)) * ‖g z‖ₑ ∂volume ∂ℙ
      ≤ ∫⁻ _, ENNReal.ofReal ‖g‖ ∂ℙ := lintegral_mono hbound
    _ = ENNReal.ofReal ‖g‖ * ℙ Set.univ := lintegral_const _
    _ = ENNReal.ofReal ‖g‖ := by rw [measure_univ, mul_one]

private theorem prod_integrable_of_randomMaximalOperator_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) {n : ℕ}
    {φ : ℝ → ℝ} (hφ : IsNormalizedRadialProfile n φ)
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : ∀ j, Measurable (y j))
    (hε_pos : ∀ j ω, 0 < ε j ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : randomMaximalOperator φ ε y ℙ f x < ∞)
    {j : ℕ} (hj : 1 ≤ j) :
    Integrable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦
      dilateRadialKernel n φ (ε j p.1) (x - y j p.1 - p.2) * f p.2) (ℙ.prod volume) := by
  have hmeas_K : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦
      dilateRadialKernel n φ (ε j p.1) (x - y j p.1 - p.2)) := by
    simp only [dilateRadialKernel_apply]
    exact (((hε j).comp measurable_fst).inv.pow_const n).mul
      (hφ.measurable.comp ((((measurable_const.sub ((hy j).comp measurable_fst)).sub
        measurable_snd).norm).div ((hε j).comp measurable_fst)))
  have haes : AEStronglyMeasurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦
      dilateRadialKernel n φ (ε j p.1) (x - y j p.1 - p.2) * f p.2) (ℙ.prod volume) :=
    hmeas_K.aestronglyMeasurable.mul hf.comp_snd
  refine ⟨haes, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_prod _ haes.eNorm]
  calc
    ∫⁻ ω, ∫⁻ z : EuclideanSpace ℝ (Fin n),
        ‖dilateRadialKernel n φ (ε j ω) (x - y j ω - z) * f z‖ₑ ∂volume ∂ℙ
      = meanOperatorENNReal φ (ε j) (y j) ℙ (fun z ↦ ‖f z‖ₑ) x := by
        rw [meanOperatorENNReal_def]
        refine lintegral_congr fun ω ↦ lintegral_congr fun z ↦ ?_
        rw [eNorm_mul, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (dilateRadialKernel_nonneg hφ.nonneg hφ.zero_nonpos (hε_pos j ω) _)]
    _ ≤ randomMaximalOperator φ ε y ℙ f x :=
        meanOperatorENNReal_le_randomMaximalOperator φ ε y ℙ f hj x
    _ < ∞ := hx

/-- Fubini linearity `m_j(f - g)(x) = m_j(f)(x) - m_j(g)(x)` (`1 ≤ j`) at every point `x` where
both `𝓜 f(x) < ∞` and `𝓜 g(x) < ∞`. -/
theorem meanOperator_sub_of_randomMaximalOperator_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [SFinite ℙ] {n : ℕ}
    {φ : ℝ → ℝ} (hφ : IsNormalizedRadialProfile n φ)
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : ∀ j, Measurable (y j))
    (hε_pos : ∀ j ω, 0 < ε j ω)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f) (hg : AEStronglyMeasurable g)
    {x : EuclideanSpace ℝ (Fin n)}
    (hxf : randomMaximalOperator φ ε y ℙ f x < ∞)
    (hxg : randomMaximalOperator φ ε y ℙ g x < ∞) {j : ℕ} (hj : 1 ≤ j) :
    meanOperator φ (ε j) (y j) ℙ (f - g) x =
      meanOperator φ (ε j) (y j) ℙ f x - meanOperator φ (ε j) (y j) ℙ g x := by
  have hprod_f := prod_integrable_of_randomMaximalOperator_lt_top ℙ hφ hε hy hε_pos hf hxf hj
  have hprod_g := prod_integrable_of_randomMaximalOperator_lt_top ℙ hφ hε hy hε_pos hg hxg hj
  simp only [meanOperator_def, Pi.sub_apply]
  rw [← integral_sub hprod_f.integral_prod_left hprod_g.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [hprod_f.prod_right_ae, hprod_g.prod_right_ae] with ω hωf hωg
  have hmul_sub : (fun z : EuclideanSpace ℝ (Fin n) ↦
      dilateRadialKernel n φ (ε j ω) (x - y j ω - z) * (f z - g z)) =
      (fun z ↦ dilateRadialKernel n φ (ε j ω) (x - y j ω - z) * f z -
        dilateRadialKernel n φ (ε j ω) (x - y j ω - z) * g z) := by
    ext z; ring
  rw [hmul_sub, integral_sub hωf hωg]

/-- If `𝓜` is of weak type `(1, 1)` and `f ∈ L¹(ℝⁿ)`, then `𝓜 f(x) < ∞` for almost every
`x ∈ ℝⁿ`. -/
theorem ae_randomMaximalOperator_lt_top {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (φ : ℝ → ℝ) (ε : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ℙ : Measure Ω)
    (hweak : IsWeakTypeOneOne (randomMaximalOperator φ ε y ℙ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n), randomMaximalOperator φ ε y ℙ f x < ∞ := by
  obtain ⟨A, _, hweakA⟩ := isWeakTypeOneOne_iff.mp hweak
  rw [ae_iff]
  simp only [not_lt, top_le_iff]
  have hsub : {x : EuclideanSpace ℝ (Fin n) | randomMaximalOperator φ ε y ℙ f x = ∞} ⊆
      ⋂ m : ℕ, {x | ENNReal.ofReal ((m : ℝ) + 1) < randomMaximalOperator φ ε y ℙ f x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, hx]
    exact fun _ ↦ ENNReal.ofReal_lt_top
  refine measure_mono_null hsub ?_
  have hlim : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal ((A : ℝ) / ((m : ℝ) + 1)) * ∫⁻ x, ‖f x‖ₑ) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun m : ℕ ↦ (A : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hofReal : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((A : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hdiv
    simpa using ENNReal.Tendsto.mul_const hofReal (Or.inr hf.2.ne)
  refine le_antisymm (ge_of_tendsto' hlim fun m ↦ ?_) zero_le
  let f₀ := hf.aemeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aemeasurable.measurable_mk
  have hf₀_ae : f =ᵐ[volume] f₀ := hf.aemeasurable.ae_eq_mk
  have hmax_eq : randomMaximalOperator φ ε y ℙ f = randomMaximalOperator φ ε y ℙ f₀ := by
    ext x
    simp only [randomMaximalOperator_def, meanOperatorENNReal_def]
    refine iSup_congr fun j ↦ iSup_congr fun _ ↦ lintegral_congr fun ω ↦ lintegral_congr_ae ?_
    filter_upwards [hf₀_ae] with z hz
    rw [hz]
  have hlint_eq : ∫⁻ x, ‖f₀ x‖ₑ = ∫⁻ x, ‖f x‖ₑ :=
    lintegral_congr_ae (hf₀_ae.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [hmax_eq, ← hlint_eq]
  exact (measure_mono (Set.iInter_subset _ m)).trans
    (hweakA f₀ hf₀_meas ((m : ℝ) + 1) (by positivity))

private noncomputable def bcfOfHasCompactSupport {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) :
    EuclideanSpace ℝ (Fin n) →ᵇ ℝ :=
  have hbound : ∃ B : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖g x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hg_supp.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨max B 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport g
    · exact (hB x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
  let B := Classical.choose hbound
  have hB : ∀ x, ‖g x‖ ≤ B := Classical.choose_spec hbound
  BoundedContinuousFunction.mkOfBound ⟨g, hg_cont⟩ (2 * B) fun x y ↦ by
    dsimp only [ContinuousMap.coe_mk]
    rw [Real.dist_eq]
    calc
      |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ B + B := add_le_add (hB x) (hB y)
      _ = 2 * B := by ring

/-- For a normalized radial profile `φ` on `ℝⁿ` (`n ≥ 1`) and positive random scales `ε_j > 0`,
if the joint distributions `Π_j` of `(ε_j, y_j)` converge weakly to `δ_{(0, 0)}` and the randomized
maximal operator `𝓜` is of weak type `(1, 1)`, then `m_j(f)(x) → f(x)` for almost every
`x ∈ ℝⁿ` for every integrable `f ∈ L¹(ℝⁿ)`. -/
theorem ae_tendsto_meanOperator_of_weakTypeOneOne {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ : IsNormalizedRadialProfile n φ)
    (ε : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hε : ∀ j, Measurable (ε j)) (hy : ∀ j, Measurable (y j))
    (hε_pos : ∀ j ω, 0 < ε j ω)
    (hjoint : Tendsto (fun j ↦ jointLaw ℙ (ε j) (y j) (hε j) (hy j)) atTop
      (𝓝 (Measure.dirac ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).toProbabilityMeasure))
    (hweak : IsWeakTypeOneOne (randomMaximalOperator φ ε y ℙ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun j ↦ meanOperator φ (ε j) (y j) ℙ f x) atTop (𝓝 (f x)) := by
  obtain ⟨A, hA, hweakA⟩ := isWeakTypeOneOne_iff.mp hweak
  have hae_fin := ae_randomMaximalOperator_lt_top φ ε y ℙ hweak hf
  rw [ae_iff] at hae_fin ⊢
  let E : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x | ∀ N : ℕ, ∃ j ≥ N, (1 : ℝ) / ((k : ℝ) + 1) ≤ |meanOperator φ (ε j) (y j) ℙ f x - f x|}
  have hsub_union : {x : EuclideanSpace ℝ (Fin n) |
      ¬ Tendsto (fun j ↦ meanOperator φ (ε j) (y j) ℙ f x) atTop (𝓝 (f x))} ⊆
      ⋃ k : ℕ, E k := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rw [Metric.tendsto_atTop, not_forall] at hx
    obtain ⟨r, hr⟩ := hx
    rw [not_imp, not_exists] at hr
    obtain ⟨hr_pos, hr⟩ := hr
    push Not at hr
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / r)
    refine Set.mem_iUnion.mpr ⟨k, fun N ↦ ?_⟩
    obtain ⟨j, hjN, hdist⟩ := hr N
    refine ⟨j, hjN, ?_⟩
    have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ r := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 < (k : ℝ) * r := (div_lt_iff₀ hr_pos).mp hk
      linarith
    exact hk1.trans (Real.dist_eq _ _ ▸ hdist)
  refine measure_mono_null hsub_union (measure_iUnion_null fun k ↦ ?_)
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  rw [zero_add]
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.mpr hη
  have hC_pos : 0 < 4 * ((k : ℝ) + 1) * ((A : ℝ) + 1) := by positivity
  let δ : ℝ := (η : ℝ) / (4 * ((k : ℝ) + 1) * ((A : ℝ) + 1))
  obtain ⟨g, hg_supp, hg_int, hg_cont, hg_integrable⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (div_pos hη_pos hC_pos)
  let g_bcf : EuclideanSpace ℝ (Fin n) →ᵇ ℝ := bcfOfHasCompactSupport hg_cont hg_supp
  have hg_coe : (g_bcf : EuclideanSpace ℝ (Fin n) → ℝ) = g := rfl
  have hg_int_fg : Integrable (f - g) := hf.sub hg_integrable
  have hquarter : (0 : ℝ) < 1 / (4 * ((k : ℝ) + 1)) := by positivity
  have hE_sub : E k ⊆
      {x | ¬ randomMaximalOperator φ ε y ℙ f x < ∞} ∪
      ({x | ENNReal.ofReal ((1 : ℝ) / (4 * ((k : ℝ) + 1))) <
          randomMaximalOperator φ ε y ℙ (f - g) x} ∪
       {x | ENNReal.ofReal ((1 : ℝ) / (4 * ((k : ℝ) + 1))) < ‖f x - g x‖ₑ}) := by
    intro x hxE
    by_cases hxf : randomMaximalOperator φ ε y ℙ f x < ∞
    · right
      have hxg : randomMaximalOperator φ ε y ℙ g x < ∞ := by
        simpa [hg_coe] using randomMaximalOperator_lt_top_of_bdd ℙ hφ ε y hε_pos g_bcf x
      have hconv_g : Tendsto (fun j ↦ meanOperator φ (ε j) (y j) ℙ g x) atTop (𝓝 (g x)) := by
        simpa [hg_coe] using
          meanOperator_tendsto_of_continuous_bounded ℙ hφ ε y hε hy hε_pos hjoint g_bcf x
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv_g (1 / (4 * ((k : ℝ) + 1))) hquarter
      obtain ⟨j, hjN, hbig⟩ := hxE (max N 1)
      have hjN' : N ≤ j := (le_max_left N 1).trans hjN
      have hj1 : 1 ≤ j := (le_max_right N 1).trans hjN
      have hsmall_g : |meanOperator φ (ε j) (y j) ℙ g x - g x| < 1 / (4 * ((k : ℝ) + 1)) := by
        simpa [Real.dist_eq] using hN j hjN'
      have hlin := meanOperator_sub_of_randomMaximalOperator_lt_top ℙ hφ hε hy hε_pos
        hf.aestronglyMeasurable hg_cont.aestronglyMeasurable hxf hxg hj1
      have htri : (1 : ℝ) / ((k : ℝ) + 1) ≤
          |meanOperator φ (ε j) (y j) ℙ (f - g) x| + |f x - g x| +
            |meanOperator φ (ε j) (y j) ℙ g x - g x| := by
        have hdecomp : meanOperator φ (ε j) (y j) ℙ f x - f x =
            meanOperator φ (ε j) (y j) ℙ (f - g) x - (f x - g x) +
              (meanOperator φ (ε j) (y j) ℙ g x - g x) := by rw [hlin]; ring
        calc
          (1 : ℝ) / ((k : ℝ) + 1) ≤ |meanOperator φ (ε j) (y j) ℙ f x - f x| := hbig
          _ ≤ |meanOperator φ (ε j) (y j) ℙ (f - g) x - (f x - g x)| +
                |meanOperator φ (ε j) (y j) ℙ g x - g x| := hdecomp ▸ abs_add_le _ _
          _ ≤ |meanOperator φ (ε j) (y j) ℙ (f - g) x| + |f x - g x| +
                |meanOperator φ (ε j) (y j) ℙ g x - g x| := by gcongr; exact abs_sub _ _
      have hsum_gt : 1 / (2 * ((k : ℝ) + 1)) <
          |meanOperator φ (ε j) (y j) ℙ (f - g) x| + |f x - g x| := by
        have h1 : (1 : ℝ) / ((k : ℝ) + 1) - 1 / (4 * ((k : ℝ) + 1)) =
            3 / (4 * ((k : ℝ) + 1)) := by field_simp; ring
        have h2 : 1 / (2 * ((k : ℝ) + 1)) < 3 / (4 * ((k : ℝ) + 1)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
      by_cases h1 : 1 / (4 * ((k : ℝ) + 1)) < |meanOperator φ (ε j) (y j) ℙ (f - g) x|
      · left
        simp only [Set.mem_ofPred_eq]
        exact ((Real.eNorm_eq_ofReal_abs _ ▸
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hquarter.le).mpr h1)).trans_le
          (enorm_meanOperator_le_randomMaximalOperator hφ ε y ℙ hε_pos (f - g) hj1 x)
      · right
        push Not at h1
        simp only [Set.mem_ofPred_eq]
        have h2 : 1 / (4 * ((k : ℝ) + 1)) < |f x - g x| := by
          have : 1 / (2 * ((k : ℝ) + 1)) =
              1 / (4 * ((k : ℝ) + 1)) + 1 / (4 * ((k : ℝ) + 1)) := by field_simp; ring
          linarith
        rw [Real.eNorm_eq_ofReal_abs]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hquarter.le).mpr h2
    · left; exact hxf
  have hweak_fg : volume {x | ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) <
      randomMaximalOperator φ ε y ℙ (f - g) x} ≤
      ENNReal.ofReal ((A : ℝ) / (1 / (4 * ((k : ℝ) + 1)))) * ∫⁻ x, ‖f x - g x‖ₑ := by
    let fg₀ := hg_int_fg.aemeasurable.mk (f - g)
    have hfg₀_meas : Measurable fg₀ := hg_int_fg.aemeasurable.measurable_mk
    have hfg₀_ae : (f - g) =ᵐ[volume] fg₀ := hg_int_fg.aemeasurable.ae_eq_mk
    have hmax_eq : randomMaximalOperator φ ε y ℙ (f - g) = randomMaximalOperator φ ε y ℙ fg₀ := by
      ext x
      simp only [randomMaximalOperator_def, meanOperatorENNReal_def]
      refine iSup_congr fun j ↦ iSup_congr fun _ ↦ lintegral_congr fun ω ↦ lintegral_congr_ae ?_
      filter_upwards [hfg₀_ae] with z hz
      rw [hz]
    have hlint_eq : ∫⁻ x, ‖fg₀ x‖ₑ = ∫⁻ x, ‖f x - g x‖ₑ :=
      lintegral_congr_ae (hfg₀_ae.symm.mono fun z hz ↦ by dsimp only; rw [hz, Pi.sub_apply])
    rw [hmax_eq, ← hlint_eq]
    exact hweakA fg₀ hfg₀_meas (1 / (4 * ((k : ℝ) + 1))) hquarter
  have hmarkov : volume {x | ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) < ‖f x - g x‖ₑ} ≤
      ENNReal.ofReal (4 * ((k : ℝ) + 1)) * ∫⁻ x, ‖f x - g x‖ₑ := by
    have hinv : (ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))))⁻¹ =
        ENNReal.ofReal (4 * ((k : ℝ) + 1)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), inv_inv]
    calc
      volume {x | ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) < ‖f x - g x‖ₑ}
        ≤ volume {x | ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) ≤ ‖f x - g x‖ₑ} :=
          measure_mono fun _ hx ↦ (show ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) < _ from hx).le
      _ ≤ (∫⁻ x, ‖f x - g x‖ₑ) / ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) :=
          meas_ge_le_lintegral_div hg_int_fg.aestronglyMeasurable.eNorm
            (ENNReal.ofReal_pos.mpr hquarter).ne' ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (4 * ((k : ℝ) + 1)) * ∫⁻ x, ‖f x - g x‖ₑ := by
          rw [ENNReal.div_eq_inv_mul, hinv, mul_comm]
  have hint_eq : (∫⁻ x, ‖f x - g x‖ₑ) = ENNReal.ofReal (∫ x, ‖f x - g x‖) :=
    (ofReal_integral_norm_eq_lintegral_eNorm hg_int_fg).symm
  calc
    volume (E k) ≤
        volume {x | ¬ randomMaximalOperator φ ε y ℙ f x < ∞} +
          (volume {x | ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) <
              randomMaximalOperator φ ε y ℙ (f - g) x} +
           volume {x | ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) < ‖f x - g x‖ₑ}) :=
      (measure_mono hE_sub).trans
        ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
    _ = volume {x | ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) <
            randomMaximalOperator φ ε y ℙ (f - g) x} +
          volume {x | ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) < ‖f x - g x‖ₑ} := by
        rw [hae_fin, zero_add]
    _ ≤ (ENNReal.ofReal ((A : ℝ) / (1 / (4 * ((k : ℝ) + 1)))) * ∫⁻ x, ‖f x - g x‖ₑ) +
          (ENNReal.ofReal (4 * ((k : ℝ) + 1)) * ∫⁻ x, ‖f x - g x‖ₑ) :=
        add_le_add hweak_fg hmarkov
    _ = ENNReal.ofReal (4 * ((k : ℝ) + 1) * ((A : ℝ) + 1)) *
          ENNReal.ofReal (∫ x, ‖f x - g x‖) := by
        rw [hint_eq, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; field_simp
    _ ≤ ENNReal.ofReal (4 * ((k : ℝ) + 1) * ((A : ℝ) + 1)) * ENNReal.ofReal δ :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hg_int) zero_le
    _ = ENNReal.ofReal (η : ℝ) := by
        rw [← ENNReal.ofReal_mul hC_pos.le]; congr 1; dsimp [δ]; field_simp
    _ ≤ (η : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal.le

end Theorem23

end Papers.arxiv_2101_07867
