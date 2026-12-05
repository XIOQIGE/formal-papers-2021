module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Raj, Francis Bach, "Convergence of
   Uncertainty Sampling for Active Learning", arXiv:2110.15784 (v1),
   https://arxiv.org/abs/2110.15784. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Binary Hinge Loss, Misclassification Surrogates, and Uncertainty Sampling

This module formalizes the binary hinge loss, squared hinge loss and its gradient, mistake
surrogate bounds, and the uncertainty-sampling probability function and bounds from Raj and Bach
(2021), *Convergence of Uncertainty Sampling for Active Learning* (`arXiv:2110.15784v1`), Section
2.2, Section 3.1, and Appendix A.

## Main declarations

- `Papers.arxiv_2110_15784.binaryHingeLoss`, `Papers.arxiv_2110_15784.binarySqHingeLoss`:
  binary hinge and squared-hinge losses.
- `Papers.arxiv_2110_15784.convexOn_binaryHingeLoss`,
  `Papers.arxiv_2110_15784.hasGradientAt_binarySqHingeLoss`: convexity of the hinge loss and
  everywhere differentiability of the squared hinge loss.
- `Papers.arxiv_2110_15784.measureReal_misclassify_le_integral_binaryHingeLoss`,
  `Papers.arxiv_2110_15784.measureReal_misclassify_le_integral_binaryHingeLoss_sq`: Section 2.2
  misclassification bounds.
- `Papers.arxiv_2110_15784.binarySamplingProb`,
  `Papers.arxiv_2110_15784.binarySamplingProb_le_div_hinge`,
  `Papers.arxiv_2110_15784.div_le_binarySamplingProb`: uncertainty-sampling function and
  `Lemma 1` (`lem:sampling_binary`).
- `Papers.arxiv_2110_15784.binarySamplingProb_clean_drift_le`,
  `Papers.arxiv_2110_15784.binarySamplingProb_noisy_drift_le`: separable and noisy drift
  inequalities.
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory
open scoped InnerProductSpace Topology

section BinaryLoss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Binary hinge loss `max 0 (1 - y * ⟪θ, x⟫_ℝ)`. -/
def binaryHingeLoss (x : E) (y : ℝ) (θ : E) : ℝ :=
  max 0 (1 - y * ⟪θ, x⟫_ℝ)

/-- Definitional formula for `binaryHingeLoss`. -/
theorem binaryHingeLoss_def (x : E) (y : ℝ) (θ : E) :
    binaryHingeLoss x y θ = max 0 (1 - y * ⟪θ, x⟫_ℝ) := by
  unfold binaryHingeLoss
  rfl

/-- Binary squared hinge loss `(1 / 2) * (binaryHingeLoss x y θ) ^ 2`. -/
noncomputable def binarySqHingeLoss (x : E) (y : ℝ) (θ : E) : ℝ :=
  (1 / 2) * (binaryHingeLoss x y θ) ^ 2

/-- Definitional formula for `binarySqHingeLoss`. -/
theorem binarySqHingeLoss_def (x : E) (y : ℝ) (θ : E) :
    binarySqHingeLoss x y θ = (1 / 2) * (binaryHingeLoss x y θ) ^ 2 := by
  unfold binarySqHingeLoss
  rfl

/-- The binary hinge loss is nonnegative. -/
@[simp]
theorem binaryHingeLoss_nonneg (x : E) (y : ℝ) (θ : E) : 0 ≤ binaryHingeLoss x y θ := by
  rw [binaryHingeLoss_def]
  exact le_max_left _ _

/-- The binary squared hinge loss is nonnegative. -/
@[simp]
theorem binarySqHingeLoss_nonneg (x : E) (y : ℝ) (θ : E) : 0 ≤ binarySqHingeLoss x y θ := by
  rw [binarySqHingeLoss_def]
  positivity

/-- When `1 ≤ y * ⟪θ, x⟫_ℝ`, the binary hinge loss vanishes. -/
theorem binaryHingeLoss_eq_zero_of_le {x : E} {y : ℝ} {θ : E} (h : 1 ≤ y * ⟪θ, x⟫_ℝ) :
    binaryHingeLoss x y θ = 0 := by
  rw [binaryHingeLoss_def]
  exact max_eq_left (sub_nonpos.mpr h)

/-- When `y * ⟪θ, x⟫_ℝ ≤ 1`, the binary hinge loss equals `1 - y * ⟪θ, x⟫_ℝ`. -/
theorem binaryHingeLoss_eq_of_le {x : E} {y : ℝ} {θ : E} (h : y * ⟪θ, x⟫_ℝ ≤ 1) :
    binaryHingeLoss x y θ = 1 - y * ⟪θ, x⟫_ℝ := by
  rw [binaryHingeLoss_def]
  exact max_eq_right (sub_nonneg.mpr h)

/-- Cauchy-Schwarz upper bound on the binary hinge loss for `y ∈ {-1, 1}`. -/
theorem binaryHingeLoss_le_one_add_mul {x : E} {y : ℝ} {θ : E} (hy : y = 1 ∨ y = -1) :
    binaryHingeLoss x y θ ≤ 1 + ‖θ‖ * ‖x‖ := by
  rw [binaryHingeLoss_def]
  have h0 : 0 ≤ 1 + ‖θ‖ * ‖x‖ := by positivity
  refine max_le h0 ?_
  have habs : |⟪θ, x⟫_ℝ| ≤ ‖θ‖ * ‖x‖ := abs_real_inner_le_norm θ x
  rcases hy with rfl | rfl
  · linarith [neg_le_abs ⟪θ, x⟫_ℝ]
  · linarith [le_abs_self ⟪θ, x⟫_ℝ]

/-- Convexity of `θ ↦ binaryHingeLoss x y θ` on `E`. -/
theorem convexOn_binaryHingeLoss (x : E) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun θ : E => binaryHingeLoss x y θ) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab => ?_⟩
  have hnonneg : 0 ≤ a * binaryHingeLoss x y θ₁ + b * binaryHingeLoss x y θ₂ :=
    add_nonneg (mul_nonneg ha (binaryHingeLoss_nonneg _ _ _))
      (mul_nonneg hb (binaryHingeLoss_nonneg _ _ _))
  dsimp only
  rw [binaryHingeLoss_def]
  refine max_le hnonneg ?_
  have hlin : 1 - y * ⟪a • θ₁ + b • θ₂, x⟫_ℝ =
      a * (1 - y * ⟪θ₁, x⟫_ℝ) + b * (1 - y * ⟪θ₂, x⟫_ℝ) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    linear_combination -hab
  rw [hlin]
  have h1 : 1 - y * ⟪θ₁, x⟫_ℝ ≤ binaryHingeLoss x y θ₁ := by
    rw [binaryHingeLoss_def]
    exact le_max_right _ _
  have h2 : 1 - y * ⟪θ₂, x⟫_ℝ ≤ binaryHingeLoss x y θ₂ := by
    rw [binaryHingeLoss_def]
    exact le_max_right _ _
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Joint continuity of `(x, y, θ) ↦ binaryHingeLoss x y θ`. -/
theorem continuous_binaryHingeLoss :
    Continuous (fun p : E × ℝ × E => binaryHingeLoss p.1 p.2.1 p.2.2) := by
  simp_rw [binaryHingeLoss_def]
  exact continuous_const.max
    (continuous_const.sub (continuous_fst.comp continuous_snd |>.mul
      ((continuous_snd.comp continuous_snd).inner continuous_fst)))

/-- Joint Borel measurability of `(x, y, θ) ↦ binaryHingeLoss x y θ`. -/
theorem measurable_binaryHingeLoss [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] :
    Measurable (fun p : E × ℝ × E => binaryHingeLoss p.1 p.2.1 p.2.2) :=
  continuous_binaryHingeLoss.measurable

end BinaryLoss

section BinaryGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasDerivAt_half_posPart_sq (u : ℝ) :
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (max 0 (1 - t)) ^ 2) (-max 0 (1 - u)) u := by
  rcases lt_trichotomy u 1 with hu | rfl | hu
  · have hlin : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (1 - t) ^ 2) (-(1 - u)) u := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hbig : (fun h : ℝ => (1 / 2 : ℝ) * (1 - (u + h)) ^ 2 -
          (1 / 2 : ℝ) * (1 - u) ^ 2 - h • (-(1 - u))) = fun h : ℝ => (1 / 2 : ℝ) * h ^ 2 := by
        ext h
        rw [smul_eq_mul]
        ring
      rw [hbig, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 2 * c)] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      calc (1 / 2 : ℝ) * h ^ 2 = ((1 / 2 : ℝ) * |h|) * |h| := by
            rw [← sq_abs h]
            ring
        _ ≤ ((1 / 2 : ℝ) * (2 * c)) * |h| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hh.le (by positivity)) (abs_nonneg h)
        _ = c * |h| := by ring
    rw [max_eq_right (sub_nonneg.mpr hu.le)]
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hu] with t ht
    rw [max_eq_right (sub_nonneg.mpr ht.le)]
  · rw [sub_self, max_self, neg_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have hbig : (fun h : ℝ => (1 / 2 : ℝ) * (max 0 (1 - (1 + h))) ^ 2 -
        (1 / 2 : ℝ) * (max 0 (1 - 1)) ^ 2 - h • (0 : ℝ)) =
        fun h : ℝ => (1 / 2 : ℝ) * (max 0 (-h)) ^ 2 := by
      ext h
      simp
    rw [hbig, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 2 * c)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hmax : max 0 (-h) ≤ |h| := max_le (abs_nonneg h) (neg_le_abs h)
    have h1 : ‖(1 / 2 : ℝ) * (max 0 (-h)) ^ 2‖ ≤ (1 / 2 : ℝ) * |h| ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [le_max_left (0 : ℝ) (-h), abs_nonneg h]) hmax) (by positivity)
    have h2 : (1 / 2 : ℝ) * |h| ^ 2 ≤ c * |h| := by
      calc (1 / 2 : ℝ) * |h| ^ 2 = ((1 / 2 : ℝ) * |h|) * |h| := by ring
        _ ≤ ((1 / 2 : ℝ) * (2 * c)) * |h| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hh.le (by positivity)) (abs_nonneg h)
        _ = c * |h| := by ring
    simpa [Real.norm_eq_abs] using h1.trans h2
  · rw [max_eq_left (sub_nonpos.mpr hu.le), neg_zero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hu] with t ht
    rw [max_eq_left (sub_nonpos.mpr ht.le), sq_eq_zero_iff.mpr rfl, mul_zero]

/-- Everywhere Fréchet/Hilbert gradient of the binary squared hinge loss `binarySqHingeLoss x y`,
yielding `-(binaryHingeLoss x y θ * y) • x`. -/
theorem hasGradientAt_binarySqHingeLoss (x : E) (y : ℝ) (θ : E) :
    HasGradientAt (binarySqHingeLoss x y) (-(binaryHingeLoss x y θ * y) • x) θ := by
  have hg : HasGradientAt (fun θ' : E => y * ⟪θ', x⟫_ℝ) (y • x) θ := by
    rw [hasGradientAt_iff_isLittleO]
    have hzero : (fun θ' : E => y * ⟪θ', x⟫_ℝ - y * ⟪θ, x⟫_ℝ - ⟪y • x, θ' - θ⟫_ℝ) =
        fun _ => (0 : ℝ) := by
      ext θ'
      rw [inner_smul_left, conj_trivial, inner_sub_right, real_inner_comm x θ',
        real_inner_comm x θ]
      ring
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  have hcomp := (hasDerivAt_half_posPart_sq (y * ⟪θ, x⟫_ℝ)).comp_hasGradientAt
    (g := fun θ' : E => y * ⟪θ', x⟫_ℝ) hg
  have hfun : ((fun t : ℝ => (1 / 2 : ℝ) * (max 0 (1 - t)) ^ 2) ∘ fun θ' : E => y * ⟪θ', x⟫_ℝ) =
      binarySqHingeLoss x y := by
    ext θ'
    simp [binarySqHingeLoss_def, binaryHingeLoss_def]
  have hvec : -max 0 (1 - y * ⟪θ, x⟫_ℝ) • (y • x) = -(binaryHingeLoss x y θ * y) • x := by
    rw [binaryHingeLoss_def, smul_smul, neg_mul]
  rwa [hfun, hvec] at hcomp

end BinaryGradient

section MisclassificationAndSampling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise indicator of binary misclassification is bounded above by the binary hinge loss. -/
theorem indicator_misclassify_le_binaryHingeLoss {Ω : Type*} (x : Ω → E) (y : Ω → ℝ)
    (θ : E) (ω : Ω) :
    Set.indicator {ω' | y ω' * ⟪θ, x ω'⟫_ℝ ≤ 0} (fun _ => (1 : ℝ)) ω ≤
      binaryHingeLoss (x ω) (y ω) θ := by
  rw [binaryHingeLoss_def]
  by_cases h : y ω * ⟪θ, x ω⟫_ℝ ≤ 0
  · rw [Set.indicator_of_mem h]
    exact le_trans (by linarith) (le_max_right 0 (1 - y ω * ⟪θ, x ω⟫_ℝ))
  · rw [Set.indicator_of_notMem h]
    exact le_max_left _ _

/-- Pointwise indicator of binary misclassification is bounded above by the squared hinge loss. -/
theorem indicator_misclassify_le_binaryHingeLoss_sq {Ω : Type*} (x : Ω → E) (y : Ω → ℝ)
    (θ : E) (ω : Ω) :
    Set.indicator {ω' | y ω' * ⟪θ, x ω'⟫_ℝ ≤ 0} (fun _ => (1 : ℝ)) ω ≤
      (binaryHingeLoss (x ω) (y ω) θ) ^ 2 := by
  by_cases h : y ω * ⟪θ, x ω⟫_ℝ ≤ 0
  · rw [Set.indicator_of_mem h]
    have h1 : (1 : ℝ) ≤ binaryHingeLoss (x ω) (y ω) θ := by
      rw [binaryHingeLoss_def]
      exact le_trans (by linarith) (le_max_right 0 (1 - y ω * ⟪θ, x ω⟫_ℝ))
    nlinarith
  · rw [Set.indicator_of_notMem h]
    exact sq_nonneg _

/-- Binary misclassification measure bound via expected binary hinge loss. -/
theorem measureReal_misclassify_le_integral_binaryHingeLoss {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (x : Ω → E) (y : Ω → ℝ) (θ : E)
    (hMeas : MeasurableSet {ω | y ω * ⟪θ, x ω⟫_ℝ ≤ 0})
    (hInt : Integrable (fun ω => binaryHingeLoss (x ω) (y ω) θ) P) :
    P.real {ω | y ω * ⟪θ, x ω⟫_ℝ ≤ 0} ≤ ∫ ω, binaryHingeLoss (x ω) (y ω) θ ∂P := by
  have hind : ∫ ω, Set.indicator {ω' | y ω' * ⟪θ, x ω'⟫_ℝ ≤ 0} (fun _ => (1 : ℝ)) ω ∂P =
      P.real {ω | y ω * ⟪θ, x ω⟫_ℝ ≤ 0} :=
    integral_indicator_one hMeas
  rw [← hind]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hMeas) hInt
    (indicator_misclassify_le_binaryHingeLoss x y θ)

/-- Binary misclassification measure bound via expected squared binary hinge loss. -/
theorem measureReal_misclassify_le_integral_binaryHingeLoss_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (x : Ω → E) (y : Ω → ℝ) (θ : E)
    (hMeas : MeasurableSet {ω | y ω * ⟪θ, x ω⟫_ℝ ≤ 0})
    (hInt : Integrable (fun ω => (binaryHingeLoss (x ω) (y ω) θ) ^ 2) P) :
    P.real {ω | y ω * ⟪θ, x ω⟫_ℝ ≤ 0} ≤ ∫ ω, (binaryHingeLoss (x ω) (y ω) θ) ^ 2 ∂P := by
  have hind : ∫ ω, Set.indicator {ω' | y ω' * ⟪θ, x ω'⟫_ℝ ≤ 0} (fun _ => (1 : ℝ)) ω ∂P =
      P.real {ω | y ω * ⟪θ, x ω⟫_ℝ ≤ 0} :=
    integral_indicator_one hMeas
  rw [← hind]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hMeas) hInt
    (indicator_misclassify_le_binaryHingeLoss_sq x y θ)

/-- Binary uncertainty sampling query probability `1 / (1 + μ * |⟪θ, x⟫_ℝ|)`. -/
noncomputable def binarySamplingProb (μ : ℝ) (θ x : E) : ℝ :=
  1 / (1 + μ * |⟪θ, x⟫_ℝ|)

/-- Definitional formula for `binarySamplingProb`. -/
theorem binarySamplingProb_def (μ : ℝ) (θ x : E) :
    binarySamplingProb μ θ x = 1 / (1 + μ * |⟪θ, x⟫_ℝ|) := by
  unfold binarySamplingProb
  rfl

/-- For `0 ≤ μ`, `binarySamplingProb μ θ x` is strictly positive. -/
theorem binarySamplingProb_pos {μ : ℝ} (hμ : 0 ≤ μ) (θ x : E) :
    0 < binarySamplingProb μ θ x := by
  rw [binarySamplingProb_def]
  positivity

/-- For `0 ≤ μ`, `binarySamplingProb μ θ x` is at most `1`. -/
theorem binarySamplingProb_le_one {μ : ℝ} (hμ : 0 ≤ μ) (θ x : E) :
    binarySamplingProb μ θ x ≤ 1 := by
  rw [binarySamplingProb_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- Evenness of `binarySamplingProb` in the weight vector `θ`. -/
theorem binarySamplingProb_neg_left (μ : ℝ) (θ x : E) :
    binarySamplingProb μ (-θ) x = binarySamplingProb μ θ x := by
  simp [binarySamplingProb_def]

/-- Evenness of `binarySamplingProb` in the feature vector `x`. -/
theorem binarySamplingProb_neg_right (μ : ℝ) (θ x : E) :
    binarySamplingProb μ θ (-x) = binarySamplingProb μ θ x := by
  simp [binarySamplingProb_def]

/-- Joint continuity of `(θ, x) ↦ binarySamplingProb μ θ x` for `0 ≤ μ`. -/
theorem continuous_binarySamplingProb {μ : ℝ} (hμ : 0 ≤ μ) :
    Continuous (fun p : E × E => binarySamplingProb μ p.1 p.2) := by
  simp_rw [binarySamplingProb_def]
  refine continuous_const.div
    (continuous_const.add (continuous_const.mul (continuous_abs.comp continuous_inner))) ?_
  intro p
  positivity

/-- Joint Borel measurability of `(θ, x) ↦ binarySamplingProb μ θ x` for `0 ≤ μ`. -/
theorem measurable_binarySamplingProb [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {μ : ℝ} (hμ : 0 ≤ μ) :
    Measurable (fun p : E × E => binarySamplingProb μ p.1 p.2) :=
  (continuous_binarySamplingProb hμ).measurable

private lemma abs_mul_eq_of_one_or_neg_one {y : ℝ} (hy : y = 1 ∨ y = -1) (a : ℝ) :
    |y * a| = |a| := by
  rcases hy with rfl | rfl <;> simp

private lemma min_div_le_one_div_abs {μ ρStar u : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    (hu : u ≤ 1) :
    min (1 / μ) ((ρStar - 1) / (1 + μ)) / (ρStar - u) ≤ 1 / (1 + μ * |u|) := by
  set c : ℝ := min (1 / μ) ((ρStar - 1) / (1 + μ))
  have hden1 : 0 < ρStar - u := by linarith
  have hden2 : 0 < 1 + μ * |u| := by positivity
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  have hc_nonneg : 0 ≤ c := le_min (by positivity) (div_nonneg (by linarith) (by positivity))
  by_cases hu0 : u ≤ 0
  · rw [abs_of_nonpos hu0]
    have hc_le_inv : c ≤ 1 / μ := min_le_left _ _
    have hc_mul : c * μ ≤ 1 := (le_div_iff₀ hμ).mp hc_le_inv
    have hc_le_rho : c ≤ ρStar := by
      have h1 : c ≤ (ρStar - 1) / (1 + μ) := min_le_right _ _
      have h2 : (ρStar - 1) / (1 + μ) ≤ ρStar - 1 :=
        div_le_self (by linarith) (by linarith)
      linarith
    nlinarith
  · have hu_pos : 0 < u := lt_of_not_ge hu0
    rw [abs_of_pos hu_pos]
    have hc_le_right : c ≤ (ρStar - 1) / (1 + μ) := min_le_right _ _
    have h1mu : 0 < 1 + μ := by positivity
    have hmul_le : c * (1 + μ) ≤ ρStar - 1 := (le_div_iff₀ h1mu).mp hc_le_right
    have hle1 : c * (1 + μ * u) ≤ c * (1 + μ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hc_nonneg
    exact le_trans hle1 (by linarith)

/-- Product of binary sampling probability and hinge loss is bounded by `max 1 (1 / μ)`. -/
theorem binarySamplingProb_mul_hinge_le {μ : ℝ} (hμ : 0 < μ) {x : E} {y : ℝ}
    (hy : y = 1 ∨ y = -1) (θ : E) :
    binarySamplingProb μ θ x * binaryHingeLoss x y θ ≤ max 1 (1 / μ) := by
  set M : ℝ := max 1 (1 / μ)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMinv : 1 / μ ≤ M := le_max_right _ _
  have hMmul : 1 ≤ μ * M := by
    have := mul_le_mul_of_nonneg_left hMinv hμ.le
    rwa [mul_one_div_cancel hμ.ne'] at this
  by_cases hu : 1 ≤ y * ⟪θ, x⟫_ℝ
  · rw [binaryHingeLoss_eq_zero_of_le hu, mul_zero]
    linarith
  · have hlt : y * ⟪θ, x⟫_ℝ < 1 := lt_of_not_ge hu
    rw [binaryHingeLoss_eq_of_le hlt.le, binarySamplingProb_def, one_div_mul_eq_div]
    have habs : |⟪θ, x⟫_ℝ| = |y * ⟪θ, x⟫_ℝ| := (abs_mul_eq_of_one_or_neg_one hy ⟪θ, x⟫_ℝ).symm
    have hden : 0 < 1 + μ * |⟪θ, x⟫_ℝ| := by positivity
    rw [div_le_iff₀ hden, habs]
    by_cases hnonneg : 0 ≤ y * ⟪θ, x⟫_ℝ
    · rw [abs_of_nonneg hnonneg]
      nlinarith
    · have hneg : y * ⟪θ, x⟫_ℝ < 0 := lt_of_not_ge hnonneg
      rw [abs_of_neg hneg]
      nlinarith

/-- Upper bound on `binarySamplingProb μ θ x` in terms of `1 / binaryHingeLoss x y θ` on the
positive-loss region `y * ⟪θ, x⟫_ℝ < 1`. -/
theorem binarySamplingProb_le_div_hinge {μ : ℝ} (hμ : 0 < μ) {x : E} {y : ℝ}
    (hy : y = 1 ∨ y = -1) (θ : E) (hlt : y * ⟪θ, x⟫_ℝ < 1) :
    binarySamplingProb μ θ x ≤ max 1 (1 / μ) / binaryHingeLoss x y θ := by
  have hpos : 0 < binaryHingeLoss x y θ := by
    rw [binaryHingeLoss_eq_of_le hlt.le]
    linarith
  exact (le_div_iff₀ hpos).mpr (binarySamplingProb_mul_hinge_le hμ hy θ)

/-- Lower bound on `binarySamplingProb μ θ x` on the active region `y * ⟪θ, x⟫_ℝ ≤ 1`. -/
theorem div_le_binarySamplingProb {μ ρStar : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar) {x : E}
    {y : ℝ} (hy : y = 1 ∨ y = -1) (θ : E) (hle : y * ⟪θ, x⟫_ℝ ≤ 1) :
    min (1 / μ) ((ρStar - 1) / (1 + μ)) / (ρStar - y * ⟪θ, x⟫_ℝ) ≤
      binarySamplingProb μ θ x := by
  rw [binarySamplingProb_def, ← abs_mul_eq_of_one_or_neg_one hy ⟪θ, x⟫_ℝ]
  exact min_div_le_one_div_abs hμ hρ hle

/-- Binary drift inequality in the separable (`ρStar`-margin) regime. -/
theorem binarySamplingProb_clean_drift_le {μ ρStar : ℝ} (hμ : 0 < μ) (hρ : 1 < ρStar)
    {x : E} {y : ℝ} (hy : y = 1 ∨ y = -1) (θ θStar : E)
    (hStar : ρStar ≤ y * ⟪θStar, x⟫_ℝ) :
    binarySamplingProb μ θ x * binaryHingeLoss x y θ *
        (y * ⟪θ, x⟫_ℝ - y * ⟪θStar, x⟫_ℝ) ≤
      -min (1 / μ) ((ρStar - 1) / (1 + μ)) * binaryHingeLoss x y θ := by
  by_cases hu : 1 ≤ y * ⟪θ, x⟫_ℝ
  · simp [binaryHingeLoss_eq_zero_of_le hu]
  · have hlt : y * ⟪θ, x⟫_ℝ < 1 := lt_of_not_ge hu
    have hlow := div_le_binarySamplingProb hμ hρ hy θ hlt.le
    have hgap : 0 < ρStar - y * ⟪θ, x⟫_ℝ := by linarith
    have hprod : min (1 / μ) ((ρStar - 1) / (1 + μ)) ≤
        binarySamplingProb μ θ x * (ρStar - y * ⟪θ, x⟫_ℝ) :=
      (div_le_iff₀ hgap).mp hlow
    have hdrift : y * ⟪θ, x⟫_ℝ - y * ⟪θStar, x⟫_ℝ ≤ -(ρStar - y * ⟪θ, x⟫_ℝ) := by
      linarith
    have hnonneg : 0 ≤ binarySamplingProb μ θ x * binaryHingeLoss x y θ :=
      mul_nonneg (binarySamplingProb_pos hμ.le θ x).le (binaryHingeLoss_nonneg x y θ)
    have hstep1 : binarySamplingProb μ θ x * binaryHingeLoss x y θ *
        (y * ⟪θ, x⟫_ℝ - y * ⟪θStar, x⟫_ℝ) ≤
        binarySamplingProb μ θ x * binaryHingeLoss x y θ * -(ρStar - y * ⟪θ, x⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hdrift hnonneg
    have hstep2 : -(binarySamplingProb μ θ x * (ρStar - y * ⟪θ, x⟫_ℝ)) *
        binaryHingeLoss x y θ ≤
        -min (1 / μ) ((ρStar - 1) / (1 + μ)) * binaryHingeLoss x y θ :=
      mul_le_mul_of_nonneg_right (neg_le_neg hprod) (binaryHingeLoss_nonneg x y θ)
    have heq : binarySamplingProb μ θ x * binaryHingeLoss x y θ *
        -(ρStar - y * ⟪θ, x⟫_ℝ) =
        -(binarySamplingProb μ θ x * (ρStar - y * ⟪θ, x⟫_ℝ)) * binaryHingeLoss x y θ := by
      ring
    linarith

/-- Binary drift inequality in the noisy regime when `‖x‖ ≤ R`. -/
theorem binarySamplingProb_noisy_drift_le {μ R : ℝ} (hμ : 0 < μ) {x : E} {y : ℝ}
    (hy : y = 1 ∨ y = -1) (hx : ‖x‖ ≤ R) (θ θStar : E) :
    binarySamplingProb μ θ x * binaryHingeLoss x y θ *
        (y * ⟪θ, x⟫_ℝ - y * ⟪θStar, x⟫_ℝ) ≤
      max ((1 + R * ‖θStar‖) / (1 + μ)) (R * ‖θStar‖) * binaryHingeLoss x y θ := by
  by_cases hu : 1 ≤ y * ⟪θ, x⟫_ℝ
  · simp [binaryHingeLoss_eq_zero_of_le hu]
  · have hlt : y * ⟪θ, x⟫_ℝ < 1 := lt_of_not_ge hu
    set A : ℝ := R * ‖θStar‖
    set M : ℝ := max ((1 + A) / (1 + μ)) A
    have hA_nonneg : 0 ≤ A := mul_nonneg (le_trans (norm_nonneg x) hx) (norm_nonneg θStar)
    have hM_right : A ≤ M := le_max_right _ _
    have hM_left : (1 + A) / (1 + μ) ≤ M := le_max_left _ _
    have hM_nonneg : 0 ≤ M := le_trans hA_nonneg hM_right
    have h1mu : 0 < 1 + μ := by positivity
    have hM_mul : 1 + A ≤ M * (1 + μ) := (div_le_iff₀ h1mu).mp hM_left
    have hstar : -(y * ⟪θStar, x⟫_ℝ) ≤ A := by
      have habs : |y * ⟪θStar, x⟫_ℝ| ≤ A := by
        rw [abs_mul_eq_of_one_or_neg_one hy ⟪θStar, x⟫_ℝ]
        calc |⟪θStar, x⟫_ℝ| ≤ ‖θStar‖ * ‖x‖ := abs_real_inner_le_norm θStar x
          _ ≤ ‖θStar‖ * R := mul_le_mul_of_nonneg_left hx (norm_nonneg θStar)
          _ = R * ‖θStar‖ := mul_comm _ _
      linarith [neg_le_abs (y * ⟪θStar, x⟫_ℝ)]
    set u : ℝ := y * ⟪θ, x⟫_ℝ
    have hratio : u + A ≤ M * (1 + μ * |⟪θ, x⟫_ℝ|) := by
      rw [← abs_mul_eq_of_one_or_neg_one hy ⟪θ, x⟫_ℝ]
      by_cases hu0 : u ≤ 0
      · rw [abs_of_nonpos hu0]
        have hu_nonneg : 0 ≤ -u := neg_nonneg.mpr hu0
        have h3 : 0 ≤ M * μ * (-u) := by positivity
        linarith
      · have hu_pos : 0 < u := lt_of_not_ge hu0
        rw [abs_of_pos hu_pos]
        have h1 : (1 - u) * A ≤ (1 - u) * M := mul_le_mul_of_nonneg_left hM_right (by linarith)
        have h2 : u * (1 + A) ≤ u * (M * (1 + μ)) :=
          mul_le_mul_of_nonneg_left hM_mul hu_pos.le
        linarith
    have hden : 0 < 1 + μ * |⟪θ, x⟫_ℝ| := by positivity
    have hprob_mul : binarySamplingProb μ θ x * (u - y * ⟪θStar, x⟫_ℝ) ≤ M := by
      rw [binarySamplingProb_def, one_div_mul_eq_div, div_le_iff₀ hden]
      have h1 : u - y * ⟪θStar, x⟫_ℝ ≤ u + A := by linarith
      exact le_trans h1 hratio
    have hhinge : 0 ≤ binaryHingeLoss x y θ := binaryHingeLoss_nonneg x y θ
    calc binarySamplingProb μ θ x * binaryHingeLoss x y θ * (u - y * ⟪θStar, x⟫_ℝ)
        = (binarySamplingProb μ θ x * (u - y * ⟪θStar, x⟫_ℝ)) * binaryHingeLoss x y θ := by ring
      _ ≤ M * binaryHingeLoss x y θ := mul_le_mul_of_nonneg_right hprob_mul hhinge

end MisclassificationAndSampling

end Papers.arxiv_2110_15784
